"""Inductive types: checking a declaration and generating its recursor.

An inductive declaration lists one or more types, each with constructors:

    inductive Nat : Type
    | zero : Nat
    | succ : Nat → Nat

The kernel does not trust the declaration. It checks that every type and
every constructor is well typed, and that each constructor builds a value
of its own type. It also checks two rules that keep the logic sound:

- **Positivity.** A constructor may take a function that returns the type
  being defined, but never one that consumes it. Without this rule,
  `inductive Bad | mk : (Bad → False) → Bad` would prove `False`.
- **Universes.** A constructor field may not live in a larger universe
  than the type itself, unless the type is a proposition.

Then the kernel generates the constants that the declaration implies: the
types, the constructors and one recursor per type, such as `Nat.rec`. The
recursor is the only way to take a value apart. Its computation rules, one
per constructor, say how it reduces, for example
`Nat.rec z s (Nat.succ n) ⟶ s n (Nat.rec z s n)`.

A declaration is nested when a constructor uses the new type inside another
inductive type, as in `| node : List Tree → Tree`. Lean handles this by
translating to a mutual declaration and back. simplek does not do that yet,
and declines such declarations.

This module follows `src/kernel/inductive.cpp`.
"""

from kernel.errors import rejection
from kernel.environment import (
    ConstantInfo,
    Kernel,
    RecRule,
    CTOR,
    INDUCT,
    REC,
    SAFE,
)
from kernel.expr import APP, BVAR, CONST, LAM, LET, MDATA, NO_EXPR, PI, PROJ
from kernel.level import PARAM
from kernel.name import ANONYMOUS
from kernel.type_checker import (
    ensure_sort,
    infer,
    is_def_eq,
    unsupported,
    whnf,
)


@fieldwise_init
struct IndType(Copyable, Movable):
    """One type of an inductive declaration, as the export gives it."""

    var name: Int
    var type: Int
    var ctor_names: List[Int]
    var ctor_types: List[Int]


struct RecInfo(Copyable, Movable):
    """The local variables that make up the recursor of one type."""

    var motive: Int
    var minors: List[Int]
    var indices: List[Int]
    var major: Int

    def __init__(out self):
        self.motive = NO_EXPR
        self.minors = []
        self.indices = []
        self.major = NO_EXPR


def rec_name(mut k: Kernel, induct: Int) -> Int:
    return k.names.string(induct, "rec")


def _check_name(k: Kernel, name: Int) raises:
    if name in k.constants:
        raise rejection("constant has already been declared '" + k.names.to_string(name) + "'")


def _check_no_fvar(k: Kernel, name: Int, e: Int) raises:
    if k.exprs.has_fvar(e):
        raise rejection(
            "declaration '" + k.names.to_string(name) + "' has free variables"
        )


def _uses_nested_prefix(k: Kernel, e: Int, nested: Int) -> Bool:
    var n = k.exprs.node(e)
    if n.kind == CONST:
        return k.names.is_prefix_of(nested, n.a)
    if n.kind == PROJ:
        return k.names.is_prefix_of(nested, n.a) or _uses_nested_prefix(
            k, n.c, nested
        )
    if n.kind == APP:
        return _uses_nested_prefix(k, n.a, nested) or _uses_nested_prefix(
            k, n.b, nested
        )
    if n.kind == LAM or n.kind == PI:
        return _uses_nested_prefix(k, n.b, nested) or _uses_nested_prefix(
            k, n.c, nested
        )
    if n.kind == LET:
        return (
            _uses_nested_prefix(k, n.b, nested)
            or _uses_nested_prefix(k, n.c, nested)
            or _uses_nested_prefix(k, n.d, nested)
        )
    if n.kind == MDATA:
        return _uses_nested_prefix(k, n.a, nested)
    return False


def _check_no_nested_aux(mut k: Kernel, name: Int, e: Int) raises:
    # Lean names its internal auxiliary types `_nested.*`. A declaration
    # may not mention them.
    var nested = k.names.parse("_nested")
    if _uses_nested_prefix(k, e, nested):
        raise rejection(
            "invalid declaration '"
            + k.names.to_string(name)
            + "', it uses the reserved prefix '_nested'"
        )


def _strip_annotations(mut k: Kernel, e: Int) -> Int:
    """Remove `optParam`, `autoParam`, `outParam` and `semiOutParam` from
    the head of a type. They are hints for the elaborator only."""
    var f = k.exprs.app_fn(e)
    if k.exprs.kind(f) != CONST:
        return e
    var name = k.names.to_string(k.exprs.node(f).a)
    var nargs = k.exprs.num_args(e)
    if (name == "optParam" or name == "autoParam") and nargs == 2:
        return _strip_annotations(k, k.exprs.node(k.exprs.node(e).a).b)
    if (name == "outParam" or name == "semiOutParam") and nargs == 1:
        return _strip_annotations(k, k.exprs.node(e).b)
    return e


def _local_for(mut k: Kernel, pi: Int) -> Int:
    """A fresh free variable for the binder of the Pi type `pi`."""
    var n = k.exprs.node(pi)
    return k.mk_local_decl(n.a, _strip_annotations(k, n.b))


def _check(mut k: Kernel, e: Int, lparams: List[Int]) raises -> Int:
    """Type check `e`, allowing only the universe parameters `lparams`."""
    k.lparams = lparams.copy()
    k.check_lparams = True
    var t = infer(k, e, False)
    k.check_lparams = False
    return t


def _ensure_type(mut k: Kernel, e: Int) raises -> Int:
    """The sort of the type `e`, such as `Prop` or `Type`."""
    return ensure_sort(k, infer(k, e, True), e)


def _is_pi(k: Kernel, e: Int) -> Bool:
    return k.exprs.kind(e) == PI


# --- Before the declaration: uniform parameters and nesting --------------


def _check_uniform(
    k: Kernel,
    e: Int,
    offset: Int,
    ind_names: List[Int],
    nparams: Int,
    lvls: List[Int],
) raises:
    # Every occurrence of a type being declared must be applied to the
    # declaration's own universe levels and parameters. At binder depth
    # `offset`, the parameters are the bound variables
    # `#(offset-1) … #(offset-nparams)`.
    var n = k.exprs.node(e)
    var f = k.exprs.app_fn(e)
    if k.exprs.kind(f) == CONST and k.exprs.node(f).a in ind_names:
        var args = k.exprs.app_args(e)
        if len(args) <= nparams:
            var ok = (
                len(args) == nparams
                and offset >= nparams
                and k.exprs.levels_of(f) == lvls
            )
            for i in range(nparams):
                if not ok:
                    break
                var a = k.exprs.node(args[i])
                ok = a.kind == BVAR and a.a == offset - 1 - i
            if not ok:
                raise rejection(
                    "invalid occurrence of datatype '"
                    + k.names.to_string(k.exprs.node(f).a)
                    + "' being declared: it must be applied to the"
                    " parameters and universe levels of the mutual"
                    " declaration"
                )
            return
    if n.kind == APP:
        _check_uniform(k, n.a, offset, ind_names, nparams, lvls)
        _check_uniform(k, n.b, offset, ind_names, nparams, lvls)
    elif n.kind == LAM or n.kind == PI:
        _check_uniform(k, n.b, offset, ind_names, nparams, lvls)
        _check_uniform(k, n.c, offset + 1, ind_names, nparams, lvls)
    elif n.kind == LET:
        _check_uniform(k, n.b, offset, ind_names, nparams, lvls)
        _check_uniform(k, n.c, offset, ind_names, nparams, lvls)
        _check_uniform(k, n.d, offset + 1, ind_names, nparams, lvls)
    elif n.kind == MDATA:
        _check_uniform(k, n.a, offset, ind_names, nparams, lvls)
    elif n.kind == PROJ:
        _check_uniform(k, n.c, offset, ind_names, nparams, lvls)


def _get_params(mut k: Kernel, type: Int, nparams: Int) raises -> Int:
    var t = type
    for _ in range(nparams):
        if not _is_pi(k, t):
            raise rejection(
                "invalid inductive datatype declaration, incorrect number of"
                " parameters"
            )
        var n = k.exprs.node(t)
        t = k.exprs.instantiate1(n.c, k.mk_local_decl(n.a, n.b))
    return t


def _find_nested(k: Kernel, e: Int, ind_names: List[Int]) raises:
    # A nested occurrence is an existing inductive type `I Ds is` whose
    # parameters `Ds` mention a type being declared.
    var n = k.exprs.node(e)
    if n.kind == APP:
        var f = k.exprs.app_fn(e)
        if k.exprs.kind(f) == CONST:
            var info = k.find(k.exprs.node(f).a)
            if info and info.value().kind == INDUCT:
                var args = k.exprs.app_args(e)
                var nparams = info.value().num_params
                if nparams <= len(args):
                    var nested = False
                    var loose = False
                    for i in range(nparams):
                        loose = loose or k.exprs.has_loose_bvars(args[i])
                        nested = nested or k.exprs.mentions(args[i], ind_names)
                    if nested:
                        if loose:
                            raise rejection(
                                "invalid nested inductive datatype '"
                                + k.names.to_string(k.exprs.node(f).a)
                                + "', nested inductive datatypes parameters"
                                " cannot contain local variables."
                            )
                        unsupported("nested inductive types")
        _find_nested(k, n.a, ind_names)
        _find_nested(k, n.b, ind_names)
    elif n.kind == LAM or n.kind == PI:
        _find_nested(k, n.b, ind_names)
        _find_nested(k, n.c, ind_names)
    elif n.kind == LET:
        _find_nested(k, n.b, ind_names)
        _find_nested(k, n.c, ind_names)
        _find_nested(k, n.d, ind_names)
    elif n.kind == MDATA:
        _find_nested(k, n.a, ind_names)
    elif n.kind == PROJ:
        _find_nested(k, n.c, ind_names)


# --- The declaration itself -----------------------------------------------


struct Inductive(Movable):
    """The state of `add_inductive_fn`: one mutual declaration."""

    var lparams: List[Int]
    var nparams: Int
    var types: List[IndType]
    var ind_names: List[Int]
    # The declaration's universe parameters, as levels.
    var levels: List[Int]
    # For each type: how many indices it has, and the constant `I.{us}`.
    var nindices: List[Int]
    var ind_consts: List[Int]
    # The sort that the types live in, and whether it is never `Prop`.
    var result_level: Int
    var is_not_zero: Bool
    # One free variable for each parameter, shared by all types.
    var params: List[Int]
    # The universe that the recursor's motive may target.
    var elim_level: Int
    var k_target: Bool
    var rec_infos: List[RecInfo]

    def __init__(
        out self, var lparams: List[Int], nparams: Int, var types: List[IndType]
    ):
        self.lparams = lparams^
        self.nparams = nparams
        self.ind_names = []
        for t in types:
            self.ind_names.append(t.name)
        self.types = types^
        self.levels = []
        self.nindices = []
        self.ind_consts = []
        self.result_level = 0
        self.is_not_zero = False
        self.params = []
        self.elim_level = 0
        self.k_target = False
        self.rec_infos = []

    def param_type(self, k: Kernel, i: Int) -> Int:
        return k.fvar_type(self.params[i])

    def has_ind_occ(self, k: Kernel, e: Int) -> Bool:
        return k.exprs.mentions(e, self.ind_names)

    def check_inductive_types(mut self, mut k: Kernel) raises:
        """Check each type, and record its parameters, indices and sort.

        All types must take the same parameters and live in the same
        universe.
        """
        for l in self.lparams:
            self.levels.append(k.levels.param(l))
        var first = True
        for idx in range(len(self.types)):
            var name = self.types[idx].name
            var type = self.types[idx].type
            _check_name(k, name)
            _check_name(k, rec_name(k, name))
            _check_no_fvar(k, name, type)
            _ = _check(k, type, self.lparams)
            self.nindices.append(0)
            var i = 0
            type = whnf(k, type)
            while _is_pi(k, type):
                var body = k.exprs.binding_body(type)
                if i < self.nparams:
                    if first:
                        var param = _local_for(k, type)
                        self.params.append(param)
                        type = k.exprs.instantiate1(body, param)
                    else:
                        if not is_def_eq(
                            k, k.exprs.binding_domain(type), self.param_type(k, i)
                        ):
                            raise rejection(
                                "parameters of all inductive datatypes must"
                                " match"
                            )
                        type = k.exprs.instantiate1(body, self.params[i])
                    i += 1
                else:
                    var local = _local_for(k, type)
                    type = k.exprs.instantiate1(body, local)
                    self.nindices[idx] += 1
                type = whnf(k, type)
            if i != self.nparams:
                raise rejection(
                    "number of parameters mismatch in inductive datatype"
                    " declaration"
                )
            var sort = ensure_sort(k, type, type)
            var level = k.exprs.node(sort).a
            if first:
                self.result_level = level
                self.is_not_zero = k.levels.is_not_zero(level)
            elif not k.levels.is_equivalent(level, self.result_level, k.names):
                raise rejection(
                    "mutually inductive types must live in the same universe"
                )
            self.ind_consts.append(
                k.exprs.const(name, self.levels.copy(), k.levels)
            )
            first = False

    def is_rec(self, k: Kernel) -> Bool:
        """Whether some constructor takes an argument whose type mentions
        a type being declared."""
        for t in self.types:
            for ctor_type in t.ctor_types:
                var c = ctor_type
                while _is_pi(k, c):
                    if self.has_ind_occ(k, k.exprs.binding_domain(c)):
                        return True
                    c = k.exprs.binding_body(c)
        return False

    def is_reflexive(self, mut k: Kernel) -> Bool:
        """Whether some constructor takes a function that returns a type
        being declared, as `Acc.intro` does."""
        for t in self.types:
            for ctor_type in t.ctor_types:
                var c = ctor_type
                while _is_pi(k, c):
                    var arg_type = k.exprs.binding_domain(c)
                    if _is_pi(k, arg_type) and self.has_ind_occ(k, arg_type):
                        return True
                    var local = _local_for(k, c)
                    c = k.exprs.instantiate1(k.exprs.binding_body(c), local)
        return False

    def declare_inductive_types(mut self, mut k: Kernel) raises:
        var rec = self.is_rec(k)
        var reflexive = self.is_reflexive(k)
        for idx in range(len(self.types)):
            ref t = self.types[idx]
            _check_name(k, t.name)
            var info = ConstantInfo(INDUCT, t.name, self.lparams.copy(), t.type)
            info.num_params = self.nparams
            info.num_indices = self.nindices[idx]
            info.all = self.ind_names.copy()
            info.ctors = t.ctor_names.copy()
            info.num_nested = 0
            info.is_rec = rec
            info.is_reflexive = reflexive
            k.constants[t.name] = info^

    def is_valid_ind_app_at(self, k: Kernel, t: Int, i: Int) -> Bool:
        """Whether `t` is `I As is`, where `I` is type number `i`, `As` are
        the declaration's parameters, and the indices `is` do not mention
        the types being declared."""
        var f = k.exprs.app_fn(t)
        var args = k.exprs.app_args(t)
        if not k.exprs.equal(f, self.ind_consts[i]):
            return False
        if len(args) != self.nparams + self.nindices[i]:
            return False
        for j in range(self.nparams):
            if not k.exprs.equal(self.params[j], args[j]):
                return False
        # An index that mentions a type being declared is unsound in
        # general: https://github.com/leanprover/lean4/issues/2125
        for j in range(self.nparams, len(args)):
            if self.has_ind_occ(k, args[j]):
                return False
        return True

    def is_valid_ind_app(self, k: Kernel, t: Int) -> Int:
        """The number of the type that `t` is a valid application of, or -1."""
        for i in range(len(self.types)):
            if self.is_valid_ind_app_at(k, t, i):
                return i
        return -1

    def is_rec_argument(self, mut k: Kernel, type: Int) raises -> Int:
        """If `type` is `(xs : As) → I ps is`, a recursive argument, the
        number of `I`. Otherwise -1."""
        var t = whnf(k, type)
        while _is_pi(k, t):
            var local = _local_for(k, t)
            t = whnf(k, k.exprs.instantiate1(k.exprs.binding_body(t), local))
        return self.is_valid_ind_app(k, t)

    def check_positivity(
        self, mut k: Kernel, type: Int, ctor: Int, arg_idx: Int
    ) raises:
        var t = whnf(k, type)
        if not self.has_ind_occ(k, t):
            return
        if _is_pi(k, t):
            if self.has_ind_occ(k, k.exprs.binding_domain(t)):
                raise rejection(
                    "arg #"
                    + String(arg_idx + 1)
                    + " of '"
                    + k.names.to_string(ctor)
                    + "' has a non positive occurrence of the datatypes"
                    " being declared"
                )
            var local = _local_for(k, t)
            self.check_positivity(
                k,
                k.exprs.instantiate1(k.exprs.binding_body(t), local),
                ctor,
                arg_idx,
            )
        elif self.is_valid_ind_app(k, t) == -1:
            raise rejection(
                "arg #"
                + String(arg_idx + 1)
                + " of '"
                + k.names.to_string(ctor)
                + "' contains a non valid occurrence of the datatypes being"
                " declared"
            )

    def check_constructors(mut self, mut k: Kernel) raises:
        for idx in range(len(self.types)):
            var seen = List[Int]()
            var ctor_names = self.types[idx].ctor_names.copy()
            var ctor_types = self.types[idx].ctor_types.copy()
            for c in range(len(ctor_names)):
                var n = ctor_names[c]
                if n in seen:
                    raise rejection(
                        "duplicate constructor name '"
                        + k.names.to_string(n)
                        + "'"
                    )
                seen.append(n)
                var t = ctor_types[c]
                _check_name(k, n)
                _check_no_fvar(k, n, t)
                _ = _check(k, t, self.lparams)
                var i = 0
                while _is_pi(k, t):
                    var domain = k.exprs.binding_domain(t)
                    if i < self.nparams:
                        if not is_def_eq(k, domain, self.param_type(k, i)):
                            raise rejection(
                                "arg #"
                                + String(i + 1)
                                + " of '"
                                + k.names.to_string(n)
                                + "' does not match inductive datatypes"
                                " parameters'"
                            )
                        t = k.exprs.instantiate1(
                            k.exprs.binding_body(t), self.params[i]
                        )
                    else:
                        var s = _ensure_type(k, domain)
                        var level = k.exprs.node(s).a
                        # A field may live in a universe no larger than
                        # the type's, unless the type is a proposition.
                        if not (
                            k.levels.is_geq(self.result_level, level, k.names)
                            or k.levels.normalizes_to_zero(self.result_level)
                        ):
                            raise rejection(
                                "universe level of type_of(arg #"
                                + String(i + 1)
                                + ") of '"
                                + k.names.to_string(n)
                                + "' is too big for the corresponding"
                                " inductive datatype"
                            )
                        self.check_positivity(k, domain, n, i)
                        var local = _local_for(k, t)
                        t = k.exprs.instantiate1(k.exprs.binding_body(t), local)
                    i += 1
                if not self.is_valid_ind_app_at(k, t, idx):
                    raise rejection(
                        "invalid return type for '" + k.names.to_string(n) + "'"
                    )

    def declare_constructors(mut self, mut k: Kernel) raises:
        for idx in range(len(self.types)):
            ref t = self.types[idx]
            for cidx in range(len(t.ctor_names)):
                var n = t.ctor_names[cidx]
                var type = t.ctor_types[cidx]
                var arity = 0
                var it = type
                while _is_pi(k, it):
                    it = k.exprs.binding_body(it)
                    arity += 1
                _check_name(k, n)
                var info = ConstantInfo(CTOR, n, self.lparams.copy(), type)
                info.induct = t.name
                info.cidx = cidx
                info.num_params = self.nparams
                info.num_fields = arity - self.nparams
                k.constants[n] = info^

    # --- The recursor -----------------------------------------------------

    def elim_only_at_universe_zero(mut self, mut k: Kernel) raises -> Bool:
        """Whether the recursor may only build proofs.

        A proposition is usually erased at run time, so pattern matching on
        a proof must not reveal which constructor built it. The exception is
        a proposition with at most one constructor, whose fields are proofs
        or appear in its type. `Eq` and `And` are such propositions. They
        may eliminate into any universe.
        """
        if self.is_not_zero:
            return False
        if len(self.types) > 1:
            return True
        var num_intros = len(self.types[0].ctor_names)
        if num_intros > 1:
            return True
        if num_intros == 0:
            return False
        var type = self.types[0].ctor_types[0]
        var i = 0
        var to_check = List[Int]()
        while _is_pi(k, type):
            var fvar = _local_for(k, type)
            if i >= self.nparams:
                var s = _ensure_type(k, k.exprs.binding_domain(type))
                if not k.levels.normalizes_to_zero(k.exprs.node(s).a):
                    to_check.append(fvar)
            type = k.exprs.instantiate1(k.exprs.binding_body(type), fvar)
            i += 1
        var result_args = k.exprs.app_args(type)
        for arg in to_check:
            var found = False
            for r in result_args:
                found = found or k.exprs.equal(r, arg)
            if not found:
                return True
        return False

    def init_elim_level(mut self, mut k: Kernel) raises:
        if self.elim_only_at_universe_zero(k):
            self.elim_level = k.levels.zero()
            return
        var u = k.names.parse("u")
        var i = 1
        while u in self.lparams:
            u = k.names.string(ANONYMOUS, "u_" + String(i))
            i += 1
        self.elim_level = k.levels.param(u)

    def init_k_target(mut self, k: Kernel):
        """Whether the recursor reduces even when the major premise is not
        a constructor, the K rule. It applies to a proposition with one
        constructor that has no fields, such as `Eq`."""
        self.k_target = (
            len(self.types) == 1
            and k.levels.normalizes_to_zero(self.result_level)
            and len(self.types[0].ctor_names) == 1
        )
        if not self.k_target:
            return
        var it = self.types[0].ctor_types[0]
        var i = 0
        while _is_pi(k, it):
            if i < self.nparams:
                it = k.exprs.binding_body(it)
            else:
                self.k_target = False
                break
            i += 1

    def get_i_indices(self, k: Kernel, t: Int, mut indices: List[Int]) raises -> Int:
        var r = self.is_valid_ind_app(k, t)
        if r == -1:
            unsupported("an inductive type that Lean does not expect")
        var args = k.exprs.app_args(t)
        for i in range(self.nparams, len(args)):
            indices.append(args[i])
        return r

    def ctor_fields(
        self, mut k: Kernel, ctor_type: Int, mut b_u: List[Int], mut u: List[Int]
    ) raises -> Int:
        """Open the constructor type over the parameters. Put its fields in
        `b_u`, and the recursive ones also in `u`. Return the result type."""
        var t = ctor_type
        var i = 0
        while _is_pi(k, t):
            var body = k.exprs.binding_body(t)
            if i < self.nparams:
                t = k.exprs.instantiate1(body, self.params[i])
            else:
                var l = _local_for(k, t)
                b_u.append(l)
                if self.is_rec_argument(k, k.exprs.binding_domain(t)) != -1:
                    u.append(l)
                t = k.exprs.instantiate1(body, l)
            i += 1
        return t

    def mk_rec_infos(mut self, mut k: Kernel) raises:
        """Create the motives, indices and major premises, then the minor
        premises, one for each constructor."""
        for d_idx in range(len(self.types)):
            var info = RecInfo()
            var t = whnf(k, self.types[d_idx].type)
            var i = 0
            while _is_pi(k, t):
                var body = k.exprs.binding_body(t)
                if i < self.nparams:
                    t = k.exprs.instantiate1(body, self.params[i])
                else:
                    var idx = _local_for(k, t)
                    info.indices.append(idx)
                    t = k.exprs.instantiate1(body, idx)
                i += 1
                t = whnf(k, t)
            var major_type = k.exprs.mk_app(
                k.exprs.mk_app(self.ind_consts[d_idx], self.params), info.indices
            )
            info.major = k.mk_local_decl(k.names.parse("t"), major_type)
            var c_ty = k.exprs.sort(self.elim_level, k.levels)
            c_ty = k.mk_binding(False, [info.major], c_ty)
            c_ty = k.mk_binding(False, info.indices, c_ty)
            var c_name = k.names.parse("motive")
            if len(self.types) > 1:
                c_name = k.names.parse("motive_" + String(d_idx + 1))
            info.motive = k.mk_local_decl(c_name, c_ty)
            self.rec_infos.append(info^)
        for d_idx in range(len(self.types)):
            var ind_name = self.types[d_idx].name
            var ctor_names = self.types[d_idx].ctor_names.copy()
            var ctor_types = self.types[d_idx].ctor_types.copy()
            for c in range(len(ctor_names)):
                var b_u = List[Int]()
                var u = List[Int]()
                var t = self.ctor_fields(k, ctor_types[c], b_u, u)
                var it_indices = List[Int]()
                var it_idx = self.get_i_indices(k, t, it_indices)
                var c_app = k.exprs.mk_app(self.rec_infos[it_idx].motive, it_indices)
                var intro = k.exprs.const(ctor_names[c], self.levels.copy(), k.levels)
                var intro_app = k.exprs.mk_app(k.exprs.mk_app(intro, self.params), b_u)
                c_app = k.exprs.app(c_app, intro_app)
                # One induction hypothesis for each recursive field.
                var v = List[Int]()
                for u_i in u:
                    var u_i_ty = whnf(k, infer(k, u_i, True))
                    var xs = List[Int]()
                    while _is_pi(k, u_i_ty):
                        var x = _local_for(k, u_i_ty)
                        xs.append(x)
                        u_i_ty = whnf(
                            k, k.exprs.instantiate1(k.exprs.binding_body(u_i_ty), x)
                        )
                    var u_indices = List[Int]()
                    var u_idx = self.get_i_indices(k, u_i_ty, u_indices)
                    var ih = k.exprs.mk_app(self.rec_infos[u_idx].motive, u_indices)
                    ih = k.exprs.app(ih, k.exprs.mk_app(u_i, xs))
                    var ih_ty = k.mk_binding(False, xs, ih)
                    var ih_name = k.names.append_after(
                        k.fvar_names[k.exprs.node(u_i).a], "_ih"
                    )
                    v.append(k.mk_local_decl(ih_name, ih_ty))
                var minor_ty = k.mk_binding(
                    False, b_u, k.mk_binding(False, v, c_app)
                )
                var minor_name = k.names.replace_prefix(
                    ctor_names[c], ind_name, ANONYMOUS
                )
                var minor = k.mk_local_decl(minor_name, minor_ty)
                self.rec_infos[d_idx].minors.append(minor)

    def rec_levels(self, k: Kernel) -> List[Int]:
        var out = List[Int]()
        if k.levels.nodes[self.elim_level].kind == PARAM:
            out.append(self.elim_level)
        for l in self.levels:
            out.append(l)
        return out^

    def rec_lparams(self, k: Kernel) -> List[Int]:
        var out = List[Int]()
        var n = k.levels.nodes[self.elim_level]
        if n.kind == PARAM:
            out.append(n.a)
        for l in self.lparams:
            out.append(l)
        return out^

    def motives(self) -> List[Int]:
        var out = List[Int]()
        for info in self.rec_infos:
            out.append(info.motive)
        return out^

    def all_minors(self) -> List[Int]:
        var out = List[Int]()
        for info in self.rec_infos:
            for m in info.minors:
                out.append(m)
        return out^

    def mk_rec_rules(
        mut self,
        mut k: Kernel,
        d_idx: Int,
        cs: List[Int],
        minors: List[Int],
        mut minor_idx: Int,
    ) raises -> List[RecRule]:
        """The computation rule for each constructor of type `d_idx`:
        the recursor applied to a constructor reduces to the minor
        premise, applied to the fields and to recursive calls."""
        var lvls = self.rec_levels(k)
        var rules = List[RecRule]()
        var ctor_names = self.types[d_idx].ctor_names.copy()
        var ctor_types = self.types[d_idx].ctor_types.copy()
        for c in range(len(ctor_names)):
            var b_u = List[Int]()
            var u = List[Int]()
            _ = self.ctor_fields(k, ctor_types[c], b_u, u)
            var v = List[Int]()
            for u_i in u:
                var u_i_ty = whnf(k, infer(k, u_i, True))
                var xs = List[Int]()
                while _is_pi(k, u_i_ty):
                    var x = _local_for(k, u_i_ty)
                    xs.append(x)
                    u_i_ty = whnf(
                        k, k.exprs.instantiate1(k.exprs.binding_body(u_i_ty), x)
                    )
                var it_indices = List[Int]()
                var it_idx = self.get_i_indices(k, u_i_ty, it_indices)
                var rec = k.exprs.const(
                    rec_name(k, self.types[it_idx].name), lvls.copy(), k.levels
                )
                var rec_app = k.exprs.mk_app(rec, self.params)
                rec_app = k.exprs.mk_app(rec_app, cs)
                rec_app = k.exprs.mk_app(rec_app, minors)
                rec_app = k.exprs.mk_app(rec_app, it_indices)
                rec_app = k.exprs.app(rec_app, k.exprs.mk_app(u_i, xs))
                v.append(k.mk_binding(True, xs, rec_app))
            var e_app = k.exprs.mk_app(k.exprs.mk_app(minors[minor_idx], b_u), v)
            var rhs = k.mk_binding(True, b_u, e_app)
            rhs = k.mk_binding(True, minors, rhs)
            rhs = k.mk_binding(True, cs, rhs)
            rhs = k.mk_binding(True, self.params, rhs)
            rules.append(RecRule(ctor_names[c], len(b_u), rhs))
            minor_idx += 1
        return rules^

    def declare_recursors(mut self, mut k: Kernel) raises:
        var cs = self.motives()
        var minors = self.all_minors()
        var minor_idx = 0
        for d_idx in range(len(self.types)):
            var motive = self.rec_infos[d_idx].motive
            var indices = self.rec_infos[d_idx].indices.copy()
            var major = self.rec_infos[d_idx].major
            # rec : (params) → (motives) → (minors) → (indices) →
            #       (t : I params indices) → motive indices t
            var c_app = k.exprs.app(k.exprs.mk_app(motive, indices), major)
            var rec_ty = k.mk_binding(False, [major], c_app)
            rec_ty = k.mk_binding(False, indices, rec_ty)
            rec_ty = k.mk_binding(False, minors, rec_ty)
            rec_ty = k.mk_binding(False, cs, rec_ty)
            rec_ty = k.mk_binding(False, self.params, rec_ty)
            var rules = self.mk_rec_rules(k, d_idx, cs, minors, minor_idx)
            var name = rec_name(k, self.types[d_idx].name)
            _check_name(k, name)
            var info = ConstantInfo(REC, name, self.rec_lparams(k), rec_ty)
            info.all = self.ind_names.copy()
            info.num_params = self.nparams
            info.num_indices = self.nindices[d_idx]
            info.num_motives = len(cs)
            info.num_minors = len(minors)
            info.rules = rules^
            info.k = self.k_target
            k.constants[name] = info^

    def check_recursors(mut self, mut k: Kernel) raises:
        """Check that each recursor is well typed and that each computation
        rule preserves types. Lean adds this check defensively."""
        var cs = self.motives()
        var minors = self.all_minors()
        for d_idx in range(len(self.types)):
            var name = rec_name(k, self.types[d_idx].name)
            var info = k.get(name)
            _ = _check(k, info.type, self.rec_lparams(k))
            var rec_pre = k.exprs.const(name, self.rec_levels(k), k.levels)
            rec_pre = k.exprs.mk_app(rec_pre, self.params)
            rec_pre = k.exprs.mk_app(rec_pre, cs)
            rec_pre = k.exprs.mk_app(rec_pre, minors)
            var ctor_names = self.types[d_idx].ctor_names.copy()
            var ctor_types = self.types[d_idx].ctor_types.copy()
            for c in range(len(ctor_names)):
                var b_u = List[Int]()
                var t = ctor_types[c]
                var i = 0
                while _is_pi(k, t):
                    var body = k.exprs.binding_body(t)
                    if i < self.nparams:
                        t = k.exprs.instantiate1(body, self.params[i])
                    else:
                        var l = _local_for(k, t)
                        b_u.append(l)
                        t = k.exprs.instantiate1(body, l)
                    i += 1
                var it_indices = List[Int]()
                _ = self.get_i_indices(k, t, it_indices)
                var intro = k.exprs.const(ctor_names[c], self.levels.copy(), k.levels)
                var intro_app = k.exprs.mk_app(k.exprs.mk_app(intro, self.params), b_u)
                var lhs = k.exprs.app(k.exprs.mk_app(rec_pre, it_indices), intro_app)
                var expected = infer(k, lhs, True)
                var reduct = whnf(k, lhs)
                var actual = infer(k, reduct, True)
                if not is_def_eq(k, actual, expected):
                    raise rejection(
                        "generated recursor computation rule for '"
                        + k.names.to_string(ctor_names[c])
                        + "' is not type-preserving"
                    )


def add_inductive(
    mut k: Kernel, var lparams: List[Int], nparams: Int, var types: List[IndType]
) raises:
    """Check a mutual inductive declaration and add its types,
    constructors and recursors to the environment."""
    k.safety = SAFE
    k.eager_reduce = False
    k.check_lparams = False
    for t in types:
        _check_no_fvar(k, t.name, t.type)
        _check_no_nested_aux(k, t.name, t.type)
        for c in range(len(t.ctor_names)):
            _check_no_fvar(k, t.ctor_names[c], t.ctor_types[c])
            _check_no_nested_aux(k, t.ctor_names[c], t.ctor_types[c])

    var ind_names = List[Int]()
    for t in types:
        ind_names.append(t.name)
    var lvls = List[Int]()
    for l in lparams:
        lvls.append(k.levels.param(l))
    for t in types:
        for ctor_type in t.ctor_types:
            _check_uniform(k, ctor_type, 0, ind_names, nparams, lvls)

    if len(types) == 0:
        raise rejection(
            "invalid empty (mutual) inductive datatype declaration, it must"
            " contain at least one inductive type."
        )
    _ = _get_params(k, types[0].type, nparams)
    for t in types:
        for ctor_type in t.ctor_types:
            var rest = _get_params(k, ctor_type, nparams)
            _find_nested(k, rest, ind_names)

    for i in range(len(lparams)):
        for j in range(i + 1, len(lparams)):
            if lparams[i] == lparams[j]:
                raise rejection(
                    "failed to add declaration to environment, duplicate"
                    " universe level parameter: '"
                    + k.names.to_string(lparams[i])
                    + "'"
                )
    var d = Inductive(lparams^, nparams, types^)
    d.check_inductive_types(k)
    d.declare_inductive_types(k)
    d.check_constructors(k)
    d.declare_constructors(k)
    d.init_elim_level(k)
    d.init_k_target(k)
    d.mk_rec_infos(k)
    d.declare_recursors(k)
    d.check_recursors(k)
