"""Type inference, reduction and definitional equality.

This is the heart of the kernel. Three operations call each other:

- `infer` computes the type of an expression and, unless it is told to
  trust the input, checks that the expression is well typed.
- `whnf` reduces an expression until its outermost form is exposed: a
  binder, a sort, a constant that cannot unfold, or an application stuck on
  a free variable.
- `is_def_eq` decides whether two expressions are equal by computation.

The functions follow Lean's `src/kernel/type_checker.cpp` closely, in the
same order and with the same names. Lean also keeps caches of earlier
results. They change how fast the kernel runs, not what it answers, so
simplek leaves them out.

Inductive types, quotients and literals each have a module of their own.
The reduction rules for them are here, because they call `whnf`.
"""

from kernel.errors import rejection
from kernel.environment import (
    Kernel,
    ConstantInfo,
    CTOR,
    DEFN,
    INDUCT,
    HINT_ABBREV,
    HINT_OPAQUE,
    HINT_REGULAR,
    PARTIAL,
    QUOT,
    REC,
    SAFE,
    UNSAFE,
)
from kernel.expr import (
    APP,
    BVAR,
    CONST,
    FVAR,
    LAM,
    LET,
    MDATA,
    NAT_LIT,
    NO_EXPR,
    PI,
    PROJ,
    SORT,
    STR_LIT,
    sublist,
)
from kernel.literals import (
    check_nat_size,
    is_nat_lit_ext,
    nat_binop,
    nat_lit_to_constructor,
    nat_value,
    mk_nat_lit,
    string_lit_to_constructor,
)
from kernel.nat import BigNat, add, sub

comptime L_FALSE = 0
comptime L_TRUE = 1
comptime L_UNDEF = 2

comptime CONTINUE = 0
comptime DEF_UNKNOWN = 1
comptime DEF_EQUAL = 2
comptime DEF_DIFF = 3


def unsupported(what: String) raises:
    raise Error("unsupported: " + what)


def _lbool(b: Bool) -> Int:
    return L_TRUE if b else L_FALSE


# --- Small queries ---------------------------------------------------------


def is_const_named(k: Kernel, e: Int, name: Int) -> Bool:
    var n = k.exprs.node(e)
    return n.kind == CONST and n.a == name


def is_plain_const(k: Kernel, e: Int, name: Int) -> Bool:
    """`e` is the constant `name` with no universe levels."""
    return is_const_named(k, e, name) and len(k.exprs.levels_of(e)) == 0


def instantiate_type_lparams(
    mut k: Kernel, info: ConstantInfo, us: List[Int]
) -> Int:
    if len(us) == 0:
        return info.type
    return k.exprs.instantiate_lparams(info.type, info.lparams, us, k.levels)


def instantiate_value_lparams(
    mut k: Kernel, info: ConstantInfo, us: List[Int]
) -> Int:
    if len(us) == 0:
        return info.value
    return k.exprs.instantiate_lparams(info.value, info.lparams, us, k.levels)


def is_non_rec_structure(k: Kernel, name: Int) -> Bool:
    """An inductive type with one constructor, no indices, and no
    recursive occurrences, such as `Prod` or `Unit`."""
    var found = k.find(name)
    if not found:
        return False
    ref info = found.value()
    return (
        info.kind == INDUCT
        and len(info.ctors) == 1
        and info.num_indices == 0
        and not info.is_rec
    )


# --- Type inference --------------------------------------------------------


def ensure_sort(mut k: Kernel, e: Int, source: Int) raises -> Int:
    """Return `e` as a sort, reducing it if needed."""
    if k.exprs.kind(e) == SORT:
        return e
    var r = whnf(k, e)
    if k.exprs.kind(r) == SORT:
        return r
    raise rejection("type expected: " + k.show(source))


def ensure_pi(mut k: Kernel, e: Int, source: Int) raises -> Int:
    """Return `e` as a function type, reducing it if needed."""
    if k.exprs.kind(e) == PI:
        return e
    var r = whnf(k, e)
    if k.exprs.kind(r) == PI:
        return r
    raise rejection("function expected: " + k.show(source))


def check_level(k: Kernel, l: Int) raises:
    if not k.check_lparams:
        return
    var missing = k.levels.undefined_param(l, k.lparams)
    if missing != -1:
        raise rejection(
            "invalid reference to undefined universe level parameter '"
            + k.names.to_string(missing)
            + "'"
        )


def check(mut k: Kernel, e: Int, lparams: List[Int]) raises -> Int:
    """Type check `e`, a closed term that may use only the universe
    parameters `lparams`, and return its type."""
    k.lparams = lparams.copy()
    k.check_lparams = True
    var t = infer(k, e, False)
    k.check_lparams = False
    return t


def infer(mut k: Kernel, e: Int, infer_only: Bool) raises -> Int:
    """The type of `e`. With `infer_only`, `e` is trusted to be well typed
    and only enough work is done to compute its type."""
    if k.exprs.has_loose_bvars(e):
        raise rejection(
            "type checker does not support loose bound variables, replace"
            " them with free variables before invoking it"
        )
    var n = k.exprs.node(e)
    if n.kind == NAT_LIT:
        # Bound the literals that enter the kernel, as `reduce_nat` bounds
        # the ones that it computes.
        check_nat_size(k, nat_value(k, e).size_in_bytes())
        return k.exprs.const(k.builtins.nat, [], k.levels)
    if n.kind == STR_LIT:
        return k.exprs.const(k.builtins.string, [], k.levels)
    if n.kind == MDATA:
        return infer(k, n.a, infer_only)
    if n.kind == PROJ:
        return infer_proj(k, e, infer_only)
    if n.kind == FVAR:
        return k.fvar_type(e)
    if n.kind == SORT:
        if not infer_only:
            check_level(k, n.a)
        return k.exprs.sort(k.levels.succ(n.a), k.levels)
    if n.kind == CONST:
        return infer_constant(k, e, infer_only)
    if n.kind == LAM:
        return infer_lambda(k, e, infer_only)
    if n.kind == PI:
        return infer_pi(k, e, infer_only)
    if n.kind == APP:
        return infer_app(k, e, infer_only)
    if n.kind == LET:
        return infer_let(k, e, infer_only)
    raise rejection("unexpected expression")


def infer_constant(mut k: Kernel, e: Int, infer_only: Bool) raises -> Int:
    var name = k.exprs.node(e).a
    var info = k.get(name)
    var us = k.exprs.levels_of(e)
    if len(info.lparams) != len(us):
        raise rejection(
            String(
                "incorrect number of universe levels parameters for '",
                k.names.to_string(name),
                "', #",
                len(info.lparams),
                " expected, #",
                len(us),
                " provided",
            )
        )
    if not infer_only:
        var is_unsafe = (
            info.safety == UNSAFE if info.kind == DEFN else info.is_unsafe
        )
        if is_unsafe and k.safety != UNSAFE:
            raise rejection(
                "invalid declaration, it uses unsafe declaration '"
                + k.names.to_string(name)
                + "'"
            )
        if info.kind == DEFN and info.safety == PARTIAL and k.safety == SAFE:
            raise rejection(
                "invalid declaration, safe declaration must not contain"
                " partial declaration '"
                + k.names.to_string(name)
                + "'"
            )
        for u in us:
            check_level(k, u)
    return instantiate_type_lparams(k, info, us)


def infer_lambda(mut k: Kernel, e: Int, infer_only: Bool) raises -> Int:
    # Open each binder with a fresh free variable, infer the type of the
    # body, then close the result back up as a Pi type.
    var fvars = List[Int]()
    var cur = e
    while k.exprs.kind(cur) == LAM:
        var n = k.exprs.node(cur)
        var d = k.exprs.instantiate_rev(n.b, fvars)
        if not infer_only:
            _ = ensure_sort(k, infer(k, d, infer_only), d)
        fvars.append(k.mk_local_decl(n.a, d))
        cur = n.c
    var r = infer(k, k.exprs.instantiate_rev(cur, fvars), infer_only)
    r = k.exprs.cheap_beta_reduce(r)
    return k.mk_binding(False, fvars, r)


def infer_pi(mut k: Kernel, e: Int, infer_only: Bool) raises -> Int:
    # The type of `(x : A) → B` is `Sort (imax u v)`, where `A : Sort u`
    # and `B : Sort v`.
    var fvars = List[Int]()
    var us = List[Int]()
    var cur = e
    while k.exprs.kind(cur) == PI:
        var n = k.exprs.node(cur)
        var d = k.exprs.instantiate_rev(n.b, fvars)
        var t1 = ensure_sort(k, infer(k, d, infer_only), d)
        us.append(k.exprs.node(t1).a)
        fvars.append(k.mk_local_decl(n.a, d))
        cur = n.c
    var body = k.exprs.instantiate_rev(cur, fvars)
    var s = ensure_sort(k, infer(k, body, infer_only), body)
    var r = k.exprs.node(s).a
    var i = len(us)
    while i > 0:
        i -= 1
        r = k.levels.mk_imax(us[i], r)
    return k.exprs.sort(r, k.levels)


def is_eager_reduce(k: Kernel, e: Int) -> Bool:
    """`eagerReduce _ _` marks an argument whose type check should reduce
    eagerly, even under free variables."""
    return (
        is_const_named(k, k.exprs.app_fn(e), k.builtins.eager_reduce)
        and k.exprs.num_args(e) == 2
    )


def infer_app(mut k: Kernel, e: Int, infer_only: Bool) raises -> Int:
    var n = k.exprs.node(e)
    if not infer_only:
        var f_type = ensure_pi(k, infer(k, n.a, infer_only), e)
        var a_type = infer(k, n.b, infer_only)
        var d_type = k.exprs.binding_domain(f_type)
        var ok: Bool
        if is_eager_reduce(k, n.b):
            var saved = k.eager_reduce
            k.eager_reduce = True
            try:
                ok = is_def_eq(k, a_type, d_type)
            finally:
                k.eager_reduce = saved
        else:
            ok = is_def_eq(k, a_type, d_type)
        if not ok:
            raise rejection(
                "application type mismatch: "
                + k.show(e)
                + "\nargument has type "
                + k.show(a_type)
                + "\nbut is expected to have type "
                + k.show(d_type)
            )
        # The result type may mention the argument: substitute it.
        return k.exprs.instantiate1(k.exprs.binding_body(f_type), n.b)
    # Trusting the input, skip the argument checks and peel off one Pi per
    # argument, substituting the arguments in batches.
    var args = k.exprs.app_args(e)
    var f_type = infer(k, k.exprs.app_fn(e), True)
    var j = 0
    for i in range(len(args)):
        if k.exprs.kind(f_type) == PI:
            f_type = k.exprs.binding_body(f_type)
        else:
            f_type = k.exprs.instantiate_rev(f_type, sublist(args, j, i))
            f_type = ensure_pi(k, f_type, e)
            f_type = k.exprs.binding_body(f_type)
            j = i
    return k.exprs.instantiate_rev(f_type, sublist(args, j, len(args)))


def infer_let(mut k: Kernel, e: Int, infer_only: Bool) raises -> Int:
    var fvars = List[Int]()
    var cur = e
    while k.exprs.kind(cur) == LET:
        var n = k.exprs.node(cur)
        var type = k.exprs.instantiate_rev(n.b, fvars)
        var value = k.exprs.instantiate_rev(n.c, fvars)
        if not infer_only:
            _ = ensure_sort(k, infer(k, type, infer_only), type)
            var value_type = infer(k, value, infer_only)
            if not is_def_eq(k, value_type, type):
                raise rejection(
                    "let-declaration type mismatch '"
                    + k.names.to_string(n.a)
                    + "'"
                )
        fvars.append(k.mk_local_decl(n.a, type, value))
        cur = n.d
    var r = infer(k, k.exprs.instantiate_rev(cur, fvars), infer_only)
    r = k.exprs.cheap_beta_reduce(r)
    return k.mk_binding(False, fvars, r, remove_dead_let=True)


def infer_proj(mut k: Kernel, e: Int, infer_only: Bool) raises -> Int:
    """The type of field `idx` of a value of structure type `S`.

    Walk the constructor's type: instantiate the structure's parameters,
    then skip `idx` fields, replacing each earlier field that later types
    depend on by its own projection.
    """
    var n = k.exprs.node(e)
    var struct_name = n.a
    var idx = n.b
    var c = n.c
    var invalid = "invalid projection " + k.show(e)
    var type = whnf(k, infer(k, c, infer_only))
    var args = k.exprs.app_args(type)
    var head = k.exprs.app_fn(type)
    if k.exprs.kind(head) != CONST or k.exprs.node(head).a != struct_name:
        raise rejection(invalid)
    var found = k.find(struct_name)
    if not found or found.value().kind != INDUCT:
        raise rejection(invalid)
    var info = found.value().copy()
    if (
        len(info.ctors) != 1
        or len(args) != info.num_params + info.num_indices
    ):
        raise rejection(invalid)
    var ctor = k.get(info.ctors[0])
    var r = instantiate_type_lparams(k, ctor, k.exprs.levels_of(head))
    for i in range(info.num_params):
        r = whnf(k, r)
        if k.exprs.kind(r) != PI:
            raise rejection(invalid)
        r = k.exprs.instantiate1(k.exprs.binding_body(r), args[i])
    var is_prop_type = is_prop(k, type)
    for i in range(idx):
        r = whnf(k, r)
        if k.exprs.kind(r) != PI:
            raise rejection(invalid)
        var body = k.exprs.binding_body(r)
        if k.exprs.has_loose_bvars(body):
            # A proof cannot be projected to data that later fields use.
            if is_prop_type and not is_prop(k, k.exprs.binding_domain(r)):
                raise rejection(invalid)
            r = k.exprs.instantiate1(body, k.exprs.proj(struct_name, i, c))
        else:
            r = body
    r = whnf(k, r)
    if k.exprs.kind(r) != PI:
        raise rejection(invalid)
    r = k.exprs.binding_domain(r)
    if is_prop_type and not is_prop(k, r):
        raise rejection(invalid)
    return r


def is_prop(mut k: Kernel, e: Int) raises -> Bool:
    """Whether the type `e` is a proposition, that is `e : Prop`.

    The level is compared with zero after normalizing: `imax 1 0` denotes
    `Prop` too.
    """
    var s = ensure_sort(k, infer(k, e, True), e)
    return k.levels.normalizes_to_zero(k.exprs.node(s).a)


# --- Reduction -------------------------------------------------------------


def quot_reduce_rec(mut k: Kernel, e: Int) raises -> Int:
    """`Quot.lift f h (Quot.mk r a) ⟶ f a`, and likewise for `Quot.ind`."""
    var f = k.exprs.app_fn(e)
    if k.exprs.kind(f) != CONST:
        return NO_EXPR
    var name = k.exprs.node(f).a
    var mk_pos: Int
    if name == k.builtins.quot_lift:
        mk_pos = 5
    elif name == k.builtins.quot_ind:
        mk_pos = 4
    else:
        return NO_EXPR
    var args = k.exprs.app_args(e)
    if len(args) <= mk_pos:
        return NO_EXPR
    var mk = whnf(k, args[mk_pos])
    var mk_fn = k.exprs.app_fn(mk)
    if not is_const_named(k, mk_fn, k.builtins.quot_mk) or k.exprs.num_args(mk) != 3:
        return NO_EXPR
    var r = k.exprs.app(args[3], k.exprs.node(mk).b)
    return k.exprs.mk_app(r, args, mk_pos + 1)


def major_induct(k: Kernel, rec: ConstantInfo) -> Int:
    """The inductive type of a recursor's major premise."""
    var t = rec.type
    for _ in range(major_idx(rec)):
        t = k.exprs.binding_body(t)
    var f = k.exprs.app_fn(k.exprs.binding_domain(t))
    return k.exprs.node(f).a


def major_idx(rec: ConstantInfo) -> Int:
    return rec.num_params + rec.num_motives + rec.num_minors + rec.num_indices


def _rec_whnf(mut k: Kernel, e: Int, cheap_rec: Bool, cheap_proj: Bool) raises -> Int:
    if cheap_rec:
        return whnf_core(k, e, cheap_rec, cheap_proj)
    return whnf(k, e)


def first_ctor(k: Kernel, induct: Int) -> Optional[ConstantInfo]:
    var info = k.find(induct)
    if not info or info.value().kind != INDUCT or len(info.value().ctors) == 0:
        return None
    return k.find(info.value().ctors[0])


def mk_nullary_ctor(mut k: Kernel, type: Int, nparams: Int) -> Int:
    """For `type = I ps is`, the term `c ps`, where `c` is the first
    constructor of `I`."""
    var d = k.exprs.app_fn(type)
    if k.exprs.kind(d) != CONST:
        return NO_EXPR
    var ctor = first_ctor(k, k.exprs.node(d).a)
    if not ctor:
        return NO_EXPR
    var args = k.exprs.app_args(type)
    var c = k.exprs.const(ctor.value().name, k.exprs.levels_of(d), k.levels)
    return k.exprs.mk_app(c, sublist(args, 0, min(nparams, len(args))))


def to_ctor_when_k(
    mut k: Kernel, rec: ConstantInfo, e: Int, cheap_rec: Bool, cheap_proj: Bool
) raises -> Int:
    """The K rule. A proof `h : Eq a a` is not syntactically `Eq.refl a`,
    but it may be replaced by `Eq.refl a`, since all proofs of a
    proposition are equal. This lets `Eq.rec` reduce on any such proof."""
    var app_type = _rec_whnf(k, infer(k, e, True), cheap_rec, cheap_proj)
    var i = k.exprs.app_fn(app_type)
    if k.exprs.kind(i) != CONST or k.exprs.node(i).a != major_induct(k, rec):
        return e
    var new_ctor_app = mk_nullary_ctor(k, app_type, rec.num_params)
    if new_ctor_app == NO_EXPR:
        return e
    var new_type = infer(k, new_ctor_app, True)
    if not is_def_eq(k, app_type, new_type):
        return e
    return new_ctor_app


def is_constructor_app(k: Kernel, e: Int) -> Bool:
    var f = k.exprs.app_fn(e)
    if k.exprs.kind(f) != CONST:
        return False
    var info = k.find(k.exprs.node(f).a)
    return Bool(info) and info.value().kind == CTOR


def expand_eta_struct(mut k: Kernel, e_type: Int, e: Int) -> Int:
    """Structure eta: `e` equals `S.mk e.1 … e.n`."""
    var i = k.exprs.app_fn(e_type)
    if k.exprs.kind(i) != CONST:
        return e
    var ctor = first_ctor(k, k.exprs.node(i).a)
    if not ctor:
        return e
    ref c = ctor.value()
    var args = k.exprs.app_args(e_type)
    var result = k.exprs.mk_app(
        k.exprs.const(c.name, k.exprs.levels_of(i), k.levels),
        sublist(args, 0, min(c.num_params, len(args))),
    )
    for j in range(c.num_fields):
        result = k.exprs.app(result, k.exprs.proj(k.exprs.node(i).a, j, e))
    return result


def to_ctor_when_structure(
    mut k: Kernel, induct: Int, e: Int, cheap_rec: Bool, cheap_proj: Bool
) raises -> Int:
    """If `e` has a structure type but is not a constructor application,
    expand it to `S.mk e.1 … e.n`, so that a recursor can reduce on it."""
    if not is_non_rec_structure(k, induct) or is_constructor_app(k, e):
        return e
    var e_type = _rec_whnf(k, infer(k, e, True), cheap_rec, cheap_proj)
    if not is_const_named(k, k.exprs.app_fn(e_type), induct):
        return e
    if is_prop(k, e_type):
        return e
    return expand_eta_struct(k, e_type, e)


def inductive_reduce_rec(
    mut k: Kernel, e: Int, cheap_rec: Bool, cheap_proj: Bool
) raises -> Int:
    """Iota reduction: a recursor applied to a constructor reduces by the
    constructor's computation rule."""
    var rec_fn = k.exprs.app_fn(e)
    if k.exprs.kind(rec_fn) != CONST:
        return NO_EXPR
    var found = k.find(k.exprs.node(rec_fn).a)
    if not found or found.value().kind != REC:
        return NO_EXPR
    var rec = found.value().copy()
    var rec_args = k.exprs.app_args(e)
    var midx = major_idx(rec)
    if midx >= len(rec_args):
        return NO_EXPR
    var major = rec_args[midx]
    if rec.k:
        major = to_ctor_when_k(k, rec, major, cheap_rec, cheap_proj)
    major = _rec_whnf(k, major, cheap_rec, cheap_proj)
    if k.exprs.kind(major) == NAT_LIT:
        major = nat_lit_to_constructor(k, major)
    elif k.exprs.kind(major) == STR_LIT:
        major = _rec_whnf(
            k, string_lit_to_constructor(k, major), cheap_rec, cheap_proj
        )
    else:
        major = to_ctor_when_structure(
            k, major_induct(k, rec), major, cheap_rec, cheap_proj
        )
    var major_fn = k.exprs.app_fn(major)
    if k.exprs.kind(major_fn) != CONST:
        return NO_EXPR
    var rule_idx = -1
    for i in range(len(rec.rules)):
        if rec.rules[i].ctor == k.exprs.node(major_fn).a:
            rule_idx = i
            break
    if rule_idx == -1:
        return NO_EXPR
    ref rule = rec.rules[rule_idx]
    var major_args = k.exprs.app_args(major)
    if rule.num_fields > len(major_args):
        return NO_EXPR
    var us = k.exprs.levels_of(rec_fn)
    if len(us) != len(rec.lparams):
        return NO_EXPR
    var rhs = k.exprs.instantiate_lparams(rule.rhs, rec.lparams, us, k.levels)
    # Apply the parameters, motives and minor premises.
    rhs = k.exprs.mk_app(
        rhs, sublist(rec_args, 0, rec.num_params + rec.num_motives + rec.num_minors)
    )
    # Apply the constructor's fields. A constructor of a nested inductive
    # type may have a different number of parameters than the recursor.
    var nparams = len(major_args) - rule.num_fields
    rhs = k.exprs.mk_app(rhs, sublist(major_args, nparams, len(major_args)))
    # Apply any arguments after the major premise.
    return k.exprs.mk_app(rhs, rec_args, midx + 1)


def reduce_recursor(
    mut k: Kernel, e: Int, cheap_rec: Bool, cheap_proj: Bool
) raises -> Int:
    """Apply a recursor or quotient computation rule to `e`, if one fits."""
    if k.quot_initialized:
        var r = quot_reduce_rec(k, e)
        if r != NO_EXPR:
            return r
    return inductive_reduce_rec(k, e, cheap_rec, cheap_proj)


def reduce_proj_core(mut k: Kernel, c: Int, struct_name: Int, idx: Int) raises -> Int:
    """If `c` is a constructor application, return its field `idx`."""
    var ctor_app = c
    if k.exprs.kind(c) == STR_LIT:
        ctor_app = whnf(k, string_lit_to_constructor(k, c))
    var mk = k.exprs.app_fn(ctor_app)
    if k.exprs.kind(mk) != CONST:
        return NO_EXPR
    var found = k.find(k.exprs.node(mk).a)
    if not found or found.value().kind != CTOR:
        return NO_EXPR
    ref info = found.value()
    if info.induct != struct_name:
        return NO_EXPR
    var args = k.exprs.app_args(ctor_app)
    if info.num_params + idx < len(args):
        return args[info.num_params + idx]
    return NO_EXPR


def reduce_proj(mut k: Kernel, e: Int, cheap_rec: Bool, cheap_proj: Bool) raises -> Int:
    var n = k.exprs.node(e)
    var c: Int
    if cheap_proj:
        c = whnf_core(k, n.c, cheap_rec, cheap_proj)
    else:
        c = whnf(k, n.c)
    return reduce_proj_core(k, c, n.a, n.b)


def whnf_core(
    mut k: Kernel, e: Int, cheap_rec: Bool = False, cheap_proj: Bool = False
) raises -> Int:
    """Weak head normal form without unfolding definitions.

    This performs beta (apply a lambda), zeta (inline a `let`), projection
    and recursor reduction. With `cheap_rec` or `cheap_proj`, the major
    premise of a recursor or projection is only reduced with `whnf_core`
    itself. It returns `e` itself, the same ID, when nothing changes.
    """
    var n = k.exprs.node(e)
    var kind = n.kind
    if kind == MDATA:
        return whnf_core(k, n.a, cheap_rec, cheap_proj)
    if kind == FVAR:
        var value = k.fvar_value(e)
        if value == NO_EXPR:
            return e
        return whnf_core(k, value, cheap_rec, cheap_proj)
    if kind == PROJ:
        var m = reduce_proj(k, e, cheap_rec, cheap_proj)
        if m == NO_EXPR:
            return e
        return whnf_core(k, m, cheap_rec, cheap_proj)
    if kind == LET:
        return whnf_core(
            k, k.exprs.instantiate1(n.d, n.c), cheap_rec, cheap_proj
        )
    if kind != APP:
        return e
    var f0 = k.exprs.app_fn(e)
    var args = k.exprs.app_args(e)
    var f = whnf_core(k, f0, cheap_rec, cheap_proj)
    if k.exprs.kind(f) == LAM:
        # Beta: consume as many arguments as there are lambdas.
        var m = 1
        while k.exprs.kind(k.exprs.binding_body(f)) == LAM and m < len(args):
            f = k.exprs.binding_body(f)
            m += 1
        var body = k.exprs.instantiate_rev(
            k.exprs.binding_body(f), sublist(args, 0, m)
        )
        return whnf_core(
            k, k.exprs.mk_app(body, args, m), cheap_rec, cheap_proj
        )
    if k.exprs.equal(f, f0):
        var r = reduce_recursor(k, e, cheap_rec, cheap_proj)
        if r == NO_EXPR:
            return e
        return whnf_core(k, r, cheap_rec, cheap_proj)
    return whnf_core(k, k.exprs.mk_app(f, args), cheap_rec, cheap_proj)


def is_delta(k: Kernel, e: Int) -> Optional[ConstantInfo]:
    """The definition at the head of `e`, if delta reduction can unfold
    it."""
    var f = k.exprs.app_fn(e)
    if k.exprs.kind(f) != CONST:
        return None
    var found = k.find(k.exprs.node(f).a)
    if not found:
        return None
    ref info = found.value()
    if info.has_value() and len(k.exprs.levels_of(f)) == len(info.lparams):
        return info.copy()
    return None


def unfold_definition_core(mut k: Kernel, e: Int) -> Int:
    if k.exprs.kind(e) != CONST:
        return NO_EXPR
    var d = is_delta(k, e)
    if not d:
        return NO_EXPR
    return instantiate_value_lparams(k, d.value(), k.exprs.levels_of(e))


def unfold_definition(mut k: Kernel, e: Int) -> Int:
    """Delta: replace the constant at the head of `e` by its value."""
    if k.exprs.kind(e) == APP:
        var f = unfold_definition_core(k, k.exprs.app_fn(e))
        if f == NO_EXPR:
            return NO_EXPR
        return k.exprs.mk_app(f, k.exprs.app_args(e))
    return unfold_definition_core(k, e)


def reduce_nat(mut k: Kernel, e: Int) raises -> Int:
    """Compute `Nat.succ n` and the binary `Nat` operations when their
    arguments reduce to literals. See `kernel.literals`."""
    var nargs = k.exprs.num_args(e)
    if nargs == 1:
        var f = k.exprs.node(e).a
        if is_plain_const(k, f, k.builtins.nat_succ):
            var arg = whnf(k, k.exprs.node(e).b)
            if not is_nat_lit_ext(k, arg):
                return NO_EXPR
            var v = add(nat_value(k, arg), BigNat(1))
            check_nat_size(k, v.size_in_bytes())
            return mk_nat_lit(k, v)
    elif nargs == 2:
        var f = k.exprs.app_fn(e)
        if k.exprs.kind(f) != CONST or len(k.exprs.levels_of(f)) != 0:
            return NO_EXPR
        var op = k.exprs.node(f).a
        if op not in k.builtins.nat_binops:
            return NO_EXPR
        var args = k.exprs.app_args(e)
        var a1 = whnf(k, args[0])
        if not is_nat_lit_ext(k, a1):
            return NO_EXPR
        var a2 = whnf(k, args[1])
        if not is_nat_lit_ext(k, a2):
            return NO_EXPR
        return nat_binop(k, op, nat_value(k, a1), nat_value(k, a2))
    return NO_EXPR


def whnf(mut k: Kernel, e: Int) raises -> Int:
    """Weak head normal form: reduce until the outermost form shows."""
    var kind = k.exprs.kind(e)
    if kind == BVAR or kind == SORT or kind == PI or kind == NAT_LIT or kind == STR_LIT:
        return e
    if kind == MDATA:
        return whnf(k, k.exprs.node(e).a)
    if kind == FVAR and k.fvar_value(e) == NO_EXPR:
        return e
    var t = e
    while True:
        var t1 = whnf_core(k, t)
        var v = reduce_nat(k, t1)
        if v != NO_EXPR:
            return v
        var next = unfold_definition(k, t1)
        if next == NO_EXPR:
            return t1
        t = next


# --- Definitional equality -------------------------------------------------


def is_def_eq_binding(mut k: Kernel, t0: Int, s0: Int) raises -> Bool:
    """Compare two lambdas, or two Pi types: their domains, then their
    bodies under a common free variable."""
    var kind = k.exprs.kind(t0)
    var t = t0
    var s = s0
    var subst = List[Int]()
    while True:
        var nt = k.exprs.node(t)
        var ns = k.exprs.node(s)
        var s_type = NO_EXPR
        if not k.exprs.equal(nt.b, ns.b):
            s_type = k.exprs.instantiate_rev(ns.b, subst)
            var t_type = k.exprs.instantiate_rev(nt.b, subst)
            if not is_def_eq(k, t_type, s_type):
                return False
        if k.exprs.has_loose_bvars(nt.c) or k.exprs.has_loose_bvars(ns.c):
            if s_type == NO_EXPR:
                s_type = k.exprs.instantiate_rev(ns.b, subst)
            subst.append(k.mk_local_decl(ns.a, s_type))
        else:
            # The variable is unused on both sides, so any term will do.
            subst.append(k.exprs.const(k.builtins.dont_care, [], k.levels))
        t = nt.c
        s = ns.c
        if k.exprs.kind(t) != kind or k.exprs.kind(s) != kind:
            break
    return is_def_eq(
        k, k.exprs.instantiate_rev(t, subst), k.exprs.instantiate_rev(s, subst)
    )


def is_def_eq_levels(mut k: Kernel, a: List[Int], b: List[Int]) -> Bool:
    if len(a) != len(b):
        return False
    for i in range(len(a)):
        if not k.levels.is_equivalent(a[i], b[i], k.names):
            return False
    return True


def quick_is_def_eq(mut k: Kernel, t: Int, s: Int) raises -> Int:
    """The cases that need no reduction."""
    if k.exprs.equal(t, s):
        return L_TRUE
    var nt = k.exprs.node(t)
    var ns = k.exprs.node(s)
    if nt.kind != ns.kind:
        return L_UNDEF
    if nt.kind == LAM or nt.kind == PI:
        return _lbool(is_def_eq_binding(k, t, s))
    if nt.kind == SORT:
        return _lbool(k.levels.is_equivalent(nt.a, ns.a, k.names))
    if nt.kind == MDATA:
        return _lbool(is_def_eq(k, nt.a, ns.a))
    if nt.kind == NAT_LIT or nt.kind == STR_LIT:
        return _lbool(k.exprs.literal_value(t) == k.exprs.literal_value(s))
    return L_UNDEF


def is_def_eq_args(mut k: Kernel, t0: Int, s0: Int) raises -> Bool:
    var t = t0
    var s = s0
    while k.exprs.kind(t) == APP and k.exprs.kind(s) == APP:
        if not is_def_eq(k, k.exprs.node(t).b, k.exprs.node(s).b):
            return False
        t = k.exprs.node(t).a
        s = k.exprs.node(s).a
    return k.exprs.kind(t) != APP and k.exprs.kind(s) != APP


def try_eta_expansion_core(mut k: Kernel, t: Int, s: Int) raises -> Bool:
    """Eta: `fun x => f x` equals `f`. Expand `s` and compare."""
    if k.exprs.kind(t) != LAM or k.exprs.kind(s) == LAM:
        return False
    var s_type = whnf(k, infer(k, s, True))
    if k.exprs.kind(s_type) != PI:
        return False
    var n = k.exprs.node(s_type)
    var body = k.exprs.app(s, k.exprs.bvar(0))
    var new_s = k.exprs.lam(n.a, n.b, body)
    return is_def_eq(k, t, new_s)


def try_eta_expansion(mut k: Kernel, t: Int, s: Int) raises -> Bool:
    return try_eta_expansion_core(k, t, s) or try_eta_expansion_core(k, s, t)


def try_eta_struct_core(mut k: Kernel, t: Int, s: Int) raises -> Bool:
    """Structure eta: `t` equals `S.mk t.1 ... t.n`."""
    var f = k.exprs.app_fn(s)
    if k.exprs.kind(f) != CONST:
        return False
    var found = k.find(k.exprs.node(f).a)
    if not found or found.value().kind != CTOR:
        return False
    var ctor = found.value().copy()
    if k.exprs.num_args(s) != ctor.num_params + ctor.num_fields:
        return False
    if not is_non_rec_structure(k, ctor.induct):
        return False
    if not is_def_eq(k, infer(k, t, True), infer(k, s, True)):
        return False
    var args = k.exprs.app_args(s)
    for i in range(ctor.num_params, len(args)):
        var proj = k.exprs.proj(ctor.induct, i - ctor.num_params, t)
        if not is_def_eq(k, proj, args[i]):
            return False
    return True


def try_eta_struct(mut k: Kernel, t: Int, s: Int) raises -> Bool:
    return try_eta_struct_core(k, t, s) or try_eta_struct_core(k, s, t)


def is_def_eq_app(mut k: Kernel, t: Int, s: Int) raises -> Bool:
    """Same head, equal arguments."""
    if k.exprs.kind(t) != APP or k.exprs.kind(s) != APP:
        return False
    var t_args = k.exprs.app_args(t)
    var s_args = k.exprs.app_args(s)
    if not is_def_eq(k, k.exprs.app_fn(t), k.exprs.app_fn(s)):
        return False
    if len(t_args) != len(s_args):
        return False
    for i in range(len(t_args)):
        if not is_def_eq(k, t_args[i], s_args[i]):
            return False
    return True


def is_def_eq_proof_irrel(mut k: Kernel, t: Int, s: Int) raises -> Int:
    """Proof irrelevance: two proofs of the same proposition are equal."""
    var t_type = infer(k, t, True)
    if not is_prop(k, t_type):
        return L_UNDEF
    var s_type = infer(k, s, True)
    return _lbool(is_def_eq(k, t_type, s_type))


def try_unfold_proj_app(mut k: Kernel, e: Int) raises -> Int:
    var f = k.exprs.app_fn(e)
    if k.exprs.kind(f) != PROJ:
        return NO_EXPR
    var r = whnf_core(k, e)
    return NO_EXPR if k.exprs.equal(r, e) else r


def compare_hints(a: ConstantInfo, b: ConstantInfo) -> Int:
    """Which side lazy delta reduction unfolds first. Negative: `a`.
    Positive: `b`. Zero: both. The definition that is defined in terms of
    the other has the greater height, so it unfolds first."""
    var ha = a.hint if a.kind == DEFN else HINT_OPAQUE
    var hb = b.hint if b.kind == DEFN else HINT_OPAQUE
    if ha == hb:
        if ha == HINT_REGULAR:
            if a.height == b.height:
                return 0
            return -1 if a.height > b.height else 1
        return 0
    if ha == HINT_OPAQUE:
        return 1
    if hb == HINT_OPAQUE:
        return -1
    if ha == HINT_ABBREV:
        return -1
    return 1


def lazy_delta_reduction_step(
    mut k: Kernel, mut t_n: Int, mut s_n: Int
) raises -> Int:
    """Unfold one side, or both, by one definition, then try the quick
    checks again."""
    var d_t = is_delta(k, t_n)
    var d_s = is_delta(k, s_n)
    if not d_t and not d_s:
        return DEF_UNKNOWN
    if d_t and not d_s:
        var s_new = try_unfold_proj_app(k, s_n)
        if s_new != NO_EXPR:
            s_n = s_new
        else:
            t_n = whnf_core(k, unfold_definition(k, t_n), False, True)
    elif not d_t and d_s:
        var t_new = try_unfold_proj_app(k, t_n)
        if t_new != NO_EXPR:
            t_n = t_new
        else:
            s_n = whnf_core(k, unfold_definition(k, s_n), False, True)
    else:
        var c = compare_hints(d_t.value(), d_s.value())
        if c < 0:
            t_n = whnf_core(k, unfold_definition(k, t_n), False, True)
        elif c > 0:
            s_n = whnf_core(k, unfold_definition(k, s_n), False, True)
        else:
            # The same definition on both sides: if the arguments agree,
            # there is no need to unfold.
            if (
                k.exprs.kind(t_n) == APP
                and k.exprs.kind(s_n) == APP
                and d_t.value().name == d_s.value().name
                and d_t.value().hint == HINT_REGULAR
            ):
                if is_def_eq_levels(
                    k,
                    k.exprs.levels_of(k.exprs.app_fn(t_n)),
                    k.exprs.levels_of(k.exprs.app_fn(s_n)),
                ) and is_def_eq_args(k, t_n, s_n):
                    return DEF_EQUAL
            t_n = whnf_core(k, unfold_definition(k, t_n), False, True)
            s_n = whnf_core(k, unfold_definition(k, s_n), False, True)
    var r = quick_is_def_eq(k, t_n, s_n)
    if r == L_TRUE:
        return DEF_EQUAL
    if r == L_FALSE:
        return DEF_DIFF
    return CONTINUE


def is_nat_zero(k: Kernel, e: Int) -> Bool:
    if is_plain_const(k, e, k.builtins.nat_zero):
        return True
    return k.exprs.kind(e) == NAT_LIT and k.exprs.literal_value(e) == "0"


def nat_pred(mut k: Kernel, e: Int) raises -> Int:
    """For `Nat.succ n` or a positive literal, the predecessor."""
    if k.exprs.kind(e) == NAT_LIT and k.exprs.literal_value(e) != "0":
        return mk_nat_lit(k, sub(nat_value(k, e), BigNat(1)))
    if (
        k.exprs.kind(e) == APP
        and is_plain_const(k, k.exprs.node(e).a, k.builtins.nat_succ)
    ):
        return k.exprs.node(e).b
    return NO_EXPR


def is_def_eq_offset(mut k: Kernel, t: Int, s: Int) raises -> Int:
    if is_nat_zero(k, t) and is_nat_zero(k, s):
        return L_TRUE
    var pt = nat_pred(k, t)
    var ps = nat_pred(k, s)
    if pt != NO_EXPR and ps != NO_EXPR:
        return _lbool(is_def_eq_core(k, pt, ps))
    return L_UNDEF


def lazy_delta_reduction(mut k: Kernel, mut t_n: Int, mut s_n: Int) raises -> Int:
    while True:
        var r = is_def_eq_offset(k, t_n, s_n)
        if r != L_UNDEF:
            return r
        if (
            not k.exprs.has_fvar(t_n) and not k.exprs.has_fvar(s_n)
        ) or k.eager_reduce:
            var tv = reduce_nat(k, t_n)
            if tv != NO_EXPR:
                return _lbool(is_def_eq_core(k, tv, s_n))
            var sv = reduce_nat(k, s_n)
            if sv != NO_EXPR:
                return _lbool(is_def_eq_core(k, t_n, sv))
        var step = lazy_delta_reduction_step(k, t_n, s_n)
        if step == DEF_UNKNOWN:
            return L_UNDEF
        if step == DEF_EQUAL:
            return L_TRUE
        if step == DEF_DIFF:
            return L_FALSE


def lazy_delta_proj_reduction(
    mut k: Kernel, mut t_n: Int, mut s_n: Int, struct_name: Int, idx: Int
) raises -> Bool:
    """Compare `t_n.idx` with `s_n.idx`, unfolding `t_n` and `s_n`
    lazily."""
    while True:
        var step = lazy_delta_reduction_step(k, t_n, s_n)
        if step == DEF_EQUAL:
            return True
        if step == DEF_UNKNOWN or step == DEF_DIFF:
            var t = reduce_proj_core(k, t_n, struct_name, idx)
            if t != NO_EXPR:
                var s = reduce_proj_core(k, s_n, struct_name, idx)
                if s != NO_EXPR:
                    return is_def_eq_core(k, t, s)
            return is_def_eq_core(k, t_n, s_n)


def try_string_lit_expansion_core(mut k: Kernel, t: Int, s: Int) raises -> Int:
    if (
        k.exprs.kind(t) == STR_LIT
        and k.exprs.kind(s) == APP
        and is_plain_const(k, k.exprs.node(s).a, k.builtins.string_of_list)
    ):
        var t_c = whnf(k, string_lit_to_constructor(k, t))
        return _lbool(is_def_eq_core(k, t_c, s))
    return L_UNDEF


def try_string_lit_expansion(mut k: Kernel, t: Int, s: Int) raises -> Int:
    """A `String` literal equals `String.ofList` applied to its
    characters."""
    var r = try_string_lit_expansion_core(k, t, s)
    if r != L_UNDEF:
        return r
    return try_string_lit_expansion_core(k, s, t)


def is_def_eq_unit_like(mut k: Kernel, t: Int, s: Int) raises -> Bool:
    """Values of a structure with no fields, such as `Unit`, are equal."""
    var t_type = whnf(k, infer(k, t, True))
    var head = k.exprs.app_fn(t_type)
    if k.exprs.kind(head) != CONST or not is_non_rec_structure(
        k, k.exprs.node(head).a
    ):
        return False
    var ind = k.get(k.exprs.node(head).a)
    var ctor = k.get(ind.ctors[0])
    if ctor.num_fields != 0:
        return False
    return is_def_eq_core(k, t_type, infer(k, s, True))


def is_def_eq(mut k: Kernel, t: Int, s: Int) raises -> Bool:
    return is_def_eq_core(k, t, s)


def is_def_eq_core(mut k: Kernel, t: Int, s: Int) raises -> Bool:
    var r = quick_is_def_eq(k, t, s)
    if r != L_UNDEF:
        return r == L_TRUE
    # Proofs by reflection, such as `decide`, end in `t =?= Bool.true` with
    # a closed `t`. Evaluate `t` all the way.
    if (not k.exprs.has_fvar(t) or k.eager_reduce) and is_const_named(
        k, s, k.builtins.bool_true
    ):
        if is_const_named(k, whnf(k, t), k.builtins.bool_true):
            return True
    # Reduce without unfolding definitions, and without fully reducing the
    # structure inside a projection, so that `a.i =?= b.i` first tries
    # `a =?= b`.
    var t_n = whnf_core(k, t, False, True)
    var s_n = whnf_core(k, s, False, True)
    if t_n != t or s_n != s:
        r = quick_is_def_eq(k, t_n, s_n)
        if r != L_UNDEF:
            return r == L_TRUE
    r = is_def_eq_proof_irrel(k, t_n, s_n)
    if r != L_UNDEF:
        return r == L_TRUE
    r = lazy_delta_reduction(k, t_n, s_n)
    if r != L_UNDEF:
        return r == L_TRUE
    var nt = k.exprs.node(t_n)
    var ns = k.exprs.node(s_n)
    if (
        nt.kind == CONST
        and ns.kind == CONST
        and nt.a == ns.a
        and is_def_eq_levels(k, k.exprs.levels_of(t_n), k.exprs.levels_of(s_n))
    ):
        return True
    if nt.kind == FVAR and ns.kind == FVAR and nt.a == ns.a:
        return True
    if nt.kind == PROJ and ns.kind == PROJ and nt.a == ns.a and nt.b == ns.b:
        var t_c = nt.c
        var s_c = ns.c
        if lazy_delta_proj_reduction(k, t_c, s_c, nt.a, nt.b):
            return True
    # Reduce again, now fully reducing the structures inside projections.
    var t_nn = whnf_core(k, t_n)
    var s_nn = whnf_core(k, s_n)
    if t_nn != t_n or s_nn != s_n:
        return is_def_eq_core(k, t_nn, s_nn)
    if is_def_eq_app(k, t_n, s_n):
        return True
    if try_eta_expansion(k, t_n, s_n):
        return True
    if try_eta_struct(k, t_n, s_n):
        return True
    r = try_string_lit_expansion(k, t_n, s_n)
    if r != L_UNDEF:
        return r == L_TRUE
    if is_def_eq_unit_like(k, t_n, s_n):
        return True
    return False
