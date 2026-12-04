"""Nested inductive types.

A declaration is nested when a constructor uses a type being declared
inside another inductive type:

    inductive Tree
    | node : List Tree → Tree

The rules in `kernel.inductive` know only mutual declarations, where each
type being declared appears on its own. Lean translates a nested
declaration into a mutual one, checks that, and translates the result back:

1. **Eliminate.** Each nested occurrence `I Ds`, here `List Tree`, becomes
   a new auxiliary type: a copy of `I` with its parameters fixed to `Ds`.

       inductive Tree
       | node : _nested.List_1 → Tree
       inductive _nested.List_1
       | nil  : _nested.List_1
       | cons : Tree → _nested.List_1 → _nested.List_1

2. **Check.** `kernel.inductive` checks this mutual declaration and builds
   its recursors.

3. **Restore.** Each `_nested.List_1` becomes `List Tree` again, and the
   constructor `_nested.List_1.cons` becomes `List.cons Tree`. The
   auxiliary types disappear, but their recursors stay, renamed after the
   first type: `Tree.rec_1`. `Tree.rec` needs them, to recurse into the
   list.

This module follows `elim_nested_inductive_fn`,
`elim_nested_inductive_result` and `environment::add_inductive` in
`src/kernel/inductive.cpp`.
"""

from kernel.errors import rejection
from kernel.environment import (
    ConstantInfo,
    IndType,
    Kernel,
    CTOR,
    INDUCT,
    REC,
)
from kernel.expr import APP, CONST, LAM, LET, MDATA, NO_EXPR, PI, PROJ, sublist
from kernel.type_checker import check


struct Nested(Movable):
    """The result of eliminating nested occurrences from a declaration."""

    # The types of the mutual declaration: the original ones first, then
    # the auxiliary ones.
    var types: List[IndType]
    # One free variable for each parameter of the declaration.
    var params: List[Int]
    # The auxiliary type `aux_names[i]` replaces `nested[i]`, an
    # application `I Ds` written over the free variables `params`.
    var aux_names: List[Int]
    var nested: List[Int]
    # The declaration's universe parameters, as levels.
    var lvls: List[Int]
    var next_idx: Int

    def __init__(out self, var types: List[IndType], lparams: List[Int], mut k: Kernel):
        self.types = types^
        self.params = []
        self.aux_names = []
        self.nested = []
        self.lvls = []
        for l in lparams:
            self.lvls.append(k.levels.param(l))
        self.next_idx = 1

    def type_names(self) -> List[Int]:
        var out = List[Int]()
        for t in self.types:
            out.append(t.name)
        return out^

    def aux_index(self, name: Int) -> Int:
        for i in range(len(self.aux_names)):
            if self.aux_names[i] == name:
                return i
        return -1


def _rec_name(mut k: Kernel, induct: Int) -> Int:
    return k.names.string(induct, "rec")


def _open_params(
    mut k: Kernel, type: Int, nparams: Int, mut params: List[Int]
) raises -> Int:
    """Replace the first `nparams` binders of `type` by fresh free
    variables, added to `params`, and return the rest."""
    var t = type
    for _ in range(nparams):
        if k.exprs.kind(t) != PI:
            raise rejection(
                "invalid inductive datatype declaration, incorrect number of"
                " parameters"
            )
        var n = k.exprs.node(t)
        var p = k.mk_local_decl(n.a, n.b)
        params.append(p)
        t = k.exprs.instantiate1(n.c, p)
    return t


def _replace_params(mut k: Kernel, nst: Nested, e: Int, params: List[Int]) -> Int:
    """Write `e`, which uses the free variables `params`, over the shared
    free variables `nst.params` instead."""
    var body = k.exprs.abstract(e, params, len(params))
    return k.exprs.instantiate_rev(body, nst.params)


def _instantiate_pi_params(
    mut k: Kernel, e: Int, nparams: Int, args: List[Int]
) raises -> Int:
    """Instantiate the first `nparams` binders of the Pi type `e` with the
    first `nparams` arguments."""
    var t = e
    for _ in range(nparams):
        if k.exprs.kind(t) != PI:
            raise rejection(
                "invalid nested inductive datatype, ill-formed declaration"
            )
        t = k.exprs.binding_body(t)
    return k.exprs.instantiate_rev(t, sublist(args, 0, nparams))


def _mk_unique_name(mut k: Kernel, mut nst: Nested, n: Int) -> Int:
    while True:
        var r = k.names.append_index_after(n, nst.next_idx)
        nst.next_idx += 1
        if r not in k.constants:
            return r


# --- Elimination -----------------------------------------------------------


def _nested_inductive_app(
    k: Kernel, nst: Nested, e: Int
) raises -> Optional[ConstantInfo]:
    """If `e` is `I Ds is`, where `I` is an existing inductive type whose
    parameters `Ds` mention a type being declared, the type `I`."""
    if k.exprs.kind(e) != APP:
        return None
    var head = k.exprs.app_fn(e)
    if k.exprs.kind(head) != CONST:
        return None
    var info = k.find(k.exprs.node(head).a)
    if not info or info.value().kind != INDUCT:
        return None
    var args = k.exprs.app_args(e)
    var nparams = info.value().num_params
    if nparams > len(args):
        return None
    var is_nested = False
    var loose_bvars = False
    var names = nst.type_names()
    for i in range(nparams):
        loose_bvars = loose_bvars or k.exprs.has_loose_bvars(args[i])
        is_nested = is_nested or k.exprs.mentions(args[i], names)
    if not is_nested:
        return None
    if loose_bvars:
        raise rejection(
            "invalid nested inductive datatype '"
            + k.names.to_string(k.exprs.node(head).a)
            + "', nested inductive datatypes parameters cannot contain local"
            " variables."
        )
    return info^


def _replace_if_nested(
    mut k: Kernel, mut nst: Nested, params: List[Int], e: Int
) raises -> Int:
    """If `e` is a nested occurrence `I Ds is`, return `Iaux params is`,
    creating the auxiliary types on first use. Otherwise `NO_EXPR`."""
    var found = _nested_inductive_app(k, nst, e)
    if not found:
        return NO_EXPR
    var I_val = found.value().copy()
    var head = k.exprs.app_fn(e)
    var args = k.exprs.app_args(e)
    var I_name = k.exprs.node(head).a
    var I_lvls = k.exprs.levels_of(head)
    var I_nparams = I_val.num_params
    var Ds = sublist(args, 0, I_nparams)
    var I_params = _replace_params(k, nst, k.exprs.mk_app(head, Ds), params)
    for i in range(len(nst.nested)):
        if k.exprs.equal(nst.nested[i], I_params):
            var aux = k.exprs.const(nst.aux_names[i], nst.lvls.copy(), k.levels)
            aux = k.exprs.mk_app(aux, params)
            return k.exprs.mk_app(aux, args, I_nparams)
    # Copy every type of the mutual declaration that `I` belongs to.
    var result = NO_EXPR
    var nested_prefix = k.names.parse("_nested")
    for J_name in I_val.all:
        var J_info = k.get(J_name)
        var J_As = k.exprs.mk_app(k.exprs.const(J_name, I_lvls.copy(), k.levels), Ds)
        var aux_name = _mk_unique_name(
            k, nst, k.names.append(nested_prefix, J_name)
        )
        var aux_type = k.exprs.instantiate_lparams(
            J_info.type, J_info.lparams, I_lvls, k.levels
        )
        aux_type = _instantiate_pi_params(k, aux_type, I_nparams, args)
        aux_type = k.mk_binding(False, params, aux_type)
        nst.nested.append(_replace_params(k, nst, J_As, params))
        nst.aux_names.append(aux_name)
        if J_name == I_name:
            var aux = k.exprs.const(aux_name, nst.lvls.copy(), k.levels)
            result = k.exprs.mk_app(k.exprs.mk_app(aux, params), args, I_nparams)
        var aux_type_info = IndType(aux_name, aux_type, [], [])
        for c in J_info.ctors:
            var c_info = k.get(c)
            # The constructor's type still mentions `J`. The main loop of
            # `elim_nested` replaces it later.
            var c_type = k.exprs.instantiate_lparams(
                c_info.type, c_info.lparams, I_lvls, k.levels
            )
            c_type = _instantiate_pi_params(k, c_type, I_nparams, args)
            aux_type_info.ctor_names.append(
                k.names.replace_prefix(c, J_name, aux_name)
            )
            aux_type_info.ctor_types.append(k.mk_binding(False, params, c_type))
        nst.types.append(aux_type_info^)
    return result


def _replace_all_nested(
    mut k: Kernel, mut nst: Nested, params: List[Int], e: Int
) raises -> Int:
    """Replace each nested occurrence in `e`, from the outside in and from
    left to right, the order in which Lean names the auxiliary types."""
    var r = _replace_if_nested(k, nst, params, e)
    if r != NO_EXPR:
        return r
    var n = k.exprs.node(e)
    if n.kind == APP:
        var f = _replace_all_nested(k, nst, params, n.a)
        var a = _replace_all_nested(k, nst, params, n.b)
        if f == n.a and a == n.b:
            return e
        return k.exprs.app(f, a)
    if n.kind == LAM or n.kind == PI:
        var d = _replace_all_nested(k, nst, params, n.b)
        var b = _replace_all_nested(k, nst, params, n.c)
        if d == n.b and b == n.c:
            return e
        return k.exprs.binder(n.kind, n.a, d, b)
    if n.kind == LET:
        var t = _replace_all_nested(k, nst, params, n.b)
        var v = _replace_all_nested(k, nst, params, n.c)
        var b = _replace_all_nested(k, nst, params, n.d)
        if t == n.b and v == n.c and b == n.d:
            return e
        return k.exprs.let_(n.a, t, v, b)
    if n.kind == MDATA:
        var x = _replace_all_nested(k, nst, params, n.a)
        return e if x == n.a else k.exprs.mdata(x)
    if n.kind == PROJ:
        var x = _replace_all_nested(k, nst, params, n.c)
        return e if x == n.c else k.exprs.proj(n.a, n.b, x)
    return e


def elim_nested(
    mut k: Kernel, nparams: Int, lparams: List[Int], var types: List[IndType]
) raises -> Nested:
    """Replace the nested occurrences in the constructors of `types` by
    auxiliary types. The auxiliary types may be nested themselves, so the
    loop also visits the types that it adds."""
    if len(types) == 0:
        raise rejection(
            "invalid empty (mutual) inductive datatype declaration, it must"
            " contain at least one inductive type."
        )
    var nst = Nested(types^, lparams, k)
    _ = _open_params(k, nst.types[0].type, nparams, nst.params)
    var qhead = 0
    while qhead < len(nst.types):
        var ctor_types = nst.types[qhead].ctor_types.copy()
        for c in range(len(ctor_types)):
            # Each constructor gets its own parameters, as in Lean.
            var params = List[Int]()
            var t = _open_params(k, ctor_types[c], nparams, params)
            t = _replace_all_nested(k, nst, params, t)
            nst.types[qhead].ctor_types[c] = k.mk_binding(False, params, t)
        qhead += 1
    return nst^


# --- Restoration -----------------------------------------------------------


def _aux_constructor(k: Kernel, nst: Nested, c: Int) -> Int:
    """If `c` is a constructor of an auxiliary type, the index of that type
    in `nst.aux_names`. Otherwise -1."""
    var info = k.find(c)
    if not info or info.value().kind != CTOR:
        return -1
    return nst.aux_index(info.value().induct)


def _nested_head(k: Kernel, nst: Nested, i: Int) raises -> Int:
    var I = k.exprs.app_fn(nst.nested[i])
    if k.exprs.kind(I) != CONST:
        raise rejection(
            "failed to restore nested inductive types, nested occurrence is"
            " not an inductive type application"
        )
    return I


def _restore_constructor_name(mut k: Kernel, nst: Nested, c: Int) raises -> Int:
    """`_nested.List_1.cons` becomes `List.cons`."""
    var i = _aux_constructor(k, nst, c)
    if i == -1:
        raise rejection(
            "failed to restore nested inductive types, '"
            + k.names.to_string(c)
            + "' is not a constructor of an auxiliary type"
        )
    var I = _nested_head(k, nst, i)
    return k.names.replace_prefix(c, nst.aux_names[i], k.exprs.node(I).a)


def _restore_term(
    mut k: Kernel,
    nst: Nested,
    params: List[Int],
    e: Int,
    rec_from: List[Int],
    rec_to: List[Int],
) raises -> Int:
    var n = k.exprs.node(e)
    if n.kind == CONST:
        for i in range(len(rec_from)):
            if rec_from[i] == n.a:
                return k.exprs.const(rec_to[i], k.exprs.levels_of(e), k.levels)
    var head = k.exprs.app_fn(e)
    if k.exprs.kind(head) == CONST:
        var name = k.exprs.node(head).a
        var aux = nst.aux_index(name)
        if aux != -1:
            # `Iaux As is` becomes `I Ds is`.
            var args = k.exprs.app_args(e)
            if len(args) < len(nst.params):
                raise rejection(
                    "failed to restore nested inductive types, auxiliary type"
                    " is not applied to all parameters"
                )
            var nested = k.exprs.abstract(nst.nested[aux], nst.params, len(nst.params))
            nested = k.exprs.instantiate_rev(nested, params)
            return k.exprs.mk_app(nested, args, len(nst.params))
        var ctor_of = _aux_constructor(k, nst, name)
        if ctor_of != -1:
            # `Iaux.c As fields` becomes `I.c Ds fields`.
            var args = k.exprs.app_args(e)
            if len(args) < len(nst.params):
                raise rejection(
                    "failed to restore nested inductive types, auxiliary"
                    " constructor is not applied to all parameters"
                )
            var nested = k.exprs.abstract(
                nst.nested[ctor_of], nst.params, len(nst.params)
            )
            nested = k.exprs.instantiate_rev(nested, params)
            var I = k.exprs.app_fn(nested)
            if k.exprs.kind(I) != CONST:
                raise rejection(
                    "failed to restore nested inductive types, nested"
                    " occurrence is not an inductive type application"
                )
            var new_name = k.names.replace_prefix(
                name, nst.aux_names[ctor_of], k.exprs.node(I).a
            )
            var new_fn = k.exprs.const(new_name, k.exprs.levels_of(I), k.levels)
            new_fn = k.exprs.mk_app(new_fn, k.exprs.app_args(nested))
            return k.exprs.mk_app(new_fn, args, len(nst.params))
    if n.kind == APP:
        var f = _restore_term(k, nst, params, n.a, rec_from, rec_to)
        var a = _restore_term(k, nst, params, n.b, rec_from, rec_to)
        if f == n.a and a == n.b:
            return e
        return k.exprs.app(f, a)
    if n.kind == LAM or n.kind == PI:
        var d = _restore_term(k, nst, params, n.b, rec_from, rec_to)
        var b = _restore_term(k, nst, params, n.c, rec_from, rec_to)
        if d == n.b and b == n.c:
            return e
        return k.exprs.binder(n.kind, n.a, d, b)
    if n.kind == LET:
        var t = _restore_term(k, nst, params, n.b, rec_from, rec_to)
        var v = _restore_term(k, nst, params, n.c, rec_from, rec_to)
        var b = _restore_term(k, nst, params, n.d, rec_from, rec_to)
        if t == n.b and v == n.c and b == n.d:
            return e
        return k.exprs.let_(n.a, t, v, b)
    if n.kind == MDATA:
        var x = _restore_term(k, nst, params, n.a, rec_from, rec_to)
        return e if x == n.a else k.exprs.mdata(x)
    if n.kind == PROJ:
        var x = _restore_term(k, nst, params, n.c, rec_from, rec_to)
        return e if x == n.c else k.exprs.proj(n.a, n.b, x)
    return e


def restore_nested(
    mut k: Kernel,
    nst: Nested,
    e: Int,
    rec_from: List[Int] = [],
    rec_to: List[Int] = [],
) raises -> Int:
    """Translate `e`, a type or computation rule of the auxiliary
    declaration, back to the nested types. A recursor named in `rec_from`
    is renamed to the matching name in `rec_to`."""
    var is_pi = k.exprs.kind(e) == PI
    var params = List[Int]()
    var t = e
    for _ in range(len(nst.params)):
        var kind = k.exprs.kind(t)
        if kind != PI and kind != LAM:
            raise rejection(
                "failed to restore nested inductive types, fewer binders than"
                " parameters"
            )
        var n = k.exprs.node(t)
        var p = k.mk_local_decl(n.a, n.b)
        params.append(p)
        t = k.exprs.instantiate1(n.c, p)
    t = _restore_term(k, nst, params, t, rec_from, rec_to)
    return k.mk_binding(not is_pi, params, t)


def _check_name(k: Kernel, name: Int) raises:
    if name in k.constants:
        raise rejection(
            "constant has already been declared '" + k.names.to_string(name) + "'"
        )


def _restore_rec(
    mut k: Kernel,
    nst: Nested,
    rec_name: Int,
    all_ind_names: List[Int],
    rec_from: List[Int],
    rec_to: List[Int],
) raises -> ConstantInfo:
    var rec = k.get(rec_name)
    var renamed = False
    for i in range(len(rec_from)):
        if rec_from[i] == rec_name:
            rec.name = rec_to[i]
            renamed = True
    rec.type = restore_nested(k, nst, rec.type, rec_from, rec_to)
    for ref rule in rec.rules:
        rule.rhs = restore_nested(k, nst, rule.rhs, rec_from, rec_to)
        if renamed:
            rule.ctor = _restore_constructor_name(k, nst, rule.ctor)
    rec.all = all_ind_names.copy()
    return rec^


def restore_nested_decl(
    mut k: Kernel, nst: Nested, lparams: List[Int], ntypes: Int
) raises:
    """Replace the auxiliary declaration that `kernel.inductive` added by
    the nested one. `ntypes` counts the original types."""
    var all_ind_names = sublist(nst.type_names(), 0, ntypes)
    var main_name = all_ind_names[0]
    # Name the auxiliary recursors `Tree.rec_1`, `Tree.rec_2`, and so on.
    var aux_all = k.get(main_name).all.copy()
    var rec_from = List[Int]()
    var rec_to = List[Int]()
    for i in range(ntypes, len(aux_all)):
        rec_from.append(_rec_name(k, aux_all[i]))
        rec_to.append(
            k.names.append_index_after(_rec_name(k, main_name), i - ntypes + 1)
        )

    # Restore in Lean's order: each original type with its constructors and
    # recursor, then the auxiliary recursors.
    var restored = List[ConstantInfo]()
    var new_rec_names = List[Int]()
    for i in range(ntypes):
        var ind = k.get(nst.types[i].name)
        ind.all = all_ind_names.copy()
        var ctors = ind.ctors.copy()
        restored.append(ind^)
        for c in ctors:
            var ctor = k.get(c)
            ctor.type = restore_nested(k, nst, ctor.type)
            restored.append(ctor^)
        var rec = _restore_rec(
            k, nst, _rec_name(k, nst.types[i].name), all_ind_names, rec_from, rec_to
        )
        new_rec_names.append(rec.name)
        restored.append(rec^)
    for r in rec_from:
        var rec = _restore_rec(k, nst, r, all_ind_names, rec_from, rec_to)
        new_rec_names.append(rec.name)
        restored.append(rec^)

    # Drop the auxiliary declaration and add the restored constants.
    for t in nst.types:
        var names = t.ctor_names.copy()
        names.append(t.name)
        names.append(_rec_name(k, t.name))
        for n in names:
            if n in k.constants:
                _ = k.constants.pop(n)
    for info in restored:
        _check_name(k, info.name)
        k.constants[info.name] = info.copy()

    # The parameters `Ds` of each nested occurrence `I Ds` appear nowhere
    # in the auxiliary declaration, so nothing has checked them yet.
    for e in nst.nested:
        _ = check(k, e, lparams)
    # Lean checks the restored terms again, to catch its own mistakes.
    for i in range(ntypes):
        for c in nst.types[i].ctor_names:
            _ = check(k, k.get(c).type, lparams)
    for rec_name in new_rec_names:
        var rec = k.get(rec_name)
        _ = check(k, rec.type, rec.lparams)
        for rule in rec.rules:
            _ = check(k, rule.rhs, rec.lparams)
