"""Quotient types.

Given a relation `r` on a type `α`, the quotient `Quot r` is `α` with
`r`-related elements made equal. Lean cannot define it as an inductive
type, so the kernel builds it in, with four constants:

    Quot      {α : Sort u} (r : α → α → Prop) : Sort u
    Quot.mk   {α : Sort u} (r : α → α → Prop) (a : α) : Quot r
    Quot.lift {α : Sort u} {r : α → α → Prop} {β : Sort v} (f : α → β) :
              (∀ a b : α, r a b → f a = f b) → Quot r → β
    Quot.ind  {α : Sort u} {r : α → α → Prop} {β : Quot r → Prop} :
              (∀ a : α, β (Quot.mk r a)) → ∀ q : Quot r, β q

`Quot.lift f h (Quot.mk r a)` reduces to `f a`. The type checker does that
in `quot_reduce_rec`. The axiom `Quot.sound`, which says that related
elements are equal, is an ordinary axiom in Lean's library.

`Quot.lift` mentions `Eq`, so `Eq` must already be declared, with the
expected type. This module follows `src/kernel/quot.cpp`.
"""

from kernel.errors import internal_error, rejection
from kernel.environment import (
    ConstantInfo,
    Kernel,
    INDUCT,
    QUOT,
    QUOT_CTOR,
    QUOT_IND,
    QUOT_LIFT,
    QUOT_TYPE,
)
from kernel.name import ANONYMOUS


def _arrow(mut k: Kernel, a: Int, b: Int) -> Int:
    """The non-dependent function type `a → b`. Both are closed terms, so
    no bound variable needs shifting."""
    return k.exprs.pi(ANONYMOUS, a, b)


def _prop(mut k: Kernel) -> Int:
    return k.exprs.sort(k.levels.zero(), k.levels)


def _check_eq_type(mut k: Kernel) raises:
    var eq = k.get(k.builtins.eq)
    if eq.kind != INDUCT:
        raise rejection(
            "failed to initialize quot module, environment does not have"
            " 'Eq' type"
        )
    if len(eq.lparams) != 1:
        raise rejection(
            "failed to initialize quot module, unexpected number of universe"
            " params at 'Eq' type"
        )
    if len(eq.ctors) != 1:
        raise rejection(
            "failed to initialize quot module, unexpected number of"
            " constructors for 'Eq' type"
        )
    # Eq.{u} : {α : Sort u} → α → α → Prop
    var u = k.levels.param(eq.lparams[0])
    var alpha = k.mk_local_decl(
        k.names.parse("α"), k.exprs.sort(u, k.levels)
    )
    var expected = k.mk_binding(
        False, [alpha], _arrow(k, alpha, _arrow(k, alpha, _prop(k)))
    )
    if not k.exprs.equal(expected, eq.type):
        raise rejection(
            "failed to initialize quot module, 'Eq' has an expected type"
        )
    # Eq.refl.{u} : {α : Sort u} → (a : α) → Eq a a
    var refl = k.get(eq.ctors[0])
    # `Eq.refl` was generated from `Eq`, so it has `Eq`'s one parameter.
    if len(refl.lparams) == 0:
        raise internal_error("'Eq.refl' has no universe parameters")
    var v = k.levels.param(refl.lparams[0])
    var beta = k.mk_local_decl(k.names.parse("α"), k.exprs.sort(v, k.levels))
    var a = k.mk_local_decl(k.names.parse("a"), beta)
    var eq_v = k.exprs.const(k.builtins.eq, [v], k.levels)
    var expected_refl = k.mk_binding(
        False, [beta, a], k.exprs.mk_app(eq_v, [beta, a, a])
    )
    if not k.exprs.equal(refl.type, expected_refl):
        raise rejection(
            "failed to initialize quot module, unexpected type for 'Eq' type"
            " constructor"
        )


def _check_name(k: Kernel, name: Int) raises:
    if name in k.constants:
        raise rejection("constant has already been declared '" + k.names.to_string(name) + "'")


def _add(
    mut k: Kernel, name: Int, var lparams: List[Int], type: Int, kind: Int
):
    var info = ConstantInfo(QUOT, name, lparams^, type)
    info.quot_kind = kind
    k.constants[name] = info^


def add_quot(mut k: Kernel) raises:
    """Add the four quotient constants. Adding them twice does nothing."""
    if k.quot_initialized:
        return
    _check_eq_type(k)
    var b = k.builtins.copy()
    _check_name(k, b.quot)
    _check_name(k, b.quot_mk)
    _check_name(k, b.quot_lift)
    _check_name(k, b.quot_ind)

    var u_name = k.names.parse("u")
    var u = k.levels.param(u_name)
    var sort_u = k.exprs.sort(u, k.levels)
    var alpha = k.mk_local_decl(k.names.parse("α"), sort_u)
    var r = k.mk_local_decl(
        k.names.parse("r"), _arrow(k, alpha, _arrow(k, alpha, _prop(k)))
    )
    _add(k, b.quot, [u_name], k.mk_binding(False, [alpha, r], sort_u), QUOT_TYPE)

    var quot_u = k.exprs.const(b.quot, [u], k.levels)
    var quot_r = k.exprs.mk_app(quot_u, [alpha, r])
    var a = k.mk_local_decl(k.names.parse("a"), alpha)
    _add(
        k,
        b.quot_mk,
        [u_name],
        k.mk_binding(False, [alpha, r, a], quot_r),
        QUOT_CTOR,
    )

    # Quot.lift
    var v_name = k.names.parse("v")
    var v = k.levels.param(v_name)
    var beta = k.mk_local_decl(k.names.parse("β"), k.exprs.sort(v, k.levels))
    var f = k.mk_local_decl(k.names.parse("f"), _arrow(k, alpha, beta))
    var bb = k.mk_local_decl(k.names.parse("b"), alpha)
    var r_a_b = k.exprs.mk_app(r, [a, bb])
    var eq_v = k.exprs.const(b.eq, [v], k.levels)
    var f_a_eq_f_b = k.exprs.mk_app(
        eq_v, [beta, k.exprs.app(f, a), k.exprs.app(f, bb)]
    )
    var sanity = k.mk_binding(False, [a, bb], _arrow(k, r_a_b, f_a_eq_f_b))
    var lift_type = k.mk_binding(
        False,
        [alpha, r, beta, f],
        _arrow(k, sanity, _arrow(k, quot_r, beta)),
    )
    _add(k, b.quot_lift, [u_name, v_name], lift_type, QUOT_LIFT)

    # Quot.ind
    var motive = k.mk_local_decl(k.names.parse("β"), _arrow(k, quot_r, _prop(k)))
    var mk_a = k.exprs.mk_app(
        k.exprs.const(b.quot_mk, [u], k.levels), [alpha, r, a]
    )
    var all_quot = k.mk_binding(False, [a], k.exprs.app(motive, mk_a))
    var q = k.mk_local_decl(k.names.parse("q"), quot_r)
    var motive_q = k.mk_binding(False, [q], k.exprs.app(motive, q))
    var ind_type = k.mk_binding(
        False,
        [alpha, r, motive],
        k.exprs.pi(k.names.parse("mk"), all_quot, motive_q),
    )
    _add(k, b.quot_ind, [u_name], ind_type, QUOT_IND)
    k.quot_initialized = True
