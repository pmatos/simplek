"""Literals.

Lean writes numbers and strings as literals, such as `42` and `"hi"`,
instead of building them from constructors. A literal is a short name for
a term made of constructors:

- the `Nat` literal `0` stands for `Nat.zero`, and `n+1` for
  `Nat.succ n`;
- the `String` literal `"hi"` stands for
  `String.ofList [Char.ofNat 104, Char.ofNat 105]`, the list of its Unicode
  code points.

The kernel keeps literals as they are, and expands one only when a rule
needs to see a constructor: a recursor that matches on it, a projection
out of it, or a comparison with a constructor application.

The kernel also computes with `Nat` literals. Without this, checking that
`2^64 = 18446744073709551616` would unfold `Nat.pow` into millions of
`Nat.succ` steps. When both arguments of `Nat.add` or of one of the other
operations below reduce to literals, the kernel computes the result with
`kernel.nat` instead of unfolding the definition. The definitions in
Lean's library compute the same results, so this changes only how long
checking takes. To bound that time and memory, Lean refuses to build a
number larger than `LEAN_NAT_MAX_SIZE` bytes, 128 MB by default.

This module follows `src/kernel/type_checker.cpp` and
`src/kernel/inductive.cpp`.
"""

from std.os import getenv

from kernel.errors import rejection
from kernel.environment import Kernel
from kernel.expr import CONST, NAT_LIT, STR_LIT
from kernel.nat import (
    BigNat,
    add,
    compare,
    div,
    from_decimal,
    gcd,
    land,
    lor,
    lxor,
    mod,
    mul,
    pow,
    shift_left,
    shift_right,
    sub,
    to_decimal,
)

comptime NAT_MAX_SIZE_DEFAULT = 128 * 1024 * 1024
comptime UINT_MAX = 4294967295


def nat_max_size() -> Int:
    """The size limit, from `LEAN_NAT_MAX_SIZE` if it holds a number."""
    var s = getenv("LEAN_NAT_MAX_SIZE")
    if s == "":
        return NAT_MAX_SIZE_DEFAULT
    for c in s.as_bytes():
        if c < UInt8(ord("0")) or c > UInt8(ord("9")):
            return NAT_MAX_SIZE_DEFAULT
    var v = from_decimal(s)
    if not v.fits(Int.MAX):
        return Int.MAX
    return v.to_int()


def check_nat_size(k: Kernel, num_bytes: Int) raises:
    if num_bytes > k.nat_max_size:
        raise rejection(
            "the kernel refused a `Nat` numeral because its size exceeds the"
            " maximum; increase the LEAN_NAT_MAX_SIZE environment variable"
            " to allow it"
        )


def is_nat_lit_ext(k: Kernel, e: Int) -> Bool:
    """A literal, or `Nat.zero`, which is the literal `0` in disguise."""
    var n = k.exprs.node(e)
    if n.kind == NAT_LIT:
        return True
    return (
        n.kind == CONST
        and n.a == k.builtins.nat_zero
        and len(k.exprs.levels_of(e)) == 0
    )


def nat_value(k: Kernel, e: Int) -> BigNat:
    """The number that `is_nat_lit_ext` accepted."""
    if k.exprs.kind(e) == CONST:
        return BigNat()
    return from_decimal(k.exprs.literal_value(e))


def mk_nat_lit(mut k: Kernel, v: BigNat) -> Int:
    return k.exprs.literal(NAT_LIT, to_decimal(v))


def nat_lit_to_constructor(mut k: Kernel, e: Int) -> Int:
    """`0` becomes `Nat.zero`, and `n+1` becomes `Nat.succ n`."""
    var v = nat_value(k, e)
    if v.is_zero():
        return k.exprs.const(k.builtins.nat_zero, [], k.levels)
    var succ = k.exprs.const(k.builtins.nat_succ, [], k.levels)
    return k.exprs.app(succ, mk_nat_lit(k, sub(v, BigNat(1))))


def string_lit_to_constructor(mut k: Kernel, e: Int) -> Int:
    """`"hi"` becomes `String.ofList [Char.ofNat 104, Char.ofNat 105]`."""
    var b = k.builtins.copy()
    var zero = k.levels.zero()
    var char = k.exprs.const(b.char, [], k.levels)
    var cons = k.exprs.app(k.exprs.const(b.list_cons, [zero], k.levels), char)
    var r = k.exprs.app(k.exprs.const(b.list_nil, [zero], k.levels), char)
    var char_of_nat = k.exprs.const(b.char_of_nat, [], k.levels)
    var code_points = List[Int]()
    for c in k.exprs.literal_value(e).codepoints():
        code_points.append(Int(c.to_u32()))
    for i in reversed(range(len(code_points))):
        var c = k.exprs.app(char_of_nat, mk_nat_lit(k, BigNat(code_points[i])))
        r = k.exprs.mk_app(cons, [c, r])
    return k.exprs.app(k.exprs.const(b.string_of_list, [], k.levels), r)


def _count_arg(n: BigNat, op: String) raises -> Int:
    """Lean's runtime needs the exponent of `Nat.pow` and the shift of
    `Nat.shiftLeft` to fit in 32 bits."""
    if not n.fits(UINT_MAX):
        raise rejection(
            "the kernel refused to evaluate `"
            + op
            + "` because its second argument does not fit in a 32-bit"
            " unsigned integer"
        )
    return n.to_int()


def _bool(mut k: Kernel, b: Bool) -> Int:
    var name = k.builtins.bool_true if b else k.builtins.bool_false
    return k.exprs.const(name, [], k.levels)


def nat_binop(mut k: Kernel, op: Int, x: BigNat, y: BigNat) raises -> Int:
    """The literal, or `Bool` constant, that the operation `op` gives for
    the arguments `x` and `y`."""
    var b = k.builtins.copy()
    if op == b.nat_beq:
        return _bool(k, compare(x, y) == 0)
    if op == b.nat_ble:
        return _bool(k, compare(x, y) <= 0)
    if op == b.nat_pow:
        var exp = _count_arg(y, "Nat.pow")
        # `x^exp` takes at most `exp` times the bytes of `x`.
        if (
            compare(x, BigNat(1)) > 0
            and exp != 0
            and x.size_in_bytes() > k.nat_max_size // exp
        ):
            raise rejection(
                "the kernel refused to evaluate `Nat.pow` because the result"
                " would exceed the maximum numeral size; increase the"
                " LEAN_NAT_MAX_SIZE environment variable to allow it"
            )
        return mk_nat_lit(k, pow(x, exp))
    if op == b.nat_shift_left:
        if x.is_zero():
            return mk_nat_lit(k, BigNat())
        var count = _count_arg(y, "Nat.shiftLeft")
        check_nat_size(k, x.size_in_bytes() + count // 8 + 1)
        return mk_nat_lit(k, shift_left(x, count))
    if op == b.nat_shift_right:
        if not y.fits(x.bit_length()):
            return mk_nat_lit(k, BigNat())
        return mk_nat_lit(k, shift_right(x, y.to_int()))
    var r: BigNat
    if op == b.nat_add:
        r = add(x, y)
    elif op == b.nat_sub:
        r = sub(x, y)
    elif op == b.nat_mul:
        r = mul(x, y)
    elif op == b.nat_gcd:
        r = gcd(x, y)
    elif op == b.nat_mod:
        r = mod(x, y)
    elif op == b.nat_div:
        r = div(x, y)
    elif op == b.nat_land:
        r = land(x, y)
    elif op == b.nat_lor:
        r = lor(x, y)
    else:
        r = lxor(x, y)
    # Repeated `add`, `sub` and `mul` can build large numbers.
    if op == b.nat_add or op == b.nat_sub or op == b.nat_mul:
        check_nat_size(k, r.size_in_bytes())
    return mk_nat_lit(k, r)
