"""Natural numbers of any size.

Lean's `Nat` has no upper bound, and the kernel computes with `Nat`
literals directly: `2 + 3` reduces to `5` without counting through
`Nat.succ`. Lean uses the GMP library for this. simplek uses the schoolbook
algorithms instead, written out below.

A number is a list of 32-bit digits, called limbs, least significant first.
A product of two limbs fits in 64 bits, so limbs are stored as `UInt64`.
The list never ends in a zero limb, so zero is the empty list and each
number has exactly one representation.
"""

comptime LIMB_BITS = 32
comptime BASE = UInt64(1) << LIMB_BITS
comptime MASK = BASE - 1


struct BigNat(Copyable, Movable):
    var limbs: List[UInt64]

    def __init__(out self):
        self.limbs = []

    def __init__(out self, n: Int):
        """A small number. `n` must not be negative."""
        self.limbs = []
        var v = UInt64(n)
        while v != 0:
            self.limbs.append(v & MASK)
            v >>= LIMB_BITS

    def __init__(out self, *, var limbs: List[UInt64]):
        while len(limbs) > 0 and limbs[len(limbs) - 1] == 0:
            _ = limbs.pop()
        self.limbs = limbs^

    def is_zero(self) -> Bool:
        return len(self.limbs) == 0

    def bit_length(self) -> Int:
        if self.is_zero():
            return 0
        var top = self.limbs[len(self.limbs) - 1]
        var bits = 0
        while top != 0:
            bits += 1
            top >>= 1
        return (len(self.limbs) - 1) * LIMB_BITS + bits

    def bit(self, i: Int) -> Bool:
        var limb = i // LIMB_BITS
        if limb >= len(self.limbs):
            return False
        return (self.limbs[limb] >> UInt64(i % LIMB_BITS)) & 1 == 1

    def fits(self, max: Int) -> Bool:
        """Whether the number is at most `max`, a non-negative `Int`."""
        return compare(self, BigNat(max)) <= 0

    def to_int(self) -> Int:
        """The value as an `Int`. Only call this when `fits` says it does."""
        var v = 0
        for i in reversed(range(len(self.limbs))):
            v = (v << LIMB_BITS) | Int(self.limbs[i])
        return v

    def size_in_bytes(self) -> Int:
        """The memory Lean's runtime uses for this number. A number below
        2^63 fits in one machine word. A larger one uses 64-bit GMP limbs."""
        if self.bit_length() < 64:
            return 8
        return (len(self.limbs) + 1) // 2 * 8


def compare(a: BigNat, b: BigNat) -> Int:
    """-1, 0 or 1 as `a` is less than, equal to or greater than `b`."""
    if len(a.limbs) != len(b.limbs):
        return -1 if len(a.limbs) < len(b.limbs) else 1
    for i in reversed(range(len(a.limbs))):
        if a.limbs[i] != b.limbs[i]:
            return -1 if a.limbs[i] < b.limbs[i] else 1
    return 0


# --- Decimal notation ------------------------------------------------------


def from_decimal(digits: String) -> BigNat:
    var r = BigNat()
    for c in digits.as_bytes():
        r = add(mul_small(r, 10), BigNat(Int(c) - ord("0")))
    return r^


def to_decimal(a: BigNat) -> String:
    if a.is_zero():
        return "0"
    var digits = List[UInt8]()
    var rest = a.copy()
    while not rest.is_zero():
        var qr = divmod_small(rest, 10)
        digits.append(UInt8(ord("0") + Int(qr[1])))
        rest = qr[0].copy()
    digits.reverse()
    return String(unsafe_from_utf8=digits)


# --- Arithmetic ------------------------------------------------------------


def add(a: BigNat, b: BigNat) -> BigNat:
    var out = List[UInt64]()
    var carry = UInt64(0)
    for i in range(max(len(a.limbs), len(b.limbs))):
        var s = carry
        if i < len(a.limbs):
            s += a.limbs[i]
        if i < len(b.limbs):
            s += b.limbs[i]
        out.append(s & MASK)
        carry = s >> LIMB_BITS
    out.append(carry)
    return BigNat(limbs=out^)


def sub(a: BigNat, b: BigNat) -> BigNat:
    """`a - b`, or zero when `b` is larger: Lean's subtraction on `Nat`
    stops at zero."""
    if compare(a, b) <= 0:
        return BigNat()
    var out = List[UInt64]()
    var borrow = UInt64(0)
    for i in range(len(a.limbs)):
        var d = b.limbs[i] if i < len(b.limbs) else 0
        d += borrow
        if a.limbs[i] >= d:
            out.append(a.limbs[i] - d)
            borrow = 0
        else:
            out.append(a.limbs[i] + BASE - d)
            borrow = 1
    return BigNat(limbs=out^)


def mul_small(a: BigNat, m: UInt64) -> BigNat:
    """`a * m` for a single limb `m`."""
    var out = List[UInt64]()
    var carry = UInt64(0)
    for limb in a.limbs:
        var p = limb * m + carry
        out.append(p & MASK)
        carry = p >> LIMB_BITS
    out.append(carry)
    return BigNat(limbs=out^)


def mul(a: BigNat, b: BigNat) -> BigNat:
    var out = List[UInt64](length=len(a.limbs) + len(b.limbs), fill=0)
    for i in range(len(a.limbs)):
        var carry = UInt64(0)
        for j in range(len(b.limbs)):
            var p = a.limbs[i] * b.limbs[j] + out[i + j] + carry
            out[i + j] = p & MASK
            carry = p >> LIMB_BITS
        out[i + len(b.limbs)] += carry
    return BigNat(limbs=out^)


def divmod_small(a: BigNat, d: UInt64) -> Tuple[BigNat, UInt64]:
    """Divide by a single nonzero limb `d`: the quotient and the
    remainder."""
    var out = List[UInt64](length=len(a.limbs), fill=0)
    var r = UInt64(0)
    for i in reversed(range(len(a.limbs))):
        var cur = (r << LIMB_BITS) | a.limbs[i]
        out[i] = cur // d
        r = cur % d
    return (BigNat(limbs=out^), r)


def divmod(a: BigNat, b: BigNat) -> Tuple[BigNat, BigNat]:
    """The quotient and remainder of `a / b`. As in Lean, dividing by zero
    gives zero, with remainder `a`."""
    if b.is_zero():
        return (BigNat(), a.copy())
    if len(b.limbs) == 1:
        var qr = divmod_small(a, b.limbs[0])
        return (qr[0].copy(), BigNat(Int(qr[1])))
    # Long division in base 2: bring down one bit of `a` at a time.
    var q = List[UInt64](length=len(a.limbs), fill=0)
    var r = BigNat()
    for i in reversed(range(a.bit_length())):
        r = shift_left(r, 1)
        if a.bit(i):
            r = add(r, BigNat(1))
        if compare(r, b) >= 0:
            r = sub(r, b)
            q[i // LIMB_BITS] |= UInt64(1) << UInt64(i % LIMB_BITS)
    return (BigNat(limbs=q^), r^)


def div(a: BigNat, b: BigNat) -> BigNat:
    return divmod(a, b)[0].copy()


def mod(a: BigNat, b: BigNat) -> BigNat:
    return divmod(a, b)[1].copy()


def gcd(a: BigNat, b: BigNat) -> BigNat:
    """Euclid's algorithm."""
    var x = a.copy()
    var y = b.copy()
    while not y.is_zero():
        var r = mod(x, y)
        x = y^
        y = r^
    return x^


def pow(base: BigNat, exp: Int) -> BigNat:
    """`base ^ exp`, by repeated squaring."""
    var result = BigNat(1)
    var square = base.copy()
    var e = exp
    while e > 0:
        if e & 1 == 1:
            result = mul(result, square)
        e >>= 1
        if e > 0:
            square = mul(square, square)
    return result^


# --- Bits ------------------------------------------------------------------


def land(a: BigNat, b: BigNat) -> BigNat:
    var out = List[UInt64]()
    for i in range(min(len(a.limbs), len(b.limbs))):
        out.append(a.limbs[i] & b.limbs[i])
    return BigNat(limbs=out^)


def lor(a: BigNat, b: BigNat) -> BigNat:
    var out = List[UInt64]()
    for i in range(max(len(a.limbs), len(b.limbs))):
        var x = a.limbs[i] if i < len(a.limbs) else 0
        var y = b.limbs[i] if i < len(b.limbs) else 0
        out.append(x | y)
    return BigNat(limbs=out^)


def lxor(a: BigNat, b: BigNat) -> BigNat:
    var out = List[UInt64]()
    for i in range(max(len(a.limbs), len(b.limbs))):
        var x = a.limbs[i] if i < len(a.limbs) else 0
        var y = b.limbs[i] if i < len(b.limbs) else 0
        out.append(x ^ y)
    return BigNat(limbs=out^)


def shift_left(a: BigNat, n: Int) -> BigNat:
    """`a * 2^n`."""
    if a.is_zero():
        return BigNat()
    var out = List[UInt64](length=n // LIMB_BITS, fill=0)
    var bits = UInt64(n % LIMB_BITS)
    var carry = UInt64(0)
    for limb in a.limbs:
        var v = (limb << bits) | carry
        out.append(v & MASK)
        carry = v >> LIMB_BITS
    out.append(carry)
    return BigNat(limbs=out^)


def shift_right(a: BigNat, n: Int) -> BigNat:
    """`a / 2^n`, rounded down."""
    var skip = n // LIMB_BITS
    if skip >= len(a.limbs):
        return BigNat()
    var bits = UInt64(n % LIMB_BITS)
    var out = List[UInt64]()
    for i in range(skip, len(a.limbs)):
        var v = a.limbs[i] >> bits
        if bits != 0 and i + 1 < len(a.limbs):
            v |= (a.limbs[i + 1] << (UInt64(LIMB_BITS) - bits)) & MASK
        out.append(v)
    return BigNat(limbs=out^)
