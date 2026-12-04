"""Universe levels, the numbers in `Sort u`.

    level ::= zero | succ level | max level level | imax level level | param name

`Prop` is `Sort zero` and `Type` is `Sort (succ zero)`. A declaration can be
polymorphic in universe parameters such as `u`, so a level is an expression
over parameters rather than a plain number.

`imax u v` is the level of a function type `(a : A) → B` with `A : Sort u`
and `B : Sort v`. It equals `max u v`, except that it is `zero` when `v` is
`zero`. That exception is what makes `Prop` impredicative: a function type
that returns a proposition is a proposition, whatever its domain.

Levels are interned, so two levels are structurally equal exactly when they
have the same ID. Structural equality is too strict for the type checker,
which compares levels with `is_equivalent` and `is_geq`. Both normalize their
arguments first. This module transcribes Lean's `src/kernel/level.cpp`.
"""

from std.math import max, min

from kernel.name import Names

comptime ZERO = 0
comptime SUCC = 1
comptime MAX = 2
comptime IMAX = 3
comptime PARAM = 4


@fieldwise_init
struct LevelNode(TrivialRegisterPassable):
    var kind: Int
    # succ: a is the argument. max, imax: a and b. param: a is the name.
    var a: Int
    var b: Int
    var depth: Int
    var has_param: Bool


struct Levels(Movable):
    var nodes: List[LevelNode]
    var _ids: Dict[String, Int]

    def __init__(out self):
        self.nodes = [LevelNode(ZERO, 0, 0, 0, False)]
        self._ids = {}

    # --- Construction ----------------------------------------------------

    def _intern(mut self, kind: Int, a: Int, b: Int) -> Int:
        var key = String(kind, ",", a, ",", b)
        var found = self._ids.get(key)
        if found:
            return found.value()
        var depth = 0
        var has_param = kind == PARAM
        if kind == SUCC:
            depth = self.nodes[a].depth + 1
            has_param = self.nodes[a].has_param
        elif kind == MAX or kind == IMAX:
            depth = max(self.nodes[a].depth, self.nodes[b].depth) + 1
            has_param = self.nodes[a].has_param or self.nodes[b].has_param
        var id = len(self.nodes)
        self.nodes.append(LevelNode(kind, a, b, depth, has_param))
        self._ids[key^] = id
        return id

    def zero(self) -> Int:
        return 0

    def succ(mut self, l: Int) -> Int:
        return self._intern(SUCC, l, 0)

    def param(mut self, name: Int) -> Int:
        return self._intern(PARAM, name, 0)

    def max_core(mut self, a: Int, b: Int) -> Int:
        return self._intern(MAX, a, b)

    def imax_core(mut self, a: Int, b: Int) -> Int:
        return self._intern(IMAX, a, b)

    def kind(self, l: Int) -> Int:
        return self.nodes[l].kind

    def lhs(self, l: Int) -> Int:
        return self.nodes[l].a

    def rhs(self, l: Int) -> Int:
        return self.nodes[l].b

    def has_param(self, l: Int) -> Bool:
        return self.nodes[l].has_param

    # --- Simple observations ---------------------------------------------

    def is_explicit(self, l: Int) -> Bool:
        """True for `succ (succ ... zero)`, a plain number."""
        var cur = l
        while self.kind(cur) == SUCC:
            cur = self.lhs(cur)
        return self.kind(cur) == ZERO

    def offset_base(self, l: Int) -> Int:
        """For `succ^k l'` with `l'` not a succ, return `l'`."""
        var cur = l
        while self.kind(cur) == SUCC:
            cur = self.lhs(cur)
        return cur

    def offset(self, l: Int) -> Int:
        """For `succ^k l'` with `l'` not a succ, return `k`."""
        var cur = l
        var k = 0
        while self.kind(cur) == SUCC:
            cur = self.lhs(cur)
            k += 1
        return k

    def succ_n(mut self, l: Int, k: Int) -> Int:
        var r = l
        for _ in range(k):
            r = self.succ(r)
        return r

    def is_not_zero(self, l: Int) -> Bool:
        """True if `l` is positive for every choice of the parameters."""
        var kind = self.kind(l)
        if kind == SUCC:
            return True
        if kind == MAX:
            return self.is_not_zero(self.lhs(l)) or self.is_not_zero(self.rhs(l))
        if kind == IMAX:
            return self.is_not_zero(self.rhs(l))
        return False

    def normalizes_to_zero(self, l: Int) -> Bool:
        var kind = self.kind(l)
        if kind == ZERO:
            return True
        if kind == MAX:
            return self.normalizes_to_zero(
                self.lhs(l)
            ) and self.normalizes_to_zero(self.rhs(l))
        if kind == IMAX:
            return self.normalizes_to_zero(self.rhs(l))
        return False

    # --- Smart constructors ----------------------------------------------

    def mk_max(mut self, l1: Int, l2: Int) -> Int:
        """Build `max l1 l2`, simplifying the cases that are obviously
        redundant, exactly as Lean's `mk_max` does."""
        if self.is_explicit(l1) and self.is_explicit(l2):
            return l1 if self.nodes[l1].depth >= self.nodes[l2].depth else l2
        if l1 == l2:
            return l1
        if l1 == ZERO:
            return l2
        if l2 == ZERO:
            return l1
        if self.kind(l2) == MAX and (self.lhs(l2) == l1 or self.rhs(l2) == l1):
            return l2
        if self.kind(l1) == MAX and (self.lhs(l1) == l2 or self.rhs(l1) == l2):
            return l1
        if self.offset_base(l1) == self.offset_base(l2):
            return l1 if self.offset(l1) > self.offset(l2) else l2
        return self.max_core(l1, l2)

    def mk_imax(mut self, l1: Int, l2: Int) -> Int:
        if self.is_not_zero(l2):
            return self.mk_max(l1, l2)
        if l2 == ZERO:
            return l2
        if l1 == ZERO or l1 == self.succ(ZERO):
            return l2
        if l1 == l2:
            return l1
        return self.imax_core(l1, l2)

    # --- Substitution ----------------------------------------------------

    def instantiate(
        mut self, l: Int, params: List[Int], values: List[Int]
    ) -> Int:
        """Replace each parameter `params[i]` by `values[i]`."""
        if not self.has_param(l):
            return l
        var kind = self.kind(l)
        if kind == PARAM:
            for i in range(min(len(params), len(values))):
                if params[i] == self.lhs(l):
                    return values[i]
            return l
        if kind == SUCC:
            var arg = self.instantiate(self.lhs(l), params, values)
            return l if arg == self.lhs(l) else self.succ(arg)
        var a = self.instantiate(self.lhs(l), params, values)
        var b = self.instantiate(self.rhs(l), params, values)
        if a == self.lhs(l) and b == self.rhs(l):
            return l
        if kind == MAX:
            return self.mk_max(a, b)
        return self.mk_imax(a, b)

    def undefined_param(self, l: Int, params: List[Int]) -> Int:
        """Return a parameter of `l` missing from `params`, or -1."""
        if not self.has_param(l):
            return -1
        var kind = self.kind(l)
        if kind == PARAM:
            return -1 if self.lhs(l) in params else self.lhs(l)
        var r = self.undefined_param(self.lhs(l), params)
        if r != -1 or kind == SUCC:
            return r
        return self.undefined_param(self.rhs(l), params)

    # --- Normal forms and comparison -------------------------------------

    def _norm_lt(self, a: Int, b: Int, names: Names) -> Bool:
        """A total order with `zero` least and `succ l` right after `l`."""
        if a == b:
            return False
        var l1 = self.offset_base(a)
        var l2 = self.offset_base(b)
        if l1 == l2:
            return self.offset(a) < self.offset(b)
        if self.kind(l1) != self.kind(l2):
            return self.kind(l1) < self.kind(l2)
        if self.kind(l1) == PARAM:
            return names.compare(self.lhs(l1), self.lhs(l2)) < 0
        if self.lhs(l1) != self.lhs(l2):
            return self._norm_lt(self.lhs(l1), self.lhs(l2), names)
        return self._norm_lt(self.rhs(l1), self.rhs(l2), names)

    def _push_max_args(self, l: Int, mut out: List[Int]):
        if self.kind(l) == MAX:
            self._push_max_args(self.lhs(l), out)
            self._push_max_args(self.rhs(l), out)
        else:
            out.append(l)

    def _mk_max_list(mut self, args: List[Int]) -> Int:
        var n = len(args)
        if n == 1:
            return args[0]
        var r = self.mk_max(args[n - 2], args[n - 1])
        var i = n - 2
        while i > 0:
            i -= 1
            r = self.mk_max(args[i], r)
        return r

    def normalize(mut self, l: Int, names: Names) -> Int:
        """Rewrite `l` into a normal form. Two levels are equal for every
        choice of parameters when their normal forms are equal."""
        var k = self.offset(l)
        var r = self.offset_base(l)
        var kind = self.kind(r)
        if kind == ZERO or kind == PARAM:
            return l
        if kind == IMAX:
            var a = self.normalize(self.lhs(r), names)
            var b = self.normalize(self.rhs(r), names)
            return self.succ_n(self.mk_imax(a, b), k)
        # A max: flatten nested maxes, normalize each argument, sort, and
        # drop the arguments that another one subsumes.
        var todo = List[Int]()
        self._push_max_args(r, todo)
        var args = List[Int]()
        for a in todo:
            self._push_max_args(self.normalize(a, names), args)
        self._sort(args, names)
        var kept = List[Int]()
        var i = 0
        if self.is_explicit(args[i]):
            while i + 1 < len(args) and self.is_explicit(args[i + 1]):
                i += 1
            # The largest explicit level `n` is subsumed by `succ^m l` when
            # `m >= n`.
            var n = self.offset(args[i])
            for j in range(i + 1, len(args)):
                if self.offset(args[j]) >= n:
                    i += 1
                    break
        kept.append(args[i])
        var prev = args[i]
        i += 1
        while i < len(args):
            var cur = args[i]
            if self.offset_base(prev) == self.offset_base(cur):
                # Same base: keep only the larger offset.
                if self.offset(prev) < self.offset(cur):
                    prev = cur
                    kept[len(kept) - 1] = cur
            else:
                prev = cur
                kept.append(cur)
            i += 1
        for j in range(len(kept)):
            kept[j] = self.succ_n(kept[j], k)
        return self._mk_max_list(kept)

    def _sort(self, mut args: List[Int], names: Names):
        # Insertion sort keeps the code short. The lists are tiny.
        for i in range(1, len(args)):
            var x = args[i]
            var j = i
            while j > 0 and self._norm_lt(x, args[j - 1], names):
                args[j] = args[j - 1]
                j -= 1
            args[j] = x

    def is_equivalent(mut self, a: Int, b: Int, names: Names) -> Bool:
        return a == b or self.normalize(a, names) == self.normalize(b, names)

    def is_geq(mut self, a: Int, b: Int, names: Names) -> Bool:
        """True if `a >= b` for every choice of the parameters."""
        return self._is_geq_core(
            self.normalize(a, names), self.normalize(b, names), names
        )

    def _is_geq_core(mut self, l1: Int, l2: Int, names: Names) -> Bool:
        if l1 == l2 or l2 == ZERO:
            return True
        if self.kind(l2) == MAX:
            return self.is_geq(l1, self.lhs(l2), names) and self.is_geq(
                l1, self.rhs(l2), names
            )
        if self.kind(l1) == MAX and (
            self.is_geq(self.lhs(l1), l2, names)
            or self.is_geq(self.rhs(l1), l2, names)
        ):
            return True
        if self.kind(l2) == IMAX:
            return self.is_geq(l1, self.lhs(l2), names) and self.is_geq(
                l1, self.rhs(l2), names
            )
        if self.kind(l1) == IMAX:
            return self.is_geq(self.rhs(l1), l2, names)
        var b1 = self.offset_base(l1)
        var b2 = self.offset_base(l2)
        var k1 = self.offset(l1)
        var k2 = self.offset(l2)
        if b1 == b2 or b2 == ZERO:
            return k1 >= k2
        if k1 == k2 and k1 > 0:
            return self.is_geq(b1, b2, names)
        return False

    # --- Printing --------------------------------------------------------

    def to_string(self, l: Int, names: Names) -> String:
        if self.is_explicit(l):
            return String(self.offset(l))
        var kind = self.kind(l)
        if kind == PARAM:
            return names.to_string(self.lhs(l))
        if kind == SUCC:
            return "succ " + self._child(self.lhs(l), names)
        var op = "max " if kind == MAX else "imax "
        return (
            op
            + self._child(self.lhs(l), names)
            + " "
            + self._child(self.rhs(l), names)
        )

    def _child(self, l: Int, names: Names) -> String:
        if self.is_explicit(l) or self.kind(l) == PARAM:
            return self.to_string(l, names)
        return "(" + self.to_string(l, names) + ")"
