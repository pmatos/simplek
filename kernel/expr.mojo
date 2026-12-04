"""Expressions, and the operations that move them between scopes.

    expr ::= bvar i            a bound variable, as a de Bruijn index
           | fvar x            a free variable, from the local context
           | sort u            Sort u
           | const c [u...]    a global constant, at some universe levels
           | app f a           f a
           | lam x A b         fun (x : A) => b
           | pi x A B          (x : A) → B
           | let x A v b       let x : A := v; b
           | lit n             a Nat or String literal
           | mdata e           e, with metadata that the kernel ignores
           | proj S i e        field i of e, whose type is the structure S

Binders use de Bruijn indices: `bvar 0` is the nearest enclosing binder.
Lean's kernel never works on a term with loose bound variables, those that
point past the outermost binder. To enter a binder it replaces the loose
`bvar 0` of the body with a fresh free variable whose type is recorded in
the local context. This is the "locally nameless" representation.

Expressions live in an arena and are named by their index. They are never
modified, and they are not shared by structure, so a new term is a new
index. Each node caches three facts about its subterms, because almost
every operation starts by asking them:

- `loose`: one more than the largest loose bound variable index, or 0 if
  the term is closed.
- `has_fvar`: whether the term mentions a free variable.
- `has_lparam`: whether the term mentions a universe parameter.

This module transcribes `instantiate.cpp`, `abstract.cpp` and parts of
`expr.cpp` from Lean's `src/kernel/`.
"""

from std.math import max

from kernel.level import Levels
from kernel.name import Names

comptime BVAR = 0
comptime FVAR = 1
comptime SORT = 2
comptime CONST = 3
comptime APP = 4
comptime LAM = 5
comptime PI = 6
comptime LET = 7
comptime NAT_LIT = 8
comptime STR_LIT = 9
comptime MDATA = 10
comptime PROJ = 11

comptime NO_EXPR = -1


@fieldwise_init
struct ExprNode(TrivialRegisterPassable):
    var kind: Int
    # bvar: a is the index.  fvar: a is the free variable's ID.
    # sort: a is the level.  const: a is the name, b the list of levels.
    # app: a is the function, b the argument.
    # lam, pi: a is the binder name, b the domain, c the body.
    # let: a is the name, b the type, c the value, d the body.
    # nat and string literals: a indexes `Exprs.literals`.
    # mdata: a is the expression.  proj: a is the structure name, b the
    # field index, c the expression.
    var a: Int
    var b: Int
    var c: Int
    var d: Int
    var loose: Int
    var has_fvar: Bool
    var has_lparam: Bool


struct Exprs(Movable):
    var nodes: List[ExprNode]
    var level_lists: List[List[Int]]
    var literals: List[String]

    def __init__(out self):
        self.nodes = []
        self.level_lists = []
        self.literals = []

    # --- Construction ----------------------------------------------------

    def _add(
        mut self,
        kind: Int,
        a: Int,
        b: Int = 0,
        c: Int = 0,
        d: Int = 0,
        loose: Int = 0,
        has_fvar: Bool = False,
        has_lparam: Bool = False,
    ) -> Int:
        self.nodes.append(
            ExprNode(kind, a, b, c, d, loose, has_fvar, has_lparam)
        )
        return len(self.nodes) - 1

    def bvar(mut self, index: Int) -> Int:
        return self._add(BVAR, index, loose=index + 1)

    def fvar(mut self, id: Int) -> Int:
        return self._add(FVAR, id, has_fvar=True)

    def sort(mut self, level: Int, levels: Levels) -> Int:
        return self._add(SORT, level, has_lparam=levels.has_param(level))

    def const(mut self, name: Int, var us: List[Int], levels: Levels) -> Int:
        var has_lparam = False
        for u in us:
            has_lparam = has_lparam or levels.has_param(u)
        self.level_lists.append(us^)
        return self._add(
            CONST, name, len(self.level_lists) - 1, has_lparam=has_lparam
        )

    def app(mut self, f: Int, arg: Int) -> Int:
        var nf = self.nodes[f]
        var na = self.nodes[arg]
        return self._add(
            APP,
            f,
            arg,
            loose=max(nf.loose, na.loose),
            has_fvar=nf.has_fvar or na.has_fvar,
            has_lparam=nf.has_lparam or na.has_lparam,
        )

    def binder(mut self, kind: Int, name: Int, domain: Int, body: Int) -> Int:
        var ndom = self.nodes[domain]
        var nb = self.nodes[body]
        return self._add(
            kind,
            name,
            domain,
            body,
            loose=max(ndom.loose, nb.loose - 1),
            has_fvar=ndom.has_fvar or nb.has_fvar,
            has_lparam=ndom.has_lparam or nb.has_lparam,
        )

    def lam(mut self, name: Int, domain: Int, body: Int) -> Int:
        return self.binder(LAM, name, domain, body)

    def pi(mut self, name: Int, domain: Int, body: Int) -> Int:
        return self.binder(PI, name, domain, body)

    def let_(mut self, name: Int, type: Int, value: Int, body: Int) -> Int:
        var nt = self.nodes[type]
        var nv = self.nodes[value]
        var nb = self.nodes[body]
        return self._add(
            LET,
            name,
            type,
            value,
            body,
            loose=max(max(nt.loose, nv.loose), nb.loose - 1),
            has_fvar=nt.has_fvar or nv.has_fvar or nb.has_fvar,
            has_lparam=nt.has_lparam or nv.has_lparam or nb.has_lparam,
        )

    def literal(mut self, kind: Int, var value: String) -> Int:
        self.literals.append(value^)
        return self._add(kind, len(self.literals) - 1)

    def mdata(mut self, e: Int) -> Int:
        var n = self.nodes[e]
        return self._add(
            MDATA,
            e,
            loose=n.loose,
            has_fvar=n.has_fvar,
            has_lparam=n.has_lparam,
        )

    def proj(mut self, struct_name: Int, index: Int, e: Int) -> Int:
        var n = self.nodes[e]
        return self._add(
            PROJ,
            struct_name,
            index,
            e,
            loose=n.loose,
            has_fvar=n.has_fvar,
            has_lparam=n.has_lparam,
        )

    # --- Accessors -------------------------------------------------------

    def kind(self, e: Int) -> Int:
        return self.nodes[e].kind

    def node(self, e: Int) -> ExprNode:
        return self.nodes[e]

    def loose(self, e: Int) -> Int:
        return self.nodes[e].loose

    def has_loose_bvars(self, e: Int) -> Bool:
        return self.nodes[e].loose > 0

    def has_fvar(self, e: Int) -> Bool:
        return self.nodes[e].has_fvar

    def is_binder(self, e: Int) -> Bool:
        var k = self.kind(e)
        return k == LAM or k == PI

    def binding_domain(self, e: Int) -> Int:
        return self.nodes[e].b

    def binding_body(self, e: Int) -> Int:
        return self.nodes[e].c

    def levels_of(self, e: Int) -> List[Int]:
        return self.level_lists[self.nodes[e].b].copy()

    def literal_value(self, e: Int) -> String:
        return self.literals[self.nodes[e].a]

    # --- Applications ----------------------------------------------------

    def app_fn(self, e: Int) -> Int:
        """The head of `f a1 ... an`, which is `f`."""
        var cur = e
        while self.kind(cur) == APP:
            cur = self.nodes[cur].a
        return cur

    def app_args(self, e: Int) -> List[Int]:
        """The arguments of `f a1 ... an`, in order."""
        var args = List[Int]()
        var cur = e
        while self.kind(cur) == APP:
            args.append(self.nodes[cur].b)
            cur = self.nodes[cur].a
        args.reverse()
        return args^

    def num_args(self, e: Int) -> Int:
        var n = 0
        var cur = e
        while self.kind(cur) == APP:
            n += 1
            cur = self.nodes[cur].a
        return n

    def mk_app(mut self, f: Int, args: List[Int], start: Int = 0) -> Int:
        """Apply `f` to `args[start:]`."""
        var r = f
        for i in range(start, len(args)):
            r = self.app(r, args[i])
        return r

    # --- Moving between scopes -------------------------------------------

    def instantiate(mut self, e: Int, subst: List[Int], start: Int = 0) -> Int:
        """Replace loose `bvar (start + i)` with `subst[i]`.

        Indices past the substitution drop by `len(subst)`, because the
        binders they skipped over are gone. This is `instantiate` in Lean.
        """
        return self._instantiate(e, subst, start, 0, False)

    def instantiate1(mut self, e: Int, value: Int) -> Int:
        return self.instantiate(e, [value])

    def instantiate_rev(mut self, e: Int, subst: List[Int]) -> Int:
        """Like `instantiate`, but `bvar 0` takes the last element.

        This fits a list of free variables opened from the outside in.
        """
        return self._instantiate(e, subst, 0, 0, True)

    def _instantiate(
        mut self,
        e: Int,
        subst: List[Int],
        start: Int,
        offset: Int,
        reverse: Bool,
    ) -> Int:
        var n = self.nodes[e]
        var s = start + offset
        if s >= n.loose or len(subst) == 0:
            return e
        if n.kind == BVAR:
            # The range check above guarantees n.a >= s.
            if n.a < s + len(subst):
                var i = n.a - s
                var value = subst[len(subst) - 1 - i] if reverse else subst[i]
                return self.lift_loose_bvars(value, offset)
            return self.bvar(n.a - len(subst))
        if n.kind == APP:
            var f = self._instantiate(n.a, subst, start, offset, reverse)
            var a = self._instantiate(n.b, subst, start, offset, reverse)
            return self.app(f, a)
        if n.kind == LAM or n.kind == PI:
            var d = self._instantiate(n.b, subst, start, offset, reverse)
            var b = self._instantiate(n.c, subst, start, offset + 1, reverse)
            return self.binder(n.kind, n.a, d, b)
        if n.kind == LET:
            var t = self._instantiate(n.b, subst, start, offset, reverse)
            var v = self._instantiate(n.c, subst, start, offset, reverse)
            var b = self._instantiate(n.d, subst, start, offset + 1, reverse)
            return self.let_(n.a, t, v, b)
        if n.kind == MDATA:
            return self.mdata(
                self._instantiate(n.a, subst, start, offset, reverse)
            )
        # The only other kind with loose bound variables is a projection.
        return self.proj(
            n.a, n.b, self._instantiate(n.c, subst, start, offset, reverse)
        )

    def lift_loose_bvars(mut self, e: Int, amount: Int, start: Int = 0) -> Int:
        """Add `amount` to every loose bound variable at or above `start`.

        Needed when a term moves under `amount` new binders.
        """
        return self._shift(e, amount, start, 0)

    def lower_loose_bvars(mut self, e: Int, amount: Int, start: Int) -> Int:
        """Subtract `amount` from every loose bound variable at or above
        `start`. The caller guarantees that none falls below `start`."""
        return self._shift(e, -amount, start, 0)

    def _shift(mut self, e: Int, amount: Int, start: Int, offset: Int) -> Int:
        var n = self.nodes[e]
        var s = start + offset
        if amount == 0 or s >= n.loose:
            return e
        if n.kind == BVAR:
            return self.bvar(n.a + amount)
        if n.kind == APP:
            var f = self._shift(n.a, amount, start, offset)
            var a = self._shift(n.b, amount, start, offset)
            return self.app(f, a)
        if n.kind == LAM or n.kind == PI:
            var d = self._shift(n.b, amount, start, offset)
            var b = self._shift(n.c, amount, start, offset + 1)
            return self.binder(n.kind, n.a, d, b)
        if n.kind == LET:
            var t = self._shift(n.b, amount, start, offset)
            var v = self._shift(n.c, amount, start, offset)
            var b = self._shift(n.d, amount, start, offset + 1)
            return self.let_(n.a, t, v, b)
        if n.kind == MDATA:
            return self.mdata(self._shift(n.a, amount, start, offset))
        return self.proj(n.a, n.b, self._shift(n.c, amount, start, offset))

    def has_loose_bvar(self, e: Int, index: Int) -> Bool:
        """Whether loose `bvar index` occurs in `e`."""
        var n = self.nodes[e]
        if index >= n.loose:
            return False
        if n.kind == BVAR:
            return n.a == index
        if n.kind == APP:
            return self.has_loose_bvar(n.a, index) or self.has_loose_bvar(
                n.b, index
            )
        if n.kind == LAM or n.kind == PI:
            return self.has_loose_bvar(n.b, index) or self.has_loose_bvar(
                n.c, index + 1
            )
        if n.kind == LET:
            return (
                self.has_loose_bvar(n.b, index)
                or self.has_loose_bvar(n.c, index)
                or self.has_loose_bvar(n.d, index + 1)
            )
        if n.kind == MDATA:
            return self.has_loose_bvar(n.a, index)
        return self.has_loose_bvar(n.c, index)

    def abstract(mut self, e: Int, fvars: List[Int], count: Int) -> Int:
        """Turn the first `count` free variables of `fvars` back into bound
        variables. The last of them becomes `bvar 0`.

        `fvars` holds free variable expressions. This undoes
        `instantiate_rev`, and is how a body opened with free variables is
        closed again under its binders.
        """
        return self._abstract(e, fvars, count, 0)

    def _abstract(
        mut self, e: Int, fvars: List[Int], count: Int, offset: Int
    ) -> Int:
        var n = self.nodes[e]
        if not n.has_fvar:
            return e
        if n.kind == FVAR:
            var i = count
            while i > 0:
                i -= 1
                if self.nodes[fvars[i]].a == n.a:
                    return self.bvar(offset + count - i - 1)
            return e
        if n.kind == APP:
            var f = self._abstract(n.a, fvars, count, offset)
            var a = self._abstract(n.b, fvars, count, offset)
            return self.app(f, a)
        if n.kind == LAM or n.kind == PI:
            var d = self._abstract(n.b, fvars, count, offset)
            var b = self._abstract(n.c, fvars, count, offset + 1)
            return self.binder(n.kind, n.a, d, b)
        if n.kind == LET:
            var t = self._abstract(n.b, fvars, count, offset)
            var v = self._abstract(n.c, fvars, count, offset)
            var b = self._abstract(n.d, fvars, count, offset + 1)
            return self.let_(n.a, t, v, b)
        if n.kind == MDATA:
            return self.mdata(self._abstract(n.a, fvars, count, offset))
        return self.proj(n.a, n.b, self._abstract(n.c, fvars, count, offset))

    def instantiate_lparams(
        mut self,
        e: Int,
        params: List[Int],
        values: List[Int],
        mut levels: Levels,
    ) -> Int:
        """Replace universe parameters by levels throughout `e`."""
        var n = self.nodes[e]
        if not n.has_lparam:
            return e
        if n.kind == SORT:
            return self.sort(levels.instantiate(n.a, params, values), levels)
        if n.kind == CONST:
            var us = List[Int]()
            for u in self.level_lists[n.b]:
                us.append(levels.instantiate(u, params, values))
            return self.const(n.a, us^, levels)
        if n.kind == APP:
            var f = self.instantiate_lparams(n.a, params, values, levels)
            var a = self.instantiate_lparams(n.b, params, values, levels)
            return self.app(f, a)
        if n.kind == LAM or n.kind == PI:
            var d = self.instantiate_lparams(n.b, params, values, levels)
            var b = self.instantiate_lparams(n.c, params, values, levels)
            return self.binder(n.kind, n.a, d, b)
        if n.kind == LET:
            var t = self.instantiate_lparams(n.b, params, values, levels)
            var v = self.instantiate_lparams(n.c, params, values, levels)
            var b = self.instantiate_lparams(n.d, params, values, levels)
            return self.let_(n.a, t, v, b)
        if n.kind == MDATA:
            return self.mdata(
                self.instantiate_lparams(n.a, params, values, levels)
            )
        return self.proj(
            n.a, n.b, self.instantiate_lparams(n.c, params, values, levels)
        )

    def cheap_beta_reduce(mut self, e: Int) -> Int:
        """Reduce `(fun x1 ... xn => b) a1 ... am` when that is cheap: when
        `b` does not use the parameters, or is one of them."""
        if self.kind(e) != APP:
            return e
        var f = self.app_fn(e)
        if self.kind(f) != LAM:
            return e
        var args = self.app_args(e)
        var i = 0
        while self.kind(f) == LAM and i < len(args):
            i += 1
            f = self.binding_body(f)
        if not self.has_loose_bvars(f):
            return self.mk_app(f, args, i)
        if self.kind(f) == BVAR:
            return self.mk_app(args[i - self.nodes[f].a - 1], args, i)
        return e

    # --- Equality --------------------------------------------------------

    def mentions(self, e: Int, consts: List[Int]) -> Bool:
        """Whether `e` contains a constant whose name is in `consts`."""
        var n = self.nodes[e]
        if n.kind == CONST:
            return n.a in consts
        if n.kind == APP:
            return self.mentions(n.a, consts) or self.mentions(n.b, consts)
        if n.kind == LAM or n.kind == PI:
            return self.mentions(n.b, consts) or self.mentions(n.c, consts)
        if n.kind == LET:
            return (
                self.mentions(n.b, consts)
                or self.mentions(n.c, consts)
                or self.mentions(n.d, consts)
            )
        if n.kind == MDATA:
            return self.mentions(n.a, consts)
        if n.kind == PROJ:
            return self.mentions(n.c, consts)
        return False

    def equal(self, a: Int, b: Int) -> Bool:
        """Structural equality. Binder names and binder information do not
        count, and neither does metadata, which the export drops."""
        if a == b:
            return True
        var na = self.nodes[a]
        var nb = self.nodes[b]
        if na.kind != nb.kind or na.loose != nb.loose:
            return False
        if na.has_fvar != nb.has_fvar or na.has_lparam != nb.has_lparam:
            return False
        var k = na.kind
        if k == BVAR or k == FVAR or k == SORT:
            return na.a == nb.a
        if k == NAT_LIT or k == STR_LIT:
            return self.literals[na.a] == self.literals[nb.a]
        if k == CONST:
            return (
                na.a == nb.a and self.level_lists[na.b] == self.level_lists[nb.b]
            )
        if k == APP:
            return self.equal(na.b, nb.b) and self.equal(na.a, nb.a)
        if k == LAM or k == PI:
            return self.equal(na.b, nb.b) and self.equal(na.c, nb.c)
        if k == LET:
            return (
                self.equal(na.b, nb.b)
                and self.equal(na.c, nb.c)
                and self.equal(na.d, nb.d)
            )
        if k == MDATA:
            return self.equal(na.a, nb.a)
        return na.a == nb.a and na.b == nb.b and self.equal(na.c, nb.c)

    # --- Printing --------------------------------------------------------

    def to_string(self, e: Int, names: Names, levels: Levels) -> String:
        """Print `e` in a Lean-like syntax, with `#i` for bound variables
        and `_fvar.i` for free variables. Meant for error messages."""
        var n = self.nodes[e]
        var k = n.kind
        if k == BVAR:
            return String("#", n.a)
        if k == FVAR:
            return String("_fvar.", n.a)
        if k == SORT:
            if n.a == 0:
                return "Prop"
            return "Sort " + levels._child(n.a, names)
        if k == CONST:
            var s = names.to_string(n.a)
            var us = self.level_lists[n.b].copy()
            if len(us) > 0:
                s += ".{"
                for i in range(len(us)):
                    if i > 0:
                        s += ", "
                    s += levels.to_string(us[i], names)
                s += "}"
            return s
        if k == APP:
            var s = self._atom(self.app_fn(e), names, levels)
            for arg in self.app_args(e):
                s += " " + self._atom(arg, names, levels)
            return s
        if k == LAM or k == PI:
            var binder = "x" if n.a == 0 else names.to_string(n.a)
            var head = "fun " if k == LAM else ""
            var arrow = " => " if k == LAM else " → "
            return (
                head
                + "("
                + binder
                + " : "
                + self.to_string(n.b, names, levels)
                + ")"
                + arrow
                + self.to_string(n.c, names, levels)
            )
        if k == LET:
            return (
                "let "
                + names.to_string(n.a)
                + " : "
                + self.to_string(n.b, names, levels)
                + " := "
                + self.to_string(n.c, names, levels)
                + "; "
                + self.to_string(n.d, names, levels)
            )
        if k == NAT_LIT:
            return self.literals[n.a]
        if k == STR_LIT:
            return '"' + self.literals[n.a] + '"'
        if k == MDATA:
            return self.to_string(n.a, names, levels)
        return String(self._atom(n.c, names, levels), ".", n.b + 1)

    def _atom(self, e: Int, names: Names, levels: Levels) -> String:
        var k = self.kind(e)
        if k == APP or k == LAM or k == PI or k == LET:
            return "(" + self.to_string(e, names, levels) + ")"
        return self.to_string(e, names, levels)


def sublist(items: List[Int], start: Int, end: Int) -> List[Int]:
    var out = List[Int]()
    for i in range(start, end):
        out.append(items[i])
    return out^
