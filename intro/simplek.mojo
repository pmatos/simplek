"""A small, Lean-style proof checker for the examples in the companion post."""

from std.math import max

comptime _sort = 0
comptime _bound = 1
comptime _constant = 2
comptime _app = 3
comptime _lambda = 4
comptime _pi = 5


struct _Expr(Copyable, Movable):
    # A sort or local variable uses first for its number. An application,
    # lambda, or Pi uses first and second for its two child expression IDs.
    # Only a global reference uses name.
    var kind: Int
    var first: Int
    var second: Int
    var name: String

    def __init__(
        out self,
        kind: Int,
        first: Int = 0,
        second: Int = 0,
        var name: String = "",
    ):
        self.kind = kind
        self.first = first
        self.second = second
        self.name = name^


@fieldwise_init
struct _Definition(TrivialRegisterPassable):
    var type_id: Int
    var value: Int


struct Kernel:
    # Expressions are immutable once stored. An ID is a slot in this list.
    # A bound variable's number instead counts binders out from its use.
    var _terms: List[_Expr]
    var _definitions: Dict[String, _Definition]

    def __init__(out self):
        self._terms = []
        self._definitions = {}

    def _add(mut self, var expression: _Expr) -> Int:
        var term = len(self._terms)
        self._terms.append(expression^)
        return term

    def _require_term(self, term: Int) raises:
        if term < 0 or term >= len(self._terms):
            raise Error("invalid expression ID")

    def _read(self, term: Int) raises -> _Expr:
        self._require_term(term)
        # Copy the record so recursive operations can append to the list.
        return self._terms[term].copy()

    def sort(mut self, level: Int) raises -> Int:
        if level < 0:
            raise Error("negative universe level")
        return self._add(_Expr(_sort, level))

    def bound(mut self, index: Int) raises -> Int:
        if index < 0:
            raise Error("negative binder index")
        return self._add(_Expr(_bound, index))

    def constant(mut self, name: String) -> Int:
        return self._add(_Expr(_constant, name=name.copy()))

    def _pair(mut self, kind: Int, first: Int, second: Int) raises -> Int:
        # Both children already exist. The expression graph cannot cycle.
        self._require_term(first)
        self._require_term(second)
        return self._add(_Expr(kind, first, second))

    def app(mut self, function: Int, argument: Int) raises -> Int:
        return self._pair(_app, function, argument)

    def lam(mut self, domain: Int, body: Int) raises -> Int:
        return self._pair(_lambda, domain, body)

    def pi(mut self, domain: Int, codomain: Int) raises -> Int:
        return self._pair(_pi, domain, codomain)

    def _definition(self, name: String) raises -> _Definition:
        if name not in self._definitions:
            raise Error(t"unknown constant: {name}")
        return self._definitions[name]

    def _shift(mut self, term: Int, amount: Int, cutoff: Int = 0) raises -> Int:
        """Move free references past `amount` new binders."""
        var node = self._read(term)
        match node.kind:
            case == _bound:
                # Indices below the cutoff belong to binders inside the term.
                if node.first < cutoff:
                    return term
                if node.first > Int.MAX - amount:
                    raise Error("binder index overflow")
                return self.bound(node.first + amount)
            case == _app:
                var function = self._shift(node.first, amount, cutoff)
                var argument = self._shift(node.second, amount, cutoff)
                return self.app(function, argument)
            case == _lambda | == _pi:
                # The binder has scope in its body and codomain. Its own
                # parameter type is still written in the outer scope.
                var domain = self._shift(node.first, amount, cutoff)
                var body = self._shift(node.second, amount, cutoff + 1)
                return self._pair(node.kind, domain, body)
            case _:
                return term

    def _instantiate(
        mut self, body: Int, argument: Int, depth: Int = 0
    ) raises -> Int:
        """Replace one binder with its argument and remove that binder."""
        var node = self._read(body)
        match node.kind:
            case == _bound:
                if node.first < depth:
                    return body
                if node.first == depth:
                    # Preserve the argument's references when inserting it
                    # beneath the binders we crossed on the way here.
                    return self._shift(argument, depth)
                # A reference beyond the removed binder is one step closer.
                return self.bound(node.first - 1)
            case == _app:
                var function = self._instantiate(node.first, argument, depth)
                var operand = self._instantiate(node.second, argument, depth)
                return self.app(function, operand)
            case == _lambda | == _pi:
                var domain = self._instantiate(node.first, argument, depth)
                var inner = self._instantiate(node.second, argument, depth + 1)
                return self._pair(node.kind, domain, inner)
            case _:
                return body

    def _whnf(mut self, term: Int) raises -> Int:
        """Expose the outer form of a checked term (weak head normal form)."""
        var current = term
        while True:
            var node = self._read(current)
            match node.kind:
                case == _constant:
                    # Delta reduction. Global definitions are closed, so
                    # unfolding one under a local binder requires no shift.
                    current = self._definition(node.name).value
                case == _app:
                    var function = self._whnf(node.first)
                    var head = self._read(function)
                    if head.kind == _lambda:
                        # Beta reduction. Substitute before looking any deeper.
                        current = self._instantiate(head.second, node.second)
                    else:
                        # A local variable at the head gives us a stuck call.
                        return self.app(function, node.second)
                case _:
                    return current

    def _def_eq(mut self, left: Int, right: Int) raises -> Bool:
        """Compare two well-typed terms in the same scope."""
        var left_node = self._read(self._whnf(left))
        var right_node = self._read(self._whnf(right))
        if left_node.kind != right_node.kind:
            return False
        match left_node.kind:
            case == _sort | == _bound:
                return left_node.first == right_node.first
            case == _app | == _lambda | == _pi:
                return self._def_eq(
                    left_node.first, right_node.first
                ) and self._def_eq(left_node.second, right_node.second)
            case _:
                raise Error("unexpected expression after reduction")

    def _sort_of(mut self, term: Int, context: List[Int]) raises -> Int:
        var type_id = self._infer(term, context)
        var head = self._read(self._whnf(type_id))
        if head.kind != _sort:
            raise Error("expected a type")
        return head.first

    def _infer(mut self, term: Int, context: List[Int]) raises -> Int:
        # The context stores parameter types from oldest to newest, each
        # written in the scope that existed before that parameter was added.
        var node = self._read(term)
        match node.kind:
            case == _sort:
                if node.first == Int.MAX:
                    raise Error("universe level overflow")
                return self.sort(node.first + 1)
            case == _bound:
                var index = node.first
                if index >= len(context):
                    raise Error("local variable is out of scope")
                var annotation = context[len(context) - 1 - index]
                # Cross the referenced binder itself and the index newer ones.
                return self._shift(annotation, index + 1)
            case == _constant:
                return self._definition(node.name).type_id
            case == _app:
                var function_type = self._infer(node.first, context)
                var function = self._read(self._whnf(function_type))
                if function.kind != _pi:
                    raise Error("expected a function")
                var argument_type = self._infer(node.second, context)
                if not self._def_eq(argument_type, function.first):
                    raise Error("argument type mismatch")
                # The result type can mention the argument, just as a
                # function body can. Both use the same substitution.
                return self._instantiate(function.second, node.second)
            case == _lambda | == _pi:
                var domain_level = self._sort_of(node.first, context)
                var inner = context.copy()
                inner.append(node.first)
                if node.kind == _lambda:
                    var body_type = self._infer(node.second, inner)
                    return self.pi(node.first, body_type)
                var codomain_level = self._sort_of(node.second, inner)
                # A function returning a proof expresses a proposition,
                # even if it takes a type or proposition as a parameter.
                if codomain_level == 0:
                    return self.sort(0)
                return self.sort(max(domain_level, codomain_level))
            case _:
                raise Error("unknown expression kind")

    def _check(mut self, statement: Int, proof: Int, theorem: Bool) raises:
        var context = List[Int]()
        var level = self._sort_of(statement, context)
        if theorem and level != 0:
            raise Error("theorem statement must have type Prop")
        var inferred = self._infer(proof, context)
        if not self._def_eq(inferred, statement):
            raise Error("type mismatch")

    def define(mut self, name: String, type_id: Int, value: Int) raises:
        if name in self._definitions:
            raise Error(t"duplicate definition: {name}")
        # Only an earlier checked definition can be named. Installing this
        # one after checking rules out self-reference and forward references.
        self._check(type_id, value, theorem=False)
        self._definitions[name.copy()] = _Definition(type_id, value)

    def check_theorem(mut self, statement: Int, proof: Int) raises:
        self._check(statement, proof, theorem=True)


def show_verdict(mut kernel: Kernel, name: String, statement: Int, proof: Int):
    try:
        kernel.check_theorem(statement, proof)
        print(t"{name}: accepted")
    except error:
        print(t"{name}: rejected ({error})")


def main() raises:
    var kernel = Kernel()
    var prop = kernel.sort(0)
    var nearest = kernel.bound(0)
    var next_outer = kernel.bound(1)

    # fun (P : Prop) (h : P) => h
    var inner_proof = kernel.lam(nearest, nearest)
    var proof = kernel.lam(prop, inner_proof)

    # (P : Prop) → P → P
    var inner_type = kernel.pi(nearest, next_outer)
    var statement = kernel.pi(prop, inner_type)
    show_verdict(kernel, "keep", statement, proof)

    # def AsProp : Prop → Prop := fun (Q : Prop) => Q
    var as_prop_type = kernel.pi(prop, prop)
    var as_prop_value = kernel.lam(prop, nearest)
    kernel.define("AsProp", as_prop_type, as_prop_value)

    # (P : Prop) → AsProp P → P
    var as_prop = kernel.constant("AsProp")
    var premise = kernel.app(as_prop, nearest)
    var computed_inner_type = kernel.pi(premise, next_outer)
    var computed_statement = kernel.pi(prop, computed_inner_type)
    show_verdict(kernel, "keepComputed", computed_statement, proof)

    # Return P instead of h.
    var wrong_inner = kernel.lam(nearest, next_outer)
    var wrong_proof = kernel.lam(prop, wrong_inner)
    show_verdict(kernel, "badKeep", computed_statement, wrong_proof)
