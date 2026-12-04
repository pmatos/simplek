"""Hierarchical names such as `Nat.succ` or `_private.Foo.0.bar`.

A Lean name is a list of components, each a string or a number, read from
the root outwards. The kernel only needs to compare names, so we intern them.
Each distinct name gets one integer ID, and two names are equal exactly when
their IDs are equal. ID 0 is the anonymous name, the root of every name.
"""

comptime ANONYMOUS = 0


@fieldwise_init
struct NameNode(TrivialRegisterPassable):
    var prefix: Int
    var is_number: Bool
    # A string component lives in `Names.strings`, at index `component`.
    # A numeric component is stored in `component` directly.
    var component: Int


struct Names(Movable):
    var nodes: List[NameNode]
    var strings: List[String]
    var _ids: Dict[String, Int]

    def __init__(out self):
        self.nodes = [NameNode(ANONYMOUS, False, -1)]
        self.strings = []
        self._ids = {}

    def string(mut self, prefix: Int, component: String) -> Int:
        var key = String(prefix, "/s/", component)
        var found = self._ids.get(key)
        if found:
            return found.value()
        self.strings.append(component)
        return self._add(key^, NameNode(prefix, False, len(self.strings) - 1))

    def number(mut self, prefix: Int, component: Int) -> Int:
        var key = String(prefix, "/n/", component)
        var found = self._ids.get(key)
        if found:
            return found.value()
        return self._add(key^, NameNode(prefix, True, component))

    def _add(mut self, var key: String, node: NameNode) -> Int:
        var id = len(self.nodes)
        self.nodes.append(node)
        self._ids[key^] = id
        return id

    def parse(mut self, dotted: String) -> Int:
        """Intern a name written with dots, such as `Nat.succ`."""
        var id = ANONYMOUS
        for part in dotted.split("."):
            id = self.string(id, String(part))
        return id

    def prefix(self, id: Int) -> Int:
        return self.nodes[id].prefix

    def append(mut self, a: Int, b: Int) -> Int:
        """The components of `a` followed by those of `b`: `_nested` and
        `List` give `_nested.List`."""
        if b == ANONYMOUS:
            return a
        var node = self.nodes[b]
        var prefix = self.append(a, node.prefix)
        if node.is_number:
            return self.number(prefix, node.component)
        var component = self.strings[node.component]
        return self.string(prefix, component)

    def _is_string(self, id: Int, s: String) -> Bool:
        var node = self.nodes[id]
        return (
            id != ANONYMOUS
            and not node.is_number
            and self.strings[node.component] == s
        )

    def macro_scope_base(self, id: Int) -> Int:
        """The name without its macro scopes.

        Lean's macros make their names hygienic by adding scopes, so that
        `x` becomes `x._@.Module._hyg.12`. The base is the part before the
        last `_@`. A name without scopes is its own base."""
        var n = id
        while n != ANONYMOUS and self.nodes[n].is_number:
            n = self.nodes[n].prefix
        if not self._is_string(n, "_hyg"):
            return id
        while n != ANONYMOUS:
            n = self.nodes[n].prefix
            if self._is_string(n, "_@"):
                return self.nodes[n].prefix
        return id

    def append_after(mut self, id: Int, suffix: String) -> Int:
        """Add `suffix` to the last component, before any macro scopes:
        `a.b` becomes `a.b_ih`."""
        var base = self.macro_scope_base(id)
        var node = self.nodes[base]
        var new_base: Int
        if base != ANONYMOUS and not node.is_number:
            var component = self.strings[node.component] + suffix
            new_base = self.string(node.prefix, component)
        else:
            new_base = self.string(base, suffix)
        return self.replace_prefix(id, base, new_base)

    def append_index_after(mut self, id: Int, index: Int) -> Int:
        """`a.b` becomes `a.b_3` for the index 3."""
        return self.append_after(id, "_" + String(index))

    def is_prefix_of(self, p: Int, id: Int) -> Bool:
        """Whether `p` is `id` or one of its prefixes, as `Nat` is of `Nat.succ`."""
        var n = id
        while True:
            if n == p:
                return True
            if n == ANONYMOUS:
                return False
            n = self.nodes[n].prefix

    def replace_prefix(mut self, id: Int, p: Int, new_p: Int) -> Int:
        """Replace the prefix `p` of `id` by `new_p`: `List.cons` with `List`
        replaced by the anonymous name becomes `cons`."""
        if id == p:
            return new_p
        if id == ANONYMOUS:
            return id
        var node = self.nodes[id]
        var rest = self.replace_prefix(node.prefix, p, new_p)
        if node.is_number:
            return self.number(rest, node.component)
        var component = self.strings[node.component]
        return self.string(rest, component)

    def to_string(self, id: Int) -> String:
        if id == ANONYMOUS:
            return "[anonymous]"
        var node = self.nodes[id]
        var last: String
        if node.is_number:
            last = String(node.component)
        else:
            last = self.strings[node.component]
        if node.prefix == ANONYMOUS:
            return last
        return self.to_string(node.prefix) + "." + last

    def compare(self, a: Int, b: Int) -> Int:
        """Order names component by component from the root.

        Numbers come before strings. The result is negative, zero or
        positive. Any total order works for the kernel, which only needs
        it to sort universe levels into a normal form.
        """
        if a == b:
            return 0
        if a == ANONYMOUS:
            return -1
        if b == ANONYMOUS:
            return 1
        var na = self.nodes[a]
        var nb = self.nodes[b]
        var c = self.compare(na.prefix, nb.prefix)
        if c != 0:
            return c
        if na.is_number != nb.is_number:
            return -1 if na.is_number else 1
        if na.is_number:
            return -1 if na.component < nb.component else 1
        var sa = self.strings[na.component]
        var sb = self.strings[nb.component]
        if sa < sb:
            return -1
        return 1 if sa != sb else 0
