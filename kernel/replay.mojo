"""Replay an export into an empty environment, checking every declaration.

The export lists declarations in no particular order. Replay adds each one
after the constants it mentions, so a declaration can only use what was
checked before it. A constant that is not in the export, or that is still
being replayed, as in a cycle, is unknown when the kernel meets it, and the
declaration fails.

Unsafe and partial declarations are skipped: Lean's checker does not
check them, and a safe declaration that uses one fails.

Constructors and recursors are not checked on their own. Adding an
inductive type generates them, and at the end the generated ones must
equal the exported ones.

This module follows `src/Lean/Replay.lean` and the `--from-export` path of
`src/LeanChecker.lean`.
"""

from kernel.errors import is_rejection, rejection, without_tag
from kernel.add_decl import add_decl
from kernel.environment import (
    ConstantInfo,
    Kernel,
    AXIOM,
    CTOR,
    DEFN,
    INDUCT,
    OPAQUE,
    QUOT,
    REC,
    THM,
)
from kernel.export import Export
from kernel.expr import APP, CONST, LAM, LET, MDATA, NO_EXPR, PI, PROJ


struct Replay(Movable):
    var export: Export
    var remaining: Dict[Int, Bool]
    var pending: Dict[Int, Bool]
    var postponed_ctors: List[Int]
    var postponed_recs: List[Int]

    def __init__(out self, var export: Export) raises:
        self.remaining = {}
        for name in export.order:
            var info = export.constants[name].copy()
            if not info.unsafe_or_partial():
                self.remaining[name] = True
        self.export = export^
        self.pending = {}
        self.postponed_ctors = []
        self.postponed_recs = []


def used_constants(k: Kernel, info: ConstantInfo) -> List[Int]:
    """The constants mentioned in a declaration's type and value."""
    var out = List[Int]()
    var seen = Dict[Int, Bool]()
    var visited = Dict[Int, Bool]()
    _collect(k, info.type, out, seen, visited)
    if info.value != NO_EXPR:
        _collect(k, info.value, out, seen, visited)
    elif info.kind == INDUCT:
        for c in info.ctors:
            _note(c, out, seen)
    elif info.kind == CTOR:
        _note(info.name, out, seen)
    elif info.kind == REC:
        for c in info.all:
            _note(c, out, seen)
    return out^


def _note(name: Int, mut out: List[Int], mut seen: Dict[Int, Bool]):
    if name not in seen:
        seen[name] = True
        out.append(name)


def _collect(
    k: Kernel,
    e: Int,
    mut out: List[Int],
    mut seen: Dict[Int, Bool],
    mut visited: Dict[Int, Bool],
):
    # Export terms share subterms, so remember the nodes already visited.
    if e in visited:
        return
    visited[e] = True
    var n = k.exprs.node(e)
    if n.kind == CONST:
        _note(n.a, out, seen)
    elif n.kind == APP:
        _collect(k, n.a, out, seen, visited)
        _collect(k, n.b, out, seen, visited)
    elif n.kind == LAM or n.kind == PI:
        _collect(k, n.b, out, seen, visited)
        _collect(k, n.c, out, seen, visited)
    elif n.kind == LET:
        _collect(k, n.b, out, seen, visited)
        _collect(k, n.c, out, seen, visited)
        _collect(k, n.d, out, seen, visited)
    elif n.kind == MDATA:
        _collect(k, n.a, out, seen, visited)
    elif n.kind == PROJ:
        _collect(k, n.c, out, seen, visited)


def _is_todo(mut r: Replay, name: Int) -> Bool:
    if name in r.remaining:
        _ = r.remaining.pop(name, False)
        r.pending[name] = True
        return True
    return False


def replay_constant(mut k: Kernel, mut r: Replay, name: Int) raises:
    if not _is_todo(r, name):
        return
    var info = r.export.constants[name].copy()
    for used in used_constants(k, info):
        replay_constant(k, r, used)
    if name not in r.pending:
        return
    try:
        if info.kind == AXIOM or info.kind == DEFN or info.kind == THM or info.kind == OPAQUE:
            add_decl(k, info)
        elif info.kind == INDUCT:
            raise Error("unsupported: inductive types")
        elif info.kind == CTOR:
            r.postponed_ctors.append(name)
        elif info.kind == REC:
            r.postponed_recs.append(name)
        elif info.kind == QUOT:
            raise Error("unsupported: quotients")
        _ = r.pending.pop(name, False)
    except e:
        var msg = String(e)
        if not is_rejection(msg):
            raise e^
        raise rejection(
            "while replaying declaration '"
            + k.names.to_string(name)
            + "':\n"
            + without_tag(msg)
        )


def replay(mut k: Kernel, var export: Export) raises:
    """Check every declaration of `export`. Raises on the first failure."""
    var r = Replay(export^)
    var order = r.export.order.copy()
    for name in order:
        if name in r.remaining:
            replay_constant(k, r, name)
    if len(r.postponed_ctors) > 0 or len(r.postponed_recs) > 0:
        raise Error("unsupported: constructors and recursors")
