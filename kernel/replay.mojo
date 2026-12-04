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

The quotient constants are special too. Adding `Quot` adds all four of
them, so `Quot.mk`, `Quot.lift` and `Quot.ind` are left out of the replay.
At the end, any of the four that the export declares must equal the
kernel's own.

This module follows `src/Lean/Replay.lean` and the `--from-export` path of
`src/LeanChecker.lean`.
"""

from kernel.errors import is_rejection, rejection, without_tag
from kernel.add_decl import add_decl
from kernel.environment import (
    ConstantInfo,
    IndType,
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
from kernel.inductive import add_inductive
from kernel.name import ANONYMOUS
from kernel.quot import add_quot


struct Replay(Movable):
    var export: Export
    var remaining: Dict[Int, Bool]
    var pending: Dict[Int, Bool]
    var postponed_ctors: List[Int]
    var postponed_recs: List[Int]

    def __init__(out self, var export: Export) raises:
        self.remaining = {}
        for name in export.order:
            if name not in export.constants:
                continue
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


def _default_constant(mut k: Kernel) -> ConstantInfo:
    """The value that Lean uses when a lookup fails.

    Lean looks up the members of an inductive declaration with `[n]!`. When
    `n` is missing, `[n]!` does not stop the checker: it prints a PANIC and
    returns a default value, and the checker carries on. The default is an
    axiom with no name whose type is the constant `_inhabitedExprDummy`.
    Checking that type later fails, because no such constant exists. simplek
    builds the same value, so that it reaches the same verdict.
    """
    var dummy = k.names.parse("_inhabitedExprDummy")
    return ConstantInfo(AXIOM, ANONYMOUS, [], k.exprs.const(dummy, [], k.levels))


def _lookup(mut k: Kernel, r: Replay, name: Int) raises -> ConstantInfo:
    if name not in r.export.constants:
        return _default_constant(k)
    return r.export.constants[name].copy()


def _replay_inductive(mut k: Kernel, mut r: Replay, info: ConstantInfo) raises:
    """Add the whole mutual declaration that `info` belongs to."""
    var all = List[ConstantInfo]()
    for n in info.all:
        all.append(_lookup(k, r, n))
    for o in all:
        _ = r.remaining.pop(o.name, False)
        _ = r.pending.pop(o.name, False)
    var types = List[IndType]()
    var ctors = List[ConstantInfo]()
    for ci in all:
        var t = IndType(ci.name, ci.type, [], [])
        # Lean reads the constructors with `inductiveVal!`, which also
        # panics and returns a default, with no constructors, when `ci` is
        # not an inductive type.
        if ci.kind == INDUCT:
            for n in ci.ctors:
                var ctor = _lookup(k, r, n)
                t.ctor_names.append(ctor.name)
                t.ctor_types.append(ctor.type)
                ctors.append(ctor^)
        types.append(t^)
    # Make sure that everything the constructors mention is in place.
    for ctor in ctors:
        for used in used_constants(k, ctor):
            replay_constant(k, r, used)
    add_inductive(k, info.lparams.copy(), info.num_params, types^)


def replay_constant(mut k: Kernel, mut r: Replay, name: Int) raises:
    if not _is_todo(r, name):
        return
    var info = r.export.constants[name].copy()
    for used in used_constants(k, info):
        replay_constant(k, r, used)
    # A mutual declaration may have added this constant already.
    if name not in r.pending:
        return
    try:
        if info.kind == AXIOM or info.kind == DEFN or info.kind == THM or info.kind == OPAQUE:
            add_decl(k, info)
        elif info.kind == INDUCT:
            _replay_inductive(k, r, info)
        elif info.kind == CTOR:
            r.postponed_ctors.append(name)
        elif info.kind == REC:
            r.postponed_recs.append(name)
        elif info.kind == QUOT:
            # `Quot.lift` and `Quot.ind` mention `Eq`.
            replay_constant(k, r, k.builtins.eq)
            add_quot(k)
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


def same_constant(k: Kernel, a: ConstantInfo, b: ConstantInfo) -> Bool:
    """Whether two constants are equal in every field, as Lean's `==` on
    `ConstantInfo` decides. Terms are compared structurally."""
    if a.kind != b.kind or a.name != b.name or a.lparams != b.lparams:
        return False
    if not k.exprs.equal(a.type, b.type):
        return False
    if a.kind == AXIOM:
        return a.is_unsafe == b.is_unsafe
    if a.kind == DEFN:
        return (
            k.exprs.equal(a.value, b.value)
            and a.hint == b.hint
            and a.height == b.height
            and a.safety == b.safety
            and a.all == b.all
        )
    if a.kind == THM:
        return k.exprs.equal(a.value, b.value) and a.all == b.all
    if a.kind == OPAQUE:
        return (
            k.exprs.equal(a.value, b.value)
            and a.is_unsafe == b.is_unsafe
            and a.all == b.all
        )
    if a.kind == QUOT:
        return a.quot_kind == b.quot_kind
    if a.kind == INDUCT:
        return (
            a.num_params == b.num_params
            and a.num_indices == b.num_indices
            and a.all == b.all
            and a.ctors == b.ctors
            and a.num_nested == b.num_nested
            and a.is_rec == b.is_rec
            and a.is_unsafe == b.is_unsafe
            and a.is_reflexive == b.is_reflexive
        )
    if a.kind == CTOR:
        return (
            a.induct == b.induct
            and a.cidx == b.cidx
            and a.num_params == b.num_params
            and a.num_fields == b.num_fields
            and a.is_unsafe == b.is_unsafe
        )
    if len(a.rules) != len(b.rules):
        return False
    for i in range(len(a.rules)):
        ref ra = a.rules[i]
        ref rb = b.rules[i]
        if ra.ctor != rb.ctor or ra.num_fields != rb.num_fields:
            return False
        if not k.exprs.equal(ra.rhs, rb.rhs):
            return False
    return (
        a.all == b.all
        and a.num_params == b.num_params
        and a.num_indices == b.num_indices
        and a.num_motives == b.num_motives
        and a.num_minors == b.num_minors
        and a.k == b.k
        and a.is_unsafe == b.is_unsafe
    )


def _check_postponed(k: Kernel, r: Replay, names: List[Int], kind: Int, what: String) raises:
    """The exported constructors and recursors must equal the generated
    ones."""
    for name in names:
        var mine = k.find(name)
        ref theirs = r.export.constants[name]
        if not mine or mine.value().kind != kind or theirs.kind != kind:
            raise rejection("No such " + what + " " + k.names.to_string(name))
        if not same_constant(k, mine.value(), theirs):
            raise rejection("Invalid " + what + " " + k.names.to_string(name))


def replay(mut k: Kernel, var export: Export) raises:
    """Check every declaration of `export`. Raises on the first failure."""
    var b = k.builtins.copy()
    var original = export.constants.copy()
    # Adding `Quot` adds all four quotient constants.
    for name in [b.quot_mk, b.quot_lift, b.quot_ind]:
        if name in export.constants:
            _ = export.constants.pop(name)
    var r = Replay(export^)
    var order = r.export.order.copy()
    for name in order:
        if name in r.remaining:
            replay_constant(k, r, name)
    _check_postponed(k, r, r.postponed_ctors, CTOR, "constructor")
    _check_postponed(k, r, r.postponed_recs, REC, "recursor")

    for name in [b.quot, b.quot_mk, b.quot_lift, b.quot_ind]:
        if name not in original:
            continue
        var mine = k.find(name)
        if not mine:
            raise rejection(
                "Could not find quotient constant in final kernel env: "
                + k.names.to_string(name)
            )
        if not same_constant(k, original[name], mine.value()):
            raise rejection(
                "Quotient constant mismatch on: " + k.names.to_string(name)
            )
