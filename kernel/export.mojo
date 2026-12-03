"""Read a Lean export in NDJSON format.

An export is the input that the kernel checks. Each line is one JSON
object, and later lines refer to earlier ones by index:

    {"in":1,"str":{"pre":0,"str":"Nat"}}            name 1 is `Nat`
    {"il":1,"succ":0}                                level 1 is `succ zero`
    {"ie":0,"sort":1}                                expression 0 is `Type`
    {"axiom":{"name":1,"type":0,"levelParams":[],"isUnsafe":false}}

Name 0 is the anonymous name and level 0 is `zero`. The first line holds
metadata, which is skipped. The format is described in `format_ndjson.md`
of the `lean4export` repository. This module follows Lean's reader,
`src/LeanExport/Parse.lean`, including its errors: an index bound twice,
an unknown index, or a duplicate declaration makes the whole export fail.
"""

from kernel.errors import rejection
from kernel.environment import (
    ConstantInfo,
    Kernel,
    RecRule,
    AXIOM,
    CTOR,
    DEFN,
    HINT_ABBREV,
    HINT_OPAQUE,
    HINT_REGULAR,
    INDUCT,
    OPAQUE,
    PARTIAL,
    QUOT,
    QUOT_CTOR,
    QUOT_IND,
    QUOT_LIFT,
    QUOT_TYPE,
    REC,
    SAFE,
    THM,
    UNSAFE,
)
from kernel.expr import LAM, NAT_LIT, PI, STR_LIT
from kernel.json import Json, J_OBJECT


struct Export(Movable):
    """The declarations of an export, by name, and in file order."""

    var constants: Dict[Int, ConstantInfo]
    var order: List[Int]

    def __init__(out self):
        self.constants = {}
        self.order = []


struct Reader:
    var names: Dict[Int, Int]
    var levels: Dict[Int, Int]
    var exprs: Dict[Int, Int]
    var result: Export

    def __init__(out self):
        self.names = {0: 0}
        self.levels = {0: 0}
        self.exprs = {}
        self.result = Export()

    def finish(deinit self) -> Export:
        return self.result^

    def name(self, index: Int) raises -> Int:
        var found = self.names.get(index)
        if not found:
            raise rejection(String("Name not found ", index))
        return found.value()

    def level(self, index: Int) raises -> Int:
        var found = self.levels.get(index)
        if not found:
            raise rejection(String("Level not found ", index))
        return found.value()

    def expr(self, index: Int) raises -> Int:
        var found = self.exprs.get(index)
        if not found:
            raise rejection(String("Expr not found ", index))
        return found.value()

    def name_list(self, j: Json, node: Int, what: String) raises -> List[Int]:
        var out = List[Int]()
        for item in j.array(node, what):
            out.append(self.name(j.nat(item, what)))
        return out^

    def add_const(mut self, mut k: Kernel, var info: ConstantInfo) raises:
        var name = info.name
        if name in self.result.constants:
            raise rejection("Duplicate declaration: " + k.names.to_string(name))
        self.result.constants[name] = info^
        self.result.order.append(name)


def read_export(mut k: Kernel, text: String) raises -> Export:
    var r = Reader()
    var lines = text.split("\n")
    # The first line holds metadata and is skipped. The empty piece after
    # the last newline marks the end. Any other empty line is an error.
    for i in range(1, len(lines)):
        if i == len(lines) - 1 and lines[i].byte_length() == 0:
            break
        _read_line(k, r, String(lines[i]))
    return r^.finish()


def _two_keys(j: Json, tag: String) -> Bool:
    return j.num_keys(j.root()) == 2 and j.field(j.root(), tag) != -1


def _other_key(j: Json, tag: String) -> String:
    for i in range(2):
        if j.key_at(j.root(), i) != tag:
            return j.key_at(j.root(), i)
    return ""


def _read_line(mut k: Kernel, mut r: Reader, line: String) raises:
    var j = Json(line)
    var root = j.root()
    if j.kind(root) != J_OBJECT:
        raise rejection("Expected JSON object")
    if _two_keys(j, "in"):
        var idx = j.nat(j.field(root, "in"), "name index")
        var key = _other_key(j, "in")
        var data = j.field(root, key)
        var name: Int
        if key == "str":
            var pre = r.name(j.nat(j.field(data, "pre"), "Name.str"))
            name = k.names.string(pre, j.string(j.field(data, "str"), "Name.str"))
        elif key == "num":
            var pre = r.name(j.nat(j.field(data, "pre"), "Name.num"))
            name = k.names.number(pre, j.nat(j.field(data, "i"), "Name.num"))
        else:
            raise rejection("Unknown export object with key " + key)
        if idx in r.names:
            raise rejection(String("Name index ", idx, " bound twice"))
        r.names[idx] = name
        return
    if _two_keys(j, "il"):
        var idx = j.nat(j.field(root, "il"), "level index")
        var key = _other_key(j, "il")
        var data = j.field(root, key)
        var level: Int
        if key == "succ":
            level = k.levels.succ(r.level(j.nat(data, "Level.succ")))
        elif key == "max" or key == "imax":
            var pair = j.array(data, "Level.max")
            if len(pair) != 2:
                raise rejection("Level.max invalid")
            var a = r.level(j.nat(pair[0], "Level.max"))
            var b = r.level(j.nat(pair[1], "Level.max"))
            level = k.levels.max_core(a, b) if key == "max" else k.levels.imax_core(a, b)
        elif key == "param":
            level = k.levels.param(r.name(j.nat(data, "Level.param")))
        else:
            raise rejection("Unknown export object with key " + key)
        if idx in r.levels:
            raise rejection(String("Level index ", idx, " bound twice"))
        r.levels[idx] = level
        return
    if _two_keys(j, "ie"):
        var idx = j.nat(j.field(root, "ie"), "expr index")
        var e = _read_expr(k, r, j, _other_key(j, "ie"))
        if idx in r.exprs:
            raise rejection(String("Expr index ", idx, " bound twice"))
        r.exprs[idx] = e
        return
    if j.num_keys(root) != 1:
        raise rejection("Unknown export object")
    var key = j.key_at(root, 0)
    var data = j.field(root, key)
    if j.kind(data) != J_OBJECT:
        raise rejection("Unknown export object with key " + key)
    if key == "axiom":
        var info = _header(k, r, j, data, AXIOM, "axiomInfo")
        info.is_unsafe = j.boolean(j.field(data, "isUnsafe"), "axiomInfo")
        r.add_const(k, info^)
    elif key == "def":
        var info = _header(k, r, j, data, DEFN, "defnInfo")
        info.value = r.expr(j.nat(j.field(data, "value"), "defnInfo"))
        var hints = j.field(data, "hints")
        if hints == -1:
            raise rejection("defnInfo invalid")
        if j.kind(hints) == J_OBJECT:
            info.hint = HINT_REGULAR
            # Lean stores the height as a UInt32.
            info.height = j.nat(j.field(hints, "regular"), "defnInfo") % (1 << 32)
        else:
            var h = j.string(hints, "defnInfo")
            if h == "opaque":
                info.hint = HINT_OPAQUE
            elif h == "abbrev":
                info.hint = HINT_ABBREV
            else:
                raise rejection("defnInfo invalid")
        var safety = j.string(j.field(data, "safety"), "defnInfo")
        if safety == "safe":
            info.safety = SAFE
        elif safety == "unsafe":
            info.safety = UNSAFE
        elif safety == "partial":
            info.safety = PARTIAL
        else:
            raise rejection("Unknown safety parameter: " + safety)
        info.all = r.name_list(j, j.field(data, "all"), "defnInfo")
        r.add_const(k, info^)
    elif key == "thm":
        var info = _header(k, r, j, data, THM, "thmInfo")
        info.value = r.expr(j.nat(j.field(data, "value"), "thmInfo"))
        info.all = r.name_list(j, j.field(data, "all"), "thmInfo")
        r.add_const(k, info^)
    elif key == "opaque":
        var info = _header(k, r, j, data, OPAQUE, "opaqueInfo")
        info.value = r.expr(j.nat(j.field(data, "value"), "opaqueInfo"))
        var unsafe_node = j.field(data, "isUnsafe")
        if unsafe_node != -1:
            info.is_unsafe = j.boolean(unsafe_node, "opaqueInfo")
        info.all = r.name_list(j, j.field(data, "all"), "opaqueInfo")
        r.add_const(k, info^)
    elif key == "quot":
        var info = _header(k, r, j, data, QUOT, "quotInfo")
        var kind = j.string(j.field(data, "kind"), "quotInfo")
        if kind == "type":
            info.quot_kind = QUOT_TYPE
        elif kind == "ctor":
            info.quot_kind = QUOT_CTOR
        elif kind == "lift":
            info.quot_kind = QUOT_LIFT
        elif kind == "ind":
            info.quot_kind = QUOT_IND
        else:
            raise rejection("unknown quot kind: " + kind)
        r.add_const(k, info^)
    elif key == "inductive":
        _read_inductive(k, r, j, data)
    else:
        raise rejection("Unknown export object with key " + key)


def _header(
    mut k: Kernel, r: Reader, j: Json, data: Int, kind: Int, what: String
) raises -> ConstantInfo:
    var name = r.name(j.nat(j.field(data, "name"), what))
    var lparams = r.name_list(j, j.field(data, "levelParams"), what)
    var type = r.expr(j.nat(j.field(data, "type"), what))
    return ConstantInfo(kind, name, lparams^, type)


def _read_inductive(mut k: Kernel, mut r: Reader, j: Json, data: Int) raises:
    for t in j.array(j.field(data, "types"), "Inductive"):
        var info = _header(k, r, j, t, INDUCT, "inductInfo")
        info.num_params = j.nat(j.field(t, "numParams"), "inductInfo")
        info.num_indices = j.nat(j.field(t, "numIndices"), "inductInfo")
        info.all = r.name_list(j, j.field(t, "all"), "inductInfo")
        info.ctors = r.name_list(j, j.field(t, "ctors"), "inductInfo")
        info.num_nested = j.nat(j.field(t, "numNested"), "inductInfo")
        info.is_rec = j.boolean(j.field(t, "isRec"), "inductInfo")
        info.is_unsafe = j.boolean(j.field(t, "isUnsafe"), "inductInfo")
        info.is_reflexive = j.boolean(j.field(t, "isReflexive"), "inductInfo")
        r.add_const(k, info^)
    for c in j.array(j.field(data, "ctors"), "Inductive"):
        var info = _header(k, r, j, c, CTOR, "ctorInfo")
        info.induct = r.name(j.nat(j.field(c, "induct"), "ctorInfo"))
        info.cidx = j.nat(j.field(c, "cidx"), "ctorInfo")
        info.num_params = j.nat(j.field(c, "numParams"), "ctorInfo")
        info.num_fields = j.nat(j.field(c, "numFields"), "ctorInfo")
        info.is_unsafe = j.boolean(j.field(c, "isUnsafe"), "ctorInfo")
        r.add_const(k, info^)
    for rec in j.array(j.field(data, "recs"), "Inductive"):
        var info = _header(k, r, j, rec, REC, "recInfo")
        info.all = r.name_list(j, j.field(rec, "all"), "recInfo")
        info.num_params = j.nat(j.field(rec, "numParams"), "recInfo")
        info.num_indices = j.nat(j.field(rec, "numIndices"), "recInfo")
        info.num_motives = j.nat(j.field(rec, "numMotives"), "recInfo")
        info.num_minors = j.nat(j.field(rec, "numMinors"), "recInfo")
        info.k = j.boolean(j.field(rec, "k"), "recInfo")
        info.is_unsafe = j.boolean(j.field(rec, "isUnsafe"), "recInfo")
        for rule in j.array(j.field(rec, "rules"), "recInfo"):
            var ctor = r.name(j.nat(j.field(rule, "ctor"), "recInfo"))
            var nfields = j.nat(j.field(rule, "nfields"), "recInfo")
            var rhs = r.expr(j.nat(j.field(rule, "rhs"), "recInfo"))
            info.rules.append(RecRule(ctor, nfields, rhs))
        r.add_const(k, info^)


def _binder_info_ok(info: String) -> Bool:
    return (
        info == "default"
        or info == "implicit"
        or info == "strictImplicit"
        or info == "instImplicit"
    )


def _read_expr(mut k: Kernel, r: Reader, j: Json, key: String) raises -> Int:
    var data = j.field(j.root(), key)
    if key == "bvar":
        return k.exprs.bvar(j.nat(data, "Expr.bvar"))
    if key == "sort":
        return k.exprs.sort(r.level(j.nat(data, "Expr.sort")), k.levels)
    if key == "const":
        var name = r.name(j.nat(j.field(data, "name"), "Expr.const"))
        var us = List[Int]()
        for u in j.array(j.field(data, "us"), "Expr.const"):
            us.append(r.level(j.nat(u, "Expr.const")))
        return k.exprs.const(name, us^, k.levels)
    if key == "app":
        var f = r.expr(j.nat(j.field(data, "fn"), "Expr.app"))
        var a = r.expr(j.nat(j.field(data, "arg"), "Expr.app"))
        return k.exprs.app(f, a)
    if key == "lam" or key == "forallE":
        var name = r.name(j.nat(j.field(data, "name"), "Expr.binder"))
        var type = r.expr(j.nat(j.field(data, "type"), "Expr.binder"))
        var body = r.expr(j.nat(j.field(data, "body"), "Expr.binder"))
        var info = j.string(j.field(data, "binderInfo"), "Expr.binder")
        if not _binder_info_ok(info):
            raise rejection("Invalid binder info: " + info)
        return k.exprs.binder(LAM if key == "lam" else PI, name, type, body)
    if key == "letE":
        var name = r.name(j.nat(j.field(data, "name"), "Expr.letE"))
        var type = r.expr(j.nat(j.field(data, "type"), "Expr.letE"))
        var value = r.expr(j.nat(j.field(data, "value"), "Expr.letE"))
        var body = r.expr(j.nat(j.field(data, "body"), "Expr.letE"))
        _ = j.boolean(j.field(data, "nondep"), "Expr.letE")
        return k.exprs.let_(name, type, value, body)
    if key == "proj":
        var name = r.name(j.nat(j.field(data, "typeName"), "Expr.proj"))
        var idx = j.nat(j.field(data, "idx"), "Expr.proj")
        var e = r.expr(j.nat(j.field(data, "struct"), "Expr.proj"))
        return k.exprs.proj(name, idx, e)
    if key == "natVal":
        var digits = j.string(data, "Expr.lit natVal")
        return k.exprs.literal(NAT_LIT, _canonical_nat(digits))
    if key == "strVal":
        return k.exprs.literal(STR_LIT, j.string(data, "Expr.lit strVal"))
    if key == "mdata":
        var e = r.expr(j.nat(j.field(data, "expr"), "Expr.mdata"))
        if j.kind(j.field(data, "data")) != J_OBJECT:
            raise rejection("Expr.mdata invalid")
        return k.exprs.mdata(e)
    raise rejection("Unknown export object with key " + key)


def _canonical_nat(digits: String) raises -> String:
    """Check that `digits` is a natural number and drop leading zeros."""
    if digits.byte_length() == 0:
        raise rejection("Expr.lit natVal invalid")
    var out = String()
    for b in digits.as_bytes():
        if Int(b) < ord("0") or Int(b) > ord("9"):
            raise rejection("Expr.lit natVal invalid")
        if out.byte_length() == 0 and Int(b) == ord("0"):
            continue
        out += chr(Int(b))
    if out.byte_length() == 0:
        return "0"
    return out^
