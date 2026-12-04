"""Declarations, the environment that holds them, and the local context.

The environment maps each global name to a `ConstantInfo`: its kind, its
universe parameters, its type and, for a definition, its value. The kernel
only ever adds to it, and only after checking the new declaration.

The local context records the free variables that the type checker creates
when it enters a binder. Each free variable has a type and, if it came from
a `let`, a value. Free variables are never reused, so one global table is
enough.

`Kernel` bundles all the state: the arenas for names, levels and
expressions, the environment, the local context, and the settings of the
declaration that is being checked. The type checker's functions take it as
their first argument.
"""

from kernel.errors import rejection
from kernel.expr import Exprs, NO_EXPR
from kernel.level import Levels
from kernel.name import Names

# Constant kinds.
comptime AXIOM = 0
comptime DEFN = 1
comptime THM = 2
comptime OPAQUE = 3
comptime QUOT = 4
comptime INDUCT = 5
comptime CTOR = 6
comptime REC = 7

# Reducibility hints of a definition. Lazy delta reduction unfolds the
# definition with the greater height first.
comptime HINT_OPAQUE = 0
comptime HINT_ABBREV = 1
comptime HINT_REGULAR = 2

# Definition safety.
comptime SAFE = 0
comptime UNSAFE = 1
comptime PARTIAL = 2

# Quotient constants.
comptime QUOT_TYPE = 0
comptime QUOT_CTOR = 1
comptime QUOT_LIFT = 2
comptime QUOT_IND = 3


@fieldwise_init
struct RecRule(Copyable, Equatable, Movable):
    """How a recursor computes on one constructor."""

    var ctor: Int
    var num_fields: Int
    var rhs: Int


struct ConstantInfo(Copyable, Movable):
    var kind: Int
    var name: Int
    var lparams: List[Int]
    var type: Int
    # Definitions, theorems and opaque constants.
    var value: Int
    var hint: Int
    var height: Int
    var safety: Int
    var all: List[Int]
    # Inductive types, constructors and recursors.
    var is_unsafe: Bool
    var num_params: Int
    var num_indices: Int
    var ctors: List[Int]
    var num_nested: Int
    var is_rec: Bool
    var is_reflexive: Bool
    var induct: Int
    var cidx: Int
    var num_fields: Int
    var num_motives: Int
    var num_minors: Int
    var k: Bool
    var rules: List[RecRule]
    var quot_kind: Int

    def __init__(
        out self, kind: Int, name: Int, var lparams: List[Int], type: Int
    ):
        self.kind = kind
        self.name = name
        self.lparams = lparams^
        self.type = type
        self.value = NO_EXPR
        self.hint = HINT_OPAQUE
        self.height = 0
        self.safety = SAFE
        self.all = []
        self.is_unsafe = False
        self.num_params = 0
        self.num_indices = 0
        self.ctors = []
        self.num_nested = 0
        self.is_rec = False
        self.is_reflexive = False
        self.induct = 0
        self.cidx = 0
        self.num_fields = 0
        self.num_motives = 0
        self.num_minors = 0
        self.k = False
        self.rules = []
        self.quot_kind = 0

    def has_value(self) -> Bool:
        """Whether delta reduction may unfold this constant.

        Theorems unfold too. Opaque constants and axioms do not.
        """
        return self.kind == DEFN or self.kind == THM

    def unsafe_or_partial(self) -> Bool:
        if self.kind == DEFN:
            return self.safety != SAFE
        return self.is_unsafe


@fieldwise_init
struct IndType(Copyable, Movable):
    """One type of an inductive declaration: its name, its type, and its
    constructors."""

    var name: Int
    var type: Int
    var ctor_names: List[Int]
    var ctor_types: List[Int]


struct Builtins(Copyable, Movable):
    """Names that the kernel treats specially, interned once."""

    var nat: Int
    var nat_zero: Int
    var nat_succ: Int
    var nat_binops: List[Int]
    var nat_add: Int
    var nat_sub: Int
    var nat_mul: Int
    var nat_pow: Int
    var nat_gcd: Int
    var nat_mod: Int
    var nat_div: Int
    var nat_beq: Int
    var nat_ble: Int
    var nat_land: Int
    var nat_lor: Int
    var nat_xor: Int
    var nat_shift_left: Int
    var nat_shift_right: Int
    var bool_true: Int
    var bool_false: Int
    var string: Int
    var string_of_list: Int
    var char: Int
    var char_of_nat: Int
    var list_cons: Int
    var list_nil: Int
    var eager_reduce: Int
    var dont_care: Int
    var eq: Int
    var quot: Int
    var quot_mk: Int
    var quot_lift: Int
    var quot_ind: Int

    def __init__(out self, mut names: Names):
        self.nat = names.parse("Nat")
        self.nat_zero = names.parse("Nat.zero")
        self.nat_succ = names.parse("Nat.succ")
        self.nat_add = names.parse("Nat.add")
        self.nat_sub = names.parse("Nat.sub")
        self.nat_mul = names.parse("Nat.mul")
        self.nat_pow = names.parse("Nat.pow")
        self.nat_gcd = names.parse("Nat.gcd")
        self.nat_mod = names.parse("Nat.mod")
        self.nat_div = names.parse("Nat.div")
        self.nat_beq = names.parse("Nat.beq")
        self.nat_ble = names.parse("Nat.ble")
        self.nat_land = names.parse("Nat.land")
        self.nat_lor = names.parse("Nat.lor")
        self.nat_xor = names.parse("Nat.xor")
        self.nat_shift_left = names.parse("Nat.shiftLeft")
        self.nat_shift_right = names.parse("Nat.shiftRight")
        self.nat_binops = [
            self.nat_add, self.nat_sub, self.nat_mul, self.nat_pow,
            self.nat_gcd, self.nat_mod, self.nat_div, self.nat_beq,
            self.nat_ble, self.nat_land, self.nat_lor, self.nat_xor,
            self.nat_shift_left, self.nat_shift_right,
        ]
        self.bool_true = names.parse("Bool.true")
        self.bool_false = names.parse("Bool.false")
        self.string = names.parse("String")
        self.string_of_list = names.parse("String.ofList")
        self.char = names.parse("Char")
        self.char_of_nat = names.parse("Char.ofNat")
        self.list_cons = names.parse("List.cons")
        self.list_nil = names.parse("List.nil")
        self.eager_reduce = names.parse("eagerReduce")
        self.dont_care = names.parse("dontcare")
        self.eq = names.parse("Eq")
        self.quot = names.parse("Quot")
        self.quot_mk = names.parse("Quot.mk")
        self.quot_lift = names.parse("Quot.lift")
        self.quot_ind = names.parse("Quot.ind")


struct Kernel(Movable):
    var names: Names
    var builtins: Builtins
    var levels: Levels
    var exprs: Exprs
    var constants: Dict[Int, ConstantInfo]
    var quot_initialized: Bool
    # The largest `Nat` literal, in bytes, that the kernel will build. See
    # `kernel.literals`.
    var nat_max_size: Int

    # The local context: free variable i has type fvar_types[i], the value
    # fvar_values[i] (NO_EXPR unless it came from a `let`), and a user name.
    var fvar_types: List[Int]
    var fvar_values: List[Int]
    var fvar_names: List[Int]

    # Settings of the declaration being checked. `lparams` holds the
    # declaration's universe parameters; a level may mention no others.
    var lparams: List[Int]
    var check_lparams: Bool
    var safety: Int
    var eager_reduce: Bool

    def __init__(out self):
        self.names = Names()
        self.builtins = Builtins(self.names)
        self.levels = Levels()
        self.exprs = Exprs()
        self.constants = {}
        self.quot_initialized = False
        self.nat_max_size = 128 * 1024 * 1024
        self.fvar_types = []
        self.fvar_values = []
        self.fvar_names = []
        self.lparams = []
        self.check_lparams = True
        self.safety = SAFE
        self.eager_reduce = False

    def find(self, name: Int) -> Optional[ConstantInfo]:
        return self.constants.get(name)

    def get(self, name: Int) raises -> ConstantInfo:
        var found = self.constants.get(name)
        if not found:
            raise rejection("unknown constant '" + self.names.to_string(name) + "'")
        return found.value().copy()

    def mk_local_decl(mut self, user_name: Int, type: Int, value: Int = NO_EXPR) -> Int:
        """Create a fresh free variable and return it as an expression."""
        self.fvar_types.append(type)
        self.fvar_values.append(value)
        self.fvar_names.append(user_name)
        return self.exprs.fvar(len(self.fvar_types) - 1)

    def fvar_type(self, fvar: Int) -> Int:
        return self.fvar_types[self.exprs.node(fvar).a]

    def fvar_value(self, fvar: Int) -> Int:
        return self.fvar_values[self.exprs.node(fvar).a]

    def mk_binding(
        mut self, is_lambda: Bool, fvars: List[Int], body: Int, remove_dead_let: Bool = False
    ) -> Int:
        """Close `body` over `fvars`, the inverse of opening binders.

        Each free variable becomes a lambda or Pi binder, or a `let` if it
        has a value. With `remove_dead_let`, a `let` whose variable is unused
        is dropped. This is `local_ctx::mk_binding` in Lean.
        """
        var r = self.exprs.abstract(body, fvars, len(fvars))
        var i = len(fvars)
        while i > 0:
            i -= 1
            var fvar = fvars[i]
            var id = self.exprs.node(fvar).a
            var type = self.exprs.abstract(self.fvar_types[id], fvars, i)
            var name = self.fvar_names[id]
            var value = self.fvar_values[id]
            if value != NO_EXPR:
                if not remove_dead_let or self.exprs.has_loose_bvar(r, 0):
                    var v = self.exprs.abstract(value, fvars, i)
                    r = self.exprs.let_(name, type, v, r)
                else:
                    r = self.exprs.lower_loose_bvars(r, 1, 1)
            elif is_lambda:
                r = self.exprs.lam(name, type, r)
            else:
                r = self.exprs.pi(name, type, r)
        return r

    def show(self, e: Int) -> String:
        return self.exprs.to_string(e, self.names, self.levels)

    def show_level(self, l: Int) -> String:
        return self.levels.to_string(l, self.names)
