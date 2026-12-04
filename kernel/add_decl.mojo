"""Check a declaration and add it to the environment.

Every declaration has a name, universe parameters and a type. The checks
common to all of them come first:

- the name is new,
- no universe parameter is listed twice,
- the type is well typed and is itself a type, that is its type is a sort.

A definition, theorem or opaque constant also has a value, whose inferred
type must be definitionally equal to the declared type. A theorem's type
must be a proposition. An axiom has no value: it is simply assumed.

This module follows `src/kernel/environment.cpp`.
"""

from kernel.errors import rejection
from kernel.environment import (
    ConstantInfo,
    Kernel,
    AXIOM,
    DEFN,
    OPAQUE,
    SAFE,
    THM,
)
from kernel.type_checker import ensure_sort, infer, is_def_eq, is_prop


def _begin(mut k: Kernel, info: ConstantInfo):
    """Reset the checker's settings for a new declaration."""
    k.lparams = info.lparams.copy()
    k.check_lparams = True
    k.safety = SAFE
    k.eager_reduce = False


def check_constant_val(mut k: Kernel, info: ConstantInfo) raises:
    if info.name in k.constants:
        raise rejection(
            "constant has already been declared '" + k.names.to_string(info.name) + "'"
        )
    for i in range(len(info.lparams)):
        for j in range(i + 1, len(info.lparams)):
            if info.lparams[i] == info.lparams[j]:
                raise rejection(
                    "failed to add declaration to environment, duplicate"
                    " universe level parameter: '"
                    + k.names.to_string(info.lparams[i])
                    + "'"
                )
    if k.exprs.has_fvar(info.type):
        raise rejection("declaration has free variables")
    var sort = infer(k, info.type, False)
    _ = ensure_sort(k, sort, info.type)


def _check_value(mut k: Kernel, info: ConstantInfo) raises:
    if k.exprs.has_fvar(info.value):
        raise rejection("declaration has free variables")
    var value_type = infer(k, info.value, False)
    if not is_def_eq(k, value_type, info.type):
        raise rejection(
            "declaration type mismatch, '"
            + k.names.to_string(info.name)
            + "' has type\n  "
            + k.show(value_type)
            + "\nbut it is expected to have type\n  "
            + k.show(info.type)
        )


def add_decl(mut k: Kernel, info: ConstantInfo) raises:
    """Check an axiom, definition, theorem or opaque constant, then add it.

    Replay never passes an unsafe or partial declaration, so all of them
    are checked as safe.
    """
    _begin(k, info)
    check_constant_val(k, info)
    if info.kind == THM:
        if not is_prop(k, info.type):
            raise rejection(
                "type of theorem '"
                + k.names.to_string(info.name)
                + "' is not a proposition"
            )
    if info.kind == DEFN or info.kind == THM or info.kind == OPAQUE:
        _check_value(k, info)
    k.constants[info.name] = info.copy()
