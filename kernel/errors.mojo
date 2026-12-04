"""How the kernel reports a failure.

A rejection means that the export is wrong: a declaration does not type
check, or a line does not follow the format. A decline means that the
export needs a rule that simplek does not implement yet. Any other error is
a bug in simplek itself, and must never pass for a verdict.

simplek declines in one case only: an export with a number too large for a
machine word. Lean reads every number as an unbounded `Nat`, and what a
huge number does depends on the field that holds it.
"""

comptime REJECTED = "rejected: "
comptime UNSUPPORTED = "unsupported: "


def rejection(message: String) -> Error:
    return Error(REJECTED + message)


def unsupported(what: String) -> Error:
    return Error(UNSUPPORTED + what)


def internal_error(what: String) -> Error:
    """A broken invariant: simplek has a bug."""
    return Error("internal error: " + what)


def is_rejection(message: String) -> Bool:
    return message.startswith(REJECTED)


def is_unsupported(message: String) -> Bool:
    return message.startswith(UNSUPPORTED)


def without_tag(message: String) -> String:
    if is_rejection(message):
        return String(message.removeprefix(REJECTED))
    return message
