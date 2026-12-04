"""How the kernel reports a failure.

A rejection means that the export is wrong: a declaration does not type
check, or a line does not follow the format. A decline means that the
export needs a rule that simplek does not implement yet. Any other error is
a bug in simplek itself, and must never pass for a verdict.
"""

comptime REJECTED = "rejected: "
comptime UNSUPPORTED = "unsupported: "


def rejection(message: String) -> Error:
    return Error(REJECTED + message)


def is_rejection(message: String) -> Bool:
    return message.startswith(REJECTED)


def is_unsupported(message: String) -> Bool:
    return message.startswith(UNSUPPORTED)


def without_tag(message: String) -> String:
    if is_rejection(message):
        return String(message.removeprefix(REJECTED))
    return message
