"""Simplek checks a Lean export.

    mojo run -I . simplek.mojo FILE.ndjson

The exit code follows the Lean Kernel Arena:

    0  accept   every declaration checks
    1  reject   some declaration fails, or the export is malformed
    2  decline  the export needs a feature that simplek lacks
    3  error    simplek could not run, or hit a bug of its own
"""

from std.sys import argv, exit

from kernel.environment import Kernel
from kernel.errors import is_rejection, is_unsupported, without_tag
from kernel.export import read_export
from kernel.literals import nat_max_size
from kernel.replay import replay

comptime ACCEPT = 0
comptime REJECT = 1
comptime DECLINE = 2
comptime ERROR = 3


def main():
    var args = argv()
    if len(args) != 2:
        print("usage: simplek FILE.ndjson")
        exit(ERROR)
    var text: String
    try:
        text = open(String(args[1]), "r").read()
    except e:
        print("cannot read", args[1], ":", e)
        exit(ERROR)
    var k = Kernel()
    k.nat_max_size = nat_max_size()
    try:
        var export = read_export(k, text)
        replay(k, export^)
    except e:
        var msg = String(e)
        if is_unsupported(msg):
            print("simplek declines the export:", msg)
            exit(DECLINE)
        if is_rejection(msg):
            print("simplek rejects the export:", without_tag(msg))
            exit(REJECT)
        print("simplek failed with an internal error:", msg)
        exit(ERROR)
    print("simplek accepts the export")
    exit(ACCEPT)
