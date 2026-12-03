#!/usr/bin/env python3
"""Run simplek on the Lean Kernel Arena tests and compare with Lean.

The expected verdicts in tests/expected.tsv come from Lean v4.36.0's
`leanchecker --from-export`. Fetch the tests with scripts/fetch_tests.sh,
build simplek with scripts/build.sh, then run:

    scripts/run_arena.py [--timeout SECONDS] [--tests DIR] [PATTERN]

Each test gets one outcome: match, mismatch, declined, timeout, crash or
error. An error is a bug that simplek caught in itself (exit code 3).
A test listed in tests/expected.tsv but absent from the test directory is
counted as missing, and a test file with no recorded verdict as unlisted.
The script exits with 1 if any test is a mismatch or an error.
"""

import argparse
import pathlib
import resource
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
VERDICTS = {0: "accept", 1: "reject", 2: "decline", 3: "error"}


def load_expected():
    expected = {}
    for line in (ROOT / "tests" / "expected.tsv").read_text().splitlines():
        if line and not line.startswith("#"):
            path, verdict = line.split("\t")[:2]
            expected[path] = verdict
    return expected


def raise_stack_limit():
    # simplek walks terms recursively, and some tests nest terms deeply.
    # Give it as much stack as the system allows.
    _, hard = resource.getrlimit(resource.RLIMIT_STACK)
    resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))


def run_one(binary, path, timeout):
    start = time.monotonic()
    try:
        proc = subprocess.run(
            [str(binary), str(path)],
            check=False,
            preexec_fn=raise_stack_limit,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired:
        return "timeout", time.monotonic() - start, ""
    elapsed = time.monotonic() - start
    message = (proc.stdout + proc.stderr).strip().splitlines()
    detail = message[0] if message else ""
    return VERDICTS.get(proc.returncode, "crash"), elapsed, detail


def main():
    parser = argparse.ArgumentParser(description="Run simplek on the arena tests.")
    parser.add_argument("pattern", nargs="?", default="")
    parser.add_argument("--timeout", type=float, default=60)
    parser.add_argument("--tests", default=str(ROOT / "tests" / "arena"))
    parser.add_argument("--binary", default=str(ROOT / "build" / "simplek"))
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()

    tests = pathlib.Path(args.tests)
    expected = load_expected()
    counts = {
        "match": 0,
        "mismatch": 0,
        "declined": 0,
        "timeout": 0,
        "crash": 0,
        "error": 0,
        "missing": 0,
        "unlisted": 0,
    }
    noteworthy = []
    present = {str(p.relative_to(tests)) for p in tests.rglob("*.ndjson")}
    for rel in sorted(present - set(expected)):
        if args.pattern in rel:
            counts["unlisted"] += 1
            noteworthy.append(f"unlisted  {rel}")
    for rel in sorted(expected):
        if args.pattern not in rel:
            continue
        path = tests / rel
        if not path.exists():
            counts["missing"] += 1
            noteworthy.append(f"missing   {rel}")
            continue
        verdict, elapsed, detail = run_one(args.binary, path, args.timeout)
        if verdict == "decline":
            outcome = "declined"
        elif verdict in ("timeout", "crash", "error"):
            outcome = verdict
        elif verdict == expected[rel]:
            outcome = "match"
        else:
            outcome = "mismatch"
        counts[outcome] += 1
        line = f"{outcome:9} {elapsed:6.1f}s  {rel}  (Lean: {expected[rel]}, simplek: {verdict})"
        if outcome != "match" or args.verbose:
            noteworthy.append(line + (f"\n          {detail}" if detail else ""))

    for line in noteworthy:
        print(line)
    print()
    print("  ".join(f"{name}: {count}" for name, count in counts.items()))
    sys.exit(1 if counts["mismatch"] or counts["error"] else 0)


if __name__ == "__main__":
    main()
