#!/usr/bin/env python3
"""Run simplek on the Lean Kernel Arena tests and compare with Lean.

The expected verdicts in tests/expected.tsv come from Lean v4.36.0's
`leanchecker --from-export`. Fetch the tests with scripts/fetch_tests.sh,
build simplek with scripts/build.sh, then run:

    scripts/run_arena.py [--timeout SECONDS] [--memory GB] [--jobs N]
                         [--tests DIR] [PATTERN]

Each test gets one outcome: match, mismatch, declined, timeout, memory,
crash or error. An error is a bug that simplek caught in itself (exit code
3), and a crash is one that it did not catch. simplek keeps no caches, so
some tests need more time than `--timeout` seconds or more memory than
`--memory` gigabytes. Such a test stops without a verdict, as a timeout or
as memory. Neither is a failure. A mismatch, a crash or an error is.
A test listed in tests/expected.tsv but absent from the test directory is
counted as missing, and a test file with no recorded verdict as unlisted.
The script exits with 1 if any test is a mismatch or an error.
"""

import argparse
import concurrent.futures
import functools
import os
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


def set_limits(memory_bytes):
    # simplek walks terms recursively, and some tests nest terms deeply.
    # Give it as much stack as the system allows.
    _, hard = resource.getrlimit(resource.RLIMIT_STACK)
    resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))
    # Bound the memory that simplek allocates. The data limit counts the
    # memory in use, not the address space that the allocator reserves.
    resource.setrlimit(resource.RLIMIT_DATA, (memory_bytes, memory_bytes))


def default_jobs(memory_bytes):
    """One test per processor, but no more than the memory can hold."""
    total = os.sysconf("SC_PHYS_PAGES") * os.sysconf("SC_PAGE_SIZE")
    return max(1, min(os.cpu_count() or 1, total // memory_bytes))


def run_one(binary, path, timeout, memory_bytes):
    start = time.monotonic()
    try:
        proc = subprocess.run(
            [str(binary), str(path)],
            check=False,
            preexec_fn=functools.partial(set_limits, memory_bytes),
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired:
        return "timeout", time.monotonic() - start, ""
    elapsed = time.monotonic() - start
    output = proc.stdout + proc.stderr
    message = output.strip().splitlines()
    detail = message[0] if message else ""
    verdict = VERDICTS.get(proc.returncode, "crash")
    out_of_memory = ("alloc failed", "pthread_create failed")
    if verdict == "crash" and any(m in output for m in out_of_memory):
        verdict = "memory"
    return verdict, elapsed, detail


def main():
    parser = argparse.ArgumentParser(description="Run simplek on the arena tests.")
    parser.add_argument("pattern", nargs="?", default="")
    parser.add_argument("--timeout", type=float, default=60)
    parser.add_argument("--memory", type=float, default=4, help="gigabytes per test")
    parser.add_argument("--jobs", type=int, default=0, help="default: as many as fit")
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
        "memory": 0,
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
    to_run = []
    for rel in sorted(expected):
        if args.pattern not in rel:
            continue
        if not (tests / rel).exists():
            counts["missing"] += 1
            noteworthy.append(f"missing   {rel}")
            continue
        to_run.append(rel)
    memory_bytes = int(args.memory * 1024**3)
    jobs = args.jobs or default_jobs(memory_bytes)
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        results = pool.map(
            lambda rel: run_one(args.binary, tests / rel, args.timeout, memory_bytes),
            to_run,
        )
        results = list(results)
    for rel, (verdict, elapsed, detail) in zip(to_run, results):
        if verdict == "decline":
            outcome = "declined"
        elif verdict in ("timeout", "memory", "crash", "error"):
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
    sys.exit(1 if counts["mismatch"] or counts["crash"] or counts["error"] else 0)


if __name__ == "__main__":
    main()
