# Roadmap

simplek grows from the teaching fragment in `intro/simplek.mojo` into a
complete Lean 4 kernel. The kernel must give the same verdict as Lean
v4.36.0's `leanchecker --from-export` on every export. Each milestone is one
PR. A PR may not add a mismatch against the recorded verdicts in
`tests/expected.tsv`.

The runner, `scripts/run_arena.py`, reports one of seven outcomes for each
test:

| Outcome  | Meaning                                                          |
| -------- | ---------------------------------------------------------------- |
| match    | simplek's verdict equals Lean's                                  |
| mismatch | simplek accepted what Lean rejects, or the other way round       |
| declined | the export uses a feature that simplek does not implement yet    |
| timeout  | simplek did not finish in the time limit                         |
| memory   | simplek ran out of the memory that the runner allows             |
| crash    | simplek stopped without a verdict for another reason             |
| error    | simplek found a bug in itself                                    |

A missing rule always declines. It never accepts or rejects. A mismatch, a
crash or an error fails the run. A timeout or running out of memory does not:
simplek keeps no caches, so it may need more time or memory than the runner
allows.

## Sources

The rules are transcribed from Lean v4.36.0:

- `src/kernel/` holds the C++ kernel: levels, expressions, the type
  checker, inductive types and quotients.
- `src/LeanExport/Parse.lean` reads the export format.
- `src/Lean/Replay.lean` decides the order in which declarations are checked,
  skips unsafe and partial ones, and compares the exported constructors and
  recursors with the generated ones.
- `src/LeanChecker.lean` adds the final check of the quotient constants.

## Milestones

- [x] **M1: core.** Names, universe levels, expressions in locally nameless
  form, the export reader, replay, and axioms, definitions, theorems and
  opaque constants. The type checker covers beta, delta, zeta, lazy delta
  reduction, function eta and proof irrelevance. Also included are the arena
  runner, the recorded verdicts and a term printer.
- [x] **M2: inductive types.** Mutual inductive types, generated constructors
  and recursors, iota reduction, K-like reduction, projections, structure
  eta, eta for unit-like types and quotients.
- [x] **M3: nested inductive types and literals.** Nested inductive types,
  Nat and String literals, and the kernel's built-in Nat operations on big
  numbers.
- [x] **M4: complete.** No test is declined. Fix every remaining mismatch,
  and list the tests that time out.
- [ ] **M5: article.** Extend the HTML article to cover the complete kernel.

## Tests that do not finish

These arena tests need more than 60 seconds or more than 4 GB, so they end
without a verdict. All of them are in `perf/`, and they exist to test how
fast a kernel is. Lean remembers what it has already computed: it caches
the results of `whnf`, of type inference and of failed equality checks.
simplek has no caches, so it may repeat that work many times. Every repeat
builds new terms, and simplek never frees a term, so memory grows with the
work done.

One test was traced by hand. `discarded-argument` compares
`dropArg (count 200)` with `dropArg (count 201)`. Both kernels first try
the arguments, and `count 200 = count 201` fails only after a long search.
That search tries the arguments again at every step. Lean records each
failure and never retries it. simplek retries it every time. The other tests
are expected to fail for similar reasons, but they have not been traced.

| Test | Lean | Verdict seen without limits |
| ---- | ---- | --------------------------- |
| `bad/perf/ite-taken-branch-bad` | reject | |
| `bad/perf/loop-unfolded-once-bad` | reject | |
| `bad/perf/proj-applied-struct-arg-bad` | reject | |
| `bad/perf/proj-applied-struct-bad` | reject | |
| `bad/perf/refute-cheap-last` | reject | reject, 26 s, 14 GB |
| `bad/perf/short-circuit-and-bad` | reject | |
| `bad/perf/unfold-before-literal-bad` | reject | |
| `good/perf/app-lam` | accept | |
| `good/perf/discarded-argument` | accept | accept, 9 s, 4 GB |
| `good/perf/discarded-argument-match` | accept | |
| `good/perf/fueled-chain` | accept | accept, 84 s |
| `good/perf/gf3-matrix-product` | accept | |
| `good/perf/grind-field-kernel-cancel` | accept | |
| `good/perf/grind-ring-5` | accept | |
| `good/perf/ite-taken-branch` | accept | |
| `good/perf/magma-list-deep-n21` | accept | |
| `good/perf/magma-list-deep-n36` | accept | |
| `good/perf/magma-list-pair-n21` | accept | |
| `good/perf/proj-app-lazy-delta` | accept | |
| `good/perf/proj-applied-struct` | accept | accept, 98 s |
| `good/perf/short-circuit-and` | accept | |
| `good/perf/unfold-before-literal` | accept | accept, 47 s |
| `good/perf/unfold-before-literal-fallback` | accept | |

Two ways to save memory were measured and rejected. Sharing identical terms
would save little: at least 78% of the terms that these tests build are
distinct. Discarding the terms that an equality check builds once it has
its answer gave verdicts for only two more tests.
