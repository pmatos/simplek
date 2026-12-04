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

A missing rule always declines. It never accepts or rejects. A mismatch or
an error fails the run. A timeout or running out of memory does not:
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
- [ ] **M4: complete.** No test is declined. Fix every remaining mismatch,
  and list the tests that time out.
- [ ] **M5: article.** Extend the HTML article to cover the complete kernel.
