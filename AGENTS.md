# simplek

simplek is an educational Lean 4 kernel written in Mojo, for programmers who
have never met a proof checker. The companion article is
`a-lean-kernel-for-the-working-programmer.html`.

## Goals

- **Complete.** Given unlimited time, simplek gives the same verdict as the
  official Lean v4.36.0 checker, `leanchecker --from-export FILE`, on every
  export. A missing rule must make simplek decline a declaration, never
  accept or reject it.
- **Simple.** Readability beats speed. Transcribe Lean's rules directly. Do
  not add caches, clever data structures or other optimisations.
- **Educational.** Each module reads as one chapter. Comment the rules, and
  say why each one exists. Think of a "Little Book": the explanation sits
  beside the code, and each idea builds on the ones before it. A change
  that cannot be explained in a short paragraph beside its code does not
  belong here.

## Layout and commands

- `kernel/` holds the kernel, one module per topic. `simplek.mojo` is the
  command-line entry point. `intro/simplek.mojo` is the article's teaching
  kernel and must keep printing `tests/intro.expected`.
- `scripts/build.sh` builds `build/simplek` with the Mojo version pinned in
  `pyproject.toml`.
- `scripts/fetch_tests.sh` downloads the arena tests into `tests/arena`. Do
  not commit them.
- `scripts/run_arena.py [PATTERN]` compares simplek's verdicts with
  `tests/expected.tsv`. A PR may not add a mismatch.
- Lean's sources are the reference: `src/kernel/`, `src/LeanExport/` and
  `src/Lean/Replay.lean` at tag `v4.36.0` of `leanprover/lean4`. Transcribe
  them; do not write a rule from memory.
- A feature that is not implemented yet raises an error whose message
  starts with `unsupported:`. simplek then declines the export.

## Every change goes through a PR

A ruleset on `main` ([`.github/rulesets/main.json`](.github/rulesets/main.json))
blocks direct pushes, force pushes and deletion for everyone. Every commit
reaches `main` as the squash merge of a PR whose required checks,
`pre-commit` and `PR title`, are green.

1. Branch from an up-to-date `main`. Never commit on `main`.
2. Write commit messages as Conventional Commits. The `commit-msg` hook
   checks them.
3. Open a PR whose title is a Conventional Commit header. Squash merging
   makes the title the commit message on `main`.
4. If the PR is behind `main`, merge `main` into it and wait for its checks.
5. Merge by squash once CI is green. Never merge red.

Format: `type(scope)!: summary`. Types: `feat`, `fix`, `perf`, `refactor`,
`docs`, `test`, `build`, `ci`, `chore`, `style`, `revert`. Write the summary
in the imperative mood, in lower case, with no full stop, in under 72
characters.

## Hooks

- Install the hooks once per clone: `pre-commit install -t pre-commit -t commit-msg`.
- Never bypass checks: no `--no-verify`, no `SKIP=`, no overridden
  `core.hooksPath`.
- Before pushing, run `pre-commit run --all-files`.
- Every check lives in `.pre-commit-config.yaml`. CI runs the same hooks.
