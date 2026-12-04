# simplek

simplek is a Lean 4 kernel written in Mojo for people who want to learn
what a proof checker does. It reads a Lean export and checks every
declaration in it. Its goal is to give the same verdict as Lean's own
kernel on every input, using code that is short and plain enough to read
from top to bottom.

Start with the article, `a-lean-kernel-for-the-working-programmer.html`. It
builds a tiny checker, `intro/simplek.mojo`, and follows one proof through
it. The kernel in `kernel/` grows from the same ideas. Its modules read as
chapters:

| Module                  | What it covers                                              |
| ----------------------- | ----------------------------------------------------------- |
| `kernel/name.mojo`      | Hierarchical names such as `Nat.succ`                       |
| `kernel/level.mojo`     | Universe levels, and how to compare them                    |
| `kernel/expr.mojo`      | Expressions, de Bruijn indices and substitution             |
| `kernel/environment.mojo` | Declarations, the environment and the local context       |
| `kernel/type_checker.mojo` | Type inference, reduction and definitional equality      |
| `kernel/add_decl.mojo`  | Checking a declaration before it joins the environment      |
| `kernel/inductive.mojo` | Inductive types, positivity, and generated recursors        |
| `kernel/nested.mojo`    | Nested inductive types, such as a tree of lists of trees    |
| `kernel/quot.mojo`      | The built-in quotient types                                 |
| `kernel/nat.mojo`       | Arithmetic on natural numbers of any size                   |
| `kernel/literals.mojo`  | `Nat` and `String` literals, and the built-in `Nat` operations |
| `kernel/json.mojo`, `kernel/export.mojo` | Reading Lean's NDJSON export format    |
| `kernel/replay.mojo`    | Checking an export in dependency order                      |
| `kernel/errors.mojo`    | How a failure becomes a rejection, a decline or a bug       |

[ROADMAP.md](ROADMAP.md) lists what is done and what is missing. When
simplek meets something that it does not handle, it declines the export
instead of guessing. One case is left: a number in the export too large
for a machine word.

## Running it

You need [uv](https://docs.astral.sh/uv/). It installs the pinned Mojo
toolchain.

```sh
scripts/build.sh                  # build/simplek
build/simplek FILE.ndjson         # 0 accept, 1 reject, 2 decline
scripts/fetch_tests.sh            # the Lean Kernel Arena tests
scripts/run_arena.py              # compare every verdict with Lean's
```

The expected verdicts in `tests/expected.tsv` come from Lean v4.36.0's
`leanchecker --from-export`.

simplek walks terms recursively, so a deeply nested term can overflow the
default stack. Run `ulimit -s unlimited` first if that happens. The arena
runner raises the limit itself.

simplek keeps none of Lean's caches, so it repeats work that Lean
remembers. It needs more time and memory than Lean, and some tests time
out. A timeout is not a failure; a wrong verdict is. The runner gives each
test at most 4 GB of memory (`--memory`) and runs as many tests at once as
the processors and memory allow (`--jobs`).

## License

MIT. See [LICENSE](LICENSE).
