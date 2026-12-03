# A Lean Kernel for the Working Programmer

Suppose someone gives you a proof of `P`. Can you give them a proof of `P` back? Return the argument they gave you. The identity function is already a proof of “if P, then P.”

```lean
theorem keep : (P : Prop) → P → P :=
  fun (P : Prop) (h : P) => h
```

Read `P : Prop` as “`P` is a proposition” and `h : P` as “`h` is a proof of `P`.” The theorem asks for a function that takes any proposition `P`, then a proof of `P`, and returns a proof of `P`. The two arrows are ordinary function arrows. The first gives the argument a name because the rest of the type uses it. [Propositions and Proofs](https://lean-lang.org/theorem_proving_in_lean4/Propositions-and-Proofs/)

The **kernel** is the part of Lean that checks whether the proof term has the stated type. Lean's front end, called the *elaborator*, turns source code into explicit terms. It fills in omitted arguments and can run tactics to construct a proof. The kernel checks the resulting statement and proof using a small set of rules. If the front end supplies an ill-typed proof, the checker rejects it. [The Lean Language Reference](https://lean-lang.org/doc/reference/latest/The-Type-System/)

We'll build a small version of that checker in [one Mojo file](simplek.mojo). Its input is a pair of expressions we construct by hand. You can run the examples now with `mojo run simplek.mojo` or use the pinned toolchain command at the end.

## What goes into the checker

A compiler usually has a syntax tree with nodes for calls, variable references, and function bodies. Our checker has those too. Types use the same tree. A function call can compute a proposition, and we can use that proposition as a parameter type. We'll do that with `keep` in a moment.

| Expression | Example | What it represents |
| --- | --- | --- |
| Sort | `Prop` | A universe that classifies types |
| Bound variable | `P`, `h` | A reference to a parameter in scope |
| Constant | `AsProp` | A reference to an earlier definition |
| Application | `AsProp P` | A call with one argument |
| Lambda | `fun (h : P) => h` | A function with an explicit parameter type |
| Pi | `(P : Prop) → P → P` | A function type whose result can use its parameter |

We store expressions in a list and refer to them by their slots. For local variables we use another number, a *de Bruijn index*. This one counts how many binders to step outward from the reference. `#0` means the nearest binder, `#1` means the next one, and so on. If you've used stack slots to name locals, the idea is similar.

```text
fun (P : Prop) => fun (h : P) => h
fun (    Prop) => fun (    #0) => #0
                           P       h
```

The two occurrences of `#0` refer to different binders. While reading the type of `h`, only `P` is in scope. Inside the body, both parameters are in scope and `h` is nearer. That is why the Mojo code can use the same expression ID for both occurrences.

```mojo
var prop = kernel.sort(0)
var nearest = kernel.bound(0)
var next_outer = kernel.bound(1)

# fun (P : Prop) (h : P) => h
var inner_proof = kernel.lam(nearest, nearest)
var proof = kernel.lam(prop, inner_proof)

# (P : Prop) → P → P
var inner_type = kernel.pi(nearest, next_outer)
var statement = kernel.pi(prop, inner_type)
```

In the statement's inner arrow `P → P`, the result `P` sits under the arrow's own binder, even though the source gives that binder no name. So the argument type is `#0` and the result type is `#1`.

## Work out what the proof returns

To infer a lambda's type, check its parameter annotation, add it to the local context, and infer the body. Put the parameter and the inferred result together into a function type.

For `keep`, the checker first records `P : Prop` and then `h : P`. The body is a reference to `h`. Its type is the annotation we recorded for `h`, adjusted to the current scope. At the point we wrote that annotation, `P` was `#0`. At the point we use `h`, there is one more binder in scope, so `P` is `#1`.

```mojo
case == _bound:
    var index = node.first
    if index >= len(context):
        raise Error("local variable is out of scope")
    var annotation = context[len(context) - 1 - index]
    # Cross the referenced binder itself and the index newer ones.
    return self._shift(annotation, index + 1)
```

The inner lambda has type `P → P`. The outer lambda adds the parameter `P : Prop`, so the inferred type is `(P : Prop) → P → P`, exactly what we claimed.

The checker also verifies the claim itself. A theorem statement must have type `Prop`. In Lean, `Prop` is `Sort 0`, and each `Sort n` has type `Sort (n + 1)`. The distinction between `P` and `Prop` matters here. `P` is the type of proofs of a particular proposition. `Prop` is the type of propositions themselves. A function type is a proposition when its result type has type `Prop`. The inner arrow `P → P` is therefore a proposition, and so is `(P : Prop) → P → P`. For other function types the checker takes the maximum of the parameter and result universe levels. [Functions](https://lean-lang.org/doc/reference/latest/The-Type-System/Functions/) · [Universes](https://lean-lang.org/doc/reference/latest/The-Type-System/Universes/)

## When the type is a function call

Give the same proof a slightly different statement.

```lean
def AsProp : Prop → Prop := fun (Q : Prop) => Q

theorem keepComputed : (P : Prop) → AsProp P → P :=
  fun (P : Prop) (h : P) => h
```

`AsProp P` is a call to a function that returns its argument. As the checker descends into the two function types, it reaches the parameter `h`. The statement gives that parameter type `AsProp P`. The proof gives it type `P`. To compare them, the checker reduces the call.

```text
AsProp P                  unfold the global definition
(fun (Q : Prop) => Q) P    substitute P for Q
P                         same local variable on both sides
```

Unfolding the definition is *delta reduction*. Applying the lambda is *beta reduction*. Terms that agree by the checker's computation rules are *definitionally equal*. Here `_whnf` reduces far enough to reveal the outer form of each expression. It leaves the inside of a function type alone. Then `_def_eq` compares the parts of matching forms recursively, using `_whnf` again when it reaches each part. That is how it reaches the call to `AsProp` tucked inside the statement. [Definitional equality in the Lean Language Reference](https://lean-lang.org/doc/reference/latest/The-Type-System/)

## Substitution has to preserve scope

Beta reduction sounds like replacing a variable with an argument. Try it on `(fun x => fun y => x) z`, with `z` already in scope. The result should be `fun y => z`. In the call, the argument `z` is `#0`. If we insert that `#0` directly into the result's body, it refers to `y`. We have to shift it to `#1` on the way in.

There are three cases when substituting under `depth` binders. A lower index refers to one of the binders we just passed and stays put. An equal index refers to the parameter we're replacing and gets the shifted argument. A higher index refers to a binder farther out and drops by one because the application removes a binder.

```mojo
case == _bound:
    if node.first < depth:
        return body
    if node.first == depth:
        # Preserve the argument's references when inserting it
        # beneath the binders we crossed on the way here.
        return self._shift(argument, depth)
    # A reference beyond the removed binder is one step closer.
    return self.bound(node.first - 1)
```

Substitution also gives a call its **type**. Take the anonymous function from `keep` and apply it to a proposition `Q` already in scope. Its function type is `(P : Prop) → P → P`. Check that the argument `Q` has the required type `Prop`, then substitute `Q` for `P` in the rest of the function type. The result is `Q → Q`. Evaluation substitutes into the function body, and type inference substitutes into the result type.

## Accept the proof, then change it

Here is the declaration check. It starts with an empty local context so each statement and proof stands on its own.

```mojo
def _check(mut self, statement: Int, proof: Int, theorem: Bool) raises:
    var context = List[Int]()
    var level = self._sort_of(statement, context)
    if theorem and level != 0:
        raise Error("theorem statement must have type Prop")
    var inferred = self._infer(proof, context)
    if not self._def_eq(inferred, statement):
        raise Error("type mismatch")
```

The program uses this check before adding `AsProp` to its table of global definitions. The table contains only definitions that passed. A definition cannot see itself during checking, so a body that simply names itself cannot supply its own evidence.

With Mojo installed, run `mojo run simplek.mojo` from the directory containing the source. With `uv`, you can run it using the same Mojo nightly used for this post.

```sh
uv run --no-project --index https://whl.modular.com/nightly/simple/ \
  --with 'mojo==1.3.0.dev2026112105' mojo run simplek.mojo
```

```text
keep: accepted
keepComputed: accepted
badKeep: rejected (type mismatch)
```

`badKeep` uses the statement from `keepComputed` and returns `P` instead of `h`. The result it promises is a proof of `P`. What it supplies is `P` itself, whose type is `Prop`. In the source file, change the body argument of `wrong_inner` from `next_outer` to `nearest` and run it again. The last verdict will change to `accepted`.

The companion implements the rules used here. Lean also checks inductive definitions, handles universe parameters, and uses additional equality rules such as proof irrelevance. The full checker still starts from the same question we asked about the identity function. What type does this term have, and does it agree with the statement? [Lean's type system](https://lean-lang.org/doc/reference/latest/The-Type-System/)
