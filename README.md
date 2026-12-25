# Correctness of shared readback

The compiler translates a ranked functional language to lambda terms, then
introduces sharing at repeated variable occurrences. The main result,
[`StackRoute.correct`](Formalization/StackOrder.lean), says that the token
machine on this **initial shared term** reads back the Scott encoding of every
finite value observed by the source evaluator.

Two questions drive the proof. Can sharing send the token back to the wrong
occurrence of a variable? And does the answer read from the shared term agree
with source evaluation? The first question already arises in the pure lambda
fragment. Data constructors give us a way to state the second precisely.

## The pure lambda fragment

Start with variables, abstraction, application and `let`. The source uses
de Bruijn indices. In named notation the compiler preserves the first three
forms and translates `let x = u in t` to `(λx. t) u`. Type annotations guide
source checking; the target machine does not consult source ranks.

### Ranks and visibility

[Source.lean](Formalization/Source.lean) separates the types written by the
programmer from their ranked instances. `Admits` asks for the existence of a
consistent ranking, not for a particular inference algorithm. A base type can
have any natural rank. For a function, the rule is

$$
r(A \to B) = \max(r(A)+1, r(B)) + e, \qquad e \ge 0.
$$

Thus a function is strictly above its parameter and at least as high as its
result. The extra rank can be chosen independently at each arrow.

`Checks` starts in outer mode. A lambda or `let` introduced there binds a
**global** variable. Entering an argument or the value of a `let` switches to
**local** mode. When checking an argument of rank $k$, `restrict` hides all
local variables of rank less than $k$. Globals stay visible. A variable hidden
at an outer boundary does not become visible again inside a smaller argument.

For example, consider `f (λy. x)` with `x : A` and `y : B`. If `x` is local,
the argument can capture it only when $r(A) \ge r(B \to A)$. Since the reverse
inequality always holds, equality is required. This is possible when
$r(B) < r(A)$ and the arrow has no extra rank. A global `x` is exempt from
this visibility test.

### Why returns must be ordered

[Sharing.lean](Formalization/Sharing.lean) gives each repeated occurrence a
path through labelled fans. The [token machine](Formalization/Token.lean)
uses a stack per label to retrace these choices. The proof also uses a
[pointer machine](Formalization/Pointer.lean) that names occurrences directly.
When it leaves a variable, it records the occurrence. Returning through that
binder must request the newest outstanding occurrence **of that binder**.
Outstanding visits to other binders may interleave.

`OrderedReturns` excludes a failed history check on every readback query,
including probes with extra questions and queries that restart at the root
to inspect a child. It does not assume the program has evaluated to a value.

The proof tracks just one binder at a time:

1. A first conflict would identify two distinct occurrences of a binder
   inside an argument. [StackTree.lean](Formalization/StackTree.lean) shows
   that it suffices to give a query plan for each such binder.
2. [StackRoute.lean](Formalization/StackRoute.lean) projects history onto
   that binder's stack. A route strictly above its rank leaves the stack
   unchanged. At equal rank the route can run forward again on a new stack,
   but its reverse need not work on an arbitrary stack.
3. Looking up a parameter records a new occurrence, retraces the route to
   the function, then enters the supplied argument. The strict domain
   inequality makes that reversal safe. [StackEnv.lean](Formalization/StackEnv.lean)
   connects the permitted changes of history to `restrict`.
4. [StackSource.lean](Formalization/StackSource.lean) proves the lambda and
   application rules, including queries that enter a lambda without supplying
   an argument. [StackValue.lean](Formalization/StackValue.lean) turns the
   resulting semantic interpretation into query plans.

The consequence for a closed, admitted, successfully compiled expression is
`StackRoute.admittedOrdered`. This applies even to a function result. There
is no claim here that the source evaluator reifies arbitrary functions as
finite values.

## Adding algebraic data

A ranked data type refers to a slot in a finite table. Each slot records a
family, its type arguments, its rank and a row of field types per constructor.
Fields can refer back to the same slot or to other slots, so recursive and
mutually recursive layouts need no infinite type expansion.

Two additional bounds connect the data rules to the lambda argument:

* **Storage:** every field has rank at most that of the data. Each field
  expression is checked like an argument at its own rank.
* **Elimination:** a match result has rank at most that of its scrutinee.
  Each branch restricts its outer context at the result rank, then adds the
  pattern variables as locals.

[SourceScott.lean](Formalization/SourceScott.lean) compiles a constructor
with fields $x_1,\ldots,x_m$ and tag $i$ among $n$ alternatives to a function
that selects one handler:

$$
\lambda x_1\ldots x_m.\;\lambda h_1\ldots h_n.\;h_i\,x_1\ldots x_m.
$$

The compiler applies this function to the field expressions. A match applies
the compiled scrutinee to one handler per branch. Each handler abstracts over
the pattern variables in its row.

**Equal ranks matter here.** A recursive field may have exactly the rank of
its container. [StackMatch.lean](Formalization/StackMatch.lean) proves that
dispatch follows the scrutinee to its constructor and retraces that very run,
restoring the branch's starting stack. A later pattern lookup pushes its own
occurrence and replays the scrutinee **forward**. Lowering the route to the
field rank before replay gives precisely the history agreement needed by the
stored field. No strict decrease through recursive fields is necessary.

The relation [`StackRoute.Holds`](Formalization/StackValue.lean) interprets functions and
data together. It recurses on rank for function inputs and uses an inductive
layer for results and fields. This also handles function-valued fields.

## From evaluation to readback

[SourceEval.lean](Formalization/SourceEval.lean) defines an independent
call-by-name evaluator. `force` returns a closure or a constructor with delayed
fields. `observe` recursively forces a finite constructor tree. `Evaluates`
means that some evaluation fuel suffices; compiler fuel is independent.

Unfolding `Correct`, the theorem states that for every admitted program,
every observed `value` and every successful compilation to `term`,

```lean
∃ expected, encode decls value = some expected ∧ ReadsBack (share term) expected
```

The final proof in [StackOrder.lean](Formalization/StackOrder.lean) combines
three results:

1. `fundamental` interprets the checking derivation alongside compilation.
   `checked` extracts both closedness and ordered returns from that one proof.
2. [`Recursive.adequate`](Formalization/Recursive.lean) constructs a beta
   reduction of the shared term whose erasure is the encoded source value.
3. [`graph_value`](Formalization/ScottSound.lean) establishes readback for
   the encoded tree and transports it back along the reduction using
   [beta simulation](Formalization/BetaStep.lean) and
   [pointer soundness](Formalization/PointerSound.lean). Ordered returns
   justify the step from explicit occurrences to the token's fan stacks.

The reduction is evidence in the proof. The readback conclusion concerns
`share term` itself, not just its reduct.

Library references are checked against ranked instances and compiled by
following references to older groups. Recursive **data** is supported;
`compile` returns `none` on a recursive **definition** reference (`recur`).
The theorem assumes successful compilation and finite observation. It does
not prove termination, opaque linking or correctness of a graph rewrite
strategy.

## Build and inspect

Run `lake build` from this directory with the toolchain pinned in
[lean-toolchain](lean-toolchain). The library has one entry point,
[Formalization.lean](Formalization.lean). To inspect the theorem and its
assumptions:

```sh
lake env lean --stdin <<'LEAN'
import Formalization
open LSL.Source.Scott.StackRoute
#check admittedOrdered
#check correct
#print axioms correct
LEAN
```