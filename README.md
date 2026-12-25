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

## Recursive definitions

The results in `LSL.Source.Unfold` use fresh finite copies of definition
groups. They do not add a source restriction. In particular, a group can
call itself or another member at its current type parameters. Ordinary
imports can still instantiate older groups independently.

[`tower lib frontier depth`](Formalization/Layers.lean) copies the library
`depth` times, then appends `frontier`. Each call in a copy goes to the
next copy. A same-group call becomes an ordinary reference forwarding the
group's parameters. Main is unchanged. With `frontier = []`, a call beyond
the last copy fails lookup if forced. An unused call does not block source
evaluation.

**Exact source observations.** For every admitted program,
[`finiteObservation`](Formalization/Finite.lean) proves

```lean
Evaluates lib main value ↔ ∃ depth, Evaluates (tower lib [] depth) main value
```

Any successful depth suffices. Appending definitions preserves the same
successful evaluation, including evaluations of captured closures and
delayed fields. Conversely, every finite recursive observation eventually
succeeds with *any* frontier. [`agreement`](Formalization/Layers.lean)
gives two-way agreement at the same evaluator fuel once depth reaches
[`budget fuel`](Formalization/Unfold.lean). This conservative bound reserves
work for both finding a closure and running its body. It is not an instruction
to materialize that many copies.

**Shared readback.** The Scott compiler visits even unused branches. A
missing reference can therefore block compilation after evaluation succeeds.
[Two theorems](Formalization/Finite.lean) give actual compilation, ordered
returns and readback of the encoded value for sufficiently large compiler fuel:

* `prefixCorrect`: once evaluation succeeds with an empty frontier, any
   acyclic frontier making that particular expansion pass checking works at
   the same depth. Evaluation with a supplied default alone is not this test.
* `recursiveCorrect`: if an acyclic frontier supplies all ranked exports of
   the original library (`Covers`), every sufficiently deep expansion works
   for each finite recursive observation. The original ranking is preserved.

**Why coverage is a hypothesis.** [`noUniversalFrontier`](Formalization/Frontier.lean)
proves a counterexample. With only a unit layout, let `loop : base = loop`
and evaluate `let unused : base = loop in Unit`. This returns `Unit` at fuel
two. No acyclic library can supply that base export under the same table:
interpret base as false, unit as true and arrows as implication. Every
acyclic export validates this interpretation. Thus requiring a closed typed
default for every export would exclude terminating programs.

This obstruction concerns the completion method. It does not show that
recursion itself needs restricting.

## Blocked target references

[Blocked.lean](Formalization/Blocked.lean) works directly on terms with
sharing paths. A free de Bruijn variable names a library port: at binder
depth `d`, index `d + key` requests `key`. The ordinary token machine
already distinguishes a free exit from a root answer. `Blocked.walk`
reports `need key saved spent` at that exit, retaining the state **before**
crossing the port. An exhausted step budget and a stuck machine are separate
outcomes.

`Blocked.link` substitutes open bodies, shifting their free indices past
local binders. `Blocked.drive` supplies one requested key at a time at all
its current occurrences, then resumes at the saved address. Inserted bodies
can request the same key again. A separate link budget bounds even a chain
of references that takes no ordinary token steps. This is a functional
model: it rebuilds the term on each link, not an in-place graph update.

* `resume` proves that the skipped steps reach exactly the saved state on
   every later extension. `driven` proves that a successful single query
   agrees with ordinary `run` on the resulting graph at the original fuel.
* `correct` and `Extension.preserves` prove that an existing `ReadsBack`
   derivation survives arbitrary further linking. A successful root query
   cannot have crossed a free port. `prefixRun` also preserves all shorter
   stack prefixes, so linking cannot change the minimal lambda count. This
   argument applies recursively to every child query.

`Blocked.link` retains supplied sharing paths. Its replay proof also works
for `Blocked.Plug`, which permits a different capture-avoiding replacement
at each free occurrence. The open compiler uses this more general result.

## Open compilation

[`OpenScott.compile`](Formalization/OpenScott.lean) compiles a definition
without following its calls. A port identifies an absolute group and member;
`key_injective` rules out collisions. A recursive call uses the current
group. A reference uses `resolveGroup`. The port index includes lexical
depth, including the field binders of a Scott handler. Out-of-scope local
variables and recursive calls outside a group fail compilation.

`definitions` compiles a group given its assigned position. `library`
assembles the resulting unshared fragments. `prepare` shares main and
records its next unused label. `drive` takes this graph, a token state,
the compiled library, and separate link and step budgets. When a key is
demanded, every current occurrence of that key gets a separately shared
copy. Calls inside the new copies remain open. Missing definitions fail
only on demand. The resulting graph and its counter can be reused for
the next query. This model still traverses the graph on each link.

[`Fresh.allocate`](Formalization/Fresh.lean) preserves the invariant that
each label belongs to at most one binder and no binder owns a label at or
above the counter. This counts binders, not occurrences: the two sides of
a fan must share a label. `expandErase` proves that ignoring fan paths
gives exactly ordinary capture-avoiding linking.

`OpenScott.query` proves `Distinct` and `Apart` on the resulting graph,
exact replay by the ordinary token machine at the original step budget,
and preservation of any prior readback. `driven` preserves the counter
invariant across queries. These guarantees do not require a typed frontier.

### Ordering open graphs

[`OpenOrder.lean`](Formalization/OpenOrder.lean) extends the projected-stack
interpretation to unresolved calls. At a free port the pointer machine
stops: it can neither return an answer nor conflict with a pending binder.
The interpretation records the lambdas preceding that stop, so shorter
queries remain covered. A port can be interpreted at each requested rank
without supplying a value. A separate scope condition proves that it really
is free, including beneath Scott field binders. The finite guard suffix
used in this proof is not allocated by the compiler.

For an admitted main, `OpenScott.preparedOrdered` gives `OrderedReturns`
on the prepared graph. `Stable` strengthens this to ordering after any
substitution that meets the ranked export interfaces. `Stable.expand`
preserves that property when a matching compiled member is expanded with
fresh fan labels. The proof interprets the member under the caller's
binders, using the same instance for recursive calls and the declared
instances for imports. Ordering depends only on erasure; fan separation
is proved independently.

`OpenScott.drivenOrdered` therefore gives ordering for the **whole final
graph** of any successful `drive` using the compiled source library,
not just the route taken by that query. It does not assert that a query
terminates or that one query reads an entire tree.

### Open beta-adequacy

[`OpenScott.prefixAdequate`](Formalization/OpenAdequacy.lean) starts with
an admitted program and a successful observation using an empty frontier
at depth `d`. At that **same depth** there is an open expansion with a
beta reduction to the encoded value. `Layers` starts with free ports and
adds independently compiled bodies by capture-avoiding placement. No
rank-compatible default is required. The reduction exists for every
labeling with the expansion's erasure.

The proof compares this expansion with an auxiliary closed compilation.
Only there, each unresolved port is replaced by the untyped term
`(λx. x x) (λx. x x)`. Its only beta step reproduces itself. The source
observation is unchanged by this completion (`completePrefix`), so the
existing closed evaluator simulation gives an erased reduction.
[`reflectValue`](Formalization/OpenBeta.lean) lifts that reduction back
to the open graph: marker steps can be skipped, substitution respects
free ports under binders, and a Scott constructor tree cannot contain
the marker. Neither the marker nor the auxiliary library is part of the
open graph.

`OpenScott.adequate` uses `finiteObservation` to obtain such an expansion
for every successful evaluation of an admitted recursive program.
`OpenScott.correct` combines this with projected-stack ordering to give
full tree readback after sharing the expansion, preserved by every
subsequent `Blocked.Extension`. This includes the obstruction illustrated
by [`readbackWithoutFrontier`](Formalization/Frontier.lean).

## Demand-driven completeness

For the syntax and admission rules, see the [source language](source.md).
For every admitted program with a finite source observation,
[`OpenScott.complete`](Formalization/Completeness.lean) gives a prepared main,
a finite library containing exactly the successfully compilable entries,
and a finite `Session` of actual `drive` calls. Each call starts at the root
of the preceding call's returned graph. The final graph is `Fresh.Safe` and
reads back the Scott encoding of the observation. `completeLibrary` works
with **any successful output** of `OpenScott.library`. The distinction matters:
admission does not require unused groups to compile.

* [Demand](Formalization/Demand.lean) counts missing insertions relative to a
   finite guide. A pointer step either agrees or demands a key that strictly
   decreases this count, even for aliases that spend no token steps. Histories
   identify binders, so fan labels need not coincide between the two graphs.
* [DemandTree](Formalization/DemandTree.lean) proves minimality of the lambda
   probes and processes children in order. Later links preserve earlier answers
   and inherited stacks. Only `drive` inserts code; the guide is proof evidence.

The session and its budgets are existential. This is not an executable strategy
for choosing probes or fuel, nor a proof that one cyclic graph may be shared
across recursive activations.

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
open LSL.Source.Unfold
#print axioms finiteObservation
#print axioms prefixCorrect
#print axioms recursiveCorrect
#print axioms noUniversalFrontier
#print axioms LSL.Blocked.correct
#print axioms LSL.Blocked.driven
#print axioms LSL.Blocked.Extension.preserves
#print axioms LSL.Fresh.expandErase
#print axioms LSL.Source.OpenScott.query
#print axioms LSL.Source.OpenScott.preparedOrdered
#print axioms LSL.Source.OpenScott.Stable.expand
#print axioms LSL.Source.OpenScott.drivenOrdered
#print axioms LSL.Source.OpenScott.reflectValue
#print axioms LSL.Source.OpenScott.prefixAdequate
#print axioms LSL.Source.OpenScott.adequate
#print axioms LSL.Source.OpenScott.correct
#print axioms LSL.Source.OpenScott.complete
#print axioms LSL.Source.OpenScott.completeLibrary
#print axioms readbackWithoutFrontier
LEAN
```