# Rank safety and Scott-encoded data

Part 1 explains the [Lean proof](README.md) for rank-safe simply typed terms. Part 2 proposes an extension to primitive algebraic data, comparing it with [Optimal/README.md](../Optimal/README.md). That extension is not proved.

## 1. From local safety to rank safety

### What the proof actually needs

There are two places where local safety does substantial work.

**A. Ensuring last-in-first-out returns.**

In [FirstRun.lean](Formalization/FirstRun.lean#L294), `below_tree` establishes that every variable exit saved underneath a local variable's exit is of at most the same rank.

Together with `Fits.rank`, this gives:

- Variable exits directly on the tape have **strictly lower** rank than the current type.
- Variable exits saved underneath a local exit have **weakly lower** rank than that exit.

Consequently, an exit belonging to the current binder cannot be hidden underneath the tape.

This is what makes the LIFO argument work.

**B. Preventing incorrect variable resolution.**

In [QNormal.lean](Formalization/QNormal.lean#L375), local safety rules out a collision between the address of an enclosing binder and the address of an argument containing a reference to that binder.

If the addresses coincide, typing gives

$$
r(x)<r(A)
$$

whereas rank safety gives

$$
r(x)\geq r(A).
$$

Again, it is the combination of a strict and a non-strict inequality that matters.

Neither argument fundamentally depends on the numerical definition of type order.

### Ranking constraints

Instead of computing the order of a type by

$$
\operatorname{ord}(A\to B)
=\max(\operatorname{ord}(A)+1,\operatorname{ord}(B)),
$$

assign ranks subject to the following constraints:

$$
\begin{aligned}
r(A\to B)&>r(A),\\
r(A\to B)&\geq r(B).
\end{aligned}
$$

And for each argument $u:A$, and each local variable $x:B$ free in $u$, require

$$
r(B)\geq r(A).
$$

Call a term **rank-safe** if such a ranking exists.

Importantly, ranks should be assigned to *type occurrences*, with the necessary identifications imposed by typing, rather than globally to syntactically identical types.

Ordinary local safety is then a particular solution to this constraint system, but not necessarily the only one.

For example, consider the normal form

$$
\lambda h.\;h\,(\lambda x^o.\lambda k.\;k\,(\lambda y^o.x)).
$$

The occurrence of $x$ violates ordinary local safety because

$$
0=\operatorname{ord}(x)<\operatorname{ord}(o\to o)=1.
$$

But we can give the type occurrence of $x$ rank 1 and that of $y$ rank 0. The function $\lambda y.x$ can then have rank 1, and the constraint is satisfied.

There is no circular dependency here.

By contrast, consider the machine-checked counterexample

$$
\lambda f.\;f\,(\lambda x.\;f\,(\lambda y.x)).
$$

Both arguments to $f$ must have the same type $A$. Since $x$ is bound by one of them, we obtain

$$
r(A)>r(x).
$$

Because $x$ occurs free in the other, we obtain

$$
r(x)\geq r(A).
$$

This strict cycle rules out every ranking, not just the canonical one.

### A graph-theoretic formulation

The rank constraints have a particularly simple decision procedure.

Construct a directed graph with two kinds of edges:

| Source | Target | Constraint |
|---|---|---|
| Function type | Domain | Strict |
| Function type | Codomain | Weak |
| Captured local variable | Enclosing argument | Weak |

Identify type occurrences as required by the typing derivation, including corresponding components of equal function types.

Then:

> A valid ranking exists if and only if no strongly connected component contains a strict edge.

This is decidable in linear time in the size of the resulting constraint graph.

Lean's [inferRanks](Formalization/RankInference.lean) solves these constraints by [bounded relaxation](Formalization/RankSolver.lean), not the linear-time component algorithm. `inferRanks_iff` proves that it succeeds exactly when `AdmitsRanking` holds. The separate `infer` checks a supplied decoration. `Steps.safe` preserves it, and `soundness` proves readback for that decoration. Finally, [soundness_of_ranking](Formalization/Ranking.lean) transfers the result to the original term: only the existence of the decoration matters. Necessity for correct readback is not proved.

## 2. Rank safety with Scott-encoded data types

We adopt the criterion of part 1: **a program is rank-safe if its typing derivation admits a consistent ranking**. A data declaration imposes constraints on each use of the type; it does not assign the type a fixed rank.

For example, replace the base type of $x$ and $y$ in the first example of part 1 by `Nat`:

$$
\lambda h.\;h\,(\lambda x^{\mathsf{Nat}}.\lambda k.\;k\,(\lambda y^{\mathsf{Nat}}.x)).
$$

The same solution works: $r(y)=0$ and $r(x)=r(\lambda y.x)=1$. Nothing in the typing derivation identifies the two occurrences of `Nat`. Conversely, when typing does identify two occurrences, their ranks and the ranks of their corresponding components must agree.

There are two places to apply this criterion: to the source program with primitive data, or to its Scott translation. They impose different constraints on the same branch.

### Ranking the source program

For a data type $D$ with constructors $C_i$ taking fields $A_{i1},\ldots,A_{in_i}$, we propose the following extension of part 1.

**Storage.** For every runtime field require $r(D)\geq r(A_{ij})$. This is a lower bound. For example, a `List A` may have a higher rank than its elements. A recursive tail of the same ranked list type contributes only $r(D)\geq r(D)$.

**Construction.** In $C_i(u_1,\ldots,u_{n_i}):D$, each $u_j$ has the ranked type of its field. Apply the argument rule of part 1: every local variable $z$ free in $u_j$ must satisfy $r(z)\geq r(A_{ij})$. Any ordinary function arrows of a partially applied constructor still obey the arrow rules.

**Case analysis.** In a match on $d:D$ returning $R$, require $r(R)\leq r(D)$.
Check the scrutinee without an additional capture constraint. Each branch must return the same ranked type $R$. For every local variable $z$ captured from outside a branch, require

$$
r(z)\geq r(R).
$$

The pattern variables are newly bound, not captures. They inherit the ranked field types of $d$ and are local for subsequent capture checks. In particular, matching cannot assign a field a fresh, lower rank than it had when stored.

This retains the distinction between fields and captures in [Optimal/README.md](../Optimal/README.md#L344), but asks whether all the constraints can be solved together.

### Ranking the Scott translation

Alternatively, translate first and apply part 1 unchanged. At a fixed result type $R$, write $K_i=A_{i1}\to\cdots\to A_{in_i}\to R$ for the type of branch $i$. The Scott type and the translation of a match are

$$
D_R=K_1\to\cdots\to K_n\to R,
\qquad
d\,(\lambda\vec x_1.t_1)\cdots(\lambda\vec x_n.t_n).
$$

Each branch is now an ordinary argument. A captured local $z$ must satisfy $r(z)\geq r(K_i)$, not just $r(z)\geq r(R)$. The arrow constraints of part 1 give

$$
r(D_R)>r(K_i)>r(A_{ij}),\qquad r(K_i)\geq r(R).
$$

For `Box A`, this requires two strict descents from the box to its field, where the source rule requires one weak descent. Whenever the translation admits a rank-safe simple typing, the theorem of part 1 applies directly to the translated lambda term.

For Scott natural numbers, identifying the predecessor with the same ranked type as the result gives

$$
N_R=R\to(N_R\to R)\to R,
\qquad r(N_R)>r(N_R\to R)>r(N_R).
$$

This is precisely the strict cycle excluded in part 1. Inferring larger ranks cannot remove it. A bounded unfolding with distinct types $N_{i+1}=R\to(N_i\to R)\to R$ avoids the cycle, but requires $r(N_{i+1})\geq r(N_i)+2$. Handling arbitrary depths this way would require a separate account of sizes and polymorphism.

### Why the distinction matters for readback

Consider a single-field box:

```text
data Box = Box O

λd : Box.
    match d with
    | Box x ->
        match d with
        | Box y -> x
```

The source constraints admit rank zero throughout. The Scott translation is the counterexample from part 1:

$$
\lambda d.\;d\,(\lambda x.\;d\,(\lambda y.x)).
$$

Both uses of $d$ require the same ranked continuation type $K$. The outer binder requires $r(K)>r(x)$, while the inner capture requires $r(x)\geq r(K)$. Direct Scott ranking therefore rejects the term. Indeed, the [machine-checked example](Formalization/ReadbackExamples.lean) shows that readback returns

$$
\lambda d.\;d\,(\lambda x.\;d\,(\lambda y.y))
$$

instead.

Thus the source rules cannot guarantee unrestricted normal-form readback. But when $d$ is an actual `Box` value, both matches extract the same field. This example does not refute correctness for closed programs returning first-order data.

### Direct Scott ranking: nested projections

Consider a sequence of matches on globally bound boxes, each with one Boolean field.
Return one of the bound fields unchanged. For example, `a b a` means

```text
λa b. a (λx. b (λy. a (λz. ...)))
```

**The selected match must be the last use of its box in the sequence.** Returning
`x` fails; returning `y` or `z` succeeds. Repetition before the selected match is
harmless. The proposed source rules admit all three projections with rank zero
for primitive boxes and Booleans.

Here is the argument for this family. Write $s$ for the selected box, $F_i$ for
the rank of box $i$'s field and $K_i$ for its continuation rank. The selected
field crosses precisely the later continuations. Thus

$$
F_i < K_i,\qquad K_i\ge F_s,\qquad K_j\le F_s\text{ for every later match }j.
$$

The middle inequality can be imposed throughout: each match returns the selected
field, possibly through further matches. A later use of $s$ gives $F_s<K_s\le F_s$.
Otherwise, starting with the canonical field rank $m$, take $F_s=m+1$, every other
$F_i=m$, and $K_i=F_i+1$. Give every branch the selected field's full result type
and each box rank $K_i+1$. For Scott Booleans $m=1$; raising the outer arrow
increment suffices. The boxes themselves are global, so there are no other local
captures. This argument is specific to projections, not arbitrary branch bodies.

[Scott.lean](Formalization/Scott.lean) proves `feasible_iff` for these reduced
inequalities over arbitrary lists. The connection to the term compiler is tested,
not proved in general: all 258 choices of a nonempty two-box sequence of length
at most five and a returned field agree with `inferRanks`.

**Sharing a function can have the same effect as sharing a box.** Compare these
closed programs, writing `box v = λk. k v`:

```text
(λa b. a (λx. b (λy. x))) (box true) (box false)
(λf. f true (λx. f false (λy. x))) (λv. box v)
```

The first admits a ranking. The second does not: both calls share the ranked
codomain of `f`, even though they deliver different fields. One outer beta step
duplicates the factory syntax and restores rankability. This illustrates why
preservation under reduction does not give preservation under expansion. Both
closed programs reduce and read back as `true`, as does matching `box true`
twice through one binder. These checks separate rejection from readback failure;
they do not establish the first-order conjecture.

**Bounded naturals.** Taking $N_0=R$ with $R$ the Scott Boolean type, `natTy_rank`
proves the canonical rank of $N_d$ is $1+2d$. At depth one, zero ignores the
successor branch. Each further layer passes its predecessor to that branch.
For numerals zero through seven, `inferRanks` returns exactly the corresponding
canonical types $N_1$ through $N_8$. These are distinct finite types, not one
recursive simple type.

### Rank polymorphism: a counterexample to sharing

Can we infer a constraint scheme for a closed definition, instantiate its ranks
independently at each occurrence, and still share **one** implementation? No,
even when the simple types are identical, the definition is a closed lambda in
normal form, and the program returns a Boolean.

Let $B=O\to O\to O$ be the Scott Boolean type. Consider the following term,
where `let` is ordinary lambda application and `a`, `b`, `z`, `w` have type $B$:

```text
let t = λf. λx. f (f x) in
    λa. λb. t (λz. λu. t (λw. λv. z v) b u) a
```

Apply the whole expression to `true` and `false`, in that order. Both uses of
`t` have the simple type $(B\to B)\to B\to B$. The inner step ignores `w`
and returns an eta expansion of `z`. Consequently the outer step acts as the
identity on Booleans and the result is `true`.

The two uses require different **ranks**, not different simple types. The inner
step captures local `z`, so its rank must be at most $r(z)$. With a single
ranked type for `t`, the two step domains coincide, forcing

$$
r(z)\ge r(\lambda w.\lambda v.z\,v)>r(w)=r(z).
$$

With independent instances, give the outer carrier rank two and the inner
carrier rank one. Only the outermost arrow increment of $B$ changes. The inner
step has rank two, so the capture is legal. The eta expansion is important:
`z v` uses the same component types, but `λv. z v` can have a lower outer rank
than `z`. The two copies of `t` are each rank-safe at their respective types.

[RankPoly.lean](Formalization/RankPoly.lean) proves `sharing_counterexample`:
one beta step gives the rankable expansion, the original shared term reduces to
a normal form erasing to `true`, and its initial context semantics **cannot**
read back that normal form. This is not a timeout. Reading `true` requires a
root run on `qq`. After 16 transitions the machine enters a segment that returns
every 28 transitions to the same position and multiplicative tape, regardless
of the sharing stacks. The proof excludes every possible successful run.

**Implementation consequence.** Reuse the constraint scheme, but give independent
instances separate syntax before `share`. Check the resulting whole term with
`inferRanks`; `soundness_of_ranking` then applies to that term. To retain one
shared definition, impose one ranked interface and check the actual shared
program. An implementation may try grouping compatible calls, but should recheck
the grouped term: equalities for free variables and the surrounding capture
constraints still matter. Merely checking each specialization in isolation is
not a proof about the original graph.

This refutes a polymorphic extension of the source rules that allows this shared
`let`. It does **not** refute the monomorphic first-order conjecture: the same
ordinary argument capture already fails in the source, without any Scott match.

### Which affine restriction?

**Checking just the exported parameters is insufficient.** Replace the shared
iterator in the preceding example by the closed normal form

$$
W = \lambda k.\; k\,(\lambda f.\lambda x.\;f\,(f\,x)).
$$

Bind `w` to $W$ and replace each occurrence of `t` by `w (λi. i)`. The sole
parameter `k` occurs exactly once. But the nested `f` still occurs twice.
[Wrapper.parameter_only_fails](Formalization/RankPoly.lean) proves the expanded
term admits a ranking and the shared term normalizes to `true` but cannot read
back that result. The failing root run has a 44-step prefix and an 84-step
repeating segment. Testing just the outer lambda spine misses the internal fan.

**Full affinity gives a positive local result.** Consider a closed definition
`d` in ordinary syntax (no pre-existing paths), with *every* binder in its
entire body used at most once. Calls may be arbitrarily numerous; this restriction
is on `d`, not on its clients. [Affine.lean](Formalization/Affine.lean) proves:

* `no_fans`: initial sharing leaves such a definition unchanged and consumes no
    fan labels. A binder used zero times also needs no fan.
* `uniform_run`: at any position and for any multiplicative tape and fuel, the
    outcome of a fan-free run is independent of the incoming sharing stacks. Every
    successful run returns those stacks unchanged.
* `call_eq_copy`: push a caller's occurrence path, run the definition, then
    select the returning occurrence. For any pairwise clashing paths, the result
    equals running a separate copy and returning directly to that caller, including
    the outgoing tape and stacks. The equality also covers absence of a root answer.

Here is the **composition argument** for `let t = d in body`. Closedness means
the only way out of `d` is through its root: no free-variable wire can go to the
surrounding graph. On entering at an occurrence of `t`, the token pushes that
occurrence's path. The routing theorem shows that on exit it pops exactly that
path and resumes at that occurrence. Thus one can replace each complete visit by
a visit to a private copy, or conversely. An unfinished visit cannot yield an
outside answer in either graph. The remaining fans agree up to renaming labels:
inlining removes the fans of `t`, and inserts neither new fans nor occurrences
of surrounding variables. Comparing finite successful runs in both directions
therefore preserves definedness, including the least successful query used by
readback. The specialized term still needs a consistent ranking as a whole.

This last passage from isolated calls to arbitrary enclosing terms is a paper
argument, **not yet a Lean theorem**. In particular `call_eq_copy` models the
boundary explicitly; it does not prove the decomposition of `run` on an embedded
subterm. It would be invalid to use the root-only argument for an open definition
that captures a shared helper. Both the Scott factory and the variant replacing
Church `2` by Church `1` satisfy full affinity and pass the closed readback checks.

### A unified formulation

Extend the constraint graph of part 1 with storage and branch captures. After identifying ranked types as required by typing, the complete source-level rules are:

| Source | Target | Constraint |
|---|---|---|
| Function type | Domain | Strict |
| Function type | Codomain | Weak |
| Data type | Stored field | Weak |
| Captured local variable | Ordinary argument | Weak |
| Captured local variable | Constructor field expression | Weak |
| Captured local variable | Case result | Weak |

The decision procedure is unchanged: **no strongly connected component may contain a strict edge**. A recursive field of `Tree A` gives a harmless weak cycle. By contrast, `data Bad = MkBad (Bad → Nat)` requires

$$
r(\mathsf{Bad})\geq r(\mathsf{Bad}\to\mathsf{Nat})>r(\mathsf{Bad}).
$$

The same test rejects both this declaration and the circular capture in part 1.

## 3. Separate compilation and research priorities

Compile a library definition once to a relocatable graph and an interface. A client
and the linker may inspect the interface and use sites, but never the graph to
decide how to instantiate it. They may copy the compiled graph, freshen fan labels
and relocate imports without recompiling the body.

| Interface component | Meaning |
|---|---|
| Type | Ordinary rank-1 polymorphism, restricted to top-level definitions |
| Rank scheme | Weighted inequalities between visible type occurrences, including component equalities and absolute lower bounds |
| Sharing certificate | When multiple instances may use one implementation |
| Imports | Required instances of dependencies, related to the definition's own interface |

A top-level name denotes an instantiable artifact; a lambda parameter or local
`let` denotes one monomorphic value, in both types and ranks. Initially exclude
polymorphic recursion. Start with fresh instances at each use. Merging compatible
instances is optional: require a common ranked interface, or a certificate that
justifies independent ranks. Full affinity is a candidate for the latter, subject
to the composition proof above. Sharing across different simple types requires
separate justification. Keep import variables visible to the linker if they
determine dependency instances, even when clients need only the public scheme.

### Exact rank projection

[RankProjection.lean](Formalization/RankProjection.lean) represents $u\ge v+k$
by a directed edge with a natural weight. Either endpoint may be the constant
zero, distinct from variable number zero. To eliminate $x$, combine each
$u\ge x+p$ with each $x\ge v+q$ to obtain $u\ge v+(p+q)$. Include $x\ge 0$
among the lower bounds. Replace $x\ge x+k$ by $0\ge 0+k$ so even a disconnected
contradiction survives. Keep only the strongest weight for each ordered pair.

For edges $E$, visible variables $V$ and **every** client assignment $r$,
`project_iff` proves

$$
r\models\operatorname{project}(V,E)
\iff \exists s.\;s\models E\;\land\;s|_V=r|_V.
$$

`project_public` proves no private variable occurs in the result. `project_edges_iff`
specializes the theorem to the existing rank compiler's strict and weak edges.
`reconstruct_spec` certifies a witness: restore variables in reverse order, taking
the maximum of their lower bounds. Reconstruction uses the original constraints;
it is not needed to check a client assignment against the exported summary.
The summary is exact, not necessarily irredundant. This is a constraint theorem,
not yet a separate-compilation theorem for terms or graphs.

## 4. Phase I: a declarative source calculus

[Source.lean](Formalization/Source.lean) defines a source language separate from
the lambda calculus of the readback proof. `Admits decls library main T` asks
whether a finite ranked data table and a ranked type matching `T` exist at which
the closed client checks. The source supplies simple annotations, not ranks.
This specifies acceptable instances, not an inference algorithm or a claim that
every instantiation is acceptable.

### Types and data

Types are a base, a type parameter, an arrow, or a named data family applied
to simple types. Only top-level groups quantify parameters. Within one instance
each parameter denotes one **entire ranked type**. Distinct parameters may get
different decorations of the same simple type. Requiring repeated occurrences
of one parameter to agree is a conservative choice. Ordinary arrow occurrences
retain independent increments as in part 1.

A data declaration lists its constructors and their field types. A ranked data
type is a slot in a finite table recording the family, ranked arguments, rank
and ranked fields for every constructor. `TableOK` checks arities, field types
and weak storage bounds. Construction and matching at the same slot use exactly
the same ranked fields. One family may have several slots. A recursive list
tail can point to its own slot without unfolding a recursive type. A stored
function with that slot as its domain is impossible (`no_negative_self`). This
is not a general positivity or termination check.

### Terms and groups

`Checks` uses the zones of part 1. `var` and `bind` are monomorphic; `bind_iff`
identifies local `let` with lambda application. Constructors are saturated.
`Fields` checks each field as an argument at its stored type. `Branches` checks
one body per constructor, in declaration order, at a common result type. It
filters the outer environment at the result rank **before** adding the pattern
variables as locals. The last field has index zero. The scrutinee gets no
additional filter. `Checks.cases` bounds the common result rank by the rank of
the scrutinee's actual data slot. Term, parameter, group and member indices are separate.

* `ref group member [types]` instantiates a top-level member at explicit simple
    type arguments. Each use can choose a fresh valid ranked instance.
* `recur member` supplies no type arguments. A group has one shared parameter
    vector and one ranked interface per member for the entire instance. All bodies
    check against that vector simultaneously. `recursive_unique` fixes a recursive
    reference's type even across different contexts.
* `exports` lists groups newest first. Each sees only older imports and its own
    recursive vector. `Instance` checks reusable bodies starting in argument mode,
    since clients may use them inside arguments. The closed main expression starts
    in global mode. A reusable function may therefore be more constrained than
    the same lambda at the root of a program.

`Imports` is an abstract relation on group, member, ranked arguments and result.
The reference interpretation `exports` uses bodies to define that relation;
it checks groups on demand, not unused declarations. Replacing it with opaque
schemes is a later obligation. Nothing here licenses graph sharing between
independently instantiated references.

### Checked examples

[SourceExamples.lean](Formalization/SourceExamples.lean) gives Lean derivations:

| Definitions | What was checked |
|---|---|
| `id`, `const`, `twice` | Arbitrary valid ranked parameters; a closed client uses `id` at two different simple types. |
| `compose` | `λf g x. f (g x)` checks when the rank of `x` is at least that of `g x`, since `x` is local in a reusable body. |
| `headOr`, `append`, `map`, `foldr` | Concrete instances over recursive list layouts, including mapping a base to a function type. |
| `reverse` | A recursive instance importing `append`, and a closed client applying it to `Nil`. |
| Alternating keep and skip | Two members of one mutually recursive group call each other at fixed interfaces. |

In `Cons (f x) (map f xs)`, the first field captures the pattern variable `x`.
In the isolated context of local `x : A` and `f : A → B`, `map_field_iff` proves
that checking this field is equivalent to $r(A)\ge r(B)$, regardless of the
increment on the function arrow. A rank-zero input base fails with a rank-one
function output. Raising the base to rank one works in the complete list
instance. The restriction is on ranked instances, not on mapping base types
to functions.

### Research sequence

### Phase II: first-order observations

[SourceEval.lean](Formalization/SourceEval.lean) gives call-by-name evaluation
independent of the target. A delayed expression remembers its lexical variables
and owning group. Only the selected branch runs; its last field is variable zero.
Observation demands a finite constructor tree, rejecting a function at any
observed position. Successful observations are unique across all fuel bounds,
including for recursive groups. This is not a termination theorem.

[SourceScott.lean](Formalization/SourceScott.lean) compiles constructors as
closed functions taking fields before continuations. A case carries its family
index (default zero), checked against the scrutinee layout, so branch arities
come from declarations. The reference translation expands each acyclic reference
independently; it rejects `recur`. This specifies the target term, not a linker
or a requirement to inspect imported bodies during rank analysis.

`Scott.Correct` asks that for an admitted program, every successful source
observation and compilation agree with `ReadsBack` of the **initial** shared
term. It does not assert existence of a compilation or observation. `certified`
uses uniqueness on both sides and soundness of executable readback to turn a
successful finite check into this relational statement. Failure of a bounded
check would not establish a counterexample.

* [SourceNat.lean](Formalization/SourceNat.lean): `Unary.nested_correct` covers
    every numeral under any number of `match Succ e with Zero => Zero | Succ x => x`
    wrappers. Separate theorems give admission at a single recursive rank-zero
    slot, evaluation and compilation. The proof follows the token through the
    unchanged constructor applications. Entry and return through a wrapper each
    take 24 transitions, preserving any caller tape and fan stacks. The numeral
    proof composes routes to fields and rules out shorter queries. These terms
    are affine; no recursive simple lambda type or fixed bound is used.
* [SourceScottExamples.lean](Formalization/SourceScottExamples.lean): all eight
    choices of two bits and a projection through one shared box factory satisfy
    `Correct`. The outer projection captures a field across another match at the
    same rank. The two-element reverse example tests recursive source evaluation
    and imported append only.

* [SourceSharing.lean](Formalization/SourceSharing.lean): `Unary.Shared.correct`
    proves readback for the grammar `e ::= Zero | Succ e | inspect e`, where
    `inspect e = let x = e in match x with Zero => x | Succ _ => x`. The source
    checker admits every such program, including `inspect` inside stored fields.
    Separate theorems establish evaluation and compilation. `labels` identifies
    the two fans inserted by `share` for each three-use binder. No beta step or
    simplification of the identity match is used.

The compositional step is `fork_pass`: the child must answer a constructor
query and its reverse for any tape suffix and incoming stacks. A successful
child query that restores its incoming stacks then passes through the shared
match unchanged. The test path is popped **before** the selected branch pushes
its own path. Returning through the branch pushes a fresh test path for the
reverse query. `fork_block` transports stuck queries, needed for minimality.
The proof also covers queries below arbitrarily many stored successors.

### General finite data theorem

[ScottSound.lean](Formalization/ScottSound.lean) no longer restricts the shape
of the program. `pointer_value` applies to **any** term reducing to a term whose
erasure is the successful encoding of a finite source value. Neither lambda
typing nor ordered returns are assumptions of this pointer theorem. Each node
selects one of its own leading lambdas; its fields start new frames, so there
is no need to resolve a captured variable across frames of the result. This
argument concerns the result only, not the intermediate functions or branches.

`QueryReads false` omits the annotated arity bound of `QReads`. Both use the
same beta simulation. `OutputPoint` follows the actual number of arguments on
the output tape and passes the full history to child queries. `graph_value`
transfers the result to the initial token graph given `OrderedReturns`: no
reachable query from such a point attempts an out-of-order return. This is a
sufficient condition. `failure_has_parted` gives a necessary witness for a
readback failure after reduction to the expected tree; a timeout is not such
a failure, and a `.parted` state alone does not prove wrong readback.

`correct_of_ordered` separates two general obligations:

1. `Adequate` (proved by `Recursive.adequate`): for admitted programs, source
    evaluation and successful compilation imply a beta reduction of the
    shared translation to the encoded result.
2. `OrderedReturns`: derive the exit-order condition from source admission
    for arbitrary branches and fields, or find a counterexample. The earlier
    shared inspection proof assumes restored stacks, whereas the general
    transfer theorem allows live exits between queries.

Recursive definitions additionally need a target semantics for recursive calls.

### Exit ordering on the plain translation

[ExitOrder.lean](Formalization/ExitOrder.lean) proves `ordered_share_iff`:
pointer exit order is identical before and after assigning fan paths. More
generally, the pointer step depends only on erasure. This does **not** say
that token readback ignores sharing paths.

Two invariants hold without typing or rank assumptions, including when a
query starts with exits carried over from a parent:

* The log length is the argument depth of the current position. Each saved
    log accounts for the depth difference between its occurrence and binder.
    In particular a completed root query leaves no entries in the running log.
* History is a permutation of the bound occurrences in the tape, running
    log and recursively saved logs, with multiplicities. A child adds only
    an unbound outside marker. A return can never fail for lack of a history
    entry (`parted_conflict`).

[ScottOrder.lean](Formalization/ScottOrder.lean) gives the exact remaining
test (`ordered_iff_no_site`). At a reachable return to a lambda, the exit
requested by the tape must not differ from the newest occurrence for that
lambda in history. Both addresses are live. Simultaneous liveness alone is
not a failure. In particular, repeated exits to the same syntactic occurrence
are indistinguishable to this check.

`failure_site` localizes a readback failure after reduction to the expected
tree to a binder with at least two syntactic uses, outside every valid Scott
constructor combinator. This excludes both its curried field parameters and
its continuations for arbitrary arities. It does not exclude the handlers
supplied by a match, or the expressions passed as fields. `ordered_affine`
also applies to untyped affine translations.

A sufficient invariant (`SeparatedQueries`) checks the tape below each
variable exit and each matching return. Any exit there for the same binder
must name the same occurrence. This weakens the earlier `Clear` condition,
which forbids even identical occurrences. `correct_of_separation` combines
this invariant on the plain translation with adequacy. Deriving separation
or the exact no-conflict condition from source ranking remains open. The
ordering obligation covers all output points, even for programs without a
finite first-order result, so a counterexample to it would not by itself
refute finite-data correctness.

### Dynamic rank bounds and their limit

[SpineOrder.lean](Formalization/SpineOrder.lean) eliminates **all global
binders**, even in untyped programs. `ReturnConflict.local_binder` proves
that a reachable conflict has positive argument depth. The proof maintains
history agreement separately for each global binder. It does not assume that
the local histories agree. A global exit on the spine is routed to its own
lambda, and the log invariant prevents a local saved exit from hiding a
global one. Both properties survive entry into a child query.

[SourceGuards.lean](Formalization/SourceGuards.lean) transports visibility
through successful compilation. The resulting `Decorated` proposition alone
forgets type structure: `decoration_insufficient` in
[SourceOrder.lean](Formalization/SourceOrder.lean) gives an all-zero marking
of the failing untyped self-application. This is not a source derivation.

`ordered_of_ranks` is a sufficient criterion on a fixed marking:

* `LogRanks`: at a local variable exit, the binder is marked local and each
    bound entry being saved has rank at most some crossed threshold. The
    lexical visibility proof bounds those thresholds by the variable rank.
    `nested_live` propagates the bound through arbitrarily nested saved logs.
* `TapeRanks`: at a use or matching return of a duplicated local binder,
    bound exits on the remaining tape have strictly smaller rank. Only the
    roots need comparing, not their saved logs.

The second condition is **too strong for a given source ranking**. Consider
`let f = fun d => match d with Box x => match d with Box y => x in f (Box true)`.
The box and Boolean field both have rank zero in `EqualRank.checked`. At a
use of `d`, an exit for `x` is on the tape. `EqualRank.strict_fails` rules
out the strict comparison for any marking assigning these binders equal
ranks. `EqualRank.correct` proves successful readback. The comparison rejects
distinct binders of equal rank, whereas an actual conflict requires distinct
occurrences of the **same** binder. This does not rule out other markings.
### Equal ranks: follow saved occurrences

For a boundary at occurrence `o` of binder `b`, the dangerous addresses are
the **other** occurrences of `b`. The field `x` in the example is not one of
them. But comparing only the addresses of tape roots would be unsound as a
proof step: `x` could have saved another exit, which in turn could hide a
rival use. In the 44-step trace `x` actually saves the constructor continuation.

`ordered_of_ties` keeps the lexical guards and `LogRanks` but replaces
`TapeRanks` with a `TiePolicy`. Strictly lower ranks still discharge the
whole saved subtree. On equality, the policy permits a set of occurrence
addresses for this particular `(b, o)`. It must include every tied tape root,
be closed under immediate equal-rank saves, and exclude every rival. The
empty policy recovers strict descent. `inherit_live` lifts the immediate
checks to arbitrary nesting and arbitrary output points. `separated_of_barriers`
gives a rank-free variant for duplicated binders isolated from other local saves.

There is no need to guess the sets. `tie_policy_iff` proves that a policy
exists exactly when `WeakTape` holds and the least relation `TieReach`,
generated from tied tape roots by equal-rank save edges, never reaches a
rival. This characterizes the **proof criterion**, not ordering itself.
Edges can come from different runs. The relation still quantifies over
reachable states; it is not a static analysis or a requirement to inspect
compiled library bodies. The callback below refutes the joint criterion
even when all the edges come from one run.

### The closed projection is ordered

The open Scott normal form `λd. d (λx. d (λy. x))` exhibits wrong binder
resolution on token readback. The closed application to `Box true` has a
different query protocol. [QueryPrefix.lean](Formalization/QueryPrefix.lean)
proves `EqualRank.ordered` independently of the tie criterion. This is
`OrderedReturns` on the initial shared translation, not just successful
readback of one value.

In general, `QueryPrefix.Exchange.ordered` suffices when a fixed number of
questions at the root yields one exit and history, and querying that exit
with that history restores the questions and empty history. Short inputs
must get stuck safely, including when interrupted by an outside marker.
`Finishes.extend` transports successful runs over arbitrary tape suffixes.
The two resulting tape forms are closed under child queries, so neither
query length nor depth needs a fuel bound. For the projection, two questions
and the returned exit exchange in 111 transitions each way. This argument
does not extend automatically to heads returning fields.

### A rival can be present without returning out of order

[Callback.lean](Formalization/Callback.lean) uses the same rank-zero Boolean
and box layouts. The two arms are deliberately separate source occurrences.

```text
let f g d flag =
    if flag then match d with Box x => g x
                    else match d with Box y => g y
in f (fun z => f (fun u => u) (Box z) false) (Box true) true
```

The callback invokes the same compiled `f` with the opposite flag. In the
root query with two questions, the occurrence of `z` saves the false-arm
use of `d` at step 140. At 146 the occurrence of `x` saves `z`. At 148 the
true-arm use of `d` has `x` on the remaining tape. Thus the rival is in
the actual saved tree, not merely in a union of possible edges.

`rival_of_equal` exhibits the path for every marking assigning equal ranks
to `d`, `x`, and `z`, irrespective of generated binders. `rival` shows
that guards, log bounds and weak tape descent force those equalities:
the two saves and the tape root give `rank d <= rank z <= rank x <= rank d`.
`not_separated` refutes separation directly, and `no_policy` rules out the
combined proof criterion for every marking.

Yet `admitted`, `evaluates`, `correct` and `ordered` all hold. The forward
and reverse queries each take 323 transitions. A proof of source ordering
must allow this overlap. In particular it cannot demand agreement between
history and preorder of the live trees at every step. A possible next
invariant is to track when a suspended rival can become the requested
return relative to newer uses of its binder. Mere presence is too strong.

### Restoring agreement after an overlap

[Excursion.lean](Formalization/Excursion.lean) replaces the requirement that
history agree with the live traversal at every step by `Checkpoints`. At a
reachable agreeing state, either the old separation check holds or a nonempty
finite sequence of successful transitions leads to another agreeing state.
Intermediate states need not be separated or agree. The invariant is that
some agreeing state is reachable, possibly in zero steps. Determinism forces
each step of an outstanding excursion, so neither a conflict nor a completed
query can interrupt it. At completion the outstanding path must have length
zero. This recovers agreement for the next child, proving `Checkpoints.ordered`
without a bound on query length, depth or the number of excursions.

`Callback.bracket` checks a local transition from the outer variable down to
the same occurrence up. In 27 steps the machine consumes two questions and
adds one Boolean exit. The field's saved list and the older history are
arbitrary and pass through unchanged. The active caller and constructor
continuation are temporarily consumed and reinstated. `Restores.replay`
allows histories to be interleaved differently across binders. Thus
`Callback.restore` works from any agreeing history when the suspended list
contains no exits of those two active binders. It may contain any number of
exits of `d`, including distinct uses. `Callback.overlap_restores` verifies
the actual frame at step 148, including the rival, with arbitrary neutral
tape suffixes. Agreement is restored at step 175, before the inner return.

The local proof does not use `Callback.ordered`. Conversely, it is not a
derivation of `Checkpoints` for every query of the program. The open source
obligation is to explain all unseparated agreeing states by local transitions
of this kind or some other safe rule. In particular the 27-step calculation
uses the concrete callback code, not merely its source rank.

### Composing a suspended field route

[BoxRoute.lean](Formalization/BoxRoute.lean) factors out the field traversal
inside the callback. A `Route` goes down into a subterm and back up at the
same address. Its two ports describe the tape and the active history entries.
It works for every ambient log and older history, restores the log, and
specifies the final history up to per-binder stack equality. Active entries
must be bound inside the subterm. This is a semantic contract, not a claim
that all subterms have such routes.

`Route.protect` puts a newer exit for any external binder ahead of the
active history. The route still runs and that exit is available to pop
afterwards. The proof uses address containment, not a rank inequality.
`Route.boxed` wraps a child route in a one-field Scott constructor. The
suspended exit is passed through unchanged, with no restriction on its
saved tree. `Route.matched` covers an independently routed branch;
`Route.projected` follows a real pattern-variable use into the field and
back. `Route.restore` lets a caller supply the approach and return runs
and agreement at the endpoint without inspecting the route's interior.

`Implements` quantifies over successful compilation and all embedding
addresses. `Implements.boxed` and `Implements.projected` lift a field
contract through a single-constructor, single-field family. `bit_routes`
supplies both directions for the Boolean examples. `callback_routes`
instantiates both directions at the actual boxed Boolean, for any suspended
exit and any tape tail. The surrounding higher-order caller still needs
its own proof. In particular this does not derive a route from `Checks`
for a general captured variable, arbitrary match or function call.

### What a programmer could check

Do not replace source ranking with `Route`. A route is evidence for the
compiler proof, not a test that a user should have to simulate. The policy
below is exploratory; it does not change `Admits`.

**Scope test.** Draw a boundary around the expression being certified. For
each variable use named by its interface, resolve the name to its declaration
before comparing scopes (shadowing matters). The declaration must be inside
the boundary. `Lexical.internal_iff` proves this for a bound occurrence inside
the region: its zero-based index must be smaller than the number of lambdas
between the boundary and the occurrence. With names, this is ordinary free
variable analysis. A pattern introduces its fields only in that branch; a
let introduces its name in the body, not the right hand side. Imported
definitions are not local variables.

If no interface is available, assume every use inside the expression may be
active. `Lexical.noCapture_iff` proves that for ports drawn from there, both
requiring locality for every such port and forbidding every capture of an
enclosing binder say exactly the same thing. This does not show that actual
ports originate inside, or prove the `run` part of `Route`. In particular,
closedness alone does not certify the computation. For `fun x => fun z => x z`,
the inner function captures `x`; the outer function does not. Requiring
every argument to be closed would even reject `fun x => f x` at the argument
`x`. Do not use that as a default language rule.

**Independent sufficient rule for ordering.** Treat the main expression as
on the root spine. Lambda bodies, function positions, let bodies and match
scrutinees inherit the current mode. Enter local mode in application arguments,
let right hand sides, constructor fields and match arms. Stay local once
there. A binder introduced in local mode, including each pattern field, may
have at most one written use. Sum uses across arms, not the maximum. Outer
spine binders are unrestricted. For a definition intended to work at any
use site, start in local mode. A compiler could report both use sites and
the boundary that made the binder local. A library could publish the result
of the local-mode check, provided imports are closed and checked likewise.

`Lexical.diagnostics` implements this second test on unshared lambda syntax,
not a source parser. `sound` and `complete` characterize its reports exactly;
`ordered` proves that no reports implies ordered returns. Scott constructor
binders are affine (`constructor_once`). A source implementation would retain
the binding locations through elaboration or prove the equivalent source
counter correct. No such source map or modular interface is assumed here.

For the callback, the report is `g` twice and `d` twice, once in each arm.
The diagnostic should read e.g. "The local parameter d is used in both arms;
this check permits one use across the whole body." It must not claim that
the program reduces incorrectly: `Lexical.conservative` proves otherwise.
This test is a sufficient fallback, not the lexical translation of `Route`.
For a more permissive surface rule the missing theorem is a syntax-directed
derivation of the active interface and run behavior for captures and calls.
Keep ranking until such a replacement has a soundness proof and a usable
diagnostic for every failed premise.

### Weak tape descent and the elimination bound

`WeakRanks` retains a closed Boolean counterexample to `WeakTape` under the old rules:

```
let id = fun b => b
let worker = fun d =>
    (if (if d then d else d)
     then (fun x => x true)
     else (fun x => x true)) id
worker (id true)
```

Both lets are monomorphic. Write T for the ranked domain of id. Its body
forces its codomain to be exactly T. The final call therefore gives d type T,
and the argument to the outer choice gives x the type of id, T -> T. Thus
rank(d) < rank(x), independently of slots or arrow slack. `extract` projects
every source derivation to `Slice`; `strict` proves this gap even from the
projected caller premises alone, without assuming the selector is typable.

After 105 steps on the root two-question query the machine is leaving the
first d with x at the root of a remaining tape tree. The binder of d is local
and duplicated. `tape_bound` would require rank(x) <= rank(d). `no_extension`
rules out every marking preserving just these two source ranks, even allowing
arbitrary generated ranks. This is a direct root, not a hidden saved exit.
The graph still reads back true (`readbackTrue`). Under the revised rule,
`HeadUse.bound` proves that following a variable through any chain of match
scrutinees and application function positions cannot increase rank. If the
result is a function, its domain ranks strictly below the original variable
(`HeadUse.domain`). Here this forces rank(x) < rank(d) through the two nested
matches, contradicting `strict`. `notAdmitted` excludes every table.

`Direct.main` changes just `worker (id true)` to `worker true`. The literal
can use a rank-2 Boolean slot independently of the rank-0 identity argument.
Thus d has rank 2 and x rank 1. `Direct.pending` verifies the same pending
parameter at the duplicated d at step 57. Admission and readback both hold.
The head theorem handles this source path, not arbitrary tape exits: a general
`WeakTape` proof would still have to relate dynamic exits to such paths or
other source rank constraints across calls, captures and field lookups.

### Control selection above suspended exits

`Control.reach_frame` lifts any successful finite pointer path over an arbitrary
tape suffix and an arbitrary older history. A successful pop already found its
entry before reaching the suffix. This does not extend a failed pop. A
`Bracket` is a nonempty path preserving both history and live occurrence
lists per binder at its endpoints. `Bracket.restore` transports agreement
across it, even when the two suffixes contain rival occurrences. `Shielded`
also permits reordering history across different binders. `Control.ordered`
only requires separation at agreeing queries without such a certificate.

In `WeakRanks`, cut the tape just above x at step 105 and remove x from
history. Both visits to d complete in the remaining machine in 55 steps.
History and live occurrence lists are unchanged at the endpoints. Reinsert
x and replay to recover the actual step-105 restoration (`Selection.actual`).
`Selection.stress` inserts a different occurrence of d instead: separation
fails but restoration still holds. This second state is synthetic, not an
assertion about reachability. The certificate is local to this interval.

Separately, `Switch.route` composes reversible dispatch with a selected
branch route. The selector can leave multiple pending history entries bound
outside the branch. They commute with the branch's local endpoint entries.
`computed` constructs a switch from forward and reverse Boolean routes;
`selected` lifts this through source compilation for any family with two
nullary constructors. Only the chosen arm needs a route, though both arms
must compile. No comparison of selector and result ranks is used. Deriving
such routes for arbitrary captured variables from source typing is open;
the concrete d trace above uses a nonempty environment, not this derivation.

### Environment routes for arbitrary Scott elimination

`Environment.Port` names the active tape, log and history. Unlike `BoxRoute`,
these operations can use an enclosing binder and change the active environment.
`Route.frame` permits any further tape suffix and older history. The log is
explicit: crossing an argument edge can read it, so it is not inert padding.

`casesRoute` handles any successfully compiled match. Split the handler list
at tag i, with j later handlers and k fields in the chosen constructor. The
selector consumes i+1+j questions above the input tape. Its answer has i
questions, a continuation pointer and k questions above the branch tape.
The machine skips the earlier handlers, moves the pointer into the log and
enters k field lambdas. On return a second selector route consumes the answer
shape with the branch's *output* environment. Only the selected body needs a
route. `compiledCases` gets its code, position and arity from the compiler.

`capturedWith` splits the log by lexical argument depth, delegates the binder
excursion, and restores the saved prefix when the requested occurrence is
newest for that binder. Other binders may have newer entries. `capturedArm`
reduces a branch returning an enclosing applied parameter to an argument route
with the handler token saved, irrespective of k. `pattern` instead routes a
pattern variable to a selector field query, with one question per preceding
field. `Projection.second` exercises this on tag 1 of 3 with two fields,
projecting a Boolean across arbitrary unused fields and handlers. The extra
history entries above the pattern occurrence matter even in this example.

These are conditional composition rules, not a new admission test. Deriving
selector and field routes and binder-specific pop obligations for arbitrary
ranked closures, especially with repeated calls, remains open. The rules do
not assert agreement or ordered returns at every intermediate state.

### Constructor formation and field selection

`Formation.sourceInspection` derives both selector routes of a compiled
constructor for any valid tag and arity, including zero fields. No argument
route is needed to inspect the tag. `Formation.sourceField` uses only the
selected argument's route. The compiler's reversed field indices are accounted
for: field i with j fields after it is bound at de Bruijn index count + j
in the constructor body. The handler occurrence saves no log entries. The
generated field occurrence saves one: the entire pattern request, including
its own saved environment. The child sees this nested request on its log.

`Formation.field` allows an arbitrary returned history with a proof of the
generated binder's pop and requires the pattern occurrence not to be bound
by the constructor handler. `childPop` supplies the pop when the child leaves
a prefix of child-local entries above the generated occurrence. For a direct
match `directPattern` also discharges the handler and pattern checks: the
branch and the stored argument are in disjoint subtrees. It permits any
lexically sized saved environment and does not compare their ranks.

`secondByFormation` reproves `Environment.Projection.second` using inspection,
direct pattern routing and inspection of the selected Boolean. No concrete
step counts or route proofs for unused terms are needed. The open question
is how to obtain suitable child routes and return histories for arbitrary
captured results from ranking. Locality here is a sufficient property of
new history entries, not a restriction on source admission.

### Rank-indexed returns

`RankLocal t ranks child fresh level` checks only entries in the newly
returned history prefix whose binder has rank `level`. Their binders must
lie inside the child. All other ranks, higher or lower, are irrelevant to
this pop: the same binder would have the same rank. `sourceFieldAt` uses
the generated slot's level. `directPatternAt` also checks the pattern
binder's level. Assigning both the stored field rank needs one certificate;
the two levels need not agree. Constant ranks recover the old locality rule.

`RankLocal.arrow` clears nonlocal entries bounded by the domain rank of a
protected function. `RankLocal.of_guards` also clears local-zone binders whose
occurrences cross a strictly higher lexical threshold. These are sufficient
conditions, not a dynamic monotonicity claim about arbitrary histories.

`Capture` checks `let x = fun b => b in match Box x with Box f => f true`.
The field and pattern ranks are 1, the identity parameter's rank is 0. At
step 27 the returned entry for b is outside the stored expression x, above
both pending entries. `weaker` proves all-locality fails; `routed` derives
the pattern route for arbitrary tape suffixes and older histories. `actual`
checks the step-13, 27 and 35 states. No source admission rule changed.
The general obligation is to derive the returned prefix shape and control
same-rank nonlocal entries from source semantics, not to order all tape roots.

### Same-rank lexical provenance

`directPatternFrom` protects each of the two pending pops independently.
For a tied entry, either its binder is child-local as before, or its
occurrence lies outside the protected binder's subtree. The second case
works because a binder address is a suffix of every occurrence it binds.
`RankLocal.provenance` recovers the previous rule. Certificates compose
over concatenated prefixes and can come from a list of disjoint regions.

At an application, `FromArgument.protect` clears every binder on the
function side for any prefix originating on the argument side. `caller`
uses that fact to return through the captured parameter itself. In
`let x = true in match Box x with Box f -> f`, the returned Boolean
continuation occurrence survives the parameter, generated slot and pattern
pops. `SameRank.strict` shows why binder locality fails. The source Boolean
and field have rank zero; assigning zero to the generated continuation is
a choice, not an equality forced by source typing. The sibling proof does
not depend on that choice.

`returned_visit` counts occurrences: if a run preserves its starting
history as a suffix, every address in the added prefix was visited during
the run, even if already present in the suffix. `Provenance.of_visits`
therefore permits a proof by confinement of visits. This is sufficient,
not necessary: a temporary visit can be popped before return. Neither
the suffix shape nor confinement for general higher-order calls follows
from this argument. No new source restriction is imposed.

### Higher-order calls: the ticket can move

Consider `let f = (fun z -> z) in f e`. The call pushes the occurrence
of `f`. Looking up `z` temporarily removes that occurrence to visit `e`.
On the way back the machine visits `f` again, reinstalling its occurrence
above the result of `e`. In newest-first order, with `H` the incoming
history and `R` the entries returned by `e`, the relevant histories are:

```text
f :: H                  callback entry
z :: H                  argument entry
R ++ z :: H             argument return
f :: (R ++ z :: H)      reinstated call
f :: (R ++ H)           callback return
R ++ H                  caller return
```

The result can be inside the function subtree that binds `f`. Requiring
all of `R` to be outside that subtree would reject this case. The pop of
`f` never examines `R`; only the pop of `z` needs to skip it.

`Returns.callback` accepts a returned history `A ++ f :: (B ++ H)`.
Only the regions of `A` must be disjoint from the binder. Both sets of
origins propagate to the caller, in the order `A ++ B`. This also covers
the ordinary captured return with empty `B`. `Returns.parameter` proves
the lookup and reinstatement for any occurrence bound by the callback
parameter, with arbitrary body and correctly sized saved log, at the
specific call site `(fun f -> f e) callback`. The argument route must
preserve the active ticket and supply regions clear of the parameter.

`Forward.nested` composes identity forwarding at arbitrary depth around
any leaf route whose result regions are inside the leaf. `Forward.admitted`,
`compiled` and `routed` instantiate the source family starting at `true`,
with arbitrary ambient tape, log and history. These wrappers are affine;
they exercise ticket movement but not rivalry between distinct uses.
The general split is a sufficient contract, not yet inferred from ranking.
For repeated calls the next obligation is to track which pending occurrence
is reinstated when several uses of the same binder are live.

### Reinstatement with live rivals

In `Callback.program` it is the worker that is shared. Its parameter `g`
receives different functions in the two invocations. Write `G` for the
outer occurrence of `g` and `I` for the inner one. The two-question query
has the following newest-first projections (`Callback.Repeated`):

| step | binder | stack |
| --- | --- | --- |
| 116 | g | I, G |
| 144 | g | G |
| 145 | g | empty |
| 149 | d | outer, inner |
| 178 | g | empty |
| 179 | g | G |
| 199 | g | I, G |

The middle exchange needs only three active history entries. It restores
`G` above any older `g` stack, without requiring the rival `d` entry in
the active history. The inner route at 115 needs just the worker occurrence
and one question. It returns the worker and identity occurrences, and a
pointer instead of the question. At 198 these two occurrences are separated
by unrelated entries. `actual` derives the reverse route from the forward
one with the Boolean answer underneath, leaving `G` as the next `g` entry.
The step-198 input is still obtained from the concrete run.

`Reinstatement.reverseRun` applies to any successful finite pointer path
starting at an existing syntax node with a sized log and live exits.
Flip the endpoint direction and run back: per-binder histories are recovered
exactly. A reversed pop pushes the occurrence in front of unrelated entries,
so equality of the global history would be too strong. `reinstate` also
allows a new tape suffix and an independent older history, provided each
final active binder stack is a prefix of its actual stack. `Matches.cons`
checks tickets individually; `Matches.provenance` handles fresh entries
above the active list. Entries below need no exclusion, even at the same
binder. The active log itself is not an arbitrary frame.

`Environment.casesReinstated` uses this theorem for a compiled source match
of any tag and arity. A forward selector certificate and a branch route
returning the required interface suffice; no separate backward selector
proof is needed. This does not derive the forward path or the branch's
stack alignment from source ranks. In particular the theorem does not
turn a failed or parted path into a successful one.

### Deriving stack prefixes from evaluation

The head occurrence of a generated Scott constructor belongs to a lambda
with a single syntactic occurrence. This is a property of the generated
subterm, not of the surrounding program. For any such occurrence `o`,
`Solo.cross` proves that `fresh ++ o :: older` and `o :: (fresh ++ older)`
have identical projections at every binder. Even another visit to `o`
is harmless: the two projected entries are identical. This is strictly
more useful for repeated inspections than requiring disjoint binders.

`EvalPrefix.forceResult` inducts on the actual call-by-name `force`
derivation, given successful compilation and an environment relating
delayed variables to their applied lambdas. `Observes` supplies a single
constructor occurrence and both directions of inspection, for arbitrary
tape/history and a log of the lexical length. `Pass` allows reordering
only across different binders. At a match the branch returns its own
head above the selector; `Solo.swap` derives the required alignment for
the reverse selector. At a variable the same argument restores the
pending lookup. No branch alignment or dynamic rank bound is assumed.

`Covered` describes the evaluation paths handled: constructor formation
(any field arity), variables, lets, immediate lambda applications, expanded
references, and matches selecting nullary constructors. Only demanded
thunks and selected arms need coverage. `EvalPrefix.readback` proves
`ReadsBack (share term)` for a covered nullary result. A shorter successful
token query would leave extra trailing questions on the full answer,
which ends in a pointer. Thus minimality needs neither general beta
adequacy nor `OrderedReturns` for all possible queries.

`EvalPrefix.enumCorrect` derives the ordinary `Correct` statement from
`EnumTerm` syntax alone: nullary constructors, variables, lets, direct
lambda applications and arbitrary nested matches in this fragment.
The proof allows duplication, including `let x = flag in if x then x
else x` where both inspections select the same generated occurrence.
The route argument is rank-independent here. `EnumTerm` is a theorem
domain, not a new admission test. The full ranked language still needs
field environments for non-nullary patterns, arbitrary computed functions
and their shared callbacks, and recursive readback of stored fields.

### Pattern fields in evaluation

`EvalPrefix.Fields.fragmentReadback` proves shared graph readback for a
successful nullary source result and compilation. Its syntax induction is
separate from `forceResult`; neither theorem needs ranking in its fragment.
`Fragment` includes variables, constructors, lets, matches on explicit
constructors of arbitrary arity, and computed tests of enumeration families.
It describes proof coverage, not a new surface restriction.

`View` fixes the active log and allows extra history above a required suffix.
`Fields.fieldEnv` relates the evaluator's reversed delayed fields to the
compiled arguments. Branch index `i` selects field `arity - 1 - i` and skips
`i` later arguments. A demand saves the log entries crossed since binding;
the child receives the generated slot exit containing the pattern request.
The two pops are transported by per-binder equality. Unique constructor
occurrences can cross other entries, so the same field may be tested and
returned, even under another handler. Outer bindings survive the new lambdas.
No evaluation of unused fields is needed.

`RepeatedField.verified` uses this induction for both Boolean inputs to
`let b = flag in match Box b with Box x -> if x then x else x`.

### Field requests through lookup

`Fields.letMatch` and `Fragment.letMatch` cover `let d = C args in match d
with ...` for arbitrary tags and arities. `FieldLink.lookup` transports both
inspection and field demand to the same physical constructor. The pending
lookup binds at a function edge, unlike a pattern binder at an argument or
body edge. Their entries can therefore exchange places without changing any
binder stack. The unique constructor ticket crosses both. `Fields.linkedEnv`
uses the constructor's captured environment for the delayed children and the
branch environment for outer references. The direct case uses the identity link.

`RepeatedField.lookupVerified` proves shared readback for both inputs of
`let b = flag in let d = Box b in match d with Box x -> if x then x else x`.

### Repeated matches on one binding

`Fields.repeatedReadback` covers a let-bound constructor followed by a tree
of inspections of that binding. `Repeated.inspect` shifts the variable index
by the selected constructor's declared arity; `Repeated.finish` permits any
`Fragment` leaf, including references to earlier patterns. `Shared.enter`
proves that the same delayed constructor and compiled argument are still
available. Each handler adds one saved exit even when it introduces zero
fields. The captured environment retains its original log and compilation
budget. The proof does not require distinct constructor tickets on reentry.

`RepeatedField.nested flag depth` performs one initial box match and `depth`
further matches, then returns the first field. `nestedCompiles` proves
compilation with `depth + 3` fuel; `nestedVerified` derives shared readback
for both Boolean inputs and any successful compilation. Depth one is the
match body of `EqualRank.program` with a direct data binding, not its
surrounding call through a function variable.

### Transport through a function parameter

`Fields.functionReadback` handles `let f = fun d -> body in f (C args)`.
The body may inspect `d` repeatedly using `Repeated`; its leaves and the
argument fields use `Fragment`. `Avoids decls 0` checks syntactically that
the fields do not mention `f`, shifting the index through lets and pattern
binders. `Avoids.compiled` turns that check into zero uses in the compiled
argument, so the function occurrence is unique. This is proof coverage,
not a change to ranking or a requirement that the data parameter be affine.

`Pass.parameter` removes the pending function use while visiting the
argument, then reinstates it before returning to the parameter. `Portal`
and `Reserve` track the histories on the two sides. The actual argument
retains the caller's environment; the body extends the closure's environment.
The same `Shared.enter` proof works for either a let or a parameter.

`RepeatedField.appliedCompiles` gives compilation fuel `depth + 4` and
`appliedVerified` proves readback after `depth + 1` inspections for both
Boolean inputs. `equalRankReadback` applies this to `EqualRank.plain` using
only `EqualRank.compiled`, without the prior fixed graph run.

### Repeated invocation of one function

`RepeatedCalls` proves `Calls.Tree.correct` for the following grammar:

```text
let f d = match d with Box x -> x
expr ::= true | false | f (Box expr) | if expr then expr else expr
```

`Tree.admitted`, `Tree.evaluates`, `Tree.compiled` and `Tree.readback` are
unconditional. The concrete compiled term binds one worker outside the
entire tree. `nestedUses` counts exactly one reference per nesting level;
the field is demanded at every level. A selector and its chosen branch can
also invoke the worker at different sites with different arguments.

`Reserve.caller` cannot simply drop `Solo`: an arbitrary prefix above the
required suffix could begin with a different use of the same binder.
Instead `Pass.invokeAt` installs the current use above the incoming history.
`Portal.inspectAt` and `Calls.project` compose at that exact history.
`Pass.parameterAt` removes the use during the argument request, restores
the caller's saved log, and reinstates the use above the returning history.
Only the unique returned constructor head must commute across field entries.
Older calls are unrestricted; this does not allow a different caller to
jump ahead of the current one. No surface ranking rule changes.

### Repeated inspections and higher-order reentry

`Tree.viewWith` factors the caller induction through `Projects`. In `Worker`,
`projects` proves that contract for a worker performing `depth + 1` matches
on the same parameter and returning the newest field. `Focus` keeps the
active caller above the older history. Each intermediate handler can move
its unique constructor ticket past the caller; the final field request
uses the actual ticket, not an arbitrary replacement. `Worker.admitted`,
`compiled`, `evaluates`, `readback` and `correct` cover independent worker
depth and caller trees. Unlike the single-call `RepeatedField` example,
this worker does not select the oldest field.

`Reentry` studies a separate higher-order family, for example:

```text
let f g = g b in f (fun x -> f (fun y -> x))
```

`Reentry.invoke` changes from the pending use of `f` to that of `g` when
entering a supplied lambda. `fetch` reinstates the selected invocation
while serving a callback parameter. At the supplied argument the active
log starts with the parameter then the driver exit, whereas history starts
with the driver then the parameter occurrence. `Available` records the
lexical site and depth for each argument. `uses` counts the distinct driver
references. `compiled`, `evaluates` and `readback` hold for either Boolean,
any positive number of calls and any in-scope parameter index. All calls
supply the same Boolean; the proof tracks the actual binder and saved log.

`Reentry.admitted` covers index zero (the newest parameter). In the shown
ranking a nested function argument hides previous local Booleans; the
broader readback theorem does not assert admission for captures. The
driver has one use of `g`. The two branch-specific uses of `g` in
`Callback.program`, combined with different box arguments, remain outside
this induction. Neither family adds surface-language restrictions.

### Reserving competing callback occurrences

`Calls.Reservation` allows an arbitrary nonempty sequence of branch choices:

```text
let f g b = if b then g true else g false
f (fun x -> f (fun y -> y) false) true
```

`rivals` proves the two occurrences are distinct but have the same binder.
`pending flags last` starts at the real two-question root query and reaches
the deepest callback with exactly `ticket last :: flags.reverse.map ticket`
on that binder. Popping the selected use leaves the entire older sequence,
including identical or opposite choices. This is a reachability result,
not a premise about a hypothetical caller history.

`reserve` composes a successful entry, an inner pass preserving the ordered
active prefix up to per-binder equality, and the reversed entry. It allows
the older history and tape to change. `enter` derives the prefix (selected
use, selector head) for any caller site and correctly sized log. `fetch`
serves the innermost identity callback. Only the unique Boolean result head
crosses the suspended prefix in `suspend`; rival uses are never exchanged.
The local transition counts do not depend on nesting depth. `route` inducts
over all earlier choices, and `admitted`, `compiled`, `evaluates`, `readback`
and `correct` establish the ranked source result: the final flag wins.

### Forwarding fields through reserved callbacks

`Formalization/Forwarding.lean` returns to the three-argument driver of
`Callback.program`. Each branch unboxes the data and invokes its own use of
the same callback binder. Each intermediate callback puts its argument in
the next box. The last callback returns its argument. For any nonempty list
of choices and either Boolean input, `correct` proves that the input survives.
`original` and `originalCorrect` specialize this induction to the previous
graph and source program without their execution certificates.

`Reservation.reserveFrom` reverses a path from one active prefix to another.
In `transport`, the parameter request consumes the callback reservation and
reaches the physical field with a different prefix. `clear` proves that no
entry in this new prefix targets the callback binder. `aligned` moves it past
the enclosing reservation using that exclusion and uniqueness of the two
constructor heads. No two rival callback uses are swapped. `Supplies` makes
this condition explicit, and `route` inducts over the choices for arbitrary
payload code and tapes given a supplier. `liftLeaf` derives the supplier from
a nullary observation. These are proof obligations, not new source checks.

The key open step is to derive a supplier for each delayed argument or field
from general ranked evaluation. An arbitrary closure need not leave a prefix
clear of every caller binder. Its environment must identify which occurrence
is needed next and justify that occurrence's availability, including when a
computed function is applied in a different environment. The fixed driver's
address calculation is not a proof of this from ranks. General finite trees
also require observation of each child with its inherited log and history.
Alternatively `ScottSound.correct_of_ordered` suffices given beta adequacy
and all-query ordering. Neither route proves physical rewrite preservation
or strategy progress; the Scott compiler also still rejects `recur`.

### Computed closure application

`Formalization/Closure.lean` separates the caller frame from the frame reached
by computing the function. `Call.enter` runs the function path under a question;
`Call.fetch` reverses the same path under a parameter exit to reach the delayed
argument at the caller. `Call.apply` and `Call.parameter` restore the respective
frames after a pass. Neither the function path nor the parameter occurrence is
restricted to a particular driver, lexical depth or number of invocations.

`application` is the source induction rule for successful `force` and `compile`.
The function case locates a compiled lambda with its captured suppliers and
`Ready` evidence. `Call.extend` preserves those suppliers and adds the delayed
argument in the caller's group and environment. The argument case is needed
only for smaller successful demands. `applyOfEnv` derives its request environment
for result witnesses stable under older history. `Data` is one such witness;
`dataReadback` transfers a located nullary result to the shared graph. Stability
is not assumed of all functions. `curried` composes two calls with arbitrary
handled arguments and body; the second lambda closes over the first argument.

For a single use, `Available` says that moving its occurrence across the active
captured history preserves the projection at its binder. Older rivals outside
that prefix need not commute. `ready_of_unique` handles a unique occurrence.
With two distinct possible uses, `ready_iff_clear` proves that the uniform rule
requires an empty projection at this binder. This characterizes this proof rule,
not correctness or source admission. A general ranked proof still needs to
derive suitable active prefixes or use demand-specific evidence for reentry.
No ranking implication or unconditional source soundness is assumed here.

### Ranked reentry and active history

`Formalization/RankedReservation.lean` rules out using the entire reached
history as the active frame of `Closure.Function`. In `Reservation.program
[true] false`, the inner lookup of the driver reaches its lambda with the
outer true-branch occurrence still pending. `actual` and `computed` establish
the reachable caller and the standalone function path. `unavailable` fails
even for the particular false-branch use, not just the universal condition.
`impossible` uses determinism at the empty-tape lambda to exclude every
equivalent `Located` function certificate from that full caller frame.
The program is admitted and correct (`counterexample`).

`Closure.Split.fetch` places a parameter demand after the active caller prefix
but before the suspended suffix. `Split.extend` uses that placement to extend
the captured environment. `Split.lookup` derives a ready active frame for any
direct variable lookup of a let-bound lambda: the only new occurrence targets
the let binder, not the lambda parameter. This is independent of ranks.
`actualDemand` reaches the real demand from the root, then applies this rule
under the pending questions with the selector and older invocation suspended.
The resulting callback projection is exactly `[ticket false, ticket true]`.

It remains open whether ranked evaluation always supplies a suitable split
for computed functions that themselves need earlier reservations. The split
must support both the computation and the argument and captured suppliers;
merely deleting a conflicting history entry is not justified.

### Least history of a function computation

`Formalization/MinimalHistory.lean` fixes the term, starting position, tape
and log, but varies the history. A successful function path reaches a lambda
with an empty tape. At that endpoint `pstep` reports `stuck` (no question or
exit to consume); a missing or mismatched required exit instead gives `parted`.

`existsCore` constructs a pair of histories `(need, give)` backwards from a
finite path. A pop adds the required occurrence to `need`. A push cancels the
first demand at its own binder, which must match on a successful path. If no
such demand exists, that push survives in `give`. All other steps leave the
pair unchanged. `extends_iff` shows that prefix comparison at each binder is
equivalent to a single common extension modulo `SameStacks`. Thus neither a
literal prefix of the interleaved history nor just a count is the criterion.

For `Closure.Call`, `planExists`, `Plan.accepts`, `Plan.factor` and `Core.unique`
give the following result, with equality interpreted per binder. Exactly the
inputs `need ++ older` work, and the corresponding output is `give ++ older`.
Both minimal stacks are unique up to `SameStacks`. The proof is independent of
source ranks and does not require an affine function or a fixed driver layout.

`Plan.optimal` proves that some split of these frames supports `Closure.Split`
iff the minimal residual `give` satisfies `Ready`. For a lambda with two
distinct possible parameter uses, `Plan.duplicated` reduces this to the single
condition `boundBy t lam give = []`. If that fails, changing the common older
suffix cannot repair this uniform rule. This is not a necessity theorem for
correct graph readback, nor does a ready split by itself supply `Env`.

In the ranked reentry example, `Reentry.driverPlan` has empty input and leaves
the driver occurrence. `Reentry.callbackPlan` needs exactly that occurrence
and leaves the false-branch callback ticket. `callbackNeedsCaller` characterizes
all successful inputs for the latter: the driver occurrence must be newest at
the let binder. The older rival callback can remain suspended in both cases.

### Residual counterexample

`Formalization/Residual.lean` retains the program that refuted both residual
clearance and general `Source.Scott.Correct` before the elimination bound:

```fsharp
let f g b = if b then g true else g false
f (fun x -> (if x then f else f) (fun y -> y) false) true
```

The selector inspects a rank-0 local to return a rank-2 function. The branches
cannot use the low local but can both name the global `f`. `Residual.notAdmitted`
now excludes this program at every ranking. No recursion or polymorphism is
involved. Replacing the selection by a direct lookup gives the earlier
`RankedReservation` example, which does read back correctly.

At the inner function position reached by `rootPath`, evaluating `x` consumes
the outer true-branch use of `g`. Returning through the selector reinstates it.
The standalone computation reaches the driver lambda after 20 steps; removing
the true ticket gives `parted`. `plan` and `everyPlan` prove the projection of
the minimal residual at that lambda is exactly the singleton true ticket.
It cannot be suspended (`noSplit`), despite appearing on both sides of the
computation. The inner call chooses the other use of `g`.

`conflict` verifies a pointer conflict. Independently, `missing` uses a finite
stuck transition to exclude *any* successful shared token run on the two
questions required by the encoding of false. `wrong` and `failedEncoding` show
the failed readback independently of source admission.
`betaResult` proves that ordinary beta reduction still yields the expected
normal form. This is a result about the initial graph's token semantics, not
a physical graph rewrite experiment or a refutation of typed lambda soundness.

### Bounding elimination by the scrutinee

`Source.Checks` requires `rank(result) <= rank(scrutinee)` at each match.
`EliminationRank` proves that for a function result `A -> B` with extra
rank `e`, this means **both** `rank(A) + e < rank(scrutinee)` and
`rank(B) + e <= rank(scrutinee)`. These are ordinary weighted constraints.

* In `Residual`, the selector inspects the callback input `X`, returning the
    global driver of type `(X -> R) -> C`. It needs at least two ranks more than
    `X`. `Residual.rejectedSelector` inverts that typing under any valid example table.
    Neither raising `X` nor using other slots elsewhere breaks the cycle.
* `(if b then h else k) b` cannot pass: the function input is exactly the
    rank of the inspected variable (`selectAndApply`). This also affects a fold
    over `xs` that returns an endofunction on that same ranked list, for example
    a difference list with its input and output list slots tied. Merely having
    the same surface type does not tie the slots. An independent Boolean flag at
    rank 1 can select functions on rank-0 Booleans (`freshBool`).
* A stored field projection already satisfies the bound (`storedField`).
    Same-slot `append` and `reverse` meet it by equality. The existing `mapList`
    and `foldr` examples have rank-1 input list and rank-1 output, including a
    function accumulator. In their recursive branches the tail must survive
    restriction at the result rank before being passed as an argument
    (`recursiveTail`); for a same-slot tail this already implies the new bound.
    A nonrecursive match on fixed low data returning a high constant, even an
    independent function, faces a genuinely new restriction.
* Distributing the two arguments of the failing selector into its branches
    gives `if x then f id false else f id false`. `Distributed.both` checks both
    eliminations at rank 0, and `accepted`, `evaluatesFalse` and `correct` certify
    this program. This is not a general rewrite theorem. Moving arguments under
    a branch can change capture checks and duplicate syntax. In particular no
    automatic transformation is enabled here.

`EliminationSearch.lean` compared source evaluation, encoding, shared readback
and the root pointer query. The first family uses rank-0 Booleans throughout
(5 drivers, 6 callbacks, 6 flag expressions, 6 wrappers, 2 outer flags).
The second uses `H` and `L` Boolean slots at 1 and 0, and drivers of type
`(H -> L) -> L -> L`. A selector of type `H` chooses between partially
applied drivers of type `L -> L`, exactly at the bound. The lower expressions
are literals or matches on `H` returning `L` (3 drivers, 6 selectors, 4 left
and 4 right callbacks, 4 flags, 2 outer flags). All 2,160 + 2,304 cases agreed
and completed, with a 4,000-step budget retried at 150,000 on exhaustion.
These are generated experiments using the indicated rank assignments, not
kernel-checked admission of every instance or a proof of soundness. They do
not cover arbitrary data fields, recursive definitions or non-Boolean outputs.

### Pending exits along head paths

`WeakRanks.HeadUse.descend` follows the compiled function edges of applications
and matches to the head occurrence. Only questions are added; the original tape,
log and history survive. `Pending.request` starts from a reached parameter use,
fetches the argument under the availability hypothesis and replays its return.
On leaving the argument, the log head becomes a pending exit. At the head
variable its rank is strictly below the variable's rank, provided the two binder
marks agree with the checked domain and context entry.

`Pending.handler` handles a different route. For a parameter bound at a handler
root, the occurrence pushes its own exit, then leaving the handler argument
promotes a second exit from the log. The tape projection gains exactly these
two exits in that order, regardless of the number of earlier and later arms.
The strict inequality is for the **first** exit: domain rank < function result
rank <= scrutinee rank <= head variable rank. It does not assign a source
parameter rank to the generated handler ticket. `Pending.Direct.fromSource`
starts at step 53 of the admitted control, using the same selector judgment as
`WeakRanks.Direct.admitted`, and derives the boundary without assuming step 57.

`Pending.Walk` bounds both variable leaves and pointer returns from below.
Reversal swaps these crossings; framing and replay preserve the bound.
`Walk.via` composes a typed head path with a ready closure lookup whose
function computation already meets its arrow rank bound. The entire path to
the caller argument meets the original expression's result rank bound.
`Walk.protects` proves membership and weak ordering for every exit in a
sufficiently low ranked tape suffix at each successful crossing of that path.

This is not general `WeakTape`: it does not cover attempted failed returns or
all exits created inside a walk. Deriving the function bounds, availability,
and binder-rank correspondence from source checking across arbitrary captured
environments and pattern fields remains open. These are proof obligations,
not additional compiler checks.

### All-query tape bounds

`TapeFlow.Flow.weakTape` proves the whole `WeakTape` conclusion from local
equations on syntax addresses. Each address has a state with two transitions
(question and pointer) that cannot increase its level. Application identifies
the transitions of the function with the result and argument; abstraction
identifies the question transition with the body and the pointer transition
with bound occurrences. A ticket carries the state of its lambda, not that of
its occurrence. The lambda level bounds its ticket rank from above, whereas
at a duplicated local binder the rank bounds the occurrence level from above.
States may be cyclic. `Flow.step` preserves tape, log and saved-prefix typing;
`Flow.point` covers child queries with arbitrary question counts. The final
comparison is made before stepping, so even attempted failed returns count.

`TapeFlow.isolated` needs no typing or mark hypothesis. From the root, count
function edges, subtract one (saturating) on a body edge, and reset on an
argument edge. If an exit is in the remaining tape of any queried boundary,
its binder has count zero. In particular `let` tickets and syntactically
supplied curried parameters are never such exits. This is about direct tape
roots, not descendants or log entries. The proof tracks which question indices
still lead to syntactically supplied lambdas using `seek`. Together with the
global spine invariant this gives `weakOfExposed`, comparing only unsupplied
local binders against duplicated local targets. `TwoResults.ranked` applies it
to a nested Boolean selector with ranks 2 and 0. Its `noDomainBound` explains
why bounding the ticket by the occurrence level would be too strong.

`Mixed.noFlow` rules out even the refined deterministic port equations for a
particular admitted ranking. The same `d` selects a rank-0 variable `y` in
one match and a lambda with rank-1 parameter in another. The first arms must
have identical ports (the pointer transition of the same scrutinee state),
but duplication of `y` forces level at most 0 and the parameter requires at
least 1. This holds for arbitrary state spaces. The higher-order alternative
is not taken in this run: evaluation and shared readback both give false.
This refutes the uniform-port proof route for that ranking, not `WeakTape`.
The general source implication remains open. A proof must allow different
match uses of a shared data value to transport different result information,
or avoid assigning the same static port to their corresponding arms.

### A self-indexed Boolean interface

`SelfBool` interprets the Scott Boolean at the machine level. The analogy
with `SelfGen` and `SelfInst` is semantic: Lean's Boolean indexes a witness
for the actual selected arm. No recursive type equations, runtime tags or
new source rules are added. `Self` fixes a constructor occurrence and a rank
bound, not a result type. `gen` constructs the witness for either literal.
`Self.capture` transports it through a shared let and an arbitrary saved
log prefix. The inverse uses a binder-local pop, not a global stack pop.

`Self.inst` accepts a new ranked family and tape predicate at each use.
The two arms may accept different tapes. At the selected index the predicate
must imply the corresponding rank bound; the motive ranks fit the selector.
`source` specializes to the constant motive of a checked source match, given
the scrutinee interpretation. `Self.elim` transports a handler's dependent
result and specification along the composed route; the handlers supply the
result evidence, not an evaluator for arbitrary Lean types. `Self.select`
closes the interface under Boolean-valued selection. The outgoing Boolean
ticket has to fit the match result bound on the way back. `Repeated.sameTicket`
checks the case where test and result are the very same shared constructor.

`Mixed.faithful` and `Mixed.twoUses` use the same guarded marking: no uniform
port assignment exists, yet both eliminations have bidirectional routes from
the same literal, at ranks 0 and 2. `Mixed.separated` gives a rank-1 ticket
admissible only in the latter context. These are local contracts; the root
execution does not visit the higher-order alternative. `Segment.exclude`
shows that any reachable `WeakTape` violation must still be reachable from
the endpoint of a verified segment. This does not cover endpoints by itself.
General coverage of queries, computed suppliers, and constructors with fields
is still needed for the full source theorem.

### Self-indexed constructors and fields

`SelfData.Self` describes the reversible head protocol by tag, number of
later arms, arity and physical ticket. `gen` and `Self.openAt` work for any
such split, including nullary constructors. `compiledGen` packages the
constructor declaration, successful compilation and the original argument
expressions delayed in a supplied source environment. `Formed.elim` indexes
the motive by that lazy `Head.con`, not by an arbitrary list of the right
length. The branch must realize its specification; its result rank bounds
both endpoint tapes and may not exceed the scrutinee level. Compilation does
not determine the environment or family uniquely from erased code. This is
not yet a logical relation proving the supplied environment realizes the log.

`field` and `pattern` are separate ranked routes. `direct` composes them
for a literal scrutinee at arbitrary arm and field positions. The generated
slot is affine. At the source occurrence we need affinity or the field's
tape bound on each crossing, not a comparison of field and match-result
ranks. The child computation must return a history from which the slot and
then the pattern occurrence can be popped. The reissued handler ticket
skips the pattern binder by address separation.

`Projection.lift` transports a computation through one unary predecessor
match. `Projection.nested` iterates this for `Unary.graph num depth` at any
address with arbitrary ambient tape, log and history. The outgoing ticket
belongs to the innermost numeral; the proof derives the intervening pops by
affinity and disjoint addresses. This is a head observation, not a proof for
all readback queries. General computed scrutinees, environment realization
and the derivation of all return obligations from source ranks remain open.

### Recursive thunk interpretation

[Recursive.lean](Formalization/Recursive.lean) proves `Adequate` without a
fragment predicate. `Susp` relates a delayed source expression to its erased
Scott code instantiated with closed terms. Each source environment entry
recursively relates to the term at the same index. A longer term environment
is allowed: inlining an import resets source lookup to the empty environment.
`Env.cons` extends a closure, and `Delayed.push` extends a selected handler
with the actual fields in reverse binder order. These are proof objects;
the compiler does not substitute environments or evaluate stored fields.

`forcing` inducts on evaluator fuel, independently of compilation fuel.
Its result describes either a function with a related captured environment
or a Scott constructor with related suspended arguments. The function and
scrutinee may themselves be computed. `observing` recursively forces just
the finite output tree. `Red.lift` transfers the resulting erased reduction
to the original decorated term. Source admission is used for lexical closure
via `admitted_guard`, not to assume a dynamic rank invariant. The theorem
requires successful compilation; `.recur` still compiles to `none`.

`pointer` proves `QueryReads false` on the shared term, with no LIFO premise.
`Clash` follows the encoded result from an input tape and history: a node
tests at most its lambda count (including shorter starvation probes), or a
successful parent passes its actual output history to an indexed child.
`checked` transfers readback when there is no such conflict. `necessary`
gives readback or a clash, not an exclusive alternative. This criterion need
not quantify over all output points as `OrderedReturns` does. `failure`
also localizes a failure on the plain translation to a duplicated local
binder outside constructor scaffolding. The missing implication is that
source admission excludes the relevant clashes. The substitution relation
does not identify an arbitrary captured thunk with a particular live log
inside the original graph; `thunkReadback` concerns a realization of its
instantiated term at the root.

### WeakTape via individual ticket origins

[TapePath.lean](Formalization/TapePath.lean) proves `weak_iff` for arbitrary
terms and marks. Remove one pending bound ticket and everything below it.
The path above it begins with an empty tape, either going up from a binder
after variable emission or going down into a function after promotion from
the argument log. A child-query reset can reflect this path at the root.
The reversed path retraces the forward crossings up to binder-local history
equivalence, stopping at the mirrored origin. Conversely, restoring the
suffix realizes every forward boundary as a queried boundary. This includes
attempted returns, not just successful crossings.

`Calls.weakOfCalls` gives a sufficient condition. For positive-rank origins
not excluded by syntactic supply or depth-zero emission, exhibit a reference
call with the matching endpoint and log and a lower bound on duplicated local
crossings. `Calls.rankedCall` gets the bound from an arrow-ranked `Pending.Walk`.
Neither endpoint needs a matching history: erasure makes successful steps
deterministic, so another history can stop earlier but cannot redirect the
path. The reverse direction checks the boundary even at that earlier stop.
The missing step is to derive the bounds and routing from `Checks` for
arbitrary computed functions and Scott handlers. Reference calls are a proof
technique, not an extra acceptance condition or a claimed necessary property.

For a nullary constructor, `Nullary.Pair` needs just two finite safe segments:
the full question tape to the tagged reply with singleton history, and back.
Quiet extensions, short probes and child resets then give both `WeakTape` and
`OrderedReturns` for all queries. `Nullary.pair` obtains these segments from
`SelfData.Self` at arity zero. `Mixed.separates` verifies them directly on
the same marks for which no deterministic `TapeFlow.Flow` exists. Only the
two segments use a finite step budget; the conclusions have no such bound.

### From source ranks to WeakTape for Boolean data

[TapeEnv.lean](Formalization/TapeEnv.lean) proves `checkedWeak` for any
`TableOK` table over `bits` (one family, two nullary constructors), any
library, a checked closed data expression and any successful compilation.
`admittedWeak` packages this for `Admits`. No evaluation, successful history,
or reference-call premise is required. `RankedCode` records domain ranks for
source lambdas and lets, argument thresholds, result thresholds for matches,
and zero marks for generated Scott binders. No source rules change.

`Route` works on the history-free machine in both directions. Each edge
protects a rank floor at duplicated local crossings and checks all internal
tickets when the ambient suffix is bounded by that floor. `Call.fetch` first
extends the reversed function route by the fresh ticket at the function's
rank, then lowers the floor to the parameter rank. Reversing this order would
lose the justification for transporting tickets across computed calls.

`Real` recurses on ranked types. A function provides its computed lambda and
captured log, and interprets the body for every supplying call and every
requested argument ticket. `Env` factors each lexical lookup into a saved
prefix and the binder's captured log. A Boolean provides an actual tagged
exchange; `select` uses the result-to-scrutinee bound at each use, without
assigning the shared data a fixed result type. `fundamental` constructs this
interpretation by induction on compilation fuel, including imported bodies.

`Route.predict` transfers safety to every checked prefix, even if the next
history check fails. Padding and quiet suffixes cover short probes and all
child resets. This proves `WeakTape`, not `OrderedReturns`.

### Recursive data and all-query tape bounds

[TapeData.lean](Formalization/TapeData.lean) separates negative function
inputs from positive codomains and fields. Only inputs require recursive
interpretation at a strictly smaller rank. The inductive `Layer` handles
positive occurrences at the same rank; `Layer.change` and `shift` transport
them along the weak storage bound. No unfolding depth or acyclic layout
assumption is needed. A constructor supplies a route and, for each requesting
ticket, a realization at the corresponding delayed argument. `view` exposes
the reply and field routes at the computed scrutinee. `View.bind` routes a
pattern lookup through the saved key. `View.openBranch` enters the selected
handler, whose route can be lowered to the match result rank.

[TapeSource.lean](Formalization/TapeSource.lean) proves `TapeData.fundamental`
from `TableOK`, `Checks` and successful compilation, including imports and
function-valued fields. `RankedCode` and `RankedChild` record the syntactic
marking of the same code used by the interpretation, including zero-ranked
generated slots and the actual field ranks of handler binders.

[TapeTree.lean](Formalization/TapeTree.lean) separates the input prefix of a
query from the prefix of the returned head ticket. For example, in a function
returning an outer parameter the reply travels back through the outer binder,
not necessarily the last lambda entered. `externalBinding` reverses the route
to that binder with the occurrence ticket. The domain rank bounds the ticket,
so the route must retain its rank until this reversal. A `Neutral` records
such a head and its queryable arguments. `Neutral.applySpine` preserves old
children and redirects new ones to the supplied arguments. When matching an
external scrutinee those arguments are handlers: `readPatterns` introduces
their parameters externally using the storage bound, and the elimination
bound permits reading the branch result. No synthetic caller is required.

[TapeRead.lean](Formalization/TapeRead.lean) proves `TapeData.checkedWeak`
for any checked result type and `admittedWeak` from admission and successful
compilation alone. `Layer.read` derives the exchange tree internally. Quiet
suffixes either complete an exchange (possibly after padding), select a child,
or stop at a lambda with an outside pointer. Even resets beyond the actual
arity are covered. No evaluation, first-order output condition or successful
history check is assumed. This does not establish `OrderedReturns` or extend
compilation to recursive definitions.

### Ordered returns from source ranks

`StackRoute.admittedOrdered` takes only
admission and successful compilation. A first failed return would identify a
duplicated binder at positive argument depth. Fix that binder and project the
history onto its occurrences. `StackRoute.ordered` excludes the conflict using
query plans carrying this projected stack through replies and child resets.
It does not require suspended competitors to be absent.

Above the binder rank, routes preserve the projected stack and work on any
initial stack. At equal rank a forward route can replay with a different
stack, but its reverse need not. Ordinary parameter lookup reverses a call
strictly above the parameter rank. In contrast, dispatch runs the scrutinee,
answers and retraces the actual route, restoring the branch's initial stack.
Pattern lookup then pushes the new occurrence and replays the scrutinee
**forward**, lowering the route to the field rank before replay so that the
result agrees at the rank required by the stored field. The elimination bound
allows dispatch to be used at the result rank.

`StackRoute.correct` discharges `Recursive.correct` for all finite source
observations of successfully compiled admitted programs.

### Remaining phases

**Phase II** studies semantic correctness for
finite constructor results, first without recursive definitions, then for
terminating recursive executions. **Phase III** designs the interface calculus
for symbolic types, data slots, imports and sharing certificates. **Phase IV**
addresses modular inference and linking. Separate compilation remains a design
constraint throughout. The following are technical obligations, not phase order:

1. **Rank constraint projection (proved).** Eliminate internal ranks exactly. For example,
    $a>x$, $x\ge y$, $y>b$, $y\ge c$ project to $a\ge b+2$ and $a\ge c+1$.
    Retain bounds against zero and reject inconsistent internal cycles even if
    no public variable reaches them.
2. **Modular rank inference.** Prove that using a fresh scheme is equivalent to
    checking a fresh copy of a simply typed body, including its imports.
3. **Opaque implementation sharing.** Justify linking compatible instances to
    one physical graph without reopening it.
4. **Affine composition.** Relate root runs before and after inlining a closed
    affine definition, accounting for label renaming, then use `Simulated.readsBack`.
5. **Top-level polymorphism.** Extend schemes to symbolic type parameters and
    prove instantiation respects equality of entire ranked types.
6. **Algebraic data and recursion.** Extend the proved finite-observation
    correctness result to monomorphic recursive groups. Relate a pointer
    machine with primitive constructors and cases to the translation, especially
    the LIFO obligation for temporary branch and field exits under weak storage bounds.