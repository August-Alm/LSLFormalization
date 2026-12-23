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

Lean proves the sufficient condition, independently of this graph algorithm. `infer_sound` and `infer_complete` characterize checking a supplied decoration. `Steps.safe` preserves it, and `soundness` proves readback for that decoration. Finally, [soundness_of_ranking](Formalization/Ranking.lean) transfers the result to the original term: only the existence of the decoration matters. Neither necessity nor automatic rank inference is proved.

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

**Case analysis.** In a match on $d:D$ returning $R$, check the scrutinee without an additional capture constraint. Each branch must return the same ranked type $R$. For every local variable $z$ captured from outside a branch, require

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

### What to investigate next

1. **Rank inference.** Implement the constraint graph of part 1 and prove that it produces a certificate exactly when `AdmitsRanking` holds.
2. **Direct Scott ranking.** Apply that theorem to translations admitting a rank-safe simple typing. Use these cases to isolate where the source rules admit more programs.
3. **Rank-safe algebraic data.** Start with a narrower conjecture, following the [evaluation model of Optimal](../Optimal/README.md#L377): if a closed, rank-safe program evaluates to a finite first-order constructor value, the context semantics of its Scott translation reads back as the encoding of that value.

For the third step, investigate a pointer machine with primitive constructor and case transitions and relate its runs to the Scott translation. The central proof obligation is the LIFO argument from part 1: why can the temporary exits used to select a branch and deliver its fields never hide a conflicting exit, even though storage guarantees only a weak decrease?

For reusable definitions, investigate rank polymorphism: infer constraints once and instantiate them at each use, while respecting the rank equalities required by sharing.