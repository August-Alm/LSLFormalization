# The ranked source language

This is a named presentation of [Source.lean](Formalization/Source.lean).
Programs specify ordinary types. Admission asks whether there **exists** a
consistent choice of ranked types and a finite table of data layouts. The
rules specify what counts as a certificate, not a rank inference algorithm.
The concrete notation below is a convention for the core, not a parser.

## A program

```fsharp
type list<'a> =
  | Nil
  | Cons of 'a * list<'a>

type bit =
  | Off
  | On

def id<'a> : 'a -> 'a =
  fun (x : 'a) -> x

def last_or_off : list<bit> -> bit =
  fun (xs : list<bit>) ->
    match xs : bit with
    | Nil -> Off
    | Cons(head, tail) ->
      match tail : bit with
      | Nil -> head
      | Cons(next, rest) -> last_or_off tail

def main : bit =
  let bits : list<bit> = Cons<bit>(Off, Cons<bit>(On, Nil<bit>))
  id<bit> (last_or_off bits)
```

Here `: bit` on a match annotates its **result**. Give `bit` and `list<bit>`
rank zero. All stored fields have rank zero, both matches return rank zero,
and the two instantiated functions can have rank one. No argument or field
hides a rank-zero variable at threshold zero. The observation is `On`.

## Concrete syntax

Term, member and type names use `snake_case`; type parameters start with an
apostrophe. Constructor tags start with an uppercase letter. Use `family.Tag`
to disambiguate tags. A block begins on a more deeply indented line, siblings
align, and a dedent ends the block. A single expression can follow `=` or `->`
on the same line. Parentheses group expressions and types.

```text
program     ::= data_decl* group* 'def' 'main' ':' type '=' expr
data_decl   ::= 'type' name params? '=' block of alternatives
alternative ::= '|' Tag [ 'of' type ( '*' type )* ]
params      ::= '<' parameter ( ',' parameter )* '>'
args        ::= '<' type ( ',' type )* '>'
type        ::= 'base' | parameter | name args? | type '->' type | '(' type ')'
group       ::= 'def' name params? ':' type '=' expr
                ( 'and' name ':' type '=' expr )*
expr        ::= name | name args | '(' expr ')' | expr expr
              | 'fun' '(' name ':' type ')' '->' expr
              | 'let' name ':' type '=' expr newline expr
              | Tag args? [ '(' expr ( ',' expr )* ')' ]
              | 'match' expr ':' type 'with' block of arms
arm         ::= '|' Tag [ '(' name ( ',' name )* ')' ] '->' expr
```

Arrows associate right; application associates left and binds more tightly
than `fun`, `let` and `match`. A `let` continues at the indentation of its
`let` keyword. It is nonrecursive. `*` separates constructor fields, not a
product type. Constructors take exactly their fields, not curried arguments.
Each match names one family and has one flat arm per constructor in declaration
order, with one binder per field. There are no guards, defaults or nested
patterns. For an empty family the arm list is empty; the family must then be
specified explicitly, written `match[family] e : t with`. The bracketed family
can also be given when tags alone are ambiguous. Empty declaration and group
lists in the core are finite lists; an empty set of alternatives has no tags.

The data declarations form one indexed collection, allowing mutual references.
`base` is a distinguished abstract type with no built-in literals or operations.
`main` designates the separate entry expression and result type, not another
recursive group. Each preceding `def` starts a potentially recursive group;
`and` continues it, sharing the first member's entire parameter vector.

* Resolve lexical names to de Bruijn indices, nearest binder first. Pattern
  fields enter in written order, so the last has index zero. Hiding never
  changes indices or causes fallback to an older binding of the same name.
* Resolve a same-group member to `recur(j)` with **no** new type arguments.
  Other top-level references are `ref(g,j,args)` into older groups, numbered
  newest first relative to the caller. Main sees all groups. Type parameters
  have separate indices in declaration order. Omit angle brackets only for
  empty vectors. Neither local bindings nor function arguments are generalized.
* Resolve each data name and constructor to a family and a tag position. The
  type arguments on a constructor instantiate the family. The `match` node
  stores the family, scrutinee, result annotation and ordered branch bodies.

## Ranked types

Write $\Delta$ for the declarations. A declaration $\Delta_f=(k,\bar C)$
has arity $k$ and a vector of field-type vectors, one $C_j$ for each tag.
Bars denote ordered vectors; indices are zero-based. A lookup premise fails
for an out-of-range index. Lowercase $a,b$ denote annotations, uppercase
$A,B$ ranked types. All numeric ranks and slack values are natural numbers.

$$
\begin{aligned}
a &::= \mathsf{base}\mid \alpha_i\mid a\to b\mid f\langle\bar a\rangle \\
A &::= \mathsf{base}_r\mid A\xrightarrow{s} B\mid D_i \\
T_i &= (f,\bar P,r,\bar F)
\end{aligned}
$$

The finite table $T$ gives slot $D_i$ its family, ranked parameters, rank
and ranked constructor rows. Validity $V_T(A)$ holds for every ranked base,
for an arrow exactly when both parts are valid, and for $D_i$ exactly when
$i<|T|$. In particular, validity does not unfold a recursive field.

$$
\rho(\mathsf{base}_r)=r,\qquad
\rho(A\xrightarrow{s}B)=\max(\rho(A)+1,\rho(B))+s,\qquad
\rho(D_i)=T_i.\mathit{rank}.
$$

An arrow strictly outranks its domain and weakly outranks its codomain.
Slack permits any larger rank. Types must still agree structurally, including
slack and slot identity: equal ranks do not give a coercion.

### Fitting annotations

$T;P\vdash a\sim A$ instantiates an annotation under ranked parameters $P$.
Use the same notation on vectors for equal lengths and pointwise fitting,
including the empty vectors. In the rules below abbreviate $T;P\vdash$ by
$\vdash_P$ when the table is fixed.

$$
\frac{}{\vdash_P \mathsf{base}\sim\mathsf{base}_r}\;\text{Base}
\qquad
\frac{P_i=A}{\vdash_P \alpha_i\sim A}\;\text{Param}
$$

$$
\frac{\vdash_P a\sim A\qquad \vdash_P b\sim B}
     {\vdash_P (a\to b)\sim(A\xrightarrow{s}B)}\;\text{Arrow}
\qquad
\frac{T_i=(f,Q,r,\bar F)\qquad \vdash_P\bar a\sim Q}
     {\vdash_P f\langle\bar a\rangle\sim D_i}\;\text{Data}
$$

For every slot the declaration, parameters, rows and storage bound must agree:

$$
\frac{\Delta_f=(k,\bar C)\quad |Q|=k\quad \forall A\in Q.\ V_T(A)
      \quad |\bar C|=|\bar F|\quad
      \forall j.\ (\vdash_Q C_j\sim F_j)\quad
      \forall j, A\in F_j.\ \rho(A)\le r}
     {\Delta;T\vdash(f,Q,r,\bar F)\ \mathrm{ok}}\;\text{Layout}
$$

$$
\frac{\forall i<|T|.\ \Delta;T\vdash T_i\ \mathrm{ok}}
     {\Delta\vdash T\ \mathrm{ok}}\;\text{Table}
$$

Only stored fields incur the storage inequality, not phantom parameters.
A field may point back to the same slot or to another family. The table need
not have one canonical slot per unranked type or enumerate all possible uses.

## Expression judgments

Fix a scope $S=(T,P,R,I)$: table, ranked parameters, current recursive
interface and imported exports. Write $\Gamma\vdash_m e:A$ for
$S;\Gamma\vdash_m e:A$ within this scope. The mode $m$ is $G$ (outer,
`false`) or $L$ (local, `true`). It controls the zone assigned to new lambda
and let binders. A context entry is $x:A^z$ with zone $G$, $L$ or $H$
(hidden). Contexts below grow to the right; Lean stores the reverse order.

Write $\Gamma\downarrow A$ for the pointwise restriction

$$
(x:B^z)\downarrow A=
\begin{cases}
x:B^H & z=L\ \text{and}\ \rho(B)<\rho(A),\\
x:B^z & \text{otherwise}.
\end{cases}
$$

Equality of ranks preserves visibility. Globals are exempt and hidden entries
stay hidden. Each restriction applies only to the indicated subderivation.

$$
\frac{\Gamma(x)=A^z\qquad z\ne H}{\Gamma\vdash_m x:A}\;\text{Var}
\qquad
\frac{R_j=A}{\Gamma\vdash_m \mathsf{recur}(j):A}\;\text{Rec}
$$

$$
\frac{\vdash_P\bar a\sim Q\qquad I(g,j,Q,A)}
     {\Gamma\vdash_m \mathsf{ref}(g,j,\bar a):A}\;\text{Import}
$$

$$
\frac{\vdash_P a\sim A\qquad \Gamma,x:A^m\vdash_m e:B}
     {\Gamma\vdash_m \mathsf{fun}\ (x:a)\to e:A\xrightarrow{s}B}\;\text{Lam}
$$

$$
\frac{\Gamma\vdash_m e:A\xrightarrow{s}B\qquad \Gamma\downarrow A\vdash_L u:A}
     {\Gamma\vdash_m e\ u:B}\;\text{App}
$$

$$
\frac{\vdash_P a\sim A\qquad \Gamma\downarrow A\vdash_L u:A\qquad
      \Gamma,x:A^m\vdash_m e:B}
     {\Gamma\vdash_m \mathsf{let}\ x:a=u\ \mathsf{in}\ e:B}\;\text{Let}
$$

Here `in` denotes the continuation line. The function position and the let
body keep the ambient mode. The argument and bound value switch to local mode.

### Data and matching

The field judgment checks each expression separately against the **same**
outer context restricted at that field's own rank. The indexed premises
below range over exactly the indicated vectors; a zero-length row is vacuous.

$$
\frac{|\bar e|=|F|\qquad \forall h<|F|.\ \Gamma\downarrow F_h\vdash_L e_h:F_h}
     {\Gamma\vdash_{\mathrm{fields}}\bar e:F}\;\text{Fields}
$$

$$
\frac{T_i=(f,Q,r,\bar F)\quad \vdash_P\bar a\sim Q\quad \bar F[j]=F\quad
      \Gamma\vdash_{\mathrm{fields}}\bar e:F}
     {\Gamma\vdash_m K_{f,j}\langle\bar a\rangle(\bar e):D_i}\;\text{Con}
$$

For arm $j$, write $X_j$ for the pattern variables paired in order with
$F_j$, all local. First restrict the outer context by the result type, **then**
introduce the pattern fields. This does not hide a newly introduced field.

$$
\frac{|\bar b|=|\bar F|\quad \forall j<|\bar F|.\quad
      |X_j|=|F_j|\ \land\ ((\Gamma\downarrow B),X_j\vdash_L b_j:B)}
     {\Gamma\vdash_{\mathrm{arms}}\bar b:\bar F\Rightarrow B}\;\text{Arms}
$$

$$
\frac{\Gamma\vdash_m e:D_i\quad T_i=(f,Q,r,\bar F)\quad \vdash_P b\sim B\quad
      \Gamma\vdash_{\mathrm{arms}}\bar b:\bar F\Rightarrow B\quad \rho(B)\le r}
     {\Gamma\vdash_m \mathsf{match}_f\ e:b\ \mathsf{with}\ \bar b:B}\;\text{Match}
$$

The scrutinee keeps the ambient context and mode. The result bound is separate
from the visibility check: even closed arms cannot return a type that outranks
the scrutinee.

For example, with `bit` as above, this group has no instance:

```fsharp
def impossible<'a> : 'a -> ('a -> 'a) =
  fun (x : 'a) ->
    let constant : 'a -> 'a = fun (y : 'a) -> x
    constant
```

Every occurrence of `'a` fits the same $A$. The body of a definition is local,
so `x` is local. The let value has type $B=A\xrightarrow{s}A$ and requires
$\rho(A)\ge\rho(B)$ to see `x`, whereas $\rho(B)\ge\rho(A)+1$. No choice
of slack repairs this. In contrast, `fun (x : 'a) -> fun (y : 'a) -> x`
checks at the same signature: the inner lambda is not a let value.

## Groups and admission

Let $G$ now denote a group of arity $k$ with members $(a_j,e_j)$, and let
$R$ be the proposed vector of member types. In this section the mode symbols
in judgments retain their previous meaning. A group instance checks **all**
members at once under one parameter vector and one recursive interface.

$$
\frac{|P|=k\quad \forall A\in P.\ V_T(A)\quad |R|=|G.\mathrm{members}|\quad
      \forall j<|R|.\ \big((\vdash_P a_j\sim R_j)\land
      ((T,P,R,I);\varnothing\vdash_L e_j:R_j)\big)}
     {T;I\vdash G[P]:R}\;\text{Instance}
$$

Write $E_T(\mathcal L)$ for the export relation of a newest-first library.
There are no exports from the empty library. For a head group and older tail:

$$
\frac{T;E_T(\mathcal L)\vdash G[P]:R\qquad R_j=A}
     {E_T(G::\mathcal L)(0,j,P,A)}\;\text{Here}
\qquad
\frac{E_T(\mathcal L)(g,j,P,A)}
     {E_T(G::\mathcal L)(g+1,j,P,A)}\;\text{Older}
$$

Different imports may choose different instances. Recursion within an instance
is monomorphic, including calls between members. This is explicit rank-1
top-level polymorphism, distinct from the numerical ranks used for visibility.

$$
\frac{\Delta\vdash T\ \mathrm{ok}\qquad T;[]\vdash a\sim A\qquad
      (T,[],[],E_T(\mathcal L));\varnothing\vdash_G e:A}
     {\Delta;\mathcal L\vdash \mathsf{main}:a=e\ \mathrm{admitted}}\;\text{Program}
$$

The table and ranked result are existential. Only instances demanded by the
typing derivation must exist. A reference in an unselected arm still needs a
typing derivation; an entirely unreferenced group need not have an instance.

## Evaluation and observation

[SourceEval.lean](Formalization/SourceEval.lean) evaluates by name. A thunk
stores an expression, its lexical environment and its owning group (or main).
Variables force thunks. A lambda captures its environment. Application forces
the function and binds the unevaluated argument from the caller; `let` delays
its value similarly. Constructors delay all fields. A match forces just the
scrutinee head, checks its family and evaluates the selected arm with the
field thunks. Top-level calls enter the selected body with an empty lexical
environment. A recursive reference stays in the current group; an ordinary
reference skips that group and looks among its predecessors.

An observation recursively forces **every** field of the returned constructor
to a finite constructor tree. A function may be used internally, including in
a field, but is not itself an observable tree. Evaluation succeeds when some
finite derivation-depth fuel suffices. Admission alone implies neither
termination nor existence of such a tree. The [completeness theorem](README.md#demand-driven-completeness)
applies when both admission and a finite observation are given.