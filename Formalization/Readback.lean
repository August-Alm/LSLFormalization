import Formalization.Token

namespace LSL

/-- Pure lambda terms: the results of readback. -/
inductive Tm where
  | var (i : Nat)
  | lam (t : Tm)
  | app (t u : Tm)
  deriving DecidableEq, Repr

namespace Tm

def lams : Nat → Tm → Tm
  | 0, t => t
  | n + 1, t => .lam (lams n t)

def apps (head : Tm) (args : List Tm) : Tm := args.foldl .app head

end Tm

def erase : Term → Tm
  | .var i _ => .var i
  | .lam _ t => .lam (erase t)
  | .app t u => .app (erase t) (erase u)

/-- The number of leading `q`s of a stack, and the rest. -/
def dropQ : List Side → Nat × List Side
  | .q :: r => ((dropQ r).1 + 1, (dropQ r).2)
  | r => (0, r)

/-- Splits `V ++ qˡ ++ [p] ++ qᵐ` into `(V, l, m)`, with `l` as large as possible. -/
def parse (S : List Side) : Option (List Side × Nat × Nat) :=
  match dropQ S.reverse with
  | (m, .p :: r) => some ((dropQ r).2.reverse, (dropQ r).1, m)
  | _ => none

/-- An enclosing point: its address and its number of leading lambdas. -/
structure Frame where
  addr : List Side
  lams : Nat

/-- The de Bruijn index of lambda `l` of the innermost frame with address `V`. -/
def resolve : List Frame → List Side → Nat → Option Nat
  | [], _, _ => none
  | f :: fs, V, l =>
    if f.addr = V then (if l < f.lams then some (f.lams - 1 - l) else none)
    else (resolve fs V l).map (· + f.lams)

/-- The address of argument `i` of a head bound by lambda `l` of the point with address `V`. -/
def childAddr (V : List Side) (l i : Nat) : List Side :=
  V ++ List.replicate l .q ++ [.p] ++ List.replicate i .q ++ [.p]

/-- `Reads t anc D U u`: the point `(D, U)` of `t`, inside the points `anc` (innermost
first), reads back as `u`. -/
inductive Reads (t : Term) : List Frame → Stacks → List Side → Tm → Prop
  | node {anc : List Frame} {D E : Stacks} {U S V : List Side} {n l m x : Nat}
      {args : List Tm} :
      Sem t .root D (U ++ List.replicate n .q) (.root, E, S) →
      (∀ k, k < n → ¬ Defined t .root D (U ++ List.replicate k .q)) →
      parse S = some (V, l, m) →
      resolve (⟨U, n⟩ :: anc) V l = some x →
      args.length = m →
      (∀ (i : Nat) (a : Tm), args[i]? = some a →
        Reads t (⟨U, n⟩ :: anc) E (childAddr V l i) a) →
      Reads t anc D U (Tm.lams n (Tm.apps (.var x) args))

/-- The closed term `t` reads back as `u`. -/
def ReadsBack (t : Term) (u : Tm) : Prop := Reads t [] Stacks.empty [] u

end LSL
