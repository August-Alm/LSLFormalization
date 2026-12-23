/-!
# LSL: the rank-safe simply typed lambda calculus

Terms are de Bruijn terms with a type on every binder. Each variable occurrence also carries
its *sharing path*: the fans that lie between the occurrence and its binder. A plain lambda
term has empty paths everywhere; `share` (in `Sharing.lean`) fills them in.
-/

namespace LSL

inductive Ty where
  | base (rank : Nat)
  | arrow (dom cod : Ty) (extra : Nat)
  deriving DecidableEq, Repr

namespace Ty

/-- The increment above the least admissible arrow rank is independent at each node. -/
def rank : Ty → Nat
  | base n => n
  | arrow a b extra => max (rank a + 1) (rank b) + extra

abbrev o := base 0
abbrev arr (a b : Ty) := arrow a b 0

theorem domain_lt (a b : Ty) (extra : Nat) : a.rank < (arrow a b extra).rank := by
  simp only [rank]; omega

theorem codomain_le (a b : Ty) (extra : Nat) : b.rank ≤ (arrow a b extra).rank := by
  simp only [rank]; omega

theorem realize (a b : Ty) (n : Nat) (ha : a.rank < n) (hb : b.rank ≤ n) :
    ∃ extra, (arrow a b extra).rank = n := by
  exact ⟨n - max (a.rank + 1) b.rank, by simp only [rank]; omega⟩

end Ty

/-- The extra rank belongs to the lambda's arrow, not to its parameter. -/
structure Ann where
  dom : Ty
  extra : Nat := 0
  deriving DecidableEq, Repr

instance : Coe Ty Ann := ⟨fun dom => { dom }⟩
abbrev Ann.o : Ann := Ty.o
abbrev Ann.arr (a b : Ty) : Ann := Ty.arr a b

/-- One of the two auxiliary ports of a fan. -/
inductive Side where
  | p
  | q
  deriving DecidableEq, Repr

abbrev Label := Nat

/-- The fans between a variable occurrence and its binder, nearest the occurrence first. -/
abbrev Path := List (Label × Side)

inductive Term where
  | var (i : Nat) (path : Path)
  | lam (A : Ann) (body : Term)
  | app (fn arg : Term)
  deriving DecidableEq, Repr

/-! ## Simple typing -/

inductive HasType : List Ty → Term → Ty → Prop
  | var {Γ : List Ty} {i : Nat} {π : Path} {A : Ty} :
      Γ[i]? = some A → HasType Γ (.var i π) A
    | lam {Γ : List Ty} {A : Ann} {B : Ty} {t : Term} :
      HasType (A.dom :: Γ) t B → HasType Γ (.lam A t) (.arrow A.dom B A.extra)
    | app {Γ : List Ty} {A B : Ty} {extra : Nat} {t u : Term} :
      HasType Γ t (.arrow A B extra) → HasType Γ u A → HasType Γ (.app t u) B

/-! ## Rank safety

A variable is *local* if its binder lies inside an argument, and *global* otherwise. An
argument of rank `n` may only mention local variables of rank at least `n`; the others are
hidden while the argument is checked.
-/

inductive Zone where
  | glob
  | loc
  | hid
  deriving DecidableEq, Repr

structure Bind where
  ty : Ty
  zone : Zone
  deriving DecidableEq, Repr

/-- Hides the local variables whose rank is below `n`. -/
def hide (n : Nat) (Γ : List Bind) : List Bind :=
  Γ.map fun b => if b.zone = .loc ∧ b.ty.rank < n then { b with zone := .hid } else b

/-- The zone of a variable bound at a place that is (`true`) or is not (`false`) inside an argument. -/
def zoneOf (inArg : Bool) : Zone := if inArg then .loc else .glob

/-- `LS inArg Γ t A`: `t` has ranked type `A` and is rank-safe; `inArg` says whether `t` lies
inside an argument. -/
inductive LS : Bool → List Bind → Term → Ty → Prop
  | var {inArg : Bool} {Γ : List Bind} {i : Nat} {π : Path} {b : Bind} :
      Γ[i]? = some b → b.zone ≠ .hid → LS inArg Γ (.var i π) b.ty
    | lam {inArg : Bool} {Γ : List Bind} {A : Ann} {B : Ty} {t : Term} :
      LS inArg (⟨A.dom, zoneOf inArg⟩ :: Γ) t B → LS inArg Γ (.lam A t) (.arrow A.dom B A.extra)
    | app {inArg : Bool} {Γ : List Bind} {A B : Ty} {t u : Term} {extra : Nat} :
      LS inArg Γ t (.arrow A B extra) → LS true (hide A.rank Γ) u A → LS inArg Γ (.app t u) B

/-- A closed term with a supplied ranking certificate. -/
def RankSafe (t : Term) (A : Ty) : Prop := LS false [] t A

/-- Check a supplied ranking and infer the resulting ranked type. -/
def infer : Bool → List Bind → Term → Option Ty
  | _, Γ, .var i _ =>
    match Γ[i]? with
    | some b => if b.zone = .hid then none else some b.ty
    | none => none
  | inArg, Γ, .lam A t =>
    (infer inArg (⟨A.dom, zoneOf inArg⟩ :: Γ) t).map (fun B => .arrow A.dom B A.extra)
  | inArg, Γ, .app t u =>
    match infer inArg Γ t with
    | some (.arrow A B _) => if infer true (hide A.rank Γ) u = some A then some B else none
    | _ => none

theorem infer_sound : ∀ (t : Term) (inArg : Bool) (Γ : List Bind) (A : Ty),
    infer inArg Γ t = some A → LS inArg Γ t A
  | .var i π, inArg, Γ, A, h => by
    simp only [infer] at h
    split at h
    · rename_i b hb
      split at h
      · cases h
      · cases h
        exact LS.var hb (by assumption)
    · cases h
  | .lam B t, inArg, Γ, A, h => by
    simp only [infer] at h
    cases hC : infer inArg (⟨B.dom, zoneOf inArg⟩ :: Γ) t with
    | none => simp [hC] at h
    | some C =>
      simp [hC] at h
      subst h
      exact LS.lam (infer_sound t _ _ _ hC)
  | .app t u, inArg, Γ, A, h => by
    simp only [infer] at h
    split at h
    · rename_i A' B' extra ht
      split at h
      · rename_i hu
        cases h
        exact LS.app (infer_sound t _ _ _ ht) (infer_sound u _ _ _ hu)
      · cases h
    · cases h

theorem infer_complete {t : Term} {inArg : Bool} {Γ : List Bind} {A : Ty}
    (h : LS inArg Γ t A) : infer inArg Γ t = some A := by
  induction h with
  | var lookup visible => simp [infer, lookup, visible]
  | lam _ ih => simp [infer, ih]
  | app _ _ ihf ihu => simp [infer, ihf, ihu]

/-! ## Beta reduction

Substituting `s` for an occurrence with path `π` puts `π` in front of the path of every free
variable of that copy of `s`: the fans that select the copy now also lie on those variables.
-/

/-- Adds `d` to the variables of `t` that are free above the cutoff `c`. -/
def shift (d : Nat) : Nat → Term → Term
  | c, .var i π => if i < c then .var i π else .var (i + d) π
  | c, .lam A t => .lam A (shift d (c + 1) t)
  | c, .app t u => .app (shift d c t) (shift d c u)

/-- Puts `π` in front of the path of every variable of `t` that is free above the cutoff `c`. -/
def graft (π : Path) : Nat → Term → Term
  | c, .var i ρ => if i < c then .var i ρ else .var i (π ++ ρ)
  | c, .lam A t => .lam A (graft π (c + 1) t)
  | c, .app t u => .app (graft π c t) (graft π c u)

/-- `subst j s t` replaces variable `j` of `t` by `s` and closes the gap. -/
def subst : Nat → Term → Term → Term
  | j, s, .var i π =>
    if i < j then .var i π
    else if i = j then graft π 0 (shift j 0 s)
    else .var (i - 1) π
  | j, s, .lam A t => .lam A (subst (j + 1) s t)
  | j, s, .app t u => .app (subst j s t) (subst j s u)

inductive Step : Term → Term → Prop
  | beta {A : Ann} {t u : Term} : Step (.app (.lam A t) u) (subst 0 u t)
  | lam {A : Ann} {t t' : Term} : Step t t' → Step (.lam A t) (.lam A t')
  | appL {t t' u : Term} : Step t t' → Step (.app t u) (.app t' u)
  | appR {t u u' : Term} : Step u u' → Step (.app t u) (.app t u')

inductive Steps : Term → Term → Prop
  | refl {t : Term} : Steps t t
  | tail {t u v : Term} : Steps t u → Step u v → Steps t v

/-- One leftmost-outermost step, for experiments. -/
def beta? : Term → Option Term
  | .var _ _ => none
  | .lam A t => (beta? t).map (.lam A)
  | .app (.lam _ t) u => some (subst 0 u t)
  | .app t u =>
    match beta? t with
    | some t' => some (.app t' u)
    | none => (beta? u).map (.app t)

end LSL
