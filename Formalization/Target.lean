namespace LSL

inductive Ty where
  | base (rank : Nat)
  | arrow (dom cod : Ty) (extra : Nat)
  deriving DecidableEq, Repr

namespace Ty

abbrev o := base 0

end Ty

/-- The extra rank belongs to the lambda's arrow, not to its parameter. -/
structure Ann where
  dom : Ty
  extra : Nat := 0
  deriving DecidableEq, Repr

instance : Coe Ty Ann := ⟨fun dom => { dom }⟩

abbrev Ann.o : Ann := Ty.o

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

inductive Zone where
  | glob
  | loc
  | hid
  deriving DecidableEq, Repr

/-- The zone of a variable bound at a place that is (`true`) or is not (`false`) inside an argument. -/
def zoneOf (inArg : Bool) : Zone := if inArg then .loc else .glob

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

end LSL
