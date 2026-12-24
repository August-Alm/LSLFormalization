import Formalization.Ranking
import Formalization.RankSolver

/-!
# Symbolic types for rank inference

`Shape` has one graph node per type occurrence. Nodes are numbered in preorder.
`Realizes` relates a symbolic type to a concrete ranked type under a valuation.
-/

namespace LSL.Ranks

@[simp] theorem solves_append {left right : List Edge} {val : Val} :
    Solves (left ++ right) val ↔ Solves left val ∧ Solves right val := List.forall_mem_append

@[simp] theorem solves_cons {edge : Edge} {edges : List Edge} {val : Val} :
    Solves (edge :: edges) val ↔ edge.Holds val ∧ Solves edges val := by
  simp [Solves]

@[simp] theorem solves_nil {val : Val} : Solves [] val := by simp [Solves]

def impossible : List Edge := [⟨0, 0, true⟩]

@[simp] theorem not_impossible {val : Val} : ¬ Solves impossible val := by
  simp [impossible, Edge.Holds, Edge.gap]

def Assigned (val : Val) (start : Nat) (values : List Nat) : Prop :=
  ∀ i n, values[i]? = some n → val (start + i) = n

theorem Assigned.split {val start xs ys} (h : Assigned val start (xs ++ ys)) :
    Assigned val start xs ∧ Assigned val (start + xs.length) ys := by
  constructor
  · intro i n hi
    exact h i n (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).choose]; exact hi)
  · intro i n hi
    rw [Nat.add_assoc]
    apply h
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact hi

theorem Assigned.cons {val start n xs} (h : Assigned val start (n :: xs)) :
    val start = n ∧ Assigned val (start + 1) xs := by
  refine ⟨h 0 n rfl, ?_⟩
  intro i value hi
  rw [Nat.add_assoc, Nat.add_comm 1]
  exact h (i + 1) value hi

inductive Shape where
  | base (node : Nat)
  | arrow (node : Nat) (dom cod : Shape)
  deriving Repr

namespace Shape

def root : Shape → Nat
  | .base node | .arrow node .. => node

def slots : Ty → Nat
  | .base _ => 1
  | .arrow dom cod _ => 1 + slots dom + slots cod

def fresh : Ty → Nat → Shape
  | .base _, start => .base start
  | .arrow dom cod _, start =>
    .arrow start (fresh dom (start + 1)) (fresh cod (start + 1 + slots dom))

def values : Ty → List Nat
  | .base n => [n]
  | .arrow dom cod extra => (Ty.arrow dom cod extra).rank :: (values dom ++ values cod)

@[simp] theorem values_length (ty : Ty) : (values ty).length = slots ty := by
  induction ty <;> simp_all [values, slots] <;> omega

def bounds (node : Nat) (dom cod : Shape) : List Edge :=
  [⟨node, dom.root, true⟩, ⟨node, cod.root, false⟩]

def rules : Shape → List Edge
  | .base _ => []
  | .arrow node dom cod => bounds node dom cod ++ dom.rules ++ cod.rules

def link (left right : Nat) : List Edge := [⟨left, right, false⟩, ⟨right, left, false⟩]

def unify : Shape → Shape → List Edge
  | .base x, .base y => link x y
  | .arrow x a b, .arrow y c d => link x y ++ unify a c ++ unify b d
  | _, _ => impossible

def read (val : Val) : Shape → Ty
  | .base node => .base (val node)
  | .arrow node dom cod =>
    .arrow (dom.read val) (cod.read val) (val node - max (val dom.root + 1) (val cod.root))

def Realizes (val : Val) (shape : Shape) (ty : Ty) : Prop :=
  Solves shape.rules val ∧ shape.read val = ty

theorem rank_read {val : Val} {shape : Shape} (valid : Solves shape.rules val) :
    (shape.read val).rank = val shape.root := by
  induction shape with
  | base => rfl
  | arrow node dom cod ihd ihc =>
    simp only [rules, solves_append] at valid
    have boundsOk := valid.1.1
    simp [bounds, Edge.Holds, Edge.gap] at boundsOk
    rw [read, Ty.rank, ihd valid.1.2, ihc valid.2]
    change _ = val node
    omega

theorem Realizes.rank {val shape ty} (h : Realizes val shape ty) : ty.rank = val shape.root :=
  h.2 ▸ rank_read h.1

theorem realize_arrow {val : Val} {node : Nat} {dom cod : Shape} {a b : Ty} {extra : Nat}
    (ha : Realizes val dom a) (hb : Realizes val cod b)
    (eq : val node = (Ty.arrow a b extra).rank) :
    Realizes val (.arrow node dom cod) (.arrow a b extra) := by
  constructor
  · simp only [rules, solves_append]
    refine ⟨⟨?_, ha.1⟩, hb.1⟩
    simp [bounds, Edge.Holds, Edge.gap, eq, ← ha.rank, ← hb.rank, Ty.rank]
    <;> omega
  · simp only [read, ha.2, hb.2, ← ha.rank, ← hb.rank, eq, Ty.rank, Ty.arrow.injEq]
    exact ⟨trivial, trivial, by omega⟩

theorem fresh_realizes {val : Val} (ty : Ty) (start : Nat) (h : Assigned val start (values ty)) :
    Realizes val (fresh ty start) ty := by
  induction ty generalizing start with
  | base n => exact ⟨solves_nil, congrArg Ty.base h.cons.1⟩
  | arrow a b extra iha ihb =>
    obtain ⟨eq, rest⟩ := h.cons
    obtain ⟨left, right⟩ := rest.split
    rw [values_length] at right
    exact realize_arrow (iha _ left) (ihb _ right) eq

@[simp] theorem link_iff {val : Val} {x y : Nat} : Solves (link x y) val ↔ val x = val y := by
  simp [link, Edge.Holds, Edge.gap]
  omega

theorem unify_iff {val : Val} {left right : Shape} (hl : Solves left.rules val)
    (hr : Solves right.rules val) : Solves (unify left right) val ↔ left.read val = right.read val := by
  induction left generalizing right with
  | base x => cases right <;> simp [unify, read]
  | arrow x a b iha ihb =>
    cases right with
    | base => simp [unify, read]
    | arrow y c d =>
      have rl := rank_read hl
      have rr := rank_read hr
      simp only [rules, solves_append] at hl hr
      simp only [unify, solves_append, link_iff, iha hl.1.2 hr.1.2, ihb hl.2 hr.2]
      constructor
      · rintro ⟨⟨eq, ac⟩, bd⟩
        have h1 : val a.root = val c.root := by rw [← rank_read hl.1.2, ac, rank_read hr.1.2]
        have h2 : val b.root = val d.root := by rw [← rank_read hl.2, bd, rank_read hr.2]
        simp only [read, eq, ac, bd, h1, h2]
      · intro eq
        have same := rl.symm.trans ((congrArg Ty.rank eq).trans rr)
        simp only [read, Ty.arrow.injEq] at eq
        exact ⟨⟨same, eq.1⟩, eq.2.1⟩

end Shape
end LSL.Ranks
