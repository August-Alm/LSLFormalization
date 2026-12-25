import Formalization.TapeEnv

namespace LSL.Source.Scott.TapeData

open TapeEnv QueryPrefix

def qs (num : Nat) := List.replicate num Item.q

def Request (base : List Item) (index : Nat) := base ++ (qs index ++ [.p .outside])

def Blocked (term : Term) (mark : Mark) (front : List Item) (count : Nat) :=
  ∀ index, index < count → ∀ tail, Quiet tail →
    Predict term mark [] (down [] [] (front ++ (qs index ++ .p .outside :: tail)))

inductive Tree (term : Term) (mark : Mark) : List Item → Prop where
  | head {front base : List Item} {count arity : Nat} {ticket : Exit} :
      Blocked term mark front count →
      Route term mark 0 (down [] [] (front ++ qs count)) (up [] [] ((base ++ [.p ticket]) ++ qs arity)) →
      (∀ index, index < arity → Tree term mark (Request (base ++ [.p ticket]) index)) →
      Tree term mark front

def Reads (term : Term) (mark : Mark) (level : Nat) (root : Addr) (log : List Exit) :=
  ∀ front, Route term mark level (down [] [] front) (down root log) → Tree term mark front

inductive Neutral (term : Term) (mark : Mark) (level : Nat) (root : Addr) (log : List Exit) : Prop where
  | head {base : List Item} {ticket : Exit} {arity : Nat} :
      Route term mark level (down root log) (up [] [] ((base ++ [.p ticket]) ++ qs arity)) →
      (∀ index, index < arity → Tree term mark (Request (base ++ [.p ticket]) index)) →
      Neutral term mark level root log

variable {term : Term} {mark : Mark} {level : Nat} {root addr : Addr} {log env : List Exit}

theorem Neutral.prepend (value : Neutral term mark level addr env)
    (path : Route term mark level (down root log) (down addr env)) : Neutral term mark level root log := by
  cases value with | head route children => exact .head (path.join route) children

theorem Neutral.read (value : Neutral term mark level root log) : Reads term mark level root log := by
  intro front path
  cases value with
  | head route children =>
    refine .head (count := 0) (by intro index lt; omega) ?_ children
    simpa [qs] using (path.join route).lowerTo (Nat.zero_le _)

theorem stopOutside {ann body tail} (node : term.sub root = some (.lam ann body)) :
    Predict term mark [] (down root log (.p .outside :: tail)) := by
  rintro ⟨pos, items, saved, hist⟩ eq final run
  simp [PState.forget, down] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  cases run with
  | head move => simp [pstep, node, binderOf_outside] at move
  | refl =>
    constructor
    · intro _ _ _ event; cases event with
      | leave use _ => simp [node] at use
      | enter hit => simp [binderOf_outside] at hit
    · simp [pstep, node, binderOf_outside]

theorem readLambda {ann body} (node : term.sub root = some (.lam ann body))
    (next : ∀ front, Route term mark level (down [] [] front) (down root log) →
      Tree term mark (front ++ [.q])) : Reads term mark level root log := by
  intro front path
  cases next front path with
  | @head _ base count arity ticket blocked route children =>
    refine .head (count := count + 1) ?_ ?_ children
    · intro index lt tail quiet
      cases index with
      | zero =>
        have ok : Quiet (.p .outside :: tail) := by
          intro exit mem; simp [tapeExits] at mem; exact mem.elim (quiet exit) id
        exact (path.extend _ (TapePath.Nullary.quietBound ok)).predict (stopOutside node)
      | succ index => simpa [qs, List.replicate_succ] using blocked index (by omega) tail quiet
    · simpa [qs, List.replicate_succ] using route

end LSL.Source.Scott.TapeData
