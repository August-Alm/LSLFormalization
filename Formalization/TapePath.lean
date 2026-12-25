import Formalization.Formation

namespace LSL.Source.Scott.TapePath

variable {term : Term} {state next : PState}

variable {exit : Exit}

namespace Calls

def Floor (term : Term) (mark : Mark) (rank : Nat) (state : PState) :=
  ∀ target occ items, Boundary term state target occ items → 0 < argDepth target →
    (∃ other, binderOf term other = some target ∧ other ≠ occ) → rank ≤ (mark.binding target).1

end Calls

open TapeBound Environment QueryPrefix

namespace Nullary

variable {mark : Mark} {head : Addr} {level tag later : Nat}

theorem quietBound {tail} (quiet : Quiet tail) : TapeBound.Bounded term mark level tail := by
  intro ticket mem addr hit
  rw [quiet _ mem, binderOf_outside] at hit; contradiction

theorem quietCut {front tail base ticket count} (quiet : Quiet tail)
    (eq : front ++ tail = base ++ Item.p ticket :: List.replicate count .q)
    (ends : (∀ ptr, Item.p ptr ∉ front) ∨ ∃ left ptr, front = left ++ [.p ptr]) (index num : Nat) :
    ∃ rest, (base ++ .p ticket :: (List.replicate index .q ++ [.p .outside])) ++ List.replicate num .q =
      front ++ rest ∧ Quiet rest := by
  have part : ∃ mid, base ++ [.p ticket] = front ++ mid ∧ Quiet mid := by
    have split : front ++ tail = (base ++ [.p ticket]) ++ List.replicate count .q := by simpa using eq
    rcases List.append_eq_append_iff.mp split with ⟨mid, left, right⟩ | ⟨mid, left, right⟩
    · refine ⟨mid, left, ?_⟩
      intro item mem
      apply quiet
      rw [right, tapeExits_append]; simp [mem]
    · rcases ends with none | ⟨pre, ptr, endEq⟩
      · exact (none ticket (by rw [left]; simp)).elim
      cases rev : mid.reverse with
      | nil =>
        have empty : mid = [] := by simpa using congrArg List.reverse rev
        exact ⟨[], by simp [left, empty], by simp [Quiet, tapeExits]⟩
      | cons item rest =>
        have same := congrArg List.reverse (left.symm.trans endEq)
        simp [rev] at same
        have mem : item ∈ List.replicate count Item.q := by
          rw [right]; exact List.mem_append_left _ (List.mem_reverse.mp (by rw [rev]; simp))
        have q := (List.mem_replicate.mp mem).2
        simp [q] at same
  obtain ⟨mid, good⟩ := part
  refine ⟨mid ++ (List.replicate index .q ++ [.p .outside]) ++ List.replicate num .q, ?_, ?_⟩
  · have joined := congrArg (fun items : List Item => items ++ (List.replicate index .q ++
      [Item.p .outside]) ++ List.replicate num .q) good.1
    simpa [List.append_assoc] using joined
  · intro item mem
    simp [tapeExits_append, tapeExits_replicate, tapeExits] at mem
    exact mem.elim id (good.2 _)

theorem plus (left right : Nat) : List.replicate (left + right) Item.q =
    List.replicate left .q ++ List.replicate right .q := by
  induction left with
  | zero => simp
  | succ num ih => rw [Nat.succ_add, List.replicate_succ, ih, List.replicate_succ, List.cons_append]

theorem pad (run : PReach term state next) (tail : List Item) :
    PReach term (state.extend tail) (next.extend tail) := by
  induction run with
  | refl => exact .refl
  | head move _ ih => exact .head (pstep_extend move tail) ih

end Nullary

end LSL.Source.Scott.TapePath
