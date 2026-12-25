import Formalization.Boundary

namespace LSL

def PState.extend (s : PState) (tail : List Item) : PState := { s with tape := s.tape ++ tail }

theorem pstep_extend {t s next} (step : pstep t s = .next next) (tail : List Item) :
    pstep t (s.extend tail) = .next (next.extend tail) := by
  obtain ⟨pos, tape, log, hist⟩ := s
  cases pos with
  | down a =>
    cases sub : t.sub a with
    | none => simp [pstep, sub] at step
    | some term =>
      cases term with
      | app => simp [pstep, sub] at step; subst next; simp [pstep, PState.extend, sub]
      | var i =>
        cases eq : binder a i <;> simp [pstep, sub, eq] at step
        subst next; simp [pstep, PState.extend, sub, eq]
      | lam =>
        cases tape with
        | nil => simp [pstep, sub] at step
        | cons item rest =>
          cases item with
          | q => simp [pstep, sub] at step; subst next; simp [pstep, PState.extend, sub]
          | p e =>
            simp only [pstep, sub] at step
            split at step <;> try contradiction
            split at step <;> try contradiction
            split at step <;> try contradiction
            cases step
            simp_all [pstep, PState.extend]
  | up a =>
    cases a with
    | nil => cases step
    | cons dir a =>
      cases dir with
      | body => simp [pstep] at step; subst next; rfl
      | fn =>
        cases tape with
        | nil => cases step
        | cons item rest => cases item <;> simp [pstep] at step <;> subst next <;> rfl
      | arg =>
        cases log with
        | nil => cases step
        | cons => simp [pstep] at step; subst next; rfl

def Finishes (t : Term) (s : PState) (result : PResult) : Prop :=
  ∃ last, PReach t s last ∧ pstep t last = result

theorem Finishes.extend {t s out hist} (run : Finishes t s (.done out hist)) (tail : List Item) :
    Finishes t (s.extend tail) (.done (out ++ tail) hist) := by
  obtain ⟨last, reach, done⟩ := run
  refine ⟨last.extend tail, ?_, ?_⟩
  · clear done
    induction reach with
    | refl => exact .refl
    | head step _ ih => exact .head (pstep_extend step tail) ih
  · obtain ⟨pos, tape, log, h⟩ := last
    obtain ⟨rfl, rfl, rfl⟩ := pstep_done done
    rfl

namespace QueryPrefix

def Quiet (tape : List Item) := ∀ e ∈ tapeExits tape, e = Exit.outside

def Start (tape : List Item) (hist : List Addr) : PState := ⟨.down [], tape, [], hist⟩

end QueryPrefix

end LSL
