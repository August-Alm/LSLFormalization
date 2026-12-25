import Formalization.Transit

namespace LSL

structure QState where
  pos : Pos
  tape : List Item
  log : List Exit

inductive QResult where
  | next (s : QState)
  | done (tape : List Item)
  | stuck

def qstep (t : Term) (s : QState) : QResult :=
  match s.pos with
  | .down a =>
    match t.sub a with
    | some (.app _ _) => .next ⟨.down (.fn :: a), .q :: s.tape, s.log⟩
    | some (.lam _ _) =>
      match s.tape with
      | .q :: T => .next ⟨.down (.body :: a), T, s.log⟩
      | .p e :: T =>
        if binderOf t e.occ = some a then .next ⟨.up e.occ, T, e.saved ++ s.log⟩ else .stuck
      | [] => .stuck
    | some (.var i _) =>
      match binder a i with
      | .inr b =>
        .next ⟨.up b, .p ⟨a, s.log.take (argDepth a - argDepth b)⟩ :: s.tape,
          s.log.drop (argDepth a - argDepth b)⟩
      | .inl _ => .stuck
    | none => .stuck
  | .up [] => .done s.tape
  | .up (.body :: a) => .next ⟨.up a, .q :: s.tape, s.log⟩
  | .up (.fn :: a) =>
    match s.tape with
    | .p e :: T => .next ⟨.down (.arg :: a), T, e :: s.log⟩
    | .q :: T => .next ⟨.up a, T, s.log⟩
    | [] => .stuck
  | .up (.arg :: a) =>
    match s.log with
    | e :: L => .next ⟨.down (.fn :: a), .p e :: s.tape, L⟩
    | [] => .stuck

/-- `none`: out of steps; `some none`: stuck. -/
def qeval : Nat → Term → QState → Option (Option (List Item))
  | 0, _, _ => none
  | n + 1, t, s =>
    match qstep t s with
    | .next s' => qeval n t s'
    | .done T => some (some T)
    | .stuck => some none

/-- The machine reaches the root with the tape `S`. -/
def QOut (t : Term) (s : QState) (S : List Item) : Prop :=
  ∃ k, qeval k t s = some (some S)

def PState.forget (s : PState) : QState := ⟨s.pos, s.tape, s.log⟩

/-- Unless a return is out of order, the machine with the history does the same. -/
def Matches : PResult → QResult → Prop
  | .next s, .next s' => s.forget = s'
  | .done T _, .done T' => T = T'
  | .stuck, .stuck => True
  | .parted, _ => True
  | _, _ => False

theorem pstep_forget (t : Term) (s : PState) : Matches (pstep t s) (qstep t s.forget) := by
  obtain ⟨pos, tape, log, hist⟩ := s
  cases pos with
  | down a =>
    cases hsub : t.sub a with
    | none => simp [pstep, qstep, PState.forget, hsub, Matches]
    | some u =>
      cases u with
      | var i π => cases hb : binder a i <;> simp [pstep, qstep, PState.forget, hsub, hb, Matches]
      | lam A body =>
        cases tape with
        | nil => simp [pstep, qstep, PState.forget, hsub, Matches]
        | cons x T =>
          cases x with
          | q => simp [pstep, qstep, PState.forget, hsub, Matches]
          | p e =>
            by_cases hbe : binderOf t e.occ = some a
            · cases hpop : popNewest t a hist with
              | none => simp [pstep, qstep, PState.forget, hsub, hbe, hpop, Matches]
              | some r =>
                obtain ⟨o, H⟩ := r
                by_cases ho : o = e.occ <;>
                  simp [pstep, qstep, PState.forget, hsub, hbe, hpop, ho, Matches]
            · simp [pstep, qstep, PState.forget, hsub, hbe, Matches]
      | app f u => simp [pstep, qstep, PState.forget, hsub, Matches]
  | up a =>
    cases a with
    | nil => simp [pstep, qstep, PState.forget, Matches]
    | cons d a =>
      cases d with
      | body => simp [pstep, qstep, PState.forget, Matches]
      | fn =>
        cases tape with
        | nil => simp [pstep, qstep, PState.forget, Matches]
        | cons x T => cases x <;> simp [pstep, qstep, PState.forget, Matches]
      | arg => cases log <;> simp [pstep, qstep, PState.forget, Matches]

/-- The tape of argument `i` of a head whose exit is `e`, bound by lambda `l` of the point
with tape `V`. -/
def childTape (V : List Item) (l : Nat) (e : Exit) (i : Nat) : List Item :=
  V ++ List.replicate l .q ++ .p e :: (List.replicate i .q ++ [.p .outside])

/-- Contracts the redex at the address given outermost step first. -/
def contractAt : Term → List Dir → Option Term
  | .app (.lam _ b) u, [] => some (subst 0 u b)
  | .lam A b, .body :: r => (contractAt b r).map (.lam A)
  | .app f u, .fn :: r => (contractAt f r).map (.app · u)
  | .app f u, .arg :: r => (contractAt u r).map (.app f ·)
  | _, _ => none

end LSL
