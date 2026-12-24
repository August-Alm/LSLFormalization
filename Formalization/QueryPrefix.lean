import Formalization.SourceOrder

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

def PResult.Terminal : PResult → Prop
  | .next _ => False
  | _ => True

theorem Finishes.unique {t s r r'} (first : Finishes t s r) (second : Finishes t s r')
    (left : r.Terminal) (right : r'.Terminal) : r = r' := by
  obtain ⟨a, run, endA⟩ := first
  obtain ⟨b, other, endB⟩ := second
  induction run with
  | refl =>
    cases other with
    | refl => exact endA.symm.trans endB
    | head step => rw [← endA, step] at left; contradiction
  | head step _ ih =>
    cases other with
    | refl => rw [← endB, step] at right; contradiction
    | head next rest => cases step.symm.trans next; exact ih endA rest

def stop (t : Term) : Nat → PState → PResult
  | 0, s => .next s
  | n+1, s => match pstep t s with
    | .next next => stop t n next
    | result => result

theorem stop_sound {t n s r} (eq : stop t n s = r) (terminal : r.Terminal) : Finishes t s r := by
  induction n generalizing s with
  | zero => subst r; contradiction
  | succ n ih =>
    rw [stop] at eq
    cases step : pstep t s <;> rw [step] at eq
    case next =>
      obtain ⟨last, run, done⟩ := ih eq
      exact ⟨last, .head step run, done⟩
    all_goals exact ⟨s, .refl, step.trans eq⟩

namespace QueryPrefix

def Quiet (tape : List Item) := ∀ e ∈ tapeExits tape, e = Exit.outside

private theorem quiet_append {front back} : Quiet (front ++ back) ↔ Quiet front ∧ Quiet back := by
  simp only [Quiet, tapeExits_append, List.mem_append]
  grind

private theorem quiet_questions (n : Nat) : Quiet (List.replicate n .q) := by
  simp [Quiet, tapeExits_replicate]

private theorem quiet_child {W e m} (quiet : Quiet (W ++ .p e :: List.replicate m .q)) (i n : Nat) :
    Quiet ((W ++ .p e :: (List.replicate i .q ++ [.p .outside])) ++ List.replicate n .q) := by
  obtain ⟨left, right⟩ := quiet_append.mp quiet
  refine quiet_append.mpr ⟨quiet_append.mpr ⟨left, ?_⟩, quiet_questions n⟩
  simp [Quiet, tapeExits, tapeExits_replicate, tapeExits_replicate_append] at right ⊢
  exact right

def Start (tape : List Item) (hist : List Addr) : PState := ⟨.down [], tape, [], hist⟩

structure Exchange (t : Term) (arity : Nat) (head : Exit) (history : List Addr) : Prop where
  forward : Finishes t (.first arity) (.done [.p head] history)
  backward : Finishes t (Start [.p head] history) (.done (List.replicate arity .q) [])
  short : ∀ k, k < arity → Finishes t (.first k) .stuck
  outside : ∀ k, k < arity → ∀ tail, Finishes t (Start (List.replicate k .q ++ .p .outside :: tail) []) .stuck

private inductive Shape (head : Exit) (history : List Addr) : List Item → List Addr → Prop where
  | forward {tape} : Quiet tape → Shape head history tape []
  | backward {tail} : Quiet tail → Shape head history (.p head :: tail) history

private theorem Shape.child {head history W e m hist}
    (shape : Shape head history (W ++ .p e :: List.replicate m .q) hist) (i n : Nat) :
    Shape head history ((W ++ .p e :: (List.replicate i .q ++ [.p .outside])) ++ List.replicate n .q) hist := by
  generalize eq : W ++ .p e :: List.replicate m .q = tape at shape
  cases shape with
  | forward quiet => rw [← eq] at quiet; exact .forward (quiet_child quiet i n)
  | backward quiet =>
    cases W with
    | nil =>
      simp at eq
      obtain ⟨rfl, rfl⟩ := eq
      apply Shape.backward
      simp [Quiet, tapeExits_replicate_append, tapeExits, tapeExits_replicate]
    | cons item rest =>
      simp only [List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact .backward (quiet_child quiet i n)

private theorem split_quiet (arity : Nat) (tape : List Item) (quiet : Quiet tape) :
    (∃ tail, tape = List.replicate arity .q ++ tail ∧ Quiet tail) ∨
    ∃ k, k < arity ∧ (tape = List.replicate k .q ∨ ∃ tail, tape = List.replicate k .q ++ .p .outside :: tail) := by
  induction arity generalizing tape with
  | zero => exact .inl ⟨tape, rfl, quiet⟩
  | succ arity ih =>
    cases tape with
    | nil => exact .inr ⟨0, by omega, .inl rfl⟩
    | cons item tape =>
      cases item with
      | p e =>
        have eq := quiet e (by simp [tapeExits])
        subst e
        exact .inr ⟨0, by omega, .inr ⟨tape, rfl⟩⟩
      | q =>
        rcases ih tape quiet with ⟨tail, rfl, ok⟩ | ⟨k, lt, rfl | ⟨tail, rfl⟩⟩
        · exact .inl ⟨tail, by simp [List.replicate_succ], ok⟩
        · exact .inr ⟨k+1, by omega, .inl (by simp [List.replicate_succ])⟩
        · exact .inr ⟨k+1, by omega, .inr ⟨tail, by simp [List.replicate_succ]⟩⟩

private theorem Exchange.finish {t arity head history tape hist} (cert : Exchange t arity head history)
    (shape : Shape head history tape hist) :
    Finishes t (Start tape hist) .stuck ∨
    ∃ out next, Finishes t (Start tape hist) (.done out next) ∧ Shape head history out next := by
  cases shape with
  | backward quiet =>
    exact .inr ⟨_, _, cert.backward.extend _, .forward (quiet_append.mpr ⟨quiet_questions _, quiet⟩)⟩
  | forward quiet =>
    rcases split_quiet arity tape quiet with ⟨tail, rfl, ok⟩ | ⟨k, lt, rfl | ⟨tail, rfl⟩⟩
    · exact .inr ⟨_, _, cert.forward.extend tail, .backward ok⟩
    · exact .inl (cert.short k lt)
    · exact .inl (cert.outside k lt tail)

theorem Exchange.ordered {t arity head history} (cert : Exchange t arity head history) : OrderedReturns t := by
  have points {U H} (point : OutputPoint t U H) (n : Nat) : Shape head history (U ++ List.replicate n .q) H := by
    induction point generalizing n with
    | root => exact .forward (quiet_questions n)
    | @arg U H j state W e m i H' _ run done _ ih =>
      have actual : Finishes t (Start (U ++ List.replicate j .q) H) (.done (W ++ .p e :: List.replicate m .q) H') :=
        ⟨state, run, done⟩
      rcases cert.finish (ih j) with stuck | ⟨out, next, complete, shape⟩
      · cases stuck.unique actual trivial trivial
      · cases actual.unique complete trivial trivial
        exact shape.child i n
  intro U H point n state run bad
  have fail : Finishes t (Start (U ++ List.replicate n .q) H) .parted := ⟨state, run, bad⟩
  rcases cert.finish (points point n) with stuck | ⟨_, _, complete, _⟩
  · cases fail.unique stuck trivial trivial
  · cases fail.unique complete trivial trivial

theorem short_lambda {t k steps last a ann body}
    (run : stop t steps (.first k) = .next last) (pos : last.pos = .down a)
    (empty : last.tape = []) (lam : t.sub a = some (.lam ann body)) :
    Finishes t (.first k) .stuck ∧
    ∀ tail, Finishes t (Start (List.replicate k .q ++ .p .outside :: tail) []) .stuck := by
  have prefixRun {s : PState} {n : Nat} (eq : stop t n s = .next last) (tail : List Item) :
      PReach t (s.extend tail) (last.extend tail) := by
    induction n generalizing s with
    | zero => cases eq; exact .refl
    | succ n ih =>
      rw [stop] at eq
      cases step : pstep t s <;> rw [step] at eq <;> try contradiction
      exact .head (pstep_extend step tail) (ih eq)
  constructor
  · have reach := prefixRun run []
    simp [PState.extend] at reach
    exact ⟨last, reach, by simp [pstep, pos, empty, lam]⟩
  · intro tail
    exact ⟨_, prefixRun run (.p .outside :: tail), by simp [pstep, PState.extend, pos, empty, lam, binderOf_outside]⟩

end QueryPrefix

namespace Source.Scott.EqualRank

open QueryPrefix

private def answer : Exit × List Addr :=
  match stop plain 112 (.first 2) with
  | .done [.p e] hist => (e, hist)
  | _ => (.outside, [])

private def beforeLambda (k : Nat) : PState :=
  match stop plain (54 + k) (.first k) with
  | .next s => s
  | _ => .first k

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem exchange : Exchange plain 2 answer.1 answer.2 := by
  have short (k : Nat) (lt : k < 2) : Finishes plain (.first k) .stuck ∧
      ∀ tail, Finishes plain (Start (List.replicate k .q ++ .p .outside :: tail) []) .stuck := by
    have casesK : k = 0 ∨ k = 1 := by omega
    rcases casesK with rfl | rfl
    · exact short_lambda (last := beforeLambda 0) (steps := 54)
        (a := [.arg, .arg, .body, .fn]) (ann := .o) (body := .lam .o (.var 1 [])) rfl rfl rfl rfl
    · exact short_lambda (last := beforeLambda 1) (steps := 55)
        (a := [.body, .arg, .arg, .body, .fn]) (ann := .o) (body := .var 1 []) rfl rfl rfl rfl
  exact ⟨stop_sound (n := 112) rfl trivial, stop_sound (n := 112) rfl trivial,
    fun k lt => (short k lt).1, fun k lt => (short k lt).2⟩

theorem ordered : OrderedReturns (share plain) := (ordered_share_iff plain).mpr exchange.ordered

end Source.Scott.EqualRank

end LSL
