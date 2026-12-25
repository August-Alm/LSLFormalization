import Formalization.PointerSound

namespace LSL

def Exit.Sized (t : Term) (e : Exit) : Prop :=
  ∀ b, binderOf t e.occ = some b → e.saved.length + argDepth b = argDepth e.occ

def PState.Sized (t : Term) (s : PState) : Prop :=
  s.log.length = argDepth s.pos.addr ∧ ∀ e ∈ s.live, e.Sized t

private theorem sized_push {t : Term} {a b : Addr} {i : Nat} {π : Path}
    (sub : t.sub a = some (.var i π)) (bound : binder a i = .inr b)
    {log : List Exit} (len : log.length = argDepth a) :
    (Exit.mk a (log.take (argDepth a - argDepth b))).Sized t := by
  intro other found
  simp [binderOf, Exit.occ, sub, bound] at found
  subst other
  have le := (binder_above bound).1
  simp only [Exit.saved, Exit.occ, List.length_take, len]
  omega

theorem live_step {t : Term} {s s' : PState} {property : Exit → Prop}
    (size : s.Sized t) (all : ∀ e ∈ s.live, property e)
    (fresh : ∀ a b, s.pos = .down a → binderOf t a = some b →
      property (.mk a (s.log.take (argDepth a - argDepth b))))
    (step : pstep t s = .next s') :
    s'.log.length = argDepth s'.pos.addr ∧ ∀ e ∈ s'.live, property e := by
  obtain ⟨pos, tape, log, hist⟩ := s
  obtain ⟨len, sizes⟩ := size
  cases pos with
  | down a =>
    change log.length = argDepth a at len
    cases sub : t.sub a with
    | none => simp [pstep, sub] at step
    | some term =>
      cases term with
      | app =>
        simp [pstep, sub] at step
        subst s'
        exact ⟨by simpa [Pos.addr] using len, all⟩
      | var i path =>
        cases bound : binder a i with
        | inl => simp [pstep, sub, bound] at step
        | inr b =>
          simp [pstep, sub, bound] at step
          subst s'
          have le := (binder_above bound).1
          refine ⟨by simp only [Pos.addr, List.length_drop, len]; omega, ?_⟩
          rw [live_tape]
          simp only [Exit.saved, ← Exit.trees_append, List.take_append_drop]
          intro e mem
          rcases List.mem_append.mp mem with left | right
          · exact all e (List.mem_append_left _ left)
          rcases List.mem_cons.mp right with rfl | rest
          · exact fresh a b rfl (by simp [binderOf, sub, bound])
          · exact all e (List.mem_append_right _ rest)
      | lam =>
        cases tape with
        | nil => simp [pstep, sub] at step
        | cons item rest =>
          cases item with
          | q =>
            simp [pstep, sub] at step
            subst s'
            exact ⟨by simpa [Pos.addr] using len, all⟩
          | p e =>
            by_cases found : binderOf t e.occ = some a
            · cases pop : popNewest t a hist with
              | none => simp [pstep, sub, found, pop] at step
              | some pair =>
                obtain ⟨o, remaining⟩ := pair
                by_cases same : o = e.occ
                · subst o
                  simp [pstep, sub, found, pop] at step
                  subst s'
                  rw [live_tape] at all
                  rw [live_tape] at sizes
                  have saved := sizes e (by simp) a found
                  refine ⟨by simpa [Pos.addr, len] using saved, ?_⟩
                  simp only [PState.live, Exit.trees_append]
                  intro entry mem
                  exact all entry (List.mem_append.mpr ((List.mem_append.mp mem).imp_right
                    (List.mem_cons_of_mem e)))
                · simp [pstep, sub, found, pop, same] at step
            · simp [pstep, sub, found] at step
  | up a =>
    change log.length = argDepth a at len
    cases a with
    | nil => simp [pstep] at step
    | cons dir addr =>
      cases dir with
      | body =>
        simp [pstep] at step
        subst s'
        exact ⟨by simpa [Pos.addr] using len, all⟩
      | fn =>
        cases tape with
        | nil => simp [pstep] at step
        | cons item rest =>
          cases item with
          | q =>
            simp [pstep] at step
            subst s'
            exact ⟨by simpa [Pos.addr] using len, all⟩
          | p e =>
            simp [pstep] at step
            subst s'
            rw [live_tape] at all
            exact ⟨by simp [Pos.addr, len], by rw [live_log]; exact all⟩
      | arg =>
        cases log with
        | nil => simp [pstep] at step
        | cons e tail =>
          simp [pstep] at step
          subst s'
          rw [live_log] at all
          exact ⟨by simpa [Pos.addr] using len, by rw [live_tape]; exact all⟩

theorem sized_step {t : Term} {s s' : PState} (size : s.Sized t) (step : pstep t s = .next s') :
    s'.Sized t := by
  apply live_step size size.2 _ step
  intro a b pos bound
  have len := size.1
  rw [pos] at len
  unfold binderOf at bound
  split at bound
  · rename_i i path sub
    split at bound
    · rename_i addr eq
      cases bound
      exact sized_push sub eq len
    · cases bound
  · cases bound

def SeparatedQueries (t : Term) : Prop :=
  ∀ U H, OutputPoint t U H → ∀ n s,
    PReach t ⟨.down [], U ++ List.replicate n .q, [], H⟩ s → s.Separated t

private theorem sized_reach {t : Term} {s s' : PState} (run : PReach t s s') :
    s.Sized t → s'.Sized t := by
  induction run with
  | refl => exact id
  | head step _ ih => exact fun size => ih (sized_step size step)

private theorem separated_reach {t : Term} {s s' : PState} (run : PReach t s s') :
    Agree t s → (∀ u, PReach t s u → u.Separated t) → Agree t s' := by
  induction run with
  | refl => exact fun agree _ => agree
  | head step _ ih =>
    intro agree sep
    exact ih ((separated_step agree (sep _ .refl)).2 _ step) fun u reach => sep u (.head step reach)

theorem child_live (W : List Item) (e : Exit) (m i n : Nat) (H : List Addr) :
    (PState.mk (.down []) ((W ++ .p e :: (List.replicate i .q ++ [.p .outside])) ++
      List.replicate n .q) [] H).live =
      Exit.outside :: (PState.mk (.up []) (W ++ .p e :: List.replicate m .q) [] H).live := by
  simp [PState.live, tapeExits_append, tapeExits_replicate, tapeExits, Exit.trees_nil,
    Exit.trees_cons Exit.outside, show Exit.outside.saved = [] from rfl]

theorem point_sized {t U H} (point : OutputPoint t U H) (n : Nat) :
    PState.Sized t ⟨.down [], U ++ List.replicate n .q, [], H⟩ := by
  induction point generalizing n with
  | root => simp [PState.Sized, Pos.addr, PState.live, tapeExits_replicate, Exit.trees_nil]
  | @arg U H j state W e m i H' _ run done _ ih =>
    have size := sized_reach run (ih j)
    obtain ⟨pos, tape, log, hist⟩ := state
    obtain ⟨rfl, rfl, rfl⟩ := pstep_done done
    have empty : log = [] := List.eq_nil_of_length_eq_zero size.1
    subst log
    refine ⟨rfl, ?_⟩
    rw [child_live W e m]
    intro entry mem
    rcases List.mem_cons.mp mem with rfl | old
    · simp [Exit.Sized, binderOf_outside]
    · exact size.2 entry old

theorem point_agree {t U H} (sep : SeparatedQueries t) (point : OutputPoint t U H) (n : Nat) :
    Agree t ⟨.down [], U ++ List.replicate n .q, [], H⟩ := by
  induction point generalizing n with
  | root => exact agree_first t n
  | @arg U H j state W e m i H' previous run done _ ih =>
    have agree := separated_reach run (ih j) (sep U H previous j)
    have size := sized_reach run (point_sized previous j)
    obtain ⟨pos, tape, log, hist⟩ := state
    obtain ⟨rfl, rfl, rfl⟩ := pstep_done done
    have empty : log = [] := List.eq_nil_of_length_eq_zero size.1
    subst log
    intro b
    rw [child_live W e m, List.map_cons, boundBy_cons_ne (by simp [binderOf_outside])]
    exact agree b

theorem ordered_of_separated {t : Term} (sep : SeparatedQueries t) : OrderedReturns t := by
  intro U H point n state run
  have localSep := sep U H point n
  exact (separated_step (separated_reach run (point_agree sep point n) localSep) (localSep state run)).1

def PState.Balanced (t : Term) (s : PState) : Prop :=
  s.hist.Perm ((s.live.map Exit.occ).filter fun o => (binderOf t o).isSome)

theorem pop_perm {t b hist o rest} (pop : popNewest t b hist = some (o, rest)) :
    hist.Perm (o :: rest) ∧ binderOf t o = some b := by
  induction hist generalizing rest with
  | nil => cases pop
  | cons x xs ih =>
    by_cases hit : binderOf t x = some b
    · simp [popNewest, hit] at pop
      obtain ⟨rfl, rfl⟩ := pop
      exact ⟨.refl _, hit⟩
    · cases eq : popNewest t b xs with
      | none => simp [popNewest, hit, eq] at pop
      | some pair =>
        obtain ⟨y, ys⟩ := pair
        simp [popNewest, hit, eq] at pop
        obtain ⟨rfl, rfl⟩ := pop
        obtain ⟨perm, bound⟩ := ih eq
        exact ⟨(perm.cons x).trans (.swap _ _ _), bound⟩

theorem balanced_step {t : Term} {s s' : PState} (balance : s.Balanced t)
    (step : pstep t s = .next s') : s'.Balanced t := by
  obtain ⟨pos, tape, log, hist⟩ := s
  unfold PState.Balanced at balance ⊢
  cases pos with
  | down a =>
    cases sub : t.sub a with
    | none => simp [pstep, sub] at step
    | some term =>
      cases term with
      | app => simp [pstep, sub] at step; subst s'; exact balance
      | var i path =>
        cases bound : binder a i with
        | inl => simp [pstep, sub, bound] at step
        | inr b =>
          simp [pstep, sub, bound] at step
          subst s'
          have known : binderOf t a = some b := by simp [binderOf, sub, bound]
          rw [live_tape]
          simp only [Exit.saved, ← Exit.trees_append, List.take_append_drop, List.map_append,
            List.map_cons, Exit.occ, List.filter_append, List.filter_cons, known, Option.isSome_some, ↓reduceIte]
          simp only [PState.live, List.map_append, List.filter_append] at balance
          exact (balance.cons a).trans List.perm_middle.symm
      | lam =>
        cases tape with
        | nil => simp [pstep, sub] at step
        | cons item rest =>
          cases item with
          | q => simp [pstep, sub] at step; subst s'; exact balance
          | p e =>
            by_cases found : binderOf t e.occ = some a
            · cases pop : popNewest t a hist with
              | none => simp [pstep, sub, found, pop] at step
              | some pair =>
                obtain ⟨o, remaining⟩ := pair
                by_cases same : o = e.occ
                · subst o
                  simp [pstep, sub, found, pop] at step
                  subst s'
                  rw [live_tape] at balance
                  simp only [List.map_append, List.map_cons, List.filter_append, List.filter_cons,
                    found, Option.isSome_some, ↓reduceIte] at balance
                  simp only [PState.live, Exit.trees_append, List.map_append, List.filter_append]
                  exact ((pop_perm pop).1.symm.trans (balance.trans List.perm_middle)).cons_inv
                · simp [pstep, sub, found, pop, same] at step
            · simp [pstep, sub, found] at step
  | up a =>
    cases a with
    | nil => simp [pstep] at step
    | cons dir addr =>
      cases dir with
      | body => simp [pstep] at step; subst s'; exact balance
      | fn =>
        cases tape with
        | nil => simp [pstep] at step
        | cons item rest =>
          cases item with
          | q => simp [pstep] at step; subst s'; exact balance
          | p => simp [pstep] at step; subst s'; rw [live_tape] at balance; rw [live_log]; exact balance
      | arg =>
        cases log with
        | nil => simp [pstep] at step
        | cons => simp [pstep] at step; subst s'; rw [live_log] at balance; rw [live_tape]; exact balance

private theorem balanced_reach {t : Term} {s s' : PState} (run : PReach t s s') :
    s.Balanced t → s'.Balanced t := by
  induction run with
  | refl => exact id
  | head step _ ih => exact fun bal => ih (balanced_step bal step)

theorem point_balanced {t U H} (point : OutputPoint t U H) (n : Nat) :
    PState.Balanced t ⟨.down [], U ++ List.replicate n .q, [], H⟩ := by
  induction point generalizing n with
  | root => simp [PState.Balanced, PState.live, tapeExits_replicate, Exit.trees_nil]
  | @arg U H j state W e m i H' previous run done _ ih =>
    have balance := balanced_reach run (ih j)
    have size := sized_reach run (point_sized previous j)
    obtain ⟨pos, tape, log, hist⟩ := state
    obtain ⟨rfl, rfl, rfl⟩ := pstep_done done
    have empty : log = [] := List.eq_nil_of_length_eq_zero size.1
    subst log
    unfold PState.Balanced
    rw [child_live W e m, List.map_cons, List.filter_cons]
    simp only [binderOf_outside, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact balance

private theorem pop_exists {t : Term} {b o : Addr} {hist : List Addr}
    (mem : o ∈ hist) (bound : binderOf t o = some b) :
    ∃ actual rest, popNewest t b hist = some (actual, rest) := by
  have present : o ∈ boundBy t b hist := by simp [boundBy, mem, bound]
  cases eq : boundBy t b hist with
  | nil => simp [eq] at present
  | cons actual tail =>
    obtain ⟨rest, popped, _⟩ := popNewest_of_boundBy t b hist actual tail eq
    exact ⟨actual, rest, popped⟩

structure ReturnConflict (t : Term) (s : PState) (b expected actual : Addr) : Prop where
  returning : s.pos = .down b
  requested : ∃ e tail, s.tape = .p e :: tail ∧ e.occ = expected
  newest : ∃ rest, popNewest t b s.hist = some (actual, rest)
  expectedBound : binderOf t expected = some b
  actualBound : binderOf t actual = some b
  different : actual ≠ expected
  expectedLive : expected ∈ s.live.map Exit.occ
  actualLive : actual ∈ s.live.map Exit.occ

theorem parted_conflict {t U H n s} (point : OutputPoint t U H)
    (run : PReach t ⟨.down [], U ++ List.replicate n .q, [], H⟩ s) (bad : pstep t s = .parted) :
    ∃ b expected actual, ReturnConflict t s b expected actual := by
  have balance := balanced_reach run (point_balanced point n)
  obtain ⟨pos, tape, log, hist⟩ := s
  cases pos with
  | up addr =>
    cases addr with
    | nil => cases bad
    | cons dir addr =>
      cases dir with
      | body => cases bad
      | fn => cases tape with
        | nil => cases bad
        | cons item => cases item <;> cases bad
      | arg => cases log <;> cases bad
  | down b =>
    cases sub : t.sub b with
    | none => simp [pstep, sub] at bad
    | some term =>
      cases term with
      | app => simp [pstep, sub] at bad
      | var index => cases eq : binder b index <;> simp [pstep, sub, eq] at bad
      | lam =>
        cases tape with
        | nil => simp [pstep, sub] at bad
        | cons item tail =>
          cases item with
          | q => simp [pstep, sub] at bad
          | p e =>
            by_cases bound : binderOf t e.occ = some b
            · have live : e.occ ∈ (PState.mk (.down b) (.p e :: tail) log hist).live.map Exit.occ := by
                rw [live_tape]; simp
              have mem : e.occ ∈ hist := balance.mem_iff.mpr (List.mem_filter.mpr ⟨live, by simp [bound]⟩)
              obtain ⟨actual, rest, pop⟩ := pop_exists mem bound
              obtain ⟨perm, actualBound⟩ := pop_perm pop
              have actualMem : actual ∈ hist := perm.mem_iff.mpr (by simp)
              refine ⟨b, e.occ, actual, rfl, ⟨e, tail, rfl, rfl⟩, ⟨rest, pop⟩, bound, actualBound,
                ?_, live, (List.mem_filter.mp (balance.mem_iff.mp actualMem)).1⟩
              intro same
              simp [pstep, sub, bound, pop, same] at bad
            · simp [pstep, sub, bound] at bad

theorem ordered_of_unique_live {t : Term}
    (unique : ∀ U H, OutputPoint t U H → ∀ n s,
      PReach t ⟨.down [], U ++ List.replicate n .q, [], H⟩ s → ∀ b expected actual,
      s.pos = .down b → expected ∈ s.live.map Exit.occ → actual ∈ s.live.map Exit.occ →
      binderOf t expected = some b → binderOf t actual = some b → actual = expected) :
    OrderedReturns t := by
  intro U H point n s run bad
  obtain ⟨b, expected, actual, conflict⟩ := parted_conflict point run bad
  exact conflict.different (unique U H point n s run b expected actual conflict.returning
    conflict.expectedLive conflict.actualLive conflict.expectedBound conflict.actualBound)

private theorem occs_length (term : Term) (i : Nat) (a : Addr) :
    (occs term i a).length = occurrences i term := by
  induction term generalizing i a with
  | var => simp [occs, occurrences]; split <;> rfl
  | lam _ _ ih => exact ih _ _
  | app _ _ left right => simp [occs, occurrences, left, right]

private theorem bound_occurrence {t : Term} {o b : Addr} (bound : binderOf t o = some b) :
    ∃ ann body path, t.sub b = some (.lam ann body) ∧ (o, path) ∈ occs body 0 (.body :: b) := by
  unfold binderOf at bound
  split at bound
  · rename_i index path sub
    split at bound
    · rename_i addr eq
      cases bound
      obtain ⟨ann, body, found, mem⟩ := occ_mem sub eq
      exact ⟨ann, body, path, found, mem⟩
    · cases bound
  · cases bound

theorem distinct_bound_many {t b expected actual}
    (left : binderOf t expected = some b) (right : binderOf t actual = some b)
    (different : actual ≠ expected) :
    ∃ ann body, t.sub b = some (.lam ann body) ∧ 2 ≤ occurrences 0 body := by
  obtain ⟨ann, body, path, found, first⟩ := bound_occurrence left
  obtain ⟨other, inner, secondPath, also, second⟩ := bound_occurrence right
  rw [found] at also
  cases also
  refine ⟨ann, body, found, ?_⟩
  rw [← occs_length body 0 (.body :: b)]
  cases eq : occs body 0 (.body :: b) with
  | nil => simp [eq] at first
  | cons entry rest =>
    cases rest with
    | nil =>
      simp [eq] at first second
      exact False.elim (different (congrArg Prod.fst (second.trans first.symm)))
    | cons => simp

theorem ReturnConflict.duplicated {t s b expected actual}
    (conflict : ReturnConflict t s b expected actual) :
    ∃ ann body, t.sub b = some (.lam ann body) ∧ 2 ≤ occurrences 0 body :=
  distinct_bound_many conflict.expectedBound conflict.actualBound conflict.different

private theorem share_erases (t : Term) (env : List (Nat × Nat)) (seen : List Nat) (next : Nat) :
    erase (shareAux t env seen next).1 = erase t := by
  induction t generalizing env seen next with
  | var => simp only [shareAux]; split <;> rfl
  | lam _ _ ih => simp only [shareAux, erase, ih]
  | app _ _ left right => simp only [shareAux, erase, left, right]

private theorem same_sub {t u : Term} (eq : erase t = erase u) (a : Addr) :
    (t.sub a).map erase = (u.sub a).map erase := by
  induction a with
  | nil => exact congrArg some eq
  | cons dir a ih =>
    rw [sub_cons, sub_cons]
    cases left : t.sub a <;> cases right : u.sub a <;> simp [left, right] at ih ⊢
    rename_i first second
    cases first <;> cases second <;> cases dir <;> simp_all [erase, Term.child]

theorem binderOf_erase {t u : Term} (eq : erase t = erase u) (a : Addr) :
    binderOf t a = binderOf u a := by
  have same := same_sub eq a
  unfold binderOf
  cases left : t.sub a <;> cases right : u.sub a <;> simp [left, right] at same ⊢
  rename_i first second
  cases first <;> cases second <;> simp_all [erase]

private theorem same_pop {t u : Term} (eq : erase t = erase u) (b : Addr) (hist : List Addr) :
    popNewest t b hist = popNewest u b hist := by
  induction hist with
  | nil => rfl
  | cons _ _ ih => simp only [popNewest, binderOf_erase eq, ih]

theorem pstep_erase {t u : Term} (eq : erase t = erase u) (s : PState) : pstep t s = pstep u s := by
  obtain ⟨pos, tape, log, hist⟩ := s
  cases pos with
  | up a =>
    cases a with
    | nil => rfl
    | cons dir => cases dir <;> rfl
  | down a =>
    have same := same_sub eq a
    simp only [pstep, binderOf_erase eq, same_pop eq]
    cases left : t.sub a <;> cases right : u.sub a <;> simp [left, right] at same ⊢
    rename_i first second
    cases first <;> cases second <;> simp_all [erase]

private theorem reach_erase {t u : Term} (eq : erase t = erase u) {s s'} (run : PReach t s s') :
    PReach u s s' := by
  induction run with
  | refl => exact .refl
  | head step _ ih => exact .head ((pstep_erase eq _).symm.trans step) ih

theorem point_erase {t u : Term} (eq : erase t = erase u) {U H} (point : OutputPoint t U H) :
    OutputPoint u U H := by
  induction point with
  | root => exact .root
  | arg _ run done lt ih => exact .arg ih (reach_erase eq run) ((pstep_erase eq _).symm.trans done) lt

theorem ordered_erase {t u : Term} (eq : erase t = erase u) (order : OrderedReturns t) :
    OrderedReturns u := by
  intro U H point n state run bad
  exact order U H (point_erase eq.symm point) n state (reach_erase eq.symm run) ((pstep_erase eq state).trans bad)

theorem reach_share {t : Term} {s last} (path : PReach t s last) : PReach (share t) s last :=
  reach_erase (show erase (share t) = erase t from share_erases t [] [] 0).symm path

theorem ordered_share_iff (t : Term) : OrderedReturns (share t) ↔ OrderedReturns t :=
  let eq : erase (share t) = erase t := share_erases t [] [] 0
  ⟨ordered_erase eq, ordered_erase eq.symm⟩

end LSL
