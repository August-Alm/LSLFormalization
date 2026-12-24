import Formalization.ExitOrder

namespace LSL

def Exit.Routed (t : Term) (e : Exit) : Prop :=
  (IsLocal t e → ∀ child ∈ Exit.trees e.saved, IsLocal t child) ∧
  ∀ b, binderOf t e.occ = some b → argDepth b = 0 → LogOK t (topApp e.occ) e.saved

structure Spine (t : Term) (s : PState) : Prop where
  sized : s.Sized t
  valid : ∃ u, t.sub s.pos.addr = some u
  log : LogOK t (topApp s.pos.addr) s.log
  routed : ∀ e ∈ s.live, e.Routed t
  inside : 0 < argDepth s.pos.addr → ∀ e ∈ tapeExits s.tape, IsLocal t e
  transit : Transit t s.pos.addr s.tape

private theorem deep_local {t : Term} {es : List Exit}
    (roots : ∀ e ∈ es, IsLocal t e) (good : ∀ e ∈ Exit.trees es, e.Routed t) :
    ∀ e ∈ Exit.trees es, IsLocal t e := by
  intro e mem
  obtain ⟨root, atRoot, below⟩ := mem_trees mem
  have present : root ∈ Exit.trees es := by
    obtain ⟨before, after, rfl⟩ := List.append_of_mem atRoot
    simp [Exit.trees_append, Exit.trees_cons]
  rw [Exit.tree_eq] at below
  rcases List.mem_cons.mp below with rfl | child
  · exact roots _ atRoot
  · exact (good root present).1 (roots _ atRoot) e child

private theorem stored_local {t : Term} {a b : Addr} {log : List Exit}
    (above : argDepth b ≤ argDepth a) (len : log.length = argDepth a) (ok : LogOK t (topApp a) log)
    (good : ∀ e ∈ Exit.trees log, e.Routed t) (bound : binderOf t a = some b) :
    (Exit.mk a (log.take (argDepth a - argDepth b))).Routed t := by
  constructor
  · intro loc
    have depth := loc b bound
    apply deep_local (logOK_take_local ok (by omega))
    intro e mem
    apply good
    rw [← List.take_append_drop (argDepth a - argDepth b) log, Exit.trees_append]
    exact List.mem_append_left _ mem
  · intro addr found zero
    change binderOf t a = some addr at found
    cases bound.symm.trans found
    simp only [Exit.saved, List.take_of_length_le (show log.length ≤ argDepth a - argDepth b by omega)]
    exact ok

private theorem parent_body {t : Term} {a : Addr} {u : Term} (sub : t.sub (.body :: a) = some u) :
    ∃ ann, t.sub a = some (.lam ann u) := by
  rw [sub_cons] at sub
  cases eq : t.sub a with
  | none => simp [eq] at sub
  | some parent => cases parent <;> simp_all [Term.child]

private theorem parent_app {t : Term} {a : Addr} {dir : Dir} {u : Term}
    (sub : t.sub (dir :: a) = some u) (edge : dir ≠ .body) : ∃ f x, t.sub a = some (.app f x) := by
  rw [sub_cons] at sub
  cases eq : t.sub a with
  | none => simp [eq] at sub
  | some parent => cases parent <;> cases dir <;> simp_all [Term.child]

theorem Spine.step {t : Term} {s s' : PState} (inv : Spine t s) (step : pstep t s = .next s') :
    Spine t s' := by
  have size := sized_step inv.sized step
  have len := inv.sized.1
  obtain ⟨oldSize, ⟨u, sub⟩, logs, good, inside, transit⟩ := inv
  clear oldSize
  obtain ⟨pos, tape, log, hist⟩ := s
  cases pos <;> simp only [Pos.addr] at len sub logs inside transit
  case down a =>
    cases u with
    | app fn arg =>
      simp [pstep, sub] at step; subst s'
      exact ⟨size, ⟨fn, by simp [Pos.addr, sub_cons, sub, Term.child]⟩, logOK_cons_addr .fn len logs,
        good, fun hp => inside (by simpa [Pos.addr] using hp), transit.push (fun j => (seek_app sub j).symm)⟩
    | var i path =>
      cases eq : binder a i with
      | inl => simp [pstep, sub, eq] at step
      | inr b =>
        simp [pstep, sub, eq] at step; subst s'
        have bound : binderOf t a = some b := by simp [binderOf, sub, eq]
        obtain ⟨ann, body, node, _⟩ := occ_mem sub eq
        have tail := transit.local_at_var (fun j => seek_var sub j)
        refine ⟨size, ⟨_, node⟩, ?_, ?_, ?_, Transit.intro_p tail ?_⟩
        · change LogOK t (topApp b) (log.drop (argDepth a - argDepth b))
          rcases Nat.eq_zero_or_pos (argDepth b) with zero | pos
          · rw [List.drop_eq_nil_of_le (by omega)]; exact logOK_nil
          · rw [← topApp_binder eq pos]; exact logOK_drop _ logs
        · rw [live_tape]
          simp only [Exit.saved, ← Exit.trees_append, List.take_append_drop]
          intro e mem
          rcases List.mem_append.mp mem with old | rest
          · exact good _ (List.mem_append_left _ old)
          rcases List.mem_cons.mp rest with fresh | old
          · subst e; exact stored_local (binder_above eq).1 len logs (fun _ h => good _ (List.mem_append_right _ h)) bound
          · exact good _ (List.mem_append_right _ old)
        · intro hp e mem
          simp only [tapeExits, List.mem_append, List.mem_singleton] at mem
          rcases mem with old | rfl
          · exact tail _ old
          · intro addr hit; cases bound.symm.trans hit; exact hp
        · intro addr hit _; cases bound.symm.trans hit; exact seek_lam_zero node
    | lam ann body =>
      cases tape with
      | nil => simp [pstep, sub] at step
      | cons item rest =>
        cases item with
        | q =>
          simp [pstep, sub] at step; subst s'
          exact ⟨size, ⟨body, by simp [Pos.addr, sub_cons, sub, Term.child]⟩, logOK_cons_addr .body len logs,
            good, fun hp => inside (by simpa [Pos.addr] using hp), transit.pop (fun j => (seek_lam_succ sub j).symm)⟩
        | p e =>
          by_cases bound : binderOf t e.occ = some a
          · cases pop : popNewest t a hist with
            | none => simp [pstep, sub, bound, pop] at step
            | some pair =>
              obtain ⟨o, remaining⟩ := pair
              by_cases same : o = e.occ
              · simp [pstep, sub, bound, pop, same] at step; subst s'
                rw [live_tape] at good
                have route := good e (by simp)
                have raw := bound
                unfold binderOf at raw
                split at raw <;> try contradiction
                rename_i index path found
                split at raw <;> try contradiction
                rename_i addr eq
                have sameAddr : addr = a := Option.some.inj raw
                subst addr
                refine ⟨size, ⟨_, found⟩, ?_, ?_, fun _ => transit.top.1, transit_of_local transit.top.1⟩
                · change LogOK t (topApp e.occ) (e.saved ++ log)
                  rcases Nat.eq_zero_or_pos (argDepth a) with zero | pos
                  · rw [List.eq_nil_of_length_eq_zero (by omega : log.length = 0), List.append_nil]
                    exact route.2 a bound zero
                  · rw [topApp_binder eq pos]
                    apply logOK_append _ logs (by intro nil; simp [nil] at len; omega)
                    intro child mem
                    apply route.1 (by intro b hit; cases bound.symm.trans hit; exact pos)
                    obtain ⟨before, after, decomp⟩ := List.append_of_mem mem
                    rw [decomp, Exit.trees_append, Exit.trees_cons]; simp
                · intro child mem
                  simp only [PState.live, Exit.trees_append] at mem
                  exact good _ (List.mem_append.mpr ((List.mem_append.mp mem).imp_right (List.mem_cons_of_mem e)))
              · simp [pstep, sub, bound, pop, same] at step
          · simp [pstep, sub, bound] at step
  case up a =>
    cases a with
    | nil => cases step
    | cons dir a =>
      cases dir with
      | body =>
        obtain ⟨ann, node⟩ := parent_body sub
        simp [pstep] at step; subst s'
        exact ⟨size, ⟨_, node⟩, logOK_addr_cons .body (by simpa [Pos.addr] using len) logs, good,
          fun hp => inside (by simpa [Pos.addr] using hp), transit.push (seek_lam_succ node)⟩
      | fn =>
        obtain ⟨fn, arg, node⟩ := parent_app sub (by decide)
        cases tape with
        | nil => cases step
        | cons item rest =>
          cases item with
          | q =>
            simp [pstep] at step; subst s'
            exact ⟨size, ⟨_, node⟩, logOK_addr_cons .fn (by simpa [Pos.addr] using len) logs, good,
              fun hp => inside (by simpa [Pos.addr] using hp), transit.pop (seek_app node)⟩
          | p e =>
            simp [pstep] at step; subst s'
            rw [live_tape] at good
            refine ⟨size, ⟨arg, by simp [Pos.addr, sub_cons, node, Term.child]⟩, ?_, by rw [live_log]; exact good,
              fun _ => transit.top.1, transit_of_local transit.top.1⟩
            change LogOK t (topApp (.arg :: a)) (e :: log)
            rcases Nat.eq_zero_or_pos (argDepth a) with zero | pos
            · rw [List.eq_nil_of_length_eq_zero (by simpa [zero] using len : log.length = 0), topApp_arg_zero zero]
              exact logOK_single transit.top.2
            · rw [topApp_cons_pos pos]
              exact logOK_cons (inside (by simpa using pos) e (by simp [tapeExits]))
                (logOK_addr_cons .fn (by simpa using len) logs) (by intro nil; simp [nil] at len; omega)
      | arg =>
        obtain ⟨fn, arg, node⟩ := parent_app sub (by decide)
        cases log with
        | nil => cases step
        | cons e tail =>
          simp [pstep] at step; subst s'
          rw [live_log] at good
          have length : tail.length = argDepth a := by simpa using len
          have roots := inside (by simp)
          refine ⟨size, ⟨fn, by simp [Pos.addr, sub_cons, node, Term.child]⟩, ?_, by rw [live_tape]; exact good, ?_, ?_⟩
          · change LogOK t (topApp (.fn :: a)) tail
            rcases Nat.eq_zero_or_pos (argDepth a) with zero | pos
            · rw [List.eq_nil_of_length_eq_zero (by omega : tail.length = 0)]; exact logOK_nil
            · rw [topApp_cons_pos pos] at logs ⊢; exact logOK_drop 1 logs
          · intro hp child mem
            simp only [tapeExits, List.mem_append, List.mem_singleton] at mem
            rcases mem with old | rfl
            · exact roots _ old
            · exact (logs 0 _ rfl).1 (by simp only [Pos.addr, argDepth_fn, List.length_cons] at hp ⊢; omega)
          · apply Transit.intro_p roots
            intro b hit zero
            have last : 0 + 1 = (e :: tail).length := by
              apply Classical.byContradiction
              intro h
              have := (logs 0 e rfl).1 (by simp only [List.length_cons] at h ⊢; omega) b hit
              omega
            have top := (logs 0 e rfl).2 last
            have empty : tail.length = 0 := Nat.succ.inj last.symm
            rw [topApp_arg_zero (length.symm.trans empty)] at top
            exact top b hit zero

theorem Spine.reach {t s s'} (inv : Spine t s) (run : PReach t s s') : Spine t s' := by
  induction run with
  | refl => exact inv
  | head step _ ih => exact ih (inv.step step)

theorem point_spine {t U H} (point : OutputPoint t U H) (n : Nat) :
    Spine t ⟨.down [], U ++ List.replicate n .q, [], H⟩ := by
  have size := point_sized point n
  induction point generalizing n with
  | root =>
    refine ⟨size, ⟨t, rfl⟩, logOK_nil, ?_, by simp [Pos.addr], transit_of_local ?_⟩
    · simp [PState.live, tapeExits_replicate, Exit.trees_nil]
    · simp [tapeExits_replicate]
  | @arg U H j state W e m i H' previous run done _ ih =>
    have inv := (ih j (point_sized previous j)).reach run
    obtain ⟨pos, tape, log, hist⟩ := state
    obtain ⟨rfl, rfl, rfl⟩ := pstep_done done
    have empty : log = [] := List.eq_nil_of_length_eq_zero inv.sized.1
    subst log
    refine ⟨size, ⟨t, rfl⟩, logOK_nil, ?_, by simp [Pos.addr], ?_⟩
    · rw [child_live W e m]
      intro child mem
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [Exit.Routed, binderOf_outside, show Exit.outside.saved = [] from rfl, Exit.trees_nil]
      · exact inv.routed child mem
    · simp only [List.append_assoc, List.cons_append, List.nil_append]
      apply transit_swap _ inv.transit
      simp [tapeExits_replicate_append, tapeExits, tapeExits_replicate, IsLocal, binderOf_outside]

theorem Spine.at_variable {t a tape log hist i path}
    (inv : Spine t ⟨.down a, tape, log, hist⟩) (sub : t.sub a = some (.var i path)) :
    ∀ e ∈ Exit.trees (tapeExits tape), IsLocal t e :=
  deep_local (inv.transit.local_at_var (seek_var sub)) (fun _ mem => inv.routed _ (List.mem_append_left _ mem))

theorem Spine.at_return {t a tape log hist e}
    (inv : Spine t ⟨.down a, .p e :: tape, log, hist⟩) :
    ∀ child ∈ Exit.trees (tapeExits tape), IsLocal t child := by
  have routed := inv.routed
  rw [live_tape] at routed
  exact deep_local inv.transit.top.1 (fun _ mem => routed _ (List.mem_append_left _ mem))

def AgreesAt (t : Term) (b : Addr) (s : PState) : Prop :=
  boundBy t b s.hist = boundBy t b (s.live.map Exit.occ)

private theorem other_pop {t a hist o rest b} (pop : popNewest t a hist = some (o, rest)) (other : b ≠ a) :
    boundBy t b rest = boundBy t b hist := by
  induction hist generalizing rest with
  | nil => cases pop
  | cons x xs ih =>
    by_cases hit : binderOf t x = some a
    · simp [popNewest, hit] at pop
      obtain ⟨rfl, rfl⟩ := pop
      rw [boundBy_cons_ne (by simp [hit, Ne.symm other])]
    · cases eq : popNewest t a xs with
      | none => simp [popNewest, hit, eq] at pop
      | some pair =>
        obtain ⟨y, ys⟩ := pair
        simp [popNewest, hit, eq] at pop
        obtain ⟨rfl, rfl⟩ := pop
        by_cases same : binderOf t x = some b
        · rw [boundBy_cons_of same, boundBy_cons_of same, ih eq]
        · rw [boundBy_cons_ne same, boundBy_cons_ne same, ih eq]

private theorem global_free {t b tape} (zero : argDepth b = 0)
    (loc : ∀ e ∈ Exit.trees (tapeExits tape), IsLocal t e) : Free t b tape := by
  intro e mem hit
  have := loc e mem b hit
  omega

private theorem global_step {t b s s'} (zero : argDepth b = 0) (inv : Spine t s)
    (agree : AgreesAt t b s) (step : pstep t s = .next s') : AgreesAt t b s' := by
  obtain ⟨pos, tape, log, hist⟩ := s
  unfold AgreesAt at agree ⊢
  cases pos with
  | down a =>
    cases sub : t.sub a with
    | none => simp [pstep, sub] at step
    | some u =>
      cases u with
      | app => simp [pstep, sub] at step; subst s'; exact agree
      | var i path =>
        cases eq : binder a i with
        | inl => simp [pstep, sub, eq] at step
        | inr addr =>
          simp [pstep, sub, eq] at step; subst s'
          have empty := boundBy_free (global_free zero (inv.at_variable sub))
          simp only [PState.live, List.map_append, boundBy_append, empty, List.nil_append] at agree
          rw [live_tape]
          simp only [Exit.saved, Exit.occ, ← Exit.trees_append, List.take_append_drop,
            List.map_append, List.map_cons, boundBy_append, empty, List.nil_append]
          by_cases hit : binderOf t a = some b
          · rw [boundBy_cons_of hit, boundBy_cons_of hit, agree]
          · rw [boundBy_cons_ne hit, boundBy_cons_ne hit, agree]
      | lam =>
        cases tape with
        | nil => simp [pstep, sub] at step
        | cons item tail =>
          cases item with
          | q => simp [pstep, sub] at step; subst s'; exact agree
          | p e =>
            by_cases bound : binderOf t e.occ = some a
            · have empty := boundBy_free (global_free zero inv.at_return)
              rw [live_tape, List.map_append, List.map_cons, boundBy_append, empty, List.nil_append] at agree
              by_cases same : b = a
              · subst b
                rw [boundBy_cons_of bound] at agree
                obtain ⟨rest, pop, remain, _⟩ := popNewest_of_boundBy t a hist _ _ agree
                simp [pstep, sub, bound, pop] at step; subst s'
                simp only [PState.live, Exit.trees_append, List.map_append, boundBy_append, empty, List.nil_append]
                simpa only [List.map_append, boundBy_append] using remain
              · rw [boundBy_cons_ne (by simp [bound, Ne.symm same])] at agree
                cases pop : popNewest t a hist with
                | none => simp [pstep, sub, bound, pop] at step
                | some pair =>
                  obtain ⟨o, rest⟩ := pair
                  by_cases hit : o = e.occ
                  · simp [pstep, sub, bound, pop, hit] at step; subst s'
                    simp only [PState.live, Exit.trees_append, List.map_append, boundBy_append, empty, List.nil_append]
                    simpa only [List.map_append, boundBy_append] using (other_pop pop same).trans agree
                  · simp [pstep, sub, bound, pop, hit] at step
            · simp [pstep, sub, bound] at step
  | up a =>
    cases a with
    | nil => cases step
    | cons dir a =>
      cases dir with
      | body => simp [pstep] at step; subst s'; exact agree
      | fn =>
        cases tape with
        | nil => cases step
        | cons item tail =>
          cases item with
          | q => simp [pstep] at step; subst s'; exact agree
          | p => simp [pstep] at step; subst s'; rw [live_tape] at agree; rw [live_log]; exact agree
      | arg =>
        cases log with
        | nil => cases step
        | cons => simp [pstep] at step; subst s'; rw [live_log] at agree; rw [live_tape]; exact agree

private theorem global_reach {t b s s'} (zero : argDepth b = 0) (run : PReach t s s') :
    Spine t s → AgreesAt t b s → AgreesAt t b s' := by
  induction run with
  | refl => exact fun _ => id
  | head step _ ih => exact fun inv agree => ih (inv.step step) (global_step zero inv agree step)

theorem point_global {t b U H} (zero : argDepth b = 0) (point : OutputPoint t U H) (n : Nat) :
    AgreesAt t b ⟨.down [], U ++ List.replicate n .q, [], H⟩ := by
  induction point generalizing n with
  | root => exact agree_first t n b
  | @arg U H j state W e m i H' previous run done _ ih =>
    have agree := global_reach zero run (point_spine previous j) (ih j)
    have size := ((point_spine previous j).reach run).sized
    obtain ⟨pos, tape, log, hist⟩ := state
    obtain ⟨rfl, rfl, rfl⟩ := pstep_done done
    have empty : log = [] := List.eq_nil_of_length_eq_zero size.1
    subst log
    unfold AgreesAt
    rw [child_live W e m, List.map_cons, boundBy_cons_ne (by simp [binderOf_outside])]
    exact agree

theorem ReturnConflict.local_binder {t b U H n s expected actual} (point : OutputPoint t U H)
    (run : PReach t ⟨.down [], U ++ List.replicate n .q, [], H⟩ s)
    (conflict : ReturnConflict t s b expected actual) : 0 < argDepth b := by
  apply Nat.pos_of_ne_zero
  intro zero
  have agree := global_reach zero run (point_spine point n) (point_global zero point n)
  have inv := (point_spine point n).reach run
  obtain ⟨pos, tape, log, hist⟩ := s
  obtain ⟨rfl, ⟨e, tail, rfl, rfl⟩, ⟨rest, newest⟩, bound, _, different, _, _⟩ := conflict
  unfold AgreesAt at agree
  rw [live_tape, List.map_append, List.map_cons, boundBy_append,
    boundBy_free (global_free zero inv.at_return), List.nil_append, boundBy_cons_of bound] at agree
  obtain ⟨_, pop, _⟩ := popNewest_of_boundBy t b hist _ _ agree
  exact different (congrArg Prod.fst (Option.some.inj (newest.symm.trans pop)))

end LSL
