import Formalization.Callback

namespace LSL.Source.Scott

def Restores (t : Term) (s : PState) : Prop :=
  ∃ next last, pstep t s = .next next ∧ PReach t next last ∧ Agree t last

def Checkpoints (t : Term) : Prop :=
  ∀ s, Queried t s → Agree t s → s.Separated t ∨ Restores t s

theorem SeparatedQueries.checkpoints {t} (sep : LSL.SeparatedQueries t) : Checkpoints t := by
  rintro s ⟨U, H, n, point, run⟩ _
  exact .inl (sep U H point n s run)

private theorem progress {t s} (checks : Checkpoints t) (query : Queried t s)
    (pending : ∃ last, PReach t s last ∧ Agree t last) :
    pstep t s ≠ .parted ∧ ∀ next, pstep t s = .next next → ∃ last, PReach t next last ∧ Agree t last := by
  have advance (run : Restores t s) : pstep t s ≠ .parted ∧
      ∀ next, pstep t s = .next next → ∃ last, PReach t next last ∧ Agree t last := by
    obtain ⟨first, last, step, reach, agree⟩ := run
    rw [step]
    exact ⟨by simp, fun next eq => by cases eq; exact ⟨last, reach, agree⟩⟩
  obtain ⟨last, reach, agree⟩ := pending
  cases reach with
  | head step rest => exact advance ⟨_, _, step, rest, agree⟩
  | refl =>
    rcases checks s query agree with sep | excursion
    · obtain ⟨ok, preserve⟩ := separated_step agree sep
      exact ⟨ok, fun next step => ⟨next, .refl, preserve next step⟩⟩
    · exact advance excursion

private theorem append_step {t start last next} (run : PReach t start last)
    (step : pstep t last = .next next) : PReach t start next := by
  induction run with
  | refl => exact .head step .refl
  | head first _ ih => exact .head first (ih step)

private theorem pending_reach {t start last} (checks : Checkpoints t) (run : PReach t start last)
    (query : Queried t start) (pending : ∃ s, PReach t start s ∧ Agree t s) :
    ∃ s, PReach t last s ∧ Agree t s := by
  induction run with
  | refl => exact pending
  | head step _ ih =>
    apply ih _ ((progress checks query pending).2 _ step)
    obtain ⟨U, H, n, point, reach⟩ := query
    exact ⟨U, H, n, point, append_step reach step⟩

theorem Checkpoints.start {t U H} (checks : Checkpoints t) (point : OutputPoint t U H) (n : Nat) :
    Agree t ⟨.down [], U ++ List.replicate n .q, [], H⟩ := by
  induction point generalizing n with
  | root => exact agree_first t n
  | @arg U H j state W e m i H' previous run done _ ih =>
    obtain ⟨last, reach, agree⟩ := pending_reach checks run ⟨U, H, j, previous, .refl⟩ ⟨_, .refl, ih j⟩
    cases reach with
    | head step => cases done.symm.trans step
    | refl =>
      have size := ((point_spine previous j).reach run).sized
      obtain ⟨pos, tape, log, hist⟩ := state
      obtain ⟨rfl, rfl, rfl⟩ := pstep_done done
      have empty : log = [] := List.eq_nil_of_length_eq_zero size.1
      subst log
      intro b
      rw [child_live W e m, List.map_cons, boundBy_cons_ne (by simp [binderOf_outside])]
      exact agree b

theorem Checkpoints.ordered {t} (checks : Checkpoints t) : OrderedReturns t := by
  intro U H point n state run
  have pending := pending_reach checks run ⟨U, H, n, point, .refl⟩ ⟨_, .refl, checks.start point n⟩
  exact (progress checks ⟨U, H, n, point, run⟩ pending).1

def SameStacks (t : Term) (left right : List Addr) : Prop :=
  ∀ b, boundBy t b left = boundBy t b right

private theorem pop_view {t a hist o rest} (pop : popNewest t a hist = some (o, rest)) :
    boundBy t a hist = o :: boundBy t a rest ∧
    ∀ b, b ≠ a → boundBy t b rest = boundBy t b hist := by
  induction hist generalizing rest with
  | nil => cases pop
  | cons x xs ih =>
    by_cases hit : binderOf t x = some a
    · simp [popNewest, hit] at pop
      obtain ⟨rfl, rfl⟩ := pop
      refine ⟨boundBy_cons_of hit xs, ?_⟩
      intro b other
      rw [boundBy_cons_ne (by simp [hit, Ne.symm other])]
    · cases eq : popNewest t a xs with
      | none => simp [popNewest, hit, eq] at pop
      | some pair =>
        obtain ⟨y, ys⟩ := pair
        simp [popNewest, hit, eq] at pop
        obtain ⟨rfl, rfl⟩ := pop
        obtain ⟨top, tail⟩ := ih eq
        constructor
        · rw [boundBy_cons_ne hit, boundBy_cons_ne hit, top]
        · intro b other
          by_cases same : binderOf t x = some b
          · rw [boundBy_cons_of same, boundBy_cons_of same, tail b other]
          · rw [boundBy_cons_ne same, boundBy_cons_ne same, tail b other]

theorem SameStacks.pop {t left right a o rest} (same : SameStacks t left right)
    (pop : popNewest t a left = some (o, rest)) :
    ∃ more, popNewest t a right = some (o, more) ∧ SameStacks t rest more := by
  obtain ⟨top, tail⟩ := pop_view pop
  obtain ⟨more, eq, head, others⟩ := popNewest_of_boundBy t a right _ _ ((same a).symm.trans top)
  refine ⟨more, eq, ?_⟩
  intro b
  by_cases hit : b = a
  · subst b; exact head.symm
  · rw [tail b hit, others b hit, same]

private theorem replay_step {t s next hist} (step : pstep t s = .next next)
    (same : SameStacks t s.hist hist) :
    ∃ more, pstep t {s with hist := hist} = .next {next with hist := more} ∧ SameStacks t next.hist more := by
  obtain ⟨pos, tape, log, old⟩ := s
  change SameStacks t old hist at same
  cases pos with
  | up a =>
    cases a with
    | nil => cases step
    | cons dir a =>
      cases dir with
      | body => simp [pstep] at step; subst next; exact ⟨hist, rfl, same⟩
      | arg => cases log <;> simp [pstep] at step; subst next; exact ⟨hist, rfl, same⟩
      | fn =>
        cases tape with
        | nil => cases step
        | cons item rest => cases item <;> simp [pstep] at step <;> subst next <;> exact ⟨hist, rfl, same⟩
  | down a =>
    cases sub : t.sub a with
    | none => simp [pstep, sub] at step
    | some term =>
      cases term with
      | app => simp [pstep, sub] at step; subst next; exact ⟨hist, by simp [pstep, sub], same⟩
      | var i =>
        cases eq : binder a i <;> simp [pstep, sub, eq] at step
        subst next
        refine ⟨a :: hist, by simp [pstep, sub, eq], ?_⟩
        intro b
        change boundBy t b (a :: old) = boundBy t b (a :: hist)
        by_cases hit : binderOf t a = some b
        · rw [boundBy_cons_of hit, boundBy_cons_of hit, same]
        · rw [boundBy_cons_ne hit, boundBy_cons_ne hit, same]
      | lam =>
        cases tape with
        | nil => simp [pstep, sub] at step
        | cons item rest =>
          cases item with
          | q => simp [pstep, sub] at step; subst next; exact ⟨hist, by simp [pstep, sub], same⟩
          | p e =>
            by_cases hit : binderOf t e.occ = some a
            · cases pop : popNewest t a old with
              | none => simp [pstep, sub, hit, pop] at step
              | some pair =>
                obtain ⟨o, tail⟩ := pair
                obtain ⟨more, eq, stacks⟩ := same.pop pop
                by_cases matchOcc : o = e.occ <;> simp [pstep, sub, hit, pop, matchOcc] at step
                subst next
                exact ⟨more, by simp [pstep, sub, hit, eq, matchOcc], stacks⟩
            · simp [pstep, sub, hit] at step

theorem replay {t s last hist} (run : PReach t s last) (same : SameStacks t s.hist hist) :
    ∃ more, PReach t {s with hist := hist} {last with hist := more} ∧ SameStacks t last.hist more := by
  induction run generalizing hist with
  | refl => exact ⟨hist, .refl, same⟩
  | head step _ ih =>
    obtain ⟨mid, first, eq⟩ := replay_step step same
    obtain ⟨more, rest, stacks⟩ := ih eq
    exact ⟨more, .head first rest, stacks⟩

theorem Restores.replay {t s hist} (cert : Restores t s) (same : SameStacks t s.hist hist) :
    Restores t {s with hist := hist} := by
  obtain ⟨next, last, step, run, agree⟩ := cert
  obtain ⟨mid, first, eq⟩ := replay_step step same
  obtain ⟨more, rest, stacks⟩ := Scott.replay run eq
  exact ⟨_, _, first, rest, fun b => (stacks b).symm.trans (agree b)⟩

theorem stop_reach {t n start last} (eq : stop t n start = .next last) : PReach t start last := by
  induction n generalizing start with
  | zero => cases eq; exact .refl
  | succ n ih =>
    rw [stop] at eq
    cases step : pstep t start <;> rw [step] at eq <;> try contradiction
    exact .head step (ih eq)

private theorem quiet_view {t s tail} (quiet : QueryPrefix.Quiet tail) :
    Agree t (PState.extend s tail) ↔ Agree t s := by
  have empty (b : Addr) : Free t b tail := by
    intro e mem hit
    obtain ⟨root, present, below⟩ := mem_trees mem
    rw [quiet root present] at below
    have eq : e = Exit.outside := by simpa [Exit.tree, Exit.outside, Exit.saved, Exit.trees_nil] using below
    rw [eq, binderOf_outside] at hit
    contradiction
  simp only [Agree, PState.extend, PState.live, tapeExits_append, Exit.trees_append,
    List.map_append, boundBy_append, boundBy_free (empty _), List.nil_append]

theorem Restores.extend {t s tail} (cert : Restores t s) (quiet : QueryPrefix.Quiet tail) :
    Restores t (s.extend tail) := by
  obtain ⟨next, last, first, run, agree⟩ := cert
  refine ⟨_, last.extend tail, pstep_extend first tail, ?_, (quiet_view quiet).mpr agree⟩
  clear first agree
  induction run with
  | refl => exact .refl
  | head step _ ih => exact .head (pstep_extend step tail) ih

def agreesOnLive (t : Term) (s : PState) : Bool :=
  let live := s.live.map Exit.occ
  ((s.hist ++ live).filterMap (binderOf t)).all fun b => decide (boundBy t b s.hist = boundBy t b live)

theorem agreesOnLive_sound {t s} (ok : agreesOnLive t s = true) : Agree t s := by
  intro b
  by_cases seen : b ∈ (s.hist ++ s.live.map Exit.occ).filterMap (binderOf t)
  · exact of_decide_eq_true (List.all_eq_true.mp ok b seen)
  have empty (xs : List Addr) (sub : ∀ a ∈ xs, a ∈ s.hist ++ s.live.map Exit.occ) : boundBy t b xs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a mem
    obtain ⟨present, hit⟩ := List.mem_filter.mp mem
    exact seen (List.mem_filterMap.mpr ⟨a, sub a present, of_decide_eq_true hit⟩)
  rw [empty s.hist (fun _ h => List.mem_append_left _ h),
    empty (s.live.map Exit.occ) (fun _ h => List.mem_append_right _ h)]

namespace Callback

private def caller : Addr := [.fn, .fn, .fn, .body, .fn]
private def handler : Addr := [.fn, .body, .body, .fn, .arg, .fn, .body, .fn]
private def resultUse : Addr := [.body, .body, .arg, .arg, .fn, .body, .fn]
private def contextLog : List Exit := [.mk [.body, .body, .arg, .body, .fn] [], .mk caller []]
private def frames (saved : List Exit) : List Item :=
  [.p (.mk handler []), .p (.mk (.arg :: .body :: field) saved)]

def before (saved : List Exit) (hist : List Addr) : PState :=
  ⟨.down outer, frames saved ++ [.q, .q], contextLog, hist⟩

def afterReturn (saved : List Exit) (hist : List Addr) : PState :=
  ⟨.up outer, frames saved ++ [.p (.mk resultUse [])], contextLog, hist⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem bracket (saved : List Exit) (older : List Addr) :
    stop plain 27 (before saved (caller :: handler :: older)) =
      .next (afterReturn saved (caller :: handler :: resultUse :: older)) := by rfl

private def callerBinder : Addr := [.fn]
private def handlerBinder : Addr := [.body, .fn, .arg, .fn, .body, .fn]

def Suspended (saved : List Exit) : Prop :=
  boundBy plain callerBinder ((Exit.trees saved).map Exit.occ) = [] ∧
  boundBy plain handlerBinder ((Exit.trees saved).map Exit.occ) = []

private def olderStack (saved : List Exit) : List Addr :=
  (.arg :: .body :: field) :: ((Exit.trees saved).map Exit.occ ++ [[.body, .body, .arg, .body, .fn]])

private theorem normalized {saved} (quiet : Suspended saved) :
    Agree plain (before saved (caller :: handler :: olderStack saved)) := by
  intro b
  have left : binderOf plain caller = some callerBinder := rfl
  have right : binderOf plain handler = some handlerBinder := rfl
  have fieldHit : binderOf plain (.arg :: .body :: field) = some field := rfl
  have flagHit : binderOf plain [.body, .body, .arg, .body, .fn] = some [.arg, .body, .fn] := rfl
  simp only [before, frames, contextLog, olderStack, PState.live, List.cons_append, List.nil_append,
    tapeExits, Exit.trees_cons, Exit.trees_nil, Exit.saved, Exit.occ, List.map_append, List.map_cons,
    List.map_nil]
  unfold Suspended boundBy at quiet
  by_cases first : b = callerBinder
  · subst b
    simp [boundBy, left, right, fieldHit, flagHit, quiet.1,
      show handlerBinder ≠ callerBinder by decide, show field ≠ callerBinder by decide,
      show [Dir.arg, .body, .fn] ≠ callerBinder by decide]
  by_cases second : b = handlerBinder
  · subst b
    simp [boundBy, List.filter_cons, left, right, fieldHit, quiet.2,
      show callerBinder ≠ handlerBinder by decide, show field ≠ handlerBinder by decide]
  simp [boundBy, List.filter_cons, left, right, Ne.symm first, Ne.symm second]

private theorem restored {saved} (quiet : Suspended saved) :
    Agree plain (afterReturn saved (caller :: handler :: resultUse :: olderStack saved)) := by
  intro b
  have entry := normalized quiet b
  have live (hist : List Addr) : (afterReturn saved hist).live =
      .mk resultUse [] :: (before saved hist).live := by
    simp [PState.live, afterReturn, before, frames, tapeExits, Exit.trees_cons, Exit.trees_nil, Exit.saved]
  rw [live, List.map_cons]
  change boundBy plain b (caller :: handler :: resultUse :: olderStack saved) =
    boundBy plain b (resultUse :: ((before saved (caller :: handler :: olderStack saved)).live.map Exit.occ))
  by_cases hit : binderOf plain resultUse = some b
  · have eq : b = [.arg, .arg, .fn, .body, .fn] := Option.some.inj (hit.symm.trans rfl)
    subst b
    rw [boundBy_cons_of hit, ← entry]
    simp [before, boundBy, show binderOf plain caller = some callerBinder from rfl,
      show binderOf plain handler = some handlerBinder from rfl, hit, callerBinder, handlerBinder]
  · rw [boundBy_cons_ne hit, ← entry]
    change _ = boundBy plain b (caller :: handler :: olderStack saved)
    simp [boundBy, List.filter_cons, hit]

theorem restore {saved hist} (quiet : Suspended saved) (agree : Agree plain (before saved hist)) :
    Restores plain (before saved hist) := by
  have cert : Restores plain (before saved (caller :: handler :: olderStack saved)) := by
    have run := bracket saved (olderStack saved)
    rw [stop] at run
    generalize step : pstep plain (before saved (caller :: handler :: olderStack saved)) = result at run
    cases result with
    | next next => exact ⟨next, _, step, stop_reach (n := 26) run, restored quiet⟩
    | _ => contradiction
  exact cert.replay (hist := hist) (fun b => (normalized quiet b).trans (agree b).symm)

private def sample := match stop plain 148 (.first 2) with
  | .next s => s
  | _ => .first 0

private def payload := match sample.tape with
  | .p _ :: .p e :: _ => e.saved
  | _ => []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem sample_quiet : Suspended payload := by
  unfold Suspended
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem overlap_restores {tail} (quiet : QueryPrefix.Quiet tail) :
    ∃ s, stop plain 148 (.first 2) = .next s ∧
      inner ∈ (Exit.trees (tapeExits s.tape)).map Exit.occ ∧
      Agree plain (s.extend tail) ∧ Restores plain (s.extend tail) := by
  refine ⟨sample, rfl, List.mem_iff_getElem?.mpr ⟨5, by decide +kernel⟩, ?_⟩
  have shape : sample = before payload sample.hist := by rfl
  have start : Agree plain sample := agreesOnLive_sound (by decide +kernel)
  refine ⟨(quiet_view quiet).mpr start, Restores.extend ?_ quiet⟩
  rw [shape] at start ⊢
  exact restore sample_quiet start

end Callback
end LSL.Source.Scott
