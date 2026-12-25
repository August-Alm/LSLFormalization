import Formalization.SelfData

namespace LSL.Source.Scott.TapePath

def above (state : PState) (items : List Item) : PState := {state with tape := items}

inductive Origin (term : Term) (exit : Exit) : PState → Prop where
  | emit {occ index path tape log hist target} :
      Queried term ⟨.down occ, tape, log, hist⟩ → term.sub occ = some (.var index path) →
      binder occ index = .inr target → exit = ⟨occ, log.take (argDepth occ - argDepth target)⟩ →
      Origin term exit ⟨.up target, [], log.drop (argDepth occ - argDepth target), occ :: hist⟩
  | promote {site tape log hist} : Queried term ⟨.up (.arg :: site), tape, exit :: log, hist⟩ →
      Origin term exit ⟨.down (.fn :: site), [], log, hist⟩

inductive PathTo (term : Term) (exit : Exit) : PState → Prop where
  | start {state} : Origin term exit state → PathTo term exit state
  | step {state next} : PathTo term exit state → pstep term state = .next next → PathTo term exit next
  | reflect {items hist} : PathTo term exit ⟨.up [], items, [], hist⟩ →
      PathTo term exit ⟨.down [], items, [], hist⟩

def Tracks (term : Term) (state : PState) :=
  ∀ items exit tail, state.tape = items ++ .p exit :: tail → binderOf term exit.occ ≠ none →
    PathTo term exit (above state items)

variable {term : Term} {state next : PState}

private theorem push {pos log hist item} (track : Tracks term state)
    (move : ∀ items, pstep term (above state items) = .next ⟨pos, item :: items, log, hist⟩)
    (fresh : ∀ exit, item = .p exit → Origin term exit ⟨pos, [], log, hist⟩) :
    Tracks term ⟨pos, item :: state.tape, log, hist⟩ := by
  intro items exit tail eq hit
  cases items with
  | nil => exact .start (fresh exit (List.cons.inj eq).1)
  | cons head rest =>
    obtain ⟨rfl, same⟩ := List.cons.inj eq
    exact .step (track rest exit tail same hit) (move rest)

private theorem pop {pos log hist item tape} (track : Tracks term state)
    (old : state.tape = item :: tape)
    (move : ∀ items, pstep term (above state (item :: items)) = .next ⟨pos, items, log, hist⟩) :
    Tracks term ⟨pos, tape, log, hist⟩ := by
  intro items exit tail eq hit
  exact .step (track (item :: items) exit tail (by rw [old, show tape = _ from eq]; rfl) hit) (move items)

theorem Tracks.step (track : Tracks term state) (query : Queried term state) (move : pstep term state = .next next) :
    Tracks term next := by
  obtain ⟨pos, tape, log, hist⟩ := state
  cases pos with
  | down addr =>
    obtain ⟨code, node⟩ := query.spine.valid
    change term.sub addr = some code at node
    cases code with
    | app fn arg =>
      simp [pstep, node] at move; subst next
      exact push track (fun _ => by simp [pstep, above, node]) (by simp)
    | var index path =>
      cases bound : binder addr index with
      | inl => simp [pstep, node, bound] at move
      | inr target =>
        simp [pstep, node, bound] at move; subst next
        exact push track (fun _ => by simp [pstep, above, node, bound])
          (fun exit eq => .emit query node bound (Item.p.inj eq).symm)
    | lam ann body =>
      cases tape with
      | nil => simp [pstep, node] at move
      | cons item rest =>
        cases item with
        | q =>
          simp [pstep, node] at move; subst next
          exact pop track rfl (fun _ => by simp [pstep, above, node])
        | p exit =>
          simp [pstep, node] at move
          split at move <;> try contradiction
          rename_i hit
          split at move <;> try contradiction
          rename_i found
          split at move <;> try contradiction
          rename_i same
          cases move
          exact pop track rfl (fun _ => by simp [pstep, above, node, hit, found, same])
  | up addr =>
    cases addr with
    | nil => cases move
    | cons dir addr =>
      cases dir with
      | body => cases move; exact push track (fun _ => rfl) (by simp)
      | fn =>
        cases tape with
        | nil => cases move
        | cons item rest => cases item <;> cases move <;> exact pop track rfl (fun _ => rfl)
      | arg =>
        cases log with
        | nil => cases move
        | cons exit rest =>
          cases move
          exact push track (fun _ => rfl) (fun other eq => by cases eq; exact .promote query)

theorem Tracks.reach (track : Tracks term state) (query : Queried term state) (run : PReach term state next) :
    Tracks term next := by
  induction run with
  | refl => exact track
  | head step _ ih => exact ih (track.step query step) (Pending.forward query (.head step .refl))

private theorem beforeEnd {front back items tail : List Item} {exit : Exit}
    (eq : front ++ back = items ++ .p exit :: tail) (absent : Item.p exit ∉ back) :
    ∃ rest, front = items ++ .p exit :: rest := by
  induction front generalizing items with
  | nil => simp at eq; subst back; simp at absent
  | cons head front ih =>
    cases items with
    | nil => exact ⟨front, by rw [(List.cons.inj eq).1]; rfl⟩
    | cons item items =>
      obtain ⟨same, more⟩ := List.cons.inj eq
      obtain ⟨rest, found⟩ := ih more
      exact ⟨rest, by rw [same, found]; rfl⟩

private theorem rootLog {tape log hist} (query : Queried term ⟨.up [], tape, log, hist⟩) : log = [] := by
  have size := query.spine.sized
  have len : log.length = 0 := size.1
  exact List.length_eq_zero_iff.mp len

theorem initial {tape hist} (point : OutputPoint term tape hist) (count : Nat) :
    Tracks term ⟨.down [], tape ++ List.replicate count .q, [], hist⟩ := by
  induction point generalizing count with
  | root =>
    intro items exit tail eq _
    have present : Item.p exit ∈ List.replicate count Item.q := by
      change List.replicate count Item.q = _ at eq
      rw [eq]; simp
    simp at present
  | @arg input history num last base token arity index final point run done _ ih =>
    have query : Queried term last := ⟨input, history, num, point, run⟩
    have prev := (ih num).reach ⟨input, history, num, point, .refl⟩ run
    obtain ⟨pos, tape, log, hist⟩ := last
    have endPos : pos = .up [] := by
      cases pos with
      | up addr => cases addr with
        | nil => rfl
        | cons dir _ => cases dir <;> simp [pstep] at done <;> split at done <;> contradiction
      | down addr => simp [pstep] at done; repeat' first | split at done | contradiction
    subst pos
    have empty := rootLog query
    subst log
    cases done
    intro items exit tail eq bound
    have absent : Item.p exit ∉ (List.replicate index Item.q ++ [.p .outside]) ++ List.replicate count .q := by
      have ne : exit ≠ .outside := fun same => bound (by rw [same, binderOf_outside])
      simp [ne]
    change (base ++ .p token :: (List.replicate index .q ++ [.p .outside])) ++ List.replicate count .q = _ at eq
    have split : (base ++ [.p token]) ++ ((List.replicate index .q ++ [.p .outside]) ++ List.replicate count .q) =
        items ++ .p exit :: tail := by simpa [List.append_assoc] using eq
    obtain ⟨rest, part⟩ := beforeEnd split absent
    refine .reflect (prev items exit (rest ++ List.replicate arity .q) ?_ bound)
    change base ++ .p token :: List.replicate arity .q = _
    simpa [List.append_assoc] using congrArg (fun front => front ++ List.replicate arity Item.q) part

theorem tracks (query : Queried term state) : Tracks term state := by
  obtain ⟨tape, hist, num, point, run⟩ := query
  exact (initial point num).reach ⟨_, _, _, point, .refl⟩ run

private theorem splitExit {tape : List Item} {exit} (mem : exit ∈ tapeExits tape) :
    ∃ items tail, tape = items ++ .p exit :: tail := by
  induction tape with
  | nil => simp [tapeExits] at mem
  | cons item rest ih =>
    by_cases same : item = .p exit
    · exact ⟨[], rest, by rw [same]; rfl⟩
    have inside : exit ∈ tapeExits rest := by
      cases item with
      | q => exact mem
      | p other =>
        simp [tapeExits] at mem
        exact mem.resolve_right (fun eq => same (by rw [eq]))
    obtain ⟨items, tail, eq⟩ := ih inside
    exact ⟨item :: items, tail, by rw [eq]; rfl⟩

theorem trace {target occ tape exit source} (query : Queried term state)
    (event : Boundary term state target occ tape) (mem : exit ∈ tapeExits tape)
    (hit : binderOf term exit.occ = some source) :
    ∃ last rest, PathTo term exit last ∧ Boundary term last target occ rest := by
  obtain ⟨items, tail, eq⟩ := splitExit mem
  cases event with
  | leave node bound =>
    exact ⟨_, items, tracks query items exit tail eq (by simp [hit]), .leave node bound⟩
  | @enter _ ticket _ _ _ bound =>
    exact ⟨_, items, tracks query (.p ticket :: items) exit tail (by simp [eq]) (by simp [hit]), .enter bound⟩

open Reinstatement

inductive Forward (term : Term) (exit : Exit) : PState → Prop where
  | start {state : PState} : Origin term exit state → Forward term exit state
  | step {state next : PState} : Forward term exit state → pstep term state = .next next → Forward term exit next

variable {exit : Exit}

private theorem trim {pos tape log hist} (spine : Spine term ⟨pos, tape, log, hist⟩) :
    Reinstatement.Valid term ⟨pos, [], log, hist⟩ ∧ PState.Sized term ⟨pos, [], log, hist⟩ := by
  refine ⟨spine.valid, spine.sized.1, ?_⟩
  intro item mem
  simp [PState.live, tapeExits, Exit.trees_nil] at mem
  exact spine.sized.2 item (by simp [PState.live, mem])

theorem Origin.valid (start : Origin term exit state) : Reinstatement.Valid term state ∧ state.Sized term := by
  cases start with
  | @emit occ index path tape log hist target query node bound _ =>
    exact trim (tape := .p ⟨occ, log.take (argDepth occ - argDepth target)⟩ :: tape)
      (query.spine.step (by simp [pstep, node, bound]))
  | @promote site tape log hist query => exact trim (tape := .p exit :: tape) (query.spine.step rfl)

theorem Forward.valid (run : Forward term exit state) : Reinstatement.Valid term state ∧ state.Sized term := by
  induction run with
  | start start => exact start.valid
  | step _ move ih => exact ⟨(undo ih.1 ih.2 move).1, sized_step ih.2 move⟩

theorem Origin.stop (start : Origin term exit state) (hist : List Addr) :
    pstep term {turn state with hist := hist} = .stuck := by
  cases start with
  | @emit occ _ _ _ _ _ target _ node bound _ =>
    have hit := binderOf_mem (by simp [binderOf, node, bound] : binderOf term occ = some target)
    obtain ⟨_, _, lam, _⟩ := hit
    simp [turn, pstep, lam]
  | promote => rfl

def Back (term : Term) (exit : Exit) (last : PState) :=
  ∃ first, Forward term exit first ∧ SameStacks term first.hist last.hist ∧
    last = {turn first with hist := last.hist}

theorem Back.rewind (back : Back term exit state) : pstep term state = .stuck ∨
    ∃ prev last, Forward term exit prev ∧ pstep term prev = .next last ∧
      state = {turn last with hist := state.hist} ∧ ∃ more,
      pstep term state = .next {turn prev with hist := more} ∧ SameStacks term prev.hist more := by
  obtain ⟨first, run, same, eq⟩ := back
  cases run with
  | start start => exact .inl (by rw [eq]; exact start.stop _)
  | @step prev last path move =>
    obtain ⟨_, hist, rev, aligned⟩ := undo path.valid.1 path.valid.2 move
    obtain ⟨more, replayed, ok⟩ := replay_step rev (hist := state.hist) same
    refine .inr ⟨prev, _, path, move, eq, more, ?_, fun addr => (aligned addr).trans (ok addr)⟩
    exact (congrArg (pstep term) eq).trans replayed

theorem splitPath (path : PathTo term exit state) : Forward term exit state ∨ Back term exit state := by
  induction path with
  | start start => exact .inl (.start start)
  | step _ move ih =>
    rcases ih with forward | back
    · exact .inl (.step forward move)
    rcases back.rewind with stop | ⟨prev, _, run, _, _, more, step, same⟩
    · rw [stop] at move; contradiction
    · rw [step] at move; cases move; exact .inr ⟨prev, run, same, rfl⟩
  | reflect _ ih =>
    rcases ih with forward | back
    · exact .inr ⟨_, forward, fun _ => rfl, rfl⟩
    rcases back.rewind with stop | ⟨_, _, _, _, _, _, step, _⟩
    · cases stop
    · cases step

private theorem peer {target occ items hist} (event : Boundary term state target occ items)
    (move : pstep term state = .next {turn next with hist := hist}) :
    Boundary term next target occ items := by
  obtain ⟨pos, tape, log, old⟩ := next
  cases event with
  | @leave _ index path _ _ _ _ node hit =>
    have bound := hit
    unfold binderOf at bound
    rw [node] at bound
    cases eq : binder occ index <;> simp [eq] at bound
    subst target
    cases pos <;> simp [pstep, node, eq, turn] at move
    obtain ⟨rfl, rfl, _, _⟩ := move
    exact .enter hit
  | @enter target request _ _ _ hit =>
    obtain ⟨_, _, node, _⟩ := binderOf_mem hit
    obtain ⟨index, path, use⟩ : ∃ index path, term.sub request.occ = some (.var index path) := by
      unfold binderOf at hit
      split at hit <;> try contradiction
      exact ⟨_, _, by assumption⟩
    simp [pstep, node, hit] at move
    split at move <;> try contradiction
    split at move <;> try contradiction
    rename_i same
    rw [same] at move
    cases pos <;> simp [turn] at move
    obtain ⟨rfl, rfl, _, _⟩ := move
    exact .leave use hit

theorem forwardBoundary {target occ items} (path : PathTo term exit state)
    (event : Boundary term state target occ items) :
    ∃ last, Forward term exit last ∧ Boundary term last target occ items := by
  rcases splitPath path with run | back
  · exact ⟨_, run, event⟩
  rcases back.rewind with stop | ⟨prev, _, run, _, _, _, step, _⟩
  · cases event with
    | @leave _ index _ _ _ _ _ node hit =>
      unfold binderOf at hit
      cases eq : binder occ index <;> simp [node, eq] at hit
      simp [pstep, node, eq] at stop
    | enter hit =>
      obtain ⟨_, _, node, _⟩ := binderOf_mem hit
      simp [pstep, node, hit] at stop
      split at stop <;> first | contradiction | split at stop <;> contradiction
  · exact ⟨prev, run, peer event step⟩

theorem Forward.real (run : Forward term exit state) :
    ∃ tail, Queried term (Control.frame state (.p exit :: tail) []) := by
  induction run with
  | start start =>
    cases start with
    | @emit occ index path tape log hist target query node bound eq =>
      subst exit
      refine ⟨tape, Pending.forward query (.head ?_ .refl)⟩
      simp [pstep, node, bound, Control.frame]
    | @promote site tape log hist query =>
      refine ⟨tape, Pending.forward query (.head ?_ .refl)⟩
      simp [pstep, Control.frame]
  | step _ step ih =>
    obtain ⟨tail, query⟩ := ih
    exact ⟨_, Pending.forward query (.head (Control.step_frame step _ _) .refl)⟩

def Descent (term : Term) (mark : Mark) :=
  ∀ exit source, binderOf term exit.occ = some source →
    ∀ state, Forward term exit state → ∀ target occ items, Boundary term state target occ items →
    0 < argDepth target → (∃ other, binderOf term other = some target ∧ other ≠ occ) →
    (mark.binding source).1 ≤ (mark.binding target).1

theorem weak_iff {mark : Mark} : WeakTape term mark ↔ Descent term mark := by
  constructor
  · intro weak ticket source hit last run target occ items event localDepth many
    obtain ⟨tail, query⟩ := run.real
    have framed : Boundary term (Control.frame last (.p ticket :: tail) []) target occ
        (items ++ .p ticket :: tail) := by
      cases event with
      | leave node bound => exact .leave node bound
      | enter bound => exact .enter bound
    exact weak _ query _ _ _ framed localDepth many ticket (by simp [tapeExits_append, tapeExits]) source hit
  · intro descent last query target occ items event localDepth many ticket mem source hit
    obtain ⟨_, _, path, projected⟩ := trace query event mem hit
    obtain ⟨_, run, crossing⟩ := forwardBoundary path projected
    exact descent _ _ hit _ run _ _ _ crossing localDepth many

namespace Calls

open EvalPrefix.Closure

def Floor (term : Term) (mark : Mark) (rank : Nat) (state : PState) :=
  ∀ target occ items, Boundary term state target occ items → 0 < argDepth target →
    (∃ other, binderOf term other = some target ∧ other ≠ occ) → rank ≤ (mark.binding target).1

def Secure (term : Term) (mark : Mark) (rank : Nat) (first : PState) :=
  ∀ last, PReach term first last → Floor term mark rank last

variable {mark : Mark} {rank : Nat}

private theorem independent {other : PState} (same : state.forget = other.forget)
    (good : Floor term mark rank state) : Floor term mark rank other := by
  obtain ⟨pos, tape, log, hist⟩ := other
  intro target occ items event
  apply good target occ items
  obtain ⟨position, stack, saved, old⟩ := state
  cases same
  cases event with
  | leave node hit => exact .leave node hit
  | enter hit => exact .enter hit

private theorem follow {other actual : PState} (same : state.forget = other.forget)
    (step : pstep term state = .next next) (move : pstep term other = .next actual) :
    next.forget = actual.forget := by
  have left := pstep_forget term state
  have right := pstep_forget term other
  rw [step, same] at left
  rw [move] at right
  cases eq : qstep term other.forget <;> simp [eq, Matches] at left right
  exact left.trans right.symm

theorem transfer {first last actual} (run : PReach term first last)
  (safe : Secure term mark rank first)
    (stable : ∀ other : PState, last.forget = other.forget → pstep term other = .stuck)
    (same : first.forget = PState.forget actual) : Secure term mark rank actual := by
  induction run generalizing actual with
  | refl =>
    intro final path
    cases path with
    | refl => exact independent same (safe _ .refl)
    | head move => rw [stable _ same] at move; contradiction
  | head step _ ih =>
    intro final path
    cases path with
    | refl => exact independent same (safe _ .refl)
    | head move rest =>
      exact ih (fun _ path => safe _ (.head step path)) stable (follow same step move) _ rest

private theorem stopped {actual : PState} (stop : pstep term actual = .stuck) : Floor term mark rank actual := by
  intro target occ items event
  cases event with
  | @leave _ index _ _ _ _ _ node hit =>
    unfold binderOf at hit
    cases eq : binder occ index <;> simp [node, eq] at hit
    simp [pstep, node, eq] at stop
  | enter hit =>
    obtain ⟨_, _, node, _⟩ := binderOf_mem hit
    simp [pstep, node, hit] at stop
    split at stop <;> first | contradiction | split at stop <;> contradiction

private theorem unsnoc {first last} (run : PReach term first last) (valid : Reinstatement.Valid term first)
    (size : first.Sized term) : first = last ∨ ∃ prev, PReach term first prev ∧
      Reinstatement.Valid term prev ∧ prev.Sized term ∧ pstep term prev = .next last := by
  induction run with
  | refl => exact .inl rfl
  | head step _ ih =>
    rcases ih (undo valid size step).1 (sized_step size step) with rfl | ⟨_, path, ok, sized, move⟩
    · exact .inr ⟨_, .refl, valid, size, step⟩
    · exact .inr ⟨_, .head step path, ok, sized, move⟩

theorem reverseFloor {first last actual} (run : PReach term first last)
    (valid : Reinstatement.Valid term first) (size : first.Sized term)
    (safe : Secure term mark rank first)
    (stop : ∀ other : PState, (turn first).forget = other.forget → pstep term other = .stuck)
    (same : (turn last).forget = PState.forget actual) : Secure term mark rank actual := by
  intro final path
  induction path generalizing last with
  | refl =>
    rcases unsnoc run valid size with rfl | ⟨prev, prior, ok, sized, step⟩
    · exact stopped (stop _ same)
    obtain ⟨_, _, back, _⟩ := undo ok sized step
    apply independent same
    intro target occ items event
    exact safe prev prior target occ items (peer event back)
  | head move _ ih =>
    rcases unsnoc run valid size with rfl | ⟨prev, prior, ok, sized, step⟩
    · rw [stop _ same] at move; contradiction
    obtain ⟨_, _, back, _⟩ := undo ok sized step
    have aligned := follow same back move
    exact ih prior aligned

theorem fromWalk {first last floor} (run : Pending.Walk term mark floor first last)
    (halt : pstep term last = .stuck) (le : rank ≤ floor) : Secure term mark rank first := by
  induction run with
  | refl =>
    intro final path
    cases path with
    | refl => exact stopped halt
    | head step => rw [halt] at step; contradiction
  | head step bound _ ih =>
    intro final path
    cases path with
    | refl =>
      intro target occ items event _ _
      exact Nat.le_trans le (Pending.Walk.boundary step bound event)
    | head move rest => cases step.symm.trans move; exact ih halt _ rest

structure Reference (term : Term) (mark : Mark) (source site : Addr) (caller captured : EvalPrefix.Closure.Frame) : Prop where
  call : Call term site source caller captured
  secure : Secure term mark (mark.binding source).1 (caller.atRoot (.fn :: site))

variable {source site : Addr} {caller captured : EvalPrefix.Closure.Frame}

theorem rankedCall {table dom cod extra} (call : Call term site source caller captured)
    (level : (mark.binding source).1 = Source.rank table dom)
    (walk : Pending.Walk term mark (Source.rank table (.arr dom cod extra))
      (caller.atRoot (.fn :: site)) (captured.atRoot source)) : Reference term mark source site caller captured := by
  obtain ⟨_, _, lam⟩ := call.lambda
  exact ⟨call, fromWalk walk (by simp [EvalPrefix.Closure.Frame.atRoot, pstep, lam])
    (by rw [level, Source.rank]; omega)⟩

theorem Reference.forward (ref : Reference term mark source site caller captured) (hist : List Addr) :
    Secure term mark (mark.binding source).1 ⟨.down (.fn :: site), [], caller.log, hist⟩ := by
  refine transfer ref.call.compute ref.secure ?_ rfl
  rintro ⟨pos, tape, log, old⟩ eq
  cases eq
  obtain ⟨_, _, lam⟩ := ref.call.lambda
  simp [pstep, lam]

theorem Reference.backward (ref : Reference term mark source site caller captured) (hist : List Addr) :
    Secure term mark (mark.binding source).1 ⟨.up source, [], captured.log, hist⟩ := by
  obtain ⟨fn, _, node⟩ := ref.call.app
  refine reverseFloor ref.call.compute ⟨fn, ?_⟩ ⟨ref.call.sized.1, ref.call.sized.2⟩ ref.secure ?_ rfl
  · change term.sub (.fn :: site) = _; rw [sub_cons, node]; rfl
  · rintro ⟨pos, tape, log, old⟩ eq; cases eq; rfl

def Covered (term : Term) (mark : Mark) (source : Addr) (state : PState) :=
  ∃ site caller captured, Reference term mark source site caller captured ∧
    (state.forget = (caller.atRoot (.fn :: site)).forget ∨
      state.forget = (turn (captured.atRoot source)).forget)

theorem Covered.secure (cover : Covered term mark source state) :
    Secure term mark (mark.binding source).1 state := by
  obtain ⟨site, caller, captured, ref, eq⟩ := cover
  obtain ⟨pos, tape, log, hist⟩ := state
  rcases eq with forward | backward
  · cases forward; exact ref.forward hist
  · cases backward; exact ref.backward hist

theorem rootAscent {addr : Addr} (zero : argDepth addr = 0) (count : Nat) (log hist) :
    Secure term mark rank ⟨.up addr, List.replicate count .q, log, hist⟩ := by
  induction addr generalizing count with
  | nil =>
    intro last run
    cases run with
    | refl => intro _ _ _ event; cases event
    | head move => cases move
  | cons dir addr ih =>
    intro last run
    cases run with
    | refl => intro _ _ _ event; cases event
    | head move rest =>
      cases dir with
      | arg => simp [argDepth] at zero
      | body =>
        cases move
        apply ih zero (count + 1) last
        rw [List.replicate_succ]; exact rest
      | fn =>
        cases count with
        | zero => cases move
        | succ num => rw [List.replicate_succ] at move; cases move; exact ih zero num last rest

theorem weakOfCalls (cover : ∀ ticket addr, binderOf term ticket.occ = some addr →
    TapeFlow.supplied addr = 0 → 0 < (mark.binding addr).1 →
    ∀ first, Origin term ticket first → (first.pos = .up addr → 0 < argDepth addr) →
      Covered term mark addr first) : WeakTape term mark := by
  apply weak_iff.mpr
  intro ticket addr hit last path target occ items event depth many
  by_cases zero : (mark.binding addr).1 = 0
  · rw [zero]; exact Nat.zero_le _
  obtain ⟨tail, query⟩ := path.real
  have framed : Boundary term (Control.frame last (.p ticket :: tail) []) target occ
      (items ++ .p ticket :: tail) := by
    cases event with
    | leave node bound => exact .leave node bound
    | enter bound => exact .enter bound
  have free := TapeFlow.isolated query framed ticket (by simp [tapeExits_append, tapeExits]) addr hit
  have all {finish} (walk : Forward term ticket finish) : Secure term mark (mark.binding addr).1 finish := by
    induction walk with
    | @start first start =>
      by_cases relevant : first.pos = .up addr → 0 < argDepth addr
      · exact (cover _ _ hit free (Nat.pos_of_ne_zero zero) _ start relevant).secure
      cases start with
      | promote => exact False.elim (relevant (by intro eq; cases eq))
      | emit =>
        have same := Classical.byContradiction (fun ne => relevant (fun eq => False.elim (ne eq)))
        cases same
        exact rootAscent (Nat.eq_zero_of_not_pos (fun pos => relevant (fun _ => pos))) 0 _ _
    | step _ move ih => exact fun _ run => ih _ (.head move run)
  exact all path _ .refl target occ items event depth many

end Calls

open SelfBool Environment QueryPrefix

namespace Nullary

variable {mark : Mark} {head : Addr} {level tag later : Nat}

def askAll (tag later : Nat) : List Item := (inspect tag later ⟨[], [], []⟩).tape
def replyAll (tag : Nat) (head : Addr) : List Item := List.replicate tag .q ++ [.p ⟨head, []⟩]

private theorem width : askAll tag later = List.replicate (tag + 1 + later) .q := by
  induction tag with
  | zero => simp [askAll, inspect, ask, Nat.add_comm, List.replicate_succ]
  | succ tag ih =>
    change Item.q :: askAll tag later = _
    rw [ih, show tag.succ + 1 + later = (tag + 1 + later).succ by omega, List.replicate_succ]

inductive SideOf (tag later : Nat) (head : Addr) : List Item → List Addr → Prop where
  | ask : SideOf tag later head (askAll tag later) []
  | reply : SideOf tag later head (replyAll tag head) [head]

def Covered (tag later : Nat) (head : Addr) (items : List Item) (hist : List Addr) :=
  ∃ front tail, SideOf tag later head front hist ∧ items = front ++ tail ∧ Quiet tail

theorem quietBound {tail} (quiet : Quiet tail) : SelfBool.Bounded term mark level tail := by
  intro ticket mem addr hit
  rw [quiet _ mem, binderOf_outside] at hit; contradiction

structure Pair (term : Term) (mark : Mark) (tag later : Nat) (head : Addr) : Prop where
  go : Segment term mark (Start (askAll tag later) []) ⟨.up [], replyAll tag head, [], [head]⟩
  back : Segment term mark (Start (replyAll tag head) [head]) ⟨.up [], askAll tag later, [], []⟩

theorem pair (self : SelfData.Self term mark [] level tag later 0 head) : Pair term mark tag later head := by
  obtain ⟨go, back⟩ := self.routes ⟨[], [], []⟩ rfl (by simp [SelfBool.Bounded, tapeExits])
  constructor
  · simpa [Start, askAll, inspect, ask, replyAll, answer, request, Formation.mark, atPos] using go
  · simpa [Start, askAll, inspect, ask, replyAll, answer, request, atPos] using
      back [head] (fun _ hit => by simp [popNewest, hit])

private theorem extendSafe {tail} (quiet : Quiet tail) (good : Safe term mark state) :
    Safe term mark (state.extend tail) := by
  obtain ⟨pos, items, log, hist⟩ := state
  intro target occ rest event depth many ticket mem addr hit
  have pass {front} (original : Boundary term ⟨pos, items, log, hist⟩ target occ front)
      (eq : rest = front ++ tail) : (mark.binding addr).1 ≤ (mark.binding target).1 := by
    rw [eq, tapeExits_append, List.mem_append] at mem
    exact mem.elim (fun old => quietBound quiet ticket old addr hit)
      (fun old => good _ _ _ original depth many ticket old addr hit)
  simp only [PState.extend] at event
  generalize eq : items ++ tail = extended at event
  cases event with
  | leave node bound => exact pass (.leave node bound) eq.symm
  | @enter _ top _ _ _ bound =>
    cases items with
    | nil =>
      simp at eq; subst tail
      have outside := quiet top (by simp [tapeExits])
      rw [outside, binderOf_outside] at bound; contradiction
    | cons first more =>
      obtain ⟨same, last⟩ := List.cons.inj eq
      subst first
      exact pass (.enter bound) last.symm

private theorem extendRun {tail} (quiet : Quiet tail) (run : Segment term mark state next) :
    Segment term mark (state.extend tail) (next.extend tail) := by
  induction run with
  | refl => exact .refl
  | step move safe _ ih => exact .step (pstep_extend move _) (extendSafe quiet safe) ih

theorem exchange (self : Pair term mark tag later head) {items hist}
    (covered : Covered tag later head items hist) :
    ∃ out final, Segment term mark (Start items hist) ⟨.up [], out, [], final⟩ ∧ Covered tag later head out final := by
  obtain ⟨front, tail, side, rfl, quiet⟩ := covered
  cases side with
  | ask =>
    exact ⟨_, _, extendRun quiet self.go, _, tail, .reply, rfl, quiet⟩
  | reply =>
    exact ⟨_, _, extendRun quiet self.back, _, tail, .ask, rfl, quiet⟩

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

private theorem endSafe {items hist} (segment : Segment term mark state ⟨.up [], items, [], hist⟩)
    (run : PReach term state next) : Safe term mark next := by
  apply Classical.byContradiction
  intro bad
  have rest := segment.exclude run bad
  cases rest with
  | refl => exact bad (by intro _ _ _ event; cases event)
  | head step => cases step

private theorem shorter (self : Pair term mark tag later head)
    {num} (lt : num < tag + 1 + later) :
    ∃ extra, Segment term mark ((Start (List.replicate num .q) []).extend (List.replicate (extra + 1) .q))
      ⟨.up [], replyAll tag head, [], [head]⟩ := by
  let extra := tag + 1 + later - num - 1
  have shape : List.replicate num Item.q ++ .q :: List.replicate extra .q = askAll tag later := by
    rw [width, show tag + 1 + later = num + (extra + 1) by unfold extra; omega, plus, List.replicate_succ]
  refine ⟨extra, ?_⟩
  simp only [Start, PState.extend, List.replicate_succ, shape]
  exact self.go

private theorem inputs (self : Pair term mark tag later head)
    {items hist} (point : OutputPoint term items hist) (num : Nat) :
    Covered tag later head (items ++ List.replicate num .q) hist ∨
      items = [] ∧ hist = [] ∧ num < tag + 1 + later := by
  induction point generalizing num with
  | root =>
    by_cases lt : num < tag + 1 + later
    · exact .inr ⟨rfl, rfl, lt⟩
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lt)
    exact .inl ⟨_, List.replicate extra .q, .ask, by rw [width, plus]; rfl,
      by simp [Quiet, tapeExits_replicate]⟩
  | @arg input history count last base ticket arity index final _ run done _ ih =>
    have actual : Finishes term (Start (input ++ List.replicate count .q) history)
        (.done (base ++ .p ticket :: List.replicate arity .q) final) := ⟨_, run, done⟩
    rcases ih count with full | ⟨rfl, rfl, lt⟩
    · obtain ⟨out, nextHist, segment, result⟩ := exchange self full
      have complete : Finishes term (Start (input ++ List.replicate count .q) history)
          (.done out nextHist) := ⟨_, segment.reach, rfl⟩
      cases actual.unique complete trivial trivial
      obtain ⟨front, tail, side, eq, quiet⟩ := result
      have ends : (∀ ptr, Item.p ptr ∉ front) ∨ ∃ left ptr, front = left ++ [.p ptr] := by
        cases side with
        | ask => left; simp [width]
        | reply => exact .inr ⟨_, _, rfl⟩
      obtain ⟨rest, shape, safe⟩ := quietCut quiet eq.symm ends index num
      exact .inl ⟨_, rest, side, shape, safe⟩
    · obtain ⟨extra, segment⟩ := shorter self lt
      have complete : Finishes term ((Start (List.replicate count .q) []).extend (List.replicate (extra + 1) .q))
          (.done (replyAll tag head) [head]) := ⟨_, segment.reach, rfl⟩
      have eq := PResult.done.inj ((actual.extend (List.replicate (extra + 1) .q)).unique complete trivial trivial)
      have bad := congrArg List.reverse eq.1
      simp only [replyAll, List.reverse_append, List.reverse_replicate, List.reverse_singleton] at bad
      rw [List.replicate_succ] at bad
      cases bad

theorem pad (run : PReach term state next) (tail : List Item) :
    PReach term (state.extend tail) (next.extend tail) := by
  induction run with
  | refl => exact .refl
  | head move _ ih => exact .head (pstep_extend move tail) ih

theorem safeOfPad {tail} (good : Safe term mark (state.extend tail)) : Safe term mark state := by
  intro target occ items event depth many ticket mem addr hit
  have framed : Boundary term (state.extend tail) target occ (items ++ tail) := by
    cases event with
    | leave node bound => exact .leave node bound
    | enter bound => exact .enter bound
  exact good _ _ _ framed depth many ticket (by simp [tapeExits_append, mem]) addr hit

theorem Pair.weak (self : Pair term mark tag later head) : WeakTape term mark := by
  rw [weakTape_iff]
  rintro last ⟨tape, hist, num, point, run⟩
  rcases inputs self point num with full | ⟨rfl, rfl, lt⟩
  · obtain ⟨_, _, segment, _⟩ := exchange self full
    exact endSafe segment run
  · obtain ⟨_, segment⟩ := shorter self lt
    exact safeOfPad (endSafe segment (pad run _))

theorem Pair.ordered (self : Pair term mark tag later head) : OrderedReturns term := by
  intro tape hist point num last run bad
  have impossible {first items final finish} (segment : Segment term mark first ⟨.up [], items, [], final⟩)
      (reach : PReach term first finish) (fail : pstep term finish = .parted) : False := by
    have yes : Finishes term first (.done items final) := ⟨_, segment.reach, rfl⟩
    have no : Finishes term first .parted := ⟨_, reach, fail⟩
    cases yes.unique no trivial trivial
  rcases inputs self point num with full | ⟨rfl, rfl, lt⟩
  · obtain ⟨_, _, segment, _⟩ := exchange self full
    exact impossible segment run bad
  · obtain ⟨extra, segment⟩ := shorter self lt
    apply impossible segment (pad run _)
    obtain ⟨pos, items, log, old⟩ := last
    cases pos with
    | up addr =>
      cases addr with
      | nil => cases bad
      | cons dir _ => cases dir <;> simp [pstep] at bad <;> split at bad <;> contradiction
    | down addr =>
      cases node : term.sub addr with
      | none => simp [pstep, node] at bad
      | some code =>
        cases code with
        | app => simp [pstep, node] at bad
        | var => simp [pstep, node] at bad; split at bad <;> contradiction
        | lam =>
          cases items with
          | nil => simp [pstep, node] at bad
          | cons item rest =>
            cases item <;> simp [pstep, node, PState.extend] at bad ⊢
            split at bad <;> try contradiction
            rename_i hit
            rw [ite_eq_left hit]
            split at bad <;> simp_all

theorem boolean {flag} (self : SelfBool.Self term mark [] level flag head) :
    WeakTape term mark ∧ OrderedReturns term := by
  have general : SelfData.Self term mark [] level (if flag then 0 else 1) (if flag then 1 else 0) 0 head := by
    refine ⟨self.solo, self.bound, ?_⟩
    intro port len small
    cases flag <;> exact self.routes port len small
  exact ⟨(pair general).weak, (pair general).ordered⟩

end Nullary

namespace Mixed
open TapeFlow.Mixed SelfBool.Mixed Nullary

private def boundedAt (term : Term) (mark : Mark) (target : Addr) (items : List Item) :=
  (tapeExits items).all fun ticket => match binderOf term ticket.occ with
    | none => true
    | some addr => decide ((mark.binding addr).1 ≤ (mark.binding target).1)

private theorem bounds {mark : Mark} {target items} (ok : boundedAt term mark target items = true) :
    SelfBool.Bounded term mark (mark.binding target).1 items := by
  intro ticket mem addr hit
  have bound := List.all_eq_true.mp ok ticket mem
  simpa [hit] using bound

private def check (term : Term) (mark : Mark) (state : PState) : Bool :=
  match state.pos with
  | .up _ => true
  | .down addr =>
    (match binderOf term addr with
     | none => true
     | some target => boundedAt term mark target state.tape) &&
    (match state.tape with
     | .p ticket :: rest => binderOf term ticket.occ != some addr || boundedAt term mark addr rest
     | _ => true)

private theorem checked {mark : Mark} (ok : check term mark state = true) : Safe term mark state := by
  intro target occ items event _ _
  cases event with
  | leave _ hit =>
    simp [check, hit] at ok
    exact bounds ok.1
  | enter hit =>
    simp [check, hit] at ok
    exact bounds ok.2

private def follow (term : Term) (mark : Mark) : Nat → PState → Option PState
  | 0, _ => none
  | fuel + 1, first => match pstep term first with
    | .next later => if check term mark first then follow term mark fuel later else none
    | .done _ _ => some first
    | _ => none

private theorem verified {mark : Mark} {fuel} (done : follow term mark fuel state = some next) :
    Segment term mark state next := by
  induction fuel generalizing state with
  | zero => cases done
  | succ fuel ih =>
    rw [follow] at done
    split at done <;> try contradiction
    · rename_i step
      split at done <;> try contradiction
      exact .step step (checked (by assumption)) (ih done)
    · cases done; exact .refl

def answerHead : Addr := [.body, .body, .arg, .body, .fn]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem paths : Pair code marks 1 0 answerHead := by
  constructor <;> exact verified (fuel := 200) rfl

theorem separates : WeakTape code marks ∧ OrderedReturns (share code) ∧
    ∀ (State : Type), ¬ Nonempty (TapeFlow.Flow code marks State) :=
  ⟨paths.weak, (ordered_share_iff code).mpr paths.ordered, faithful.2⟩

end Mixed
end LSL.Source.Scott.TapePath
