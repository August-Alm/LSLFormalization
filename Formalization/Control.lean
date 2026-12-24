import Formalization.WeakRanks
import Formalization.BoxRoute

namespace LSL.Source.Scott.Control

def frame (s : PState) (tail : List Item) (older : List Addr) : PState :=
  { s with tape := s.tape ++ tail, hist := s.hist ++ older }

private theorem pop_frame {t b hist occ rest} (pop : popNewest t b hist = some (occ, rest))
    (older : List Addr) : popNewest t b (hist ++ older) = some (occ, rest ++ older) := by
  induction hist generalizing rest with
  | nil => cases pop
  | cons head more ih =>
    by_cases hit : binderOf t head = some b
    · simp [popNewest, hit] at pop ⊢
      simp_all
    · cases eq : popNewest t b more with
      | none => simp [popNewest, hit, eq] at pop
      | some pair =>
        obtain ⟨found, remaining⟩ := pair
        simp [popNewest, hit, eq] at pop
        obtain ⟨rfl, rfl⟩ := pop
        simp [popNewest, hit, ih eq]

private theorem step_older {t s next} (step : pstep t s = .next next) (older : List Addr) :
    pstep t {s with hist := s.hist ++ older} = .next {next with hist := next.hist ++ older} := by
  obtain ⟨pos, tape, log, old⟩ := s
  cases pos with
  | up addr =>
    cases addr with
    | nil => cases step
    | cons dir addr =>
      cases dir with
      | body => simp [pstep] at step; subst next; rfl
      | arg => cases log <;> simp [pstep] at step; subst next; rfl
      | fn =>
        cases tape with
        | nil => cases step
        | cons item rest => cases item <;> simp [pstep] at step <;> subst next <;> rfl
  | down addr =>
    cases sub : t.sub addr with
    | none => simp [pstep, sub] at step
    | some term =>
      cases term with
      | app => simp [pstep, sub] at step; subst next; simp [pstep, sub]
      | var index =>
        cases eq : binder addr index <;> simp [pstep, sub, eq] at step
        subst next; simp [pstep, sub, eq]
      | lam =>
        cases tape with
        | nil => simp [pstep, sub] at step
        | cons item rest =>
          cases item with
          | q => simp [pstep, sub] at step; subst next; simp [pstep, sub]
          | p exit =>
            by_cases hit : binderOf t exit.occ = some addr
            · cases pop : popNewest t addr old with
              | none => simp [pstep, sub, hit, pop] at step
              | some pair =>
                obtain ⟨occ, more⟩ := pair
                by_cases same : occ = exit.occ <;> simp [pstep, sub, hit, pop, same] at step
                subst next; simp [pstep, sub, hit, pop_frame pop older, same]
            · simp [pstep, sub, hit] at step

theorem step_frame {t s next} (step : pstep t s = .next next) (tail older) :
    pstep t (frame s tail older) = .next (frame next tail older) :=
  step_older (pstep_extend step tail) older

theorem reach_frame {t s last} (run : PReach t s last) (tail older) :
    PReach t (frame s tail older) (frame last tail older) := by
  induction run with
  | refl => exact .refl
  | head step _ ih => exact .head (step_frame step tail older) ih

structure Bracket (t : Term) (start last : PState) : Prop where
  run : ∃ next, pstep t start = .next next ∧ PReach t next last
  history : SameStacks t start.hist last.hist
  exits : SameStacks t (start.live.map Exit.occ) (last.live.map Exit.occ)

theorem Bracket.restore {t start last} (block : Bracket t start last) (tail older)
    (agree : Agree t (frame start tail older)) : Restores t (frame start tail older) := by
  obtain ⟨next, step, run⟩ := block.run
  refine ⟨_, _, step_frame step tail older, reach_frame run tail older, ?_⟩
  intro binder
  have project (state : PState) : (frame state tail older).live =
      Exit.trees (tapeExits tail) ++ state.live := by
    simp only [frame, PState.live, tapeExits_append, Exit.trees_append, List.append_assoc]
  have before := agree binder
  rw [project, List.map_append] at before ⊢
  simp only [frame, boundBy_append] at before ⊢
  rw [← block.history binder, ← block.exits binder]
  exact before

def Shielded (t : Term) (state : PState) : Prop :=
  ∃ start last tail older, Bracket t start last ∧
    state = {frame start tail older with hist := state.hist} ∧
    SameStacks t (start.hist ++ older) state.hist

theorem shielded_restore {t state} (shield : Shielded t state) (agree : Agree t state) :
    Restores t state := by
  obtain ⟨start, last, tail, older, block, shape, same⟩ := shield
  have base : Agree t (frame start tail older) := by
    intro binder
    refine (same binder).trans ((agree binder).trans ?_)
    rw [shape]; rfl
  have result := (block.restore tail older base).replay (hist := state.hist) same
  exact shape.symm ▸ result

theorem ordered {t} (remaining : ∀ state, Queried t state → Agree t state →
    ¬ Shielded t state → state.Separated t) : OrderedReturns t := by
  apply Checkpoints.ordered
  intro state query agree
  by_cases shield : Shielded t state
  · exact .inr (shielded_restore shield agree)
  · exact .inl (remaining state query agree shield)

namespace Selection

open WeakRanks

def event : PState := match stop plain 105 (.first 2) with
  | .next state => state
  | _ => .first 2

def active : PState := {event with tape := event.tape.take 3, hist := event.hist.drop 1}

def finish : PState := match stop plain 55 active with
  | .next state => state
  | _ => active

set_option maxRecDepth 32768
set_option maxHeartbeats 6400000

theorem bracket : Bracket plain active finish := by
  have run : PReach plain active finish := stop_reach (n := 55) rfl
  have history : active.hist = finish.hist := by decide +kernel
  have exits : active.live.map Exit.occ = finish.live.map Exit.occ := by decide +kernel
  refine ⟨?_, by rw [history]; exact fun _ => rfl, by rw [exits]; exact fun _ => rfl⟩
  have distinct : active.pos ≠ finish.pos := by decide +kernel
  generalize active = start, finish = last at run distinct ⊢
  cases run with
  | refl => exact False.elim (distinct rfl)
  | head step rest => exact ⟨_, step, rest⟩

theorem actual : Queried plain event ∧ Shielded plain event ∧ Restores plain event := by
  have agree : Agree plain event := agreesOnLive_sound (by decide +kernel)
  have shield : Shielded plain event := by
    let tail := event.tape.drop 3
    let older := event.hist.take 1
    have base : Agree plain (frame active tail older) := agreesOnLive_sound (by decide +kernel)
    refine ⟨active, finish, tail, older, bracket, rfl, ?_⟩
    intro binder
    exact (base binder).trans (agree binder).symm
  exact ⟨⟨[], [], 2, .root, stop_reach (t := plain) (n := 105) (start := .first 2) (last := event) rfl⟩,
    shield, shielded_restore shield agree⟩

def rival := frame active [.p ⟨other, []⟩] [other]

theorem stress : ¬ rival.Separated plain ∧ Restores plain rival := by
  refine ⟨?_, bracket.restore _ _ (agreesOnLive_sound (by decide +kernel))⟩
  intro sep
  have pos : rival.pos = .down use := rfl
  have sub : plain.sub use = some (.var 0 []) := rfl
  simp only [PState.Separated, pos, sub] at sep
  have mem : ((Exit.trees (tapeExits rival.tape)).map Exit.occ)[0]? = some other := by decide +kernel
  obtain ⟨exit, member, hit⟩ := List.mem_map.mp (List.mem_iff_getElem?.mpr ⟨0, mem⟩)
  exact (by decide : other ≠ use) (hit.symm.trans (sep param rfl exit member (by rw [hit]; rfl)))

end Selection

open BoxRoute

structure Switch (t : Term) (root branch : Addr) (pending : List Addr) (saved : List Exit) : Prop where
  below : root <:+ branch
  outside : ∀ occ ∈ pending, ∀ binder, binderOf t occ = some binder → ¬ branch <:+ binder
  enter : ∀ log, ∃ actual, PReach t ⟨.down root, [], log, []⟩ ⟨.down branch, [], saved ++ log, actual⟩ ∧
    SameStacks t pending actual
  leave : ∀ log, ∃ actual, PReach t ⟨.up branch, [], saved ++ log, pending⟩ ⟨.up root, [], log, actual⟩ ∧
    SameStacks t [] actual

private theorem join {t first mid last} (left : PReach t first mid) (right : PReach t mid last) :
    PReach t first last := by
  induction left with
  | refl => exact right
  | head step _ ih => exact .head step (ih right)

theorem Switch.route {t root branch pending saved input output}
    (switch : Switch t root branch pending saved) (body : Route t branch input output) :
    Route t root input output := by
  have lift {port} (inside : Local t branch port) : Local t root port :=
    fun occ mem binder hit => switch.below.trans (inside occ mem binder hit)
  refine ⟨lift body.start, lift body.finish, ?_⟩
  intro log hist
  have commute {port} (inside : Local t branch port) :
      SameStacks t (port.active ++ (pending ++ hist)) (pending ++ (port.active ++ hist)) := by
    intro binder
    simp only [boundBy_append]
    by_cases below : branch <:+ binder
    · have empty : boundBy t binder pending = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro occ mem
        obtain ⟨present, hit⟩ := List.mem_filter.mp mem
        exact switch.outside occ present binder (of_decide_eq_true hit) below
      simp [empty]
    · have empty : boundBy t binder port.active = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro occ mem
        obtain ⟨present, hit⟩ := List.mem_filter.mp mem
        exact below (inside occ present binder (of_decide_eq_true hit))
      simp [empty]
  have append {left right} (same : SameStacks t left right) (rest : List Addr) :
      SameStacks t (left ++ rest) (right ++ rest) := by
    intro binder
    rw [boundBy_append, boundBy_append, same]
  obtain ⟨_, entry, inStacks⟩ := switch.enter log
  obtain ⟨_, exit, outStacks⟩ := switch.leave log
  obtain ⟨_, run, stacks⟩ := body.run (saved ++ log) (pending ++ hist)
  obtain ⟨actual, middle, same⟩ := replay run (hist := _ ++ (input.active ++ hist))
    (fun binder => (commute body.start binder).trans (append inStacks _ binder))
  have first := reach_frame entry input.tape (input.active ++ hist)
  have last := reach_frame exit output.tape (output.active ++ hist)
  obtain ⟨_, back, final⟩ := replay last (hist := actual) (fun binder =>
    (commute body.finish binder).symm.trans ((stacks binder).trans (same binder)))
  exact ⟨_, join first (join middle back), fun binder =>
    (append outStacks (output.active ++ hist) binder).trans (final binder)⟩

def chosen (root : Addr) (flag : Bool) : Addr :=
  if flag then .arg :: .fn :: root else .arg :: root

def control (root : Addr) : Addr := .body :: .body :: .fn :: .fn :: root

theorem booleanSwitch {t : Term} {root yes no} (flag : Bool)
    (node : t.sub root = some (.app (.app (constructor 2 (if flag then 0 else 1) 0) yes) no)) :
    Switch t root (chosen root flag) [control root] [⟨control root, []⟩] := by
  have shape : t.sub root = some (.app (.app (.lam .o (.lam .o (.var (if flag then 1 else 0) []))) yes) no) := by
    cases flag <;> exact node
  have sub (edge addr) : t.sub (edge :: addr) = (t.sub addr).bind (fun term => term.child edge) := rfl
  constructor
  · cases flag
    · exact ⟨[.arg], rfl⟩
    · exact ⟨[.arg, .fn], rfl⟩
  · intro occ mem binderAddr hit below
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨pre, eq⟩ := below
    cases flag <;> simp [binderOf, control, sub, shape, Term.child, binder] at hit <;>
      rw [← hit] at eq <;> have count := congrArg argDepth eq <;>
      simp [chosen, argDepth, List.count_append] at count <;> omega
  · intro log
    refine ⟨[control root], stop_reach (n := if flag then 6 else 8) ?_, fun _ => rfl⟩
    cases flag <;> simp [stop, pstep, chosen, control, sub, shape, Term.child, binder, argDepth]
  · intro log
    refine ⟨[], stop_reach (n := if flag then 6 else 8) ?_, fun _ => rfl⟩
    cases flag <;> simp [stop, pstep, chosen, control, sub, shape, Term.child, binder, binderOf,
      popNewest, Exit.occ, Exit.saved]

def reply (flag : Bool) (token : Exit) (pending : List Addr) : Port :=
  ⟨if flag then [.p token] else [.q, .p token], pending⟩

theorem computed {t : Term} {root test yes no flag token pending}
    (node : t.sub root = some (.app (.app test yes) no))
    (forward : Route t (.fn :: .fn :: root) (questions [] root) (reply flag token pending))
    (reverse : Route t (.fn :: .fn :: root) (reply flag token pending) (questions [] root)) :
    Switch t root (chosen root flag) pending [token] := by
  have fn : t.sub (.fn :: root) = some (.app test yes) := by
    change (t.sub root).bind _ = _
    rw [node]; rfl
  constructor
  · cases flag
    · exact ⟨[.arg], rfl⟩
    · exact ⟨[.arg, .fn], rfl⟩
  · intro occ mem binder hit below
    have inside := forward.finish occ mem binder hit
    obtain ⟨left, first⟩ := inside
    obtain ⟨right, second⟩ := below
    have eq := congrArg List.reverse (first.trans second.symm)
    cases flag <;> simp [chosen] at eq
  · intro log
    obtain ⟨more, run, same⟩ := forward.run log []
    refine ⟨more, join (stop_reach (n := 2) ?_) (join run (stop_reach (n := if flag then 1 else 2) ?_)), ?_⟩
    · simp [stop, pstep, node, fn, questions]
    · cases flag <;> rfl
    · simpa [reply] using same
  · intro log
    obtain ⟨more, run, same⟩ := reverse.run log []
    refine ⟨more, join (stop_reach (n := if flag then 1 else 2) ?_) (join run (stop_reach (n := 2) ?_)), same⟩
    · cases flag <;> simp [chosen, stop, pstep, fn, reply]
    · rfl

theorem selected {decls library group test yes no family decl result flag input output}
    {token : Addr → Exit} {pending : Addr → List Addr}
    (lookup : decls[family]? = some (decl : DataDecl)) (layout : decl.constructors = [[], []])
    (forward : Implements decls library group test (questions [])
      (fun addr => reply flag (token addr) (pending addr)))
    (reverse : Implements decls library group test
      (fun addr => reply flag (token addr) (pending addr)) (questions []))
    (body : Implements decls library group (if flag then yes else no) input output) :
    Implements decls library group (.casesOnData test result [yes, no] family)
      (fun root => input (chosen root flag)) (fun root => output (chosen root flag)) := by
  intro fuel term built t root node
  cases fuel with
  | zero => cases built
  | succ fuel =>
    rw [compile.eq_def] at built
    cases testEq : compile decls library fuel group test with
    | none => simp [lookup, guard, testEq] at built
    | some cond =>
      cases yesEq : compile decls library fuel group yes with
      | none => simp [lookup, layout, guard, testEq, yesEq] at built
      | some left =>
        cases noEq : compile decls library fuel group no with
        | none => simp [lookup, layout, guard, testEq, yesEq, noEq] at built
        | some right =>
          have shape : term = .app (.app cond left) right := by
            simp [lookup, layout, guard, testEq, yesEq, noEq, lambdas] at built
            exact built.symm
          subst term
          have sub (edge addr) : t.sub (edge :: addr) = (t.sub addr).bind (fun part => part.child edge) := rfl
          have selector : t.sub (.fn :: .fn :: root) = some cond := by rw [sub, sub, node]; rfl
          apply (computed node (forward fuel cond testEq t _ selector)
            (reverse fuel cond testEq t _ selector)).route
          cases flag
          · exact body fuel right noEq t _ (by rw [chosen, ite_eq_right (by decide), sub, node]; rfl)
          · exact body fuel left yesEq t _ (by rw [chosen, ite_eq_left rfl, sub, sub, node]; rfl)

end LSL.Source.Scott.Control
