import Formalization.EliminationRank

namespace LSL.Source.Scott
open Environment EvalPrefix

private theorem deeper (root : Addr) (port : Port) (before after : Nat) :
    fnAt (fnAt root before) after = fnAt root (before + after) ∧
    ask after (ask before port) = ask (before + after) port := by
  induction after with
  | zero => exact ⟨rfl, rfl⟩
  | succ after ih =>
    constructor
    · exact congrArg (List.cons .fn) ih.1
    · have eq := congrArg Port.tape ih.2
      simp only [ask, Nat.add_succ, List.replicate_succ, List.cons_append] at eq ⊢
      rw [eq]

theorem WeakRanks.HeadUse.descend {decls library group expr index term t root fuel}
    (path : WeakRanks.HeadUse index expr)
    (built : compile decls library fuel group expr = some term)
    (node : Term.sub t root = some term) (port : Port) :
    ∃ count, t.sub (fnAt root count) = some (.var index []) ∧
      PReach t (atPos (.down root) port) (atPos (.down (fnAt root count)) (ask count port)) := by
  induction path generalizing fuel term root port with
  | var =>
    cases fuel with
    | zero => cases built
    | succ fuel =>
      rw [compile.eq_def] at built
      cases built
      exact ⟨0, node, .refl⟩
  | app _ ih =>
    cases fuel with
    | zero => cases built
    | succ fuel =>
      rw [compile.eq_def] at built
      obtain ⟨fn, left, rest⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨arg, _, eq⟩ := Option.bind_eq_some_iff.mp rest
      change some (Term.app fn arg) = some term at eq
      cases eq
      have child : t.sub (.fn :: root) = some fn := by rw [sub_cons, node]; rfl
      obtain ⟨count, found, run⟩ := ih left child (ask 1 port)
      have first : PReach t (atPos (.down root) port) (atPos (.down (.fn :: root)) (ask 1 port)) :=
        .head (by simp [pstep, atPos, node, ask]) .refl
      refine ⟨1 + count, ?_⟩
      rw [← (deeper root port 1 count).1, ← (deeper root port 1 count).2]
      exact ⟨found, EvalPrefix.join first run⟩
  | matchHead _ ih =>
    cases fuel with
    | zero => cases built
    | succ fuel =>
      rw [compile.eq_def] at built
      obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨handlers, _, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨test, compiled, eq⟩ := Option.bind_eq_some_iff.mp rest
      change some (List.foldl Term.app test handlers) = some term at eq
      cases eq
      obtain ⟨child, first⟩ := Environment.descend node port
      obtain ⟨count, found, run⟩ := ih compiled child (ask handlers.length port)
      refine ⟨handlers.length + count, ?_⟩
      rw [← (deeper root port handlers.length count).1, ← (deeper root port handlers.length count).2]
      exact ⟨found, EvalPrefix.join first run⟩

namespace Pending

private theorem sameBinder (root : Addr) (index count : Nat) :
    binder (fnAt root count) index = binder root index := by
  induction count with
  | zero => rfl
  | succ count ih => exact ih

theorem forward {t first last} (query : Queried t first) (run : PReach t first last) :
    Queried t last := by
  obtain ⟨tape, hist, count, point, past⟩ := query
  exact ⟨tape, hist, count, point, EvalPrefix.join past run⟩

def Below (t : Term) (mark : Mark) (exit : Exit) (target : Addr) :=
  ∀ source, binderOf t exit.occ = some source → (mark.binding source).1 < (mark.binding target).1

theorem promote {decls library group fuel expr code t site index target scope mode ctx input zone
    dom cod extra mark exit tape log hist}
    (path : WeakRanks.HeadUse index expr)
    (typed : Checks scope mode ctx expr (.arr dom cod extra)) (entry : ctx[index]? = some (input, zone))
    (built : compile decls library fuel group expr = some code)
    (node : Term.sub t (.fn :: site) = some code) (bound : binder site index = .inr target)
    (inputRank : (Mark.binding mark target).1 = rank scope.table input)
    (domainRank : ∀ source, binderOf t (Exit.occ exit) = some source →
      (mark.binding source).1 = rank scope.table dom)
    (query : Queried t ⟨.up (.arg :: site), tape, exit :: log, hist⟩) :
    ∃ state occ, Queried t state ∧ Boundary t state target occ state.tape ∧
      tapeExits state.tape = tapeExits tape ++ [exit] ∧ Below t mark exit target := by
  let port : Port := ⟨.p exit :: tape, log, hist⟩
  obtain ⟨count, found, run⟩ := path.descend built node port
  have hit : binderOf t (fnAt (.fn :: site) count) = some target := by
    simp [binderOf, found, sameBinder, binder, bound]
  refine ⟨_, _, forward query (.head rfl run), .leave found hit, ?_, ?_⟩
  · exact tapeExits_replicate_append count (.p exit :: tape)
  · intro source hit
    rw [domainRank source hit, inputRank]
    exact path.domain typed entry

open EvalPrefix.Closure

theorem request {decls library group fuel expr code t site index target scope mode ctx input zone
    dom cod extra mark tape lam caller captured occ saved before after output}
    (path : WeakRanks.HeadUse index expr)
    (typed : Checks scope mode ctx expr (.arr dom cod extra)) (entry : ctx[index]? = some (input, zone))
    (built : compile decls library fuel group expr = some code)
    (node : Term.sub t (.fn :: site) = some code) (bound : binder site index = .inr target)
    (inputRank : (Mark.binding mark target).1 = rank scope.table input)
    (call : Call t site lam caller captured) (use : Use t lam occ saved)
    (available : Available t lam occ captured) (domain : (mark.binding lam).1 = rank scope.table dom)
    (query : Queried t (atPos (.down occ) ((captured.localUse saved).port tape before)))
    (argument : Pass t (.arg :: site) ((caller.request occ saved).port tape before)
      ((caller.request occ saved).port output after)) :
    ∃ state head, Queried t state ∧ Boundary t state target head state.tape ∧
      tapeExits state.tape = tapeExits output ++ [⟨occ, saved⟩] ∧
      Below t mark ⟨occ, saved⟩ target := by
  obtain ⟨actual, fetch, same⟩ := call.fetch use available
  have fetched : Queried t ⟨.down (.arg :: site), tape, (caller.request occ saved).log, actual ++ before⟩ :=
    forward query (Control.reach_frame fetch tape before)
  obtain ⟨_, route, _⟩ := argument
  have aligned : SameStacks t ((caller.request occ saved).hist ++ before) (actual ++ before) := by
    intro addr; rw [boundBy_append, boundBy_append, same addr]
  obtain ⟨_, run, _⟩ := replay route aligned
  apply promote path typed entry built node bound inputRank _ (forward fetched run)
  intro source found
  obtain ⟨_, _, variableAt, hit⟩ := use.variableAt
  have eq : binderOf t occ = some lam := by simp [binderOf, variableAt, hit]
  change binderOf t occ = some source at found
  rw [eq] at found
  cases found
  exact domain

def Cross (t : Term) (mark : Mark) (floor : Nat) : Pos → Pos → Prop
  | .down left, .up right =>
      (binderOf t left = some right → floor ≤ (mark.binding right).1) ∧
      (binderOf t right = some left → floor ≤ (mark.binding left).1)
  | _, _ => True

inductive Walk (t : Term) (mark : Mark) (floor : Nat) : PState → PState → Prop where
  | refl {state} : Walk t mark floor state state
  | head {first mid last} : pstep t first = .next mid → Cross t mark floor first.pos mid.pos →
      Walk t mark floor mid last → Walk t mark floor first last

namespace Walk
open Reinstatement
variable {t : Term} {mark : Mark} {floor : Nat} {first mid last : PState}

theorem reach (walk : Walk t mark floor first last) : PReach t first last := by
  induction walk with
  | refl => exact .refl
  | head move _ _ ih => exact .head move ih

theorem append (left : Walk t mark floor first mid) (right : Walk t mark floor mid last) :
    Walk t mark floor first last := by
  induction left with
  | refl => exact right
  | head move check _ ih => exact .head move check (ih right)

theorem frame (walk : Walk t mark floor first last) (tail older) :
    Walk t mark floor (Control.frame first tail older) (Control.frame last tail older) := by
  induction walk with
  | refl => exact .refl
  | head move check _ ih => exact .head (Control.step_frame move tail older) check ih

theorem rehist (walk : Walk t mark floor first last) {hist} (same : SameStacks t first.hist hist) :
    ∃ more, Walk t mark floor {first with hist := hist} {last with hist := more} ∧
      SameStacks t last.hist more := by
  induction walk generalizing hist with
  | refl => exact ⟨_, .refl, same⟩
  | head move check _ ih =>
    obtain ⟨_, step, aligned⟩ := replay_step move same
    obtain ⟨_, path, eq⟩ := ih aligned
    exact ⟨_, .head step check path, eq⟩

theorem reverse (walk : Walk t mark floor first last) (valid : Reinstatement.Valid t first)
    (size : first.Sized t) :
    ∃ hist, Walk t mark floor (turn last) {turn first with hist := hist} ∧ SameStacks t first.hist hist := by
  induction walk with
  | refl => exact ⟨_, .refl, fun _ => rfl⟩
  | @head start next finish move check _ ih =>
    obtain ⟨ok, _, back, eq⟩ := undo valid size move
    obtain ⟨_, path, aligned⟩ := ih ok (sized_step size move)
    obtain ⟨_, final, same⟩ := replay_step back aligned
    have rev : Cross t mark floor (turn next).pos (turn start).pos := by
      cases left : start.pos <;> cases right : next.pos <;>
        simp [turn, Cross, left, right] at check ⊢
      exact check.symm
    exact ⟨_, path.append (.head final rev .refl), fun addr => (eq addr).trans (same addr)⟩

theorem lower {level} (walk : Walk t mark floor first last) (le : level ≤ floor) :
    Walk t mark level first last := by
  induction walk with
  | refl => exact .refl
  | @head start next _ move check _ ih =>
    refine .head move ?_ ih
    cases left : start.pos <;> cases right : next.pos <;> simp [Cross, left, right] at check ⊢
    exact ⟨fun hit => Nat.le_trans le (check.1 hit), fun hit => Nat.le_trans le (check.2 hit)⟩

theorem fetch {site lam caller captured occ saved table dom cod extra}
    (call : Call t site lam caller captured) (use : Use t lam occ saved)
    (ok : Available t lam occ captured) (domain : (mark.binding lam).1 = rank table dom)
    (walk : Walk t mark (rank table (.arr dom cod extra))
      (caller.atRoot (.fn :: site)) (captured.atRoot lam)) :
    ∃ actual, Walk t mark (rank table dom) ((captured.localUse saved).atRoot occ)
      ⟨.down (.arg :: site), [], (caller.request occ saved).log, actual⟩ ∧
      SameStacks t (caller.request occ saved).hist actual := by
  obtain ⟨fn, arg, app⟩ := call.app
  have valid : Reinstatement.Valid t (caller.atRoot (.fn :: site)) := by
    refine ⟨fn, ?_⟩
    change (t.sub site).bind (·.child .fn) = _; rw [app]; rfl
  have size : (caller.atRoot (.fn :: site)).Sized t :=
    ⟨by simpa [Frame.atRoot, Pos.addr] using call.sized.1, call.sized.2⟩
  obtain ⟨prior, reversed, same⟩ := walk.reverse valid size
  obtain ⟨actual, back, aligned⟩ := (reversed.frame [.p ⟨occ, saved⟩] [occ]).rehist (use.align ok)
  obtain ⟨_, _, node, hit⟩ := use.variableAt
  obtain ⟨_, _, lambda⟩ := call.lambda
  refine ⟨actual, .head (mid := ⟨.up lam, [.p ⟨occ, saved⟩], captured.log, occ :: captured.hist⟩)
    ?_ ?_ ((back.lower (level := rank table dom) (by rw [rank]; omega)).append (.head rfl trivial .refl)), ?_⟩
  · simp [pstep, Frame.atRoot, Frame.localUse, node, hit, ← use.depth]
  · simp [Cross, Frame.atRoot, domain, binderOf, lambda]
  · intro addr
    change boundBy t addr (caller.hist ++ [occ]) = _
    refine Eq.trans ?_ (aligned addr)
    change boundBy t addr (caller.hist ++ [occ]) = boundBy t addr (prior ++ [occ])
    rw [boundBy_append, boundBy_append]
    exact congrArg (· ++ boundBy t addr [occ]) (same addr)

theorem down {root count part} (found : t.sub (fnAt root count) = some part) (port : Port) :
    Walk t mark floor (atPos (.down root) port) (atPos (.down (fnAt root count)) (ask count port)) := by
  induction count generalizing part with
  | zero => exact .refl
  | succ count ih =>
    rw [fnAt, sub_cons] at found
    cases parent : t.sub (fnAt root count) with
    | none => simp [parent] at found
    | some term =>
      cases term <;> simp [parent, Term.child] at found
      refine (ih parent).append (.head (mid := atPos (.down (fnAt root (count + 1)))
        (ask (count + 1) port)) ?_ trivial .refl)
      simp [atPos, ask, pstep, parent, fnAt, List.replicate_succ]

private theorem lamOf {target occ} (hit : binderOf t occ = some target) :
    ∃ ann body, t.sub target = some (.lam ann body) := by
  unfold binderOf at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  rename_i bound
  cases hit
  obtain ⟨_, _, node, _⟩ := occ_mem (by assumption) bound
  exact ⟨_, _, node⟩

theorem boundary {target occ tape} (step : pstep t first = .next mid)
    (check : Cross t mark floor first.pos mid.pos) (event : Boundary t first target occ tape) :
    floor ≤ (mark.binding target).1 := by
  cases event with
  | @leave _ index _ _ _ _ _ node bound =>
    unfold binderOf at bound
    rw [node] at bound
    cases hit : binder occ index <;> simp [hit] at bound
    subst target
    simp [pstep, node, hit] at step
    subst mid
    exact check.1 (by simp [binderOf, node, hit])
  | @enter target exit items log hist hit =>
    obtain ⟨_, _, node⟩ := lamOf hit
    simp [pstep, node, hit] at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    rename_i eq
    cases step
    rw [eq] at check
    exact check.2 hit

inductive Protects (t : Term) (mark : Mark) (tail : List Item) : PState → PState → Prop where
  | refl {state} : Protects t mark tail state state
  | head {start next finish} : pstep t start = .next next →
      (∀ target occ tape, Boundary t start target occ tape →
        ∀ exit ∈ tapeExits tail, exit ∈ tapeExits tape ∧
          ∀ source, binderOf t exit.occ = some source → (mark.binding source).1 ≤ (mark.binding target).1) →
      Protects t mark tail next finish → Protects t mark tail start finish

theorem protects (walk : Walk t mark floor first last) (tail : List Item) (older : List Addr)
    (small : ∀ exit ∈ tapeExits tail, ∀ source, binderOf t exit.occ = some source →
      (mark.binding source).1 ≤ floor) :
    Protects t mark tail (Control.frame first tail older) (Control.frame last tail older) := by
  induction walk with
  | refl => exact .refl
  | @head start next finish move check _ ih =>
    have step := Control.step_frame move tail older
    refine .head step ?_ ih
    intro target occ tape event exit mem
    refine ⟨?_, fun source hit => Nat.le_trans (small exit mem source hit) (boundary step check event)⟩
    have suffix : tail <:+ tape := by
      obtain ⟨pos, items, log, hist⟩ := start
      cases pos with
      | up => cases event
      | down addr =>
        cases items with
        | nil =>
          cases event with
          | leave => exact ⟨[], rfl⟩
          | enter hit =>
            obtain ⟨_, _, node⟩ := lamOf hit
            simp [pstep, node] at move
        | cons item rest =>
          cases event
          · exact ⟨_, rfl⟩
          · exact ⟨rest, rfl⟩
    obtain ⟨prefixItems, rfl⟩ := suffix
    rw [tapeExits_append]
    exact List.mem_append_left _ mem

theorem via {decls library group fuel expr code root index scope mode ctx input zone result
    site lam caller captured saved cod extra}
    (path : WeakRanks.HeadUse index expr) (typed : Checks scope mode ctx expr result)
    (entry : ctx[index]? = some (input, zone))
    (built : compile decls library fuel group expr = some code)
    (node : t.sub root = some code) (bound : binder root index = .inr lam)
    (depth : List.length saved = argDepth root - argDepth lam)
    (domain : (mark.binding lam).1 = rank scope.table input)
    (call : Call t site lam caller captured) (ready : Ready t lam captured)
    (compute : Walk t mark (rank scope.table (.arr input cod extra))
      (caller.atRoot (.fn :: site)) (captured.atRoot lam)) :
    ∃ count actual, let occ := fnAt root count
      Use t lam occ saved ∧
      Walk t mark (rank scope.table result) ((captured.localUse saved).atRoot root)
        ⟨.down (.arg :: site), List.replicate count .q, (caller.request occ saved).log, actual⟩ ∧
      SameStacks t (caller.request occ saved).hist actual := by
  let port : Port := ⟨[], saved ++ captured.log, captured.hist⟩
  obtain ⟨count, found, _⟩ := path.descend built node port
  have depthEq (num : Nat) : argDepth (fnAt root num) = argDepth root := by
    induction num with
    | zero => rfl
    | succ num ih => simpa [fnAt] using ih
  have use : Use t lam (fnAt root count) saved :=
    ⟨⟨index, [], found, by rw [sameBinder, bound]⟩, by rw [depthEq, depth]⟩
  obtain ⟨actual, fetchPath, same⟩ := fetch call use (ready _ _ use) domain compute
  have prefixPath := down (mark := mark) (floor := rank scope.table result) found port
  have tailPath := (fetchPath.lower (path.bound typed entry)).frame (List.replicate count .q) []
  refine ⟨count, actual, use, ?_, same⟩
  simp only [Control.frame, Frame.atRoot, Frame.localUse, List.nil_append, List.append_nil] at tailPath
  simp only [atPos, ask, port, List.append_nil] at prefixPath
  exact prefixPath.append tailPath

end Walk
theorem handler {scope mode ctx test ann branches family index input zone dom cod extra
    decls library fuel group testCode t root before handler after target mark occ saved log hist tape token}
    (path : WeakRanks.HeadUse index test)
    (typed : Checks scope mode ctx (.casesOnData test ann branches family) (.arr dom cod extra))
    (entry : ctx[index]? = some (input, zone))
    (built : compile decls library fuel group test = some testCode)
    (node : Term.sub t root = some (List.foldl Term.app testCode (before ++ handler :: after)))
    (bound : binder root index = .inr target)
    (use : Use t (armAt root after.length) occ saved)
    (inputRank : (Mark.binding mark target).1 = rank scope.table input)
    (domain : (mark.binding (armAt root after.length)).1 = rank scope.table dom)
    (query : Queried t ⟨.down occ, tape, saved ++ token :: log, hist⟩) :
    ∃ state head, Queried t state ∧ Boundary t state target head state.tape ∧
      tapeExits state.tape = tapeExits tape ++ [⟨occ, saved⟩, token] ∧
      Below t mark ⟨occ, saved⟩ target := by
  have low := (WeakRanks.HeadUse.matchHead path).domain typed entry
  obtain ⟨idx, labels, varNode, binding⟩ := use.variableAt
  let exit := Exit.mk occ saved
  let site := fnAt root after.length
  let port : Port := ⟨.p token :: .p exit :: tape, log, occ :: hist⟩
  have first : Queried t (atPos (.down (.fn :: site)) port) := by
    refine forward query (.head (s' := ⟨.up (.arg :: site), .p exit :: tape, token :: log, occ :: hist⟩)
      ?_ (.head rfl .refl))
    have depth := use.depth
    simp [armAt] at depth
    simp [pstep, varNode, binding, ← depth, exit, armAt, site]
  rw [List.foldl_append, List.foldl_cons] at node
  have parent := (Environment.descend node port).1
  have child : t.sub (.fn :: site) = some (List.foldl Term.app testCode before) := by
    rw [sub_cons, show t.sub site = _ from parent]; rfl
  obtain ⟨sub, earlier⟩ := Environment.descend child port
  obtain ⟨count, found, run⟩ := path.descend built sub (ask before.length port)
  have hit : binderOf t (fnAt (fnAt (.fn :: site) before.length) count) = some target := by
    simp [binderOf, found, sameBinder, site, binder, bound]
  refine ⟨_, _, forward (forward first earlier) run, .leave found hit, ?_, ?_⟩
  · simp [atPos, ask, tapeExits_replicate_append, port, tapeExits, List.append_assoc, exit]
  · intro source eq
    change binderOf t occ = some source at eq
    have actual : binderOf t occ = some (armAt root after.length) := by simp [binderOf, varNode, binding]
    rw [actual] at eq
    cases eq
    rw [domain, inputRank]
    exact low

namespace Direct
open WeakRanks WeakRanks.Direct
open _root_.LSL.Source.Scott.Examples (decls)

private def start := match stop code 53 (.first 2) with
  | .next state => state
  | _ => .first 2

private def selectorRoot : Addr := .fn :: .body :: param
private def testCode := (compile decls [] 8 none choose).get (by decide)
private def armCode := (compile decls [] 8 none arm).get (by decide)
private def argument : Addr := .fn :: .body :: selectedParam
private def token := start.log.headD Exit.outside

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem fromSource (mark : Mark) (input : (mark.binding param).1 = rank slots high)
    (selectedRank : (mark.binding selectedParam).1 = rank slots ident) :
    ∃ state head, Queried code state ∧ Boundary code state param head state.tape ∧
      tapeExits state.tape = [⟨argument, []⟩, token] ∧
      binderOf code argument = some selectedParam ∧ Below code mark ⟨argument, []⟩ param := by
  have query : Queried code ⟨.down argument, start.tape, [] ++ token :: start.log.drop 1, start.hist⟩ :=
    ⟨[], [], 2, .root, stop_reach (n := 53) rfl⟩
  have path : WeakRanks.HeadUse 0 choose := .matchHead .var
  have built : compile decls [] 8 none choose = some testCode := rfl
  have node : code.sub selectorRoot = some (List.foldl Term.app testCode ([] ++ armCode :: [armCode])) := rfl
  have useAt : Use code (armAt selectorRoot 1) argument [] := ⟨⟨0, [], rfl, rfl⟩, rfl⟩
  obtain ⟨state, head, reached, event, exits, low⟩ := handler (before := []) (after := [armCode])
    (handler := armCode) (input := high) (zone := .loc) (target := param) (saved := [])
    path selected rfl built node rfl useAt input selectedRank query
  exact ⟨state, head, reached, event, exits, rfl, low⟩

end Direct
end Pending
end LSL.Source.Scott
