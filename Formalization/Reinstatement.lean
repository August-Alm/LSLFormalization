import Formalization.CallOrigins

namespace LSL.Source.Scott

namespace Reinstatement

def Matches (t : Term) (active older actual : List Addr) :=
  SameStacks t (active ++ older) actual

theorem liftRun {t first last} (run : PReach t first last) (tail : List Item)
    {older actual} (aligned : Matches t first.hist older actual) :
    ∃ more, PReach t {Control.frame first tail [] with hist := actual}
      {Control.frame last tail [] with hist := more} ∧ Matches t last.hist older more :=
  replay (Control.reach_frame run tail older) aligned

def Preserves (t : Term) (binderAddr : Addr) (first last : PState) :=
  PReach t first last ∧ boundBy t binderAddr last.hist = boundBy t binderAddr first.hist

theorem Preserves.trans {t binderAddr first mid last}
    (left : Preserves t binderAddr first mid) (right : Preserves t binderAddr mid last) :
    Preserves t binderAddr first last := by
  refine ⟨?_, right.2.trans left.2⟩
  have run := left.1
  clear left
  induction run with
  | refl => exact right.1
  | head step _ ih => exact .head step (ih right)

theorem Preserves.lift {t binderAddr first last} (cert : Preserves t binderAddr first last)
    (tail : List Item) {older actual} (aligned : Matches t first.hist older actual) :
    ∃ more, Preserves t binderAddr {Control.frame first tail [] with hist := actual}
      {Control.frame last tail [] with hist := more} ∧ Matches t last.hist older more := by
  obtain ⟨more, run, eq⟩ := liftRun cert.1 tail aligned
  refine ⟨more, ⟨run, ?_⟩, eq⟩
  change boundBy t binderAddr more = boundBy t binderAddr actual
  rw [← eq binderAddr, ← aligned binderAddr, boundBy_append, boundBy_append, cert.2]

theorem Preserves.pop {t binderAddr first last occ rest}
    (cert : Preserves t binderAddr first last)
    (pop : popNewest t binderAddr first.hist = some (occ, rest)) :
    ∃ remaining, popNewest t binderAddr last.hist = some (occ, remaining) ∧
      boundBy t binderAddr remaining = boundBy t binderAddr rest := by
  obtain ⟨top, _⟩ := pop_view pop
  obtain ⟨remaining, hit, eq, _⟩ := popNewest_of_boundBy t binderAddr last.hist _ _ (cert.2.trans top)
  exact ⟨remaining, hit, eq⟩

def turn (state : PState) : PState :=
  {state with pos := match state.pos with | .up addr => .down addr | .down addr => .up addr}

def Valid (t : Term) (state : PState) := ∃ term, t.sub state.pos.addr = some term

private theorem undo {t : Term} {s next : PState} (valid : Valid t s) (size : s.Sized t)
    (step : pstep t s = .next next) : Valid t next ∧
      ∃ hist, pstep t (turn next) = .next {turn s with hist := hist} ∧ SameStacks t s.hist hist := by
  obtain ⟨pos, tape, log, hist⟩ := s
  obtain ⟨term, sub⟩ := valid
  cases pos with
  | up path =>
    cases path with
    | nil => cases step
    | cons edge addr =>
      change (t.sub addr).bind (·.child edge) = some term at sub
      cases parent : t.sub addr with
      | none => simp [parent] at sub
      | some node =>
        cases edge <;> cases node <;> simp [parent, Term.child] at sub
        case body.lam =>
          cases step
          exact ⟨⟨_, parent⟩, hist, by simp [turn, pstep, parent], fun _ => rfl⟩
        case fn.app =>
          cases tape with
          | nil => cases step
          | cons item rest =>
            cases item <;> cases step
            · exact ⟨⟨_, parent⟩, hist, by simp [turn, pstep, parent], fun _ => rfl⟩
            · exact ⟨⟨_, by change (t.sub addr).bind (·.child .arg) = _; rw [parent]; rfl⟩,
                hist, rfl, fun _ => rfl⟩
        case arg.app =>
          cases log with
          | nil => cases step
          | cons exit rest =>
            cases step
            exact ⟨⟨_, by change (t.sub addr).bind (·.child .fn) = _; rw [parent]; rfl⟩,
              hist, rfl, fun _ => rfl⟩
  | down addr =>
    change t.sub addr = some term at sub
    cases term with
    | app =>
      simp [pstep, sub] at step
      subst next
      exact ⟨⟨_, by change (t.sub addr).bind (·.child .fn) = _; rw [sub]; rfl⟩,
        hist, rfl, fun _ => rfl⟩
    | var index path =>
      cases bound : binder addr index with
      | inl => simp [pstep, sub, bound] at step
      | inr target =>
        simp [pstep, sub, bound] at step
        subst next
        obtain ⟨ann, body, lam, _⟩ := occ_mem sub bound
        refine ⟨⟨_, lam⟩, hist, ?_, fun _ => rfl⟩
        simp [turn, pstep, lam, binderOf, sub, bound, popNewest, Exit.occ, Exit.saved]
    | lam =>
      cases tape with
      | nil => simp [pstep, sub] at step
      | cons item rest =>
        cases item with
        | q =>
          simp [pstep, sub] at step
          subst next
          exact ⟨⟨_, by change (t.sub addr).bind (·.child .body) = _; rw [sub]; rfl⟩,
            hist, rfl, fun _ => rfl⟩
        | p exit =>
          obtain ⟨occ, saved⟩ := exit
          by_cases hit : binderOf t occ = some addr
          · cases pop : popNewest t addr hist with
            | none => simp [pstep, sub, Exit.occ, hit, pop] at step
            | some pair =>
              obtain ⟨found, remaining⟩ := pair
              by_cases eq : found = occ
              · subst found
                simp [pstep, sub, Exit.occ, Exit.saved, hit, pop] at step
                subst next
                have sizes := size.2
                rw [live_tape] at sizes
                have len := sizes (.mk occ saved) (by simp) addr hit
                change saved.length + argDepth addr = argDepth occ at len
                have diff : argDepth occ - argDepth addr = saved.length := by omega
                have info : ∃ index path, t.sub occ = some (.var index path) ∧ binder occ index = .inr addr := by
                  unfold binderOf at hit
                  split at hit
                  · split at hit
                    · rename_i bound
                      cases hit
                      exact ⟨_, _, by assumption, bound⟩
                    · contradiction
                  · contradiction
                obtain ⟨index, path, use, bound⟩ := info
                refine ⟨⟨_, use⟩, occ :: remaining, ?_, ?_⟩
                · simp [turn, pstep, use, bound, diff]
                · obtain ⟨top, others⟩ := pop_view pop
                  intro target
                  change boundBy t target hist = boundBy t target (occ :: remaining)
                  by_cases same : target = addr
                  · subst target; rw [boundBy_cons_of hit, top]
                  · rw [boundBy_cons_ne (by simp [hit, Ne.symm same]), others target same]
              · simp [pstep, sub, Exit.occ, hit, pop, eq] at step
          · simp [pstep, sub, Exit.occ, hit] at step

theorem reverseRun {t first last} (run : PReach t first last) (valid : Valid t first)
    (size : first.Sized t) : ∃ hist, PReach t (turn last) {turn first with hist := hist} ∧
      SameStacks t first.hist hist := by
  induction run with
  | refl => exact ⟨_, .refl, fun _ => rfl⟩
  | @head first mid last step rest ih =>
    obtain ⟨ok, hist, back, eq⟩ := undo valid size step
    obtain ⟨active, path, aligned⟩ := ih ok (sized_step size step)
    obtain ⟨more, final, same⟩ := replay (.head back .refl) aligned
    have join {start middle finish} (left : PReach t start middle) (right : PReach t middle finish) :
        PReach t start finish := by
      induction left with
      | refl => exact right
      | head move _ hyp => exact .head move (hyp right)
    exact ⟨more, join path final, fun b => (eq b).trans (same b)⟩

theorem Matches.cons {t older actual rest occ binderAddr active}
    (hit : binderOf t occ = some binderAddr)
    (pop : popNewest t binderAddr actual = some (occ, rest))
    (aligned : Matches t active older rest) : Matches t (occ :: active) older actual := by
  obtain ⟨head, others⟩ := pop_view pop
  intro target
  rw [List.cons_append]
  by_cases eq : target = binderAddr
  · subst target; rw [boundBy_cons_of hit, head, aligned binderAddr]
  · rw [boundBy_cons_ne (by simp [hit, Ne.symm eq]), aligned target, others target eq]

theorem Matches.split {t active fresh} (older : List Addr)
    (clear : ∀ occ ∈ active, ∀ target, binderOf t occ = some target →
      ∀ addr ∈ fresh, binderOf t addr ≠ some target) :
    Matches t active (fresh ++ older) (fresh ++ active ++ older) := by
  intro target
  simp only [boundBy_append, List.append_assoc]
  by_cases used : ∃ occ ∈ active, binderOf t occ = some target
  · obtain ⟨occ, mem, hit⟩ := used
    have empty : boundBy t target fresh = [] := by
      simp [boundBy, List.filter_eq_nil_iff]
      exact clear occ mem target hit
    simp [empty]
  · have empty : boundBy t target active = [] := by
      simp only [not_exists, not_and] at used
      simp [boundBy, List.filter_eq_nil_iff]
      exact used
    simp [empty]

theorem Matches.provenance {t active fresh} (older : List Addr) (ranks : Addr → Nat)
    (safe : ∀ occ ∈ active, ∀ target, binderOf t occ = some target →
      ∃ region, (¬ region <:+ target) ∧ Environment.Formation.Provenance t ranks region fresh target) :
    Matches t active (fresh ++ older) (fresh ++ active ++ older) := by
  apply Matches.split
  intro occ mem target hit addr member
  obtain ⟨region, apart, origin⟩ := safe occ mem target hit
  exact origin.exclude apart member

theorem reinstate {t first last} (run : PReach t first last) (valid : Valid t first)
    (size : first.Sized t) (tail : List Item) {actual older}
    (aligned : Matches t last.hist older actual) :
    ∃ more, PReach t {Control.frame (turn last) tail [] with hist := actual}
      {Control.frame (turn first) tail [] with hist := more} ∧ Matches t first.hist older more := by
  obtain ⟨hist, back, same⟩ := reverseRun run valid size
  obtain ⟨more, path, final⟩ := liftRun back tail aligned
  refine ⟨more, path, fun b => ?_⟩
  have projected := final b
  change boundBy t b (hist ++ older) = boundBy t b more at projected
  rw [← projected, boundBy_append, boundBy_append, same b]

end Reinstatement

namespace Environment

def resumePort (base : Port) (tail : List Item) (hist : List Addr) : Port :=
  ⟨base.tape ++ tail, base.log, hist⟩

theorem casesReinstated {decls : List DataDecl} {library group expr result branches family decl}
    {tag : Nat} {types body t root token} {input entered : Port} {pending initial tail older actual}
    (lookup : decls[family]? = some decl)
    (selected : (decl.constructors.zip branches)[tag]? = some (types, body))
    (size : (atPos (.down (testAt root tag (decl.constructors.length - (tag + 1))))
      (inspect tag (decl.constructors.length - (tag + 1)) input)).Sized t)
    (forward : Implements decls library group expr t (testAt root tag (decl.constructors.length - (tag + 1)))
      (inspect tag (decl.constructors.length - (tag + 1)) input) (answer tag types.length token entered))
    (branch : Implements decls library group body t
      (bodyAt types.length (armAt root (decl.constructors.length - (tag + 1))))
      (armEnv token (resumePort entered pending (entered.hist ++ initial)))
      (armEnv token (resumePort entered tail actual)))
    (aligned : Reinstatement.Matches t entered.hist older actual)
    {fuel code} (built : compile decls library fuel group (.casesOnData expr result branches family) = some code)
    (node : t.sub root = some code) :
    ∃ more, Route t root (resumePort input pending (input.hist ++ initial)) (resumePort input tail more) ∧
      Reinstatement.Matches t input.hist older more := by
  cases fuel with
  | zero => cases built
  | succ fuel =>
    obtain ⟨test, before, armCode, after, compiled, arm, rfl, left, right⟩ := compiledCases lookup selected built
    rw [← right] at forward branch size
    rw [← left] at forward size
    have selector : t.sub (testAt root before.length after.length) = some test := by
      rw [List.foldl_append, List.foldl_cons] at node
      have app := (descend node input).1
      have prev : t.sub (.fn :: fnAt root after.length) = some (before.foldl Term.app test) := by
        change (t.sub (fnAt root after.length)).bind (·.child .fn) = _
        rw [app]; rfl
      exact (descend prev input).1
    have run := forward fuel test compiled selector
    obtain ⟨more, reverse, eq⟩ := Reinstatement.reinstate run ⟨test, selector⟩ size tail aligned
    let active := resumePort entered pending (entered.hist ++ initial)
    refine ⟨more, selectedBody (token := token) (entered := active)
      (leaving := resumePort entered tail actual) node ?_
      (branch fuel armCode arm (enterFields (armSub node) active).1) ?_, eq⟩
    · simpa [active, resumePort, answer, inspect, ask, request, List.append_assoc]
        using run.frame pending initial
    · simpa [Route, atPos, Reinstatement.turn, Control.frame, resumePort, answer, inspect,
        ask, request, List.append_assoc] using reverse

end Environment

namespace Callback.Repeated

open Reinstatement

private def sample (n : Nat) : PState := match stop plain n (.first 2) with
  | .next state => state
  | _ => .first 0

def g : Addr := [.arg]
def firstUse : Addr := .fn :: .body :: field
def secondUse : Addr := [.fn, .body, .arg, .arg, .body, .body, .body, .arg]
def workerUse : Addr := .fn :: .fn :: .fn :: .body :: callback
def identityUse : Addr := .body :: .arg :: .fn :: .fn :: .body :: callback
def outerWorker : Addr := [.fn, .fn, .fn, .body, .fn]
def branchUse : Addr := [.fn, .body, .body, .fn, .arg, .fn, .body, .fn]
def result : Addr := [.body, .body, .arg, .arg, .fn, .body, .fn]

def start : PState := ⟨.down secondUse, [.q], (sample 115).log, [workerUse]⟩
def finish : PState := ⟨.up secondUse, [.p ⟨identityUse, []⟩], start.log, [workerUse, identityUse]⟩

set_option maxRecDepth 32768
set_option maxHeartbeats 6400000

theorem forward : Preserves plain g start finish := by
  exact ⟨stop_reach (n := 10) rfl, rfl⟩

theorem overlap : firstUse ≠ secondUse ∧ binderOf plain firstUse = some g ∧
    binderOf plain secondUse = some g ∧
    boundBy plain g (sample 116).hist = [secondUse, firstUse] ∧
    boundBy plain g (sample 199).hist = [secondUse, firstUse] := by
  exact ⟨by decide, rfl, rfl, rfl, rfl⟩

def removed : PState := {sample 144 with hist := [outerWorker, firstUse, branchUse]}
def restored : PState := {sample 179 with hist := [firstUse, outerWorker, branchUse, result]}

theorem exchange : Preserves plain g removed restored ∧
    boundBy plain g (sample 144).hist = [firstUse] ∧
    boundBy plain g (sample 145).hist = [] ∧ boundBy plain g (sample 178).hist = [] ∧
    boundBy plain g (sample 179).hist = [firstUse] ∧
    boundBy plain param (sample 149).hist = [outer, inner] := by
  exact ⟨⟨stop_reach (n := 35) rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem exchangeWithRivals (tail : List Item) {older actual}
    (aligned : Reinstatement.Matches plain [outerWorker, firstUse, branchUse] older actual) :
    ∃ more, Preserves plain g {Control.frame removed tail [] with hist := actual}
      {Control.frame restored tail [] with hist := more} ∧
      boundBy plain g more = firstUse :: boundBy plain g older := by
  obtain ⟨more, cert, eq⟩ := exchange.1.lift tail aligned
  refine ⟨more, cert, ?_⟩
  rw [← eq g, boundBy_append]
  rfl

theorem backward (tail : List Item) {older actual}
    (aligned : Reinstatement.Matches plain [workerUse, identityUse] older actual) :
    ∃ more, Preserves plain g {Control.frame (turn finish) tail [] with hist := actual}
      {Control.frame (turn start) tail [] with hist := more} ∧ Reinstatement.Matches plain [workerUse] older more := by
  have reach : PReach plain (.first 2) (sample 115) := stop_reach (n := 115) rfl
  have size : start.Sized plain := ((point_spine (t := plain) .root 2).reach reach).sized
  have valid : Reinstatement.Valid plain start := ⟨.var 3 [], rfl⟩
  obtain ⟨more, run, eq⟩ := reinstate forward.1 valid size tail aligned
  refine ⟨more, ⟨run, ?_⟩, eq⟩
  change boundBy plain g more = boundBy plain g actual
  rw [← eq g, ← aligned g, boundBy_append, boundBy_append]
  exact congrArg (· ++ boundBy plain g older) forward.2.symm

private def older := ((sample 198).hist.drop 1).take 4 ++ (sample 198).hist.drop 6

theorem actual : ∃ more, Preserves plain g (sample 198)
    ⟨.up secondUse, [.q, .p ⟨result, []⟩], start.log, more⟩ ∧
    boundBy plain g more = [firstUse] ∧ Reinstatement.Matches plain [workerUse] older more := by
  have aligned : Reinstatement.Matches plain [workerUse, identityUse] older (sample 198).hist := by
    refine Reinstatement.Matches.cons (binderAddr := [.fn]) (rest := (sample 198).hist.drop 1) rfl rfl ?_
    refine Reinstatement.Matches.cons (binderAddr := .arg :: .fn :: .fn :: .body :: callback)
      (rest := older) rfl rfl ?_
    exact fun _ => rfl
  obtain ⟨more, cert, eq⟩ := backward [.p ⟨result, []⟩] aligned
  exact ⟨more, cert, cert.2.trans rfl, eq⟩

end Callback.Repeated
end LSL.Source.Scott
