import Formalization.RankedReservation

namespace LSL.Source.Scott.EvalPrefix.Closure.Minimal

def reset (state : PState) (hist : List Addr) : PState := {state with hist := hist}

inductive Change (t : Term) (first last : PState) : Prop where
  | idle (eq : last.hist = first.hist)
      (step : ∀ hist, pstep t (reset first hist) = .next (reset last hist))
  | push (occ target : Addr) (hit : binderOf t occ = some target)
      (eq : last.hist = occ :: first.hist)
      (step : ∀ hist, pstep t (reset first hist) = .next (reset last (occ :: hist)))
  | pop (occ target : Addr) (hit : binderOf t occ = some target)
      (eq : popNewest t target first.hist = some (occ, last.hist))
      (step : ∀ hist, pstep t (reset first (occ :: hist)) = .next (reset last hist))
      (must : ∀ hist, pstep t (reset first hist) = .parted ∨
        ∃ rest, popNewest t target hist = some (occ, rest) ∧
          pstep t (reset first hist) = .next (reset last rest))

theorem changeOf {t first last} (step : pstep t first = .next last) : Change t first last := by
  obtain ⟨pos, tape, log, hist⟩ := first
  cases pos with
  | up addr =>
    cases addr with
    | nil => cases step
    | cons dir addr =>
      cases dir with
      | body => simp [pstep] at step; subst last; exact .idle rfl (fun _ => rfl)
      | arg => cases log <;> simp [pstep] at step; subst last; exact .idle rfl (fun _ => rfl)
      | fn => cases tape with
        | nil => cases step
        | cons item rest => cases item <;> simp [pstep] at step <;> subst last <;> exact .idle rfl (fun _ => rfl)
  | down addr =>
    cases node : t.sub addr with
    | none => simp [pstep, node] at step
    | some term =>
      cases term with
      | app => simp [pstep, node] at step; subst last; exact .idle rfl (by simp [reset, pstep, node])
      | var index =>
        cases hit : binder addr index with
        | inl => simp [pstep, node, hit] at step
        | inr target =>
          simp [pstep, node, hit] at step; subst last
          exact .push addr target (by simp [binderOf, node, hit]) rfl (by simp [reset, pstep, node, hit])
      | lam =>
        cases tape with
        | nil => simp [pstep, node] at step
        | cons item tail =>
          cases item with
          | q => simp [pstep, node] at step; subst last; exact .idle rfl (by simp [reset, pstep, node])
          | p exit =>
            by_cases hit : binderOf t exit.occ = some addr
            · cases pop : popNewest t addr hist with
              | none => simp [pstep, node, hit, pop] at step
              | some pair =>
                obtain ⟨occ, rest⟩ := pair
                by_cases eq : occ = exit.occ
                · subst occ; simp [pstep, node, hit, pop] at step; subst last
                  refine .pop _ _ hit pop (by simp [reset, pstep, node, hit, popNewest]) ?_
                  intro other
                  simp [reset, pstep, node, hit]
                  split
                  · split <;> simp_all
                  · exact .inl rfl
                · simp [pstep, node, hit, pop, eq] at step
            · simp [pstep, node, hit] at step

def Extends (t : Term) (need hist : List Addr) := ∃ older, SameStacks t (need ++ older) hist

theorem unpop {t target occ hist rest} (hit : binderOf t occ = some target)
    (pop : popNewest t target hist = some (occ, rest)) : SameStacks t (occ :: rest) hist := by
  intro addr
  obtain ⟨top, other⟩ := pop_view pop
  by_cases eq : addr = target
  · subst addr; rw [boundBy_cons_of hit, top]
  · rw [boundBy_cons_ne (by simp [hit, Ne.symm eq]), other addr eq]

theorem cancel {t target occ need hist} (hit : binderOf t occ = some target)
    (possible : Extends t need (occ :: hist)) :
    ∃ required extra, SameStacks t (need ++ extra) (occ :: required) ∧
      ∀ other, Extends t need (occ :: other) → Extends t required other := by
  cases stack : boundBy t target need with
  | nil =>
    refine ⟨need, [occ], ?_, ?_⟩
    · intro addr
      rw [boundBy_append]
      by_cases eq : addr = target
      · subst addr; rw [boundBy_cons_of hit, boundBy_cons_of hit, stack]; rfl
      · have ne : binderOf t occ ≠ some addr := by simp [hit, Ne.symm eq]
        rw [boundBy_cons_ne ne, boundBy_cons_ne ne]; simp [boundBy]
    · rintro other ⟨older, same⟩
      have top := same target
      rw [boundBy_append, stack, List.nil_append, boundBy_cons_of hit] at top
      obtain ⟨rest, _, head, unchanged⟩ := popNewest_of_boundBy t target older _ _ top
      refine ⟨rest, fun addr => ?_⟩
      rw [boundBy_append]
      by_cases eq : addr = target
      · subst addr; rw [stack, List.nil_append, head]
      · have projected := same addr
        rw [boundBy_append, boundBy_cons_ne (by simp [hit, Ne.symm eq])] at projected
        rw [unchanged addr eq, projected]
  | cons first tail =>
    obtain ⟨older, same⟩ := possible
    have top := same target
    rw [boundBy_append, stack, List.cons_append, boundBy_cons_of hit] at top
    cases (List.cons.inj top).1
    obtain ⟨rest, pop, _, _⟩ := popNewest_of_boundBy t target need _ _ stack
    have aligned := unpop hit pop
    refine ⟨rest, [], fun addr => by rw [List.append_nil]; exact (aligned addr).symm, ?_⟩
    rintro other ⟨suffix, eq⟩
    have both : SameStacks t (occ :: (rest ++ suffix)) (occ :: other) := by
      intro addr
      change boundBy t addr ((occ :: rest) ++ suffix) = _
      rw [boundBy_append, aligned addr, ← boundBy_append, eq addr]
    exact ⟨suffix, fun addr => by
      have projected := both addr
      by_cases test : binderOf t occ = some addr
      · rw [boundBy_cons_of test, boundBy_cons_of test] at projected
        exact (List.cons.inj projected).2
      · rwa [boundBy_cons_ne test, boundBy_cons_ne test] at projected⟩

structure Core (t : Term) (first last : PState) (need give : List Addr) : Prop where
  run : PReach t (reset first need) (reset last give)
  least : ∀ hist, Finishes t (reset first hist) .stuck → Extends t need hist

private theorem advance {t first next} (step : pstep t first = .next next)
    (done : Finishes t first .stuck) : Finishes t next .stuck := by
  obtain ⟨last, path, stop⟩ := done
  cases path with
  | refl => rw [stop] at step; contradiction
  | head move rest => cases PResult.next.inj (step.symm.trans move); exact ⟨_, rest, stop⟩

private theorem notParted {t first} (done : Finishes t first .stuck) : pstep t first ≠ .parted := by
  obtain ⟨last, path, stop⟩ := done
  cases path with
  | refl => rw [stop]; simp
  | head move => rw [move]; simp

theorem existsCore {t first last} (run : PReach t first last) (stop : pstep t last = .stuck) :
    ∃ need give, Core t first last need give := by
  induction run with
  | refl => exact ⟨[], [], .refl, fun hist _ => ⟨hist, fun _ => rfl⟩⟩
  | @head first mid last step rest ih =>
    obtain ⟨need, give, core⟩ := ih stop
    cases changeOf step with
    | idle _ move =>
      exact ⟨need, give, .head (move need) core.run, fun hist done => core.least hist (advance (move hist) done)⟩
    | push occ target hit eq move =>
      have possible := core.least mid.hist ⟨last, rest, stop⟩
      rw [eq] at possible
      obtain ⟨required, extra, same, minimal⟩ := cancel hit possible
      have framed : PReach t (reset mid (need ++ extra)) (reset last (give ++ extra)) := by
        simpa [reset, Control.frame] using Control.reach_frame core.run [] extra
      obtain ⟨actual, path, _⟩ := replay framed (hist := occ :: required) same
      exact ⟨required, actual, .head (move required) path,
        fun hist done => minimal hist (core.least _ (advance (move hist) done))⟩
    | pop occ target hit _ move must =>
      refine ⟨occ :: need, give, .head (move need) core.run, ?_⟩
      intro hist done
      obtain ⟨tail, pop, next⟩ := (must hist).resolve_left (notParted done)
      obtain ⟨older, same⟩ := core.least tail (advance next done)
      refine ⟨older, fun addr => ?_⟩
      rw [List.cons_append, ← unpop hit pop addr]
      by_cases test : binderOf t occ = some addr
      · rw [boundBy_cons_of test, boundBy_cons_of test, same addr]
      · rw [boundBy_cons_ne test, boundBy_cons_ne test, same addr]

theorem Core.lift {t first last need give older hist} (core : Core t first last need give)
    (same : SameStacks t (need ++ older) hist) :
    ∃ actual, PReach t (reset first hist) (reset last actual) ∧ SameStacks t (give ++ older) actual := by
  have framed : PReach t (reset first (need ++ older)) (reset last (give ++ older)) := by
    simpa [reset, Control.frame] using Control.reach_frame core.run [] older
  exact replay framed same

theorem Core.exact {t first last need give} (core : Core t first last need give)
    (terminal : ∀ hist, pstep t (reset last hist) = .stuck) (hist : List Addr) :
    Finishes t (reset first hist) .stuck ↔ Extends t need hist := by
  refine ⟨core.least hist, ?_⟩
  rintro ⟨older, same⟩
  obtain ⟨actual, run, _⟩ := core.lift same
  exact ⟨_, run, terminal actual⟩

theorem extends_iff {t need hist} : Extends t need hist ↔
    ∀ addr, boundBy t addr need <+: boundBy t addr hist := by
  constructor
  · rintro ⟨older, same⟩ addr
    exact ⟨_, (boundBy_append t addr need older).symm.trans (same addr)⟩
  · induction need generalizing hist with
    | nil => exact fun _ => ⟨hist, fun _ => rfl⟩
    | cons occ need ih =>
      intro prefixAt
      cases hit : binderOf t occ with
      | none =>
        have skip (addr : Addr) : binderOf t occ ≠ some addr := by simp [hit]
        obtain ⟨older, same⟩ := ih (hist := hist) (fun addr => by
          simpa only [boundBy_cons_ne (skip addr)] using prefixAt addr)
        exact ⟨older, fun addr => by rw [List.cons_append, boundBy_cons_ne (skip addr), same addr]⟩
      | some target =>
        obtain ⟨tail, eq⟩ := prefixAt target
        rw [boundBy_cons_of hit, List.cons_append] at eq
        obtain ⟨rest, pop, head, other⟩ := popNewest_of_boundBy t target hist _ _ eq.symm
        have shorter : ∀ addr, boundBy t addr need <+: boundBy t addr rest := by
          intro addr
          by_cases same : addr = target
          · subst addr; exact ⟨tail, head.symm⟩
          · rw [other addr same]
            have ne : binderOf t occ ≠ some addr := by simp [hit, Ne.symm same]
            simpa only [boundBy_cons_ne ne] using prefixAt addr
        obtain ⟨older, aligned⟩ := ih shorter
        refine ⟨older, fun addr => ?_⟩
        rw [List.cons_append, ← unpop hit pop addr]
        by_cases test : binderOf t occ = some addr
        · rw [boundBy_cons_of test, boundBy_cons_of test, aligned addr]
        · rw [boundBy_cons_ne test, boundBy_cons_ne test, aligned addr]

theorem Core.factor {t first last need give} (core : Core t first last need give)
    (terminal : ∀ hist, pstep t (reset last hist) = .stuck)
    {input output} (run : PReach t (reset first input) (reset last output)) :
    ∃ older, SameStacks t (need ++ older) input ∧ SameStacks t (give ++ older) output := by
  obtain ⟨older, same⟩ := core.least input ⟨_, run, terminal output⟩
  obtain ⟨actual, path, aligned⟩ := core.lift same
  have eq := RankedReservation.endpoint path run (terminal actual) (terminal output)
  have result : actual = output := congrArg PState.hist eq
  exact ⟨older, same, result ▸ aligned⟩

theorem Core.unique {t first last need give need' give'} (core : Core t first last need give)
    (other : Core t first last need' give') (terminal : ∀ hist, pstep t (reset last hist) = .stuck) :
    SameStacks t need need' ∧ SameStacks t give give' := by
  obtain ⟨older, same, aligned⟩ := core.factor terminal other.run
  have reverse := extends_iff.mp (other.least need ⟨_, core.run, terminal give⟩)
  have empty (addr : Addr) : boundBy t addr older = [] := by
    have le := (reverse addr).length_le
    rw [← same addr, boundBy_append, List.length_append] at le
    exact List.length_eq_zero_iff.mp (by omega)
  constructor
  · intro addr; simpa only [boundBy_append, empty addr, List.append_nil] using same addr
  · intro addr; simpa only [boundBy_append, empty addr, List.append_nil] using aligned addr

private theorem shorter {occ : Addr} {active older : List Addr}
    (ok : (active ++ older) ++ [occ] = occ :: (active ++ older)) :
    active ++ [occ] = occ :: active := by
  induction active with
  | nil => rfl
  | cons head tail ih =>
    rw [List.cons_append, List.cons_append] at ok
    obtain ⟨eq, rest⟩ := List.cons.inj ok
    subst head
    rw [List.cons_append, ih rest]

def Plan (t : Term) (site lam : Addr) (caller captured : Frame) (need give : List Addr) :=
  Core t (caller.atRoot (.fn :: site)) (captured.atRoot lam) need give

def CanSplit (t : Term) (site lam : Addr) (caller captured : Frame) :=
  ∃ active result older,
    Split t site lam {caller with hist := active} {captured with hist := result} ∧
    SameStacks t (active ++ older) caller.hist ∧ SameStacks t (result ++ older) captured.hist

section
variable {t : Term} {site lam : Addr} {caller captured : Frame} {need give : List Addr}

private theorem terminal (call : Call t site lam caller captured) (hist : List Addr) :
    pstep t (reset (captured.atRoot lam) hist) = .stuck := by
  obtain ⟨_, _, node⟩ := call.lambda
  simp [reset, Frame.atRoot, pstep, node]

theorem planExists (call : Call t site lam caller captured) :
    ∃ required residual, Plan t site lam caller captured required residual :=
  existsCore call.compute (terminal call captured.hist)

theorem Plan.factor (plan : Plan t site lam caller captured need give)
    (call : Call t site lam caller captured) :
    ∃ older, SameStacks t (need ++ older) caller.hist ∧ SameStacks t (give ++ older) captured.hist :=
  Core.factor plan (terminal call) call.compute

theorem Plan.accepts (plan : Plan t site lam caller captured need give)
    (call : Call t site lam caller captured) (hist : List Addr) :
    (∃ output, Call t site lam {caller with hist := hist} {captured with hist := output}) ↔
      ∀ addr, boundBy t addr need <+: boundBy t addr hist := by
  rw [← extends_iff]
  constructor
  · rintro ⟨output, other⟩
    exact plan.least hist ⟨_, other.compute, terminal call output⟩
  · rintro ⟨older, same⟩
    obtain ⟨output, run, _⟩ := Core.lift plan same
    exact ⟨output, call.app, call.lambda, call.sized, run⟩

theorem Plan.optimal (plan : Plan t site lam caller captured need give)
    (call : Call t site lam caller captured) :
    CanSplit t site lam caller captured ↔ Ready t lam {captured with hist := give} := by
  constructor
  · rintro ⟨active, result, _, split, _, _⟩ occ saved use
    obtain ⟨older, _, same⟩ := Core.factor plan (terminal call) (input := active) (output := result) split.call.compute
    have ok := split.ready occ saved use
    change boundBy t lam result ++ [occ] = occ :: boundBy t lam result at ok
    rw [← same lam, boundBy_append] at ok
    exact shorter ok
  · intro ready
    obtain ⟨older, input, output⟩ := plan.factor call
    exact ⟨need, give, older, ⟨⟨call.app, call.lambda, call.sized, plan.run⟩, ready⟩, input, output⟩

theorem Plan.duplicated (plan : Plan t site lam caller captured need give)
    (call : Call t site lam caller captured) {left right first second}
    (one : Use t lam left first) (two : Use t lam right second) (different : left ≠ right) :
    CanSplit t site lam caller captured ↔ boundBy t lam give = [] :=
  (plan.optimal call).trans (ready_iff_clear one two different)

theorem singleInput {first last : PState} {occ target : Addr} {output : List Addr}
    (hit : binderOf t occ = some target)
    (run : PReach t (reset first [occ]) (reset last output))
    (terminal : ∀ hist, pstep t (reset last hist) = .stuck)
    (fails : Finishes t (reset first []) .parted) : Core t first last [occ] output := by
  obtain ⟨required, residual, core⟩ := existsCore run (terminal output)
  have input := extends_iff.mp (core.least [occ] ⟨_, run, terminal output⟩)
  have nonempty : ¬ Extends t required [] := by
    rintro ⟨older, same⟩
    obtain ⟨actual, path, _⟩ := core.lift same
    have done : Finishes t (reset first []) .stuck := ⟨_, path, terminal actual⟩
    cases fails.unique done trivial trivial
  have eq : SameStacks t [occ] required := by
    intro addr
    by_cases atTarget : addr = target
    · subst addr
      have prefixAt := input target
      rw [boundBy_cons_of hit] at prefixAt ⊢
      cases stack : boundBy t target required with
      | nil =>
        exfalso
        apply nonempty
        refine ⟨[], fun other => ?_⟩
        rw [List.append_nil]
        by_cases same : other = target
        · subst other; exact stack
        · have sub := input other
          rw [boundBy_cons_ne (by simp [hit, Ne.symm same])] at sub
          simpa [boundBy] using sub
      | cons head tail =>
        rw [stack] at prefixAt
        obtain ⟨rest, eq⟩ := prefixAt
        simp [boundBy] at eq
        simp [boundBy, eq.1, eq.2.1]
    · have sub := input addr
      have ne : binderOf t occ ≠ some addr := by simp [hit, Ne.symm atTarget]
      rw [boundBy_cons_ne ne] at sub ⊢
      simpa [boundBy] using (show boundBy t addr required = [] from by simpa [boundBy] using sub).symm
  refine ⟨run, fun hist done => ?_⟩
  obtain ⟨older, same⟩ := core.least hist done
  exact ⟨older, fun addr => by rw [boundBy_append, eq addr, ← boundBy_append, same addr]⟩

end

namespace Reentry
open RankedReservation Calls.Reservation

theorem driverPlan : Plan code site [.arg] caller reached [] [occ] :=
  ⟨repaired.call.compute, fun hist _ => ⟨hist, fun _ => rfl⟩⟩

theorem driverSplit : CanSplit code site [.arg] caller reached :=
  (driverPlan.optimal computed).mpr repaired.ready

def callbackCaller : Frame := ⟨demand.log, demand.hist⟩
def callbackClosure : Frame := ⟨saved inner false :: caller.log, ticket false :: suspended⟩

theorem callbackPlan : Plan code (branch false) (.arg :: site) callbackCaller callbackClosure
    [occ] [ticket false] := by
  unfold Plan
  apply singleInput (target := [.fn])
  · rfl
  · exact stop_reach (n := 4) rfl
  · intro hist; rfl
  · exact stop_sound (n := 3) rfl trivial

theorem callbackCall : Call code (branch false) (.arg :: site) callbackCaller callbackClosure := by
  have size : (PState.first 2).Sized code := by
    simp [PState.Sized, PState.first, PState.live, Pos.addr, tapeExits, Exit.trees, argDepth]
  refine ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨rfl, ?_⟩, stop_reach (n := 4) rfl⟩
  exact (sizes actualDemand.1 size).2

theorem callbackNeedsCaller (hist : List Addr) :
    (∃ output, Call code (branch false) (.arg :: site) {callbackCaller with hist := hist}
      {callbackClosure with hist := output}) ↔ [occ] <+: boundBy code [.fn] hist := by
  rw [callbackPlan.accepts callbackCall]
  have hit : binderOf code occ = some [.fn] := rfl
  constructor
  · exact fun all => all [.fn]
  · intro top addr
    by_cases eq : addr = [.fn]
    · subst addr; exact top
    · rw [boundBy_cons_ne (by simp [hit, Ne.symm eq])]; exact List.nil_prefix

end Reentry
end LSL.Source.Scott.EvalPrefix.Closure.Minimal
