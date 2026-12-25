import Formalization.Closure

namespace LSL.Source.Scott.EvalPrefix.Closure

def Frame.suspend (env : Frame) (older : List Addr) : Frame :=
  {env with hist := env.hist ++ older}

structure Split (t : Term) (site lam : Addr) (caller captured : Frame) : Prop where
  call : Call t site lam caller captured
  ready : Ready t lam captured

theorem Split.fetch {t site lam caller captured occ saved}
    (split : Split t site lam caller captured) (use : Use t lam occ saved) (older : List Addr) :
    Leads t occ ((captured.suspend older).localUse saved) (.arg :: site)
      ((caller.request occ saved).suspend older) := by
  obtain ⟨actual, path, same⟩ := split.call.fetch use (split.ready _ _ use)
  refine ⟨actual ++ older, Control.reach_frame path [] older, ?_⟩
  intro addr
  change boundBy t addr ((caller.request occ saved).hist ++ older) = _
  rw [boundBy_append, boundBy_append, same addr]

theorem Split.extend {library t site lam caller captured witness limit thunks arg older}
    (split : Split t site lam caller captured)
    (closed : Env library t witness limit thunks lam (captured.suspend older))
    (argument : ∀ occ saved, Use t lam occ saved →
      (((caller.request occ saved).suspend older).atRoot (.arg :: site)).Sized t →
      ∀ fuel < limit, ∀ head, force library fuel arg = some head →
        Located t (.arg :: site) ((caller.request occ saved).suspend older) head witness) :
    Env library t witness limit (arg :: thunks) (.body :: lam) (captured.suspend older) := by
  intro index thunk lookup
  cases index with
  | succ index => exact closed index thunk lookup
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup
    subst thunk
    refine ⟨lam, rfl, ?_⟩
    intro occ saved node size fuel lt head done
    have len : captured.log.length = argDepth lam := by
      simpa [Frame.atRoot, Pos.addr] using (Calls.Reservation.sizes split.call.enter split.call.sized).1
    have depth : saved.length + captured.log.length = argDepth occ := by
      simpa [Frame.atRoot, Frame.localUse, Frame.suspend, Pos.addr] using size.1
    have use : Use t lam occ saved := ⟨node, by omega⟩
    have path := split.fetch use older
    exact (argument occ saved use (path.sized size) fuel lt head done).prepend path

theorem Split.lookup {t : Term} {site base index arg ann body log}
    (node : t.sub site = some (.app (.var index []) arg))
    (bound : binder (.fn :: site) index = .inr (.fn :: base))
    (lambda : t.sub (.arg :: base) = some (.lam ann body))
    (size : (Frame.atRoot ⟨log, []⟩ site).Sized t) :
    Split t site (.arg :: base) ⟨log, []⟩
      ⟨⟨.fn :: site, log.take (argDepth site - argDepth base)⟩ :: log.drop (argDepth site - argDepth base),
       [.fn :: site]⟩ := by
  have variableAt : t.sub (.fn :: site) = some (.var index []) := by
    change (t.sub site).bind (·.child .fn) = _; rw [node]; rfl
  refine ⟨⟨⟨_, _, node⟩, ⟨_, _, lambda⟩, size, ?_⟩, ready_of_clear ?_⟩
  · apply stop_reach (n := 2)
    simp [stop, Frame.atRoot, pstep, variableAt, bound]
  · simp [boundBy, binderOf, variableAt, bound]

end LSL.Source.Scott.EvalPrefix.Closure

namespace LSL.Source.Scott.RankedReservation
open EvalPrefix.Closure EvalPrefix.Calls.Reservation

def outer : Addr := [.body, .fn]
def inner := bodySite outer
def site : Addr := .fn :: inner
def occ : Addr := .fn :: site
def code := term [true] false
def caller : EvalPrefix.Closure.Frame := ⟨[saved outer true], active outer true⟩
def reached : EvalPrefix.Closure.Frame := ⟨[⟨occ, caller.log⟩], occ :: caller.hist⟩

theorem actual : PReach code (.first 2)
    ⟨.down occ, [.q, .q, .q, .q], caller.log, caller.hist⟩ := by
  exact stop_reach (n := 34) rfl

theorem computed : Call code site [.arg] caller reached := by
  refine ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨rfl, ?_⟩, stop_reach (n := 2) rfl⟩
  have start : (PState.first 2).Sized code := by
    simp [PState.Sized, PState.first, PState.live, Pos.addr, tapeExits, Exit.trees, argDepth]
  exact (sizes actual start).2

theorem use (flag : Bool) : Use code [.arg] (ticket flag) [⟨[], []⟩] := by
  cases flag <;> exact ⟨⟨1, [], rfl, rfl⟩, rfl⟩

theorem unavailable : ¬ Available code [.arg] (ticket false) reached := by
  have stack : boundBy code [.arg] reached.hist = [ticket true] := rfl
  rw [Available, stack]; decide

theorem notReady : ¬ Ready code [.arg] reached := fun ready => unavailable (ready _ _ (use false))

theorem endpoint {t start left right} (path : PReach t start left) (other : PReach t start right)
    (stopped : pstep t left = .stuck) (also : pstep t right = .stuck) : left = right := by
  induction path with
  | refl =>
    cases other with
    | refl => rfl
    | head step => rw [stopped] at step; contradiction
  | head step _ ih =>
    cases other with
    | refl => rw [also] at step; contradiction
    | head next rest =>
      cases PResult.next.inj (step.symm.trans next)
      exact ih rest stopped

abbrev bt := Ty.data 0 []
def baseEnv := [Thunk.delay none choose []]
def innerEnv := Thunk.delay none (Examples.bit true)
  [.delay none (Examples.bit true) baseEnv, .delay none (.lam bt (source false [] 1)) baseEnv] :: baseEnv
def body := Expr.lam bt (.casesOnData (.var 0) bt
  [.app (.var 1) (Examples.bit true), .app (.var 1) (Examples.bit false)] 0)

theorem selected : force [] 5 (.delay none (.var 1) innerEnv) = some (.fn none body []) := rfl

theorem impossible (witness : Witness) (limit : Nat) :
    ¬ Located code occ caller (.fn none body []) (Function Examples.decls [] code witness limit) := by
  rintro ⟨lam, frame, ⟨hist, path, same⟩, cert⟩
  rw [Function] at cert
  obtain ⟨⟨_, _, _, node⟩, ready, _⟩ := cert
  have eq := endpoint computed.compute path rfl (by simp [pstep, node])
  have addr : [.arg] = lam := Pos.down.inj (congrArg PState.pos eq)
  subst lam
  have histEq : reached.hist = hist := congrArg PState.hist eq
  apply unavailable
  have aligned := ready _ _ (use false)
  unfold Available at aligned ⊢
  rw [histEq, ← same [.arg]]
  exact aligned

theorem counterexample :
    Admits Examples.decls [] (program [true] false) bt ∧
    compile Examples.decls [] 9 none (program [true] false) = some code ∧
    Evaluates [] (program [true] false) (.con 0 1 []) ∧
    Correct Examples.decls [] (program [true] false) bt ∧
    Call code site [.arg] caller reached ∧ ¬ Ready code [.arg] reached :=
  ⟨admitted _ _, compiled [true] false, evaluates [true] false, correct _ _, computed, notReady⟩

def activeCaller : EvalPrefix.Closure.Frame := ⟨caller.log, []⟩
def activeClosure : EvalPrefix.Closure.Frame := ⟨reached.log, [occ]⟩

theorem repaired : Split code site [.arg] activeCaller activeClosure :=
  Split.lookup (index := 1) (base := []) (arg := .lam .o (.var 0 []))
    (ann := .o) (body := .lam .o (.app (.app (.var 0 []) (arm true)) (arm false)))
    (log := caller.log) rfl rfl rfl computed.sized

theorem request (savedLog : List Exit) (depth : savedLog.length = 1) :
    Leads code (ticket false) (reached.localUse savedLog) (.arg :: site)
      ⟨⟨ticket false, savedLog⟩ :: caller.log, ticket false :: caller.hist⟩ := by
  have demand : Use code [.arg] (ticket false) savedLog := ⟨(use false).variableAt, depth⟩
  exact repaired.fetch demand caller.hist

def suspended := selector inner :: caller.hist
def savedChoice : List Exit := [⟨selector inner, []⟩]
def demand : PState := ⟨.down (ticket false), [.q, .q, .q], savedChoice ++ reached.log, occ :: suspended⟩

theorem actualDemand : PReach code (.first 2) demand ∧
    ∃ hist, PReach code demand ⟨.down (.arg :: site), [.q, .q, .q], saved inner false :: caller.log, hist⟩ ∧
      boundBy code [.arg] hist = [ticket false, ticket true] := by
  have real : Use code [.arg] (ticket false) savedChoice := ⟨(use false).variableAt, rfl⟩
  obtain ⟨hist, path, same⟩ := repaired.fetch real suspended
  refine ⟨stop_reach (n := 59) rfl, hist, ?_, ?_⟩
  · have lifted := Control.reach_frame path [.q, .q, .q] []
    simp only [Control.frame, List.append_nil] at lifted
    exact lifted
  · exact (same [.arg]).symm.trans rfl

end LSL.Source.Scott.RankedReservation
