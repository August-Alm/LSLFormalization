import Formalization.MinimalHistory

namespace LSL.Source.Scott.Residual
open _root_.LSL.Source.Scott.Examples EvalPrefix.Closure EvalPrefix.Calls.Reservation

abbrev bt := Ty.data 0 []
abbrev ft := Ty.arr (.arr bt bt) (.arr bt bt)
abbrev br := Ranked.data 0
abbrev fnR := Ranked.arr br br 0
abbrev fr := Ranked.arr fnR fnR 0
def selectFn := Expr.casesOnData (.var 0) ft [.var 1, .var 1] 0
def nested := Expr.app (.app selectFn (.lam bt (.var 0))) (bit false)
def program := Expr.bind ft choose (invoke 0 true nested)
def plain := (compile decls [] 20 none program).get (by decide)
theorem compiled : compile decls [] 20 none program = some plain := rfl
theorem evaluates : Evaluates [] program (.con 0 1 []) := ⟨40, rfl⟩

theorem rejectedSelector {scope : Scope} {mode : Bool} {payload callback cod result : Ranked}
    {inner outer : Nat} (valid : TableOK decls scope.table) :
    ¬ Checks scope mode [(payload, .loc), (.arr (.arr payload callback inner) cod outer, .glob)]
      selectFn result := by
  intro typed
  have path : WeakRanks.HeadUse 0 selectFn := .matchHead .var
  have low := path.bound typed (by rfl)
  cases typed with
  | @cases _ _ _ _ _ slot layout _ _ _ found family _ branches _ =>
    obtain ⟨decl, lookup, _, _, shapes, _⟩ := valid layout (List.mem_of_getElem? found)
    rw [family] at lookup
    change some (⟨0, [[], []]⟩ : DataDecl) = some decl at lookup
    cases lookup
    generalize layout.fields = constructors at shapes branches
    cases shapes with
    | cons fields _ =>
      cases fields
      cases branches with
      | cons first _ =>
        cases first with
        | var entry _ =>
          simp [branchContext, restrict] at entry
          rw [← entry.1, rank, rank] at low
          omega

theorem notAdmitted : ¬ Admits decls [] program bt := by
  rintro ⟨_, _, valid, _, typed⟩
  cases typed with
  | bind _ _ invokeFn =>
    cases invokeFn with
    | app applied _ =>
      cases applied with
      | app worker callback =>
        cases worker with
        | var entry _ =>
          simp [zoneOf] at entry
          obtain ⟨rfl, _⟩ := entry
          cases callback with
          | lam _ body =>
            cases body with
            | app part _ =>
              cases part with
              | app select _ => exact rejectedSelector valid select

open Minimal
open RankedReservation (site caller occ)

def start := caller.atRoot occ
def small := reset start [ticket true]
def result : EvalPrefix.Closure.Frame :=
  match stop plain 20 start with
  | .next state => ⟨state.log, state.hist⟩
  | _ => caller
def residual :=
  match stop plain 20 small with
  | .next state => state.hist
  | _ => []

theorem rootPath : PReach plain (.first 2) ⟨.down occ, [.q, .q, .q, .q], caller.log, caller.hist⟩ :=
  stop_reach (n := 34) rfl

theorem call : Call plain site [.arg] caller result := by
  have size : (PState.first 2).Sized plain := by
    simp [PState.Sized, PState.first, PState.live, Pos.addr, tapeExits, Exit.trees, argDepth]
  exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨rfl, (sizes rootPath size).2⟩, stop_reach (n := 20) rfl⟩

theorem plan : Plan plain site [.arg] caller result [ticket true] residual := by
  unfold Plan
  apply singleInput (target := [.arg])
  · rfl
  · exact stop_reach (n := 20) rfl
  · intro hist; rfl
  · exact stop_sound (n := 7) rfl trivial

theorem use (flag : Bool) : Use plain [.arg] (ticket flag) [⟨[], []⟩] := by
  cases flag <;> exact ⟨⟨1, [], rfl, rfl⟩, rfl⟩

theorem residualStack : boundBy plain [.arg] residual = [ticket true] := by decide +kernel

theorem noSplit : ¬ CanSplit plain site [.arg] caller result := by
  rw [plan.duplicated call (use true) (use false) (by decide), residualStack]; simp

theorem everyPlan {need give} (other : Plan plain site [.arg] caller result need give) :
    boundBy plain [.arg] give = [ticket true] := by
  have eq := Core.unique other plan (by intro hist; rfl)
  exact (eq.2 [.arg]).trans residualStack

def env := [Thunk.delay none choose []]
def captured := [Thunk.delay none (bit true) env, .delay none (.lam bt nested) env]
def localEnv := Thunk.delay none (bit true) captured :: env

theorem selected : force [] 8 (.delay none selectFn localEnv) = some (.fn none RankedReservation.body []) := rfl
theorem selectorCode : (compile decls [] 16 none selectFn) = plain.sub occ := rfl

set_option maxRecDepth 32768
set_option maxHeartbeats 6400000

theorem conflict : stop plain 122 (.first 2) = .parted := rfl

theorem missing : ¬ Defined (share plain) .root Stacks.empty [.q, .q] :=
  not_defined_of_stuck (fuel := 124) rfl

private theorem notLambda (args : List Tm) (index : Nat) (body : Tm) :
    Tm.apps (.var index) args ≠ .lam body := by
  have app (rest : List Tm) (fn arg : Tm) : Tm.apps (.app fn arg) rest ≠ .lam body := by
    induction rest generalizing fn arg with
    | nil => simp [Tm.apps]
    | cons next more ih => exact ih _ _
  cases args with
  | nil => simp [Tm.apps]
  | cons arg rest => exact app rest _ _

theorem wrong : ¬ ReadsBack (share plain) (.lam (.lam (.var 0))) := by
  intro reads
  unfold ReadsBack at reads
  generalize eq : Tm.lam (.lam (.var 0)) = expected at reads
  cases reads with
  | @node _ _ _ _ _ _ num _ _ index args sem _ _ _ _ _ =>
    have count : num = 2 := by
      cases num with
      | zero => exact False.elim (notLambda args index _ eq.symm)
      | succ num =>
        cases num with
        | zero => exact False.elim (notLambda args index _ (Tm.lam.inj eq).symm)
        | succ num => cases num <;> simp [Tm.lams] at eq ⊢
    subst num
    exact missing ⟨_, sem⟩

theorem failedEncoding : ¬ ∃ expected, encode decls (.con 0 1 []) = some expected ∧
    ReadsBack (share plain) expected := by
  rintro ⟨expected, encoded, reads⟩
  have eq : encode decls (.con 0 1 []) = some (.lam (.lam (.var 0))) := by rw [encode]; rfl
  rw [eq] at encoded
  cases encoded
  exact wrong reads

private def reduce : Nat → Term → Term
  | 0, term => term
  | fuel + 1, term => match beta? term with
    | some next => reduce fuel next
    | none => term

private theorem steps (fuel : Nat) {src term : Term} (path : Steps src term) :
    Steps src (reduce fuel term) := by
  induction fuel generalizing term with
  | zero => exact path
  | succ fuel ih =>
    rw [reduce]
    split
    · next eq => exact ih (.tail path (beta?_sound _ _ eq))
    · exact path

theorem betaResult : ∃ reduct, Steps (share plain) reduct ∧
    (∀ next, ¬ Step reduct next) ∧ erase reduct = .lam (.lam (.var 0)) :=
  ⟨reduce 24 (share plain), steps 24 .refl, normal_of_beta?_none _ rfl, rfl⟩

end LSL.Source.Scott.Residual
