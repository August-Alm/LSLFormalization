import Formalization.Scott
import Formalization.Soundness

namespace LSL.RankPoly

open Examples Scott ReadbackExamples

def carrier (extra : Nat) := Ty.arrow .o o1 extra

def program (extra : Nat) (outer inner : Term) : Term :=
  .lam (carrier extra) (.lam boolTy
    (.app (.app outer (.lam (carrier extra) (.lam ⟨.o, extra⟩
      (.app (.app (.app inner (.lam boolTy (.lam .o (.app (v 3) (v 0))))) (v 2)) (v 0))))) (v 1)))

def seeds (fn : Term) : Term := .app (.app fn (bit true)) (bit false)

def twice := numeral boolTy 2
def original := seeds (.app (.lam (nat boolTy) (program 0 (v 2) (v 4))) twice)
def expanded := seeds (program 0 twice twice)

def certificate : Term :=
  .app (.app (program 1 (numeral (carrier 1) 2) twice)
    (.lam ⟨.o, 1⟩ (.lam .o (v 1)))) (bit false)

theorem expansion_ranked : AdmitsRanking expanded :=
  ⟨certificate, carrier 1, rfl, infer_sound _ _ _ _ rfl⟩

#guard beta? original == some expanded
#guard (inferRanks original).isNone && (inferRanks expanded).isSome
#guard returns expanded true
#guard (trace 40 (share original)).head?.map erase == some (erase (bit true))

private def graph := share original
private def start : State := ⟨.down [], Stacks.empty, [.q, .q]⟩
private def cycle (stacks : Stacks) : State :=
  ⟨.up [.fn, .fn, .body, .body, .body, .fn, .fn, .fn], stacks, [.p, .q, .q, .q]⟩

private def advance (term : Term) : Nat → State → State
  | 0, state => state
  | fuel + 1, state => match step term state with
    | .next next => advance term fuel next
    | _ => state

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem prefix_run (fuel : Nat) :
    run (fuel + 16) graph start = run fuel graph (cycle (advance graph 16 start).exp) := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem repeat_run (fuel : Nat) (stacks : Stacks) :
    run (fuel + 28) graph (cycle stacks) =
      run fuel graph (cycle (advance graph 28 (cycle stacks)).exp) := by rfl

private theorem extend_run {graph : Term} {fuel : Nat} {state : State} {out : Output}
    (found : run fuel graph state = some out) (extra : Nat) :
    run (extra + fuel) graph state = some out := by
  induction fuel generalizing state with
  | zero => cases found
  | succ fuel ih =>
    rw [Nat.add_succ, run]
    rw [run] at found
    cases eq : step graph state <;> simp only [eq] at found ⊢
    · exact ih found
    · exact found
    · cases found

private theorem cycle_none {graph : Term} {period : Nat} (positive : 0 < period)
    (repeatEq : ∀ fuel stacks, run (fuel + period) graph (cycle stacks) =
      run fuel graph (cycle (advance graph period (cycle stacks)).exp))
    (fuel : Nat) (stacks : Stacks) :
    run fuel graph (cycle stacks) = none := by
  induction fuel using Nat.strongRecOn generalizing stacks with
  | ind fuel ih =>
    by_cases large : period ≤ fuel
    · obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_of_le large
      rw [Nat.add_comm, repeatEq]
      exact ih rest (by omega) _
    · cases found : run fuel graph (cycle stacks) with
      | none => rfl
      | some out =>
        have longer := extend_run found (period - fuel)
        rw [show period - fuel + fuel = 0 + period by omega, repeatEq] at longer
        cases longer

theorem undefined_true : ¬ Defined (share original) .root Stacks.empty [.q, .q] := by
  rintro ⟨out, sem⟩
  obtain ⟨fuel, found⟩ := sem_root.mp sem
  have longer := extend_run (graph := graph) (state := start) found 16
  rw [Nat.add_comm, prefix_run, cycle_none (by decide : 0 < 28) repeat_run] at longer
  cases longer

private def leading : Tm → Nat
  | .lam body => leading body + 1
  | _ => 0

private theorem leading_apps (args : List Tm) (head : Tm) :
    leading (Tm.apps head args) = if args.isEmpty then leading head else 0 := by
  induction args generalizing head with
  | nil => rfl
  | cons arg rest ih =>
    change leading (Tm.apps (.app head arg) rest) = 0
    rw [ih]; simp [leading]

private theorem leading_node (count index : Nat) (args : List Tm) :
    leading (Tm.lams count (Tm.apps (.var index) args)) = count := by
  induction count with
  | zero => simp [Tm.lams, leading_apps, leading]
  | succ count ih => simp [Tm.lams, leading, ih]

private theorem wrong_of_undefined {term : Term}
  (missing : ¬ Defined term .root Stacks.empty [.q, .q]) :
  ¬ ReadsBack term (erase (bit true)) := by
  intro reads
  unfold ReadsBack at reads
  generalize eq : erase (bit true) = result at reads
  cases reads with
  | node sem _ _ _ _ _ =>
    have count := congrArg leading eq
    rw [leading_node] at count
    change 2 = _ at count
    rw [← count] at sem
    exact missing ⟨_, sem⟩

theorem wrong_readback : ¬ ReadsBack (share original) (erase (bit true)) :=
  wrong_of_undefined undefined_true

private def reduce : Nat → Term → Term
  | 0, term => term
  | fuel + 1, term => match beta? term with
    | none => term
    | some next => reduce fuel next

private theorem reduce_steps (fuel : Nat) (term : Term) : Steps term (reduce fuel term) := by
  induction fuel generalizing term with
  | zero => exact Steps.refl
  | succ fuel ih =>
    rw [reduce]
    split
    · exact Steps.refl
    · rename_i next eq
      have extend {src dst : Term} (steps : Steps src dst) (first : Step term src) : Steps term dst := by
        induction steps with
        | refl => exact Steps.tail Steps.refl first
        | tail _ last prev => exact Steps.tail prev last
      exact extend (ih next) (beta?_sound _ _ eq)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem normalizes_true : ∃ result, Steps (share original) result ∧
    (∀ next, ¬ Step result next) ∧ erase result = erase (bit true) :=
  ⟨reduce 20 graph, reduce_steps 20 graph, normal_of_beta?_none _ rfl, rfl⟩

theorem sharing_counterexample :
    beta? original = some expanded ∧ AdmitsRanking expanded ∧ ¬ AdmitsRanking original ∧
    ∃ result, Steps (share original) result ∧ (∀ next, ¬ Step result next) ∧
      erase result = erase (bit true) ∧ ¬ ReadsBack (share original) (erase result) := by
  obtain ⟨result, steps, normal, eq⟩ := normalizes_true
  have fails : ¬ ReadsBack (share original) (erase result) := eq.symm ▸ wrong_readback
  exact ⟨rfl, expansion_ranked, fun safe => fails (soundness_of_ranking safe steps normal),
    result, steps, normal, eq, fails⟩

namespace Wrapper

def wrap (a : Ty) : Term := .lam (Ty.arr (nat a) (nat a)) (.app (v 0) (numeral a 2))
def useAt (a : Ty) (fn : Term) : Term := .app fn (.lam (nat a) (v 0))

def wrapped := seeds (.app (.lam (Ty.arr (.arr (nat boolTy) (nat boolTy)) (nat boolTy))
  (program 0 (useAt boolTy (v 2)) (useAt boolTy (v 4)))) (wrap boolTy))

private def net := share wrapped
private def ranked : Term :=
  .app (.app (program 1 (useAt (carrier 1) (wrap (carrier 1))) (useAt boolTy (wrap boolTy)))
    (.lam ⟨.o, 1⟩ (.lam .o (v 1)))) (bit false)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem missing : ¬ Defined net .root Stacks.empty [.q, .q] := by
  have period (fuel : Nat) (stacks : Stacks) : run (fuel + 84) net (cycle stacks) =
      run fuel net (cycle (advance net 84 (cycle stacks)).exp) := by rfl
  rintro ⟨out, sem⟩
  obtain ⟨fuel, found⟩ := sem_root.mp sem
  have longer := extend_run (state := start) found 44
  rw [Nat.add_comm] at longer
  change run fuel net (cycle (advance net 44 start).exp) = some out at longer
  rw [cycle_none (by decide : 0 < 84) period] at longer
  cases longer

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem parameter_only_fails :
    occurrences 0 (.app (v 0) twice) = 1 ∧
    (∃ copy, beta? wrapped = some copy ∧ AdmitsRanking copy) ∧
    ∃ result, Steps (share wrapped) result ∧ (∀ next, ¬ Step result next) ∧
      erase result = erase (bit true) ∧ ¬ ReadsBack (share wrapped) (erase result) := by
  let copy := seeds (program 0 (useAt boolTy (wrap boolTy)) (useAt boolTy (wrap boolTy)))
  exact ⟨rfl, ⟨copy, rfl, ranked, carrier 1, rfl, infer_sound _ _ _ _ rfl⟩,
    reduce 30 net, reduce_steps 30 net, normal_of_beta?_none _ rfl, rfl,
    wrong_of_undefined missing⟩

end Wrapper

end LSL.RankPoly
