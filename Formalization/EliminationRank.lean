import Formalization.Residual
import Formalization.SourceExamples

namespace LSL.Source.EliminationRank

def Allows (table : Table) (input result : Ranked) := rank table result ≤ rank table input

theorem arrow (table : Table) (input dom cod : Ranked) (extra : Nat) :
    Allows table input (.arr dom cod extra) ↔
      rank table dom + extra < rank table input ∧ rank table cod + extra ≤ rank table input := by
  unfold Allows
  rw [rank]
  omega

theorem endo (table : Table) (input cod : Ranked) (extra : Nat) :
    ¬ Allows table input (.arr input cod extra) := by
  rw [arrow]; omega

theorem driver (table : Table) (payload result rest : Ranked) (inner outer : Nat) :
    ¬ Allows table payload (.arr (.arr payload result inner) rest outer) := by
  rw [arrow, rank]; omega

theorem storedField {table : Table} {slot : Nat} {layout : Layout}
    (found : table[slot]? = some layout) (stored : Stored table layout)
    {fields} (ctor : fields ∈ layout.fields) {field} (mem : field ∈ fields) :
    Allows table (.data slot) field := by
  unfold Allows
  simpa [rank, found] using stored fields ctor field mem

theorem freshBool (depth : Nat) :
    let table : Table := [⟨0, [], depth + 1, [[], []]⟩, ⟨0, [], depth, [[], []]⟩]
    TableOK [⟨0, [[], []]⟩] table ∧ Allows table (.data 0) (.arr (.data 1) (.data 1) 0) := by
  intro table
  constructor
  · intro layout mem
    simp [table] at mem
    rcases mem with rfl | rfl <;>
      exact ⟨_, rfl, rfl, by simp, .cons .nil (.cons .nil .nil), by simp [Stored]⟩
  · rw [arrow]; simp [rank, table]

theorem recursiveTail {scope : Scope} {mode ctx result tail arg}
    (suffix : Checks scope mode (restrict scope.table arg
      (restrict scope.table result ((tail, .loc) :: ctx))) (.var 0) arg) :
    Allows scope.table tail result := by
  cases suffix with
  | var lookup visible =>
    apply Nat.le_of_not_lt
    intro low
    simp [restrict, low] at lookup
    exact visible lookup.2.symm

theorem selectAndApply {scope : Scope} {mode ctx payload zone ann branches result family} :
    ¬ Checks scope mode ((payload, zone) :: ctx)
      (.app (.casesOnData (.var 0) ann branches family) (.var 0)) result := by
  intro typed
  cases typed with
  | app fn arg =>
    have path : Scott.WeakRanks.HeadUse 0 (.casesOnData (.var 0) ann branches family) :=
      .matchHead .var
    have low := path.bound fn (by rfl)
    cases arg with
    | var entry _ =>
      simp [restrict] at entry
      split at entry <;> obtain ⟨rfl, _⟩ := entry <;> exact endo _ _ _ _ low

namespace Distributed
open _root_.LSL.Source.Scott Scott.Examples Scott.Residual
open Scott.EvalPrefix.Calls.Reservation (choose invoke)

def branch := Expr.app (.app (.var 1) (.lam bt (.var 0))) (bit false)
def body := Expr.casesOnData (.var 0) bt [branch, branch] 0
def distributed := Expr.bind ft choose (invoke 0 true body)

def scope : Scope := ⟨table, [], [], exports table []⟩
def driverBody := Expr.casesOnData (.var 0) bt
  [.app (.var 1) (bit true), .app (.var 1) (bit false)] 0

theorem both : Checks scope true [(br, .loc), (fnR, .loc)] driverBody br ∧
  Checks scope true [(br, .loc), (fr, .glob)] body br := by
  have fits : Fits table [] bt br := .data rfl rfl .nil
  have literal (flag : Bool) (ctx : Context) : Checks scope true ctx (bit flag) br := by
    cases flag <;> exact .con rfl rfl .nil rfl .nil
  have arm : Checks scope true [(br, .loc), (fr, .glob)] branch br :=
    .app (dom := br) (extra := 0) (.app (dom := fnR) (extra := 0)
      (.var (zone := .glob) rfl (by decide)) (.lam fits (.var (zone := .loc) rfl (by decide))))
      (literal false _)
  constructor
  · refine .cases (slot := 0) (.var (zone := .loc) rfl (by decide)) rfl rfl fits
      (.cons ?_ (.cons ?_ .nil))
    · exact .app (dom := br) (extra := 0) (.var (zone := .loc) rfl (by decide)) (literal true _)
    · exact .app (dom := br) (extra := 0) (.var (zone := .loc) rfl (by decide)) (literal false _)
  · exact .cases (slot := 0) (.var (zone := .loc) rfl (by decide)) rfl rfl fits
      (.cons arm (.cons arm .nil))

theorem accepted : Admits decls [] distributed bt := by
  have fits : Fits table [] bt br := .data rfl rfl .nil
  have arrow : Fits table [] (.arr bt bt) fnR := .arr fits fits
  exact ⟨table, br, layouts_ok, fits, .bind (ty := fr) (.arr arrow arrow)
    (.lam arrow (.lam fits both.1)) (.app (dom := br) (extra := 0)
      (.app (dom := fnR) (extra := 0) (.var (zone := .glob) rfl (by decide))
        (.lam fits both.2)) (.con rfl rfl .nil rfl .nil))⟩

def code := (compile decls [] 20 none distributed).get (by decide)
theorem evaluatesFalse : Evaluates [] distributed (.con 0 1 []) := ⟨40, rfl⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6400000 in
theorem correct : Correct decls [] distributed bt := by
  refine certified (value := .con 0 1 []) (term := code) (expected := .lam (.lam (.var 0)))
    40 20 2000 5 rfl rfl ?_ ?_
  · rw [encode]; rfl
  · decide +kernel

end Distributed
end LSL.Source.EliminationRank
