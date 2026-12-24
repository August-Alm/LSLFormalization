import Formalization.Formation

namespace LSL.Source.Scott.Environment.Formation

theorem RankLocal.append {t ranks childAddr left right level} :
    RankLocal t ranks childAddr (left ++ right) level ↔
      RankLocal t ranks childAddr left level ∧ RankLocal t ranks childAddr right level := by
  simp [RankLocal, List.mem_append, or_imp, forall_and]

theorem RankLocal.of_lower {t ranks childAddr fresh level}
    (entries : ∀ addr ∈ fresh, ∀ binderAddr, binderOf t addr = some binderAddr →
      childAddr <:+ binderAddr ∨ ranks binderAddr < level) :
    RankLocal t ranks childAddr fresh level := by
  intro addr mem binderAddr hit same
  exact (entries addr mem binderAddr hit).resolve_right (by omega)

theorem RankLocal.arrow {t ranks childAddr fresh} (table : Table) (dom cod : Ranked) (extra : Nat)
    (entries : ∀ addr ∈ fresh, ∀ binderAddr, binderOf t addr = some binderAddr →
      childAddr <:+ binderAddr ∨ ranks binderAddr ≤ rank table dom) :
    RankLocal t ranks childAddr fresh (rank table (.arr dom cod extra)) := by
  apply RankLocal.of_lower
  intro addr mem binderAddr hit
  exact (entries addr mem binderAddr hit).imp_right (by simp only [rank]; omega)

theorem RankLocal.of_guards {t mark childAddr fresh level ctx}
    (guarded : Guarded ctx t mark)
    (origin : ∀ addr ∈ fresh, ∀ binderAddr, binderOf t addr = some binderAddr →
      childAddr <:+ binderAddr ∨ (mark.binding binderAddr).1 < level ∨
      ((mark.binding binderAddr).2 = .loc ∧ ∃ threshold ∈ mark.saved addr binderAddr, level < threshold)) :
    RankLocal t (fun addr => (mark.binding addr).1) childAddr fresh level := by
  intro addr mem binderAddr hit same
  change (mark.binding binderAddr).1 = level at same
  rcases origin addr mem binderAddr hit with inside | low | ⟨zone, threshold, crossed, high⟩
  · exact inside
  · exact False.elim ((Nat.ne_of_lt low) same)
  · have localMark : mark.binding binderAddr = (level, .loc) := Prod.ext same zone
    exact False.elim (Nat.not_lt_of_ge (guarded.local_bound hit localMark threshold crossed) high)

namespace Capture

abbrev bt := Ty.data 0 []
abbrev bit := Ranked.data 0
abbrev fn := Ranked.arr bit bit 0
def decls : List DataDecl := [⟨0, [[], []]⟩, ⟨0, [[.arr bt bt]]⟩]
def table : Table := [⟨0, [], 0, [[], []]⟩, ⟨1, [], 1, [[fn]]⟩]

def program := Expr.bind (.arr bt bt) (.lam bt (.var 0))
  (.casesOnData (.con 1 [] 0 [.var 0]) bt [.app (.var 0) (Examples.bit true)] 1)

theorem admitted : Admits decls [] program bt := by
  have fits : Fits table [] bt bit := .data rfl rfl .nil
  have ok : TableOK decls table := by
    intro layout mem
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨_, rfl, rfl, by simp, .cons .nil (.cons .nil .nil), by simp [Stored]⟩
    · exact ⟨_, rfl, rfl, by simp, .cons (.cons (.arr fits fits) .nil) .nil,
        by simp [Stored, table, rank, fn, bit]⟩
  refine ⟨table, bit, ok, fits, .bind (ty := fn) (.arr fits fits)
    (.lam fits (.var (zone := .loc) rfl (by decide))) ?_⟩
  exact .cases (slot := 1) (.con rfl rfl .nil rfl (.cons (.var (zone := .glob) rfl (by decide)) .nil))
    rfl rfl fits (.cons (.app (dom := bit) (extra := 0) (.var (zone := .loc) rfl (by decide))
      (.con rfl rfl .nil rfl .nil)) .nil)

def plain := Term.app (.lam .o (.app (.app (constructor 1 0 1) (.var 0 []))
  (.lam .o (.app (.var 0 []) (constructor 2 0 0))))) (.lam .o (.var 0 []))

theorem compiled : compile decls [] 12 none program = some plain := rfl

def call : Addr := [.body, .fn]
def root := selector call 0
def stored := slot root 0 0
def patternBinder : Addr := .arg :: call
def fieldUse : Addr := .fn :: .body :: patternBinder
def returned : Addr := [.body, .arg]
def childAddr := armAt root 0

def marks : Mark :=
  .app (rank table fn) (.lam (rank table fn) .glob
    (.app (rank table bit)
      (.app (rank table fn) (.lam (rank table fn) .loc (.lam 0 .loc (.app 0 .var .var))) .var)
      (.lam (rank table fn) .loc (.app (rank table bit) .var (.lam 0 .loc (.lam 0 .loc .var))))))
    (.lam (rank table bit) .loc .var)

def ranks (addr : Addr) := (marks.binding addr).1

theorem guarded : Guarded [] plain marks := by
  refine .app (.lam (.app (.app (.lam (.lam (.app ?_ ?_))) ?_)
    (.lam (.app ?_ (.lam (.lam ?_)))))) (.lam ?_)
  · exact .var (r := 0) (zone := .loc) rfl (by decide)
  · exact .var (r := rank table fn) (zone := .loc) rfl (by decide)
  · exact .var (r := rank table fn) (zone := .glob) rfl (by decide)
  · exact .var (r := rank table fn) (zone := .loc) rfl (by decide)
  · exact .var (r := 0) (zone := .loc) rfl (by decide)
  · exact .var (r := rank table bit) (zone := .loc) rfl (by decide)

theorem weaker : RankLocal plain ranks childAddr [returned] (rank table fn) ∧
    ¬ (∀ addr ∈ [returned], ∀ binderAddr, binderOf plain addr = some binderAddr → childAddr <:+ binderAddr) := by
  constructor
  · apply RankLocal.arrow table bit bit 0
    intro addr mem binderAddr hit
    obtain rfl := List.mem_singleton.mp mem
    have identity : binderOf plain returned = some [.arg] := rfl
    cases identity.symm.trans hit
    exact .inr (Nat.le_refl _)
  · intro inside
    have len := (inside returned (by simp) [.arg] rfl).length_le
    exact (by decide : ¬ childAddr.length ≤ [Dir.arg].length) len

def input (tail : List Item) (older : List Addr) : Port := ⟨.q :: tail, [], older⟩
def output (tail : List Item) (older : List Addr) : Port := ⟨.p ⟨returned, []⟩ :: tail, [], older⟩
def wrap (saved : List Exit) (port : Port) :=
  under saved (armEnv (token root 1 1) (mark (headOcc root 1 1) port))

theorem childRoute (tail older saved) :
    Route plain childAddr (child root 1 1 0 ⟨fieldUse, saved⟩ (mark fieldUse (input tail older)))
      {child root 1 1 0 ⟨fieldUse, saved⟩ (output tail older) with
        hist := returned :: fieldOcc root 1 1 0 :: fieldUse :: older} := by
  exact stop_reach (n := 6) rfl

theorem routed (tail older) :
  Route plain fieldUse (wrap [] (input tail older)) (wrap [] (output tail (returned :: older))) := by
  exact directPatternAt (t := plain) (call := call) (earlier := []) (count := 1) (size := 1)
    (before := []) (after := []) (value := .var 0 []) (rest := .app (.var 0 []) (constructor 2 0 0))
    (occ := fieldUse) (varIndex := 0) (saved := []) (input := input tail older)
    (output := output tail older) (fresh := [returned]) (rankOf := ranks)
    (by decide) rfl rfl rfl rfl rfl weaker.1 weaker.1 (childRoute tail older [])

theorem actual :
    stop plain 13 (.first 2) = .next (atPos (.down fieldUse) (wrap [] (input [.q, .q] []))) ∧
    stop plain 27 (.first 2) = .next (atPos (.up childAddr)
      {child root 1 1 0 ⟨fieldUse, []⟩ (output [.q, .q] []) with
        hist := [returned, fieldOcc root 1 1 0, fieldUse]}) ∧
    stop plain 35 (.first 2) = .next (atPos (.up fieldUse) (wrap [] (output [.q, .q] [returned]))) :=
  ⟨rfl, rfl, rfl⟩

end Capture
end LSL.Source.Scott.Environment.Formation
