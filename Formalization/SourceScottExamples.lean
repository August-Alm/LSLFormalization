import Formalization.SourceExamples
import Formalization.SourceScott

namespace LSL.Source.Scott.Examples

private abbrev bitTy := Ty.data 0 []
private abbrev boxTy := Ty.data 1 []
private abbrev bitRank := Ranked.data 0
private abbrev boxRank := Ranked.data 1

def decls : List DataDecl := [⟨0, [[], []]⟩, ⟨0, [[bitTy]]⟩]
def table : Table := [⟨0, [], 0, [[], []]⟩, ⟨1, [], 0, [[bitRank]]⟩]

theorem layouts_ok : TableOK decls table := by
  intro layout mem
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨_, rfl, rfl, by simp, .cons .nil (.cons .nil .nil), by simp [Stored]⟩
  · exact ⟨_, rfl, rfl, by simp, .cons (.cons (.data rfl rfl .nil) .nil) .nil,
      by simp [Stored, rank, table, bitRank]⟩

def bit (value : Bool) := Expr.con 0 [] (if value then 0 else 1) []

def project (outer left right : Bool) : Expr :=
  .bind (.arr bitTy boxTy) (.lam bitTy (.con 1 [] 0 [.var 0]))
    (.casesOnData (.app (.var 0) (bit left)) bitTy
      [.casesOnData (.app (.var 1) (bit right)) bitTy [.var (if outer then 1 else 0)] 1] 1)

private theorem bit_checks {mode ctx} (b : Bool) :
    Checks ⟨table, [], [], exports table []⟩ mode ctx (bit b) bitRank := by
  cases b <;> exact .con rfl rfl .nil rfl .nil

theorem project_admitted (outer left right : Bool) : Admits decls [] (project outer left right) bitTy := by
  have bitFits : Fits table [] bitTy bitRank := .data rfl rfl .nil
  have boxFits : Fits table [] boxTy boxRank := .data rfl rfl .nil
  refine ⟨table, bitRank, layouts_ok, bitFits, ?_⟩
  refine .bind (ty := .arr bitRank boxRank 0) (.arr bitFits boxFits)
    (.lam bitFits (.con rfl rfl .nil rfl (.cons (.var (zone := .loc) rfl (by decide)) .nil))) ?_
  refine .cases (slot := 1) (.app (dom := bitRank) (extra := 0)
    (.var (zone := .glob) rfl (by decide)) (bit_checks left)) rfl rfl bitFits (.cons ?_ .nil)
  refine .cases (slot := 1) (.app (dom := bitRank) (extra := 0)
    (.var (zone := .glob) rfl (by decide)) (bit_checks right)) rfl rfl bitFits (.cons ?_ .nil)
  cases outer <;> exact .var (zone := .loc) rfl (by decide)

theorem project_evaluates (outer left right : Bool) : Evaluates [] (project outer left right)
    (.con 0 (if (if outer then left else right) then 0 else 1) []) := by
  refine ⟨20, ?_⟩
  cases outer <;> cases left <;> cases right <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem project_correct (outer left right : Bool) : Correct decls [] (project outer left right) bitTy := by
  cases outer <;> cases left <;> cases right <;>
    refine certified 20 12 120 3 rfl rfl ?_ rfl <;> rw [encode] <;> rfl

open LSL.Source.Examples in
theorem reverse_pair :
    let elem := Ty.data 1 []
    let items := Expr.con 0 [elem] 1 [.con 1 [] 0 [], .con 0 [elem] 1 [.con 1 [] 1 [], .con 0 [elem] 0 []]]
    Evaluates [reverse, append] (.app (.ref 0 0 [elem]) items)
      (.con 0 1 [.con 1 1 [], .con 0 1 [.con 1 0 [], .con 0 0 []]]) := by
  exact ⟨80, rfl⟩

end LSL.Source.Scott.Examples
