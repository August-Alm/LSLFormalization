import Formalization.Excursion

namespace LSL.Source.Scott.WeakRanks

open LSL.Source.Scott.Examples

abbrev bt := Ty.data 0 []
abbrev ft := Ty.arr bt bt
def choose := Expr.casesOnData (.var 0) bt [.var 0, .var 0]
def arm := Expr.lam ft (.app (.var 0) (bit true))
def worker := Expr.lam bt (.app (.casesOnData choose (.arr ft bt) [arm, arm]) (.var 1))
def program := Expr.bind ft (.lam bt (.var 0))
  (.bind ft worker (.app (.var 0) (.app (.var 1) (bit true))))
def plain := (compile decls [] 20 none program).get (by decide)

theorem compiled : compile decls [] 20 none program = some plain := rfl

inductive HeadUse (index : Nat) : Expr → Prop where
  | var : HeadUse index (.var index)
  | app {fn arg} : HeadUse index fn → HeadUse index (.app fn arg)
  | matchHead {test ann arms family} : HeadUse index test →
      HeadUse index (.casesOnData test ann arms family)

theorem HeadUse.bound {scope mode ctx expr result index input zone}
    (path : HeadUse index expr) (typed : Checks scope mode ctx expr result)
    (entry : ctx[index]? = some (input, zone)) : rank scope.table result ≤ rank scope.table input := by
  induction path generalizing result with
  | var =>
    cases typed with
    | var lookup _ => rw [entry] at lookup; cases lookup; exact Nat.le_refl _
  | app _ ih =>
    cases typed with
    | app fn _ =>
      have lower := ih fn
      rw [rank] at lower
      omega
  | matchHead _ ih =>
    cases typed with
    | cases test _ _ _ _ bound => exact Nat.le_trans bound (ih test)

theorem HeadUse.domain {scope mode ctx expr index input zone dom cod extra}
    (path : HeadUse index expr) (typed : Checks scope mode ctx expr (.arr dom cod extra))
    (entry : ctx[index]? = some (input, zone)) : rank scope.table dom < rank scope.table input := by
  have lower := path.bound typed entry
  rw [rank] at lower
  omega

theorem evaluates : Evaluates [] program (.con 0 0 []) := ⟨40, rfl⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6400000 in
theorem readbackTrue : ReadsBack (share plain) (.lam (.lam (.var 1))) := by
  exact readback_sound 1000 _ 5 [] Stacks.empty [] _ (by decide +kernel)

def Slice (scope : Scope) (result input selected : Ranked) : Prop :=
  ∃ ident output outer,
    let fn := Ranked.arr input output outer
    let ctx := (input, Zone.loc) :: restrict scope.table fn [(ident, .glob)]
    Checks scope true [] (.lam bt (.var 0)) ident ∧
    Checks scope true (restrict scope.table selected ctx) (.var 1) selected ∧
    Checks scope false [(fn, .glob), (ident, .glob)] (.app (.var 0) (.app (.var 1) (bit true))) result

theorem extract {scope result} (ok : Checks scope false [] program result) :
    ∃ input selected, Slice scope result input selected := by
  cases ok with
  | bind _ identity rest =>
    cases rest with
    | bind _ work call =>
      cases work with
      | lam _ body =>
        cases body with
        | app _ arg => exact ⟨_, _, _, _, _, identity, arg, call⟩

theorem strict {scope result input selected} (slice : Slice scope result input selected) :
    rank scope.table input < rank scope.table selected := by
  obtain ⟨ident, output, outer, identity, arg, call⟩ := slice
  cases identity with
  | lam _ body =>
    cases body with
    | var eq _ =>
      cases arg with
      | var sel _ =>
        cases call with
        | app work value =>
          cases work with
          | var fn _ =>
            cases value with
            | app useId _ =>
              cases useId with
              | var used _ =>
                simp [restrict, zoneOf] at eq sel fn used
                obtain ⟨rfl, _⟩ := sel
                simp_all [rank] <;> omega

theorem rejected {scope result} : ¬ Checks scope false [] program result := by
  intro typed
  cases typed with
  | bind _ identity rest =>
    cases rest with
    | bind _ work call =>
      cases work with
      | lam _ body =>
        cases body with
        | app select arg =>
          have path : HeadUse 0 (.casesOnData choose (.arr ft bt) [arm, arm] 0) :=
            .matchHead (.matchHead .var)
          have low := path.domain select (by rfl)
          have high := strict (scope := scope) (result := result) ⟨_, _, _, identity, arg, call⟩
          omega

theorem notAdmitted : ¬ Admits decls [] program bt := by
  rintro ⟨_, _, _, _, typed⟩
  exact rejected typed

def param : Addr := [.arg, .body, .fn]
def selectedParam : Addr := [.arg, .fn, .fn, .body] ++ param
def use : Addr := [.fn, .fn, .fn, .fn, .fn, .body] ++ param
def other : Addr := [.arg, .fn, .fn, .fn, .fn, .body] ++ param

private def state := match stop plain 105 (.first 2) with
  | .next next => next
  | _ => .first 2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem overlap : state.pos = .down use ∧
    ((tapeExits state.tape).map (fun exit => binderOf plain exit.occ))[0]? = some (some selectedParam) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem tape_bound {mark} (weak : WeakTape plain mark) :
    (mark.binding selectedParam).1 ≤ (mark.binding param).1 := by
  have query : Queried plain state := ⟨[], [], 2, .root, stop_reach (t := plain) (n := 105)
    (start := .first 2) (last := state) rfl⟩
  have event : Boundary plain state param use state.tape := by
    have rebuild : state = ⟨.down use, state.tape, state.log, state.hist⟩ := by rw [← overlap.1]
    rw [rebuild]
    exact .leave (i := 0) (path := []) rfl rfl
  obtain ⟨exit, mem, hit⟩ := List.mem_map.mp (List.mem_iff_getElem?.mpr ⟨0, overlap.2⟩)
  exact weak state query param use _ event (by decide) ⟨other, rfl, by decide⟩ exit mem selectedParam hit

theorem impossible {scope result input selected} {mark : Mark} (slice : Slice scope result input selected)
    (low : (mark.binding param).1 = rank scope.table input)
    (high : (mark.binding selectedParam).1 = rank scope.table selected) : ¬ WeakTape plain mark := by
  intro weak
  have bound := tape_bound weak
  rw [low, high] at bound
  exact Nat.not_lt_of_ge bound (strict slice)

theorem no_extension (scope : Scope) (result : Ranked) :
    ¬ ∃ (input selected : Ranked) (mark : Mark), Slice scope result input selected ∧
      (mark.binding param).1 = rank scope.table input ∧
      (mark.binding selectedParam).1 = rank scope.table selected ∧ WeakTape plain mark := by
  rintro ⟨_, _, _, slice, low, high, weak⟩
  exact impossible slice low high weak

namespace Direct

def main := Expr.bind ft (.lam bt (.var 0)) (.bind ft worker (.app (.var 0) (bit true)))
def code := (compile decls [] 20 none main).get (by decide)
def slots : Table := [⟨0, [], 0, [[], []]⟩, ⟨0, [], 2, [[], []]⟩]

abbrev low := Ranked.data 0
abbrev high := Ranked.data 1
abbrev ident := Ranked.arr low low 0
def selection := Expr.casesOnData choose (.arr ft bt) [arm, arm] 0

theorem selected : Checks ⟨slots, [], [], exports slots []⟩ true [(high, .loc), (ident, .glob)]
    selection (.arr ident low 0) := by
  let scope : Scope := ⟨slots, [], [], exports slots []⟩
  let fn := ident
  have small : Fits slots [] bt low := .data rfl rfl .nil
  have large : Fits slots [] bt high := .data rfl rfl .nil
  have arrow : Fits slots [] ft fn := .arr small small
  have branch : Checks scope true [(high, .loc), (fn, .glob)] arm (.arr fn low 0) :=
    .lam arrow (.app (dom := low) (extra := 0) (.var (zone := .loc) rfl (by decide))
      (.con rfl rfl .nil rfl .nil))
  have test : Checks scope true [(high, .loc), (fn, .glob)] choose high :=
    .cases (slot := 1) (.var (zone := .loc) rfl (by decide)) rfl rfl large
      (.cons (.var (zone := .loc) rfl (by decide)) (.cons (.var (zone := .loc) rfl (by decide)) .nil))
  exact .cases test rfl rfl (.arr arrow small) (.cons branch (.cons branch .nil))

theorem admitted : Admits decls [] main bt := by
  have valid : TableOK decls slots := by
    intro layout mem
    simp [slots] at mem
    rcases mem with rfl | rfl <;>
      exact ⟨_, rfl, rfl, by simp, .cons .nil (.cons .nil .nil), by simp [Stored]⟩
  have small : Fits slots [] bt low := .data rfl rfl .nil
  have large : Fits slots [] bt high := .data rfl rfl .nil
  have arrow : Fits slots [] ft ident := .arr small small
  refine ⟨slots, low, valid, small, .bind arrow (.lam small (.var (zone := .loc) rfl (by decide)))
    (.bind (ty := .arr high low 0) (.arr large small) (.lam large ?_) ?_)⟩
  · exact .app (dom := ident) (extra := 0) selected (.var (zone := .glob) rfl (by decide))
  · exact .app (dom := high) (extra := 0) (.var (zone := .glob) rfl (by decide))
      (.con rfl rfl .nil rfl .nil)

private def event := match stop code 57 (.first 2) with
  | .next next => next
  | _ => .first 2

set_option maxRecDepth 16384 in
theorem pending : ∃ state, Queried code state ∧ state.pos = .down use ∧
    binderOf code use = some param ∧ binderOf code other = some param ∧ other ≠ use ∧
    ((tapeExits state.tape).map (fun exit => binderOf code exit.occ))[0]? = some (some selectedParam) := by
  refine ⟨event, ⟨[], [], 2, .root, stop_reach (n := 57) rfl⟩, ?_⟩
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6400000 in
theorem correct : Correct decls [] main bt := by
  refine certified (value := .con 0 0 []) (term := code) (expected := .lam (.lam (.var 1)))
    40 20 1000 5 rfl rfl ?_ ?_
  · rw [encode]; rfl
  · decide +kernel

end Direct
end LSL.Source.Scott.WeakRanks
