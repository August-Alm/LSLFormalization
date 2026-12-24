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

theorem admitted : Admits decls [] program bt := by
  let scope : Scope := ⟨table, [], [], exports table []⟩
  let bool := Ranked.data 0
  let fn := Ranked.arr bool bool 0
  have fits : Fits table [] bt bool := .data rfl rfl .nil
  have arrow : Fits table [] ft fn := .arr fits fits
  have branch : Checks scope true [(bool, .hid), (fn, .glob)] arm (.arr fn bool 0) :=
    .lam arrow (.app (dom := bool) (extra := 0) (.var (zone := .loc) rfl (by decide))
      (.con rfl rfl .nil rfl .nil))
  have test : Checks scope true [(bool, .loc), (fn, .glob)] choose bool :=
    .cases (slot := 0) (.var (zone := .loc) rfl (by decide)) rfl rfl fits
      (.cons (.var (zone := .loc) rfl (by decide)) (.cons (.var (zone := .loc) rfl (by decide)) .nil))
  refine ⟨table, bool, layouts_ok, fits, .bind arrow (.lam fits (.var (zone := .loc) rfl (by decide)))
    (.bind arrow (.lam fits ?_) ?_)⟩
  · exact .app (dom := fn) (extra := 0) (.cases test rfl rfl (.arr arrow fits)
      (.cons branch (.cons branch .nil))) (.var (zone := .glob) rfl (by decide))
  · exact .app (dom := bool) (extra := 0) (.var (zone := .glob) rfl (by decide))
      (.app (dom := bool) (extra := 0) (.var (zone := .glob) rfl (by decide)) (.con rfl rfl .nil rfl .nil))

theorem evaluates : Evaluates [] program (.con 0 0 []) := ⟨40, rfl⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6400000 in
theorem correct : Correct decls [] program bt := by
  refine certified (value := .con 0 0 []) (expected := .lam (.lam (.var 1))) 40 20 1000 5 rfl compiled ?_ ?_
  · rw [encode]; rfl
  · decide +kernel

def Slice (scope : Scope) (result input selected : Ranked) : Prop :=
  ∃ ident output outer inner,
    let fn := Ranked.arr input output outer
    let ctx := (input, Zone.loc) :: restrict scope.table fn [(ident, .glob)]
    Checks scope true [] (.lam bt (.var 0)) ident ∧
    Checks scope true ctx (.casesOnData choose (.arr ft bt) [arm, arm]) (.arr selected output inner) ∧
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
        | app select arg => exact ⟨_, _, _, _, _, _, identity, select, arg, call⟩

theorem arm_param {scope result input selected} (slice : Slice scope result input selected) :
    ∃ ctx output, Checks scope true ((selected, .loc) :: ctx) (.app (.var 0) (bit true)) output := by
  obtain ⟨_, _, _, _, _, select, _, _⟩ := slice
  cases select with
  | @cases _ _ _ _ _ _ layout _ _ _ _ _ _ branches =>
    generalize layout.fields = fields at branches
    cases branches with
    | cons first _ =>
      cases first with
      | lam _ body => exact ⟨_, _, body⟩

theorem strict {scope result input selected} (slice : Slice scope result input selected) :
    rank scope.table input < rank scope.table selected := by
  obtain ⟨ident, output, outer, inner, identity, _, arg, call⟩ := slice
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

end LSL.Source.Scott.WeakRanks
