import Formalization.QueryPrefix

namespace LSL.Source.Scott.Callback

open LSL.Source.Scott.Examples

private abbrev bt := Ty.data 0 []
private abbrev box := Ty.data 1 []
private abbrev flagR := Ranked.data 0
private abbrev boxR := Ranked.data 1
private abbrev fnR := Ranked.arr flagR flagR 0
private abbrev worker := Ranked.arr fnR (.arr boxR fnR 0) 0
private abbrev scope : Scope := ⟨table, [], [], exports table []⟩

def branch := Expr.casesOnData (.var 1) bt [.app (.var 3) (.var 0)] 1

def call (index : Nat) (callback value : Expr) (flag : Bool) :=
  Expr.app (.app (.app (.var index) callback) value) (bit flag)

def program := Expr.bind (.arr (.arr bt bt) (.arr box (.arr bt bt)))
  (.lam (.arr bt bt) (.lam box (.lam bt (.casesOnData (.var 0) bt [branch, branch]))))
  (call 0 (.lam bt (call 1 (.lam bt (.var 0)) (.con 1 [] 0 [.var 0]) false))
    (.con 1 [] 0 [bit true]) true)

theorem checked : Checks scope false [] program flagR := by
  have bitFits : Fits table [] bt flagR := .data rfl rfl .nil
  have boxFits : Fits table [] box boxR := .data rfl rfl .nil
  have fnFits : Fits table [] (.arr bt bt) fnR := .arr bitFits bitFits
  have arm : Checks scope true [(flagR, .loc), (boxR, .loc), (fnR, .loc)] branch flagR := by
    refine .cases (slot := 1) (.var (zone := .loc) rfl (by decide)) rfl rfl bitFits (.cons ?_ .nil)
    exact .app (dom := flagR) (extra := 0) (.var (zone := .loc) rfl (by decide))
      (.var (zone := .loc) rfl (by decide))
  refine .bind (ty := worker) (.arr fnFits (.arr boxFits fnFits))
    (.lam fnFits (.lam boxFits (.lam bitFits ?_))) ?_
  · exact .cases (slot := 0) (.var (zone := .loc) rfl (by decide)) rfl rfl bitFits
      (.cons arm (.cons arm .nil))
  · refine .app (dom := flagR) (extra := 0) (.app (dom := boxR) (extra := 0)
      (.app (dom := fnR) (extra := 0) (.var (zone := .glob) rfl (by decide)) (.lam bitFits ?_))
      (.con rfl rfl .nil rfl (.cons (.con rfl rfl .nil rfl .nil) .nil))) (.con rfl rfl .nil rfl .nil)
    exact .app (dom := flagR) (extra := 0) (.app (dom := boxR) (extra := 0)
      (.app (dom := fnR) (extra := 0) (.var (zone := .glob) rfl (by decide))
        (.lam bitFits (.var (zone := .loc) rfl (by decide))))
      (.con rfl rfl .nil rfl (.cons (.var (zone := .loc) rfl (by decide)) .nil))) (.con rfl rfl .nil rfl .nil)

theorem admitted : Admits decls [] program bt :=
  ⟨table, flagR, layouts_ok, .data rfl rfl .nil, checked⟩

def plain := (compile decls [] 20 none program).get (by decide)

theorem compiled : compile decls [] 20 none program = some plain := rfl

private def snapshot (t : Term) (n : Nat) (s : PState) : PState := match stop t n s with
  | .next next => next
  | _ => s

private theorem snapshot_reach (t : Term) (n : Nat) (s : PState) : PReach t s (snapshot t n s) := by
  have reach {k start last} (eq : stop t k start = .next last) : PReach t start last := by
    induction k generalizing start with
    | zero => cases eq; exact .refl
    | succ k ih =>
      rw [stop] at eq
      cases step : pstep t start <;> rw [step] at eq <;> try contradiction
      exact .head step (ih eq)
  unfold snapshot
  split
  · exact reach (by assumption)
  · exact .refl

private def state := snapshot plain 148 (.first 2)

def outer : Addr := [.fn, .arg, .fn, .body, .body, .body, .arg]
def inner : Addr := [.fn, .arg, .body, .body, .body, .arg]
def param : Addr := [.body, .arg]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem witness : ((Exit.trees (tapeExits state.tape)).map Exit.occ)[5]? = some inner := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem position : state.pos = .down outer := by decide +kernel

theorem not_separated : ¬ SeparatedQueries plain := by
  intro sep
  have safe : state.Separated plain := sep [] [] .root 2 state (snapshot_reach plain 148 (.first 2))
  have sub : plain.sub outer = some (.var 1 []) := rfl
  simp only [PState.Separated, position, sub] at safe
  obtain ⟨e, mem, hit⟩ := List.mem_map.mp (List.mem_iff_getElem?.mpr ⟨5, witness⟩)
  have same := safe param rfl e mem (by rw [hit]; rfl)
  exact (by decide : inner ≠ outer) (hit.symm.trans same)

theorem no_policy {mark ties} (guarded : Guarded [] plain mark) (logs : LogRanks plain mark) :
    ¬ TiePolicy plain mark ties := fun policy => not_separated (separated_of_ties guarded logs policy)

def field : Addr := [.arg, .arg, .fn, .body, .body, .body, .arg]
private def fieldUse : Addr := .arg :: .body :: field
def callback : Addr := [.arg, .fn, .fn, .body, .fn]
private def callbackUse : Addr := .arg :: .arg :: .fn :: .body :: callback
private def atStep (n : Nat) := snapshot plain n (.first 2)

private theorem query (n : Nat) : Queried plain (atStep n) :=
  ⟨[], [], 2, .root, snapshot_reach plain n (.first 2)⟩

private theorem event : Boundary plain state param outer state.tape := by
  have rebuild : state = ⟨.down outer, state.tape, state.log, state.hist⟩ := by rw [← position]
  rw [rebuild]
  exact .leave (i := 1) (path := []) rfl rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem edges :
    ((tapeExits state.tape).map Exit.occ)[0]? = some fieldUse ∧
    (atStep 146).pos = .down fieldUse ∧
    (((atStep 146).log.take (argDepth fieldUse - argDepth field)).map Exit.occ)[0]? = some callbackUse ∧
    (atStep 140).pos = .down callbackUse ∧
    (((atStep 140).log.take (argDepth callbackUse - argDepth callback)).map Exit.occ)[1]? = some inner := by
  decide +kernel

private theorem saved_le {mark s a b e c} (closed : ClosedOnSave plain (Lower plain mark))
    (q : Queried plain s) (pos : s.pos = .down a) (bound : binderOf plain a = some b)
    (depth : 0 < argDepth b) (mem : e ∈ s.log.take (argDepth a - argDepth b))
    (hit : binderOf plain e.occ = some c) : (mark.binding c).1 ≤ (mark.binding b).1 := by
  apply Nat.le_of_lt_succ
  refine closed s q a b pos bound depth ((mark.binding b).1 + 1) ?_ e mem c hit
  intro d eq
  cases bound.symm.trans eq
  exact Nat.lt_succ_self _

theorem rival_of_equal {mark : Mark} (dx : (mark.binding field).1 = (mark.binding param).1)
  (xz : (mark.binding callback).1 = (mark.binding field).1) : TieReach plain mark param outer inner ∧
      binderOf plain inner = some param ∧ inner ≠ outer := by
  obtain ⟨root, posX, saveX, posZ, saveZ⟩ := edges
  obtain ⟨x, mx, hx⟩ := List.mem_map.mp (List.mem_iff_getElem?.mpr ⟨0, root⟩)
  obtain ⟨z, mz, hz⟩ := List.mem_map.mp (List.mem_iff_getElem?.mpr ⟨0, saveX⟩)
  obtain ⟨d, md, hd⟩ := List.mem_map.mp (List.mem_iff_getElem?.mpr ⟨1, saveZ⟩)
  have bx : binderOf plain x.occ = some field := by rw [hx]; rfl
  have bz : binderOf plain z.occ = some callback := by rw [hz]; rfl
  have bd : binderOf plain d.occ = some param := by rw [hd]; rfl
  have dup : ∃ other, binderOf plain other = some param ∧ other ≠ outer := ⟨inner, rfl, by decide⟩
  have first : TieReach plain mark param outer fieldUse := hx ▸
    (TieReach.root (mark := mark) (query 148) event (by decide) dup mx bx (by omega))
  have second : TieReach plain mark param outer callbackUse := hz ▸
    (TieReach.save first (query 146) posX (c := field) rfl (by decide) (by omega) mz bz (by omega))
  refine ⟨?_, rfl, by decide⟩
  exact hd ▸ (TieReach.save second (query 140) posZ (c := callback) rfl (by decide) (by omega) md bd (by omega))

theorem rival {mark} (guarded : Guarded [] plain mark) (logs : LogRanks plain mark)
    (weak : WeakTape plain mark) : TieReach plain mark param outer inner ∧
      binderOf plain inner = some param ∧ inner ≠ outer := by
  obtain ⟨root, posX, saveX, posZ, saveZ⟩ := edges
  obtain ⟨x, mx, hx⟩ := List.mem_map.mp (List.mem_iff_getElem?.mpr ⟨0, root⟩)
  obtain ⟨z, mz, hz⟩ := List.mem_map.mp (List.mem_iff_getElem?.mpr ⟨0, saveX⟩)
  obtain ⟨d, md, hd⟩ := List.mem_map.mp (List.mem_iff_getElem?.mpr ⟨1, saveZ⟩)
  have closed := rank_closed guarded logs
  have dx := weak state (query 148) param outer _ event (by decide) ⟨inner, rfl, by decide⟩
    x mx field (by rw [hx]; rfl)
  have xz := saved_le closed (query 146) posX (b := field) rfl (by decide) mz (c := callback) (by rw [hz]; rfl)
  have zd := saved_le closed (query 140) posZ (b := callback) rfl (by decide) md (c := param) (by rw [hd]; rfl)
  exact rival_of_equal (by omega) (by omega)

theorem evaluates : Evaluates [] program (.con 0 0 []) := ⟨40, rfl⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6400000 in
theorem correct : Correct decls [] program bt := by
  refine certified (value := .con 0 0 []) (expected := .lam (.lam (.var 1))) 40 20 500 5 rfl compiled ?_ ?_
  · rw [encode]; rfl
  · decide +kernel

open QueryPrefix

private def answer : Exit × List Addr :=
  match stop plain 324 (.first 2) with
  | .done [.p e] hist => (e, hist)
  | _ => (.outside, [])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6400000 in
theorem ordered : OrderedReturns (share plain) := by
  have short (k : Nat) (lt : k < 2) : Finishes plain (.first k) .stuck ∧
      ∀ tail, Finishes plain (Start (List.replicate k .q ++ .p .outside :: tail) []) .stuck := by
    have casesK : k = 0 ∨ k = 1 := by omega
    rcases casesK with rfl | rfl
    · exact short_lambda (last := snapshot plain 160 (.first 0)) (steps := 160)
        (a := [.arg, .arg, .fn, .body, .fn]) (ann := .o) (body := .lam .o (.var 1 [])) rfl rfl rfl rfl
    · exact short_lambda (last := snapshot plain 161 (.first 1)) (steps := 161)
        (a := [.body, .arg, .arg, .fn, .body, .fn]) (ann := .o) (body := .var 1 []) rfl rfl rfl rfl
  have cert : Exchange plain 2 answer.1 answer.2 :=
    ⟨stop_sound (n := 324) rfl trivial, stop_sound (n := 324) rfl trivial,
      fun k lt => (short k lt).1, fun k lt => (short k lt).2⟩
  exact (ordered_share_iff plain).mpr cert.ordered

end LSL.Source.Scott.Callback
