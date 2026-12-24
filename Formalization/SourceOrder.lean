import Formalization.SourceGuards
import Formalization.SpineOrder
import Formalization.SourceScottExamples

namespace LSL.Source.Scott

theorem parts_reachable {term : Term} {fuel : Nat} {start : PState}
    (hit : ReadbackExamples.parts term fuel start = true) :
    ∃ state, PReach term start state ∧ pstep term state = .parted := by
  induction fuel generalizing start with
  | zero => cases hit
  | succ fuel ih =>
    cases step : pstep term start <;> simp [ReadbackExamples.parts, step] at hit
    · obtain ⟨state, run, bad⟩ := ih hit
      exact ⟨state, .head step run, bad⟩
    · exact ⟨start, .refl, step⟩

theorem parts_not_ordered {term : Term} {fuel n : Nat}
    (hit : ReadbackExamples.parts term fuel (.first n) = true) : ¬ OrderedReturns term := by
  obtain ⟨state, run, bad⟩ := parts_reachable hit
  exact fun ordered => ordered [] [] .root n state run bad

theorem decoration_insufficient : ∃ term, Decorated [] term ∧ ¬ OrderedReturns (share term) := by
  refine ⟨LSL.Examples.selfApplication, ?_, parts_not_ordered (fuel := 2000) (n := 2) (by decide)⟩
  refine ⟨.app 0 (.lam 0 .glob (.app 0 .var .var))
    (.lam 0 .loc (.lam 0 .loc (.app 0 .var (.app 0 .var .var)))),
    .app (.lam (.app ?_ ?_)) (.lam (.lam (.app ?_ (.app ?_ ?_))))⟩
  · exact .var (r := 0) (zone := .glob) rfl (by decide)
  · exact .var (r := 0) (zone := .glob) rfl (by decide)
  all_goals exact .var (r := 0) (zone := .loc) rfl (by decide)

def Queried (t : Term) (s : PState) : Prop :=
  ∃ U H n, OutputPoint t U H ∧ PReach t ⟨.down [], U ++ List.replicate n .q, [], H⟩ s

theorem Queried.spine {t s} (query : Queried t s) : Spine t s := by
  obtain ⟨_, _, _, point, run⟩ := query
  exact (point_spine point _).reach run

def Lower (t : Term) (mark : Mark) (n : Nat) (e : Exit) : Prop :=
  ∀ b, binderOf t e.occ = some b → (mark.binding b).1 < n

def Inherits {α : Type} (t : Term) (test : α → Exit → Prop) (e : Exit) : Prop :=
  IsLocal t e → ∀ key, test key e → ∀ child ∈ Exit.trees e.saved, test key child

abbrev Nested (t : Term) (mark : Mark) := Inherits t (Lower t mark)

def ClosedOnSave {α : Type} (t : Term) (test : α → Exit → Prop) : Prop :=
  ∀ s, Queried t s → ∀ a b, s.pos = .down a → binderOf t a = some b → 0 < argDepth b →
    ∀ key, test key (.mk a (s.log.take (argDepth a - argDepth b))) →
      ∀ child ∈ s.log.take (argDepth a - argDepth b), test key child

def LogRanks (t : Term) (mark : Mark) : Prop :=
  ∀ s, Queried t s → ∀ a b, s.pos = .down a → binderOf t a = some b → 0 < argDepth b →
    (mark.binding b).2 = .loc ∧
    ∀ child ∈ s.log.take (argDepth a - argDepth b), ∀ c, binderOf t child.occ = some c →
      ∃ k ∈ mark.saved a b, (mark.binding c).1 ≤ k

theorem inherit_trees {α : Type} {test : α → Exit → Prop} {t n es}
  (nested : ∀ e ∈ Exit.trees es, Inherits t test e)
  (loc : ∀ e ∈ es, IsLocal t e) (roots : ∀ e ∈ es, test n e) :
  ∀ child ∈ Exit.trees es, test n child := by
  intro child mem
  obtain ⟨e, root, below⟩ := mem_trees mem
  have present : e ∈ Exit.trees es := by
    obtain ⟨before, after, rfl⟩ := List.append_of_mem root
    simp [Exit.trees_append, Exit.trees_cons]
  rw [Exit.tree_eq] at below
  rcases List.mem_cons.mp below with rfl | saved
  · exact roots _ root
  · exact nested e present (loc e root) n (roots e root) child saved

private theorem nested_step {α : Type} {test : α → Exit → Prop} {t s s'} (closed : ClosedOnSave t test)
  (query : Queried t s) (old : ∀ e ∈ s.live, Inherits t test e) (step : pstep t s = .next s') :
  ∀ e ∈ s'.live, Inherits t test e := by
  have inv := query.spine
  refine (live_step inv.sized old ?_ step).2
  intro a b pos bound loc n low
  have depth := loc b bound
  have len := inv.sized.1
  rw [pos] at len
  change s.log.length = argDepth a at len
  have above : argDepth b ≤ argDepth a := by
    unfold binderOf at bound
    split at bound <;> try contradiction
    split at bound <;> try contradiction
    rename_i addr eq
    cases bound
    exact (binder_above eq).1
  apply inherit_trees (test := test)
  · intro child mem
    apply old
    apply List.mem_append_right
    rw [← List.take_append_drop (argDepth a - argDepth b) s.log, Exit.trees_append]
    exact List.mem_append_left _ mem
  · exact logOK_take_local inv.log (n := argDepth a - argDepth b) (by omega)
  · exact closed s query a b pos bound depth n low

private theorem extend_run {t start s next} (run : PReach t start s) (step : pstep t s = .next next) :
    PReach t start next := by
  induction run with
  | refl => exact .head step .refl
  | head first _ ih => exact .head first (ih step)

private theorem nested_reach {α : Type} {test : α → Exit → Prop} {t s s'} (closed : ClosedOnSave t test)
  (run : PReach t s s') : Queried t s → (∀ e ∈ s.live, Inherits t test e) →
  ∀ e ∈ s'.live, Inherits t test e := by
  induction run with
  | refl => exact fun _ => id
  | head step _ ih =>
    intro query old
    apply ih _ (nested_step closed query old step)
    obtain ⟨U, H, n, point, earlier⟩ := query
    exact ⟨U, H, n, point, extend_run earlier step⟩

theorem inherit_live {α : Type} {test : α → Exit → Prop} {t s} (closed : ClosedOnSave t test)
  (query : Queried t s) : ∀ e ∈ s.live, Inherits t test e := by
  obtain ⟨U, H, n, point, run⟩ := query
  apply nested_reach closed run ⟨U, H, n, point, .refl⟩
  clear run s
  induction point generalizing n with
  | root => simp [PState.live, tapeExits_replicate, Exit.trees_nil]
  | @arg U H j state W e m i H' previous run done _ ih =>
    have old := nested_reach closed run ⟨U, H, j, previous, .refl⟩ (ih j)
    have size := ((point_spine previous j).reach run).sized
    obtain ⟨pos, tape, log, hist⟩ := state
    obtain ⟨rfl, rfl, rfl⟩ := pstep_done done
    have empty : log = [] := List.eq_nil_of_length_eq_zero size.1
    subst log
    rw [child_live W e m]
    intro child mem
    rcases List.mem_cons.mp mem with rfl | before
    · simp [Inherits, show Exit.outside.saved = [] from rfl, Exit.trees_nil]
    · exact old child before

theorem rank_closed {t mark} (guarded : Guarded [] t mark) (logs : LogRanks t mark) :
    ClosedOnSave t (Lower t mark) := by
  intro s query a b pos bound depth n low child mem c hit
  obtain ⟨zone, align⟩ := logs s query a b pos bound depth
  have limits := guarded.local_bound bound (r := (mark.binding b).1) (by rw [← zone])
  obtain ⟨k, crossed, le⟩ := align child mem c hit
  exact Nat.lt_of_le_of_lt (Nat.le_trans le (limits k crossed)) (low b bound)

theorem nested_live {t mark s} (guarded : Guarded [] t mark) (logs : LogRanks t mark)
    (query : Queried t s) : ∀ e ∈ s.live, Nested t mark e :=
  inherit_live (rank_closed guarded logs) query

inductive Boundary (t : Term) : PState → Addr → Addr → List Item → Prop where
  | leave {a i path tape log hist b} : t.sub a = some (.var i path) → binderOf t a = some b →
      Boundary t ⟨.down a, tape, log, hist⟩ b a tape
  | enter {b e tape log hist} : binderOf t e.occ = some b →
      Boundary t ⟨.down b, .p e :: tape, log, hist⟩ b e.occ tape

def TapeRanks (t : Term) (mark : Mark) : Prop :=
  ∀ s, Queried t s → ∀ b o tape, Boundary t s b o tape → 0 < argDepth b →
    (∃ other, binderOf t other = some b ∧ other ≠ o) →
    ∀ e ∈ tapeExits tape, Lower t mark (mark.binding b).1 e

abbrev Ties := Addr → Addr → Addr → Prop

def Allowed (t : Term) (mark : Mark) (ties : Ties) (key : Addr × Addr) (e : Exit) : Prop :=
  ∀ c, binderOf t e.occ = some c → (mark.binding c).1 < (mark.binding key.1).1 ∨
    ((mark.binding c).1 = (mark.binding key.1).1 ∧ ties key.1 key.2 e.occ)

structure TiePolicy (t : Term) (mark : Mark) (ties : Ties) : Prop where
  excludes : ∀ b o a, ties b o a → binderOf t a = some b → a = o
  saves : ∀ s, Queried t s → ∀ a c, s.pos = .down a → binderOf t a = some c → 0 < argDepth c →
    ∀ b o, ties b o a → (mark.binding c).1 = (mark.binding b).1 →
    ∀ e ∈ s.log.take (argDepth a - argDepth c), ∀ d, binderOf t e.occ = some d →
      (mark.binding d).1 = (mark.binding c).1 → ties b o e.occ
  roots : ∀ s, Queried t s → ∀ b o tape, Boundary t s b o tape → 0 < argDepth b →
    (∃ other, binderOf t other = some b ∧ other ≠ o) →
    ∀ e ∈ tapeExits tape, Allowed t mark ties (b, o) e

def WeakTape (t : Term) (mark : Mark) : Prop :=
  ∀ s, Queried t s → ∀ b o tape, Boundary t s b o tape → 0 < argDepth b →
    (∃ other, binderOf t other = some b ∧ other ≠ o) →
    ∀ e ∈ tapeExits tape, ∀ c, binderOf t e.occ = some c → (mark.binding c).1 ≤ (mark.binding b).1

inductive TieReach (t : Term) (mark : Mark) (b o : Addr) : Addr → Prop where
  | root {s tape e c} : Queried t s → Boundary t s b o tape → 0 < argDepth b →
      (∃ other, binderOf t other = some b ∧ other ≠ o) → e ∈ tapeExits tape →
      binderOf t e.occ = some c → (mark.binding c).1 = (mark.binding b).1 → TieReach t mark b o e.occ
  | save {s a c e d} : TieReach t mark b o a → Queried t s → s.pos = .down a →
      binderOf t a = some c → 0 < argDepth c → (mark.binding c).1 = (mark.binding b).1 →
      e ∈ s.log.take (argDepth a - argDepth c) → binderOf t e.occ = some d →
      (mark.binding d).1 = (mark.binding c).1 → TieReach t mark b o e.occ

theorem TiePolicy.least {t mark ties} (policy : TiePolicy t mark ties) {b o a}
    (path : TieReach t mark b o a) : ties b o a := by
  induction path with
  | root query event depth dup mem hit equal =>
    rcases policy.roots _ query _ _ _ event depth dup _ mem _ hit with lt | ⟨_, keep⟩
    · exact False.elim ((Nat.ne_of_lt lt) equal)
    · exact keep
  | save _ query pos bound depth eq mem hit same ih =>
    exact policy.saves _ query _ _ pos bound depth _ _ ih eq _ mem _ hit same

theorem tie_policy_iff {t mark} : (∃ ties, TiePolicy t mark ties) ↔
    WeakTape t mark ∧ ∀ b o a, TieReach t mark b o a → binderOf t a = some b → a = o := by
  constructor
  · rintro ⟨ties, policy⟩
    refine ⟨?_, fun b o a path => policy.excludes b o a (policy.least path)⟩
    intro s query b o tape event depth dup e mem c hit
    rcases policy.roots s query b o tape event depth dup e mem c hit with lt | ⟨eq, _⟩
    · exact Nat.le_of_lt lt
    · exact Nat.le_of_eq eq
  · rintro ⟨weak, excludes⟩
    refine ⟨TieReach t mark, excludes, ?_, ?_⟩
    · intro s query a c pos bound depth b o path eq e mem d hit same
      exact .save path query pos bound depth eq mem hit same
    · intro s query b o tape event depth dup e mem c hit
      rcases Nat.lt_or_eq_of_le (weak s query b o tape event depth dup e mem c hit) with lt | eq
      · exact .inl lt
      · exact .inr ⟨eq, .root query event depth dup mem hit eq⟩

theorem TapeRanks.strict {t mark} (tapes : TapeRanks t mark) :
    TiePolicy t mark (fun _ _ _ => False) := by
  refine ⟨by simp, by simp, ?_⟩
  intro s query b o tape event depth other e mem c hit
  exact .inl (tapes s query b o tape event depth other e mem c hit)

theorem TiePolicy.closed {t mark ties} (policy : TiePolicy t mark ties)
    (guarded : Guarded [] t mark) (logs : LogRanks t mark) : ClosedOnSave t (Allowed t mark ties) := by
  intro s query a c pos bound depth key allowed child mem d hit
  obtain ⟨zone, align⟩ := logs s query a c pos bound depth
  have limits := guarded.local_bound bound (r := (mark.binding c).1) (by rw [← zone])
  obtain ⟨k, crossed, le⟩ := align child mem d hit
  have weak := Nat.le_trans le (limits k crossed)
  rcases allowed c bound with lt | ⟨eq, keep⟩
  · exact .inl (Nat.lt_of_le_of_lt weak lt)
  rcases Nat.lt_or_eq_of_le weak with lower | same
  · exact .inl (eq ▸ lower)
  · exact .inr ⟨same.trans eq, policy.saves s query a c pos bound depth _ _ keep eq child mem d hit same⟩

private theorem boundary_compatible {α : Type} {test : α → Exit → Prop} {t s b o tape}
    (closed : ClosedOnSave t test) (key : α)
    (rootsOK : 0 < argDepth b → (∃ other, binderOf t other = some b ∧ other ≠ o) →
      ∀ e ∈ tapeExits tape, test key e)
    (exclude : ∀ e, test key e → binderOf t e.occ = some b → e.occ = o) (query : Queried t s)
    (event : Boundary t s b o tape) : Compatible t b o tape := by
  have inv := query.spine
  have nested := inherit_live closed query
  have loc : ∀ e ∈ Exit.trees (tapeExits tape), IsLocal t e := by
    cases event with
    | leave sub _ => exact inv.at_variable sub
    | enter => exact inv.at_return
  intro child mem bound
  by_cases same : child.occ = o
  · exact same
  have low := rootsOK (loc child mem b bound) ⟨_, bound, same⟩
  have subset : ∀ e ∈ Exit.trees (tapeExits tape), Inherits t test e := by
    cases event with
    | leave => exact fun _ h => nested _ (List.mem_append_left _ h)
    | enter => rw [live_tape] at nested; exact fun _ h => nested _ (List.mem_append_left _ h)
  have roots : ∀ e ∈ tapeExits tape, IsLocal t e := by
    intro e present
    obtain ⟨before, after, split⟩ := List.append_of_mem present
    exact loc e (by rw [split, Exit.trees_append, Exit.trees_cons]; simp)
  exact exclude child (inherit_trees subset roots low child mem) bound

theorem separated_of_boundaries {t} (compatible : ∀ {s b o tape}, Queried t s →
    Boundary t s b o tape → binderOf t o = some b → Compatible t b o tape) : SeparatedQueries t := by
  intro U H point n s run
  have query : Queried t s := ⟨U, H, n, point, run⟩
  obtain ⟨pos, tape, log, hist⟩ := s
  cases pos with
  | up => trivial
  | down a =>
    cases sub : t.sub a with
    | none => simp [PState.Separated, sub]
    | some term =>
      cases term with
      | app => simp [PState.Separated, sub]
      | var =>
        simp only [PState.Separated, sub]
        exact fun _ bound => compatible query (.leave sub bound) bound
      | lam =>
        cases tape with
        | nil => simp [PState.Separated, sub]
        | cons item tail =>
          cases item with
          | q => simp [PState.Separated, sub]
          | p =>
            simp only [PState.Separated, sub]
            exact fun bound => compatible query (.enter bound) bound

theorem separated_of_ties {t mark ties} (guarded : Guarded [] t mark)
    (logs : LogRanks t mark) (policy : TiePolicy t mark ties) : SeparatedQueries t := by
  apply separated_of_boundaries
  intro s b o tape query event _
  refine boundary_compatible (policy.closed guarded logs) (b, o) (policy.roots s query b o tape event)
    ?_ query event
  intro child safe bound
  rcases safe b bound with lt | ⟨_, keep⟩
  · exact False.elim (Nat.lt_irrefl _ lt)
  · exact policy.excludes b o _ keep bound

theorem ordered_of_ties {t mark ties} (guarded : Guarded [] t mark)
    (logs : LogRanks t mark) (policy : TiePolicy t mark ties) : OrderedReturns (share t) :=
  (ordered_share_iff t).mpr (ordered_of_separated (separated_of_ties guarded logs policy))

def Duplicated (t : Term) (b : Addr) : Prop :=
  ∃ x y, binderOf t x = some b ∧ binderOf t y = some b ∧ x ≠ y

def Barrier (t : Term) (b : Addr) (e : Exit) : Prop :=
  Duplicated t b → binderOf t e.occ ≠ some b

theorem separated_of_barriers {t : Term}
    (saves : ∀ s, Queried t s → ∀ a c, s.pos = .down a → binderOf t a = some c → 0 < argDepth c →
      ∀ b, b ≠ c → ∀ e ∈ s.log.take (argDepth a - argDepth c), Barrier t b e)
    (roots : ∀ s, Queried t s → ∀ b o tape, Boundary t s b o tape → 0 < argDepth b →
      ∀ e ∈ tapeExits tape, Barrier t b e) : SeparatedQueries t := by
  have closed : ClosedOnSave t (Barrier t) := by
    intro s query a c pos hit depth b safe e mem dup
    apply saves s query a c pos hit depth b _ e mem dup
    intro same
    subst b
    exact safe dup hit
  apply separated_of_boundaries
  intro s b o tape query event bound
  refine boundary_compatible closed b (fun depth _ => roots s query b o tape event depth) ?_ query event
  intro child safe other
  exact Classical.byContradiction fun different => safe ⟨_, _, other, bound, different⟩ other

theorem separated_of_ranks {t mark} (guarded : Guarded [] t mark)
    (logs : LogRanks t mark) (tapes : TapeRanks t mark) : SeparatedQueries t :=
  separated_of_ties guarded logs tapes.strict

theorem ordered_of_ranks {t mark} (guarded : Guarded [] t mark)
    (logs : LogRanks t mark) (tapes : TapeRanks t mark) : OrderedReturns (share t) :=
  (ordered_share_iff t).mpr (ordered_of_separated (separated_of_ranks guarded logs tapes))

theorem conflict_local {t b} (site : ConflictSite t b) : 0 < argDepth b := by
  obtain ⟨_, _, _, _, _, _, point, run, conflict⟩ := site
  exact conflict.local_binder point run

namespace EqualRank

open LSL.Source.Scott.Examples

private abbrev bitTy := Ty.data 0 []
private abbrev boxTy := Ty.data 1 []

def program : Expr :=
  .bind (.arr boxTy bitTy)
    (.lam boxTy (.casesOnData (.var 0) bitTy [.casesOnData (.var 1) bitTy [.var 1] 1] 1))
    (.app (.var 0) (.con 1 [] 0 [bit true]))

theorem checked : Checks ⟨table, [], [], exports table []⟩ false [] program (.data 0) := by
  have bitFits : Fits table [] bitTy (.data 0) := .data rfl rfl .nil
  have boxFits : Fits table [] boxTy (.data 1) := .data rfl rfl .nil
  refine .bind (ty := .arr (.data 1) (.data 0) 0) (.arr boxFits bitFits) (.lam boxFits ?_) ?_
  · refine .cases (slot := 1) (.var (zone := .loc) rfl (by decide)) rfl rfl bitFits (.cons ?_ .nil)
    refine .cases (slot := 1) (.var (zone := .loc) rfl (by decide)) rfl rfl bitFits (.cons ?_ .nil)
    exact .var (zone := .loc) rfl (by decide)
  · exact .app (dom := .data 1) (extra := 0) (.var (zone := .glob) rfl (by decide))
      (.con rfl rfl .nil rfl (.cons (.con rfl rfl .nil rfl .nil) .nil))

theorem admitted : Admits decls [] program bitTy :=
  ⟨table, .data 0, layouts_ok, .data rfl rfl .nil, checked⟩

private def advance (t : Term) : Nat → PState → PState
  | 0, s => s
  | n + 1, s => match pstep t s with
    | .next next => advance t n next
    | _ => s

private theorem advance_reach (t : Term) (n : Nat) (s : PState) : PReach t s (advance t n s) := by
  induction n generalizing s with
  | zero => exact .refl
  | succ n ih =>
    rw [advance]
    cases step : pstep t s with
    | next next => exact .head step (ih next)
    | _ => exact .refl

def plain : Term := (compile decls [] 12 none program).get (by decide)

theorem compiled : compile decls [] 12 none program = some plain := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem correct : Correct decls [] program bitTy := by
  refine certified (value := .con 0 0 []) (expected := .lam (.lam (.var 1))) 20 12 500 5 rfl compiled ?_ rfl
  rw [encode]; rfl

def boxBinder : Addr := [.arg]
def fieldBinder : Addr := [.arg, .body, .arg]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem strict_fails (mark : Mark) (equal : (mark.binding boxBinder).1 = (mark.binding fieldBinder).1) :
    ¬ TapeRanks plain mark := by
  intro tapes
  let state := advance plain 44 (.first 2)
  have query : Queried plain state := ⟨[], [], 2, .root, advance_reach plain 44 (.first 2)⟩
  have event : Boundary plain state boxBinder [.fn, .body, .arg] state.tape := by
    have pos : state.pos = .down [.fn, .body, .arg] := rfl
    have rebuild : state = ⟨.down [.fn, .body, .arg], state.tape, state.log, state.hist⟩ := by rw [← pos]
    rw [rebuild]
    exact .leave (i := 0) (path := []) rfl rfl
  have lower := tapes _ query _ _ _ event (by decide)
    ⟨[.fn, .body, .arg, .body, .arg], rfl, by decide⟩
  have member : [.body, .arg, .body, .arg, .body, .arg] ∈ (tapeExits state.tape).map Exit.occ := by
    change _ ∈ (tapeExits (advance plain 44 (.first 2)).tape).map Exit.occ
    decide
  obtain ⟨e, mem, occ⟩ := List.mem_map.mp member
  have lt := lower e mem fieldBinder (by rw [occ]; rfl)
  exact Nat.lt_irrefl _ (equal ▸ lt : (mark.binding fieldBinder).1 < (mark.binding fieldBinder).1)

end EqualRank

end LSL.Source.Scott
