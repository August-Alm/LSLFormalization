import Formalization.Pending

namespace LSL.Source.Scott.TapeFlow

structure Flow (t : Term) (mark : Mark) (State : Type) where
  port : Addr → State
  yes : State → State
  ptr : State → State
  level : State → Nat
  downQ : ∀ value, level (yes value) ≤ level value
  downP : ∀ value, level (ptr value) ≤ level value
  app : ∀ addr fn arg, t.sub addr = some (.app fn arg) →
    yes (port (.fn :: addr)) = port addr ∧ ptr (port (.fn :: addr)) = port (.arg :: addr)
  lam : ∀ addr ann body, t.sub addr = some (.lam ann body) → yes (port addr) = port (.body :: addr)
  var : ∀ occ target, binderOf t occ = some target → port occ = ptr (port target)
  lower : ∀ occ target, binderOf t occ = some target → (mark.binding target).1 ≤ level (port target)
  upper : ∀ occ target, binderOf t occ = some target → 0 < argDepth target →
    (∃ other, binderOf t other = some target ∧ other ≠ occ) → level (port occ) ≤ (mark.binding target).1

namespace Flow
variable {t : Term} {mark : Mark} {State : Type} (flow : Flow t mark State)

def Ticket (value : State) (exit : Exit) : Prop :=
  ∀ target, binderOf t exit.occ = some target → flow.port target = value

def Tapes : State → List Item → Prop
  | _, [] => True
  | value, .q :: rest => Tapes (flow.yes value) rest
  | value, .p exit :: rest => flow.Ticket value exit ∧ Tapes (flow.ptr value) rest

theorem bound {value tape} (fits : flow.Tapes value tape) :
    ∀ exit ∈ tapeExits tape, ∀ target, binderOf t exit.occ = some target →
      (mark.binding target).1 ≤ flow.level value := by
  induction tape generalizing value with
  | nil => simp [tapeExits]
  | cons item rest ih =>
    intro exit mem target hit
    cases item with
    | q => exact Nat.le_trans (ih fits exit mem target hit) (flow.downQ value)
    | p ticket =>
      rw [tapeExits, List.mem_append, List.mem_singleton] at mem
      rcases mem with old | rfl
      · exact Nat.le_trans (ih fits.2 exit old target hit) (flow.downP value)
      · rw [← fits.1 target hit]; exact flow.lower _ _ hit

theorem extend {prefixItems tail} (value : State) (fits : flow.Tapes value (prefixItems ++ tail))
    {more} (replace : ∀ state, flow.Tapes state more) : flow.Tapes value (prefixItems ++ more) := by
  induction prefixItems generalizing value with
  | nil => exact replace value
  | cons item rest ih =>
    cases item with
    | q => exact ih _ fits
    | p exit => exact ⟨fits.1, ih _ fits.2⟩

theorem questions (count) (value : State) : flow.Tapes value (List.replicate count .q) := by
  induction count generalizing value with
  | zero => trivial
  | succ count ih => rw [List.replicate_succ]; exact ih _

theorem child (index count : Nat) (value : State) :
    flow.Tapes value (List.replicate index .q ++ [.p .outside] ++ List.replicate count .q) := by
  induction index generalizing value with
  | zero => exact ⟨by intro target hit; simp [binderOf_outside] at hit, flow.questions _ _⟩
  | succ index ih => rw [List.replicate_succ]; exact ih _

def Logs : Addr → List Exit → Prop
  | [], log => log = []
  | .fn :: addr, log | .body :: addr, log => Logs addr log
  | .arg :: _, [] => False
  | .arg :: addr, exit :: log => flow.Ticket (flow.port (.fn :: addr)) exit ∧ Logs addr log

def Saved (exit : Exit) := ∀ target, binderOf t exit.occ = some target →
  ∀ rest, flow.Logs target rest → flow.Logs exit.occ (exit.saved ++ rest)

theorem splitLog {occ index target log} (hit : binder occ index = .inr target)
    (ok : flow.Logs occ log) :
    flow.Logs target (log.drop (argDepth occ - argDepth target)) ∧
    ∀ rest, flow.Logs target rest → flow.Logs occ (log.take (argDepth occ - argDepth target) ++ rest) := by
  induction occ generalizing index log with
  | nil => simp [binder] at hit
  | cons dir addr ih =>
    cases dir with
    | fn => simpa [Logs] using ih (index := index) (log := log) hit ok
    | body =>
      cases index with
      | zero => simp [binder] at hit; subst target; simpa [Logs] using ok
      | succ idx => simpa [Logs] using ih (index := idx) (log := log) hit ok
    | arg =>
      cases log with
      | nil => contradiction
      | cons exit tail =>
        have depth : argDepth target ≤ argDepth addr := by
          obtain ⟨part, eq, _⟩ := binder_inr addr index target hit
          rw [eq, argDepth_append]; simp
        have eq : argDepth (.arg :: addr) - argDepth target = argDepth addr - argDepth target + 1 := by
          simp; omega
        obtain ⟨below, restore⟩ := ih (index := index) hit ok.2
        rw [eq]
        exact ⟨below, fun rest good => ⟨ok.1, restore rest good⟩⟩

structure Safe (state : PState) : Prop where
  spine : Spine t state
  tape : flow.Tapes (flow.port state.pos.addr) state.tape
  log : flow.Logs state.pos.addr state.log
  saved : ∀ exit ∈ state.live, flow.Saved exit

theorem keep {first last} (ok : flow.Safe first) (step : pstep t first = .next last) :
    ∀ exit ∈ last.live, flow.Saved exit := by
  refine (live_step ok.spine.sized ok.saved ?_ step).2
  intro occ target pos hit other bound rest good
  change binderOf t occ = some other at bound
  rw [hit] at bound
  cases bound
  have logs := ok.log
  rw [pos] at logs
  unfold binderOf at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  rename_i eq
  cases hit
  exact (flow.splitLog eq logs).2 rest good

theorem step {first last} (ok : flow.Safe first) (move : pstep t first = .next last) :
    flow.Safe last := by
  suffices flow.Tapes (flow.port last.pos.addr) last.tape ∧ flow.Logs last.pos.addr last.log from
    ⟨ok.spine.step move, this.1, this.2, flow.keep ok move⟩
  obtain ⟨pos, tape, log, hist⟩ := first
  have fits := ok.tape
  have logs := ok.log
  obtain ⟨term, node⟩ := ok.spine.valid
  cases pos with
  | down addr =>
    simp only [Pos.addr] at node fits logs
    cases term with
    | app fn arg =>
      simp [pstep, node] at move; subst last
      exact ⟨by simpa [Pos.addr, Tapes, (flow.app _ _ _ node).1] using fits, logs⟩
    | var index path =>
      cases eq : binder addr index with
      | inl => simp [pstep, node, eq] at move
      | inr target =>
        simp [pstep, node, eq] at move; subst last
        have hit : binderOf t addr = some target := by simp [binderOf, node, eq]
        rw [flow.var _ _ hit] at fits
        have ticket : flow.Ticket (flow.port target) ⟨addr, log.take (argDepth addr - argDepth target)⟩ := by
          intro other bound
          have source : binderOf t addr = some other := bound
          rw [hit] at source
          cases source; rfl
        exact ⟨⟨ticket, fits⟩, (flow.splitLog eq logs).1⟩
    | lam ann body =>
      cases tape with
      | nil => simp [pstep, node] at move
      | cons item rest =>
        cases item with
        | q =>
          simp [pstep, node] at move; subst last
          rw [Tapes, flow.lam _ _ _ node] at fits
          exact ⟨fits, logs⟩
        | p exit =>
          simp [pstep, node] at move
          split at move <;> try contradiction
          rename_i hit
          split at move <;> try contradiction
          split at move <;> try contradiction
          rename_i same
          subst_vars
          cases move
          have restore := ok.saved exit (by rw [live_tape]; simp)
          exact ⟨by simpa only [Pos.addr, flow.var _ _ hit] using fits.2, restore addr hit log logs⟩
  | up addr =>
    cases addr with
    | nil => simp [pstep] at move
    | cons dir addr =>
      simp only [Pos.addr, sub_cons] at node fits logs
      cases parent : t.sub addr with
      | none => simp [parent] at node
      | some term =>
        cases dir <;> cases term <;> simp [parent, Term.child] at node
        case fn.app =>
          obtain ⟨yesEq, ptrEq⟩ := flow.app _ _ _ parent
          cases tape with
          | nil => simp [pstep] at move
          | cons item rest =>
            cases item with
            | q =>
              simp [pstep] at move; subst last
              rw [Tapes, yesEq] at fits
              exact ⟨fits, logs⟩
            | p exit =>
              simp [pstep] at move; subst last
              rw [Tapes, ptrEq] at fits
              exact ⟨fits.2, fits.1, logs⟩
        case arg.app =>
          cases log with
          | nil => simp [pstep] at move
          | cons exit rest =>
            simp [pstep] at move; subst last
            simp only [Pos.addr, Tapes, (flow.app _ _ _ parent).2]
            exact ⟨⟨logs.1, fits⟩, logs.2⟩
        case body.lam =>
          simp [pstep] at move; subst last
          simp only [Pos.addr, Tapes, flow.lam _ _ _ parent]
          exact ⟨fits, logs⟩

theorem reach {first last} (ok : flow.Safe first) (run : PReach t first last) : flow.Safe last := by
  induction run with
  | refl => exact ok
  | head move _ ih => exact ih (flow.step ok move)

theorem point {items hist} (query : OutputPoint t items hist) (count : Nat) :
    flow.Safe ⟨.down [], items ++ List.replicate count .q, [], hist⟩ := by
  induction query generalizing count with
  | root =>
    exact ⟨point_spine .root count, flow.questions _ _, rfl,
      by simp [PState.live, tapeExits_replicate, Exit.trees_nil]⟩
  | @arg items hist num state before exit size idx more prev run done lt ih =>
    have ok := flow.reach (ih num) run
    have spine := point_spine (.arg prev run done lt) count
    obtain ⟨pos, tape, log, history⟩ := state
    obtain ⟨rfl, rfl, rfl⟩ := pstep_done done
    have empty : log = [] := ok.log
    subst log
    refine ⟨spine, ?_, rfl, ?_⟩
    · have fits := ok.tape
      change flow.Tapes (flow.port []) (before ++ .p exit :: List.replicate size .q) at fits
      rw [← List.singleton_append, ← List.append_assoc] at fits
      simpa only [Pos.addr, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
        flow.extend _ fits (flow.child idx count)
    · rw [child_live before exit size]
      intro ticket mem
      rcases List.mem_cons.mp mem with rfl | old
      · intro target hit; simp [binderOf_outside] at hit
      · exact ok.saved _ old

include flow in
theorem weakTape : WeakTape t mark := by
  intro state query target occ tape event localDepth many
  obtain ⟨items, hist, count, point, run⟩ := query
  have fits := (flow.reach (flow.point point count) run).tape
  suffices ∃ value, flow.Tapes value tape ∧ flow.level value ≤ (mark.binding target).1 by
    obtain ⟨value, valid, le⟩ := this
    intro exit mem source hit
    exact Nat.le_trans (flow.bound valid exit mem source hit) le
  cases event with
  | leave _ hit => exact ⟨_, fits, flow.upper _ _ hit localDepth many⟩
  | enter hit =>
    have le := flow.upper _ _ hit localDepth many
    rw [flow.var _ _ hit] at le
    exact ⟨_, fits.2, le⟩

end Flow

def supplied : Addr → Nat
  | [] | .arg :: _ => 0
  | .fn :: addr => supplied addr + 1
  | .body :: addr => supplied addr - 1

def direct (term : Term) : Flow term .var (Nat → Prop) where
  port := fun addr index => index < supplied addr ∧ seek term addr index ≠ none
  yes := fun value index => value (index + 1)
  ptr := fun _ _ => False
  level := fun _ => 0
  downP := fun _ => Nat.le_refl _
  downQ := fun _ => Nat.le_refl _
  app := by
    intro addr fn arg node
    constructor <;> funext index <;> simp [supplied, seek_app node]
  lam := by
    intro addr ann body node
    funext index
    simp only [supplied, seek_lam_succ node]
    exact propext (and_congr (by omega) Iff.rfl)
  var := by
    intro occ target hit
    unfold binderOf at hit
    split at hit <;> try contradiction
    rename_i node
    funext index
    simp [seek_var node]
  lower := by
    intro occ target hit
    have absent (addr : Addr) : Mark.atAddr .var addr = none ∨ Mark.atAddr .var addr = some .var := by
      induction addr with
      | nil => simp [Mark.atAddr]
      | cons dir addr ih => rcases ih with eq | eq <;> cases dir <;> simp [Mark.atAddr, eq]
    rcases absent target with eq | eq <;> simp [Mark.binding, eq]
  upper := fun _ _ _ _ _ => Nat.zero_le _

theorem isolated {term state target occ tape} (query : Queried term state)
    (event : Boundary term state target occ tape) :
    ∀ exit ∈ tapeExits tape, ∀ source, binderOf term exit.occ = some source → supplied source = 0 := by
  obtain ⟨items, hist, count, point, run⟩ := query
  have fits := ((direct term).reach ((direct term).point point count) run).tape
  have clear : (direct term).Tapes (fun _ => False) tape := by
    cases event with
    | leave _ hit =>
      change (direct term).Tapes ((direct term).port occ) tape at fits
      rw [(direct term).var _ _ hit] at fits
      exact fits
    | enter _ => exact fits.2
  clear fits event
  induction tape with
  | nil => simp [tapeExits]
  | cons item rest ih =>
    cases item with
    | q => exact ih clear
    | p ticket =>
      intro exit mem source hit
      rw [tapeExits, List.mem_append, List.mem_singleton] at mem
      rcases mem with old | rfl
      · exact ih clear.2 exit old source hit
      · obtain ⟨_, _, node, _⟩ := binderOf_mem hit
        have eq := congrFun (clear.1 source hit) 0
        change (0 < supplied source ∧ seek term source 0 ≠ none) = False at eq
        simp [seek_lam_zero node] at eq
        omega

theorem weakOfExposed {term : Term} {mark : Mark}
    (order : ∀ target occ, binderOf term occ = some target → 0 < argDepth target →
      (∃ other, binderOf term other = some target ∧ other ≠ occ) →
      ∀ source addr, binderOf term addr = some source → 0 < argDepth source → supplied source = 0 →
        (mark.binding source).1 ≤ (mark.binding target).1) : WeakTape term mark := by
  intro state query target occ tape event depth many exit mem source hit
  have free := isolated query event exit mem source hit
  have inside := query.spine.inside
  cases event with
  | @leave _ index _ _ _ _ _ node bound =>
    apply order target occ bound depth many source _ hit _ free
    have positive : 0 < argDepth occ := by
      unfold binderOf at bound
      rw [node] at bound
      cases eq : binder occ index <;> simp [eq] at bound
      subst target
      obtain ⟨part, same, _⟩ := binder_inr occ index _ eq
      rw [same, argDepth_append]; simp; omega
    exact inside positive exit mem source hit
  | enter bound =>
    exact order target _ bound depth many source _ hit
      (inside depth exit (List.mem_append_left _ mem) source hit) free

def exposed : Nat → Mark → Nat
  | _, .var => 0
  | count, .app _ fn arg => max (exposed (count + 1) fn) (exposed 0 arg)
  | count, .lam value _ body => max (if count = 0 then value else 0) (exposed (count - 1) body)

theorem exposedBound (mark : Mark) (addr : Addr) :
    ∀ part, mark.atAddr addr = some part → exposed (supplied addr) part ≤ exposed 0 mark := by
  induction addr with
  | nil => simp [Mark.atAddr, supplied]
  | cons dir addr ih =>
    intro part found
    cases eq : mark.atAddr addr with
    | none => simp [Mark.atAddr, eq] at found
    | some parent =>
      have le := ih parent eq
      cases parent <;> cases dir <;> simp [Mark.atAddr, eq] at found
      all_goals subst part; simp only [supplied, exposed] at le ⊢; omega

theorem weakOfZero {term : Term} {mark : Mark} (zero : exposed 0 mark = 0) : WeakTape term mark := by
  apply weakOfExposed
  intro target occ bound depth many source addr hit positive free
  have le := exposedBound mark source
  unfold Mark.binding
  split
  · rename_i node
    have eq := le _ node
    simp [free, exposed, zero] at eq
    omega
  · exact Nat.zero_le _

namespace TwoResults
open WeakRanks WeakRanks.Direct _root_.LSL.Source.Scott.Examples

def body := Expr.bind bt (bit true) (.casesOnData choose bt [.var 1, .var 1])
def main := Expr.bind ft (.lam bt body) (.app (.var 0) (bit false))
def code := (compile decls [] 15 none main).get (by decide)
def lowSite : Addr := [.arg]
def highSite : Addr := [.fn, .body, .arg]
def root : Addr := .body :: highSite
def literal : Addr := [.arg, .body, .arg]

theorem checked : Checks ⟨slots, [], [], exports slots []⟩ false [] main low := by
  have small : Fits slots [] bt low := .data rfl rfl .nil
  have large : Fits slots [] bt high := .data rfl rfl .nil
  have test : Checks ⟨slots, [], [], exports slots []⟩ true [(high, .loc), (low, .loc)] choose high :=
    .cases (slot := 1) (.var (zone := .loc) rfl (by decide)) rfl rfl large
      (.cons (.var (zone := .loc) rfl (by decide)) (.cons (.var (zone := .loc) rfl (by decide)) .nil))
  exact .bind (ty := ident) (.arr small small)
    (.lam small (.bind large (.con rfl rfl .nil rfl .nil)
      (.cases test rfl rfl small (.cons (.var (zone := .loc) rfl (by decide))
        (.cons (.var (zone := .loc) rfl (by decide)) .nil)))))
    (.app (dom := low) (extra := 0) (.var (zone := .glob) rfl (by decide)) (.con rfl rfl .nil rfl .nil))

theorem admitted : Admits decls [] main bt := by
  refine ⟨slots, low, ?_, .data rfl rfl .nil, checked⟩
  intro layout mem
  simp [slots] at mem
  rcases mem with rfl | rfl <;>
    exact ⟨_, rfl, rfl, by simp, .cons .nil (.cons .nil .nil), by simp [Stored]⟩

open Environment

def marks : Mark :=
  let bitMark := Mark.lam 0 .loc (.lam 0 .loc .var)
  let inner := Mark.app 2 (.app 2 .var .var) .var
  let outer := Mark.app 0 (.app 0 inner .var) .var
  .app 1 (.lam 1 .glob (.app 0 .var bitMark))
    (.lam 0 .loc (.app 2 (.lam 2 .loc outer) bitMark))

theorem ranked : Guarded [] code marks ∧ (marks.binding highSite).1 = rank slots high ∧
    (marks.binding lowSite).1 = rank slots low ∧ WeakTape code marks := by
  refine ⟨?_, rfl, rfl, weakOfZero rfl⟩
  repeat' first
    | apply Guarded.app
    | apply Guarded.lam
    | exact Guarded.var (zone := .loc) rfl (by decide)
    | exact Guarded.var (zone := .glob) rfl (by decide)

theorem noDomainBound {mark : Mark} (large : (mark.binding highSite).1 = rank slots high)
    (small : (mark.binding lowSite).1 = rank slots low) {State : Type}
    (flow : Flow code mark State)
    (tight : (mark.binding highSite).1 ≤ flow.level (flow.ptr (flow.port highSite))) : False := by
  have dataEq : flow.ptr (flow.port highSite) = flow.port literal :=
    (flow.app [.body, .arg] _ _ rfl).2
  have loop : flow.yes (flow.yes (flow.port literal)) = flow.ptr (flow.port literal) := by
    rw [flow.lam literal _ _ rfl, flow.lam (.body :: literal) _ _ rfl]
    exact flow.var (.body :: .body :: literal) literal rfl
  have scrutinee : flow.port (fnAt root 4) = flow.port literal :=
    (flow.var _ highSite rfl).trans dataEq
  have first : flow.ptr (flow.port literal) = flow.port literal := by
    have arg := (flow.app (fnAt root 3) _ _ rfl).2
    exact (congrArg flow.ptr scrutinee.symm).trans (arg.trans ((flow.var _ highSite rfl).trans dataEq))
  have inner : flow.port (fnAt root 2) = flow.port literal := by
    calc
      _ = flow.yes (flow.port (fnAt root 3)) := (flow.app (fnAt root 2) _ _ rfl).1.symm
      _ = flow.yes (flow.yes (flow.port (fnAt root 4))) := congrArg flow.yes (flow.app (fnAt root 3) _ _ rfl).1.symm
      _ = _ := by rw [scrutinee, loop, first]
  have same : flow.port (.arg :: fnAt root 1) = flow.port literal := by
    calc
      _ = flow.ptr (flow.port (fnAt root 2)) := (flow.app (fnAt root 1) _ _ rfl).2.symm
      _ = _ := by rw [inner, first]
  have above := tight
  have below := flow.upper (.arg :: fnAt root 1) lowSite rfl (by decide) ⟨.arg :: root, rfl, by decide⟩
  rw [dataEq, large] at above
  rw [same, small] at below
  exact absurd (Nat.le_trans above below) (by decide)

end TwoResults

namespace Mixed
open WeakRanks WeakRanks.Direct _root_.LSL.Source.Scott.Examples

def branch := Expr.lam bt (.casesOnData (.var 0) bt [bit true, bit false])
def alternative := Expr.app (.casesOnData (.var 0) ft [branch, branch]) (bit true)
def body := Expr.bind bt (bit true) (.casesOnData (.var 0) bt [.var 1,
  .casesOnData (.var 0) bt [.var 1, alternative]])
def main := Expr.bind ft (.lam bt body) (.app (.var 0) (bit false))
def code := (compile decls [] 20 none main).get (by decide)
def table : Table := [⟨0, [], 0, [[], []]⟩, ⟨0, [], 1, [[], []]⟩, ⟨0, [], 2, [[], []]⟩]
abbrev selector := Ranked.data 2
abbrev fn := Ranked.arr high low 0
abbrev context : Context := [(selector, .loc), (low, .loc)]
abbrev scope : Scope := ⟨table, [], [], exports table []⟩

theorem checked : Checks scope false [] main low := by
  have small : Fits table [] bt low := .data rfl rfl .nil
  have large : Fits table [] bt high := .data rfl rfl .nil
  have top : Fits table [] bt selector := .data rfl rfl .nil
  have armOk : Checks scope true (restrict table fn context) branch fn :=
    .lam large (.cases (slot := 1) (.var (zone := .loc) rfl (by decide)) rfl rfl small
      (.cons (.con rfl rfl .nil rfl .nil) (.cons (.con rfl rfl .nil rfl .nil) .nil)))
  have test : Checks scope true context (.var 0) selector := .var (zone := .loc) rfl (by decide)
  have arg : Checks scope true context (.var 1) low := .var (zone := .loc) rfl (by decide)
  have alt : Checks scope true context alternative low :=
    .app (dom := high) (extra := 0) (.cases test rfl rfl (.arr large small)
      (.cons armOk (.cons armOk .nil))) (.con rfl rfl .nil rfl .nil)
  exact .bind (ty := ident) (.arr small small)
    (.lam small (.bind top (.con rfl rfl .nil rfl .nil)
      (.cases test rfl rfl small (.cons arg (.cons (.cases test rfl rfl small
        (.cons arg (.cons alt .nil))) .nil)))))
    (.app (dom := low) (extra := 0) (.var (zone := .glob) rfl (by decide)) (.con rfl rfl .nil rfl .nil))

theorem admitted : Admits decls [] main bt := by
  refine ⟨table, low, ?_, .data rfl rfl .nil, checked⟩
  intro layout mem
  simp [table] at mem
  rcases mem with rfl | rfl | rfl <;>
    exact ⟨_, rfl, rfl, by simp, .cons .nil (.cons .nil .nil), by simp [Stored]⟩

def outer : Addr := [.body, .fn, .body, .arg]
def inner : Addr := .arg :: outer
def selectFn : Addr := .fn :: .arg :: inner
def firstArm (addr : Addr) : Addr := .arg :: .fn :: addr
def useTest (addr : Addr) : Addr := .fn :: .fn :: addr
def selectorSite : Addr := [.fn, .body, .arg]

theorem noFlow {mark : Mark} (small : (mark.binding [.arg]).1 = rank table low)
    (large : (mark.binding (firstArm selectFn)).1 = rank table high)
    {State : Type} (flow : Flow code mark State) : False := by
  have shared : flow.port (useTest outer) = flow.port (useTest selectFn) :=
    (flow.var _ selectorSite rfl).trans (flow.var _ selectorSite rfl).symm
  have equal : flow.port (firstArm outer) = flow.port (firstArm selectFn) :=
    (flow.app (.fn :: outer) _ _ rfl).2.symm.trans
      ((congrArg flow.ptr shared).trans (flow.app (.fn :: selectFn) _ _ rfl).2)
  have upper := flow.upper (firstArm outer) [.arg] rfl (by decide) ⟨firstArm inner, rfl, by decide⟩
  have lower := flow.lower (.fn :: .fn :: .body :: firstArm selectFn) (firstArm selectFn) rfl
  rw [equal, small] at upper
  rw [large] at lower
  exact absurd (Nat.le_trans lower upper) (by decide)

theorem evaluates : Evaluates [] main (.con 0 1 []) := ⟨40, rfl⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem reads : ReadsBack (share code) (.lam (.lam (.var 0))) := by
  exact readback_sound 1000 _ 5 [] Stacks.empty [] _ (by decide +kernel)

end Mixed
end LSL.Source.Scott.TapeFlow
