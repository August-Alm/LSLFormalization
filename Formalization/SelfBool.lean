import Formalization.TapeFlow

namespace LSL.Source.Scott.SelfBool
open Environment EvalPrefix

def Bounded (term : Term) (marks : Mark) (level : Nat) (items : List Item) :=
  ∀ exit ∈ tapeExits items, ∀ addr, binderOf term exit.occ = some addr → (marks.binding addr).1 ≤ level

def Safe (term : Term) (marks : Mark) (state : PState) :=
  ∀ target occ tape, Boundary term state target occ tape → 0 < argDepth target →
    (∃ other, binderOf term other = some target ∧ other ≠ occ) →
    Bounded term marks (marks.binding target).1 tape

inductive Segment (term : Term) (marks : Mark) : PState → PState → Prop where
  | refl {state} : Segment term marks state state
  | step {first next last} : pstep term first = .next next → Safe term marks first →
      Segment term marks next last → Segment term marks first last

section
variable {term : Term} {marks : Mark} {first mid last : PState}

theorem Segment.reach (run : Segment term marks first last) : PReach term first last := by
  induction run with
  | refl => exact .refl
  | step move _ _ ih => exact .head move ih

theorem Segment.join (left : Segment term marks first mid) (right : Segment term marks mid last) :
    Segment term marks first last := by
  induction left with
  | refl => exact right
  | step move safe _ ih => exact .step move safe (ih right)

theorem Segment.exclude (segment : Segment term marks first last) {bad}
    (run : PReach term first bad) (violation : ¬ Safe term marks bad) : PReach term last bad := by
  induction segment with
  | refl => exact run
  | step move safe _ ih =>
    cases run with
    | refl => exact (violation safe).elim
    | head step rest =>
      cases move.symm.trans step
      exact ih rest

theorem weakTape_iff : WeakTape term marks ↔ ∀ state, Queried term state → Safe term marks state := by
  rfl

theorem Segment.up {addr tape log hist}
    (move : pstep term ⟨.up addr, tape, log, hist⟩ = .next mid)
    (rest : Segment term marks mid last) : Segment term marks ⟨.up addr, tape, log, hist⟩ last :=
  .step move (by intro _ _ _ event; cases event) rest

theorem Segment.through {addr tape log hist node} (found : term.sub addr = some node)
    (notVar : ∀ index path, node ≠ .var index path)
    (notReturn : ∀ ann body exit rest, node = .lam ann body → tape ≠ .p exit :: rest)
    (move : pstep term ⟨.down addr, tape, log, hist⟩ = .next mid)
    (rest : Segment term marks mid last) : Segment term marks ⟨.down addr, tape, log, hist⟩ last := by
  refine .step move ?_ rest
  intro _ _ _ event
  cases event with
  | leave use _ => exact (notVar _ _ (Option.some.inj (found.symm.trans use))).elim
  | enter hit =>
    obtain ⟨_, _, lam, _⟩ := binderOf_mem hit
    exact (notReturn _ _ _ _ (Option.some.inj (found.symm.trans lam)) rfl).elim

def Crosses (term : Term) (marks : Mark) (occ target : Addr) (tape : List Item) :=
  Solo term occ ∨ Bounded term marks (marks.binding target).1 tape

theorem Crosses.check {occ target tape} (ok : Crosses term marks occ target tape)
    (hit : binderOf term occ = some target)
    (many : ∃ other, binderOf term other = some target ∧ other ≠ occ) :
    Bounded term marks (marks.binding target).1 tape := by
  rcases ok with single | small
  · obtain ⟨other, bound, ne⟩ := many
    exact (ne (single _ hit other bound)).elim
  · exact small

theorem leave {occ target tape log hist} (hit : binderOf term occ = some target)
    (ok : Crosses term marks occ target tape) : Safe term marks ⟨.down occ, tape, log, hist⟩ := by
  intro _ _ _ event _ many
  cases event with
  | leave _ bound => cases hit.symm.trans bound; exact ok.check hit many
  | enter bound =>
    obtain ⟨_, _, node, _⟩ := binderOf_mem bound
    simp [binderOf, node] at hit

theorem enter {exit : Exit} {target tape log hist} (hit : binderOf term exit.occ = some target)
    (ok : Crosses term marks exit.occ target tape) : Safe term marks ⟨.down target, .p exit :: tape, log, hist⟩ := by
  intro _ _ _ event _ many
  cases event with
  | leave use _ =>
    obtain ⟨_, _, node, _⟩ := binderOf_mem hit
    simp [node] at use
  | enter => exact ok.check hit many

def reply (flag : Bool) (head : Addr) (port : Port) : Port :=
  ⟨(if flag then [] else [.q]) ++ .p ⟨head, []⟩ :: port.tape, port.log, head :: port.hist⟩

structure Self (term : Term) (marks : Mark) (root : Addr) (level : Nat) (flag : Bool) (head : Addr) : Prop where
  solo : Solo term head
  bound : ∃ target, binderOf term head = some target ∧ (marks.binding target).1 ≤ level
  routes : ∀ port : Port, port.log.length = argDepth root → Bounded term marks level port.tape →
    Segment term marks (atPos (.down root) (ask 2 port)) (atPos (.up root) (reply flag head port)) ∧
    ∀ active, (∀ target, binderOf term head = some target → popNewest term target active = some (head, port.hist)) →
      Segment term marks (atPos (.down root) {reply flag head port with hist := active}) (atPos (.up root) (ask 2 port))

def selected (root : Addr) (flag : Bool) := if flag then root else .body :: root
def literal (flag : Bool) := constructor 2 (if flag then 0 else 1) 0

theorem gen {root flag level} (node : term.sub root = some (literal flag))
    (small : (marks.binding (selected root flag)).1 ≤ level) :
    Self term marks root level flag (.body :: .body :: root) := by
  let head := Dir.body :: Dir.body :: root
  have inner : term.sub (.body :: root) = some (.lam .o (.var (if flag then 1 else 0) [])) := by
    rw [sub_cons, node]; cases flag <;> rfl
  have use : term.sub head = some (.var (if flag then 1 else 0) []) := by
    rw [show head = .body :: .body :: root from rfl, sub_cons, inner]; rfl
  have hit : binderOf term head = some (selected root flag) := by
    cases flag <;> simp [binderOf, use, head, selected, binder] at *
  have solo : Solo term head := Solo.affine node (constructor_once 2 _ 0 (by split <;> decide)) hit
    (by cases flag <;> simp [selected])
  refine ⟨solo, ⟨_, hit, small⟩, ?_⟩
  intro port _ _
  let token := Exit.mk head []
  have start := leave (tape := port.tape) (log := port.log) (hist := port.hist) hit
    (marks := marks) (.inl solo)
  have outer : term.sub root = some (.lam .o (.lam .o (.var (if flag then 1 else 0) []))) := by
    cases flag <;> exact node
  constructor
  · refine .through outer (by simp) (by simp [ask, List.replicate_succ])
      (mid := atPos (.down (.body :: root)) (ask 1 port)) (by simp [pstep, atPos, outer, ask, List.replicate_succ]) ?_
    refine .through inner (by simp) (by simp [ask, List.replicate_succ])
      (mid := atPos (.down head) port) (by simp [pstep, atPos, inner, ask, head]) ?_
    cases flag
    · refine .step (next := ⟨.up (.body :: root), .p token :: port.tape, port.log, head :: port.hist⟩)
        ?_ start (.up rfl .refl)
      simp [pstep, atPos, use, head, binder, token] at *
    · refine .step ?_ start .refl
      simp [pstep, atPos, use, head, binder, reply] at *
  · intro active newest
    have pop := newest _ hit
    change popNewest term (selected root flag) active = some (head, port.hist) at pop
    have finish := enter (exit := token) (tape := port.tape) (log := port.log) (hist := active)
      (marks := marks) hit (.inl solo)
    have last : Segment term marks (atPos (.up head) port) (atPos (.up root) (ask 2 port)) :=
      .up rfl (.up rfl .refl)
    cases flag
    · refine .through outer (by simp) (by simp [reply])
        (mid := ⟨.down (.body :: root), .p token :: port.tape, port.log, active⟩)
        (by simp [pstep, outer, reply, token, head]) (.step ?_ finish last)
      simp [selected] at hit pop
      simp [pstep, atPos, inner, token, Exit.occ, Exit.saved, pop, hit]
    · refine .step ?_ finish last
      simp [selected] at hit pop
      change pstep term ⟨.down root, .p token :: port.tape, port.log, active⟩ = _
      simp [pstep, atPos, outer, token, Exit.occ, Exit.saved, pop, hit]

private theorem lookup {site occ index body saved input output active}
    (node : term.sub occ = some (.var index [])) (binding : binder occ index = .inr (.fn :: site))
    (lam : term.sub (.fn :: site) = some (.lam .o body))
    (depth : List.length saved = argDepth occ - argDepth (.fn :: site))
    (small : Bounded term marks (marks.binding (.fn :: site)).1 (Port.tape input))
    (after : Bounded term marks (marks.binding (.fn :: site)).1 (Port.tape output))
    (route : Segment term marks (atPos (.down (.arg :: site)) (argument occ saved input))
      (atPos (.up (.arg :: site)) {argument occ saved output with hist := active}))
    (pop : popNewest term (.fn :: site) active = some (occ, output.hist)) :
    Segment term marks (atPos (.down occ) (under saved input)) (atPos (.up occ) (under saved output)) := by
  have hit : binderOf term occ = some (.fn :: site) := by simp [binderOf, node, binding]
  let ticket := Exit.mk occ saved
  refine .step (next := ⟨.up (.fn :: site), .p ticket :: input.tape, input.log, occ :: input.hist⟩)
    ?_ (leave hit (.inr small)) (.up rfl (route.join ?_))
  · simp at depth
    simp [pstep, atPos, under, node, binding, ← depth, ticket]
  refine .up (mid := ⟨.down (.fn :: site), .p ticket :: output.tape, output.log, active⟩) rfl
    (.step ?_ (enter (exit := ticket) hit (.inr after)) .refl)
  simp [pstep, lam, ticket, Exit.occ, Exit.saved, hit, pop, atPos, under]

theorem Self.capture {site occ index body flag head level}
    (value : Self term marks (.arg :: site) level flag head)
    (node : term.sub occ = some (.var index [])) (binding : binder occ index = .inr (.fn :: site))
    (lam : term.sub (.fn :: site) = some (.lam .o body)) (different : occ ≠ head)
    (ranked : (marks.binding (.fn :: site)).1 = level) : Self term marks occ level flag head := by
  refine ⟨value.solo, value.bound, ?_⟩
  intro port len small
  let depth := argDepth occ - argDepth (.fn :: site)
  let saved := port.log.take depth
  let base := {port with log := port.log.drop depth}
  have splitLog : under saved base = port := by simp [under, base, saved]
  have amount : saved.length = depth := by simp [saved, len, depth]
  have correct : (argument occ saved base).log.length = argDepth (.arg :: site) := by
    have le := (binder_above binding).1
    simp [argument, base, len, depth] at *; omega
  have hit : binderOf term occ = some (.fn :: site) := by simp [binderOf, node, binding]
  obtain ⟨target, bound, low⟩ := value.bound
  have ne : target ≠ .fn :: site := by
    rintro rfl
    exact different (value.solo _ bound _ hit)
  have plain : Bounded term marks (marks.binding (.fn :: site)).1 (ask 2 base).tape := by
    rw [ranked]; exact small
  have tagged : Bounded term marks (marks.binding (.fn :: site)).1 (reply flag head base).tape := by
    rw [ranked]
    intro exit mem addr found
    have choices : exit ∈ tapeExits port.tape ∨ exit = ⟨head, []⟩ := by
      cases flag <;> simpa [reply, tapeExits, base] using mem
    rcases choices with old | rfl
    · exact small _ old _ found
    · change binderOf term head = some addr at found
      cases bound.symm.trans found; exact low
  obtain ⟨forward, backward⟩ := value.routes (argument occ saved base) correct small
  rw [← splitLog]
  constructor
  · refine lookup (input := ask 2 base) (output := reply flag head base)
      (active := head :: occ :: port.hist) node binding lam amount plain tagged forward ?_
    simp [popNewest, bound, ne, hit, reply, base]
  · intro active newest
    refine lookup (input := {reply flag head base with hist := active}) (output := ask 2 base)
      (active := occ :: port.hist) node binding lam amount tagged plain (backward (occ :: active) ?_) ?_
    · intro addr same
      cases bound.symm.trans same
      simp [popNewest, hit, Ne.symm ne, newest _ bound, argument, base, under]
    · simp [popNewest, hit, ask, base]

def test (root : Addr) := Dir.fn :: Dir.fn :: root
def arm (root : Addr) (flag : Bool) := if flag then Dir.arg :: Dir.fn :: root else Dir.arg :: root
def inside (head : Addr) (port : Port) : Port := ⟨port.tape, ⟨head, []⟩ :: port.log, head :: port.hist⟩

structure Motive (term : Term) (marks : Mark) (table : Table) where
  ty : Bool → Ranked
  accepts : Bool → List Item → Prop
  sound : ∀ flag tape, accepts flag tape → Bounded term marks (rank table (ty flag)) tape

def ranked (term : Term) (marks : Mark) (table : Table) (ty : Bool → Ranked) : Motive term marks table :=
  ⟨ty, fun flag => Bounded term marks (rank table (ty flag)), fun _ _ ok => ok⟩

structure Opened (term : Term) (marks : Mark) (root : Addr) (flag : Bool) (head : Addr) (port : Port) : Prop where
  forward : Segment term marks (atPos (.down root) port) (atPos (.down (arm root flag)) (inside head port))
  backward : ∀ active, (∀ target, binderOf term head = some target → popNewest term target active = some (head, port.hist)) →
    Segment term marks (atPos (.up (arm root flag)) {inside head port with hist := active}) (atPos (.up root) port)

theorem Self.inst {root flag head level scrutinee left right table}
    (value : Self term marks (test root) level flag head)
    (node : term.sub root = some (.app (.app scrutinee left) right))
    (motive : Motive term marks table) (fits : ∀ tag, rank table (motive.ty tag) ≤ level)
    (port : Port) (len : port.log.length = argDepth root) (valid : motive.accepts flag port.tape) :
    Opened term marks root flag head port := by
  have inner : term.sub (.fn :: root) = some (.app scrutinee left) := by rw [sub_cons, node]; rfl
  have small : Bounded term marks level port.tape := fun exit mem addr hit =>
    Nat.le_trans (motive.sound _ _ valid exit mem addr hit) (fits flag)
  obtain ⟨start, finish⟩ := value.routes port (by simpa [test] using len) small
  constructor
  · refine .through node (by simp) (by simp) (mid := atPos (.down (.fn :: root)) (ask 1 port))
      (by simp [pstep, atPos, node, ask]) ?_
    refine .through inner (by simp) (by simp) (mid := atPos (.down (test root)) (ask 2 port))
      (by simp [pstep, atPos, inner, ask, test, List.replicate_succ]) (start.join ?_)
    cases flag
    · exact .up rfl (.up rfl .refl)
    · exact .up rfl .refl
  · intro active pop
    have endPath : Segment term marks (atPos (.up (test root)) (ask 2 port)) (atPos (.up root) port) :=
      .up rfl (.up rfl .refl)
    have back := (finish active pop).join endPath
    cases flag
    · refine .up (mid := ⟨.down (.fn :: root), .p ⟨head, []⟩ :: port.tape, port.log, active⟩) rfl ?_
      exact .through inner (by simp) (by simp) (by simp [pstep, inner, atPos, test, reply]) back
    · exact .up rfl back

structure Realizes (term : Term) (marks : Mark) (root : Addr) (input output : Port)
    (Result : Type) (spec : Result → Prop) where
  result : Result
  valid : spec result
  run : Segment term marks (atPos (.down root) input) (atPos (.up root) output)

def Self.elim {root flag head level scrutinee left right table}
    (value : Self term marks (test root) level flag head)
    (node : term.sub root = some (.app (.app scrutinee left) right))
    (motive : Motive term marks table) (fits : ∀ tag, rank table (motive.ty tag) ≤ level)
    (input output : Bool → Port)
    (depthIn : ∀ tag, (input tag).log.length = argDepth root)
    (depthOut : ∀ tag, (output tag).log.length = argDepth root)
    (pre : ∀ tag, motive.accepts tag (input tag).tape)
    (post : ∀ tag, motive.accepts tag (output tag).tape)
    (Result : Bool → Type) (spec : ∀ tag, Result tag → Prop)
    (handlers : ∀ tag, Realizes term marks (arm root tag) (inside head (input tag))
      (inside head (output tag)) (Result tag) (spec tag)) :
    Realizes term marks root (input flag) (output flag) (Result flag) (spec flag) := by
  let chosen := handlers flag
  have front := value.inst node motive fits _ (depthIn flag) (pre flag)
  have back := value.inst node motive fits _ (depthOut flag) (post flag)
  exact ⟨chosen.result, chosen.valid, front.forward.join (chosen.run.join
    (back.backward (head :: (output flag).hist) (fun _ hit => by simp [popNewest, hit])))⟩

private theorem popPair {head other active hist} (solo : Solo term head)
    (pop : ∀ target, binderOf term other = some target → popNewest term target active = some (other, hist)) :
    ∃ middle, (∀ target, binderOf term other = some target →
        popNewest term target (head :: active) = some (other, middle)) ∧
      ∀ target, binderOf term head = some target → popNewest term target middle = some (head, hist) := by
  by_cases eq : other = head
  · subst other
    exact ⟨active, fun target hit => by simp [popNewest, hit], pop⟩
  refine ⟨head :: hist, ?_, fun target hit => by simp [popNewest, hit]⟩
  intro target hit
  have ne : binderOf term head ≠ some target := fun same => eq (solo _ same _ hit)
  simp [popNewest, ne, pop _ hit]

theorem Self.select {root flag head level scrutinee left right result output next}
    (value : Self term marks (test root) level flag head)
    (node : term.sub root = some (.app (.app scrutinee left) right))
    (branch : Self term marks (arm root flag) result output next)
    (limit : result ≤ level) : Self term marks root result output next := by
  refine ⟨branch.solo, branch.bound, ?_⟩
  intro port len small
  let motive := ranked term marks [] (fun _ => .base result)
  have openAt (ctx : Port) (depth : ctx.log.length = argDepth root)
      (ok : Bounded term marks result ctx.tape) := value.inst node motive (fun _ => limit) ctx depth ok
  have plain := openAt (ask 2 port) len small
  have tagged : Bounded term marks result (reply output next port).tape := by
    intro exit mem addr hit
    have cases' : exit ∈ tapeExits port.tape ∨ exit = ⟨next, []⟩ := by
      cases output <;> simpa [reply, tapeExits] using mem
    rcases cases' with old | rfl
    · exact small _ old _ hit
    · obtain ⟨_, bound, le⟩ := branch.bound
      change binderOf term next = some addr at hit
      cases bound.symm.trans hit; exact le
  have depth : (inside head port).log.length = argDepth (arm root flag) := by
    cases flag <;> simp [inside, len, arm]
  constructor
  · have entered := (branch.routes (inside head port) depth small).1
    refine plain.forward.join (entered.join ((openAt (reply output next port) len tagged).backward
      (next :: head :: port.hist) ?_))
    intro target hit
    by_cases same : binderOf term next = some target
    · have eq := value.solo _ hit _ same
      subst next; simp [popNewest, hit, reply]
    · simp [popNewest, same, hit, reply]
  · intro active pop
    obtain ⟨middle, firstPop, secondPop⟩ := popPair value.solo pop
    have entered := (openAt {reply output next port with hist := active} len tagged).forward
    have back := (branch.routes {inside head port with hist := middle} depth small).2
      (head :: active) firstPop
    exact entered.join (back.join (plain.backward middle secondPop))

theorem source {root flag head scrutinee left right scope mode ctx expr ann branches family result}
    (value : ∀ slot, Checks scope mode ctx expr (.data slot) →
      Self term marks (test root) (rank scope.table (.data slot)) flag head)
    (node : term.sub root = some (.app (.app scrutinee left) right))
    (checked : Checks scope mode ctx (.casesOnData expr ann branches family) result)
    (port : Port) (len : port.log.length = argDepth root)
    (valid : Bounded term marks (rank scope.table result) port.tape) :
    Opened term marks root flag head port := by
  cases checked with
  | cases testOk _ _ _ _ limit =>
    exact (value _ testOk).inst node (ranked term marks scope.table (fun _ => result))
      (fun _ => limit) port len valid

end

namespace Mixed
open TapeFlow.Mixed
open WeakRanks.Direct (low)

def bitMark := Mark.lam 0 .loc (.lam 0 .loc .var)
def branchMark := Mark.lam 1 .loc (.app 0 (.app 0 .var bitMark) bitMark)
def marks : Mark :=
  let alternate := Mark.app 1 (.app 2 (.app 2 .var branchMark) branchMark) bitMark
  let second := Mark.app 0 (.app 0 .var .var) alternate
  let first := Mark.app 0 (.app 0 .var .var) second
  .app 1 (.lam 1 .glob (.app 0 .var bitMark)) (.lam 0 .loc (.app 2 (.lam 2 .loc first) bitMark))

def site : Addr := [.body, .arg]
def head : Addr := [.body, .body, .arg, .body, .arg]
def ticket := Exit.mk (.fn :: .fn :: .body :: firstArm selectFn) []

theorem faithful : Guarded [] code marks ∧ ∀ (State : Type), ¬ Nonempty (TapeFlow.Flow code marks State) := by
  refine ⟨?_, fun _ flow => ?_⟩
  · repeat' first
      | apply Guarded.app
      | apply Guarded.lam
      | exact Guarded.var (zone := .loc) rfl (by decide)
      | exact Guarded.var (zone := .glob) rfl (by decide)
  · obtain ⟨flow⟩ := flow
    exact noFlow (mark := marks) rfl rfl flow

theorem shared : Self code marks (test outer) (rank table selector) true head ∧
    Self code marks (test selectFn) (rank table selector) true head := by
  have value : Self code marks (.arg :: site) (rank table selector) true head := gen rfl (by decide)
  exact ⟨value.capture (index := 0) rfl rfl rfl (by decide) rfl,
    value.capture (index := 0) rfl rfl rfl (by decide) rfl⟩

theorem twoUses (first second : Port) (firstLen : first.log.length = argDepth outer)
    (secondLen : second.log.length = argDepth selectFn)
    (small : Bounded code marks (rank table low) first.tape)
    (large : Bounded code marks (rank table fn) second.tape) :
    Opened code marks outer true head first ∧ Opened code marks selectFn true head second := by
  exact ⟨shared.1.inst rfl (ranked code marks table (fun _ => low))
      (fun _ => show rank table low ≤ rank table selector by decide) first firstLen small,
    shared.2.inst rfl (ranked code marks table (fun _ => fn))
      (fun _ => show rank table fn ≤ rank table selector by decide) second secondLen large⟩

theorem separated : Bounded code marks (rank table fn) [.p ticket] ∧
    ¬ Bounded code marks (rank table low) [.p ticket] := by
  have hit : binderOf code ticket.occ = some (firstArm selectFn) := rfl
  constructor
  · intro exit mem addr bound
    simp [tapeExits] at mem
    subst exit
    cases hit.symm.trans bound
    decide
  · intro small
    exact absurd (small ticket (by simp [tapeExits]) _ hit) (by decide)

end Mixed

namespace Repeated
open TapeFlow.TwoResults Environment

def nested := fnAt root 2
def head : Addr := .body :: .body :: TapeFlow.TwoResults.literal

theorem sameTicket : Self code marks nested 2 true head := by
  have shared : Self code marks TapeFlow.TwoResults.literal 2 true head := gen rfl (by decide)
  have testValue : Self code marks (test nested) 2 true head :=
    shared.capture (site := [.body, .arg]) (index := 0) rfl rfl rfl (by decide) rfl
  have branch : Self code marks (arm nested true) 2 true head :=
    shared.capture (site := [.body, .arg]) (index := 0) rfl rfl rfl (by decide) rfl
  exact testValue.select rfl branch (Nat.le_refl 2)

end Repeated
end LSL.Source.Scott.SelfBool
