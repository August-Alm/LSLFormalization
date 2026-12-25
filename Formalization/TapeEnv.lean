import Formalization.TapePath
import Formalization.Recursive

namespace LSL.Source.Scott.TapeEnv

open TapePath.Calls

def down (addr : Addr) (log : List Exit) (items : List Item := []) : QState := ⟨.down addr, items, log⟩
def up (addr : Addr) (log : List Exit) (items : List Item := []) : QState := ⟨.up addr, items, log⟩

def flip (state : QState) : QState :=
  match state.pos with
  | .down addr => up addr state.log state.tape
  | .up addr => down addr state.log state.tape

def pad (state : QState) (tail : List Item) : QState := {state with tape := state.tape ++ tail}

variable {term : Term} {mark : Mark} {level lower : Nat} {first mid last : QState}

def Good (term : Term) (mark : Mark) (level : Nat) (state : QState) :=
  ∀ actual : PState, actual.forget = state → Floor term mark level actual

abbrev Small := SelfBool.Bounded

def Clean (term : Term) (mark : Mark) (state : QState) :=
  ∀ actual : PState, actual.forget = state → SelfBool.Safe term mark actual

private theorem appendSmall {left right} (one : Small term mark level left) (two : Small term mark level right) :
    Small term mark level (left ++ right) := by
  intro ticket mem
  rw [tapeExits_append, List.mem_append] at mem
  exact mem.elim (two ticket) (one ticket)

theorem raise {items} (ok : Small term mark lower items) (le : lower ≤ level) : Small term mark level items :=
  fun ticket mem addr hit => Nat.le_trans (ok ticket mem addr hit) le

structure Step (term : Term) (mark : Mark) (level : Nat) (first last : QState) : Prop where
  move : qstep term first = .next last
  good : Good term mark level first

inductive Route (term : Term) (mark : Mark) (level : Nat) : QState → QState → Prop where
  | refl {state} : Route term mark level state state
  | edge {start finish} : (∀ tail, Step term mark level (pad start tail) (pad finish tail) ∧
        (Small term mark level tail → Clean term mark (pad start tail))) →
      (∀ tail, Step term mark level (pad (flip finish) tail) (pad (flip start) tail) ∧
        (Small term mark level tail → Clean term mark (pad (flip finish) tail))) →
      Route term mark level start finish
  | join {start middle finish} : Route term mark level start middle → Route term mark level middle finish →
      Route term mark level start finish

@[simp] theorem twice (state : QState) : flip (flip state) = state := by
  obtain ⟨pos, _, _⟩ := state; cases pos <;> rfl

@[simp] theorem flipPad (state : QState) (tail) : flip (pad state tail) = pad (flip state) tail := by
  obtain ⟨pos, _, _⟩ := state; cases pos <;> rfl

theorem Route.reverse (route : Route term mark level first last) : Route term mark level (flip last) (flip first) := by
  induction route with
  | refl => exact .refl
  | edge go back => exact .edge back (by simpa using go)
  | join _ _ left right => exact right.join left

theorem Route.extend (route : Route term mark level first last) (tail) (small : Small term mark level tail) :
    Route term mark level (pad first tail) (pad last tail) := by
  induction route with
  | refl => exact .refl
  | edge go back =>
    apply Route.edge
    · intro more
      obtain ⟨step, safe⟩ := go (tail ++ more)
      exact ⟨by simpa [pad] using step, fun ok => by simpa [pad] using safe (appendSmall small ok)⟩
    · intro more
      rw [flipPad, flipPad]
      obtain ⟨step, safe⟩ := back (tail ++ more)
      exact ⟨by simpa [pad] using step, fun ok => by simpa [pad] using safe (appendSmall small ok)⟩
  | join _ _ left right => exact left.join right

theorem Step.weaken (step : Step term mark level first last) (le : lower ≤ level) :
    Step term mark lower first last :=
  ⟨step.move, fun actual eq target occ items event depth many =>
    Nat.le_trans le (step.good actual eq target occ items event depth many)⟩

theorem Route.lowerTo (route : Route term mark level first last) (le : lower ≤ level) :
    Route term mark lower first last := by
  induction route with
  | refl => exact .refl
  | edge go back =>
    exact .edge (fun tail => ⟨(go tail).1.weaken le, fun ok => (go tail).2 (raise ok le)⟩)
      (fun tail => ⟨(back tail).1.weaken le, fun ok => (back tail).2 (raise ok le)⟩)
  | join _ _ left right => exact left.join right

def Protected (term : Term) (mark : Mark) (level : Nat) (state : QState) :=
  ∀ actual : PState, actual.forget = state → Secure term mark level actual

theorem Route.protect (route : Route term mark level first last) :
    Protected term mark level last → Protected term mark level first := by
  induction route with
  | refl => exact id
  | join _ _ left right => exact fun ok => left (right ok)
  | @edge start finish go _ =>
    intro ok actual eq final run
    have step : Step term mark level start finish := by simpa [pad] using (go []).1
    cases run with
    | refl => exact step.good _ eq
    | head move rest =>
      have same := pstep_forget term actual
      rw [move, eq, step.move] at same
      exact ok _ same _ rest

private theorem upward {addr log tape} : Good term mark level (up addr log tape) := by
  rintro ⟨_, _, _, _⟩ eq; cases eq; intro _ _ _ event; cases event

private theorem plain {addr log tape code} (node : term.sub addr = some code)
    (noVar : ∀ index labels, code ≠ .var index labels)
    (noEnter : ∀ ann body, code = .lam ann body → ∀ ticket rest, tape ≠ .p ticket :: rest) :
    Good term mark level (down addr log tape) := by
  rintro ⟨pos, items, saved, hist⟩ eq
  obtain ⟨rfl, ht, rfl⟩ := QState.mk.inj eq.symm
  intro _ _ _ event
  cases event with
  | leave found _ => exact False.elim (noVar _ _ (Option.some.inj (node.symm.trans found)))
  | enter hit =>
    obtain ⟨_, _, found, _⟩ := binderOf_mem hit
    exact False.elim (noEnter _ _ (Option.some.inj (node.symm.trans found)) _ _ ht)

private theorem vacuous (ok : ∀ n, Good term mark n first) : Clean term mark first := by
  intro actual eq target occ items event depth many
  exact False.elim (Nat.not_succ_le_self _ (ok ((mark.binding target).1 + 1) actual eq _ _ _ event depth many))

theorem descend {site fn arg log} (node : term.sub site = some (.app fn arg)) :
    Route term mark level (down site log) (down (.fn :: site) log [.q]) := by
  exact .edge (fun _ => ⟨⟨by simp [qstep, pad, down, node], plain node (by simp) (by simp)⟩,
    fun _ => vacuous (fun _ => plain node (by simp) (by simp))⟩) (fun _ => ⟨⟨rfl, upward⟩, fun _ => vacuous (fun _ => upward)⟩)

theorem enter {source ann body log} (node : term.sub source = some (.lam ann body)) :
    Route term mark level (down source log [.q]) (down (.body :: source) log) := by
  exact .edge (fun _ => ⟨⟨by simp [qstep, pad, down, node], plain node (by simp) (by simp [down])⟩,
    fun _ => vacuous (fun _ => plain node (by simp) (by simp [down]))⟩) (fun _ => ⟨⟨rfl, upward⟩, fun _ => vacuous (fun _ => upward)⟩)

theorem redirect {site log ticket} : Route term mark level (up (.fn :: site) log [.p ticket])
    (down (.arg :: site) (ticket :: log)) := .edge (fun _ => ⟨⟨rfl, upward⟩, fun _ => vacuous (fun _ => upward)⟩)
      (fun _ => ⟨⟨rfl, upward⟩, fun _ => vacuous (fun _ => upward)⟩)

variable {site source occ : Addr} {caller captured saved : List Exit}

def Allowed (term : Term) (mark : Mark) (level : Nat) (source occ : Addr) :=
  0 < argDepth source → (∃ other, binderOf term other = some source ∧ other ≠ occ) →
    level ≤ (mark.binding source).1

theorem jump {index labels} (node : term.sub occ = some (.var index labels))
    (binding : binder occ index = .inr source) (len : saved.length = argDepth occ - argDepth source)
    (ok : Allowed term mark level source occ) :
    Route term mark level (down occ (saved ++ captured)) (up source captured [.p ⟨occ, saved⟩]) := by
  have hit : binderOf term occ = some source := by simp [binderOf, node, binding]
  obtain ⟨_, _, lam, _⟩ := binderOf_mem hit
  apply Route.edge
  · intro tail
    refine ⟨⟨by simp [qstep, pad, down, up, node, binding, ← len], ?_⟩, ?_⟩
    rotate_left
    ·
      rintro small ⟨pos, items, log, hist⟩ eq
      simp [PState.forget, pad, down] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      intro target other rest event depth many
      cases event with
      | leave _ bound => cases hit.symm.trans bound; exact raise small (ok depth many)
      | enter bound =>
        obtain ⟨_, _, bad, _⟩ := binderOf_mem bound
        simp [node] at bad
    rintro ⟨pos, items, log, hist⟩ eq
    simp [PState.forget, pad, down] at eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    intro target other rest event
    cases event with
    | leave _ bound => cases hit.symm.trans bound; exact ok
    | enter bound =>
      obtain ⟨_, _, bad, _⟩ := binderOf_mem bound
      simp [node] at bad
  · intro tail
    refine ⟨⟨by simp [qstep, pad, flip, down, up, Exit.occ, Exit.saved, hit, lam], ?_⟩, ?_⟩
    rotate_left
    ·
      rintro small ⟨pos, items, log, hist⟩ eq
      simp [PState.forget, pad, flip, up, down] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      intro target other rest event depth many
      cases event with
      | leave use _ => simp [lam] at use
      | enter => exact raise small (ok depth many)
    rintro ⟨pos, items, log, hist⟩ eq
    simp [PState.forget, pad, flip, up, down] at eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    intro target other rest event
    cases event with
    | leave use _ => simp [lam] at use
    | enter => exact ok

structure Call (term : Term) (mark : Mark) (level : Nat) (site source : Addr)
    (caller captured : List Exit) : Prop where
  lambda : ∃ ann body, term.sub source = some (.lam ann body)
  route : Route term mark level (down (.fn :: site) caller) (down source captured)

theorem Call.invoke {fn arg ann body} (call : Call term mark level site source caller captured)
    (node : term.sub site = some (.app fn arg)) (lam : term.sub source = some (.lam ann body)) :
    Route term mark level (down site caller) (down (.body :: source) captured) :=
  (descend node).join ((call.route.extend [.q] (by simp [Small, SelfBool.Bounded, tapeExits])).join (enter lam))

theorem Call.fetch {index labels} (call : Call term mark level site source caller captured)
    (node : term.sub occ = some (.var index labels)) (binding : binder occ index = .inr source)
    (len : saved.length = argDepth occ - argDepth source)
    (ok : Allowed term mark lower source occ) (le : lower ≤ level) (bound : (mark.binding source).1 ≤ level) :
    Route term mark lower (down occ (saved ++ captured)) (down (.arg :: site) (⟨occ, saved⟩ :: caller)) := by
  have small : Small term mark level [.p ⟨occ, saved⟩] := by
    intro ticket mem addr hit
    simp [tapeExits] at mem; subst ticket
    simp [Exit.occ, binderOf, node, binding] at hit; subst addr; exact bound
  have back := (call.route.reverse.extend [.p ⟨occ, saved⟩] small).lowerTo le
  exact (jump node binding len ok).join (back.join redirect)

private theorem terminal (stop : qstep term first = .stuck) (good : Good term mark level first) :
    Protected term mark level first := by
  intro actual eq last run
  cases run with
  | refl => exact good _ eq
  | head move =>
    have same := pstep_forget term actual
    simp [move, eq, stop, Matches] at same

theorem Call.both (call : Call term mark level site source caller captured) :
    Protected term mark level (down (.fn :: site) caller) ∧ Protected term mark level (up source captured) := by
  obtain ⟨_, _, lam⟩ := call.lambda
  constructor
  · exact call.route.protect (terminal (by simp [qstep, down, lam]) (plain lam (by simp) (by simp)))
  · exact call.route.reverse.protect (terminal rfl upward)

def questions : List Item := [.q, .q]
def reply (flag : Bool) (ticket : Exit) : List Item := if flag then [.p ticket] else [.q, .p ticket]

variable {table : Table} {root : Addr} {log : List Exit} {ty dom cod : Ranked} {extra : Nat}

def Real (term : Term) (mark : Mark) (table : Table) : Ranked → Addr → List Exit → Prop
  | .arr input output cost, addr, env =>
    ∃ target captured body, term.sub target = some (.lam .o body) ∧
      (mark.binding target).1 = rank table input ∧
      Route term mark (rank table (.arr input output cost)) (down addr env) (down target captured) ∧
      ∀ site caller, Call term mark (rank table (.arr input output cost)) site target caller captured →
        (∀ ticket, Real term mark table input (.arg :: site) (ticket :: caller)) →
        Real term mark table output (.body :: target) captured
  | ty, addr, env => ∃ flag ticket, Small term mark 0 [.p ticket] ∧
      Route term mark (rank table ty) (down addr env questions) (up addr env (reply flag ticket))

theorem Real.prepend {addr env} (value : Real term mark table ty addr env)
    (path : Route term mark (rank table ty) (down root log) (down addr env)) :
    Real term mark table ty root log := by
  cases ty with
  | arr =>
    obtain ⟨_, _, _, node, bound, route, body⟩ := value
    exact ⟨_, _, _, node, bound, path.join route, body⟩
  | base | data =>
    obtain ⟨flag, ticket, small, route⟩ := value
    have low : Small term mark 0 (reply flag ticket) := by cases flag <;> exact small
    exact ⟨flag, ticket, small, (path.extend questions (by simp [Small, SelfBool.Bounded, questions, tapeExits])).join
      (route.join (path.reverse.extend _ (raise low (Nat.zero_le _))))⟩

theorem applyReal {fn arg} (node : term.sub site = some (.app fn arg))
    (function : Real term mark table (.arr dom cod extra) (.fn :: site) caller)
    (argument : ∀ ticket, Real term mark table dom (.arg :: site) (ticket :: caller)) :
    Real term mark table cod site caller := by
  obtain ⟨target, env, body, lam, _, path, result⟩ := function
  have call : Call term mark (rank table (.arr dom cod extra)) site target caller env := ⟨⟨_, _, lam⟩, path⟩
  exact (result site caller call argument).prepend ((call.invoke node lam).lowerTo (by rw [rank]; omega))

def Binding (term : Term) (mark : Mark) (table : Table) (ty : Ranked) (source : Addr) (log : List Exit) :=
  ∀ occ index saved, term.sub occ = some (.var index []) → binder occ index = .inr source →
    List.length saved = argDepth occ - argDepth source → Real term mark table ty occ (saved ++ log)

theorem lookup (call : Call term mark level site source caller captured)
    (domain : (mark.binding source).1 = rank table dom) (le : rank table dom ≤ level)
    (argument : ∀ ticket, Real term mark table dom (.arg :: site) (ticket :: caller)) :
    Binding term mark table dom source captured := by
  intro addr index prefixLog node binding len
  exact (argument ⟨addr, prefixLog⟩).prepend
    (call.fetch node binding len (fun _ _ => Nat.le_of_eq domain.symm) le (by rw [domain]; exact le))

def Env (term : Term) (mark : Mark) (table : Table) (ctx : Context) (root : Addr) (log : List Exit) :=
  ∀ (index : Nat) ty zone, ctx[index]? = some (ty, zone) → ∃ source saved captured,
    binder root index = .inr source ∧ log = saved ++ captured ∧
    List.length saved = argDepth root - argDepth source ∧ Binding term mark table ty source captured

variable {ctx : Context}

theorem Env.fn (env : Env term mark table ctx root log) : Env term mark table ctx (.fn :: root) log :=
  fun index => env index

theorem Env.arg (env : Env term mark table ctx root log) (ticket) :
    Env term mark table ctx (.arg :: root) (ticket :: log) := by
  intro index ty zone found
  obtain ⟨target, saved, captured, hit, rfl, len, binding⟩ := env index ty zone found
  have le := (binder_above hit).1
  exact ⟨target, ticket :: saved, captured, hit, rfl, by simp [argDepth] at le len ⊢; omega, binding⟩

theorem Env.body (env : Env term mark table ctx root log) (binding : Binding term mark table dom root log)
    (zone) : Env term mark table ((dom, zone) :: ctx) (.body :: root) log := by
  intro index ty visibility found
  cases index with
  | zero => simp at found; obtain ⟨rfl, rfl⟩ := found; exact ⟨_, [], _, rfl, rfl, by simp [argDepth], binding⟩
  | succ index => exact env index ty visibility found

theorem Env.limit (env : Env term mark table ctx root log) (bound) :
    Env term mark table (restrict table bound ctx) root log := by
  intro index ty zone found
  simp only [restrict, List.getElem?_map] at found
  cases eq : ctx[index]? with
  | none => simp [eq] at found
  | some pair =>
    obtain ⟨kind, visibility⟩ := pair
    simp [eq] at found
    have old := env index _ _ eq
    split at found <;> simp only [Prod.mk.injEq] at found <;> rw [← found.1] <;> exact old

theorem literal {slot flag} (node : term.sub root = some (SelfBool.literal flag))
    (small : (mark.binding (SelfBool.selected root flag)).1 ≤ 0) :
    Real term mark table (.data slot) root log := by
  let head := Dir.body :: Dir.body :: root
  let target := SelfBool.selected root flag
  have solo := (SelfBool.gen node small).solo
  have inner : term.sub (.body :: root) = some (.lam .o (.var (if flag then 1 else 0) [])) := by
    rw [sub_cons, node]; cases flag <;> rfl
  have outer : term.sub root = some (.lam .o (.lam .o (.var (if flag then 1 else 0) []))) := by
    rw [node]; cases flag <;> rfl
  have use : term.sub head = some (.var (if flag then 1 else 0) []) := by
    unfold head; rw [sub_cons, inner]; rfl
  have bound : binder head (if flag then 1 else 0) = .inr target := by cases flag <;> rfl
  have hit : binderOf term head = some target := by simp [binderOf, use, bound]
  refine ⟨flag, ⟨head, []⟩, ?_, ?_⟩
  · intro ticket mem addr found
    simp [tapeExits] at mem; subst ticket
    change binderOf term head = some addr at found
    cases hit.symm.trans found; exact small
  · have pop := jump (saved := []) (captured := log) (mark := mark) (level := rank table (.data slot)) use bound
      (by cases flag <;> simp [head, target, SelfBool.selected, argDepth])
      (fun _ ⟨_, other, ne⟩ => False.elim (ne (solo _ hit _ other)))
    have walk := ((enter (log := log) (mark := mark) (level := rank table (.data slot)) outer).extend [.q]
      (by simp [Small, SelfBool.Bounded, tapeExits])).join ((enter inner).join pop)
    cases flag with
    | true => exact walk
    | false => exact walk.join ((enter outer).reverse.extend [.p ⟨head, []⟩] (by
        intro ticket mem addr found
        simp [tapeExits] at mem; subst ticket
        change binderOf term head = some addr at found
        cases hit.symm.trans found; exact Nat.le_trans small (Nat.zero_le _)))

theorem select {slot test left right} (node : term.sub root = some (.app (.app test left) right))
    (value : Real term mark table (.data slot) (.fn :: .fn :: root) log)
    (le : rank table ty ≤ rank table (.data slot))
    (yes : ∀ ticket, Real term mark table ty (.arg :: .fn :: root) (ticket :: log))
    (no : ∀ ticket, Real term mark table ty (.arg :: root) (ticket :: log)) : Real term mark table ty root log := by
  have inner : term.sub (.fn :: root) = some (.app test left) := by rw [sub_cons, node]; rfl
  obtain ⟨flag, ticket, small, route⟩ := value
  have start := (descend (mark := mark) (level := rank table ty) (log := log) node).join
    (((descend inner).extend [.q] (by simp [Small, SelfBool.Bounded, tapeExits])).join (route.lowerTo le))
  cases flag with
  | true => exact (yes ticket).prepend (start.join redirect)
  | false => exact (no ticket).prepend (start.join ((descend inner).reverse.extend [.p ticket]
      (raise small (Nat.zero_le _)) |>.join redirect))

inductive RankedCode (table : Table) : Context → Term → Ranked → Mark → Prop where
  | imported {ctx code ty decoration} : RankedCode table [] code ty decoration →
      RankedCode table ctx code ty decoration
  | var {ctx : Context} {index : Nat} {ty zone} : ctx[index]? = some (ty, zone) → zone ≠ .hid →
      RankedCode table ctx (.var index []) ty .var
  | lam {ctx body dom zone cod child extra} : RankedCode table ((dom, zone) :: ctx) body cod child →
      RankedCode table ctx (.lam .o body) (.arr dom cod extra) (.lam (rank table dom) zone child)
  | app {ctx fn arg dom cod extra left right} : RankedCode table ctx fn (.arr dom cod extra) left →
      RankedCode table (restrict table dom ctx) arg dom right →
      RankedCode table ctx (.app fn arg) cod (.app (rank table dom) left right)
  | bit {ctx slot flag} : RankedCode table ctx (SelfBool.literal flag) (.data slot)
      (.lam 0 .loc (.lam 0 .loc .var))
  | choose {ctx test slot ty left right selector first second} : RankedCode table ctx test (.data slot) selector →
      RankedCode table (restrict table ty ctx) left ty first → RankedCode table (restrict table ty ctx) right ty second →
      rank table ty ≤ rank table (.data slot) → RankedCode table ctx (.app (.app test left) right) ty
        (.app (rank table ty) (.app (rank table ty) selector first) second)

def Models (table : Table) (ctx : Context) (code : Term) (ty : Ranked) :=
  ∃ decoration, RankedCode table ctx code ty decoration ∧ Guarded (guards table ctx) code decoration ∧
    ∀ (term : Term) (mark : Mark) root log, term.sub root = some code → mark.atAddr root = some decoration →
      Env term mark table ctx root log → Real term mark table ty root log

namespace Models
variable {fn arg body : Term} {zone : Zone}

theorem var {index : Nat} (found : ctx[index]? = some (ty, zone)) (visible : zone ≠ .hid) :
    Models table ctx (.var index []) ty := by
  refine ⟨.var, .var found visible, .var (r := rank table ty) (zone := zone) (by simp [guards, found]) visible, ?_⟩
  intro term mark addr log node _ env
  obtain ⟨source, saved, captured, hit, rfl, len, binding⟩ := env index _ _ found
  exact binding addr index saved node hit len

theorem lam (value : Models table ((dom, zone) :: ctx) body cod) :
    Models table ctx (.lam .o body) (.arr dom cod extra) := by
  obtain ⟨child, ranked, guarded, model⟩ := value
  refine ⟨.lam (rank table dom) zone child, .lam ranked, .lam guarded, ?_⟩
  intro term mark addr log node marked env
  have domain : (mark.binding addr).1 = rank table dom := by simp [Mark.binding, marked]
  refine ⟨addr, log, body, node, domain, .refl, ?_⟩
  intro site caller call argument
  exact model term mark (.body :: addr) log (by rw [sub_cons, node]; rfl) (by simp [Mark.atAddr, marked])
    (env.body (lookup call domain (by rw [rank]; omega) argument) zone)

theorem app (function : Models table ctx fn (.arr dom cod extra))
    (argument : Models table (restrict table dom ctx) arg dom) : Models table ctx (.app fn arg) cod := by
  obtain ⟨left, rankedLeft, guardLeft, modelLeft⟩ := function
  obtain ⟨right, rankedRight, guardRight, modelRight⟩ := argument
  rw [guards_restrict] at guardRight
  refine ⟨.app (rank table dom) left right, .app rankedLeft rankedRight, .app guardLeft guardRight, ?_⟩
  intro term mark addr log node marked env
  apply applyReal node (modelLeft term mark _ _ (by rw [sub_cons, node]; rfl)
    (by simp [Mark.atAddr, marked]) env.fn)
  intro ticket
  exact modelRight term mark _ _ (by rw [sub_cons, node]; rfl) (by simp [Mark.atAddr, marked])
    ((env.limit dom).arg ticket)

theorem bit (flag : Bool) (slot : Nat) : Models table ctx (SelfBool.literal flag) (.data slot) := by
  refine ⟨.lam 0 .loc (.lam 0 .loc .var), .bit, ?_, ?_⟩
  · cases flag <;> exact .lam (.lam (.var (r := 0) (zone := .loc) rfl (by decide)))
  intro term mark addr log node marked _
  exact literal node (by cases flag <;> simp [SelfBool.selected, Mark.binding, Mark.atAddr, marked])

theorem choose {slot test left right} (value : Models table ctx test (.data slot))
    (yes : Models table (restrict table ty ctx) left ty) (no : Models table (restrict table ty ctx) right ty)
    (le : rank table ty ≤ rank table (.data slot)) : Models table ctx (.app (.app test left) right) ty := by
  obtain ⟨selector, ranked, guarded, model⟩ := value
  obtain ⟨first, rankedLeft, guardLeft, modelLeft⟩ := yes
  obtain ⟨second, rankedRight, guardRight, modelRight⟩ := no
  rw [guards_restrict] at guardLeft guardRight
  let level := rank table ty
  refine ⟨.app level (.app level selector first) second, .choose ranked rankedLeft rankedRight le,
    .app (.app guarded guardLeft) guardRight, ?_⟩
  intro term mark addr log node marked env
  apply select node (model term mark (.fn :: .fn :: addr) log (by simp [sub_cons, node, Term.child])
    (by simp [Mark.atAddr, marked]) env.fn.fn) le
  · intro ticket
    exact modelLeft term mark (.arg :: .fn :: addr) _ (by simp [sub_cons, node, Term.child])
      (by simp [Mark.atAddr, marked]) ((env.fn.limit ty).arg ticket)
  · intro ticket
    exact modelRight term mark (.arg :: addr) _ (by rw [sub_cons, node]; rfl)
      (by simp [Mark.atAddr, marked]) ((env.limit ty).arg ticket)

end Models

def bits : List DataDecl := [⟨0, [[], []]⟩]

private theorem layoutShape {slot : Nat} {layout : Layout} (ok : TableOK bits table) (found : table[slot]? = some layout) :
    layout.family = 0 ∧ layout.fields = [[], []] := by
  obtain ⟨decl, same, _, _, fields, _⟩ := ok layout (List.mem_of_getElem? found)
  cases eq : layout.family with
  | succ => simp [bits, eq] at same
  | zero =>
    simp [bits, eq] at same; subst decl
    constructor
    · rfl
    · generalize layout.fields = rows at fields ⊢
      cases fields with
      | cons first rest =>
        cases first
        cases rest with
        | cons second tail => cases second; cases tail; rfl

private def offset (group : Option Nat) := group.elim 0 (· + 1)

theorem fundamental (ok : TableOK bits table) {library fuel group params recursive mode expr code}
    (checked : Checks ⟨table, params, recursive, exports table (library.drop (offset group))⟩ mode ctx expr ty)
    (built : compile bits library fuel group expr = some code) : Models table ctx code ty := by
  induction fuel generalizing group params recursive mode ctx expr ty code with
  | zero => cases built
  | succ fuel ih =>
    rw [compile.eq_def] at built
    cases checked with
    | var found visible => cases built; exact Models.var found visible
    | @ref _ _ index member _ _ _ _ imported =>
      obtain ⟨body, interface, found, check⟩ := import_checked imported
      have target : resolveGroup group index = offset group + index := by
        cases group <;> simp [resolveGroup, offset]
      simp only [lookupBody, List.getElem?_drop] at found
      have bodyAt : lookupBody library (resolveGroup group index) member = some body := by
        simpa [lookupBody, target] using found
      simp [bodyAt] at built
      rw [List.drop_drop, ← Nat.add_assoc, ← target] at check
      obtain ⟨decoration, ranked, guardBody, model⟩ := ih (group := some (resolveGroup group index)) check built
      refine ⟨decoration, .imported ranked, guardBody.weaken (guards table _), ?_⟩
      intro term mark root log node marked _
      exact model term mark root log node marked (by intro index ty zone found; simp at found)
    | recur => cases built
    | lam _ body =>
      simp [Option.bind_eq_some_iff] at built
      obtain ⟨_, compiled, rfl⟩ := built
      exact Models.lam (ih body compiled)
    | app fn arg =>
      simp [Option.bind_eq_some_iff] at built
      obtain ⟨_, left, _, right, rfl⟩ := built
      exact Models.app (ih fn left) (ih arg right)
    | bind _ value body =>
      simp [Option.bind_eq_some_iff] at built
      obtain ⟨_, left, _, right, rfl⟩ := built
      exact Models.app (Models.lam (extra := 0) (ih body left)) (ih value right)
    | @con _ _ family _ tag _ slot layout _ found same _ entry fields =>
      obtain ⟨zero, shape⟩ := layoutShape ok found
      rw [← same, zero] at built
      rw [shape] at entry
      cases tag with
      | zero =>
        cases entry; cases fields
        change some (SelfBool.literal true) = some code at built
        cases built; exact Models.bit true slot
      | succ tag =>
        cases tag with
        | zero =>
          cases entry; cases fields
          change some (SelfBool.literal false) = some code at built
          cases built; exact Models.bit false slot
        | succ => simp at entry
    | cases test found same _ branches le =>
      obtain ⟨zero, shape⟩ := layoutShape ok found
      rw [← same, zero] at built
      rw [shape] at branches
      cases branches with
      | cons yes rest =>
        cases rest with
        | cons no tail =>
          cases tail
          simp [bits, guard, List.mapM_cons, lambdas, Option.bind_eq_some_iff] at built
          obtain ⟨_, ⟨_, left, _, ⟨_, right, rfl⟩, rfl⟩, _, selector, rfl⟩ := built
          exact Models.choose (ih test selector) (ih yes left) (ih no right) le

open QueryPrefix

def Predict (term : Term) (mark : Mark) (out : List Item) (first : QState) :=
  ∀ actual : PState, actual.forget = first → ∀ final, PReach term actual final →
    SelfBool.Safe term mark final ∧ ∀ tape hist, pstep term final = .done tape hist → tape = out

theorem Route.predict {out} (route : Route term mark level first last) :
    Predict term mark out last → Predict term mark out first := by
  induction route with
  | refl => exact id
  | join _ _ left right => exact fun ok => left (right ok)
  | @edge start finish go _ =>
    intro ok actual eq final path
    have step : Step term mark level start finish := by simpa [pad] using (go []).1
    have same := pstep_forget term actual
    rw [eq, step.move] at same
    cases path with
    | refl =>
      have clean : Clean term mark start := by
        simpa [pad] using (go []).2 (by simp [Small, SelfBool.Bounded, tapeExits])
      refine ⟨clean _ eq, ?_⟩
      intro tape hist done; simp [done, Matches] at same
    | head move rest => rw [move] at same; exact ok _ same _ rest

private theorem atEnd {out} : Predict term mark out (up [] [] out) := by
  rintro ⟨pos, items, log, hist⟩ eq final path
  simp [PState.forget, up] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  cases path with
  | refl =>
    constructor
    · intro _ _ _ event; cases event
    · simp [pstep]
  | head move => cases move

variable {flag : Bool} {ticket : Exit}

private def Side (flag : Bool) (ticket : Exit) (front : List Item) :=
  front = questions ∨ front = reply flag ticket

private def Complete (flag : Bool) (ticket : Exit) (items : List Item) :=
  ∃ front tail, Side flag ticket front ∧ Quiet tail ∧ items = front ++ tail

private theorem exchange (route : Route term mark level (down [] [] questions) (up [] [] (reply flag ticket)))
    {items} (full : Complete flag ticket items) :
    ∃ out, Predict term mark out (down [] [] items) ∧ Complete flag ticket out := by
  obtain ⟨front, tail, side, quiet, rfl⟩ := full
  rcases side with rfl | rfl
  · exact ⟨reply flag ticket ++ tail, (route.extend tail (TapePath.Nullary.quietBound quiet)).predict atEnd,
      _, tail, Or.inr rfl, quiet, rfl⟩
  · exact ⟨questions ++ tail, (route.reverse.extend tail (TapePath.Nullary.quietBound quiet)).predict atEnd,
      _, tail, Or.inl rfl, quiet, rfl⟩

private theorem inputs (route : Route term mark level (down [] [] questions) (up [] [] (reply flag ticket)))
    {items hist} (point : OutputPoint term items hist) (num : Nat) :
    ∃ extra, Complete flag ticket ((items ++ List.replicate num .q) ++ List.replicate extra .q) := by
  induction point generalizing num with
  | root =>
    refine ⟨2, questions, List.replicate num .q, Or.inl rfl, by simp [Quiet, tapeExits_replicate], ?_⟩
    rw [List.nil_append, ← TapePath.Nullary.plus, Nat.add_comm, TapePath.Nullary.plus]; rfl
  | @arg input history count last base top arity index final _ run done _ ih =>
    obtain ⟨extra, full⟩ := ih count
    obtain ⟨out, predict, front, tail, side, quiet, rfl⟩ := exchange route full
    have actual : Finishes term (Start (input ++ List.replicate count .q) history)
        (.done (base ++ .p top :: List.replicate arity .q) final) := ⟨_, run, done⟩
    obtain ⟨_, path, finish⟩ := actual.extend (List.replicate extra .q)
    have eq := (predict _ rfl _ path).2 _ _ finish
    rw [List.append_assoc, List.cons_append, ← TapePath.Nullary.plus] at eq
    have ends : (∀ ptr, Item.p ptr ∉ front) ∨ ∃ left ptr, front = left ++ [.p ptr] := by
      rcases side with rfl | rfl
      · left; simp [questions]
      · right; cases flag with
        | true => exact ⟨[], ticket, rfl⟩
        | false => exact ⟨[.q], ticket, rfl⟩
    obtain ⟨rest, shape, safe⟩ := TapePath.Nullary.quietCut quiet eq.symm ends index num
    exact ⟨0, _, rest, side, safe, by simpa using shape⟩

theorem weak {slot} (value : Real term mark table (.data slot) [] []) : WeakTape term mark := by
  obtain ⟨flag, ticket, _, route⟩ := value
  rw [SelfBool.weakTape_iff]
  rintro last ⟨items, hist, num, point, run⟩
  obtain ⟨extra, full⟩ := inputs route point num
  obtain ⟨out, predict, _⟩ := exchange route full
  exact TapePath.Nullary.safeOfPad (predict _ rfl _ (TapePath.Nullary.pad run (List.replicate extra .q))).1

theorem checkedWeak {library expr fuel slot} (ok : TableOK bits table)
  (checked : Checks ⟨table, [], [], exports table library⟩ false [] expr (.data slot))
  (built : compile bits library fuel none expr = some term) :
    ∃ mark, RankedCode table [] term (.data slot) mark ∧ Guarded [] term mark ∧ WeakTape term mark := by
  obtain ⟨mark, ranked, guarded, model⟩ := fundamental (library := library) (group := none) ok checked built
  exact ⟨mark, ranked, guarded, weak (model term mark [] [] rfl rfl (by intro index ty zone found; simp at found))⟩

theorem admittedWeak {library expr fuel} (admitted : Admits bits library expr (.data 0 []))
  (built : compile bits library fuel none expr = some term) :
  ∃ table slot mark, TableOK bits table ∧ Checks ⟨table, [], [], exports table library⟩ false [] expr (.data slot) ∧
      RankedCode table [] term (.data slot) mark ∧ Guarded [] term mark ∧ WeakTape term mark := by
  obtain ⟨table, ty, ok, fits, checked⟩ := admitted
  cases fits with
  | data =>
    obtain ⟨mark, ranked, guarded, safe⟩ := checkedWeak ok checked built
    exact ⟨_, _, mark, ok, checked, ranked, guarded, safe⟩

end LSL.Source.Scott.TapeEnv
