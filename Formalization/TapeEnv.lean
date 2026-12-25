import Formalization.TapePath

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

abbrev Small := TapeBound.Bounded

def Clean (term : Term) (mark : Mark) (state : QState) :=
  ∀ actual : PState, actual.forget = state → TapeBound.Safe term mark actual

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

end LSL.Source.Scott.TapeEnv
