import Formalization.TapeData

namespace LSL.Source.Scott.StackRoute

open TapeEnv TapeData

abbrev Stack := List Addr

structure Focus (term : Term) (mark : Mark) where
  addr : Addr
  depth : 0 < argDepth addr
  many : Duplicated term addr

variable {term : Term} {mark : Mark} {focus : Focus term mark}
  {first middle last : QState} {input mid output : Stack} {level lower : Nat}

def Focus.rank (focus : Focus term mark) := (mark.binding focus.addr).1

def Focus.stack (focus : Focus term mark) (hist : List Addr) := boundBy term focus.addr hist

def Focus.push (focus : Focus term mark) (source occ : Addr) (input : Stack) :=
  if source = focus.addr then occ :: input else input

def Focus.free (focus : Focus term mark) (state : PState) :=
  ∀ expected actual, ¬ReturnConflict term state focus.addr expected actual

def Edge (focus : Focus term mark) (first last : QState) (input output : Stack) :=
  ∀ tail hist, focus.stack hist = input →
    let state : PState := ⟨first.pos, first.tape ++ tail, first.log, hist⟩
    focus.free state ∧ (∀ items history, pstep term state ≠ .done items history) ∧
    ∀ next, pstep term state = .next next → next.forget = pad last tail ∧ focus.stack next.hist = output

inductive Run (focus : Focus term mark) : QState → QState → Stack → Stack → Prop where
  | refl {state history} : Run focus state state history history
  | edge {start finish before after} : Edge focus start finish before after →
      Edge focus (flip finish) (flip start) after before → Run focus start finish before after
  | join {start via finish before during after} : Run focus start via before during →
      Run focus via finish during after → Run focus start finish before after

theorem Run.reverse (run : Run focus first last input output) : Run focus (flip last) (flip first) output input := by
  induction run with
  | refl => exact .refl
  | edge go back => exact .edge back (by simpa using go)
  | join _ _ one two => exact two.join one

theorem Edge.extend (step : Edge focus first last input output) (items) :
    Edge focus (pad first items) (pad last items) input output := by
  intro tail hist eq
  simpa [pad] using step (items ++ tail) hist eq

theorem Run.extend (run : Run focus first last input output) (items) :
    Run focus (pad first items) (pad last items) input output := by
  induction run with
  | refl => exact .refl
  | edge go back => exact .edge (go.extend _) (by rw [flipPad, flipPad]; exact back.extend _)
  | join _ _ one two => exact one.join two

def Predicts (focus : Focus term mark) (first : QState) (input : Stack) (out : List Item) (output : Stack) :=
  ∀ actual : PState, actual.forget = first → focus.stack actual.hist = input → ∀ final, PReach term actual final →
    focus.free final ∧ ∀ items hist, pstep term final = .done items hist → items = out ∧ focus.stack hist = output

theorem Run.predict {out result} (run : Run focus first last input output) :
    Predicts focus last output out result → Predicts focus first input out result := by
  induction run with
  | refl => exact id
  | join _ _ one two => exact fun ok => one (two ok)
  | @edge start finish before after go _ =>
    rintro ok ⟨pos, tape, log, hist⟩ eq stack final path
    cases eq
    obtain ⟨free, pending, step⟩ := go [] hist stack
    simp only [List.append_nil, PState.forget, pad] at free pending step
    cases path with
    | refl => exact ⟨free, fun items history done => False.elim (pending items history done)⟩
    | head move rest => exact ok _ (step _ move).1 (step _ move).2 _ rest

variable {root site : Addr} {log : List Exit} {fn arg body : Term} {ticket : Exit}

private theorem simple (step : ∀ tail hist, pstep term ⟨first.pos, first.tape ++ tail, first.log, hist⟩ =
    .next ⟨last.pos, last.tape ++ tail, last.log, hist⟩) : Edge focus first last input input := by
  intro tail hist eq
  refine ⟨?_, by simp [step], ?_⟩
  · intro expected actual conflict
    obtain ⟨pos, ⟨exit, rest, tape, rfl⟩, ⟨_, pop⟩, hit, _, ne, _⟩ := conflict
    have move := step tail hist
    change first.pos = _ at pos
    change first.tape ++ tail = _ at tape
    obtain ⟨_, _, lam, _⟩ := binderOf_mem hit
    simp [pstep, pos, tape, lam, hit, pop, ne] at move
  · intro next move
    simp only [step, PResult.next.injEq] at move
    subst next; exact ⟨rfl, eq⟩

theorem descend (node : term.sub site = some (.app fn arg)) :
    Run focus (down site log) (down (.fn :: site) log [.q]) input input :=
  .edge (simple (by simp [pstep, down, node])) (simple (by intros; rfl))

theorem enter {ann} (node : term.sub root = some (.lam ann body)) :
    Run focus (down root log [.q]) (down (.body :: root) log) input input :=
  .edge (simple (by simp [pstep, down, node])) (simple (by intros; rfl))

theorem redirect : Run focus (up (.fn :: site) log [.p ticket]) (down (.arg :: site) (ticket :: log)) input input :=
  .edge (simple (by intros; rfl)) (simple (by intros; rfl))

theorem jump {occ source : Addr} {saved : List Exit} {index labels}
    (node : term.sub occ = some (.var index labels)) (binding : binder occ index = .inr source)
    (len : saved.length = argDepth occ - argDepth source) :
    Run focus (down occ (saved ++ log)) (up source log [.p ⟨occ, saved⟩]) input (focus.push source occ input) := by
  have hit : binderOf term occ = some source := by simp [binderOf, node, binding]
  obtain ⟨_, _, lam, _⟩ := binderOf_mem hit
  apply Run.edge
  · intro tail hist eq
    subst input
    refine ⟨?_, by simp [down, pstep, node, binding], ?_⟩
    · intro expected actual conflict
      have pos : occ = focus.addr := Pos.down.inj conflict.returning
      obtain ⟨_, _, other, _⟩ := binderOf_mem conflict.expectedBound
      rw [← pos, node] at other; cases other
    · intro next move
      simp [down, pstep, node, binding, ← len] at move
      subst next
      refine ⟨rfl, ?_⟩
      by_cases same : source = focus.addr <;> simp [Focus.stack, Focus.push, boundBy, hit, same]
  · intro tail hist eq
    refine ⟨?_, ?_, ?_⟩
    · intro expected actual conflict
      have same : source = focus.addr := Pos.down.inj conflict.returning
      obtain ⟨exit, rest, tape, name⟩ := conflict.requested
      have exitEq : (⟨occ, saved⟩ : Exit) = exit := Item.p.inj (List.cons.inj tape).1
      subst exit
      simp [Focus.push, same, Focus.stack] at eq
      obtain ⟨_, pop, _⟩ := popNewest_of_boundBy _ _ _ _ _ eq
      obtain ⟨_, other⟩ := conflict.newest
      rw [pop] at other
      exact conflict.different ((Prod.mk.inj (Option.some.inj other)).1.symm.trans name)
    · intro items history
      change pstep term ⟨.down source, .p ⟨occ, saved⟩ :: tail, log, hist⟩ ≠ _
      simp only [pstep, lam, show binderOf term (Exit.mk occ saved).occ = some source from hit, ↓reduceIte]
      split <;> first | (split <;> simp) | simp
    · intro next move
      change pstep term ⟨.down source, .p ⟨occ, saved⟩ :: tail, log, hist⟩ = .next next at move
      simp only [pstep, lam, show binderOf term (Exit.mk occ saved).occ = some source from hit, ↓reduceIte] at move
      split at move <;> try contradiction
      rename_i actual rest pop
      split at move <;> try contradiction
      simp only [PResult.next.injEq] at move
      rename_i sameOcc
      change actual = occ at sameOcc
      subst actual; subst next
      refine ⟨rfl, ?_⟩
      obtain ⟨_, left, right, rfl, rfl, fresh⟩ := popNewest_spec _ _ _ _ _ pop
      by_cases same : source = focus.addr
      · have none : boundBy term focus.addr left = [] := by
          simp only [boundBy, List.filter_eq_nil_iff]; simpa [same] using fresh
        simp [Focus.stack, Focus.push, same, boundBy_append, none, boundBy_cons_of (same ▸ hit : binderOf term occ = some focus.addr)] at eq ⊢
        exact eq
      · simpa [Focus.stack, Focus.push, same, boundBy_append, boundBy_cons_ne (show binderOf term occ ≠ some focus.addr by simp [hit, same])] using eq

def AgreeAt (focus : Focus term mark) (level : Nat) (input output : Stack) := level < focus.rank → input = output

structure Path (focus : Focus term mark) (level : Nat) (first last : QState) (input output : Stack) : Prop where
  run : Run focus first last input output
  inert : focus.rank < level → input = output
  replay : ∀ other, AgreeAt focus level input other → ∃ result, AgreeAt focus level output result ∧
    (focus.rank < level → other = result) ∧ Run focus first last other result

theorem Path.pure (all : ∀ history, Run focus first last history history) : Path focus level first last input input :=
  ⟨all _, fun _ => rfl, fun other eq => ⟨other, eq, fun _ => rfl, all _⟩⟩

theorem Path.join (one : Path focus level first middle input mid) (two : Path focus level middle last mid output) :
    Path focus level first last input output := by
  refine ⟨one.run.join two.run, fun lt => (one.inert lt).trans (two.inert lt), ?_⟩
  intro other eq
  obtain ⟨during, agree, left, enter⟩ := one.replay other eq
  obtain ⟨result, same, right, leave⟩ := two.replay during agree
  exact ⟨result, same, fun lt => (left lt).trans (right lt), enter.join leave⟩

theorem Path.lowerTo (path : Path focus level first last input output) (le : lower ≤ level) :
    Path focus lower first last input output := by
  refine ⟨path.run, fun lt => path.inert (Nat.lt_of_lt_of_le lt le), ?_⟩
  intro other eq
  by_cases lt : lower < focus.rank
  · rw [← eq lt]; exact ⟨output, fun _ => rfl, fun h => path.inert (by omega), path.run⟩
  obtain ⟨result, _, inert, run⟩ := path.replay other (by intro h; omega)
  exact ⟨result, by intro h; omega, fun h => inert (by omega), run⟩

theorem Path.extend (path : Path focus level first last input output) (items) :
    Path focus level (pad first items) (pad last items) input output := by
  refine ⟨path.run.extend items, path.inert, ?_⟩
  intro other eq
  obtain ⟨result, same, inert, run⟩ := path.replay other eq
  exact ⟨result, same, inert, run.extend items⟩

theorem Path.reverseBelow (path : Path focus level first last input output) (lt : lower < level) :
    Path focus lower (flip last) (flip first) output input := by
  refine ⟨path.run.reverse, fun h => (path.inert (by omega)).symm, ?_⟩
  intro other eq
  by_cases high : lower < focus.rank
  · rw [← eq high]; exact ⟨input, fun _ => rfl, fun h => (path.inert (by omega)).symm, path.run.reverse⟩
  obtain ⟨result, _, inert, run⟩ := path.replay other (by intro h; omega)
  rw [← inert (by omega)] at run
  exact ⟨other, by intro h; omega, fun _ => rfl, run.reverse⟩

end LSL.Source.Scott.StackRoute
