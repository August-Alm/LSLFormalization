import Formalization.StackLift

namespace LSL.Source.Scott.StackRoute

open TapeEnv TapeData Environment

variable {term : Term} {mark : Mark} {focus : Focus term mark} {level lower : Nat}
  {first last : QState} {input output : Stack} {front : List Item}
  {root addr : Addr} {log env : List Exit} {ty : Ranked} {table : Table}

structure Pure (focus : Focus term mark) (first last : QState) (input output : Stack) : Prop where
  same : input = output
  all : ∀ history, Run focus first last history history

theorem Path.strict (path : Path focus level first last input output) (lt : focus.rank < level) :
    Pure focus first last input output := by
  refine ⟨path.inert lt, ?_⟩
  intro history
  obtain ⟨result, _, inert, run⟩ := path.replay history (by intro h; omega)
  rw [← inert lt] at run; exact run

theorem Path.again (path : Path focus level first last input output) {other}
    (agree : AgreeAt focus level input other) :
    ∃ result, AgreeAt focus level output result ∧ Path focus level first last other result := by
  obtain ⟨result, same, inert, run⟩ := path.replay other agree
  refine ⟨result, same, run, inert, ?_⟩
  intro fresh eq
  obtain ⟨final, ok, quiet, replay⟩ := path.replay fresh (fun lt => (agree lt).trans (eq lt))
  exact ⟨final, fun lt => (same lt).symm.trans (ok lt), quiet, replay⟩

def Top (focus : Focus term mark) (root : Addr) (log : List Exit) (addr : Addr) (env : List Exit)
    (input output : Stack) := argDepth addr = 0 → argDepth root = 0 ∧ Pure focus (down root log) (down addr env) input output

structure Entry (focus : Focus term mark) (level : Nat) (front : List Item) (root : Addr) (log : List Exit)
    (input output : Stack) : Prop where
  run : Run focus (down [] [] front) (down root log) input output
  quiet : focus.rank < level ∨ argDepth root = 0 → Pure focus (down [] [] front) (down root log) input output

def Readable (focus : Focus term mark) (level : Nat) (root : Addr) (log : List Exit) (output : Stack) :=
  ∀ front input, Entry focus level front root log input output → Plan focus front input

theorem Entry.follow (entry : Entry focus level front root log input output) {finish}
    (path : Path focus level (down root log) (down addr env) output finish)
    (top : Top focus root log addr env output finish) : Entry focus level front addr env input finish := by
  refine ⟨entry.run.join path.run, ?_⟩
  intro why
  have pair : Pure focus (down [] [] front) (down root log) input output ∧
      Pure focus (down root log) (down addr env) output finish := by
    rcases why with lt | zero
    · exact ⟨entry.quiet (.inl lt), path.strict lt⟩
    exact ⟨entry.quiet (.inr (top zero).1), (top zero).2⟩
  exact ⟨pair.1.same.trans pair.2.same, fun _ => (pair.1.all _).join (pair.2.all _)⟩

inductive Head (focus : Focus term mark) (level : Nat) (root : Addr) (log : List Exit) (input : Stack) : Prop where
  | stop : (∀ tail, Predicts focus (down root log tail) input [] []) → Head focus level root log input
  | neutral {base : List Item} {ticket : Exit} {arity : Nat} {output : Stack} :
      Path focus level (down root log) (up [] [] ((base ++ [.p ticket]) ++ qs arity)) input output →
      (∀ index, index < arity → Plan focus (Request (base ++ [.p ticket]) index) output) →
      Head focus level root log input

abbrev Meaning := Ranked → Addr → List Exit → Stack → Prop

def Vary (focus : Focus term mark) (level : Nat) (root : Addr) (input other : Stack) :=
  argDepth root = 0 ∨ AgreeAt focus level input other

inductive ValueAt (focus : Focus term mark) (table : Table) (negative : Meaning) : Meaning where
  | neutral {ty root log input : _} : Head focus (rank table ty) root log input → ValueAt focus table negative ty root log input
  | fn {dom cod extra root log input target captured reached body : _} :
      term.sub target = some (.lam .o body) → (mark.binding target).1 = rank table dom →
      Path focus (rank table (.arr dom cod extra)) (down root log) (down target captured) input reached →
      Top focus root log target captured input reached →
      Readable focus (rank table (.arr dom cod extra)) target captured reached →
      (∀ site caller history,
        Path focus (rank table (.arr dom cod extra)) (down (.fn :: site) caller) (down target captured) history reached →
        Top focus (.fn :: site) caller target captured history reached →
        (∀ ticket other, Vary focus (rank table dom) site history other → negative dom (.arg :: site) (ticket :: caller) other) →
        ValueAt focus table negative cod (.body :: target) captured reached) →
      ValueAt focus table negative (.arr dom cod extra) root log input
  | con {slot root log input target captured reached layout tag types args : _} :
      Form term mark table slot target layout tag types args →
      Path focus (rank table (.data slot)) (down root log) (down target captured) input reached →
      (∀ (index : Nat) field, types[index]? = some field → ∀ ticket other, AgreeAt focus (rank table field) reached other →
        ValueAt focus table negative field (armAt target (args.length - 1 - index)) (ticket :: captured) other) →
      ValueAt focus table negative (.data slot) root log input

theorem ValueAt.change {left right : Meaning} (value : ValueAt focus table left ty root log input)
    (agree : ∀ arg, rank table arg < rank table ty → ∀ addr env history, right arg addr env history → left arg addr env history) :
    ValueAt focus table right ty root log input := by
  induction value with
  | neutral head => exact .neutral head
  | fn node domain path top read _ ih =>
    refine .fn node domain path top read (fun site caller history route global arg => ih site caller history route global ?_ ?_)
    · exact fun ticket other eq => agree _ (by rw [rank]; omega) _ _ _ (arg ticket other eq)
    · exact fun arg lt => agree arg (by rw [rank]; omega)
  | con form path _ ih =>
    exact .con form path (fun index field found ticket other eq => ih index field found ticket other eq
      (fun arg lt => agree arg (Nat.lt_of_lt_of_le lt (form.bound found))))

def Holds (focus : Focus term mark) (table : Table) (ty : Ranked) : Addr → List Exit → Stack → Prop :=
  ValueAt focus table (fun arg => if _ : rank table arg < rank table ty then Holds focus table arg else fun _ _ _ => False) ty
termination_by rank table ty

def BelowRank (focus : Focus term mark) (table : Table) (ty : Ranked) : Meaning :=
  fun arg => if rank table arg < rank table ty then Holds focus table arg else fun _ _ _ => False

theorem unfoldHolds : Holds focus table ty root log input ↔ ValueAt focus table (BelowRank focus table ty) ty root log input := by
  unfold BelowRank; rw [Holds]; simp only [dite_eq_ite]

theorem shiftRank {parent : Ranked} (le : rank table ty ≤ rank table parent) :
    ValueAt focus table (BelowRank focus table parent) ty root log input ↔ Holds focus table ty root log input := by
  rw [unfoldHolds]
  constructor <;> intro value <;> apply value.change <;> intro arg lt <;>
    simp [BelowRank, lt, Nat.lt_of_lt_of_le lt le]

theorem Holds.prepend (value : Holds focus table ty addr env output)
    (path : Path focus (rank table ty) (down root log) (down addr env) input output)
    (top : Top focus root log addr env input output) : Holds focus table ty root log input := by
  apply unfoldHolds.mpr
  cases unfoldHolds.mp value with
  | neutral head =>
    cases head with
    | neutral route children => exact .neutral (.neutral (path.join route) children)
    | stop halt => exact .neutral (.stop (fun tail => (path.run.extend tail).predict (halt tail)))
  | fn node domain route global read result =>
    refine .fn node domain (path.join route) ?_ read result
    intro zero
    obtain ⟨depth, right⟩ := global zero
    obtain ⟨start, left⟩ := top depth
    exact ⟨start, left.same.trans right.same, fun _ => (left.all _).join (right.all _)⟩
  | con form route fields => exact .con form (path.join route) fields

theorem freePort {index key} (node : term.sub root = some (.var index []))
    (free : binder root index = .inl key) : Holds focus table ty root log input := by
  apply unfoldHolds.mpr
  apply ValueAt.neutral
  apply Head.stop
  intro tail
  rintro ⟨pos, items, saved, hist⟩ eq _ final run
  simp [PState.forget, down] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  cases run with
  | head move => simp [pstep, node, free] at move
  | refl =>
    refine ⟨?_, by simp [pstep, node, free]⟩
    intro expected actual conflict
    obtain ⟨_, _, lam, _⟩ := binderOf_mem conflict.expectedBound
    have same : root = focus.addr := Pos.down.inj conflict.returning
    rw [← same, node] at lam
    cases lam

theorem outsideStop {ann body tail} (node : term.sub root = some (.lam ann body)) :
    Predicts focus (down root log (.p .outside :: tail)) input [] [] := by
  rintro ⟨pos, items, saved, hist⟩ eq _ final run
  simp [PState.forget, down] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  cases run with
  | head move => simp [pstep, node, binderOf_outside] at move
  | refl =>
    refine ⟨?_, by simp [pstep, node, binderOf_outside]⟩
    intro expected actual conflict
    obtain ⟨exit, rest, tape, rfl⟩ := conflict.requested
    have name : Exit.outside = exit := Item.p.inj (List.cons.inj tape).1
    subst exit; simpa [binderOf_outside] using conflict.expectedBound

theorem Plan.lambda {ann body} (node : term.sub root = some (.lam ann body))
    (run : Run focus (down [] [] front) (down root log) input output)
    (child : Plan focus (front ++ [.q]) input) : Plan focus front input := by
  cases child with
  | @stop _ count _ blocked halt =>
    refine .stop (count := count + 1) ?_ ?_
    · intro index lt tail quiet
      cases index with
      | zero => exact (run.extend (.p .outside :: tail)).predict (outsideStop node)
      | succ index => simpa [qs, TapeData.qs, List.replicate_succ] using blocked index (by omega) tail quiet
    · intro tail
      simpa [qs, TapeData.qs, List.replicate_succ] using halt tail
  | @head _ base count arity ticket _ _ blocked route children =>
    refine .head (count := count + 1) ?_ ?_ children
    · intro index lt tail quiet
      cases index with
      | zero => exact (run.extend (.p .outside :: tail)).predict (outsideStop node)
      | succ index => simpa [qs, TapeData.qs, List.replicate_succ] using blocked index (by omega) tail quiet
    · simpa [qs, TapeData.qs, List.replicate_succ] using route

theorem blockCtor {slot layout tag types args}
    (form : Form term mark table slot root layout tag types args)
    (run : Run focus (down [] [] front) (down root log) input output) : Block focus front layout.fields.length input := by
  intro num lt tail _
  have node := form.node
  change term.sub root = some (args.foldl Term.app (lambdas args.length
    (lambdas layout.fields.length (Formation.inner layout.fields.length tag args.length)))) at node
  have width : layout.fields.length = num + 1 + (layout.fields.length - 1 - num) := by omega
  rw [splitLams (body := Formation.inner layout.fields.length tag args.length) width] at node
  have start := (run.extend (qs num)).join (above (Nat.lt_succ_self _) (applyLams node))
  obtain ⟨ctor, _⟩ := TapeData.spine (mark := mark) (level := 0) (log := log) node
  obtain ⟨handlers, _⟩ := through (mark := mark) (level := 0) (log := log) ctor
  obtain ⟨lam, _⟩ := through (mark := mark) (level := 0) (log := log) handlers
  rw [← List.append_assoc]
  exact (start.extend (.p .outside :: tail)).predict (outsideStop lam)

theorem ValueAt.read {negative} (value : ValueAt focus table negative ty root log input) :
    Readable focus (rank table ty) root log input := by
  induction value with
  | neutral head =>
    intro front history entry
    cases head with
    | stop halt =>
      refine .stop (count := 0) (by intro index lt; omega) ?_
      intro tail
      simpa [qs, TapeData.qs, pad, down] using (entry.run.extend tail).predict (halt tail)
    | neutral route children =>
      refine .head (count := 0) (by intro index lt; omega) ?_ children
      simpa [qs, TapeData.qs] using entry.run.join route.run
  | fn _ _ path top read _ _ => exact fun front history entry => read front history (entry.follow path top)
  | @con slot root log input target captured reached layout tag types args form route _ ih =>
    intro front history entry
    have path := entry.run.join route.run
    refine .head (base := front ++ qs tag) (ticket := form.key) (arity := args.length)
      (output := history) (blockCtor form path) ?_ ?_
    · have exchange := (path.extend (qs layout.fields.length)).join
        ((above (Nat.lt_succ_self _) form.answer).join (path.reverse.extend (reply tag form.key args.length)))
      simpa [pad, TapeEnv.flip, down, up, TapeData.reply, qs, TapeData.qs] using exchange
    intro index lt
    have valid : index < types.length := by rw [form.size]; exact lt
    have found := List.getElem?_eq_getElem valid
    have len : args.length = index + 1 + (args.length - 1 - index) := by omega
    have access := form.field (ticket := .outside) (log := captured) (level := focus.rank + 1) len
      (TapePath.Nullary.quietBound (by simp [QueryPrefix.Quiet, tapeExits]))
    let suffix := reply tag form.key index ++ [.p .outside]
    apply ih index _ found (form.fieldKey (args.length - 1 - index) .outside) reached (fun _ => rfl) _ history
    constructor
    · simpa [Request, pad, down, TapeData.reply, qs, TapeData.qs, suffix] using
        (path.extend suffix).join (above (Nat.lt_succ_self _) access)
    intro why
    have high : focus.rank < rank table (.data slot) := by
      rcases why with below | zero
      · exact Nat.lt_of_lt_of_le below (form.bound found)
      simp [armAt, argDepth] at zero
    have pureStart := entry.quiet (.inl high)
    have pureRoute := route.strict high
    refine ⟨pureStart.same.trans pureRoute.same, ?_⟩
    intro fresh
    simpa [Request, pad, down, TapeData.reply, qs, TapeData.qs, suffix] using
      (((pureStart.all fresh).join (pureRoute.all fresh)).extend suffix).join (above (Nat.lt_succ_self _) access)

theorem Holds.read (value : Holds focus table ty root log input) : Readable focus (rank table ty) root log input :=
  (unfoldHolds.mp value).read

theorem orderedOfHolds (values : ∀ focus : Focus term mark, Holds focus table ty [] [] []) : OrderedReturns (share term) :=
  ordered (fun focus => (values focus).read [] [] ⟨.refl, fun _ => ⟨rfl, fun _ => .refl⟩⟩)

end LSL.Source.Scott.StackRoute
