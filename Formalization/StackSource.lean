import Formalization.StackEnv

namespace LSL.Source.Scott.StackRoute

open TapeEnv Environment TapeData

variable {term : Term} {mark : Mark} {focus : Focus term mark} {table : Table} {ctx : Context}
  {input output : Stack} {level lower : Nat} {root addr : Addr} {log env : List Exit} {ty dom cod : Ranked}
  {mode : Bool} {extra : Nat} {zone : Zone} {body fn arg : Term} {front : List Item}

def Interp (table : Table) (mode : Bool) (ctx : Context) (code : Term) (ty : Ranked) (decoration : Mark) :=
  ∀ {term : Term} {mark : Mark} (focus : Focus term mark) root log input,
    term.sub root = some code → mark.atAddr root = some decoration →
    (mode = false → argDepth root = 0) → ContextAt focus table ctx root log input → Holds focus table ty root log input

def Model (table : Table) (mode : Bool) (ctx : Context) (code : Term) (ty : Ranked) :=
  ∃ decoration, Guarded (guards table ctx) code decoration ∧ Interp table mode ctx code ty decoration

theorem Model.var {index : Nat} (found : ctx[index]? = some (ty, zone)) (visible : zone ≠ .hid) :
    Model table mode ctx (.var index []) ty := by
  refine ⟨.var, .var (r := rank table ty) (zone := zone) (by simp [guards, found]) visible, ?_⟩
  intro term mark focus addr log input node _ _ context
  obtain ⟨_, _, _, hit, rfl, len, _, binding⟩ := context index _ _ found visible
  exact binding addr index _ node hit len input (.inr (fun _ => rfl))

theorem Entry.back (entry : Entry focus level front root log input output) (lt : lower < level) :
    Path focus lower (up root log) (up [] [] front) output input := by
  refine ⟨entry.run.reverse, fun high => (entry.quiet (.inl (by omega))).same.symm, ?_⟩
  intro other change
  by_cases high : lower < focus.rank
  · rw [← change high]; exact ⟨input, fun _ => rfl, by intro h; omega, entry.run.reverse⟩
  exact ⟨other, by intro h; omega, fun _ => rfl, ((entry.quiet (.inl (by omega))).all other).reverse⟩

theorem Entry.inside {ann} (entry : Entry focus level front root log input output)
    (node : term.sub root = some (.lam ann body)) (le : lower ≤ level) :
    Entry focus lower (front ++ [.q]) (.body :: root) log input output := by
  refine ⟨(entry.run.extend [.q]).join (enter node), ?_⟩
  intro why
  have purePath := entry.quiet (why.imp (fun high => Nat.lt_of_lt_of_le high le) (by simp [argDepth]))
  exact ⟨purePath.same, fun history => ((purePath.all history).extend [.q]).join (enter node)⟩

theorem Model.lam (value : Model table mode ((dom, zoneOf mode) :: ctx) body cod) :
    Model table mode ctx (.lam .o body) (.arr dom cod extra) := by
  obtain ⟨child, guarded, model⟩ := value
  refine ⟨.lam (rank table dom) (zoneOf mode) child, .lam guarded, ?_⟩
  intro term mark focus addr log input node marked depth context
  have domain : (mark.binding addr).1 = rank table dom := by simp [Mark.binding, marked]
  have lt : rank table dom < rank table (.arr dom cod extra) := by rw [rank]; omega
  have le : rank table cod ≤ rank table (.arr dom cod extra) := by rw [rank]; omega
  have result (bind : Bound focus table dom addr log input) :=
    model focus (.body :: addr) log input (by rw [sub_cons, node]; rfl) (by simp [Mark.atAddr, marked])
      (by simpa [argDepth] using depth) (context.body bind (by cases mode <;> simp_all [zoneOf]))
  apply unfoldHolds.mpr
  refine .fn node domain (.pure (fun _ => .refl)) (fun zero => ⟨zero, rfl, fun _ => .refl⟩) ?_ ?_
  · intro front history entry
    have bind := exposed domain (entry.back lt) (fun zero =>
      ⟨(entry.quiet (.inr zero)).same.symm, fun _ => ((entry.quiet (.inr zero)).all _).reverse⟩)
    exact Plan.lambda node entry.run ((result bind).read _ _ (entry.inside node le))
  intro site caller history route top argument
  apply (shiftRank le).mpr
  apply result
  apply supplied domain lt route top
  intro ticket other vary
  simpa only [BelowRank, lt, ↓reduceIte] using argument ticket other vary

theorem Head.applyArgs {args : List Term} {head : Term}
    (value : Head focus level (fnAt root args.length) log input)
    (node : term.sub root = some (args.foldl Term.app head)) (le : lower ≤ level)
    (children : ∀ index, index < args.length → ∀ base history,
      Path focus level (up (armAt root (args.length - 1 - index)) (.outside :: log)) (up [] [] base) input history →
      Plan focus base history) : Head focus lower root log input := by
  cases value with
  | @neutral base ticket arity output route earlier =>
    refine .neutral (base := base) (ticket := ticket) (arity := arity + args.length) (output := output) ?_ ?_
    · have path := (lift (focus := focus) (lower := level) (input := input)
        (TapeData.spine (log := log) node).2).join (route.extend (qs args.length))
      rw [show qs (arity + args.length) = qs arity ++ qs args.length from TapePath.Nullary.plus _ _]
      simpa [pad, down, up] using path.lowerTo le
    intro index lt
    by_cases old : index < arity
    · exact earlier index old
    let offset := index - arity
    let later := args.length - 1 - offset
    have len : args.length = offset + 1 + later := by unfold later offset; omega
    have first : Path focus level (up (armAt root later) (.outside :: log))
        (down (.fn :: fnAt root later) log [.p .outside]) input input := .pure (fun _ => redirect.reverse)
    have part := lift (focus := focus) (lower := level) (input := input) (TapeData.partialAt (log := log) node len)
    have path := first.join ((part.extend [.p .outside]).join (route.extend (TapeData.qs offset ++ [Item.p .outside])))
    apply children offset (by omega)
    rw [show index = arity + offset by unfold offset; omega]
    unfold Request
    rw [show TapeData.qs (arity + offset) = qs arity ++ qs offset from TapePath.Nullary.plus _ _]
    simpa [pad, down, up, armAt, later] using path

theorem Model.app (function : Model table mode ctx fn (.arr dom cod extra))
    (argument : Model table true (restrict table dom ctx) arg dom) : Model table mode ctx (.app fn arg) cod := by
  obtain ⟨left, guardLeft, modelLeft⟩ := function
  obtain ⟨right, guardRight, modelRight⟩ := argument
  rw [guards_restrict] at guardRight
  refine ⟨.app (rank table dom) left right, .app guardLeft guardRight, ?_⟩
  intro term mark focus addr log input node marked depth context
  have value := modelLeft focus (.fn :: addr) log input (by rw [sub_cons, node]; rfl)
    (by simp [Mark.atAddr, marked]) (by simpa [argDepth] using depth) context.fn
  have argumentAt (ticket other) (vary : Vary focus (rank table dom) addr input other) :=
    modelRight focus (.arg :: addr) (ticket :: log) other (by rw [sub_cons, node]; rfl)
      (by simp [Mark.atAddr, marked]) (by simp) ((context.limit dom vary).arg ticket)
  have lt : rank table dom < rank table (.arr dom cod extra) := by rw [rank]; omega
  have le : rank table cod ≤ rank table (.arr dom cod extra) := by rw [rank]; omega
  cases unfoldHolds.mp value with
  | neutral head =>
    apply unfoldHolds.mpr
    apply ValueAt.neutral
    apply Head.applyArgs (args := [arg]) (head := fn) head node le
    intro index _ base history path
    simp [armAt, fnAt] at path
    apply (argumentAt .outside input (.inr (fun _ => rfl))).read base history
    refine ⟨path.run.reverse, ?_⟩
    intro why
    have high : focus.rank < rank table dom := why.resolve_right (by simp [argDepth])
    have purePath := path.strict (Nat.lt_trans high lt)
    exact ⟨purePath.same.symm, fun _ => (purePath.all _).reverse⟩
  | @fn _ _ _ _ _ _ target captured reached _ lam _ route top _ result =>
    have child := result addr log input route top (fun ticket other vary => by
      simpa only [BelowRank, lt, ↓reduceIte] using argumentAt ticket other vary)
    have invoke := (Path.pure (focus := focus) (input := input) (level := rank table (.arr dom cod extra))
      (fun _ => descend (log := log) node)).join ((route.extend [.q]).join (.pure (fun _ => enter lam)))
    apply ((shiftRank le).mp child).prepend (invoke.lowerTo le)
    intro zero
    obtain ⟨depth, purePath⟩ := top (by simpa [argDepth] using zero)
    exact ⟨by simpa [argDepth] using depth, purePath.same,
      fun _ => (descend node).join (((purePath.all _).extend [.q]).join (enter lam))⟩

end LSL.Source.Scott.StackRoute
