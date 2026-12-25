import Formalization.StackEnv

namespace LSL.Source.Scott.StackRoute

open TapeEnv Environment TapeData

variable {term : Term} {mark : Mark} {focus : Focus term mark} {table : Table} {ctx : Context}
  {input output : Stack} {level lower : Nat} {root addr : Addr} {log env : List Exit} {ty dom cod : Ranked}
  {mode : Bool} {extra : Nat} {zone : Zone} {body fn arg : Term} {front : List Item}

def portGuards (table : Table) (ctx : Context) (ports : Nat) : Guards :=
  match ports with
  | 0 => guards table ctx
  | count + 1 => guards table ctx ++ List.replicate (count + 1) (0, Zone.glob)

theorem portCons {ports : Nat} : portGuards table ((dom, zone) :: ctx) ports =
    (rank table dom, zone) :: portGuards table ctx ports := by cases ports <;> rfl

theorem portLimit {ports : Nat} : portGuards table (restrict table dom ctx) ports =
    limit (rank table dom) (portGuards table ctx ports) := by
  cases ports with
  | zero => exact guards_restrict _ _ _
  | succ => simp [portGuards, guards_restrict, limit, List.map_replicate]

def OpenAt (ports : Nat) (ctx : Context) (addr : Addr) :=
  ∀ key < ports, binder addr (ctx.length + key) = .inl key

theorem OpenAt.limit {ports} (openAt : OpenAt ports ctx addr) (ty : Ranked) :
    OpenAt ports (restrict table ty ctx) addr := by simpa [OpenAt, restrict] using openAt

theorem OpenAt.underBinder {ports} (openAt : OpenAt ports ctx addr) :
    OpenAt ports ((dom, zone) :: ctx) (.body :: addr) := by
  intro key lt; simpa [Nat.succ_add, binder] using openAt key lt

def Interp (table : Table) (mode : Bool) (ctx : Context) (code : Term) (ty : Ranked) (decoration : Mark) (ports : Nat := 0) :=
  ∀ {term : Term} {mark : Mark} (focus : Focus term mark) root log input,
    term.sub root = some code → mark.atAddr root = some decoration →
    (mode = false → argDepth root = 0) → OpenAt ports ctx root → ContextAt focus table ctx root log input → Holds focus table ty root log input

def Model (table : Table) (mode : Bool) (ctx : Context) (code : Term) (ty : Ranked) (ports : Nat := 0) :=
  ∃ decoration, Guarded (portGuards table ctx ports) code decoration ∧ Interp table mode ctx code ty decoration ports

variable {ports : Nat}

theorem Model.port {key : Nat} (lt : key < ports) : Model table mode ctx (.var (ctx.length + key) []) ty ports := by
  refine ⟨.var, .var (r := 0) (zone := .glob) ?_ (by decide), ?_⟩
  · cases ports with
    | zero => omega
    | succ =>
      rw [portGuards, List.getElem?_append_right (by simp [guards])]
      simp [guards, lt]
  · intro term mark focus addr log input node _ _ scope _
    exact freePort node (scope key lt)

theorem Model.var {index : Nat} (found : ctx[index]? = some (ty, zone)) (visible : zone ≠ .hid) :
    Model table mode ctx (.var index []) ty ports := by
  refine ⟨.var, .var (r := rank table ty) (zone := zone) ?_ visible, ?_⟩
  · have lt := (List.getElem?_eq_some_iff.mp found).choose
    cases ports with
    | zero => simp [portGuards, guards, found]
    | succ => rw [portGuards, List.getElem?_append_left (by simpa [guards] using lt)]; simp [guards, found]
  intro term mark focus addr log input node _ _ _ context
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

theorem Model.lam (value : Model table mode ((dom, zoneOf mode) :: ctx) body cod ports) :
    Model table mode ctx (.lam .o body) (.arr dom cod extra) ports := by
  obtain ⟨child, guarded, model⟩ := value
  rw [portCons] at guarded
  refine ⟨.lam (rank table dom) (zoneOf mode) child, .lam guarded, ?_⟩
  intro term mark focus addr log input node marked depth scope context
  have domain : (mark.binding addr).1 = rank table dom := by simp [Mark.binding, marked]
  have lt : rank table dom < rank table (.arr dom cod extra) := by rw [rank]; omega
  have le : rank table cod ≤ rank table (.arr dom cod extra) := by rw [rank]; omega
  have result (bind : Bound focus table dom addr log input) :=
    model focus (.body :: addr) log input (by rw [sub_cons, node]; rfl) (by simp [Mark.atAddr, marked])
      (by simpa [argDepth] using depth) scope.underBinder (context.body bind (by cases mode <;> simp_all [zoneOf]))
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
  | stop halt =>
    apply Head.stop
    intro tail
    have spine := lift (focus := focus) (lower := level) (input := input) (TapeData.spine (log := log) node).2
    exact (spine.run.extend tail).predict (halt _)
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

theorem Model.app (function : Model table mode ctx fn (.arr dom cod extra) ports)
  (argument : Model table true (restrict table dom ctx) arg dom ports) : Model table mode ctx (.app fn arg) cod ports := by
  obtain ⟨left, guardLeft, modelLeft⟩ := function
  obtain ⟨right, guardRight, modelRight⟩ := argument
  rw [portLimit] at guardRight
  refine ⟨.app (rank table dom) left right, .app guardLeft guardRight, ?_⟩
  intro term mark focus addr log input node marked depth scope context
  have value := modelLeft focus (.fn :: addr) log input (by rw [sub_cons, node]; rfl)
    (by simp [Mark.atAddr, marked]) (by simpa [argDepth] using depth) scope context.fn
  have argumentAt (ticket other) (vary : Vary focus (rank table dom) addr input other) :=
    modelRight focus (.arg :: addr) (ticket :: log) other (by rw [sub_cons, node]; rfl)
      (by simp [Mark.atAddr, marked]) (by simp) (scope.limit dom) ((context.limit dom vary).arg ticket)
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
