import Formalization.TapeData

namespace LSL.Source.Scott.TapeData

open Environment

variable {term : Term} {mark : Mark} {table : Table} {ctx : Context} {ty dom cod : Ranked}
  {root : Addr} {log : List Exit} {zone : Zone} {extra slot tag : Nat} {layout : Layout}
  {types : List Ranked} {args : List Term}

def Env (term : Term) (mark : Mark) (table : Table) (ctx : Context) (root : Addr) (log : List Exit) :=
  ∀ (index : Nat) ty zone, ctx[index]? = some (ty, zone) → ∃ source saved captured,
    binder root index = .inr source ∧ log = saved ++ captured ∧
    List.length saved = argDepth root - argDepth source ∧ Binding term mark table ty source captured

theorem Env.fn (env : Env term mark table ctx root log) : Env term mark table ctx (.fn :: root) log :=
  fun index => env index

theorem Env.spine (env : Env term mark table ctx root log) (count) : Env term mark table ctx (fnAt root count) log := by
  induction count with
  | zero => exact env
  | succ _ ih => exact ih.fn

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

theorem Env.patterns (env : Env term mark table ctx root log)
    (binds : ∀ (index : Nat) ty, types[index]? = some ty → Binding term mark table ty (bodyAt index root) log) :
    Env term mark table (types.reverse.map (fun field => (field, Zone.loc)) ++ ctx) (bodyAt types.length root) log := by
  induction types generalizing root ctx with
  | nil => exact env
  | cons field rest ih =>
    simp only [List.reverse_cons, List.map_append, List.append_assoc, List.length_cons, bodyAt]
    exact ih (env.body (binds 0 field rfl) .loc) (fun index ty found => binds (index + 1) ty found)

variable {fn arg body : Term}

def Interprets (table : Table) (ctx : Context) (code : Term) (ty : Ranked) (decoration : Mark) :=
  ∀ (term : Term) (mark : Mark) root log, term.sub root = some code → mark.atAddr root = some decoration →
    Env term mark table ctx root log → Real term mark table ty root log

def wrap : List Nat → Mark → Mark
  | [], child => child
  | value :: rest, child => .lam value .loc (wrap rest child)

mutual
inductive RankedCode (table : Table) : Context → Term → Ranked → Mark → Prop where
  | var {ctx : Context} {index : Nat} {ty : Ranked} {zone : Zone} : ctx[index]? = some (ty, zone) → zone ≠ .hid → RankedCode table ctx (.var index []) ty .var
  | lam {ctx dom zone body cod child extra : _} : RankedCode table ((dom, zone) :: ctx) body cod child →
      RankedCode table ctx (.lam .o body) (.arr dom cod extra) (.lam (rank table dom) zone child)
  | app {ctx dom cod extra fn arg left right : _} : RankedCode table ctx fn (.arr dom cod extra) left →
      RankedCode table (restrict table dom ctx) arg dom right → RankedCode table ctx (.app fn arg) cod (.app (rank table dom) left right)
  | imported {ctx code ty child : _} : RankedCode table [] code ty child → RankedCode table ctx code ty child
  | con {ctx : Context} {slot tag : Nat} {layout : Layout} {types : List Ranked} {args : List Term}
      {decoration child : Mark} : table[slot]? = some layout → layout.fields[tag]? = some types →
      types.length = args.length → decoration.atAddr (fnAt [] args.length) = some
        (wrap (List.replicate args.length 0) (wrap (List.replicate layout.fields.length 0) child)) →
      (∀ (index : Nat) field, types[index]? = some field → RankedChild table (restrict table field ctx) field []
        ((args.foldl Term.app (constructor layout.fields.length tag args.length)).sub (armAt [] (args.length - 1 - index)))
        (decoration.atAddr (armAt [] (args.length - 1 - index)))) →
      RankedCode table ctx (args.foldl Term.app (constructor layout.fields.length tag args.length)) (.data slot) decoration
  | choose {ctx : Context} {slot : Nat} {layout : Layout} {test : Term} {selector decoration : Mark}
      {args : List Term} {ty : Ranked} : table[slot]? = some layout →
      rank table ty ≤ rank table (.data slot) → RankedCode table ctx test (.data slot) selector →
      layout.fields.length = args.length → decoration.atAddr (fnAt [] args.length) = some selector →
      (∀ (index : Nat) fields, layout.fields[index]? = some fields →
        RankedChild table (branchContext table ty fields ctx) ty fields
          ((args.foldl Term.app test).sub (armAt [] (args.length - 1 - index)))
          (decoration.atAddr (armAt [] (args.length - 1 - index)))) →
      RankedCode table ctx (args.foldl Term.app test) ty decoration

inductive RankedChild (table : Table) : Context → Ranked → List Ranked → Option Term → Option Mark → Prop where
  | intro {ctx : Context} {ty : Ranked} {fields : List Ranked} {code : Term} {child : Mark} :
      RankedCode table ctx code ty child → RankedChild table ctx ty fields (some (lambdas fields.length code))
        (some (wrap (fields.map (rank table)) child))
end

def MeaningAt (table : Table) (ctx : Context) (code : Term) (ty : Ranked) (child : Mark) :=
  RankedCode table ctx code ty child ∧ Interprets table ctx code ty child

def Models (table : Table) (ctx : Context) (code : Term) (ty : Ranked) :=
  ∃ decoration, Guarded (guards table ctx) code decoration ∧ MeaningAt table ctx code ty decoration

theorem Models.var {index : Nat} (found : ctx[index]? = some (ty, zone)) (visible : zone ≠ .hid) :
    Models table ctx (.var index []) ty := by
  refine ⟨.var, .var (r := rank table ty) (zone := zone) (by simp [guards, found]) visible, .var found visible, ?_⟩
  intro term mark addr log node _ env
  obtain ⟨_, _, _, hit, rfl, len, binding⟩ := env index _ _ found
  exact binding addr index _ node hit len

theorem Models.lam (value : Models table ((dom, zone) :: ctx) body cod) :
    Models table ctx (.lam .o body) (.arr dom cod extra) := by
  obtain ⟨child, guarded, ranked, model⟩ := value
  refine ⟨.lam (rank table dom) zone child, .lam guarded, .lam ranked, ?_⟩
  intro term mark addr log node marked env
  have domain : (mark.binding addr).1 = rank table dom := by simp [Mark.binding, marked]
  have lt : rank table dom < rank table (.arr dom cod extra) := by rw [rank]; omega
  have le : rank table cod ≤ rank table (.arr dom cod extra) := by rw [rank]; omega
  apply unfoldReal.mpr
  refine .fn node domain .refl (readLambda node ?_) ?_
  · intro front path
    have bind := externalBinding path domain (Nat.le_of_lt lt)
    have result := model term mark (.body :: addr) log (by rw [sub_cons, node]; rfl)
      (by simp [Mark.atAddr, marked]) (env.body bind zone)
    exact result.read _ (((path.extend [.q] (by simp [TapeEnv.Small, SelfBool.Bounded, tapeExits])).join
      (TapeEnv.enter node)).lowerTo le)
  intro site caller call argument
  have bind : Binding term mark table dom addr log := by
    intro occ index saved use bound len
    have supplied := argument ⟨occ, saved⟩
    simp only [Below, lt, ↓reduceIte] at supplied
    exact supplied.prepend (call.fetch use bound len (fun _ _ => Nat.le_of_eq domain.symm) (Nat.le_of_lt lt)
      (by rw [domain]; omega))
  exact (shift le).mpr (model term mark (.body :: addr) log (by rw [sub_cons, node]; rfl)
    (by simp [Mark.atAddr, marked]) (env.body bind zone))

theorem Models.app (function : Models table ctx fn (.arr dom cod extra))
    (argument : Models table (restrict table dom ctx) arg dom) : Models table ctx (.app fn arg) cod := by
  obtain ⟨left, guardLeft, rankLeft, modelLeft⟩ := function
  obtain ⟨right, guardRight, rankRight, modelRight⟩ := argument
  rw [guards_restrict] at guardRight
  refine ⟨.app (rank table dom) left right, .app guardLeft guardRight, .app rankLeft rankRight, ?_⟩
  intro term mark addr log node marked env
  have value := modelLeft term mark (.fn :: addr) log (by rw [sub_cons, node]; rfl)
    (by simp [Mark.atAddr, marked]) env.fn
  cases unfoldReal.mp value with
  | neutral head =>
    apply unfoldReal.mpr
    apply Layer.neutral
    have outputLe : rank table cod ≤ rank table (.arr dom cod extra) := by rw [rank]; omega
    have inputLe : rank table dom ≤ rank table (.arr dom cod extra) := by rw [rank]; omega
    apply Neutral.applySpine (args := [arg]) (head := fn) node head outputLe
    intro index lt front path
    have input := modelRight term mark (.arg :: addr) (.outside :: log) (by rw [sub_cons, node]; rfl)
      (by simp [Mark.atAddr, marked]) ((env.limit dom).arg .outside)
    exact input.read front (by simpa [armAt, fnAt] using path.lowerTo inputLe)
  | @fn _ _ _ _ _ target captured _ lam _ route _ result =>
    have call : TapeEnv.Call term mark (rank table (.arr dom cod extra)) addr target log captured := ⟨⟨_, _, lam⟩, route⟩
    have lt : rank table dom < rank table (.arr dom cod extra) := by rw [rank]; omega
    have le : rank table cod ≤ rank table (.arr dom cod extra) := by rw [rank]; omega
    apply Real.prepend _ ((call.invoke node lam).lowerTo le)
    apply (shift le).mp
    apply result addr log call
    intro ticket
    simp only [Below, lt, ↓reduceIte]
    exact modelRight term mark (.arg :: addr) _ (by rw [sub_cons, node]; rfl) (by simp [Mark.atAddr, marked])
      ((env.limit dom).arg ticket)

variable {base : Guards} {levels : List Nat} {child : Mark}

theorem wrapGuard (ok : Guarded (levels.reverse.map (fun value => (value, Zone.loc)) ++ base) body child) :
    Guarded base (lambdas levels.length body) (wrap levels child) := by
  induction levels generalizing base with
  | nil => exact ok
  | cons value rest ih =>
    simp only [List.reverse_cons, List.map_append, List.append_assoc] at ok
    exact .lam (ih ok)

theorem wrapAt (placed : mark.atAddr root = some (wrap levels child)) :
    mark.atAddr (bodyAt levels.length root) = some child ∧
    ∀ (index : Nat) value, levels[index]? = some value → (mark.binding (bodyAt index root)).1 = value := by
  induction levels generalizing root with
  | nil => exact ⟨placed, by simp⟩
  | cons value rest ih =>
    obtain ⟨last, lookup⟩ := ih (root := .body :: root) (by simp [Mark.atAddr, placed, wrap])
    refine ⟨last, ?_⟩
    intro index rank found
    cases index with
    | zero => simp at found; simp [Mark.binding, bodyAt, placed, wrap, found]
    | succ index => exact lookup index _ found

def Entry {α : Type} (base : Guards) (threshold : α → Nat) (spec : α → Term → Mark → Prop)
    (key : α) (code : Term) := ∃ decoration, Guarded (limit (threshold key) base) code decoration ∧ spec key code decoration

theorem bundle {α : Type} {keys : List α} {threshold : α → Nat} {spec : α → Term → Mark → Prop}
    (parts : PairwiseOn (Entry base threshold spec) keys args) (guarded : Guarded base body child) :
    keys.length = args.length ∧ ∃ decoration, Guarded base (args.foldl Term.app body) decoration ∧
      ∀ (term : Term) (mark : Mark) root, term.sub root = some (args.foldl Term.app body) →
        mark.atAddr root = some decoration → mark.atAddr (fnAt root args.length) = some child ∧
        ∀ (index : Nat) key, keys[index]? = some key → ∃ code arm,
          term.sub (armAt root (args.length - 1 - index)) = some code ∧
          mark.atAddr (armAt root (args.length - 1 - index)) = some arm ∧ spec key code arm := by
  induction parts generalizing body child with
  | nil => exact ⟨rfl, child, guarded, fun _ _ _ _ placed => ⟨placed, by simp⟩⟩
  | @cons key item rest more first _ ih =>
    obtain ⟨head, ok, property⟩ := first
    obtain ⟨len, decoration, good, lookup⟩ := ih (.app guarded ok)
    refine ⟨by simp [len], decoration, good, ?_⟩
    intro term mark addr node placed
    obtain ⟨parent, tail⟩ := lookup term mark addr node placed
    have app := (Environment.descend (root := addr) (head := .app body item) (args := more) (t := term) node ⟨[], [], []⟩).1
    refine ⟨by simp [fnAt, Mark.atAddr, parent], ?_⟩
    intro index value found
    cases index with
    | zero =>
      simp at found; subst value
      exact ⟨item, head, by simp [armAt, sub_cons, app, Term.child], by simp [armAt, Mark.atAddr, parent], property⟩
    | succ index =>
      rw [show (item :: more).length - 1 - (index + 1) = more.length - 1 - index by simp; omega]
      exact tail index value found

theorem Models.con (found : table[slot]? = some layout) (row : layout.fields[tag]? = some types)
    (stored : Stored table layout)
    (parts : PairwiseOn (Entry (guards table ctx) (rank table)
      (fun field code decoration => MeaningAt table (restrict table field ctx) code field decoration)) types args) :
    Models table ctx (args.foldl Term.app (constructor layout.fields.length tag args.length)) (.data slot) := by
  have valid := (List.getElem?_eq_some_iff.mp row).choose
  obtain ⟨child, ok⟩ := constructor_body_guard (guards table ctx) layout.fields.length tag args.length valid
  let zeros := fun num => List.replicate num 0
  have guardCtor : Guarded (guards table ctx) (constructor layout.fields.length tag args.length)
      (wrap (zeros args.length) (wrap (zeros layout.fields.length) child)) := by
    have wrapped := wrapGuard (levels := zeros args.length) (base := guards table ctx)
      (wrapGuard (levels := zeros layout.fields.length) (child := child)
        (body := Formation.inner layout.fields.length tag args.length) (by simpa [zeros, Formation.inner, Formation.args] using ok))
    simpa [constructor, Formation.inner, Formation.args, zeros] using wrapped
  obtain ⟨len, decoration, guarded, positions⟩ := bundle parts guardCtor
  obtain ⟨head, children⟩ := positions _ decoration [] rfl rfl
  refine ⟨decoration, guarded, .con found row len head ?_, ?_⟩
  · intro index field entry
    obtain ⟨code, arm, sub, marked, ranked, _⟩ := children index field entry
    rw [sub, marked]; exact .intro ranked
  intro term mark addr log node placed env
  obtain ⟨start, fields⟩ := positions term mark addr node placed
  obtain ⟨inner, slots⟩ := wrapAt start
  simp only [zeros, List.length_replicate] at inner
  have form : Form term mark table slot addr layout tag types args := by
    refine ⟨found, row, len, stored, node, (wrapAt inner).2 tag 0 (by simp [valid]), ?_⟩
    intro index later eq
    unfold Formation.slot; rw [← Formation.fnSplit, ← eq]
    have lt : index < args.length := by omega
    exact slots index 0 (by simp [zeros, lt])
  apply unfoldReal.mpr
  refine .con form .refl ?_
  intro index field entry ticket
  obtain ⟨_, _, sub, atField, _, model⟩ := fields index field entry
  exact (shift (form.bound entry)).mpr (model term mark _ _ sub atField (((env.spine _).limit field).arg ticket))

def Arm (table : Table) (ctx : Context) (result : Ranked) (fields : List Ranked) (code : Term) (decoration : Mark) :=
  ∃ body child, code = lambdas fields.length body ∧ decoration = wrap (fields.map (rank table)) child ∧
    MeaningAt table (branchContext table result fields ctx) body result child

theorem armEntry (model : Models table (branchContext table ty types ctx) body ty) :
    Entry (guards table ctx) (fun _ => rank table ty) (Arm table ctx ty) types (lambdas types.length body) := by
  obtain ⟨child, guarded, interp⟩ := model
  refine ⟨wrap (types.map (rank table)) child, ?_, body, child, rfl, rfl, interp⟩
  rw [← guards_restrict]
  have ok := wrapGuard (levels := types.map (rank table)) (base := guards table (restrict table ty ctx))
    (body := body) (child := child) (by simpa [branchContext, guards, List.map_reverse, Function.comp_def] using guarded)
  simpa using ok

theorem readPatterns {level : Nat} (node : term.sub root = some (lambdas types.length body))
    (ranks : ∀ (index : Nat) field, types[index]? = some field →
      (mark.binding (bodyAt index root)).1 = rank table field ∧ rank table field ≤ level)
    (result : (∀ (index : Nat) field, types[index]? = some field →
      Binding term mark table field (bodyAt index root) log) →
      Reads term mark level (bodyAt types.length root) log) : Reads term mark level root log := by
  induction types generalizing root with
  | nil => exact result (by simp)
  | cons field rest ih =>
    change term.sub root = some (.lam .o (lambdas rest.length body)) at node
    apply readLambda node
    intro front path
    have domain := ranks 0 field rfl
    have first := externalBinding path domain.1 domain.2
    have next := (path.extend [.q] (by simp [TapeEnv.Small, SelfBool.Bounded, tapeExits])).join (TapeEnv.enter node)
    refine ih (root := .body :: root) (by rw [sub_cons, node]; rfl)
      (fun index ty entry => ranks (index + 1) ty entry) ?_ _ next
    intro bindings
    apply result
    intro index ty entry
    cases index with
    | zero => simp at entry; subst ty; exact first
    | succ index => exact bindings index ty entry

theorem Models.choose {test} (found : table[slot]? = some layout) (stored : Stored table layout)
    (scrut : Models table ctx test (.data slot))
    (parts : PairwiseOn (Entry (guards table ctx) (fun _ => rank table ty) (Arm table ctx ty)) layout.fields args)
    (le : rank table ty ≤ rank table (.data slot)) : Models table ctx (args.foldl Term.app test) ty := by
  obtain ⟨selector, guardTest, ranked, interpret⟩ := scrut
  obtain ⟨count, decoration, guardAll, positions⟩ := bundle parts guardTest
  obtain ⟨head, children⟩ := positions _ decoration [] rfl rfl
  refine ⟨decoration, guardAll, .choose found le ranked count head ?_, ?_⟩
  · intro index fields entry
    obtain ⟨_, _, sub, marked, body, child, rfl, rfl, checked, _⟩ := children index fields entry
    rw [sub, marked]; exact .intro checked
  intro term mark addr log node placed env
  obtain ⟨marked, arms⟩ := positions term mark addr node placed
  have sub := (Environment.descend node ⟨[], [], []⟩).1
  rcases view (interpret term mark _ _ sub marked (env.spine _)) with neutral | ⟨actual, tag, fields, key, value⟩
  · apply unfoldReal.mpr
    apply Layer.neutral
    apply Neutral.applySpine node neutral le
    intro tag lt
    have valid : tag < layout.fields.length := by rw [count]; exact lt
    have row := List.getElem?_eq_getElem valid
    obtain ⟨_, _, handlerNode, handlerMark, body, child, rfl, rfl, _, branch⟩ := arms tag _ row
    obtain ⟨atBody, ranks⟩ := wrapAt handlerMark
    rw [List.length_map] at atBody
    apply readPatterns (table := table) (types := layout.fields[tag]) handlerNode
    · intro index field entry
      refine ⟨ranks index _ (by simp [entry]), ?_⟩
      simpa [rank, found] using stored _ (List.mem_of_getElem? row) field (List.mem_of_getElem? entry)
    intro bindings front path
    have localEnv := (((env.spine (args.length - 1 - tag)).limit ty).arg .outside).patterns bindings
    exact (branch term mark _ _ (enterFields handlerNode ⟨[], [], []⟩).1 atBody localEnv).read front (path.lowerTo le)
  cases found.symm.trans value.found
  have lt := (List.getElem?_eq_some_iff.mp value.row).choose
  let later := args.length - 1 - tag
  have width : args.length = tag + 1 + later := by unfold later; omega
  obtain ⟨_, _, handlerNode, handlerMark, body, child, rfl, rfl, _, branch⟩ := arms tag fields value.row
  obtain ⟨atBody, ranks⟩ := wrapAt handlerMark
  rw [List.length_map] at atBody
  have route := value.openBranch node width count.symm handlerNode
  apply Real.prepend _ (route.lowerTo le)
  apply branch term mark _ _ (enterFields handlerNode ⟨[], [], []⟩).1 atBody
  apply Env.patterns (((env.spine later).limit ty).arg key)
  intro index field entry
  exact value.bind node width handlerNode entry (ranks index _ (by simp [entry]))

private theorem fieldParts {scope : Scope} {expressions} {go : Expr → Option Term}
    (check : Fields scope ctx expressions types)
    (sub : ∀ {mode ctx expr ty code}, Checks scope mode ctx expr ty → go expr = some code → Models scope.table ctx code ty)
    (built : expressions.mapM go = some args) :
    PairwiseOn (Entry (guards scope.table ctx) (rank scope.table)
      (fun field code decoration => MeaningAt scope.table (restrict scope.table field ctx) code field decoration)) types args := by
  induction expressions generalizing types args with
  | nil => cases check; cases built; exact .nil
  | cons _ _ ih =>
    cases check with
    | cons first rest =>
      simp [List.mapM_cons, Option.bind_eq_some_iff] at built
      obtain ⟨_, node, _, tail, rfl⟩ := built
      obtain ⟨decoration, guarded, model⟩ := sub first node
      rw [guards_restrict] at guarded
      exact .cons ⟨decoration, guarded, model⟩ (ih rest tail)

private theorem arityEq {params signature} (first : FitsArgs table params signature types) :
    signature.length = types.length := by
  induction signature generalizing types with
  | nil => cases first; rfl
  | cons _ _ next => cases first with | cons _ tail => exact congrArg Nat.succ (next tail)

private theorem branchParts {scope : Scope} {expressions rows signatures} {go : Expr → Option Term}
    (check : Branches scope ctx ty expressions rows)
    (fits : PairwiseOn (FitsArgs scope.table layout.args) signatures rows)
    (sub : ∀ {mode ctx expr ty code}, Checks scope mode ctx expr ty → go expr = some code → Models scope.table ctx code ty)
    (built : (signatures.zip expressions).mapM (fun pair => do
      return lambdas pair.1.length (← go pair.2)) = some args) :
    PairwiseOn (Entry (guards scope.table ctx) (fun _ => rank scope.table ty) (Arm scope.table ctx ty)) rows args := by
  induction fits generalizing expressions args with
  | nil => cases check; cases built; exact .nil
  | @cons signature fields _ _ first _ ih =>
    cases check with
    | cons branch rest =>
      have len := arityEq first
      simp [List.mapM_cons, Option.bind_eq_some_iff, len] at built
      obtain ⟨_, ⟨_, node, rfl⟩, _, tail, rfl⟩ := built
      exact .cons (armEntry (sub branch node)) (ih rest tail)

private def offset (group : Option Nat) := group.elim 0 (· + 1)

private theorem mapSize {expressions : List Expr} {go : Expr → Option Term}
    (result : expressions.mapM go = some args) : expressions.length = args.length := by
  induction expressions generalizing args with
  | nil => cases result; rfl
  | cons _ _ ih =>
    simp [List.mapM_cons, Option.bind_eq_some_iff] at result
    obtain ⟨_, _, _, tail, rfl⟩ := result
    exact congrArg Nat.succ (ih tail)

private theorem rowsSize {params signatures rows} (fits : PairwiseOn (FitsArgs table params) signatures rows) :
    signatures.length = rows.length := by
  induction fits with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem fundamental {decls} (ok : TableOK decls table) {library fuel group params recursive mode expr code}
    (checked : Checks ⟨table, params, recursive, exports table (library.drop (offset group))⟩ mode ctx expr ty)
    (built : compile decls library fuel group expr = some code) : Models table ctx code ty := by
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
      obtain ⟨decoration, guardBody, ranked, model⟩ := ih (group := some (resolveGroup group index)) check built
      refine ⟨decoration, guardBody.weaken (guards table _), .imported ranked, ?_⟩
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
    | @con _ _ family _ tag fields slot layout types found same _ entry check =>
      obtain ⟨decl, lookup, _, _, fits, stored⟩ := ok layout (List.mem_of_getElem? found)
      rw [same] at lookup
      cases shape : decl.constructors[tag]? with
      | none => simp [lookup, shape] at built
      | some signature =>
        by_cases len : signature.length = fields.length
        · cases result : fields.mapM (compile decls library fuel group) with
          | none => simp [lookup, guard, result] at built
          | some values =>
            simp [lookup, shape, len, guard, result] at built
            subst code
            have parts := fieldParts check (fun h eq => ih h eq) result
            rw [mapSize result, rowsSize fits]
            exact Models.con found entry stored parts
        · simp [lookup, shape, len, guard] at built; cases built
    | @cases _ _ scrut _ branches slot layout _ family test found same _ check le =>
      obtain ⟨decl, lookup, _, _, fits, stored⟩ := ok layout (List.mem_of_getElem? found)
      rw [same] at lookup
      by_cases len : decl.constructors.length = branches.length
      · simp [lookup, len, guard, Option.bind_eq_some_iff] at built
        obtain ⟨_, arms, _, selector, rfl⟩ := built
        exact Models.choose found stored (ih test selector)
          (branchParts (layout := layout) check fits (fun h eq => ih h eq) arms) le
      · simp [lookup, len, guard] at built; cases built

theorem closed {decls library fuel expr} (ok : TableOK decls table)
    (checked : Checks ⟨table, [], [], exports table library⟩ false [] expr ty)
    (built : compile decls library fuel none expr = some term) :
    ∃ mark, RankedCode table [] term ty mark ∧ Guarded [] term mark ∧ Real term mark table ty [] [] := by
  obtain ⟨decoration, guarded, ranked, model⟩ := fundamental (library := library) (group := none) ok checked built
  exact ⟨decoration, ranked, guarded, model term decoration [] [] rfl rfl (by intro index ty zone found; simp at found)⟩

end LSL.Source.Scott.TapeData
