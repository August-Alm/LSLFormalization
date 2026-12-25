import Formalization.StackSource

namespace LSL.Source.Scott.StackRoute

open TapeEnv Environment TapeData

variable {term : Term} {mark : Mark} {focus : Focus term mark} {table : Table} {ctx : Context}
  {input output : Stack} {level : Nat} {root target : Addr} {log captured : List Exit} {ty : Ranked}
  {slot tag index later : Nat} {layout : Layout} {types : List Ranked} {args arms : List Term} {body test : Term}

theorem dispatch (form : Form term mark table slot target layout tag types args)
    (path : Path focus (rank table (.data slot)) (down (fnAt root arms.length) log) (down target captured) input output)
    (node : term.sub root = some (arms.foldl Term.app test)) (width : arms.length = tag + 1 + later)
    (count : arms.length = layout.fields.length)
    (handler : term.sub (armAt root later) = some (lambdas types.length body)) :
    Path focus (rank table (.data slot)) (down root log)
      (down (bodyAt types.length (armAt root later)) (form.key :: log)) input input := by
  let level := focus.rank + 1
  have start := (TapeData.spine (mark := mark) (level := level) (log := log) node).2
  have answer := form.answer (level := level) (log := captured)
  rw [← count, ← form.size] at answer
  have low : Small term mark level (.p form.key :: TapeData.qs types.length) := by
    simpa [Small, TapeBound.Bounded, tapeExits, TapeData.qs, tapeExits_replicate] using form.low (level := level)
  have back := (TapeData.partialAt (mark := mark) (level := level) (log := log) node width).reverse.extend _ low
  have finish := back.join ((TapeEnv.redirect.extend _ smallQ).join (TapeData.through handler).2)
  have loop (history : Stack) (eq : AgreeAt focus (rank table (.data slot)) input history) :
      Run focus (down root log) (down (bodyAt types.length (armAt root later)) (form.key :: log)) history history := by
    obtain ⟨_, _, replay⟩ := path.again eq
    exact (above (Nat.lt_succ_self _) start).join ((replay.run.extend (qs arms.length)).join
      ((above (Nat.lt_succ_self _) answer).join ((replay.run.reverse.extend (TapeData.reply tag form.key types.length)).join
        (above (Nat.lt_succ_self _) finish))))
  exact ⟨loop input (fun _ => rfl), fun _ => rfl, fun history eq => ⟨_, eq, fun _ => rfl, loop history eq⟩⟩

theorem pattern (form : Form term mark table slot target layout tag types args)
    (path : Path focus (rank table (.data slot)) (down (fnAt root arms.length) log) (down target captured) input output)
    (node : term.sub root = some (arms.foldl Term.app test)) (width : arms.length = tag + 1 + later)
    (handler : term.sub (armAt root later) = some (lambdas types.length body))
    (entry : types[index]? = some ty)
    (domain : (mark.binding (bodyAt index (armAt root later))).1 = rank table ty)
    (field : ∀ ticket other, AgreeAt focus (rank table ty) output other → Holds focus table ty
      (armAt target (args.length - 1 - index)) (ticket :: captured) other) :
    Bound focus table ty (bodyAt index (armAt root later)) (form.key :: log) input := by
  intro occ idx saved use bound depth other vary
  have positive : ∀ num addr, argDepth (bodyAt num addr) = argDepth addr := by
    intro num; induction num with
    | zero => intro addr; rfl
    | succ num ih => intro addr; simp [bodyAt, ih, argDepth_body]
  have change := vary.resolve_left (by rw [positive]; simp [armAt, argDepth])
  let ticket := Exit.mk occ saved
  let level := max (focus.rank + 1) (rank table ty)
  have high : focus.rank < level := by unfold level; omega
  have small : Small term mark level [.p ticket] := by
    intro exit mem addr hit
    simp [tapeExits] at mem; subst exit
    simp [ticket, Exit.occ, binderOf, use, bound] at hit; subst addr; rw [domain]; exact Nat.le_max_right _ _
  have lt := (List.getElem?_eq_some_iff.mp entry).choose
  have size : args.length = index + 1 + (args.length - 1 - index) := by have := form.size; omega
  rw [splitLams (index := index) (later := types.length - 1 - index) (by omega)] at handler
  have start := emit (focus := focus) (input := other) (log := form.key :: log) use bound depth domain
  have back := (TapeData.through (mark := mark) (level := level) (log := form.key :: log) handler).2.reverse.extend _ small
  have request : Small term mark level (.p form.key :: (TapeData.qs index ++ [.p ticket])) := by
    have zero := form.low (level := level)
    simp [Small, TapeBound.Bounded, TapeData.qs, tapeExits, tapeExits_append, tapeExits_replicate] at small zero ⊢
    exact ⟨small, zero⟩
  have send := (TapeData.partialAt (mark := mark) (level := level) (log := log) node width).extend _ request
  have turn := (TapeEnv.redirect (term := term) (mark := mark) (level := level) (ticket := form.key)
    (site := fnAt root later) (log := log)).reverse.extend (TapeData.qs index ++ [.p ticket]) (by
      simpa [Small, TapeBound.Bounded, TapeData.qs, tapeExits_append, tapeExits_replicate] using small)
  obtain ⟨result, same, replay⟩ := (path.lowerTo (form.bound entry)).again
    (other := focus.push (bodyAt index (armAt root later)) occ other)
    (fun higher => (change higher).trans (pushAgree domain higher))
  have access := form.field (log := captured) size small
  apply (field (form.fieldKey (args.length - 1 - index) ticket) result same).prepend _ (by simp [Top, armAt, argDepth])
  have bridge := back.join (turn.join send)
  have last := (replay.extend (TapeData.reply tag form.key index ++ [Item.p ticket])).join
    (.pure (fun _ => above high access))
  apply start.join
  apply Path.join (.pure (fun _ => above high bridge))
  simpa [pad, down, TapeData.reply] using last

theorem exposedPatterns {front} (node : term.sub root = some (lambdas types.length body))
    (positive : 0 < argDepth root)
    (ranks : ∀ (index : Nat) field, types[index]? = some field →
      (mark.binding (bodyAt index root)).1 = rank table field ∧ rank table field ≤ level)
    (back : Path focus level (up root log) (up [] [] front) input output)
    (result : (∀ (index : Nat) field, types[index]? = some field → Bound focus table field (bodyAt index root) log input) →
      Readable focus level (bodyAt types.length root) log input) : Plan focus front output := by
  induction types generalizing root front with
  | nil =>
    apply result (by simp) front output
    refine ⟨back.run.reverse, ?_⟩
    intro why
    have purePath := back.strict (why.resolve_right (Nat.ne_of_gt positive))
    exact ⟨purePath.same.symm, fun _ => (purePath.all _).reverse⟩
  | cons field rest ih =>
    change term.sub root = some (.lam .o (lambdas rest.length body)) at node
    have domain := ranks 0 field rfl
    have first := exposed (root := root) domain.1 (back.lowerTo domain.2) (fun zero => False.elim (Nat.ne_of_gt positive zero))
    have next := (Path.pure (focus := focus) (input := input) (level := level)
      (fun _ => (enter (log := log) node).reverse)).join (back.extend [.q])
    apply Plan.lambda node back.run.reverse
    refine ih (root := .body :: root) (by rw [sub_cons, node]; rfl) (by simpa [argDepth] using positive)
      (fun index ty entry => ranks (index + 1) ty entry) next ?_
    intro bindings
    apply result
    intro index ty entry
    cases index with
    | zero => simp at entry; subst ty; exact first
    | succ index => exact bindings index ty entry

variable {mode : Bool} {ports : Nat}

theorem OpenAt.spine (scope : OpenAt ports ctx root) (count : Nat) : OpenAt ports ctx (fnAt root count) := by
  induction count with | zero => exact scope | succ _ ih => exact ih

theorem OpenAt.pattern (scope : OpenAt ports ctx root) (fields : List Ranked) :
    OpenAt ports (branchContext table ty fields ctx) (bodyAt fields.length root) := by
  intro key lt
  have under (count : Nat) (addr : Addr) (idx : Nat) :
      binder (bodyAt count addr) (count + idx) = binder addr idx := by
    induction count generalizing addr idx with
    | zero => simp [bodyAt]
    | succ count ih => rw [bodyAt, Nat.succ_add, ← Nat.add_succ, ih]; rfl
  simp only [branchContext, List.length_append, List.length_map, List.length_reverse, restrict, Nat.add_assoc]
  rw [under]; exact scope key lt

def FieldEntry (table : Table) (ctx : Context) (ports : Nat := 0) := TapeData.Entry (portGuards table ctx ports) (rank table)
  (fun field code decoration => Interp table true (restrict table field ctx) code field decoration ports)

theorem Model.con (found : table[slot]? = some layout) (row : layout.fields[tag]? = some types)
    (stored : Stored table layout) (parts : PairwiseOn (FieldEntry table ctx ports) types args) :
    Model table mode ctx (args.foldl Term.app (constructor layout.fields.length tag args.length)) (.data slot) ports := by
  have valid := (List.getElem?_eq_some_iff.mp row).choose
  obtain ⟨child, ok⟩ := constructor_body_guard (portGuards table ctx ports) layout.fields.length tag args.length valid
  let zeros := fun num => List.replicate num 0
  have guardCtor : Guarded (portGuards table ctx ports) (constructor layout.fields.length tag args.length)
      (wrap (zeros args.length) (wrap (zeros layout.fields.length) child)) := by
    have wrapped := wrapGuard (levels := zeros args.length) (base := portGuards table ctx ports)
      (wrapGuard (levels := zeros layout.fields.length) (child := child)
        (body := Formation.inner layout.fields.length tag args.length) (by simpa [zeros, Formation.inner, Formation.args] using ok))
    simpa [constructor, Formation.inner, Formation.args, zeros] using wrapped
  unfold FieldEntry at parts
  obtain ⟨len, decoration, guarded, positions⟩ := bundle parts guardCtor
  refine ⟨decoration, guarded, ?_⟩
  intro term mark focus addr log input node placed _ scope context
  obtain ⟨start, fields⟩ := positions term mark addr node placed
  obtain ⟨inner, slots⟩ := wrapAt start
  simp only [zeros, List.length_replicate] at inner
  have form : Form term mark table slot addr layout tag types args := by
    refine ⟨found, row, len, stored, node, (wrapAt inner).2 tag 0 (by simp [valid]), ?_⟩
    intro index later eq
    unfold Formation.slot; rw [← Formation.fnSplit, ← eq]
    have lt : index < args.length := by omega
    exact slots index 0 (by simp [zeros, lt])
  apply unfoldHolds.mpr
  refine .con form (.pure (fun _ => .refl)) ?_
  intro index field entry ticket other change
  obtain ⟨_, _, sub, atField, model⟩ := fields index field entry
  exact (shiftRank (form.bound entry)).mpr (model focus _ _ other sub atField (by simp)
    ((scope.limit field).spine _)
    (((context.limit field (.inr change)).spine _).arg ticket))

def BranchEntry (table : Table) (ctx : Context) (ty : Ranked) (ports : Nat := 0) :=
  TapeData.Entry (portGuards table ctx ports) (fun _ => rank table ty) (fun fields code decoration =>
    ∃ body child, code = lambdas fields.length body ∧ decoration = wrap (fields.map (rank table)) child ∧
      Interp table true (branchContext table ty fields ctx) body ty child ports)

theorem branchEntry (model : Model table true (branchContext table ty types ctx) body ty ports) :
  BranchEntry table ctx ty ports types (lambdas types.length body) := by
  obtain ⟨child, guarded, interp⟩ := model
  refine ⟨wrap (types.map (rank table)) child, ?_, body, child, rfl, rfl, interp⟩
  rw [← portLimit]
  have ok := wrapGuard (levels := types.map (rank table)) (base := portGuards table (restrict table ty ctx) ports)
    (body := body) (child := child) (by cases ports <;>
      simpa [portGuards, branchContext, guards, List.map_reverse, Function.comp_def] using guarded)
  simpa using ok

theorem Model.choose (found : table[slot]? = some layout) (stored : Stored table layout)
    (scrut : Model table mode ctx test (.data slot) ports)
    (parts : PairwiseOn (BranchEntry table ctx ty ports) layout.fields arms)
    (le : rank table ty ≤ rank table (.data slot)) : Model table mode ctx (arms.foldl Term.app test) ty ports := by
  obtain ⟨selector, guardTest, interpret⟩ := scrut
  unfold BranchEntry at parts
  obtain ⟨count, decoration, guardAll, positions⟩ := bundle parts guardTest
  refine ⟨decoration, guardAll, ?_⟩
  intro term mark focus addr log input node placed depth scope context
  obtain ⟨marked, branches⟩ := positions term mark addr node placed
  have sub := (Environment.descend node ⟨[], [], []⟩).1
  have depthFn (num) : argDepth (fnAt addr num) = argDepth addr := by
    induction num with | zero => rfl | succ _ ih => simp [fnAt, argDepth_fn, ih]
  have value := interpret focus _ _ input sub marked (by rw [depthFn]; exact depth) (scope.spine _) (context.spine _)
  have outer := context.limit ty (output := input) (.inr (fun _ => rfl))
  cases unfoldHolds.mp value with
  | neutral head =>
    apply unfoldHolds.mpr
    apply ValueAt.neutral
    apply Head.applyArgs head node le
    intro tag lt front history back
    have valid : tag < layout.fields.length := by rw [count]; exact lt
    have row := List.getElem?_eq_getElem valid
    obtain ⟨_, _, handlerNode, handlerMark, body, child, rfl, rfl, branch⟩ := branches tag _ row
    obtain ⟨atBody, ranks⟩ := wrapAt handlerMark
    rw [List.length_map] at atBody
    apply exposedPatterns (table := table) (types := layout.fields[tag]) handlerNode (by simp [armAt, argDepth]) _ back
    · intro bindings base initial entry
      have localEnv := ((outer.spine (arms.length - 1 - tag)).arg .outside).patterns bindings
      have result := branch focus _ _ _ (enterFields handlerNode ⟨[], [], []⟩).1 atBody (by simp)
        (OpenAt.pattern (root := armAt addr (arms.length - 1 - tag)) (scope.spine _) _) localEnv
      exact result.read base initial ⟨entry.run, fun why => entry.quiet
        (why.imp (fun high => Nat.lt_of_lt_of_le high le) id)⟩
    · intro index field entry
      refine ⟨ranks index _ (by simp [entry]), ?_⟩
      simpa [rank, found] using stored _ (List.mem_of_getElem? row) field (List.mem_of_getElem? entry)
  | @con _ _ _ _ target captured reached actual tag fields args form path delayed =>
    cases found.symm.trans form.found
    let later := arms.length - 1 - tag
    have valid := form.valid
    have width : arms.length = tag + 1 + later := by unfold later; omega
    obtain ⟨_, _, handlerNode, handlerMark, body, child, rfl, rfl, branch⟩ := branches tag fields form.row
    obtain ⟨atBody, ranks⟩ := wrapAt handlerMark
    rw [List.length_map] at atBody
    have route := dispatch form path node width count.symm handlerNode
    have positive (num) : 0 < argDepth (bodyAt num (armAt addr later)) := by
      have same (num : Nat) (site : Addr) : argDepth (bodyAt num site) = argDepth site := by
        induction num generalizing site with
        | zero => rfl
        | succ _ ih => simp [bodyAt, ih, argDepth_body]
      rw [same]; simp [armAt, argDepth]
    apply Holds.prepend _ (route.lowerTo le) (fun zero => False.elim (Nat.ne_of_gt (positive _) zero))
    apply branch focus _ _ _ (enterFields handlerNode ⟨[], [], []⟩).1 atBody (by simp)
      (OpenAt.pattern (root := armAt addr later) (scope.spine _) _)
    apply ContextAt.patterns ((outer.spine later).arg form.key)
    intro index field entry
    exact pattern form path node width handlerNode entry (ranks index _ (by simp [entry]))
      (fun ticket other eq => (shiftRank (form.bound entry)).mp (delayed index field entry ticket other eq))

end LSL.Source.Scott.StackRoute
