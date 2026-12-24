import Formalization.SourceScott
import Formalization.PointerSound

namespace LSL.Source.Scott

inductive Tree : Tm → Prop where
  | node {n x : Nat} {args : List Tm} : x < n → (∀ arg ∈ args, Tree arg) →
      Tree (Tm.lams n (Tm.apps (.var x) args))

private theorem mapped_tree {fields : List Value} {args : List Tm} {decls : List DataDecl}
    (ih : ∀ field ∈ fields, ∀ arg, encode decls field = some arg → Tree arg)
    (eq : fields.mapM (encode decls) = some args) : ∀ arg ∈ args, Tree arg := by
  induction fields generalizing args with
  | nil => simp at eq; subst args; simp
  | cons field rest tail =>
    cases first : encode decls field with
    | none => simp [first] at eq
    | some value =>
      cases later : rest.mapM (encode decls) with
      | none => simp [first, later] at eq
      | some others =>
        simp [first, later] at eq
        subst args
        intro arg mem
        rcases List.mem_cons.mp mem with rfl | sub
        · exact ih field (by simp) _ first
        · exact tail (fun elem h => ih elem (by simp [h])) later arg sub

theorem encode_tree {decls : List DataDecl} (value : Value) (out : Tm)
    (eq : encode decls value = some out) : Tree out := by
  match value with
  | .con family tag fields =>
    rw [encode] at eq
    cases found : decls[family]? with
    | none => simp [found] at eq
    | some decl =>
      cases ctor : decl.constructors[tag]? with
      | none => simp [found, ctor] at eq
      | some types =>
        have lt : tag < decl.constructors.length := List.getElem?_eq_some_iff.mp ctor |>.choose
        by_cases size : types.length = fields.length
        · cases mapped : fields.mapM (encode decls) with
          | none => simp [found, guard, mapped] at eq
          | some args =>
            simp [found, ctor, guard, size, mapped] at eq
            subst out
            refine .node (by omega) (mapped_tree ?_ mapped)
            intro field mem arg child
            exact encode_tree field arg child
        · simp [found, ctor, guard, size] at eq; cases eq
termination_by sizeOf value
decreasing_by have := List.sizeOf_lt_of_mem mem; simp; omega

private theorem unapps {s : Term} {head : Tm} {args : List Tm}
    (eq : erase s = Tm.apps head args) :
    ∃ fn fields, s = Term.apps fn fields ∧ erase fn = head ∧ fields.map erase = args := by
  induction args generalizing head with
  | nil => exact ⟨s, [], rfl, eq, rfl⟩
  | cons arg args ih =>
    obtain ⟨fn, fields, same, first, rest⟩ := ih (head := .app head arg) eq
    cases fn with
    | var | lam => cases first
    | app base child =>
      simp only [erase, Tm.app.injEq] at first
      exact ⟨base, child :: fields, same, first.1, by simp [first.2, rest]⟩

private theorem layers {t s : Term} {body : Tm} {n : Nat} {U : List Item} {log : List Exit}
    {c : Addr} {k : Nat} (shape : erase s = Tm.lams n body) (node : t.sub c = some s)
    (top : QTop t c (U ++ List.replicate k .q) log)
    (short : ∀ j, j < k → QStarved t ⟨.down [], U ++ List.replicate j .q, []⟩) :
    ∃ d inner, t.sub d = some inner ∧ erase inner = body ∧ argDepth d = argDepth c ∧
      (∀ i, binder d (n + i) = binder c i) ∧
      QTop t d (U ++ List.replicate (k + n) .q) log ∧
      (∀ j, j < k + n → QStarved t ⟨.down [], U ++ List.replicate j .q, []⟩) ∧
      ∀ x, x < n → ∃ b, binder d x = .inr b ∧ argDepth b = argDepth c ∧
        QTop t b (U ++ List.replicate (k + n - 1 - x) .q) log := by
  induction n generalizing c k s with
  | zero => exact ⟨c, s, node, shape, rfl, by simp, top, short, fun _ h => by omega⟩
  | succ n ih =>
    cases s with
    | var | app => cases shape
    | lam ann child =>
      have inside : t.sub (.body :: c) = some child := by rw [sub_cons, node]; rfl
      have enter := qtop_body top node
      rw [List.append_assoc, ← List.replicate_succ'] at enter
      have shorter : ∀ j, j < k + 1 → QStarved t ⟨.down [], U ++ List.replicate j .q, []⟩ := by
        intro j lt
        by_cases earlier : j < k
        · exact short j earlier
        · have eq : j = k := by omega
          subst j
          have reach := top.2 []
          rw [List.append_nil] at reach
          exact reach.starved (.lam node)
      have subshape : erase child = Tm.lams n body := Tm.lam.inj shape
      obtain ⟨d, inner, found, eq, depth, outer, arrive, minimal, vars⟩ := ih subshape inside enter shorter
      rw [show k + 1 + n = k + (n + 1) by omega] at arrive minimal vars
      refine ⟨d, inner, found, eq, depth, ?_, arrive, minimal, ?_⟩
      · intro i
        rw [show n + 1 + i = n + (i + 1) by omega, outer]; rfl
      intro x lt
      by_cases earlier : x < n
      · exact vars x earlier
      have same : x = n := by omega
      subst x
      refine ⟨c, ?_, rfl, ?_⟩
      · exact outer 0
      · rw [show k + (n + 1) - 1 - n = k by omega]; exact top

private theorem tree_at {out : Tm} (tree : Tree out) {t s : Term} {c : Addr} {log : List Exit}
    {U : List Item} (anc : List Frame) (node : t.sub c = some s) (eq : erase s = out)
    (top : QTop t c U log) (boundary : dropQ (U.map Item.side).reverse = (0, (U.map Item.side).reverse)) :
    QueryReads false t anc U out := by
  induction tree generalizing s c log U anc with
  | @node n x args lt _ ih =>
    obtain ⟨d, inner, sub, shape, depth, _, here, minimal, vars⟩ :=
      layers (k := 0) (U := U) eq node (by simpa using top) (by simp)
    simp only [Nat.zero_add] at here minimal vars
    obtain ⟨b, bound, same, back⟩ := vars x lt
    obtain ⟨fn, fields, rfl, head, rfl⟩ := unapps shape
    cases fn with
    | lam | app => cases head
    | var index path =>
      have index_eq : index = x := Tm.var.inj head
      subst index
      let l := n - 1 - x
      let exit := Exit.mk (List.replicate fields.length .fn ++ d) []
      have output : QOut t ⟨.down [], U ++ List.replicate n .q, []⟩
          (U ++ List.replicate l .q ++ .p exit :: List.replicate fields.length .q) := by
        have first := here.2 []
        have spineRun := qspine fields _ _ sub [] log
        have occurrence := (spine fields _ d sub).1
        have lookup : binder (List.replicate fields.length .fn ++ d) x = .inr b := by
          rw [binder_replicate_fn]; exact bound
        have jump := qstep_var occurrence lookup (List.replicate fields.length .q) log
        have diff : argDepth (List.replicate fields.length .fn ++ d) - argDepth b = 0 := by
          rw [argDepth_replicate_fn, depth, same, Nat.sub_self]
        simp only [diff, List.take_zero, List.drop_zero] at jump
        simp only [List.append_nil] at first spineRun
        exact (first.trans (spineRun.trans ((QR.one jump).trans (back.1 _)))).out rfl
      refine QueryReads.node output minimal boundary (by simp [resolve, l, show n - 1 - x < n by omega]; omega)
        (by simp) (by simp) ?_
      intro i arg found
      rw [List.getElem?_map] at found
      cases field : fields[i]? with
      | none => simp [field] at found
      | some child =>
        simp only [field, Option.map_some, Option.some.injEq] at found
        subst arg
        obtain ⟨pre, post, split, len⟩ := getElem?_split fields i child field
        subst fields
        subst i
        have app : Term.apps (.var x path) (pre ++ child :: post) =
            Term.apps (.app (Term.apps (.var x path) pre) child) post := by simp [Term.apps]
        rw [app] at sub
        have parent := (spine post _ d sub).1
        let addr := List.replicate post.length Dir.fn ++ d
        have left : t.sub (.fn :: addr) = some (Term.apps (.var x path) pre) := by
          unfold addr; rw [sub_cons, parent]; rfl
        have right : t.sub (.arg :: addr) = some child := by
          unfold addr; rw [sub_cons, parent]; rfl
        have bind : binder addr x = .inr b := by unfold addr; rw [binder_replicate_fn, bound]
        have diff : ([] : List Exit).length = argDepth addr - argDepth b := by
          unfold addr; rw [argDepth_replicate_fn, depth, same, Nat.sub_self]; rfl
        have address : List.replicate (pre ++ child :: post).length Dir.fn ++ d =
            List.replicate pre.length .fn ++ .fn :: addr := by
          rw [List.length_append, List.length_cons]; exact replicate_mid _ _ _ _
        refine ih (erase child) (by simp) _ right rfl (log := .outside :: log) ?_ ?_
        · have route := qtop_arg pre left bind diff back .outside
          rw [← address] at route
          simpa [childTape, exit, l] using route
        · rw [childTape_sides]; simp [childAddr, dropQ]

theorem tree_queries {v : Term} (tree : Tree (erase v)) : QueryReads false v [] [] (erase v) :=
  tree_at tree [] (c := []) rfl rfl (qtop_root v) rfl

theorem pointer_value {term reduct : Term} {decls : List DataDecl} {value : Value}
    (steps : Steps term reduct) (encoded : encode decls value = some (erase reduct)) :
    QueryReads false term [] [] (erase reduct) :=
  qreads_steps steps (tree_queries (encode_tree value _ encoded))

theorem graph_value {term reduct : Term} {decls : List DataDecl} {value : Value}
    (ordered : OrderedReturns (share term)) (steps : Steps (share term) reduct)
    (encoded : encode decls value = some (erase reduct)) : ReadsBack (share term) (erase reduct) :=
  soundness_of_ordered ordered steps (tree_queries (encode_tree value _ encoded))

theorem failure_has_parted {term reduct : Term} {decls : List DataDecl} {value : Value}
    (steps : Steps (share term) reduct) (encoded : encode decls value = some (erase reduct))
    (failure : ¬ ReadsBack (share term) (erase reduct)) :
    ∃ U H j state, OutputPoint (share term) U H ∧
      PReach (share term) ⟨.down [], U ++ List.replicate j .q, [], H⟩ state ∧
      pstep (share term) state = .parted := by
  apply Classical.byContradiction
  intro absent
  apply failure
  refine graph_value ?_ steps encoded
  intro U H point j state reachable parted
  exact absent ⟨U, H, j, state, point, reachable, parted⟩

/-- The compiler obligation concerns only ordinary reduction, not graph queries. -/
def Adequate (decls : List DataDecl) (library : List Group) (main : Expr) : Prop :=
  ∀ value, Evaluates library main value → ∀ fuel term,
    compile decls library fuel none main = some term →
    ∃ reduct, Steps (share term) reduct ∧ encode decls value = some (erase reduct)

theorem correct_of_ordered {decls library main result}
    (adequate : Admits decls library main result → Adequate decls library main)
    (order : Admits decls library main result → ∀ fuel term,
      compile decls library fuel none main = some term → OrderedReturns (share term)) :
    Correct decls library main result := by
  intro admitted value eval fuel term built
  obtain ⟨reduct, steps, encoded⟩ := adequate admitted value eval fuel term built
  exact ⟨erase reduct, encoded, graph_value (order admitted fuel term built) steps encoded⟩

end LSL.Source.Scott
