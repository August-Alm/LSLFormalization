import Formalization.StackMatch
import Formalization.Recursive
import Formalization.ScottSound

namespace LSL.Source.Scott.StackRoute

variable {table : Table} {ctx : Context} {ty : Ranked} {args : List Term} {types : List Ranked}

private theorem fieldParts {scope : Scope} {expressions} {go : Expr → Option Term}
    (check : Fields scope ctx expressions types)
    (sub : ∀ {mode ctx expr ty code}, Checks scope mode ctx expr ty → go expr = some code → Model scope.table mode ctx code ty)
    (built : expressions.mapM go = some args) :
    expressions.length = args.length ∧ PairwiseOn (FieldEntry scope.table ctx) types args := by
  induction expressions generalizing types args with
  | nil => cases check; cases built; exact ⟨rfl, .nil⟩
  | cons _ _ ih =>
    cases check with
    | cons first rest =>
      simp [List.mapM_cons, Option.bind_eq_some_iff] at built
      obtain ⟨_, node, _, tail, rfl⟩ := built
      obtain ⟨decoration, guarded, model⟩ := sub first node
      rw [portLimit] at guarded
      obtain ⟨len, parts⟩ := ih rest tail
      exact ⟨congrArg Nat.succ len, .cons ⟨decoration, guarded, model⟩ parts⟩

theorem arityEq {params signature} (first : FitsArgs table params signature types) :
    signature.length = types.length := by
  induction signature generalizing types with
  | nil => cases first; rfl
  | cons _ _ next => cases first with | cons _ tail => exact congrArg Nat.succ (next tail)

private theorem branchParts {scope : Scope} {expressions rows signatures params} {go : Expr → Option Term}
    (check : Branches scope ctx ty expressions rows)
    (fits : PairwiseOn (FitsArgs scope.table params) signatures rows)
    (sub : ∀ {mode ctx expr ty code}, Checks scope mode ctx expr ty → go expr = some code → Model scope.table mode ctx code ty)
    (built : (signatures.zip expressions).mapM (fun pair => do
      return lambdas pair.1.length (← go pair.2)) = some args) :
    PairwiseOn (BranchEntry scope.table ctx ty) rows args := by
  induction fits generalizing expressions args with
  | nil => cases check; cases built; exact .nil
  | @cons signature fields _ _ first _ ih =>
    cases check with
    | cons branch rest =>
      have len := arityEq first
      simp [List.mapM_cons, Option.bind_eq_some_iff, len] at built
      obtain ⟨_, ⟨_, node, rfl⟩, _, tail, rfl⟩ := built
      exact .cons (branchEntry (sub branch node)) (ih rest tail)

private def offset (group : Option Nat) := group.elim 0 (· + 1)

theorem rowsSize {params signatures rows} (fits : PairwiseOn (FitsArgs table params) signatures rows) :
    signatures.length = rows.length := by
  induction fits with
  | nil => rfl
  | cons _ _ next => exact congrArg Nat.succ next

theorem fundamental {decls} (ok : TableOK decls table) {library fuel group params recursive mode expr code}
    (checked : Checks ⟨table, params, recursive, exports table (library.drop (offset group))⟩ mode ctx expr ty)
    (built : compile decls library fuel group expr = some code) : Model table mode ctx code ty := by
  induction fuel generalizing group params recursive mode ctx expr ty code with
  | zero => cases built
  | succ fuel ih =>
    rw [compile.eq_def] at built
    cases checked with
    | var found visible => cases built; exact Model.var found visible
    | @ref _ _ index member _ _ _ _ imported =>
      obtain ⟨body, interface, found, check⟩ := import_checked imported
      have target : resolveGroup group index = offset group + index := by
        cases group <;> simp [resolveGroup, offset]
      simp only [lookupBody, List.getElem?_drop] at found
      have bodyAt : lookupBody library (resolveGroup group index) member = some body := by
        simpa [lookupBody, target] using found
      simp [bodyAt] at built
      rw [List.drop_drop, ← Nat.add_assoc, ← target] at check
      obtain ⟨decoration, guardBody, model⟩ := ih (group := some (resolveGroup group index)) check built
      refine ⟨decoration, guardBody.weaken (guards table _), ?_⟩
      intro term mark focus root log input node marked _ _ _
      exact model focus root log input node marked (by simp) (by simp [OpenAt]) (by intro index ty zone found; simp at found)
    | recur => cases built
    | lam _ body =>
      simp [Option.bind_eq_some_iff] at built
      obtain ⟨_, compiled, rfl⟩ := built
      exact Model.lam (ih body compiled)
    | app fn arg =>
      simp [Option.bind_eq_some_iff] at built
      obtain ⟨_, left, _, right, rfl⟩ := built
      exact Model.app (ih fn left) (ih arg right)
    | bind _ value body =>
      simp [Option.bind_eq_some_iff] at built
      obtain ⟨_, left, _, right, rfl⟩ := built
      exact Model.app (Model.lam (extra := 0) (ih body left)) (ih value right)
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
            obtain ⟨size, parts⟩ := fieldParts check (fun h eq => ih h eq) result
            rw [size, rowsSize fits]
            exact Model.con found entry stored parts
        · simp [lookup, shape, len, guard] at built; cases built
    | @cases _ _ scrut _ branches slot layout _ family test found same _ check le =>
      obtain ⟨decl, lookup, _, _, fits, stored⟩ := ok layout (List.mem_of_getElem? found)
      rw [same] at lookup
      by_cases len : decl.constructors.length = branches.length
      · simp [lookup, len, guard, Option.bind_eq_some_iff] at built
        obtain ⟨_, arms, _, selector, rfl⟩ := built
        exact Model.choose found stored (ih test selector) (branchParts check fits (fun h eq => ih h eq) arms) le
      · simp [lookup, len, guard] at built; cases built

theorem checked {decls library expr fuel term} (ok : TableOK decls table)
    (checked : Checks ⟨table, [], [], exports table library⟩ false [] expr ty)
    (built : compile decls library fuel none expr = some term) :
    Recursive.Closed 0 (erase term) ∧ OrderedReturns (share term) := by
  obtain ⟨decoration, guarded, model⟩ := fundamental (library := library) (group := none) ok checked built
  refine ⟨Recursive.guardedClosed guarded, ?_⟩
  exact orderedOfHolds (mark := decoration) (table := table) (ty := ty) (fun focus =>
    model focus [] [] [] rfl rfl (fun _ => rfl) (by simp [OpenAt]) (by intro index ty zone found; simp at found))

theorem admittedOrdered {decls library expr fuel term result} (admitted : Admits decls library expr result)
    (built : compile decls library fuel none expr = some term) : OrderedReturns (share term) := by
  obtain ⟨_, _, ok, _, typing⟩ := admitted
  exact (checked ok typing built).2

theorem correct {decls library main result} : Correct decls library main result := by
  rintro ⟨_, _, ok, _, typing⟩ value evaluated fuel term built
  obtain ⟨closed, ordered⟩ := checked ok typing built
  obtain ⟨reduct, steps, encoded⟩ := Recursive.adequate evaluated built closed
  exact ⟨erase reduct, encoded, graph_value ordered steps encoded⟩

end LSL.Source.Scott.StackRoute
