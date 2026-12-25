import Formalization.OpenScott
import Formalization.StackOrder
import Formalization.Layers

namespace LSL.Source.OpenScott

open Scott Scott.StackRoute

def place (env : Blocked.Library) (outer : Nat) : Nat → Term → Term
  | depth, .var index path =>
    if index < depth then .var index path else shift (depth + outer) 0 (env (index - depth))
  | depth, .lam ann body => .lam ann (place env outer (depth + 1) body)
  | depth, .app fn arg => .app (place env outer depth fn) (place env outer depth arg)

variable {env : Blocked.Library} {outer depth : Nat} {code : Term} {table : Table} {ty : Ranked}
  {ctx : Context} {mode : Bool} {lib : List Group} {decls : List DataDecl}

theorem placeLams (count : Nat) : place env outer depth (lambdas count code) =
    lambdas count (place env outer (depth + count) code) := by
  induction count generalizing depth with
  | zero => rfl
  | succ count ih => rw [lambdas, place, ih, lambdas, show depth + 1 + count = depth + count.succ by omega]

theorem placeApps (args : List Term) : place env outer depth (args.foldl Term.app code) =
    (args.map (place env outer depth)).foldl Term.app (place env outer depth code) := by
  induction args generalizing code with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldl_cons, List.map_cons, ih, place]

theorem placeCtor {count tag arity} (valid : tag < count) :
    place env outer depth (constructor count tag arity) = constructor count tag arity := by
  unfold constructor
  rw [placeLams, placeLams, placeApps, place, ite_eq_left (by omega)]
  rw [List.map_map]
  congr 3
  apply List.map_congr_left
  intro index mem
  have lt : index < arity := by simpa using mem
  simp [place, show count + index < depth + arity + count by omega]

def Eventually (pred : Nat → Prop) := ∃ bound, ∀ ports ≥ bound, pred ports

def Means (table : Table) (mode : Bool) (ctx : Context) (code : Term) (ty : Ranked) :=
  Eventually (fun ports => Model table mode ctx code ty ports)

def Provides (table : Table) (lib : List Group) (env : Blocked.Library) :=
  ∀ group member args result, exports table lib group member args result → ∀ (ctx : Context) mode,
    Means table mode ctx (shift ctx.length 0 (env (key group member))) result

def portsOnly : Blocked.Library := fun index => .var index []

theorem blocked : Provides table lib portsOnly := by
  intro group member args result _ ctx mode
  refine ⟨key group member + 1, fun ports enough => ?_⟩
  simp only [portsOnly, shift, Nat.not_lt_zero, ↓reduceIte, Nat.add_comm (key group member)]
  exact Model.port enough

theorem Means.ordered (meaning : Means table mode [] code ty) : OrderedReturns code := by
  obtain ⟨bound, all⟩ := meaning
  obtain ⟨decoration, _, model⟩ := all bound (Nat.le_refl _)
  apply (ordered_share_iff _).mp
  exact orderedOfHolds (mark := decoration) (table := table) (ty := ty) (fun focus =>
    model focus [] [] [] rfl rfl (fun _ => rfl) (by simp [OpenAt, binder]) (by intro index ty zone found; simp at found))

variable {scope : Scope} {site : Option Nat} {fuel : Nat} {tail : Context}

private def Subterms (decls : List DataDecl) (scope : Scope) (site : Option Nat) (fuel : Nat)
    (env : Blocked.Library) :=
  ∀ {mode ctx expr ty code}, Checks scope mode ctx expr ty → compile decls site fuel ctx.length expr = some code →
    ∀ tail : Context, Means scope.table mode (ctx ++ tail) (place env tail.length ctx.length code) ty

private theorem fields {items types args} (sub : Subterms decls scope site fuel env)
    (checked : Fields scope ctx items types)
    (built : items.mapM (compile decls site fuel ctx.length) = some args) :
    items.length = args.length ∧ Eventually (fun ports =>
      PairwiseOn (FieldEntry scope.table (ctx ++ tail) ports) types (args.map (place env tail.length ctx.length))) := by
  induction items generalizing types args with
  | nil => cases checked; cases built; exact ⟨rfl, 0, fun _ _ => .nil⟩
  | cons item rest ih =>
    cases checked with
    | @cons _ _ _ field _ first others =>
      simp [List.mapM_cons, Option.bind_eq_some_iff] at built
      obtain ⟨head, hit, more, found, rfl⟩ := built
      obtain ⟨size, low, later⟩ := ih others found
      obtain ⟨high, earlier⟩ := sub first (code := head) (by simpa [restrict] using hit) (restrict scope.table field tail)
      refine ⟨congrArg Nat.succ size, max low high, fun ports enough => .cons ?_ (later ports (by omega))⟩
      have value : Model scope.table true (restrict scope.table field (ctx ++ tail))
          (place env tail.length ctx.length head) field ports := by
        simpa [restrict] using earlier ports (by omega)
      obtain ⟨mark, guardBody, model⟩ := value
      rw [portLimit] at guardBody
      exact ⟨mark, guardBody, model⟩

private theorem branches {items rows signatures params args} (sub : Subterms decls scope site fuel env)
    (checked : Branches scope ctx ty items rows)
    (fits : PairwiseOn (FitsArgs scope.table params) signatures rows)
    (built : (signatures.zip items).mapM (fun pair => do
      return lambdas pair.1.length (← compile decls site fuel (ctx.length + pair.1.length) pair.2)) = some args) :
    Eventually (fun ports => PairwiseOn (BranchEntry scope.table (ctx ++ tail) ty ports) rows
      (args.map (place env tail.length ctx.length))) := by
  induction fits generalizing items args with
  | nil => cases checked; cases built; exact ⟨0, fun _ _ => .nil⟩
  | @cons signature types _ _ first _ ih =>
    cases checked with
    | cons branch rest =>
      have len := arityEq first
      simp [List.mapM_cons, Option.bind_eq_some_iff, len] at built
      obtain ⟨_, ⟨body, hit, rfl⟩, _, more, rfl⟩ := built
      obtain ⟨low, later⟩ := ih rest more
      have size : (branchContext scope.table ty types ctx).length = ctx.length + types.length := by
        simp [branchContext, restrict, Nat.add_comm]
      obtain ⟨high, earlier⟩ := sub branch (code := body) (by rwa [size]) (restrict scope.table ty tail)
      refine ⟨max low high, fun ports enough => .cons ?_ (later ports (by omega))⟩
      rw [placeLams]
      apply branchEntry
      have model := earlier ports (by omega)
      rw [size] at model
      simpa [branchContext, restrict] using model

theorem fundamental (ok : TableOK decls scope.table)
    (imports : ∀ index member params result, scope.imports index member params result → ∀ (ctx : Context) mode,
      Means scope.table mode ctx (shift ctx.length 0 (env (key (resolveGroup site index) member))) result)
    (recursive : ∀ group, site = some group → ∀ member result, scope.recursive[member]? = some result →
      ∀ (ctx : Context) mode, Means scope.table mode ctx (shift ctx.length 0 (env (key group member))) result)
    {expr} (checked : Checks scope mode ctx expr ty) (built : compile decls site fuel ctx.length expr = some code)
    (outerCtx : Context) : Means scope.table mode (ctx ++ outerCtx) (place env outerCtx.length ctx.length code) ty := by
  induction fuel generalizing mode ctx expr ty code outerCtx with
  | zero => cases built
  | succ fuel ih =>
    have sub : Subterms decls scope site fuel env := fun check eq => ih check eq
    rw [compile.eq_def] at built
    cases checked with
    | var found visible =>
      have lt := (List.getElem?_eq_some_iff.mp found).choose
      simp [guard, lt] at built
      subst code
      rw [place, ite_eq_left lt]
      exact ⟨0, fun _ _ => Model.var (by rw [List.getElem?_append_left lt]; exact found) visible⟩
    | @ref _ _ index member _ _ _ _ imported =>
      cases built
      simpa [port, place, Nat.not_lt.mpr (Nat.le_add_right _ _)] using imports index member _ _ imported (ctx ++ outerCtx) mode
    | recur found =>
      cases site with
      | none => cases built
      | some group =>
        cases built
        simpa [port, place, Nat.not_lt.mpr (Nat.le_add_right _ _)] using recursive group rfl _ _ found (ctx ++ outerCtx) mode
    | lam _ body =>
      simp [Option.bind_eq_some_iff] at built
      obtain ⟨_, compiled, rfl⟩ := built
      obtain ⟨low, child⟩ := ih body compiled outerCtx
      exact ⟨low, fun ports enough => Model.lam (child ports enough)⟩
    | app fn arg =>
      simp [Option.bind_eq_some_iff] at built
      obtain ⟨_, left, argCode, right, rfl⟩ := built
      obtain ⟨low, first⟩ := ih fn left outerCtx
      obtain ⟨high, second⟩ := ih arg (code := argCode) (by simpa [restrict] using right) (restrict scope.table _ outerCtx)
      refine ⟨max low high, fun ports enough => Model.app (first ports (by omega)) ?_⟩
      simpa [restrict] using second ports (by omega)
    | bind _ value body =>
      simp [Option.bind_eq_some_iff] at built
      obtain ⟨_, left, argCode, right, rfl⟩ := built
      obtain ⟨low, first⟩ := ih body left outerCtx
      obtain ⟨high, second⟩ := ih value (code := argCode) (by simpa [restrict] using right) (restrict scope.table _ outerCtx)
      refine ⟨max low high, fun ports enough => Model.app (Model.lam (extra := 0) (first ports (by omega))) ?_⟩
      simpa [restrict] using second ports (by omega)
    | @con _ _ family _ tag items slot layout types found same _ entry check =>
      obtain ⟨decl, lookup, _, _, fits, stored⟩ := ok layout (List.mem_of_getElem? found)
      rw [same] at lookup
      cases shape : decl.constructors[tag]? with
      | none => simp [lookup, shape] at built
      | some signature =>
        by_cases len : signature.length = items.length
        · simp [lookup, shape, len, guard, Option.bind_eq_some_iff] at built
          obtain ⟨_, result, rfl⟩ := built
          obtain ⟨size, low, parts⟩ := fields (tail := outerCtx) sub check result
          rw [placeApps, size, rowsSize fits, placeCtor (List.getElem?_eq_some_iff.mp entry).choose]
          refine ⟨low, fun ports enough => ?_⟩
          simpa using Model.con (mode := mode) found entry stored (parts ports enough)
        · simp [lookup, shape, len, guard] at built; cases built
    | @cases _ _ scrut _ items slot layout _ family test found same _ check le =>
      obtain ⟨decl, lookup, _, _, fits, stored⟩ := ok layout (List.mem_of_getElem? found)
      rw [same] at lookup
      by_cases len : decl.constructors.length = items.length
      · simp [lookup, len, guard, Option.bind_eq_some_iff] at built
        obtain ⟨_, arms, _, selector, rfl⟩ := built
        obtain ⟨low, parts⟩ := branches (tail := outerCtx) sub check fits arms
        obtain ⟨high, testAt⟩ := ih test selector outerCtx
        rw [placeApps]
        exact ⟨max low high, fun ports enough => Model.choose found stored (testAt ports (by omega)) (parts ports (by omega)) le⟩
      · simp [lookup, len, guard] at built; cases built

def Stable (table : Table) (lib : List Group) (term : Term) :=
  ∀ env, Provides table lib env → OrderedReturns (place env 0 0 term)

private theorem unchanged : erase (place portsOnly 0 depth code) = erase code := by
  induction code generalizing depth with
  | var index path =>
    rw [place]; split
    · rfl
    · simp [portsOnly, shift, erase, show index - depth + depth = index by omega]
  | lam _ _ ih => simp [place, erase, ih]
  | app _ _ left right => simp [place, erase, left, right]

theorem Stable.ordered (stable : Stable table lib code) : OrderedReturns code :=
  ordered_erase unchanged (stable portsOnly blocked)

private theorem sameShape {other : Term} (eq : erase code = erase other) :
    erase (place env 0 depth code) = erase (place env 0 depth other) := by
  induction code generalizing other depth with
  | var => cases other <;> simp [erase] at eq; subst_vars; rw [place, place]; split <;> rfl
  | lam _ _ ih => cases other <;> simp [erase] at eq; simp [place, erase, ih eq]
  | app _ _ left right => cases other <;> simp [erase] at eq; simp [place, erase, left eq.1, right eq.2]

theorem Stable.transfer {other : Term} (stable : Stable table lib code) (eq : erase code = erase other) :
    Stable table lib other := fun env provided => ordered_erase (sameShape eq) (stable env provided)

theorem initial {main} (ok : TableOK decls table)
    (checked : Checks ⟨table, [], [], exports table lib⟩ false [] main ty)
    (built : compile decls none fuel 0 main = some code) : Stable table lib code := by
  intro env provided
  exact Means.ordered (fundamental (scope := ⟨table, [], [], exports table lib⟩) (site := none)
    (env := env) ok provided (by simp) checked built [])

theorem preparedStable {main graph} (ok : TableOK decls table)
    (checked : Checks ⟨table, [], [], exports table lib⟩ false [] main ty)
    (built : prepare decls fuel main = some graph) : Stable table lib graph.term := by
  simp [prepare, Option.bind_eq_some_iff] at built
  obtain ⟨raw, compiled, rfl⟩ := built
  exact (initial ok checked compiled).transfer (share_erases raw [] [] 0).symm

theorem preparedOrdered {main result graph} (admitted : Admits decls lib main result)
    (built : prepare decls fuel main = some graph) : OrderedReturns graph.term := by
  obtain ⟨_, _, ok, _, checked⟩ := admitted
  exact (preparedStable ok checked built).ordered

private theorem shiftTwice {cut : Nat} :
    shift outer (cut + depth) (shift depth cut code) = shift (depth + outer) cut code := by
  induction code generalizing cut with
  | var index path =>
    by_cases lt : index < cut
    · simp [shift, lt, show index < cut + depth by omega]
    · simp [shift, lt, show ¬ index + depth < cut + depth by omega, Nat.add_assoc]
  | lam _ _ ih => simp only [shift, show cut + depth + 1 = cut + 1 + depth by omega, ih]
  | app _ _ left right => simp only [shift, left, right]

theorem shiftPlace : shift outer depth (place env 0 depth code) = place env outer depth code := by
  induction code generalizing depth with
  | var index path =>
    rw [place, place]; split
    · simp [shift, *]
    · simpa using (shiftTwice (code := env (index - depth)) (cut := 0) (depth := depth) (outer := outer))
  | lam _ _ ih => simp only [place, shift, ih]
  | app _ _ left right => simp only [place, shift, left, right]

theorem placeShift : place env 0 (depth + outer) (shift outer depth code) = place env outer depth code := by
  induction code generalizing depth with
  | var index path =>
    by_cases lt : index < depth
    · simp [place, shift, lt, show index < depth + outer by omega]
    · simp [place, shift, lt, show ¬ index + outer < depth + outer by omega,
      show index + outer - (depth + outer) = index - depth by omega]
  | lam _ _ ih => simp only [place, shift, show depth + outer + 1 = depth + 1 + outer by omega, ih]
  | app _ _ left right => simp only [place, shift, left, right]

private theorem compose {next : Blocked.Library} : place env 0 depth (Blocked.link next depth code) =
    place (fun index => place env 0 0 (next index)) 0 depth code := by
  induction code generalizing depth with
  | var index path =>
    by_cases lt : index < depth
    · simp [Blocked.link, place, lt]
    · simp only [Blocked.link, lt, ↓reduceIte, place, Nat.add_zero, shiftPlace]
      simpa using (placeShift (code := next (index - depth)) (env := env) (depth := 0) (outer := depth))
  | lam _ _ ih => simp only [Blocked.link, place, ih]
  | app _ _ left right => simp only [Blocked.link, place, left, right]

theorem zeroShift : shift 0 depth code = code := by
  induction code generalizing depth with
  | var => simp [shift]
  | lam _ _ ih => simp [shift, ih]
  | app _ _ left right => simp [shift, left, right]

def Compiled (decls : List DataDecl) (lib : List Group) (requested : Nat) (body : Term) :=
  ∃ group member expr fuel, requested = key group member ∧ lookupBody lib group member = some expr ∧
    compile decls (some group) fuel 0 expr = some body

theorem replacement {requested body} (ok : TableOK decls table) (provided : Provides table lib env)
    (built : Compiled decls lib requested body) :
    Provides table lib (fun index => place env 0 0 (Blocked.supply (fun _ => body) requested index)) := by
  intro group member params result exported context flag
  simp only [Blocked.supply]
  split
  · rename_i hit
    obtain ⟨target, entry, expr, limit, rfl, found, compiled⟩ := built
    obtain ⟨rfl, rfl⟩ := key_injective hit
    obtain ⟨block, iface, lookup, valid, selected⟩ := Unfold.atGroup.mp exported
    obtain ⟨definition, atMember, _, checked⟩ := member_at valid.2.2 selected
    simp [lookupBody, lookup, atMember] at found
    subst expr
    have meaning := fundamental (env := env) (site := some group)
      (scope := ⟨table, params, iface, exports table (lib.drop (group + 1))⟩) ok
      (fun index name args output imported => provided _ name args output ((Unfold.dropped (group + 1)).mp imported))
      (fun current eq name output recur => by
        cases eq
        exact provided group name params output (Unfold.atGroup.mpr ⟨block, iface, lookup, valid, recur⟩))
      checked compiled context
    rw [shiftPlace]
    obtain ⟨low, all⟩ := meaning
    refine ⟨low, fun ports enough => ?_⟩
    obtain ⟨mark, guards, model⟩ := all ports enough
    exact ⟨mark, guards, fun focus root log input node marked _ => model focus root log input node marked (by simp)⟩
  · simp only [place, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Nat.add_zero, zeroShift]
    exact provided group member params result exported context flag

theorem Stable.expand {requested body next} (stable : Stable table lib code) (ok : TableOK decls table)
    (built : Compiled decls lib requested body) : Stable table lib (Fresh.expand requested body 0 code next).1 := by
  have linked : Stable table lib (Blocked.link (Blocked.supply (fun _ => body) requested) 0 code) := by
    intro env provided
    rw [compose]
    exact stable _ (replacement ok provided built)
  exact linked.transfer (Fresh.expandErase (fun _ => body) requested 0 next).symm

private theorem origin {α β : Type} {source : List α} {out : List β} {value : β} {go : α → Option β}
    (done : source.mapM go = some out) (mem : value ∈ out) : ∃ item ∈ source, go item = some value := by
  induction source generalizing out with
  | nil => cases done; cases mem
  | cons item rest ih =>
    simp [List.mapM_cons, Option.bind_eq_some_iff] at done
    obtain ⟨_, hit, _, more, rfl⟩ := done
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨item, List.mem_cons_self, hit⟩
    · obtain ⟨entry, atRest, eq⟩ := ih more later
      exact ⟨entry, List.mem_cons_of_mem _ atRest, eq⟩

variable {bodies : Library} {graph final : Graph} {links limit : Nat} {state : State}
  {stacks : Stacks} {items : List Side}

theorem libraryLookup {requested body} (compiled : library decls limit lib = some bodies)
    (lookup : bodies.lookup requested = some body) : Compiled decls lib requested body := by
  have mem : (requested, body) ∈ bodies := by
    clear compiled
    induction bodies with
    | nil => cases lookup
    | cons pair rest ih =>
      obtain ⟨name, term⟩ := pair
      by_cases same : requested = name
      · simp [same] at lookup
        simp [same, lookup]
      · rw [List.lookup_cons, show (requested == name) = false by simp [same]] at lookup
        exact List.mem_cons_of_mem _ (ih lookup)
  simp [library, Option.bind_eq_some_iff] at compiled
  obtain ⟨_, groups, rfl⟩ := compiled
  obtain ⟨_, groupMem, bodyMem⟩ := List.mem_flatten.mp mem
  obtain ⟨⟨block, group⟩, blockAt, entries⟩ := origin groups groupMem
  change definitions decls limit group block = _ at entries
  unfold definitions at entries
  obtain ⟨⟨entry, member⟩, memberAt, hit⟩ := origin entries bodyMem
  have found : lib[group]? = some block := List.mem_zipIdx_iff_getElem?.mp blockAt
  have selected : block.members[member]? = some entry := List.mem_zipIdx_iff_getElem?.mp memberAt
  obtain ⟨_, built, pair⟩ := Option.bind_eq_some_iff.mp hit
  cases pair
  exact ⟨group, member, entry.body, limit, rfl, by simp [lookupBody, found, selected], built⟩

theorem Stable.driveResult (stable : Stable table lib graph.term) (ok : TableOK decls table)
    (compiled : library decls limit lib = some bodies)
    (done : drive bodies links fuel graph state = some (final, stacks, items)) : Stable table lib final.term := by
  induction links generalizing graph state fuel with
  | zero =>
    rw [drive] at done
    cases hit : Blocked.walk fuel graph.term state <;> simp [hit] at done
    exact done.1 ▸ stable
  | succ links ih =>
    rw [drive] at done
    cases hit : Blocked.walk fuel graph.term state with
    | stuck | exhausted => simp [hit] at done
    | answer => simp [hit] at done; exact done.1 ▸ stable
    | need requested saved spent =>
      rw [hit] at done
      obtain ⟨body, found, more⟩ := Option.bind_eq_some_iff.mp done
      let out := Fresh.expand requested body 0 graph.term graph.next
      exact ih (graph := ⟨out.1, out.2⟩) (stable.expand ok (libraryLookup compiled found)) more

theorem drivenOrdered {main result budget} (admitted : Admits decls lib main result)
    (built : prepare decls budget main = some graph) (compiled : library decls limit lib = some bodies)
    (done : drive bodies links fuel graph state = some (final, stacks, items)) : OrderedReturns final.term := by
  obtain ⟨_, _, ok, _, checked⟩ := admitted
  exact ((preparedStable ok checked built).driveResult ok compiled done).ordered

end LSL.Source.OpenScott
