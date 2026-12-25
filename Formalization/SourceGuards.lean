import Formalization.ScottOrder

namespace LSL.Source.Scott

abbrev Guards := List (Nat × Zone)

def guards (table : Table) (ctx : Context) : Guards :=
  ctx.map fun entry => (rank table entry.1, entry.2)

def limit (k : Nat) (ctx : Guards) : Guards :=
  ctx.map fun (r, zone) => (r, if zone = .loc ∧ r < k then .hid else zone)

theorem guards_restrict (table : Table) (ty : Ranked) (ctx : Context) :
    guards table (restrict table ty ctx) = limit (rank table ty) (guards table ctx) := by
  induction ctx with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨type, zone⟩ := entry
    simp only [restrict, guards, limit, List.map_cons] at ih ⊢
    split <;> simp_all

inductive Mark where
  | var
  | lam (rank : Nat) (zone : Zone) (body : Mark)
  | app (threshold : Nat) (fn arg : Mark)

inductive Guarded : Guards → Term → Mark → Prop where
  | var {ctx index path r zone} : ctx[index]? = some (r, zone) → zone ≠ .hid →
      Guarded ctx (.var index path) .var
  | lam {ctx ann body r zone child} : Guarded ((r, zone) :: ctx) body child →
      Guarded ctx (.lam ann body) (.lam r zone child)
  | app {ctx fn arg k left right} : Guarded ctx fn left → Guarded (limit k ctx) arg right →
      Guarded ctx (.app fn arg) (.app k left right)

def Mark.atAddr : Mark → Addr → Option Mark
  | mark, [] => some mark
  | mark, dir :: addr => do
    match ← mark.atAddr addr, dir with
    | .lam _ _ child, .body => some child
    | .app _ left _, .fn => some left
    | .app _ _ right, .arg => some right
    | _, _ => none

def Mark.threshold (mark : Mark) (a : Addr) : Nat :=
  match mark.atAddr a with
  | some (.app k _ _) => k
  | _ => 0

def Mark.binding (mark : Mark) (a : Addr) : Nat × Zone :=
  match mark.atAddr a with
  | some (.lam r zone _) => (r, zone)
  | _ => (0, .hid)

def Mark.context (mark : Mark) (ctx : Guards) : Addr → Guards
  | [] => ctx
  | .body :: a => mark.binding a :: mark.context ctx a
  | .fn :: a => mark.context ctx a
  | .arg :: a => limit (mark.threshold a) (mark.context ctx a)

def Mark.crossed (mark : Mark) : Addr → List Nat
  | [] => []
  | .arg :: a => mark.threshold a :: mark.crossed a
  | _ :: a => mark.crossed a

def Bounded (r : Nat) (ks : List Nat) := ∀ k ∈ ks, k ≤ r

private theorem limit_visible {ctx : Guards} {i k r : Nat} {zone : Zone}
    (found : (limit k ctx)[i]? = some (r, zone)) (visible : zone ≠ .hid) :
    ctx[i]? = some (r, zone) ∧ (zone = .loc → k ≤ r) := by
  simp only [limit, List.getElem?_map] at found
  cases eq : ctx[i]? with
  | none => simp [eq] at found
  | some entry =>
    obtain ⟨ty, old⟩ := entry
    simp only [eq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at found
    split at found <;> obtain ⟨rfl, rfl⟩ := found <;> simp_all

theorem Guarded.sub {ctx t mark} (ok : Guarded ctx t mark) {addr : Addr} {u : Term}
    (found : t.sub addr = some u) :
    ∃ child, mark.atAddr addr = some child ∧ Guarded (mark.context ctx addr) u child := by
  induction addr generalizing u with
  | nil => change some t = some u at found; cases found; exact ⟨_, rfl, ok⟩
  | cons dir addr ih =>
    rw [sub_cons] at found
    cases eq : t.sub addr with
    | none => simp [eq] at found
    | some parent =>
      obtain ⟨dec, atParent, good⟩ := ih eq
      cases good <;> cases dir <;> simp [eq, Term.child] at found <;> subst u <;>
        simp [Mark.context, Mark.binding, Mark.threshold, Mark.atAddr, atParent] <;> assumption

private theorem lookup_bound {mark : Mark} {ctx : Guards} {a b : Addr} {i r : Nat} {zone : Zone}
    (lookup : (mark.context ctx a)[i]? = some (r, zone)) (visible : zone ≠ .hid)
    (bound : binder a i = .inr b) : mark.binding b = (r, zone) ∧
    (zone = .loc → Bounded r ((mark.crossed a).take (argDepth a - argDepth b))) := by
  induction a generalizing i with
  | nil => cases bound
  | cons dir a ih =>
    cases dir with
    | fn => simpa [Mark.crossed] using ih lookup bound
    | body =>
      cases i with
      | zero =>
        simp [binder] at bound
        subst b
        simp [Mark.context] at lookup
        simp [lookup, Bounded]
      | succ i =>
        simp only [Mark.context, List.getElem?_cons_succ] at lookup
        simpa [Mark.crossed] using ih lookup bound
    | arg =>
      obtain ⟨old, rankBound⟩ := limit_visible lookup visible
      obtain ⟨binding, rest⟩ := ih old bound
      refine ⟨binding, fun localZone => ?_⟩
      have depth := (binder_above (o := a) (i := i) bound).1
      rw [Mark.crossed, argDepth_arg, show argDepth a + 1 - argDepth b = argDepth a - argDepth b + 1 by omega,
        List.take_succ_cons]
      intro k mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact rankBound localZone
      · exact rest localZone k tail

def Mark.saved (mark : Mark) (o b : Addr) :=
  (mark.crossed o).take (argDepth o - argDepth b)

theorem Guarded.local_bound {ctx t mark} (ok : Guarded ctx t mark) {o b : Addr} {r : Nat}
    (bound : binderOf t o = some b) (localBinder : mark.binding b = (r, .loc)) :
    Bounded r (mark.saved o b) := by
  unfold binderOf at bound
  split at bound
  · rename_i index path sub
    split at bound
    · rename_i addr eq
      cases bound
      obtain ⟨_, _, good⟩ := ok.sub sub
      cases good with
      | var lookup visible =>
        obtain ⟨binding, limits⟩ := lookup_bound lookup visible eq
        rw [localBinder] at binding
        cases binding
        exact limits rfl
    · cases bound
  · cases bound

theorem Guarded.saved_log {ctx t mark} (ok : Guarded ctx t mark) {e : Exit} {b : Addr} {r : Nat}
    (size : e.Sized t) (bound : binderOf t e.occ = some b) (localBinder : mark.binding b = (r, .loc)) :
    (mark.saved e.occ b).length = e.saved.length ∧ Bounded r (mark.saved e.occ b) := by
  have len (a : Addr) : (mark.crossed a).length = argDepth a := by
    induction a with
    | nil => rfl
    | cons dir a ih => cases dir <;> simp [Mark.crossed, ih]
  refine ⟨?_, ok.local_bound bound localBinder⟩
  have depth := size b bound
  rw [Mark.saved, List.length_take, len]
  omega

def Decorated (ctx : Guards) (term : Term) := ∃ mark, Guarded ctx term mark

theorem Decorated.app {ctx fn arg} (k : Nat) (left : Decorated ctx fn)
    (right : Decorated (limit k ctx) arg) : Decorated ctx (.app fn arg) := by
  obtain ⟨_, first⟩ := left
  obtain ⟨_, second⟩ := right
  exact ⟨_, .app first second⟩

theorem Decorated.lam {ctx body r zone} (child : Decorated ((r, zone) :: ctx) body) :
    Decorated ctx (.lam .o body) := by
  obtain ⟨_, ok⟩ := child
  exact ⟨_, .lam ok⟩

theorem Guarded.weaken {ctx t mark} (ok : Guarded ctx t mark) (tail : Guards) :
    Guarded (ctx ++ tail) t mark := by
  induction ok generalizing tail with
  | var lookup visible =>
    exact .var (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp lookup).choose]; exact lookup) visible
  | lam _ ih => exact .lam (ih _)
  | app _ _ left right =>
    apply Guarded.app (left _)
    simpa [limit] using right (limit _ tail)

theorem handler_guard {ctx : Guards} {body : Term} (fields : Guards)
    (ok : Decorated (fields.reverse ++ ctx) body) : Decorated ctx (lambdas fields.length body) := by
  induction fields generalizing ctx with
  | nil => simpa [lambdas] using ok
  | cons head tail ih =>
    apply Decorated.lam (r := head.1) (zone := head.2)
    apply ih
    simpa using ok

theorem constructor_body_guard (ctx : Guards) (count tag arity : Nat) (valid : tag < count) :
    Decorated (List.replicate count (0, Zone.loc) ++ (List.replicate arity (0, Zone.loc) ++ ctx))
      (((List.range arity).reverse.map fun index => Term.var (count + index) []).foldl Term.app
        (.var (count - 1 - tag) [])) := by
  let env := List.replicate count (0, Zone.loc) ++ (List.replicate arity (0, Zone.loc) ++ ctx)
  have variableAt (i : Nat) (small : i < count + arity) : Decorated env (.var i []) := by
    refine ⟨_, .var (r := 0) (zone := .loc) ?_ (by decide)⟩
    unfold env
    have join (n : Nat) : List.replicate n (0, Zone.loc) ++ List.replicate arity (0, Zone.loc) =
        List.replicate (n + arity) (0, Zone.loc) := by
      induction n with
      | zero => simp
      | succ n ih => simp [Nat.succ_add, List.replicate_succ, ih]
    rw [← List.append_assoc, join, List.getElem?_append_left (by simpa using small)]
    simp [small]
  have zero : limit 0 env = env := by simp [limit]
  have spine (indices : List Nat) (head : Term) (base : Decorated env head)
      (small : ∀ i ∈ indices, i < arity) :
      Decorated env ((indices.map fun i => Term.var (count + i) []).foldl Term.app head) := by
    induction indices generalizing head with
    | nil => exact base
    | cons i rest ih =>
      apply ih _ _ (fun j mem => small j (by simp [mem]))
      apply Decorated.app 0 base
      rw [zero]
      exact variableAt _ (Nat.add_lt_add_left (small i (by simp)) count)
  exact spine _ _ (variableAt _ (by omega)) (by simp)

private theorem constructor_guard (ctx : Guards) (count tag arity : Nat) (valid : tag < count) :
    Decorated ctx (constructor count tag arity) := by
  have wrap (n : Nat) (env : Guards) (body : Term)
      (ok : Decorated (List.replicate n (0, Zone.loc) ++ env) body) : Decorated env (lambdas n body) := by
    simpa using handler_guard (ctx := env) (body := body) (List.replicate n (0, Zone.loc)) (by simpa using ok)
  exact wrap _ _ _ (wrap _ _ _ (constructor_body_guard ctx count tag arity valid))

private theorem fits_length {table params types ranked} (fits : FitsArgs table params types ranked) :
    types.length = ranked.length := by
  induction types generalizing ranked with
  | nil => cases fits; rfl
  | cons _ _ ih => cases fits with | cons _ rest => simp [ih rest]

private theorem fields_guard {scope : Scope} {ctx : Context} {args types} (check : Fields scope ctx args types)
    {go : Expr → Option Term} (sub : ∀ {mode ctx expr ty term}, Checks scope mode ctx expr ty →
      go expr = some term → Decorated (guards scope.table ctx) term)
    {terms : List Term} (built : args.mapM go = some terms) {head : Term}
    (first : Decorated (guards scope.table ctx) head) :
    Decorated (guards scope.table ctx) (terms.foldl Term.app head) := by
  induction args generalizing types terms head with
  | nil => simp at built; subst terms; exact first
  | cons arg rest ih =>
    cases check with
    | @cons _ _ _ ty _ value others =>
      cases one : go arg <;> cases more : rest.mapM go <;> simp [List.mapM_cons, one, more] at built
      subst terms
      apply ih others more
      apply Decorated.app (rank scope.table ty) first
      rw [← guards_restrict]
      exact sub value one

private theorem branches_guard {scope : Scope} {ctx : Context} {result branches layouts shapes params}
    (check : Branches scope ctx result branches layouts)
    (fits : PairwiseOn (FitsArgs scope.table params) shapes layouts)
    {go : Expr → Option Term} (sub : ∀ {mode ctx expr ty term}, Checks scope mode ctx expr ty →
      go expr = some term → Decorated (guards scope.table ctx) term)
    {terms : List Term} (built : (shapes.zip branches).mapM (fun pair => do
      return lambdas pair.1.length (← go pair.2)) = some terms) {head : Term}
    (first : Decorated (guards scope.table ctx) head) :
    Decorated (guards scope.table ctx) (terms.foldl Term.app head) := by
  induction fits generalizing branches terms head with
  | nil => simp at built; subst terms; exact first
  | @cons shape fields shapes layouts arity _ ih =>
    cases check with
    | @cons _ _ branch rest _ _ value others =>
      let handler := fun (pair : List Ty × Expr) => do return lambdas pair.1.length (← go pair.2)
      change ((shape :: shapes).zip (branch :: rest)).mapM handler = some terms at built
      rw [List.zip_cons_cons, List.mapM_cons] at built
      cases one : go branch <;> cases more : (shapes.zip rest).mapM handler <;>
        rw [more] at built <;> simp [handler, one] at built
      subst terms
      apply ih others more
      apply Decorated.app (rank scope.table result) first
      rw [← guards_restrict, fits_length arity]
      have child := sub value one
      let entries := fields.map fun ty => (rank scope.table ty, Zone.loc)
      have ok := handler_guard (ctx := guards scope.table (restrict scope.table result ctx))
        (body := _) entries (by simpa [entries, guards, branchContext, List.map_reverse, Function.comp_def] using child)
      simpa [entries] using ok

private theorem match_guard {decls library fuel group mode ctx scrutinee ann branches slot result family term}
    {scope : Scope} {layout : Layout} (valid : TableOK decls scope.table)
    (scrut : Checks scope mode ctx scrutinee (.data slot)) (found : scope.table[slot]? = some layout)
    (same : layout.family = family) (handlers : Branches scope ctx result branches layout.fields)
    (sub : ∀ {mode ctx expr ty term}, Checks scope mode ctx expr ty →
      compile decls library fuel group expr = some term → Decorated (guards scope.table ctx) term)
    (built : compile decls library (fuel + 1) group (.casesOnData scrutinee ann branches family) = some term) :
    Decorated (guards scope.table ctx) term := by
  obtain ⟨decl, lookup, _, _, shapes, _⟩ := valid layout (List.mem_of_getElem? found)
  rw [same] at lookup
  rw [compile.eq_def] at built
  by_cases size : decl.constructors.length = branches.length
  case neg => simp [lookup, guard, size] at built; cases built
  simp [lookup, guard, size] at built
  let handler := fun (pair : List Ty × Expr) => do
    return lambdas pair.1.length (← compile decls library fuel group pair.2)
  cases eq : (decl.constructors.zip branches).mapM handler with
  | none => simp [handler] at eq; rw [eq] at built; cases built
  | some terms =>
    have reduced := eq
    simp [handler] at reduced
    rw [reduced] at built
    cases first : compile decls library fuel group scrutinee <;> simp [first] at built
    subst term
    exact branches_guard handlers shapes sub eq (sub scrut first)

private theorem member_at {α β : Type} {rel : α → β → Prop} {xs ys} (pairs : PairwiseOn rel xs ys)
    {index : Nat} {y : β} (found : ys[index]? = some y) : ∃ x, xs[index]? = some x ∧ rel x y := by
  induction pairs generalizing index with
  | nil => simp at found
  | cons head _ ih =>
    cases index with
    | zero => simp at found; subst y; exact ⟨_, rfl, head⟩
    | succ index => exact ih found

theorem import_checked {table library index member params ty}
    (ok : exports table library index member params ty) :
    ∃ body interface, lookupBody library index member = some body ∧
      Checks ⟨table, params, interface, exports table (library.drop (index + 1))⟩ true [] body ty := by
  induction library generalizing index with
  | nil => exact False.elim ok
  | cons group older ih =>
    cases index with
    | zero =>
      obtain ⟨interface, ⟨_, _, members⟩, found⟩ := ok
      obtain ⟨entry, atIndex, _, checked⟩ := member_at members found
      exact ⟨entry.body, interface, by simp [lookupBody, atIndex], checked⟩
    | succ index => exact ih (index := index) ok

private def offset (group : Option Nat) := group.elim 0 (· + 1)

private theorem compile_guard {decls library table} (valid : TableOK decls table) (fuel : Nat)
    {group : Option Nat} {params recursive mode ctx expr ty term}
    (checked : Checks ⟨table, params, recursive, exports table (library.drop (offset group))⟩ mode ctx expr ty)
    (built : compile decls library fuel group expr = some term) : Decorated (guards table ctx) term := by
  induction fuel generalizing group params recursive mode ctx expr ty term with
  | zero => simp [compile] at built
  | succ fuel ih =>
    rw [compile.eq_def] at built
    cases checked with
    | @var _ _ index ty zone atIndex visible =>
      simp at built; subst term
      exact ⟨_, .var (r := rank table ty) (by simp [guards, atIndex]) visible⟩
    | recur => cases built
    | @ref _ _ index member args types ty _ imported =>
      obtain ⟨body, interface, found, check⟩ := import_checked imported
      have target : resolveGroup group index = offset group + index := by
        cases group <;> simp [resolveGroup, offset]
      simp only [lookupBody, List.getElem?_drop] at found
      have bodyAt : lookupBody library (resolveGroup group index) member = some body := by
        simpa [lookupBody, target] using found
      simp [bodyAt] at built
      rw [List.drop_drop, ← Nat.add_assoc, ← target] at check
      obtain ⟨mark, ok⟩ := ih (group := some (resolveGroup group index)) check built
      exact ⟨mark, ok.weaken (guards table _)⟩
    | @lam mode ctx ann dom body cod extra _ child =>
      cases eq : compile decls library fuel group body <;> simp [eq] at built
      subst term
      exact Decorated.lam (r := rank table dom) (zone := zoneOf mode) (ih child eq)
    | @app _ _ fn arg dom _ _ left right =>
      cases first : compile decls library fuel group fn <;>
        cases second : compile decls library fuel group arg <;> simp [first, second] at built
      subst term
      apply Decorated.app (rank table dom) (ih left first)
      rw [← guards_restrict]
      exact ih right second
    | @bind mode ctx ann value body ty result _ arg child =>
      cases first : compile decls library fuel group body <;>
        cases second : compile decls library fuel group value <;> simp [first, second] at built
      subst term
      apply Decorated.app (ctx := guards table ctx) (rank table ty)
        (Decorated.lam (r := rank table ty) (zone := zoneOf mode) (ih child first))
      rw [← guards_restrict]
      exact ih arg second
    | @con _ _ family args tag fields slot layout types _ _ _ _ values =>
      cases lookup : decls[family]? <;> simp [lookup] at built
      rename_i decl
      cases found : decl.constructors[tag]? <;> simp [found] at built
      rename_i shape
      by_cases size : shape.length = fields.length
      · cases eq : fields.mapM (compile decls library fuel group) <;> simp [guard, size, eq] at built
        subst term
        exact fields_guard values (fun h eq => ih h eq) eq (constructor_guard _ _ _ _
          (List.getElem?_eq_some_iff.mp found).choose)
      · simp [guard, size] at built; cases built
    | @cases _ _ _ ann _ _ _ _ _ scrut found same _ handlers _ =>
      exact match_guard (ann := ann) (library := library) (fuel := fuel) (group := group)
        valid scrut found same handlers (fun h eq => ih h eq) built

theorem admitted_guard {decls library main result fuel term} (admitted : Admits decls library main result)
    (built : compile decls library fuel none main = some term) : Decorated [] term := by
  obtain ⟨table, ty, valid, _, checked⟩ := admitted
  exact compile_guard valid fuel (group := none) checked built

end LSL.Source.Scott
