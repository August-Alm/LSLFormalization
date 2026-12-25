import Formalization.OpenBeta
import Formalization.Finite

namespace LSL.Source.OpenScott

open Scott Recursive

private def Produces {α : Type} (go : Nat → Option α) (out : α) :=
  ∃ bound, ∀ fuel ≥ bound, go fuel = some out

private def Paired {α : Type} (rel : α → α → Prop) (first second : Nat → Option α) :=
  ∃ raw closed, Produces first raw ∧ Produces second closed ∧ rel raw closed

private theorem later {α : Type} {rel : α → α → Prop} {first second : Nat → Option α}
    (done : Paired rel (fun fuel => first (fuel + 1)) (fun fuel => second (fuel + 1))) : Paired rel first second := by
  obtain ⟨raw, closed, ⟨lo, left⟩, ⟨hi, right⟩, eq⟩ := done
  exact ⟨_, _, ⟨lo + 1, by rintro (_ | fuel) enough; omega; exact left fuel (by omega)⟩,
    ⟨hi + 1, by rintro (_ | fuel) enough; omega; exact right fuel (by omega)⟩, eq⟩

private theorem both {α β γ : Type} {first second : Nat → Option α} {third fourth : Nat → Option β}
    {one : α → α → Prop} {two : β → β → Prop} {out : γ → γ → Prop}
    (left : Paired one first second) (right : Paired two third fourth) (combine : α → β → γ)
    (join : ∀ {src dst arg val}, one src dst → two arg val → out (combine src arg) (combine dst val)) :
    Paired out (fun fuel => do return combine (← first fuel) (← third fuel))
      (fun fuel => do return combine (← second fuel) (← fourth fuel)) := by
  obtain ⟨_, _, ⟨low, get⟩, ⟨high, other⟩, eq⟩ := left
  obtain ⟨_, _, ⟨start, hit⟩, ⟨stop, last⟩, same⟩ := right
  exact ⟨_, _, ⟨max low start, fun fuel le => by simp [get fuel (by omega), hit fuel (by omega)]⟩,
    ⟨max high stop, fun fuel le => by simp [other fuel (by omega), last fuel (by omega)]⟩, join eq same⟩

private theorem unary {α β : Type} {first second : Nat → Option α} {one : α → α → Prop} {out : β → β → Prop}
    (left : Paired one first second) (wrap : α → β) (lift : ∀ {src dst}, one src dst → out (wrap src) (wrap dst)) :
    Paired out (fun fuel => do return wrap (← first fuel)) (fun fuel => do return wrap (← second fuel)) := by
  obtain ⟨_, _, ⟨low, get⟩, ⟨high, other⟩, eq⟩ := left
  exact ⟨_, _, ⟨low, fun fuel le => by simp [get fuel le]⟩,
    ⟨high, fun fuel le => by simp [other fuel le]⟩, lift eq⟩

private def Same (env : Blocked.Library) (depth : Nat) (raw closed : Term) :=
  mask depth (place env 0 depth raw) = erase closed

private def Row (env : Blocked.Library) (depth : Nat) (raw closed : List Term) :=
  raw.map (fun item => mask depth (place env 0 depth item)) = closed.map erase

variable {env : Blocked.Library} {depth : Nat} {raw closed : Term} {table : Table} {decls : List DataDecl}
  {lib copies : List Group} {site dest : Option Nat}

private theorem sameLams (count : Nat) (eq : Same env (depth + count) raw closed) :
    Same env depth (lambdas count raw) (lambdas count closed) := by
  induction count generalizing depth with
  | zero => exact eq
  | succ count ih =>
    rw [show depth + count.succ = depth + 1 + count by omega] at eq
    exact congrArg Tm.lam (ih eq)

private theorem sameApps {args vals} (eq : Same env depth raw closed) (row : Row env depth args vals) :
    Same env depth (args.foldl Term.app raw) (vals.foldl Term.app closed) := by
  induction args generalizing vals raw closed with
  | nil => cases vals with | nil => exact eq | cons => cases row
  | cons first rest ih =>
    cases vals with
    | nil => cases row
    | cons head tail =>
      obtain ⟨one, more⟩ := List.cons.inj row
      apply ih (raw := .app raw first) (closed := .app closed head) _ more
      simp only [Same, place, mask, erase] at eq ⊢; rw [eq]; exact congrArg _ one

private theorem sameCtor {count tag arity} (valid : tag < count) :
    Same env depth (constructor count tag arity) (constructor count tag arity) := by
  unfold constructor
  apply sameLams; apply sameLams; apply sameApps
  · simp [Same, place, mask, erase, show count - 1 - tag < depth + arity + count by omega]
  · unfold Row; rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro index mem
    have lt : index < arity := by simpa using mem
    simp [place, mask, erase, show count + index < depth + arity + count by omega]

private def PairCode (decls : List DataDecl) (copies : List Group) (site dest : Option Nat)
    (env : Blocked.Library) (depth : Nat) (expr target : Expr) :=
  Paired (Same env depth) (fun fuel => compile decls site fuel depth expr)
    (fun fuel => Scott.compile decls copies fuel dest target)

private theorem paired {scope : Scope} {mode ctx expr ty} {rewrite : Expr → Expr}
    (ok : TableOK decls scope.table)
    (var : ∀ idx, rewrite (.var idx) = .var idx)
    (lam : ∀ ann body, rewrite (.lam ann body) = .lam ann (rewrite body))
    (app : ∀ fn arg, rewrite (.app fn arg) = .app (rewrite fn) (rewrite arg))
    (bind : ∀ ann arg body, rewrite (.bind ann arg body) = .bind ann (rewrite arg) (rewrite body))
    (con : ∀ family args tag fields, rewrite (.con family args tag fields) = .con family args tag (fields.map rewrite))
    (casesEq : ∀ test ann arms family, rewrite (.casesOnData test ann arms family) =
      .casesOnData (rewrite test) ann (arms.map rewrite) family)
    (refs : ∀ index member params result, scope.imports index member params result → ∀ args num,
      PairCode decls copies site dest env num (.ref index member args) (rewrite (.ref index member args)))
    (recur : ∀ member result, scope.recursive[member]? = some result → ∀ num,
      PairCode decls copies site dest env num (.recur member) (rewrite (.recur member)))
    (checked : Checks scope mode ctx expr ty) : PairCode decls copies site dest env ctx.length expr (rewrite expr) := by
  let go := fun num fuel => compile decls site fuel num
  let aux := fun fuel => Scott.compile decls copies fuel dest
  refine Checks.rec (scope := scope)
    (motive_1 := fun _ localCtx item _ _ => PairCode decls copies site dest env localCtx.length item (rewrite item))
    (motive_2 := fun localCtx items _ _ => Paired (Row env localCtx.length)
      (fun fuel => items.mapM (go localCtx.length fuel)) (fun fuel => (items.map rewrite).mapM (aux fuel)))
    (motive_3 := fun localCtx _ items rows _ => ∀ signatures params,
      PairwiseOn (FitsArgs scope.table params) signatures rows → Paired (Row env localCtx.length)
        (fun fuel => (signatures.zip items).mapM fun pair => do
          return lambdas pair.1.length (← go (localCtx.length + pair.1.length) fuel pair.2))
        (fun fuel => (signatures.zip (items.map rewrite)).mapM fun pair => do
          return lambdas pair.1.length (← aux fuel pair.2)))
    ?_ (fun _ imported => refs _ _ _ _ imported _ _) (fun found => recur _ _ found _) ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ checked
  · intro _ _ index _ _ found _
    have lt := (List.getElem?_eq_some_iff.mp found).choose
    rw [var]; apply later
    exact ⟨.var index [], .var index [], ⟨0, by intros; simp [compile, guard, lt]⟩, ⟨0, by intros; rfl⟩,
      by simp [Same, place, mask, erase, lt]⟩
  · intro _ _ _ _ _ _ _ _ _ child
    rw [lam]; apply later
    exact unary child (Term.lam .o) (fun eq => congrArg Tm.lam eq)
  · intro _ _ _ _ _ _ _ _ _ first second
    rw [app]; apply later
    simp only [PairCode, restrict, List.length_map] at second
    exact both first second Term.app (fun eq hit => by simp only [Same, place, mask, erase] at *; rw [eq, hit])
  · intro _ _ _ _ _ _ _ _ _ _ arg body
    rw [bind]; apply later
    simp only [PairCode, restrict, List.length_map] at arg
    exact both body arg (fun child val => Term.app (.lam .o child) val) (fun eq hit => by
      simp only [Same, List.length_cons, place, mask, erase] at eq hit ⊢; rw [eq, hit])
  · intro _ localCtx _ _ tag items _ layout _ found family _ row values parts
    obtain ⟨decl, lookup, _, _, fits, _⟩ := ok layout (List.mem_of_getElem? found)
    rw [family] at lookup
    obtain ⟨signature, present, matchArgs⟩ := member_at fits row
    have size := (StackRoute.arityEq matchArgs).trans (Unfold.fieldsSize values).symm
    rw [con]; apply later
    simpa [compile, Scott.compile, lookup, present, size, guard, go, aux] using
      unary (out := Same env localCtx.length) parts (fun args => args.foldl Term.app (constructor decl.constructors.length tag items.length))
      (fun eq => sameApps (sameCtor (List.getElem?_eq_some_iff.mp present).choose) eq)
  · intro _ localCtx _ _ _ _ layout _ _ _ found family _ branches _ test arms
    obtain ⟨decl, lookup, _, _, fits, _⟩ := ok layout (List.mem_of_getElem? found)
    rw [family] at lookup
    have size := (StackRoute.rowsSize fits).trans (Unfold.branchesSize branches).symm
    rw [casesEq]; apply later
    simpa [compile, Scott.compile, lookup, size, guard, go, aux] using
      both (out := Same env localCtx.length) (arms _ _ fits) test (fun args fn => args.foldl Term.app fn) (fun row eq => sameApps eq row)
  · exact ⟨[], [], ⟨0, by intros; rfl⟩, ⟨0, by intros; rfl⟩, rfl⟩
  · intro localCtx _ _ _ _ _ _ first rest
    simp only [PairCode, restrict, List.length_map] at first
    simpa [go, aux, List.mapM_cons] using both (out := Row env localCtx.length) first rest List.cons (fun eq hit => by
      simp only [Row, List.map_cons, Same] at eq hit ⊢; rw [eq, hit])
  · intro _ _ _ _ fits; cases fits
    exact ⟨[], [], ⟨0, by intros; rfl⟩, ⟨0, by intros; rfl⟩, rfl⟩
  · intro localCtx result _ _ fields _ _ _ first rest signatures params fits
    cases fits with
    | @cons signature types _ _ fit more =>
      have size : (branchContext scope.table result fields localCtx).length = localCtx.length + signature.length := by
        simp [branchContext, restrict, StackRoute.arityEq fit, Nat.add_comm]
      rw [size] at first
      have head := unary (out := Same env localCtx.length) first (lambdas signature.length)
        (fun eq => sameLams _ eq)
      simpa [go, aux, List.mapM_cons] using both (out := Row env localCtx.length) head (rest _ _ more) List.cons (fun eq hit => by
        simp only [Row, List.map_cons, Same] at eq hit ⊢; rw [eq, hit])

private def Aligned (decls : List DataDecl) (table : Table) (lib copies : List Group)
    (base : Nat) (env : Blocked.Library) :=
  ∀ index member params result, exports table lib index member params result →
    ∃ expr code, lookupBody copies (base + index) member = some expr ∧
      Produces (fun fuel => Scott.compile decls copies fuel (some (base + index)) expr) code ∧
      mask 0 (env (key index member)) = erase code

variable {base : Nat}

private theorem callPair {index member params result target args expr}
    (aligned : Aligned decls table lib copies base env) (exported : exports table lib index member params result)
    (src : Unfold.call site expr = some (index, member)) (dst : resolveGroup dest target = base + index) :
    PairCode decls copies site dest env depth expr (.ref target member args) := by
  obtain ⟨body, code, hit, ⟨bound, built⟩, eq⟩ := aligned _ _ _ _ exported
  apply later
  refine ⟨port depth index member, code, ⟨0, ?_⟩, ⟨bound, ?_⟩, ?_⟩
  · intro fuel _
    cases expr <;> simp [Unfold.call] at src
    · simp [compile, src.1, src.2]
    · cases site <;> simp_all [compile]
  · intro fuel enough; simp [Scott.compile, dst, hit, built fuel enough]
  · simpa [Same, port, place, Nat.not_lt.mpr (Nat.le_add_right _ _), maskShift] using eq

private def hole : Expr :=
  let fn := Expr.lam .base (.app (.var 0) (.var 0))
  .app fn fn

private def boundary (lib : List Group) : List Group := lib.map fun (block : Group) =>
  { block with members := block.members.map fun (entry : Definition) => { entry with body := hole } }

private theorem cut (suffix : copies.drop base = boundary lib) : Aligned decls table lib copies base portsOnly := by
  intro index member params result exported
  obtain ⟨block, iface, found, valid, selected⟩ := Unfold.atGroup.mp exported
  obtain ⟨entry, hit, _⟩ := member_at valid.2.2 selected
  let fn := Term.lam .o (.app (.var 0 []) (.var 0 []))
  refine ⟨hole, .app fn fn, ?_, ⟨4, ?_⟩, rfl⟩
  · simp [lookupBody, ← List.getElem?_drop, suffix, boundary, found, hit]
  · intro fuel enough
    obtain ⟨num, rfl⟩ : ∃ num, fuel = num + 4 := ⟨fuel - 4, by omega⟩
    rfl

inductive Layers (decls : List DataDecl) (lib : List Group) : Nat → Blocked.Library → Prop where
  | zero : Layers decls lib 0 portsOnly
  | more {count env next} : Layers decls lib count env →
      (∀ requested, next requested = portsOnly requested ∨
        ∃ body, Compiled decls lib requested body ∧ next requested = place env 0 0 body) →
      Layers decls lib (count + 1) next

theorem Layers.provides {count} (layers : Layers decls lib count env) (ok : TableOK decls table) :
    Provides table lib env := by
  induction layers with
  | zero => exact blocked
  | @more count prev next _ entries ih =>
    intro index member params result exported ctx mode
    rcases entries (key index member) with same | ⟨body, compiled, same⟩
    · rw [same]; exact blocked (table := table) (lib := lib) _ _ _ _ exported ctx mode
    · rw [same]
      simpa [Blocked.supply] using replacement ok ih compiled index member params result exported ctx mode

private def Entry (decls : List DataDecl) (lib copies : List Group) (base : Nat) (env : Blocked.Library)
    (requested : Nat) (out : Term) :=
  (∃ body, Compiled decls lib requested body ∧ out = place env 0 0 body) ∧
  ∃ index member expr code, requested = key index member ∧ lookupBody copies (base + index) member = some expr ∧
    Produces (fun fuel => Scott.compile decls copies fuel (some (base + index)) expr) code ∧
    mask 0 out = erase code

private theorem entryAt {index member params result}
    (ok : TableOK decls table) (aligned : Aligned decls table lib copies (base + lib.length) env)
    (first : ∀ idx block, lib[idx]? = some block → copies[base + idx]? = some (Unfold.layer lib.length block))
    (exported : exports table lib index member params result) :
    ∃ out, Entry decls lib copies base env (key index member) out := by
  obtain ⟨block, iface, found, valid, selected⟩ := Unfold.atGroup.mp exported
  obtain ⟨entry, hit, _, checked⟩ := member_at valid.2.2 selected
  have lt := (List.getElem?_eq_some_iff.mp found).choose
  have pairedBody : PairCode decls copies (some index) (some (base + index)) env 0 entry.body
      (Unfold.redirect lib.length block.arity entry.body) := by
    apply paired (scope := ⟨table, params, iface, exports table (lib.drop (index + 1))⟩) ok
      (by intros; rw [Unfold.redirect]) (by intros; rw [Unfold.redirect])
      (by intros; rw [Unfold.redirect]) (by intros; rw [Unfold.redirect])
      (by intros; simp [Unfold.redirect]) (by intros; simp [Unfold.redirect]) _ _ checked
    · intro idx name args kind imported annotations num
      rw [Unfold.redirect]
      exact callPair aligned ((Unfold.dropped (index + 1)).mp imported) rfl (by simp [resolveGroup]; omega)
    · intro name kind atIndex num
      rw [Unfold.redirect]
      have recur : exports table lib index name params kind :=
        Unfold.atGroup.mpr ⟨block, iface, found, valid, atIndex⟩
      exact callPair aligned recur rfl (by simp [resolveGroup]; omega)
  obtain ⟨raw, closed, ⟨low, built⟩, comp, same⟩ := pairedBody
  refine ⟨place env 0 0 raw, ⟨raw, ⟨index, member, entry.body, low, rfl, ?_, built low (Nat.le_refl _)⟩, rfl⟩,
    index, member, _, closed, rfl, ?_, comp, same⟩
  · simp [lookupBody, found, hit]
  · simp [lookupBody, first _ _ found, Unfold.layer, hit]

private theorem align {count} (ok : TableOK decls table)
    (suffix : copies.drop base = Unfold.tower lib (boundary lib) count) :
    ∃ env, Layers decls lib count env ∧ Aligned decls table lib copies base env := by
  classical
  induction count generalizing base with
  | zero => exact ⟨_, .zero, cut suffix⟩
  | succ count ih =>
    rw [Unfold.tower] at suffix
    obtain ⟨prev, layers, aligned⟩ := ih (base := base + lib.length) (by rw [← List.drop_drop, suffix]; simp)
    have first : ∀ idx block, lib[idx]? = some block → copies[base + idx]? = some (Unfold.layer lib.length block) := by
      intro idx block found
      rw [← List.getElem?_drop, suffix, List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp found).choose)]
      simp [found]
    let next := fun requested => if hit : ∃ out, Entry decls lib copies base prev requested out then
      Classical.choose hit else portsOnly requested
    refine ⟨next, .more layers ?_, ?_⟩
    · intro requested; unfold next; split
      · rename_i hit; exact .inr (Classical.choose_spec hit).1
      · exact .inl rfl
    · intro index member params result exported
      have hit := entryAt ok aligned first exported
      have chosen : Entry decls lib copies base prev (key index member) (next (key index member)) := by
        simp only [next, dite_eq_left hit]; exact Classical.choose_spec hit
      obtain ⟨target, name, expr, code, eq, found, built, same⟩ := chosen.2
      obtain ⟨rfl, rfl⟩ := key_injective eq
      exact ⟨expr, code, found, built, same⟩

private theorem maskShape {other : Term} (eq : erase raw = erase other) : mask depth raw = mask depth other := by
  induction raw generalizing depth other with
  | var => cases other <;> simp [erase] at eq; subst_vars; rfl
  | lam _ _ ih => cases other <;> simp [erase] at eq; exact congrArg Tm.lam (ih eq)
  | app _ _ left right => cases other <;> simp [erase] at eq; rw [mask, mask, left eq.1, right eq.2]

variable {main : Expr} {result : Ty} {value : Value}

def Expansion (decls : List DataDecl) (lib : List Group) (main : Expr) (count : Nat) (term : Term) :=
  ∃ fuel raw env, compile decls none fuel 0 main = some raw ∧ Layers decls lib count env ∧ term = place env 0 0 raw

def Adequate (decls : List DataDecl) (term : Term) (value : Value) :=
  ∀ graph, erase graph = erase term → ∃ reduct, Steps graph reduct ∧ encode decls value = some (erase reduct)

theorem prefixAdequate (admitted : Admits decls lib main result)
    (observed : Evaluates (Unfold.tower lib [] depth) main value) :
    ∃ term, Expansion decls lib main depth term ∧ Adequate decls term value := by
  obtain ⟨table, ty, ok, _, checked⟩ := admitted
  let copies := Unfold.tower lib (boundary lib) depth
  obtain ⟨env, layers, aligned⟩ := align (copies := copies) (base := 0) (lib := lib) (count := depth) ok (by simp [copies])
  have pair : PairCode decls copies none none env 0 main main := by
    apply paired (rewrite := id) (scope := ⟨table, [], [], exports table lib⟩) ok
      (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
      (by intros; simp) (by intros; simp) _ _ checked
    · intro index member params kind imported annotations num
      exact callPair aligned imported rfl (by simp [resolveGroup])
    · intro member kind found; simp at found
  obtain ⟨raw, closed, ⟨lo, built⟩, ⟨hi, comp⟩, eq⟩ := pair
  refine ⟨place env 0 0 raw, ⟨lo, raw, env, built lo (Nat.le_refl _), layers, rfl⟩, ?_⟩
  obtain ⟨fuel, done⟩ := observed
  have eval : evaluate copies fuel main = some value := Unfold.completePrefix done
  have empty : Env decls copies [] [] := ⟨by simp [Ready], by decide, by simp⟩
  unfold Same at eq
  have scope : Closed 0 (erase closed) := eq ▸ maskClosed
  obtain ⟨output, run, encoded⟩ := observing (empty.delay (comp hi (Nat.le_refl _)) scope) eval
  rw [fixed scope [] (Nat.le_refl _)] at run
  intro graph shape
  apply reflectValue (output := output) _ encoded
  rw [maskShape shape, eq]; exact run

theorem adequate (admitted : Admits decls lib main result) (done : Evaluates lib main value) :
    ∃ depth term, Expansion decls lib main depth term ∧ Adequate decls term value := by
  obtain ⟨count, observed⟩ := (Unfold.finiteObservation admitted).mp done
  exact ⟨count, prefixAdequate admitted observed⟩

theorem Expansion.ordered {term} (expansion : Expansion decls lib main depth term)
    (admitted : Admits decls lib main result) : OrderedReturns (share term) := by
  obtain ⟨_, _, ok, _, checked⟩ := admitted
  obtain ⟨_, _, env, compiled, layers, rfl⟩ := expansion
  exact (ordered_share_iff _).mpr (initial ok checked compiled env (layers.provides ok))

theorem correct (admitted : Admits decls lib main result) (done : Evaluates lib main value) :
    ∃ depth term expected, Expansion decls lib main depth term ∧ encode decls value = some expected ∧
      ReadsBack (share term) expected ∧ ∀ final, Blocked.Extension (share term) final → ReadsBack final expected := by
  obtain ⟨count, term, expanded, beta⟩ := adequate admitted done
  obtain ⟨reduct, steps, encoded⟩ := beta (share term) (shareErase term)
  have reads := graph_value (expanded.ordered admitted) steps encoded
  exact ⟨count, term, erase reduct, expanded, encoded, reads, fun _ more => more.preserves reads⟩

end LSL.Source.OpenScott
