import Formalization.Layers

namespace LSL.Source.Unfold

def Finite : Expr → Prop
  | .recur _ => False
  | .lam _ body => Finite body
  | .app fn arg | .bind _ fn arg => Finite fn ∧ Finite arg
  | .con _ _ _ fields => ∀ item ∈ fields, Finite item
  | .casesOnData test _ arms _ => Finite test ∧ ∀ item ∈ arms, Finite item
  | _ => True

def Acyclic (library : List Group) :=
  ∀ group ∈ library, ∀ entry ∈ group.members, Finite entry.body

theorem finiteRedirect (width arity : Nat) (expr : Expr) : Finite (redirect width arity expr) := by
  induction expr using Expr.rec (motive_2 := fun items => ∀ item ∈ items.map (redirect width arity), Finite item) with
  | var | ref | recur => simp [redirect, Finite]
  | lam _ _ ih => rw [redirect, Finite]; exact ih
  | app _ _ left right | bind _ _ _ left right => rw [redirect, Finite]; exact ⟨left, right⟩
  | con _ _ _ _ ih => rw [redirect, Finite]; exact ih
  | casesOnData _ _ _ _ test arms => rw [redirect, Finite]; exact ⟨test, arms⟩
  | nil => rename_i item mem; simp at mem
  | cons _ _ first rest =>
    rename_i item mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact first
    exact rest item tail

variable {lib frontier : List Group} {depth : Nat} {decls : List DataDecl} {table : Table}
  {expr : Expr} {result : Ty} {rankedTy : Ranked} {value : Value}

theorem acyclic (closed : Acyclic frontier) : Acyclic (tower lib frontier depth) := by
  induction depth with
  | zero => exact closed
  | succ depth ih =>
    intro group mem entry found
    rw [tower, List.mem_append] at mem
    rcases mem with head | tail
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp head
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp found
      exact finiteRedirect _ _ _
    exact ih group tail entry found

def Builds {α : Type} (go : Nat → Option α) := ∃ bound, ∀ limit ≥ bound, ∃ output, go limit = some output

open Scott

private theorem both {α β γ : Type} {first : Nat → Option α} {second : Nat → Option β}
    (left : Builds first) (right : Builds second) (combine : α → β → γ) :
    Builds (fun limit => do return combine (← first limit) (← second limit)) := by
  obtain ⟨firstBound, getFirst⟩ := left
  obtain ⟨secondBound, getSecond⟩ := right
  refine ⟨max firstBound secondBound, ?_⟩
  intro limit enough
  obtain ⟨_, hit⟩ := getFirst limit (by omega)
  obtain ⟨_, found⟩ := getSecond limit (by omega)
  simp [hit, found]

private theorem later {α : Type} {go : Nat → Option α} (ready : Builds (fun limit => go (limit + 1))) : Builds go := by
  obtain ⟨bound, get⟩ := ready
  refine ⟨bound + 1, ?_⟩
  intro limit enough
  cases limit with | zero => omega | succ limit => exact get limit (by omega)

private def offset (site : Site) := site.elim 0 (· + 1)

theorem fieldsSize {scope ctx items types} (ok : Fields scope ctx items types) : items.length = types.length := by
  induction items generalizing types with
  | nil => cases ok; rfl
  | cons _ _ ih => cases ok with | cons _ rest => exact congrArg Nat.succ (ih rest)

theorem branchesSize {scope ctx ty items types} (ok : Branches scope ctx ty items types) : items.length = types.length := by
  induction items generalizing types with
  | nil => cases ok; rfl
  | cons _ _ ih => cases ok with | cons _ rest => exact congrArg Nat.succ (ih rest)

private theorem buildBody {site : Site} {params iface mode ctx} (valid : TableOK decls table)
    (imports : ∀ index member args ty, exports table (lib.drop (offset site)) index member args ty →
      ∀ annotations, Builds (fun limit => Scott.compile decls lib limit site (.ref index member annotations)))
    (checked : Checks ⟨table, params, iface, exports table (lib.drop (offset site))⟩ mode ctx expr rankedTy)
    (finite : Finite expr) : Builds (fun limit => Scott.compile decls lib limit site expr) := by
  let go := fun limit => Scott.compile decls lib limit site
  refine Checks.rec (scope := ⟨table, params, iface, exports table (lib.drop (offset site))⟩)
    (motive_1 := fun _ _ item _ _ => Finite item → Builds (fun limit => go limit item))
    (motive_2 := fun _ items _ _ => (∀ item ∈ items, Finite item) → Builds (fun limit => items.mapM (go limit)))
    (motive_3 := fun _ _ items _ _ => (∀ item ∈ items, Finite item) → ∀ signatures : List (List Ty),
      signatures.length = items.length → Builds (fun limit => (signatures.zip items).mapM (fun pair => do
        return lambdas pair.1.length (← go limit pair.2))))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ checked finite
  · intros; apply later; exact ⟨0, by intros; simp [go, Scott.compile]⟩
  · intro _ _ index member args types ty _ found _
    exact imports index member types ty found args
  · intro _ _ _ _ _ bad; simp [Finite] at bad
  · intro _ _ _ _ _ _ _ _ _ ih ok
    rw [Finite] at ok
    obtain ⟨bound, get⟩ := ih ok
    apply later; refine ⟨bound, fun limit enough => ?_⟩
    obtain ⟨_, hit⟩ := get limit enough
    simp [go] at hit; simp [go, Scott.compile, hit]
  · intro _ _ _ _ _ _ _ _ _ first second ok
    rw [Finite] at ok
    apply later
    simpa only [go, Scott.compile] using both (first ok.1) (second ok.2) Term.app
  · intro _ _ _ _ _ _ _ _ _ _ first second ok
    rw [Finite] at ok
    apply later
    simpa only [go, Scott.compile] using both (second ok.2) (first ok.1) (fun body arg => Term.app (.lam .o body) arg)
  · intro _ _ _ _ tag fields _ layout types found family _ row values ih ok
    obtain ⟨decl, lookup, _, _, fits, _⟩ := valid layout (List.mem_of_getElem? found)
    rw [family] at lookup
    obtain ⟨signature, present, matchArgs⟩ := member_at fits row
    have size := (StackRoute.arityEq matchArgs).trans (fieldsSize values).symm
    rw [Finite] at ok
    obtain ⟨bound, get⟩ := ih ok
    apply later; refine ⟨bound, fun limit enough => ?_⟩
    obtain ⟨_, hit⟩ := get limit enough
    unfold go at hit; simp [go, Scott.compile, lookup, present, guard, size, hit]
  · intro _ _ _ _ _ _ layout _ _ _ found family _ branches _ test arms ok
    obtain ⟨decl, lookup, _, _, fits, _⟩ := valid layout (List.mem_of_getElem? found)
    rw [family] at lookup
    have size := (StackRoute.rowsSize fits).trans (branchesSize branches).symm
    rw [Finite] at ok
    obtain ⟨left, getTest⟩ := test ok.1
    obtain ⟨right, getArms⟩ := arms ok.2 decl.constructors size
    apply later; refine ⟨max left right, fun limit enough => ?_⟩
    obtain ⟨_, first⟩ := getTest limit (by omega)
    obtain ⟨_, second⟩ := getArms limit (by omega)
    unfold go at first second
    simp at second
    simp [go, Scott.compile, lookup, guard, size, first, second]
  · intros; exact ⟨0, by intros; exact ⟨[], rfl⟩⟩
  · intro _ _ _ _ _ _ _ first rest ok
    simp only [List.forall_mem_cons] at ok
    simpa only [List.mapM_cons] using both (first ok.1) (rest ok.2) List.cons
  · intro _ _ _ signatures size; cases signatures <;> simp at size; exact ⟨0, by intros; exact ⟨[], rfl⟩⟩
  · intro _ _ _ _ _ _ _ _ first rest ok signatures size
    cases signatures with
    | nil => simp at size
    | cons signature tail =>
      simp only [List.forall_mem_cons] at ok
      obtain ⟨left, head⟩ := first ok.1
      obtain ⟨right, more⟩ := rest ok.2 tail (by simpa using size)
      refine ⟨max left right, fun limit enough => ?_⟩
      obtain ⟨_, hit⟩ := head limit (by omega)
      obtain ⟨_, found⟩ := more limit (by omega)
      simp only [List.zip_cons_cons, List.mapM_cons, hit, found]
      exact ⟨_, rfl⟩

private theorem finiteMain {mode ctx}
    (checked : Checks ⟨table, [], [], exports table lib⟩ mode ctx expr rankedTy) : Finite expr := by
  induction checked using Checks.rec
    (motive_2 := fun _ items _ _ => ∀ item ∈ items, Finite item)
    (motive_3 := fun _ _ items _ _ => ∀ item ∈ items, Finite item) with
  | recur hit => simp at hit
  | var | ref => simp [Finite]
  | lam _ _ child | con _ _ _ _ _ child => rw [Finite]; exact child
  | app _ _ first second | bind _ _ _ first second | cases _ _ _ _ _ _ first second =>
    rw [Finite]; exact ⟨first, second⟩
  | _ => grind

theorem builds (admitted : Admits decls lib expr result) (closed : Acyclic lib) :
    Builds (fun limit => Scott.compile decls lib limit none expr) := by
  obtain ⟨table, ty, valid, _, checked⟩ := admitted
  have aux (remaining : Nat) (site : Site) (size : lib.length ≤ offset site + remaining)
      {params iface mode ctx item kind}
      (ok : Checks ⟨table, params, iface, exports table (lib.drop (offset site))⟩ mode ctx item kind)
      (finite : Finite item) : Builds (fun limit => Scott.compile decls lib limit site item) := by
    induction remaining using Nat.strongRecOn generalizing site params iface mode ctx item kind with
    | ind remaining ih =>
      refine buildBody valid ?_ ok finite
      intro index member args result imported annotations
      have absolute := (dropped (offset site)).mp imported
      have eq : resolveGroup site index = offset site + index := by cases site <;> simp [resolveGroup, offset]
      obtain ⟨body, interface, found, bodyOk⟩ := import_checked absolute
      obtain ⟨group, _, present, instanceOk, hit⟩ := atGroup.mp absolute
      obtain ⟨entry, entryAt, _⟩ := member_at instanceOk.2.2 hit
      have bound := (List.getElem?_eq_some_iff.mp present).choose
      have bodyFinite : Finite body := by
        simp [lookupBody, present, entryAt] at found
        rw [← found]
        exact closed group (List.mem_of_getElem? present) entry (List.mem_of_getElem? entryAt)
      obtain ⟨limit, get⟩ := ih (remaining - 1) (by omega) (some (offset site + index))
        (by change lib.length ≤ offset site + index + 1 + (remaining - 1); omega) bodyOk bodyFinite
      apply later
      refine ⟨limit, fun fuel enough => ?_⟩
      obtain ⟨term, built⟩ := get fuel enough
      exact ⟨term, by simp [Scott.compile, eq, found, built]⟩
  exact aux lib.length none (by simp [offset]) checked (finiteMain checked)

theorem recursiveCorrect (valid : TableOK decls table) (fits : Fits table [] result rankedTy)
    (checked : Checks ⟨table, [], [], exports table lib⟩ false [] expr rankedTy)
    (covers : Covers table lib frontier) (closed : Acyclic frontier) (done : Evaluates lib expr value) :
    ∃ bound, ∀ depth ≥ bound, ∃ minimum, ∀ limit ≥ minimum, ∃ term expected,
      compile decls lib frontier depth limit expr = some term ∧ OrderedReturns (share term) ∧
      Scott.encode decls value = some expected ∧ ReadsBack (share term) expected := by
  obtain ⟨bound, soundAt⟩ := readback valid fits checked covers done
  refine ⟨bound, fun depth enough => ?_⟩
  obtain ⟨minimum, get⟩ := builds (ranked (depth := depth) valid fits checked covers) (acyclic closed)
  refine ⟨minimum, fun limit large => ?_⟩
  obtain ⟨term, built⟩ := get limit large
  obtain ⟨expected, encoded, reads⟩ := soundAt depth enough limit term built
  exact ⟨term, expected, built, ordered valid fits checked covers (depth := depth) (limit := limit) built, encoded, reads⟩

private theorem lookupAppend {group member body} (found : lookupBody lib group member = some body) :
    lookupBody (lib ++ frontier) group member = some body := by
  cases hit : lib[group]? with
  | none => simp [lookupBody, hit] at found
  | some block =>
    unfold lookupBody
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]
    exact found

private theorem forceAppend {fuel thunk head} (done : force lib fuel thunk = some head) :
    force (lib ++ frontier) fuel thunk = some head := by
  induction fuel generalizing thunk head with
  | zero => cases done
  | succ fuel ih =>
    cases thunk with
    | delay site item env =>
      rw [force.eq_def] at done ⊢
      cases item with
      | var =>
        obtain ⟨_, hit, run⟩ := Option.bind_eq_some_iff.mp done
        exact Option.bind_eq_some_iff.mpr ⟨_, hit, ih run⟩
      | ref =>
        obtain ⟨_, hit, run⟩ := Option.bind_eq_some_iff.mp done
        exact Option.bind_eq_some_iff.mpr ⟨_, lookupAppend hit, ih run⟩
      | recur =>
        obtain ⟨_, siteHit, rest⟩ := Option.bind_eq_some_iff.mp done
        obtain ⟨_, hit, run⟩ := Option.bind_eq_some_iff.mp rest
        exact Option.bind_eq_some_iff.mpr ⟨_, siteHit, Option.bind_eq_some_iff.mpr ⟨_, lookupAppend hit, ih run⟩⟩
      | lam | con => exact done
      | bind => exact ih done
      | app =>
        obtain ⟨first, run, rest⟩ := Option.bind_eq_some_iff.mp done
        refine Option.bind_eq_some_iff.mpr ⟨_, ih run, ?_⟩
        cases first with
        | fn => exact ih rest
        | con => cases rest
      | casesOnData =>
        obtain ⟨first, run, rest⟩ := Option.bind_eq_some_iff.mp done
        refine Option.bind_eq_some_iff.mpr ⟨_, ih run, ?_⟩
        cases first with
        | fn => cases rest
        | con =>
          obtain ⟨_, test, next⟩ := Option.bind_eq_some_iff.mp rest
          obtain ⟨_, hit, last⟩ := Option.bind_eq_some_iff.mp next
          exact Option.bind_eq_some_iff.mpr ⟨_, test, Option.bind_eq_some_iff.mpr ⟨_, hit, ih last⟩⟩

private theorem observeAppend {fuel thunk} (done : observe lib fuel thunk = some value) :
    observe (lib ++ frontier) fuel thunk = some value := by
  induction fuel generalizing thunk value with
  | zero => cases done
  | succ fuel ih =>
    have children (fields : List Thunk) (values : List Value)
        (observed : fields.mapM (observe lib fuel) = some values) :
        fields.mapM (observe (lib ++ frontier) fuel) = some values := by
      induction fields generalizing values with
      | nil => exact observed
      | cons field fields more =>
        rw [List.mapM_cons] at observed ⊢
        obtain ⟨_, hit, next⟩ := Option.bind_eq_some_iff.mp observed
        obtain ⟨_, tail, last⟩ := Option.bind_eq_some_iff.mp next
        exact Option.bind_eq_some_iff.mpr ⟨_, ih hit, Option.bind_eq_some_iff.mpr ⟨_, more _ tail, last⟩⟩
    rw [observe] at done ⊢
    obtain ⟨head, run, rest⟩ := Option.bind_eq_some_iff.mp done
    refine Option.bind_eq_some_iff.mpr ⟨_, forceAppend run, ?_⟩
    cases head with
    | fn => cases rest
    | con =>
      obtain ⟨_, observed, last⟩ := Option.bind_eq_some_iff.mp rest
      exact Option.bind_eq_some_iff.mpr ⟨_, children _ _ observed, last⟩

theorem completePrefix {fuel} (done : evaluate (tower lib [] depth) fuel expr = some value) :
    evaluate (tower lib frontier depth) fuel expr = some value := by
  have splitTower : tower lib frontier depth = tower lib [] depth ++ frontier := by
    clear done
    induction depth with
    | zero => simp [tower]
    | succ depth ih => simp [tower, ih, List.append_assoc]
  rw [splitTower]
  exact observeAppend done

theorem finiteObservation (admitted : Admits decls lib expr result) :
    Evaluates lib expr value ↔ ∃ depth, Evaluates (tower lib [] depth) expr value := by
  constructor
  · intro done
    obtain ⟨bound, stable⟩ := stabilizes admitted done
    exact ⟨bound, stable bound (Nat.le_refl _) []⟩
  · rintro ⟨steps, fuel, done⟩
    have join : tower lib (tower lib [] (budget fuel)) steps = tower lib [] (budget fuel + steps) := by
      clear done
      induction steps with
      | zero => rfl
      | succ steps ih => exact congrArg (lib.map (layer lib.length) ++ ·) ih
    have run := completePrefix (frontier := tower lib [] (budget fuel)) done
    rw [join] at run
    exact ⟨fuel, (agreement admitted (Nat.le_add_right _ _)).mp run⟩

theorem prefixCorrect (admitted : Admits decls lib expr result)
    (observed : Evaluates (tower lib [] depth) expr value)
    (typed : Admits decls (tower lib frontier depth) expr result) (closed : Acyclic frontier) :
    Evaluates lib expr value ∧
    ∃ minimum, ∀ limit ≥ minimum, ∃ term expected,
      compile decls lib frontier depth limit expr = some term ∧ OrderedReturns (share term) ∧
      Scott.encode decls value = some expected ∧ ReadsBack (share term) expected := by
  refine ⟨(finiteObservation admitted).mpr ⟨depth, observed⟩, ?_⟩
  obtain ⟨fuel, done⟩ := observed
  obtain ⟨minimum, get⟩ := builds typed (acyclic closed)
  refine ⟨minimum, fun limit large => ?_⟩
  obtain ⟨term, built⟩ := get limit large
  obtain ⟨expected, encoded, reads⟩ := Scott.StackRoute.correct typed value ⟨fuel, completePrefix done⟩ limit term built
  exact ⟨term, expected, built, Scott.StackRoute.admittedOrdered typed built, encoded, reads⟩

end LSL.Source.Unfold
