import Formalization.Unfold

namespace LSL.Source.Unfold

def redirect (width arity : Nat) : Expr → Expr
  | .var index => .var index
  | .ref index member args => .ref (width + index) member args
  | .recur member => .ref (width - 1) member ((List.range arity).map Ty.param)
  | .lam ann body => .lam ann (redirect width arity body)
  | .app fn arg => .app (redirect width arity fn) (redirect width arity arg)
  | .bind ann arg body => .bind ann (redirect width arity arg) (redirect width arity body)
  | .con family args tag fields => .con family args tag (fields.map (redirect width arity))
  | .casesOnData test ann arms family => .casesOnData (redirect width arity test) ann (arms.map (redirect width arity)) family

def layer (width : Nat) (group : Group) : Group :=
  { group with members := group.members.map fun entry => { entry with body := redirect width group.arity entry.body } }

def tower (lib frontier : List Group) : Nat → List Group
  | 0 => frontier
  | depth + 1 => lib.map (layer lib.length) ++ tower lib frontier depth

variable {table : Table} {params iface : List Ranked} {lib copies frontier : List Group}
  {src dst : Imports} {site dest : Site} {depth width arity : Nat} {mode : Bool} {ctx : Context} {expr : Expr} {ty : Ranked}

theorem forwardArgs (size : params.length = arity) :
    FitsArgs table params ((List.range arity).map Ty.param) params := by
  have aux (rest : List Ranked) (start : Nat) (hit : ∀ (idx : Nat) arg, rest[idx]? = some arg → params[start + idx]? = some arg) :
      FitsArgs table params ((List.range' start rest.length).map Ty.param) rest := by
    induction rest generalizing start with
    | nil => exact .nil
    | cons arg rest ih =>
      simp only [List.length_cons, List.range'_succ, List.map_cons]
      exact .cons (.param (by simpa using hit 0 arg rfl)) (ih _ (fun idx val found => by
        simpa [Nat.add_assoc, Nat.add_comm 1] using hit (idx + 1) val found))
  subst arity
  rw [List.range_eq_range']
  exact aux params 0 (by simp)

theorem transport {rewrite : Expr → Expr} {requirement : Prop}
    (var : ∀ idx, rewrite (.var idx) = .var idx)
    (lam : ∀ ann body, rewrite (.lam ann body) = .lam ann (rewrite body))
    (app : ∀ fn arg, rewrite (.app fn arg) = .app (rewrite fn) (rewrite arg))
    (bind : ∀ ann arg body, rewrite (.bind ann arg body) = .bind ann (rewrite arg) (rewrite body))
    (con : ∀ family args tag fields, rewrite (.con family args tag fields) = .con family args tag (fields.map rewrite))
    (casesEq : ∀ test ann arms family, rewrite (.casesOnData test ann arms family) =
      .casesOnData (rewrite test) ann (arms.map rewrite) family)
    (refs : ∀ {index member args types result}, FitsArgs table params args types → src index member types result →
      ∀ localMode localCtx, (requirement → Checks ⟨table, params, iface, dst⟩ localMode localCtx (rewrite (.ref index member args)) result) ∧
        Matches lib copies depth site dest (.ref index member args) (rewrite (.ref index member args)))
    (self : ∀ {member result}, iface[member]? = some result → ∀ localMode localCtx,
      (requirement → Checks ⟨table, params, iface, dst⟩ localMode localCtx (rewrite (.recur member)) result) ∧
        Matches lib copies depth site dest (.recur member) (rewrite (.recur member)))
    (checked : Checks ⟨table, params, iface, src⟩ mode ctx expr ty) :
    (requirement → Checks ⟨table, params, iface, dst⟩ mode ctx (rewrite expr) ty) ∧ Matches lib copies depth site dest expr (rewrite expr) := by
  refine Checks.rec (scope := ⟨table, params, iface, src⟩) (motive_1 := fun localMode localCtx item result _ =>
    (requirement → Checks ⟨table, params, iface, dst⟩ localMode localCtx (rewrite item) result) ∧ Matches lib copies depth site dest item (rewrite item))
    (motive_2 := fun localCtx items types _ => (requirement → Fields ⟨table, params, iface, dst⟩ localCtx (items.map rewrite) types) ∧
      Rows lib copies depth site dest items (items.map rewrite))
    (motive_3 := fun localCtx result items types _ => (requirement → Branches ⟨table, params, iface, dst⟩ localCtx result (items.map rewrite) types) ∧
      Rows lib copies depth site dest items (items.map rewrite))
    ?_ (fun fits found => refs fits found _ _) (fun found => self found _ _) ?_ ?_ ?_ ?_ ?_
    ⟨fun _ => .nil, .nil⟩ (fun _ _ first rest => ⟨fun ok => .cons (first.1 ok) (rest.1 ok), .cons first.2 rest.2⟩)
    ⟨fun _ => .nil, .nil⟩ (fun _ _ first rest => ⟨fun ok => .cons (first.1 ok) (rest.1 ok), .cons first.2 rest.2⟩) checked
  · intro _ _ _ _ _ found visible; rw [var]; exact ⟨fun _ => .var found visible, .var⟩
  · intro _ _ _ _ _ _ _ fits _ child; rw [lam]; exact ⟨fun ok => .lam fits (child.1 ok), .lam child.2⟩
  · intro _ _ _ _ _ _ _ _ _ fn arg; rw [app]; exact ⟨fun ok => .app (fn.1 ok) (arg.1 ok), .app fn.2 arg.2⟩
  · intro _ _ _ _ _ _ _ fits _ _ arg body; rw [bind]; exact ⟨fun ok => .bind fits (arg.1 ok) (body.1 ok), .bind arg.2 body.2⟩
  · intro _ _ _ _ _ _ _ _ _ hit eq fits row _ fields; rw [con]; exact ⟨fun ok => .con hit eq fits row (fields.1 ok), .con fields.2⟩
  · intro _ _ _ _ _ _ _ _ _ _ hit eq fits _ le test arms; rw [casesEq]
    exact ⟨fun ok => .cases (test.1 ok) hit eq fits (arms.1 ok) le, .cases test.2 arms.2⟩

def Covers (table : Table) (lib frontier : List Group) :=
  ∀ index member args result, exports table lib index member args result → exports table frontier index member args result

def Aligned (table : Table) (lib copies frontier : List Group) (base depth : Nat) :=
  ∀ index member args result, exports table lib index member args result →
    (Covers table lib frontier → exports table copies (base + index) member args result) ∧
    ∀ site dest expr code, call site expr = some (index, member) → call dest code = some (base + index, member) →
      Matches lib copies depth site dest expr code

theorem dropped {index member} (base : Nat) :
    exports table (lib.drop base) index member params ty ↔ exports table lib (base + index) member params ty := by
  induction base generalizing lib with
  | zero => simp
  | succ base ih =>
    cases lib with
    | nil => simp [exports, noImports]
    | cons first rest => rw [Nat.succ_add]; exact ih (lib := rest)

theorem atGroup {index member} : exports table lib index member params ty ↔
    ∃ group interface, lib[index]? = some group ∧
      Instance table (exports table (lib.drop (index + 1))) group params interface ∧ interface[member]? = some ty := by
  induction lib generalizing index with
  | nil => simp [exports, noImports]
  | cons group rest ih =>
    cases index with
    | zero => simp [exports]
    | succ index => exact ih (index := index)

theorem translated {base index : Nat} {group : Group}
    (next : Aligned table lib copies frontier (base + lib.length) depth)
    (found : lib[index]? = some group)
    (valid : Instance table (exports table (lib.drop (index + 1))) group params iface)
    (checked : Checks ⟨table, params, iface, exports table (lib.drop (index + 1))⟩ mode ctx expr ty) :
    (Covers table lib frontier → Checks ⟨table, params, iface, exports table (copies.drop (base + index + 1))⟩ mode ctx
      (redirect lib.length group.arity expr) ty) ∧
    Matches lib copies depth (some index) (some (base + index)) expr (redirect lib.length group.arity expr) := by
  apply transport (rewrite := redirect lib.length group.arity) (by intros; rw [redirect]) (by intros; rw [redirect])
    (by intros; rw [redirect]) (by intros; rw [redirect]) (by intros; rw [redirect]) (by intros; rw [redirect]) _ _ checked
  · intro offset member args types result fits imported localMode localCtx
    obtain ⟨typed, same⟩ := next _ _ _ _ ((dropped (index + 1)).mp imported)
    rw [redirect]
    refine ⟨fun ok => .ref fits ((dropped _).mpr ?_), same _ _ _ _ rfl ?_⟩
    · rw [show base + index + 1 + (lib.length + offset) = base + lib.length + (index + 1 + offset) by omega]
      exact typed ok
    · simp [call, resolveGroup]; omega
  · intro member result hit localMode localCtx
    have positive := (List.getElem?_eq_some_iff.mp found).choose
    obtain ⟨typed, same⟩ := next index member params result (atGroup.mpr ⟨group, iface, found, valid, hit⟩)
    rw [redirect]
    refine ⟨fun ok => .ref (forwardArgs valid.1) ((dropped _).mpr ?_), same _ _ _ _ rfl ?_⟩
    · rw [show base + index + 1 + (lib.length - 1) = base + lib.length + index by omega]
      exact typed ok
    · simp [call, resolveGroup]; omega

theorem aligned {base : Nat}
  (suffix : copies.drop base = tower lib frontier depth) : Aligned table lib copies frontier base depth := by
  induction depth generalizing base with
  | zero =>
    intro index member args result exported
    refine ⟨fun covers => (dropped base).mp ?_, fun _ _ _ _ _ _ => .cut⟩
    rw [suffix, tower]; exact covers _ _ _ _ exported
  | succ depth ih =>
    rw [tower] at suffix
    have next := ih (base := base + lib.length) (by rw [← List.drop_drop, suffix]; simp)
    intro index member args result exported
    obtain ⟨group, interface, found, valid, hit⟩ := atGroup.mp exported
    have lifted : copies[base + index]? = some (layer lib.length group) := by
      rw [← List.getElem?_drop, suffix, List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp found).choose)]
      simp [found]
    have all := valid.2.2
    let change := fun entry : Definition => { entry with body := redirect lib.length group.arity entry.body }
    have members {entries types} (pairs : PairwiseOn (fun entry kind => Fits table args entry.signature kind ∧
        Checks ⟨table, args, interface, exports table (lib.drop (index + 1))⟩ true [] entry.body kind) entries types) :
        (Covers table lib frontier → PairwiseOn (fun entry kind => Fits table args entry.signature kind ∧
          Checks ⟨table, args, interface, exports table (copies.drop (base + index + 1))⟩ true [] entry.body kind)
          (entries.map change) types) ∧
        ∀ (idx : Nat) kind, types[idx]? = some kind → ∃ entry, entries[idx]? = some entry ∧
          Matches lib copies depth (some index) (some (base + index)) entry.body (change entry).body := by
      induction pairs with
      | nil => exact ⟨fun _ => .nil, by simp⟩
      | cons first _ rest =>
        obtain ⟨typed, same⟩ := translated next found valid first.2
        refine ⟨fun ok => .cons ⟨first.1, typed ok⟩ (rest.1 ok), ?_⟩
        intro idx kind atIndex
        cases idx with
        | zero => exact ⟨_, rfl, same⟩
        | succ idx =>
          obtain ⟨entry, present, matchesBody⟩ := rest.2 idx kind atIndex
          exact ⟨entry, present, matchesBody⟩
    obtain ⟨typed, get⟩ := members all
    refine ⟨fun ok => atGroup.mpr ⟨_, interface, lifted, ⟨valid.1, valid.2.1, typed ok⟩, hit⟩, ?_⟩
    intro site dest expr code src dst
    obtain ⟨entry, present, same⟩ := get member result hit
    exact .link src dst (by simp [lookupBody, found, present]) (by simp [lookupBody, lifted, layer, present, change]) same

variable {decls : List DataDecl} {result : Ty} {fuel limit : Nat} {value : Value} {term : Term}

theorem mainLayer (checked : Checks ⟨table, [], [], exports table lib⟩ false [] expr ty) :
    (Covers table lib frontier → Checks ⟨table, [], [], exports table (tower lib frontier depth)⟩ false [] expr ty) ∧
    Matches lib (tower lib frontier depth) depth none none expr expr := by
  have links := aligned (table := table) (base := 0) (copies := tower lib frontier depth)
    (lib := lib) (frontier := frontier) (depth := depth) (by simp)
  apply transport (rewrite := id) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
    (by intros; simp) (by intros; simp) _ _ checked
  · intro index member args types result fits found localMode localCtx
    obtain ⟨typed, same⟩ := links index member types result found
    rw [Nat.zero_add] at typed same
    exact ⟨fun ok => .ref fits (typed ok), same _ _ _ _ rfl rfl⟩
  · intro member result hit; simp at hit

theorem agreement (admitted : Admits decls lib expr result) (enough : budget fuel ≤ depth) :
    evaluate (tower lib frontier depth) fuel expr = some value ↔ evaluate lib fuel expr = some value := by
  obtain ⟨_, _, _, _, checked⟩ := admitted
  have same := (mainLayer (frontier := frontier) (depth := depth) checked).2
  exact ⟨transfer same.reverse enough, transfer same enough⟩

theorem stabilizes (admitted : Admits decls lib expr result) (done : Evaluates lib expr value) :
    ∃ bound, ∀ depth ≥ bound, ∀ frontier, Evaluates (tower lib frontier depth) expr value := by
  obtain ⟨fuel, eval⟩ := done
  exact ⟨budget fuel, fun _ enough _ => ⟨fuel, (agreement admitted enough).mpr eval⟩⟩

def compile (decls : List DataDecl) (lib frontier : List Group) (depth limit : Nat) (expr : Expr) :=
  Scott.compile decls (tower lib frontier depth) limit none expr

theorem correct (admitted : Admits decls lib expr result) (done : evaluate lib fuel expr = some value)
    (enough : budget fuel ≤ depth) (typed : Admits decls (tower lib frontier depth) expr result)
    (built : compile decls lib frontier depth limit expr = some term) :
    ∃ expected, Scott.encode decls value = some expected ∧ ReadsBack (share term) expected := by
  obtain ⟨_, _, _, _, checked⟩ := admitted
  exact sound (mainLayer checked).2 enough done typed built

theorem ranked (valid : TableOK decls table) (fits : Fits table [] result ty)
    (checked : Checks ⟨table, [], [], exports table lib⟩ false [] expr ty) (covers : Covers table lib frontier) :
    Admits decls (tower lib frontier depth) expr result :=
  ⟨table, ty, valid, fits, (mainLayer checked).1 covers⟩

theorem ordered (valid : TableOK decls table) (fits : Fits table [] result ty)
    (checked : Checks ⟨table, [], [], exports table lib⟩ false [] expr ty) (covers : Covers table lib frontier)
    (built : compile decls lib frontier depth limit expr = some term) : OrderedReturns (share term) :=
  Scott.StackRoute.admittedOrdered (ranked valid fits checked covers) built

theorem readback (valid : TableOK decls table) (fits : Fits table [] result ty)
    (checked : Checks ⟨table, [], [], exports table lib⟩ false [] expr ty) (covers : Covers table lib frontier)
    (done : Evaluates lib expr value) :
    ∃ bound, ∀ depth ≥ bound, ∀ limit term, compile decls lib frontier depth limit expr = some term →
      ∃ expected, Scott.encode decls value = some expected ∧ ReadsBack (share term) expected := by
  obtain ⟨fuel, eval⟩ := done
  exact ⟨budget fuel, fun _ enough _ _ built => correct ⟨table, ty, valid, fits, checked⟩ eval enough
    (ranked valid fits checked covers) built⟩

end LSL.Source.Unfold
