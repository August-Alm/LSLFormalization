import Formalization.StackOrder

namespace LSL.Source.Unfold

abbrev Site := Option Nat

def call (site : Site) : Expr → Option (Nat × Nat)
  | .ref index member _ => some (resolveGroup site index, member)
  | .recur member => site.map (fun target => (target, member))
  | _ => none

variable {lib copies : List Group} {depth : Nat} {site dest : Site} {expr code : Expr}

mutual
inductive Matches (lib copies : List Group) : Nat → Site → Site → Expr → Expr → Prop where
    | cut {site dest expr code : _} : Matches lib copies 0 site dest expr code
    | var {depth site dest index : _} : Matches lib copies depth site dest (.var index) (.var index)
    | link {depth site dest expr code group target member body next : _} :
      call site expr = some (group, member) → call dest code = some (target, member) →
      lookupBody lib group member = some body → lookupBody copies target member = some next →
      Matches lib copies depth (some group) (some target) body next →
      Matches lib copies (depth + 1) site dest expr code
    | lam {depth site dest ann body next : _} : Matches lib copies depth site dest body next →
      Matches lib copies depth site dest (.lam ann body) (.lam ann next)
    | app {depth site dest fn arg left right : _} : Matches lib copies depth site dest fn left →
      Matches lib copies depth site dest arg right → Matches lib copies depth site dest (.app fn arg) (.app left right)
    | bind {depth site dest ann arg body left right : _} : Matches lib copies depth site dest arg left →
      Matches lib copies depth site dest body right → Matches lib copies depth site dest (.bind ann arg body) (.bind ann left right)
    | con {depth site dest family args tag fields values : _} : Rows lib copies depth site dest fields values →
      Matches lib copies depth site dest (.con family args tag fields) (.con family args tag values)
  | cases {depth site dest family test selector ann branches arms : _} : Matches lib copies depth site dest test selector →
      Rows lib copies depth site dest branches arms →
      Matches lib copies depth site dest (.casesOnData test ann branches family) (.casesOnData selector ann arms family)

    inductive Rows (lib copies : List Group) : Nat → Site → Site → List Expr → List Expr → Prop where
      | nil {depth site dest : _} : Rows lib copies depth site dest [] []
      | cons {depth site dest expr code rest more : _} : Matches lib copies depth site dest expr code →
      Rows lib copies depth site dest rest more → Rows lib copies depth site dest (expr :: rest) (code :: more)
    end

def work : Nat → Nat
  | 0 => 0
  | fuel + 1 => work fuel + work fuel + 1

def budget : Nat → Nat
  | 0 => 0
  | fuel + 1 => work (fuel + 1) + budget fuel

inductive Susp (lib copies : List Group) : Nat → Thunk → Thunk → Prop where
  | delay {depth available site dest expr code env saved : _} : depth ≤ available →
      Matches lib copies available site dest expr code →
      List.length env = List.length saved →
      (∀ (index : Nat) left right, env[index]? = some left → saved[index]? = some right → Susp lib copies depth left right) →
      Susp lib copies depth (.delay site expr env) (.delay dest code saved)

abbrev Env (lib copies : List Group) (depth : Nat) := PairwiseOn (Susp lib copies depth)

inductive Result (lib copies : List Group) (depth : Nat) : Head → Head → Prop where
  | fn {available site dest expr code env saved : _} : depth ≤ available →
      Matches lib copies available site dest expr code → Env lib copies depth env saved →
      Result lib copies depth (.fn site expr env) (.fn dest code saved)
  | con {family tag fields values : _} : Env lib copies depth fields values →
      Result lib copies depth (.con family tag fields) (.con family tag values)

variable {env saved : List Thunk} {left right : Thunk} {lower : Nat}

theorem Susp.weaken (rel : Susp lib copies depth left right) (le : lower ≤ depth) : Susp lib copies lower left right := by
  induction rel with
  | delay enough same size _ ih => exact .delay (Nat.le_trans le enough) same size ih

theorem weaken (rel : Env lib copies depth env saved) (le : lower ≤ depth) : Env lib copies lower env saved := by
  induction rel with
  | nil => exact .nil
  | cons first _ ih => exact .cons (first.weaken le) ih

theorem paired (size : env.length = saved.length)
    (get : ∀ (index : Nat) src dst, env[index]? = some src → saved[index]? = some dst → Susp lib copies depth src dst) :
    Env lib copies depth env saved := by
  induction env generalizing saved with
  | nil => cases saved <;> simp at size; exact .nil
  | cons _ _ ih =>
    cases saved with
    | nil => simp at size
    | cons _ _ => exact .cons (get 0 _ _ rfl rfl) (ih (by simpa using size) (fun idx => get (idx + 1)))

theorem delay (rel : Env lib copies depth env saved) {available} (le : depth ≤ available)
    (same : Matches lib copies available site dest expr code) :
    Susp lib copies depth (.delay site expr env) (.delay dest code saved) := by
  refine .delay le same ?_ ?_
  · induction rel with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih
  · intro index
    induction rel generalizing index with
    | nil => simp
    | cons first _ ih => cases index with
      | zero => simp; exact first
      | succ index => exact ih index

theorem prepend {fields values : List Thunk} (items : Env lib copies depth fields values)
    (outer : Env lib copies depth env saved) : Env lib copies depth (fields.reverse ++ env) (values.reverse ++ saved) := by
  induction items generalizing env saved with
  | nil => exact outer
  | cons first _ ih => simpa using ih (.cons first outer)

theorem Rows.fields {fields values available} (rows : Rows lib copies available site dest fields values)
    (outer : Env lib copies depth env saved) (le : depth ≤ available) :
    Env lib copies depth (fields.map fun item => .delay site item env) (values.map fun item => .delay dest item saved) := by
  induction fields generalizing values with
  | nil => cases rows; exact .nil
  | cons _ _ ih => cases rows with | cons first tail => exact .cons (delay outer le first) (ih tail)

theorem Rows.get {fields values} {index : Nat} (rows : Rows lib copies depth site dest fields values)
    (hit : fields[index]? = some expr) : ∃ next, values[index]? = some next ∧ Matches lib copies depth site dest expr next := by
  induction fields generalizing values index with
  | nil => simp at hit
  | cons _ _ ih =>
    cases rows with
    | cons first rest =>
      cases index with
      | zero => simp at hit; subst expr; exact ⟨_, rfl, first⟩
      | succ index =>
        obtain ⟨next, found, same⟩ := ih (index := index) rest hit
        exact ⟨next, found, same⟩

theorem force_call {group member body fuel} (link : call site expr = some (group, member))
    (found : lookupBody lib group member = some body) :
    force lib (fuel + 1) (.delay site expr env) = force lib fuel (.delay (some group) body []) := by
  cases expr <;> cases site <;> simp [call] at link <;> obtain ⟨rfl, rfl⟩ := link <;> simp [force, found]

set_option maxHeartbeats 1200000 in
theorem forcing {fuel reserve head} (rel : Susp lib copies (work fuel + reserve) left right)
    (done : force lib fuel left = some head) :
    ∃ result, force copies fuel right = some result ∧ Result lib copies reserve head result := by
  induction fuel generalizing left right reserve head with
  | zero => cases done
  | succ fuel ih =>
    cases rel with
    | @delay available site dest expr code env saved enough same size get =>
      rw [work] at enough get
      have outer := paired size get
      have short := weaken outer (lower := work fuel + reserve) (by omega)
      have long := weaken outer (lower := work fuel + (work fuel + reserve)) (by omega)
      cases same with
      | cut => omega
      | link src dst found copied body =>
        rw [force_call src found] at done
        rw [force_call dst copied]
        exact ih (delay .nil (by omega) body) done
      | var =>
        rw [force.eq_def] at done ⊢
        obtain ⟨item, found, eval⟩ := Option.bind_eq_some_iff.mp done
        have valid := (List.getElem?_eq_some_iff.mp found).choose
        rw [size] at valid
        have hit := List.getElem?_eq_getElem valid
        simp only [hit]
        exact ih ((get _ _ _ found hit).weaken (by omega)) eval
      | lam body =>
        rw [force.eq_def] at done ⊢
        cases done
        exact ⟨_, rfl, .fn (by omega) body (weaken short (by omega))⟩
      | bind arg body =>
        rw [force.eq_def] at done ⊢
        exact ih (delay (.cons (delay short (by omega) arg) short) (by omega) body) done
      | app fn arg =>
        rw [force.eq_def] at done ⊢
        obtain ⟨closure, evaluated, eval⟩ := Option.bind_eq_some_iff.mp done
        cases closure with
        | con => cases eval
        | fn =>
          obtain ⟨_, run, result⟩ := ih (delay long (by omega) fn) evaluated
          cases result with
          | fn room body captured =>
            simp only [run]
            exact ih (delay (.cons (delay short (by omega) arg) captured) room body) eval
      | con rows =>
        rw [force.eq_def] at done ⊢
        cases done
        exact ⟨_, rfl, .con (rows.fields (weaken short (by omega)) (by omega))⟩
      | @cases _ _ _ family _ _ _ _ _ test branches =>
        rw [force.eq_def] at done ⊢
        obtain ⟨value, evaluated, eval⟩ := Option.bind_eq_some_iff.mp done
        cases value with
        | fn => cases eval
        | con actual tag fields =>
          by_cases eq : actual = family
          · subst actual
            simp [guard] at eval
            obtain ⟨body, found, last⟩ := Option.bind_eq_some_iff.mp eval
            obtain ⟨_, hit, branch⟩ := branches.get found
            obtain ⟨_, run, result⟩ := ih (delay long (by omega) test) evaluated
            cases result with
            | con args =>
              simp [run, guard, hit]
              exact ih (delay (prepend args short) (by omega) branch) last
          · simp [guard, eq] at eval; cases eval

theorem observing {fuel value} (rel : Susp lib copies (budget fuel) left right)
    (done : observe lib fuel left = some value) : observe copies fuel right = some value := by
  induction fuel generalizing left right value with
  | zero => cases done
  | succ fuel ih =>
    rw [observe.eq_def] at done ⊢
    obtain ⟨head, eval, more⟩ := Option.bind_eq_some_iff.mp done
    cases head with
    | fn => cases more
    | con family tag fields =>
      obtain ⟨values, observed, eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      rw [budget] at rel
      obtain ⟨_, run, result⟩ := forcing rel eval
      cases result with
      | con args =>
        have children {items terms outputs} (links : Env lib copies (budget fuel) items terms)
            (read : items.mapM (observe lib fuel) = some outputs) : terms.mapM (observe copies fuel) = some outputs := by
          induction links generalizing outputs with
          | nil => exact read
          | cons first _ rest =>
            rw [List.mapM_cons] at read
            obtain ⟨_, found, more⟩ := Option.bind_eq_some_iff.mp read
            obtain ⟨_, tail, eq⟩ := Option.bind_eq_some_iff.mp more
            cases eq
            simp [List.mapM_cons, ih first found, rest tail]
        simp [run, children args observed]

theorem transfer {fuel value} (matchMain : Matches lib copies depth none none expr code)
    (enough : budget fuel ≤ depth) (done : evaluate lib fuel expr = some value) :
    evaluate copies fuel code = some value := observing (delay .nil enough matchMain) done

theorem Matches.reverse (same : Matches lib copies depth site dest expr code) :
    Matches copies lib depth dest site code expr := by
  induction same using Matches.rec (motive_2 := fun depth site dest fields values _ => Rows copies lib depth dest site values fields) with
  | cut => exact .cut
  | var => exact .var
  | link src dst found copied _ ih => exact .link dst src copied found ih
  | lam _ ih => exact .lam ih
  | app _ _ fn arg => exact .app fn arg
  | bind _ _ arg body => exact .bind arg body
  | con _ ih => exact .con ih
  | cases _ _ test arms => exact .cases test arms
  | nil => exact .nil
  | cons _ _ first rest => exact .cons first rest

theorem sound {decls ty fuel value limit term} (matchMain : Matches lib copies depth none none expr code)
    (enough : budget fuel ≤ depth) (done : evaluate lib fuel expr = some value)
    (typed : Admits decls copies code ty) (built : Scott.compile decls copies limit none code = some term) :
    ∃ expected, Scott.encode decls value = some expected ∧ ReadsBack (share term) expected :=
  Scott.StackRoute.correct typed value ⟨fuel, transfer matchMain enough done⟩ limit term built

end LSL.Source.Unfold
