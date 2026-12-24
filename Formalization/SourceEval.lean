import Formalization.Source

/-!
# Call-by-name source evaluation

`group` is the number of groups skipped to reach the current recursive group.
`none` denotes main. Closures remember this position as well as their variables.
Fuel bounds derivation depth, not the total number of transitions.
-/

namespace LSL.Source

inductive Thunk where
  | delay (group : Option Nat) (expr : Expr) (env : List Thunk)

inductive Head where
  | fn (group : Option Nat) (body : Expr) (env : List Thunk)
  | con (family tag : Nat) (fields : List Thunk)

inductive Value where
  | con (family tag : Nat) (fields : List Value)
  deriving Repr

def lookupBody (library : List Group) (group member : Nat) : Option Expr := do
  let block ← library[group]?
  let entry ← block.members[member]?
  return entry.body

def resolveGroup (current : Option Nat) (index : Nat) : Nat :=
  current.elim index fun group => group + 1 + index

def force (library : List Group) : Nat → Thunk → Option Head
  | 0, _ => none
  | fuel + 1, .delay group expr env => do
    match expr with
    | .var index => force library fuel (← env[index]?)
    | .ref index member _ =>
      let target := resolveGroup group index
      force library fuel (.delay (some target) (← lookupBody library target member) [])
    | .recur member =>
      let target ← group
      force library fuel (.delay group (← lookupBody library target member) [])
    | .lam _ body => return .fn group body env
    | .app fn arg =>
      let .fn owner body captured ← force library fuel (.delay group fn env) | none
      force library fuel (.delay owner body (.delay group arg env :: captured))
    | .bind _ value body => force library fuel (.delay group body (.delay group value env :: env))
    | .con family _ tag fields => return .con family tag (fields.map fun t => .delay group t env)
    | .casesOnData scrutinee _ branches family =>
      let .con actual tag fields ← force library fuel (.delay group scrutinee env) | none
      guard (actual == family)
      force library fuel (.delay group (← branches[tag]?) (fields.reverse ++ env))

def observe (library : List Group) : Nat → Thunk → Option Value
  | 0, _ => none
  | fuel + 1, thunk => do
    let .con family tag fields ← force library (fuel + 1) thunk | none
    return .con family tag (← fields.mapM (observe library fuel))

def evaluate (library : List Group) (fuel : Nat) (main : Expr) : Option Value :=
  observe library fuel (.delay none main [])

def Evaluates (library : List Group) (main : Expr) (value : Value) : Prop :=
  ∃ fuel, evaluate library fuel main = some value

theorem mapM_extend {α β : Type} {f g : α → Option β}
    (more : ∀ arg value, f arg = some value → g arg = some value)
    (args : List α) (values : List β) (done : args.mapM f = some values) :
    args.mapM g = some values := by
  induction args generalizing values with
  | nil => exact done
  | cons arg rest ih =>
    cases first : f arg with
    | none => simp [first] at done
    | some value =>
      cases later : rest.mapM f with
      | none => simp [first, later] at done
      | some others =>
        simp [first, later] at done
        simpa [more arg value first, ih others later] using done

theorem force_more (library : List Group) (fuel extra : Nat) (thunk : Thunk) (head : Head)
    (done : force library fuel thunk = some head) : force library (extra + fuel) thunk = some head := by
  induction fuel generalizing thunk head with
  | zero => cases done
  | succ fuel ih =>
    obtain ⟨group, expr, env⟩ := thunk
    rw [Nat.add_succ, force.eq_def]
    rw [force.eq_def] at done
    dsimp only at done ⊢
    cases expr with
    | lam | con => exact done
    | bind => exact ih _ _ done
    | var index =>
      cases lookup : env[index]? <;> simp [lookup] at done ⊢
      exact ih _ _ done
    | ref index member args =>
      cases eq : lookupBody library (resolveGroup group index) member <;> simp [eq] at done ⊢
      exact ih _ _ done
    | recur member =>
      cases group with
      | none => cases done
      | some owner =>
        cases eq : lookupBody library owner member <;> simp [eq] at done ⊢
        exact ih _ _ done
    | app fn arg =>
      cases eq : force library fuel (.delay group fn env) with
      | none => simp [eq] at done
      | some value =>
        have longer := ih _ _ eq
        cases value <;> simp [eq, longer] at done ⊢
        exact ih _ _ done
    | casesOnData scrutinee ann branches family =>
      cases eq : force library fuel (.delay group scrutinee env) with
      | none => simp [eq] at done
      | some value =>
        have longer := ih _ _ eq
        cases value with
        | fn => simp [eq] at done
        | con actual tag fields =>
          by_cases same : actual = family <;> cases lookup : branches[tag]? <;>
            simp [eq, longer, guard, same, lookup] at done ⊢
          exact ih _ _ done
          cases done

theorem observe_more (library : List Group) (fuel extra : Nat) (thunk : Thunk) (value : Value)
    (done : observe library fuel thunk = some value) : observe library (extra + fuel) thunk = some value := by
  induction fuel generalizing thunk value with
  | zero => cases done
  | succ fuel ih =>
    rw [Nat.add_succ, observe]
    rw [observe] at done
    cases eq : force library (fuel + 1) thunk with
    | none => simp [eq] at done
    | some head =>
      have longer := force_more library _ extra _ _ eq
      rw [Nat.add_succ] at longer
      cases head with
      | fn => simp [eq] at done
      | con family tag fields =>
        cases children : fields.mapM (observe library fuel) with
        | none => simp [eq, children] at done
        | some results =>
          have more := mapM_extend ih fields results children
          simpa [longer, more] using (show Value.con family tag results = value by simpa [eq, children] using done)

theorem evaluates_unique {library main left right} (a : Evaluates library main left)
    (b : Evaluates library main right) : left = right := by
  obtain ⟨m, hm⟩ := a
  obtain ⟨n, hn⟩ := b
  have first := observe_more library m n (.delay none main []) left hm
  rw [Nat.add_comm] at first
  exact Option.some.inj (first.symm.trans (observe_more library n m _ right hn))

end LSL.Source
