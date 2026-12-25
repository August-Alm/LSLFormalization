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

end LSL.Source
