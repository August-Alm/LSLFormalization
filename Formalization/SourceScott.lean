import Formalization.SourceEval
import Formalization.Readback
import Formalization.Sharing

namespace LSL.Source.Scott

def lambdas : Nat → Term → Term
  | 0, body => body
  | count + 1, body => .lam .o (lambdas count body)

def constructor (count tag arity : Nat) : Term :=
  let fields := (List.range arity).reverse.map fun index => Term.var (count + index) []
  lambdas arity (lambdas count (fields.foldl Term.app (.var (count - 1 - tag) [])))

def compile (decls : List DataDecl) (library : List Group) :
    Nat → Option Nat → Expr → Option Term
  | 0, _, _ => none
  | fuel + 1, group, expr => do
    let go := compile decls library fuel group
    match expr with
    | .var index => return .var index []
    | .ref index member _ =>
      let target := resolveGroup group index
      compile decls library fuel (some target) (← lookupBody library target member)
    | .recur _ => none
    | .lam _ body => return .lam .o (← go body)
    | .app fn arg => return .app (← go fn) (← go arg)
    | .bind _ value body => return .app (.lam .o (← go body)) (← go value)
    | .con family _ tag fields =>
      let decl ← decls[family]?
      let types ← decl.constructors[tag]?
      guard (types.length == fields.length)
      return (← fields.mapM go).foldl Term.app (constructor decl.constructors.length tag fields.length)
    | .casesOnData scrutinee _ branches family =>
      let decl ← decls[family]?
      guard (decl.constructors.length == branches.length)
      let handlers ← (decl.constructors.zip branches).mapM fun (types, body) => do
        return lambdas types.length (← go body)
      return handlers.foldl Term.app (← go scrutinee)

def encode (decls : List DataDecl) : Value → Option Tm
  | .con family tag fields => do
    let decl ← decls[family]?
    let types ← decl.constructors[tag]?
    guard (types.length == fields.length)
    let args ← fields.mapM (encode decls)
    let count := decl.constructors.length
    return Tm.lams count (Tm.apps (.var (count - 1 - tag)) args)

def Correct (decls : List DataDecl) (library : List Group) (main : Expr) (result : Ty) : Prop :=
  Admits decls library main result → ∀ value, Evaluates library main value →
    ∀ fuel term, compile decls library fuel none main = some term →
      ∃ expected, encode decls value = some expected ∧ ReadsBack (share term) expected

end LSL.Source.Scott
