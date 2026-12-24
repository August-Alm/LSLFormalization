import Formalization.SourceEval
import Formalization.Soundness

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

theorem compile_more (decls : List DataDecl) (library : List Group) (fuel extra : Nat)
    (group : Option Nat) (expr : Expr) (term : Term)
    (done : compile decls library fuel group expr = some term) :
    compile decls library (extra + fuel) group expr = some term := by
  induction fuel generalizing group expr term with
  | zero => cases done
  | succ fuel ih =>
    rw [Nat.add_succ, compile.eq_def]
    rw [compile.eq_def] at done
    cases expr with
    | var | recur => exact done
    | ref index member args =>
      cases eq : lookupBody library (resolveGroup group index) member <;> simp [eq] at done ⊢
      exact ih _ _ _ done
    | lam ann body =>
      cases eq : compile decls library fuel group body with
      | none => simp [eq] at done
      | some result => simp [eq] at done; simpa [ih _ _ _ eq] using done
    | app fn arg | bind _ arg fn =>
      cases first : compile decls library fuel group fn with
      | none => simp [first] at done
      | some left =>
        cases second : compile decls library fuel group arg with
        | none => simp [first, second] at done
        | some right =>
          simp [first, second] at done
          simpa [ih _ _ _ first, ih _ _ _ second] using done
    | con family args tag fields =>
      cases lookup : decls[family]? with
      | none => simp [lookup] at done
      | some decl =>
        cases found : decl.constructors[tag]? with
        | none => simp [lookup, found] at done
        | some types =>
          by_cases size : types.length = fields.length
          · cases eq : fields.mapM (compile decls library fuel group) with
            | none => simp [lookup, guard, eq] at done
            | some results =>
              simp [lookup, found, guard, size, eq] at done
              simpa [lookup, found, guard, size, mapM_extend (ih group) fields results eq] using done
          · simp [lookup, found, guard, size] at done; cases done
    | casesOnData scrutinee ann branches family =>
      cases lookup : decls[family]? with
      | none => simp [lookup] at done
      | some decl =>
        by_cases size : decl.constructors.length = branches.length
        · let handler := fun (n : Nat) (pair : List Ty × Expr) => do
            return lambdas pair.1.length (← compile decls library n group pair.2)
          have extend : ∀ pair result, handler fuel pair = some result →
              handler (extra + fuel) pair = some result := by
            intro pair result ok
            cases eq : compile decls library fuel group pair.2 with
            | none => simp [handler, eq] at ok
            | some body => simp [handler, eq] at ok; simpa [handler, ih _ _ _ eq] using ok
          simp [lookup, guard, size] at done ⊢
          cases eq : (decl.constructors.zip branches).mapM (handler fuel) with
          | none => simp [handler] at eq; rw [eq] at done; cases done
          | some handlers =>
            have more := mapM_extend extend _ _ eq
            simp [handler] at eq more
            rw [eq] at done
            rw [more]
            cases test : compile decls library fuel group scrutinee with
            | none => simp [test] at done
            | some body => simp [test] at done; simpa [ih _ _ _ test] using done
        · simp [lookup, guard, size] at done; cases done

theorem compile_unique {decls library group expr m n left right}
    (a : compile decls library m group expr = some left)
    (b : compile decls library n group expr = some right) : left = right := by
  have first := compile_more decls library m n _ _ _ a
  rw [Nat.add_comm] at first
  exact Option.some.inj (first.symm.trans (compile_more decls library n m _ _ _ b))

theorem certified {decls library main result value term expected}
    (sourceFuel compileFuel tokenFuel depth : Nat)
    (source : evaluate library sourceFuel main = some value)
    (target : compile decls library compileFuel none main = some term)
    (output : encode decls value = some expected)
    (read : readback tokenFuel (share term) depth [] Stacks.empty [] = some expected) :
    Correct decls library main result := by
  intro _ other eval fuel compiled built
  cases evaluates_unique (show Evaluates library main value from ⟨_, source⟩) eval
  cases compile_unique target built
  exact ⟨expected, output, readback_sound _ _ _ _ _ _ _ read⟩

end LSL.Source.Scott
