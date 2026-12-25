import Formalization.SourceScott
import Formalization.Fresh

namespace LSL.Source.OpenScott

def key (group member : Nat) := (group + member) * (group + member) + member

def port (depth group member : Nat) : Term := .var (depth + key group member) []

def compile (decls : List DataDecl) (site : Option Nat) : Nat → Nat → Expr → Option Term
  | 0, _, _ => none
  | fuel + 1, depth, expr => do
    let go := compile decls site fuel depth
    match expr with
    | .var index =>
      guard (index < depth)
      return .var index []
    | .ref index member _ => return port depth (resolveGroup site index) member
    | .recur member => return port depth (← site) member
    | .lam _ body => return .lam .o (← compile decls site fuel (depth + 1) body)
    | .app fn arg => return .app (← go fn) (← go arg)
    | .bind _ arg body => return .app (.lam .o (← compile decls site fuel (depth + 1) body)) (← go arg)
    | .con family _ tag fields =>
      let decl ← decls[family]?
      let types ← decl.constructors[tag]?
      guard (types.length == fields.length)
      return (← fields.mapM go).foldl Term.app (Scott.constructor decl.constructors.length tag fields.length)
    | .casesOnData test _ arms family =>
      let decl ← decls[family]?
      guard (decl.constructors.length == arms.length)
      let handlers ← (decl.constructors.zip arms).mapM fun (types, body) => do
        return Scott.lambdas types.length (← compile decls site fuel (depth + types.length) body)
      return handlers.foldl Term.app (← go test)

def definitions (decls : List DataDecl) (fuel : Nat) (group : Nat) (block : Group) :=
  block.members.zipIdx.mapM fun (entry, member) => do
    return (key group member, ← compile decls (some group) fuel 0 entry.body)

def library (decls : List DataDecl) (fuel : Nat) (groups : List Group) : Option (List (Nat × Term)) := do
  return (← groups.zipIdx.mapM fun (block, group) => definitions decls fuel group block).flatten

theorem key_injective {left right first second : Nat} (same : key left first = key right second) :
    left = right ∧ first = second := by
  have before (row col next last : Nat) (lt : row + col < next + last) : key row col < key next last := by
    have bound := Nat.mul_le_mul (Nat.succ_le_of_lt lt) (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul, Nat.mul_succ] at bound
    unfold key; omega
  have equal : left + first = right + second := by
    have low := before left first right second
    have high := before right second left first
    omega
  unfold key at same
  rw [equal] at same
  omega

theorem resolves (addr : Addr) (group member : Nat) :
    binder addr (Blocked.level addr + key group member) = .inl (key group member) := by
  induction addr with
  | nil => simp [binder, Blocked.level]
  | cons dir rest ih => cases dir <;> simp [Blocked.level, Nat.succ_add, binder, ih]

abbrev Library := List (Nat × Term)

structure Graph where
  term : Term
  next : Nat

def prepare (decls : List DataDecl) (fuel : Nat) (main : Expr) : Option Graph := do
  let raw ← compile decls none fuel 0 main
  let shared := Fresh.start raw 0
  return ⟨shared.1, shared.2⟩

def drive (bodies : Library) : Nat → Nat → Graph → State → Option (Graph × Stacks × List Side)
  | links, fuel, graph, state =>
    match Blocked.walk fuel graph.term state with
    | .answer stacks items => some (graph, stacks, items)
    | .need requested saved spent => do
      let rest + 1 := links | none
      let code ← bodies.lookup requested
      let out := Fresh.expand requested code 0 graph.term graph.next
      drive bodies rest (fuel - spent) ⟨out.1, out.2⟩ saved
    | _ => none

variable {bodies : Library} {links fuel : Nat} {graph final : Graph} {state : State}
  {stacks : Stacks} {items : List Side}

theorem driven (safe : Fresh.Safe graph.term graph.next)
    (done : drive bodies links fuel graph state = some (final, stacks, items)) :
    Fresh.Safe final.term final.next ∧ Blocked.Extension graph.term final.term ∧
    run fuel final.term state = some (.root, stacks, items) := by
  induction links generalizing graph state fuel with
  | zero =>
    rw [drive] at done
    cases hit : Blocked.walk fuel graph.term state <;> simp [hit] at done
    obtain ⟨rfl, rfl, rfl⟩ := done
    exact ⟨safe, .refl, Blocked.answer.mp hit⟩
  | succ links ih =>
    rw [drive] at done
    cases hit : Blocked.walk fuel graph.term state with
    | stuck | exhausted => simp [hit] at done
    | answer =>
      simp [hit] at done
      obtain ⟨rfl, rfl, rfl⟩ := done
      exact ⟨safe, .refl, Blocked.answer.mp hit⟩
    | need requested saved spent =>
      rw [hit] at done
      obtain ⟨code, found, more⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨plug, nextSafe⟩ := Fresh.allocate requested code safe
      let out := Fresh.expand requested code 0 graph.term graph.next
      obtain ⟨valid, extension, answer⟩ := ih (graph := ⟨out.1, out.2⟩) nextSafe more
      have all : Blocked.Extension graph.term final.term := .more plug extension
      obtain ⟨_, small, replay⟩ := Blocked.resume all hit
      have same := replay (fuel - spent)
      rw [Nat.add_sub_of_le (Nat.le_of_lt small)] at same
      exact ⟨valid, all, same.trans answer⟩

theorem prepared {decls limit main} (built : prepare decls limit main = some graph) :
    Fresh.Safe graph.term graph.next := by
  unfold prepare at built
  obtain ⟨raw, _, eq⟩ := Option.bind_eq_some_iff.mp built
  cases eq
  exact (Fresh.startSafe raw 0).1

theorem query {decls limit main} (built : prepare decls limit main = some graph)
    (done : drive bodies links fuel graph state = some (final, stacks, items)) :
    Distinct final.term ∧ Apart final.term ∧ run fuel final.term state = some (.root, stacks, items) ∧
    ∀ value, ReadsBack graph.term value → ReadsBack final.term value := by
  obtain ⟨safe, extension, answer⟩ := driven (prepared built) done
  exact ⟨safe.1, safe.apart, answer, fun _ => extension.preserves⟩

end LSL.Source.OpenScott
