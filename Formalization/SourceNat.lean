import Formalization.SourceScott
import Formalization.Affine

namespace LSL.Source.Scott.Unary

def zero := Term.lam .o (.lam .o (.var 1 []))
def succ := Term.lam .o (.lam .o (.lam .o (.app (.var 0 []) (.var 2 []))))

def numeral : Nat → Term
  | 0 => zero
  | n + 1 => .app succ (numeral n)

private theorem descend (t : Term) (a : Addr) (dir : Dir) :
    t.sub (dir :: a) = (t.sub a).bind (·.child dir) := rfl

private def down (a : Addr) (tape : List Side) : State := ⟨.down a, Stacks.empty, tape⟩
private def up (a : Addr) (tape : List Side) : State := ⟨.up a, Stacks.empty, tape⟩
private def field (tail : List Side) : List Side := .q :: .p :: .p :: tail

private theorem zero_head {t : Term} {a : Addr} (atNode : t.sub a = some zero) (fuel : Nat) :
    eval (fuel + 3) t (down a [.q, .q]) = eval fuel t (up a [.p]) := by
  simp only [eval, step, down, up, descend, atNode, zero, Option.bind_some, Term.child, binder, pushPath]

private theorem succ_head {t : Term} {a : Addr} {child : Term}
    (atNode : t.sub a = some (.app succ child)) (fuel : Nat) :
    eval (fuel + 9) t (down a [.q, .q]) = eval fuel t (up a [.q, .p, .q]) := by
  simp only [eval, step, down, up, descend, atNode, succ, Option.bind_some, Term.child, binder, pushPath]

private theorem short {t : Term} {a : Addr} {n : Nat} (atNode : t.sub a = some (numeral n))
    (k : Nat) (lt : k < 2) : eval 4 t (down a (List.replicate k .q)) = some none := by
  have choices : k = 0 ∨ k = 1 := by omega
  rcases choices with rfl | rfl <;> cases n <;>
    simp only [eval, step, down, descend, atNode, numeral, zero, succ, List.replicate,
      Option.bind_some, Term.child]

private theorem enter_field {t : Term} {a : Addr} {child : Term}
    (atNode : t.sub a = some (.app succ child)) (fuel : Nat) (tail : List Side) :
    eval (fuel + 7) t (down a (field tail)) = eval fuel t (down (.arg :: a) tail) := by
  simp only [eval, step, down, field, descend, atNode, succ, Option.bind_some, Term.child,
    binder, pushPath, select, occs, List.findSome?, popPath, List.reverse, List.reverseAux,
    Option.map, Nat.reduceEqDiff, ↓reduceIte, List.append_nil]

private theorem leave_field {t : Term} {a : Addr} {child : Term}
    (atNode : t.sub a = some (.app succ child)) (fuel : Nat) (tail : List Side) :
    eval (fuel + 7) t (up (.arg :: a) tail) = eval fuel t (up a (field tail)) := by
  simp only [eval, step, up, field, descend, atNode, succ, Option.bind_some, Term.child,
    binder, pushPath, select, occs, List.findSome?, popPath, List.reverse, List.reverseAux,
    Option.map, Nat.reduceEqDiff, ↓reduceIte, List.nil_append]

private structure Route (t : Term) (a : Addr) (prefixTape : List Side) : Prop where
  enter : ∀ tape fuel, ∃ steps, eval steps t (down [] (prefixTape ++ tape)) = eval fuel t (down a tape)
  leave : ∀ tape, ∃ steps, eval steps t (up a tape) = some (some (.root, Stacks.empty, prefixTape ++ tape))
  boundary : dropQ prefixTape.reverse = (0, prefixTape.reverse)

private theorem Route.child {t : Term} {a : Addr} {pre : List Side} {body : Term}
    (route : Route t a pre) (node : t.sub a = some (.app succ body)) :
    Route t (.arg :: a) (childAddr pre 1 0) := by
  constructor
  · intro tape fuel
    obtain ⟨steps, eq⟩ := route.enter (field tape) (fuel + 7)
    exact ⟨steps, by simpa [childAddr, field, List.append_assoc] using eq.trans (enter_field node fuel tape)⟩
  · intro tape
    obtain ⟨steps, eq⟩ := route.leave (field tape)
    exact ⟨steps + 7, by simpa [childAddr, field, List.append_assoc] using (leave_field node steps tape).trans eq⟩
  · simp [childAddr, dropQ]

private theorem Route.minimal {t : Term} {a : Addr} {pre : List Side} {n : Nat}
    (route : Route t a pre) (node : t.sub a = some (numeral n)) :
    ∀ k, k < 2 → ¬ Defined t .root Stacks.empty (pre ++ List.replicate k .q) := by
  intro k lt
  obtain ⟨steps, eq⟩ := route.enter (List.replicate k .q) 4
  exact not_defined_of_stuck (eq.trans (short node k lt))

private theorem Route.query {t : Term} {a : Addr} {pre tape : List Side}
    (route : Route t a pre) (cost : Nat)
    (head : ∀ fuel, eval (fuel + cost) t (down a [.q, .q]) = eval fuel t (up a tape)) :
    Sem t .root Stacks.empty (pre ++ List.replicate 2 .q) (.root, Stacks.empty, pre ++ tape) := by
  obtain ⟨back, returned⟩ := route.leave tape
  obtain ⟨steps, eq⟩ := route.enter [.q, .q] (back + cost)
  exact sem_root.mpr ⟨steps, eval_out _ _ _ _ (eq.trans ((head back).trans returned))⟩

def normal : Nat → Tm
  | 0 => .lam (.lam (.var 1))
  | n + 1 => .lam (.lam (.app (.var 0) (normal n)))

private theorem read_node {t : Term} (n : Nat) (a : Addr) (pre : List Side) (anc : List Frame)
    (node : t.sub a = some (numeral n)) (route : Route t a pre) :
    Reads t anc Stacks.empty pre (normal n) := by
  induction n generalizing a pre anc with
  | zero =>
    exact .node (V := pre) (n := 2) (l := 0) (m := 0) (x := 1) (args := [])
      (route.query 3 (zero_head node)) (route.minimal node)
      (by simpa using parse_addr (l := 0) (m := 0) route.boundary)
      (by simp [resolve]) rfl (by simp)
  | succ n ih =>
    refine .node (V := pre) (n := 2) (l := 1) (m := 1) (x := 0) (args := [normal n])
      (route.query 9 (succ_head node)) (route.minimal node)
      (by simpa [List.append_assoc] using parse_addr (l := 1) (m := 1) route.boundary)
      (by simp [resolve]) rfl ?_
    intro index arg found
    cases index with
    | zero =>
      cases found
      exact ih _ _ _ (by rw [descend, node]; rfl) (route.child node)
    | succ => simp at found

private theorem numeral_affine (n : Nat) : Affine.Once (numeral n) ∧ Affine.Plain (numeral n) := by
  induction n with
  | zero => simp [numeral, zero, Affine.Once, Affine.Plain, occurrences]
  | succ n ih => simp [numeral, succ, Affine.Once, Affine.Plain, occurrences, ih.1, ih.2]

theorem reads_numeral (n : Nat) : ReadsBack (share (numeral n)) (normal n) := by
  have affine := numeral_affine n
  rw [Affine.share_eq affine.1 affine.2]
  exact read_node n [] [] [] rfl ⟨fun _ fuel => ⟨fuel, rfl⟩, fun _ => ⟨1, rfl⟩, rfl⟩

abbrev natTy := Ty.data 0 []
def decls : List DataDecl := [⟨0, [[], [natTy]]⟩]
def table : Table := [⟨0, [], 0, [[], [.data 0]]⟩]

def source : Nat → Expr
  | 0 => .con 0 [] 0 []
  | n + 1 => .con 0 [] 1 [source n]

def value : Nat → Value
  | 0 => .con 0 0 []
  | n + 1 => .con 0 1 [value n]

theorem table_ok : TableOK decls table := by
  intro layout mem
  simp [table] at mem
  subst layout
  exact ⟨_, rfl, rfl, by simp, .cons .nil (.cons (.cons (.data rfl rfl .nil) .nil) .nil),
    by simp [Stored, table, rank]⟩

private theorem source_checks (n : Nat) :
    ∀ mode, Checks ⟨table, [], [], exports table []⟩ mode [] (source n) (.data 0) := by
  induction n with
  | zero => exact fun _ => .con rfl rfl .nil rfl .nil
  | succ n ih => exact fun _ => .con rfl rfl .nil rfl (.cons (ih true) .nil)

theorem admitted (n : Nat) : Admits decls [] (source n) natTy :=
  ⟨table, .data 0, table_ok, .data rfl rfl .nil, source_checks n false⟩

theorem evaluates (n : Nat) : evaluate [] (n + 1) (source n) = some (value n) := by
  unfold evaluate
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [source, observe, force.eq_def]
    simp [ih, value]

theorem compiles (n : Nat) : compile decls [] (n + 1) none (source n) = some (numeral n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [source, compile]
    unfold decls at ih
    simp [decls, guard, ih]
    <;> rfl

theorem encodes (n : Nat) : encode decls (value n) = some (normal n) := by
  induction n with
  | zero => rw [value, encode]; rfl
  | succ n ih =>
    rw [value, encode]
    unfold decls at ih
    simp [decls, guard, ih]
    <;> rfl

theorem correct (n : Nat) : Correct decls [] (source n) natTy := by
  intro _ result done fuel term built
  cases evaluates_unique (show Evaluates [] (source n) (value n) from ⟨_, evaluates n⟩) done
  cases compile_unique (compiles n) built
  exact ⟨normal n, encodes n, reads_numeral n⟩

def projection (fallback child : Term) : Term :=
  .app (.app (.app succ child) fallback) (.lam .o (.var 0 []))

theorem projection_enter {t fallback child : Term} {a : Addr}
  (node : t.sub a = some (projection fallback child)) (fuel : Nat) (tape : List Side)
    (stacks : Stacks) : eval (fuel + 24) t ⟨.down a, stacks, tape⟩ =
      eval fuel t ⟨.down (.arg :: .fn :: .fn :: a), stacks, tape⟩ := by
  simp only [eval, step, descend, node, projection, succ, Option.bind_some, Term.child,
    binder, pushPath, select, occs, List.findSome?, popPath, List.reverse, List.reverseAux,
    Option.map, Nat.reduceEqDiff, ↓reduceIte, List.append_nil]

theorem projection_leave {t fallback child : Term} {a : Addr}
  (node : t.sub a = some (projection fallback child)) (fuel : Nat) (tape : List Side)
    (stacks : Stacks) : eval (fuel + 24) t ⟨.up (.arg :: .fn :: .fn :: a), stacks, tape⟩ =
      eval fuel t ⟨.up a, stacks, tape⟩ := by
  simp only [eval, step, descend, node, projection, succ, Option.bind_some, Term.child,
    binder, pushPath, select, occs, List.findSome?, popPath, List.reverse, List.reverseAux,
    Option.map, Nat.reduceEqDiff, ↓reduceIte, List.nil_append, List.append_nil]

def nested (n : Nat) : Nat → Expr
  | 0 => source n
  | depth + 1 => .casesOnData (.con 0 [] 1 [nested n depth]) natTy [source 0, .var 0] 0

def graph (n : Nat) : Nat → Term
  | 0 => numeral n
  | depth + 1 => projection zero (graph n depth)

theorem nested_admitted (n depth : Nat) : Admits decls [] (nested n depth) natTy := by
  refine ⟨table, .data 0, table_ok, .data rfl rfl .nil, ?_⟩
  suffices ∀ mode, Checks ⟨table, [], [], exports table []⟩ mode [] (nested n depth) (.data 0) from this false
  induction depth with
  | zero => exact source_checks n
  | succ depth ih =>
    exact fun _ => .cases (slot := 0) (.con rfl rfl .nil rfl (.cons (ih true) .nil)) rfl rfl
      (.data rfl rfl .nil) (.cons (.con rfl rfl .nil rfl .nil)
        (.cons (.var (zone := .loc) rfl (by decide)) .nil))

theorem nested_evaluates (n depth : Nat) : Evaluates [] (nested n depth) (value n) := by
  refine ⟨n + depth * 2 + 1, ?_⟩
  induction depth with
  | zero => exact evaluates n
  | succ depth ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    unfold evaluate at ih ⊢
    rw [observe] at ih ⊢
    have same : force [] (n + depth * 2 + 2 + 1) (.delay none (nested n (depth + 1)) []) =
      force [] (n + depth * 2 + 1) (.delay none (nested n depth) []) := rfl
    rw [same]
    cases eq : force [] (n + depth * 2 + 1) (.delay none (nested n depth) []) with
    | none => simp [eq] at ih
    | some head =>
      cases head with
      | fn => simp [eq] at ih
      | con family tag fields =>
        cases done : fields.mapM (observe [] (n + depth * 2)) with
        | none => simp [eq, done] at ih
        | some results =>
          have more := mapM_extend (observe_more [] _ 2) fields results done
          rw [Nat.add_comm 2] at more
          simp [eq, done] at ih
          simpa [more] using ih

theorem nested_compiles (n depth : Nat) :
    compile decls [] (n + 1 + depth * 2) none (nested n depth) = some (graph n depth) := by
  induction depth with
  | zero => exact compiles n
  | succ depth ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, nested, compile]
    unfold decls at ih
    simp [decls, guard, compile, ih, source]
    <;> rfl

theorem nested_reads (n depth : Nat) : ReadsBack (share (graph n depth)) (normal n) := by
  have affine : Affine.Once (graph n depth) ∧ Affine.Plain (graph n depth) := by
    induction depth with
    | zero => exact numeral_affine n
    | succ depth ih =>
      simp [graph, projection, zero, succ, Affine.Once, Affine.Plain, occurrences, ih.1, ih.2]
  rw [Affine.share_eq affine.1 affine.2]
  clear affine
  suffices ∀ t a, Term.sub t a = some (graph n depth) → Route t a [] → ReadsBack t (normal n) from
    this _ [] rfl ⟨fun _ fuel => ⟨fuel, rfl⟩, fun _ => ⟨1, rfl⟩, rfl⟩
  induction depth with
  | zero => exact fun _ a node route => read_node n a [] [] node route
  | succ depth ih =>
    intro t a node route
    rw [graph] at node
    apply ih t (.arg :: .fn :: .fn :: a) (by simp only [descend, node]; rfl)
    refine ⟨?_, ?_, rfl⟩
    · intro tape fuel
      obtain ⟨steps, eq⟩ := route.enter tape (fuel + 24)
      exact ⟨steps, eq.trans (projection_enter node fuel tape _)⟩
    · intro tape
      obtain ⟨steps, eq⟩ := route.leave tape
      exact ⟨steps + 24, (projection_leave node steps tape _).trans eq⟩

theorem nested_correct (n depth : Nat) : Correct decls [] (nested n depth) natTy := by
  intro _ result done fuel term built
  cases evaluates_unique (nested_evaluates n depth) done
  cases compile_unique (nested_compiles n depth) built
  exact ⟨normal n, encodes n, nested_reads n depth⟩

end LSL.Source.Scott.Unary
