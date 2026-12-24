import Formalization.SourceNat

namespace LSL.Source.Scott.Unary.Shared

def body (test left right : Path) : Term :=
  .app (.app (.var 0 test) (.var 0 left)) (.lam .o (.var 1 right))

def fork (label : Label) (child : Term) : Term :=
  .app (.lam .o (body [(label, .p)] [(label + 1, .p), (label, .q)]
    [(label + 1, .q), (label, .q)])) child

private def testStack (s : Stacks) (label : Label) := s.push label .p
private def branchStack (s : Stacks) (label : Label) (side : Side) :=
  (s.push (label + 1) side).push label .q

private theorem pop (s : Stacks) (label : Label) (side : Side) (path : Path) :
    popPath (s.push label side) ((label, side) :: path) = popPath s path := by
  have restore : (fun k => if k = label then s label else (s.push label side) k) = s := by
    funext k
    by_cases eq : k = label <;> simp [Stacks.push, eq]
  rw [popPath]
  have top : (s.push label side) label = side :: s label := by simp [Stacks.push]
  simp only [top, ↓reduceIte, restore]

private theorem mismatch (s : Stacks) (label : Label) (path : Path) :
    popPath (s.push label .q) ((label, .p) :: path) = none := by
  simp [popPath, Stacks.push]

private def choices (label : Label) (a : Addr) :=
  occs (body [(label, .p)] [(label + 1, .p), (label, .q)]
    [(label + 1, .q), (label, .q)]) 0 (.body :: .fn :: a)

private theorem select_test (s : Stacks) (label : Label) (a : Addr) :
    select (testStack s label) (choices label a) = some (.fn :: .fn :: .body :: .fn :: a, s) := by
  simp [choices, body, occs, select, testStack, pop, List.findSome?]
  rfl

private theorem select_left (s : Stacks) (label : Label) (a : Addr) :
    select (branchStack s label .p) (choices label a) = some (.arg :: .fn :: .body :: .fn :: a, s) := by
  simp [choices, body, occs, select, branchStack, pop, mismatch, List.findSome?]
  rfl

private theorem select_right (s : Stacks) (label : Label) (a : Addr) :
    select (branchStack s label .q) (choices label a) = some (.body :: .arg :: .body :: .fn :: a, s) := by
  simp [choices, body, occs, select, branchStack, pop, mismatch, List.findSome?]
  rfl

private theorem descend (t : Term) (a : Addr) (dir : Dir) :
    t.sub (dir :: a) = (t.sub a).bind (·.child dir) := rfl

def request (tape : List Side) := Side.q :: .q :: tape
def reply (side : Side) (tape : List Side) : List Side :=
  match side with
  | .p => .p :: tape
  | .q => .q :: .p :: .q :: tape

def Pass (t : Term) (a : Addr) (input output : List Side) : Prop :=
  ∀ (s : Stacks) (fuel : Nat), ∃ steps,
    eval steps t ⟨.down a, s, input⟩ = eval fuel t ⟨.up a, s, output⟩

structure HeadRoute (t : Term) (a : Addr) (side : Side) : Prop where
  ask : ∀ tail, Pass t a (request tail) (reply side tail)
  back : ∀ tail, Pass t a (reply side tail) (request tail)

section
variable {t child : Term} {a : Addr} {label : Label}
  (node : t.sub a = some (fork label child))
include node

private theorem start (s : Stacks) (tail : List Side) (fuel : Nat) :
    eval (fuel + 6) t ⟨.down a, s, tail⟩ =
      eval fuel t ⟨.down (.arg :: a), testStack s label, request tail⟩ := by
  simp only [eval, step, descend, node, fork, body, Term.child, Option.bind_some, binder,
    pushPath, testStack, request]

private theorem finish (s : Stacks) (tail : List Side) (fuel : Nat) :
    eval (fuel + 6) t ⟨.up (.arg :: a), testStack s label, request tail⟩ =
      eval fuel t ⟨.up a, s, tail⟩ := by
  have pick := select_test s label a
  unfold choices at pick
  simp only [eval, step, descend, node, fork, Term.child, Option.bind_some, pick, request]

private theorem callBranch (s : Stacks) (side : Side) (tail : List Side) (fuel : Nat) :
    ∃ steps, eval steps t ⟨.up (.arg :: a), testStack s label, reply side tail⟩ =
      eval fuel t ⟨.down (.arg :: a), branchStack s label side, tail⟩ := by
  have pick := select_test s label a
  unfold choices body at pick
  cases side
  · refine ⟨fuel + 5, ?_⟩
    simp only [eval, step, descend, node, fork, body, Term.child, Option.bind_some, pick,
      reply, binder, pushPath, branchStack]
  · refine ⟨fuel + 7, ?_⟩
    simp only [eval, step, descend, node, fork, body, Term.child, Option.bind_some, pick,
      reply, binder, pushPath, branchStack]

private theorem returnBranch (s : Stacks) (side : Side) (tail : List Side) (fuel : Nat) :
    ∃ steps, eval steps t ⟨.up (.arg :: a), branchStack s label side, tail⟩ =
      eval fuel t ⟨.down (.arg :: a), testStack s label, reply side tail⟩ := by
  have left := select_left s label a
  have right := select_right s label a
  unfold choices body at left right
  cases side
  · refine ⟨fuel + 5, ?_⟩
    simp only [eval, step, descend, node, fork, body, Term.child, Option.bind_some, left,
      reply, binder, pushPath, testStack]
  · refine ⟨fuel + 7, ?_⟩
    simp only [eval, step, descend, node, fork, body, Term.child, Option.bind_some, right,
      reply, binder, pushPath, testStack]

theorem fork_pass {side input output} (head : HeadRoute t (.arg :: a) side)
    (query : Pass t (.arg :: a) input output) : Pass t a input output := by
  intro s fuel
  let saved := testStack s label
  obtain ⟨back, hback⟩ := head.back output saved (fuel + 6)
  obtain ⟨leave, hleave⟩ := returnBranch node s side output back
  obtain ⟨middle, hmiddle⟩ := query (branchStack s label side) leave
  obtain ⟨enter, henter⟩ := callBranch node s side input middle
  obtain ⟨first, hfirst⟩ := head.ask input saved enter
  exact ⟨first + 6, (start node s input first).trans (hfirst.trans (henter.trans
    (hmiddle.trans (hleave.trans (hback.trans (finish node s output fuel))))))⟩

end

def Block (t : Term) (a : Addr) (input : List Side) : Prop :=
  ∀ s, ∃ steps, eval steps t ⟨.down a, s, input⟩ = some none

theorem fork_block {t child a label side input} (node : Term.sub t a = some (fork label child))
    (head : HeadRoute t (.arg :: a) side) (stuck : Block t (.arg :: a) input) : Block t a input := by
  intro s
  obtain ⟨middle, hmiddle⟩ := stuck (branchStack s label side)
  obtain ⟨enter, henter⟩ := callBranch node s side input middle
  obtain ⟨first, hfirst⟩ := head.ask input (testStack s label) enter
  exact ⟨first + 6, (start node s input first).trans (hfirst.trans (henter.trans hmiddle))⟩

private def tag : Nat → Side
  | 0 => .p
  | _ + 1 => .q

private def field : List Side := [.q, .p, .p]

private inductive Point : Nat → List Side → Nat → Prop where
  | here (n) : Point n [] n
  | deeper {n pre m} : Point n pre m → Point (n + 1) (field ++ pre) m

private def Protocol (t : Term) (a : Addr) (n : Nat) : Prop :=
  HeadRoute t a (tag n) ∧ ∀ pre m, Point n pre m →
    Pass t a (pre ++ request []) (pre ++ reply (tag m) []) ∧
    ∀ k, k < 2 → Block t a (pre ++ List.replicate k .q)

private theorem zero_route {t : Term} {a : Addr} (node : t.sub a = some zero) :
    HeadRoute t a .p := by
  constructor
  · intro tail s fuel
    refine ⟨fuel + 3, ?_⟩
    simp only [eval, step, descend, node, zero, Term.child, Option.bind_some, request, reply, binder, pushPath]
  · intro tail s fuel
    refine ⟨fuel + 3, ?_⟩
    simp [eval, step, node, zero, request, reply, select, occs, popPath]

private theorem succ_route {t child : Term} {a : Addr} (node : t.sub a = some (.app succ child)) :
    HeadRoute t a .q := by
  constructor
  · intro tail s fuel
    refine ⟨fuel + 9, ?_⟩
    simp only [eval, step, descend, node, succ, Term.child, Option.bind_some, request, reply, binder, pushPath]
  · intro tail s fuel
    refine ⟨fuel + 9, ?_⟩
    simp [eval, step, descend, node, succ, Term.child, request, reply, select, occs, popPath]

private theorem field_in {t child : Term} {a : Addr} (node : t.sub a = some (.app succ child))
    (s : Stacks) (tape : List Side) (fuel : Nat) :
    eval (fuel + 7) t ⟨.down a, s, field ++ tape⟩ = eval fuel t ⟨.down (.arg :: a), s, tape⟩ := by
  simp [eval, step, descend, node, succ, Term.child, field, select, occs, popPath, binder, pushPath]

private theorem field_out {t child : Term} {a : Addr} (node : t.sub a = some (.app succ child))
    (s : Stacks) (tape : List Side) (fuel : Nat) :
    eval (fuel + 7) t ⟨.up (.arg :: a), s, tape⟩ = eval fuel t ⟨.up a, s, field ++ tape⟩ := by
  simp [eval, step, descend, node, succ, Term.child, field, select, occs, popPath, binder, pushPath]

inductive Code where
  | z
  | next (child : Code)
  | inspect (child : Code)

def count : Code → Nat
  | .z => 0
  | .next child => count child + 1
  | .inspect child => count child

def labeled : Code → Label → Term
  | .z, _ => zero
  | .next child, label => .app succ (labeled child label)
  | .inspect child, label => fork label (labeled child (label + 2))

private theorem protocol (code : Code) {t : Term} (a : Addr) (label : Label)
    (node : t.sub a = some (labeled code label)) : Protocol t a (count code) := by
  induction code generalizing a label with
  | z =>
    rw [labeled] at node
    refine ⟨zero_route node, ?_⟩
    intro pre m point
    cases point
    refine ⟨(zero_route node).ask [], ?_⟩
    intro k lt s
    have casesK : k = 0 ∨ k = 1 := by omega
    rcases casesK with rfl | rfl <;> exact ⟨2, by simp [eval, step, descend, node, zero, Term.child]⟩
  | next child ih =>
    rw [labeled] at node
    have inner := ih (.arg :: a) label (by rw [descend, node]; rfl)
    refine ⟨succ_route node, ?_⟩
    intro pre m point
    cases point with
    | here =>
      refine ⟨(succ_route node).ask [], ?_⟩
      intro k lt s
      have casesK : k = 0 ∨ k = 1 := by omega
      rcases casesK with rfl | rfl <;> exact ⟨4, by simp [eval, step, descend, node, succ, Term.child]⟩
    | deeper below =>
      obtain ⟨pass, block⟩ := inner.2 _ _ below
      simp only [List.append_assoc]
      constructor
      · intro s fuel
        obtain ⟨steps, eq⟩ := pass s (fuel + 7)
        exact ⟨steps + 7, (field_in node s _ steps).trans (eq.trans (field_out node s _ fuel))⟩
      · intro k lt s
        obtain ⟨steps, eq⟩ := block k lt s
        exact ⟨steps + 7, (field_in node s _ steps).trans eq⟩
  | inspect child ih =>
    rw [labeled] at node
    have inner := ih (.arg :: a) (label + 2) (by rw [descend, node]; rfl)
    refine ⟨⟨fun tail => fork_pass node inner.1 (inner.1.ask tail),
      fun tail => fork_pass node inner.1 (inner.1.back tail)⟩, ?_⟩
    intro pre m point
    obtain ⟨pass, block⟩ := inner.2 pre m point
    exact ⟨fork_pass node inner.1 pass, fun k lt => fork_block node inner.1 (block k lt)⟩

def plain : Code → Term
  | .z => zero
  | .next child => .app succ (plain child)
  | .inspect child => .app (.lam .o (body [] [] [])) (plain child)

theorem labels (code : Code) (label : Label) :
    (shareAux (plain code) [] [] label).1 = labeled code label := by
  induction code generalizing label with
  | z => rfl
  | next child ih => exact congrArg (Term.app succ) (ih label)
  | inspect child ih => exact congrArg (fork label) (ih (label + 2))

private theorem Point.child {n pre m} (point : Point n pre (m + 1)) :
    Point n (childAddr pre 1 0) m := by
  generalize eq : m + 1 = value at point
  induction point with
  | here => rw [← eq]; exact .deeper (.here m)
  | deeper _ ih => simpa [childAddr, List.append_assoc] using Point.deeper (ih eq)

private theorem read_point {t : Term} {n : Nat} (valid : Protocol t [] n) (m : Nat)
    (pre : List Side) (anc : List Frame) (point : Point n pre m)
    (boundary : dropQ pre.reverse = (0, pre.reverse)) : Reads t anc Stacks.empty pre (normal m) := by
  induction m generalizing pre anc with
  | _ =>
    obtain ⟨pass, block⟩ := valid.2 _ _ point
    obtain ⟨steps, eq⟩ := pass Stacks.empty 1
    have minimal : ∀ k, k < 2 → ¬ Defined t .root Stacks.empty (pre ++ List.replicate k .q) := by
      intro k lt
      obtain ⟨fuel, stuck⟩ := block k lt Stacks.empty
      exact not_defined_of_stuck stuck
    have sem := sem_root.mpr ⟨steps, eval_out t steps _ _ (eq.trans (by rfl))⟩
    first
    | exact .node (V := pre) (n := 2) (l := 0) (m := 0) (x := 1) (args := []) sem minimal
        (by simpa [reply, tag] using parse_addr (l := 0) (m := 0) boundary) (by simp [resolve]) rfl (by simp)
    | rename_i pred ih
      refine .node (V := pre) (n := 2) (l := 1) (m := 1) (x := 0) (args := [normal pred]) sem minimal
        (by simpa [reply, tag, List.append_assoc] using parse_addr (l := 1) (m := 1) boundary)
        (by simp [resolve]) rfl ?_
      intro index arg found
      cases index with
      | zero => cases found; exact ih _ _ point.child (by simp [childAddr, dropQ])
      | succ => simp at found

theorem reads (code : Code) : ReadsBack (share (plain code)) (normal (count code)) := by
  rw [share, labels]
  exact read_point (protocol code [] 0 (t := labeled code 0) rfl) _ [] [] (.here _) rfl

def program : Code → Expr
  | .z => .con 0 [] 0 []
  | .next child => .con 0 [] 1 [program child]
  | .inspect child => .bind natTy (program child)
      (.casesOnData (.var 0) natTy [.var 0, .var 1] 0)

def budget : Code → Nat
  | .z => 1
  | .next child => budget child + 1
  | .inspect child => budget child + 3

theorem admitted (code : Code) : Admits decls [] (program code) natTy := by
  have fits : Fits table [] natTy (.data 0) := .data rfl rfl .nil
  refine ⟨table, .data 0, table_ok, fits, ?_⟩
  suffices ∀ mode, Checks ⟨table, [], [], exports table []⟩ mode [] (program code) (.data 0) from this false
  induction code with
  | z => exact fun _ => .con rfl rfl .nil rfl .nil
  | next child ih => exact fun _ => .con rfl rfl .nil rfl (.cons (ih true) .nil)
  | inspect child ih =>
    intro mode
    cases mode
    · exact .bind fits (ih true) (.cases (slot := 0) (.var (zone := .glob) rfl (by decide)) rfl rfl fits
        (.cons (.var (zone := .glob) rfl (by decide)) (.cons (.var (zone := .glob) rfl (by decide)) .nil)))
    · exact .bind fits (ih true) (.cases (slot := 0) (.var (zone := .loc) rfl (by decide)) rfl rfl fits
        (.cons (.var (zone := .loc) rfl (by decide)) (.cons (.var (zone := .loc) rfl (by decide)) .nil)))

theorem compiles (code : Code) : compile decls [] (budget code) none (program code) = some (plain code) := by
  induction code with
  | z => rfl
  | next child ih =>
    rw [program, budget, compile]
    unfold decls at ih
    simp [decls, guard, ih]
    <;> rfl
  | inspect child ih =>
    have longer := compile_more decls [] _ 2 _ _ _ ih
    rw [Nat.add_comm 2] at longer
    rw [program, budget, compile]
    change (compile decls [] (budget child + 2) none (program child)).bind
      (fun arg => some (Term.app (.lam .o (body [] [] [])) arg)) = _
    rw [longer]; rfl

private def delayed (code : Code) := Thunk.delay none (program code) []

private inductive Shape : Head → Prop where
  | zero : Shape (.con 0 0 [])
  | next (child : Thunk) : Shape (.con 0 1 [child])

private theorem inspect_head {child : Code} {head : Head} (shape : Shape head)
    (eq : force [] (budget child) (delayed child) = some head) :
    force [] (budget child + 3) (delayed (.inspect child)) = some head := by
  unfold delayed at eq ⊢
  cases shape <;> simp [program, force, guard, eq]

private theorem head_shape (code : Code) :
    ∃ head, Shape head ∧ force [] (budget code) (delayed code) = some head := by
  induction code with
  | z => exact ⟨_, .zero, rfl⟩
  | next child => exact ⟨_, .next (delayed child), rfl⟩
  | inspect child ih =>
    obtain ⟨head, shape, eq⟩ := ih
    exact ⟨head, shape, inspect_head shape eq⟩

theorem evaluates (code : Code) : evaluate [] (budget code) (program code) = some (value (count code)) := by
  change observe [] (budget code) (delayed code) = _
  induction code with
  | z => rfl
  | next child ih =>
    rw [budget, observe]
    have head : force [] (budget child + 1) (delayed (.next child)) = some (.con 0 1 [delayed child]) := rfl
    simp [head, ih, count, value]
  | inspect child ih =>
    obtain ⟨head, shape, eq⟩ := head_shape child
    have same := inspect_head shape eq
    have longer := force_more [] _ 3 _ _ eq
    have more := observe_more [] _ 3 _ _ ih
    rw [Nat.add_comm 3] at longer more
    rw [budget, count, observe, same]
    rw [observe, longer] at more
    exact more

theorem correct (code : Code) : Correct decls [] (program code) natTy := by
  intro _ result done fuel term built
  cases evaluates_unique (show Evaluates [] (program code) (value (count code)) from ⟨_, evaluates code⟩) done
  cases compile_unique (compiles code) built
  exact ⟨_, encodes (count code), reads code⟩

end LSL.Source.Scott.Unary.Shared
