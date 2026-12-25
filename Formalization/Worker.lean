import Formalization.RepeatedCalls

namespace LSL.Source.Scott.EvalPrefix.Calls.Worker
open Environment Environment.Formation

def body : Nat → Nat → Term
  | 0, index => .app (.var index []) (.lam .o (.var 0 []))
  | depth + 1, index => .app (.var index []) (.lam .o (body depth (index + 1)))

def Focus (t : Term) (root caller : Addr) (log : List Exit) (flag : Bool) :=
  ∃ head, Solo t head ∧ ∀ tape hist,
    let port : Port := ⟨tape, log, caller :: hist⟩
    let query := inspect (tag flag) (2 - (tag flag + 1)) port
    let reply := answer (tag flag) 0 ⟨head, []⟩ {port with hist := caller :: head :: hist}
    Pass t root query reply ∧ Pass t root reply query

private theorem matchStep {t : Term} {root site index rest value log sourceLog flag}
    (node : t.sub root = some (.app (.var index []) (.lam .o rest)))
    (link : Portal t (.fn :: root) (.arg :: site) (boxCode value) (.arg :: root)
      log sourceLog [.fn :: root] [.fn :: site])
    (single : Solo t (headOcc (.arg :: site) 1 1))
    (branch : Focus t (.body :: .arg :: root) (.fn :: site) (token (.arg :: site) 1 1 :: log) flag) :
    Focus t root (.fn :: site) log flag := by
  obtain ⟨head, unique, paths⟩ := branch
  refine ⟨head, unique, ?_⟩
  intro tape hist
  let caller := Dir.fn :: site
  let ticket := headOcc (.arg :: site) 1 1
  let query := inspect (tag flag) (2 - (tag flag + 1)) ⟨tape, log, hist⟩
  let reply := answer (tag flag) 0 ⟨head, []⟩ ⟨tape, log, head :: hist⟩
  let wrap := fun (port : Port) => {port with hist := caller :: port.hist}
  let enter := fun port => mark ticket (wrap port)
  have dispatch (port : Port) := Portal.inspectAt (values := [value]) (first := 0) (count := 1)
    (size := 1) (by decide) rfl link single port
  obtain ⟨front, back⟩ := paths tape (ticket :: hist)
  have start := single.swap caller hist
  have finish : SameStacks t (caller :: head :: ticket :: hist) (ticket :: caller :: head :: hist) :=
    fun target => (single.cross [caller, head] hist target).symm
  refine ⟨?_, ?_⟩
  · exact Pass.arms (before := []) (after := []) (arity := 1) (body := rest) (test := .var index [])
      (input := wrap query) (output := wrap reply) (entered := enter query) (leaving := enter reply)
      (ticket := token (.arg :: site) 1 1) node (dispatch query).1
      (front.adjust (fun target => (start target).symm) (fun target => (finish target).symm)) (dispatch reply).2
  · exact Pass.arms (before := []) (after := []) (arity := 1) (body := rest) (test := .var index [])
      (input := wrap reply) (output := wrap query) (entered := enter reply) (leaving := enter query)
      (ticket := token (.arg :: site) 1 1) node (dispatch reply).1 (back.adjust finish start) (dispatch query).2

private theorem lastField {t : Term} {root site index value log sourceLog flag}
    (node : t.sub root = some (.app (.var index []) (.lam .o (.var 0 []))))
    (link : Portal t (.fn :: root) (.arg :: site) (boxCode value) (.arg :: root)
      log sourceLog [.fn :: root] [.fn :: site])
    (single : Solo t (headOcc (.arg :: site) 1 1))
    (apart : handler (.arg :: site) 0 1 ≠ .arg :: root)
    (childView : View t (.arg :: .arg :: site) 2 (tag flag) 0
      (⟨fieldOcc (.arg :: site) 1 1 0, [⟨.body :: .arg :: root, []⟩]⟩ :: sourceLog) []) :
    Focus t root (.fn :: site) log flag := by
  obtain ⟨head, unique, paths⟩ := childView
  refine ⟨head, unique, ?_⟩
  intro tape hist
  let field := Dir.body :: .arg :: root
  let active := [fieldOcc (.arg :: site) 1 1 0, field, Dir.fn :: root]
  let caller := Dir.fn :: site
  let query := inspect (tag flag) (2 - (tag flag + 1)) ⟨tape, log, hist⟩
  let reply := answer (tag flag) 0 ⟨head, []⟩ ⟨tape, log, head :: hist⟩
  have use : t.sub field = some (.var 0 []) := by
    change ((t.sub root).bind (·.child .arg)).bind (·.child .body) = _; rw [node]; rfl
  have step (input output : Port) := Pass.linkedField (input := input) (output := output)
    (earlier := []) (before := []) (after := []) (value := value) (test := .var index [])
    (rest := .var 0 []) (saved := []) (count := 1) (size := 1) (by decide) rfl node link apart single use rfl
    (by simp [field, bodyAt, argDepth])
  obtain ⟨front, back⟩ := paths tape (active ++ hist) List.nil_suffix
  have swap := unique.cross active hist
  have enter := step query reply (front.adjust (fun _ => rfl) (fun target => (swap target).symm))
  have leave := step reply query (back.adjust swap (fun _ => rfl))
  let wrap := fun (port : Port) => {port with hist := caller :: port.hist}
  let entered := fun port => mark (headOcc (.arg :: site) 1 1) (wrap port)
  have dispatch (port : Port) := Portal.inspectAt (values := [value]) (first := 0) (count := 1)
    (size := 1) (by decide) rfl link single port
  have compose (first last : Port) :=
    Pass.arms (before := []) (after := []) (arity := 1) (body := .var 0 []) (test := .var index [])
      (input := wrap {first with log := log}) (output := wrap {last with log := log})
      (entered := entered {first with log := log}) (leaving := entered {last with log := log})
      (ticket := token (.arg :: site) 1 1) node (dispatch first).1
  exact ⟨compose query reply enter (dispatch reply).2, compose reply query leave (dispatch query).2⟩

theorem projects {t : Term} {context depth}
    (binding : t.sub [.fn] = some (.lam .o context)) (worker : t.sub [.arg] = some (.lam .o (body depth 0))) :
    Projects t := by
  intro site prior value flag app bound len childView
  have fnUse : t.sub (.fn :: site) = some (.var 0 []) := by
    change (t.sub site).bind _ = _; rw [app]; rfl
  have argNode : t.sub (.arg :: site) = some (boxCode value) := by
    change (t.sub site).bind _ = _; rw [app]; rfl
  have single := formedSolo (values := [value]) (count := 1) (tag := 0) (by decide) argNode
  have amount : prior.length = argDepth (.fn :: site) - argDepth [.fn] := by simpa [argDepth] using len
  have loop (num index : Nat) (root : Addr) (saved : List Exit)
      (node : t.sub root = some (body num index)) (hit : binder root index = .inr [.arg])
      (size : saved.length + 1 = argDepth root) :
      Focus t root (.fn :: site) (saved ++ [⟨.fn :: site, prior⟩]) flag := by
    induction num generalizing index root saved with
    | zero | succ num ih =>
      rw [body] at node
      have use : t.sub (.fn :: root) = some (.var index []) := by
        change (t.sub root).bind _ = _; rw [node]; rfl
      have link := Portal.parameterAt (log := []) (saved := saved) binding fnUse bound amount worker use hit
        (by simp [argDepth] at size ⊢; omega) argNode (binder_above hit).2.2
      first
      | refine lastField node link single ?_ (childView _ ?_)
        · exact Fields.separateSides (src := .fn) (dst := .arg) (by decide)
            ((binder_above bound).2.2.trans (List.suffix_cons .arg site)) (binder_above hit).2.2 0 0 1 0
        · simp [len, argDepth]
      | refine matchStep node link single (ih (index + 1) (.body :: .arg :: root)
          (token (.arg :: site) 1 1 :: saved) ?_ hit ?_)
        · change ((t.sub root).bind (·.child .arg)).bind (·.child .body) = _; rw [node]; rfl
        · simp [argDepth] at size ⊢; omega
  have start : t.sub [.body, .arg] = some (body depth 0) := by
    change (t.sub [.arg]).bind _ = _; rw [worker]; rfl
  obtain ⟨head, unique, paths⟩ := loop depth 0 _ [] start rfl rfl
  refine ⟨head, unique, ?_⟩
  intro tape hist _
  let query := inspect (tag flag) (2 - (tag flag + 1)) ⟨tape, [], hist⟩
  let reply := answer (tag flag) 0 ⟨head, []⟩ ⟨tape, [], head :: hist⟩
  obtain ⟨front, back⟩ := paths tape hist
  have step (first last : Port) := Pass.invokeAt (input := first) (output := last) binding app bound amount worker
  simpa only [under, query, reply, inspect, answer, mark, ask, request, List.append_nil] using
    And.intro (step query reply front) (step reply query back)

open _root_.LSL.Source.Scott.Examples

def source : Nat → Nat → Expr
  | 0, index => .casesOnData (.var index) (.data 0 []) [.var 0] 1
  | num + 1, index => .casesOnData (.var index) (.data 0 []) [source num (index + 1)] 1

def fn (depth : Nat) := Expr.lam (.data 1 []) (source depth 0)
def program (depth : Nat) (tree : Tree) := Expr.bind (.arr (.data 1 []) (.data 0 [])) (fn depth) tree.source
def term (depth : Nat) (tree : Tree) := Term.app (.lam .o tree.code) (.lam .o (body depth 0))

theorem admitted (depth : Nat) (tree : Tree) : Admits decls [] (program depth tree) (.data 0 []) := by
  have bitFits : Fits table [] (.data 0 []) (.data 0) := .data rfl rfl .nil
  have boxFits : Fits table [] (.data 1 []) (.data 1) := .data rfl rfl .nil
  have checks (num index : Nat) (ctx : Context) (atBox : ctx[index]? = some (.data 1, .loc)) :
      Checks ⟨table, [], [], exports table []⟩ true ctx (source num index) (.data 0) := by
    induction num generalizing index ctx with
    | zero =>
      exact .cases (slot := 1) (.var atBox (by decide)) rfl rfl bitFits (.cons (.var (zone := .loc) rfl (by decide)) .nil)
    | succ num ih =>
      refine .cases (slot := 1) (.var atBox (by decide)) rfl rfl bitFits (.cons (ih (index + 1) _ ?_) .nil)
      simp [branchContext, restrict, atBox, rank, table]
  exact ⟨table, .data 0, layouts_ok, bitFits, .bind (ty := .arr (.data 1) (.data 0) 0)
    (.arr boxFits bitFits) (.lam boxFits (checks depth 0 _ rfl)) (tree.checked false)⟩

theorem compiled (depth : Nat) (tree : Tree) :
    compile decls [] (tree.cost 2 + depth + 4) none (program depth tree) = some (term depth tree) := by
  have aux (num index : Nat) : compile decls [] (tree.cost 2 + num + 2) none (source num index) =
      some (body num index) := by
    induction num generalizing index with
    | zero => rfl
    | succ num ih =>
      have built := ih (index + 1)
      have use : compile decls [] (tree.cost 2 + num + 2) none (.var index) = some (.var index []) := rfl
      rw [source, show tree.cost 2 + (num + 1) + 2 = tree.cost 2 + num + 2 + 1 by omega, compile.eq_def]
      unfold decls at built use ⊢
      simp [guard, List.mapM_cons, built, use, body, lambdas]
  have built := aux depth 0
  have lambda : compile decls [] (tree.cost 2 + depth + 3) none (fn depth) = some (.lam .o (body depth 0)) := by
    rw [fn, compile.eq_def]; simp [built]
  have caller := compileTree tree (tree.cost 2 + depth) (by omega)
  rw [program, compile.eq_def]; simp [lambda, caller, term]

private def env (depth : Nat) := [Thunk.delay none (fn depth) []]

private theorem inspectAll (depth fuel : Nat) (arg : Expr) (num index : Nat) (locals : List Thunk)
    (entry : locals[index]? = some (.delay none (.con 1 [] 0 [arg]) (env depth))) :
    force [] (fuel + num + 5) (.delay none (source num index) locals) =
      force [] (fuel + 3) (.delay none arg (env depth)) := by
  induction num generalizing index locals with
  | zero =>
    have tested : force [] (fuel + 4) (.delay none (.var index) locals) =
        some (.con 1 0 [.delay none arg (env depth)]) := by
      rw [force.eq_def]; simp only [entry]; rfl
    rw [source, force.eq_def]; simp only [tested]; rfl
  | succ num ih =>
    have tested : force [] (fuel + num + 5) (.delay none (.var index) locals) =
        some (.con 1 0 [.delay none arg (env depth)]) := by
      rw [force.eq_def]; simp only [entry]; rfl
    rw [source, show fuel + (num + 1) + 5 = fuel + num + 5 + 1 by omega, force.eq_def]
    simp only [tested]
    exact ih (index + 1) (.delay none arg (env depth) :: locals) entry

theorem evaluates (depth : Nat) (tree : Tree) : Evaluates [] (program depth tree) tree.value := by
  have run (expr : Tree) (fuel : Nat) (enough : expr.cost (depth + 3) ≤ fuel) :
      force [] (fuel + 3) (.delay none expr.source (env depth)) = some (.con 0 (tag expr.result) []) := by
    induction expr generalizing fuel with
    | bit flag => cases flag <;> rfl
    | call arg ih =>
      simp only [Tree.cost] at enough
      obtain ⟨num, rfl⟩ : ∃ num, fuel = num + depth + 3 := ⟨fuel - (depth + 3), by omega⟩
      have step := inspectAll depth num arg.source depth 0 [.delay none (.con 1 [] 0 [arg.source]) (env depth)] rfl
      exact step.trans (ih num (by omega))
    | branch test yes no testIH yesIH noIH =>
      simp only [Tree.cost] at enough
      cases fuel with
      | zero => omega
      | succ fuel =>
        have testEq := testIH fuel (by omega)
        have yesEq := yesIH fuel (by omega)
        have noEq := noIH fuel (by omega)
        rw [Tree.source, force.eq_def]
        cases flag : test.result <;> simp [testEq, Tree.result, flag, tag, guard] at *
        · exact noEq
        · exact yesEq
  have done : force [] (tree.cost (depth + 3) + 4) (.delay none (program depth tree) []) =
      some (.con 0 (tag tree.result) []) := run tree _ (Nat.le_refl _)
  refine ⟨tree.cost (depth + 3) + 4, ?_⟩
  rw [evaluate, observe.eq_def]; simp [done, Tree.value]

theorem readback (depth : Nat) (tree : Tree) :
    ∃ expected, encode decls tree.value = some expected ∧ ReadsBack (share (term depth tree)) expected := by
  have inner := tree.viewWith (t := term depth tree) (site := [.body, .fn]) (prior := [])
    (projects (context := tree.code) (depth := depth) rfl rfl) rfl rfl rfl
  have root : View (term depth tree) [] 2 (tag tree.result) 0 [] [] :=
    View.bind (body := tree.code) (value := .lam .o (body depth 0)) rfl inner
  have valid : tag tree.result < 2 := by cases tree.result <;> decide
  refine ⟨_, ?_, leaf valid root.closed⟩
  rw [Tree.value, encode]; cases tree.result <;> rfl

theorem correct (depth : Nat) (tree : Tree) : Correct decls [] (program depth tree) (.data 0 []) := by
  intro _ actual evaluated fuel code built
  rw [evaluates_unique evaluated (evaluates depth tree), compile_unique built (compiled depth tree)]
  exact readback depth tree

end LSL.Source.Scott.EvalPrefix.Calls.Worker
