import Formalization.FieldEval

namespace LSL.Source.Scott.EvalPrefix
open Environment Environment.Formation

theorem Portal.inspectAt {t addr origin count first size patternRoot log sourceLog pending carry}
    {values : List Term} (valid : first < count) (len : values.length = size)
    (link : Portal t addr origin (values.foldl Term.app (constructor count first size))
      patternRoot log sourceLog pending carry)
    (unique : Solo t (headOcc origin count size)) (port : Port) :
    let base := {port with log := log, hist := carry ++ port.hist}
    let query := inspect first (count - (first + 1)) base
    let reply := answer first size (token origin count size) (mark (headOcc origin count size) base)
    Pass t addr query reply ∧ Pass t addr reply query := by
  let base := {port with log := log}
  let query := inspect first (count - (first + 1)) base
  let reply := answer first size (token origin count size) (mark (headOcc origin count size) base)
  have pair := inspection valid len link.1 ⟨port.tape, sourceLog, pending ++ port.hist⟩
  have swap := unique.cross pending port.hist
  have front := link.2.2.2 query reply rfl rfl ((Pass.exactRoute pair.1).adjust (fun _ => rfl)
    (fun target => (swap target).symm))
  have back := link.2.2.2 reply query rfl rfl ((Pass.exactRoute pair.2).adjust swap (fun _ => rfl))
  have finish := unique.cross carry port.hist
  exact ⟨front.adjust (fun _ => rfl) finish, back.adjust (fun target => (finish target).symm) (fun _ => rfl)⟩

namespace Calls

abbrev workerCode := Term.lam .o (.app (.var 0 []) (.lam .o (.var 0 [])))
abbrev boxCode (value : Term) := Term.app (constructor 1 0 1) value

def load (base site : Addr) (prior : List Exit) (port : Port) :=
  let arm := Dir.body :: .arg :: base
  let field := Dir.body :: .arg :: arm
  let param := Dir.fn :: arm
  child (.arg :: site) 1 1 0 ⟨field, []⟩
    (mark field (argument param [] (under prior port)))

theorem project {t : Term} {base site context idx prior value input output}
    (binding : t.sub (.fn :: base) = some (.lam .o context))
    (worker : t.sub (.arg :: base) = some workerCode)
    (app : t.sub site = some (.app (.var idx []) (boxCode value)))
    (bound : binder (.fn :: site) idx = .inr (.fn :: base))
    (depth : List.length prior = argDepth (.fn :: site) - argDepth (.fn :: base))
    (inside : (.fn :: base) <:+ site)
    (same : input.log = output.log)
    (route : Pass t (.arg :: .arg :: site) (load base site prior input) (load base site prior output)) :
    Pass t site (under prior input) (under prior output) := by
  rcases input with ⟨first, log, initial⟩
  rcases output with ⟨last, other, final⟩
  change log = other at same
  subst other
  let input : Port := ⟨first, log, initial⟩
  let output : Port := ⟨last, log, final⟩
  let arm := Dir.body :: .arg :: base
  let field := Dir.body :: .arg :: arm
  let param := Dir.fn :: arm
  have node : t.sub arm = some (.app (.var 0 []) (.lam .o (.var 0 []))) := by
    change (t.sub (.arg :: base)).bind _ = _; rw [worker]; rfl
  have use : t.sub param = some (.var 0 []) := by
    change (t.sub arm).bind _ = _; rw [node]; rfl
  have fieldUse : t.sub field = some (.var 0 []) := by
    change ((t.sub arm).bind (·.child .arg)).bind (·.child .body) = _; rw [node]; rfl
  have fnUse : t.sub (.fn :: site) = some (.var idx []) := by
    change (t.sub site).bind _ = _; rw [app]; rfl
  have argNode : t.sub (.arg :: site) = some (boxCode value) := by
    change (t.sub site).bind _ = _; rw [app]; rfl
  have single := formedSolo (values := [value]) (count := 1) (tag := 0) (by decide) argNode
  have apart := Fields.separateSides (src := .fn) (dst := .arg) (by decide)
    (inside.trans (List.suffix_cons .arg site)) (List.suffix_cons .body (.arg :: base)) 0 0 1 0
  have transport {log : List Exit} := Portal.parameterAt (log := log) (arm := arm) (saved := [])
    binding fnUse bound depth worker use rfl (by simp [param, arm, argDepth]) argNode (List.suffix_cons _ _)
  let ticket := token (.arg :: site) 1 1
  let enter := fun port => mark (headOcc (.arg :: site) 1 1) (argument (.fn :: site) prior port)
  have pass (port : Port) := Portal.inspectAt (values := [value]) (first := 0) (count := 1)
    (size := 1) (by decide) rfl (transport (log := port.log)) single port
  apply Pass.invokeAt binding app bound depth worker
  refine Pass.arms (before := []) (after := []) (arity := 1) (body := .var 0 []) (test := .var 0 [])
    (ticket := ticket) (entered := enter input) (leaving := enter output) node (pass input).1 ?_ (pass output).2
  exact Pass.linkedField (input := input) (output := output) (earlier := []) (before := []) (after := [])
    (value := value) (test := .var 0 []) (rest := .var 0 []) (saved := []) (count := 1) (size := 1)
    (by decide) rfl node (transport (log := input.log)) apart single fieldUse rfl
    (by simp [armAt, fnAt, arm, bodyAt, argDepth]) route

inductive Tree where
  | bit (flag : Bool)
  | call (arg : Tree)
  | branch (test yes no : Tree)

def tag (flag : Bool) : Nat := if flag then 0 else 1

def Tree.result : Tree → Bool
  | .bit flag => flag
  | .call arg => arg.result
  | .branch test yes no => if test.result then yes.result else no.result

def Tree.code : Tree → Term
  | .bit flag => constructor 2 (tag flag) 0
  | .call arg => .app (.var 0 []) (boxCode arg.code)
  | .branch test yes no => .app (.app test.code yes.code) no.code

private theorem valid (flag) : tag flag < 2 := by cases flag <;> decide

private theorem choose {t : Term} {site log test yes no flag left right}
    (node : t.sub site = some (.app (.app test yes) no))
    (selector : View t (.fn :: .fn :: site) 2 (tag flag) 0 log [])
    (first : ∀ exit, View t (.arg :: .fn :: site) 2 (tag left) 0 (exit :: log) [])
    (last : ∀ exit, View t (.arg :: site) 2 (tag right) 0 (exit :: log) []) :
    View t site 2 (tag (if flag then left else right)) 0 log [] := by
  obtain ⟨ticket, single, paths⟩ := selector
  cases flag
  · exact View.select (before := [yes]) (after := []) (test := test) (body := no) (arity := 0)
      node single paths ((last _).weaken (List.suffix_cons ticket []))
  · exact View.select (before := []) (after := [no]) (test := test) (body := yes) (arity := 0)
      node single paths ((first _).weaken (List.suffix_cons ticket []))

def Projects (t : Term) :=
  ∀ (site : Addr) (prior : List Exit) (value : Term) (flag : Bool),
    t.sub site = some (.app (.var 0 []) (boxCode value)) → binder site 0 = .inr [.fn] →
    prior.length = argDepth site →
    (∀ log : List Exit, log.length = argDepth (.arg :: .arg :: site) →
      View t (.arg :: .arg :: site) 2 (tag flag) 0 log []) →
    View t site 2 (tag flag) 0 prior []

theorem Tree.viewWith {t : Term} {site} {prior : List Exit} (tree : Tree) (projects : Projects t)
    (node : t.sub site = some tree.code) (bound : binder site 0 = .inr [.fn])
    (len : prior.length = argDepth site) : View t site 2 (tag tree.result) 0 prior [] := by
  induction tree generalizing site prior with
  | bit flag => exact (formed (values := []) (valid flag) node).view len
  | branch test yes no testIH yesIH noIH =>
    apply choose (test := test.code) (yes := yes.code) (no := no.code)
      (flag := test.result) (left := yes.result) (right := no.result) node
    · refine testIH (site := .fn :: .fn :: site) ?_ bound (by simpa using len)
      change ((t.sub site).bind (·.child .fn)).bind (·.child .fn) = _; rw [node]; rfl
    · intro exit
      refine yesIH (site := .arg :: .fn :: site) ?_ bound (by simp [argDepth] at len ⊢; omega)
      change ((t.sub site).bind (·.child .fn)).bind (·.child .arg) = _; rw [node]; rfl
    · intro exit
      refine noIH (site := .arg :: site) ?_ bound (by simp [argDepth] at len ⊢; omega)
      change (t.sub site).bind _ = _; rw [node]; rfl
  | call arg ih =>
    have childNode : t.sub (.arg :: .arg :: site) = some arg.code := by
      change ((t.sub site).bind (·.child .arg)).bind (·.child .arg) = _; rw [node]; rfl
    exact projects site prior arg.code arg.result node bound len (fun _ depth => ih childNode bound depth)

  theorem Tree.view {t : Term} {context site} {prior : List Exit} (tree : Tree)
    (binding : t.sub [.fn] = some (.lam .o context)) (worker : t.sub [.arg] = some workerCode)
    (node : t.sub site = some tree.code) (bound : binder site 0 = .inr [.fn])
    (len : prior.length = argDepth site) : View t site 2 (tag tree.result) 0 prior [] := by
    refine tree.viewWith ?_ node bound len
    intro site prior value flag node bound len childView
    let prefixLog := (load [] site prior ⟨[], [], []⟩).log
    let active := (load [] site prior ⟨[], [], []⟩).hist
    have depth : prefixLog.length = argDepth (.arg :: .arg :: site) := by
      simp [prefixLog, load, child, argument, under, mark, len, argDepth]
    obtain ⟨head, single, paths⟩ := childView prefixLog depth
    refine ⟨head, single, ?_⟩
    intro tape hist _
    let port : Port := ⟨tape, [], hist⟩
    let query := inspect (tag flag) (2 - (tag flag + 1)) port
    let reply := answer (tag flag) 0 ⟨head, []⟩ (mark head port)
    obtain ⟨front, back⟩ := paths tape (active ++ hist) List.nil_suffix
    have swap := single.cross active hist
    have amount : prior.length = argDepth (.fn :: site) - argDepth [.fn] := by simpa [argDepth] using len
    have step {input output : Port} (eq : input.log = output.log) :=
      project (value := value) binding worker node (idx := 0) bound amount (binder_above bound).2.2 eq
    have forward := step (input := query) (output := reply) rfl
      (front.adjust (fun _ => rfl) (fun target => (swap target).symm))
    have backward := step (input := reply) (output := query) rfl
      (back.adjust swap (fun _ => rfl))
    simpa only [under, query, reply, port, inspect, answer, mark, ask, request, List.append_nil]
      using And.intro forward backward

open _root_.LSL.Source.Scott.Examples

def Tree.source : Tree → Expr
  | .bit flag => Examples.bit flag
  | .call arg => .app (.var 0) (.con 1 [] 0 [arg.source])
  | .branch test yes no => .casesOnData test.source (.data 0 []) [yes.source, no.source] 0

def Tree.cost (perCall : Nat) : Tree → Nat
  | .bit _ => 0
  | .call arg => arg.cost perCall + perCall
  | .branch test yes no => max (test.cost perCall) (max (yes.cost perCall) (no.cost perCall)) + 1

def worker := Expr.lam (.data 1 []) (.casesOnData (.var 0) (.data 0 []) [.var 0] 1)
def Tree.program (tree : Tree) := Expr.bind (.arr (.data 1 []) (.data 0 [])) worker tree.source
def Tree.term (tree : Tree) := Term.app (.lam .o tree.code) workerCode
def Tree.value (tree : Tree) := Value.con 0 (tag tree.result) []

theorem compileTree (tree : Tree) (fuel : Nat) (enough : tree.cost 2 ≤ fuel) :
    compile decls [] (fuel + 3) none tree.source = some tree.code := by
  induction tree generalizing fuel with
  | bit flag => cases flag <;> rfl
  | call arg ih =>
    simp only [Tree.cost] at enough
    obtain ⟨num, rfl⟩ : ∃ num, fuel = num + 2 := ⟨fuel - 2, by omega⟩
    have built := ih num (by omega)
    have boxed : compile decls [] (num + 4) none (.con 1 [] 0 [arg.source]) = some (boxCode arg.code) := by
      rw [compile.eq_def]
      unfold decls at built ⊢
      simp [guard, List.mapM_cons, built, boxCode]
    change (compile decls [] (num + 4) none (.con 1 [] 0 [arg.source])).bind
      (fun term => some (Term.app (.var 0 []) term)) = _
    rw [boxed]; rfl
  | branch test yes no testIH yesIH noIH =>
    simp only [Tree.cost] at enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      have testEq := testIH fuel (by omega)
      have yesEq := yesIH fuel (by omega)
      have noEq := noIH fuel (by omega)
      rw [Tree.source, compile.eq_def]
      unfold decls at testEq yesEq noEq ⊢
      simp [guard, List.mapM_cons, testEq, yesEq, noEq, Tree.code, lambdas]

theorem Tree.compiled (tree : Tree) :
    compile decls [] (tree.cost 2 + 4) none tree.program = some tree.term := by
  have built := compileTree tree _ (Nat.le_refl _)
  have fn : compile decls [] (tree.cost 2 + 3) none worker = some workerCode := rfl
  rw [program, compile.eq_def]
  simp [built, fn, term]

private def callerEnv := [Thunk.delay none worker []]

private theorem forceTree (tree : Tree) (fuel : Nat) (enough : tree.cost 3 ≤ fuel) :
    force [] (fuel + 3) (.delay none tree.source callerEnv) = some (.con 0 (tag tree.result) []) := by
  induction tree generalizing fuel with
  | bit flag => cases flag <;> rfl
  | call arg ih =>
    simp only [Tree.cost] at enough
    obtain ⟨num, rfl⟩ : ∃ num, fuel = num + 3 := ⟨fuel - 3, by omega⟩
    exact ih num (by omega)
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

theorem Tree.evaluates (tree : Tree) : Evaluates [] tree.program tree.value := by
  have done : force [] (tree.cost 3 + 4) (.delay none tree.program []) =
      some (.con 0 (tag tree.result) []) := forceTree tree _ (Nat.le_refl _)
  refine ⟨tree.cost 3 + 4, ?_⟩
  rw [evaluate, observe.eq_def]
  simp [done, value]

theorem Tree.checked (tree : Tree) : ∀ mode, Checks ⟨table, [], [], exports table []⟩ mode
    [(.arr (.data 1) (.data 0) 0, .glob)] tree.source (.data 0) := by
  have bitFits : Fits table [] (.data 0 []) (.data 0) := .data rfl rfl .nil
  induction tree with
    | bit flag => intro mode; cases flag <;> exact .con rfl rfl .nil rfl .nil
    | call arg ih =>
      intro mode
      exact .app (dom := .data 1) (extra := 0) (.var (zone := .glob) rfl (by decide))
        (.con rfl rfl .nil rfl (.cons (ih true) .nil))
    | branch test yes no testIH yesIH noIH =>
      intro mode
      exact .cases (slot := 0) (testIH mode) rfl rfl bitFits (.cons (yesIH true) (.cons (noIH true) .nil))

theorem Tree.admitted (tree : Tree) : Admits decls [] tree.program (.data 0 []) := by
  have bitFits : Fits table [] (.data 0 []) (.data 0) := .data rfl rfl .nil
  have boxFits : Fits table [] (.data 1 []) (.data 1) := .data rfl rfl .nil
  refine ⟨table, .data 0, layouts_ok, bitFits,
    .bind (ty := .arr (.data 1) (.data 0) 0) (.arr boxFits bitFits) (.lam boxFits ?_) (tree.checked false)⟩
  exact .cases (slot := 1) (.var (zone := .loc) rfl (by decide)) rfl rfl bitFits
    (.cons (.var (zone := .loc) rfl (by decide)) .nil)

theorem Tree.readback (tree : Tree) :
    ∃ expected, encode decls tree.value = some expected ∧ ReadsBack (share tree.term) expected := by
  have inner := tree.view (t := tree.term) (context := tree.code) (site := [.body, .fn])
    (prior := []) rfl rfl rfl rfl rfl
  have root : View tree.term [] 2 (tag tree.result) 0 [] [] :=
    View.bind (body := tree.code) (value := workerCode) rfl inner
  refine ⟨_, ?_, leaf (valid tree.result) root.closed⟩
  unfold value
  rw [encode]
  cases tree.result <;> rfl

theorem Tree.correct (tree : Tree) : Correct decls [] tree.program (.data 0 []) := by
  intro _ actual evaluated fuel code built
  rw [evaluates_unique evaluated tree.evaluates, compile_unique built tree.compiled]
  exact tree.readback

def nested (flag : Bool) : Nat → Tree
  | 0 => .bit flag
  | depth + 1 => .call (nested flag depth)

theorem nestedUses (flag : Bool) (depth : Nat) :
    occurrences 0 (nested flag depth).code = depth ∧ (nested flag depth).result = flag := by
  induction depth with
  | zero => cases flag <;> exact ⟨rfl, rfl⟩
  | succ depth ih =>
    change 1 + (0 + occurrences 0 (nested flag depth).code) = depth + 1 ∧ (nested flag depth).result = flag
    simp [ih.1, ih.2, Nat.add_comm]

end Calls
end LSL.Source.Scott.EvalPrefix
