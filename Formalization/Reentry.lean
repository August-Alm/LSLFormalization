import Formalization.RepeatedCalls

namespace LSL.Source.Scott.EvalPrefix.Calls.Reentry
open Environment Environment.Formation

abbrev useG : Addr := [.fn, .body, .arg]
abbrev actual : Addr := [.arg, .body, .arg]
abbrev driver (arg : Term) := Term.lam .o (.app (.var 0 []) arg)

theorem invoke {t : Term} {context arg site index code prior input output}
    (binding : t.sub [.fn] = some (.lam .o context))
    (worker : t.sub [.arg] = some (driver arg))
    (app : t.sub site = some (.app (.var index []) (.lam .o code)))
    (bound : binder site index = .inr [.fn]) (len : List.length prior = argDepth site)
    (inner : Pass t (.body :: .arg :: site)
      (argument useG [] (under prior input)) (argument useG [] (under prior output))) :
    Pass t site (under prior input) (under prior output) := by
  have fnUse : t.sub (.fn :: site) = some (.var index []) := by
    change (t.sub site).bind _ = _; rw [app]; rfl
  have lambda : t.sub (.arg :: site) = some (.lam .o code) := by
    change (t.sub site).bind _ = _; rw [app]; rfl
  have node : t.sub [.body, .arg] = some (.app (.var 0 []) arg) := by
    change (t.sub [.arg]).bind _ = _; rw [worker]; rfl
  have g : t.sub useG = some (.var 0 []) := by
    change (t.sub [.body, .arg]).bind _ = _; rw [node]; rfl
  have amount : prior.length = argDepth (.fn :: site) - argDepth [.fn] := by simpa [argDepth] using len
  apply Pass.invokeAt binding app bound amount worker
  have lifted : Pass t (.arg :: site) (argument useG [] (under prior (ask 1 input)))
      (argument useG [] (under prior (ask 1 output))) := by
    obtain ⟨hist, run, same⟩ := inner
    refine ⟨hist, .head ?_ (join run (.head rfl .refl)), same⟩
    simp [atPos, pstep, lambda, ask, under, argument]
  obtain ⟨hist, path, same⟩ := Pass.parameterAt (input := ask 1 input) (output := ask 1 output)
    (saved := []) binding fnUse bound amount worker g rfl rfl lifted
  refine ⟨hist, .head ?_ (join path (.head rfl .refl)), same⟩
  simp [pstep, atPos, node, ask, under, argument, useG]

def supplied (site occ : Addr) (prior saved : List Exit) (port : Port) : Port :=
  ⟨port.tape, ⟨occ, saved⟩ :: ⟨.fn :: site, prior⟩ :: port.log, (.fn :: site) :: occ :: port.hist⟩

theorem fetch {t : Term} {context arg site index code prior occ num saved input output}
    (binding : t.sub [.fn] = some (.lam .o context))
    (worker : t.sub [.arg] = some (driver arg))
    (app : t.sub site = some (.app (.var index []) (.lam .o code)))
    (bound : binder site index = .inr [.fn]) (len : List.length prior = argDepth site)
    (use : t.sub occ = some (.var num [])) (hit : binder occ num = .inr (.arg :: site))
    (depth : List.length saved = argDepth occ - argDepth (.arg :: site))
    (value : Pass t actual (supplied site occ prior saved input) (supplied site occ prior saved output)) :
    Pass t occ (under saved (argument useG [] (under prior input)))
      (under saved (argument useG [] (under prior output))) := by
  have fnUse : t.sub (.fn :: site) = some (.var index []) := by
    change (t.sub site).bind _ = _; rw [app]; rfl
  have lambda : t.sub (.arg :: site) = some (.lam .o code) := by
    change (t.sub site).bind _ = _; rw [app]; rfl
  have g : t.sub useG = some (.var 0 []) := by
    change ((t.sub [.arg]).bind (·.child .body)).bind (·.child .fn) = _; rw [worker]; rfl
  have nonempty : site ≠ [] := by intro eq; subst site; cases bound
  have caller : binderOf t (.fn :: site) = some [.fn] := by simp [binderOf, fnUse, binder, bound]
  have param : binderOf t occ = some (.arg :: site) := by simp [binderOf, use, hit]
  have callback : binderOf t useG = some [.arg] := by rw [binderOf, g]; rfl
  have before : PReach t (atPos (.up (.arg :: site))
      (pushed occ saved (argument useG [] (under prior input))))
      (atPos (.down actual) (supplied site occ prior saved input)) := by
    apply stop_reach (n := 5)
    simp [stop, pstep, atPos, under, supplied, argument, pushed, fnUse, worker, binder, bound, ← len,
      popNewest, caller, param, callback, nonempty, Exit.occ, Exit.saved]
  obtain ⟨hist, path, same⟩ := value
  have first : popNewest t [.fn] ((.fn :: site) :: occ :: output.hist) = some (.fn :: site, occ :: output.hist) := by
    simp [popNewest, caller]
  obtain ⟨rest, pop, eq⟩ := same.pop first
  have second : popNewest t (.arg :: site) (occ :: output.hist) = some (occ, output.hist) := by
    simp [popNewest, param]
  obtain ⟨last, take, final⟩ := eq.pop second
  have after : PReach t (atPos (.up actual)
      {supplied site occ prior saved output with hist := hist})
      (atPos (.down (.arg :: site))
        {pushed occ saved (argument useG [] (under prior output)) with hist := useG :: rest}) := by
    apply stop_reach (n := 5)
    change t.sub [.fn, .body, .arg] = _ at g
    change binderOf t [.fn, .body, .arg] = _ at callback
    simp [stop, pstep, atPos, under, supplied, argument, pushed, actual, g, binder, binding, caller, pop,
      popNewest, callback,
      useG, Exit.occ, Exit.saved]
  refine ⟨useG :: last, capturedWith (input := argument useG [] (under prior input))
    (output := {argument useG [] (under prior output) with hist := useG :: last}) use hit lambda depth
    (join before (join path after)) ?_, ?_⟩
  · simp [popNewest, callback, nonempty, take]
  · intro target
    change boundBy t target (useG :: output.hist) = _
    by_cases found : binderOf t useG = some target
    · rw [boundBy_cons_of found, boundBy_cons_of found, final target]
    · rw [boundBy_cons_ne found, boundBy_cons_ne found, final target]

def chain (index : Nat) : Nat → Nat → Term
  | 0, _ => .var index []
  | depth + 1, level => .app (.var level []) (.lam .o (chain index depth (level + 1)))

def term (flag : Bool) (depth index : Nat) :=
  Term.app (.lam .o (chain index (depth + 1) 0)) (driver (constructor 2 (tag flag) 0))

def logs (level : Nat) := List.replicate level (Exit.mk useG [])

private theorem logs_append (first last : Nat) : logs first ++ logs last = logs (first + last) := by
  induction first with
  | zero => simp [logs]
  | succ first ih =>
    rw [Nat.succ_add]
    unfold logs at *
    rw [List.replicate_succ, List.cons_append, ih, List.replicate_succ]

def Available (t : Term) (root : Addr) (level : Nat) :=
  ∀ index, index < level → ∃ site code num,
    t.sub site = some (.app (.var num []) (.lam .o code)) ∧ binder site num = .inr [.fn] ∧
    binder root index = .inr (.arg :: site) ∧ argDepth site + 1 + index = level

private theorem route {t : Term} {context flag index depth level root}
    (binding : t.sub [.fn] = some (.lam .o context))
    (worker : t.sub [.arg] = some (driver (constructor 2 (tag flag) 0)))
    (node : t.sub root = some (chain index depth level)) (bound : binder root level = .inr [.fn])
    (size : argDepth root = level) (ok : Available t root level) (valid : index < level + depth) :
    ∃ head, Solo t head ∧ ∀ tape hist,
      let port : Port := ⟨tape, logs level, List.replicate level useG ++ hist⟩
      let query := inspect (tag flag) (2 - (tag flag + 1)) port
      let reply := answer (tag flag) 0 ⟨head, []⟩ {port with hist := List.replicate level useG ++ head :: hist}
      Pass t root query reply ∧ Pass t root reply query := by
  induction depth generalizing root level with
  | succ depth ih =>
    have child : t.sub (.body :: .arg :: root) = some (chain index depth (level + 1)) := by
      change ((t.sub root).bind (·.child .arg)).bind (·.child .body) = _; rw [node]; rfl
    have next : Available t (.body :: .arg :: root) (level + 1) := by
      intro pos lt
      cases pos with
      | zero => exact ⟨root, _, level, node, bound, rfl, by omega⟩
      | succ pos =>
        obtain ⟨site, code, num, app, fnBound, hit, len⟩ := ok pos (by omega)
        exact ⟨site, code, num, app, fnBound, hit, by omega⟩
    obtain ⟨head, unique, paths⟩ := ih child bound (by simp [argDepth] at size ⊢; omega) next (by omega)
    refine ⟨head, unique, ?_⟩
    intro tape hist
    let query := inspect (tag flag) (2 - (tag flag + 1)) ⟨tape, [], List.replicate level useG ++ hist⟩
    let reply := answer (tag flag) 0 ⟨head, []⟩ ⟨tape, [], List.replicate level useG ++ head :: hist⟩
    have step (first last : Port) := invoke (input := first) (output := last) (prior := logs level)
      (code := chain index depth (level + 1)) binding worker node bound (by simp [logs, size])
    obtain ⟨front, back⟩ := paths tape hist
    simp only [logs, List.replicate_succ, List.cons_append] at front back
    have forward := step query reply (by simpa only [query, reply, argument, under, List.append_nil, logs,
      inspect, answer, ask, request] using front)
    have backward := step reply query (by simpa only [query, reply, argument, under, List.append_nil, logs,
      inspect, answer, ask, request] using back)
    simpa only [query, reply, under, List.append_nil, inspect, answer, ask, request] using And.intro forward backward
  | zero =>
    obtain ⟨site, code, num, app, fnBound, hit, len⟩ := ok index (by omega)
    have argNode : t.sub actual = some (constructor 2 (tag flag) 0) := by
      change ((t.sub [.arg]).bind (·.child .body)).bind (·.child .arg) = _; rw [worker]; rfl
    have lt : tag flag < 2 := by cases flag <;> decide
    obtain ⟨head, unique, paths⟩ := formed (values := []) lt argNode
    refine ⟨head, unique, ?_⟩
    intro tape hist
    let prior := logs (argDepth site)
    let saved := logs index
    let older := List.replicate (level - 1) useG
    let active := (.fn :: site) :: root :: older
    let query := inspect (tag flag) (2 - (tag flag + 1)) ⟨tape, [], older ++ hist⟩
    let reply := answer (tag flag) 0 ⟨head, []⟩ ⟨tape, [], older ++ head :: hist⟩
    obtain ⟨front, back⟩ := paths (supplied site root prior saved ⟨tape, [], older ++ hist⟩) rfl
    have swap := unique.cross active hist
    have step (first last : Port) := fetch (input := first) (output := last) (prior := prior) (saved := saved)
      binding worker app fnBound (by simp [prior, logs]) (num := index) node hit
      (by simp [saved, logs, argDepth] at size len ⊢; omega)
    have forward := step query reply (front.adjust (fun _ => rfl) (fun target => (swap target).symm))
    have backward := step reply query (back.adjust swap (fun _ => rfl))
    have logEq : saved ++ ⟨useG, []⟩ :: prior = logs level := by
      have eq := logs_append index (argDepth site + 1)
      rw [show index + (argDepth site + 1) = level by omega] at eq
      simpa only [saved, prior, logs, List.replicate_succ] using eq
    have histEq : List.replicate level useG = useG :: older := by
      cases level with
      | zero => omega
      | succ lev => exact List.replicate_succ ..
    simpa only [query, reply, under, argument, List.append_nil, logEq, histEq, List.cons_append,
      inspect, answer, ask, request] using And.intro forward backward

open _root_.LSL.Source.Scott.Examples

private abbrev bt := Ty.data 0 []
private abbrev br := Ranked.data 0
private abbrev callback := Ranked.arr br br 0
private abbrev driverRank := Ranked.arr callback br 0

def source (index : Nat) : Nat → Nat → Expr
  | 0, _ => .var index
  | depth + 1, level => .app (.var level) (.lam bt (source index depth (level + 1)))

def applyTo (flag : Bool) := Expr.lam (.arr bt bt) (.app (.var 0) (bit flag))

def program (flag : Bool) (depth index : Nat) :=
  Expr.bind (.arr (.arr bt bt) bt) (applyTo flag) (source index (depth + 1) 0)

theorem admitted (flag : Bool) (depth : Nat) : Admits decls [] (program flag depth 0) bt := by
  have fits : Fits table [] bt br := .data rfl rfl .nil
  have nested (num level : Nat) (mode : Bool) (ctx : Context) (entry : ctx[level]? = some (driverRank, .glob)) :
      Checks ⟨table, [], [], exports table []⟩ mode ctx (source 0 (num + 1) level) br := by
    induction num generalizing level mode ctx with
    | zero => exact .app (dom := callback) (extra := 0) (.var entry (by decide)) (.lam fits (.var (zone := .loc) rfl (by decide)))
    | succ num ih =>
      refine .app (dom := callback) (extra := 0) (.var entry (by decide)) (.lam fits (ih (level + 1) _ _ ?_))
      simp [restrict, entry]
  refine ⟨table, br, layouts_ok, fits, .bind (ty := driverRank) (.arr (.arr fits fits) fits)
    (.lam (.arr fits fits) (.app (dom := br) (extra := 0) (.var (zone := .loc) rfl (by decide)) ?_))
    (nested depth 0 false _ rfl)⟩
  cases flag <;> exact .con rfl rfl .nil rfl .nil

theorem compiled (flag : Bool) (depth index : Nat) :
    compile decls [] (2 * (depth + 1) + 4) none (program flag depth index) = some (term flag depth index) := by
  have aux (num level : Nat) : compile decls [] (2 * num + 3) none (source index num level) =
      some (chain index num level) := by
    induction num generalizing level with
    | zero => rfl
    | succ num ih =>
      rw [show 2 * (num + 1) + 3 = 2 * num + 3 + 2 by omega]
      have lam : compile decls [] (2 * num + 3 + 1) none (.lam bt (source index num (level + 1))) =
          some (.lam .o (chain index num (level + 1))) := by rw [compile.eq_def]; simp [ih]
      have fn : compile decls [] (2 * num + 3 + 1) none (.var level) = some (.var level []) := rfl
      rw [source, compile.eq_def]; simp [lam, fn, chain]
  have worker : compile decls [] (2 * (depth + 1) + 3) none (applyTo flag) =
      some (driver (constructor 2 (tag flag) 0)) := by cases flag <;> rfl
  rw [program, compile.eq_def]; simp [worker, aux, term]

theorem evaluates (flag : Bool) (depth index : Nat) (valid : index ≤ depth) :
    Evaluates [] (program flag depth index) (.con 0 (tag flag) []) := by
  have run (num level : Nat) (env : List Thunk) (entry : env[level]? = some (.delay none (applyTo flag) []))
      (args : ∀ pos, pos < level → ∃ captured, env[pos]? = some (.delay none (bit flag) captured))
      (lt : index < level + num) : force [] (2 * num + 3) (.delay none (source index num level) env) =
        some (.con 0 (tag flag) []) := by
    induction num generalizing level env with
    | zero =>
      obtain ⟨captured, found⟩ := args index (by omega)
      rw [source, force.eq_def]; simp only [found]; cases flag <;> rfl
    | succ num ih =>
      let next := Thunk.delay none (.lam bt (source index num (level + 1))) env
      have fn : force [] (2 * num + 4) (.delay none (.var level) env) =
          some (.fn none (.app (.var 0) (bit flag)) []) := by
        rw [force.eq_def]; simp only [entry]; rfl
      rw [show 2 * (num + 1) + 3 = 2 * num + 4 + 1 by omega, source, force.eq_def]
      simp only [fn]
      refine ih (level + 1) (.delay none (bit flag) [next] :: env) entry ?_ (by omega)
      intro pos small
      cases pos with
      | zero => exact ⟨[next], rfl⟩
      | succ pos => exact args pos (by omega)
  have done : force [] (2 * (depth + 1) + 4) (.delay none (program flag depth index) []) =
      some (.con 0 (tag flag) []) := run (depth + 1) 0 [.delay none (applyTo flag) []] rfl
        (fun pos lt => by omega) (by omega)
  refine ⟨2 * (depth + 1) + 4, ?_⟩
  rw [evaluate, observe.eq_def]; simp [done]

theorem readback (flag : Bool) (depth index : Nat) (valid : index ≤ depth) :
    ∃ expected, encode decls (.con 0 (tag flag) []) = some expected ∧
      ReadsBack (share (term flag depth index)) expected := by
  obtain ⟨head, unique, paths⟩ := route (t := term flag depth index) (context := chain index (depth + 1) 0)
    (root := [.body, .fn]) (level := 0) (index := index) (depth := depth + 1) (flag := flag)
    rfl rfl rfl rfl rfl (fun pos lt => by omega) (by omega)
  have inner : View (term flag depth index) [.body, .fn] 2 (tag flag) 0 [] [] :=
    ⟨head, unique, fun tape hist _ => paths tape hist⟩
  have root : View (term flag depth index) [] 2 (tag flag) 0 [] [] :=
    View.bind (body := chain index (depth + 1) 0) (value := driver (constructor 2 (tag flag) 0)) rfl inner
  have lt : tag flag < 2 := by cases flag <;> decide
  refine ⟨_, ?_, leaf lt root.closed⟩
  rw [encode]; cases flag <;> rfl

theorem correct (flag : Bool) (depth index : Nat) (valid : index ≤ depth) :
    Correct decls [] (program flag depth index) bt := by
  intro _ value evaluated fuel code built
  rw [evaluates_unique evaluated (evaluates flag depth index valid), compile_unique built (compiled flag depth index)]
  exact readback flag depth index valid

theorem uses (depth index level : Nat) (valid : index < level + depth) :
    occurrences level (chain index depth level) = depth := by
  induction depth generalizing level with
  | zero => simp [chain, occurrences, show index ≠ level by omega]
  | succ depth ih => simp [chain, occurrences, ih (level + 1) (by omega), Nat.add_comm]

end LSL.Source.Scott.EvalPrefix.Calls.Reentry
