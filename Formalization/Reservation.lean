import Formalization.Reentry

namespace LSL.Source.Scott.EvalPrefix.Calls.Reservation
open Environment Environment.Formation

def bitCode (flag : Bool) := constructor 2 (tag flag) 0
def arm (flag : Bool) := Term.app (.var 1 []) (bitCode flag)
def driver := Term.lam .o (.lam .o (.app (.app (.var 0 []) (arm true)) (arm false)))
def call (level : Nat) (flag : Bool) (code : Term) :=
  Term.app (.app (.var level []) (.lam .o code)) (bitCode flag)

def branch (flag : Bool) : Addr := if flag then [.arg, .fn, .body, .body, .arg] else [.arg, .body, .body, .arg]
def ticket (flag : Bool) : Addr := .fn :: branch flag
def bodySite (site : Addr) : Addr := .body :: .arg :: .fn :: site

theorem rivals {t : Term} (worker : t.sub [.arg] = some driver) (flag : Bool) :
    binderOf t (ticket flag) = some [.arg] ∧ ticket flag ≠ ticket (!flag) := by
  have node : t.sub (ticket flag) = some (.var 1 []) := by
    cases flag
    · change t.sub ([.fn, .arg, .body, .body] ++ [.arg]) = _
      rw [sub_append, worker]; rfl
    · change t.sub ([.fn, .arg, .fn, .body, .body] ++ [.arg]) = _
      rw [sub_append, worker]; rfl
  rw [binderOf, node]; cases flag <;> exact ⟨rfl, by decide⟩

def emptyAt (site : Addr) (log : List Exit) : PState := ⟨.down site, [], log, []⟩

theorem reserveFrom {t : Term} {site next log more initial active input output before after}
  (entry : PReach t ⟨.down site, [], log, initial⟩ ⟨.down next, [], more, active⟩)
  (valid : Reinstatement.Valid t ⟨.down site, [], log, initial⟩)
  (size : PState.Sized t ⟨.down site, [], log, initial⟩)
    (inner : Pass t next ⟨input, more, active ++ before⟩ ⟨output, more, active ++ after⟩) :
  Pass t site ⟨input, log, initial ++ before⟩ ⟨output, log, initial ++ after⟩ := by
  obtain ⟨hist, path, same⟩ := inner
  obtain ⟨last, back, eq⟩ := Reinstatement.reinstate entry valid size output (older := after) (actual := hist) same
  exact ⟨last, join (Control.reach_frame entry input before) (join path back), eq⟩

theorem reserve {t : Term} {site next log more active input output before after}
    (entry : PReach t (emptyAt site log) ⟨.down next, [], more, active⟩)
    (valid : Reinstatement.Valid t (emptyAt site log)) (size : (emptyAt site log).Sized t)
    (inner : Pass t next ⟨input, more, active ++ before⟩ ⟨output, more, active ++ after⟩) :
    Pass t site ⟨input, log, before⟩ ⟨output, log, after⟩ :=
  reserveFrom (initial := []) (before := before) (after := after) entry valid size inner

def selector (site : Addr) := headOcc (.arg :: site) 2 0
def active (site : Addr) (flag : Bool) := [ticket flag, selector site]
def saved (site : Addr) (flag : Bool) := Exit.mk (ticket flag) [⟨selector site, []⟩]

private theorem nodes {t : Term} {context}
    (binding : t.sub [.fn] = some (.lam .o context)) (worker : t.sub [.arg] = some driver) :
    t = .app (.lam .o context) driver := by
  cases t <;> simp [Term.sub, Term.child] at binding worker
  simp [binding, worker]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem enter {t : Term} {context site level flag code} {log : List Exit}
    (binding : t.sub [.fn] = some (.lam .o context)) (worker : t.sub [.arg] = some driver)
    (node : t.sub site = some (call level flag code)) (bound : binder site level = .inr [.fn])
    (len : log.length = argDepth site) :
    PReach t (emptyAt site log) ⟨.down (bodySite site), [], saved site flag :: log, active site flag⟩ := by
  have eq := nodes binding worker
  subst t
  have nonempty : site ≠ [] := by intro eq; subst site; cases bound
  apply stop_reach (n := if flag then 30 else 32)
  cases flag
  all_goals
    simp [Term.sub, driver, arm, bitCode, tag, constructor, lambdas, Term.child, call] at node
    simp [emptyAt, stop, pstep, binderOf, popNewest, Exit.occ, Exit.saved, Term.sub, node, nonempty,
      driver, arm, bitCode, tag, constructor, lambdas, Term.child, binder, bound, ← len,
      active, saved, ticket, branch, selector, headOcc, hub, link, bodyAt, fnAt, bodySite]

def result (flag : Bool) := headOcc (.arg :: branch flag) 2 0
def questions (flag : Bool) := (inspect (tag flag) (2 - (tag flag + 1)) ⟨[], [], []⟩).tape
def answerTape (flag : Bool) := (answer (tag flag) 0 ⟨result flag, []⟩ ⟨[], [], []⟩).tape

theorem resultSolo {t : Term} (worker : t.sub [.arg] = some driver) (flag : Bool) : Solo t (result flag) := by
  have valid : tag flag < 2 := by cases flag <;> decide
  apply formedSolo (root := .arg :: branch flag) (values := []) valid
  cases flag
  · change t.sub ([.arg, .arg, .body, .body] ++ [.arg]) = _
    rw [sub_append, worker]; rfl
  · change t.sub ([.arg, .arg, .fn, .body, .body] ++ [.arg]) = _
    rw [sub_append, worker]; rfl

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem fetch {t : Term} {context site level flag} {log : List Exit}
    (binding : t.sub [.fn] = some (.lam .o context)) (worker : t.sub [.arg] = some driver)
    (node : t.sub site = some (call level flag (.var 0 []))) (bound : binder site level = .inr [.fn])
    (len : log.length = argDepth site) :
    Pass t (bodySite site) ⟨questions flag, saved site flag :: log, active site flag⟩
      ⟨answerTape flag, saved site flag :: log, active site flag ++ [result flag]⟩ := by
  refine ⟨[ticket flag, result flag, selector site], ?_, ?_⟩
  · have eq := nodes binding worker
    subst t
    apply stop_reach (n := if flag then 15 else 16)
    cases flag <;>
      simp [Term.sub, driver, arm, bitCode, tag, constructor, lambdas, Term.child, call] at node <;>
      simp [atPos, stop, pstep, binderOf, popNewest, Exit.occ, Exit.saved, Term.sub, node,
        driver, arm, bitCode, tag, constructor, lambdas, Term.child, binder, bound, ← len,
        active, saved, ticket, branch, selector, headOcc, hub, link, bodyAt, fnAt, bodySite,
        questions, answerTape, inspect, answer, ask, request, result]
  · intro target
    have swap := ((resultSolo worker flag).swap (selector site) [] target).symm
    change boundBy t target [ticket flag, selector site, result flag] = _
    by_cases hit : binderOf t (ticket flag) = some target
    · rw [boundBy_cons_of hit, boundBy_cons_of hit, swap]
    · rw [boundBy_cons_ne hit, boundBy_cons_ne hit, swap]

theorem push {t : Term} {context site level flag code} {log : List Exit}
    (binding : t.sub [.fn] = some (.lam .o context)) (worker : t.sub [.arg] = some driver)
    (node : t.sub site = some (call level flag code)) (bound : binder site level = .inr [.fn])
    (len : log.length = argDepth site) (tape : List Item) (older : List Addr) :
    PReach t ⟨.down site, tape, log, older⟩
      ⟨.down (bodySite site), tape, saved site flag :: log, active site flag ++ older⟩ ∧
    boundBy t [.arg] (active site flag ++ older) = ticket flag :: boundBy t [.arg] older ∧
    popNewest t [.arg] (active site flag ++ older) = some (ticket flag, selector site :: older) := by
  have distinct : binderOf t (selector site) ≠ some [.arg] := by
    have nonempty : site ≠ [] := by intro eq; subst site; cases bound
    have eq := nodes binding worker
    subst t
    cases flag <;>
      simp [Term.sub, driver, arm, bitCode, tag, constructor, lambdas, Term.child, call] at node <;>
      simp [selector, headOcc, hub, link, bodyAt, fnAt, binderOf, Term.sub, node, driver, arm,
        bitCode, tag, constructor, lambdas, Term.child, binder, nonempty]
  have hit := (rivals worker flag).1
  refine ⟨Control.reach_frame (enter binding worker node bound len) tape older, ?_, ?_⟩
  · change boundBy t [.arg] (ticket flag :: selector site :: older) = _
    rw [boundBy_cons_of hit, boundBy_cons_ne distinct]
  · simp [active, popNewest, hit]

def chain (last : Bool) : List Bool → Nat → Term
  | [], level => call level last (.var 0 [])
  | flag :: rest, level => call level flag (chain last rest (level + 1))

theorem sizes {t : Term} {first last} (run : PReach t first last) :
    first.Sized t → last.Sized t := by
  induction run with
  | refl => exact id
  | head step _ ih => exact fun size => ih (sized_step size step)

private theorem suspend {t : Term} {site log flag}
    (unique : Solo t (result flag)) (older : List Addr)
    (path : Pass t site ⟨questions flag, log, []⟩ ⟨answerTape flag, log, [result flag]⟩) :
    Pass t site ⟨questions flag, log, older⟩ ⟨answerTape flag, log, older ++ [result flag]⟩ := by
  obtain ⟨hist, run, same⟩ := path
  refine ⟨hist ++ older, ?_, ?_⟩
  · simpa only [Route, Control.frame, atPos, List.append_nil, List.nil_append] using Control.reach_frame run [] older
  · intro target
    have cross := unique.cross older [] target
    simp only [List.append_nil] at cross
    change boundBy t target (older ++ [result flag]) = _
    rw [← cross, boundBy_append, boundBy_append, same target]

theorem route {t : Term} {context site level flags last log}
    (binding : t.sub [.fn] = some (.lam .o context)) (worker : t.sub [.arg] = some driver)
    (node : t.sub site = some (chain last flags level)) (bound : binder site level = .inr [.fn])
    (size : (emptyAt site log).Sized t) :
    Pass t site ⟨questions last, log, []⟩ ⟨answerTape last, log, [result last]⟩ := by
  induction flags generalizing site level log with
  | nil =>
    rw [chain] at node
    have entry := enter binding worker node bound (log := log) size.1
    exact reserve entry ⟨_, node⟩ size (by simpa using fetch binding worker node bound (log := log) size.1)
  | cons flag rest ih =>
    rw [chain] at node
    have entry := enter binding worker node bound (log := log) size.1
    have child : t.sub (bodySite site) = some (chain last rest (level + 1)) := by
      change (((t.sub site).bind (·.child .fn)).bind (·.child .arg)).bind (·.child .body) = _
      rw [node]; rfl
    have nextSize := sizes entry size
    have inner := ih (log := saved site flag :: log) child bound nextSize
    apply reserve entry ⟨_, node⟩ size
    simpa using suspend (resultSolo worker last) (active site flag) inner

open _root_.LSL.Source.Scott.Examples

private abbrev bt := Ty.data 0 []
private abbrev br := Ranked.data 0
private abbrev callback := Ranked.arr br br 0
private abbrev driverRank := Ranked.arr callback callback 0

def invoke (level : Nat) (flag : Bool) (code : Expr) :=
  Expr.app (.app (.var level) (.lam bt code)) (bit flag)

def source (last : Bool) : List Bool → Nat → Expr
  | [], level => invoke level last (.var 0)
  | flag :: rest, level => invoke level flag (source last rest (level + 1))

def choose := Expr.lam (.arr bt bt) (.lam bt (.casesOnData (.var 0) bt
  [.app (.var 1) (bit true), .app (.var 1) (bit false)] 0))

def program (flags : List Bool) (last : Bool) :=
  Expr.bind (.arr (.arr bt bt) (.arr bt bt)) choose (source last flags 0)

def term (flags : List Bool) (last : Bool) := Term.app (.lam .o (chain last flags 0)) driver

private theorem descendCalls {t : Term} {context site level flags last} {log : List Exit}
    (binding : t.sub [.fn] = some (.lam .o context)) (worker : t.sub [.arg] = some driver)
    (node : t.sub site = some (chain last flags level)) (bound : binder site level = .inr [.fn])
    (len : log.length = argDepth site) (older : List Addr) :
    ∃ state rest, PReach t ⟨.down site, [.q, .q], log, older⟩ state ∧
      boundBy t [.arg] state.hist = ticket last :: (flags.reverse.map ticket ++ boundBy t [.arg] older) ∧
      popNewest t [.arg] state.hist = some (ticket last, rest) := by
  induction flags generalizing level site log older with
  | nil =>
    rw [chain] at node
    obtain ⟨path, stack, pop⟩ := push binding worker node bound len [.q, .q] older
    exact ⟨_, _, path, stack, pop⟩
  | cons flag rest ih =>
    rw [chain] at node
    obtain ⟨path, stack, _⟩ := push binding worker node bound len [.q, .q] older
    have child : t.sub (bodySite site) = some (chain last rest (level + 1)) := by
      change (((t.sub site).bind (·.child .fn)).bind (·.child .arg)).bind (·.child .body) = _
      rw [node]; rfl
    have next : (saved site flag :: log).length = argDepth (bodySite site) := by
      simp [bodySite, argDepth] at len ⊢; omega
    obtain ⟨state, more, inside, actual, pop⟩ := ih child bound next (active site flag ++ older)
    exact ⟨state, more, join path inside, by simpa [stack] using actual, pop⟩

theorem pending (flags : List Bool) (last : Bool) :
    ∃ state rest, PReach (term flags last) (.first 2) state ∧
      boundBy (term flags last) [.arg] state.hist = ticket last :: flags.reverse.map ticket ∧
      popNewest (term flags last) [.arg] state.hist = some (ticket last, rest) ∧
      boundBy (term flags last) [.arg] rest = flags.reverse.map ticket := by
  obtain ⟨state, rest, path, actual, pop⟩ := descendCalls (t := term flags last) (site := [.body, .fn])
    (context := chain last flags 0) (level := 0) (flags := flags) (last := last) (log := []) rfl rfl rfl rfl rfl []
  have start : PReach (term flags last) (.first 2) ⟨.down [.body, .fn], [.q, .q], [], []⟩ :=
    stop_reach (n := 2) rfl
  have stack : boundBy (term flags last) [.arg] state.hist = ticket last :: flags.reverse.map ticket := by
    simpa [boundBy] using actual
  exact ⟨state, rest, join start path, stack, pop, (List.cons.inj ((pop_view pop).1.symm.trans stack)).2⟩

theorem admitted (flags : List Bool) (last : Bool) : Admits decls [] (program flags last) bt := by
  have fits : Fits table [] bt br := .data rfl rfl .nil
  let scope : Scope := ⟨table, [], [], exports table []⟩
  have literal (flag : Bool) (ctx : Context) : Checks scope true ctx (bit flag) br := by
    cases flag <;> exact .con rfl rfl .nil rfl .nil
  have nested (choices : List Bool) (level : Nat) (mode : Bool) (ctx : Context)
      (entry : ctx[level]? = some (driverRank, .glob)) : Checks scope mode ctx (source last choices level) br := by
    induction choices generalizing level mode ctx with
    | nil =>
      exact .app (dom := br) (extra := 0) (.app (dom := callback) (extra := 0) (.var entry (by decide))
        (.lam fits (.var (zone := .loc) rfl (by decide)))) (literal last _)
    | cons flag rest ih =>
      refine .app (dom := br) (extra := 0) (.app (dom := callback) (extra := 0) (.var entry (by decide))
        (.lam fits (ih (level + 1) _ _ ?_))) (literal flag _)
      simp [restrict, entry]
  refine ⟨table, br, layouts_ok, fits, .bind (ty := driverRank) (.arr (.arr fits fits) (.arr fits fits))
    (.lam (.arr fits fits) (.lam fits ?_)) (nested flags 0 false _ rfl)⟩
  refine .cases (slot := 0) (.var (zone := .loc) rfl (by decide)) rfl rfl fits (.cons ?_ (.cons ?_ .nil))
  · exact .app (dom := br) (extra := 0) (.var (zone := .loc) rfl (by decide)) (literal true _)
  · exact .app (dom := br) (extra := 0) (.var (zone := .loc) rfl (by decide)) (literal false _)

private theorem buildCall {expr code fuel} (level : Nat) (flag : Bool)
    (built : compile decls [] (fuel + 2) none expr = some code) :
    compile decls [] (fuel + 5) none (invoke level flag expr) = some (call level flag code) := by
  have lambda : compile decls [] (fuel + 3) none (.lam bt expr) = some (.lam .o code) := by
    rw [compile.eq_def]; simp [built]
  have use : compile decls [] (fuel + 3) none (.var level) = some (.var level []) := rfl
  have first : compile decls [] (fuel + 4) none (.app (.var level) (.lam bt expr)) =
      some (.app (.var level []) (.lam .o code)) := by rw [compile.eq_def]; simp [lambda, use]
  have second : compile decls [] (fuel + 4) none (bit flag) = some (bitCode flag) := by cases flag <;> rfl
  rw [invoke, compile.eq_def]; simp [first, second, call]

theorem compiled (flags : List Bool) (last : Bool) :
    compile decls [] (3 * flags.length + 6) none (program flags last) = some (term flags last) := by
  have aux (choices : List Bool) (level : Nat) : compile decls [] (3 * choices.length + 5) none
      (source last choices level) = some (chain last choices level) := by
    induction choices generalizing level with
    | nil => exact buildCall (expr := .var 0) (code := .var 0 []) (fuel := 0) level last rfl
    | cons flag rest ih =>
      rw [List.length_cons, show 3 * (rest.length + 1) + 5 = 3 * rest.length + 3 + 5 by omega]
      exact buildCall (fuel := 3 * rest.length + 3) level flag (ih (level + 1))
  have worker : compile decls [] (3 * flags.length + 5) none choose = some driver := rfl
  rw [program, compile.eq_def]; simp [worker, aux, term]

private theorem forceCall {env : List Thunk} {level} (flag : Bool) (expr : Expr) (fuel : Nat)
    (entry : env[level]? = some (.delay none choose [])) :
    ∃ captured, force [] (fuel + 6) (.delay none (invoke level flag expr) env) =
      force [] (fuel + 3) (.delay none expr (.delay none (bit flag) captured :: env)) := by
  have fn : force [] (fuel + 4) (.delay none (.var level) env) =
      some (.fn none (.lam bt (.casesOnData (.var 0) bt
        [.app (.var 1) (bit true), .app (.var 1) (bit false)] 0)) []) := by
    rw [force.eq_def]; simp only [entry]; rfl
  refine ⟨[.delay none (bit flag) env, .delay none (.lam bt expr) env], ?_⟩
  rw [invoke, force.eq_def]
  have part : force [] (fuel + 5) (.delay none (.app (.var level) (.lam bt expr)) env) =
      some (.fn none (.casesOnData (.var 0) bt [.app (.var 1) (bit true), .app (.var 1) (bit false)] 0)
        [.delay none (.lam bt expr) env]) := by
    rw [force.eq_def]; simp only [fn]; rfl
  simp only [part]; cases flag <;> rfl

theorem evaluates (flags : List Bool) (last : Bool) :
    Evaluates [] (program flags last) (.con 0 (tag last) []) := by
  have aux (choices : List Bool) (level : Nat) (env : List Thunk) (entry : env[level]? = some (.delay none choose [])) :
      force [] (3 * choices.length + 6) (.delay none (source last choices level) env) = some (.con 0 (tag last) []) := by
    induction choices generalizing level env with
    | nil =>
      obtain ⟨_, step⟩ := forceCall last (.var 0) 0 entry
      rw [source, List.length_nil, Nat.mul_zero, step]; cases last <;> rfl
    | cons flag rest ih =>
      obtain ⟨captured, step⟩ := forceCall flag (source last rest (level + 1)) (3 * rest.length + 3) entry
      rw [source, List.length_cons, show 3 * (rest.length + 1) + 6 = 3 * rest.length + 3 + 6 by omega, step]
      exact ih (level + 1) (.delay none (bit flag) captured :: env) entry
  have done : force [] (3 * flags.length + 7) (.delay none (program flags last) []) =
      some (.con 0 (tag last) []) := aux flags 0 [.delay none choose []] rfl
  refine ⟨3 * flags.length + 7, ?_⟩
  rw [evaluate, observe.eq_def]; simp [done]

theorem readback (flags : List Bool) (last : Bool) :
    ∃ expected, encode decls (.con 0 (tag last) []) = some expected ∧ ReadsBack (share (term flags last)) expected := by
  have inner := route (t := term flags last) (context := chain last flags 0) (site := [.body, .fn])
    (flags := flags) (last := last) (level := 0) (log := []) rfl rfl rfl rfl ⟨rfl, by simp [emptyAt, PState.live]; exact fun _ => by simp [tapeExits, Exit.trees]⟩
  have valid : tag last < 2 := by cases last <;> decide
  refine ⟨_, ?_, leafOfPass (occ := result last) valid (Pass.bind (value := driver) (body := chain last flags 0) rfl inner)⟩
  rw [encode]; cases last <;> rfl

theorem correct (flags : List Bool) (last : Bool) : Correct decls [] (program flags last) bt := by
  intro _ value evaluated fuel code built
  rw [evaluates_unique evaluated (evaluates flags last), compile_unique built (compiled flags last)]
  exact readback flags last

end LSL.Source.Scott.EvalPrefix.Calls.Reservation
