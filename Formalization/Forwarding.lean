import Formalization.Reservation

namespace LSL.Source.Scott.EvalPrefix.Calls.Forwarding
open Environment Environment.Formation
open Reservation (emptyAt bitCode)

def arm := Term.app (.var 1 []) (.lam .o (.app (.var 3 []) (.var 0 [])))
def driver := Term.lam .o (.lam .o (.lam .o (.app (.app (.var 0 []) arm) arm)))
def call (level : Nat) (flag : Bool) (code value : Term) :=
  Term.app (.app (.app (.var level []) (.lam .o code)) (boxCode value)) (bitCode flag)

def branch (flag : Bool) : Addr :=
  if flag then [.arg, .fn, .body, .body, .body, .arg] else [.arg, .body, .body, .body, .arg]
def useG (flag : Bool) : Addr := .fn :: .body :: .arg :: branch flag
def useD (flag : Bool) : Addr := .fn :: branch flag
def useX (flag : Bool) : Addr := .arg :: .body :: .arg :: branch flag
def cb (site : Addr) : Addr := .arg :: .fn :: .fn :: site
def box (site : Addr) : Addr := .arg :: .fn :: site
def field (site : Addr) : Addr := .arg :: box site
def sel (site : Addr) := headOcc (.arg :: site) 2 0
def top (site : Addr) := headOcc (box site) 1 1
def slotUse (site : Addr) := fieldOcc (box site) 1 1 0
def active (site : Addr) (flag : Bool) := [useG flag, top site, sel site]
def saved (site : Addr) (flag : Bool) := Exit.mk (useG flag) [⟨top site, []⟩, ⟨sel site, []⟩]

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem enter {context site level flag code value} {log : List Exit}
    (node : (Term.app (.lam .o context) driver).sub site = some (call level flag code value))
    (bound : binder site level = .inr [.fn]) (len : log.length = argDepth site) :
    PReach (.app (.lam .o context) driver) (emptyAt site log)
      ⟨.down (.body :: cb site), [], saved site flag :: log, active site flag⟩ := by
  apply stop_reach (n := if flag then 58 else 60)
  cases flag <;>
    simp [Term.sub, driver, arm, bitCode, tag, constructor, lambdas, Term.child, call, boxCode] at node <;>
    simp [emptyAt, stop, pstep, binderOf, popNewest, Exit.occ, Exit.saved, Term.sub, node,
      driver, arm, Term.child, binder, bound, ← len,
      active, saved, useG, branch, sel, top, box, cb, headOcc, hub, link, bodyAt, fnAt]

def loaded (site : Addr) (flag : Bool) (occ : Addr) (prefixLog : List Exit) : List Exit :=
  [⟨slotUse site, [⟨useX flag, [⟨occ, prefixLog⟩]⟩]⟩, ⟨useD flag, [⟨sel site, []⟩]⟩]

def pending (site : Addr) (flag : Bool) (occ : Addr) :=
  [slotUse site, useD flag, useX flag, occ, sel site]

theorem fetch {context site level flag code value occ} {log prefixLog : List Exit}
    (node : (Term.app (.lam .o context) driver).sub site = some (call level flag code value))
    (bound : binder site level = .inr [.fn]) (len : log.length = argDepth site)
    (use : (Term.app (.lam .o context) driver).sub occ = some (.var 0 []))
    (hit : binder occ 0 = .inr (cb site)) (depth : prefixLog.length = argDepth occ - argDepth (cb site)) :
    PReach (.app (.lam .o context) driver)
      ⟨.down occ, [], prefixLog ++ saved site flag :: log, active site flag⟩
      ⟨.down (field site), [], loaded site flag occ prefixLog ++ log, pending site flag occ⟩ := by
  apply stop_reach (n := 20)
  simp [cb] at hit
  simp [cb, ← len] at depth
  cases flag <;>
    simp [Term.sub, driver, arm, bitCode, tag, constructor, lambdas, Term.child, call, boxCode] at node use <;>
    simp [stop, pstep, binderOf, popNewest, Exit.occ, Exit.saved, Term.sub, node, use, hit,
      driver, arm, Term.child, binder, bound, ← len, active, saved, useG, branch, sel, top, box,
      headOcc, hub, link, bodyAt, fnAt, pending, loaded, field, slotUse, fieldOcc, armAt, useD, useX, ← depth]

abbrev graph (context : Term) := Term.app (.lam .o context) driver

theorem clear {context site level flag code value occ}
    (node : (graph context).sub site = some (call level flag code value))
    (bound : binder site level = .inr [.fn])
    (use : (graph context).sub occ = some (.var 0 [])) (hit : binder occ 0 = .inr (cb site)) :
    boundBy (graph context) [.arg] (pending site flag occ) = [] := by
  have nonempty : site ≠ [] := by intro eq; subst site; cases bound
  simp [cb] at hit
  cases flag <;>
    simp [graph, Term.sub, driver, arm, bitCode, tag, constructor, lambdas, Term.child, call, boxCode] at node use <;>
    simp [graph, boundBy, binderOf, Term.sub, node, use, hit, driver, arm, Term.child, binder, nonempty,
      branch, sel, box, headOcc, hub, link, bodyAt, fnAt, pending, slotUse, fieldOcc, armAt, useD, useX]

private theorem commute {t : Term} {first second third fresh}
    (hit : binderOf t first = some [.arg]) (safe : boundBy t [.arg] fresh = [])
    (left : Solo t second) (right : Solo t third) (older : List Addr) :
    SameStacks t ([first, second, third] ++ (fresh ++ older)) (fresh ++ ([first, second, third] ++ older)) := by
  intro target
  have move (occ : Addr) (single : Solo t occ) :
      boundBy t target [occ] ++ boundBy t target fresh = boundBy t target fresh ++ boundBy t target [occ] := by
    have eq := single.cross fresh [] target
    rw [boundBy_append, boundBy_append, boundBy_append] at eq
    simpa [boundBy] using eq
  have firstEq : boundBy t target [first] ++ boundBy t target fresh =
      boundBy t target fresh ++ boundBy t target [first] := by
    by_cases eq : target = [.arg]
    · subst target; simp [safe]
    · simp [boundBy, hit, Ne.symm eq]
  change boundBy t target (([first] ++ [second] ++ [third]) ++ _) =
    boundBy t target (fresh ++ (([first] ++ [second] ++ [third]) ++ older))
  simp only [boundBy_append, ← List.append_assoc]
  rw [List.append_assoc _ _ (boundBy t target fresh), move third right, ← List.append_assoc,
    List.append_assoc _ _ (boundBy t target fresh), move second left, ← List.append_assoc, firstEq]

theorem aligned {context site level flag code value fresh}
    (node : (graph context).sub site = some (call level flag code value))
    (safe : boundBy (graph context) [.arg] fresh = []) (older : List Addr) :
    SameStacks (graph context) (active site flag ++ (fresh ++ older)) (fresh ++ (active site flag ++ older)) := by
  have arg : (graph context).sub (box site) = some (boxCode value) := by
    change (((graph context).sub site).bind (·.child .fn)).bind (·.child .arg) = _; rw [node]; rfl
  have choice : (graph context).sub (.arg :: site) = some (bitCode flag) := by
    change ((graph context).sub site).bind _ = _; rw [node]; rfl
  have valid : tag flag < 2 := by cases flag <;> decide
  exact commute (first := useG flag) (by cases flag <;> rfl) safe
    (formedSolo (count := 1) (tag := 0) (values := [value]) (by decide) arg)
    (formedSolo (values := []) valid choice) older

def Runs (t : Term) (site : Addr) (log : List Exit) (hist : List Addr)
    (input output : List Item) (head : Addr) :=
  Pass t site ⟨input, log, hist⟩ ⟨output, log, hist ++ [head]⟩

def Supplies (t : Term) (root : Addr) (log : List Exit) (older : List Addr)
    (input output : List Item) (head : Addr) :=
  ∀ (extra : List Exit) (fresh : List Addr), extra.length = 2 → boundBy t [.arg] fresh = [] →
    (emptyAt root (extra ++ log)).Sized t → Runs t root (extra ++ log) (fresh ++ older) input output head

theorem transport {context site level flag code value occ log older input output head}
    {extra : List Exit} {fresh : List Addr}
    (node : (graph context).sub site = some (call level flag code value))
    (bound : binder site level = .inr [.fn]) (len : List.length log = argDepth site)
    (use : (graph context).sub occ = some (.var 0 [])) (hit : binder occ 0 = .inr (cb site))
    (depth : extra.length = argDepth occ - argDepth (cb site))
    (safe : boundBy (graph context) [.arg] fresh = [])
    (size : (emptyAt occ (extra ++ saved site flag :: log)).Sized (graph context))
    (source : Supplies (graph context) (field site) log older input output head) :
    Runs (graph context) occ (extra ++ saved site flag :: log) (fresh ++ (active site flag ++ older))
      input output head := by
  have entry := fetch node bound len use hit depth
  have next := Reservation.sizes entry size
  have clean : boundBy (graph context) [.arg] (pending site flag occ ++ fresh) = [] := by
    rw [boundBy_append, clear node bound use hit, safe]; rfl
  have inner := source (loaded site flag occ extra) (pending site flag occ ++ fresh) rfl clean next
  have path := Reservation.reserveFrom (before := fresh ++ older) (after := fresh ++ (older ++ [head]))
    (input := input) (output := output) entry ⟨_, use⟩ size (by simpa only [Runs, List.append_assoc] using inner)
  have start := aligned node safe older
  have finish := aligned node safe (older ++ [head])
  simpa only [Runs, List.append_assoc] using path.adjust start (fun target => (finish target).symm)

def chain (last : Bool) : List Bool → Nat → Term → Term
  | [], level, value => call level last (.var 0 []) value
  | flag :: flags, level, value => call level flag (chain last flags (level + 1) (.var 0 [])) value

theorem route {context site level flags last value log older input output head}
    (node : (graph context).sub site = some (chain last flags level value))
    (bound : binder site level = .inr [.fn]) (size : (emptyAt site log).Sized (graph context))
    (source : Supplies (graph context) (field site) log older input output head) :
    Runs (graph context) site log older input output head := by
  induction flags generalizing site level value log older with
  | nil | cons flag flags ih =>
    rw [chain] at node
    have len : log.length = argDepth site := size.1
    have entry := enter node bound len
    have next := Reservation.sizes entry size
    unfold Runs
    apply Reservation.reserve entry ⟨_, node⟩ size
    rw [← List.append_assoc]
    first
    | have use : (graph context).sub (.body :: cb site) = some (.var 0 []) := by
        change ((graph context).sub ([.body, .arg, .fn, .fn] ++ site)) = _
        rw [sub_append, node]; rfl
      exact transport (extra := []) (fresh := []) node bound len use rfl (by simp [argDepth]) rfl next source
    | have child : (graph context).sub (.body :: cb site) = some (chain last flags (level + 1) (.var 0 [])) := by
        change ((graph context).sub ([.body, .arg, .fn, .fn] ++ site)) = _
        rw [sub_append, node]; rfl
      apply ih child bound next
      intro extra fresh two safe sized
      have use : (graph context).sub (field (.body :: cb site)) = some (.var 0 []) := by
        change ((graph context).sub ([.arg, .arg, .fn] ++ (.body :: cb site))) = _
        rw [sub_append, child]; cases flags <;> rfl
      exact transport node bound len use rfl (by simp [field, box, argDepth, two]; omega) safe sized source

def term (flags : List Bool) (last : Bool) (value : Term) := graph (chain last flags 0 value)

theorem liftLeaf {flags last value count index} (valid : index < count)
    (payload : Observes (term flags last value) (field [.body, .fn]) count index 0) :
    ReadsBack (share (term flags last value)) (Tm.lams count (Tm.apps (.var (count - 1 - index)) [])) := by
  obtain ⟨head, unique, paths⟩ := payload
  apply leafOfPass (occ := head) valid
  apply Pass.bind (body := chain last flags 0 value) (value := driver) rfl
  refine route (context := chain last flags 0 value) (flags := flags) (last := last) (level := 0)
    (value := value) (log := []) (older := []) (head := head) rfl rfl ⟨rfl, ?_⟩ ?_
  · simp [emptyAt, PState.live, tapeExits, Exit.trees]
  · intro extra fresh _ _ sized
    have path := (paths ⟨[], extra ++ [], fresh ++ []⟩ sized.1).1
    have swap := unique.cross fresh []
    simp only [List.append_nil] at path swap ⊢
    exact path.adjust (fun _ => rfl) (fun target => (swap target).symm)

theorem readback (flags : List Bool) (last payload : Bool) :
    ReadsBack (share (term flags last (bitCode payload)))
      (Tm.lams 2 (Tm.apps (.var (2 - 1 - tag payload)) [])) := by
  have valid : tag payload < 2 := by cases payload <;> decide
  apply liftLeaf valid
  apply formed (values := []) valid
  cases flags <;> rfl

theorem original : ReadsBack (share Callback.plain) (.lam (.lam (.var 1))) := by
  exact readback [true] false true

open _root_.LSL.Source.Scott.Examples

private abbrev bt := Ty.data 0 []
private abbrev boxTy := Ty.data 1 []
private abbrev br := Ranked.data 0
private abbrev fnR := Ranked.arr br br 0
private abbrev workerR := Ranked.arr fnR (.arr (.data 1) fnR 0) 0
private abbrev scope : Scope := ⟨table, [], [], exports table []⟩

def worker := Expr.lam (.arr bt bt) (.lam boxTy (.lam bt
  (.casesOnData (.var 0) bt [Callback.branch, Callback.branch] 0)))

def invoke (level : Nat) (flag : Bool) (code value : Expr) :=
  Callback.call level (.lam bt code) (.con 1 [] 0 [value]) flag

def source (last : Bool) : List Bool → Nat → Expr → Expr
  | [], level, value => invoke level last (.var 0) value
  | flag :: rest, level, value => invoke level flag (source last rest (level + 1) (.var 0)) value

def program (flags : List Bool) (last payload : Bool) :=
  Expr.bind (.arr (.arr bt bt) (.arr boxTy (.arr bt bt))) worker (source last flags 0 (bit payload))

theorem admitted (flags : List Bool) (last payload : Bool) : Admits decls [] (program flags last payload) bt := by
  have fits : Fits table [] bt br := .data rfl rfl .nil
  have boxFits : Fits table [] boxTy (.data 1) := .data rfl rfl .nil
  have fnFits : Fits table [] (.arr bt bt) fnR := .arr fits fits
  have literal (flag : Bool) (ctx : Context) : Checks scope true ctx (bit flag) br := by
    cases flag <;> exact .con rfl rfl .nil rfl .nil
  have branchOK : Checks scope true [(br, .loc), (.data 1, .loc), (fnR, .loc)] Callback.branch br := by
    refine .cases (slot := 1) (.var (zone := .loc) rfl (by decide)) rfl rfl fits (.cons ?_ .nil)
    exact .app (dom := br) (extra := 0) (.var (zone := .loc) rfl (by decide)) (.var (zone := .loc) rfl (by decide))
  have calls (choices : List Bool) (level : Nat) (value : Expr) (mode : Bool) (ctx : Context)
      (entry : ctx[level]? = some (workerR, .glob))
      (fieldOK : Checks scope true (restrict table br (restrict table (.data 1) ctx)) value br) :
      Checks scope mode ctx (source last choices level value) br := by
    induction choices generalizing level value mode ctx with
    | nil | cons flag rest ih =>
      rw [source]
      refine .app (dom := br) (extra := 0) (.app (dom := .data 1) (extra := 0)
        (.app (dom := fnR) (extra := 0) (.var entry (by decide)) (.lam fits ?_))
        (.con rfl rfl .nil rfl (.cons fieldOK .nil))) (literal _ _)
      first
      | exact .var (zone := .loc) rfl (by decide)
      | exact ih (level + 1) _ true _ (by simp [restrict, entry]) (.var (zone := .loc) rfl (by decide))
  exact ⟨table, br, layouts_ok, fits, .bind (ty := workerR) (.arr fnFits (.arr boxFits fnFits))
    (.lam fnFits (.lam boxFits (.lam fits (.cases (slot := 0) (.var (zone := .loc) rfl (by decide))
      rfl rfl fits (.cons branchOK (.cons branchOK .nil)))))) (calls flags 0 _ false _ rfl (literal payload _))⟩

private theorem buildCall {fuel expr code value arg} (level : Nat) (flag : Bool)
    (built : compile decls [] (fuel + 4) none expr = some code)
    (child : compile decls [] (fuel + 5) none value = some arg) :
    compile decls [] (fuel + 8) none (invoke level flag expr value) = some (call level flag code arg) := by
  have lam : compile decls [] (fuel + 5) none (.lam bt expr) = some (.lam .o code) := by
    rw [compile.eq_def]; simp [built]
  have use : compile decls [] (fuel + 5) none (.var level) = some (.var level []) := rfl
  have first : compile decls [] (fuel + 6) none (.app (.var level) (.lam bt expr)) =
      some (.app (.var level []) (.lam .o code)) := by rw [compile.eq_def]; simp [lam, use]
  have boxed : compile decls [] (fuel + 6) none (.con 1 [] 0 [value]) = some (boxCode arg) := by
    rw [compile.eq_def]; unfold decls at child ⊢; simp [guard, List.mapM_cons, child, boxCode]
  have second : compile decls [] (fuel + 7) none (.app (.app (.var level) (.lam bt expr)) (.con 1 [] 0 [value])) =
      some (.app (.app (.var level []) (.lam .o code)) (boxCode arg)) := by rw [compile.eq_def]; simp [first, boxed]
  have choice : compile decls [] (fuel + 7) none (bit flag) = some (bitCode flag) := by cases flag <;> rfl
  rw [invoke, Callback.call, compile.eq_def]; simp [second, choice, call]

theorem compiled (flags : List Bool) (last payload : Bool) :
    compile decls [] (4 * flags.length + 9) none (program flags last payload) = some (term flags last (bitCode payload)) := by
  have aux (choices : List Bool) (level : Nat) (value : Expr) (arg : Term)
      (child : compile decls [] (4 * choices.length + 5) none value = some arg) :
      compile decls [] (4 * choices.length + 8) none (source last choices level value) =
        some (chain last choices level arg) := by
    induction choices generalizing level value arg with
    | nil => exact buildCall (fuel := 0) (expr := .var 0) (code := .var 0 []) level last rfl child
    | cons flag rest ih =>
      rw [List.length_cons, show 4 * (rest.length + 1) = 4 * rest.length + 4 by omega] at child ⊢
      exact buildCall (fuel := 4 * rest.length + 4) level flag (ih (level + 1) (.var 0) (.var 0 []) rfl) child
  have fn : compile decls [] (4 * flags.length + 8) none worker = some driver := rfl
  have body := aux flags 0 (bit payload) (bitCode payload) (by cases payload <;> rfl)
  rw [program, compile.eq_def]; simp [body, fn, term, graph]

private def capture (flag : Bool) (expr value : Expr) (env : List Thunk) : Thunk :=
  .delay none (.var 0) [.delay none value env, .delay none (bit flag) env,
    .delay none (.con 1 [] 0 [value]) env, .delay none (.lam bt expr) env]

private theorem forceCall {env : List Thunk} {level} (flag : Bool) (expr value : Expr) (fuel : Nat)
    (entry : env[level]? = some (.delay none worker [])) :
    force [] (fuel + 9) (.delay none (invoke level flag expr value) env) =
      force [] (fuel + 5) (.delay none expr (capture flag expr value env :: env)) := by
  have fn : force [] (fuel + 6) (.delay none (.var level) env) =
      some (.fn none (.lam boxTy (.lam bt (.casesOnData (.var 0) bt [Callback.branch, Callback.branch] 0))) []) := by
    rw [force.eq_def]; simp only [entry]; rfl
  have first : force [] (fuel + 7) (.delay none (.app (.var level) (.lam bt expr)) env) =
      some (.fn none (.lam bt (.casesOnData (.var 0) bt [Callback.branch, Callback.branch] 0))
        [.delay none (.lam bt expr) env]) := by rw [force.eq_def]; simp only [fn]; rfl
  have second : force [] (fuel + 8) (.delay none (.app (.app (.var level) (.lam bt expr)) (.con 1 [] 0 [value])) env) =
      some (.fn none (.casesOnData (.var 0) bt [Callback.branch, Callback.branch] 0)
        [.delay none (.con 1 [] 0 [value]) env, .delay none (.lam bt expr) env]) := by
    rw [force.eq_def]; simp only [first]; rfl
  rw [invoke, Callback.call, force.eq_def]; simp only [second]; cases flag <;> rfl

theorem evaluates (flags : List Bool) (last payload : Bool) :
    Evaluates [] (program flags last payload) (.con 0 (tag payload) []) := by
  have aux (choices : List Bool) (level : Nat) (env : List Thunk) (value : Expr) (fuel : Nat)
      (entry : env[level]? = some (.delay none worker [])) :
      force [] (fuel + 6 * choices.length + 9) (.delay none (source last choices level value) env) =
        force [] (fuel + 3) (.delay none value env) := by
    induction choices generalizing level env value fuel with
    | nil =>
      rw [source, List.length_nil, Nat.mul_zero, Nat.add_zero, forceCall last _ _ fuel entry]; rfl
    | cons flag rest ih =>
      let body := source last rest (level + 1) (.var 0)
      rw [source, List.length_cons, forceCall flag _ _ _ entry,
        show fuel + 6 * (rest.length + 1) + 5 = fuel + 2 + 6 * rest.length + 9 by omega,
        ih (level + 1) (capture flag body value env :: env) (.var 0) (fuel + 2) entry]
      rfl
  have done : force [] (6 * flags.length + 10) (.delay none (program flags last payload) []) =
      some (.con 0 (tag payload) []) := by
    have eq := aux flags 0 [.delay none worker []] (bit payload) 0 rfl
    rw [Nat.zero_add] at eq
    exact eq.trans (by cases payload <;> rfl)
  refine ⟨6 * flags.length + 10, ?_⟩
  rw [evaluate, observe.eq_def]; simp [done]

theorem correct (flags : List Bool) (last payload : Bool) : Correct decls [] (program flags last payload) bt := by
  intro _ value evaluated fuel code built
  rw [evaluates_unique evaluated (evaluates flags last payload), compile_unique built (compiled flags last payload)]
  refine ⟨_, ?_, readback flags last payload⟩
  rw [encode]; cases payload <;> rfl

theorem originalCorrect : Correct decls [] Callback.program bt := correct [true] false true

end LSL.Source.Scott.EvalPrefix.Calls.Forwarding
