import Formalization.EvalReadback

namespace LSL.Source.Scott.EvalPrefix

open Environment Environment.Formation

def View (t : Term) (addr : Addr) (count tag size : Nat) (log : List Exit) (required : List Addr) :=
  ∃ head, Solo t head ∧ ∀ (tape : List Item) (hist : List Addr), required <:+ hist →
    let port : Port := ⟨tape, log, hist⟩
    let query := inspect tag (count - (tag + 1)) port
    let reply := answer tag size ⟨head, []⟩ (mark head port)
    Pass t addr query reply ∧ Pass t addr reply query

theorem Observes.view {t root count tag size log required} (route : Observes t root count tag size)
    (len : List.length log = argDepth root) : View t root count tag size log required := by
  obtain ⟨head, unique, paths⟩ := route
  exact ⟨head, unique, fun tape hist _ => paths ⟨tape, log, hist⟩ len⟩

theorem View.closed {t count tag size} (view : View t [] count tag size [] []) : Observes t [] count tag size := by
  obtain ⟨head, unique, paths⟩ := view
  refine ⟨head, unique, ?_⟩
  rintro ⟨tape, log, hist⟩ len
  have eq : log = [] := List.eq_nil_of_length_eq_zero len
  subst log
  exact paths tape hist ⟨hist, List.append_nil _⟩

theorem View.weaken {t addr count tag size log base required} (view : View t addr count tag size log base)
    (suffix : base <:+ required) : View t addr count tag size log required := by
  obtain ⟨head, unique, paths⟩ := view
  exact ⟨head, unique, fun tape hist sub => paths tape hist (suffix.trans sub)⟩

theorem View.bind {t : Term} {root value body count tag size log required}
    (node : t.sub root = some (.app (.lam .o body) value))
    (inner : View t (.body :: .fn :: root) count tag size log required) : View t root count tag size log required := by
  obtain ⟨head, unique, paths⟩ := inner
  refine ⟨head, unique, fun tape hist sub => ?_⟩
  have pair := paths tape hist sub
  exact ⟨.bind node pair.1, .bind node pair.2⟩

theorem View.capture {t : Term} {call occ index body count tag size saved log required}
    (use : t.sub occ = some (.var index [])) (bound : binder occ index = .inr (.fn :: call))
    (lam : t.sub (.fn :: call) = some (.lam .o body))
    (amount : List.length saved = argDepth occ - argDepth (.fn :: call))
    (arg : View t (.arg :: call) count tag size (⟨occ, saved⟩ :: log) required) :
    View t occ count tag size (saved ++ log) required := by
  obtain ⟨head, unique, paths⟩ := arg
  refine ⟨head, unique, fun tape hist sub => ?_⟩
  let base : Port := ⟨tape, log, hist⟩
  let query := inspect tag (count - (tag + 1)) base
  let reply := answer tag size ⟨head, []⟩ (mark head base)
  obtain ⟨front, back⟩ := paths tape (occ :: hist) (sub.trans (List.suffix_cons _ _))
  have swap := unique.swap occ hist
  have left : Pass t (.arg :: call) (argument occ saved query) (argument occ saved reply) :=
    front.adjust (fun _ => rfl) (fun target => (swap target).symm)
  have right : Pass t (.arg :: call) (argument occ saved reply) (argument occ saved query) :=
    back.adjust swap (fun _ => rfl)
  exact ⟨Pass.capture use bound lam amount left, Pass.capture use bound lam amount right⟩

private theorem pushSame {t left right} (occ) (eq : SameStacks t left right) :
    SameStacks t (occ :: left) (occ :: right) := by
  intro target
  by_cases hit : binderOf t occ = some target
  · rw [boundBy_cons_of hit, boundBy_cons_of hit, eq target]
  · rw [boundBy_cons_ne hit, boundBy_cons_ne hit, eq target]

def Reserve (t : Term) (carry required older : List Addr) :=
  ∀ hist, required <:+ hist → ∃ rest, older <:+ rest ∧ SameStacks t (carry ++ rest) hist

theorem Reserve.empty {t required} : Reserve t [] required required :=
  fun hist suffix => ⟨hist, suffix, fun _ => rfl⟩

theorem Reserve.caller {t occ older} (single : Solo t occ) : Reserve t [occ] (occ :: older) older := by
  rintro _ ⟨extra, rfl⟩
  exact ⟨extra ++ older, ⟨extra, rfl⟩, single.cross extra older⟩

theorem Reserve.under {t carry required older} (available : Reserve t carry required older) (ticket : Addr) :
    Reserve t carry (ticket :: required) older :=
  fun hist suffix => available hist ((List.suffix_cons _ _).trans suffix)

theorem View.parameter {t : Term} {call arg param index body saved log required count tag size}
    (fnNode : t.sub (.fn :: call) = some (.lam .o (.app (.var 0 []) arg)))
    (lambda : t.sub (.arg :: call) = some (.lam .o body))
    (use : t.sub param = some (.var index [])) (bound : binder param index = .inr (.arg :: call))
    (depth : List.length saved = argDepth param - argDepth (.arg :: call))
    (single : Solo t (Returns.useAt call))
    (value : View t (.arg :: .body :: .fn :: call) count tag size (⟨param, saved⟩ :: log) required) :
    View t param count tag size (saved ++ ⟨Returns.useAt call, []⟩ :: log) (Returns.useAt call :: required) := by
  obtain ⟨head, unique, paths⟩ := value
  refine ⟨head, unique, ?_⟩
  intro tape initial suffix
  obtain ⟨hist, sub, start⟩ := Reserve.caller single initial suffix
  let base : Port := ⟨tape, log, hist⟩
  let query := inspect tag (count - (tag + 1)) base
  let reply := answer tag size ⟨head, []⟩ (mark head base)
  obtain ⟨front, back⟩ := paths tape (param :: hist) (sub.trans (List.suffix_cons _ _))
  have swap := unique.swap param hist
  have enter := Pass.parameter (input := query) (output := reply) fnNode lambda use bound depth
    (front.adjust (fun _ => rfl) (fun target => (swap target).symm))
  have leave := Pass.parameter (input := reply) (output := query) fnNode lambda use bound depth
    (back.adjust swap (fun _ => rfl))
  have finish : SameStacks t (Returns.useAt call :: head :: hist) (head :: initial) :=
    fun target => (single.swap head hist target).trans (pushSame head start target)
  exact ⟨enter.adjust start (fun target => (finish target).symm),
    leave.adjust finish (fun target => (start target).symm)⟩

theorem View.invoke {t : Term} {call arg body count tag size log required}
  (fnNode : t.sub (.fn :: call) = some (.lam .o (.app (.var 0 []) arg)))
  (lam : t.sub (.arg :: call) = some (.lam .o body))
    (single : Solo t (Returns.useAt call))
    (inner : View t (.body :: .arg :: call) count tag size (⟨Returns.useAt call, []⟩ :: log)
      (Returns.useAt call :: required)) : View t (.body :: .fn :: call) count tag size log required := by
  obtain ⟨head, unique, paths⟩ := inner
  refine ⟨head, unique, ?_⟩
  rintro tape _ ⟨extra, rfl⟩
  let hist := extra ++ required
  let base : Port := ⟨tape, log, hist⟩
  let query := inspect tag (count - (tag + 1)) base
  let reply := answer tag size ⟨head, []⟩ (mark head base)
  obtain ⟨front, back⟩ := paths tape (extra ++ Returns.useAt call :: required) ⟨extra, rfl⟩
  have start : SameStacks t (Returns.useAt call :: hist) (extra ++ Returns.useAt call :: required) :=
    single.cross extra required
  have finish : SameStacks t (Returns.useAt call :: head :: hist) (head :: (extra ++ Returns.useAt call :: required)) :=
    fun target => (single.swap head hist target).trans (pushSame head start target)
  exact ⟨Pass.invoke (input := query) (output := reply) fnNode lam (front.adjust (fun target => (start target).symm) finish),
    Pass.invoke (input := reply) (output := query) fnNode lam (back.adjust (fun target => (finish target).symm) start)⟩

theorem View.linkedField {t : Term} {call count size occ saved varIndex rest log required}
    {earlier before after : List Term} {value : Term} {outCount outTag outSize}
  {root test sourceLog pending carry older}
    (valid : earlier.length < count) (eq : size = before.length + 1 + after.length)
    (node : t.sub call = some (.app (earlier.foldl Term.app test) (lambdas before.length (.lam .o rest))))
    (link : Portal t (selector call earlier.length) root
      ((before ++ value :: after).foldl Term.app (constructor count earlier.length size))
      (.arg :: call) log sourceLog pending carry)
    (available : Reserve t carry required older)
    (distinct : handler root earlier.length size ≠ bodyAt before.length (.arg :: call))
    (use : t.sub occ = some (.var varIndex []))
    (bound : binder occ varIndex = .inr (bodyAt before.length (.arg :: call)))
    (depth : List.length saved = argDepth occ - argDepth (bodyAt before.length (.arg :: call)))
    (unique : Solo t (headOcc root count size))
    (arg : View t (armAt root after.length) outCount outTag outSize
             (⟨fieldOcc root count size after.length, [⟨occ, saved⟩]⟩ :: sourceLog) older) :
    View t occ outCount outTag outSize (saved ++ token root count size :: log)
      (headOcc root count size :: required) := by
  let ticket := headOcc root count size
  let slotUse := fieldOcc root count size after.length
  obtain ⟨head, single, paths⟩ := arg
  refine ⟨head, single, ?_⟩
  rintro tape _ ⟨extra, rfl⟩
  obtain ⟨hist, suffix, aligned⟩ := available (extra ++ required) ⟨extra, rfl⟩
  let base : Port := ⟨tape, log, hist⟩
  let query := inspect outTag (outCount - (outTag + 1)) base
  let reply := answer outTag outSize ⟨head, []⟩ (mark head base)
  let load := fun (port : Port) => child root count size after.length ⟨occ, saved⟩
    (mark occ {port with log := sourceLog, hist := pending ++ port.hist})
  obtain ⟨front, back⟩ := paths tape (slotUse :: occ :: (pending ++ hist))
    (suffix.trans ⟨slotUse :: occ :: pending, by simp⟩)
  have swap : SameStacks t (head :: slotUse :: occ :: (pending ++ hist)) (slotUse :: occ :: (pending ++ head :: hist)) :=
    single.cross (slotUse :: occ :: pending) hist
  have left : Pass t (armAt root after.length) (load query) (load reply) :=
    front.adjust (fun _ => rfl) (fun target => (swap target).symm)
  have right : Pass t (armAt root after.length) (load reply) (load query) :=
    back.adjust swap (fun _ => rfl)
  have enter := Pass.linkedField (input := query) (output := reply) valid eq node link distinct unique use bound depth left
  have leave := Pass.linkedField (input := reply) (output := query) valid eq node link distinct unique use bound depth right
  have start : SameStacks t (ticket :: (carry ++ hist)) (extra ++ ticket :: required) :=
    fun target => (pushSame ticket aligned target).trans (unique.cross extra required target)
  have finish : SameStacks t (ticket :: (carry ++ head :: hist)) (head :: (extra ++ ticket :: required)) :=
    fun target => (single.cross (ticket :: carry) hist target).symm.trans (pushSame head start target)
  exact ⟨enter.adjust start (fun target => (finish target).symm),
    leave.adjust finish (fun target => (start target).symm)⟩

theorem View.patternField {t : Term} {call count size occ saved varIndex rest log required}
    {earlier before after : List Term} {value : Term} {outCount outTag outSize}
    (valid : earlier.length < count) (eq : size = before.length + 1 + after.length)
    (node : t.sub call = some (.app (earlier.foldl Term.app
      ((before ++ value :: after).foldl Term.app (constructor count earlier.length size)))
      (lambdas before.length (.lam .o rest))))
    (use : t.sub occ = some (.var varIndex []))
    (bound : binder occ varIndex = .inr (bodyAt before.length (.arg :: call)))
    (depth : List.length saved = argDepth occ - argDepth (bodyAt before.length (.arg :: call)))
    (unique : Solo t (headOcc (selector call earlier.length) count size))
    (arg : let root := selector call earlier.length
           View t (armAt root after.length) outCount outTag outSize
             (⟨fieldOcc root count size after.length, [⟨occ, saved⟩]⟩ :: log) required) :
    let root := selector call earlier.length
    View t occ outCount outTag outSize (saved ++ token root count size :: log)
      (headOcc root count size :: required) := by
  have prev : t.sub (.fn :: call) = some (earlier.foldl Term.app
      ((before ++ value :: after).foldl Term.app (constructor count earlier.length size))) := by
    change (t.sub call).bind _ = _; rw [node]; rfl
  exact View.linkedField valid eq node (FieldLink.direct (Environment.descend prev ⟨[], [], []⟩).1) .empty
    (separate call earlier.length size before.length after.length).1 use bound depth unique arg

theorem Pass.arms {t : Term} {root test before body after ticket input output entered leaving arity}
    (node : t.sub root = some (List.foldl Term.app test (before ++ lambdas arity body :: after)))
    (forward : Pass t (testAt root before.length after.length)
      (inspect before.length after.length input) (answer before.length arity ticket entered))
    (branch : Pass t (bodyAt arity (armAt root after.length)) (armEnv ticket entered) (armEnv ticket leaving))
    (backward : Pass t (testAt root before.length after.length)
      (answer before.length arity ticket leaving) (inspect before.length after.length output)) :
    Pass t root input output := by
  obtain ⟨first, front, same⟩ := forward
  obtain ⟨mid, middle, eq⟩ := branch.adjust (left := first) (right := leaving.hist) same (fun _ => rfl)
  obtain ⟨last, back, final⟩ := backward.adjust (left := mid) (right := output.hist) eq (fun _ => rfl)
  exact ⟨last, selectedBody (input := input) (output := {output with hist := last})
    (entered := {entered with hist := first}) (leaving := {leaving with hist := mid})
    (token := ticket) node front middle back, final⟩

def Dispatch (t : Term) (addr : Addr) (first last arity : Nat) (log : List Exit)
    (required : List Addr) (ticket : Addr) :=
  ∀ (tape : List Item) (hist : List Addr), required <:+ hist →
    let port : Port := ⟨tape, log, hist⟩
    let query := inspect first last port
    let reply := answer first arity ⟨ticket, []⟩ (mark ticket port)
    Pass t addr query reply ∧ Pass t addr reply query

theorem View.select {t : Term} {root test before body after arity count tag size log required ticket}
    (node : t.sub root = some (List.foldl Term.app test (before ++ lambdas arity body :: after)))
    (unique : Solo t ticket)
    (dispatch : Dispatch t (testAt root before.length after.length) before.length after.length arity log required ticket)
    (branch : View t (bodyAt arity (armAt root after.length)) count tag size
      (⟨ticket, []⟩ :: log) (ticket :: required)) : View t root count tag size log required := by
  obtain ⟨head, single, paths⟩ := branch
  refine ⟨head, single, ?_⟩
  rintro tape _ ⟨extra, rfl⟩
  let hist := extra ++ required
  let port : Port := ⟨tape, log, hist⟩
  let query := inspect tag (count - (tag + 1)) port
  let reply := answer tag size ⟨head, []⟩ (mark head port)
  let wrap := fun base => armEnv ⟨ticket, []⟩ (mark ticket base)
  have entered := dispatch query.tape hist ⟨extra, rfl⟩
  have leaving := dispatch reply.tape (head :: hist) ⟨head :: extra, rfl⟩
  obtain ⟨front, back⟩ := paths tape (extra ++ ticket :: required) ⟨extra, rfl⟩
  have start : SameStacks t (ticket :: hist) (extra ++ ticket :: required) := unique.cross extra required
  have finish : SameStacks t (ticket :: head :: hist) (head :: (extra ++ ticket :: required)) :=
    fun target => (unique.swap head hist target).trans (pushSame head start target)
  have left : Pass t (bodyAt arity (armAt root after.length)) (wrap query) (wrap reply) :=
    front.adjust (fun target => (start target).symm) finish
  have right : Pass t (bodyAt arity (armAt root after.length)) (wrap reply) (wrap query) :=
    back.adjust (fun target => (finish target).symm) start
  exact ⟨Pass.arms (input := query) (output := reply) node entered.1 left leaving.2,
    Pass.arms (input := reply) (output := query) node leaving.1 right entered.2⟩

namespace Fields

def ResultAt (decls : List DataDecl) (t : Term) (root : Addr) (log : List Exit) (required : List Addr)
    (family tag size : Nat) :=
  ∃ decl types, decls[family]? = some decl ∧ decl.constructors[tag]? = some types ∧
    types.length = size ∧ View t root decl.constructors.length tag size log required

def Env (decls : List DataDecl) (library : List Group) (t : Term) (root : Addr) (log : List Exit)
    (required : List Addr) (limit : Nat) (env : List Thunk) :=
  ∀ index thunk, env[index]? = some thunk → ∃ target, binder root index = .inr target ∧
    ∀ occ varIndex saved, t.sub occ = some (.var varIndex []) → binder occ varIndex = .inr target →
      List.length saved + argDepth root = argDepth occ →
      ∀ fuel < limit, ∀ family tag fields, force library fuel thunk = some (.con family tag fields) →
        ResultAt decls t occ (saved ++ log) required family tag fields.length

theorem Env.move {decls library t root log required limit env next smaller}
    (ok : Env decls library t root log required limit env) (le : smaller ≤ limit)
    (same : ∀ index, binder next index = binder root index) (depth : argDepth next = argDepth root) :
    Env decls library t next log required smaller env := by
  intro index thunk lookup
  obtain ⟨target, bound, supply⟩ := ok index thunk lookup
  exact ⟨target, (same index).trans bound, fun occ varIndex saved use hit amount fuel lt =>
    supply occ varIndex saved use hit (depth ▸ amount) fuel (Nat.lt_of_lt_of_le lt le)⟩

theorem Env.under {decls library t root log required limit env next smaller exit extra}
    (ok : Env decls library t root log required limit env) (le : smaller ≤ limit)
    (same : ∀ index, binder next index = binder root index)
    (depth : argDepth next = argDepth root + 1) (suffix : required <:+ extra) :
    Env decls library t next (exit :: log) extra smaller env := by
  intro index thunk lookup
  obtain ⟨target, bound, supply⟩ := ok index thunk lookup
  refine ⟨target, (same index).trans bound, ?_⟩
  intro occ varIndex saved use hit amount fuel lt family tag fields done
  obtain ⟨decl, types, found, layout, len, view⟩ := supply occ varIndex (saved ++ [exit]) use hit
    (by simp; omega) fuel
    (Nat.lt_of_lt_of_le lt le) family tag fields done
  rw [List.append_assoc, List.singleton_append] at view
  exact ⟨decl, types, found, layout, len, view.weaken suffix⟩

private theorem bodies (num : Nat) (root : Addr) :
    argDepth (bodyAt num root) = argDepth root ∧
    ∀ index, binder (bodyAt num root) (index + num) = binder root index := by
  induction num generalizing root with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ num ih =>
    have pair := ih (.body :: root)
    refine ⟨by simpa [bodyAt, argDepth] using pair.1, fun index => ?_⟩
    rw [bodyAt, show index + (num + 1) = index + 1 + num by omega, pair.2, binder]

private theorem atField (first last : Nat) (root : Addr) (body : Term) :
    binder (bodyAt (first + 1 + last) root) last = .inr (bodyAt first root) ∧
    lambdas (first + 1 + last) body = lambdas first (.lam .o (lambdas last body)) := by
  induction first generalizing root with
  | zero =>
    rw [show 0 + 1 + last = last + 1 by omega, bodyAt, lambdas]
    have eq := (bodies last (.body :: root)).2 0
    rw [Nat.zero_add] at eq
    exact ⟨eq, rfl⟩
  | succ first ih =>
    rw [show first + 1 + 1 + last = first + 1 + last + 1 by omega, bodyAt, bodyAt, lambdas, lambdas]
    exact ⟨(ih (.body :: root)).1, congrArg (Term.lam .o) (ih root).2⟩

private theorem apps (num : Nat) (root : Addr) : argDepth (fnAt root num) = argDepth root ∧
    ∀ index, binder (fnAt root num) index = binder root index := by
  induction num with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ num ih => exact ⟨by simpa [fnAt, argDepth] using ih.1, ih.2⟩

def Handles (decls : List DataDecl) (library : List Group) (expr : Expr) :=
  ∀ {group env t root log required fuel family tag fields budget code},
    force library fuel (.delay group expr env) = some (.con family tag fields) →
    compile decls library budget group expr = some code → Term.sub t root = some code →
    Env decls library t root log required fuel env →
    ResultAt decls t root log required family tag fields.length

theorem linkedEnv {decls library group env t call log required fuel budget count}
    {earlier values : List Term} {fields : List Expr} {body : Term}
  {root test sourceLog pending captured carry older}
    (ok : Env decls library t call log required (fuel + 1) env)
  (source : Env decls library t root sourceLog older fuel captured)
    (valid : earlier.length < count)
    (built : fields.mapM (compile decls library budget group) = some values)
    (node : t.sub call = some (.app (earlier.foldl Term.app test) (lambdas fields.length body)))
    (link : Portal t (selector call earlier.length) root
      (values.foldl Term.app (constructor count earlier.length fields.length)) (.arg :: call) log sourceLog pending carry)
    (available : Reserve t carry required older)
    (distinct : ∀ index, handler root earlier.length fields.length ≠ bodyAt index (.arg :: call))
    (children : ∀ value ∈ fields, Handles decls library value)
    (unique : Solo t (headOcc root count fields.length)) :
    Env decls library t (bodyAt fields.length (.arg :: call)) (token root count fields.length :: log)
      (headOcc root count fields.length :: required) fuel
      ((fields.map (fun expr => Thunk.delay group expr captured)).reverse ++ env) := by
  intro index thunk lookup
  by_cases small : index < fields.length
  · let pos := fields.length - 1 - index
    have inRange : pos < fields.length := by unfold pos; omega
    rw [List.getElem?_append_left (by simpa using small), List.getElem?_reverse (by simpa using small),
      List.getElem?_map, List.length_map, List.getElem?_eq_getElem inRange] at lookup
    cases lookup
    obtain ⟨before, value, after, rfl, compiled, first, last⟩ := mapAt (List.getElem?_eq_getElem inRange) built
    have size : fields.length = before.length + 1 + after.length := by unfold pos at *; omega
    have later : after.length = index := by unfold pos at *; omega
    have facts := atField before.length after.length (.arg :: call) body
    have split : lambdas fields.length body = lambdas before.length (.lam .o (lambdas after.length body)) := by
      rw [size]; exact facts.2
    rw [split] at node
    refine ⟨bodyAt before.length (.arg :: call), ?_, ?_⟩
    · rw [size, ← later]; exact facts.1
    intro occ varIndex saved use bound amount steps lt family tag args done
    have formed := link.1
    rw [List.foldl_append, List.foldl_cons] at formed
    have app := (Environment.descend formed ⟨[], [], []⟩).1
    have argNode : t.sub (armAt root after.length) = some value := by
      change (t.sub (fnAt root after.length)).bind (·.child .arg) = _
      rw [app]; rfl
    let ticket := Exit.mk (fieldOcc root count fields.length after.length) [⟨occ, saved⟩]
    have childEnv : Env decls library t (armAt root after.length) (ticket :: sourceLog) older steps captured := by
      apply source.under (by omega) _ _ ⟨[], rfl⟩
      · intro idx; rw [armAt, binder, (apps _ _).2]
      · change argDepth (.arg :: fnAt root after.length) = _
        have len := (apps after.length root).1
        simp [argDepth] at len ⊢; omega
    obtain ⟨decl, types, hit, layout, len, view⟩ := children _ (List.getElem_mem inRange) done compiled argNode childEnv
    refine ⟨decl, types, hit, layout, len, View.linkedField valid size node link available (distinct _) use bound ?_ unique view⟩
    rw [(bodies _ _).1] at amount ⊢; omega
  · rw [List.getElem?_append_right (by simp; omega), List.length_reverse, List.length_map] at lookup
    have outer := ok.under (next := .arg :: call) (smaller := fuel) (exit := token root count fields.length)
      (by omega) (fun _ => rfl) (by simp [argDepth]) (List.suffix_cons (headOcc root count fields.length) required)
    obtain ⟨target, bound, supply⟩ := outer _ _ lookup
    refine ⟨target, ?_, ?_⟩
    · have eq := (bodies fields.length (.arg :: call)).2 (index - fields.length)
      rw [Nat.sub_add_cancel (by omega : fields.length ≤ index)] at eq
      exact eq.trans bound
    · intro occ varIndex saved use hit amount
      rw [(bodies _ _).1] at amount
      exact supply occ varIndex saved use hit amount

theorem fieldEnv {decls library group env t call log required fuel budget count}
    {earlier values : List Term} {fields : List Expr} {body : Term}
    (ok : Env decls library t call log required (fuel + 1) env)
    (valid : earlier.length < count)
    (built : fields.mapM (compile decls library budget group) = some values)
    (node : t.sub call = some (.app (earlier.foldl Term.app
      (values.foldl Term.app (constructor count earlier.length fields.length))) (lambdas fields.length body)))
    (children : ∀ value ∈ fields, Handles decls library value)
    (unique : Solo t (headOcc (selector call earlier.length) count fields.length)) :
    let root := selector call earlier.length
    Env decls library t (bodyAt fields.length (.arg :: call)) (token root count fields.length :: log)
      (headOcc root count fields.length :: required) fuel
      ((fields.map (fun expr => Thunk.delay group expr env)).reverse ++ env) := by
  have prev : t.sub (.fn :: call) = some (earlier.foldl Term.app
      (values.foldl Term.app (constructor count earlier.length fields.length))) := by
    change (t.sub call).bind _ = _; rw [node]; rfl
  have source := ok.move (next := selector call earlier.length) (smaller := fuel) (by omega)
    (fun idx => (apps earlier.length (.fn :: call)).2 idx)
    (by rw [selector, (apps _ _).1]; simp [argDepth])
  exact linkedEnv ok source valid built node (FieldLink.direct (Environment.descend prev ⟨[], [], []⟩).1) .empty
    (fun index => (separate call earlier.length fields.length index 0).1) children unique

theorem var {decls library} (index : Nat) : Handles decls library (.var index) := by
  intro group env t root log required fuel family tag fields budget code done built node ok
  cases fuel with
  | zero => cases done
  | succ fuel =>
    cases budget with
    | zero => cases built
    | succ budget =>
      simp [compile] at built
      subst code
      cases lookup : env[index]? with
      | none => simp [force, lookup] at done
      | some thunk =>
        rw [force.eq_def] at done
        simp [lookup] at done
        obtain ⟨target, bound, supply⟩ := ok index thunk lookup
        exact supply root index [] node bound (by simp) fuel (by omega) family tag fields done

theorem con {decls library family params tag args} : Handles decls library (.con family params tag args) := by
  intro group env t root log required fuel actual selected fields budget code done built node ok
  cases fuel with
  | zero => cases done
  | succ fuel =>
    simp [force] at done
    obtain ⟨rfl, rfl, rfl⟩ := done
    cases budget with
    | zero => cases built
    | succ budget =>
      obtain ⟨decl, types, lookup, layout, len, _⟩ := forceResult (t := t) (env := []) (fuel := 1)
        (expr := .con family params tag args) (group := group) (by trivial) rfl built node
        (by intro index thunk hit; simp at hit)
      obtain ⟨values, mapped, rfl⟩ := Formation.compiled lookup layout built
      have valid := (List.getElem?_eq_some_iff.mp layout).choose
      have count := mappedLength mapped
      refine ⟨decl, types, lookup, layout, by simpa using len, ?_⟩
      rw [List.length_map, ← count]
      rw [← count] at node
      refine ⟨_, formedSolo valid node, fun tape hist _ => ?_⟩
      have pair := inspection (values := values) valid rfl node ⟨tape, log, hist⟩
      exact ⟨.exactRoute pair.1, .exactRoute pair.2⟩

theorem bindWith {decls library ann value body} (arg : Handles decls library value)
    (inner : ∀ {group env t root log required fuel family tag fields budget code valueCode},
      force library fuel (.delay group body (.delay group value env :: env)) = some (.con family tag fields) →
      compile decls library budget group body = some code → Term.sub t (.body :: .fn :: root) = some code →
      Env decls library t (.body :: .fn :: root) log required fuel (.delay group value env :: env) →
      compile decls library budget group value = some valueCode → t.sub (.arg :: root) = some valueCode →
      t.sub (.fn :: root) = some (.lam .o code) → Env decls library t root log required (fuel + 1) env →
      ResultAt decls t (.body :: .fn :: root) log required family tag fields.length) :
    Handles decls library (.bind ann value body) := by
  intro group env t root log required fuel family tag fields budget code done built node ok
  cases fuel with
  | zero => cases done
  | succ fuel =>
    cases budget with
    | zero => cases built
    | succ budget =>
      rw [compile.eq_def] at built
      cases valueEq : compile decls library budget group value <;>
        cases bodyEq : compile decls library budget group body <;> simp [valueEq, bodyEq] at built
      subst code
      rename_i valueCode bodyCode
      have lam : t.sub (.fn :: root) = some (.lam .o bodyCode) := by
        change (t.sub root).bind _ = _; rw [node]; rfl
      have argNode : t.sub (.arg :: root) = some valueCode := by
        change (t.sub root).bind _ = _; rw [node]; rfl
      have bodyNode : t.sub (.body :: .fn :: root) = some bodyCode := by
        change (t.sub (.fn :: root)).bind _ = _; rw [lam]; rfl
      have extended : Env decls library t (.body :: .fn :: root) log required fuel
          (.delay group value env :: env) := by
        intro index thunk lookup
        cases index with
        | zero =>
          cases lookup
          refine ⟨.fn :: root, rfl, ?_⟩
          intro occ idx saved use hit amount steps lt actual selected args eval
          have child := ok.under (next := .arg :: root) (smaller := steps) (exit := ⟨occ, saved⟩)
            (by omega) (fun _ => rfl) (by simp [argDepth]) ⟨[], rfl⟩
          obtain ⟨decl, types, found, layout, len, view⟩ := arg eval valueEq argNode child
          refine ⟨decl, types, found, layout, len, View.capture use hit lam ?_ view⟩
          simp [argDepth] at amount ⊢; omega
        | succ index =>
          obtain ⟨target, bound, supply⟩ := ok index thunk lookup
          refine ⟨target, bound, ?_⟩
          intro occ idx saved use hit amount steps lt
          exact supply occ idx saved use hit (by simpa [argDepth] using amount) steps (by omega)
      rw [force.eq_def] at done
      obtain ⟨decl, types, found, layout, len, view⟩ := inner done bodyEq bodyNode extended valueEq argNode lam ok
      exact ⟨decl, types, found, layout, len, .bind node view⟩

theorem bind {decls library ann value body} (arg : Handles decls library value)
    (inner : Handles decls library body) : Handles decls library (.bind ann value body) :=
  bindWith arg (fun done built node ok _ _ _ _ => inner done built node ok)

theorem linkedDispatch {t addr origin count first last size patternRoot log sourceLog pending required carry older}
    {values : List Term} (valid : first < count) (later : last = count - (first + 1))
    (len : values.length = size)
    (link : Portal t addr origin (values.foldl Term.app (constructor count first size))
      patternRoot log sourceLog pending carry)
    (available : Reserve t carry required older)
    (unique : Solo t (headOcc origin count size)) :
    Dispatch t addr first last size log required (headOcc origin count size) := by
  intro tape initial suffix
  obtain ⟨hist, _, start⟩ := available initial suffix
  let base : Port := ⟨tape, log, hist⟩
  let query := inspect first last base
  let reply := answer first size (token origin count size) (mark (headOcc origin count size) base)
  have pair := inspection valid len link.1 ⟨tape, sourceLog, pending ++ hist⟩
  rw [← later] at pair
  have swap := unique.cross pending hist
  have front := link.2.2.2 query reply rfl rfl ((Pass.exactRoute pair.1).adjust (fun _ => rfl)
    (fun target => (swap target).symm))
  have back := link.2.2.2 reply query rfl rfl ((Pass.exactRoute pair.2).adjust swap (fun _ => rfl))
  have finish : SameStacks t (carry ++ headOcc origin count size :: hist) (headOcc origin count size :: initial) :=
    fun target => (unique.cross carry hist target).symm.trans (pushSame _ start target)
  exact ⟨front.adjust start (fun target => (finish target).symm),
    back.adjust finish (fun target => (start target).symm)⟩

private theorem underFn (addr : Addr) (num : Nat) : addr <:+ fnAt addr num := by
  induction num with
  | zero => exact ⟨[], rfl⟩
  | succ num ih => exact ih.trans (List.suffix_cons _ _)

theorem separateSides {root origin site : Addr} {src dst : Dir} (different : src ≠ dst)
    (fromArg : (src :: root) <:+ origin) (inside : (dst :: root) <:+ site) (later first size index : Nat) :
    handler origin first size ≠ bodyAt index (.arg :: fnAt site later) := by
  have underBody (addr : Addr) (num : Nat) : addr <:+ bodyAt num addr := by
    induction num generalizing addr with
    | zero => exact ⟨[], rfl⟩
    | succ num ih => exact (List.suffix_cons .body addr).trans (ih _)
  have left : (src :: root) <:+ handler origin first size :=
    ((fromArg.trans (underFn _ size)).trans (underBody _ size)).trans (underBody _ first)
  have right : (dst :: root) <:+ bodyAt index (.arg :: fnAt site later) :=
    ((inside.trans (underFn _ later)).trans (List.suffix_cons _ _)).trans (underBody _ index)
  intro eq
  obtain ⟨pre, lhs⟩ := left
  obtain ⟨post, rhs⟩ := right
  have impossible := congrArg List.reverse (lhs.trans (eq.trans rhs.symm))
  simp [different] at impossible

inductive Selector (decls : List DataDecl) (library : List Group) (family : Nat) : Expr → Prop where
  | direct {params tag args} (children : ∀ value ∈ args, Handles decls library value) :
      Selector decls library family (.con family params tag args)
  | enum {test} (handles : Handles decls library test)
      (empty : ∀ decl, decls[family]? = some decl → ∀ types ∈ decl.constructors, types = []) :
      Selector decls library family test

private def Access (t : Term) (target origin : Addr) (code : Term) (active log : List Exit) (carry : List Addr) :=
  ∀ {addr index saved arm}, t.sub addr = some (.var index []) → binder addr index = .inr target →
    List.length saved = argDepth addr - argDepth target → target <:+ arm →
    Portal t addr origin code (.arg :: arm) (saved ++ active) (⟨addr, saved⟩ :: log) [addr] carry

private def Separate (target origin : Addr) :=
  ∀ {site : Addr}, target <:+ site → ∀ later first size index,
    handler origin first size ≠ bodyAt index (.arg :: fnAt site later)

private inductive Shared (decls : List DataDecl) (library : List Group) (family : Nat)
    (group : Option Nat) (t : Term) (fuel index : Nat) (env : List Thunk) (site : Addr)
    (required : List Addr) : List Exit → Prop where
  | source {params tag args captured target origin valueCode budget saved active log older carry}
    (children : ∀ value ∈ args, Handles decls library value)
    (built : compile decls library budget group (.con family params tag args) = some valueCode)
    (argNode : t.sub origin = some valueCode) (access : Access t target origin valueCode active log carry)
    (apart : Separate target origin)
    (outer : ∀ exit, Env decls library t origin (exit :: log) older (fuel + 1) captured)
    (entry : env[index]? = some (.delay group (.con family params tag args) captured))
    (bound : binder site index = .inr target)
    (depth : List.length saved = argDepth site - argDepth target)
    (available : Reserve t carry required older) :
    Shared decls library family group t fuel index env site required (saved ++ active)

private theorem Shared.atLet {decls library family group t fuel env base log required params tag args code valueCode budget}
    (children : ∀ value ∈ args, Handles decls library value)
    (built : compile decls library budget group (.con family params tag args) = some valueCode)
    (argNode : t.sub (.arg :: base) = some valueCode) (lam : t.sub (.fn :: base) = some (.lam .o code))
    (outer : Env decls library t base log required (fuel + 1) env) :
    Shared decls library family group t fuel 0 (.delay group (.con family params tag args) env :: env)
      (.body :: .fn :: base) required log := by
  refine .source (saved := []) (active := log) (log := log) (target := .fn :: base) children built argNode
    ?_ ?_ ?_ rfl rfl (by simp [argDepth]) .empty
  · exact fun use bound depth _ => FieldLink.lookup use bound lam depth argNode
  · exact fun inside => separateSides (src := .arg) (dst := .fn) (by decide) ⟨[], rfl⟩ inside
  · intro exit; exact outer.under (Nat.le_refl _) (fun _ => rfl) (by simp [argDepth]) ⟨[], rfl⟩

private theorem Shared.enter {decls library family group t fuel index env site required log}
    (shared : Shared decls library family group t (fuel + 1) index env site required log)
    (delayed : List Thunk) (later : Nat) (ticket : Addr) :
    Shared decls library family group t fuel (index + delayed.length) (delayed.reverse ++ env)
      (bodyAt delayed.length (armAt site later)) (ticket :: required) (⟨ticket, []⟩ :: log) := by
  cases shared with
  | @source params tag args captured target origin valueCode budget saved active log older carry children built argNode access apart outer entry bound depth available =>
    refine .source (saved := ⟨ticket, []⟩ :: saved) children built argNode access apart
      (fun exit => (outer exit).move (by omega) (fun _ => rfl) rfl) ?_ ?_ ?_ (available.under ticket)
    · rw [List.getElem?_append_right (by simp), List.length_reverse, Nat.add_sub_cancel]; exact entry
    · rw [(bodies _ _).2, armAt, binder, (apps _ _).2]; exact bound
    · rw [(bodies _ _).1, armAt, List.length_cons]
      have prev := (binder_above bound).1
      have same := (apps later site).1
      simp [argDepth] at prev same depth ⊢; omega

private inductive AtSelector (decls : List DataDecl) (library : List Group) (family : Nat)
  (group : Option Nat) (t : Term) (log : List Exit) (required : List Addr) (fuel budget : Nat) :
  Expr → List Thunk → Addr → Prop where
  | direct {params tag args env root} (children : ∀ value ∈ args, Handles decls library value) :
    AtSelector decls library family group t log required fuel budget (.con family params tag args) env root
  | enum {test env root} (handles : Handles decls library test)
    (empty : ∀ decl, decls[family]? = some decl → ∀ types ∈ decl.constructors, types = []) :
    AtSelector decls library family group t log required fuel budget test env root
  | lookup {index env root} (shared : Shared decls library family group t fuel index env root required log) :
    AtSelector decls library family group t log required fuel budget (.var index) env root

private def Arms (decls : List DataDecl) (library : List Group) (family : Nat) (branches : List Expr)
    (group : Option Nat) (env : List Thunk) (t : Term) (root : Addr) (log : List Exit)
    (required : List Addr) (fuel : Nat) :=
  ∀ {selected : Nat} {body : Expr} {decl : DataDecl} {types : List Ty},
    branches[selected]? = some body → decls[family]? = some decl →
    decl.constructors[selected]? = some types →
    ∀ {delayed : List Thunk}, types.length = delayed.length →
    ∀ {steps}, fuel = steps + 1 → ∀ {later ticket actual tag fields budget code},
    force library steps (.delay group body (delayed.reverse ++ env)) = some (.con actual tag fields) →
    compile decls library budget group body = some code →
    t.sub (bodyAt types.length (armAt root later)) = some code →
    Env decls library t (bodyAt types.length (armAt root later)) (⟨ticket, []⟩ :: log)
      (ticket :: required) steps (delayed.reverse ++ env) →
    ResultAt decls t (bodyAt types.length (armAt root later)) (⟨ticket, []⟩ :: log)
      (ticket :: required) actual tag fields.length

private theorem ordinaryArms {decls library family branches group env t root log required fuel}
    (arms : ∀ body ∈ branches, Handles decls library body) :
    Arms decls library family branches group env t root log required fuel := by
  intro selected body decl types picked _ _ delayed _ steps _ later ticket actual tag fields budget code done built node ok
  exact arms body (List.mem_of_getElem? picked) done built node ok

private theorem casesAt {decls library test ann branches family group env t root log required fuel actual tag fields budget code}
  (choice : AtSelector decls library family group t log required fuel budget test env root)
  (arms : Arms decls library family branches group env t root log required fuel)
  (done : force library fuel (.delay group (.casesOnData test ann branches family) env) = some (.con actual tag fields))
  (built : compile decls library budget group (.casesOnData test ann branches family) = some code)
  (node : Term.sub t root = some code) (ok : Env decls library t root log required fuel env) :
  ResultAt decls t root log required actual tag fields.length := by
  cases fuel with
  | zero => cases done
  | succ fuel =>
    cases budget with
    | zero => cases built
    | succ budget =>
      rw [force.eq_def] at done
      cases tested : force library fuel (.delay group test env) with
      | none => simp [tested] at done
      | some head =>
        cases head with
        | fn => simp [tested] at done
        | con found selected delayed =>
          have eq : found = family := by
            apply Classical.byContradiction
            intro ne
            simp [tested, guard, ne] at done; cases done
          subst found
          cases picked : branches[selected]? with
          | none => simp [tested, picked, guard] at done
          | some body =>
            simp [tested, picked, guard] at done
            have original := built
            rw [compile.eq_def] at built
            cases lookup : decls[family]? with
            | none => simp [lookup] at built
            | some decl =>
              have valid : selected < decl.constructors.length := by
                have len : decl.constructors.length = branches.length := by
                  apply Classical.byContradiction
                  intro ne
                  simp [lookup, guard, ne] at built
                  cases built
                rw [len]; exact (List.getElem?_eq_some_iff.mp picked).choose
              have zip : (decl.constructors.zip branches)[selected]? = some (decl.constructors[selected], body) := by
                obtain ⟨idx, atIdx⟩ := List.getElem?_eq_some_iff.mp picked
                rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_zip, atIdx]
              obtain ⟨compiledTest, before, arm, after, comp, compArm, rfl, left, right⟩ :=
                compiledCases lookup zip original
              let call := fnAt root after.length
              let addr := testAt root before.length after.length
              have app := node
              rw [List.foldl_append, List.foldl_cons] at app
              have callNode := (Environment.descend app ⟨[], [], []⟩).1
              have prev : t.sub (.fn :: call) = some (before.foldl Term.app compiledTest) := by
                change (t.sub (fnAt root after.length)).bind (·.child .fn) = _; rw [callNode]; rfl
              have sub : t.sub addr = some compiledTest := (Environment.descend prev ⟨[], [], []⟩).1
              have callOK := ok.move (next := call) (Nat.le_refl _) (apps _ _).2 (apps _ _).1
              have testOK := callOK.move (next := addr) (smaller := fuel) (by omega)
                (fun idx => (apps before.length (.fn :: call)).2 idx)
                (by change argDepth (fnAt (.fn :: call) before.length) = _
                    rw [(apps _ _).1]; simp [argDepth])
              have testHandles : Handles decls library test := by
                cases choice with
                | direct => exact con
                | enum handles _ => exact handles
                | lookup => exact var _
              obtain ⟨data, types, familyEq, tagEq, len, view⟩ := testHandles tested comp sub testOK
              cases lookup.symm.trans familyEq
              cases (List.getElem?_eq_getElem valid).symm.trans tagEq
              have handler := (enterFields (armSub node) ⟨[], [], []⟩).1
              have finish (ticket : Addr) (single : Solo t ticket)
                  (dispatch : Dispatch t addr before.length after.length decl.constructors[selected].length log required ticket)
                  (extended : Env decls library t (bodyAt decl.constructors[selected].length (.arg :: call))
                    (⟨ticket, []⟩ :: log) (ticket :: required) fuel (delayed.reverse ++ env)) :
                  ResultAt decls t root log required actual tag fields.length := by
                obtain ⟨result, slots, hit, layout, amount, routes⟩ := arms picked lookup
                  (List.getElem?_eq_getElem valid) len rfl (later := after.length) done compArm handler extended
                exact ⟨result, slots, hit, layout, amount, View.select node single dispatch routes⟩
              cases choice with
              | @lookup index _ _ shared =>
                cases shared with
                | @source params chosen args captured target origin valueCode valueBudget saved active baseLog older carry children valueBuilt argNode access apart outer entry binding amount available =>
                cases fuel with
                | zero => cases tested
                | succ fuel =>
                  rw [force.eq_def] at tested
                  simp [entry] at tested
                  cases fuel with
                  | zero => cases tested
                  | succ fuel =>
                    simp [force] at tested
                    obtain ⟨rfl, rfl⟩ := tested
                    rw [List.length_map] at len
                    obtain _ | valueBudget := valueBudget
                    · cases valueBuilt
                    obtain ⟨values, mapped, rfl⟩ := Formation.compiled lookup (List.getElem?_eq_getElem valid) valueBuilt
                    have size := mappedLength mapped
                    have inRange : before.length < decl.constructors.length := by omega
                    have use : t.sub addr = some (.var index []) := by
                      cases budget with
                      | zero => cases comp
                      | succ budget => simp [compile] at comp; subst compiledTest; exact sub
                    have bound : binder addr index = .inr target := by
                      rw [show addr = fnAt (.fn :: fnAt root after.length) before.length from rfl,
                        (apps _ _).2, binder, (apps _ _).2]; exact binding
                    have depth : saved.length = argDepth addr - argDepth target := by
                      change _ = argDepth (fnAt (.fn :: fnAt root after.length) before.length) - _
                      rw [(apps _ _).1]
                      have eq := (apps after.length root).1
                      simp [argDepth] at eq amount ⊢; omega
                    have inside := (binder_above binding).2.2
                    have below : target <:+ call := inside.trans (underFn _ _)
                    have link := access use bound depth below
                    have tagChange := congrArg (fun idx => constructor decl.constructors.length idx args.length) left
                    change constructor decl.constructors.length before.length args.length = _ at tagChange
                    rw [← tagChange] at argNode link
                    have unique : Solo t (headOcc origin decl.constructors.length args.length) := by
                      rw [← size] at argNode ⊢
                      exact formedSolo inRange argNode
                    refine finish _ unique ?_ ?_
                    · rw [len]
                      exact linkedDispatch inRange (by omega) size link available unique
                    · rw [len] at callNode ⊢
                      have source := (outer ⟨addr, saved⟩).move (smaller := fuel + 2) (next := origin)
                        (by omega) (fun _ => rfl) rfl
                      exact linkedEnv callOK source inRange mapped callNode link available
                        (apart inside after.length before.length args.length) children unique
              | enum handles empty =>
                have zero : decl.constructors[selected].length = 0 := by
                  rw [empty decl lookup _ (List.getElem_mem valid)]; rfl
                have nil := List.eq_nil_of_length_eq_zero (len.symm.trans zero)
                obtain ⟨ticket, single, paths⟩ := view
                refine finish ticket single ?_ ?_
                · rw [left, right, len]; exact paths
                · rw [zero, nil]
                  exact callOK.under (by omega) (fun _ => rfl) (by simp [bodyAt, argDepth]) (List.suffix_cons _ _)
              | @direct params chosen args _ _ children =>
                cases fuel with
                | zero => cases tested
                | succ fuel =>
                  simp [force] at tested
                  obtain ⟨rfl, rfl⟩ := tested
                  rw [List.length_map] at len
                  cases budget with
                  | zero => cases comp
                  | succ budget =>
                    obtain ⟨values, mapped, rfl⟩ := Formation.compiled lookup (List.getElem?_eq_getElem valid) comp
                    have size := mappedLength mapped
                    have inRange : before.length < decl.constructors.length := by omega
                    rw [← left] at sub
                    have unique : Solo t (headOcc addr decl.constructors.length args.length) := by
                      rw [← size] at sub ⊢
                      exact formedSolo inRange sub
                    refine finish _ unique ?_ ?_
                    · have later : after.length = decl.constructors.length - (before.length + 1) := by omega
                      rw [len]
                      intro tape hist _
                      have pair := inspection inRange size sub ⟨tape, log, hist⟩
                      rw [← later] at pair
                      exact ⟨.exactRoute pair.1, .exactRoute pair.2⟩
                    · rw [len] at callNode ⊢
                      have tagChange := congrArg (fun idx => constructor decl.constructors.length idx args.length) left
                      change constructor decl.constructors.length before.length args.length = _ at tagChange
                      rw [← tagChange] at callNode
                      exact fieldEnv callOK inRange mapped callNode children unique

theorem casesData {decls library test ann branches family}
    (choice : Selector decls library family test)
    (arms : ∀ body ∈ branches, Handles decls library body) :
    Handles decls library (.casesOnData test ann branches family) := by
  intro group env t root log required fuel actual tag fields budget code done built node ok
  refine casesAt ?_ (ordinaryArms arms) done built node ok
  cases choice with
  | direct children => exact .direct children
  | enum handles empty => exact .enum handles empty

theorem letMatch {decls library ann family params tag args result branches}
    (children : ∀ value ∈ args, Handles decls library value)
    (arms : ∀ body ∈ branches, Handles decls library body) :
    Handles decls library (.bind ann (.con family params tag args)
      (.casesOnData (.var 0) result branches family)) :=
  bindWith con (fun done built node ok valueBuilt argNode lam outer =>
    casesAt (.lookup (.atLet children valueBuilt argNode lam outer)) (ordinaryArms arms) done built node ok)

theorem readback {decls library main fuel family tag budget term} (handles : Handles decls library main)
    (done : force library fuel (.delay none main []) = some (.con family tag []))
    (built : compile decls library budget none main = some term) :
    ∃ expected, encode decls (.con family tag []) = some expected ∧ ReadsBack (share term) expected := by
  obtain ⟨decl, types, lookup, layout, len, routes⟩ := handles (t := term) (root := []) (log := [])
    (required := []) done built rfl (by intro index thunk hit; simp at hit)
  refine ⟨_, ?_, leaf (List.getElem?_eq_some_iff.mp layout).choose routes.closed⟩
  have empty : types = [] := List.eq_nil_of_length_eq_zero len
  simp [encode, lookup, layout, empty, guard]

inductive Fragment (decls : List DataDecl) : Expr → Prop where
  | var (index) : Fragment decls (.var index)
  | con (family params tag args) : Fragment decls (.con family params tag args)
  | bind {ann value body} : Fragment decls value → Fragment decls body → Fragment decls (.bind ann value body)
  | direct {family params tag args ann branches} :
      (∀ value ∈ args, Fragment decls value) → (∀ body ∈ branches, Fragment decls body) →
      Fragment decls (.casesOnData (.con family params tag args) ann branches family)
  | enum {family test ann branches} : Fragment decls test →
      (∀ decl, decls[family]? = some decl → ∀ types ∈ decl.constructors, types = []) →
      (∀ body ∈ branches, Fragment decls body) → Fragment decls (.casesOnData test ann branches family)
    | letMatch {ann family params tag args result branches} :
      (∀ value ∈ args, Fragment decls value) → (∀ body ∈ branches, Fragment decls body) →
      Fragment decls (.bind ann (.con family params tag args) (.casesOnData (.var 0) result branches family))

theorem Fragment.handles {decls library main} (syntaxOK : Fragment decls main) : Handles decls library main :=
  Fragment.rec (motive := fun expr _ => Handles decls library expr)
    (fun index => Fields.var index) (fun _ _ _ _ => Fields.con)
    (fun _ _ arg body => Fields.bind arg body)
    (fun _ _ children branches => casesData (.direct children) branches)
    (fun _ empty _ test branches => casesData (.enum test empty) branches)
    (fun _ _ children branches => Fields.letMatch children branches) syntaxOK

theorem fragmentReadback {decls library main fuel family tag budget term} (syntaxOK : Fragment decls main)
    (done : force library fuel (.delay none main []) = some (.con family tag []))
    (built : compile decls library budget none main = some term) :
    ∃ expected, encode decls (.con family tag []) = some expected ∧ ReadsBack (share term) expected :=
  readback syntaxOK.handles done built

inductive Repeated (decls : List DataDecl) (family : Nat) : Nat → Expr → Prop where
  | finish {index body} : Fragment decls body → Repeated decls family index body
  | inspect {index result branches} :
      (∀ (selected : Nat) (body : Expr) (decl : DataDecl) (types : List Ty),
        branches[selected]? = some body → decls[family]? = some decl →
        decl.constructors[selected]? = some types → Repeated decls family (index + types.length) body) →
      Repeated decls family index (.casesOnData (.var index) result branches family)

private theorem repeatAt {decls library family index body} (syntaxOK : Repeated decls family index body)
    {group env t root log required fuel actual tag fields budget code}
    (shared : Shared decls library family group t fuel index env root required log)
    (done : force library fuel (.delay group body env) = some (.con actual tag fields))
    (built : compile decls library budget group body = some code)
    (node : Term.sub t root = some code) (ok : Env decls library t root log required fuel env) :
    ResultAt decls t root log required actual tag fields.length := by
  induction syntaxOK generalizing env root log required fuel actual tag fields budget code with
  | finish covered => exact covered.handles done built node ok
  | inspect _ ih =>
    refine casesAt (.lookup shared) ?_ done built node ok
    intro selected arm decl types picked lookup layout delayed len steps eq later ticket outFamily outTag args remaining part eval comp sub extended
    subst fuel
    have next := shared.enter delayed later ticket
    rw [← len] at next
    exact ih selected arm decl types picked lookup layout next eval comp sub extended

theorem repeatedMatch {decls library ann family params tag args body}
    (children : ∀ value ∈ args, Fragment decls value) (syntaxOK : Repeated decls family 0 body) :
    Handles decls library (.bind ann (.con family params tag args) body) :=
  bindWith con (fun done built node ok valueBuilt argNode lam outer =>
    repeatAt syntaxOK (.atLet (fun value mem => (children value mem).handles)
      valueBuilt argNode lam outer) done built node ok)

theorem repeatedReadback {decls library ann family params tag args body fuel actual outTag budget term}
    (children : ∀ value ∈ args, Fragment decls value) (syntaxOK : Repeated decls family 0 body)
    (done : force library fuel (.delay none (.bind ann (.con family params tag args) body) []) =
      some (.con actual outTag []))
    (built : compile decls library budget none (.bind ann (.con family params tag args) body) = some term) :
    ∃ expected, encode decls (.con actual outTag []) = some expected ∧ ReadsBack (share term) expected :=
  readback (repeatedMatch children syntaxOK) done built

private theorem separateParam (call : Addr) : Separate (.arg :: call) (.arg :: .body :: .fn :: call) := by
  intro site inside
  exact separateSides (src := .fn) (dst := .arg) (by decide) ⟨[.arg, .body], rfl⟩ inside

private theorem callerSolo {t : Term} {call arg}
    (fnNode : t.sub (.fn :: call) = some (.lam .o (.app (.var 0 []) arg)))
    (unused : occurrences 0 arg = 0) : Solo t (Returns.useAt call) := by
  have use : t.sub (.fn :: .body :: .fn :: call) = some (.var 0 []) := by
    change ((t.sub (.fn :: call)).bind (·.child .body)).bind (·.child .fn) = _
    rw [fnNode]; rfl
  intro target hit other same
  simp [binderOf, Returns.useAt, use, binder] at hit
  subst target
  apply Classical.byContradiction
  intro ne
  have found : binderOf t (Returns.useAt call) = some (.fn :: call) := by
    simp [binderOf, Returns.useAt, use, binder]
  obtain ⟨ann, body, lam, many⟩ := distinct_bound_many found same ne
  cases fnNode.symm.trans lam
  simp [occurrences, unused] at many

private theorem lambdaHandles {decls library ann body} : Handles decls library (.lam ann body) := by
  intro group env t root log required fuel family tag fields budget code done
  cases fuel <;> cases done

theorem functionMatch {decls library ann dom family params tag args body}
    (children : ∀ value ∈ args, Fragment decls value) (syntaxOK : Repeated decls family 0 body)
    (unused : ∀ group budget arg, compile decls library budget group (.con family params tag args) = some arg →
      occurrences 0 arg = 0) :
    Handles decls library (.bind ann (.lam dom body) (.app (.var 0) (.con family params tag args))) := by
  apply bindWith lambdaHandles
  intro group env t call log required fuel actual selected fields budget app fn done built node caller compiled argNode lam outer
  cases budget with
  | zero => cases built
  | succ budget =>
    rw [compile.eq_def] at built compiled
    cases argEq : compile decls library budget group (.con family params tag args) <;>
      cases useEq : compile decls library budget group (.var 0) <;> simp [argEq, useEq] at built
    cases bodyEq : compile decls library budget group body <;> simp [bodyEq] at compiled
    subst app fn
    rename_i arg use code
    have varEq : use = .var 0 [] := by cases budget <;> simp [compile] at useEq; exact useEq.symm
    subst use
    have sub : t.sub (.arg :: .body :: .fn :: call) = some arg := by
      change (t.sub (.body :: .fn :: call)).bind _ = _; rw [node]; rfl
    have fnBody : t.sub (.body :: .arg :: call) = some code := by
      change (t.sub (.arg :: call)).bind _ = _; rw [argNode]; rfl
    have single := callerSolo lam (unused group budget arg argEq)
    cases fuel with
    | zero => cases done
    | succ fuel =>
      rw [force.eq_def] at done
      have evaluated : force library fuel (.delay group body
          (.delay group (.con family params tag args) (.delay group (.lam dom body) env :: env) :: env)) =
          some (.con actual selected fields) := by
        cases fuel with
        | zero => cases done
        | succ fuel => cases fuel with
          | zero => cases done
          | succ fuel => exact done
      let use := Returns.useAt call
      let captured := Thunk.delay group (.lam dom body) env :: env
      have source (exit : Exit) : Env decls library t (.arg :: .body :: .fn :: call) (exit :: log)
          required (fuel + 1) captured :=
        caller.under (Nat.le_refl _) (fun _ => rfl) (by simp [argDepth]) ⟨[], rfl⟩
      have shared : Shared decls library family group t fuel 0
          (.delay group (.con family params tag args) captured :: env) (.body :: .arg :: call)
          (use :: required) (⟨use, []⟩ :: log) := by
        refine .source (saved := []) (active := ⟨use, []⟩ :: log) (target := .arg :: call)
          (fun value mem => (children value mem).handles) argEq sub ?_ (separateParam call) source rfl rfl
          (by simp [argDepth]) (.caller single)
        exact fun varNode bound depth inside => Portal.parameter lam argNode varNode bound depth sub inside
      have bodyEnv : Env decls library t (.body :: .arg :: call) (⟨use, []⟩ :: log) (use :: required) fuel
          (.delay group (.con family params tag args) captured :: env) := by
        intro index thunk lookup
        cases index with
        | zero =>
          cases lookup
          refine ⟨.arg :: call, rfl, ?_⟩
          intro occ idx saved varNode bound amount steps lt outFamily outTag delayed eval
          have child := (source ⟨occ, saved⟩).move (next := .arg :: .body :: .fn :: call)
            (smaller := steps) (by omega) (fun _ => rfl) rfl
          obtain ⟨decl, types, hit, layout, len, view⟩ := con eval argEq sub child
          refine ⟨decl, types, hit, layout, len, View.parameter lam argNode varNode bound ?_ single view⟩
          simp [argDepth] at amount ⊢; omega
        | succ index =>
          have older := outer.under (next := .arg :: call) (smaller := fuel) (exit := ⟨use, []⟩)
            (by omega) (fun _ => rfl) (by simp [argDepth]) (List.suffix_cons use required)
          obtain ⟨target, binding, supply⟩ := older index thunk lookup
          refine ⟨target, binding, ?_⟩
          intro occ idx saved varNode bound amount
          exact supply occ idx saved varNode bound (by simpa [argDepth] using amount)
      obtain ⟨decl, types, hit, layout, len, view⟩ := repeatAt syntaxOK shared evaluated bodyEq fnBody bodyEnv
      exact ⟨decl, types, hit, layout, len, View.invoke lam argNode single view⟩

inductive Avoids (decls : List DataDecl) : Nat → Expr → Prop where
  | var {index other} : other ≠ index → Avoids decls index (.var other)
  | con {index family params tag args} : (∀ value ∈ args, Avoids decls index value) →
      Avoids decls index (.con family params tag args)
  | bind {index ann value body} : Avoids decls index value → Avoids decls (index + 1) body →
      Avoids decls index (.bind ann value body)
  | cases {index family test ann branches} : Avoids decls index test →
      (∀ (decl : DataDecl), decls[family]? = some decl → ∀ pair ∈ decl.constructors.zip branches,
        Avoids decls (index + pair.1.length) pair.2) →
      Avoids decls index (.casesOnData test ann branches family)

private theorem noApps {index head} {args : List Term} (start : occurrences index head = 0)
    (each : ∀ arg ∈ args, occurrences index arg = 0) : occurrences index (args.foldl Term.app head) = 0 := by
  induction args generalizing head with
  | nil => exact start
  | cons arg rest ih =>
    exact ih (head := .app head arg) (by simp [occurrences, start, each arg (by simp)])
      (fun value mem => each value (by simp [mem]))

private theorem noMapped {α : Type} {go : α → Option Term} {items : List α} {terms index}
    (mapped : items.mapM go = some terms)
    (each : ∀ item ∈ items, ∀ term, go item = some term → occurrences index term = 0) :
    ∀ term ∈ terms, occurrences index term = 0 := by
  induction items generalizing terms with
  | nil => simp at mapped; subst terms; simp
  | cons item rest ih =>
    cases first : go item <;> cases more : rest.mapM go <;> simp [List.mapM_cons, first, more] at mapped
    subst terms
    intro term mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact each item (by simp) _ first
    · exact ih more (fun value hit => each value (by simp [hit])) term later

private theorem noLams {index num body} (inner : occurrences (index + num) body = 0) :
    occurrences index (lambdas num body) = 0 := by
  induction num generalizing index with
  | zero => exact inner
  | succ num ih =>
    rw [lambdas, occurrences]
    apply ih; rw [show index + 1 + num = index + (num + 1) by omega]; exact inner

theorem Avoids.compiled {decls index expr library budget group term} (safe : Avoids decls index expr)
    (built : compile decls library budget group expr = some term) : occurrences index term = 0 := by
  induction safe generalizing budget term with
  | var ne => cases budget <;> simp [compile] at built; subst term; simp [occurrences, ne]
  | @con index family params tag args _ ih =>
    obtain _ | budget := budget
    · cases built
    rw [compile.eq_def] at built
    cases lookup : decls[family]? with
    | none => simp [lookup] at built
    | some decl =>
      cases layout : decl.constructors[tag]? with
      | none => simp [lookup, layout] at built
      | some types =>
        have valid := (List.getElem?_eq_some_iff.mp layout).choose
        cases mapped : args.mapM (compile decls library budget group) <;>
          simp [lookup, layout, guard, mapped] at built
        all_goals split at built <;> try cases built
        apply noApps _ (noMapped mapped (fun value mem _ eq => ih value mem eq))
        apply noLams; apply noLams; apply noApps
        · simp [occurrences]; omega
        · intro term mem
          obtain ⟨idx, hit, rfl⟩ := List.mem_map.mp mem
          simp at hit
          simp [occurrences]; omega
  | @bind index ann value body _ _ arg inner =>
    obtain _ | budget := budget
    · cases built
    rw [compile.eq_def] at built
    cases val : compile decls library budget group value <;>
      cases part : compile decls library budget group body <;> simp [val, part] at built
    subst term; simp [occurrences, arg val, inner part]
  | @cases index family test ann branches _ _ selector arms =>
    obtain _ | budget := budget
    · cases built
    rw [compile.eq_def] at built
    cases lookup : decls[family]? with
    | none => simp [lookup] at built
    | some decl =>
      let go : List Ty × Expr → Option Term := fun (types, body) => do
        return lambdas types.length (← compile decls library budget group body)
      have absent : ∀ pair ∈ decl.constructors.zip branches, ∀ code, go pair = some code → occurrences index code = 0 := by
        rintro ⟨types, body⟩ mem code eq
        cases part : compile decls library budget group body <;> simp [go, part] at eq
        subst code; exact noLams (arms decl lookup (types, body) mem part)
      simp only [lookup] at built
      change (guard (decl.constructors.length == branches.length) : Option Unit).bind (fun _ =>
        ((decl.constructors.zip branches).mapM go).bind (fun handlers =>
          (compile decls library budget group test).bind (fun head =>
            some (handlers.foldl Term.app head)))) = some term at built
      cases check : (guard (decl.constructors.length == branches.length) : Option Unit) <;>
        rw [check] at built
      · cases built
      cases mapped : (decl.constructors.zip branches).mapM go <;> rw [mapped] at built
      · cases built
      cases head : compile decls library budget group test <;> rw [head] at built
      · cases built
      cases built
      exact noApps (selector head) (noMapped mapped absent)

theorem functionReadback {decls library ann dom family params tag args body fuel actual outTag budget term}
    (children : ∀ value ∈ args, Fragment decls value) (syntaxOK : Repeated decls family 0 body)
    (unused : ∀ value ∈ args, Avoids decls 0 value)
    (done : force library fuel (.delay none (.bind ann (.lam dom body)
      (.app (.var 0) (.con family params tag args))) []) = some (.con actual outTag []))
    (built : compile decls library budget none (.bind ann (.lam dom body)
      (.app (.var 0) (.con family params tag args))) = some term) :
    ∃ expected, encode decls (.con actual outTag []) = some expected ∧ ReadsBack (share term) expected :=
  readback (functionMatch children syntaxOK (fun _ _ _ eq => (Avoids.con unused).compiled eq)) done built

namespace RepeatedField

open _root_.LSL.Source.Scott.Examples

def program (flag : Bool) := Expr.bind (.data 0 []) (bit flag)
  (.casesOnData (.con 1 [] 0 [.var 0]) (.data 0 [])
    [.casesOnData (.var 0) (.data 0 []) [.var 0, .var 0] 0] 1)

theorem verified (flag : Bool) {budget term}
    (built : compile decls [] budget none (program flag) = some term) :
    ∃ expected, encode decls (.con 0 (if flag then 0 else 1) []) = some expected ∧ ReadsBack (share term) expected := by
  refine fragmentReadback (fuel := 10) ?_ ?_ built
  · refine .bind ?_ (.direct ?_ ?_)
    · cases flag <;> exact .con ..
    · intro value mem; simp at mem; subst value; exact .var _
    · intro body mem; simp at mem; subst body
      refine .enum (.var _) ?_ ?_
      · intro decl hit types mem
        change some _ = some decl at hit
        cases hit
        simpa using mem
      · intro branch mem; simp at mem; subst branch; exact .var _
  · cases flag <;> rfl

def throughLookup (flag : Bool) := Expr.bind (.data 0 []) (bit flag)
  (.bind (.data 1 []) (.con 1 [] 0 [.var 0])
    (.casesOnData (.var 0) (.data 0 []) [.casesOnData (.var 0) (.data 0 []) [.var 0, .var 0] 0] 1))

theorem lookupVerified (flag : Bool) {budget term}
    (built : compile decls [] budget none (throughLookup flag) = some term) :
    ∃ expected, encode decls (.con 0 (if flag then 0 else 1) []) = some expected ∧ ReadsBack (share term) expected := by
  refine fragmentReadback (fuel := 10) ?_ ?_ built
  · refine .bind ?_ (.letMatch ?_ ?_)
    · cases flag <;> exact .con ..
    · intro value mem; simp at mem; subst value; exact .var _
    · intro body mem; simp at mem; subst body
      refine .enum (.var _) ?_ ?_
      · intro decl hit types mem
        change some _ = some decl at hit
        cases hit
        simpa using mem
      · intro branch mem; simp at mem; subst branch; exact .var _
  · cases flag <;> rfl

theorem lookupCompiles (flag : Bool) : ∃ term, compile decls [] 10 none (throughLookup flag) = some term := by
  cases flag <;> exact ⟨_, rfl⟩

def again : Nat → Nat → Expr
  | 0, index => .var index
  | depth + 1, index => .casesOnData (.var (index + 1)) (.data 0 []) [again depth (index + 1)] 1

def nested (flag : Bool) (depth : Nat) := Expr.bind (.data 1 []) (.con 1 [] 0 [bit flag])
  (.casesOnData (.var 0) (.data 0 []) [again depth 0] 1)

private theorem inspectBox {index body} (inner : Repeated decls 1 (index + 1) body) :
    Repeated decls 1 index (.casesOnData (.var index) (.data 0 []) [body] 1) := by
  apply Repeated.inspect
  intro selected arm decl types picked lookup layout
  cases selected with
  | succ selected => simp at picked
  | zero => cases picked; cases lookup; cases layout; exact inner

private theorem againSyntax (depth index : Nat) : Repeated decls 1 (index + 1) (again depth index) := by
  induction depth generalizing index with
  | zero => exact .finish (.var index)
  | succ depth ih => exact inspectBox (ih (index + 1))

private theorem againEval (flag : Bool) (depth index : Nat) (captured env : List Thunk)
  (first : env[index]? = some (.delay none (bit flag) captured))
  (box : env[index + 1]? = some (.delay none (.con 1 [] 0 [bit flag]) captured)) :
    force [] (depth + 3) (.delay none (again depth index) env) =
      some (.con 0 (if flag then 0 else 1) []) := by
  induction depth generalizing index env with
  | zero => rw [again, force.eq_def]; simp [first, force, bit]
  | succ depth ih =>
    have tested : force [] (depth + 3) (.delay none (.var (index + 1)) env) =
        some (.con 1 0 [.delay none (bit flag) captured]) := by
      rw [force.eq_def]; simp [box, force]
    rw [again, force.eq_def]
    simp [tested, guard]
    exact ih (index + 1) (.delay none (bit flag) captured :: env) first box

theorem nestedVerified (flag : Bool) (depth : Nat) {budget term}
    (built : compile decls [] budget none (nested flag depth) = some term) :
    ∃ expected, encode decls (.con 0 (if flag then 0 else 1) []) = some expected ∧ ReadsBack (share term) expected := by
  refine repeatedReadback (fuel := depth + 5) ?_ (inspectBox (againSyntax depth 0)) ?_ built
  · intro value mem; simp at mem; subst value; exact .con ..
  · exact againEval flag depth 0 [] [.delay none (bit flag) [], .delay none (.con 1 [] 0 [bit flag]) []] rfl rfl

private theorem compileBoxArm {budget index body code}
    (built : compile decls [] (budget + 1) none body = some code) :
    ∃ term, compile decls [] (budget + 2) none
      (.casesOnData (.var index) (.data 0 []) [body] 1) = some term := by
  have test : compile decls [] (budget + 1) none (.var index) = some (.var index []) := rfl
  rw [compile.eq_def]
  unfold decls at built test ⊢
  simp [guard, List.mapM_cons, built, test]

private theorem bodyCompiles (depth : Nat) :
    ∃ term, compile decls [] (depth + 2) none
      (.casesOnData (.var 0) (.data 0 []) [again depth 0] 1) = some term := by
  have part (num index : Nat) : ∃ code, compile decls [] (num + 1) none (again num index) = some code := by
    induction num generalizing index with
    | zero => exact ⟨_, rfl⟩
    | succ num ih =>
      obtain ⟨_, built⟩ := ih (index + 1)
      exact compileBoxArm (index := index + 1) built
  obtain ⟨_, built⟩ := part depth 0
  exact compileBoxArm (index := 0) built

theorem nestedCompiles (flag : Bool) (depth : Nat) :
    ∃ term, compile decls [] (depth + 3) none (nested flag depth) = some term := by
  obtain ⟨_, arm⟩ := bodyCompiles depth
  unfold nested
  rw [compile.eq_def]
  simp only [arm, Option.pure_def]
  cases flag <;> exact ⟨_, rfl⟩

def worker (depth : Nat) := Expr.lam (.data 1 [])
  (.casesOnData (.var 0) (.data 0 []) [again depth 0] 1)

def applied (flag : Bool) (depth : Nat) := Expr.bind (.arr (.data 1 []) (.data 0 []))
  (worker depth) (.app (.var 0) (.con 1 [] 0 [bit flag]))

theorem appliedCompiles (flag : Bool) (depth : Nat) :
    ∃ term, compile decls [] (depth + 4) none (applied flag depth) = some term := by
  obtain ⟨code, arm⟩ := bodyCompiles depth
  have compiled : compile decls [] (depth + 3) none (worker depth) = some (.lam .o code) := by
    unfold worker; rw [compile.eq_def]; simp [arm]
  unfold applied
  rw [compile.eq_def]
  simp only [compiled, Option.pure_def]
  cases flag <;> exact ⟨_, rfl⟩

theorem appliedVerified (flag : Bool) (depth : Nat) {budget term}
    (built : compile decls [] budget none (applied flag depth) = some term) :
    ∃ expected, encode decls (.con 0 (if flag then 0 else 1) []) = some expected ∧ ReadsBack (share term) expected := by
  refine functionReadback (fuel := depth + 6) ?_ (inspectBox (againSyntax depth 0)) ?_ ?_ built
  · intro value mem; simp at mem; subst value; exact .con ..
  · intro value mem; simp at mem; subst value; exact .con (by simp)
  · let captured := [Thunk.delay none (worker depth) []]
    exact againEval flag depth 0 captured
      [.delay none (bit flag) captured, .delay none (.con 1 [] 0 [bit flag]) captured] rfl rfl

theorem equalRankReadback : ReadsBack (share EqualRank.plain) (.lam (.lam (.var 1))) := by
  obtain ⟨expected, encoded, reads⟩ := appliedVerified true 1 EqualRank.compiled
  rw [encode] at encoded
  change some (Tm.lam (.lam (.var 1))) = some expected at encoded
  cases encoded; exact reads

end RepeatedField
end Fields
end LSL.Source.Scott.EvalPrefix
