import Formalization.Excursion

namespace LSL.Source.Scott.BoxRoute

def box (value : Term) := Term.app (constructor 1 0 1) value
def handler (a : Addr) : Addr := .fn :: .body :: .body :: .fn :: a
def field (a : Addr) : Addr := .arg :: .body :: .body :: .fn :: a
def frame (a : Addr) (suspended : Exit) := Exit.mk (field a) [suspended]
def request (a : Addr) (suspended : Exit) (tail : List Item) : List Item :=
  .p (.mk (handler a) []) :: .p suspended :: tail

private theorem sub (t : Term) (a : Addr) (dir : Dir) :
    t.sub (dir :: a) = (t.sub a).bind (·.child dir) := rfl

section
variable {t value : Term} {a : Addr} (node : t.sub a = some (box value))
include node

theorem enter (suspended : Exit) (input : List Item) (log : List Exit) (hist : List Addr) :
    stop t 6 ⟨.down a, request a suspended input, log, handler a :: hist⟩ =
      .next ⟨.down (.arg :: a), input, frame a suspended :: log, field a :: hist⟩ := by
  have shape : t.sub a = some (.app (.lam .o (.lam .o (.app (.var 0 []) (.var 1 [])))) value) := node
  simp [stop, pstep, request, frame, handler, field, sub, shape, Term.child, binderOf, binder,
    popNewest, Exit.occ, Exit.saved, argDepth]

theorem leave (suspended : Exit) (output : List Item) (log : List Exit) (hist active : List Addr)
  (pop : popNewest t (.fn :: a) active = some (field a, hist)) :
  stop t 6 ⟨.up (.arg :: a), output, frame a suspended :: log, active⟩ =
      .next ⟨.up a, request a suspended output, log, handler a :: hist⟩ := by
  have shape : t.sub a = some (.app (.lam .o (.lam .o (.app (.var 0 []) (.var 1 [])))) value) := node
  simp [stop, pstep, request, frame, handler, field, sub, shape, Term.child, binderOf, binder,
    pop, Exit.occ, Exit.saved, argDepth]

end

structure Port where
  tape : List Item
  active : List Addr

def Local (t : Term) (a : Addr) (port : Port) : Prop :=
  ∀ o ∈ port.active, ∀ b, binderOf t o = some b → a <:+ b

structure Route (t : Term) (a : Addr) (input output : Port) : Prop where
  start : Local t a input
  finish : Local t a output
  run : ∀ log hist, ∃ more, PReach t ⟨.down a, input.tape, log, input.active ++ hist⟩
    ⟨.up a, output.tape, log, more⟩ ∧ SameStacks t (output.active ++ hist) more

def wrap (a : Addr) (suspended : Exit) (port : Port) : Port :=
  ⟨request a suspended port.tape, handler a :: port.active⟩

private theorem join {t s mid last} (first : PReach t s mid) (second : PReach t mid last) :
    PReach t s last := by
  induction first with
  | refl => exact second
  | head step _ ih => exact .head step (ih second)

private theorem skip_deeper {t a xs o} (hit : binderOf t o = some a)
  (inside : ∀ x ∈ xs, binderOf t x ≠ some a)
  (hist : List Addr) : popNewest t a (xs ++ o :: hist) = some (o, xs ++ hist) := by
  induction xs with
  | nil => simp [popNewest, hit]
  | cons x xs ih =>
    have miss := inside x (by simp)
    simp [popNewest, miss, ih (fun y mem => inside y (by simp [mem]))]

private theorem push {t xs ys} (eq : SameStacks t xs ys) (o : Addr) : SameStacks t (o :: xs) (o :: ys) := by
  intro b
  by_cases hit : binderOf t o = some b
  · rw [boundBy_cons_of hit, boundBy_cons_of hit, eq]
  · rw [boundBy_cons_ne hit, boundBy_cons_ne hit, eq]

private theorem commute {t a o xs} (hit : binderOf t o = some a)
    (inside : ∀ x ∈ xs, binderOf t x ≠ some a) (hist : List Addr) :
    SameStacks t (xs ++ o :: hist) (o :: (xs ++ hist)) := by
  intro b
  by_cases eq : b = a
  · subst b
    have empty : boundBy t a xs = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x mem
      obtain ⟨present, bound⟩ := List.mem_filter.mp mem
      exact inside x present (of_decide_eq_true bound)
    rw [boundBy_append, boundBy_cons_of hit, boundBy_cons_of hit, boundBy_append, empty]
    rfl
  · have miss : binderOf t o ≠ some b := by simp [hit, Ne.symm eq]
    rw [boundBy_append, boundBy_cons_ne miss, boundBy_cons_ne miss, boundBy_append]

theorem Route.protect {t a input output o b} (route : Route t a input output)
    (hit : binderOf t o = some b) (outside : ¬ a <:+ b) (log : List Exit) (hist : List Addr) :
    ∃ active rest, PReach t ⟨.down a, input.tape, log, o :: (input.active ++ hist)⟩
      ⟨.up a, output.tape, log, active⟩ ∧ popNewest t b active = some (o, rest) ∧
      SameStacks t (output.active ++ hist) rest := by
  have deeper {port} (inside : Local t a port) : ∀ x ∈ port.active, binderOf t x ≠ some b :=
    fun x mem bound => outside (inside x mem b bound)
  obtain ⟨more, run, stacks⟩ := route.run log (o :: hist)
  obtain ⟨actual, middle, eq⟩ := replay run (commute hit (deeper route.start) hist)
  have final : SameStacks t (output.active ++ o :: hist) actual := fun c => (stacks c).trans (eq c)
  obtain ⟨rest, pop, remain⟩ := final.pop (skip_deeper hit (deeper route.finish) hist)
  exact ⟨actual, rest, middle, pop, remain⟩

theorem Route.boxed {t value a input output} (child : Route t (.arg :: a) input output)
    (node : t.sub a = some (box value)) (suspended : Exit) :
    Route t a (wrap a suspended input) (wrap a suspended output) := by
  have shape : t.sub a = some (.app (.lam .o (.lam .o (.app (.var 0 []) (.var 1 [])))) value) := node
  have hit : binderOf t (field a) = some (.fn :: a) := by simp [binderOf, field, sub, shape, Term.child, binder]
  have lift {port} (inside : Local t (.arg :: a) port) : Local t a (wrap a suspended port) := by
    intro o mem b bound
    rcases List.mem_cons.mp mem with rfl | tail
    · simp [binderOf, handler, sub, shape, Term.child, binder] at bound
      subst b; exact ⟨[.body, .fn], rfl⟩
    · exact (List.suffix_cons .arg a).trans (inside o tail b bound)
  refine ⟨lift child.start, lift child.finish, ?_⟩
  intro log hist
  have first := stop_reach (enter node suspended input.tape log (input.active ++ hist))
  have outside : ¬ (.arg :: a) <:+ (.fn :: a) := fun h => by cases h.eq_of_length rfl
  obtain ⟨actual, rest, middle, pop, remain⟩ := child.protect hit outside (frame a suspended :: log) hist
  have last := stop_reach (leave node suspended output.tape log rest actual pop)
  exact ⟨_, join first (join middle last), push remain (handler a)⟩

theorem Route.restore {t a input output s log hist last} (route : Route t a input output)
    (before : PReach t s ⟨.down a, input.tape, log, input.active ++ hist⟩)
    (after : PReach t ⟨.up a, output.tape, log, output.active ++ hist⟩ last)
    (agree : Agree t last) : Restores t s := by
  obtain ⟨more, middle, stacks⟩ := route.run log hist
  obtain ⟨actual, finish, eq⟩ := replay after stacks
  have endAgree : Agree t {last with hist := actual} := fun b => (eq b).symm.trans (agree b)
  have nonempty {start stop : PState} (run : PReach t start stop) (diff : start.pos ≠ stop.pos)
      (rest : PReach t stop {last with hist := actual}) : Restores t start := by
    cases run with
    | refl => exact False.elim (diff rfl)
    | head step tail => exact ⟨_, _, step, join tail rest, endAgree⟩
  cases before with
  | refl => exact nonempty middle (by simp) finish
  | head step tail => exact ⟨_, _, step, join tail (join middle finish), endAgree⟩

def Implements (decls : List DataDecl) (library : List Group) (group : Option Nat) (expr : Expr)
    (input output : Addr → Port) : Prop :=
  ∀ fuel term, compile decls library fuel group expr = some term →
    ∀ t a, t.sub a = some term → Route t a (input a) (output a)

def under (suspended : Exit) (port : Addr → Port) (a : Addr) :=
  wrap a suspended (port (.arg :: a))

theorem Implements.boxed {decls library group expr input output family decl ty args}
    (child : Implements decls library group expr input output)
    (lookup : decls[family]? = some decl) (layout : decl.constructors = [[ty]]) (suspended : Exit) :
    Implements decls library group (.con family args 0 [expr]) (under suspended input) (under suspended output) := by
  intro fuel term built t a node
  cases fuel with
  | zero => cases built
  | succ fuel =>
    rw [compile.eq_def] at built
    cases eq : compile decls library fuel group expr with
    | none => simp [lookup, guard, List.mapM, List.mapM.loop, eq] at built
    | some value =>
      have shape : term = box value := by
        simp [lookup, layout, guard, List.mapM, List.mapM.loop, eq] at built
        exact built.symm
      subst term
      have subterm : t.sub (.arg :: a) = some value := by rw [sub, node]; rfl
      exact (child fuel value eq t _ subterm).boxed node suspended

def questions (tail : List Item) (_ : Addr) : Port := ⟨.q :: .q :: tail, []⟩

def answer (flag : Bool) (tail : List Item) (a : Addr) : Port :=
  let occ := Dir.body :: .body :: a
  let exit := Item.p (.mk occ [])
  ⟨if flag then exit :: tail else .q :: exit :: tail, [occ]⟩

theorem boolean {t a} (flag : Bool) (tail : List Item)
    (node : Term.sub t a = some (constructor 2 (if flag then 0 else 1) 0)) :
    Route t a (questions tail a) (answer flag tail a) ∧ Route t a (answer flag tail a) (questions tail a) := by
  have empty : Local t a (questions tail a) := by simp [Local, questions]
  have shape : t.sub a = some (.lam .o (.lam .o (.var (if flag then 1 else 0) []))) := by
    cases flag <;> exact node
  have inside : Local t a (answer flag tail a) := by
    intro o mem b bound
    obtain rfl : o = .body :: .body :: a := List.mem_singleton.mp mem
    cases flag <;> simp [binderOf, sub, shape, Term.child, binder] at bound <;> subst b
    · exact List.suffix_cons .body a
    · exact ⟨[], rfl⟩
  refine ⟨⟨empty, inside, ?_⟩, ⟨inside, empty, ?_⟩⟩
  all_goals
    intro log hist
    refine ⟨_, stop_reach (n := if flag then 3 else 4) ?_, fun _ => rfl⟩
    cases flag <;> simp [stop, pstep, questions, answer, sub, shape, Term.child, binder, binderOf,
      argDepth, popNewest, Exit.occ, Exit.saved]

def matchBox (value body : Term) := Term.app (box value) (.lam .o body)
def arm (a : Addr) : Addr := .body :: .arg :: a
def token (a : Addr) := Exit.mk (handler (.fn :: a)) []
def target (a : Addr) : Addr := .body :: .fn :: .fn :: a

section
variable {t value body : Term} {a : Addr} (node : t.sub a = some (matchBox value body))
include node

theorem dispatch (input : List Item) (log : List Exit) (hist : List Addr) :
    stop t 10 ⟨.down a, input, log, hist⟩ =
      .next ⟨.down (arm a), input, token a :: log, handler (.fn :: a) :: hist⟩ := by
  have shape : t.sub a = some (.app (.app (.lam .o (.lam .o (.app (.var 0 []) (.var 1 [])))) value)
    (.lam .o body)) := node
  simp [stop, pstep, arm, token, handler, sub, shape, Term.child, binder, argDepth]

theorem collect (output : List Item) (log : List Exit) (active hist : List Addr)
    (pop : popNewest t (target a) active = some (handler (.fn :: a), hist)) :
    stop t 10 ⟨.up (arm a), output, token a :: log, active⟩ = .next ⟨.up a, output, log, hist⟩ := by
  have shape : t.sub a = some (.app (.app (.lam .o (.lam .o (.app (.var 0 []) (.var 1 [])))) value)
    (.lam .o body)) := node
  unfold target at pop
  simp [stop, pstep, arm, token, handler, sub, shape, Term.child, binder, binderOf, pop, Exit.occ, Exit.saved]

end
theorem Route.matched {t value body a input output} (branch : Route t (arm a) input output)
    (node : t.sub a = some (matchBox value body)) : Route t a input output := by
  have shape : t.sub a = some (.app (.app (.lam .o (.lam .o (.app (.var 0 []) (.var 1 [])))) value)
    (.lam .o body)) := node
  have hit : binderOf t (handler (.fn :: a)) = some (target a) := by
    simp [binderOf, handler, target, sub, shape, Term.child, binder]
  have lift {port} (inside : Local t (arm a) port) : Local t a port := by
    intro o mem b bound
    exact (show a <:+ arm a from ⟨[.body, .arg], rfl⟩).trans (inside o mem b bound)
  refine ⟨lift branch.start, lift branch.finish, ?_⟩
  intro log hist
  have first := stop_reach (dispatch node input.tape log (input.active ++ hist))
  have outside : ¬ arm a <:+ target a := by
    rintro ⟨pre, eq⟩
    have count := congrArg argDepth eq
    simp [target, arm, argDepth, List.count_append] at count
    omega
  obtain ⟨active, rest, middle, pop, remain⟩ := branch.protect hit outside
    (token a :: log) hist
  have last := stop_reach (collect node output.tape log active rest pop)
  exact ⟨_, join first (join middle last), remain⟩

def slot (a : Addr) : Addr := .arg :: .fn :: a
def slotLog (a : Addr) (log : List Exit) := frame (.fn :: a) (.mk (arm a) []) :: log

section
variable {t value : Term} {a : Addr} (node : t.sub a = some (matchBox value (.var 0 [])))
include node

theorem projectIn (input : List Item) (log : List Exit) (hist : List Addr) :
    PReach t ⟨.down a, input, log, hist⟩
      ⟨.down (slot a), input, slotLog a log, field (.fn :: a) :: arm a :: hist⟩ := by
  refine join (stop_reach (dispatch node input log hist)) (stop_reach (n := 8) ?_)
  have shape : t.sub a = some (.app (.app (.lam .o (.lam .o (.app (.var 0 []) (.var 1 [])))) value)
    (.lam .o (.var 0 []))) := node
  simp [stop, pstep, arm, slot, slotLog, frame, field, token, handler, sub, shape, Term.child,
    binder, binderOf, popNewest, argDepth, Exit.occ, Exit.saved]

theorem projectOut (output : List Item) (log : List Exit) {active mid hist : List Addr}
    (first : popNewest t (.fn :: .fn :: a) active = some (field (.fn :: a), mid))
    (second : popNewest t (.arg :: a) mid = some (arm a, hist)) :
    PReach t ⟨.up (slot a), output, slotLog a log, active⟩ ⟨.up a, output, log, hist⟩ := by
  have shape : t.sub a = some (.app (.app (.lam .o (.lam .o (.app (.var 0 []) (.var 1 [])))) value)
    (.lam .o (.var 0 []))) := node
  have hit : binderOf t (handler (.fn :: a)) = some (target a) := by
    simp [binderOf, handler, target, sub, shape, Term.child, binder]
  have pop : popNewest t (target a) (handler (.fn :: a) :: hist) = some (handler (.fn :: a), hist) := by
    simp [popNewest, hit]
  refine join (stop_reach (n := 8) ?_) (stop_reach (collect node output log _ hist pop))
  simp [stop, pstep, arm, slot, slotLog, frame, field, token, handler, sub, shape, Term.child,
    binder, binderOf, first, second, popNewest, argDepth, Exit.occ, Exit.saved]

end
theorem Route.projected {t value a input output} (child : Route t (slot a) input output)
    (node : t.sub a = some (matchBox value (.var 0 []))) : Route t a input output := by
  have shape : t.sub a = some (.app (.app (.lam .o (.lam .o (.app (.var 0 []) (.var 1 [])))) value)
    (.lam .o (.var 0 []))) := node
  have fieldHit : binderOf t (field (.fn :: a)) = some (.fn :: .fn :: a) := by
    simp [binderOf, field, sub, shape, Term.child, binder]
  have armHit : binderOf t (arm a) = some (.arg :: a) := by
    simp [binderOf, arm, sub, shape, Term.child, binder]
  have outside : ¬ slot a <:+ (.fn :: .fn :: a) := fun h => by cases h.eq_of_length rfl
  have clear {port} (inside : Local t (slot a) port) : ∀ x ∈ port.active, binderOf t x ≠ some (.arg :: a) := by
    intro x mem bound
    have len := (inside x mem _ bound).length_le
    simp [slot] at len
    omega
  have lift {port} (inside : Local t (slot a) port) : Local t a port :=
    fun o mem b bound => (show a <:+ slot a from ⟨[.arg, .fn], rfl⟩).trans (inside o mem b bound)
  refine ⟨lift child.start, lift child.finish, ?_⟩
  intro log hist
  obtain ⟨active, mid, run, pop, stacks⟩ := child.protect fieldHit outside (slotLog a log) (arm a :: hist)
  obtain ⟨actual, middle, eq⟩ := replay run (push (commute armHit (clear child.start) hist) (field (.fn :: a)))
  obtain ⟨next, first, remain⟩ := eq.pop pop
  have final : SameStacks t (output.active ++ arm a :: hist) next := fun b => (stacks b).trans (remain b)
  obtain ⟨rest, second, result⟩ := final.pop (skip_deeper armHit (clear child.finish) hist)
  exact ⟨rest, join (projectIn node input.tape log _) (join middle (projectOut node output.tape log first second)), result⟩

theorem Implements.projected {decls library group expr input output family decl ty args result}
    (child : Implements decls library group expr input output)
    (lookup : decls[family]? = some decl) (layout : decl.constructors = [[ty]]) :
    Implements decls library group (.casesOnData (.con family args 0 [expr]) result [.var 0] family)
      (fun a => input (slot a)) (fun a => output (slot a)) := by
  intro fuel term built t a node
  cases fuel with
  | zero => cases built
  | succ fuel =>
    rw [compile.eq_def] at built
    cases fuel with
    | zero => simp [compile, lookup, guard] at built
    | succ fuel =>
      simp only [lookup, List.zip, List.mapM, List.mapM.loop, compile.eq_def _ _ (fuel + 1)] at built
      cases eq : compile decls library fuel group expr with
      | none => simp [guard, eq] at built
      | some value =>
        have shape : term = matchBox value (.var 0 []) := by
          simp [layout, guard, List.mapM.loop, eq] at built
          exact built.symm
        subst term
        have subterm : t.sub (slot a) = some value := by rw [slot, sub, sub, node]; rfl
        exact (child fuel value eq t _ subterm).projected node

theorem bit_routes (library : List Group) (group : Option Nat) (flag : Bool) (tail : List Item) :
    Implements Examples.decls library group (Examples.bit flag) (questions tail) (answer flag tail) ∧
    Implements Examples.decls library group (Examples.bit flag) (answer flag tail) (questions tail) := by
  have shape {fuel term} (built : compile Examples.decls library fuel group (Examples.bit flag) = some term) :
      term = constructor 2 (if flag then 0 else 1) 0 := by
    cases fuel with
    | zero => cases built
    | succ => cases flag <;> exact (Option.some.inj built).symm
  constructor
  · intro fuel term built t a node
    rw [shape built] at node
    exact (boolean flag tail node).1
  · intro fuel term built t a node
    rw [shape built] at node
    exact (boolean flag tail node).2

def callbackBox : Addr := [.arg, .fn, .body, .fn]

theorem callback_routes (suspended : Exit) (tail : List Item) :
    let input := under suspended (questions tail) callbackBox
    let output := under suspended (answer true tail) callbackBox
    Route Callback.plain callbackBox input output ∧ Route Callback.plain callbackBox output input := by
  have node : Callback.plain.sub callbackBox = some (box (constructor 2 0 0)) := rfl
  have child : Callback.plain.sub (.arg :: callbackBox) = some (constructor 2 0 0) := rfl
  obtain ⟨forward, backward⟩ := boolean true tail child
  exact ⟨forward.boxed node suspended, backward.boxed node suspended⟩

end LSL.Source.Scott.BoxRoute
