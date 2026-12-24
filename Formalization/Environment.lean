import Formalization.Control

namespace LSL.Source.Scott.Environment

structure Port where
  tape : List Item
  log : List Exit
  hist : List Addr

def atPos (pos : Pos) (port : Port) : PState := ⟨pos, port.tape, port.log, port.hist⟩

def Route (t : Term) (addr : Addr) (input output : Port) : Prop :=
  PReach t (atPos (.down addr) input) (atPos (.up addr) output)

theorem Route.frame {t addr input output} (run : Route t addr input output) (tail older) :
    Route t addr ⟨input.tape ++ tail, input.log, input.hist ++ older⟩
      ⟨output.tape ++ tail, output.log, output.hist ++ older⟩ :=
  Control.reach_frame run tail older

private theorem join {t first mid last} (left : PReach t first mid) (right : PReach t mid last) :
    PReach t first last := by
  induction left with
  | refl => exact right
  | head step _ ih => exact .head step (ih right)

def pushed (occ : Addr) (saved : List Exit) (port : Port) : Port :=
  ⟨.p ⟨occ, saved⟩ :: port.tape, port.log, occ :: port.hist⟩

def under (saved : List Exit) (port : Port) : Port :=
  {port with log := saved ++ port.log}

def Supply (t : Term) (binderAddr occ : Addr) (saved : List Exit) (input output : Port) : Prop :=
  PReach t (atPos (.up binderAddr) (pushed occ saved input))
    (atPos (.down binderAddr) (pushed occ saved output))

theorem capturedWith {t : Term} {occ index binderAddr ann body saved input output active}
    (node : t.sub occ = some (.var index [])) (bound : binder occ index = .inr binderAddr)
    (lam : t.sub binderAddr = some (.lam ann body))
    (depth : List.length saved = argDepth occ - argDepth binderAddr)
    (supply : PReach t (atPos (.up binderAddr) (pushed occ saved input))
      (atPos (.down binderAddr) {pushed occ saved output with hist := active}))
    (pop : popNewest t binderAddr active = some (occ, output.hist)) :
    Route t occ (under saved input) (under saved output) := by
  have hit : binderOf t occ = some binderAddr := by simp [binderOf, node, bound]
  refine .head ?_ (join supply (.head ?_ .refl))
  · simp [atPos, under, pushed, pstep, node, bound, ← depth]
  · simp [atPos, under, pushed, pstep, lam, hit, pop, Exit.occ, Exit.saved]

theorem captured {t : Term} {occ index binderAddr ann body saved input output}
    (node : t.sub occ = some (.var index [])) (bound : binder occ index = .inr binderAddr)
    (lam : t.sub binderAddr = some (.lam ann body))
    (depth : List.length saved = argDepth occ - argDepth binderAddr)
    (supply : Supply t binderAddr occ saved input output) :
    Route t occ (under saved input) (under saved output) := by
  refine capturedWith node bound lam depth (active := occ :: output.hist) supply ?_
  simp [popNewest, binderOf, node, bound]

def argument (occ : Addr) (saved : List Exit) (port : Port) : Port :=
  ⟨port.tape, ⟨occ, saved⟩ :: port.log, occ :: port.hist⟩

theorem applied {t root occ saved input output}
    (route : Route t (.arg :: root) (argument occ saved input) (argument occ saved output)) :
    Supply t (.fn :: root) occ saved input output := by
  exact .head rfl (join route (.head rfl .refl))

def fnAt (root : Addr) : Nat → Addr
  | 0 => root
  | count + 1 => .fn :: fnAt root count

def ask (count : Nat) (port : Port) : Port :=
  {port with tape := List.replicate count .q ++ port.tape}

private theorem sub (t : Term) (edge addr) : t.sub (edge :: addr) =
    (t.sub addr).bind (fun part => part.child edge) := rfl

theorem descend {t : Term} {root head args}
    (node : t.sub root = some (List.foldl Term.app head args)) (port : Port) :
    t.sub (fnAt root args.length) = some head ∧
    PReach t (atPos (.down root) port) (atPos (.down (fnAt root args.length)) (ask args.length port)) := by
  induction args generalizing head with
  | nil => exact ⟨node, .refl⟩
  | cons arg rest ih =>
    obtain ⟨parent, run⟩ := ih (head := .app head arg) node
    simp only [List.length_cons, fnAt]
    refine ⟨by rw [sub, parent]; rfl, join run (.head ?_ .refl)⟩
    simp [atPos, pstep, parent, ask, List.replicate_succ]

theorem ascend (t : Term) (root : Addr) (count : Nat) (port : Port) :
    PReach t (atPos (.up (fnAt root count)) (ask count port)) (atPos (.up root) port) := by
  induction count with
  | zero => exact .refl
  | succ count ih =>
    refine .head ?_ ih
    simp [atPos, fnAt, ask, List.replicate_succ, pstep]

def request (token : Exit) (port : Port) : Port := {port with tape := .p token :: port.tape}
def armEnv (token : Exit) (port : Port) : Port := {port with log := token :: port.log}

theorem eliminate {t : Term} {root test before handler after token input output entered leaving}
    (node : t.sub root = some (List.foldl Term.app test (before ++ handler :: after)))
    (forward : Route t (fnAt (.fn :: fnAt root after.length) before.length)
      (ask before.length (ask 1 (ask after.length input))) (ask before.length (request token entered)))
    (branch : Route t (.arg :: fnAt root after.length) (armEnv token entered) (armEnv token leaving))
    (backward : Route t (fnAt (.fn :: fnAt root after.length) before.length)
      (ask before.length (request token leaving)) (ask before.length (ask 1 (ask after.length output)))) :
    Route t root input output := by
  rw [List.foldl_append, List.foldl_cons] at node
  obtain ⟨app, down⟩ := descend node input
  have previous : t.sub (.fn :: fnAt root after.length) = some (before.foldl Term.app test) := by
    rw [sub, app]; rfl
  have start := (descend previous (ask 1 (ask after.length input))).2
  have finish := (descend previous (request token leaving)).2
  refine join down (.head ?_ (join start (join forward ?_)))
  · simp [atPos, pstep, app, ask]
  refine join (ascend t _ before.length (request token entered)) (.head rfl (join branch ?_))
  refine .head rfl (join finish (join backward ?_))
  exact join (ascend t _ before.length (ask 1 (ask after.length output)))
    (.head rfl (ascend t root after.length output))

def bodyAt : Nat → Addr → Addr
  | 0, root => root
  | count + 1, root => bodyAt count (.body :: root)

theorem enterFields {t : Term} {root count body}
    (node : t.sub root = some (lambdas count body)) (port : Port) :
    t.sub (bodyAt count root) = some body ∧
    PReach t (atPos (.down root) (ask count port)) (atPos (.down (bodyAt count root)) port) := by
  induction count generalizing root with
  | zero => exact ⟨node, .refl⟩
  | succ count ih =>
    obtain ⟨inner, run⟩ := ih (root := .body :: root) (by rw [sub, node]; rfl)
    refine ⟨inner, .head ?_ run⟩
    simp [atPos, ask, List.replicate_succ, pstep, node, lambdas]

theorem leaveFields (t : Term) (root count) (port : Port) :
    PReach t (atPos (.up (bodyAt count root)) port) (atPos (.up root) (ask count port)) := by
  induction count generalizing root with
  | zero => exact .refl
  | succ count ih =>
    refine join (ih (.body :: root)) (.head ?_ .refl)
    simp [atPos, ask, List.replicate_succ, pstep]

theorem handlerRoute {t : Term} {root count body input output}
    (node : t.sub root = some (lambdas count body))
    (branch : Route t (bodyAt count root) input output) :
    Route t root (ask count input) (ask count output) :=
  join (enterFields node input).2 (join branch (leaveFields t root count output))

def fieldQuery (earlier index : Nat) (token : Exit) (occ : Addr) (saved : List Exit) (port : Port) :=
  ask earlier (request token (ask index (pushed occ saved port)))

theorem pattern {t : Term} {root test before index rest occ varIndex token saved input output active}
    (node : t.sub root = some (.app (List.foldl Term.app test before) (lambdas index (.lam .o rest))))
    (use : t.sub occ = some (.var varIndex []))
    (bound : binder occ varIndex = .inr (bodyAt index (.arg :: root)))
    (depth : List.length saved = argDepth occ - argDepth (bodyAt index (.arg :: root)))
    (field : Route t (fnAt (.fn :: root) before.length)
      (fieldQuery before.length index token occ saved input)
      {fieldQuery before.length index token occ saved output with hist := active})
    (pop : popNewest t (bodyAt index (.arg :: root)) active = some (occ, output.hist)) :
    Route t occ (under saved (armEnv token input)) (under saved (armEnv token output)) := by
  have arm : t.sub (.arg :: root) = some (lambdas index (.lam .o rest)) := by rw [sub, node]; rfl
  have prev : t.sub (.fn :: root) = some (before.foldl Term.app test) := by rw [sub, node]; rfl
  have back := enterFields arm {pushed occ saved (armEnv token output) with hist := active}
  refine capturedWith use bound back.1 depth (active := active) ?_ pop
  refine join (leaveFields t (.arg :: root) index (pushed occ saved (armEnv token input))) ?_
  refine .head rfl (join (descend prev (request token (ask index (pushed occ saved input)))).2 ?_)
  exact join field (join (ascend t _ before.length {request token (ask index (pushed occ saved output)) with hist := active})
    (.head rfl back.2))

def armAt (root : Addr) (later : Nat) : Addr := .arg :: fnAt root later
def testAt (root : Addr) (earlier later : Nat) : Addr := fnAt (.fn :: fnAt root later) earlier
def inspect (earlier later : Nat) (port : Port) := ask earlier (ask 1 (ask later port))
def answer (earlier arity : Nat) (token : Exit) (port : Port) :=
  ask earlier (request token (ask arity port))

theorem armSub {t : Term} {root test before handler after}
    (node : t.sub root = some (List.foldl Term.app test (before ++ handler :: after))) :
    t.sub (armAt root after.length) = some handler := by
  rw [List.foldl_append, List.foldl_cons] at node
  have app := (descend node ⟨[], [], []⟩).1
  rw [armAt, sub, app]; rfl

theorem selectedBody {t : Term} {root test before arity body after token input output entered leaving}
    (node : t.sub root = some (List.foldl Term.app test (before ++ lambdas arity body :: after)))
    (forward : Route t (testAt root before.length after.length)
      (inspect before.length after.length input) (answer before.length arity token entered))
    (branch : Route t (bodyAt arity (armAt root after.length))
      (armEnv token entered) (armEnv token leaving))
    (backward : Route t (testAt root before.length after.length)
      (answer before.length arity token leaving) (inspect before.length after.length output)) :
    Route t root input output :=
  eliminate (entered := ask arity entered) (leaving := ask arity leaving) node forward
    (handlerRoute (armSub node) branch) backward

private theorem throughFields (arity : Nat) (addr : Addr) :
    binder (bodyAt arity addr) arity = binder addr 0 ∧
    argDepth (bodyAt arity addr) = argDepth addr := by
  have general (count : Nat) (base : Addr) (index : Nat) :
      binder (bodyAt count base) (index + count) = binder base index ∧
      argDepth (bodyAt count base) = argDepth base := by
    induction count generalizing base index with
    | zero => exact ⟨rfl, rfl⟩
    | succ count ih =>
      rw [show index + (count + 1) = index + 1 + count by omega]
      simpa [bodyAt, binder, argDepth] using ih (.body :: base) (index + 1)
  simpa using general arity addr 0

private theorem throughApps (count : Nat) (addr : Addr) :
    binder (fnAt addr count) 0 = binder addr 0 ∧ argDepth (fnAt addr count) = argDepth addr := by
  induction count with
  | zero => exact ⟨rfl, rfl⟩
  | succ count ih => simpa [fnAt, binder, argDepth] using ih

def occurrence (call : Addr) (later arity : Nat) :=
  bodyAt arity (armAt (.body :: .fn :: call) later)

theorem capturedArm {t : Term} {call test before arity after token entered leaving active}
    (lam : t.sub (.fn :: call) = some (.lam .o
      (List.foldl Term.app test (before ++ lambdas arity (.var arity []) :: after))))
    (value : Route t (.arg :: call)
      (argument (occurrence call after.length arity) [token] entered)
      {argument (occurrence call after.length arity) [token] leaving with hist := active})
    (pop : popNewest t (.fn :: call) active = some (occurrence call after.length arity, leaving.hist)) :
    Route t (occurrence call after.length arity) (armEnv token entered) (armEnv token leaving) := by
  have node : t.sub (.body :: .fn :: call) = some (List.foldl Term.app test
      (before ++ lambdas arity (.var arity []) :: after)) := by rw [sub, lam]; rfl
  have use := (enterFields (armSub node) entered).1
  have fields := throughFields arity (armAt (.body :: .fn :: call) after.length)
  have apps := throughApps after.length (.body :: .fn :: call)
  have bound : binder (occurrence call after.length arity) arity = .inr (.fn :: call) := by
    rw [occurrence, fields.1, armAt, binder, apps.1]; rfl
  refine capturedWith (input := entered) (output := leaving) (saved := [token])
    use bound lam ?_ (.head rfl (join value (.head rfl .refl))) pop
  rw [occurrence, fields.2, armAt]
  simp [argDepth] at apps ⊢
  omega

theorem mappedLength {α β : Type} {go : α → Option β} {xs ys}
    (eq : List.mapM go xs = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp at eq; simp [← eq]
  | cons value tail step =>
    cases hv : go value <;> cases ht : tail.mapM go <;> simp [List.mapM_cons, hv, ht] at eq
    subst ys; simp [step ht]

theorem mapAt {α β : Type} {go : α → Option β} {items : List α} {terms tag item}
    (selected : items[tag]? = some item) (built : items.mapM go = some terms) :
    ∃ before value after, terms = before ++ value :: after ∧ go item = some value ∧
      before.length = tag ∧ after.length = items.length - (tag + 1) := by
  induction items generalizing tag terms with
  | nil => simp at selected
  | cons head rest ih =>
    cases one : go head <;> cases more : rest.mapM go <;> simp [List.mapM_cons, one, more] at built
    subst terms
    rename_i first others
    cases tag with
    | zero =>
      simp at selected
      subst item
      exact ⟨[], first, others, rfl, one, rfl, by simp [mappedLength more]⟩
    | succ tag =>
      obtain ⟨before, value, after, eq, hit, len, remaining⟩ := ih (tag := tag) (by simpa using selected) more
      exact ⟨first :: before, value, after, by simp [eq], hit, by simp [len], by simp [remaining]⟩

theorem compiledCases {decls : List DataDecl} {library fuel group expr result branches family decl term}
    {tag : Nat} {types body}
    (lookup : decls[family]? = some decl)
    (selected : (decl.constructors.zip branches)[tag]? = some (types, body))
    (built : compile decls library (fuel + 1) group (.casesOnData expr result branches family) = some term) :
    ∃ test before code after, compile decls library fuel group expr = some test ∧
      compile decls library fuel group body = some code ∧
      term = List.foldl Term.app test (before ++ lambdas types.length code :: after) ∧
      before.length = tag ∧ after.length = decl.constructors.length - (tag + 1) := by
  let go := compile decls library fuel group
  let handler := fun (pair : List Ty × Expr) => do
    return lambdas pair.1.length (← go pair.2)
  rw [compile.eq_def] at built
  by_cases count : decl.constructors.length = branches.length
  · simp [lookup, guard, count] at built
    change ((decl.constructors.zip branches).mapM handler).bind (fun terms =>
      (go expr).bind (fun test => some (terms.foldl Term.app test))) = some term at built
    cases handlers : (decl.constructors.zip branches).mapM handler with
    | none => rw [handlers] at built; cases built
    | some terms =>
      rw [handlers] at built
      obtain ⟨before, value, after, eq, hit, len, remaining⟩ := mapAt selected handlers
      cases codeEq : go body <;> simp [handler, codeEq] at hit
      rename_i code
      subst value
      cases testEq : go expr with
      | none => simp [testEq] at built
      | some test =>
        refine ⟨test, before, code, after, testEq, codeEq, ?_, len, ?_⟩
        · simpa [testEq, eq] using built.symm
        · simpa [count] using remaining
  · simp [lookup, guard, count, failure, Alternative.failure] at built <;> cases built

def Implements (decls : List DataDecl) (library : List Group) (group : Option Nat)
    (expr : Expr) (t : Term) (addr : Addr) (input output : Port) : Prop :=
  ∀ fuel code, compile decls library fuel group expr = some code →
    t.sub addr = some code → Route t addr input output

theorem casesRoute {decls : List DataDecl} {library group expr result branches family decl}
    {tag : Nat} {types body t root token input output entered leaving}
    (lookup : decls[family]? = some decl)
    (selected : (decl.constructors.zip branches)[tag]? = some (types, body))
    (forward : Implements decls library group expr t (testAt root tag (decl.constructors.length - (tag + 1)))
      (inspect tag (decl.constructors.length - (tag + 1)) input) (answer tag types.length token entered))
    (branch : Implements decls library group body t
      (bodyAt types.length (armAt root (decl.constructors.length - (tag + 1))))
      (armEnv token entered) (armEnv token leaving))
    (backward : Implements decls library group expr t (testAt root tag (decl.constructors.length - (tag + 1)))
      (answer tag types.length token leaving) (inspect tag (decl.constructors.length - (tag + 1)) output)) :
    Implements decls library group (.casesOnData expr result branches family) t root input output := by
  intro fuel term built node
  cases fuel with
  | zero => cases built
  | succ fuel =>
    obtain ⟨test, before, code, after, compiled, arm, rfl, left, right⟩ := compiledCases lookup selected built
    rw [← right] at forward branch backward
    rw [← left] at forward backward
    have handler := armSub node
    have selector : t.sub (testAt root before.length after.length) = some test := by
      rw [List.foldl_append, List.foldl_cons] at node
      have app := (descend node input).1
      have prev : t.sub (.fn :: fnAt root after.length) = some (before.foldl Term.app test) := by
        rw [sub, app]; rfl
      exact (descend prev input).1
    exact selectedBody node (forward fuel test compiled selector)
      (branch fuel code arm (enterFields handler entered).1) (backward fuel test compiled selector)

theorem varRoute {decls library group t occ index binderAddr ann body saved input output}
    (bound : binder occ index = .inr binderAddr) (lam : Term.sub t binderAddr = some (.lam ann body))
    (depth : List.length saved = argDepth occ - argDepth binderAddr)
    (supply : Supply t binderAddr occ saved input output) :
    Implements decls library group (.var index) t occ (under saved input) (under saved output) := by
  intro fuel code built node
  cases fuel with
  | zero => cases built
  | succ fuel =>
    have eq : Term.var index [] = code := Option.some.inj built
    subst code
    exact captured node bound lam depth supply

namespace Projection

def selector (unused : Term) := Term.app (.app (constructor 3 1 2) unused) (constructor 2 0 0)
def term (left unused right : Term) := Term.app (.app (.app (selector unused) left)
  (lambdas 2 (.var 0 []))) right

private def control : Addr := [.fn, .fn, .body, .body, .body, .body, .body, .fn, .fn, .fn, .fn, .fn]
private def fieldUse : Addr := [.body, .body, .arg, .fn]
def result : Addr := [.body, .body, .arg, .fn, .fn, .fn]
private def token : Exit := ⟨control, []⟩
private def input : Port := ⟨[.q, .q], [], []⟩
private def entered : Port := ⟨[.q, .q], [], [control]⟩
private def leaving : Port := ⟨[.p ⟨result, []⟩], [], [control, result]⟩
private def output : Port := ⟨[.p ⟨result, []⟩], [], [result]⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem second (left unused right : Term) (tail older) :
    Route (term left unused right) [] ⟨.q :: .q :: tail, [], older⟩
      ⟨.p ⟨result, []⟩ :: tail, [], result :: older⟩ := by
  suffices base : Route (term left unused right) [] input output from base.frame tail older
  refine selectedBody (test := selector unused) (before := [left]) (after := [right])
    (arity := 2) (body := .var 0 []) (token := token) (entered := entered) (leaving := leaving) rfl ?_ ?_ ?_
  · exact stop_reach (n := 15) rfl
  · refine pattern (root := [.fn]) (test := selector unused) (before := [left]) (index := 1)
      (rest := .var 0 []) (occ := fieldUse) (varIndex := 0) (token := token) (saved := [])
      (input := entered) (output := leaving) (active := [control, result, fieldUse])
      rfl rfl rfl rfl ?_ rfl
    exact stop_reach (n := 27) rfl
  · exact stop_reach (n := 15) rfl

end Projection

end LSL.Source.Scott.Environment
