import Formalization.SelfBool
import Formalization.SourceNat

namespace LSL.Source.Scott.SelfData
open Environment Environment.Formation EvalPrefix SelfBool

variable {term : Term} {marks : Mark} {root : Addr}

private theorem down {args : List Term} {head}
    (node : term.sub root = some (args.foldl Term.app head)) (port : Port) :
    Segment term marks (atPos (.down root) port)
      (atPos (.down (fnAt root args.length)) (ask args.length port)) := by
  induction args generalizing head port with
  | nil => exact .refl
  | cons arg args ih =>
    have app := (Environment.descend (head := Term.app head arg) (args := args) node port).1
    refine (ih (head := .app head arg) node port).join (.through app (by simp) (by simp) ?_ .refl)
    simp [atPos, pstep, app, ask, fnAt, List.replicate_succ]

private theorem up (root : Addr) (count : Nat) (port : Port) :
    Segment term marks (atPos (.up (fnAt root count)) (ask count port)) (atPos (.up root) port) := by
  induction count with
  | zero => exact .refl
  | succ count ih => exact .up (by simp [atPos, pstep, ask, fnAt, List.replicate_succ]) ih

private theorem into {count body} (node : term.sub root = some (lambdas count body)) (port : Port) :
    Segment term marks (atPos (.down root) (ask count port)) (atPos (.down (bodyAt count root)) port) := by
  induction count generalizing root with
  | zero => exact .refl
  | succ count ih =>
    have child : term.sub (.body :: root) = some (lambdas count body) := by rw [sub_cons, node]; rfl
    rw [lambdas] at node
    exact .through node (by simp) (by simp [ask, List.replicate_succ])
      (by simp [atPos, pstep, node, ask, List.replicate_succ]) (ih child)

private theorem out (root : Addr) (count : Nat) (port : Port) :
    Segment term marks (atPos (.up (bodyAt count root)) port) (atPos (.up root) (ask count port)) := by
  induction count generalizing root with
  | zero => exact .refl
  | succ count ih =>
    exact (ih (.body :: root)).join (.up (by simp [atPos, pstep, ask, List.replicate_succ]) .refl)

private theorem splitLams (before after : Nat) (body : Term) :
    lambdas (before + after) body = lambdas before (lambdas after body) := by
  induction before with
  | zero => simp [lambdas]
  | succ num ih => rw [Nat.succ_add, lambdas, ih]; rfl

structure SpinePath (term : Term) (marks : Mark) (root target : Addr) (body : Term) (count : Nat) : Prop where
  node : term.sub target = some body
  forward : ∀ port, Segment term marks (atPos (.down root) (ask count port)) (atPos (.down target) port)
  backward : ∀ port, Segment term marks (atPos (.up target) port) (atPos (.up root) (ask count port))

private theorem path {args : List Term} {count body}
    (node : term.sub root = some (args.foldl Term.app (lambdas args.length (lambdas count body)))) :
    SpinePath term marks root (bodyAt count (link root args.length args.length)) body count := by
  have front := (Environment.descend node ⟨[], [], []⟩).1
  have mid := (enterFields front ⟨[], [], []⟩).1
  refine ⟨(enterFields mid ⟨[], [], []⟩).1, ?_, ?_⟩
  · intro port
    exact (down node (ask count port)).join ((into front _).join (into mid port))
  · intro port
    exact (out _ count port).join ((out _ args.length (ask count port)).join (up _ args.length _))

structure Pick (term : Term) (marks : Mark) (root : Addr) (before after : Nat) (arm : Term) : Prop where
  node : term.sub (armAt root after) = some arm
  start : ∀ port, Segment term marks (atPos (.down root) port)
    (atPos (.down (testAt root before after)) (inspect before after port))
  finish : ∀ port, Segment term marks (atPos (.up (testAt root before after)) (inspect before after port))
    (atPos (.up root) port)
  send : ∀ ticket port, Segment term marks
    (atPos (.up (testAt root before after)) (ask before (request ticket port)))
    (atPos (.down (armAt root after)) (armEnv ticket port))
  receive : ∀ ticket port, Segment term marks (atPos (.up (armAt root after)) (armEnv ticket port))
    (atPos (.down (testAt root before after)) (ask before (request ticket port)))

theorem pick {before after : List Term} {head item}
    (node : term.sub root = some ((before ++ item :: after).foldl Term.app head)) :
    Pick term marks root before.length after.length item := by
  have child := armSub node
  rw [List.foldl_append, List.foldl_cons] at node
  have app := (Environment.descend node ⟨[], [], []⟩).1
  have prev : term.sub (.fn :: fnAt root after.length) = some (before.foldl Term.app head) := by
    rw [sub_cons, app]; rfl
  refine ⟨child, ?_, ?_, ?_, ?_⟩
  · intro port
    exact (down node port).join (.through app (by simp) (by simp)
      (by simp [atPos, pstep, app, ask]) (down prev (ask 1 (ask after.length port))))
  · intro port
    exact (up _ before.length (ask 1 (ask after.length port))).join (.up rfl (up root after.length port))
  · intro ticket port
    exact (up _ before.length (request ticket port)).join (.up rfl .refl)
  · intro ticket port
    exact .up rfl (down prev (request ticket port))

structure Self (term : Term) (marks : Mark) (root : Addr) (level tag later arity : Nat) (head : Addr) : Prop where
  solo : Solo term head
  bound : ∃ target, binderOf term head = some target ∧ (marks.binding target).1 ≤ level
  routes : ∀ port : Port, port.log.length = argDepth root → SelfBool.Bounded term marks level port.tape →
    Segment term marks (atPos (.down root) (inspect tag later port))
      (atPos (.up root) (answer tag arity ⟨head, []⟩ (mark head port))) ∧
    ∀ active, (∀ target, binderOf term head = some target → popNewest term target active = some (head, port.hist)) →
      Segment term marks (atPos (.down root) (answer tag arity ⟨head, []⟩ {port with hist := active}))
        (atPos (.up root) (inspect tag later port))

structure Dispatch (term : Term) (marks : Mark) (root head target : Addr) (tag : Nat) : Prop where
  hit : binderOf term head = some target
  solo : Solo term head
  emit : ∀ port, Segment term marks (atPos (.down head) port)
    (atPos (.up root) (ask tag (request ⟨head, []⟩ (mark head port))))
  resume : ∀ port active, popNewest term target active = some (head, port.hist) →
    Segment term marks (atPos (.down root) (ask tag (request ⟨head, []⟩ {port with hist := active})))
      (atPos (.up head) port)

theorem dispatch {count tag} {values : List Term} (valid : tag < count)
    (node : term.sub root = some (values.foldl Term.app (constructor count tag values.length))) :
    Dispatch term marks root (headOcc root count values.length) (handler root tag values.length) tag := by
  have info := setup valid node
  have single := formedSolo valid node
  obtain ⟨binding, depth⟩ := headFacts root count tag values.length valid
  have hit : binderOf term (headOcc root count values.length) = some (handler root tag values.length) := by
    simp [binderOf, info.use, binding]
  change term.sub root = some (values.foldl Term.app (lambdas values.length
    (lambdas count (inner count tag values.length)))) at node
  have split (body : Term) : lambdas count body = lambdas tag (.lam .o (lambdas (count - 1 - tag) body)) := by
    have eq := splitLams tag ((count - 1 - tag) + 1) body
    rw [show tag + ((count - 1 - tag) + 1) = count by omega] at eq
    exact eq
  rw [split] at node
  have corridor := path (marks := marks) node
  refine ⟨hit, single, ?_, ?_⟩
  · intro port
    refine .step ?_ (leave hit (.inl single)) (corridor.backward _)
    simp [atPos, pstep, info.use, binding, depth, request, mark, handler]
  · intro port active pop
    refine (corridor.forward _).join (.step ?_ (SelfBool.enter (exit := ⟨headOcc root count values.length, []⟩) hit (.inl single)) .refl)
    unfold handler at hit pop
    simp [atPos, pstep, request, corridor.node, Exit.occ, Exit.saved, hit, pop]

private theorem asks (first rest : Nat) (port : Port) :
    ask (first + rest) port = ask first (ask rest port) := by
  induction first with
  | zero => simp [ask]
  | succ num ih =>
    have eq := congrArg Port.tape ih
    simp only [Nat.succ_add, ask, List.replicate_succ, List.cons_append] at eq ⊢
    rw [eq]

theorem gen {count tag later level} {values : List Term} (width : count = tag + 1 + later)
    (node : term.sub root = some (values.foldl Term.app (constructor count tag values.length)))
    (small : (marks.binding (handler root tag values.length)).1 ≤ level) :
    Self term marks root level tag later values.length (headOcc root count values.length) := by
  have valid : tag < count := by omega
  have ticket := dispatch (marks := marks) valid node
  have info := setup valid node
  change term.sub root = some (values.foldl Term.app (lambdas values.length
    (lambdas count (inner count tag values.length)))) at node
  have corridor := path (marks := marks) node
  refine ⟨ticket.solo, ⟨_, ticket.hit, small⟩, ?_⟩
  intro port _ _
  have eq : inspect tag later port = ask count port := by rw [width, asks, asks, inspect]
  have size : (args count values.length).length = values.length := by simp [args]
  have front := down (marks := marks) (args := args count values.length)
    (head := .var (count - 1 - tag) []) info.body port
  rw [size] at front
  rw [eq]
  constructor
  · exact (corridor.forward port).join (front.join (ticket.emit (ask values.length port)))
  · intro active pop
    exact (ticket.resume (ask values.length port) active (pop _ ticket.hit)).join
      ((up (hub root count values.length) values.length port).join (corridor.backward port))

structure Opened (term : Term) (marks : Mark) (root branch head : Addr) (port : Port) : Prop where
  forward : Segment term marks (atPos (.down root) port) (atPos (.down branch) (inside head port))
  backward : ∀ active, (∀ target, binderOf term head = some target → popNewest term target active = some (head, port.hist)) →
    Segment term marks (atPos (.up branch) {inside head port with hist := active}) (atPos (.up root) port)

theorem Self.openAt {before after : List Term} {test body arity level head}
    (value : Self term marks (testAt root before.length after.length) level before.length after.length arity head)
    (node : term.sub root = some ((before ++ lambdas arity body :: after).foldl Term.app test))
    (port : Port) (depth : port.log.length = argDepth (testAt root before.length after.length))
    (small : SelfBool.Bounded term marks level port.tape) :
    Opened term marks root (bodyAt arity (armAt root after.length)) head port := by
  have site := pick (marks := marks) node
  obtain ⟨send, back⟩ := value.routes port depth small
  constructor
  · exact (site.start port).join (send.join ((site.send ⟨head, []⟩ (ask arity (mark head port))).join
      (into site.node (inside head port))))
  · intro active pop
    exact (out _ arity {inside head port with hist := active}).join
      ((site.receive ⟨head, []⟩ (ask arity {port with hist := active})).join
        ((back active pop).join (site.finish port)))

structure Formed (decls : List DataDecl) (library : List Group) (term : Term) (marks : Mark)
    (root : Addr) (level later : Nat) (head : Addr) (family tag : Nat) (fields : List Thunk) : Prop where
  witness : Self term marks root level tag later fields.length head
  source : ∃ group env params expressions fuel code decl types,
    decls[family]? = some decl ∧ decl.constructors[tag]? = some types ∧
    later = decl.constructors.length - (tag + 1) ∧ types.length = fields.length ∧
    fields = expressions.map (fun expr => Thunk.delay group expr env) ∧
    compile decls library fuel group (.con family params tag expressions) = some code ∧ term.sub root = some code

theorem compiledGen {decls : List DataDecl} {library fuel group family params tag expressions code decl types level}
    (lookup : decls[family]? = some decl) (layout : decl.constructors[tag]? = some types)
    (built : compile decls library (fuel + 1) group (.con family params tag expressions) = some code)
    (node : term.sub root = some code) (env : List Thunk)
    (small : (marks.binding (handler root tag expressions.length)).1 ≤ level) :
    Formed decls library term marks root level (decl.constructors.length - (tag + 1))
      (headOcc root decl.constructors.length expressions.length) family tag
      (expressions.map (fun expr => Thunk.delay group expr env)) := by
  obtain ⟨values, mapped, eq⟩ := Formation.compiled lookup layout built
  have len : values.length = expressions.length := by
    clear eq built node small
    induction expressions generalizing values with
    | nil => simp at mapped; subst values; rfl
    | cons expr rest ih =>
      rw [List.mapM_cons] at mapped
      obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp mapped
      obtain ⟨tail, done, final⟩ := Option.bind_eq_some_iff.mp more
      cases final
      simp [ih tail done]
  have arity : types.length = expressions.length := by
    apply Classical.byContradiction
    intro ne
    rw [compile.eq_def] at built
    simp [lookup, layout, guard, ne] at built
    cases built
  refine ⟨?_, group, env, params, expressions, fuel + 1, code, decl, types, lookup, layout, rfl,
    by simpa using arity, rfl, built, node⟩
  have valid := (List.getElem?_eq_some_iff.mp layout).choose
  rw [eq] at node
  rw [List.length_map, ← len]
  rw [← len] at node small
  exact gen (count := decl.constructors.length) (by omega) node small

structure Motive (family : Nat) where
  ty : Head → Ranked
  result : Head → Type
  valid : ∀ tag fields, result (.con family tag fields) → Prop

def Formed.elim {before after : List Term} {test body level head table family decls library} {fields : List Thunk}
  (value : Formed decls library term marks (testAt root before.length after.length) level after.length head family before.length fields)
    (node : term.sub root = some ((before ++ lambdas fields.length body :: after).foldl Term.app test))
    (motive : Motive family)
    (limit : rank table (motive.ty (.con family before.length fields)) ≤ level)
    (input output : Port)
    (fits : ∀ port ∈ [input, output], port.log.length = argDepth (testAt root before.length after.length) ∧
      SelfBool.Bounded term marks (rank table (motive.ty (.con family before.length fields))) port.tape)
    (branch : Realizes term marks (bodyAt fields.length (armAt root after.length))
      (inside head input) (inside head output) (motive.result (.con family before.length fields))
      (motive.valid before.length fields)) :
    Realizes term marks root input output (motive.result (.con family before.length fields))
      (motive.valid before.length fields) := by
  have opened (port : Port) (mem : port ∈ [input, output]) := value.witness.openAt node port (fits port mem).1
    (fun exit present addr hit => Nat.le_trans ((fits port mem).2 exit present addr hit) limit)
  exact ⟨branch.result, branch.valid, (opened input (by simp)).forward.join (branch.run.join
    ((opened output (by simp)).backward (head :: output.hist) (fun _ hit => by simp [popNewest, hit])))⟩

def Route (term : Term) (marks : Mark) (root : Addr) (input output : Port) :=
  Segment term marks (atPos (.down root) input) (atPos (.up root) output)

private theorem cross {occ idx target body saved input output active}
    (use : term.sub occ = some (.var idx [])) (binding : binder occ idx = .inr target)
    (lam : term.sub target = some (.lam .o body))
    (depth : List.length saved = argDepth occ - argDepth target)
    (pre : Crosses term marks occ target (Port.tape input))
    (post : Crosses term marks occ target (Port.tape output))
    (supply : Segment term marks (atPos (.up target) (pushed occ saved input))
      (atPos (.down target) {pushed occ saved output with hist := active}))
    (pop : popNewest term target active = some (occ, output.hist)) :
    Route term marks occ (under saved input) (under saved output) := by
  have hit : binderOf term occ = some target := by simp [binderOf, use, binding]
  refine Segment.step ?_ (leave hit pre) (supply.join (.step ?_
    (SelfBool.enter (exit := ⟨occ, saved⟩) hit post) .refl))
  · simp [pstep, atPos, under, pushed, use, binding, ← depth]
  · simp [pstep, atPos, under, pushed, lam, hit, pop, Exit.occ, Exit.saved]

private theorem fieldSpine {before after : List Term} {item body}
    (node : term.sub root = some ((before ++ item :: after).foldl Term.app
      (lambdas (before.length + 1 + after.length) body))) :
    SpinePath term marks (.fn :: fnAt root after.length) (slot root before.length after.length)
      (.lam .o (lambdas after.length body)) 0 := by
  rw [List.foldl_append, List.foldl_cons] at node
  have app := (Environment.descend node ⟨[], [], []⟩).1
  rw [show before.length + 1 + after.length = before.length + (after.length + 1) by omega,
    splitLams] at app
  have prev : term.sub (.fn :: fnAt root after.length) = some (before.foldl Term.app
      (lambdas before.length (.lam .o (lambdas after.length body)))) := by rw [sub_cons, app]; rfl
  exact path (count := 0) (body := .lam .o (lambdas after.length body)) prev

private theorem load {count tag size ticket input output active} {before after : List Term} {item}
    (valid : tag < count) (eq : size = before.length + 1 + after.length)
    (node : term.sub root = some ((before ++ item :: after).foldl Term.app (constructor count tag size)))
    (use : term.sub (fieldOcc root count size after.length) = some (.var (count + after.length) []))
    (route : Route term marks (armAt root after.length)
      (child root count size after.length ticket input)
      {child root count size after.length ticket output with hist := active})
    (pop : popNewest term (slot root before.length after.length) active =
      some (fieldOcc root count size after.length, output.hist)) :
    Route term marks (fieldOcc root count size after.length) (armEnv ticket input) (armEnv ticket output) := by
  have corridor := fieldSpine (marks := marks) (root := root) (before := before) (after := after)
    (item := item) (body := lambdas count (inner count tag size)) (term := term) (by rw [← eq]; exact node)
  obtain ⟨binding, depth⟩ := fieldFacts root count before.length after.length size eq
  have hit : binderOf term (fieldOcc root count size after.length) = some (slot root before.length after.length) := by
    simp [binderOf, use, binding]
  have single : Solo term (fieldOcc root count size after.length) := by
    have sub := (Environment.descend node input).1
    rw [show (before ++ item :: after).length = before.length + 1 + after.length by simp; omega, fnSplit] at sub
    apply Solo.affine sub (constructor_once _ _ _ valid) hit
    have suffix (addr : Addr) (num : Nat) : addr <:+ bodyAt num addr := by
      induction num generalizing addr with
      | zero => exact ⟨[], rfl⟩
      | succ num ih => exact (List.suffix_cons .body addr).trans (ih _)
    exact suffix _ _
  refine cross (saved := [ticket]) (input := input) (output := output) use binding corridor.node
    (by rw [depth]; simp) (.inl single) (.inl single) ?_ pop
  exact (corridor.backward _).join (.up rfl (Segment.join route (.up rfl (corridor.forward
    {pushed (fieldOcc root count size after.length) [ticket] output with hist := active}))))

theorem field {count tag size occ saved input output active} {before after : List Term} {item}
    (valid : tag < count) (eq : size = before.length + 1 + after.length)
    (node : term.sub root = some ((before ++ item :: after).foldl Term.app (constructor count tag size)))
    (outside : binderOf term occ ≠ some (handler root tag size))
    (route : Route term marks (armAt root after.length)
      (child root count size after.length ⟨occ, saved⟩ (mark occ input))
      {child root count size after.length ⟨occ, saved⟩ output with hist := active})
    (pop : popNewest term (slot root before.length after.length) active =
      some (fieldOcc root count size after.length, output.hist)) :
    Route term marks root (fieldQuery tag before.length (token root count size) occ saved
      (mark (headOcc root count size) input)) (Formation.reply root count tag size before.length occ saved output) := by
  have len : (before ++ item :: after).length = size := by simp; omega
  have ticket : Dispatch term marks root (headOcc root count size) (handler root tag size) tag := by
    rw [← len] at node ⊢; exact dispatch valid node
  have info : Setup term root count tag size := by rw [← len] at node ⊢; exact setup valid node
  obtain ⟨pre, post, split, first, last⟩ := splitArgs count before.length after.length
  have body := info.body
  unfold inner at body
  rw [(congrArg (args count) eq).trans split] at body
  have relay := pick (marks := marks) body
  rw [first, last] at relay
  have lookup := load valid eq node relay.node route pop
  have send := relay.send ⟨occ, saved⟩ (mark occ input)
  have receive := relay.receive ⟨occ, saved⟩ output
  have same : testAt (hub root count size) before.length after.length = headOcc root count size := by
    unfold headOcc; rw [← fnSplit, ← eq]
  rw [same] at send receive
  refine (ticket.resume (ask before.length (pushed occ saved input))
    (occ :: headOcc root count size :: input.hist) ?_).join (send.join (Segment.join lookup
      (receive.join (ticket.emit (ask before.length (request ⟨occ, saved⟩ output))))))
  simp [popNewest, outside, ticket.hit, ask, pushed]

theorem pattern {arms remaining : List Term} {test index body occ idx saved head input output active}
    (node : term.sub root = some ((arms ++ lambdas index (.lam .o body) :: remaining).foldl Term.app test))
    (use : term.sub occ = some (.var idx []))
    (binding : binder occ idx = .inr (bodyAt index (armAt root remaining.length)))
    (depth : List.length saved = argDepth occ - argDepth (bodyAt index (armAt root remaining.length)))
    (pre : Crosses term marks occ (bodyAt index (armAt root remaining.length)) (Port.tape input))
    (post : Crosses term marks occ (bodyAt index (armAt root remaining.length)) (Port.tape output))
    (supply : Route term marks (testAt root arms.length remaining.length)
      (fieldQuery arms.length index ⟨head, []⟩ occ saved (mark head input))
      (ask arms.length (request ⟨head, []⟩ (ask index (request ⟨occ, saved⟩ {output with hist := active})))))
    (pop : popNewest term (bodyAt index (armAt root remaining.length)) active = some (occ, head :: output.hist)) :
    Route term marks occ (under saved (inside head input)) (under saved (inside head output)) := by
  have site := pick (marks := marks) node
  have lam := (enterFields site.node input).1
  refine cross (input := inside head input) (output := inside head output) use binding lam depth pre post ?_ pop
  exact (out _ index (pushed occ saved (inside head input))).join
    ((site.receive ⟨head, []⟩ (ask index (pushed occ saved (mark head input)))).join
      (Segment.join supply ((site.send ⟨head, []⟩ (ask index (request ⟨occ, saved⟩ {output with hist := active}))).join
        (into site.node {pushed occ saved (inside head output) with hist := active}))))

theorem direct {arms remaining before after : List Term} {count size item body occ idx saved input output active residual}
    (width : count = arms.length + 1 + remaining.length)
    (arity : size = before.length + 1 + after.length)
    (node : term.sub root = some ((arms ++ lambdas size body :: remaining).foldl Term.app
      ((before ++ item :: after).foldl Term.app (constructor count arms.length size))))
    (use : term.sub occ = some (.var idx []))
    (binding : binder occ idx = .inr (bodyAt before.length (armAt root remaining.length)))
    (depth : List.length saved = argDepth occ - argDepth (bodyAt before.length (armAt root remaining.length)))
    (pre : Crosses term marks occ (bodyAt before.length (armAt root remaining.length)) (Port.tape input))
    (post : Crosses term marks occ (bodyAt before.length (armAt root remaining.length)) (Port.tape output))
    (route : let site := testAt root arms.length remaining.length
      Route term marks (armAt site after.length)
        (child site count size after.length ⟨occ, saved⟩ (mark occ input))
        {child site count size after.length ⟨occ, saved⟩ output with hist := active})
    (pop : let site := testAt root arms.length remaining.length
      popNewest term (slot site before.length after.length) active =
        some (fieldOcc site count size after.length, residual))
      (returned : popNewest term (bodyAt before.length (armAt root remaining.length)) residual = some (occ, output.hist)) :
    let head := headOcc (testAt root arms.length remaining.length) count size
    Route term marks occ (under saved (inside head input)) (under saved (inside head output)) := by
  let site := testAt root arms.length remaining.length
  let head := headOcc site count size
  have testNode := (Environment.descend node input).1
  rw [show (arms ++ lambdas size body :: remaining).length = arms.length + 1 + remaining.length by simp; omega,
    fnSplit] at testNode
  have hit : binderOf term occ = some (bodyAt before.length (armAt root remaining.length)) := by
    simp [binderOf, use, binding]
  have outside : binderOf term occ ≠ some (handler site arms.length size) := by
    rw [hit]
    exact fun eq => (separate (fnAt root remaining.length) arms.length size before.length after.length).1
      (Option.some.inj eq.symm)
  have relay := field (output := {output with hist := residual}) (by omega) arity testNode outside route pop
  have shape : lambdas size body = lambdas before.length (.lam .o (lambdas after.length body)) := by
    rw [show size = before.length + (after.length + 1) by omega, splitLams]; rfl
  rw [shape] at node
  refine pattern (head := head) (input := input) (output := output) (active := head :: residual)
    node use binding depth pre post relay ?_
  have handlerHit : binderOf term head = some (handler site arms.length size) := by
    have len : (before ++ item :: after).length = size := by simp; omega
    have info : Setup term site count arms.length size := by
      rw [← len] at testNode ⊢; exact setup (by omega) testNode
    simp [head, binderOf, info.use, (headFacts site count arms.length size (by omega)).1]
  have diff := (separate (fnAt root remaining.length) arms.length size before.length after.length).1
  have ne : handler site arms.length size ≠ bodyAt before.length (armAt root remaining.length) := diff
  simp [popNewest, handlerHit, ne, returned]

namespace Projection

def site (root : Addr) := testAt root 1 0
def target (root : Addr) := armAt (site root) 0
def patternOcc (root : Addr) := Dir.body :: Dir.arg :: root
def stored (root : Addr) := fieldOcc (site root) 2 1 0
def parent (root : Addr) := headOcc (site root) 2 1
def pending (root : Addr) := [stored root, patternOcc root]
def env (root : Addr) (port : Port) := child (site root) 2 1 0 ⟨patternOcc root, []⟩ (mark (patternOcc root) port)

theorem lift {fallback value input output fresh}
    (node : term.sub root = some (Unary.projection fallback value))
    (history : Port.hist output = fresh ++ (Port.hist output).drop fresh.length)
    (clear : ∀ addr ∈ fresh, ∀ other ∈ [stored root, patternOcc root],
      binderOf term addr ≠ binderOf term other)
    (run : Route term marks (target root) (env root input)
      {env root output with hist := fresh ++ pending root ++ (Port.hist output).drop fresh.length}) :
    Route term marks root input output := by
  let tail := output.hist.drop fresh.length
  have shape : term.sub root = some (([fallback] ++ lambdas 1 (.var 0 []) :: []).foldl Term.app
      (([] ++ value :: []).foldl Term.app (constructor 2 1 1))) := node
  have pickSite := pick (marks := marks) (before := [fallback]) (after := [])
    (item := lambdas 1 (.var 0 [])) (head := .app Unary.succ value) shape
  have literal : term.sub (site root) = some ([value].foldl Term.app (constructor 2 1 1)) := by
    change term.sub (.fn :: .fn :: root) = _
    rw [sub_cons, sub_cons, node]; rfl
  have ticket := dispatch (marks := marks) (tag := 1) (count := 2) (values := [value]) (by decide) literal
  have use : term.sub (patternOcc root) = some (.var 0 []) := by
    unfold patternOcc; rw [sub_cons, sub_cons, node]; rfl
  have patternHit : binderOf term (patternOcc root) = some (.arg :: root) := by
    rw [binderOf, use]; rfl
  have single : Solo term (patternOcc root) := Solo.affine (root := .arg :: root)
    (code := .lam .o (.var 0 [])) (by rw [sub_cons, node]; rfl)
    (by simp [Affine.Once, occurrences]) patternHit ⟨[], rfl⟩
  have storedHit : binderOf term (stored root) = some (slot (site root) 0 0) := by
    have atVar : term.sub (stored root) = some (.var 2 []) := by
      change term.sub (.arg :: .body :: .body :: .body :: .fn :: site root) = _
      simp only [sub_cons, show term.sub (.fn :: site root) = some Unary.succ by rw [sub_cons, literal]; rfl,
        Option.bind_some, Term.child, Unary.succ]
    rw [binderOf, atVar]; rfl
  have clean {other addr} (mem : other ∈ [stored root, patternOcc root])
      (hit : binderOf term other = some addr) : ∀ key ∈ fresh, binderOf term key ≠ some addr := by
    intro key present; rw [← hit]; exact clear _ present _ mem
  have back : popNewest term (.arg :: root) (fresh ++ patternOcc root :: tail) = some (patternOcc root, output.hist) := by
    rw [skip patternHit fresh tail (clean (by simp) patternHit), show fresh ++ tail = output.hist from history.symm]
  have slotPop := skip storedHit fresh (patternOcc root :: tail) (clean (by simp) storedHit)
  have body := direct (arms := [fallback]) (remaining := []) (before := []) (after := [])
    (item := value) (body := .var 0 []) (count := 2) (size := 1) (input := input) (output := output)
    (saved := []) (idx := 0) rfl rfl shape use rfl (by simp [patternOcc, bodyAt, armAt, fnAt, argDepth]) (.inl single) (.inl single)
    (active := fresh ++ pending root ++ tail) run
    (residual := fresh ++ patternOcc root :: tail)
    (by
      change popNewest term (slot (site root) 0 0) ((fresh ++ pending root) ++ tail) =
        some (stored root, fresh ++ patternOcc root :: tail)
      rw [List.append_assoc]
      exact slotPop) back
  have full := path (marks := marks) (args := [value]) (count := 2) (body := inner 2 1 1) literal
  have front (port : Port) : Segment term marks (atPos (.down (site root)) (inspect 1 0 port))
      (atPos (.up (site root)) (answer 1 1 ⟨parent root, []⟩ (mark (parent root) port))) := by
    have steps := down (marks := marks) (args := [.var 2 []]) (head := .var 0 []) full.node port
    exact (full.forward port).join (steps.join (ticket.emit (ask 1 port)))
  have finish := (ticket.resume (ask 1 output) (parent root :: output.hist)
    (by have hit : binderOf term (parent root) = some (handler (site root) 1 1) := ticket.hit
        simp [popNewest, hit, ask] <;> rfl)).join ((up (hub (site root) 2 1) 1 output).join (full.backward output))
  exact (pickSite.start input).join ((front input).join ((pickSite.send ⟨parent root, []⟩ (ask 1 (mark (parent root) input))).join
    ((into pickSite.node (inside (parent root) input)).join (Segment.join body
      ((out _ 1 (inside (parent root) output)).join ((pickSite.receive ⟨parent root, []⟩
        (ask 1 (mark (parent root) output))).join (finish.join (pickSite.finish output))))))))

private theorem distinct {key : Addr} (below : target root <:+ key) :
    key ≠ stored root ∧ key ≠ patternOcc root := by
  obtain ⟨pre, rfl⟩ := below
  have cancel (other : Addr) (eq : pre ++ target root = other ++ root) :
      pre ++ [.arg, .fn, .fn] = other := by
    have appended : (pre ++ [Dir.arg, Dir.fn, Dir.fn]) ++ root = other ++ root := by
      rw [List.append_assoc]; exact eq
    exact List.append_cancel_right appended
  constructor
  · intro eq
    have bad := cancel [.arg, .body, .body, .body, .fn, .fn, .fn] eq
    have len := congrArg List.length bad
    simp at len
    have fixed : pre.length = 4 := by omega
    have atFour := congrArg (List.drop 4) bad
    rw [← fixed, List.drop_left, fixed] at atFour
    cases atFour
  · intro eq
    have bad := congrArg List.length (cancel [.body, .arg] eq)
    simp at bad

theorem nested (num depth : Nat) (node : term.sub root = some (Unary.graph num depth))
    (port : Port) :
    ∃ key, root <:+ key ∧ Solo term key ∧ (∃ addr, binderOf term key = some addr) ∧
      Route term marks root (ask 2 port)
        (answer (min num 1) (min num 1) ⟨key, []⟩ (mark key port)) := by
  induction depth generalizing root port with
  | zero =>
    have base (values : List Term) (tag : Nat) (valid : tag < 2)
        (literal : term.sub root = some (values.foldl Term.app (constructor 2 tag values.length)))
        (below : root <:+ headOcc root 2 values.length) :
        ∃ key, root <:+ key ∧ Solo term key ∧ (∃ addr, binderOf term key = some addr) ∧
          Route term marks root (ask 2 port) (answer tag values.length ⟨key, []⟩ (mark key port)) := by
      have ticket := dispatch (marks := marks) valid literal
      have full := path (marks := marks) (args := values) (count := 2) (body := inner 2 tag values.length) literal
      have front := down (marks := marks) (args := args 2 values.length) (head := .var (2 - 1 - tag) []) full.node port
      rw [show (args 2 values.length).length = values.length by simp [args]] at front
      exact ⟨_, below, ticket.solo, ⟨_, ticket.hit⟩, (full.forward port).join (front.join (ticket.emit _))⟩
    cases num with
    | zero => exact base [] 0 (by decide) node ⟨[.body, .body], rfl⟩
    | succ num =>
      rw [Nat.min_eq_right (by omega : 1 ≤ num + 1)]
      exact base [Unary.numeral num] 1 (by decide) node ⟨[.fn, .body, .body, .body, .fn], rfl⟩
  | succ depth ih =>
    have childNode : term.sub (target root) = some (Unary.graph num depth) := by
      change term.sub (.arg :: .fn :: .fn :: root) = _
      rw [sub_cons, sub_cons, sub_cons, node]; rfl
    obtain ⟨key, below, solo, hit, run⟩ := ih childNode (env root port)
    have suffix : root <:+ target root := ⟨[.arg, .fn, .fn], rfl⟩
    refine ⟨key, suffix.trans below, solo, hit, ?_⟩
    refine lift (fallback := Unary.zero) (value := Unary.graph num depth) (fresh := [key]) node rfl ?_ run
    intro addr mem other present same
    obtain ⟨bound, found⟩ := hit
    simp only [List.mem_singleton] at mem
    subst addr
    have eq := solo bound found other (same.symm.trans found)
    rw [eq] at present
    simp [ (distinct below).1, (distinct below).2 ] at present

end Projection
end LSL.Source.Scott.SelfData
