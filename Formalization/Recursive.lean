import Formalization.SelfData
import Formalization.ScottSound

namespace LSL.Source.Scott.Recursive

def Closed : Nat → Tm → Prop
  | depth, .var index => index < depth
  | depth, .lam body => Closed (depth + 1) body
  | depth, .app fn arg => Closed depth fn ∧ Closed depth arg

def fill (env : List Tm) : Nat → Tm → Tm
  | depth, .var index => if index < depth then .var index else
      env[index - depth]?.getD (.var (index - env.length))
  | depth, .lam body => .lam (fill env (depth + 1) body)
  | depth, .app fn arg => .app (fill env depth fn) (fill env depth arg)

theorem fixed {code : Tm} {depth} (closed : Closed depth code) (env : List Tm) {cut} (le : depth ≤ cut) :
    fill env cut code = code := by
  induction code generalizing depth cut with
  | var index => exact ite_eq_left (Nat.lt_of_lt_of_le closed le)
  | lam body ih => simp only [fill, ih (depth := depth + 1) closed (Nat.succ_le_succ le)]
  | app fn arg left right =>
    rw [Closed] at closed
    rw [fill, left closed.1 le, right closed.2 le]

def Ready (env : List Tm) := ∀ code ∈ env, Closed 0 code

theorem extend {env : List Tm} (ok : Ready env) (arg code : Tm) (depth : Nat) :
    fill [arg] depth (fill env (depth + 1) code) = fill (arg :: env) depth code := by
  induction code generalizing depth with
  | lam body ih => simp only [fill, ih]
  | app fn value left right => simp only [fill, left, right]
  | var index =>
    by_cases lt : index < depth
    · simp [fill, lt, Nat.lt_succ_of_lt lt]
    by_cases eq : index = depth
    · subst index; simp [fill]
    have gt : depth < index := by omega
    have diff : index - depth = (index - (depth + 1)) + 1 := by omega
    simp only [fill, ite_eq_right lt, ite_eq_right (Nat.not_lt.mpr gt), diff, List.getElem?_cons_succ]
    cases found : env[index - (depth + 1)]? with
    | some item => exact fixed (ok item (List.mem_of_getElem? found)) _ (Nat.zero_le _)
    | none =>
      have len := List.getElem?_eq_none_iff.mp found
      have above : depth < index - env.length := by omega
      have miss : [arg][index - env.length - depth]? = none := List.getElem?_eq_none_iff.mpr (by simp; omega)
      simp [fill, Nat.not_lt.mpr (Nat.le_of_lt above), miss]
      omega

inductive Red : Tm → Tm → Prop where
  | refl {code} : Red code code
  | join {first mid last} : Red first mid → Red mid last → Red first last
  | lam {src dst} : Red src dst → Red (.lam src) (.lam dst)
  | app {fn fn' arg arg'} : Red fn fn' → Red arg arg' → Red (.app fn arg) (.app fn' arg')
  | beta {arg body} : Closed 0 arg → Red (.app (.lam body) arg) (fill [arg] 0 body)

private theorem substErase {arg : Term} (ok : Closed 0 (erase arg)) (body : Term) (depth : Nat) :
    erase (subst depth arg body) = fill [erase arg] depth (erase body) := by
  have stable (depth : Nat) (code : Term) (cut : Nat) (path : Path) (bound : Closed cut (erase code)) :
      erase (graft path cut (shift depth cut code)) = erase code := by
    induction code generalizing cut with
    | var index tags =>
      change index < cut at bound
      simp [shift, graft, bound]
    | lam ann inner ih => simp only [shift, graft, erase, ih _ bound]
    | app fn val left right =>
      simp only [erase, Closed] at bound
      simp only [shift, graft, erase, left _ bound.1, right _ bound.2]
  induction body generalizing depth with
  | lam ann inner ih => simp only [subst, erase, fill, ih]
  | app fn val left right => simp only [subst, erase, fill, left, right]
  | var index tags =>
    by_cases lt : index < depth
    · simp [subst, erase, fill, lt]
    by_cases eq : index = depth
    · subst index; simp [subst, erase, fill, stable depth arg 0 tags ok]
    have miss : [erase arg][index - depth]? = none := List.getElem?_eq_none_iff.mpr (by simp; omega)
    simp [subst, erase, fill, lt, eq, miss]

private theorem chain {first mid last} (left : Steps first mid) (right : Steps mid last) : Steps first last := by
  induction right with
  | refl => exact left
  | tail _ step ih => exact .tail ih step

private theorem congrSteps {src dst} (run : Steps src dst) (ctx : Term → Term)
    (lift : ∀ {first last}, Step first last → Step (ctx first) (ctx last)) : Steps (ctx src) (ctx dst) := by
  induction run with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (lift step)

theorem Red.lift {src dst} (run : Red src dst) {term} (eq : erase term = src) :
    ∃ reduct, Steps term reduct ∧ erase reduct = dst := by
  induction run generalizing term with
  | refl => exact ⟨_, .refl, eq⟩
  | join _ _ left right =>
    obtain ⟨_, steps, mid⟩ := left eq
    obtain ⟨_, more, last⟩ := right mid
    exact ⟨_, chain steps more, last⟩
  | lam _ ih =>
    cases term <;> simp [erase] at eq
    rename_i ann body
    obtain ⟨_, steps, done⟩ := ih eq
    exact ⟨_, congrSteps steps (.lam ann) (fun step => .lam step), congrArg Tm.lam done⟩
  | app _ _ left right =>
    cases term <;> simp [erase] at eq
    rename_i fn arg
    obtain ⟨mid, steps, first⟩ := left eq.1
    obtain ⟨_, more, last⟩ := right eq.2
    exact ⟨_, chain (congrSteps steps (fun code => .app code arg) (fun step => .appL step))
      (congrSteps more (.app mid) (fun step => .appR step)), by simp [erase, first, last]⟩
  | beta ok =>
    cases term <;> simp [erase] at eq
    rename_i fn arg
    cases fn <;> simp [erase] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact ⟨_, .tail .refl .beta, substErase ok _ _⟩

theorem Ready.cons {env arg} (ok : Ready env) (closed : Closed 0 arg) : Ready (arg :: env) := by
  intro item mem
  rcases List.mem_cons.mp mem with rfl | rest
  · exact closed
  · exact ok _ rest

theorem close {env code depth} (ok : Ready env) (scope : Closed (depth + env.length) code) :
    Closed depth (fill env depth code) := by
  induction code generalizing depth with
  | var index =>
    change index < depth + env.length at scope
    by_cases lt : index < depth
    · simp [fill, lt, Closed]
    have gt : index - depth < env.length := by omega
    simp only [fill, ite_eq_right lt, List.getElem?_eq_getElem gt, Option.getD_some]
    suffices ∀ item : Tm, ∀ low high, low ≤ high → Closed low item → Closed high item from
      this _ 0 depth (Nat.zero_le _) (ok _ (List.getElem_mem gt))
    intro item
    induction item with
    | var num => exact fun _ _ le bound => Nat.lt_of_lt_of_le bound le
    | lam body ih => exact fun _ _ le bound => ih _ _ (Nat.succ_le_succ le) bound
    | app fn arg left right =>
      intro low high le bound
      rw [Closed] at bound ⊢; exact ⟨left _ _ le bound.1, right _ _ le bound.2⟩
  | lam body ih =>
    rw [Closed] at scope
    rw [fill, Closed]; apply ih; rwa [show depth + 1 + env.length = depth + env.length + 1 by omega]
  | app fn arg left right =>
    rw [Closed] at scope
    rw [fill, Closed]; exact ⟨left scope.1, right scope.2⟩

theorem fillLams (env : List Tm) (depth count : Nat) (body : Tm) :
    fill env depth (.lams count body) = .lams count (fill env (depth + count) body) := by
  induction count generalizing depth with
  | zero => rfl
  | succ count ih => simp only [Tm.lams, fill, ih, Nat.add_right_comm depth 1 count, Nat.add_assoc]

theorem fillApps (env : List Tm) (depth : Nat) (fn : Tm) (args : List Tm) :
    fill env depth (.apps fn args) = .apps (fill env depth fn) (args.map (fill env depth)) := by
  induction args generalizing fn with
  | nil => rfl
  | cons arg rest ih => exact ih (.app fn arg)

theorem scopeApps (depth : Nat) (fn : Tm) (args : List Tm) :
    Closed depth (.apps fn args) ↔ Closed depth fn ∧ ∀ item ∈ args, Closed depth item := by
  induction args generalizing fn with
  | nil => simp [Tm.apps]
  | cons arg rest ih =>
    change Closed depth (.apps (.app fn arg) rest) ↔ _
    rw [ih, Closed]; simp [and_assoc]

theorem scopeLams (depth count : Nat) (body : Tm) :
    Closed depth (.lams count body) ↔ Closed (depth + count) body := by
  induction count generalizing depth with
  | zero => exact Iff.rfl
  | succ count ih => rw [Tm.lams, Closed, ih, show depth + 1 + count = depth + count.succ by omega]

theorem Red.spine {fn next} (run : Red fn next) (args : List Tm) : Red (.apps fn args) (.apps next args) := by
  induction args generalizing fn next with
  | nil => exact run
  | cons arg rest ih => exact ih (.app run (.refl (code := arg)))

theorem applyMany {env args} (ok : Ready env) (safe : Ready args) (body : Tm) :
    Red (.apps (fill env 0 (.lams args.length body)) args) (fill (args.reverse ++ env) 0 body) := by
  induction args generalizing env with
  | nil => exact .refl
  | cons arg rest ih =>
    have closed := safe arg (by simp)
    have one := Red.beta (body := fill env 1 (.lams rest.length body)) closed
    rw [extend ok] at one
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact (one.spine rest).join (ih (ok.cons closed) (fun item mem => safe item (by simp [mem])))

def data (count tag : Nat) (args : List Tm) := Tm.lams count (.apps (.var (count - 1 - tag)) args)

theorem eraseLams (count : Nat) (code : Term) : erase (lambdas count code) = .lams count (erase code) := by
  induction count <;> simp_all [lambdas, erase, Tm.lams]

theorem eraseApps (fn : Term) (args : List Term) : erase (args.foldl Term.app fn) = .apps (erase fn) (args.map erase) := by
  induction args generalizing fn with
  | nil => rfl
  | cons arg rest ih => exact ih (.app fn arg)

theorem form {env args count tag} (ok : Ready env) (safe : Ready args) (valid : tag < count) :
    Red (.apps (fill env 0 (erase (constructor count tag args.length))) args) (data count tag args) := by
  unfold constructor
  rw [eraseLams, eraseLams, eraseApps]
  refine (applyMany ok safe _).join ?_
  rw [fillLams, Nat.zero_add, fillApps, erase, fill, ite_eq_left (by omega : count - 1 - tag < count)]
  have eq : ((((List.range args.length).reverse.map (fun index => Term.var (count + index) [])).map erase).map
      (fill (args.reverse ++ env) count)) = args := by
    rw [List.map_map, List.map_map, List.map_reverse]
    apply List.reverse_inj.mp
    rw [List.reverse_reverse]
    apply List.ext_getElem (by simp)
    intro index lt bound
    have hi : index < args.length := by simpa using bound
    simp [erase, fill, List.getElem?_append_left (by simpa using hi : index < args.reverse.length),
      List.getElem?_eq_getElem bound]
    intro impossible; omega
  rw [eq]; exact .refl

theorem select {handlers : List Tm} {tag handler fields} (ok : Ready handlers) (safe : Ready fields)
    (found : handlers[tag]? = some handler) :
    Red (.apps (data handlers.length tag fields) handlers) (.apps handler fields) := by
  have empty (code : Tm) (depth : Nat) : fill [] depth code = code := by
    induction code generalizing depth with
    | var index => simp [fill]
    | lam body ih => simp [fill, ih]
    | app fn arg left right => simp [fill, left, right]
  unfold data
  rw [← empty (.lams _ _) 0]
  refine (applyMany (env := []) (by simp [Ready]) ok _).join ?_
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp found
  have rev : handlers.reverse[handlers.length - 1 - tag]? = some handler := by
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_reverse]
    simpa [show handlers.length - 1 - (handlers.length - 1 - tag) = tag by omega] using congrArg some eq
  rw [List.append_nil, fillApps, List.map_congr_left (g := id) (fun item mem => fixed (safe item mem) _ (by decide)),
    List.map_id]
  simp [fill, rev, Red.refl]

variable {decls : List DataDecl} {lib : List Group}

inductive Susp (decls : List DataDecl) (lib : List Group) : Thunk → Tm → Prop where
  | delay {env : List Tm} {source : List Thunk} {fuel group expr code} :
      compile decls lib fuel group expr = some code → Closed env.length (erase code) → Ready env →
      source.length ≤ env.length →
      (∀ (index : Nat) thunk arg, source[index]? = some thunk → env[index]? = some arg → Susp decls lib thunk arg) →
      Susp decls lib (.delay group expr source) (fill env 0 (erase code))

structure Env (decls : List DataDecl) (lib : List Group) (source : List Thunk) (env : List Tm) : Prop where
  ready : Ready env
  size : source.length ≤ env.length
  get : ∀ (index : Nat) thunk arg, source[index]? = some thunk → env[index]? = some arg → Susp decls lib thunk arg

theorem Susp.closed {thunk code} (rel : Susp decls lib thunk code) : Closed 0 code := by
  cases rel with
  | delay _ scope ok _ _ => exact close ok (by simpa using scope)

theorem Env.cons {source env thunk code} (ok : Env decls lib source env) (rel : Susp decls lib thunk code) :
    Env decls lib (thunk :: source) (code :: env) := by
  refine ⟨ok.ready.cons rel.closed, by simpa using ok.size, ?_⟩
  intro index item arg mem found
  cases index with
  | zero => simp at mem found; subst item arg; exact rel
  | succ index => exact ok.get index item arg mem found

inductive Delayed (decls : List DataDecl) (lib : List Group) : List Thunk → List Tm → Prop where
  | nil : Delayed decls lib [] []
  | cons {thunk code rest args} : Susp decls lib thunk code → Delayed decls lib rest args →
      Delayed decls lib (thunk :: rest) (code :: args)

theorem Delayed.ready {fields args} (rel : Delayed decls lib fields args) : Ready args := by
  induction rel with
  | nil => simp [Ready]
  | cons item _ ih => exact ih.cons item.closed

theorem Delayed.length {fields args} (rel : Delayed decls lib fields args) : args.length = fields.length := by
  induction rel <;> simp_all

theorem Delayed.push {fields args source env} (rel : Delayed decls lib fields args) (ok : Env decls lib source env) :
    Env decls lib (fields.reverse ++ source) (args.reverse ++ env) := by
  induction rel generalizing source env with
  | nil => exact ok
  | cons item _ ih => simpa using ih (ok.cons item)

theorem mapped {env source fuel group exprs codes} (ok : Env decls lib source env)
    (built : List.mapM (compile decls lib fuel group) exprs = some codes)
    (scope : ∀ item ∈ codes.map erase, Closed env.length item) :
    Delayed decls lib (exprs.map (fun expr => .delay group expr source)) ((codes.map erase).map (fill env 0)) := by
  induction exprs generalizing codes with
  | nil => simp at built; subst codes; exact .nil
  | cons expr rest ih =>
    rw [List.mapM_cons] at built
    obtain ⟨code, first, more⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨tail, later, last⟩ := Option.bind_eq_some_iff.mp more
    cases last
    exact .cons (.delay first (scope _ (by simp)) ok.ready ok.size ok.get)
      (ih later (fun item mem => scope item (by simp [mem])))

inductive Result (decls : List DataDecl) (lib : List Group) : Head → Tm → Prop where
  | fn {owner body source env fuel code} : Env decls lib source env →
      compile decls lib fuel owner body = some code → Closed (env.length + 1) (erase code) →
      Result decls lib (.fn owner body source) (fill env 0 (.lam (erase code)))
  | con {family tag : Nat} {fields args} {decl : DataDecl} {types : List Ty} : decls[family]? = some decl → decl.constructors[tag]? = some types →
      types.length = args.length → Delayed decls lib fields args →
      Result decls lib (.con family tag fields) (data decl.constructors.length tag args)

theorem handlersAt {fuel group} {types : List (List Ty)} {branches : List Expr} {codes : List Term}
    (same : types.length = branches.length)
    (built : (types.zip branches).mapM (fun pair => do
      return lambdas pair.1.length (← compile decls lib fuel group pair.2)) = some codes) :
    codes.length = types.length ∧ ∀ (tag : Nat) layout branch, types[tag]? = some layout → branches[tag]? = some branch →
      ∃ code, compile decls lib fuel group branch = some code ∧ codes[tag]? = some (lambdas layout.length code) := by
  induction types generalizing branches codes with
  | nil => simp at built; subst codes; simp
  | cons item rest ih =>
    cases branches with
    | nil => simp at same
    | cons branch more =>
      simp only [List.zip_cons_cons, List.mapM_cons] at built
      obtain ⟨arm, first, later⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨code, comp, eq⟩ := Option.bind_eq_some_iff.mp first
      cases eq
      obtain ⟨tail, done, last⟩ := Option.bind_eq_some_iff.mp later
      cases last
      obtain ⟨len, get⟩ := ih (by simpa using same) done
      refine ⟨by simp [len], ?_⟩
      intro tag layout expr hit found
      cases tag with
      | zero => simp at hit found; subst layout expr; exact ⟨_, comp, rfl⟩
      | succ tag => exact get tag layout expr hit found

theorem Env.delay {env source group expr fuel code} (ok : Env decls lib source env)
    (built : compile decls lib fuel group expr = some code) (scope : Closed env.length (erase code)) :
    Susp decls lib (.delay group expr source) (fill env 0 (erase code)) :=
  .delay built scope ok.ready ok.size ok.get

theorem invoke {source env group body fuel code thunk arg}
    (ok : Env decls lib source env) (built : compile decls lib fuel group body = some code)
    (scope : Closed (env.length + 1) (erase code)) (item : Susp decls lib thunk arg) :
    ∃ next, Red (.app (fill env 0 (.lam (erase code))) arg) next ∧
      Susp decls lib (.delay group body (thunk :: source)) next := by
  have step := Red.beta (body := fill env 1 (erase code)) item.closed
  rw [extend ok.ready] at step
  exact ⟨_, step, (ok.cons item).delay built scope⟩

theorem branch {source env group branches fuel codes family decl tag fields args}
    (ok : Env decls lib source env) (lookup : decls[family]? = some decl)
    (value : Result decls lib (.con family tag fields) args)
    (same : decl.constructors.length = List.length branches)
    (compiled : (decl.constructors.zip branches).mapM (fun pair => do
      return lambdas pair.1.length (← compile decls lib fuel group pair.2)) = some codes)
    (scope : ∀ item ∈ codes.map erase, Closed env.length item)
    {body} (selected : branches[tag]? = some body) :
    ∃ next, Red (.apps args ((codes.map erase).map (fill env 0))) next ∧
      Susp decls lib (.delay group body (fields.reverse ++ source)) next := by
  cases value with
  | @con _ _ _ values defn types found layout arity delayed =>
    cases lookup.symm.trans found
    obtain ⟨len, get⟩ := handlersAt same compiled
    obtain ⟨code, built, hit⟩ := get tag types body layout selected
    have bodyScope := scope (erase (lambdas types.length code)) (List.mem_map_of_mem (List.mem_of_getElem? hit))
    rw [eraseLams, scopeLams] at bodyScope
    have ready : Ready ((codes.map erase).map (fill env 0)) := by
      intro item mem
      obtain ⟨raw, present, rfl⟩ := List.mem_map.mp mem
      exact close ok.ready (by simpa using scope _ present)
    have arm : ((codes.map erase).map (fill env 0))[tag]? = some (fill env 0 (.lams values.length (erase code))) := by
      simp [List.getElem?_map, hit, eraseLams, arity]
    have step := select ready delayed.ready arm
    rw [List.length_map, List.length_map, len] at step
    refine ⟨_, step.join (applyMany ok.ready delayed.ready _), (delayed.push ok).delay built ?_⟩
    simpa [arity, Nat.add_comm] using bodyScope

set_option maxHeartbeats 2000000 in
theorem forcing {fuel thunk input head} (rel : Susp decls lib thunk input)
    (done : force lib fuel thunk = some head) :
    ∃ output, Red input output ∧ Result decls lib head output := by
  induction fuel generalizing thunk input head with
  | zero => cases done
  | succ fuel ih =>
    cases rel with
    | @delay env source budget group expr code built scope ready size get =>
      have ok : Env decls lib source env := ⟨ready, size, get⟩
      cases budget with
      | zero => cases built
      | succ budget =>
        rw [compile.eq_def] at built
        rw [force.eq_def] at done
        cases expr with
        | recur => cases built
        | var index =>
          cases built
          obtain ⟨item, found, eval⟩ := Option.bind_eq_some_iff.mp done
          have lt := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp found).choose size
          simp only [erase, fill, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
            List.getElem?_eq_getElem lt, Option.getD_some]
          exact ih (get index item _ found (List.getElem?_eq_getElem lt)) eval
        | ref index member params =>
          obtain ⟨body, hit, comp⟩ := Option.bind_eq_some_iff.mp built
          simp [hit] at done
          have empty : Env decls lib [] env := ⟨ready, Nat.zero_le _, by simp⟩
          exact ih (empty.delay comp scope) done
        | lam ann body =>
          obtain ⟨inner, comp, eq⟩ := Option.bind_eq_some_iff.mp built
          cases eq; cases done
          exact ⟨_, .refl, .fn ok comp scope⟩
        | bind ann arg body =>
          obtain ⟨inner, comp, next⟩ := Option.bind_eq_some_iff.mp built
          obtain ⟨val, argBuilt, eq⟩ := Option.bind_eq_some_iff.mp next
          cases eq
          simp only [erase, Closed] at scope
          obtain ⟨_, step, bodyRel⟩ := invoke ok comp scope.1 (ok.delay argBuilt scope.2)
          obtain ⟨_, rest, result⟩ := ih bodyRel done
          exact ⟨_, step.join rest, result⟩
        | app fn arg =>
          obtain ⟨left, fnBuilt, next⟩ := Option.bind_eq_some_iff.mp built
          obtain ⟨right, argBuilt, eq⟩ := Option.bind_eq_some_iff.mp next
          cases eq
          simp only [erase, Closed] at scope
          obtain ⟨closure, evaluated, eval⟩ := Option.bind_eq_some_iff.mp done
          cases closure with
          | con => cases eval
          | fn owner body captured =>
            obtain ⟨_, run, result⟩ := ih (ok.delay fnBuilt scope.1) evaluated
            cases result with
            | fn saved comp bodyScope =>
              obtain ⟨_, step, bodyRel⟩ := invoke saved comp bodyScope (ok.delay argBuilt scope.2)
              obtain ⟨_, rest, final⟩ := ih bodyRel eval
              exact ⟨_, (run.app .refl).join (step.join rest), final⟩
        | con family params tag fields =>
          cases done
          obtain ⟨decl, lookup, next⟩ := Option.bind_eq_some_iff.mp built
          obtain ⟨types, layout, more⟩ := Option.bind_eq_some_iff.mp next
          by_cases arity : types.length = fields.length
          · simp [guard, arity] at more
            obtain ⟨codes, comp, eq⟩ := Option.bind_eq_some_iff.mp more
            cases eq
            rw [eraseApps, scopeApps] at scope
            have delayed := mapped ok comp scope.2
            have len : ((codes.map erase).map (fill env 0)).length = fields.length :=
              delayed.length.trans (List.length_map ..)
            rw [eraseApps, fillApps]
            have step := form ready delayed.ready (List.getElem?_eq_some_iff.mp layout).choose
            rw [len] at step
            exact ⟨_, step, .con lookup layout (arity.trans len.symm) delayed⟩
          · simp [guard, arity] at more; cases more
        | casesOnData test ann branches family =>
          obtain ⟨decl, lookup, next⟩ := Option.bind_eq_some_iff.mp built
          by_cases same : decl.constructors.length = branches.length
          · simp [guard, same] at next
            obtain ⟨codes, compiled, more⟩ := Option.bind_eq_some_iff.mp next
            obtain ⟨scrutinee, comp, eq⟩ := Option.bind_eq_some_iff.mp more
            cases eq
            rw [eraseApps, scopeApps] at scope
            obtain ⟨value, evaluated, eval⟩ := Option.bind_eq_some_iff.mp done
            cases value with
            | fn => cases eval
            | con actual tag fields =>
              by_cases matchFamily : actual = family
              · subst actual
                simp [guard] at eval
                obtain ⟨body, selected, last⟩ := Option.bind_eq_some_iff.mp eval
                obtain ⟨_, run, result⟩ := ih (ok.delay comp scope.1) evaluated
                obtain ⟨_, step, bodyRel⟩ := branch ok lookup result same compiled scope.2 selected
                obtain ⟨_, rest, final⟩ := ih bodyRel last
                rw [eraseApps, fillApps]
                exact ⟨_, (run.spine _).join (step.join rest), final⟩
              · simp [guard, matchFamily] at eval; cases eval
          · simp [guard, same] at next; cases next

theorem Red.under {src dst} (run : Red src dst) (count : Nat) : Red (.lams count src) (.lams count dst) := by
  induction count with
  | zero => exact run
  | succ count ih => exact .lam ih

theorem observing {fuel thunk input value} (rel : Susp decls lib thunk input)
    (done : observe lib fuel thunk = some value) :
    ∃ output, Red input output ∧ encode decls value = some output := by
  induction fuel generalizing thunk input value with
  | zero => cases done
  | succ fuel ih =>
    rw [observe.eq_def] at done
    obtain ⟨head, eval, more⟩ := Option.bind_eq_some_iff.mp done
    cases head with
    | fn => cases more
    | con family tag fields =>
      obtain ⟨values, observed, eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      obtain ⟨_, run, result⟩ := forcing rel eval
      cases result with
      | @con _ _ _ args decl types lookup layout arity delayed =>
        have children {items terms outputs} (links : Delayed decls lib items terms)
            (read : items.mapM (observe lib fuel) = some outputs) :
            terms.length = outputs.length ∧ ∃ targets, outputs.mapM (encode decls) = some targets ∧
              ∀ fn next, Red fn next → Red (.apps fn terms) (.apps next targets) := by
          induction links generalizing outputs with
          | nil => simp at read; subst outputs; exact ⟨rfl, [], rfl, fun _ _ step => step⟩
          | cons link _ rest =>
            rw [List.mapM_cons] at read
            obtain ⟨item, first, later⟩ := Option.bind_eq_some_iff.mp read
            obtain ⟨tail, last, eq⟩ := Option.bind_eq_some_iff.mp later
            cases eq
            obtain ⟨target, step, enc⟩ := ih link first
            obtain ⟨len, targets, encs, steps⟩ := rest last
            exact ⟨by simp [len], target :: targets, by simp [List.mapM_cons, enc, encs],
              fun _ _ beginStep => steps _ _ (beginStep.app step)⟩
        obtain ⟨len, targets, enc, steps⟩ := children delayed observed
        refine ⟨data decl.constructors.length tag targets, run.join ((steps _ _ .refl).under _), ?_⟩
        rw [encode.eq_def]
        simp [lookup, layout, guard, arity.trans len, enc, data]

theorem guardedClosed {ctx code marks} (guarded : Guarded ctx code marks) : Closed ctx.length (erase code) := by
  induction guarded with
  | var lookup _ => exact (List.getElem?_eq_some_iff.mp lookup).choose
  | lam _ inner => exact inner
  | app _ _ left right =>
    rw [erase, Closed]
    exact ⟨left, by simpa [limit] using right⟩

theorem shareErase (term : Term) : erase (share term) = erase term := by
  suffices ∀ env seen next, erase (shareAux term env seen next).1 = erase term from this [] [] 0
  induction term with
  | var index path => intro env seen next; rw [shareAux]; split <;> rfl
  | lam ann body ih => intro env seen next; simp [shareAux, erase, ih]
  | app fn arg left right => intro env seen next; simp [shareAux, erase, left, right]

theorem adequate {main result} (admitted : Admits decls lib main result) : Adequate decls lib main := by
  intro value evaluated budget term built
  obtain ⟨fuel, done⟩ := evaluated
  obtain ⟨_, guarded⟩ := admitted_guard admitted built
  have closed : Closed 0 (erase term) := guardedClosed guarded
  have empty : Env decls lib [] [] := ⟨by simp [Ready], by decide, by simp⟩
  obtain ⟨output, run, encoded⟩ := observing (empty.delay built closed) done
  rw [fixed closed [] (Nat.le_refl _)] at run
  obtain ⟨reduct, steps, eq⟩ := run.lift (shareErase term)
  exact ⟨reduct, steps, by rw [eq]; exact encoded⟩

theorem pointer {main result value fuel term} (admitted : Admits decls lib main result)
    (eval : Evaluates lib main value) (built : compile decls lib fuel none main = some term) :
    ∃ expected, encode decls value = some expected ∧ QueryReads false (share term) [] [] expected := by
  obtain ⟨reduct, steps, encoded⟩ := adequate admitted value eval fuel term built
  exact ⟨_, encoded, pointer_value steps encoded⟩

theorem correct {main result}
    (ordered : Admits decls lib main result → ∀ fuel term,
      compile decls lib fuel none main = some term → OrderedReturns (share term)) :
    Correct decls lib main result := correct_of_ordered adequate ordered

theorem failure {main result value fuel term} (admitted : Admits decls lib main result)
    (eval : Evaluates lib main value) (built : compile decls lib fuel none main = some term)
    (failed : ¬ ∃ expected, encode decls value = some expected ∧ ReadsBack (share term) expected) :
    ∃ state target expected actual, Queried term state ∧ pstep term state = .parted ∧
      ReturnConflict term state target expected actual ∧ 0 < argDepth target ∧
      ∀ site count tag arity, term.sub site = some (constructor count tag arity) → tag < count →
        ¬ site <:+ target := by
  obtain ⟨_, steps, encoded⟩ := adequate admitted value eval fuel term built
  apply Classical.byContradiction
  intro absent
  apply failed
  refine ⟨_, encoded, graph_value ((ordered_share_iff term).mpr ?_) steps encoded⟩
  intro tape hist point num state run bad
  obtain ⟨target, expected, actual, conflict⟩ := parted_conflict point run bad
  refine absent ⟨state, target, expected, actual, ⟨tape, hist, num, point, run⟩, bad, conflict,
    conflict.local_binder point run, ?_⟩
  rintro site count tag arity found valid ⟨relative, eq⟩
  exact conflict_outside_constructor conflict found valid relative eq.symm

theorem ranked {main result}
    (ranks : Admits decls lib main result → ∀ fuel term, compile decls lib fuel none main = some term →
      ∃ marks, Guarded [] term marks ∧ LogRanks term marks ∧ TapeRanks term marks) :
    Correct decls lib main result := by
  apply correct
  intro admitted fuel term built
  obtain ⟨_, guarded, logs, tapes⟩ := ranks admitted fuel term built
  exact ordered_of_ranks guarded logs tapes

def questionsAt (tape : List Item) (hist : List Addr) (count : Nat) : PState :=
  ⟨.down [], tape ++ List.replicate count .q, [], hist⟩

inductive Clash (term : Term) : List Item → List Addr → Tm → Prop where
  | here {tape hist count index args questions state target expected actual} :
      questions ≤ count → PReach term (questionsAt tape hist questions) state →
      pstep term state = .parted → ReturnConflict term state target expected actual →
      Clash term tape hist (.lams count (.apps (.var index) args))
  | child {tape hist count index args state base offset ticket next field item} :
      PReach term (questionsAt tape hist count) state →
      pstep term state = .done (base ++ List.replicate offset .q ++ .p ticket :: List.replicate args.length .q) next →
      dropQ (base.map Item.side).reverse = (0, (base.map Item.side).reverse) →
      args[field]? = some item → Clash term (childTape base offset ticket field) next item →
      Clash term tape hist (.lams count (.apps (.var index) args))

theorem checked {term anc tape value} (distinct : Distinct term) (apart : Apart term)
    (query : QueryReads false term anc tape value) :
    ∀ hist, OutputPoint term tape hist → ¬ Clash term tape hist value →
      Reads term anc (stacksOf term Stacks.empty hist) (tape.map Item.side) value := by
  induction query with
  | @node frames inputs base count offset arity index ticket args out minimal clean resolve _ len _ ih =>
    intro hist point noClash
    subst arity
    have ordered (num : Nat) (le : num ≤ count) (state : PState)
        (reach : PReach term (questionsAt inputs hist num) state) (bad : pstep term state = .parted) : False := by
      obtain ⟨_, _, _, conflict⟩ := parted_conflict point reach bad
      exact noClash (.here le reach bad conflict)
    obtain ⟨fuel, produced⟩ := out
    obtain ⟨state, next, reach, done, run⟩ := prun_of_qeval fuel (questionsAt inputs hist count) _
      (ordered count (Nat.le_refl _)) produced
    have token := run_of_prun distinct apart Stacks.empty fuel _ _ _ run
    unfold questionsAt at token
    rw [abs_start] at token
    have sides : (base ++ List.replicate offset Item.q ++ Item.p ticket :: List.replicate args.length Item.q).map Item.side =
        base.map Item.side ++ List.replicate offset .q ++ .p :: List.replicate args.length .q := by simp [Item.side]
    rw [sides] at token
    refine Reads.node (sem_root.mpr ⟨fuel, token⟩) ?_ (parse_addr clean) resolve rfl ?_
    · intro num lt
      rintro ⟨_, result⟩
      obtain ⟨steps, actual⟩ := sem_root.mp result
      obtain ⟨amount, last, path, stop⟩ := minimal num lt
      have none := stuck_of_starved distinct apart Stacks.empty amount (questionsAt inputs hist num) last
        (ordered num (Nat.le_of_lt lt)) path stop steps
      unfold questionsAt at none
      rw [abs_start] at none
      rw [none] at actual; cases actual
    · intro field item hit
      have child : OutputPoint term (childTape base offset ticket field) next :=
        .arg point reach done (List.getElem?_eq_some_iff.mp hit).choose
      have result := ih field item hit next child (fun bad => noClash (.child reach done clean hit bad))
      rw [childTape_sides] at result
      exact result

theorem thunkReadback {thunk input value fuel term} (rel : Susp decls lib thunk input)
    (observed : observe lib fuel thunk = some value) (rep : erase term = input)
    (distinct : Distinct term) (apart : Apart term) :
    ∃ expected, encode decls value = some expected ∧ QueryReads false term [] [] expected ∧
      ∀ hist, OutputPoint term [] hist → ¬ Clash term [] hist expected →
        Reads term [] (stacksOf term Stacks.empty hist) [] expected := by
  obtain ⟨_, run, encoded⟩ := observing rel observed
  obtain ⟨reduct, steps, eq⟩ := run.lift rep
  subst_vars
  have query := pointer_value steps encoded
  exact ⟨_, encoded, query, checked distinct apart query⟩

theorem necessary {main result value fuel term} (admitted : Admits decls lib main result)
    (eval : Evaluates lib main value) (built : compile decls lib fuel none main = some term) :
    ∃ expected, encode decls value = some expected ∧
      (ReadsBack (share term) expected ∨ Clash (share term) [] [] expected) := by
  obtain ⟨expected, enc, query⟩ := pointer admitted eval built
  refine ⟨expected, enc, ?_⟩
  by_cases bad : Clash (share term) [] [] expected
  · exact .inr bad
  · exact .inl (checked (share_distinct term) (share_apart term) query [] .root bad)

end LSL.Source.Scott.Recursive
