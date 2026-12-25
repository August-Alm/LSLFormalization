import Formalization.Reservation

namespace LSL.Source.Scott.EvalPrefix.Closure

open Environment Reinstatement
open Calls.Reservation (reserveFrom sizes)

structure Frame where
  log : List Exit
  hist : List Addr

def Frame.atRoot (env : Frame) (root : Addr) : PState := ⟨.down root, [], env.log, env.hist⟩

def Frame.port (env : Frame) (tape : List Item) (older : List Addr) : Port :=
  ⟨tape, env.log, env.hist ++ older⟩

structure Call (t : Term) (site lam : Addr) (caller captured : Frame) : Prop where
  app : ∃ fn arg, t.sub site = some (.app fn arg)
  lambda : ∃ ann body, t.sub lam = some (.lam ann body)
  sized : (caller.atRoot site).Sized t
  compute : PReach t (caller.atRoot (.fn :: site)) (captured.atRoot lam)

theorem Call.enter {t site lam caller captured} (call : Call t site lam caller captured) :
    PReach t (caller.atRoot site) (captured.atRoot (.body :: lam)) := by
  obtain ⟨fn, arg, node⟩ := call.app
  obtain ⟨ann, body, head⟩ := call.lambda
  have path : PReach t ⟨.down (.fn :: site), [.q], caller.log, caller.hist⟩
      ⟨.down lam, [.q], captured.log, captured.hist⟩ := by
    simpa [Control.frame, Frame.atRoot] using Control.reach_frame call.compute [.q] []
  exact .head (by simp [pstep, Frame.atRoot, node]) (join path (.head (by simp [pstep, head, Frame.atRoot]) .refl))

theorem Call.apply {t site lam caller captured input output before after}
    (call : Call t site lam caller captured)
    (body : Pass t (.body :: lam) (captured.port input before) (captured.port output after)) :
    Pass t site (caller.port input before) (caller.port output after) := by
  obtain ⟨_, _, node⟩ := call.app
  exact reserveFrom (before := before) (after := after) call.enter ⟨_, node⟩ call.sized body

def Frame.request (env : Frame) (occ : Addr) (saved : List Exit) : Frame :=
  ⟨⟨occ, saved⟩ :: env.log, env.hist ++ [occ]⟩

def Frame.localUse (env : Frame) (saved : List Exit) : Frame :=
  ⟨saved ++ env.log, env.hist⟩

structure Use (t : Term) (lam occ : Addr) (saved : List Exit) : Prop where
  variableAt : ∃ index path, t.sub occ = some (.var index path) ∧ binder occ index = .inr lam
  depth : saved.length = argDepth occ - argDepth lam

def Available (t : Term) (lam occ : Addr) (captured : Frame) :=
  boundBy t lam captured.hist ++ [occ] = occ :: boundBy t lam captured.hist

theorem Use.align {t lam occ saved captured} (use : Use t lam occ saved)
    (ok : Available t lam occ captured) :
    Reinstatement.Matches t captured.hist [occ] (occ :: captured.hist) := by
  obtain ⟨index, path, node, hit⟩ := use.variableAt
  have target : binderOf t occ = some lam := by rw [binderOf, node]; simp [hit]
  intro addr
  rw [boundBy_append]
  by_cases eq : addr = lam
  · subst addr; simpa [Available, boundBy, target] using ok
  · simp [boundBy, target, Ne.symm eq]

theorem Call.fetch {t site lam caller captured occ saved}
    (call : Call t site lam caller captured) (use : Use t lam occ saved)
    (ok : Available t lam occ captured) :
    ∃ actual, PReach t ((captured.localUse saved).atRoot occ)
      ⟨.down (.arg :: site), [], (caller.request occ saved).log, actual⟩ ∧
      SameStacks t (caller.request occ saved).hist actual := by
  obtain ⟨fn, arg, app⟩ := call.app
  have valid : Reinstatement.Valid t (caller.atRoot (.fn :: site)) := by
    refine ⟨fn, ?_⟩
    change (t.sub site).bind (·.child .fn) = _; rw [app]; rfl
  have size : (caller.atRoot (.fn :: site)).Sized t :=
    ⟨by simpa [Frame.atRoot, Pos.addr] using call.sized.1, call.sized.2⟩
  obtain ⟨actual, back, aligned⟩ := reinstate call.compute valid size [.p ⟨occ, saved⟩] (use.align ok)
  obtain ⟨index, path, node, hit⟩ := use.variableAt
  refine ⟨actual, .head ?_ (join back (.head rfl .refl)), aligned⟩
  simp [pstep, Frame.atRoot, Frame.localUse, node, hit, ← use.depth, Control.frame, turn]

theorem Call.parameter {t site lam caller captured occ saved input output before after}
    (call : Call t site lam caller captured) (use : Use t lam occ saved)
    (ok : Available t lam occ captured)
    (sized : ((captured.localUse saved).atRoot occ).Sized t)
    (argument : Pass t (.arg :: site) ((caller.request occ saved).port input before)
      ((caller.request occ saved).port output after)) :
    Pass t occ ((captured.localUse saved).port input before) ((captured.localUse saved).port output after) := by
  obtain ⟨actual, path, same⟩ := call.fetch use ok
  obtain ⟨_, _, node, _⟩ := use.variableAt
  apply reserveFrom (before := before) (after := after) path ⟨_, node⟩ sized
  have extend (older : List Addr) : SameStacks t ((caller.request occ saved).hist ++ older) (actual ++ older) := by
    intro addr; rw [boundBy_append, boundBy_append, same addr]
  exact argument.adjust (extend before) (fun addr => (extend after addr).symm)

def Leads (t : Term) (root : Addr) (env : Frame) (dest : Addr) (result : Frame) :=
  ∃ actual, PReach t (env.atRoot root) ⟨.down dest, [], result.log, actual⟩ ∧ SameStacks t result.hist actual

theorem Leads.trans {t root env mid frame dest result}
    (first : Leads t root env mid frame) (next : Leads t mid frame dest result) :
    Leads t root env dest result := by
  obtain ⟨actual, path, same⟩ := first
  obtain ⟨_, run, finish⟩ := next
  obtain ⟨_, more, eq⟩ := replay run (hist := actual) same
  exact ⟨_, join path more, fun addr => (finish addr).trans (eq addr)⟩

theorem Leads.sized {t root env dest result} (path : Leads t root env dest result)
    (size : (env.atRoot root).Sized t) : (result.atRoot dest).Sized t := by
  obtain ⟨_, run, _⟩ := path
  have next := sizes run size
  exact next

abbrev Witness := Head → Addr → Frame → Prop

def Located (t : Term) (root : Addr) (env : Frame) (head : Head) (witness : Witness) :=
  ∃ dest result, Leads t root env dest result ∧ witness head dest result

theorem Located.prepend {t root env mid frame head witness} (path : Leads t root env mid frame)
    (found : Located t mid frame head witness) : Located t root env head witness := by
  obtain ⟨dest, result, next, ok⟩ := found
  exact ⟨dest, result, path.trans next, ok⟩

def Supplies (library : List Group) (t : Term) (witness : Witness) (limit : Nat)
    (thunk : Thunk) (target : Addr) (env : Frame) :=
  ∀ occ saved, (∃ index path, t.sub occ = some (.var index path) ∧ binder occ index = .inr target) →
    ((env.localUse saved).atRoot occ).Sized t →
    ∀ fuel < limit, ∀ head, force library fuel thunk = some head →
      Located t occ (env.localUse saved) head witness

def Env (library : List Group) (t : Term) (witness : Witness) (limit : Nat)
    (thunks : List Thunk) (root : Addr) (env : Frame) :=
  ∀ index thunk, thunks[index]? = some thunk → ∃ target,
    binder root index = .inr target ∧ Supplies library t witness limit thunk target env

def Ready (t : Term) (lam : Addr) (captured : Frame) :=
  ∀ occ saved, Use t lam occ saved → Available t lam occ captured

theorem ready_of_clear {t lam captured} (clear : boundBy t lam captured.hist = []) : Ready t lam captured := by
  intro occ saved _; simp [Available, clear]

theorem Call.extend {library t site lam caller captured witness limit thunks arg}
    (call : Call t site lam caller captured) (ready : Ready t lam captured)
    (closed : Env library t witness limit thunks lam captured)
    (argument : ∀ occ saved, Use t lam occ saved → ((caller.request occ saved).atRoot (.arg :: site)).Sized t →
      ∀ fuel < limit, ∀ head, force library fuel arg = some head →
        Located t (.arg :: site) (caller.request occ saved) head witness) :
    Env library t witness limit (arg :: thunks) (.body :: lam) captured := by
  intro index thunk lookup
  cases index with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup
    subst thunk
    refine ⟨lam, rfl, ?_⟩
    intro occ saved variableAt size fuel lt head done
    have len : captured.log.length = argDepth lam := by
      simpa [Frame.atRoot, Pos.addr] using (sizes call.enter call.sized).1
    have use : Use t lam occ saved := by
      have depth : saved.length + captured.log.length = argDepth occ := by
        simpa [Frame.atRoot, Frame.localUse, Pos.addr] using size.1
      exact ⟨variableAt, by omega⟩
    have path : Leads t occ (captured.localUse saved) (.arg :: site) (caller.request occ saved) :=
      call.fetch use (ready occ saved use)
    exact (argument occ saved use (path.sized size) fuel lt head done).prepend path
  | succ index => exact closed index thunk lookup

theorem Located.rehist {t root env head witness actual}
    (found : Located t root env head witness) (same : SameStacks t env.hist actual) :
    Located t root {env with hist := actual} head witness := by
  obtain ⟨dest, result, ⟨_, run, finish⟩, ok⟩ := found
  obtain ⟨_, path, eq⟩ := replay run (hist := actual) same
  exact ⟨dest, result, ⟨_, path, fun addr => (finish addr).trans (eq addr)⟩, ok⟩

theorem Env.rehist {library t witness limit thunks root env actual}
    (closed : Env library t witness limit thunks root env) (same : SameStacks t env.hist actual) :
    Env library t witness limit thunks root {env with hist := actual} := by
  intro index thunk lookup
  obtain ⟨target, hit, supply⟩ := closed index thunk lookup
  refine ⟨target, hit, ?_⟩
  intro occ saved use size fuel lt head done
  exact (supply occ saved use size fuel lt head done).rehist same

def Function (decls : List DataDecl) (library : List Group) (t : Term) (witness : Witness)
    (limit : Nat) : Witness
  | .fn owner body thunks, lam, captured =>
    (∃ budget code, compile decls library budget owner body = some code ∧
      t.sub lam = some (.lam .o code)) ∧ Ready t lam captured ∧ Env library t witness limit thunks lam captured
  | .con .., _, _ => False

theorem application {decls library t group fn arg env site caller fuel budget code head witness}
    (done : force library (fuel + 1) (.delay group (.app fn arg) env) = some head)
    (built : compile decls library (budget + 1) group (.app fn arg) = some code)
    (node : Term.sub t site = some code) (size : (Frame.atRoot caller site).Sized t)
    (function : ∀ owner body thunks fnCode,
      force library fuel (.delay group fn env) = some (.fn owner body thunks) →
      compile decls library budget group fn = some fnCode → t.sub (.fn :: site) = some fnCode →
      Located t (.fn :: site) caller (.fn owner body thunks) (Function decls library t witness fuel))
    (argument : ∀ argCode, compile decls library budget group arg = some argCode →
      t.sub (.arg :: site) = some argCode → ∀ occ saved,
      ((caller.request occ saved).atRoot (.arg :: site)).Sized t →
      ∀ smaller < fuel, ∀ result, force library smaller (.delay group arg env) = some result →
        Located t (.arg :: site) (caller.request occ saved) result witness)
    (bodyCase : ∀ owner body thunks fnCode,
      force library fuel (.delay group fn env) = some (.fn owner body thunks) →
      compile decls library budget group fn = some fnCode → t.sub (.fn :: site) = some fnCode →
      ∀ lam captured bodyBudget bodyCode,
      force library fuel (.delay owner body (.delay group arg env :: thunks)) = some head →
      compile decls library bodyBudget owner body = some bodyCode → t.sub (.body :: lam) = some bodyCode →
      (Frame.atRoot captured (.body :: lam)).Sized t →
      Env library t witness fuel (.delay group arg env :: thunks) (.body :: lam) captured →
      Located t (.body :: lam) captured head witness) :
    Located t site caller head witness := by
  rw [force.eq_def] at done
  cases fnEval : force library fuel (.delay group fn env) with
  | none => simp [fnEval] at done
  | some result =>
    cases result with
    | con => simp [fnEval] at done
    | fn owner body thunks =>
      simp [fnEval] at done
      rw [compile.eq_def] at built
      cases fnBuilt : compile decls library budget group fn with
      | none => simp [fnBuilt] at built
      | some fnCode =>
        cases argBuilt : compile decls library budget group arg with
        | none => simp [fnBuilt, argBuilt] at built
        | some argCode =>
          simp [fnBuilt, argBuilt] at built
          subst code
          have fnNode : t.sub (.fn :: site) = some fnCode := by
            change (t.sub site).bind (·.child .fn) = _; rw [node]; rfl
          have argNode : t.sub (.arg :: site) = some argCode := by
            change (t.sub site).bind (·.child .arg) = _; rw [node]; rfl
          obtain ⟨lam, captured, ⟨actual, run, same⟩, cert⟩ := function owner body thunks fnCode fnEval fnBuilt fnNode
          rw [Function] at cert
          obtain ⟨⟨bodyBudget, bodyCode, comp, atLam⟩, ready, closed⟩ := cert
          have call : Call t site lam caller {captured with hist := actual} :=
            ⟨⟨_, _, node⟩, ⟨_, _, atLam⟩, size, run⟩
          have ok : Ready t lam {captured with hist := actual} := by
            intro occ saved use
            simpa only [Available, same lam] using ready occ saved use
          have extended := call.extend ok (closed.rehist same) (fun occ saved _ => argument argCode argBuilt argNode occ saved)
          have sub : t.sub (.body :: lam) = some bodyCode := by
            change (t.sub lam).bind (·.child .body) = _; rw [atLam]; rfl
          have found := bodyCase owner body thunks fnCode fnEval fnBuilt fnNode lam _ bodyBudget bodyCode
            done comp sub (sizes call.enter size) extended
          exact found.prepend ⟨_, call.enter, fun _ => rfl⟩

theorem ready_of_unique {t lam captured}
    (unique : ∀ occ saved, Use t lam occ saved → Solo t occ) : Ready t lam captured := by
  intro occ saved use
  obtain ⟨index, path, node, hit⟩ := use.variableAt
  have target : binderOf t occ = some lam := by rw [binderOf, node]; simp [hit]
  have swap := (unique occ saved use).cross captured.hist [] lam
  simp only [List.append_nil, boundBy_append, boundBy_cons_of target] at swap
  simpa [Available, boundBy, target] using swap.symm

theorem ready_iff_clear {t lam captured left right first second}
    (one : Use t lam left first) (two : Use t lam right second) (different : left ≠ right) :
    Ready t lam captured ↔ boundBy t lam captured.hist = [] := by
  refine ⟨fun ready => ?_, ready_of_clear⟩
  have eq := ready left first one
  have eq' := ready right second two
  unfold Available at eq eq'
  cases stack : boundBy t lam captured.hist with
  | nil => rfl
  | cons occ rest =>
    rw [stack, List.cons_append] at eq eq'
    exact (different ((List.cons.inj eq).1.symm.trans (List.cons.inj eq').1)).elim

open Environment.Formation

theorem Leads.readback {t dest result count tag} (valid : tag < count)
    (path : Leads t [] ⟨[], []⟩ dest result) (observed : Observes t dest count tag 0) :
    ReadsBack (share t) (Tm.lams count (Tm.apps (.var (count - 1 - tag)) [])) := by
  have size : (Frame.atRoot ⟨[], []⟩ []).Sized t :=
    ⟨rfl, by simp [Frame.atRoot, PState.live, tapeExits, Exit.trees]⟩
  have len : result.log.length = argDepth dest := (path.sized size).1
  obtain ⟨actual, run, _⟩ := path
  obtain ⟨occ, unique, inspectAt⟩ := observed
  have pass := (inspectAt ⟨[], result.log, actual⟩ len).1
  have swap := unique.cross actual []
  simp only [List.append_nil] at swap
  have validRoot : Reinstatement.Valid t (Frame.atRoot ⟨[], []⟩ []) := ⟨t, rfl⟩
  apply leafOfPass (occ := occ) valid
  apply reserveFrom (initial := []) (before := []) (after := [occ]) run validRoot size
  rw [List.append_nil]
  exact pass.adjust (fun _ => rfl) (fun addr => (swap addr).symm)

def Stable (witness : Witness) :=
  ∀ head dest env older, witness head dest env → witness head dest {env with hist := env.hist ++ older}

theorem Located.older {t root env head witness} (found : Located t root env head witness)
    (stable : Stable witness) (older : List Addr) :
    Located t root {env with hist := env.hist ++ older} head witness := by
  obtain ⟨dest, result, ⟨actual, path, same⟩, ok⟩ := found
  refine ⟨dest, {result with hist := result.hist ++ older},
    ⟨actual ++ older, Control.reach_frame path [] older, ?_⟩, stable head dest result older ok⟩
  intro addr
  change boundBy t addr (result.hist ++ older) = _
  rw [boundBy_append, boundBy_append, same addr]

theorem Env.request {library t witness limit thunks site caller}
    (env : Env library t witness limit thunks site caller) (stable : Stable witness)
    (occ : Addr) (saved : List Exit) :
    Env library t witness limit thunks (.arg :: site) (caller.request occ saved) := by
  intro index thunk lookup
  obtain ⟨target, hit, supply⟩ := env index thunk lookup
  refine ⟨target, hit, ?_⟩
  intro addr extra use size fuel lt head done
  have prior : ((caller.localUse (extra ++ [⟨occ, saved⟩])).atRoot addr).Sized t := by
    simpa [Frame.localUse, Frame.request, Frame.atRoot, PState.Sized, PState.live] using size
  have found := (supply addr _ use prior fuel lt head done).older stable [occ]
  simpa [Frame.localUse, Frame.request] using found

def Handles (decls : List DataDecl) (library : List Group) (t : Term) (witness : Witness)
    (expr : Expr) (limit : Nat) :=
  ∀ {group env root frame fuel budget code head}, fuel ≤ limit →
    force library fuel (.delay group expr env) = some head →
    compile decls library budget group expr = some code → t.sub root = some code →
    (Frame.atRoot frame root).Sized t → Env library t witness fuel env root frame →
    Located t root frame head witness

theorem variableCase {decls library t witness index limit} :
    Handles decls library t witness (.var index) limit := by
  intro group env root frame fuel budget code head _ done built node sized closed
  cases fuel with
  | zero => cases done
  | succ fuel =>
    cases budget with
    | zero => cases built
    | succ budget =>
      rw [compile.eq_def] at built
      simp at built
      subst code
      rw [force.eq_def] at done
      cases lookup : env[index]? with
      | none => simp [lookup] at done
      | some thunk =>
        obtain ⟨_, hit, supply⟩ := closed index thunk lookup
        exact supply root [] ⟨index, [], node, hit⟩ sized fuel (Nat.lt_succ_self _) head (by simpa [lookup] using done)

theorem Env.shrink {library t witness limit thunks root frame smaller}
    (env : Env library t witness limit thunks root frame) (le : smaller ≤ limit) :
    Env library t witness smaller thunks root frame := by
  intro index thunk lookup
  obtain ⟨target, hit, supply⟩ := env index thunk lookup
  exact ⟨target, hit, fun occ saved use size fuel lt => supply occ saved use size fuel (Nat.lt_of_lt_of_le lt le)⟩

theorem applyOfEnv {decls library t group fn arg env site caller fuel budget code head witness}
    (done : force library (fuel + 1) (.delay group (.app fn arg) env) = some head)
    (built : compile decls library (budget + 1) group (.app fn arg) = some code)
    (node : Term.sub t site = some code) (size : (Frame.atRoot caller site).Sized t)
    (closed : Env library t witness fuel env site caller) (stable : Stable witness)
    (function : ∀ owner body thunks fnCode,
      force library fuel (.delay group fn env) = some (.fn owner body thunks) →
      compile decls library budget group fn = some fnCode → t.sub (.fn :: site) = some fnCode →
      Env library t witness fuel env (.fn :: site) caller →
      Located t (.fn :: site) caller (.fn owner body thunks) (Function decls library t witness fuel) ∧
      Handles decls library t witness body fuel)
    (argument : Handles decls library t witness arg fuel) : Located t site caller head witness := by
  have fnEnv : Env library t witness fuel env (.fn :: site) caller := fun index thunk => closed index thunk
  refine application done built node size (fun owner body thunks fnCode evalFn comp sub =>
    (function owner body thunks fnCode evalFn comp sub fnEnv).1) ?_ ?_
  · intro argCode comp sub occ saved sized smaller lt result evalArg
    exact argument (Nat.le_of_lt lt) evalArg comp sub sized ((closed.request stable occ saved).shrink (Nat.le_of_lt lt))
  · intro owner body thunks fnCode evalFn fnBuilt fnNode lam captured bodyBudget bodyCode evalBody comp sub sized extended
    exact (function owner body thunks fnCode evalFn fnBuilt fnNode fnEnv).2
      (Nat.le_refl _) evalBody comp sub sized extended

def Data (decls : List DataDecl) (t : Term) : Witness
  | .con family tag fields, dest, _ => Result decls t dest family tag fields.length
  | .fn .., _, _ => False

theorem dataStable (decls t) : Stable (Data decls t) := by
  intro head dest env older; cases head <;> exact id

theorem dataReadback {decls t family tag decl}
    (lookup : decls[family]? = some (decl : DataDecl)) (valid : tag < decl.constructors.length)
    (found : Located t [] ⟨[], []⟩ (.con family tag []) (Data decls t)) :
    ReadsBack (share t) (Tm.lams decl.constructors.length (Tm.apps (.var (decl.constructors.length - 1 - tag)) [])) := by
  obtain ⟨dest, result, path, ok⟩ := found
  rw [Data] at ok
  obtain ⟨_, _, entry, _, _, observed⟩ := ok
  rw [lookup] at entry
  cases entry
  exact path.readback valid observed

theorem curried {decls library t dom cod body first second fuel budget code head witness}
    (done : force library (fuel + 3) (.delay none (.app (.app (.lam dom (.lam cod body)) first) second) []) = some head)
    (built : compile decls library (budget + 4) none (.app (.app (.lam dom (.lam cod body)) first) second) = some code)
    (node : Term.sub t [] = some code) (stable : Stable witness)
    (left : Handles decls library t witness first (fuel + 2))
    (right : Handles decls library t witness second (fuel + 2))
    (inner : Handles decls library t witness body (fuel + 2)) :
    Located t [] ⟨[], []⟩ head witness := by
  have empty (root : Addr) (env : Frame) (limit : Nat) : Env library t witness limit [] root env := by
    intro index thunk lookup; simp at lookup
  have size : (Frame.atRoot ⟨[], []⟩ []).Sized t :=
    ⟨rfl, by simp [Frame.atRoot, PState.live, tapeExits, Exit.trees]⟩
  refine applyOfEnv done built node size (empty _ _ _) stable ?_ right
  intro owner actual thunks fnCode evalFn fnBuilt fnNode _
  change some (Head.fn none body [.delay none first []]) = _ at evalFn
  cases evalFn
  refine ⟨?_, @inner⟩
  have comp : ∃ bodyCode firstCode, compile decls library budget none body = some bodyCode ∧
      compile decls library (budget + 2) none first = some firstCode ∧
      fnCode = .app (.lam .o (.lam .o bodyCode)) firstCode := by
    have lam : compile decls library (budget + 2) none (.lam dom (.lam cod body)) =
        (compile decls library budget none body).map (fun term => .lam .o (.lam .o term)) := by
      simp [compile]; cases compile decls library budget none body <;> rfl
    rw [compile.eq_def] at fnBuilt
    cases bodyBuilt : compile decls library budget none body <;>
      cases firstBuilt : compile decls library (budget + 2) none first <;>
      simp [lam, bodyBuilt, firstBuilt] at fnBuilt ⊢
    exact fnBuilt.symm
  obtain ⟨bodyCode, firstCode, bodyBuilt, firstBuilt, rfl⟩ := comp
  have lamNode : t.sub [.fn, .fn] = some (.lam .o (.lam .o bodyCode)) := by
    change (t.sub [.fn]).bind (·.child .fn) = _; rw [fnNode]; rfl
  have argNode : t.sub [.arg, .fn] = some firstCode := by
    change (t.sub [.fn]).bind (·.child .arg) = _; rw [fnNode]; rfl
  have call : Call t [.fn] [.fn, .fn] ⟨[], []⟩ ⟨[], []⟩ :=
    ⟨⟨_, _, fnNode⟩, ⟨_, _, lamNode⟩, size, .refl⟩
  refine ⟨[.body, .fn, .fn], ⟨[], []⟩, ⟨[], call.enter, fun _ => rfl⟩, ?_⟩
  rw [Function]
  refine ⟨⟨_, _, bodyBuilt, ?_⟩, ready_of_clear rfl,
    call.extend (ready_of_clear rfl) (empty _ _ _) ?_⟩
  · change (t.sub [.fn, .fn]).bind (·.child .body) = _; rw [lamNode]; rfl
  · intro occ saved _ sized smaller lt result evalFirst
    exact left (Nat.le_of_lt lt) evalFirst firstBuilt argNode sized (empty _ _ _)

end LSL.Source.Scott.EvalPrefix.Closure
