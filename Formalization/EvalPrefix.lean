import Formalization.Reinstatement

namespace LSL.Source.Scott

def Solo (t : Term) (occ : Addr) :=
  ∀ target, binderOf t occ = some target → ∀ other, binderOf t other = some target → other = occ

theorem Solo.affine {t : Term} {root code occ target}
    (node : t.sub root = some code) (once : Affine.Once code)
    (hit : binderOf t occ = some target) (inside : root <:+ target) : Solo t occ := by
  intro binderAddr bound other same
  cases hit.symm.trans bound
  apply Classical.byContradiction
  intro different
  obtain ⟨ann, body, found, many⟩ := distinct_bound_many hit same different
  obtain ⟨relative, rfl⟩ := inside
  rw [sub_append, node] at found
  have few := (once_sub once (a := relative) (sub := .lam ann body) found).1
  omega

theorem Solo.swap {t occ} (unique : Solo t occ) (other : Addr) (older : List Addr) :
    SameStacks t (occ :: other :: older) (other :: occ :: older) := by
  intro target
  by_cases left : binderOf t occ = some target
  · by_cases right : binderOf t other = some target
    · rw [unique target left other right]
    · rw [boundBy_cons_of left, boundBy_cons_ne right, boundBy_cons_ne right, boundBy_cons_of left]
  · simp [boundBy, List.filter_cons, left]

theorem Solo.cross {t occ} (unique : Solo t occ) (fresh older : List Addr) :
    Reinstatement.Matches t [occ] (fresh ++ older) (fresh ++ occ :: older) := by
  intro target
  induction fresh with
  | nil => rfl
  | cons other rest ih =>
    change boundBy t target (occ :: other :: (rest ++ older)) =
      boundBy t target (other :: (rest ++ occ :: older))
    rw [unique.swap other _ target]
    change boundBy t target (occ :: (rest ++ older)) = _ at ih
    by_cases hit : binderOf t other = some target
    · rw [boundBy_cons_of hit, boundBy_cons_of hit, ih]
    · rw [boundBy_cons_ne hit, boundBy_cons_ne hit, ih]

namespace EvalPrefix

open Environment Environment.Formation

def Pass (t : Term) (addr : Addr) (input output : Port) :=
  ∃ hist, Route t addr input {output with hist := hist} ∧ SameStacks t output.hist hist

theorem Pass.exactRoute {t addr input output} (run : Route t addr input output) :
    Pass t addr input output := ⟨_, run, fun _ => rfl⟩

theorem Pass.adjust {t addr input output left right} (pass : Pass t addr input output)
    (start : SameStacks t input.hist left) (finish : SameStacks t right output.hist) :
    Pass t addr {input with hist := left} {output with hist := right} := by
  obtain ⟨hist, run, eq⟩ := pass
  obtain ⟨more, path, same⟩ := replay run start
  exact ⟨more, path, fun b => (finish b).trans ((eq b).trans (same b))⟩

theorem join {t first mid last} (left : PReach t first mid) (right : PReach t mid last) :
    PReach t first last := by
  induction left with
  | refl => exact right
  | head step _ ih => exact .head step (ih right)

theorem Pass.capture {t : Term} {call occ index body saved input output}
    (use : t.sub occ = some (.var index [])) (bound : binder occ index = .inr (.fn :: call))
    (lam : t.sub (.fn :: call) = some (.lam .o body))
    (depth : List.length saved = argDepth occ - argDepth (.fn :: call))
    (value : Pass t (.arg :: call) (argument occ saved input) (argument occ saved output)) :
    Pass t occ (under saved input) (under saved output) := by
  obtain ⟨hist, run, eq⟩ := value
  have hit : binderOf t occ = some (.fn :: call) := by simp [binderOf, use, bound]
  have pop : popNewest t (.fn :: call) (occ :: output.hist) = some (occ, output.hist) := by
    simp [popNewest, hit]
  obtain ⟨remaining, actual, same⟩ := eq.pop pop
  refine ⟨remaining, capturedWith (input := input) (output := {output with hist := remaining})
    use bound lam depth ?_ actual, same⟩
  exact .head rfl (join run (.head rfl .refl))

theorem Pass.bind {t : Term} {root value body input output}
    (node : t.sub root = some (.app (.lam .o body) value))
    (run : Pass t (.body :: .fn :: root) input output) : Pass t root input output := by
  obtain ⟨hist, path, eq⟩ := run
  have lam : t.sub (.fn :: root) = some (.lam .o body) := by
    change (t.sub root).bind (·.child .fn) = _
    rw [node]; rfl
  refine ⟨hist, .head (s' := atPos (.down (.fn :: root)) (ask 1 input)) ?_
    (.head ?_ (join path (.head rfl (.head rfl .refl)))), eq⟩
  · simp [pstep, atPos, node, ask]
  · simp [pstep, atPos, lam, ask]

theorem Pass.select {t : Term} {root test before handler after ticket input output entered leaving}
    (node : t.sub root = some (List.foldl Term.app test (before ++ handler :: after)))
    (forward : Pass t (testAt root before.length after.length)
      (inspect before.length after.length input) (answer before.length 0 ticket entered))
    (branch : Pass t (armAt root after.length) (armEnv ticket entered) (armEnv ticket leaving))
    (backward : Pass t (testAt root before.length after.length)
      (answer before.length 0 ticket leaving) (inspect before.length after.length output)) :
    Pass t root input output := by
  obtain ⟨first, front, same⟩ := forward
  obtain ⟨mid, middle, eq⟩ := branch.adjust (left := first) (right := leaving.hist) same (fun _ => rfl)
  obtain ⟨last, back, final⟩ := backward.adjust (left := mid) (right := output.hist) eq (fun _ => rfl)
  exact ⟨last, eliminate (input := input) (output := {output with hist := last})
    (entered := {entered with hist := first}) (leaving := {leaving with hist := mid})
    (token := ticket) node front middle back, final⟩

def Observes (t : Term) (root : Addr) (count tag arity : Nat) :=
  ∃ occ, Solo t occ ∧ ∀ port : Port, port.log.length = argDepth root →
    let query := inspect tag (count - (tag + 1)) port
    let reply := answer tag arity ⟨occ, []⟩ (mark occ port)
    Pass t root query reply ∧ Pass t root reply query

private theorem bodyInside (root : Addr) (count : Nat) : root <:+ bodyAt count root := by
  induction count generalizing root with
  | zero => exact ⟨[], rfl⟩
  | succ count ih => exact (List.suffix_cons .body root).trans (ih _)

theorem formedSolo {t : Term} {root count tag} {values : List Term} (valid : tag < count)
    (node : t.sub root = some (values.foldl Term.app (constructor count tag values.length))) :
  Solo t (headOcc root count values.length) := by
  have info := setup valid node
  have hit : binderOf t (headOcc root count values.length) = some (handler root tag values.length) := by
    simp [binderOf, info.use, (headFacts root count tag values.length valid).1]
  have sub := (Environment.descend (args := values) node ⟨[], [], []⟩).1
  exact Solo.affine sub (constructor_once _ _ _ valid) hit
    ((bodyInside _ values.length).trans (bodyInside _ tag))

theorem formed {t : Term} {root count tag} {values : List Term} (valid : tag < count)
    (node : t.sub root = some (values.foldl Term.app (constructor count tag values.length))) :
    Observes t root count tag values.length := by
  refine ⟨_, formedSolo valid node, ?_⟩
  intro port _
  have pair := inspection (values := values) valid rfl node port
  exact ⟨.exactRoute pair.1, .exactRoute pair.2⟩

theorem Observes.bind {t : Term} {root value body count tag arity}
    (node : t.sub root = some (.app (.lam .o body) value))
    (inner : Observes t (.body :: .fn :: root) count tag arity) : Observes t root count tag arity := by
  obtain ⟨occ, unique, routes⟩ := inner
  refine ⟨occ, unique, fun port len => ?_⟩
  have pair := routes port (by simpa [argDepth] using len)
  exact ⟨.bind node pair.1, .bind node pair.2⟩

theorem Observes.capture {t : Term} {call occ index body count tag arity}
    (use : t.sub occ = some (.var index [])) (bound : binder occ index = .inr (.fn :: call))
    (lam : t.sub (.fn :: call) = some (.lam .o body))
    (arg : Observes t (.arg :: call) count tag arity) : Observes t occ count tag arity := by
  obtain ⟨head, unique, routes⟩ := arg
  refine ⟨head, unique, ?_⟩
  intro port len
  let depth := argDepth occ - argDepth (.fn :: call)
  let saved := port.log.take depth
  let base := {port with log := port.log.drop depth}
  have le := (binder_above bound).1
  have amount : saved.length = depth := by simp [saved, len, depth]
  have valid : (argument occ saved base).log.length = argDepth (.arg :: call) := by
    simp only [argument, base, List.length_cons, List.length_drop, len, depth]
    simp [argDepth] at le ⊢
    omega
  have eq : under saved base = port := by simp [under, base, saved]
  let query := inspect tag (count - (tag + 1)) base
  let reply := answer tag arity ⟨head, []⟩ (mark head base)
  obtain ⟨front, back⟩ := routes _ valid
  have swap := unique.swap occ port.hist
  have left : Pass t (.arg :: call) (argument occ saved query) (argument occ saved reply) :=
    front.adjust (fun _ => rfl) (fun target => (swap target).symm)
  have right : Pass t (.arg :: call) (argument occ saved reply) (argument occ saved query) :=
    back.adjust swap (fun _ => rfl)
  have paths := And.intro (Pass.capture use bound lam amount left) (Pass.capture use bound lam amount right)
  rw [← eq]
  exact paths

private theorem fnDepth (root : Addr) (count : Nat) : argDepth (fnAt root count) = argDepth root := by
  induction count with
  | zero => rfl
  | succ count ih => simpa [fnAt, argDepth] using ih

theorem Observes.select {t : Term} {root test before handler after count tag arity}
    (node : t.sub root = some (List.foldl Term.app test (before ++ handler :: after)))
    (selector : Observes t (testAt root before.length after.length)
      (before.length + 1 + after.length) before.length 0)
    (branch : Observes t (armAt root after.length) count tag arity) :
    Observes t root count tag arity := by
  obtain ⟨ticket, unique, dispatch⟩ := selector
  obtain ⟨head, single, body⟩ := branch
  refine ⟨head, single, ?_⟩
  intro port len
  let token : Exit := ⟨ticket, []⟩
  let query := inspect tag (count - (tag + 1)) port
  let reply := answer tag arity ⟨head, []⟩ (mark head port)
  have depth : argDepth (testAt root before.length after.length) = argDepth root := by
    rw [testAt, fnDepth]; simp [argDepth, show (fnAt root after.length).count .arg = _ from fnDepth root after.length]
  have entered := dispatch query (depth.symm ▸ len)
  have leaving := dispatch reply (depth.symm ▸ len)
  rw [Nat.add_sub_cancel_left] at entered leaving
  have branchDepth : (armEnv token (mark ticket port)).log.length = argDepth (armAt root after.length) := by
    change port.log.length + 1 = _
    rw [len, armAt]; simp [argDepth, show (fnAt root after.length).count .arg = _ from fnDepth root after.length]
  obtain ⟨front, back⟩ := body _ branchDepth
  have swap := unique.swap head port.hist
  have left : Pass t (armAt root after.length) (armEnv token (mark ticket query))
      (armEnv token (mark ticket reply)) := front.adjust (fun _ => rfl) swap
  have right : Pass t (armAt root after.length) (armEnv token (mark ticket reply))
      (armEnv token (mark ticket query)) := back.adjust (fun target => (swap target).symm) (fun _ => rfl)
  exact ⟨Pass.select node entered.1 left leaving.2, Pass.select node leaving.1 right entered.2⟩

theorem Pass.parameterAt {t : Term} {call site idx context param index body saved input output prior}
  (fnNode : t.sub (.fn :: call) = some (.lam .o context))
  (fnUse : t.sub (.fn :: site) = some (.var idx []))
  (bindFn : binder (.fn :: site) idx = .inr (.fn :: call))
  (len : List.length prior = argDepth (.fn :: site) - argDepth (.fn :: call))
    (lambda : t.sub (.arg :: call) = some (.lam .o body))
    (use : t.sub param = some (.var index []))
    (bound : binder param index = .inr (.arg :: call))
    (depth : List.length saved = argDepth param - argDepth (.arg :: call))
    (value : Pass t (.arg :: site)
      (argument param saved (under prior input)) (argument param saved (under prior output))) :
    Pass t param (under saved (argument (.fn :: site) prior input))
      (under saved (argument (.fn :: site) prior output)) := by
  have hit : binderOf t param = some (.arg :: call) := by simp [binderOf, use, bound]
  have other : binderOf t (.fn :: site) = some (.fn :: call) := by
    simp [binderOf, fnUse, bindFn]
  obtain ⟨hist, path, same⟩ := value
  have pop : popNewest t (.arg :: call) (param :: output.hist) = some (param, output.hist) := by
    simp [popNewest, hit]
  obtain ⟨rest, actual, final⟩ := same.pop pop
  let caller := Dir.fn :: site
  have before : PReach t (atPos (.up (.arg :: call)) (pushed param saved (argument caller prior input)))
      (atPos (.down (.arg :: site)) (argument param saved (under prior input))) := by
    apply stop_reach (n := 3)
    simp [stop, atPos, pushed, argument, under, pstep, fnNode, popNewest, caller, other, hit, Exit.occ, Exit.saved]
  have after : PReach t (atPos (.up (.arg :: site))
      {argument param saved (under prior output) with hist := hist})
      (atPos (.down (.arg :: call)) {pushed param saved (argument caller prior output) with hist := caller :: hist}) := by
    apply stop_reach (n := 3)
    simp at len
    simp [stop, atPos, pushed, argument, under, pstep, fnUse, caller, bindFn, ← len]
  refine ⟨caller :: rest, capturedWith (input := argument caller prior input)
    (output := {argument caller prior output with hist := caller :: rest}) use bound lambda depth
    (join before (join path after)) ?_, ?_⟩
  · simp [popNewest, caller, other, actual]
  · intro target
    change boundBy t target (caller :: output.hist) = _
    by_cases found : binderOf t caller = some target
    · rw [boundBy_cons_of found, boundBy_cons_of found, final target]
    · rw [boundBy_cons_ne found, boundBy_cons_ne found, final target]

theorem Pass.parameter {t : Term} {call arg param index body saved input output}
    (fnNode : t.sub (.fn :: call) = some (.lam .o (.app (.var 0 []) arg)))
    (lambda : t.sub (.arg :: call) = some (.lam .o body))
    (use : t.sub param = some (.var index []))
    (bound : binder param index = .inr (.arg :: call))
    (depth : List.length saved = argDepth param - argDepth (.arg :: call))
    (value : Pass t (.arg :: .body :: .fn :: call)
      (argument param saved input) (argument param saved output)) :
    Pass t param (under saved (argument (Returns.useAt call) [] input))
      (under saved (argument (Returns.useAt call) [] output)) := by
  apply parameterAt (site := .body :: .fn :: call) (idx := 0) (prior := []) fnNode ?_ rfl
    (by simp [argDepth]) lambda use bound depth value
  change ((t.sub (.fn :: call)).bind (·.child .body)).bind (·.child .fn) = _
  rw [fnNode]; rfl

theorem Pass.invokeAt {t : Term} {call site idx arg context body input output prior}
    (fnNode : t.sub (.fn :: call) = some (.lam .o context))
    (app : t.sub site = some (.app (.var idx []) arg))
    (bindFn : binder (.fn :: site) idx = .inr (.fn :: call))
    (len : List.length prior = argDepth (.fn :: site) - argDepth (.fn :: call))
    (lam : t.sub (.arg :: call) = some (.lam .o body))
    (inner : Pass t (.body :: .arg :: call) (argument (.fn :: site) prior input)
      (argument (.fn :: site) prior output)) : Pass t site (under prior input) (under prior output) := by
  have use : t.sub (.fn :: site) = some (.var idx []) := by
    change (t.sub site).bind _ = _; rw [app]; rfl
  have argPass : Pass t (.arg :: call) (argument (.fn :: site) prior (ask 1 input))
      (argument (.fn :: site) prior (ask 1 output)) := by
    obtain ⟨hist, run, same⟩ := inner
    refine ⟨hist, .head ?_ (join run (.head rfl .refl)), same⟩
    simp [pstep, atPos, argument, ask, lam]
  obtain ⟨hist, path, same⟩ := Pass.capture (input := ask 1 input) (output := ask 1 output)
    (saved := prior) use bindFn fnNode len argPass
  refine ⟨hist, .head ?_ (join path (.head rfl .refl)), same⟩
  simp [pstep, atPos, app, ask, under]

theorem Pass.invoke {t : Term} {call arg body input output}
    (fnNode : t.sub (.fn :: call) = some (.lam .o (.app (.var 0 []) arg)))
    (lam : t.sub (.arg :: call) = some (.lam .o body))
    (inner : Pass t (.body :: .arg :: call) (argument (Returns.useAt call) [] input)
      (argument (Returns.useAt call) [] output)) : Pass t (.body :: .fn :: call) input output := by
  have app : t.sub (.body :: .fn :: call) = some (.app (.var 0 []) arg) := by
    change (t.sub (.fn :: call)).bind _ = _; rw [fnNode]; rfl
  exact invokeAt (input := input) (output := output) (prior := []) fnNode app rfl
    (by simp [argDepth]) lam inner

def Portal (t : Term) (addr origin : Addr) (test : Term) (patternRoot : Addr)
    (prefixLog sourceLog : List Exit) (pending carry : List Addr) :=
  t.sub origin = some test ∧
  (∀ index addr', addr' ∈ pending → binderOf t addr' ≠ some (bodyAt index patternRoot)) ∧
  (∀ index addr', addr' ∈ carry → binderOf t addr' ≠ some (bodyAt index patternRoot)) ∧
  ∀ (input output : Port), input.log = prefixLog → output.log = prefixLog →
    let source := fun (port : Port) => {port with log := sourceLog, hist := pending ++ port.hist}
    Pass t origin (source input) (source output) →
      Pass t addr {input with hist := carry ++ input.hist} {output with hist := carry ++ output.hist}

abbrev FieldLink (t : Term) (addr origin : Addr) (test : Term) (patternRoot : Addr)
    (prefixLog sourceLog : List Exit) (pending : List Addr) :=
  Portal t addr origin test patternRoot prefixLog sourceLog pending []

theorem FieldLink.lookup {t : Term} {addr call idx body test arm saved log}
    (use : t.sub addr = some (.var idx [])) (bound : binder addr idx = .inr (.fn :: call))
    (lam : t.sub (.fn :: call) = some (.lam .o body))
    (depth : List.length saved = argDepth addr - argDepth (.fn :: call))
    (node : t.sub (.arg :: call) = some test) :
    FieldLink t addr (.arg :: call) test (.arg :: arm) (saved ++ log) (⟨addr, saved⟩ :: log) [addr] := by
  refine ⟨node, ?_, by simp, ?_⟩
  · intro index other mem
    simp only [List.mem_singleton] at mem
    subst other
    have diff (num : Nat) (edge : Dir) (base : Addr) (ne : edge ≠ .fn) :
        bodyAt num (edge :: base) ≠ .fn :: call := by
      induction num generalizing edge base with
      | zero => simp [bodyAt, ne]
      | succ num ih => exact ih .body _ (by decide)
    simp [binderOf, use, bound, Ne.symm (diff index .arg arm (by decide))]
  intro input output left right
  rcases input with ⟨first, firstLog, initial⟩
  rcases output with ⟨last, lastLog, final⟩
  change firstLog = _ at left
  change lastLog = _ at right
  subst firstLog lastLog
  exact fun path => Pass.capture (input := ⟨first, log, initial⟩) (output := ⟨last, log, final⟩)
    use bound lam depth path

theorem Portal.parameterAt {t : Term} {call site idx context arg param index body saved log arm prior}
  (fnNode : t.sub (.fn :: call) = some (.lam .o context))
  (fnUse : t.sub (.fn :: site) = some (.var idx []))
  (bindFn : binder (.fn :: site) idx = .inr (.fn :: call))
  (len : List.length prior = argDepth (.fn :: site) - argDepth (.fn :: call))
    (lambda : t.sub (.arg :: call) = some (.lam .o body))
    (use : t.sub param = some (.var index []))
    (bound : binder param index = .inr (.arg :: call))
    (depth : List.length saved = argDepth param - argDepth (.arg :: call))
    (node : t.sub (.arg :: site) = some arg)
    (inside : (.arg :: call) <:+ arm) :
    Portal t param (.arg :: site) arg (.arg :: arm)
      (saved ++ ⟨.fn :: site, prior⟩ :: log) (⟨param, saved⟩ :: (prior ++ log)) [param] [.fn :: site] := by
  have longer (num : Nat) (base : Addr) : base.length ≤ (bodyAt num base).length := by
    induction num generalizing base with
    | zero => exact Nat.le_refl _
    | succ num ih => exact Nat.le_trans (by simp) (ih (.body :: base))
  have diff (num : Nat) (edge : Dir) : edge :: call ≠ bodyAt num (.arg :: arm) := by
    have le := inside.length_le
    have lt := longer num (.arg :: arm)
    intro eq
    have len := congrArg List.length eq
    simp only [List.length_cons] at le lt len; omega
  refine ⟨node, ?_, ?_, ?_⟩
  · intro num other mem; cases List.mem_singleton.mp mem
    simp [binderOf, use, bound, diff]
  · intro num other mem; cases List.mem_singleton.mp mem
    simp [binderOf, fnUse, bindFn, diff]
  rintro ⟨first, left, initial⟩ ⟨last, right, final⟩ start finish
  change left = _ at start
  change right = _ at finish
  subst left right
  exact fun path => Pass.parameterAt (input := ⟨first, log, initial⟩) (output := ⟨last, log, final⟩)
    fnNode fnUse bindFn len lambda use bound depth path

theorem Portal.parameter {t : Term} {call arg param index body saved log arm}
    (fnNode : t.sub (.fn :: call) = some (.lam .o (.app (.var 0 []) arg)))
    (lambda : t.sub (.arg :: call) = some (.lam .o body))
    (use : t.sub param = some (.var index []))
    (bound : binder param index = .inr (.arg :: call))
    (depth : List.length saved = argDepth param - argDepth (.arg :: call))
    (node : t.sub (.arg :: .body :: .fn :: call) = some arg)
    (inside : (.arg :: call) <:+ arm) :
    Portal t param (.arg :: .body :: .fn :: call) arg (.arg :: arm)
      (saved ++ ⟨Returns.useAt call, []⟩ :: log) (⟨param, saved⟩ :: log) [param] [Returns.useAt call] := by
  have fnUse : t.sub (.fn :: .body :: .fn :: call) = some (.var 0 []) := by
    change ((t.sub (.fn :: call)).bind (·.child .body)).bind (·.child .fn) = _
    rw [fnNode]; rfl
  exact parameterAt (prior := []) fnNode fnUse rfl (by simp [argDepth]) lambda use bound depth node inside

private theorem exchange {t occ target pending} (hit : binderOf t occ = some target)
    (clear : ∀ addr ∈ pending, binderOf t addr ≠ some target) (hist : List Addr) :
    SameStacks t (occ :: (pending ++ hist)) (pending ++ occ :: hist) := by
  intro binderAddr
  rw [boundBy_append]
  by_cases eq : binderAddr = target
  · subst binderAddr
    have nil : boundBy t target pending = [] := by
      induction pending with
      | nil => rfl
      | cons addr more ih =>
        rw [boundBy_cons_ne (clear addr (by simp)), ih (fun other mem => clear other (by simp [mem]))]
    rw [boundBy_cons_of hit, boundBy_append, nil, boundBy_cons_of hit]; rfl
  · have ne : binderOf t occ ≠ some binderAddr := by simp [hit, Ne.symm eq]
    rw [boundBy_cons_ne ne, boundBy_append, boundBy_cons_ne ne]

theorem Pass.linkedField {t : Term} {call count size occ saved varIndex rest input output}
    {earlier before after : List Term} {value : Term}
    {root test log sourceLog pending carry}
    (valid : earlier.length < count) (eq : size = before.length + 1 + after.length)
    (node : t.sub call = some (.app (earlier.foldl Term.app test) (lambdas before.length (.lam .o rest))))
    (link : Portal t (selector call earlier.length) root
      ((before ++ value :: after).foldl Term.app (constructor count earlier.length size))
      (.arg :: call) log sourceLog pending carry)
    (distinct : handler root earlier.length size ≠ bodyAt before.length (.arg :: call))
    (unique : Solo t (headOcc root count size))
    (use : t.sub occ = some (.var varIndex []))
    (bound : binder occ varIndex = .inr (bodyAt before.length (.arg :: call)))
    (depth : List.length saved = argDepth occ - argDepth (bodyAt before.length (.arg :: call)))
    (route : let load := fun (port : Port) => child root count size after.length ⟨occ, saved⟩
               (mark occ {port with log := sourceLog, hist := pending ++ port.hist})
             Pass t (armAt root after.length) (load input) (load output)) :
    let wrap := fun (port : Port) => under saved (armEnv (token root count size)
      (mark (headOcc root count size) {port with log := log, hist := carry ++ port.hist}))
    Pass t occ (wrap input) (wrap output) := by
  obtain ⟨formed, clear, safe, transport⟩ := link
  have info : Setup t root count earlier.length size := by
    have len : (before ++ value :: after).length = size := by simp; omega
    rw [← len] at formed ⊢
    exact setup valid formed
  have hit : binderOf t occ = some (bodyAt before.length (.arg :: call)) := by simp [binderOf, use, bound]
  have outside : binderOf t occ ≠ some (handler root earlier.length size) := by
    rw [hit]; exact fun same => distinct (Option.some.inj same).symm
  obtain ⟨active, path, same⟩ := route
  have expected := childPop info eq [] (occ :: (pending ++ output.hist)) (by simp)
  obtain ⟨remaining, pop, aligned⟩ := same.pop expected
  have query := field (input := {input with log := sourceLog, hist := pending ++ input.hist})
    (output := {output with log := sourceLog, hist := remaining})
    (saved := saved) valid eq formed outside path pop
  have other : binderOf t (headOcc root count size) ≠ some (bodyAt before.length (.arg :: call)) := by
    simp [binderOf, info.use, (headFacts root count earlier.length size valid).1,
      show handler root earlier.length size ≠ bodyAt before.length (.arg :: call) from distinct]
  change SameStacks t (occ :: (pending ++ output.hist)) remaining at aligned
  let ticket := headOcc root count size
  let requestAt := fun (port : Port) => fieldQuery earlier.length before.length (token root count size)
    occ saved (mark ticket {port with log := log})
  have move (hist : List Addr) : SameStacks t (ticket :: occ :: (pending ++ hist))
      (pending ++ occ :: ticket :: hist) := by
    intro target
    exact (unique.cross (occ :: pending) hist target).trans (exchange hit (clear _) (ticket :: hist) target)
  have path : Pass t root (fieldQuery earlier.length before.length (token root count size) occ saved
      (mark ticket {input with log := sourceLog, hist := pending ++ input.hist}))
      {requestAt output with log := sourceLog, hist := pending ++ (requestAt output).hist} := by
    refine ⟨ticket :: remaining, query, fun target => ((move output.hist target).symm.trans ?_)⟩
    by_cases found : binderOf t ticket = some target
    · rw [boundBy_cons_of found, boundBy_cons_of found, aligned target]
    · rw [boundBy_cons_ne found, boundBy_cons_ne found, aligned target]
  have start : SameStacks t (occ :: ticket :: (pending ++ input.hist)) (pending ++ occ :: ticket :: input.hist) :=
    fun target => (unique.swap occ _ target).symm.trans (move input.hist target)
  have lifted := transport (requestAt input) (requestAt output) rfl rfl
    (path.adjust start (fun _ => rfl))
  have align (hist : List Addr) : SameStacks t (occ :: ticket :: (carry ++ hist))
      (carry ++ occ :: ticket :: hist) := by
    intro target
    have eq : boundBy t target (ticket :: (carry ++ hist)) = boundBy t target (carry ++ ticket :: hist) :=
      unique.cross carry hist target
    refine Eq.trans ?_ (exchange hit (safe _) (ticket :: hist) target)
    by_cases found : binderOf t occ = some target
    · rw [boundBy_cons_of found, boundBy_cons_of found, eq]
    · rw [boundBy_cons_ne found, boundBy_cons_ne found, eq]
  obtain ⟨hist, run, same⟩ := lifted.adjust (left := occ :: ticket :: (carry ++ input.hist))
    (right := occ :: ticket :: (carry ++ output.hist)) (fun target => (align _ target).symm) (align _)
  have top : popNewest t (bodyAt before.length (.arg :: call)) (occ :: ticket :: (carry ++ output.hist)) =
      some (occ, ticket :: (carry ++ output.hist)) := by simp [popNewest, hit]
  obtain ⟨last, actual, final⟩ := same.pop top
  exact ⟨last, pattern (input := mark ticket {input with log := log, hist := carry ++ input.hist})
    (output := {output with log := log, hist := last}) (token := token root count size)
    node use bound depth run actual, final⟩

theorem FieldLink.direct {t : Term} {root code patternRoot log} (node : t.sub root = some code) :
    FieldLink t root root code patternRoot log log [] := by
  refine ⟨node, by simp, by simp, ?_⟩
  rintro ⟨_, left, _⟩ ⟨_, right, _⟩ first last
  change left = log at first
  change right = log at last
  subst left right
  exact fun path => path

theorem Pass.patternField {t : Term} {call count size occ saved varIndex rest input output}
    {earlier before after : List Term} {value : Term}
    (valid : earlier.length < count) (eq : size = before.length + 1 + after.length)
    (node : t.sub call = some (.app (earlier.foldl Term.app
      ((before ++ value :: after).foldl Term.app (constructor count earlier.length size)))
      (lambdas before.length (.lam .o rest))))
    (use : t.sub occ = some (.var varIndex []))
    (bound : binder occ varIndex = .inr (bodyAt before.length (.arg :: call)))
    (depth : List.length saved = argDepth occ - argDepth (bodyAt before.length (.arg :: call)))
    (route : let root := selector call earlier.length
             Pass t (armAt root after.length)
               (child root count size after.length ⟨occ, saved⟩ (mark occ input))
               (child root count size after.length ⟨occ, saved⟩ (mark occ output))) :
    let root := selector call earlier.length
    let wrap := fun port => under saved (armEnv (token root count size) (mark (headOcc root count size) port))
    Pass t occ (wrap input) (wrap output) := by
  let root := selector call earlier.length
  have prev : t.sub (.fn :: call) = some (earlier.foldl Term.app
      ((before ++ value :: after).foldl Term.app (constructor count earlier.length size))) := by
    change (t.sub call).bind _ = _; rw [node]; rfl
  have formed := (Environment.descend prev input).1
  have info : Setup t root count earlier.length size := by
    have len : (before ++ value :: after).length = size := by simp; omega
    rw [← len] at formed ⊢
    exact setup valid formed
  have distinct := (separate call earlier.length size before.length after.length).1
  have hit : binderOf t occ = some (bodyAt before.length (.arg :: call)) := by simp [binderOf, use, bound]
  have outside : binderOf t occ ≠ some (handler root earlier.length size) := by
    rw [hit]; exact fun same => distinct (Option.some.inj same).symm
  obtain ⟨active, path, same⟩ := route
  have expected := childPop info eq [] (occ :: output.hist) (by simp)
  obtain ⟨remaining, pop, aligned⟩ := same.pop expected
  have query := field (input := input) (output := {output with hist := remaining})
    (saved := saved) valid eq formed outside path pop
  have other : binderOf t (headOcc root count size) ≠ some (bodyAt before.length (.arg :: call)) := by
    simp [binderOf, info.use, (headFacts root count earlier.length size valid).1,
      show handler root earlier.length size ≠ bodyAt before.length (.arg :: call) from distinct]
  have top : popNewest t (bodyAt before.length (.arg :: call)) (occ :: output.hist) = some (occ, output.hist) := by
    simp [popNewest, hit]
  obtain ⟨last, actual, final⟩ := aligned.pop top
  refine ⟨headOcc root count size :: last, pattern (input := mark (headOcc root count size) input)
    (output := mark (headOcc root count size) {output with hist := last})
    (token := token root count size) (active := headOcc root count size :: remaining)
    node use bound depth query ?_, ?_⟩
  · simp [popNewest, other, actual, mark]
  · intro target
    change boundBy t target (headOcc root count size :: output.hist) = _
    by_cases found : binderOf t (headOcc root count size) = some target
    · rw [boundBy_cons_of found, boundBy_cons_of found, final target]
    · rw [boundBy_cons_ne found, boundBy_cons_ne found, final target]

def Covered (library : List Group) : Nat → Thunk → Prop
  | 0, _ => False
  | fuel + 1, .delay group expr env =>
    match expr with
    | .con .. => True
    | .var index => ∃ thunk, env[index]? = some thunk ∧ Covered library fuel thunk
    | .bind _ value body => Covered library fuel (.delay group body (.delay group value env :: env))
    | .app (.lam _ body) value => Covered library fuel (.delay group body (.delay group value env :: env))
    | .casesOnData test _ branches family =>
      Covered library fuel (.delay group test env) ∧
      ∃ tag body, force library fuel (.delay group test env) = some (.con family tag []) ∧
        branches[tag]? = some body ∧ Covered library fuel (.delay group body env)
    | .ref index member _ =>
      let target := resolveGroup group index
      ∃ body, lookupBody library target member = some body ∧ Covered library fuel (.delay (some target) body [])
    | _ => False

def Result (decls : List DataDecl) (t : Term) (root : Addr) (family tag arity : Nat) :=
  ∃ decl types, decls[family]? = some decl ∧ decl.constructors[tag]? = some types ∧
    types.length = arity ∧ Observes t root decl.constructors.length tag arity

def Realizes (decls : List DataDecl) (library : List Group) (t : Term) (root : Addr) (limit : Nat)
    (env : List Thunk) :=
  ∀ index thunk, env[index]? = some thunk → ∃ call body,
    t.sub (.fn :: call) = some (.lam .o body) ∧
    binder root index = .inr (.fn :: call) ∧
    ∀ fuel < limit, ∀ family tag fields, Covered library fuel thunk →
      force library fuel thunk = some (.con family tag fields) →
      Result decls t (.arg :: call) family tag fields.length

private theorem conResult {decls : List DataDecl} {library group fuel family params tag fields term root t}
    (built : compile decls library (fuel + 1) group (.con family params tag fields) = some term)
    (node : Term.sub t root = some term) : Result decls t root family tag fields.length := by
  rw [compile.eq_def] at built
  cases lookup : decls[family]? with
  | none => simp [lookup] at built
  | some decl =>
    cases layout : decl.constructors[tag]? with
    | none => simp [lookup, layout] at built
    | some types =>
      cases values : fields.mapM (compile decls library fuel group) with
      | none => simp [lookup, guard, values] at built
      | some args =>
        by_cases len : types.length = fields.length
        · simp [lookup, layout, guard, len, values] at built
          subst term
          refine ⟨decl, types, lookup, layout, len, ?_⟩
          have count := mappedLength values
          rw [← count] at node ⊢
          exact formed (values := args) (List.getElem?_eq_some_iff.mp layout).choose node
        · simp [lookup, layout, guard, len] at built
          cases built

private theorem Realizes.move {decls library t root limit env next smaller}
    (ok : Realizes decls library t root limit env) (le : smaller ≤ limit)
    (same : ∀ index, binder next index = binder root index) :
    Realizes decls library t next smaller env := by
  intro index thunk lookup
  obtain ⟨call, body, lam, bound, value⟩ := ok index thunk lookup
  exact ⟨call, body, lam, (same index).trans bound,
    fun fuel lt => value fuel (Nat.lt_of_lt_of_le lt le)⟩

private theorem fnBinder (root : Addr) (num index : Nat) : binder (fnAt root num) index = binder root index := by
  induction num with
  | zero => rfl
  | succ num ih => exact ih

private theorem zipped {α β : Type} {xs : List α} {ys : List β} {index : Nat} {x : α} {y : β}
    (left : xs[index]? = some x) (right : ys[index]? = some y) :
    (xs.zip ys)[index]? = some (x, y) := by
  induction xs generalizing ys index with
  | nil => simp at left
  | cons item rest ih =>
    cases ys with
    | nil => simp at right
    | cons head tail =>
      cases index with
      | zero => simp at left right; simp [left, right]
      | succ index => exact ih (index := index) left right

theorem forceResult {decls library t group expr env root fuel family tag fields budget code}
    (covered : Covered library fuel (.delay group expr env))
    (done : force library fuel (.delay group expr env) = some (.con family tag fields))
    (built : compile decls library budget group expr = some code) (node : Term.sub t root = some code)
    (ok : Realizes decls library t root fuel env) : Result decls t root family tag fields.length := by
  induction fuel using Nat.strongRecOn generalizing group expr env root family tag fields budget code with
  | ind fuel ih =>
    cases fuel with
    | zero => cases done
    | succ fuel =>
      cases budget with
      | zero => cases built
      | succ budget =>
        have binding {value body : Expr} {arg bodyCode : Term} {bodyFuel : Nat}
            (compArg : compile decls library budget group value = some arg)
            (compBody : compile decls library bodyFuel group body = some bodyCode)
            (app : t.sub root = some (.app (.lam .o bodyCode) arg))
            (supported : Covered library fuel (.delay group body (.delay group value env :: env)))
            (evalBody : force library fuel (.delay group body (.delay group value env :: env)) =
              some (.con family tag fields)) : Result decls t root family tag fields.length := by
          have lam : t.sub (.fn :: root) = some (.lam .o bodyCode) := by
            change (t.sub root).bind (·.child .fn) = _; rw [app]; rfl
          have sub : t.sub (.body :: .fn :: root) = some bodyCode := by
            change (t.sub (.fn :: root)).bind (·.child .body) = _; rw [lam]; rfl
          have argNode : t.sub (.arg :: root) = some arg := by
            change (t.sub root).bind (·.child .arg) = _; rw [app]; rfl
          have extended : Realizes decls library t (.body :: .fn :: root) fuel (.delay group value env :: env) := by
            intro index thunk lookup
            cases index with
            | zero =>
              simp at lookup
              subst thunk
              refine ⟨root, bodyCode, lam, rfl, ?_⟩
              intro amount lt actual selected args checked evaluated
              exact ih amount (by omega) checked evaluated compArg argNode (ok.move (by omega) (fun _ => rfl))
            | succ index =>
              obtain ⟨call, inner, parent, bound, supply⟩ := ok index thunk lookup
              exact ⟨call, inner, parent, bound, fun amount lt => supply amount (by omega)⟩
          obtain ⟨decl, types, hit, layout, len, routes⟩ := ih fuel (by omega) supported evalBody compBody sub extended
          exact ⟨decl, types, hit, layout, len, .bind app routes⟩
        rw [force.eq_def] at done
        rw [Covered.eq_def] at covered
        cases expr with
        | con actual params selected args =>
          simp at done
          obtain ⟨rfl, rfl, rfl⟩ := done
          rw [List.length_map]
          exact conResult built node
        | var index =>
          obtain ⟨thunk, lookup, smaller⟩ := covered
          simp [lookup] at done
          simp [compile] at built
          subst code
          obtain ⟨call, body, lam, bound, supply⟩ := ok index thunk lookup
          obtain ⟨decl, types, hit, layout, len, routes⟩ := supply fuel (by omega) family tag fields smaller done
          exact ⟨decl, types, hit, layout, len, .capture node bound lam routes⟩
        | bind ann value body =>
          rw [compile.eq_def] at built
          cases arg : compile decls library budget group value <;>
            cases inner : compile decls library budget group body <;> simp [arg, inner] at built
          subst code
          exact binding arg inner node covered done
        | app fn value =>
          cases fn <;> try contradiction
          rename_i ann body
          cases fuel with
          | zero => cases done
          | succ fuel =>
            cases budget with
            | zero => cases built
            | succ budget =>
              change ((compile decls library budget group body).bind (fun part => some (Term.lam .o part))).bind
                (fun fn => (compile decls library (budget + 1) group value).bind
                  (fun arg => some (Term.app fn arg))) = some code at built
              cases arg : compile decls library (budget + 1) group value <;>
                cases inner : compile decls library budget group body <;>
                simp [Option.bind, arg, inner] at built
              subst code
              exact binding arg inner node covered done
        | ref index member params =>
          obtain ⟨body, lookup, smaller⟩ := covered
          rw [compile.eq_def] at built
          simp [lookup] at built done
          exact ih fuel (by omega) smaller done built node (by intro i thunk h; simp at h)
        | casesOnData test ann branches actual =>
          obtain ⟨testOK, selected, body, tested, picked, bodyOK⟩ := covered
          simp [tested, picked, guard] at done
          have original := built
          rw [compile.eq_def] at built
          cases testBuilt : compile decls library budget group test with
          | none => simp [testBuilt] at built
          | some testCode =>
            have layout : ∃ decl, decls[actual]? = some decl := by
              cases eq : decls[actual]? with
              | none => simp [eq] at built
              | some decl => exact ⟨decl, rfl⟩
            obtain ⟨decl, lookup⟩ := layout
            have valid : selected < decl.constructors.length := by
              have len : decl.constructors.length = branches.length := by
                apply Classical.byContradiction
                intro ne
                simp [lookup, guard, ne] at built
                cases built
              rw [len]
              exact (List.getElem?_eq_some_iff.mp picked).choose
            obtain ⟨compiledTest, before, arm, after, comp, compArm, rfl, left, right⟩ :=
              compiledCases lookup (zipped (List.getElem?_eq_getElem valid) picked) original
            have selector : t.sub (testAt root before.length after.length) = some compiledTest := by
              rw [List.foldl_append, List.foldl_cons] at node
              have app := (Environment.descend node ⟨[], [], []⟩).1
              have prev : t.sub (.fn :: fnAt root after.length) = some (before.foldl Term.app compiledTest) := by
                change (t.sub (fnAt root after.length)).bind (·.child .fn) = _; rw [app]; rfl
              exact (Environment.descend prev ⟨[], [], []⟩).1
            obtain ⟨found, types, familyEq, tagEq, len, routes⟩ := ih fuel (by omega) testOK tested comp selector
              (ok.move (by omega) (by intro index; rw [testAt, fnBinder, binder, fnBinder]))
            cases lookup.symm.trans familyEq
            cases (List.getElem?_eq_getElem valid).symm.trans tagEq
            have empty : decl.constructors[selected].length = 0 := len
            rw [empty] at node
            obtain ⟨result, slots, resultEq, slotsEq, arity, armRoutes⟩ := ih fuel (by omega) bodyOK done compArm
              (armSub node) (ok.move (by omega) (by intro index; rw [armAt, binder, fnBinder]))
            refine ⟨result, slots, resultEq, slotsEq, arity, Observes.select node ?_ armRoutes⟩
            rw [left, right] at routes
            rw [left, right, show selected + 1 + (decl.constructors.length - (selected + 1)) =
              decl.constructors.length by omega]
            exact routes
        | recur | lam => contradiction

end EvalPrefix
end LSL.Source.Scott
