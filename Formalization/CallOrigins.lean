import Formalization.Provenance

namespace LSL.Source.Scott.Environment.Formation

def Origins (regions fresh : List Addr) :=
  ∀ addr ∈ fresh, ∃ region ∈ regions, region <:+ addr

theorem Origins.append {left right first second}
    (later : Origins right second) (earlier : Origins left first) :
    Origins (right ++ left) (second ++ first) := by
  intro addr mem
  rcases List.mem_append.mp mem with after | before
  · obtain ⟨region, member, sub⟩ := later addr after
    exact ⟨region, List.mem_append_left _ member, sub⟩
  · obtain ⟨region, member, sub⟩ := earlier addr before
    exact ⟨region, List.mem_append_right _ member, sub⟩

theorem Origins.protect {regions fresh target} (origin : Origins regions fresh)
    {t ranks childAddr} (apart : ∀ region ∈ regions, Apart region target) :
    Provenance t ranks childAddr fresh target :=
  .of_regions regions apart (fun addr mem _ _ _ => origin addr mem)

structure Returns (t : Term) (addr : Addr) (input output : Port) (regions fresh : List Addr) : Prop where
  run : Route t addr input {output with hist := fresh ++ input.hist}
  origins : Origins regions fresh

namespace Returns

private theorem finish {t first last next} (run : PReach t first last)
    (step : pstep t last = .next next) : PReach t first next := by
  induction run with
  | refl => exact .head step .refl
  | head move _ ih => exact .head move (ih step)

theorem lam {t addr ann body input output regions fresh}
    (node : t.sub addr = some (.lam ann body))
    (inner : Returns t (.body :: addr) input output regions fresh) :
    Returns t addr (ask 1 input) (ask 1 output) regions fresh := by
  refine ⟨.head ?_ (finish inner.run rfl), inner.origins⟩
  simp [atPos, ask, pstep, node]

theorem app {t addr fn arg input output regions fresh}
    (node : t.sub addr = some (.app fn arg))
    (function : Returns t (.fn :: addr) (ask 1 input) (ask 1 output) regions fresh) :
    Returns t addr input output regions fresh := by
  refine ⟨.head ?_ (finish function.run rfl), function.origins⟩
  simp [atPos, ask, pstep, node]

theorem capture {t : Term} {call occ index ann body saved input output regions fresh}
    (use : t.sub occ = some (.var index [])) (bound : binder occ index = .inr (.fn :: call))
    (node : t.sub (.fn :: call) = some (.lam ann body))
    (depth : List.length saved = argDepth occ - argDepth (.fn :: call))
    (apart : ∀ region ∈ regions, Apart region (.fn :: call))
    (value : Returns t (.arg :: call) (argument occ saved input) (argument occ saved output) regions fresh) :
    Returns t occ (under saved input) (under saved output) regions fresh := by
  have hit : binderOf t occ = some (.fn :: call) := by simp [binderOf, use, bound]
  have clear : ∀ addr ∈ fresh, binderOf t addr ≠ some (.fn :: call) := by
    intro addr mem same
    have safe : Provenance t (fun _ => 0) (.arg :: call) fresh (.fn :: call) := value.origins.protect apart
    exact safe.exclude (fun suffix => by cases suffix.eq_of_length rfl) mem same
  refine ⟨capturedWith (input := input) (output := {output with hist := fresh ++ input.hist})
    use bound node depth (active := fresh ++ occ :: input.hist) ?_
    (Formation.skip hit fresh input.hist clear), value.origins⟩
  exact .head rfl (finish value.run rfl)

theorem callback {t : Term} {call occ index ann body saved input output above below near far}
    (use : t.sub occ = some (.var index [])) (bound : binder occ index = .inr (.fn :: call))
    (node : t.sub (.fn :: call) = some (.lam ann body))
    (depth : List.length saved = argDepth occ - argDepth (.fn :: call))
    (upper : Origins near above) (lower : Origins far below)
    (apart : ∀ region ∈ near, Apart region (.fn :: call))
    (value : Route t (.arg :: call) (argument occ saved input)
      {argument occ saved output with hist := above ++ occ :: (below ++ input.hist)}) :
    Returns t occ (under saved input) (under saved output) (near ++ far) (above ++ below) := by
  have hit : binderOf t occ = some (.fn :: call) := by simp [binderOf, use, bound]
  have safe : Provenance t (fun _ => 0) (.arg :: call) above (.fn :: call) := upper.protect apart
  have pop := Formation.skip hit above (below ++ input.hist)
    (fun _ mem => safe.exclude (fun suffix => by cases suffix.eq_of_length rfl) mem)
  rw [← List.append_assoc] at pop
  refine ⟨capturedWith (input := input) (output := {output with hist := (above ++ below) ++ input.hist})
    use bound node depth ?_ pop, upper.append lower⟩
  exact .head rfl (finish value rfl)

def useAt (call : Addr) := Dir.fn :: .body :: .fn :: call

theorem parameter {t : Term} {call ann arg param index body saved input output regions fresh}
    (fnNode : t.sub (.fn :: call) = some (.lam ann (.app (.var 0 []) arg)))
    (lambda : t.sub (.arg :: call) = some (.lam .o body))
    (paramNode : t.sub param = some (.var index []))
    (bound : binder param index = .inr (.arg :: call))
    (depth : List.length saved = argDepth param - argDepth (.arg :: call))
    (apart : ∀ region ∈ regions, Apart region (.arg :: call))
    (value : Returns t (.arg :: .body :: .fn :: call)
      (argument param saved input) (argument param saved output) regions fresh) :
    Route t param (under saved (argument (useAt call) [] input))
      (under saved (argument (useAt call) [] {output with hist := fresh ++ input.hist})) := by
  have use : t.sub (.fn :: .body :: .fn :: call) = some (.var 0 []) := by
    change ((t.sub (.fn :: call)).bind (·.child .body)).bind (·.child .fn) = _
    rw [fnNode]; rfl
  have hit : binderOf t param = some (.arg :: call) := by simp [binderOf, paramNode, bound]
  have other : binderOf t (useAt call) = some (.fn :: call) := by simp [binderOf, use, useAt, binder]
  have clear : ∀ addr ∈ fresh, binderOf t addr ≠ some (.arg :: call) := by
    intro addr mem same
    have safe : Provenance t (fun _ => 0) (.fn :: call) fresh (.arg :: call) := value.origins.protect apart
    exact safe.exclude (fun suffix => by cases suffix.eq_of_length rfl) mem same
  let active := useAt call :: (fresh ++ param :: input.hist)
  refine capturedWith paramNode bound lambda depth (active := active) ?_ ?_
  · have before : PReach t (atPos (.up (.arg :: call))
        (pushed param saved (argument (useAt call) [] input)))
        (atPos (.down (.arg :: .body :: .fn :: call)) (argument param saved input)) := by
      apply stop_reach (n := 3)
      simp [stop, atPos, pushed, argument, pstep, fnNode, popNewest, other, hit, Exit.occ, Exit.saved]
      rfl
    have after : PReach t (atPos (.up (.arg :: .body :: .fn :: call))
        {argument param saved output with hist := fresh ++ param :: input.hist})
        (atPos (.down (.arg :: call)) {pushed param saved (argument (useAt call) [] output) with hist := active}) := by
      apply stop_reach (n := 3)
      simp [stop, atPos, pushed, argument, pstep, use, active, useAt, binder, argDepth]
    have compose {first mid last} (left : PReach t first mid) (right : PReach t mid last) :
        PReach t first last := by
      induction left with
      | refl => exact right
      | head step _ ih => exact .head step (ih right)
    exact compose before (compose value.run after)
  · simp [active, popNewest, other, Formation.skip hit fresh input.hist clear, argument]

theorem invoke {t : Term} {call ann arg input output regions fresh}
    (node : t.sub call = some (.app (.lam ann (.app (.var 0 []) arg)) (.lam .o (.var 0 []))))
    (apart : ∀ region ∈ regions, Apart region (.arg :: call))
    (value : Returns t (.arg :: .body :: .fn :: call)
      (argument (.body :: .arg :: call) [] input) (argument (.body :: .arg :: call) [] output)
      regions fresh) : Returns t call input output regions fresh := by
  let fnUse := Dir.fn :: .body :: .fn :: call
  let param := Dir.body :: .arg :: call
  have fnNode : t.sub (.fn :: call) = some (.lam ann (.app (.var 0 []) arg)) := by
    change (t.sub call).bind _ = _
    rw [node]; rfl
  have bodyNode : t.sub (.body :: .fn :: call) = some (.app (.var 0 []) arg) := by
    change (t.sub (.fn :: call)).bind _ = _
    rw [fnNode]; rfl
  have use : t.sub fnUse = some (.var 0 []) := by
    change (t.sub (.body :: .fn :: call)).bind _ = _
    rw [bodyNode]; rfl
  have lambda : t.sub (.arg :: call) = some (.lam .o (.var 0 [])) := by
    change (t.sub call).bind _ = _
    rw [node]; rfl
  have paramNode : t.sub param = some (.var 0 []) := by
    change (t.sub (.arg :: call)).bind _ = _
    rw [lambda]; rfl
  have result := callback (call := call) (input := ask 1 input) (output := ask 1 output)
    (saved := []) use rfl fnNode (by simp [fnUse, argDepth])
    (above := []) (near := []) (by simp [Origins]) value.origins (by simp)
  apply app node
  apply lam fnNode
  apply app bodyNode
  apply result
  have inner := parameter (input := input) (output := output) (saved := []) fnNode lambda paramNode
    rfl (by simp [param, argDepth]) apart value
  refine .head ?_ (finish inner rfl)
  simp [atPos, argument, ask, pstep, lambda, under, fnUse, useAt, param]

end Returns

namespace Forward

def wrap (value : Term) :=
  Term.app (.lam .o (.app (.var 0 []) value)) (.lam .o (.var 0 []))

def nest : Nat → Term → Term
  | 0, value => value
  | depth + 1, value => wrap (nest depth value)

def leaf : Nat → Addr → Addr
  | 0, root => root
  | depth + 1, root => leaf depth (.arg :: .body :: .fn :: root)

def env : Nat → Addr → Port → Port
  | 0, _, port => port
  | depth + 1, root, port => env depth (.arg :: .body :: .fn :: root)
      (argument (.body :: .arg :: root) [] port)

theorem below (depth root) : root <:+ leaf depth root := by
  induction depth generalizing root with
  | zero => exact ⟨[], rfl⟩
  | succ depth ih => exact List.IsSuffix.trans ⟨[.arg, .body, .fn], rfl⟩ (ih _)

theorem nested {t : Term} {root depth value input output regions fresh}
    (node : t.sub root = some (nest depth value))
    (inside : ∀ region ∈ regions, leaf depth root <:+ region)
    (base : t.sub (leaf depth root) = some value →
      Returns t (leaf depth root) (env depth root input) (env depth root output) regions fresh) :
    Returns t root input output regions fresh := by
  induction depth generalizing root input output with
  | zero => exact base node
  | succ depth ih =>
    let child := Dir.arg :: .body :: .fn :: root
    have sub : t.sub child = some (nest depth value) := by
      change (((t.sub root).bind (·.child .fn)).bind (·.child .body)).bind (·.child .arg) = _
      rw [node]; rfl
    refine Returns.invoke (ann := .o) (arg := nest depth value) node ?_ (ih sub inside base)
    intro region mem addr left right
    have fn : Dir.fn :: root <:+ region := List.IsSuffix.trans ⟨[.arg, .body], rfl⟩
      ((below depth child).trans (inside region mem))
    exact Apart.argument (region := .arg :: root) ⟨[], rfl⟩ fn addr right left

open _root_.LSL.Source.Scott.Examples

private def bitTy := Ty.data 0 []
private def bitRank := Ranked.data 0

def program : Nat → Expr
  | 0 => bit true
  | depth + 1 => .bind (.arr bitTy bitTy) (.lam bitTy (.var 0)) (.app (.var 0) (program depth))

theorem admitted (depth) : Admits decls [] (program depth) bitTy := by
  have fits : Fits table [] bitTy bitRank := .data rfl rfl .nil
  suffices ∀ mode ctx, Checks ⟨table, [], [], exports table []⟩ mode ctx (program depth) bitRank from
    ⟨table, bitRank, layouts_ok, fits, this false []⟩
  induction depth with
  | zero => exact fun _ _ => .con rfl rfl .nil rfl .nil
  | succ depth ih =>
    intro mode ctx
    refine .bind (ty := .arr bitRank bitRank 0) (.arr fits fits)
      (.lam fits (.var (zone := .loc) rfl (by decide))) ?_
    exact .app (dom := bitRank) (extra := 0)
      (.var (zone := zoneOf mode) rfl (by cases mode <;> decide)) (ih _ _)

theorem compiled (depth) : compile decls [] (2 * depth + 2) none (program depth) =
    some (nest depth (constructor 2 0 0)) := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    rw [show 2 * (depth + 1) + 2 = 2 * depth + 2 + 2 by omega]
    change (do
      let body ← (do
        let value ← compile decls [] (2 * depth + 2) none (program depth)
        pure (Term.app (.var 0 []) value))
      pure (Term.app (.lam .o body) (.lam .o (.var 0 [])))) = _
    rw [ih]
    rfl

theorem routed (depth : Nat) (port : Port) :
    let root := leaf depth []
    Returns (nest depth (constructor 2 0 0)) [] (ask 2 port)
      (request (token root 2 0) port) [root] [headOcc root 2 0] := by
  let t := nest depth (constructor 2 0 0)
  refine nested (t := t) (depth := depth) (value := constructor 2 0 0) rfl ?_ ?_
  · simp
  intro node
  have ports (root : Addr) (num : Nat) (base : Port) (ticket : Exit) :
      env num root (ask 2 base) = ask 2 (env num root base) ∧
      env num root (request ticket base) = request ticket (env num root base) := by
    induction num generalizing root base with
    | zero => exact ⟨rfl, rfl⟩
    | succ num ih => exact ih _ (argument (.body :: .arg :: root) [] base)
  obtain ⟨askEq, answerEq⟩ := ports [] depth port (token (leaf depth []) 2 0)
  rw [askEq, answerEq]
  refine ⟨(inspection (t := t) (root := leaf depth []) (count := 2) (tag := 0) (size := 0)
    (values := []) (by decide) rfl node (env depth [] port)).1, ?_⟩
  intro addr mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨_, List.mem_singleton_self _, [.body, .body], rfl⟩

end Forward
end LSL.Source.Scott.Environment.Formation
