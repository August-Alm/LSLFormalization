import Formalization.QueryPrefix

namespace LSL.Source.Scott.Environment

structure Port where
  tape : List Item
  log : List Exit
  hist : List Addr

def atPos (pos : Pos) (port : Port) : PState := ⟨pos, port.tape, port.log, port.hist⟩

private theorem join {t first mid last} (left : PReach t first mid) (right : PReach t mid last) :
    PReach t first last := by
  induction left with
  | refl => exact right
  | head step _ ih => exact .head step (ih right)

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

def armAt (root : Addr) (later : Nat) : Addr := .arg :: fnAt root later

def testAt (root : Addr) (earlier later : Nat) : Addr := fnAt (.fn :: fnAt root later) earlier

theorem armSub {t : Term} {root test before handler after}
    (node : t.sub root = some (List.foldl Term.app test (before ++ handler :: after))) :
    t.sub (armAt root after.length) = some handler := by
  rw [List.foldl_append, List.foldl_cons] at node
  have app := (descend node ⟨[], [], []⟩).1
  rw [armAt, sub, app]; rfl

end LSL.Source.Scott.Environment
