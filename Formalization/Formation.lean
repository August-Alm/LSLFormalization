import Formalization.Environment
import Formalization.Constructor

namespace LSL.Source.Scott.Environment.Formation

private theorem join {t first mid last} (left : PReach t first mid) (right : PReach t mid last) :
    PReach t first last := by
  induction left with
  | refl => exact right
  | head step _ ih => exact .head step (ih right)

def link (root : Addr) (later earlier : Nat) := bodyAt earlier (fnAt root later)

structure PathTo (t : Term) (root target : Addr) (term : Term) (earlier : Nat) : Prop where
  node : t.sub target = some term
  down : ∀ port, PReach t (atPos (.down root) (ask earlier port)) (atPos (.down target) port)
  up : ∀ port, PReach t (atPos (.up target) port) (atPos (.up root) (ask earlier port))

private theorem body_add (first rest : Nat) (root : Addr) :
    bodyAt (first + rest) root = bodyAt rest (bodyAt first root) := by
  induction first generalizing root with
  | zero => simp [bodyAt]
  | succ first ih => simp only [Nat.succ_add, bodyAt, ih]

private theorem lams_add (first rest : Nat) (term : Term) :
    lambdas (first + rest) term = lambdas first (lambdas rest term) := by
  induction first with
  | zero => simp [lambdas]
  | succ first ih => rw [Nat.succ_add, lambdas, ih]; rfl

theorem pathTo {t : Term} {root args earlier body}
    (node : t.sub root = some (List.foldl Term.app (lambdas args.length (lambdas earlier body)) args)) :
    PathTo t root (bodyAt earlier (link root args.length args.length)) body earlier := by
  have front := (descend node ⟨[], [], []⟩).1
  have mid := (enterFields front ⟨[], [], []⟩).1
  refine ⟨(enterFields mid ⟨[], [], []⟩).1, ?_, ?_⟩
  · intro port
    exact join (descend node (ask earlier port)).2
      (join (enterFields front (ask earlier port)).2 (enterFields mid port).2)
  · intro port
    exact join (leaveFields t _ earlier port) (join (leaveFields t _ args.length (ask earlier port))
      (ascend t root args.length (ask earlier port)))

def args (count size : Nat) := (List.range size).reverse.map fun index => Term.var (count + index) []

def inner (count tag size : Nat) := (args count size).foldl Term.app (.var (count - 1 - tag) [])

def hub (root : Addr) (count size : Nat) := bodyAt count (link root size size)

def headOcc (root : Addr) (count size : Nat) := fnAt (hub root count size) size

def handler (root : Addr) (tag size : Nat) := bodyAt tag (link root size size)

def fieldOcc (root : Addr) (count size later : Nat) := armAt (hub root count size) later

def slot (root : Addr) (index later : Nat) := bodyAt index (testAt root index later)

theorem splitArgs (count index later : Nat) :
    ∃ pre post, args count (index + 1 + later) = pre ++ .var (count + later) [] :: post ∧
      pre.length = index ∧ post.length = later := by
  rw [show index + 1 + later = later.succ + index by omega]
  unfold args
  rw [List.range_add, List.range_succ, List.reverse_append, List.reverse_append,
    List.map_append, List.map_append]
  exact ⟨_, _, rfl, by simp, by simp⟩

private theorem fnFacts (root : Addr) (count index : Nat) :
    binder (fnAt root count) index = binder root index ∧ argDepth (fnAt root count) = argDepth root := by
  induction count with
  | zero => exact ⟨rfl, rfl⟩
  | succ count ih => simpa [fnAt, binder, argDepth] using ih

private theorem bodyFacts (root : Addr) (count index : Nat) :
    binder (bodyAt count root) (count + index) = binder root index ∧
      argDepth (bodyAt count root) = argDepth root := by
  induction count generalizing root index with
  | zero => simp [bodyAt]
  | succ count ih =>
    rw [show count + 1 + index = count + (index + 1) by omega]
    simpa [bodyAt, binder, argDepth] using ih (.body :: root) (index + 1)

private theorem boundAt (root : Addr) (early late : Nat) :
    binder (bodyAt (early + 1 + late) root) late = .inr (bodyAt early root) := by
  rw [body_add, body_add early 1]
  simpa [bodyAt, binder] using (bodyFacts (.body :: bodyAt early root) late 0).1

theorem fnSplit (root : Addr) (early late : Nat) :
    fnAt root (early + 1 + late) = testAt root early late := by
  induction early with
  | zero => rw [Nat.add_comm 1 late]; rfl
  | succ early ih => rw [show early + 1 + 1 + late = (early + 1 + late) + 1 by omega, fnAt, ih]; rfl

theorem headFacts (root : Addr) (count tag size : Nat) (valid : tag < count) :
    binder (headOcc root count size) (count - 1 - tag) = .inr (handler root tag size) ∧
      argDepth (headOcc root count size) = argDepth (handler root tag size) := by
  unfold headOcc hub handler
  rw [(fnFacts _ _ _).1, (fnFacts _ _ 0).2, (bodyFacts _ count 0).2, (bodyFacts _ tag 0).2]
  refine ⟨?_, rfl⟩
  simpa [show tag + 1 + (count - 1 - tag) = count by omega] using
    boundAt (link root size size) tag (count - 1 - tag)

theorem fieldFacts (root : Addr) (count index later size : Nat) (eq : size = index + 1 + later) :
    binder (fieldOcc root count size later) (count + later) = .inr (slot root index later) ∧
      argDepth (fieldOcc root count size later) = argDepth (slot root index later) + 1 := by
  subst size
  unfold fieldOcc armAt hub link slot
  constructor
  · rw [binder, (fnFacts _ _ _).1, (bodyFacts _ _ _).1, fnSplit, boundAt]
  · rw [show ∀ addr, argDepth (.arg :: addr) = argDepth addr + 1 from by
          intro addr; simp [argDepth], (fnFacts _ _ 0).2, (bodyFacts _ count 0).2,
        (bodyFacts _ (index + 1 + later) 0).2, fnSplit, (bodyFacts _ index 0).2]

def token (root : Addr) (count size : Nat) : Exit := ⟨headOcc root count size, []⟩

structure Setup (t : Term) (root : Addr) (count tag size : Nat) : Prop where
  path : PathTo t root (handler root tag size)
    (.lam .o (lambdas (count - 1 - tag) (inner count tag size))) tag
  body : t.sub (hub root count size) = some (inner count tag size)
  use : t.sub (headOcc root count size) = some (.var (count - 1 - tag) [])
  valid : tag < count

theorem setup {t : Term} {root count tag} {values : List Term} (valid : tag < count)
    (node : t.sub root = some (values.foldl Term.app (constructor count tag values.length))) :
    Setup t root count tag values.length := by
  change t.sub root = some (values.foldl Term.app (lambdas values.length
    (lambdas count (inner count tag values.length)))) at node
  have full := pathTo node
  have split : ∀ code, lambdas count code = lambdas tag (.lam .o (lambdas (count - 1 - tag) code)) := by
    intro code
    have eq := lams_add tag ((count - 1 - tag) + 1) code
    rw [show tag + ((count - 1 - tag) + 1) = count by omega] at eq
    exact eq
  rw [split] at node
  refine ⟨pathTo node, full.node, ?_, valid⟩
  have head := (descend (args := args count values.length) (head := .var (count - 1 - tag) [])
    full.node ⟨[], [], []⟩).1
  simpa only [headOcc, hub, args, List.length_map, List.length_reverse, List.length_range] using head

end LSL.Source.Scott.Environment.Formation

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

namespace EvalPrefix

open Environment Environment.Formation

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

end EvalPrefix

end LSL.Source.Scott
