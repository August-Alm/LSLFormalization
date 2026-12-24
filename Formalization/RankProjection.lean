import Formalization.RankSolver

/-!
# Exact elimination of private ranks

`none` is the constant zero; `some 0` is an ordinary rank variable.
Eliminating a variable pairs every upper bound with every lower bound,
including the implicit lower bound zero. A self-loop is a constant test.
-/

namespace LSL.Ranks.Projection

abbrev Node := Option Nat

def read (val : Val) : Node → Nat
  | none => 0
  | some index => val index

structure Bound where
  src : Node
  dst : Node
  gap : Nat
  deriving Repr, DecidableEq

def Bound.Holds (edge : Bound) (val : Val) : Prop :=
  read val edge.dst + edge.gap ≤ read val edge.src

def Satisfies (edges : List Bound) (val : Val) : Prop := ∀ edge ∈ edges, edge.Holds val

def weighted (edge : Edge) : Bound := ⟨some edge.src, some edge.dst, edge.gap⟩

theorem weighted_iff (edges : List Edge) (val : Val) :
    Satisfies (edges.map weighted) val ↔ Solves edges val := by
  simp [Satisfies, weighted, Bound.Holds, read, Solves, Edge.Holds]

private def lowers (index : Nat) (edges : List Bound) : List Bound :=
  ⟨some index, none, 0⟩ :: edges.filter fun edge => edge.src == some index && edge.dst != some index

private def rewriteBound (index : Nat) (low : List Bound) (edge : Bound) : List Bound :=
  if edge.src = some index then
    if edge.dst = some index then [⟨none, none, edge.gap⟩] else []
  else if edge.dst = some index then
    low.map fun lower => ⟨edge.src, lower.dst, lower.gap + edge.gap⟩
  else [edge]

private def insert (edge : Bound) : List Bound → List Bound
  | [] => [edge]
  | head :: rest =>
    if edge.src = head.src ∧ edge.dst = head.dst then
      (if edge.gap ≤ head.gap then head else edge) :: rest
    else head :: insert edge rest

def compact (edges : List Bound) : List Bound := edges.foldr insert []

private theorem sat_cons (edge : Bound) (edges : List Bound) (val : Val) :
    Satisfies (edge :: edges) val ↔ edge.Holds val ∧ Satisfies edges val := by
  simp [Satisfies]

private theorem insert_iff (edge : Bound) (edges : List Bound) (val : Val) :
    Satisfies (insert edge edges) val ↔ edge.Holds val ∧ Satisfies edges val := by
  induction edges with
  | nil => exact sat_cons _ _ _
  | cons head rest ih =>
    rw [insert]
    split
    · rename_i pair
      rw [sat_cons, sat_cons, ← and_assoc]
      apply and_congr_left'
      split <;> simp only [Bound.Holds, pair.1, pair.2] <;> omega
    · rw [sat_cons, ih, sat_cons, and_left_comm]

theorem compact_iff (edges : List Bound) (val : Val) :
    Satisfies (compact edges) val ↔ Satisfies edges val := by
  induction edges with
  | nil => rfl
  | cons edge rest ih =>
    change Satisfies (insert edge (compact rest)) val ↔ _
    rw [insert_iff, ih, sat_cons]

private theorem compact_subset (edges : List Bound) : compact edges ⊆ edges := by
  have sub (edge : Bound) (rest : List Bound) : insert edge rest ⊆ edge :: rest := by
    induction rest with
    | nil => exact List.Subset.refl _
    | cons head tail ih =>
      intro result mem
      rw [insert] at mem
      split at mem
      · split at mem <;> simp only [List.mem_cons] at mem ⊢ <;> grind
      · rcases List.mem_cons.mp mem with rfl | member
        · simp
        · have := ih member
          simp only [List.mem_cons] at this ⊢
          grind
  induction edges with
  | nil => exact List.Subset.refl _
  | cons edge rest ih => exact (sub edge (compact rest)).trans (List.cons_subset_cons _ ih)

def eliminate (index : Nat) (edges : List Bound) : List Bound :=
  compact (edges.flatMap (rewriteBound index (lowers index edges)))

private def least (val : Val) : List Bound → Nat
  | [] => 0
  | edge :: rest => max (read val edge.dst + edge.gap) (least val rest)

private theorem least_le (val : Val) (low : List Bound) (gap limit : Nat) :
    least val low + gap ≤ limit ↔ gap ≤ limit ∧
      ∀ edge ∈ low, read val edge.dst + edge.gap + gap ≤ limit := by
  induction low with
  | nil => simp [least]
  | cons edge rest ih =>
    simp only [least, List.forall_mem_cons]
    rw [show max (read val edge.dst + edge.gap) (least val rest) + gap ≤ limit ↔
      read val edge.dst + edge.gap + gap ≤ limit ∧ least val rest + gap ≤ limit by omega, ih]
    exact and_left_comm

private theorem lower_bound {index : Nat} {edges : List Bound} {val : Val} (sol : Satisfies edges val) :
    least val (lowers index edges) ≤ val index := by
  refine (least_le val (lowers index edges) 0 (val index)).mpr ?_
  refine ⟨Nat.zero_le _, ?_⟩
  intro edge mem
  rcases List.mem_cons.mp mem with rfl | filtered
  · exact Nat.zero_le _
  · obtain ⟨member, test⟩ := List.mem_filter.mp filtered
    have eq : edge.src = some index := by simpa using (Bool.and_eq_true_iff.mp test).1
    simpa [Bound.Holds, eq, read] using sol edge member

private theorem least_congr {index edges} {val other : Val}
    (same : ∀ node, node ≠ some index → read other node = read val node) :
    least other (lowers index edges) = least val (lowers index edges) := by
  have aux (low : List Bound) (ok : ∀ edge ∈ low, edge.dst ≠ some index) :
      least other low = least val low := by
    induction low with
    | nil => rfl
    | cons edge rest ih =>
      rw [List.forall_mem_cons] at ok
      rw [least, least, same _ ok.1, ih ok.2]
  apply aux
  simp [lowers]

private theorem eliminate_spec (index : Nat) (edges : List Bound) (val : Val) :
    Satisfies (eliminate index edges) val ↔ ∀ edge ∈ edges,
      if edge.src = some index then (edge.dst = some index → edge.gap = 0)
      else if edge.dst = some index then least val (lowers index edges) + edge.gap ≤ read val edge.src
      else edge.Holds val := by
  have flat : Satisfies (eliminate index edges) val ↔
      ∀ edge ∈ edges, Satisfies (rewriteBound index (lowers index edges) edge) val := by
    rw [eliminate, compact_iff]
    simp only [Satisfies, List.mem_flatMap]
    constructor
    · exact fun sol edge mem result generated => sol result ⟨edge, mem, generated⟩
    · rintro sol result ⟨edge, mem, generated⟩
      exact sol edge mem result generated
  rw [flat]
  apply forall_congr'
  intro edge
  apply forall_congr'
  intro _
  have mapped (fn : Bound → Bound) : Satisfies ((lowers index edges).map fn) val ↔
      ∀ lower ∈ lowers index edges, (fn lower).Holds val := by
    constructor
    · exact fun sol lower mem => sol _ (List.mem_map.mpr ⟨lower, mem, rfl⟩)
    · intro sol result mem
      obtain ⟨lower, member, rfl⟩ := List.mem_map.mp mem
      exact sol lower member
  by_cases src : edge.src = some index
  · by_cases dst : edge.dst = some index <;> simp [Satisfies, rewriteBound, src, dst, Bound.Holds, read]
  by_cases dst : edge.dst = some index
  · simp only [rewriteBound, src, dst, ↓reduceIte, mapped, least_le, Bound.Holds]
    simp [lowers, read, Nat.add_assoc]
  · simp [Satisfies, rewriteBound, src, dst]

def restore (index : Nat) (edges : List Bound) (val : Val) : Val :=
  fun node => if node = index then least val (lowers index edges) else val node

private theorem restore_other (index : Nat) (edges : List Bound) (val : Val) (node : Node)
    (ne : node ≠ some index) : read (restore index edges val) node = read val node := by
  cases node <;> simp_all [restore, read]

theorem restore_solves {index edges val} (sol : Satisfies (eliminate index edges) val) :
    Satisfies edges (restore index edges val) := by
  intro edge mem
  have test := (eliminate_spec index edges val).mp sol edge mem
  unfold Bound.Holds
  by_cases src : edge.src = some index
  · rw [src, show read (restore index edges val) (some index) = least val (lowers index edges)
      by simp [read, restore]]
    by_cases dst : edge.dst = some index
    · have zero : edge.gap = 0 := by simpa [src, dst] using test
      simp [dst, zero, read, restore]
    · rw [restore_other _ _ _ _ dst]
      have member : edge ∈ lowers index edges := List.mem_cons_of_mem _
        (List.mem_filter.mpr ⟨mem, by simp [src, dst]⟩)
      exact ((least_le val (lowers index edges) 0 _).mp (Nat.le_refl _)).2 edge member
  · rw [restore_other _ _ _ _ src]
    by_cases dst : edge.dst = some index
    · simpa [dst, read, restore] using (show least val (lowers index edges) + edge.gap ≤
        read val edge.src by simpa [src, dst] using test)
    · rw [restore_other _ _ _ _ dst]
      simpa [src, dst, Bound.Holds] using test

theorem eliminate_iff (index : Nat) (edges : List Bound) (val : Val) :
    Satisfies (eliminate index edges) val ↔
      ∃ other, Satisfies edges other ∧ ∀ name, name ≠ index → other name = val name := by
  constructor
  · exact fun sol => ⟨_, restore_solves sol, fun name ne => by simp [restore, ne]⟩
  rintro ⟨other, sol, agree⟩
  have same : ∀ node, node ≠ some index → read other node = read val node := by
    intro node ne
    cases node <;> simp_all only [read, ne_eq, Option.some.injEq]
    exact agree _ ne
  apply (eliminate_spec index edges val).mpr
  intro edge mem
  have holds := sol edge mem
  unfold Bound.Holds at holds
  split
  · rename_i src
    intro dst
    rw [src, dst] at holds
    omega
  · rename_i src
    rw [same _ src] at holds
    split
    · rename_i dst
      rw [dst, read] at holds
      rw [← least_congr (edges := edges) same]
      exact Nat.le_trans (Nat.add_le_add_right (lower_bound sol) _) holds
    · rename_i dst
      rw [same _ dst] at holds
      exact holds

def Supported (allowed : Node → Prop) (edges : List Bound) : Prop :=
  ∀ edge ∈ edges, allowed edge.src ∧ allowed edge.dst

private theorem eliminate_support {allowed : Node → Prop} (zero : allowed none)
    {edges : List Bound} (valid : Supported allowed edges) (index : Nat) :
    Supported (fun node => allowed node ∧ node ≠ some index) (eliminate index edges) := by
  intro result mem
  obtain ⟨edge, member, generated⟩ := List.mem_flatMap.mp (compact_subset _ mem)
  obtain ⟨left, right⟩ := valid edge member
  unfold rewriteBound at generated
  split at generated
  · split at generated
    · obtain rfl := List.mem_singleton.mp generated
      exact ⟨⟨zero, by simp⟩, zero, by simp⟩
    · cases generated
  · rename_i src
    split at generated
    · obtain ⟨lower, inLow, rfl⟩ := List.mem_map.mp generated
      refine ⟨⟨left, src⟩, ?_⟩
      rcases List.mem_cons.mp inLow with rfl | filtered
      · exact ⟨zero, by simp⟩
      · obtain ⟨old, test⟩ := List.mem_filter.mp filtered
        exact ⟨(valid lower old).2, by simpa using (Bool.and_eq_true_iff.mp test).2⟩
    · rename_i dst
      obtain rfl := List.mem_singleton.mp generated
      exact ⟨⟨left, src⟩, right, dst⟩

def eliminateAll : List Nat → List Bound → List Bound
  | [], edges => edges
  | index :: rest, edges => eliminateAll rest (eliminate index edges)

def extend : List Nat → List Bound → Val → Val
  | [], _, val => val
  | index :: rest, edges, val => restore index edges (extend rest (eliminate index edges) val)

theorem extend_spec (hidden : List Nat) (edges : List Bound) (val : Val)
    (sol : Satisfies (eliminateAll hidden edges) val) :
    Satisfies edges (extend hidden edges val) ∧
      ∀ name ∉ hidden, extend hidden edges val name = val name := by
  induction hidden generalizing edges with
  | nil => exact ⟨sol, fun _ _ => rfl⟩
  | cons index rest ih =>
    obtain ⟨sat, same⟩ := ih (eliminate index edges) sol
    refine ⟨restore_solves sat, ?_⟩
    intro name outside
    simp only [List.mem_cons, not_or] at outside
    simp [extend, restore, outside.1, same name outside.2]

private theorem restrict_solves (hidden : List Nat) {edges val} (sol : Satisfies edges val) :
    Satisfies (eliminateAll hidden edges) val := by
  induction hidden generalizing edges with
  | nil => exact sol
  | cons index rest ih =>
    exact ih ((eliminate_iff index edges val).mpr ⟨val, sol, fun _ _ => rfl⟩)

private theorem support_all (hidden : List Nat) {allowed : Node → Prop} (zero : allowed none)
    {edges} (valid : Supported allowed edges) :
    Supported (fun node => allowed node ∧ ∀ index ∈ hidden, node ≠ some index)
      (eliminateAll hidden edges) := by
  induction hidden generalizing allowed edges with
  | nil => simpa [Supported, eliminateAll] using valid
  | cons index rest ih =>
    have recSupport := ih ⟨zero, by simp⟩ (eliminate_support zero valid index)
    simpa [eliminateAll, Supported, and_assoc] using recSupport

def privateNodes (visible : List Nat) (edges : List Bound) : List Nat :=
  ((edges.flatMap fun edge => edge.src.toList ++ edge.dst.toList).eraseDups).filter
    fun index => !visible.contains index

def project (visible : List Nat) (edges : List Bound) : List Bound :=
  eliminateAll (privateNodes visible edges) (compact edges)

theorem project_public (visible : List Nat) (edges : List Bound) :
    Supported (fun node => ∀ index, node = some index → index ∈ visible) (project visible edges) := by
  let allowed := fun node : Node => node = none ∨ ∃ edge ∈ edges, node = edge.src ∨ node = edge.dst
  have valid : Supported allowed edges := fun edge mem =>
    ⟨.inr ⟨edge, mem, .inl rfl⟩, .inr ⟨edge, mem, .inr rfl⟩⟩
  have initial : Supported allowed (compact edges) := fun edge mem => valid edge (compact_subset _ mem)
  have kept := support_all (privateNodes visible edges) (show allowed none from .inl rfl) initial
  have publicOnly (node : Node) (ok : allowed node ∧ ∀ i ∈ privateNodes visible edges, node ≠ some i)
      (index : Nat) (eq : node = some index) : index ∈ visible := by
    subst node
    by_cases present : index ∈ visible
    · exact present
    refine False.elim (ok.2 index ?_ rfl)
    apply List.mem_filter.mpr
    refine ⟨List.mem_eraseDups.mpr (List.mem_flatMap.mpr ?_), by simp [present]⟩
    rcases ok.1 with impossible | ⟨edge, mem, left | right⟩
    · cases impossible
    · exact ⟨edge, mem, List.mem_append.mpr (.inl (by rw [← left]; simp))⟩
    · exact ⟨edge, mem, List.mem_append.mpr (.inr (by rw [← right]; simp))⟩
  intro edge mem
  exact ⟨publicOnly _ (kept edge mem).1, publicOnly _ (kept edge mem).2⟩

def reconstruct (visible : List Nat) (edges : List Bound) (val : Val) : Val :=
  extend (privateNodes visible edges) (compact edges) val

theorem reconstruct_spec {visible edges val} (sol : Satisfies (project visible edges) val) :
    Satisfies edges (reconstruct visible edges val) ∧
      ∀ name ∈ visible, reconstruct visible edges val name = val name := by
  obtain ⟨sat, same⟩ := extend_spec (privateNodes visible edges) (compact edges) val sol
  exact ⟨(compact_iff _ _).mp sat, fun name mem => same name (by simp [privateNodes, mem])⟩

theorem project_iff (visible : List Nat) (edges : List Bound) (val : Val) :
    Satisfies (project visible edges) val ↔
      ∃ other, Satisfies edges other ∧ ∀ name ∈ visible, other name = val name := by
  constructor
  · exact fun sol => ⟨_, reconstruct_spec sol⟩
  rintro ⟨other, sol, agree⟩ edge mem
  have eq (node : Node) (ok : ∀ index, node = some index → index ∈ visible) :
      read other node = read val node := by
    cases node with
    | none => rfl
    | some index => exact agree _ (ok index rfl)
  obtain ⟨src, dst⟩ := project_public visible edges edge mem
  unfold Bound.Holds
  rw [← eq _ src, ← eq _ dst]
  exact restrict_solves (privateNodes visible edges) ((compact_iff _ _).mpr sol) edge mem

theorem project_edges_iff (visible : List Nat) (edges : List Edge) (val : Val) :
    Satisfies (project visible (edges.map weighted)) val ↔
      ∃ other, Solves edges other ∧ ∀ name ∈ visible, other name = val name := by
  simp only [project_iff, weighted_iff]

example : eliminate 0 [⟨some 1, some 0, 1⟩] = [⟨some 1, none, 1⟩] := by decide
example : eliminate 0 [⟨some 0, some 0, 1⟩] = [⟨none, none, 1⟩] := by decide

private def exampleEdges : List Bound :=
  [⟨0, 3, true⟩, ⟨3, 4, false⟩, ⟨4, 1, true⟩, ⟨4, 2, false⟩].map weighted

#guard (project [0, 1, 2] exampleEdges).contains ⟨some 0, some 1, 2⟩
#guard (project [0, 1, 2] exampleEdges).contains ⟨some 0, some 2, 1⟩
#guard project [0] exampleEdges == [⟨some 0, none, 2⟩]
#guard project [] ([⟨0, 1, true⟩, ⟨1, 0, false⟩].map weighted) == [⟨none, none, 1⟩]
#guard project [] ([⟨0, 1, false⟩, ⟨1, 0, false⟩].map weighted) == [⟨none, none, 0⟩]
#guard (project [2] ([⟨0, 1, true⟩, ⟨1, 0, false⟩, ⟨2, 2, false⟩].map weighted)).contains
  ⟨none, none, 1⟩
#guard let extension := reconstruct [0, 1, 2] exampleEdges (fun name => if name = 0 then 7 else 5)
       extension 3 == 6 && extension 4 == 6

end LSL.Ranks.Projection
