import Std.Data.HashMap

/-!
# Solving rank constraints

An edge requires `rank src >= rank dst + gap`. Starting at zero, raise the source
of a violated edge to its current lower bound. Every solution bounds every iterate.
For completeness we compress a hypothetical solution to count the smaller ranks
among strict edge targets; the sum of the remaining increases then bounds the run.
-/

namespace LSL.Ranks

abbrev Val := Nat → Nat

structure Edge where
  src : Nat
  dst : Nat
  strict : Bool := false
  deriving Repr, DecidableEq

def Edge.gap (edge : Edge) : Nat := if edge.strict then 1 else 0

def Edge.Holds (edge : Edge) (val : Val) : Prop := val edge.dst + edge.gap ≤ val edge.src

def Solves (edges : List Edge) (val : Val) : Prop := ∀ edge ∈ edges, edge.Holds val

def compress (edges : List Edge) (val : Val) : Val := fun node =>
  (edges.filter fun edge => decide (val edge.dst < val node)).length

private theorem count_mono (edges : List Edge) (val : Val) {lo hi : Nat} (le : val lo ≤ val hi) :
    compress edges val lo ≤ compress edges val hi := by
  induction edges with
  | nil => exact Nat.le_refl 0
  | cons edge edges ih =>
    simp only [compress, List.filter_cons, decide_eq_true_eq] at *
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

private theorem count_lt (edges : List Edge) (val : Val) (edge : Edge) (mem : edge ∈ edges)
    (lt : val edge.dst < val edge.src) : compress edges val edge.dst < compress edges val edge.src := by
  induction edges with
  | nil => simp at mem
  | cons head tail ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · have h := count_mono tail val (Nat.le_of_lt lt)
      simp [compress, lt] at *
      omega
    · specialize ih rest
      simp only [compress, List.filter_cons, decide_eq_true_eq] at *
      split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem compress_solves {edges : List Edge} {val : Val} (sol : Solves edges val) :
    Solves edges (compress (edges.filter Edge.strict) val) := by
  intro edge mem
  have bound := sol edge mem
  unfold Edge.Holds Edge.gap at *
  split at bound
  · rename_i strict
    simp only [strict, ↓reduceIte]
    exact count_lt _ val edge (List.mem_filter.mpr ⟨mem, strict⟩) bound
  · rename_i weak
    simp only [weak]
    exact count_mono _ val bound

def violation (edges : List Edge) (val : Val) :=
  edges.find? fun edge => val edge.src < val edge.dst + edge.gap

abbrev Table := Std.HashMap Nat Nat

def lookup (table : Table) : Val := fun node => table.getD node 0

def relax (edges : List Edge) (limit : Nat) : Nat → Table → Option Val
  | 0, _ => none
  | fuel + 1, table =>
    match violation edges (lookup table) with
    | none => some (lookup table)
    | some edge =>
      let lower := lookup table edge.dst + edge.gap
      if lower > limit then none else relax edges limit fuel (table.insert edge.src lower)

def solve (edges : List Edge) : Option Val :=
  let limit := (edges.filter Edge.strict).length
  relax edges limit (edges.length * limit + 1) ∅

private def cost (upper val : Val) : List Edge → Nat
  | [] => 0
  | edge :: rest => (upper edge.src - val edge.src) + cost upper val rest

private theorem cost_drop {upper val next : Val} (mono : ∀ x, val x ≤ next x)
    {edge : Edge} (up : val edge.src < next edge.src) (bound : next edge.src ≤ upper edge.src)
    (edges : List Edge) : cost upper next edges ≤ cost upper val edges ∧
      (edge ∈ edges → cost upper next edges < cost upper val edges) := by
  induction edges with
  | nil => simp [cost]
  | cons head tail ih =>
    simp only [cost, List.mem_cons]
    have le := mono head.src
    refine ⟨by omega, ?_⟩
    rintro (rfl | mem)
    · omega
    · have := ih.2 mem
      omega

private theorem cost_bound (edges : List Edge) (val : Val) (rest : List Edge) :
    cost (compress edges val) (fun _ => 0) rest ≤ rest.length * edges.length := by
  induction rest with
  | nil => simp [cost]
  | cons head tail ih =>
    have h : compress edges val head.src ≤ edges.length := List.length_filter_le _ _
    rw [cost, List.length_cons, Nat.succ_mul]
    omega

private theorem relax_complete {edges : List Edge} {upper : Val} {limit : Nat}
    (sol : Solves edges upper) (cap : ∀ x, upper x ≤ limit)
    (fuel : Nat) (table : Table) (le : ∀ x, lookup table x ≤ upper x)
    (room : cost upper (lookup table) edges < fuel) :
    ∃ result, relax edges limit fuel table = some result := by
  induction fuel generalizing table with
  | zero => omega
  | succ fuel ih =>
    rw [relax]
    cases found : violation edges (lookup table) with
    | none => exact ⟨_, rfl⟩
    | some edge =>
      unfold violation at found
      have mem := List.mem_of_find?_eq_some found
      let lower := lookup table edge.dst + edge.gap
      let next := lookup (table.insert edge.src lower)
      have lt : lookup table edge.src < lower := by
        simpa using List.find?_some found
      have bound : lower ≤ upper edge.src := Nat.le_trans (Nat.add_le_add_right (le edge.dst) _) (sol edge mem)
      have update : ∀ x, lookup table x ≤ next x ∧ next x ≤ upper x := by
        intro x
        have changeAt : next x = if edge.src = x then lower else lookup table x := by
          simp [next, lookup, Std.HashMap.getD_insert]
        rw [changeAt]
        split
        · subst x; exact ⟨Nat.le_of_lt lt, bound⟩
        · exact ⟨Nat.le_refl _, le x⟩
      have up : lookup table edge.src < next edge.src := by
        simpa [next, lookup, Std.HashMap.getD_insert] using lt
      have drop := (cost_drop (fun x => (update x).1) up (update edge.src).2 edges).2 mem
      have room' : cost upper next edges < fuel := by omega
      have ok : ¬ lower > limit := Nat.not_lt.mpr (Nat.le_trans bound (cap _))
      simp only [show ¬ lookup table edge.dst + edge.gap > limit from ok, ↓reduceIte]
      exact ih _ (fun x => (update x).2) room'

theorem solve_complete {edges : List Edge} {val : Val} (sol : Solves edges val) :
    ∃ result, solve edges = some result := by
  have zero : lookup ∅ = fun _ => 0 := by funext x; simp [lookup]
  unfold solve
  apply relax_complete (compress_solves sol) (fun _ => List.length_filter_le _ _)
  · rw [zero]; exact fun _ => Nat.zero_le _
  · rw [zero]; exact Nat.lt_succ_of_le (cost_bound _ val edges)

private theorem relax_sound {edges : List Edge} {result : Val} (limit fuel : Nat) (table : Table)
    (h : relax edges limit fuel table = some result) : Solves edges result := by
  induction fuel generalizing table with
  | zero => cases h
  | succ fuel ih =>
    rw [relax] at h
    split at h
    · rename_i found
      cases h
      simpa [violation, List.find?_eq_none, Solves, Edge.Holds] using found
    · dsimp only at h
      split at h
      · cases h
      · exact ih _ h

theorem solve_sound {edges : List Edge} {val : Val} (h : solve edges = some val) :
    Solves edges val := relax_sound _ _ _ h

end LSL.Ranks
