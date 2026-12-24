import Formalization.ExitOrder
import Formalization.ScottSound
import Formalization.Affine

namespace LSL.Source.Scott

private def Linear (term : Term) : Prop := Affine.Once term ∧ ∀ i, occurrences i term ≤ 1

private theorem linear_lambdas (n : Nat) {term : Term} (linear : Linear term) :
    Linear (lambdas n term) := by
  induction n with
  | zero => exact linear
  | succ n ih => exact ⟨⟨ih.2 0, ih.1⟩, fun i => ih.2 (i + 1)⟩

private theorem linear_args (indices : List Nat) (head : Term) (linear : Linear head)
    (distinct : indices.Nodup) (fresh : ∀ i ∈ indices, occurrences i head = 0) :
    Linear ((indices.map fun i => Term.var i []).foldl Term.app head) := by
  induction indices generalizing head with
  | nil => exact linear
  | cons index rest ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp distinct
    apply ih (.app head (.var index [])) _ tail
    · intro i mem
      have ne : index ≠ i := fun eq => absent (eq.symm ▸ mem)
      simp [occurrences, ne, fresh i (by simp [mem])]
    · refine ⟨⟨linear.1, trivial⟩, ?_⟩
      intro i
      by_cases same : index = i
      · subst i; simp [occurrences, fresh index (by simp)]
      · simpa [occurrences, same] using linear.2 i

theorem constructor_once (count tag arity : Nat) (valid : tag < count) :
    Affine.Once (constructor count tag arity) := by
  unfold constructor
  apply And.left (b := ∀ i, occurrences i (constructor count tag arity) ≤ 1)
  apply linear_lambdas
  apply linear_lambdas
  let indices := (List.range arity).reverse.map (fun index => count + index)
  have distinct : indices.Nodup := by
    have offset : ∀ xs : List Nat, xs.Nodup → (xs.map (fun i => count + i)).Nodup := by
      intro xs nodup
      induction xs with
      | nil => simp
      | cons x xs ih =>
        obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
        exact List.nodup_cons.mpr ⟨by simpa using fresh, ih tail⟩
    exact offset (List.range arity).reverse ((List.reverse_perm _).nodup_iff.mpr List.nodup_range)
  have lin : Linear (.var (count - 1 - tag) []) := by
    refine ⟨trivial, fun i => ?_⟩
    simp [occurrences]; split <;> omega
  have proof := linear_args indices _ lin distinct (by
    intro i mem
    obtain ⟨index, _, rfl⟩ := List.mem_map.mp mem
    simp [occurrences, show count - 1 - tag ≠ count + index by omega])
  simpa [indices, Function.comp_def] using proof

private theorem once_sub {term sub : Term} (once : Affine.Once term) {a : Addr}
    (found : term.sub a = some sub) : Affine.Once sub := by
  induction a generalizing sub with
  | nil => change some term = some sub at found; cases found; exact once
  | cons dir addr ih =>
    rw [sub_cons] at found
    cases eq : term.sub addr with
    | none => simp [eq] at found
    | some parent =>
      have ok := ih eq
      cases parent <;> cases dir <;> simp [eq, Term.child] at found <;> subst sub <;>
        simp [Affine.Once] at ok <;> first | exact ok.1 | exact ok.2

theorem conflict_outside_affine {t s b expected actual} (conflict : ReturnConflict t s b expected actual)
    {term : Term} {a : Addr} (found : t.sub a = some term) (once : Affine.Once term) :
    ∀ relative : Addr, b ≠ relative ++ a := by
  intro relative same
  obtain ⟨ann, body, node, many⟩ := conflict.duplicated
  rw [same, sub_append, found] at node
  have few := (once_sub once (a := relative) (sub := .lam ann body) node).1
  omega

theorem conflict_outside_constructor {t s b expected actual}
    (conflict : ReturnConflict t s b expected actual) {a : Addr} {count tag arity : Nat}
    (found : t.sub a = some (constructor count tag arity)) (valid : tag < count) :
    ∀ relative : Addr, b ≠ relative ++ a :=
  conflict_outside_affine conflict found (constructor_once _ _ _ valid)

theorem ordered_affine {term : Term} (once : Affine.Once term) : OrderedReturns (share term) := by
  apply (ordered_share_iff term).mpr
  intro U H point n s run bad
  obtain ⟨b, expected, actual, conflict⟩ := parted_conflict point run bad
  exact conflict_outside_affine conflict (a := []) rfl once b (List.append_nil b).symm

def ConflictSite (term : Term) (b : Addr) : Prop :=
  ∃ U H n s expected actual, OutputPoint term U H ∧
    PReach term ⟨.down [], U ++ List.replicate n .q, [], H⟩ s ∧
    ReturnConflict term s b expected actual

theorem ordered_iff_no_site (term : Term) :
    OrderedReturns (share term) ↔ ∀ b, ¬ ConflictSite term b := by
  rw [ordered_share_iff]
  constructor
  · intro order b site
    obtain ⟨U, H, n, state, expected, actual, point, run, conflict⟩ := site
    obtain ⟨ann, body, node, _⟩ := conflict.duplicated
    obtain ⟨e, tail, tape, wanted⟩ := conflict.requested
    obtain ⟨rest, pop⟩ := conflict.newest
    apply order U H point n state run
    simp [pstep, conflict.returning, node, tape, wanted, conflict.expectedBound, pop, conflict.different]
  · intro absent U H point n s run bad
    obtain ⟨b, expected, actual, conflict⟩ := parted_conflict point run bad
    exact absent b ⟨U, H, n, s, expected, actual, point, run, conflict⟩

theorem failure_site {term reduct : Term} {decls : List DataDecl} {value : Value}
    (steps : Steps (share term) reduct) (encoded : encode decls value = some (erase reduct))
    (failure : ¬ ReadsBack (share term) (erase reduct)) :
    ∃ b ann body, ConflictSite term b ∧ term.sub b = some (.lam ann body) ∧
      2 ≤ occurrences 0 body ∧
      ∀ a count tag arity, term.sub a = some (constructor count tag arity) → tag < count →
        ∀ relative : Addr, b ≠ relative ++ a := by
  obtain ⟨b, site⟩ : ∃ b, ConflictSite term b := by
    apply Classical.byContradiction
    intro absent
    exact failure (graph_value ((ordered_iff_no_site term).mpr (fun b h => absent ⟨b, h⟩)) steps encoded)
  obtain ⟨U, H, n, s, expected, actual, point, run, conflict⟩ := site
  obtain ⟨ann, body, found, many⟩ := conflict.duplicated
  exact ⟨b, ann, body, ⟨U, H, n, s, expected, actual, point, run, conflict⟩, found, many,
    fun _ _ _ _ sub valid => conflict_outside_constructor conflict sub valid⟩

theorem correct_of_separation {decls library main result}
    (adequate : Admits decls library main result → Adequate decls library main)
    (sep : Admits decls library main result → ∀ fuel term,
      compile decls library fuel none main = some term → SeparatedQueries term) :
    Correct decls library main result :=
  correct_of_ordered adequate fun admitted fuel term built =>
    (ordered_share_iff term).mpr (ordered_of_separated (sep admitted fuel term built))

end LSL.Source.Scott
