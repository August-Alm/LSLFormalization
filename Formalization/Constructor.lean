import Formalization.SourceScott
import Formalization.NormalForm

namespace LSL.Affine

def Once : Term → Prop
  | .var _ _ => True
  | .lam _ body => occurrences 0 body ≤ 1 ∧ Once body
  | .app fn arg => Once fn ∧ Once arg

end LSL.Affine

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

theorem once_sub {term sub : Term} (once : Affine.Once term) {a : Addr}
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

end LSL.Source.Scott
