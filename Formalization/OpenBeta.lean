import Formalization.OpenOrder

namespace LSL.Source.OpenScott

open Scott Recursive

def self : Tm := .lam (.app (.var 0) (.var 0))
def marker : Tm := .app self self

def mask : Nat → Term → Tm
  | depth, .var index _ => if index < depth then .var index else marker
  | depth, .lam _ body => .lam (mask (depth + 1) body)
  | depth, .app fn arg => .app (mask depth fn) (mask depth arg)

variable {term : Term} {depth : Nat}

theorem markerClosed : Closed depth marker := by simp [Closed, marker, self]

theorem maskClosed : Closed depth (mask depth term) := by
  induction term generalizing depth with
  | var => rw [mask]; split; assumption; exact markerClosed
  | lam _ _ ih => exact ih
  | app _ _ left right => exact ⟨left, right⟩

private theorem shifted (amount cut : Nat) (path : Path) (closed : Closed cut (mask (depth + cut) term)) :
    mask (depth + cut + amount) (graft path cut (shift amount cut term)) = mask (depth + cut) term := by
  induction term generalizing cut with
  | var index tags =>
    by_cases lt : index < cut
    · simp [mask, graft, shift, lt, show index < depth + cut by omega, show index < depth + cut + amount by omega]
    · have free : ¬ index < depth + cut := fun bound => lt (by simpa [mask, bound, Closed] using closed)
      simp [mask, graft, shift, lt, free, show ¬ index + amount < cut by omega]
  | lam _ _ ih => simpa only [mask, graft, shift, Nat.add_assoc, Nat.add_comm amount 1] using congrArg Tm.lam (ih (cut + 1) closed)
  | app _ _ left right => simp only [mask, graft, shift, left _ closed.1, right _ closed.2]

theorem maskShift (amount : Nat) : mask amount (shift amount 0 term) = mask 0 term := by
  have empty (code : Term) (cut : Nat) : graft [] cut code = code := by
    induction code generalizing cut with
    | var => simp [graft]
    | lam _ _ ih => simp [graft, ih]
    | app _ _ left right => simp [graft, left, right]
  simpa [empty] using shifted (depth := 0) (term := term) amount 0 [] maskClosed

theorem maskSubst (body arg : Term) (cut : Nat) (closed : Closed 0 (mask depth arg)) :
  mask (depth + cut) (subst cut arg body) = fill [mask depth arg] cut (mask (depth + cut + 1) body) := by
  induction body generalizing cut with
  | lam _ _ ih => exact congrArg Tm.lam (ih (cut + 1))
  | app _ _ left right => simp only [subst, mask, fill, left, right]
  | var index tags =>
    by_cases lt : index < cut
    · simp [mask, subst, fill, lt, show index < depth + cut by omega, show index < depth + cut + 1 by omega]
    by_cases eq : index = cut
    · subst index
      have hit : mask (depth + cut) (graft tags 0 (shift cut 0 arg)) = mask depth arg := shifted cut 0 tags closed
      simp [subst, mask, fill, hit, show cut < depth + cut + 1 by omega]
    have miss : [mask depth arg][index - cut]? = none := List.getElem?_eq_none_iff.mpr (by simp; omega)
    by_cases bound : index < depth + cut + 1
    · simp [mask, subst, fill, lt, eq, bound, miss, show index - 1 < depth + cut by omega]
    · simp only [subst, lt, eq, ↓reduceIte, mask, bound, show ¬ index - 1 < depth + cut by omega]
      exact (fixed (depth := 0) markerClosed _ (Nat.zero_le _)).symm

private inductive Piece : Tm → Prop where
  | var : Piece (.var 0)
  | pair : Piece (.app (.var 0) (.var 0))
  | fn : Piece self
  | whole : Piece marker

private theorem inert {src dst} (run : Red src dst) (part : Piece src) : src = dst := by
  induction run with
  | refl => rfl
  | join _ _ left right => cases left part; exact right part
  | lam _ ih => cases part; exact congrArg Tm.lam (ih .pair)
  | app _ _ left right =>
    cases part with
    | pair => rw [← left .var, ← right .var]
    | whole => rw [← left .fn, ← right .fn]
  | beta => cases part; rfl

private theorem maskLam {body} (eq : mask depth term = .lam body) :
    ∃ ann child, term = .lam ann child ∧ mask (depth + 1) child = body := by
  cases term with
  | var => rw [mask] at eq; split at eq <;> cases eq
  | lam => exact ⟨_, _, rfl, Tm.lam.inj eq⟩
  | app => cases eq

theorem reflectRed {src dst} (run : Red src dst) (eq : mask depth term = src) :
    ∃ reduct, Steps term reduct ∧ mask depth reduct = dst := by
  induction run generalizing term depth with
  | refl => exact ⟨_, .refl, eq⟩
  | join _ _ left right =>
    obtain ⟨_, steps, mid⟩ := left eq
    obtain ⟨_, more, last⟩ := right mid
    exact ⟨_, Recursive.chain steps more, last⟩
  | lam _ ih =>
    obtain ⟨ann, _, rfl, child⟩ := maskLam eq
    obtain ⟨_, steps, done⟩ := ih child
    exact ⟨_, congrSteps steps (.lam ann) (fun step => .lam step), congrArg Tm.lam done⟩
  | app first second left right =>
    cases term with
    | lam => cases eq
    | var =>
      rw [mask] at eq; split at eq
      · cases eq
      · exact ⟨_, .refl, (by rw [mask, ite_eq_right (by assumption)]; exact eq.trans (inert (.app first second) (eq ▸ Piece.whole)))⟩
    | app fn arg =>
      simp only [mask, Tm.app.injEq] at eq
      obtain ⟨mid, steps, hit⟩ := left eq.1
      obtain ⟨_, more, last⟩ := right eq.2
      exact ⟨_, Recursive.chain (congrSteps steps (fun code => .app code arg) (fun step => .appL step))
        (congrSteps more (.app mid) (fun step => .appR step)), by simp [mask, hit, last]⟩
  | beta ok =>
    cases term with
    | lam => cases eq
    | var =>
      rw [mask] at eq; split at eq
      · cases eq
      · cases eq; exact ⟨_, .refl, by rw [mask, ite_eq_right (by assumption)]; rfl⟩
    | app fn arg =>
      simp only [mask, Tm.app.injEq] at eq
      obtain ⟨first, rfl⟩ := eq
      obtain ⟨_, body, rfl, rfl⟩ := maskLam first
      exact ⟨_, .tail .refl .beta, maskSubst body arg 0 ok⟩

private def Clear : Tm → Prop
  | .var _ => True
  | .lam body => Clear body
  | .app fn arg => fn ≠ self ∧ Clear fn ∧ Clear arg

private theorem clearTree {out} (tree : Tree out) : Clear out := by
  induction tree with
  | @node count index args _ trees children =>
    clear trees
    have spine (fn : Tm) (ok : Clear fn) (neq : fn ≠ self) : Clear (.apps fn args) := by
      induction args generalizing fn with
      | nil => exact ok
      | cons arg rest ih =>
        exact ih (fun item mem => children item (List.mem_cons_of_mem _ mem)) (.app fn arg)
          ⟨neq, ok, children arg List.mem_cons_self⟩ (by intro eq; cases eq)
    have lams (num : Nat) (body : Tm) (ok : Clear body) : Clear (.lams num body) := by
      induction num with | zero => exact ok | succ _ ih => exact ih
    exact lams _ _ (spine _ trivial (by intro eq; cases eq))

private theorem unmask (ok : Clear (mask depth term)) : erase term = mask depth term := by
  induction term generalizing depth with
  | var =>
    rw [mask] at ok ⊢
    split at ok
    · rw [ite_eq_left (by assumption)]; rfl
    · exact False.elim (ok.1 rfl)
  | lam _ _ ih => exact congrArg Tm.lam (ih ok)
  | app _ _ left right => rw [erase, mask, left ok.2.1, right ok.2.2]

theorem reflectValue {decls value output} (run : Red (mask 0 term) output)
    (encoded : encode decls value = some output) :
    ∃ reduct, Steps term reduct ∧ encode decls value = some (erase reduct) := by
  obtain ⟨reduct, steps, rfl⟩ := reflectRed run rfl
  exact ⟨_, steps, by rw [unmask (clearTree (encode_tree value _ encoded))]; exact encoded⟩

end LSL.Source.OpenScott
