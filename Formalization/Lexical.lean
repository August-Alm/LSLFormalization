import Formalization.BoxRoute

namespace LSL.Source.Scott.Lexical

theorem internal_iff {a relative b : Addr} {index : Nat}
    (bound : binder (relative ++ a) index = .inr b) :
    a <:+ b ↔ index < bodies relative := by
  constructor
  · intro inside
    apply Nat.lt_of_not_ge
    intro outside
    rw [binder_append_ge a outside] at bound
    exact Nat.not_lt_of_ge inside.length_le (binder_above bound).2.1
  · intro small
    obtain ⟨parent, eq⟩ := binder_lt relative index small
    rw [binder_append_inr eq] at bound
    exact ⟨parent, Sum.inr.inj bound⟩

def NoCapture (t : Term) (a : Addr) : Prop :=
  ∀ relative index path, t.sub (relative ++ a) = some (.var index path) →
    ∀ b, binder (relative ++ a) index = .inr b → index < bodies relative

theorem noCapture_iff (t : Term) (a : Addr) : NoCapture t a ↔
    ∀ port : BoxRoute.Port, (∀ o ∈ port.active, a <:+ o) → BoxRoute.Local t a port := by
  constructor
  · intro closed port entries o mem b bound
    obtain ⟨relative, rfl⟩ := entries o mem
    unfold binderOf at bound
    cases sub : t.sub (relative ++ a) <;> rw [sub] at bound <;> try contradiction
    rename_i term
    cases term <;> try contradiction
    rename_i index path
    simp only at bound
    cases eq : binder (relative ++ a) index <;> rw [eq] at bound <;> try contradiction
    cases bound
    exact (internal_iff eq).mpr (closed relative index path sub _ eq)
  · intro all relative index path sub b bound
    let port : BoxRoute.Port := ⟨[], [relative ++ a]⟩
    have entries : ∀ o ∈ port.active, a <:+ o := by
      intro o mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨relative, rfl⟩
    exact (internal_iff bound).mp (all port entries _ (List.mem_singleton_self _) b
      (by simp [binderOf, sub, bound]))

structure Duplicate where
  binder : Addr
  uses : Nat
  deriving DecidableEq, Repr

def diagnostics (a : Addr) : Term → List Duplicate
  | .var .. => []
  | .lam _ body =>
    let rest := diagnostics (.body :: a) body
    let uses := occurrences 0 body
    if 0 < argDepth a ∧ 2 ≤ uses then ⟨a, uses⟩ :: rest else rest
  | .app fn arg => diagnostics (.fn :: a) fn ++ diagnostics (.arg :: a) arg

def Site (t : Term) (a : Addr) (issue : Duplicate) : Prop :=
  ∃ relative ann body, t.sub relative = some (.lam ann body) ∧
    issue.binder = relative ++ a ∧ issue.uses = occurrences 0 body ∧
    0 < argDepth issue.binder ∧ 2 ≤ issue.uses

private theorem up {t u : Term} {dir : Dir} {a issue} (child : t.child dir = some u)
    (site : Site u (dir :: a) issue) : Site t a issue := by
  obtain ⟨relative, ann, body, found, eq, rest⟩ := site
  refine ⟨relative ++ [dir], ann, body, ?_, by simpa using eq, rest⟩
  rw [sub_append, show t.sub [dir] = some u from child]
  exact found

theorem sound {t a issue} (mem : issue ∈ diagnostics a t) : Site t a issue := by
  induction t generalizing a with
  | var => cases mem
  | lam ann body ih =>
    simp only [diagnostics] at mem
    split at mem
    · rename_i test
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨[], ann, body, rfl, rfl, rfl, test⟩
      · exact up (dir := .body) rfl (ih rest)
    · exact up (dir := .body) rfl (ih mem)
  | app fn arg left right =>
    rcases List.mem_append.mp mem with first | second
    · exact up (dir := .fn) rfl (left first)
    · exact up (dir := .arg) rfl (right second)

private theorem below {t u : Term} {a issue} (relative : Addr) (found : t.sub relative = some u)
    (mem : issue ∈ diagnostics (relative ++ a) u) : issue ∈ diagnostics a t := by
  induction relative generalizing u with
  | nil => cases found; exact mem
  | cons dir addr ih =>
    rw [Term.sub] at found
    obtain ⟨parent, atParent, child⟩ := Option.bind_eq_some_iff.mp found
    apply ih atParent
    cases parent <;> cases dir <;> simp [Term.child] at child <;> subst u
    all_goals simp only [diagnostics, List.mem_append]
    all_goals first | exact .inl mem | exact .inr mem | split <;> first | exact List.mem_cons_of_mem _ mem | exact mem

theorem complete {t a issue} (site : Site t a issue) : issue ∈ diagnostics a t := by
  obtain ⟨relative, ann, body, found, eq, uses, localDepth, many⟩ := site
  apply below relative found
  cases issue
  simp only at eq uses localDepth many
  subst_vars
  simp [diagnostics, localDepth, many]

theorem ordered {t} (clean : diagnostics [] t = []) : OrderedReturns (share t) := by
  apply (ordered_iff_no_site t).mpr
  intro b site
  have depth := conflict_local site
  obtain ⟨_, _, _, _, _, _, _, _, conflict⟩ := site
  obtain ⟨ann, body, found, many⟩ := conflict.duplicated
  have mem : (⟨b, occurrences 0 body⟩ : Duplicate) ∈ diagnostics [] t :=
    complete ⟨b, ann, body, found, (List.append_nil b).symm, rfl, depth, many⟩
  rw [clean] at mem
  cases mem

theorem callback_diagnostics : diagnostics [] Callback.plain =
    [⟨[.arg], 2⟩, ⟨Callback.param, 2⟩] := by decide +kernel

theorem conservative : ∃ t, OrderedReturns (share t) ∧ diagnostics [] t ≠ [] := by
  exact ⟨Callback.plain, Callback.ordered, by rw [callback_diagnostics]; simp⟩

end LSL.Source.Scott.Lexical
