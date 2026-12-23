import Formalization.PointerSound

/-!
# Soundness for terms admitting a ranking

Resetting ranks keeps the simple types and sharing paths. Beta steps lift across this
projection in either direction, and the token machine cannot observe the projection.
-/

namespace LSL

def Ty.unrank : Ty → Ty
  | .base _ => .o
  | .arrow dom cod _ => .arr dom.unrank cod.unrank

def Term.unrank : Term → Term
  | .var index path => .var index path
  | .lam ann body => .lam ⟨ann.dom.unrank, 0⟩ body.unrank
  | .app fn arg => .app fn.unrank arg.unrank

/-- The same simply typed syntax admits a rank-safe decoration. -/
def AdmitsRanking (t : Term) : Prop :=
  ∃ ranked A, ranked.unrank = t.unrank ∧ RankSafe ranked A

namespace Ranking

open Term

theorem erase_unrank (t : Term) : erase t.unrank = erase t := by
  induction t <;> simp_all [unrank, erase]

theorem shift_unrank (t : Term) (d c : Nat) : (shift d c t).unrank = shift d c t.unrank := by
  induction t generalizing c <;> simp_all [shift, unrank]
  split <;> rfl

theorem graft_unrank (t : Term) (path : Path) (c : Nat) :
    (graft path c t).unrank = graft path c t.unrank := by
  induction t generalizing c <;> simp_all [graft, unrank]
  split <;> rfl

theorem subst_unrank (t s : Term) (j : Nat) :
    (subst j s t).unrank = subst j s.unrank t.unrank := by
  induction t generalizing j <;> simp_all [subst, unrank]
  split <;> simp [unrank, apply_ite Term.unrank, graft_unrank, shift_unrank]

theorem lift_step {t v : Term} (step : Step t v) {s : Term} (eq : s.unrank = t.unrank) :
    ∃ w, Step s w ∧ w.unrank = v.unrank := by
  induction step generalizing s with
  | beta =>
    cases s <;> simp [unrank] at eq
    case app fn arg =>
      cases fn <;> simp [unrank] at eq
      obtain ⟨⟨_, bodyEq⟩, argEq⟩ := eq
      exact ⟨_, .beta, by rw [subst_unrank, subst_unrank, bodyEq, argEq]⟩
  | lam _ ih =>
    cases s <;> simp [unrank] at eq
    obtain ⟨w, hw, he⟩ := ih eq.2
    exact ⟨_, .lam hw, by simp [unrank, eq.1, he]⟩
  | appL _ ih =>
    cases s <;> simp [unrank] at eq
    obtain ⟨w, hw, he⟩ := ih eq.1
    exact ⟨_, .appL hw, by simp [unrank, eq.2, he]⟩
  | appR _ ih =>
    cases s <;> simp [unrank] at eq
    obtain ⟨w, hw, he⟩ := ih eq.2
    exact ⟨_, .appR hw, by simp [unrank, eq.1, he]⟩

theorem lift_steps {t v : Term} (steps : Steps t v) {s : Term} (eq : s.unrank = t.unrank) :
    ∃ w, Steps s w ∧ w.unrank = v.unrank := by
  induction steps with
  | refl => exact ⟨_, .refl, eq⟩
  | tail _ step ih =>
    obtain ⟨u, hu, he⟩ := ih
    obtain ⟨w, hw, he'⟩ := lift_step step he
    exact ⟨w, .tail hu hw, he'⟩

theorem occurrences_unrank (t : Term) (index : Nat) :
    occurrences index t.unrank = occurrences index t := by
  induction t generalizing index <;> simp_all [unrank, occurrences]

theorem shareAux_unrank (t : Term) (env : List (Nat × Nat)) (seen : List Nat) (next : Nat) :
    shareAux t.unrank env seen next =
      ((shareAux t env seen next).1.unrank, (shareAux t env seen next).2) := by
  induction t generalizing env seen next with
  | var => simp only [unrank, shareAux]; split <;> rfl
  | lam _ _ ih => simp only [unrank, shareAux, occurrences_unrank, ih]
  | app _ _ ihf ihu => simp only [unrank, shareAux, ihf, ihu]

theorem share_unrank (t : Term) : (share t).unrank = share t.unrank := by
  simp only [share, shareAux_unrank]

theorem sub_unrank (t : Term) (a : Addr) : t.unrank.sub a = (t.sub a).map unrank := by
  induction a with
  | nil => rfl
  | cons dir addr ih =>
    rw [sub_cons, sub_cons, ih]
    cases t.sub addr with
    | none => rfl
    | some child => cases child <;> cases dir <;> rfl

theorem occs_unrank (t : Term) (index : Nat) (a : Addr) :
    occs t.unrank index a = occs t index a := by
  induction t generalizing index a <;> simp_all [unrank, occs]

theorem step_unrank (t : Term) (s : State) : step t.unrank s = step t s := by
  unfold step
  cases s.pos with
  | up addr => cases addr with
    | nil => rfl
    | cons dir _ => cases dir <;> rfl
  | down addr =>
    simp only [sub_unrank]
    cases t.sub addr with
    | none => rfl
    | some child => cases child <;> simp only [Option.map_some, unrank, occs_unrank]

theorem run_unrank (t : Term) (n : Nat) (s : State) : run n t.unrank s = run n t s := by
  induction n generalizing s with
  | zero => rfl
  | succ _ ih => simp only [run, step_unrank, ih]

theorem reads {s t : Term} (eq : s.unrank = t.unrank) {anc D U u}
    (h : Reads s anc D U u) : Reads t anc D U u := by
  have sem : ∀ stacks tape out, Sem s .root stacks tape out ↔ Sem t .root stacks tape out := by
    intro stacks tape out
    simp only [sem_root, ← run_unrank s, eq, run_unrank t]
  induction h with
  | node hsem hmin hp hr hl _ ih =>
    refine .node ((sem _ _ _).mp hsem) ?_ hp hr hl ih
    intro k hk
    rintro ⟨out, hout⟩
    exact hmin k hk ⟨out, (sem _ _ _).mpr hout⟩

end Ranking

/-- Only existence of a consistent decoration is needed; neither the reduction nor the
readback conclusion mentions the chosen witness. -/
theorem soundness_of_ranking {t₀ v : Term} (safe : AdmitsRanking t₀)
    (hs : Steps (share t₀) v) (hn : ∀ v', ¬ Step v v') : ReadsBack (share t₀) (erase v) := by
  obtain ⟨ranked, A, eq, cert⟩ := safe
  have shared : (share ranked).unrank = (share t₀).unrank := by
    rw [Ranking.share_unrank, Ranking.share_unrank, eq]
  obtain ⟨w, steps, same⟩ := Ranking.lift_steps hs shared
  have normal : ∀ w', ¬ Step w w' := by
    intro w' hw
    obtain ⟨v', hv, _⟩ := Ranking.lift_step hw same.symm
    exact hn v' hv
  rw [← Ranking.erase_unrank v, ← same, Ranking.erase_unrank]
  exact Ranking.reads shared (soundness cert steps normal)

end LSL