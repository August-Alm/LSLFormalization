import Formalization.NormalForm

namespace LSL

/-- The sides that `σ` has for label `l`, in order. -/
def fproj (l : Label) : Path → List Side
  | [] => []
  | (l', s) :: σ => if l' = l then s :: fproj l σ else fproj l σ

/-- The sides that the path `π` has for label `l`, nearest the binder first. -/
def bproj (l : Label) (π : Path) : List Side := fproj l π.reverse

/-- The lists differ at a position that both have. -/
def Diverge : List Side → List Side → Prop
  | a :: as, b :: bs => a ≠ b ∨ Diverge as bs
  | _, _ => False

def Clash (π ρ : Path) : Prop := ∃ l, Diverge (bproj l π) (bproj l ρ)

theorem fproj_append (l : Label) : ∀ (σ σ' : Path), fproj l (σ ++ σ') = fproj l σ ++ fproj l σ'
  | [], _ => rfl
  | (l', s) :: σ, σ' => by
    by_cases h : l' = l <;> simp [fproj, h, fproj_append l σ σ']

theorem bproj_append (l : Label) (π ρ : Path) : bproj l (π ++ ρ) = bproj l ρ ++ bproj l π := by
  simp [bproj, fproj_append]

theorem bproj_cons (l l' : Label) (s : Side) (π : Path) :
    bproj l ((l', s) :: π) = bproj l π ++ (if l' = l then [s] else []) := by
  simp only [bproj, List.reverse_cons, fproj_append, fproj]

theorem diverge_ne : ∀ (a b x y : List Side), Diverge a b → a ++ x ≠ b ++ y
  | [], _, _, _, h => by simp [Diverge] at h
  | _ :: _, [], _, _, h => by simp [Diverge] at h
  | a :: as, b :: bs, x, y, h => by
    simp only [Diverge] at h
    intro heq
    simp only [List.cons_append, List.cons.injEq] at heq
    rcases h with h | h
    · exact h heq.1
    · exact diverge_ne as bs x y h heq.2

theorem pushPath_apply : ∀ (ρ : Path) (D : Stacks) (l : Label),
    pushPath D ρ l = bproj l ρ ++ D l
  | [], _, _ => rfl
  | (l', s) :: ρ, D, l => by
    simp only [pushPath]
    rw [pushPath_apply ρ (Stacks.push D l' s) l, bproj_cons, List.append_assoc]
    congr 1
    unfold Stacks.push
    by_cases h : l = l'
    · subst h
      simp
    · have h' : ¬ l' = l := fun e => h e.symm
      simp [h, h']

theorem popPath_some : ∀ (σ : Path) (S S' : Stacks), popPath S σ = some S' →
    ∀ l : Label, S l = fproj l σ ++ S' l
  | [], S, S', h, l => by
    simp only [popPath, Option.some.injEq] at h
    subst h
    rfl
  | (l', s) :: σ, S, S', h, l => by
    simp only [popPath] at h
    cases hS : S l' with
    | nil => simp [hS] at h
    | cons s' rest =>
      simp only [hS] at h
      by_cases hs : s' = s
      · subst hs
        simp only [ite_true] at h
        have ih := popPath_some σ _ S' h l
        by_cases hl : l' = l
        · subst hl
          simp only [ite_true] at ih
          simp only [fproj, ite_true, List.cons_append]
          rw [hS, ih]
        · have hl' : ¬ l = l' := fun e => hl e.symm
          simp only [hl', ite_false] at ih
          simp only [fproj, hl, ite_false]
          exact ih
      · simp [hs] at h

/-- No stacks have two clashing paths on top. -/
theorem popPath_unique {π ρ : Path} (h : Clash π ρ) {S S₁ S₂ : Stacks}
    (h₁ : popPath S π.reverse = some S₁) (h₂ : popPath S ρ.reverse = some S₂) : False := by
  obtain ⟨l, hl⟩ := h
  have e₁ := popPath_some _ _ _ h₁ l
  have e₂ := popPath_some _ _ _ h₂ l
  exact diverge_ne (bproj l π) (bproj l ρ) (S₁ l) (S₂ l) hl (e₁.symm.trans e₂)

theorem select_unique : ∀ (os : List (Addr × Path)) (o : Addr) (π : Path) (S S' : Stacks),
    (os.map Prod.snd).Pairwise Clash → (o, π) ∈ os → popPath S π.reverse = some S' →
      select S os = some (o, S')
  | [], _, _, _, _, _, hmem, _ => by simp at hmem
  | (o₁, π₁) :: rest, o, π, S, S', hp, hmem, hpop => by
    simp only [List.map_cons, List.pairwise_cons] at hp
    simp only [select, List.findSome?_cons]
    rcases List.mem_cons.mp hmem with heq | hrest
    · cases heq
      simp [hpop]
    · have hc : Clash π₁ π := hp.1 π (List.mem_map.mpr ⟨(o, π), hrest, rfl⟩)
      have hnone : popPath S π₁.reverse = none := by
        cases h₁ : popPath S π₁.reverse with
        | none => rfl
        | some S₁ => exact (popPath_unique hc h₁ hpop).elim
      simp only [hnone, Option.map_none]
      exact select_unique rest o π S S' hp.2 hrest hpop

/-- The paths of the occurrences of variable `i` in `t`, in order. -/
def paths : Nat → Term → List Path
  | i, .var k π => if k = i then [π] else []
  | i, .lam _ t => paths (i + 1) t
  | i, .app t u => paths i t ++ paths i u

/-- The occurrences of every bound variable have pairwise clashing paths. -/
def Distinct : Term → Prop
  | .var _ _ => True
  | .lam _ b => (paths 0 b).Pairwise Clash ∧ Distinct b
  | .app f u => Distinct f ∧ Distinct u

theorem occs_paths : ∀ (t : Term) (i : Nat) (a : Addr), (occs t i a).map Prod.snd = paths i t
  | .var j π, i, a => by
    simp only [occs, paths]
    split <;> rfl
  | .lam _ t, i, a => by
    simp only [occs, paths]
    exact occs_paths t (i + 1) _
  | .app f u, i, a => by
    simp only [occs, paths, List.map_append, occs_paths f, occs_paths u]

theorem distinct_sub {t : Term} (h : Distinct t) : ∀ (a : Addr) (s : Term),
    t.sub a = some s → Distinct s
  | [], s, hs => by
    simp only [Term.sub, List.foldr_nil, Option.some.injEq] at hs
    subst hs
    exact h
  | d :: a, s, hs => by
    rw [sub_cons] at hs
    cases hsa : t.sub a with
    | none => simp [hsa] at hs
    | some sa =>
      have hd := distinct_sub h a sa hsa
      rw [hsa] at hs
      cases sa with
      | var j ρ => cases d <;> simp [Term.child] at hs
      | lam A b =>
        cases d with
        | body =>
          simp only [Option.bind_some, Term.child, Option.some.injEq] at hs
          subst hs
          exact hd.2
        | fn => simp [Term.child] at hs
        | arg => simp [Term.child] at hs
      | app f u =>
        cases d with
        | body => simp [Term.child] at hs
        | fn =>
          simp only [Option.bind_some, Term.child, Option.some.injEq] at hs
          subst hs
          exact hd.1
        | arg =>
          simp only [Option.bind_some, Term.child, Option.some.injEq] at hs
          subst hs
          exact hd.2

/-- The fans that an occurrence passes on their `q` side. -/
def qs (base : Nat) : Nat → Path
  | 0 => []
  | m + 1 => (base + m, Side.q) :: qs base m

theorem qs_eq (base : Nat) : ∀ m : Nat,
    ((List.range m).reverse.map fun j => (base + j, Side.q)) = qs base m
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.reverse_append, List.map_append, qs_eq base m]
    rfl

theorem chain_eq (base n k : Nat) :
    chain base n k = (if k + 1 < n then [(base + k, Side.p)] else []) ++ qs base (min k (n - 1)) := by
  unfold chain
  rw [qs_eq]

theorem bproj_qs (base j : Nat) : ∀ m : Nat,
    bproj (base + j) (qs base m) = if j < m then [Side.q] else []
  | 0 => by simp [qs, bproj, fproj]
  | m + 1 => by
    rw [qs, bproj_cons, bproj_qs base j m]
    by_cases h1 : j < m
    · have h2 : ¬ m = j := by omega
      have h3 : j < m + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : j = m
      · subst h2
        simp
      · have h3 : ¬ m = j := by omega
        have h4 : ¬ j < m + 1 := by omega
        simp [h1, h3, h4]

theorem chain_clash {base n j k : Nat} (hjk : j < k) (hkn : k < n) :
    Clash (chain base n j) (chain base n k) := by
  refine ⟨base + j, ?_⟩
  have hj : bproj (base + j) (chain base n j) = [Side.p] := by
    rw [chain_eq, bproj_append, bproj_qs]
    have h1 : j + 1 < n := by omega
    have h2 : ¬ j < min j (n - 1) := by omega
    simp [h1, h2, bproj, fproj]
  have hk : bproj (base + j) (chain base n k) = [Side.q] := by
    rw [chain_eq, bproj_append, bproj_qs]
    have h2 : j < min k (n - 1) := by omega
    by_cases h1 : k + 1 < n
    · have h3 : ¬ k = j := by omega
      simp [h1, h2, h3, bproj, fproj]
    · simp [h1, h2, bproj, fproj]
  rw [hj, hk]
  simp [Diverge]

/-- The paths of occurrences `k, …, k + m - 1` of a variable with `n` occurrences. -/
def chains (base n : Nat) : Nat → Nat → List Path
  | _, 0 => []
  | k, m + 1 => chain base n k :: chains base n (k + 1) m

theorem chains_append (base n : Nat) : ∀ (m k m' : Nat),
    chains base n k m ++ chains base n (k + m) m' = chains base n k (m + m')
  | 0, k, m' => by simp [chains]
  | m + 1, k, m' => by
    have ih := chains_append base n m (k + 1) m'
    rw [show k + 1 + m = k + (m + 1) by omega] at ih
    rw [show m + 1 + m' = (m + m') + 1 by omega]
    simp only [chains, List.cons_append, ih]

theorem mem_chains (base n : Nat) : ∀ (m k : Nat) (a : Path), a ∈ chains base n k m →
    ∃ k', k ≤ k' ∧ k' < k + m ∧ a = chain base n k'
  | 0, _, _, h => by simp [chains] at h
  | m + 1, k, a, h => by
    simp only [chains, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨k, Nat.le_refl k, by omega, h⟩
    · obtain ⟨k', h1, h2, h3⟩ := mem_chains base n m (k + 1) a h
      exact ⟨k', by omega, by omega, h3⟩

theorem pairwise_chains (base n : Nat) : ∀ (m k : Nat), k + m ≤ n →
    (chains base n k m).Pairwise Clash
  | 0, _, _ => by simp [chains]
  | m + 1, k, h => by
    simp only [chains, List.pairwise_cons]
    refine ⟨fun b hb => ?_, pairwise_chains base n m (k + 1) (by omega)⟩
    obtain ⟨k', h1, h2, rfl⟩ := mem_chains base n m (k + 1) b hb
    exact chain_clash (by omega) (by omega)

theorem shareAux_lam (A : Ann) (b : Term) (env : List (Nat × Nat)) (seen : List Nat)
    (next : Nat) :
    shareAux (.lam A b) env seen next =
      (.lam A (shareAux b ((next, occurrences 0 b) :: env) (0 :: seen)
          (next + (occurrences 0 b - 1))).1,
        (shareAux b ((next, occurrences 0 b) :: env) (0 :: seen)
          (next + (occurrences 0 b - 1))).2.1.tail,
        (shareAux b ((next, occurrences 0 b) :: env) (0 :: seen)
          (next + (occurrences 0 b - 1))).2.2) := rfl

theorem shareAux_app (f u : Term) (env : List (Nat × Nat)) (seen : List Nat) (next : Nat) :
    shareAux (.app f u) env seen next =
      (.app (shareAux f env seen next).1
          (shareAux u env (shareAux f env seen next).2.1 (shareAux f env seen next).2.2).1,
        (shareAux u env (shareAux f env seen next).2.1 (shareAux f env seen next).2.2).2.1,
        (shareAux u env (shareAux f env seen next).2.1 (shareAux f env seen next).2.2).2.2) :=
  rfl

/-- `shareAux` gives the occurrences of a variable consecutive positions on its chain. -/
theorem shareAux_paths : ∀ (t : Term) (env : List (Nat × Nat)) (seen : List Nat) (next : Nat),
    env.length = seen.length →
      (shareAux t env seen next).2.1.length = seen.length ∧
      ∀ (i base n k : Nat), env[i]? = some (base, n) → seen[i]? = some k →
        (shareAux t env seen next).2.1[i]? = some (k + occurrences i t) ∧
        paths i (shareAux t env seen next).1 = chains base n k (occurrences i t)
  | .var j π, env, seen, next, hlen => by
    simp only [shareAux]
    split
    · rename_i bj nj kj hej hsj
      refine ⟨by simp, fun i base n k hi hk => ?_⟩
      by_cases hij : j = i
      · subst hij
        rw [hej] at hi
        rw [hsj] at hk
        cases hi
        cases hk
        have hlt : j < seen.length := by
          rcases Nat.lt_or_ge j seen.length with h | h
          · exact h
          · rw [List.getElem?_eq_none h] at hsj
            cases hsj
        simp [occurrences, paths, chains, hlt]
      · simp [occurrences, paths, chains, hij, List.getElem?_set_ne hij, hk]
    · rename_i hnone
      refine ⟨rfl, fun i base n k hi hk => ?_⟩
      have hij : j ≠ i := by
        intro e
        subst e
        exact hnone base n k hi hk
      simp [occurrences, paths, chains, hij, hk]
  | .lam A b, env, seen, next, hlen => by
    obtain ⟨ihlen, ih⟩ := shareAux_paths b ((next, occurrences 0 b) :: env) (0 :: seen)
      (next + (occurrences 0 b - 1)) (by simp [hlen])
    rw [shareAux_lam]
    refine ⟨by simp [ihlen], fun i base n k hi hk => ?_⟩
    obtain ⟨h1, h2⟩ := ih (i + 1) base n k (by simpa using hi) (by simpa using hk)
    exact ⟨by simpa [occurrences] using h1, by simpa [paths, occurrences] using h2⟩
  | .app f u, env, seen, next, hlen => by
    obtain ⟨hflen, hf⟩ := shareAux_paths f env seen next hlen
    obtain ⟨hulen, hu⟩ := shareAux_paths u env (shareAux f env seen next).2.1
      (shareAux f env seen next).2.2 (by rw [hflen]; exact hlen)
    rw [shareAux_app]
    refine ⟨hulen.trans hflen, fun i base n k hi hk => ?_⟩
    obtain ⟨f1, f2⟩ := hf i base n k hi hk
    obtain ⟨u1, u2⟩ := hu i base n (k + occurrences i f) hi f1
    refine ⟨by simpa [occurrences, Nat.add_assoc] using u1, ?_⟩
    simp only [paths, occurrences]
    rw [f2, u2, chains_append]

theorem distinct_shareAux : ∀ (t : Term) (env : List (Nat × Nat)) (seen : List Nat) (next : Nat),
    env.length = seen.length → Distinct (shareAux t env seen next).1
  | .var j π, env, seen, next, _ => by
    simp only [shareAux]
    split <;> trivial
  | .lam A b, env, seen, next, hlen => by
    have hlen' : ((next, occurrences 0 b) :: env).length = (0 :: seen).length := by simp [hlen]
    have hp := ((shareAux_paths b _ _ (next + (occurrences 0 b - 1)) hlen').2 0 next
      (occurrences 0 b) 0 rfl rfl).2
    rw [shareAux_lam]
    refine ⟨?_, distinct_shareAux b _ _ _ hlen'⟩
    rw [hp]
    exact pairwise_chains _ _ _ _ (by omega)
  | .app f u, env, seen, next, hlen => by
    rw [shareAux_app]
    exact ⟨distinct_shareAux f env seen next hlen,
      distinct_shareAux u env _ _ (by rw [(shareAux_paths f env seen next hlen).1]; exact hlen)⟩

theorem share_distinct (t : Term) : Distinct (share t) :=
  distinct_shareAux t [] [] 0 rfl

end LSL
