import Formalization.Blocked
import Formalization.Pointer

namespace LSL.Fresh

def Uses (body : Term) (label : Label) : Prop :=
  ∃ path ∈ paths 0 body, ∃ side, (label, side) ∈ path

open Classical in
noncomputable def owners (label : Label) : Term → Nat
  | .var _ _ => 0
  | .lam _ body => (if Uses body label then 1 else 0) + owners label body
  | .app fn arg => owners label fn + owners label arg

def Safe (term : Term) (next : Nat) := Distinct term ∧
  ∀ label, owners label term ≤ 1 ∧ (next ≤ label → owners label term = 0)

variable {term body : Term} {lo hi depth index label : Nat}

theorem counts (range : Ranged term lo hi) : owners label term ≤ 1 ∧
    (owners label term ≠ 0 → lo ≤ label ∧ label < hi) := by
  induction term generalizing lo hi with
  | var => simp [owners]
  | lam ann body ih =>
    obtain ⟨mid, le, labels, tail⟩ := range
    have upper := ranged_le _ _ _ tail
    obtain ⟨small, bound⟩ := ih tail
    rw [owners]; split
    · rename_i hit
      obtain ⟨path, present, side, found⟩ := hit
      have := labels path present label side found
      omega
    · omega
  | app fn arg left right =>
    obtain ⟨mid, first, second⟩ := range
    have low := ranged_le _ _ _ first
    have high := ranged_le _ _ _ second
    have := left first
    have := right second
    rw [owners]; omega

def start (term : Term) (base : Nat) : Term × Nat :=
  let shared := shareAux term [] [] base
  (shared.1, shared.2.2)

theorem startSafe (term : Term) (base : Nat) : Safe (start term base).1 (start term base).2 ∧
    base ≤ (start term base).2 ∧ ∀ label < base, owners label (start term base).1 = 0 := by
  have range := ranged_shareAux term [] [] base rfl
  refine ⟨⟨distinct_shareAux term [] [] base rfl, fun lbl => ?_⟩, ranged_le _ _ _ range, ?_⟩
  · have := counts (label := lbl) range
    unfold start; dsimp only; omega
  · intro lbl lt
    have := counts (label := lbl) range
    unfold start; dsimp only; omega

private theorem shiftPaths {amount : Nat} (lt : index < depth) :
    paths index (shift amount depth term) = paths index term := by
  induction term generalizing depth index with
  | var number path =>
    rw [shift]; split
    · rfl
    · simp [paths, show number ≠ index by omega, show number + amount ≠ index by omega]
  | lam _ _ ih => exact ih (Nat.succ_lt_succ lt)
  | app _ _ left right => rw [shift, paths, paths, left lt, right lt]

theorem shiftSafe (amount cut : Nat) (distinct : Distinct term) :
    Distinct (shift amount cut term) ∧ ∀ lbl, owners lbl (shift amount cut term) = owners lbl term := by
  induction term generalizing cut with
  | var => rw [shift]; split <;> simp [Distinct, owners]
  | lam ann body ih =>
    obtain ⟨clash, inside⟩ := distinct
    obtain ⟨ok, eq⟩ := ih (cut + 1) inside
    have same (lbl : Label) : Uses (shift amount (cut + 1) body) lbl ↔ Uses body lbl := by
      unfold Uses; rw [shiftPaths (Nat.zero_lt_succ _)]
    rw [shift]
    refine ⟨⟨by rw [shiftPaths (Nat.zero_lt_succ _)]; exact clash, ok⟩, ?_⟩
    intro lbl
    rw [owners, owners, eq]
    split <;> split <;> grind
  | app fn arg left right =>
    obtain ⟨first, firstEq⟩ := left cut distinct.1
    obtain ⟨second, secondEq⟩ := right cut distinct.2
    simp [shift, Distinct, owners, first, second, firstEq, secondEq]

def expand (key : Nat) (code : Term) : Nat → Term → Nat → Term × Nat
  | depth, .var index path, next =>
    if index = depth + key then
      let copy := start code next
      (shift depth 0 copy.1, copy.2)
    else (.var index path, next)
  | depth, .lam ann body, next =>
    let copy := expand key code (depth + 1) body next
    (.lam ann copy.1, copy.2)
  | depth, .app fn arg, next =>
    let left := expand key code depth fn next
    let right := expand key code depth arg left.2
    (.app left.1 right.1, right.2)

def Growth (before after : Term) (lo hi : Nat) :=
  lo ≤ hi ∧ ∀ lbl, owners lbl before ≤ owners lbl after ∧
    owners lbl after ≤ owners lbl before + 1 ∧
    (owners lbl before ≠ owners lbl after → lo ≤ lbl ∧ lbl < hi)

theorem expanded (key : Nat) (code : Term) (depth lo : Nat) (distinct : Distinct term) :
    let out := expand key code depth term lo
    Blocked.Plug depth term out.1 ∧ Distinct out.1 ∧ Growth term out.1 lo out.2 := by
  induction term generalizing depth lo with
  | var index path =>
    rw [expand]; split
    · obtain ⟨⟨ok, bounded⟩, le, low⟩ := startSafe code lo
      obtain ⟨valid, eq⟩ := shiftSafe depth 0 ok
      refine ⟨.port (by omega), valid, le, fun lbl => ?_⟩
      dsimp only
      rw [owners, eq]
      obtain ⟨small, upper⟩ := bounded lbl
      have lower := low lbl
      grind
    · exact ⟨.var, distinct, Nat.le_refl _, fun _ => by simp⟩
  | lam ann body ih =>
    obtain ⟨clash, inside⟩ := distinct
    obtain ⟨plug, valid, le, bounds⟩ := ih (depth + 1) lo inside
    have pathsEq : paths 0 (expand key code (depth + 1) body lo).1 = paths 0 body := by
      rw [← occs_paths _ _ [], ← occs_paths body _ [], plug.occurrences (Nat.zero_lt_succ _)]
    rw [expand]
    refine ⟨.lam plug, ⟨pathsEq.symm ▸ clash, valid⟩, le, fun lbl => ?_⟩
    dsimp only
    have same : Uses (expand key code (depth + 1) body lo).1 lbl ↔ Uses body lbl := by
      unfold Uses; rw [pathsEq]
    have := bounds lbl
    rw [owners, owners]
    split <;> split <;> first | omega | grind
  | app fn arg left right =>
    obtain ⟨first, valid, low, leftBounds⟩ := left depth lo distinct.1
    obtain ⟨second, ok, high, rightBounds⟩ := right depth (expand key code depth fn lo).2 distinct.2
    rw [expand]
    refine ⟨.app first second, ⟨valid, ok⟩, Nat.le_trans low high, fun lbl => ?_⟩
    dsimp only
    rw [owners, owners]
    obtain ⟨leftLe, leftMax, leftRange⟩ := leftBounds lbl
    obtain ⟨rightLe, rightMax, rightRange⟩ := rightBounds lbl
    grind

theorem allocate (key : Nat) (code : Term) (safe : Safe term lo) :
    let out := expand key code 0 term lo
    Blocked.Plug 0 term out.1 ∧ Safe out.1 out.2 := by
  obtain ⟨plug, valid, le, bounds⟩ := expanded key code 0 lo safe.1
  refine ⟨plug, valid, fun lbl => ?_⟩
  obtain ⟨small, unused⟩ := safe.2 lbl
  obtain ⟨increase, upper, changed⟩ := bounds lbl
  grind

open Classical in
private noncomputable def sites (lbl : Label) : Term → List Addr
  | .var _ _ => []
  | .lam _ body => (if Uses body lbl then [[]] else []) ++ (sites lbl body).map (Dir.body :: ·)
  | .app fn arg => (sites lbl fn).map (Dir.fn :: ·) ++ (sites lbl arg).map (Dir.arg :: ·)

private theorem siteCount : (sites label term).length = owners label term := by
  induction term with
  | var => rfl
  | lam _ _ ih => rw [sites, owners]; split <;> simp [ih, Nat.add_comm]
  | app _ _ left right => simp [sites, owners, left, right]

private theorem siteOf {ann : Ann} {route : Addr}
    (found : term.sub route.reverse = some (.lam ann body)) (used : Uses body label) :
    route ∈ sites label term := by
  induction route generalizing term with
  | nil =>
    cases found
    rw [sites, ite_eq_left used]; simp
  | cons dir rest ih =>
    rw [List.reverse_cons, sub_append] at found
    change ((term.child dir).bind (·.sub rest.reverse)) = _ at found
    obtain ⟨child, hit, sub⟩ := Option.bind_eq_some_iff.mp found
    have mem := ih sub
    cases term <;> cases dir <;> cases hit <;> simp [sites, mem]

private theorem projected {addr : Addr} (nonempty : bproj label (pathAt term addr) ≠ []) :
    ∃ root, binderOf term addr = some root ∧ root.reverse ∈ sites label term := by
  cases hit : binderOf term addr with
  | none => rw [pathAt_of_none hit] at nonempty; exact False.elim (nonempty rfl)
  | some root =>
    obtain ⟨ann, body, found, present⟩ := binderOf_mem hit
    obtain ⟨side, belongs⟩ := fproj_ne_nil nonempty
    refine ⟨root, rfl, siteOf (ann := ann) (body := body) (by simpa using found) ?_⟩
    refine ⟨pathAt term addr, ?_, side, List.mem_reverse.mp belongs⟩
    rw [← occs_paths _ _ (.body :: root)]
    exact List.mem_map.mpr ⟨_, present, rfl⟩

theorem Safe.apart (safe : Safe term hi) : Apart term := by
  intro first second different lbl
  by_cases left : bproj lbl (pathAt term first) = []
  · exact .inl left
  by_cases right : bproj lbl (pathAt term second) = []
  · exact .inr right
  obtain ⟨one, atOne, memberOne⟩ := projected left
  obtain ⟨two, atTwo, memberTwo⟩ := projected right
  have unique : ∀ items : List Addr, items.length ≤ 1 → one.reverse ∈ items → two.reverse ∈ items → one = two := by
    intro items small
    cases items with
    | nil => simp
    | cons head tail =>
      cases tail with
      | nil =>
        simp only [List.mem_singleton]
        exact fun firstEq secondEq => List.reverse_inj.mp (firstEq.trans secondEq.symm)
      | cons => simp at small
  have eq := unique _ (by rw [siteCount]; exact (safe.2 lbl).1) memberOne memberTwo
  exact False.elim (different (by rw [atOne, atTwo, eq]))

private theorem sharedShift (amount cut : Nat) (env : List (Nat × Nat)) (seen : List Nat) (base : Nat) :
    erase (shift amount cut (shareAux term env seen base).1) = erase (shift amount cut term) := by
  induction term generalizing cut env seen base with
  | var index path => rw [shareAux]; split <;> simp only [shift] <;> split <;> rfl
  | lam ann body ih => simp [shareAux, shift, erase, ih]
  | app fn arg left right => simp [shareAux, shift, erase, left, right]

theorem expandErase (library : Blocked.Library) (key depth lo : Nat) :
    erase (expand key (library key) depth term lo).1 =
      erase (Blocked.link (Blocked.supply library key) depth term) := by
  induction term generalizing depth lo with
  | var index path =>
    rw [expand, Blocked.link]
    by_cases hit : index = depth + key
    · subst index
      simp only [start, sharedShift, ite_eq_right (show ¬depth + key < depth by omega),
        Nat.add_sub_cancel_left, Blocked.supply, ↓reduceIte]
    · rw [ite_eq_right hit]
      split
      · rfl
      · simp [Blocked.supply, show index - depth ≠ key by omega, shift, erase,
          show index - depth + depth = index by omega]
  | lam ann body ih => simp [expand, Blocked.link, erase, ih]
  | app fn arg left right => simp [expand, Blocked.link, erase, left, right]

end LSL.Fresh
