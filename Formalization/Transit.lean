import Formalization.Pointer

namespace LSL

@[simp] theorem argDepth_nil : argDepth [] = 0 := rfl

@[simp] theorem argDepth_body (a : Addr) : argDepth (.body :: a) = argDepth a := by
  simp [argDepth]

@[simp] theorem argDepth_fn (a : Addr) : argDepth (.fn :: a) = argDepth a := by
  simp [argDepth]

@[simp] theorem argDepth_arg (a : Addr) : argDepth (.arg :: a) = argDepth a + 1 := by
  simp [argDepth]

/-- The type of the bound variable at `o`: the one that its lambda gives it. -/
def varTy (t : Term) (o : Addr) : Option Ty :=
  (binderOf t o).bind fun b =>
    match t.sub b with
    | some (.lam A _) => some A.dom
    | _ => none

end LSL

namespace LSL

/-- The lambda at which a token that goes down into the term pops what lies below `j` `q`s,
as an address in the term. -/
def seekIn : Term → Nat → Option Addr
  | .var _ _, _ => none
  | .lam _ _, 0 => some []
  | .lam _ b, j + 1 => (seekIn b j).map (· ++ [.body])
  | .app f _, j => (seekIn f (j + 1)).map (· ++ [.fn])

def seek (t : Term) (a : Addr) (j : Nat) : Option Addr :=
  (t.sub a).bind fun s => (seekIn s j).map (· ++ a)

theorem seek_var {t : Term} {a : Addr} {i : Nat} {π : Path} (h : t.sub a = some (.var i π))
    (j : Nat) : seek t a j = none := by
  simp [seek, h, seekIn]

theorem seek_lam_zero {t : Term} {a : Addr} {A : Ann} {b : Term}
    (h : t.sub a = some (.lam A b)) : seek t a 0 = some a := by
  simp [seek, h, seekIn]

theorem seek_lam_succ {t : Term} {a : Addr} {A : Ann} {b : Term}
    (h : t.sub a = some (.lam A b)) (j : Nat) : seek t a (j + 1) = seek t (.body :: a) j := by
  cases hs : seekIn b j <;> simp [seek, sub_cons, h, Term.child, seekIn, hs]

theorem seek_app {t : Term} {a : Addr} {f u : Term} (h : t.sub a = some (.app f u))
    (j : Nat) : seek t a j = seek t (.fn :: a) (j + 1) := by
  cases hs : seekIn f (j + 1) <;> simp [seek, sub_cons, h, Term.child, seekIn, hs]

/-- The application on the spine in whose argument the address lies. -/
def topApp : Addr → Addr
  | [] => []
  | _ :: a => if argDepth a = 0 then a else topApp a

theorem topApp_cons_pos {a : Addr} (h : 0 < argDepth a) (d : Dir) :
    topApp (d :: a) = topApp a := by
  simp [topApp, Nat.ne_of_gt h]

theorem topApp_arg_zero {a : Addr} (h : argDepth a = 0) : topApp (.arg :: a) = a := by
  simp [topApp, h]

theorem argDepth_append (e b : Addr) : argDepth (e ++ b) = argDepth e + argDepth b := by
  simp [argDepth]

theorem topApp_append {b : Addr} (h : 0 < argDepth b) : ∀ e : Addr, topApp (e ++ b) = topApp b
  | [] => rfl
  | d :: e => by
    have hp : 0 < argDepth (e ++ b) := by
      rw [argDepth_append]
      omega
    rw [List.cons_append, topApp_cons_pos hp, topApp_append h e]

theorem topApp_binder {o b : Addr} {i : Nat} (h : binder o i = .inr b) (hp : 0 < argDepth b) :
    topApp o = topApp b := by
  obtain ⟨e, rfl, _⟩ := binder_inr o i b h
  rw [topApp_append (by simpa using hp), topApp_cons_pos hp]

/-- The exit is not from a global variable: its lambda, if it has one, lies inside an
argument. -/
def IsLocal (t : Term) (e : Exit) : Prop :=
  ∀ β, binderOf t e.occ = some β → 0 < argDepth β

theorem varTy_of_none {t : Term} {o : Addr} (h : binderOf t o = none) : varTy t o = none := by
  simp [varTy, h]

theorem Exit.tree_eq (e : Exit) : e.tree = e :: Exit.trees e.saved := by
  cases e with
  | mk o σ => simp [Exit.tree, Exit.saved]

/-- If `e` is the exit of a global variable, its lambda is the one matched with the
application at `α`. -/
def TopOK (t : Term) (α : Addr) (e : Exit) : Prop :=
  ∀ β, binderOf t e.occ = some β → argDepth β = 0 → seek t (.fn :: α) 0 = some β

/-- All entries of a log but the outermost are exits of local variables, and the outermost
one fits the application on the spine. -/
def LogOK (t : Term) (α : Addr) (L : List Exit) : Prop :=
  ∀ k e, L[k]? = some e → (k + 1 < L.length → IsLocal t e) ∧ (k + 1 = L.length → TopOK t α e)

theorem logOK_nil {t : Term} {α : Addr} : LogOK t α [] := by
  intro k e hk
  simp at hk

theorem logOK_drop {t : Term} {α : Addr} {L : List Exit} (n : Nat) (h : LogOK t α L) :
    LogOK t α (L.drop n) := by
  intro k e hk
  rw [List.getElem?_drop] at hk
  have hlt := (List.getElem?_eq_some_iff.mp hk).1
  obtain ⟨h1, h2⟩ := h (n + k) e hk
  exact ⟨fun hh => h1 (by simp only [List.length_drop] at hh; omega),
    fun hh => h2 (by simp only [List.length_drop] at hh; omega)⟩

theorem logOK_take_local {t : Term} {α : Addr} {L : List Exit} {n : Nat} (h : LogOK t α L)
    (hn : n < L.length) : ∀ e ∈ L.take n, IsLocal t e := by
  intro e he
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp he
  rw [List.getElem?_take] at hk
  split at hk
  · exact (h k e hk).1 (by omega)
  · cases hk

theorem logOK_single {t : Term} {α : Addr} {e : Exit} (h : TopOK t α e) : LogOK t α [e] := by
  intro k e' hk
  cases k with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    exact ⟨fun hh => by simp at hh, fun _ => h⟩
  | succ k => simp at hk

theorem logOK_cons {t : Term} {α : Addr} {e : Exit} {L : List Exit} (he : IsLocal t e)
    (h : LogOK t α L) (hL : L ≠ []) : LogOK t α (e :: L) := by
  intro k e' hk
  cases k with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    refine ⟨fun _ => he, fun hh => ?_⟩
    simp only [List.length_cons] at hh
    exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hL
  | succ k =>
    simp only [List.getElem?_cons_succ] at hk
    obtain ⟨h1, h2⟩ := h k e' hk
    exact ⟨fun hh => h1 (by simp only [List.length_cons] at hh; omega),
      fun hh => h2 (by simp only [List.length_cons] at hh; omega)⟩

theorem logOK_append {t : Term} {α : Addr} {σ L : List Exit} (hσ : ∀ e ∈ σ, IsLocal t e)
    (h : LogOK t α L) (hL : L ≠ []) : LogOK t α (σ ++ L) := by
  have hpos : 0 < L.length := List.length_pos_iff.mpr hL
  intro k e hk
  by_cases hlt : k < σ.length
  · rw [List.getElem?_append_left hlt] at hk
    exact ⟨fun _ => hσ e (List.mem_of_getElem? hk),
      fun hh => by simp only [List.length_append] at hh; omega⟩
  · rw [List.getElem?_append_right (by omega)] at hk
    obtain ⟨h1, h2⟩ := h (k - σ.length) e hk
    exact ⟨fun hh => h1 (by simp only [List.length_append] at hh; omega),
      fun hh => h2 (by simp only [List.length_append] at hh; omega)⟩

theorem logOK_cons_addr {t : Term} {a : Addr} {L : List Exit} (d : Dir)
    (hlen : L.length = argDepth a) (h : LogOK t (topApp a) L) : LogOK t (topApp (d :: a)) L := by
  rcases Nat.eq_zero_or_pos (argDepth a) with h0 | hp
  · rw [List.eq_nil_of_length_eq_zero (by omega : L.length = 0)]
    exact logOK_nil
  · rw [topApp_cons_pos hp]
    exact h

theorem logOK_addr_cons {t : Term} {a : Addr} {L : List Exit} (d : Dir)
    (hlen : L.length = argDepth a) (h : LogOK t (topApp (d :: a)) L) : LogOK t (topApp a) L := by
  rcases Nat.eq_zero_or_pos (argDepth a) with h0 | hp
  · rw [List.eq_nil_of_length_eq_zero (by omega : L.length = 0)]
    exact logOK_nil
  · rw [topApp_cons_pos hp] at h
    exact h

theorem mem_trees {e' : Exit} : ∀ {es : List Exit}, e' ∈ Exit.trees es → ∃ e ∈ es, e' ∈ e.tree
  | [], h => by simp [Exit.trees_nil] at h
  | e :: es, h => by
    simp only [Exit.trees, List.mem_append] at h
    rcases h with h | h
    · exact ⟨e, by simp, h⟩
    · obtain ⟨x, hx, hx'⟩ := mem_trees h
      exact ⟨x, by simp [hx], hx'⟩

theorem tapeExits_replicate_append (j : Nat) (R : List Item) :
    tapeExits (List.replicate j Item.q ++ R) = tapeExits R := by
  induction j with
  | zero => rfl
  | succ j ih => simpa [List.replicate_succ, tapeExits] using ih

theorem tapeExits_replicate (n : Nat) : tapeExits (List.replicate n Item.q) = [] := by
  simpa [tapeExits] using tapeExits_replicate_append n []

/-- The tape of a token on the spine: only its topmost exit may be from a global variable,
and then the token is on its way to or from the lambda of that variable. -/
def Transit (t : Term) (a : Addr) (T : List Item) : Prop :=
  ∃ j R, T = List.replicate j Item.q ++ R ∧
    (R = [] ∨ ∃ e T', R = .p e :: T' ∧ (∀ e' ∈ tapeExits T', IsLocal t e') ∧
      ∀ β, binderOf t e.occ = some β → argDepth β = 0 → seek t a j = some β)

namespace Transit

variable {t : Term} {a a' : Addr} {T : List Item}

theorem push (h : Transit t a T) (hs : ∀ j, seek t a' (j + 1) = seek t a j) :
    Transit t a' (.q :: T) := by
  obtain ⟨j, R, rfl, hR⟩ := h
  refine ⟨j + 1, R, by simp [List.replicate_succ], ?_⟩
  rcases hR with hR | ⟨e, T', hR, hl, hk⟩
  · exact .inl hR
  · exact .inr ⟨e, T', hR, hl, fun β h1 h2 => by rw [hs]; exact hk β h1 h2⟩

theorem pop (h : Transit t a (.q :: T)) (hs : ∀ j, seek t a' j = seek t a (j + 1)) :
    Transit t a' T := by
  obtain ⟨j, R, hT, hR⟩ := h
  cases j with
  | zero =>
    simp only [List.replicate_zero, List.nil_append] at hT
    rcases hR with hR | ⟨e, T', hR, _, _⟩
    · rw [hR] at hT
      cases hT
    · rw [hR] at hT
      cases hT
  | succ j =>
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at hT
    subst hT
    refine ⟨j, R, rfl, ?_⟩
    rcases hR with hR | ⟨e, T', hR, hl, hk⟩
    · exact .inl hR
    · exact .inr ⟨e, T', hR, hl, fun β h1 h2 => by rw [hs]; exact hk β h1 h2⟩

theorem top {e : Exit} (h : Transit t a (.p e :: T)) : (∀ e' ∈ tapeExits T, IsLocal t e') ∧
    ∀ β, binderOf t e.occ = some β → argDepth β = 0 → seek t a 0 = some β := by
  obtain ⟨j, R, hT, hR⟩ := h
  cases j with
  | succ j => simp [List.replicate_succ] at hT
  | zero =>
    simp only [List.replicate_zero, List.nil_append] at hT
    subst hT
    rcases hR with hR | ⟨e₂, T', hR, hl, hk⟩
    · cases hR
    · cases hR
      exact ⟨hl, hk⟩

theorem intro_p {e : Exit} (hl : ∀ e' ∈ tapeExits T, IsLocal t e')
    (hk : ∀ β, binderOf t e.occ = some β → argDepth β = 0 → seek t a 0 = some β) :
    Transit t a (.p e :: T) :=
  ⟨0, .p e :: T, rfl, .inr ⟨e, T, rfl, hl, hk⟩⟩

/-- At a variable on the spine, no exit on the tape is from a global variable. -/
theorem local_at_var (h : Transit t a T) (hv : ∀ j, seek t a j = none) :
    ∀ e ∈ tapeExits T, IsLocal t e := by
  obtain ⟨j, R, rfl, hR⟩ := h
  rw [tapeExits_replicate_append]
  rcases hR with rfl | ⟨e, T', rfl, hl, hk⟩
  · intro e he
    simp [tapeExits] at he
  · intro e' he'
    simp only [tapeExits, List.mem_append, List.mem_singleton] at he'
    rcases he' with he' | rfl
    · exact hl e' he'
    · intro β hβ
      refine Nat.pos_of_ne_zero fun h0 => ?_
      have := hk β hβ h0
      rw [hv] at this
      cases this

end Transit

theorem tape_split : ∀ T : List Item, ∃ j R, T = List.replicate j Item.q ++ R ∧
    (R = [] ∨ ∃ e T', R = .p e :: T')
  | [] => ⟨0, [], rfl, .inl rfl⟩
  | .p e :: T => ⟨0, .p e :: T, rfl, .inr ⟨e, T, rfl⟩⟩
  | .q :: T => by
    obtain ⟨j, R, hT, hR⟩ := tape_split T
    exact ⟨j + 1, R, by rw [List.replicate_succ, List.cons_append, ← hT], hR⟩

theorem transit_of_local {t : Term} {a : Addr} {T : List Item}
    (h : ∀ e ∈ tapeExits T, IsLocal t e) : Transit t a T := by
  obtain ⟨j, R, rfl, hR⟩ := tape_split T
  rw [tapeExits_replicate_append] at h
  refine ⟨j, R, rfl, ?_⟩
  rcases hR with hR | ⟨e, T', rfl⟩
  · exact .inl hR
  · refine .inr ⟨e, T', rfl, fun e' he' => h e' (by simp [tapeExits, he']), fun β hβ h0 => ?_⟩
    have := h e (by simp [tapeExits]) β hβ
    omega

def Pos.addr : Pos → Addr
  | .down a => a
  | .up a => a

/-- The exit that readback puts on the tape for an argument of a head variable. -/
def Exit.outside : Exit := .mk [] []

/-- The number of arguments that a term of the type takes. -/
def Ty.arity : Ty → Nat
  | .base _ => 0
  | .arrow _ B _ => B.arity + 1

theorem binderOf_root (t : Term) : binderOf t [] = none := by
  cases t <;> simp [binderOf, Term.sub, binder]

theorem binderOf_outside (t : Term) : binderOf t Exit.outside.occ = none := binderOf_root t

theorem varTy_outside (t : Term) : varTy t Exit.outside.occ = none :=
  varTy_of_none (binderOf_root t)

theorem pstep_done {t : Term} {s : PState} {T : List Item} {H : List Addr}
    (h : pstep t s = .done T H) : s.pos = .up [] ∧ s.tape = T ∧ s.hist = H := by
  obtain ⟨pos, tape, log, hist⟩ := s
  cases pos with
  | down a =>
    cases hsub : t.sub a with
    | none => simp [pstep, hsub] at h
    | some u =>
      cases u with
      | var i π => cases hb : binder a i <;> simp [pstep, hsub, hb] at h
      | lam A body =>
        cases tape with
        | nil => simp [pstep, hsub] at h
        | cons x T' =>
          cases x with
          | q => simp [pstep, hsub] at h
          | p e =>
            by_cases hbe : binderOf t e.occ = some a
            · cases hpop : popNewest t a hist with
              | none => simp [pstep, hsub, hbe, hpop] at h
              | some r =>
                obtain ⟨o, H₂⟩ := r
                by_cases ho : o = e.occ <;> simp [pstep, hsub, hbe, hpop, ho] at h
            · simp [pstep, hsub, hbe] at h
      | app f u => simp [pstep, hsub] at h
  | up a =>
    cases a with
    | nil =>
      simp only [pstep, PResult.done.injEq] at h
      exact ⟨rfl, h.1, h.2⟩
    | cons d a =>
      cases d with
      | body => simp [pstep] at h
      | fn =>
        cases tape with
        | nil => simp [pstep] at h
        | cons x T' => cases x <;> simp [pstep] at h
      | arg => cases log <;> simp [pstep] at h

theorem tapeExits_append : ∀ (X Y : List Item), tapeExits (X ++ Y) = tapeExits Y ++ tapeExits X
  | [], Y => by simp [tapeExits]
  | .q :: X, Y => by simpa [tapeExits] using tapeExits_append X Y
  | .p e :: X, Y => by simp [tapeExits, tapeExits_append X Y]

theorem split_first {e e₁ : Exit} {Y T' : List Item} : ∀ (j : Nat) (W : List Item),
    W ++ .p e :: Y = List.replicate j .q ++ .p e₁ :: T' →
      (∃ W₁, W = List.replicate j .q ++ .p e₁ :: W₁ ∧ T' = W₁ ++ .p e :: Y) ∨
        (W = List.replicate j .q ∧ e₁ = e ∧ T' = Y)
  | 0, [], h => by
    simp only [List.nil_append, List.replicate_zero, List.cons.injEq, Item.p.injEq] at h
    exact .inr ⟨rfl, h.1.symm, h.2.symm⟩
  | 0, x :: W, h => by
    simp only [List.cons_append, List.replicate_zero, List.nil_append, List.cons.injEq] at h
    exact .inl ⟨W, by simp [h.1], h.2.symm⟩
  | j + 1, [], h => by simp [List.replicate_succ] at h
  | j + 1, x :: W, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rcases split_first j W h with ⟨W₁, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact .inl ⟨W₁, by simp [List.replicate_succ], rfl⟩
    · exact .inr ⟨by simp [List.replicate_succ], rfl, rfl⟩

/-- What lies below the lowest exit of a tape can be replaced by anything without exits of
global variables. -/
theorem transit_swap {t : Term} {a : Addr} {W : List Item} {e : Exit} {m : Nat}
    {X : List Item} (hX : ∀ e' ∈ tapeExits X, IsLocal t e')
    (h : Transit t a (W ++ .p e :: List.replicate m .q)) : Transit t a (W ++ .p e :: X) := by
  obtain ⟨j, R, hT, hR⟩ := h
  rcases hR with rfl | ⟨e₁, T', rfl, hl, hk⟩
  · have hmem : e ∈ tapeExits (W ++ .p e :: List.replicate m .q) := by
      simp [tapeExits_append, tapeExits]
    rw [hT] at hmem
    simp [tapeExits_replicate] at hmem
  · rcases split_first j W hT with ⟨W₁, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨j, .p e₁ :: (W₁ ++ .p e :: X), by simp, .inr ⟨e₁, _, rfl, fun e' he' => ?_, hk⟩⟩
      simp only [tapeExits_append, tapeExits, List.mem_append, List.mem_singleton] at he'
      rcases he' with (he' | rfl) | he'
      · exact hX e' he'
      · exact hl _ (by simp [tapeExits_append, tapeExits])
      · exact hl e' (by simp [tapeExits_append, tapeExits, he'])
    · exact ⟨j, .p e₁ :: X, rfl, .inr ⟨e₁, X, rfl, hX, hk⟩⟩

end LSL
