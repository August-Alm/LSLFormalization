import Formalization.QReads

namespace LSL

theorem qstep_app {t : Term} {a : Addr} {f u : Term} (h : t.sub a = some (.app f u))
    (T : List Item) (L : List Exit) :
    qstep t ⟨.down a, T, L⟩ = .next ⟨.down (.fn :: a), .q :: T, L⟩ := by
  simp [qstep, h]

theorem qstep_lam_q {t : Term} {a : Addr} {A : Ann} {b : Term} (h : t.sub a = some (.lam A b))
    (T : List Item) (L : List Exit) :
    qstep t ⟨.down a, .q :: T, L⟩ = .next ⟨.down (.body :: a), T, L⟩ := by
  simp [qstep, h]

theorem qstep_var {t : Term} {a : Addr} {i : Nat} {π : Path} {b : Addr}
    (h : t.sub a = some (.var i π)) (hb : binder a i = .inr b) (T : List Item)
    (L : List Exit) :
    qstep t ⟨.down a, T, L⟩ = .next ⟨.up b, .p ⟨a, L.take (argDepth a - argDepth b)⟩ :: T,
      L.drop (argDepth a - argDepth b)⟩ := by
  simp [qstep, h, hb]

theorem qstep_lam_p {t : Term} {a : Addr} {A : Ann} {b : Term} (h : t.sub a = some (.lam A b))
    {e : Exit} (he : binderOf t e.occ = some a) (T : List Item) (L : List Exit) :
    qstep t ⟨.down a, .p e :: T, L⟩ = .next ⟨.up e.occ, T, e.saved ++ L⟩ := by
  simp [qstep, h, he]

/-- The walk down a spine to its head. -/
theorem qspine {t : Term} : ∀ (args : List Term) (h : Term) (c : Addr),
    t.sub c = some (Term.apps h args) → ∀ (T : List Item) (L : List Exit),
      QR t ⟨.down c, T, L⟩
        ⟨.down (List.replicate args.length .fn ++ c), List.replicate args.length .q ++ T, L⟩
  | [], _, _, _, _, _ => QR.refl _ _
  | u :: rest, h, c, hs, T, L => by
    have hsub := (spine rest (.app h u) c hs).1
    exact (qspine rest (.app h u) c hs T L).trans (QR.one (qstep_app hsub _ L))

theorem qup_fn {t : Term} : ∀ (i : Nat) (c : Addr) (T : List Item) (L : List Exit),
    QR t ⟨.up (List.replicate i .fn ++ c), List.replicate i .q ++ T, L⟩ ⟨.up c, T, L⟩
  | 0, _, _, _ => QR.refl _ _
  | i + 1, c, T, L => by
    have h1 : qstep t ⟨.up (.fn :: (List.replicate i .fn ++ c)),
        .q :: (List.replicate i .q ++ T), L⟩ =
        .next ⟨.up (List.replicate i .fn ++ c), List.replicate i .q ++ T, L⟩ := rfl
    exact (QR.one h1).trans (qup_fn i c T L)

theorem argDepth_replicate_fn : ∀ (k : Nat) (a : Addr),
    argDepth (List.replicate k .fn ++ a) = argDepth a
  | 0, _ => rfl
  | k + 1, a => by
    show argDepth (.fn :: (List.replicate k .fn ++ a)) = _
    rw [argDepth_fn, argDepth_replicate_fn k a]

theorem replicate_mid {α : Type} (a : α) : ∀ (i j : Nat) (c : List α),
    List.replicate (i + (j + 1)) a ++ c = List.replicate i a ++ a :: (List.replicate j a ++ c)
  | 0, j, c => by
    rw [Nat.zero_add]
    rfl
  | i + 1, j, c => by
    rw [show i + 1 + (j + 1) = (i + (j + 1)) + 1 by omega]
    show a :: (List.replicate (i + (j + 1)) a ++ c) =
      a :: (List.replicate i a ++ a :: (List.replicate j a ++ c))
    rw [replicate_mid a i j c]

/-- With the log `L`, the machine going up from `c` reaches the root with `W` on the tape,
and from the root with `W` on the tape it comes back down to `c`. -/
def QTop (t : Term) (c : Addr) (W : List Item) (L : List Exit) : Prop :=
  (∀ T, QR t ⟨.up c, T, L⟩ ⟨.up [], W ++ T, []⟩) ∧
    ∀ T, QR t ⟨.down [], W ++ T, []⟩ ⟨.down c, T, L⟩

theorem qtop_root (t : Term) : QTop t [] [] [] :=
  ⟨fun _ => QR.refl _ _, fun _ => QR.refl _ _⟩

theorem qtop_body {t : Term} {c : Addr} {W : List Item} {L : List Exit} {A : Ann} {s : Term}
    (h : QTop t c W L) (hsub : t.sub c = some (.lam A s)) :
    QTop t (.body :: c) (W ++ [.q]) L := by
  refine ⟨fun T => ?_, fun T => ?_⟩
  · have h1 : qstep t ⟨.up (.body :: c), T, L⟩ = .next ⟨.up c, .q :: T, L⟩ := rfl
    rw [List.append_assoc]
    exact (QR.one h1).trans (h.1 (.q :: T))
  · rw [List.append_assoc]
    exact (h.2 (.q :: T)).trans (QR.one (qstep_lam_q hsub T L))

/-- The argument of a head variable: on the way up the machine leaves through the variable,
and on the way down it comes back through it. -/
theorem qtop_arg {t : Term} {c : Addr} {x : Nat} {π : Path} {b : Addr} {W : List Item}
    {sv Lb : List Exit} (pre : List Term)
    (hfn : t.sub (.fn :: c) = some (Term.apps (.var x π) pre)) (hb : binder c x = .inr b)
    (hsv : sv.length = argDepth c - argDepth b) (htop : QTop t b W Lb) (d : Exit) :
    QTop t (.arg :: c)
      (W ++ .p ⟨List.replicate pre.length .fn ++ .fn :: c, sv⟩ ::
        (List.replicate pre.length .q ++ [.p d]))
      (d :: (sv ++ Lb)) := by
  obtain ⟨hhead, hbh⟩ := head_facts pre hfn hb
  have hdep : argDepth (List.replicate pre.length .fn ++ .fn :: c) - argDepth b = sv.length := by
    rw [argDepth_replicate_fn, argDepth_fn, hsv]
  have hbo : binderOf t (List.replicate pre.length .fn ++ .fn :: c) = some b := by
    simp [binderOf, hhead, hbh]
  obtain ⟨A, body, hlam, _⟩ := occ_mem hhead hbh
  have e : ∀ T : List Item,
      W ++ .p ⟨List.replicate pre.length .fn ++ .fn :: c, sv⟩ ::
        (List.replicate pre.length .q ++ [.p d]) ++ T =
      W ++ .p ⟨List.replicate pre.length .fn ++ .fn :: c, sv⟩ ::
        (List.replicate pre.length .q ++ .p d :: T) := by
    intro T
    simp
  refine ⟨fun T => ?_, fun T => ?_⟩
  · rw [e]
    have h1 : qstep t ⟨.up (.arg :: c), T, d :: (sv ++ Lb)⟩ =
        .next ⟨.down (.fn :: c), .p d :: T, sv ++ Lb⟩ := rfl
    have h2 := qspine pre _ _ hfn (.p d :: T) (sv ++ Lb)
    have h3 := qstep_var hhead hbh (List.replicate pre.length .q ++ .p d :: T) (sv ++ Lb)
    rw [hdep, List.take_left, List.drop_left] at h3
    exact (QR.one h1).trans (h2.trans ((QR.one h3).trans (htop.1 _)))
  · rw [e]
    have h1 := qstep_lam_p hlam (e := Exit.mk (List.replicate pre.length Dir.fn ++ .fn :: c) sv)
      hbo (List.replicate pre.length .q ++ .p d :: T) Lb
    have h2 := qup_fn (t := t) pre.length (.fn :: c) (.p d :: T) (sv ++ Lb)
    have h3 : qstep t ⟨.up (.fn :: c), .p d :: T, sv ++ Lb⟩ =
        .next ⟨.down (.arg :: c), T, d :: (sv ++ Lb)⟩ := rfl
    exact (htop.2 _).trans ((QR.one h1).trans (h2.trans (QR.one h3)))

end LSL
