import Formalization.Sharing
import Formalization.Readback

namespace LSL

inductive Reach (t : Term) : State → State → Prop
  | refl {s : State} : Reach t s s
  | head {s s' s'' : State} : step t s = .next s' → Reach t s' s'' → Reach t s s''

namespace Reach

theorem one {t : Term} {s s' : State} (h : step t s = .next s') : Reach t s s' :=
  .head h .refl

theorem trans {t : Term} {s₁ s₂ s₃ : State} (h₁ : Reach t s₁ s₂) :
    Reach t s₂ s₃ → Reach t s₁ s₃ := by
  induction h₁ with
  | refl => exact fun h₂ => h₂
  | head hs _ ih => exact fun h₂ => .head hs (ih h₂)

end Reach

theorem not_out_of_stuck {t : Term} {s : State} (h : step t s = .stuck) :
    ∀ n : Nat, run n t s = none
  | 0 => rfl
  | n + 1 => by simp only [run, h]

theorem step_app {t : Term} {a : Addr} {f u : Term} (h : t.sub a = some (.app f u))
    (D : Stacks) (T : List Side) :
    step t ⟨.down a, D, T⟩ = .next ⟨.down (.fn :: a), D, .q :: T⟩ := by
  simp [step, h]

theorem step_lam_q {t : Term} {a : Addr} {A : Ann} {b : Term} (h : t.sub a = some (.lam A b))
    (D : Stacks) (T : List Side) :
    step t ⟨.down a, D, .q :: T⟩ = .next ⟨.down (.body :: a), D, T⟩ := by
  simp [step, h]

theorem step_lam_p {t : Term} {a : Addr} {A : Ann} {b : Term} (h : t.sub a = some (.lam A b))
    {D S : Stacks} {o : Addr} (hsel : select D (occs b 0 (.body :: a)) = some (o, S))
    (T : List Side) : step t ⟨.down a, D, .p :: T⟩ = .next ⟨.up o, S, T⟩ := by
  simp [step, h, hsel]

theorem step_lam_nil {t : Term} {a : Addr} {A : Ann} {b : Term} (h : t.sub a = some (.lam A b))
    (D : Stacks) : step t ⟨.down a, D, []⟩ = .stuck := by
  simp [step, h]

theorem step_var {t : Term} {a : Addr} {i : Nat} {π : Path} {b : Addr}
    (h : t.sub a = some (.var i π)) (hb : binder a i = .inr b) (D : Stacks) (T : List Side) :
    step t ⟨.down a, D, T⟩ = .next ⟨.up b, pushPath D π, .p :: T⟩ := by
  simp [step, h, hb]

theorem sub_cons (t : Term) (d : Dir) (a : Addr) :
    t.sub (d :: a) = (t.sub a).bind (·.child d) := rfl

theorem sub_append (t : Term) : ∀ (e a : Addr), t.sub (e ++ a) = (t.sub a).bind (·.sub e)
  | [], a => by
    show t.sub a = (t.sub a).bind fun s => some s
    cases t.sub a <;> rfl
  | d :: e, a => by
    show t.sub (d :: (e ++ a)) = _
    rw [sub_cons, sub_append t e a]
    cases t.sub a <;> rfl

theorem binder_replicate_fn : ∀ (k : Nat) (a : Addr) (x : Nat),
    binder (List.replicate k .fn ++ a) x = binder a x
  | 0, _, _ => rfl
  | k + 1, a, x => by
    show binder (.fn :: (List.replicate k .fn ++ a)) x = _
    simp only [binder]
    exact binder_replicate_fn k a x

theorem binder_append : ∀ (e a : Addr) (x : Nat),
    binder (e ++ a) x =
      match binder e x with
      | .inl i => binder a i
      | .inr b => .inr (b ++ a)
  | [], _, _ => by simp [binder]
  | .body :: e, a, 0 => by simp [binder]
  | .body :: e, a, x + 1 => by
    simp only [List.cons_append, binder]
    exact binder_append e a x
  | .fn :: e, a, x => by
    simp only [List.cons_append, binder]
    exact binder_append e a x
  | .arg :: e, a, x => by
    simp only [List.cons_append, binder]
    exact binder_append e a x

theorem binder_inr : ∀ (o : Addr) (x : Nat) (b : Addr), binder o x = .inr b →
    ∃ e, o = e ++ .body :: b ∧ binder e x = .inl 0
  | [], x, b, h => by simp [binder] at h
  | .body :: a, 0, b, h => by
    simp only [binder, Sum.inr.injEq] at h
    subst h
    exact ⟨[], rfl, rfl⟩
  | .body :: a, x + 1, b, h => by
    simp only [binder] at h
    obtain ⟨e, he, hbe⟩ := binder_inr a x b h
    exact ⟨.body :: e, by simp [he], by simpa [binder] using hbe⟩
  | .fn :: a, x, b, h => by
    simp only [binder] at h
    obtain ⟨e, he, hbe⟩ := binder_inr a x b h
    exact ⟨.fn :: e, by simp [he], by simpa [binder] using hbe⟩
  | .arg :: a, x, b, h => by
    simp only [binder] at h
    obtain ⟨e, he, hbe⟩ := binder_inr a x b h
    exact ⟨.arg :: e, by simp [he], by simpa [binder] using hbe⟩

/-- An occurrence at the relative address `r.reverse` in `s` is listed by `occs`. -/
theorem occs_mem_rel : ∀ (r : List Dir) (s : Term) (i : Nat) (a : Addr) (x : Nat) (π : Path),
    s.sub r.reverse = some (.var x π) → binder r.reverse x = .inl i →
      (r.reverse ++ a, π) ∈ occs s i a
  | [], s, i, a, x, π, hs, hb => by
    simp only [List.reverse_nil, Term.sub, List.foldr_nil, Option.some.injEq] at hs
    simp only [List.reverse_nil, binder, Sum.inl.injEq] at hb
    subst hs
    subst hb
    simp [occs]
  | d :: r, s, i, a, x, π, hs, hb => by
    rw [List.reverse_cons] at hs hb ⊢
    rw [sub_append] at hs
    rw [binder_append] at hb
    cases hbr : binder r.reverse x with
    | inr b' => simp [hbr] at hb
    | inl i' =>
      simp only [hbr] at hb
      cases s with
      | var j ρ => cases d <;> simp [Term.sub, Term.child] at hs
      | lam A s' =>
        cases d with
        | body =>
          cases i' with
          | zero => simp [binder] at hb
          | succ i'' =>
            simp only [binder, Sum.inl.injEq] at hb
            subst hb
            have hs' : s'.sub r.reverse = some (.var x π) := by
              simpa [Term.sub, Term.child] using hs
            have := occs_mem_rel r s' (i'' + 1) (.body :: a) x π hs' hbr
            simpa [occs] using this
        | fn => simp [Term.sub, Term.child] at hs
        | arg => simp [Term.sub, Term.child] at hs
      | app f u =>
        cases d with
        | body => simp [Term.sub, Term.child] at hs
        | fn =>
          simp only [binder, Sum.inl.injEq] at hb
          subst hb
          have hs' : f.sub r.reverse = some (.var x π) := by
            simpa [Term.sub, Term.child] using hs
          have := occs_mem_rel r f i' (.fn :: a) x π hs' hbr
          simp only [occs, List.mem_append]
          exact .inl (by simpa using this)
        | arg =>
          simp only [binder, Sum.inl.injEq] at hb
          subst hb
          have hs' : u.sub r.reverse = some (.var x π) := by
            simpa [Term.sub, Term.child] using hs
          have := occs_mem_rel r u i' (.arg :: a) x π hs' hbr
          simp only [occs, List.mem_append]
          exact .inr (by simpa using this)

theorem occ_mem {t : Term} {o : Addr} {x : Nat} {π : Path} {b : Addr}
    (hs : t.sub o = some (.var x π)) (hb : binder o x = .inr b) :
    ∃ A body, t.sub b = some (.lam A body) ∧ (o, π) ∈ occs body 0 (.body :: b) := by
  obtain ⟨e, he, hbe⟩ := binder_inr o x b hb
  subst he
  rw [sub_append, sub_cons] at hs
  cases hsb : t.sub b with
  | none => simp [hsb] at hs
  | some sb =>
    cases sb with
    | var j ρ => simp [hsb, Term.child] at hs
    | app f u => simp [hsb, Term.child] at hs
    | lam A body =>
      have hs' : body.sub e.reverse.reverse = some (.var x π) := by
        simpa [hsb, Term.child] using hs
      have := occs_mem_rel e.reverse body 0 (.body :: b) x π hs' (by simpa using hbe)
      exact ⟨A, body, rfl, by simpa using this⟩

def Term.apps (head : Term) (args : List Term) : Term := args.foldl .app head

theorem getElem?_split {α : Type} : ∀ (l : List α) (i : Nat) (u : α), l[i]? = some u →
    ∃ pre post, l = pre ++ u :: post ∧ pre.length = i
  | [], i, u, h => by simp at h
  | a :: l, 0, u, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨[], l, rfl, rfl⟩
  | a :: l, i + 1, u, h => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨pre, post, hl, hlen⟩ := getElem?_split l i u h
    exact ⟨a :: pre, post, by simp [hl], by simp [hlen]⟩

/-- The head of a spine, and the walk down to it. -/
theorem spine {t : Term} : ∀ (args : List Term) (h : Term) (c : Addr),
    t.sub c = some (Term.apps h args) →
      t.sub (List.replicate args.length .fn ++ c) = some h ∧
      ∀ (D : Stacks) (T : List Side), Reach t ⟨.down c, D, T⟩
        ⟨.down (List.replicate args.length .fn ++ c), D, List.replicate args.length .q ++ T⟩
  | [], _, _, hs => ⟨hs, fun _ _ => .refl⟩
  | u :: rest, h, c, hs => by
    obtain ⟨hsub, hreach⟩ := spine rest (.app h u) c hs
    refine ⟨?_, fun D T => ?_⟩
    · show t.sub (.fn :: (List.replicate rest.length .fn ++ c)) = some h
      rw [sub_cons, hsub]
      rfl
    · exact (hreach D T).trans (Reach.one (step_app hsub D _))

theorem head_facts {t : Term} {c : Addr} {x : Nat} {π : Path} {b : Addr} (pre : List Term)
    (hfn : t.sub (.fn :: c) = some (Term.apps (.var x π) pre)) (hb : binder c x = .inr b) :
    t.sub (List.replicate pre.length .fn ++ .fn :: c) = some (.var x π) ∧
      binder (List.replicate pre.length .fn ++ .fn :: c) x = .inr b := by
  refine ⟨(spine pre _ _ hfn).1, ?_⟩
  rw [binder_replicate_fn]
  simpa [binder] using hb

theorem dropQ_replicate : ∀ (k : Nat) (r : List Side),
    dropQ (List.replicate k .q ++ r) = (k + (dropQ r).1, (dropQ r).2)
  | 0, r => by simp
  | k + 1, r => by
    show dropQ (.q :: (List.replicate k .q ++ r)) = _
    simp only [dropQ, dropQ_replicate k r]
    congr 1
    omega

theorem parse_addr {V : List Side} {l m : Nat} (hV : dropQ V.reverse = (0, V.reverse)) :
    parse (V ++ List.replicate l .q ++ .p :: List.replicate m .q) = some (V, l, m) := by
  simp [parse, dropQ_replicate, dropQ, hV]

end LSL
