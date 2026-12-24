import Formalization.RankPoly

namespace LSL.Affine

def Once : Term → Prop
  | .var _ _ => True
  | .lam _ body => occurrences 0 body ≤ 1 ∧ Once body
  | .app fn arg => Once fn ∧ Once arg

def Plain : Term → Prop
  | .var _ path => path = []
  | .lam _ body => Plain body
  | .app fn arg => Plain fn ∧ Plain arg

theorem no_fans (term : Term) (once : Once term) (plain : Plain term)
    (env : List (Nat × Nat)) (seen : List Nat) (next : Nat)
    (small : ∀ entry ∈ env, entry.2 ≤ 1) :
    (shareAux term env seen next).1 = term ∧ (shareAux term env seen next).2.2 = next := by
  induction term generalizing env seen next with
  | var index path =>
    simp only [shareAux]
    split
    · rename_i base count pos lookup _
      have bound : count ≤ 1 := small _ (List.mem_of_getElem? lookup)
      have empty : chain base count pos = [] := by
        simp [chain, show ¬ pos + 1 < count by omega, show count - 1 = 0 by omega]
      exact ⟨by rw [empty, show path = [] from plain], rfl⟩
    · exact ⟨rfl, rfl⟩
  | lam ann body ih =>
    obtain ⟨bound, rest⟩ := once
    have recBody := ih rest plain ((next, occurrences 0 body) :: env) (0 :: seen) next
      (by
        intro entry mem
        rcases List.mem_cons.mp mem with rfl | old
        · exact bound
        · exact small entry old)
    simp [shareAux, show occurrences 0 body - 1 = 0 by omega, recBody.1, recBody.2]
  | app fn arg ihf iha =>
    have left := ihf once.1 plain.1 env seen next small
    have right := iha once.2 plain.2 env (shareAux fn env seen next).2.1 next small
    simp [shareAux, left.1, left.2, right.1, right.2]

theorem share_eq {term : Term} (once : Once term) (plain : Plain term) : share term = term :=
  (no_fans term once plain [] [] 0 (by simp)).1

private theorem plain_sub {term sub : Term} (plain : Plain term) (addr : Addr)
    (found : term.sub addr = some sub) : Plain sub := by
  induction addr generalizing sub with
  | nil => cases found; exact plain
  | cons dir rest ih =>
    rw [Term.sub] at found
    obtain ⟨parent, atParent, child⟩ := Option.bind_eq_some_iff.mp found
    have hp := ih atParent
    cases parent <;> cases dir <;> simp_all [Term.child, Plain]

private theorem plain_occs {term : Term} (plain : Plain term) (index : Nat) (addr : Addr) :
    ∀ pair ∈ occs term index addr, pair.2 = [] := by
  induction term generalizing index addr with
  | var => simp only [occs]; split <;> simp_all [Plain]
  | lam _ _ ih => exact ih plain _ _
  | app _ _ ihf iha =>
    intro pair mem
    rw [occs, List.mem_append] at mem
    exact mem.elim (ihf plain.1 _ _ pair) (iha plain.2 _ _ pair)

private inductive Uniform : (Stacks → Result) → Prop where
  | stuck : Uniform (fun _ => .stuck)
  | next (pos : Pos) (tape : List Side) : Uniform (fun stacks => .next ⟨pos, stacks, tape⟩)
  | done (concl : Concl) (tape : List Side) : Uniform (fun stacks => .done (concl, stacks, tape))

private theorem uniform_step {term : Term} (plain : Plain term) (pos : Pos) (tape : List Side) :
    Uniform (fun stacks => step term ⟨pos, stacks, tape⟩) := by
  cases pos with
  | up addr =>
    cases addr with
    | nil => exact .done .root tape
    | cons dir rest =>
      cases dir with
      | body => exact .next (.up rest) (.q :: tape)
      | arg => exact .next (.down (.fn :: rest)) (.p :: tape)
      | fn =>
        cases tape with
        | nil => exact .stuck
        | cons side tail =>
          cases side with
          | p => exact .next (.down (.arg :: rest)) tail
          | q => exact .next (.up rest) tail
  | down addr =>
    simp only [step]
    cases found : term.sub addr with
    | none => exact .stuck
    | some sub =>
      have clean := plain_sub plain addr found
      cases sub with
      | app => exact .next (.down (.fn :: addr)) (.q :: tape)
      | var index path =>
        rw [show path = [] from clean]
        simp only [pushPath]
        cases binder addr index with
        | inl free => exact .done (.free free) tape
        | inr target => exact .next (.up target) (.p :: tape)
      | lam ann body =>
        cases tape with
        | nil => exact .stuck
        | cons side tail =>
          cases side with
          | q => exact .next (.down (.body :: addr)) tail
          | p =>
            dsimp only
            have empty := plain_occs (term := body) clean 0 (.body :: addr)
            cases eq : occs body 0 (.body :: addr) with
            | nil => exact .stuck
            | cons pair rest =>
              rw [eq] at empty
              obtain ⟨occ, path⟩ := pair
              have hp : path = [] := empty _ List.mem_cons_self
              subst path
              exact .next (.up occ) tail

theorem uniform_run {term : Term} (plain : Plain term) (fuel : Nat) (pos : Pos)
    (tape : List Side) : ∃ answer : Option (Concl × List Side), ∀ stacks,
      run fuel term ⟨pos, stacks, tape⟩ = answer.map (fun pair => (pair.1, stacks, pair.2)) := by
  induction fuel generalizing pos tape with
  | zero => exact ⟨none, fun _ => rfl⟩
  | succ fuel ih =>
    have uniform := uniform_step plain pos tape
    generalize eq : (fun stacks => step term ⟨pos, stacks, tape⟩) = action at uniform
    cases uniform with
    | stuck =>
      refine ⟨none, fun stacks => ?_⟩
      rw [run, show step term ⟨pos, stacks, tape⟩ = .stuck from congrFun eq stacks]; rfl
    | done concl out =>
      refine ⟨some (concl, out), fun stacks => ?_⟩
      rw [run, show step term ⟨pos, stacks, tape⟩ = .done (concl, stacks, out) from congrFun eq stacks]; rfl
    | next target rest =>
      obtain ⟨answer, same⟩ := ih target rest
      refine ⟨answer, fun stacks => ?_⟩
      rw [run, show step term ⟨pos, stacks, tape⟩ = .next ⟨target, stacks, rest⟩ from congrFun eq stacks]
      exact same stacks

def routed (term : Term) (fuel : Nat) (stacks : Stacks) (tape : List Side)
    (calls : List (Addr × Path)) (path : Path) : Option (Addr × Stacks × List Side) := do
  let (.root, after, out) ← run fuel term ⟨.down [], pushPath stacks path, tape⟩ | none
  let (target, restored) ← LSL.select after calls
  return (target, restored, out)

theorem call_eq_copy {term : Term} (once : Once term) (plain : Plain term)
    (fuel : Nat) (stacks : Stacks) (tape : List Side)
    {calls : List (Addr × Path)} {target : Addr} {path : Path}
    (distinct : (calls.map Prod.snd).Pairwise Clash) (member : (target, path) ∈ calls) :
    routed (share term) fuel stacks tape calls path =
      (run fuel term ⟨.down [], stacks, tape⟩).bind fun
        | (.root, after, out) => some (target, after, out)
        | _ => none := by
  obtain ⟨answer, uniform⟩ := uniform_run plain fuel (.down []) tape
  rw [share_eq once plain, routed, uniform, uniform]
  cases answer with
  | none => rfl
  | some pair =>
    obtain ⟨concl, out⟩ := pair
    cases concl with
    | free => rfl
    | root => simp [select_of_pairwise calls target path distinct member stacks]

open Examples Scott ReadbackExamples

example : Once factory ∧ Plain factory := by
  simp [factory, box, Once, Plain, occurrences, shift]

def onceIterator := numeral boolTy 1

example : Once onceIterator ∧ Plain onceIterator := by
  have shape : onceIterator = .lam (.arr boolTy boolTy) (.lam boolTy (.app (v 1) (v 0))) := rfl
  simp [shape, Once, Plain, occurrences, v]

def sharedOnce := RankPoly.seeds
  (.app (.lam (nat boolTy) (RankPoly.program 0 (v 2) (v 4))) onceIterator)

#guard (inferRanks sharedOnce).isNone && ((beta? sharedOnce).bind inferRanks).isSome
#guard returns sharedOnce true

end LSL.Affine
