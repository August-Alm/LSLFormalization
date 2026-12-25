import Formalization.StackTree

namespace LSL.Source.Scott.StackRoute

open TapeEnv TapeData TapePath.Calls

variable {term : Term} {mark : Mark} {focus : Focus term mark} {level lower : Nat}
  {first last : QState} {input output : Stack} {state next : PState}

theorem excluded (high : focus.rank < level) (floor : Floor term mark level state)
    {occ items} (event : Boundary term state focus.addr occ items) : False := by
  obtain ⟨left, right, one, two, diff⟩ := focus.many
  apply Nat.not_le_of_lt high
  apply floor _ _ _ event focus.depth
  by_cases same : left = occ
  · exact ⟨right, two, by rw [← same]; exact Ne.symm diff⟩
  exact ⟨left, one, same⟩

theorem unchanged (high : focus.rank < level) (floor : Floor term mark level state)
    (move : pstep term state = .next next) : focus.stack next.hist = focus.stack state.hist := by
  obtain ⟨pos, tape, log, hist⟩ := state
  cases pos with
  | up addr =>
    cases addr with
    | nil => cases move
    | cons dir rest => cases dir <;> cases tape <;> cases log <;> simp [pstep] at move <;>
        first | (subst next; rfl) | (split at move <;> cases move <;> rfl)
  | down addr =>
    cases node : term.sub addr with
    | none => simp [pstep, node] at move
    | some code =>
      cases code with
      | app => simp [pstep, node] at move; subst next; rfl
      | var index labels =>
        cases binding : binder addr index with
        | inl => simp [pstep, node, binding] at move
        | inr source =>
          simp [pstep, node, binding] at move; subst next
          apply boundBy_cons_ne
          exact fun hit => excluded high floor (.leave node hit)
      | lam =>
        cases tape with
        | nil => simp [pstep, node] at move
        | cons item tail =>
          cases item with
          | q => simp [pstep, node] at move; subst next; rfl
          | p ticket =>
            by_cases hit : binderOf term ticket.occ = some addr
            · have ne : addr ≠ focus.addr := by
                intro eq; subst addr; exact excluded high floor (.enter hit)
              cases pop : popNewest term addr hist with
              | none => simp [pstep, node, hit, pop] at move
              | some pair =>
                obtain ⟨occ, rest⟩ := pair
                simp [pstep, node, hit, pop] at move
                split at move <;> try contradiction
                cases move
                obtain ⟨bound, left, right, rfl, rfl, _⟩ := popNewest_spec _ _ _ _ _ pop
                simp [Focus.stack, boundBy_append, boundBy_cons_ne (show binderOf term occ ≠ some focus.addr by simp [bound, ne])]
            · simp [pstep, node, hit] at move

theorem aboveEdge (high : focus.rank < level)
    (steps : ∀ tail, TapeEnv.Step term mark level (pad first tail) (pad last tail)) : Edge focus first last input input := by
  intro tail hist stack
  let actual : PState := ⟨first.pos, first.tape ++ tail, first.log, hist⟩
  have floor := (steps tail).good actual rfl
  have agree := pstep_forget term actual
  rw [show actual.forget = pad first tail by rfl, (steps tail).move] at agree
  refine ⟨?_, ?_, ?_⟩
  · intro expected other conflict
    obtain ⟨ticket, rest, tape, rfl⟩ := conflict.requested
    have pos := conflict.returning
    apply excluded high floor (occ := ticket.occ) (items := rest)
    have hit := conflict.expectedBound
    change actual.pos = _ at pos; change actual.tape = _ at tape
    rw [show actual = ⟨.down focus.addr, .p ticket :: rest, actual.log, actual.hist⟩ by rw [← pos, ← tape]]
    exact .enter hit
  · intro items history done
    change pstep term actual = _ at done
    rw [done] at agree; exact agree
  · intro next move
    change pstep term actual = _ at move
    rw [move] at agree
    exact ⟨agree, (unchanged high floor move).trans stack⟩

theorem above (high : focus.rank < level) (route : Route term mark level first last) :
    Run focus first last input input := by
  induction route with
  | refl => exact .refl
  | edge left right => exact .edge (aboveEdge high (fun tail => (left tail).1)) (aboveEdge high (fun tail => (right tail).1))
  | join _ _ left right => exact left.join right

theorem lift (route : Route term mark (focus.rank + 1) first last) : Path focus lower first last input input :=
  .pure (fun _ => above (Nat.lt_succ_self _) route)

end LSL.Source.Scott.StackRoute
