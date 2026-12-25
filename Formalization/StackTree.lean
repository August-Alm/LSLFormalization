import Formalization.StackRoute

namespace LSL.Source.Scott.StackRoute

open TapeEnv TapeData QueryPrefix TapePath.Nullary TapeData.Read

abbrev qs := TapeData.qs

variable {term : Term} {mark : Mark} {focus : Focus term mark} {input output : Stack}
  {front tail : List Item} {count arity level : Nat} {root : Addr} {log : List Exit}

def Block (focus : Focus term mark) (front : List Item) (count : Nat) (input : Stack) :=
  ∀ index, index < count → ∀ tail, Quiet tail →
    Predicts focus (down [] [] (front ++ (qs index ++ .p .outside :: tail))) input [] []

inductive Plan (focus : Focus term mark) : List Item → Stack → Prop where
  | stop {front : List Item} {count : Nat} {input : Stack} :
      Block focus front count input →
      (∀ tail, Predicts focus (down [] [] ((front ++ qs count) ++ tail)) input [] []) → Plan focus front input
  | head {front base : List Item} {count arity : Nat} {ticket : Exit} {input output : Stack} :
      Block focus front count input →
      Run focus (down [] [] (front ++ qs count)) (up [] [] ((base ++ [.p ticket]) ++ qs arity)) input output →
      (∀ index, index < arity → Plan focus (Request (base ++ [.p ticket]) index) output) → Plan focus front input

inductive Covered (focus : Focus term mark) : List Item → Stack → Prop where
  | ask {front tail : List Item} {input : Stack} : Ends front → Plan focus front input → Quiet tail → Covered focus (front ++ tail) input
  | back {front base tail : List Item} {count arity : Nat} {ticket : Exit} {input output : Stack} : Ends front →
      Block focus front count input →
      Run focus (down [] [] (front ++ qs count)) (up [] [] ((base ++ [.p ticket]) ++ qs arity)) input output →
      (∀ index, index < arity → Plan focus (Request (base ++ [.p ticket]) index) output) →
      Quiet tail → Covered focus ((base ++ [.p ticket]) ++ tail) output

def Response (focus : Focus term mark) (items : List Item) (output : Stack) :=
  ∃ front tail, items = front ++ tail ∧ Ends front ∧ Quiet tail ∧ ∀ rest, Quiet rest → Covered focus (front ++ rest) output

def HandlesStack (focus : Focus term mark) (items : List Item) (input : Stack) :=
  ∃ extra out output, Predicts focus (down [] [] (items ++ qs extra)) input out output ∧ (out = [] ∨ Response focus out output)

theorem atRoot {out} : Predicts focus (up [] [] out) input out input := by
  rintro ⟨pos, items, log, hist⟩ eq stack final path
  simp [PState.forget, up] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  cases path with
  | refl =>
    refine ⟨fun _ _ conflict => ?_, ?_⟩
    · cases conflict.returning
    · intro items history done; cases done; exact ⟨rfl, stack⟩
  | head move => cases move

theorem Plan.forward (tree : Plan focus front input) (ends : Ends front) (quiet : Quiet tail) :
    HandlesStack focus (front ++ tail) input := by
  cases tree with
  | @stop _ count _ blocked halt =>
    rcases splitQuiet quiet count with ⟨extra, rest, eq, _⟩ | ⟨index, rest, lt, eq, ok⟩
    · refine ⟨extra, [], [], ?_, .inl rfl⟩
      rw [List.append_assoc front tail, eq, ← List.append_assoc front]
      exact halt rest
    · refine ⟨0, [], [], ?_, .inl rfl⟩
      rw [show qs 0 = [] by rfl, List.append_nil, eq]
      exact blocked index lt rest ok
  | @head _ base count arity ticket _ output blocked route children =>
    rcases splitQuiet quiet count with ⟨extra, rest, eq, ok⟩ | ⟨index, rest, lt, eq, ok⟩
    · refine ⟨extra, ((base ++ [.p ticket]) ++ qs arity) ++ rest, output, ?_, .inr ?_⟩
      · rw [List.append_assoc front tail, eq, ← List.append_assoc front]
        exact (route.extend rest).predict atRoot
      · exact ⟨base ++ [.p ticket], qs arity ++ rest, List.append_assoc _ _ _,
          .inr ⟨_, _, rfl⟩, quietJoin (quietQ _) ok, fun _ => .back ends blocked route children⟩
    · refine ⟨0, [], [], ?_, .inl rfl⟩
      rw [show qs 0 = [] by rfl, List.append_nil, eq]
      exact blocked index lt rest ok

theorem Covered.handle (cover : Covered focus front input) : HandlesStack focus front input := by
  cases cover with
  | ask ends tree quiet => exact tree.forward ends quiet
  | @back front base tail count arity ticket history _ ends blocked route children quiet =>
    rcases splitQuiet quiet arity with ⟨extra, rest, eq, ok⟩ | ⟨index, rest, lt, eq, ok⟩
    · refine ⟨extra, (front ++ qs count) ++ rest, history, ?_, .inr ?_⟩
      · rw [List.append_assoc (base ++ [Item.p ticket]) tail, eq, ← List.append_assoc (base ++ [Item.p ticket])]
        exact (route.reverse.extend rest).predict atRoot
      · exact ⟨front, qs count ++ rest, List.append_assoc _ _ _, ends,
          quietJoin (quietQ _) ok, fun _ => .ask ends (.head blocked route children)⟩
    · have childEnds : Ends (Request (base ++ [.p ticket]) index) :=
        .inr ⟨(base ++ [.p ticket]) ++ qs index, .outside, by simp [Request]⟩
      rw [eq]; simpa [Request] using (children index lt).forward childEnds ok

theorem Plan.inputs {items hist} (tree : Plan focus [] [])
    (point : OutputPoint term items hist) (num : Nat) : Covered focus (items ++ qs num) (focus.stack hist) := by
  induction point generalizing num with
  | root => exact .ask (.inl (by simp)) tree (quietQ num)
  | @arg input history count last base top arity index final _ run done _ ih =>
    obtain ⟨extra, out, output, predict, result⟩ := (ih count).handle
    have actual : Finishes term (Start (input ++ qs count) history)
        (.done (base ++ .p top :: qs arity) final) := ⟨_, run, done⟩
    obtain ⟨_, path, finish⟩ := actual.extend (qs extra)
    obtain ⟨eq, stack⟩ := (predict _ rfl rfl _ path).2 _ _ finish
    rw [List.append_assoc, List.cons_append] at eq
    simp only [qs, TapeData.qs] at eq
    rw [← plus] at eq
    rcases result with rfl | ⟨front, tail, rfl, ends, quiet, reset⟩
    · simp at eq
    obtain ⟨rest, shape, ok⟩ := quietCut quiet eq.symm ends index num
    simp only [qs, TapeData.qs]; rw [shape, stack]; exact reset _ ok

theorem ordered (plans : ∀ focus : Focus term mark, Plan focus [] []) : OrderedReturns (share term) := by
  apply (ordered_share_iff _).mpr
  intro items hist point num last run bad
  obtain ⟨binder, expected, actual, conflict⟩ := parted_conflict point run bad
  let key : Focus term mark := ⟨binder, conflict.local_binder point run,
    actual, expected, conflict.actualBound, conflict.expectedBound, conflict.different⟩
  obtain ⟨extra, _, _, predict, _⟩ := ((plans key).inputs point num).handle
  have free := (predict _ rfl rfl _ (TapePath.Nullary.pad run (qs extra))).1
  apply free expected actual
  obtain ⟨exit, rest, eq, name⟩ := conflict.requested
  have live : (last.extend (qs extra)).live = last.live := by
    simp [PState.live, PState.extend, qs, TapeData.qs, tapeExits_append, tapeExits_replicate]
  exact ⟨conflict.returning, ⟨exit, rest ++ qs extra, by simp [PState.extend, eq], name⟩,
    conflict.newest, conflict.expectedBound, conflict.actualBound, conflict.different,
    by rw [live]; exact conflict.expectedLive, by rw [live]; exact conflict.actualLive⟩

end LSL.Source.Scott.StackRoute
