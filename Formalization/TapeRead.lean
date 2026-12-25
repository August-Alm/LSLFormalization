import Formalization.TapeSource

namespace LSL.Source.Scott.TapeData

open TapeEnv QueryPrefix TapePath.Nullary

variable {term : Term} {mark : Mark} {table : Table} {ty : Ranked}

namespace Read

variable {front tail : List Item}

def Ends (front : List Item) := (∀ ptr, Item.p ptr ∉ front) ∨ ∃ left ptr, front = left ++ [.p ptr]

inductive Cover (term : Term) (mark : Mark) : List Item → Prop where
  | ask {front tail : List Item} : Ends front → Tree term mark front → Quiet tail → Cover term mark (front ++ tail)
  | back {front base tail : List Item} {count arity : Nat} {ticket : Exit} : Ends front →
      Blocked term mark front count →
      Route term mark 0 (down [] [] (front ++ qs count)) (up [] [] ((base ++ [.p ticket]) ++ qs arity)) →
      (∀ index, index < arity → Tree term mark (Request (base ++ [.p ticket]) index)) →
      Quiet tail → Cover term mark ((base ++ [.p ticket]) ++ tail)


def Output (term : Term) (mark : Mark) (items : List Item) :=
  ∃ front tail, items = front ++ tail ∧ Ends front ∧ Quiet tail ∧ ∀ rest, Quiet rest → Cover term mark (front ++ rest)

def Handles (term : Term) (mark : Mark) (items : List Item) :=
  ∃ extra out, Predict term mark out (down [] [] (items ++ qs extra)) ∧ (out = [] ∨ Output term mark out)

theorem quietQ (num) : Quiet (qs num) := by simp [Quiet, qs, tapeExits_replicate]

theorem quietJoin (left : Quiet front) (right : Quiet tail) : Quiet (front ++ tail) := by
  intro exit mem
  rw [tapeExits_append, List.mem_append] at mem
  exact mem.elim (right exit) (left exit)

theorem splitQuiet (quiet : Quiet tail) (num : Nat) :
    (∃ extra rest, tail ++ qs extra = qs num ++ rest ∧ Quiet rest) ∨
    ∃ index rest, index < num ∧ tail = qs index ++ .p .outside :: rest ∧ Quiet rest := by
  induction num generalizing tail with
  | zero => exact .inl ⟨0, tail, by simp [qs], quiet⟩
  | succ count ih =>
    cases tail with
    | nil => exact .inl ⟨count + 1, [], by simp, by simp [Quiet, tapeExits]⟩
    | cons item more =>
      cases item with
      | p ticket =>
        have outside := quiet ticket (by simp [tapeExits])
        subst ticket
        exact .inr ⟨0, more, Nat.zero_lt_succ _, rfl, fun exit mem => quiet exit (by simp [tapeExits, mem])⟩
      | q =>
        rcases ih (tail := more) quiet with ⟨extra, rest, eq, ok⟩ | ⟨index, rest, lt, eq, ok⟩
        · exact .inl ⟨extra, rest, by rw [List.cons_append, eq]; simp [qs, List.replicate_succ], ok⟩
        · exact .inr ⟨index + 1, rest, Nat.succ_lt_succ lt, by rw [eq]; simp [qs, List.replicate_succ], ok⟩

private theorem atEnd {out} : Predict term mark out (up [] [] out) := by
  rintro ⟨pos, items, log, hist⟩ eq final path
  simp [PState.forget, up] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  cases path with
  | refl =>
    constructor
    · intro _ _ _ event; cases event
    · simp [pstep]
  | head move => cases move

theorem forward (ends : Ends front) (tree : Tree term mark front) (quiet : Quiet tail) :
    Handles term mark (front ++ tail) := by
  cases tree with
  | @head _ base count arity ticket blocked route children =>
    rcases splitQuiet quiet count with ⟨extra, rest, eq, ok⟩ | ⟨index, rest, lt, eq, ok⟩
    · have full := route.extend rest (quietBound ok)
      refine ⟨extra, ((base ++ [.p ticket]) ++ qs arity) ++ rest, ?_, .inr ?_⟩
      · rw [List.append_assoc front tail, eq, ← List.append_assoc front]
        exact full.predict atEnd
      · exact ⟨base ++ [.p ticket], qs arity ++ rest, List.append_assoc _ _ _,
          .inr ⟨_, _, rfl⟩, quietJoin (quietQ _) ok, fun _ => .back ends blocked route children⟩
    · refine ⟨0, [], ?_, .inl rfl⟩
      rw [show qs 0 = [] by rfl, List.append_nil, eq]
      exact blocked index lt rest ok

theorem handle (cover : Cover term mark front) : Handles term mark front := by
  cases cover with
  | ask ends tree quiet => exact forward ends tree quiet
  | @back front base tail count arity ticket ends blocked route children quiet =>
    rcases splitQuiet quiet arity with ⟨extra, rest, eq, ok⟩ | ⟨index, rest, lt, eq, ok⟩
    · have full := route.reverse.extend rest (quietBound ok)
      refine ⟨extra, (front ++ qs count) ++ rest, ?_, .inr ?_⟩
      · rw [List.append_assoc (base ++ [Item.p ticket]) tail, eq, ← List.append_assoc (base ++ [Item.p ticket])]
        exact full.predict atEnd
      · exact ⟨front, qs count ++ rest, List.append_assoc _ _ _, ends,
          quietJoin (quietQ _) ok, fun _ => .ask ends (.head blocked route children)⟩
    · have childEnds : Ends (Request (base ++ [.p ticket]) index) :=
        .inr ⟨(base ++ [.p ticket]) ++ qs index, .outside, by simp [Request]⟩
      rw [eq]; simpa [Request] using forward childEnds (children index lt) ok

theorem inputs {items hist} (tree : Tree term mark [])
    (point : OutputPoint term items hist) (num : Nat) : Cover term mark (items ++ qs num) := by
  induction point generalizing num with
  | root => exact .ask (.inl (by simp)) tree (quietQ num)
  | @arg input history count last base top arity index final _ run done _ ih =>
    obtain ⟨extra, out, predict, result⟩ := handle (ih count)
    have actual : Finishes term (Start (input ++ qs count) history)
        (.done (base ++ .p top :: qs arity) final) := ⟨_, run, done⟩
    obtain ⟨_, path, finish⟩ := actual.extend (qs extra)
    have eq := (predict _ rfl _ path).2 _ _ finish
    rw [List.append_assoc, List.cons_append, qs, qs, ← plus] at eq
    rcases result with rfl | ⟨front, tail, rfl, ends, quiet, reset⟩
    · simp at eq
    obtain ⟨rest, shape, ok⟩ := quietCut quiet eq.symm ends index num
    unfold qs; rw [shape]; exact reset _ ok

end Read

theorem weak (value : Real term mark table ty [] []) : WeakTape term mark := by
  have tree := value.read [] .refl
  rw [SelfBool.weakTape_iff]
  rintro last ⟨items, hist, num, point, run⟩
  obtain ⟨extra, out, predict, _⟩ := Read.handle (Read.inputs tree point num)
  exact safeOfPad (predict _ rfl _ (TapePath.Nullary.pad run (qs extra))).1

theorem checkedWeak {decls library expr fuel} (ok : TableOK decls table)
    (checked : Checks ⟨table, [], [], exports table library⟩ false [] expr ty)
    (built : compile decls library fuel none expr = some term) :
    ∃ mark, RankedCode table [] term ty mark ∧ Guarded [] term mark ∧ WeakTape term mark := by
  obtain ⟨mark, ranked, guarded, value⟩ := closed ok checked built
  exact ⟨mark, ranked, guarded, weak value⟩

theorem admittedWeak {decls library expr fuel result}
    (admitted : Admits decls library expr result)
    (built : compile decls library fuel none expr = some term) :
    ∃ table ty mark, TableOK decls table ∧ Fits table [] result ty ∧
      Checks ⟨table, [], [], exports table library⟩ false [] expr ty ∧
      RankedCode table [] term ty mark ∧ Guarded [] term mark ∧ WeakTape term mark := by
  obtain ⟨table, ty, ok, fits, check⟩ := admitted
  obtain ⟨mark, ranked, guarded, weakTape⟩ := checkedWeak ok check built
  exact ⟨table, ty, mark, ok, fits, check, ranked, guarded, weakTape⟩

end LSL.Source.Scott.TapeData
