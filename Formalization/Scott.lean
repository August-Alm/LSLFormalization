import Formalization.ReadbackExamples

namespace LSL.Scott

open ReadbackExamples

def boolTy := Ty.arr .o (.arr .o .o)
def boxTy := Ty.arr (.arr boolTy boolTy) boolTy

def bit (value : Bool) : Term := .lam .o (.lam .o (.var (if value then 1 else 0) []))

def box (value : Term) : Term :=
  .lam (Ty.arr boolTy boolTy) (.app (.var 0 []) (shift 1 0 value))

def nest (field : Nat) : List Bool → Nat → Term
  | [], depth => .var (depth - 1 - field) []
  | which :: rest, depth =>
    .app (.var (depth + which.toNat) []) (.lam boolTy (nest field rest (depth + 1)))

def select (word : List Bool) (field : Nat) : Term :=
  .lam boxTy (.lam boxTy (nest field word 0))

def words : Nat → List (List Bool)
  | 0 => [[]]
  | depth + 1 => (words depth).flatMap fun rest => [false :: rest, true :: rest]

def checkWord (word : List Bool) : Bool :=
  (List.range word.length).all fun field =>
    let predicted := !(word.drop (field + 1)).contains word[field]!
    (inferRanks (select word field)).isSome == predicted

#guard (List.range 5).all fun depth => (words (depth + 1)).all checkWord

def distinct : Term := .app (.app (select [true, false] 0) (box (bit true))) (box (bit false))
def shared : Term := .app (.lam boxTy (nest 0 [false, false] 0)) (box (bit true))

def returns (term : Term) (value : Bool) : Bool :=
  let expected := erase (bit value)
  (trace 30 (share term)).head?.map erase == some expected && rb (share term) == some expected

#guard (inferRanks distinct).isSome && returns distinct true
#guard (inferRanks shared).isNone && returns shared true

def factory : Term := .lam boolTy (box (.var 0 []))

def viaFactory : Term :=
  .app (.lam (Ty.arr boolTy boxTy)
    (.app (.app (.var 0 []) (bit true))
      (.lam boolTy (.app (.app (.var 1 []) (bit false)) (.lam boolTy (.var 1 [])))))) factory

#guard (inferRanks viaFactory).isNone && returns viaFactory true
#guard ((beta? viaFactory).bind inferRanks).isSome

def natTy : Nat → Ty
  | 0 => boolTy
  | depth + 1 => Ty.arr boolTy (.arr (.arr (natTy depth) boolTy) boolTy)

def numeralAt : Nat → Term
  | 0 => bit false
  | depth + 1 =>
    .lam boolTy (.lam (Ty.arr (natTy depth) boolTy)
      (if depth = 0 then .var 1 [] else .app (.var 0 []) (numeralAt depth)))

theorem natTy_rank (depth : Nat) : (natTy depth).rank = 1 + 2 * depth := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    have base : boolTy.rank = 1 := rfl
    simp only [natTy, Ty.arr, Ty.rank, base, ih]
    omega

#guard (List.range 8).all fun index =>
  let depth := index + 1
  (inferRanks (numeralAt depth)).map Prod.snd == some (natTy depth)

def Feasible {α : Type} (selected : α) (later : List α) (minimum : Nat) : Prop :=
  ∃ (field branch : α → Nat),
    (∀ name, minimum ≤ field name ∧ field name < branch name ∧ field selected ≤ branch name) ∧
    ∀ name ∈ later, branch name ≤ field selected

theorem feasible_iff {α : Type} (selected : α) (later : List α) (minimum : Nat) :
    Feasible selected later minimum ↔ selected ∉ later := by
  constructor
  · rintro ⟨field, branch, bounds, capture⟩ mem
    exact Nat.not_lt_of_ge (capture selected mem) (bounds selected).2.1
  · intro absent
    classical
    let field (name : α) := if name = selected then minimum + 1 else minimum
    refine ⟨field, fun name => field name + 1, ?_, ?_⟩
    · intro name
      by_cases eq : name = selected <;> simp [field, eq]
    · intro name mem
      have ne : name ≠ selected := by rintro rfl; exact absent mem
      simp [field, ne]

end LSL.Scott
