import Formalization.SourceGuards
import Formalization.SpineOrder

namespace LSL.Source.Scott

inductive Boundary (t : Term) : PState → Addr → Addr → List Item → Prop where
  | leave {a i path tape log hist b} : t.sub a = some (.var i path) → binderOf t a = some b →
      Boundary t ⟨.down a, tape, log, hist⟩ b a tape
  | enter {b e tape log hist} : binderOf t e.occ = some b →
      Boundary t ⟨.down b, .p e :: tape, log, hist⟩ b e.occ tape

def Duplicated (t : Term) (b : Addr) : Prop :=
  ∃ x y, binderOf t x = some b ∧ binderOf t y = some b ∧ x ≠ y

end LSL.Source.Scott

namespace LSL.Source.Scott.TapeBound

def Bounded (term : Term) (marks : Mark) (level : Nat) (items : List Item) :=
  ∀ exit ∈ tapeExits items, ∀ addr, binderOf term exit.occ = some addr → (marks.binding addr).1 ≤ level

def Safe (term : Term) (marks : Mark) (state : PState) :=
  ∀ target occ tape, Boundary term state target occ tape → 0 < argDepth target →
    (∃ other, binderOf term other = some target ∧ other ≠ occ) →
    Bounded term marks (marks.binding target).1 tape

end LSL.Source.Scott.TapeBound
