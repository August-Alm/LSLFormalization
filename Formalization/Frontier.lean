import Formalization.Finite
import Formalization.OpenScott

namespace LSL.Source.Unfold

private def unitTable : Table := [⟨0, [], 0, [[]]⟩]

private def inhabited : Ranked → Prop
  | .base _ => False
  | .data _ => True
  | .arr dom cod _ => inhabited dom → inhabited cod

private def assumptions (ctx : Context) := ∀ entry ∈ ctx, inhabited entry.1

private theorem restricted {ctx threshold} (ok : assumptions ctx) :
    assumptions (restrict unitTable threshold ctx) := by
  intro entry present
  obtain ⟨⟨ty, zone⟩, mem, rfl⟩ := List.mem_map.mp present
  have available := ok _ mem
  dsimp only
  split <;> exact available

private theorem interpret {params iface imports mode ctx expr ty}
    (available : ∀ index member args result, imports index member args result → inhabited result)
    (checked : Checks ⟨unitTable, params, iface, imports⟩ mode ctx expr ty)
    (finite : Finite expr) (env : assumptions ctx) : inhabited ty := by
  refine Checks.rec (scope := ⟨unitTable, params, iface, imports⟩)
    (motive_1 := fun _ localCtx item kind _ => Finite item → assumptions localCtx → inhabited kind)
    (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun localCtx result arms rows _ => rows = [[]] →
      (∀ item ∈ arms, Finite item) → assumptions localCtx → inhabited result)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun {_} => trivial) (fun _ _ _ _ => trivial) ?_ ?_ checked finite env
  · intro _ _ _ _ _ found _ _ ok; exact ok _ (List.mem_of_getElem? found)
  · intro _ _ _ _ _ _ _ _ hit _ _; exact available _ _ _ _ hit
  · intro _ _ _ _ _ bad; simp [Finite] at bad
  · intro _ _ _ _ _ _ _ _ _ body good ok
    rw [inhabited]; intro arg
    apply body (by simpa [Finite] using good)
    simpa [assumptions] using And.intro arg ok
  · intro _ _ _ _ _ _ _ _ _ fn arg good ok
    rw [Finite] at good
    have applyFn := fn good.1 ok
    rw [inhabited] at applyFn
    exact applyFn (arg good.2 (restricted ok))
  · intro _ _ _ _ _ _ _ _ _ _ arg body good ok
    rw [Finite] at good
    apply body good.2
    simpa [assumptions] using And.intro (arg good.1 (restricted ok)) ok
  · intros; simp [inhabited]
  · intro _ _ _ _ _ _ _ _ _ _ found _ _ _ _ _ arms good ok
    have mem := List.mem_of_getElem? found
    simp [unitTable] at mem
    rw [Finite] at good
    exact arms (by rw [mem]) good.2 ok
  · intro _ _ impossible; cases impossible
  · intro _ _ _ _ _ _ _ _ first _ rows good ok
    cases rows
    exact first (good _ (by simp)) (by simpa [branchContext] using restricted (threshold := _) ok)

private theorem finiteExports {lib : List Group} (closed : Acyclic lib) :
    ∀ index member args result, exports unitTable lib index member args result → inhabited result := by
  induction lib with
  | nil => intro _ _ _ _ impossible; cases impossible
  | cons group older ih =>
    have previous := ih (fun block mem => closed block (List.mem_cons_of_mem _ mem))
    intro index member args result ok
    cases index with
    | succ index => exact previous index member args result ok
    | zero =>
      obtain ⟨iface, valid, hit⟩ := ok
      obtain ⟨entry, found, typed⟩ := Scott.member_at valid.2.2 hit
      exact interpret previous typed.2 (closed group (by simp) entry (List.mem_of_getElem? found)) (by simp [assumptions])

private theorem ignored (arg : Term) : ReadsBack (.app (.lam .o (.lam .o (.var 0 []))) arg) (.lam (.var 0)) := by
  refine Reads.node (n := 1) (x := 0) (args := []) (V := []) (l := 0) (m := 0)
    (E := Stacks.empty) (S := [.p]) (sem_root.mpr ⟨7, rfl⟩) ?_ rfl rfl rfl ?_
  · rintro count lt ⟨out, runOk⟩
    obtain ⟨fuel, done⟩ := sem_root.mp runOk
    have zero : count = 0 := by omega
    subst count
    match fuel with
    | 0 | 1 | 2 | _ + 3 => cases done
  · simp

theorem readbackWithoutFrontier :
    ∃ decls lib main result value table ty,
      TableOK decls table ∧ Fits table [] result ty ∧
      Checks ⟨table, [], [], exports table lib⟩ false [] main ty ∧ Evaluates lib main value ∧
      (¬ ∃ frontier, Covers table lib frontier ∧ Acyclic frontier) ∧
      ∃ graph expected, OpenScott.prepare decls 2 main = some graph ∧ Scott.encode decls value = some expected ∧
        ∀ final, Blocked.Extension graph.term final → ReadsBack final expected := by
  let lib : List Group := [⟨0, [⟨.base, .recur 0⟩]⟩]
  let main := Expr.bind .base (.ref 0 0 []) (.con 0 [] 0 [])
  have loop : exports unitTable lib 0 0 [] (.base 0) :=
    ⟨[.base 0], ⟨rfl, by simp, .cons ⟨.base, .recur rfl⟩ .nil⟩, rfl⟩
  refine ⟨[⟨0, [[]]⟩], lib, main, .data 0 [], .con 0 0 [], unitTable, .data 0, ?_,
    .data (layout := ⟨0, [], 0, [[]]⟩) rfl rfl .nil,
    .bind .base (.ref .nil loop) (.con (layout := ⟨0, [], 0, [[]]⟩) (types := []) rfl rfl .nil rfl .nil),
    ⟨2, rfl⟩, ?_, ⟨⟨.app (.lam .o (.lam .o (.var 0 []))) (.var 0 []), 0⟩, .lam (.var 0), rfl, by rw [Scott.encode]; rfl,
      fun _ extension => extension.preserves (ignored (.var 0 []))⟩⟩
  · intro layout mem
    simp [unitTable] at mem
    subst layout
    exact ⟨⟨0, [[]]⟩, rfl, rfl, by simp, .cons .nil .nil, by simp [Stored]⟩
  · rintro ⟨frontier, covers, closed⟩
    have bad := finiteExports closed _ _ _ _ (covers _ _ _ _ loop)
    simp [inhabited] at bad

theorem noUniversalFrontier :
    ∃ decls lib main result value table ty,
      TableOK decls table ∧ Fits table [] result ty ∧
      Checks ⟨table, [], [], exports table lib⟩ false [] main ty ∧ Evaluates lib main value ∧
      ¬ ∃ frontier, Covers table lib frontier ∧ Acyclic frontier := by
  obtain ⟨_, _, _, _, _, _, _, ok, fits, typed, done, impossible, _⟩ := readbackWithoutFrontier
  exact ⟨_, _, _, _, _, _, _, ok, fits, typed, done, impossible⟩

end LSL.Source.Unfold
