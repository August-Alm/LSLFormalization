import Formalization.DemandTree

namespace LSL.Source.OpenScott

variable {decls : List DataDecl} {lib : List Group} {bodies : Library} {limit : Nat}

private theorem mapMore {α β : Type} {first second : α → Option β} {items : List α} {out}
    (stable : ∀ item value, first item = some value → second item = some value)
    (built : items.mapM first = some out) : items.mapM second = some out := by
  induction items generalizing out with
  | nil => exact built
  | cons item rest ih =>
    simp [List.mapM_cons, Option.bind_eq_some_iff] at built
    obtain ⟨_, hit, _, tail, rfl⟩ := built
    simp [stable _ _ hit, ih tail]

private theorem bindMore {α β : Type} {start : Option α} {first second : α → Option β} {out}
    (done : start.bind first = some out) (step : ∀ item, first item = some out → second item = some out) :
    start.bind second = some out := by
  obtain ⟨item, hit, rest⟩ := Option.bind_eq_some_iff.mp done
  exact Option.bind_eq_some_iff.mpr ⟨item, hit, step item rest⟩

theorem compileMore {site fuel depth expr code} (built : compile decls site fuel depth expr = some code)
    (enough : fuel ≤ limit) : compile decls site limit depth expr = some code := by
  induction fuel generalizing depth expr code limit with
  | zero => cases built
  | succ fuel ih =>
    cases limit with
    | zero => omega
    | succ limit =>
      have le : fuel ≤ limit := by omega
      rw [compile.eq_def] at built ⊢
      cases expr with
      | var | ref | recur => exact built
      | lam =>
        simp [Option.bind_eq_some_iff] at built
        obtain ⟨_, hit, rfl⟩ := built
        simp [ih hit le]
      | app | bind =>
        simp [Option.bind_eq_some_iff] at built
        obtain ⟨_, left, _, right, rfl⟩ := built
        simp [ih left le, ih right le]
      | con =>
        refine bindMore built fun decl found => bindMore found fun row selected => bindMore selected fun _ guarded => ?_
        obtain ⟨fields, args, eq⟩ := Option.bind_eq_some_iff.mp guarded
        exact Option.bind_eq_some_iff.mpr ⟨fields, mapMore (fun _ _ hit => ih hit le) args, eq⟩
      | casesOnData =>
        refine bindMore built fun decl found => bindMore found fun _ guarded => ?_
        obtain ⟨handlers, arms, rest⟩ := Option.bind_eq_some_iff.mp guarded
        obtain ⟨scrutinee, test, eq⟩ := Option.bind_eq_some_iff.mp rest
        refine Option.bind_eq_some_iff.mpr ⟨handlers, mapMore ?_ arms,
          Option.bind_eq_some_iff.mpr ⟨scrutinee, ih test le, eq⟩⟩
        intro pair value hit
        obtain ⟨body, comp, same⟩ := Option.bind_eq_some_iff.mp hit
        exact Option.bind_eq_some_iff.mpr ⟨body, ih comp le, same⟩

theorem Compiled.unique {requested first second} (left : Compiled decls lib requested first)
    (right : Compiled decls lib requested second) : first = second := by
  obtain ⟨group, member, expr, fuel, rfl, found, built⟩ := left
  obtain ⟨_, _, _, budget, eq, lookup, other⟩ := right
  obtain ⟨rfl, rfl⟩ := key_injective eq
  cases found.symm.trans lookup
  exact Option.some.inj ((compileMore built (Nat.le_max_left _ budget)).symm.trans
    (compileMore other (Nat.le_max_right fuel _)))

private theorem mapped {α β : Type} {source : List α} {out : List β} {item : α} {go : α → Option β}
    (done : source.mapM go = some out) (mem : item ∈ source) : ∃ value ∈ out, go item = some value := by
  induction source generalizing out with
  | nil => cases mem
  | cons head rest ih =>
    simp [List.mapM_cons, Option.bind_eq_some_iff] at done
    obtain ⟨_, hit, _, more, rfl⟩ := done
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, List.mem_cons_self, hit⟩
    · obtain ⟨_, found, eq⟩ := ih more later
      exact ⟨_, List.mem_cons_of_mem _ found, eq⟩

private theorem lookupPresent {requested body} (mem : (requested, body) ∈ bodies) :
    ∃ code, bodies.lookup requested = some code := by
  induction bodies with
  | nil => cases mem
  | cons pair rest ih =>
    obtain ⟨name, term⟩ := pair
    by_cases eq : requested = name
    · exact ⟨term, by simp [eq]⟩
    · rw [List.lookup_cons, show (requested == name) = false by simp [eq]]
      exact ih (by simpa [eq] using mem)

theorem libraryAvailable (compiled : library decls limit lib = some bodies) : Available decls lib bodies := by
  intro requested body built
  suffices ∃ code, bodies.lookup requested = some code by
    obtain ⟨_, hit⟩ := this
    exact (libraryLookup compiled hit).unique built ▸ hit
  obtain ⟨group, member, expr, _, rfl, found, _⟩ := built
  simp [lookupBody, Option.bind_eq_some_iff] at found
  obtain ⟨block, atGroup, entry, atMember, _⟩ := found
  simp [library, Option.bind_eq_some_iff] at compiled
  obtain ⟨_, groups, rfl⟩ := compiled
  obtain ⟨_, groupMem, entries⟩ := mapped groups (item := (block, group)) (List.mem_zipIdx_iff_getElem?.mpr atGroup)
  change definitions decls limit group block = _ at entries
  unfold definitions at entries
  obtain ⟨_, memberMem, pair⟩ := mapped entries (item := (entry, member)) (List.mem_zipIdx_iff_getElem?.mpr atMember)
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp pair
  cases eq
  exact lookupPresent (List.mem_flatten.mpr ⟨_, groupMem, memberMem⟩)

def Faithful (decls : List DataDecl) (lib : List Group) (bodies : Library) :=
  ∀ requested body, bodies.lookup requested = some body ↔ Compiled decls lib requested body

theorem finiteLibrary (decls : List DataDecl) (lib : List Group) : ∃ bodies, Faithful decls lib bodies := by
  have select (keys : List Nat) : ∃ bodies : Library, ∀ requested body,
      bodies.lookup requested = some body ↔ requested ∈ keys ∧ Compiled decls lib requested body := by
    induction keys with
    | nil => exact ⟨[], by simp⟩
    | cons name rest ih =>
      obtain ⟨entries, valid⟩ := ih
      by_cases found : ∃ code, Compiled decls lib name code
      · obtain ⟨code, built⟩ := found
        refine ⟨(name, code) :: entries, ?_⟩
        intro requested body
        by_cases eq : requested = name
        · subst requested
          simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq, List.mem_cons_self, true_and]
          constructor
          · rintro rfl; exact built
          · exact built.unique
        · rw [List.lookup_cons, show (requested == name) = false by simp [eq]]
          simpa [eq] using valid requested body
      · refine ⟨entries, ?_⟩
        intro requested body
        rw [valid, List.mem_cons]
        exact ⟨fun hit => ⟨.inr hit.1, hit.2⟩, fun hit => ⟨hit.1.resolve_left
          (fun eq => found ⟨body, eq ▸ hit.2⟩), hit.2⟩⟩
  let keys := lib.zipIdx.flatMap fun pair => pair.1.members.zipIdx.map fun item => key pair.2 item.2
  obtain ⟨entries, valid⟩ := select keys
  refine ⟨entries, ?_⟩
  intro requested body
  rw [valid]
  refine ⟨And.right, fun built => ⟨?_, built⟩⟩
  obtain ⟨group, member, expr, _, rfl, found, _⟩ := built
  simp [lookupBody, Option.bind_eq_some_iff] at found
  obtain ⟨block, atGroup, entry, atMember, _⟩ := found
  exact List.mem_flatMap.mpr ⟨(block, group), List.mem_zipIdx_iff_getElem?.mpr atGroup,
    List.mem_map.mpr ⟨(entry, member), List.mem_zipIdx_iff_getElem?.mpr atMember, rfl⟩⟩

variable {main : Expr} {result : Ty} {observed : Value}

theorem complete (admitted : Admits decls lib main result) (done : Evaluates lib main observed) :
    ∃ bodies budget graph queries final expected, Faithful decls lib bodies ∧ prepare decls budget main = some graph ∧
      Session bodies graph queries final ∧ Fresh.Safe final.term final.next ∧
      Scott.encode decls observed = some expected ∧ ReadsBack final.term expected := by
  obtain ⟨entries, valid⟩ := finiteLibrary decls lib
  obtain ⟨_, _, _, _, _, prep, calls, safe, encoded, reads⟩ := completeWith admitted done
    (bodies := entries) (fun name body => (valid name body).mpr)
  exact ⟨entries, _, _, _, _, _, valid, prep, calls, safe, encoded, reads⟩

theorem completeLibrary (admitted : Admits decls lib main result) (done : Evaluates lib main observed)
    (built : library decls limit lib = some bodies) :
    ∃ budget graph queries final expected, prepare decls budget main = some graph ∧
      Session bodies graph queries final ∧ Fresh.Safe final.term final.next ∧
      Scott.encode decls observed = some expected ∧ ReadsBack final.term expected :=
  completeWith admitted done (libraryAvailable built)

end LSL.Source.OpenScott
