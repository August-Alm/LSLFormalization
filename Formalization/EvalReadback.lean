import Formalization.EvalPrefix

namespace LSL.Source.Scott.EvalPrefix

private def extend (state : State) (tail : List Side) : State :=
  {state with mul := state.mul ++ tail}

private theorem stepTail (t : Term) (state : State) (tail : List Side) :
    match step t state with
    | .next next => step t (extend state tail) = .next (extend next tail)
    | .done (point, stacks, tape) => step t (extend state tail) = .done (point, stacks, tape ++ tail)
    | .stuck => True := by
  obtain ⟨pos, stacks, tape⟩ := state
  cases pos with
  | up addr =>
    cases addr with
    | nil => rfl
    | cons edge addr =>
      cases edge <;> first | rfl | skip
      cases tape with
      | nil => trivial
      | cons side rest => cases side <;> rfl
  | down addr =>
    cases node : t.sub addr with
    | none => simp [step, node]
    | some term =>
      cases term with
      | app => simp [step, node, extend]
      | var index => cases bound : binder addr index <;> simp [step, node, bound, extend]
      | lam ann body =>
        cases tape with
        | nil => simp [step, node]
        | cons side rest =>
          cases side with
          | q => simp [step, node, extend]
          | p => cases eq : select stacks (occs body 0 (.body :: addr)) <;> simp [step, node, extend, eq]

private theorem runTail {t : Term} {small large state point stacks tape other}
    (short : run small t state = some (point, stacks, tape)) (tail : List Side)
    (long : run large t (extend state tail) = some other) : other = (point, stacks, tape ++ tail) := by
  induction small generalizing large state with
  | zero => cases short
  | succ small ih =>
    cases large with
    | zero => cases long
    | succ large =>
      have link := stepTail t state tail
      cases move : step t state with
      | stuck => simp [run, move] at short
      | next next =>
        rw [move] at link
        change step t (extend state tail) = .next (extend next tail) at link
        rw [run, move] at short
        rw [run, link] at long
        exact ih short long
      | done out =>
        simp [run, move] at short
        subst out
        rw [move] at link
        change step t (extend state tail) = .done (point, stacks, tape ++ tail) at link
        rw [run, link] at long
        exact (Option.some.inj long).symm

theorem minimal {t : Term} {count stacks tag}
    (answer : Sem t .root Stacks.empty (List.replicate count .q)
      (.root, stacks, List.replicate tag .q ++ [.p])) :
    ∀ num < count, ¬ Defined t .root Stacks.empty (List.replicate num .q) := by
  intro num lt defined
  obtain ⟨⟨point, other, tape⟩, sem⟩ := defined
  obtain ⟨small, short⟩ := sem_root.mp sem
  obtain ⟨large, long⟩ := sem_root.mp answer
  obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le (show num + 1 ≤ count from lt)
  have rep (first second : Nat) : List.replicate (first + second) Side.q =
      List.replicate first .q ++ List.replicate second .q := by
    induction first with
    | zero => simp
    | succ first ih => rw [Nat.succ_add, List.replicate_succ, ih, List.replicate_succ, List.cons_append]
  have split : List.replicate count Side.q = List.replicate num .q ++ List.replicate (extra + 1) .q := by
    rw [eq, Nat.add_assoc, Nat.add_comm 1, rep]
  rw [split] at long
  have result := runTail short (List.replicate (extra + 1) .q) (large := large) long
  have diff := congrArg (fun out : Output => out.2.2.reverse) result
  simp only [List.reverse_append, List.reverse_replicate] at diff
  rw [List.replicate_succ] at diff
  cases diff

private theorem complete {t first last tape hist} (path : PReach t first last)
    (done : pstep t last = .done tape hist) : ∃ fuel, prun fuel t first = some (tape, hist) := by
  induction path with
  | refl => exact ⟨1, by simp [prun, done]⟩
  | head move _ ih =>
    obtain ⟨fuel, eq⟩ := ih done
    exact ⟨fuel + 1, by rw [prun, move]; exact eq⟩

open Environment Environment.Formation

theorem leafOfPass {t count tag occ} (valid : tag < count)
    (forward : Pass t [] (inspect tag (count - (tag + 1)) ⟨[], [], []⟩)
      (answer tag 0 ⟨occ, []⟩ (mark occ ⟨[], [], []⟩))) :
    ReadsBack (share t) (Tm.lams count (Tm.apps (.var (count - 1 - tag)) [])) := by
  obtain ⟨hist, path, _⟩ := forward
  have rep (first second : Nat) : List.replicate first Item.q ++ List.replicate second .q =
      List.replicate (first + second) .q := by
    induction first with
    | zero => simp
    | succ first ih => rw [Nat.succ_add, List.replicate_succ, List.cons_append, ih, List.replicate_succ]
  have input : inspect tag (count - (tag + 1)) ⟨[], [], []⟩ = ask count ⟨[], [], []⟩ := by
    simp only [inspect, ask, List.append_nil, rep]
    rw [show tag + (1 + (count - (tag + 1))) = count by omega]
  rw [input] at path
  obtain ⟨fuel, done⟩ := complete (reach_share path) (tape := List.replicate tag .q ++ [.p ⟨occ, []⟩])
    (hist := hist) rfl
  have run := run_share_of_prun t Stacks.empty done
  have sem : Sem (share t) .root Stacks.empty (List.replicate count .q)
      (.root, stacksOf (share t) Stacks.empty hist, List.replicate tag .q ++ [.p]) := by
    apply sem_root.mpr
    refine ⟨fuel, ?_⟩
    simpa [atPos, ask, PState.abs, stacksOf, Item.side, List.map_replicate] using run
  exact Reads.node (n := count) (l := tag) (V := []) (m := 0) (args := []) sem (minimal sem)
    (parse_addr (V := []) (l := tag) (m := 0) rfl) (by simp [resolve, valid]) rfl (by simp)

theorem leaf {t count tag} (valid : tag < count) (routes : Observes t [] count tag 0) :
    ReadsBack (share t) (Tm.lams count (Tm.apps (.var (count - 1 - tag)) [])) := by
  obtain ⟨occ, _, paths⟩ := routes
  exact leafOfPass valid (paths ⟨[], [], []⟩ rfl).1

theorem readback {decls library main fuel family tag budget term}
    (covered : Covered library fuel (.delay none main []))
    (done : force library fuel (.delay none main []) = some (.con family tag []))
    (built : compile decls library budget none main = some term) :
    ∃ expected, encode decls (.con family tag []) = some expected ∧ ReadsBack (share term) expected := by
  obtain ⟨decl, types, lookup, layout, len, routes⟩ := forceResult (t := term) (root := [])
    covered done built rfl (by intro index thunk hit; simp at hit)
  refine ⟨_, ?_, leaf (List.getElem?_eq_some_iff.mp layout).choose routes⟩
  have empty : types = [] := List.eq_nil_of_length_eq_zero len
  simp [encode, lookup, layout, empty, guard]

theorem correct {decls library main result fuel family tag}
    (covered : Covered library fuel (.delay none main []))
    (done : force library fuel (.delay none main []) = some (.con family tag [])) :
    Correct decls library main result := by
  have evaluation : Evaluates library main (.con family tag []) := by
    refine ⟨fuel, ?_⟩
    cases fuel with
    | zero => cases done
    | succ fuel => rw [evaluate, observe, done]; rfl
  intro _ value evaluated budget term built
  rw [evaluates_unique evaluated evaluation]
  exact readback covered done built

inductive EnumTerm : Expr → Prop where
  | var (index) : EnumTerm (.var index)
  | con (family params tag) : EnumTerm (.con family params tag [])
  | bind {ann value body} : EnumTerm value → EnumTerm body → EnumTerm (.bind ann value body)
  | app {ann value body} : EnumTerm value → EnumTerm body → EnumTerm (.app (.lam ann body) value)
  | cases {test ann branches family} : EnumTerm test → (∀ branch ∈ branches, EnumTerm branch) →
      EnumTerm (.casesOnData test ann branches family)

inductive EnumThunk : Thunk → Prop where
  | delay {group expr env} : EnumTerm expr → (∀ thunk ∈ env, EnumThunk thunk) →
      EnumThunk (.delay group expr env)

theorem EnumThunk.covered {library fuel thunk family tag fields} (ok : EnumThunk thunk)
    (done : force library fuel thunk = some (.con family tag fields)) :
    fields = [] ∧ Covered library fuel thunk := by
  induction fuel generalizing thunk family tag fields with
  | zero => cases done
  | succ fuel ih =>
    obtain ⟨syntaxOK, envOK⟩ := ok
    rename_i group expr env
    have extend {value body} (arg : EnumTerm value) (inner : EnumTerm body) :
        EnumThunk (.delay group body (.delay group value env :: env)) := by
      refine .delay inner ?_
      intro thunk mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact .delay arg envOK
      · exact envOK _ rest
    rw [force.eq_def] at done
    rw [Covered.eq_def]
    cases syntaxOK with
    | con => simp at done; obtain ⟨rfl, rfl, rfl⟩ := done; exact ⟨rfl, trivial⟩
    | var index =>
      cases lookup : env[index]? with
      | none => simp [lookup] at done
      | some value =>
        simp [lookup] at done
        obtain ⟨empty, path⟩ := ih (envOK value (List.mem_of_getElem? lookup)) done
        exact ⟨empty, value, lookup, path⟩
    | bind arg inner => exact ih (extend arg inner) done
    | app arg inner =>
      cases fuel with
      | zero => cases done
      | succ fuel => exact ih (extend arg inner) done
    | @cases test ann branches actual selector arms =>
      cases tested : force library fuel (.delay group test env) with
      | none => simp [tested] at done
      | some head =>
        cases head with
        | fn => simp [tested] at done
        | con found selected args =>
          obtain ⟨rfl, path⟩ := ih (.delay selector envOK) tested
          by_cases eq : found = actual
          · subst found
            cases picked : branches[selected]? with
            | none => simp [tested, picked, guard] at done
            | some body =>
              simp [tested, picked, guard] at done
              obtain ⟨empty, branch⟩ := ih (.delay (arms body (List.mem_of_getElem? picked)) envOK) done
              exact ⟨empty, path, selected, body, tested, picked, branch⟩
          · simp [tested, guard, eq] at done
            cases done

theorem enumCorrect {decls library main result} (syntaxOK : EnumTerm main) :
    Correct decls library main result := by
  intro admitted value evaluated budget term built
  obtain ⟨fuel, observed⟩ := evaluated
  cases fuel with
  | zero => cases observed
  | succ fuel =>
    have evaluated : Evaluates library main value := ⟨fuel + 1, observed⟩
    rw [evaluate, observe] at observed
    cases done : force library (fuel + 1) (.delay none main []) with
    | none => simp [done] at observed
    | some head =>
      cases head with
      | fn => simp [done] at observed
      | con family tag fields =>
        obtain ⟨rfl, covered⟩ := EnumThunk.covered (.delay syntaxOK (by simp)) done
        exact correct covered done admitted value evaluated budget term built

namespace Repeated

open _root_.LSL.Source.Scott.Examples

def program (flag : Bool) := Expr.bind (.data 0 []) (bit flag)
  (.casesOnData (.var 0) (.data 0 []) [.var 0, .var 0] 0)

theorem admitted (flag) : Admits decls [] (program flag) (.data 0 []) := by
  have fits : Fits table [] (.data 0 []) (.data 0) := .data rfl rfl .nil
  refine ⟨table, .data 0, layouts_ok, fits, .bind fits ?_ ?_⟩
  · cases flag <;> exact .con rfl rfl .nil rfl .nil
  · exact .cases (slot := 0) (.var (zone := .glob) rfl (by decide)) rfl rfl fits
      (.cons (.var (zone := .glob) rfl (by decide)) (.cons (.var (zone := .glob) rfl (by decide)) .nil))

theorem verified (flag : Bool) : Correct decls [] (program flag) (.data 0 []) := by
  apply enumCorrect
  refine .bind ?_ (.cases (.var 0) ?_)
  · cases flag <;> exact .con _ _ _
  · intro branch mem
    simp at mem
    subst branch
    exact .var 0

end Repeated
end LSL.Source.Scott.EvalPrefix
