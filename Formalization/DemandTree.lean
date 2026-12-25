import Formalization.Demand

namespace LSL.Source.OpenScott

variable {bodies : Library} {cost fuel : Nat} {term guide : Term} {graph final : Graph}
  {state : PState} {tail : List Side} {out : Stacks} {response : List Side}

private theorem noPort {pos stacks items key exp mul}
    (long : run fuel term ⟨pos, stacks, items ++ tail⟩ = some (.root, out, response))
    (free : step term ⟨pos, stacks, items⟩ = .done (.free key, exp, mul)) : False := by
  cases fuel with
  | zero => cases long
  | succ =>
    cases pos with
    | up addr => cases addr with
      | nil => cases free
      | cons dir => cases dir <;> simp [step] at free <;> split at free <;> cases free
    | down addr =>
      cases hit : term.sub addr with
      | none => simp [step, hit] at free
      | some node =>
        cases node with
        | app => simp [step, hit] at free
        | lam => simp only [step, hit] at free; repeat' first | split at free | cases free
        | var index => cases bound : binder addr index <;> simp [step, hit, bound, run] at free long

private theorem minimal (gap : Gap bodies 0 graph.term guide cost) (safe : Fresh.Safe graph.term graph.next)
    (sync : Synced graph.term guide state) (ordered : ∀ last, PReach guide state last → pstep guide last ≠ .parted)
    {num stop} (path : qiter guide num state.forget = some stop) (starved : Starved guide stop)
    (long : run fuel graph.term ⟨state.pos, stacksOf graph.term Stacks.empty state.hist, state.tape.map Item.side ++ tail⟩ =
      some (.root, out, response)) (limit : Nat) : run limit graph.term (state.abs graph.term Stacks.empty) = none := by
  induction num generalizing state fuel limit with
  | zero =>
    cases path
    obtain ⟨pos, tape, log, hist⟩ := state
    change Starved guide ⟨pos, tape, log⟩ at starved
    cases starved with
    | fn => apply not_out_of_stuck; rfl
    | @lam addr _ _ _ seen =>
      obtain ⟨_, hit⟩ := sync.1
      obtain ⟨_, rel, _⟩ := inspect gap hit seen
      cases rel with
      | lam => exact not_out_of_stuck (step_lam_nil hit _) _
      | @need _ index _ _ _ _ le =>
        cases bound : binder addr index with
        | inr => exact False.elim (Nat.not_lt.mpr le (Blocked.localIndex bound))
        | inl => exact False.elim (noPort long (Blocked.dispatch (library := portsOnly) hit bound).1)
  | succ num ih =>
    have same := pstep_forget guide state
    rw [qiter] at path
    cases move : pstep guide state with
    | parted => exact False.elim (ordered _ .refl move)
    | done | stuck => rw [move] at same; cases eq : qstep guide state.forget <;> simp [eq, Matches] at same path
    | next next =>
      rw [move] at same
      cases eq : qstep guide state.forget <;> simp [eq, Matches] at same path
      rw [← same] at path
      rcases simulate gap sync move with ⟨_, _, _, free, _⟩ | ⟨actual, valid⟩
      · exact False.elim (noPort long free)
      have tok := follows safe.1 safe.apart Stacks.empty state
      rw [actual] at tok
      change step _ _ = .next _ at tok
      cases limit with
      | zero => rfl
      | succ limit =>
        cases fuel with
        | zero => cases long
        | succ fuel =>
          rw [run, tok]
          rw [run, Blocked.extendNext tok tail] at long
          exact ih valid (fun _ reach => ordered _ (.head move reach)) path long limit

structure Query where
  input : Stacks
  request : List Side
  output : Stacks
  answer : List Side

inductive Session (bodies : Library) : Graph → List Query → Graph → Prop where
  | nil {graph : Graph} : Session bodies graph [] graph
  | cons {graph mid final : Graph} {query : Query} {rest : List Query} {links fuel : Nat} :
      drive bodies links fuel graph ⟨.down [], query.input, query.request⟩ = some (mid, query.output, query.answer) →
      Session bodies mid rest final → Session bodies graph (query :: rest) final

variable {queries : List Query} {hist : List Addr} {anc : List Frame} {request : List Side} {value : Tm}

theorem Session.append {more last} (first : Session bodies graph queries final) (second : Session bodies final more last) :
    Session bodies graph (queries ++ more) last := by
  induction first with
  | nil => exact second
  | cons done _ ih => exact .cons done (ih second)

private theorem keep (more : Blocked.Extension term guide) {input} (reads : Reads term anc input request value) :
    Reads guide anc input request value := by
  induction more with
  | refl => exact reads
  | more plug _ ih => exact ih (Blocked.readback plug reads)

private theorem saved (known : Known term guide hist) (more : Blocked.Extension term graph.term) :
    Known graph.term guide hist ∧ stacksOf graph.term Stacks.empty hist = stacksOf term Stacks.empty hist := by
  generalize graph.term = last at *
  induction more with
  | refl => exact ⟨known, rfl⟩
  | more plug _ ih =>
    obtain ⟨mid, same⟩ := known.plug plug
    obtain ⟨last, eq⟩ := ih mid
    exact ⟨last, eq.trans same⟩

private def Ready (bodies : Library) (guide : Term) (graph : Graph) :=
  Fresh.Safe graph.term graph.next ∧ ∃ cost, Gap bodies 0 graph.term guide cost

private def Visit (bodies : Library) (guide : Term) (anc : List Frame) (hist : List Addr)
    (request : List Side) (value : Tm) := ∀ graph : Graph, Ready bodies guide graph → Known graph.term guide hist →
      ∃ queries final, Session bodies graph queries final ∧ Ready bodies guide final ∧ Blocked.Extension graph.term final.term ∧
        Reads final.term anc (stacksOf graph.term Stacks.empty hist) request value

private theorem siblings {args : List Tm} {ask : Nat → List Side}
    (children : ∀ index item, args[index]? = some item → Visit bodies guide anc hist (ask index) item)
    (ready : Ready bodies guide graph) (known : Known graph.term guide hist) :
    ∃ queries final, Session bodies graph queries final ∧ Ready bodies guide final ∧ Blocked.Extension graph.term final.term ∧
      ∀ index item, args[index]? = some item → Reads final.term anc (stacksOf graph.term Stacks.empty hist) (ask index) item := by
  induction args generalizing graph ask with
  | nil => exact ⟨[], graph, .nil, ready, .refl, by simp⟩
  | cons head rest ih =>
    obtain ⟨_, mid, first, valid, more, child⟩ := children 0 head rfl graph ready known
    obtain ⟨nextKnown, eq⟩ := saved (graph := mid) known more
    obtain ⟨_, last, later, ok, linked, others⟩ := ih (ask := fun idx => ask (idx + 1))
      (fun idx => children (idx + 1)) valid nextKnown
    have trans {first second third} (left : Blocked.Extension first second) (right : Blocked.Extension second third) :
        Blocked.Extension first third := by
      induction left with | refl => exact right | more plug _ next => exact .more plug (next right)
    refine ⟨_, last, first.append later, ok, trans more linked, ?_⟩
    intro index item hit
    cases index with
    | zero => cases hit; exact keep linked child
    | succ idx => rw [← eq]; exact others idx item hit

private theorem preserveProbe {input : Stacks} {count : Nat}
    (more : Blocked.Extension term guide)
    (answer : run fuel term ⟨.down [], input, request ++ List.replicate count .q⟩ = some (.root, out, response))
    (short : ∀ num, num < count → ¬ Defined term .root input (request ++ List.replicate num .q)) :
    Sem guide .root input (request ++ List.replicate count .q) (.root, out, response) ∧
    ∀ num, num < count → ¬ Defined guide .root input (request ++ List.replicate num .q) := by
  induction more with
  | refl => exact ⟨sem_root.mpr ⟨_, answer⟩, short⟩
  | @more first middle _ plug _ ih =>
    have equal (num : Nat) (le : num ≤ count) (limit : Nat) :
        run limit middle ⟨.down [], input, request ++ List.replicate num .q⟩ =
        run limit first ⟨.down [], input, request ++ List.replicate num .q⟩ := by
      have join (left right : Nat) : List.replicate left Side.q ++ List.replicate right Side.q =
          List.replicate (left + right) Side.q := by
        induction left with
        | zero => simp
        | succ left next => simp [Nat.succ_add, List.replicate_succ, next]
      have hit : run fuel first ⟨.down [], input, (request ++ List.replicate num .q) ++ List.replicate (count - num) .q⟩ =
          some (.root, out, response) := by rw [List.append_assoc, join, Nat.add_sub_of_le le]; exact answer
      exact Blocked.prefixRun plug hit limit
    apply ih ((equal count (Nat.le_refl _) fuel).trans answer)
    rintro num lt ⟨result, sem⟩
    obtain ⟨limit, hit⟩ := sem_root.mp sem
    exact short num lt ⟨result, sem_root.mpr ⟨_, (equal num (Nat.le_of_lt lt) limit).symm.trans hit⟩⟩

private theorem visit {tape : List Item} (ordered : OrderedReturns guide)
    (tree : QueryReads false guide anc tape value) : ∀ history, OutputPoint guide tape history →
      Visit bodies guide anc history (tape.map Item.side) value := by
  induction tree with
  | @node ancestors input base count offset arity index ticket args answer earlier clean resolve _ size _ children =>
    intro history point graph ready known
    obtain ⟨safe, cost, gap⟩ := ready
    obtain ⟨fuel, evaluated⟩ := answer
    obtain ⟨last, result, reach, finished, trace⟩ := prun_of_qeval fuel
      ⟨.down [], input ++ List.replicate count .q, [], history⟩ _ (ordered _ _ point count) evaluated
    obtain ⟨mid, done, nextKnown, remaining, _, nextGap⟩ := driveGuide
      (state := ⟨.down [], input ++ List.replicate count .q, [], history⟩) gap safe ⟨⟨_, rfl⟩, known⟩ trace (Nat.le_refl cost)
    obtain ⟨valid, more, replay⟩ := driven safe done
    obtain ⟨old, same⟩ := saved (graph := mid) known more
    rw [abs_start] at done replay
    have shape : (base ++ List.replicate offset Item.q ++ Item.p ticket :: List.replicate arity Item.q).map Item.side =
        base.map Item.side ++ List.replicate offset .q ++ .p :: List.replicate arity .q := by simp [Item.side]
    rw [shape] at done replay
    have kids : ∀ idx item, args[idx]? = some item → Visit bodies guide (⟨input.map Item.side, count⟩ :: ancestors)
        result (childAddr (base.map Item.side) offset idx) item := by
      intro idx item hit
      have lt := (List.getElem?_eq_some_iff.mp hit).choose
      have child := children idx item hit result (.arg point reach finished (by omega))
      rwa [childTape_sides] at child
    obtain ⟨queries, final, calls, readyFinal, linked, reads⟩ := siblings kids ⟨valid, remaining, nextGap⟩ nextKnown
    have trans {first second third} (left : Blocked.Extension first second) (right : Blocked.Extension second third) :
        Blocked.Extension first third := by
      induction left with | refl => exact right | more plug _ next => exact .more plug (next right)
    refine ⟨⟨stacksOf graph.term Stacks.empty history, input.map Item.side ++ List.replicate count .q,
      stacksOf mid.term Stacks.empty result, base.map Item.side ++ List.replicate offset .q ++ .p :: List.replicate arity .q⟩ :: queries,
      final, .cons done calls, readyFinal, trans more linked, ?_⟩
    have shorter : ∀ num, num < count → ¬ Defined mid.term .root (stacksOf graph.term Stacks.empty history)
        (input.map Item.side ++ List.replicate num .q) := by
      rintro num lt ⟨out, sem⟩
      obtain ⟨limit, hit⟩ := sem_root.mp sem
      obtain ⟨steps, stop, path, starved⟩ := earlier num lt
      have split : List.replicate count Side.q = List.replicate num Side.q ++ List.replicate (count - num) Side.q := by
        have join (left right : Nat) : List.replicate left Side.q ++ List.replicate right Side.q =
            List.replicate (left + right) Side.q := by
          induction left with
          | zero => simp
          | succ left ih => simp [Nat.succ_add, List.replicate_succ, ih]
        rw [join, Nat.add_sub_of_le (by omega)]
      have stuck := minimal (state := ⟨.down [], input ++ List.replicate num .q, [], history⟩)
        nextGap valid ⟨⟨_, rfl⟩, old⟩ (ordered _ _ point num) path starved (fuel := fuel)
        (tail := List.replicate (count - num) Side.q) (out := stacksOf mid.term Stacks.empty result)
        (response := base.map Item.side ++ List.replicate offset .q ++ .p :: List.replicate arity .q)
        (by rw [split] at replay; simpa [same, Item.side] using replay) limit
      rw [abs_start, same, hit] at stuck; cases stuck
    obtain ⟨answerFinal, shortFinal⟩ := preserveProbe linked replay shorter
    exact .node answerFinal shortFinal (parse_addr clean) resolve size reads

variable {decls : List DataDecl} {lib : List Group} {main : Expr} {result : Ty} {observed : Value}

def Available (decls : List DataDecl) (lib : List Group) (bodies : Library) :=
  ∀ requested body, Compiled decls lib requested body → bodies.lookup requested = some body

theorem Layers.gap {depth env} (layers : Layers decls lib depth env) (available : Available decls lib bodies) :
    ∀ (raw : Term) (cut : Nat), ∃ cost, Gap bodies cut raw (place env 0 cut raw) cost := by
  induction layers with
  | zero =>
    intro raw cut
    induction raw generalizing cut with
    | var index path =>
      rw [place]; split
      · exact ⟨_, .bound (by assumption)⟩
      · simp only [portsOnly, shift, Nat.not_lt_zero, ↓reduceIte, Nat.add_zero]; exact ⟨_, .frontier (by omega)⟩
    | lam _ _ child => obtain ⟨_, rel⟩ := child (cut + 1); exact ⟨_, .lam rel⟩
    | app _ _ fn arg => obtain ⟨_, left⟩ := fn cut; obtain ⟨_, right⟩ := arg cut; exact ⟨_, .app left right⟩
  | @more _ prev next _ entries ih =>
    intro raw cut
    induction raw generalizing cut with
    | var index path =>
      rw [place]; split
      · exact ⟨_, .bound (by assumption)⟩
      · rcases entries (index - cut) with same | ⟨code, built, same⟩
        · simp only [same, portsOnly, shift, Nat.not_lt_zero, ↓reduceIte, Nat.add_zero]; exact ⟨_, .frontier (by omega)⟩
        · obtain ⟨_, rel⟩ := ih (shift cut 0 code) cut
          have eq := placeShift (env := prev) (outer := cut) (depth := 0) (code := code)
          rw [Nat.zero_add] at eq
          rw [same, Nat.add_zero, shiftPlace, ← eq]
          exact ⟨_, .need (by omega) (available _ _ built) rel⟩
    | lam _ _ child => obtain ⟨_, rel⟩ := child (cut + 1); exact ⟨_, .lam rel⟩
    | app _ _ fn arg => obtain ⟨_, left⟩ := fn cut; obtain ⟨_, right⟩ := arg cut; exact ⟨_, .app left right⟩

theorem completeWith (admitted : Admits decls lib main result) (done : Evaluates lib main observed)
    (available : Available decls lib bodies) :
    ∃ budget graph queries final expected, prepare decls budget main = some graph ∧
      Session bodies graph queries final ∧ Fresh.Safe final.term final.next ∧
      Scott.encode decls observed = some expected ∧ ReadsBack final.term expected := by
  obtain ⟨_, term, expansion, beta⟩ := adequate admitted done
  have ordered := (ordered_share_iff _).mp (expansion.ordered admitted)
  obtain ⟨reduct, steps, encoded⟩ := beta term rfl
  have tree := qreads_steps steps (Scott.tree_queries (Scott.encode_tree observed _ encoded))
  obtain ⟨budget, raw, env, built, layers, rfl⟩ := expansion
  obtain ⟨_, gap⟩ := layers.gap available raw 0
  let start : Graph := ⟨(Fresh.start raw 0).1, (Fresh.start raw 0).2⟩
  have prep : prepare decls budget main = some start := by simp [prepare, built, start]
  obtain ⟨queries, final, calls, valid, _, reads⟩ := visit (bodies := bodies) ordered tree [] .root start
    ⟨prepared prep, _, gap.shape (Scott.Recursive.shareErase raw).symm⟩ (by simp [Known])
  exact ⟨budget, start, queries, final, _, prep, calls, valid.1, encoded, reads⟩

end LSL.Source.OpenScott
