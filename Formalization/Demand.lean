import Formalization.OpenAdequacy

namespace LSL.Source.OpenScott

inductive Gap (bodies : Library) : Nat → Term → Term → Nat → Prop where
  | bound {depth index path tags} : index < depth → Gap bodies depth (.var index path) (.var index tags) 0
  | frontier {depth index term tags} : depth ≤ index → Gap bodies depth term (.var index tags) 0
  | need {depth index path body guide cost} : depth ≤ index → bodies.lookup (index - depth) = some body →
      Gap bodies depth (shift depth 0 body) guide cost → Gap bodies depth (.var index path) guide (cost + 1)
  | lam {depth ann other child guide cost} : Gap bodies (depth + 1) child guide cost →
      Gap bodies depth (.lam ann child) (.lam other guide) cost
  | app {depth fn arg left right low high} : Gap bodies depth fn left low → Gap bodies depth arg right high →
      Gap bodies depth (.app fn arg) (.app left right) (low + high)

variable {bodies : Library} {depth cost : Nat} {term guide body : Term}

theorem Gap.shape (gap : Gap bodies depth term guide cost) {other : Term} (eq : erase term = erase other) :
    Gap bodies depth other guide cost := by
  induction gap generalizing other with
  | bound lt => cases other <;> simp [erase] at eq; subst_vars; exact .bound lt
  | frontier le => exact .frontier le
  | need le found rest => cases other <;> simp [erase] at eq; subst_vars; exact .need le found rest
  | lam _ ih => cases other <;> simp [erase] at eq; exact .lam (ih eq)
  | app _ _ left right => cases other <;> simp [erase] at eq; exact .app (left eq.1) (right eq.2)

def insertKey (requested : Nat) (body : Term) := Blocked.link (Blocked.supply (fun _ => body) requested)

theorem Gap.advance (gap : Gap bodies depth term guide cost) {requested : Nat}
    (found : bodies.lookup requested = some body) :
    ∃ next ≤ cost, Gap bodies depth (insertKey requested body depth term) guide next := by
  induction gap with
  | bound lt => exact ⟨0, Nat.le_refl _, by rw [insertKey, Blocked.link, ite_eq_left lt]; exact .bound lt⟩
  | frontier le => exact ⟨0, Nat.le_refl _, .frontier le⟩
  | @need depth index path code guide cost le hit rest =>
    rw [insertKey, Blocked.link, ite_eq_right (Nat.not_lt.mpr le), Blocked.supply]
    split
    · rename_i same; rw [same, found] at hit; cases hit; exact ⟨cost, by omega, rest⟩
    · simp only [shift, Nat.not_lt_zero, ↓reduceIte, Nat.sub_add_cancel le]
      exact ⟨_, Nat.le_refl _, .need le hit rest⟩
  | lam _ ih =>
    obtain ⟨next, le, rel⟩ := ih
    exact ⟨next, le, .lam rel⟩
  | app _ _ left right =>
    obtain ⟨low, lo, first⟩ := left
    obtain ⟨high, hi, second⟩ := right
    exact ⟨_, Nat.add_le_add lo hi, .app first second⟩

def Active (guide : Term) (addr : Addr) :=
  ∃ node, guide.sub addr = some node ∧ ∀ index path, node = .var index path → index < Blocked.level addr

private theorem gapAt {addr node goal} (gap : Gap bodies (Blocked.level addr) node goal cost)
    (live : ∀ index path, goal = Term.var index path → index < Blocked.level addr)
    {index path requested} (eq : node = .var index path) (free : binder addr index = .inl requested) :
    ∃ code, bodies.lookup requested = some code ∧ ∃ next < cost,
      Gap bodies (Blocked.level addr) (insertKey requested code (Blocked.level addr) node) goal next := by
  subst node
  have size := Blocked.freeIndex free
  cases gap with
  | bound => omega
  | frontier le => exact False.elim (Nat.not_lt.mpr le (live _ _ rfl))
  | need le found rest =>
    have same : index - Blocked.level addr = requested := by omega
    rw [same] at found
    refine ⟨_, found, _, Nat.lt_succ_self _, ?_⟩
    simp [insertKey, Blocked.link, Nat.not_lt.mpr le, same, Blocked.supply, rest]

variable {addr : Addr} {node goal : Term}

theorem inspect (gap : Gap bodies 0 term guide cost) (actual : term.sub addr = some node)
    (expected : guide.sub addr = some goal) :
    ∃ localCost, Gap bodies (Blocked.level addr) node goal localCost ∧
      ∀ requested code, bodies.lookup requested = some code → ∀ next, next < localCost →
        Gap bodies (Blocked.level addr) (insertKey requested code (Blocked.level addr) node) goal next →
        ∃ smaller < cost, Gap bodies 0 (insertKey requested code 0 term) guide smaller := by
  induction addr generalizing node goal with
  | nil => cases actual; cases expected; exact ⟨_, gap, fun _ _ _ _ lt rel => ⟨_, lt, rel⟩⟩
  | cons dir rest ih =>
    rw [sub_cons] at actual expected
    obtain ⟨_, hit, child⟩ := Option.bind_eq_some_iff.mp actual
    obtain ⟨_, seen, sub⟩ := Option.bind_eq_some_iff.mp expected
    obtain ⟨_, rel, rebuild⟩ := ih hit seen
    cases rel with
    | bound | need => cases dir <;> cases child
    | frontier => cases dir <;> cases sub
    | lam inner =>
      cases dir <;> cases child <;> cases sub
      exact ⟨_, inner, fun key code found num lt small => rebuild key code found num lt (.lam small)⟩
    | app left right =>
      cases dir with
      | body => cases child
      | fn =>
        cases child; cases sub
        refine ⟨_, left, ?_⟩
        intro key code found num lt small
        obtain ⟨_, le, other⟩ := right.advance found
        exact rebuild key code found _ (Nat.add_lt_add_of_lt_of_le lt le) (.app small other)
      | arg =>
        cases child; cases sub
        refine ⟨_, right, ?_⟩
        intro key code found num lt small
        obtain ⟨_, le, other⟩ := left.advance found
        exact rebuild key code found _ (Nat.add_lt_add_of_le_of_lt le lt) (.app other small)

def Progress (bodies : Library) (term guide : Term) (cost requested : Nat) :=
  ∃ code, bodies.lookup requested = some code ∧ ∃ smaller < cost,
    Gap bodies 0 (insertKey requested code 0 term) guide smaller

theorem Gap.progress (gap : Gap bodies 0 term guide cost) (active : Active guide addr)
    {index path requested} (hit : term.sub addr = some (.var index path)) (free : binder addr index = .inl requested) :
    Progress bodies term guide cost requested := by
  obtain ⟨_, seen, live⟩ := active
  obtain ⟨_, rel, rebuild⟩ := inspect gap hit seen
  obtain ⟨code, found, _, lt, smaller⟩ := gapAt rel live rfl free
  exact ⟨code, found, rebuild _ _ found _ lt smaller⟩

def Known (term guide : Term) (hist : List Addr) :=
  ∀ occ ∈ hist, ∃ root, binderOf term occ = some root ∧ binderOf guide occ = some root

def Present (term : Term) : Pos → Prop
  | .down site | .up site => ∃ child, term.sub site = some child

variable {hist : List Addr} {other : Term} {state next : PState}

theorem Known.pop (known : Known term guide hist) (root : Addr) :
    popNewest term root hist = popNewest guide root hist := by
  induction hist with
  | nil => rfl
  | cons occ rest ih =>
    obtain ⟨_, left, right⟩ := known occ List.mem_cons_self
    rw [popNewest, popNewest, left, right, ih (fun item mem => known item (List.mem_cons_of_mem _ mem))]

private theorem recorded {occ root} (hit : binderOf term occ = some root) :
    ∃ index path, term.sub occ = some (.var index path) ∧ binder occ index = .inr root := by
  unfold binderOf at hit
  split at hit <;> try cases hit
  rename_i index path node
  split at hit <;> cases hit
  exact ⟨_, _, node, by assumption⟩

theorem Known.plug (known : Known term guide hist) (plug : Blocked.Plug 0 term other) :
    Known other guide hist ∧ stacksOf other Stacks.empty hist = stacksOf term Stacks.empty hist := by
  induction hist with
  | nil => exact ⟨by simp [Known], rfl⟩
  | cons occ rest ih =>
    obtain ⟨root, left, right⟩ := known occ List.mem_cons_self
    obtain ⟨index, path, hit, bound⟩ := recorded left
    obtain ⟨_, found, rel⟩ := plug.atNode hit
    obtain ⟨tail, same⟩ := ih (fun item mem => known item (List.mem_cons_of_mem _ mem))
    cases rel with
    | port le => exact False.elim (Nat.not_lt.mpr le (Blocked.localIndex bound))
    | var =>
      refine ⟨?_, by simp [stacksOf, same, pathAt, found, hit]⟩
      intro item mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨_, by simp [binderOf, found, bound], right⟩
      · exact tail item later

private theorem above {dir rest} (hit : term.sub (dir :: rest) = some node) :
    (∃ parent, term.sub rest = some parent) ∧
    (dir = .fn ∨ dir = .arg → ∃ fn arg, term.sub rest = some (.app fn arg)) := by
  rw [sub_cons] at hit
  obtain ⟨parent, found, child⟩ := Option.bind_eq_some_iff.mp hit
  refine ⟨⟨_, found⟩, ?_⟩
  rintro (rfl | rfl) <;> cases parent <;> cases child <;> exact ⟨_, _, found⟩

def Synced (term guide : Term) (state : PState) := Present term state.pos ∧ Known term guide state.hist

theorem Synced.plug (sync : Synced term guide state) (plug : Blocked.Plug 0 term other) :
    Synced other guide state ∧ state.abs other Stacks.empty = state.abs term Stacks.empty := by
  obtain ⟨known, eq⟩ := sync.2.plug plug
  refine ⟨⟨?_, known⟩, by simp [PState.abs, eq]⟩
  have present := sync.1
  cases pos : state.pos <;> rw [pos] at present <;> obtain ⟨_, hit⟩ := present <;>
    obtain ⟨_, found, _⟩ := plug.atNode hit <;> exact ⟨_, found⟩

def Demand (bodies : Library) (term guide : Term) (cost : Nat) (state : PState) :=
  ∃ requested exp mul, step term (state.abs term Stacks.empty) = .done (.free requested, exp, mul) ∧
    Progress bodies term guide cost requested

theorem simulate (gap : Gap bodies 0 term guide cost) (sync : Synced term guide state)
    (move : pstep guide state = .next next) :
    Demand bodies term guide cost state ∨ (pstep term state = .next next ∧ Synced term guide next) := by
  obtain ⟨pos, tape, log, hist⟩ := state
  obtain ⟨present, known⟩ := sync
  change Present term pos at present
  change Known term guide hist at known
  cases pos with
  | up addr =>
    right
    cases addr with
    | nil => cases move
    | cons dir rest =>
      obtain ⟨_, hit⟩ := present
      obtain ⟨parent, app⟩ := above hit
      cases dir with
      | body => cases move; exact ⟨rfl, parent, known⟩
      | fn =>
        obtain ⟨_, _, found⟩ := app (.inl rfl)
        cases tape with
        | nil => cases move
        | cons item tail =>
          cases item with
          | q => cases move; exact ⟨rfl, parent, known⟩
          | p => cases move; exact ⟨rfl, ⟨_, by rw [sub_cons, found]; rfl⟩, known⟩
      | arg =>
        obtain ⟨_, _, found⟩ := app (.inr rfl)
        cases log with
        | nil => cases move
        | cons => cases move; exact ⟨rfl, ⟨_, by rw [sub_cons, found]; rfl⟩, known⟩
  | down addr =>
    obtain ⟨_, hit⟩ := present
    cases seen : guide.sub addr with
    | none => simp [pstep, seen] at move
    | some goal =>
      have live : ∀ index path, goal = Term.var index path → index < Blocked.level addr := by
        rintro index path rfl
        cases bound : binder addr index with
        | inl => simp [pstep, seen, bound] at move
        | inr => exact Blocked.localIndex bound
      obtain ⟨_, rel, _⟩ := inspect gap hit seen
      cases rel with
      | frontier le => exact False.elim (Nat.not_lt.mpr le (live _ _ rfl))
      | @need _ index path _ _ _ le =>
        cases bound : binder addr index with
        | inr => exact False.elim (Nat.not_lt.mpr le (Blocked.localIndex bound))
        | inl requested =>
          exact .inl ⟨_, _, _, (Blocked.dispatch (library := portsOnly) hit bound).1,
            gap.progress ⟨_, seen, live⟩ hit bound⟩
      | @bound _ index path tags lt =>
        cases bound : binder addr index with
        | inl => simp [pstep, seen, bound] at move
        | inr root =>
          simp [pstep, seen, bound] at move; subst next
          have found : binderOf term addr = some root := by simp [binderOf, hit, bound]
          obtain ⟨_, _, lam, _⟩ := binderOf_mem found
          refine .inr ⟨by simp [pstep, hit, bound], ⟨_, lam⟩, ?_⟩
          intro occ mem
          rcases List.mem_cons.mp mem with rfl | tail
          · exact ⟨_, found, by simp [binderOf, seen, bound]⟩
          · exact known occ tail
      | app =>
        simp [pstep, seen] at move; subst next
        exact .inr ⟨by simp [pstep, hit], ⟨_, by rw [sub_cons, hit]; rfl⟩, known⟩
      | lam =>
        cases tape with
        | nil => simp [pstep, seen] at move
        | cons item tail =>
          cases item with
          | q =>
            simp [pstep, seen] at move; subst next
            exact .inr ⟨by simp [pstep, hit], ⟨_, by rw [sub_cons, hit]; rfl⟩, known⟩
          | p ticket =>
            cases pop : popNewest guide addr hist with
            | none => simp [pstep, seen, pop] at move; split at move <;> cases move
            | some pair =>
              obtain ⟨occ, rest⟩ := pair
              obtain ⟨bound, before, after, splitHist, splitRest, _⟩ := popNewest_spec _ _ _ _ _ pop
              by_cases same : occ = ticket.occ
              · subst occ
                simp [pstep, seen, pop, bound] at move; subst next
                obtain ⟨_, actual, expected⟩ := known ticket.occ (by simp [splitHist])
                cases expected.symm.trans bound
                obtain ⟨_, _, node, _⟩ := recorded actual
                refine .inr ⟨by simp [pstep, hit, known.pop addr, pop, actual], ⟨_, node⟩, ?_⟩
                intro item mem
                apply known item
                change item ∈ rest at mem
                simp [splitRest] at mem; simp [splitHist]; exact mem.imp_right Or.inr
              · simp [pstep, seen, pop, same] at move; split at move <;> cases move

variable {graph : Graph} {fuel : Nat} {output : List Item} {result : List Addr}

private theorem finish (done : pstep guide state = .done output result) :
    pstep term state = .done output result ∧ state.hist = result := by
  obtain ⟨pos, tape, log, hist⟩ := state
  cases pos with
  | up addr =>
    cases addr with
    | nil => cases done; exact ⟨rfl, rfl⟩
    | cons dir => cases dir <;> cases tape <;> cases log <;> simp [pstep] at done <;> split at done <;> cases done
  | down => simp only [pstep] at done; repeat' first | split at done | cases done

private theorem walkGuide (gap : Gap bodies 0 graph.term guide cost) (safe : Fresh.Safe graph.term graph.next)
    (sync : Synced graph.term guide state) (run : prun fuel guide state = some (output, result)) :
    (Blocked.walk fuel graph.term (state.abs graph.term Stacks.empty) =
        .answer (stacksOf graph.term Stacks.empty result) (output.map Item.side) ∧ Known graph.term guide result) ∨
    ∃ requested saved spent, Blocked.walk fuel graph.term (state.abs graph.term Stacks.empty) =
      .need requested (saved.abs graph.term Stacks.empty) spent ∧ Synced graph.term guide saved ∧
      Progress bodies graph.term guide cost requested ∧ prun (fuel - spent) guide saved = some (output, result) := by
  induction fuel generalizing state with
  | zero => cases run
  | succ fuel ih =>
    rw [prun] at run
    cases move : pstep guide state <;> rw [move] at run
    case stuck | parted => cases run
    case done =>
      cases run
      obtain ⟨same, eq⟩ := finish (term := graph.term) move
      have tok := follows safe.1 safe.apart Stacks.empty state
      rw [same] at tok
      exact .inl ⟨by rw [Blocked.walk, show step _ _ = _ from tok], eq ▸ sync.2⟩
    case next next =>
      rcases simulate gap sync move with ⟨key, exp, mul, demand, progress⟩ | ⟨same, valid⟩
      · exact .inr ⟨key, state, 0, by rw [Blocked.walk, demand], sync, progress, by rw [Nat.sub_zero, prun, move]; exact run⟩
      have tok := follows safe.1 safe.apart Stacks.empty state
      rw [same] at tok
      change step _ _ = .next _ at tok
      rcases ih valid run with ⟨answer, known⟩ | ⟨key, saved, spent, hit, linked, progress, rest⟩
      · exact .inl ⟨by simp only [Blocked.walk, tok, answer], known⟩
      · exact .inr ⟨key, saved, spent + 1, by simp only [Blocked.walk, tok, hit], linked, progress, by simpa using rest⟩

theorem driveGuide (gap : Gap bodies 0 graph.term guide cost) (safe : Fresh.Safe graph.term graph.next)
    (sync : Synced graph.term guide state) (run : prun fuel guide state = some (output, result))
    {links : Nat} (enough : cost ≤ links) :
    ∃ final : Graph, drive bodies links fuel graph (state.abs graph.term Stacks.empty) =
      some (final, stacksOf final.term Stacks.empty result, output.map Item.side) ∧
      Known final.term guide result ∧ ∃ remaining ≤ cost, Gap bodies 0 final.term guide remaining := by
  induction links generalizing graph state cost fuel with
  | zero =>
    rcases walkGuide gap safe sync run with ⟨answer, known⟩ | ⟨_, _, _, _, _, ⟨_, _, _, lt, _⟩, _⟩
    · exact ⟨graph, by rw [drive, answer], known, cost, Nat.le_refl _, gap⟩
    · omega
  | succ links ih =>
    rcases walkGuide gap safe sync run with ⟨answer, known⟩ | ⟨key, saved, spent, hit, valid, ⟨code, found, smaller, lt, rel⟩, rest⟩
    · exact ⟨graph, by rw [drive, answer], known, cost, Nat.le_refl _, gap⟩
    · let out := Fresh.expand key code 0 graph.term graph.next
      obtain ⟨plug, nextSafe⟩ := Fresh.allocate key code safe
      obtain ⟨newSync, eq⟩ := valid.plug plug
      have newGap := rel.shape (Fresh.expandErase (term := graph.term) (fun _ => code) key 0 graph.next).symm
      obtain ⟨final, done, known, remaining, le, last⟩ := ih (graph := ⟨out.1, out.2⟩) newGap nextSafe newSync rest (by omega)
      rw [eq] at done
      refine ⟨final, ?_, known, remaining, by omega, last⟩
      rw [drive, hit]
      exact Option.bind_eq_some_iff.mpr ⟨code, found, done⟩

end LSL.Source.OpenScott
