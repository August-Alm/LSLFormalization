import Formalization.Readback

namespace LSL.Blocked

abbrev Library := Nat → Term

def link (library : Library) : Nat → Term → Term
  | depth, .var index path => if index < depth then .var index path else shift depth 0 (library (index - depth))
  | depth, .lam ann body => .lam ann (link library (depth + 1) body)
  | depth, .app fn arg => .app (link library depth fn) (link library depth arg)

variable {library : Library} {term body : Term} {addr : Addr} {index depth : Nat}

private theorem fresh {cut : Nat} (low : cut ≤ index) (high : index < cut + depth) :
    occs (shift depth cut term) index addr = [] := by
  induction term generalizing index addr cut with
  | var number path =>
    rw [shift]; split <;> rw [occs, ite_eq_right (by omega)]
  | lam ann body ih => exact ih (Nat.succ_le_succ low) (by omega)
  | app fn arg left right => rw [shift, occs, left low high, right low high, List.nil_append]

inductive Plug : Nat → Term → Term → Prop where
  | var {depth index path : _} : Plug depth (.var index path) (.var index path)
  | port {depth index path body : _} : depth ≤ index → Plug depth (.var index path) (shift depth 0 body)
  | lam {depth ann body next : _} : Plug (depth + 1) body next → Plug depth (.lam ann body) (.lam ann next)
  | app {depth fn arg left right : _} : Plug depth fn left → Plug depth arg right → Plug depth (.app fn arg) (.app left right)

theorem linked : Plug depth term (link library depth term) := by
  induction term generalizing depth with
  | var => rw [link]; split; exact .var; exact .port (by omega)
  | lam _ _ ih => exact .lam ih
  | app _ _ left right => exact .app left right

variable {graph : Term}

theorem Plug.occurrences (plug : Plug depth term graph) (inside : index < depth) :
    occs graph index addr = occs term index addr := by
  induction plug generalizing index addr with
  | var => rfl
  | @port _ number _ _ _ =>
    rw [fresh (Nat.zero_le _) (by simpa using inside)]; simp [occs, show number ≠ index by omega]
  | lam _ ih => exact ih (Nat.succ_lt_succ inside)
  | app _ _ left right => rw [occs, occs, left inside, right inside]

def level : Addr → Nat
  | [] => 0
  | .body :: rest => level rest + 1
  | _ :: rest => level rest

theorem localIndex {root} (bound : binder addr index = .inr root) : index < level addr := by
  induction addr generalizing index with
  | nil => cases bound
  | cons dir rest ih =>
    cases dir with
    | fn | arg => exact ih bound
    | body =>
      cases index with
      | zero => exact Nat.zero_lt_succ _
      | succ idx => exact Nat.succ_lt_succ (ih bound)

theorem atAddress (found : term.sub addr = some body) :
    (link library 0 term).sub addr = some (link library (level addr) body) := by
  induction addr generalizing body with
  | nil => cases found; rfl
  | cons dir rest ih =>
    change (term.sub rest).bind (·.child dir) = some body at found
    obtain ⟨parent, hit, child⟩ := Option.bind_eq_some_iff.mp found
    change ((link library 0 term).sub rest).bind (·.child dir) = _
    rw [ih hit]
    cases parent <;> cases dir <;> cases child <;> rfl

variable {fuel : Nat} {pos : Pos} {stacks result : Stacks} {items tail output : List Side}

theorem Plug.atNode (plug : Plug 0 term graph) (found : term.sub addr = some body) :
    ∃ next, graph.sub addr = some next ∧ Plug (level addr) body next := by
  induction addr generalizing body with
  | nil => cases found; exact ⟨_, rfl, plug⟩
  | cons dir rest ih =>
    change (term.sub rest).bind (·.child dir) = some body at found
    obtain ⟨parent, hit, child⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨next, atRest, rel⟩ := ih hit
    change ∃ _, (graph.sub rest).bind (·.child dir) = _ ∧ _
    rw [atRest]
    cases rel <;> cases dir <;> cases child <;> exact ⟨_, rfl, by assumption⟩

private theorem unchanged (plug : Plug 0 term graph)
    (safe : (∃ next, step term ⟨pos, stacks, items⟩ = .next next) ∨
      step term ⟨pos, stacks, items⟩ = .done (.root, result, output)) (other : List Side) :
    step graph ⟨pos, stacks, other⟩ = step term ⟨pos, stacks, other⟩ := by
    cases pos with
    | up addr =>
      cases addr with
      | nil => rfl
      | cons dir rest => cases dir <;> rfl
    | down addr =>
      cases found : term.sub addr with
      | none => simp [step, found] at safe
      | some node =>
        obtain ⟨next, hit, rel⟩ := plug.atNode found
        cases rel with
        | app | var => simp [step, hit, found]
        | lam inner => simp only [step, hit, found, inner.occurrences (Nat.zero_lt_succ _)]
        | @port _ index _ _ outside =>
          cases binding : binder addr index with
          | inl key => simp [step, found, binding] at safe
          | inr root => exact False.elim (Nat.not_le_of_lt (localIndex binding) outside)

theorem stable (plug : Plug 0 term graph)
    (done : run fuel term ⟨pos, stacks, items⟩ = some (.root, result, output)) (other : List Side) :
    step graph ⟨pos, stacks, other⟩ = step term ⟨pos, stacks, other⟩ := by
  apply unchanged (items := items) (result := result) (output := output) plug
  cases fuel with
  | zero => cases done
  | succ fuel =>
    rw [run] at done
    split at done
    · exact .inl ⟨_, by assumption⟩
    · cases done; exact .inr (by assumption)
    · cases done

theorem extendNext {next : State}
    (move : step term ⟨pos, stacks, items⟩ = .next next) (extra : List Side) :
    step term ⟨pos, stacks, items ++ extra⟩ = .next { next with mul := next.mul ++ extra } := by
  cases pos with
  | up addr =>
    cases addr with
    | nil => cases move
    | cons dir rest =>
      cases dir with
      | body | arg => cases move; rfl
      | fn => cases items with
        | nil => cases move
        | cons side rest => cases side <;> cases move <;> rfl
  | down addr =>
    cases node : term.sub addr with
    | none => simp [step, node] at move
    | some body =>
      cases body with
      | app => simp [step, node] at move; subst next; simp [step, node]
      | var index path =>
        cases binding : binder addr index <;> simp [step, node, binding] at move ⊢
        subst next; simp
      | lam ann body =>
        cases items with
        | nil => simp [step, node] at move
        | cons side rest =>
          cases side with
          | q => simp [step, node] at move ⊢; subst next; simp
          | p =>
            cases choice : select stacks (occs body 0 (.body :: addr)) with
            | none => simp [step, node, choice] at move
            | some pair => cases pair; simp [step, node, choice] at move ⊢; subst next; simp

theorem prefixRun (plug : Plug 0 term graph)
    (done : run fuel term ⟨pos, stacks, items ++ tail⟩ = some (.root, result, output)) (limit : Nat) :
    run limit graph ⟨pos, stacks, items⟩ = run limit term ⟨pos, stacks, items⟩ := by
  induction fuel generalizing pos stacks items limit with
  | zero => cases done
  | succ fuel ih =>
    cases limit with
    | zero => rfl
    | succ limit =>
      rw [run, run, stable plug done]
      cases move : step term ⟨pos, stacks, items⟩ with
      | done | stuck => rfl
      | next next =>
        rw [run, extendNext move tail] at done
        cases next
        exact ih done limit

theorem readback {anc addrList value} (plug : Plug 0 term graph)
  (reads : Reads term anc stacks addrList value) : Reads graph anc stacks addrList value := by
  induction reads with
  | @node anc input final request response base count shift arity index args answer shorter parsed resolved size _ children =>
    obtain ⟨fuel, runOk⟩ := sem_root.mp answer
    refine .node (sem_root.mpr ⟨fuel, ?_⟩) ?_ parsed resolved size children
    · have equal := prefixRun plug (items := request ++ List.replicate count .q) (tail := [])
        (by simpa using runOk : run fuel term ⟨.down [], input, (request ++ List.replicate count .q) ++ []⟩ =
          some (.root, final, response)) fuel
      exact equal.trans runOk
    · rintro earlier lt ⟨out, found⟩
      obtain ⟨limit, hit⟩ := sem_root.mp found
      apply shorter earlier lt
      refine ⟨out, sem_root.mpr ⟨limit, ?_⟩⟩
      have split : request ++ List.replicate count Side.q =
          (request ++ List.replicate earlier Side.q) ++ List.replicate (count - earlier) Side.q := by
        have join (left right : Nat) : List.replicate left Side.q ++ List.replicate right Side.q =
            List.replicate (left + right) Side.q := by
          induction left with
          | zero => simp
          | succ left ih => simp [Nat.succ_add, List.replicate_succ, ih]
        rw [List.append_assoc, join, Nat.add_sub_of_le (Nat.le_of_lt lt)]
      rw [split] at runOk
      exact (prefixRun plug runOk limit).symm.trans hit

theorem correct {value} (reads : ReadsBack term value) :
  ReadsBack (link library 0 term) value := readback linked reads

theorem freeIndex {key} (free : binder addr index = .inl key) : index = level addr + key := by
  induction addr generalizing index with
  | nil => cases free; simp [level]
  | cons dir rest ih =>
    cases dir with
    | fn | arg => exact ih free
    | body =>
      cases index with
      | zero => cases free
      | succ idx => rw [ih free, level, Nat.succ_add]

theorem dispatch {key path} (node : term.sub addr = some (.var index path))
    (free : binder addr index = .inl key) :
    step term ⟨.down addr, stacks, items⟩ = .done (.free key, pushPath stacks path, items) ∧
    (link library 0 term).sub addr = some (shift (level addr) 0 (library key)) := by
  refine ⟨by simp [step, node, free], ?_⟩
  rw [atAddress node, link, freeIndex free]
  simp [show ¬ level addr + key < level addr by omega]

inductive Stop where
  | need (key : Nat) (saved : State) (spent : Nat)
  | answer (stacks : Stacks) (items : List Side)
  | stuck
  | exhausted

def walk : Nat → Term → State → Stop
  | 0, _, _ => .exhausted
  | limit + 1, graph, state =>
    match step graph state with
    | .next next =>
      match walk limit graph next with
      | .need key saved spent => .need key saved (spent + 1)
      | stop => stop
    | .done (.free key, _, _) => .need key state 0
    | .done (.root, final, response) => .answer final response
    | .stuck => .stuck

inductive Extension : Term → Term → Prop where
  | refl {graph : Term} : Extension graph graph
  | more {first middle graph : Term} : Plug 0 first middle → Extension middle graph → Extension first graph

theorem Extension.next {graph : Term} {state next : State} (extension : Extension term graph)
    (move : step term state = .next next) : step graph state = .next next := by
  cases state with
  | mk pos stacks items =>
    induction extension with
    | refl => exact move
    | more plug _ ih =>
      apply ih
      rw [unchanged (result := stacks) (output := items) (items := items) plug (.inl ⟨next, move⟩)]
      exact move

theorem resume {state saved : State} {key spent : Nat} {graph : Term}
    (extension : Extension term graph) (blocked : walk fuel term state = .need key saved spent) :
    (∃ exp mul, step term saved = .done (.free key, exp, mul)) ∧
    spent < fuel ∧ ∀ remaining, run (spent + remaining) graph state = run remaining graph saved := by
  induction fuel generalizing state spent with
  | zero => cases blocked
  | succ fuel ih =>
    rw [walk] at blocked
    cases move : step term state with
    | stuck => simp [move] at blocked
    | done out =>
      obtain ⟨port, exp, mul⟩ := out
      cases port with
      | root => simp [move] at blocked
      | free index =>
        simp [move] at blocked
        obtain ⟨rfl, rfl, rfl⟩ := blocked
        exact ⟨⟨_, _, move⟩, Nat.zero_lt_succ _, by simp⟩
    | next next =>
      cases stop : walk fuel term next <;> simp [move, stop] at blocked
      obtain ⟨rfl, rfl, rfl⟩ := blocked
      obtain ⟨exit, small, restart⟩ := ih stop
      refine ⟨exit, Nat.succ_lt_succ small, fun remaining => ?_⟩
      rw [Nat.succ_add, run, extension.next move]
      exact restart remaining

theorem answer {state : State} : walk fuel term state = .answer result output ↔
    run fuel term state = some (.root, result, output) := by
  induction fuel generalizing state with
  | zero => simp [walk, run]
  | succ fuel ih =>
    rw [walk, run]
    cases step term state with
    | next next => rw [← ih]; cases hit : walk fuel term next <;> simp [hit]
    | stuck => simp
    | done out => obtain ⟨port, _, _⟩ := out; cases port <;> simp

def supply (library : Library) (key : Nat) : Library := fun index =>
  if index = key then library key else .var index []

theorem Extension.preserves {graph value} (extension : Extension term graph) (reads : ReadsBack term value) :
    ReadsBack graph value := by
  induction extension with
  | refl => exact reads
  | more plug _ ih => exact ih (readback plug reads)

def drive (library : Library) : Nat → Nat → Term → State → Option (Term × Stacks × List Side)
  | links, limit, graph, state =>
    match walk limit graph state with
    | .answer final response => some (graph, final, response)
    | .need key saved spent =>
      match links with
      | 0 => none
      | rest + 1 => drive library rest (limit - spent) (link (supply library key) 0 graph) saved
    | _ => none

theorem driven {links : Nat} {graph : Term} {state : State}
    (done : drive library links fuel term state = some (graph, result, output)) :
    Extension term graph ∧ run fuel graph state = some (.root, result, output) := by
  induction links generalizing term state fuel with
  | zero =>
    rw [drive] at done
    cases hit : walk fuel term state <;> simp [hit] at done
    obtain ⟨rfl, rfl, rfl⟩ := done
    exact ⟨.refl, answer.mp hit⟩
  | succ links ih =>
    rw [drive] at done
    cases hit : walk fuel term state with
    | exhausted | stuck => simp [hit] at done
    | answer =>
      simp [hit] at done
      obtain ⟨rfl, rfl, rfl⟩ := done
      exact ⟨.refl, answer.mp hit⟩
    | need key saved spent =>
      rw [hit] at done
      obtain ⟨extension, resultAt⟩ := ih done
      have all : Extension term graph := .more linked extension
      obtain ⟨_, small, replay⟩ := resume all hit
      have same := replay (fuel - spent)
      rw [Nat.add_sub_of_le (Nat.le_of_lt small)] at same
      exact ⟨all, same.trans resultAt⟩

end LSL.Blocked
