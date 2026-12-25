import Formalization.StackValue

namespace LSL.Source.Scott.StackRoute

open TapeEnv Environment

variable {term : Term} {mark : Mark} {focus : Focus term mark} {table : Table} {ctx : Context}
  {input output : Stack} {level : Nat} {root addr : Addr} {log env : List Exit} {ty dom cod : Ranked}
  {zone : Zone} {types : List Ranked}

def Bound (focus : Focus term mark) (table : Table) (ty : Ranked) (root : Addr) (log : List Exit) (input : Stack) :=
  ∀ occ index saved, term.sub occ = some (.var index []) → binder occ index = .inr root →
    List.length saved = argDepth occ - argDepth root → ∀ other, Vary focus (rank table ty) root input other →
      Holds focus table ty occ (saved ++ log) other

def ContextAt (focus : Focus term mark) (table : Table) (ctx : Context) (root : Addr) (log : List Exit) (input : Stack) :=
  ∀ (index : Nat) ty zone, ctx[index]? = some (ty, zone) → zone ≠ .hid → ∃ source saved captured,
    binder root index = .inr source ∧ log = saved ++ captured ∧
    List.length saved = argDepth root - argDepth source ∧ (zone = .glob → argDepth source = 0) ∧
    Bound focus table ty source captured input

theorem ContextAt.fn (context : ContextAt focus table ctx root log input) :
    ContextAt focus table ctx (.fn :: root) log input := fun index => context index

theorem ContextAt.spine (context : ContextAt focus table ctx root log input) (count) :
    ContextAt focus table ctx (fnAt root count) log input := by
  induction count with | zero => exact context | succ _ ih => exact ih.fn

theorem ContextAt.arg (context : ContextAt focus table ctx root log input) (ticket) :
    ContextAt focus table ctx (.arg :: root) (ticket :: log) input := by
  intro index ty zone found visible
  obtain ⟨target, saved, captured, hit, rfl, len, top, binding⟩ := context index ty zone found visible
  have le := (binder_above hit).1
  exact ⟨target, ticket :: saved, captured, hit, rfl, by simp [argDepth] at le len ⊢; omega, top, binding⟩

theorem ContextAt.body (context : ContextAt focus table ctx root log input)
    (binding : Bound focus table dom root log input) (global : zone = .glob → argDepth root = 0) :
    ContextAt focus table ((dom, zone) :: ctx) (.body :: root) log input := by
  intro index ty visibility found visible
  cases index with
  | zero => simp at found; obtain ⟨rfl, rfl⟩ := found; exact ⟨_, [], _, rfl, rfl, by simp [argDepth], global, binding⟩
  | succ index => exact context index ty visibility found visible

theorem ContextAt.limit (context : ContextAt focus table ctx root log input) (bound : Ranked)
    (vary : Vary focus (rank table bound) root input output) :
    ContextAt focus table (restrict table bound ctx) root log output := by
  intro index ty zone found visible
  simp only [restrict, List.getElem?_map] at found
  cases eq : ctx[index]? with
  | none => simp [eq] at found
  | some pair =>
    obtain ⟨kind, visibility⟩ := pair
    simp [eq] at found
    split at found
    · simp at found; exact False.elim (visible found.2.symm)
    rename_i keep
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj found
    obtain ⟨source, saved, captured, hit, rfl, len, top, binding⟩ := context index _ _ eq visible
    refine ⟨source, saved, captured, hit, rfl, len, top, ?_⟩
    intro occ idx savedPart use link size other changeStack
    apply binding occ idx savedPart use link size other
    rcases changeStack with zero | changeStack
    · exact .inl zero
    rcases vary with zero | change
    · have le := (binder_above hit).1
      exact .inl (by omega)
    by_cases global : visibility = .glob
    · exact .inl (top global)
    right; intro lt
    have le : rank table bound ≤ rank table kind := by
      cases visibility <;> simp_all
    exact (change (Nat.lt_of_le_of_lt le lt)).trans (changeStack lt)

theorem ContextAt.patterns (context : ContextAt focus table ctx root log input)
    (binds : ∀ (index : Nat) ty, types[index]? = some ty → Bound focus table ty (bodyAt index root) log input) :
    ContextAt focus table (types.reverse.map (fun field => (field, Zone.loc)) ++ ctx) (bodyAt types.length root) log input := by
  induction types generalizing root ctx with
  | nil => exact context
  | cons field rest ih =>
    simp only [List.reverse_cons, List.map_append, List.append_assoc, List.length_cons, bodyAt]
    exact ih (context.body (zone := .loc) (binds 0 field rfl) (by simp)) (fun index ty found => binds (index + 1) ty found)

theorem emit {occ index saved} (node : term.sub occ = some (.var index [])) (link : binder occ index = .inr root)
    (len : List.length saved = argDepth occ - argDepth root) (domain : (mark.binding root).1 = level) :
    Path focus level (down occ (saved ++ log)) (up root log [.p ⟨occ, saved⟩]) input (focus.push root occ input) := by
  have inert (history : Stack) (lt : focus.rank < level) : history = focus.push root occ history := by
    have ne : root ≠ focus.addr := by intro same; subst root; exact Nat.ne_of_lt lt domain
    simp [Focus.push, ne]
  refine ⟨jump node link len, inert input, ?_⟩
  intro other agree
  exact ⟨_, fun lt => congrArg (focus.push root occ) (agree lt), inert other, jump node link len⟩

theorem pushAgree {occ} (domain : (mark.binding root).1 = level) : AgreeAt focus level input (focus.push root occ input) := by
  intro high
  have ne : root ≠ focus.addr := by intro same; subst root; exact Nat.ne_of_gt high domain
  simp [Focus.push, ne]

theorem supplied {site caller} (domain : (mark.binding root).1 = rank table dom) (lt : rank table dom < level)
    (route : Path focus level (down (.fn :: site) caller) (down root log) input output)
    (top : Top focus (.fn :: site) caller root log input output)
    (arg : ∀ ticket other, Vary focus (rank table dom) site input other →
      Holds focus table dom (.arg :: site) (ticket :: caller) other) : Bound focus table dom root log output := by
  intro occ index saved use link len other vary
  have start := emit (focus := focus) (input := other) (log := log) use link len domain
  have back : ∃ result, Vary focus (rank table dom) site input result ∧
      Path focus (rank table dom) (up root log) (up (.fn :: site) caller) (focus.push root occ other) result := by
    rcases vary with zero | change
    · obtain ⟨depth, purePath⟩ := top zero
      exact ⟨_, .inl (by simpa [argDepth] using depth), .pure (fun _ => (purePath.all _).reverse)⟩
    obtain ⟨result, same, path⟩ := (route.reverseBelow lt).again (other := focus.push root occ other)
      (fun high => (change high).trans (pushAgree domain high))
    exact ⟨result, .inr same, path⟩
  obtain ⟨result, same, path⟩ := back
  exact (arg ⟨occ, saved⟩ result same).prepend
    (start.join ((path.extend [.p ⟨occ, saved⟩]).join (.pure (fun _ => redirect)))) (by simp [Top, argDepth])

theorem exposed {front} (domain : (mark.binding root).1 = rank table dom)
    (back : Path focus (rank table dom) (up root log) (up [] [] front) input output)
    (top : argDepth root = 0 → Pure focus (up root log) (up [] [] front) input output) :
    Bound focus table dom root log input := by
  intro occ index saved use link len other vary
  have start := emit (focus := focus) (input := other) (log := log) use link len domain
  have next : ∃ result, Path focus (rank table dom) (up root log) (up [] [] front) (focus.push root occ other) result := by
    rcases vary with zero | change
    · exact ⟨_, .pure (top zero).all⟩
    obtain ⟨result, _, path⟩ := back.again (other := focus.push root occ other)
      (fun high => (change high).trans (pushAgree domain high))
    exact ⟨result, path⟩
  obtain ⟨result, path⟩ := next
  apply unfoldHolds.mpr
  refine .neutral (.neutral (base := front) (ticket := ⟨occ, saved⟩) (arity := 0) (output := result) ?_ (by intro index lt; omega))
  simpa [pad, down, up, qs, TapeData.qs] using start.join (path.extend [.p ⟨occ, saved⟩])

end LSL.Source.Scott.StackRoute
