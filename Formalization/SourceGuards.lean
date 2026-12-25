import Formalization.SourceScott

namespace LSL.Source.Scott

abbrev Guards := List (Nat × Zone)

def guards (table : Table) (ctx : Context) : Guards :=
  ctx.map fun entry => (rank table entry.1, entry.2)

def limit (k : Nat) (ctx : Guards) : Guards :=
  ctx.map fun (r, zone) => (r, if zone = .loc ∧ r < k then .hid else zone)

theorem guards_restrict (table : Table) (ty : Ranked) (ctx : Context) :
    guards table (restrict table ty ctx) = limit (rank table ty) (guards table ctx) := by
  induction ctx with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨type, zone⟩ := entry
    simp only [restrict, guards, limit, List.map_cons] at ih ⊢
    split <;> simp_all

inductive Mark where
  | var
  | lam (rank : Nat) (zone : Zone) (body : Mark)
  | app (threshold : Nat) (fn arg : Mark)

inductive Guarded : Guards → Term → Mark → Prop where
  | var {ctx index path r zone} : ctx[index]? = some (r, zone) → zone ≠ .hid →
      Guarded ctx (.var index path) .var
  | lam {ctx ann body r zone child} : Guarded ((r, zone) :: ctx) body child →
      Guarded ctx (.lam ann body) (.lam r zone child)
  | app {ctx fn arg k left right} : Guarded ctx fn left → Guarded (limit k ctx) arg right →
      Guarded ctx (.app fn arg) (.app k left right)

def Mark.atAddr : Mark → Addr → Option Mark
  | mark, [] => some mark
  | mark, dir :: addr => do
    match ← mark.atAddr addr, dir with
    | .lam _ _ child, .body => some child
    | .app _ left _, .fn => some left
    | .app _ _ right, .arg => some right
    | _, _ => none

def Mark.binding (mark : Mark) (a : Addr) : Nat × Zone :=
  match mark.atAddr a with
  | some (.lam r zone _) => (r, zone)
  | _ => (0, .hid)

def Decorated (ctx : Guards) (term : Term) := ∃ mark, Guarded ctx term mark

theorem Decorated.app {ctx fn arg} (k : Nat) (left : Decorated ctx fn)
    (right : Decorated (limit k ctx) arg) : Decorated ctx (.app fn arg) := by
  obtain ⟨_, first⟩ := left
  obtain ⟨_, second⟩ := right
  exact ⟨_, .app first second⟩

theorem Guarded.weaken {ctx t mark} (ok : Guarded ctx t mark) (tail : Guards) :
    Guarded (ctx ++ tail) t mark := by
  induction ok generalizing tail with
  | var lookup visible =>
    exact .var (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp lookup).choose]; exact lookup) visible
  | lam _ ih => exact .lam (ih _)
  | app _ _ left right =>
    apply Guarded.app (left _)
    simpa [limit] using right (limit _ tail)

theorem constructor_body_guard (ctx : Guards) (count tag arity : Nat) (valid : tag < count) :
    Decorated (List.replicate count (0, Zone.loc) ++ (List.replicate arity (0, Zone.loc) ++ ctx))
      (((List.range arity).reverse.map fun index => Term.var (count + index) []).foldl Term.app
        (.var (count - 1 - tag) [])) := by
  let env := List.replicate count (0, Zone.loc) ++ (List.replicate arity (0, Zone.loc) ++ ctx)
  have variableAt (i : Nat) (small : i < count + arity) : Decorated env (.var i []) := by
    refine ⟨_, .var (r := 0) (zone := .loc) ?_ (by decide)⟩
    unfold env
    have join (n : Nat) : List.replicate n (0, Zone.loc) ++ List.replicate arity (0, Zone.loc) =
        List.replicate (n + arity) (0, Zone.loc) := by
      induction n with
      | zero => simp
      | succ n ih => simp [Nat.succ_add, List.replicate_succ, ih]
    rw [← List.append_assoc, join, List.getElem?_append_left (by simpa using small)]
    simp [small]
  have zero : limit 0 env = env := by simp [limit]
  have spine (indices : List Nat) (head : Term) (base : Decorated env head)
      (small : ∀ i ∈ indices, i < arity) :
      Decorated env ((indices.map fun i => Term.var (count + i) []).foldl Term.app head) := by
    induction indices generalizing head with
    | nil => exact base
    | cons i rest ih =>
      apply ih _ _ (fun j mem => small j (by simp [mem]))
      apply Decorated.app 0 base
      rw [zero]
      exact variableAt _ (Nat.add_lt_add_left (small i (by simp)) count)
  exact spine _ _ (variableAt _ (by omega)) (by simp)

private theorem member_at {α β : Type} {rel : α → β → Prop} {xs ys} (pairs : PairwiseOn rel xs ys)
    {index : Nat} {y : β} (found : ys[index]? = some y) : ∃ x, xs[index]? = some x ∧ rel x y := by
  induction pairs generalizing index with
  | nil => simp at found
  | cons head _ ih =>
    cases index with
    | zero => simp at found; subst y; exact ⟨_, rfl, head⟩
    | succ index => exact ih found

theorem import_checked {table library index member params ty}
    (ok : exports table library index member params ty) :
    ∃ body interface, lookupBody library index member = some body ∧
      Checks ⟨table, params, interface, exports table (library.drop (index + 1))⟩ true [] body ty := by
  induction library generalizing index with
  | nil => exact False.elim ok
  | cons group older ih =>
    cases index with
    | zero =>
      obtain ⟨interface, ⟨_, _, members⟩, found⟩ := ok
      obtain ⟨entry, atIndex, _, checked⟩ := member_at members found
      exact ⟨entry.body, interface, by simp [lookupBody, atIndex], checked⟩
    | succ index => exact ih (index := index) ok

end LSL.Source.Scott
