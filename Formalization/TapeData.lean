import Formalization.TapeEnv

namespace LSL.Source.Scott.TapeData

open TapeEnv QueryPrefix

def qs (num : Nat) := List.replicate num Item.q

def Request (base : List Item) (index : Nat) := base ++ (qs index ++ [.p .outside])

end LSL.Source.Scott.TapeData

namespace LSL.Source.Scott.TapeData

open TapeEnv Environment

structure Form (term : Term) (mark : Mark) (table : Table) (slot : Nat) (root : Addr)
    (layout : Layout) (tag : Nat) (types : List Ranked) (args : List Term) : Prop where
  found : table[slot]? = some layout
  row : layout.fields[tag]? = some types
  size : types.length = args.length
  stored : Stored table layout
  node : term.sub root = some (args.foldl Term.app (constructor layout.fields.length tag args.length))
  zero : (mark.binding (Formation.handler root tag args.length)).1 = 0
  slots : ∀ index later, args.length = index + 1 + later → (mark.binding (Formation.slot root index later)).1 = 0

variable {term : Term} {mark : Mark} {table : Table} {ty dom cod : Ranked} {root : Addr} {log : List Exit}
  {slot tag : Nat} {layout : Layout} {types : List Ranked} {args : List Term}

theorem Form.bound (form : Form term mark table slot root layout tag types args)
    {index : Nat} (entry : types[index]? = some ty) : rank table ty ≤ rank table (.data slot) := by
  simpa [rank, form.found] using form.stored types (List.mem_of_getElem? form.row) ty (List.mem_of_getElem? entry)

variable {level count index later : Nat} {body head item : Term} {before after : List Term}

theorem smallQ : Small term mark level (qs count) := by simp [Small, TapeBound.Bounded, qs, tapeExits_replicate]

theorem spine (node : term.sub root = some (args.foldl Term.app head)) :
    term.sub (fnAt root args.length) = some head ∧
    TapeEnv.Route term mark level (down root log) (down (fnAt root args.length) log (qs args.length)) := by
  induction args generalizing head with
  | nil => exact ⟨node, .refl⟩
  | cons arg rest ih =>
    rw [List.foldl_cons] at node
    obtain ⟨sub, path⟩ := ih node
    rw [List.length_cons, fnAt, qs, List.replicate_succ]
    exact ⟨by rw [sub_cons, sub]; rfl, path.join ((TapeEnv.descend sub).extend (qs rest.length) smallQ)⟩

theorem through (node : term.sub root = some (lambdas count body)) :
    term.sub (bodyAt count root) = some body ∧
    TapeEnv.Route term mark level (down root log (qs count)) (down (bodyAt count root) log) := by
  induction count generalizing root with
  | zero => exact ⟨node, .refl⟩
  | succ num ih =>
    rw [lambdas] at node
    obtain ⟨sub, path⟩ := ih (root := .body :: root) (by rw [sub_cons, node]; rfl)
    refine ⟨sub, ?_⟩
    rw [qs, List.replicate_succ]
    exact ((TapeEnv.enter node).extend (qs num) smallQ).join path

theorem partialSpine (node : term.sub root = some ((before ++ item :: after).foldl Term.app head)) :
    TapeEnv.Route term mark level (down (.fn :: fnAt root after.length) log)
      (down (fnAt root (before ++ item :: after).length) log (qs before.length)) := by
  rw [List.foldl_append, List.foldl_cons] at node
  have parent := (spine (mark := mark) (level := level) (log := log) node).1
  have sub : term.sub (.fn :: fnAt root after.length) = some (before.foldl Term.app head) := by
    rw [sub_cons, parent]; rfl
  rw [show (before ++ item :: after).length = before.length + 1 + after.length by simp; omega, Formation.fnSplit]
  exact (spine sub).2

theorem partialAt (node : term.sub root = some (args.foldl Term.app head))
    (len : args.length = index + 1 + later) :
    TapeEnv.Route term mark level (down (.fn :: fnAt root later) log)
      (down (fnAt root args.length) log (qs index)) := by
  have split : ∃ left value right, args = left ++ value :: right ∧ left.length = index ∧ right.length = later := by
    cases eq : args.drop index with
    | nil => have size := congrArg List.length eq; simp [len] at size; omega
    | cons value rest =>
      have size := congrArg List.length eq
      simp [len] at size
      exact ⟨args.take index, value, rest, by rw [← eq, List.take_append_drop], by simp [len]; omega, by omega⟩
  obtain ⟨left, value, right, rfl, rfl, rfl⟩ := split
  exact partialSpine node

theorem splitLams (len : count = index + 1 + later) :
    lambdas count body = lambdas index (.lam .o (lambdas later body)) := by
  subst count
  induction index with
  | zero => rw [Nat.add_comm 1 later]; rfl
  | succ num ih => rw [Nat.succ_add, lambdas, ih]; rfl

open Environment.Formation EvalPrefix

def reply (tag : Nat) (token : Exit) (size : Nat) := qs tag ++ .p token :: qs size

theorem applyLams {num} (node : term.sub root = some (args.foldl Term.app (lambdas args.length (lambdas num body)))) :
    TapeEnv.Route term mark level (down root log (qs num)) (down (bodyAt num (link root args.length args.length)) log) := by
  obtain ⟨fn, start⟩ := spine (mark := mark) (log := log) (level := level) node
  obtain ⟨inner, path⟩ := through (mark := mark) (log := log) (level := level) fn
  exact ((start.join path).extend (qs num) smallQ).join (through inner).2

namespace Form

variable (form : Form term mark table slot root layout tag types args)

include form in

theorem valid : tag < layout.fields.length := (List.getElem?_eq_some_iff.mp form.row).choose

def key (_form : Form term mark table slot root layout tag types args) := token root layout.fields.length args.length

theorem low : Small term mark level [.p form.key] := by
  intro ticket mem addr bound
  simp [tapeExits] at mem; subst ticket
  have info := setup form.valid form.node
  simp [key, token, Exit.occ, binderOf, info.use, (headFacts _ _ _ _ form.valid).1] at bound
  subst addr; rw [form.zero]; exact Nat.zero_le _

theorem send : TapeEnv.Route term mark level (down (headOcc root layout.fields.length args.length) log)
    (up root log (reply tag form.key 0)) := by
  have info := setup form.valid form.node
  obtain ⟨bound, depth⟩ := headFacts root _ _ args.length form.valid
  have hit : binderOf term (headOcc root layout.fields.length args.length) = some (handler root tag args.length) := by
    simp [binderOf, info.use, bound]
  have single := formedSolo form.valid form.node
  have cross := jump (mark := mark) (level := level) (saved := []) (captured := log) info.use bound
    (by simp [depth]) (fun _ ⟨_, other, ne⟩ => False.elim (ne (single _ hit _ other)))
  have node := form.node
  change term.sub root = some (args.foldl Term.app (lambdas args.length
    (lambdas layout.fields.length (inner layout.fields.length tag args.length)))) at node
  have len : layout.fields.length = tag + 1 + (layout.fields.length - 1 - tag) := by have := form.valid; omega
  rw [splitLams len] at node
  exact cross.join ((applyLams node).reverse.extend [.p form.key] form.low)

theorem answer : TapeEnv.Route term mark level (down root log (qs layout.fields.length))
    (up root log (reply tag form.key args.length)) := by
  have node := form.node
  change term.sub root = some (args.foldl Term.app (lambdas args.length
    (lambdas layout.fields.length (inner layout.fields.length tag args.length)))) at node
  have body := (setup form.valid form.node).body
  unfold inner at body
  have path := (spine (mark := mark) (level := level) (log := log) body).2
  rw [show (Formation.args layout.fields.length args.length).length = args.length by simp [Formation.args]] at path
  refine (applyLams node).join (path.join ?_)
  simpa [pad, down, up, reply, qs, headOcc] using (form.send (log := log) (level := level)).extend (qs args.length) smallQ

include form in

theorem slotCall (len : args.length = index + 1 + later) :
    TapeEnv.Call term mark level (fnAt root later) (Formation.slot root index later) log log := by
  have path := partialAt (mark := mark) (level := level) (log := log) form.node len
  have node := (spine (mark := mark) (level := level) (log := log) form.node).1
  unfold constructor at node
  rw [splitLams len] at node
  obtain ⟨lam, rest⟩ := through (mark := mark) (level := level) (log := log) node
  unfold Formation.slot
  rw [← fnSplit, ← len]
  exact ⟨⟨_, _, lam⟩, path.join rest⟩

def fieldKey (_form : Form term mark table slot root layout tag types args) (later : Nat) (ticket : Exit) :=
  Exit.mk (fieldOcc root layout.fields.length args.length later) [ticket]

theorem field {ticket} (len : args.length = index + 1 + later) (small : Small term mark level [.p ticket]) :
    TapeEnv.Route term mark level (down root log (reply tag form.key index ++ [.p ticket]))
      (down (armAt root later) (form.fieldKey later ticket :: log)) := by
  let count := layout.fields.length
  have body := (setup form.valid form.node).body
  unfold inner at body
  have size : (Formation.args count args.length).length = args.length := by simp [Formation.args]
  have part := partialAt (mark := mark) (level := level) (log := log) body (size.trans len)
  rw [size] at part
  have start := (form.send (level := level) (log := log)).reverse.extend (qs index ++ [.p ticket]) (by
    simpa [Small, TapeBound.Bounded, qs, tapeExits_append, tapeExits_replicate] using small)
  have back := part.reverse.extend [.p ticket] small
  obtain ⟨pre, post, split, _, last⟩ := splitArgs count index later
  rw [(congrArg (Formation.args count) len).trans split] at body
  have use := armSub body
  rw [last] at use
  obtain ⟨binding, depth⟩ := fieldFacts root count index later args.length len
  have hit : binderOf term (fieldOcc root count args.length later) = some (Formation.slot root index later) := by
    change term.sub (fieldOcc root count args.length later) = some (.var (count + later) []) at use
    simp [binderOf, use, binding]
  have single : Solo term (fieldOcc root count args.length later) := by
    have sub := (spine (mark := mark) (level := level) (log := log) form.node).1
    rw [show fnAt root args.length = testAt root index later by rw [len, fnSplit]] at sub
    apply Solo.affine sub (constructor_once _ _ _ form.valid) hit
    have suffix (addr : Addr) (num : Nat) : addr <:+ bodyAt num addr := by
      induction num generalizing addr with
      | zero => exact ⟨[], rfl⟩
      | succ num ih => exact (List.suffix_cons .body addr).trans (ih _)
    exact suffix _ _
  have load := (form.slotCall (log := log) (level := level) len).fetch (saved := [ticket]) (occ := fieldOcc root count args.length later)
    use binding (by rw [depth]; simp) (fun _ ⟨_, other, ne⟩ => False.elim (ne (single _ hit _ other)))
    (Nat.le_refl _) (by rw [form.slots _ _ len]; exact Nat.zero_le _)
  have route := start.join (back.join (redirect.join load))
  simpa [pad, TapeEnv.flip, up, down, reply, qs, fieldKey, armAt, count] using route

end Form

end LSL.Source.Scott.TapeData

namespace LSL.Source.Scott.TapeData

open Environment

variable {term : Term} {mark : Mark} {table : Table} {ctx : Context} {ty dom cod : Ranked}
  {root : Addr} {log : List Exit} {zone : Zone} {extra slot tag : Nat} {layout : Layout}
  {types : List Ranked} {args : List Term}

variable {fn arg body : Term}

def wrap : List Nat → Mark → Mark
  | [], child => child
  | value :: rest, child => .lam value .loc (wrap rest child)

variable {base : Guards} {levels : List Nat} {child : Mark}

theorem wrapGuard (ok : Guarded (levels.reverse.map (fun value => (value, Zone.loc)) ++ base) body child) :
    Guarded base (lambdas levels.length body) (wrap levels child) := by
  induction levels generalizing base with
  | nil => exact ok
  | cons value rest ih =>
    simp only [List.reverse_cons, List.map_append, List.append_assoc] at ok
    exact .lam (ih ok)

theorem wrapAt (placed : mark.atAddr root = some (wrap levels child)) :
    mark.atAddr (bodyAt levels.length root) = some child ∧
    ∀ (index : Nat) value, levels[index]? = some value → (mark.binding (bodyAt index root)).1 = value := by
  induction levels generalizing root with
  | nil => exact ⟨placed, by simp⟩
  | cons value rest ih =>
    obtain ⟨last, lookup⟩ := ih (root := .body :: root) (by simp [Mark.atAddr, placed, wrap])
    refine ⟨last, ?_⟩
    intro index rank found
    cases index with
    | zero => simp at found; simp [Mark.binding, bodyAt, placed, wrap, found]
    | succ index => exact lookup index _ found

def Entry {α : Type} (base : Guards) (threshold : α → Nat) (spec : α → Term → Mark → Prop)
    (key : α) (code : Term) := ∃ decoration, Guarded (limit (threshold key) base) code decoration ∧ spec key code decoration

theorem bundle {α : Type} {keys : List α} {threshold : α → Nat} {spec : α → Term → Mark → Prop}
    (parts : PairwiseOn (Entry base threshold spec) keys args) (guarded : Guarded base body child) :
    keys.length = args.length ∧ ∃ decoration, Guarded base (args.foldl Term.app body) decoration ∧
      ∀ (term : Term) (mark : Mark) root, term.sub root = some (args.foldl Term.app body) →
        mark.atAddr root = some decoration → mark.atAddr (fnAt root args.length) = some child ∧
        ∀ (index : Nat) key, keys[index]? = some key → ∃ code arm,
          term.sub (armAt root (args.length - 1 - index)) = some code ∧
          mark.atAddr (armAt root (args.length - 1 - index)) = some arm ∧ spec key code arm := by
  induction parts generalizing body child with
  | nil => exact ⟨rfl, child, guarded, fun _ _ _ _ placed => ⟨placed, by simp⟩⟩
  | @cons key item rest more first _ ih =>
    obtain ⟨head, ok, property⟩ := first
    obtain ⟨len, decoration, good, lookup⟩ := ih (.app guarded ok)
    refine ⟨by simp [len], decoration, good, ?_⟩
    intro term mark addr node placed
    obtain ⟨parent, tail⟩ := lookup term mark addr node placed
    have app := (Environment.descend (root := addr) (head := .app body item) (args := more) (t := term) node ⟨[], [], []⟩).1
    refine ⟨by simp [fnAt, Mark.atAddr, parent], ?_⟩
    intro index value found
    cases index with
    | zero =>
      simp at found; subst value
      exact ⟨item, head, by simp [armAt, sub_cons, app, Term.child], by simp [armAt, Mark.atAddr, parent], property⟩
    | succ index =>
      rw [show (item :: more).length - 1 - (index + 1) = more.length - 1 - index by simp; omega]
      exact tail index value found

end LSL.Source.Scott.TapeData

namespace LSL.Source.Scott.TapeData

open TapeEnv QueryPrefix TapePath.Nullary

variable {term : Term} {mark : Mark} {table : Table} {ty : Ranked}

namespace Read

variable {front tail : List Item}

def Ends (front : List Item) := (∀ ptr, Item.p ptr ∉ front) ∨ ∃ left ptr, front = left ++ [.p ptr]

theorem quietQ (num) : Quiet (qs num) := by simp [Quiet, qs, tapeExits_replicate]

theorem quietJoin (left : Quiet front) (right : Quiet tail) : Quiet (front ++ tail) := by
  intro exit mem
  rw [tapeExits_append, List.mem_append] at mem
  exact mem.elim (right exit) (left exit)

theorem splitQuiet (quiet : Quiet tail) (num : Nat) :
    (∃ extra rest, tail ++ qs extra = qs num ++ rest ∧ Quiet rest) ∨
    ∃ index rest, index < num ∧ tail = qs index ++ .p .outside :: rest ∧ Quiet rest := by
  induction num generalizing tail with
  | zero => exact .inl ⟨0, tail, by simp [qs], quiet⟩
  | succ count ih =>
    cases tail with
    | nil => exact .inl ⟨count + 1, [], by simp, by simp [Quiet, tapeExits]⟩
    | cons item more =>
      cases item with
      | p ticket =>
        have outside := quiet ticket (by simp [tapeExits])
        subst ticket
        exact .inr ⟨0, more, Nat.zero_lt_succ _, rfl, fun exit mem => quiet exit (by simp [tapeExits, mem])⟩
      | q =>
        rcases ih (tail := more) quiet with ⟨extra, rest, eq, ok⟩ | ⟨index, rest, lt, eq, ok⟩
        · exact .inl ⟨extra, rest, by rw [List.cons_append, eq]; simp [qs, List.replicate_succ], ok⟩
        · exact .inr ⟨index + 1, rest, Nat.succ_lt_succ lt, by rw [eq]; simp [qs, List.replicate_succ], ok⟩

end Read

end LSL.Source.Scott.TapeData
