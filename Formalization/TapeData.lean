import Formalization.TapeTree

namespace LSL.Source.Scott.TapeData

open TapeEnv Environment

abbrev Meaning := Ranked → Addr → List Exit → Prop

structure Form (term : Term) (mark : Mark) (table : Table) (slot : Nat) (root : Addr)
    (layout : Layout) (tag : Nat) (types : List Ranked) (args : List Term) : Prop where
  found : table[slot]? = some layout
  row : layout.fields[tag]? = some types
  size : types.length = args.length
  stored : Stored table layout
  node : term.sub root = some (args.foldl Term.app (constructor layout.fields.length tag args.length))
  zero : (mark.binding (Formation.handler root tag args.length)).1 = 0
  slots : ∀ index later, args.length = index + 1 + later → (mark.binding (Formation.slot root index later)).1 = 0

inductive Layer (term : Term) (mark : Mark) (table : Table) (negative : Meaning) : Meaning where
  | neutral {ty root log} : Neutral term mark (rank table ty) root log → Layer term mark table negative ty root log
  | fn {dom cod extra root log target captured body} : term.sub target = some (.lam .o body) →
      (mark.binding target).1 = rank table dom →
      Route term mark (rank table (.arr dom cod extra)) (down root log) (down target captured) →
      Reads term mark (rank table (.arr dom cod extra)) target captured →
      (∀ site caller, Call term mark (rank table (.arr dom cod extra)) site target caller captured →
        (∀ ticket, negative dom (.arg :: site) (ticket :: caller)) →
        Layer term mark table negative cod (.body :: target) captured) →
      Layer term mark table negative (.arr dom cod extra) root log
  | con {slot root log target captured layout tag types args} :
      Form term mark table slot target layout tag types args →
      Route term mark (rank table (.data slot)) (down root log) (down target captured) →
      (∀ (index : Nat) field, types[index]? = some field → ∀ ticket,
        Layer term mark table negative field (armAt target (args.length - 1 - index)) (ticket :: captured)) →
      Layer term mark table negative (.data slot) root log

variable {term : Term} {mark : Mark} {table : Table} {ty dom cod : Ranked} {root : Addr} {log : List Exit}
  {slot tag : Nat} {layout : Layout} {types : List Ranked} {args : List Term}

theorem Form.bound (form : Form term mark table slot root layout tag types args)
    {index : Nat} (entry : types[index]? = some ty) : rank table ty ≤ rank table (.data slot) := by
  simpa [rank, form.found] using form.stored types (List.mem_of_getElem? form.row) ty (List.mem_of_getElem? entry)

theorem Layer.change {left right : Meaning} (value : Layer term mark table left ty root log)
    (agree : ∀ input, rank table input < rank table ty → ∀ addr env, right input addr env → left input addr env) :
    Layer term mark table right ty root log := by
  induction value with
  | neutral head => exact .neutral head
  | fn node domain path read result ih =>
    refine .fn node domain path read (fun site caller call arg => ih site caller call ?_ ?_)
    · exact fun ticket => agree _ (by rw [rank]; omega) _ _ (arg ticket)
    · exact fun input lt => agree input (by rw [rank]; omega)
  | con form path fields ih =>
    exact .con form path (fun index field found ticket => ih index field found ticket
      (fun input lt => agree input (Nat.lt_of_lt_of_le lt (form.bound found))))

def Real (term : Term) (mark : Mark) (table : Table) (ty : Ranked) : Addr → List Exit → Prop :=
  Layer term mark table (fun input => if _ : rank table input < rank table ty then
    Real term mark table input else fun _ _ => False) ty
termination_by rank table ty

def Below (term : Term) (mark : Mark) (table : Table) (ty : Ranked) : Meaning :=
  fun input => if rank table input < rank table ty then Real term mark table input else fun _ _ => False

theorem unfoldReal : Real term mark table ty root log ↔ Layer term mark table (Below term mark table ty) ty root log := by
  unfold Below; rw [Real]; simp only [dite_eq_ite]

theorem shift {parent : Ranked} (le : rank table ty ≤ rank table parent) :
    Layer term mark table (Below term mark table parent) ty root log ↔ Real term mark table ty root log := by
  rw [unfoldReal]
  constructor <;> intro value <;> apply value.change <;> intro input lt <;>
    simp [Below, lt, Nat.lt_of_lt_of_le lt le]

theorem Real.prepend {addr env} (value : Real term mark table ty addr env)
    (path : Route term mark (rank table ty) (down root log) (down addr env)) : Real term mark table ty root log := by
  apply unfoldReal.mpr
  cases unfoldReal.mp value with
  | neutral head => exact .neutral (head.prepend path)
  | fn node domain route read result => exact .fn node domain (path.join route) read result
  | con form route fields => exact .con form (path.join route) fields

variable {level count index later : Nat} {body head item : Term} {before after : List Term}

theorem smallQ : Small term mark level (qs count) := by simp [Small, SelfBool.Bounded, qs, tapeExits_replicate]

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

theorem smallReply {ticket : Exit} {size} (small : Small term mark level [.p ticket]) :
    Small term mark level (reply tag ticket size) := by
  simpa [Small, SelfBool.Bounded, reply, qs, tapeExits_append, tapeExits_replicate, tapeExits] using small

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
    simpa [Small, SelfBool.Bounded, qs, tapeExits_append, tapeExits_replicate] using small)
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

structure View (term : Term) (mark : Mark) (table : Table) (slot : Nat) (root : Addr) (log : List Exit)
    (layout : Layout) (tag : Nat) (types : List Ranked) (key : Exit) : Prop where
  found : table[slot]? = some layout
  row : layout.fields[tag]? = some types
  low : Small term mark 0 [.p key]
  answer : TapeEnv.Route term mark (rank table (.data slot)) (down root log (qs layout.fields.length))
    (up root log (reply tag key types.length))
  field : ∀ (index : Nat) ty, types[index]? = some ty → ∀ ticket, Small term mark (rank table ty) [.p ticket] →
    ∃ addr env, TapeEnv.Route term mark (rank table ty) (down root log (reply tag key index ++ [.p ticket]))
      (down addr env) ∧ Real term mark table ty addr env

theorem view (value : Real term mark table (.data slot) root log) :
    Neutral term mark (rank table (.data slot)) root log ∨
    ∃ layout tag types key, View term mark table slot root log layout tag types key := by
  cases unfoldReal.mp value with
  | neutral head => exact .inl head
  | @con _ _ _ target captured layout tag types args form path fields =>
    right
    refine ⟨_, _, _, form.key, form.found, form.row, form.low, ?_, ?_⟩
    · rw [form.size]
      exact (path.extend _ smallQ).join (form.answer.join (path.reverse.extend _ (smallReply form.low)))
    intro index ty entry ticket small
    have le := form.bound entry
    have len : args.length = index + 1 + (args.length - 1 - index) := by
      have lt := (List.getElem?_eq_some_iff.mp entry).choose
      have := form.size; omega
    have request : Small term mark (rank table ty) (reply tag form.key index ++ [.p ticket]) := by
      intro exit mem
      rw [tapeExits_append, List.mem_append] at mem
      exact mem.elim (small exit) (smallReply form.low exit)
    exact ⟨_, _, ((path.lowerTo le).extend _ request).join (form.field len small),
      (shift le).mp (fields index ty entry _)⟩

def Binding (term : Term) (mark : Mark) (table : Table) (ty : Ranked) (source : Addr) (log : List Exit) :=
  ∀ occ index saved, term.sub occ = some (.var index []) → binder occ index = .inr source →
    List.length saved = argDepth occ - argDepth source → Real term mark table ty occ (saved ++ log)

variable {key : Exit} {arms : List Term} {test : Term}

theorem View.bind (value : View term mark table slot (fnAt root arms.length) log layout tag types key)
    (node : term.sub root = some (arms.foldl Term.app test)) (width : arms.length = tag + 1 + later)
    (handlerNode : term.sub (armAt root later) = some (lambdas types.length body))
    (entry : types[index]? = some ty)
    (domain : (mark.binding (bodyAt index (armAt root later))).1 = rank table ty) :
    Binding term mark table ty (bodyAt index (armAt root later)) (key :: log) := by
  intro occ idx saved use bound depth
  let ticket := Exit.mk occ saved
  have small : Small term mark (rank table ty) [.p ticket] := by
    intro exit mem addr hit
    simp [tapeExits] at mem; subst exit
    simp [ticket, Exit.occ, binderOf, use, bound] at hit; subst addr; exact Nat.le_of_eq domain
  obtain ⟨addr, env, route, field⟩ := value.field index ty entry ticket small
  have lt := (List.getElem?_eq_some_iff.mp entry).choose
  rw [splitLams (index := index) (later := types.length - 1 - index) (by omega)] at handlerNode
  have start := jump (mark := mark) (level := rank table ty) (captured := key :: log) use bound depth
    (fun _ _ => Nat.le_of_eq domain.symm)
  have back := (through (mark := mark) (level := rank table ty) (log := key :: log) handlerNode).2.reverse.extend _ small
  have request : Small term mark (rank table ty) (.p key :: (qs index ++ [.p ticket])) := by
    have zero := raise value.low (Nat.zero_le (rank table ty))
    simp [Small, SelfBool.Bounded, qs, tapeExits, tapeExits_append, tapeExits_replicate] at small zero ⊢
    exact ⟨small, zero⟩
  have send := (partialAt (mark := mark) (level := rank table ty) (log := log) node width).extend _ request
  apply field.prepend
  have turn := (redirect (term := term) (mark := mark) (level := rank table ty) (ticket := key)
    (site := fnAt root later) (log := log)).reverse.extend (qs index ++ [.p ticket]) (by
      simpa [Small, SelfBool.Bounded, qs, tapeExits_append, tapeExits_replicate] using small)
  refine start.join (back.join (turn.join (send.join ?_)))
  simpa [pad, down, reply, ticket] using route

theorem View.openBranch (value : View term mark table slot (fnAt root arms.length) log layout tag types key)
    (node : term.sub root = some (arms.foldl Term.app test)) (width : arms.length = tag + 1 + later)
    (count : arms.length = layout.fields.length)
    (handlerNode : term.sub (armAt root later) = some (lambdas types.length body)) :
    TapeEnv.Route term mark (rank table (.data slot)) (down root log)
      (down (bodyAt types.length (armAt root later)) (key :: log)) := by
  have start := (spine (mark := mark) (level := rank table (.data slot)) (log := log) node).2
  have answer := value.answer
  rw [← count] at answer
  have low : Small term mark (rank table (.data slot)) (.p key :: qs types.length) := by
    simpa [Small, SelfBool.Bounded, tapeExits, qs, tapeExits_replicate] using
      raise value.low (Nat.zero_le (rank table (.data slot)))
  have back := (partialAt (mark := mark) (level := rank table (.data slot)) (log := log) node width).reverse.extend _ low
  exact start.join (answer.join (back.join ((redirect.extend _ smallQ).join (through handlerNode).2)))

theorem Neutral.applySpine {lower : Nat} (node : term.sub root = some (args.foldl Term.app head))
    (value : Neutral term mark level (fnAt root args.length) log) (le : lower ≤ level)
    (children : ∀ index, index < args.length → Reads term mark level
      (armAt root (args.length - 1 - index)) (.outside :: log)) : Neutral term mark lower root log := by
  cases value with
  | @head base ticket arity route earlier =>
    refine .head (base := base) (ticket := ticket) (arity := arity + args.length) ?_ ?_
    · have path := (spine (level := level) (mark := mark) (log := log) node).2.join
        (route.extend (qs args.length) smallQ)
      rw [show qs (arity + args.length) = qs arity ++ qs args.length from TapePath.Nullary.plus _ _]
      simpa [TapeEnv.pad, down, up] using path.lowerTo le
    intro index lt
    by_cases old : index < arity
    · exact earlier index old
    let offset := index - arity
    let later := args.length - 1 - offset
    have len : args.length = offset + 1 + later := by unfold later offset; omega
    have small : Small term mark level [.p .outside] := TapePath.Nullary.quietBound (by simp [QueryPrefix.Quiet, tapeExits])
    have rest : Small term mark level (qs offset ++ [.p .outside]) := by
      intro exit mem; simp [qs, tapeExits_append, tapeExits_replicate] at mem
      exact small exit mem
    have path := (route.reverse.extend _ rest).join
      (((partialAt (mark := mark) (level := level) (log := log) node len).reverse.extend _ small).join TapeEnv.redirect)
    apply children offset (by omega)
    rw [show index = arity + offset by unfold offset; omega]
    unfold Request
    rw [show qs (arity + offset) = qs arity ++ qs offset from TapePath.Nullary.plus _ _]
    simpa [TapeEnv.pad, TapeEnv.flip, down, up, armAt, later] using path

theorem Form.blocked {front} (form : Form term mark table slot root layout tag types args)
    (path : TapeEnv.Route term mark level (down [] [] front) (down root log)) :
    Blocked term mark front layout.fields.length := by
  intro num lt tail quiet
  have node := form.node
  change term.sub root = some (args.foldl Term.app (lambdas args.length
    (lambdas layout.fields.length (Formation.inner layout.fields.length tag args.length)))) at node
  have width : layout.fields.length = num + 1 + (layout.fields.length - 1 - num) := by omega
  rw [splitLams (body := Formation.inner layout.fields.length tag args.length) width] at node
  have start := (path.extend (qs num) smallQ).join (applyLams node)
  have ok : QueryPrefix.Quiet (.p .outside :: tail) := by
    intro exit mem; simp [tapeExits] at mem; exact mem.elim (quiet exit) id
  obtain ⟨ctor, _⟩ := spine (mark := mark) (level := 0) (log := log) node
  obtain ⟨handlers, _⟩ := through (mark := mark) (level := 0) (log := log) ctor
  obtain ⟨lam, _⟩ := through (mark := mark) (level := 0) (log := log) handlers
  rw [← List.append_assoc]
  exact (start.extend _ (TapePath.Nullary.quietBound ok)).predict (stopOutside lam)

theorem Layer.read {negative} (value : Layer term mark table negative ty root log) :
    Reads term mark (rank table ty) root log := by
  induction value with
  | neutral head => exact head.read
  | fn _ _ route read _ _ => exact fun front path => read front (path.join route)
  | @con slot root log target captured layout tag types args form route _ ih =>
    intro front start
    have path := start.join route
    refine .head (base := front ++ qs tag) (ticket := form.key) (arity := args.length) (form.blocked path) ?_ ?_
    · have exchange := (path.extend _ smallQ).join (form.answer.join (path.reverse.extend _ (smallReply form.low)))
      simpa [TapeEnv.pad, TapeEnv.flip, down, up, reply] using exchange.lowerTo (Nat.zero_le _)
    intro index lt
    have valid : index < types.length := by rw [form.size]; exact lt
    have entry := List.getElem?_eq_getElem valid
    have len : args.length = index + 1 + (args.length - 1 - index) := by omega
    have small : Small term mark (rank table types[index]) [.p .outside] :=
      TapePath.Nullary.quietBound (by simp [QueryPrefix.Quiet, tapeExits])
    have bound : Small term mark (rank table types[index]) (reply tag form.key index ++ [.p .outside]) := by
      intro exit mem
      rw [tapeExits_append, List.mem_append] at mem
      exact mem.elim (small exit) (smallReply form.low exit)
    apply ih index _ entry (form.fieldKey (args.length - 1 - index) .outside)
    simpa [Request, TapeEnv.pad, down, reply] using
      ((path.lowerTo (form.bound entry)).extend _ bound).join (form.field len small)

theorem Real.read (value : Real term mark table ty root log) : Reads term mark (rank table ty) root log :=
  (unfoldReal.mp value).read

theorem externalBinding {front} (path : TapeEnv.Route term mark level (down [] [] front) (down root log))
    (domain : (mark.binding root).1 = rank table ty) (le : rank table ty ≤ level) :
    Binding term mark table ty root log := by
  intro occ index saved node binding len
  have small : Small term mark level [.p ⟨occ, saved⟩] := by
    intro ticket mem addr hit
    simp [tapeExits] at mem; subst ticket
    simp [Exit.occ, binderOf, node, binding] at hit; subst addr; rw [domain]; exact le
  have route := (jump (captured := log) (level := rank table ty) node binding len
    (fun _ _ => Nat.le_of_eq domain.symm)).join ((path.reverse.extend _ small).lowerTo le)
  apply unfoldReal.mpr
  refine .neutral (.head (base := front) (ticket := ⟨occ, saved⟩) (arity := 0) ?_ (by intro index lt; omega))
  simpa [TapeEnv.pad, TapeEnv.flip, down, up, qs] using route

end LSL.Source.Scott.TapeData
