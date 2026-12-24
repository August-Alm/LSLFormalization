import Formalization.Environment

namespace LSL.Source.Scott.Environment.Formation

private theorem join {t first mid last} (left : PReach t first mid) (right : PReach t mid last) :
    PReach t first last := by
  induction left with
  | refl => exact right
  | head step _ ih => exact .head step (ih right)

def link (root : Addr) (later earlier : Nat) := bodyAt earlier (fnAt root later)

structure PathTo (t : Term) (root target : Addr) (term : Term) (earlier : Nat) : Prop where
  node : t.sub target = some term
  down : ∀ port, PReach t (atPos (.down root) (ask earlier port)) (atPos (.down target) port)
  up : ∀ port, PReach t (atPos (.up target) port) (atPos (.up root) (ask earlier port))

private theorem body_add (first rest : Nat) (root : Addr) :
    bodyAt (first + rest) root = bodyAt rest (bodyAt first root) := by
  induction first generalizing root with
  | zero => simp [bodyAt]
  | succ first ih => simp only [Nat.succ_add, bodyAt, ih]

private theorem lams_add (first rest : Nat) (term : Term) :
    lambdas (first + rest) term = lambdas first (lambdas rest term) := by
  induction first with
  | zero => simp [lambdas]
  | succ first ih => rw [Nat.succ_add, lambdas, ih]; rfl

theorem pathTo {t : Term} {root args earlier body}
    (node : t.sub root = some (List.foldl Term.app (lambdas args.length (lambdas earlier body)) args)) :
    PathTo t root (bodyAt earlier (link root args.length args.length)) body earlier := by
  have front := (descend node ⟨[], [], []⟩).1
  have mid := (enterFields front ⟨[], [], []⟩).1
  refine ⟨(enterFields mid ⟨[], [], []⟩).1, ?_, ?_⟩
  · intro port
    exact join (descend node (ask earlier port)).2
      (join (enterFields front (ask earlier port)).2 (enterFields mid port).2)
  · intro port
    exact join (leaveFields t _ earlier port) (join (leaveFields t _ args.length (ask earlier port))
      (ascend t root args.length (ask earlier port)))

theorem slotPath {t : Term} {root before value after body}
    (node : t.sub root = some (List.foldl Term.app (lambdas (before.length + 1 + after.length) body)
      (before ++ value :: after))) :
    PathTo t (.fn :: fnAt root after.length)
      (bodyAt before.length (fnAt (.fn :: fnAt root after.length) before.length))
      (.lam .o (lambdas after.length body)) 0 := by
  rw [List.foldl_append, List.foldl_cons] at node
  have app := (descend node ⟨[], [], []⟩).1
  have prev : t.sub (.fn :: fnAt root after.length) = some (before.foldl Term.app
      (lambdas before.length (.lam .o (lambdas after.length body)))) := by
    rw [show before.length + 1 + after.length = before.length + (after.length + 1) by omega,
      lams_add] at app
    change (t.sub (fnAt root after.length)).bind _ = _
    rw [app]; rfl
  exact pathTo (earlier := 0) (body := .lam .o (lambdas after.length body)) prev

def args (count size : Nat) := (List.range size).reverse.map fun index => Term.var (count + index) []
def inner (count tag size : Nat) := (args count size).foldl Term.app (.var (count - 1 - tag) [])
def hub (root : Addr) (count size : Nat) := bodyAt count (link root size size)
def headOcc (root : Addr) (count size : Nat) := fnAt (hub root count size) size
def handler (root : Addr) (tag size : Nat) := bodyAt tag (link root size size)
def fieldOcc (root : Addr) (count size later : Nat) := armAt (hub root count size) later
def slot (root : Addr) (index later : Nat) := bodyAt index (testAt root index later)

private theorem splitArgs (count index later : Nat) :
    ∃ pre post, args count (index + 1 + later) = pre ++ .var (count + later) [] :: post ∧
      pre.length = index ∧ post.length = later := by
  rw [show index + 1 + later = later.succ + index by omega]
  unfold args
  rw [List.range_add, List.range_succ, List.reverse_append, List.reverse_append,
    List.map_append, List.map_append]
  exact ⟨_, _, rfl, by simp, by simp⟩

private theorem fnFacts (root : Addr) (count index : Nat) :
    binder (fnAt root count) index = binder root index ∧ argDepth (fnAt root count) = argDepth root := by
  induction count with
  | zero => exact ⟨rfl, rfl⟩
  | succ count ih => simpa [fnAt, binder, argDepth] using ih

private theorem bodyFacts (root : Addr) (count index : Nat) :
    binder (bodyAt count root) (count + index) = binder root index ∧
      argDepth (bodyAt count root) = argDepth root := by
  induction count generalizing root index with
  | zero => simp [bodyAt]
  | succ count ih =>
    rw [show count + 1 + index = count + (index + 1) by omega]
    simpa [bodyAt, binder, argDepth] using ih (.body :: root) (index + 1)

private theorem boundAt (root : Addr) (early late : Nat) :
    binder (bodyAt (early + 1 + late) root) late = .inr (bodyAt early root) := by
  rw [body_add, body_add early 1]
  simpa [bodyAt, binder] using (bodyFacts (.body :: bodyAt early root) late 0).1

private theorem fnSplit (root : Addr) (early late : Nat) :
    fnAt root (early + 1 + late) = testAt root early late := by
  induction early with
  | zero => rw [Nat.add_comm 1 late]; rfl
  | succ early ih => rw [show early + 1 + 1 + late = (early + 1 + late) + 1 by omega, fnAt, ih]; rfl

theorem headFacts (root : Addr) (count tag size : Nat) (valid : tag < count) :
    binder (headOcc root count size) (count - 1 - tag) = .inr (handler root tag size) ∧
      argDepth (headOcc root count size) = argDepth (handler root tag size) := by
  unfold headOcc hub handler
  rw [(fnFacts _ _ _).1, (fnFacts _ _ 0).2, (bodyFacts _ count 0).2, (bodyFacts _ tag 0).2]
  refine ⟨?_, rfl⟩
  simpa [show tag + 1 + (count - 1 - tag) = count by omega] using
    boundAt (link root size size) tag (count - 1 - tag)

theorem fieldFacts (root : Addr) (count index later size : Nat) (eq : size = index + 1 + later) :
    binder (fieldOcc root count size later) (count + later) = .inr (slot root index later) ∧
      argDepth (fieldOcc root count size later) = argDepth (slot root index later) + 1 := by
  subst size
  unfold fieldOcc armAt hub link slot
  constructor
  · rw [binder, (fnFacts _ _ _).1, (bodyFacts _ _ _).1, fnSplit, boundAt]
  · rw [show ∀ addr, argDepth (.arg :: addr) = argDepth addr + 1 from by
          intro addr; simp [argDepth], (fnFacts _ _ 0).2, (bodyFacts _ count 0).2,
        (bodyFacts _ (index + 1 + later) 0).2, fnSplit, (bodyFacts _ index 0).2]

def token (root : Addr) (count size : Nat) : Exit := ⟨headOcc root count size, []⟩
def mark (addr : Addr) (port : Port) : Port := {port with hist := addr :: port.hist}

structure Setup (t : Term) (root : Addr) (count tag size : Nat) : Prop where
  path : PathTo t root (handler root tag size)
    (.lam .o (lambdas (count - 1 - tag) (inner count tag size))) tag
  body : t.sub (hub root count size) = some (inner count tag size)
  use : t.sub (headOcc root count size) = some (.var (count - 1 - tag) [])
  valid : tag < count

theorem setup {t : Term} {root count tag} {values : List Term} (valid : tag < count)
    (node : t.sub root = some (values.foldl Term.app (constructor count tag values.length))) :
    Setup t root count tag values.length := by
  change t.sub root = some (values.foldl Term.app (lambdas values.length
    (lambdas count (inner count tag values.length)))) at node
  have full := pathTo node
  have split : ∀ code, lambdas count code = lambdas tag (.lam .o (lambdas (count - 1 - tag) code)) := by
    intro code
    have eq := lams_add tag ((count - 1 - tag) + 1) code
    rw [show tag + ((count - 1 - tag) + 1) = count by omega] at eq
    exact eq
  rw [split] at node
  refine ⟨pathTo node, full.node, ?_, valid⟩
  have head := (descend (args := args count values.length) (head := .var (count - 1 - tag) [])
    full.node ⟨[], [], []⟩).1
  simpa only [headOcc, hub, args, List.length_map, List.length_reverse, List.length_range] using head

theorem Setup.resume {t root count tag size} (info : Setup t root count tag size)
    (port : Port) (active : List Addr)
    (pop : popNewest t (handler root tag size) active = some (headOcc root count size, port.hist)) :
    PReach t (atPos (.down root) (ask tag (request (token root count size) {port with hist := active})))
      (atPos (.up (headOcc root count size)) port) := by
  have hit : binderOf t (headOcc root count size) = some (handler root tag size) := by
    simp [binderOf, info.use, (headFacts root count tag size info.valid).1]
  refine join (info.path.down _) (.head ?_ .refl)
  simp [atPos, request, pstep, info.path.node, token, Exit.occ, Exit.saved, hit, pop]

theorem Setup.emit {t root count tag size} (info : Setup t root count tag size) (port : Port) :
    PReach t (atPos (.down (headOcc root count size)) port)
      (atPos (.up root) (ask tag (request (token root count size) (mark (headOcc root count size) port)))) := by
  obtain ⟨bound, depth⟩ := headFacts root count tag size info.valid
  refine .head ?_ (info.path.up _)
  simp [atPos, request, mark, token, pstep, info.use, bound, depth]

private theorem fieldNode {t root count tag size} (info : Setup t root count tag size)
    {index later} (eq : size = index + 1 + later) :
    t.sub (fieldOcc root count size later) = some (.var (count + later) []) := by
  obtain ⟨pre, post, split, _, len⟩ := splitArgs count index later
  have body := info.body
  unfold inner at body
  rw [(congrArg (args count) eq).trans split] at body
  simpa only [fieldOcc, len] using armSub body

private theorem relay {t root count tag size} (info : Setup t root count tag size)
    {index later} (eq : size = index + 1 + later) (ticket : Exit) (input output : Port)
    (route : Route t (fieldOcc root count size later) (armEnv ticket input) (armEnv ticket output)) :
    PReach t (atPos (.up (headOcc root count size)) (ask index (request ticket input)))
      (atPos (.down (headOcc root count size)) (ask index (request ticket output))) := by
  obtain ⟨pre, post, split, first, last⟩ := splitArgs count index later
  have body := info.body
  unfold inner at body
  rw [(congrArg (args count) eq).trans split, List.foldl_append, List.foldl_cons] at body
  have app := (descend body input).1
  rw [last] at app
  have prev : t.sub (.fn :: fnAt (hub root count size) later) =
      some (pre.foldl Term.app (.var (count - 1 - tag) [])) := by
    change (t.sub (fnAt (hub root count size) later)).bind _ = _
    rw [app]; rfl
  have back := (descend prev (request ticket output)).2
  rw [first] at back
  have addr : headOcc root count size = testAt (hub root count size) index later := by
    unfold headOcc
    exact (congrArg (fnAt _) eq).trans (fnSplit _ _ _)
  rw [addr]
  exact join (ascend t (.fn :: fnAt (hub root count size) later) index (request ticket input))
    (.head rfl (join route (.head rfl back)))

def child (root : Addr) (count size later : Nat) (ticket : Exit) (port : Port) :=
  argument (fieldOcc root count size later) [ticket] port

theorem load {t : Term} {root count tag} {before after : List Term} {value size ticket input output active}
    (valid : tag < count) (eq : size = before.length + 1 + after.length)
    (node : t.sub root = some ((before ++ value :: after).foldl Term.app (constructor count tag size)))
    (route : Route t (armAt root after.length) (child root count size after.length ticket input)
      {child root count size after.length ticket output with hist := active})
    (pop : popNewest t (slot root before.length after.length) active =
      some (fieldOcc root count size after.length, output.hist)) :
    Route t (fieldOcc root count size after.length) (armEnv ticket input) (armEnv ticket output) := by
  have len : (before ++ value :: after).length = size := by simp; omega
  have info : Setup t root count tag size := by
    rw [← len] at node ⊢
    exact setup valid node
  have path := slotPath (before := before) (value := value) (after := after)
    (body := lambdas count (inner count tag size)) (root := root) (t := t) (by
      rw [← eq]; exact node)
  obtain ⟨bound, depth⟩ := fieldFacts root count before.length after.length size eq
  refine capturedWith (saved := [ticket]) (input := input) (output := output) (active := active)
    (fieldNode info eq) bound path.node (by rw [depth]; simp) ?_ pop
  refine join (path.up (pushed (fieldOcc root count size after.length) [ticket] input)) ?_
  exact .head rfl (join route (.head rfl (path.down
    {pushed (fieldOcc root count size after.length) [ticket] output with hist := active})))

def reply (root : Addr) (count tag size index : Nat) (occ : Addr) (saved : List Exit) (output : Port) :=
  {fieldQuery tag index (token root count size) occ saved output with
    hist := headOcc root count size :: output.hist}

theorem field {t : Term} {root count tag} {before after : List Term} {value size occ saved input output active}
    (valid : tag < count) (eq : size = before.length + 1 + after.length)
    (node : t.sub root = some ((before ++ value :: after).foldl Term.app (constructor count tag size)))
    (outside : binderOf t occ ≠ some (handler root tag size))
    (route : Route t (armAt root after.length)
      (child root count size after.length ⟨occ, saved⟩ (mark occ input))
      {child root count size after.length ⟨occ, saved⟩ output with hist := active})
    (pop : popNewest t (slot root before.length after.length) active =
      some (fieldOcc root count size after.length, output.hist)) :
    Route t root (fieldQuery tag before.length (token root count size) occ saved
      (mark (headOcc root count size) input)) (reply root count tag size before.length occ saved output) := by
  have len : (before ++ value :: after).length = size := by simp; omega
  have info : Setup t root count tag size := by
    rw [← len] at node ⊢
    exact setup valid node
  have hit : binderOf t (headOcc root count size) = some (handler root tag size) := by
    simp [binderOf, info.use, (headFacts root count tag size valid).1]
  have body := load valid eq node route pop
  have mid := relay info eq ⟨occ, saved⟩ (mark occ input) output body
  refine join (info.resume (ask before.length (pushed occ saved input))
    (occ :: headOcc root count size :: input.hist) ?_) (join mid
      (info.emit (ask before.length (request ⟨occ, saved⟩ output))))
  simp [popNewest, outside, hit, ask, pushed]

private theorem skip {t binderAddr occ} (hit : binderOf t occ = some binderAddr)
    (prefixes rest : List Addr) (clear : ∀ addr ∈ prefixes, binderOf t addr ≠ some binderAddr) :
    popNewest t binderAddr (prefixes ++ occ :: rest) = some (occ, prefixes ++ rest) := by
  induction prefixes with
  | nil => simp [popNewest, hit]
  | cons addr more ih =>
    simp [popNewest, clear addr (by simp), ih (fun other mem => clear other (by simp [mem]))]

def RankLocal (t : Term) (rankOf : Addr → Nat) (childAddr : Addr) (fresh : List Addr) (level : Nat) :=
  ∀ addr ∈ fresh, ∀ binderAddr, binderOf t addr = some binderAddr →
    rankOf binderAddr = level → childAddr <:+ binderAddr

def Provenance (t : Term) (rankOf : Addr → Nat) (childAddr : Addr) (fresh : List Addr) (target : Addr) :=
  ∀ addr ∈ fresh, ∀ binderAddr, binderOf t addr = some binderAddr →
    rankOf binderAddr = rankOf target → childAddr <:+ binderAddr ∨ ¬ target <:+ addr

theorem RankLocal.provenance {t rankOf childAddr fresh target}
    (inside : RankLocal t rankOf childAddr fresh (rankOf target)) :
    Provenance t rankOf childAddr fresh target :=
  fun addr mem binderAddr hit tie => .inl (inside addr mem binderAddr hit tie)

theorem Provenance.exclude {t rankOf childAddr fresh target}
    (origin : Provenance t rankOf childAddr fresh target) (apart : ¬ childAddr <:+ target)
    {addr} (mem : addr ∈ fresh) : binderOf t addr ≠ some target := by
  intro hit
  have outside := (origin addr mem target hit rfl).resolve_left apart
  unfold binderOf at hit
  split at hit
  · split at hit
    · rename_i bound
      cases hit
      exact outside (binder_above bound).2.2
    · contradiction
  · contradiction

theorem childPopFrom {t root count tag size index later} (info : Setup t root count tag size)
    (eq : size = index + 1 + later) (fresh rest : List Addr)
    {rankOf : Addr → Nat}
    (inside : Provenance t rankOf (armAt root later) fresh (slot root index later)) :
    popNewest t (slot root index later) (fresh ++ fieldOcc root count size later :: rest) =
      some (fieldOcc root count size later, fresh ++ rest) := by
  apply skip (by simp [binderOf, fieldNode info eq, (fieldFacts root count index later size eq).1])
  intro addr mem
  apply inside.exclude _ mem
  rintro ⟨pre, suffix⟩
  have depth := congrArg argDepth suffix
  unfold slot testAt at depth
  rw [(bodyFacts _ _ 0).2, (fnFacts _ _ 0).2] at depth
  simp [armAt, argDepth, List.count_append] at depth
  omega

theorem childPopAt {t root count tag size index later} (info : Setup t root count tag size)
    (eq : size = index + 1 + later) (fresh rest : List Addr)
    {rankOf : Addr → Nat}
    (inside : RankLocal t rankOf (armAt root later) fresh (rankOf (slot root index later))) :
    popNewest t (slot root index later) (fresh ++ fieldOcc root count size later :: rest) =
      some (fieldOcc root count size later, fresh ++ rest) :=
  childPopFrom info eq fresh rest inside.provenance

theorem childPop {t root count tag size index later} (info : Setup t root count tag size)
    (eq : size = index + 1 + later) (fresh rest : List Addr)
    (inside : ∀ addr ∈ fresh, ∀ binderAddr, binderOf t addr = some binderAddr → armAt root later <:+ binderAddr) :
    popNewest t (slot root index later) (fresh ++ fieldOcc root count size later :: rest) =
      some (fieldOcc root count size later, fresh ++ rest) :=
  childPopAt info eq fresh rest (rankOf := fun _ => 0) (fun addr mem binder hit _ => inside addr mem binder hit)

private theorem askAdd (first rest : Nat) (port : Port) :
    ask (first + rest) port = ask first (ask rest port) := by
  induction first with
  | zero => simp [ask]
  | succ first ih =>
    have tapes := congrArg Port.tape ih
    simp only [ask] at tapes
    simp [Nat.succ_add, ask, List.replicate_succ, tapes]

theorem inspection {t : Term} {root count tag size} {values : List Term}
    (valid : tag < count) (len : values.length = size)
    (node : t.sub root = some (values.foldl Term.app (constructor count tag size))) (port : Port) :
    Route t root (inspect tag (count - (tag + 1)) port)
      (answer tag size (token root count size) (mark (headOcc root count size) port)) ∧
    Route t root (answer tag size (token root count size) (mark (headOcc root count size) port))
      (inspect tag (count - (tag + 1)) port) := by
  subst size
  have info := setup valid node
  have path := pathTo (body := inner count tag values.length) (earlier := count) node
  have eq : ask count port = inspect tag (count - (tag + 1)) port := by
    unfold inspect
    rw [← askAdd 1, ← askAdd, show tag + (1 + (count - (tag + 1))) = count by omega]
  have down := (descend (args := args count values.length) (head := .var (count - 1 - tag) [])
    info.body port).2
  rw [show (args count values.length).length = values.length by simp [args]] at down
  have hit : binderOf t (headOcc root count values.length) = some (handler root tag values.length) := by
    simp [binderOf, info.use, (headFacts root count tag values.length valid).1]
  rw [← eq]
  constructor
  · exact join (path.down port) (join down (info.emit (ask values.length port)))
  · refine join (info.resume (ask values.length port) (headOcc root count values.length :: port.hist) ?_)
      (join (ascend t _ values.length port) (path.up port))
    simp [popNewest, hit, ask]

private theorem compiled {decls : List DataDecl} {family decl tag types params fields library group fuel term}
    (lookup : decls[family]? = some decl) (layout : decl.constructors[tag]? = some types)
    (built : compile decls library (fuel + 1) group (.con family params tag fields) = some term) :
    ∃ values, fields.mapM (compile decls library fuel group) = some values ∧
      term = values.foldl Term.app (constructor decl.constructors.length tag fields.length) := by
  rw [compile.eq_def] at built
  cases eq : fields.mapM (compile decls library fuel group) with
  | none => simp [lookup, guard, eq] at built
  | some values =>
    refine ⟨values, rfl, ?_⟩
    simp [lookup, layout, guard, eq] at built
    split at built <;> first | cases built; rfl | cases built

theorem sourceInspection {decls : List DataDecl} {family decl tag types library group t root}
    (lookup : decls[family]? = some decl) (layout : decl.constructors[tag]? = some types)
    (params : List Ty) (fields : List Expr) (port : Port) :
    let size := fields.length
    let count := decl.constructors.length
    let query := inspect tag (count - (tag + 1)) port
    let result := answer tag size (token root count size) (mark (headOcc root count size) port)
    Implements decls library group (.con family params tag fields) t root query result ∧
    Implements decls library group (.con family params tag fields) t root result query := by
  have valid := (List.getElem?_eq_some_iff.mp layout).choose
  constructor <;> intro fuel term built node <;> cases fuel with
  | zero => cases built
  | succ fuel =>
    obtain ⟨values, eq, rfl⟩ := compiled lookup layout built
    first | exact (inspection valid (mappedLength eq) node port).1
          | exact (inspection valid (mappedLength eq) node port).2

theorem sourceFieldAt {decls : List DataDecl} {family decl tag types library group t root index expr}
  {fields : List Expr}
    {occ saved input output fresh rest}
    (lookup : decls[family]? = some decl) (layout : decl.constructors[tag]? = some types)
    (selected : fields[index]? = some expr) (params : List Ty)
    (outside : binderOf t occ ≠ some (handler root tag fields.length))
    (history : Port.hist output = fresh ++ rest)
    {rankOf : Addr → Nat}
    (inside : RankLocal t rankOf (armAt root (fields.length - (index + 1))) fresh
      (rankOf (slot root index (fields.length - (index + 1)))))
    (route : let count := decl.constructors.length
             let later := fields.length - (index + 1)
             Implements decls library group expr t (armAt root later)
               (child root count fields.length later ⟨occ, saved⟩ (mark occ input))
               {child root count fields.length later ⟨occ, saved⟩ output with
                 hist := fresh ++ fieldOcc root count fields.length later :: rest}) :
    let count := decl.constructors.length
    Implements decls library group (.con family params tag fields) t root
      (fieldQuery tag index (token root count fields.length) occ saved
        (mark (headOcc root count fields.length) input))
      (reply root count tag fields.length index occ saved output) := by
  intro count fuel term built node
  cases fuel with
  | zero => cases built
  | succ fuel =>
    obtain ⟨values, eq, rfl⟩ := compiled lookup layout built
    have valid : tag < count := (List.getElem?_eq_some_iff.mp layout).choose
    have len := mappedLength eq
    have info : Setup t root count tag fields.length := by
      rw [← len] at node ⊢
      exact setup valid node
    obtain ⟨before, value, after, rfl, code, first, last⟩ := mapAt selected eq
    have size : fields.length = before.length + 1 + after.length := by simp at len; omega
    dsimp only at route ⊢
    rw [← last] at route inside
    have run := route fuel value code (armSub node)
    rw [← first] at inside
    have pop := childPopAt info size fresh rest inside
    rw [← history] at pop
    rw [← first]
    exact field valid size node outside run pop

theorem sourceField {decls : List DataDecl} {family decl tag types library group t root index expr}
    {fields : List Expr} {occ saved input output fresh rest}
    (lookup : decls[family]? = some decl) (layout : decl.constructors[tag]? = some types)
    (selected : fields[index]? = some expr) (params : List Ty)
    (outside : binderOf t occ ≠ some (handler root tag fields.length))
    (history : Port.hist output = fresh ++ rest)
    (inside : ∀ addr ∈ fresh, ∀ binderAddr, binderOf t addr = some binderAddr →
      armAt root (fields.length - (index + 1)) <:+ binderAddr)
    (route : let count := decl.constructors.length
             let later := fields.length - (index + 1)
             Implements decls library group expr t (armAt root later)
               (child root count fields.length later ⟨occ, saved⟩ (mark occ input))
               {child root count fields.length later ⟨occ, saved⟩ output with
                 hist := fresh ++ fieldOcc root count fields.length later :: rest}) :
    let count := decl.constructors.length
    Implements decls library group (.con family params tag fields) t root
      (fieldQuery tag index (token root count fields.length) occ saved
        (mark (headOcc root count fields.length) input))
      (reply root count tag fields.length index occ saved output) :=
  sourceFieldAt lookup layout selected params outside history (rankOf := fun _ => 0)
    (fun addr mem binder hit _ => inside addr mem binder hit) route

def selector (call : Addr) (tag : Nat) := fnAt (.fn :: call) tag

private theorem separate (call : Addr) (tag size index later : Nat) :
    handler (selector call tag) tag size ≠ bodyAt index (.arg :: call) ∧
    ¬ armAt (selector call tag) later <:+ bodyAt index (.arg :: call) := by
  have depth : argDepth (handler (selector call tag) tag size) = argDepth call := by
    unfold handler link selector
    rw [(bodyFacts _ tag 0).2, (bodyFacts _ size 0).2, (fnFacts _ _ 0).2, (fnFacts _ _ 0).2]
    simp [argDepth]
  have crossed : argDepth (bodyAt index (.arg :: call)) = argDepth call + 1 := by
    rw [(bodyFacts _ index 0).2]; simp [argDepth]
  constructor
  · intro eq
    rw [eq] at depth
    omega
  · rintro ⟨pre, eq⟩
    have fnSuffix (addr : Addr) (num : Nat) : addr <:+ fnAt addr num := by
      induction num with
      | zero => exact ⟨[], rfl⟩
      | succ num ih => exact ih.trans (List.suffix_cons Dir.fn _)
    have bodySuffix (addr : Addr) (num : Nat) : addr <:+ bodyAt num addr := by
      induction num generalizing addr with
      | zero => exact ⟨[], rfl⟩
      | succ num ih => exact (List.suffix_cons Dir.body _).trans (ih _)
    obtain ⟨left, hl⟩ := (fnSuffix (Dir.fn :: call) tag).trans
      ((fnSuffix (selector call tag) later).trans (List.suffix_cons Dir.arg _))
    obtain ⟨right, hr⟩ := bodySuffix (Dir.arg :: call) index
    change left ++ (Dir.fn :: call) = armAt (selector call tag) later at hl
    rw [← hl, ← hr] at eq
    have impossible := congrArg List.reverse eq
    simp at impossible

theorem directPatternFrom {t : Term} {call count size occ saved varIndex rest input output}
    {earlier before after : List Term} {value : Term} {fresh : List Addr}
    (valid : earlier.length < count) (eq : size = before.length + 1 + after.length)
    (node : t.sub call = some (.app (earlier.foldl Term.app
      ((before ++ value :: after).foldl Term.app (constructor count earlier.length size)))
      (lambdas before.length (.lam .o rest))))
    (use : t.sub occ = some (.var varIndex []))
    (bound : binder occ varIndex = .inr (bodyAt before.length (.arg :: call)))
    (depth : List.length saved = argDepth occ - argDepth (bodyAt before.length (.arg :: call)))
    {rankOf : Addr → Nat}
    (stored : Provenance t rankOf (armAt (selector call earlier.length) after.length) fresh
      (slot (selector call earlier.length) before.length after.length))
    (patternLocal : Provenance t rankOf (armAt (selector call earlier.length) after.length) fresh
      (bodyAt before.length (.arg :: call)))
    (route : let root := selector call earlier.length
             Route t (armAt root after.length)
               (child root count size after.length ⟨occ, saved⟩ (mark occ input))
               {child root count size after.length ⟨occ, saved⟩ output with
                 hist := fresh ++ fieldOcc root count size after.length :: occ :: output.hist}) :
    let root := selector call earlier.length
    let wrap := fun port => under saved (armEnv (token root count size) (mark (headOcc root count size) port))
    Route t occ (wrap input) (wrap {output with hist := fresh ++ output.hist}) := by
  let root := selector call earlier.length
  have prev : t.sub (.fn :: call) = some (earlier.foldl Term.app
      ((before ++ value :: after).foldl Term.app (constructor count earlier.length size))) := by
    change (t.sub call).bind _ = _
    rw [node]; rfl
  have formed := (descend prev input).1
  have info : Setup t root count earlier.length size := by
    have len : (before ++ value :: after).length = size := by simp; omega
    rw [← len] at formed ⊢
    exact setup valid formed
  obtain ⟨distinct, disjoint⟩ := separate call earlier.length size before.length after.length
  have hit : binderOf t occ = some (bodyAt before.length (.arg :: call)) := by simp [binderOf, use, bound]
  have outside : binderOf t occ ≠ some (handler root earlier.length size) := by
    rw [hit]; exact fun same => distinct (Option.some.inj same).symm
  have pop := childPopFrom info eq fresh (occ :: output.hist) stored
  have query := field (input := input) (output := {output with hist := fresh ++ occ :: output.hist})
    (saved := saved) valid eq formed outside route pop
  refine pattern (input := mark (headOcc root count size) input)
    (output := mark (headOcc root count size) {output with hist := fresh ++ output.hist})
    (token := token root count size) (active := headOcc root count size :: (fresh ++ occ :: output.hist))
    node use bound depth query ?_
  have other : binderOf t (headOcc root count size) ≠ some (bodyAt before.length (.arg :: call)) := by
    simp [binderOf, info.use, (headFacts root count earlier.length size valid).1, show
      handler root earlier.length size ≠ bodyAt before.length (.arg :: call) from distinct]
  have clear := skip hit fresh output.hist (fun _ mem => patternLocal.exclude disjoint mem)
  simp [popNewest, other, clear, mark]

theorem directPatternAt {t : Term} {call count size occ saved varIndex rest input output}
    {earlier before after : List Term} {value : Term} {fresh : List Addr}
    (valid : earlier.length < count) (eq : size = before.length + 1 + after.length)
    (node : t.sub call = some (.app (earlier.foldl Term.app
      ((before ++ value :: after).foldl Term.app (constructor count earlier.length size)))
      (lambdas before.length (.lam .o rest))))
    (use : t.sub occ = some (.var varIndex []))
    (bound : binder occ varIndex = .inr (bodyAt before.length (.arg :: call)))
    (depth : List.length saved = argDepth occ - argDepth (bodyAt before.length (.arg :: call)))
    {rankOf : Addr → Nat}
    (stored : RankLocal t rankOf (armAt (selector call earlier.length) after.length) fresh
      (rankOf (slot (selector call earlier.length) before.length after.length)))
    (patternLocal : RankLocal t rankOf (armAt (selector call earlier.length) after.length) fresh
      (rankOf (bodyAt before.length (.arg :: call))))
    (route : let root := selector call earlier.length
             Route t (armAt root after.length)
               (child root count size after.length ⟨occ, saved⟩ (mark occ input))
               {child root count size after.length ⟨occ, saved⟩ output with
                 hist := fresh ++ fieldOcc root count size after.length :: occ :: output.hist}) :
    let root := selector call earlier.length
    let wrap := fun port => under saved (armEnv (token root count size) (mark (headOcc root count size) port))
    Route t occ (wrap input) (wrap {output with hist := fresh ++ output.hist}) :=
  directPatternFrom valid eq node use bound depth stored.provenance patternLocal.provenance route

theorem directPattern {t : Term} {call count size occ saved varIndex rest input output}
    {earlier before after : List Term} {value : Term} {fresh : List Addr}
    (valid : earlier.length < count) (eq : size = before.length + 1 + after.length)
    (node : t.sub call = some (.app (earlier.foldl Term.app
      ((before ++ value :: after).foldl Term.app (constructor count earlier.length size)))
      (lambdas before.length (.lam .o rest))))
    (use : t.sub occ = some (.var varIndex []))
    (bound : binder occ varIndex = .inr (bodyAt before.length (.arg :: call)))
    (depth : List.length saved = argDepth occ - argDepth (bodyAt before.length (.arg :: call)))
    (inside : ∀ addr ∈ fresh, ∀ binderAddr, binderOf t addr = some binderAddr →
      armAt (selector call earlier.length) after.length <:+ binderAddr)
    (route : let root := selector call earlier.length
             Route t (armAt root after.length)
               (child root count size after.length ⟨occ, saved⟩ (mark occ input))
               {child root count size after.length ⟨occ, saved⟩ output with
                 hist := fresh ++ fieldOcc root count size after.length :: occ :: output.hist}) :
    let root := selector call earlier.length
    let wrap := fun port => under saved (armEnv (token root count size) (mark (headOcc root count size) port))
    Route t occ (wrap input) (wrap {output with hist := fresh ++ output.hist}) :=
  directPatternAt valid eq node use bound depth (rankOf := fun _ => 0)
    (fun addr mem binder hit _ => inside addr mem binder hit)
    (fun addr mem binder hit _ => inside addr mem binder hit) route

theorem secondByFormation (left unused right : Term) (tail older) :
    Route (Projection.term left unused right) [] ⟨.q :: .q :: tail, [], older⟩
      ⟨.p ⟨Projection.result, []⟩ :: tail, [], Projection.result :: older⟩ := by
  let root : Addr := [.fn, .fn, .fn]
  let addr : Addr := .arg :: root
  let occ : Addr := [.body, .body, .arg, .fn]
  let input : Port := ⟨[.q, .q], [], []⟩
  let output : Port := ⟨[.p ⟨Projection.result, []⟩], [], [Projection.result]⟩
  let ambient := Projection.term left unused right
  have formed : ambient.sub root = some ([unused, constructor 2 0 0].foldl Term.app (constructor 3 1 2)) := rfl
  have bit : ambient.sub addr = some (([] : List Term).foldl Term.app (constructor 2 0 0)) := rfl
  have outer := inspection (t := ambient) (root := root) (count := 3) (tag := 1) (size := 2)
    (values := [unused, constructor 2 0 0]) (by decide) rfl formed
  have innerBit := inspection (t := ambient) (root := addr) (count := 2) (tag := 0) (size := 0)
    (values := []) (by decide) rfl bit
  suffices base : Route ambient [] input output from base.frame tail older
  refine selectedBody (test := Projection.selector unused) (before := [left]) (after := [right])
    (arity := 2) (body := .var 0 []) (token := token root 3 2)
    (entered := mark (headOcc root 3 2) input) (leaving := mark (headOcc root 3 2) output)
    rfl (outer input).1 ?_ (outer output).2
  refine directPattern (t := ambient) (call := [.fn]) (earlier := [left]) (count := 3) (size := 2)
    (before := [unused]) (after := []) (value := constructor 2 0 0) (rest := .var 0 [])
    (occ := occ) (varIndex := 0) (saved := []) (input := input) (fresh := [Projection.result])
    (output := ⟨output.tape, [], []⟩) (show 1 < 3 by decide) rfl rfl rfl rfl rfl ?_ ?_
  · intro entry mem binderAddr bound
    obtain rfl := List.mem_singleton.mp mem
    have hit : binderOf ambient Projection.result = some addr := rfl
    cases hit.symm.trans bound
    exact ⟨[], rfl⟩
  · exact (innerBit
      ⟨[], [⟨fieldOcc root 3 2 0, [⟨occ, []⟩]⟩], [fieldOcc root 3 2 0, occ]⟩).1

end LSL.Source.Scott.Environment.Formation
