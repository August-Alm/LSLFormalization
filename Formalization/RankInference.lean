import Formalization.RankTypes

/-!
# Inferring a ranking of a closed simply typed term

The compiler numbers the arrow of each lambda, then its parameter type, then its body.
Variable uses refer back to their binder's nodes. Crossing an argument records a lower
bound on each local, but only a use of that local emits the corresponding edges.
-/

namespace LSL.Ranks

structure Entry where
  ty : Shape
  isLocal : Bool
  guards : List Nat := []

def Entry.cross (node : Nat) (entry : Entry) : Entry :=
  if entry.isLocal then { entry with guards := node :: entry.guards } else entry

def Entry.edges (entry : Entry) : List Edge :=
  entry.guards.map fun node => ⟨entry.ty.root, node, false⟩

def Entry.read (val : Val) (entry : Entry) : Bind :=
  ⟨entry.ty.read val, if entry.guards.all (fun node => val node ≤ val entry.ty.root)
    then zoneOf entry.isLocal else .hid⟩

def Context (val : Val) (env : List Entry) (ctx : List Bind) : Prop :=
  env.map (Entry.read val) = ctx ∧ ∀ entry ∈ env, Solves entry.ty.rules val

theorem Entry.visible {val : Val} {entry : Entry} :
    (entry.read val).zone ≠ .hid ↔ Solves entry.edges val := by
  cases entry with
  | mk ty isLocal guards =>
    cases isLocal <;> simp [read, zoneOf, edges, Solves, Edge.Holds, Edge.gap, List.all_eq_true]

theorem Context.bind {val env ctx} (h : Context val env ctx) {dom ty}
    (hd : Shape.Realizes val dom ty) (mode : Bool) :
    Context val (⟨dom, mode, []⟩ :: env) (⟨ty, zoneOf mode⟩ :: ctx) := by
  refine ⟨by simp [Entry.read, hd.2, h.1], ?_⟩
  intro entry mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact hd.1
  · exact h.2 _ tail

theorem Context.cross {val env ctx} (h : Context val env ctx) (node : Nat) :
    Context val (env.map (Entry.cross node)) (hide (val node) ctx) := by
  constructor
  · rw [← h.1, hide, List.map_map, List.map_map]
    apply List.map_congr_left
    intro entry mem
    have rank := Shape.rank_read (h.2 entry mem)
    cases entry with
    | mk ty isLocal guards =>
      change (ty.read val).rank = val ty.root at rank
      have lower : val ty.root < val node ↔ ¬ val node ≤ val ty.root := by omega
      cases check : guards.all (fun x => decide (val x ≤ val ty.root)) <;>
        by_cases bound : val node ≤ val ty.root <;> cases isLocal <;>
        simp [Function.comp, Entry.cross, Entry.read, zoneOf, rank, check, lower, bound,
          -List.all_eq_true]
  · intro entry mem
    obtain ⟨original, hm, rfl⟩ := List.mem_map.mp mem
    unfold Entry.cross
    split <;> exact h.2 original hm

structure Plan where
  ty : Shape
  edges : List Edge
  build : Val → Term

def reject : Plan := ⟨.base 0, impossible, fun _ => .var 0 []⟩

def slots : Term → Nat
  | .var .. => 0
  | .lam ann body => 1 + Shape.slots ann.dom + slots body
  | .app fn arg => slots fn + slots arg

def lambdaPlan (node : Nat) (dom : Shape) (body : Plan) : Plan :=
  ⟨.arrow node dom body.ty, Shape.bounds node dom body.ty ++ dom.rules ++ body.edges,
    fun val => .lam ⟨dom.read val, val node - max (val dom.root + 1) (val body.ty.root)⟩
      (body.build val)⟩

def appPlan (fn arg : Plan) : Plan :=
  match fn.ty with
  | .base _ => reject
  | .arrow _ dom cod =>
    ⟨cod, fn.edges ++ arg.edges ++ dom.unify arg.ty, fun val => .app (fn.build val) (arg.build val)⟩

def Shape.domain : Shape → Shape
  | .base node => .base node
  | .arrow _ dom _ => dom

def compile : Term → Bool → List Entry → Nat → Plan
  | .var index path, _, env, _ =>
    match env[index]? with
    | none => reject
    | some entry => ⟨entry.ty, entry.edges, fun _ => .var index path⟩
  | .lam ann body, mode, env, start =>
    let dom := Shape.fresh ann.dom (start + 1)
    lambdaPlan start dom (compile body mode (⟨dom, mode, []⟩ :: env) (start + 1 + Shape.slots ann.dom))
  | .app fn arg, mode, env, start =>
    let left := compile fn mode env start
    appPlan left (compile arg true (env.map (Entry.cross left.ty.domain.root)) (start + slots fn))

theorem Shape.read_fresh (val : Val) (ty : Ty) (start : Nat) :
    ((Shape.fresh ty start).read val).unrank = ty.unrank := by
  induction ty generalizing start with
  | base => rfl
  | arrow a b extra iha ihb => simp only [fresh, read, Ty.unrank, iha, ihb]

def Correct (val : Val) (mode : Bool) (ctx : List Bind) (term : Term) (plan : Plan) : Prop :=
  Solves plan.edges val → Solves plan.ty.rules val ∧
    (plan.build val).unrank = term.unrank ∧ LS mode ctx (plan.build val) (plan.ty.read val)

private theorem app_correct {val mode ctx fn arg left right}
    (hf : Correct val mode ctx fn left)
    (ha : Correct val true (hide (val left.ty.domain.root) ctx) arg right) :
    Correct val mode ctx (.app fn arg) (appPlan left right) := by
  obtain ⟨ty, edges, build⟩ := left
  cases ty with
  | base => simp [Correct, appPlan, reject]
  | arrow node dom cod =>
    intro sol
    simp only [appPlan, solves_append] at sol
    obtain ⟨valid, sameFn, typedFn⟩ := hf sol.1.1
    obtain ⟨va, sameArg, typedArg⟩ := ha sol.1.2
    simp only [Shape.rules, solves_append] at valid
    have eq := (Shape.unify_iff valid.1.2 va).mp sol.2
    have same := congr (congrArg Term.app sameFn) sameArg
    refine ⟨valid.2, same, ?_⟩
    change LS true (hide (val dom.root) ctx) _ _ at typedArg
    rw [← eq, ← Shape.rank_read valid.1.2] at typedArg
    exact LS.app typedFn typedArg

theorem compile_sound (term : Term) (mode : Bool) (env : List Entry) (start : Nat)
    {val ctx} (context : Context val env ctx) : Correct val mode ctx term (compile term mode env start) := by
  induction term generalizing mode env start ctx with
  | var index path =>
    rw [compile]
    cases lookup : env[index]? with
    | none => simp [Correct, reject]
    | some entry =>
      intro sol
      refine ⟨context.2 entry (List.mem_of_getElem? lookup), rfl, ?_⟩
      exact LS.var (b := entry.read val) (by rw [← context.1]; simp [lookup]) (Entry.visible.mpr sol)
  | lam ann body ih =>
    intro sol
    simp only [compile, lambdaPlan, solves_append] at sol
    obtain ⟨valid, same, typed⟩ := ih mode _ (start + 1 + Shape.slots ann.dom)
      (context.bind ⟨sol.1.2, rfl⟩ mode) sol.2
    refine ⟨?_, ?_, LS.lam typed⟩
    · simp only [compile, lambdaPlan, Shape.rules, solves_append]
      exact ⟨sol.1, valid⟩
    · simp only [compile, lambdaPlan, Term.unrank, Shape.read_fresh, same]
  | app fn arg ihf iha =>
    rw [compile]
    exact app_correct (ihf mode env start context) (iha true _ _ (context.cross _))

private theorem slots_unrank (ty : Ty) : Shape.slots ty.unrank = Shape.slots ty := by
  induction ty <;> simp_all [Ty.unrank, Ty.arr, Ty.o, Shape.slots]

private theorem fresh_unrank (ty : Ty) (start : Nat) :
    Shape.fresh ty.unrank start = Shape.fresh ty start := by
  induction ty generalizing start <;>
    simp_all [Ty.unrank, Ty.arr, Ty.o, Shape.fresh, slots_unrank]

def Represents (val : Val) (plan : Plan) (ty : Ty) : Prop :=
  Solves plan.edges val ∧ Shape.Realizes val plan.ty ty

private theorem app_complete {val left right a b extra}
    (hf : Represents val left (.arrow a b extra))
    (ha : val left.ty.domain.root = a.rank → Represents val right a) :
    Represents val (appPlan left right) b := by
  obtain ⟨ty, edges, build⟩ := left
  cases ty with
  | base => simp [Represents, Shape.Realizes, Shape.read] at hf
  | arrow node dom cod =>
    obtain ⟨sol, valid, eq⟩ := hf
    simp only [Shape.rules, solves_append] at valid
    simp only [Shape.read, Ty.arrow.injEq] at eq
    have hd : Shape.Realizes val dom a := ⟨valid.1.2, eq.1⟩
    obtain ⟨argSol, argValid, argEq⟩ := ha hd.rank.symm
    have links := (Shape.unify_iff hd.1 argValid).mpr (hd.2.trans argEq.symm)
    simp only [Represents, appPlan, solves_append]
    exact ⟨⟨⟨sol, argSol⟩, links⟩, valid.2, eq.2.1⟩

theorem compile_complete {mode ctx term ty} (typed : LS mode ctx term ty) :
    ∃ values : List Nat, values.length = slots term.unrank ∧
      ∀ (val : Val) (env : List Entry) (start : Nat), Context val env ctx → Assigned val start values →
        Represents val (compile term.unrank mode env start) ty := by
  induction typed with
  | @var mode ctx index path bind lookup visible =>
    refine ⟨[], rfl, ?_⟩
    intro val env start context _
    rw [← context.1, List.getElem?_map, Option.map_eq_some_iff] at lookup
    obtain ⟨entry, mem, rfl⟩ := lookup
    simp only [Term.unrank, compile, mem]
    exact ⟨Entry.visible.mp visible, context.2 entry (List.mem_of_getElem? mem), rfl⟩
  | @lam mode ctx ann b body _ ih =>
    obtain ⟨xs, len, realize⟩ := ih
    refine ⟨(Ty.arrow ann.dom b ann.extra).rank :: (Shape.values ann.dom ++ xs), ?_, ?_⟩
    · simp only [List.length_cons, List.length_append, Shape.values_length, len,
        Term.unrank, slots, slots_unrank]
      omega
    intro val env start context assigned
    obtain ⟨eq, rest⟩ := assigned.cons
    obtain ⟨domRanks, bodyRanks⟩ := rest.split
    rw [Shape.values_length] at bodyRanks
    have hd := Shape.fresh_realizes ann.dom _ domRanks
    obtain ⟨sol, hb⟩ := realize val _ _ (context.bind hd mode) bodyRanks
    have arrow := Shape.realize_arrow hd hb eq
    have valid := arrow.1
    simp only [Shape.rules, solves_append] at valid
    simp only [Term.unrank, compile, slots_unrank, fresh_unrank, Represents, lambdaPlan, solves_append]
    exact ⟨⟨valid.1, sol⟩, arrow⟩
  | @app mode ctx a b fn arg extra _ _ ihf iha =>
    obtain ⟨xs, lenF, realizeFn⟩ := ihf
    obtain ⟨ys, lenA, realizeArg⟩ := iha
    refine ⟨xs ++ ys, by simp only [List.length_append, lenF, lenA, Term.unrank, slots], ?_⟩
    intro val env start context assigned
    obtain ⟨left, right⟩ := assigned.split
    rw [lenF] at right
    simp only [Term.unrank, compile]
    refine app_complete (realizeFn val env start context left) ?_
    intro eq
    exact realizeArg val _ _ (by rw [← eq]; exact context.cross _) right

end LSL.Ranks

namespace LSL

open Ranks

/-- Infer a rank-safe decoration of the given simple annotations, ignoring any input ranks. -/
def inferRanks (term : Term) : Option (Term × Ty) :=
  let plan := Ranks.compile term.unrank false [] 0
  (solve plan.edges).map fun val => (plan.build val, plan.ty.read val)

theorem inferRanks_sound {term ranked : Term} {ty : Ty}
    (found : inferRanks term = some (ranked, ty)) :
    ranked.unrank = term.unrank ∧ RankSafe ranked ty := by
  unfold inferRanks at found
  obtain ⟨val, sol, eq⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  obtain ⟨_, same, typed⟩ := Ranks.compile_sound term.unrank false [] 0
    (ctx := []) (val := val) ⟨rfl, by simp⟩ (solve_sound sol)
  have reset (t : Term) : t.unrank.unrank = t.unrank := by
    have resetTy (a : Ty) : a.unrank.unrank = a.unrank := by
      induction a <;> simp_all [Ty.unrank, Ty.arr, Ty.o]
    induction t <;> simp_all [Term.unrank]
  exact ⟨same.trans (reset term), typed⟩

theorem inferRanks_complete {term : Term} (safe : AdmitsRanking term) :
    ∃ result, inferRanks term = some result := by
  obtain ⟨ranked, ty, same, cert⟩ := safe
  obtain ⟨xs, _, realize⟩ := Ranks.compile_complete cert
  let val : Val := fun index => xs[index]?.getD 0
  have assigned : Assigned val 0 xs := by
    intro i n hi
    simp [val, hi]
  have rep := realize val [] 0 ⟨rfl, by simp⟩ assigned
  obtain ⟨solution, solved⟩ := solve_complete rep.1
  unfold inferRanks
  rw [← same]
  simp [solved]

theorem inferRanks_iff {term : Term} : (inferRanks term).isSome = true ↔ AdmitsRanking term := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨ranked, ty⟩, found⟩
    exact ⟨ranked, ty, inferRanks_sound found⟩
  · exact inferRanks_complete

theorem inferRanks_none_iff {term : Term} : inferRanks term = none ↔ ¬ AdmitsRanking term := by
  rw [← inferRanks_iff]
  cases inferRanks term <;> simp

end LSL
