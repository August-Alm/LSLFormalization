import Formalization.LSL

/-!
# Source calculus: finite certificates for ranked instances

Type parameters and term variables have separate de Bruijn indices. A data
occurrence names a slot in a finite layout table, so a recursive field can
refer to exactly the same ranked type without unfolding it.
-/

namespace LSL.Source

inductive Ty where
  | base
  | param (index : Nat)
  | arr (dom cod : Ty)
  | data (family : Nat) (args : List Ty)
  deriving Repr

structure DataDecl where
  arity : Nat
  constructors : List (List Ty)

inductive Ranked where
  | base (rank : Nat)
  | arr (dom cod : Ranked) (extra : Nat := 0)
  | data (slot : Nat)
  deriving DecidableEq, Repr

structure Layout where
  family : Nat
  args : List Ranked
  rank : Nat
  fields : List (List Ranked)

abbrev Table := List Layout

def rank (table : Table) : Ranked → Nat
  | .base value => value
  | .arr dom cod extra => max (rank table dom + 1) (rank table cod) + extra
  | .data slot => (table[slot]?.map Layout.rank).getD 0

def Valid (table : Table) : Ranked → Prop
  | .base _ => True
  | .arr dom cod _ => Valid table dom ∧ Valid table cod
  | .data slot => slot < table.length

inductive PairwiseOn {α β : Type} (rel : α → β → Prop) : List α → List β → Prop where
  | nil : PairwiseOn rel [] []
  | cons {a b as bs} : rel a b → PairwiseOn rel as bs → PairwiseOn rel (a :: as) (b :: bs)

mutual
  inductive Fits (table : Table) (params : List Ranked) : Ty → Ranked → Prop where
    | base {value} : Fits table params .base (.base value)
    | param {index ty} : params[index]? = some ty → Fits table params (.param index) ty
    | arr {a b dom cod extra} : Fits table params a dom → Fits table params b cod →
        Fits table params (.arr a b) (.arr dom cod extra)
    | data {family args slot layout} : table[slot]? = some layout → layout.family = family →
        FitsArgs table params args layout.args → Fits table params (.data family args) (.data slot)

  inductive FitsArgs (table : Table) (params : List Ranked) : List Ty → List Ranked → Prop where
    | nil : FitsArgs table params [] []
    | cons {a b as bs} : Fits table params a b → FitsArgs table params as bs →
        FitsArgs table params (a :: as) (b :: bs)
end

def Stored (table : Table) (layout : Layout) : Prop :=
  ∀ fields ∈ layout.fields, ∀ field ∈ fields, rank table field ≤ layout.rank

def TableOK (decls : List DataDecl) (table : Table) : Prop :=
  ∀ layout ∈ table, ∃ decl, decls[layout.family]? = some decl ∧
    decl.arity = layout.args.length ∧ (∀ arg ∈ layout.args, Valid table arg) ∧
    PairwiseOn (FitsArgs table layout.args) decl.constructors layout.fields ∧ Stored table layout

theorem no_negative_self {table : Table} {slot : Nat} {layout : Layout}
    (found : table[slot]? = some layout) (stored : Stored table layout)
    {fields} (ctor : fields ∈ layout.fields) {result extra} :
    Ranked.arr (.data slot) result extra ∉ fields := by
  intro mem
  have bound := stored fields ctor _ mem
  simp [rank, found] at bound
  omega

inductive Expr where
  | var (index : Nat)
  | ref (group member : Nat) (args : List Ty)
  | recur (member : Nat)
  | lam (dom : Ty) (body : Expr)
  | app (fn arg : Expr)
  | bind (ty : Ty) (value body : Expr)
  | con (family : Nat) (args : List Ty) (tag : Nat) (fields : List Expr)
  | casesOnData (scrutinee : Expr) (result : Ty) (branches : List Expr) (family : Nat := 0)
  deriving Repr

structure Definition where
  signature : Ty
  body : Expr

structure Group where
  arity : Nat
  members : List Definition

abbrev Imports := Nat → Nat → List Ranked → Ranked → Prop
abbrev Context := List (Ranked × Zone)

structure Scope where
  table : Table
  params : List Ranked
  recursive : List Ranked
  imports : Imports

def restrict (table : Table) (threshold : Ranked) (ctx : Context) : Context :=
  ctx.map fun (ty, zone) =>
    if zone = .loc ∧ rank table ty < rank table threshold then (ty, .hid) else (ty, zone)

def branchContext (table : Table) (result : Ranked) (fields : List Ranked) (ctx : Context) : Context :=
  fields.reverse.map (fun ty => (ty, .loc)) ++ restrict table result ctx

mutual
  inductive Checks (scope : Scope) : Bool → Context → Expr → Ranked → Prop where
    | var {mode ctx index ty zone} : ctx[index]? = some (ty, zone) → zone ≠ .hid →
        Checks scope mode ctx (.var index) ty
    | ref {mode ctx group member args types ty} : FitsArgs scope.table scope.params args types →
        scope.imports group member types ty → Checks scope mode ctx (.ref group member args) ty
    | recur {mode ctx member ty} : scope.recursive[member]? = some ty →
        Checks scope mode ctx (.recur member) ty
    | lam {mode ctx ann dom body cod extra} : Fits scope.table scope.params ann dom →
        Checks scope mode ((dom, zoneOf mode) :: ctx) body cod →
        Checks scope mode ctx (.lam ann body) (.arr dom cod extra)
    | app {mode ctx fn arg dom cod extra} : Checks scope mode ctx fn (.arr dom cod extra) →
        Checks scope true (restrict scope.table dom ctx) arg dom →
        Checks scope mode ctx (.app fn arg) cod
    | bind {mode ctx ann value body ty result} : Fits scope.table scope.params ann ty →
        Checks scope true (restrict scope.table ty ctx) value ty →
        Checks scope mode ((ty, zoneOf mode) :: ctx) body result →
        Checks scope mode ctx (.bind ann value body) result
    | con {mode ctx family args tag fields slot layout types} :
        scope.table[slot]? = some layout → layout.family = family →
        FitsArgs scope.table scope.params args layout.args → layout.fields[tag]? = some types →
        Fields scope ctx fields types → Checks scope mode ctx (.con family args tag fields) (.data slot)
    | cases {mode ctx scrutinee ann branches slot layout result family} :
        Checks scope mode ctx scrutinee (.data slot) → scope.table[slot]? = some layout →
        layout.family = family → Fits scope.table scope.params ann result →
        Branches scope ctx result branches layout.fields →
        (bound : rank scope.table result ≤ rank scope.table (.data slot) := by decide) →
        Checks scope mode ctx (.casesOnData scrutinee ann branches family) result

  inductive Fields (scope : Scope) : Context → List Expr → List Ranked → Prop where
    | nil {ctx} : Fields scope ctx [] []
    | cons {ctx value rest ty types} : Checks scope true (restrict scope.table ty ctx) value ty →
        Fields scope ctx rest types → Fields scope ctx (value :: rest) (ty :: types)

  inductive Branches (scope : Scope) : Context → Ranked → List Expr → List (List Ranked) → Prop where
    | nil {ctx result} : Branches scope ctx result [] []
    | cons {ctx result branch rest fields constructors} :
        Checks scope true (branchContext scope.table result fields ctx) branch result →
        Branches scope ctx result rest constructors →
        Branches scope ctx result (branch :: rest) (fields :: constructors)
end

def Instance (table : Table) (imports : Imports) (group : Group)
    (params interface : List Ranked) : Prop :=
  params.length = group.arity ∧ (∀ arg ∈ params, Valid table arg) ∧
  PairwiseOn (fun member ty => Fits table params member.signature ty ∧
    Checks ⟨table, params, interface, imports⟩ true [] member.body ty) group.members interface

def noImports : Imports := fun _ _ _ _ => False

/-- Newest group first. Each group sees only its predecessors and its own recursive interface. -/
def exports (table : Table) : List Group → Imports
  | [] => noImports
  | group :: older => fun index member params ty =>
    match index with
    | 0 => ∃ interface, Instance table (exports table older) group params interface ∧
        interface[member]? = some ty
    | index + 1 => exports table older index member params ty

def Admits (decls : List DataDecl) (library : List Group) (main : Expr) (result : Ty) : Prop :=
  ∃ table ty, TableOK decls table ∧ Fits table [] result ty ∧
    Checks ⟨table, [], [], exports table library⟩ false [] main ty

theorem recursive_unique {scope mode ctx mode' ctx' member a b}
    (left : Checks scope mode ctx (.recur member) a)
  (right : Checks scope mode' ctx' (.recur member) b) : a = b := by
  cases left with
  | recur first =>
    cases right with
    | recur second => exact Option.some.inj (first.symm.trans second)

theorem variable_unique {scope mode ctx index a b}
    (left : Checks scope mode ctx (.var index) a)
    (right : Checks scope mode ctx (.var index) b) : a = b := by
  cases left with
  | var first _ =>
    cases right with
    | var second _ => exact congrArg Prod.fst (Option.some.inj (first.symm.trans second))

theorem bind_iff {scope mode ctx ann value body result} :
    Checks scope mode ctx (.bind ann value body) result ↔
    Checks scope mode ctx (.app (.lam ann body) value) result := by
  constructor
  · intro typed
    cases typed with
    | bind fits arg rest => exact .app (.lam (extra := 0) fits rest) arg
  · intro typed
    cases typed with
    | app fn arg =>
      cases fn with
      | lam fits rest => exact .bind fits arg rest

end LSL.Source
