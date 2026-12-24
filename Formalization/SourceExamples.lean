import Formalization.Source

namespace LSL.Source.Examples

private def one (arity : Nat) (signature : Ty) (body : Expr) : Group :=
  ⟨arity, [⟨signature, body⟩]⟩

private abbrev first := Ty.param 0
private abbrev second := Ty.param 1
private abbrev third := Ty.param 2
private abbrev fn (a b : Ranked) := Ranked.arr a b 0

def identity := one 1 (.arr first first) (.lam first (.var 0))

theorem identity_instance {table : Table} {imports : Imports} {a : Ranked}
    (valid : Valid table a) (extra : Nat) : Instance table imports identity [a] [.arr a a extra] := by
  refine ⟨rfl, by simpa using valid, .cons ⟨.arr (.param rfl) (.param rfl), ?_⟩ .nil⟩
  exact .lam (.param rfl) (.var (zone := .loc) rfl (by decide))

def idAtTwoTypes : Expr := .app (.ref 0 0 [.arr .base .base]) (.ref 0 0 [.base])

theorem independent_instances : Admits [] [identity] idAtTwoTypes (.arr .base .base) := by
  let arg := fn (.base 2) (.base 2)
  refine ⟨[], arg, by simp [TableOK], .arr .base .base, ?_⟩
  apply Checks.app (dom := arg) (extra := 0)
  · apply Checks.ref (types := [arg]) (.cons (.arr .base .base) .nil)
    exact ⟨[fn arg arg], identity_instance (by simp [Valid, arg]) 0, rfl⟩
  · apply Checks.ref (types := [.base 2]) (.cons .base .nil)
    exact ⟨[arg], identity_instance (by trivial) 0, rfl⟩

def constant := one 2 (.arr first (.arr second first)) (.lam first (.lam second (.var 1)))

theorem constant_instance {table : Table} {imports : Imports} {a b : Ranked}
    (va : Valid table a) (vb : Valid table b) :
    Instance table imports constant [a, b] [fn a (fn b a)] := by
  refine ⟨rfl, by simp [va, vb], .cons ⟨.arr (.param rfl) (.arr (.param rfl) (.param rfl)), ?_⟩ .nil⟩
  exact .lam (.param rfl) (.lam (.param rfl) (.var (zone := .loc) rfl (by decide)))

def composition := one 3 (.arr (.arr second third) (.arr (.arr first second) (.arr first third)))
  (.lam (.arr second third) (.lam (.arr first second) (.lam first
    (.app (.var 2) (.app (.var 1) (.var 0))))))

theorem compose_instance {table : Table} {imports : Imports} {a b c : Ranked}
    (va : Valid table a) (vb : Valid table b) (vc : Valid table c)
    (capture : rank table b ≤ rank table a) :
    Instance table imports composition [a, b, c] [fn (fn b c) (fn (fn a b) (fn a c))] := by
  have fitsA : Fits table [a, b, c] first a := .param rfl
  have fitsB : Fits table [a, b, c] second b := .param rfl
  have fitsC : Fits table [a, b, c] third c := .param rfl
  refine ⟨rfl, by simp [va, vb, vc], .cons ⟨.arr (.arr fitsB fitsC)
    (.arr (.arr fitsA fitsB) (.arr fitsA fitsC)), ?_⟩ .nil⟩
  refine .lam (.arr fitsB fitsC) (.lam (.arr fitsA fitsB) (.lam fitsA ?_))
  apply Checks.app (dom := b) (extra := 0) (.var (zone := .loc) rfl (by decide))
  apply Checks.app (dom := a) (extra := 0)
  · apply Checks.var (zone := .loc) _ (by decide)
    simp [restrict, zoneOf, fn, rank, Nat.le_max_right]
  · apply Checks.var (zone := .loc) _ (by decide)
    simp [restrict, zoneOf, Nat.not_lt.mpr capture]

def twice := one 1 (.arr (.arr first first) (.arr first first))
  (.lam (.arr first first) (.lam first (.app (.var 1) (.app (.var 1) (.var 0)))))

theorem twice_instance {table : Table} {imports : Imports} {a : Ranked} (va : Valid table a) :
    Instance table imports twice [a] [fn (fn a a) (fn a a)] := by
  have arg : Fits table [a] first a := .param rfl
  refine ⟨rfl, by simpa using va, .cons ⟨.arr (.arr arg arg) (.arr arg arg), ?_⟩ .nil⟩
  refine .lam (.arr arg arg) (.lam arg ?_)
  apply Checks.app (dom := a) (extra := 0) (.var (zone := .loc) rfl (by decide))
  apply Checks.app (dom := a) (extra := 0)
  · apply Checks.var (zone := .loc) _ (by decide)
    simp [restrict, zoneOf, fn, rank]
  · apply Checks.var (zone := .loc) _ (by decide)
    simp [restrict, zoneOf]

private abbrev listOf (elem : Ty) := Ty.data 0 [elem]
def lists : List DataDecl := [⟨1, [[], [first, listOf first]]⟩]

private abbrev input := Ranked.base 1
private abbrev output := fn (.base 0) (.base 0)
private abbrev xs := Ranked.data 0
private abbrev ys := Ranked.data 1

def layouts : Table :=
  [⟨0, [input], 1, [[], [input, xs]]⟩, ⟨0, [output], 1, [[], [output, ys]]⟩]

theorem lists_ok : TableOK lists layouts := by
  intro layout mem
  simp only [layouts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · refine ⟨_, rfl, rfl, by simp [Valid, input], .cons .nil (.cons (.cons (.param rfl)
      (.cons (.data (slot := 0) rfl rfl (.cons (.param rfl) .nil)) .nil)) .nil), ?_⟩
    simp [Stored, rank, layouts, input, xs]
  · refine ⟨_, rfl, rfl, by simp [Valid, output], .cons .nil (.cons (.cons (.param rfl)
      (.cons (.data (slot := 1) rfl rfl (.cons (.param rfl) .nil)) .nil)) .nil), ?_⟩
    simp [Stored, rank, layouts, output, ys]

private theorem list_input {params} (elem : Fits layouts params first input) :
    Fits layouts params (listOf first) xs := .data rfl rfl (.cons elem .nil)

private abbrev nilOf (elem : Ty) := Expr.con 0 [elem] 0 []
private abbrev consOf (elem : Ty) (head tail : Expr) := Expr.con 0 [elem] 1 [head, tail]

def headOr := one 1 (.arr first (.arr (listOf first) first))
  (.lam first (.lam (listOf first) (.casesOnData (.var 0) first [.var 1, .var 1])))

theorem headOr_instance : Instance layouts noImports headOr [input] [fn input (fn xs input)] := by
  have elem : Fits layouts [input] first input := .param rfl
  have list := list_input elem
  refine ⟨rfl, by simp [Valid, input], .cons ⟨.arr elem (.arr list elem), ?_⟩ .nil⟩
  refine .lam elem (.lam list (.cases (slot := 0) (.var (zone := .loc) rfl (by decide)) rfl rfl elem ?_))
  exact .cons (.var (zone := .loc) rfl (by decide)) (.cons (.var (zone := .loc) rfl (by decide)) .nil)

def append := one 1 (.arr (listOf first) (.arr (listOf first) (listOf first)))
  (.lam (listOf first) (.lam (listOf first) (.casesOnData (.var 1) (listOf first)
    [.var 0, consOf first (.var 1) (.app (.app (.recur 0) (.var 0)) (.var 2))])))

theorem append_instance : Instance layouts noImports append [input] [fn xs (fn xs xs)] := by
  have elem : Fits layouts [input] first input := .param rfl
  have list := list_input elem
  refine ⟨rfl, by simp [Valid, input], .cons ⟨.arr list (.arr list list), ?_⟩ .nil⟩
  refine .lam list (.lam list (.cases (slot := 0) (.var (zone := .loc) rfl (by decide)) rfl rfl list ?_))
  refine .cons (.var (zone := .loc) rfl (by decide)) (.cons ?_ .nil)
  refine .con rfl rfl (.cons elem .nil) rfl (.cons (.var (zone := .loc) rfl (by decide)) (.cons ?_ .nil))
  exact .app (dom := xs) (extra := 0)
    (.app (dom := xs) (extra := 0) (.recur rfl) (.var (zone := .loc) rfl (by decide)))
    (.var (zone := .loc) rfl (by decide))

def mapList := one 2 (.arr (.arr first second) (.arr (listOf first) (listOf second)))
  (.lam (.arr first second) (.lam (listOf first) (.casesOnData (.var 0) (listOf second)
    [nilOf second, consOf second (.app (.var 3) (.var 1))
      (.app (.app (.recur 0) (.var 3)) (.var 0))])))

theorem map_instance : Instance layouts noImports mapList [input, output]
    [fn (fn input output) (fn xs ys)] := by
  have elem : Fits layouts [input, output] first input := .param rfl
  have target : Fits layouts [input, output] second output := .param rfl
  have list := list_input elem
  have result : Fits layouts [input, output] (listOf second) ys := .data rfl rfl (.cons target .nil)
  refine ⟨rfl, by simp [Valid, input, output], .cons ⟨.arr (.arr elem target) (.arr list result), ?_⟩ .nil⟩
  refine .lam (.arr elem target) (.lam list (.cases (slot := 0)
    (.var (zone := .loc) rfl (by decide)) rfl rfl result ?_))
  refine .cons (.con rfl rfl (.cons target .nil) rfl .nil) (.cons ?_ .nil)
  refine .con rfl rfl (.cons target .nil) rfl (.cons ?_ (.cons ?_ .nil))
  · exact .app (dom := input) (extra := 0) (.var (zone := .loc) rfl (by decide))
      (.var (zone := .loc) rfl (by decide))
  · exact .app (dom := xs) (extra := 0)
      (.app (dom := fn input output) (extra := 0) (.recur rfl) (.var (zone := .loc) rfl (by decide)))
      (.var (zone := .loc) rfl (by decide))

theorem map_field_iff (scope : Scope) (a b : Ranked) (extra : Nat) :
    Fields scope [(a, .loc), (.arr a b extra, .loc)] [.app (.var 1) (.var 0)] [b] ↔
    rank scope.table b ≤ rank scope.table a := by
  constructor
  · intro typed
    apply Nat.le_of_not_lt
    intro low
    cases typed with
    | cons field _ =>
      cases field with
      | app _ arg =>
        cases arg with
        | var lookup visible =>
          simp [restrict, low] at lookup
          exact visible lookup.2.symm
  · intro high
    have bound : rank scope.table b ≤ rank scope.table (.arr a b extra) := by
      rw [rank]; omega
    refine .cons (.app (dom := a) (extra := extra) ?_ ?_) .nil
    · apply Checks.var (zone := .loc) _ (by decide)
      simp [restrict, Nat.not_lt.mpr bound]
    · apply Checks.var (zone := .loc) _ (by decide)
      simp [restrict, Nat.not_lt.mpr high]

example (scope : Scope) : ¬ Fields scope [(.base 0, .loc), (fn (.base 0) output, .loc)]
    [.app (.var 1) (.var 0)] [output] := by
  rw [map_field_iff]
  change ¬ 1 ≤ 0
  decide

def foldr := one 2 (.arr (.arr first (.arr second second)) (.arr second (.arr (listOf first) second)))
  (.lam (.arr first (.arr second second)) (.lam second (.lam (listOf first)
    (.casesOnData (.var 0) second [.var 1, .app (.app (.var 4) (.var 1))
      (.app (.app (.app (.recur 0) (.var 4)) (.var 3)) (.var 0))]))))

theorem foldr_instance : Instance layouts noImports foldr [input, output]
    [fn (fn input (fn output output)) (fn output (fn xs output))] := by
  have elem : Fits layouts [input, output] first input := .param rfl
  have acc : Fits layouts [input, output] second output := .param rfl
  have combine := Fits.arr (extra := 0) elem (Fits.arr (extra := 0) acc acc)
  have list := list_input elem
  refine ⟨rfl, by simp [Valid, input, output], .cons ⟨.arr combine (.arr acc (.arr list acc)), ?_⟩ .nil⟩
  refine .lam combine (.lam acc (.lam list (.cases (slot := 0)
    (.var (zone := .loc) rfl (by decide)) rfl rfl acc ?_)))
  refine .cons (.var (zone := .loc) rfl (by decide)) (.cons ?_ .nil)
  refine .app (dom := output) (extra := 0) (.app (dom := input) (extra := 0)
    (.var (zone := .loc) rfl (by decide)) (.var (zone := .loc) rfl (by decide))) ?_
  exact .app (dom := xs) (extra := 0) (.app (dom := output) (extra := 0)
    (.app (dom := fn input (fn output output)) (extra := 0) (.recur rfl)
      (.var (zone := .loc) rfl (by decide))) (.var (zone := .loc) rfl (by decide)))
    (.var (zone := .loc) rfl (by decide))

def reverse := one 1 (.arr (listOf first) (listOf first))
  (.lam (listOf first) (.casesOnData (.var 0) (listOf first)
    [nilOf first, .app (.app (.ref 0 0 [first]) (.app (.recur 0) (.var 0)))
      (consOf first (.var 1) (nilOf first))]))

theorem reverse_instance : Instance layouts (exports layouts [append]) reverse [input] [fn xs xs] := by
  have elem : Fits layouts [input] first input := .param rfl
  have list := list_input elem
  refine ⟨rfl, by simp [Valid, input], .cons ⟨.arr list list, ?_⟩ .nil⟩
  refine .lam list (.cases (slot := 0) (.var (zone := .loc) rfl (by decide)) rfl rfl list ?_)
  refine .cons (.con rfl rfl (.cons elem .nil) rfl .nil) (.cons ?_ .nil)
  refine .app (dom := xs) (extra := 0) (.app (dom := xs) (extra := 0) ?_
    (.app (dom := xs) (extra := 0) (.recur rfl) (.var (zone := .loc) rfl (by decide)))) ?_
  · exact .ref (.cons elem .nil) ⟨_, append_instance, rfl⟩
  · exact .con rfl rfl (.cons elem .nil) rfl (.cons (.var (zone := .loc) rfl (by decide))
      (.cons (.con rfl rfl (.cons elem .nil) rfl .nil) .nil))

theorem reverse_nil : Admits lists [reverse, append]
    (.app (.ref 0 0 [.base]) (nilOf .base)) (listOf .base) := by
  refine ⟨layouts, xs, lists_ok, .data rfl rfl (.cons .base .nil), ?_⟩
  apply Checks.app (dom := xs) (extra := 0)
  · apply Checks.ref (types := [input]) (.cons .base .nil)
    exact ⟨_, reverse_instance, rfl⟩
  · exact .con rfl rfl (.cons .base .nil) rfl .nil

def alternating : Group :=
  let signature := Ty.arr (listOf first) (listOf first)
  let visit := fun branch => Expr.lam (listOf first) (.casesOnData (.var 0) (listOf first)
    [nilOf first, branch])
  ⟨1, [⟨signature, visit (consOf first (.var 1) (.app (.recur 1) (.var 0)))⟩,
       ⟨signature, visit (.app (.recur 0) (.var 0))⟩]⟩

theorem alternating_instance : Instance layouts noImports alternating [input] [fn xs xs, fn xs xs] := by
  have elem : Fits layouts [input] first input := .param rfl
  have list := list_input elem
  refine ⟨rfl, by simp [Valid, input], .cons ⟨.arr list list, ?_⟩ (.cons ⟨.arr list list, ?_⟩ .nil)⟩
  all_goals
    refine .lam list (.cases (slot := 0) (.var (zone := .loc) rfl (by decide)) rfl rfl list ?_)
    refine .cons (.con rfl rfl (.cons elem .nil) rfl .nil) (.cons ?_ .nil)
  · exact .con rfl rfl (.cons elem .nil) rfl (.cons (.var (zone := .loc) rfl (by decide))
      (.cons (.app (dom := xs) (extra := 0) (.recur rfl) (.var (zone := .loc) rfl (by decide))) .nil))
  · exact .app (dom := xs) (extra := 0) (.recur rfl) (.var (zone := .loc) rfl (by decide))

end LSL.Source.Examples
