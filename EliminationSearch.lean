import Formalization.EliminationRank

open LSL LSL.Source LSL.Source.Scott LSL.Source.Scott.Examples
namespace EliminationSearch

abbrev boolTy := Residual.bt
def test (scrutinee left right : Expr) := Expr.casesOnData scrutinee boolTy [left, right] 0
def param := Expr.var 0
def yes := bit true
def no := bit false
def callG (arg : Expr) := Expr.app (.var 1) arg
def choices := [param, test param param param, test param no yes,
  test (test param param param) param no, yes, no]
def drivers := [test param (callG yes) (callG no), test param (callG param) (callG no),
  test param (callG (test param no yes)) (callG param), test (callG param) (callG no) (callG yes),
  test param (test (callG yes) (callG param) (callG no)) (callG no)]

def trial (driver callback flag : Expr) (wrapper : Nat) (outer : Bool) :=
  let worker := Expr.lam (.arr boolTy boolTy) (.lam boolTy driver)
  let call := Expr.app (.app (.var 1) (.lam boolTy callback)) flag
  let inner := match wrapper with
    | 0 => call
    | 1 => test param call call
    | 2 => test call param call
    | 3 => test (test param call call) call param
    | 4 => test call call call
    | _ => Expr.bind boolTy call (test param param (.var 1))
  Expr.bind Residual.ft worker (.app (.app (.var 0) (.lam boolTy inner)) (bit outer))

def lower := [yes, no, test param yes no, test param no yes]
def highDrivers := [test param (callG yes) (callG no), test (callG yes) (callG no) (callG yes),
  test param (test (callG yes) (callG no) (callG yes)) (callG no)]

def higher (driver selector left right flag : Expr) (outer : Bool) :=
  let worker := Expr.lam (.arr boolTy boolTy) (.lam boolTy driver)
  let partialCall := fun branch => Expr.app (.var 1) (.lam boolTy branch)
  let select := Expr.casesOnData selector (.arr boolTy boolTy) [partialCall left, partialCall right] 0
  Expr.bind Residual.ft worker (.app (.app (.var 0) (.lam boolTy (.app select flag))) (bit outer))

def compareAt (term : Term) (target : Tm) (fuel : Nat) : String := Id.run do
  let graph := share term
  if readback fuel graph 4 [] Stacks.empty [] == some target then
    return match stop term fuel (.first 2) with
      | .done .. => "ok"
      | .parted => "correct but parted"
      | _ => "correct but pointer incomplete"
  return match eval fuel graph ⟨.down [], Stacks.empty, [.q,.q]⟩ with
    | none => "fuel exhausted"
    | some none => "token stuck"
    | some (some _) => "wrong readback"

def check (expr : Expr) : IO String := do
  let some value := evaluate [] 40 expr | throw (IO.userError "source")
  let some target := encode decls value | throw (IO.userError "encode")
  let some term := compile decls [] 25 none expr | throw (IO.userError "compile")
  let first := compareAt term target 4000
  return if first == "fuel exhausted" then compareAt term target 150000 else first

end EliminationSearch
open EliminationSearch

def main : IO Unit := do
  let mut counts : Std.HashMap String Nat := {}
  for driver in drivers, di in [:drivers.length] do
    for callback in choices, ci in [:choices.length] do
      for flag in choices, fi in [:choices.length] do
        for wrapper in [:6] do
          for outer in [true, false] do
            let kind ← check (trial driver callback flag wrapper outer)
            let count := counts.getD kind 0
            if kind != "ok" && count < 2 then IO.println s!"{di} {ci} {fi} {wrapper} {outer}: {kind}"
            counts := counts.insert kind (count + 1)
    IO.println s!"driver {di}: {counts.toList}"
  for driver in highDrivers, di in [:highDrivers.length] do
    for selector in choices, si in [:choices.length] do
      for left in lower, li in [:lower.length] do
        for right in lower, ri in [:lower.length] do
          for flag in lower, fi in [:lower.length] do
            for outer in [true, false] do
              let kind ← check (higher driver selector left right flag outer)
              let count := counts.getD kind 0
              if kind != "ok" && count < 2 then IO.println s!"higher {di} {si} {li} {ri} {fi} {outer}: {kind}"
              counts := counts.insert kind (count + 1)
    IO.println s!"higher {di}: {counts.toList}"
