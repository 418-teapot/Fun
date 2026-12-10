module

import Fun.Runtime.Eval

namespace FunTest.Runtime

open Fun.Runtime

private def assertEq {A : Type} [BEq A] [ToString A]
    (name : String) (actual expected : A) : IO Bool := do
  if actual == expected then
    return true
  else
    IO.eprintln s!"[Runtime FAIL] {name}: expected {expected}, got {actual}"
    return false

private instance {E A : Type} [BEq E] [BEq A] : BEq (Except E A) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

private instance {E A : Type} [ToString E] [ToString A] :
    ToString (Except E A) where
  toString
    | .ok a => s!"ok({a})"
    | .error e => s!"error({e})"

public def runTests : IO Bool := do
  let mut ok := true
  let u64Max : BitVec 64 := BitVec.ofNat 64 18446744073709551615
  let prog1 : RProgram := {
    funcs := #[{ arity := 0, body := .bin .add (.num u64Max) (.num 1) }]
    mainId := 0
  }
  ok := ok && (<- assertEq "u64Max + 1 = 0" (eval prog1) (.ok (.u64 0)))

  let prog2 : RProgram := {
    funcs := #[{
      arity := 0
      body := .letIn (.num 10)
        (.letIn (.bin .add (.var 0) (.num 5))
          (.bin .add (.var 0) (.num 1)))
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "letIn shadowing" (eval prog2) (.ok (.u64 16)))

  let prog3 : RProgram := {
    funcs := #[
      { arity := 2, body := .bin .div (.var 1) (.var 0) },
      { arity := 0, body := .call 0 [.num 20, .num 4] }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "call arg order div2(20, 4) = 5"
    (eval prog3) (.ok (.u64 5)))

  let prog4 : RProgram := {
    funcs := #[{ arity := 0, body := .consume .token }]
    mainId := 0
  }
  ok := ok && (<- assertEq "consume(token) = 0" (eval prog4) (.ok (.u64 0)))

  let prog5 : RProgram := {
    funcs := #[{
      arity := 0
      body := .bin .add (.bin .div (.num 1) (.num 0)) (.consume .token)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "bin left trap bubbles"
    (eval prog5) (.error .divideByZero))

  let prog6 : RProgram := {
    funcs := #[{
      arity := 0
      body := .letIn (.bin .div (.num 1) (.num 0)) (.num 42)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "letIn value trap bubbles"
    (eval prog6) (.error .divideByZero))

  let prog7 : RProgram := {
    funcs := #[
      { arity := 1, body := .num 99 },
      { arity := 0, body := .call 0 [.bin .div (.num 1) (.num 0)] }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "call arg trap bubbles"
    (eval prog7) (.error .divideByZero))

  let prog8 : RProgram := {
    funcs := #[{
      arity := 0
      body := .consume (.letIn (.bin .div (.num 1) (.num 0)) .token)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "consume arg trap bubbles"
    (eval prog8) (.error .divideByZero))

  if ok then
    IO.println "[Runtime] 8 tests passed."
  return ok

end FunTest.Runtime
