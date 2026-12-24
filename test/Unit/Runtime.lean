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

private def evalBody (body : RExpr) : Except Trap Value :=
  eval { funcs := #[{ arity := 0, body }], mainId := 0 }

public def runTests : IO Bool := do
  let mut ok := true
  let u64Max : BitVec 64 := BitVec.ofNat 64 18446744073709551615

  ok := ok && (<- assertEq "wrappingAdd u64Max + 1 = 0"
    (evalBody (.bin .wrappingAdd (.num u64Max) (.num 1))) (.ok (.u64 0)))

  ok := ok && (<- assertEq "checkedAdd u64Max + 0 = u64Max"
    (evalBody (.bin .checkedAdd (.num u64Max) (.num 0))) (.ok (.u64 u64Max)))

  ok := ok && (<- assertEq "u64 unsigned comparison boundaries"
    (evalBody (.pair
      (.pair (.bin .lt (.num u64Max) (.num u64Max))
        (.bin .le (.num u64Max) (.num u64Max)))
      (.pair (.bin .lt (.num 0) (.num u64Max))
        (.bin .lt (.num u64Max) (.num 0)))))
    (.ok (.pair (.pair (.bool false) (.bool true))
      (.pair (.bool true) (.bool false)))))

  ok := ok && (<- assertEq "seq evaluates unit then returns 42"
    (evalBody (.seq .unit (.num 42))) (.ok (.u64 42)))

  ok := ok && (<- assertEq "trap contractViolation bubbles through seq/letIn"
    (evalBody (.letIn (.seq .unit (.trap .contractViolation)) (.num 7)))
    (.error .contractViolation))

  ok := ok && (<- assertEq "fst and snd project pair components"
    (evalBody (.pair
      (.fst (.pair (.num 10) (.num 20)))
      (.snd (.pair (.num 10) (.bool true)))))
    (.ok (.pair (.u64 10) (.bool true))))

  ok := ok && (<- assertEq "pair left trap bubbles before right"
    (evalBody (.pair (.bin .checkedDiv (.num 1) (.num 0)) (.trap .overflow)))
    (.error .divideByZero))

  ok := ok && (<- assertEq "divUnchecked 20 / 4 = 5"
    (evalBody (.bin .divUnchecked (.num 20) (.num 4))) (.ok (.u64 5)))

  ok := ok && (<- assertEq "divUnchecked 20 / 0 traps divideByZero"
    (evalBody (.bin .divUnchecked (.num 20) (.num 0))) (.error .divideByZero))

  if ok then
    IO.println "[Runtime] tests passed."
  return ok

end FunTest.Runtime
