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
    funcs := #[{ arity := 0, body := .bin .wrappingAdd (.num u64Max) (.num 1) }]
    mainId := 0
  }
  ok := ok && (<- assertEq "wrappingAdd u64Max + 1 = 0"
    (eval prog1) (.ok (.u64 0)))

  let prog2 : RProgram := {
    funcs := #[{
      arity := 0
      body := .letIn (.num 10)
        (.letIn (.bin .wrappingAdd (.var 0) (.num 5))
          (.bin .wrappingAdd (.var 0) (.num 1)))
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "letIn shadowing" (eval prog2) (.ok (.u64 16)))

  let prog3 : RProgram := {
    funcs := #[
      { arity := 2, body := .bin .checkedDiv (.var 1) (.var 0) },
      { arity := 0, body := .call 0 [.num 20, .num 4] }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "call arg order checkedDiv(20, 4) = 5"
    (eval prog3) (.ok (.u64 5)))

  let prog4 : RProgram := {
    funcs := #[{ arity := 0, body := .bin .checkedAdd (.num u64Max) (.num 0) }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkedAdd u64Max + 0 = u64Max"
    (eval prog4) (.ok (.u64 u64Max)))

  let prog5 : RProgram := {
    funcs := #[{ arity := 0, body := .bin .checkedAdd (.num u64Max) (.num 1) }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkedAdd overflow traps"
    (eval prog5) (.error .overflow))

  let prog6 : RProgram := {
    funcs := #[{
      arity := 0
      body := .bin .wrappingAdd (.bin .checkedDiv (.num 1) (.num 0)) (.num 9)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "bin left trap bubbles"
    (eval prog6) (.error .divideByZero))

  let prog7 : RProgram := {
    funcs := #[{
      arity := 0
      body := .letIn (.bin .checkedAdd (.num u64Max) (.num 1)) (.num 42)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "letIn value overflow trap bubbles"
    (eval prog7) (.error .overflow))

  let prog8 : RProgram := {
    funcs := #[
      { arity := 1, body := .num 99 },
      { arity := 0, body := .call 0 [.bin .checkedDiv (.num 1) (.num 0)] }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "call arg trap bubbles"
    (eval prog8) (.error .divideByZero))

  let prog9 : RProgram := {
    funcs := #[{
      arity := 0
      body := .bin .wrappingAdd (.num 1)
        (.bin .checkedAdd (.num u64Max) (.num 1))
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "bin right overflow trap bubbles"
    (eval prog9) (.error .overflow))

  ok := ok && (<- assertEq "unit evaluates to Value.unit"
    (eval { funcs := #[{ arity := 0, body := .unit }], mainId := 0 })
    (.ok .unit))

  let prog10 : RProgram := {
    funcs := #[{ arity := 0, body := .seq .unit (.num 42) }]
    mainId := 0
  }
  ok := ok && (<- assertEq "seq evaluates unit then returns 42"
    (eval prog10) (.ok (.u64 42)))

  let prog11 : RProgram := {
    funcs := #[{
      arity := 0
      body := .seq (.bin .checkedDiv (.num 1) (.num 0)) (.num 9)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "seq left trap bubbles before right"
    (eval prog11) (.error .divideByZero))

  let prog12 : RProgram := {
    funcs := #[{
      arity := 0
      body := .letIn (.seq .unit (.trap .contractViolation)) (.num 7)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "trap contractViolation bubbles through seq/letIn"
    (eval prog12) (.error .contractViolation))

  let prog13 : RProgram := {
    funcs := #[{ arity := 0, body := .fst (.pair (.num 10) (.num 20)) }]
    mainId := 0
  }
  ok := ok && (<- assertEq "fst of pair returns first component"
    (eval prog13) (.ok (.u64 10)))

  let prog14 : RProgram := {
    funcs := #[{ arity := 0, body := .snd (.pair (.num 10) (.bool true)) }]
    mainId := 0
  }
  ok := ok && (<- assertEq "snd of pair returns second component"
    (eval prog14) (.ok (.bool true)))

  let prog15 : RProgram := {
    funcs := #[{
      arity := 0
      body := .pair (.bin .checkedDiv (.num 1) (.num 0)) (.trap .overflow)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "pair left trap bubbles before right"
    (eval prog15) (.error .divideByZero))

  let prog16 : RProgram := {
    funcs := #[{
      arity := 0
      body := .fst (.pair (.num 1) (.trap .contractViolation))
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "pair right trap bubbles through fst"
    (eval prog16) (.error .contractViolation))

  let prog17 : RProgram := {
    funcs := #[{
      arity := 0
      body := .ifElse (.bool true) (.num 42) (.trap .overflow)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "ifElse true short-circuits false branch"
    (eval prog17) (.ok (.u64 42)))

  let prog18 : RProgram := {
    funcs := #[{
      arity := 0
      body := .ifElse (.bool false) (.trap .overflow) (.num 99)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "ifElse false short-circuits true branch"
    (eval prog18) (.ok (.u64 99)))

  let prog19 : RProgram := {
    funcs := #[{
      arity := 0
      body := .ifElse (.bin .checkedDiv (.num 1) (.num 0))
        (.num 1) (.num 2)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "ifElse condition trap bubbles"
    (eval prog19) (.error .divideByZero))

  let prog20 : RProgram := {
    funcs := #[{
      arity := 0
      body := .pair
        (.pair (.bin .eq (.num 3) (.num 3)) (.bin .ne (.num 3) (.num 3)))
        (.pair (.bin .lt (.num 2) (.num 3)) (.bin .le (.num 4) (.num 3)))
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "u64 comparisons eq/ne/lt/le"
    (eval prog20)
    (.ok (.pair (.pair (.bool true) (.bool false))
      (.pair (.bool true) (.bool false)))))

  let prog21 : RProgram := {
    funcs := #[{
      arity := 0
      body := .pair
        (.pair (.bin .lt (.num u64Max) (.num u64Max))
          (.bin .le (.num u64Max) (.num u64Max)))
        (.pair (.bin .lt (.num 0) (.num u64Max))
          (.bin .lt (.num u64Max) (.num 0)))
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "u64 unsigned comparison boundaries"
    (eval prog21)
    (.ok (.pair (.pair (.bool false) (.bool true))
      (.pair (.bool true) (.bool false)))))

  if ok then
    IO.println "[Runtime] 22 tests passed."
  return ok

end FunTest.Runtime
