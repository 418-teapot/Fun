module

import Fun.Runtime.Eval

namespace FunTest.Runtime

open Fun.Common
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

private def u64Expr (n : Nat) : RExpr :=
  .int (IntVal.u64 (BitVec.ofNat 64 n))

private def u64Val (n : Nat) : Value :=
  .int (IntVal.u64 (BitVec.ofNat 64 n))

public def runTests : IO Bool := do
  let mut ok := true
  let u64Max : BitVec 64 := BitVec.ofNat 64 18446744073709551615
  let u64MaxExpr : RExpr := .int (IntVal.u64 u64Max)

  ok := ok && (<- assertEq "wrappingAdd u64Max + 1 = 0"
    (evalBody (.bin .wrappingAdd u64MaxExpr (u64Expr 1))) (.ok (u64Val 0)))

  ok := ok && (<- assertEq "u64 unsigned comparison boundaries"
    (evalBody (.pair
      (.pair (.bin .lt u64MaxExpr u64MaxExpr)
        (.bin .le u64MaxExpr u64MaxExpr))
      (.pair (.bin .lt (u64Expr 0) u64MaxExpr)
        (.bin .lt u64MaxExpr (u64Expr 0)))))
    (.ok (.pair (.pair (.bool false) (.bool true))
      (.pair (.bool true) (.bool false)))))

  ok := ok && (<- assertEq "seq evaluates unit then returns 42"
    (evalBody (.seq .unit (u64Expr 42))) (.ok (u64Val 42)))

  ok := ok && (<- assertEq "trap contractViolation bubbles through seq/letIn"
    (evalBody (.letIn (.seq .unit (.trap .contractViolation)) (u64Expr 7)))
    (.error .contractViolation))

  ok := ok && (<- assertEq "fst and snd project pair components"
    (evalBody (.pair
      (.fst (.pair (u64Expr 10) (u64Expr 20)))
      (.snd (.pair (u64Expr 10) (.bool true)))))
    (.ok (.pair (u64Val 10) (.bool true))))

  ok := ok && (<- assertEq "pair left trap bubbles before right"
    (evalBody (.pair (.bin .divUnchecked (u64Expr 1) (u64Expr 0))
      (.trap .overflow)))
    (.error .divideByZero))

  ok := ok && (<- assertEq "divUnchecked 20 / 4 = 5"
    (evalBody (.bin .divUnchecked (u64Expr 20) (u64Expr 4))) (.ok (u64Val 5)))

  ok := ok && (<- assertEq "divUnchecked 20 / 0 traps divideByZero"
    (evalBody (.bin .divUnchecked (u64Expr 20) (u64Expr 0)))
    (.error .divideByZero))

  ok := ok && (<- assertEq "u64 Value.toString preserves Value.u64 42"
    (toString (u64Val 42)) "Value.u64 42")

  ok := ok && (<- assertEq "u64 RExpr.dump prints (int u64 42)"
    (RExpr.dump (u64Expr 42)) "(int u64 42)")

  match IntVal.ofInt? .u8 255, IntVal.ofInt? .u8 1, IntVal.ofInt? .u8 0 with
  | some u8Max, some u8One, some u8Zero =>
    ok := ok && (<- assertEq "u8 wrappingAdd 255 + 1 = 0"
      (evalBody (.bin .wrappingAdd (.int u8Max) (.int u8One)))
      (.ok (.int u8Zero)))
    ok := ok && (<- assertEq "u8 unsigned comparison 255 < 0 is false"
      (evalBody (.bin .lt (.int u8Max) (.int u8Zero)))
      (.ok (.bool false)))
  | _, _, _ =>
    IO.eprintln "[Runtime FAIL] u8 literal construction failed"
    ok := false

  match IntVal.ofInt? .s8 (-128), IntVal.ofInt? .s8 127,
        IntVal.ofInt? .s8 1, IntVal.ofInt? .s8 (-1),
        IntVal.ofInt? .s8 0, IntVal.ofInt? .s8 (-7),
        IntVal.ofInt? .s8 2, IntVal.ofInt? .s8 (-3) with
  | some s8Min, some s8Max, some s8One, some s8NegOne,
    some s8Zero, some s8NegSeven, some s8Two, some s8NegThree =>
    ok := ok && (<- assertEq "s8 wrappingAdd 127 + 1 = -128"
      (evalBody (.bin .wrappingAdd (.int s8Max) (.int s8One)))
      (.ok (.int s8Min)))
    ok := ok && (<- assertEq "s8 signed comparison -1 < 0 is true"
      (evalBody (.bin .lt (.int s8NegOne) (.int s8Zero)))
      (.ok (.bool true)))
    ok := ok && (<- assertEq "s8 signed comparison -128 <= -1 is true"
      (evalBody (.bin .le (.int s8Min) (.int s8NegOne)))
      (.ok (.bool true)))
    ok := ok && (<- assertEq "s8 divUnchecked -7 / 2 = -3 (trunc toward 0)"
      (evalBody (.bin .divUnchecked (.int s8NegSeven) (.int s8Two)))
      (.ok (.int s8NegThree)))
    ok := ok && (<- assertEq "s8 divUnchecked -7 / 0 traps divideByZero"
      (evalBody (.bin .divUnchecked (.int s8NegSeven) (.int s8Zero)))
      (.error .divideByZero))
    ok := ok && (<- assertEq "s8 MIN / -1 traps overflow"
      (evalBody (.bin .divUnchecked (.int s8Min) (.int s8NegOne)))
      (.error .overflow))
    ok := ok && (<- assertEq "s8 Value.toString prints Value.s8 -128"
      (toString (Value.int s8Min)) "Value.s8 -128")
  | _, _, _, _, _, _, _, _ =>
    IO.eprintln "[Runtime FAIL] s8 literal construction failed"
    ok := false

  let s64Min := IntVal.minVal .s64
  let s64NegOne := IntVal.negOne .s64
  ok := ok && (<- assertEq "s64 MIN / -1 traps overflow"
    (evalBody (.bin .divUnchecked (.int s64Min) (.int s64NegOne)))
    (.error .overflow))

  if let some s64Max := IntVal.ofInt? .s64 9223372036854775807 then
    ok := ok && (<- assertEq "s64 wrappingAdd MIN + (-1) wraps to MAX"
      (evalBody (.bin .wrappingAdd (.int s64Min) (.int s64NegOne)))
      (.ok (.int s64Max)))
  else
    IO.eprintln "[Runtime FAIL] s64 literal construction failed"
    ok := false

  ok := ok && (<- assertEq "u8 minVal satisfies isMin"
    (IntVal.minVal .u8).isMin true)
  ok := ok && (<- assertEq "u8 128 does not satisfy isMin"
    ({ ty := .u8, bits := BitVec.ofNat 8 128 } : IntVal).isMin false)
  ok := ok && (<- assertEq "divUnchecked type mismatch does not trap on zero"
    (evalBody (.bin .divUnchecked (.int (IntVal.zero .u8))
      (.int (IntVal.zero .u64))))
    (.ok (u64Val 0)))

  ok := ok && (<- assertEq "wrappingSub u64 0 - 1 = u64Max"
    (evalBody (.bin .wrappingSub (u64Expr 0) (u64Expr 1)))
    (.ok (.int (IntVal.u64 u64Max))))

  ok := ok && (<- assertEq "remUnchecked u64 20 % 6 = 2"
    (evalBody (.bin .remUnchecked (u64Expr 20) (u64Expr 6)))
    (.ok (u64Val 2)))

  match IntVal.ofInt? .u8 0, IntVal.ofInt? .u8 1,
        IntVal.ofInt? .u8 255, IntVal.ofInt? .u8 16 with
  | some u8Zero, some u8One, some u8Max, some u8Sixteen =>
    ok := ok && (<- assertEq "u8 wrappingSub 0 - 1 = 255"
      (evalBody (.bin .wrappingSub (.int u8Zero) (.int u8One)))
      (.ok (.int u8Max)))
    ok := ok && (<- assertEq "u8 wrappingMul 16 * 16 = 0"
      (evalBody (.bin .wrappingMul (.int u8Sixteen) (.int u8Sixteen)))
      (.ok (.int u8Zero)))
  | _, _, _, _ =>
    IO.eprintln "[Runtime FAIL] u8 extra literal construction failed"
    ok := false

  match IntVal.ofInt? .s8 (-128), IntVal.ofInt? .s8 127,
        IntVal.ofInt? .s8 1, IntVal.ofInt? .s8 (-1),
        IntVal.ofInt? .s8 0, IntVal.ofInt? .s8 (-7),
        IntVal.ofInt? .s8 7, IntVal.ofInt? .s8 2,
        IntVal.ofInt? .s8 (-2), IntVal.ofInt? .s8 10,
        IntVal.ofInt? .s8 (-3), IntVal.ofInt? .s8 (-30) with
  | some s8Min, some s8Max, some s8One, some s8NegOne,
    some s8Zero, some s8NegSeven, some s8Seven, some s8Two,
    some s8NegTwo, some s8Ten, some s8NegThree, some s8NegThirty =>
    ok := ok && (<- assertEq "s8 wrappingSub -128 - 1 = 127"
      (evalBody (.bin .wrappingSub (.int s8Min) (.int s8One)))
      (.ok (.int s8Max)))
    ok := ok && (<- assertEq "s8 wrappingMul -128 * -1 = -128"
      (evalBody (.bin .wrappingMul (.int s8Min) (.int s8NegOne)))
      (.ok (.int s8Min)))
    ok := ok && (<- assertEq "s8 wrappingMul 10 * -3 = -30"
      (evalBody (.bin .wrappingMul (.int s8Ten) (.int s8NegThree)))
      (.ok (.int s8NegThirty)))
    ok := ok && (<- assertEq "s8 remUnchecked -7 % 2 = -1"
      (evalBody (.bin .remUnchecked (.int s8NegSeven) (.int s8Two)))
      (.ok (.int s8NegOne)))
    ok := ok && (<- assertEq "s8 remUnchecked 7 % -2 = 1"
      (evalBody (.bin .remUnchecked (.int s8Seven) (.int s8NegTwo)))
      (.ok (.int s8One)))
    ok := ok && (<- assertEq "s8 remUnchecked -7 % -2 = -1"
      (evalBody (.bin .remUnchecked (.int s8NegSeven) (.int s8NegTwo)))
      (.ok (.int s8NegOne)))
    ok := ok && (<- assertEq "s8 remUnchecked -7 % 0 traps divideByZero"
      (evalBody (.bin .remUnchecked (.int s8NegSeven) (.int s8Zero)))
      (.error .divideByZero))
    ok := ok && (<- assertEq "s8 MIN % -1 traps overflow"
      (evalBody (.bin .remUnchecked (.int s8Min) (.int s8NegOne)))
      (.error .overflow))
  | _, _, _, _, _, _, _, _, _, _, _, _ =>
    IO.eprintln "[Runtime FAIL] s8 extra literal construction failed"
    ok := false

  ok := ok && (<- assertEq "s64 MIN % -1 traps overflow"
    (evalBody (.bin .remUnchecked (.int s64Min) (.int s64NegOne)))
    (.error .overflow))
  ok := ok && (<- assertEq "remUnchecked type mismatch does not trap"
    (evalBody (.bin .remUnchecked (.int (IntVal.zero .u8))
      (.int (IntVal.zero .u64))))
    (.ok (u64Val 0)))

  ok := ok && (<- assertEq "RBinOp.dump wrappingSub/wrappingMul/remUnchecked"
    (RBinOp.dump .wrappingSub, RBinOp.dump .wrappingMul,
      RBinOp.dump .remUnchecked)
    ("wrapping_sub", "wrapping_mul", "rem_unchecked"))

  let sumToProg : RProgram := {
    funcs := #[
      { arity := 1
        body := .ifElse (.bin .eq (.var 0) (u64Expr 0))
          (u64Expr 0)
          (.bin .wrappingAdd (.var 0)
            (.call 0 [.bin .wrappingSub (.var 0) (u64Expr 1)])) },
      { arity := 0
        body := .call 0 [u64Expr 5] }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "evalFuel self-recursive sum_to(5) = 15"
    (evalFuel 20 sumToProg) (some (.ok (u64Val 15))))
  ok := ok && (<- assertEq "evalFuel terminating sum_to(5) out of fuel"
    (evalFuel 3 sumToProg) none)

  let infProg : RProgram := {
    funcs := #[{ arity := 0, body := .call 0 [] }]
    mainId := 0
  }
  ok := ok && (<- assertEq "evalFuel infinite self-loop returns none"
    (evalFuel 10 infProg) none)

  if ok then
    IO.println "[Runtime] tests passed."
  return ok

end FunTest.Runtime
