module

import Fun.Core.Check
import Fun.Lower.Erase
import Fun.Runtime.Eval

namespace FunTest.Core

open Fun.Common
open Fun.Core
open Fun.Lower
open Fun.Runtime

private def u64TyTerm : Term := .intTy .u64

private def u64LitTerm (n : Nat) : Term :=
  .intLit (IntVal.u64 (BitVec.ofNat 64 n))

private def u64Val (n : Nat) : Value :=
  .int (IntVal.u64 (BitVec.ofNat 64 n))

private def intLitOf (ty : IntType) (n : Int) : Term :=
  .intLit { ty := ty, bits := BitVec.ofInt ty.width.bits n }

private def intValOf (ty : IntType) (n : Int) : Value :=
  .int { ty := ty, bits := BitVec.ofInt ty.width.bits n }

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

private instance : ToString Term where
  toString t := reprStr t

private instance : ToString RProgram where
  toString p := p.dump

private def emptyProg : CProgram :=
  { caps := #[], defs := #[], mainId := 0 }

private def trapDecl : CCapDecl :=
  { name := "Trap", fields := [] }

private def pureMain (body : Term) (caps : Array CCapDecl := #[])
    (retTy : Term := u64TyTerm) : CProgram :=
  { caps := caps
    defs := #[{
      name := "main"
      unfold := false
      piKind := .pure
      params := []
      retTy := retTy
      body := body
    }]
    mainId := 0 }

private def capMain (body : Term) : CProgram :=
  { caps := #[trapDecl]
    defs := #[{
      name := "main"
      unfold := false
      piKind := .cap
      params := [{ mult := .one, ty := .capRef 0 }]
      retTy := u64TyTerm
      body := body
    }]
    mainId := 0 }

private def letSandwichProg : CProgram :=
  { caps := #[trapDecl]
    defs := #[{
      name := "main"
      unfold := false
      piKind := .cap
      params := [{ mult := .one, ty := .capRef 0 }]
      retTy := u64TyTerm
      body := .letIn .many u64TyTerm (u64LitTerm 10)
        (.letIn .zero u64TyTerm (u64LitTerm 99)
          (.letIn .one (.capRef 0) (.var 2)
            (.letIn .many u64TyTerm (u64LitTerm 32)
              (.primBin .wrappingAdd .u64 (.var 3) (.var 0)))))
    }]
    mainId := 0 }

private def erasedVarRefProg : CProgram :=
  { caps := #[]
    defs := #[{
      name := "main"
      unfold := false
      piKind := .pure
      params := []
      retTy := u64TyTerm
      body := .letIn .zero u64TyTerm (u64LitTerm 1) (.var 0)
    }]
    mainId := 0 }

private def forwardCallProg : CProgram :=
  { caps := #[]
    defs := #[
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := u64TyTerm
        body := .defRef 1 },
      { name := "later"
        unfold := false
        piKind := .pure
        params := []
        retTy := u64TyTerm
        body := u64LitTerm 1 }
    ]
    mainId := 0 }

private def unitAnnProg : CProgram :=
  { caps := #[]
    defs := #[
      { name := "id_u64"
        unfold := false
        piKind := .pure
        params := [{ mult := .many, ty := u64TyTerm }]
        retTy := u64TyTerm
        body := .var 0 },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := u64TyTerm
        body := .letIn .zero (.pi .pure .many u64TyTerm u64TyTerm)
          (.ann (.lam (.var 0)) (.pi .pure .many u64TyTerm u64TyTerm))
          (.unitRec u64TyTerm (.ann .unitLit .unitTy)
            (.app (.ann (.defRef 0) (.pi .pure .many u64TyTerm u64TyTerm))
              (.ann (u64LitTerm 42) u64TyTerm))) }
    ]
    mainId := 1 }

private def neverTrapProg : CProgram :=
  { caps := #[trapDecl]
    defs := #[
      { name := "abort_u64"
        unfold := false
        piKind := .cap
        params := [{ mult := .one, ty := .capRef 0 }]
        retTy := u64TyTerm
        body := .neverRec u64TyTerm (.trapAbort .contractViolation (.var 0)) },
      { name := "main"
        unfold := false
        piKind := .cap
        params := [{ mult := .one, ty := .capRef 0 }]
        retTy := u64TyTerm
        body := .app (.defRef 0) (.var 0) }
    ]
    mainId := 1 }

private def evalQuote (prog : CProgram) (env : List Val) (lvl : Nat)
    (t : Term) : Except CoreError Term := do
  let v <- eval defaultFuel prog env t
  quote defaultFuel prog lvl v

private def eraseAndRun (prog : CProgram) :
    Except CoreError (Except Trap Value) := do
  let rProg <- eraseProgram prog
  .ok (Fun.Runtime.eval rProg)

private def isTypeError : Except CoreError Unit -> Bool
  | .error (.typeError _) => true
  | _ => false

private def assertEq {A : Type} [BEq A] [ToString A]
    (name : String) (actual expected : A) : IO Bool := do
  if actual == expected then
    return true
  else
    IO.eprintln s!"[Core FAIL] {name}: expected {expected}, got {actual}"
    return false

private def testNbE : IO Bool := do
  let mut ok := true
  let betaTerm : Term :=
    .app (.lam (.primBin .wrappingAdd .u64 (.var 0) (u64LitTerm 2)))
      (u64LitTerm 40)
  ok := ok && (<- assertEq "beta + wrappingAdd folds to 42"
    (evalQuote emptyProg [] 0 betaTerm) (.ok (u64LitTerm 42)))

  ok := ok && (<- assertEq "NbE u8 wrappingAdd 255 + 1 folds to 0"
    (evalQuote emptyProg [] 0
      (.primBin .wrappingAdd .u8 (intLitOf .u8 255) (intLitOf .u8 1)))
    (.ok (intLitOf .u8 0)))
  ok := ok && (<- assertEq "NbE u8 wrappingSub 0 - 1 folds to 255"
    (evalQuote emptyProg [] 0
      (.primBin .wrappingSub .u8 (intLitOf .u8 0) (intLitOf .u8 1)))
    (.ok (intLitOf .u8 255)))
  ok := ok && (<- assertEq "NbE s8 wrappingSub -128 - 1 folds to 127"
    (evalQuote emptyProg [] 0
      (.primBin .wrappingSub .s8 (intLitOf .s8 (-128)) (intLitOf .s8 1)))
    (.ok (intLitOf .s8 127)))
  ok := ok && (<- assertEq "NbE u8 wrappingMul 16 * 16 folds to 0"
    (evalQuote emptyProg [] 0
      (.primBin .wrappingMul .u8 (intLitOf .u8 16) (intLitOf .u8 16)))
    (.ok (intLitOf .u8 0)))
  ok := ok && (<- assertEq "NbE s8 wrappingMul 10 * -3 folds to -30"
    (evalQuote emptyProg [] 0
      (.primBin .wrappingMul .s8 (intLitOf .s8 10) (intLitOf .s8 (-3))))
    (.ok (intLitOf .s8 (-30))))
  ok := ok && (<- assertEq "NbE s8 lt -1 < 0 folds to true"
    (evalQuote emptyProg [] 0
      (.primBin .lt .s8 (intLitOf .s8 (-1)) (intLitOf .s8 0)))
    (.ok (.boolLit true)))
  ok := ok && (<- assertEq "NbE mismatched literal types stay neutral"
    (evalQuote emptyProg [] 0
      (.primBin .wrappingAdd .u8 (u64LitTerm 1) (intLitOf .u8 2)))
    (.ok (.primBin .wrappingAdd .u8 (u64LitTerm 1) (intLitOf .u8 2))))

  let piTyVal : Val :=
    .pi .pure .many (.intTy .u64) { env := [], body := u64TyTerm }
  let fVal : Val := .neu (.var 0)
  let etaVal : Val :=
    .lam { env := [fVal], body := .app (.var 1) (.var 0) }
  ok := ok && (<- assertEq "pi eta equivalence"
    (conv defaultFuel emptyProg [piTyVal] piTyVal etaVal fVal) (.ok true))

  let expProg : CProgram := {
    caps := #[trapDecl]
    defs := #[
      { name := "unfold_add1"
        unfold := true
        piKind := .pure
        params := [{ mult := .many, ty := u64TyTerm }]
        retTy := u64TyTerm
        body := .primBin .wrappingAdd .u64 (.var 0) (u64LitTerm 1) },
      { name := "opaque_add1"
        unfold := false
        piKind := .pure
        params := [{ mult := .many, ty := u64TyTerm }]
        retTy := u64TyTerm
        body := .primBin .wrappingAdd .u64 (.var 0) (u64LitTerm 1) },
      { name := "unfold_cap_fn"
        unfold := true
        piKind := .cap
        params := [{ mult := .many, ty := u64TyTerm }]
        retTy := u64TyTerm
        body := .primBin .wrappingAdd .u64 (.var 0) (u64LitTerm 1) }
    ]
    mainId := 0
  }
  ok := ok && (<- assertEq "unfold pure defRef unfolds"
    (evalQuote expProg [] 0 (.app (.defRef 0) (u64LitTerm 41)))
    (.ok (u64LitTerm 42)))
  ok := ok && (<- assertEq "opaque pure defRef stays neutral"
    (evalQuote expProg [] 0 (.app (.defRef 1) (u64LitTerm 41)))
    (.ok (.app (.defRef 1) (u64LitTerm 41))))
  ok := ok && (<- assertEq "unfold cap defRef stays neutral"
    (evalQuote expProg [] 0 (.app (.defRef 2) (u64LitTerm 41)))
    (.ok (.app (.defRef 2) (u64LitTerm 41))))

  ok := ok && (<- assertEq "NbE unitRec on unitLit reduces to body"
    (evalQuote emptyProg [] 0 (.unitRec u64TyTerm .unitLit (u64LitTerm 42)))
    (.ok (u64LitTerm 42)))

  let recUnfoldProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "loop"
      unfold := true
      piKind := .pure
      params := []
      retTy := u64TyTerm
      body := .defRef 0
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "self-recursive unfold defRef hits outOfFuel"
    (eval 10 recUnfoldProg [] (.defRef 0) |>.map (fun _ => true))
    (.error .outOfFuel))

  let tupleTerm : Term := .tupleLit [u64LitTerm 10, u64LitTerm 32]
  ok := ok && (<- assertEq "NbE tupleProj beta-reduces tupleLit"
    (evalQuote emptyProg [] 0
      (.primBin .wrappingAdd .u64
        (.tupleProj 0 2 tupleTerm) (.tupleProj 1 2 tupleTerm)))
    (.ok (u64LitTerm 42)))

  let tupleTyVal : Val :=
    .tupleTy false [] [.intTy .u64, .intTy .u64]
  let pVal : Val := .neu (.var 0)
  let etaTupleVal : Val :=
    .tupleLit [.neu (.tupleProj 0 2 (.var 0)), .neu (.tupleProj 1 2 (.var 0))]
  ok := ok && (<- assertEq "tuple eta equivalence"
    (conv defaultFuel emptyProg [tupleTyVal] tupleTyVal pVal etaTupleVal)
    (.ok true))

  let nzTyVal : Val :=
    .refineTy (.intTy .u64)
      { env := [], body := .isTrue (.primBin .ne .u64 (.var 0) (u64LitTerm 0)) }
  let etaRefVal : Val :=
    .refineMk (.neu (.unrefine (.var 0))) (.neu (.proofOf (.var 0)))
  ok := ok && (<- assertEq "refine eta equivalence"
    (conv defaultFuel emptyProg [nzTyVal] nzTyVal pVal etaRefVal)
    (.ok true))

  let xVar : Val := .neu (.var 0)
  let yVar : Val := .neu (.var 1)
  let propEnv2 : List Val := [.intTy .u64, .intTy .u64]
  let pXNe0 : Val :=
    .isTrue (.neu (.primBin .ne .u64 xVar (.intLit (IntVal.u64 0))))
  let pYNe0 : Val :=
    .isTrue (.neu (.primBin .ne .u64 yVar (.intLit (IntVal.u64 0))))
  let andXY : Val := .propAnd pXNe0 { env := [pYNe0], body := .var 1 }
  let andYX : Val := .propAnd pYNe0 { env := [pXNe0], body := .var 1 }
  let andXX : Val := .propAnd pXNe0 { env := [pXNe0], body := .var 1 }
  ok := ok && (<- assertEq "Prop clause-set commutativity"
    (conv defaultFuel emptyProg propEnv2 .prop andXY andYX) (.ok true))
  ok := ok && (<- assertEq "Prop clause-set idempotence"
    (conv defaultFuel emptyProg propEnv2 .prop andXX pXNe0) (.ok true))

  let nzTerm : Term :=
    .refineTy u64TyTerm (.isTrue (.primBin .ne .u64 (.var 0) (u64LitTerm 0)))
  let tupNzNz : Val := .tupleTy false [] [nzTerm, nzTerm]
  let tupU64U64 : Term := .tupleTy [u64TyTerm, u64TyTerm]
  let outerRef : Term :=
    .refineTy
      (.refineTy tupU64U64
        (.isTrue (.primBin .ne .u64 (.tupleProj 1 2 (.var 0)) (u64LitTerm 0))))
      (.isTrue (.primBin .ne .u64 (.tupleProj 0 2 (.var 0)) (u64LitTerm 0)))
  let outerRefVal <-
    match eval defaultFuel emptyProg [] outerRef with
    | .ok v => pure v
    | .error e => do
      IO.eprintln s!"[Core FAIL] eval outerRef: {e}"
      pure .unitTy
  ok := ok && (<- assertEq "component vs outer tuple refinement equivalence"
    (conv defaultFuel emptyProg [] (.space 0) tupNzNz outerRefVal) (.ok true))

  let polyAA : Term := .tupleTy [.var 0, .var 1]
  let polyAAVal <-
    match eval defaultFuel emptyProg [nzTyVal] polyAA with
    | .ok v => pure v
    | .error e => do
      IO.eprintln s!"[Core FAIL] eval polyAA: {e}"
      pure .unitTy
  let polyMsg := "polymorphic (A, A)[A := NonZero] == (NonZero, NonZero)"
  ok := ok && (<- assertEq polyMsg
    (conv defaultFuel emptyProg [] (.space 0) polyAAVal tupNzNz) (.ok true))

  let depCls1 : Term :=
    .propAnd (.isTrue (.primBin .ne .u64 (.var 0) (u64LitTerm 0)))
      (.propAnd (.isTrue (.primBin .ne .u64 (.var 2) (u64LitTerm 0)))
        (.isTrue (.primBin .lt .u64 (u64LitTerm 1)
          (.divUnchecked .div .u64 (u64LitTerm 10) (.var 2)
            (.var 1) .trueIntro))))
  let depCls2 : Term :=
    .propAnd (.isTrue (.primBin .ne .u64 (.var 1) (u64LitTerm 0)))
      (.propAnd (.isTrue (.primBin .ne .u64 (.var 1) (u64LitTerm 0)))
        (.isTrue (.primBin .lt .u64 (u64LitTerm 1)
          (.divUnchecked .div .u64 (u64LitTerm 10) (.var 2)
            (.var 0) .trueIntro))))
  let depV1 <-
    match eval defaultFuel emptyProg [xVar, yVar] depCls1 with
    | .ok v => pure v
    | .error _ => pure .propTrue
  let depV2 <-
    match eval defaultFuel emptyProg [xVar, yVar] depCls2 with
    | .ok v => pure v
    | .error _ => pure .propTrue
  ok := ok && (<- assertEq "dependent reordered clauses equivalence"
    (conv defaultFuel emptyProg propEnv2 .prop depV1 depV2) (.ok true))

  let bVar : Val := .neu (.var 0)
  let falseSrc : Val := .isTrue (.boolLit false)
  let xNe0 : Val :=
    .isTrue (.neu (.primBin .ne .u64 (.neu (.var 1)) (.intLit (IntVal.u64 0))))
  let bAndX : Val := .propAnd (.isTrue bVar)
    { env := [xNe0], body := .var 1 }
  ok := ok && (<- assertEq "isTrue false explosion"
    (clauseSubset defaultFuel emptyProg [.intTy .u64, .boolTy]
      falseSrc xNe0)
    (.ok true))
  ok := ok && (<- assertEq "b := false substitution preserves clauseSubset"
    (clauseSubset defaultFuel emptyProg [.intTy .u64, .boolTy]
      bAndX (.isTrue bVar))
    (.ok true))
  let falseAndX : Val := .propAnd falseSrc
    { env := [xNe0], body := .var 1 }
  ok := ok && (<- assertEq "b := false substitution target also holds"
    (clauseSubset defaultFuel emptyProg [.intTy .u64] falseAndX falseSrc)
    (.ok true))

  let tup3 : Val := .tupleTy false [] [.intTy .u64, .intTy .u64, .intTy .u64]
  let tupNested : Val :=
    .tupleTy false []
      [ .intTy .u64,
        .tupleTy [.intTy .u64, .intTy .u64] ]
  ok := ok && (<- assertEq "(u64, u64, u64) != (u64, (u64, u64))"
    (conv defaultFuel emptyProg [] (.space 0) tup3 tupNested) (.ok false))

  let baseATy : Term := .refineTy (.baseOf (.var 0)) (.predOf (.var 1) (.var 0))
  let baseAVal <-
    match eval defaultFuel emptyProg [.neu (.var 0)] baseATy with
    | .ok v => pure v
    | .error _ => pure .unitTy
  ok := ok && (<- assertEq "refineTy (baseOf A) (predOf A) == A"
    (conv defaultFuel emptyProg [.space 0] (.space 0) baseAVal (.neu (.var 0)))
    (.ok true))

  let trivRef : Val :=
    .refineTy (.intTy .u64) { env := [], body := .propTrue }
  ok := ok && (<- assertEq "(x: u64, where true) == u64"
    (conv defaultFuel emptyProg [] (.space 0) trivRef (.intTy .u64)) (.ok true))

  ok := ok && (<- assertEq "NbE lower (lift v) reduces to v"
    (evalQuote emptyProg [] 0 (.lower (.lift (u64LitTerm 42))))
    (.ok (u64LitTerm 42)))

  let liftTyVal : Val := .liftTy 1 (.intTy .u64)
  let xVal : Val := .neu (.var 0)
  let etaLiftVal : Val := .lift (.neu (.lower (.var 0)))
  ok := ok && (<- assertEq "lift eta equivalence"
    (conv defaultFuel emptyProg [liftTyVal] liftTyVal xVal etaLiftVal)
    (.ok true))

  let stuckApp : Term := .app (u64LitTerm 0) (u64LitTerm 0)
  ok := ok && (<- assertEq "NbE boolRec true short-circuits elseBranch"
    (evalQuote emptyProg [] 0
      (.boolRec u64TyTerm (.boolLit true) (u64LitTerm 1) stuckApp))
    (.ok (u64LitTerm 1)))
  ok := ok && (<- assertEq "NbE boolRec false short-circuits thenBranch"
    (evalQuote emptyProg [] 0
      (.boolRec u64TyTerm (.boolLit false) stuckApp (u64LitTerm 2)))
    (.ok (u64LitTerm 2)))

  let neuBoolRec : Term :=
    .boolRec u64TyTerm (.var 0) (u64LitTerm 1) (u64LitTerm 2)
  ok := ok && (<- assertEq "NbE boolRec on neutral scrutinee stays neutral"
    (evalQuote emptyProg [.neu (.var 0)] 1 neuBoolRec) (.ok neuBoolRec))

  let mkNot (t : Term) : Term :=
    .boolRec .boolTy t (.boolLit false) (.boolLit true)
  let twoIntEnv : List Val := [.neu (.var 1), .neu (.var 0)]
  ok := ok && (<- assertEq "NbE not (a == b) reduces to a != b"
    (evalQuote emptyProg twoIntEnv 2
      (mkNot (.primBin .eq .s8 (.var 1) (.var 0))))
    (.ok (.primBin .ne .s8 (.var 1) (.var 0))))
  ok := ok && (<- assertEq "NbE not (a != b) reduces to a == b"
    (evalQuote emptyProg twoIntEnv 2
      (mkNot (.primBin .ne .s8 (.var 1) (.var 0))))
    (.ok (.primBin .eq .s8 (.var 1) (.var 0))))
  ok := ok && (<- assertEq "NbE not (a < b) reduces to b <= a"
    (evalQuote emptyProg twoIntEnv 2
      (mkNot (.primBin .lt .s8 (.var 1) (.var 0))))
    (.ok (.primBin .le .s8 (.var 0) (.var 1))))
  ok := ok && (<- assertEq "NbE not (a <= b) reduces to b < a"
    (evalQuote emptyProg twoIntEnv 2
      (mkNot (.primBin .le .s8 (.var 1) (.var 0))))
    (.ok (.primBin .lt .s8 (.var 0) (.var 1))))
  ok := ok && (<- assertEq "NbE not (not b) reduces to b"
    (evalQuote emptyProg [.neu (.var 0)] 1 (mkNot (mkNot (.var 0))))
    (.ok (.var 0)))

  ok := ok && (<- assertEq "conv proof irrelevance on isTrue"
    (conv defaultFuel emptyProg [.boolTy] (.isTrue (.neu (.var 0)))
      .trueIntro (.neu (.var 0)))
    (.ok true))

  ok := ok && (<- assertEq "NbE divUnchecked constant-folds on nonzero"
    (evalQuote emptyProg [] 0
      (.divUnchecked .div .u64 (u64LitTerm 20) (u64LitTerm 4)
        .trueIntro .trueIntro))
    (.ok (u64LitTerm 5)))
  ok := ok && (<- assertEq "NbE s64 divUnchecked constant-folds -20 / 4 = -5"
    (evalQuote emptyProg [] 0
      (.divUnchecked .div .s64 (intLitOf .s64 (-20)) (intLitOf .s64 4)
        .trueIntro .trueIntro))
    (.ok (intLitOf .s64 (-5))))
  ok := ok && (<- assertEq "NbE rem constant-folds 20 % 6 = 2"
    (evalQuote emptyProg [] 0
      (.divUnchecked .rem .u64 (u64LitTerm 20) (u64LitTerm 6)
        .trueIntro .trueIntro))
    (.ok (u64LitTerm 2)))
  ok := ok && (<- assertEq "NbE s8 rem constant-folds -7 % 2 = -1"
    (evalQuote emptyProg [] 0
      (.divUnchecked .rem .s8 (intLitOf .s8 (-7)) (intLitOf .s8 2)
        .trueIntro .trueIntro))
    (.ok (intLitOf .s8 (-1))))
  ok := ok && (<- assertEq "NbE s8 rem constant-folds 7 % -2 = 1"
    (evalQuote emptyProg [] 0
      (.divUnchecked .rem .s8 (intLitOf .s8 7) (intLitOf .s8 (-2))
        .trueIntro .trueIntro))
    (.ok (intLitOf .s8 1)))

  let divZeroUnchecked : Term :=
    .divUnchecked .div .u64 (u64LitTerm 20) (u64LitTerm 0) (.var 0) .trueIntro
  ok := ok && (<- assertEq "NbE divUnchecked stays neutral on zero"
    (evalQuote emptyProg [.neu (.var 0)] 1 divZeroUnchecked)
    (.ok divZeroUnchecked))

  let divOvUnchecked : Term :=
    .divUnchecked .div .s8 (intLitOf .s8 (-128)) (intLitOf .s8 (-1))
      .trueIntro (.var 0)
  ok := ok && (<- assertEq "NbE s8 divUnchecked stays neutral on MIN / -1"
    (evalQuote emptyProg [.neu (.var 0)] 1 divOvUnchecked)
    (.ok divOvUnchecked))

  let remOvUnchecked : Term :=
    .divUnchecked .rem .s8 (intLitOf .s8 (-128)) (intLitOf .s8 (-1))
      .trueIntro (.var 0)
  ok := ok && (<- assertEq "NbE s8 rem stays neutral on MIN % -1"
    (evalQuote emptyProg [.neu (.var 0)] 1 remOvUnchecked)
    (.ok remOvUnchecked))

  let divNeu1 : Val :=
    .neu (.divUnchecked .div .u64 (.intLit (IntVal.u64 20))
      (.intLit (IntVal.u64 0)) .trueIntro .trueIntro)
  let divNeu2 : Val :=
    .neu (.divUnchecked .div .u64 (.intLit (IntVal.u64 20))
      (.intLit (IntVal.u64 0)) (.neu (.var 0)) .trueIntro)
  ok := ok && (<- assertEq "convNeutral divUnchecked ignores proofs"
    (conv defaultFuel emptyProg [.isTrue (.boolLit false)] (.intTy .u64)
      divNeu1 divNeu2)
    (.ok true))

  let remNeu1 : Val :=
    .neu (.divUnchecked .rem .u64 (.intLit (IntVal.u64 20))
      (.intLit (IntVal.u64 0)) .trueIntro .trueIntro)
  let remNeu2 : Val :=
    .neu (.divUnchecked .rem .u64 (.intLit (IntVal.u64 20))
      (.intLit (IntVal.u64 0)) (.neu (.var 0)) .trueIntro)
  ok := ok && (<- assertEq "convNeutral rem ignores proofs"
    (conv defaultFuel emptyProg [.isTrue (.boolLit false)] (.intTy .u64)
      remNeu1 remNeu2)
    (.ok true))
  ok := ok && (<- assertEq "convNeutral rejects div vs rem op mismatch"
    (conv defaultFuel emptyProg [] (.intTy .u64) divNeu1 remNeu1)
    (.ok false))

  let divNeuS8 : Val :=
    .neu (.divUnchecked .div .s8
      (.intLit { ty := .s8, bits := BitVec.ofInt 8 (-128) })
      (.intLit { ty := .s8, bits := BitVec.ofInt 8 (-1) })
      .trueIntro (.neu (.var 0)))
  let divNeuS8' : Val :=
    .neu (.divUnchecked .div .s8
      (.intLit { ty := .s8, bits := BitVec.ofInt 8 (-128) })
      (.intLit { ty := .s8, bits := BitVec.ofInt 8 (-1) })
      .trueIntro .trueIntro)
  ok := ok && (<- assertEq "convNeutral s8 divUnchecked ignores noOvProof"
    (conv defaultFuel emptyProg [.isTrue (.boolLit false)] (.intTy .s8)
      divNeuS8 divNeuS8')
    (.ok true))

  let divNeuU8 : Val :=
    .neu (.divUnchecked .div .u8
      (.intLit { ty := .u8, bits := BitVec.ofNat 8 20 })
      (.intLit { ty := .u8, bits := BitVec.ofNat 8 0 }) .trueIntro .trueIntro)
  ok := ok && (<- assertEq "convNeutral divUnchecked rejects type mismatch"
    (conv defaultFuel emptyProg [] (.intTy .u64) divNeu1 divNeuU8)
    (.ok false))

  let opaquePropProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "opaque_div"
      unfold := false
      piKind := .pure
      params := [
        { mult := .many, ty := u64TyTerm },
        { mult := .zero
          ty := .isTrue (.primBin .ne .u64 (.var 0) (u64LitTerm 0)) }
      ]
      retTy := u64TyTerm
      body := .divUnchecked .div .u64 (u64LitTerm 10) (.var 1)
        (.var 0) .trueIntro
    }]
    mainId := 0
  }
  let xNeu : Val := .neu (.var 0)
  let appP1 : Val := .neu (.app (.app (.defRef 0) xNeu) (.neu (.var 1)))
  let appP2 : Val := .neu (.app (.app (.defRef 0) xNeu) (.neu (.var 2)))
  let propEnv : List Val :=
    [.isTrue (neZeroVal .u64 xNeu), .isTrue (neZeroVal .u64 xNeu), .intTy .u64]
  ok := ok && (<- assertEq "convNeutral app applies proof irrelevance"
    (conv defaultFuel opaquePropProg propEnv (.intTy .u64) appP1 appP2)
    (.ok true))

  let hoTy : Val := .pi .pure .many piTyVal { env := [], body := u64TyTerm }
  let hoEnv : List Val := [piTyVal, hoTy]
  let gNeu : Val := .neu (.var 1)
  let gEta : Val := .lam { env := [gNeu], body := .app (.var 1) (.var 0) }
  let hoApp1 : Val := .neu (.app (.var 0) gNeu)
  let hoApp2 : Val := .neu (.app (.var 0) gEta)
  ok := ok && (<- assertEq "convNeutral app applies pi eta to args"
    (conv defaultFuel emptyProg hoEnv (.intTy .u64) hoApp1 hoApp2) (.ok true))

  let neScrut : Neutral := .primBin .ne .u64 xNeu (.intLit (IntVal.u64 0))
  let u64Motive : Closure := { env := [], body := u64TyTerm }
  let brThen1 : Closure :=
    { env := [xNeu], body := .app (.app (.defRef 0) (.var 1)) (.var 0) }
  let brThen2 : Closure :=
    { env := [xNeu], body := .app (.app (.defRef 0) (.var 1)) .trueIntro }
  let brElse : Closure := { env := [], body := u64LitTerm 0 }
  let br1 : Val := .neu (.boolRec u64Motive neScrut brThen1 brElse)
  let br2 : Val := .neu (.boolRec u64Motive neScrut brThen2 brElse)
  ok := ok && (<- assertEq "convNeutral boolRec extends tyEnv with path proof"
    (conv defaultFuel opaquePropProg [.intTy .u64] (.intTy .u64) br1 br2)
    (.ok true))

  let refValTy : Val := .refineTy (.intTy .u64)
    { env := [], body := .isTrue (.primBin .ne .u64 (.var 0) (u64LitTerm 0)) }
  let unrefP : Val := .neu (.unrefine (.var 0))
  let proofP : Val := .neu (.proofOf (.var 0))
  let projApp1 : Val := .neu (.app (.app (.defRef 0) unrefP) proofP)
  let projApp2 : Val := .neu (.app (.app (.defRef 0) unrefP) .trueIntro)
  let depMsg := "convNeutral unrefine/proofOf synthesize dependent types"
  ok := ok && (<- assertEq depMsg
    (conv defaultFuel opaquePropProg [refValTy] (.intTy .u64)
      projApp1 projApp2)
    (.ok true))

  let lowApp : Val := .neu (.app (.lower (.var 0)) (.intLit (IntVal.u64 5)))
  ok := ok && (<- assertEq "convNeutral lower synthesizes lifted Pi type"
    (conv defaultFuel emptyProg [.liftTy 1 piTyVal] (.intTy .u64) lowApp lowApp)
    (.ok true))

  ok := ok && (<- assertEq "convNeutral rejects out-of-bounds var level"
    (conv defaultFuel emptyProg [.intTy .u64] (.intTy .u64)
      (.neu (.var 2)) (.neu (.var 2)))
    (.error (.invalidVar 2)))
  return ok

private def testErase : IO Bool := do
  let mut ok := true
  ok := ok && (<- assertEq "erased letIn preserves de Bruijn indices"
    (eraseAndRun letSandwichProg) (.ok (.ok (u64Val 42))))
  ok := ok && (<- assertEq "eraseAndRun unitRec + ann returns 42"
    (eraseAndRun unitAnnProg) (.ok (.ok (u64Val 42))))
  ok := ok && (<- assertEq "eraseAndRun neverRec traps contractViolation"
    (eraseAndRun neverTrapProg) (.ok (.error .contractViolation)))

  let fsDecl : CCapDecl := {
    name := "FileSystem"
    fields := [{ name := "fd", ty := u64TyTerm }]
  }
  let caps : Array CCapDecl := #[trapDecl, fsDecl]
  ok := ok && (<- assertEq "Trap is ZST"
    (isZeroSizeCap caps (.capRef 0)) true)
  ok := ok && (<- assertEq "FileSystem with 1 field is not ZST"
    (isZeroSizeCap caps (.capRef 1)) false)

  ok := ok && (<- assertEq "erase rejects reference to erased var"
    (eraseProgram erasedVarRefProg |>.map (fun _ => true))
    (.error (.eraseError "reference to erased variable")))
  ok := ok && (<- assertEq "erase rejects forward call"
    (eraseProgram forwardCallProg |>.map (fun _ => true))
    (.error (.eraseError "forward or recursive call to def 1")))

  ok := ok && (<- assertEq "erase rejects non-runtime term in value position"
    (eraseProgram (pureMain u64TyTerm) |>.map (fun _ => true))
    (.error (.eraseError "non-runtime term in erased value position")))

  let rtTupleProg := pureMain
    (.letIn .many (.tupleTy [u64TyTerm, u64TyTerm])
      (.tupleLit [u64LitTerm 10, u64LitTerm 32])
      (.primBin .wrappingAdd .u64
        (.tupleProj 0 2 (.var 0))
        (.tupleProj 1 2 (.var 0))))
  ok := ok && (<- assertEq "eraseAndRun runtime tuple + tupleProj returns 42"
    (eraseAndRun rtTupleProg) (.ok (.ok (u64Val 42))))

  let rtTuple3Prog := pureMain
    (.letIn .many (.tupleTy [u64TyTerm, u64TyTerm, u64TyTerm])
      (.tupleLit [u64LitTerm 10, u64LitTerm 12, u64LitTerm 20])
      (.primBin .wrappingAdd .u64
        (.tupleProj 0 3 (.var 0))
        (.primBin .wrappingAdd .u64
          (.tupleProj 1 3 (.var 0))
          (.tupleProj 2 3 (.var 0)))))
  ok := ok && (<- assertEq "eraseAndRun 3-tuple tupleLit/tupleProj returns 42"
    (eraseAndRun rtTuple3Prog) (.ok (.ok (u64Val 42))))

  let refineMkProg := pureMain (.refineMk (u64LitTerm 42) .trueIntro)
  ok := ok && (<- assertEq "refineMk erases directly to RExpr.int"
    (eraseProgram refineMkProg)
    (.ok {
      funcs := #[{ arity := 0, body := .int (IntVal.u64 42) }]
      mainId := 0
    }))

  let erasedProofProg := pureMain (.proofOf (u64LitTerm 42))
  ok := ok && (<- assertEq "erase rejects proofOf in runtime expr"
    (eraseProgram erasedProofProg |>.map (fun _ => true))
    (.error (.eraseError "non-runtime term in erased value position")))

  let liftLowerProg := pureMain (.lower (.lift (u64LitTerm 42)))
  ok := ok && (<- assertEq "lift/lower erase transparently to RExpr.int"
    (eraseProgram liftLowerProg)
    (.ok {
      funcs := #[{ arity := 0, body := .int (IntVal.u64 42) }]
      mainId := 0
    }))

  let s8DivProg := pureMain
    (.divUnchecked .div .s8 (intLitOf .s8 (-20)) (intLitOf .s8 4)
      .trueIntro .trueIntro) #[] (.intTy .s8)
  ok := ok && (<- assertEq "eraseAndRun s8 divUnchecked -20 / 4 = -5"
    (eraseAndRun s8DivProg) (.ok (.ok (intValOf .s8 (-5)))))

  let s8SubMulProg := pureMain
    (.primBin .wrappingSub .s8
      (.primBin .wrappingMul .s8 (intLitOf .s8 10) (intLitOf .s8 (-3)))
      (intLitOf .s8 5)) #[] (.intTy .s8)
  ok := ok && (<- assertEq "eraseAndRun s8 (10 * -3) - 5 = -35"
    (eraseAndRun s8SubMulProg) (.ok (.ok (intValOf .s8 (-35)))))

  let s8RemNegProg := pureMain
    (.divUnchecked .rem .s8 (intLitOf .s8 (-7)) (intLitOf .s8 2)
      .trueIntro .trueIntro) #[] (.intTy .s8)
  ok := ok && (<- assertEq "eraseAndRun s8 rem -7 % 2 = -1"
    (eraseAndRun s8RemNegProg) (.ok (.ok (intValOf .s8 (-1)))))

  let s8RemPosNegProg := pureMain
    (.divUnchecked .rem .s8 (intLitOf .s8 7) (intLitOf .s8 (-2))
      .trueIntro .trueIntro) #[] (.intTy .s8)
  ok := ok && (<- assertEq "eraseAndRun s8 rem 7 % -2 = 1"
    (eraseAndRun s8RemPosNegProg) (.ok (.ok (intValOf .s8 1))))
  return ok

private def testCheck : IO Bool := do
  let mut ok := true
  ok := ok && (<- assertEq "checkProgram accepts zero-mult + cap letIn"
    (checkProgram defaultFuel letSandwichProg) (.ok ()))
  ok := ok && (<- assertEq "checkProgram accepts unitRec + ann"
    (checkProgram defaultFuel unitAnnProg) (.ok ()))
  ok := ok && (<- assertEq "checkProgram accepts neverRec over trapAbort"
    (checkProgram defaultFuel neverTrapProg) (.ok ()))

  let comptimeLetProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "id_u64"
        unfold := true
        piKind := .pure
        params := [{ mult := .many, ty := u64TyTerm }]
        retTy := u64TyTerm
        body := .var 0 },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := u64TyTerm
        body := .letIn .zero (.space 0) u64TyTerm
          (.letIn .many (.var 0) (u64LitTerm 42)
            (.app (.defRef 0) (.var 0))) }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram accepts comptime type alias let"
    (checkProgram defaultFuel comptimeLetProg) (.ok ()))

  ok := ok && (<- assertEq "checkProgram rejects erased var at runtime"
    (isTypeError (checkProgram defaultFuel erasedVarRefProg)) true)

  let capInErasedProg :=
    capMain (.letIn .zero (.space 0) (.var 0) (u64LitTerm 0))
  ok := ok && (<- assertEq "checkProgram rejects cap var in erased position"
    (isTypeError (checkProgram defaultFuel capInErasedProg)) true)

  ok := ok && (<- assertEq "checkProgram rejects forward defRef"
    (isTypeError (checkProgram defaultFuel forwardCallProg)) true)

  let piCapComptimeProg : CProgram := {
    caps := #[trapDecl]
    defs := #[
      { name := "bad"
        unfold := false
        piKind := .pure
        params := [{
          mult := .zero
          ty := .pi .cap .many (.capRef 0) u64TyTerm
        }]
        retTy := u64TyTerm
        body := u64LitTerm 0 },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := u64TyTerm
        body := u64LitTerm 0 }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram rejects pi.cap in comptime param"
    (isTypeError (checkProgram defaultFuel piCapComptimeProg)) true)

  let trapInPureProg := pureMain
    (.neverRec u64TyTerm (.trapAbort .contractViolation (u64LitTerm 0)))
    #[trapDecl]
  ok := ok && (<- assertEq "checkProgram rejects trapAbort in pure def"
    (isTypeError (checkProgram defaultFuel trapInPureProg)) true)

  let trapInErasedProg := capMain
    (.letIn .zero .neverTy (.trapAbort .contractViolation (.var 0))
      (u64LitTerm 0))
  ok := ok && (<- assertEq "checkProgram rejects trapAbort in erased position"
    (isTypeError (checkProgram defaultFuel trapInErasedProg)) true)

  let badMotiveProg := pureMain (.unitRec (.space 0) .unitLit u64TyTerm)
  ok := ok && (<- assertEq "checkProgram rejects Space 1 runtime unitRec motive"
    (isTypeError (checkProgram defaultFuel badMotiveProg)) true)

  let depTupleProg := pureMain
    (.letIn .many
      (.tupleTy [.boolTy, .boolRec (.space 0) (.var 0) u64TyTerm .unitTy])
      (.tupleLit [.boolLit true, u64LitTerm 42])
      (.tupleProj 1 2 (.var 0)))
  ok := ok && (<- assertEq "checkProgram accepts dependent tupleTy"
    (checkProgram defaultFuel depTupleProg) (.ok ()))
  ok := ok && (<- assertEq "eraseAndRun dependent tupleTy returns 42"
    (eraseAndRun depTupleProg) (.ok (.ok (u64Val 42))))

  let refineCheckProg := pureMain
    (.letIn .many (.refineTy u64TyTerm .propTrue)
      (.refineMk (u64LitTerm 42) .trueIntro)
      (.unrefine (.var 0)))
  ok := ok && (<- assertEq "checkProgram accepts refineMk + unrefine"
    (checkProgram defaultFuel refineCheckProg) (.ok ()))

  let typeDefProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "NonZero"
        unfold := true
        piKind := .pure
        params := []
        retTy := .space 0
        body := .refineTy u64TyTerm
          (.isTrue (.primBin .ne .u64 (.var 0) (u64LitTerm 0))) },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := u64TyTerm
        body := .letIn .many (.defRef 0)
          (.refineMk (u64LitTerm 42) .trueIntro)
          (.unrefine (.var 0)) }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram accepts compile-time type-level CDef"
    (checkProgram defaultFuel typeDefProg) (.ok ()))
  ok := ok && (<- assertEq "eraseAndRun with type-level CDef stub returns 42"
    (eraseAndRun typeDefProg) (.ok (.ok (u64Val 42))))

  let liftCheckProg := pureMain
    (.letIn .zero (.space 1)
      (.ann (.liftTy 1 u64TyTerm) (.space 1))
      (.letIn .zero (.var 0) (.lift (u64LitTerm 42))
        (.letIn .zero u64TyTerm (.lower (.var 0)) (u64LitTerm 42))))
  ok := ok && (<- assertEq "checkProgram accepts Lift 1 u64Ty : Space 1"
    (checkProgram defaultFuel liftCheckProg) (.ok ()))

  let capInTupleProg := pureMain
    (.letIn .zero (.space 0)
      (.tupleTy [.capRef 0, u64TyTerm]) (u64LitTerm 0)) #[trapDecl]
  ok := ok && (<- assertEq "checkProgram rejects Cap in tupleTy"
    (isTypeError (checkProgram defaultFuel capInTupleProg)) true)

  let runtimeProofOfProg := pureMain
    (.letIn .many (.refineTy u64TyTerm .propTrue)
      (.refineMk (u64LitTerm 42) .trueIntro)
      (.unitRec u64TyTerm (.proofOf (.var 0)) (u64LitTerm 0)))
  ok := ok && (<- assertEq "checkProgram rejects runtime proofOf"
    (isTypeError (checkProgram defaultFuel runtimeProofOfProg)) true)

  let spaceInSpace0Prog := pureMain
    (.letIn .zero (.space 0) (.space 0) (u64LitTerm 0))
  ok := ok && (<- assertEq "checkProgram rejects Space 0 : Space 0"
    (isTypeError (checkProgram defaultFuel spaceInSpace0Prog)) true)

  let impredicativePiProg := pureMain
    (.letIn .zero (.space 0)
      (.pi .pure .zero (.space 0) (.var 0)) (u64LitTerm 0))
  ok := ok && (<- assertEq "checkProgram rejects impredicative Pi in Space 0"
    (isTypeError (checkProgram defaultFuel impredicativePiProg)) true)

  let capInLiftProg := pureMain
    (.letIn .zero (.space 1) (.liftTy 1 (.capRef 0)) (u64LitTerm 0))
    #[trapDecl]
  ok := ok && (<- assertEq "checkProgram rejects Cap in Lift"
    (isTypeError (checkProgram defaultFuel capInLiftProg)) true)

  let depBoolRecProg := pureMain
    (.boolRec
      (.boolRec (.space 0) (.var 0) u64TyTerm .unitTy)
      (.boolLit true)
      (u64LitTerm 42)
      .unitLit)
  ok := ok && (<- assertEq "checkProgram accepts dependent boolRec motive"
    (checkProgram defaultFuel depBoolRecProg) (.ok ()))

  let badBranchProg := pureMain
    (.boolRec
      (.boolRec (.space 0) (.var 0) u64TyTerm .unitTy)
      (.boolLit true)
      .unitLit
      (u64LitTerm 42))
  ok := ok && (<- assertEq "checkProgram rejects dependent boolRec mismatch"
    (isTypeError (checkProgram defaultFuel badBranchProg)) true)

  let pathDivProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "safe_div"
        unfold := false
        piKind := .pure
        params := [
          { mult := .many, ty := u64TyTerm },
          { mult := .many, ty := u64TyTerm }
        ]
        retTy := u64TyTerm
        body := .boolRec u64TyTerm
          (.primBin .ne .u64 (.var 0) (u64LitTerm 0))
          (.divUnchecked .div .u64 (.var 2) (.var 1) (.var 0) .trueIntro)
          (u64LitTerm 0) },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := u64TyTerm
        body := .primBin .wrappingAdd .u64
          (.app (.app (.defRef 0) (u64LitTerm 20)) (u64LitTerm 4))
          (.app (.app (.defRef 0) (u64LitTerm 20)) (u64LitTerm 0)) }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram accepts path-dependent boolRec div"
    (checkProgram defaultFuel pathDivProg) (.ok ()))
  ok := ok && (<- assertEq "eraseAndRun path-dependent boolRec div = 5"
    (eraseAndRun pathDivProg) (.ok (.ok (u64Val 5))))

  let u8MainProg := pureMain
    (.primBin .wrappingAdd .u8 (intLitOf .u8 255) (intLitOf .u8 1))
    #[] (.intTy .u8)
  ok := ok && (<- assertEq "checkProgram accepts main returning u8"
    (checkProgram defaultFuel u8MainProg) (.ok ()))
  ok := ok && (<- assertEq "eraseAndRun u8 wrappingAdd 255 + 1 = 0"
    (eraseAndRun u8MainProg) (.ok (.ok (intValOf .u8 0))))

  let s64MainProg := pureMain
    (.divUnchecked .div .s64 (intLitOf .s64 (-20)) (intLitOf .s64 4)
      .trueIntro .trueIntro)
    #[] (.intTy .s64)
  ok := ok && (<- assertEq "checkProgram accepts main returning s64"
    (checkProgram defaultFuel s64MainProg) (.ok ()))
  ok := ok && (<- assertEq "eraseAndRun s64 divUnchecked -20 / 4 = -5"
    (eraseAndRun s64MainProg) (.ok (.ok (intValOf .s64 (-5)))))

  let u8SubMulCheckProg := pureMain
    (.primBin .wrappingSub .u8
      (.primBin .wrappingMul .u8 (intLitOf .u8 16) (intLitOf .u8 16))
      (intLitOf .u8 1))
    #[] (.intTy .u8)
  ok := ok && (<- assertEq "checkProgram accepts wrappingSub and wrappingMul"
    (checkProgram defaultFuel u8SubMulCheckProg) (.ok ()))
  ok := ok && (<- assertEq "eraseAndRun u8 (16 * 16) - 1 = 255"
    (eraseAndRun u8SubMulCheckProg) (.ok (.ok (intValOf .u8 255))))

  let mismatchPrimProg := pureMain
    (.primBin .wrappingAdd .u8 (intLitOf .u8 1) (u64LitTerm 2))
    #[] (.intTy .u8)
  ok := ok && (<- assertEq "checkProgram rejects u8/u64 mismatch in primBin"
    (isTypeError (checkProgram defaultFuel mismatchPrimProg)) true)

  let mismatchDivProg := pureMain
    (.divUnchecked .div .u8 (intLitOf .u8 4) (u64LitTerm 2)
      .trueIntro .trueIntro)
    #[] (.intTy .u8)
  ok := ok &&
    (<- assertEq "checkProgram rejects u8/u64 mismatch in divUnchecked"
      (isTypeError (checkProgram defaultFuel mismatchDivProg)) true)

  let s8SafeDivProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "safe_s8_div"
        unfold := false
        piKind := .pure
        params := [
          { mult := .many, ty := .intTy .s8 },
          { mult := .many, ty := .intTy .s8 }
        ]
        retTy := .intTy .s8
        body := .boolRec (.intTy .s8)
          (.primBin .ne .s8 (.var 0) (intLitOf .s8 0))
          (.boolRec (.intTy .s8)
            (.boolRec .boolTy
              (.primBin .ne .s8 (.var 2) (intLitOf .s8 (-128)))
              (.boolLit true)
              (.primBin .ne .s8 (.var 2) (intLitOf .s8 (-1))))
            (.divUnchecked .div .s8 (.var 3) (.var 2) (.var 1) (.var 0))
            (intLitOf .s8 0))
          (intLitOf .s8 0) },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := .intTy .s8
        body := .primBin .wrappingAdd .s8
          (.app (.app (.defRef 0) (intLitOf .s8 (-128))) (intLitOf .s8 2))
          (.app (.app (.defRef 0) (intLitOf .s8 (-128))) (intLitOf .s8 (-1))) }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram accepts path-dependent s8 divUnchecked"
    (checkProgram defaultFuel s8SafeDivProg) (.ok ()))
  ok := ok && (<- assertEq "eraseAndRun path-dependent s8 divUnchecked = -64"
    (eraseAndRun s8SafeDivProg) (.ok (.ok (intValOf .s8 (-64)))))

  let s8MinDivNeg1Prog := pureMain
    (.divUnchecked .div .s8 (intLitOf .s8 (-128)) (intLitOf .s8 (-1))
      .trueIntro .trueIntro)
    #[] (.intTy .s8)
  ok := ok && (<- assertEq "checkProgram rejects s8 MIN / -1 overflow"
    (isTypeError (checkProgram defaultFuel s8MinDivNeg1Prog)) true)

  let s8MinRemNeg1Prog := pureMain
    (.divUnchecked .rem .s8 (intLitOf .s8 (-128)) (intLitOf .s8 (-1))
      .trueIntro .trueIntro)
    #[] (.intTy .s8)
  ok := ok && (<- assertEq "checkProgram rejects s8 MIN % -1 overflow"
    (isTypeError (checkProgram defaultFuel s8MinRemNeg1Prog)) true)

  let s8RemSafeProg := pureMain
    (.divUnchecked .rem .s8 (intLitOf .s8 (-7)) (intLitOf .s8 2)
      .trueIntro .trueIntro)
    #[] (.intTy .s8)
  ok := ok && (<- assertEq "checkProgram accepts safe s8 rem -7 % 2"
    (checkProgram defaultFuel s8RemSafeProg) (.ok ()))

  let s8UnprovenParamProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "bad_s8_div"
        unfold := false
        piKind := .pure
        params := [
          { mult := .many, ty := .intTy .s8 },
          { mult := .many, ty := .intTy .s8 }
        ]
        retTy := .intTy .s8
        body := .boolRec (.intTy .s8)
          (.primBin .ne .s8 (.var 0) (intLitOf .s8 0))
          (.divUnchecked .div .s8 (.var 2) (.var 1) (.var 0) .trueIntro)
          (intLitOf .s8 0) },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := .intTy .s8
        body := .app (.app (.defRef 0) (intLitOf .s8 10)) (intLitOf .s8 2) }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram rejects unproven signed div overflow"
    (isTypeError (checkProgram defaultFuel s8UnprovenParamProg)) true)

  let propRulesProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "use_prop"
        unfold := false
        piKind := .pure
        params := [
          { mult := .many, ty := .boolTy },
          { mult := .zero, ty := .isTrue (.var 0) }
        ]
        retTy := u64TyTerm
        body := .letIn .zero (.space 1) .prop
          (.letIn .zero (.space 0)
            (.pi .pure .zero (.isTrue (.var 2)) u64TyTerm)
            (.letIn .zero (.isTrue (.var 3))
              (.ann (.var 2) (.isTrue (.var 3)))
              (.boolRec u64TyTerm (.var 4) (u64LitTerm 1)
                (.letIn .zero (.isTrue (.boolRec .boolTy (.var 5)
                    (.boolLit false) (.boolLit true)))
                  (.var 0) (u64LitTerm 2))))) },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := u64TyTerm
        body := .app (.app (.defRef 0) (.boolLit true)) .trueIntro }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram accepts Prop in Pi/letIn/ann/else"
    (checkProgram defaultFuel propRulesProg) (.ok ()))

  let propRefineProg := pureMain
    (.letIn .many (.refineTy .unitTy .propTrue)
      (.refineMk .unitLit .trueIntro)
      (.unitRec u64TyTerm (.unrefine (.var 0)) (u64LitTerm 42)))
  ok := ok && (<- assertEq "checkProgram accepts refineTy with Prop"
    (checkProgram defaultFuel propRefineProg) (.ok ()))
  ok := ok && (<- assertEq "eraseAndRun refineTy with Prop = 42"
    (eraseAndRun propRefineProg) (.ok (.ok (u64Val 42))))

  let badDivProofProg := pureMain
    (.divUnchecked .div .u64 (u64LitTerm 20) (u64LitTerm 0)
      .trueIntro .trueIntro)
  ok := ok && (<- assertEq "checkProgram rejects divUnchecked with bad proof"
    (isTypeError (checkProgram defaultFuel badDivProofProg)) true)

  let runtimeTrueIntroProg := pureMain .trueIntro
  ok := ok && (<- assertEq "checkProgram rejects trueIntro at runtime"
    (isTypeError (checkProgram defaultFuel runtimeTrueIntroProg)) true)

  let mainErasedPropProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      unfold := false
      piKind := .pure
      params := [{ mult := .zero, ty := .isTrue (.boolLit false) }]
      retTy := u64TyTerm
      body := .divUnchecked .div .u64 (u64LitTerm 20) (u64LitTerm 0)
        (.var 0) .trueIntro
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram rejects main with erased Prop param"
    (isTypeError (checkProgram defaultFuel mainErasedPropProg)) true)
  ok := ok && (<- assertEq "eraseProgram rejects main with erased Prop param"
    (eraseProgram mainErasedPropProg |>.map (fun _ => true))
    (.error (.eraseError "main cannot have erased parameters")))

  let capBoolProg (mainBody : Term) : CProgram := {
    caps := #[trapDecl]
    defs := #[
      { name := "cap_val"
        unfold := false
        piKind := .cap
        params := [{ mult := .one, ty := .capRef 0 }]
        retTy := u64TyTerm
        body := u64LitTerm 4 },
      { name := "main"
        unfold := false
        piKind := .cap
        params := [{ mult := .one, ty := .capRef 0 }]
        retTy := u64TyTerm
        body := mainBody }
    ]
    mainId := 1
  }

  let capBoolRecProg := capBoolProg
    (.boolRec u64TyTerm
      (.primBin .ne .u64 (.app (.defRef 0) (.var 0)) (u64LitTerm 0))
      (.letIn .zero (.isTrue (.boolLit true)) (.var 0) (u64LitTerm 1))
      (u64LitTerm 0))
  ok := ok && (<- assertEq "checkProgram isolates cap scrutinee in boolRec"
    (checkProgram defaultFuel capBoolRecProg) (.ok ()))

  let capBoolLeakProg := capBoolProg
    (.boolRec u64TyTerm
      (.primBin .ne .u64 (.app (.defRef 0) (.var 0)) (u64LitTerm 0))
      (.divUnchecked .div .u64 (u64LitTerm 20) (.app (.defRef 0) (.var 1))
        (.var 0) .trueIntro)
      (u64LitTerm 0))
  ok := ok && (<- assertEq "checkProgram rejects cap scrutinee proof leak"
    (isTypeError (checkProgram defaultFuel capBoolLeakProg)) true)

  let badPropPiMultProg := pureMain
    (.letIn .zero (.space 0)
      (.pi .pure .many (.isTrue (.boolLit true)) u64TyTerm) (u64LitTerm 0))
  ok := ok && (<- assertEq "checkProgram rejects non-zero Prop in Pi"
    (isTypeError (checkProgram defaultFuel badPropPiMultProg)) true)

  let badRefinePredProg := pureMain
    (.letIn .zero (.space 0)
      (.refineTy .unitTy u64TyTerm) (u64LitTerm 0))
  ok := ok && (<- assertEq "checkProgram rejects non-Prop pred in refineTy"
    (isTypeError (checkProgram defaultFuel badRefinePredProg)) true)

  let badPropLetMultProg := pureMain
    (.letIn .many (.isTrue (.boolLit true)) .trueIntro (u64LitTerm 0))
  ok := ok && (<- assertEq "checkProgram rejects non-zero Prop in letIn"
    (isTypeError (checkProgram defaultFuel badPropLetMultProg)) true)

  let runtimeFalseElimProg := pureMain
    (.neverRec u64TyTerm (.falseElim .trueIntro))
  ok := ok && (<- assertEq "checkProgram rejects falseElim at runtime"
    (isTypeError (checkProgram defaultFuel runtimeFalseElimProg)) true)

  let eraseFalseElimProg := pureMain (.falseElim .trueIntro)
  ok := ok && (<- assertEq "eraseProgram rejects falseElim in runtime expr"
    (eraseProgram eraseFalseElimProg |>.map (fun _ => true))
    (.error (.eraseError "falseElim in runtime expression")))

  let noOvFromNeMinProof : Term :=
    let xNeMin := Term.primBin .ne .s8 (.var 3) (intLitOf .s8 (-128))
    let motive := Term.pi .pure .zero (.isTrue (.var 0))
      (.isTrue (.boolRec .boolTy (.var 1) (.boolLit true)
        (.primBin .ne .s8 (.var 5) (intLitOf .s8 (-1)))))
    let thenBr := Term.lam .trueIntro
    let elseMotive :=
      Term.isTrue (.primBin .ne .s8 (.var 5) (intLitOf .s8 (-1)))
    let elseBr := Term.lam (.neverRec elseMotive (.falseElim (.var 0)))
    .app (.boolRec motive xNeMin thenBr elseBr) (.var 0)

  let s8FalseElimDivProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "div_ne_min"
        unfold := false
        piKind := .pure
        params := [
          { mult := .many, ty := .intTy .s8 },
          { mult := .many, ty := .intTy .s8 },
          { mult := .zero
            ty := .isTrue (.primBin .ne .s8 (.var 0) (intLitOf .s8 0)) },
          { mult := .zero
            ty := .isTrue (.primBin .ne .s8 (.var 2) (intLitOf .s8 (-128))) }
        ]
        retTy := .intTy .s8
        body := .divUnchecked .div .s8 (.var 3) (.var 2) (.var 1)
          noOvFromNeMinProof },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := .intTy .s8
        body := .boolRec (.intTy .s8)
          (.primBin .ne .s8 (intLitOf .s8 (-1)) (intLitOf .s8 0))
          (.boolRec (.intTy .s8)
            (.primBin .ne .s8 (intLitOf .s8 (-100)) (intLitOf .s8 (-128)))
            (.app (.app (.app (.app (.defRef 0)
              (intLitOf .s8 (-100))) (intLitOf .s8 (-1))) (.var 1)) (.var 0))
            (intLitOf .s8 0))
          (intLitOf .s8 0) }
    ]
    mainId := 1
  }
  ok := ok &&
    (<- assertEq "checkProgram accepts falseElim disjunctive noOv proof"
      (checkProgram defaultFuel s8FalseElimDivProg) (.ok ()))
  ok := ok &&
    (<- assertEq "eraseAndRun falseElim disjunctive div -100 / -1 = 100"
      (eraseAndRun s8FalseElimDivProg) (.ok (.ok (intValOf .s8 100))))
  return ok

private def testLia : IO Bool := do
  let mut ok := true
  -- Slice 1: Farkas proof for u8: (x <= y && y <= 10) -> x <= 10
  let u8Ty := Term.intTy .u8
  let xLeY := Term.primBin .le .u8 (.var 1) (.var 0)
  let yLe10 := Term.primBin .le .u8 (.var 0) (intLitOf .u8 10)
  let hypBool :=
    Term.boolRec .boolTy xLeY (shiftTerm 1 0 yLe10) (.boolLit false)
  let goalProp := Term.isTrue (Term.primBin .le .u8 (.var 2) (intLitOf .u8 10))
  let cert1 : LiaCert := .farkas [(4, 1), (5, 1), (6, 1)]
  let liaFarkasProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "trans_le"
        unfold := false
        piKind := .pure
        params := [
          { mult := .many, ty := u8Ty },
          { mult := .many, ty := u8Ty },
          { mult := .zero, ty := .isTrue hypBool }
        ]
        retTy := .refineTy u8Ty
          (.isTrue (Term.primBin .le .u8 (.var 0) (intLitOf .u8 10)))
        body := .refineMk (.var 2) (.liaProof .u8 (.var 0) goalProp cert1) },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := u8Ty
        body := .unrefine
          (.app (.app (.app (.defRef 0) (intLitOf .u8 3)) (intLitOf .u8 7))
            .trueIntro) }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram accepts farkas liaProof"
    (checkProgram defaultFuel liaFarkasProg) (.ok ()))
  ok := ok && (<- assertEq "eraseAndRun farkas liaProof = 3"
    (eraseAndRun liaFarkasProg) (.ok (.ok (intValOf .u8 3))))

  -- Slice 2: splitNe on != hyp with negation and propAnd
  let s8Ty := Term.intTy .s8
  let notXLt5 := Term.boolRec .boolTy
    (Term.primBin .lt .s8 (.var 0) (intLitOf .s8 5))
    (.boolLit false) (.boolLit true)
  let xNe5 := Term.primBin .ne .s8 (.var 0) (intLitOf .s8 5)
  let neHypProp := Term.propAnd (.isTrue notXLt5)
    (.isTrue (shiftTerm 1 0 xNe5))
  let gtGoal := Term.isTrue (Term.primBin .lt .s8 (intLitOf .s8 5) (.var 1))
  let splitNeCert : LiaCert :=
    .splitNe 0 (.farkas [(2, 1), (4, 1)]) (.farkas [(3, 1), (4, 1)])
  let liaSplitNeProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "gt_from_ge_ne"
        unfold := false
        piKind := .pure
        params := [
          { mult := .many, ty := s8Ty },
          { mult := .zero, ty := neHypProp }
        ]
        retTy := .refineTy s8Ty
          (.isTrue (Term.primBin .lt .s8 (intLitOf .s8 5) (.var 0)))
        body := .refineMk (.var 1)
          (.liaProof .s8 (.var 0) gtGoal splitNeCert) },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := s8Ty
        body := .unrefine
          (.app (.app (.defRef 0) (intLitOf .s8 9))
            (.propAndIntro .trueIntro .trueIntro)) }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram accepts splitNe on != hyp and !"
    (checkProgram defaultFuel liaSplitNeProg) (.ok ()))

  -- Slice 3: unwrap for wrappingAdd and unproved-overflow rejection
  let xLe100 := Term.primBin .le .u8 (.var 0) (intLitOf .u8 100)
  let xAdd1 := Term.primBin .wrappingAdd .u8 (.var 1) (intLitOf .u8 1)
  let addGoal := Term.isTrue (Term.primBin .le .u8 xAdd1 (intLitOf .u8 101))
  let addCert : LiaCert := .unwrap 0
    (.farkas [(0, 1), (6, 1)])
    (.farkas [(4, 1), (6, 1)])
    (.farkas [(4, 1), (5, 1), (6, 1)])
  let liaUnwrapAddProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "add1_le"
        unfold := false
        piKind := .pure
        params := [
          { mult := .many, ty := u8Ty },
          { mult := .zero, ty := .isTrue xLe100 }
        ]
        retTy := .refineTy u8Ty
          (.isTrue (Term.primBin .le .u8
            (Term.primBin .wrappingAdd .u8 (.var 2) (intLitOf .u8 1))
            (intLitOf .u8 101)))
        body := .refineMk (.var 1)
          (.liaProof .u8 (.var 0) addGoal addCert) },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := u8Ty
        body := .unrefine
          (.app (.app (.defRef 0) (intLitOf .u8 50)) .trueIntro) }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram accepts unwrap wrappingAdd"
    (checkProgram defaultFuel liaUnwrapAddProg) (.ok ()))
  ok := ok && (<- assertEq "eraseAndRun unwrap wrappingAdd = 50"
    (eraseAndRun liaUnwrapAddProg) (.ok (.ok (intValOf .u8 50))))

  let addOverflowGoal := Term.isTrue
    (Term.primBin .lt .u8
      (Term.primBin .wrappingAdd .u8 (.var 0) (intLitOf .u8 1))
      (.var 0))
  let badOverflowCert : LiaCert := .unwrap 0
    (.farkas [(0, 1), (5, 1)])
    (.farkas [(1, 1), (5, 1)])
    (.farkas [(4, 1), (6, 1)])
  let liaOverflowRejectProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "bad_add1"
        unfold := false
        piKind := .pure
        params := [{ mult := .many, ty := u8Ty }]
        retTy := .refineTy u8Ty
          (.isTrue (Term.primBin .lt .u8
            (Term.primBin .wrappingAdd .u8 (.var 0) (intLitOf .u8 1))
            (.var 0)))
        body := .refineMk (.var 0)
          (.liaProof .u8 .trueIntro addOverflowGoal badOverflowCert) },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := u8Ty
        body := intLitOf .u8 0 }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram rejects unproved wrappingAdd overflow"
    (isTypeError (checkProgram defaultFuel liaOverflowRejectProg)) true)

  -- Slice 4: negative tests (tampered weights, OOB indices, runtime, non-Prop)
  let tamperedCert : LiaCert := .farkas [(4, 1), (5, 2), (6, 1)]
  let tamperedProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "trans_le_bad"
        unfold := false
        piKind := .pure
        params := [
          { mult := .many, ty := u8Ty },
          { mult := .many, ty := u8Ty },
          { mult := .zero, ty := .isTrue hypBool }
        ]
        retTy := .refineTy u8Ty
          (.isTrue (Term.primBin .le .u8 (.var 0) (intLitOf .u8 10)))
        body := .refineMk (.var 2)
          (.liaProof .u8 (.var 0) goalProp tamperedCert) },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := u8Ty
        body := intLitOf .u8 0 }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram rejects tampered farkas weights"
    (isTypeError (checkProgram defaultFuel tamperedProg)) true)

  for (label, cert) in [
    ("OOB farkas", LiaCert.farkas [(99, 1)]),
    ("OOB splitNe", LiaCert.splitNe 99 (.farkas []) (.farkas [])),
    ("OOB unwrap", LiaCert.unwrap 99 (.farkas []) (.farkas []) (.farkas []))
  ] do
    let oobProg := pureMain
      (.unrefine (.refineMk (intLitOf .u8 3)
        (.liaProof .u8 .trueIntro
          (.isTrue (Term.primBin .le .u8 (intLitOf .u8 3) (intLitOf .u8 10)))
          cert)))
      #[] u8Ty
    ok := ok && (<- assertEq s!"checkProgram rejects {label} index"
      (isTypeError (checkProgram defaultFuel oobProg)) true)

  let runtimeLiaProg := pureMain
    (.liaProof .u8 .trueIntro
      (.isTrue (Term.primBin .le .u8 (intLitOf .u8 1) (intLitOf .u8 2)))
      (.farkas [(0, 1)]))
    #[] u8Ty
  ok := ok && (<- assertEq "checkProgram rejects liaProof at runtime"
    (isTypeError (checkProgram defaultFuel runtimeLiaProg)) true)
  ok := ok && (<- assertEq "eraseProgram rejects liaProof in runtime expr"
    (eraseProgram runtimeLiaProg |>.map (fun _ => true))
    (.error (.eraseError "non-runtime term in erased value position")))

  let nonPropProofProg := pureMain
    (.unrefine (.refineMk (intLitOf .u8 3)
      (.liaProof .u8 (intLitOf .u8 0)
        (.isTrue (Term.primBin .le .u8 (intLitOf .u8 3) (intLitOf .u8 10)))
        (.farkas [(0, 1)]))))
    #[] u8Ty
  ok := ok && (<- assertEq "checkProgram rejects non-Prop proof in liaProof"
    (isTypeError (checkProgram defaultFuel nonPropProofProg)) true)

  ok := ok && (<- assertEq "NbE liaProof reduces to trueIntro"
    (evalQuote emptyProg [] 0
      (.liaProof .u8 .trueIntro (.isTrue (.boolLit true)) (.farkas [])))
    (.ok .trueIntro))

  let aVal := Val.neu (.var 0)
  let bVal := Val.neu (.var 1)
  let uRem := Val.neu (.divUnchecked .rem .u64 aVal bVal .trueIntro .trueIntro)
  let uRemGoal := Val.isTrue (.neu (.primBin .lt .u64 uRem bVal))
  ok := ok && (<- assertEq "liaCheck accepts unsigned a % b < b"
    (liaCheck defaultFuel emptyProg [.intTy .u64, .intTy .u64] .u64
      .propTrue uRemGoal (.farkas [(4, 1), (5, 1)]))
    (.ok true))
  let sRem := Val.neu (.divUnchecked .rem .s64 aVal bVal .trueIntro .trueIntro)
  let sRemGoal := Val.isTrue (.neu (.primBin .lt .s64 sRem bVal))
  ok := ok && (<- assertEq "liaCheck rejects signed a % b < b"
    (liaCheck defaultFuel emptyProg [.intTy .s64, .intTy .s64] .s64
      .propTrue sRemGoal (.farkas [(4, 1), (5, 1)]))
    (.ok false))
  return ok

private def testIntEqSubst : IO Bool := do
  let mut ok := true
  let u8Ty := Term.intTy .u8
  -- Congruence on opaque function: x == y, f(x) != 0 |- f(y) != 0
  let congProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "f"
        unfold := false
        piKind := .pure
        params := [{ mult := .many, ty := u8Ty }]
        retTy := u8Ty
        body := .primBin .wrappingAdd .u8 (.var 0) (intLitOf .u8 1) },
      { name := "use_cong"
        unfold := false
        piKind := .pure
        params := [
          { mult := .many, ty := u8Ty },
          { mult := .many, ty := u8Ty },
          { mult := .zero,
            ty := .isTrue (.primBin .eq .u8 (.var 1) (.var 0)) },
          { mult := .zero,
            ty := .isTrue
              (.primBin .ne .u8 (.app (.defRef 0) (.var 2))
                (intLitOf .u8 0)) }
        ]
        retTy := .refineTy u8Ty
          (.isTrue (.primBin .ne .u8 (.var 0) (intLitOf .u8 0)))
        body := .refineMk (.app (.defRef 0) (.var 2))
          (.intEqSubst .u8
            (.isTrue
              (.primBin .ne .u8 (.app (.defRef 0) (.var 0))
                (intLitOf .u8 0)))
            (.var 3) (.var 2) (.var 1) (.var 0)) },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := u8Ty
        body := .boolRec u8Ty
          (.primBin .ne .u8 (.app (.defRef 0) (intLitOf .u8 4))
            (intLitOf .u8 0))
          (.unrefine
            (.app (.app (.app (.app (.defRef 1)
              (intLitOf .u8 4)) (intLitOf .u8 4)) .trueIntro) (.var 0)))
          (intLitOf .u8 0) }
    ]
    mainId := 2
  }
  ok := ok && (<- assertEq "checkProgram accepts intEqSubst congruence"
    (checkProgram defaultFuel congProg) (.ok ()))
  ok := ok && (<- assertEq "eraseAndRun intEqSubst congruence = 5"
    (eraseAndRun congProg) (.ok (.ok (intValOf .u8 5))))

  -- Positive: nonlinear substitution x == y, x * z <= 10 |- y * z <= 10
  let mulSubstProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "mul_subst"
        unfold := false
        piKind := .pure
        params := [
          { mult := .many, ty := u8Ty },
          { mult := .many, ty := u8Ty },
          { mult := .many, ty := u8Ty },
          { mult := .zero,
            ty := .isTrue (.primBin .eq .u8 (.var 2) (.var 1)) },
          { mult := .zero,
            ty := .isTrue
              (.primBin .le .u8
                (.primBin .wrappingMul .u8 (.var 3) (.var 1))
                (intLitOf .u8 10)) }
        ]
        retTy := .refineTy u8Ty
          (.isTrue (.primBin .le .u8 (.var 0) (intLitOf .u8 10)))
        body := .refineMk (.primBin .wrappingMul .u8 (.var 3) (.var 2))
          (.intEqSubst .u8
            (.isTrue
              (.primBin .le .u8
                (.primBin .wrappingMul .u8 (.var 0) (.var 3))
                (intLitOf .u8 10)))
            (.var 4) (.var 3) (.var 1) (.var 0)) },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := u8Ty
        body := intLitOf .u8 0 }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram accepts intEqSubst nonlinear mul"
    (checkProgram defaultFuel mulSubstProg) (.ok ()))

  -- Positive: symmetry x == y |- y == x via intEqSubst + liaProof reflexivity
  let reflCert : LiaCert :=
    .splitNe 0 (.farkas [(2, 1)]) (.farkas [(2, 1)])
  let symmProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "eq_symm"
        unfold := false
        piKind := .pure
        params := [
          { mult := .many, ty := u8Ty },
          { mult := .many, ty := u8Ty },
          { mult := .zero,
            ty := .isTrue (.primBin .eq .u8 (.var 1) (.var 0)) }
        ]
        retTy := .refineTy u8Ty
          (.isTrue (.primBin .eq .u8 (.var 0) (.var 3)))
        body := .refineMk (.var 1)
          (.intEqSubst .u8
            (.isTrue (.primBin .eq .u8 (.var 0) (.var 3)))
            (.var 2) (.var 1) (.var 0)
            (.liaProof .u8 .trueIntro
              (.isTrue (.primBin .eq .u8 (.var 2) (.var 2)))
              reflCert)) },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := u8Ty
        body := intLitOf .u8 0 }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram accepts intEqSubst symmetry"
    (checkProgram defaultFuel symmProg) (.ok ()))

  -- Negative: eqProof has wrong equality (x == z instead of x == y)
  let wrongEqProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "wrong_eq"
        unfold := false
        piKind := .pure
        params := [
          { mult := .many, ty := u8Ty },
          { mult := .many, ty := u8Ty },
          { mult := .many, ty := u8Ty },
          { mult := .zero,
            ty := .isTrue (.primBin .eq .u8 (.var 2) (.var 0)) },
          { mult := .zero,
            ty := .isTrue
              (.primBin .le .u8 (.var 3) (intLitOf .u8 10)) }
        ]
        retTy := .refineTy u8Ty
          (.isTrue (.primBin .le .u8 (.var 0) (intLitOf .u8 10)))
        body := .refineMk (.var 3)
          (.intEqSubst .u8
            (.isTrue (.primBin .le .u8 (.var 0) (intLitOf .u8 10)))
            (.var 4) (.var 3) (.var 1) (.var 0)) },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := u8Ty
        body := intLitOf .u8 0 }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram rejects wrong eqProof in intEqSubst"
    (isTypeError (checkProgram defaultFuel wrongEqProg)) true)

  -- Negative: body has wrong type
  let wrongBodyProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "wrong_body"
        unfold := false
        piKind := .pure
        params := [
          { mult := .many, ty := u8Ty },
          { mult := .many, ty := u8Ty },
          { mult := .zero,
            ty := .isTrue (.primBin .eq .u8 (.var 1) (.var 0)) },
          { mult := .zero,
            ty := .isTrue
              (.primBin .le .u8 (.var 2) (intLitOf .u8 10)) }
        ]
        retTy := .refineTy u8Ty
          (.isTrue (.primBin .le .u8 (.var 0) (intLitOf .u8 5)))
        body := .refineMk (.var 2)
          (.intEqSubst .u8
            (.isTrue (.primBin .le .u8 (.var 0) (intLitOf .u8 5)))
            (.var 3) (.var 2) (.var 1) (.var 0)) },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := u8Ty
        body := intLitOf .u8 0 }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram rejects wrong body in intEqSubst"
    (isTypeError (checkProgram defaultFuel wrongBodyProg)) true)

  -- Negative: motive is not a Prop
  let nonPropMotiveProg := pureMain
    (.unrefine (.refineMk (intLitOf .u8 1)
      (.intEqSubst .u8 u8Ty (intLitOf .u8 1) (intLitOf .u8 1)
        .trueIntro .trueIntro)))
    #[] u8Ty
  ok := ok &&
    (<- assertEq "checkProgram rejects non-Prop motive in intEqSubst"
      (isTypeError (checkProgram defaultFuel nonPropMotiveProg)) true)

  -- Negative: runtime position rejected by checkProgram and eraseProgram
  let runtimeSubstProg := pureMain
    (.intEqSubst .u8 (.isTrue (.boolLit true))
      (intLitOf .u8 1) (intLitOf .u8 1) .trueIntro .trueIntro)
    #[] u8Ty
  ok := ok && (<- assertEq "checkProgram rejects intEqSubst at runtime"
    (isTypeError (checkProgram defaultFuel runtimeSubstProg)) true)
  ok := ok && (<- assertEq "eraseProgram rejects intEqSubst in runtime expr"
    (eraseProgram runtimeSubstProg |>.map (fun _ => true))
    (.error (.eraseError "non-runtime term in erased value position")))

  -- NbE: intEqSubst reduces to trueIntro
  ok := ok && (<- assertEq "NbE intEqSubst reduces to trueIntro"
    (evalQuote emptyProg [] 0
      (.intEqSubst .u8 (.isTrue (.boolLit true))
        (intLitOf .u8 1) (intLitOf .u8 1) .trueIntro .trueIntro))
    (.ok .trueIntro))
  return ok

private def testRecCall : IO Bool := do
  let mut ok := true
  let sumDecCert : LiaCert :=
    .splitNe 0
      (.farkas [(0, 1), (5, 1)])
      (.unwrap 0
        (.farkas [(5, 1), (6, 1)])
        (.farkas [(1, 1), (6, 1)])
        (.farkas [(4, 1), (6, 1)]))
  let sub1 := Term.primBin .wrappingSub .u64 (.var 1) (u64LitTerm 1)
  let decGoal := Term.isTrue (Term.primBin .lt .u64 sub1 (.var 1))
  let decProof := Term.liaProof .u64 (.var 0) decGoal sumDecCert
  let sumToProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "sum_to"
        unfold := false
        piKind := .pure
        params := [{ mult := .many, ty := u64TyTerm }]
        retTy := u64TyTerm
        decreases := some (.u64, .var 0)
        body := .boolRec u64TyTerm
          (.primBin .eq .u64 (.var 0) (u64LitTerm 0))
          (u64LitTerm 0)
          (.primBin .wrappingAdd .u64 (.var 1)
            (.recCall 0 [sub1] decProof)) },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := u64TyTerm
        body := .app (.defRef 0) (u64LitTerm 5) }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram accepts recursive sum_to"
    (checkProgram defaultFuel sumToProg) (.ok ()))
  ok := ok && (<- assertEq "eraseAndRun sum_to(5) = 15"
    (eraseAndRun sumToProg) (.ok (.ok (u64Val 15))))

  -- Negative: non-decreasing recCall (n instead of n - 1)
  let nonDecProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "bad_rec"
        unfold := false
        piKind := .pure
        params := [{ mult := .many, ty := u64TyTerm }]
        retTy := u64TyTerm
        decreases := some (.u64, .var 0)
        body := .recCall 0 [.var 0] .trueIntro },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := u64TyTerm
        body := .app (.defRef 0) (u64LitTerm 1) }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram rejects non-decreasing recCall"
    (isTypeError (checkProgram defaultFuel nonDecProg)) true)

  -- Negative: recCall outside recursive def
  let outsideRecProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "not_rec"
        unfold := false
        piKind := .pure
        params := [{ mult := .many, ty := u64TyTerm }]
        retTy := u64TyTerm
        body := .recCall 0 [.var 0] .trueIntro },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := u64TyTerm
        body := u64LitTerm 0 }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram rejects recCall outside recursive def"
    (isTypeError (checkProgram defaultFuel outsideRecProg)) true)
  return ok

public def runTests : IO Bool := do
  let ok1 <- testNbE
  let ok2 <- testErase
  let ok3 <- testCheck
  let ok4 <- testLia
  let ok5 <- testIntEqSubst
  let ok6 <- testRecCall
  let ok := ok1 && ok2 && ok3 && ok4 && ok5 && ok6
  if ok then
    IO.println "[Core] tests passed."
  return ok

end FunTest.Core
