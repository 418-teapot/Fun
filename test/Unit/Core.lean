module

import Fun.Core.Check
import Fun.Runtime.Eval

namespace FunTest.Core

open Fun.Core
open Fun.Runtime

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

private def emptyProg : CProgram :=
  { caps := #[], defs := #[], mainId := 0 }

private def trapDecl : CCapDecl :=
  { name := "Trap", fields := [] }

private def twoCapProg : CProgram :=
  { caps := #[trapDecl, { name := "IO", fields := [] }]
    defs := #[]
    mainId := 0 }

private def letSandwichProg : CProgram :=
  { caps := #[trapDecl]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .cap
      params := [{ mult := .one, ty := .capRef 0 }]
      retTy := .u64Ty
      body := .letIn .many .u64Ty (.u64Lit 10)
        (.letIn .zero .u64Ty (.u64Lit 99)
          (.letIn .one (.capRef 0) (.var 2)
            (.letIn .many .u64Ty (.u64Lit 32)
              (.primBin .wrappingAdd (.var 3) (.var 0) none))))
    }]
    mainId := 0 }

private def erasedVarRefProg : CProgram :=
  { caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .letIn .zero .u64Ty (.u64Lit 1) (.var 0)
    }]
    mainId := 0 }

private def forwardCallProg : CProgram :=
  { caps := #[]
    defs := #[
      { name := "main"
        isExposed := false
        piKind := .pure
        params := []
        retTy := .u64Ty
        body := .defRef 1 },
      { name := "later"
        isExposed := false
        piKind := .pure
        params := []
        retTy := .u64Ty
        body := .u64Lit 1 }
    ]
    mainId := 0 }

private def unitAnnProg : CProgram :=
  { caps := #[]
    defs := #[
      { name := "id_u64"
        isExposed := false
        piKind := .pure
        params := [{ mult := .many, ty := .u64Ty }]
        retTy := .u64Ty
        body := .var 0 },
      { name := "main"
        isExposed := false
        piKind := .pure
        params := []
        retTy := .u64Ty
        body := .letIn .zero (.pi .pure .many .u64Ty .u64Ty)
          (.ann (.lam (.var 0)) (.pi .pure .many .u64Ty .u64Ty))
          (.unitRec .u64Ty (.ann .unitLit .unitTy)
            (.app (.ann (.defRef 0) (.pi .pure .many .u64Ty .u64Ty))
              (.ann (.u64Lit 42) .u64Ty))) }
    ]
    mainId := 1 }

private def neverTrapProg : CProgram :=
  { caps := #[trapDecl]
    defs := #[
      { name := "abort_u64"
        isExposed := false
        piKind := .cap
        params := [{ mult := .one, ty := .capRef 0 }]
        retTy := .u64Ty
        body := .neverRec .u64Ty (.trapAbort .contractViolation (.var 0)) },
      { name := "main"
        isExposed := false
        piKind := .cap
        params := [{ mult := .one, ty := .capRef 0 }]
        retTy := .u64Ty
        body := .app (.defRef 0) (.var 0) }
    ]
    mainId := 1 }

private def evalQuote (prog : CProgram) (env : List Val) (lvl : Nat)
    (t : Term) : Except CoreError Term := do
  let v <- eval defaultFuel prog env t
  quote defaultFuel prog lvl v

private def convTerms (prog : CProgram) (lvl : Nat)
    (ty t1 t2 : Term) : Except CoreError Bool := do
  let tyV <- eval defaultFuel prog [] ty
  let v1 <- eval defaultFuel prog [] t1
  let v2 <- eval defaultFuel prog [] t2
  conv defaultFuel prog lvl tyV v1 v2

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
    .app (.lam (.primBin .wrappingAdd (.var 0) (.u64Lit 2) none))
      (.u64Lit 40)
  ok := ok && (<- assertEq "beta + wrappingAdd folds to 42"
    (evalQuote emptyProg [] 0 betaTerm) (.ok (.u64Lit 42)))

  let piTyVal : Val :=
    .pi .pure .many .u64Ty { env := [], body := .u64Ty }
  let fVal : Val := .neu (.var 0)
  let etaVal : Val :=
    .lam { env := [fVal], body := .app (.var 1) (.var 0) }
  ok := ok && (<- assertEq "pi eta equivalence"
    (conv defaultFuel emptyProg 1 piTyVal etaVal fVal) (.ok true))

  let piPureMany : Term := .pi .pure .many .u64Ty .u64Ty
  let piCapMany : Term := .pi .cap .many .u64Ty .u64Ty
  let piPureZero : Term := .pi .pure .zero .u64Ty .u64Ty
  ok := ok && (<- assertEq "conv pure vs cap PiKind"
    (convTerms twoCapProg 0 (.space 0) piPureMany piCapMany) (.ok false))
  ok := ok && (<- assertEq "conv zero vs many Mult"
    (convTerms twoCapProg 0 (.space 0) piPureZero piPureMany) (.ok false))
  ok := ok && (<- assertEq "conv capRef 0 vs capRef 1"
    (convTerms twoCapProg 0 .cap (.capRef 0) (.capRef 1)) (.ok false))

  let expProg : CProgram := {
    caps := #[trapDecl]
    defs := #[
      { name := "exposed_add1"
        isExposed := true
        piKind := .pure
        params := [{ mult := .many, ty := .u64Ty }]
        retTy := .u64Ty
        body := .primBin .wrappingAdd (.var 0) (.u64Lit 1) none },
      { name := "opaque_add1"
        isExposed := false
        piKind := .pure
        params := [{ mult := .many, ty := .u64Ty }]
        retTy := .u64Ty
        body := .primBin .wrappingAdd (.var 0) (.u64Lit 1) none },
      { name := "exposed_cap_fn"
        isExposed := true
        piKind := .cap
        params := [{ mult := .many, ty := .u64Ty }]
        retTy := .u64Ty
        body := .primBin .wrappingAdd (.var 0) (.u64Lit 1) none }
    ]
    mainId := 0
  }
  ok := ok && (<- assertEq "exposed pure defRef unfolds"
    (evalQuote expProg [] 0 (.app (.defRef 0) (.u64Lit 41)))
    (.ok (.u64Lit 42)))
  ok := ok && (<- assertEq "opaque pure defRef stays neutral"
    (evalQuote expProg [] 0 (.app (.defRef 1) (.u64Lit 41)))
    (.ok (.app (.defRef 1) (.u64Lit 41))))
  ok := ok && (<- assertEq "exposed cap defRef stays neutral"
    (evalQuote expProg [] 0 (.app (.defRef 2) (.u64Lit 41)))
    (.ok (.app (.defRef 2) (.u64Lit 41))))

  let divZeroTerm : Term :=
    .primBin .checkedDiv (.u64Lit 1) (.u64Lit 0) (some (.var 0))
  ok := ok && (<- assertEq "checkedDiv by zero stays neutral in NbE"
    (evalQuote twoCapProg [.neu (.var 0)] 1 divZeroTerm)
    (.ok divZeroTerm))

  ok := ok && (<- assertEq "NbE unitRec on unitLit reduces to body"
    (evalQuote emptyProg [] 0 (.unitRec .u64Ty .unitLit (.u64Lit 42)))
    (.ok (.u64Lit 42)))

  let neuUnitRec : Term := .unitRec .u64Ty (.var 0) (.u64Lit 7)
  ok := ok && (<- assertEq "NbE unitRec on neutral scrutinee stays neutral"
    (evalQuote emptyProg [.neu (.var 0)] 1 neuUnitRec) (.ok neuUnitRec))

  let trapAbortTerm : Term := .trapAbort .contractViolation (.var 0)
  ok := ok && (<- assertEq "NbE trapAbort stays neutral"
    (evalQuote twoCapProg [.neu (.var 0)] 1 trapAbortTerm)
    (.ok trapAbortTerm))

  let trapDivVal : Val := .neu (.trapAbort .divideByZero (.neu (.var 0)))
  let trapCvVal : Val := .neu (.trapAbort .contractViolation (.neu (.var 0)))
  ok := ok && (<- assertEq "convNeutral distinguishes CoreTrapReason"
    (conv defaultFuel twoCapProg 1 .neverTy trapDivVal trapCvVal) (.ok false))

  let recExposedProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "loop"
      isExposed := true
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .defRef 0
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "self-recursive exposed defRef hits outOfFuel"
    (eval 10 recExposedProg [] (.defRef 0) |>.map (fun _ => true))
    (.error .outOfFuel))
  return ok

private def testErase : IO Bool := do
  let mut ok := true
  ok := ok && (<- assertEq "erased letIn preserves de Bruijn indices"
    (eraseAndRun letSandwichProg) (.ok (.ok (.u64 42))))
  ok := ok && (<- assertEq "eraseAndRun unitRec + ann returns 42"
    (eraseAndRun unitAnnProg) (.ok (.ok (.u64 42))))
  ok := ok && (<- assertEq "eraseAndRun neverRec traps contractViolation"
    (eraseAndRun neverTrapProg) (.ok (.error .contractViolation)))

  let fsDecl : CCapDecl := {
    name := "FileSystem"
    fields := [{ name := "fd", ty := .u64Ty }]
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

  let nonRuntimeValueProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .u64Ty
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "erase rejects non-runtime term in value position"
    (eraseProgram nonRuntimeValueProg |>.map (fun _ => true))
    (.error (.eraseError "non-runtime term in erased value position")))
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
        isExposed := true
        piKind := .pure
        params := [{ mult := .many, ty := .u64Ty }]
        retTy := .u64Ty
        body := .var 0 },
      { name := "main"
        isExposed := false
        piKind := .pure
        params := []
        retTy := .u64Ty
        body := .letIn .zero (.space 0) .u64Ty
          (.letIn .many (.var 0) (.u64Lit 42)
            (.app (.defRef 0) (.var 0))) }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram accepts comptime type alias let"
    (checkProgram defaultFuel comptimeLetProg) (.ok ()))

  let typeMismatchProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "bad"
        isExposed := false
        piKind := .pure
        params := [
          { mult := .zero, ty := .space 0 },
          { mult := .many, ty := .var 0 }
        ]
        retTy := .u64Ty
        body := .var 0 },
      { name := "main"
        isExposed := false
        piKind := .pure
        params := []
        retTy := .u64Ty
        body := .u64Lit 0 }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram rejects type mismatch"
    (checkProgram defaultFuel typeMismatchProg)
    (.error (.typeError "type mismatch")))
  ok := ok && (<- assertEq "checkProgram rejects erased var at runtime"
    (isTypeError (checkProgram defaultFuel erasedVarRefProg)) true)

  let capInErasedProg : CProgram := {
    caps := #[trapDecl]
    defs := #[
      { name := "poly_u64"
        isExposed := false
        piKind := .pure
        params := [
          { mult := .zero, ty := .space 0 },
          { mult := .many, ty := .var 0 }
        ]
        retTy := .u64Ty
        body := .u64Lit 1 },
      { name := "main"
        isExposed := false
        piKind := .cap
        params := [{ mult := .one, ty := .capRef 0 }]
        retTy := .u64Ty
        body := .app (.app (.defRef 0) (.var 0)) (.u64Lit 0) }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram rejects cap var in erased position"
    (isTypeError (checkProgram defaultFuel capInErasedProg)) true)

  let capOpInPureProg : CProgram := {
    caps := #[trapDecl]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .primBin .checkedAdd (.u64Lit 1) (.u64Lit 2)
        (some (.u64Lit 0))
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram rejects cap op inside pure def"
    (isTypeError (checkProgram defaultFuel capOpInPureProg)) true)
  ok := ok && (<- assertEq "checkProgram rejects forward defRef"
    (isTypeError (checkProgram defaultFuel forwardCallProg)) true)

  let mainBadRetProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .pi .pure .many .u64Ty .u64Ty
      body := .lam (.var 0)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram rejects main with non-u64 retTy"
    (isTypeError (checkProgram defaultFuel mainBadRetProg)) true)

  let piCapComptimeProg : CProgram := {
    caps := #[trapDecl]
    defs := #[
      { name := "bad"
        isExposed := false
        piKind := .pure
        params := [{
          mult := .zero
          ty := .pi .cap .many (.capRef 0) .u64Ty
        }]
        retTy := .u64Ty
        body := .u64Lit 0 },
      { name := "main"
        isExposed := false
        piKind := .pure
        params := []
        retTy := .u64Ty
        body := .u64Lit 0 }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram rejects pi.cap in comptime param"
    (isTypeError (checkProgram defaultFuel piCapComptimeProg)) true)

  let trapInPureProg : CProgram := {
    caps := #[trapDecl]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .neverRec .u64Ty (.trapAbort .contractViolation (.u64Lit 0))
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram rejects trapAbort in pure def"
    (isTypeError (checkProgram defaultFuel trapInPureProg)) true)

  let trapInErasedProg : CProgram := {
    caps := #[trapDecl]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .cap
      params := [{ mult := .one, ty := .capRef 0 }]
      retTy := .u64Ty
      body := .letIn .zero .neverTy
        (.trapAbort .contractViolation (.var 0)) (.u64Lit 0)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram rejects trapAbort in erased position"
    (isTypeError (checkProgram defaultFuel trapInErasedProg)) true)

  let badMotiveProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .unitRec (.space 0) .unitLit .u64Ty
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram rejects Space 1 runtime unitRec motive"
    (isTypeError (checkProgram defaultFuel badMotiveProg)) true)

  let capAnnInPureProg : CProgram := {
    caps := #[trapDecl]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .letIn .many .u64Ty
        (.ann (.u64Lit 0) (.capRef 0)) (.u64Lit 0)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram rejects cap ann in pure def"
    (isTypeError (checkProgram defaultFuel capAnnInPureProg)) true)
  return ok

public def runTests : IO Bool := do
  let ok1 <- testNbE
  let ok2 <- testErase
  let ok3 <- testCheck
  let ok := ok1 && ok2 && ok3
  if ok then
    IO.println "[Core] tests passed."
  return ok

end FunTest.Core
