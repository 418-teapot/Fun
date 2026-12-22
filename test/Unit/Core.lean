module

import Fun.Core.NbE
import Fun.Core.Erase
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

private def assertEq {A : Type} [BEq A] [ToString A]
    (name : String) (actual expected : A) : IO Bool := do
  if actual == expected then
    return true
  else
    IO.eprintln s!"[Core FAIL] {name}: expected {expected}, got {actual}"
    return false

public def runTests : IO Bool := do
  let mut ok := true
  -- 1. Mult semiring (add / mul)
  ok := ok && (<- assertEq "mult add zero + one"
    (Mult.add .zero .one) .one)
  ok := ok && (<- assertEq "mult add many + zero"
    (Mult.add .many .zero) .many)
  ok := ok && (<- assertEq "mult add one + one"
    (Mult.add .one .one) .many)
  ok := ok && (<- assertEq "mult add one + many"
    (Mult.add .one .many) .many)
  ok := ok && (<- assertEq "mult mul zero * many"
    (Mult.mul .zero .many) .zero)
  ok := ok && (<- assertEq "mult mul many * zero"
    (Mult.mul .many .zero) .zero)
  ok := ok && (<- assertEq "mult mul one * many"
    (Mult.mul .one .many) .many)
  ok := ok && (<- assertEq "mult mul many * one"
    (Mult.mul .many .one) .many)
  ok := ok && (<- assertEq "mult mul many * many"
    (Mult.mul .many .many) .many)

  -- 2. Beta-reduction and wrappingAdd constant folding
  let betaTerm : Term :=
    .app (.lam (.primBin .wrappingAdd (.var 0) (.u64Lit 2) none))
      (.u64Lit 40)
  ok := ok && (<- assertEq "beta + wrappingAdd folds to 42"
    (evalQuote emptyProg [] 0 betaTerm) (.ok (.u64Lit 42)))

  -- 3. Type-directed Pi eta-equivalence
  let piTyVal : Val :=
    .pi .pure .many .u64Ty { env := [], body := .u64Ty }
  let fVal : Val := .neu (.var 0)
  let etaVal : Val :=
    .lam { env := [fVal], body := .app (.var 1) (.var 0) }
  ok := ok && (<- assertEq "pi eta equivalence"
    (conv defaultFuel emptyProg 1 piTyVal etaVal fVal) (.ok true))

  -- 4. conv distinguishes PiKind, Mult, Space, capRef
  let twoCapProg : CProgram := {
    caps := #[trapDecl, { name := "IO", fields := [] }]
    defs := #[]
    mainId := 0
  }
  let piPureMany : Term := .pi .pure .many .u64Ty .u64Ty
  let piCapMany : Term := .pi .cap .many .u64Ty .u64Ty
  let piPureZero : Term := .pi .pure .zero .u64Ty .u64Ty
  ok := ok && (<- assertEq "conv pure vs cap PiKind"
    (convTerms twoCapProg 0 (.space 0) piPureMany piCapMany) (.ok false))
  ok := ok && (<- assertEq "conv zero vs many Mult"
    (convTerms twoCapProg 0 (.space 0) piPureZero piPureMany) (.ok false))
  ok := ok && (<- assertEq "conv space 0 vs space 1"
    (convTerms twoCapProg 0 (.space 2) (.space 0) (.space 1)) (.ok false))
  ok := ok && (<- assertEq "conv capRef 0 vs capRef 1"
    (convTerms twoCapProg 0 .cap (.capRef 0) (.capRef 1)) (.ok false))
  ok := ok && (<- assertEq "conv capRef 0 == capRef 0"
    (convTerms twoCapProg 0 .cap (.capRef 0) (.capRef 0)) (.ok true))

  -- 5. isExposed opacity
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
  ok := ok && (<- assertEq "exposed pure defRef conv"
    (convTerms expProg 0 .u64Ty (.app (.defRef 0) (.u64Lit 41)) (.u64Lit 42))
    (.ok true))
  ok := ok && (<- assertEq "opaque pure defRef stays neutral"
    (evalQuote expProg [] 0 (.app (.defRef 1) (.u64Lit 41)))
    (.ok (.app (.defRef 1) (.u64Lit 41))))
  ok := ok && (<- assertEq "exposed cap defRef stays neutral"
    (evalQuote expProg [] 0 (.app (.defRef 2) (.u64Lit 41)))
    (.ok (.app (.defRef 2) (.u64Lit 41))))

  -- 6. Cap primitive non-reduction in NbE
  let u64Max : BitVec 64 := BitVec.ofNat 64 18446744073709551615
  ok := ok && (<- assertEq "wrappingAdd u64Max + 1 folds to 0 in NbE"
    (evalQuote emptyProg [] 0
      (.primBin .wrappingAdd (.u64Lit u64Max) (.u64Lit 1) none))
    (.ok (.u64Lit 0)))
  let divZeroTerm : Term :=
    .primBin .checkedDiv (.u64Lit 1) (.u64Lit 0) (some (.var 0))
  let trapNeu : Val := .neu (.var 0)
  ok := ok && (<- assertEq "checkedDiv by zero stays neutral in NbE"
    (evalQuote twoCapProg [trapNeu] 1 divZeroTerm)
    (.ok (.primBin .checkedDiv (.u64Lit 1) (.u64Lit 0) (some (.var 0)))))
  let checkedOverflowTerm : Term :=
    .primBin .checkedAdd (.u64Lit u64Max) (.u64Lit 1) (some (.var 0))
  ok := ok && (<- assertEq "checkedAdd overflow stays neutral in NbE"
    (evalQuote twoCapProg [trapNeu] 1 checkedOverflowTerm)
    (.ok (.primBin .checkedAdd (.u64Lit u64Max) (.u64Lit 1)
      (some (.var 0)))))

  -- 7. fuel = 0 returns outOfFuel, and self-recursive defRef runs outOfFuel
  ok := ok && (<- assertEq "eval fuel=0 returns outOfFuel"
    (eval 0 emptyProg [] (.u64Lit 1) |>.map (fun _ => true))
    (.error .outOfFuel))
  ok := ok && (<- assertEq "quote fuel=0 returns outOfFuel"
    (quote 0 emptyProg 0 (.u64Lit 1))
    (.error .outOfFuel))
  ok := ok && (<- assertEq "conv fuel=0 returns outOfFuel"
    (conv 0 emptyProg 0 .u64Ty (.u64Lit 1) (.u64Lit 1))
    (.error .outOfFuel))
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
  ok := ok && (<- assertEq "self-recursive exposed pure defRef hits outOfFuel"
    (eval 10 recExposedProg [] (.defRef 0) |>.map (fun _ => true))
    (.error .outOfFuel))

  -- 8. End-to-end eraseProgram -> Fun.Runtime.eval
  -- 8a. Polymorphic id
  let polyIdProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "id"
        isExposed := true
        piKind := .pure
        params := [
          { mult := .zero, ty := .space 0 },
          { mult := .many, ty := .var 0 }
        ]
        retTy := .var 1
        body := .var 0 },
      { name := "main"
        isExposed := false
        piKind := .pure
        params := []
        retTy := .u64Ty
        body := .primBin .wrappingAdd
          (.app (.app (.defRef 0) .u64Ty) (.u64Lit 40))
          (.u64Lit 2)
          none }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "poly id + wrappingAdd -> 42"
    (eraseAndRun polyIdProg) (.ok (.ok (.u64 42))))

  -- 8b. ZST capability Trap erasure and runtime execution
  let divValDef : CDef := {
    name := "div_val"
    isExposed := false
    piKind := .cap
    params := [
      { mult := .many, ty := .u64Ty },
      { mult := .many, ty := .u64Ty },
      { mult := .one, ty := .capRef 0 }
    ]
    retTy := .u64Ty
    body := .primBin .checkedDiv (.var 2) (.var 1) (some (.var 0))
  }
  let divOkProg : CProgram := {
    caps := #[trapDecl]
    defs := #[
      divValDef,
      { name := "main"
        isExposed := false
        piKind := .cap
        params := [{ mult := .one, ty := .capRef 0 }]
        retTy := .u64Ty
        body := .app (.app (.app (.defRef 0) (.u64Lit 20)) (.u64Lit 4))
          (.var 0) }
    ]
    mainId := 1
  }
  match eraseProgram divOkProg with
  | .ok rProg =>
    let arity := match rProg.funcs[0]? with
      | some f => f.arity
      | none => 999
    ok := ok && (<- assertEq "div_val arity after ZST erasure" arity 2)
  | .error e =>
    IO.eprintln s!"[Core FAIL] erase divOkProg failed: {e}"
    ok := false
  ok := ok && (<- assertEq "div_val(20, 4, trap) -> 5"
    (eraseAndRun divOkProg) (.ok (.ok (.u64 5))))

  let divZeroProg : CProgram := {
    caps := #[trapDecl]
    defs := #[
      divValDef,
      { name := "main"
        isExposed := false
        piKind := .cap
        params := [{ mult := .one, ty := .capRef 0 }]
        retTy := .u64Ty
        body := .app (.app (.app (.defRef 0) (.u64Lit 1)) (.u64Lit 0))
          (.var 0) }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "div_val(1, 0, trap) -> divideByZero"
    (eraseAndRun divZeroProg) (.ok (.error .divideByZero)))

  let overflowProg : CProgram := {
    caps := #[trapDecl]
    defs := #[
      { name := "main"
        isExposed := false
        piKind := .cap
        params := [{ mult := .one, ty := .capRef 0 }]
        retTy := .u64Ty
        body := .primBin .checkedAdd (.u64Lit u64Max) (.u64Lit 1)
          (some (.var 0)) }
    ]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkedAdd overflow -> Trap.overflow"
    (eraseAndRun overflowProg) (.ok (.error .overflow)))

  -- 8c. Erased letIn sandwiched between u64 bindings
  let letSandwichProg : CProgram := {
    caps := #[trapDecl]
    defs := #[
      { name := "main"
        isExposed := false
        piKind := .cap
        params := [{ mult := .one, ty := .capRef 0 }]
        retTy := .u64Ty
        body := .letIn .many .u64Ty (.u64Lit 10)
          (.letIn .zero .u64Ty (.u64Lit 99)
            (.letIn .one (.capRef 0) (.var 2)
              (.letIn .many .u64Ty (.u64Lit 32)
                (.primBin .wrappingAdd (.var 3) (.var 0) none)))) }
    ]
    mainId := 0
  }
  ok := ok && (<- assertEq "erased letIn preserves de Bruijn indices"
    (eraseAndRun letSandwichProg) (.ok (.ok (.u64 42))))

  -- 8d. Non-empty cap struct is not ZST
  let fsDecl : CCapDecl := {
    name := "FileSystem"
    fields := [{ name := "fd", ty := .u64Ty }]
  }
  let caps : Array CCapDecl := #[trapDecl, fsDecl]
  ok := ok && (<- assertEq "Trap is ZST"
    (isZeroSizeCap caps (.capRef 0)) true)
  ok := ok && (<- assertEq "FileSystem with 1 field is not ZST"
    (isZeroSizeCap caps (.capRef 1)) false)

  -- 9. Error handling edge cases
  ok := ok && (<- assertEq "eval invalidVar"
    (eval defaultFuel emptyProg [] (.var 0) |>.map (fun _ => true))
    (.error (.invalidVar 0)))
  ok := ok && (<- assertEq "eval invalidDef"
    (eval defaultFuel emptyProg [] (.defRef 0) |>.map (fun _ => true))
    (.error (.invalidDef 0)))
  ok := ok && (<- assertEq "eval invalidCap"
    (eval defaultFuel emptyProg [] (.capRef 0) |>.map (fun _ => true))
    (.error (.invalidCap 0)))
  ok := ok && (<- assertEq "eval notAFunction"
    (eval defaultFuel emptyProg [] (.app (.u64Lit 1) (.u64Lit 2))
      |>.map (fun _ => true))
    (.error .notAFunction))
  let erasedVarRefProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .letIn .zero .u64Ty (.u64Lit 1) (.var 0)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "erase rejects reference to erased var"
    (eraseProgram erasedVarRefProg |>.map (fun _ => true))
    (.error (.eraseError "reference to erased variable")))
  let mainWithParamProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := [{ mult := .many, ty := .u64Ty }]
      retTy := .u64Ty
      body := .var 0
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "erase rejects main with runtime param"
    (eraseProgram mainWithParamProg |>.map (fun _ => true))
    (.error (.eraseError "main must have 0 runtime parameters")))
  let unboundVarProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .letIn .many .u64Ty (.u64Lit 1)
        (.letIn .many .u64Ty (.u64Lit 2) (.var 4))
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "erase reports original unbound var index"
    (eraseProgram unboundVarProg |>.map (fun _ => true))
    (.error (.invalidVar 4)))
  let invalidCapMainProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .cap
      params := [{ mult := .one, ty := .capRef 7 }]
      retTy := .u64Ty
      body := .u64Lit 0
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "erase rejects invalidCap in main param"
    (eraseProgram invalidCapMainProg |>.map (fun _ => true))
    (.error (.invalidCap 7)))
  let invalidCapHelperProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "helper"
        isExposed := false
        piKind := .cap
        params := [{ mult := .one, ty := .capRef 3 }]
        retTy := .u64Ty
        body := .u64Lit 1 },
      { name := "main"
        isExposed := false
        piKind := .pure
        params := []
        retTy := .u64Ty
        body := .u64Lit 0 }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "erase rejects invalidCap in helper param"
    (eraseProgram invalidCapHelperProg |>.map (fun _ => true))
    (.error (.invalidCap 3)))
  let invalidCapLetProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .cap
      params := []
      retTy := .u64Ty
      body := .letIn .one (.capRef 5) (.u64Lit 1) (.u64Lit 0)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "erase rejects invalidCap in letIn type"
    (eraseProgram invalidCapLetProg |>.map (fun _ => true))
    (.error (.invalidCap 5)))
  let malformedDivProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .cap
      params := []
      retTy := .u64Ty
      body := .primBin .checkedDiv (.u64Lit 10) (.u64Lit 2) none
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "erase rejects checkedDiv without capArg"
    (eraseProgram malformedDivProg |>.map (fun _ => true))
    (.error (.eraseError "malformed primitive binary op")))
  let malformedWrapProg : CProgram := {
    caps := #[trapDecl]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .cap
      params := [{ mult := .one, ty := .capRef 0 }]
      retTy := .u64Ty
      body := .primBin .wrappingAdd (.u64Lit 1) (.u64Lit 2) (some (.var 0))
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "erase rejects wrappingAdd with capArg"
    (eraseProgram malformedWrapProg |>.map (fun _ => true))
    (.error (.eraseError "malformed primitive binary op")))
  let forwardCallProg : CProgram := {
    caps := #[]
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
    mainId := 0
  }
  ok := ok && (<- assertEq "erase rejects forward call"
    (eraseProgram forwardCallProg |>.map (fun _ => true))
    (.error (.eraseError "forward or recursive call to def 1")))
  let selfRecWrapProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "loop"
        isExposed := false
        piKind := .pure
        params := [{ mult := .many, ty := .u64Ty }]
        retTy := .u64Ty
        body := .app (.defRef 0) (.var 0) },
      { name := "main"
        isExposed := false
        piKind := .pure
        params := []
        retTy := .u64Ty
        body := .app (.defRef 0) (.u64Lit 1) }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "erase rejects self-recursive call"
    (eraseProgram selfRecWrapProg |>.map (fun _ => true))
    (.error (.eraseError "forward or recursive call to def 0")))
  ok := ok && (<- assertEq "erase rejects missing mainId with invalidDef"
    (eraseProgram emptyProg |>.map (fun _ => true))
    (.error (.invalidDef 0)))
  let callMissingDefProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .app (.defRef 9) (.u64Lit 1)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "erase rejects call to missing def with invalidDef"
    (eraseProgram callMissingDefProg |>.map (fun _ => true))
    (.error (.invalidDef 9)))
  let arityMismatchProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "id"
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
        body := .app (.app (.defRef 0) (.u64Lit 1)) (.u64Lit 2) }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "erase rejects arity mismatch"
    (eraseProgram arityMismatchProg |>.map (fun _ => true))
    (.error (.eraseError "arity mismatch calling id")))
  let missingArgsProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "id"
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
        body := .defRef 0 }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "erase rejects missing args on bare defRef"
    (eraseProgram missingArgsProg |>.map (fun _ => true))
    (.error (.eraseError "missing arguments calling id")))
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

  if ok then
    IO.println "[Core] tests passed."
  return ok

end FunTest.Core
