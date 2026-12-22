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

private instance : ToString RProgram where
  toString p := p.dump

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

  let pairTerm : Term := .pair .many .many (.u64Lit 10) (.u64Lit 20)
  ok := ok && (<- assertEq "NbE fst beta-reduces pair"
    (evalQuote emptyProg [] 0 (.fst .many .many pairTerm))
    (.ok (.u64Lit 10)))
  ok := ok && (<- assertEq "NbE snd beta-reduces pair"
    (evalQuote emptyProg [] 0 (.snd .many .many pairTerm))
    (.ok (.u64Lit 20)))

  let sigmaTyVal : Val :=
    .sigma .many .many .u64Ty { env := [], body := .u64Ty }
  let pVal : Val := .neu (.var 0)
  let etaPairVal : Val :=
    .pair .many .many (.neu (.fst .many .many (.var 0)))
      (.neu (.snd .many .many (.var 0)))
  ok := ok && (<- assertEq "sigma eta equivalence"
    (conv defaultFuel emptyProg 1 sigmaTyVal pVal etaPairVal) (.ok true))

  ok := ok && (<- assertEq "NbE lower (lift v) reduces to v"
    (evalQuote emptyProg [] 0 (.lower (.lift (.u64Lit 42))))
    (.ok (.u64Lit 42)))

  let liftTyVal : Val := .liftTy 1 .u64Ty
  let xVal : Val := .neu (.var 0)
  let etaLiftVal : Val := .lift (.neu (.lower (.var 0)))
  ok := ok && (<- assertEq "lift eta equivalence"
    (conv defaultFuel emptyProg 1 liftTyVal xVal etaLiftVal) (.ok true))

  let sigMM : Term := .sigma .many .many .u64Ty .u64Ty
  let sigMZ : Term := .sigma .many .zero .u64Ty .u64Ty
  let sigZM : Term := .sigma .zero .many .u64Ty .u64Ty
  ok := ok && (<- assertEq "conv distinguishes sigma snd mult"
    (convTerms emptyProg 0 (.space 0) sigMM sigMZ) (.ok false))
  ok := ok && (<- assertEq "conv distinguishes sigma fst mult"
    (convTerms emptyProg 0 (.space 0) sigMM sigZM) (.ok false))
  ok := ok && (<- assertEq "conv distinguishes liftTy delta"
    (convTerms emptyProg 0 (.space 2)
      (.liftTy 1 .u64Ty) (.liftTy 2 .u64Ty)) (.ok false))

  let stuckApp : Term := .app (.u64Lit 0) (.u64Lit 0)
  ok := ok && (<- assertEq "NbE boolRec true short-circuits elseBranch"
    (evalQuote emptyProg [] 0
      (.boolRec .u64Ty (.boolLit true) (.u64Lit 1) stuckApp))
    (.ok (.u64Lit 1)))
  ok := ok && (<- assertEq "NbE boolRec false short-circuits thenBranch"
    (evalQuote emptyProg [] 0
      (.boolRec .u64Ty (.boolLit false) stuckApp (.u64Lit 2)))
    (.ok (.u64Lit 2)))

  let neuBoolRec : Term :=
    .boolRec .u64Ty (.var 0) (.u64Lit 1) (.u64Lit 2)
  ok := ok && (<- assertEq "NbE boolRec on neutral scrutinee stays neutral"
    (evalQuote emptyProg [.neu (.var 0)] 1 neuBoolRec) (.ok neuBoolRec))

  ok := ok && (<- assertEq "NbE eq u64 constant-folds"
    (evalQuote emptyProg [] 0
      (.primBin .eq (.u64Lit 5) (.u64Lit 5) none))
    (.ok (.boolLit true)))
  ok := ok && (<- assertEq "NbE ne u64 constant-folds"
    (evalQuote emptyProg [] 0
      (.primBin .ne (.u64Lit 5) (.u64Lit 3) none))
    (.ok (.boolLit true)))
  ok := ok && (<- assertEq "NbE lt u64 constant-folds"
    (evalQuote emptyProg [] 0
      (.primBin .lt (.u64Lit 5) (.u64Lit 3) none))
    (.ok (.boolLit false)))
  ok := ok && (<- assertEq "NbE le u64 constant-folds"
    (evalQuote emptyProg [] 0
      (.primBin .le (.u64Lit 5) (.u64Lit 5) none))
    (.ok (.boolLit true)))
  ok := ok && (<- assertEq "conv distinguishes boolLit true vs false"
    (convTerms emptyProg 0 .boolTy (.boolLit true) (.boolLit false))
    (.ok false))
  let neuBoolV1 : Val :=
    .neu (.boolRec { env := [], body := .u64Ty } (.var 0)
      (.u64Lit 1) (.u64Lit 2))
  let neuBoolV2 : Val :=
    .neu (.boolRec { env := [], body := .u64Ty } (.var 0)
      (.u64Lit 1) (.u64Lit 9))
  ok := ok && (<- assertEq "convNeutral distinguishes boolRec branches"
    (conv defaultFuel emptyProg 1 .u64Ty neuBoolV1 neuBoolV2) (.ok false))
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

  let rtPairProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .letIn .many (.sigma .many .many .u64Ty .u64Ty)
        (.pair .many .many (.u64Lit 10) (.u64Lit 32))
        (.primBin .wrappingAdd
          (.fst .many .many (.var 0))
          (.snd .many .many (.var 0)) none)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram accepts runtime pair + fst/snd"
    (checkProgram defaultFuel rtPairProg) (.ok ()))
  ok := ok && (<- assertEq "eraseAndRun runtime pair + fst/snd returns 42"
    (eraseAndRun rtPairProg) (.ok (.ok (.u64 42))))

  let refinePairProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .pair .many .zero (.u64Lit 42) .unitLit
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "refinement pair erases directly to RExpr.num"
    (eraseProgram refinePairProg)
    (.ok { funcs := #[{ arity := 0, body := .num 42 }], mainId := 0 }))

  let refineFstProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .fst .many .zero (.pair .many .zero (.u64Lit 42) .unitLit)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "eraseAndRun refinement fst returns 42"
    (eraseAndRun refineFstProg) (.ok (.ok (.u64 42))))

  let existSndProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .snd .zero .many (.pair .zero .many .u64Ty (.u64Lit 42))
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "eraseAndRun existential (0, many) snd returns 42"
    (eraseAndRun existSndProg) (.ok (.ok (.u64 42))))

  let erasedSndProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .snd .many .zero (.pair .many .zero (.u64Lit 42) .unitLit)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "erase rejects projection of erased sigma comp"
    (eraseProgram erasedSndProg |>.map (fun _ => true))
    (.error (.eraseError "projection of erased component")))

  let liftLowerProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .lower (.lift (.u64Lit 42))
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "lift/lower erase transparently to RExpr.num"
    (eraseProgram liftLowerProg)
    (.ok { funcs := #[{ arity := 0, body := .num 42 }], mainId := 0 }))
  ok := ok && (<- assertEq "eraseAndRun lift/lower returns 42"
    (eraseAndRun liftLowerProg) (.ok (.ok (.u64 42))))

  let boolShortCircuitProg : CProgram := {
    caps := #[trapDecl]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .cap
      params := [{ mult := .one, ty := .capRef 0 }]
      retTy := .u64Ty
      body := .boolRec .u64Ty
        (.primBin .lt (.u64Lit 1) (.u64Lit 2) none)
        (.u64Lit 42)
        (.neverRec .u64Ty (.trapAbort .contractViolation (.var 0)))
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram accepts boolRec with lt + trapAbort"
    (checkProgram defaultFuel boolShortCircuitProg) (.ok ()))
  ok := ok && (<- assertEq "eraseAndRun boolRec short-circuits trapBranch"
    (eraseAndRun boolShortCircuitProg) (.ok (.ok (.u64 42))))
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

  let depSigmaProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .letIn .zero (.sigma .zero .many (.space 0) (.var 0))
        (.pair .zero .many .u64Ty (.u64Lit 42))
        (.letIn .zero .u64Ty (.snd .zero .many (.var 0)) (.u64Lit 42))
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram accepts dependent sigma (0, many)"
    (checkProgram defaultFuel depSigmaProg) (.ok ()))

  let refineSigmaProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .letIn .many (.sigma .many .zero .u64Ty .unitTy)
        (.pair .many .zero (.u64Lit 42) .unitLit)
        (.fst .many .zero (.var 0))
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram accepts refinement sigma (many, 0)"
    (checkProgram defaultFuel refineSigmaProg) (.ok ()))
  ok := ok && (<- assertEq "eraseAndRun checked refinement sigma returns 42"
    (eraseAndRun refineSigmaProg) (.ok (.ok (.u64 42))))

  let liftCheckProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .letIn .zero (.space 1)
        (.ann (.liftTy 1 .u64Ty) (.space 1))
        (.letIn .zero (.var 0) (.lift (.u64Lit 42))
          (.letIn .zero .u64Ty (.lower (.var 0)) (.u64Lit 42)))
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram accepts Lift 1 u64Ty : Space 1"
    (checkProgram defaultFuel liftCheckProg) (.ok ()))

  let capInSigmaProg : CProgram := {
    caps := #[trapDecl]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .letIn .zero (.space 0)
        (.sigma .many .many (.capRef 0) .u64Ty) (.u64Lit 0)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram rejects Cap in pure sigma"
    (isTypeError (checkProgram defaultFuel capInSigmaProg)) true)

  let runtimeZeroProjProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .letIn .many (.sigma .many .zero .u64Ty .unitTy)
        (.pair .many .zero (.u64Lit 42) .unitLit)
        (.unitRec .u64Ty (.snd .many .zero (.var 0)) (.u64Lit 0))
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram rejects runtime proj of zero comp"
    (isTypeError (checkProgram defaultFuel runtimeZeroProjProg)) true)

  let spaceInSpace0Prog : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .letIn .zero (.space 0) (.space 0) (.u64Lit 0)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram rejects Space 0 : Space 0"
    (isTypeError (checkProgram defaultFuel spaceInSpace0Prog)) true)

  let impredicativePiProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .letIn .zero (.space 0)
        (.pi .pure .zero (.space 0) (.var 0)) (.u64Lit 0)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram rejects impredicative Pi in Space 0"
    (isTypeError (checkProgram defaultFuel impredicativePiProg)) true)

  let capInLiftProg : CProgram := {
    caps := #[trapDecl]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .letIn .zero (.space 1) (.liftTy 1 (.capRef 0)) (.u64Lit 0)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram rejects Cap in Lift"
    (isTypeError (checkProgram defaultFuel capInLiftProg)) true)

  let trapInErasedPairProg : CProgram := {
    caps := #[trapDecl]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .cap
      params := [{ mult := .one, ty := .capRef 0 }]
      retTy := .u64Ty
      body := .letIn .many (.sigma .many .zero .u64Ty .neverTy)
        (.pair .many .zero (.u64Lit 42)
          (.trapAbort .contractViolation (.var 0)))
        (.fst .many .zero (.var 0))
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram rejects trapAbort in zero pair comp"
    (isTypeError (checkProgram defaultFuel trapInErasedPairProg)) true)

  let depBoolRecProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .boolRec
        (.boolRec (.space 0) (.var 0) .u64Ty .unitTy)
        (.boolLit true)
        (.u64Lit 42)
        .unitLit
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram accepts dependent boolRec motive"
    (checkProgram defaultFuel depBoolRecProg) (.ok ()))

  let badBranchProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .boolRec
        (.boolRec (.space 0) (.var 0) .u64Ty .unitTy)
        (.boolLit true)
        .unitLit
        (.u64Lit 42)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram rejects dependent boolRec mismatch"
    (isTypeError (checkProgram defaultFuel badBranchProg)) true)

  let trapInPureBranchProg : CProgram := {
    caps := #[trapDecl]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .boolRec .u64Ty (.boolLit true) (.u64Lit 42)
        (.neverRec .u64Ty (.trapAbort .contractViolation (.u64Lit 0)))
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram rejects trapAbort in pure dead branch"
    (isTypeError (checkProgram defaultFuel trapInPureBranchProg)) true)

  let badBoolScrutProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .boolRec .u64Ty (.u64Lit 1) (.u64Lit 2) (.u64Lit 3)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram rejects non-bool boolRec scrutinee"
    (isTypeError (checkProgram defaultFuel badBoolScrutProg)) true)

  let badBoolMotiveProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .boolRec (.space 0) (.boolLit true) .u64Ty .unitTy
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram rejects Space 1 runtime boolRec motive"
    (isTypeError (checkProgram defaultFuel badBoolMotiveProg)) true)

  let eqWithCapProg : CProgram := {
    caps := #[trapDecl]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .cap
      params := [{ mult := .one, ty := .capRef 0 }]
      retTy := .u64Ty
      body := .boolRec .u64Ty
        (.primBin .eq (.u64Lit 1) (.u64Lit 1) (some (.var 0)))
        (.u64Lit 1) (.u64Lit 0)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram rejects eq with capArg"
    (isTypeError (checkProgram defaultFuel eqWithCapProg)) true)

  let ltWithCapProg : CProgram := {
    caps := #[trapDecl]
    defs := #[{
      name := "main"
      isExposed := false
      piKind := .cap
      params := [{ mult := .one, ty := .capRef 0 }]
      retTy := .u64Ty
      body := .boolRec .u64Ty
        (.primBin .lt (.u64Lit 1) (.u64Lit 2) (some (.var 0)))
        (.u64Lit 1) (.u64Lit 0)
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "checkProgram rejects lt with capArg"
    (isTypeError (checkProgram defaultFuel ltWithCapProg)) true)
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
