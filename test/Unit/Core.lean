module

import Fun.Core.Check
import Fun.Lower.Erase
import Fun.Runtime.Eval

namespace FunTest.Core

open Fun.Core
open Fun.Lower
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

private def pureMain (body : Term) (caps : Array CCapDecl := #[]) : CProgram :=
  { caps := caps
    defs := #[{
      name := "main"
      unfold := false
      piKind := .pure
      params := []
      retTy := .u64Ty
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
      retTy := .u64Ty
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
      retTy := .u64Ty
      body := .letIn .many .u64Ty (.u64Lit 10)
        (.letIn .zero .u64Ty (.u64Lit 99)
          (.letIn .one (.capRef 0) (.var 2)
            (.letIn .many .u64Ty (.u64Lit 32)
              (.primBin .wrappingAdd (.var 3) (.var 0)))))
    }]
    mainId := 0 }

private def erasedVarRefProg : CProgram :=
  { caps := #[]
    defs := #[{
      name := "main"
      unfold := false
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
        unfold := false
        piKind := .pure
        params := []
        retTy := .u64Ty
        body := .defRef 1 },
      { name := "later"
        unfold := false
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
        unfold := false
        piKind := .pure
        params := [{ mult := .many, ty := .u64Ty }]
        retTy := .u64Ty
        body := .var 0 },
      { name := "main"
        unfold := false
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
        unfold := false
        piKind := .cap
        params := [{ mult := .one, ty := .capRef 0 }]
        retTy := .u64Ty
        body := .neverRec .u64Ty (.trapAbort .contractViolation (.var 0)) },
      { name := "main"
        unfold := false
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
    .app (.lam (.primBin .wrappingAdd (.var 0) (.u64Lit 2)))
      (.u64Lit 40)
  ok := ok && (<- assertEq "beta + wrappingAdd folds to 42"
    (evalQuote emptyProg [] 0 betaTerm) (.ok (.u64Lit 42)))

  let piTyVal : Val :=
    .pi .pure .many .u64Ty { env := [], body := .u64Ty }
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
        params := [{ mult := .many, ty := .u64Ty }]
        retTy := .u64Ty
        body := .primBin .wrappingAdd (.var 0) (.u64Lit 1) },
      { name := "opaque_add1"
        unfold := false
        piKind := .pure
        params := [{ mult := .many, ty := .u64Ty }]
        retTy := .u64Ty
        body := .primBin .wrappingAdd (.var 0) (.u64Lit 1) },
      { name := "unfold_cap_fn"
        unfold := true
        piKind := .cap
        params := [{ mult := .many, ty := .u64Ty }]
        retTy := .u64Ty
        body := .primBin .wrappingAdd (.var 0) (.u64Lit 1) }
    ]
    mainId := 0
  }
  ok := ok && (<- assertEq "unfold pure defRef unfolds"
    (evalQuote expProg [] 0 (.app (.defRef 0) (.u64Lit 41)))
    (.ok (.u64Lit 42)))
  ok := ok && (<- assertEq "opaque pure defRef stays neutral"
    (evalQuote expProg [] 0 (.app (.defRef 1) (.u64Lit 41)))
    (.ok (.app (.defRef 1) (.u64Lit 41))))
  ok := ok && (<- assertEq "unfold cap defRef stays neutral"
    (evalQuote expProg [] 0 (.app (.defRef 2) (.u64Lit 41)))
    (.ok (.app (.defRef 2) (.u64Lit 41))))

  ok := ok && (<- assertEq "NbE unitRec on unitLit reduces to body"
    (evalQuote emptyProg [] 0 (.unitRec .u64Ty .unitLit (.u64Lit 42)))
    (.ok (.u64Lit 42)))

  let recUnfoldProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "loop"
      unfold := true
      piKind := .pure
      params := []
      retTy := .u64Ty
      body := .defRef 0
    }]
    mainId := 0
  }
  ok := ok && (<- assertEq "self-recursive unfold defRef hits outOfFuel"
    (eval 10 recUnfoldProg [] (.defRef 0) |>.map (fun _ => true))
    (.error .outOfFuel))

  let pairTerm : Term := .pair .many .many (.u64Lit 10) (.u64Lit 32)
  ok := ok && (<- assertEq "NbE fst/snd beta-reduce pair"
    (evalQuote emptyProg [] 0
      (.primBin .wrappingAdd
        (.fst .many .many pairTerm) (.snd .many .many pairTerm)))
    (.ok (.u64Lit 42)))

  let sigmaTyVal : Val :=
    .sigma .many .many .u64Ty { env := [], body := .u64Ty }
  let pVal : Val := .neu (.var 0)
  let etaPairVal : Val :=
    .pair .many .many (.neu (.fst .many .many (.var 0)))
      (.neu (.snd .many .many (.var 0)))
  ok := ok && (<- assertEq "sigma eta equivalence"
    (conv defaultFuel emptyProg [sigmaTyVal] sigmaTyVal pVal etaPairVal)
    (.ok true))

  ok := ok && (<- assertEq "NbE lower (lift v) reduces to v"
    (evalQuote emptyProg [] 0 (.lower (.lift (.u64Lit 42))))
    (.ok (.u64Lit 42)))

  let liftTyVal : Val := .liftTy 1 .u64Ty
  let xVal : Val := .neu (.var 0)
  let etaLiftVal : Val := .lift (.neu (.lower (.var 0)))
  ok := ok && (<- assertEq "lift eta equivalence"
    (conv defaultFuel emptyProg [liftTyVal] liftTyVal xVal etaLiftVal)
    (.ok true))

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

  let mkNot (t : Term) : Term :=
    .boolRec .boolTy t (.boolLit false) (.boolLit true)
  let twoU64Env : List Val := [.neu (.var 1), .neu (.var 0)]
  ok := ok && (<- assertEq "NbE not (a == b) reduces to a != b"
    (evalQuote emptyProg twoU64Env 2
      (mkNot (.primBin .eq (.var 1) (.var 0))))
    (.ok (.primBin .ne (.var 1) (.var 0))))
  ok := ok && (<- assertEq "NbE not (a != b) reduces to a == b"
    (evalQuote emptyProg twoU64Env 2
      (mkNot (.primBin .ne (.var 1) (.var 0))))
    (.ok (.primBin .eq (.var 1) (.var 0))))
  ok := ok && (<- assertEq "NbE not (a < b) reduces to b <= a"
    (evalQuote emptyProg twoU64Env 2
      (mkNot (.primBin .lt (.var 1) (.var 0))))
    (.ok (.primBin .le (.var 0) (.var 1))))
  ok := ok && (<- assertEq "NbE not (a <= b) reduces to b < a"
    (evalQuote emptyProg twoU64Env 2
      (mkNot (.primBin .le (.var 1) (.var 0))))
    (.ok (.primBin .lt (.var 0) (.var 1))))
  ok := ok && (<- assertEq "NbE not (not b) reduces to b"
    (evalQuote emptyProg [.neu (.var 0)] 1 (mkNot (mkNot (.var 0))))
    (.ok (.var 0)))

  ok := ok && (<- assertEq "conv proof irrelevance on isTrue"
    (conv defaultFuel emptyProg [.boolTy] (.isTrue (.neu (.var 0)))
      .trueIntro (.neu (.var 0)))
    (.ok true))

  ok := ok && (<- assertEq "NbE divUnchecked constant-folds on nonzero"
    (evalQuote emptyProg [] 0
      (.divUnchecked (.u64Lit 20) (.u64Lit 4) .trueIntro))
    (.ok (.u64Lit 5)))

  let divZeroUnchecked : Term :=
    .divUnchecked (.u64Lit 20) (.u64Lit 0) (.var 0)
  ok := ok && (<- assertEq "NbE divUnchecked stays neutral on zero"
    (evalQuote emptyProg [.neu (.var 0)] 1 divZeroUnchecked)
    (.ok divZeroUnchecked))

  let divNeu1 : Val := .neu (.divUnchecked (.u64Lit 20) (.u64Lit 0) .trueIntro)
  let divNeu2 : Val :=
    .neu (.divUnchecked (.u64Lit 20) (.u64Lit 0) (.neu (.var 0)))
  ok := ok && (<- assertEq "convNeutral divUnchecked ignores proofs"
    (conv defaultFuel emptyProg [.isTrue (.boolLit false)] .u64Ty
      divNeu1 divNeu2)
    (.ok true))

  let opaquePropProg : CProgram := {
    caps := #[]
    defs := #[{
      name := "opaque_div"
      unfold := false
      piKind := .pure
      params := [
        { mult := .many, ty := .u64Ty },
        { mult := .zero
          ty := .isTrue (.primBin .ne (.var 0) (.u64Lit 0)) }
      ]
      retTy := .u64Ty
      body := .divUnchecked (.u64Lit 10) (.var 1) (.var 0)
    }]
    mainId := 0
  }
  let xNeu : Val := .neu (.var 0)
  let appP1 : Val := .neu (.app (.app (.defRef 0) xNeu) (.neu (.var 1)))
  let appP2 : Val := .neu (.app (.app (.defRef 0) xNeu) (.neu (.var 2)))
  let propEnv : List Val :=
    [.isTrue (neZeroVal xNeu), .isTrue (neZeroVal xNeu), .u64Ty]
  ok := ok && (<- assertEq "convNeutral app applies proof irrelevance"
    (conv defaultFuel opaquePropProg propEnv .u64Ty appP1 appP2) (.ok true))

  let hoTy : Val := .pi .pure .many piTyVal { env := [], body := .u64Ty }
  let hoEnv : List Val := [piTyVal, hoTy]
  let gNeu : Val := .neu (.var 1)
  let gEta : Val := .lam { env := [gNeu], body := .app (.var 1) (.var 0) }
  let hoApp1 : Val := .neu (.app (.var 0) gNeu)
  let hoApp2 : Val := .neu (.app (.var 0) gEta)
  ok := ok && (<- assertEq "convNeutral app applies pi eta to args"
    (conv defaultFuel emptyProg hoEnv .u64Ty hoApp1 hoApp2) (.ok true))

  let neScrut : Neutral := .primBin .ne xNeu (.u64Lit 0)
  let u64Motive : Closure := { env := [], body := .u64Ty }
  let brThen1 : Closure :=
    { env := [xNeu], body := .app (.app (.defRef 0) (.var 1)) (.var 0) }
  let brThen2 : Closure :=
    { env := [xNeu], body := .app (.app (.defRef 0) (.var 1)) .trueIntro }
  let brElse : Closure := { env := [], body := .u64Lit 0 }
  let br1 : Val := .neu (.boolRec u64Motive neScrut brThen1 brElse)
  let br2 : Val := .neu (.boolRec u64Motive neScrut brThen2 brElse)
  ok := ok && (<- assertEq "convNeutral boolRec extends tyEnv with path proof"
    (conv defaultFuel opaquePropProg [.u64Ty] .u64Ty br1 br2) (.ok true))

  let refPairTy : Val := .sigma .many .zero .u64Ty
    { env := [], body := .isTrue (.primBin .ne (.var 0) (.u64Lit 0)) }
  let fstP : Val := .neu (.fst .many .zero (.var 0))
  let sndP : Val := .neu (.snd .many .zero (.var 0))
  let projApp1 : Val := .neu (.app (.app (.defRef 0) fstP) sndP)
  let projApp2 : Val := .neu (.app (.app (.defRef 0) fstP) .trueIntro)
  ok := ok && (<- assertEq "convNeutral fst/snd synthesize dependent types"
    (conv defaultFuel opaquePropProg [refPairTy] .u64Ty projApp1 projApp2)
    (.ok true))

  let lowApp : Val := .neu (.app (.lower (.var 0)) (.u64Lit 5))
  ok := ok && (<- assertEq "convNeutral lower synthesizes lifted Pi type"
    (conv defaultFuel emptyProg [.liftTy 1 piTyVal] .u64Ty lowApp lowApp)
    (.ok true))

  ok := ok && (<- assertEq "convNeutral rejects out-of-bounds var level"
    (conv defaultFuel emptyProg [.u64Ty] .u64Ty (.neu (.var 2)) (.neu (.var 2)))
    (.error (.invalidVar 2)))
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

  ok := ok && (<- assertEq "erase rejects non-runtime term in value position"
    (eraseProgram (pureMain .u64Ty) |>.map (fun _ => true))
    (.error (.eraseError "non-runtime term in erased value position")))

  let rtPairProg := pureMain
    (.letIn .many (.sigma .many .many .u64Ty .u64Ty)
      (.pair .many .many (.u64Lit 10) (.u64Lit 32))
      (.primBin .wrappingAdd
        (.fst .many .many (.var 0))
        (.snd .many .many (.var 0))))
  ok := ok && (<- assertEq "eraseAndRun runtime pair + fst/snd returns 42"
    (eraseAndRun rtPairProg) (.ok (.ok (.u64 42))))

  let refinePairProg := pureMain (.pair .many .zero (.u64Lit 42) .unitLit)
  ok := ok && (<- assertEq "refinement pair erases directly to RExpr.num"
    (eraseProgram refinePairProg)
    (.ok { funcs := #[{ arity := 0, body := .num 42 }], mainId := 0 }))

  let existSndProg := pureMain
    (.snd .zero .many (.pair .zero .many .u64Ty (.u64Lit 42)))
  ok := ok && (<- assertEq "eraseAndRun existential (0, many) snd returns 42"
    (eraseAndRun existSndProg) (.ok (.ok (.u64 42))))

  let erasedSndProg := pureMain
    (.snd .many .zero (.pair .many .zero (.u64Lit 42) .unitLit))
  ok := ok && (<- assertEq "erase rejects projection of erased sigma comp"
    (eraseProgram erasedSndProg |>.map (fun _ => true))
    (.error (.eraseError "projection of erased component")))

  let liftLowerProg := pureMain (.lower (.lift (.u64Lit 42)))
  ok := ok && (<- assertEq "lift/lower erase transparently to RExpr.num"
    (eraseProgram liftLowerProg)
    (.ok { funcs := #[{ arity := 0, body := .num 42 }], mainId := 0 }))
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
        params := [{ mult := .many, ty := .u64Ty }]
        retTy := .u64Ty
        body := .var 0 },
      { name := "main"
        unfold := false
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

  ok := ok && (<- assertEq "checkProgram rejects erased var at runtime"
    (isTypeError (checkProgram defaultFuel erasedVarRefProg)) true)

  let capInErasedProg := capMain (.letIn .zero (.space 0) (.var 0) (.u64Lit 0))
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
          ty := .pi .cap .many (.capRef 0) .u64Ty
        }]
        retTy := .u64Ty
        body := .u64Lit 0 },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := .u64Ty
        body := .u64Lit 0 }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram rejects pi.cap in comptime param"
    (isTypeError (checkProgram defaultFuel piCapComptimeProg)) true)

  let trapInPureProg := pureMain
    (.neverRec .u64Ty (.trapAbort .contractViolation (.u64Lit 0))) #[trapDecl]
  ok := ok && (<- assertEq "checkProgram rejects trapAbort in pure def"
    (isTypeError (checkProgram defaultFuel trapInPureProg)) true)

  let trapInErasedProg := capMain
    (.letIn .zero .neverTy (.trapAbort .contractViolation (.var 0)) (.u64Lit 0))
  ok := ok && (<- assertEq "checkProgram rejects trapAbort in erased position"
    (isTypeError (checkProgram defaultFuel trapInErasedProg)) true)

  let badMotiveProg := pureMain (.unitRec (.space 0) .unitLit .u64Ty)
  ok := ok && (<- assertEq "checkProgram rejects Space 1 runtime unitRec motive"
    (isTypeError (checkProgram defaultFuel badMotiveProg)) true)

  let depSigmaProg := pureMain
    (.letIn .zero (.sigma .zero .many (.space 0) (.var 0))
      (.pair .zero .many .u64Ty (.u64Lit 42))
      (.letIn .zero .u64Ty (.snd .zero .many (.var 0)) (.u64Lit 42)))
  ok := ok && (<- assertEq "checkProgram accepts dependent sigma (0, many)"
    (checkProgram defaultFuel depSigmaProg) (.ok ()))

  let refineSigmaProg := pureMain
    (.letIn .many (.sigma .many .zero .u64Ty .unitTy)
      (.pair .many .zero (.u64Lit 42) .unitLit)
      (.fst .many .zero (.var 0)))
  ok := ok && (<- assertEq "checkProgram accepts refinement sigma (many, 0)"
    (checkProgram defaultFuel refineSigmaProg) (.ok ()))

  let liftCheckProg := pureMain
    (.letIn .zero (.space 1)
      (.ann (.liftTy 1 .u64Ty) (.space 1))
      (.letIn .zero (.var 0) (.lift (.u64Lit 42))
        (.letIn .zero .u64Ty (.lower (.var 0)) (.u64Lit 42))))
  ok := ok && (<- assertEq "checkProgram accepts Lift 1 u64Ty : Space 1"
    (checkProgram defaultFuel liftCheckProg) (.ok ()))

  let capInSigmaProg := pureMain
    (.letIn .zero (.space 0)
      (.sigma .many .many (.capRef 0) .u64Ty) (.u64Lit 0)) #[trapDecl]
  ok := ok && (<- assertEq "checkProgram rejects Cap in pure sigma"
    (isTypeError (checkProgram defaultFuel capInSigmaProg)) true)

  let runtimeZeroProjProg := pureMain
    (.letIn .many (.sigma .many .zero .u64Ty .unitTy)
      (.pair .many .zero (.u64Lit 42) .unitLit)
      (.unitRec .u64Ty (.snd .many .zero (.var 0)) (.u64Lit 0)))
  ok := ok && (<- assertEq "checkProgram rejects runtime proj of zero comp"
    (isTypeError (checkProgram defaultFuel runtimeZeroProjProg)) true)

  let spaceInSpace0Prog := pureMain
    (.letIn .zero (.space 0) (.space 0) (.u64Lit 0))
  ok := ok && (<- assertEq "checkProgram rejects Space 0 : Space 0"
    (isTypeError (checkProgram defaultFuel spaceInSpace0Prog)) true)

  let impredicativePiProg := pureMain
    (.letIn .zero (.space 0)
      (.pi .pure .zero (.space 0) (.var 0)) (.u64Lit 0))
  ok := ok && (<- assertEq "checkProgram rejects impredicative Pi in Space 0"
    (isTypeError (checkProgram defaultFuel impredicativePiProg)) true)

  let capInLiftProg := pureMain
    (.letIn .zero (.space 1) (.liftTy 1 (.capRef 0)) (.u64Lit 0)) #[trapDecl]
  ok := ok && (<- assertEq "checkProgram rejects Cap in Lift"
    (isTypeError (checkProgram defaultFuel capInLiftProg)) true)

  let depBoolRecProg := pureMain
    (.boolRec
      (.boolRec (.space 0) (.var 0) .u64Ty .unitTy)
      (.boolLit true)
      (.u64Lit 42)
      .unitLit)
  ok := ok && (<- assertEq "checkProgram accepts dependent boolRec motive"
    (checkProgram defaultFuel depBoolRecProg) (.ok ()))

  let badBranchProg := pureMain
    (.boolRec
      (.boolRec (.space 0) (.var 0) .u64Ty .unitTy)
      (.boolLit true)
      .unitLit
      (.u64Lit 42))
  ok := ok && (<- assertEq "checkProgram rejects dependent boolRec mismatch"
    (isTypeError (checkProgram defaultFuel badBranchProg)) true)

  let pathDivProg : CProgram := {
    caps := #[]
    defs := #[
      { name := "safe_div"
        unfold := false
        piKind := .pure
        params := [
          { mult := .many, ty := .u64Ty },
          { mult := .many, ty := .u64Ty }
        ]
        retTy := .u64Ty
        body := .boolRec .u64Ty
          (.primBin .ne (.var 0) (.u64Lit 0))
          (.divUnchecked (.var 2) (.var 1) (.var 0))
          (.u64Lit 0) },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := .u64Ty
        body := .primBin .wrappingAdd
          (.app (.app (.defRef 0) (.u64Lit 20)) (.u64Lit 4))
          (.app (.app (.defRef 0) (.u64Lit 20)) (.u64Lit 0)) }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram accepts path-dependent boolRec div"
    (checkProgram defaultFuel pathDivProg) (.ok ()))
  ok := ok && (<- assertEq "eraseAndRun path-dependent boolRec div = 5"
    (eraseAndRun pathDivProg) (.ok (.ok (.u64 5))))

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
        retTy := .u64Ty
        body := .letIn .zero (.space 1) .prop
          (.letIn .zero (.space 0)
            (.pi .pure .zero (.isTrue (.var 2)) .u64Ty)
            (.letIn .zero (.isTrue (.var 3))
              (.ann (.var 2) (.isTrue (.var 3)))
              (.boolRec .u64Ty (.var 4) (.u64Lit 1)
                (.letIn .zero (.isTrue (.boolRec .boolTy (.var 5)
                    (.boolLit false) (.boolLit true)))
                  (.var 0) (.u64Lit 2))))) },
      { name := "main"
        unfold := false
        piKind := .pure
        params := []
        retTy := .u64Ty
        body := .app (.app (.defRef 0) (.boolLit true)) .trueIntro }
    ]
    mainId := 1
  }
  ok := ok && (<- assertEq "checkProgram accepts Prop in Pi/letIn/ann/else"
    (checkProgram defaultFuel propRulesProg) (.ok ()))

  let propSigmaProg := pureMain
    (.letIn .many (.sigma .many .zero .unitTy (.isTrue (.boolLit true)))
      (.pair .many .zero .unitLit .trueIntro)
      (.unitRec .u64Ty (.fst .many .zero (.var 0)) (.u64Lit 42)))
  ok := ok && (<- assertEq "checkProgram accepts Sigma (many, 0) with Prop"
    (checkProgram defaultFuel propSigmaProg) (.ok ()))
  ok := ok && (<- assertEq "eraseAndRun Sigma (many, 0) with Prop = 42"
    (eraseAndRun propSigmaProg) (.ok (.ok (.u64 42))))

  let badDivProofProg := pureMain
    (.divUnchecked (.u64Lit 20) (.u64Lit 0) .trueIntro)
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
      retTy := .u64Ty
      body := .divUnchecked (.u64Lit 20) (.u64Lit 0) (.var 0)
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
        retTy := .u64Ty
        body := .u64Lit 4 },
      { name := "main"
        unfold := false
        piKind := .cap
        params := [{ mult := .one, ty := .capRef 0 }]
        retTy := .u64Ty
        body := mainBody }
    ]
    mainId := 1
  }

  let capBoolRecProg := capBoolProg
    (.boolRec .u64Ty
      (.primBin .ne (.app (.defRef 0) (.var 0)) (.u64Lit 0))
      (.letIn .zero (.isTrue (.boolLit true)) (.var 0) (.u64Lit 1))
      (.u64Lit 0))
  ok := ok && (<- assertEq "checkProgram isolates cap scrutinee in boolRec"
    (checkProgram defaultFuel capBoolRecProg) (.ok ()))

  let capBoolLeakProg := capBoolProg
    (.boolRec .u64Ty
      (.primBin .ne (.app (.defRef 0) (.var 0)) (.u64Lit 0))
      (.divUnchecked (.u64Lit 20) (.app (.defRef 0) (.var 1)) (.var 0))
      (.u64Lit 0))
  ok := ok && (<- assertEq "checkProgram rejects cap scrutinee proof leak"
    (isTypeError (checkProgram defaultFuel capBoolLeakProg)) true)

  let badPropPiMultProg := pureMain
    (.letIn .zero (.space 0)
      (.pi .pure .many (.isTrue (.boolLit true)) .u64Ty) (.u64Lit 0))
  ok := ok && (<- assertEq "checkProgram rejects non-zero Prop in Pi"
    (isTypeError (checkProgram defaultFuel badPropPiMultProg)) true)

  let badPropSigmaMultProg := pureMain
    (.letIn .zero (.space 0)
      (.sigma .many .many .unitTy (.isTrue (.boolLit true))) (.u64Lit 0))
  ok := ok && (<- assertEq "checkProgram rejects non-zero Prop in Sigma"
    (isTypeError (checkProgram defaultFuel badPropSigmaMultProg)) true)

  let badPropLetMultProg := pureMain
    (.letIn .many (.isTrue (.boolLit true)) .trueIntro (.u64Lit 0))
  ok := ok && (<- assertEq "checkProgram rejects non-zero Prop in letIn"
    (isTypeError (checkProgram defaultFuel badPropLetMultProg)) true)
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
