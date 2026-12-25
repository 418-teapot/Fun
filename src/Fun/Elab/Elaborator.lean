module

public import Fun.Common.Error
public import Fun.Syntax.Surface
public import Fun.Core.Syntax
import Fun.Elab.Builtin
import Fun.Elab.Format

namespace Fun.Elab

open Fun.Common
open Fun.Syntax
open Fun.Core

private def universeForType : Val -> Val
  | .capRef _ => .cap
  | .space n  => .space (n + 1)
  | _         => .space 0

private def appSpine (fn : Term) : List Term -> Term
  | []        => fn
  | a :: rest => appSpine (.app fn a) rest

private def paramRank : SParam -> Nat
  | .typed _ true _ _  => 0
  | .typed _ false _ _ => 1
  | .contract _ _      => 2

private structure InferRes where
  term : Term
  ty   : Val

private structure ValueTypeRes where
  term  : Term
  ty    : Val
  isCap : Bool

private structure LetHeaderRes where
  ctx     : ElabCtx
  tyTerm  : Term
  valTerm : Term

private structure PureTypeRes where
  term : Term
  val  : Val

private structure CallArgsRes where
  args : List Term
  env  : List Val

private def lookupVarType (ctx : ElabCtx) (loc : Loc) (name : String) :
    Except FunError InferRes :=
  match ctx.lookupLocal name with
  | some found =>
    let b := found.binding
    if !ctx.inType && b.mult == .zero then
      let msg :=
        s!"cannot use `comptime` variable `{name}` in runtime expression"
      .error (FunError.elabError loc msg)
    else if ctx.inType && b.isCap then
      let msg :=
        s!"cannot use capability `{name}` in type or `comptime` position"
      .error (FunError.elabError loc msg)
    else
      .ok { term := .var found.ix, ty := b.ty }
  | none =>
    match preludeTypeVal name with
    | some bt =>
      if ctx.inType then .ok { term := bt.term, ty := bt.ty }
      else
        let msg := s!"cannot use type `{name}` as a runtime value"
        .error (FunError.elabError loc msg)
    | none =>
      .error (FunError.elabError loc s!"undefined variable `{name}`")

private def isCapVal : Val -> Bool
  | .cap | .capRef _ | .pi .cap _ _ _ => true
  | _ => false

private def rejectCapType (loc : Loc) (msg : String) (v : Val) :
    Except FunError Unit :=
  if isCapVal v then .error (FunError.elabError loc msg) else .ok ()

private def rejectCapIfType (loc : Loc) : Val -> Except FunError Unit :=
  rejectCapType loc "capability type cannot be returned from `if`"

private def termHasFreeVar (depth : Nat) : Term -> Bool
  | .space _ | .cap | .intTy _ | .unitTy | .unitLit | .boolTy | .boolLit _
  | .neverTy | .capRef _ | .defRef _ | .intLit _ | .prop | .trueIntro => false
  | .var ix => ix == depth
  | .unitRec m s b =>
    termHasFreeVar (depth + 1) m || termHasFreeVar depth s ||
      termHasFreeVar depth b
  | .boolRec m s t e =>
    termHasFreeVar (depth + 1) m || termHasFreeVar depth s ||
      termHasFreeVar (depth + 1) t || termHasFreeVar (depth + 1) e
  | .neverRec m s =>
    termHasFreeVar (depth + 1) m || termHasFreeVar depth s
  | .trapAbort _ c | .fst _ _ c | .snd _ _ c | .liftTy _ c | .lift c
  | .lower c | .isTrue c | .falseElim c => termHasFreeVar depth c
  | .ann t ty | .app t ty | .primBin _ _ t ty | .pair _ _ t ty =>
    termHasFreeVar depth t || termHasFreeVar depth ty
  | .pi _ _ a b | .sigma _ _ a b =>
    termHasFreeVar depth a || termHasFreeVar (depth + 1) b
  | .lam b => termHasFreeVar (depth + 1) b
  | .letIn _ ty v b =>
    termHasFreeVar depth ty || termHasFreeVar depth v ||
      termHasFreeVar (depth + 1) b
  | .divUnchecked _ _ l r nz noOv =>
    termHasFreeVar depth l || termHasFreeVar depth r ||
      termHasFreeVar depth nz || termHasFreeVar depth noOv

private def shiftTerm (delta cutoff : Nat) : Term -> Term
  | .space l => .space l
  | .cap => .cap
  | .intTy ty => .intTy ty
  | .unitTy => .unitTy
  | .unitLit => .unitLit
  | .unitRec m s b =>
    .unitRec (shiftTerm delta (cutoff + 1) m) (shiftTerm delta cutoff s)
      (shiftTerm delta cutoff b)
  | .boolTy => .boolTy
  | .boolLit b => .boolLit b
  | .boolRec m s t e =>
    .boolRec (shiftTerm delta (cutoff + 1) m) (shiftTerm delta cutoff s)
      (shiftTerm delta (cutoff + 1) t) (shiftTerm delta (cutoff + 1) e)
  | .neverTy => .neverTy
  | .neverRec m s =>
    .neverRec (shiftTerm delta (cutoff + 1) m) (shiftTerm delta cutoff s)
  | .trapAbort r c => .trapAbort r (shiftTerm delta cutoff c)
  | .ann t ty => .ann (shiftTerm delta cutoff t) (shiftTerm delta cutoff ty)
  | .capRef id => .capRef id
  | .pi k m d c =>
    .pi k m (shiftTerm delta cutoff d) (shiftTerm delta (cutoff + 1) c)
  | .lam b => .lam (shiftTerm delta (cutoff + 1) b)
  | .app f a => .app (shiftTerm delta cutoff f) (shiftTerm delta cutoff a)
  | .var ix => if ix < cutoff then .var ix else .var (ix + delta)
  | .defRef id => .defRef id
  | .letIn m ty v b =>
    .letIn m (shiftTerm delta cutoff ty) (shiftTerm delta cutoff v)
      (shiftTerm delta (cutoff + 1) b)
  | .intLit v => .intLit v
  | .primBin op ty l r =>
    .primBin op ty (shiftTerm delta cutoff l) (shiftTerm delta cutoff r)
  | .sigma m1 m2 f s =>
    .sigma m1 m2 (shiftTerm delta cutoff f) (shiftTerm delta (cutoff + 1) s)
  | .pair m1 m2 f s =>
    .pair m1 m2 (shiftTerm delta cutoff f) (shiftTerm delta cutoff s)
  | .fst m1 m2 p => .fst m1 m2 (shiftTerm delta cutoff p)
  | .snd m1 m2 p => .snd m1 m2 (shiftTerm delta cutoff p)
  | .liftTy d ty => .liftTy d (shiftTerm delta cutoff ty)
  | .lift v => .lift (shiftTerm delta cutoff v)
  | .lower v => .lower (shiftTerm delta cutoff v)
  | .prop => .prop
  | .isTrue c => .isTrue (shiftTerm delta cutoff c)
  | .trueIntro => .trueIntro
  | .falseElim p => .falseElim (shiftTerm delta cutoff p)
  | .divUnchecked op ty l r nz noOv =>
    .divUnchecked op ty (shiftTerm delta cutoff l) (shiftTerm delta cutoff r)
      (shiftTerm delta cutoff nz) (shiftTerm delta cutoff noOv)

private def isBareIntLit : SExpr -> Bool
  | .num _ _ => true
  | _ => false

private def unwrapRefinement (term : Term) (ty : Val) : Prod Term Val :=
  match ty with
  | .sigma .many .zero fstTy _ =>
    unwrapRefinement (.fst .many .zero term) fstTy
  | _ => (term, ty)

private def pushBoolPath (ctx : ElabCtx) (cCond : Term) (condVal : Val)
    (negate : Bool) : ElabCtx :=
  let capMask := ctx.locals.map (fun b => b.isCap)
  let premise := boolPathPremise ctx.prog capMask cCond condVal negate
  ctx.pushParam "" .zero premise false

private def falseElimProp (targetProp hFalse : Term) : Term :=
  let motive := Term.sigma .many .zero .unitTy (shiftTerm 2 0 targetProp)
  Term.snd .many .zero (.neverRec motive (.falseElim hFalse))

-- From `hAnd : isTrue (if cP then cQ else false)`, prove `isTrue cP`.
private def mkAndFst (cP cQ hAnd : Term) : Term :=
  let andTerm :=
    Term.boolRec .boolTy (.var 1) (shiftTerm 3 0 cQ) (.boolLit false)
  let piTy := Term.pi .pure .zero (.isTrue andTerm) (.isTrue (.var 2))
  let motive := Term.sigma .many .zero .unitTy piTy
  let thenBr := Term.pair .many .zero .unitLit (.lam .trueIntro)
  let elseBr := Term.pair .many .zero .unitLit (.lam (.var 0))
  Term.app (.snd .many .zero (.boolRec motive cP thenBr elseBr)) hAnd

-- From `hAnd : isTrue (if cP then cQ else false)`, prove `isTrue cQ`.
private def mkAndSnd (cP cQ hAnd : Term) : Term :=
  let andTerm :=
    Term.boolRec .boolTy (.var 1) (shiftTerm 3 0 cQ) (.boolLit false)
  let piTy := Term.pi .pure .zero (.isTrue andTerm) (.isTrue (shiftTerm 3 0 cQ))
  let motive := Term.sigma .many .zero .unitTy piTy
  let thenBr := Term.pair .many .zero .unitLit (.lam (.var 0))
  let elseBr :=
    Term.pair .many .zero .unitLit
      (.lam (falseElimProp (.isTrue (shiftTerm 2 0 cQ)) (.var 0)))
  Term.app (.snd .many .zero (.boolRec motive cP thenBr elseBr)) hAnd

-- From `hP : isTrue cP` and `hQ : isTrue cQ`, prove
-- `isTrue (if cP then cQ else false)`.
private def mkAndIntro (cP cQ hP hQ : Term) : Term :=
  let andTerm :=
    Term.boolRec .boolTy (.var 2) (shiftTerm 4 0 cQ) (.boolLit false)
  let piTy := Term.pi .pure .zero (.isTrue (.var 1)) (.isTrue andTerm)
  let motive := Term.sigma .many .zero .unitTy piTy
  let thenBr := Term.pair .many .zero .unitLit (.lam (shiftTerm 2 0 hQ))
  let elseBr := Term.pair .many .zero .unitLit (.lam (.var 0))
  Term.app (.snd .many .zero (.boolRec motive cP thenBr elseBr)) hP

-- From `hP : isTrue cP`, prove `isTrue (if cP then true else cQ)`.
private def mkOrIntroL (cP cQ hP : Term) : Term :=
  let orTerm := Term.boolRec .boolTy (.var 2) (.boolLit true) (shiftTerm 4 0 cQ)
  let piTy := Term.pi .pure .zero (.isTrue (.var 1)) (.isTrue orTerm)
  let motive := Term.sigma .many .zero .unitTy piTy
  let thenBr := Term.pair .many .zero .unitLit (.lam .trueIntro)
  let elseBr :=
    Term.pair .many .zero .unitLit
      (.lam (falseElimProp (.isTrue (shiftTerm 2 0 cQ)) (.var 0)))
  Term.app (.snd .many .zero (.boolRec motive cP thenBr elseBr)) hP

-- From `hQ : isTrue cQ`, prove `isTrue (if cP then true else cQ)`.
private def mkOrIntroR (cP cQ hQ : Term) : Term :=
  let inner := Term.boolRec .boolTy (.var 1) (.boolLit true) (shiftTerm 3 0 cQ)
  let motive := Term.sigma .many .zero .unitTy (.isTrue inner)
  let thenBr := Term.pair .many .zero .unitLit .trueIntro
  let elseBr := Term.pair .many .zero .unitLit (shiftTerm 1 0 hQ)
  Term.snd .many .zero (.boolRec motive cP thenBr elseBr)

-- From `hQP : isTrue (if cQ then true else cP)`, prove
-- `isTrue (if cP then true else cQ)`.
private def mkOrComm (cQ cP hQP : Term) : Term :=
  let domOr := Term.boolRec .boolTy (.var 1) (.boolLit true) (shiftTerm 3 0 cP)
  let codOr :=
    Term.boolRec .boolTy (shiftTerm 3 0 cP) (.boolLit true) (.var 3)
  let piTy := Term.pi .pure .zero (.isTrue domOr) (.isTrue codOr)
  let motive := Term.sigma .many .zero .unitTy piTy
  let thenBr :=
    Term.pair .many .zero .unitLit
      (.lam (mkOrIntroR (shiftTerm 2 0 cP) (.boolLit true) .trueIntro))
  let elseBr :=
    Term.pair .many .zero .unitLit
      (.lam (mkOrIntroL (shiftTerm 2 0 cP) (.boolLit false) (.var 0)))
  Term.app (.snd .many .zero (.boolRec motive cQ thenBr elseBr)) hQP

private def matchProofTerm (fuel : Nat) (ctx : ElabCtx) (loc : Loc)
    (targetPred : Val) (proofTerm : Term) (predVal : Val) :
    Except FunError (Option Term) :=
  match fuel with
  | 0 => .ok none
  | fuel + 1 => do
    let ok <- ctx.convVal loc .boolTy targetPred predVal
    if ok then
      .ok (some proofTerm)
    else
      match predVal with
      | .neu (.boolRec { env := _, body := .boolTy } s thenCl
          { env := _, body := .boolLit false }) => do
        let cP <- ctx.quoteVal loc ctx.lvl (.neu s)
        let qCheckVal <- ctx.applyCl loc thenCl (.neu (.var ctx.lvl))
        let cQCheck <- ctx.quoteVal loc (ctx.lvl + 1) qCheckVal
        if termHasFreeVar 0 cQCheck then
          .ok none
        else
          let qVal <- ctx.applyCl loc thenCl .trueIntro
          let cQ <- ctx.quoteVal loc ctx.lvl qVal
          match <- matchProofTerm fuel ctx loc targetPred
              (mkAndFst cP cQ proofTerm) (.neu s) with
          | some t => .ok (some t)
          | none =>
            matchProofTerm fuel ctx loc targetPred
              (mkAndSnd cP cQ proofTerm) qVal
      | _ => .ok none
termination_by fuel

private def findProofAux (ctx : ElabCtx) (loc : Loc) (targetPred : Val)
    (locals : List LocalBinding) (ix : Nat) : Except FunError Term :=
  match locals with
  | [] =>
    let msg := s!"cannot prove contract `{ctx.formatVal targetPred}`"
    .error (FunError.elabError loc msg)
  | b :: rest =>
    match b.ty with
    | .isTrue predVal => do
      match <- matchProofTerm 8 ctx loc targetPred (.var ix) predVal with
      | some t => .ok t
      | none => findProofAux ctx loc targetPred rest (ix + 1)
    | .sigma .many .zero _ sndCl => do
      let fstV <-
        match fstVal .many .zero b.val with
        | .ok v => .ok v
        | .error e => .error (FunError.elabError loc (toString e))
      let sndTy <- ctx.applyCl loc sndCl fstV
      match sndTy with
      | .isTrue predVal => do
        match <- matchProofTerm 8 ctx loc targetPred
            (.snd .many .zero (.var ix)) predVal with
        | some t => .ok t
        | none => findProofAux ctx loc targetPred rest (ix + 1)
      | _ => findProofAux ctx loc targetPred rest (ix + 1)
    | _ => findProofAux ctx loc targetPred rest (ix + 1)

private def findProofFuel (fuel : Nat) (ctx : ElabCtx) (loc : Loc)
    (targetPred : Val) : Except FunError Term :=
  match targetPred with
  | .boolLit true => .ok .trueIntro
  | _ =>
    match findProofAux ctx loc targetPred ctx.locals 0 with
    | .ok p => .ok p
    | .error err =>
      match fuel with
      | 0 => .error err
      | fuel + 1 =>
        match targetPred with
        | .neu (.boolRec { env := _, body := .boolTy } s thenCl
            { env := _, body := .boolLit false }) => do
          let qCheckVal <- ctx.applyCl loc thenCl (.neu (.var ctx.lvl))
          let cQCheck <- ctx.quoteVal loc (ctx.lvl + 1) qCheckVal
          if termHasFreeVar 0 cQCheck then
            .error err
          else do
            let cP <- ctx.quoteVal loc ctx.lvl (.neu s)
            let qVal <- ctx.applyCl loc thenCl .trueIntro
            let cQ <- ctx.quoteVal loc ctx.lvl qVal
            let hP <- findProofFuel fuel ctx loc (.neu s)
            let hQ <- findProofFuel fuel ctx loc qVal
            .ok (mkAndIntro cP cQ hP hQ)
        | _ => .error err
termination_by fuel

private def findProof (ctx : ElabCtx) (loc : Loc) (targetPred : Val) :
    Except FunError Term :=
  findProofFuel 8 ctx loc targetPred

private def coerceToExpected (ctx : ElabCtx) (loc : Loc) (term : Term)
    (actualTy expectedTy : Val) : Except FunError Term := do
  let u := universeForType expectedTy
  let ok <- ctx.convVal loc u expectedTy actualTy
  if ok then
    .ok term
  else
    match _hA : actualTy, _hE : expectedTy with
    | .neverTy, _ =>
      let msg := "cannot coerce `never` to capability type"
      rejectCapType loc msg expectedTy
      let motive <- ctx.quoteVal loc (ctx.lvl + 1) expectedTy
      .ok (.neverRec motive term)
    | .sigma .many .zero _ _, .sigma .many .zero _ _ =>
      let msg :=
        s!"type mismatch: expected `{ctx.formatVal expectedTy}`, " ++
        s!"got `{ctx.formatVal actualTy}`"
      .error (FunError.elabError loc msg)
    | .sigma .many .zero fstTy _, _ =>
      coerceToExpected ctx loc (.fst .many .zero term) fstTy expectedTy
    | _, .sigma .many .zero fstTy sndCl => do
      let cVal <- coerceToExpected ctx loc term actualTy fstTy
      let vVal <- ctx.evalTerm loc cVal
      let sndTy <- ctx.applyCl loc sndCl vVal
      match sndTy with
      | .isTrue targetPred => do
        let proof <- findProof ctx loc targetPred
        .ok (.pair .many .zero cVal proof)
      | _ =>
        let msg :=
          s!"type mismatch: expected `{ctx.formatVal expectedTy}`, " ++
          s!"got `{ctx.formatVal actualTy}`"
        .error (FunError.elabError loc msg)
    | _, _ =>
      let msg :=
        s!"type mismatch: expected `{ctx.formatVal expectedTy}`, " ++
        s!"got `{ctx.formatVal actualTy}`"
      .error (FunError.elabError loc msg)
termination_by sizeOf actualTy + sizeOf expectedTy
decreasing_by
  all_goals
    (try subst _hA)
    (try subst _hE)
    simp_wf
    omega

private def packRefinement (ctx : ElabCtx) (loc : Loc) (cVal : Term)
    (sndCl : Closure) : Except FunError Term := do
  let vVal <- ctx.evalTerm loc cVal
  let sndTy <- ctx.applyCl loc sndCl vVal
  match sndTy with
  | .isTrue targetPred => do
    let proof <- findProof ctx loc targetPred
    .ok (.pair .many .zero cVal proof)
  | _ =>
    .error (FunError.elabError loc "internal malformed refinement type")

private def checkIsTrap (ctx : ElabCtx) (loc : Loc) (t : Term)
    (errMsg : String) : Except FunError Unit := do
  let tyVal <- ctx.evalTerm loc t
  let isTrap <- ctx.convVal loc .cap tyVal trapTyVal
  if !isTrap then
    .error (FunError.elabError loc errMsg)

private def elabDivRemAt (ctx : ElabCtx) (loc : Loc) (op : CoreDivOp)
    (ty : IntType) (cl cr : Term) : Except FunError Term := do
  let lVal <- ctx.evalTerm loc cl
  let rVal <- ctx.evalTerm loc cr
  let nzProof <- findProof ctx loc (neZeroVal ty rVal)
  let noOvProof <-
    if !ty.signed then
      .ok .trueIntro
    else
      let target := divNoOvVal ty lVal rVal
      match findProof ctx loc target with
      | .ok p => .ok p
      | .error err =>
        let capMask := ctx.locals.map (fun b => b.isCap)
        let opWord := match op with
          | .div => "division"
          | .rem => "remainder"
        match target with
        | .boolLit false =>
          let msg := s!"signed {opWord} overflow for `{ty.name}`"
          .error (FunError.elabError loc msg)
        | .neu (.boolRec _ _ _ _) =>
          if isNoCapTerm ctx.prog capMask cl &&
              isNoCapTerm ctx.prog capMask cr then
            let lNeMinTerm := Term.primBin .ne ty cl
              (.intLit (IntVal.minVal ty))
            let rNeNegOneTerm := Term.primBin .ne ty cr
              (.intLit (IntVal.negOne ty))
            let lNeMinVal := neIntVal ty lVal (IntVal.minVal ty)
            let rNeNegOneVal := neIntVal ty rVal (IntVal.negOne ty)
            match findProof ctx loc rNeNegOneVal with
            | .ok p =>
              .ok (mkOrIntroR lNeMinTerm rNeNegOneTerm p)
            | .error _ =>
              match findProof ctx loc lNeMinVal with
              | .ok p =>
                .ok (mkOrIntroL lNeMinTerm rNeNegOneTerm p)
              | .error _ =>
                let commOrTerm :=
                  Term.boolRec .boolTy rNeNegOneTerm (.boolLit true)
                    (shiftTerm 1 0 lNeMinTerm)
                let commOrVal <- ctx.evalTerm loc commOrTerm
                match findProof ctx loc commOrVal with
                | .ok p =>
                  .ok (mkOrComm rNeNegOneTerm lNeMinTerm p)
                | .error _ =>
                  let lPred := ctx.formatVal lNeMinVal
                  let rPred := ctx.formatVal rNeNegOneVal
                  let msg :=
                    s!"cannot prove signed {opWord} no-overflow contract: " ++
                    s!"need `{lPred}` or `{rPred}`"
                  .error (FunError.elabError loc msg)
          else
            let msg :=
              s!"cannot prove signed {opWord} no-overflow contract for " ++
              s!"`{ty.name}`"
            .error (FunError.elabError loc msg)
        | _ => .error err
  .ok (.divUnchecked op ty cl cr nzProof noOvProof)

private inductive ArithOp where
  | add
  | sub
  | mul
  deriving BEq, DecidableEq

private def ArithOp.toCore : ArithOp -> CoreBinOp
  | .add => .wrappingAdd
  | .sub => .wrappingSub
  | .mul => .wrappingMul

private def ArithOp.word : ArithOp -> String
  | .add => "addition"
  | .sub => "subtraction"
  | .mul => "multiplication"

private def isIntLitVal (ty : IntType) : Val -> Option IntVal
  | .intLit v => if v.ty == ty then some v else none
  | _ => none

private def isLitZero (ty : IntType) (v : Val) : Bool :=
  match isIntLitVal ty v with
  | some a => a.isZero
  | none => false

private def isLitZeroOrOne (ty : IntType) (v : Val) : Bool :=
  match isIntLitVal ty v with
  | some a => a.isZero || a == IntVal.one ty
  | none => false

private def isArithOverflow (op : ArithOp) (a b : IntVal) : Bool :=
  match op with
  | .add => IntVal.isAddOverflow a b
  | .sub => IntVal.isSubOverflow a b
  | .mul => IntVal.isMulOverflow a b

private def isTrivialArith (op : ArithOp) (ty : IntType)
    (lVal rVal : Val) : Bool :=
  match op with
  | .add => isLitZero ty lVal || isLitZero ty rVal
  | .sub =>
    isLitZero ty rVal ||
      (!ty.signed &&
        match isIntLitVal ty lVal with
        | some a => a == IntVal.maxVal ty
        | none => false)
  | .mul => isLitZeroOrOne ty lVal || isLitZeroOrOne ty rVal

private def wrapIntUnchecked (wrapOp : CoreBinOp) (ty : IntType)
    (predTerm proof cl cr : Term) : Term :=
  let body := Term.primBin wrapOp ty (shiftTerm 1 0 cl) (shiftTerm 1 0 cr)
  .letIn .zero (.isTrue predTerm) proof body

private def tryProveArithPred (ctx : ElabCtx) (loc : Loc)
    (wrapOp : CoreBinOp) (ty : IntType) (cl cr predTerm : Term) :
    Except FunError Term := do
  let predVal <- ctx.evalTerm loc predTerm
  let proof <- findProof ctx loc predVal
  .ok (wrapIntUnchecked wrapOp ty predTerm proof cl cr)

private def arithConstPred (op : ArithOp) (ty : IntType) (x : Term)
    (c : IntVal) : Term :=
  let leT := fun a b => Term.primBin .le ty a b
  let neT := fun a b => Term.primBin .ne ty a b
  let maxV := IntVal.maxVal ty
  let minV := IntVal.minVal ty
  match op with
  | .add =>
    if !ty.signed || c.toInt > 0 then
      let b := (IntVal.wrappingSub? maxV c).getD (IntVal.zero ty)
      leT x (.intLit b)
    else
      let b := (IntVal.wrappingSub? minV c).getD (IntVal.zero ty)
      leT (.intLit b) x
  | .sub =>
    if !ty.signed then
      leT (.intLit c) x
    else if c.toInt > 0 then
      let b := (IntVal.wrappingAdd? minV c).getD (IntVal.zero ty)
      leT (.intLit b) x
    else
      let b := (IntVal.wrappingAdd? maxV c).getD (IntVal.zero ty)
      leT x (.intLit b)
  | .mul =>
    if !ty.signed then
      let b := (IntVal.div? maxV c).getD (IntVal.zero ty)
      leT x (.intLit b)
    else if c.isNegOne then
      neT x (.intLit minV)
    else if c.toInt >= 2 then
      let lo := (IntVal.div? minV c).getD (IntVal.zero ty)
      let hi := (IntVal.div? maxV c).getD (IntVal.zero ty)
      .boolRec .boolTy (leT (.intLit lo) x)
        (shiftTerm 1 0 (leT x (.intLit hi))) (.boolLit false)
    else
      let lo := (IntVal.div? maxV c).getD (IntVal.zero ty)
      let hi := (IntVal.div? minV c).getD (IntVal.zero ty)
      .boolRec .boolTy (leT (.intLit lo) x)
        (shiftTerm 1 0 (leT x (.intLit hi))) (.boolLit false)

private def arithGeneralPred (op : ArithOp) (ty : IntType)
    (a b : Term) : Term :=
  let leT := fun x y => Term.primBin .le ty x y
  let eqT := fun x y => Term.primBin .eq ty x y
  let neT := fun x y => Term.primBin .ne ty x y
  let wAdd := fun x y => Term.primBin .wrappingAdd ty x y
  let wSub := fun x y => Term.primBin .wrappingSub ty x y
  let wMul := fun x y => Term.primBin .wrappingMul ty x y
  let maxLit := Term.intLit (IntVal.maxVal ty)
  let minLit := Term.intLit (IntVal.minVal ty)
  let zeroLit := Term.intLit (IntVal.zero ty)
  let negOneLit := Term.intLit (IntVal.negOne ty)
  match op with
  | .add =>
    if !ty.signed then
      leT a (wSub maxLit b)
    else
      let a1 := shiftTerm 1 0 a
      let b1 := shiftTerm 1 0 b
      .boolRec .boolTy (leT zeroLit b)
        (leT a1 (wSub maxLit b1)) (leT (wSub minLit b1) a1)
  | .sub =>
    if !ty.signed then
      leT b a
    else
      let a1 := shiftTerm 1 0 a
      let b1 := shiftTerm 1 0 b
      .boolRec .boolTy (leT zeroLit b)
        (leT (wAdd minLit b1) a1) (leT a1 (wAdd maxLit b1))
  | .mul =>
    if !ty.signed then
      let a1 := shiftTerm 1 0 a
      let b1 := shiftTerm 1 0 b
      let divMax := Term.divUnchecked .div ty maxLit b1 (.var 0) .trueIntro
      .boolRec .boolTy (eqT b zeroLit) (.boolLit true) (leT a1 divMax)
    else
      let a2 := shiftTerm 2 0 a
      let b2 := shiftTerm 2 0 b
      let prod2 := wMul a2 b2
      let noOv := mkOrIntroR (neT prod2 minLit) (neT b2 negOneLit) (.var 0)
      let divProd := Term.divUnchecked .div ty prod2 b2 (.var 1) noOv
      let inner :=
        .boolRec .boolTy (eqT (shiftTerm 1 0 b) negOneLit)
          (neT a2 minLit) (eqT divProd a2)
      .boolRec .boolTy (eqT b zeroLit) (.boolLit true) inner

private def elabCheckedArithAt (ctx : ElabCtx) (loc : Loc) (op : ArithOp)
    (ty : IntType) (cl cr : Term) : Except FunError Term := do
  let lVal <- ctx.evalTerm loc cl
  let rVal <- ctx.evalTerm loc cr
  let wrapOp := op.toCore
  match isIntLitVal ty lVal, isIntLitVal ty rVal with
  | some a, some b =>
    if isArithOverflow op a b then
      let msg := s!"integer {op.word} overflow for `{ty.name}`"
      .error (FunError.elabError loc msg)
    else
      .ok (.primBin wrapOp ty cl cr)
  | _, _ =>
    if isTrivialArith op ty lVal rVal then
      .ok (.primBin wrapOp ty cl cr)
    else
      let capMask := ctx.locals.map (fun b => b.isCap)
      if !isNoCapTerm ctx.prog capMask cl ||
          !isNoCapTerm ctx.prog capMask cr then
        let msg :=
          "cannot prove overflow contract for capability expression; " ++
          "bind it with `let` first"
        .error (FunError.elabError loc msg)
      else
        match isIntLitVal ty rVal with
        | some c =>
          let pred := arithConstPred op ty cl c
          tryProveArithPred ctx loc wrapOp ty cl cr pred
        | none =>
          match isIntLitVal ty lVal with
          | some c =>
            if op != .sub then
              let pred := arithConstPred op ty cr c
              tryProveArithPred ctx loc wrapOp ty cl cr pred
            else if ty.signed && c.isZero then
              let pred := Term.primBin .ne ty cr (.intLit (IntVal.minVal ty))
              tryProveArithPred ctx loc wrapOp ty cl cr pred
            else
              let pred := arithGeneralPred op ty cl cr
              tryProveArithPred ctx loc wrapOp ty cl cr pred
          | none =>
            let pred := arithGeneralPred op ty cl cr
            match tryProveArithPred ctx loc wrapOp ty cl cr pred with
            | .ok t => .ok t
            | .error err =>
              if op != .sub then
                let commPred := arithGeneralPred op ty cr cl
                match tryProveArithPred ctx loc wrapOp ty cl cr commPred with
                | .ok t => .ok t
                | .error _ => .error err
              else
                .error err

private def isCheckedBinOp : BinOp -> Bool
  | .add | .sub | .mul | .div | .rem => true
  | _ => false

private def elabCheckedBinAt (ctx : ElabCtx) (loc : Loc) (op : BinOp)
    (ty : IntType) (cl cr : Term) : Except FunError Term :=
  match op with
  | .add => elabCheckedArithAt ctx loc .add ty cl cr
  | .sub => elabCheckedArithAt ctx loc .sub ty cl cr
  | .mul => elabCheckedArithAt ctx loc .mul ty cl cr
  | .div => elabDivRemAt ctx loc .div ty cl cr
  | .rem => elabDivRemAt ctx loc .rem ty cl cr
  | _ => .error (FunError.elabError loc "internal non-arithmetic binop")

private structure IntPairRes where
  ty : IntType
  cl : Term
  cr : Term

private def bareIntLitErr (loc : Loc) : FunError :=
  FunError.elabError loc
    "cannot infer integer type for literal; add a type annotation"

mutual
  private def infer (ctx : ElabCtx) (expr : SExpr) :
      Except FunError InferRes :=
    match expr with
    | .num loc _ =>
      .error (bareIntLitErr loc)
    | .boolLit _ b =>
      .ok { term := .boolLit b, ty := .boolTy }
    | .unitLit _ =>
      .ok { term := .unitLit, ty := .unitTy }
    | .seq loc first rest =>
      elabSeq ctx loc first rest none
    | .methodCall loc target method args =>
      if ctx.inType then
        let msg :=
          s!"cannot call method `{method}` in type or `comptime` position"
        .error (FunError.elabError loc msg)
      else do
        let resTarget <- infer ctx target
        let isTrap <- ctx.convVal target.loc .cap resTarget.ty trapTyVal
        if !isTrap then
          let msg :=
            s!"method `{method}` is only supported on `Trap`, " ++
            s!"got `{ctx.formatVal resTarget.ty}`"
          .error (FunError.elabError target.loc msg)
        else
          match method with
          | "abort" =>
            if !args.isEmpty then
              let msg :=
                s!"method `abort` expects 0 argument(s), got {args.length}"
              .error (FunError.elabError loc msg)
            else
              .ok {
                term := .trapAbort .contractViolation resTarget.term
                ty := .neverTy
              }
          | "assert" =>
            match args with
            | [cond] => do
              let cCond <- check ctx cond .boolTy
              let capMask := ctx.locals.map (fun b => b.isCap)
              if !isNoCapTerm ctx.prog capMask cCond then
                let msg := "assertion condition cannot use capabilities"
                .error (FunError.elabError cond.loc msg)
              else do
                let condVal <- ctx.evalTerm cond.loc cCond
                let sndCl : Closure := {
                  env := [condVal]
                  body := .isTrue (.var 1)
                }
                let retVal : Val := .sigma .many .zero .unitTy sndCl
                let motive <- ctx.quoteVal loc (ctx.lvl + 1) retVal
                let thenTerm : Term := .pair .many .zero .unitLit (.var 0)
                let elseCtx := pushBoolPath ctx cCond condVal true
                let cTrapElse <- check elseCtx target trapTyVal
                let neverMotive <-
                  elseCtx.quoteVal loc (elseCtx.lvl + 1) retVal
                let abortTerm :=
                  Term.trapAbort .contractViolation cTrapElse
                let elseTerm : Term := .neverRec neverMotive abortTerm
                .ok {
                  term := .boolRec motive cCond thenTerm elseTerm
                  ty := retVal
                }
            | _ =>
              let msg :=
                s!"method `assert` expects 1 argument(s), got {args.length}"
              .error (FunError.elabError loc msg)
          | _ =>
            let msg := s!"unknown method `{method}` on `Trap`"
            .error (FunError.elabError loc msg)
    | .proj loc target idx => do
      let res <- infer ctx target
      if idx != 0 then
        let msg := s!"invalid projection `.{idx}`; only `.0` is supported"
        .error (FunError.elabError loc msg)
      else
        match res.ty with
        | .sigma .many .zero fstTy _ =>
          .ok { term := .fst .many .zero res.term, ty := fstTy }
        | _ =>
          let msg :=
            s!"cannot project `.0` from non-refined type " ++
            s!"`{ctx.formatVal res.ty}`"
          .error (FunError.elabError loc msg)
    | .var loc name =>
      lookupVarType ctx loc name
    | .not _ e => do
      let ce <- check ctx e .boolTy
      .ok {
        term := .boolRec .boolTy ce (.boolLit false) (.boolLit true)
        ty := .boolTy
      }
    | .bin loc op l r =>
      match op with
      | .add | .sub | .mul | .div | .rem => do
        let pair <- elabIntPair ctx loc l r
        let term <- elabCheckedBinAt ctx loc op pair.ty pair.cl pair.cr
        .ok { term, ty := .intTy pair.ty }
      | .eq => do
        let pair <- elabIntPair ctx loc l r
        .ok { term := .primBin .eq pair.ty pair.cl pair.cr, ty := .boolTy }
      | .ne => do
        let pair <- elabIntPair ctx loc l r
        .ok { term := .primBin .ne pair.ty pair.cl pair.cr, ty := .boolTy }
      | .lt => do
        let pair <- elabIntPair ctx loc l r
        .ok { term := .primBin .lt pair.ty pair.cl pair.cr, ty := .boolTy }
      | .le => do
        let pair <- elabIntPair ctx loc l r
        .ok { term := .primBin .le pair.ty pair.cl pair.cr, ty := .boolTy }
      | .gt | .ge => do
        let pair <- elabIntPair ctx loc l r
        let coreOp := if op == .gt then CoreBinOp.lt else CoreBinOp.le
        let crShifted := shiftTerm 1 0 pair.cr
        let body := Term.primBin coreOp pair.ty crShifted (.var 0)
        let term := .letIn .many (.intTy pair.ty) pair.cl body
        .ok { term, ty := .boolTy }
      | .and => do
        let cl <- check ctx l .boolTy
        let condVal <- ctx.evalTerm l.loc cl
        let thenCtx := pushBoolPath ctx cl condVal false
        let cr <- check thenCtx r .boolTy
        .ok { term := .boolRec .boolTy cl cr (.boolLit false), ty := .boolTy }
      | .or => do
        let cl <- check ctx l .boolTy
        let condVal <- ctx.evalTerm l.loc cl
        let elseCtx := pushBoolPath ctx cl condVal true
        let cr <- check elseCtx r .boolTy
        .ok { term := .boolRec .boolTy cl (.boolLit true) cr, ty := .boolTy }
    | .ifExpr loc cond thenBranch elseBranch => do
      let cCond <- check ctx cond .boolTy
      let condVal <- ctx.evalTerm cond.loc cCond
      let thenCtx := pushBoolPath ctx cCond condVal false
      let thenRes <- infer thenCtx thenBranch
      rejectCapIfType loc thenRes.ty
      let elseCtx := pushBoolPath ctx cCond condVal true
      match thenRes.ty with
      | .neverTy => do
        let elseRes <- infer elseCtx elseBranch
        rejectCapIfType loc elseRes.ty
        match elseRes.ty with
        | .neverTy =>
          let motive <- ctx.quoteVal loc (ctx.lvl + 1) .neverTy
          .ok {
            term := .boolRec motive cCond thenRes.term elseRes.term
            ty := .neverTy
          }
        | _ =>
          let motive <- ctx.quoteVal loc (ctx.lvl + 1) elseRes.ty
          if termHasFreeVar 0 motive then
            let msg := "if branch type depends on local branch premise"
            .error (FunError.elabError loc msg)
          else do
            let thenMotive <- thenCtx.quoteVal loc (thenCtx.lvl + 1) elseRes.ty
            let cThen := Term.neverRec thenMotive thenRes.term
            .ok {
              term := .boolRec motive cCond cThen elseRes.term
              ty := elseRes.ty
            }
      | _ => do
        let motive <- ctx.quoteVal loc (ctx.lvl + 1) thenRes.ty
        if termHasFreeVar 0 motive then
          let msg := "if branch type depends on local branch premise"
          .error (FunError.elabError loc msg)
        else do
          let cElse <- check elseCtx elseBranch thenRes.ty
          .ok {
            term := .boolRec motive cCond thenRes.term cElse
            ty := thenRes.ty
          }
    | .letIn _ name ty val body => do
      let hdr <- elabLetHeader ctx name ty val
      let bodyRes <- infer hdr.ctx body
      .ok {
        term := .letIn .many hdr.tyTerm hdr.valTerm bodyRes.term
        ty := bodyRes.ty
      }
    | .call loc name args =>
      match preludeBinOp name with
      | some binOp =>
        match args with
        | [a0, a1] => do
          let pair <- elabIntPair ctx loc a0 a1
          .ok {
            term := .primBin binOp pair.ty pair.cl pair.cr
            ty := .intTy pair.ty
          }
        | _ =>
          let msg :=
            s!"function `{name}` expects 2 argument(s), got {args.length}"
          .error (FunError.elabError loc msg)
      | none =>
        match ctx.lookupFuncMeta name with
        | none =>
          let msg := s!"unknown or forward-referenced function `{name}`"
          .error (FunError.elabError loc msg)
        | some fnMeta => do
          if ctx.inType && fnMeta.hasCap then
            let msg :=
              s!"cannot call capability function `{name}` " ++
              "in type or `comptime` position"
            .error (FunError.elabError loc msg)
          else
            let expectedArgs := fnMeta.explicitArgCount
            if args.length != expectedArgs then
              let msg :=
                s!"function `{name}` expects {expectedArgs} " ++
                s!"argument(s), got {args.length}"
              .error (FunError.elabError loc msg)
            else
              match ctx.prog.defs[fnMeta.id]? with
              | none =>
                .error (FunError.elabError loc "internal missing function def")
              | some fnDef => do
                let argsRes <-
                  checkUserCallArgs ctx loc name args fnMeta.paramKinds
                    fnDef.params [] []
                let retVal <- ctx.evalInEnv loc argsRes.env fnDef.retTy
                let term := appSpine (.defRef fnMeta.id) argsRes.args
                .ok { term, ty := retVal }
  termination_by (sizeOf expr, (0 : Nat))

  private def elabSeq (ctx : ElabCtx) (loc : Loc) (first rest : SExpr)
      (expected? : Option Val) : Except FunError InferRes := do
    have _hFirst : 0 < sizeOf first := by cases first <;> simp <;> omega
    have _hRest : 0 < sizeOf rest := by cases rest <;> simp <;> omega
    let firstRes <- infer ctx first
    let finishRest := fun (restCtx : ElabCtx) => do
      match expected? with
      | none => do
        let r <- infer restCtx rest
        let msg := "capability type cannot be returned from sequence"
        rejectCapType rest.loc msg r.ty
        .ok r
      | some expected => do
        let msg := "capability type cannot be returned from sequence"
        rejectCapType rest.loc msg expected
        let t <- check restCtx rest expected
        .ok { term := t, ty := expected }
    match firstRes.ty with
    | .unitTy => do
      let restRes <- finishRest ctx
      let motive <- ctx.quoteVal loc (ctx.lvl + 1) restRes.ty
      .ok {
        term := .unitRec motive firstRes.term restRes.term
        ty := restRes.ty
      }
    | .neverTy => do
      let restRes <- finishRest ctx
      let motive <- ctx.quoteVal loc (ctx.lvl + 1) restRes.ty
      .ok {
        term := .neverRec motive firstRes.term
        ty := restRes.ty
      }
    | .sigma .many .zero .unitTy sndCl => do
      let firstVal <- ctx.evalTerm first.loc firstRes.term
      let pairTyTerm <- ctx.quoteVal first.loc ctx.lvl firstRes.ty
      let ctx1 := ctx.pushLocal "" .many firstRes.ty firstVal false
      let fstV <-
        match fstVal .many .zero firstVal with
        | .ok v => .ok v
        | .error e => .error (FunError.elabError first.loc (toString e))
      let sndTy <- ctx1.applyCl first.loc sndCl fstV
      let proofTyTerm <- ctx1.quoteVal first.loc ctx1.lvl sndTy
      let proofVal <-
        match sndVal .many .zero firstVal with
        | .ok v => .ok v
        | .error e => .error (FunError.elabError first.loc (toString e))
      let ctx2 := ctx1.pushLocal "" .zero sndTy proofVal false
      let restRes <- finishRest ctx2
      let motive <- ctx2.quoteVal loc (ctx2.lvl + 1) restRes.ty
      let unitRecTerm :=
        Term.unitRec motive (.fst .many .zero (.var 1)) restRes.term
      let innerLet :=
        Term.letIn .zero proofTyTerm (.snd .many .zero (.var 0)) unitRecTerm
      let outerLet := Term.letIn .many pairTyTerm firstRes.term innerLet
      .ok { term := outerLet, ty := restRes.ty }
    | _ =>
      let msg :=
        s!"expected `unit`, `(unit, where ...)`, or `never` before `;`, " ++
        s!"got `{ctx.formatVal firstRes.ty}`"
      .error (FunError.elabError first.loc msg)
  termination_by (sizeOf first + sizeOf rest, (0 : Nat))

  private def elabTypeExpr (ctx : ElabCtx) (tyExpr : SType) :
      Except FunError InferRes :=
    match tyExpr with
    | .expr e => infer { ctx with inType := true } e
    | .refine _ binder base pred => do
      let baseRes <- elabTypeExpr ctx base
      let isSpace0 <- ctx.convVal base.loc (.space 1) baseRes.ty (.space 0)
      if !isSpace0 then
        let isCap <- ctx.convVal base.loc (.space 1) baseRes.ty .cap
        if isCap then
          let msg := "refinement base type cannot be a capability type"
          .error (FunError.elabError base.loc msg)
        else
          let msg :=
            s!"expected type in `Type`, got value of type " ++
            s!"`{ctx.formatVal baseRes.ty}`"
          .error (FunError.elabError base.loc msg)
      else do
        let baseVal <- ctx.evalTerm base.loc baseRes.term
        let pureCtx := { ctx with inType := true }
        let predCtx :=
          pureCtx.pushParam (binder.getD "") .many baseVal false
        let predTerm <- check predCtx pred .boolTy
        let capMask := predCtx.locals.map (fun b => b.isCap)
        if !isNoCapTerm ctx.prog capMask predTerm then
          let msg := "refinement predicate cannot use capabilities"
          .error (FunError.elabError pred.loc msg)
        else
          .ok {
            term := .sigma .many .zero baseRes.term (.isTrue predTerm)
            ty := .space 0
          }
  termination_by (sizeOf tyExpr, (0 : Nat))

  private def elabValueType (ctx : ElabCtx) (tyExpr : SType) (what : String) :
      Except FunError ValueTypeRes := do
    let res <- elabTypeExpr ctx tyExpr
    let isSpace0 <- ctx.convVal tyExpr.loc (.space 1) res.ty (.space 0)
    if isSpace0 then do
      let tyVal <- ctx.evalTerm tyExpr.loc res.term
      .ok { term := res.term, ty := tyVal, isCap := false }
    else do
      let isCap <- ctx.convVal tyExpr.loc (.space 1) res.ty .cap
      if isCap then do
        let msg := "only `Trap` capability type is supported"
        checkIsTrap ctx tyExpr.loc res.term msg
        .ok { term := trapTyTerm, ty := trapTyVal, isCap := true }
      else
        let msg :=
          s!"invalid {what}; expected type in `Type` or " ++
          s!"`Trap`, got `{ctx.formatVal res.ty}`"
        .error (FunError.elabError tyExpr.loc msg)
  termination_by (sizeOf tyExpr, (1 : Nat))

  private def elabLetHeader (ctx : ElabCtx) (name : String)
      (ty : SType) (val : SExpr) : Except FunError LetHeaderRes := do
    have _hTy : 0 < sizeOf ty := by cases ty <;> simp <;> omega
    have _hVal : 0 < sizeOf val := by cases val <;> simp <;> omega
    let letTy <- elabValueType ctx ty "`let` type annotation"
    let cVal <- check ctx val letTy.ty
    let valSem <- ctx.evalTerm val.loc cVal
    let ctx' := ctx.pushLocal name .many letTy.ty valSem letTy.isCap
    .ok { ctx := ctx', tyTerm := letTy.term, valTerm := cVal }
  termination_by (sizeOf ty + sizeOf val, (0 : Nat))

  private def elabIntPair (ctx : ElabCtx) (loc : Loc) (l r : SExpr) :
      Except FunError IntPairRes :=
    if isBareIntLit l && isBareIntLit r then
      .error (bareIntLitErr loc)
    else if isBareIntLit l then do
      let resR <- infer ctx r
      let (cr, tyR) := unwrapRefinement resR.term resR.ty
      match tyR with
      | .intTy ty =>
        let cl <- check ctx l (.intTy ty)
        .ok { ty, cl, cr }
      | .neverTy => .error (bareIntLitErr loc)
      | _ =>
        let msg := s!"expected integer type, got `{ctx.formatVal tyR}`"
        .error (FunError.elabError r.loc msg)
    else do
      let resL <- infer ctx l
      let (cl0, tyL) := unwrapRefinement resL.term resL.ty
      match tyL with
      | .intTy ty =>
        let cr <- check ctx r (.intTy ty)
        .ok { ty, cl := cl0, cr }
      | .neverTy =>
        if isBareIntLit r then
          .error (bareIntLitErr loc)
        else do
          let resR <- infer ctx r
          let (cr, tyR) := unwrapRefinement resR.term resR.ty
          match tyR with
          | .intTy ty =>
            let cl <- coerceToExpected ctx l.loc resL.term .neverTy (.intTy ty)
            .ok { ty, cl, cr }
          | .neverTy =>
            let msg :=
              "cannot infer integer type for expression; add a type annotation"
            .error (FunError.elabError loc msg)
          | _ =>
            let msg := s!"expected integer type, got `{ctx.formatVal tyR}`"
            .error (FunError.elabError r.loc msg)
      | _ =>
        let msg := s!"expected integer type, got `{ctx.formatVal tyL}`"
        .error (FunError.elabError l.loc msg)
  termination_by (sizeOf l + sizeOf r, (0 : Nat))
  decreasing_by
    all_goals
      have _hl : 0 < sizeOf l := by cases l <;> simp <;> omega
      have _hr : 0 < sizeOf r := by cases r <;> simp <;> omega
      first
        | exact Prod.Lex.left _ _ (by omega)
        | exact Prod.Lex.right _ (by omega)

  private def check (ctx : ElabCtx) (expr : SExpr) (expected : Val) :
      Except FunError Term :=
    match _hExpr : expr with
    | .seq loc first rest => do
      let res <- elabSeq ctx loc first rest (some expected)
      .ok res.term
    | .letIn _ name ty val body => do
      let hdr <- elabLetHeader ctx name ty val
      let cBody <- check hdr.ctx body expected
      .ok (.letIn .many hdr.tyTerm hdr.valTerm cBody)
    | .ifExpr loc cond thenBranch elseBranch => do
      rejectCapIfType loc expected
      let cCond <- check ctx cond .boolTy
      let condVal <- ctx.evalTerm cond.loc cCond
      let thenCtx := pushBoolPath ctx cCond condVal false
      let cThen <- check thenCtx thenBranch expected
      let elseCtx := pushBoolPath ctx cCond condVal true
      let cElse <- check elseCtx elseBranch expected
      let motive <- ctx.quoteVal loc (ctx.lvl + 1) expected
      .ok (.boolRec motive cCond cThen cElse)
    | .num loc n =>
      match _hExp : expected with
      | .intTy ty =>
        match IntVal.ofInt? ty n with
        | some v => .ok (.intLit v)
        | none =>
          let msg := s!"integer literal {n} out of range for {ty.name}"
          .error (FunError.elabError loc msg)
      | .sigma .many .zero fstTy sndCl => do
        let cVal <- check ctx (.num loc n) fstTy
        packRefinement ctx loc cVal sndCl
      | _ =>
        let msg :=
          s!"type mismatch: expected `{ctx.formatVal expected}`, " ++
          "got integer literal"
        .error (FunError.elabError loc msg)
    | .bin loc op l r =>
      if isCheckedBinOp op then
        match _hExp : expected with
        | .intTy ty => do
          let cl <- check ctx l (.intTy ty)
          let cr <- check ctx r (.intTy ty)
          elabCheckedBinAt ctx loc op ty cl cr
        | .sigma .many .zero fstTy sndCl => do
          let cVal <- check ctx (.bin loc op l r) fstTy
          packRefinement ctx loc cVal sndCl
        | _ => do
          let res <- infer ctx (.bin loc op l r)
          coerceToExpected ctx loc res.term res.ty expected
      else do
        let res <- infer ctx (.bin loc op l r)
        coerceToExpected ctx loc res.term res.ty expected
    | .call loc name args =>
      match preludeBinOp name with
      | some binOp =>
        match _hExp : expected with
        | .intTy ty =>
          match _hArgs : args with
          | [a0, a1] => do
            let r0 <- check ctx a0 (.intTy ty)
            let r1 <- check ctx a1 (.intTy ty)
            .ok (.primBin binOp ty r0 r1)
          | _ =>
            let msg :=
              s!"function `{name}` expects 2 argument(s), got {args.length}"
            .error (FunError.elabError loc msg)
        | .sigma .many .zero fstTy sndCl => do
          let cVal <- check ctx (.call loc name args) fstTy
          packRefinement ctx loc cVal sndCl
        | _ => do
          let res <- infer ctx (.call loc name args)
          coerceToExpected ctx loc res.term res.ty expected
      | none => do
        let res <- infer ctx (.call loc name args)
        coerceToExpected ctx loc res.term res.ty expected
    | e => do
      let res <- infer ctx e
      coerceToExpected ctx e.loc res.term res.ty expected
  termination_by (sizeOf expr, 1 + sizeOf expected)
  decreasing_by
    all_goals
      (try subst _hExpr)
      (try subst _hExp)
      (try subst _hArgs)
      simp_wf
      first
        | exact Prod.Lex.left _ _ (by omega)
        | exact Prod.Lex.right _ (by omega)

  private def checkUserCallArgs (ctx : ElabCtx) (loc : Loc) (fnName : String)
      (posArgs : List SExpr) (paramKinds : List ElabParamKind)
      (params : List CParam) (callEnv : List Val) (accArgs : List Term) :
      Except FunError CallArgsRes :=
    match paramKinds, params with
    | [], [] =>
      match posArgs with
      | [] => .ok { args := accArgs.reverse, env := callEnv }
      | expr :: _ =>
        let msg := s!"too many arguments for `{fnName}`"
        .error (FunError.elabError expr.loc msg)
    | .contract :: kRest, p :: pRest => do
      let expectedParamTy <- ctx.evalInEnv loc callEnv p.ty
      match expectedParamTy with
      | .isTrue targetPred => do
        let proof <- findProof ctx loc targetPred
        let proofVal <- ctx.evalTerm loc proof
        checkUserCallArgs ctx loc fnName posArgs kRest pRest
          (proofVal :: callEnv) (proof :: accArgs)
      | _ =>
        .error (FunError.elabError loc "internal malformed contract parameter")
    | _ :: kRest, p :: pRest =>
      match posArgs with
      | [] =>
        .error (FunError.elabError loc s!"missing arguments for `{fnName}`")
      | expr :: rest => do
        let expectedParamTy <- ctx.evalInEnv expr.loc callEnv p.ty
        let argCtx :=
          if p.mult == .zero then { ctx with inType := true } else ctx
        let cArg <- check argCtx expr expectedParamTy
        let vArg <- ctx.evalTerm expr.loc cArg
        checkUserCallArgs ctx loc fnName rest kRest pRest (vArg :: callEnv)
          (cArg :: accArgs)
    | _, _ =>
      .error (FunError.elabError loc "internal parameter metadata mismatch")
  termination_by (sizeOf posArgs, params.length)
end

private def evalTypeInCtx (ctx : ElabCtx) (tyExpr : SType)
    (checkUniv : Val -> Except FunError Unit) :
    Except FunError PureTypeRes := do
  let res <- elabTypeExpr ctx tyExpr
  checkUniv res.ty
  let tyVal <- ctx.evalTerm tyExpr.loc res.term
  .ok { term := res.term, val := tyVal }

private def elabPureType (ctx : ElabCtx) (tyExpr : SType) :
    Except FunError PureTypeRes :=
  evalTypeInCtx ctx tyExpr fun u => do
    let isSpace0 <- ctx.convVal tyExpr.loc (.space 1) u (.space 0)
    if !isSpace0 then
      let msg :=
        s!"expected type in `Type`, got value of type `{ctx.formatVal u}`"
      .error (FunError.elabError tyExpr.loc msg)

private def elabComptimeParamType (ctx : ElabCtx) (tyExpr : SType) :
    Except FunError PureTypeRes :=
  evalTypeInCtx ctx tyExpr fun u => do
    let isCap <- ctx.convVal tyExpr.loc (.space 1) u .cap
    if isCap then
      let msg := "`comptime` parameter cannot have capability type"
      .error (FunError.elabError tyExpr.loc msg)
    else do
      let isSpace0 <- ctx.convVal tyExpr.loc (.space 1) u (.space 0)
      let isSpace1 <- ctx.convVal tyExpr.loc (.space 2) u (.space 1)
      if !isSpace0 && !isSpace1 then
        let msg :=
          s!"invalid `comptime` parameter type of type `{ctx.formatVal u}`"
        .error (FunError.elabError tyExpr.loc msg)

private structure CheckedParams where
  ctx            : ElabCtx
  cParams        : Array CParam
  paramKinds     : Array ElabParamKind
  comptimeCount  : Nat
  pureValueCount : Nat
  contractCount  : Nat
  hasCap         : Bool

private def checkParamsLoop (params : List SParam) (minRank : Nat)
    (seen : List String) (acc : CheckedParams) :
    Except FunError CheckedParams :=
  match params with
  | [] => .ok acc
  | p :: rest => do
    let rank := paramRank p
    match p with
    | .typed loc isComptime name ty =>
      if rank < minRank then
        let msg :=
          s!"parameter `{name}` is out of order; " ++
          "expected `comptime` -> value -> `where`"
        .error (FunError.elabError loc msg)
      else if seen.contains name then
        .error (FunError.elabError loc s!"duplicate parameter name `{name}`")
      else if isComptime then do
        let tyRes <- elabComptimeParamType acc.ctx ty
        let ctx' := acc.ctx.pushParam name .zero tyRes.val false
        let acc' : CheckedParams := {
          ctx := ctx'
          cParams := acc.cParams.push { mult := .zero, ty := tyRes.term }
          paramKinds := acc.paramKinds.push .comptime
          comptimeCount := acc.comptimeCount + 1
          pureValueCount := acc.pureValueCount
          contractCount := acc.contractCount
          hasCap := acc.hasCap
        }
        checkParamsLoop rest rank (name :: seen) acc'
      else do
        let tyRes <- elabValueType acc.ctx ty "parameter type"
        let ctx' := acc.ctx.pushParam name .many tyRes.ty tyRes.isCap
        let acc' : CheckedParams := {
          ctx := ctx'
          cParams := acc.cParams.push { mult := .many, ty := tyRes.term }
          paramKinds := acc.paramKinds.push .value
          comptimeCount := acc.comptimeCount
          pureValueCount :=
            if tyRes.isCap then acc.pureValueCount else acc.pureValueCount + 1
          contractCount := acc.contractCount
          hasCap := acc.hasCap || tyRes.isCap
        }
        checkParamsLoop rest rank (name :: seen) acc'
    | .contract loc pred =>
      if rank < minRank then
        let msg :=
          "contract `where` is out of order; " ++
          "expected `comptime` -> value -> `where`"
        .error (FunError.elabError loc msg)
      else do
        let pureCtx := { acc.ctx with inType := true }
        let predTerm <- check pureCtx pred .boolTy
        let capMask := acc.ctx.locals.map (fun b => b.isCap)
        if !isNoCapTerm acc.ctx.prog capMask predTerm then
          let msg := "contract predicate cannot use capabilities"
          .error (FunError.elabError pred.loc msg)
        else do
          let predVal <- acc.ctx.evalTerm pred.loc predTerm
          let ctx' := acc.ctx.pushParam "" .zero (.isTrue predVal) false
          let cParam : CParam := { mult := .zero, ty := .isTrue predTerm }
          let acc' : CheckedParams := {
            ctx := ctx'
            cParams := acc.cParams.push cParam
            paramKinds := acc.paramKinds.push .contract
            comptimeCount := acc.comptimeCount
            pureValueCount := acc.pureValueCount
            contractCount := acc.contractCount + 1
            hasCap := acc.hasCap
          }
          checkParamsLoop rest rank seen acc'

private def checkParams (baseCtx : ElabCtx) (params : List SParam) :
    Except FunError CheckedParams :=
  let cleanCtx := { baseCtx with locals := [], lvl := 0, inType := false }
  checkParamsLoop params 0 [] {
    ctx := cleanCtx
    cParams := #[]
    paramKinds := #[]
    comptimeCount := 0
    pureValueCount := 0
    contractCount := 0
    hasCap := false
  }

private def checkMainRetType (ctx : ElabCtx) (tyExpr : SType) :
    Except FunError PureTypeRes :=
  let errMsg := "main return type must be an integer type"
  match elabPureType ctx tyExpr with
  | .error _ =>
    .error (FunError.elabError tyExpr.loc errMsg)
  | .ok tyRes =>
    match tyRes.val with
    | .intTy _ => .ok tyRes
    | _ => .error (FunError.elabError tyExpr.loc errMsg)

private def checkFuncHeader (fn : SFunc) (seenNames : List String) :
    Except FunError Unit :=
  if seenNames.contains fn.name then
    .error (FunError.elabError fn.loc s!"duplicate function name `{fn.name}`")
  else if isPreludeFunc fn.name then
    let msg := s!"cannot redefine built-in function `{fn.name}`"
    .error (FunError.elabError fn.loc msg)
  else
    .ok ()

private def checkMainParams (loc : Loc) (checked : CheckedParams) :
    Except FunError Unit :=
  if checked.pureValueCount != 0 then
    let msg := "`main` must take zero pure value parameters"
    .error (FunError.elabError loc msg)
  else if checked.comptimeCount != 0 then
    .error (FunError.elabError loc
      "`main` must take zero `comptime` parameters")
  else if checked.contractCount != 0 then
    .error (FunError.elabError loc
      "`main` cannot have `where` contracts")
  else
    .ok ()

private def elabFuncAttrs (attrs : List SAttr) : Except FunError Bool :=
  attrs.foldlM (init := false) fun unfold a =>
    if a.name == "unfold" then
      if a.args.isSome then
        .error (FunError.elabError a.loc
          "attribute `unfold` takes no arguments")
      else if unfold then
        .error (FunError.elabError a.loc "duplicate attribute `unfold`")
      else
        .ok true
    else
      .error (FunError.elabError a.loc s!"unknown attribute `{a.name}`")

private def checkUnfoldConstraint (loc : Loc) (unfold : Bool)
    (checked : CheckedParams) : Except FunError Unit :=
  if unfold && checked.hasCap then
    .error (FunError.elabError loc
      "`#[unfold]` cannot be used on a function requiring `Trap`")
  else
    .ok ()

private structure ElabFuncRes where
  cDef     : CDef
  funcMeta : FuncMeta

private def elabSingleFunc (ctx : ElabCtx) (idx : Nat) (fn : SFunc)
    (seenNames : List String) (isMain : Bool) :
    Except FunError ElabFuncRes := do
  checkFuncHeader fn seenNames
  if isMain && fn.name != "main" then
    let msg :=
      s!"last top-level function must be `main`, found `{fn.name}`"
    .error (FunError.elabError fn.loc msg)
  else if !isMain && fn.name == "main" then
    let msg := "`main` must be the last top-level function"
    .error (FunError.elabError fn.loc msg)
  else do
    let unfold <- elabFuncAttrs fn.attrs
    let checked <- checkParams ctx fn.params
    if isMain then checkMainParams fn.loc checked
    checkUnfoldConstraint fn.loc unfold checked
    let ret <-
      if isMain then checkMainRetType checked.ctx fn.retTy
      else elabPureType checked.ctx fn.retTy
    let body <- check checked.ctx fn.body ret.val
    let cDef : CDef := {
      name := fn.name
      unfold := unfold
      piKind := if checked.hasCap then .cap else .pure
      params := checked.cParams.toList
      retTy := ret.term
      body := body
    }
    let funcMeta : FuncMeta := {
      name := fn.name
      id := idx
      paramKinds := checked.paramKinds.toList
      hasCap := checked.hasCap
    }
    .ok { cDef, funcMeta }

private def elabFuncs (funcs : List SFunc) (idx : Nat) (ctx : ElabCtx)
    (seenNames : List String) : Except FunError CProgram :=
  match funcs with
  | [] =>
    let msg := "program must contain at least one function"
    .error (FunError.elabError Loc.start msg)
  | [lastFn] => do
    let res <- elabSingleFunc ctx idx lastFn seenNames true
    .ok { ctx.prog with defs := ctx.prog.defs.push res.cDef, mainId := idx }
  | fn :: rest => do
    let res <- elabSingleFunc ctx idx fn seenNames false
    let nextCtx : ElabCtx := {
      ctx with
      prog := { ctx.prog with defs := ctx.prog.defs.push res.cDef }
      funcMeta := res.funcMeta :: ctx.funcMeta
    }
    elabFuncs rest (idx + 1) nextCtx (fn.name :: seenNames)

/-- Bidirectional elaborator producing Core TT `CProgram` with dependent
    `comptime` parameters, capability isolation, and NbE conversion. -/
public def elaborateProgram (prog : SProgram) : Except FunError CProgram :=
  elabFuncs prog.funcs 0 ElabCtx.empty []

end Fun.Elab
