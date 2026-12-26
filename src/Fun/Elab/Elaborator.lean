module

public import Fun.Common.Error
public import Fun.Syntax.Surface
public import Fun.Core.Syntax
import Fun.Elab.Builtin
import Fun.Elab.Format
import Fun.Elab.Lia
import Fun.Elab.EqCongr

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
  | .contract _ _      => 1

private def foldPropAnd : List Term -> Term
  | [] => .propTrue
  | [p] => p
  | p :: ps => .propAnd p (foldPropAnd ps)

private structure InferRes where
  term : Term
  ty   : Val

private structure ValueTypeRes where
  term  : Term
  ty    : Val
  isCap : Bool

private structure LetHeaderRes where
  ctx  : ElabCtx
  wrap : Term -> Term

private structure PureTypeRes where
  term : Term
  val  : Val

private structure CallArgsRes where
  args : List Term
  env  : List Val

private structure ElabFieldInfo where
  name : Option String
  term : Term
  ty   : Val
  base : Val

private structure CheckedTupleElem where
  term     : Term
  ty       : Val
  val      : Val
  baseTy   : Val
  tyIsBase : Bool

private def hasMoreWhere : List STupleItem -> Bool
  | [] => false
  | .whereClause _ _ :: _ => true
  | _ :: rest => hasMoreWhere rest

private def isCheckedBinOp : BinOp -> Bool
  | .add | .sub | .mul | .div | .rem => true
  | _ => false

private def isCheckingExpr : SExpr -> Bool
  | .num _ _ | .tupleLit _ _ | .ifExpr _ _ _ _ | .seq _ _ _
  | .letIn _ _ _ _ _ => true
  | .bin _ op _ _ => isCheckedBinOp op
  | .call _ name _ => (preludeBinOp name).isSome
  | _ => false

private def foldPropAndIntro : List Term -> Term
  | [] => .trueIntro
  | [p] => p
  | p :: ps => .propAndIntro p (foldPropAndIntro ps)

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
      match ctx.lookupFuncMeta name with
      | some m =>
        if m.isType then
          if !ctx.inType then
            let msg := s!"cannot use type `{name}` as a runtime value"
            .error (FunError.elabError loc msg)
          else if !m.paramKinds.isEmpty then
            let msg := s!"type `{name}` requires arguments"
            .error (FunError.elabError loc msg)
          else
            .ok { term := .defRef m.id, ty := .space 0 }
        else
          .error (FunError.elabError loc s!"undefined variable `{name}`")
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

private def isBareIntLit : SExpr -> Bool
  | .num _ _ => true
  | _ => false

private def unrefineTerm : Term -> Term
  | .refineMk v _ => unrefineTerm v
  | .letIn m ty val body => .letIn m ty val (unrefineTerm body)
  | t => .unrefine t

private def stripRefineMk : Term -> Term
  | .refineMk v _ => stripRefineMk v
  | .letIn m ty val body => .letIn m ty val (stripRefineMk body)
  | t => t

private def unwrapRefinement (term : Term) (ty : Val) : Prod Term Val :=
  match ty with
  | .refineTy innerTy _ =>
    match baseOfVal ty with
    | .ok baseTy => (unrefineTerm term, baseTy)
    | .error _ => unwrapRefinement (unrefineTerm term) innerTy
  | _ => (term, ty)

private def pushBoolPath (ctx : ElabCtx) (cCond : Term) (condVal : Val)
    (negate : Bool) : ElabCtx :=
  let capMask := ctx.locals.map (fun b => b.isCap)
  let premise := boolPathPremise ctx.prog capMask cCond condVal negate
  ctx.pushParam "" .zero premise false

private def falseElimProp (targetProp hFalse : Term) : Term :=
  Term.neverRec (shiftTerm 1 0 targetProp) (.falseElim hFalse)

-- From `hP : isTrue cP`, prove `isTrue (if cP then true else cQ)`.
private def mkOrIntroL (cP cQ hP : Term) : Term :=
  let orTerm := Term.boolRec .boolTy (.var 1) (.boolLit true) (shiftTerm 3 0 cQ)
  let motive := Term.pi .pure .zero (.isTrue (.var 0)) (.isTrue orTerm)
  let thenBr := Term.lam .trueIntro
  let elseBr := Term.lam (falseElimProp (.isTrue (shiftTerm 2 0 cQ)) (.var 0))
  Term.app (.boolRec motive cP thenBr elseBr) hP

-- From `hQ : isTrue cQ`, prove `isTrue (if cP then true else cQ)`.
private def mkOrIntroR (cP cQ hQ : Term) : Term :=
  let orTerm := Term.boolRec .boolTy (.var 0) (.boolLit true) (shiftTerm 2 0 cQ)
  let motive := Term.isTrue orTerm
  let thenBr := Term.trueIntro
  let elseBr := shiftTerm 1 0 hQ
  Term.boolRec motive cP thenBr elseBr

-- From `hQP : isTrue (if cQ then true else cP)`, prove
-- `isTrue (if cP then true else cQ)`.
private def mkOrComm (cQ cP hQP : Term) : Term :=
  let domOr := Term.boolRec .boolTy (.var 0) (.boolLit true) (shiftTerm 2 0 cP)
  let codOr :=
    Term.boolRec .boolTy (shiftTerm 2 0 cP) (.boolLit true) (.var 2)
  let motive := Term.pi .pure .zero (.isTrue domOr) (.isTrue codOr)
  let thenBr :=
    Term.lam (mkOrIntroR (shiftTerm 2 0 cP) (.boolLit true) .trueIntro)
  let elseBr :=
    Term.lam (mkOrIntroL (shiftTerm 2 0 cP) (.boolLit false) (.var 0))
  Term.app (.boolRec motive cQ thenBr elseBr) hQP

private def localPropHyp (ctx : ElabCtx) (loc : Loc) (b : LocalBinding)
    (ix : Nat) : Except FunError (Option (Prod Term Val)) := do
  match b.ty with
  | .isTrue _ | .propAnd _ _ => .ok (some (.var ix, b.ty))
  | .propTrue => .ok none
  | _ =>
    if b.isCap then
      .ok none
    else
      match b.ty with
      | .refineTy _ _ | .tupleTy false _ _ =>
        match predOfVal defaultFuel ctx.prog b.ty (unrefineVal b.val) with
        | .ok .propTrue => .ok none
        | .ok p => .ok (some (.proofOf (.var ix), p))
        | .error e => .error (FunError.elabError loc (toString e))
      | .neu _ =>
        match valSortIsSpace0 defaultFuel ctx.prog ctx.tyEnv b.ty with
        | .ok true =>
          match predOfVal defaultFuel ctx.prog b.ty (unrefineVal b.val) with
          | .ok .propTrue => .ok none
          | .ok p => .ok (some (.proofOf (.var ix), p))
          | .error e => .error (FunError.elabError loc (toString e))
        | _ => .ok none
      | _ => .ok none

private def trySingleLocalProof (ctx : ElabCtx) (loc : Loc)
    (targetProp : Val) (targetTerm : Term) (locals : List LocalBinding)
    (ix : Nat) : Except FunError (Option Term) := do
  match locals with
  | [] => .ok none
  | b :: rest =>
    match <- localPropHyp ctx loc b ix with
    | none => trySingleLocalProof ctx loc targetProp targetTerm rest (ix + 1)
    | some (pTerm, srcProp) =>
      let eqOk <- ctx.convVal loc .prop targetProp srcProp
      if eqOk then .ok (some pTerm)
      else
        match clauseSubset defaultFuel ctx.prog ctx.tyEnv srcProp
            targetProp with
        | .ok true => .ok (some (.propWeaken pTerm targetTerm))
        | .ok false =>
          trySingleLocalProof ctx loc targetProp targetTerm rest (ix + 1)
        | .error e => .error (FunError.elabError loc (toString e))

mutual
  private def termHasDivOrSelf (checkDiv : Bool) (selfId? : Option Nat) :
      Term -> Bool
    | .divUnchecked _ _ _ _ _ _ => checkDiv
    | .defRef id => selfId? == some id
    | .isTrue c | .unrefine c | .proofOf c | .baseOf c | .lower c
    | .lift c | .liftTy _ c | .falseElim c | .lam c | .tupleProj _ _ c =>
      termHasDivOrSelf checkDiv selfId? c
    | .primBin _ _ l r | .propAnd l r | .propAndIntro l r | .propWeaken l r
    | .liaProof _ l r _ | .predOf l r | .app l r | .refineTy l r
    | .refineMk l r | .ann l r | .neverRec l r | .pi _ _ l r =>
      termHasDivOrSelf checkDiv selfId? l || termHasDivOrSelf checkDiv selfId? r
    | .unitRec m s b | .letIn _ m s b =>
      termHasDivOrSelf checkDiv selfId? m ||
        termHasDivOrSelf checkDiv selfId? s ||
        termHasDivOrSelf checkDiv selfId? b
    | .intEqSubst _ motive lhs rhs eqProof body =>
      termHasDivOrSelf checkDiv selfId? motive ||
        termHasDivOrSelf checkDiv selfId? lhs ||
        termHasDivOrSelf checkDiv selfId? rhs ||
        termHasDivOrSelf checkDiv selfId? eqProof ||
        termHasDivOrSelf checkDiv selfId? body
    | .boolRec m s t e =>
      termHasDivOrSelf checkDiv selfId? m ||
        termHasDivOrSelf checkDiv selfId? s ||
        termHasDivOrSelf checkDiv selfId? t ||
        termHasDivOrSelf checkDiv selfId? e
    | .tupleTy fs | .tupleLit fs => termListHasDivOrSelf checkDiv selfId? fs
    | .recCall id args p =>
      selfId? == some id || termListHasDivOrSelf checkDiv selfId? args ||
        termHasDivOrSelf checkDiv selfId? p
    | _ => false

  private def termListHasDivOrSelf (checkDiv : Bool) (selfId? : Option Nat) :
      List Term -> Bool
    | [] => false
    | t :: rest =>
      termHasDivOrSelf checkDiv selfId? t ||
        termListHasDivOrSelf checkDiv selfId? rest
end

mutual
  private def valHasDivOrSelf (checkDiv : Bool) (selfId? : Option Nat)
      (fuel : Nat) (v : Val) : Bool :=
    match fuel with
    | 0 => false
    | f + 1 =>
      match v with
      | .isTrue c | .lift c | .liftTy _ c =>
        valHasDivOrSelf checkDiv selfId? f c
      | .propAnd l { env := rEnv, body := rBody }
      | .refineTy l { env := rEnv, body := rBody } =>
        valHasDivOrSelf checkDiv selfId? f l ||
          termHasDivOrSelf checkDiv selfId? rBody ||
          valListHasDivOrSelf checkDiv selfId? f rEnv
      | .refineMk v' _ => valHasDivOrSelf checkDiv selfId? f v'
      | .tupleLit es => valListHasDivOrSelf checkDiv selfId? f es
      | .neu n => neuHasDivOrSelf checkDiv selfId? f n
      | _ => false
  termination_by (fuel, (0 : Nat), (0 : Nat))

  private def valListHasDivOrSelf (checkDiv : Bool) (selfId? : Option Nat)
      (fuel : Nat) (vs : List Val) : Bool :=
    match vs with
    | [] => false
    | v :: rest =>
      valHasDivOrSelf checkDiv selfId? fuel v ||
        valListHasDivOrSelf checkDiv selfId? fuel rest
  termination_by (fuel, (1 : Nat), vs.length)

  private def neuHasDivOrSelf (checkDiv : Bool) (selfId? : Option Nat)
      (fuel : Nat) (n : Neutral) : Bool :=
    match fuel with
    | 0 => false
    | f + 1 =>
      match n with
      | .divUnchecked _ _ _ _ _ _ => checkDiv
      | .defRef id => selfId? == some id
      | .primBin _ _ l r =>
        valHasDivOrSelf checkDiv selfId? f l ||
          valHasDivOrSelf checkDiv selfId? f r
      | .unitRec { env := mEnv, body := mBody } s b =>
        neuHasDivOrSelf checkDiv selfId? f s ||
          termHasDivOrSelf checkDiv selfId? mBody ||
          valListHasDivOrSelf checkDiv selfId? f mEnv ||
          valHasDivOrSelf checkDiv selfId? f b
      | .neverRec { env := mEnv, body := mBody } s =>
        neuHasDivOrSelf checkDiv selfId? f s ||
          termHasDivOrSelf checkDiv selfId? mBody ||
          valListHasDivOrSelf checkDiv selfId? f mEnv
      | .falseElim p => valHasDivOrSelf checkDiv selfId? f p
      | .boolRec { env := mEnv, body := mBody } s
          { env := tEnv, body := tBody } { env := eEnv, body := eBody } =>
        neuHasDivOrSelf checkDiv selfId? f s ||
          termHasDivOrSelf checkDiv selfId? mBody ||
          valListHasDivOrSelf checkDiv selfId? f mEnv ||
          termHasDivOrSelf checkDiv selfId? tBody ||
          termHasDivOrSelf checkDiv selfId? eBody ||
          valListHasDivOrSelf checkDiv selfId? f tEnv ||
          valListHasDivOrSelf checkDiv selfId? f eEnv
      | .app fn a =>
        neuHasDivOrSelf checkDiv selfId? f fn ||
          valHasDivOrSelf checkDiv selfId? f a
      | .tupleProj _ _ t | .unrefine t | .proofOf t | .baseOf t | .lower t =>
        neuHasDivOrSelf checkDiv selfId? f t
      | .predOf ty v =>
        neuHasDivOrSelf checkDiv selfId? f ty ||
          valHasDivOrSelf checkDiv selfId? f v
      | _ => false
  termination_by (fuel, (0 : Nat), (0 : Nat))
end

private def collectLocalProps (ctx : ElabCtx) (loc : Loc)
    (skipDiv skipSelf : Bool) (locals : List LocalBinding) (ix : Nat) :
    Except FunError (List (Prod Term Val)) := do
  let selfId? :=
    if skipSelf then ctx.selfRec.map (fun info => info.defId) else none
  match locals with
  | [] => .ok []
  | b :: rest =>
    let tail <- collectLocalProps ctx loc skipDiv skipSelf rest (ix + 1)
    match <- localPropHyp ctx loc b ix with
    | none => .ok tail
    | some hyp =>
      if (skipDiv || selfId?.isSome) &&
          valHasDivOrSelf skipDiv selfId? 32 hyp.2 then
        .ok tail
      else
        .ok (hyp :: tail)

private def quoteFixedPropRaw (ctx : ElabCtx) (loc : Loc) (v : Val) :
    Except FunError Term := do
  let t <- ctx.quoteVal loc ctx.lvl v
  .ok (fixQuotedTerm ctx.prog ctx.checkBound ctx.selfRec
    (elabCtxToCheckCtx ctx) t)

private def defaultProofDepth : Nat := 8

private def tryLiaProof (ctx : ElabCtx) (loc : Loc)
    (combOpt : Option (Prod Term Val)) (targetProp : Val)
    (targetTerm : Term) : Except FunError (Option Term) := do
  match targetProp with
  | .isTrue _ =>
    let (proofArg, hypVal) := match combOpt with
      | some pair => pair
      | none => (.trueIntro, .isTrue (.boolLit true))
    match synthesizeLiaCert defaultFuel ctx.prog ctx.tyEnv hypVal
        targetProp with
    | .ok (some (ty, cert)) =>
      .ok (some (.liaProof ty proofArg targetTerm cert))
    | .ok none => .ok none
    | .error e => .error (FunError.elabError loc (toString e))
  | _ => .ok none

private def collectAppSpine (t : Term) (acc : List Term) :
    Prod Term (List Term) :=
  match t with
  | .app f a => collectAppSpine f (a :: acc)
  | .ann f _ => collectAppSpine f acc
  | _ => (t, acc)

private structure ProofSearchCfg where
  skipDiv     : Bool := false
  skipSelf    : Bool := false
  repairDiv   : Bool := true
  skipEqCongr : Bool := false

private def provePropWithFallback (ctx : ElabCtx) (loc : Loc) (targetProp : Val)
    (proveFn : ElabCtx -> Loc -> Val -> Option Term)
    (repairLt : ElabCtx -> Loc -> Term -> Term) : Option Term :=
  match targetProp with
  | .propTrue | .isTrue (.boolLit true) => some .trueIntro
  | _ =>
    match proveFn ctx loc targetProp with
    | some p => some p
    | none =>
      match quoteFixedPropRaw ctx loc targetProp with
      | .error _ => none
      | .ok rawLt =>
        let ltTerm := fixQuotedTerm ctx.prog ctx.checkBound ctx.selfRec
          (elabCtxToCheckCtx ctx) (repairLt ctx loc rawLt)
        match clauseSubset defaultFuel ctx.prog ctx.tyEnv .propTrue
            targetProp with
        | .ok true => some (.propWeaken .trueIntro ltTerm)
        | _ =>
          match trySingleLocalProof ctx loc targetProp ltTerm
              ctx.locals 0 with
          | .ok (some p) => some p
          | _ =>
            match tryLiaProof ctx loc none targetProp ltTerm with
            | .ok (some p) => some p
            | _ => none

private def repairSelfRecArgs (ctx : ElabCtx) (loc : Loc)
    (paramKinds : List ElabParamKind) (params : List CParam)
    (args : List Term) (argEnv : List Val) (accArgs : List Term)
    (proveFn : ElabCtx -> Loc -> Val -> Option Term)
    (repairLt : ElabCtx -> Loc -> Term -> Term) :
    Option (Prod (List Term) (List Val)) :=
  match paramKinds, params, args with
  | [], [], [] => some (accArgs.reverse, argEnv)
  | .contract :: ks, p :: ps, _ :: as =>
    match ctx.evalInEnv loc argEnv p.ty with
    | .ok (.isTrue targetPred) =>
      match provePropWithFallback ctx loc (.isTrue targetPred) proveFn
          repairLt with
      | some proof =>
        match ctx.evalTerm loc proof with
        | .ok pVal =>
          repairSelfRecArgs ctx loc ks ps as (pVal :: argEnv)
            (proof :: accArgs) proveFn repairLt
        | .error _ => none
      | none => none
    | _ => none
  | _ :: ks, _ :: ps, a :: as =>
    match ctx.evalTerm loc a with
    | .ok aVal =>
      repairSelfRecArgs ctx loc ks ps as (aVal :: argEnv)
        (a :: accArgs) proveFn repairLt
    | .error _ => none
  | _, _, _ => none

private def repairSelfRecCallOpt (ctx : ElabCtx) (loc : Loc)
    (info : SelfRecInfo) (args : List Term)
    (proveFn : ElabCtx -> Loc -> Val -> Option Term)
    (repairLt : ElabCtx -> Loc -> Term -> Term) : Option Term :=
  let paramKinds := match ctx.selfRecMeta with
    | some m => m.paramKinds
    | none => info.params.map fun _ => ElabParamKind.value
  match repairSelfRecArgs ctx loc paramKinds info.params args [] [] proveFn
      repairLt with
  | none => none
  | some (repairedArgs, argEnv) =>
    match ctx.evalInEnv loc argEnv info.measureTerm with
    | .error _ => none
    | .ok nextMeasureVal =>
      let ltCond := evalPrimBin .lt info.measureTy nextMeasureVal
        info.curMeasureVal
      match provePropWithFallback ctx loc (.isTrue ltCond) proveFn
          repairLt with
      | some decProof => some (.recCall info.defId repairedArgs decProof)
      | none => none

private def repairSelfRecCall (ctx : ElabCtx) (loc : Loc) (info : SelfRecInfo)
    (args : List Term) (fallback : Term)
    (proveFn : ElabCtx -> Loc -> Val -> Option Term)
    (repairLt : ElabCtx -> Loc -> Term -> Term) : Term :=
  (repairSelfRecCallOpt ctx loc info args proveFn repairLt).getD fallback

mutual
  private def repairQuotedTerm (repairDiv : Bool) (depth : Nat)
      (ctx : ElabCtx) (loc : Loc) (t : Term) : Term :=
    match _hT : t with
    | .isTrue c => .isTrue (repairQuotedTerm repairDiv depth ctx loc c)
    | .propAnd l r =>
      let l' := repairQuotedTerm repairDiv depth ctx loc l
      let r' := match ctx.evalTerm loc l' with
        | .ok lVal =>
          repairQuotedTerm repairDiv depth
            (ctx.pushParam "" .zero lVal false) loc r
        | .error _ => r
      .propAnd l' r'
    | .primBin op ty l r =>
      .primBin op ty (repairQuotedTerm repairDiv depth ctx loc l)
        (repairQuotedTerm repairDiv depth ctx loc r)
    | .divUnchecked op ty l r nz noOv =>
      let l' := repairQuotedTerm repairDiv depth ctx loc l
      let r' := repairQuotedTerm repairDiv depth ctx loc r
      if !repairDiv then
        .divUnchecked op ty l' r' nz noOv
      else
        match depth with
        | 0 => .divUnchecked op ty l' r' nz noOv
        | depth' + 1 =>
          let subDepth := min depth' 2
          let divCfg : ProofSearchCfg :=
            { skipDiv := true, skipSelf := true, repairDiv := false }
          let nz' :=
            if nz == .trueIntro then
              match ctx.evalTerm loc r' with
              | .ok rVal =>
                let pred := neZeroVal ty rVal
                if pred matches .boolLit true then .trueIntro
                else
                  match findProofPropAux subDepth divCfg ctx loc
                      (.isTrue pred) pred with
                  | .ok p => p
                  | .error _ => nz
              | .error _ => nz
            else nz
          let noOv' :=
            if ty.signed && noOv == .trueIntro then
              match ctx.evalTerm loc l', ctx.evalTerm loc r' with
              | .ok lVal, .ok rVal =>
                let pred := divNoOvVal ty lVal rVal
                if pred matches .boolLit true then .trueIntro
                else
                  match findProofPropAux subDepth divCfg ctx loc
                      (.isTrue pred) pred with
                  | .ok p => p
                  | .error _ => noOv
              | _, _ => noOv
            else noOv
          .divUnchecked op ty l' r' nz' noOv'
    | .predOf ty val =>
      .predOf (repairQuotedTerm repairDiv depth ctx loc ty)
        (repairQuotedTerm repairDiv depth ctx loc val)
    | .boolRec m s tr er =>
      let s' := repairQuotedTerm repairDiv depth ctx loc s
      let m' := repairQuotedTerm repairDiv depth
        (ctx.pushParam "" .many .boolTy false) loc m
      let capMask := ctx.locals.map (fun b => b.isCap)
      let (tPrem, ePrem) := match ctx.evalTerm loc s' with
        | .ok sVal =>
          (boolPathPremise ctx.prog capMask s' sVal false,
            boolPathPremise ctx.prog capMask s' sVal true)
        | .error _ => (.propTrue, .propTrue)
      let tr' := repairQuotedTerm repairDiv depth
        (ctx.pushParam "" .zero tPrem false) loc tr
      let er' := repairQuotedTerm repairDiv depth
        (ctx.pushParam "" .zero ePrem false) loc er
      .boolRec m' s' tr' er'
    | .defRef id =>
      match ctx.selfRec with
      | some info =>
        if id == info.defId && info.params.isEmpty then
          let recCfg : ProofSearchCfg :=
            { skipDiv := false, skipSelf := true, repairDiv := true }
          let (proveSub, repairLt) :=
            match depth with
            | 0 => (fun _ _ _ => none, fun _ _ u => u)
            | depth' + 1 =>
              let subDepth := min depth' 2
              let pSub := fun c l tp =>
                (findProofPropAux subDepth recCfg c l tp tp).toOption
              let rLt := fun c l u => repairQuotedTerm true subDepth c l u
              (pSub, rLt)
          repairSelfRecCall ctx loc info [] (.defRef id) proveSub repairLt
        else .defRef id
      | none => .defRef id
    | .app f a =>
      let f' := repairQuotedTerm repairDiv depth ctx loc f
      let a' := repairQuotedTerm repairDiv depth ctx loc a
      let appTerm := Term.app f' a'
      match ctx.selfRec with
      | none => appTerm
      | some info =>
        let (head, args) := collectAppSpine f' [a']
        match head with
        | .defRef id =>
          if id == info.defId && args.length == info.params.length then
            let recCfg : ProofSearchCfg :=
              { skipDiv := false, skipSelf := true, repairDiv := true }
            let (proveSub, repairLt) :=
              match depth with
              | 0 => (fun _ _ _ => none, fun _ _ u => u)
              | depth' + 1 =>
                let subDepth := min depth' 2
                let pSub := fun c l tp =>
                  (findProofPropAux subDepth recCfg c l tp tp).toOption
                let rLt := fun c l u => repairQuotedTerm true subDepth c l u
                (pSub, rLt)
            repairSelfRecCall ctx loc info args appTerm proveSub repairLt
          else appTerm
        | _ => appTerm
    | .tupleProj ix ar u =>
      .tupleProj ix ar (repairQuotedTerm repairDiv depth ctx loc u)
    | .unrefine u => .unrefine (repairQuotedTerm repairDiv depth ctx loc u)
    | .proofOf u => .proofOf (repairQuotedTerm repairDiv depth ctx loc u)
    | .baseOf u => .baseOf (repairQuotedTerm repairDiv depth ctx loc u)
    | .lift u => .lift (repairQuotedTerm repairDiv depth ctx loc u)
    | .lower u => .lower (repairQuotedTerm repairDiv depth ctx loc u)
    | .liftTy k u => .liftTy k (repairQuotedTerm repairDiv depth ctx loc u)
    | .letIn m ty v b =>
      let ty' := repairQuotedTerm repairDiv depth ctx loc ty
      let v' := repairQuotedTerm repairDiv depth ctx loc v
      let b' := match ctx.evalTerm loc ty', ctx.evalTerm loc v' with
        | .ok tyVal, .ok vVal =>
          repairQuotedTerm repairDiv depth
            (ctx.pushLocal "" m tyVal vVal false) loc b
        | _, _ => b
      .letIn m ty' v' b'
    | .refineTy ty pred =>
      let ty' := repairQuotedTerm repairDiv depth ctx loc ty
      let pred' := match ctx.evalTerm loc ty' with
        | .ok tyVal =>
          repairQuotedTerm repairDiv depth
            (ctx.pushParam "" .many tyVal false) loc pred
        | .error _ => pred
      .refineTy ty' pred'
    | .tupleTy fs =>
      .tupleTy (repairQuotedTupleFields repairDiv depth ctx loc fs)
    | .tupleLit es =>
      .tupleLit (repairQuotedList repairDiv depth ctx loc es)
    | .refineMk v p =>
      .refineMk (repairQuotedTerm repairDiv depth ctx loc v) p
    | .liaProof ty p tgt c =>
      .liaProof ty (repairQuotedTerm repairDiv depth ctx loc p)
        (repairQuotedTerm repairDiv depth ctx loc tgt) c
    | .intEqSubst ty motive lhs rhs eqProof body =>
      .intEqSubst ty
        (repairQuotedTerm repairDiv depth
          (ctx.pushParam "" .many (.intTy ty) false) loc motive)
        (repairQuotedTerm repairDiv depth ctx loc lhs)
        (repairQuotedTerm repairDiv depth ctx loc rhs)
        (repairQuotedTerm repairDiv depth ctx loc eqProof)
        (repairQuotedTerm repairDiv depth ctx loc body)
    | .propWeaken p tgt =>
      .propWeaken (repairQuotedTerm repairDiv depth ctx loc p)
        (repairQuotedTerm repairDiv depth ctx loc tgt)
    | .propAndIntro l r =>
      .propAndIntro (repairQuotedTerm repairDiv depth ctx loc l)
        (repairQuotedTerm repairDiv depth ctx loc r)
    | .ann u ty =>
      .ann (repairQuotedTerm repairDiv depth ctx loc u)
        (repairQuotedTerm repairDiv depth ctx loc ty)
    | .recCall id args p =>
      .recCall id (repairQuotedList repairDiv depth ctx loc args)
        (repairQuotedTerm repairDiv depth ctx loc p)
    | u => u
  termination_by (depth, (0 : Nat), (0 : Nat), 2 * termSize t)
  decreasing_by
    all_goals
      (try subst _hT)
      simp only [termSize] at *
      decreasing_tactic

  private def repairQuotedList (repairDiv : Bool) (depth : Nat)
      (ctx : ElabCtx) (loc : Loc) (es : List Term) : List Term :=
    match _hL : es with
    | [] => []
    | e :: rest =>
      have _hPos : 0 < termSize e := termSize_pos e
      repairQuotedTerm repairDiv depth ctx loc e ::
        repairQuotedList repairDiv depth ctx loc rest
  termination_by (depth, (0 : Nat), (0 : Nat), 2 * termListSize es + 1)
  decreasing_by
    all_goals
      (try subst _hL)
      simp only [termListSize] at *
      decreasing_tactic

  private def repairQuotedTupleFields (repairDiv : Bool) (depth : Nat)
      (ctx : ElabCtx) (loc : Loc) (fs : List Term) : List Term :=
    match _hF : fs with
    | [] => []
    | f :: rest =>
      have _hPos : 0 < termSize f := termSize_pos f
      let f' := repairQuotedTerm repairDiv depth ctx loc f
      let ctx' := match ctx.evalTerm loc f' with
        | .ok fVal =>
          let baseF := match baseOfVal fVal with
            | .ok b => b
            | .error _ => fVal
          ctx.pushParam "" .many baseF false
        | .error _ => ctx.pushParam "" .many (.intTy .u64) false
      f' :: repairQuotedTupleFields repairDiv depth ctx' loc rest
  termination_by (depth, (0 : Nat), (0 : Nat), 2 * termListSize fs + 1)
  decreasing_by
    all_goals
      (try subst _hF)
      simp only [termListSize] at *
      decreasing_tactic

  private def combinePropHypsAux (depth : Nat) (ctx : ElabCtx) (loc : Loc)
      (hyps : List (Prod Term Val)) :
      Except FunError (Option (Prod Term Val)) :=
    match hyps with
    | [] => .ok none
    | [h] => .ok (some h)
    | (p, t) :: rest => do
      match <- combinePropHypsAux depth ctx loc rest with
      | none => .ok (some (p, t))
      | some (rp, rt) =>
        let combTy : Val := .propAnd t { env := [rt], body := .var 1 }
        let rawCombTy <- quoteFixedPropRaw ctx loc combTy
        let repairedCombTy := repairQuotedTerm true depth ctx loc rawCombTy
        let combTyTerm := fixQuotedTerm ctx.prog ctx.checkBound ctx.selfRec
          (elabCtxToCheckCtx ctx) repairedCombTy
        .ok (some (.ann (.propAndIntro p rp) combTyTerm, combTy))
  termination_by (depth, (1 : Nat), (0 : Nat), hyps.length)

  private def findProofPropAux (depth : Nat) (cfg : ProofSearchCfg)
      (ctx : ElabCtx) (loc : Loc) (targetProp errLabel : Val) :
      Except FunError Term := do
    let rawTargetTerm <- quoteFixedPropRaw ctx loc targetProp
    let repairedTarget :=
      repairQuotedTerm cfg.repairDiv depth ctx loc rawTargetTerm
    let targetTerm := fixQuotedTerm ctx.prog ctx.checkBound ctx.selfRec
      (elabCtxToCheckCtx ctx) repairedTarget
    let failErr := fun () =>
      let msg := s!"cannot prove contract `{ctx.formatVal errLabel}`"
      Except.error (FunError.elabError loc msg)
    match clauseSubset defaultFuel ctx.prog ctx.tyEnv .propTrue targetProp with
    | .ok true =>
      match targetProp with
      | .propTrue | .isTrue (.boolLit true) => .ok .trueIntro
      | _ => .ok (.propWeaken .trueIntro targetTerm)
    | _ =>
      match <- trySingleLocalProof ctx loc targetProp targetTerm ctx.locals 0
      with
      | some t => .ok t
      | none =>
        let hyps <-
          collectLocalProps ctx loc cfg.skipDiv cfg.skipSelf ctx.locals 0
        let combOpt <- combinePropHypsAux depth ctx loc hyps
        let tryFallback := fun () => do
          match <- tryLiaProof ctx loc combOpt targetProp targetTerm with
          | some t => .ok t
          | none =>
            match _hEq : cfg.skipEqCongr with
            | true => failErr ()
            | false =>
              have :
                  (if cfg.skipEqCongr then (0 : Nat) else (1 : Nat)) = 1 := by
                simp [_hEq]
              let repairCb : ElabCtx -> Loc -> Term -> Term :=
                repairQuotedTerm cfg.repairDiv depth
              let noEqCfg : ProofSearchCfg := { cfg with skipEqCongr := true }
              if depth <= 3 then
                match <- tryEqCongrProof ctx loc hyps combOpt targetTerm
                    repairCb
                    (fun ctx' loc' tProp eLbl =>
                      findProofPropAux depth noEqCfg ctx' loc'
                        tProp eLbl) with
                | some t => .ok t
                | none => failErr ()
              else
                match <- tryEqCongrProof ctx loc hyps combOpt targetTerm
                    repairCb
                    (fun ctx' loc' tProp eLbl =>
                      findProofPropAux 3 noEqCfg ctx' loc'
                        tProp eLbl) with
                | some t => .ok t
                | none => failErr ()
        let subsetOk <- match combOpt with
          | some (_, combTy) =>
            match clauseSubset defaultFuel ctx.prog ctx.tyEnv combTy
                targetProp with
            | .ok ok => .ok ok
            | .error e => .error (FunError.elabError loc (toString e))
          | none => .ok false
        if subsetOk then
          match combOpt with
          | some (combTerm, _) => .ok (.propWeaken combTerm targetTerm)
          | none => failErr ()
        else
          match depth with
          | 0 => tryFallback ()
          | depth' + 1 =>
            match targetProp with
            | .propAnd p qCl =>
              match findProofPropAux depth' cfg ctx loc p p with
              | .ok hL =>
                let lVal <- ctx.evalTerm loc hL
                let qTy <- match applyClosure defaultFuel ctx.prog qCl lVal with
                  | .ok v => .ok v
                  | .error e => .error (FunError.elabError loc (toString e))
                match findProofPropAux depth' cfg ctx loc qTy qTy with
                | .ok hR => .ok (.ann (.propAndIntro hL hR) targetTerm)
                | .error _ => failErr ()
              | .error _ => failErr ()
            | .isTrue (.neu (.boolRec mCl s tBr eBr)) =>
              let isBoolMotive := match mCl with
                | { env := _, body := .boolTy } => true
                | _ => false
              let isThenTrue := match tBr with
                | { env := _, body := .boolLit true } => true
                | _ => false
              let isThenFalse := match tBr with
                | { env := _, body := .boolLit false } => true
                | _ => false
              let isElseTrue := match eBr with
                | { env := _, body := .boolLit true } => true
                | _ => false
              let isElseFalse := match eBr with
                | { env := _, body := .boolLit false } => true
                | _ => false
              let isNot := isThenFalse && isElseTrue
              if isBoolMotive && !isNot then
                match targetTerm with
                | .isTrue (.boolRec _ qScrut qThen qElse) =>
                  if isThenTrue then
                    let orRes <-
                      if !termHasFreeVar 0 qElse then do
                        let cQ := substTerm 0 .trueIntro qElse
                        match findProofPropAux depth' cfg
                            ctx loc (.isTrue (.neu s)) (.neu s) with
                        | .ok hS => .ok (some (mkOrIntroL qScrut cQ hS))
                        | .error _ =>
                          let eVal <-
                            match applyClosure defaultFuel ctx.prog eBr
                                .trueIntro with
                            | .ok v => .ok v
                            | .error e =>
                              .error (FunError.elabError loc (toString e))
                          let qElseM := shiftTerm 1 1 qElse
                          let motive := Term.isTrue (Term.boolRec .boolTy
                            (.var 0) (.boolLit true) qElseM)
                          let elseCtx := pushBoolPath ctx qScrut (.neu s) true
                          match findProofPropAux depth' cfg
                              elseCtx loc (.isTrue eVal) eVal with
                          | .ok hE =>
                            .ok (some (.boolRec motive qScrut .trueIntro hE))
                          | .error _ => .ok none
                      else
                        .ok none
                    match orRes with
                    | some t => .ok t
                    | none => tryFallback ()
                  else if isElseFalse then
                    let andRes <-
                      match findProofPropAux depth' cfg
                          ctx loc (.isTrue (.neu s)) (.neu s) with
                      | .ok hS =>
                        let qThenInCtx := substTerm 0 hS qThen
                        let thenCtx := pushBoolPath ctx qScrut (.neu s) false
                        let tVal <- match applyClosure defaultFuel ctx.prog tBr
                            (.neu (.var ctx.lvl)) with
                          | .ok v => .ok v
                          | .error e =>
                            .error (FunError.elabError loc (toString e))
                        match findProofPropAux depth' cfg
                            thenCtx loc (.isTrue tVal) tVal with
                        | .ok hT =>
                          let andTerm := Term.boolRec .boolTy (.var 1)
                            (shiftTerm 3 0 qThenInCtx) (.boolLit false)
                          let motive := Term.pi .pure .zero (.isTrue (.var 0))
                            (.isTrue andTerm)
                          let thenBr := Term.lam (shiftTerm 1 0 hT)
                          let elseBr := Term.lam (falseElimProp
                            (.isTrue (.boolLit false)) (.var 0))
                          .ok (some (Term.app
                            (.boolRec motive qScrut thenBr elseBr) hS))
                        | .error _ => .ok none
                      | .error _ => .ok none
                    match andRes with
                    | some t => .ok t
                    | none => tryFallback ()
                  else
                    let ifRes <-
                      if !termHasFreeVar 0 qThen &&
                          !termHasFreeVar 0 qElse then do
                        let motive := Term.isTrue (Term.boolRec .boolTy (.var 0)
                          (shiftTerm 1 1 qThen) (shiftTerm 1 1 qElse))
                        let thenCtx := pushBoolPath ctx qScrut (.neu s) false
                        let elseCtx := pushBoolPath ctx qScrut (.neu s) true
                        let tVal <- match applyClosure defaultFuel ctx.prog tBr
                            .trueIntro with
                          | .ok v => .ok v
                          | .error e =>
                            .error (FunError.elabError loc (toString e))
                        let eVal <- match applyClosure defaultFuel ctx.prog eBr
                            .trueIntro with
                          | .ok v => .ok v
                          | .error e =>
                            .error (FunError.elabError loc (toString e))
                        match findProofPropAux depth' cfg
                            thenCtx loc (.isTrue tVal) tVal with
                        | .ok hT =>
                          match findProofPropAux depth' cfg
                              elseCtx loc (.isTrue eVal) eVal with
                          | .ok hE =>
                            .ok (some (.boolRec motive qScrut hT hE))
                          | .error _ => .ok none
                        | .error _ => .ok none
                      else
                        .ok none
                    match ifRes with
                    | some t => .ok t
                    | none => tryFallback ()
                | _ => tryFallback ()
              else
                tryFallback ()
            | _ => tryFallback ()
  termination_by (depth, (2 : Nat),
    (if cfg.skipEqCongr then (0 : Nat) else (1 : Nat)), (0 : Nat))
end

private def quoteFixedProp (ctx : ElabCtx) (loc : Loc) (v : Val) :
    Except FunError Term := do
  let t <- quoteFixedPropRaw ctx loc v
  let selfId? := ctx.selfRec.map (fun info => info.defId)
  if !termHasDivOrSelf true selfId? t then
    .ok t
  else
    let repaired := repairQuotedTerm true defaultProofDepth ctx loc t
    .ok (fixQuotedTerm ctx.prog ctx.checkBound ctx.selfRec
      (elabCtxToCheckCtx ctx) repaired)

private def quoteFixedMotive (ctx : ElabCtx) (loc : Loc) (scrutTy v : Val) :
    Except FunError Term := do
  let t <- ctx.quoteVal loc (ctx.lvl + 1) v
  let mCtx := ctx.pushParam "" .many scrutTy false
  let fixed := fixQuotedTerm mCtx.prog mCtx.checkBound mCtx.selfRec
    (elabCtxToCheckCtx mCtx) t
  let selfId? := mCtx.selfRec.map (fun info => info.defId)
  if !termHasDivOrSelf true selfId? fixed then
    .ok fixed
  else
    let repaired := repairQuotedTerm true defaultProofDepth mCtx loc fixed
    .ok (fixQuotedTerm mCtx.prog mCtx.checkBound mCtx.selfRec
      (elabCtxToCheckCtx mCtx) repaired)

private def findProofProp (ctx : ElabCtx) (loc : Loc)
    (targetProp errLabel : Val) : Except FunError Term :=
  findProofPropAux defaultProofDepth {} ctx loc targetProp errLabel

private def findProof (ctx : ElabCtx) (loc : Loc) (targetPred : Val) :
    Except FunError Term :=
  match targetPred with
  | .boolLit true => .ok .trueIntro
  | _ => findProofProp ctx loc (.isTrue targetPred) targetPred

private def packRefinement (ctx : ElabCtx) (loc : Loc) (cVal : Term)
    (expectedTy : Val) : Except FunError Term := do
  let vVal <- ctx.evalTerm loc cVal
  let predTarget <-
    match predOfVal defaultFuel ctx.prog expectedTy (unrefineVal vVal) with
    | .ok p => .ok p
    | .error e => .error (FunError.elabError loc (toString e))
  let proof <-
    match predTarget with
    | .propTrue => .ok .trueIntro
    | .isTrue targetPred => findProof ctx loc targetPred
    | _ => findProofProp ctx loc predTarget predTarget
  .ok (.refineMk (stripRefineMk cVal) proof)

private def isSimplePureLiteral : Term -> Bool
  | .intLit _ | .boolLit _ | .unitLit => true
  | _ => false

private def packSpace0Coercion (ctx : ElabCtx) (loc : Loc) (term : Term)
    (actualTy expectedTy : Val) : Except FunError Term := do
  let baseA <-
    match baseOfVal actualTy with
    | .ok b => .ok b
    | .error e => .error (FunError.elabError loc (toString e))
  let isActualBase <- ctx.convVal loc (.space 0) actualTy baseA
  let baseTerm := if isActualBase then term else unrefineTerm term
  let vVal <- ctx.evalTerm loc term
  let predTarget <-
    match predOfVal defaultFuel ctx.prog expectedTy (unrefineVal vVal) with
    | .ok p => .ok p
    | .error e => .error (FunError.elabError loc (toString e))
  let proof <-
    match predTarget with
    | .propTrue => .ok .trueIntro
    | .isTrue targetPred => findProof ctx loc targetPred
    | _ => findProofProp ctx loc predTarget predTarget
  .ok (.refineMk baseTerm proof)

private def coerceToExpected (ctx : ElabCtx) (loc : Loc) (term : Term)
    (actualTy expectedTy : Val) : Except FunError Term := do
  let u := universeForType expectedTy
  let ok <- ctx.convVal loc u expectedTy actualTy
  if ok then
    .ok term
  else
    match actualTy with
    | .neverTy =>
      let msg := "cannot coerce `never` to capability type"
      rejectCapType loc msg expectedTy
      let motive <- quoteFixedMotive ctx loc .neverTy expectedTy
      .ok (.neverRec motive term)
    | _ =>
      if isCapVal actualTy || isCapVal expectedTy then
        let msg :=
          s!"type mismatch: expected `{ctx.formatVal expectedTy}`, " ++
          s!"got `{ctx.formatVal actualTy}`"
        .error (FunError.elabError loc msg)
      else
        match baseOfVal actualTy, baseOfVal expectedTy with
        | .ok baseA, .ok baseE =>
          let baseOk <- ctx.convVal loc (.space 0) baseA baseE
          if !baseOk then
            let msg :=
              s!"type mismatch: expected `{ctx.formatVal expectedTy}`, " ++
              s!"got `{ctx.formatVal actualTy}`"
            .error (FunError.elabError loc msg)
          else
            let expIsBase <- ctx.convVal loc (.space 0) expectedTy baseE
            if expIsBase then
              let stripped := stripRefineMk term
              if stripped == term then .ok (.unrefine term)
              else
                let baseTerm <- quoteFixedProp ctx loc baseE
                .ok (.ann stripped baseTerm)
            else
              let capMask := ctx.locals.map (fun b => b.isCap)
              let noCap := isNoCapTerm ctx.prog capMask term
              let actualTrivial <-
                match predOfVal defaultFuel ctx.prog actualTy
                    (.neu (.var ctx.lvl)) with
                | .ok .propTrue => .ok true
                | _ => .ok false
              let skipLet := (term matches .var _) ||
                (noCap && isSimplePureLiteral term && actualTrivial)
              if skipLet then
                packSpace0Coercion ctx loc term actualTy expectedTy
              else
                let actualTyTerm <- quoteFixedProp ctx loc actualTy
                let valSem <-
                  if noCap then ctx.evalTerm loc term
                  else .ok (.neu (.var ctx.lvl))
                let ctx' := ctx.pushLocal "" .many actualTy valSem false
                let packed <-
                  packSpace0Coercion ctx' loc (.var 0) actualTy expectedTy
                .ok (.letIn .many actualTyTerm term packed)
        | _, _ =>
          let msg :=
            s!"type mismatch: expected `{ctx.formatVal expectedTy}`, " ++
            s!"got `{ctx.formatVal actualTy}`"
          .error (FunError.elabError loc msg)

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

private def matchProjTargetVar? : Term -> Option Nat
  | .var v             => some v
  | .unrefine (.var v) => some v
  | _                  => none

mutual
  private def rewriteProjVarList (depth projIx arity : Nat) :
      List Term -> Option (Prod Bool (List Term))
    | [] => some (false, [])
    | t :: ts => do
      have _hPos : 0 < termSize t := termSize_pos t
      let (u1, t') <- rewriteProjVar depth projIx arity t
      let (u2, ts') <- rewriteProjVarList depth projIx arity ts
      some (u1 || u2, t' :: ts')
  termination_by ts => (termListSize ts, (1 : Nat))
  decreasing_by
    all_goals
      (try dsimp [termSize, termListSize] at *)
      omega

  private def rewriteProjVarFields (depth projIx arity : Nat) :
      List Term -> Option (Prod Bool (List Term))
    | [] => some (false, [])
    | f :: fs => do
      have _hPos : 0 < termSize f := termSize_pos f
      let (u1, f') <- rewriteProjVar depth projIx arity f
      let (u2, fs') <- rewriteProjVarFields (depth + 1) projIx arity fs
      some (u1 || u2, f' :: fs')
  termination_by fs => (termListSize fs, (1 : Nat))
  decreasing_by
    all_goals
      (try dsimp [termSize, termListSize] at *)
      omega

  private def rewriteProjVar (depth projIx arity : Nat) (term : Term) :
      Option (Prod Bool Term) :=
    match _hT : term with
    | .var v =>
      if v == depth then none else some (false, .var v)
    | .tupleProj j a inner =>
      match matchProjTargetVar? inner with
      | some v =>
        if v == depth then
          if j == projIx && a == arity then some (true, .var depth) else none
        else
          some (false, .tupleProj j a inner)
      | none => do
        let (u, inner') <- rewriteProjVar depth projIx arity inner
        some (u, .tupleProj j a inner')
    | .unrefine inner =>
      if matchProjTargetVar? inner == some depth then none
      else do
        let (u, inner') <- rewriteProjVar depth projIx arity inner
        some (u, .unrefine inner')
    | .isTrue c => do
      let (u, c') <- rewriteProjVar depth projIx arity c
      some (u, .isTrue c')
    | .primBin op ty l r => do
      let (u1, l') <- rewriteProjVar depth projIx arity l
      let (u2, r') <- rewriteProjVar depth projIx arity r
      some (u1 || u2, .primBin op ty l' r')
    | .divUnchecked op ty l r nz noOv => do
      let (u1, l') <- rewriteProjVar depth projIx arity l
      let (u2, r') <- rewriteProjVar depth projIx arity r
      let (u3, nz') <- rewriteProjVar depth projIx arity nz
      let (u4, noOv') <- rewriteProjVar depth projIx arity noOv
      some (u1 || u2 || u3 || u4, .divUnchecked op ty l' r' nz' noOv')
    | .predOf ty v => do
      let (u1, ty') <- rewriteProjVar depth projIx arity ty
      let (u2, v') <- rewriteProjVar depth projIx arity v
      some (u1 || u2, .predOf ty' v')
    | .app f a => do
      let (u1, f') <- rewriteProjVar depth projIx arity f
      let (u2, a') <- rewriteProjVar depth projIx arity a
      some (u1 || u2, .app f' a')
    | .ann t ty => do
      let (u1, t') <- rewriteProjVar depth projIx arity t
      let (u2, ty') <- rewriteProjVar depth projIx arity ty
      some (u1 || u2, .ann t' ty')
    | .refineMk v p => do
      let (u1, v') <- rewriteProjVar depth projIx arity v
      let (u2, p') <- rewriteProjVar depth projIx arity p
      some (u1 || u2, .refineMk v' p')
    | .proofOf t => do
      let (u, t') <- rewriteProjVar depth projIx arity t
      some (u, .proofOf t')
    | .baseOf t => do
      let (u, t') <- rewriteProjVar depth projIx arity t
      some (u, .baseOf t')
    | .liftTy d t => do
      let (u, t') <- rewriteProjVar depth projIx arity t
      some (u, .liftTy d t')
    | .lift t => do
      let (u, t') <- rewriteProjVar depth projIx arity t
      some (u, .lift t')
    | .lower t => do
      let (u, t') <- rewriteProjVar depth projIx arity t
      some (u, .lower t')
    | .falseElim p => do
      let (u, p') <- rewriteProjVar depth projIx arity p
      some (u, .falseElim p')
    | .propAndIntro l r => do
      let (u1, l') <- rewriteProjVar depth projIx arity l
      let (u2, r') <- rewriteProjVar depth projIx arity r
      some (u1 || u2, .propAndIntro l' r')
    | .propWeaken _ tgt => do
      let (u, tgt') <- rewriteProjVar depth projIx arity tgt
      some (u, .propWeaken .trueIntro tgt')
    | .liaProof ty _ tgt c => do
      let (u, tgt') <- rewriteProjVar depth projIx arity tgt
      some (u, .liaProof ty .trueIntro tgt' c)
    | .intEqSubst ty motive lhs rhs eqProof body => do
      let (u1, motive') <- rewriteProjVar (depth + 1) projIx arity motive
      let (u2, lhs') <- rewriteProjVar depth projIx arity lhs
      let (u3, rhs') <- rewriteProjVar depth projIx arity rhs
      let (u4, eqProof') <- rewriteProjVar depth projIx arity eqProof
      let (u5, body') <- rewriteProjVar depth projIx arity body
      some (u1 || u2 || u3 || u4 || u5,
        .intEqSubst ty motive' lhs' rhs' eqProof' body')
    | .unitRec m s b => do
      let (u1, m') <- rewriteProjVar (depth + 1) projIx arity m
      let (u2, s') <- rewriteProjVar depth projIx arity s
      let (u3, b') <- rewriteProjVar depth projIx arity b
      some (u1 || u2 || u3, .unitRec m' s' b')
    | .boolRec m s t e => do
      let (u1, m') <- rewriteProjVar (depth + 1) projIx arity m
      let (u2, s') <- rewriteProjVar depth projIx arity s
      let (u3, t') <- rewriteProjVar (depth + 1) projIx arity t
      let (u4, e') <- rewriteProjVar (depth + 1) projIx arity e
      some (u1 || u2 || u3 || u4, .boolRec m' s' t' e')
    | .neverRec m s => do
      let (u1, m') <- rewriteProjVar (depth + 1) projIx arity m
      let (u2, s') <- rewriteProjVar depth projIx arity s
      some (u1 || u2, .neverRec m' s')
    | .pi k m d c => do
      let (u1, d') <- rewriteProjVar depth projIx arity d
      let (u2, c') <- rewriteProjVar (depth + 1) projIx arity c
      some (u1 || u2, .pi k m d' c')
    | .lam b => do
      let (u, b') <- rewriteProjVar (depth + 1) projIx arity b
      some (u, .lam b')
    | .letIn m ty v b => do
      let (u1, ty') <- rewriteProjVar depth projIx arity ty
      let (u2, v') <- rewriteProjVar depth projIx arity v
      let (u3, b') <- rewriteProjVar (depth + 1) projIx arity b
      some (u1 || u2 || u3, .letIn m ty' v' b')
    | .refineTy ty p => do
      let (u1, ty') <- rewriteProjVar depth projIx arity ty
      let (u2, p') <- rewriteProjVar (depth + 1) projIx arity p
      some (u1 || u2, .refineTy ty' p')
    | .propAnd l r => do
      let (u1, l') <- rewriteProjVar depth projIx arity l
      let (u2, r') <- rewriteProjVar (depth + 1) projIx arity r
      some (u1 || u2, .propAnd l' r')
    | .tupleTy fs => do
      let (u, fs') <- rewriteProjVarFields depth projIx arity fs
      some (u, .tupleTy fs')
    | .tupleLit es => do
      let (u, es') <- rewriteProjVarList depth projIx arity es
      some (u, .tupleLit es')
    | .recCall id args p => do
      let (u1, args') <- rewriteProjVarList depth projIx arity args
      let (u2, p') <- rewriteProjVar depth projIx arity p
      some (u1 || u2, .recCall id args' p')
    | t => some (false, t)
  termination_by (termSize term, (0 : Nat))
  decreasing_by
    all_goals
      (try subst _hT)
      (try dsimp [termSize, termListSize] at *)
      omega
end

mutual
  private def repairPropList (ctx : ElabCtx) (loc : Loc) (es : List Term) :
      Option (List Term) :=
    match _hL : es with
    | [] => some []
    | e :: rest => do
      have _hPos : 0 < termSize e := termSize_pos e
      let e' <- repairPropTerm ctx loc e
      let rest' <- repairPropList ctx loc rest
      some (e' :: rest')
  termination_by (termListSize es, (1 : Nat))
  decreasing_by
    all_goals
      (try subst _hL)
      (try dsimp [termListSize] at *)
      omega

  private def repairPropSelfArgs (ctx : ElabCtx) (loc : Loc)
      (paramKinds : List ElabParamKind) (es : List Term) :
      Option (List Term) :=
    match _hL : es, paramKinds with
    | [], [] => some []
    | e :: rest, .contract :: ks => do
      have _hPos : 0 < termSize e := termSize_pos e
      let rest' <- repairPropSelfArgs ctx loc ks rest
      some (.trueIntro :: rest')
    | e :: rest, _ :: ks => do
      have _hPos : 0 < termSize e := termSize_pos e
      let e' <- repairPropTerm ctx loc e
      let rest' <- repairPropSelfArgs ctx loc ks rest
      some (e' :: rest')
    | _, _ => none
  termination_by (termListSize es, (1 : Nat))
  decreasing_by
    all_goals
      (try subst _hL)
      (try dsimp [termListSize] at *)
      omega

  private def repairPropTerm (ctx : ElabCtx) (loc : Loc) (term : Term) :
      Option Term :=
    match _hT : term with
    | .isTrue c => (repairPropTerm ctx loc c).map .isTrue
    | .propAnd l r => do
      let l' <- repairPropTerm ctx loc l
      let lVal <- (ctx.evalTerm loc l').toOption
      let r' <- repairPropTerm (ctx.pushParam "" .zero lVal false) loc r
      some (.propAnd l' r')
    | .primBin op ty l r => do
      let l' <- repairPropTerm ctx loc l
      let r' <- repairPropTerm ctx loc r
      let cctx := elabCtxToCheckCtx ctx
      let lB := ensureBaseTerm ctx.prog ctx.checkBound ctx.selfRec cctx l'
        (.intTy ty)
      let rB := ensureBaseTerm ctx.prog ctx.checkBound ctx.selfRec cctx r'
        (.intTy ty)
      some (.primBin op ty lB rB)
    | .divUnchecked op ty l r _ _ => do
      let l' <- repairPropTerm ctx loc l
      let r' <- repairPropTerm ctx loc r
      let cctx := elabCtxToCheckCtx ctx
      let lB := ensureBaseTerm ctx.prog ctx.checkBound ctx.selfRec cctx l'
        (.intTy ty)
      let rB := ensureBaseTerm ctx.prog ctx.checkBound ctx.selfRec cctx r'
        (.intTy ty)
      let lVal <- (ctx.evalTerm loc lB).toOption
      let rVal <- (ctx.evalTerm loc rB).toOption
      let nzProof <- (findProof ctx loc (neZeroVal ty rVal)).toOption
      let noOvProof <-
        if !ty.signed then some .trueIntro
        else (findProof ctx loc (divNoOvVal ty lVal rVal)).toOption
      some (.divUnchecked op ty lB rB nzProof noOvProof)
    | .predOf ty val => do
      let ty' <- repairPropTerm ctx loc ty
      let val' <- repairPropTerm ctx loc val
      let cctx := elabCtxToCheckCtx ctx
      let valB :=
        match eval defaultFuel ctx.prog cctx.env ty' with
        | .ok tyVal =>
          match baseOfVal tyVal with
          | .ok bTy =>
            ensureBaseTerm ctx.prog ctx.checkBound ctx.selfRec cctx val' bTy
          | .error _ => val'
        | .error _ => val'
      some (.predOf ty' valB)
    | .falseElim _ =>
      (findProof ctx loc (.boolLit false)).toOption.map .falseElim
    | .liaProof _ _ tgt _ => do
      let tgt' <- repairPropTerm ctx loc tgt
      let tgtVal <- (ctx.evalTerm loc tgt').toOption
      (findProofProp ctx loc tgtVal tgtVal).toOption
    | .intEqSubst ty m l r _ _ => do
      let m' <- repairPropTerm (ctx.pushParam "" .many (.intTy ty) false) loc m
      let _ <- repairPropTerm ctx loc l
      let r' <- repairPropTerm ctx loc r
      let tgtTerm := substTerm 0 r' m'
      let tgtVal <- (ctx.evalTerm loc tgtTerm).toOption
      (findProofProp ctx loc tgtVal tgtVal).toOption
    | .propWeaken _ tgt => do
      let tgt' <- repairPropTerm ctx loc tgt
      let tgtVal <- (ctx.evalTerm loc tgt').toOption
      (findProofProp ctx loc tgtVal tgtVal).toOption
    | .boolRec m s t e => do
      let s' <- repairPropTerm ctx loc s
      let cctx := elabCtxToCheckCtx ctx
      let sB := ensureBaseTerm ctx.prog ctx.checkBound ctx.selfRec cctx s'
        .boolTy
      let m' <- repairPropTerm (ctx.pushParam "" .many .boolTy false) loc m
      let capMask := ctx.locals.map (fun b => b.isCap)
      let (tPremise, ePremise) :=
        match eval defaultFuel ctx.prog cctx.env sB with
        | .ok sVal =>
          (boolPathPremise ctx.prog capMask sB sVal false,
            boolPathPremise ctx.prog capMask sB sVal true)
        | .error _ => (.propTrue, .propTrue)
      let t' <- repairPropTerm (ctx.pushParam "" .zero tPremise false) loc t
      let e' <- repairPropTerm (ctx.pushParam "" .zero ePremise false) loc e
      some (.boolRec m' sB t' e')
    | .defRef id =>
      match ctx.selfRec with
      | some info =>
        if id == info.defId && info.params.isEmpty then
          repairSelfRecCallOpt ctx loc info []
            (fun c l tp => (findProofProp c l tp tp).toOption)
            (repairQuotedTerm true defaultProofDepth)
        else some (.defRef id)
      | none => some (.defRef id)
    | .app f a => do
      let f' <- repairPropTerm ctx loc f
      let cctx := elabCtxToCheckCtx ctx
      let appRes <-
        match inferTerm defaultFuel ctx.prog ctx.checkBound ctx.selfRec .erased
            false cctx f' with
        | .ok (.pi _ _ dom _) =>
          match dom with
          | .isTrue targetPred =>
            (findProof ctx loc targetPred).toOption.map (.app f')
          | _ =>
            match _hA : a with
            | .refineMk v _ => do
              let v' <- repairPropTerm ctx loc v
              let vVal <- (ctx.evalTerm loc v').toOption
              let pTarget <-
                (predOfVal defaultFuel ctx.prog dom
                  (unrefineVal vVal)).toOption
              let proof <- match pTarget with
                | .propTrue => some .trueIntro
                | .isTrue tp => (findProof ctx loc tp).toOption
                | _ => (findProofProp ctx loc pTarget pTarget).toOption
              some (.app f' (.refineMk v' proof))
            | _ => (repairPropTerm ctx loc a).map (.app f')
        | _ => (repairPropTerm ctx loc a).map (.app f')
      match ctx.selfRec with
      | none => some appRes
      | some info =>
        let (head, args) := collectAppSpine appRes []
        match head with
        | .defRef id =>
          if id == info.defId && args.length == info.params.length then
            repairSelfRecCallOpt ctx loc info args
              (fun c l tp => (findProofProp c l tp tp).toOption)
              (repairQuotedTerm true defaultProofDepth)
          else some appRes
        | _ => some appRes
    | .tupleProj ix ar t => (repairPropTerm ctx loc t).map (.tupleProj ix ar)
    | .unrefine t => (repairPropTerm ctx loc t).map .unrefine
    | .letIn m ty v b => do
      let ty' <- repairPropTerm ctx loc ty
      let v' <- repairPropTerm ctx loc v
      let tyVal <- (ctx.evalTerm loc ty').toOption
      let vVal <- (ctx.evalTerm loc v').toOption
      let b' <- repairPropTerm (ctx.pushLocal "" m tyVal vVal false) loc b
      some (.letIn m ty' v' b')
    | .recCall id args p => do
      match ctx.selfRec with
      | some info =>
        if id == info.defId then
          let paramKinds := match ctx.selfRecMeta with
            | some m => m.paramKinds
            | none => info.params.map fun _ => ElabParamKind.value
          let args' <- repairPropSelfArgs ctx loc paramKinds args
          repairSelfRecCallOpt ctx loc info args'
            (fun c l tp => (findProofProp c l tp tp).toOption)
            (repairQuotedTerm true defaultProofDepth)
        else
          let args' <- repairPropList ctx loc args
          let p' <- repairPropTerm ctx loc p
          some (.recCall id args' p')
      | none =>
        let args' <- repairPropList ctx loc args
        let p' <- repairPropTerm ctx loc p
        some (.recCall id args' p')
    | t => some t
  termination_by (termSize term, (0 : Nat))
  decreasing_by
    all_goals
      (try subst _hT)
      (try subst _hA)
      (try dsimp [termSize, termListSize] at *)
      omega
end

private def filterSingleFieldClauses (ctx : ElabCtx) (loc : Loc)
    (projIx arity : Nat) (baseFieldTy : Val) (rawClauses : List Term) :
    Except FunError (List Term) := do
  let mut clauseCtx :=
    { ctx with inType := true }.pushParam "" .many baseFieldTy false
  let mut kept : List Term := []
  for raw in rawClauses do
    match rewriteProjVar 0 projIx arity raw with
    | some (true, cRewritten) =>
      let shifted := shiftTerm kept.length 0 cRewritten
      match repairPropTerm clauseCtx loc shifted with
      | some cRepaired =>
        let cVal <- clauseCtx.evalTerm loc cRepaired
        clauseCtx := clauseCtx.pushParam "" .zero cVal false
        kept := kept ++ [cRepaired]
      | none => pure ()
    | _ => pure ()
  .ok kept

private def needsInferAnn : Term -> Bool
  | .tupleLit _ | .refineMk _ _ | .lam _ | .lift _ | .propAndIntro _ _ => true
  | .letIn _ _ _ b => needsInferAnn b
  | _ => false

private def elabTupleProj (ctx : ElabCtx) (loc : Loc) (targetTerm : Term)
    (targetTy : Val) (idx : Nat) : Except FunError InferRes := do
  match baseOfVal targetTy with
  | .ok (.tupleTy _ env fields) =>
    let arity := fields.length
    if idx >= arity then
      let msg :=
        s!"tuple index {idx} out of bounds for tuple of size {arity}"
      .error (FunError.elabError loc msg)
    else
      let predVal <-
        match predOfVal defaultFuel ctx.prog targetTy (.neu (.var ctx.lvl)) with
        | .ok p => .ok p
        | .error e => .error (FunError.elabError loc (toString e))
      let rawVals <-
        match clausesOf defaultFuel ctx.prog predVal with
        | .ok cs => .ok cs
        | .error e => .error (FunError.elabError loc (toString e))
      let lvlNext := ctx.lvl + 1
      let rawTerms <- rawVals.mapM fun cv => ctx.quoteVal loc lvlNext cv
      let targetVal <-
        if isNoCapTerm ctx.prog (ctx.locals.map (fun b => b.isCap))
            targetTerm then
          ctx.evalTerm loc targetTerm
        else
          .ok (.neu (.var ctx.lvl))
      let fieldTy <-
        match evalTupleFieldType defaultFuel ctx.prog env fields 0 idx arity
            (unrefineVal targetVal) with
        | .ok t => .ok t
        | .error e => .error (FunError.elabError loc (toString e))
      let baseFieldTy <-
        match baseOfVal fieldTy with
        | .ok b => .ok b
        | .error e => .error (FunError.elabError loc (toString e))
      let keptClauses <- filterSingleFieldClauses ctx loc idx arity baseFieldTy
        rawTerms
      if keptClauses.isEmpty then do
        let stripped := stripRefineMk targetTerm
        let projArg <-
          if needsInferAnn stripped then do
            let baseTargetTyTerm <-
              quoteFixedProp ctx loc (.tupleTy true env fields)
            .ok (.ann stripped baseTargetTyTerm)
          else
            .ok stripped
        .ok {
          term := .tupleProj idx arity projArg
          ty := baseFieldTy
        }
      else
        let predTerm := foldPropAnd keptClauses
        let baseFieldTerm <- quoteFixedProp ctx loc baseFieldTy
        let refinedTyTerm := Term.refineTy baseFieldTerm predTerm
        let refinedTyVal <- ctx.evalTerm loc refinedTyTerm
        match targetTerm with
        | .var ix =>
          let projBase := Term.tupleProj idx arity (.var ix)
          let projVal <- ctx.evalTerm loc projBase
          let targetProp <-
            match predOfVal defaultFuel ctx.prog refinedTyVal
                (unrefineVal projVal) with
            | .ok p => .ok p
            | .error e => .error (FunError.elabError loc (toString e))
          let targetPropTerm <- quoteFixedProp ctx loc targetProp
          let term := Term.refineMk projBase
            (.propWeaken (.proofOf (.var ix)) targetPropTerm)
          .ok { term, ty := refinedTyVal }
        | _ =>
          let targetTyTerm <- quoteFixedProp ctx loc targetTy
          let noCap :=
            isNoCapTerm ctx.prog (ctx.locals.map (fun b => b.isCap)) targetTerm
          let pVal <-
            if noCap then ctx.evalTerm loc targetTerm
            else .ok (.neu (.var ctx.lvl))
          let ctx1 := ctx.pushLocal "" .many targetTy pVal false
          let projBase := Term.tupleProj idx arity (.var 0)
          let projVal <- ctx1.evalTerm loc projBase
          let targetProp <-
            match predOfVal defaultFuel ctx1.prog refinedTyVal
                (unrefineVal projVal) with
            | .ok p => .ok p
            | .error e => .error (FunError.elabError loc (toString e))
          let targetPropTerm <- quoteFixedProp ctx1 loc targetProp
          let inner := Term.refineMk projBase
            (.propWeaken (.proofOf (.var 0)) targetPropTerm)
          .ok {
            term := .letIn .many targetTyTerm targetTerm inner
            ty := refinedTyVal
          }
  | _ =>
    if idx != 0 then
      let msg := s!"invalid projection `.{idx}`; only `.0` is supported"
      .error (FunError.elabError loc msg)
    else
      match targetTy with
      | .refineTy _ _ =>
        match baseOfVal targetTy with
        | .ok baseTy =>
          .ok { term := unrefineTerm targetTerm, ty := baseTy }
        | .error e => .error (FunError.elabError loc (toString e))
      | _ =>
        let msg :=
          s!"cannot project `.0` from non-refined type " ++
          s!"`{ctx.formatVal targetTy}`"
        .error (FunError.elabError loc msg)

private def checkDupPatNamesAux (seen : List String) :
    SPat -> Except FunError (List String)
  | .var loc name =>
    if seen.contains name then
      .error (FunError.elabError loc
        s!"duplicate variable name `{name}` in pattern")
    else
      .ok (name :: seen)
  | .tuple _ elems =>
    elems.foldlM checkDupPatNamesAux seen

private def checkDupPatNames (pat : SPat) : Except FunError Unit := do
  let _ <- checkDupPatNamesAux [] pat
  .ok ()

mutual
  private def bindPat (ctx : ElabCtx) (pat : SPat)
      (valTerm valTyTerm : Term) (valTy : Val) (isCap : Bool) :
      Except FunError LetHeaderRes :=
    match pat with
    | .var _ name => do
      let noCap :=
        isNoCapTerm ctx.prog (ctx.locals.map (fun b => b.isCap)) valTerm
      let valSem <-
        if isCap || !noCap then .ok (.neu (.var ctx.lvl))
        else ctx.evalTerm pat.loc valTerm
      let ctx' := ctx.pushLocal name .many valTy valSem isCap
      .ok {
        ctx := ctx'
        wrap := fun body => .letIn .many valTyTerm valTerm body
      }
    | .tuple loc pats => do
      if isCap then
        .error (FunError.elabError loc "cannot destructure capability type")
      else
        match baseOfVal valTy with
        | .ok (.tupleTy _ _ fields) =>
          if fields.length != pats.length then
            let msg :=
              s!"pattern arity mismatch: expected {fields.length} " ++
              s!"element(s), got {pats.length}"
            .error (FunError.elabError loc msg)
          else
            let noCap :=
              isNoCapTerm ctx.prog (ctx.locals.map (fun b => b.isCap)) valTerm
            let valSem <-
              if noCap then ctx.evalTerm loc valTerm
              else .ok (.neu (.var ctx.lvl))
            let pLvl := ctx.lvl
            let ctx0 := ctx.pushLocal "" .many valTy valSem false
            let sub <- bindTupleSubPats ctx0 pLvl valTy 0 pats
            .ok {
              ctx := sub.ctx
              wrap := fun body => .letIn .many valTyTerm valTerm (sub.wrap body)
            }
        | _ =>
          let msg :=
            s!"cannot destructure non-tuple type `{ctx.formatVal valTy}`"
          .error (FunError.elabError loc msg)
  termination_by (sizeOf pat, (0 : Nat))

  private def bindTupleSubPats (ctx : ElabCtx) (pLvl : Nat) (tupleTy : Val)
      (idx : Nat) (pats : List SPat) : Except FunError LetHeaderRes :=
    match pats with
    | [] => .ok { ctx, wrap := id }
    | p :: rest => do
      let pIx := ctx.lvl - pLvl - 1
      let projRes <- elabTupleProj ctx p.loc (.var pIx) tupleTy idx
      let projTyTerm <- quoteFixedProp ctx p.loc projRes.ty
      let head <- bindPat ctx p projRes.term projTyTerm projRes.ty false
      let tail <- bindTupleSubPats head.ctx pLvl tupleTy (idx + 1) rest
      .ok {
        ctx := tail.ctx
        wrap := fun body => head.wrap (tail.wrap body)
      }
  termination_by (sizeOf pats, (0 : Nat))
end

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
    | .typeLit loc ty =>
      if !ctx.inType then
        let msg := "cannot use type as a runtime value"
        .error (FunError.elabError loc msg)
      else
        elabTypeExpr ctx ty
    | .tupleLit loc elems =>
      if ctx.inType then
        match hElems : elems with
        | [] =>
          .error (FunError.elabError loc "tuple requires at least 2 elements")
        | e0 :: tail =>
          have _hSize :
              sizeOf (e0 :: tail) < sizeOf (SExpr.tupleLit loc elems) := by
            subst hElems; simp; omega
          match infer ctx e0 with
          | .ok r0 =>
            match ctx.convVal e0.loc (.space 1) r0.ty (.space 0) with
            | .ok true => do
              let tyTerm <- inferTupleTypeFromExprs ctx loc (e0 :: tail)
              .ok { term := tyTerm, ty := .space 0 }
            | _ => inferTupleLit ctx loc (e0 :: tail)
          | .error _ => inferTupleLit ctx loc (e0 :: tail)
      else
        inferTupleLit ctx loc elems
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
                let predCl : Closure := {
                  env := [condVal]
                  body := .isTrue (.var 1)
                }
                let retVal : Val := .refineTy .unitTy predCl
                let motive <- quoteFixedMotive ctx loc .boolTy retVal
                let thenTerm : Term := .refineMk .unitLit (.var 0)
                let elseCtx := pushBoolPath ctx cCond condVal true
                let cTrapElse <- check elseCtx target trapTyVal
                let neverMotive <-
                  quoteFixedMotive elseCtx loc .neverTy retVal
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
      elabTupleProj ctx loc res.term res.ty idx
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
          let motive <- quoteFixedMotive ctx loc .boolTy elseRes.ty
          if termHasFreeVar 0 motive then
            let msg := "if branch type depends on local branch premise"
            .error (FunError.elabError loc msg)
          else do
            let thenMotive <-
              quoteFixedMotive thenCtx loc .neverTy elseRes.ty
            let cThen := Term.neverRec thenMotive thenRes.term
            .ok {
              term := .boolRec motive cCond cThen elseRes.term
              ty := elseRes.ty
            }
      | _ => do
        let motive <- quoteFixedMotive ctx loc .boolTy thenRes.ty
        if termHasFreeVar 0 motive then
          let msg := "if branch type depends on local branch premise"
          .error (FunError.elabError loc msg)
        else do
          let cElse <- check elseCtx elseBranch thenRes.ty
          .ok {
            term := .boolRec motive cCond thenRes.term cElse
            ty := thenRes.ty
          }
    | .letIn _ pat ty val body => do
      let hdr <- elabLetHeader ctx pat ty val
      let bodyRes <- infer hdr.ctx body
      .ok { term := hdr.wrap bodyRes.term, ty := bodyRes.ty }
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
        let selfMatch := match ctx.selfRec, ctx.selfRecMeta with
          | some info, some fnMeta =>
            if fnMeta.name == name && (ctx.lookupLocal name).isNone then
              some (info, fnMeta)
            else none
          | _, _ => none
        match selfMatch with
        | some (info, fnMeta) =>
          let expectedArgs := fnMeta.explicitArgCount
          if args.length != expectedArgs then
            let msg :=
              s!"function `{name}` expects {expectedArgs} " ++
              s!"argument(s), got {args.length}"
            .error (FunError.elabError loc msg)
          else do
            let argsRes <-
              checkUserCallArgs ctx loc name args fnMeta.paramKinds
                info.params [] []
            let nextMeasureVal <-
              ctx.evalInEnv loc argsRes.env info.measureTerm
            let ltCond := evalPrimBin .lt info.measureTy
              nextMeasureVal info.curMeasureVal
            let decProof <- match findProof ctx loc ltCond with
              | .ok p => .ok p
              | .error _ =>
                let msg :=
                  s!"cannot prove decreases contract `{ctx.formatVal ltCond}`"
                .error (FunError.elabError loc msg)
            let retVal <- ctx.evalInEnv loc argsRes.env info.retTy
            let term := Term.recCall info.defId argsRes.args decProof
            .ok { term, ty := retVal }
        | none =>
          match ctx.lookupFuncMeta name with
        | none =>
          let msg := s!"unknown or forward-referenced function `{name}`"
          .error (FunError.elabError loc msg)
        | some fnMeta => do
          if fnMeta.isType then
            if !ctx.inType then
              let msg := s!"cannot use type `{name}` as a runtime value"
              .error (FunError.elabError loc msg)
            else if fnMeta.paramKinds.isEmpty then
              let msg :=
                s!"type `{name}` takes 0 argument(s), got {args.length}"
              .error (FunError.elabError loc msg)
            else
              let expectedArgs := fnMeta.explicitArgCount
              if args.length != expectedArgs then
                let msg :=
                  s!"type `{name}` expects {expectedArgs} " ++
                  s!"argument(s), got {args.length}"
                .error (FunError.elabError loc msg)
              else
                match ctx.prog.defs[fnMeta.id]? with
                | none =>
                  .error (FunError.elabError loc "internal missing type def")
                | some tyDef => do
                  let argsRes <-
                    checkUserCallArgs ctx loc name args fnMeta.paramKinds
                      tyDef.params [] []
                  let term := appSpine (.defRef fnMeta.id) argsRes.args
                  .ok { term, ty := .space 0 }
          else if ctx.inType && fnMeta.hasCap then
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
      let motive <- quoteFixedMotive ctx loc .unitTy restRes.ty
      .ok {
        term := .unitRec motive firstRes.term restRes.term
        ty := restRes.ty
      }
    | .neverTy => do
      let restRes <- finishRest ctx
      let motive <- quoteFixedMotive ctx loc .neverTy restRes.ty
      .ok {
        term := .neverRec motive firstRes.term
        ty := restRes.ty
      }
    | .refineTy _ _ =>
      match baseOfVal firstRes.ty with
      | .ok .unitTy => do
        let firstVal <- ctx.evalTerm first.loc firstRes.term
        let refTyTerm <- quoteFixedProp ctx first.loc firstRes.ty
        let ctx1 := ctx.pushLocal "" .many firstRes.ty firstVal false
        let proofTy <-
          match predOfVal defaultFuel ctx.prog firstRes.ty
              (unrefineVal firstVal) with
          | .ok p => .ok p
          | .error e => .error (FunError.elabError first.loc (toString e))
        let proofTyTerm <- quoteFixedProp ctx1 first.loc proofTy
        let ctx2 := ctx1.pushLocal "" .zero proofTy .trueIntro false
        let restRes <- finishRest ctx2
        let motive <- quoteFixedMotive ctx2 loc .unitTy restRes.ty
        let unitRecTerm :=
          Term.unitRec motive (.unrefine (.var 1)) restRes.term
        let innerLet :=
          Term.letIn .zero proofTyTerm (.proofOf (.var 0)) unitRecTerm
        let outerLet := Term.letIn .many refTyTerm firstRes.term innerLet
        .ok { term := outerLet, ty := restRes.ty }
      | _ =>
        let msg :=
          s!"expected `unit`, `(unit, where ...)`, or `never` before `;`, " ++
          s!"got `{ctx.formatVal firstRes.ty}`"
        .error (FunError.elabError first.loc msg)
    | _ =>
      let msg :=
        s!"expected `unit`, `(unit, where ...)`, or `never` before `;`, " ++
        s!"got `{ctx.formatVal firstRes.ty}`"
      .error (FunError.elabError first.loc msg)
  termination_by (sizeOf first + sizeOf rest, (0 : Nat))

  private def elabRefinePreds (ctx : ElabCtx) (preds : List SExpr) :
      Except FunError (List Term) :=
    match preds with
    | [] => .ok []
    | p :: rest => do
      let predTerm <- check ctx p .boolTy
      let capMask := ctx.locals.map (fun b => b.isCap)
      if !isNoCapTerm ctx.prog capMask predTerm then
        let msg := "refinement predicate cannot use capabilities"
        .error (FunError.elabError p.loc msg)
      else do
        let predVal <- ctx.evalTerm p.loc predTerm
        let ctx' := ctx.pushParam "" .zero (.isTrue predVal) false
        let restTerms <- elabRefinePreds ctx' rest
        .ok ((.isTrue predTerm) :: restTerms)
  termination_by (sizeOf preds, (0 : Nat))

  private def elabTypeExpr (ctx : ElabCtx) (tyExpr : SType) :
      Except FunError InferRes :=
    match tyExpr with
    | .expr e => infer { ctx with inType := true } e
    | .refine _ binder base preds => do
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
        let predTerms <- elabRefinePreds predCtx preds
        .ok {
          term := .refineTy baseRes.term (foldPropAnd predTerms)
          ty := .space 0
        }
    | .tuple loc items => do
      let pureCtx := { ctx with inType := true }
      let fieldInfos <- elabTupleFields pureCtx items []
      let tupleTyTerm := Term.tupleTy (fieldInfos.map (fun info => info.term))
      if !hasMoreWhere items then
        .ok { term := tupleTyTerm, ty := .space 0 }
      else
        let tupleTyVal <- pureCtx.evalTerm loc tupleTyTerm
        let pLvl := pureCtx.lvl
        let ctx1 := pureCtx.pushParam "" .many tupleTyVal false
        let tuplePredVal <-
          match predOfVal defaultFuel ctx1.prog tupleTyVal
              (.neu (.var pLvl)) with
          | .ok p => .ok p
          | .error e => .error (FunError.elabError loc (toString e))
        let hasProof := !(tuplePredVal matches .propTrue)
        let (ctx2, proofLvlOpt, proofTyTermOpt) <-
          if hasProof then do
            let pt <- quoteFixedProp ctx1 loc tuplePredVal
            let pLvl2 := ctx1.lvl
            let c2 := ctx1.pushParam "" .zero tuplePredVal false
            .ok (c2, some pLvl2, some pt)
          else
            .ok (ctx1, none, none)
        let predBody <- elabTupleWhereItems ctx2 loc fieldInfos.length pLvl
          proofLvlOpt fieldInfos 0 pureCtx.valEnv items
        let pred :=
          match proofTyTermOpt with
          | some pt => Term.letIn .zero pt (.proofOf (.var 0)) predBody
          | none => predBody
        .ok { term := .refineTy tupleTyTerm pred, ty := .space 0 }
  termination_by (sizeOf tyExpr, (0 : Nat))

  private def elabTupleFields (ctx : ElabCtx) (items : List STupleItem)
      (seen : List String) : Except FunError (List ElabFieldInfo) :=
    match items with
    | [] => .ok []
    | .whereClause _ _ :: rest => elabTupleFields ctx rest seen
    | .field fLoc nameOpt fTyExpr :: rest => do
      let seen' <-
        match nameOpt with
        | some name =>
          if seen.contains name then
            let msg := s!"duplicate field name `{name}` in tuple type"
            .error (FunError.elabError fLoc msg)
          else
            .ok (name :: seen)
        | none => .ok seen
      let res <- elabTypeExpr ctx fTyExpr
      let isSpace0 <- ctx.convVal fTyExpr.loc (.space 1) res.ty (.space 0)
      if !isSpace0 then
        let isCap <- ctx.convVal fTyExpr.loc (.space 1) res.ty .cap
        if isCap then
          let msg := "tuple field cannot have capability type"
          .error (FunError.elabError fTyExpr.loc msg)
        else
          let msg :=
            s!"expected type in `Type`, got value of type " ++
            s!"`{ctx.formatVal res.ty}`"
          .error (FunError.elabError fTyExpr.loc msg)
      else do
        let fTyVal <- ctx.evalTerm fTyExpr.loc res.term
        let baseF <-
          match baseOfVal fTyVal with
          | .ok b => .ok b
          | .error e => .error (FunError.elabError fTyExpr.loc (toString e))
        let ctx' := ctx.pushParam (nameOpt.getD "") .many baseF false
        let restInfos <- elabTupleFields ctx' rest seen'
        let info : ElabFieldInfo :=
          { name := nameOpt, term := res.term, ty := fTyVal, base := baseF }
        .ok (info :: restInfos)
  termination_by (sizeOf items, (0 : Nat))

  private def elabTupleWhereItems (ctx : ElabCtx) (loc : Loc) (arity : Nat)
      (pLvl : Nat) (proofLvlOpt : Option Nat)
      (fieldInfos : List ElabFieldInfo) (fieldIdx : Nat)
      (projEnv : List Val) (items : List STupleItem) :
      Except FunError Term :=
    match items with
    | [] => .ok .propTrue
    | .field _ nameOpt _ :: rest =>
      match fieldInfos with
      | [] => .error (FunError.elabError loc "internal tuple field mismatch")
      | info :: fRest =>
        let projVal := Val.neu (.tupleProj fieldIdx arity (.var pLvl))
        let projEnv' := projVal :: projEnv
        match nameOpt with
        | none =>
          elabTupleWhereItems ctx loc arity pLvl proofLvlOpt fRest
            (fieldIdx + 1) projEnv' rest
        | some name => do
          let fTyVal <- ctx.evalInEnv loc projEnv info.term
          let fTyTerm <- quoteFixedProp ctx loc fTyVal
          let baseF <-
            match baseOfVal fTyVal with
            | .ok b => .ok b
            | .error e => .error (FunError.elabError loc (toString e))
          let pIx := ctx.lvl - pLvl - 1
          let projTerm := Term.tupleProj fieldIdx arity (.var pIx)
          let isBase <- ctx.convVal loc (.space 0) fTyVal baseF
          let valTerm <-
            if isBase then
              .ok projTerm
            else
              match predOfVal defaultFuel ctx.prog fTyVal projVal with
              | .error e => .error (FunError.elabError loc (toString e))
              | .ok .propTrue => .ok (.refineMk projTerm .trueIntro)
              | .ok fPred => do
                let fPredTerm <- quoteFixedProp ctx loc fPred
                match proofLvlOpt with
                | some proofLvl =>
                  let proofIx := ctx.lvl - proofLvl - 1
                  .ok (.refineMk projTerm
                    (.propWeaken (.var proofIx) fPredTerm))
                | none =>
                  .error (FunError.elabError loc "internal missing tuple proof")
          let valSem <- ctx.evalTerm loc valTerm
          let ctx' := ctx.pushLocal name .many fTyVal valSem false
          let restTerm <- elabTupleWhereItems ctx' loc arity pLvl proofLvlOpt
            fRest (fieldIdx + 1) projEnv' rest
          .ok (.letIn .many fTyTerm valTerm restTerm)
    | .whereClause _ predExpr :: rest => do
      let predTerm <- check ctx predExpr .boolTy
      let capMask := ctx.locals.map (fun b => b.isCap)
      if !isNoCapTerm ctx.prog capMask predTerm then
        let msg := "refinement predicate cannot use capabilities"
        .error (FunError.elabError predExpr.loc msg)
      else if !hasMoreWhere rest then
        .ok (.isTrue predTerm)
      else do
        let predVal <- ctx.evalTerm predExpr.loc predTerm
        let ctx' := ctx.pushParam "" .zero (.isTrue predVal) false
        let restTerm <- elabTupleWhereItems ctx' loc arity pLvl proofLvlOpt
          fieldInfos fieldIdx projEnv rest
        .ok (.propAnd (.isTrue predTerm) restTerm)
  termination_by (sizeOf items, (0 : Nat))

  private def inferTupleTypeFromExprsAux (ctx : ElabCtx) (elems : List SExpr) :
      Except FunError (List Term) :=
    match elems with
    | [] => .ok []
    | e :: rest => do
      let term <- check ctx e (.space 0)
      let tyVal <- ctx.evalTerm e.loc term
      let baseF <-
        match baseOfVal tyVal with
        | .ok b => .ok b
        | .error err => .error (FunError.elabError e.loc (toString err))
      let ctx' := ctx.pushParam "" .many baseF false
      let restTerms <- inferTupleTypeFromExprsAux ctx' rest
      .ok (term :: restTerms)
  termination_by (sizeOf elems, (0 : Nat))

  private def inferTupleTypeFromExprs (ctx : ElabCtx) (loc : Loc)
      (elems : List SExpr) : Except FunError Term :=
    if elems.length < 2 then
      .error (FunError.elabError loc "tuple type requires at least 2 fields")
    else do
      let fs <- inferTupleTypeFromExprsAux ctx elems
      .ok (.tupleTy fs)
  termination_by (sizeOf elems, (1 : Nat))

  private def inferTupleElemsAux (ctx : ElabCtx) (elems : List SExpr) :
      Except FunError (List (Prod Term Val)) :=
    match elems with
    | [] => .ok []
    | e :: rest => do
      let res <- infer ctx e
      if isCapVal res.ty then
        let msg := "tuple element cannot have capability type"
        .error (FunError.elabError e.loc msg)
      else
        match valSortIsSpace0 defaultFuel ctx.prog ctx.tyEnv res.ty with
        | .ok true => do
          let tail <- inferTupleElemsAux ctx rest
          .ok ((res.term, res.ty) :: tail)
        | .ok false =>
          let msg :=
            s!"expected type in `Type` for tuple element, " ++
            s!"got `{ctx.formatVal res.ty}`"
          .error (FunError.elabError e.loc msg)
        | .error err => .error (FunError.elabError e.loc (toString err))
  termination_by (sizeOf elems, (0 : Nat))

  private def inferTupleLit (ctx : ElabCtx) (loc : Loc)
      (elems : List SExpr) : Except FunError InferRes :=
    if elems.length < 2 then
      let msg := "tuple literal requires at least 2 elements"
      .error (FunError.elabError loc msg)
    else do
      let inferred <- inferTupleElemsAux ctx elems
      let fieldTerms <- inferred.mapIdxM fun idx (_, ty) => do
        let qt <- quoteFixedProp ctx loc ty
        .ok (shiftTerm idx 0 qt)
      let tupleTyTerm := Term.tupleTy fieldTerms
      let tupleTyVal <- ctx.evalTerm loc tupleTyTerm
      let hasRefined <- inferred.anyM fun (_, ty) => do
        match predOfVal defaultFuel ctx.prog ty (.neu (.var ctx.lvl)) with
        | .ok .propTrue => .ok false
        | .ok _ => .ok true
        | .error err => .error (FunError.elabError loc (toString err))
      if !hasRefined then
        let terms := inferred.map (fun p => p.1)
        .ok { term := .tupleLit terms, ty := tupleTyVal }
      else
        let allVars := inferred.all fun (t, _) => t matches .var _
        if allVars then do
          let mut unrefs : List Term := []
          let mut proofs : List Term := []
          for (t, ty) in inferred do
            let vVal <- ctx.evalTerm loc t
            let p <-
              match predOfVal defaultFuel ctx.prog ty (unrefineVal vVal) with
              | .ok p => .ok p
              | .error err => .error (FunError.elabError loc (toString err))
            if p matches .propTrue then
              unrefs := unrefs ++ [t]
            else
              unrefs := unrefs ++ [.unrefine t]
              match t with
              | .var ix => proofs := proofs ++ [.proofOf (.var ix)]
              | _ => .error (FunError.elabError loc "internal expected var")
          let proof := foldPropAndIntro proofs
          .ok { term := .refineMk (.tupleLit unrefs) proof, ty := tupleTyVal }
        else do
          let ctxCapMask := ctx.locals.map (fun b => b.isCap)
          let mut ctxCurr := ctx
          let mut bindings : List (Prod Term Term) := []
          let mut elemTypes : List Val := []
          for (t, ty) in inferred do
            let tyTerm <- quoteFixedProp ctxCurr loc ty
            let noCap := isNoCapTerm ctx.prog ctxCapMask t
            let valSem <-
              if noCap then ctx.evalTerm loc t
              else .ok (.neu (.var ctxCurr.lvl))
            let shifted := shiftTerm bindings.length 0 t
            bindings := bindings ++ [(tyTerm, shifted)]
            elemTypes := elemTypes ++ [ty]
            ctxCurr := ctxCurr.pushLocal "" .many ty valSem false
          let total := inferred.length
          let mut unrefs : List Term := []
          let mut proofs : List Term := []
          for (idx, ty) in elemTypes.mapIdx (fun i t => (i, t)) do
            let ix := total - 1 - idx
            let varLvl := ctx.lvl + idx
            let p <-
              match predOfVal defaultFuel ctxCurr.prog ty
                  (.neu (.var varLvl)) with
              | .ok p => .ok p
              | .error err => .error (FunError.elabError loc (toString err))
            if p matches .propTrue then
              unrefs := unrefs ++ [.var ix]
            else
              unrefs := unrefs ++ [.unrefine (.var ix)]
              proofs := proofs ++ [.proofOf (.var ix)]
          let inner :=
            Term.refineMk (.tupleLit unrefs) (foldPropAndIntro proofs)
          let wrapped := bindings.foldr
            (fun (tyTerm, valTerm) acc => .letIn .many tyTerm valTerm acc)
            inner
          .ok { term := wrapped, ty := tupleTyVal }
  termination_by (sizeOf elems, (1 : Nat))

  private def checkTupleElemsAux (ctx : ElabCtx) (loc : Loc) (env : List Val)
      (fields : List Term) (elems : List SExpr) :
      Except FunError (List CheckedTupleElem) :=
    match fields, elems with
    | [], [] => .ok []
    | f :: fRest, e :: eRest => do
      let fTy <- ctx.evalInEnv e.loc env f
      let baseF <-
        match baseOfVal fTy with
        | .ok b => .ok b
        | .error err => .error (FunError.elabError e.loc (toString err))
      let (keepTerm, keepTy) <-
        if isCheckingExpr e then do
          let c <- check ctx e fTy
          .ok (c, fTy)
        else do
          let res <- infer ctx e
          let c <- coerceToExpected ctx e.loc res.term res.ty fTy
          let fIsBase <- ctx.convVal e.loc (.space 0) fTy baseF
          if fIsBase then .ok (res.term, res.ty)
          else .ok (c, fTy)
      let eVal <- ctx.evalTerm e.loc keepTerm
      let tyIsBase <- ctx.convVal e.loc (.space 0) keepTy baseF
      let env' := (unrefineVal eVal) :: env
      let tail <- checkTupleElemsAux ctx loc env' fRest eRest
      let info : CheckedTupleElem :=
        { term := keepTerm, ty := keepTy, val := eVal,
          baseTy := baseF, tyIsBase }
      .ok (info :: tail)
    | _, _ => .error (FunError.elabError loc "internal tuple arity mismatch")
  termination_by (sizeOf elems, (0 : Nat))

  private def checkTupleLit (ctx : ElabCtx) (loc : Loc)
      (elems : List SExpr) (expected : Val) : Except FunError Term := do
    if ctx.inType then
      let isSpace0 <- ctx.convVal loc (.space 1) expected (.space 0)
      if isSpace0 then
        inferTupleTypeFromExprs ctx loc elems
      else
        checkTupleLitValue ctx loc elems expected
    else
      checkTupleLitValue ctx loc elems expected
  termination_by (sizeOf elems, (2 : Nat))

  private def checkTupleLitValue (ctx : ElabCtx) (loc : Loc)
      (elems : List SExpr) (expected : Val) : Except FunError Term := do
    let baseExp <-
      match baseOfVal expected with
      | .ok b => .ok b
      | .error _ =>
        let msg :=
          s!"type mismatch: expected `{ctx.formatVal expected}`, " ++
          "got tuple literal"
        .error (FunError.elabError loc msg)
    match baseExp with
    | .tupleTy _ env fields =>
      if fields.length != elems.length then
        let msg :=
          s!"tuple arity mismatch: expected {fields.length} " ++
          s!"element(s), got {elems.length}"
        .error (FunError.elabError loc msg)
      else do
        let checked <- checkTupleElemsAux ctx loc env fields elems
        let elemVals := checked.map fun c => unrefineVal c.val
        let predTarget <-
          match predOfVal defaultFuel ctx.prog expected
              (.tupleLit elemVals) with
          | .ok p => .ok p
          | .error err => .error (FunError.elabError loc (toString err))
        let trivial <-
          match clauseSubset defaultFuel ctx.prog ctx.tyEnv .propTrue
              predTarget with
          | .ok b => .ok b
          | .error err => .error (FunError.elabError loc (toString err))
        let allBase := checked.all (fun c => c.tyIsBase)
        let baseElems := checked.map fun c =>
          if c.tyIsBase then c.term else unrefineTerm c.term
        if trivial then
          if allBase then
            .ok (.tupleLit baseElems)
          else
            .ok (.refineMk (.tupleLit baseElems) .trueIntro)
        else
          let allVars := checked.all (fun c => c.term matches .var _)
          if allVars then do
            let proof <-
              match predTarget with
              | .propTrue => .ok .trueIntro
              | .isTrue tp => findProof ctx loc tp
              | _ => findProofProp ctx loc predTarget predTarget
            .ok (.refineMk (.tupleLit baseElems) proof)
          else do
            let ctxCapMask := ctx.locals.map (fun b => b.isCap)
            let mut ctxCurr := ctx
            let mut bindings : List (Prod Term Term) := []
            let mut varVals : List Val := []
            for c in checked do
              let tyTerm <- quoteFixedProp ctxCurr loc c.ty
              let noCap := isNoCapTerm ctx.prog ctxCapMask c.term
              let valSem <-
                if noCap then .ok c.val
                else .ok (.neu (.var ctxCurr.lvl))
              let shifted := shiftTerm bindings.length 0 c.term
              bindings := bindings ++ [(tyTerm, shifted)]
              varVals := varVals ++ [unrefineVal valSem]
              ctxCurr := ctxCurr.pushLocal "" .many c.ty valSem false
            let total := checked.length
            let mut litElems : List Term := []
            for (idx, c) in checked.mapIdx (fun i x => (i, x)) do
              let ix := total - 1 - idx
              if c.tyIsBase then litElems := litElems ++ [.var ix]
              else litElems := litElems ++ [.unrefine (.var ix)]
            let predTarget' <-
              match predOfVal defaultFuel ctxCurr.prog expected
                  (.tupleLit varVals) with
              | .ok p => .ok p
              | .error err => .error (FunError.elabError loc (toString err))
            let proof <-
              match predTarget' with
              | .propTrue => .ok .trueIntro
              | .isTrue tp => findProof ctxCurr loc tp
              | _ => findProofProp ctxCurr loc predTarget' predTarget'
            let inner := Term.refineMk (.tupleLit litElems) proof
            .ok (bindings.foldr
              (fun (tyTerm, valTerm) acc => .letIn .many tyTerm valTerm acc)
              inner)
    | _ =>
      let msg :=
        s!"type mismatch: expected `{ctx.formatVal expected}`, " ++
        "got tuple literal"
      .error (FunError.elabError loc msg)
  termination_by (sizeOf elems, (1 : Nat))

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

  private def elabLetHeader (ctx : ElabCtx) (pat : SPat)
      (tyOpt : Option SType) (val : SExpr) : Except FunError LetHeaderRes := do
    checkDupPatNames pat
    match tyOpt with
    | some ty =>
      have _hTy : 0 < sizeOf ty := by cases ty <;> simp <;> omega
      have _hVal : 0 < sizeOf val := by cases val <;> simp <;> omega
      let letTy <- elabValueType ctx ty "`let` type annotation"
      let cVal <- check ctx val letTy.ty
      bindPat ctx pat cVal letTy.term letTy.ty letTy.isCap
    | none =>
      have _hVal : 0 < sizeOf val := by cases val <;> simp <;> omega
      let valRes <- infer ctx val
      let isCap := isCapVal valRes.ty
      let _ <-
        if isCap then .ok ()
        else
          match valSortIsSpace0 defaultFuel ctx.prog ctx.tyEnv valRes.ty with
          | .ok true => .ok ()
          | .ok false =>
            let msg :=
              s!"invalid `let` value type `{ctx.formatVal valRes.ty}`; " ++
              "expected type in `Type` or `Trap`"
            .error (FunError.elabError val.loc msg)
          | .error e => .error (FunError.elabError val.loc (toString e))
      let tyTerm <- quoteFixedProp ctx val.loc valRes.ty
      bindPat ctx pat valRes.term tyTerm valRes.ty isCap
  termination_by (sizeOf tyOpt + sizeOf val, (0 : Nat))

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
    | .letIn _ pat ty val body => do
      let hdr <- elabLetHeader ctx pat ty val
      let cBody <- check hdr.ctx body expected
      .ok (hdr.wrap cBody)
    | .ifExpr loc cond thenBranch elseBranch => do
      rejectCapIfType loc expected
      let cCond <- check ctx cond .boolTy
      let condVal <- ctx.evalTerm cond.loc cCond
      let thenCtx := pushBoolPath ctx cCond condVal false
      let cThen <- check thenCtx thenBranch expected
      let elseCtx := pushBoolPath ctx cCond condVal true
      let cElse <- check elseCtx elseBranch expected
      let motive <- quoteFixedMotive ctx loc .boolTy expected
      .ok (.boolRec motive cCond cThen cElse)
    | .num loc n =>
      match _hExp : expected with
      | .intTy ty =>
        match IntVal.ofInt? ty n with
        | some v => .ok (.intLit v)
        | none =>
          let msg := s!"integer literal {n} out of range for {ty.name}"
          .error (FunError.elabError loc msg)
      | .refineTy innerTy _ => do
        let cVal <- check ctx (.num loc n) innerTy
        packRefinement ctx loc cVal expected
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
        | .refineTy innerTy _ => do
          let cVal <- check ctx (.bin loc op l r) innerTy
          packRefinement ctx loc cVal expected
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
        | .refineTy innerTy _ => do
          let cVal <- check ctx (.call loc name args) innerTy
          packRefinement ctx loc cVal expected
        | _ => do
          let res <- infer ctx (.call loc name args)
          coerceToExpected ctx loc res.term res.ty expected
      | none => do
        let res <- infer ctx (.call loc name args)
        coerceToExpected ctx loc res.term res.ty expected
    | .tupleLit loc elems =>
      checkTupleLit ctx loc elems expected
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
          "`comptime` parameters must appear first"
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
    | .contract _ pred => do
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
  let cleanCtx := {
    baseCtx with
    locals := []
    lvl := 0
    inType := false
    selfRec := none
    selfRecMeta := none
  }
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
    match baseOfVal tyRes.val with
    | .ok (.intTy _) => .ok tyRes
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

private structure FuncAttrs where
  unfold    : Bool := false
  decreases : Option (Prod Loc SExpr) := none

private def elabFuncAttrs (attrs : List SAttr) : Except FunError FuncAttrs :=
  attrs.foldlM (init := {}) fun acc a =>
    if a.name == "unfold" then
      if a.args.isSome then
        .error (FunError.elabError a.loc
          "attribute `unfold` takes no arguments")
      else if acc.unfold then
        .error (FunError.elabError a.loc "duplicate attribute `unfold`")
      else if acc.decreases.isSome then
        let msg := "recursive function cannot use `unfold`"
        .error (FunError.elabError a.loc msg)
      else
        .ok { acc with unfold := true }
    else if a.name == "decreases" then
      if acc.decreases.isSome then
        .error (FunError.elabError a.loc "duplicate attribute `decreases`")
      else if acc.unfold then
        let msg := "recursive function cannot use `unfold`"
        .error (FunError.elabError a.loc msg)
      else
        match a.args with
        | some [expr] =>
          match expr with
          | .typeLit loc _ =>
            .error (FunError.elabError loc
              "decreases attribute expects 1 expression argument")
          | _ => .ok { acc with decreases := some (a.loc, expr) }
        | _ =>
          .error (FunError.elabError a.loc
            "decreases attribute expects 1 expression argument")
    else
      .error (FunError.elabError a.loc s!"unknown attribute `{a.name}`")

private def checkUnfoldConstraint (loc : Loc) (unfold : Bool)
    (checked : CheckedParams) : Except FunError Unit :=
  if unfold && checked.hasCap then
    .error (FunError.elabError loc
      "`#[unfold]` cannot be used on a function requiring `Trap`")
  else
    .ok ()

private def elabDecreasesMeasure (paramCtx : ElabCtx) (idx : Nat) (fn : SFunc)
    (checked : CheckedParams) (retTerm : Term)
    (decAttr : Option (Prod Loc SExpr)) :
    Except FunError (Prod (Option (Prod IntType Term)) ElabCtx) :=
  match decAttr with
  | none => .ok (none, paramCtx)
  | some (decLoc, measureExpr) =>
    if checked.hasCap then
      let msg := "decreases cannot be used on capability function"
      .error (FunError.elabError decLoc msg)
    else do
      let measureCtx : ElabCtx := {
        paramCtx with
        inType := true
        selfRec := none
        selfRecMeta := none
      }
      let mRes <- infer measureCtx measureExpr
      let (mTerm, mBaseTy) := unwrapRefinement mRes.term mRes.ty
      let mTy <- match mBaseTy with
        | .intTy ty =>
          if !ty.signed then .ok ty
          else
            let msg := "decreases measure must have unsigned integer type"
            .error (FunError.elabError measureExpr.loc msg)
        | _ =>
          let msg := "decreases measure must have unsigned integer type"
          .error (FunError.elabError measureExpr.loc msg)
      let curMeasureVal <- paramCtx.evalTerm measureExpr.loc mTerm
      let info : SelfRecInfo := {
        defId := idx
        params := checked.cParams.toList
        retTy := retTerm
        measureTy := mTy
        measureTerm := mTerm
        curMeasureVal := curMeasureVal
      }
      let selfMeta : FuncMeta := {
        name := fn.name
        id := idx
        paramKinds := checked.paramKinds.toList
        hasCap := false
      }
      let stubDef : CDef := {
        name := fn.name
        unfold := false
        piKind := .pure
        params := checked.cParams.toList
        retTy := retTerm
        body := .unitLit
        decreases := some (mTy, mTerm)
      }
      let bodyCtx : ElabCtx := {
        paramCtx with
        prog := {
          paramCtx.prog with
          defs := paramCtx.prog.defs.push stubDef
        }
        selfRec := some info
        selfRecMeta := some selfMeta
      }
      .ok (some (mTy, mTerm), bodyCtx)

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
    let attrs <- elabFuncAttrs fn.attrs
    if isMain then
      if let some (decLoc, _) := attrs.decreases then
        .error (FunError.elabError decLoc "main cannot use `decreases`")
    let checked <- checkParams ctx fn.params
    if isMain then checkMainParams fn.loc checked
    checkUnfoldConstraint fn.loc attrs.unfold checked
    let ret <-
      if isMain then checkMainRetType checked.ctx fn.retTy
      else elabPureType checked.ctx fn.retTy
    let (decreasesCore, bodyCtx) <-
      elabDecreasesMeasure checked.ctx idx fn checked ret.term attrs.decreases
    let body <- check bodyCtx fn.body ret.val
    let cDef : CDef := {
      name := fn.name
      unfold := attrs.unfold
      piKind := if checked.hasCap then .cap else .pure
      params := checked.cParams.toList
      retTy := ret.term
      body := body
      decreases := decreasesCore
    }
    let funcMeta : FuncMeta := {
      name := fn.name
      id := idx
      paramKinds := checked.paramKinds.toList
      hasCap := checked.hasCap
    }
    .ok { cDef, funcMeta }

private def checkTypeAliasParamsLoop (params : List SParam)
    (seen : List String) (acc : CheckedParams) :
    Except FunError CheckedParams :=
  match params with
  | [] => .ok acc
  | p :: rest => do
    match p with
    | .typed loc false name _ =>
      let msg := s!"type alias parameter `{name}` must be `comptime`"
      .error (FunError.elabError loc msg)
    | .typed loc true name ty =>
      if seen.contains name then
        .error (FunError.elabError loc s!"duplicate parameter name `{name}`")
      else do
        let tyRes <- elabComptimeParamType acc.ctx ty
        let ctx' := acc.ctx.pushParam name .zero tyRes.val false
        let acc' : CheckedParams := {
          ctx := ctx'
          cParams := acc.cParams.push { mult := .zero, ty := tyRes.term }
          paramKinds := acc.paramKinds.push .comptime
          comptimeCount := acc.comptimeCount + 1
          pureValueCount := acc.pureValueCount
          contractCount := acc.contractCount
          hasCap := false
        }
        checkTypeAliasParamsLoop rest (name :: seen) acc'
    | .contract _ pred => do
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
          hasCap := false
        }
        checkTypeAliasParamsLoop rest seen acc'

private def checkTypeAliasParams (baseCtx : ElabCtx) (params : List SParam) :
    Except FunError CheckedParams :=
  let cleanCtx := {
    baseCtx with
    locals := []
    lvl := 0
    inType := true
    selfRec := none
    selfRecMeta := none
  }
  checkTypeAliasParamsLoop params [] {
    ctx := cleanCtx
    cParams := #[]
    paramKinds := #[]
    comptimeCount := 0
    pureValueCount := 0
    contractCount := 0
    hasCap := false
  }

private def checkTypeAliasHeader (ta : STypeAlias) (seenNames : List String) :
    Except FunError Unit :=
  if ta.name == "main" then
    let msg := "cannot declare `type` alias named `main`"
    .error (FunError.elabError ta.loc msg)
  else if seenNames.contains ta.name then
    .error (FunError.elabError ta.loc s!"duplicate type name `{ta.name}`")
  else if isPreludeFunc ta.name || (preludeTypeVal ta.name).isSome then
    let msg := s!"cannot redefine built-in `{ta.name}`"
    .error (FunError.elabError ta.loc msg)
  else
    .ok ()

private def elabSingleTypeAlias (ctx : ElabCtx) (idx : Nat) (ta : STypeAlias)
    (seenNames : List String) : Except FunError ElabFuncRes := do
  checkTypeAliasHeader ta seenNames
  let checked <- checkTypeAliasParams ctx ta.params
  let body <- elabPureType checked.ctx ta.body
  let cDef : CDef := {
    name := ta.name
    unfold := true
    piKind := .pure
    params := checked.cParams.toList
    retTy := .space 0
    body := body.term
  }
  let funcMeta : FuncMeta := {
    name := ta.name
    id := idx
    paramKinds := checked.paramKinds.toList
    hasCap := false
    isType := true
  }
  .ok { cDef, funcMeta }

private def elabDecls (decls : List SDecl) (idx : Nat) (ctx : ElabCtx)
    (seenNames : List String) : Except FunError CProgram :=
  match decls with
  | [] =>
    let msg := "program must contain at least one function"
    .error (FunError.elabError Loc.start msg)
  | [.typeAlias ta] =>
    if ta.name == "main" then
      let msg := "cannot declare `type` alias named `main`"
      .error (FunError.elabError ta.loc msg)
    else
      let msg :=
        s!"last top-level function must be `main`, found `type {ta.name}`"
      .error (FunError.elabError ta.loc msg)
  | [.func lastFn] => do
    let res <- elabSingleFunc ctx idx lastFn seenNames true
    .ok { ctx.prog with defs := ctx.prog.defs.push res.cDef, mainId := idx }
  | .typeAlias ta :: rest => do
    let res <- elabSingleTypeAlias ctx idx ta seenNames
    let nextCtx : ElabCtx := {
      ctx with
      prog := { ctx.prog with defs := ctx.prog.defs.push res.cDef }
      funcMeta := res.funcMeta :: ctx.funcMeta
    }
    elabDecls rest (idx + 1) nextCtx (ta.name :: seenNames)
  | .func fn :: rest => do
    let res <- elabSingleFunc ctx idx fn seenNames false
    let nextCtx : ElabCtx := {
      ctx with
      prog := { ctx.prog with defs := ctx.prog.defs.push res.cDef }
      funcMeta := res.funcMeta :: ctx.funcMeta
    }
    elabDecls rest (idx + 1) nextCtx (fn.name :: seenNames)

/-- Bidirectional elaborator producing Core TT `CProgram` with dependent
    `comptime` parameters, capability isolation, and NbE conversion. -/
public def elaborateProgram (prog : SProgram) : Except FunError CProgram :=
  elabDecls prog.decls 0 ElabCtx.empty []

end Fun.Elab
