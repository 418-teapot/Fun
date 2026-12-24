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

private def u64MaxNat : Nat := 18446744073709551615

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
  | .space _ | .cap | .u64Ty | .unitTy | .unitLit | .boolTy | .boolLit _
  | .neverTy | .capRef _ | .defRef _ | .u64Lit _ | .prop | .trueIntro => false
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
  | .lower c | .isTrue c => termHasFreeVar depth c
  | .ann t ty | .app t ty | .primBin _ t ty | .pair _ _ t ty =>
    termHasFreeVar depth t || termHasFreeVar depth ty
  | .pi _ _ a b | .sigma _ _ a b =>
    termHasFreeVar depth a || termHasFreeVar (depth + 1) b
  | .lam b => termHasFreeVar (depth + 1) b
  | .letIn _ ty v b =>
    termHasFreeVar depth ty || termHasFreeVar depth v ||
      termHasFreeVar (depth + 1) b
  | .divUnchecked l r p =>
    termHasFreeVar depth l || termHasFreeVar depth r || termHasFreeVar depth p

private def pushBoolPath (ctx : ElabCtx) (cCond : Term) (condVal : Val)
    (negate : Bool) : ElabCtx :=
  let capMask := ctx.locals.map (fun b => b.isCap)
  let premise := boolPathPremise ctx.prog capMask cCond condVal negate
  ctx.pushParam "" .zero premise false

private def findProofAux (ctx : ElabCtx) (loc : Loc) (targetPred : Val)
    (locals : List LocalBinding) (ix : Nat) : Except FunError Term :=
  match locals with
  | [] =>
    let msg := s!"cannot prove contract `{ctx.formatVal targetPred}`"
    .error (FunError.elabError loc msg)
  | b :: rest =>
    match b.ty with
    | .isTrue predVal => do
      let ok <- ctx.convVal loc .boolTy targetPred predVal
      if ok then .ok (.var ix)
      else findProofAux ctx loc targetPred rest (ix + 1)
    | .sigma .many .zero _ sndCl => do
      let fstV <-
        match fstVal .many .zero b.val with
        | .ok v => .ok v
        | .error e => .error (FunError.elabError loc (toString e))
      let sndTy <- ctx.applyCl loc sndCl fstV
      match sndTy with
      | .isTrue predVal => do
        let ok <- ctx.convVal loc .boolTy targetPred predVal
        if ok then .ok (.snd .many .zero (.var ix))
        else findProofAux ctx loc targetPred rest (ix + 1)
      | _ => findProofAux ctx loc targetPred rest (ix + 1)
    | _ => findProofAux ctx loc targetPred rest (ix + 1)

private def findProof (ctx : ElabCtx) (loc : Loc) (targetPred : Val) :
    Except FunError Term :=
  match targetPred with
  | .boolLit true => .ok .trueIntro
  | _ => findProofAux ctx loc targetPred ctx.locals 0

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

private def checkIsTrap (ctx : ElabCtx) (loc : Loc) (t : Term)
    (errMsg : String) : Except FunError Unit := do
  let tyVal <- ctx.evalTerm loc t
  let isTrap <- ctx.convVal loc .cap tyVal trapTyVal
  if !isTrap then
    .error (FunError.elabError loc errMsg)

mutual
  private def infer (ctx : ElabCtx) (expr : SExpr) :
      Except FunError InferRes :=
    match expr with
    | .num loc n =>
      if n > u64MaxNat then
        let msg := s!"integer literal {n} exceeds u64 maximum ({u64MaxNat})"
        .error (FunError.elabError loc msg)
      else
        .ok { term := .u64Lit (BitVec.ofNat 64 n), ty := .u64Ty }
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
      | .add =>
        let msg := "infix `+` is not enabled; use `wrapping_add`"
        .error (FunError.elabError loc msg)
      | .div => do
        let cl <- check ctx l .u64Ty
        let cr <- check ctx r .u64Ty
        let rVal <- ctx.evalTerm r.loc cr
        let proof <- findProof ctx loc (neZeroVal rVal)
        .ok { term := .divUnchecked cl cr proof, ty := .u64Ty }
      | .eq => do
        let cl <- check ctx l .u64Ty
        let cr <- check ctx r .u64Ty
        .ok { term := .primBin .eq cl cr, ty := .boolTy }
      | .ne => do
        let cl <- check ctx l .u64Ty
        let cr <- check ctx r .u64Ty
        .ok { term := .primBin .ne cl cr, ty := .boolTy }
      | .lt => do
        let cl <- check ctx l .u64Ty
        let cr <- check ctx r .u64Ty
        .ok { term := .primBin .lt cl cr, ty := .boolTy }
      | .le => do
        let cl <- check ctx l .u64Ty
        let cr <- check ctx r .u64Ty
        .ok { term := .primBin .le cl cr, ty := .boolTy }
      | .gt | .ge => do
        let cl <- check ctx l .u64Ty
        let ctx1 := ctx.pushParam "" .many .u64Ty false
        let cr <- check ctx1 r .u64Ty
        let coreOp := if op == .gt then CoreBinOp.lt else CoreBinOp.le
        let term := .letIn .many .u64Ty cl (.primBin coreOp cr (.var 0))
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
          let r0 <- check ctx a0 .u64Ty
          let r1 <- check ctx a1 .u64Ty
          .ok { term := .primBin binOp r0 r1, ty := .u64Ty }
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

  private def check (ctx : ElabCtx) (expr : SExpr) (expected : Val) :
      Except FunError Term :=
    match expr with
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
    | e => do
      let res <- infer ctx e
      coerceToExpected ctx e.loc res.term res.ty expected
  termination_by (sizeOf expr, (1 : Nat))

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
    Except FunError Unit :=
  match elabPureType ctx tyExpr with
  | .error _ =>
    .error (FunError.elabError tyExpr.loc "main return type must be `u64`")
  | .ok tyRes => do
    let isU64 <- ctx.convVal tyExpr.loc (.space 0) tyRes.val .u64Ty
    if isU64 then .ok ()
    else
      .error (FunError.elabError tyExpr.loc "main return type must be `u64`")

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
      if isMain then do
        checkMainRetType checked.ctx fn.retTy
        .ok { term := .u64Ty, val := .u64Ty : PureTypeRes }
      else
        elabPureType checked.ctx fn.retTy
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
