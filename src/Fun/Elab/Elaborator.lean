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

private def paramRank : ParamKind -> Nat
  | .comptime => 0
  | .value    => 1
  | .using    => 2

private structure InferRes where
  term : Term
  ty   : Val

private structure LetTypeRes where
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

private structure SplitCallArgs (bound : Nat) where
  posArgs   : List SExpr
  namedArgs : List NamedArg
  posSizeLe : sizeOf posArgs <= bound

private def splitCallArgs (args : List SCallArg) (seenNamed : Bool) :
    Except FunError (SplitCallArgs (sizeOf args)) :=
  match args with
  | [] =>
    .ok { posArgs := [], namedArgs := [], posSizeLe := Nat.le_refl _ }
  | { loc, name := some argName, expr } :: rest => do
    let res <- splitCallArgs rest true
    have hLe : sizeOf res.posArgs <=
        sizeOf ({ loc, name := some argName, expr } :: rest) := by
      have := res.posSizeLe
      simp only [sizeOf, List._sizeOf_1] at *
      omega
    .ok {
      posArgs := res.posArgs
      namedArgs := { loc, name := argName, expr } :: res.namedArgs
      posSizeLe := hLe
    }
  | { loc, name := none, expr } :: rest =>
    if seenNamed then
      let msg := "positional arguments must precede named arguments"
      .error (FunError.elabError loc msg)
    else do
      let res <- splitCallArgs rest false
      have hLe : sizeOf (expr :: res.posArgs) <=
          sizeOf ({ loc, name := none, expr } :: rest) := by
        have := res.posSizeLe
        simp only [sizeOf, List._sizeOf_1, SCallArg._sizeOf_1,
          SCallArg._sizeOf_2] at *
        omega
      .ok {
        posArgs := expr :: res.posArgs
        namedArgs := res.namedArgs
        posSizeLe := hLe
      }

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

private def bindTrapLet (ctx : ElabCtx) (name : String) (val : SExpr) :
    Except FunError LetHeaderRes := do
  let trapIx <- ctx.resolveTrapExpr val
  let trapVal := ctx.lookupLocalVal trapIx
  let ctx' := ctx.pushLocal name .many trapTyVal trapVal false true
  .ok { ctx := ctx', tyTerm := trapTyTerm, valTerm := .var trapIx }

private def rejectCapIfType (loc : Loc) : Val -> Except FunError Unit
  | .cap | .capRef _ =>
    let msg := "capability type cannot be returned from `if`"
    .error (FunError.elabError loc msg)
  | _ => .ok ()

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
        let msg :=
          "infix `+` is not enabled; use `wrapping_add` or `checked_add`"
        .error (FunError.elabError loc msg)
      | .div =>
        let msg := "infix `/` is not enabled; use `checked_div`"
        .error (FunError.elabError loc msg)
      | .eq => do
        let cl <- check ctx l .u64Ty
        let cr <- check ctx r .u64Ty
        .ok { term := .primBin .eq cl cr none, ty := .boolTy }
      | .ne => do
        let cl <- check ctx l .u64Ty
        let cr <- check ctx r .u64Ty
        .ok { term := .primBin .ne cl cr none, ty := .boolTy }
      | .lt => do
        let cl <- check ctx l .u64Ty
        let cr <- check ctx r .u64Ty
        .ok { term := .primBin .lt cl cr none, ty := .boolTy }
      | .le => do
        let cl <- check ctx l .u64Ty
        let cr <- check ctx r .u64Ty
        .ok { term := .primBin .le cl cr none, ty := .boolTy }
      | .gt | .ge => do
        let cl <- check ctx l .u64Ty
        let lv <- ctx.evalTerm l.loc cl
        let ctx1 := ctx.pushLocal "" .many .u64Ty lv false false
        let cr <- check ctx1 r .u64Ty
        let coreOp := if op == .gt then CoreBinOp.lt else CoreBinOp.le
        let term := .letIn .many .u64Ty cl (.primBin coreOp cr (.var 0) none)
        .ok { term, ty := .boolTy }
      | .and => do
        let cl <- check ctx l .boolTy
        let cr <- check ctx r .boolTy
        .ok { term := .boolRec .boolTy cl cr (.boolLit false), ty := .boolTy }
      | .or => do
        let cl <- check ctx l .boolTy
        let cr <- check ctx r .boolTy
        .ok { term := .boolRec .boolTy cl (.boolLit true) cr, ty := .boolTy }
    | .ifExpr loc cond thenBranch elseBranch => do
      let cCond <- check ctx cond .boolTy
      let thenRes <- infer ctx thenBranch
      rejectCapIfType loc thenRes.ty
      let cElse <- check ctx elseBranch thenRes.ty
      let motive <- ctx.quoteVal loc (ctx.lvl + 1) thenRes.ty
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
      | some binOp => do
        let split <- splitCallArgs args false
        let posCount := split.posArgs.length
        if posCount != 2 then
          let msg :=
            s!"function `{name}` expects 2 argument(s), got {posCount}"
          .error (FunError.elabError loc msg)
        else if ctx.inType && binOp.trapParam.isSome then
          let msg :=
            s!"cannot call capability function `{name}` " ++
            "in type or `comptime` position"
          .error (FunError.elabError loc msg)
        else do
          let trapOpt <-
            ctx.resolveCallTrap loc name binOp.trapParam split.namedArgs
          have _hPos := split.posSizeLe
          let cArgs <- checkPreludeArgs ctx split.posArgs
          match cArgs with
          | [r0, r1] =>
            let term := .primBin binOp.op r0 r1 (trapOpt.map Term.var)
            .ok { term, ty := .u64Ty }
          | _ => .error (FunError.elabError loc "internal elaboration error")
      | none =>
        match ctx.lookupFuncMeta name with
        | none =>
          let msg := s!"unknown or forward-referenced function `{name}`"
          .error (FunError.elabError loc msg)
        | some fnMeta => do
          if ctx.inType && fnMeta.trapParam.isSome then
            let msg :=
              s!"cannot call capability function `{name}` " ++
              "in type or `comptime` position"
            .error (FunError.elabError loc msg)
          else do
            let split <- splitCallArgs args false
            let posCount := split.posArgs.length
            let expectedPos := fnMeta.comptimeCount + fnMeta.valueCount
            if posCount != expectedPos then
              let msg :=
                s!"function `{name}` expects {expectedPos} " ++
                s!"argument(s), got {posCount}"
              .error (FunError.elabError loc msg)
            else do
              let trapOpt <-
                ctx.resolveCallTrap loc name fnMeta.trapParam split.namedArgs
              match ctx.prog.defs[fnMeta.id]? with
              | none =>
                .error (FunError.elabError loc "internal missing function def")
              | some fnDef => do
                let posParams := fnDef.params.take expectedPos
                have _hPos := split.posSizeLe
                let argsRes <-
                  checkUserCallArgs ctx loc name split.posArgs posParams [] []
                let finalCall : CallArgsRes :=
                  match trapOpt with
                  | none => argsRes
                  | some trapIx =>
                    let trapVal := ctx.lookupLocalVal trapIx
                    { args := argsRes.args ++ [.var trapIx]
                      env := trapVal :: argsRes.env }
                let retVal <- ctx.evalInEnv loc finalCall.env fnDef.retTy
                let term := appSpine (.defRef fnMeta.id) finalCall.args
                .ok { term, ty := retVal }
  termination_by (sizeOf expr, (0 : Nat))

  private def elabLetType (ctx : ElabCtx) (tyExpr : SExpr) :
      Except FunError LetTypeRes := do
    let res <- infer { ctx with inType := true } tyExpr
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
          s!"invalid `let` type annotation; expected type in `Type` or " ++
          s!"`Trap`, got `{ctx.formatVal res.ty}`"
        .error (FunError.elabError tyExpr.loc msg)
  termination_by (sizeOf tyExpr, (1 : Nat))

  private def elabLetHeader (ctx : ElabCtx) (name : String)
      (ty val : SExpr) : Except FunError LetHeaderRes := do
    have _hTy : 0 < sizeOf ty := by cases ty <;> simp <;> omega
    have _hVal : 0 < sizeOf val := by cases val <;> simp <;> omega
    let letTy <- elabLetType ctx ty
    if letTy.isCap then
      bindTrapLet ctx name val
    else do
      let cVal <- check ctx val letTy.ty
      let valSem <- ctx.evalTerm val.loc cVal
      let ctx' := ctx.pushLocal name .many letTy.ty valSem false false
      .ok { ctx := ctx', tyTerm := letTy.term, valTerm := cVal }
  termination_by (sizeOf ty + sizeOf val, (0 : Nat))

  private def check (ctx : ElabCtx) (expr : SExpr) (expected : Val) :
      Except FunError Term :=
    match expr with
    | .letIn _ name ty val body => do
      let hdr <- elabLetHeader ctx name ty val
      let cBody <- check hdr.ctx body expected
      .ok (.letIn .many hdr.tyTerm hdr.valTerm cBody)
    | .ifExpr loc cond thenBranch elseBranch => do
      rejectCapIfType loc expected
      let cCond <- check ctx cond .boolTy
      let cThen <- check ctx thenBranch expected
      let cElse <- check ctx elseBranch expected
      let motive <- ctx.quoteVal loc (ctx.lvl + 1) expected
      .ok (.boolRec motive cCond cThen cElse)
    | e => do
      let res <- infer ctx e
      let u := universeForType expected
      let ok <- ctx.convVal e.loc u expected res.ty
      if ok then
        .ok res.term
      else
        let msg :=
          s!"type mismatch: expected `{ctx.formatVal expected}`, " ++
          s!"got `{ctx.formatVal res.ty}`"
        .error (FunError.elabError e.loc msg)
  termination_by (sizeOf expr, (1 : Nat))

  private def checkPreludeArgs (ctx : ElabCtx) (posArgs : List SExpr) :
      Except FunError (List Term) :=
    match posArgs with
    | [] => .ok []
    | expr :: rest => do
      let rArg <- check ctx expr .u64Ty
      let rRest <- checkPreludeArgs ctx rest
      .ok (rArg :: rRest)
  termination_by (sizeOf posArgs, (0 : Nat))

  private def checkUserCallArgs (ctx : ElabCtx) (loc : Loc) (fnName : String)
      (posArgs : List SExpr) (params : List CParam) (callEnv : List Val)
      (accArgs : List Term) : Except FunError CallArgsRes :=
    match posArgs with
    | [] =>
      match params with
      | [] => .ok { args := accArgs.reverse, env := callEnv }
      | _ =>
        .error (FunError.elabError loc s!"missing arguments for `{fnName}`")
    | expr :: rest =>
      match params with
      | [] =>
        let msg := s!"too many arguments for `{fnName}`"
        .error (FunError.elabError expr.loc msg)
      | p :: pRest => do
        let expectedParamTy <- ctx.evalInEnv expr.loc callEnv p.ty
        let argCtx :=
          if p.mult == .zero then { ctx with inType := true } else ctx
        let cArg <- check argCtx expr expectedParamTy
        let vArg <- ctx.evalTerm expr.loc cArg
        checkUserCallArgs ctx loc fnName rest pRest (vArg :: callEnv)
          (cArg :: accArgs)
  termination_by (sizeOf posArgs, (0 : Nat))
end

private def evalTypeInCtx (ctx : ElabCtx) (tyExpr : SExpr)
    (checkUniv : Val -> Except FunError Unit) :
    Except FunError PureTypeRes := do
  let res <- infer { ctx with inType := true } tyExpr
  checkUniv res.ty
  let tyVal <- ctx.evalTerm tyExpr.loc res.term
  .ok { term := res.term, val := tyVal }

private def elabTrapType (ctx : ElabCtx) (tyExpr : SExpr) :
    Except FunError Unit := do
  let msg := "only `Trap` type is supported for `using`"
  let res <- match infer { ctx with inType := true } tyExpr with
    | .ok r => .ok r
    | .error _ => .error (FunError.elabError tyExpr.loc msg)
  let isCap <- ctx.convVal tyExpr.loc (.space 1) res.ty .cap
  if !isCap then
    .error (FunError.elabError tyExpr.loc msg)
  else
    checkIsTrap ctx tyExpr.loc res.term msg

private def elabPureType (ctx : ElabCtx) (tyExpr : SExpr) :
    Except FunError PureTypeRes :=
  evalTypeInCtx ctx tyExpr fun u => do
    let isSpace0 <- ctx.convVal tyExpr.loc (.space 1) u (.space 0)
    if !isSpace0 then
      let msg :=
        s!"expected type in `Type`, got value of type `{ctx.formatVal u}`"
      .error (FunError.elabError tyExpr.loc msg)

private def elabComptimeParamType (ctx : ElabCtx) (tyExpr : SExpr) :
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
  ctx           : ElabCtx
  cParams       : Array CParam
  comptimeCount : Nat
  valueCount    : Nat
  trapParam     : Option String

private def checkParamsLoop (params : List SParam) (minRank : Nat)
    (seen : List String) (acc : CheckedParams) :
    Except FunError CheckedParams :=
  match params with
  | [] => .ok acc
  | p :: rest => do
    let rank := paramRank p.kind
    if rank < minRank then
      let msg :=
        s!"parameter `{p.name}` is out of order; " ++
        "expected `comptime` -> value -> `using`"
      .error (FunError.elabError p.loc msg)
    else if seen.contains p.name then
      .error (FunError.elabError p.loc s!"duplicate parameter name `{p.name}`")
    else
      match p.kind with
      | .comptime => do
        let tyRes <- elabComptimeParamType acc.ctx p.ty
        let ctx' := acc.ctx.pushParam p.name .zero tyRes.val false false
        let acc' : CheckedParams := {
          ctx := ctx'
          cParams := acc.cParams.push { mult := .zero, ty := tyRes.term }
          comptimeCount := acc.comptimeCount + 1
          valueCount := acc.valueCount
          trapParam := acc.trapParam
        }
        checkParamsLoop rest rank (p.name :: seen) acc'
      | .value => do
        let tyRes <- elabPureType acc.ctx p.ty
        let ctx' := acc.ctx.pushParam p.name .many tyRes.val false false
        let acc' : CheckedParams := {
          ctx := ctx'
          cParams := acc.cParams.push { mult := .many, ty := tyRes.term }
          comptimeCount := acc.comptimeCount
          valueCount := acc.valueCount + 1
          trapParam := acc.trapParam
        }
        checkParamsLoop rest rank (p.name :: seen) acc'
      | .using =>
        if acc.trapParam.isSome then
          let msg := "function may declare at most one `using` `Trap` parameter"
          .error (FunError.elabError p.loc msg)
        else do
          elabTrapType acc.ctx p.ty
          let ctx' := acc.ctx.pushParam p.name .many trapTyVal true true
          let acc' : CheckedParams := {
            ctx := ctx'
            cParams := acc.cParams.push { mult := .many, ty := trapTyTerm }
            comptimeCount := acc.comptimeCount
            valueCount := acc.valueCount
            trapParam := some p.name
          }
          checkParamsLoop rest rank (p.name :: seen) acc'

private def checkParams (baseCtx : ElabCtx) (params : List SParam) :
    Except FunError CheckedParams :=
  let cleanCtx := { baseCtx with locals := [], lvl := 0, inType := false }
  checkParamsLoop params 0 [] {
    ctx := cleanCtx
    cParams := #[]
    comptimeCount := 0
    valueCount := 0
    trapParam := none
  }

private def checkMainRetType (ctx : ElabCtx) (tyExpr : SExpr) :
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
  if checked.valueCount != 0 then
    .error (FunError.elabError loc "`main` must take zero value parameters")
  else if checked.comptimeCount != 0 then
    .error (FunError.elabError loc
      "`main` must take zero `comptime` parameters")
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
  if unfold && checked.trapParam.isSome then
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
      piKind := if checked.trapParam.isSome then .cap else .pure
      params := checked.cParams.toList
      retTy := ret.term
      body := body
    }
    let funcMeta : FuncMeta := {
      name := fn.name
      id := idx
      comptimeCount := checked.comptimeCount
      valueCount := checked.valueCount
      trapParam := checked.trapParam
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
