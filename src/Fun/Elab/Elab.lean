module

public import Fun.Common.Error
public import Fun.Syntax.Surface
public import Fun.Core.Syntax
import Fun.Elab.Context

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

private def splitCallArgs (args : List SCallArg) (seenUsing : Bool)
    (valCount : Nat) (usingAcc : List SCallArg) :
    Except FunError (Prod Nat (List SCallArg)) :=
  match args with
  | [] => .ok (valCount, usingAcc.reverse)
  | a :: rest =>
    match a with
    | { loc, isUsing, .. } =>
      if isUsing then
        splitCallArgs rest true valCount (a :: usingAcc)
      else if seenUsing then
        let msg := "positional arguments must precede `using` arguments"
        .error (FunError.elabError loc msg)
      else
        splitCallArgs rest false (valCount + 1) usingAcc

private def preludeTypeVal : String -> Option (Prod Term Val)
  | "Type" => some (.space 0, .space 1)
  | "u64"  => some (.u64Ty, .space 0)
  | "bool" => some (.boolTy, .space 0)
  | "Trap" => some (.capRef 0, .cap)
  | _      => none

private def lookupVarType (ctx : ElabCtx) (loc : Loc) (name : String) :
    Except FunError (Prod Term Val) :=
  match ctx.lookupLocal name with
  | some (ix, b) =>
    if !ctx.inType && b.mult == .zero then
      let msg :=
        s!"cannot use `comptime` variable `{name}` in runtime expression"
      .error (FunError.elabError loc msg)
    else if ctx.inType && b.isCap then
      let msg :=
        s!"cannot use capability `{name}` in type or `comptime` position"
      .error (FunError.elabError loc msg)
    else
      .ok (.var ix, b.ty)
  | none =>
    match preludeTypeVal name with
    | some pair =>
      if ctx.inType then .ok pair
      else
        let msg := s!"cannot use type `{name}` as a runtime value"
        .error (FunError.elabError loc msg)
    | none =>
      .error (FunError.elabError loc s!"undefined variable `{name}`")

private def bindTrapLet (ctx : ElabCtx) (name : String) (val : SExpr)
    (isImplicit : Bool) : Except FunError (Prod ElabCtx (Prod Term Term)) := do
  let trapIx <- ctx.resolveTrapExpr val
  let trapVal :=
    match ctx.locals[trapIx]? with
    | some b => b.val
    | none   => .neu (.var ctx.lvl)
  let ctx' := ctx.pushLocal name .many (.capRef 0) trapVal isImplicit true
  .ok (ctx', .capRef 0, .var trapIx)

mutual
  private def infer (ctx : ElabCtx) (expr : SExpr) :
      Except FunError (Prod Term Val) :=
    match expr with
    | .num loc n =>
      if n > u64MaxNat then
        let msg := s!"integer literal {n} exceeds u64 maximum ({u64MaxNat})"
        .error (FunError.elabError loc msg)
      else
        .ok (.u64Lit (BitVec.ofNat 64 n), .u64Ty)
    | .boolLit _ b =>
      .ok (.boolLit b, .boolTy)
    | .var loc name =>
      lookupVarType ctx loc name
    | .not _ e => do
      let ce <- check ctx e .boolTy
      .ok (.boolRec .boolTy ce (.boolLit false) (.boolLit true), .boolTy)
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
        .ok (.primBin .eq cl cr none, .boolTy)
      | .ne => do
        let cl <- check ctx l .u64Ty
        let cr <- check ctx r .u64Ty
        .ok (.primBin .ne cl cr none, .boolTy)
      | .lt => do
        let cl <- check ctx l .u64Ty
        let cr <- check ctx r .u64Ty
        .ok (.primBin .lt cl cr none, .boolTy)
      | .le => do
        let cl <- check ctx l .u64Ty
        let cr <- check ctx r .u64Ty
        .ok (.primBin .le cl cr none, .boolTy)
      | .gt | .ge => do
        let cl <- check ctx l .u64Ty
        let lv <- ctx.evalTerm l.loc cl
        let ctx1 := ctx.pushLocal "" .many .u64Ty lv false false
        let cr <- check ctx1 r .u64Ty
        let coreOp := if op == .gt then CoreBinOp.lt else CoreBinOp.le
        .ok (.letIn .many .u64Ty cl (.primBin coreOp cr (.var 0) none), .boolTy)
      | .and => do
        let cl <- check ctx l .boolTy
        let cr <- check ctx r .boolTy
        .ok (.boolRec .boolTy cl cr (.boolLit false), .boolTy)
      | .or => do
        let cl <- check ctx l .boolTy
        let cr <- check ctx r .boolTy
        .ok (.boolRec .boolTy cl (.boolLit true) cr, .boolTy)
    | .ifExpr loc cond thenBranch elseBranch => do
      let cCond <- check ctx cond .boolTy
      let (cThen, tyVal) <- infer ctx thenBranch
      match tyVal with
      | .cap | .capRef _ =>
        let msg := "capability type cannot be returned from `if`"
        .error (FunError.elabError loc msg)
      | _ => do
        let cElse <- check ctx elseBranch tyVal
        let motive <- ctx.quoteVal loc (ctx.lvl + 1) tyVal
        .ok (.boolRec motive cCond cThen cElse, tyVal)
    | .letIn _ isUsing name ty val body => do
      let (ctx', tyTerm, cVal) <- elabLetHeader ctx isUsing name ty val
      let (cBody, bodyTy) <- infer ctx' body
      .ok (.letIn .many tyTerm cVal cBody, bodyTy)
    | .call loc name args =>
      match preludeBinOp name with
      | some (op, needsTrap) => do
        let (valCount, usingArgs) <- splitCallArgs args false 0 []
        if valCount != 2 then
          let msg :=
            s!"function `{name}` expects 2 argument(s), got {valCount}"
          .error (FunError.elabError loc msg)
        else if ctx.inType && needsTrap then
          let msg :=
            s!"cannot call capability function `{name}` " ++
            "in type or `comptime` position"
          .error (FunError.elabError loc msg)
        else do
          let trapOpt <- ctx.resolveCallTrap loc name needsTrap usingArgs
          let cArgs <- checkPreludeArgs ctx args
          match cArgs with
          | [r0, r1] => .ok (.primBin op r0 r1 (trapOpt.map Term.var), .u64Ty)
          | _ => .error (FunError.elabError loc "internal elaboration error")
      | none =>
        match ctx.lookupFuncMeta name with
        | none =>
          let msg := s!"unknown or forward-referenced function `{name}`"
          .error (FunError.elabError loc msg)
        | some fnMeta => do
          if ctx.inType && fnMeta.needsTrap then
            let msg :=
              s!"cannot call capability function `{name}` " ++
              "in type or `comptime` position"
            .error (FunError.elabError loc msg)
          else do
            let (valCount, usingArgs) <- splitCallArgs args false 0 []
            let expectedPos := fnMeta.comptimeCount + fnMeta.valueCount
            if valCount != expectedPos then
              let msg :=
                s!"function `{name}` expects {expectedPos} " ++
                s!"argument(s), got {valCount}"
              .error (FunError.elabError loc msg)
            else do
              let trapOpt <-
                ctx.resolveCallTrap loc name fnMeta.needsTrap usingArgs
              match ctx.prog.defs[fnMeta.id]? with
              | none =>
                .error (FunError.elabError loc "internal missing function def")
              | some fnDef => do
                let posParams := fnDef.params.take expectedPos
                let (posArgs, callEnv) <-
                  checkUserCallArgs ctx loc name args posParams [] []
                let (allArgs, finalEnv) :=
                  match trapOpt with
                  | none => (posArgs, callEnv)
                  | some trapIx =>
                    let trapVal :=
                      match ctx.locals[trapIx]? with
                      | some b => b.val
                      | none   => .neu (.var 0)
                    (posArgs ++ [.var trapIx], trapVal :: callEnv)
                let retVal <- ctx.evalInEnv loc finalEnv fnDef.retTy
                .ok (appSpine (.defRef fnMeta.id) allArgs, retVal)
  termination_by (sizeOf expr, (0 : Nat))

  private def elabTrapType (ctx : ElabCtx) (tyExpr : SExpr) :
      Except FunError Unit := do
    match infer { ctx with inType := true } tyExpr with
    | .error _ =>
      let msg := "only `Trap` type is supported for `using`"
      .error (FunError.elabError tyExpr.loc msg)
    | .ok (t, u) =>
      let isCap <- ctx.convVal tyExpr.loc (.space 1) u .cap
      if !isCap then
        let msg := "only `Trap` type is supported for `using`"
        .error (FunError.elabError tyExpr.loc msg)
      else do
        let tyVal <- ctx.evalTerm tyExpr.loc t
        let isTrap <- ctx.convVal tyExpr.loc .cap tyVal (.capRef 0)
        if isTrap then .ok ()
        else
          let msg := "only `Trap` type is supported for `using`"
          .error (FunError.elabError tyExpr.loc msg)
  termination_by (sizeOf tyExpr, (1 : Nat))

  private def elabLetType (ctx : ElabCtx) (tyExpr : SExpr) :
      Except FunError (Prod Term (Prod Val Bool)) := do
    let (t, u) <- infer { ctx with inType := true } tyExpr
    let isSpace0 <- ctx.convVal tyExpr.loc (.space 1) u (.space 0)
    if isSpace0 then do
      let tyVal <- ctx.evalTerm tyExpr.loc t
      .ok (t, tyVal, false)
    else do
      let isCap <- ctx.convVal tyExpr.loc (.space 1) u .cap
      if isCap then do
        let tyVal <- ctx.evalTerm tyExpr.loc t
        let isTrap <- ctx.convVal tyExpr.loc .cap tyVal (.capRef 0)
        if isTrap then .ok (.capRef 0, .capRef 0, true)
        else
          let msg := "only `Trap` capability type is supported"
          .error (FunError.elabError tyExpr.loc msg)
      else
        let msg :=
          s!"invalid `let` type annotation; expected type in `Type` or " ++
          s!"`Trap`, got `{ctx.formatVal u}`"
        .error (FunError.elabError tyExpr.loc msg)
  termination_by (sizeOf tyExpr, (1 : Nat))

  private def elabLetHeader (ctx : ElabCtx) (isUsing : Bool) (name : String)
      (ty val : SExpr) : Except FunError (Prod ElabCtx (Prod Term Term)) := do
    have _hTy : 0 < sizeOf ty := by cases ty <;> simp <;> omega
    have _hVal : 0 < sizeOf val := by cases val <;> simp <;> omega
    if isUsing then
      elabTrapType ctx ty
      bindTrapLet ctx name val true
    else do
      let (tyTerm, tyVal, isCap) <- elabLetType ctx ty
      if isCap then
        bindTrapLet ctx name val false
      else do
        let cVal <- check ctx val tyVal
        let valSem <- ctx.evalTerm val.loc cVal
        let ctx' := ctx.pushLocal name .many tyVal valSem false false
        .ok (ctx', tyTerm, cVal)
  termination_by (sizeOf ty + sizeOf val, (0 : Nat))

  private def check (ctx : ElabCtx) (expr : SExpr) (expected : Val) :
      Except FunError Term :=
    match expr with
    | .letIn _ isUsing name ty val body => do
      let (ctx', tyTerm, cVal) <- elabLetHeader ctx isUsing name ty val
      let cBody <- check ctx' body expected
      .ok (.letIn .many tyTerm cVal cBody)
    | .ifExpr loc cond thenBranch elseBranch => do
      match expected with
      | .cap | .capRef _ =>
        let msg := "capability type cannot be returned from `if`"
        .error (FunError.elabError loc msg)
      | _ => do
        let cCond <- check ctx cond .boolTy
        let cThen <- check ctx thenBranch expected
        let cElse <- check ctx elseBranch expected
        let motive <- ctx.quoteVal loc (ctx.lvl + 1) expected
        .ok (.boolRec motive cCond cThen cElse)
    | e => do
      let (cTerm, actual) <- infer ctx e
      let u := universeForType expected
      let ok <- ctx.convVal e.loc u expected actual
      if ok then
        .ok cTerm
      else
        let msg :=
          s!"type mismatch: expected `{ctx.formatVal expected}`, " ++
          s!"got `{ctx.formatVal actual}`"
        .error (FunError.elabError e.loc msg)
  termination_by (sizeOf expr, (1 : Nat))

  private def checkPreludeArgs (ctx : ElabCtx) (args : List SCallArg) :
      Except FunError (List Term) :=
    match args with
    | [] => .ok []
    | { isUsing, expr, .. } :: rest => do
      if isUsing then
        checkPreludeArgs ctx rest
      else do
        let rArg <- check ctx expr .u64Ty
        let rRest <- checkPreludeArgs ctx rest
        .ok (rArg :: rRest)
  termination_by (sizeOf args, (0 : Nat))

  private def checkUserCallArgs (ctx : ElabCtx) (loc : Loc) (fnName : String)
      (args : List SCallArg) (params : List CParam) (callEnv : List Val)
      (accArgs : List Term) :
      Except FunError (Prod (List Term) (List Val)) :=
    match args with
    | [] =>
      match params with
      | [] => .ok (accArgs.reverse, callEnv)
      | _ =>
        .error (FunError.elabError loc s!"missing arguments for `{fnName}`")
    | { loc := argLoc, isUsing, expr } :: rest =>
      if isUsing then
        checkUserCallArgs ctx loc fnName rest params callEnv accArgs
      else
        match params with
        | [] =>
          let msg := s!"too many arguments for `{fnName}`"
          .error (FunError.elabError argLoc msg)
        | p :: pRest => do
          let expectedParamTy <- ctx.evalInEnv argLoc callEnv p.ty
          let argCtx :=
            if p.mult == .zero then { ctx with inType := true } else ctx
          let cArg <- check argCtx expr expectedParamTy
          let vArg <- ctx.evalTerm argLoc cArg
          checkUserCallArgs ctx loc fnName rest pRest (vArg :: callEnv)
            (cArg :: accArgs)
  termination_by (sizeOf args, (0 : Nat))
end

private def elabPureType (ctx : ElabCtx) (tyExpr : SExpr) :
    Except FunError (Prod Term Val) := do
  let (t, u) <- infer { ctx with inType := true } tyExpr
  let isSpace0 <- ctx.convVal tyExpr.loc (.space 1) u (.space 0)
  if !isSpace0 then
    let msg :=
      s!"expected type in `Type`, got value of type `{ctx.formatVal u}`"
    .error (FunError.elabError tyExpr.loc msg)
  else do
    let tyVal <- ctx.evalTerm tyExpr.loc t
    .ok (t, tyVal)

private def elabComptimeParamType (ctx : ElabCtx) (tyExpr : SExpr) :
    Except FunError (Prod Term Val) := do
  let (t, u) <- infer { ctx with inType := true } tyExpr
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
    else do
      let tyVal <- ctx.evalTerm tyExpr.loc t
      .ok (t, tyVal)

private structure CheckedParams where
  ctx           : ElabCtx
  cParams       : Array CParam
  comptimeCount : Nat
  valueCount    : Nat
  needsTrap     : Bool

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
        let (tyTerm, tyVal) <- elabComptimeParamType acc.ctx p.ty
        let ctx' := acc.ctx.pushParam p.name .zero tyVal false false
        let acc' : CheckedParams := {
          ctx := ctx'
          cParams := acc.cParams.push { mult := .zero, ty := tyTerm }
          comptimeCount := acc.comptimeCount + 1
          valueCount := acc.valueCount
          needsTrap := acc.needsTrap
        }
        checkParamsLoop rest rank (p.name :: seen) acc'
      | .value => do
        let (tyTerm, tyVal) <- elabPureType acc.ctx p.ty
        let ctx' := acc.ctx.pushParam p.name .many tyVal false false
        let acc' : CheckedParams := {
          ctx := ctx'
          cParams := acc.cParams.push { mult := .many, ty := tyTerm }
          comptimeCount := acc.comptimeCount
          valueCount := acc.valueCount + 1
          needsTrap := acc.needsTrap
        }
        checkParamsLoop rest rank (p.name :: seen) acc'
      | .using =>
        if acc.needsTrap then
          let msg := "function may declare at most one `using` `Trap` parameter"
          .error (FunError.elabError p.loc msg)
        else do
          elabTrapType acc.ctx p.ty
          let ctx' := acc.ctx.pushParam p.name .many (.capRef 0) true true
          let acc' : CheckedParams := {
            ctx := ctx'
            cParams := acc.cParams.push { mult := .many, ty := .capRef 0 }
            comptimeCount := acc.comptimeCount
            valueCount := acc.valueCount
            needsTrap := true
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
    needsTrap := false
  }

private def checkMainRetType (ctx : ElabCtx) (tyExpr : SExpr) :
    Except FunError Unit :=
  match elabPureType ctx tyExpr with
  | .error _ =>
    .error (FunError.elabError tyExpr.loc "main return type must be `u64`")
  | .ok (_, tyVal) => do
    let isU64 <- ctx.convVal tyExpr.loc (.space 0) tyVal .u64Ty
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

private def elabFuncs (funcs : List SFunc) (idx : Nat) (ctx : ElabCtx)
    (seenNames : List String) : Except FunError CProgram :=
  match funcs with
  | [] =>
    let msg := "program must contain at least one function"
    .error (FunError.elabError Loc.start msg)
  | [lastFn] => do
    checkFuncHeader lastFn seenNames
    if lastFn.name != "main" then
      let msg :=
        s!"last top-level function must be `main`, found `{lastFn.name}`"
      .error (FunError.elabError lastFn.loc msg)
    else do
      let checked <- checkParams ctx lastFn.params
      if checked.valueCount != 0 then
        let msg := "`main` must take zero value parameters"
        .error (FunError.elabError lastFn.loc msg)
      else if checked.comptimeCount != 0 then
        let msg := "`main` must take zero `comptime` parameters"
        .error (FunError.elabError lastFn.loc msg)
      else if lastFn.isExposed && checked.needsTrap then
        let msg := "`expose` cannot be used on a function requiring `Trap`"
        .error (FunError.elabError lastFn.loc msg)
      else do
        checkMainRetType checked.ctx lastFn.retTy
        let body <- check checked.ctx lastFn.body .u64Ty
        let cMain : CDef := {
          name := lastFn.name
          isExposed := lastFn.isExposed
          piKind := if checked.needsTrap then .cap else .pure
          params := checked.cParams.toList
          retTy := .u64Ty
          body := body
        }
        .ok { ctx.prog with defs := ctx.prog.defs.push cMain, mainId := idx }
  | fn :: rest => do
    checkFuncHeader fn seenNames
    if fn.name == "main" then
      let msg := "`main` must be the last top-level function"
      .error (FunError.elabError fn.loc msg)
    else do
      let checked <- checkParams ctx fn.params
      if fn.isExposed && checked.needsTrap then
        let msg := "`expose` cannot be used on a function requiring `Trap`"
        .error (FunError.elabError fn.loc msg)
      else do
        let (retTerm, retVal) <- elabPureType checked.ctx fn.retTy
        let body <- check checked.ctx fn.body retVal
        let cDef : CDef := {
          name := fn.name
          isExposed := fn.isExposed
          piKind := if checked.needsTrap then .cap else .pure
          params := checked.cParams.toList
          retTy := retTerm
          body := body
        }
        let metaEntry : FuncMeta := {
          name := fn.name
          id := idx
          comptimeCount := checked.comptimeCount
          valueCount := checked.valueCount
          needsTrap := checked.needsTrap
        }
        let nextCtx : ElabCtx := {
          ctx with
          prog := { ctx.prog with defs := ctx.prog.defs.push cDef }
          funcMeta := metaEntry :: ctx.funcMeta
        }
        elabFuncs rest (idx + 1) nextCtx (fn.name :: seenNames)

/-- Bidirectional elaborator producing Core TT `CProgram` with dependent
    `comptime` parameters, capability isolation, and NbE conversion. -/
public def elaborateProgram (prog : SProgram) : Except FunError CProgram :=
  elabFuncs prog.funcs 0 ElabCtx.empty []

end Fun.Elab
