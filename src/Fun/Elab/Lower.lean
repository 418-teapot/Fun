module

public import Fun.Common.Error
public import Fun.Syntax.Surface
public import Fun.Runtime.IR

namespace Fun.Elab

open Fun.Common
open Fun.Syntax
open Fun.Runtime

private def u64MaxNat : Nat := 18446744073709551615

private inductive VarKind where
  | u64
  | trap (isImplicit : Bool)
  deriving BEq

private inductive VarLookup where
  | notFound
  | u64 (idx : Nat)
  | trap

private inductive TrapLookup where
  | notFound
  | trap
  | u64

private structure FuncEntry where
  name       : String
  id         : Nat
  valueArity : Nat
  needsTrap  : Bool

private def lookupVar (env : List (Prod String VarKind)) (name : String)
    (u64Idx : Nat := 0) : VarLookup :=
  match env with
  | [] => .notFound
  | (x, kind) :: rest =>
    if x == name then
      match kind with
      | .u64    => .u64 u64Idx
      | .trap _ => .trap
    else
      let nextIdx := match kind with | .u64 => u64Idx + 1 | .trap _ => u64Idx
      lookupVar rest name nextIdx

private def lookupTrapVar (env : List (Prod String VarKind))
    (name : String) : TrapLookup :=
  match env with
  | [] => .notFound
  | (x, kind) :: rest =>
    if x == name then
      match kind with
      | .trap _ => .trap
      | .u64    => .u64
    else
      lookupTrapVar rest name

private def activeImplicitTraps (env : List (Prod String VarKind))
    (seen : List String := []) : List String :=
  match env with
  | [] => []
  | (x, kind) :: rest =>
    if seen.contains x then
      activeImplicitTraps rest seen
    else
      let restTraps := activeImplicitTraps rest (x :: seen)
      match kind with
      | .trap true => x :: restTraps
      | _          => restTraps

private def lookupFunc (funcs : List FuncEntry) (name : String) :
    Option FuncEntry :=
  match funcs with
  | [] => none
  | entry :: rest =>
    if entry.name == name then some entry else lookupFunc rest name

private def preludeBinOp : String -> Option (Prod RBinOp Bool)
  | "wrapping_add" => some (.wrappingAdd, false)
  | "checked_add"  => some (.checkedAdd, true)
  | "checked_div"  => some (.checkedDiv, true)
  | _              => none

private def isPreludeFunc (name : String) : Bool :=
  (preludeBinOp name).isSome

private def checkU64Type (ty : SExpr) : Except FunError Unit :=
  match ty with
  | .var _ "u64" => .ok ()
  | _ =>
    .error (FunError.elabError ty.loc "only `u64` type is supported")

private def isTrapType : SExpr -> Bool
  | .var _ "Trap" => true
  | _             => false

private def checkTrapType (ty : SExpr) : Except FunError Unit :=
  if isTrapType ty then
    .ok ()
  else
    let msg := "only `Trap` type is supported for `using`"
    .error (FunError.elabError ty.loc msg)

private def checkMainRetType (ty : SExpr) : Except FunError Unit :=
  match ty with
  | .var _ "u64" => .ok ()
  | _ =>
    .error (FunError.elabError ty.loc "main return type must be `u64`")

private def paramRank : ParamKind -> Nat
  | .comptime => 0
  | .value    => 1
  | .using    => 2

private structure CheckedParams where
  ctx        : List (Prod String VarKind)
  valueArity : Nat
  needsTrap  : Bool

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
      | .comptime =>
        let msg := "`comptime` parameters are not enabled"
        .error (FunError.elabError p.loc msg)
      | .value =>
        checkU64Type p.ty
        let acc' : CheckedParams := {
          ctx := (p.name, .u64) :: acc.ctx
          valueArity := acc.valueArity + 1
          needsTrap := acc.needsTrap
        }
        checkParamsLoop rest rank (p.name :: seen) acc'
      | .using =>
        if acc.needsTrap then
          let msg := "function may declare at most one `using` `Trap` parameter"
          .error (FunError.elabError p.loc msg)
        else do
          checkTrapType p.ty
          let acc' : CheckedParams := {
            ctx := (p.name, .trap true) :: acc.ctx
            valueArity := acc.valueArity
            needsTrap := true
          }
          checkParamsLoop rest rank (p.name :: seen) acc'

private def checkParams (params : List SParam) :
    Except FunError CheckedParams :=
  checkParamsLoop params 0 [] { ctx := [], valueArity := 0, needsTrap := false }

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

private def resolveTrapExpr (env : List (Prod String VarKind))
    (expr : SExpr) : Except FunError Unit :=
  match expr with
  | .var loc name =>
    match lookupTrapVar env name with
    | .trap => .ok ()
    | .u64 =>
      let msg := s!"expected `Trap` capability, found `u64` variable `{name}`"
      .error (FunError.elabError loc msg)
    | .notFound =>
      .error (FunError.elabError loc s!"undefined variable `{name}`")
  | _ =>
    .error (FunError.elabError expr.loc "expected `Trap` capability variable")

private def resolveCallTrap (loc : Loc) (fnName : String)
    (env : List (Prod String VarKind)) (needsTrap : Bool)
    (usingArgs : List SCallArg) : Except FunError Unit :=
  if !needsTrap then
    match usingArgs with
    | [] => .ok ()
    | { loc := argLoc, .. } :: _ =>
      let msg := s!"unexpected `using` argument for pure function `{fnName}`"
      .error (FunError.elabError argLoc msg)
  else
    match usingArgs with
    | [] =>
      match activeImplicitTraps env with
      | [_] => .ok ()
      | [] =>
        let msg := s!"missing `Trap` capability for `{fnName}`"
        .error (FunError.elabError loc msg)
      | _ =>
        let msg :=
          s!"ambiguous implicit `Trap` capability for `{fnName}`; " ++
          "specify explicitly with `using <trap>`"
        .error (FunError.elabError loc msg)
    | [{ expr, .. }] => resolveTrapExpr env expr
    | _ :: { loc := extraLoc, .. } :: _ =>
      let msg := s!"too many `using` arguments for `{fnName}`"
      .error (FunError.elabError extraLoc msg)

mutual
  private def lowerExpr (funcs : List FuncEntry)
      (env : List (Prod String VarKind)) (expr : SExpr) :
      Except FunError RExpr :=
    match expr with
    | .num loc n =>
      if n > u64MaxNat then
        let msg := s!"integer literal {n} exceeds u64 maximum ({u64MaxNat})"
        .error (FunError.elabError loc msg)
      else
        .ok (.num (BitVec.ofNat 64 n))
    | .boolLit loc _ =>
      .error (FunError.elabError loc "boolean literals are not enabled")
    | .var loc name =>
      match lookupVar env name with
      | .u64 idx => .ok (.var idx)
      | .trap =>
        let msg := s!"cannot use `Trap` capability `{name}` as a `u64` value"
        .error (FunError.elabError loc msg)
      | .notFound =>
        .error (FunError.elabError loc s!"undefined variable `{name}`")
    | .letIn _ isUsing name ty val body => do
      if isUsing then
        checkTrapType ty
        resolveTrapExpr env val
        lowerExpr funcs ((name, .trap true) :: env) body
      else if isTrapType ty then
        resolveTrapExpr env val
        lowerExpr funcs ((name, .trap false) :: env) body
      else do
        checkU64Type ty
        let rVal <- lowerExpr funcs env val
        let rBody <- lowerExpr funcs ((name, .u64) :: env) body
        .ok (.letIn rVal rBody)
    | .bin loc .add _ _ =>
      let msg :=
        "infix `+` is not enabled; use `wrapping_add` or `checked_add`"
      .error (FunError.elabError loc msg)
    | .bin loc .div _ _ =>
      let msg := "infix `/` is not enabled; use `checked_div`"
      .error (FunError.elabError loc msg)
    | .call loc name args =>
      match preludeBinOp name with
      | some (op, needsTrap) => do
        let (valCount, usingArgs) <- splitCallArgs args false 0 []
        if valCount != 2 then
          let msg :=
            s!"function `{name}` expects 2 argument(s), got {valCount}"
          .error (FunError.elabError loc msg)
        else do
          resolveCallTrap loc name env needsTrap usingArgs
          let rArgs <- lowerArgs funcs env args
          match rArgs with
          | [r0, r1] => .ok (.bin op r0 r1)
          | _ => .error (FunError.elabError loc "internal lowering error")
      | none =>
        match lookupFunc funcs name with
        | none =>
          let msg := s!"unknown or forward-referenced function `{name}`"
          .error (FunError.elabError loc msg)
        | some fnEntry => do
          let (valCount, usingArgs) <- splitCallArgs args false 0 []
          if valCount != fnEntry.valueArity then
            let msg :=
              s!"function `{name}` expects {fnEntry.valueArity} " ++
              s!"argument(s), got {valCount}"
            .error (FunError.elabError loc msg)
          else do
            resolveCallTrap loc name env fnEntry.needsTrap usingArgs
            let rArgs <- lowerArgs funcs env args
            .ok (.call fnEntry.id rArgs)
  termination_by sizeOf expr

  private def lowerArgs (funcs : List FuncEntry)
      (env : List (Prod String VarKind)) (args : List SCallArg) :
      Except FunError (List RExpr) :=
    match args with
    | [] => .ok []
    | { isUsing, expr, .. } :: rest => do
      if isUsing then
        lowerArgs funcs env rest
      else
        let ra <- lowerExpr funcs env expr
        let rRest <- lowerArgs funcs env rest
        .ok (ra :: rRest)
  termination_by sizeOf args
end

private def lowerFuncs (funcs : List SFunc) (idx : Nat)
    (funcEnv : List FuncEntry) (seenNames : List String)
    (acc : Array RFunc) : Except FunError RProgram :=
  match funcs with
  | [] =>
    let msg := "program must contain at least one function"
    .error (FunError.elabError Loc.start msg)
  | [lastFn] => do
    if seenNames.contains lastFn.name then
      let msg := s!"duplicate function name `{lastFn.name}`"
      .error (FunError.elabError lastFn.loc msg)
    else if isPreludeFunc lastFn.name then
      let msg := s!"cannot redefine built-in function `{lastFn.name}`"
      .error (FunError.elabError lastFn.loc msg)
    else if lastFn.name != "main" then
      let msg :=
        s!"last top-level function must be `main`, found `{lastFn.name}`"
      .error (FunError.elabError lastFn.loc msg)
    else do
      let checked <- checkParams lastFn.params
      if checked.valueArity != 0 then
        let msg := "`main` must take zero value parameters"
        .error (FunError.elabError lastFn.loc msg)
      else if lastFn.isExposed && checked.needsTrap then
        let msg := "`expose` cannot be used on a function requiring `Trap`"
        .error (FunError.elabError lastFn.loc msg)
      else do
        checkMainRetType lastFn.retTy
        let body <- lowerExpr funcEnv checked.ctx lastFn.body
        let rMain : RFunc := { arity := 0, body }
        .ok { funcs := acc.push rMain, mainId := idx }
  | fn :: rest => do
    if seenNames.contains fn.name then
      .error (FunError.elabError fn.loc s!"duplicate function name `{fn.name}`")
    else if isPreludeFunc fn.name then
      let msg := s!"cannot redefine built-in function `{fn.name}`"
      .error (FunError.elabError fn.loc msg)
    else if fn.name == "main" then
      let msg := "`main` must be the last top-level function"
      .error (FunError.elabError fn.loc msg)
    else do
      let checked <- checkParams fn.params
      if fn.isExposed && checked.needsTrap then
        let msg := "`expose` cannot be used on a function requiring `Trap`"
        .error (FunError.elabError fn.loc msg)
      else do
        checkU64Type fn.retTy
        let body <- lowerExpr funcEnv checked.ctx fn.body
        let rFn : RFunc := { arity := checked.valueArity, body }
        let entry : FuncEntry := {
          name := fn.name
          id := idx
          valueArity := checked.valueArity
          needsTrap := checked.needsTrap
        }
        lowerFuncs rest (idx + 1) (entry :: funcEnv) (fn.name :: seenNames)
          (acc.push rFn)

/-- Enforces `targetId < fid` (no forward calls), trailing `main` with zero
    value parameters, capability-based `Trap` resolution, and de Bruijn
    indexing over erased `Trap` bindings. -/
public def lowerProgram (prog : SProgram) : Except FunError RProgram :=
  lowerFuncs prog.funcs 0 [] [] #[]

end Fun.Elab
