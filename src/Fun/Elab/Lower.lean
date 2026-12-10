module

public import Fun.Common.Error
public import Fun.Syntax.Surface
public import Fun.Runtime.IR

namespace Fun.Elab

open Fun.Common
open Fun.Syntax
open Fun.Runtime

private def u64MaxNat : Nat := 18446744073709551615

private def lookupVar (ctx : List String) (name : String) (idx : Nat := 0) :
    Option Nat :=
  match ctx with
  | [] => none
  | x :: rest => if x == name then some idx else lookupVar rest name (idx + 1)

private def lookupFunc (funcs : List (Prod String (Prod Nat Nat)))
    (name : String) : Option (Prod Nat Nat) :=
  match funcs with
  | [] => none
  | (fnName, id, arity) :: rest =>
    if fnName == name then some (id, arity) else lookupFunc rest name

private def checkU64Type (ty : SExpr) : Except FunError Unit :=
  match ty with
  | .var _ "u64" => .ok ()
  | _ =>
    .error (FunError.elabError ty.loc "only `u64` type is supported in M1-S1")

private def checkMainRetType (ty : SExpr) : Except FunError Unit :=
  match ty with
  | .var _ "u64" => .ok ()
  | .call _ "Comp" [.var _ "Trap", .var _ "u64"] => .ok ()
  | _ =>
    let msg := "main return type must be `u64` or `Comp(Trap, u64)`"
    .error (FunError.elabError ty.loc msg)

private def checkParams (params : List SParam) (seen : List String)
    (ctx : List String) : Except FunError (List String) :=
  match params with
  | [] => .ok ctx
  | p :: rest => do
    if seen.contains p.name then
      .error (FunError.elabError p.loc s!"duplicate parameter name `{p.name}`")
    else
      checkU64Type p.ty
      checkParams rest (p.name :: seen) (p.name :: ctx)

private def lowerBinOp : BinOp -> RBinOp
  | .add => .add
  | .div => .div

mutual
  private def lowerExpr (funcs : List (Prod String (Prod Nat Nat)))
      (ctx : List String) (expr : SExpr) : Except FunError RExpr :=
    match expr with
    | .num loc n =>
      if n > u64MaxNat then
        let msg := s!"integer literal {n} exceeds u64 maximum ({u64MaxNat})"
        .error (FunError.elabError loc msg)
      else
        .ok (.num (BitVec.ofNat 64 n))
    | .boolLit loc _ =>
      let msg := "boolean literals are not enabled in M1-S1"
      .error (FunError.elabError loc msg)
    | .tokenNew loc =>
      .error (FunError.elabError loc "`Token::new()` is not enabled in M1-S1")
    | .var loc name =>
      match lookupVar ctx name with
      | some idx => .ok (.var idx)
      | none => .error (FunError.elabError loc s!"undefined variable `{name}`")
    | .letIn _ name ty val body => do
      checkU64Type ty
      let rVal <- lowerExpr funcs ctx val
      let rBody <- lowerExpr funcs (name :: ctx) body
      .ok (.letIn rVal rBody)
    | .bin _ op l r => do
      let rl <- lowerExpr funcs ctx l
      let rr <- lowerExpr funcs ctx r
      .ok (.bin (lowerBinOp op) rl rr)
    | .call loc name args =>
      if name == "consume" then
        .error (FunError.elabError loc "`consume` is not enabled in M1-S1")
      else if name == "Comp" then
        let msg := "`Comp` cannot be called in expression position in M1-S1"
        .error (FunError.elabError loc msg)
      else
        match lookupFunc funcs name with
        | none =>
          let msg := s!"unknown or forward-referenced function `{name}`"
          .error (FunError.elabError loc msg)
        | some (funcId, arity) =>
          if args.length != arity then
            let msg :=
              s!"function `{name}` expects {arity} argument(s), " ++
              s!"got {args.length}"
            .error (FunError.elabError loc msg)
          else do
            let rArgs <- lowerArgs funcs ctx args
            .ok (.call funcId rArgs)

  private def lowerArgs (funcs : List (Prod String (Prod Nat Nat)))
      (ctx : List String) (args : List SExpr) : Except FunError (List RExpr) :=
    match args with
    | [] => .ok []
    | a :: rest => do
      let ra <- lowerExpr funcs ctx a
      let rRest <- lowerArgs funcs ctx rest
      .ok (ra :: rRest)
end

private def lowerFuncs (funcs : List SFunc) (idx : Nat)
    (funcEnv : List (Prod String (Prod Nat Nat))) (seenNames : List String)
    (acc : Array RFunc) : Except FunError RProgram :=
  match funcs with
  | [] =>
    let msg := "program must contain at least one function"
    .error (FunError.elabError Loc.start msg)
  | [lastFn] => do
    if seenNames.contains lastFn.name then
      let msg := s!"duplicate function name `{lastFn.name}`"
      .error (FunError.elabError lastFn.loc msg)
    else if lastFn.name != "main" then
      let msg :=
        s!"last top-level function must be `main`, found `{lastFn.name}`"
      .error (FunError.elabError lastFn.loc msg)
    else if !lastFn.params.isEmpty then
      .error (FunError.elabError lastFn.loc "`main` must take zero parameters")
    else do
      checkMainRetType lastFn.retTy
      let body <- lowerExpr funcEnv [] lastFn.body
      let rMain : RFunc := { arity := 0, body }
      .ok { funcs := acc.push rMain, mainId := idx }
  | fn :: rest => do
    if seenNames.contains fn.name then
      .error (FunError.elabError fn.loc s!"duplicate function name `{fn.name}`")
    else if fn.name == "main" then
      let msg := "`main` must be the last top-level function"
      .error (FunError.elabError fn.loc msg)
    else do
      let ctx <- checkParams fn.params [] []
      checkU64Type fn.retTy
      let body <- lowerExpr funcEnv ctx fn.body
      let rFn : RFunc := { arity := fn.params.length, body }
      lowerFuncs rest (idx + 1) ((fn.name, idx, fn.params.length) :: funcEnv)
        (fn.name :: seenNames) (acc.push rFn)

/-- Enforces `targetId < fid` (no forward calls), zero-arg trailing `main`,
    and reversed parameter contexts matching de Bruijn indices. -/
public def lowerProgram (prog : SProgram) : Except FunError RProgram :=
  lowerFuncs prog.funcs 0 [] [] #[]

end Fun.Elab
