module

public import Fun.Common.Loc

namespace Fun.Syntax

open Fun.Common

public inductive BinOp where
  | add
  | sub
  | mul
  | div
  | rem
  | eq
  | ne
  | lt
  | le
  | gt
  | ge
  | and
  | or
  deriving Repr, BEq, DecidableEq

namespace BinOp

@[expose] public def dump : BinOp -> String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .rem => "%"
  | .eq  => "=="
  | .ne  => "!="
  | .lt  => "<"
  | .le  => "<="
  | .gt  => ">"
  | .ge  => ">="
  | .and => "&&"
  | .or  => "||"

end BinOp

mutual
  /-- Surface AST types and expressions (no hardcoded built-in types). -/
  public inductive SType where
    | expr   (expr : SExpr)
    | refine (loc : Loc) (binder : Option String) (base : SType) (pred : SExpr)
    deriving Repr, BEq

  public inductive SExpr where
    | num        (loc : Loc) (value : Int)
    | boolLit    (loc : Loc) (value : Bool)
    | unitLit    (loc : Loc)
    | var        (loc : Loc) (name : String)
    | letIn      (loc : Loc) (name : String) (ty : SType)
        (value body : SExpr)
    | seq        (loc : Loc) (first rest : SExpr)
    | bin        (loc : Loc) (op : BinOp) (left right : SExpr)
    | not        (loc : Loc) (expr : SExpr)
    | ifExpr     (loc : Loc) (cond thenBranch elseBranch : SExpr)
    | call       (loc : Loc) (name : String) (args : List SExpr)
    | methodCall (loc : Loc) (target : SExpr) (method : String)
        (args : List SExpr)
    | proj       (loc : Loc) (target : SExpr) (index : Nat)
    deriving Repr, BEq
end

@[expose] public def SExpr.loc : SExpr -> Loc
  | .num l _            => l
  | .boolLit l _        => l
  | .unitLit l          => l
  | .var l _            => l
  | .letIn l _ _ _ _    => l
  | .seq l _ _          => l
  | .bin l _ _ _        => l
  | .not l _            => l
  | .ifExpr l _ _ _     => l
  | .call l _ _         => l
  | .methodCall l _ _ _ => l
  | .proj l _ _         => l

@[expose] public def SType.loc : SType -> Loc
  | .expr e         => e.loc
  | .refine l _ _ _ => l

mutual
  public def SType.dump : SType -> String
    | .expr e => SExpr.dump e
    | .refine _ none base pred =>
      s!"(refine {SType.dump base} {SExpr.dump pred})"
    | .refine _ (some name) base pred =>
      s!"(refine {name} {SType.dump base} {SExpr.dump pred})"
  termination_by t => sizeOf t

  public def SExpr.dump : SExpr -> String
    | .num _ v => s!"(num {v})"
    | .boolLit _ b => s!"(bool {b})"
    | .unitLit _ => "()"
    | .var _ name => s!"(var {name})"
    | .letIn _ name ty val body =>
      s!"(let {name} {SType.dump ty} {SExpr.dump val} {SExpr.dump body})"
    | .seq _ first rest =>
      s!"(seq {SExpr.dump first} {SExpr.dump rest})"
    | .bin _ op l r =>
      s!"({op.dump} {SExpr.dump l} {SExpr.dump r})"
    | .not _ e =>
      s!"(! {SExpr.dump e})"
    | .ifExpr _ c t e =>
      s!"(if {SExpr.dump c} {SExpr.dump t} {SExpr.dump e})"
    | .call _ name args =>
      let argsStr := String.intercalate " " (SExpr.dumpList args)
      if argsStr.isEmpty then s!"(call {name})" else s!"(call {name} {argsStr})"
    | .methodCall _ target method args =>
      let argsStr := String.intercalate " " (SExpr.dumpList args)
      let tStr := SExpr.dump target
      if argsStr.isEmpty then s!"(mcall {tStr} {method})"
      else s!"(mcall {tStr} {method} {argsStr})"
    | .proj _ target idx =>
      s!"(proj {SExpr.dump target} {idx})"
  termination_by e => sizeOf e

  public def SExpr.dumpList : List SExpr -> List String
    | [] => []
    | a :: rest => SExpr.dump a :: SExpr.dumpList rest
  termination_by args => sizeOf args
end

public inductive SParam where
  | typed    (loc : Loc) (isComptime : Bool) (name : String) (ty : SType)
  | contract (loc : Loc) (pred : SExpr)
  deriving Repr, BEq

namespace SParam

public def dump : SParam -> String
  | .typed _ true name ty  => s!"(comptime-param {name} {ty.dump})"
  | .typed _ false name ty => s!"(param {name} {ty.dump})"
  | .contract _ pred       => s!"(where {pred.dump})"

end SParam

public structure SAttr where
  loc  : Loc
  name : String
  args : Option (List SExpr)
  deriving Repr, BEq

namespace SAttr

public def dump (a : SAttr) : String :=
  match a.args with
  | none => s!"({a.name})"
  | some [] => s!"({a.name} ())"
  | some args =>
    let argsStr := String.intercalate " " (SExpr.dumpList args)
    s!"({a.name} {argsStr})"

end SAttr

public structure SFunc where
  loc    : Loc
  attrs  : List SAttr
  name   : String
  params : List SParam
  retTy  : SType
  body   : SExpr
  deriving Repr, BEq

namespace SFunc

public def dump (f : SFunc) : String :=
  let paramsStr := String.intercalate " " (f.params.map SParam.dump)
  let funStr := s!"(fun {f.name} ({paramsStr}) {f.retTy.dump} {f.body.dump})"
  if f.attrs.isEmpty then
    funStr
  else
    let attrsStr := String.intercalate " " (f.attrs.map SAttr.dump)
    s!"(attr {attrsStr} {funStr})"

end SFunc

public structure SProgram where
  funcs : List SFunc
  deriving Repr, BEq

namespace SProgram

public def dump (p : SProgram) : String :=
  let funcsStr := String.intercalate "\n" (p.funcs.map fun f => "  " ++ f.dump)
  s!"(program\n{funcsStr}\n)"

end SProgram

end Fun.Syntax
