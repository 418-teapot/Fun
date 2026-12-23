module

public import Fun.Common.Loc

namespace Fun.Syntax

open Fun.Common

public inductive BinOp where
  | add
  | div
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
  | .div => "/"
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
  public structure SCallArg where
    loc  : Loc
    name : Option String
    expr : SExpr
    deriving Repr, BEq

  /-- Surface AST expressions (unified for expressions and type expressions,
      no hardcoded built-in types). -/
  public inductive SExpr where
    | num     (loc : Loc) (value : Nat)
    | boolLit (loc : Loc) (value : Bool)
    | var     (loc : Loc) (name : String)
    | letIn   (loc : Loc) (name : String) (ty : SExpr) (value body : SExpr)
    | bin     (loc : Loc) (op : BinOp) (left right : SExpr)
    | not     (loc : Loc) (expr : SExpr)
    | ifExpr  (loc : Loc) (cond thenBranch elseBranch : SExpr)
    | call    (loc : Loc) (name : String) (args : List SCallArg)
    deriving Repr, BEq
end

namespace SExpr

@[expose] public def loc : SExpr -> Loc
  | .num l _           => l
  | .boolLit l _       => l
  | .var l _           => l
  | .letIn l _ _ _ _ => l
  | .bin l _ _ _       => l
  | .not l _           => l
  | .ifExpr l _ _ _    => l
  | .call l _ _        => l

mutual
  public def dump : SExpr -> String
    | .num _ v => s!"(num {v})"
    | .boolLit _ b => s!"(bool {b})"
    | .var _ name => s!"(var {name})"
    | .letIn _ name ty val body =>
      s!"(let {name} {ty.dump} {val.dump} {body.dump})"
    | .bin _ op l r =>
      s!"({op.dump} {l.dump} {r.dump})"
    | .not _ e =>
      s!"(! {e.dump})"
    | .ifExpr _ c t e =>
      s!"(if {c.dump} {t.dump} {e.dump})"
    | .call _ name args =>
      let argsStr := String.intercalate " " (dumpList args)
      if argsStr.isEmpty then s!"(call {name})" else s!"(call {name} {argsStr})"
  termination_by e => sizeOf e

  public def dumpArg : SCallArg -> String
    | { name := some n, expr, .. } => s!"(named {n} {expr.dump})"
    | { name := none, expr, .. } => expr.dump
  termination_by arg => sizeOf arg

  public def dumpList : List SCallArg -> List String
    | [] => []
    | a :: rest => dumpArg a :: dumpList rest
  termination_by args => sizeOf args
end

end SExpr

public inductive ParamKind where
  | comptime
  | value
  | using
  deriving Repr, BEq, DecidableEq

public structure SParam where
  loc  : Loc
  kind : ParamKind
  name : String
  ty   : SExpr
  deriving Repr, BEq

namespace SParam

public def dump (p : SParam) : String :=
  match p.kind with
  | .comptime => s!"(comptime-param {p.name} {p.ty.dump})"
  | .value    => s!"(param {p.name} {p.ty.dump})"
  | .using    => s!"(using-param {p.name} {p.ty.dump})"

end SParam

public structure SAttr where
  loc  : Loc
  name : String
  args : Option (List SCallArg)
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
  retTy  : SExpr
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
