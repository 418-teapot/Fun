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
    loc     : Loc
    isUsing : Bool
    expr    : SExpr
    deriving Repr, BEq

  /-- Surface AST expressions (unified for expressions and type expressions,
      no hardcoded built-in types). -/
  public inductive SExpr where
    | num     (loc : Loc) (value : Nat)
    | boolLit (loc : Loc) (value : Bool)
    | var     (loc : Loc) (name : String)
    | letIn   (loc : Loc) (isUsing : Bool) (name : String) (ty : SExpr)
              (value body : SExpr)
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
  | .letIn l _ _ _ _ _ => l
  | .bin l _ _ _       => l
  | .not l _           => l
  | .ifExpr l _ _ _    => l
  | .call l _ _        => l

mutual
  public def dump : SExpr -> String
    | .num _ v => s!"(num {v})"
    | .boolLit _ b => s!"(bool {b})"
    | .var _ name => s!"(var {name})"
    | .letIn _ isUsing name ty val body =>
      let head := if isUsing then "let-using" else "let"
      s!"({head} {name} {ty.dump} {val.dump} {body.dump})"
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

  private def dumpArg : SCallArg -> String
    | { isUsing, expr, .. } =>
      let inner := expr.dump
      if isUsing then s!"(using {inner})" else inner
  termination_by arg => sizeOf arg

  private def dumpList : List SCallArg -> List String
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

public structure SFunc where
  loc       : Loc
  isExposed : Bool
  name      : String
  params    : List SParam
  retTy     : SExpr
  body      : SExpr
  deriving Repr, BEq

namespace SFunc

public def dump (f : SFunc) : String :=
  let head := if f.isExposed then "expose fun" else "fun"
  let paramsStr := String.intercalate " " (f.params.map SParam.dump)
  s!"({head} {f.name} ({paramsStr}) {f.retTy.dump} {f.body.dump})"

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
