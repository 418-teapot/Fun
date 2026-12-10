module

public import Fun.Common.Loc

namespace Fun.Syntax

open Fun.Common

public inductive BinOp where
  | add
  | div
  deriving Repr, BEq, DecidableEq

namespace BinOp

@[expose] public def dump : BinOp -> String
  | .add => "+"
  | .div => "/"

end BinOp

/-- Surface AST expressions (unified for expressions and type expressions,
    no hardcoded built-in types). -/
public inductive SExpr where
  | num      (loc : Loc) (value : Nat)
  | boolLit  (loc : Loc) (value : Bool)
  | tokenNew (loc : Loc)
  | var      (loc : Loc) (name : String)
  | letIn    (loc : Loc) (name : String) (ty : SExpr) (value body : SExpr)
  | bin      (loc : Loc) (op : BinOp) (left right : SExpr)
  | call     (loc : Loc) (name : String) (args : List SExpr)
  deriving Repr, BEq

namespace SExpr

@[expose] public def loc : SExpr -> Loc
  | .num l _         => l
  | .boolLit l _     => l
  | .tokenNew l      => l
  | .var l _         => l
  | .letIn l _ _ _ _ => l
  | .bin l _ _ _     => l
  | .call l _ _      => l

mutual
  public def dump : SExpr -> String
    | .num _ v => s!"(num {v})"
    | .boolLit _ b => s!"(bool {b})"
    | .tokenNew _ => "(token-new)"
    | .var _ name => s!"(var {name})"
    | .letIn _ name ty val body =>
      s!"(let {name} {ty.dump} {val.dump} {body.dump})"
    | .bin _ op l r =>
      s!"({op.dump} {l.dump} {r.dump})"
    | .call _ name args =>
      let argsStr := String.intercalate " " (dumpList args)
      if argsStr.isEmpty then s!"(call {name})" else s!"(call {name} {argsStr})"

  private def dumpList : List SExpr -> List String
    | [] => []
    | a :: rest => a.dump :: dumpList rest
end

end SExpr

public structure SParam where
  loc  : Loc
  name : String
  ty   : SExpr
  deriving Repr, BEq

namespace SParam

public def dump (p : SParam) : String :=
  s!"(param {p.name} {p.ty.dump})"

end SParam

public structure SFunc where
  loc    : Loc
  name   : String
  params : List SParam
  retTy  : SExpr
  body   : SExpr
  deriving Repr, BEq

namespace SFunc

public def dump (f : SFunc) : String :=
  let paramsStr := String.intercalate " " (f.params.map SParam.dump)
  s!"(fun {f.name} ({paramsStr}) {f.retTy.dump} {f.body.dump})"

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
