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

public inductive SPat where
  | var   (loc : Loc) (name : String)
  | tuple (loc : Loc) (elems : List SPat)
  deriving Repr, BEq

@[expose] public def SPat.loc : SPat -> Loc
  | .var l _   => l
  | .tuple l _ => l

mutual
  public def SPat.dump : SPat -> String
    | .var _ name => name
    | .tuple _ elems =>
      let elemsStr := String.intercalate " " (SPat.dumpList elems)
      s!"(tuple {elemsStr})"
  termination_by p => sizeOf p

  public def SPat.dumpList : List SPat -> List String
    | [] => []
    | p :: rest => SPat.dump p :: SPat.dumpList rest
  termination_by ps => sizeOf ps
end

mutual
  public inductive STupleItem where
    | field       (loc : Loc) (name : Option String) (ty : SType)
    | whereClause (loc : Loc) (pred : SExpr)
    deriving Repr, BEq

  /-- Surface AST types and expressions (no hardcoded built-in types). -/
  public inductive SType where
    | expr   (expr : SExpr)
    | refine (loc : Loc) (binder : Option String) (base : SType)
        (preds : List SExpr)
    | tuple  (loc : Loc) (items : List STupleItem)
    deriving Repr, BEq

  public inductive SExpr where
    | num        (loc : Loc) (value : Int)
    | boolLit    (loc : Loc) (value : Bool)
    | unitLit    (loc : Loc)
    | var        (loc : Loc) (name : String)
    | typeLit    (loc : Loc) (ty : SType)
    | tupleLit   (loc : Loc) (elems : List SExpr)
    | letIn      (loc : Loc) (pat : SPat) (ty : Option SType)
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
  | .typeLit l _        => l
  | .tupleLit l _       => l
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
  | .tuple l _      => l

mutual
  public def STupleItem.dump : STupleItem -> String
    | .field _ none ty => s!"(field {SType.dump ty})"
    | .field _ (some name) ty => s!"(field {name} {SType.dump ty})"
    | .whereClause _ pred => s!"(where {SExpr.dump pred})"
  termination_by it => sizeOf it

  public def STupleItem.dumpList : List STupleItem -> List String
    | [] => []
    | it :: rest => STupleItem.dump it :: STupleItem.dumpList rest
  termination_by its => sizeOf its

  public def SType.dump : SType -> String
    | .expr e => SExpr.dump e
    | .refine _ none base preds =>
      let predsStr := String.intercalate " " (SExpr.dumpList preds)
      s!"(refine {SType.dump base} {predsStr})"
    | .refine _ (some name) base preds =>
      let predsStr := String.intercalate " " (SExpr.dumpList preds)
      s!"(refine {name} {SType.dump base} {predsStr})"
    | .tuple _ items =>
      let itemsStr := String.intercalate " " (STupleItem.dumpList items)
      s!"(tuple {itemsStr})"
  termination_by t => sizeOf t

  public def SExpr.dump : SExpr -> String
    | .num _ v => s!"(num {v})"
    | .boolLit _ b => s!"(bool {b})"
    | .unitLit _ => "()"
    | .var _ name => s!"(var {name})"
    | .typeLit _ ty => SType.dump ty
    | .tupleLit _ elems =>
      let elemsStr := String.intercalate " " (SExpr.dumpList elems)
      s!"(tuple {elemsStr})"
    | .letIn _ pat (some ty) val body =>
      s!"(let {pat.dump} {SType.dump ty} {SExpr.dump val} {SExpr.dump body})"
    | .letIn _ pat none val body =>
      s!"(let {pat.dump} {SExpr.dump val} {SExpr.dump body})"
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

public structure STypeAlias where
  loc    : Loc
  name   : String
  params : List SParam
  body   : SType
  deriving Repr, BEq

namespace STypeAlias

public def dump (a : STypeAlias) : String :=
  let paramsStr := String.intercalate " " (a.params.map SParam.dump)
  s!"(type {a.name} ({paramsStr}) {a.body.dump})"

end STypeAlias

public inductive SDecl where
  | typeAlias (decl : STypeAlias)
  | func      (decl : SFunc)
  deriving Repr, BEq

namespace SDecl

public def dump : SDecl -> String
  | .typeAlias d => d.dump
  | .func f      => f.dump

end SDecl

public structure SProgram where
  decls : List SDecl
  deriving Repr, BEq

namespace SProgram

public def dump (p : SProgram) : String :=
  let declsStr := String.intercalate "\n" (p.decls.map fun d => "  " ++ d.dump)
  s!"(program\n{declsStr}\n)"

end SProgram

end Fun.Syntax
