module

public import Fun.Common.Error
public import Fun.Syntax.Surface
public import Fun.Core.NbE
import Fun.Elab.Builtin

namespace Fun.Elab

open Fun.Common
open Fun.Syntax
open Fun.Core

public structure LocalBinding where
  name       : String
  mult       : Mult
  ty         : Val
  val        : Val
  isImplicit : Bool
  isCap      : Bool

public structure LocalLookup where
  ix      : Nat
  binding : LocalBinding

public structure FuncMeta where
  name          : String
  id            : Nat
  comptimeCount : Nat
  valueCount    : Nat
  trapParam     : Option String

public structure NamedArg where
  loc  : Loc
  name : String
  expr : SExpr

public structure ElabCtx where
  prog     : CProgram
  funcMeta : List FuncMeta
  locals   : List LocalBinding
  lvl      : Nat
  inType   : Bool

namespace ElabCtx

public def empty : ElabCtx :=
  { prog := { caps := initialCaps, defs := #[], mainId := 0 }
    funcMeta := []
    locals := []
    lvl := 0
    inType := false }

public def valEnv (ctx : ElabCtx) : List Val :=
  ctx.locals.map (fun b => b.val)

public def pushLocal (ctx : ElabCtx) (name : String) (mult : Mult)
    (ty val : Val) (isImplicit isCap : Bool) : ElabCtx :=
  let b : LocalBinding := { name, mult, ty, val, isImplicit, isCap }
  { ctx with locals := b :: ctx.locals, lvl := ctx.lvl + 1 }

public def pushParam (ctx : ElabCtx) (name : String) (mult : Mult)
    (ty : Val) (isImplicit isCap : Bool) : ElabCtx :=
  ctx.pushLocal name mult ty (.neu (.var ctx.lvl)) isImplicit isCap

private def lookupLocalAux (locals : List LocalBinding) (name : String)
    (ix : Nat) : Option LocalLookup :=
  match locals with
  | [] => none
  | b :: rest =>
    if b.name == name then some { ix, binding := b }
    else lookupLocalAux rest name (ix + 1)

public def lookupLocal (ctx : ElabCtx) (name : String) : Option LocalLookup :=
  lookupLocalAux ctx.locals name 0

public def lookupLocalVal (ctx : ElabCtx) (ix : Nat) : Val :=
  match ctx.locals[ix]? with
  | some b => b.val
  | none   => .neu (.var ctx.lvl)

private def activeImplicitTrapsAux (locals : List LocalBinding) (ix : Nat)
    (seen : List String) : List Nat :=
  match locals with
  | [] => []
  | b :: rest =>
    if seen.contains b.name then
      activeImplicitTrapsAux rest (ix + 1) seen
    else
      let restTraps := activeImplicitTrapsAux rest (ix + 1) (b.name :: seen)
      if b.isCap && b.isImplicit then ix :: restTraps else restTraps

public def activeImplicitTraps (ctx : ElabCtx) : List Nat :=
  activeImplicitTrapsAux ctx.locals 0 []

public def resolveTrapExpr (ctx : ElabCtx) (expr : SExpr) :
    Except FunError Nat :=
  match expr with
  | .var loc name =>
    match ctx.lookupLocal name with
    | some found =>
      if found.binding.isCap then
        .ok found.ix
      else
        let msg :=
          s!"expected `Trap` capability, found non-capability variable `{name}`"
        .error (FunError.elabError loc msg)
    | none =>
      .error (FunError.elabError loc s!"undefined variable `{name}`")
  | _ =>
    .error (FunError.elabError expr.loc "expected `Trap` capability variable")

public def resolveCallTrap (ctx : ElabCtx) (loc : Loc) (fnName : String)
    (trapParam : Option String) (namedArgs : List NamedArg) :
    Except FunError (Option Nat) :=
  match trapParam with
  | none =>
    match namedArgs with
    | [] => .ok none
    | arg :: _ =>
      let msg := s!"unexpected named argument `{arg.name}` for `{fnName}`"
      .error (FunError.elabError arg.loc msg)
  | some paramName =>
    match namedArgs with
    | [] =>
      match ctx.activeImplicitTraps with
      | [ix] => .ok (some ix)
      | [] =>
        let msg := s!"missing `Trap` capability for `{fnName}`"
        .error (FunError.elabError loc msg)
      | _ =>
        let msg :=
          s!"ambiguous implicit `Trap` capability for `{fnName}`; " ++
          s!"specify explicitly with `{paramName}: <trap>`"
        .error (FunError.elabError loc msg)
    | [arg] =>
      if arg.name == paramName then do
        let ix <- ctx.resolveTrapExpr arg.expr
        .ok (some ix)
      else
        let msg :=
          s!"unknown named argument `{arg.name}` for `{fnName}`; " ++
          s!"expected `{paramName}`"
        .error (FunError.elabError arg.loc msg)
    | _ :: extra :: _ =>
      let msg := s!"too many named arguments for `{fnName}`"
      .error (FunError.elabError extra.loc msg)

public def evalInEnv (ctx : ElabCtx) (loc : Loc) (env : List Val)
    (t : Term) : Except FunError Val :=
  match Fun.Core.eval defaultFuel ctx.prog env t with
  | .ok v => .ok v
  | .error e => .error (FunError.elabError loc (toString e))

public def evalTerm (ctx : ElabCtx) (loc : Loc) (t : Term) :
    Except FunError Val :=
  ctx.evalInEnv loc ctx.valEnv t

public def convVal (ctx : ElabCtx) (loc : Loc) (ty v1 v2 : Val) :
    Except FunError Bool :=
  match Fun.Core.conv defaultFuel ctx.prog ctx.lvl ty v1 v2 with
  | .ok b => .ok b
  | .error e => .error (FunError.elabError loc (toString e))

public def quoteVal (ctx : ElabCtx) (loc : Loc) (lvl : Nat) (v : Val) :
    Except FunError Term :=
  match Fun.Core.quote defaultFuel ctx.prog lvl v with
  | .ok t => .ok t
  | .error e => .error (FunError.elabError loc (toString e))

public def lookupFuncMeta (ctx : ElabCtx) (name : String) : Option FuncMeta :=
  ctx.funcMeta.find? (fun m => m.name == name)

end ElabCtx

end Fun.Elab
