module

public import Fun.Common.Error
public import Fun.Core.Check
import Fun.Elab.Builtin

namespace Fun.Elab

open Fun.Common
open Fun.Core

public structure LocalBinding where
  name  : String
  mult  : Mult
  ty    : Val
  val   : Val
  isCap : Bool

public structure LocalLookup where
  ix      : Nat
  binding : LocalBinding

public inductive ElabParamKind where
  | comptime
  | value
  | contract
  deriving Repr, BEq, DecidableEq

public structure FuncMeta where
  name       : String
  id         : Nat
  paramKinds : List ElabParamKind
  hasCap     : Bool
  isType     : Bool := false

namespace FuncMeta

public def explicitArgCount (m : FuncMeta) : Nat :=
  (m.paramKinds.filter (fun k => k != .contract)).length

end FuncMeta

public structure ElabCtx where
  prog        : CProgram
  funcMeta    : List FuncMeta
  locals      : List LocalBinding
  lvl         : Nat
  inType      : Bool
  selfRec     : Option SelfRecInfo := none
  selfRecMeta : Option FuncMeta := none

namespace ElabCtx

public def empty : ElabCtx :=
  { prog := { caps := initialCaps, defs := #[], mainId := 0 }
    funcMeta := []
    locals := []
    lvl := 0
    inType := false
    selfRec := none
    selfRecMeta := none }

public def checkBound (ctx : ElabCtx) : Nat :=
  match ctx.selfRec with
  | some info => info.defId
  | none => ctx.prog.defs.size

public def valEnv (ctx : ElabCtx) : List Val :=
  ctx.locals.map (fun b => b.val)

public def tyEnv (ctx : ElabCtx) : List Val :=
  ctx.locals.map (fun b => b.ty)

public def pushLocal (ctx : ElabCtx) (name : String) (mult : Mult)
    (ty val : Val) (isCap : Bool) : ElabCtx :=
  let b : LocalBinding := { name, mult, ty, val, isCap }
  { ctx with locals := b :: ctx.locals, lvl := ctx.lvl + 1 }

public def pushParam (ctx : ElabCtx) (name : String) (mult : Mult)
    (ty : Val) (isCap : Bool) : ElabCtx :=
  ctx.pushLocal name mult ty (.neu (.var ctx.lvl)) isCap

private def lookupLocalAux (locals : List LocalBinding) (name : String)
    (ix : Nat) : Option LocalLookup :=
  match locals with
  | [] => none
  | b :: rest =>
    if b.name == name then some { ix, binding := b }
    else lookupLocalAux rest name (ix + 1)

public def lookupLocal (ctx : ElabCtx) (name : String) : Option LocalLookup :=
  lookupLocalAux ctx.locals name 0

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
  match Fun.Core.conv defaultFuel ctx.prog ctx.tyEnv ty v1 v2 with
  | .ok b => .ok b
  | .error e => .error (FunError.elabError loc (toString e))

public def quoteVal (ctx : ElabCtx) (loc : Loc) (lvl : Nat) (v : Val) :
    Except FunError Term :=
  match Fun.Core.quote defaultFuel ctx.prog lvl v with
  | .ok t => .ok t
  | .error e => .error (FunError.elabError loc (toString e))

public def applyCl (ctx : ElabCtx) (loc : Loc) (cl : Closure) (arg : Val) :
    Except FunError Val :=
  match Fun.Core.applyClosure defaultFuel ctx.prog cl arg with
  | .ok v => .ok v
  | .error e => .error (FunError.elabError loc (toString e))

public def lookupFuncMeta (ctx : ElabCtx) (name : String) : Option FuncMeta :=
  ctx.funcMeta.find? (fun m => m.name == name)

end ElabCtx

end Fun.Elab
