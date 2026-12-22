module

public import Fun.Common.Error
public import Fun.Syntax.Surface
public import Fun.Core.NbE

namespace Fun.Elab

open Fun.Common
open Fun.Syntax
open Fun.Core

public def initialCaps : Array CCapDecl :=
  #[{ name := "Trap", fields := [] }]

public structure LocalBinding where
  name       : String
  mult       : Mult
  ty         : Val
  val        : Val
  isImplicit : Bool
  isCap      : Bool

public structure FuncMeta where
  name          : String
  id            : Nat
  comptimeCount : Nat
  valueCount    : Nat
  trapParam     : Option String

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
    (ix : Nat) : Option (Prod Nat LocalBinding) :=
  match locals with
  | [] => none
  | b :: rest =>
    if b.name == name then some (ix, b)
    else lookupLocalAux rest name (ix + 1)

public def lookupLocal (ctx : ElabCtx) (name : String) :
    Option (Prod Nat LocalBinding) :=
  lookupLocalAux ctx.locals name 0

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
    | some (ix, b) =>
      if b.isCap then
        .ok ix
      else
        let msg :=
          s!"expected `Trap` capability, found non-capability variable `{name}`"
        .error (FunError.elabError loc msg)
    | none =>
      .error (FunError.elabError loc s!"undefined variable `{name}`")
  | _ =>
    .error (FunError.elabError expr.loc "expected `Trap` capability variable")

public def resolveCallTrap (ctx : ElabCtx) (loc : Loc) (fnName : String)
    (trapParam : Option String)
    (namedArgs : List (Prod Loc (Prod String SExpr))) :
    Except FunError (Option Nat) :=
  match trapParam with
  | none =>
    match namedArgs with
    | [] => .ok none
    | (argLoc, argName, _) :: _ =>
      let msg := s!"unexpected named argument `{argName}` for `{fnName}`"
      .error (FunError.elabError argLoc msg)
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
    | [(argLoc, argName, expr)] =>
      if argName == paramName then do
        let ix <- ctx.resolveTrapExpr expr
        .ok (some ix)
      else
        let msg :=
          s!"unknown named argument `{argName}` for `{fnName}`; " ++
          s!"expected `{paramName}`"
        .error (FunError.elabError argLoc msg)
    | _ :: (extraLoc, _, _) :: _ =>
      let msg := s!"too many named arguments for `{fnName}`"
      .error (FunError.elabError extraLoc msg)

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

mutual
  private def formatNeutral (fuel : Nat) (ctx : ElabCtx) : Neutral -> String
    | .var varLvl =>
      if varLvl < ctx.lvl then
        let ix := ctx.lvl - varLvl - 1
        match ctx.locals[ix]? with
        | some b => b.name
        | none => s!"#{varLvl}"
      else
        s!"#{varLvl}"
    | .defRef id =>
      match ctx.prog.defs[id]? with
      | some d => d.name
      | none => s!"def#{id}"
    | .app fn arg =>
      match fuel with
      | 0 => "<term>"
      | fuel + 1 =>
        s!"({formatNeutral fuel ctx fn} {formatValAux fuel ctx arg})"
    | .primBin op l r _ =>
      let opName := match op with
        | .wrappingAdd => "wrapping_add"
        | .checkedAdd => "checked_add"
        | .checkedDiv => "checked_div"
        | .eq => "eq"
        | .ne => "ne"
        | .lt => "lt"
        | .le => "le"
      match fuel with
      | 0 => opName
      | fuel + 1 =>
        s!"({opName} {formatValAux fuel ctx l} {formatValAux fuel ctx r})"
    | .unitRec _ scrut body =>
      match fuel with
      | 0 => "unit_rec"
      | fuel + 1 =>
        let sStr := formatNeutral fuel ctx scrut
        let bStr := formatValAux fuel ctx body
        s!"(unit_rec {sStr} {bStr})"
    | .boolRec _ scrut thenBranch elseBranch =>
      match fuel with
      | 0 => "bool_rec"
      | fuel + 1 =>
        let sStr := formatNeutral fuel ctx scrut
        let tStr := formatValAux fuel ctx thenBranch
        let eStr := formatValAux fuel ctx elseBranch
        s!"(bool_rec {sStr} {tStr} {eStr})"
    | .neverRec _ scrut =>
      match fuel with
      | 0 => "never_rec"
      | fuel + 1 =>
        s!"(never_rec {formatNeutral fuel ctx scrut})"
    | .trapAbort reason _ => s!"(trap {reason.dump})"
    | .fst _ _ p =>
      match fuel with
      | 0 => "fst"
      | fuel + 1 => s!"(fst {formatNeutral fuel ctx p})"
    | .snd _ _ p =>
      match fuel with
      | 0 => "snd"
      | fuel + 1 => s!"(snd {formatNeutral fuel ctx p})"
    | .lower v =>
      match fuel with
      | 0 => "lower"
      | fuel + 1 => s!"(lower {formatNeutral fuel ctx v})"
  termination_by fuel

  private def formatValAux (fuel : Nat) (ctx : ElabCtx) : Val -> String
    | .space 0 => "Type"
    | .space n => s!"Space {n}"
    | .cap => "Cap"
    | .u64Ty => "u64"
    | .unitTy => "unit"
    | .unitLit => "()"
    | .boolTy => "bool"
    | .boolLit true => "true"
    | .boolLit false => "false"
    | .neverTy => "never"
    | .capRef id =>
      match ctx.prog.caps[id]? with
      | some c => c.name
      | none => s!"Cap#{id}"
    | .pi _ _ _ _ => "<pi>"
    | .lam _ => "<lam>"
    | .u64Lit n => s!"{n.toNat}"
    | .sigma _ _ _ _ => "<sigma>"
    | .pair _ _ a b =>
      match fuel with
      | 0 => "<pair>"
      | fuel + 1 =>
        s!"({formatValAux fuel ctx a}, {formatValAux fuel ctx b})"
    | .liftTy delta ty =>
      match fuel with
      | 0 => "<liftTy>"
      | fuel + 1 => s!"(Lift {delta} {formatValAux fuel ctx ty})"
    | .lift v =>
      match fuel with
      | 0 => "<lift>"
      | fuel + 1 => s!"(lift {formatValAux fuel ctx v})"
    | .neu n =>
      match fuel with
      | 0 => "<term>"
      | fuel + 1 => formatNeutral fuel ctx n
  termination_by fuel
end

public def formatVal (ctx : ElabCtx) (v : Val) : String :=
  formatValAux 32 ctx v

end ElabCtx

public def preludeBinOp : String -> Option (Prod CoreBinOp (Option String))
  | "wrapping_add" => some (.wrappingAdd, none)
  | "checked_add"  => some (.checkedAdd, some "trap")
  | "checked_div"  => some (.checkedDiv, some "trap")
  | _              => none

public def isPreludeFunc (name : String) : Bool :=
  (preludeBinOp name).isSome

end Fun.Elab
