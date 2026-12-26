module

public import Fun.Elab.Context

namespace Fun.Elab

open Fun.Core

private def coreBinOpName : CoreBinOp -> String
  | .wrappingAdd => "wrapping_add"
  | .wrappingSub => "wrapping_sub"
  | .wrappingMul => "wrapping_mul"
  | .eq          => "eq"
  | .ne          => "ne"
  | .lt          => "lt"
  | .le          => "le"

namespace ElabCtx

mutual
  private def formatNeutral (fuel : Nat) (ctx : ElabCtx) : Neutral -> String
    | .var varLvl =>
      if varLvl < ctx.lvl then
        let ix := ctx.lvl - varLvl - 1
        match ctx.locals[ix]? with
        | some b => if b.name.isEmpty then s!"#{varLvl}" else b.name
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
    | .primBin op _ l r =>
      let opName := coreBinOpName op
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
    | .boolRec _ scrut thenCl elseCl =>
      match fuel with
      | 0 => "bool_rec"
      | fuel + 1 =>
        let sStr := formatNeutral fuel ctx scrut
        match applyClosure defaultFuel ctx.prog thenCl .trueIntro,
            applyClosure defaultFuel ctx.prog elseCl .trueIntro with
        | .ok (.boolLit true), .ok elseV =>
          s!"(or {sStr} {formatValAux fuel ctx elseV})"
        | .ok thenV, .ok (.boolLit false) =>
          s!"(and {sStr} {formatValAux fuel ctx thenV})"
        | .ok thenV, .ok elseV =>
          let tStr := formatValAux fuel ctx thenV
          let eStr := formatValAux fuel ctx elseV
          s!"(if {sStr} {tStr} {eStr})"
        | _, _ => s!"(bool_rec {sStr})"
    | .neverRec _ scrut =>
      match fuel with
      | 0 => "never_rec"
      | fuel + 1 =>
        s!"(never_rec {formatNeutral fuel ctx scrut})"
    | .trapAbort reason _ => s!"(trap {reason.dump})"
    | .tupleProj ix _ t =>
      match fuel with
      | 0 => "proj"
      | fuel + 1 => s!"{formatNeutral fuel ctx t}.{ix}"
    | .baseOf ty =>
      match fuel with
      | 0 => "base_of"
      | fuel + 1 => s!"(base_of {formatNeutral fuel ctx ty})"
    | .predOf ty v =>
      match fuel with
      | 0 => "pred_of"
      | fuel + 1 =>
        s!"(pred_of {formatNeutral fuel ctx ty} {formatValAux fuel ctx v})"
    | .unrefine t =>
      match fuel with
      | 0 => "<term>"
      | fuel + 1 => formatNeutral fuel ctx t
    | .proofOf t =>
      match fuel with
      | 0 => "proof_of"
      | fuel + 1 => s!"(proof_of {formatNeutral fuel ctx t})"
    | .lower v =>
      match fuel with
      | 0 => "lower"
      | fuel + 1 => s!"(lower {formatNeutral fuel ctx v})"
    | .divUnchecked op _ l r _ _ =>
      let opName := match op with
        | .div => "div_unchecked"
        | .rem => "rem_unchecked"
      match fuel with
      | 0 => opName
      | fuel + 1 =>
        let lStr := formatValAux fuel ctx l
        let rStr := formatValAux fuel ctx r
        s!"({opName} {lStr} {rStr})"
    | .falseElim _ => "false_elim"
  termination_by (fuel, (0 : Nat))

  private def formatTupleFields (fuel : Nat) (ctx : ElabCtx)
      (baseOnly : Bool) (env : List Val) : List Term -> List String
    | [] => []
    | f :: rest =>
      match Fun.Core.eval defaultFuel ctx.prog env f with
      | .ok fVal =>
        let fVal' :=
          if baseOnly then (baseOfVal fVal).toOption.getD fVal
          else fVal
        let s := formatValAux fuel ctx fVal'
        let ctx' := ctx.pushParam "_" .many fVal' false
        let fresh := Val.neu (.var ctx.lvl)
        s :: formatTupleFields fuel ctx' baseOnly (fresh :: env) rest
      | .error _ => ["<term>"]
  termination_by fs => (fuel, fs.length + 1)

  private def formatValList (fuel : Nat) (ctx : ElabCtx) :
      List Val -> List String
    | [] => []
    | v :: vs => formatValAux fuel ctx v :: formatValList fuel ctx vs
  termination_by vs => (fuel, vs.length + 1)

  private def formatPropClauses (fuel : Nat) (ctx : ElabCtx) (v : Val) :
      Option (List String) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      match v with
      | .isTrue predVal => some [s!"where {formatValAux fuel ctx predVal}"]
      | .propAnd l rCl =>
        match formatPropClauses fuel ctx l,
            Fun.Core.applyClosure defaultFuel ctx.prog rCl .trueIntro with
        | some ls, .ok rVal =>
          let ctx' := ctx.pushParam "_" .zero l false
          match formatPropClauses fuel ctx' rVal with
          | some rs => some (ls ++ rs)
          | none => none
        | _, _ => none
      | _ => none
  termination_by (fuel, (0 : Nat))

  private def formatValAux (fuel : Nat) (ctx : ElabCtx) : Val -> String
    | .space 0 => "Type"
    | .space n => s!"Space {n}"
    | .cap => "Cap"
    | .intTy ty => ty.name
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
    | .intLit v => v.toDecimalString
    | .tupleTy baseOnly env fields =>
      match fuel with
      | 0 => "<tuple>"
      | fuel + 1 =>
        let strs := formatTupleFields fuel ctx baseOnly env fields
        "(" ++ String.intercalate ", " strs ++ ")"
    | .tupleLit elems =>
      match fuel with
      | 0 => "<tuple>"
      | fuel + 1 =>
        let strs := formatValList fuel ctx elems
        "(" ++ String.intercalate ", " strs ++ ")"
    | .refineTy ty predCl =>
      match fuel with
      | 0 => "<refine>"
      | fuel + 1 =>
        let tyStr := formatValAux fuel ctx ty
        let ctx' := ctx.pushParam "_" .many ty false
        let fresh := Val.neu (.var ctx.lvl)
        match Fun.Core.applyClosure defaultFuel ctx.prog predCl fresh with
        | .ok predVal =>
          match formatPropClauses fuel ctx' predVal with
          | some (c :: cs) =>
            let clausesStr := String.intercalate ", " (c :: cs)
            s!"({tyStr}, {clausesStr})"
          | _ => s!"(refine {tyStr} {formatValAux fuel ctx' predVal})"
        | .error _ => "<refine>"
    | .refineMk v _ =>
      match fuel with
      | 0 => "<refine>"
      | fuel + 1 => formatValAux fuel ctx v
    | .liftTy delta ty =>
      match fuel with
      | 0 => "<liftTy>"
      | fuel + 1 => s!"(Lift {delta} {formatValAux fuel ctx ty})"
    | .lift v =>
      match fuel with
      | 0 => "<lift>"
      | fuel + 1 => s!"(lift {formatValAux fuel ctx v})"
    | .prop => "Prop"
    | .propTrue => "true_prop"
    | .propAnd l rCl =>
      match fuel with
      | 0 => "<and>"
      | fuel + 1 =>
        let lStr := formatValAux fuel ctx l
        let ctx' := ctx.pushParam "_" .zero l false
        match Fun.Core.applyClosure defaultFuel ctx.prog rCl .trueIntro with
        | .ok rVal => s!"(and {lStr} {formatValAux fuel ctx' rVal})"
        | .error _ => s!"(and {lStr} <prop>)"
    | .isTrue c =>
      match fuel with
      | 0 => "is_true"
      | fuel + 1 => s!"(is_true {formatValAux fuel ctx c})"
    | .trueIntro => "true_intro"
    | .neu n =>
      match fuel with
      | 0 => "<term>"
      | fuel + 1 => formatNeutral fuel ctx n
  termination_by (fuel, (0 : Nat))
end

public def formatVal (ctx : ElabCtx) (v : Val) : String :=
  formatValAux 32 ctx v

end ElabCtx

end Fun.Elab
