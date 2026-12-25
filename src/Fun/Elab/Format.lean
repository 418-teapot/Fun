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
  termination_by fuel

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
    | .sigma m1 m2 fstTy sndCl =>
      match fuel with
      | 0 => "<sigma>"
      | fuel + 1 =>
        let fstStr := formatValAux fuel ctx fstTy
        let ctx' := ctx.pushParam "_" m1 fstTy false
        let fresh := Val.neu (.var ctx.lvl)
        match Fun.Core.applyClosure defaultFuel ctx.prog sndCl fresh with
        | .ok (.isTrue predVal) =>
          if m1 == .many && m2 == .zero then
            s!"({fstStr}, where {formatValAux fuel ctx' predVal})"
          else
            s!"(sigma {fstStr} {formatValAux fuel ctx' (.isTrue predVal)})"
        | .ok sndVal =>
          s!"(sigma {fstStr} {formatValAux fuel ctx' sndVal})"
        | .error _ => "<sigma>"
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
    | .prop => "Prop"
    | .isTrue c =>
      match fuel with
      | 0 => "is_true"
      | fuel + 1 => s!"(is_true {formatValAux fuel ctx c})"
    | .trueIntro => "true_intro"
    | .neu n =>
      match fuel with
      | 0 => "<term>"
      | fuel + 1 => formatNeutral fuel ctx n
  termination_by fuel
end

public def formatVal (ctx : ElabCtx) (v : Val) : String :=
  formatValAux 32 ctx v

end ElabCtx

end Fun.Elab
