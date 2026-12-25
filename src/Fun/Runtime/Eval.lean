module

public import Fun.Runtime.IR

namespace Fun.Runtime

open Fun.Common

@[expose] public def evalDivRem (isRem : Bool) (a b : IntVal) :
    Except Trap Value :=
  if a.ty == b.ty then
    if b.isZero then
      .error .divideByZero
    else if IntVal.isDivOverflow a b then
      .error .overflow
    else
      match if isRem then IntVal.rem? a b else IntVal.div? a b with
      | some res => .ok (.int res)
      | none => .ok (.int (IntVal.zero .u64))
  else
    .ok (.int (IntVal.zero .u64))

mutual
  /-- Well-founded evaluator over `(bound, sizeOf expr)` with no fuel and
      no `partial`. Evaluates subexpressions strictly left-to-right and
      short-circuits on `Trap`. -/
  @[expose] public def evalExpr (prog : RProgram) (bound : Nat)
      (env : List Value) (expr : RExpr) : Except Trap Value :=
    match expr with
    | .int v => .ok (.int v)
    | .bool b => .ok (.bool b)
    | .unit => .ok .unit
    | .trap reason => .error reason
    | .var idx =>
      match env[idx]? with
      | some v => .ok v
      | none => .ok (.int (IntVal.zero .u64))
    | .letIn valExpr bodyExpr => do
      let v <- evalExpr prog bound env valExpr
      evalExpr prog bound (v :: env) bodyExpr
    | .seq first second => do
      let _ <- evalExpr prog bound env first
      evalExpr prog bound env second
    | .ifElse cond thenBranch elseBranch => do
      let cv <- evalExpr prog bound env cond
      match cv with
      | .bool true => evalExpr prog bound env thenBranch
      | .bool false => evalExpr prog bound env elseBranch
      | _ => .ok (.int (IntVal.zero .u64))
    | .bin op l r => do
      let lv <- evalExpr prog bound env l
      let rv <- evalExpr prog bound env r
      match op, lv, rv with
      | .wrappingAdd, .int a, .int b =>
        match IntVal.wrappingAdd? a b with
        | some res => .ok (.int res)
        | none => .ok (.int (IntVal.zero .u64))
      | .wrappingSub, .int a, .int b =>
        match IntVal.wrappingSub? a b with
        | some res => .ok (.int res)
        | none => .ok (.int (IntVal.zero .u64))
      | .wrappingMul, .int a, .int b =>
        match IntVal.wrappingMul? a b with
        | some res => .ok (.int res)
        | none => .ok (.int (IntVal.zero .u64))
      | .divUnchecked, .int a, .int b => evalDivRem false a b
      | .remUnchecked, .int a, .int b => evalDivRem true a b
      | .eq, .int a, .int b =>
        match IntVal.eq? a b with
        | some res => .ok (.bool res)
        | none => .ok (.int (IntVal.zero .u64))
      | .ne, .int a, .int b =>
        match IntVal.ne? a b with
        | some res => .ok (.bool res)
        | none => .ok (.int (IntVal.zero .u64))
      | .lt, .int a, .int b =>
        match IntVal.lt? a b with
        | some res => .ok (.bool res)
        | none => .ok (.int (IntVal.zero .u64))
      | .le, .int a, .int b =>
        match IntVal.le? a b with
        | some res => .ok (.bool res)
        | none => .ok (.int (IntVal.zero .u64))
      | _, _, _ => .ok (.int (IntVal.zero .u64))
    | .call targetId args => do
      if _hBound : targetId < bound then
        if hFuncs : targetId < prog.funcs.size then
          let fn := prog.funcs[targetId]
          let argVals <- evalArgs prog bound env args
          if argVals.length == fn.arity then
            evalExpr prog targetId argVals.reverse fn.body
          else
            .ok (.int (IntVal.zero .u64))
        else
          .ok (.int (IntVal.zero .u64))
      else
        .ok (.int (IntVal.zero .u64))
    | .pair a b => do
      let va <- evalExpr prog bound env a
      let vb <- evalExpr prog bound env b
      .ok (.pair va vb)
    | .fst p => do
      let vp <- evalExpr prog bound env p
      match vp with
      | .pair a _ => .ok a
      | _ => .ok (.int (IntVal.zero .u64))
    | .snd p => do
      let vp <- evalExpr prog bound env p
      match vp with
      | .pair _ b => .ok b
      | _ => .ok (.int (IntVal.zero .u64))
  termination_by (bound, sizeOf expr)

  @[expose] public def evalArgs (prog : RProgram) (bound : Nat)
      (env : List Value) (args : List RExpr) : Except Trap (List Value) :=
    match args with
    | [] => .ok []
    | a :: rest => do
      let v <- evalExpr prog bound env a
      let vs <- evalArgs prog bound env rest
      .ok (v :: vs)
  termination_by (bound, sizeOf args)
end

@[expose] public def eval (prog : RProgram) : Except Trap Value :=
  if h : prog.mainId < prog.funcs.size then
    let mainFn := prog.funcs[prog.mainId]
    evalExpr prog prog.mainId [] mainFn.body
  else
    .ok (.int (IntVal.zero .u64))

end Fun.Runtime
