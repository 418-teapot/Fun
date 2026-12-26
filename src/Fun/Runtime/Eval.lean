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

@[expose] public def defaultEvalFuel : Nat := 1000000

@[expose] public def evalBinOp (op : RBinOp) (lv rv : Value) :
    Except Trap Value :=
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

mutual
  /-- Fuel-indexed evaluator over `(fuel, sizeOf expr)` with no `partial`.
      Evaluates subexpressions strictly left-to-right, short-circuits on
      `Trap`, and returns `none` when call fuel is exhausted. -/
  @[expose] public def evalExprFuel (fuel : Nat) (prog : RProgram)
      (env : List Value) (expr : RExpr) : Option (Except Trap Value) :=
    match expr with
    | .int v => some (.ok (.int v))
    | .bool b => some (.ok (.bool b))
    | .unit => some (.ok .unit)
    | .trap reason => some (.error reason)
    | .var idx =>
      match env[idx]? with
      | some v => some (.ok v)
      | none => some (.ok (.int (IntVal.zero .u64)))
    | .letIn valExpr bodyExpr =>
      match evalExprFuel fuel prog env valExpr with
      | some (.ok v) => evalExprFuel fuel prog (v :: env) bodyExpr
      | some (.error trap) => some (.error trap)
      | none => none
    | .seq first second =>
      match evalExprFuel fuel prog env first with
      | some (.ok _) => evalExprFuel fuel prog env second
      | some (.error trap) => some (.error trap)
      | none => none
    | .ifElse cond thenBranch elseBranch =>
      match evalExprFuel fuel prog env cond with
      | some (.ok (.bool true)) => evalExprFuel fuel prog env thenBranch
      | some (.ok (.bool false)) => evalExprFuel fuel prog env elseBranch
      | some (.ok _) => some (.ok (.int (IntVal.zero .u64)))
      | some (.error trap) => some (.error trap)
      | none => none
    | .bin op l r =>
      match evalExprFuel fuel prog env l with
      | some (.ok lv) =>
        match evalExprFuel fuel prog env r with
        | some (.ok rv) => some (evalBinOp op lv rv)
        | some (.error trap) => some (.error trap)
        | none => none
      | some (.error trap) => some (.error trap)
      | none => none
    | .call targetId args =>
      if hFuncs : targetId < prog.funcs.size then
        let fn := prog.funcs[targetId]
        match evalArgsFuel fuel prog env args with
        | some (.ok argVals) =>
          if argVals.length == fn.arity then
            match fuel with
            | 0 => none
            | fuel' + 1 => evalExprFuel fuel' prog argVals.reverse fn.body
          else
            some (.ok (.int (IntVal.zero .u64)))
        | some (.error trap) => some (.error trap)
        | none => none
      else
        some (.ok (.int (IntVal.zero .u64)))
    | .pair a b =>
      match evalExprFuel fuel prog env a with
      | some (.ok va) =>
        match evalExprFuel fuel prog env b with
        | some (.ok vb) => some (.ok (.pair va vb))
        | some (.error trap) => some (.error trap)
        | none => none
      | some (.error trap) => some (.error trap)
      | none => none
    | .fst p =>
      match evalExprFuel fuel prog env p with
      | some (.ok (.pair a _)) => some (.ok a)
      | some (.ok _) => some (.ok (.int (IntVal.zero .u64)))
      | some (.error trap) => some (.error trap)
      | none => none
    | .snd p =>
      match evalExprFuel fuel prog env p with
      | some (.ok (.pair _ b)) => some (.ok b)
      | some (.ok _) => some (.ok (.int (IntVal.zero .u64)))
      | some (.error trap) => some (.error trap)
      | none => none
  termination_by (fuel, sizeOf expr)

  @[expose] public def evalArgsFuel (fuel : Nat) (prog : RProgram)
      (env : List Value) (args : List RExpr) :
      Option (Except Trap (List Value)) :=
    match args with
    | [] => some (.ok [])
    | a :: rest =>
      match evalExprFuel fuel prog env a with
      | some (.ok v) =>
        match evalArgsFuel fuel prog env rest with
        | some (.ok vs) => some (.ok (v :: vs))
        | some (.error trap) => some (.error trap)
        | none => none
      | some (.error trap) => some (.error trap)
      | none => none
  termination_by (fuel, sizeOf args)
end

@[expose] public def evalFuel (fuel : Nat) (prog : RProgram) :
    Option (Except Trap Value) :=
  match prog.funcs[prog.mainId]? with
  | some mainFn => evalExprFuel fuel prog [] mainFn.body
  | none => some (.ok (.int (IntVal.zero .u64)))

@[expose] public def eval (prog : RProgram) : Except Trap Value :=
  match evalFuel defaultEvalFuel prog with
  | some res => res
  | none => .error .contractViolation

end Fun.Runtime
