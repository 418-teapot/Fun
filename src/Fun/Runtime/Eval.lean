module

public import Fun.Runtime.IR

namespace Fun.Runtime

mutual
  /-- Well-founded evaluator over `(bound, sizeOf expr)` with no fuel and
      no `partial`. Evaluates subexpressions strictly left-to-right and
      short-circuits on `Trap`. -/
  @[expose] public def evalExpr (prog : RProgram) (bound : Nat)
      (env : List Value) (expr : RExpr) : Except Trap Value :=
    match expr with
    | .num v => .ok (.u64 v)
    | .bool b => .ok (.bool b)
    | .token => .ok .token
    | .var idx =>
      match env[idx]? with
      | some v => .ok v
      | none => .ok (.u64 0)
    | .letIn valExpr bodyExpr => do
      let v <- evalExpr prog bound env valExpr
      evalExpr prog bound (v :: env) bodyExpr
    | .bin op l r => do
      let lv <- evalExpr prog bound env l
      let rv <- evalExpr prog bound env r
      match op, lv, rv with
      | .add, .u64 a, .u64 b => .ok (.u64 (a + b))
      | .div, .u64 a, .u64 b =>
        if b == 0 then .error .divideByZero
        else .ok (.u64 (a / b))
      | _, _, _ => .ok (.u64 0)
    | .call targetId args => do
      if _hBound : targetId < bound then
        if hFuncs : targetId < prog.funcs.size then
          let fn := prog.funcs[targetId]
          let argVals <- evalArgs prog bound env args
          if argVals.length == fn.arity then
            evalExpr prog targetId argVals.reverse fn.body
          else
            .ok (.u64 0)
        else
          .ok (.u64 0)
      else
        .ok (.u64 0)
    | .consume resExpr => do
      let rv <- evalExpr prog bound env resExpr
      match rv with
      | .token => .ok (.u64 0)
      | _ => .ok (.u64 0)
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
    .ok (.u64 0)

end Fun.Runtime
