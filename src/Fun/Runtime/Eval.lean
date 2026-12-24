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
    | .unit => .ok .unit
    | .trap reason => .error reason
    | .var idx =>
      match env[idx]? with
      | some v => .ok v
      | none => .ok (.u64 0)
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
      | _ => .ok (.u64 0)
    | .bin op l r => do
      let lv <- evalExpr prog bound env l
      let rv <- evalExpr prog bound env r
      match op, lv, rv with
      | .wrappingAdd, .u64 a, .u64 b => .ok (.u64 (a + b))
      | .checkedAdd, .u64 a, .u64 b =>
        if a.toNat + b.toNat > 18446744073709551615 then .error .overflow
        else .ok (.u64 (a + b))
      | .checkedDiv, .u64 a, .u64 b =>
        if b == 0 then .error .divideByZero
        else .ok (.u64 (a / b))
      | .divUnchecked, .u64 a, .u64 b =>
        if b == 0 then .error .divideByZero else .ok (.u64 (a / b))
      | .eq, .u64 a, .u64 b => .ok (.bool (a == b))
      | .ne, .u64 a, .u64 b => .ok (.bool (a != b))
      | .lt, .u64 a, .u64 b => .ok (.bool (BitVec.ult a b))
      | .le, .u64 a, .u64 b => .ok (.bool (BitVec.ule a b))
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
    | .pair a b => do
      let va <- evalExpr prog bound env a
      let vb <- evalExpr prog bound env b
      .ok (.pair va vb)
    | .fst p => do
      let vp <- evalExpr prog bound env p
      match vp with
      | .pair a _ => .ok a
      | _ => .ok (.u64 0)
    | .snd p => do
      let vp <- evalExpr prog bound env p
      match vp with
      | .pair _ b => .ok b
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
