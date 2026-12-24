module

namespace Fun.Runtime

public inductive RBinOp where
  | wrappingAdd
  | checkedAdd
  | checkedDiv
  | divUnchecked
  | eq
  | ne
  | lt
  | le
  deriving Repr, BEq, DecidableEq

namespace RBinOp

@[expose] public def dump : RBinOp -> String
  | .wrappingAdd  => "wrapping_add"
  | .checkedAdd   => "checked_add"
  | .checkedDiv   => "checked_div"
  | .divUnchecked => "div_unchecked"
  | .eq           => "eq"
  | .ne           => "ne"
  | .lt           => "lt"
  | .le           => "le"

end RBinOp

public inductive Trap where
  | divideByZero
  | overflow
  | contractViolation
  deriving Repr, BEq, DecidableEq

namespace Trap

@[expose] public def dump : Trap -> String
  | .divideByZero      => "divide_by_zero"
  | .overflow          => "overflow"
  | .contractViolation => "contract_violation"

public instance : ToString Trap where
  toString
    | .divideByZero      => "Trap.divideByZero"
    | .overflow          => "Trap.overflow"
    | .contractViolation => "Trap.contractViolation"

end Trap

/-- Untyped Runtime IR expressions (0-multiplicity terms erased,
    de Bruijn indexed). -/
public inductive RExpr where
  | num   (value : BitVec 64)
  | bool  (value : Bool)
  | unit
  | trap  (reason : Trap)
  | var   (index : Nat)
  | letIn  (value body : RExpr)
  | seq    (first second : RExpr)
  | ifElse (cond thenBranch elseBranch : RExpr)
  | bin    (op : RBinOp) (left right : RExpr)
  | call  (funcId : Nat) (args : List RExpr)
  | pair  (fst snd : RExpr)
  | fst   (p : RExpr)
  | snd   (p : RExpr)
  deriving Repr, BEq

namespace RExpr

mutual
  public def dump : RExpr -> String
    | .num v => s!"(num {v.toNat})"
    | .bool b => s!"(bool {b})"
    | .unit => "(unit)"
    | .trap reason => s!"(trap {reason.dump})"
    | .var idx => s!"(var {idx})"
    | .letIn val body => s!"(let {val.dump} {body.dump})"
    | .seq first second => s!"(seq {first.dump} {second.dump})"
    | .ifElse c t e => s!"(if {c.dump} {t.dump} {e.dump})"
    | .bin op l r => s!"({op.dump} {l.dump} {r.dump})"
    | .call funcId args =>
      let argsStr := String.intercalate " " (dumpList args)
      if argsStr.isEmpty then s!"(call {funcId})"
      else s!"(call {funcId} {argsStr})"
    | .pair a b => s!"(pair {a.dump} {b.dump})"
    | .fst p => s!"(fst {p.dump})"
    | .snd p => s!"(snd {p.dump})"

  private def dumpList : List RExpr -> List String
    | [] => []
    | a :: rest => a.dump :: dumpList rest
end

end RExpr

public structure RFunc where
  arity : Nat
  body  : RExpr
  deriving Repr, BEq

namespace RFunc

public def dump (id : Nat) (f : RFunc) : String :=
  s!"(func {id} (arity {f.arity}) {f.body.dump})"

end RFunc

public structure RProgram where
  funcs  : Array RFunc
  mainId : Nat
  deriving Repr, BEq

namespace RProgram

private def dumpFuncs (idx : Nat) : List RFunc -> List String
  | [] => []
  | f :: rest => ("  " ++ f.dump idx) :: dumpFuncs (idx + 1) rest

public def dump (p : RProgram) : String :=
  let funcsStr := String.intercalate "\n" (dumpFuncs 0 p.funcs.toList)
  s!"(program (main {p.mainId})\n{funcsStr}\n)"

end RProgram

public inductive Value where
  | u64  (v : BitVec 64)
  | bool (v : Bool)
  | unit
  | pair (fst snd : Value)
  deriving Repr, BEq, DecidableEq

namespace Value

@[expose] public def showValue : Value -> String
  | .u64 v => s!"Value.u64 {v.toNat}"
  | .bool b => s!"Value.bool {b}"
  | .unit => "Value.unit"
  | .pair a b => s!"Value.pair ({showValue a}, {showValue b})"

public instance : ToString Value where
  toString := showValue

end Value

end Fun.Runtime
