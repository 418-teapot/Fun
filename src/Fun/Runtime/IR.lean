module

namespace Fun.Runtime

public inductive RBinOp where
  | add
  | div
  deriving Repr, BEq, DecidableEq

namespace RBinOp

@[expose] public def dump : RBinOp -> String
  | .add => "+"
  | .div => "/"

end RBinOp

/-- Untyped Runtime IR expressions (0-multiplicity terms erased,
    de Bruijn indexed). -/
public inductive RExpr where
  | num     (value : BitVec 64)
  | bool    (value : Bool)
  | token
  | var     (index : Nat)
  | letIn   (value body : RExpr)
  | bin     (op : RBinOp) (left right : RExpr)
  | call    (funcId : Nat) (args : List RExpr)
  | consume (resource : RExpr)
  deriving Repr, BEq

namespace RExpr

mutual
  public def dump : RExpr -> String
    | .num v => s!"(num {v.toNat})"
    | .bool b => s!"(bool {b})"
    | .token => "(token)"
    | .var idx => s!"(var {idx})"
    | .letIn val body => s!"(let {val.dump} {body.dump})"
    | .bin op l r => s!"({op.dump} {l.dump} {r.dump})"
    | .call funcId args =>
      let argsStr := String.intercalate " " (dumpList args)
      if argsStr.isEmpty then s!"(call {funcId})"
      else s!"(call {funcId} {argsStr})"
    | .consume res => s!"(consume {res.dump})"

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
  | u64   (v : BitVec 64)
  | bool  (v : Bool)
  | token
  deriving Repr, BEq, DecidableEq

namespace Value

public instance : ToString Value where
  toString
    | .u64 v => s!"Value.u64 {v.toNat}"
    | .bool b => s!"Value.bool {b}"
    | .token => "Value.token"

end Value

public inductive Trap where
  | divideByZero
  deriving Repr, BEq, DecidableEq

namespace Trap

public instance : ToString Trap where
  toString
    | .divideByZero => "Trap.divideByZero"

end Trap

end Fun.Runtime
