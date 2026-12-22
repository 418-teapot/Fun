module

namespace Fun.Core

/-- Semiring multiplicities: `zero` (erased), `one` (reserved for linear
    capabilities), and `many` (managed values and shared capabilities). -/
public inductive Mult where
  | zero
  | one
  | many
  deriving Repr, DecidableEq

public instance : BEq Mult where
  beq
    | .zero, .zero => true
    | .one, .one => true
    | .many, .many => true
    | _, _ => false

namespace Mult

public instance : ToString Mult where
  toString
    | .zero => "Mult.zero"
    | .one => "Mult.one"
    | .many => "Mult.many"

@[expose] public def add : Mult -> Mult -> Mult
  | .zero, q => q
  | q, .zero => q
  | .one, .one => .many
  | .many, _ => .many
  | _, .many => .many

@[expose] public def mul : Mult -> Mult -> Mult
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, q => q
  | q, .one => q
  | .many, .many => .many

end Mult

/-- Separates pure HoTT functions from impure capability functions. -/
public inductive PiKind where
  | pure
  | cap
  deriving Repr, DecidableEq

public instance : BEq PiKind where
  beq
    | .pure, .pure => true
    | .cap, .cap => true
    | _, _ => false

public inductive CoreBinOp where
  | wrappingAdd
  | checkedAdd
  | checkedDiv
  | eq
  | ne
  | lt
  | le
  deriving Repr, DecidableEq

public instance : BEq CoreBinOp where
  beq
    | .wrappingAdd, .wrappingAdd => true
    | .checkedAdd, .checkedAdd => true
    | .checkedDiv, .checkedDiv => true
    | .eq, .eq => true
    | .ne, .ne => true
    | .lt, .lt => true
    | .le, .le => true
    | _, _ => false

public inductive CoreTrapReason where
  | divideByZero
  | overflow
  | contractViolation
  deriving Repr, DecidableEq

public instance : BEq CoreTrapReason where
  beq
    | .divideByZero, .divideByZero => true
    | .overflow, .overflow => true
    | .contractViolation, .contractViolation => true
    | _, _ => false

namespace CoreTrapReason

@[expose] public def dump : CoreTrapReason -> String
  | .divideByZero => "divide_by_zero"
  | .overflow => "overflow"
  | .contractViolation => "contract_violation"

end CoreTrapReason

/-- Core TT terms (de Bruijn indexed; values, types, and universes share
    one syntax tree). -/
public inductive Term where
  | space     (lvl : Nat)
  | cap
  | u64Ty
  | unitTy
  | unitLit
  | unitRec   (motive scrutinee body : Term)
  | boolTy
  | boolLit   (value : Bool)
  | boolRec   (motive scrutinee thenBranch elseBranch : Term)
  | neverTy
  | neverRec  (motive scrutinee : Term)
  | trapAbort (reason : CoreTrapReason) (capArg : Term)
  | ann       (term ty : Term)
  | capRef    (capId : Nat)
  | pi        (kind : PiKind) (mult : Mult) (dom cod : Term)
  | lam       (body : Term)
  | app       (fn arg : Term)
  | var       (ix : Nat)
  | defRef    (id : Nat)
  | letIn     (mult : Mult) (ty val body : Term)
  | u64Lit    (value : BitVec 64)
  | primBin   (op : CoreBinOp) (left right : Term) (capArg : Option Term)
  | sigma     (m1 m2 : Mult) (fstTy sndTy : Term)
  | pair      (m1 m2 : Mult) (fst snd : Term)
  | fst       (m1 m2 : Mult) (pair : Term)
  | snd       (m1 m2 : Mult) (pair : Term)
  | liftTy    (delta : Nat) (ty : Term)
  | lift      (val : Term)
  | lower     (val : Term)
  deriving Repr, BEq

public structure CCapField where
  name : String
  ty   : Term
  deriving Repr, BEq

/-- Capability declaration; empty `fields` marks a zero-size token erased
    during lowering to Runtime IR. -/
public structure CCapDecl where
  name   : String
  fields : List CCapField
  deriving Repr, BEq

public structure CParam where
  mult : Mult
  ty   : Term
  deriving Repr, BEq

/-- Top-level definition; only pure definitions with `isExposed = true`
    unfold during NbE conversion. -/
public structure CDef where
  name      : String
  isExposed : Bool
  piKind    : PiKind
  params    : List CParam
  retTy     : Term
  body      : Term
  deriving Repr, BEq

public structure CProgram where
  caps   : Array CCapDecl
  defs   : Array CDef
  mainId : Nat
  deriving Repr, BEq

public inductive CoreError where
  | outOfFuel
  | invalidVar (ix : Nat)
  | invalidDef (id : Nat)
  | invalidCap (id : Nat)
  | notAFunction
  | eraseError (msg : String)
  | typeError (msg : String)
  deriving Repr, BEq, DecidableEq

namespace CoreError

public instance : ToString CoreError where
  toString
    | .outOfFuel => "CoreError.outOfFuel"
    | .invalidVar ix => s!"CoreError.invalidVar({ix})"
    | .invalidDef id => s!"CoreError.invalidDef({id})"
    | .invalidCap id => s!"CoreError.invalidCap({id})"
    | .notAFunction => "CoreError.notAFunction"
    | .eraseError msg => s!"CoreError.eraseError({msg})"
    | .typeError msg => s!"CoreError.typeError({msg})"

end CoreError

end Fun.Core
