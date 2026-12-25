module

public import Fun.Common.Int

namespace Fun.Core

open Fun.Common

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
  | wrappingSub
  | wrappingMul
  | eq
  | ne
  | lt
  | le
  deriving Repr, DecidableEq

public instance : BEq CoreBinOp where
  beq
    | .wrappingAdd, .wrappingAdd => true
    | .wrappingSub, .wrappingSub => true
    | .wrappingMul, .wrappingMul => true
    | .eq, .eq => true
    | .ne, .ne => true
    | .lt, .lt => true
    | .le, .le => true
    | _, _ => false

public inductive CoreDivOp where
  | div
  | rem
  deriving Repr, DecidableEq

public instance : BEq CoreDivOp := instBEqOfDecidableEq

public instance : LawfulBEq CoreDivOp where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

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
  | intTy     (ty : IntType)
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
  | intLit    (value : IntVal)
  | primBin   (op : CoreBinOp) (ty : IntType) (left right : Term)
  | sigma     (m1 m2 : Mult) (fstTy sndTy : Term)
  | pair      (m1 m2 : Mult) (fst snd : Term)
  | fst       (m1 m2 : Mult) (pair : Term)
  | snd       (m1 m2 : Mult) (pair : Term)
  | liftTy       (delta : Nat) (ty : Term)
  | lift         (val : Term)
  | lower        (val : Term)
  | prop
  | isTrue       (cond : Term)
  | trueIntro
  | falseElim    (proof : Term)
  | divUnchecked (op : CoreDivOp) (ty : IntType)
      (left right nzProof noOvProof : Term)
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

/-- Top-level definition; only pure definitions with `unfold = true`
    unfold during NbE conversion. -/
public structure CDef where
  name   : String
  unfold : Bool
  piKind : PiKind
  params : List CParam
  retTy  : Term
  body   : Term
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

@[expose] public def isZeroSizeCap (caps : Array CCapDecl) : Term -> Bool
  | .capRef id =>
    match caps[id]? with
    | some decl => decl.fields.isEmpty
    | none => false
  | _ => false

/-- Erases 0-multiplicity terms and zero-size capability tokens
    (declarations with empty `fields`). -/
@[expose] public def isErased (caps : Array CCapDecl) (mult : Mult)
    (ty : Term) : Bool :=
  mult == .zero || isZeroSizeCap caps ty

@[expose] public def checkErased (caps : Array CCapDecl) (mult : Mult)
    (ty : Term) : Except CoreError Bool :=
  match ty with
  | .capRef id =>
    match caps[id]? with
    | some _ => .ok (isErased caps mult ty)
    | none => .error (.invalidCap id)
  | _ => .ok (isErased caps mult ty)

@[expose] public def buildParamMaskAux (caps : Array CCapDecl) :
    List CParam -> List Bool -> Except CoreError (List Bool)
  | [], acc => .ok acc
  | p :: ps, acc => do
    let er <- checkErased caps p.mult p.ty
    buildParamMaskAux caps ps ((!er) :: acc)

@[expose] public def buildParamMask (caps : Array CCapDecl)
    (params : List CParam) : Except CoreError (List Bool) :=
  buildParamMaskAux caps params []

@[expose] public def termSize : Term -> Nat
  | .space _ => 1
  | .cap => 1
  | .intTy _ => 1
  | .unitTy => 1
  | .unitLit => 1
  | .unitRec m s b => 1 + termSize m + termSize s + termSize b
  | .boolTy => 1
  | .boolLit _ => 1
  | .boolRec m s t e =>
    1 + termSize m + termSize s + termSize t + termSize e
  | .neverTy => 1
  | .neverRec m s => 1 + termSize m + termSize s
  | .trapAbort _ c => 1 + termSize c
  | .ann t ty => 1 + termSize t + termSize ty
  | .capRef _ => 1
  | .pi _ _ d c => 1 + termSize d + termSize c
  | .lam b => 1 + termSize b
  | .app f a => 1 + termSize f + termSize a
  | .var _ => 1
  | .defRef _ => 1
  | .letIn _ ty v b => 1 + termSize ty + termSize v + termSize b
  | .intLit _ => 1
  | .primBin _ _ l r => 1 + termSize l + termSize r
  | .sigma _ _ f s => 1 + termSize f + termSize s
  | .pair _ _ f s => 1 + termSize f + termSize s
  | .fst _ _ p => 1 + termSize p
  | .snd _ _ p => 1 + termSize p
  | .liftTy _ ty => 1 + termSize ty
  | .lift v => 1 + termSize v
  | .lower v => 1 + termSize v
  | .prop | .trueIntro => 1
  | .isTrue c => 1 + termSize c
  | .falseElim p => 1 + termSize p
  | .divUnchecked _ _ l r nz noOv =>
    1 + termSize l + termSize r + termSize nz + termSize noOv

public theorem termSize_pos (t : Term) : 0 < termSize t := by
  cases t <;> simp [termSize] <;> omega

/-- Builds the nested `Pi` type of a top-level definition. -/
@[expose] public def buildDefPi (kind : PiKind) :
    List CParam -> Term -> Term
  | [], retTy => retTy
  | p :: ps, retTy => .pi kind p.mult p.ty (buildDefPi kind ps retTy)

/-- Syntactic fuel-free check that a term uses no capabilities. -/
@[expose] public def isNoCapTerm (prog : CProgram) (capMask : List Bool) :
    Term -> Bool
  | .space _ | .intTy _ | .unitTy | .unitLit | .boolTy | .boolLit _
  | .neverTy | .intLit _ | .prop | .trueIntro => true
  | .cap | .capRef _ | .trapAbort _ _ => false
  | .var ix => !(capMask[ix]?.getD false)
  | .defRef id =>
    match prog.defs[id]? with
    | some d => d.piKind == .pure
    | none => false
  | .unitRec m s b =>
    isNoCapTerm prog (false :: capMask) m &&
      isNoCapTerm prog capMask s &&
      isNoCapTerm prog capMask b
  | .boolRec m s t e =>
    isNoCapTerm prog (false :: capMask) m &&
      isNoCapTerm prog capMask s &&
      isNoCapTerm prog (false :: capMask) t &&
      isNoCapTerm prog (false :: capMask) e
  | .neverRec m s =>
    isNoCapTerm prog (false :: capMask) m && isNoCapTerm prog capMask s
  | .ann t ty =>
    isNoCapTerm prog capMask t && isNoCapTerm prog capMask ty
  | .pi k _ a b =>
    k == .pure && isNoCapTerm prog capMask a &&
      isNoCapTerm prog (false :: capMask) b
  | .lam b => isNoCapTerm prog (false :: capMask) b
  | .app f a => isNoCapTerm prog capMask f && isNoCapTerm prog capMask a
  | .letIn _ ty v b =>
    isNoCapTerm prog capMask ty && isNoCapTerm prog capMask v &&
      isNoCapTerm prog (false :: capMask) b
  | .primBin _ _ l r =>
    isNoCapTerm prog capMask l && isNoCapTerm prog capMask r
  | .sigma _ _ a b =>
    isNoCapTerm prog capMask a && isNoCapTerm prog (false :: capMask) b
  | .pair _ _ a b =>
    isNoCapTerm prog capMask a && isNoCapTerm prog capMask b
  | .fst _ _ p | .snd _ _ p | .liftTy _ p | .lift p | .lower p
  | .isTrue p | .falseElim p => isNoCapTerm prog capMask p
  | .divUnchecked _ _ l r nz noOv =>
    isNoCapTerm prog capMask l && isNoCapTerm prog capMask r &&
      isNoCapTerm prog capMask nz && isNoCapTerm prog capMask noOv

end Fun.Core
