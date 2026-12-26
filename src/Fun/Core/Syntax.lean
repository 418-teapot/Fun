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

public inductive LiaCert where
  | farkas  (terms : List (Prod Nat Nat))
  | unwrap  (wrapIdx : Nat) (loCert hiCert cont : LiaCert)
  | splitNe (neIdx : Nat) (ltCert gtCert : LiaCert)
  deriving Repr, DecidableEq

public instance : BEq LiaCert := instBEqOfDecidableEq

public instance : LawfulBEq LiaCert where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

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
  | intLit       (value : IntVal)
  | primBin      (op : CoreBinOp) (ty : IntType) (left right : Term)
  | tupleTy      (fields : List Term)
  | tupleLit     (elems : List Term)
  | tupleProj    (ix arity : Nat) (tuple : Term)
  | refineTy     (ty pred : Term)
  | baseOf       (ty : Term)
  | refineMk     (val proof : Term)
  | unrefine     (term : Term)
  | proofOf      (term : Term)
  | liftTy       (delta : Nat) (ty : Term)
  | lift         (val : Term)
  | lower        (val : Term)
  | prop
  | propTrue
  | propAnd      (left right : Term)
  | predOf       (ty val : Term)
  | propAndIntro (left right : Term)
  | propWeaken   (proof target : Term)
  | liaProof     (ty : IntType) (proof target : Term) (cert : LiaCert)
  | intEqSubst   (ty : IntType) (motive lhs rhs eqProof body : Term)
  | isTrue       (cond : Term)
  | trueIntro
  | falseElim    (proof : Term)
  | divUnchecked (op : CoreDivOp) (ty : IntType)
      (left right nzProof noOvProof : Term)
  | recCall      (defId : Nat) (args : List Term) (decProof : Term)
  deriving Repr

mutual
  @[expose] public def Term.beq : Term -> Term -> Bool
    | .space l1, .space l2 => l1 == l2
    | .cap, .cap => true
    | .intTy t1, .intTy t2 => t1 == t2
    | .unitTy, .unitTy => true
    | .unitLit, .unitLit => true
    | .unitRec m1 s1 b1, .unitRec m2 s2 b2 =>
      Term.beq m1 m2 && Term.beq s1 s2 && Term.beq b1 b2
    | .boolTy, .boolTy => true
    | .boolLit b1, .boolLit b2 => b1 == b2
    | .boolRec m1 s1 t1 e1, .boolRec m2 s2 t2 e2 =>
      Term.beq m1 m2 && Term.beq s1 s2 && Term.beq t1 t2 && Term.beq e1 e2
    | .neverTy, .neverTy => true
    | .neverRec m1 s1, .neverRec m2 s2 => Term.beq m1 m2 && Term.beq s1 s2
    | .trapAbort r1 c1, .trapAbort r2 c2 => r1 == r2 && Term.beq c1 c2
    | .ann t1 ty1, .ann t2 ty2 => Term.beq t1 t2 && Term.beq ty1 ty2
    | .capRef i1, .capRef i2 => i1 == i2
    | .pi k1 m1 d1 c1, .pi k2 m2 d2 c2 =>
      k1 == k2 && m1 == m2 && Term.beq d1 d2 && Term.beq c1 c2
    | .lam b1, .lam b2 => Term.beq b1 b2
    | .app f1 a1, .app f2 a2 => Term.beq f1 f2 && Term.beq a1 a2
    | .var i1, .var i2 => i1 == i2
    | .defRef i1, .defRef i2 => i1 == i2
    | .letIn m1 ty1 v1 b1, .letIn m2 ty2 v2 b2 =>
      m1 == m2 && Term.beq ty1 ty2 && Term.beq v1 v2 && Term.beq b1 b2
    | .intLit v1, .intLit v2 => v1 == v2
    | .primBin o1 t1 l1 r1, .primBin o2 t2 l2 r2 =>
      o1 == o2 && t1 == t2 && Term.beq l1 l2 && Term.beq r1 r2
    | .tupleTy f1, .tupleTy f2 => Term.beqList f1 f2
    | .tupleLit e1, .tupleLit e2 => Term.beqList e1 e2
    | .tupleProj i1 a1 t1, .tupleProj i2 a2 t2 =>
      i1 == i2 && a1 == a2 && Term.beq t1 t2
    | .refineTy t1 p1, .refineTy t2 p2 => Term.beq t1 t2 && Term.beq p1 p2
    | .baseOf t1, .baseOf t2 => Term.beq t1 t2
    | .refineMk v1 p1, .refineMk v2 p2 => Term.beq v1 v2 && Term.beq p1 p2
    | .unrefine t1, .unrefine t2 => Term.beq t1 t2
    | .proofOf t1, .proofOf t2 => Term.beq t1 t2
    | .liftTy d1 t1, .liftTy d2 t2 => d1 == d2 && Term.beq t1 t2
    | .lift v1, .lift v2 => Term.beq v1 v2
    | .lower v1, .lower v2 => Term.beq v1 v2
    | .prop, .prop => true
    | .propTrue, .propTrue => true
    | .propAnd l1 r1, .propAnd l2 r2 => Term.beq l1 l2 && Term.beq r1 r2
    | .predOf t1 v1, .predOf t2 v2 => Term.beq t1 t2 && Term.beq v1 v2
    | .propAndIntro l1 r1, .propAndIntro l2 r2 =>
      Term.beq l1 l2 && Term.beq r1 r2
    | .propWeaken p1 t1, .propWeaken p2 t2 => Term.beq p1 p2 && Term.beq t1 t2
    | .liaProof ty1 p1 t1 c1, .liaProof ty2 p2 t2 c2 =>
      ty1 == ty2 && Term.beq p1 p2 && Term.beq t1 t2 && c1 == c2
    | .intEqSubst ty1 m1 l1 r1 p1 b1, .intEqSubst ty2 m2 l2 r2 p2 b2 =>
      ty1 == ty2 && Term.beq m1 m2 && Term.beq l1 l2 && Term.beq r1 r2 &&
        Term.beq p1 p2 && Term.beq b1 b2
    | .isTrue c1, .isTrue c2 => Term.beq c1 c2
    | .trueIntro, .trueIntro => true
    | .falseElim p1, .falseElim p2 => Term.beq p1 p2
    | .divUnchecked o1 t1 l1 r1 nz1 no1, .divUnchecked o2 t2 l2 r2 nz2 no2 =>
      o1 == o2 && t1 == t2 && Term.beq l1 l2 && Term.beq r1 r2 &&
        Term.beq nz1 nz2 && Term.beq no1 no2
    | .recCall d1 a1 p1, .recCall d2 a2 p2 =>
      d1 == d2 && Term.beqList a1 a2 && Term.beq p1 p2
    | _, _ => false

  @[expose] public def Term.beqList : List Term -> List Term -> Bool
    | [], [] => true
    | x :: xs, y :: ys => Term.beq x y && Term.beqList xs ys
    | _, _ => false
end

public instance : BEq Term where
  beq := Term.beq

public theorem Term.eq_space_zero_of_beq {t : Term}
    (h : (t == .space 0) = true) : t = .space 0 := by
  cases t with
  | space lvl =>
    have hEq : lvl = 0 := beq_iff_eq.mp h
    rw [hEq]
  | _ => cases h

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
  name      : String
  unfold    : Bool
  piKind    : PiKind
  params    : List CParam
  retTy     : Term
  body      : Term
  decreases : Option (Prod IntType Term) := none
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

mutual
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
    | .tupleTy fs => 1 + termListSize fs
    | .tupleLit es => 1 + termListSize es
    | .tupleProj _ _ t => 1 + termSize t
    | .refineTy ty pred => 1 + termSize ty + termSize pred
    | .baseOf ty => 1 + termSize ty
    | .refineMk v p => 1 + termSize v + termSize p
    | .unrefine t => 1 + termSize t
    | .proofOf t => 1 + termSize t
    | .liftTy _ ty => 1 + termSize ty
    | .lift v => 1 + termSize v
    | .lower v => 1 + termSize v
    | .prop | .propTrue | .trueIntro => 1
    | .propAnd l r => 1 + termSize l + termSize r
    | .predOf ty v => 1 + termSize ty + termSize v
    | .propAndIntro l r => 1 + termSize l + termSize r
    | .propWeaken p tgt => 1 + termSize p + termSize tgt
    | .liaProof _ p tgt _ => 1 + termSize p + termSize tgt
    | .intEqSubst _ motive lhs rhs eqProof body =>
      1 + termSize motive + termSize lhs + termSize rhs + termSize eqProof +
        termSize body
    | .isTrue c => 1 + termSize c
    | .falseElim p => 1 + termSize p
    | .divUnchecked _ _ l r nz noOv =>
      1 + termSize l + termSize r + termSize nz + termSize noOv
    | .recCall _ args decProof =>
      1 + termListSize args + termSize decProof

  @[expose] public def termListSize : List Term -> Nat
    | [] => 0
    | x :: xs => termSize x + termListSize xs
end

public theorem termSize_pos (t : Term) : 0 < termSize t := by
  cases t <;> simp [termSize] <;> omega

/-- Builds the nested `Pi` type of a top-level definition. -/
@[expose] public def buildDefPi (kind : PiKind) :
    List CParam -> Term -> Term
  | [], retTy => retTy
  | p :: ps, retTy => .pi kind p.mult p.ty (buildDefPi kind ps retTy)

mutual
  /-- Syntactic fuel-free check that a term uses no capabilities. -/
  @[expose] public def isNoCapTerm (prog : CProgram) (capMask : List Bool) :
      Term -> Bool
    | .space _ | .intTy _ | .unitTy | .unitLit | .boolTy | .boolLit _
    | .neverTy | .intLit _ | .prop | .propTrue | .trueIntro => true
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
    | .tupleTy fs => isNoCapFields prog capMask fs
    | .tupleLit es => isNoCapList prog capMask es
    | .refineTy ty pred =>
      isNoCapTerm prog capMask ty && isNoCapTerm prog (false :: capMask) pred
    | .propAnd l r =>
      isNoCapTerm prog capMask l && isNoCapTerm prog (false :: capMask) r
    | .refineMk a b | .predOf a b | .propAndIntro a b | .propWeaken a b
    | .liaProof _ a b _ =>
      isNoCapTerm prog capMask a && isNoCapTerm prog capMask b
    | .intEqSubst _ motive lhs rhs eqProof body =>
      isNoCapTerm prog (false :: capMask) motive &&
        isNoCapTerm prog capMask lhs && isNoCapTerm prog capMask rhs &&
        isNoCapTerm prog capMask eqProof && isNoCapTerm prog capMask body
    | .tupleProj _ _ p | .baseOf p | .unrefine p | .proofOf p
    | .liftTy _ p | .lift p | .lower p | .isTrue p | .falseElim p =>
      isNoCapTerm prog capMask p
    | .divUnchecked _ _ l r nz noOv =>
      isNoCapTerm prog capMask l && isNoCapTerm prog capMask r &&
        isNoCapTerm prog capMask nz && isNoCapTerm prog capMask noOv
    | .recCall id args decProof =>
      let defPure := match prog.defs[id]? with
        | some d => d.piKind == .pure
        | none => false
      defPure && isNoCapList prog capMask args &&
        isNoCapTerm prog capMask decProof

  @[expose] public def isNoCapFields (prog : CProgram) (capMask : List Bool) :
      List Term -> Bool
    | [] => true
    | f :: fs =>
      isNoCapTerm prog capMask f && isNoCapFields prog (false :: capMask) fs

  @[expose] public def isNoCapList (prog : CProgram) (capMask : List Bool) :
      List Term -> Bool
    | [] => true
    | e :: es =>
      isNoCapTerm prog capMask e && isNoCapList prog capMask es
end

mutual
  @[expose] public def termHasFreeVar (depth : Nat) : Term -> Bool
    | .space _ | .cap | .intTy _ | .unitTy | .unitLit | .boolTy | .boolLit _
    | .neverTy | .capRef _ | .defRef _ | .intLit _ | .prop | .propTrue
    | .trueIntro => false
    | .var ix => ix == depth
    | .unitRec m s b =>
      termHasFreeVar (depth + 1) m || termHasFreeVar depth s ||
        termHasFreeVar depth b
    | .boolRec m s t e =>
      termHasFreeVar (depth + 1) m || termHasFreeVar depth s ||
        termHasFreeVar (depth + 1) t || termHasFreeVar (depth + 1) e
    | .neverRec m s =>
      termHasFreeVar (depth + 1) m || termHasFreeVar depth s
    | .trapAbort _ c | .tupleProj _ _ c | .baseOf c | .unrefine c
    | .proofOf c | .liftTy _ c | .lift c | .lower c | .isTrue c
    | .falseElim c => termHasFreeVar depth c
    | .ann t ty | .app t ty | .primBin _ _ t ty | .refineMk t ty
    | .predOf t ty | .propAndIntro t ty | .propWeaken t ty
    | .liaProof _ t ty _ =>
      termHasFreeVar depth t || termHasFreeVar depth ty
    | .intEqSubst _ motive lhs rhs eqProof body =>
      termHasFreeVar (depth + 1) motive || termHasFreeVar depth lhs ||
        termHasFreeVar depth rhs || termHasFreeVar depth eqProof ||
        termHasFreeVar depth body
    | .pi _ _ a b | .refineTy a b | .propAnd a b =>
      termHasFreeVar depth a || termHasFreeVar (depth + 1) b
    | .tupleTy fs => fieldsHaveFreeVar depth fs
    | .tupleLit es => listHasFreeVar depth es
    | .lam b => termHasFreeVar (depth + 1) b
    | .letIn _ ty v b =>
      termHasFreeVar depth ty || termHasFreeVar depth v ||
        termHasFreeVar (depth + 1) b
    | .divUnchecked _ _ l r nz noOv =>
      termHasFreeVar depth l || termHasFreeVar depth r ||
        termHasFreeVar depth nz || termHasFreeVar depth noOv
    | .recCall _ args decProof =>
      listHasFreeVar depth args || termHasFreeVar depth decProof

  @[expose] public def fieldsHaveFreeVar (depth : Nat) : List Term -> Bool
    | [] => false
    | f :: fs => termHasFreeVar depth f || fieldsHaveFreeVar (depth + 1) fs

  @[expose] public def listHasFreeVar (depth : Nat) : List Term -> Bool
    | [] => false
    | e :: es => termHasFreeVar depth e || listHasFreeVar depth es
end

mutual
  @[expose] public def shiftTerm (delta cutoff : Nat) : Term -> Term
    | .space l => .space l
    | .cap => .cap
    | .intTy ty => .intTy ty
    | .unitTy => .unitTy
    | .unitLit => .unitLit
    | .unitRec m s b =>
      .unitRec (shiftTerm delta (cutoff + 1) m) (shiftTerm delta cutoff s)
        (shiftTerm delta cutoff b)
    | .boolTy => .boolTy
    | .boolLit b => .boolLit b
    | .boolRec m s t e =>
      .boolRec (shiftTerm delta (cutoff + 1) m) (shiftTerm delta cutoff s)
        (shiftTerm delta (cutoff + 1) t) (shiftTerm delta (cutoff + 1) e)
    | .neverTy => .neverTy
    | .neverRec m s =>
      .neverRec (shiftTerm delta (cutoff + 1) m) (shiftTerm delta cutoff s)
    | .trapAbort r c => .trapAbort r (shiftTerm delta cutoff c)
    | .ann t ty => .ann (shiftTerm delta cutoff t) (shiftTerm delta cutoff ty)
    | .capRef id => .capRef id
    | .pi k m d c =>
      .pi k m (shiftTerm delta cutoff d) (shiftTerm delta (cutoff + 1) c)
    | .lam b => .lam (shiftTerm delta (cutoff + 1) b)
    | .app f a => .app (shiftTerm delta cutoff f) (shiftTerm delta cutoff a)
    | .var ix => if ix < cutoff then .var ix else .var (ix + delta)
    | .defRef id => .defRef id
    | .letIn m ty v b =>
      .letIn m (shiftTerm delta cutoff ty) (shiftTerm delta cutoff v)
        (shiftTerm delta (cutoff + 1) b)
    | .intLit v => .intLit v
    | .primBin op ty l r =>
      .primBin op ty (shiftTerm delta cutoff l) (shiftTerm delta cutoff r)
    | .tupleTy fs => .tupleTy (shiftFields delta cutoff fs)
    | .tupleLit es => .tupleLit (shiftList delta cutoff es)
    | .tupleProj ix ar t => .tupleProj ix ar (shiftTerm delta cutoff t)
    | .refineTy ty pred =>
      .refineTy (shiftTerm delta cutoff ty)
        (shiftTerm delta (cutoff + 1) pred)
    | .baseOf ty => .baseOf (shiftTerm delta cutoff ty)
    | .refineMk v p =>
      .refineMk (shiftTerm delta cutoff v) (shiftTerm delta cutoff p)
    | .unrefine t => .unrefine (shiftTerm delta cutoff t)
    | .proofOf t => .proofOf (shiftTerm delta cutoff t)
    | .liftTy d ty => .liftTy d (shiftTerm delta cutoff ty)
    | .lift v => .lift (shiftTerm delta cutoff v)
    | .lower v => .lower (shiftTerm delta cutoff v)
    | .prop => .prop
    | .propTrue => .propTrue
    | .propAnd l r =>
      .propAnd (shiftTerm delta cutoff l) (shiftTerm delta (cutoff + 1) r)
    | .predOf ty v =>
      .predOf (shiftTerm delta cutoff ty) (shiftTerm delta cutoff v)
    | .propAndIntro l r =>
      .propAndIntro (shiftTerm delta cutoff l) (shiftTerm delta cutoff r)
    | .propWeaken p tgt =>
      .propWeaken (shiftTerm delta cutoff p) (shiftTerm delta cutoff tgt)
    | .liaProof ty p tgt c =>
      .liaProof ty (shiftTerm delta cutoff p) (shiftTerm delta cutoff tgt) c
    | .intEqSubst ty motive lhs rhs eqProof body =>
      .intEqSubst ty (shiftTerm delta (cutoff + 1) motive)
        (shiftTerm delta cutoff lhs) (shiftTerm delta cutoff rhs)
        (shiftTerm delta cutoff eqProof) (shiftTerm delta cutoff body)
    | .isTrue c => .isTrue (shiftTerm delta cutoff c)
    | .trueIntro => .trueIntro
    | .falseElim p => .falseElim (shiftTerm delta cutoff p)
    | .divUnchecked op ty l r nz noOv =>
      .divUnchecked op ty (shiftTerm delta cutoff l) (shiftTerm delta cutoff r)
        (shiftTerm delta cutoff nz) (shiftTerm delta cutoff noOv)
    | .recCall id args decProof =>
      .recCall id (shiftList delta cutoff args)
        (shiftTerm delta cutoff decProof)

  @[expose] public def shiftFields (delta cutoff : Nat) :
      List Term -> List Term
    | [] => []
    | f :: fs => shiftTerm delta cutoff f :: shiftFields delta (cutoff + 1) fs

  @[expose] public def shiftList (delta cutoff : Nat) : List Term -> List Term
    | [] => []
    | e :: es => shiftTerm delta cutoff e :: shiftList delta cutoff es
end

end Fun.Core
