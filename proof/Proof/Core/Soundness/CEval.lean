module

public import Fun.Core.NbE
import all Fun.Core.NbE
public import Proof.Lower.Erase

namespace Proof.Core

open Fun.Common
open Fun.Core
open Fun.Lower
open Fun.Runtime
open Proof.Lower
open Proof.Runtime

-- Upper bound on universe sort levels required by a Core term.
-- Eliminators, variables, and definitions have floor `1` because a well-typed
-- value of sort `Space 1` can be lifted by `Lift`.
mutual
  @[expose] public def termMaxSort : Term → Nat
    | .space lvl => lvl + 1
    | .prop => 1
    | .cap | .intTy _ | .unitTy | .unitLit | .boolTy | .boolLit _
    | .neverTy | .capRef _ | .intLit _ | .propTrue | .trueIntro => 0
    | .var _ | .defRef _ => 1
    | .unitRec m s b =>
      Nat.max 1 (Nat.max (termMaxSort m)
        (Nat.max (termMaxSort s) (termMaxSort b)))
    | .boolRec m s t e =>
      Nat.max 1 (Nat.max (termMaxSort m)
        (Nat.max (termMaxSort s) (Nat.max (termMaxSort t) (termMaxSort e))))
    | .neverRec m s => Nat.max 1 (Nat.max (termMaxSort m) (termMaxSort s))
    | .trapAbort _ c => termMaxSort c
    | .ann t ty => Nat.max 1 (Nat.max (termMaxSort t) (termMaxSort ty))
    | .pi _ _ a b | .primBin _ _ a b | .refineTy a b | .propAnd a b
    | .predOf a b | .propAndIntro a b =>
      Nat.max (termMaxSort a) (termMaxSort b)
    | .refineMk a b => Nat.max 1 (Nat.max (termMaxSort a) (termMaxSort b))
    | .propWeaken p tgt | .liaProof _ p tgt _ =>
      Nat.max 1 (Nat.max (termMaxSort p) (termMaxSort tgt))
    | .intEqSubst _ m l r p b =>
      Nat.max 1 (Nat.max (termMaxSort m)
        (Nat.max (termMaxSort l)
          (Nat.max (termMaxSort r)
            (Nat.max (termMaxSort p) (termMaxSort b)))))
    | .app a b => Nat.max 1 (Nat.max (termMaxSort a) (termMaxSort b))
    | .lam b | .lift b | .isTrue b | .falseElim b | .baseOf b =>
      termMaxSort b
    | .tupleTy fs => termMaxSortList fs
    | .tupleLit es => termMaxSortList es
    | .tupleProj _ _ t | .unrefine t | .proofOf t | .lower t =>
      Nat.max 1 (termMaxSort t)
    | .letIn _ ty v b =>
      Nat.max 1 (Nat.max (termMaxSort ty)
        (Nat.max (termMaxSort v) (termMaxSort b)))
    | .liftTy delta ty => delta + termMaxSort ty
    | .divUnchecked _ _ l r nz noOv =>
      Nat.max (termMaxSort l)
        (Nat.max (termMaxSort r)
          (Nat.max (termMaxSort nz) (termMaxSort noOv)))
    | .recCall _ args decProof =>
      Nat.max 1 (Nat.max (termMaxSortList args) (termMaxSort decProof))

  @[expose] public def termMaxSortList : List Term → Nat
    | [] => 0
    | t :: ts => Nat.max (termMaxSort t) (termMaxSortList ts)
end

@[expose] public def defMaxSort (d : CDef) : Nat :=
  let paramMax := d.params.foldl (fun acc p => Nat.max acc (termMaxSort p.ty)) 0
  let decMax := match d.decreases with
    | none => 0
    | some (_, mTerm) => termMaxSort mTerm
  Nat.max paramMax
    (Nat.max decMax (Nat.max (termMaxSort d.retTy) (termMaxSort d.body)))

/-- Decidable syntactic check that every definition in `prog` (including any
    unused `.cap` defs) has inferred term sorts bounded by `maxLvl`
    (`termMaxSort (.space lvl) = lvl + 1`, so `maxLvl = 2` covers `.space 1`
    and `Lift 2` but not `.space 2` used as a term). -/
@[expose] public def progSpaceBounded (maxLvl : Nat) (prog : CProgram) : Bool :=
  prog.defs.all (fun d => decide (defMaxSort d ≤ maxLvl))

-- Closed pure semantic values (neutral-free, living in `Type 0`).
mutual
  /-- Closed pure semantic value. -/
  public inductive CVal : Type 0 where
    | space     (lvl : Nat)
    | intTy     (ty : IntType)
    | unitTy
    | boolTy
    | neverTy
    | prop
    | propTrue
    | propAnd   (left : CVal) (right : CClosure)
    | isTrue    (cond : CVal)
    | pi        (mult : Mult) (dom : CVal) (cod : CClosure)
    | tupleTy   (baseOnly : Bool) (env : List CVal) (fields : List Term)
    | refineTy  (ty : CVal) (pred : CClosure)
    | liftTy    (delta : Nat) (ty : CVal)
    | intLit    (v : IntVal)
    | bool      (b : Bool)
    | unit
    | trueIntro
    | lam       (cl : CClosure)
    | tupleLit  (elems : List CVal)
    | lift      (v : CVal)

  public structure CClosure : Type 0 where
    env  : List CVal
    body : Term
end

public theorem CClosure.env_mk (e : List CVal) (b : Term) :
    (CClosure.mk e b).env = e := by rfl

public theorem CClosure.body_mk (e : List CVal) (b : Term) :
    (CClosure.mk e b).body = b := by rfl

public theorem Closure.env_mk (e : List Val) (b : Term) :
    (Closure.mk e b).env = e := by rfl

public theorem Closure.body_mk (e : List Val) (b : Term) :
    (Closure.mk e b).body = b := by rfl

/-- Evaluates a pure binary primitive on closed `IntVal` values. -/
@[expose] public def evalPureCVal (op : CoreBinOp) (a b : IntVal) : CVal :=
  match op with
  | .wrappingAdd =>
    match a.wrappingAdd? b with
    | some res => .intLit res
    | none => .intLit a
  | .wrappingSub =>
    match a.wrappingSub? b with
    | some res => .intLit res
    | none => .intLit a
  | .wrappingMul =>
    match a.wrappingMul? b with
    | some res => .intLit res
    | none => .intLit a
  | .eq =>
    match a.eq? b with
    | some res => .bool res
    | none => .bool false
  | .ne =>
    match a.ne? b with
    | some res => .bool res
    | none => .bool false
  | .lt =>
    match a.lt? b with
    | some res => .bool res
    | none => .bool false
  | .le =>
    match a.le? b with
    | some res => .bool res
    | none => .bool false

public theorem evalPureCVal_eq_iff_beq {a b : IntVal} (h : a.ty = b.ty) :
    evalPureCVal .eq a b = .bool (a == b) := by
  simp only [evalPureCVal, IntVal.eq?_eq_some h]
  congr 1
  apply Bool.eq_iff_iff.mpr
  have hIff := IntVal.eq?_iff a b
  rw [IntVal.eq?_eq_some h, Option.some.injEq] at hIff
  simpa [beq_iff_eq] using hIff

public theorem evalPureCVal_ne_iff_bne {a b : IntVal} (h : a.ty = b.ty) :
    evalPureCVal .ne a b = .bool (a != b) := by
  simp only [evalPureCVal, IntVal.ne?_eq_some h]
  congr 1
  apply Bool.eq_iff_iff.mpr
  have hIff := IntVal.ne?_iff a b
  rw [IntVal.ne?_eq_some h, Option.some.injEq] at hIff
  simpa [bne_iff_ne, h] using hIff

public theorem evalPureCVal_wrappingAdd_eq {a b res : IntVal}
    (h : a.wrappingAdd? b = some res) :
    evalPureCVal .wrappingAdd a b = .intLit res := by
  simp [evalPureCVal, h]

public theorem evalPureCVal_wrappingSub_eq {a b res : IntVal}
    (h : a.wrappingSub? b = some res) :
    evalPureCVal .wrappingSub a b = .intLit res := by
  simp [evalPureCVal, h]

public theorem evalPureCVal_wrappingMul_eq {a b res : IntVal}
    (h : a.wrappingMul? b = some res) :
    evalPureCVal .wrappingMul a b = .intLit res := by
  simp [evalPureCVal, h]

@[expose] public def evalCoreDivOp (op : CoreDivOp) (a b : IntVal) :
    Option IntVal :=
  match op with
  | .div => IntVal.div? a b
  | .rem => IntVal.rem? a b

@[expose] public def evalBitVecDivOp (op : CoreDivOp) (ty : IntType)
    (lv rv : BitVec ty.width.bits) : BitVec ty.width.bits :=
  match op with
  | .div => if ty.signed then BitVec.sdiv lv rv else BitVec.udiv lv rv
  | .rem => if ty.signed then BitVec.srem lv rv else BitVec.umod lv rv

public theorem evalCoreDivOp_eq_some (op : CoreDivOp) {ty : IntType}
    (lv rv : BitVec ty.width.bits) :
    evalCoreDivOp op ⟨ty, lv⟩ ⟨ty, rv⟩ =
      some ⟨ty, evalBitVecDivOp op ty lv rv⟩ := by
  cases op <;> simp [evalCoreDivOp, evalBitVecDivOp, IntVal.div?, IntVal.rem?,
    IntVal.castBits]

public theorem evalPureCVal_eq_eq {a b : IntVal} {res : Bool}
    (h : a.eq? b = some res) :
    evalPureCVal .eq a b = .bool res := by
  simp [evalPureCVal, h]

public theorem evalPureCVal_ne_eq {a b : IntVal} {res : Bool}
    (h : a.ne? b = some res) :
    evalPureCVal .ne a b = .bool res := by
  simp [evalPureCVal, h]

public theorem evalPureCVal_lt_eq {a b : IntVal} {res : Bool}
    (h : a.lt? b = some res) :
    evalPureCVal .lt a b = .bool res := by
  simp [evalPureCVal, h]

public theorem evalPureCVal_le_eq {a b : IntVal} {res : Bool}
    (h : a.le? b = some res) :
    evalPureCVal .le a b = .bool res := by
  simp [evalPureCVal, h]

@[expose] public def baseOfCVal : CVal → Option CVal
  | .intTy ty => some (.intTy ty)
  | .boolTy => some .boolTy
  | .unitTy => some .unitTy
  | .neverTy => some .neverTy
  | .pi m d c => some (.pi m d c)
  | .liftTy d t => some (.liftTy d t)
  | .tupleTy _ env fs => some (.tupleTy true env fs)
  | .refineTy t _ => baseOfCVal t
  | _ => none

private def cvalRefineDepth : CVal → Nat
  | .refineTy t _ => cvalRefineDepth t + 1
  | _ => 0

public theorem baseOfCVal_idem :
    ∀ {c b : CVal}, baseOfCVal c = some b → baseOfCVal b = some b
  | .refineTy t _, _, h => by
    simp only [baseOfCVal] at h
    exact baseOfCVal_idem h
  | .intTy _, _, h => by simp [baseOfCVal] at h; subst h; simp [baseOfCVal]
  | .boolTy, _, h => by simp [baseOfCVal] at h; subst h; simp [baseOfCVal]
  | .unitTy, _, h => by simp [baseOfCVal] at h; subst h; simp [baseOfCVal]
  | .neverTy, _, h => by simp [baseOfCVal] at h; subst h; simp [baseOfCVal]
  | .pi _ _ _, _, h => by simp [baseOfCVal] at h; subst h; simp [baseOfCVal]
  | .liftTy _ _, _, h => by simp [baseOfCVal] at h; subst h; simp [baseOfCVal]
  | .tupleTy _ _ _, _, h => by
    simp [baseOfCVal] at h; subst h; simp [baseOfCVal]
  | .space _, _, h => by simp [baseOfCVal] at h
  | .unit, _, h => by simp [baseOfCVal] at h
  | .bool _, _, h => by simp [baseOfCVal] at h
  | .lam _, _, h => by simp [baseOfCVal] at h
  | .intLit _, _, h => by simp [baseOfCVal] at h
  | .tupleLit _, _, h => by simp [baseOfCVal] at h
  | .lift _, _, h => by simp [baseOfCVal] at h
  | .prop, _, h => by simp [baseOfCVal] at h
  | .propTrue, _, h => by simp [baseOfCVal] at h
  | .propAnd _ _, _, h => by simp [baseOfCVal] at h
  | .isTrue _, _, h => by simp [baseOfCVal] at h
  | .trueIntro, _, h => by simp [baseOfCVal] at h
termination_by c _ _ => cvalRefineDepth c
decreasing_by simp [cvalRefineDepth]

@[expose] public def mkPropAndCVal (p q : CVal) : CVal :=
  match p, q with
  | .propTrue, _ => q
  | _, .propTrue => p
  | _, _ => .propAnd p { env := [q], body := .var 1 }

public inductive IsPropCVal : CVal → Prop where
  | propTrue : IsPropCVal .propTrue
  | isTrue (c : CVal) : IsPropCVal (.isTrue c)
  | propAnd (l : CVal) (r : CClosure) : IsPropCVal (.propAnd l r)
  | pi (m : Mult) (d : CVal) (c : CClosure) : IsPropCVal (.pi m d c)

public theorem mkPropAndCVal_isProp {p q : CVal}
    (hp : IsPropCVal p) (hq : IsPropCVal q) :
    IsPropCVal (mkPropAndCVal p q) := by
  cases p <;> cases q <;> first
    | exact hp | exact hq | exact .propAnd _ _ | cases hp | cases hq

mutual
  /-- Closed big-step evaluation unfolding all pure definitions (opaque or
      `#[unfold]`) and reducing `divUnchecked` only on non-zero, non-overflow
      operands. -/
  public inductive CEval (prog : CProgram) :
      List CVal → Term → CVal → Prop where
    | space (env : List CVal) (lvl : Nat) :
      CEval prog env (.space lvl) (.space lvl)
    | intTy (env : List CVal) (ty : IntType) :
      CEval prog env (.intTy ty) (.intTy ty)
    | unitTy (env : List CVal) : CEval prog env .unitTy .unitTy
    | unitLit (env : List CVal) : CEval prog env .unitLit .unit
    | boolTy (env : List CVal) : CEval prog env .boolTy .boolTy
    | boolLit (env : List CVal) (b : Bool) :
      CEval prog env (.boolLit b) (.bool b)
    | neverTy (env : List CVal) : CEval prog env .neverTy .neverTy
    | prop (env : List CVal) : CEval prog env .prop .prop
    | propTrue (env : List CVal) : CEval prog env .propTrue .propTrue
    | trueIntro (env : List CVal) : CEval prog env .trueIntro .trueIntro
    | intLit (env : List CVal) (v : IntVal) :
      CEval prog env (.intLit v) (.intLit v)
    | var {env : List CVal} {ix : Nat} {c : CVal} :
      env[ix]? = some c → CEval prog env (.var ix) c
    | defRef {env : List CVal} {id : Nat} {d : CDef} {c : CVal} :
      prog.defs[id]? = some d →
      d.piKind = .pure →
      CEval prog [] (wrapLams d.params.length d.body) c →
      CEval prog env (.defRef id) c
    | pi {env : List CVal} {m : Mult} {dom cod : Term} {domC : CVal} :
      CEval prog env dom domC →
      CEval prog env (.pi .pure m dom cod) (.pi m domC { env, body := cod })
    | lam (env : List CVal) (body : Term) :
      CEval prog env (.lam body) (.lam { env, body })
    | app {env : List CVal} {fn arg : Term} {cl : CClosure} {a c : CVal} :
      CEval prog env fn (.lam cl) →
      CEval prog env arg a →
      CEval prog (a :: cl.env) cl.body c →
      CEval prog env (.app fn arg) c
    | appTrueIntro {env : List CVal} {fn arg : Term} :
      CEval prog env fn .trueIntro →
      CEval prog env (.app fn arg) .trueIntro
    | letIn {env : List CVal} {m : Mult} {ty val body : Term} {v c : CVal} :
      CEval prog env val v →
      CEval prog (v :: env) body c →
      CEval prog env (.letIn m ty val body) c
    | primBin {env : List CVal} {op : CoreBinOp} {ty : IntType} {l r : Term}
        {lv rv : IntVal} :
      lv.ty = ty →
      rv.ty = ty →
      CEval prog env l (.intLit lv) →
      CEval prog env r (.intLit rv) →
      CEval prog env (.primBin op ty l r) (evalPureCVal op lv rv)
    | divUnchecked {env : List CVal} {op : CoreDivOp} {ty : IntType}
        {l r nz noOv : Term} {a b q : IntVal} :
      a.ty = ty →
      b.ty = ty →
      b.isZero = false →
      IntVal.isDivOverflow a b = false →
      evalCoreDivOp op a b = some q →
      CEval prog env l (.intLit a) →
      CEval prog env r (.intLit b) →
      CEval prog env (.divUnchecked op ty l r nz noOv) (.intLit q)
    | unitRec {env : List CVal} {m s b : Term} {c : CVal} :
      CEval prog env s .unit →
      CEval prog env b c →
      CEval prog env (.unitRec m s b) c
    | boolRecTrue {env : List CVal} {m s t e : Term} {c : CVal} :
      CEval prog env s (.bool true) →
      CEval prog (.trueIntro :: env) t c →
      CEval prog env (.boolRec m s t e) c
    | boolRecFalse {env : List CVal} {m s t e : Term} {c : CVal} :
      CEval prog env s (.bool false) →
      CEval prog (.trueIntro :: env) e c →
      CEval prog env (.boolRec m s t e) c
    | ann {env : List CVal} {t ty : Term} {c : CVal} :
      CEval prog env t c → CEval prog env (.ann t ty) c
    | tupleTy (env : List CVal) (fields : List Term) :
      CEval prog env (.tupleTy fields) (.tupleTy false env fields)
    | tupleLit {env : List CVal} {es : List Term} {cs : List CVal} :
      CEvalList prog env es cs →
      CEval prog env (.tupleLit es) (.tupleLit cs)
    | tupleProj {env : List CVal} {ix arity : Nat} {t : Term}
        {cs : List CVal} {c : CVal} :
      CEval prog env t (.tupleLit cs) →
      cs.length = arity →
      cs[ix]? = some c →
      CEval prog env (.tupleProj ix arity t) c
    | refineTy {env : List CVal} {ty pred : Term} {cTy : CVal} :
      CEval prog env ty cTy →
      CEval prog env (.refineTy ty pred) (.refineTy cTy { env, body := pred })
    | baseOf {env : List CVal} {ty : Term} {tc bc : CVal} :
      CEval prog env ty tc →
      baseOfCVal tc = some bc →
      CEval prog env (.baseOf ty) bc
    | refineMk {env : List CVal} {v p : Term} {c : CVal} :
      CEval prog env v c → CEval prog env (.refineMk v p) c
    | unrefine {env : List CVal} {t : Term} {c : CVal} :
      CEval prog env t c → CEval prog env (.unrefine t) c
    | proofOf {env : List CVal} {t : Term} {c : CVal} :
      CEval prog env t c → CEval prog env (.proofOf t) .trueIntro
    | liftTy {env : List CVal} {d : Nat} {ty : Term} {c : CVal} :
      CEval prog env ty c → CEval prog env (.liftTy d ty) (.liftTy d c)
    | lift {env : List CVal} {v : Term} {c : CVal} :
      CEval prog env v c → CEval prog env (.lift v) (.lift c)
    | lower {env : List CVal} {v : Term} {c : CVal} :
      CEval prog env v (.lift c) → CEval prog env (.lower v) c
    | propAndTrueLeft {env : List CVal} {l r : Term} {c : CVal} :
      IsPropCVal c →
      CEval prog env l .propTrue →
      CEval prog (.trueIntro :: env) r c →
      CEval prog env (.propAnd l r) c
    | propAndTrueRight {l : Term} {cl : CVal} :
      IsPropCVal cl →
      CEval prog [.propTrue] l cl →
      cl ≠ .propTrue →
      CEval prog [.propTrue] (.propAnd l (.var 1)) cl
    | propAnd {env : List CVal} {l r : Term} {cl : CVal} :
      CEval prog env l cl →
      cl ≠ .propTrue →
      (r ≠ .var 1 ∨ env ≠ [.propTrue]) →
      CEval prog env (.propAnd l r) (.propAnd cl { env, body := r })
    | predOf {env : List CVal} {ty val : Term} {tc cv c : CVal} :
      CEval prog env ty tc →
      CEval prog env val cv →
      PredOfCVal prog tc cv c →
      CEval prog env (.predOf ty val) c
    | propAndIntro (env : List CVal) (l r : Term) :
      CEval prog env (.propAndIntro l r) .trueIntro
    | propWeaken (env : List CVal) (p tgt : Term) :
      CEval prog env (.propWeaken p tgt) .trueIntro
    | liaProof (env : List CVal) (ty : IntType) (p tgt : Term)
        (cert : LiaCert) :
      CEval prog env (.liaProof ty p tgt cert) .trueIntro
    | intEqSubst (env : List CVal) (ty : IntType)
        (motive lhs rhs eqProof body : Term) :
      CEval prog env (.intEqSubst ty motive lhs rhs eqProof body)
        .trueIntro
    | isTrue {env : List CVal} {cond : Term} {c : CVal} :
      CEval prog env cond c → CEval prog env (.isTrue cond) (.isTrue c)
    | recCall {env : List CVal} {defId : Nat} {args : List Term}
        {decProof : Term} {d : CDef} {cArgs : List CVal} {c : CVal} :
      prog.defs[defId]? = some d →
      d.piKind = .pure →
      args.length = d.params.length →
      CEvalList prog env args cArgs →
      CEval prog cArgs.reverse d.body c →
      CEval prog env (.recCall defId args decProof) c

  public inductive CEvalList (prog : CProgram) :
      List CVal → List Term → List CVal → Prop where
    | nil {env : List CVal} : CEvalList prog env [] []
    | cons {env : List CVal} {a : Term} {as : List Term}
        {ca : CVal} {cas : List CVal} :
      CEval prog env a ca → CEvalList prog env as cas →
      CEvalList prog env (a :: as) (ca :: cas)

  public inductive PredOfTupleCVal (prog : CProgram) :
      List CVal → List Term → Nat → Nat → CVal → CVal → Prop where
    | nil (env : List CVal) (ix arity : Nat) (v : CVal) :
      PredOfTupleCVal prog env [] ix arity v .propTrue
    | cons {env : List CVal} {f : Term} {rest : List Term}
        {ix arity : Nat} {cs : List CVal} {fTy proj pHead pTail : CVal} :
      CEval prog env f fTy →
      cs.length = arity →
      cs[ix]? = some proj →
      PredOfCVal prog fTy proj pHead →
      PredOfTupleCVal prog (proj :: env) rest (ix + 1) arity
        (.tupleLit cs) pTail →
      PredOfTupleCVal prog env (f :: rest) ix arity (.tupleLit cs)
        (mkPropAndCVal pHead pTail)

  public inductive PredOfCVal (prog : CProgram) :
      CVal → CVal → CVal → Prop where
    | intTy (ty : IntType) (v : CVal) : PredOfCVal prog (.intTy ty) v .propTrue
    | boolTy (v : CVal) : PredOfCVal prog .boolTy v .propTrue
    | unitTy (v : CVal) : PredOfCVal prog .unitTy v .propTrue
    | neverTy (v : CVal) : PredOfCVal prog .neverTy v .propTrue
    | pi (m : Mult) (d : CVal) (c : CClosure) (v : CVal) :
      PredOfCVal prog (.pi m d c) v .propTrue
    | liftTy (d : Nat) (t v : CVal) :
      PredOfCVal prog (.liftTy d t) v .propTrue
    | tupleBase (env : List CVal) (fs : List Term) (v : CVal) :
      PredOfCVal prog (.tupleTy true env fs) v .propTrue
    | tupleFull {env : List CVal} {fs : List Term} {v c : CVal} :
      PredOfTupleCVal prog env fs 0 fs.length v c →
      PredOfCVal prog (.tupleTy false env fs) v c
    | refineTrue {t : CVal} {pCl : CClosure} {v c : CVal} :
      IsPropCVal c →
      PredOfCVal prog t v .propTrue →
      CEval prog (.trueIntro :: v :: pCl.env)
        (.letIn .zero .propTrue (.refineMk (.var 1) (.var 0))
          (shiftTerm 2 1 pCl.body)) c →
      PredOfCVal prog (.refineTy t pCl) v c
    | refineAnd {t : CVal} {pCl : CClosure} {v pLeft : CVal} :
      PredOfCVal prog t v pLeft →
      pLeft ≠ .propTrue →
      PredOfCVal prog (.refineTy t pCl) v
        (.propAnd pLeft
          { env := v :: pCl.env
            body := .letIn .zero .propTrue (.refineMk (.var 1) (.var 0))
              (shiftTerm 2 1 pCl.body) })
end

public theorem PredOfCVal.of_baseOfCVal {prog : CProgram} :
    ∀ {tc bc : CVal} (cv : CVal),
      baseOfCVal tc = some bc → PredOfCVal prog bc cv .propTrue
  | .intTy _, _, cv, h => by cases h; exact .intTy _ cv
  | .boolTy, _, cv, h => by cases h; exact .boolTy cv
  | .unitTy, _, cv, h => by cases h; exact .unitTy cv
  | .neverTy, _, cv, h => by cases h; exact .neverTy cv
  | .pi _ _ _, _, cv, h => by cases h; exact .pi _ _ _ cv
  | .liftTy _ _, _, cv, h => by cases h; exact .liftTy _ _ cv
  | .tupleTy _ _ _, _, cv, h => by cases h; exact .tupleBase _ _ cv
  | .refineTy t _, _, cv, h => PredOfCVal.of_baseOfCVal (tc := t) cv h
  | .space _, _, _, h | .prop, _, _, h | .propTrue, _, _, h
  | .propAnd _ _, _, _, h | .isTrue _, _, _, h | .intLit _, _, _, h
  | .bool _, _, _, h | .unit, _, _, h | .trueIntro, _, _, h
  | .lam _, _, _, h | .tupleLit _, _, _, h | .lift _, _, _, h =>
    by cases h

mutual
  /-- Determinism of closed big-step evaluation. -/
  public theorem CEval_det {prog : CProgram} {env : List CVal} {t : Term}
      {c1 c2 : CVal} (h1 : CEval prog env t c1) (h2 : CEval prog env t c2) :
      c1 = c2 :=
    match h1 with
    | .space _ _ => by cases h2; rfl
    | .intTy _ _ => by cases h2; rfl
    | .unitTy _ => by cases h2; rfl
    | .unitLit _ => by cases h2; rfl
    | .boolTy _ => by cases h2; rfl
    | .boolLit _ _ => by cases h2; rfl
    | .neverTy _ => by cases h2; rfl
    | .prop _ => by cases h2; rfl
    | .propTrue _ => by cases h2; rfl
    | .trueIntro _ => by cases h2; rfl
    | .intLit _ _ => by cases h2; rfl
    | .lam _ _ => by cases h2; rfl
    | .tupleTy _ _ => by cases h2; rfl
    | .propAndIntro _ _ _ => by cases h2; rfl
    | .propWeaken _ _ _ | .liaProof _ _ _ _ _
    | .intEqSubst _ _ _ _ _ _ _ => by cases h2; rfl
    | .var hGet => by
      cases h2 with
      | var hGet2 => exact Option.some.inj (hGet.symm.trans hGet2)
    | .defRef hDef _ hEv1 => by
      cases h2 with
      | defRef hDef2 _ hEv2 =>
        have hd := Option.some.inj (hDef.symm.trans hDef2)
        subst hd
        exact CEval_det hEv1 hEv2
    | .pi hDom1 => by
      cases h2 with
      | pi hDom2 => rw [CEval_det hDom1 hDom2]
    | .app hFn1 hArg1 hBody1 => by
      cases h2 with
      | app hFn2 hArg2 hBody2 =>
        have hCl := CVal.lam.inj (CEval_det hFn1 hFn2)
        have hA := CEval_det hArg1 hArg2
        subst hCl; subst hA
        exact CEval_det hBody1 hBody2
      | appTrueIntro hFn2 => cases CEval_det hFn1 hFn2
    | .appTrueIntro hFn1 => by
      cases h2 with
      | app hFn2 _ _ => cases CEval_det hFn1 hFn2
      | appTrueIntro _ => rfl
    | .letIn hV1 hB1 => by
      cases h2 with
      | letIn hV2 hB2 =>
        have hEq := CEval_det hV1 hV2
        subst hEq
        exact CEval_det hB1 hB2
    | .primBin _ _ hL1 hR1 => by
      cases h2 with
      | primBin _ _ hL2 hR2 =>
        have hl := CVal.intLit.inj (CEval_det hL1 hL2)
        have hr := CVal.intLit.inj (CEval_det hR1 hR2)
        subst hl; subst hr; rfl
    | .divUnchecked _ _ _ _ hDiv1 hL1 hR1 => by
      cases h2 with
      | divUnchecked _ _ _ _ hDiv2 hL2 hR2 =>
        have hl := CVal.intLit.inj (CEval_det hL1 hL2)
        have hr := CVal.intLit.inj (CEval_det hR1 hR2)
        subst hl; subst hr
        have hq := Option.some.inj (hDiv1.symm.trans hDiv2)
        subst hq; rfl
    | .unitRec _ hB1 => by
      cases h2 with
      | unitRec _ hB2 => exact CEval_det hB1 hB2
    | .boolRecTrue hS1 hT1 => by
      cases h2 with
      | boolRecTrue _ hT2 => exact CEval_det hT1 hT2
      | boolRecFalse hS2 _ => cases CEval_det hS1 hS2
    | .boolRecFalse hS1 hE1 => by
      cases h2 with
      | boolRecTrue hS2 _ => cases CEval_det hS1 hS2
      | boolRecFalse _ hE2 => exact CEval_det hE1 hE2
    | .ann h1' => by
      cases h2 with
      | ann h2' => exact CEval_det h1' h2'
    | .tupleLit hEs1 => by
      cases h2 with
      | tupleLit hEs2 => rw [CEvalList_det hEs1 hEs2]
    | .tupleProj hT1 _ hGet1 => by
      cases h2 with
      | tupleProj hT2 _ hGet2 =>
        have hCs := CVal.tupleLit.inj (CEval_det hT1 hT2)
        subst hCs
        exact Option.some.inj (hGet1.symm.trans hGet2)
    | .refineTy hT1 => by
      cases h2 with
      | refineTy hT2 => rw [CEval_det hT1 hT2]
    | .baseOf hT1 hB1 => by
      cases h2 with
      | baseOf hT2 hB2 =>
        have hEq := CEval_det hT1 hT2
        subst hEq
        exact Option.some.inj (hB1.symm.trans hB2)
    | .refineMk hV1 => by
      cases h2 with
      | refineMk hV2 => exact CEval_det hV1 hV2
    | .unrefine hT1 => by
      cases h2 with
      | unrefine hT2 => exact CEval_det hT1 hT2
    | .proofOf _ => by
      cases h2 with
      | proofOf _ => rfl
    | .liftTy h1' => by
      cases h2 with
      | liftTy h2' => rw [CEval_det h1' h2']
    | .lift h1' => by
      cases h2 with
      | lift h2' => rw [CEval_det h1' h2']
    | .lower h1' => by
      cases h2 with
      | lower h2' => exact CVal.lift.inj (CEval_det h1' h2')
    | .propAndTrueLeft _ hL1 hR1 => by
      have ihL : ∀ {c'}, CEval prog _ _ c' → .propTrue = c' :=
        fun h' => CEval_det hL1 h'
      cases h2 with
      | propAndTrueLeft _ _ hR2 => exact CEval_det hR1 hR2
      | propAndTrueRight _ hL2 hNe => exact False.elim (hNe (ihL hL2).symm)
      | propAnd hL2 hNe _ => exact False.elim (hNe (ihL hL2).symm)
    | .propAndTrueRight _ hL1 hNe1 => by
      have ihL : ∀ {c'}, CEval prog [.propTrue] _ c' → _ = c' :=
        fun h' => CEval_det hL1 h'
      cases h2 with
      | propAndTrueLeft _ hL2 _ => exact False.elim (hNe1 (ihL hL2))
      | propAndTrueRight _ hL2 _ => exact ihL hL2
      | propAnd _ _ hNot =>
        rcases hNot with hNe | hEnv
        · exact False.elim (hNe rfl)
        · exact False.elim (hEnv rfl)
    | .propAnd hL1 hNe1 hNot1 => by
      have ihL : ∀ {c'}, CEval prog _ _ c' → _ = c' :=
        fun h' => CEval_det hL1 h'
      cases h2 with
      | propAndTrueLeft _ hL2 _ => exact False.elim (hNe1 (ihL hL2))
      | propAndTrueRight _ _ _ =>
        rcases hNot1 with hNe | hEnv
        · exact False.elim (hNe rfl)
        · exact False.elim (hEnv rfl)
      | propAnd hL2 _ _ => rw [ihL hL2]
    | .predOf hT1 hV1 hP1 => by
      cases h2 with
      | predOf hT2 hV2 hP2 =>
        have hTEq := CEval_det hT1 hT2
        have hVEq := CEval_det hV1 hV2
        subst hTEq; subst hVEq
        exact PredOfCVal_det hP1 hP2
    | .isTrue h1' => by
      cases h2 with
      | isTrue h2' => rw [CEval_det h1' h2']
    | .recCall hDef1 _ _ hArgs1 hBody1 => by
      cases h2 with
      | recCall hDef2 _ _ hArgs2 hBody2 =>
        have hd := Option.some.inj (hDef1.symm.trans hDef2)
        subst hd
        have hEqArgs := CEvalList_det hArgs1 hArgs2
        subst hEqArgs
        exact CEval_det hBody1 hBody2
  termination_by structural h1

  public theorem CEvalList_det {prog : CProgram} {env : List CVal}
      {ts : List Term} {cs1 cs2 : List CVal}
      (h1 : CEvalList prog env ts cs1) (h2 : CEvalList prog env ts cs2) :
      cs1 = cs2 :=
    match h1 with
    | .nil => by cases h2; rfl
    | .cons hA1 hR1 => by
      cases h2 with
      | cons hA2 hR2 => rw [CEval_det hA1 hA2, CEvalList_det hR1 hR2]
  termination_by structural h1

  public theorem PredOfTupleCVal_det {prog : CProgram} {env : List CVal}
      {fs : List Term} {ix arity : Nat} {v c1 c2 : CVal}
      (h1 : PredOfTupleCVal prog env fs ix arity v c1)
      (h2 : PredOfTupleCVal prog env fs ix arity v c2) : c1 = c2 :=
    match h1 with
    | .nil _ _ _ _ => by cases h2; rfl
    | .cons hF1 _ hG1 hP1 hT1 => by
      cases h2 with
      | cons hF2 _ hG2 hP2 hT2 =>
        have hFT := CEval_det hF1 hF2
        have hPr := Option.some.inj (hG1.symm.trans hG2)
        subst hFT; subst hPr
        rw [PredOfCVal_det hP1 hP2, PredOfTupleCVal_det hT1 hT2]
  termination_by structural h1

  public theorem PredOfCVal_det {prog : CProgram} {ty v c1 c2 : CVal}
      (h1 : PredOfCVal prog ty v c1) (h2 : PredOfCVal prog ty v c2) :
      c1 = c2 :=
    match h1 with
    | .intTy _ _ => by cases h2; rfl
    | .boolTy _ => by cases h2; rfl
    | .unitTy _ => by cases h2; rfl
    | .neverTy _ => by cases h2; rfl
    | .pi _ _ _ _ => by cases h2; rfl
    | .liftTy _ _ _ => by cases h2; rfl
    | .tupleBase _ _ _ => by cases h2; rfl
    | .tupleFull hT1 => by
      cases h2 with
      | tupleFull hT2 => exact PredOfTupleCVal_det hT1 hT2
    | .refineTrue _ hL1 hR1 => by
      cases h2 with
      | refineTrue _ _ hR2 => exact CEval_det hR1 hR2
      | refineAnd hL2 hNe =>
        exact False.elim (hNe (PredOfCVal_det hL1 hL2).symm)
    | .refineAnd hL1 hNe => by
      cases h2 with
      | refineTrue _ hL2 _ => exact False.elim (hNe (PredOfCVal_det hL1 hL2))
      | refineAnd hL2 _ => rw [PredOfCVal_det hL1 hL2]
  termination_by structural h1
end

-- Relates open NbE `Val`/`Neutral` to closed `CVal` under a ground
-- de Bruijn level map `γ : Nat → CVal`.
mutual
  /-- Relates open NbE `Val` to closed `CVal`. -/
  public inductive EvalVal (prog : CProgram) (γ : Nat → CVal) :
      Val → CVal → Prop where
    | space (lvl : Nat) : EvalVal prog γ (.space lvl) (.space lvl)
    | intTy (ty : IntType) : EvalVal prog γ (.intTy ty) (.intTy ty)
    | unitTy : EvalVal prog γ .unitTy .unitTy
    | unitLit : EvalVal prog γ .unitLit .unit
    | boolTy : EvalVal prog γ .boolTy .boolTy
    | boolLit (b : Bool) : EvalVal prog γ (.boolLit b) (.bool b)
    | neverTy : EvalVal prog γ .neverTy .neverTy
    | prop : EvalVal prog γ .prop .prop
    | propTrue : EvalVal prog γ .propTrue .propTrue
    | trueIntro : EvalVal prog γ .trueIntro .trueIntro
    | intLit (v : IntVal) : EvalVal prog γ (.intLit v) (.intLit v)
    | pi {m : Mult} {dom : Val} {codEnv : List Val} {codBody : Term}
        {domC : CVal} {cEnv : List CVal} :
      EvalVal prog γ dom domC →
      EvalValList prog γ codEnv cEnv →
      EvalVal prog γ (.pi .pure m dom ⟨codEnv, codBody⟩)
        (.pi m domC { env := cEnv, body := codBody })
    | lam {clEnv : List Val} {clBody : Term} {cEnv : List CVal} :
      EvalValList prog γ clEnv cEnv →
      EvalVal prog γ (.lam ⟨clEnv, clBody⟩)
        (.lam { env := cEnv, body := clBody })
    | tupleTy {bo : Bool} {env : List Val} {cEnv : List CVal}
        {fields : List Term} :
      EvalValList prog γ env cEnv →
      EvalVal prog γ (.tupleTy bo env fields) (.tupleTy bo cEnv fields)
    | tupleLit {es : List Val} {cs : List CVal} :
      EvalValList prog γ es cs →
      EvalVal prog γ (.tupleLit es) (.tupleLit cs)
    | refineTy {ty : Val} {pEnv : List Val} {pBody : Term}
        {cTy : CVal} {cEnv : List CVal} :
      EvalVal prog γ ty cTy →
      EvalValList prog γ pEnv cEnv →
      EvalVal prog γ (.refineTy ty ⟨pEnv, pBody⟩)
        (.refineTy cTy { env := cEnv, body := pBody })
    | refineMk {v p : Val} {c : CVal} :
      EvalVal prog γ v c →
      EvalVal prog γ (.refineMk v p) c
    | liftTy {d : Nat} {ty : Val} {c : CVal} :
      EvalVal prog γ ty c → EvalVal prog γ (.liftTy d ty) (.liftTy d c)
    | lift {v : Val} {c : CVal} :
      EvalVal prog γ v c → EvalVal prog γ (.lift v) (.lift c)
    | propAndTrueLeft {l : Val} {rEnv : List Val} {rBody : Term}
        {cEnv : List CVal} {c : CVal} :
      IsPropCVal c →
      EvalVal prog γ l .propTrue →
      EvalValList prog γ rEnv cEnv →
      CEval prog (.trueIntro :: cEnv) rBody c →
      EvalVal prog γ (.propAnd l ⟨rEnv, rBody⟩) c
    | propAndVar1True {l q : Val} {cl : CVal} :
      IsPropCVal cl →
      EvalVal prog γ l cl →
      cl ≠ .propTrue →
      EvalVal prog γ q .propTrue →
      EvalVal prog γ (.propAnd l ⟨[q], .var 1⟩) cl
    | propAndVar1 {l q : Val} {cl cq : CVal} :
      EvalVal prog γ l cl →
      cl ≠ .propTrue →
      EvalVal prog γ q cq →
      cq ≠ .propTrue →
      EvalVal prog γ (.propAnd l ⟨[q], .var 1⟩)
        (.propAnd cl { env := [cq], body := .var 1 })
    | propAnd {l : Val} {rEnv : List Val} {rBody : Term}
        {cl : CVal} {cEnv : List CVal} :
      EvalVal prog γ l cl →
      cl ≠ .propTrue →
      (rBody ≠ .var 1 ∨ rEnv.length ≠ 1) →
      EvalValList prog γ rEnv cEnv →
      EvalVal prog γ (.propAnd l ⟨rEnv, rBody⟩)
        (.propAnd cl { env := cEnv, body := rBody })
    | isTrue {cond : Val} {c : CVal} :
      EvalVal prog γ cond c → EvalVal prog γ (.isTrue cond) (.isTrue c)
    | neu {n : Neutral} {c : CVal} :
      EvalNeu prog γ n c → EvalVal prog γ (.neu n) c

  public inductive EvalNeu (prog : CProgram) (γ : Nat → CVal) :
      Neutral → CVal → Prop where
    | var (lvl : Nat) : EvalNeu prog γ (.var lvl) (γ lvl)
    | defRef {id : Nat} {d : CDef} {c : CVal} :
      prog.defs[id]? = some d →
      d.piKind = .pure →
      CEval prog [] (wrapLams d.params.length d.body) c →
      EvalNeu prog γ (.defRef id) c
    | app {fn : Neutral} {arg : Val} {cl : CClosure} {a c : CVal} :
      EvalNeu prog γ fn (.lam cl) →
      EvalVal prog γ arg a →
      CEval prog (a :: cl.env) cl.body c →
      EvalNeu prog γ (.app fn arg) c
    | appTrueIntro {fn : Neutral} {arg : Val} :
      EvalNeu prog γ fn .trueIntro →
      EvalNeu prog γ (.app fn arg) .trueIntro
    | primBin {op : CoreBinOp} {ty : IntType} {l r : Val} {lv rv : IntVal} :
      lv.ty = ty →
      rv.ty = ty →
      EvalVal prog γ l (.intLit lv) →
      EvalVal prog γ r (.intLit rv) →
      EvalNeu prog γ (.primBin op ty l r) (evalPureCVal op lv rv)
    | unitRec {m : Closure} {s : Neutral} {b : Val} {c : CVal} :
      EvalNeu prog γ s .unit →
      EvalVal prog γ b c →
      EvalNeu prog γ (.unitRec m s b) c
    | boolRecTrue {m e : Closure} {tEnv : List Val} {tBody : Term}
        {s : Neutral} {tCEnv : List CVal} {c : CVal} :
      EvalNeu prog γ s (.bool true) →
      EvalValList prog γ tEnv tCEnv →
      CEval prog (.trueIntro :: tCEnv) tBody c →
      EvalNeu prog γ (.boolRec m s ⟨tEnv, tBody⟩ e) c
    | boolRecFalse {m t : Closure} {eEnv : List Val} {eBody : Term}
        {s : Neutral} {eCEnv : List CVal} {c : CVal} :
      EvalNeu prog γ s (.bool false) →
      EvalValList prog γ eEnv eCEnv →
      CEval prog (.trueIntro :: eCEnv) eBody c →
      EvalNeu prog γ (.boolRec m s t ⟨eEnv, eBody⟩) c
    | tupleProj {ix arity : Nat} {t : Neutral} {cs : List CVal} {c : CVal} :
      EvalNeu prog γ t (.tupleLit cs) →
      cs.length = arity →
      cs[ix]? = some c →
      EvalNeu prog γ (.tupleProj ix arity t) c
    | baseOf {ty : Neutral} {tc bc : CVal} :
      EvalNeu prog γ ty tc →
      baseOfCVal tc = some bc →
      EvalNeu prog γ (.baseOf ty) bc
    | predOf {ty : Neutral} {val : Val} {tc cv c : CVal} :
      EvalNeu prog γ ty tc →
      EvalVal prog γ val cv →
      PredOfCVal prog tc cv c →
      EvalNeu prog γ (.predOf ty val) c
    | unrefine {t : Neutral} {c : CVal} :
      EvalNeu prog γ t c →
      EvalNeu prog γ (.unrefine t) c
    | proofOf (t : Neutral) :
      EvalNeu prog γ (.proofOf t) .trueIntro
    | lower {v : Neutral} {c : CVal} :
      EvalNeu prog γ v (.lift c) →
      EvalNeu prog γ (.lower v) c
    | divUnchecked {op : CoreDivOp} {ty : IntType} {l r nz noOv : Val}
        {a b q : IntVal} :
      a.ty = ty →
      b.ty = ty →
      b.isZero = false →
      IntVal.isDivOverflow a b = false →
      evalCoreDivOp op a b = some q →
      EvalVal prog γ l (.intLit a) →
      EvalVal prog γ r (.intLit b) →
      EvalNeu prog γ (.divUnchecked op ty l r nz noOv) (.intLit q)

  public inductive EvalValList (prog : CProgram) (γ : Nat → CVal) :
      List Val → List CVal → Prop where
    | nil : EvalValList prog γ [] []
    | cons {v : Val} {vs : List Val} {c : CVal} {cs : List CVal} :
      EvalVal prog γ v c →
      EvalValList prog γ vs cs →
      EvalValList prog γ (v :: vs) (c :: cs)
end

public theorem stripUnrefineNeu_idemp :
    ∀ n : Neutral,
      stripUnrefineNeu (stripUnrefineNeu n) = stripUnrefineNeu n
  | .unrefine n => by
    simp only [stripUnrefineNeu]
    exact stripUnrefineNeu_idemp n
  | .var _ | .defRef _ | .app _ _ | .primBin _ _ _ _
  | .unitRec _ _ _ | .boolRec _ _ _ _ | .neverRec _ _
  | .trapAbort _ _ | .tupleProj _ _ _ | .baseOf _ | .predOf _ _
  | .proofOf _ | .lower _ | .falseElim _
  | .divUnchecked _ _ _ _ _ _ => by
    simp [stripUnrefineNeu]
termination_by n => sizeOf n

mutual
  public theorem unrefineForConv_idemp :
      ∀ v : Val, unrefineForConv (unrefineForConv v) = unrefineForConv v
    | .refineMk v _ => by
      simp only [unrefineForConv]
      exact unrefineForConv_idemp v
    | .tupleLit es => by
      simp only [unrefineForConv, List.map_map, Function.comp_def]
      congr 1
      exact unrefineForConvList_idemp es
    | .neu n => by simp [unrefineForConv, stripUnrefineNeu_idemp]
    | .space _ | .cap | .intTy _ | .unitTy | .unitLit | .boolTy
    | .boolLit _ | .neverTy | .capRef _ | .pi _ _ _ _ | .lam _
    | .intLit _ | .tupleTy _ _ _ | .refineTy _ _ | .liftTy _ _ | .lift _
    | .prop | .propTrue | .propAnd _ _ | .isTrue _ | .trueIntro => by
      simp [unrefineForConv]
  termination_by v => sizeOf v

  public theorem unrefineForConvList_idemp :
      ∀ es : List Val,
        es.map (fun x => unrefineForConv (unrefineForConv x)) =
          es.map unrefineForConv
    | [] => rfl
    | e :: es => by
      simp only [List.map_cons, unrefineForConv_idemp e,
        unrefineForConvList_idemp es]
  termination_by es => sizeOf es
end

/-- Semantic soundness of `boolNotVal` on neutral booleans under `EvalVal`. -/
public theorem evalNeu_boolNotVal {prog : CProgram} {γ : Nat → CVal} :
    ∀ {n : Neutral} {b : Bool},
      EvalNeu prog γ n (.bool b) →
      EvalVal prog γ (boolNotVal (.neu n)) (.bool (!b))
  | .unrefine n', _, hN => by
    cases hN with
    | unrefine hN' =>
      simpa [boolNotVal, unrefineForConv, stripUnrefineNeu] using
        evalNeu_boolNotVal hN'
  | .primBin op ty l r, b, hN => by
    generalize hRes : CVal.bool b = res at hN
    cases hN with
    | @primBin _ _ _ _ lv rv hlTy hrTy hL hR =>
      have hTy := hlTy.trans hrTy.symm
      cases op with
      | eq =>
        rw [evalPureCVal_eq_iff_beq hTy] at hRes
        have hB := CVal.bool.inj hRes
        subst hB
        have hNe : evalPureCVal .ne lv rv = .bool (!(lv == rv)) := by
          rw [evalPureCVal_ne_iff_bne hTy]; simp [bne]
        simpa [boolNotVal, unrefineForConv, stripUnrefineNeu, hNe] using
          EvalVal.neu (.primBin (op := .ne) hlTy hrTy hL hR)
      | ne =>
        rw [evalPureCVal_ne_iff_bne hTy] at hRes
        have hB := CVal.bool.inj hRes
        subst hB
        have hEqC : evalPureCVal .eq lv rv = .bool (!(lv != rv)) := by
          rw [evalPureCVal_eq_iff_beq hTy]; simp [bne]
        simpa [boolNotVal, unrefineForConv, stripUnrefineNeu, hEqC] using
          EvalVal.neu (.primBin (op := .eq) hlTy hrTy hL hR)
      | lt =>
        have hMap := IntVal.not_lt?_eq_le? lv rv
        simp only [evalPureCVal, IntVal.lt?_eq_some hTy] at hRes
        have hB := CVal.bool.inj hRes
        subst hB
        rw [IntVal.lt?_eq_some hTy, IntVal.le?_eq_some hTy.symm,
          Option.map_some, Option.some.injEq] at hMap
        have hLe : evalPureCVal .le rv lv =
            .bool (!(if lv.ty.signed then BitVec.slt lv.bits
              (IntVal.castBits hTy rv.bits)
              else BitVec.ult lv.bits (IntVal.castBits hTy rv.bits))) := by
          simp [evalPureCVal, IntVal.le?_eq_some hTy.symm, hMap]
        simpa [boolNotVal, unrefineForConv, stripUnrefineNeu, hLe] using
          EvalVal.neu (.primBin (op := .le) hrTy hlTy hR hL)
      | le =>
        have hMap := IntVal.not_le?_eq_lt? lv rv
        simp only [evalPureCVal, IntVal.le?_eq_some hTy] at hRes
        have hB := CVal.bool.inj hRes
        subst hB
        rw [IntVal.le?_eq_some hTy, IntVal.lt?_eq_some hTy.symm,
          Option.map_some, Option.some.injEq] at hMap
        have hLt : evalPureCVal .lt rv lv =
            .bool (!(if lv.ty.signed then BitVec.sle lv.bits
              (IntVal.castBits hTy rv.bits)
              else BitVec.ule lv.bits (IntVal.castBits hTy rv.bits))) := by
          simp [evalPureCVal, IntVal.lt?_eq_some hTy.symm, hMap]
        simpa [boolNotVal, unrefineForConv, stripUnrefineNeu, hLt] using
          EvalVal.neu (.primBin (op := .lt) hrTy hlTy hR hL)
      | wrappingAdd =>
        simp [evalPureCVal, IntVal.wrappingAdd?_eq_some hTy] at hRes
      | wrappingSub =>
        simp [evalPureCVal, IntVal.wrappingSub?_eq_some hTy] at hRes
      | wrappingMul =>
        simp [evalPureCVal, IntVal.wrappingMul?_eq_some hTy] at hRes
  | .boolRec m s t e, b, hN => by
    cases m with
    | mk mEnv mBody =>
      cases mBody with
      | boolTy =>
        cases t with
        | mk tEnv tBody =>
          cases tBody with
          | boolLit tb =>
            cases tb with
            | false =>
              cases e with
              | mk eEnv eBody =>
                cases eBody with
                | boolLit eb =>
                  cases eb with
                  | true =>
                    cases hN with
                    | boolRecTrue hS _ hT =>
                      cases hT
                      simpa [boolNotVal, unrefineForConv,
                        stripUnrefineNeu] using EvalVal.neu hS
                    | boolRecFalse hS _ hE =>
                      cases hE
                      simpa [boolNotVal, unrefineForConv,
                        stripUnrefineNeu] using EvalVal.neu hS
                  | false =>
                    cases b
                    · simpa [boolNotVal, unrefineForConv,
                        stripUnrefineNeu] using
                        EvalVal.neu (.boolRecFalse hN .nil (.boolLit _ true))
                    · simpa [boolNotVal, unrefineForConv,
                        stripUnrefineNeu] using
                        EvalVal.neu (.boolRecTrue hN .nil (.boolLit _ false))
                | _ =>
                  cases b
                  · simpa [boolNotVal, unrefineForConv,
                      stripUnrefineNeu] using
                      EvalVal.neu (.boolRecFalse hN .nil (.boolLit _ true))
                  · simpa [boolNotVal, unrefineForConv,
                      stripUnrefineNeu] using
                      EvalVal.neu (.boolRecTrue hN .nil (.boolLit _ false))
            | true =>
              cases b
              · simpa [boolNotVal, unrefineForConv, stripUnrefineNeu] using
                  EvalVal.neu (.boolRecFalse hN .nil (.boolLit _ true))
              · simpa [boolNotVal, unrefineForConv, stripUnrefineNeu] using
                  EvalVal.neu (.boolRecTrue hN .nil (.boolLit _ false))
          | _ =>
            cases b
            · simpa [boolNotVal, unrefineForConv, stripUnrefineNeu] using
                EvalVal.neu (.boolRecFalse hN .nil (.boolLit _ true))
            · simpa [boolNotVal, unrefineForConv, stripUnrefineNeu] using
                EvalVal.neu (.boolRecTrue hN .nil (.boolLit _ false))
      | _ =>
        cases b
        · simpa [boolNotVal, unrefineForConv, stripUnrefineNeu] using
            EvalVal.neu (.boolRecFalse hN .nil (.boolLit _ true))
        · simpa [boolNotVal, unrefineForConv, stripUnrefineNeu] using
            EvalVal.neu (.boolRecTrue hN .nil (.boolLit _ false))
  | .var _, b, hN | .defRef _, b, hN | .app _ _, b, hN
  | .unitRec _ _ _, b, hN | .neverRec _ _, b, hN | .trapAbort _ _, b, hN
  | .tupleProj _ _ _, b, hN | .baseOf _, b, hN | .predOf _ _, b, hN
  | .proofOf _, b, hN | .lower _, b, hN | .falseElim _, b, hN
  | .divUnchecked _ _ _ _ _ _, b, hN => by
    cases b
    · simpa [boolNotVal, unrefineForConv, stripUnrefineNeu] using
        EvalVal.neu (.boolRecFalse hN .nil (.boolLit _ true))
    · simpa [boolNotVal, unrefineForConv, stripUnrefineNeu] using
        EvalVal.neu (.boolRecTrue hN .nil (.boolLit _ false))
termination_by n _ _ => sizeOf n

mutual
  public theorem evalVal_unrefineVal {prog : CProgram} {γ : Nat → CVal} :
      ∀ {v : Val} {c : CVal},
        EvalVal prog γ v c → EvalVal prog γ (unrefineVal v) c
    | v, _, h => by
      cases v with
      | refineMk v' _ =>
        cases h with
        | refineMk hV =>
          simp only [unrefineVal]
          exact evalVal_unrefineVal hV
      | tupleLit es =>
        cases h with
        | tupleLit hEs =>
          simp only [unrefineVal]
          exact .tupleLit (evalValList_unrefineVal hEs)
      | _ => simpa [unrefineVal] using h
  termination_by v _ _ => sizeOf v

  public theorem evalValList_unrefineVal {prog : CProgram} {γ : Nat → CVal} :
      ∀ {es : List Val} {cs : List CVal},
        EvalValList prog γ es cs →
        EvalValList prog γ (es.map unrefineVal) cs
    | _, _, .nil => .nil
    | _, _, .cons hv hr =>
      .cons (evalVal_unrefineVal hv) (evalValList_unrefineVal hr)
  termination_by es _ _ => sizeOf es
end

public theorem evalNeu_stripUnrefineNeu {prog : CProgram} {γ : Nat → CVal} :
    ∀ {n : Neutral} {c : CVal},
      EvalNeu prog γ n c → EvalNeu prog γ (stripUnrefineNeu n) c
  | n, _, h => by
    cases n with
    | unrefine n' =>
      cases h with
      | unrefine hN =>
        simp only [stripUnrefineNeu]
        exact evalNeu_stripUnrefineNeu hN
    | _ => simpa [stripUnrefineNeu] using h
termination_by n _ _ => sizeOf n

mutual
  public theorem evalVal_unrefineForConv {prog : CProgram} {γ : Nat → CVal} :
      ∀ {v : Val} {c : CVal},
        EvalVal prog γ v c → EvalVal prog γ (unrefineForConv v) c
    | v, _, h => by
      cases v with
      | refineMk v' _ =>
        cases h with
        | refineMk hV =>
          simp only [unrefineForConv]
          exact evalVal_unrefineForConv hV
      | tupleLit es =>
        cases h with
        | tupleLit hEs =>
          simp only [unrefineForConv]
          exact .tupleLit (evalValList_unrefineForConv hEs)
      | neu n =>
        cases h with
        | neu hN =>
          simp only [unrefineForConv]
          exact .neu (evalNeu_stripUnrefineNeu hN)
      | _ => simpa [unrefineForConv] using h
  termination_by v _ _ => sizeOf v

  public theorem evalValList_unrefineForConv {prog : CProgram}
      {γ : Nat → CVal} :
      ∀ {es : List Val} {cs : List CVal},
        EvalValList prog γ es cs →
        EvalValList prog γ (es.map unrefineForConv) cs
    | _, _, .nil => .nil
    | _, _, .cons hv hr =>
      .cons (evalVal_unrefineForConv hv) (evalValList_unrefineForConv hr)
  termination_by es _ _ => sizeOf es
end

public theorem evalVal_intLit_of_unrefineForConv {prog : CProgram}
    {γ : Nat → CVal} :
    ∀ {v : Val} {a : IntVal},
      EvalVal prog γ v (.intLit a) →
      unrefineForConv v = .intLit a ∨
        (∃ n, unrefineForConv v = .neu n ∧ EvalNeu prog γ n (.intLit a))
  | v, _, h => by
    cases v with
    | intLit _ => cases h; exact Or.inl (by simp [unrefineForConv])
    | refineMk _ _ =>
      cases h with | refineMk hV =>
      simpa [unrefineForConv] using evalVal_intLit_of_unrefineForConv hV
    | propAnd _ _ =>
      cases h with
      | propAndTrueLeft hP => cases hP
      | propAndVar1True hP => cases hP
    | neu n =>
      cases h with | neu hN =>
      exact Or.inr ⟨stripUnrefineNeu n, by simp [unrefineForConv],
        evalNeu_stripUnrefineNeu hN⟩
    | _ => cases h
termination_by v _ _ => sizeOf v

public theorem evalVal_boolLit_of_unrefineForConv {prog : CProgram}
    {γ : Nat → CVal} :
    ∀ {v : Val} {b : Bool},
      EvalVal prog γ v (.bool b) →
      unrefineForConv v = .boolLit b ∨
        (∃ n, unrefineForConv v = .neu n ∧ EvalNeu prog γ n (.bool b))
  | v, _, h => by
    cases v with
    | boolLit _ => cases h; exact Or.inl (by simp [unrefineForConv])
    | refineMk _ _ =>
      cases h with | refineMk hV =>
      simpa [unrefineForConv] using evalVal_boolLit_of_unrefineForConv hV
    | propAnd _ _ =>
      cases h with
      | propAndTrueLeft hP => cases hP
      | propAndVar1True hP => cases hP
    | neu n =>
      cases h with | neu hN =>
      exact Or.inr ⟨stripUnrefineNeu n, by simp [unrefineForConv],
        evalNeu_stripUnrefineNeu hN⟩
    | _ => cases h
termination_by v _ _ => sizeOf v

/-- Semantic soundness of `boolNotVal` on any boolean value under `EvalVal`. -/
public theorem evalVal_boolNotVal {prog : CProgram} {γ : Nat → CVal}
    {v : Val} {b : Bool} (hV : EvalVal prog γ v (.bool b)) :
    EvalVal prog γ (boolNotVal v) (.bool (!b)) := by
  have hIdemp : boolNotVal v = boolNotVal (unrefineForConv v) := by
    simp only [boolNotVal, unrefineForConv_idemp]
  rw [hIdemp]
  rcases evalVal_boolLit_of_unrefineForConv hV with hB | ⟨n, hN, hNp⟩
  · rw [hB]
    simpa [boolNotVal, unrefineForConv] using EvalVal.boolLit (!b)
  · rw [hN]
    exact evalNeu_boolNotVal hNp

public theorem evalVal_unitLit_of_unrefineForConv {prog : CProgram}
    {γ : Nat → CVal} :
    ∀ {v : Val},
      EvalVal prog γ v .unit →
      unrefineForConv v = .unitLit ∨
        (∃ n, unrefineForConv v = .neu n ∧ EvalNeu prog γ n .unit)
  | v, h => by
    cases v with
    | unitLit => exact Or.inl (by simp [unrefineForConv])
    | refineMk _ _ =>
      cases h with | refineMk hV =>
      simpa [unrefineForConv] using evalVal_unitLit_of_unrefineForConv hV
    | propAnd _ _ =>
      cases h with
      | propAndTrueLeft hP => cases hP
      | propAndVar1True hP => cases hP
    | neu n =>
      cases h with | neu hN =>
      exact Or.inr ⟨stripUnrefineNeu n, by simp [unrefineForConv],
        evalNeu_stripUnrefineNeu hN⟩
    | _ => cases h
termination_by v _ => sizeOf v

public theorem evalVal_lift_of_unrefineForConv {prog : CProgram}
    {γ : Nat → CVal} :
    ∀ {v : Val} {c : CVal},
      EvalVal prog γ v (.lift c) →
      (∃ iv, unrefineForConv v = .lift iv ∧ EvalVal prog γ iv c) ∨
        (∃ n, unrefineForConv v = .neu n ∧ EvalNeu prog γ n (.lift c))
  | v, _, h => by
    cases v with
    | lift iv =>
      cases h with | lift hIn =>
      exact Or.inl ⟨iv, by simp [unrefineForConv], hIn⟩
    | refineMk _ _ =>
      cases h with | refineMk hV =>
      simpa [unrefineForConv] using evalVal_lift_of_unrefineForConv hV
    | propAnd _ _ =>
      cases h with
      | propAndTrueLeft hP => cases hP
      | propAndVar1True hP => cases hP
    | neu n =>
      cases h with | neu hN =>
      exact Or.inr ⟨stripUnrefineNeu n, by simp [unrefineForConv],
        evalNeu_stripUnrefineNeu hN⟩
    | _ => cases h
termination_by v _ _ => sizeOf v

public theorem evalVal_lam_of_unrefineForConv {prog : CProgram}
    {γ : Nat → CVal} :
    ∀ {v : Val} {cl : CClosure},
      EvalVal prog γ v (.lam cl) →
      (∃ clEnv clBody cEnv, unrefineForConv v = .lam ⟨clEnv, clBody⟩ ∧
        EvalValList prog γ clEnv cEnv ∧
        cl = { env := cEnv, body := clBody }) ∨
      (∃ n, unrefineForConv v = .neu n ∧ EvalNeu prog γ n (.lam cl))
  | v, _, h => by
    cases v with
    | lam cl' =>
      cases cl' with
      | mk clEnv clBody =>
        cases h with
        | lam hClEnv =>
          exact Or.inl ⟨clEnv, clBody, _, by simp [unrefineForConv],
            hClEnv, rfl⟩
    | refineMk _ _ =>
      cases h with | refineMk hV =>
      simpa [unrefineForConv] using evalVal_lam_of_unrefineForConv hV
    | propAnd _ _ =>
      cases h with
      | propAndTrueLeft hP => cases hP
      | propAndVar1True hP => cases hP
    | neu n =>
      cases h with | neu hN =>
      exact Or.inr ⟨stripUnrefineNeu n, by simp [unrefineForConv],
        evalNeu_stripUnrefineNeu hN⟩
    | _ => cases h
termination_by v _ _ => sizeOf v

public theorem evalVal_trueIntro_of_unrefineForConv {prog : CProgram}
    {γ : Nat → CVal} :
    ∀ {v : Val},
      EvalVal prog γ v .trueIntro →
      unrefineForConv v = .trueIntro ∨
        (∃ n, unrefineForConv v = .neu n ∧ EvalNeu prog γ n .trueIntro)
  | v, h => by
    cases v with
    | trueIntro => exact Or.inl (by simp [unrefineForConv])
    | refineMk _ _ =>
      cases h with | refineMk hV =>
      simpa [unrefineForConv] using evalVal_trueIntro_of_unrefineForConv hV
    | propAnd _ _ =>
      cases h with
      | propAndTrueLeft hP => cases hP
      | propAndVar1True hP => cases hP
    | neu n =>
      cases h with | neu hN =>
      exact Or.inr ⟨stripUnrefineNeu n, by simp [unrefineForConv],
        evalNeu_stripUnrefineNeu hN⟩
    | _ => cases h
termination_by v _ => sizeOf v

/-- Semantic soundness of `neIntVal` under `EvalVal`. -/
public theorem evalVal_neIntVal {prog : CProgram} {γ : Nat → CVal}
    {ty : IntType} {v : Val} {a c : IntVal}
    (ha : a.ty = ty) (hc : c.ty = ty) (h : EvalVal prog γ v (.intLit a)) :
    EvalVal prog γ (neIntVal ty v c) (.bool (a != c)) := by
  have hTy : a.ty = c.ty := ha.trans hc.symm
  rcases evalVal_intLit_of_unrefineForConv h with hInt | ⟨n, hNeu, hN⟩
  · unfold neIntVal
    dsimp only
    rw [hInt]
    have hNe : IntVal.ne? a c = some (a != c) := by
      cases hOpt : IntVal.ne? a c with
      | none =>
        rw [IntVal.ne?_eq_some hTy] at hOpt
        cases hOpt
      | some res =>
        cases res
        · have hNot : ¬ (a != c) = true := by
            intro hB
            have hNeq : a ≠ c := by simpa [bne] using hB
            have hTrue := (IntVal.ne?_iff a c).mpr ⟨hTy, hNeq⟩
            rw [hTrue] at hOpt; cases hOpt
          have hF : (a != c) = false := Bool.eq_false_iff.mpr hNot
          rw [hF]
        · have hNeq := ((IntVal.ne?_iff a c).mp hOpt).2
          have hT : (a != c) = true := by simpa [bne] using hNeq
          rw [hT]
    simp only [hNe]
    exact .boolLit (a != c)
  · unfold neIntVal
    dsimp only
    rw [hNeu]
    have hNe := evalPureCVal_ne_iff_bne hTy
    simpa [hNe] using
      EvalVal.neu (.primBin (op := .ne) ha hc (.neu hN) (.intLit c))

/-- Semantic soundness of `neZeroVal` under `EvalVal`. -/
public theorem evalVal_neZeroVal {prog : CProgram} {γ : Nat → CVal}
    {ty : IntType} {v : Val} {a : IntVal}
    (ha : a.ty = ty) (h : EvalVal prog γ v (.intLit a)) :
    EvalVal prog γ (neZeroVal ty v) (.bool (!a.isZero)) := by
  have hNe := evalVal_neIntVal ha (IntVal.zero_ty ty) h
  have hEqBool : (a != IntVal.zero ty) = (!a.isZero) := by
    apply Bool.eq_iff_iff.mpr
    have hIff := IntVal.isZero_iff a
    rw [ha] at hIff
    simp only [bne_iff_ne, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
    exact not_congr hIff.symm
  simpa [neZeroVal, hEqBool] using hNe

private theorem neIntVal_boolLit_or_neu (ty : IntType) (v : Val) (c : IntVal) :
    (∃ b, neIntVal ty v c = .boolLit b) ∨ (∃ n, neIntVal ty v c = .neu n) := by
  unfold neIntVal; dsimp only
  cases unrefineForConv v with
  | intLit n =>
    cases hOpt : IntVal.ne? n c with
    | some b => exact Or.inl ⟨b, by simp [hOpt]⟩
    | none => exact Or.inr ⟨.primBin .ne ty (.intLit n) (.intLit c),
        by simp [hOpt]⟩
  | _ => exact Or.inr ⟨_, rfl⟩

/-- Semantic soundness of `divNoOvVal` under `EvalVal`. -/
public theorem evalVal_divNoOvVal {prog : CProgram} {γ : Nat → CVal}
    {ty : IntType} {lVal rVal : Val} {a b : IntVal}
    (ha : a.ty = ty) (hb : b.ty = ty)
    (hl : EvalVal prog γ lVal (.intLit a))
    (hr : EvalVal prog γ rVal (.intLit b)) :
    EvalVal prog γ (divNoOvVal ty lVal rVal)
      (.bool (!IntVal.isDivOverflow a b)) := by
  unfold divNoOvVal
  cases hSgn : ty.signed with
  | false =>
    have hNoOv : IntVal.isDivOverflow a b = false := by
      simp [IntVal.isDivOverflow, ha, hSgn]
    simp [hNoOv]
    exact .boolLit true
  | true =>
    have haSgn : a.ty.signed = true := ha ▸ hSgn
    have hLMin : (a != IntVal.minVal ty) = (!a.isMin) := by
      apply Bool.eq_iff_iff.mpr
      have hIff := IntVal.isMin_iff a haSgn
      rw [ha] at hIff
      simp only [bne_iff_ne, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
      exact not_congr hIff.symm
    have hRNeg : (b != IntVal.negOne ty) = (!b.isNegOne) := by
      apply Bool.eq_iff_iff.mpr
      have hIff := IntVal.isNegOne_iff b
      rw [hb] at hIff
      simp only [bne_iff_ne, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
      exact not_congr hIff.symm
    have hOvEq : (!IntVal.isDivOverflow a b) = (!a.isMin || !b.isNegOne) := by
      simp [IntVal.isDivOverflow, ha, hb, hSgn, Bool.not_and]
    rw [hOvEq]
    simp only [Bool.not_true]
    have hL := evalVal_neIntVal ha (IntVal.minVal_ty ty) hl
    have hR := evalVal_neIntVal hb (IntVal.negOne_ty ty) hr
    rw [hLMin] at hL
    rw [hRNeg] at hR
    rcases neIntVal_boolLit_or_neu ty rVal (IntVal.negOne ty) with
      ⟨rb, hRV⟩ | ⟨rn, hRV⟩
    · rw [hRV] at hR ⊢
      cases hR
      cases hBN : !b.isNegOne
      · simp only [Bool.or_false]
        rcases neIntVal_boolLit_or_neu ty lVal (IntVal.minVal ty) with
          ⟨lb, hLV⟩ | ⟨ln, hLV⟩
        · rw [hLV] at hL ⊢; cases hL
          cases !a.isMin <;> exact .boolLit _
        · rw [hLV] at hL ⊢; exact hL
      · simp only [Bool.or_true]
        exact .boolLit true
    · rw [hRV] at hR ⊢
      rcases neIntVal_boolLit_or_neu ty lVal (IntVal.minVal ty) with
        ⟨lb, hLV⟩ | ⟨ln, hLV⟩
      · rw [hLV] at hL ⊢; cases hL
        cases hAN : !a.isMin
        · simp only [Bool.false_or]; exact hR
        · simp only [Bool.true_or]; exact .boolLit true
      · rw [hLV] at hL ⊢
        cases hL with | neu hLN =>
        cases hMin : !a.isMin
        · simp only [Bool.false_or]
          have hVar1 : CEval prog [.trueIntro, .intLit b] (.var 1)
              (.intLit b) := .var rfl
          have hBody := CEval.primBin (op := .ne) hb (IntVal.negOne_ty ty) hVar1
            (.intLit _ (IntVal.negOne ty))
          rw [evalPureCVal_ne_iff_bne (hb.trans (IntVal.negOne_ty ty).symm),
            hRNeg] at hBody
          rw [hMin] at hLN
          exact .neu (.boolRecFalse hLN (.cons hr .nil) hBody)
        · simp only [Bool.true_or]
          rw [hMin] at hLN
          exact .neu (.boolRecTrue hLN .nil (.boolLit _ true))

/-- Universe-polymorphic semantic type bundling a Lean `Carrier : Type u`,
    its `CVal` element realizability relation, and surjectivity of realizers.
    Zero mutual recursion, zero custom axioms, extensible to arbitrary finite
    universe bounds. -/
public structure SemType.{u} : Type (u + 1) where
  Carrier  : Type u
  valRel   : CVal → Carrier → Prop
  realized : ∀ a : Carrier, ∃ c, valRel c a
  isProp   : Prop := False

/-- Impredicative semantic proposition living in `Type 0`, carrying both its
    Lean truth value and its `CVal` proof-realizer predicate. -/
public structure SemProp : Type 0 where
  holds    : Prop
  valRel   : CVal → Prop
  trueRel  : valRel .trueIntro
  falseRel : ¬ holds → ∀ c, valRel c

namespace SemProp

@[expose] public def propTrue : SemProp where
  holds := True
  valRel _ := True
  trueRel := trivial
  falseRel _ _ := trivial

@[expose] public def isTrue (b : Bool) : SemProp where
  holds := b = true
  valRel _ := True
  trueRel := trivial
  falseRel _ _ := trivial

/-- Impredicative dependent universal quantification over any `SemType.{u}`,
    always landing in `SemProp : Type 0`. -/
@[expose] public def pi.{u} (prog : CProgram) (A : SemType.{u})
    (B : A.Carrier → SemProp) : SemProp where
  holds := ∀ a : A.Carrier, (B a).holds
  valRel c := (¬ ∀ a : A.Carrier, (B a).holds) ∨ c = .trueIntro ∨
    (∃ cl, c = .lam cl ∧
      ∀ a cA, A.valRel cA a →
        ∃ cRes, CEval prog (cA :: cl.env) cl.body cRes ∧ (B a).valRel cRes)
  trueRel := Or.inr (Or.inl rfl)
  falseRel h _ := Or.inl h

public theorem ext {p1 p2 : SemProp}
    (hH : p1.holds ↔ p2.holds) (hR : ∀ c, p1.valRel c ↔ p2.valRel c) :
    p1 = p2 := by
  cases p1; cases p2
  congr 1
  · exact propext hH
  · funext c; exact propext (hR c)

end SemProp

public structure TupleSem : Type 1 where
  Carrier  : Type 0
  listRel  : List CVal → Carrier → Prop
  realized : ∀ a : Carrier, ∃ cs, 1 ≤ cs.length ∧ listRel cs a

namespace TupleSem

@[expose] public def last (A : SemType.{0}) : TupleSem where
  Carrier := A.Carrier
  listRel cs a := ∃ ca, cs = [ca] ∧ A.valRel ca a
  realized a := let ⟨ca, h⟩ := A.realized a; ⟨[ca], by simp, ca, rfl, h⟩

@[expose] public def cons (A : SemType.{0})
    (R : A.Carrier → TupleSem) : TupleSem where
  Carrier := (a : A.Carrier) × (R a).Carrier
  listRel cs p := ∃ ca rest, cs = ca :: rest ∧ 1 ≤ rest.length ∧
    A.valRel ca p.1 ∧ (R p.1).listRel rest p.2
  realized p :=
    let ⟨ca, hA⟩ := A.realized p.1
    let ⟨rest, hLen, hR⟩ := (R p.1).realized p.2
    ⟨ca :: rest, by simp, ca, rest, rfl, hLen, hA, hR⟩

end TupleSem

namespace SemType

@[expose] public def int (ty : IntType) : SemType.{0} where
  Carrier := BitVec ty.width.bits
  valRel c w := c = .intLit { ty := ty, bits := w }
  realized w := ⟨.intLit { ty := ty, bits := w }, rfl⟩

@[expose] public def bool : SemType.{0} where
  Carrier := Bool
  valRel c b := c = .bool b
  realized b := ⟨.bool b, rfl⟩

@[expose] public def unit : SemType.{0} where
  Carrier := Unit
  valRel c _ := c = .unit
  realized _ := ⟨.unit, rfl⟩

@[expose] public def never : SemType.{0} where
  Carrier := PEmpty
  valRel _ x := PEmpty.elim x
  realized x := PEmpty.elim x

/-- Wraps a `SemProp` as a proof-irrelevant `SemType.{0}`. -/
@[expose] public def ofProp (p : SemProp) : SemType.{0} where
  Carrier := PLift (p.holds ∧ ∃ c, p.valRel c)
  valRel c _ := p.valRel c
  realized x := x.down.2
  isProp := True

@[expose] public def ofTuple (T : TupleSem) : SemType.{0} where
  Carrier := T.Carrier
  valRel c a := ∃ cs, 1 ≤ cs.length ∧ c = .tupleLit cs ∧ T.listRel cs a
  realized a :=
    let ⟨cs, hLen, hR⟩ := T.realized a
    ⟨.tupleLit cs, cs, hLen, rfl, hR⟩

@[expose] public def refine (A : SemType.{0})
    (P : A.Carrier → SemProp) : SemType.{0} where
  Carrier := { a : A.Carrier // (P a).holds }
  valRel c x := A.valRel c x.1
  realized x := A.realized x.1
  isProp := A.isProp

/-- The impredicative `Prop` universe living in `Space 1` (`Type 1`). -/
@[expose] public def prop : SemType.{1} where
  Carrier := ULift.{1, 0} SemProp
  valRel c p := IsPropCVal c ∧ (c = .propTrue → p.down.holds)
  realized _ := ⟨.isTrue (.bool true), .isTrue _, fun h => by cases h⟩

/-- Universe-polymorphic dependent function type over realizable functions. -/
@[expose] public def pi.{u, v} (prog : CProgram) (A : SemType.{u})
    (B : A.Carrier → SemType.{v}) : SemType.{max u v} where
  Carrier :=
    { f : (a : A.Carrier) → (B a).Carrier //
      (∀ a, (B a).isProp) ∨
      ∃ cl : CClosure, ∀ a cA, A.valRel cA a →
        ∃ cRes, CEval prog (cA :: cl.env) cl.body cRes ∧
          (B a).valRel cRes (f a) }
  valRel c f :=
    ((∀ a, (B a).isProp) ∧ c = .trueIntro) ∨
    (∃ cl : CClosure, c = .lam cl ∧
      ∀ a cA, A.valRel cA a →
        ∃ cRes, CEval prog (cA :: cl.env) cl.body cRes ∧
          (B a).valRel cRes (f.val a))
  realized f := by
    rcases f.property with hProp | ⟨cl, hCl⟩
    · exact ⟨.trueIntro, Or.inl ⟨hProp, rfl⟩⟩
    · exact ⟨.lam cl, Or.inr ⟨cl, rfl, hCl⟩⟩
  isProp := ∀ a, (B a).isProp

/-- Universe lift `Lift delta A` (wrapping elements in `.lift`). -/
@[expose] public def lift.{u, v} (A : SemType.{u}) : SemType.{max u v} where
  Carrier := ULift.{v, u} A.Carrier
  valRel c x := ∃ inner, c = .lift inner ∧ A.valRel inner x.down
  realized x :=
    let ⟨inner, h⟩ := A.realized x.down
    ⟨.lift inner, inner, rfl, h⟩

end SemType

@[expose] public def SemProp.and (p : SemProp)
    (q : (SemType.ofProp p).Carrier → SemProp) : SemProp where
  holds := ∃ x : (SemType.ofProp p).Carrier, (q x).holds
  valRel c := (¬ ∃ x : (SemType.ofProp p).Carrier, (q x).holds) ∨
    (p.valRel c ∧ ∀ x : (SemType.ofProp p).Carrier, (q x).valRel c)
  trueRel := Or.inr ⟨p.trueRel, fun x => (q x).trueRel⟩
  falseRel h _ := Or.inl h

@[expose] public def SemProp.refineProp (A : SemType.{0})
    (P : A.Carrier → SemProp) : SemProp where
  holds := ∃ a : A.Carrier, (P a).holds
  valRel c := (¬ ∃ a : A.Carrier, (P a).holds) ∨
    (c = .trueIntro ∨ ∃ a : A.Carrier, A.valRel c a)
  trueRel := Or.inr (Or.inl rfl)
  falseRel h _ := Or.inl h

/-! ## Runtime Erasure Simulation from `CEval` -/

/-- Relates closed Core values to erased runtime `Value`s. -/
public inductive CValRtRel : CVal → Value → Prop where
  | int (v : IntVal) : CValRtRel (.intLit v) (.int v)
  | bool (b : Bool) : CValRtRel (.bool b) (.bool b)
  | unit : CValRtRel .unit .unit
  | tupleTwo {a b : CVal} {va vb : Value} :
    CValRtRel a va → CValRtRel b vb →
    CValRtRel (.tupleLit [a, b]) (.pair va vb)
  | tupleCons {a b c : CVal} {rest : List CVal} {va vRest : Value} :
    CValRtRel a va →
    CValRtRel (.tupleLit (b :: c :: rest)) vRest →
    CValRtRel (.tupleLit (a :: b :: c :: rest)) (.pair va vRest)
  | lift {a : CVal} {va : Value} :
    CValRtRel a va → CValRtRel (.lift a) va

/-- Relates a Core value environment to an erased runtime environment under
    a kept-variable boolean mask. -/
public inductive EnvRtRel : List Bool → List CVal → List Value → Prop where
  | nil : EnvRtRel [] [] []
  | skip {mask : List Bool} {c : CVal} {cs : List CVal} {rs : List Value} :
    EnvRtRel mask cs rs → EnvRtRel (false :: mask) (c :: cs) rs
  | keep {mask : List Bool} {c : CVal} {rv : Value} {cs : List CVal}
      {rs : List Value} :
    CValRtRel c rv → EnvRtRel mask cs rs →
    EnvRtRel (true :: mask) (c :: cs) (rv :: rs)

public theorem EnvRtRel.length_eq {mask : List Bool} {cs : List CVal}
    {rs : List Value} (h : EnvRtRel mask cs rs) :
    rs.length = (mask.filter _root_.id).length := by
  induction h with
  | nil => rfl
  | skip _ ih => simp [ih]
  | keep _ _ ih => simp [ih]

public theorem EnvRtRel.lookup {mask : List Bool} {cs : List CVal}
    {rs : List Value} {orig ix kept rIx : Nat} {c : CVal}
    (hEnv : EnvRtRel mask cs rs)
    (hGet : cs[ix]? = some c)
    (hEr : eraseVarAux orig ix kept mask = .ok rIx) :
    kept ≤ rIx ∧ ∃ rv, rs[rIx - kept]? = some rv ∧ CValRtRel c rv := by
  induction hEnv generalizing ix kept with
  | nil => simp [eraseVarAux] at hEr
  | skip _ ih =>
    cases ix with
    | zero => simp [eraseVarAux] at hEr
    | succ ix' =>
      simp only [List.getElem?_cons_succ] at hGet
      simp only [eraseVarAux, Bool.false_eq_true, ↓reduceIte] at hEr
      exact ih hGet hEr
  | keep hRel _ ih =>
    cases ix with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet
      subst hGet
      simp only [eraseVarAux, ↓reduceIte, Except.ok.injEq] at hEr
      subst hEr
      exact ⟨Nat.le_refl _, _, by simp, hRel⟩
    | succ ix' =>
      simp only [List.getElem?_cons_succ] at hGet
      simp only [eraseVarAux, ↓reduceIte] at hEr
      obtain ⟨hLe, rv, hLook, hR⟩ := ih hGet hEr
      refine ⟨by omega, rv, ?_, hR⟩
      have hSub : rIx - kept = (rIx - (kept + 1)) + 1 := by omega
      rw [hSub]
      exact hLook

public inductive ListRel {α β : Type} (R : α → β → Prop) :
    List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
    R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

public theorem ListRel.length_eq {α β : Type} {R : α → β → Prop}
    {as : List α} {bs : List β} (h : ListRel R as bs) :
    as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

public theorem ListRel.mono {α β : Type} {R S : α → β → Prop}
    (hMono : ∀ a b, R a b → S a b) {as : List α} {bs : List β}
    (h : ListRel R as bs) : ListRel S as bs := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => exact .cons (hMono _ _ ha) ih

public inductive CEvalApplyList (prog : CProgram) (env : List CVal) :
    CVal → List Term → CVal → Prop where
  | nil (c : CVal) : CEvalApplyList prog env c [] c
  | cons {cl : CClosure} {a : Term} {rest : List Term} {ca mid res : CVal} :
    CEval prog env a ca →
    CEval prog (ca :: cl.env) cl.body mid →
    CEvalApplyList prog env mid rest res →
    CEvalApplyList prog env (.lam cl) (a :: rest) res
  | trueIntro (a : Term) (rest : List Term) :
    CEvalApplyList prog env .trueIntro (a :: rest) .trueIntro

public theorem ceval_collectAppSpine {prog : CProgram} {env : List CVal} :
    ∀ {t : Term} {acc : List Term} {c res : CVal},
      CEval prog env t c →
      CEvalApplyList prog env c acc res →
      ∃ headC, CEval prog env (collectAppSpine t acc).1 headC ∧
        CEvalApplyList prog env headC (collectAppSpine t acc).2 res
  | t, acc, c, _, ht, hAcc => by
    cases hEqT : t with
    | app fn arg =>
      subst hEqT
      simp only [collectAppSpine]
      have _hLt : termSize fn < termSize (.app fn arg) := by
        simp [termSize]; omega
      cases ht with
      | app hFn hArg hBody =>
        exact ceval_collectAppSpine hFn (.cons hArg hBody hAcc)
      | appTrueIntro hFn =>
        cases hAcc with
        | nil => exact ceval_collectAppSpine hFn (.trueIntro arg [])
        | trueIntro a r =>
          exact ceval_collectAppSpine hFn (.trueIntro arg (a :: r))
    | ann inner ty =>
      subst hEqT
      simp only [collectAppSpine]
      have _hPos := termSize_pos ty
      have _hLt : termSize inner < termSize (.ann inner ty) := by
        simp [termSize]; omega
      cases ht with
      | ann hIn => exact ceval_collectAppSpine hIn hAcc
    | _ =>
      subst hEqT
      simp only [collectAppSpine]
      exact ⟨c, ht, hAcc⟩
termination_by t _ _ _ _ _ => termSize t

public theorem ceval_wrapLams_apply {prog : CProgram} {env cAcc : List CVal}
    {n : Nat} {body : Term} {args : List Term} {fnVal res : CVal}
    (hLen : args.length = n)
    (hWrap : CEval prog cAcc (wrapLams n body) fnVal)
    (hApp : CEvalApplyList prog env fnVal args res) :
    ∃ cArgs, CEvalList prog env args cArgs ∧
      CEval prog (cArgs.reverse ++ cAcc) body res := by
  induction n generalizing args cAcc fnVal with
  | zero =>
    cases args with
    | nil =>
      cases hApp
      exact ⟨[], .nil, by simpa [wrapLams] using hWrap⟩
    | cons _ _ => simp at hLen
  | succ k ih =>
    cases args with
    | nil => simp at hLen
    | cons a rest =>
      simp only [wrapLams] at hWrap
      cases hWrap
      cases hApp with
      | cons hA hMid hRest =>
        have hLen' : rest.length = k := by simpa using hLen
        obtain ⟨cRest, hCRest, hBody⟩ := ih hLen' hMid hRest
        exact ⟨_ :: cRest, .cons hA hCRest, by simpa using hBody⟩

public theorem except_bind_ok {ε α β : Type} {x : Except ε α}
    {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [Bind.bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

public theorem eraseDefsAux_spec {prog : CProgram}
    (paramMasks : Array (List Bool)) {idx : Nat}
    {acc funcs : Array RFunc}
    (hLe : idx ≤ prog.defs.size)
    (hLen : acc.size = idx)
    (hPrev : ∀ j (hj : j < idx) (hd : j < prog.defs.size),
      if (prog.defs[j]'hd).retTy == .space 0 then
        acc[j]'(by omega) = { arity := 0, body := .unit }
      else
        ∃ mask rBody,
          paramMasks[j]? = some mask ∧
          buildParamMask prog.caps (prog.defs[j]'hd).params = .ok mask ∧
          eraseExpr prog j paramMasks mask (prog.defs[j]'hd).body = .ok rBody ∧
          acc[j]'(by omega) =
            { arity := (mask.filter _root_.id).length, body := rBody })
    (hMasks : buildParamMasksAux prog.caps prog.defs 0 #[] = .ok paramMasks)
    (hAux : eraseDefsAux prog paramMasks idx acc = .ok funcs) :
    ∃ hSize : funcs.size = prog.defs.size,
      ∀ j (hj : j < prog.defs.size),
        if (prog.defs[j]'hj).retTy == .space 0 then
          funcs[j]'(hSize.symm ▸ hj) = { arity := 0, body := .unit }
        else
          ∃ mask rBody,
            paramMasks[j]? = some mask ∧
            buildParamMask prog.caps (prog.defs[j]'hj).params = .ok mask ∧
            eraseExpr prog j paramMasks mask (prog.defs[j]'hj).body =
              .ok rBody ∧
            funcs[j]'(hSize.symm ▸ hj) =
              { arity := (mask.filter _root_.id).length, body := rBody } := by
  have hMaskSpec :
      ∀ j (hj : j < prog.defs.size),
        if (prog.defs[j]'hj).retTy == .space 0 then
          paramMasks[j]? = some []
        else
          ∃ mask,
            buildParamMask prog.caps (prog.defs[j]'hj).params = .ok mask ∧
            paramMasks[j]? = some mask := by
    have hAuxMasks : ∀ (n k : Nat) (accM res : Array (List Bool)),
        prog.defs.size - k = n →
        accM.size = k →
        k ≤ prog.defs.size →
        buildParamMasksAux prog.caps prog.defs k accM = .ok res →
        (∀ i (hi : i < k), res[i]? = accM[i]?) ∧
        (∀ i (hi1 : k ≤ i) (hi2 : i < prog.defs.size),
          if (prog.defs[i]'hi2).retTy == .space 0 then
            res[i]? = some []
          else
            ∃ mask,
              buildParamMask prog.caps (prog.defs[i]'hi2).params = .ok mask ∧
              res[i]? = some mask) := by
      intro n
      induction n with
      | zero =>
        intro k accM res hN _ hK hM
        have hGe : ¬ (k < prog.defs.size) := by omega
        unfold buildParamMasksAux at hM
        simp only [hGe, ↓reduceDIte, Except.ok.injEq] at hM
        subst hM
        exact ⟨fun _ _ => rfl, fun _ _ _ => by omega⟩
      | succ n ih =>
        intro k accM res hN hAccM hK hM
        have hLt : k < prog.defs.size := by omega
        unfold buildParamMasksAux at hM
        simp only [hLt, ↓reduceDIte] at hM
        cases hRet : (prog.defs[k]'hLt).retTy == .space 0 with
        | true =>
          simp only [hRet, ↓reduceIte, Bind.bind, Except.bind] at hM
          obtain ⟨hPre, hSuf⟩ := ih (k + 1) (accM.push []) res (by omega)
            (by simp [Array.size_push, hAccM]) (by omega) hM
          refine ⟨fun i hi => ?_, fun i hi1 hi2 => ?_⟩
          · have hG := hPre i (by omega)
            have hiAcc : i < accM.size := by omega
            rw [hG,
              Array.getElem?_eq_getElem (by simp [Array.size_push]; omega),
              Array.getElem?_eq_getElem hiAcc,
              Array.getElem_push_lt hiAcc]
          · by_cases hEq : i = k
            · subst hEq
              have hG := hPre i (by omega)
              have hAt : (accM.push [])[i]? = some [] := by
                rw [Array.getElem?_eq_getElem
                  (by simp [Array.size_push, hAccM])]
                simp [Array.getElem_push, hAccM]
              rw [hAt] at hG
              simp only [hRet, ↓reduceIte]
              exact hG
            · exact hSuf i (by omega) hi2
        | false =>
          simp only [hRet, Bool.false_eq_true, ↓reduceIte] at hM
          obtain ⟨m, hm, hRestM⟩ := except_bind_ok hM
          obtain ⟨hPre, hSuf⟩ := ih (k + 1) (accM.push m) res (by omega)
            (by simp [Array.size_push, hAccM]) (by omega) hRestM
          refine ⟨fun i hi => ?_, fun i hi1 hi2 => ?_⟩
          · have hG := hPre i (by omega)
            have hiAcc : i < accM.size := by omega
            rw [hG,
              Array.getElem?_eq_getElem (by simp [Array.size_push]; omega),
              Array.getElem?_eq_getElem hiAcc,
              Array.getElem_push_lt hiAcc]
          · by_cases hEq : i = k
            · subst hEq
              have hG := hPre i (by omega)
              have hAt : (accM.push m)[i]? = some m := by
                rw [Array.getElem?_eq_getElem
                  (by simp [Array.size_push, hAccM])]
                simp [Array.getElem_push, hAccM]
              rw [hAt] at hG
              simp only [hRet, Bool.false_eq_true, ↓reduceIte]
              exact ⟨m, hm, hG⟩
            · exact hSuf i (by omega) hi2
    intro j hj
    exact (hAuxMasks prog.defs.size 0 #[] paramMasks rfl rfl
      (Nat.zero_le _) hMasks).2 j (Nat.zero_le _) hj
  unfold eraseDefsAux at hAux
  split at hAux
  · rename_i hLt
    obtain ⟨rf, hDef, hRest⟩ := except_bind_ok hAux
    unfold eraseDef at hDef
    have hSizePush : (acc.push rf).size = idx + 1 := by simp [hLen]
    refine eraseDefsAux_spec paramMasks (by omega) hSizePush ?_ hMasks hRest
    intro j hj hd
    by_cases hEq : j = idx
    · subst hEq
      simp only [Array.getElem_push, hLen, Nat.lt_irrefl, ↓reduceDIte]
      split at hDef
      · rename_i hRet0
        simp only [hRet0, ↓reduceIte]
        cases hDef
        rfl
      · rename_i hRetNe
        simp only [hRetNe, Bool.false_eq_true, ↓reduceIte]
        have hMIdx := hMaskSpec j hd
        simp only [hRetNe, Bool.false_eq_true, ↓reduceIte] at hMIdx
        obtain ⟨mask, hMask, hGetMask⟩ := hMIdx
        rw [hGetMask] at hDef
        dsimp only at hDef
        obtain ⟨rBody, hBody, hOk⟩ := except_bind_ok hDef
        cases hOk
        exact ⟨mask, rBody, hGetMask, hMask, hBody, rfl⟩
    · have hj' : j < idx := by omega
      have hPrevJ := hPrev j hj' hd
      rw [Array.getElem_push_lt (by omega)]
      exact hPrevJ
  · rename_i hNotLt
    cases hAux
    have hEqSize : acc.size = prog.defs.size := by omega
    refine ⟨hEqSize, fun j hj => ?_⟩
    exact hPrev j (by omega) hj
termination_by prog.defs.size - idx

public theorem eraseProgram_defs_spec {prog : CProgram} {rProg : RProgram}
    (hErase : eraseProgram prog = .ok rProg) :
    rProg.mainId = prog.mainId ∧
    ∃ (paramMasks : Array (List Bool)),
      buildParamMasks prog = .ok paramMasks ∧
      ∃ hSize : rProg.funcs.size = prog.defs.size,
        ∀ j (hj : j < prog.defs.size),
          if (prog.defs[j]'hj).retTy == .space 0 then
            rProg.funcs[j]'(hSize.symm ▸ hj) = { arity := 0, body := .unit }
          else
            ∃ mask rBody,
              paramMasks[j]? = some mask ∧
              buildParamMask prog.caps (prog.defs[j]'hj).params = .ok mask ∧
              eraseExpr prog j paramMasks mask (prog.defs[j]'hj).body =
                .ok rBody ∧
              rProg.funcs[j]'(hSize.symm ▸ hj) =
                { arity := (mask.filter _root_.id).length,
                  body := rBody } := by
  unfold eraseProgram at hErase
  cases hM : prog.defs[prog.mainId]? with
  | none => simp [hM] at hErase
  | some mainDef =>
    simp only [hM] at hErase
    obtain ⟨mainMask, _, h1⟩ := except_bind_ok hErase
    split at h1
    · cases h1
    · split at h1
      · cases h1
      · obtain ⟨paramMasks, hMasks, h2⟩ := except_bind_ok h1
        obtain ⟨funcs, hAux, hOk⟩ := except_bind_ok h2
        cases hOk
        obtain ⟨hSize, hSpec⟩ :=
          eraseDefsAux_spec paramMasks (idx := 0) (acc := #[])
            (Nat.zero_le _) rfl (fun j hj => by omega) hMasks hAux
        exact ⟨rfl, paramMasks, hMasks, hSize, hSpec⟩

public theorem steps_callArgs_aux {rProg : RProgram} {targetId : Nat}
    (hLt : targetId < rProg.funcs.size)
    {rEnv done : List Value} {v : Value} {rest : List RExpr}
    {vs : List Value} {k : List Frame}
    (hArgs : ListRel (fun e rv =>
      ∀ k', Steps rProg (.eval rEnv e k') (.ret rv k')) rest vs) :
    Steps rProg (.ret v (.callArg targetId rEnv done rest :: k))
      (.eval (vs.reverse ++ (v :: done)) (rProg.funcs[targetId]).body k) := by
  induction hArgs generalizing v done with
  | nil =>
    simpa using Steps.single (.retCallArgDone hLt)
  | cons hHead _ ih =>
    refine .step .retCallArgNext ?_
    refine (hHead _).trans ?_
    simpa [List.reverse_cons, List.append_assoc] using ih

public theorem steps_call {rProg : RProgram} {targetId : Nat}
    (hLt : targetId < rProg.funcs.size)
    {rEnv : List Value} {rArgs : List RExpr} {rVals : List Value}
    {k : List Frame}
    (hArity : rVals.length = (rProg.funcs[targetId]).arity)
    (hArgs : ListRel (fun e rv =>
      ∀ k', Steps rProg (.eval rEnv e k') (.ret rv k')) rArgs rVals) :
    Steps rProg (.eval rEnv (.call targetId rArgs) k)
      (.eval rVals.reverse (rProg.funcs[targetId]).body k) := by
  cases hArgs with
  | nil =>
    exact Steps.single (.callEmpty hLt (by simpa using hArity.symm))
  | @cons a _ as _ hHead hTail =>
    have hLen : (a :: as).length = (rProg.funcs[targetId]).arity := by
      have hEq := hTail.length_eq
      simp only [List.length_cons] at hArity ⊢
      omega
    refine .step (.callCons hLt hLen) ?_
    refine (hHead _).trans ?_
    simpa using steps_callArgs_aux hLt hTail

public theorem evalArgsFuel_of_listRel {rProg : RProgram} {fuel : Nat}
    {rEnv : List Value} {rArgs : List RExpr} {rVals : List Value}
    (h : ListRel (fun e rv =>
      Fun.Runtime.evalExprFuel fuel rProg rEnv e = some (.ok rv)) rArgs rVals) :
    Fun.Runtime.evalArgsFuel fuel rProg rEnv rArgs = some (.ok rVals) := by
  induction h with
  | nil => simp [Fun.Runtime.evalArgsFuel]
  | cons hHead _ ih =>
    simp [Fun.Runtime.evalArgsFuel, hHead, ih]

public theorem mult_beq_zero_iff {m : Mult} :
    (m == .zero) = true ↔ m = .zero := by
  cases m <;> simp [BEq.beq]

public theorem mult_bne_zero_iff {m : Mult} :
    (m != .zero) = true ↔ m ≠ .zero := by
  cases m <;> simp [bne, BEq.beq]

public theorem cvalRtRel_wrapTupleProj {rProg : RProgram} {fuel : Nat}
    {rEnv : List Value} :
    ∀ {ix arity : Nat} {acc : RExpr} {cs : List CVal} {rv : Value} {c : CVal},
      Fun.Runtime.evalExprFuel fuel rProg rEnv acc = some (.ok rv) →
      (∀ k, Steps rProg (.eval rEnv acc k) (.ret rv k)) →
      CValRtRel (.tupleLit cs) rv →
      cs.length = arity →
      2 ≤ arity →
      ix < arity →
      cs[ix]? = some c →
      ∃ rvc, CValRtRel c rvc ∧
        Fun.Runtime.evalExprFuel fuel rProg rEnv
          (wrapTupleProj ix arity acc) = some (.ok rvc) ∧
        ∀ k, Steps rProg (.eval rEnv (wrapTupleProj ix arity acc) k)
          (.ret rvc k)
  | 0, arity, acc, cs, rv, c, hEv, hSt, hRel, hLen, hArity, hIx, hGet => by
    have hLt : 0 + 1 < arity := by omega
    simp only [wrapTupleProj, wrapTupleProj.go, hLt, ↓reduceIte]
    cases hRel with
    | tupleTwo hR0 _ =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet
      subst hGet
      refine ⟨_, hR0,
        by simp [Fun.Runtime.evalExprFuel, hEv],
        fun k => .step .fst ((hSt _).trans (Steps.single .retFst))⟩
    | tupleCons hR0 _ =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet
      subst hGet
      refine ⟨_, hR0,
        by simp [Fun.Runtime.evalExprFuel, hEv],
        fun k => .step .fst ((hSt _).trans (Steps.single .retFst))⟩
  | ix' + 1, arity, acc, cs, rv, c, hEv, hSt, hRel, hLen, hArity, hIx,
      hGet => by
    cases hRel with
    | @tupleTwo _ b _ vb _ hR1 =>
      simp only [List.length_cons, List.length_nil] at hLen
      have hIx0 : ix' = 0 := by omega
      subst hIx0
      subst hLen
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hGet
      subst hGet
      simp only [wrapTupleProj, wrapTupleProj.go]
      have hNotLt : ¬ (1 + 1 < 2) := by omega
      simp only [hNotLt, ↓reduceIte]
      refine ⟨vb, hR1,
        by simp [Fun.Runtime.evalExprFuel, hEv],
        fun k => .step .snd ((hSt _).trans (Steps.single .retSnd))⟩
    | @tupleCons _ b c2 rest va vRest _ hRest =>
      simp only [List.length_cons] at hLen
      cases arity with
      | zero => omega
      | succ arity' =>
        have hLen' : (b :: c2 :: rest).length = arity' := by
          simp only [List.length_cons] at hLen ⊢
          omega
        have hArity' : 2 ≤ arity' := by
          simp only [List.length_cons] at hLen'
          omega
        have hIx' : ix' < arity' := by omega
        simp only [List.getElem?_cons_succ] at hGet
        have hEvSnd :
            Fun.Runtime.evalExprFuel fuel rProg rEnv (.snd acc) =
              some (.ok vRest) := by
          simp [Fun.Runtime.evalExprFuel, hEv]
        have hStSnd : ∀ k, Steps rProg (.eval rEnv (.snd acc) k)
            (.ret vRest k) :=
          fun k => .step .snd ((hSt _).trans (Steps.single .retSnd))
        have ih := cvalRtRel_wrapTupleProj (ix := ix') (arity := arity')
          hEvSnd hStSnd hRest hLen' hArity' hIx' hGet
        simpa [wrapTupleProj, wrapTupleProj.go, Nat.add_lt_add_iff_right]
          using ih

private theorem buildParamMaskAux_ok_ceval {caps : Array CCapDecl}
    {params : List CParam} {acc mask : List Bool}
    (h : buildParamMaskAux caps params acc = .ok mask) :
    mask =
      (params.map (fun p => !isErased caps p.mult p.ty)).reverse ++ acc := by
  induction params generalizing acc with
  | nil => simp only [buildParamMaskAux, Except.ok.injEq] at h; subst h; rfl
  | cons p ps ih =>
    unfold buildParamMaskAux at h
    obtain ⟨er, hP, hRest⟩ := except_bind_ok h
    have hEq : er = isErased caps p.mult p.ty := by
      cases hTy : p.ty with
      | capRef id =>
        simp only [checkErased, hTy] at hP
        cases hCap : caps[id]? <;> simp [hCap] at hP
        exact hP.symm
      | _ => simp only [checkErased, hTy, Except.ok.injEq] at hP; exact hP.symm
    rw [ih hRest, hEq]
    simp

private theorem buildParamMask_ok_ceval {caps : Array CCapDecl}
    {params : List CParam} {mask : List Bool}
    (h : buildParamMask caps params = .ok mask) :
    mask = (params.map (fun p => !isErased caps p.mult p.ty)).reverse := by
  simpa using buildParamMaskAux_ok_ceval h

mutual
  /-- Height-indexed `CEval` for fuel-bounded erasure simulation. -/
  private inductive CEvalN (prog : CProgram) :
      Nat → List CVal → Term → CVal → Prop where
    | space {n : Nat} (env : List CVal) (lvl : Nat) :
      CEvalN prog n env (.space lvl) (.space lvl)
    | intTy {n : Nat} (env : List CVal) (ty : IntType) :
      CEvalN prog n env (.intTy ty) (.intTy ty)
    | unitTy {n : Nat} (env : List CVal) : CEvalN prog n env .unitTy .unitTy
    | unitLit {n : Nat} (env : List CVal) : CEvalN prog n env .unitLit .unit
    | boolTy {n : Nat} (env : List CVal) : CEvalN prog n env .boolTy .boolTy
    | boolLit {n : Nat} (env : List CVal) (b : Bool) :
      CEvalN prog n env (.boolLit b) (.bool b)
    | neverTy {n : Nat} (env : List CVal) : CEvalN prog n env .neverTy .neverTy
    | prop {n : Nat} (env : List CVal) : CEvalN prog n env .prop .prop
    | propTrue {n : Nat} (env : List CVal) :
      CEvalN prog n env .propTrue .propTrue
    | trueIntro {n : Nat} (env : List CVal) :
      CEvalN prog n env .trueIntro .trueIntro
    | intLit {n : Nat} (env : List CVal) (v : IntVal) :
      CEvalN prog n env (.intLit v) (.intLit v)
    | var {n : Nat} {env : List CVal} {ix : Nat} {c : CVal} :
      env[ix]? = some c → CEvalN prog n env (.var ix) c
    | defRef {n : Nat} {env : List CVal} {id : Nat} {d : CDef} {c : CVal} :
      prog.defs[id]? = some d →
      d.piKind = .pure →
      CEvalN prog n [] (wrapLams d.params.length d.body) c →
      CEvalN prog (n + 1) env (.defRef id) c
    | pi {n : Nat} {env : List CVal} {m : Mult} {dom cod : Term}
        {domC : CVal} :
      CEvalN prog n env dom domC →
      CEvalN prog (n + 1) env (.pi .pure m dom cod)
        (.pi m domC { env, body := cod })
    | lam {n : Nat} (env : List CVal) (body : Term) :
      CEvalN prog n env (.lam body) (.lam { env, body })
    | app {n : Nat} {env : List CVal} {fn arg : Term} {cl : CClosure}
        {a c : CVal} :
      CEvalN prog n env fn (.lam cl) →
      CEvalN prog n env arg a →
      CEvalN prog n (a :: cl.env) cl.body c →
      CEvalN prog (n + 1) env (.app fn arg) c
    | appTrueIntro {n : Nat} {env : List CVal} {fn arg : Term} :
      CEvalN prog n env fn .trueIntro →
      CEvalN prog (n + 1) env (.app fn arg) .trueIntro
    | letIn {n : Nat} {env : List CVal} {m : Mult} {ty val body : Term}
        {v c : CVal} :
      CEvalN prog n env val v →
      CEvalN prog n (v :: env) body c →
      CEvalN prog (n + 1) env (.letIn m ty val body) c
    | primBin {n : Nat} {env : List CVal} {op : CoreBinOp} {ty : IntType}
        {l r : Term} {lv rv : IntVal} :
      lv.ty = ty →
      rv.ty = ty →
      CEvalN prog n env l (.intLit lv) →
      CEvalN prog n env r (.intLit rv) →
      CEvalN prog (n + 1) env (.primBin op ty l r) (evalPureCVal op lv rv)
    | divUnchecked {n : Nat} {env : List CVal} {op : CoreDivOp}
        {ty : IntType} {l r nz noOv : Term} {a b q : IntVal} :
      a.ty = ty →
      b.ty = ty →
      b.isZero = false →
      IntVal.isDivOverflow a b = false →
      evalCoreDivOp op a b = some q →
      CEvalN prog n env l (.intLit a) →
      CEvalN prog n env r (.intLit b) →
      CEvalN prog (n + 1) env (.divUnchecked op ty l r nz noOv) (.intLit q)
    | unitRec {n : Nat} {env : List CVal} {m s b : Term} {c : CVal} :
      CEvalN prog n env s .unit →
      CEvalN prog n env b c →
      CEvalN prog (n + 1) env (.unitRec m s b) c
    | boolRecTrue {n : Nat} {env : List CVal} {m s t e : Term} {c : CVal} :
      CEvalN prog n env s (.bool true) →
      CEvalN prog n (.trueIntro :: env) t c →
      CEvalN prog (n + 1) env (.boolRec m s t e) c
    | boolRecFalse {n : Nat} {env : List CVal} {m s t e : Term} {c : CVal} :
      CEvalN prog n env s (.bool false) →
      CEvalN prog n (.trueIntro :: env) e c →
      CEvalN prog (n + 1) env (.boolRec m s t e) c
    | ann {n : Nat} {env : List CVal} {t ty : Term} {c : CVal} :
      CEvalN prog n env t c → CEvalN prog (n + 1) env (.ann t ty) c
    | tupleTy {n : Nat} (env : List CVal) (fields : List Term) :
      CEvalN prog n env (.tupleTy fields) (.tupleTy false env fields)
    | tupleLit {n : Nat} {env : List CVal} {es : List Term} {cs : List CVal} :
      CEvalListN prog n env es cs →
      CEvalN prog (n + 1) env (.tupleLit es) (.tupleLit cs)
    | tupleProj {n : Nat} {env : List CVal} {ix arity : Nat} {t : Term}
        {cs : List CVal} {c : CVal} :
      CEvalN prog n env t (.tupleLit cs) →
      cs.length = arity →
      cs[ix]? = some c →
      CEvalN prog (n + 1) env (.tupleProj ix arity t) c
    | refineTy {n : Nat} {env : List CVal} {ty pred : Term} {cTy : CVal} :
      CEvalN prog n env ty cTy →
      CEvalN prog (n + 1) env (.refineTy ty pred)
        (.refineTy cTy { env, body := pred })
    | baseOf {n : Nat} {env : List CVal} {ty : Term} {tc bc : CVal} :
      CEvalN prog n env ty tc →
      baseOfCVal tc = some bc →
      CEvalN prog (n + 1) env (.baseOf ty) bc
    | refineMk {n : Nat} {env : List CVal} {v p : Term} {c : CVal} :
      CEvalN prog n env v c → CEvalN prog (n + 1) env (.refineMk v p) c
    | unrefine {n : Nat} {env : List CVal} {t : Term} {c : CVal} :
      CEvalN prog n env t c → CEvalN prog (n + 1) env (.unrefine t) c
    | proofOf {n : Nat} {env : List CVal} {t : Term} {c : CVal} :
      CEvalN prog n env t c → CEvalN prog (n + 1) env (.proofOf t) .trueIntro
    | liftTy {n : Nat} {env : List CVal} {d : Nat} {ty : Term} {c : CVal} :
      CEvalN prog n env ty c →
      CEvalN prog (n + 1) env (.liftTy d ty) (.liftTy d c)
    | lift {n : Nat} {env : List CVal} {v : Term} {c : CVal} :
      CEvalN prog n env v c → CEvalN prog (n + 1) env (.lift v) (.lift c)
    | lower {n : Nat} {env : List CVal} {v : Term} {c : CVal} :
      CEvalN prog n env v (.lift c) → CEvalN prog (n + 1) env (.lower v) c
    | propAndTrueLeft {n : Nat} {env : List CVal} {l r : Term} {c : CVal} :
      IsPropCVal c →
      CEvalN prog n env l .propTrue →
      CEvalN prog n (.trueIntro :: env) r c →
      CEvalN prog (n + 1) env (.propAnd l r) c
    | propAndTrueRight {n : Nat} {l : Term} {cl : CVal} :
      IsPropCVal cl →
      CEvalN prog n [.propTrue] l cl →
      cl ≠ .propTrue →
      CEvalN prog (n + 1) [.propTrue] (.propAnd l (.var 1)) cl
    | propAnd {n : Nat} {env : List CVal} {l r : Term} {cl : CVal} :
      CEvalN prog n env l cl →
      cl ≠ .propTrue →
      (r ≠ .var 1 ∨ env ≠ [.propTrue]) →
      CEvalN prog (n + 1) env (.propAnd l r) (.propAnd cl { env, body := r })
    | predOf {n : Nat} {env : List CVal} {ty val : Term} {tc cv c : CVal} :
      CEvalN prog n env ty tc →
      CEvalN prog n env val cv →
      PredOfCVal prog tc cv c →
      CEvalN prog (n + 1) env (.predOf ty val) c
    | propAndIntro {n : Nat} (env : List CVal) (l r : Term) :
      CEvalN prog n env (.propAndIntro l r) .trueIntro
    | propWeaken {n : Nat} (env : List CVal) (p tgt : Term) :
      CEvalN prog n env (.propWeaken p tgt) .trueIntro
    | liaProof {n : Nat} (env : List CVal) (ty : IntType) (p tgt : Term)
        (cert : LiaCert) :
      CEvalN prog n env (.liaProof ty p tgt cert) .trueIntro
    | intEqSubst {n : Nat} (env : List CVal) (ty : IntType)
        (motive lhs rhs eqProof body : Term) :
      CEvalN prog n env (.intEqSubst ty motive lhs rhs eqProof body) .trueIntro
    | isTrue {n : Nat} {env : List CVal} {cond : Term} {c : CVal} :
      CEvalN prog n env cond c →
      CEvalN prog (n + 1) env (.isTrue cond) (.isTrue c)
    | recCall {n : Nat} {env : List CVal} {defId : Nat} {args : List Term}
        {decProof : Term} {d : CDef} {cArgs : List CVal} {c : CVal} :
      prog.defs[defId]? = some d →
      d.piKind = .pure →
      args.length = d.params.length →
      CEvalListN prog n env args cArgs →
      CEvalN prog n cArgs.reverse d.body c →
      CEvalN prog (n + 1) env (.recCall defId args decProof) c

  private inductive CEvalListN (prog : CProgram) :
      Nat → List CVal → List Term → List CVal → Prop where
    | nil {n : Nat} {env : List CVal} : CEvalListN prog n env [] []
    | cons {n : Nat} {env : List CVal} {a : Term} {as : List Term}
        {ca : CVal} {cas : List CVal} :
      CEvalN prog n env a ca → CEvalListN prog n env as cas →
      CEvalListN prog n env (a :: as) (ca :: cas)
end

mutual
  private theorem cevalN_mono {prog : CProgram} {n1 n2 : Nat}
      {env : List CVal} {t : Term} {c : CVal}
      (hle : n1 ≤ n2) (h : CEvalN prog n1 env t c) :
      CEvalN prog n2 env t c := by
    cases h with
    | space => exact .space _ _
    | intTy => exact .intTy _ _
    | unitTy => exact .unitTy _
    | unitLit => exact .unitLit _
    | boolTy => exact .boolTy _
    | boolLit => exact .boolLit _ _
    | neverTy => exact .neverTy _
    | prop => exact .prop _
    | propTrue => exact .propTrue _
    | trueIntro => exact .trueIntro _
    | intLit => exact .intLit _ _
    | var hGet => exact .var hGet
    | lam => exact .lam _ _
    | tupleTy => exact .tupleTy _ _
    | propAndIntro => exact .propAndIntro _ _ _
    | propWeaken => exact .propWeaken _ _ _
    | liaProof => exact .liaProof _ _ _ _ _
    | intEqSubst => exact .intEqSubst _ _ _ _ _ _ _
    | defRef h1 h2 h3 =>
      cases n2 with
      | zero => omega
      | succ n2' => exact .defRef h1 h2 (cevalN_mono (by omega) h3)
    | pi h1 =>
      cases n2 with
      | zero => omega
      | succ n2' => exact .pi (cevalN_mono (by omega) h1)
    | app h1 h2 h3 =>
      cases n2 with
      | zero => omega
      | succ n2' =>
        exact .app (cevalN_mono (by omega) h1) (cevalN_mono (by omega) h2)
          (cevalN_mono (by omega) h3)
    | appTrueIntro h1 =>
      cases n2 with
      | zero => omega
      | succ n2' => exact .appTrueIntro (cevalN_mono (by omega) h1)
    | letIn h1 h2 =>
      cases n2 with
      | zero => omega
      | succ n2' =>
        exact .letIn (cevalN_mono (by omega) h1) (cevalN_mono (by omega) h2)
    | primBin h1 h2 h3 h4 =>
      cases n2 with
      | zero => omega
      | succ n2' =>
        exact .primBin h1 h2 (cevalN_mono (by omega) h3)
          (cevalN_mono (by omega) h4)
    | divUnchecked h1 h2 h3 h4 h5 h6 h7 =>
      cases n2 with
      | zero => omega
      | succ n2' =>
        exact .divUnchecked h1 h2 h3 h4 h5 (cevalN_mono (by omega) h6)
          (cevalN_mono (by omega) h7)
    | unitRec h1 h2 =>
      cases n2 with
      | zero => omega
      | succ n2' =>
        exact .unitRec (cevalN_mono (by omega) h1) (cevalN_mono (by omega) h2)
    | boolRecTrue h1 h2 =>
      cases n2 with
      | zero => omega
      | succ n2' =>
        exact .boolRecTrue (cevalN_mono (by omega) h1)
          (cevalN_mono (by omega) h2)
    | boolRecFalse h1 h2 =>
      cases n2 with
      | zero => omega
      | succ n2' =>
        exact .boolRecFalse (cevalN_mono (by omega) h1)
          (cevalN_mono (by omega) h2)
    | ann h1 =>
      cases n2 with
      | zero => omega
      | succ n2' => exact .ann (cevalN_mono (by omega) h1)
    | tupleLit h1 =>
      cases n2 with
      | zero => omega
      | succ n2' => exact .tupleLit (cevalListN_mono (by omega) h1)
    | tupleProj h1 h2 h3 =>
      cases n2 with
      | zero => omega
      | succ n2' => exact .tupleProj (cevalN_mono (by omega) h1) h2 h3
    | refineTy h1 =>
      cases n2 with
      | zero => omega
      | succ n2' => exact .refineTy (cevalN_mono (by omega) h1)
    | baseOf h1 h2 =>
      cases n2 with
      | zero => omega
      | succ n2' => exact .baseOf (cevalN_mono (by omega) h1) h2
    | refineMk h1 =>
      cases n2 with
      | zero => omega
      | succ n2' => exact .refineMk (cevalN_mono (by omega) h1)
    | unrefine h1 =>
      cases n2 with
      | zero => omega
      | succ n2' => exact .unrefine (cevalN_mono (by omega) h1)
    | proofOf h1 =>
      cases n2 with
      | zero => omega
      | succ n2' => exact .proofOf (cevalN_mono (by omega) h1)
    | liftTy h1 =>
      cases n2 with
      | zero => omega
      | succ n2' => exact .liftTy (cevalN_mono (by omega) h1)
    | lift h1 =>
      cases n2 with
      | zero => omega
      | succ n2' => exact .lift (cevalN_mono (by omega) h1)
    | lower h1 =>
      cases n2 with
      | zero => omega
      | succ n2' => exact .lower (cevalN_mono (by omega) h1)
    | propAndTrueLeft h1 h2 h3 =>
      cases n2 with
      | zero => omega
      | succ n2' =>
        exact .propAndTrueLeft h1 (cevalN_mono (by omega) h2)
          (cevalN_mono (by omega) h3)
    | propAndTrueRight h1 h2 h3 =>
      cases n2 with
      | zero => omega
      | succ n2' =>
        exact .propAndTrueRight h1 (cevalN_mono (by omega) h2) h3
    | propAnd h1 h2 h3 =>
      cases n2 with
      | zero => omega
      | succ n2' => exact .propAnd (cevalN_mono (by omega) h1) h2 h3
    | predOf h1 h2 h3 =>
      cases n2 with
      | zero => omega
      | succ n2' =>
        exact .predOf (cevalN_mono (by omega) h1) (cevalN_mono (by omega) h2)
          h3
    | isTrue h1 =>
      cases n2 with
      | zero => omega
      | succ n2' => exact .isTrue (cevalN_mono (by omega) h1)
    | recCall h1 h2 h3 h4 h5 =>
      cases n2 with
      | zero => omega
      | succ n2' =>
        exact .recCall h1 h2 h3 (cevalListN_mono (by omega) h4)
          (cevalN_mono (by omega) h5)
  termination_by (n1, (0 : Nat))

  private theorem cevalListN_mono {prog : CProgram} {n1 n2 : Nat}
      {env : List CVal} {ts : List Term} {cs : List CVal}
      (hle : n1 ≤ n2) (h : CEvalListN prog n1 env ts cs) :
      CEvalListN prog n2 env ts cs := by
    cases h with
    | nil => exact .nil
    | cons hA hRest =>
      exact .cons (cevalN_mono hle hA) (cevalListN_mono hle hRest)
  termination_by (n1, ts.length + 1)
end

private theorem ceval_to_cevalN_aux {prog : CProgram} {env : List CVal}
    {t : Term} {c : CVal} (h : CEval prog env t c) :
    ∃ n, CEvalN prog n env t c :=
  @CEval.rec prog
    (fun env t c _ => ∃ n, CEvalN prog n env t c)
    (fun env ts cs _ => ∃ n, CEvalListN prog n env ts cs)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ => True)
    (fun env lvl => ⟨0, .space env lvl⟩)
    (fun env ty => ⟨0, .intTy env ty⟩)
    (fun env => ⟨0, .unitTy env⟩)
    (fun env => ⟨0, .unitLit env⟩)
    (fun env => ⟨0, .boolTy env⟩)
    (fun env b => ⟨0, .boolLit env b⟩)
    (fun env => ⟨0, .neverTy env⟩)
    (fun env => ⟨0, .prop env⟩)
    (fun env => ⟨0, .propTrue env⟩)
    (fun env => ⟨0, .trueIntro env⟩)
    (fun env v => ⟨0, .intLit env v⟩)
    (fun hGet => ⟨0, .var hGet⟩)
    (fun h1 h2 _ ⟨n, hn⟩ => ⟨n + 1, .defRef h1 h2 hn⟩)
    (fun _ ⟨n, hn⟩ => ⟨n + 1, .pi hn⟩)
    (fun env body => ⟨0, .lam env body⟩)
    (fun _ _ _ ⟨n1, hn1⟩ ⟨n2, hn2⟩ ⟨n3, hn3⟩ =>
      ⟨Nat.max n1 (Nat.max n2 n3) + 1,
        .app (cevalN_mono (Nat.le_max_left _ _) hn1)
          (cevalN_mono (Nat.le_trans (Nat.le_max_left _ _)
            (Nat.le_max_right _ _)) hn2)
          (cevalN_mono (Nat.le_trans (Nat.le_max_right _ _)
            (Nat.le_max_right _ _)) hn3)⟩)
    (fun _ ⟨n, hn⟩ => ⟨n + 1, .appTrueIntro hn⟩)
    (fun _ _ ⟨n1, hn1⟩ ⟨n2, hn2⟩ =>
      ⟨Nat.max n1 n2 + 1,
        .letIn (cevalN_mono (Nat.le_max_left _ _) hn1)
          (cevalN_mono (Nat.le_max_right _ _) hn2)⟩)
    (fun h1 h2 _ _ ⟨n1, hn1⟩ ⟨n2, hn2⟩ =>
      ⟨Nat.max n1 n2 + 1,
        .primBin h1 h2 (cevalN_mono (Nat.le_max_left _ _) hn1)
          (cevalN_mono (Nat.le_max_right _ _) hn2)⟩)
    (fun h1 h2 h3 h4 h5 _ _ ⟨n1, hn1⟩ ⟨n2, hn2⟩ =>
      ⟨Nat.max n1 n2 + 1,
        .divUnchecked h1 h2 h3 h4 h5 (cevalN_mono (Nat.le_max_left _ _) hn1)
          (cevalN_mono (Nat.le_max_right _ _) hn2)⟩)
    (fun _ _ ⟨n1, hn1⟩ ⟨n2, hn2⟩ =>
      ⟨Nat.max n1 n2 + 1,
        .unitRec (cevalN_mono (Nat.le_max_left _ _) hn1)
          (cevalN_mono (Nat.le_max_right _ _) hn2)⟩)
    (fun _ _ ⟨n1, hn1⟩ ⟨n2, hn2⟩ =>
      ⟨Nat.max n1 n2 + 1,
        .boolRecTrue (cevalN_mono (Nat.le_max_left _ _) hn1)
          (cevalN_mono (Nat.le_max_right _ _) hn2)⟩)
    (fun _ _ ⟨n1, hn1⟩ ⟨n2, hn2⟩ =>
      ⟨Nat.max n1 n2 + 1,
        .boolRecFalse (cevalN_mono (Nat.le_max_left _ _) hn1)
          (cevalN_mono (Nat.le_max_right _ _) hn2)⟩)
    (fun _ ⟨n, hn⟩ => ⟨n + 1, .ann hn⟩)
    (fun env fs => ⟨0, .tupleTy env fs⟩)
    (fun _ ⟨n, hn⟩ => ⟨n + 1, .tupleLit hn⟩)
    (fun _ h2 h3 ⟨n, hn⟩ => ⟨n + 1, .tupleProj hn h2 h3⟩)
    (fun _ ⟨n, hn⟩ => ⟨n + 1, .refineTy hn⟩)
    (fun _ h2 ⟨n, hn⟩ => ⟨n + 1, .baseOf hn h2⟩)
    (fun _ ⟨n, hn⟩ => ⟨n + 1, .refineMk hn⟩)
    (fun _ ⟨n, hn⟩ => ⟨n + 1, .unrefine hn⟩)
    (fun _ ⟨n, hn⟩ => ⟨n + 1, .proofOf hn⟩)
    (fun _ ⟨n, hn⟩ => ⟨n + 1, .liftTy hn⟩)
    (fun _ ⟨n, hn⟩ => ⟨n + 1, .lift hn⟩)
    (fun _ ⟨n, hn⟩ => ⟨n + 1, .lower hn⟩)
    (fun h1 _ _ ⟨n1, hn1⟩ ⟨n2, hn2⟩ =>
      ⟨Nat.max n1 n2 + 1,
        .propAndTrueLeft h1 (cevalN_mono (Nat.le_max_left _ _) hn1)
          (cevalN_mono (Nat.le_max_right _ _) hn2)⟩)
    (fun h1 _ h3 ⟨n, hn⟩ => ⟨n + 1, .propAndTrueRight h1 hn h3⟩)
    (fun _ h2 h3 ⟨n, hn⟩ => ⟨n + 1, .propAnd hn h2 h3⟩)
    (fun _ _ h3 ⟨n1, hn1⟩ ⟨n2, hn2⟩ _ =>
      ⟨Nat.max n1 n2 + 1,
        .predOf (cevalN_mono (Nat.le_max_left _ _) hn1)
          (cevalN_mono (Nat.le_max_right _ _) hn2) h3⟩)
    (fun env l r => ⟨0, .propAndIntro env l r⟩)
    (fun env p tgt => ⟨0, .propWeaken env p tgt⟩)
    (fun env ty p tgt cert => ⟨0, .liaProof env ty p tgt cert⟩)
    (fun env ty m l r eq b => ⟨0, .intEqSubst env ty m l r eq b⟩)
    (fun _ ⟨n, hn⟩ => ⟨n + 1, .isTrue hn⟩)
    (fun h1 h2 h3 _ _ ⟨n1, hn1⟩ ⟨n2, hn2⟩ =>
      ⟨Nat.max n1 n2 + 1,
        .recCall h1 h2 h3 (cevalListN_mono (Nat.le_max_left _ _) hn1)
          (cevalN_mono (Nat.le_max_right _ _) hn2)⟩)
    (⟨0, .nil⟩)
    (fun _ _ ⟨n1, hn1⟩ ⟨n2, hn2⟩ =>
      ⟨Nat.max n1 n2,
        .cons (cevalN_mono (Nat.le_max_left _ _) hn1)
          (cevalListN_mono (Nat.le_max_right _ _) hn2)⟩)
    (by simp)
    (by simp)
    (by simp)
    (by simp)
    (by simp)
    (by simp)
    (by simp)
    (by simp)
    (by simp)
    (by simp)
    (by simp)
    (by simp)
    env t c h

private inductive CEvalApplyListN (prog : CProgram) (n : Nat)
    (env : List CVal) :
    CVal → List Term → CVal → Prop where
  | nil (c : CVal) : CEvalApplyListN prog n env c [] c
  | cons {cl : CClosure} {a : Term} {rest : List Term} {ca mid res : CVal} :
    CEvalN prog n env a ca →
    CEvalN prog n (ca :: cl.env) cl.body mid →
    CEvalApplyListN prog n env mid rest res →
    CEvalApplyListN prog n env (.lam cl) (a :: rest) res
  | trueIntro (a : Term) (rest : List Term) :
    CEvalApplyListN prog n env .trueIntro (a :: rest) .trueIntro

private theorem cevalN_collectAppSpine {prog : CProgram} {env : List CVal} :
    ∀ {t : Term} {acc : List Term} {n m : Nat} {c res : CVal},
      n ≤ m →
      CEvalN prog n env t c →
      CEvalApplyListN prog m env c acc res →
      ∃ nHead ≤ n, ∃ headC,
        CEvalN prog nHead env (collectAppSpine t acc).1 headC ∧
        CEvalApplyListN prog m env headC (collectAppSpine t acc).2 res
  | t, acc, n, m, c, _, hLe, ht, hAcc => by
    cases hEqT : t with
    | app fn arg =>
      subst hEqT
      simp only [collectAppSpine]
      have _hLt : termSize fn < termSize (.app fn arg) := by
        simp [termSize]; omega
      cases ht with
      | @app n' _ _ _ _ _ _ hFn hArg hBody =>
        obtain ⟨nHead, hLe', headC, h1, h2⟩ :=
          cevalN_collectAppSpine (by omega) hFn
            (.cons (cevalN_mono (by omega) hArg) (cevalN_mono (by omega) hBody)
              hAcc)
        exact ⟨nHead, by omega, headC, h1, h2⟩
      | @appTrueIntro n' _ _ _ hFn =>
        cases hAcc with
        | nil =>
          obtain ⟨nHead, hLe', headC, h1, h2⟩ :=
            cevalN_collectAppSpine (m := m) (by omega) hFn (.trueIntro arg [])
          exact ⟨nHead, by omega, headC, h1, h2⟩
        | trueIntro a r =>
          obtain ⟨nHead, hLe', headC, h1, h2⟩ :=
            cevalN_collectAppSpine (m := m) (by omega) hFn
              (.trueIntro arg (a :: r))
          exact ⟨nHead, by omega, headC, h1, h2⟩
    | ann inner ty =>
      subst hEqT
      simp only [collectAppSpine]
      have _hPos := termSize_pos ty
      have _hLt : termSize inner < termSize (.ann inner ty) := by
        simp [termSize]; omega
      cases ht with
      | @ann n' _ _ _ _ hIn =>
        obtain ⟨nHead, hLe', headC, h1, h2⟩ :=
          cevalN_collectAppSpine (by omega) hIn hAcc
        exact ⟨nHead, by omega, headC, h1, h2⟩
    | _ =>
      subst hEqT
      simp only [collectAppSpine]
      exact ⟨n, Nat.le_refl n, c, ht, hAcc⟩
termination_by t _ _ _ _ _ => termSize t

private theorem cevalN_wrapLams_apply {prog : CProgram} {env cAcc : List CVal}
    {nHead m k : Nat} {body : Term} {args : List Term} {fnVal res : CVal}
    (hLen : args.length = k)
    (hLe : nHead ≤ m)
    (hWrap : CEvalN prog nHead cAcc (wrapLams k body) fnVal)
    (hApp : CEvalApplyListN prog m env fnVal args res) :
    ∃ cArgs, CEvalListN prog m env args cArgs ∧
      CEvalN prog m (cArgs.reverse ++ cAcc) body res := by
  induction k generalizing nHead args cAcc fnVal with
  | zero =>
    cases args with
    | nil =>
      cases hApp
      exact ⟨[], .nil, cevalN_mono hLe (by simpa [wrapLams] using hWrap)⟩
    | cons _ _ => simp at hLen
  | succ k' ih =>
    cases args with
    | nil => simp at hLen
    | cons a rest =>
      simp only [wrapLams] at hWrap
      cases hWrap
      cases hApp with
      | cons hA hMid hRest =>
        have hLen' : rest.length = k' := by simpa using hLen
        obtain ⟨cRest, hCRest, hBody⟩ :=
          ih hLen' (Nat.le_refl m) hMid hRest
        exact ⟨_ :: cRest, .cons hA hCRest, by simpa using hBody⟩

mutual
  private theorem cevalN_implies_runtime_eval {prog : CProgram}
      {rProg : RProgram} (hErase : eraseProgram prog = .ok rProg)
      {paramMasks : Array (List Bool)}
      (hMasks : buildParamMasks prog = .ok paramMasks)
      (bound n : Nat) {mask : List Bool} {cEnv : List CVal}
      {rEnv : List Value} {t : Term} {c : CVal} {rExpr : RExpr}
      (hEnv : EnvRtRel mask cEnv rEnv)
      (hCEval : CEvalN prog n cEnv t c)
      (hEr : eraseExpr prog bound paramMasks mask t = .ok rExpr) :
      ∃ rv, CValRtRel c rv ∧
        Fun.Runtime.evalExprFuel n rProg rEnv rExpr = some (.ok rv) ∧
        ∀ k, Steps rProg (.eval rEnv rExpr k) (.ret rv k) := by
    match hT : t with
    | .var ix =>
      subst hT
      cases hCEval with
      | var hGet =>
        unfold eraseExpr at hEr
        obtain ⟨rIx, hVar, hOk⟩ := except_bind_ok hEr
        cases hOk
        obtain ⟨_, rv, hLook, hRel⟩ := hEnv.lookup hGet hVar
        simp only [Nat.sub_zero] at hLook
        exact ⟨rv, hRel, by simp [Fun.Runtime.evalExprFuel, hLook],
          fun _ => Steps.single (.var hLook)⟩
    | .letIn mult ty val body =>
      subst hT
      cases hCEval with
      | @letIn n' _ _ _ _ _ v _ hVal hBody =>
        unfold eraseExpr at hEr
        obtain ⟨erased, _, hIf⟩ := except_bind_ok hEr
        cases erased with
        | true =>
          simp only [↓reduceIte] at hIf
          obtain ⟨rv, hRel, hEv, hSt⟩ :=
            cevalN_implies_runtime_eval hErase hMasks bound n' (.skip hEnv)
              hBody hIf
          exact ⟨rv, hRel, evalExprFuel_mono (by omega) hEv, hSt⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hIf
          obtain ⟨rVal, hValEr, hRest⟩ := except_bind_ok hIf
          obtain ⟨rBody, hBodyEr, hOk⟩ := except_bind_ok hRest
          cases hOk
          obtain ⟨rv, hRelV, hEvV, hStV⟩ :=
            cevalN_implies_runtime_eval hErase hMasks bound n' hEnv hVal hValEr
          obtain ⟨rb, hRelB, hEvB, hStB⟩ :=
            cevalN_implies_runtime_eval hErase hMasks bound n'
              (.keep hRelV hEnv) hBody hBodyEr
          have hEvV' := evalExprFuel_mono (f2 := n' + 1) (by omega) hEvV
          have hEvB' := evalExprFuel_mono (f2 := n' + 1) (by omega) hEvB
          refine ⟨rb, hRelB,
            by simp [Fun.Runtime.evalExprFuel, hEvV', hEvB'],
            fun k => .step .letIn ((hStV _).trans (.step .retLetBody (hStB k)))⟩
    | .intLit v =>
      subst hT
      cases hCEval
      simp only [eraseExpr, Except.ok.injEq] at hEr
      subst hEr
      exact ⟨.int v, .int v, by simp [Fun.Runtime.evalExprFuel],
        fun _ => Steps.single (.int)⟩
    | .unitLit =>
      subst hT
      cases hCEval
      simp only [eraseExpr, Except.ok.injEq] at hEr
      subst hEr
      exact ⟨.unit, .unit, by simp [Fun.Runtime.evalExprFuel],
        fun _ => Steps.single .unit⟩
    | .boolLit b =>
      subst hT
      cases hCEval
      simp only [eraseExpr, Except.ok.injEq] at hEr
      subst hEr
      exact ⟨.bool b, .bool b, by simp [Fun.Runtime.evalExprFuel],
        fun _ => Steps.single .bool⟩
    | .unitRec m scrut body =>
      subst hT
      cases hCEval with
      | @unitRec n' _ _ _ _ _ hS hB =>
        unfold eraseExpr at hEr
        obtain ⟨rs, hSEr, hRest⟩ := except_bind_ok hEr
        obtain ⟨rb, hBEr, hOk⟩ := except_bind_ok hRest
        cases hOk
        obtain ⟨rvs, _, hEvS, hStS⟩ :=
          cevalN_implies_runtime_eval hErase hMasks bound n' hEnv hS hSEr
        obtain ⟨rvb, hRelB, hEvB, hStB⟩ :=
          cevalN_implies_runtime_eval hErase hMasks bound n' hEnv hB hBEr
        have hEvS' := evalExprFuel_mono (f2 := n' + 1) (by omega) hEvS
        have hEvB' := evalExprFuel_mono (f2 := n' + 1) (by omega) hEvB
        refine ⟨rvb, hRelB,
          by simp [Fun.Runtime.evalExprFuel, hEvS', hEvB'],
          fun k => .step .seq ((hStS _).trans (.step .retSeq (hStB k)))⟩
    | .boolRec m scrut tBr eBr =>
      subst hT
      unfold eraseExpr at hEr
      obtain ⟨rc, hCEr, h1⟩ := except_bind_ok hEr
      obtain ⟨rt, hTEr, h2⟩ := except_bind_ok h1
      obtain ⟨re, hEEr, hOk⟩ := except_bind_ok h2
      cases hOk
      cases hCEval with
      | @boolRecTrue n' _ _ _ _ _ _ hS hT =>
        obtain ⟨rvc, hRelC, hEvC, hStC⟩ :=
          cevalN_implies_runtime_eval hErase hMasks bound n' hEnv hS hCEr
        cases hRelC
        obtain ⟨rvt, hRelT, hEvT, hStT⟩ :=
          cevalN_implies_runtime_eval hErase hMasks bound n' (.skip hEnv)
            hT hTEr
        have hEvC' := evalExprFuel_mono (f2 := n' + 1) (by omega) hEvC
        have hEvT' := evalExprFuel_mono (f2 := n' + 1) (by omega) hEvT
        refine ⟨rvt, hRelT,
          by simp [Fun.Runtime.evalExprFuel, hEvC', hEvT'],
          fun k => .step .ifElse ((hStC _).trans (.step .retIfTrue (hStT k)))⟩
      | @boolRecFalse n' _ _ _ _ _ _ hS hE =>
        obtain ⟨rvc, hRelC, hEvC, hStC⟩ :=
          cevalN_implies_runtime_eval hErase hMasks bound n' hEnv hS hCEr
        cases hRelC
        obtain ⟨rve, hRelE, hEvE, hStE⟩ :=
          cevalN_implies_runtime_eval hErase hMasks bound n' (.skip hEnv)
            hE hEEr
        have hEvC' := evalExprFuel_mono (f2 := n' + 1) (by omega) hEvC
        have hEvE' := evalExprFuel_mono (f2 := n' + 1) (by omega) hEvE
        refine ⟨rve, hRelE,
          by simp [Fun.Runtime.evalExprFuel, hEvC', hEvE'],
          fun k => .step .ifElse ((hStC _).trans (.step .retIfFalse (hStE k)))⟩
    | .ann inner _ =>
      subst hT
      cases hCEval with
      | @ann n' _ _ _ _ hIn =>
        unfold eraseExpr at hEr
        obtain ⟨rv, hRel, hEv, hSt⟩ :=
          cevalN_implies_runtime_eval hErase hMasks bound n' hEnv hIn hEr
        exact ⟨rv, hRel, evalExprFuel_mono (by omega) hEv, hSt⟩
    | .primBin op ty l r =>
      subst hT
      cases hCEval with
      | @primBin n' _ _ _ _ _ lv rv hlTy hrTy hL hR =>
        unfold eraseExpr at hEr
        obtain ⟨rl, hLEr, hRest⟩ := except_bind_ok hEr
        obtain ⟨rr, hREr, hOk⟩ := except_bind_ok hRest
        cases hOk
        obtain ⟨rvl, hRelL, hEvL, hStL⟩ :=
          cevalN_implies_runtime_eval hErase hMasks bound n' hEnv hL hLEr
        obtain ⟨rvr, hRelR, hEvR, hStR⟩ :=
          cevalN_implies_runtime_eval hErase hMasks bound n' hEnv hR hREr
        cases hRelL; cases hRelR
        have hEvL' := evalExprFuel_mono (f2 := n' + 1) (by omega) hEvL
        have hEvR' := evalExprFuel_mono (f2 := n' + 1) (by omega) hEvR
        have hTy : lv.ty = rv.ty := hlTy.trans hrTy.symm
        cases op with
        | wrappingAdd =>
          have hAdd := IntVal.wrappingAdd?_eq_some hTy
          rw [evalPureCVal_wrappingAdd_eq hAdd]
          refine ⟨.int _, .int _,
            by simp [Fun.Runtime.evalExprFuel, evalBinOp,
              eraseBinOp, hEvL', hEvR', hAdd],
            fun k => .step .bin ((hStL _).trans (.step .retBinLeft
              ((hStR _).trans (Steps.single (.retBinWrappingAdd hAdd)))))⟩
        | wrappingSub =>
          have hSub := IntVal.wrappingSub?_eq_some hTy
          rw [evalPureCVal_wrappingSub_eq hSub]
          refine ⟨.int _, .int _,
            by simp [Fun.Runtime.evalExprFuel, evalBinOp,
              eraseBinOp, hEvL', hEvR', hSub],
            fun k => .step .bin ((hStL _).trans (.step .retBinLeft
              ((hStR _).trans (Steps.single (.retBinWrappingSub hSub)))))⟩
        | wrappingMul =>
          have hMul := IntVal.wrappingMul?_eq_some hTy
          rw [evalPureCVal_wrappingMul_eq hMul]
          refine ⟨.int _, .int _,
            by simp [Fun.Runtime.evalExprFuel, evalBinOp,
              eraseBinOp, hEvL', hEvR', hMul],
            fun k => .step .bin ((hStL _).trans (.step .retBinLeft
              ((hStR _).trans (Steps.single (.retBinWrappingMul hMul)))))⟩
        | eq =>
          have hEq := IntVal.eq?_eq_some hTy
          rw [evalPureCVal_eq_eq hEq]
          refine ⟨.bool _, .bool _,
            by simp [Fun.Runtime.evalExprFuel, evalBinOp,
              eraseBinOp, hEvL', hEvR', hEq],
            fun k => .step .bin ((hStL _).trans (.step .retBinLeft
              ((hStR _).trans (Steps.single (.retBinEq hEq)))))⟩
        | ne =>
          have hNe := IntVal.ne?_eq_some hTy
          rw [evalPureCVal_ne_eq hNe]
          refine ⟨.bool _, .bool _,
            by simp [Fun.Runtime.evalExprFuel, evalBinOp,
              eraseBinOp, hEvL', hEvR', hNe],
            fun k => .step .bin ((hStL _).trans (.step .retBinLeft
              ((hStR _).trans (Steps.single (.retBinNe hNe)))))⟩
        | lt =>
          have hLt := IntVal.lt?_eq_some hTy
          rw [evalPureCVal_lt_eq hLt]
          refine ⟨.bool _, .bool _,
            by simp [Fun.Runtime.evalExprFuel, evalBinOp,
              eraseBinOp, hEvL', hEvR', hLt],
            fun k => .step .bin ((hStL _).trans (.step .retBinLeft
              ((hStR _).trans (Steps.single (.retBinLt hLt)))))⟩
        | le =>
          have hLe := IntVal.le?_eq_some hTy
          rw [evalPureCVal_le_eq hLe]
          refine ⟨.bool _, .bool _,
            by simp [Fun.Runtime.evalExprFuel, evalBinOp,
              eraseBinOp, hEvL', hEvR', hLe],
            fun k => .step .bin ((hStL _).trans (.step .retBinLeft
              ((hStR _).trans (Steps.single (.retBinLe hLe)))))⟩
    | .divUnchecked op ty l r nz noOv =>
      subst hT
      cases hCEval with
      | @divUnchecked n' _ _ _ _ _ _ _ a b q ha hb hNz hNoOv hDiv hL hR =>
        unfold eraseExpr at hEr
        obtain ⟨rl, hLEr, hRest⟩ := except_bind_ok hEr
        obtain ⟨rr, hREr, hOk⟩ := except_bind_ok hRest
        cases hOk
        obtain ⟨rvl, hRelL, hEvL, hStL⟩ :=
          cevalN_implies_runtime_eval hErase hMasks bound n' hEnv hL hLEr
        obtain ⟨rvr, hRelR, hEvR, hStR⟩ :=
          cevalN_implies_runtime_eval hErase hMasks bound n' hEnv hR hREr
        cases hRelL; cases hRelR
        have hEvL' := evalExprFuel_mono (f2 := n' + 1) (by omega) hEvL
        have hEvR' := evalExprFuel_mono (f2 := n' + 1) (by omega) hEvR
        have hTy : a.ty = b.ty := ha.trans hb.symm
        have hNz' : ¬ b.isZero = true := by simp [hNz]
        have hNoOv' : ¬ IntVal.isDivOverflow a b = true := by simp [hNoOv]
        cases op with
        | div =>
          simp only [evalCoreDivOp] at hDiv
          refine ⟨.int q, .int q,
            by simp [Fun.Runtime.evalExprFuel, evalBinOp, eraseDivOp,
              evalDivRem, hEvL', hEvR', hTy, hNz, hNoOv, hDiv],
            fun k => .step .bin ((hStL _).trans (.step .retBinLeft
              ((hStR _).trans (Steps.single
                (.retBinDivUncheckedOk hTy hNz' hNoOv' hDiv)))))⟩
        | rem =>
          simp only [evalCoreDivOp] at hDiv
          refine ⟨.int q, .int q,
            by simp [Fun.Runtime.evalExprFuel, evalBinOp, eraseDivOp,
              evalDivRem, hEvL', hEvR', hTy, hNz, hNoOv, hDiv],
            fun k => .step .bin ((hStL _).trans (.step .retBinLeft
              ((hStR _).trans (Steps.single
                (.retBinRemUncheckedOk hTy hNz' hNoOv' hDiv)))))⟩
    | .tupleLit es =>
      subst hT
      cases hCEval with
      | @tupleLit n' _ _ _ hEs =>
        have _hEs : 2 * termListSize es + 1 <
            2 * termSize (.tupleLit es) := by
          simp [termSize]; omega
        unfold eraseExpr at hEr
        obtain ⟨rv, hRel, hEv, hSt⟩ :=
          cevalN_eraseTupleElems hErase hMasks bound n' hEnv hEs hEr
        exact ⟨rv, hRel, evalExprFuel_mono (by omega) hEv, hSt⟩
    | .tupleProj ix arity tuple =>
      subst hT
      cases hCEval with
      | @tupleProj n' _ _ _ _ _ _ hTup hLen hGet =>
        unfold eraseExpr at hEr
        split at hEr
        · cases hEr
        · rename_i hNotInvalid
          have hGe2 : 2 ≤ arity := by
            have : ¬ (arity < 2) := by
              intro hLt
              apply hNotInvalid
              simp [hLt]
            omega
          have hIxLt : ix < arity := by
            have : ¬ (ix ≥ arity) := by
              intro hGe
              apply hNotInvalid
              simp [hGe]
            omega
          obtain ⟨rTup, hTupEr, hOk⟩ := except_bind_ok hEr
          cases hOk
          obtain ⟨rv, hRel, hEv, hSt⟩ :=
            cevalN_implies_runtime_eval hErase hMasks bound n' hEnv hTup hTupEr
          have hEv' := evalExprFuel_mono (f2 := n' + 1) (by omega) hEv
          exact cvalRtRel_wrapTupleProj hEv' hSt hRel hLen hGe2 hIxLt hGet
    | .refineMk v _ =>
      subst hT
      cases hCEval with
      | @refineMk n' _ _ _ _ hV =>
        unfold eraseExpr at hEr
        obtain ⟨rv, hRel, hEv, hSt⟩ :=
          cevalN_implies_runtime_eval hErase hMasks bound n' hEnv hV hEr
        exact ⟨rv, hRel, evalExprFuel_mono (by omega) hEv, hSt⟩
    | .unrefine t =>
      subst hT
      cases hCEval with
      | @unrefine n' _ _ _ hV =>
        unfold eraseExpr at hEr
        obtain ⟨rv, hRel, hEv, hSt⟩ :=
          cevalN_implies_runtime_eval hErase hMasks bound n' hEnv hV hEr
        exact ⟨rv, hRel, evalExprFuel_mono (by omega) hEv, hSt⟩
    | .lift v =>
      subst hT
      cases hCEval with
      | @lift n' _ _ _ hV =>
        unfold eraseExpr at hEr
        obtain ⟨rv, hRel, hEv, hSt⟩ :=
          cevalN_implies_runtime_eval hErase hMasks bound n' hEnv hV hEr
        exact ⟨rv, .lift hRel, evalExprFuel_mono (by omega) hEv, hSt⟩
    | .lower v =>
      subst hT
      cases hCEval with
      | @lower n' _ _ _ hV =>
        unfold eraseExpr at hEr
        obtain ⟨rv, hRel, hEv, hSt⟩ :=
          cevalN_implies_runtime_eval hErase hMasks bound n' hEnv hV hEr
        cases hRel with
        | lift hInner =>
          exact ⟨rv, hInner, evalExprFuel_mono (by omega) hEv, hSt⟩
    | .defRef id =>
      subst hT
      cases hCEval with
      | @defRef n' _ _ d _ hDef _ hBody =>
        unfold eraseExpr at hEr
        simp only [hDef] at hEr
        split at hEr
        · cases hEr
        · rename_i hNotSpace0
          split at hEr
          · rename_i hIdLt
            split at hEr
            · rename_i hEmpty
              cases hEr
              have hParamsNil : d.params = [] := List.isEmpty_iff.mp hEmpty
              have hIdSize : id < prog.defs.size := by
                cases h : decide (id < prog.defs.size) with
                | true => exact of_decide_eq_true h
                | false =>
                  have hGe : prog.defs.size ≤ id :=
                    Nat.le_of_not_lt (of_decide_eq_false h)
                  simp [Array.getElem?_eq_none hGe] at hDef
              obtain ⟨_, paramMasks', hMasks', hSize, hSpec⟩ :=
                eraseProgram_defs_spec hErase
              have hMEq : paramMasks' = paramMasks :=
                Except.ok.inj (hMasks'.symm.trans hMasks)
              subst hMEq
              have hSpecId := hSpec id hIdSize
              have hDefEq : prog.defs[id]'hIdSize = d :=
                Option.some.inj (by rw [← Array.getElem?_eq_getElem hIdSize,
                  hDef])
              simp only [hDefEq, hNotSpace0, Bool.false_eq_true, ↓reduceIte]
                at hSpecId
              obtain ⟨dMask, rBody, _, hMask, hBodyEr, hFuncEq⟩ := hSpecId
              rw [hParamsNil] at hMask
              simp only [buildParamMask, buildParamMaskAux,
                Except.ok.injEq] at hMask
              subst hMask
              simp only [hParamsNil, List.length_nil, wrapLams] at hBody
              obtain ⟨rv, hRel, hEvB, hStB⟩ :=
                cevalN_implies_runtime_eval hErase hMasks id n' .nil hBody
                  hBodyEr
              have hFuncLt : id < rProg.funcs.size := by omega
              refine ⟨rv, hRel, ?_, ?_⟩
              · simp only [Fun.Runtime.evalExprFuel, hFuncLt, ↓reduceDIte,
                  Fun.Runtime.evalArgsFuel, List.length_nil, hFuncEq]
                simp [hEvB]
              · intro k
                refine .step (.callEmpty hFuncLt (by simp [hFuncEq])) ?_
                simpa [hFuncEq] using hStB k
            · cases hEr
          · cases hEr
    | .app fn arg =>
      subst hT
      have hSpineBound : 2 * termListSize (collectAppSpine fn [arg]).2 + 1 <
          2 * termSize (.app fn arg) := by
        have hb := collectAppSpine_bound fn [arg]
        simp only [termListSize, termSize] at hb ⊢
        omega
      unfold eraseExpr at hEr
      dsimp only at hEr
      generalize hSp : collectAppSpine fn [arg] = sp at hEr hSpineBound
      cases hHead : sp.1 with
      | defRef id =>
        rw [hHead] at hEr
        cases hDef : prog.defs[id]? with
        | none => simp [hDef] at hEr
        | some d =>
          cases hPm : paramMasks[id]? with
          | none => simp [hDef, hPm] at hEr
          | some defMask =>
            simp only [hDef, hPm] at hEr
            split at hEr
            · cases hEr
            · rename_i hNotSpace0
              split at hEr
              · rename_i hIdLt
                split at hEr
                · rename_i hArityEq
                  obtain ⟨rArgs, hArgsEr, hOk⟩ := except_bind_ok hEr
                  cases hOk
                  have hIdSize : id < prog.defs.size := by
                    cases h : decide (id < prog.defs.size) with
                    | true => exact of_decide_eq_true h
                    | false =>
                      have hGe : prog.defs.size ≤ id :=
                        Nat.le_of_not_lt (of_decide_eq_false h)
                      simp [Array.getElem?_eq_none hGe] at hDef
                  obtain ⟨_, paramMasks', hMasks', hSize, hSpec⟩ :=
                    eraseProgram_defs_spec hErase
                  have hMEq : paramMasks' = paramMasks :=
                    Except.ok.inj (hMasks'.symm.trans hMasks)
                  subst hMEq
                  have hSpecId := hSpec id hIdSize
                  have hDefEq : prog.defs[id]'hIdSize = d :=
                    Option.some.inj
                      (by rw [← Array.getElem?_eq_getElem hIdSize, hDef])
                  simp only [hDefEq, hNotSpace0, Bool.false_eq_true, ↓reduceIte]
                    at hSpecId
                  obtain ⟨dMask, rBody, hGetMask, hMask, hBodyEr, hFuncEq⟩ :=
                    hSpecId
                  have hMaskEq : defMask = dMask :=
                    Option.some.inj (hPm.symm.trans hGetMask)
                  subst hMaskEq
                  have hFwd : defMask.reverse =
                      d.params.map (fun p => !isErased prog.caps p.mult p.ty) :=
                    by simp [buildParamMask_ok_ceval hMask]
                  have hLenEq : sp.2.length = d.params.length := by
                    have h1 := eq_of_beq hArityEq
                    rw [h1, hFwd, List.length_map]
                  cases hCEval with
                  | @app n' _ _ _ _ _ _ hFn hArg hBody =>
                    obtain ⟨nHead, hLeHead, headC, hHeadEv, hAppList⟩ :=
                      cevalN_collectAppSpine (m := n') (Nat.le_refl n') hFn
                        (.cons hArg hBody (.nil _))
                    simp only [hSp, hHead] at hHeadEv hAppList
                    cases hHeadEv with
                    | @defRef nWrap _ _ d2 _ hDef2 _ hWrap =>
                      have hdEq := Option.some.inj (hDef.symm.trans hDef2)
                      subst hdEq
                      obtain ⟨cArgs, hCArgs, hDefBody⟩ :=
                        cevalN_wrapLams_apply hLenEq (by omega) hWrap hAppList
                      obtain ⟨rVals, hCallEnv, hEvalArgs, hStepsArgs⟩ :=
                        cevalN_eraseArgsByMask hErase hMasks bound n'
                          hEnv .nil hCArgs hMask hFwd hArgsEr
                      simp only [List.append_nil] at hCallEnv hDefBody
                      obtain ⟨rv, hRel, hEvBody, hStBody⟩ :=
                        cevalN_implies_runtime_eval hErase hMasks id n'
                          hCallEnv hDefBody hBodyEr
                      have hFuncLt : id < rProg.funcs.size := by omega
                      have hRValLen :
                          rVals.length = (rProg.funcs[id]'hFuncLt).arity := by
                        have hRev := hCallEnv.length_eq
                        simp only [List.length_reverse] at hRev
                        simpa [hFuncEq] using hRev
                      have hEvArgs := evalArgsFuel_of_listRel
                        (ListRel.mono (fun _ _ hE =>
                          evalExprFuel_mono (Nat.le_succ n') hE) hEvalArgs)
                      refine ⟨rv, hRel, ?_, ?_⟩
                      · unfold Fun.Runtime.evalExprFuel
                        simp only [hFuncLt, ↓reduceDIte, hEvArgs, hRValLen,
                          beq_self_eq_true, ↓reduceIte]
                        simpa [hFuncEq] using hEvBody
                      · intro k
                        refine (steps_call hFuncLt hRValLen hStepsArgs).trans ?_
                        simpa [hFuncEq] using hStBody k
                  | @appTrueIntro n' _ _ _ hFn =>
                    obtain ⟨nHead, hLeHead, headC, hHeadEv, hAppList⟩ :=
                      cevalN_collectAppSpine (m := n') (Nat.le_refl n') hFn
                        (.trueIntro arg [])
                    simp only [hSp, hHead] at hHeadEv hAppList
                    cases hHeadEv with
                    | @defRef nWrap _ _ d2 _ hDef2 _ hWrap =>
                      have hdEq := Option.some.inj (hDef.symm.trans hDef2)
                      subst hdEq
                      obtain ⟨cArgs, hCArgs, hDefBody⟩ :=
                        cevalN_wrapLams_apply hLenEq (by omega) hWrap hAppList
                      obtain ⟨rVals, hCallEnv, hEvalArgs, hStepsArgs⟩ :=
                        cevalN_eraseArgsByMask hErase hMasks bound n'
                          hEnv .nil hCArgs hMask hFwd hArgsEr
                      simp only [List.append_nil] at hCallEnv hDefBody
                      obtain ⟨rv, hRel, hEvBody, hStBody⟩ :=
                        cevalN_implies_runtime_eval hErase hMasks id n'
                          hCallEnv hDefBody hBodyEr
                      have hFuncLt : id < rProg.funcs.size := by omega
                      have hRValLen :
                          rVals.length = (rProg.funcs[id]'hFuncLt).arity := by
                        have hRev := hCallEnv.length_eq
                        simp only [List.length_reverse] at hRev
                        simpa [hFuncEq] using hRev
                      have hEvArgs := evalArgsFuel_of_listRel
                        (ListRel.mono (fun _ _ hE =>
                          evalExprFuel_mono (Nat.le_succ n') hE) hEvalArgs)
                      refine ⟨rv, hRel, ?_, ?_⟩
                      · unfold Fun.Runtime.evalExprFuel
                        simp only [hFuncLt, ↓reduceDIte, hEvArgs, hRValLen,
                          beq_self_eq_true, ↓reduceIte]
                        simpa [hFuncEq] using hEvBody
                      · intro k
                        refine (steps_call hFuncLt hRValLen hStepsArgs).trans ?_
                        simpa [hFuncEq] using hStBody k
                · cases hEr
              · cases hEr
      | _ =>
        rw [hHead] at hEr
        cases hEr
    | .recCall defId args decProof =>
      subst hT
      cases hCEval with
      | @recCall n' _ _ _ _ d cArgs _ hDef hPure hLenArgs hCArgs hBody =>
        unfold eraseExpr at hEr
        dsimp only at hEr
        split at hEr
        · cases hEr
        · rw [hDef] at hEr
          cases hPm : paramMasks[defId]? with
          | none => simp [hPm] at hEr
          | some defMask =>
            rw [hPm] at hEr
            dsimp only at hEr
            split at hEr
            · cases hEr
            · rename_i hNotSpace0
              split at hEr
              · rename_i hArityEq
                obtain ⟨rArgs, hArgsEr, hOk⟩ := except_bind_ok hEr
                cases hOk
                have hIdSize : defId < prog.defs.size := by
                  cases h : decide (defId < prog.defs.size) with
                  | true => exact of_decide_eq_true h
                  | false =>
                    have hGe : prog.defs.size ≤ defId :=
                      Nat.le_of_not_lt (of_decide_eq_false h)
                    simp [Array.getElem?_eq_none hGe] at hDef
                obtain ⟨_, paramMasks', hMasks', hSize, hSpec⟩ :=
                  eraseProgram_defs_spec hErase
                have hMEq : paramMasks' = paramMasks :=
                  Except.ok.inj (hMasks'.symm.trans hMasks)
                subst hMEq
                have hSpecId := hSpec defId hIdSize
                have hDefEq : prog.defs[defId]'hIdSize = d :=
                  Option.some.inj
                    (by rw [← Array.getElem?_eq_getElem hIdSize, hDef])
                simp only [hDefEq, hNotSpace0, Bool.false_eq_true, ↓reduceIte]
                  at hSpecId
                obtain ⟨dMask, rBody, hGetMask, hMask, hBodyEr, hFuncEq⟩ :=
                  hSpecId
                have hMaskEq : defMask = dMask :=
                  Option.some.inj (hPm.symm.trans hGetMask)
                subst hMaskEq
                have hFwd : defMask.reverse =
                    d.params.map (fun p => !isErased prog.caps p.mult p.ty) :=
                  by simp [buildParamMask_ok_ceval hMask]
                obtain ⟨rVals, hCallEnv, hEvalArgs, hStepsArgs⟩ :=
                  cevalN_eraseArgsByMask hErase hMasks bound n' hEnv .nil
                    hCArgs hMask hFwd hArgsEr
                simp only [List.append_nil] at hCallEnv
                obtain ⟨rv, hRel, hEvBody, hStBody⟩ :=
                  cevalN_implies_runtime_eval hErase hMasks defId n' hCallEnv
                    hBody hBodyEr
                have hFuncLt : defId < rProg.funcs.size := by omega
                have hRValLen :
                    rVals.length = (rProg.funcs[defId]'hFuncLt).arity := by
                  have hRev := hCallEnv.length_eq
                  simp only [List.length_reverse] at hRev
                  simpa [hFuncEq] using hRev
                have hEvArgs := evalArgsFuel_of_listRel
                  (ListRel.mono (fun _ _ hE =>
                    evalExprFuel_mono (Nat.le_succ n') hE) hEvalArgs)
                refine ⟨rv, hRel, ?_, ?_⟩
                · unfold Fun.Runtime.evalExprFuel
                  simp only [hFuncLt, ↓reduceDIte, hEvArgs, hRValLen,
                    beq_self_eq_true, ↓reduceIte]
                  simpa [hFuncEq] using hEvBody
                · intro k
                  refine (steps_call hFuncLt hRValLen hStepsArgs).trans ?_
                  simpa [hFuncEq] using hStBody k
              · cases hEr
    | .neverRec _ _ | .trapAbort _ _ | .falseElim _ =>
      subst hT; cases hCEval
    | .space _ | .cap | .intTy _ | .unitTy | .boolTy | .neverTy | .capRef _
    | .pi _ _ _ _ | .lam _ | .tupleTy _ | .refineTy _ _ | .baseOf _
    | .proofOf _ | .liftTy _ _ | .prop | .propTrue | .propAnd _ _
    | .predOf _ _ | .propAndIntro _ _ | .propWeaken _ _ | .liaProof _ _ _ _
    | .intEqSubst _ _ _ _ _ _ | .isTrue _
    | .trueIntro =>
      subst hT; unfold eraseExpr at hEr; cases hEr
  termination_by (n, 2 * termSize t)
  decreasing_by
    all_goals
      first
      | (left; omega)
      | (right; simp only [termSize]; omega)
      | (right; omega)

  private theorem cevalN_eraseTupleElems {prog : CProgram}
      {rProg : RProgram} (hErase : eraseProgram prog = .ok rProg)
      {paramMasks : Array (List Bool)}
      (hMasks : buildParamMasks prog = .ok paramMasks)
      (bound n : Nat) {mask : List Bool} {cEnv : List CVal}
      {rEnv : List Value} {es : List Term} {cs : List CVal} {rExpr : RExpr}
      (hEnv : EnvRtRel mask cEnv rEnv)
      (hCEs : CEvalListN prog n cEnv es cs)
      (hEr : eraseTupleElems prog bound paramMasks mask es = .ok rExpr) :
      ∃ rv, CValRtRel (.tupleLit cs) rv ∧
        Fun.Runtime.evalExprFuel n rProg rEnv rExpr = some (.ok rv) ∧
        ∀ k, Steps rProg (.eval rEnv rExpr k) (.ret rv k) := by
    match es with
    | [a, b] =>
      cases hCEs with
      | cons hA hRest =>
        cases hRest with
        | cons hB hNil =>
          cases hNil
          unfold eraseTupleElems at hEr
          obtain ⟨ra, hAEr, h1⟩ := except_bind_ok hEr
          obtain ⟨rb, hBEr, hOk⟩ := except_bind_ok h1
          cases hOk
          obtain ⟨rva, hRelA, hEvA, hStA⟩ :=
            cevalN_implies_runtime_eval hErase hMasks bound n hEnv hA hAEr
          obtain ⟨rvb, hRelB, hEvB, hStB⟩ :=
            cevalN_implies_runtime_eval hErase hMasks bound n hEnv hB hBEr
          refine ⟨.pair rva rvb, .tupleTwo hRelA hRelB,
            by simp [Fun.Runtime.evalExprFuel, hEvA, hEvB],
            fun k => .step .pair ((hStA _).trans (.step .retPairLeft
              ((hStB _).trans (Steps.single .retPairRight))))⟩
    | a :: b :: c :: rest =>
      have _hA : 0 < termSize a := termSize_pos a
      cases hCEs with
      | cons hA hRest =>
        unfold eraseTupleElems at hEr
        obtain ⟨ra, hAEr, h1⟩ := except_bind_ok hEr
        obtain ⟨rRest, hRestEr, hOk⟩ := except_bind_ok h1
        cases hOk
        obtain ⟨rva, hRelA, hEvA, hStA⟩ :=
          cevalN_implies_runtime_eval hErase hMasks bound n hEnv hA hAEr
        obtain ⟨rvRest, hRelRest, hEvRest, hStRest⟩ :=
          cevalN_eraseTupleElems hErase hMasks bound n hEnv hRest hRestEr
        cases hRest with
        | cons hB hRest2 =>
          cases hRest2 with
          | cons hC hRest3 =>
            refine ⟨.pair rva rvRest, .tupleCons hRelA hRelRest,
              by simp [Fun.Runtime.evalExprFuel, hEvA, hEvRest],
              fun k => .step .pair ((hStA _).trans (.step .retPairLeft
                ((hStRest _).trans (Steps.single .retPairRight))))⟩
    | [] | [_] =>
      unfold eraseTupleElems at hEr; cases hEr
  termination_by (n, 2 * termListSize es + 1)
  decreasing_by
    all_goals
      (try simp only [termListSize])
      right; omega

  private theorem cevalN_eraseArgsByMask {prog : CProgram}
      {rProg : RProgram} (hErase : eraseProgram prog = .ok rProg)
      {paramMasks : Array (List Bool)}
      (hMasks : buildParamMasks prog = .ok paramMasks)
      (bound n : Nat) {mask maskAcc fullMask fwdMask : List Bool}
      {cEnv cAcc : List CVal} {rEnv rAcc : List Value}
      {params : List CParam} {args : List Term} {cArgs : List CVal}
      {rArgs : List RExpr}
      (hEnv : EnvRtRel mask cEnv rEnv)
      (hAcc : EnvRtRel maskAcc cAcc rAcc)
      (hCArgs : CEvalListN prog n cEnv args cArgs)
      (hMask : buildParamMaskAux prog.caps params maskAcc = .ok fullMask)
      (hFwd : fwdMask =
        params.map (fun p => !isErased prog.caps p.mult p.ty))
      (hEr : eraseArgsByMask prog bound paramMasks mask fwdMask args =
        .ok rArgs) :
      ∃ rVals : List Value,
        EnvRtRel fullMask (cArgs.reverse ++ cAcc) (rVals.reverse ++ rAcc) ∧
        ListRel (fun e rv =>
          Fun.Runtime.evalExprFuel n rProg rEnv e = some (.ok rv)) rArgs
            rVals ∧
        ListRel (fun e rv =>
          ∀ k, Steps rProg (.eval rEnv e k) (.ret rv k)) rArgs rVals := by
    match params, args with
    | [], [] =>
      cases hCArgs
      simp only [buildParamMaskAux, Except.ok.injEq] at hMask
      subst hMask; subst hFwd
      simp only [List.map_nil, eraseArgsByMask, Except.ok.injEq] at hEr
      subst hEr
      exact ⟨[], by simpa using hAcc, .nil, .nil⟩
    | p :: ps, a :: as =>
      have _hPos : 0 < termSize a := termSize_pos a
      cases hCArgs with
      | cons hA hRest =>
        unfold buildParamMaskAux at hMask
        obtain ⟨er1, hChk1, hMaskRest⟩ := except_bind_ok hMask
        have hEr1 : er1 = isErased prog.caps p.mult p.ty := by
          cases hTy : p.ty with
          | capRef id =>
            simp only [checkErased, hTy] at hChk1
            cases hCap : prog.caps[id]? <;> simp [hCap] at hChk1
            exact hChk1.symm
          | _ =>
            simp only [checkErased, hTy, Except.ok.injEq] at hChk1
            exact hChk1.symm
        subst hFwd
        cases hErVal : isErased prog.caps p.mult p.ty with
        | true =>
          rw [hErVal] at hEr1; subst hEr1
          simp only [List.map_cons, hErVal, Bool.not_true, eraseArgsByMask,
            Bool.false_eq_true, ↓reduceIte] at hEr
          simp only [Bool.not_true] at hMaskRest
          obtain ⟨rVals, hEnvOut, hEvs, hSts⟩ :=
            cevalN_eraseArgsByMask hErase hMasks bound n hEnv (.skip hAcc)
              hRest hMaskRest rfl hEr
          exact ⟨rVals, by simpa [List.reverse_cons,
            List.append_assoc] using hEnvOut,
            hEvs, hSts⟩
        | false =>
          rw [hErVal] at hEr1; subst hEr1
          simp only [List.map_cons, hErVal, Bool.not_false, eraseArgsByMask,
            ↓reduceIte] at hEr
          simp only [Bool.not_false] at hMaskRest
          obtain ⟨ra, hAEr, hRest1⟩ := except_bind_ok hEr
          obtain ⟨rRest, hRestEr, hOk⟩ := except_bind_ok hRest1
          cases hOk
          obtain ⟨rv, hRel, hEvA, hStA⟩ :=
            cevalN_implies_runtime_eval hErase hMasks bound n hEnv hA hAEr
          obtain ⟨rVals, hEnvOut, hEvs, hSts⟩ :=
            cevalN_eraseArgsByMask hErase hMasks bound n hEnv (.keep hRel hAcc)
              hRest hMaskRest rfl hRestEr
          exact ⟨rv :: rVals,
            by simpa [List.reverse_cons, List.append_assoc] using hEnvOut,
            .cons hEvA hEvs, .cons hStA hSts⟩
    | [], _ :: _ | _ :: _, [] =>
      subst hFwd
      simp [eraseArgsByMask] at hEr
  termination_by (n, 2 * termListSize args + 1)
  decreasing_by
    all_goals
      (try simp only [termListSize])
      right; omega
end

/-- Closed `CEval` on a zero-parameter `main` body implies runtime evaluation
    succeeds without trapping in both `Fun.Runtime.evalFuel` and CEK `Steps`. -/
public theorem ceval_main_trap_freedom {prog : CProgram} {rProg : RProgram}
    {mainDef : CDef} {c : CVal}
    (hErase : eraseProgram prog = .ok rProg)
    (hMainDef : prog.defs[prog.mainId]? = some mainDef)
    (hMainParams : mainDef.params = [])
    (hCEval : CEval prog [] mainDef.body c) :
    (∃ v, Steps rProg (initState rProg (eraseProgram_main_lt hErase))
      (finalState (.ok v))) ∧
      (∃ n v, Fun.Runtime.evalFuel n rProg = some (.ok v)) ∧
      (∀ t : Trap,
        ¬ Steps rProg (initState rProg (eraseProgram_main_lt hErase))
          (finalState (.error t))) := by
  have hMainLt := eraseProgram_main_lt hErase
  obtain ⟨hMainId, paramMasks, hMasks, hSize, hSpec⟩ :=
    eraseProgram_defs_spec hErase
  have hMainDefLt : prog.mainId < prog.defs.size := by omega
  have hSpecMain := hSpec prog.mainId hMainDefLt
  have hDefEq : prog.defs[prog.mainId]'hMainDefLt = mainDef :=
    Option.some.inj (by rw [← Array.getElem?_eq_getElem hMainDefLt, hMainDef])
  rw [hDefEq] at hSpecMain
  cases hRet0 : mainDef.retTy == .space 0 with
  | true =>
    simp only [hRet0, ↓reduceIte] at hSpecMain
    have hEvalOk : Fun.Runtime.evalFuel 0 rProg = some (.ok .unit) := by
      unfold Fun.Runtime.evalFuel
      rw [Array.getElem?_eq_getElem hMainLt]
      have hBodyEq : (rProg.funcs[rProg.mainId]'hMainLt).body = .unit := by
        simp [hMainId, hSpecMain]
      simp [hBodyEq, Fun.Runtime.evalExprFuel]
    have hStepsOk :
        Steps rProg (initState rProg hMainLt) (finalState (.ok .unit)) := by
      have hBodyEq : (rProg.funcs[rProg.mainId]'hMainLt).body = .unit := by
        simp [hMainId, hSpecMain]
      simpa [initState, finalState, hBodyEq] using Steps.single .unit
    refine ⟨⟨.unit, hStepsOk⟩, ⟨0, .unit, hEvalOk⟩, fun t hTrap => ?_⟩
    cases steps_deterministic_final hStepsOk hTrap
  | false =>
    simp only [hRet0, Bool.false_eq_true, ↓reduceIte] at hSpecMain
    obtain ⟨mainMask, rBody, _, hMask, hBodyEr, hFuncEq⟩ := hSpecMain
    rw [hMainParams] at hMask
    simp only [buildParamMask, buildParamMaskAux, Except.ok.injEq] at hMask
    subst hMask
    obtain ⟨n, hCEvalN⟩ := ceval_to_cevalN_aux hCEval
    obtain ⟨rv, _, hEv, hSt⟩ :=
      cevalN_implies_runtime_eval hErase hMasks prog.mainId n .nil hCEvalN
        hBodyEr
    have hEvalOk : Fun.Runtime.evalFuel n rProg = some (.ok rv) := by
      unfold Fun.Runtime.evalFuel
      rw [Array.getElem?_eq_getElem hMainLt]
      have hBodyEq : (rProg.funcs[rProg.mainId]'hMainLt).body = rBody := by
        simp [hMainId, hFuncEq]
      simp only [hBodyEq]
      exact hEv
    have hStepsOk :
        Steps rProg (initState rProg hMainLt) (finalState (.ok rv)) := by
      have hBodyEq : (rProg.funcs[rProg.mainId]'hMainLt).body = rBody := by
        simp [hMainId, hFuncEq]
      simpa [initState, finalState, hBodyEq] using hSt []
    refine ⟨⟨rv, hStepsOk⟩, ⟨n, rv, hEvalOk⟩, fun t hTrap => ?_⟩
    cases steps_deterministic_final hStepsOk hTrap

/-! ## NbE `eval` Agreement with `CEval` -/

mutual
  /-- Determinism of `EvalVal` under a fixed ground level assignment `γ`. -/
  public theorem evalVal_det {prog : CProgram} {γ : Nat → CVal} {v : Val}
      {c1 c2 : CVal} (h1 : EvalVal prog γ v c1) (h2 : EvalVal prog γ v c2) :
      c1 = c2 := by
    cases h1 with
    | space | intTy | unitTy | unitLit | boolTy | boolLit | neverTy | prop
    | propTrue | trueIntro | intLit =>
      cases h2; rfl
    | pi hDom1 hEnv1 =>
      cases h2 with
      | pi hDom2 hEnv2 =>
        rw [evalVal_det hDom1 hDom2, evalValList_det hEnv1 hEnv2]
    | lam hEnv1 =>
      cases h2 with
      | lam hEnv2 => rw [evalValList_det hEnv1 hEnv2]
    | tupleTy hEnv1 =>
      cases h2 with
      | tupleTy hEnv2 => rw [evalValList_det hEnv1 hEnv2]
    | tupleLit hEs1 =>
      cases h2 with
      | tupleLit hEs2 => rw [evalValList_det hEs1 hEs2]
    | refineTy hT1 hEnv1 =>
      cases h2 with
      | refineTy hT2 hEnv2 =>
        rw [evalVal_det hT1 hT2, evalValList_det hEnv1 hEnv2]
    | refineMk hV1 =>
      cases h2 with
      | refineMk hV2 => exact evalVal_det hV1 hV2
    | liftTy hT1 =>
      cases h2 with
      | liftTy hT2 => rw [evalVal_det hT1 hT2]
    | lift hV1 =>
      cases h2 with
      | lift hV2 => rw [evalVal_det hV1 hV2]
    | propAndTrueLeft _ hL1 hEnv1 hR1 =>
      cases h2 with
      | propAndTrueLeft _ _ hEnv2 hR2 =>
        have hEq := evalValList_det hEnv1 hEnv2
        subst hEq
        exact CEval_det hR1 hR2
      | propAndVar1True _ hL2 hNe _ =>
        exact False.elim (hNe (evalVal_det hL1 hL2).symm)
      | propAndVar1 hL2 hNe _ _ =>
        exact False.elim (hNe (evalVal_det hL1 hL2).symm)
      | propAnd hL2 hNe _ _ =>
        exact False.elim (hNe (evalVal_det hL1 hL2).symm)
    | propAndVar1True _ hL1 hNe1 hQ1 =>
      cases h2 with
      | propAndTrueLeft _ hL2 _ _ =>
        exact False.elim (hNe1 (evalVal_det hL1 hL2))
      | propAndVar1True _ hL2 _ _ => exact evalVal_det hL1 hL2
      | propAndVar1 _ _ hQ2 hNeQ =>
        exact False.elim (hNeQ (evalVal_det hQ1 hQ2).symm)
      | propAnd _ _ hNot _ =>
        rcases hNot with hR | hLen
        · exact False.elim (hR rfl)
        · exact False.elim (hLen rfl)
    | propAndVar1 hL1 hNe1 hQ1 hNeQ1 =>
      cases h2 with
      | propAndTrueLeft _ hL2 _ _ =>
        exact False.elim (hNe1 (evalVal_det hL1 hL2))
      | propAndVar1True _ _ _ hQ2 =>
        exact False.elim (hNeQ1 (evalVal_det hQ1 hQ2))
      | propAndVar1 hL2 _ hQ2 _ =>
        rw [evalVal_det hL1 hL2, evalVal_det hQ1 hQ2]
      | propAnd _ _ hNot _ =>
        rcases hNot with hR | hLen
        · exact False.elim (hR rfl)
        · exact False.elim (hLen rfl)
    | propAnd hL1 hNe1 hNot1 hEnv1 =>
      cases h2 with
      | propAndTrueLeft _ hL2 _ _ =>
        exact False.elim (hNe1 (evalVal_det hL1 hL2))
      | propAndVar1True _ _ _ _ =>
        rcases hNot1 with hR | hLen
        · exact False.elim (hR rfl)
        · exact False.elim (hLen rfl)
      | propAndVar1 _ _ _ _ =>
        rcases hNot1 with hR | hLen
        · exact False.elim (hR rfl)
        · exact False.elim (hLen rfl)
      | propAnd hL2 _ _ hEnv2 =>
        rw [evalVal_det hL1 hL2, evalValList_det hEnv1 hEnv2]
    | isTrue hC1 =>
      cases h2 with
      | isTrue hC2 => rw [evalVal_det hC1 hC2]
    | neu hN1 =>
      cases h2 with
      | neu hN2 => exact evalNeu_det hN1 hN2

  /-- Determinism of `EvalNeu` under a fixed ground level assignment `γ`. -/
  public theorem evalNeu_det {prog : CProgram} {γ : Nat → CVal} {n : Neutral}
      {c1 c2 : CVal} (h1 : EvalNeu prog γ n c1) (h2 : EvalNeu prog γ n c2) :
      c1 = c2 := by
    cases h1 with
    | var => cases h2; rfl
    | defRef hDef1 _ hEv1 =>
      cases h2 with
      | defRef hDef2 _ hEv2 =>
        have hd := Option.some.inj (hDef1.symm.trans hDef2)
        subst hd
        exact CEval_det hEv1 hEv2
    | app hFn1 hArg1 hBody1 =>
      cases h2 with
      | app hFn2 hArg2 hBody2 =>
        have hCl := CVal.lam.inj (evalNeu_det hFn1 hFn2)
        have hA := evalVal_det hArg1 hArg2
        subst hCl; subst hA
        exact CEval_det hBody1 hBody2
      | appTrueIntro hFn2 => cases evalNeu_det hFn1 hFn2
    | appTrueIntro hFn1 =>
      cases h2 with
      | app hFn2 _ _ => cases evalNeu_det hFn1 hFn2
      | appTrueIntro _ => rfl
    | primBin _ _ hL1 hR1 =>
      cases h2 with
      | primBin _ _ hL2 hR2 =>
        have hl := CVal.intLit.inj (evalVal_det hL1 hL2)
        have hr := CVal.intLit.inj (evalVal_det hR1 hR2)
        subst hl; subst hr; rfl
    | unitRec _ hB1 =>
      cases h2 with
      | unitRec _ hB2 => exact evalVal_det hB1 hB2
    | boolRecTrue hS1 hEnv1 hT1 =>
      cases h2 with
      | boolRecTrue _ hEnv2 hT2 =>
        have hE := evalValList_det hEnv1 hEnv2
        subst hE
        exact CEval_det hT1 hT2
      | boolRecFalse hS2 _ _ => cases evalNeu_det hS1 hS2
    | boolRecFalse hS1 hEnv1 hE1 =>
      cases h2 with
      | boolRecTrue hS2 _ _ => cases evalNeu_det hS1 hS2
      | boolRecFalse _ hEnv2 hE2 =>
        have hE := evalValList_det hEnv1 hEnv2
        subst hE
        exact CEval_det hE1 hE2
    | tupleProj hT1 _ hG1 =>
      cases h2 with
      | tupleProj hT2 _ hG2 =>
        have hCs := CVal.tupleLit.inj (evalNeu_det hT1 hT2)
        subst hCs
        exact Option.some.inj (hG1.symm.trans hG2)
    | baseOf hT1 hB1 =>
      cases h2 with
      | baseOf hT2 hB2 =>
        have hEq := evalNeu_det hT1 hT2
        subst hEq
        exact Option.some.inj (hB1.symm.trans hB2)
    | predOf hT1 hV1 hP1 =>
      cases h2 with
      | predOf hT2 hV2 hP2 =>
        have hTEq := evalNeu_det hT1 hT2
        have hVEq := evalVal_det hV1 hV2
        subst hTEq; subst hVEq
        exact PredOfCVal_det hP1 hP2
    | unrefine hT1 =>
      cases h2 with
      | unrefine hT2 => exact evalNeu_det hT1 hT2
    | proofOf => cases h2; rfl
    | lower hV1 =>
      cases h2 with
      | lower hV2 => exact CVal.lift.inj (evalNeu_det hV1 hV2)
    | divUnchecked _ _ _ _ hDiv1 hL1 hR1 =>
      cases h2 with
      | divUnchecked _ _ _ _ hDiv2 hL2 hR2 =>
        have hl := CVal.intLit.inj (evalVal_det hL1 hL2)
        have hr := CVal.intLit.inj (evalVal_det hR1 hR2)
        subst hl; subst hr
        have hq := Option.some.inj (hDiv1.symm.trans hDiv2)
        subst hq; rfl

  /-- Determinism of `EvalValList`. -/
  public theorem evalValList_det {prog : CProgram} {γ : Nat → CVal}
      {vs : List Val} {cs1 cs2 : List CVal}
      (h1 : EvalValList prog γ vs cs1) (h2 : EvalValList prog γ vs cs2) :
      cs1 = cs2 := by
    cases h1 with
    | nil => cases h2; rfl
    | cons hV1 hR1 =>
      cases h2 with
      | cons hV2 hR2 => rw [evalVal_det hV1 hV2, evalValList_det hR1 hR2]
end

private def valRefineDepth : Val → Nat
  | .refineMk v _ => valRefineDepth v + 1
  | .refineTy t _ => valRefineDepth t + 1
  | _ => 0

public theorem EvalValList.length_eq {prog : CProgram} {γ : Nat → CVal} :
    ∀ {vs : List Val} {cs : List CVal},
      EvalValList prog γ vs cs → vs.length = cs.length
  | _, _, .nil => rfl
  | _, _, .cons _ hRest => by simp [EvalValList.length_eq hRest]

public theorem evalValList_lookup {prog : CProgram} {γ : Nat → CVal}
    {env : List Val} {cEnv : List CVal} {ix : Nat} {v : Val} {c : CVal}
    (hEnv : EvalValList prog γ env cEnv)
    (hV : env[ix]? = some v)
    (hC : cEnv[ix]? = some c) :
    EvalVal prog γ v c := by
  cases hEnv with
  | nil => simp at hV
  | cons hv hRest =>
    cases ix with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hV hC
      subst hV; subst hC
      exact hv
    | succ ix' =>
      simp only [List.getElem?_cons_succ] at hV hC
      exact evalValList_lookup hRest hV hC

public theorem tupleProjVal_sound_cval {prog : CProgram} {γ : Nat → CVal}
    {ix arity : Nat} :
    ∀ {tv v : Val} {cs : List CVal} {c : CVal},
      tupleProjVal ix arity tv = .ok v →
      EvalVal prog γ tv (.tupleLit cs) →
      cs.length = arity →
      cs[ix]? = some c →
      EvalVal prog γ v c
  | .refineMk t' _, v, cs, c, hProj, hEv, hLen, hGet => by
    cases hEv with
    | refineMk hT =>
      simp only [tupleProjVal] at hProj
      exact tupleProjVal_sound_cval hProj hT hLen hGet
  | .tupleLit es, v, cs, c, hProj, hEv, hLen, hGet => by
    cases hEv with
    | tupleLit hEs =>
      unfold tupleProjVal at hProj
      have hLenEq : es.length = cs.length := hEs.length_eq
      have hNe : (es.length != arity) = false := by
        simp [bne, BEq.beq, hLenEq, hLen]
      simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hProj
      cases hV : es[ix]? with
      | none => simp [hV] at hProj
      | some e =>
        simp only [hV, Except.ok.injEq] at hProj
        subst hProj
        exact evalVal_unrefineVal (evalValList_lookup hEs hV hGet)
  | .neu n, v, cs, c, hProj, hEv, hLen, hGet => by
    unfold tupleProjVal at hProj
    have hIxLt : ix < arity := by
      rw [← hLen]
      exact (List.getElem?_eq_some_iff.mp hGet).1
    simp only [hIxLt, ↓reduceIte, Except.ok.injEq] at hProj
    subst hProj
    cases hEv with
    | neu hN => exact .neu (.tupleProj hN hLen hGet)
  | .space _, _, _, _, hProj, _, _, _
  | .cap, _, _, _, hProj, _, _, _
  | .intTy _, _, _, _, hProj, _, _, _
  | .unitTy, _, _, _, hProj, _, _, _
  | .unitLit, _, _, _, hProj, _, _, _
  | .boolTy, _, _, _, hProj, _, _, _
  | .boolLit _, _, _, _, hProj, _, _, _
  | .neverTy, _, _, _, hProj, _, _, _
  | .capRef _, _, _, _, hProj, _, _, _
  | .pi _ _ _ _, _, _, _, hProj, _, _, _
  | .lam _, _, _, _, hProj, _, _, _
  | .intLit _, _, _, _, hProj, _, _, _
  | .tupleTy _ _ _, _, _, _, hProj, _, _, _
  | .refineTy _ _, _, _, _, hProj, _, _, _
  | .liftTy _ _, _, _, _, hProj, _, _, _
  | .lift _, _, _, _, hProj, _, _, _
  | .prop, _, _, _, hProj, _, _, _
  | .propTrue, _, _, _, hProj, _, _, _
  | .propAnd _ _, _, _, _, hProj, _, _, _
  | .isTrue _, _, _, _, hProj, _, _, _
  | .trueIntro, _, _, _, hProj, _, _, _ => by
    simp [tupleProjVal] at hProj
termination_by tv _ _ _ _ _ _ _ => valRefineDepth tv
decreasing_by simp [valRefineDepth]

public theorem baseOfVal_sound_cval {prog : CProgram} {γ : Nat → CVal} :
    ∀ {tv v : Val} {tc bc : CVal},
      baseOfVal tv = .ok v →
      EvalVal prog γ tv tc →
      baseOfCVal tc = some bc →
      EvalVal prog γ v bc
  | .refineTy t' _, _, _, _, hBase, hEv, hCBase => by
    cases hEv with
    | refineTy hT _ =>
      simp only [baseOfVal] at hBase
      simp only [baseOfCVal] at hCBase
      exact baseOfVal_sound_cval hBase hT hCBase
  | .intTy _, _, _, _, hBase, hEv, hCBase => by
    cases hEv
    simp only [baseOfVal, Except.ok.injEq] at hBase
    simp only [baseOfCVal, Option.some.injEq] at hCBase
    subst hBase; subst hCBase; exact .intTy _
  | .boolTy, _, _, _, hBase, hEv, hCBase => by
    cases hEv
    simp only [baseOfVal, Except.ok.injEq] at hBase
    simp only [baseOfCVal, Option.some.injEq] at hCBase
    subst hBase; subst hCBase; exact .boolTy
  | .unitTy, _, _, _, hBase, hEv, hCBase => by
    cases hEv
    simp only [baseOfVal, Except.ok.injEq] at hBase
    simp only [baseOfCVal, Option.some.injEq] at hCBase
    subst hBase; subst hCBase; exact .unitTy
  | .neverTy, _, _, _, hBase, hEv, hCBase => by
    cases hEv
    simp only [baseOfVal, Except.ok.injEq] at hBase
    simp only [baseOfCVal, Option.some.injEq] at hCBase
    subst hBase; subst hCBase; exact .neverTy
  | .pi _ _ _ _, _, _, _, hBase, hEv, hCBase => by
    cases hEv with
    | pi hDom hEnv =>
      simp only [baseOfVal, Except.ok.injEq] at hBase
      simp only [baseOfCVal, Option.some.injEq] at hCBase
      subst hBase; subst hCBase
      exact .pi hDom hEnv
  | .liftTy _ _, _, _, _, hBase, hEv, hCBase => by
    cases hEv with
    | liftTy hTy =>
      simp only [baseOfVal, Except.ok.injEq] at hBase
      simp only [baseOfCVal, Option.some.injEq] at hCBase
      subst hBase; subst hCBase
      exact .liftTy hTy
  | .tupleTy _ _ _, _, _, _, hBase, hEv, hCBase => by
    cases hEv with
    | tupleTy hEnv =>
      simp only [baseOfVal, Except.ok.injEq] at hBase
      simp only [baseOfCVal, Option.some.injEq] at hCBase
      subst hBase; subst hCBase
      exact .tupleTy hEnv
  | .neu n, _, _, _, hBase, hEv, hCBase => by
    cases hEv with
    | neu hN =>
      cases n with
      | baseOf n0 =>
        simp only [baseOfVal, Except.ok.injEq] at hBase
        subst hBase
        cases hN with
        | baseOf hN0 hB0 =>
          have hEq := (baseOfCVal_idem hB0).symm.trans hCBase
          cases hEq
          exact .neu (.baseOf hN0 hB0)
      | _ =>
        simp only [baseOfVal, Except.ok.injEq] at hBase
        subst hBase
        exact .neu (.baseOf hN hCBase)
  | .capRef _, _, _, _, _, hEv, _ => by cases hEv
  | .space _, _, _, _, hBase, _, _
  | .cap, _, _, _, hBase, _, _
  | .unitLit, _, _, _, hBase, _, _
  | .boolLit _, _, _, _, hBase, _, _
  | .lam _, _, _, _, hBase, _, _
  | .intLit _, _, _, _, hBase, _, _
  | .tupleLit _, _, _, _, hBase, _, _
  | .refineMk _ _, _, _, _, hBase, _, _
  | .lift _, _, _, _, hBase, _, _
  | .prop, _, _, _, hBase, _, _
  | .propTrue, _, _, _, hBase, _, _
  | .propAnd _ _, _, _, _, hBase, _, _
  | .isTrue _, _, _, _, hBase, _, _
  | .trueIntro, _, _, _, hBase, _, _ => by
    simp [baseOfVal] at hBase
termination_by tv _ _ _ _ _ _ => valRefineDepth tv
decreasing_by simp [valRefineDepth]

public theorem proofOfVal_sound_cval {prog : CProgram} {γ : Nat → CVal}
    {tv : Val} :
    EvalVal prog γ (proofOfVal tv) .trueIntro := by
  cases tv with
  | neu n => exact .neu (.proofOf n)
  | _ => exact .trueIntro

private theorem mkPropAndCVal_propTrue_right (cp : CVal) :
    mkPropAndCVal cp .propTrue = cp := by
  cases cp <;> rfl

public theorem mkPropAndVal_sound_cval {prog : CProgram} {γ : Nat → CVal}
    {p q : Val} {cp cq : CVal}
    (hp : EvalVal prog γ p cp) (hq : EvalVal prog γ q cq)
    (hPC : IsPropCVal cp) (hQC : IsPropCVal cq) :
    EvalVal prog γ (mkPropAndVal p q) (mkPropAndCVal cp cq) := by
  cases p with
  | propTrue =>
    cases hp
    simp only [mkPropAndVal, mkPropAndCVal]
    exact hq
  | _ =>
    cases q with
    | propTrue =>
      cases hq
      simp only [mkPropAndVal]
      rw [mkPropAndCVal_propTrue_right]
      exact hp
    | _ =>
      simp only [mkPropAndVal]
      by_cases hCp : cp = .propTrue
      · subst hCp
        simp only [mkPropAndCVal]
        exact .propAndTrueLeft hQC hp (.cons hq .nil) (.var rfl)
      · by_cases hCq : cq = .propTrue
        · subst hCq
          rw [mkPropAndCVal_propTrue_right]
          exact .propAndVar1True hPC hp hCp hq
        · have hNotTrue : mkPropAndCVal cp cq =
              .propAnd cp { env := [cq], body := .var 1 } := by
            unfold mkPropAndCVal
            split
            · exact False.elim (hCp rfl)
            · exact False.elim (hCq rfl)
            · rfl
          rw [hNotTrue]
          exact .propAndVar1 hp hCp hq hCq

mutual
  public theorem predOfTupleCVal_isProp {prog : CProgram} {env : List CVal}
      {fs : List Term} {ix arity : Nat} {v c : CVal}
      (h : PredOfTupleCVal prog env fs ix arity v c) : IsPropCVal c :=
    match h with
    | .nil _ _ _ _ => .propTrue
    | .cons _ _ _ hPH hPT =>
      mkPropAndCVal_isProp (predOfCVal_isProp hPH) (predOfTupleCVal_isProp hPT)
  termination_by structural h

  public theorem predOfCVal_isProp {prog : CProgram} {ty v c : CVal}
      (h : PredOfCVal prog ty v c) : IsPropCVal c :=
    match h with
    | .intTy _ _ => .propTrue
    | .boolTy _ => .propTrue
    | .unitTy _ => .propTrue
    | .neverTy _ => .propTrue
    | .pi _ _ _ _ => .propTrue
    | .liftTy _ _ _ => .propTrue
    | .tupleBase _ _ _ => .propTrue
    | .tupleFull hT => predOfTupleCVal_isProp hT
    | .refineTrue hP _ _ => hP
    | .refineAnd _ _ => .propAnd _ _
  termination_by structural h
end

public theorem predOfCVal_baseOf {prog : CProgram} :
    ∀ {tc bc cv c : CVal},
      baseOfCVal tc = some bc →
      PredOfCVal prog bc cv c →
      c = .propTrue
  | .refineTy _ _, _, _, _, hB, hP => by
    simp only [baseOfCVal] at hB
    exact predOfCVal_baseOf hB hP
  | .intTy _, _, _, _, hB, hP => by
    simp only [baseOfCVal, Option.some.injEq] at hB; subst hB; cases hP; rfl
  | .boolTy, _, _, _, hB, hP => by
    simp only [baseOfCVal, Option.some.injEq] at hB; subst hB; cases hP; rfl
  | .unitTy, _, _, _, hB, hP => by
    simp only [baseOfCVal, Option.some.injEq] at hB; subst hB; cases hP; rfl
  | .neverTy, _, _, _, hB, hP => by
    simp only [baseOfCVal, Option.some.injEq] at hB; subst hB; cases hP; rfl
  | .pi _ _ _, _, _, _, hB, hP => by
    simp only [baseOfCVal, Option.some.injEq] at hB; subst hB; cases hP; rfl
  | .liftTy _ _, _, _, _, hB, hP => by
    simp only [baseOfCVal, Option.some.injEq] at hB; subst hB; cases hP; rfl
  | .tupleTy _ _ _, _, _, _, hB, hP => by
    simp only [baseOfCVal, Option.some.injEq] at hB; subst hB; cases hP; rfl
  | .space _, _, _, _, hB, _
  | .unit, _, _, _, hB, _
  | .bool _, _, _, _, hB, _
  | .lam _, _, _, _, hB, _
  | .intLit _, _, _, _, hB, _
  | .tupleLit _, _, _, _, hB, _
  | .lift _, _, _, _, hB, _
  | .prop, _, _, _, hB, _
  | .propTrue, _, _, _, hB, _
  | .propAnd _ _, _, _, _, hB, _
  | .isTrue _, _, _, _, hB, _
  | .trueIntro, _, _, _, hB, _ => by
    simp [baseOfCVal] at hB
termination_by tc _ _ _ _ _ => cvalRefineDepth tc
decreasing_by simp [cvalRefineDepth]

public theorem lowerVal_sound_cval {prog : CProgram} {γ : Nat → CVal}
    {vv v : Val} {c : CVal}
    (hLow : lowerVal vv = .ok v)
    (hEv : EvalVal prog γ vv (.lift c)) :
    EvalVal prog γ v c := by
  rcases evalVal_lift_of_unrefineForConv hEv with
    ⟨iv, hLift, hIn⟩ | ⟨n, hNeu, hN⟩
  · unfold lowerVal at hLow
    rw [hLift] at hLow
    simp only [Except.ok.injEq] at hLow
    subst hLow
    exact hIn
  · unfold lowerVal at hLow
    rw [hNeu] at hLow
    simp only [Except.ok.injEq] at hLow
    subst hLow
    exact .neu (.lower hN)

private theorem cevalList_length {prog : CProgram} :
    ∀ {env : List CVal} {es : List Term} {cs : List CVal},
      CEvalList prog env es cs → cs.length = es.length
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ hRest => by simp [cevalList_length hRest]

private theorem applyArgVals_wrapLams_sound_cval {fuel : Nat}
    {prog : CProgram} {γ : Nat → CVal} :
    ∀ {n : Neutral} {remArgs : List Val} {remCArgs accCEnv : List CVal}
      {body : Term} {vOut : Val} {cOut cFn : CVal},
      (match remCArgs with
        | [] => cFn = cOut
        | _ :: rest => cFn = .lam ⟨accCEnv, wrapLams rest.length body⟩) →
      EvalNeu prog γ n cFn →
      EvalValList prog γ remArgs remCArgs →
      CEval prog (remCArgs.reverse ++ accCEnv) body cOut →
      applyArgVals fuel prog (.neu n) remArgs = .ok vOut →
      EvalVal prog γ vOut cOut
  | n, [], _, accCEnv, body, vOut, cOut, cFn, hCFn, hNeu, .nil, hBody,
      hApp => by
    simp only at hCFn
    subst hCFn
    unfold applyArgVals at hApp
    simp only [Except.ok.injEq] at hApp
    subst hApp
    exact .neu hNeu
  | n, a :: as, remCArgs, accCEnv, body, vOut, cOut, cFn, hCFn, hNeu, hArgs,
      hBody, hApp => by
    cases hArgs with
    | @cons _ _ ca cas ha hRest =>
      simp only at hCFn
      subst hCFn
      unfold applyArgVals at hApp
      have hStep :
          applyVal fuel prog (.neu n) a =
            .ok (.neu (.app (stripUnrefineNeu n) a)) := by
        unfold applyVal
        simp [unrefineForConv]
      rw [hStep] at hApp
      change applyArgVals fuel prog
        (.neu (.app (stripUnrefineNeu n) a)) as = .ok vOut at hApp
      have hNeu' :
          EvalNeu prog γ (stripUnrefineNeu n)
            (.lam ⟨accCEnv, wrapLams cas.length body⟩) :=
        evalNeu_stripUnrefineNeu hNeu
      have hBody' :
          CEval prog (cas.reverse ++ (ca :: accCEnv)) body cOut := by
        simpa [List.reverse_cons, List.append_assoc] using hBody
      cases cas with
      | nil =>
        simp only [List.reverse_nil, List.nil_append] at hBody' ⊢
        have hAppNeu : EvalNeu prog γ (.app (stripUnrefineNeu n) a) cOut :=
          .app hNeu' ha hBody'
        exact applyArgVals_wrapLams_sound_cval rfl hAppNeu hRest hBody' hApp
      | cons cb cas' =>
        have hLam :
            CEval prog (ca :: accCEnv)
              (wrapLams ((cb :: cas').length) body)
              (.lam ⟨ca :: accCEnv, wrapLams cas'.length body⟩) := by
          simpa [wrapLams] using
            CEval.lam (prog := prog) (ca :: accCEnv)
              (wrapLams cas'.length body)
        have hAppNeu :
            EvalNeu prog γ (.app (stripUnrefineNeu n) a)
              (.lam ⟨ca :: accCEnv, wrapLams cas'.length body⟩) :=
          .app hNeu' ha hLam
        exact applyArgVals_wrapLams_sound_cval rfl hAppNeu hRest hBody' hApp

private theorem applyArgVals_recCall_sound_cval {fuel : Nat}
    {prog : CProgram} {γ : Nat → CVal} {defId : Nat}
    {d : CDef} {args : List Term} {argVals : List Val}
    {cEnv cArgs : List CVal} {vOut : Val} {cOut : CVal}
    (hDef : prog.defs[defId]? = some d)
    (hPure : d.piKind = .pure)
    (hLen : args.length = d.params.length)
    (hCArgs : CEvalList prog cEnv args cArgs)
    (hArgVals : EvalValList prog γ argVals cArgs)
    (hBody : CEval prog cArgs.reverse d.body cOut)
    (hApp :
      applyArgVals fuel prog (.neu (.defRef defId)) argVals = .ok vOut) :
    EvalVal prog γ vOut cOut := by
  have hLenC : cArgs.length = d.params.length :=
    (cevalList_length hCArgs).trans hLen
  have hBody' : CEval prog (cArgs.reverse ++ []) d.body cOut := by
    simpa using hBody
  cases hCA : cArgs with
  | nil =>
    rw [hCA] at hLenC hBody hBody' hArgVals
    simp only [List.length_nil] at hLenC
    have hWrap : CEval prog [] (wrapLams d.params.length d.body) cOut := by
      rw [← hLenC]
      simpa [wrapLams] using hBody
    have hNeu : EvalNeu prog γ (.defRef defId) cOut :=
      .defRef hDef hPure hWrap
    exact applyArgVals_wrapLams_sound_cval
      (remCArgs := []) (accCEnv := []) rfl hNeu hArgVals hBody' hApp
  | cons ca cas =>
    rw [hCA] at hLenC hBody' hArgVals
    have hWrap :
        CEval prog [] (wrapLams d.params.length d.body)
          (.lam ⟨[], wrapLams cas.length d.body⟩) := by
      rw [← hLenC]
      simpa [wrapLams] using
        CEval.lam (prog := prog) ([] : List CVal) (wrapLams cas.length d.body)
    have hNeu :
        EvalNeu prog γ (.defRef defId)
          (.lam ⟨[], wrapLams cas.length d.body⟩) :=
      .defRef hDef hPure hWrap
    exact applyArgVals_wrapLams_sound_cval
      (remCArgs := ca :: cas) (accCEnv := []) rfl hNeu hArgVals hBody' hApp

set_option maxHeartbeats 400000 in
mutual
  /-- NbE `eval` agrees with closed big-step `CEval` under `EvalVal`. -/
  public theorem eval_sound_cval {fuel : Nat} {prog : CProgram}
      {γ : Nat → CVal} {env : List Val} {cEnv : List CVal}
      {t : Term} {v : Val} {c : CVal}
      (hEval : Fun.Core.eval fuel prog env t = .ok v)
      (hEnv : EvalValList prog γ env cEnv)
      (hCEval : CEval prog cEnv t c) :
      EvalVal prog γ v c := by
    cases fuel with
    | zero => simp [Fun.Core.eval] at hEval
    | succ fuel' =>
      cases hCEval with
      | @space _ lvl =>
        simp only [Fun.Core.eval, Except.ok.injEq] at hEval
        subst hEval; exact .space lvl
      | @intTy _ ty =>
        simp only [Fun.Core.eval, Except.ok.injEq] at hEval
        subst hEval; exact .intTy ty
      | unitTy =>
        simp only [Fun.Core.eval, Except.ok.injEq] at hEval
        subst hEval; exact .unitTy
      | unitLit =>
        simp only [Fun.Core.eval, Except.ok.injEq] at hEval
        subst hEval; exact .unitLit
      | boolTy =>
        simp only [Fun.Core.eval, Except.ok.injEq] at hEval
        subst hEval; exact .boolTy
      | @boolLit _ b =>
        simp only [Fun.Core.eval, Except.ok.injEq] at hEval
        subst hEval; exact .boolLit b
      | neverTy =>
        simp only [Fun.Core.eval, Except.ok.injEq] at hEval
        subst hEval; exact .neverTy
      | prop =>
        simp only [Fun.Core.eval, Except.ok.injEq] at hEval
        subst hEval; exact .prop
      | propTrue =>
        simp only [Fun.Core.eval, Except.ok.injEq] at hEval
        subst hEval; exact .propTrue
      | trueIntro =>
        simp only [Fun.Core.eval, Except.ok.injEq] at hEval
        subst hEval; exact .trueIntro
      | @intLit _ v =>
        simp only [Fun.Core.eval, Except.ok.injEq] at hEval
        subst hEval; exact .intLit v
      | @var _ ix _ hGet =>
        unfold Fun.Core.eval at hEval
        cases hV : env[ix]? with
        | none => simp [hV] at hEval
        | some v' =>
          simp only [hV, Except.ok.injEq] at hEval
          subst hEval
          exact evalValList_lookup hEnv hV hGet
      | defRef hDef hPure hBody =>
        unfold Fun.Core.eval at hEval
        simp only [hDef] at hEval
        split at hEval
        · exact eval_sound_cval hEval .nil hBody
        · cases hEval
          exact .neu (.defRef hDef hPure hBody)
      | pi hDom =>
        unfold Fun.Core.eval at hEval
        obtain ⟨domV, hDomEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        exact .pi (eval_sound_cval hDomEv hEnv hDom) hEnv
      | lam =>
        simp only [Fun.Core.eval, Except.ok.injEq] at hEval
        subst hEval
        exact .lam hEnv
      | app hFn hArg hBody =>
        unfold Fun.Core.eval at hEval
        obtain ⟨fnV, hFnEv, h1⟩ := except_bind_ok hEval
        obtain ⟨argV, hArgEv, hApp⟩ := except_bind_ok h1
        exact applyVal_sound_cval hApp
          (eval_sound_cval hFnEv hEnv hFn)
          (eval_sound_cval hArgEv hEnv hArg) hBody
      | appTrueIntro hFn =>
        unfold Fun.Core.eval at hEval
        obtain ⟨fnV, hFnEv, h1⟩ := except_bind_ok hEval
        obtain ⟨argV, _, hApp⟩ := except_bind_ok h1
        rcases evalVal_trueIntro_of_unrefineForConv
            (eval_sound_cval hFnEv hEnv hFn) with hTI | ⟨n, hNeu, hN⟩
        · unfold applyVal at hApp
          rw [hTI] at hApp
          simp at hApp
        · unfold applyVal at hApp
          rw [hNeu] at hApp
          simp only [Except.ok.injEq] at hApp
          subst hApp
          exact .neu (.appTrueIntro hN)
      | letIn hVal hBody =>
        unfold Fun.Core.eval at hEval
        obtain ⟨valV, hValEv, hBodyEv⟩ := except_bind_ok hEval
        exact eval_sound_cval hBodyEv
          (.cons (eval_sound_cval hValEv hEnv hVal) hEnv) hBody
      | @primBin _ op ty l r lv rv hlTy hrTy hL hR =>
        unfold Fun.Core.eval at hEval
        obtain ⟨lV, hLEv, h1⟩ := except_bind_ok hEval
        obtain ⟨rV, hREv, h2⟩ := except_bind_ok h1
        cases h2
        rcases evalVal_intLit_of_unrefineForConv
            (eval_sound_cval hLEv hEnv hL) with hLI | ⟨ln, hLN, hLNp⟩ <;>
          rcases evalVal_intLit_of_unrefineForConv
            (eval_sound_cval hREv hEnv hR) with hRI | ⟨rn, hRN, hRNp⟩
        · unfold evalPrimBin
          dsimp only
          rw [hLI, hRI]
          have hTy : lv.ty = rv.ty := hlTy.trans hrTy.symm
          have hCond : (lv.ty == ty && rv.ty == ty) = true := by
            simp [hlTy, hrTy]
          simp only [hCond, ↓reduceIte]
          cases op with
          | wrappingAdd =>
            rw [IntVal.wrappingAdd?_eq_some hTy]
            simp only [evalPureCVal, IntVal.wrappingAdd?_eq_some hTy]
            exact .intLit _
          | wrappingSub =>
            rw [IntVal.wrappingSub?_eq_some hTy]
            simp only [evalPureCVal, IntVal.wrappingSub?_eq_some hTy]
            exact .intLit _
          | wrappingMul =>
            rw [IntVal.wrappingMul?_eq_some hTy]
            simp only [evalPureCVal, IntVal.wrappingMul?_eq_some hTy]
            exact .intLit _
          | eq =>
            rw [IntVal.eq?_eq_some hTy]
            simp only [evalPureCVal, IntVal.eq?_eq_some hTy]
            exact .boolLit _
          | ne =>
            rw [IntVal.ne?_eq_some hTy]
            simp only [evalPureCVal, IntVal.ne?_eq_some hTy]
            exact .boolLit _
          | lt =>
            rw [IntVal.lt?_eq_some hTy]
            simp only [evalPureCVal, IntVal.lt?_eq_some hTy]
            exact .boolLit _
          | le =>
            rw [IntVal.le?_eq_some hTy]
            simp only [evalPureCVal, IntVal.le?_eq_some hTy]
            exact .boolLit _
        · unfold evalPrimBin
          dsimp only
          rw [hLI, hRN]
          exact .neu (.primBin hlTy hrTy (.intLit _) (.neu hRNp))
        · unfold evalPrimBin
          dsimp only
          rw [hLN, hRI]
          exact .neu (.primBin hlTy hrTy (.neu hLNp) (.intLit _))
        · unfold evalPrimBin
          dsimp only
          rw [hLN, hRN]
          exact .neu (.primBin hlTy hrTy (.neu hLNp) (.neu hRNp))
      | @divUnchecked _ op ty l r nz noOv a b q ha hb hNz hNoOv hDiv hL hR =>
        unfold Fun.Core.eval at hEval
        obtain ⟨lV, hLEv, h1⟩ := except_bind_ok hEval
        obtain ⟨rV, hREv, h2⟩ := except_bind_ok h1
        obtain ⟨nzV, _, h3⟩ := except_bind_ok h2
        obtain ⟨novV, _, h4⟩ := except_bind_ok h3
        rcases evalVal_intLit_of_unrefineForConv
            (eval_sound_cval hLEv hEnv hL) with hLI | ⟨ln, hLN, hLNp⟩ <;>
          rcases evalVal_intLit_of_unrefineForConv
            (eval_sound_cval hREv hEnv hR) with hRI | ⟨rn, hRN, hRNp⟩
        · rw [hLI, hRI] at h4
          have hCond : (a.ty == ty && b.ty == ty && !b.isZero &&
              !IntVal.isDivOverflow a b) = true := by
            simp [ha, hb, hNz, hNoOv]
          cases op <;> (
            simp only [evalCoreDivOp] at hDiv
            simp only [hCond, ↓reduceIte, hDiv, Except.ok.injEq] at h4
            subst h4
            exact .intLit q)
        · rw [hLI, hRN] at h4
          cases h4
          exact .neu (.divUnchecked ha hb hNz hNoOv hDiv (.intLit _)
            (.neu hRNp))
        · rw [hLN, hRI] at h4
          cases h4
          exact .neu (.divUnchecked ha hb hNz hNoOv hDiv (.neu hLNp)
            (.intLit _))
        · rw [hLN, hRN] at h4
          cases h4
          exact .neu (.divUnchecked ha hb hNz hNoOv hDiv
            (.neu hLNp) (.neu hRNp))
      | unitRec hS hB =>
        unfold Fun.Core.eval at hEval
        obtain ⟨sV, hSEv, h1⟩ := except_bind_ok hEval
        obtain ⟨bV, hBEv, h2⟩ := except_bind_ok h1
        have hEB := eval_sound_cval hBEv hEnv hB
        rcases evalVal_unitLit_of_unrefineForConv
            (eval_sound_cval hSEv hEnv hS) with hSU | ⟨n, hSN, hNp⟩
        · rw [hSU] at h2
          simp only [Except.ok.injEq] at h2; subst h2; exact hEB
        · rw [hSN] at h2
          simp only [Except.ok.injEq] at h2; subst h2
          exact .neu (.unitRec hNp hEB)
      | @boolRecTrue _ m s tBr eBr _ hS hT =>
        unfold Fun.Core.eval at hEval
        obtain ⟨sV, hSEv, h1⟩ := except_bind_ok hEval
        dsimp only at h1
        rcases evalVal_boolLit_of_unrefineForConv
            (eval_sound_cval hSEv hEnv hS) with hSB | ⟨n, hSN, hNp⟩
        · rw [hSB] at h1
          exact eval_sound_cval h1 (.cons .trueIntro hEnv) hT
        · rw [hSN] at h1
          dsimp only at h1
          split at h1
          · cases h1
            cases hT
            simpa using evalNeu_boolNotVal hNp
          · cases h1
            exact .neu (.boolRecTrue hNp hEnv hT)
      | @boolRecFalse _ m s tBr eBr _ hS hE =>
        unfold Fun.Core.eval at hEval
        obtain ⟨sV, hSEv, h1⟩ := except_bind_ok hEval
        dsimp only at h1
        rcases evalVal_boolLit_of_unrefineForConv
            (eval_sound_cval hSEv hEnv hS) with hSB | ⟨n, hSN, hNp⟩
        · rw [hSB] at h1
          exact eval_sound_cval h1 (.cons .trueIntro hEnv) hE
        · rw [hSN] at h1
          dsimp only at h1
          split at h1
          · cases h1
            cases hE
            simpa using evalNeu_boolNotVal hNp
          · cases h1
            exact .neu (.boolRecFalse hNp hEnv hE)
      | ann hIn =>
        unfold Fun.Core.eval at hEval
        exact eval_sound_cval hEval hEnv hIn
      | tupleTy =>
        simp only [Fun.Core.eval, Except.ok.injEq] at hEval
        subst hEval
        exact .tupleTy hEnv
      | tupleLit hEs =>
        unfold Fun.Core.eval at hEval
        obtain ⟨vs, hVs, hOk⟩ := except_bind_ok hEval
        cases hOk
        exact .tupleLit (evalList_sound_cval hVs hEnv hEs)
      | tupleProj hT hLen hGet =>
        unfold Fun.Core.eval at hEval
        obtain ⟨tV, hTEv, hProj⟩ := except_bind_ok hEval
        exact tupleProjVal_sound_cval hProj (eval_sound_cval hTEv hEnv hT)
          hLen hGet
      | refineTy hTy =>
        unfold Fun.Core.eval at hEval
        obtain ⟨tV, hTEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        exact .refineTy (eval_sound_cval hTEv hEnv hTy) hEnv
      | baseOf hTy hBase =>
        unfold Fun.Core.eval at hEval
        obtain ⟨tV, hTEv, hBVal⟩ := except_bind_ok hEval
        exact baseOfVal_sound_cval hBVal (eval_sound_cval hTEv hEnv hTy) hBase
      | refineMk hV =>
        unfold Fun.Core.eval at hEval
        obtain ⟨vV, hVEv, h1⟩ := except_bind_ok hEval
        obtain ⟨pV, _, hOk⟩ := except_bind_ok h1
        cases hOk
        exact .refineMk (eval_sound_cval hVEv hEnv hV)
      | unrefine hT =>
        unfold Fun.Core.eval at hEval
        obtain ⟨tV, hTEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        exact evalVal_unrefineVal (eval_sound_cval hTEv hEnv hT)
      | proofOf _ =>
        unfold Fun.Core.eval at hEval
        obtain ⟨_, _, hOk⟩ := except_bind_ok hEval
        cases hOk
        exact proofOfVal_sound_cval
      | liftTy hTy =>
        unfold Fun.Core.eval at hEval
        obtain ⟨tV, hTEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        exact .liftTy (eval_sound_cval hTEv hEnv hTy)
      | lift hV =>
        unfold Fun.Core.eval at hEval
        obtain ⟨vV, hVEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        exact .lift (eval_sound_cval hVEv hEnv hV)
      | lower hV =>
        unfold Fun.Core.eval at hEval
        obtain ⟨vV, hVEv, hLow⟩ := except_bind_ok hEval
        exact lowerVal_sound_cval hLow (eval_sound_cval hVEv hEnv hV)
      | propAndTrueLeft hP hL hR =>
        unfold Fun.Core.eval at hEval
        obtain ⟨lV, hLEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        exact .propAndTrueLeft hP (eval_sound_cval hLEv hEnv hL) hEnv hR
      | propAndTrueRight hP hL hNe =>
        unfold Fun.Core.eval at hEval
        obtain ⟨lV, hLEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        cases hEnv with
        | cons hQ hNil =>
          cases hNil
          exact .propAndVar1True hP (eval_sound_cval hLEv (.cons hQ .nil) hL)
            hNe hQ
      | @propAnd _ l r cl hL hNe hNot =>
        unfold Fun.Core.eval at hEval
        obtain ⟨lV, hLEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        have hEL := eval_sound_cval hLEv hEnv hL
        by_cases hCase : (∃ q, env = [q]) ∧ r = .var 1
        · obtain ⟨⟨q, hEnvEq⟩, hREq⟩ := hCase
          subst hEnvEq; subst hREq
          cases hEnv with
          | cons hQ hNil =>
            cases hNil
            rename_i cq
            have hCqNe : cq ≠ CVal.propTrue := by
              intro hEq
              subst hEq
              rcases hNot with hR | hE
              · exact hR rfl
              · exact hE rfl
            exact .propAndVar1 hEL hNe hQ hCqNe
        · have hOr : r ≠ .var 1 ∨ env.length ≠ 1 := by
            by_cases hR : r = .var 1
            · right
              intro hLen
              apply hCase
              constructor
              · cases env with
                | nil => simp at hLen
                | cons q rest =>
                  cases rest with
                  | nil => exact ⟨q, rfl⟩
                  | cons _ _ => simp at hLen
              · exact hR
            · exact Or.inl hR
          exact .propAnd hEL hNe hOr hEnv
      | predOf hT hV hP =>
        unfold Fun.Core.eval at hEval
        obtain ⟨tV, hTEv, h1⟩ := except_bind_ok hEval
        obtain ⟨vV, hVEv, hPred⟩ := except_bind_ok h1
        exact predOfVal_sound_cval hPred (eval_sound_cval hTEv hEnv hT)
          (eval_sound_cval hVEv hEnv hV) hP
      | propAndIntro =>
        simp only [Fun.Core.eval, Except.ok.injEq] at hEval
        subst hEval
        exact .trueIntro
      | propWeaken | liaProof | intEqSubst =>
        simp only [Fun.Core.eval, Except.ok.injEq] at hEval
        subst hEval
        exact .trueIntro
      | isTrue hC =>
        unfold Fun.Core.eval at hEval
        obtain ⟨cV, hCEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        exact .isTrue (eval_sound_cval hCEv hEnv hC)
      | recCall hDef hPure hLen hCArgs hBody =>
        unfold Fun.Core.eval at hEval
        obtain ⟨argVals, hArgsEv, hApp⟩ := except_bind_ok hEval
        have hArgVals := evalList_sound_cval hArgsEv hEnv hCArgs
        exact applyArgVals_recCall_sound_cval
          hDef hPure hLen hCArgs hArgVals hBody hApp
  termination_by (fuel, (0 : Nat))

  public theorem evalList_sound_cval {fuel : Nat} {prog : CProgram}
      {γ : Nat → CVal} {env : List Val} {cEnv : List CVal}
      {es : List Term} {vs : List Val} {cs : List CVal}
      (hEval : evalList fuel prog env es = .ok vs)
      (hEnv : EvalValList prog γ env cEnv)
      (hCEs : CEvalList prog cEnv es cs) :
      EvalValList prog γ vs cs := by
    cases hCEs with
    | nil =>
      simp only [evalList, Except.ok.injEq] at hEval
      subst hEval
      exact .nil
    | cons hA hRest =>
      unfold evalList at hEval
      obtain ⟨va, hAE, h1⟩ := except_bind_ok hEval
      obtain ⟨vRest, hRE, hOk⟩ := except_bind_ok h1
      cases hOk
      exact .cons (eval_sound_cval hAE hEnv hA)
        (evalList_sound_cval hRE hEnv hRest)
  termination_by (fuel, es.length + 1)

  public theorem predOfTupleFields_sound_cval {fuel : Nat} {prog : CProgram}
      {γ : Nat → CVal} {env : List Val} {cEnv : List CVal}
      {fs : List Term} {ix arity : Nat} {tv res : Val} {cv c : CVal}
      (hPred : predOfTupleFields fuel prog env fs ix arity tv = .ok res)
      (hEnv : EvalValList prog γ env cEnv)
      (hTv : EvalVal prog γ tv cv)
      (hCPred : PredOfTupleCVal prog cEnv fs ix arity cv c) :
      EvalVal prog γ res c := by
    cases hCPred with
    | nil =>
      simp only [predOfTupleFields, Except.ok.injEq] at hPred
      subst hPred
      exact .propTrue
    | cons hF hLen hGet hPH hPT =>
      unfold predOfTupleFields at hPred
      obtain ⟨fTy, hFEv, h1⟩ := except_bind_ok hPred
      obtain ⟨proj, hProj, h2⟩ := except_bind_ok h1
      obtain ⟨pHead, hHead, h3⟩ := except_bind_ok h2
      obtain ⟨pTail, hTail, hOk⟩ := except_bind_ok h3
      cases hOk
      have hEProj := tupleProjVal_sound_cval hProj hTv hLen hGet
      have hEHead := predOfVal_sound_cval hHead
        (eval_sound_cval hFEv hEnv hF) hEProj hPH
      have hETail := predOfTupleFields_sound_cval hTail
        (.cons hEProj hEnv) hTv hPT
      exact mkPropAndVal_sound_cval hEHead hETail
        (predOfCVal_isProp hPH) (predOfTupleCVal_isProp hPT)
  termination_by (fuel, fs.length + 2)

  public theorem predOfVal_sound_cval {fuel : Nat} {prog : CProgram}
      {γ : Nat → CVal} {ty vv res : Val} {tc cv c : CVal}
      (hPred : predOfVal fuel prog ty vv = .ok res)
      (hTy : EvalVal prog γ ty tc)
      (hVal : EvalVal prog γ vv cv)
      (hCPred : PredOfCVal prog tc cv c) :
      EvalVal prog γ res c := by
    cases fuel with
    | zero => simp [predOfVal] at hPred
    | succ fuel' =>
      have hValU := evalVal_unrefineForConv hVal
      cases ty with
      | intTy _ | boolTy | unitTy | neverTy | pi _ _ _ _ | liftTy _ _ =>
        cases hTy
        cases hCPred
        simp only [predOfVal, Except.ok.injEq] at hPred
        subst hPred
        exact .propTrue
      | tupleTy bo tEnv fs =>
        cases hTy with
        | tupleTy hEnv =>
          cases bo with
          | true =>
            cases hCPred
            simp only [predOfVal, Except.ok.injEq] at hPred
            subst hPred
            exact .propTrue
          | false =>
            cases hCPred with
            | tupleFull hTuple =>
              simp only [predOfVal] at hPred
              exact predOfTupleFields_sound_cval hPred hEnv hValU hTuple
      | refineTy t pCl =>
        cases pCl with
        | mk pEnv pBody =>
          cases hTy with
          | refineTy hT hPEnv =>
            unfold predOfVal at hPred
            obtain ⟨pLeft, hLeft, hMatch⟩ := except_bind_ok hPred
            cases hCPred with
            | refineTrue hP hPL hCR =>
              have hEPL := predOfVal_sound_cval hLeft hT hValU hPL
              dsimp only at hMatch
              split at hMatch
              · exact applyClosure_sound_cval hMatch (.cons hValU hPEnv)
                  .trueIntro hCR
              · cases hMatch
                exact .propAndTrueLeft hP hEPL (.cons hValU hPEnv) hCR
            | refineAnd hPL hNe =>
              have hEPL := predOfVal_sound_cval hLeft hT hValU hPL
              dsimp only at hMatch
              split at hMatch
              · cases hEPL; exact False.elim (hNe rfl)
              · cases hMatch
                exact .propAnd hEPL hNe
                  (Or.inl (by intro hEq; cases hEq))
                  (.cons hValU hPEnv)
      | neu n =>
        cases hTy with
        | neu hN =>
          cases n with
          | baseOf n0 =>
            simp only [predOfVal, Except.ok.injEq] at hPred
            subst hPred
            cases hN with
            | baseOf _ hB0 =>
              have hEq := predOfCVal_baseOf hB0 hCPred
              subst hEq
              exact .propTrue
          | var _ | defRef _ | app _ _ | primBin _ _ _ _ | unitRec _ _ _
          | boolRec _ _ _ _ | neverRec _ _ | trapAbort _ _ | tupleProj _ _ _
          | predOf _ _ | unrefine _ | proofOf _ | lower _ | falseElim _
          | divUnchecked _ _ _ _ _ _ =>
            simp only [predOfVal, Except.ok.injEq] at hPred
            subst hPred
            exact .neu (.predOf hN hValU hCPred)
      | _ => simp [predOfVal] at hPred
  termination_by (fuel, (1 : Nat))

  public theorem applyClosure_sound_cval {fuel : Nat} {prog : CProgram}
      {γ : Nat → CVal} {clEnv : List Val} {clBody : Term}
      {clCEnv : List CVal} {argV v : Val} {a c : CVal}
      (hApp : applyClosure fuel prog ⟨clEnv, clBody⟩ argV = .ok v)
      (hEnv : EvalValList prog γ clEnv clCEnv)
      (hArg : EvalVal prog γ argV a)
      (hBody : CEval prog (a :: clCEnv) clBody c) :
      EvalVal prog γ v c := by
    cases fuel with
    | zero => simp [applyClosure] at hApp
    | succ fuel' =>
      simp only [applyClosure] at hApp
      exact eval_sound_cval hApp (.cons hArg hEnv) hBody
  termination_by (fuel, (0 : Nat))

  public theorem applyVal_sound_cval {fuel : Nat} {prog : CProgram}
      {γ : Nat → CVal} {fnV argV v : Val} {cl : CClosure} {a c : CVal}
      (hApp : applyVal fuel prog fnV argV = .ok v)
      (hFn : EvalVal prog γ fnV (.lam cl))
      (hArg : EvalVal prog γ argV a)
      (hBody : CEval prog (a :: cl.env) cl.body c) :
      EvalVal prog γ v c := by
    rcases evalVal_lam_of_unrefineForConv hFn with
      ⟨clEnv, clBody, cEnv, hLam, hClEnv, hClEq⟩ | ⟨n, hNeu, hN⟩
    · unfold applyVal at hApp
      rw [hLam] at hApp
      subst hClEq
      exact applyClosure_sound_cval hApp hClEnv hArg hBody
    · unfold applyVal at hApp
      rw [hNeu] at hApp
      simp only [Except.ok.injEq] at hApp
      subst hApp
      exact .neu (.app hN hArg hBody)
  termination_by (fuel, (1 : Nat))
  decreasing_by
    all_goals
      simp_wf
      try omega
end


end Proof.Core
