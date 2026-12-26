module

public import Fun.Lower.Erase
public import Proof.Runtime.Eval

namespace Proof.Lower

open Fun.Common
open Fun.Core
open Fun.Lower
open Fun.Runtime
open Proof.Runtime

/-- Runtime binary operations that are pure (never trap). -/
public inductive IsPureRBinOp : RBinOp → Prop where
  | wrappingAdd : IsPureRBinOp .wrappingAdd
  | wrappingSub : IsPureRBinOp .wrappingSub
  | wrappingMul : IsPureRBinOp .wrappingMul
  | eq : IsPureRBinOp .eq
  | ne : IsPureRBinOp .ne
  | lt : IsPureRBinOp .lt
  | le : IsPureRBinOp .le

/-- Primitive binary operations returning an integer type. -/
public inductive IsIntBinOp : CoreBinOp → Prop where
  | wrappingAdd : IsIntBinOp .wrappingAdd
  | wrappingSub : IsIntBinOp .wrappingSub
  | wrappingMul : IsIntBinOp .wrappingMul

/-- Primitive binary operations returning `bool`. -/
public inductive IsCmpBinOp : CoreBinOp → Prop where
  | eq : IsCmpBinOp .eq
  | ne : IsCmpBinOp .ne
  | lt : IsCmpBinOp .lt
  | le : IsCmpBinOp .le

/-- Core term without capability operations (`allowCap = false`). -/
public inductive CoreNoCapTerm : Term → Prop where
  | space (lvl : Nat) : CoreNoCapTerm (.space lvl)
  | cap : CoreNoCapTerm .cap
  | intTy (ty : IntType) : CoreNoCapTerm (.intTy ty)
  | capRef (capId : Nat) : CoreNoCapTerm (.capRef capId)
  | pi {k : PiKind} {m : Mult} {dom cod : Term} :
    CoreNoCapTerm dom → CoreNoCapTerm cod → CoreNoCapTerm (.pi k m dom cod)
  | lam {body : Term} : CoreNoCapTerm body → CoreNoCapTerm (.lam body)
  | app {fn arg : Term} :
    CoreNoCapTerm fn → CoreNoCapTerm arg → CoreNoCapTerm (.app fn arg)
  | var (ix : Nat) : CoreNoCapTerm (.var ix)
  | defRef (targetId : Nat) : CoreNoCapTerm (.defRef targetId)
  | letIn {m : Mult} {ty val body : Term} :
    CoreNoCapTerm ty → CoreNoCapTerm val → CoreNoCapTerm body →
    CoreNoCapTerm (.letIn m ty val body)
  | intLit (v : IntVal) : CoreNoCapTerm (.intLit v)
  | unitTy : CoreNoCapTerm .unitTy
  | unitLit : CoreNoCapTerm .unitLit
  | unitRec {motive scrut body : Term} :
    CoreNoCapTerm motive → CoreNoCapTerm scrut → CoreNoCapTerm body →
    CoreNoCapTerm (.unitRec motive scrut body)
  | boolTy : CoreNoCapTerm .boolTy
  | boolLit (b : Bool) : CoreNoCapTerm (.boolLit b)
  | boolRec {motive scrut thenBranch elseBranch : Term} :
    CoreNoCapTerm motive → CoreNoCapTerm scrut →
    CoreNoCapTerm thenBranch → CoreNoCapTerm elseBranch →
    CoreNoCapTerm (.boolRec motive scrut thenBranch elseBranch)
  | neverTy : CoreNoCapTerm .neverTy
  | neverRec {motive scrut : Term} :
    CoreNoCapTerm motive → CoreNoCapTerm scrut →
    CoreNoCapTerm (.neverRec motive scrut)
  | ann {term ty : Term} :
    CoreNoCapTerm term → CoreNoCapTerm ty → CoreNoCapTerm (.ann term ty)
  | primBin (op : CoreBinOp) (ty : IntType) {l r : Term} :
    CoreNoCapTerm l → CoreNoCapTerm r →
    CoreNoCapTerm (.primBin op ty l r)
  | tupleTy {fs : List Term} :
    (∀ f ∈ fs, CoreNoCapTerm f) → CoreNoCapTerm (.tupleTy fs)
  | tupleLit {es : List Term} :
    (∀ e ∈ es, CoreNoCapTerm e) → CoreNoCapTerm (.tupleLit es)
  | tupleProj (ix arity : Nat) {t : Term} :
    CoreNoCapTerm t → CoreNoCapTerm (.tupleProj ix arity t)
  | refineTy {ty pred : Term} :
    CoreNoCapTerm ty → CoreNoCapTerm pred →
    CoreNoCapTerm (.refineTy ty pred)
  | baseOf {ty : Term} : CoreNoCapTerm ty → CoreNoCapTerm (.baseOf ty)
  | refineMk {val proof : Term} :
    CoreNoCapTerm val → CoreNoCapTerm proof →
    CoreNoCapTerm (.refineMk val proof)
  | unrefine {t : Term} : CoreNoCapTerm t → CoreNoCapTerm (.unrefine t)
  | proofOf {t : Term} : CoreNoCapTerm t → CoreNoCapTerm (.proofOf t)
  | liftTy (delta : Nat) {ty : Term} :
    CoreNoCapTerm ty → CoreNoCapTerm (.liftTy delta ty)
  | lift {val : Term} : CoreNoCapTerm val → CoreNoCapTerm (.lift val)
  | lower {val : Term} : CoreNoCapTerm val → CoreNoCapTerm (.lower val)
  | prop : CoreNoCapTerm .prop
  | propTrue : CoreNoCapTerm .propTrue
  | propAnd {l r : Term} :
    CoreNoCapTerm l → CoreNoCapTerm r → CoreNoCapTerm (.propAnd l r)
  | predOf {ty val : Term} :
    CoreNoCapTerm ty → CoreNoCapTerm val → CoreNoCapTerm (.predOf ty val)
  | propAndIntro {l r : Term} :
    CoreNoCapTerm l → CoreNoCapTerm r → CoreNoCapTerm (.propAndIntro l r)
  | propWeaken {proof target : Term} :
    CoreNoCapTerm proof → CoreNoCapTerm target →
    CoreNoCapTerm (.propWeaken proof target)
  | liaProof (ty : IntType) {proof target : Term} (cert : LiaCert) :
    CoreNoCapTerm proof → CoreNoCapTerm target →
    CoreNoCapTerm (.liaProof ty proof target cert)
  | intEqSubst (ty : IntType) {motive lhs rhs eqProof body : Term} :
    CoreNoCapTerm motive → CoreNoCapTerm lhs → CoreNoCapTerm rhs →
    CoreNoCapTerm eqProof → CoreNoCapTerm body →
    CoreNoCapTerm (.intEqSubst ty motive lhs rhs eqProof body)
  | isTrue {c : Term} : CoreNoCapTerm c → CoreNoCapTerm (.isTrue c)
  | trueIntro : CoreNoCapTerm .trueIntro
  | falseElim {p : Term} : CoreNoCapTerm p → CoreNoCapTerm (.falseElim p)
  | divUnchecked (op : CoreDivOp) (ty : IntType) {l r nz noOv : Term} :
    CoreNoCapTerm l → CoreNoCapTerm r →
    CoreNoCapTerm nz → CoreNoCapTerm noOv →
    CoreNoCapTerm (.divUnchecked op ty l r nz noOv)
  | recCall (defId : Nat) {args : List Term} {decProof : Term} :
    (∀ a ∈ args, CoreNoCapTerm a) → CoreNoCapTerm decProof →
    CoreNoCapTerm (.recCall defId args decProof)

mutual
  /-- Syntactic check that a term contains no `.divUnchecked` nodes. -/
  @[expose] public def noDivUnchecked : Term → Bool
    | .space _ | .cap | .intTy _ | .unitTy | .unitLit | .boolTy | .boolLit _
    | .neverTy | .capRef _ | .var _ | .defRef _ | .intLit _
    | .prop | .propTrue | .trueIntro => true
    | .unitRec m s b =>
      noDivUnchecked m && noDivUnchecked s && noDivUnchecked b
    | .boolRec m s t e =>
      noDivUnchecked m && noDivUnchecked s &&
        noDivUnchecked t && noDivUnchecked e
    | .neverRec m s => noDivUnchecked m && noDivUnchecked s
    | .trapAbort _ c => noDivUnchecked c
    | .ann t ty => noDivUnchecked t && noDivUnchecked ty
    | .pi _ _ d c => noDivUnchecked d && noDivUnchecked c
    | .lam b => noDivUnchecked b
    | .app f a => noDivUnchecked f && noDivUnchecked a
    | .letIn _ ty v b =>
      noDivUnchecked ty && noDivUnchecked v && noDivUnchecked b
    | .primBin _ _ l r => noDivUnchecked l && noDivUnchecked r
    | .tupleTy fs => noDivUncheckedList fs
    | .tupleLit es => noDivUncheckedList es
    | .tupleProj _ _ t => noDivUnchecked t
    | .refineTy ty pred => noDivUnchecked ty && noDivUnchecked pred
    | .baseOf ty => noDivUnchecked ty
    | .refineMk v p => noDivUnchecked v && noDivUnchecked p
    | .unrefine t => noDivUnchecked t
    | .proofOf t => noDivUnchecked t
    | .liftTy _ ty => noDivUnchecked ty
    | .lift v => noDivUnchecked v
    | .lower v => noDivUnchecked v
    | .propAnd l r => noDivUnchecked l && noDivUnchecked r
    | .predOf ty v => noDivUnchecked ty && noDivUnchecked v
    | .propAndIntro l r => noDivUnchecked l && noDivUnchecked r
    | .propWeaken p tgt | .liaProof _ p tgt _ =>
      noDivUnchecked p && noDivUnchecked tgt
    | .intEqSubst _ m l r p b =>
      noDivUnchecked m && noDivUnchecked l && noDivUnchecked r &&
        noDivUnchecked p && noDivUnchecked b
    | .isTrue c => noDivUnchecked c
    | .falseElim p => noDivUnchecked p
    | .divUnchecked _ _ _ _ _ _ => false
    | .recCall _ args decProof =>
      noDivUncheckedList args && noDivUnchecked decProof

  @[expose] public def noDivUncheckedList : List Term → Bool
    | [] => true
    | t :: ts => noDivUnchecked t && noDivUncheckedList ts
end

/-- Pure Core term: every primitive binary operation is pure and no
    `.divUnchecked` nodes occur. -/
public inductive CorePureTerm : Term → Prop where
  | space (lvl : Nat) : CorePureTerm (.space lvl)
  | cap : CorePureTerm .cap
  | intTy (ty : IntType) : CorePureTerm (.intTy ty)
  | capRef (capId : Nat) : CorePureTerm (.capRef capId)
  | pi {k : PiKind} {m : Mult} {dom cod : Term} :
    CorePureTerm dom → CorePureTerm cod → CorePureTerm (.pi k m dom cod)
  | lam {body : Term} : CorePureTerm body → CorePureTerm (.lam body)
  | app {fn arg : Term} :
    CorePureTerm fn → CorePureTerm arg → CorePureTerm (.app fn arg)
  | var (ix : Nat) : CorePureTerm (.var ix)
  | defRef (targetId : Nat) : CorePureTerm (.defRef targetId)
  | letIn {m : Mult} {ty val body : Term} :
    CorePureTerm ty → CorePureTerm val → CorePureTerm body →
    CorePureTerm (.letIn m ty val body)
  | intLit (v : IntVal) : CorePureTerm (.intLit v)
  | unitTy : CorePureTerm .unitTy
  | unitLit : CorePureTerm .unitLit
  | unitRec {motive scrut body : Term} :
    CorePureTerm motive → CorePureTerm scrut → CorePureTerm body →
    CorePureTerm (.unitRec motive scrut body)
  | boolTy : CorePureTerm .boolTy
  | boolLit (b : Bool) : CorePureTerm (.boolLit b)
  | boolRec {motive scrut thenBranch elseBranch : Term} :
    CorePureTerm motive → CorePureTerm scrut →
    CorePureTerm thenBranch → CorePureTerm elseBranch →
    CorePureTerm (.boolRec motive scrut thenBranch elseBranch)
  | neverTy : CorePureTerm .neverTy
  | neverRec {motive scrut : Term} :
    CorePureTerm motive → CorePureTerm scrut →
    CorePureTerm (.neverRec motive scrut)
  | ann {term ty : Term} :
    CorePureTerm term → CorePureTerm ty → CorePureTerm (.ann term ty)
  | primBin (op : CoreBinOp) (ty : IntType) {l r : Term} :
    CorePureTerm l → CorePureTerm r →
    CorePureTerm (.primBin op ty l r)
  | tupleTy {fs : List Term} :
    (∀ f ∈ fs, CorePureTerm f) → CorePureTerm (.tupleTy fs)
  | tupleLit {es : List Term} :
    (∀ e ∈ es, CorePureTerm e) → CorePureTerm (.tupleLit es)
  | tupleProj (ix arity : Nat) {t : Term} :
    CorePureTerm t → CorePureTerm (.tupleProj ix arity t)
  | refineTy {ty pred : Term} :
    CorePureTerm ty → CorePureTerm pred →
    CorePureTerm (.refineTy ty pred)
  | baseOf {ty : Term} : CorePureTerm ty → CorePureTerm (.baseOf ty)
  | refineMk {val proof : Term} :
    CorePureTerm val → CorePureTerm proof →
    CorePureTerm (.refineMk val proof)
  | unrefine {t : Term} : CorePureTerm t → CorePureTerm (.unrefine t)
  | proofOf {t : Term} : CorePureTerm t → CorePureTerm (.proofOf t)
  | liftTy (delta : Nat) {ty : Term} :
    CorePureTerm ty → CorePureTerm (.liftTy delta ty)
  | lift {val : Term} : CorePureTerm val → CorePureTerm (.lift val)
  | lower {val : Term} : CorePureTerm val → CorePureTerm (.lower val)
  | prop : CorePureTerm .prop
  | propTrue : CorePureTerm .propTrue
  | propAnd {l r : Term} :
    CorePureTerm l → CorePureTerm r → CorePureTerm (.propAnd l r)
  | predOf {ty val : Term} :
    CorePureTerm ty → CorePureTerm val → CorePureTerm (.predOf ty val)
  | propAndIntro {l r : Term} :
    CorePureTerm l → CorePureTerm r → CorePureTerm (.propAndIntro l r)
  | propWeaken {proof target : Term} :
    CorePureTerm proof → CorePureTerm target →
    CorePureTerm (.propWeaken proof target)
  | liaProof (ty : IntType) {proof target : Term} (cert : LiaCert) :
    CorePureTerm proof → CorePureTerm target →
    CorePureTerm (.liaProof ty proof target cert)
  | intEqSubst (ty : IntType) {motive lhs rhs eqProof body : Term} :
    CorePureTerm motive → CorePureTerm lhs → CorePureTerm rhs →
    CorePureTerm eqProof → CorePureTerm body →
    CorePureTerm (.intEqSubst ty motive lhs rhs eqProof body)
  | isTrue {c : Term} : CorePureTerm c → CorePureTerm (.isTrue c)
  | trueIntro : CorePureTerm .trueIntro
  | falseElim {p : Term} : CorePureTerm p → CorePureTerm (.falseElim p)
  | recCall (defId : Nat) {args : List Term} {decProof : Term} :
    (∀ a ∈ args, CorePureTerm a) → CorePureTerm decProof →
    CorePureTerm (.recCall defId args decProof)

private theorem noDivUncheckedList_mem {ts : List Term} {t : Term}
    (h : noDivUncheckedList ts = true) (hMem : t ∈ ts) :
    noDivUnchecked t = true := by
  induction ts with
  | nil => cases hMem
  | cons x xs ih =>
    simp only [noDivUncheckedList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hMem with rfl | hXs
    · exact h.1
    · exact ih h.2 hXs

private theorem termSize_mem_le_termListSize {x : Term} {xs : List Term}
    (h : x ∈ xs) : termSize x ≤ termListSize xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | hYs
    · simp [termListSize]
    · have := ih hYs; simp [termListSize]; omega

/-- A `CoreNoCapTerm` without `.divUnchecked` is a `CorePureTerm`. -/
public theorem coreNoCapTerm_noDivUnchecked_is_corePureTerm {t : Term}
    (hNoCap : CoreNoCapTerm t) (hNoDiv : noDivUnchecked t = true) :
    CorePureTerm t := by
  cases hNoCap with
  | divUnchecked => simp [noDivUnchecked] at hNoDiv
  | @tupleTy fs hFs =>
    simp only [noDivUnchecked] at hNoDiv
    exact .tupleTy fun f hf =>
      have _hLt : termSize f < termSize (.tupleTy fs) := by
        have := termSize_mem_le_termListSize hf
        simp [termSize]; omega
      coreNoCapTerm_noDivUnchecked_is_corePureTerm (hFs f hf)
        (noDivUncheckedList_mem hNoDiv hf)
  | @tupleLit es hEs =>
    simp only [noDivUnchecked] at hNoDiv
    exact .tupleLit fun e he =>
      have _hLt : termSize e < termSize (.tupleLit es) := by
        have := termSize_mem_le_termListSize he
        simp [termSize]; omega
      coreNoCapTerm_noDivUnchecked_is_corePureTerm (hEs e he)
        (noDivUncheckedList_mem hNoDiv he)
  | space | cap | intTy | capRef | var | defRef | intLit | unitTy | unitLit
  | boolTy | boolLit | neverTy | prop | propTrue | trueIntro =>
    constructor
  | lam h1 | tupleProj _ _ h1 | baseOf h1 | unrefine h1 | proofOf h1
  | liftTy _ h1 | lift h1 | lower h1 | isTrue h1 | falseElim h1 =>
    simp only [noDivUnchecked] at hNoDiv
    constructor
    exact coreNoCapTerm_noDivUnchecked_is_corePureTerm h1 hNoDiv
  | pi h1 h2 | app h1 h2 | ann h1 h2 | primBin _ _ h1 h2 | neverRec h1 h2
  | refineTy h1 h2 | refineMk h1 h2 | propAnd h1 h2 | predOf h1 h2
  | propAndIntro h1 h2 | propWeaken h1 h2 | liaProof _ _ h1 h2 =>
    simp only [noDivUnchecked, Bool.and_eq_true] at hNoDiv
    constructor <;>
      exact coreNoCapTerm_noDivUnchecked_is_corePureTerm ‹_› (by simp [hNoDiv])
  | unitRec h1 h2 h3 | letIn h1 h2 h3 =>
    simp only [noDivUnchecked, Bool.and_eq_true] at hNoDiv
    constructor <;>
      exact coreNoCapTerm_noDivUnchecked_is_corePureTerm ‹_› (by simp [hNoDiv])
  | boolRec h1 h2 h3 h4 =>
    simp only [noDivUnchecked, Bool.and_eq_true] at hNoDiv
    constructor <;>
      exact coreNoCapTerm_noDivUnchecked_is_corePureTerm ‹_› (by simp [hNoDiv])
  | intEqSubst _ h1 h2 h3 h4 h5 =>
    simp only [noDivUnchecked, Bool.and_eq_true] at hNoDiv
    constructor <;>
      exact coreNoCapTerm_noDivUnchecked_is_corePureTerm ‹_› (by simp [hNoDiv])
  | @recCall defId args decProof hArgs hDec =>
    simp only [noDivUnchecked, Bool.and_eq_true] at hNoDiv
    exact .recCall defId
      (fun a ha =>
        have _hLt : termSize a < termSize (.recCall defId args decProof) := by
          have := termSize_mem_le_termListSize ha
          simp [termSize]; omega
        coreNoCapTerm_noDivUnchecked_is_corePureTerm (hArgs a ha)
          (noDivUncheckedList_mem hNoDiv.1 ha))
      (coreNoCapTerm_noDivUnchecked_is_corePureTerm hDec hNoDiv.2)
termination_by termSize t
decreasing_by
  all_goals
    (try simp_all only [termSize])
    try omega

/-- Pure Core program: every definition body satisfies `CorePureTerm`. -/
public structure CorePure (prog : CProgram) : Prop where
  defs_pure : ∀ (fid : Nat) (h : fid < prog.defs.size),
    CorePureTerm (prog.defs[fid]).body

/-- Runtime type obtained by shifting down `ix` nested right-associated
    pairs. -/
@[expose] public def shiftTupleRTy : Nat → RTy → Option RTy
  | 0, ty => some ty
  | n + 1, .pair _ b => shiftTupleRTy n b
  | _, _ => none

/-- Runtime element type extracted by `wrapTupleProj ix arity`. -/
@[expose] public def wrapTupleProjRTy (ix arity : Nat) (ty : RTy) :
    Option RTy :=
  match shiftTupleRTy ix ty with
  | some shifted =>
    if ix + 1 < arity then
      match shifted with
      | .pair a _ => some a
      | _ => none
    else some shifted
  | none => none

mutual
  /-- Core term whose runtime-erased subexpressions produce a value of
      runtime type `ty` under erasure context `env` (`none` = erased
      binder, `some t` = kept runtime binder of type `t`). -/
  public inductive CoreErasedTyped (prog : CProgram) (sigs : Array FuncSig) :
      List (Option RTy) → Term → RTy → Prop where
    | var {env : List (Option RTy)} {ix : Nat} {ty : RTy} :
      env[ix]? = some (some ty) →
      CoreErasedTyped prog sigs env (.var ix) ty
    | letErased {env : List (Option RTy)} {m : Mult} {ty val body : Term}
        {bodyTy : RTy} :
      isErased prog.caps m ty = true →
      CoreErasedTyped prog sigs (none :: env) body bodyTy →
      CoreErasedTyped prog sigs env (.letIn m ty val body) bodyTy
    | letKept {env : List (Option RTy)} {m : Mult} {ty val body : Term}
        {valTy bodyTy : RTy} :
      isErased prog.caps m ty = false →
      CoreErasedTyped prog sigs env val valTy →
      CoreErasedTyped prog sigs (some valTy :: env) body bodyTy →
      CoreErasedTyped prog sigs env (.letIn m ty val body) bodyTy
    | intLit {env : List (Option RTy)} (v : IntVal) :
      CoreErasedTyped prog sigs env (.intLit v) (.int v.ty)
    | unitLit {env : List (Option RTy)} :
      CoreErasedTyped prog sigs env .unitLit .unit
    | boolLit {env : List (Option RTy)} (b : Bool) :
      CoreErasedTyped prog sigs env (.boolLit b) .bool
    | unitRec {env : List (Option RTy)} {motive scrut body : Term}
        {scrutTy bodyTy : RTy} :
      CoreErasedTyped prog sigs env scrut scrutTy →
      CoreErasedTyped prog sigs env body bodyTy →
      CoreErasedTyped prog sigs env (.unitRec motive scrut body) bodyTy
    | boolRec {env : List (Option RTy)}
        {motive scrut thenBranch elseBranch : Term} {ty : RTy} :
      CoreErasedTyped prog sigs env scrut .bool →
      CoreErasedTyped prog sigs (none :: env) thenBranch ty →
      CoreErasedTyped prog sigs (none :: env) elseBranch ty →
      CoreErasedTyped prog sigs env
        (.boolRec motive scrut thenBranch elseBranch) ty
    | neverRec {env : List (Option RTy)} {motive scrut : Term} {ty : RTy} :
      CoreErasedTyped prog sigs env scrut ty →
      CoreErasedTyped prog sigs env (.neverRec motive scrut) ty
    | trapAbort {env : List (Option RTy)} (reason : CoreTrapReason)
        (capArg : Term) (ty : RTy) :
      CoreErasedTyped prog sigs env (.trapAbort reason capArg) ty
    | ann {env : List (Option RTy)} {term ty : Term} {rty : RTy} :
      CoreErasedTyped prog sigs env term rty →
      CoreErasedTyped prog sigs env (.ann term ty) rty
    | primBinInt {env : List (Option RTy)} {op : CoreBinOp} {ty : IntType}
        {l r : Term} :
      IsIntBinOp op →
      CoreErasedTyped prog sigs env l (.int ty) →
      CoreErasedTyped prog sigs env r (.int ty) →
      CoreErasedTyped prog sigs env (.primBin op ty l r) (.int ty)
    | primBinCmp {env : List (Option RTy)} {op : CoreBinOp} {ty : IntType}
        {l r : Term} :
      IsCmpBinOp op →
      CoreErasedTyped prog sigs env l (.int ty) →
      CoreErasedTyped prog sigs env r (.int ty) →
      CoreErasedTyped prog sigs env (.primBin op ty l r) .bool
    | app {env : List (Option RTy)} {fn arg : Term} {targetId : Nat}
        {d : CDef} {args : List Term}
        (hDef : prog.defs[targetId]? = some d)
        (hNotType : (d.retTy == .space 0) = false)
        (hSig : targetId < sigs.size)
        (hSpine : collectAppSpine fn [arg] = (.defRef targetId, args))
        (hArgs : CoreErasedArgs prog sigs env d.params args
          (sigs[targetId]'hSig).params) :
      CoreErasedTyped prog sigs env (.app fn arg) (sigs[targetId]'hSig).ret
    | defRef {env : List (Option RTy)} {targetId : Nat} {d : CDef}
        (hDef : prog.defs[targetId]? = some d)
        (hNotType : (d.retTy == .space 0) = false)
        (hSig : targetId < sigs.size)
        (hEmpty : d.params = [])
        (hSigParams : (sigs[targetId]'hSig).params = []) :
      CoreErasedTyped prog sigs env (.defRef targetId)
        (sigs[targetId]'hSig).ret
    | tupleLit {env : List (Option RTy)} {es : List Term} {rty : RTy} :
      CoreErasedTuple prog sigs env es rty →
      CoreErasedTyped prog sigs env (.tupleLit es) rty
    | tupleProj {env : List (Option RTy)} (ix arity : Nat) {tuple : Term}
        {tupTy elemTy : RTy} :
      2 ≤ arity → ix < arity →
      CoreErasedTyped prog sigs env tuple tupTy →
      wrapTupleProjRTy ix arity tupTy = some elemTy →
      CoreErasedTyped prog sigs env (.tupleProj ix arity tuple) elemTy
    | refineMk {env : List (Option RTy)} {val proof : Term} {ty : RTy} :
      CoreErasedTyped prog sigs env val ty →
      CoreErasedTyped prog sigs env (.refineMk val proof) ty
    | unrefine {env : List (Option RTy)} {t : Term} {ty : RTy} :
      CoreErasedTyped prog sigs env t ty →
      CoreErasedTyped prog sigs env (.unrefine t) ty
    | lift {env : List (Option RTy)} {v : Term} {ty : RTy} :
      CoreErasedTyped prog sigs env v ty →
      CoreErasedTyped prog sigs env (.lift v) ty
    | lower {env : List (Option RTy)} {v : Term} {ty : RTy} :
      CoreErasedTyped prog sigs env v ty →
      CoreErasedTyped prog sigs env (.lower v) ty
    | divUnchecked {env : List (Option RTy)} {op : CoreDivOp} {ty : IntType}
        {l r nz noOv : Term} :
      CoreErasedTyped prog sigs env l (.int ty) →
      CoreErasedTyped prog sigs env r (.int ty) →
      CoreErasedTyped prog sigs env
        (.divUnchecked op ty l r nz noOv) (.int ty)
    | recCall {env : List (Option RTy)} {defId : Nat} {args : List Term}
        {decProof : Term} {d : CDef}
        (hDef : prog.defs[defId]? = some d)
        (hNotType : (d.retTy == .space 0) = false)
        (hSig : defId < sigs.size)
        (hArgs : CoreErasedArgs prog sigs env d.params args
          (sigs[defId]'hSig).params) :
      CoreErasedTyped prog sigs env (.recCall defId args decProof)
        (sigs[defId]'hSig).ret

  /-- Tuple element typing mirroring right-nested pair erasure in
      `eraseTupleElems`. -/
  public inductive CoreErasedTuple (prog : CProgram) (sigs : Array FuncSig) :
      List (Option RTy) → List Term → RTy → Prop where
    | pair {env : List (Option RTy)} {a b : Term} {ta tb : RTy} :
      CoreErasedTyped prog sigs env a ta →
      CoreErasedTyped prog sigs env b tb →
      CoreErasedTuple prog sigs env [a, b] (.pair ta tb)
    | cons {env : List (Option RTy)} {a b c : Term} {rest : List Term}
        {ta trest : RTy} :
      CoreErasedTyped prog sigs env a ta →
      CoreErasedTuple prog sigs env (b :: c :: rest) trest →
      CoreErasedTuple prog sigs env (a :: b :: c :: rest) (.pair ta trest)

  /-- Call-argument typing for saturated calls: erased parameters skip
      typing while kept parameters type-check against `sigs`. -/
  public inductive CoreErasedArgs (prog : CProgram) (sigs : Array FuncSig) :
      List (Option RTy) → List CParam → List Term → List RTy → Prop where
    | nil {env : List (Option RTy)} :
      CoreErasedArgs prog sigs env [] [] []
    | consErased {env : List (Option RTy)} {p : CParam} {ps : List CParam}
        {a : Term} {as : List Term} {tys : List RTy} :
      isErased prog.caps p.mult p.ty = true →
      CoreErasedArgs prog sigs env ps as tys →
      CoreErasedArgs prog sigs env (p :: ps) (a :: as) tys
    | consKept {env : List (Option RTy)} {p : CParam} {ps : List CParam}
        {a : Term} {as : List Term} {ty : RTy} {tys : List RTy} :
      isErased prog.caps p.mult p.ty = false →
      CoreErasedTyped prog sigs env a ty →
      CoreErasedArgs prog sigs env ps as tys →
      CoreErasedArgs prog sigs env (p :: ps) (a :: as) (ty :: tys)
end

/-- Forward-order parameter erasure environment matching `CDef.params` and
    runtime parameter types. -/
public inductive ParamsErasedEnv (prog : CProgram) :
    List CParam → List (Option RTy) → List RTy → Prop where
  | nil : ParamsErasedEnv prog [] [] []
  | consErased {p : CParam} {ps : List CParam}
      {env : List (Option RTy)} {tys : List RTy} :
    isErased prog.caps p.mult p.ty = true →
    ParamsErasedEnv prog ps env tys →
    ParamsErasedEnv prog (p :: ps) (none :: env) tys
  | consKept {p : CParam} {ps : List CParam}
      {env : List (Option RTy)} {ty : RTy} {tys : List RTy} :
    isErased prog.caps p.mult p.ty = false →
    ParamsErasedEnv prog ps env tys →
    ParamsErasedEnv prog (p :: ps) (some ty :: env) (ty :: tys)

/-- Signature-indexed erasure typing for all definitions in a program. -/
public structure CoreErasedProgTyping (prog : CProgram)
    (sigs : Array FuncSig) : Prop where
  size_eq : prog.defs.size = sigs.size
  defs_typed : ∀ (fid : Nat) (h : fid < prog.defs.size),
    ((prog.defs[fid].retTy == .space 0) = true ∧
      sigs[fid]'(size_eq ▸ h) = { params := [], ret := .unit }) ∨
    ((prog.defs[fid].retTy == .space 0) = false ∧
      ∃ paramEnv : List (Option RTy),
        ParamsErasedEnv prog (prog.defs[fid]).params paramEnv
          (sigs[fid]'(size_eq ▸ h)).params ∧
        CoreErasedTyped prog sigs paramEnv.reverse
          (prog.defs[fid]).body (sigs[fid]'(size_eq ▸ h)).ret)

/-- Core program whose definitions admit a consistent runtime signature
    assignment under `CoreErasedTyped`. -/
public inductive CoreErasedProg (prog : CProgram) : Prop where
  | intro (sigs : Array FuncSig)
      (typing : CoreErasedProgTyping prog sigs) :
    CoreErasedProg prog

/-- Runtime expression containing only pure binary ops and no `.trap`
    nodes. -/
public inductive RuntimeTrapFree : RExpr → Prop where
  | int (v : IntVal) : RuntimeTrapFree (.int v)
  | bool (b : Bool) : RuntimeTrapFree (.bool b)
  | unit : RuntimeTrapFree .unit
  | var (idx : Nat) : RuntimeTrapFree (.var idx)
  | letIn {val body : RExpr} :
    RuntimeTrapFree val → RuntimeTrapFree body →
    RuntimeTrapFree (.letIn val body)
  | seq {first second : RExpr} :
    RuntimeTrapFree first → RuntimeTrapFree second →
    RuntimeTrapFree (.seq first second)
  | ifElse {cond thenBranch elseBranch : RExpr} :
    RuntimeTrapFree cond → RuntimeTrapFree thenBranch →
    RuntimeTrapFree elseBranch →
    RuntimeTrapFree (.ifElse cond thenBranch elseBranch)
  | bin {op : RBinOp} {l r : RExpr} :
    IsPureRBinOp op → RuntimeTrapFree l → RuntimeTrapFree r →
    RuntimeTrapFree (.bin op l r)
  | call {targetId : Nat} {args : List RExpr} :
    (∀ a ∈ args, RuntimeTrapFree a) → RuntimeTrapFree (.call targetId args)
  | pair {a b : RExpr} :
    RuntimeTrapFree a → RuntimeTrapFree b → RuntimeTrapFree (.pair a b)
  | fst {p : RExpr} : RuntimeTrapFree p → RuntimeTrapFree (.fst p)
  | snd {p : RExpr} : RuntimeTrapFree p → RuntimeTrapFree (.snd p)

/-- Runtime program whose functions all satisfy `RuntimeTrapFree`. -/
public structure RProgramTrapFree (rProg : RProgram) : Prop where
  funcs_trapFree : ∀ (fid : Nat) (h : fid < rProg.funcs.size),
    RuntimeTrapFree (rProg.funcs[fid]).body

private theorem except_bind_ok {α β ε : Type} {x : Except ε α}
    {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem dite_ok_err {α ε : Type} {P : Prop} [Decidable P]
    {err : ε} {rest : Except ε α} {a : α}
    (h : (if P then rest else .error err) = .ok a) :
    P ∧ rest = .ok a := by
  by_cases hP : P <;> simp [hP] at h ⊢
  exact h

private theorem ite_bool_ok_err {α ε : Type} {c : Bool} {err : ε}
    {rest : Except ε α} {a : α}
    (h : (if c = true then rest else .error err) = .ok a) :
    c = true ∧ rest = .ok a := by
  cases c <;> simp at h
  exact ⟨rfl, h⟩

private theorem ite_bool_err_ok {α ε : Type} {c : Bool} {err : ε}
    {rest : Except ε α} {a : α}
    (h : (if c = true then .error err else rest) = .ok a) :
    c = false ∧ rest = .ok a := by
  cases c <;> simp at h
  exact ⟨rfl, h⟩

local macro "unpack_bind" h:ident "=>" v:ident "," hv:ident : tactic => do
  let vp ← `(Lean.Parser.Tactic.rcasesPatLo| $v:ident)
  let hvp ← `(Lean.Parser.Tactic.rcasesPatLo| $hv:ident)
  let hp ← `(Lean.Parser.Tactic.rcasesPatLo| $h:ident)
  `(tactic| (
    have htmp := except_bind_ok $h
    clear $h
    obtain ⟨$vp, $hvp, $hp⟩ := htmp))

local macro "unpack_guard" lem:ident h:ident "=>" hg:ident : tactic => do
  let hgp ← `(Lean.Parser.Tactic.rcasesPatLo| $hg:ident)
  let hp ← `(Lean.Parser.Tactic.rcasesPatLo| $h:ident)
  `(tactic| (have htmp := $lem $h; clear $h; obtain ⟨$hgp, $hp⟩ := htmp))

local macro "finish_ok" h:ident t:term : tactic =>
  `(tactic| (have hEq := Except.ok.inj $h; subst hEq; exact $t))

private def keptMask (prog : CProgram) (d : CDef) : List Bool :=
  (d.params.map (fun p => !isErased prog.caps p.mult p.ty)).reverse

private theorem checkErased_ok {caps : Array CCapDecl} {mult : Mult}
    {ty : Term} {b : Bool}
    (h : checkErased caps mult ty = .ok b) :
    b = isErased caps mult ty := by
  cases ty with
  | capRef id =>
    simp only [checkErased] at h
    cases hCap : caps[id]? with
    | none => simp [hCap] at h
    | some _ => simp only [hCap, Except.ok.injEq] at h; exact h.symm
  | _ => simp only [checkErased, Except.ok.injEq] at h; exact h.symm

private theorem buildParamMaskAux_ok {caps : Array CCapDecl}
    {params : List CParam} {acc mask : List Bool}
    (h : buildParamMaskAux caps params acc = .ok mask) :
    mask =
      (params.map (fun p => !isErased caps p.mult p.ty)).reverse ++ acc := by
  induction params generalizing acc with
  | nil => simp only [buildParamMaskAux, Except.ok.injEq] at h; subst h; rfl
  | cons p ps ih =>
    unfold buildParamMaskAux at h
    unpack_bind h => er, hP
    rw [ih h, checkErased_ok hP]
    simp

private theorem buildParamMask_ok {caps : Array CCapDecl}
    {params : List CParam} {mask : List Bool}
    (h : buildParamMask caps params = .ok mask) :
    mask = (params.map (fun p => !isErased caps p.mult p.ty)).reverse := by
  simpa using buildParamMaskAux_ok h

private theorem buildParamMasksAux_ok {caps : Array CCapDecl}
    {defs : Array CDef} :
    ∀ (n idx : Nat) (acc res : Array (List Bool)),
      defs.size - idx = n →
      acc.size = idx →
      idx ≤ defs.size →
      buildParamMasksAux caps defs idx acc = .ok res →
      res.size = defs.size ∧
        (∀ (i : Nat) (_ : i < idx), res[i]? = acc[i]?) ∧
        (∀ (i : Nat) (_ : idx ≤ i) (hi : i < defs.size),
          if (defs[i]'hi).retTy == .space 0 then
            res[i]? = some []
          else
            ∃ mask, buildParamMask caps (defs[i]'hi).params = .ok mask ∧
              res[i]? = some mask) := by
  intro n
  induction n with
  | zero =>
    intro idx acc res hN _ hIdx hAux
    have hGe : ¬ (idx < defs.size) := by omega
    unfold buildParamMasksAux at hAux
    simp only [hGe, ↓reduceDIte, Except.ok.injEq] at hAux
    subst hAux
    exact ⟨by omega, fun _ _ => rfl, fun _ _ _ => by omega⟩
  | succ n ih =>
    intro idx acc res hN hAcc hIdx hAux
    have hLt : idx < defs.size := by omega
    unfold buildParamMasksAux at hAux
    simp only [hLt, ↓reduceDIte] at hAux
    cases hRet : (defs[idx]'hLt).retTy == .space 0 with
    | true =>
      simp only [hRet, ↓reduceIte, Bind.bind, Except.bind] at hAux
      obtain ⟨hSize, hPrefix, hSuffix⟩ :=
        ih (idx + 1) (acc.push []) res (by omega)
          (by simp [Array.size_push, hAcc]) (by omega) hAux
      refine ⟨hSize, ?_, ?_⟩
      · intro i hi
        have hGet := hPrefix i (by omega)
        have hiAcc : i < acc.size := by omega
        rw [hGet, Array.getElem?_eq_getElem (by simp [Array.size_push]; omega),
          Array.getElem?_eq_getElem hiAcc, Array.getElem_push_lt hiAcc]
      · intro i hi1 hi2
        by_cases hEq : i = idx
        · subst hEq
          have hGet := hPrefix i (by omega)
          have hAt : (acc.push [])[i]? = some [] := by
            rw [Array.getElem?_eq_getElem (by simp [Array.size_push, hAcc])]
            simp [Array.getElem_push, hAcc]
          rw [hAt] at hGet
          simp only [hRet, ↓reduceIte]
          exact hGet
        · exact hSuffix i (by omega) hi2
    | false =>
      simp only [hRet, Bool.false_eq_true, ↓reduceIte] at hAux
      unpack_bind hAux => m, hm
      obtain ⟨hSize, hPrefix, hSuffix⟩ :=
        ih (idx + 1) (acc.push m) res (by omega)
          (by simp [Array.size_push, hAcc]) (by omega) hAux
      refine ⟨hSize, ?_, ?_⟩
      · intro i hi
        have hGet := hPrefix i (by omega)
        have hiAcc : i < acc.size := by omega
        rw [hGet, Array.getElem?_eq_getElem (by simp [Array.size_push]; omega),
          Array.getElem?_eq_getElem hiAcc, Array.getElem_push_lt hiAcc]
      · intro i hi1 hi2
        by_cases hEq : i = idx
        · subst hEq
          have hGet := hPrefix i (by omega)
          have hAt : (acc.push m)[i]? = some m := by
            rw [Array.getElem?_eq_getElem (by simp [Array.size_push, hAcc])]
            simp [Array.getElem_push, hAcc]
          rw [hAt] at hGet
          simp only [hRet, Bool.false_eq_true, ↓reduceIte]
          exact ⟨m, hm, hGet⟩
        · exact hSuffix i (by omega) hi2

private theorem buildParamMasks_ok {prog : CProgram}
    {paramMasks : Array (List Bool)}
    (h : buildParamMasks prog = .ok paramMasks) :
    paramMasks.size = prog.defs.size ∧
      ∀ (i : Nat) (hi : i < prog.defs.size),
        if (prog.defs[i]'hi).retTy == .space 0 then
          paramMasks[i]? = some []
        else
          paramMasks[i]? = some (keptMask prog (prog.defs[i]'hi)) := by
  obtain ⟨hSize, _, hSpec⟩ :=
    buildParamMasksAux_ok prog.defs.size 0 #[] paramMasks rfl rfl
      (Nat.zero_le _) h
  refine ⟨hSize, fun i hi => ?_⟩
  have hS := hSpec i (Nat.zero_le _) hi
  split at hS <;> rename_i hRet
  · simp only [hRet, ↓reduceIte]; exact hS
  · simp only [hRet, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨mask, hMask, hGet⟩ := hS
    rw [buildParamMask_ok hMask] at hGet
    simpa [keptMask] using hGet

private theorem eraseDefsAux_ok (prog : CProgram)
    (paramMasks : Array (List Bool)) :
    ∀ (n idx : Nat) (acc funcs : Array RFunc),
      prog.defs.size - idx = n →
      acc.size = idx →
      idx ≤ prog.defs.size →
      eraseDefsAux prog paramMasks idx acc = .ok funcs →
      funcs.size = prog.defs.size ∧
        (∀ (i : Nat) (_ : i < idx), funcs[i]? = acc[i]?) ∧
        (∀ (i : Nat) (_ : idx ≤ i) (_ : i < prog.defs.size),
          ∃ rf,
            eraseDef prog paramMasks i prog.defs[i] = .ok rf ∧
              funcs[i]? = some rf) := by
  intro n
  induction n with
  | zero =>
    intro idx acc funcs hN _ hIdx hAux
    have hGe : ¬ (idx < prog.defs.size) := by omega
    unfold eraseDefsAux at hAux
    simp only [hGe, ↓reduceDIte, Except.ok.injEq] at hAux
    subst hAux
    exact ⟨by omega, fun _ _ => rfl, fun _ _ _ => by omega⟩
  | succ n ih =>
    intro idx acc funcs hN hAcc hIdx hAux
    have hLt : idx < prog.defs.size := by omega
    unfold eraseDefsAux at hAux
    simp only [hLt, ↓reduceDIte] at hAux
    unpack_bind hAux => rf, hDef
    obtain ⟨hSize, hPrefix, hSuffix⟩ :=
      ih (idx + 1) (acc.push rf) funcs (by omega)
        (by simp [Array.size_push, hAcc]) (by omega) hAux
    refine ⟨hSize, ?_, ?_⟩
    · intro i hi
      have hGet := hPrefix i (by omega)
      have hiAcc : i < acc.size := by omega
      rw [hGet, Array.getElem?_eq_getElem (by simp [Array.size_push]; omega),
        Array.getElem?_eq_getElem hiAcc, Array.getElem_push_lt hiAcc]
    · intro i hi1 hi2
      by_cases hEq : i = idx
      · subst hEq
        refine ⟨rf, hDef, ?_⟩
        rw [hPrefix i (by omega),
          Array.getElem?_eq_getElem (by simp [Array.size_push, hAcc])]
        simp [Array.getElem_push, hAcc]
      · exact hSuffix i (by omega) hi2

private theorem eraseDef_ok {prog : CProgram}
    {paramMasks : Array (List Bool)}
    (hMasks : buildParamMasks prog = .ok paramMasks)
    {fid : Nat} (hFid : fid < prog.defs.size) {rf : RFunc}
    (h : eraseDef prog paramMasks fid (prog.defs[fid]'hFid) = .ok rf) :
    ((prog.defs[fid]'hFid).retTy == .space 0) = true ∧
      rf = { arity := 0, body := .unit } ∨
    ((prog.defs[fid]'hFid).retTy == .space 0) = false ∧
      rf.arity =
        ((keptMask prog (prog.defs[fid]'hFid)).filter _root_.id).length ∧
      eraseExpr prog fid paramMasks (keptMask prog (prog.defs[fid]'hFid))
        (prog.defs[fid]'hFid).body = .ok rf.body := by
  unfold eraseDef at h
  cases hRet : ((prog.defs[fid]'hFid).retTy == .space 0) with
  | true =>
    simp only [hRet, ↓reduceIte, Except.ok.injEq] at h
    exact Or.inl ⟨rfl, h.symm⟩
  | false =>
    simp only [hRet, Bool.false_eq_true, ↓reduceIte] at h
    have hMaskAt := (buildParamMasks_ok hMasks).2 fid hFid
    simp only [hRet, Bool.false_eq_true, ↓reduceIte] at hMaskAt
    rw [hMaskAt] at h
    dsimp only at h
    unpack_bind h => rBody, hBody
    have hEq := Except.ok.inj h
    subst hEq
    exact Or.inr ⟨rfl, rfl, hBody⟩

private theorem filterMap_id_reverse {α : Type} (l : List (Option α)) :
    l.reverse.filterMap _root_.id = (l.filterMap _root_.id).reverse := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [List.filterMap_append, ih]

private theorem filter_isSome_length {α : Type} (l : List (Option α)) :
    ((l.map Option.isSome).filter _root_.id).length =
      (l.filterMap _root_.id).length := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [ih]

private theorem any_isSome_false_filterMap {α : Type}
    (l : List (Option α))
    (h : (l.map Option.isSome).any _root_.id = false) :
    l.filterMap _root_.id = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => exact ih (by simpa using h)
    | some _ => simp at h

private theorem paramsErasedEnv_spec {prog : CProgram} {ps : List CParam}
    {env : List (Option RTy)} {tys : List RTy}
    (h : ParamsErasedEnv prog ps env tys) :
    env.filterMap _root_.id = tys ∧
      env.reverse.map Option.isSome =
        (ps.map (fun p => !isErased prog.caps p.mult p.ty)).reverse := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | consErased hEr _ ih => exact ⟨ih.1, by simp [ih.2, hEr]⟩
  | consKept hKept _ ih => exact ⟨congrArg (_ :: ·) ih.1, by simp [ih.2, hKept]⟩

private theorem eraseVarAux_lookup {origIx ix kept : Nat}
    {env : List (Option RTy)} {ty : RTy} {rIx : Nat}
    (hGet : env[ix]? = some (some ty))
    (hEr : eraseVarAux origIx ix kept (env.map Option.isSome) = .ok rIx) :
    kept ≤ rIx ∧ (env.filterMap _root_.id)[rIx - kept]? = some ty := by
  induction env generalizing ix kept with
  | nil => simp at hGet
  | cons x rest ih =>
    cases ix with
    | zero =>
      simp at hGet
      subst hGet
      simp [eraseVarAux] at hEr
      subst hEr
      simp
    | succ ix' =>
      simp only [List.getElem?_cons_succ] at hGet
      simp only [List.map_cons, eraseVarAux] at hEr
      cases x with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hEr
        simpa using ih hGet hEr
      | some t' =>
        simp only [Option.isSome_some, ↓reduceIte] at hEr
        obtain ⟨hLe, hLook⟩ := ih hGet hEr
        refine ⟨by omega, ?_⟩
        have hSub : rIx - kept = (rIx - (kept + 1)) + 1 := by omega
        simp only [List.filterMap_cons, id_eq, hSub, List.getElem?_cons_succ]
        exact hLook

private theorem collectAppSpine_pure {t : Term} {acc : List Term}
    (ht : CorePureTerm t)
    (hAcc : ∀ a ∈ acc, CorePureTerm a) :
    CorePureTerm (collectAppSpine t acc).1 ∧
      ∀ a ∈ (collectAppSpine t acc).2, CorePureTerm a :=
  match t with
  | .app fn arg => by
    cases ht with
    | app hFn hArg =>
      simp only [collectAppSpine]
      exact collectAppSpine_pure hFn fun a ha =>
        (List.mem_cons.mp ha).elim (fun h => h ▸ hArg) (hAcc a)
  | .ann f ty => by
    cases ht with
    | ann hF _ =>
      have _hTy : 0 < termSize ty := termSize_pos ty
      simp only [collectAppSpine]
      exact collectAppSpine_pure hF hAcc
  | .space _ | .cap | .intTy _ | .unitTy | .unitLit | .unitRec _ _ _
  | .boolTy | .boolLit _ | .boolRec _ _ _ _ | .neverTy | .neverRec _ _
  | .trapAbort _ _ | .capRef _ | .pi _ _ _ _ | .lam _ | .var _ | .defRef _
  | .letIn _ _ _ _ | .intLit _ | .primBin _ _ _ _
  | .tupleTy _ | .tupleLit _ | .tupleProj _ _ _ | .refineTy _ _
  | .baseOf _ | .refineMk _ _ | .unrefine _ | .proofOf _
  | .liftTy _ _ | .lift _ | .lower _
  | .prop | .propTrue | .propAnd _ _ | .predOf _ _ | .propAndIntro _ _
  | .propWeaken _ _ | .liaProof _ _ _ _ | .intEqSubst _ _ _ _ _ _
  | .isTrue _ | .trueIntro | .falseElim _
  | .divUnchecked _ _ _ _ _ _ | .recCall _ _ _ =>
    ⟨ht, hAcc⟩
termination_by termSize t
decreasing_by all_goals (dsimp only [termSize]; omega)

private theorem eraseBinOp_int {op : CoreBinOp} (ty : IntType)
    (hInt : IsIntBinOp op) :
    binOpRetTy ty (eraseBinOp op) = .int ty := by
  cases hInt <;> rfl

private theorem eraseDivOp_int (op : CoreDivOp) (ty : IntType) :
    binOpRetTy ty (eraseDivOp op) = .int ty := by
  cases op <;> rfl

private theorem eraseBinOp_cmp {op : CoreBinOp} (ty : IntType)
    (hCmp : IsCmpBinOp op) :
    binOpRetTy ty (eraseBinOp op) = .bool := by
  cases hCmp <;> rfl

private theorem eraseBinOp_pure (op : CoreBinOp) :
    IsPureRBinOp (eraseBinOp op) := by
  cases op <;> constructor

private theorem getElem?_some_lt {α : Type} {arr : Array α} {i : Nat} {x : α}
    (h : arr[i]? = some x) : i < arr.size := by
  cases hLt : decide (i < arr.size) with
  | true => exact of_decide_eq_true hLt
  | false =>
    have hGe : arr.size ≤ i := Nat.le_of_not_lt (of_decide_eq_false hLt)
    simp [Array.getElem?_eq_none hGe] at h

private theorem getElem_of_getElem? {α : Type} {arr : Array α} {i : Nat}
    {x : α} (h : arr[i]? = some x) :
    ∃ hi : i < arr.size, arr[i]'hi = x :=
  have hi := getElem?_some_lt h
  ⟨hi, Option.some.inj (by rw [← Array.getElem?_eq_getElem hi, h])⟩

private theorem mult_ne_zero_beq {m : Mult} (h : m ≠ .zero) :
    (m == .zero) = false ∧ (m != .zero) = true := by
  cases m with
  | zero => exact absurd rfl h
  | one | many => simp [BEq.beq, bne]

private theorem mult_zero_beq :
    (Mult.zero == Mult.zero) = true ∧ (Mult.zero != Mult.zero) = false :=
  ⟨rfl, rfl⟩

private theorem wrapTupleProjGo_hasType {sigs : Array FuncSig}
    {bound : Nat} {env : List RTy} {ix : Nat} {re : RExpr}
    {ty shiftedTy : RTy}
    (hRe : ExprHasType sigs bound env re ty)
    (hShift : shiftTupleRTy ix ty = some shiftedTy) :
    ExprHasType sigs bound env (wrapTupleProj.go ix re) shiftedTy := by
  induction ix generalizing re ty with
  | zero =>
    simp only [shiftTupleRTy, Option.some.injEq] at hShift
    subst hShift
    simpa [wrapTupleProj.go] using hRe
  | succ ix' ih =>
    cases ty with
    | pair a b =>
      simp only [shiftTupleRTy] at hShift
      simpa [wrapTupleProj.go] using ih (.snd hRe) hShift
    | _ => simp [shiftTupleRTy] at hShift

private theorem wrapTupleProj_hasType {sigs : Array FuncSig}
    {bound : Nat} {env : List RTy} {ix arity : Nat} {re : RExpr}
    {tupTy elemTy : RTy}
    (hRe : ExprHasType sigs bound env re tupTy)
    (hProj : wrapTupleProjRTy ix arity tupTy = some elemTy) :
    ExprHasType sigs bound env (wrapTupleProj ix arity re) elemTy := by
  unfold wrapTupleProjRTy at hProj
  cases hShift : shiftTupleRTy ix tupTy with
  | none => simp [hShift] at hProj
  | some shifted =>
    simp only [hShift] at hProj
    have hShifted := wrapTupleProjGo_hasType hRe hShift
    unfold wrapTupleProj
    split at hProj <;> rename_i hLt
    · simp only [hLt, ↓reduceIte]
      cases shifted with
      | pair a b =>
        simp only [Option.some.injEq] at hProj
        subst hProj
        exact .fst hShifted
      | _ => simp at hProj
    · simp only [hLt, ↓reduceIte]
      simp only [Option.some.injEq] at hProj
      subst hProj
      exact hShifted

mutual
  private theorem eraseExpr_hasType {prog : CProgram} {sigs : Array FuncSig}
      {bound : Nat} {paramMasks : Array (List Bool)}
      (hMasks : buildParamMasks prog = .ok paramMasks)
      {env : List (Option RTy)} {t : Term} {ty : RTy} {re : RExpr}
      (hTyped : CoreErasedTyped prog sigs env t ty)
      (hEr : eraseExpr prog bound paramMasks (env.map Option.isSome) t =
        .ok re) :
      ExprHasType sigs bound (env.filterMap _root_.id) re ty := by
    generalize hTerm : t = t0 at hTyped hEr
    cases hTyped with
    | var hGet =>
      unfold eraseExpr at hEr
      unpack_bind hEr => rIx, hVar
      obtain ⟨_, hLook⟩ := eraseVarAux_lookup hGet hVar
      simp only [Nat.sub_zero] at hLook
      finish_ok hEr (.var hLook)
    | letErased hErased hBody =>
      unfold eraseExpr at hEr
      unpack_bind hEr => erased, hChk
      have hEq : erased = true := by rw [checkErased_ok hChk, hErased]
      subst hEq
      simp only [↓reduceIte] at hEr
      simpa using eraseExpr_hasType hMasks hBody hEr
    | letKept hKept hVal hBody =>
      unfold eraseExpr at hEr
      unpack_bind hEr => erased, hChk
      have hEq : erased = false := by rw [checkErased_ok hChk, hKept]
      subst hEq
      simp only [Bool.false_eq_true, ↓reduceIte] at hEr
      unpack_bind hEr => rVal, hValEr
      unpack_bind hEr => rBody, hBodyEr
      finish_ok hEr (.letIn (eraseExpr_hasType hMasks hVal hValEr)
        (by simpa using eraseExpr_hasType hMasks hBody hBodyEr))
    | intLit v => simp only [eraseExpr] at hEr; finish_ok hEr (.int v)
    | unitLit => simp only [eraseExpr] at hEr; finish_ok hEr .unit
    | boolLit b => simp only [eraseExpr] at hEr; finish_ok hEr (.bool b)
    | unitRec hScrut hBody =>
      unfold eraseExpr at hEr
      unpack_bind hEr => rs, hScrutEr
      unpack_bind hEr => rb, hBodyEr
      finish_ok hEr (.seq (eraseExpr_hasType hMasks hScrut hScrutEr)
        (eraseExpr_hasType hMasks hBody hBodyEr))
    | boolRec hScrut hThen hElse =>
      unfold eraseExpr at hEr
      unpack_bind hEr => rc, hScrutEr
      unpack_bind hEr => rt, hThenEr
      unpack_bind hEr => re', hElseEr
      finish_ok hEr (.ifElse (eraseExpr_hasType hMasks hScrut hScrutEr)
        (by simpa using eraseExpr_hasType hMasks hThen hThenEr)
        (by simpa using eraseExpr_hasType hMasks hElse hElseEr))
    | neverRec hInner | ann hInner | refineMk hInner | unrefine hInner
    | lift hInner | lower hInner =>
      unfold eraseExpr at hEr; exact eraseExpr_hasType hMasks hInner hEr
    | trapAbort reason _ ty =>
      simp only [eraseExpr] at hEr
      finish_ok hEr (.trap (eraseTrapReason reason) ty)
    | @primBinInt _ op ty l r hOp hL hR
    | @primBinCmp _ op ty l r hOp hL hR =>
      unfold eraseExpr at hEr
      unpack_bind hEr => rl, hLEr
      unpack_bind hEr => rr, hREr
      finish_ok hEr (by
        first
          | rw [← eraseBinOp_int ty hOp]
          | rw [← eraseBinOp_cmp ty hOp]
        exact .bin (eraseExpr_hasType hMasks hL hLEr)
          (eraseExpr_hasType hMasks hR hREr))
    | @app _ fn arg targetId d args hDef hNotType hSig hSpine hArgs =>
      have hb := collectAppSpine_bound fn [arg]
      have hS1 : (collectAppSpine fn [arg]).1 = .defRef targetId :=
        congrArg Prod.fst hSpine
      have hS2 : (collectAppSpine fn [arg]).2 = args :=
        congrArg Prod.snd hSpine
      have _hPos : 2 * termListSize args + 1 < 2 * termSize (.app fn arg) := by
        rw [← hS2]
        simp only [termListSize, termSize] at hb ⊢
        omega
      obtain ⟨hTargetLt, hDefEq⟩ := getElem_of_getElem? hDef
      have hMaskAt := (buildParamMasks_ok hMasks).2 targetId hTargetLt
      rw [hDefEq, hNotType] at hMaskAt
      simp only [Bool.false_eq_true, ↓reduceIte] at hMaskAt
      unfold eraseExpr at hEr
      dsimp only at hEr
      rw [hS1, hS2] at hEr
      dsimp only at hEr
      rw [hDef, hMaskAt] at hEr
      dsimp only at hEr
      simp only [hNotType, Bool.false_eq_true, ↓reduceIte] at hEr
      unpack_guard dite_ok_err hEr => hBound
      unpack_guard ite_bool_ok_err hEr => hLen
      unpack_bind hEr => rArgs, hArgsEr
      have hFwd : (keptMask prog d).reverse =
          d.params.map (fun p => !isErased prog.caps p.mult p.ty) := by
        simp [keptMask]
      finish_ok hEr (.call (Nat.le_of_lt hBound) hSig
        (eraseArgsByMask_hasType hMasks hArgs hFwd hArgsEr))
    | @defRef _ targetId d hDef hNotType hSig _ hSigParams =>
      unfold eraseExpr at hEr
      rw [hDef] at hEr
      simp only [hNotType, Bool.false_eq_true, ↓reduceIte] at hEr
      unpack_guard dite_ok_err hEr => hBound
      unpack_guard ite_bool_ok_err hEr => hEmpty
      finish_ok hEr (.call (Nat.le_of_lt hBound) hSig
        (by rw [hSigParams]; exact .nil))
    | @recCall _ defId args decProof d hDef hNotType hSig hArgs =>
      obtain ⟨hDefLt, hDefEq⟩ := getElem_of_getElem? hDef
      have hMaskAt := (buildParamMasks_ok hMasks).2 defId hDefLt
      rw [hDefEq, hNotType] at hMaskAt
      simp only [Bool.false_eq_true, ↓reduceIte] at hMaskAt
      unfold eraseExpr at hEr
      by_cases hNe : (defId != bound) = true
      · simp [hNe] at hEr
      · have hEqBound : defId = bound := by
          simpa [bne_iff_ne, ne_eq] using hNe
        simp only [hNe, Bool.false_eq_true, ↓reduceIte, hDef, hMaskAt] at hEr
        simp only [hNotType, Bool.false_eq_true, ↓reduceIte] at hEr
        unpack_guard ite_bool_ok_err hEr => hLen
        unpack_bind hEr => rArgs, hArgsEr
        have hFwd : (keptMask prog d).reverse =
            d.params.map (fun p => !isErased prog.caps p.mult p.ty) := by
          simp [keptMask]
        finish_ok hEr (.call (Nat.le_of_eq hEqBound) hSig
          (eraseArgsByMask_hasType hMasks hArgs hFwd hArgsEr))
    | @tupleLit _ es _ hTup =>
      unfold eraseExpr at hEr
      exact eraseTupleElems_hasType hMasks hTup hEr
    | @tupleProj _ ix arity tuple _ _ hAr hIx hTup hProj =>
      unfold eraseExpr at hEr
      have hCond : (arity < 2 || decide (ix ≥ arity)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
        exact ⟨by omega, by omega⟩
      simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hEr
      unpack_bind hEr => rt, hTEr
      finish_ok hEr (wrapTupleProj_hasType
        (eraseExpr_hasType hMasks hTup hTEr) hProj)
    | @divUnchecked _ op ty _ _ _ _ hL hR =>
      unfold eraseExpr at hEr
      unpack_bind hEr => rl, hLEr
      unpack_bind hEr => rr, hREr
      finish_ok hEr (by
        rw [← eraseDivOp_int op ty]
        exact .bin (eraseExpr_hasType hMasks hL hLEr)
          (eraseExpr_hasType hMasks hR hREr))
  termination_by 2 * termSize t
  decreasing_by
    all_goals
      (try rw [hTerm])
      (try dsimp only [termSize, termListSize] at *)
      omega

  private theorem eraseTupleElems_hasType {prog : CProgram}
      {sigs : Array FuncSig} {bound : Nat} {paramMasks : Array (List Bool)}
      (hMasks : buildParamMasks prog = .ok paramMasks)
      {env : List (Option RTy)} {es : List Term} {rty : RTy} {re : RExpr}
      (hTup : CoreErasedTuple prog sigs env es rty)
      (hEr : eraseTupleElems prog bound paramMasks (env.map Option.isSome) es =
        .ok re) :
      ExprHasType sigs bound (env.filterMap _root_.id) re rty := by
    generalize hEsEq : es = es0 at hTup hEr
    cases hTup with
    | pair hA hB =>
      unfold eraseTupleElems at hEr
      unpack_bind hEr => ra, hAEr
      unpack_bind hEr => rb, hBEr
      finish_ok hEr (.pair (eraseExpr_hasType hMasks hA hAEr)
        (eraseExpr_hasType hMasks hB hBEr))
    | @cons _ a b c rest _ _ hA hRest =>
      have _hA : 0 < termSize a := termSize_pos a
      unfold eraseTupleElems at hEr
      unpack_bind hEr => ra, hAEr
      unpack_bind hEr => rRest, hRestEr
      finish_ok hEr (.pair (eraseExpr_hasType hMasks hA hAEr)
        (eraseTupleElems_hasType hMasks hRest hRestEr))
  termination_by 2 * termListSize es + 1
  decreasing_by
    all_goals
      (try rw [hEsEq])
      (try dsimp only [termListSize] at *)
      omega

  private theorem eraseArgsByMask_hasType {prog : CProgram}
      {sigs : Array FuncSig} {bound : Nat} {paramMasks : Array (List Bool)}
      (hMasks : buildParamMasks prog = .ok paramMasks)
      {env : List (Option RTy)} {params : List CParam}
      {args : List Term} {tys : List RTy} {fwdMask : List Bool}
      {rArgs : List RExpr}
      (hArgs : CoreErasedArgs prog sigs env params args tys)
      (hFwd : fwdMask = params.map (fun p => !isErased prog.caps p.mult p.ty))
      (hEr : eraseArgsByMask prog bound paramMasks (env.map Option.isSome)
        fwdMask args = .ok rArgs) :
      ArgsHasType sigs bound (env.filterMap _root_.id) rArgs tys := by
    generalize hArgsEq : args = args0 at hArgs hEr
    cases hArgs with
    | nil =>
      subst hFwd
      simp only [List.map_nil, eraseArgsByMask] at hEr
      finish_ok hEr .nil
    | @consErased _ p ps a as tys hErased hRest =>
      have _hPos : 0 < termSize a := termSize_pos a
      subst hFwd
      simp only [List.map_cons, hErased, Bool.not_true, eraseArgsByMask,
        Bool.false_eq_true, ↓reduceIte] at hEr
      exact eraseArgsByMask_hasType hMasks hRest rfl hEr
    | @consKept _ p ps a as ty tys hKept hA hRest =>
      have _hPos : 0 < termSize a := termSize_pos a
      subst hFwd
      simp only [List.map_cons, hKept, Bool.not_false, eraseArgsByMask,
        ↓reduceIte] at hEr
      unpack_bind hEr => ra, hAEr
      unpack_bind hEr => rest, hRestEr
      finish_ok hEr (.cons (eraseExpr_hasType hMasks hA hAEr)
        (eraseArgsByMask_hasType hMasks hRest rfl hRestEr))
  termination_by 2 * termListSize args + 1
  decreasing_by
    all_goals
      (try rw [hArgsEq])
      (try dsimp only [termListSize] at *)
      omega
end

private theorem eraseProgram_ok {prog : CProgram} {rProg : RProgram}
    (hErase : eraseProgram prog = .ok rProg) :
    ∃ (mainDef : CDef) (mainMask : List Bool)
      (paramMasks : Array (List Bool)) (funcs : Array RFunc),
      prog.defs[prog.mainId]? = some mainDef ∧
      buildParamMask prog.caps mainDef.params = .ok mainMask ∧
      mainMask.any _root_.id = false ∧
      mainDef.params.any (fun p => p.mult == .zero) = false ∧
      buildParamMasks prog = .ok paramMasks ∧
      eraseDefsAux prog paramMasks 0 #[] = .ok funcs ∧
      rProg = { funcs := funcs, mainId := prog.mainId } := by
  unfold eraseProgram at hErase
  cases hMainDef : prog.defs[prog.mainId]? with
  | none => simp [hMainDef] at hErase
  | some mainDef =>
    simp only [hMainDef] at hErase
    unpack_bind hErase => mainMask, hMask
    unpack_guard ite_bool_err_ok hErase => hAnyFalse
    unpack_guard ite_bool_err_ok hErase => hZeroFalse
    unpack_bind hErase => paramMasks, hMasks
    unpack_bind hErase => funcs, hAux
    finish_ok hErase
      ⟨mainDef, mainMask, paramMasks, funcs, rfl, hMask, hAnyFalse, hZeroFalse,
        hMasks, hAux, rfl⟩

/-- Well-formedness of erased runtime programs; arity and call-bound
    constraints (`targetId ≤ fid`) are established directly by
    `eraseProgram`. -/
public theorem eraseProgram_wellFormed {prog : CProgram} {rProg : RProgram}
    (hTyped : CoreErasedProg prog)
    (hErase : eraseProgram prog = .ok rProg) :
    WellFormed rProg := by
  obtain ⟨sigs, hProg⟩ := hTyped
  obtain ⟨mainDef, mainMask, paramMasks, funcs, hMainDef, hMask, hAnyFalse, _,
    hMasks, hAux, hEq⟩ := eraseProgram_ok hErase
  subst hEq
  have hMaskEq := buildParamMask_ok hMask
  obtain ⟨hSize, _, hElem⟩ :=
    eraseDefsAux_ok prog paramMasks prog.defs.size 0 #[] funcs rfl rfl
      (Nat.zero_le _) hAux
  obtain ⟨hMainLt, hMainEq⟩ := getElem_of_getElem? hMainDef
  have hSigsSize : funcs.size = sigs.size := by rw [hSize, hProg.size_eq]
  refine .intro sigs
    { size_eq := hSigsSize
      main_lt := by simpa [hSize] using hMainLt
      main_params := ?_
      funcs_typed := ?_ }
  · rcases hProg.defs_typed prog.mainId hMainLt with
      ⟨_, hMainSig⟩ | ⟨_, mainEnv, hMainParams, _⟩
    · rw [hMainSig]
    · obtain ⟨hMainFilter, hMainMask⟩ := paramsErasedEnv_spec hMainParams
      rw [← hMainEq, ← hMainMask] at hMaskEq
      rw [hMaskEq] at hAnyFalse
      rw [← hMainFilter]
      have hRev := any_isSome_false_filterMap mainEnv.reverse hAnyFalse
      rw [filterMap_id_reverse, List.reverse_eq_nil_iff] at hRev
      exact hRev
  · intro fid hFid
    have hFidDefs : fid < prog.defs.size := by simpa [hSize] using hFid
    obtain ⟨rf, hErDef, hRfGet⟩ := hElem fid (Nat.zero_le _) hFidDefs
    have hFuncsEq : funcs[fid] = rf :=
      Option.some.inj (by rw [← Array.getElem?_eq_getElem hFid, hRfGet])
    rcases eraseDef_ok hMasks hFidDefs hErDef with
      ⟨hRetZero, hRfEq⟩ | ⟨hRetNe, hRfArity, hRfBody⟩
    · rcases hProg.defs_typed fid hFidDefs with
        ⟨_, hSigEq⟩ | ⟨hNotZero, _⟩
      · refine
          { arity_eq := by rw [hFuncsEq, hRfEq, hSigEq]; rfl
            body_typed := by rw [hFuncsEq, hRfEq, hSigEq]; exact .unit }
      · simp [hRetZero] at hNotZero
    · rcases hProg.defs_typed fid hFidDefs with
        ⟨hRetZero, _⟩ | ⟨_, paramEnv, hParamEnv, hBodyTyped⟩
      · simp [hRetZero] at hRetNe
      · obtain ⟨hFilter, hParamMask⟩ := paramsErasedEnv_spec hParamEnv
        have hMaskEq' : keptMask prog prog.defs[fid] =
            paramEnv.reverse.map Option.isSome := by
          simpa [keptMask] using hParamMask.symm
        refine
          { arity_eq := ?_
            body_typed := ?_ }
        · rw [hFuncsEq, hRfArity, hMaskEq', filter_isSome_length,
            filterMap_id_reverse, List.length_reverse, hFilter]
        · rw [hFuncsEq, ← hFilter, ← filterMap_id_reverse]
          rw [hMaskEq'] at hRfBody
          exact eraseExpr_hasType hMasks hBodyTyped hRfBody

/-- Derives `rProg.mainId < rProg.funcs.size` from successful erasure. -/
public theorem eraseProgram_main_lt {prog : CProgram} {rProg : RProgram}
    (hErase : eraseProgram prog = .ok rProg) :
    rProg.mainId < rProg.funcs.size := by
  obtain ⟨_, _, paramMasks, funcs, hMainDef, _, _, _, _, hAux, hEq⟩ :=
    eraseProgram_ok hErase
  subst hEq
  obtain ⟨hSize, _, _⟩ :=
    eraseDefsAux_ok prog paramMasks prog.defs.size 0 #[] funcs rfl rfl
      (Nat.zero_le _) hAux
  simpa [hSize] using getElem?_some_lt hMainDef

/-- Composes erasure well-formedness with `Proof.Runtime.eval_correct`. -/
public theorem eraseProgram_eval_correct {prog : CProgram} {rProg : RProgram}
    (hTyped : CoreErasedProg prog)
    (hErase : eraseProgram prog = .ok rProg)
    (res : Except Trap Value) :
    (∃ n, Fun.Runtime.evalFuel n rProg = some res) ↔
      Steps rProg (initState rProg (eraseProgram_main_lt hErase))
        (finalState res) :=
  eval_correct (eraseProgram_wellFormed hTyped hErase)
    (eraseProgram_main_lt hErase) res

private theorem wrapTupleProjGo_trapFree {ix : Nat} {re : RExpr}
    (hRe : RuntimeTrapFree re) :
    RuntimeTrapFree (wrapTupleProj.go ix re) := by
  induction ix generalizing re with
  | zero => simpa [wrapTupleProj.go] using hRe
  | succ ix' ih => simpa [wrapTupleProj.go] using ih (.snd hRe)

private theorem wrapTupleProj_trapFree {ix arity : Nat} {re : RExpr}
    (hRe : RuntimeTrapFree re) :
    RuntimeTrapFree (wrapTupleProj ix arity re) := by
  unfold wrapTupleProj
  split
  · exact .fst (wrapTupleProjGo_trapFree hRe)
  · exact wrapTupleProjGo_trapFree hRe

mutual
  private theorem eraseExpr_trapFree {prog : CProgram} {bound : Nat}
      {paramMasks : Array (List Bool)} {mask : List Bool}
      {t : Term} {re : RExpr}
      (hPure : CorePureTerm t)
      (hEr : eraseExpr prog bound paramMasks mask t = .ok re) :
      RuntimeTrapFree re := by
    generalize hTerm : t = t0 at hPure hEr
    cases hPure with
    | var ix =>
      unfold eraseExpr at hEr
      unpack_bind hEr => rIx, hVar
      finish_ok hEr (.var rIx)
    | letIn _ hValPure hBodyPure =>
      unfold eraseExpr at hEr
      unpack_bind hEr => erased, hChk
      cases erased with
      | true =>
        simp only [↓reduceIte] at hEr
        exact eraseExpr_trapFree hBodyPure hEr
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hEr
        unpack_bind hEr => rVal, hValEr
        unpack_bind hEr => rBody, hBodyEr
        finish_ok hEr (.letIn (eraseExpr_trapFree hValPure hValEr)
          (eraseExpr_trapFree hBodyPure hBodyEr))
    | intLit v => simp only [eraseExpr] at hEr; finish_ok hEr (.int v)
    | unitLit => simp only [eraseExpr] at hEr; finish_ok hEr .unit
    | boolLit b => simp only [eraseExpr] at hEr; finish_ok hEr (.bool b)
    | unitRec _ hScrutPure hBodyPure =>
      unfold eraseExpr at hEr
      unpack_bind hEr => rs, hScrutEr
      unpack_bind hEr => rb, hBodyEr
      finish_ok hEr (.seq (eraseExpr_trapFree hScrutPure hScrutEr)
        (eraseExpr_trapFree hBodyPure hBodyEr))
    | boolRec _ hScrutPure hThenPure hElsePure =>
      unfold eraseExpr at hEr
      unpack_bind hEr => rc, hScrutEr
      unpack_bind hEr => rt, hThenEr
      unpack_bind hEr => re', hElseEr
      finish_ok hEr (.ifElse (eraseExpr_trapFree hScrutPure hScrutEr)
        (eraseExpr_trapFree hThenPure hThenEr)
        (eraseExpr_trapFree hElsePure hElseEr))
    | neverRec _ hInner | ann hInner _ | refineMk hInner _ | unrefine hInner
    | lift hInner | lower hInner =>
      unfold eraseExpr at hEr; exact eraseExpr_trapFree hInner hEr
    | @primBin op _ l r hLPure hRPure =>
      unfold eraseExpr at hEr
      unpack_bind hEr => rl, hLEr
      unpack_bind hEr => rr, hREr
      finish_ok hEr (.bin (eraseBinOp_pure op)
        (eraseExpr_trapFree hLPure hLEr)
        (eraseExpr_trapFree hRPure hREr))
    | @app fn arg hFnPure hArgPure =>
      have hSpinePure := collectAppSpine_pure hFnPure fun a ha =>
        (List.mem_singleton.mp ha) ▸ hArgPure
      have hb := collectAppSpine_bound fn [arg]
      have _hPos :
          2 * termListSize (collectAppSpine fn [arg]).2 + 1 <
            2 * termSize (.app fn arg) := by
        simp only [termListSize, termSize] at hb ⊢; omega
      unfold eraseExpr at hEr
      dsimp only at hEr
      cases hHead : (collectAppSpine fn [arg]).1 with
      | defRef targetId =>
        rw [hHead] at hEr
        cases hDef : prog.defs[targetId]? with
        | none => simp [hDef] at hEr
        | some d =>
          cases hMask : paramMasks[targetId]? with
          | none => simp [hDef, hMask] at hEr
          | some defMask =>
            simp only [hDef, hMask] at hEr
            unpack_guard ite_bool_err_ok hEr => hNotType
            unpack_guard dite_ok_err hEr => hBound
            unpack_guard ite_bool_ok_err hEr => hLen
            unpack_bind hEr => rArgs, hArgsEr
            finish_ok hEr
              (.call (eraseArgsByMask_trapFree hSpinePure.2 hArgsEr))
      | _ => simp [hHead] at hEr
    | defRef targetId =>
      unfold eraseExpr at hEr
      cases hDef : prog.defs[targetId]? with
      | none => simp [hDef] at hEr
      | some d =>
        simp only [hDef] at hEr
        unpack_guard ite_bool_err_ok hEr => hNotType
        unpack_guard dite_ok_err hEr => hBound
        unpack_guard ite_bool_ok_err hEr => hEmpty
        finish_ok hEr (.call fun _ hMem => by simp at hMem)
    | @recCall defId args _ hArgsPure _ =>
      unfold eraseExpr at hEr
      split at hEr
      · cases hEr
      · cases hDef : prog.defs[defId]? with
        | none => simp [hDef] at hEr
        | some d =>
          cases hMask : paramMasks[defId]? with
          | none => simp [hDef, hMask] at hEr
          | some defMask =>
            simp only [hDef, hMask] at hEr
            unpack_guard ite_bool_err_ok hEr => hNotType
            unpack_guard ite_bool_ok_err hEr => hLen
            unpack_bind hEr => rArgs, hArgsEr
            finish_ok hEr (.call (eraseArgsByMask_trapFree hArgsPure hArgsEr))
    | tupleLit hEs =>
      unfold eraseExpr at hEr
      exact eraseTupleElems_trapFree hEs hEr
    | tupleProj ix arity hT =>
      unfold eraseExpr at hEr
      unpack_guard ite_bool_err_ok hEr => hCond
      unpack_bind hEr => rt, hTEr
      finish_ok hEr (wrapTupleProj_trapFree (eraseExpr_trapFree hT hTEr))
    | space _ | cap | intTy _ | unitTy | boolTy | neverTy | capRef _
    | pi _ _ | lam _ | tupleTy _ | refineTy _ _ | baseOf _ | proofOf _
    | liftTy _ _ | prop | propTrue | propAnd _ _ | predOf _ _
    | propAndIntro _ _ | propWeaken _ _ | liaProof _ _ _ _
    | intEqSubst _ _ _ _ _ _ | isTrue _
    | trueIntro
    | falseElim _ =>
      simp [eraseExpr] at hEr
  termination_by 2 * termSize t
  decreasing_by
    all_goals
      (try rw [hTerm])
      (try dsimp only [termSize, termListSize] at *)
      omega

  private theorem eraseTupleElems_trapFree {prog : CProgram} {bound : Nat}
      {paramMasks : Array (List Bool)} {mask : List Bool}
      {es : List Term} {re : RExpr}
      (hPure : ∀ e ∈ es, CorePureTerm e)
      (hEr : eraseTupleElems prog bound paramMasks mask es = .ok re) :
      RuntimeTrapFree re := by
    match es with
    | [a, b] =>
      have hA : CorePureTerm a := hPure a (by simp)
      have hB : CorePureTerm b := hPure b (by simp)
      unfold eraseTupleElems at hEr
      unpack_bind hEr => ra, hAEr
      unpack_bind hEr => rb, hBEr
      finish_ok hEr (.pair (eraseExpr_trapFree hA hAEr)
        (eraseExpr_trapFree hB hBEr))
    | a :: b :: c :: rest =>
      have hA : CorePureTerm a := hPure a (by simp)
      have hRest : ∀ x ∈ b :: c :: rest, CorePureTerm x :=
        fun x hx => hPure x (by simp [hx])
      have _hPos : 0 < termSize a := termSize_pos a
      unfold eraseTupleElems at hEr
      unpack_bind hEr => ra, hAEr
      unpack_bind hEr => rRest, hRestEr
      finish_ok hEr (.pair (eraseExpr_trapFree hA hAEr)
        (eraseTupleElems_trapFree hRest hRestEr))
    | [] | [_] => simp [eraseTupleElems] at hEr
  termination_by 2 * termListSize es + 1
  decreasing_by
    all_goals
      (try dsimp only [termListSize] at *)
      omega

  private theorem eraseArgsByMask_trapFree {prog : CProgram} {bound : Nat}
      {paramMasks : Array (List Bool)} {mask : List Bool}
      {paramMask : List Bool} {args : List Term} {rArgs : List RExpr}
      (hPure : ∀ a ∈ args, CorePureTerm a)
      (hEr : eraseArgsByMask prog bound paramMasks mask paramMask args =
        .ok rArgs) :
      ∀ a ∈ rArgs, RuntimeTrapFree a := by
    match paramMask, args with
    | [], [] =>
      simp only [eraseArgsByMask] at hEr
      finish_ok hEr fun _ ha => by simp at ha
    | [], _ :: _ | _ :: _, [] => simp [eraseArgsByMask] at hEr
    | isKept :: ms, a :: as =>
      have hAPure : CorePureTerm a := hPure a (by simp)
      have hAsPure : ∀ x ∈ as, CorePureTerm x :=
        fun x hx => hPure x (by simp [hx])
      have _hPos : 0 < termSize a := termSize_pos a
      unfold eraseArgsByMask at hEr
      cases isKept with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hEr
        exact eraseArgsByMask_trapFree hAsPure hEr
      | true =>
        simp only [↓reduceIte] at hEr
        unpack_bind hEr => ra, hAEr
        unpack_bind hEr => rest, hRestEr
        have hEq := Except.ok.inj hEr
        subst hEq
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hMem
        · exact eraseExpr_trapFree hAPure hAEr
        · exact eraseArgsByMask_trapFree hAsPure hRestEr x hMem
  termination_by 2 * termListSize args + 1
  decreasing_by
    all_goals
      (try dsimp only [termListSize] at *)
      omega
end

/-- Pure Core TT programs erase to trap-free runtime programs. -/
public theorem eraseProgram_trapFree {prog : CProgram} {rProg : RProgram}
    (hPure : CorePure prog)
    (hErase : eraseProgram prog = .ok rProg) :
    RProgramTrapFree rProg := by
  obtain ⟨_, _, paramMasks, funcs, _, _, _, _, hMasks, hAux, hEq⟩ :=
    eraseProgram_ok hErase
  subst hEq
  obtain ⟨hSize, _, hElem⟩ :=
    eraseDefsAux_ok prog paramMasks prog.defs.size 0 #[] funcs rfl rfl
      (Nat.zero_le _) hAux
  refine ⟨fun fid hFid => ?_⟩
  have hFidDefs : fid < prog.defs.size := by simpa [hSize] using hFid
  obtain ⟨rf, hErDef, hRfGet⟩ := hElem fid (Nat.zero_le _) hFidDefs
  have hFuncsEq : funcs[fid] = rf :=
    Option.some.inj (by rw [← Array.getElem?_eq_getElem hFid, hRfGet])
  rcases eraseDef_ok hMasks hFidDefs hErDef with ⟨_, hRfEq⟩ | ⟨_, _, hRfBody⟩
  · rw [hFuncsEq, hRfEq]; exact .unit
  · rw [hFuncsEq]
    exact eraseExpr_trapFree (hPure.defs_pure fid hFidDefs) hRfBody

private inductive FrameTrapFree : Frame → Prop where
  | letBody (env : List Value) {body : RExpr} :
    RuntimeTrapFree body → FrameTrapFree (.letBody env body)
  | seqR (env : List Value) {second : RExpr} :
    RuntimeTrapFree second → FrameTrapFree (.seqR env second)
  | ifBranch (env : List Value) {thenBranch elseBranch : RExpr} :
    RuntimeTrapFree thenBranch → RuntimeTrapFree elseBranch →
    FrameTrapFree (.ifBranch env thenBranch elseBranch)
  | binLeft {op : RBinOp} (env : List Value) {right : RExpr} :
    IsPureRBinOp op → RuntimeTrapFree right →
    FrameTrapFree (.binLeft op env right)
  | binRight {op : RBinOp} (lv : Value) :
    IsPureRBinOp op → FrameTrapFree (.binRight op lv)
  | callArg (targetId : Nat) (env done : List Value) {rest : List RExpr} :
    (∀ a ∈ rest, RuntimeTrapFree a) →
    FrameTrapFree (.callArg targetId env done rest)
  | pairLeft (env : List Value) {snd : RExpr} :
    RuntimeTrapFree snd → FrameTrapFree (.pairLeft env snd)
  | pairRight (fstVal : Value) : FrameTrapFree (.pairRight fstVal)
  | fstFrame : FrameTrapFree .fstFrame
  | sndFrame : FrameTrapFree .sndFrame

private inductive StateTrapFree : State → Prop where
  | eval (env : List Value) {expr : RExpr} {k : List Frame} :
    RuntimeTrapFree expr → (∀ f ∈ k, FrameTrapFree f) →
    StateTrapFree (.eval env expr k)
  | ret (val : Value) {k : List Frame} :
    (∀ f ∈ k, FrameTrapFree f) → StateTrapFree (.ret val k)

private theorem mem_cons_all {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (hx : P x) (hxs : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact hx
  · exact hxs y h

private theorem mem_tail_all {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (h : ∀ y ∈ x :: xs, P y) : ∀ y ∈ xs, P y :=
  fun y hy => h y (List.mem_cons_of_mem x hy)

private theorem step_preserves_trapFree {rProg : RProgram}
    (hTf : RProgramTrapFree rProg) {s1 s2 : State}
    (hState : StateTrapFree s1) (hStep : Step rProg s1 s2) :
    StateTrapFree s2 := by
  cases hStep with
  | int | bool | unit | var =>
    cases hState with | eval _ _ hk => exact .ret _ hk
  | trap => cases hState with | eval _ hExpr _ => cases hExpr
  | letIn => cases hState with | eval _ hExpr hk =>
    cases hExpr with | letIn hVal hBody =>
      exact .eval _ hVal (mem_cons_all (.letBody _ hBody) hk)
  | retLetBody => cases hState with | ret _ hk =>
    cases hk _ List.mem_cons_self with | letBody _ hBody =>
      exact .eval _ hBody (mem_tail_all hk)
  | seq => cases hState with | eval _ hExpr hk =>
    cases hExpr with | seq hFirst hSecond =>
      exact .eval _ hFirst (mem_cons_all (.seqR _ hSecond) hk)
  | retSeq => cases hState with | ret _ hk =>
    cases hk _ List.mem_cons_self with | seqR _ hSecond =>
      exact .eval _ hSecond (mem_tail_all hk)
  | ifElse => cases hState with | eval _ hExpr hk =>
    cases hExpr with | ifElse hC hT hE =>
      exact .eval _ hC (mem_cons_all (.ifBranch _ hT hE) hk)
  | retIfTrue => cases hState with | ret _ hk =>
    cases hk _ List.mem_cons_self with | ifBranch _ hT _ =>
      exact .eval _ hT (mem_tail_all hk)
  | retIfFalse => cases hState with | ret _ hk =>
    cases hk _ List.mem_cons_self with | ifBranch _ _ hE =>
      exact .eval _ hE (mem_tail_all hk)
  | bin => cases hState with | eval _ hExpr hk =>
    cases hExpr with | bin hOp hL hR =>
      exact .eval _ hL (mem_cons_all (.binLeft _ hOp hR) hk)
  | retBinLeft => cases hState with | ret _ hk =>
    cases hk _ List.mem_cons_self with | binLeft _ hOp hR =>
      exact .eval _ hR (mem_cons_all (.binRight _ hOp) (mem_tail_all hk))
  | retBinWrappingAdd | retBinWrappingSub | retBinWrappingMul
  | retBinEq | retBinNe | retBinLt | retBinLe
  | retPairRight | retFst | retSnd =>
    cases hState with | ret _ hk => exact .ret _ (mem_tail_all hk)
  | retBinDivUncheckedOk | retBinDivUncheckedZero
  | retBinDivUncheckedOverflow
  | retBinRemUncheckedOk | retBinRemUncheckedZero
  | retBinRemUncheckedOverflow =>
    cases hState with | ret _ hk =>
      cases hk _ List.mem_cons_self with | binRight _ hOp => cases hOp
  | callEmpty hLt _ => cases hState with | eval _ _ hk =>
    exact .eval _ (hTf.funcs_trapFree _ hLt) hk
  | callCons _ _ => cases hState with | eval _ hExpr hk =>
    cases hExpr with | call hArgs =>
      exact .eval _ (hArgs _ List.mem_cons_self)
        (mem_cons_all (.callArg _ _ _ (mem_tail_all hArgs)) hk)
  | retCallArgNext => cases hState with | ret _ hk =>
    cases hk _ List.mem_cons_self with | callArg _ _ _ hRest =>
      exact .eval _ (hRest _ List.mem_cons_self)
        (mem_cons_all (.callArg _ _ _ (mem_tail_all hRest)) (mem_tail_all hk))
  | retCallArgDone hLt => cases hState with | ret _ hk =>
    exact .eval _ (hTf.funcs_trapFree _ hLt) (mem_tail_all hk)
  | pair => cases hState with | eval _ hExpr hk =>
    cases hExpr with | pair hA hB =>
      exact .eval _ hA (mem_cons_all (.pairLeft _ hB) hk)
  | retPairLeft => cases hState with | ret _ hk =>
    cases hk _ List.mem_cons_self with | pairLeft _ hB =>
      exact .eval _ hB (mem_cons_all (.pairRight _) (mem_tail_all hk))
  | fst => cases hState with | eval _ hExpr hk =>
    cases hExpr with | fst hP => exact .eval _ hP (mem_cons_all .fstFrame hk)
  | snd => cases hState with | eval _ hExpr hk =>
    cases hExpr with | snd hP => exact .eval _ hP (mem_cons_all .sndFrame hk)
  | trapBubble => cases hState

private theorem steps_preserves_trapFree {rProg : RProgram}
    (hTf : RProgramTrapFree rProg) {s1 s2 : State}
    (hState : StateTrapFree s1) (hSteps : Steps rProg s1 s2) :
    StateTrapFree s2 := by
  induction hSteps with
  | refl => exact hState
  | step hStep _ ih => exact ih (step_preserves_trapFree hTf hState hStep)

/-- Pure Core TT programs that erase successfully never trap in CEK
    semantics. -/
public theorem eraseProgram_pure_trap_freedom {prog : CProgram}
    {rProg : RProgram}
    (hPure : CorePure prog)
    (hErase : eraseProgram prog = .ok rProg) :
    ∀ t : Trap,
      ¬ Steps rProg (initState rProg (eraseProgram_main_lt hErase))
        (finalState (.error t)) := by
  have hTf := eraseProgram_trapFree hPure hErase
  have hMain := eraseProgram_main_lt hErase
  intro t hSteps
  have hInit : StateTrapFree (initState rProg hMain) :=
    .eval [] (hTf.funcs_trapFree rProg.mainId hMain) (fun _ hf => by simp at hf)
  cases steps_preserves_trapFree hTf hInit hSteps

end Proof.Lower
