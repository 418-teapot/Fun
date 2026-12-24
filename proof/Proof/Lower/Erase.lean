module

public import Fun.Lower.Erase
public import Proof.Runtime.Eval

namespace Proof.Lower

open Fun.Core
open Fun.Lower
open Fun.Runtime
open Proof.Runtime

/-- Primitive binary operations that are pure (never trap). -/
public inductive IsPureBinOp : CoreBinOp → Prop where
  | wrappingAdd : IsPureBinOp .wrappingAdd
  | eq : IsPureBinOp .eq
  | ne : IsPureBinOp .ne
  | lt : IsPureBinOp .lt
  | le : IsPureBinOp .le

/-- Runtime binary operations that are pure (never trap). -/
public inductive IsPureRBinOp : RBinOp → Prop where
  | wrappingAdd : IsPureRBinOp .wrappingAdd
  | eq : IsPureRBinOp .eq
  | ne : IsPureRBinOp .ne
  | lt : IsPureRBinOp .lt
  | le : IsPureRBinOp .le

/-- Primitive binary operations returning `u64`. -/
public inductive IsU64BinOp : CoreBinOp → Prop where
  | wrappingAdd : IsU64BinOp .wrappingAdd
  | checkedAdd : IsU64BinOp .checkedAdd
  | checkedDiv : IsU64BinOp .checkedDiv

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
  | u64Ty : CoreNoCapTerm .u64Ty
  | capRef (capId : Nat) : CoreNoCapTerm (.capRef capId)
  | pi {k : PiKind} {m : Mult} {dom cod : Term} :
    CoreNoCapTerm dom → CoreNoCapTerm cod →
    CoreNoCapTerm (.pi k m dom cod)
  | lam {body : Term} :
    CoreNoCapTerm body → CoreNoCapTerm (.lam body)
  | app {fn arg : Term} :
    CoreNoCapTerm fn → CoreNoCapTerm arg → CoreNoCapTerm (.app fn arg)
  | var (ix : Nat) : CoreNoCapTerm (.var ix)
  | defRef (targetId : Nat) : CoreNoCapTerm (.defRef targetId)
  | letIn {m : Mult} {ty val body : Term} :
    CoreNoCapTerm ty → CoreNoCapTerm val → CoreNoCapTerm body →
    CoreNoCapTerm (.letIn m ty val body)
  | u64Lit (v : BitVec 64) : CoreNoCapTerm (.u64Lit v)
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
    CoreNoCapTerm term → CoreNoCapTerm ty →
    CoreNoCapTerm (.ann term ty)
  | primBinNone {op : CoreBinOp} {l r : Term} :
    IsPureBinOp op → CoreNoCapTerm l → CoreNoCapTerm r →
    CoreNoCapTerm (.primBin op l r none)
  | sigma {m1 m2 : Mult} {fstTy sndTy : Term} :
    CoreNoCapTerm fstTy → CoreNoCapTerm sndTy →
    CoreNoCapTerm (.sigma m1 m2 fstTy sndTy)
  | pair {m1 m2 : Mult} {fst snd : Term} :
    CoreNoCapTerm fst → CoreNoCapTerm snd →
    CoreNoCapTerm (.pair m1 m2 fst snd)
  | fst {m1 m2 : Mult} {p : Term} :
    CoreNoCapTerm p → CoreNoCapTerm (.fst m1 m2 p)
  | snd {m1 m2 : Mult} {p : Term} :
    CoreNoCapTerm p → CoreNoCapTerm (.snd m1 m2 p)
  | liftTy (delta : Nat) {ty : Term} :
    CoreNoCapTerm ty → CoreNoCapTerm (.liftTy delta ty)
  | lift {val : Term} :
    CoreNoCapTerm val → CoreNoCapTerm (.lift val)
  | lower {val : Term} :
    CoreNoCapTerm val → CoreNoCapTerm (.lower val)
  | prop : CoreNoCapTerm .prop
  | isTrue {c : Term} :
    CoreNoCapTerm c → CoreNoCapTerm (.isTrue c)
  | trueIntro : CoreNoCapTerm .trueIntro
  | divUnchecked {l r p : Term} :
    CoreNoCapTerm l → CoreNoCapTerm r → CoreNoCapTerm p →
    CoreNoCapTerm (.divUnchecked l r p)

/-- Syntactic check that a term contains no `.divUnchecked` nodes. -/
@[expose] public def noDivUnchecked : Term → Bool
  | .space _ | .cap | .u64Ty | .unitTy | .unitLit | .boolTy | .boolLit _
  | .neverTy | .capRef _ | .var _ | .defRef _ | .u64Lit _
  | .prop | .trueIntro => true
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
  | .primBin _ l r c =>
    noDivUnchecked l && noDivUnchecked r &&
      (match c with | none => true | some x => noDivUnchecked x)
  | .sigma _ _ a b => noDivUnchecked a && noDivUnchecked b
  | .pair _ _ a b => noDivUnchecked a && noDivUnchecked b
  | .fst _ _ p => noDivUnchecked p
  | .snd _ _ p => noDivUnchecked p
  | .liftTy _ ty => noDivUnchecked ty
  | .lift v => noDivUnchecked v
  | .lower v => noDivUnchecked v
  | .isTrue c => noDivUnchecked c
  | .divUnchecked _ _ _ => false

/-- Pure Core term: every primitive binary operation is pure with
    `capArg = none` and no `.divUnchecked` nodes occur. -/
public inductive CorePureTerm : Term → Prop where
  | space (lvl : Nat) : CorePureTerm (.space lvl)
  | cap : CorePureTerm .cap
  | u64Ty : CorePureTerm .u64Ty
  | capRef (capId : Nat) : CorePureTerm (.capRef capId)
  | pi {k : PiKind} {m : Mult} {dom cod : Term} :
    CorePureTerm dom → CorePureTerm cod →
    CorePureTerm (.pi k m dom cod)
  | lam {body : Term} :
    CorePureTerm body → CorePureTerm (.lam body)
  | app {fn arg : Term} :
    CorePureTerm fn → CorePureTerm arg → CorePureTerm (.app fn arg)
  | var (ix : Nat) : CorePureTerm (.var ix)
  | defRef (targetId : Nat) : CorePureTerm (.defRef targetId)
  | letIn {m : Mult} {ty val body : Term} :
    CorePureTerm ty → CorePureTerm val → CorePureTerm body →
    CorePureTerm (.letIn m ty val body)
  | u64Lit (v : BitVec 64) : CorePureTerm (.u64Lit v)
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
    CorePureTerm term → CorePureTerm ty →
    CorePureTerm (.ann term ty)
  | primBinNone {op : CoreBinOp} {l r : Term} :
    IsPureBinOp op → CorePureTerm l → CorePureTerm r →
    CorePureTerm (.primBin op l r none)
  | sigma {m1 m2 : Mult} {fstTy sndTy : Term} :
    CorePureTerm fstTy → CorePureTerm sndTy →
    CorePureTerm (.sigma m1 m2 fstTy sndTy)
  | pair {m1 m2 : Mult} {fst snd : Term} :
    CorePureTerm fst → CorePureTerm snd →
    CorePureTerm (.pair m1 m2 fst snd)
  | fst {m1 m2 : Mult} {p : Term} :
    CorePureTerm p → CorePureTerm (.fst m1 m2 p)
  | snd {m1 m2 : Mult} {p : Term} :
    CorePureTerm p → CorePureTerm (.snd m1 m2 p)
  | liftTy (delta : Nat) {ty : Term} :
    CorePureTerm ty → CorePureTerm (.liftTy delta ty)
  | lift {val : Term} :
    CorePureTerm val → CorePureTerm (.lift val)
  | lower {val : Term} :
    CorePureTerm val → CorePureTerm (.lower val)
  | prop : CorePureTerm .prop
  | isTrue {c : Term} :
    CorePureTerm c → CorePureTerm (.isTrue c)
  | trueIntro : CorePureTerm .trueIntro

/-- A `CoreNoCapTerm` without `.divUnchecked` is a `CorePureTerm`. -/
public theorem coreNoCapTerm_noDivUnchecked_is_corePureTerm {t : Term}
    (hNoCap : CoreNoCapTerm t) (hNoDiv : noDivUnchecked t = true) :
    CorePureTerm t := by
  induction hNoCap with
  | space lvl => exact .space lvl
  | cap => exact .cap
  | u64Ty => exact .u64Ty
  | capRef id => exact .capRef id
  | pi _ _ ihD ihC =>
    simp only [noDivUnchecked, Bool.and_eq_true] at hNoDiv
    exact .pi (ihD hNoDiv.1) (ihC hNoDiv.2)
  | lam _ ihB =>
    simp only [noDivUnchecked] at hNoDiv
    exact .lam (ihB hNoDiv)
  | app _ _ ihF ihA =>
    simp only [noDivUnchecked, Bool.and_eq_true] at hNoDiv
    exact .app (ihF hNoDiv.1) (ihA hNoDiv.2)
  | var ix => exact .var ix
  | defRef id => exact .defRef id
  | letIn _ _ _ ihT ihV ihB =>
    simp only [noDivUnchecked, Bool.and_eq_true] at hNoDiv
    exact .letIn (ihT hNoDiv.1.1) (ihV hNoDiv.1.2) (ihB hNoDiv.2)
  | u64Lit v => exact .u64Lit v
  | unitTy => exact .unitTy
  | unitLit => exact .unitLit
  | unitRec _ _ _ ihM ihS ihB =>
    simp only [noDivUnchecked, Bool.and_eq_true] at hNoDiv
    exact .unitRec (ihM hNoDiv.1.1) (ihS hNoDiv.1.2) (ihB hNoDiv.2)
  | boolTy => exact .boolTy
  | boolLit b => exact .boolLit b
  | boolRec _ _ _ _ ihM ihS ihT ihE =>
    simp only [noDivUnchecked, Bool.and_eq_true] at hNoDiv
    exact .boolRec (ihM hNoDiv.1.1.1) (ihS hNoDiv.1.1.2)
      (ihT hNoDiv.1.2) (ihE hNoDiv.2)
  | neverTy => exact .neverTy
  | neverRec _ _ ihM ihS =>
    simp only [noDivUnchecked, Bool.and_eq_true] at hNoDiv
    exact .neverRec (ihM hNoDiv.1) (ihS hNoDiv.2)
  | ann _ _ ihT ihTy =>
    simp only [noDivUnchecked, Bool.and_eq_true] at hNoDiv
    exact .ann (ihT hNoDiv.1) (ihTy hNoDiv.2)
  | primBinNone hOp _ _ ihL ihR =>
    simp only [noDivUnchecked, Bool.and_eq_true, Bool.and_true] at hNoDiv
    exact .primBinNone hOp (ihL hNoDiv.1) (ihR hNoDiv.2)
  | sigma _ _ ihA ihB =>
    simp only [noDivUnchecked, Bool.and_eq_true] at hNoDiv
    exact .sigma (ihA hNoDiv.1) (ihB hNoDiv.2)
  | pair _ _ ihA ihB =>
    simp only [noDivUnchecked, Bool.and_eq_true] at hNoDiv
    exact .pair (ihA hNoDiv.1) (ihB hNoDiv.2)
  | fst _ ihP =>
    simp only [noDivUnchecked] at hNoDiv
    exact .fst (ihP hNoDiv)
  | snd _ ihP =>
    simp only [noDivUnchecked] at hNoDiv
    exact .snd (ihP hNoDiv)
  | liftTy delta _ ihT =>
    simp only [noDivUnchecked] at hNoDiv
    exact .liftTy delta (ihT hNoDiv)
  | lift _ ihV =>
    simp only [noDivUnchecked] at hNoDiv
    exact .lift (ihV hNoDiv)
  | lower _ ihV =>
    simp only [noDivUnchecked] at hNoDiv
    exact .lower (ihV hNoDiv)
  | prop => exact .prop
  | isTrue _ ihC =>
    simp only [noDivUnchecked] at hNoDiv
    exact .isTrue (ihC hNoDiv)
  | trueIntro => exact .trueIntro
  | divUnchecked => simp [noDivUnchecked] at hNoDiv

/-- Pure Core program: every definition body satisfies `CorePureTerm`. -/
public structure CorePure (prog : CProgram) : Prop where
  defs_pure : ∀ (fid : Nat) (h : fid < prog.defs.size),
    CorePureTerm (prog.defs[fid]).body

mutual
  /-- Core term whose runtime-erased subexpressions produce `u64`
      (allowing `.unitLit` inside `.unitRec` scrutinees, `.bool` inside
      `.boolRec` scrutinees, plus `.trapAbort`, `.neverRec`, and `.ann`). -/
  public inductive CoreU64ValTerm : Term → Prop where
    | space (lvl : Nat) : CoreU64ValTerm (.space lvl)
    | cap : CoreU64ValTerm .cap
    | u64Ty : CoreU64ValTerm .u64Ty
    | unitTy : CoreU64ValTerm .unitTy
    | boolTy : CoreU64ValTerm .boolTy
    | neverTy : CoreU64ValTerm .neverTy
    | capRef (capId : Nat) : CoreU64ValTerm (.capRef capId)
    | pi {k : PiKind} {m : Mult} {dom cod : Term} :
      CoreU64ValTerm (.pi k m dom cod)
    | lam {body : Term} : CoreU64ValTerm (.lam body)
    | app {fn arg : Term} :
      CoreU64ValTerm fn → CoreU64ValTerm arg →
      CoreU64ValTerm (.app fn arg)
    | var (ix : Nat) : CoreU64ValTerm (.var ix)
    | defRef (targetId : Nat) : CoreU64ValTerm (.defRef targetId)
    | letIn {m : Mult} {ty val body : Term} :
      CoreU64ValTerm val → CoreU64ValTerm body →
      CoreU64ValTerm (.letIn m ty val body)
    | u64Lit (v : BitVec 64) : CoreU64ValTerm (.u64Lit v)
    | primBin {op : CoreBinOp} {l r : Term} {capArg : Option Term} :
      IsU64BinOp op → CoreU64ValTerm l → CoreU64ValTerm r →
      CoreU64ValTerm (.primBin op l r capArg)
    | unitRec {motive scrut body : Term} :
      CoreAnyValTerm scrut → CoreU64ValTerm body →
      CoreU64ValTerm (.unitRec motive scrut body)
    | boolRec {motive scrut thenBranch elseBranch : Term} :
      CoreBoolValTerm scrut → CoreU64ValTerm thenBranch →
      CoreU64ValTerm elseBranch →
      CoreU64ValTerm (.boolRec motive scrut thenBranch elseBranch)
    | neverRec {motive scrut : Term} :
      CoreU64ValTerm scrut → CoreU64ValTerm (.neverRec motive scrut)
    | trapAbort (reason : CoreTrapReason) (capArg : Term) :
      CoreU64ValTerm (.trapAbort reason capArg)
    | ann {term ty : Term} :
      CoreU64ValTerm term → CoreU64ValTerm (.ann term ty)
    | sigma {m1 m2 : Mult} {fstTy sndTy : Term} :
      CoreU64ValTerm (.sigma m1 m2 fstTy sndTy)
    | pairFst {m1 : Mult} {a b : Term} :
      m1 ≠ .zero → CoreU64ValTerm a →
      CoreU64ValTerm (.pair m1 .zero a b)
    | pairSnd {m2 : Mult} {a b : Term} :
      m2 ≠ .zero → CoreU64ValTerm b →
      CoreU64ValTerm (.pair .zero m2 a b)
    | fstErased {m1 : Mult} {p : Term} :
      m1 ≠ .zero → CoreU64ValTerm p →
      CoreU64ValTerm (.fst m1 .zero p)
    | sndErased {m2 : Mult} {p : Term} :
      m2 ≠ .zero → CoreU64ValTerm p →
      CoreU64ValTerm (.snd .zero m2 p)
    | liftTy (delta : Nat) {ty : Term} :
      CoreU64ValTerm (.liftTy delta ty)
    | lift {v : Term} :
      CoreU64ValTerm v → CoreU64ValTerm (.lift v)
    | lower {v : Term} :
      CoreU64ValTerm v → CoreU64ValTerm (.lower v)
    | prop : CoreU64ValTerm .prop
    | isTrue {c : Term} : CoreU64ValTerm (.isTrue c)
    | trueIntro : CoreU64ValTerm .trueIntro
    | divUnchecked {l r p : Term} :
      CoreU64ValTerm l → CoreU64ValTerm r →
      CoreU64ValTerm (.divUnchecked l r p)

  /-- Core term whose runtime-erased subexpressions produce `Bool`, used for
      `.boolRec` scrutinees. -/
  public inductive CoreBoolValTerm : Term → Prop where
    | boolLit (b : Bool) : CoreBoolValTerm (.boolLit b)
    | primBin {op : CoreBinOp} {l r : Term} {capArg : Option Term} :
      IsCmpBinOp op → CoreU64ValTerm l → CoreU64ValTerm r →
      CoreBoolValTerm (.primBin op l r capArg)
    | unitRec {motive scrut body : Term} :
      CoreAnyValTerm scrut → CoreBoolValTerm body →
      CoreBoolValTerm (.unitRec motive scrut body)
    | boolRec {motive scrut thenBranch elseBranch : Term} :
      CoreBoolValTerm scrut → CoreBoolValTerm thenBranch →
      CoreBoolValTerm elseBranch →
      CoreBoolValTerm (.boolRec motive scrut thenBranch elseBranch)
    | neverRec {motive scrut : Term} :
      CoreBoolValTerm scrut → CoreBoolValTerm (.neverRec motive scrut)
    | trapAbort (reason : CoreTrapReason) (capArg : Term) :
      CoreBoolValTerm (.trapAbort reason capArg)
    | ann {term ty : Term} :
      CoreBoolValTerm term → CoreBoolValTerm (.ann term ty)
    | letIn {m : Mult} {ty val body : Term} :
      CoreU64ValTerm val → CoreBoolValTerm body →
      CoreBoolValTerm (.letIn m ty val body)
    | pairFst {m1 : Mult} {a b : Term} :
      m1 ≠ .zero → CoreBoolValTerm a →
      CoreBoolValTerm (.pair m1 .zero a b)
    | pairSnd {m2 : Mult} {a b : Term} :
      m2 ≠ .zero → CoreBoolValTerm b →
      CoreBoolValTerm (.pair .zero m2 a b)
    | lift {v : Term} :
      CoreBoolValTerm v → CoreBoolValTerm (.lift v)
    | lower {v : Term} :
      CoreBoolValTerm v → CoreBoolValTerm (.lower v)

  /-- Core term whose runtime-erased subexpressions are well-typed (`u64`,
      `Bool`, or `Unit`), used for `.unitRec` scrutinees. -/
  public inductive CoreAnyValTerm : Term → Prop where
    | ofU64 {t : Term} : CoreU64ValTerm t → CoreAnyValTerm t
    | ofBool {t : Term} : CoreBoolValTerm t → CoreAnyValTerm t
    | unitLit : CoreAnyValTerm .unitLit
    | unitRec {motive scrut body : Term} :
      CoreAnyValTerm scrut → CoreAnyValTerm body →
      CoreAnyValTerm (.unitRec motive scrut body)
    | neverRec {motive scrut : Term} :
      CoreAnyValTerm scrut → CoreAnyValTerm (.neverRec motive scrut)
    | ann {term ty : Term} :
      CoreAnyValTerm term → CoreAnyValTerm (.ann term ty)
    | letIn {m : Mult} {ty val body : Term} :
      CoreU64ValTerm val → CoreAnyValTerm body →
      CoreAnyValTerm (.letIn m ty val body)
    | pair {m1 m2 : Mult} {a b : Term} :
      CoreAnyValTerm a → CoreAnyValTerm b →
      CoreAnyValTerm (.pair m1 m2 a b)
    | lift {v : Term} :
      CoreAnyValTerm v → CoreAnyValTerm (.lift v)
    | lower {v : Term} :
      CoreAnyValTerm v → CoreAnyValTerm (.lower v)
end

/-- Core program whose definition bodies satisfy `CoreU64ValTerm`. -/
public structure CoreU64Prog (prog : CProgram) : Prop where
  defs_u64 : ∀ (fid : Nat) (h : fid < prog.defs.size),
    CoreU64ValTerm (prog.defs[fid]).body

/-- Runtime expression containing only pure binary ops and no `.trap`
    nodes. -/
public inductive RuntimeTrapFree : RExpr → Prop where
  | num (v : BitVec 64) : RuntimeTrapFree (.num v)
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
    (∀ a ∈ args, RuntimeTrapFree a) →
    RuntimeTrapFree (.call targetId args)
  | pair {a b : RExpr} :
    RuntimeTrapFree a → RuntimeTrapFree b →
    RuntimeTrapFree (.pair a b)
  | fst {p : RExpr} :
    RuntimeTrapFree p → RuntimeTrapFree (.fst p)
  | snd {p : RExpr} :
    RuntimeTrapFree p → RuntimeTrapFree (.snd p)

/-- Runtime program whose functions all satisfy `RuntimeTrapFree`. -/
public structure RProgramTrapFree (rProg : RProgram) : Prop where
  funcs_trapFree : ∀ (fid : Nat) (h : fid < rProg.funcs.size),
    RuntimeTrapFree (rProg.funcs[fid]).body

private def keptMask (prog : CProgram) (d : CDef) : List Bool :=
  (d.params.map (fun p => !isErased prog.caps p.mult p.ty)).reverse

private def keptParamsCount (prog : CProgram) : List CParam → Nat
  | [] => 0
  | p :: ps =>
    if isErased prog.caps p.mult p.ty then
      keptParamsCount prog ps
    else
      keptParamsCount prog ps + 1

private theorem keptMask_filter_length (prog : CProgram) (d : CDef) :
    ((keptMask prog d).filter _root_.id).length =
      keptParamsCount prog d.params := by
  have hAux : ∀ (ps : List CParam),
      (((ps.map (fun p => !isErased prog.caps p.mult p.ty)).reverse).filter
        _root_.id).length = keptParamsCount prog ps := by
    intro ps
    rw [List.filter_reverse, List.length_reverse]
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, keptParamsCount]
      cases hEr : isErased prog.caps p.mult p.ty with
      | true => simp [ih]
      | false => simp [ih]
  exact hAux d.params

private theorem keptParamsCount_all_erased {prog : CProgram}
    {ps : List CParam}
    (hAll :
      (ps.map (fun p => !isErased prog.caps p.mult p.ty)).reverse.any
        _root_.id = false) :
    keptParamsCount prog ps = 0 := by
  rw [List.any_reverse] at hAll
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.any_cons, Bool.or_eq_false_iff,
      id_eq] at hAll
    have hEr : isErased prog.caps p.mult p.ty = true := by
      cases h : isErased prog.caps p.mult p.ty with
      | true => rfl
      | false =>
        have h1 := hAll.1
        simp [h] at h1
    simp only [keptParamsCount, hEr, ↓reduceIte]
    exact ih hAll.2

private def buildSigs (prog : CProgram) : Array FuncSig :=
  prog.defs.map (fun d =>
    { params := List.replicate ((keptMask prog d).filter _root_.id).length .u64
      ret := .u64 })

private theorem buildSigs_size (prog : CProgram) :
    (buildSigs prog).size = prog.defs.size := by
  simp [buildSigs]

private theorem buildSigs_get {prog : CProgram} {fid : Nat}
    (h : fid < prog.defs.size) :
    (buildSigs prog)[fid]'(by simpa [buildSigs_size] using h) =
      { params :=
          List.replicate
            ((keptMask prog prog.defs[fid]).filter _root_.id).length .u64
        ret := .u64 } := by
  simp [buildSigs]

private theorem checkErased_ok {caps : Array CCapDecl} {mult : Mult}
    {ty : Term} {b : Bool}
    (h : checkErased caps mult ty = .ok b) :
    b = isErased caps mult ty := by
  cases ty with
  | capRef id =>
    simp only [checkErased] at h
    cases hCap : caps[id]? with
    | none => simp [hCap] at h
    | some _ =>
      simp only [hCap, Except.ok.injEq] at h
      exact h.symm
  | space _ | cap | u64Ty | unitTy | unitLit | unitRec _ _ _ | boolTy
  | boolLit _ | boolRec _ _ _ _ | neverTy | neverRec _ _ | trapAbort _ _
  | ann _ _ | pi _ _ _ _ | lam _ | app _ _ | var _ | defRef _
  | letIn _ _ _ _ | u64Lit _ | primBin _ _ _ _ | sigma _ _ _ _
  | pair _ _ _ _ | fst _ _ _ | snd _ _ _ | liftTy _ _ | lift _
  | lower _ | prop | isTrue _ | trueIntro | divUnchecked _ _ _ =>
    simp only [checkErased, Except.ok.injEq] at h
    exact h.symm

private theorem buildParamMaskAux_ok {caps : Array CCapDecl}
    {params : List CParam} {acc mask : List Bool}
    (h : buildParamMaskAux caps params acc = .ok mask) :
    mask =
      (params.map (fun p => !isErased caps p.mult p.ty)).reverse ++ acc := by
  induction params generalizing acc with
  | nil =>
    simp only [buildParamMaskAux, Except.ok.injEq] at h
    subst h
    rfl
  | cons p ps ih =>
    simp only [buildParamMaskAux, Bind.bind, Except.bind] at h
    cases hP : checkErased caps p.mult p.ty with
    | error e => simp [hP] at h
    | ok er =>
      simp only [hP] at h
      have hEr := checkErased_ok hP
      rw [ih h, hEr]
      simp

private theorem buildParamMask_ok {caps : Array CCapDecl}
    {params : List CParam} {mask : List Bool}
    (h : buildParamMask caps params = .ok mask) :
    mask = (params.map (fun p => !isErased caps p.mult p.ty)).reverse := by
  simpa using buildParamMaskAux_ok h

private theorem eraseDefsAux_ok (prog : CProgram) :
    ∀ (n idx : Nat) (acc funcs : Array RFunc),
      prog.defs.size - idx = n →
      acc.size = idx →
      idx ≤ prog.defs.size →
      eraseDefsAux prog idx acc = .ok funcs →
      funcs.size = prog.defs.size ∧
        (∀ (i : Nat) (_ : i < idx), funcs[i]? = acc[i]?) ∧
        (∀ (i : Nat) (_ : idx ≤ i) (hi2 : i < prog.defs.size),
          ∃ rf,
            eraseDef prog i prog.defs[i] = .ok rf ∧
              funcs[i]? = some rf) := by
  intro n
  induction n with
  | zero =>
    intro idx acc funcs hN hAcc hIdx hAux
    have hGe : ¬ (idx < prog.defs.size) := by omega
    unfold eraseDefsAux at hAux
    simp only [hGe, ↓reduceDIte, Except.ok.injEq] at hAux
    subst hAux
    refine ⟨by omega, fun i hi => rfl, fun i hi1 hi2 => by omega⟩
  | succ n ih =>
    intro idx acc funcs hN hAcc hIdx hAux
    have hLt : idx < prog.defs.size := by omega
    unfold eraseDefsAux at hAux
    simp only [hLt, ↓reduceDIte, Bind.bind, Except.bind] at hAux
    cases hDef : eraseDef prog idx prog.defs[idx] with
    | error e => simp [hDef] at hAux
    | ok rf =>
      simp only [hDef] at hAux
      have hN' : prog.defs.size - (idx + 1) = n := by omega
      have hAcc' : (acc.push rf).size = idx + 1 := by
        simp [Array.size_push, hAcc]
      have hIdx' : idx + 1 ≤ prog.defs.size := by omega
      obtain ⟨hSize, hPrefix, hSuffix⟩ :=
        ih (idx + 1) (acc.push rf) funcs hN' hAcc' hIdx' hAux
      refine ⟨hSize, ?_, ?_⟩
      · intro i hi
        have hiPush : i < idx + 1 := by omega
        have hGet := hPrefix i hiPush
        have hiAcc : i < acc.size := by omega
        rw [hGet, Array.getElem?_eq_getElem (by simp [Array.size_push]; omega),
          Array.getElem?_eq_getElem hiAcc, Array.getElem_push_lt hiAcc]
      · intro i hi1 hi2
        by_cases hEq : i = idx
        · subst hEq
          have hiPush : i < i + 1 := by omega
          have hGet := hPrefix i hiPush
          refine ⟨rf, hDef, ?_⟩
          rw [hGet, Array.getElem?_eq_getElem (by simp [Array.size_push, hAcc])]
          have hElemEq : (acc.push rf)[i] = rf := by
            simp [Array.getElem_push, hAcc]
          rw [hElemEq]
        · have hi1' : idx + 1 ≤ i := by omega
          exact hSuffix i hi1' hi2

private theorem eraseDef_ok {prog : CProgram} {fid : Nat} {d : CDef}
    {rf : RFunc}
    (h : eraseDef prog fid d = .ok rf) :
    rf.arity = ((keptMask prog d).filter _root_.id).length ∧
      eraseExpr prog fid (keptMask prog d) d.body = .ok rf.body := by
  unfold eraseDef at h
  simp only [Bind.bind, Except.bind] at h
  cases hMask : buildParamMask prog.caps d.params with
  | error e => simp [hMask] at h
  | ok mask =>
    have hMaskEq := buildParamMask_ok hMask
    simp only [keptMask] at hMaskEq ⊢
    rw [← hMaskEq]
    simp only [hMask] at h
    cases hBody : eraseExpr prog fid mask d.body with
    | error e => simp [hBody] at h
    | ok rBody =>
      simp only [hBody, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, rfl⟩

private theorem eraseVarAux_lt {origIx ix kept : Nat} {mask : List Bool}
    {rIx : Nat}
    (h : eraseVarAux origIx ix kept mask = .ok rIx) :
    rIx < kept + (mask.filter _root_.id).length := by
  induction mask generalizing ix kept with
  | nil =>
    simp [eraseVarAux] at h
  | cons isKept rest ih =>
    cases ix with
    | zero =>
      cases isKept with
      | true =>
        simp only [eraseVarAux, ↓reduceIte, Except.ok.injEq] at h
        subst h
        simp
      | false =>
        simp [eraseVarAux] at h
    | succ ix' =>
      simp only [eraseVarAux] at h
      have hIh := ih h
      cases isKept with
      | true =>
        simp only [↓reduceIte] at hIh
        simp only [List.filter_cons, id_eq, ↓reduceIte, List.length_cons]
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hIh
        simp only [List.filter_cons, id_eq, Bool.false_eq_true, ↓reduceIte]
        exact hIh

private theorem eraseVar_lt {ix kept : Nat} {mask : List Bool} {rIx : Nat}
    (h : eraseVar ix kept mask = .ok rIx) :
    rIx < kept + (mask.filter _root_.id).length :=
  eraseVarAux_lt h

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
      apply collectAppSpine_pure hFn
      intro a ha
      simp only [List.mem_cons] at ha
      cases ha with
      | inl hEq => subst hEq; exact hArg
      | inr hMem => exact hAcc a hMem
  | .ann f _ => by
    cases ht with
    | ann hF _ =>
      simp only [collectAppSpine]
      exact collectAppSpine_pure hF hAcc
  | .space _ | .cap | .u64Ty | .unitTy | .unitLit | .unitRec _ _ _
  | .boolTy | .boolLit _ | .boolRec _ _ _ _ | .neverTy | .neverRec _ _
  | .trapAbort _ _ | .capRef _ | .pi _ _ _ _ | .lam _ | .var _ | .defRef _
  | .letIn _ _ _ _ | .u64Lit _ | .primBin _ _ _ _ | .sigma _ _ _ _
  | .pair _ _ _ _ | .fst _ _ _ | .snd _ _ _ | .liftTy _ _ | .lift _
  | .lower _ | .prop | .isTrue _ | .trueIntro | .divUnchecked _ _ _ =>
    ⟨ht, hAcc⟩
termination_by termSize t
decreasing_by
  all_goals
    dsimp only [termSize]
    omega

private theorem collectAppSpine_u64 {t : Term} {acc : List Term}
    (ht : CoreU64ValTerm t)
    (hAcc : ∀ a ∈ acc, CoreU64ValTerm a) :
    CoreU64ValTerm (collectAppSpine t acc).1 ∧
      ∀ a ∈ (collectAppSpine t acc).2, CoreU64ValTerm a :=
  match t with
  | .app fn arg => by
    cases ht with
    | app hFn hArg =>
      simp only [collectAppSpine]
      apply collectAppSpine_u64 hFn
      intro a ha
      simp only [List.mem_cons] at ha
      cases ha with
      | inl hEq => subst hEq; exact hArg
      | inr hMem => exact hAcc a hMem
  | .ann f _ => by
    cases ht with
    | ann hF =>
      simp only [collectAppSpine]
      exact collectAppSpine_u64 hF hAcc
  | .space _ | .cap | .u64Ty | .unitTy | .unitLit | .unitRec _ _ _
  | .boolTy | .boolLit _ | .boolRec _ _ _ _ | .neverTy | .neverRec _ _
  | .trapAbort _ _ | .capRef _ | .pi _ _ _ _ | .lam _ | .var _ | .defRef _
  | .letIn _ _ _ _ | .u64Lit _ | .primBin _ _ _ _ | .sigma _ _ _ _
  | .pair _ _ _ _ | .fst _ _ _ | .snd _ _ _ | .liftTy _ _ | .lift _
  | .lower _ | .prop | .isTrue _ | .trueIntro | .divUnchecked _ _ _ =>
    ⟨ht, hAcc⟩
termination_by termSize t
decreasing_by
  all_goals
    dsimp only [termSize]
    omega

private theorem erasePrimBinOp_u64 {op : CoreBinOp} {capArg : Option Term}
    {rOp : RBinOp}
    (hU64 : IsU64BinOp op)
    (hEr : erasePrimBinOp op capArg = some rOp) :
    binOpRetTy rOp = .u64 := by
  cases hU64 <;> cases capArg <;> simp [erasePrimBinOp] at hEr <;>
    subst hEr <;> rfl

private theorem erasePrimBinOp_cmp {op : CoreBinOp} {capArg : Option Term}
    {rOp : RBinOp}
    (hCmp : IsCmpBinOp op)
    (hEr : erasePrimBinOp op capArg = some rOp) :
    binOpRetTy rOp = .bool := by
  cases hCmp <;> cases capArg <;> simp [erasePrimBinOp] at hEr <;>
    subst hEr <;> rfl

private theorem erasePrimBinOp_pure {op : CoreBinOp} {rOp : RBinOp}
    (hPure : IsPureBinOp op)
    (hEr : erasePrimBinOp op none = some rOp) :
    IsPureRBinOp rOp := by
  cases hPure <;> simp [erasePrimBinOp] at hEr <;> subst hEr <;> constructor

mutual
  private theorem eraseExpr_hasType {prog : CProgram} {bound : Nat}
      {mask : List Bool} {t : Term} {re : RExpr}
      (hU64 : CoreU64ValTerm t)
      (hEr : eraseExpr prog bound mask t = .ok re) :
      ExprHasType (buildSigs prog) bound
        (List.replicate (mask.filter _root_.id).length .u64) re .u64 := by
    match hTerm : t with
    | .var ix =>
      subst hTerm
      simp only [eraseExpr, Bind.bind, Except.bind] at hEr
      cases hVar : eraseVar ix 0 mask with
      | error e =>
        simp [hVar] at hEr
      | ok rIx =>
        simp only [hVar, Except.ok.injEq] at hEr
        subst hEr
        have hLt := eraseVar_lt hVar
        simp only [Nat.zero_add] at hLt
        have hGet :
            (List.replicate (mask.filter _root_.id).length RTy.u64)[rIx]? =
              some .u64 := by
          simp [hLt]
        exact .var hGet
    | .letIn mult ty val body =>
      subst hTerm
      cases hU64 with
      | letIn hValU64 hBodyU64 =>
        unfold eraseExpr at hEr
        simp only [Bind.bind, Except.bind] at hEr
        cases hChk : checkErased prog.caps mult ty with
        | error e =>
          simp [hChk] at hEr
        | ok erased =>
          simp only [hChk] at hEr
          cases erased with
          | true =>
            simp only [↓reduceIte] at hEr
            simpa [List.filter_cons] using eraseExpr_hasType hBodyU64 hEr
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hEr
            cases hValEr : eraseExpr prog bound mask val with
            | error e =>
              simp [hValEr] at hEr
            | ok rVal =>
              cases hBodyEr : eraseExpr prog bound (true :: mask) body with
              | error e =>
                simp [hValEr, hBodyEr] at hEr
              | ok rBody =>
                simp only [hValEr, hBodyEr, Except.ok.injEq] at hEr
                subst hEr
                have hValTy := eraseExpr_hasType hValU64 hValEr
                have hBodyTy := eraseExpr_hasType hBodyU64 hBodyEr
                simp only [List.filter_cons, id_eq, ↓reduceIte,
                  List.length_cons, List.replicate_succ] at hBodyTy
                exact .letIn hValTy hBodyTy
    | .u64Lit v =>
      subst hTerm
      simp only [eraseExpr, Except.ok.injEq] at hEr
      subst hEr
      exact .num v
    | .unitRec motive scrut body =>
      subst hTerm
      cases hU64 with
      | unitRec hScrutAny hBodyU64 =>
        unfold eraseExpr at hEr
        simp only [Bind.bind, Except.bind] at hEr
        cases hScrutEr : eraseExpr prog bound mask scrut with
        | error e => simp [hScrutEr] at hEr
        | ok rs =>
          cases hBodyEr : eraseExpr prog bound mask body with
          | error e => simp [hScrutEr, hBodyEr] at hEr
          | ok rb =>
            simp only [hScrutEr, hBodyEr, Except.ok.injEq] at hEr
            subst hEr
            obtain ⟨_, hRsTy⟩ := eraseExpr_anyHasType hScrutAny hScrutEr
            exact .seq hRsTy (eraseExpr_hasType hBodyU64 hBodyEr)
    | .boolRec motive scrut thenBranch elseBranch =>
      subst hTerm
      cases hU64 with
      | boolRec hScrut hThen hElse =>
        unfold eraseExpr at hEr
        simp only [Bind.bind, Except.bind] at hEr
        cases hScrutEr : eraseExpr prog bound mask scrut with
        | error e => simp [hScrutEr] at hEr
        | ok rc =>
          cases hThenEr : eraseExpr prog bound (false :: mask) thenBranch with
          | error e => simp [hScrutEr, hThenEr] at hEr
          | ok rt =>
            cases hElseEr :
                eraseExpr prog bound (false :: mask) elseBranch with
            | error e => simp [hScrutEr, hThenEr, hElseEr] at hEr
            | ok re' =>
              simp only [hScrutEr, hThenEr, hElseEr, Except.ok.injEq] at hEr
              subst hEr
              have hThenTy := eraseExpr_hasType hThen hThenEr
              have hElseTy := eraseExpr_hasType hElse hElseEr
              simp only [List.filter_cons, id_eq, Bool.false_eq_true,
                ↓reduceIte] at hThenTy hElseTy
              exact .ifElse (eraseExpr_boolHasType hScrut hScrutEr)
                hThenTy hElseTy
    | .neverRec motive scrut =>
      subst hTerm
      cases hU64 with
      | neverRec hScrutU64 =>
        unfold eraseExpr at hEr
        exact eraseExpr_hasType hScrutU64 hEr
    | .trapAbort reason capArg =>
      subst hTerm
      simp only [eraseExpr, Except.ok.injEq] at hEr
      subst hEr
      exact .trap (eraseTrapReason reason) .u64
    | .ann inner _ =>
      subst hTerm
      cases hU64 with
      | ann hInnerU64 =>
        unfold eraseExpr at hEr
        exact eraseExpr_hasType hInnerU64 hEr
    | .primBin op l r capArg =>
      subst hTerm
      cases hU64 with
      | primBin hOp hLU64 hRU64 =>
        unfold eraseExpr at hEr
        cases hOpEr : erasePrimBinOp op capArg with
        | none =>
          simp [hOpEr] at hEr
        | some rOp =>
          simp only [hOpEr, Bind.bind, Except.bind] at hEr
          cases hLEr : eraseExpr prog bound mask l with
          | error e =>
            simp [hLEr] at hEr
          | ok rl =>
            cases hREr : eraseExpr prog bound mask r with
            | error e =>
              simp [hLEr, hREr] at hEr
            | ok rr =>
              simp only [hLEr, hREr, Except.ok.injEq] at hEr
              subst hEr
              have hRet := erasePrimBinOp_u64 hOp hOpEr
              have hBin :
                  ExprHasType (buildSigs prog) bound
                    (List.replicate (mask.filter _root_.id).length .u64)
                    (.bin rOp rl rr) (binOpRetTy rOp) :=
                .bin (eraseExpr_hasType hLU64 hLEr)
                  (eraseExpr_hasType hRU64 hREr)
              rwa [hRet] at hBin
    | .app fn arg =>
      subst hTerm
      cases hU64 with
      | app hFnU64 hArgU64 =>
        have hSpineU64 := collectAppSpine_u64 hFnU64 (fun a ha => by
          cases List.mem_singleton.mp ha
          exact hArgU64)
        have hb := collectAppSpine_bound fn [arg]
        unfold eraseExpr at hEr
        dsimp only at hEr
        cases hHead : (collectAppSpine fn [arg]).1 with
        | defRef targetId =>
          rw [hHead] at hEr
          cases hDef : prog.defs[targetId]? with
          | none =>
            simp [hDef] at hEr
          | some d =>
            simp only [hDef] at hEr
            by_cases hBound : targetId < bound
            · simp only [hBound, ↓reduceIte] at hEr
              by_cases hLen :
                  ((collectAppSpine fn [arg]).2.length == d.params.length) =
                    true
              · simp only [hLen, ↓reduceIte, Bind.bind, Except.bind] at hEr
                cases hArgsEr :
                    eraseCallArgs prog bound mask d.params
                      (collectAppSpine fn [arg]).2 with
                | error e =>
                  simp [hArgsEr] at hEr
                | ok rArgs =>
                  simp only [hArgsEr, Except.ok.injEq] at hEr
                  subst hEr
                  have hTargetProg : targetId < prog.defs.size := by
                    cases hLt : decide (targetId < prog.defs.size) with
                    | true => exact of_decide_eq_true hLt
                    | false =>
                      have hGe : prog.defs.size ≤ targetId :=
                        Nat.le_of_not_lt (of_decide_eq_false hLt)
                      simp [Array.getElem?_eq_none hGe] at hDef
                  have hTargetSig : targetId < (buildSigs prog).size := by
                    simpa [buildSigs_size] using hTargetProg
                  have hDefEq : prog.defs[targetId] = d := by
                    have hSome : some prog.defs[targetId] = some d := by
                      rw [← Array.getElem?_eq_getElem hTargetProg, hDef]
                    exact Option.some.inj hSome
                  have _hPos :
                      2 * sumTermSize (collectAppSpine fn [arg]).2 + 1 <
                        2 * termSize (.app fn arg) := by
                    simp only [sumTermSize, termSize] at hb ⊢
                    omega
                  have hArgsTy := eraseCallArgs_hasType hSpineU64.2 hArgsEr
                  have hSigGet := buildSigs_get hTargetProg
                  have hParamsEq :
                      ((buildSigs prog)[targetId]'hTargetSig).params =
                        List.replicate (keptParamsCount prog d.params)
                          .u64 := by
                    rw [hSigGet]
                    dsimp only
                    rw [hDefEq, keptMask_filter_length]
                  have hRetEq :
                      ((buildSigs prog)[targetId]'hTargetSig).ret = .u64 := by
                    rw [hSigGet]
                  rw [← hParamsEq] at hArgsTy
                  have hCall :
                      ExprHasType (buildSigs prog) bound
                        (List.replicate (mask.filter _root_.id).length .u64)
                        (.call targetId rArgs)
                        ((buildSigs prog)[targetId]'hTargetSig).ret :=
                    .call hBound hTargetSig hArgsTy
                  rwa [hRetEq] at hCall
              · simp [hLen] at hEr
            · simp [hBound] at hEr
        | space _ | cap | u64Ty | unitTy | unitLit | unitRec _ _ _
        | boolTy | boolLit _ | boolRec _ _ _ _ | neverTy | neverRec _ _
        | trapAbort _ _ | ann _ _ | capRef _ | pi _ _ _ _ | lam _ | app _ _
        | var _ | letIn _ _ _ _ | u64Lit _ | primBin _ _ _ _ | sigma _ _ _ _
        | pair _ _ _ _ | fst _ _ _ | snd _ _ _ | liftTy _ _ | lift _
        | lower _ | prop | isTrue _ | trueIntro | divUnchecked _ _ _ =>
          simp [hHead] at hEr
    | .defRef targetId =>
      subst hTerm
      unfold eraseExpr at hEr
      cases hDef : prog.defs[targetId]? with
      | none =>
        simp [hDef] at hEr
      | some d =>
        simp only [hDef] at hEr
        by_cases hBound : targetId < bound
        · simp only [hBound, ↓reduceIte] at hEr
          by_cases hEmpty : d.params.isEmpty = true
          · simp only [hEmpty, ↓reduceIte, Except.ok.injEq] at hEr
            subst hEr
            have hTargetProg : targetId < prog.defs.size := by
              cases hLt : decide (targetId < prog.defs.size) with
              | true => exact of_decide_eq_true hLt
              | false =>
                have hGe : prog.defs.size ≤ targetId :=
                  Nat.le_of_not_lt (of_decide_eq_false hLt)
                simp [Array.getElem?_eq_none hGe] at hDef
            have hTargetSig : targetId < (buildSigs prog).size := by
              simpa [buildSigs_size] using hTargetProg
            have hDefEq : prog.defs[targetId] = d := by
              have hSome : some prog.defs[targetId] = some d := by
                rw [← Array.getElem?_eq_getElem hTargetProg, hDef]
              exact Option.some.inj hSome
            have hParamsNil : d.params = [] := by
              cases hPs : d.params with
              | nil => rfl
              | cons _ _ => simp [hPs] at hEmpty
            have hSigGet := buildSigs_get hTargetProg
            have hParamsEq :
                ((buildSigs prog)[targetId]'hTargetSig).params = [] := by
              rw [hSigGet]
              dsimp only
              rw [hDefEq]
              simp [keptMask, hParamsNil]
            have hRetEq :
                ((buildSigs prog)[targetId]'hTargetSig).ret = .u64 := by
              rw [hSigGet]
            have hCall :
                ExprHasType (buildSigs prog) bound
                  (List.replicate (mask.filter _root_.id).length .u64)
                  (.call targetId [])
                  ((buildSigs prog)[targetId]'hTargetSig).ret := by
              refine .call hBound hTargetSig ?_
              rw [hParamsEq]
              exact .nil
            rwa [hRetEq] at hCall
          · simp [hEmpty] at hEr
        · simp [hBound] at hEr
    | .unitLit | .boolLit _ =>
      subst hTerm
      cases hU64
    | .pair m1 m2 a b =>
      subst hTerm
      cases hU64 with
      | pairFst hm1 hA =>
        cases m1 with
        | zero => exact absurd rfl hm1
        | one | many =>
          simp [eraseExpr, BEq.beq, bne] at hEr
          exact eraseExpr_hasType hA hEr
      | pairSnd hm2 hB =>
        cases m2 with
        | zero => exact absurd rfl hm2
        | one | many =>
          simp [eraseExpr, BEq.beq, bne] at hEr
          exact eraseExpr_hasType hB hEr
    | .fst m1 m2 p =>
      subst hTerm
      cases hU64 with
      | fstErased hm1 hP =>
        cases m1 with
        | zero => exact absurd rfl hm1
        | one | many =>
          simp [eraseExpr, BEq.beq] at hEr
          exact eraseExpr_hasType hP hEr
    | .snd m1 m2 p =>
      subst hTerm
      cases hU64 with
      | sndErased hm2 hP =>
        cases m2 with
        | zero => exact absurd rfl hm2
        | one | many =>
          simp [eraseExpr, BEq.beq] at hEr
          exact eraseExpr_hasType hP hEr
    | .lift v =>
      subst hTerm
      cases hU64 with
      | lift hV =>
        unfold eraseExpr at hEr
        exact eraseExpr_hasType hV hEr
    | .lower v =>
      subst hTerm
      cases hU64 with
      | lower hV =>
        unfold eraseExpr at hEr
        exact eraseExpr_hasType hV hEr
    | .divUnchecked l r p =>
      subst hTerm
      cases hU64 with
      | divUnchecked hLU64 hRU64 =>
        unfold eraseExpr at hEr
        simp only [Bind.bind, Except.bind] at hEr
        cases hLEr : eraseExpr prog bound mask l with
        | error e => simp [hLEr] at hEr
        | ok rl =>
          cases hREr : eraseExpr prog bound mask r with
          | error e => simp [hLEr, hREr] at hEr
          | ok rr =>
            simp only [hLEr, hREr, Except.ok.injEq] at hEr
            subst hEr
            have hBin :
                ExprHasType (buildSigs prog) bound
                  (List.replicate (mask.filter _root_.id).length .u64)
                  (.bin .divUnchecked rl rr) (binOpRetTy .divUnchecked) :=
              .bin (eraseExpr_hasType hLU64 hLEr)
                (eraseExpr_hasType hRU64 hREr)
            simpa [binOpRetTy] using hBin
    | .space _ | .cap | .u64Ty | .unitTy | .boolTy | .neverTy | .capRef _
    | .pi _ _ _ _ | .lam _ | .sigma _ _ _ _ | .liftTy _ _
    | .prop | .isTrue _ | .trueIntro =>
      subst hTerm
      simp [eraseExpr] at hEr
  termination_by (2 * termSize t, 0)
  decreasing_by
    all_goals
      (try dsimp only [termSize, sumTermSize] at *)
      first
        | exact Prod.Lex.left _ _ (by omega)
        | exact Prod.Lex.right _ (by omega)

  private theorem eraseExpr_boolHasType {prog : CProgram} {bound : Nat}
      {mask : List Bool} {t : Term} {re : RExpr}
      (hBool : CoreBoolValTerm t)
      (hEr : eraseExpr prog bound mask t = .ok re) :
      ExprHasType (buildSigs prog) bound
        (List.replicate (mask.filter _root_.id).length .u64) re .bool := by
    match hTerm : t with
    | .boolLit b =>
      subst hTerm
      simp only [eraseExpr, Except.ok.injEq] at hEr
      subst hEr
      exact .bool b
    | .primBin op l r capArg =>
      subst hTerm
      cases hBool with
      | primBin hOp hLU64 hRU64 =>
        unfold eraseExpr at hEr
        cases hOpEr : erasePrimBinOp op capArg with
        | none =>
          simp [hOpEr] at hEr
        | some rOp =>
          simp only [hOpEr, Bind.bind, Except.bind] at hEr
          cases hLEr : eraseExpr prog bound mask l with
          | error e => simp [hLEr] at hEr
          | ok rl =>
            cases hREr : eraseExpr prog bound mask r with
            | error e => simp [hLEr, hREr] at hEr
            | ok rr =>
              simp only [hLEr, hREr, Except.ok.injEq] at hEr
              subst hEr
              have hRet := erasePrimBinOp_cmp hOp hOpEr
              have hBin :
                  ExprHasType (buildSigs prog) bound
                    (List.replicate (mask.filter _root_.id).length .u64)
                    (.bin rOp rl rr) (binOpRetTy rOp) :=
                .bin (eraseExpr_hasType hLU64 hLEr)
                  (eraseExpr_hasType hRU64 hREr)
              rwa [hRet] at hBin
    | .unitRec motive scrut body =>
      subst hTerm
      cases hBool with
      | unitRec hScrutAny hBodyBool =>
        unfold eraseExpr at hEr
        simp only [Bind.bind, Except.bind] at hEr
        cases hScrutEr : eraseExpr prog bound mask scrut with
        | error e => simp [hScrutEr] at hEr
        | ok rs =>
          cases hBodyEr : eraseExpr prog bound mask body with
          | error e => simp [hScrutEr, hBodyEr] at hEr
          | ok rb =>
            simp only [hScrutEr, hBodyEr, Except.ok.injEq] at hEr
            subst hEr
            obtain ⟨_, hRsTy⟩ := eraseExpr_anyHasType hScrutAny hScrutEr
            exact .seq hRsTy (eraseExpr_boolHasType hBodyBool hBodyEr)
    | .boolRec motive scrut thenBranch elseBranch =>
      subst hTerm
      cases hBool with
      | boolRec hScrut hThen hElse =>
        unfold eraseExpr at hEr
        simp only [Bind.bind, Except.bind] at hEr
        cases hScrutEr : eraseExpr prog bound mask scrut with
        | error e => simp [hScrutEr] at hEr
        | ok rc =>
          cases hThenEr : eraseExpr prog bound (false :: mask) thenBranch with
          | error e => simp [hScrutEr, hThenEr] at hEr
          | ok rt =>
            cases hElseEr :
                eraseExpr prog bound (false :: mask) elseBranch with
            | error e => simp [hScrutEr, hThenEr, hElseEr] at hEr
            | ok re' =>
              simp only [hScrutEr, hThenEr, hElseEr, Except.ok.injEq] at hEr
              subst hEr
              have hThenTy := eraseExpr_boolHasType hThen hThenEr
              have hElseTy := eraseExpr_boolHasType hElse hElseEr
              simp only [List.filter_cons, id_eq, Bool.false_eq_true,
                ↓reduceIte] at hThenTy hElseTy
              exact .ifElse (eraseExpr_boolHasType hScrut hScrutEr)
                hThenTy hElseTy
    | .neverRec motive scrut =>
      subst hTerm
      cases hBool with
      | neverRec hScrutBool =>
        unfold eraseExpr at hEr
        exact eraseExpr_boolHasType hScrutBool hEr
    | .trapAbort reason capArg =>
      subst hTerm
      simp only [eraseExpr, Except.ok.injEq] at hEr
      subst hEr
      exact .trap (eraseTrapReason reason) .bool
    | .ann inner _ =>
      subst hTerm
      cases hBool with
      | ann hInnerBool =>
        unfold eraseExpr at hEr
        exact eraseExpr_boolHasType hInnerBool hEr
    | .letIn mult ty val body =>
      subst hTerm
      cases hBool with
      | letIn hValU64 hBodyBool =>
        unfold eraseExpr at hEr
        simp only [Bind.bind, Except.bind] at hEr
        cases hChk : checkErased prog.caps mult ty with
        | error e => simp [hChk] at hEr
        | ok erased =>
          simp only [hChk] at hEr
          cases erased with
          | true =>
            simp only [↓reduceIte] at hEr
            simpa [List.filter_cons] using
              eraseExpr_boolHasType hBodyBool hEr
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hEr
            cases hValEr : eraseExpr prog bound mask val with
            | error e => simp [hValEr] at hEr
            | ok rVal =>
              cases hBodyEr : eraseExpr prog bound (true :: mask) body with
              | error e => simp [hValEr, hBodyEr] at hEr
              | ok rBody =>
                simp only [hValEr, hBodyEr, Except.ok.injEq] at hEr
                subst hEr
                have hValTy := eraseExpr_hasType hValU64 hValEr
                have hBodyTy := eraseExpr_boolHasType hBodyBool hBodyEr
                simp only [List.filter_cons, id_eq, ↓reduceIte,
                  List.length_cons, List.replicate_succ] at hBodyTy
                exact .letIn hValTy hBodyTy
    | .pair m1 m2 a b =>
      subst hTerm
      cases hBool with
      | pairFst hm1 hA =>
        cases m1 with
        | zero => exact absurd rfl hm1
        | one | many =>
          simp [eraseExpr, BEq.beq, bne] at hEr
          exact eraseExpr_boolHasType hA hEr
      | pairSnd hm2 hB =>
        cases m2 with
        | zero => exact absurd rfl hm2
        | one | many =>
          simp [eraseExpr, BEq.beq, bne] at hEr
          exact eraseExpr_boolHasType hB hEr
    | .lift v =>
      subst hTerm
      cases hBool with
      | lift hV =>
        unfold eraseExpr at hEr
        exact eraseExpr_boolHasType hV hEr
    | .lower v =>
      subst hTerm
      cases hBool with
      | lower hV =>
        unfold eraseExpr at hEr
        exact eraseExpr_boolHasType hV hEr
    | .space _ | .cap | .u64Ty | .unitTy | .unitLit | .boolTy | .neverTy
    | .capRef _ | .pi _ _ _ _ | .lam _ | .app _ _ | .var _ | .defRef _
    | .u64Lit _ | .sigma _ _ _ _ | .fst _ _ _ | .snd _ _ _ | .liftTy _ _
    | .prop | .isTrue _ | .trueIntro | .divUnchecked _ _ _ =>
      subst hTerm
      cases hBool
  termination_by (2 * termSize t, 0)
  decreasing_by
    all_goals
      (try dsimp only [termSize, sumTermSize] at *)
      first
        | exact Prod.Lex.left _ _ (by omega)
        | exact Prod.Lex.right _ (by omega)

  private theorem eraseExpr_anyHasType {prog : CProgram} {bound : Nat}
      {mask : List Bool} {t : Term} {re : RExpr}
      (hAny : CoreAnyValTerm t)
      (hEr : eraseExpr prog bound mask t = .ok re) :
      ∃ ty, ExprHasType (buildSigs prog) bound
        (List.replicate (mask.filter _root_.id).length .u64) re ty := by
    match hTerm : t with
    | .unitLit =>
      subst hTerm
      simp only [eraseExpr, Except.ok.injEq] at hEr
      subst hEr
      exact ⟨.unit, .unit⟩
    | .unitRec motive scrut body =>
      subst hTerm
      cases hAny with
      | ofU64 hU64 =>
        exact ⟨.u64, eraseExpr_hasType hU64 hEr⟩
      | ofBool hBool =>
        exact ⟨.bool, eraseExpr_boolHasType hBool hEr⟩
      | unitRec hScrutAny hBodyAny =>
        unfold eraseExpr at hEr
        simp only [Bind.bind, Except.bind] at hEr
        cases hScrutEr : eraseExpr prog bound mask scrut with
        | error e => simp [hScrutEr] at hEr
        | ok rs =>
          cases hBodyEr : eraseExpr prog bound mask body with
          | error e => simp [hScrutEr, hBodyEr] at hEr
          | ok rb =>
            simp only [hScrutEr, hBodyEr, Except.ok.injEq] at hEr
            subst hEr
            obtain ⟨_, hRsTy⟩ := eraseExpr_anyHasType hScrutAny hScrutEr
            obtain ⟨t2, hRbTy⟩ := eraseExpr_anyHasType hBodyAny hBodyEr
            exact ⟨t2, .seq hRsTy hRbTy⟩
    | .neverRec motive scrut =>
      subst hTerm
      cases hAny with
      | ofU64 hU64 =>
        exact ⟨.u64, eraseExpr_hasType hU64 hEr⟩
      | ofBool hBool =>
        exact ⟨.bool, eraseExpr_boolHasType hBool hEr⟩
      | neverRec hScrutAny =>
        unfold eraseExpr at hEr
        exact eraseExpr_anyHasType hScrutAny hEr
    | .ann inner _ =>
      subst hTerm
      cases hAny with
      | ofU64 hU64 =>
        exact ⟨.u64, eraseExpr_hasType hU64 hEr⟩
      | ofBool hBool =>
        exact ⟨.bool, eraseExpr_boolHasType hBool hEr⟩
      | ann hInnerAny =>
        unfold eraseExpr at hEr
        exact eraseExpr_anyHasType hInnerAny hEr
    | .letIn mult ty val body =>
      subst hTerm
      cases hAny with
      | ofU64 hU64 =>
        exact ⟨.u64, eraseExpr_hasType hU64 hEr⟩
      | ofBool hBool =>
        exact ⟨.bool, eraseExpr_boolHasType hBool hEr⟩
      | letIn hValU64 hBodyAny =>
        unfold eraseExpr at hEr
        simp only [Bind.bind, Except.bind] at hEr
        cases hChk : checkErased prog.caps mult ty with
        | error e => simp [hChk] at hEr
        | ok erased =>
          simp only [hChk] at hEr
          cases erased with
          | true =>
            simp only [↓reduceIte] at hEr
            obtain ⟨t2, hBodyTy⟩ := eraseExpr_anyHasType hBodyAny hEr
            simp only [List.filter_cons, id_eq, Bool.false_eq_true,
              ↓reduceIte] at hBodyTy
            exact ⟨t2, hBodyTy⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hEr
            cases hValEr : eraseExpr prog bound mask val with
            | error e => simp [hValEr] at hEr
            | ok rVal =>
              cases hBodyEr : eraseExpr prog bound (true :: mask) body with
              | error e => simp [hValEr, hBodyEr] at hEr
              | ok rBody =>
                simp only [hValEr, hBodyEr, Except.ok.injEq] at hEr
                subst hEr
                have hValTy := eraseExpr_hasType hValU64 hValEr
                obtain ⟨t2, hBodyTy⟩ := eraseExpr_anyHasType hBodyAny hBodyEr
                simp only [List.filter_cons, id_eq, ↓reduceIte,
                  List.length_cons, List.replicate_succ] at hBodyTy
                exact ⟨t2, .letIn hValTy hBodyTy⟩
    | .pair m1 m2 a b =>
      subst hTerm
      cases hAny with
      | ofU64 hU64 =>
        exact ⟨.u64, eraseExpr_hasType hU64 hEr⟩
      | ofBool hBool =>
        exact ⟨.bool, eraseExpr_boolHasType hBool hEr⟩
      | pair hA hB =>
        unfold eraseExpr at hEr
        split at hEr
        · simp only [Bind.bind, Except.bind] at hEr
          cases hAEr : eraseExpr prog bound mask a with
          | error e => simp [hAEr] at hEr
          | ok ra =>
            cases hBEr : eraseExpr prog bound mask b with
            | error e => simp [hAEr, hBEr] at hEr
            | ok rb =>
              simp only [hAEr, hBEr, Except.ok.injEq] at hEr
              subst hEr
              obtain ⟨t1, hRaTy⟩ := eraseExpr_anyHasType hA hAEr
              obtain ⟨t2, hRbTy⟩ := eraseExpr_anyHasType hB hBEr
              exact ⟨.pair t1 t2, .pair hRaTy hRbTy⟩
        · split at hEr
          · exact eraseExpr_anyHasType hA hEr
          · split at hEr
            · exact eraseExpr_anyHasType hB hEr
            · simp only [Except.ok.injEq] at hEr
              subst hEr
              exact ⟨.unit, .unit⟩
    | .lift v =>
      subst hTerm
      cases hAny with
      | ofU64 hU64 =>
        exact ⟨.u64, eraseExpr_hasType hU64 hEr⟩
      | ofBool hBool =>
        exact ⟨.bool, eraseExpr_boolHasType hBool hEr⟩
      | lift hV =>
        unfold eraseExpr at hEr
        exact eraseExpr_anyHasType hV hEr
    | .lower v =>
      subst hTerm
      cases hAny with
      | ofU64 hU64 =>
        exact ⟨.u64, eraseExpr_hasType hU64 hEr⟩
      | ofBool hBool =>
        exact ⟨.bool, eraseExpr_boolHasType hBool hEr⟩
      | lower hV =>
        unfold eraseExpr at hEr
        exact eraseExpr_anyHasType hV hEr
    | .boolLit _ | .boolRec _ _ _ _ | .primBin _ _ _ _ | .trapAbort _ _
    | .divUnchecked _ _ _ =>
      subst hTerm
      cases hAny with
      | ofU64 hU64 => exact ⟨.u64, eraseExpr_hasType hU64 hEr⟩
      | ofBool hBool => exact ⟨.bool, eraseExpr_boolHasType hBool hEr⟩
    | .space _ | .cap | .u64Ty | .unitTy | .boolTy | .neverTy
    | .capRef _ | .pi _ _ _ _ | .lam _ | .app _ _ | .var _ | .defRef _
    | .u64Lit _ | .sigma _ _ _ _ | .fst _ _ _ | .snd _ _ _ | .liftTy _ _
    | .prop | .isTrue _ | .trueIntro =>
      cases hAny with
      | ofU64 hU64 =>
        subst hTerm
        exact ⟨.u64, eraseExpr_hasType hU64 hEr⟩
      | ofBool hBool =>
        subst hTerm
        cases hBool
  termination_by (2 * termSize t, 1)
  decreasing_by
    all_goals
      first
        | exact Prod.Lex.right _ (by decide)
        | (
            dsimp only [termSize, sumTermSize]
            exact Prod.Lex.left _ _ (by omega))

  private theorem eraseCallArgs_hasType {prog : CProgram} {bound : Nat}
      {mask : List Bool} {params : List CParam} {args : List Term}
      {rArgs : List RExpr}
      (hU64 : ∀ a ∈ args, CoreU64ValTerm a)
      (hEr : eraseCallArgs prog bound mask params args = .ok rArgs) :
      ArgsHasType (buildSigs prog) bound
        (List.replicate (mask.filter _root_.id).length .u64) rArgs
        (List.replicate (keptParamsCount prog params) .u64) := by
    match hPs : params, hAs : args with
    | [], [] =>
      simp only [eraseCallArgs, Except.ok.injEq] at hEr
      subst hEr
      exact .nil
    | [], _ :: _ =>
      simp [eraseCallArgs] at hEr
    | _ :: _, [] =>
      simp [eraseCallArgs] at hEr
    | p :: ps, a :: as =>
      subst hPs hAs
      have hAU64 : CoreU64ValTerm a := hU64 a (by simp)
      have hAsU64 : ∀ x ∈ as, CoreU64ValTerm x :=
        fun x hx => hU64 x (by simp [hx])
      have _hPos : 0 < termSize a := termSize_pos a
      unfold eraseCallArgs at hEr
      simp only [Bind.bind, Except.bind] at hEr
      cases hChk : checkErased prog.caps p.mult p.ty with
      | error e =>
        simp [hChk] at hEr
      | ok erased =>
        have hErEq := checkErased_ok hChk
        simp only [hChk] at hEr
        cases erased with
        | true =>
          simp only [↓reduceIte] at hEr
          simp only [keptParamsCount, ← hErEq, ↓reduceIte]
          exact eraseCallArgs_hasType hAsU64 hEr
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hEr
          cases hAEr : eraseExpr prog bound mask a with
          | error e =>
            simp [hAEr] at hEr
          | ok ra =>
            cases hRestEr : eraseCallArgs prog bound mask ps as with
            | error e =>
              simp [hAEr, hRestEr] at hEr
            | ok rest =>
              simp only [hAEr, hRestEr, Except.ok.injEq] at hEr
              subst hEr
              have hATy := eraseExpr_hasType hAU64 hAEr
              have hRestTy := eraseCallArgs_hasType hAsU64 hRestEr
              simp only [keptParamsCount, ← hErEq, Bool.false_eq_true,
                ↓reduceIte, List.replicate_succ]
              exact .cons hATy hRestTy
  termination_by (2 * sumTermSize args + 1, 0)
  decreasing_by
    all_goals
      (try dsimp only [sumTermSize] at *)
      exact Prod.Lex.left _ _ (by omega)
end

private theorem eraseProgram_ok {prog : CProgram} {rProg : RProgram}
    (hErase : eraseProgram prog = .ok rProg) :
    ∃ (mainDef : CDef) (mainMask : List Bool) (funcs : Array RFunc),
      prog.defs[prog.mainId]? = some mainDef ∧
      buildParamMask prog.caps mainDef.params = .ok mainMask ∧
      mainMask.any _root_.id = false ∧
      mainDef.params.any (fun p => p.mult == .zero) = false ∧
      eraseDefsAux prog 0 #[] = .ok funcs ∧
      rProg = { funcs := funcs, mainId := prog.mainId } := by
  unfold eraseProgram at hErase
  cases hMainDef : prog.defs[prog.mainId]? with
  | none => simp [hMainDef] at hErase
  | some mainDef =>
    simp only [hMainDef, Bind.bind, Except.bind] at hErase
    cases hMask : buildParamMask prog.caps mainDef.params with
    | error e => simp [hMask] at hErase
    | ok mainMask =>
      simp only [hMask] at hErase
      by_cases hAny : mainMask.any _root_.id = true
      · simp [hAny] at hErase
      · have hAnyFalse : mainMask.any _root_.id = false := by
          cases h : mainMask.any _root_.id with
          | true => exact absurd h hAny
          | false => rfl
        simp only [hAnyFalse, Bool.false_eq_true, ↓reduceIte] at hErase
        by_cases hZero :
            mainDef.params.any (fun p => p.mult == .zero) = true
        · simp [hZero] at hErase
        · have hZeroFalse :
              mainDef.params.any (fun p => p.mult == .zero) = false := by
            cases h : mainDef.params.any (fun p => p.mult == .zero) with
            | true => exact absurd h hZero
            | false => rfl
          simp only [hZeroFalse, Bool.false_eq_true, ↓reduceIte] at hErase
          cases hAux : eraseDefsAux prog 0 #[] with
          | error e => simp [hAux] at hErase
          | ok funcs =>
            simp only [hAux, Except.ok.injEq] at hErase
            exact ⟨mainDef, mainMask, funcs, rfl, hMask, hAnyFalse,
              hZeroFalse, rfl, hErase.symm⟩

/-- Well-formedness of erased runtime programs; acyclicity and arity
    constraints are established directly by `eraseProgram`. -/
public theorem eraseProgram_wellFormed {prog : CProgram} {rProg : RProgram}
    (hU64 : CoreU64Prog prog)
    (hErase : eraseProgram prog = .ok rProg) :
    WellFormed rProg := by
  obtain ⟨mainDef, mainMask, funcs, hMainDef, hMask, hAnyFalse, _, hAux,
    hEq⟩ := eraseProgram_ok hErase
  subst hEq
  have hMaskEq := buildParamMask_ok hMask
  obtain ⟨hSize, _, hElem⟩ :=
    eraseDefsAux_ok prog prog.defs.size 0 #[] funcs rfl rfl
      (Nat.zero_le _) hAux
  have hMainLt : prog.mainId < prog.defs.size := by
    cases hLt : decide (prog.mainId < prog.defs.size) with
    | true => exact of_decide_eq_true hLt
    | false =>
      have hGe : prog.defs.size ≤ prog.mainId :=
        Nat.le_of_not_lt (of_decide_eq_false hLt)
      simp [Array.getElem?_eq_none hGe] at hMainDef
  have hMainEq : prog.defs[prog.mainId] = mainDef := by
    have hSome : some prog.defs[prog.mainId] = some mainDef := by
      rw [← Array.getElem?_eq_getElem hMainLt, hMainDef]
    exact Option.some.inj hSome
  have hSigsSize : funcs.size = (buildSigs prog).size := by
    rw [hSize, buildSigs_size]
  refine .intro (buildSigs prog) ?_
  refine
    { size_eq := hSigsSize
      main_lt := by simpa [hSize] using hMainLt
      main_params := ?_
      funcs_typed := ?_ }
  · have hSigGet := buildSigs_get hMainLt
    rw [hSigGet]
    dsimp only
    rw [hMaskEq] at hAnyFalse
    rw [hMainEq, keptMask_filter_length,
      keptParamsCount_all_erased hAnyFalse]
    rfl
  · intro fid hFid
    have hFidDefs : fid < prog.defs.size := by
      simpa [hSize] using hFid
    obtain ⟨rf, hErDef, hRfGet⟩ :=
      hElem fid (Nat.zero_le _) hFidDefs
    have hFuncsEq : funcs[fid] = rf := by
      have hSome : some funcs[fid] = some rf := by
        rw [← Array.getElem?_eq_getElem hFid, hRfGet]
      exact Option.some.inj hSome
    obtain ⟨hRfArity, hRfBody⟩ := eraseDef_ok hErDef
    have hSigGet := buildSigs_get hFidDefs
    have hArity :
        (funcs[fid]).arity =
          ((buildSigs prog)[fid]'(hSigsSize ▸ hFid)).params.length := by
      rw [hFuncsEq, hRfArity, hSigGet]
      simp
    have hBodyTy :=
      eraseExpr_hasType (hU64.defs_u64 fid hFidDefs) hRfBody
    refine
      { arity_eq := hArity
        body_typed := ?_ }
    rw [hFuncsEq, hSigGet]
    simpa using hBodyTy

/-- Derives `rProg.mainId < rProg.funcs.size` from successful erasure. -/
public theorem eraseProgram_main_lt {prog : CProgram} {rProg : RProgram}
    (hErase : eraseProgram prog = .ok rProg) :
    rProg.mainId < rProg.funcs.size := by
  obtain ⟨_, _, funcs, hMainDef, _, _, _, hAux, hEq⟩ :=
    eraseProgram_ok hErase
  subst hEq
  obtain ⟨hSize, _, _⟩ :=
    eraseDefsAux_ok prog prog.defs.size 0 #[] funcs rfl rfl
      (Nat.zero_le _) hAux
  have hMainLt : prog.mainId < prog.defs.size := by
    cases hLt : decide (prog.mainId < prog.defs.size) with
    | true => exact of_decide_eq_true hLt
    | false =>
      have hGe : prog.defs.size ≤ prog.mainId :=
        Nat.le_of_not_lt (of_decide_eq_false hLt)
      simp [Array.getElem?_eq_none hGe] at hMainDef
  simpa [hSize] using hMainLt

/-- Composes erasure well-formedness with `Proof.Runtime.eval_correct`. -/
public theorem eraseProgram_eval_correct {prog : CProgram} {rProg : RProgram}
    (hU64 : CoreU64Prog prog)
    (hErase : eraseProgram prog = .ok rProg)
    (res : Except Trap Value) :
    Fun.Runtime.eval rProg = res ↔
      Steps rProg (initState rProg (eraseProgram_main_lt hErase))
        (finalState res) :=
  eval_correct (eraseProgram_wellFormed hU64 hErase)
    (eraseProgram_main_lt hErase) res

mutual
  private theorem eraseExpr_trapFree {prog : CProgram} {bound : Nat}
      {mask : List Bool} {t : Term} {re : RExpr}
      (hPure : CorePureTerm t)
      (hEr : eraseExpr prog bound mask t = .ok re) :
      RuntimeTrapFree re := by
    match hTerm : t with
    | .var ix =>
      subst hTerm
      simp only [eraseExpr, Bind.bind, Except.bind] at hEr
      cases hVar : eraseVar ix 0 mask with
      | error e => simp [hVar] at hEr
      | ok rIx =>
        simp only [hVar, Except.ok.injEq] at hEr
        subst hEr
        exact .var rIx
    | .letIn mult ty val body =>
      subst hTerm
      cases hPure with
      | letIn _ hValPure hBodyPure =>
        unfold eraseExpr at hEr
        simp only [Bind.bind, Except.bind] at hEr
        cases hChk : checkErased prog.caps mult ty with
        | error e => simp [hChk] at hEr
        | ok erased =>
          simp only [hChk] at hEr
          cases erased with
          | true =>
            simp only [↓reduceIte] at hEr
            exact eraseExpr_trapFree hBodyPure hEr
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hEr
            cases hValEr : eraseExpr prog bound mask val with
            | error e => simp [hValEr] at hEr
            | ok rVal =>
              cases hBodyEr : eraseExpr prog bound (true :: mask) body with
              | error e => simp [hValEr, hBodyEr] at hEr
              | ok rBody =>
                simp only [hValEr, hBodyEr, Except.ok.injEq] at hEr
                subst hEr
                exact .letIn (eraseExpr_trapFree hValPure hValEr)
                  (eraseExpr_trapFree hBodyPure hBodyEr)
    | .u64Lit v =>
      subst hTerm
      simp only [eraseExpr, Except.ok.injEq] at hEr
      subst hEr
      exact .num v
    | .unitLit =>
      subst hTerm
      simp only [eraseExpr, Except.ok.injEq] at hEr
      subst hEr
      exact .unit
    | .boolLit b =>
      subst hTerm
      simp only [eraseExpr, Except.ok.injEq] at hEr
      subst hEr
      exact .bool b
    | .unitRec motive scrut body =>
      subst hTerm
      cases hPure with
      | unitRec _ hScrutPure hBodyPure =>
        unfold eraseExpr at hEr
        simp only [Bind.bind, Except.bind] at hEr
        cases hScrutEr : eraseExpr prog bound mask scrut with
        | error e => simp [hScrutEr] at hEr
        | ok rs =>
          cases hBodyEr : eraseExpr prog bound mask body with
          | error e => simp [hScrutEr, hBodyEr] at hEr
          | ok rb =>
            simp only [hScrutEr, hBodyEr, Except.ok.injEq] at hEr
            subst hEr
            exact .seq (eraseExpr_trapFree hScrutPure hScrutEr)
              (eraseExpr_trapFree hBodyPure hBodyEr)
    | .boolRec motive scrut thenBranch elseBranch =>
      subst hTerm
      cases hPure with
      | boolRec _ hScrutPure hThenPure hElsePure =>
        unfold eraseExpr at hEr
        simp only [Bind.bind, Except.bind] at hEr
        cases hScrutEr : eraseExpr prog bound mask scrut with
        | error e => simp [hScrutEr] at hEr
        | ok rc =>
          cases hThenEr : eraseExpr prog bound (false :: mask) thenBranch with
          | error e => simp [hScrutEr, hThenEr] at hEr
          | ok rt =>
            cases hElseEr :
                eraseExpr prog bound (false :: mask) elseBranch with
            | error e => simp [hScrutEr, hThenEr, hElseEr] at hEr
            | ok re' =>
              simp only [hScrutEr, hThenEr, hElseEr, Except.ok.injEq] at hEr
              subst hEr
              exact .ifElse (eraseExpr_trapFree hScrutPure hScrutEr)
                (eraseExpr_trapFree hThenPure hThenEr)
                (eraseExpr_trapFree hElsePure hElseEr)
    | .neverRec motive scrut =>
      subst hTerm
      cases hPure with
      | neverRec _ hScrutPure =>
        unfold eraseExpr at hEr
        exact eraseExpr_trapFree hScrutPure hEr
    | .ann inner _ =>
      subst hTerm
      cases hPure with
      | ann hInnerPure _ =>
        unfold eraseExpr at hEr
        exact eraseExpr_trapFree hInnerPure hEr
    | .primBin op l r capArg =>
      subst hTerm
      cases hPure with
      | primBinNone hOp hLPure hRPure =>
        unfold eraseExpr at hEr
        cases hOpEr : erasePrimBinOp op none with
        | none => simp [hOpEr] at hEr
        | some rOp =>
          simp only [hOpEr, Bind.bind, Except.bind] at hEr
          cases hLEr : eraseExpr prog bound mask l with
          | error e => simp [hLEr] at hEr
          | ok rl =>
            cases hREr : eraseExpr prog bound mask r with
            | error e => simp [hLEr, hREr] at hEr
            | ok rr =>
              simp only [hLEr, hREr, Except.ok.injEq] at hEr
              subst hEr
              exact .bin (erasePrimBinOp_pure hOp hOpEr)
                (eraseExpr_trapFree hLPure hLEr)
                (eraseExpr_trapFree hRPure hREr)
    | .app fn arg =>
      subst hTerm
      cases hPure with
      | app hFnPure hArgPure =>
        have hSpinePure := collectAppSpine_pure hFnPure (fun a ha => by
          cases List.mem_singleton.mp ha
          exact hArgPure)
        have hb := collectAppSpine_bound fn [arg]
        unfold eraseExpr at hEr
        dsimp only at hEr
        cases hHead : (collectAppSpine fn [arg]).1 with
        | defRef targetId =>
          rw [hHead] at hEr
          cases hDef : prog.defs[targetId]? with
          | none => simp [hDef] at hEr
          | some d =>
            simp only [hDef] at hEr
            by_cases hBound : targetId < bound
            · simp only [hBound, ↓reduceIte] at hEr
              by_cases hLen :
                  ((collectAppSpine fn [arg]).2.length == d.params.length) =
                    true
              · simp only [hLen, ↓reduceIte, Bind.bind, Except.bind] at hEr
                cases hArgsEr :
                    eraseCallArgs prog bound mask d.params
                      (collectAppSpine fn [arg]).2 with
                | error e => simp [hArgsEr] at hEr
                | ok rArgs =>
                  simp only [hArgsEr, Except.ok.injEq] at hEr
                  subst hEr
                  have _hPos :
                      2 * sumTermSize (collectAppSpine fn [arg]).2 + 1 <
                        2 * termSize (.app fn arg) := by
                    simp only [sumTermSize, termSize] at hb ⊢
                    omega
                  exact .call (eraseCallArgs_trapFree hSpinePure.2 hArgsEr)
              · simp [hLen] at hEr
            · simp [hBound] at hEr
        | space _ | cap | u64Ty | unitTy | unitLit | unitRec _ _ _
        | boolTy | boolLit _ | boolRec _ _ _ _ | neverTy | neverRec _ _
        | trapAbort _ _ | ann _ _ | capRef _ | pi _ _ _ _ | lam _ | app _ _
        | var _ | letIn _ _ _ _ | u64Lit _ | primBin _ _ _ _ | sigma _ _ _ _
        | pair _ _ _ _ | fst _ _ _ | snd _ _ _ | liftTy _ _ | lift _
        | lower _ | prop | isTrue _ | trueIntro | divUnchecked _ _ _ =>
          simp [hHead] at hEr
    | .defRef targetId =>
      subst hTerm
      unfold eraseExpr at hEr
      cases hDef : prog.defs[targetId]? with
      | none => simp [hDef] at hEr
      | some d =>
        simp only [hDef] at hEr
        by_cases hBound : targetId < bound
        · simp only [hBound, ↓reduceIte] at hEr
          by_cases hEmpty : d.params.isEmpty = true
          · simp only [hEmpty, ↓reduceIte, Except.ok.injEq] at hEr
            subst hEr
            exact .call (fun _ hMem => by simp at hMem)
          · simp [hEmpty] at hEr
        · simp [hBound] at hEr
    | .pair m1 m2 a b =>
      subst hTerm
      cases hPure with
      | pair hAPure hBPure =>
        unfold eraseExpr at hEr
        split at hEr
        · simp only [Bind.bind, Except.bind] at hEr
          cases hAEr : eraseExpr prog bound mask a with
          | error e => simp [hAEr] at hEr
          | ok ra =>
            cases hBEr : eraseExpr prog bound mask b with
            | error e => simp [hAEr, hBEr] at hEr
            | ok rb =>
              simp only [hAEr, hBEr, Except.ok.injEq] at hEr
              subst hEr
              exact .pair (eraseExpr_trapFree hAPure hAEr)
                (eraseExpr_trapFree hBPure hBEr)
        · split at hEr
          · exact eraseExpr_trapFree hAPure hEr
          · split at hEr
            · exact eraseExpr_trapFree hBPure hEr
            · simp only [Except.ok.injEq] at hEr
              subst hEr
              exact .unit
    | .fst m1 m2 p =>
      subst hTerm
      cases hPure with
      | fst hPPure =>
        unfold eraseExpr at hEr
        split at hEr
        · simp at hEr
        · split at hEr
          · exact eraseExpr_trapFree hPPure hEr
          · simp only [Bind.bind, Except.bind] at hEr
            cases hPEr : eraseExpr prog bound mask p with
            | error e => simp [hPEr] at hEr
            | ok rp =>
              simp only [hPEr, Except.ok.injEq] at hEr
              subst hEr
              exact .fst (eraseExpr_trapFree hPPure hPEr)
    | .snd m1 m2 p =>
      subst hTerm
      cases hPure with
      | snd hPPure =>
        unfold eraseExpr at hEr
        split at hEr
        · simp at hEr
        · split at hEr
          · exact eraseExpr_trapFree hPPure hEr
          · simp only [Bind.bind, Except.bind] at hEr
            cases hPEr : eraseExpr prog bound mask p with
            | error e => simp [hPEr] at hEr
            | ok rp =>
              simp only [hPEr, Except.ok.injEq] at hEr
              subst hEr
              exact .snd (eraseExpr_trapFree hPPure hPEr)
    | .lift v =>
      subst hTerm
      cases hPure with
      | lift hVPure =>
        unfold eraseExpr at hEr
        exact eraseExpr_trapFree hVPure hEr
    | .lower v =>
      subst hTerm
      cases hPure with
      | lower hVPure =>
        unfold eraseExpr at hEr
        exact eraseExpr_trapFree hVPure hEr
    | .space _ | .cap | .u64Ty | .unitTy | .boolTy | .neverTy | .capRef _
    | .pi _ _ _ _ | .lam _ | .sigma _ _ _ _ | .liftTy _ _
    | .prop | .isTrue _ | .trueIntro =>
      subst hTerm
      simp [eraseExpr] at hEr
    | .trapAbort _ _ | .divUnchecked _ _ _ =>
      cases hPure
  termination_by 2 * termSize t
  decreasing_by
    all_goals
      (try dsimp only [termSize, sumTermSize] at *)
      omega

  private theorem eraseCallArgs_trapFree {prog : CProgram} {bound : Nat}
      {mask : List Bool} {params : List CParam} {args : List Term}
      {rArgs : List RExpr}
      (hPure : ∀ a ∈ args, CorePureTerm a)
      (hEr : eraseCallArgs prog bound mask params args = .ok rArgs) :
      ∀ a ∈ rArgs, RuntimeTrapFree a := by
    match hPs : params, hAs : args with
    | [], [] =>
      simp only [eraseCallArgs, Except.ok.injEq] at hEr
      subst hEr
      intro a ha
      simp at ha
    | [], _ :: _ =>
      simp [eraseCallArgs] at hEr
    | _ :: _, [] =>
      simp [eraseCallArgs] at hEr
    | p :: ps, a :: as =>
      subst hPs hAs
      have hAPure : CorePureTerm a := hPure a (by simp)
      have hAsPure : ∀ x ∈ as, CorePureTerm x :=
        fun x hx => hPure x (by simp [hx])
      have _hPos : 0 < termSize a := termSize_pos a
      unfold eraseCallArgs at hEr
      simp only [Bind.bind, Except.bind] at hEr
      cases hChk : checkErased prog.caps p.mult p.ty with
      | error e => simp [hChk] at hEr
      | ok erased =>
        simp only [hChk] at hEr
        cases erased with
        | true =>
          simp only [↓reduceIte] at hEr
          exact eraseCallArgs_trapFree hAsPure hEr
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hEr
          cases hAEr : eraseExpr prog bound mask a with
          | error e => simp [hAEr] at hEr
          | ok ra =>
            cases hRestEr : eraseCallArgs prog bound mask ps as with
            | error e => simp [hAEr, hRestEr] at hEr
            | ok rest =>
              simp only [hAEr, hRestEr, Except.ok.injEq] at hEr
              subst hEr
              intro x hx
              simp only [List.mem_cons] at hx
              cases hx with
              | inl hEq =>
                subst hEq
                exact eraseExpr_trapFree hAPure hAEr
              | inr hMem =>
                exact eraseCallArgs_trapFree hAsPure hRestEr x hMem
  termination_by 2 * sumTermSize args + 1
  decreasing_by
    all_goals
      (try dsimp only [sumTermSize] at *)
      omega
end

/-- Pure Core TT programs erase to trap-free runtime programs. -/
public theorem eraseProgram_trapFree {prog : CProgram} {rProg : RProgram}
    (hPure : CorePure prog)
    (hErase : eraseProgram prog = .ok rProg) :
    RProgramTrapFree rProg := by
  obtain ⟨_, _, funcs, _, _, _, _, hAux, hEq⟩ := eraseProgram_ok hErase
  subst hEq
  obtain ⟨hSize, _, hElem⟩ :=
    eraseDefsAux_ok prog prog.defs.size 0 #[] funcs rfl rfl
      (Nat.zero_le _) hAux
  refine ⟨?_⟩
  intro fid hFid
  have hFidDefs : fid < prog.defs.size := by
    simpa [hSize] using hFid
  obtain ⟨rf, hErDef, hRfGet⟩ :=
    hElem fid (Nat.zero_le _) hFidDefs
  have hFuncsEq : funcs[fid] = rf := by
    have hSome : some funcs[fid] = some rf := by
      rw [← Array.getElem?_eq_getElem hFid, hRfGet]
    exact Option.some.inj hSome
  obtain ⟨_, hRfBody⟩ := eraseDef_ok hErDef
  rw [hFuncsEq]
  exact eraseExpr_trapFree (hPure.defs_pure fid hFidDefs) hRfBody

mutual
  private theorem evalExpr_trapFree_ok {rProg : RProgram}
      (hTf : RProgramTrapFree rProg) (bound : Nat) (env : List Value)
      {expr : RExpr} (hExpr : RuntimeTrapFree expr) :
      ∃ v, Fun.Runtime.evalExpr rProg bound env expr = .ok v := by
    cases hExpr with
    | num v => exact ⟨.u64 v, by simp [Fun.Runtime.evalExpr]⟩
    | bool b => exact ⟨.bool b, by simp [Fun.Runtime.evalExpr]⟩
    | unit => exact ⟨.unit, by simp [Fun.Runtime.evalExpr]⟩
    | var idx =>
      simp only [Fun.Runtime.evalExpr]
      cases env[idx]? with
      | none => exact ⟨.u64 0, rfl⟩
      | some v => exact ⟨v, rfl⟩
    | @letIn val body hVal hBody =>
      obtain ⟨v, hv⟩ := evalExpr_trapFree_ok hTf bound env hVal
      obtain ⟨w, hw⟩ := evalExpr_trapFree_ok hTf bound (v :: env) hBody
      exact ⟨w, by simp [Fun.Runtime.evalExpr, Bind.bind, Except.bind, hv, hw]⟩
    | @seq first second hFirst hSecond =>
      obtain ⟨_, hF⟩ := evalExpr_trapFree_ok hTf bound env hFirst
      obtain ⟨v, hS⟩ := evalExpr_trapFree_ok hTf bound env hSecond
      exact ⟨v, by simp [Fun.Runtime.evalExpr, Bind.bind, Except.bind, hF, hS]⟩
    | @ifElse cond thenBranch elseBranch hC hT hE =>
      obtain ⟨cv, hcv⟩ := evalExpr_trapFree_ok hTf bound env hC
      simp only [Fun.Runtime.evalExpr, Bind.bind, Except.bind, hcv]
      cases cv with
      | bool b =>
        cases b with
        | false => exact evalExpr_trapFree_ok hTf bound env hE
        | true => exact evalExpr_trapFree_ok hTf bound env hT
      | u64 _ | unit | pair _ _ => exact ⟨.u64 0, rfl⟩
    | @bin op l r hOp hL hR =>
      obtain ⟨lv, hlv⟩ := evalExpr_trapFree_ok hTf bound env hL
      obtain ⟨rv, hrv⟩ := evalExpr_trapFree_ok hTf bound env hR
      cases hOp <;> cases lv <;> cases rv <;>
        (simp only [Fun.Runtime.evalExpr, Bind.bind, Except.bind, hlv, hrv];
          exact ⟨_, rfl⟩)
    | @call targetId args hArgs =>
      simp only [Fun.Runtime.evalExpr]
      by_cases hBound : targetId < bound
      · by_cases hFuncs : targetId < rProg.funcs.size
        · obtain ⟨argVals, hArgVals⟩ :=
            evalArgs_trapFree_ok hTf bound env hArgs
          simp only [hBound, hFuncs, ↓reduceDIte, Bind.bind, Except.bind,
            hArgVals]
          by_cases hLen :
              (argVals.length == (rProg.funcs[targetId]).arity) = true
          · simp only [hLen, ↓reduceIte]
            exact evalExpr_trapFree_ok hTf targetId argVals.reverse
              (hTf.funcs_trapFree targetId hFuncs)
          · simp only [hLen, Bool.false_eq_true, ↓reduceIte]
            exact ⟨.u64 0, rfl⟩
        · simp [hBound, hFuncs]
      · simp [hBound]
    | @pair a b hA hB =>
      obtain ⟨va, ha⟩ := evalExpr_trapFree_ok hTf bound env hA
      obtain ⟨vb, hb⟩ := evalExpr_trapFree_ok hTf bound env hB
      exact ⟨.pair va vb, by
        simp [Fun.Runtime.evalExpr, Bind.bind, Except.bind, ha, hb]⟩
    | @fst p hP =>
      obtain ⟨vp, hp⟩ := evalExpr_trapFree_ok hTf bound env hP
      simp only [Fun.Runtime.evalExpr, Bind.bind, Except.bind, hp]
      cases vp with
      | pair va _ => exact ⟨va, rfl⟩
      | u64 _ | bool _ | unit => exact ⟨.u64 0, rfl⟩
    | @snd p hP =>
      obtain ⟨vp, hp⟩ := evalExpr_trapFree_ok hTf bound env hP
      simp only [Fun.Runtime.evalExpr, Bind.bind, Except.bind, hp]
      cases vp with
      | pair _ vb => exact ⟨vb, rfl⟩
      | u64 _ | bool _ | unit => exact ⟨.u64 0, rfl⟩
  termination_by (bound, sizeOf expr)

  private theorem evalArgs_trapFree_ok {rProg : RProgram}
      (hTf : RProgramTrapFree rProg) (bound : Nat) (env : List Value)
      {args : List RExpr} (hArgs : ∀ a ∈ args, RuntimeTrapFree a) :
      ∃ vs, Fun.Runtime.evalArgs rProg bound env args = .ok vs := by
    cases args with
    | nil => exact ⟨[], by simp [Fun.Runtime.evalArgs]⟩
    | cons a rest =>
      have hA : RuntimeTrapFree a := hArgs a (by simp)
      have hRest : ∀ x ∈ rest, RuntimeTrapFree x :=
        fun x hx => hArgs x (by simp [hx])
      obtain ⟨v, hv⟩ := evalExpr_trapFree_ok hTf bound env hA
      obtain ⟨vs, hvs⟩ := evalArgs_trapFree_ok hTf bound env hRest
      exact ⟨v :: vs, by
        simp [Fun.Runtime.evalArgs, Bind.bind, Except.bind, hv, hvs]⟩
  termination_by (bound, sizeOf args)
end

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

private theorem step_preserves_trapFree {rProg : RProgram}
    (hTf : RProgramTrapFree rProg) {s1 s2 : State}
    (hState : StateTrapFree s1) (hStep : Step rProg s1 s2) :
    StateTrapFree s2 := by
  cases hStep with
  | num | bool | unit | var =>
    cases hState with
    | eval _ _ hk => exact .ret _ hk
  | trap =>
    cases hState with
    | eval _ hExpr _ => cases hExpr
  | letIn =>
    cases hState with
    | eval _ hExpr hk =>
      cases hExpr with
      | letIn hVal hBody =>
        refine .eval _ hVal (fun f hf => ?_)
        cases List.mem_cons.mp hf with
        | inl hEq => subst hEq; exact .letBody _ hBody
        | inr hMem => exact hk f hMem
  | retLetBody =>
    cases hState with
    | ret _ hk =>
      cases hk _ List.mem_cons_self with
      | letBody _ hBody =>
        exact .eval _ hBody (fun f hf => hk f (by simp [hf]))
  | seq =>
    cases hState with
    | eval _ hExpr hk =>
      cases hExpr with
      | seq hFirst hSecond =>
        refine .eval _ hFirst (fun f hf => ?_)
        cases List.mem_cons.mp hf with
        | inl hEq => subst hEq; exact .seqR _ hSecond
        | inr hMem => exact hk f hMem
  | retSeq =>
    cases hState with
    | ret _ hk =>
      cases hk _ List.mem_cons_self with
      | seqR _ hSecond =>
        exact .eval _ hSecond (fun f hf => hk f (by simp [hf]))
  | ifElse =>
    cases hState with
    | eval _ hExpr hk =>
      cases hExpr with
      | ifElse hC hT hE =>
        refine .eval _ hC (fun f hf => ?_)
        cases List.mem_cons.mp hf with
        | inl hEq => subst hEq; exact .ifBranch _ hT hE
        | inr hMem => exact hk f hMem
  | retIfTrue =>
    cases hState with
    | ret _ hk =>
      cases hk _ List.mem_cons_self with
      | ifBranch _ hT _ =>
        exact .eval _ hT (fun f hf => hk f (by simp [hf]))
  | retIfFalse =>
    cases hState with
    | ret _ hk =>
      cases hk _ List.mem_cons_self with
      | ifBranch _ _ hE =>
        exact .eval _ hE (fun f hf => hk f (by simp [hf]))
  | bin =>
    cases hState with
    | eval _ hExpr hk =>
      cases hExpr with
      | bin hOp hL hR =>
        refine .eval _ hL (fun f hf => ?_)
        cases List.mem_cons.mp hf with
        | inl hEq => subst hEq; exact .binLeft _ hOp hR
        | inr hMem => exact hk f hMem
  | retBinLeft =>
    cases hState with
    | ret _ hk =>
      cases hk _ List.mem_cons_self with
      | binLeft _ hOp hR =>
        refine .eval _ hR (fun f hf => ?_)
        cases List.mem_cons.mp hf with
        | inl hEq => subst hEq; exact .binRight _ hOp
        | inr hMem => exact hk f (by simp [hMem])
  | retBinWrappingAdd | retBinEq | retBinNe | retBinLt | retBinLe =>
    cases hState with
    | ret _ hk => exact .ret _ (fun f hf => hk f (by simp [hf]))
  | retBinCheckedAddOk | retBinCheckedAddOverflow
  | retBinCheckedDivOk | retBinCheckedDivZero
  | retBinDivUncheckedOk | retBinDivUncheckedZero =>
    cases hState with
    | ret _ hk =>
      have hTop := hk _ List.mem_cons_self
      cases hTop with
      | binRight _ hOp => cases hOp
  | callEmpty hLt _ =>
    cases hState with
    | eval _ _ hk =>
      exact .eval _ (hTf.funcs_trapFree _ hLt) hk
  | callCons _ _ =>
    cases hState with
    | eval _ hExpr hk =>
      cases hExpr with
      | call hArgs =>
        refine .eval _ (hArgs _ List.mem_cons_self) (fun f hf => ?_)
        cases List.mem_cons.mp hf with
        | inl hEq =>
          subst hEq
          exact .callArg _ _ _ (fun x hx => hArgs x (by simp [hx]))
        | inr hMem => exact hk f hMem
  | retCallArgNext =>
    cases hState with
    | ret _ hk =>
      cases hk _ List.mem_cons_self with
      | callArg _ _ _ hRest =>
        refine .eval _ (hRest _ List.mem_cons_self) (fun f hf => ?_)
        cases List.mem_cons.mp hf with
        | inl hEq =>
          subst hEq
          exact .callArg _ _ _ (fun x hx => hRest x (by simp [hx]))
        | inr hMem => exact hk f (by simp [hMem])
  | retCallArgDone hLt =>
    cases hState with
    | ret _ hk =>
      exact .eval _ (hTf.funcs_trapFree _ hLt)
        (fun f hf => hk f (by simp [hf]))
  | pair =>
    cases hState with
    | eval _ hExpr hk =>
      cases hExpr with
      | pair hA hB =>
        refine .eval _ hA (fun f hf => ?_)
        cases List.mem_cons.mp hf with
        | inl hEq => subst hEq; exact .pairLeft _ hB
        | inr hMem => exact hk f hMem
  | retPairLeft =>
    cases hState with
    | ret _ hk =>
      cases hk _ List.mem_cons_self with
      | pairLeft _ hB =>
        refine .eval _ hB (fun f hf => ?_)
        cases List.mem_cons.mp hf with
        | inl hEq => subst hEq; exact .pairRight _
        | inr hMem => exact hk f (by simp [hMem])
  | retPairRight =>
    cases hState with
    | ret _ hk => exact .ret _ (fun f hf => hk f (by simp [hf]))
  | fst =>
    cases hState with
    | eval _ hExpr hk =>
      cases hExpr with
      | fst hP =>
        refine .eval _ hP (fun f hf => ?_)
        cases List.mem_cons.mp hf with
        | inl hEq => subst hEq; exact .fstFrame
        | inr hMem => exact hk f hMem
  | retFst =>
    cases hState with
    | ret _ hk => exact .ret _ (fun f hf => hk f (by simp [hf]))
  | snd =>
    cases hState with
    | eval _ hExpr hk =>
      cases hExpr with
      | snd hP =>
        refine .eval _ hP (fun f hf => ?_)
        cases List.mem_cons.mp hf with
        | inl hEq => subst hEq; exact .sndFrame
        | inr hMem => exact hk f hMem
  | retSnd =>
    cases hState with
    | ret _ hk => exact .ret _ (fun f hf => hk f (by simp [hf]))
  | trapBubble =>
    cases hState

private theorem steps_preserves_trapFree {rProg : RProgram}
    (hTf : RProgramTrapFree rProg) {s1 s2 : State}
    (hState : StateTrapFree s1) (hSteps : Steps rProg s1 s2) :
    StateTrapFree s2 := by
  induction hSteps with
  | refl => exact hState
  | step hStep _ ih =>
    exact ih (step_preserves_trapFree hTf hState hStep)

/-- Pure Core TT programs that erase successfully always evaluate to a
    value without trapping in both `Fun.Runtime.eval` and CEK semantics. -/
public theorem eraseProgram_pure_trap_freedom {prog : CProgram}
    {rProg : RProgram}
    (hPure : CorePure prog)
    (hErase : eraseProgram prog = .ok rProg) :
    (∃ v, Fun.Runtime.eval rProg = .ok v) ∧
      (∀ t : Trap,
        ¬ Steps rProg (initState rProg (eraseProgram_main_lt hErase))
          (finalState (.error t))) := by
  have hTf := eraseProgram_trapFree hPure hErase
  have hMain := eraseProgram_main_lt hErase
  have hEvalOk : ∃ v, Fun.Runtime.eval rProg = .ok v := by
    unfold Fun.Runtime.eval
    simp only [hMain, ↓reduceDIte]
    exact evalExpr_trapFree_ok hTf rProg.mainId []
      (hTf.funcs_trapFree rProg.mainId hMain)
  refine ⟨hEvalOk, ?_⟩
  intro t hSteps
  have hInit : StateTrapFree (initState rProg hMain) :=
    .eval [] (hTf.funcs_trapFree rProg.mainId hMain) (fun _ hf => by simp at hf)
  have hEnd := steps_preserves_trapFree hTf hInit hSteps
  cases hEnd

end Proof.Lower
