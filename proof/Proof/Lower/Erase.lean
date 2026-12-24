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
    CoreNoCapTerm dom → CoreNoCapTerm cod → CoreNoCapTerm (.pi k m dom cod)
  | lam {body : Term} : CoreNoCapTerm body → CoreNoCapTerm (.lam body)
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
    CoreNoCapTerm term → CoreNoCapTerm ty → CoreNoCapTerm (.ann term ty)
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
  | lift {val : Term} : CoreNoCapTerm val → CoreNoCapTerm (.lift val)
  | lower {val : Term} : CoreNoCapTerm val → CoreNoCapTerm (.lower val)
  | prop : CoreNoCapTerm .prop
  | isTrue {c : Term} : CoreNoCapTerm c → CoreNoCapTerm (.isTrue c)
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
    CorePureTerm dom → CorePureTerm cod → CorePureTerm (.pi k m dom cod)
  | lam {body : Term} : CorePureTerm body → CorePureTerm (.lam body)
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
    CorePureTerm term → CorePureTerm ty → CorePureTerm (.ann term ty)
  | primBinNone {op : CoreBinOp} {l r : Term} :
    IsPureBinOp op → CorePureTerm l → CorePureTerm r →
    CorePureTerm (.primBin op l r none)
  | sigma {m1 m2 : Mult} {fstTy sndTy : Term} :
    CorePureTerm fstTy → CorePureTerm sndTy →
    CorePureTerm (.sigma m1 m2 fstTy sndTy)
  | pair {m1 m2 : Mult} {fst snd : Term} :
    CorePureTerm fst → CorePureTerm snd → CorePureTerm (.pair m1 m2 fst snd)
  | fst {m1 m2 : Mult} {p : Term} : CorePureTerm p → CorePureTerm (.fst m1 m2 p)
  | snd {m1 m2 : Mult} {p : Term} : CorePureTerm p → CorePureTerm (.snd m1 m2 p)
  | liftTy (delta : Nat) {ty : Term} :
    CorePureTerm ty → CorePureTerm (.liftTy delta ty)
  | lift {val : Term} : CorePureTerm val → CorePureTerm (.lift val)
  | lower {val : Term} : CorePureTerm val → CorePureTerm (.lower val)
  | prop : CorePureTerm .prop
  | isTrue {c : Term} : CorePureTerm c → CorePureTerm (.isTrue c)
  | trueIntro : CorePureTerm .trueIntro

/-- A `CoreNoCapTerm` without `.divUnchecked` is a `CorePureTerm`. -/
public theorem coreNoCapTerm_noDivUnchecked_is_corePureTerm {t : Term}
    (hNoCap : CoreNoCapTerm t) (hNoDiv : noDivUnchecked t = true) :
    CorePureTerm t := by
  induction hNoCap with
  | divUnchecked => simp [noDivUnchecked] at hNoDiv
  | _ =>
    simp_all only [noDivUnchecked, Bool.and_eq_true, Bool.and_true,
      true_implies]
    constructor <;> assumption

/-- Pure Core program: every definition body satisfies `CorePureTerm`. -/
public structure CorePure (prog : CProgram) : Prop where
  defs_pure : ∀ (fid : Nat) (h : fid < prog.defs.size),
    CorePureTerm (prog.defs[fid]).body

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
    | u64Lit {env : List (Option RTy)} (v : BitVec 64) :
      CoreErasedTyped prog sigs env (.u64Lit v) .u64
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
    | primBinU64 {env : List (Option RTy)} {op : CoreBinOp} {l r : Term}
        {capArg : Option Term} :
      IsU64BinOp op →
      CoreErasedTyped prog sigs env l .u64 →
      CoreErasedTyped prog sigs env r .u64 →
      CoreErasedTyped prog sigs env (.primBin op l r capArg) .u64
    | primBinCmp {env : List (Option RTy)} {op : CoreBinOp} {l r : Term}
        {capArg : Option Term} :
      IsCmpBinOp op →
      CoreErasedTyped prog sigs env l .u64 →
      CoreErasedTyped prog sigs env r .u64 →
      CoreErasedTyped prog sigs env (.primBin op l r capArg) .bool
    | app {env : List (Option RTy)} {fn arg : Term} {targetId : Nat}
        {d : CDef} {args : List Term}
        (hDef : prog.defs[targetId]? = some d)
        (hSig : targetId < sigs.size)
        (hSpine : collectAppSpine fn [arg] = (.defRef targetId, args))
        (hArgs : CoreErasedArgs prog sigs env d.params args
          (sigs[targetId]'hSig).params) :
      CoreErasedTyped prog sigs env (.app fn arg) (sigs[targetId]'hSig).ret
    | defRef {env : List (Option RTy)} {targetId : Nat} {d : CDef}
        (hDef : prog.defs[targetId]? = some d)
        (hSig : targetId < sigs.size)
        (hEmpty : d.params = [])
        (hSigParams : (sigs[targetId]'hSig).params = []) :
      CoreErasedTyped prog sigs env (.defRef targetId)
        (sigs[targetId]'hSig).ret
    | pair {env : List (Option RTy)} {m1 m2 : Mult} {a b : Term}
        {t1 t2 : RTy} :
      m1 ≠ .zero → m2 ≠ .zero →
      CoreErasedTyped prog sigs env a t1 →
      CoreErasedTyped prog sigs env b t2 →
      CoreErasedTyped prog sigs env (.pair m1 m2 a b) (.pair t1 t2)
    | pairFst {env : List (Option RTy)} {m1 : Mult} {a b : Term} {t1 : RTy} :
      m1 ≠ .zero → CoreErasedTyped prog sigs env a t1 →
      CoreErasedTyped prog sigs env (.pair m1 .zero a b) t1
    | pairSnd {env : List (Option RTy)} {m2 : Mult} {a b : Term} {t2 : RTy} :
      m2 ≠ .zero → CoreErasedTyped prog sigs env b t2 →
      CoreErasedTyped prog sigs env (.pair .zero m2 a b) t2
    | pairErased {env : List (Option RTy)} (a b : Term) :
      CoreErasedTyped prog sigs env (.pair .zero .zero a b) .unit
    | fst {env : List (Option RTy)} {m1 m2 : Mult} {p : Term} {t1 t2 : RTy} :
      m1 ≠ .zero → m2 ≠ .zero → CoreErasedTyped prog sigs env p (.pair t1 t2) →
      CoreErasedTyped prog sigs env (.fst m1 m2 p) t1
    | fstErased {env : List (Option RTy)} {m1 : Mult} {p : Term} {t1 : RTy} :
      m1 ≠ .zero → CoreErasedTyped prog sigs env p t1 →
      CoreErasedTyped prog sigs env (.fst m1 .zero p) t1
    | snd {env : List (Option RTy)} {m1 m2 : Mult} {p : Term} {t1 t2 : RTy} :
      m1 ≠ .zero → m2 ≠ .zero → CoreErasedTyped prog sigs env p (.pair t1 t2) →
      CoreErasedTyped prog sigs env (.snd m1 m2 p) t2
    | sndErased {env : List (Option RTy)} {m2 : Mult} {p : Term} {t2 : RTy} :
      m2 ≠ .zero → CoreErasedTyped prog sigs env p t2 →
      CoreErasedTyped prog sigs env (.snd .zero m2 p) t2
    | lift {env : List (Option RTy)} {v : Term} {ty : RTy} :
      CoreErasedTyped prog sigs env v ty →
      CoreErasedTyped prog sigs env (.lift v) ty
    | lower {env : List (Option RTy)} {v : Term} {ty : RTy} :
      CoreErasedTyped prog sigs env v ty →
      CoreErasedTyped prog sigs env (.lower v) ty
    | divUnchecked {env : List (Option RTy)} {l r p : Term} :
      CoreErasedTyped prog sigs env l .u64 →
      CoreErasedTyped prog sigs env r .u64 →
      CoreErasedTyped prog sigs env (.divUnchecked l r p) .u64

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
    ∃ paramEnv : List (Option RTy),
      ParamsErasedEnv prog (prog.defs[fid]).params paramEnv
        (sigs[fid]'(size_eq ▸ h)).params ∧
      CoreErasedTyped prog sigs paramEnv.reverse
        (prog.defs[fid]).body (sigs[fid]'(size_eq ▸ h)).ret

/-- Core program whose definitions admit a consistent runtime signature
    assignment under `CoreErasedTyped`. -/
public inductive CoreErasedProg (prog : CProgram) : Prop where
  | intro (sigs : Array FuncSig)
      (typing : CoreErasedProgTyping prog sigs) :
    CoreErasedProg prog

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

private theorem eraseDefsAux_ok (prog : CProgram) :
    ∀ (n idx : Nat) (acc funcs : Array RFunc),
      prog.defs.size - idx = n →
      acc.size = idx →
      idx ≤ prog.defs.size →
      eraseDefsAux prog idx acc = .ok funcs →
      funcs.size = prog.defs.size ∧
        (∀ (i : Nat) (_ : i < idx), funcs[i]? = acc[i]?) ∧
        (∀ (i : Nat) (_ : idx ≤ i) (_ : i < prog.defs.size),
          ∃ rf,
            eraseDef prog i prog.defs[i] = .ok rf ∧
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

private theorem eraseDef_ok {prog : CProgram} {fid : Nat} {d : CDef}
    {rf : RFunc}
    (h : eraseDef prog fid d = .ok rf) :
    rf.arity = ((keptMask prog d).filter _root_.id).length ∧
      eraseExpr prog fid (keptMask prog d) d.body = .ok rf.body := by
  unfold eraseDef at h
  unpack_bind h => mask, hMask
  have hMaskEq := buildParamMask_ok hMask
  unpack_bind h => rBody, hBody
  have hEq := Except.ok.inj h
  subst hEq
  simp only [keptMask] at hMaskEq ⊢
  rw [← hMaskEq]
  exact ⟨rfl, hBody⟩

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
  | .space _ | .cap | .u64Ty | .unitTy | .unitLit | .unitRec _ _ _
  | .boolTy | .boolLit _ | .boolRec _ _ _ _ | .neverTy | .neverRec _ _
  | .trapAbort _ _ | .capRef _ | .pi _ _ _ _ | .lam _ | .var _ | .defRef _
  | .letIn _ _ _ _ | .u64Lit _ | .primBin _ _ _ _ | .sigma _ _ _ _
  | .pair _ _ _ _ | .fst _ _ _ | .snd _ _ _ | .liftTy _ _ | .lift _
  | .lower _ | .prop | .isTrue _ | .trueIntro | .divUnchecked _ _ _ =>
    ⟨ht, hAcc⟩
termination_by termSize t
decreasing_by all_goals (dsimp only [termSize]; omega)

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

mutual
  private theorem eraseExpr_hasType {prog : CProgram} {sigs : Array FuncSig}
      {bound : Nat} {env : List (Option RTy)} {t : Term} {ty : RTy}
      {re : RExpr}
      (hTyped : CoreErasedTyped prog sigs env t ty)
      (hEr : eraseExpr prog bound (env.map Option.isSome) t = .ok re) :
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
      simpa using eraseExpr_hasType hBody hEr
    | letKept hKept hVal hBody =>
      unfold eraseExpr at hEr
      unpack_bind hEr => erased, hChk
      have hEq : erased = false := by rw [checkErased_ok hChk, hKept]
      subst hEq
      simp only [Bool.false_eq_true, ↓reduceIte] at hEr
      unpack_bind hEr => rVal, hValEr
      unpack_bind hEr => rBody, hBodyEr
      finish_ok hEr (.letIn (eraseExpr_hasType hVal hValEr)
        (by simpa using eraseExpr_hasType hBody hBodyEr))
    | u64Lit v => simp only [eraseExpr] at hEr; finish_ok hEr (.num v)
    | unitLit => simp only [eraseExpr] at hEr; finish_ok hEr .unit
    | boolLit b => simp only [eraseExpr] at hEr; finish_ok hEr (.bool b)
    | unitRec hScrut hBody =>
      unfold eraseExpr at hEr
      unpack_bind hEr => rs, hScrutEr
      unpack_bind hEr => rb, hBodyEr
      finish_ok hEr (.seq (eraseExpr_hasType hScrut hScrutEr)
        (eraseExpr_hasType hBody hBodyEr))
    | boolRec hScrut hThen hElse =>
      unfold eraseExpr at hEr
      unpack_bind hEr => rc, hScrutEr
      unpack_bind hEr => rt, hThenEr
      unpack_bind hEr => re', hElseEr
      finish_ok hEr (.ifElse (eraseExpr_hasType hScrut hScrutEr)
        (by simpa using eraseExpr_hasType hThen hThenEr)
        (by simpa using eraseExpr_hasType hElse hElseEr))
    | neverRec hInner | ann hInner | lift hInner | lower hInner =>
      unfold eraseExpr at hEr; exact eraseExpr_hasType hInner hEr
    | trapAbort reason _ ty =>
      simp only [eraseExpr] at hEr
      finish_ok hEr (.trap (eraseTrapReason reason) ty)
    | @primBinU64 _ op l r capArg hOp hL hR
    | @primBinCmp _ op l r capArg hOp hL hR =>
      unfold eraseExpr at hEr
      cases hOpEr : erasePrimBinOp op capArg with
      | none => simp [hOpEr] at hEr
      | some rOp =>
        simp only [hOpEr] at hEr
        unpack_bind hEr => rl, hLEr
        unpack_bind hEr => rr, hREr
        finish_ok hEr (by
          first
            | rw [← erasePrimBinOp_u64 hOp hOpEr]
            | rw [← erasePrimBinOp_cmp hOp hOpEr]
          exact .bin (eraseExpr_hasType hL hLEr) (eraseExpr_hasType hR hREr))
    | @app _ fn arg targetId d args hDef hSig hSpine hArgs =>
      have hb := collectAppSpine_bound fn [arg]
      have hS1 : (collectAppSpine fn [arg]).1 = .defRef targetId :=
        congrArg Prod.fst hSpine
      have hS2 : (collectAppSpine fn [arg]).2 = args :=
        congrArg Prod.snd hSpine
      have _hPos : 2 * sumTermSize args + 1 < 2 * termSize (.app fn arg) := by
        rw [← hS2]
        simp only [sumTermSize, termSize] at hb ⊢
        omega
      unfold eraseExpr at hEr
      dsimp only at hEr
      rw [hS1, hS2] at hEr
      dsimp only at hEr
      rw [hDef] at hEr
      unpack_guard dite_ok_err hEr => hBound
      unpack_guard ite_bool_ok_err hEr => hLen
      unpack_bind hEr => rArgs, hArgsEr
      finish_ok hEr (.call hBound hSig (eraseCallArgs_hasType hArgs hArgsEr))
    | @defRef _ targetId d hDef hSig _ hSigParams =>
      unfold eraseExpr at hEr
      rw [hDef] at hEr
      unpack_guard dite_ok_err hEr => hBound
      unpack_guard ite_bool_ok_err hEr => hEmpty
      finish_ok hEr (.call hBound hSig (by rw [hSigParams]; exact .nil))
    | pair hm1 hm2 hA hB =>
      unfold eraseExpr at hEr
      simp only [(mult_ne_zero_beq hm1).2, (mult_ne_zero_beq hm2).2,
        Bool.and_self, ↓reduceIte] at hEr
      unpack_bind hEr => ra, hAEr
      unpack_bind hEr => rb, hBEr
      finish_ok hEr (.pair (eraseExpr_hasType hA hAEr)
        (eraseExpr_hasType hB hBEr))
    | pairFst hm1 hA =>
      unfold eraseExpr at hEr
      simp only [(mult_ne_zero_beq hm1).2, mult_zero_beq.1, mult_zero_beq.2,
        Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hEr
      exact eraseExpr_hasType hA hEr
    | pairSnd hm2 hB =>
      unfold eraseExpr at hEr
      simp only [(mult_ne_zero_beq hm2).2, mult_zero_beq.1, mult_zero_beq.2,
        Bool.and_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hEr
      exact eraseExpr_hasType hB hEr
    | pairErased _ _ =>
      simp only [eraseExpr, BEq.beq, bne] at hEr
      finish_ok hEr .unit
    | fst hm1 hm2 hP =>
      unfold eraseExpr at hEr
      simp only [(mult_ne_zero_beq hm1).1, (mult_ne_zero_beq hm2).1,
        Bool.false_eq_true, ↓reduceIte] at hEr
      unpack_bind hEr => rp, hPEr
      finish_ok hEr (.fst (eraseExpr_hasType hP hPEr))
    | fstErased hm1 hP =>
      unfold eraseExpr at hEr
      simp only [(mult_ne_zero_beq hm1).1, mult_zero_beq.1,
        Bool.false_eq_true, ↓reduceIte] at hEr
      exact eraseExpr_hasType hP hEr
    | snd hm1 hm2 hP =>
      unfold eraseExpr at hEr
      simp only [(mult_ne_zero_beq hm1).1, (mult_ne_zero_beq hm2).1,
        Bool.false_eq_true, ↓reduceIte] at hEr
      unpack_bind hEr => rp, hPEr
      finish_ok hEr (.snd (eraseExpr_hasType hP hPEr))
    | sndErased hm2 hP =>
      unfold eraseExpr at hEr
      simp only [(mult_ne_zero_beq hm2).1, mult_zero_beq.1,
        Bool.false_eq_true, ↓reduceIte] at hEr
      exact eraseExpr_hasType hP hEr
    | divUnchecked hL hR =>
      unfold eraseExpr at hEr
      unpack_bind hEr => rl, hLEr
      unpack_bind hEr => rr, hREr
      finish_ok hEr (by
        change ExprHasType sigs bound (env.filterMap _root_.id)
          (.bin .divUnchecked rl rr) (binOpRetTy .divUnchecked)
        exact .bin (eraseExpr_hasType hL hLEr) (eraseExpr_hasType hR hREr))
  termination_by 2 * termSize t
  decreasing_by
    all_goals
      (try rw [hTerm])
      (try dsimp only [termSize, sumTermSize] at *)
      omega

  private theorem eraseCallArgs_hasType {prog : CProgram} {sigs : Array FuncSig}
      {bound : Nat} {env : List (Option RTy)} {params : List CParam}
      {args : List Term} {tys : List RTy} {rArgs : List RExpr}
      (hArgs : CoreErasedArgs prog sigs env params args tys)
      (hEr : eraseCallArgs prog bound (env.map Option.isSome) params args =
        .ok rArgs) :
      ArgsHasType sigs bound (env.filterMap _root_.id) rArgs tys := by
    generalize hArgsEq : args = args0 at hArgs hEr
    cases hArgs with
    | nil =>
      simp only [eraseCallArgs] at hEr
      finish_ok hEr .nil
    | @consErased _ p ps a as tys hErased hRest =>
      have _hPos : 0 < termSize a := termSize_pos a
      unfold eraseCallArgs at hEr
      unpack_bind hEr => erased, hChk
      have hEq : erased = true := by rw [checkErased_ok hChk, hErased]
      subst hEq
      simp only [↓reduceIte] at hEr
      exact eraseCallArgs_hasType hRest hEr
    | @consKept _ p ps a as ty tys hKept hA hRest =>
      have _hPos : 0 < termSize a := termSize_pos a
      unfold eraseCallArgs at hEr
      unpack_bind hEr => erased, hChk
      have hEq : erased = false := by rw [checkErased_ok hChk, hKept]
      subst hEq
      simp only [Bool.false_eq_true, ↓reduceIte] at hEr
      unpack_bind hEr => ra, hAEr
      unpack_bind hEr => rest, hRestEr
      finish_ok hEr (.cons (eraseExpr_hasType hA hAEr)
        (eraseCallArgs_hasType hRest hRestEr))
  termination_by 2 * sumTermSize args + 1
  decreasing_by
    all_goals
      (try rw [hArgsEq])
      (try dsimp only [sumTermSize] at *)
      omega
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
    simp only [hMainDef] at hErase
    unpack_bind hErase => mainMask, hMask
    unpack_guard ite_bool_err_ok hErase => hAnyFalse
    unpack_guard ite_bool_err_ok hErase => hZeroFalse
    unpack_bind hErase => funcs, hAux
    finish_ok hErase
      ⟨mainDef, mainMask, funcs, rfl, hMask, hAnyFalse, hZeroFalse, hAux, rfl⟩

/-- Well-formedness of erased runtime programs; acyclicity and arity
    constraints are established directly by `eraseProgram`. -/
public theorem eraseProgram_wellFormed {prog : CProgram} {rProg : RProgram}
    (hTyped : CoreErasedProg prog)
    (hErase : eraseProgram prog = .ok rProg) :
    WellFormed rProg := by
  obtain ⟨sigs, hProg⟩ := hTyped
  obtain ⟨mainDef, mainMask, funcs, hMainDef, hMask, hAnyFalse, _, hAux,
    hEq⟩ := eraseProgram_ok hErase
  subst hEq
  have hMaskEq := buildParamMask_ok hMask
  obtain ⟨hSize, _, hElem⟩ :=
    eraseDefsAux_ok prog prog.defs.size 0 #[] funcs rfl rfl
      (Nat.zero_le _) hAux
  obtain ⟨hMainLt, hMainEq⟩ := getElem_of_getElem? hMainDef
  have hSigsSize : funcs.size = sigs.size := by rw [hSize, hProg.size_eq]
  refine .intro sigs
    { size_eq := hSigsSize
      main_lt := by simpa [hSize] using hMainLt
      main_params := ?_
      funcs_typed := ?_ }
  · obtain ⟨mainEnv, hMainParams, _⟩ := hProg.defs_typed prog.mainId hMainLt
    obtain ⟨hMainFilter, hMainMask⟩ := paramsErasedEnv_spec hMainParams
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
    obtain ⟨hRfArity, hRfBody⟩ := eraseDef_ok hErDef
    obtain ⟨paramEnv, hParamEnv, hBodyTyped⟩ := hProg.defs_typed fid hFidDefs
    obtain ⟨hFilter, hParamMask⟩ := paramsErasedEnv_spec hParamEnv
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
      exact eraseExpr_hasType hBodyTyped hRfBody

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
  simpa [hSize] using getElem?_some_lt hMainDef

/-- Composes erasure well-formedness with `Proof.Runtime.eval_correct`. -/
public theorem eraseProgram_eval_correct {prog : CProgram} {rProg : RProgram}
    (hTyped : CoreErasedProg prog)
    (hErase : eraseProgram prog = .ok rProg)
    (res : Except Trap Value) :
    Fun.Runtime.eval rProg = res ↔
      Steps rProg (initState rProg (eraseProgram_main_lt hErase))
        (finalState res) :=
  eval_correct (eraseProgram_wellFormed hTyped hErase)
    (eraseProgram_main_lt hErase) res

mutual
  private theorem eraseExpr_trapFree {prog : CProgram} {bound : Nat}
      {mask : List Bool} {t : Term} {re : RExpr}
      (hPure : CorePureTerm t)
      (hEr : eraseExpr prog bound mask t = .ok re) :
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
    | u64Lit v => simp only [eraseExpr] at hEr; finish_ok hEr (.num v)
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
    | neverRec _ hInner | ann hInner _ | lift hInner | lower hInner =>
      unfold eraseExpr at hEr; exact eraseExpr_trapFree hInner hEr
    | @primBinNone op l r hOp hLPure hRPure =>
      unfold eraseExpr at hEr
      cases hOpEr : erasePrimBinOp op none with
      | none => simp [hOpEr] at hEr
      | some rOp =>
        simp only [hOpEr] at hEr
        unpack_bind hEr => rl, hLEr
        unpack_bind hEr => rr, hREr
        finish_ok hEr (.bin (erasePrimBinOp_pure hOp hOpEr)
          (eraseExpr_trapFree hLPure hLEr)
          (eraseExpr_trapFree hRPure hREr))
    | @app fn arg hFnPure hArgPure =>
      have hSpinePure := collectAppSpine_pure hFnPure fun a ha =>
        (List.mem_singleton.mp ha) ▸ hArgPure
      have hb := collectAppSpine_bound fn [arg]
      have _hPos :
          2 * sumTermSize (collectAppSpine fn [arg]).2 + 1 <
            2 * termSize (.app fn arg) := by
        simp only [sumTermSize, termSize] at hb ⊢; omega
      unfold eraseExpr at hEr
      dsimp only at hEr
      cases hHead : (collectAppSpine fn [arg]).1 with
      | defRef targetId =>
        rw [hHead] at hEr
        cases hDef : prog.defs[targetId]? with
        | none => simp [hDef] at hEr
        | some d =>
          simp only [hDef] at hEr
          unpack_guard dite_ok_err hEr => hBound
          unpack_guard ite_bool_ok_err hEr => hLen
          unpack_bind hEr => rArgs, hArgsEr
          finish_ok hEr (.call (eraseCallArgs_trapFree hSpinePure.2 hArgsEr))
      | _ => simp [hHead] at hEr
    | defRef targetId =>
      unfold eraseExpr at hEr
      cases hDef : prog.defs[targetId]? with
      | none => simp [hDef] at hEr
      | some d =>
        simp only [hDef] at hEr
        unpack_guard dite_ok_err hEr => hBound
        unpack_guard ite_bool_ok_err hEr => hEmpty
        finish_ok hEr (.call fun _ hMem => by simp at hMem)
    | pair hAPure hBPure =>
      unfold eraseExpr at hEr
      split at hEr
      · unpack_bind hEr => ra, hAEr
        unpack_bind hEr => rb, hBEr
        finish_ok hEr (.pair (eraseExpr_trapFree hAPure hAEr)
          (eraseExpr_trapFree hBPure hBEr))
      · split at hEr
        · exact eraseExpr_trapFree hAPure hEr
        · split at hEr
          · exact eraseExpr_trapFree hBPure hEr
          · finish_ok hEr .unit
    | fst hPPure =>
      unfold eraseExpr at hEr
      split at hEr
      · simp at hEr
      · split at hEr
        · exact eraseExpr_trapFree hPPure hEr
        · unpack_bind hEr => rp, hPEr
          finish_ok hEr (.fst (eraseExpr_trapFree hPPure hPEr))
    | snd hPPure =>
      unfold eraseExpr at hEr
      split at hEr
      · simp at hEr
      · split at hEr
        · exact eraseExpr_trapFree hPPure hEr
        · unpack_bind hEr => rp, hPEr
          finish_ok hEr (.snd (eraseExpr_trapFree hPPure hPEr))
    | space _ | cap | u64Ty | unitTy | boolTy | neverTy | capRef _
    | pi _ _ | lam _ | sigma _ _ | liftTy _ _
    | prop | isTrue _ | trueIntro =>
      simp [eraseExpr] at hEr
  termination_by 2 * termSize t
  decreasing_by
    all_goals
      (try rw [hTerm])
      (try dsimp only [termSize, sumTermSize] at *)
      omega

  private theorem eraseCallArgs_trapFree {prog : CProgram} {bound : Nat}
      {mask : List Bool} {params : List CParam} {args : List Term}
      {rArgs : List RExpr}
      (hPure : ∀ a ∈ args, CorePureTerm a)
      (hEr : eraseCallArgs prog bound mask params args = .ok rArgs) :
      ∀ a ∈ rArgs, RuntimeTrapFree a := by
    match params, args with
    | [], [] =>
      simp only [eraseCallArgs] at hEr
      finish_ok hEr fun _ ha => by simp at ha
    | [], _ :: _ | _ :: _, [] => simp [eraseCallArgs] at hEr
    | p :: ps, a :: as =>
      have hAPure : CorePureTerm a := hPure a (by simp)
      have hAsPure : ∀ x ∈ as, CorePureTerm x :=
        fun x hx => hPure x (by simp [hx])
      have _hPos : 0 < termSize a := termSize_pos a
      unfold eraseCallArgs at hEr
      unpack_bind hEr => erased, hChk
      cases erased with
      | true =>
        simp only [↓reduceIte] at hEr
        exact eraseCallArgs_trapFree hAsPure hEr
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hEr
        unpack_bind hEr => ra, hAEr
        unpack_bind hEr => rest, hRestEr
        have hEq := Except.ok.inj hEr
        subst hEq
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hMem
        · exact eraseExpr_trapFree hAPure hAEr
        · exact eraseCallArgs_trapFree hAsPure hRestEr x hMem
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
  refine ⟨fun fid hFid => ?_⟩
  have hFidDefs : fid < prog.defs.size := by simpa [hSize] using hFid
  obtain ⟨rf, hErDef, hRfGet⟩ := hElem fid (Nat.zero_le _) hFidDefs
  have hFuncsEq : funcs[fid] = rf :=
    Option.some.inj (by rw [← Array.getElem?_eq_getElem hFid, hRfGet])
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
  | num | bool | unit | var =>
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
  | retBinWrappingAdd | retBinEq | retBinNe | retBinLt | retBinLe
  | retPairRight | retFst | retSnd =>
    cases hState with | ret _ hk => exact .ret _ (mem_tail_all hk)
  | retBinCheckedAddOk | retBinCheckedAddOverflow
  | retBinCheckedDivOk | retBinCheckedDivZero
  | retBinDivUncheckedOk | retBinDivUncheckedZero =>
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
  refine ⟨hEvalOk, fun t hSteps => ?_⟩
  have hInit : StateTrapFree (initState rProg hMain) :=
    .eval [] (hTf.funcs_trapFree rProg.mainId hMain) (fun _ hf => by simp at hf)
  cases steps_preserves_trapFree hTf hInit hSteps

end Proof.Lower
