module

public import Fun.Core.Check
public import Proof.Lower.Erase
import Proof.Core.NbE

namespace Proof.Core

open Fun.Core
open Fun.Lower
open Proof.Lower

/-- Valid codomain sorts for a capability Pi type (`Space m` or `Cap`). -/
public def IsCapCodSort (v : Val) : Prop :=
  (∃ m, v = .space m) ∨ v = .cap

/-- Declarative Core TT typing judgment mirroring `Fun.Core.Check`. -/
public inductive HasType (fuel : Nat) (prog : CProgram) (bound : Nat) :
    CheckStage → Bool → CheckCtx → Term → Val → Prop where
  | space {allowCap : Bool} {ctx : CheckCtx} (lvl : Nat) :
    HasType fuel prog bound .erased allowCap ctx
      (.space lvl) (.space (lvl + 1))
  | u64Ty {allowCap : Bool} {ctx : CheckCtx} :
    HasType fuel prog bound .erased allowCap ctx .u64Ty (.space 0)
  | unitTy {allowCap : Bool} {ctx : CheckCtx} :
    HasType fuel prog bound .erased allowCap ctx .unitTy (.space 0)
  | unitLit {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx} :
    HasType fuel prog bound stage allowCap ctx .unitLit .unitTy
  | unitRec {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
      {motive scrut body : Term} {n : Nat}
      {bodyTy scrutVal resTy : Val} :
    HasType fuel prog bound .erased false
      (ctx.pushFresh .many .unitTy false) motive (.space n) →
    (stage = .runtime → n = 0) →
    HasType fuel prog bound stage allowCap ctx scrut .unitTy →
    eval fuel prog (.unitLit :: ctx.env) motive = .ok bodyTy →
    HasType fuel prog bound stage allowCap ctx body bodyTy →
    eval fuel prog ctx.env scrut = .ok scrutVal →
    eval fuel prog (scrutVal :: ctx.env) motive = .ok resTy →
    HasType fuel prog bound stage allowCap ctx
      (.unitRec motive scrut body) resTy
  | boolTy {allowCap : Bool} {ctx : CheckCtx} :
    HasType fuel prog bound .erased allowCap ctx .boolTy (.space 0)
  | boolLit {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
      (b : Bool) :
    HasType fuel prog bound stage allowCap ctx (.boolLit b) .boolTy
  | boolRec {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
      {motive scrut thenBranch elseBranch : Term} {n : Nat}
      {scrutVal thenTy elseTy resTy : Val} :
    HasType fuel prog bound .erased false
      (ctx.pushFresh .many .boolTy false) motive (.space n) →
    (stage = .runtime → n = 0) →
    HasType fuel prog bound stage allowCap ctx scrut .boolTy →
    eval fuel prog ctx.env scrut = .ok scrutVal →
    eval fuel prog (.boolLit true :: ctx.env) motive = .ok thenTy →
    HasType fuel prog bound stage allowCap
      (ctx.pushFresh .zero
        (boolPathPremise prog (ctx.entries.map (fun e => e.isCap))
          scrut scrutVal false) false)
      thenBranch thenTy →
    eval fuel prog (.boolLit false :: ctx.env) motive = .ok elseTy →
    HasType fuel prog bound stage allowCap
      (ctx.pushFresh .zero
        (boolPathPremise prog (ctx.entries.map (fun e => e.isCap))
          scrut scrutVal true) false)
      elseBranch elseTy →
    eval fuel prog (scrutVal :: ctx.env) motive = .ok resTy →
    HasType fuel prog bound stage allowCap ctx
      (.boolRec motive scrut thenBranch elseBranch) resTy
  | neverTy {allowCap : Bool} {ctx : CheckCtx} :
    HasType fuel prog bound .erased allowCap ctx .neverTy (.space 0)
  | neverRec {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
      {motive scrut : Term} {n : Nat} {scrutVal resTy : Val} :
    HasType fuel prog bound .erased false
      (ctx.pushFresh .many .neverTy false) motive (.space n) →
    (stage = .runtime → n = 0) →
    HasType fuel prog bound stage allowCap ctx scrut .neverTy →
    eval fuel prog ctx.env scrut = .ok scrutVal →
    eval fuel prog (scrutVal :: ctx.env) motive = .ok resTy →
    HasType fuel prog bound stage allowCap ctx
      (.neverRec motive scrut) resTy
  | trapAbort {ctx : CheckCtx} (reason : CoreTrapReason) {capArg : Term} :
    0 < prog.caps.size →
    HasType fuel prog bound .runtime true ctx capArg (.capRef 0) →
    HasType fuel prog bound .runtime true ctx
      (.trapAbort reason capArg) .neverTy
  | annSpace {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
      {term ty : Term} {n : Nat} {tyVal : Val} :
    HasType fuel prog bound .erased false ctx ty (.space n) →
    (stage = .runtime → n = 0) →
    eval fuel prog ctx.env ty = .ok tyVal →
    HasType fuel prog bound stage allowCap ctx term tyVal →
    HasType fuel prog bound stage allowCap ctx (.ann term ty) tyVal
  | annCap {ctx : CheckCtx} {term ty : Term} {tyVal : Val} :
    HasType fuel prog bound .erased false ctx ty .cap →
    eval fuel prog ctx.env ty = .ok tyVal →
    HasType fuel prog bound .runtime true ctx term tyVal →
    HasType fuel prog bound .runtime true ctx (.ann term ty) tyVal
  | annProp {allowCap : Bool} {ctx : CheckCtx}
      {term ty : Term} {tyVal : Val} :
    HasType fuel prog bound .erased false ctx ty .prop →
    eval fuel prog ctx.env ty = .ok tyVal →
    HasType fuel prog bound .erased false ctx term tyVal →
    HasType fuel prog bound .erased allowCap ctx (.ann term ty) tyVal
  | capRef {allowCap : Bool} {ctx : CheckCtx} {capId : Nat} :
    capId < prog.caps.size →
    HasType fuel prog bound .erased allowCap ctx (.capRef capId) .cap
  | piPure {allowCap : Bool} {ctx : CheckCtx}
      {mult : Mult} {dom cod : Term}
      {n m : Nat} {domVal : Val} :
    HasType fuel prog bound .erased false ctx dom (.space n) →
    eval fuel prog ctx.env dom = .ok domVal →
    HasType fuel prog bound .erased false
      (ctx.pushFresh mult domVal false) cod (.space m) →
    HasType fuel prog bound .erased allowCap ctx
      (.pi .pure mult dom cod) (.space (Nat.max n m))
  | piPureProp {allowCap : Bool} {ctx : CheckCtx}
      {mult : Mult} {dom cod : Term} {n : Nat} {domVal : Val} :
    HasType fuel prog bound .erased false ctx dom (.space n) →
    eval fuel prog ctx.env dom = .ok domVal →
    HasType fuel prog bound .erased false
      (ctx.pushFresh mult domVal false) cod .prop →
    HasType fuel prog bound .erased allowCap ctx
      (.pi .pure mult dom cod) .prop
  | piCapSpace {allowCap : Bool} {ctx : CheckCtx}
      {mult : Mult} {dom cod : Term}
      {n : Nat} {domVal codSort : Val} :
    HasType fuel prog bound .erased false ctx dom (.space n) →
    eval fuel prog ctx.env dom = .ok domVal →
    HasType fuel prog bound .erased false
      (ctx.pushFresh mult domVal false) cod codSort →
    IsCapCodSort codSort →
    HasType fuel prog bound .erased allowCap ctx
      (.pi .cap mult dom cod) .cap
  | piPropSpace {allowCap : Bool} {ctx : CheckCtx}
      {dom cod : Term} {m : Nat} {domVal : Val} :
    HasType fuel prog bound .erased false ctx dom .prop →
    eval fuel prog ctx.env dom = .ok domVal →
    HasType fuel prog bound .erased false
      (ctx.pushFresh .zero domVal false) cod (.space m) →
    HasType fuel prog bound .erased allowCap ctx
      (.pi .pure .zero dom cod) (.space m)
  | piPropProp {allowCap : Bool} {ctx : CheckCtx}
      {dom cod : Term} {domVal : Val} :
    HasType fuel prog bound .erased false ctx dom .prop →
    eval fuel prog ctx.env dom = .ok domVal →
    HasType fuel prog bound .erased false
      (ctx.pushFresh .zero domVal false) cod .prop →
    HasType fuel prog bound .erased allowCap ctx
      (.pi .pure .zero dom cod) .prop
  | piPropCap {allowCap : Bool} {ctx : CheckCtx}
      {dom cod : Term} {domVal codSort : Val} :
    HasType fuel prog bound .erased false ctx dom .prop →
    eval fuel prog ctx.env dom = .ok domVal →
    HasType fuel prog bound .erased false
      (ctx.pushFresh .zero domVal false) cod codSort →
    IsCapCodSort codSort →
    HasType fuel prog bound .erased allowCap ctx
      (.pi .cap .zero dom cod) .cap
  | piCapCap {allowCap : Bool} {ctx : CheckCtx}
      {mult : Mult} {dom cod : Term}
      {domVal codSort : Val} :
    mult ≠ .zero →
    HasType fuel prog bound .erased false ctx dom .cap →
    eval fuel prog ctx.env dom = .ok domVal →
    HasType fuel prog bound .erased false
      (ctx.pushFresh mult domVal true) cod codSort →
    IsCapCodSort codSort →
    HasType fuel prog bound .erased allowCap ctx
      (.pi .cap mult dom cod) .cap
  | lam {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
      {kind : PiKind} {mult : Mult} {domVal : Val} {codCl : Closure}
      {body : Term} {codTy : Val} :
    (kind = .cap → stage = .runtime ∧ allowCap = true) →
    applyClosure fuel prog codCl (.neu (.var ctx.lvl)) = .ok codTy →
    HasType fuel prog bound stage
      (if stage == .erased then false else kind == .cap && allowCap)
      (ctx.pushFresh mult domVal
        (match domVal with
          | .capRef _ | .pi .cap _ _ _ => true
          | _ => false))
      body codTy →
    HasType fuel prog bound stage allowCap ctx
      (.lam body) (.pi kind mult domVal codCl)
  | app {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
      {fn arg : Term} {kind : PiKind} {mult : Mult} {domVal : Val}
      {codCl : Closure} {argVal resTy : Val} :
    HasType fuel prog bound stage allowCap ctx fn
      (.pi kind mult domVal codCl) →
    (kind = .cap → stage = .runtime ∧ allowCap = true) →
    HasType fuel prog bound
      (if mult == .zero then .erased else stage)
      (if mult == .zero then false else allowCap)
      ctx arg domVal →
    eval fuel prog ctx.env arg = .ok argVal →
    applyClosure fuel prog codCl argVal = .ok resTy →
    HasType fuel prog bound stage allowCap ctx (.app fn arg) resTy
  | var {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
      {ix : Nat} {entry : CheckEntry} :
    ctx.entries[ix]? = some entry →
    (stage = .runtime → entry.mult ≠ .zero) →
    (entry.isCap = true → stage = .runtime ∧ allowCap = true) →
    HasType fuel prog bound stage allowCap ctx (.var ix) entry.ty
  | defRef {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
      {id : Nat} {d : CDef} {ty : Val} :
    id < bound →
    prog.defs[id]? = some d →
    (d.piKind = .cap → stage = .runtime ∧ allowCap = true) →
    eval fuel prog [] (buildDefPi d.piKind d.params d.retTy) = .ok ty →
    HasType fuel prog bound stage allowCap ctx (.defRef id) ty
  | letSpace {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
      {mult : Mult} {ty val body : Term} {n : Nat}
      {tyVal valSem bodyTy : Val} :
    HasType fuel prog bound .erased false ctx ty (.space n) →
    (stage = .runtime → mult ≠ .zero → n = 0) →
    eval fuel prog ctx.env ty = .ok tyVal →
    HasType fuel prog bound
      (if mult == .zero then .erased else stage)
      (if mult == .zero then false else allowCap)
      ctx val tyVal →
    eval fuel prog ctx.env val = .ok valSem →
    HasType fuel prog bound stage allowCap
      (ctx.push mult tyVal false valSem) body bodyTy →
    HasType fuel prog bound stage allowCap ctx
      (.letIn mult ty val body) bodyTy
  | letCap {ctx : CheckCtx} {mult : Mult} {ty val body : Term}
      {tyVal valSem bodyTy : Val} :
    mult ≠ .zero →
    HasType fuel prog bound .erased false ctx ty .cap →
    eval fuel prog ctx.env ty = .ok tyVal →
    HasType fuel prog bound .runtime true ctx val tyVal →
    eval fuel prog ctx.env val = .ok valSem →
    HasType fuel prog bound .runtime true
      (ctx.push mult tyVal true valSem) body bodyTy →
    HasType fuel prog bound .runtime true ctx
      (.letIn mult ty val body) bodyTy
  | letProp {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
      {ty val body : Term} {tyVal valSem bodyTy : Val} :
    HasType fuel prog bound .erased false ctx ty .prop →
    eval fuel prog ctx.env ty = .ok tyVal →
    HasType fuel prog bound .erased false ctx val tyVal →
    eval fuel prog ctx.env val = .ok valSem →
    HasType fuel prog bound stage allowCap
      (ctx.push .zero tyVal false valSem) body bodyTy →
    HasType fuel prog bound stage allowCap ctx
      (.letIn .zero ty val body) bodyTy
  | u64Lit {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
      (v : BitVec 64) :
    HasType fuel prog bound stage allowCap ctx (.u64Lit v) .u64Ty
  | primWrapping {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
      {left right : Term} :
    HasType fuel prog bound stage allowCap ctx left .u64Ty →
    HasType fuel prog bound stage allowCap ctx right .u64Ty →
    HasType fuel prog bound stage allowCap ctx
      (.primBin .wrappingAdd left right none) .u64Ty
  | primCmp {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
      {op : CoreBinOp} {left right : Term} :
    IsCmpBinOp op →
    HasType fuel prog bound stage allowCap ctx left .u64Ty →
    HasType fuel prog bound stage allowCap ctx right .u64Ty →
    HasType fuel prog bound stage allowCap ctx
      (.primBin op left right none) .boolTy
  | primCheckedAdd {ctx : CheckCtx} {left right capArg : Term} :
    0 < prog.caps.size →
    HasType fuel prog bound .runtime true ctx left .u64Ty →
    HasType fuel prog bound .runtime true ctx right .u64Ty →
    HasType fuel prog bound .runtime true ctx capArg (.capRef 0) →
    HasType fuel prog bound .runtime true ctx
      (.primBin .checkedAdd left right (some capArg)) .u64Ty
  | primCheckedDiv {ctx : CheckCtx} {left right capArg : Term} :
    0 < prog.caps.size →
    HasType fuel prog bound .runtime true ctx left .u64Ty →
    HasType fuel prog bound .runtime true ctx right .u64Ty →
    HasType fuel prog bound .runtime true ctx capArg (.capRef 0) →
    HasType fuel prog bound .runtime true ctx
      (.primBin .checkedDiv left right (some capArg)) .u64Ty
  | sigma {allowCap : Bool} {ctx : CheckCtx}
      {m1 m2 : Mult} {a b : Term} {n m : Nat} {aVal : Val} :
    HasType fuel prog bound .erased false ctx a (.space n) →
    eval fuel prog ctx.env a = .ok aVal →
    HasType fuel prog bound .erased false
      (ctx.pushFresh m1 aVal false) b (.space m) →
    HasType fuel prog bound .erased allowCap ctx
      (.sigma m1 m2 a b) (.space (Nat.max n m))
  | sigmaProp {allowCap : Bool} {ctx : CheckCtx}
      {m1 : Mult} {a b : Term} {n : Nat} {aVal : Val} :
    HasType fuel prog bound .erased false ctx a (.space n) →
    eval fuel prog ctx.env a = .ok aVal →
    HasType fuel prog bound .erased false
      (ctx.pushFresh m1 aVal false) b .prop →
    HasType fuel prog bound .erased allowCap ctx
      (.sigma m1 .zero a b) (.space n)
  | pair {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
      {m1 m2 : Mult} {a b : Term} {fstTy : Val} {sndCl : Closure}
      {aVal sndTy : Val} :
    HasType fuel prog bound
      (if m1 == .zero then .erased else stage)
      (if m1 == .zero then false else allowCap)
      ctx a fstTy →
    eval fuel prog ctx.env a = .ok aVal →
    applyClosure fuel prog sndCl aVal = .ok sndTy →
    HasType fuel prog bound
      (if m2 == .zero then .erased else stage)
      (if m2 == .zero then false else allowCap)
      ctx b sndTy →
    HasType fuel prog bound stage allowCap ctx
      (.pair m1 m2 a b) (.sigma m1 m2 fstTy sndCl)
  | fst {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
      {m1 m2 : Mult} {p : Term} {fstTy : Val} {sndCl : Closure} :
    HasType fuel prog bound stage allowCap ctx p (.sigma m1 m2 fstTy sndCl) →
    (stage = .runtime → m1 ≠ .zero) →
    HasType fuel prog bound stage allowCap ctx (.fst m1 m2 p) fstTy
  | snd {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
      {m1 m2 : Mult} {p : Term} {fstTy : Val} {sndCl : Closure}
      {pVal pFst resTy : Val} :
    HasType fuel prog bound stage allowCap ctx p (.sigma m1 m2 fstTy sndCl) →
    (stage = .runtime → m2 ≠ .zero) →
    eval fuel prog ctx.env p = .ok pVal →
    fstVal m1 m2 pVal = .ok pFst →
    applyClosure fuel prog sndCl pFst = .ok resTy →
    HasType fuel prog bound stage allowCap ctx (.snd m1 m2 p) resTy
  | liftTy {allowCap : Bool} {ctx : CheckCtx}
      {delta : Nat} {ty : Term} {n : Nat} :
    HasType fuel prog bound .erased false ctx ty (.space n) →
    HasType fuel prog bound .erased allowCap ctx
      (.liftTy delta ty) (.space (n + delta))
  | lift {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
      {delta : Nat} {v : Term} {innerTy : Val} :
    HasType fuel prog bound stage allowCap ctx v innerTy →
    HasType fuel prog bound stage allowCap ctx
      (.lift v) (.liftTy delta innerTy)
  | lower {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
      {delta : Nat} {v : Term} {innerTy : Val} :
    HasType fuel prog bound stage allowCap ctx v (.liftTy delta innerTy) →
    HasType fuel prog bound stage allowCap ctx (.lower v) innerTy
  | prop {allowCap : Bool} {ctx : CheckCtx} :
    HasType fuel prog bound .erased allowCap ctx .prop (.space 1)
  | isTrue {allowCap : Bool} {ctx : CheckCtx} {c : Term} :
    HasType fuel prog bound .erased false ctx c .boolTy →
    HasType fuel prog bound .erased allowCap ctx (.isTrue c) .prop
  | trueIntro {allowCap : Bool} {ctx : CheckCtx} :
    HasType fuel prog bound .erased allowCap ctx
      .trueIntro (.isTrue (.boolLit true))
  | divUnchecked {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
      {l r p : Term} {rVal : Val} :
    HasType fuel prog bound stage allowCap ctx l .u64Ty →
    HasType fuel prog bound stage allowCap ctx r .u64Ty →
    eval fuel prog ctx.env r = .ok rVal →
    HasType fuel prog bound .erased false ctx p (.isTrue (neZeroVal rVal)) →
    HasType fuel prog bound stage allowCap ctx
      (.divUnchecked l r p) .u64Ty
  | conv {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
      {t : Term} {actual expected : Val} :
    HasType fuel prog bound stage allowCap ctx t actual →
    conv fuel prog ctx.lvl (.space 0) expected actual = .ok true →
    HasType fuel prog bound stage allowCap ctx t expected

/-- Declarative well-typedness of a definition's parameter telescope. -/
public inductive WellTypedParams (fuel : Nat) (prog : CProgram)
    (bound : Nat) (kind : PiKind) :
    CheckCtx → List CParam → CheckCtx → Prop where
  | nil (ctx : CheckCtx) :
    WellTypedParams fuel prog bound kind ctx [] ctx
  | consSpace {ctx ctxOut : CheckCtx} {p : CParam} {ps : List CParam}
      {n : Nat} {tyVal : Val} :
    HasType fuel prog bound .erased false ctx p.ty (.space n) →
    (p.mult ≠ .zero → n = 0) →
    eval fuel prog ctx.env p.ty = .ok tyVal →
    WellTypedParams fuel prog bound kind
      (ctx.pushFresh p.mult tyVal false) ps ctxOut →
    WellTypedParams fuel prog bound kind ctx (p :: ps) ctxOut
  | consCap {ctx ctxOut : CheckCtx} {p : CParam} {ps : List CParam}
      {tyVal : Val} :
    kind = .cap →
    p.mult ≠ .zero →
    HasType fuel prog bound .erased false ctx p.ty .cap →
    eval fuel prog ctx.env p.ty = .ok tyVal →
    WellTypedParams fuel prog bound kind
      (ctx.pushFresh p.mult tyVal true) ps ctxOut →
    WellTypedParams fuel prog bound kind ctx (p :: ps) ctxOut
  | consProp {ctx ctxOut : CheckCtx} {p : CParam} {ps : List CParam}
      {tyVal : Val} :
    p.mult = .zero →
    HasType fuel prog bound .erased false ctx p.ty .prop →
    eval fuel prog ctx.env p.ty = .ok tyVal →
    WellTypedParams fuel prog bound kind
      (ctx.pushFresh .zero tyVal false) ps ctxOut →
    WellTypedParams fuel prog bound kind ctx (p :: ps) ctxOut

/-- Declarative well-typedness of a top-level definition. -/
public structure WellTypedDef (fuel : Nat) (prog : CProgram)
    (fid : Nat) (d : CDef) : Prop where
  unfold_pure : d.unfold = true → d.piKind = .pure
  body_typed : ∃ (ctx : CheckCtx) (retVal : Val),
    WellTypedParams fuel prog fid d.piKind CheckCtx.empty d.params ctx ∧
    HasType fuel prog fid .erased false ctx d.retTy (.space 0) ∧
    eval fuel prog ctx.env d.retTy = .ok retVal ∧
    (fid = prog.mainId →
      conv fuel prog ctx.lvl (.space 0) retVal .u64Ty = .ok true) ∧
    HasType fuel prog fid .runtime (d.piKind == .cap) ctx d.body retVal

/-- Declarative well-typedness of a Core TT program. -/
public structure WellTypedProgram (fuel : Nat) (prog : CProgram) : Prop where
  main_lt : prog.mainId < prog.defs.size
  main_mask : ∃ mask : List Bool,
    buildParamMask prog.caps (prog.defs[prog.mainId]).params = .ok mask ∧
      mask.any _root_.id = false
  main_no_zero :
    (prog.defs[prog.mainId]).params.any (fun p => p.mult == .zero) = false
  defs_wt : ∀ (fid : Nat) (h : fid < prog.defs.size),
    WellTypedDef fuel prog fid prog.defs[fid]

private theorem checkTerm_other_eq {fuel : Nat} {prog : CProgram}
    {bound : Nat} {stage : CheckStage} {allowCap : Bool}
    {ctx : CheckCtx} {t : Term} {expected : Val}
    (hNotLam : ∀ b, t ≠ .lam b)
    (hNotLet : ∀ m ty v b, t ≠ .letIn m ty v b)
    (hNotPair : ∀ m1 m2 a b, t ≠ .pair m1 m2 a b)
    (hNotLift : ∀ v, t ≠ .lift v) :
    checkTerm fuel prog bound stage allowCap ctx t expected =
      (do
        let actual <- inferTerm fuel prog bound stage allowCap ctx t
        let ok <- conv fuel prog ctx.lvl (.space 0) expected actual
        if ok then .ok () else .error (.typeError "type mismatch")) := by
  cases t <;> first
    | exact absurd rfl (hNotLam _)
    | exact absurd rfl (hNotLet _ _ _ _)
    | exact absurd rfl (hNotPair _ _ _ _)
    | exact absurd rfl (hNotLift _)
    | simp [checkTerm]

mutual
  /-- Soundness of bidirectional type inference against `HasType`. -/
  public theorem inferTerm_sound {fuel : Nat} {prog : CProgram}
      {bound : Nat} {stage : CheckStage} {allowCap : Bool}
      {ctx : CheckCtx} {t : Term} {ty : Val}
      (hOk : inferTerm fuel prog bound stage allowCap ctx t = .ok ty) :
      HasType fuel prog bound stage allowCap ctx t ty := by
    match hTerm : t with
    | .space lvl =>
      subst hTerm
      cases stage with
      | runtime => simp [inferTerm, bne, BEq.beq] at hOk
      | erased =>
        simp [inferTerm, bne, BEq.beq] at hOk
        subst hOk
        exact .space lvl
    | .cap =>
      subst hTerm
      simp [inferTerm] at hOk
    | .u64Ty =>
      subst hTerm
      cases stage with
      | runtime => simp [inferTerm, bne, BEq.beq] at hOk
      | erased =>
        simp [inferTerm, bne, BEq.beq] at hOk
        subst hOk
        exact .u64Ty
    | .unitTy =>
      subst hTerm
      cases stage with
      | runtime => simp [inferTerm, bne, BEq.beq] at hOk
      | erased =>
        simp [inferTerm, bne, BEq.beq] at hOk
        subst hOk
        exact .unitTy
    | .unitLit =>
      subst hTerm
      simp only [inferTerm, Except.ok.injEq] at hOk
      subst hOk
      exact .unitLit
    | .unitRec motive scrut body =>
      subst hTerm
      unfold inferTerm at hOk
      simp only [Bind.bind, Except.bind] at hOk
      cases hM : inferTerm fuel prog bound .erased false
          (ctx.pushFresh .many .unitTy false) motive with
      | error e => simp [hM] at hOk
      | ok mSort =>
        simp only [hM] at hOk
        cases mSort with
        | space n =>
          simp only at hOk
          by_cases hGuard : (stage == .runtime && n != 0) = true
          · simp [hGuard] at hOk
          · have hMultOk : stage = .runtime → n = 0 := by
              intro hSt
              subst hSt
              by_cases hn : n = 0
              · exact hn
              · exfalso
                apply hGuard
                simp [bne, BEq.beq, hn]
            simp only [hGuard, Bool.false_eq_true, ↓reduceIte] at hOk
            cases hScrut : checkTerm fuel prog bound stage allowCap
                ctx scrut .unitTy with
            | error e =>
              simp only [hScrut] at hOk
              simp at hOk
            | ok _ =>
              simp only [hScrut] at hOk
              cases hBodyTy : eval fuel prog (.unitLit :: ctx.env) motive with
              | error e => simp [hBodyTy] at hOk
              | ok bodyTy =>
                simp only [hBodyTy] at hOk
                cases hBody : checkTerm fuel prog bound stage allowCap
                    ctx body bodyTy with
                | error e =>
                  simp only [hBody] at hOk
                  simp at hOk
                | ok _ =>
                  simp only [hBody] at hOk
                  cases hScrutVal : eval fuel prog ctx.env scrut with
                  | error e => simp [hScrutVal] at hOk
                  | ok scrutVal =>
                    simp only [hScrutVal] at hOk
                    exact .unitRec (inferTerm_sound hM) hMultOk
                      (checkTerm_sound hScrut) hBodyTy
                      (checkTerm_sound hBody) hScrutVal hOk
        | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _ | neverTy
        | capRef _ | pi _ _ _ _ | lam _ | u64Lit _ | sigma _ _ _ _
        | pair _ _ _ _ | liftTy _ _ | lift _ | prop | isTrue _ | trueIntro
        | neu _ =>
          simp at hOk
    | .boolTy =>
      subst hTerm
      cases stage with
      | runtime => simp [inferTerm, bne, BEq.beq] at hOk
      | erased =>
        simp [inferTerm, bne, BEq.beq] at hOk
        subst hOk
        exact .boolTy
    | .boolLit b =>
      subst hTerm
      simp only [inferTerm, Except.ok.injEq] at hOk
      subst hOk
      exact .boolLit b
    | .boolRec motive scrut thenBranch elseBranch =>
      subst hTerm
      unfold inferTerm at hOk
      simp only [Bind.bind, Except.bind] at hOk
      cases hM : inferTerm fuel prog bound .erased false
          (ctx.pushFresh .many .boolTy false) motive with
      | error e => simp [hM] at hOk
      | ok mSort =>
        simp only [hM] at hOk
        cases mSort with
        | space n =>
          simp only at hOk
          by_cases hGuard : (stage == .runtime && n != 0) = true
          · simp [hGuard] at hOk
          · have hMultOk : stage = .runtime → n = 0 := by
              intro hSt
              subst hSt
              by_cases hn : n = 0
              · exact hn
              · exfalso
                apply hGuard
                simp [bne, BEq.beq, hn]
            simp only [hGuard, Bool.false_eq_true, ↓reduceIte] at hOk
            cases hScrut : checkTerm fuel prog bound stage allowCap
                ctx scrut .boolTy with
            | error e =>
              simp only [hScrut] at hOk
              simp at hOk
            | ok _ =>
              simp only [hScrut] at hOk
              cases hScrutVal : eval fuel prog ctx.env scrut with
              | error e => simp [hScrutVal] at hOk
              | ok scrutVal =>
                simp only [hScrutVal] at hOk
                cases hThenTy :
                    eval fuel prog (.boolLit true :: ctx.env) motive with
                | error e => simp [hThenTy] at hOk
                | ok thenTy =>
                  simp only [hThenTy] at hOk
                  cases hThen : checkTerm fuel prog bound stage allowCap
                      (ctx.pushFresh .zero
                        (boolPathPremise prog
                          (ctx.entries.map (fun e => e.isCap))
                          scrut scrutVal false) false)
                      thenBranch thenTy with
                  | error e =>
                    simp only [hThen] at hOk
                    simp at hOk
                  | ok _ =>
                    simp only [hThen] at hOk
                    cases hElseTy :
                        eval fuel prog (.boolLit false :: ctx.env) motive with
                    | error e => simp [hElseTy] at hOk
                    | ok elseTy =>
                      simp only [hElseTy] at hOk
                      cases hElse : checkTerm fuel prog bound stage allowCap
                          (ctx.pushFresh .zero
                            (boolPathPremise prog
                              (ctx.entries.map (fun e => e.isCap))
                              scrut scrutVal true) false)
                          elseBranch elseTy with
                      | error e =>
                        simp only [hElse] at hOk
                        simp at hOk
                      | ok _ =>
                        simp only [hElse] at hOk
                        exact .boolRec (inferTerm_sound hM) hMultOk
                          (checkTerm_sound hScrut) hScrutVal hThenTy
                          (checkTerm_sound hThen) hElseTy
                          (checkTerm_sound hElse) hOk
        | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _ | neverTy
        | capRef _ | pi _ _ _ _ | lam _ | u64Lit _ | sigma _ _ _ _
        | pair _ _ _ _ | liftTy _ _ | lift _ | prop | isTrue _ | trueIntro
        | neu _ =>
          simp at hOk
    | .neverTy =>
      subst hTerm
      cases stage with
      | runtime => simp [inferTerm, bne, BEq.beq] at hOk
      | erased =>
        simp [inferTerm, bne, BEq.beq] at hOk
        subst hOk
        exact .neverTy
    | .neverRec motive scrut =>
      subst hTerm
      unfold inferTerm at hOk
      simp only [Bind.bind, Except.bind] at hOk
      cases hM : inferTerm fuel prog bound .erased false
          (ctx.pushFresh .many .neverTy false) motive with
      | error e => simp [hM] at hOk
      | ok mSort =>
        simp only [hM] at hOk
        cases mSort with
        | space n =>
          simp only at hOk
          by_cases hGuard : (stage == .runtime && n != 0) = true
          · simp [hGuard] at hOk
          · have hMultOk : stage = .runtime → n = 0 := by
              intro hSt
              subst hSt
              by_cases hn : n = 0
              · exact hn
              · exfalso
                apply hGuard
                simp [bne, BEq.beq, hn]
            simp only [hGuard, Bool.false_eq_true, ↓reduceIte] at hOk
            cases hScrut : checkTerm fuel prog bound stage allowCap
                ctx scrut .neverTy with
            | error e =>
              simp only [hScrut] at hOk
              simp at hOk
            | ok _ =>
              simp only [hScrut] at hOk
              cases hScrutVal : eval fuel prog ctx.env scrut with
              | error e => simp [hScrutVal] at hOk
              | ok scrutVal =>
                simp only [hScrutVal] at hOk
                exact .neverRec (inferTerm_sound hM) hMultOk
                  (checkTerm_sound hScrut) hScrutVal hOk
        | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _ | neverTy
        | capRef _ | pi _ _ _ _ | lam _ | u64Lit _ | sigma _ _ _ _
        | pair _ _ _ _ | liftTy _ _ | lift _ | prop | isTrue _ | trueIntro
        | neu _ =>
          simp at hOk
    | .trapAbort reason capArg =>
      subst hTerm
      unfold inferTerm at hOk
      by_cases hGuard : (stage != .runtime || !allowCap) = true
      · simp [hGuard] at hOk
      · have hSt : stage = .runtime := by
          cases stage <;> simp [bne, BEq.beq] at hGuard ⊢
        have hCap : allowCap = true := by
          cases allowCap <;> simp at hGuard ⊢
        subst hSt hCap
        simp only [hGuard, Bool.false_eq_true, ↓reduceIte] at hOk
        by_cases hCaps : 0 < prog.caps.size
        · simp only [hCaps, decide_true, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, Bind.bind, Except.bind] at hOk
          cases hC : checkTerm fuel prog bound .runtime true ctx capArg
              (.capRef 0) with
          | error e =>
            simp only [hC] at hOk
            simp at hOk
          | ok _ =>
            simp only [hC, Except.ok.injEq] at hOk
            subst hOk
            exact .trapAbort reason hCaps (checkTerm_sound hC)
        · simp [hCaps] at hOk
    | .ann term ty =>
      subst hTerm
      unfold inferTerm at hOk
      simp only [Bind.bind, Except.bind] at hOk
      cases hTySort : inferTerm fuel prog bound .erased false ctx ty with
      | error e => simp [hTySort] at hOk
      | ok tySort =>
        simp only [hTySort] at hOk
        cases tySort with
        | space n =>
          simp only at hOk
          by_cases hGuard : (stage == .runtime && n != 0) = true
          · simp [hGuard] at hOk
          · have hMultOk : stage = .runtime → n = 0 := by
              intro hSt
              subst hSt
              by_cases hn : n = 0
              · exact hn
              · exfalso
                apply hGuard
                simp [bne, BEq.beq, hn]
            simp only [hGuard, Bool.false_eq_true, ↓reduceIte] at hOk
            cases hTyEv : eval fuel prog ctx.env ty with
            | error e => simp [hTyEv] at hOk
            | ok tyVal =>
              simp only [hTyEv] at hOk
              cases hTermChk : checkTerm fuel prog bound stage allowCap
                  ctx term tyVal with
              | error e =>
                simp only [hTermChk] at hOk
                simp at hOk
              | ok _ =>
                simp only [hTermChk, Except.ok.injEq] at hOk
                subst hOk
                exact .annSpace (inferTerm_sound hTySort) hMultOk hTyEv
                  (checkTerm_sound hTermChk)
        | cap =>
          simp only at hOk
          by_cases hGuard : (stage != .runtime || !allowCap) = true
          · simp [hGuard] at hOk
          · have hSt : stage = .runtime := by
              cases stage <;> simp [bne, BEq.beq] at hGuard ⊢
            have hCap : allowCap = true := by
              cases allowCap <;> simp at hGuard ⊢
            subst hSt hCap
            simp only [hGuard, Bool.false_eq_true, ↓reduceIte] at hOk
            cases hTyEv : eval fuel prog ctx.env ty with
            | error e => simp [hTyEv] at hOk
            | ok tyVal =>
              simp only [hTyEv] at hOk
              cases hTermChk : checkTerm fuel prog bound .runtime true
                  ctx term tyVal with
              | error e =>
                simp only [hTermChk] at hOk
                simp at hOk
              | ok _ =>
                simp only [hTermChk, Except.ok.injEq] at hOk
                subst hOk
                exact .annCap (inferTerm_sound hTySort) hTyEv
                  (checkTerm_sound hTermChk)
        | prop =>
          simp only at hOk
          cases stage with
          | runtime => simp [bne, BEq.beq] at hOk
          | erased =>
            simp only [bne, BEq.beq, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte] at hOk
            cases hTyEv : eval fuel prog ctx.env ty with
            | error e => simp [hTyEv] at hOk
            | ok tyVal =>
              simp only [hTyEv] at hOk
              cases hTermChk : checkTerm fuel prog bound .erased false
                  ctx term tyVal with
              | error e =>
                simp only [hTermChk] at hOk
                simp at hOk
              | ok _ =>
                simp only [hTermChk, Except.ok.injEq] at hOk
                subst hOk
                exact .annProp (inferTerm_sound hTySort) hTyEv
                  (checkTerm_sound hTermChk)
        | u64Ty | unitTy | unitLit | boolTy | boolLit _ | neverTy | capRef _
        | pi _ _ _ _ | lam _ | u64Lit _ | sigma _ _ _ _ | pair _ _ _ _
        | liftTy _ _ | lift _ | isTrue _ | trueIntro | neu _ =>
          simp at hOk
    | .capRef capId =>
      subst hTerm
      cases stage with
      | runtime => simp [inferTerm, bne, BEq.beq] at hOk
      | erased =>
        simp only [inferTerm, bne, BEq.beq, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte] at hOk
        by_cases hCap : capId < prog.caps.size
        · simp only [hCap, ↓reduceIte, Except.ok.injEq] at hOk
          subst hOk
          exact .capRef hCap
        · simp [hCap] at hOk
    | .pi kind mult dom cod =>
      subst hTerm
      cases stage with
      | runtime => simp [inferTerm, bne, BEq.beq] at hOk
      | erased =>
        unfold inferTerm at hOk
        simp only [bne, BEq.beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bind.bind, Except.bind] at hOk
        cases hDom : inferTerm fuel prog bound .erased false ctx dom with
        | error e => simp [hDom] at hOk
        | ok domSort =>
          simp only [hDom] at hOk
          cases domSort with
          | space n =>
            simp only at hOk
            cases hDomVal : eval fuel prog ctx.env dom with
            | error e => simp [hDomVal] at hOk
            | ok domVal =>
              simp only [hDomVal] at hOk
              cases hCod : inferTerm fuel prog bound .erased false
                  (ctx.pushFresh mult domVal false) cod with
              | error e => simp [hCod] at hOk
              | ok codSort =>
                simp only [hCod] at hOk
                cases kind with
                | pure =>
                  cases codSort with
                  | space m =>
                    simp only [Except.ok.injEq] at hOk
                    subst hOk
                    exact .piPure (inferTerm_sound hDom) hDomVal
                      (inferTerm_sound hCod)
                  | prop =>
                    simp only [Except.ok.injEq] at hOk
                    subst hOk
                    exact .piPureProp (inferTerm_sound hDom) hDomVal
                      (inferTerm_sound hCod)
                  | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _
                  | neverTy | capRef _ | pi _ _ _ _ | lam _ | u64Lit _
                  | sigma _ _ _ _ | pair _ _ _ _ | liftTy _ _ | lift _
                  | isTrue _ | trueIntro | neu _ =>
                    simp at hOk
                | cap =>
                  cases codSort with
                  | space m =>
                    simp only [Except.ok.injEq] at hOk
                    subst hOk
                    exact .piCapSpace (inferTerm_sound hDom) hDomVal
                      (inferTerm_sound hCod) (Or.inl ⟨m, rfl⟩)
                  | cap =>
                    simp only [Except.ok.injEq] at hOk
                    subst hOk
                    exact .piCapSpace (inferTerm_sound hDom) hDomVal
                      (inferTerm_sound hCod) (Or.inr rfl)
                  | u64Ty | unitTy | unitLit | boolTy | boolLit _ | neverTy
                  | capRef _ | pi _ _ _ _ | lam _ | u64Lit _ | sigma _ _ _ _
                  | pair _ _ _ _ | liftTy _ _ | lift _ | prop | isTrue _
                  | trueIntro | neu _ =>
                    simp at hOk
          | prop =>
            simp only at hOk
            cases mult with
            | one | many => simp at hOk
            | zero =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
              cases hDomVal : eval fuel prog ctx.env dom with
              | error e => simp [hDomVal] at hOk
              | ok domVal =>
                simp only [hDomVal] at hOk
                cases hCod : inferTerm fuel prog bound .erased false
                    (ctx.pushFresh .zero domVal false) cod with
                | error e => simp [hCod] at hOk
                | ok codSort =>
                  simp only [hCod] at hOk
                  cases kind with
                  | pure =>
                    cases codSort with
                    | space m =>
                      simp only [Except.ok.injEq] at hOk
                      subst hOk
                      exact .piPropSpace (inferTerm_sound hDom) hDomVal
                        (inferTerm_sound hCod)
                    | prop =>
                      simp only [Except.ok.injEq] at hOk
                      subst hOk
                      exact .piPropProp (inferTerm_sound hDom) hDomVal
                        (inferTerm_sound hCod)
                    | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _
                    | neverTy | capRef _ | pi _ _ _ _ | lam _ | u64Lit _
                    | sigma _ _ _ _ | pair _ _ _ _ | liftTy _ _ | lift _
                    | isTrue _ | trueIntro | neu _ =>
                      simp at hOk
                  | cap =>
                    cases codSort with
                    | space m =>
                      simp only [Except.ok.injEq] at hOk
                      subst hOk
                      exact .piPropCap (inferTerm_sound hDom) hDomVal
                        (inferTerm_sound hCod) (Or.inl ⟨m, rfl⟩)
                    | cap =>
                      simp only [Except.ok.injEq] at hOk
                      subst hOk
                      exact .piPropCap (inferTerm_sound hDom) hDomVal
                        (inferTerm_sound hCod) (Or.inr rfl)
                    | u64Ty | unitTy | unitLit | boolTy | boolLit _
                    | neverTy | capRef _ | pi _ _ _ _ | lam _ | u64Lit _
                    | sigma _ _ _ _ | pair _ _ _ _ | liftTy _ _ | lift _
                    | prop | isTrue _ | trueIntro | neu _ =>
                      simp at hOk
          | cap =>
            simp only at hOk
            cases kind with
            | pure => simp at hOk
            | cap =>
              cases mult with
              | zero => simp at hOk
              | one =>
                simp only [Bool.not_true, Bool.false_or,
                  Bool.false_eq_true, ↓reduceIte] at hOk
                cases hDomVal : eval fuel prog ctx.env dom with
                | error e => simp [hDomVal] at hOk
                | ok domVal =>
                  simp only [hDomVal] at hOk
                  cases hCod : inferTerm fuel prog bound .erased false
                      (ctx.pushFresh .one domVal true) cod with
                  | error e => simp [hCod] at hOk
                  | ok codSort =>
                    simp only [hCod] at hOk
                    cases codSort with
                    | space m =>
                      simp only [Except.ok.injEq] at hOk
                      subst hOk
                      exact .piCapCap (by decide) (inferTerm_sound hDom) hDomVal
                        (inferTerm_sound hCod) (Or.inl ⟨m, rfl⟩)
                    | cap =>
                      simp only [Except.ok.injEq] at hOk
                      subst hOk
                      exact .piCapCap (by decide) (inferTerm_sound hDom) hDomVal
                        (inferTerm_sound hCod) (Or.inr rfl)
                    | u64Ty | unitTy | unitLit | boolTy | boolLit _ | neverTy
                    | capRef _ | pi _ _ _ _ | lam _ | u64Lit _
                    | sigma _ _ _ _ | pair _ _ _ _ | liftTy _ _ | lift _
                    | prop | isTrue _ | trueIntro | neu _ =>
                      simp at hOk
              | many =>
                simp only [Bool.not_true, Bool.false_or,
                  Bool.false_eq_true, ↓reduceIte] at hOk
                cases hDomVal : eval fuel prog ctx.env dom with
                | error e => simp [hDomVal] at hOk
                | ok domVal =>
                  simp only [hDomVal] at hOk
                  cases hCod : inferTerm fuel prog bound .erased false
                      (ctx.pushFresh .many domVal true) cod with
                  | error e => simp [hCod] at hOk
                  | ok codSort =>
                    simp only [hCod] at hOk
                    cases codSort with
                    | space m =>
                      simp only [Except.ok.injEq] at hOk
                      subst hOk
                      exact .piCapCap (by decide) (inferTerm_sound hDom) hDomVal
                        (inferTerm_sound hCod) (Or.inl ⟨m, rfl⟩)
                    | cap =>
                      simp only [Except.ok.injEq] at hOk
                      subst hOk
                      exact .piCapCap (by decide) (inferTerm_sound hDom) hDomVal
                        (inferTerm_sound hCod) (Or.inr rfl)
                    | u64Ty | unitTy | unitLit | boolTy | boolLit _ | neverTy
                    | capRef _ | pi _ _ _ _ | lam _ | u64Lit _
                    | sigma _ _ _ _ | pair _ _ _ _ | liftTy _ _ | lift _
                    | prop | isTrue _ | trueIntro | neu _ =>
                      simp at hOk
          | u64Ty | unitTy | unitLit | boolTy | boolLit _ | neverTy | capRef _
          | pi _ _ _ _ | lam _ | u64Lit _ | sigma _ _ _ _ | pair _ _ _ _
          | liftTy _ _ | lift _ | isTrue _ | trueIntro | neu _ =>
            simp at hOk
    | .lam _ =>
      subst hTerm
      simp [inferTerm] at hOk
    | .app fn arg =>
      subst hTerm
      unfold inferTerm at hOk
      simp only [Bind.bind, Except.bind] at hOk
      cases hFn : inferTerm fuel prog bound stage allowCap ctx fn with
      | error e => simp [hFn] at hOk
      | ok fnTy =>
        simp only [hFn] at hOk
        cases fnTy with
        | pi kind mult domVal codCl =>
          simp only at hOk
          by_cases hGuard :
              (kind == .cap && (stage != .runtime || !allowCap)) = true
          · simp [hGuard] at hOk
          · have hCapOk :
                kind = .cap → stage = .runtime ∧ allowCap = true := by
              intro hk
              subst hk
              cases stage <;> cases allowCap <;>
                simp [bne, BEq.beq] at hGuard ⊢
            simp only [hGuard, Bool.false_eq_true, ↓reduceIte] at hOk
            cases hArg : checkTerm fuel prog bound
                (if mult == .zero then .erased else stage)
                (if mult == .zero then false else allowCap)
                ctx arg domVal with
            | error e =>
              simp only [hArg] at hOk
              simp at hOk
            | ok _ =>
              simp only [hArg] at hOk
              cases hArgVal : eval fuel prog ctx.env arg with
              | error e => simp [hArgVal] at hOk
              | ok argVal =>
                simp only [hArgVal] at hOk
                exact .app (inferTerm_sound hFn) hCapOk
                  (checkTerm_sound hArg) hArgVal hOk
        | space _ | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _
        | neverTy | capRef _ | lam _ | u64Lit _ | sigma _ _ _ _
        | pair _ _ _ _ | liftTy _ _ | lift _ | prop | isTrue _ | trueIntro
        | neu _ =>
          simp at hOk
    | .var ix =>
      subst hTerm
      unfold inferTerm at hOk
      cases hEntry : ctx.entries[ix]? with
      | none => simp [hEntry] at hOk
      | some entry =>
        simp only [hEntry] at hOk
        by_cases hMult : (stage == .runtime && entry.mult == .zero) = true
        · simp [hMult] at hOk
        · simp only [hMult, Bool.false_eq_true, ↓reduceIte] at hOk
          by_cases hCap :
              (entry.isCap && (stage == .erased || !allowCap)) = true
          · simp [hCap] at hOk
          · simp only [hCap, Bool.false_eq_true, ↓reduceIte,
              Except.ok.injEq] at hOk
            subst hOk
            have hMultOk : stage = .runtime → entry.mult ≠ .zero := by
              intro hSt hZ
              subst hSt
              simp [hZ] at hMult
            have hCapOk :
                entry.isCap = true → stage = .runtime ∧ allowCap = true := by
              intro hc
              cases stage <;> cases allowCap <;> simp [hc] at hCap ⊢
            exact .var hEntry hMultOk hCapOk
    | .defRef id =>
      subst hTerm
      unfold inferTerm at hOk
      by_cases hGe : id ≥ bound
      · simp [hGe] at hOk
      · have hLt : id < bound := by omega
        simp only [hGe, ↓reduceIte] at hOk
        cases hDef : prog.defs[id]? with
        | none => simp [hDef] at hOk
        | some d =>
          simp only [hDef] at hOk
          by_cases hCap :
              (d.piKind == .cap && (stage == .erased || !allowCap)) = true
          · simp [hCap] at hOk
          · simp only [hCap, Bool.false_eq_true, ↓reduceIte] at hOk
            have hCapOk :
                d.piKind = .cap → stage = .runtime ∧ allowCap = true := by
              intro hk
              cases stage <;> cases allowCap <;>
                simp [hk, BEq.beq] at hCap ⊢
            exact .defRef hLt hDef hCapOk hOk
    | .letIn mult ty val body =>
      subst hTerm
      unfold inferTerm at hOk
      simp only [Bind.bind, Except.bind] at hOk
      cases hHdr : checkLetHeader fuel prog bound stage allowCap
          ctx mult ty val with
      | error e => simp [hHdr] at hOk
      | ok ctx' =>
        simp only [hHdr] at hOk
        rcases checkLetHeader_sound hHdr with
          ⟨n, tyVal, valSem, hTy, hMult, hTyEv, hVal, hValEv, hEq⟩ |
          ⟨tyVal, valSem, hSt, hCap, hMult, hTy, hTyEv, hVal, hValEv, hEq⟩ |
          ⟨tyVal, valSem, hMult, hTy, hTyEv, hVal, hValEv, hEq⟩
        · subst hEq
          exact .letSpace hTy hMult hTyEv hVal hValEv (inferTerm_sound hOk)
        · subst hSt hCap hEq
          exact .letCap hMult hTy hTyEv hVal hValEv (inferTerm_sound hOk)
        · subst hMult hEq
          exact .letProp hTy hTyEv hVal hValEv (inferTerm_sound hOk)
    | .u64Lit v =>
      subst hTerm
      simp only [inferTerm, Except.ok.injEq] at hOk
      subst hOk
      exact .u64Lit v
    | .primBin op left right capArg =>
      subst hTerm
      unfold inferTerm at hOk
      cases op with
      | wrappingAdd =>
        cases capArg with
        | some _ => simp at hOk
        | none =>
          simp only [Bind.bind, Except.bind] at hOk
          cases hL : checkTerm fuel prog bound stage allowCap
              ctx left .u64Ty with
          | error e => simp [hL] at hOk
          | ok _ =>
            simp only [hL] at hOk
            cases hR : checkTerm fuel prog bound stage allowCap
                ctx right .u64Ty with
            | error e => simp [hR] at hOk
            | ok _ =>
              simp only [hR, Except.ok.injEq] at hOk
              subst hOk
              exact .primWrapping (checkTerm_sound hL) (checkTerm_sound hR)
      | checkedAdd =>
        cases hCapArg : capArg with
        | none =>
          rw [hCapArg] at hOk
          dsimp only at hOk
          cases hOk
        | some c =>
          rw [hCapArg] at hOk
          have _hSz : termSize c <
              termSize (.primBin .checkedAdd left right capArg) := by
            simp [hCapArg, termSize, optTermSize]
            omega
          by_cases hGuard : (stage != .runtime || !allowCap) = true
          · simp only [hGuard, ↓reduceIte] at hOk
            simp at hOk
          · have hSt : stage = .runtime := by
              cases stage <;> simp [bne, BEq.beq] at hGuard ⊢
            have hCap : allowCap = true := by
              cases allowCap <;> simp at hGuard ⊢
            subst hSt hCap
            simp only [hGuard, Bool.false_eq_true, ↓reduceIte] at hOk
            by_cases hCaps : 0 < prog.caps.size
            · simp only [hCaps, decide_true, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte, Bind.bind,
                Except.bind] at hOk
              cases hL : checkTerm fuel prog bound .runtime true
                  ctx left .u64Ty with
              | error e =>
                simp only [hL] at hOk
                simp at hOk
              | ok _ =>
                simp only [hL] at hOk
                cases hR : checkTerm fuel prog bound .runtime true
                    ctx right .u64Ty with
                | error e =>
                  simp only [hR] at hOk
                  simp at hOk
                | ok _ =>
                  simp only [hR] at hOk
                  cases hC : checkTerm fuel prog bound .runtime true
                      ctx c (.capRef 0) with
                  | error e =>
                    simp only [hC] at hOk
                    simp at hOk
                  | ok _ =>
                    simp only [hC, Except.ok.injEq] at hOk
                    subst hOk
                    exact .primCheckedAdd hCaps (checkTerm_sound hL)
                      (checkTerm_sound hR) (checkTerm_sound hC)
            · simp only [hCaps, decide_false, Bool.not_false,
                ↓reduceIte] at hOk
              simp at hOk
      | checkedDiv =>
        cases hCapArg : capArg with
        | none =>
          rw [hCapArg] at hOk
          dsimp only at hOk
          cases hOk
        | some c =>
          rw [hCapArg] at hOk
          have _hSz : termSize c <
              termSize (.primBin .checkedDiv left right capArg) := by
            simp [hCapArg, termSize, optTermSize]
            omega
          by_cases hGuard : (stage != .runtime || !allowCap) = true
          · simp only [hGuard, ↓reduceIte] at hOk
            simp at hOk
          · have hSt : stage = .runtime := by
              cases stage <;> simp [bne, BEq.beq] at hGuard ⊢
            have hCap : allowCap = true := by
              cases allowCap <;> simp at hGuard ⊢
            subst hSt hCap
            simp only [hGuard, Bool.false_eq_true, ↓reduceIte] at hOk
            by_cases hCaps : 0 < prog.caps.size
            · simp only [hCaps, decide_true, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte, Bind.bind,
                Except.bind] at hOk
              cases hL : checkTerm fuel prog bound .runtime true
                  ctx left .u64Ty with
              | error e =>
                simp only [hL] at hOk
                simp at hOk
              | ok _ =>
                simp only [hL] at hOk
                cases hR : checkTerm fuel prog bound .runtime true
                    ctx right .u64Ty with
                | error e =>
                  simp only [hR] at hOk
                  simp at hOk
                | ok _ =>
                  simp only [hR] at hOk
                  cases hC : checkTerm fuel prog bound .runtime true
                      ctx c (.capRef 0) with
                  | error e =>
                    simp only [hC] at hOk
                    simp at hOk
                  | ok _ =>
                    simp only [hC, Except.ok.injEq] at hOk
                    subst hOk
                    exact .primCheckedDiv hCaps (checkTerm_sound hL)
                      (checkTerm_sound hR) (checkTerm_sound hC)
            · simp only [hCaps, decide_false, Bool.not_false,
                ↓reduceIte] at hOk
              simp at hOk
      | eq | ne | lt | le =>
        cases capArg with
        | some _ => simp at hOk
        | none =>
          simp only [Bind.bind, Except.bind] at hOk
          cases hL : checkTerm fuel prog bound stage allowCap
              ctx left .u64Ty with
          | error e => simp [hL] at hOk
          | ok _ =>
            simp only [hL] at hOk
            cases hR : checkTerm fuel prog bound stage allowCap
                ctx right .u64Ty with
            | error e => simp [hR] at hOk
            | ok _ =>
              simp only [hR, Except.ok.injEq] at hOk
              subst hOk
              exact .primCmp (by constructor)
                (checkTerm_sound hL) (checkTerm_sound hR)
    | .sigma m1 m2 a b =>
      subst hTerm
      cases stage with
      | runtime => simp [inferTerm, bne, BEq.beq] at hOk
      | erased =>
        unfold inferTerm at hOk
        simp only [bne, BEq.beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bind.bind, Except.bind] at hOk
        cases hA : inferTerm fuel prog bound .erased false ctx a with
        | error e => simp [hA] at hOk
        | ok aSort =>
          simp only [hA] at hOk
          cases aSort with
          | space n =>
            simp only at hOk
            cases hAVal : eval fuel prog ctx.env a with
            | error e => simp [hAVal] at hOk
            | ok aVal =>
              simp only [hAVal] at hOk
              cases hB : inferTerm fuel prog bound .erased false
                  (ctx.pushFresh m1 aVal false) b with
              | error e => simp [hB] at hOk
              | ok bSort =>
                simp only [hB] at hOk
                cases bSort with
                | space m =>
                  simp only [Except.ok.injEq] at hOk
                  subst hOk
                  exact .sigma (inferTerm_sound hA) hAVal (inferTerm_sound hB)
                | prop =>
                  simp only at hOk
                  cases m2 with
                  | one | many => simp at hOk
                  | zero =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                      Except.ok.injEq] at hOk
                    subst hOk
                    exact .sigmaProp (inferTerm_sound hA) hAVal
                      (inferTerm_sound hB)
                | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _ | neverTy
                | capRef _ | pi _ _ _ _ | lam _ | u64Lit _ | sigma _ _ _ _
                | pair _ _ _ _ | liftTy _ _ | lift _ | isTrue _ | trueIntro
                | neu _ =>
                  simp at hOk
          | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _ | neverTy
          | capRef _ | pi _ _ _ _ | lam _ | u64Lit _ | sigma _ _ _ _
          | pair _ _ _ _ | liftTy _ _ | lift _ | prop | isTrue _ | trueIntro
          | neu _ =>
            simp at hOk
    | .pair _ _ _ _ =>
      subst hTerm
      simp [inferTerm] at hOk
    | .fst m1 m2 p =>
      subst hTerm
      unfold inferTerm at hOk
      simp only [Bind.bind, Except.bind] at hOk
      cases hP : inferTerm fuel prog bound stage allowCap ctx p with
      | error e => simp [hP] at hOk
      | ok pTy =>
        simp only [hP] at hOk
        cases pTy with
        | sigma m1' m2' fstTy sndCl =>
          simp only at hOk
          by_cases hMult : (m1 != m1' || m2 != m2') = true
          · simp [hMult] at hOk
          · have hEq1 : m1 = m1' := by
              cases m1 <;> cases m1' <;> simp [bne, BEq.beq] at hMult ⊢
            have hEq2 : m2 = m2' := by
              cases m2 <;> cases m2' <;> simp [bne, BEq.beq] at hMult ⊢
            subst hEq1 hEq2
            simp only [hMult, Bool.false_eq_true, ↓reduceIte] at hOk
            by_cases hErased : (stage == .runtime && m1 == .zero) = true
            · simp [hErased] at hOk
            · have hM1Ok : stage = .runtime → m1 ≠ .zero := by
                intro hSt hZ
                subst hSt hZ
                simp [BEq.beq] at hErased
              simp only [hErased, Bool.false_eq_true, ↓reduceIte,
                Except.ok.injEq] at hOk
              subst hOk
              exact .fst (inferTerm_sound hP) hM1Ok
        | space _ | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _
        | neverTy | capRef _ | pi _ _ _ _ | lam _ | u64Lit _ | pair _ _ _ _
        | liftTy _ _ | lift _ | prop | isTrue _ | trueIntro | neu _ =>
          simp at hOk
    | .snd m1 m2 p =>
      subst hTerm
      unfold inferTerm at hOk
      simp only [Bind.bind, Except.bind] at hOk
      cases hP : inferTerm fuel prog bound stage allowCap ctx p with
      | error e => simp [hP] at hOk
      | ok pTy =>
        simp only [hP] at hOk
        cases pTy with
        | sigma m1' m2' fstTy sndCl =>
          simp only at hOk
          by_cases hMult : (m1 != m1' || m2 != m2') = true
          · simp [hMult] at hOk
          · have hEq1 : m1 = m1' := by
              cases m1 <;> cases m1' <;> simp [bne, BEq.beq] at hMult ⊢
            have hEq2 : m2 = m2' := by
              cases m2 <;> cases m2' <;> simp [bne, BEq.beq] at hMult ⊢
            subst hEq1 hEq2
            simp only [hMult, Bool.false_eq_true, ↓reduceIte] at hOk
            by_cases hErased : (stage == .runtime && m2 == .zero) = true
            · simp [hErased] at hOk
            · have hM2Ok : stage = .runtime → m2 ≠ .zero := by
                intro hSt hZ
                subst hSt hZ
                simp [BEq.beq] at hErased
              simp only [hErased, Bool.false_eq_true, ↓reduceIte] at hOk
              cases hPVal : eval fuel prog ctx.env p with
              | error e => simp [hPVal] at hOk
              | ok pVal =>
                simp only [hPVal] at hOk
                cases hFst : fstVal m1 m2 pVal with
                | error e => simp [hFst] at hOk
                | ok pFst =>
                  simp only [hFst] at hOk
                  exact .snd (inferTerm_sound hP) hM2Ok hPVal hFst hOk
        | space _ | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _
        | neverTy | capRef _ | pi _ _ _ _ | lam _ | u64Lit _ | pair _ _ _ _
        | liftTy _ _ | lift _ | prop | isTrue _ | trueIntro | neu _ =>
          simp at hOk
    | .liftTy delta ty =>
      subst hTerm
      cases stage with
      | runtime => simp [inferTerm, bne, BEq.beq] at hOk
      | erased =>
        unfold inferTerm at hOk
        simp only [bne, BEq.beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bind.bind, Except.bind] at hOk
        cases hTy : inferTerm fuel prog bound .erased false ctx ty with
        | error e => simp [hTy] at hOk
        | ok tySort =>
          simp only [hTy] at hOk
          cases tySort with
          | space n =>
            simp only [Except.ok.injEq] at hOk
            subst hOk
            exact .liftTy (inferTerm_sound hTy)
          | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _ | neverTy
          | capRef _ | pi _ _ _ _ | lam _ | u64Lit _ | sigma _ _ _ _
          | pair _ _ _ _ | liftTy _ _ | lift _ | prop | isTrue _ | trueIntro
          | neu _ =>
            simp at hOk
    | .lift _ =>
      subst hTerm
      simp [inferTerm] at hOk
    | .lower v =>
      subst hTerm
      unfold inferTerm at hOk
      simp only [Bind.bind, Except.bind] at hOk
      cases hV : inferTerm fuel prog bound stage allowCap ctx v with
      | error e => simp [hV] at hOk
      | ok vTy =>
        simp only [hV] at hOk
        cases vTy with
        | liftTy delta innerTy =>
          simp only [Except.ok.injEq] at hOk
          subst hOk
          exact .lower (inferTerm_sound hV)
        | space _ | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _
        | neverTy | capRef _ | pi _ _ _ _ | lam _ | u64Lit _ | sigma _ _ _ _
        | pair _ _ _ _ | lift _ | prop | isTrue _ | trueIntro | neu _ =>
          simp at hOk
    | .prop =>
      subst hTerm
      cases stage with
      | runtime => simp [inferTerm, bne, BEq.beq] at hOk
      | erased =>
        simp [inferTerm, bne, BEq.beq] at hOk
        subst hOk
        exact .prop
    | .isTrue c =>
      subst hTerm
      cases stage with
      | runtime => simp [inferTerm, bne, BEq.beq] at hOk
      | erased =>
        unfold inferTerm at hOk
        simp only [bne, BEq.beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bind.bind, Except.bind] at hOk
        cases hC : checkTerm fuel prog bound .erased false ctx c .boolTy with
        | error e =>
          simp only [hC] at hOk
          simp at hOk
        | ok _ =>
          simp only [hC, Except.ok.injEq] at hOk
          subst hOk
          exact .isTrue (checkTerm_sound hC)
    | .trueIntro =>
      subst hTerm
      cases stage with
      | runtime => simp [inferTerm, bne, BEq.beq] at hOk
      | erased =>
        simp [inferTerm, bne, BEq.beq] at hOk
        subst hOk
        exact .trueIntro
    | .divUnchecked l r p =>
      subst hTerm
      unfold inferTerm at hOk
      simp only [Bind.bind, Except.bind] at hOk
      cases hL : checkTerm fuel prog bound stage allowCap ctx l .u64Ty with
      | error e =>
        simp only [hL] at hOk
        simp at hOk
      | ok _ =>
        simp only [hL] at hOk
        cases hR : checkTerm fuel prog bound stage allowCap ctx r .u64Ty with
        | error e =>
          simp only [hR] at hOk
          simp at hOk
        | ok _ =>
          simp only [hR] at hOk
          cases hREv : eval fuel prog ctx.env r with
          | error e => simp [hREv] at hOk
          | ok rVal =>
            simp only [hREv] at hOk
            cases hP : checkTerm fuel prog bound .erased false ctx p
                (.isTrue (neZeroVal rVal)) with
            | error e =>
              simp only [hP] at hOk
              simp at hOk
            | ok _ =>
              simp only [hP, Except.ok.injEq] at hOk
              subst hOk
              exact .divUnchecked (checkTerm_sound hL) (checkTerm_sound hR)
                hREv (checkTerm_sound hP)
  termination_by (termSize t, (0 : Nat))
  decreasing_by
    all_goals
      first
        | exact Prod.Lex.right _ (by omega)
        | exact Prod.Lex.left _ _ (by assumption)
        | ((try simp only [termSize]);
            exact Prod.Lex.left _ _ (by omega))

  private theorem checkLetHeader_sound {fuel : Nat} {prog : CProgram}
      {bound : Nat} {stage : CheckStage} {allowCap : Bool}
      {ctx ctx' : CheckCtx} {mult : Mult} {ty val : Term}
      (hOk : checkLetHeader fuel prog bound stage allowCap ctx mult ty val =
        .ok ctx') :
      (∃ (n : Nat) (tyVal valSem : Val),
        HasType fuel prog bound .erased false ctx ty (.space n) ∧
        (stage = .runtime → mult ≠ .zero → n = 0) ∧
        eval fuel prog ctx.env ty = .ok tyVal ∧
        HasType fuel prog bound
          (if mult == .zero then .erased else stage)
          (if mult == .zero then false else allowCap)
          ctx val tyVal ∧
        eval fuel prog ctx.env val = .ok valSem ∧
        ctx' = ctx.push mult tyVal false valSem) ∨
      (∃ (tyVal valSem : Val),
        stage = .runtime ∧
        allowCap = true ∧
        mult ≠ .zero ∧
        HasType fuel prog bound .erased false ctx ty .cap ∧
        eval fuel prog ctx.env ty = .ok tyVal ∧
        HasType fuel prog bound .runtime true ctx val tyVal ∧
        eval fuel prog ctx.env val = .ok valSem ∧
        ctx' = ctx.push mult tyVal true valSem) ∨
      (∃ (tyVal valSem : Val),
        mult = .zero ∧
        HasType fuel prog bound .erased false ctx ty .prop ∧
        eval fuel prog ctx.env ty = .ok tyVal ∧
        HasType fuel prog bound .erased false ctx val tyVal ∧
        eval fuel prog ctx.env val = .ok valSem ∧
        ctx' = ctx.push .zero tyVal false valSem) := by
    have _hTyPos : 0 < termSize ty := termSize_pos ty
    have _hValPos : 0 < termSize val := termSize_pos val
    unfold checkLetHeader at hOk
    simp only [Bind.bind, Except.bind] at hOk
    cases hTy : inferTerm fuel prog bound .erased false ctx ty with
    | error e => simp [hTy] at hOk
    | ok tySort =>
      simp only [hTy] at hOk
      cases tySort with
      | space n =>
        simp only at hOk
        by_cases hGuard :
            (stage == .runtime && mult != .zero && n != 0) = true
        · simp [hGuard] at hOk
        · have hMultOk : stage = .runtime → mult ≠ .zero → n = 0 := by
            intro hSt hMz
            subst hSt
            by_cases hNz : n = 0
            · exact hNz
            · exfalso
              apply hGuard
              cases mult with
              | zero => exact absurd rfl hMz
              | one | many => simp [bne, BEq.beq, hNz]
          simp only [hGuard, Bool.false_eq_true, ↓reduceIte] at hOk
          cases hTyEv : eval fuel prog ctx.env ty with
          | error e => simp [hTyEv] at hOk
          | ok tyVal =>
            simp only [hTyEv] at hOk
            cases hVal : checkTerm fuel prog bound
                (if mult == .zero then .erased else stage)
                (if mult == .zero then false else allowCap)
                ctx val tyVal with
            | error e =>
              simp only [hVal] at hOk
              simp at hOk
            | ok _ =>
              simp only [hVal] at hOk
              cases hValEv : eval fuel prog ctx.env val with
              | error e => simp [hValEv] at hOk
              | ok valSem =>
                simp only [hValEv, Except.ok.injEq] at hOk
                exact Or.inl ⟨n, tyVal, valSem, inferTerm_sound hTy, hMultOk,
                  rfl, checkTerm_sound hVal, rfl, hOk.symm⟩
      | cap =>
        simp only at hOk
        by_cases hGuard :
            (stage != .runtime || !allowCap || mult == .zero) = true
        · simp [hGuard] at hOk
        · have hSt : stage = .runtime := by
            cases stage <;> simp [bne, BEq.beq] at hGuard ⊢
          have hCap : allowCap = true := by
            cases allowCap <;> simp at hGuard ⊢
          have hMult : mult ≠ .zero := by
            intro hZ
            subst hZ
            simp [BEq.beq] at hGuard
          simp only [hGuard, Bool.false_eq_true, ↓reduceIte] at hOk
          cases hTyEv : eval fuel prog ctx.env ty with
          | error e => simp [hTyEv] at hOk
          | ok tyVal =>
            simp only [hTyEv] at hOk
            cases hVal : checkTerm fuel prog bound .runtime true
                ctx val tyVal with
            | error e =>
              simp only [hVal] at hOk
              simp at hOk
            | ok _ =>
              simp only [hVal] at hOk
              cases hValEv : eval fuel prog ctx.env val with
              | error e => simp [hValEv] at hOk
              | ok valSem =>
                simp only [hValEv, Except.ok.injEq] at hOk
                exact Or.inr (Or.inl ⟨tyVal, valSem, hSt, hCap, hMult,
                  inferTerm_sound hTy, rfl, checkTerm_sound hVal,
                  rfl, hOk.symm⟩)
      | prop =>
        simp only at hOk
        cases mult with
        | one =>
          have hTrue : (Mult.one != Mult.zero) = true := by decide
          simp [hTrue] at hOk
        | many =>
          have hTrue : (Mult.many != Mult.zero) = true := by decide
          simp [hTrue] at hOk
        | zero =>
          have hFalse : (Mult.zero != Mult.zero) = false := by decide
          simp only [hFalse, Bool.false_eq_true, ↓reduceIte] at hOk
          cases hTyEv : eval fuel prog ctx.env ty with
          | error e => simp [hTyEv] at hOk
          | ok tyVal =>
            simp only [hTyEv] at hOk
            cases hVal : checkTerm fuel prog bound .erased false
                ctx val tyVal with
            | error e =>
              simp only [hVal] at hOk
              simp at hOk
            | ok _ =>
              simp only [hVal] at hOk
              cases hValEv : eval fuel prog ctx.env val with
              | error e => simp [hValEv] at hOk
              | ok valSem =>
                simp only [hValEv, Except.ok.injEq] at hOk
                exact Or.inr (Or.inr ⟨tyVal, valSem, rfl,
                  inferTerm_sound hTy, rfl, checkTerm_sound hVal,
                  rfl, hOk.symm⟩)
      | u64Ty | unitTy | unitLit | boolTy | boolLit _ | neverTy | capRef _
      | pi _ _ _ _ | lam _ | u64Lit _ | sigma _ _ _ _ | pair _ _ _ _
      | liftTy _ _ | lift _ | isTrue _ | trueIntro | neu _ =>
        simp at hOk
  termination_by (termSize ty + termSize val, (2 : Nat))
  decreasing_by
    all_goals
      first
        | exact Prod.Lex.right _ (by omega)
        | exact Prod.Lex.left _ _ (by omega)

  /-- Soundness of bidirectional type checking against `HasType`. -/
  public theorem checkTerm_sound {fuel : Nat} {prog : CProgram}
      {bound : Nat} {stage : CheckStage} {allowCap : Bool}
      {ctx : CheckCtx} {t : Term} {expected : Val}
      (hOk : checkTerm fuel prog bound stage allowCap ctx t expected =
        .ok ()) :
      HasType fuel prog bound stage allowCap ctx t expected := by
    by_cases hLam : ∃ body, t = .lam body
    · obtain ⟨body, hEq⟩ := hLam
      have _hBodySz : termSize body < termSize t := by
        rw [hEq]; dsimp [termSize]; omega
      subst hEq
      unfold checkTerm at hOk
      dsimp only at hOk
      cases expected with
      | pi kind mult domVal codCl =>
        simp only at hOk
        by_cases hGuard :
            (kind == .cap && (stage == .erased || !allowCap)) = true
        · simp only [hGuard, ↓reduceIte] at hOk
          simp at hOk
        · have hCapOk :
              kind = .cap → stage = .runtime ∧ allowCap = true := by
            intro hk
            subst hk
            cases stage <;> cases allowCap <;>
              simp [BEq.beq] at hGuard ⊢
          simp only [hGuard, Bool.false_eq_true, ↓reduceIte,
            Bind.bind, Except.bind] at hOk
          cases hCodTy : applyClosure fuel prog codCl
              (.neu (.var ctx.lvl)) with
          | error e =>
            simp only [hCodTy] at hOk
            simp at hOk
          | ok codTy =>
            simp only [hCodTy] at hOk
            exact .lam hCapOk hCodTy (checkTerm_sound hOk)
      | space _ | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _
      | neverTy | capRef _ | lam _ | u64Lit _ | sigma _ _ _ _
      | pair _ _ _ _ | liftTy _ _ | lift _ | prop | isTrue _ | trueIntro
      | neu _ =>
        simp at hOk
    · by_cases hLet : ∃ m ty val body, t = .letIn m ty val body
      · obtain ⟨mult, ty, val, body, hEq⟩ := hLet
        have _hHdrSz : termSize ty + termSize val < termSize t := by
          rw [hEq]; dsimp [termSize]; omega
        have _hBodySz : termSize body < termSize t := by
          rw [hEq]; dsimp [termSize]; omega
        subst hEq
        unfold checkTerm at hOk
        simp only [Bind.bind, Except.bind] at hOk
        cases hHdr : checkLetHeader fuel prog bound stage allowCap
            ctx mult ty val with
        | error e =>
          simp only [hHdr] at hOk
          simp at hOk
        | ok ctx' =>
          simp only [hHdr] at hOk
          rcases checkLetHeader_sound hHdr with
            ⟨n, tyVal, valSem, hTy, hMult, hTyEv, hVal, hValEv, hEq⟩ |
            ⟨tyVal, valSem, hSt, hCap, hMult, hTy, hTyEv, hVal, hValEv, hEq⟩ |
            ⟨tyVal, valSem, hMult, hTy, hTyEv, hVal, hValEv, hEq⟩
          · subst hEq
            exact .letSpace hTy hMult hTyEv hVal hValEv (checkTerm_sound hOk)
          · subst hSt hCap hEq
            exact .letCap hMult hTy hTyEv hVal hValEv (checkTerm_sound hOk)
          · subst hMult hEq
            exact .letProp hTy hTyEv hVal hValEv (checkTerm_sound hOk)
      · by_cases hPair : ∃ m1 m2 a b, t = .pair m1 m2 a b
        · obtain ⟨m1, m2, a, b, hEq⟩ := hPair
          have _hASz : termSize a < termSize t := by
            rw [hEq]; dsimp [termSize]; omega
          have _hBSz : termSize b < termSize t := by
            rw [hEq]; dsimp [termSize]; omega
          subst hEq
          unfold checkTerm at hOk
          dsimp only at hOk
          cases expected with
          | sigma m1' m2' fstTy sndCl =>
            simp only at hOk
            by_cases hMult : (m1 != m1' || m2 != m2') = true
            · simp [hMult] at hOk
            · have hEq1 : m1 = m1' := by
                cases m1 <;> cases m1' <;> simp [bne, BEq.beq] at hMult ⊢
              have hEq2 : m2 = m2' := by
                cases m2 <;> cases m2' <;> simp [bne, BEq.beq] at hMult ⊢
              subst hEq1 hEq2
              simp only [hMult, Bool.false_eq_true, ↓reduceIte,
                Bind.bind, Except.bind] at hOk
              cases hA : checkTerm fuel prog bound
                  (if m1 == .zero then .erased else stage)
                  (if m1 == .zero then false else allowCap) ctx a fstTy with
              | error e =>
                simp only [hA] at hOk
                simp at hOk
              | ok _ =>
                simp only [hA] at hOk
                cases hAVal : eval fuel prog ctx.env a with
                | error e => simp [hAVal] at hOk
                | ok aVal =>
                  simp only [hAVal] at hOk
                  cases hSndTy : applyClosure fuel prog sndCl aVal with
                  | error e => simp [hSndTy] at hOk
                  | ok sndTy =>
                    simp only [hSndTy] at hOk
                    exact .pair (checkTerm_sound hA) hAVal hSndTy
                      (checkTerm_sound hOk)
          | space _ | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _
          | neverTy | capRef _ | pi _ _ _ _ | lam _ | u64Lit _
          | pair _ _ _ _ | liftTy _ _ | lift _ | prop | isTrue _ | trueIntro
          | neu _ =>
            simp at hOk
        · by_cases hLift : ∃ v, t = .lift v
          · obtain ⟨v, hEq⟩ := hLift
            have _hVSz : termSize v < termSize t := by
              rw [hEq]; dsimp [termSize]; omega
            subst hEq
            unfold checkTerm at hOk
            cases expected with
            | liftTy delta innerTy =>
              simp only at hOk
              exact .lift (checkTerm_sound hOk)
            | space _ | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _
            | neverTy | capRef _ | pi _ _ _ _ | lam _ | u64Lit _
            | sigma _ _ _ _ | pair _ _ _ _ | lift _ | prop | isTrue _
            | trueIntro | neu _ =>
              simp at hOk
          · have hEq := checkTerm_other_eq (fuel := fuel) (prog := prog)
              (bound := bound) (stage := stage) (allowCap := allowCap)
              (ctx := ctx) (t := t) (expected := expected)
              (fun b h => hLam ⟨b, h⟩)
              (fun m ty v b h => hLet ⟨m, ty, v, b, h⟩)
              (fun m1 m2 a b h => hPair ⟨m1, m2, a, b, h⟩)
              (fun v h => hLift ⟨v, h⟩)
            rw [hEq] at hOk
            simp only [Bind.bind, Except.bind] at hOk
            cases hInf : inferTerm fuel prog bound stage allowCap ctx t with
            | error e =>
              simp only [hInf] at hOk
              simp at hOk
            | ok actual =>
              simp only [hInf] at hOk
              cases hConv :
                  conv fuel prog ctx.lvl (.space 0) expected actual with
              | error e =>
                simp only [hConv] at hOk
                simp at hOk
              | ok isEq =>
                simp only [hConv] at hOk
                cases isEq with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hOk
                  simp at hOk
                | true => exact .conv (inferTerm_sound hInf) hConv
  termination_by (termSize t, (1 : Nat))
  decreasing_by
    all_goals
      first
        | exact Prod.Lex.right _ (by omega)
        | ((try dsimp [termSize]); exact Prod.Lex.left _ _ (by omega))
end

/-- Soundness of parameter telescope checking. -/
public theorem checkParams_sound {fuel : Nat} {prog : CProgram}
    {bound : Nat} {kind : PiKind} {ctx ctxOut : CheckCtx}
    {ps : List CParam}
    (hOk : checkParams fuel prog bound kind ctx ps = .ok ctxOut) :
    WellTypedParams fuel prog bound kind ctx ps ctxOut := by
  induction ps generalizing ctx with
  | nil =>
    simp only [checkParams, Except.ok.injEq] at hOk
    subst hOk
    exact .nil ctx
  | cons p ps ih =>
    unfold checkParams at hOk
    simp only [Bind.bind, Except.bind] at hOk
    cases hSort : inferTerm fuel prog bound .erased false ctx p.ty with
    | error e => simp [hSort] at hOk
    | ok sort =>
      simp only [hSort] at hOk
      cases sort with
      | space n =>
        simp only at hOk
        by_cases hGuard : (p.mult != .zero && n != 0) = true
        · simp [hGuard] at hOk
        · have hMult : p.mult ≠ .zero → n = 0 := by
            intro hm
            by_cases hn : n = 0
            · exact hn
            · exfalso
              apply hGuard
              cases hM : p.mult with
              | zero => exact absurd hM hm
              | one | many => simp [bne, BEq.beq, hn]
          simp only [hGuard, Bool.false_eq_true, ↓reduceIte] at hOk
          cases hEv : eval fuel prog ctx.env p.ty with
          | error e => simp [hEv] at hOk
          | ok tyVal =>
            simp only [hEv] at hOk
            exact .consSpace (inferTerm_sound hSort) hMult hEv (ih hOk)
      | cap =>
        simp only at hOk
        by_cases hGuard : (kind != .cap || p.mult == .zero) = true
        · simp [hGuard] at hOk
        · have hKind : kind = .cap := by
            cases kind with
            | pure => simp [bne, BEq.beq] at hGuard
            | cap => rfl
          have hMult : p.mult ≠ .zero := by
            intro hz
            simp [hz] at hGuard
          simp only [hGuard, Bool.false_eq_true, ↓reduceIte] at hOk
          cases hEv : eval fuel prog ctx.env p.ty with
          | error e => simp [hEv] at hOk
          | ok tyVal =>
            simp only [hEv] at hOk
            exact .consCap hKind hMult (inferTerm_sound hSort) hEv (ih hOk)
      | prop =>
        simp only at hOk
        cases hM : p.mult with
        | one =>
          have hTrue : (Mult.one != Mult.zero) = true := by decide
          simp [hM, hTrue] at hOk
        | many =>
          have hTrue : (Mult.many != Mult.zero) = true := by decide
          simp [hM, hTrue] at hOk
        | zero =>
          have hFalse : (Mult.zero != Mult.zero) = false := by decide
          simp only [hM, hFalse, Bool.false_eq_true, ↓reduceIte] at hOk
          cases hEv : eval fuel prog ctx.env p.ty with
          | error e => simp [hEv] at hOk
          | ok tyVal =>
            simp only [hEv] at hOk
            exact .consProp hM (inferTerm_sound hSort) hEv (ih hOk)
      | u64Ty | unitTy | unitLit | boolTy | boolLit _ | neverTy | capRef _
      | pi _ _ _ _ | lam _ | u64Lit _ | sigma _ _ _ _ | pair _ _ _ _
      | liftTy _ _ | lift _ | isTrue _ | trueIntro | neu _ =>
        simp at hOk

/-- Soundness of top-level definition checking. -/
public theorem checkDef_sound {fuel : Nat} {prog : CProgram}
    {fid : Nat} {d : CDef}
    (hOk : checkDef fuel prog fid d = .ok ()) :
    WellTypedDef fuel prog fid d := by
  unfold checkDef at hOk
  simp only [Bind.bind, Except.bind] at hOk
  by_cases hUnfCap : (d.unfold && d.piKind == .cap) = true
  · simp [hUnfCap] at hOk
  · have hUnfPure : d.unfold = true → d.piKind = .pure := by
      intro hUnf
      cases hk : d.piKind with
      | pure => rfl
      | cap => simp [hUnf, hk, BEq.beq] at hUnfCap
    simp only [hUnfCap, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hParams : checkParams fuel prog fid d.piKind
        CheckCtx.empty d.params with
    | error e => simp [hParams] at hOk
    | ok ctx =>
      simp only [hParams] at hOk
      cases hRetSort : inferTerm fuel prog fid .erased false ctx d.retTy with
      | error e => simp [hRetSort] at hOk
      | ok retSort =>
        simp only [hRetSort] at hOk
        cases retSort with
        | space n =>
          cases n with
          | zero =>
            simp only at hOk
            cases hRetEv : eval fuel prog ctx.env d.retTy with
            | error e => simp [hRetEv] at hOk
            | ok retVal =>
              simp only [hRetEv] at hOk
              by_cases hMain : fid = prog.mainId
              · have hBeq : (fid == prog.mainId) = true :=
                  beq_iff_eq.mpr hMain
                simp only [hBeq, ↓reduceIte] at hOk
                cases hConv : conv fuel prog ctx.lvl (.space 0)
                    retVal .u64Ty with
                | error e => simp [hConv] at hOk
                | ok isU64 =>
                  simp only [hConv] at hOk
                  cases isU64 with
                  | false => simp at hOk
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true,
                      ↓reduceIte] at hOk
                    exact
                      { unfold_pure := hUnfPure
                        body_typed := ⟨ctx, retVal, checkParams_sound hParams,
                          inferTerm_sound hRetSort, hRetEv, fun _ => hConv,
                          checkTerm_sound hOk⟩ }
              · have hBne : (fid == prog.mainId) = false :=
                  beq_false_of_ne hMain
                simp only [hBne, Bool.false_eq_true, ↓reduceIte] at hOk
                exact
                  { unfold_pure := hUnfPure
                    body_typed := ⟨ctx, retVal, checkParams_sound hParams,
                      inferTerm_sound hRetSort, hRetEv,
                      fun hEq => absurd hEq hMain, checkTerm_sound hOk⟩ }
          | succ _ => simp at hOk
        | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _ | neverTy
        | capRef _ | pi _ _ _ _ | lam _ | u64Lit _ | sigma _ _ _ _
        | pair _ _ _ _ | liftTy _ _ | lift _ | prop | isTrue _ | trueIntro
        | neu _ =>
          simp at hOk

private theorem checkDefsAux_sound {fuel : Nat} {prog : CProgram} :
    ∀ (n idx : Nat),
      prog.defs.size - idx = n →
      checkDefsAux fuel prog idx = .ok () →
      ∀ (fid : Nat), idx ≤ fid → (hHi : fid < prog.defs.size) →
        WellTypedDef fuel prog fid prog.defs[fid] := by
  intro n
  induction n with
  | zero =>
    intro idx hN _ fid hLo hHi
    omega
  | succ n ih =>
    intro idx hN hOk fid hLo hHi
    have hLt : idx < prog.defs.size := by omega
    unfold checkDefsAux at hOk
    simp only [hLt, ↓reduceDIte, Bind.bind, Except.bind] at hOk
    cases hDef : checkDef fuel prog idx prog.defs[idx] with
    | error e => simp [hDef] at hOk
    | ok _ =>
      simp only [hDef] at hOk
      by_cases hEq : fid = idx
      · subst hEq
        exact checkDef_sound hDef
      · exact ih (idx + 1) (by omega) hOk fid (by omega) hHi

/-- Soundness of whole-program checking against `WellTypedProgram`. -/
public theorem checkProgram_sound {fuel : Nat} {prog : CProgram}
    (hOk : checkProgram fuel prog = .ok ()) :
    WellTypedProgram fuel prog := by
  unfold checkProgram at hOk
  cases hMain : prog.defs[prog.mainId]? with
  | none => simp [hMain] at hOk
  | some mainDef =>
    simp only [hMain, Bind.bind, Except.bind] at hOk
    have hMainLt : prog.mainId < prog.defs.size := by
      cases hLt : decide (prog.mainId < prog.defs.size) with
      | true => exact of_decide_eq_true hLt
      | false =>
        have hGe : prog.defs.size ≤ prog.mainId :=
          Nat.le_of_not_lt (of_decide_eq_false hLt)
        simp [Array.getElem?_eq_none hGe] at hMain
    have hMainEq : prog.defs[prog.mainId] = mainDef := by
      have hSome : some prog.defs[prog.mainId] = some mainDef := by
        rw [← Array.getElem?_eq_getElem hMainLt, hMain]
      exact Option.some.inj hSome
    cases hMask : buildParamMask prog.caps mainDef.params with
    | error e => simp [hMask] at hOk
    | ok mainMask =>
      simp only [hMask] at hOk
      by_cases hAny : mainMask.any _root_.id = true
      · simp [hAny] at hOk
      · have hAnyFalse : mainMask.any _root_.id = false := by
          cases h : mainMask.any _root_.id with
          | true => exact absurd h hAny
          | false => rfl
        simp only [hAnyFalse, Bool.false_eq_true, ↓reduceIte] at hOk
        by_cases hZero :
            mainDef.params.any (fun p => p.mult == .zero) = true
        · simp [hZero] at hOk
        · have hZeroFalse :
              mainDef.params.any (fun p => p.mult == .zero) = false := by
            cases h : mainDef.params.any (fun p => p.mult == .zero) with
            | true => exact absurd h hZero
            | false => rfl
          simp only [hZeroFalse, Bool.false_eq_true, ↓reduceIte] at hOk
          cases hDefs : checkDefsAux fuel prog 0 with
          | error e => simp [hDefs] at hOk
          | ok _ =>
            refine
              { main_lt := hMainLt
                main_mask := ⟨mainMask, hMainEq ▸ hMask, hAnyFalse⟩
                main_no_zero := hMainEq ▸ hZeroFalse
                defs_wt := fun fid hFid =>
                  checkDefsAux_sound prog.defs.size 0 rfl hDefs fid
                    (Nat.zero_le _) hFid }

private theorem hasType_pure_aux {fuel : Nat} {prog : CProgram} {bound : Nat}
    {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
    {t : Term} {ty : Val}
    (h : HasType fuel prog bound stage allowCap ctx t ty)
    (hPure : allowCap = false) : CoreNoCapTerm t := by
  induction h with
  | space lvl => exact .space lvl
  | u64Ty => exact .u64Ty
  | unitTy => exact .unitTy
  | unitLit => exact .unitLit
  | unitRec _ _ _ _ _ _ _ ihMotive ihScrut ihBody =>
    exact .unitRec (ihMotive rfl) (ihScrut hPure) (ihBody hPure)
  | boolTy => exact .boolTy
  | boolLit b => exact .boolLit b
  | boolRec _ _ _ _ _ _ _ _ _ ihMotive ihScrut ihThen ihElse =>
    exact .boolRec (ihMotive rfl) (ihScrut hPure) (ihThen hPure)
      (ihElse hPure)
  | neverTy => exact .neverTy
  | neverRec _ _ _ _ _ ihMotive ihScrut =>
    exact .neverRec (ihMotive rfl) (ihScrut hPure)
  | trapAbort => cases hPure
  | annSpace _ _ _ _ ihTy ihTerm => exact .ann (ihTerm hPure) (ihTy rfl)
  | annCap => cases hPure
  | annProp _ _ _ ihTy ihTerm => exact .ann (ihTerm rfl) (ihTy rfl)
  | @capRef _ _ capId _ => exact .capRef capId
  | piPure _ _ _ ihDom ihCod => exact .pi (ihDom rfl) (ihCod rfl)
  | piPureProp _ _ _ ihDom ihCod => exact .pi (ihDom rfl) (ihCod rfl)
  | piCapSpace _ _ _ _ ihDom ihCod => exact .pi (ihDom rfl) (ihCod rfl)
  | piCapCap _ _ _ _ _ ihDom ihCod => exact .pi (ihDom rfl) (ihCod rfl)
  | piPropSpace _ _ _ ihDom ihCod => exact .pi (ihDom rfl) (ihCod rfl)
  | piPropProp _ _ _ ihDom ihCod => exact .pi (ihDom rfl) (ihCod rfl)
  | piPropCap _ _ _ _ ihDom ihCod => exact .pi (ihDom rfl) (ihCod rfl)
  | lam _ _ _ ihBody =>
    refine .lam (ihBody ?_)
    split <;> simp [hPure]
  | app _ _ _ _ _ ihFn ihArg =>
    refine .app (ihFn hPure) (ihArg ?_)
    split <;> simp [hPure]
  | @var _ _ _ ix _ _ _ _ => exact .var ix
  | @defRef _ _ _ id _ _ _ _ _ _ => exact .defRef id
  | letSpace _ _ _ _ _ _ ihTy ihVal ihBody =>
    refine .letIn (ihTy rfl) (ihVal ?_) (ihBody hPure)
    split <;> simp [hPure]
  | letCap => cases hPure
  | letProp _ _ _ _ _ ihTy ihVal ihBody =>
    exact .letIn (ihTy rfl) (ihVal rfl) (ihBody hPure)
  | u64Lit v => exact .u64Lit v
  | primWrapping _ _ ihL ihR =>
    exact .primBinNone .wrappingAdd (ihL hPure) (ihR hPure)
  | primCmp hOp _ _ ihL ihR =>
    cases hOp with
    | eq => exact .primBinNone .eq (ihL hPure) (ihR hPure)
    | ne => exact .primBinNone .ne (ihL hPure) (ihR hPure)
    | lt => exact .primBinNone .lt (ihL hPure) (ihR hPure)
    | le => exact .primBinNone .le (ihL hPure) (ihR hPure)
  | primCheckedAdd => cases hPure
  | primCheckedDiv => cases hPure
  | sigma _ _ _ ihA ihB => exact .sigma (ihA rfl) (ihB rfl)
  | sigmaProp _ _ _ ihA ihB => exact .sigma (ihA rfl) (ihB rfl)
  | pair _ _ _ _ ihA ihB =>
    refine .pair (ihA ?_) (ihB ?_) <;> (split <;> simp [hPure])
  | fst _ _ ihP => exact .fst (ihP hPure)
  | snd _ _ _ _ _ ihP => exact .snd (ihP hPure)
  | liftTy _ ihTy => exact .liftTy _ (ihTy rfl)
  | lift _ ihV => exact .lift (ihV hPure)
  | lower _ ihV => exact .lower (ihV hPure)
  | prop => exact .prop
  | isTrue _ ihC => exact .isTrue (ihC rfl)
  | trueIntro => exact .trueIntro
  | divUnchecked _ _ _ _ ihL ihR ihP =>
    exact .divUnchecked (ihL hPure) (ihR hPure) (ihP rfl)
  | conv _ _ ih => exact ih hPure

/-- Terms typed without capability permission avoid capability ops. -/
public theorem hasType_pure_is_coreNoCapTerm {fuel : Nat} {prog : CProgram}
    {bound : Nat} {stage : CheckStage} {ctx : CheckCtx}
    {t : Term} {ty : Val}
    (h : HasType fuel prog bound stage false ctx t ty) :
    CoreNoCapTerm t :=
  hasType_pure_aux h rfl

/-- Unfoldable well-typed definitions are pure and avoid capability ops. -/
public theorem wellTyped_unfold_def_pure {fuel : Nat} {prog : CProgram}
    {fid : Nat} {d : CDef}
    (hDef : WellTypedDef fuel prog fid d)
    (hUnf : d.unfold = true) :
    d.piKind = .pure ∧ CoreNoCapTerm d.body := by
  have hPureKind : d.piKind = .pure := hDef.unfold_pure hUnf
  rcases hDef.body_typed with ⟨_, _, _, _, _, _, hBody⟩
  rw [hPureKind] at hBody
  have hFalse : (PiKind.pure == PiKind.cap) = false := by decide
  rw [hFalse] at hBody
  exact ⟨hPureKind, hasType_pure_is_coreNoCapTerm hBody⟩

/-- Well-typed programs whose definitions are all `.pure` and contain no
    `.divUnchecked` satisfy `CorePure`. -/
public theorem wellTyped_pure_program_corePure {fuel : Nat} {prog : CProgram}
    (hWT : WellTypedProgram fuel prog)
    (hPure : ∀ (fid : Nat) (h : fid < prog.defs.size),
      (prog.defs[fid]).piKind = .pure)
    (hNoDiv : ∀ (fid : Nat) (h : fid < prog.defs.size),
      noDivUnchecked (prog.defs[fid]).body = true) :
    CorePure prog := by
  refine ⟨fun fid hFid => ?_⟩
  have hDef := hWT.defs_wt fid hFid
  rcases hDef.body_typed with ⟨_, _, _, _, _, _, hBody⟩
  rw [hPure fid hFid] at hBody
  have hFalse : (PiKind.pure == PiKind.cap) = false := by decide
  rw [hFalse] at hBody
  exact coreNoCapTerm_noDivUnchecked_is_corePureTerm
    (hasType_pure_is_coreNoCapTerm hBody) (hNoDiv fid hFid)

/-- End-to-end trap freedom for checked pure Core TT programs without
    `.divUnchecked`. -/
public theorem checkProgram_pure_trap_freedom {fuel : Nat} {prog : CProgram}
    {rProg : Fun.Runtime.RProgram}
    (hCheck : checkProgram fuel prog = .ok ())
    (hPure : ∀ (fid : Nat) (h : fid < prog.defs.size),
      (prog.defs[fid]).piKind = .pure)
    (hNoDiv : ∀ (fid : Nat) (h : fid < prog.defs.size),
      noDivUnchecked (prog.defs[fid]).body = true)
    (hErase : eraseProgram prog = .ok rProg) :
    ∃ v : Fun.Runtime.Value, Fun.Runtime.eval rProg = .ok v :=
  (eraseProgram_pure_trap_freedom
    (wellTyped_pure_program_corePure (checkProgram_sound hCheck) hPure hNoDiv)
    hErase).1

/-- Fuel monotonicity for declarative Core TT typing. -/
public theorem hasType_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {bound : Nat} {stage : CheckStage} {allowCap : Bool}
    {ctx : CheckCtx} {t : Term} {ty : Val}
    (hle : f1 ≤ f2)
    (h : HasType f1 prog bound stage allowCap ctx t ty) :
    HasType f2 prog bound stage allowCap ctx t ty := by
  induction h with
  | space lvl => exact .space lvl
  | u64Ty => exact .u64Ty
  | unitTy => exact .unitTy
  | unitLit => exact .unitLit
  | unitRec _ hN _ hBodyEv _ hScrutEv hResEv ihMotive ihScrut ihBody =>
    exact .unitRec ihMotive hN ihScrut (eval_fuel_mono hle hBodyEv) ihBody
      (eval_fuel_mono hle hScrutEv) (eval_fuel_mono hle hResEv)
  | boolTy => exact .boolTy
  | boolLit b => exact .boolLit b
  | boolRec _ hN _ hScrutEv hThenEv _ hElseEv _ hResEv ihMotive ihScrut
      ihThen ihElse =>
    exact .boolRec ihMotive hN ihScrut (eval_fuel_mono hle hScrutEv)
      (eval_fuel_mono hle hThenEv) ihThen (eval_fuel_mono hle hElseEv) ihElse
      (eval_fuel_mono hle hResEv)
  | neverTy => exact .neverTy
  | neverRec _ hN _ hScrutEv hResEv ihMotive ihScrut =>
    exact .neverRec ihMotive hN ihScrut (eval_fuel_mono hle hScrutEv)
      (eval_fuel_mono hle hResEv)
  | trapAbort reason hCaps _ ihCap => exact .trapAbort reason hCaps ihCap
  | annSpace _ hN hTyEv _ ihTy ihTerm =>
    exact .annSpace ihTy hN (eval_fuel_mono hle hTyEv) ihTerm
  | annCap _ hTyEv _ ihTy ihTerm =>
    exact .annCap ihTy (eval_fuel_mono hle hTyEv) ihTerm
  | annProp _ hTyEv _ ihTy ihTerm =>
    exact .annProp ihTy (eval_fuel_mono hle hTyEv) ihTerm
  | capRef hCap => exact .capRef hCap
  | piPure _ hEv _ ihDom ihCod =>
    exact .piPure ihDom (eval_fuel_mono hle hEv) ihCod
  | piPureProp _ hEv _ ihDom ihCod =>
    exact .piPureProp ihDom (eval_fuel_mono hle hEv) ihCod
  | piCapSpace _ hEv _ hCodSort ihDom ihCod =>
    exact .piCapSpace ihDom (eval_fuel_mono hle hEv) ihCod hCodSort
  | piCapCap hMult _ hEv _ hCodSort ihDom ihCod =>
    exact .piCapCap hMult ihDom (eval_fuel_mono hle hEv) ihCod hCodSort
  | piPropSpace _ hEv _ ihDom ihCod =>
    exact .piPropSpace ihDom (eval_fuel_mono hle hEv) ihCod
  | piPropProp _ hEv _ ihDom ihCod =>
    exact .piPropProp ihDom (eval_fuel_mono hle hEv) ihCod
  | piPropCap _ hEv _ hCodSort ihDom ihCod =>
    exact .piPropCap ihDom (eval_fuel_mono hle hEv) ihCod hCodSort
  | lam hCap hCl _ ihBody =>
    exact .lam hCap (applyClosure_fuel_mono hle hCl) ihBody
  | app _ hCap _ hEv hCl ihFn ihArg =>
    exact .app ihFn hCap ihArg (eval_fuel_mono hle hEv)
      (applyClosure_fuel_mono hle hCl)
  | var hEntry hMult hCap => exact .var hEntry hMult hCap
  | defRef hLt hDef hCap hEv =>
    exact .defRef hLt hDef hCap (eval_fuel_mono hle hEv)
  | letSpace _ hMult hTyEv _ hValEv _ ihTy ihVal ihBody =>
    exact .letSpace ihTy hMult (eval_fuel_mono hle hTyEv) ihVal
      (eval_fuel_mono hle hValEv) ihBody
  | letCap hMult _ hTyEv _ hValEv _ ihTy ihVal ihBody =>
    exact .letCap hMult ihTy (eval_fuel_mono hle hTyEv) ihVal
      (eval_fuel_mono hle hValEv) ihBody
  | letProp _ hTyEv _ hValEv _ ihTy ihVal ihBody =>
    exact .letProp ihTy (eval_fuel_mono hle hTyEv) ihVal
      (eval_fuel_mono hle hValEv) ihBody
  | u64Lit v => exact .u64Lit v
  | primWrapping _ _ ihL ihR => exact .primWrapping ihL ihR
  | primCmp hOp _ _ ihL ihR => exact .primCmp hOp ihL ihR
  | primCheckedAdd hCaps _ _ _ ihL ihR ihC =>
    exact .primCheckedAdd hCaps ihL ihR ihC
  | primCheckedDiv hCaps _ _ _ ihL ihR ihC =>
    exact .primCheckedDiv hCaps ihL ihR ihC
  | sigma _ hEv _ ihA ihB =>
    exact .sigma ihA (eval_fuel_mono hle hEv) ihB
  | sigmaProp _ hEv _ ihA ihB =>
    exact .sigmaProp ihA (eval_fuel_mono hle hEv) ihB
  | pair _ hEv hCl _ ihA ihB =>
    exact .pair ihA (eval_fuel_mono hle hEv) (applyClosure_fuel_mono hle hCl)
      ihB
  | fst _ hM ihP => exact .fst ihP hM
  | snd _ hM hPEv hFst hCl ihP =>
    exact .snd ihP hM (eval_fuel_mono hle hPEv) hFst
      (applyClosure_fuel_mono hle hCl)
  | liftTy _ ihTy => exact .liftTy ihTy
  | lift _ ihV => exact .lift ihV
  | lower _ ihV => exact .lower ihV
  | prop => exact .prop
  | isTrue _ ihC => exact .isTrue ihC
  | trueIntro => exact .trueIntro
  | divUnchecked _ _ hREv _ ihL ihR ihP =>
    exact .divUnchecked ihL ihR (eval_fuel_mono hle hREv) ihP
  | conv _ hConv ih => exact .conv ih (conv_fuel_mono hle hConv)

/-- Fuel monotonicity for parameter telescope typing. -/
public theorem wellTypedParams_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {bound : Nat} {kind : PiKind} {ctx ctxOut : CheckCtx}
    {ps : List CParam}
    (hle : f1 ≤ f2)
    (h : WellTypedParams f1 prog bound kind ctx ps ctxOut) :
    WellTypedParams f2 prog bound kind ctx ps ctxOut := by
  induction h with
  | nil ctx => exact .nil ctx
  | consSpace hTy hMult hEv _ ih =>
    exact .consSpace (hasType_fuel_mono hle hTy) hMult
      (eval_fuel_mono hle hEv) ih
  | consCap hKind hMult hTy hEv _ ih =>
    exact .consCap hKind hMult (hasType_fuel_mono hle hTy)
      (eval_fuel_mono hle hEv) ih
  | consProp hMult hTy hEv _ ih =>
    exact .consProp hMult (hasType_fuel_mono hle hTy)
      (eval_fuel_mono hle hEv) ih

/-- Fuel monotonicity for top-level definition typing. -/
public theorem wellTypedDef_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {fid : Nat} {d : CDef}
    (hle : f1 ≤ f2)
    (h : WellTypedDef f1 prog fid d) :
    WellTypedDef f2 prog fid d := by
  rcases h.body_typed with
    ⟨ctx, retVal, hParams, hRet, hRetEv, hMainRet, hBody⟩
  exact
    { unfold_pure := h.unfold_pure
      body_typed := ⟨ctx, retVal, wellTypedParams_fuel_mono hle hParams,
        hasType_fuel_mono hle hRet, eval_fuel_mono hle hRetEv,
        fun hEq => conv_fuel_mono hle (hMainRet hEq),
        hasType_fuel_mono hle hBody⟩ }

/-- Fuel monotonicity for whole-program typing. -/
public theorem wellTypedProgram_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    (hle : f1 ≤ f2)
    (h : WellTypedProgram f1 prog) :
    WellTypedProgram f2 prog :=
  { main_lt := h.main_lt
    main_mask := h.main_mask
    main_no_zero := h.main_no_zero
    defs_wt := fun fid hFid =>
      wellTypedDef_fuel_mono hle (h.defs_wt fid hFid) }

end Proof.Core
