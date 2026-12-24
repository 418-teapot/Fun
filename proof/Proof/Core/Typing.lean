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
    conv fuel prog ctx.tyEnv (.space 0) expected actual = .ok true →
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
      conv fuel prog ctx.tyEnv (.space 0) retVal .u64Ty = .ok true) ∧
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

private theorem except_bind_ok {α β ε : Type} {x : Except ε α}
    {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem except_bind_unit_ok {β ε : Type} {x : Except ε Unit}
    {f : Unit → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) :
    x = .ok () ∧ f () = .ok b := by
  cases x with
  | error e => cases h
  | ok u => cases u; exact ⟨rfl, h⟩

private theorem ite_err_ok {α ε : Type} {c : Bool} {err : ε}
    {rest : Except ε α} {a : α}
    (h : (if c = true then .error err else rest) = .ok a) :
    c = false ∧ rest = .ok a := by
  cases c <;> simp at h
  exact ⟨rfl, h⟩

private theorem dite_err_ok {α ε : Type} {P : Prop} [Decidable P]
    {err : ε} {rest : Except ε α} {a : α}
    (h : (if P then .error err else rest) = .ok a) :
    ¬P ∧ rest = .ok a := by
  by_cases hP : P <;> simp [hP] at h ⊢
  exact h

private theorem dite_ok_err {α ε : Type} {P : Prop} [Decidable P]
    {err : ε} {rest : Except ε α} {a : α}
    (h : (if P then rest else .error err) = .ok a) :
    P ∧ rest = .ok a := by
  by_cases hP : P <;> simp [hP] at h ⊢
  exact h

private theorem guard_stage_erased {stage : CheckStage}
    (h : (stage != .erased) = false) : stage = .erased := by
  cases stage <;> simp [bne, BEq.beq] at h ⊢

private theorem guard_runtime_zero {stage : CheckStage} {n : Nat}
    (h : (stage == .runtime && n != 0) = false) :
    stage = .runtime → n = 0 := by
  intro hSt; subst hSt; cases n <;> simp [bne, BEq.beq] at h ⊢

private theorem guard_runtime_cap {stage : CheckStage} {allowCap : Bool}
    (h : (stage != .runtime || !allowCap) = false) :
    stage = .runtime ∧ allowCap = true := by
  cases stage <;> cases allowCap <;> simp [bne, BEq.beq] at h ⊢

private theorem guard_cap_use {k : PiKind} {stage : CheckStage}
    {allowCap : Bool}
    (h : (k == .cap && (stage == .erased || !allowCap)) = false) :
    k = .cap → stage = .runtime ∧ allowCap = true := by
  intro hk; subst hk; cases stage <;> cases allowCap <;> simp [BEq.beq] at h ⊢

private theorem guard_cap_app {k : PiKind} {stage : CheckStage}
    {allowCap : Bool}
    (h : (k == .cap && (stage != .runtime || !allowCap)) = false) :
    k = .cap → stage = .runtime ∧ allowCap = true := by
  intro hk; subst hk
  cases stage <;> cases allowCap <;> simp [bne, BEq.beq] at h ⊢

private theorem guard_cap_flag {flag : Bool} {stage : CheckStage}
    {allowCap : Bool}
    (h : (flag && (stage == .erased || !allowCap)) = false) :
    flag = true → stage = .runtime ∧ allowCap = true := by
  intro hf; subst hf; cases stage <;> cases allowCap <;> simp at h ⊢

private theorem guard_mult_nonzero_rt {stage : CheckStage} {m : Mult}
    (h : (stage == .runtime && m == .zero) = false) :
    stage = .runtime → m ≠ .zero := by
  intro hSt hZ; subst hSt hZ; simp at h

private theorem guard_mult_nonzero_let {stage : CheckStage} {m : Mult} {n : Nat}
    (h : (stage == .runtime && m != .zero && n != 0) = false) :
    stage = .runtime → m ≠ .zero → n = 0 := by
  intro hSt hMz; subst hSt
  cases m with
  | zero => exact absurd rfl hMz
  | one | many => cases n <;> simp [bne, BEq.beq] at h ⊢

private theorem guard_runtime_cap_let {stage : CheckStage} {allowCap : Bool}
    {m : Mult}
    (h : (stage != .runtime || !allowCap || m == .zero) = false) :
    stage = .runtime ∧ allowCap = true ∧ m ≠ .zero := by
  cases stage <;> cases allowCap <;> cases m <;> simp [bne, BEq.beq] at h ⊢

private theorem guard_cap_param {k : PiKind} {m : Mult}
    (h : (k != .cap || m == .zero) = false) :
    k = .cap ∧ m ≠ .zero := by
  cases k <;> cases m <;> simp [bne, BEq.beq] at h ⊢

private theorem guard_mult_eq {m1 m2 : Mult}
    (h : (m1 != m2) = false) : m1 = m2 := by
  cases m1 <;> cases m2 <;> simp [bne, BEq.beq] at h ⊢

private theorem guard_mult_pair_eq {m1 m1' m2 m2' : Mult}
    (h : (m1 != m1' || m2 != m2') = false) : m1 = m1' ∧ m2 = m2' :=
  let ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
  ⟨guard_mult_eq h1, guard_mult_eq h2⟩

private theorem infer_erased_guard {α : Type} {stage : CheckStage}
    {err : CoreError} {rest : Except CoreError α} {a : α}
    (h : (if (stage != .erased) = true then .error err else rest) = .ok a) :
    stage = .erased ∧ rest = .ok a :=
  let ⟨hSt, hRest⟩ := ite_err_ok h
  ⟨guard_stage_erased hSt, hRest⟩

local macro "erased_only" h:ident : tactic => do
  let hp ← `(Lean.Parser.Tactic.rcasesPatLo| $h:ident)
  `(tactic| (
    have htmp := $h
    unfold inferTerm at htmp
    clear $h
    obtain ⟨hEr, $hp⟩ := infer_erased_guard htmp
    subst hEr))

local macro "finish_ok" h:ident t:term : tactic =>
  `(tactic| (have hEq := Except.ok.inj $h; subst hEq; exact $t))

local macro "unpack_bind" h:ident "=>" v:ident "," hv:ident : tactic => do
  let vp ← `(Lean.Parser.Tactic.rcasesPatLo| $v:ident)
  let hvp ← `(Lean.Parser.Tactic.rcasesPatLo| $hv:ident)
  let hp ← `(Lean.Parser.Tactic.rcasesPatLo| $h:ident)
  `(tactic| (
    have htmp := except_bind_ok $h
    clear $h
    obtain ⟨$vp, $hvp, $hp⟩ := htmp))

local macro "unpack_unit" h:ident "=>" hv:ident : tactic => do
  let hvp ← `(Lean.Parser.Tactic.rcasesPatLo| $hv:ident)
  let hp ← `(Lean.Parser.Tactic.rcasesPatLo| $h:ident)
  `(tactic| (
    have htmp := except_bind_unit_ok $h
    clear $h
    obtain ⟨$hvp, $hp⟩ := htmp))

local macro "unpack_guard" h:ident "=>" hg:ident : tactic => do
  let hgp ← `(Lean.Parser.Tactic.rcasesPatLo| $hg:ident)
  let hp ← `(Lean.Parser.Tactic.rcasesPatLo| $h:ident)
  `(tactic| (
    have htmp := ite_err_ok $h
    clear $h
    obtain ⟨$hgp, $hp⟩ := htmp))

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
        let ok <- conv fuel prog ctx.tyEnv (.space 0) expected actual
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
    | .space lvl => subst hTerm; erased_only hOk; finish_ok hOk (.space lvl)
    | .cap => subst hTerm; simp [inferTerm] at hOk
    | .u64Ty => subst hTerm; erased_only hOk; finish_ok hOk .u64Ty
    | .unitTy => subst hTerm; erased_only hOk; finish_ok hOk .unitTy
    | .unitLit =>
      subst hTerm; simp only [inferTerm] at hOk; finish_ok hOk .unitLit
    | .unitRec motive scrut body =>
      subst hTerm
      unfold inferTerm at hOk
      unpack_bind hOk => mSort, hM
      cases mSort <;> first
        | (simp at hOk; done)
        | (
          rename_i n
          unpack_guard hOk => hGuard
          unpack_unit hOk => hScrut
          unpack_bind hOk => bodyTy, hBodyTy
          unpack_unit hOk => hBody
          unpack_bind hOk => scrutVal, hScrutVal
          exact .unitRec (inferTerm_sound hM) (guard_runtime_zero hGuard)
            (checkTerm_sound hScrut) hBodyTy (checkTerm_sound hBody)
            hScrutVal hOk)
    | .boolTy => subst hTerm; erased_only hOk; finish_ok hOk .boolTy
    | .boolLit b =>
      subst hTerm; simp only [inferTerm] at hOk; finish_ok hOk (.boolLit b)
    | .boolRec motive scrut thenBranch elseBranch =>
      subst hTerm
      unfold inferTerm at hOk
      unpack_bind hOk => mSort, hM
      cases mSort <;> first
        | (simp at hOk; done)
        | (
          rename_i n
          unpack_guard hOk => hGuard
          unpack_unit hOk => hScrut
          unpack_bind hOk => scrutVal, hScrutVal
          unpack_bind hOk => thenTy, hThenTy
          unpack_unit hOk => hThen
          unpack_bind hOk => elseTy, hElseTy
          unpack_unit hOk => hElse
          exact .boolRec (inferTerm_sound hM) (guard_runtime_zero hGuard)
            (checkTerm_sound hScrut) hScrutVal hThenTy
            (checkTerm_sound hThen) hElseTy (checkTerm_sound hElse) hOk)
    | .neverTy => subst hTerm; erased_only hOk; finish_ok hOk .neverTy
    | .neverRec motive scrut =>
      subst hTerm
      unfold inferTerm at hOk
      unpack_bind hOk => mSort, hM
      cases mSort <;> first
        | (simp at hOk; done)
        | (
          rename_i n
          unpack_guard hOk => hGuard
          unpack_unit hOk => hScrut
          unpack_bind hOk => scrutVal, hScrutVal
          exact .neverRec (inferTerm_sound hM) (guard_runtime_zero hGuard)
            (checkTerm_sound hScrut) hScrutVal hOk)
    | .trapAbort reason capArg =>
      subst hTerm
      unfold inferTerm at hOk
      unpack_guard hOk => hGuard
      obtain ⟨hSt, hCap⟩ := guard_runtime_cap hGuard; subst hSt hCap
      unpack_guard hOk => hCaps
      have hCaps' : 0 < prog.caps.size := by simpa using hCaps
      unpack_unit hOk => hC
      finish_ok hOk (.trapAbort reason hCaps' (checkTerm_sound hC))
    | .ann term ty =>
      subst hTerm
      unfold inferTerm at hOk
      unpack_bind hOk => tySort, hTySort
      cases tySort <;> first
        | (simp at hOk; done)
        | (
          rename_i n
          unpack_guard hOk => hGuard
          unpack_bind hOk => tyVal, hTyEv
          unpack_unit hOk => hTermChk
          finish_ok hOk (.annSpace (inferTerm_sound hTySort)
            (guard_runtime_zero hGuard) hTyEv (checkTerm_sound hTermChk)))
        | (
          unpack_guard hOk => hGuard
          obtain ⟨hSt, hCap⟩ := guard_runtime_cap hGuard; subst hSt hCap
          unpack_bind hOk => tyVal, hTyEv
          unpack_unit hOk => hTermChk
          finish_ok hOk (.annCap (inferTerm_sound hTySort) hTyEv
            (checkTerm_sound hTermChk)))
        | (
          unpack_guard hOk => hSt
          have hEr := guard_stage_erased hSt; subst hEr
          unpack_bind hOk => tyVal, hTyEv
          unpack_unit hOk => hTermChk
          finish_ok hOk (.annProp (inferTerm_sound hTySort) hTyEv
            (checkTerm_sound hTermChk)))
    | .capRef capId =>
      subst hTerm; erased_only hOk
      obtain ⟨hCap, hOk⟩ := dite_ok_err hOk
      finish_ok hOk (.capRef hCap)
    | .pi kind mult dom cod =>
      subst hTerm; erased_only hOk
      unpack_bind hOk => domSort, hDom
      cases domSort <;> first
        | (simp at hOk; done)
        | (
          rename_i n
          unpack_bind hOk => domVal, hDomVal
          unpack_bind hOk => codSort, hCod
          cases kind <;> cases codSort <;> first
            | (simp at hOk; done)
            | finish_ok hOk (.piPure (inferTerm_sound hDom) hDomVal
                (inferTerm_sound hCod))
            | finish_ok hOk (.piPureProp (inferTerm_sound hDom) hDomVal
                (inferTerm_sound hCod))
            | finish_ok hOk (.piCapSpace (inferTerm_sound hDom) hDomVal
                (inferTerm_sound hCod) (Or.inl ⟨_, rfl⟩))
            | finish_ok hOk (.piCapSpace (inferTerm_sound hDom) hDomVal
                (inferTerm_sound hCod) (Or.inr rfl)))
        | (
          unpack_guard hOk => hMult
          have hZ := guard_mult_eq hMult; subst hZ
          unpack_bind hOk => domVal, hDomVal
          unpack_bind hOk => codSort, hCod
          cases kind <;> cases codSort <;> first
            | (simp at hOk; done)
            | finish_ok hOk (.piPropSpace (inferTerm_sound hDom) hDomVal
                (inferTerm_sound hCod))
            | finish_ok hOk (.piPropProp (inferTerm_sound hDom) hDomVal
                (inferTerm_sound hCod))
            | finish_ok hOk (.piPropCap (inferTerm_sound hDom) hDomVal
                (inferTerm_sound hCod) (Or.inl ⟨_, rfl⟩))
            | finish_ok hOk (.piPropCap (inferTerm_sound hDom) hDomVal
                (inferTerm_sound hCod) (Or.inr rfl)))
        | (
          unpack_guard hOk => hGuard
          obtain ⟨rfl, hMult⟩ := guard_cap_param hGuard
          unpack_bind hOk => domVal, hDomVal
          unpack_bind hOk => codSort, hCod
          cases codSort <;> first
            | (simp at hOk; done)
            | finish_ok hOk (.piCapCap hMult (inferTerm_sound hDom) hDomVal
                (inferTerm_sound hCod) (Or.inl ⟨_, rfl⟩))
            | finish_ok hOk (.piCapCap hMult (inferTerm_sound hDom) hDomVal
                (inferTerm_sound hCod) (Or.inr rfl)))
    | .lam _ => subst hTerm; simp [inferTerm] at hOk
    | .app fn arg =>
      subst hTerm
      unfold inferTerm at hOk
      unpack_bind hOk => fnTy, hFn
      cases fnTy <;> first
        | (simp at hOk; done)
        | (
          rename_i kind mult domVal codCl
          unpack_guard hOk => hGuard
          unpack_unit hOk => hArg
          unpack_bind hOk => argVal, hArgVal
          exact .app (inferTerm_sound hFn) (guard_cap_app hGuard)
            (checkTerm_sound hArg) hArgVal hOk)
    | .var ix =>
      subst hTerm; unfold inferTerm at hOk
      cases hEntry : ctx.entries[ix]? with
      | none => simp [hEntry] at hOk
      | some entry =>
        simp only [hEntry] at hOk
        unpack_guard hOk => hMult
        unpack_guard hOk => hCap
        finish_ok hOk (.var hEntry (guard_mult_nonzero_rt hMult)
          (guard_cap_flag hCap))
    | .defRef id =>
      subst hTerm; unfold inferTerm at hOk
      obtain ⟨hGe, hOk⟩ := dite_err_ok hOk
      cases hDef : prog.defs[id]? with
      | none => simp [hDef] at hOk
      | some d =>
        simp only [hDef] at hOk
        unpack_guard hOk => hCap
        exact .defRef (Nat.lt_of_not_ge hGe) hDef
          (fun hk => guard_cap_flag hCap (by rw [hk]; decide)) hOk
    | .letIn mult ty val body =>
      subst hTerm; unfold inferTerm at hOk
      unpack_bind hOk => ctx', hHdr
      exact checkLetHeader_sound hHdr (inferTerm_sound hOk)
    | .u64Lit v =>
      subst hTerm
      simp only [inferTerm, Except.ok.injEq] at hOk; subst hOk
      exact .u64Lit v
    | .primBin op left right capArg =>
      subst hTerm
      unfold inferTerm at hOk
      cases hCapArg : capArg with
      | none =>
        rw [hCapArg] at hOk
        cases op <;> (try dsimp only at hOk) <;> first
          | (cases hOk; done)
          | (
            unpack_unit hOk => hL
            unpack_unit hOk => hR
            simp only [Except.ok.injEq] at hOk; subst hOk
            first
              | exact .primWrapping (checkTerm_sound hL) (checkTerm_sound hR)
              | exact .primCmp (by constructor)
                  (checkTerm_sound hL) (checkTerm_sound hR))
      | some c =>
        rw [hCapArg] at hOk
        have _hSz : termSize c <
            termSize (.primBin op left right capArg) := by
          simp [hCapArg, termSize, optTermSize]; omega
        cases op <;> (try dsimp only at hOk) <;> first
          | (cases hOk; done)
          | (
            unpack_guard hOk => hGuard
            obtain ⟨hSt, hCap⟩ := guard_runtime_cap hGuard; subst hSt hCap
            unpack_guard hOk => hCaps
            have hCaps' : 0 < prog.caps.size := by simpa using hCaps
            unpack_unit hOk => hL
            unpack_unit hOk => hR
            unpack_unit hOk => hC
            simp only [Except.ok.injEq] at hOk; subst hOk
            first
              | exact .primCheckedAdd hCaps' (checkTerm_sound hL)
                  (checkTerm_sound hR) (checkTerm_sound hC)
              | exact .primCheckedDiv hCaps' (checkTerm_sound hL)
                  (checkTerm_sound hR) (checkTerm_sound hC))
    | .sigma m1 m2 a b =>
      subst hTerm; erased_only hOk
      unpack_bind hOk => aSort, hA
      cases aSort <;> first
        | (simp at hOk; done)
        | (
          rename_i n
          unpack_bind hOk => aVal, hAVal
          unpack_bind hOk => bSort, hB
          cases bSort <;> first
            | (simp at hOk; done)
            | finish_ok hOk (.sigma (inferTerm_sound hA) hAVal
                (inferTerm_sound hB))
            | (
              unpack_guard hOk => hM2
              have hZ := guard_mult_eq hM2; subst hZ
              finish_ok hOk (.sigmaProp (inferTerm_sound hA) hAVal
                (inferTerm_sound hB))))
    | .pair _ _ _ _ => subst hTerm; simp [inferTerm] at hOk
    | .fst m1 m2 p =>
      subst hTerm
      unfold inferTerm at hOk
      unpack_bind hOk => pTy, hP
      cases pTy <;> first
        | (simp at hOk; done)
        | (
          rename_i m1' m2' fstTy sndCl
          unpack_guard hOk => hMult
          obtain ⟨rfl, rfl⟩ := guard_mult_pair_eq hMult
          unpack_guard hOk => hErased
          finish_ok hOk (.fst (inferTerm_sound hP)
            (guard_mult_nonzero_rt hErased)))
    | .snd m1 m2 p =>
      subst hTerm
      unfold inferTerm at hOk
      unpack_bind hOk => pTy, hP
      cases pTy <;> first
        | (simp at hOk; done)
        | (
          rename_i m1' m2' fstTy sndCl
          unpack_guard hOk => hMult
          obtain ⟨rfl, rfl⟩ := guard_mult_pair_eq hMult
          unpack_guard hOk => hErased
          unpack_bind hOk => pVal, hPVal
          unpack_bind hOk => pFst, hFst
          exact .snd (inferTerm_sound hP) (guard_mult_nonzero_rt hErased)
            hPVal hFst hOk)
    | .liftTy delta ty =>
      subst hTerm; erased_only hOk
      unpack_bind hOk => tySort, hTy
      cases tySort <;> first
        | (simp at hOk; done)
        | finish_ok hOk (.liftTy (inferTerm_sound hTy))
    | .lift _ => subst hTerm; simp [inferTerm] at hOk
    | .lower v =>
      subst hTerm
      unfold inferTerm at hOk
      unpack_bind hOk => vTy, hV
      cases vTy <;> first
        | (simp at hOk; done)
        | finish_ok hOk (.lower (inferTerm_sound hV))
    | .prop => subst hTerm; erased_only hOk; finish_ok hOk .prop
    | .isTrue c =>
      subst hTerm; erased_only hOk
      unpack_unit hOk => hC
      finish_ok hOk (.isTrue (checkTerm_sound hC))
    | .trueIntro => subst hTerm; erased_only hOk; finish_ok hOk .trueIntro
    | .divUnchecked l r p =>
      subst hTerm
      unfold inferTerm at hOk
      unpack_unit hOk => hL
      unpack_unit hOk => hR
      unpack_bind hOk => rVal, hREv
      unpack_unit hOk => hP
      finish_ok hOk (.divUnchecked (checkTerm_sound hL)
        (checkTerm_sound hR) hREv (checkTerm_sound hP))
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
      {ctx ctx' : CheckCtx} {mult : Mult} {ty val body : Term}
      {bodyTy : Val}
      (hOk : checkLetHeader fuel prog bound stage allowCap ctx mult ty val =
        .ok ctx')
      (hBody : HasType fuel prog bound stage allowCap ctx' body bodyTy) :
      HasType fuel prog bound stage allowCap ctx
        (.letIn mult ty val body) bodyTy := by
    have _hTyPos : 0 < termSize ty := termSize_pos ty
    have _hValPos : 0 < termSize val := termSize_pos val
    unfold checkLetHeader at hOk
    unpack_bind hOk => tySort, hTy
    cases tySort <;> first
      | (simp at hOk; done)
      | (
        rename_i n
        unpack_guard hOk => hGuard
        unpack_bind hOk => tyVal, hTyEv
        unpack_unit hOk => hVal
        unpack_bind hOk => valSem, hValEv
        simp only [Except.ok.injEq] at hOk; subst hOk
        exact .letSpace (inferTerm_sound hTy) (guard_mult_nonzero_let hGuard)
          hTyEv (checkTerm_sound hVal) hValEv hBody)
      | (
        unpack_guard hOk => hGuard
        obtain ⟨hSt, hCap, hMult⟩ := guard_runtime_cap_let hGuard
        subst hSt hCap
        unpack_bind hOk => tyVal, hTyEv
        unpack_unit hOk => hVal
        unpack_bind hOk => valSem, hValEv
        simp only [Except.ok.injEq] at hOk; subst hOk
        exact .letCap hMult (inferTerm_sound hTy) hTyEv
          (checkTerm_sound hVal) hValEv hBody)
      | (
        unpack_guard hOk => hMult
        have hZ := guard_mult_eq hMult; subst hZ
        unpack_bind hOk => tyVal, hTyEv
        unpack_unit hOk => hVal
        unpack_bind hOk => valSem, hValEv
        simp only [Except.ok.injEq] at hOk; subst hOk
        exact .letProp (inferTerm_sound hTy) hTyEv
          (checkTerm_sound hVal) hValEv hBody)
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
      unfold checkTerm at hOk; dsimp only at hOk
      cases expected <;> first
        | (simp at hOk; done)
        | (
          rename_i kind mult domVal codCl
          unpack_guard hOk => hGuard
          unpack_bind hOk => codTy, hCodTy
          exact .lam (guard_cap_use hGuard) hCodTy (checkTerm_sound hOk))
    · by_cases hLet : ∃ m ty val body, t = .letIn m ty val body
      · obtain ⟨mult, ty, val, body, hEq⟩ := hLet
        have _hHdrSz : termSize ty + termSize val < termSize t := by
          rw [hEq]; dsimp [termSize]; omega
        have _hBodySz : termSize body < termSize t := by
          rw [hEq]; dsimp [termSize]; omega
        subst hEq
        unfold checkTerm at hOk
        unpack_bind hOk => ctx', hHdr
        exact checkLetHeader_sound hHdr (checkTerm_sound hOk)
      · by_cases hPair : ∃ m1 m2 a b, t = .pair m1 m2 a b
        · obtain ⟨m1, m2, a, b, hEq⟩ := hPair
          have _hASz : termSize a < termSize t := by
            rw [hEq]; dsimp [termSize]; omega
          have _hBSz : termSize b < termSize t := by
            rw [hEq]; dsimp [termSize]; omega
          subst hEq
          unfold checkTerm at hOk; dsimp only at hOk
          cases expected <;> first
            | (simp at hOk; done)
            | (
              rename_i m1' m2' fstTy sndCl
              unpack_guard hOk => hMult
              obtain ⟨rfl, rfl⟩ := guard_mult_pair_eq hMult
              unpack_unit hOk => hA
              unpack_bind hOk => aVal, hAVal
              unpack_bind hOk => sndTy, hSndTy
              exact .pair (checkTerm_sound hA) hAVal hSndTy
                (checkTerm_sound hOk))
        · by_cases hLift : ∃ v, t = .lift v
          · obtain ⟨v, hEq⟩ := hLift
            have _hVSz : termSize v < termSize t := by
              rw [hEq]; dsimp [termSize]; omega
            subst hEq
            unfold checkTerm at hOk
            cases expected <;> first
              | (simp at hOk; done)
              | exact .lift (checkTerm_sound hOk)
          · rw [checkTerm_other_eq (fun b h => hLam ⟨b, h⟩)
              (fun m ty v b h => hLet ⟨m, ty, v, b, h⟩)
              (fun m1 m2 a b h => hPair ⟨m1, m2, a, b, h⟩)
              (fun v h => hLift ⟨v, h⟩)] at hOk
            unpack_bind hOk => actual, hInf
            unpack_bind hOk => isEq, hConv
            cases isEq with
            | false => simp at hOk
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
    simp only [checkParams, Except.ok.injEq] at hOk; subst hOk
    exact .nil ctx
  | cons p ps ih =>
    unfold checkParams at hOk
    unpack_bind hOk => sort, hSort
    cases sort <;> first
      | (simp at hOk; done)
      | (
        rename_i n
        unpack_guard hOk => hGuard
        have hMult : p.mult ≠ .zero → n = 0 := fun hm =>
          guard_mult_nonzero_let (stage := .runtime) hGuard rfl hm
        unpack_bind hOk => tyVal, hEv
        exact .consSpace (inferTerm_sound hSort) hMult hEv (ih hOk))
      | (
        unpack_guard hOk => hGuard
        obtain ⟨hKind, hMult⟩ := guard_cap_param hGuard
        unpack_bind hOk => tyVal, hEv
        exact .consCap hKind hMult (inferTerm_sound hSort) hEv (ih hOk))
      | (
        unpack_guard hOk => hMult
        have hZ := guard_mult_eq hMult
        unpack_bind hOk => tyVal, hEv
        exact .consProp hZ (inferTerm_sound hSort) hEv (ih hOk))

/-- Soundness of top-level definition checking. -/
public theorem checkDef_sound {fuel : Nat} {prog : CProgram}
    {fid : Nat} {d : CDef}
    (hOk : checkDef fuel prog fid d = .ok ()) :
    WellTypedDef fuel prog fid d := by
  unfold checkDef at hOk
  unpack_guard hOk => hUnfCap
  have hUnfPure : d.unfold = true → d.piKind = .pure := by
    intro hUnf
    cases hk : d.piKind <;> simp [hUnf, hk, BEq.beq] at hUnfCap ⊢
  unpack_bind hOk => ctx, hParams
  unpack_bind hOk => retSort, hRetSort
  cases retSort <;> first
    | (simp at hOk; done)
    | (
      rename_i n
      cases n with
      | succ _ => simp at hOk
      | zero =>
        unpack_bind hOk => retVal, hRetEv
        by_cases hMain : fid = prog.mainId
        · simp only [beq_iff_eq.mpr hMain, ↓reduceIte] at hOk
          unpack_bind hOk => isU64, hConv
          cases isU64 with
          | false => simp [Bind.bind, Except.bind] at hOk
          | true =>
            exact
              { unfold_pure := hUnfPure
                body_typed := ⟨ctx, retVal, checkParams_sound hParams,
                  inferTerm_sound hRetSort, hRetEv, fun _ => hConv,
                  checkTerm_sound hOk⟩ }
        · simp only [beq_false_of_ne hMain, Bool.false_eq_true,
            ↓reduceIte] at hOk
          exact
            { unfold_pure := hUnfPure
              body_typed := ⟨ctx, retVal, checkParams_sound hParams,
                inferTerm_sound hRetSort, hRetEv,
                fun hEq => absurd hEq hMain, checkTerm_sound hOk⟩ })

private theorem checkDefsAux_sound {fuel : Nat} {prog : CProgram} :
    ∀ (n idx : Nat),
      prog.defs.size - idx = n →
      checkDefsAux fuel prog idx = .ok () →
      ∀ (fid : Nat), idx ≤ fid → (hHi : fid < prog.defs.size) →
        WellTypedDef fuel prog fid prog.defs[fid] := by
  intro n
  induction n with
  | zero => intro idx hN _ fid hLo hHi; omega
  | succ n ih =>
    intro idx hN hOk fid hLo hHi
    have hLt : idx < prog.defs.size := by omega
    unfold checkDefsAux at hOk
    simp only [hLt, ↓reduceDIte] at hOk
    unpack_unit hOk => hDef
    by_cases hEq : fid = idx
    · subst hEq; exact checkDef_sound hDef
    · exact ih (idx + 1) (by omega) hOk fid (by omega) hHi

/-- Soundness of whole-program checking against `WellTypedProgram`. -/
public theorem checkProgram_sound {fuel : Nat} {prog : CProgram}
    (hOk : checkProgram fuel prog = .ok ()) :
    WellTypedProgram fuel prog := by
  unfold checkProgram at hOk
  cases hMain : prog.defs[prog.mainId]? with
  | none => simp [hMain] at hOk
  | some mainDef =>
    simp only [hMain] at hOk
    have hMainLt : prog.mainId < prog.defs.size :=
      Nat.lt_of_not_ge fun hGe => by simp [Array.getElem?_eq_none hGe] at hMain
    have hMainEq : prog.defs[prog.mainId] = mainDef :=
      Option.some.inj (by rw [← Array.getElem?_eq_getElem hMainLt, hMain])
    unpack_bind hOk => mainMask, hMask
    unpack_guard hOk => hAnyFalse
    unpack_guard hOk => hZeroFalse
    exact
      { main_lt := hMainLt
        main_mask := ⟨mainMask, hMainEq ▸ hMask, hAnyFalse⟩
        main_no_zero := hMainEq ▸ hZeroFalse
        defs_wt := fun fid hFid =>
          checkDefsAux_sound prog.defs.size 0 rfl hOk fid
            (Nat.zero_le _) hFid }

private theorem hasType_pure_aux {fuel : Nat} {prog : CProgram} {bound : Nat}
    {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
    {t : Term} {ty : Val}
    (h : HasType fuel prog bound stage allowCap ctx t ty)
    (hPure : allowCap = false) : CoreNoCapTerm t := by
  induction h with
  | trapAbort | annCap | letCap | primCheckedAdd | primCheckedDiv =>
    cases hPure
  | unitRec _ _ _ _ _ _ _ ihM ihS ihB =>
    exact .unitRec (ihM rfl) (ihS hPure) (ihB hPure)
  | boolRec _ _ _ _ _ _ _ _ _ ihM ihS ihT ihE =>
    exact .boolRec (ihM rfl) (ihS hPure) (ihT hPure) (ihE hPure)
  | neverRec _ _ _ _ _ ihM ihS => exact .neverRec (ihM rfl) (ihS hPure)
  | annSpace _ _ _ _ ihTy ihTm => exact .ann (ihTm hPure) (ihTy rfl)
  | annProp _ _ _ ihTy ihTm => exact .ann (ihTm rfl) (ihTy rfl)
  | piPure _ _ _ ihD ihC | piPureProp _ _ _ ihD ihC
  | piCapSpace _ _ _ _ ihD ihC | piCapCap _ _ _ _ _ ihD ihC
  | piPropSpace _ _ _ ihD ihC | piPropProp _ _ _ ihD ihC
  | piPropCap _ _ _ _ ihD ihC => exact .pi (ihD rfl) (ihC rfl)
  | lam _ _ _ ihBody => refine .lam (ihBody ?_); split <;> simp [hPure]
  | app _ _ _ _ _ ihFn ihArg =>
    refine .app (ihFn hPure) (ihArg ?_); split <;> simp [hPure]
  | letSpace _ _ _ _ _ _ ihTy ihVal ihBody =>
    refine .letIn (ihTy rfl) (ihVal ?_) (ihBody hPure); split <;> simp [hPure]
  | letProp _ _ _ _ _ ihTy ihVal ihBody =>
    exact .letIn (ihTy rfl) (ihVal rfl) (ihBody hPure)
  | primWrapping _ _ ihL ihR =>
    exact .primBinNone .wrappingAdd (ihL hPure) (ihR hPure)
  | primCmp hOp _ _ ihL ihR =>
    cases hOp
    · exact .primBinNone .eq (ihL hPure) (ihR hPure)
    · exact .primBinNone .ne (ihL hPure) (ihR hPure)
    · exact .primBinNone .lt (ihL hPure) (ihR hPure)
    · exact .primBinNone .le (ihL hPure) (ihR hPure)
  | sigma _ _ _ ihA ihB | sigmaProp _ _ _ ihA ihB =>
    exact .sigma (ihA rfl) (ihB rfl)
  | pair _ _ _ _ ihA ihB =>
    refine .pair (ihA ?_) (ihB ?_) <;> (split <;> simp [hPure])
  | fst _ _ ihP | snd _ _ _ _ _ ihP =>
    first | exact .fst (ihP hPure) | exact .snd (ihP hPure)
  | liftTy _ ihTy => exact .liftTy _ (ihTy rfl)
  | lift _ ihV => exact .lift (ihV hPure)
  | lower _ ihV => exact .lower (ihV hPure)
  | isTrue _ ihC => exact .isTrue (ihC rfl)
  | divUnchecked _ _ _ _ ihL ihR ihP =>
    exact .divUnchecked (ihL hPure) (ihR hPure) (ihP rfl)
  | conv _ _ ih => exact ih hPure
  | _ =>
    first
      | exact .space _ | exact .u64Ty | exact .unitTy | exact .unitLit
      | exact .boolTy | exact .boolLit _ | exact .neverTy | exact .capRef _
      | exact .var _ | exact .defRef _ | exact .u64Lit _ | exact .prop
      | exact .trueIntro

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
  | unitRec _ hN _ hB _ hS hR ihM ihSc ihBo =>
    exact .unitRec ihM hN ihSc (eval_fuel_mono hle hB) ihBo
      (eval_fuel_mono hle hS) (eval_fuel_mono hle hR)
  | boolRec _ hN _ hS hT _ hE _ hR ihM ihSc ihT ihE =>
    exact .boolRec ihM hN ihSc (eval_fuel_mono hle hS)
      (eval_fuel_mono hle hT) ihT (eval_fuel_mono hle hE) ihE
      (eval_fuel_mono hle hR)
  | neverRec _ hN _ hS hR ihM ihSc =>
    exact .neverRec ihM hN ihSc (eval_fuel_mono hle hS) (eval_fuel_mono hle hR)
  | annSpace _ hN hE _ ihT ihTm =>
    exact .annSpace ihT hN (eval_fuel_mono hle hE) ihTm
  | annCap _ hE _ ihT ihTm | annProp _ hE _ ihT ihTm =>
    first
      | exact .annCap ihT (eval_fuel_mono hle hE) ihTm
      | exact .annProp ihT (eval_fuel_mono hle hE) ihTm
  | piPure _ hE _ ihD ihC | piPureProp _ hE _ ihD ihC
  | piPropSpace _ hE _ ihD ihC | piPropProp _ hE _ ihD ihC =>
    first
      | exact .piPure ihD (eval_fuel_mono hle hE) ihC
      | exact .piPureProp ihD (eval_fuel_mono hle hE) ihC
      | exact .piPropSpace ihD (eval_fuel_mono hle hE) ihC
      | exact .piPropProp ihD (eval_fuel_mono hle hE) ihC
  | piCapSpace _ hE _ hCS ihD ihC | piPropCap _ hE _ hCS ihD ihC =>
    first
      | exact .piCapSpace ihD (eval_fuel_mono hle hE) ihC hCS
      | exact .piPropCap ihD (eval_fuel_mono hle hE) ihC hCS
  | piCapCap hM _ hE _ hCS ihD ihC =>
    exact .piCapCap hM ihD (eval_fuel_mono hle hE) ihC hCS
  | lam hC hCl _ ihB => exact .lam hC (applyClosure_fuel_mono hle hCl) ihB
  | app _ hC _ hE hCl ihF ihA =>
    exact .app ihF hC ihA (eval_fuel_mono hle hE)
      (applyClosure_fuel_mono hle hCl)
  | defRef hLt hD hC hE => exact .defRef hLt hD hC (eval_fuel_mono hle hE)
  | letSpace _ hM hTE _ hVE _ ihT ihV ihB =>
    exact .letSpace ihT hM (eval_fuel_mono hle hTE) ihV
      (eval_fuel_mono hle hVE) ihB
  | letCap hM _ hTE _ hVE _ ihT ihV ihB =>
    exact .letCap hM ihT (eval_fuel_mono hle hTE) ihV
      (eval_fuel_mono hle hVE) ihB
  | letProp _ hTE _ hVE _ ihT ihV ihB =>
    exact .letProp ihT (eval_fuel_mono hle hTE) ihV
      (eval_fuel_mono hle hVE) ihB
  | sigma _ hE _ ihA ihB => exact .sigma ihA (eval_fuel_mono hle hE) ihB
  | sigmaProp _ hE _ ihA ihB =>
    exact .sigmaProp ihA (eval_fuel_mono hle hE) ihB
  | pair _ hE hCl _ ihA ihB =>
    exact .pair ihA (eval_fuel_mono hle hE) (applyClosure_fuel_mono hle hCl)
      ihB
  | snd _ hM hPE hF hCl ihP =>
    exact .snd ihP hM (eval_fuel_mono hle hPE) hF
      (applyClosure_fuel_mono hle hCl)
  | divUnchecked _ _ hRE _ ihL ihR ihP =>
    exact .divUnchecked ihL ihR (eval_fuel_mono hle hRE) ihP
  | conv _ hConv ih => exact .conv ih (conv_fuel_mono hle hConv)
  | _ => constructor! <;> assumption

/-- Fuel monotonicity for parameter telescope typing. -/
public theorem wellTypedParams_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {bound : Nat} {kind : PiKind} {ctx ctxOut : CheckCtx}
    {ps : List CParam}
    (hle : f1 ≤ f2)
    (h : WellTypedParams f1 prog bound kind ctx ps ctxOut) :
    WellTypedParams f2 prog bound kind ctx ps ctxOut := by
  induction h <;> first
    | exact .nil _
    | exact .consSpace (hasType_fuel_mono hle ‹_›) ‹_›
        (eval_fuel_mono hle ‹_›) ‹_›
    | exact .consCap ‹_› ‹_› (hasType_fuel_mono hle ‹_›)
        (eval_fuel_mono hle ‹_›) ‹_›
    | exact .consProp ‹_› (hasType_fuel_mono hle ‹_›)
        (eval_fuel_mono hle ‹_›) ‹_›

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
