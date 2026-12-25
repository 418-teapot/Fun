module

public import Fun.Core.NbE
public import Proof.Lower.Erase

namespace Proof.Core

open Fun.Common
open Fun.Core
open Fun.Lower
open Fun.Runtime
open Proof.Lower
open Proof.Runtime

/-- Upper bound on universe sort levels required by a Core term.
    Eliminators, variables, and definitions have floor `1` because a well-typed
    value of sort `Space 1` can be lifted by `Lift`. -/
@[expose] public def termMaxSort : Term → Nat
  | .space lvl => lvl + 1
  | .prop => 1
  | .cap | .intTy _ | .unitTy | .unitLit | .boolTy | .boolLit _
  | .neverTy | .capRef _ | .intLit _ | .trueIntro => 0
  | .var _ | .defRef _ => 1
  | .unitRec m s b =>
    Nat.max 1 (Nat.max (termMaxSort m) (Nat.max (termMaxSort s) (termMaxSort
      b)))
  | .boolRec m s t e =>
    Nat.max 1 (Nat.max (termMaxSort m)
      (Nat.max (termMaxSort s) (Nat.max (termMaxSort t) (termMaxSort e))))
  | .neverRec m s => Nat.max 1 (Nat.max (termMaxSort m) (termMaxSort s))
  | .trapAbort _ c => termMaxSort c
  | .ann t ty => Nat.max 1 (Nat.max (termMaxSort t) (termMaxSort ty))
  | .pi _ _ a b | .sigma _ _ a b | .pair _ _ a b | .primBin _ _ a b =>
    Nat.max (termMaxSort a) (termMaxSort b)
  | .app a b => Nat.max 1 (Nat.max (termMaxSort a) (termMaxSort b))
  | .lam b | .lift b | .isTrue b | .falseElim b => termMaxSort b
  | .fst _ _ b | .snd _ _ b | .lower b => Nat.max 1 (termMaxSort b)
  | .letIn _ ty v b =>
    Nat.max 1 (Nat.max (termMaxSort ty) (Nat.max (termMaxSort v) (termMaxSort
      b)))
  | .liftTy delta ty => delta + termMaxSort ty
  | .divUnchecked _ _ l r nz noOv =>
    Nat.max (termMaxSort l)
      (Nat.max (termMaxSort r) (Nat.max (termMaxSort nz) (termMaxSort noOv)))

@[expose] public def defMaxSort (d : CDef) : Nat :=
  let paramMax := d.params.foldl (fun acc p => Nat.max acc (termMaxSort p.ty)) 0
  Nat.max paramMax (Nat.max (termMaxSort d.retTy) (termMaxSort d.body))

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
    | isTrue    (cond : CVal)
    | pi        (mult : Mult) (dom : CVal) (cod : CClosure)
    | sigma     (m1 m2 : Mult) (fstTy : CVal) (sndTy : CClosure)
    | liftTy    (delta : Nat) (ty : CVal)
    | intLit    (v : IntVal)
    | bool      (b : Bool)
    | unit
    | trueIntro
    | lam       (cl : CClosure)
    | pair      (m1 m2 : Mult) (fst snd : CVal)
    | lift      (v : CVal)

  public structure CClosure : Type 0 where
    env  : List CVal
    body : Term
end

public theorem CClosure.env_mk (e : List CVal) (b : Term) :
    (CClosure.mk e b).env = e := by rfl

public theorem CClosure.body_mk (e : List CVal) (b : Term) :
    (CClosure.mk e b).body = b := by rfl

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

/-- Closed big-step evaluation unfolding all pure definitions (opaque or
    `#[unfold]`) and reducing `divUnchecked` only on non-zero, non-overflow
    operands. -/
public inductive CEval (prog : CProgram) : List CVal → Term → CVal → Prop where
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
  | sigma {env : List CVal} {m1 m2 : Mult} {a b : Term} {aC : CVal} :
    CEval prog env a aC →
    CEval prog env (.sigma m1 m2 a b) (.sigma m1 m2 aC { env, body := b })
  | pair {env : List CVal} {m1 m2 : Mult} {a b : Term} {ca cb : CVal} :
    CEval prog env a ca →
    CEval prog env b cb →
    CEval prog env (.pair m1 m2 a b) (.pair m1 m2 ca cb)
  | fst {env : List CVal} {m1 m2 : Mult} {p : Term} {ca cb : CVal} :
    CEval prog env p (.pair m1 m2 ca cb) →
    CEval prog env (.fst m1 m2 p) ca
  | snd {env : List CVal} {m1 m2 : Mult} {p : Term} {ca cb : CVal} :
    CEval prog env p (.pair m1 m2 ca cb) →
    CEval prog env (.snd m1 m2 p) cb
  | liftTy {env : List CVal} {d : Nat} {ty : Term} {c : CVal} :
    CEval prog env ty c → CEval prog env (.liftTy d ty) (.liftTy d c)
  | lift {env : List CVal} {v : Term} {c : CVal} :
    CEval prog env v c → CEval prog env (.lift v) (.lift c)
  | lower {env : List CVal} {v : Term} {c : CVal} :
    CEval prog env v (.lift c) → CEval prog env (.lower v) c
  | isTrue {env : List CVal} {cond : Term} {c : CVal} :
    CEval prog env cond c → CEval prog env (.isTrue cond) (.isTrue c)

/-- Determinism of closed big-step evaluation. -/
public theorem CEval_det {prog : CProgram} {env : List CVal} {t : Term}
    {c1 c2 : CVal} (h1 : CEval prog env t c1) (h2 : CEval prog env t c2) :
    c1 = c2 := by
  induction h1 generalizing c2 with
  | space | intTy | unitTy | unitLit | boolTy | boolLit | neverTy | prop
  | trueIntro | intLit | lam =>
    cases h2; rfl
  | var hGet =>
    cases h2 with
    | var hGet2 => exact Option.some.inj (hGet.symm.trans hGet2)
  | defRef hDef _ _ ih =>
    cases h2 with
    | defRef hDef2 _ hEv2 =>
      have hd := Option.some.inj (hDef.symm.trans hDef2)
      subst hd
      exact ih hEv2
  | pi _ ih =>
    cases h2 with
    | pi hDom2 => rw [ih hDom2]
  | app _ _ _ ihFn ihArg ihBody =>
    cases h2 with
    | app hFn2 hArg2 hBody2 =>
      have hCl := CVal.lam.inj (ihFn hFn2)
      have hA := ihArg hArg2
      subst hCl; subst hA
      exact ihBody hBody2
  | letIn _ _ ihV ihB =>
    cases h2 with
    | letIn hV2 hB2 =>
      have hEq := ihV hV2
      subst hEq
      exact ihB hB2
  | primBin _ _ _ _ ihL ihR =>
    cases h2 with
    | primBin _ _ hL2 hR2 =>
      have hl := CVal.intLit.inj (ihL hL2)
      have hr := CVal.intLit.inj (ihR hR2)
      subst hl; subst hr; rfl
  | divUnchecked _ _ _ _ hDiv1 _ _ ihL ihR =>
    cases h2 with
    | divUnchecked _ _ _ _ hDiv2 hL2 hR2 =>
      have hl := CVal.intLit.inj (ihL hL2)
      have hr := CVal.intLit.inj (ihR hR2)
      subst hl; subst hr
      have hq := Option.some.inj (hDiv1.symm.trans hDiv2)
      subst hq; rfl
  | unitRec _ _ _ ihB =>
    cases h2 with
    | unitRec _ hB2 => exact ihB hB2
  | boolRecTrue _ _ ihS ihT =>
    cases h2 with
    | boolRecTrue _ hT2 => exact ihT hT2
    | boolRecFalse hS2 _ => cases ihS hS2
  | boolRecFalse _ _ ihS ihE =>
    cases h2 with
    | boolRecTrue hS2 _ => cases ihS hS2
    | boolRecFalse _ hE2 => exact ihE hE2
  | ann _ ih =>
    cases h2 with
    | ann h2' => exact ih h2'
  | sigma _ ih =>
    cases h2 with
    | sigma hA2 => rw [ih hA2]
  | pair _ _ ihA ihB =>
    cases h2 with
    | pair hA2 hB2 => rw [ihA hA2, ihB hB2]
  | fst _ ih =>
    cases h2 with
    | fst hP2 => exact (CVal.pair.inj (ih hP2)).2.2.1
  | snd _ ih =>
    cases h2 with
    | snd hP2 => exact (CVal.pair.inj (ih hP2)).2.2.2
  | liftTy _ ih =>
    cases h2 with
    | liftTy h2' => rw [ih h2']
  | lift _ ih =>
    cases h2 with
    | lift h2' => rw [ih h2']
  | lower _ ih =>
    cases h2 with
    | lower h2' => exact CVal.lift.inj (ih h2')
  | isTrue _ ih =>
    cases h2 with
    | isTrue h2' => rw [ih h2']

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
    | sigma {m1 m2 : Mult} {f : Val} {sEnv : List Val} {sBody : Term}
        {fC : CVal} {cEnv : List CVal} :
      EvalVal prog γ f fC →
      EvalValList prog γ sEnv cEnv →
      EvalVal prog γ (.sigma m1 m2 f ⟨sEnv, sBody⟩)
        (.sigma m1 m2 fC { env := cEnv, body := sBody })
    | pair {m1 m2 : Mult} {a b : Val} {ca cb : CVal} :
      EvalVal prog γ a ca →
      EvalVal prog γ b cb →
      EvalVal prog γ (.pair m1 m2 a b) (.pair m1 m2 ca cb)
    | liftTy {d : Nat} {ty : Val} {c : CVal} :
      EvalVal prog γ ty c → EvalVal prog γ (.liftTy d ty) (.liftTy d c)
    | lift {v : Val} {c : CVal} :
      EvalVal prog γ v c → EvalVal prog γ (.lift v) (.lift c)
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
    | fst {m1 m2 : Mult} {p : Neutral} {ca cb : CVal} :
      EvalNeu prog γ p (.pair m1 m2 ca cb) →
      EvalNeu prog γ (.fst m1 m2 p) ca
    | snd {m1 m2 : Mult} {p : Neutral} {ca cb : CVal} :
      EvalNeu prog γ p (.pair m1 m2 ca cb) →
      EvalNeu prog γ (.snd m1 m2 p) cb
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

/-- Semantic soundness of `boolNotVal` under `EvalVal`. -/
public theorem evalVal_boolNotVal {prog : CProgram} {γ : Nat → CVal}
    {v : Val} {b : Bool} (h : EvalVal prog γ v (.bool b)) :
    EvalVal prog γ (boolNotVal v) (.bool (!b)) := by
  cases v with
  | boolLit b' =>
    cases h
    exact .boolLit (!b)
  | neu n =>
    cases h with
    | neu hN =>
      cases n with
      | primBin op ty l r =>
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
            simpa [boolNotVal, hNe] using
              EvalVal.neu (.primBin (op := .ne) hlTy hrTy hL hR)
          | ne =>
            rw [evalPureCVal_ne_iff_bne hTy] at hRes
            have hB := CVal.bool.inj hRes
            subst hB
            have hEqC : evalPureCVal .eq lv rv = .bool (!(lv != rv)) := by
              rw [evalPureCVal_eq_iff_beq hTy]; simp [bne]
            simpa [boolNotVal, hEqC] using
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
            simpa [boolNotVal, hLe] using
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
            simpa [boolNotVal, hLt] using
              EvalVal.neu (.primBin (op := .lt) hrTy hlTy hR hL)
          | wrappingAdd =>
            simp [evalPureCVal, IntVal.wrappingAdd?_eq_some hTy] at hRes
          | wrappingSub =>
            simp [evalPureCVal, IntVal.wrappingSub?_eq_some hTy] at hRes
          | wrappingMul =>
            simp [evalPureCVal, IntVal.wrappingMul?_eq_some hTy] at hRes
      | boolRec m s t e =>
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
                          simpa [boolNotVal] using EvalVal.neu hS
                        | boolRecFalse hS _ hE =>
                          cases hE
                          simpa [boolNotVal] using EvalVal.neu hS
                      | false =>
                        cases b
                        · exact .neu (.boolRecFalse hN .nil (.boolLit _ true))
                        · exact .neu (.boolRecTrue hN .nil (.boolLit _ false))
                    | _ =>
                      cases b
                      · exact .neu (.boolRecFalse hN .nil (.boolLit _ true))
                      · exact .neu (.boolRecTrue hN .nil (.boolLit _ false))
                | true =>
                  cases b
                  · exact .neu (.boolRecFalse hN .nil (.boolLit _ true))
                  · exact .neu (.boolRecTrue hN .nil (.boolLit _ false))
              | _ =>
                cases b
                · exact .neu (.boolRecFalse hN .nil (.boolLit _ true))
                · exact .neu (.boolRecTrue hN .nil (.boolLit _ false))
          | _ =>
            cases b
            · exact .neu (.boolRecFalse hN .nil (.boolLit _ true))
            · exact .neu (.boolRecTrue hN .nil (.boolLit _ false))
      | _ =>
        cases b
        · exact .neu (.boolRecFalse hN .nil (.boolLit _ true))
        · exact .neu (.boolRecTrue hN .nil (.boolLit _ false))
  | _ => cases h

/-- Semantic soundness of `neIntVal` under `EvalVal`. -/
public theorem evalVal_neIntVal {prog : CProgram} {γ : Nat → CVal}
    {ty : IntType} {v : Val} {a c : IntVal}
    (ha : a.ty = ty) (hc : c.ty = ty) (h : EvalVal prog γ v (.intLit a)) :
    EvalVal prog γ (neIntVal ty v c) (.bool (a != c)) := by
  have hTy : a.ty = c.ty := ha.trans hc.symm
  cases v with
  | intLit n =>
    cases h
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
    simp only [neIntVal, hNe]
    exact .boolLit (a != c)
  | neu n =>
    have hNe := evalPureCVal_ne_iff_bne hTy
    simpa [neIntVal, hNe] using
      EvalVal.neu (.primBin (op := .ne) ha hc h (.intLit c))
  | _ => cases h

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
    cases hRV : neIntVal ty rVal (IntVal.negOne ty) with
    | boolLit rb =>
      rw [hRV] at hR
      cases hR
      cases hBN : !b.isNegOne
      · simp only [Bool.or_false]
        cases hLV : neIntVal ty lVal (IntVal.minVal ty) with
        | boolLit lb =>
          rw [hLV] at hL; cases hL
          cases !a.isMin <;> exact .boolLit _
        | neu ln =>
          rw [hLV] at hL; exact hL
        | _ => rw [hLV] at hL; cases hL
      · simp only [Bool.or_true]
        cases hLV : neIntVal ty lVal (IntVal.minVal ty) with
        | boolLit lb =>
          cases lb <;> exact .boolLit true
        | _ => exact .boolLit true
    | neu rn =>
      rw [hRV] at hR
      cases hLV : neIntVal ty lVal (IntVal.minVal ty) with
      | boolLit lb =>
        rw [hLV] at hL; cases hL
        cases hAN : !a.isMin
        · simp only [Bool.false_or]; exact hR
        · simp only [Bool.true_or]; exact .boolLit true
      | neu ln =>
        rw [hLV] at hL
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
      | _ => rw [hLV] at hL; cases hL
    | _ => rw [hRV] at hR; cases hR

/-- Universe-polymorphic semantic type bundling a Lean `Carrier : Type u`,
    its `CVal` element realizability relation, and surjectivity of realizers.
    Zero mutual recursion, zero custom axioms, extensible to arbitrary finite
    universe bounds. -/
public structure SemType.{u} : Type (u + 1) where
  Carrier  : Type u
  valRel   : CVal → Carrier → Prop
  realized : ∀ a : Carrier, ∃ c, valRel c a

/-- Impredicative semantic proposition living in `Type 0`, carrying both its
    Lean truth value and its `CVal` proof-realizer predicate. -/
public structure SemProp : Type 0 where
  holds  : Prop
  valRel : CVal → Prop

namespace SemProp

@[expose] public def isTrue (b : Bool) : SemProp where
  holds := b = true
  valRel _ := True

/-- Impredicative dependent universal quantification over any `SemType.{u}`,
    always landing in `SemProp : Type 0`. -/
@[expose] public def pi.{u} (prog : CProgram) (A : SemType.{u})
    (B : A.Carrier → SemProp) : SemProp where
  holds := ∀ a : A.Carrier, (B a).holds
  valRel c := ∃ cl, c = .lam cl ∧
    ∀ a cA, A.valRel cA a →
      ∃ cRes, CEval prog (cA :: cl.env) cl.body cRes ∧ (B a).valRel cRes

public theorem ext {p1 p2 : SemProp}
    (hH : p1.holds ↔ p2.holds) (hR : ∀ c, p1.valRel c ↔ p2.valRel c) :
    p1 = p2 := by
  cases p1; cases p2
  congr 1
  · exact propext hH
  · funext c; exact propext (hR c)

end SemProp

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

/-- The impredicative `Prop` universe living in `Space 1` (`Type 1`). -/
@[expose] public def prop : SemType.{1} where
  Carrier := ULift.{1, 0} SemProp
  valRel _ _ := True
  realized _ := ⟨.prop, trivial⟩

/-- Universe-polymorphic dependent function type over realizable functions. -/
@[expose] public def pi.{u, v} (prog : CProgram) (A : SemType.{u})
    (B : A.Carrier → SemType.{v}) : SemType.{max u v} where
  Carrier :=
    { f : (a : A.Carrier) → (B a).Carrier //
      ∃ cl, ∀ a cA, A.valRel cA a →
        ∃ cRes, CEval prog (cA :: cl.env) cl.body cRes ∧
          (B a).valRel cRes (f a) }
  valRel c f := ∃ cl, c = .lam cl ∧
    ∀ a cA, A.valRel cA a →
      ∃ cRes, CEval prog (cA :: cl.env) cl.body cRes ∧
        (B a).valRel cRes (f.val a)
  realized f :=
    let ⟨cl, hCl⟩ := f.property
    ⟨.lam cl, cl, rfl, hCl⟩

/-- Universe-polymorphic dependent pair type. -/
@[expose] public def sigma.{u, v} (m1 m2 : Mult) (A : SemType.{u})
    (B : A.Carrier → SemType.{v}) : SemType.{max u v} where
  Carrier := (a : A.Carrier) × (B a).Carrier
  valRel c p := ∃ ca cb, c = .pair m1 m2 ca cb ∧
    A.valRel ca p.1 ∧ (B p.1).valRel cb p.2
  realized p :=
    let ⟨ca, hA⟩ := A.realized p.1
    let ⟨cb, hB⟩ := (B p.1).realized p.2
    ⟨.pair m1 m2 ca cb, ca, cb, rfl, hA, hB⟩

/-- Universe lift `Lift delta A` (wrapping elements in `.lift`). -/
@[expose] public def lift.{u, v} (A : SemType.{u}) : SemType.{max u v} where
  Carrier := ULift.{v, u} A.Carrier
  valRel c x := ∃ inner, c = .lift inner ∧ A.valRel inner x.down
  realized x :=
    let ⟨inner, h⟩ := A.realized x.down
    ⟨.lift inner, inner, rfl, h⟩

end SemType

/-! ## Runtime Erasure Simulation from `CEval` -/

/-- Relates closed Core values to erased runtime `Value`s. -/
public inductive CValRtRel : CVal → Value → Prop where
  | int (v : IntVal) : CValRtRel (.intLit v) (.int v)
  | bool (b : Bool) : CValRtRel (.bool b) (.bool b)
  | unit : CValRtRel .unit .unit
  | pairBoth {m1 m2 : Mult} {a b : CVal} {va vb : Value} :
    m1 ≠ .zero → m2 ≠ .zero →
    CValRtRel a va → CValRtRel b vb →
    CValRtRel (.pair m1 m2 a b) (.pair va vb)
  | pairFst {m1 : Mult} {a b : CVal} {va : Value} :
    m1 ≠ .zero →
    CValRtRel a va →
    CValRtRel (.pair m1 .zero a b) va
  | pairSnd {m2 : Mult} {a b : CVal} {vb : Value} :
    m2 ≠ .zero →
    CValRtRel b vb →
    CValRtRel (.pair .zero m2 a b) vb
  | pairZero {a b : CVal} :
    CValRtRel (.pair .zero .zero a b) .unit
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

public inductive CEvalList (prog : CProgram) (env : List CVal) :
    List Term → List CVal → Prop where
  | nil : CEvalList prog env [] []
  | cons {a : Term} {as : List Term} {ca : CVal} {cas : List CVal} :
    CEval prog env a ca → CEvalList prog env as cas →
    CEvalList prog env (a :: as) (ca :: cas)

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

public inductive CEvalApplyList (prog : CProgram) (env : List CVal) :
    CVal → List Term → CVal → Prop where
  | nil (c : CVal) : CEvalApplyList prog env c [] c
  | cons {cl : CClosure} {a : Term} {rest : List Term} {ca mid res : CVal} :
    CEval prog env a ca →
    CEval prog (ca :: cl.env) cl.body mid →
    CEvalApplyList prog env mid rest res →
    CEvalApplyList prog env (.lam cl) (a :: rest) res

public theorem ceval_collectAppSpine {prog : CProgram} {env : List CVal}
    {t : Term} {acc : List Term} {c res : CVal}
    (ht : CEval prog env t c)
    (hAcc : CEvalApplyList prog env c acc res) :
    ∃ headC, CEval prog env (collectAppSpine t acc).1 headC ∧
      CEvalApplyList prog env headC (collectAppSpine t acc).2 res := by
  induction t generalizing acc c with
  | app fn arg ihFn _ =>
    cases ht with
    | app hFn hArg hBody =>
      exact ihFn hFn (.cons hArg hBody hAcc)
  | ann inner _ ih =>
    cases ht with
    | ann hIn => exact ih hIn hAcc
  | _ => exact ⟨c, ht, hAcc⟩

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

public theorem eraseDefsAux_spec {prog : CProgram} {idx : Nat}
    {acc funcs : Array RFunc}
    (hLe : idx ≤ prog.defs.size)
    (hLen : acc.size = idx)
    (hPrev : ∀ j (hj : j < idx) (hd : j < prog.defs.size),
      ∃ mask rBody,
        buildParamMask prog.caps (prog.defs[j]'hd).params = .ok mask ∧
        eraseExpr prog j mask (prog.defs[j]'hd).body = .ok rBody ∧
        acc[j]'(by omega) =
          { arity := (mask.filter _root_.id).length, body := rBody })
    (hAux : eraseDefsAux prog idx acc = .ok funcs) :
    ∃ hSize : funcs.size = prog.defs.size,
      ∀ j (hj : j < prog.defs.size),
        ∃ mask rBody,
          buildParamMask prog.caps (prog.defs[j]'hj).params = .ok mask ∧
          eraseExpr prog j mask (prog.defs[j]'hj).body = .ok rBody ∧
          funcs[j]'(hSize.symm ▸ hj) =
            { arity := (mask.filter _root_.id).length, body := rBody } := by
  unfold eraseDefsAux at hAux
  split at hAux
  · rename_i hLt
    obtain ⟨rf, hDef, hRest⟩ := except_bind_ok hAux
    unfold eraseDef at hDef
    obtain ⟨mask, hMask, hDef2⟩ := except_bind_ok hDef
    obtain ⟨rBody, hBody, hOk⟩ := except_bind_ok hDef2
    cases hOk
    let newFn : RFunc := { arity := (mask.filter _root_.id).length, body :=
      rBody }
    have hSizePush : (acc.push newFn).size = idx + 1 := by simp [hLen]
    refine eraseDefsAux_spec (by omega) hSizePush ?_ hRest
    intro j hj hd
    by_cases hEq : j = idx
    · subst hEq
      refine ⟨mask, rBody, hMask, hBody, ?_⟩
      simp [Array.getElem_push, hLen, newFn]
    · have hj' : j < idx := by omega
      obtain ⟨m, rb, hm, hrb, hAcc⟩ := hPrev j hj' hd
      refine ⟨m, rb, hm, hrb, ?_⟩
      rw [Array.getElem_push_lt (by omega)]
      exact hAcc
  · rename_i hNotLt
    cases hAux
    have hEqSize : acc.size = prog.defs.size := by omega
    refine ⟨hEqSize, fun j hj => ?_⟩
    exact hPrev j (by omega) hj
termination_by prog.defs.size - idx

public theorem eraseProgram_defs_spec {prog : CProgram} {rProg : RProgram}
    (hErase : eraseProgram prog = .ok rProg) :
    rProg.mainId = prog.mainId ∧
    ∃ hSize : rProg.funcs.size = prog.defs.size,
      ∀ j (hj : j < prog.defs.size),
        ∃ mask rBody,
          buildParamMask prog.caps (prog.defs[j]'hj).params = .ok mask ∧
          eraseExpr prog j mask (prog.defs[j]'hj).body = .ok rBody ∧
          rProg.funcs[j]'(hSize.symm ▸ hj) =
            { arity := (mask.filter _root_.id).length, body := rBody } := by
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
      · obtain ⟨funcs, hAux, hOk⟩ := except_bind_ok h1
        cases hOk
        obtain ⟨hSize, hSpec⟩ :=
          eraseDefsAux_spec (idx := 0) (acc := #[]) (Nat.zero_le _) rfl
            (fun j hj => by omega) hAux
        exact ⟨rfl, hSize, hSpec⟩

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

public theorem evalArgs_of_listRel {rProg : RProgram} {bound : Nat}
    {rEnv : List Value} {rArgs : List RExpr} {rVals : List Value}
    (h : ListRel (fun e rv =>
      Fun.Runtime.evalExpr rProg bound rEnv e = .ok rv) rArgs rVals) :
    Fun.Runtime.evalArgs rProg bound rEnv rArgs = .ok rVals := by
  induction h with
  | nil => simp [Fun.Runtime.evalArgs]
  | cons hHead _ ih =>
    simp [Fun.Runtime.evalArgs, Bind.bind, Except.bind, hHead, ih]

public theorem mult_beq_zero_iff {m : Mult} :
    (m == .zero) = true ↔ m = .zero := by
  cases m <;> simp [BEq.beq]

public theorem mult_bne_zero_iff {m : Mult} :
    (m != .zero) = true ↔ m ≠ .zero := by
  cases m <;> simp [bne, BEq.beq]

mutual
  /-- Standalone operational erasure simulation: any closed `CEval` derivation
      whose term erases cleanly evaluates without trapping under both
      `Fun.Runtime.evalExpr` and CEK `Steps`, preserving `CValRtRel`. -/
  public theorem ceval_implies_runtime_eval {prog : CProgram}
      {rProg : RProgram} (hErase : eraseProgram prog = .ok rProg)
      (bound : Nat) {mask : List Bool} {cEnv : List CVal} {rEnv : List Value}
      {t : Term} {c : CVal} {rExpr : RExpr}
      (hEnv : EnvRtRel mask cEnv rEnv)
      (hCEval : CEval prog cEnv t c)
      (hEr : eraseExpr prog bound mask t = .ok rExpr) :
      ∃ rv, CValRtRel c rv ∧
        Fun.Runtime.evalExpr rProg bound rEnv rExpr = .ok rv ∧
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
        exact ⟨rv, hRel, by simp [Fun.Runtime.evalExpr, hLook],
          fun _ => Steps.single (.var hLook)⟩
    | .letIn mult ty val body =>
      subst hT
      cases hCEval with
      | letIn hVal hBody =>
        unfold eraseExpr at hEr
        obtain ⟨erased, _, hIf⟩ := except_bind_ok hEr
        cases erased with
        | true =>
          simp only [↓reduceIte] at hIf
          exact ceval_implies_runtime_eval hErase bound (.skip hEnv) hBody hIf
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hIf
          obtain ⟨rVal, hValEr, hRest⟩ := except_bind_ok hIf
          obtain ⟨rBody, hBodyEr, hOk⟩ := except_bind_ok hRest
          cases hOk
          obtain ⟨rv, hRelV, hEvV, hStV⟩ :=
            ceval_implies_runtime_eval hErase bound hEnv hVal hValEr
          obtain ⟨rb, hRelB, hEvB, hStB⟩ :=
            ceval_implies_runtime_eval hErase bound (.keep hRelV hEnv)
              hBody hBodyEr
          refine ⟨rb, hRelB,
            by simp [Fun.Runtime.evalExpr, Bind.bind, Except.bind, hEvV, hEvB],
            fun k => .step .letIn ((hStV _).trans (.step .retLetBody (hStB k)))⟩
    | .intLit v =>
      subst hT
      cases hCEval
      simp only [eraseExpr, Except.ok.injEq] at hEr
      subst hEr
      exact ⟨.int v, .int v, by simp [Fun.Runtime.evalExpr],
        fun _ => Steps.single (.int)⟩
    | .unitLit =>
      subst hT
      cases hCEval
      simp only [eraseExpr, Except.ok.injEq] at hEr
      subst hEr
      exact ⟨.unit, .unit, by simp [Fun.Runtime.evalExpr],
        fun _ => Steps.single .unit⟩
    | .boolLit b =>
      subst hT
      cases hCEval
      simp only [eraseExpr, Except.ok.injEq] at hEr
      subst hEr
      exact ⟨.bool b, .bool b, by simp [Fun.Runtime.evalExpr],
        fun _ => Steps.single .bool⟩
    | .unitRec m scrut body =>
      subst hT
      cases hCEval with
      | unitRec hS hB =>
        unfold eraseExpr at hEr
        obtain ⟨rs, hSEr, hRest⟩ := except_bind_ok hEr
        obtain ⟨rb, hBEr, hOk⟩ := except_bind_ok hRest
        cases hOk
        obtain ⟨rvs, _, hEvS, hStS⟩ :=
          ceval_implies_runtime_eval hErase bound hEnv hS hSEr
        obtain ⟨rvb, hRelB, hEvB, hStB⟩ :=
          ceval_implies_runtime_eval hErase bound hEnv hB hBEr
        refine ⟨rvb, hRelB,
          by simp [Fun.Runtime.evalExpr, Bind.bind, Except.bind, hEvS, hEvB],
          fun k => .step .seq ((hStS _).trans (.step .retSeq (hStB k)))⟩
    | .boolRec m scrut tBr eBr =>
      subst hT
      unfold eraseExpr at hEr
      obtain ⟨rc, hCEr, h1⟩ := except_bind_ok hEr
      obtain ⟨rt, hTEr, h2⟩ := except_bind_ok h1
      obtain ⟨re, hEEr, hOk⟩ := except_bind_ok h2
      cases hOk
      cases hCEval with
      | boolRecTrue hS hT =>
        obtain ⟨rvc, hRelC, hEvC, hStC⟩ :=
          ceval_implies_runtime_eval hErase bound hEnv hS hCEr
        cases hRelC
        obtain ⟨rvt, hRelT, hEvT, hStT⟩ :=
          ceval_implies_runtime_eval hErase bound (.skip hEnv) hT hTEr
        refine ⟨rvt, hRelT,
          by simp [Fun.Runtime.evalExpr, Bind.bind, Except.bind, hEvC, hEvT],
          fun k => .step .ifElse ((hStC _).trans (.step .retIfTrue (hStT k)))⟩
      | boolRecFalse hS hE =>
        obtain ⟨rvc, hRelC, hEvC, hStC⟩ :=
          ceval_implies_runtime_eval hErase bound hEnv hS hCEr
        cases hRelC
        obtain ⟨rve, hRelE, hEvE, hStE⟩ :=
          ceval_implies_runtime_eval hErase bound (.skip hEnv) hE hEEr
        refine ⟨rve, hRelE,
          by simp [Fun.Runtime.evalExpr, Bind.bind, Except.bind, hEvC, hEvE],
          fun k => .step .ifElse ((hStC _).trans (.step .retIfFalse (hStE k)))⟩
    | .ann inner _ =>
      subst hT
      cases hCEval with
      | ann hIn =>
        unfold eraseExpr at hEr
        exact ceval_implies_runtime_eval hErase bound hEnv hIn hEr
    | .primBin op ty l r =>
      subst hT
      cases hCEval with
      | @primBin _ _ _ _ _ lv rv hlTy hrTy hL hR =>
        unfold eraseExpr at hEr
        obtain ⟨rl, hLEr, hRest⟩ := except_bind_ok hEr
        obtain ⟨rr, hREr, hOk⟩ := except_bind_ok hRest
        cases hOk
        obtain ⟨rvl, hRelL, hEvL, hStL⟩ :=
          ceval_implies_runtime_eval hErase bound hEnv hL hLEr
        obtain ⟨rvr, hRelR, hEvR, hStR⟩ :=
          ceval_implies_runtime_eval hErase bound hEnv hR hREr
        cases hRelL; cases hRelR
        have hTy : lv.ty = rv.ty := hlTy.trans hrTy.symm
        cases op with
        | wrappingAdd =>
          have hAdd := IntVal.wrappingAdd?_eq_some hTy
          rw [evalPureCVal_wrappingAdd_eq hAdd]
          refine ⟨.int _, .int _,
            by simp [Fun.Runtime.evalExpr, Bind.bind, Except.bind,
              eraseBinOp, hEvL, hEvR, hAdd],
            fun k => .step .bin ((hStL _).trans (.step .retBinLeft
              ((hStR _).trans (Steps.single (.retBinWrappingAdd hAdd)))))⟩
        | wrappingSub =>
          have hSub := IntVal.wrappingSub?_eq_some hTy
          rw [evalPureCVal_wrappingSub_eq hSub]
          refine ⟨.int _, .int _,
            by simp [Fun.Runtime.evalExpr, Bind.bind, Except.bind,
              eraseBinOp, hEvL, hEvR, hSub],
            fun k => .step .bin ((hStL _).trans (.step .retBinLeft
              ((hStR _).trans (Steps.single (.retBinWrappingSub hSub)))))⟩
        | wrappingMul =>
          have hMul := IntVal.wrappingMul?_eq_some hTy
          rw [evalPureCVal_wrappingMul_eq hMul]
          refine ⟨.int _, .int _,
            by simp [Fun.Runtime.evalExpr, Bind.bind, Except.bind,
              eraseBinOp, hEvL, hEvR, hMul],
            fun k => .step .bin ((hStL _).trans (.step .retBinLeft
              ((hStR _).trans (Steps.single (.retBinWrappingMul hMul)))))⟩
        | eq =>
          have hEq := IntVal.eq?_eq_some hTy
          rw [evalPureCVal_eq_eq hEq]
          refine ⟨.bool _, .bool _,
            by simp [Fun.Runtime.evalExpr, Bind.bind, Except.bind,
              eraseBinOp, hEvL, hEvR, hEq],
            fun k => .step .bin ((hStL _).trans (.step .retBinLeft
              ((hStR _).trans (Steps.single (.retBinEq hEq)))))⟩
        | ne =>
          have hNe := IntVal.ne?_eq_some hTy
          rw [evalPureCVal_ne_eq hNe]
          refine ⟨.bool _, .bool _,
            by simp [Fun.Runtime.evalExpr, Bind.bind, Except.bind,
              eraseBinOp, hEvL, hEvR, hNe],
            fun k => .step .bin ((hStL _).trans (.step .retBinLeft
              ((hStR _).trans (Steps.single (.retBinNe hNe)))))⟩
        | lt =>
          have hLt := IntVal.lt?_eq_some hTy
          rw [evalPureCVal_lt_eq hLt]
          refine ⟨.bool _, .bool _,
            by simp [Fun.Runtime.evalExpr, Bind.bind, Except.bind,
              eraseBinOp, hEvL, hEvR, hLt],
            fun k => .step .bin ((hStL _).trans (.step .retBinLeft
              ((hStR _).trans (Steps.single (.retBinLt hLt)))))⟩
        | le =>
          have hLe := IntVal.le?_eq_some hTy
          rw [evalPureCVal_le_eq hLe]
          refine ⟨.bool _, .bool _,
            by simp [Fun.Runtime.evalExpr, Bind.bind, Except.bind,
              eraseBinOp, hEvL, hEvR, hLe],
            fun k => .step .bin ((hStL _).trans (.step .retBinLeft
              ((hStR _).trans (Steps.single (.retBinLe hLe)))))⟩
    | .divUnchecked op ty l r nz noOv =>
      subst hT
      cases hCEval with
      | @divUnchecked _ _ _ _ _ _ _ a b q ha hb hNz hNoOv hDiv hL hR =>
        unfold eraseExpr at hEr
        obtain ⟨rl, hLEr, hRest⟩ := except_bind_ok hEr
        obtain ⟨rr, hREr, hOk⟩ := except_bind_ok hRest
        cases hOk
        obtain ⟨rvl, hRelL, hEvL, hStL⟩ :=
          ceval_implies_runtime_eval hErase bound hEnv hL hLEr
        obtain ⟨rvr, hRelR, hEvR, hStR⟩ :=
          ceval_implies_runtime_eval hErase bound hEnv hR hREr
        cases hRelL; cases hRelR
        have hTy : a.ty = b.ty := ha.trans hb.symm
        have hNz' : ¬ b.isZero = true := by simp [hNz]
        have hNoOv' : ¬ IntVal.isDivOverflow a b = true := by simp [hNoOv]
        cases op with
        | div =>
          simp only [evalCoreDivOp] at hDiv
          refine ⟨.int q, .int q,
            by simp [Fun.Runtime.evalExpr, Bind.bind, Except.bind, eraseDivOp,
              evalDivRem, hEvL, hEvR, hTy, hNz, hNoOv, hDiv],
            fun k => .step .bin ((hStL _).trans (.step .retBinLeft
              ((hStR _).trans (Steps.single
                (.retBinDivUncheckedOk hTy hNz' hNoOv' hDiv)))))⟩
        | rem =>
          simp only [evalCoreDivOp] at hDiv
          refine ⟨.int q, .int q,
            by simp [Fun.Runtime.evalExpr, Bind.bind, Except.bind, eraseDivOp,
              evalDivRem, hEvL, hEvR, hTy, hNz, hNoOv, hDiv],
            fun k => .step .bin ((hStL _).trans (.step .retBinLeft
              ((hStR _).trans (Steps.single
                (.retBinRemUncheckedOk hTy hNz' hNoOv' hDiv)))))⟩
    | .pair m1 m2 a b =>
      subst hT
      cases hCEval with
      | pair hA hB =>
        unfold eraseExpr at hEr
        by_cases hm1 : m1 = .zero <;> by_cases hm2 : m2 = .zero
        · subst hm1; subst hm2
          simp [bne, BEq.beq] at hEr
          subst hEr
          exact ⟨.unit, .pairZero, by simp [Fun.Runtime.evalExpr],
            fun _ => Steps.single .unit⟩
        · subst hm1
          have hne2 : (m2 != .zero) = true := by
            cases m2 <;> simp_all [bne, BEq.beq]
          simp [hne2] at hEr
          obtain ⟨rvb, hRelB, hEvB, hStB⟩ :=
            ceval_implies_runtime_eval hErase bound hEnv hB hEr
          exact ⟨rvb, .pairSnd hm2 hRelB, hEvB, hStB⟩
        · subst hm2
          have hne1 : (m1 != .zero) = true := by
            cases m1 <;> simp_all [bne, BEq.beq]
          simp [hne1] at hEr
          obtain ⟨rva, hRelA, hEvA, hStA⟩ :=
            ceval_implies_runtime_eval hErase bound hEnv hA hEr
          exact ⟨rva, .pairFst hm1 hRelA, hEvA, hStA⟩
        · have hne1 : (m1 != .zero) = true := by
            cases m1 <;> simp_all [bne, BEq.beq]
          have hne2 : (m2 != .zero) = true := by
            cases m2 <;> simp_all [bne, BEq.beq]
          simp [hne1, hne2] at hEr
          obtain ⟨ra, hAEr, hRest⟩ := except_bind_ok hEr
          obtain ⟨rb, hBEr, hOk⟩ := except_bind_ok hRest
          cases hOk
          obtain ⟨rva, hRelA, hEvA, hStA⟩ :=
            ceval_implies_runtime_eval hErase bound hEnv hA hAEr
          obtain ⟨rvb, hRelB, hEvB, hStB⟩ :=
            ceval_implies_runtime_eval hErase bound hEnv hB hBEr
          refine ⟨.pair rva rvb, .pairBoth hm1 hm2 hRelA hRelB,
            by simp [Fun.Runtime.evalExpr, Bind.bind, Except.bind, hEvA, hEvB],
            fun k => .step .pair ((hStA _).trans (.step .retPairLeft
              ((hStB _).trans (Steps.single .retPairRight))))⟩
    | .fst m1 m2 p =>
      subst hT
      cases hCEval with
      | fst hP =>
        unfold eraseExpr at hEr
        by_cases hm1 : m1 = .zero
        · subst hm1; simp [BEq.beq] at hEr
        · have hne1 : (m1 == .zero) = false := by
            cases m1 <;> simp_all [BEq.beq]
          by_cases hm2 : m2 = .zero
          · subst hm2
            simp [hne1] at hEr
            obtain ⟨rvp, hRelP, hEvP, hStP⟩ :=
              ceval_implies_runtime_eval hErase bound hEnv hP hEr
            cases hRelP with
            | pairBoth _ hNotZ => exact absurd rfl hNotZ
            | pairFst _ hRelA => exact ⟨rvp, hRelA, hEvP, hStP⟩
            | pairSnd _ _ => exact absurd rfl hm1
            | pairZero => exact absurd rfl hm1
          · have hne2 : (m2 == .zero) = false := by
              cases m2 <;> simp_all [BEq.beq]
            simp [hne1, hne2] at hEr
            obtain ⟨rp, hPEr, hOk⟩ := except_bind_ok hEr
            cases hOk
            obtain ⟨rvp, hRelP, hEvP, hStP⟩ :=
              ceval_implies_runtime_eval hErase bound hEnv hP hPEr
            cases hRelP with
            | pairBoth _ _ hRelA _ =>
              refine ⟨_, hRelA,
                by simp [Fun.Runtime.evalExpr, Bind.bind, Except.bind, hEvP],
                fun k => .step .fst ((hStP _).trans (Steps.single .retFst))⟩
            | pairFst _ _ => exact absurd rfl hm2
            | pairSnd _ _ => exact absurd rfl hm1
            | pairZero => exact absurd rfl hm1
    | .snd m1 m2 p =>
      subst hT
      cases hCEval with
      | snd hP =>
        unfold eraseExpr at hEr
        by_cases hm2 : m2 = .zero
        · subst hm2; simp [BEq.beq] at hEr
        · have hne2 : (m2 == .zero) = false := by
            cases m2 <;> simp_all [BEq.beq]
          by_cases hm1 : m1 = .zero
          · subst hm1
            simp [hne2] at hEr
            obtain ⟨rvp, hRelP, hEvP, hStP⟩ :=
              ceval_implies_runtime_eval hErase bound hEnv hP hEr
            cases hRelP with
            | pairBoth hNotZ _ => exact absurd rfl hNotZ
            | pairSnd _ hRelB => exact ⟨rvp, hRelB, hEvP, hStP⟩
            | pairFst _ _ => exact absurd rfl hm2
            | pairZero => exact absurd rfl hm2
          · have hne1 : (m1 == .zero) = false := by
              cases m1 <;> simp_all [BEq.beq]
            simp [hne1, hne2] at hEr
            obtain ⟨rp, hPEr, hOk⟩ := except_bind_ok hEr
            cases hOk
            obtain ⟨rvp, hRelP, hEvP, hStP⟩ :=
              ceval_implies_runtime_eval hErase bound hEnv hP hPEr
            cases hRelP with
            | pairBoth _ _ _ hRelB =>
              refine ⟨_, hRelB,
                by simp [Fun.Runtime.evalExpr, Bind.bind, Except.bind, hEvP],
                fun k => .step .snd ((hStP _).trans (Steps.single .retSnd))⟩
            | pairFst _ _ => exact absurd rfl hm2
            | pairSnd _ _ => exact absurd rfl hm1
            | pairZero => exact absurd rfl hm2
    | .lift v =>
      subst hT
      cases hCEval with
      | lift hV =>
        unfold eraseExpr at hEr
        obtain ⟨rv, hRel, hEv, hSt⟩ :=
          ceval_implies_runtime_eval hErase bound hEnv hV hEr
        exact ⟨rv, .lift hRel, hEv, hSt⟩
    | .lower v =>
      subst hT
      cases hCEval with
      | lower hV =>
        unfold eraseExpr at hEr
        obtain ⟨rv, hRel, hEv, hSt⟩ :=
          ceval_implies_runtime_eval hErase bound hEnv hV hEr
        cases hRel with
        | lift hInner => exact ⟨rv, hInner, hEv, hSt⟩
    | .defRef id =>
      subst hT
      cases hCEval with
      | @defRef _ _ d _ hDef _ hBody =>
        unfold eraseExpr at hEr
        simp only [hDef] at hEr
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
            obtain ⟨_, hSize, hSpec⟩ := eraseProgram_defs_spec hErase
            obtain ⟨dMask, rBody, hMask, hBodyEr, hFuncEq⟩ := hSpec id hIdSize
            have hDefEq : prog.defs[id]'hIdSize = d :=
              Option.some.inj (by rw [← Array.getElem?_eq_getElem hIdSize,
                hDef])
            rw [hDefEq] at hMask hBodyEr
            rw [hParamsNil] at hMask
            simp only [buildParamMask, buildParamMaskAux,
              Except.ok.injEq] at hMask
            subst hMask
            simp only [hParamsNil, List.length_nil, wrapLams] at hBody
            obtain ⟨rv, hRel, hEvB, hStB⟩ :=
              ceval_implies_runtime_eval hErase id .nil hBody hBodyEr
            have hFuncLt : id < rProg.funcs.size := by omega
            refine ⟨rv, hRel, ?_, ?_⟩
            · simp only [Fun.Runtime.evalExpr, hIdLt, hFuncLt, ↓reduceDIte,
                Bind.bind, Except.bind, Fun.Runtime.evalArgs, hFuncEq]
              simpa using hEvB
            · intro k
              refine .step (.callEmpty hFuncLt (by simp [hFuncEq])) ?_
              simpa [hFuncEq] using hStB k
          · cases hEr
        · cases hEr
    | .app fn arg =>
      subst hT
      have hSpineBound : 2 * sumTermSize (collectAppSpine fn [arg]).2 + 1 <
          2 * termSize (.app fn arg) := by
        have hb := collectAppSpine_bound fn [arg]
        simp only [sumTermSize, termSize] at hb ⊢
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
          simp only [hDef] at hEr
          split at hEr
          · rename_i hIdLt
            split at hEr
            · rename_i hArityEq
              obtain ⟨rArgs, hArgsEr, hOk⟩ := except_bind_ok hEr
              cases hOk
              have hLenEq : sp.2.length = d.params.length := eq_of_beq hArityEq
              obtain ⟨headC, hHeadEv, hAppList⟩ :=
                ceval_collectAppSpine hCEval (.nil c)
              simp only [collectAppSpine, hSp, hHead] at hHeadEv hAppList
              cases hHeadEv with
              | defRef hDef2 _ hWrap =>
                have hdEq := Option.some.inj (hDef.symm.trans hDef2)
                subst hdEq
                obtain ⟨cArgs, hCArgs, hDefBody⟩ :=
                  ceval_wrapLams_apply hLenEq hWrap hAppList
                have hIdSize : id < prog.defs.size := by
                  cases h : decide (id < prog.defs.size) with
                  | true => exact of_decide_eq_true h
                  | false =>
                    have hGe : prog.defs.size ≤ id :=
                      Nat.le_of_not_lt (of_decide_eq_false h)
                    simp [Array.getElem?_eq_none hGe] at hDef
                obtain ⟨_, hSize, hSpec⟩ := eraseProgram_defs_spec hErase
                obtain ⟨dMask, rBody, hMask, hBodyEr, hFuncEq⟩ :=
                  hSpec id hIdSize
                have hDefEq : prog.defs[id]'hIdSize = d :=
                  Option.some.inj
                    (by rw [← Array.getElem?_eq_getElem hIdSize, hDef])
                rw [hDefEq] at hMask hBodyEr
                obtain ⟨rVals, hCallEnv, hEvalArgs, hStepsArgs⟩ :=
                  ceval_eraseCallArgs hErase bound hEnv .nil hCArgs hMask
                    hArgsEr
                simp only [List.append_nil] at hCallEnv hDefBody
                obtain ⟨rv, hRel, hEvBody, hStBody⟩ :=
                  ceval_implies_runtime_eval hErase id hCallEnv hDefBody hBodyEr
                have hFuncLt : id < rProg.funcs.size := by omega
                have hRValLen :
                    rVals.length = (rProg.funcs[id]'hFuncLt).arity := by
                  have hRev := hCallEnv.length_eq
                  simp only [List.length_reverse] at hRev
                  simpa [hFuncEq] using hRev
                refine ⟨rv, hRel, ?_, ?_⟩
                · have hEvArgs := evalArgs_of_listRel hEvalArgs
                  unfold Fun.Runtime.evalExpr
                  simp only [hIdLt, hFuncLt, ↓reduceDIte, Bind.bind,
                    Except.bind, hEvArgs, hRValLen, beq_self_eq_true,
                      ↓reduceIte]
                  simpa [hFuncEq] using hEvBody
                · intro k
                  refine (steps_call hFuncLt hRValLen hStepsArgs).trans ?_
                  simpa [hFuncEq] using hStBody k
            · cases hEr
          · cases hEr
      | _ =>
        rw [hHead] at hEr
        cases hEr
    | .neverRec _ _ | .trapAbort _ _ | .falseElim _ =>
      subst hT; cases hCEval
    | .space _ | .cap | .intTy _ | .unitTy | .boolTy | .neverTy | .capRef _
    | .pi _ _ _ _ | .lam _ | .sigma _ _ _ _ | .liftTy _ _
    | .prop | .isTrue _ | .trueIntro =>
      subst hT; unfold eraseExpr at hEr; cases hEr
  termination_by (bound, 2 * termSize t)
  decreasing_by
    all_goals
      first
      | (left; omega)
      | (right; simp only [termSize]; omega)
      | (right; omega)

  public theorem ceval_eraseCallArgs {prog : CProgram} {rProg : RProgram}
      (hErase : eraseProgram prog = .ok rProg)
      (bound : Nat) {mask maskAcc fullMask : List Bool}
      {cEnv cAcc : List CVal} {rEnv rAcc : List Value}
      {params : List CParam} {args : List Term} {cArgs : List CVal}
      {rArgs : List RExpr}
      (hEnv : EnvRtRel mask cEnv rEnv)
      (hAcc : EnvRtRel maskAcc cAcc rAcc)
      (hCArgs : CEvalList prog cEnv args cArgs)
      (hMask : buildParamMaskAux prog.caps params maskAcc = .ok fullMask)
      (hEr : eraseCallArgs prog bound mask params args = .ok rArgs) :
      ∃ rVals : List Value,
        EnvRtRel fullMask (cArgs.reverse ++ cAcc) (rVals.reverse ++ rAcc) ∧
        ListRel (fun e rv =>
          Fun.Runtime.evalExpr rProg bound rEnv e = .ok rv) rArgs rVals ∧
        ListRel (fun e rv =>
          ∀ k, Steps rProg (.eval rEnv e k) (.ret rv k)) rArgs rVals := by
    match params, args with
    | [], [] =>
      cases hCArgs
      simp only [buildParamMaskAux, Except.ok.injEq] at hMask
      subst hMask
      simp only [eraseCallArgs, Except.ok.injEq] at hEr
      subst hEr
      exact ⟨[], by simpa using hAcc, .nil, .nil⟩
    | p :: ps, a :: as =>
      have _hPos : 0 < termSize a := termSize_pos a
      cases hCArgs with
      | cons hA hRest =>
        unfold buildParamMaskAux at hMask
        obtain ⟨er1, hChk1, hMaskRest⟩ := except_bind_ok hMask
        unfold eraseCallArgs at hEr
        obtain ⟨er2, hChk2, hErRest⟩ := except_bind_ok hEr
        have hErEq : er1 = er2 := Except.ok.inj (hChk1.symm.trans hChk2)
        subst hErEq
        cases er1 with
        | true =>
          simp only [↓reduceIte] at hErRest
          simp only [Bool.not_true] at hMaskRest
          obtain ⟨rVals, hEnvOut, hEvs, hSts⟩ :=
            ceval_eraseCallArgs hErase bound hEnv (.skip hAcc)
              hRest hMaskRest hErRest
          exact ⟨rVals, by simpa [List.reverse_cons,
            List.append_assoc] using hEnvOut,
            hEvs, hSts⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hErRest
          simp only [Bool.not_false] at hMaskRest
          obtain ⟨ra, hAEr, hRest1⟩ := except_bind_ok hErRest
          obtain ⟨rRest, hRestEr, hOk⟩ := except_bind_ok hRest1
          cases hOk
          obtain ⟨rv, hRel, hEvA, hStA⟩ :=
            ceval_implies_runtime_eval hErase bound hEnv hA hAEr
          obtain ⟨rVals, hEnvOut, hEvs, hSts⟩ :=
            ceval_eraseCallArgs hErase bound hEnv (.keep hRel hAcc)
              hRest hMaskRest hRestEr
          exact ⟨rv :: rVals,
            by simpa [List.reverse_cons, List.append_assoc] using hEnvOut,
            .cons hEvA hEvs, .cons hStA hSts⟩
    | [], _ :: _ | _ :: _, [] =>
      unfold eraseCallArgs at hEr; cases hEr
  termination_by (bound, 2 * sumTermSize args + 1)
  decreasing_by
    all_goals
      (try simp only [sumTermSize] at *)
      right; omega
end

/-- Closed `CEval` on a zero-parameter `main` body implies runtime evaluation
    succeeds without trapping in both `Fun.Runtime.eval` and CEK `Steps`. -/
public theorem ceval_main_trap_freedom {prog : CProgram} {rProg : RProgram}
    {mainDef : CDef} {c : CVal}
    (hErase : eraseProgram prog = .ok rProg)
    (hMainDef : prog.defs[prog.mainId]? = some mainDef)
    (hMainParams : mainDef.params = [])
    (hCEval : CEval prog [] mainDef.body c) :
    (∃ v, Fun.Runtime.eval rProg = .ok v) ∧
      (∀ t : Trap,
        ¬ Steps rProg (initState rProg (eraseProgram_main_lt hErase))
          (finalState (.error t))) := by
  have hMainLt := eraseProgram_main_lt hErase
  obtain ⟨hMainId, hSize, hSpec⟩ := eraseProgram_defs_spec hErase
  have hMainDefLt : prog.mainId < prog.defs.size := by omega
  obtain ⟨mainMask, rBody, hMask, hBodyEr, hFuncEq⟩ :=
    hSpec prog.mainId hMainDefLt
  have hDefEq : prog.defs[prog.mainId]'hMainDefLt = mainDef :=
    Option.some.inj (by rw [← Array.getElem?_eq_getElem hMainDefLt, hMainDef])
  rw [hDefEq] at hMask hBodyEr
  rw [hMainParams] at hMask
  simp only [buildParamMask, buildParamMaskAux, Except.ok.injEq] at hMask
  subst hMask
  obtain ⟨rv, _, hEv, hSt⟩ :=
    ceval_implies_runtime_eval hErase prog.mainId .nil hCEval hBodyEr
  have hEvalOk : Fun.Runtime.eval rProg = .ok rv := by
    unfold Fun.Runtime.eval
    simp only [hMainLt, ↓reduceDIte]
    have hBodyEq : (rProg.funcs[rProg.mainId]'hMainLt).body = rBody := by
      simp [hMainId, hFuncEq]
    rw [hBodyEq, hMainId]
    exact hEv
  have hStepsOk : Steps rProg (initState rProg hMainLt) (finalState (.ok rv)) :=
    by
    have hBodyEq : (rProg.funcs[rProg.mainId]'hMainLt).body = rBody := by
      simp [hMainId, hFuncEq]
    simpa [initState, finalState, hBodyEq] using hSt []
  refine ⟨⟨rv, hEvalOk⟩, fun t hTrap => ?_⟩
  have hEq := steps_deterministic_final hStepsOk hTrap
  cases hEq

/-! ## NbE `eval` Agreement with `CEval` -/

mutual
  /-- Determinism of `EvalVal` under a fixed ground level assignment `γ`. -/
  public theorem evalVal_det {prog : CProgram} {γ : Nat → CVal} {v : Val}
      {c1 c2 : CVal} (h1 : EvalVal prog γ v c1) (h2 : EvalVal prog γ v c2) :
      c1 = c2 := by
    cases h1 with
    | space | intTy | unitTy | unitLit | boolTy | boolLit | neverTy | prop
    | trueIntro | intLit =>
      cases h2; rfl
    | pi hDom1 hEnv1 =>
      cases h2 with
      | pi hDom2 hEnv2 =>
        rw [evalVal_det hDom1 hDom2, evalValList_det hEnv1 hEnv2]
    | lam hEnv1 =>
      cases h2 with
      | lam hEnv2 => rw [evalValList_det hEnv1 hEnv2]
    | sigma hF1 hEnv1 =>
      cases h2 with
      | sigma hF2 hEnv2 =>
        rw [evalVal_det hF1 hF2, evalValList_det hEnv1 hEnv2]
    | pair hA1 hB1 =>
      cases h2 with
      | pair hA2 hB2 => rw [evalVal_det hA1 hA2, evalVal_det hB1 hB2]
    | liftTy hT1 =>
      cases h2 with
      | liftTy hT2 => rw [evalVal_det hT1 hT2]
    | lift hV1 =>
      cases h2 with
      | lift hV2 => rw [evalVal_det hV1 hV2]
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
    | fst hP1 =>
      cases h2 with
      | fst hP2 => exact (CVal.pair.inj (evalNeu_det hP1 hP2)).2.2.1
    | snd hP1 =>
      cases h2 with
      | snd hP2 => exact (CVal.pair.inj (evalNeu_det hP1 hP2)).2.2.2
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

public theorem fstVal_sound_cval {prog : CProgram} {γ : Nat → CVal}
    {m1 m2 : Mult} {pv v : Val} {ca cb : CVal}
    (hFst : fstVal m1 m2 pv = .ok v)
    (hEv : EvalVal prog γ pv (.pair m1 m2 ca cb)) :
    EvalVal prog γ v ca := by
  cases pv with
  | pair m1' m2' a b =>
    simp only [fstVal, Except.ok.injEq] at hFst
    subst hFst
    cases hEv with
    | pair hA _ => exact hA
  | neu n =>
    simp only [fstVal, Except.ok.injEq] at hFst
    subst hFst
    cases hEv with
    | neu hN => exact .neu (.fst hN)
  | _ => simp [fstVal] at hFst

public theorem sndVal_sound_cval {prog : CProgram} {γ : Nat → CVal}
    {m1 m2 : Mult} {pv v : Val} {ca cb : CVal}
    (hSnd : sndVal m1 m2 pv = .ok v)
    (hEv : EvalVal prog γ pv (.pair m1 m2 ca cb)) :
    EvalVal prog γ v cb := by
  cases pv with
  | pair m1' m2' a b =>
    simp only [sndVal, Except.ok.injEq] at hSnd
    subst hSnd
    cases hEv with
    | pair _ hB => exact hB
  | neu n =>
    simp only [sndVal, Except.ok.injEq] at hSnd
    subst hSnd
    cases hEv with
    | neu hN => exact .neu (.snd hN)
  | _ => simp [sndVal] at hSnd

public theorem lowerVal_sound_cval {prog : CProgram} {γ : Nat → CVal}
    {vv v : Val} {c : CVal}
    (hLow : lowerVal vv = .ok v)
    (hEv : EvalVal prog γ vv (.lift c)) :
    EvalVal prog γ v c := by
  cases vv with
  | lift inner =>
    simp only [lowerVal, Except.ok.injEq] at hLow
    subst hLow
    cases hEv with
    | lift hIn => exact hIn
  | neu n =>
    simp only [lowerVal, Except.ok.injEq] at hLow
    subst hLow
    cases hEv with
    | neu hN => exact .neu (.lower hN)
  | _ => simp [lowerVal] at hLow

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
      | letIn hVal hBody =>
        unfold Fun.Core.eval at hEval
        obtain ⟨valV, hValEv, hBodyEv⟩ := except_bind_ok hEval
        exact eval_sound_cval hBodyEv
          (.cons (eval_sound_cval hValEv hEnv hVal) hEnv) hBody
      | @primBin _ op ty l r lv rv hlTy hrTy hL hR =>
        unfold Fun.Core.eval at hEval
        obtain ⟨lV, hLEv, h1⟩ := except_bind_ok hEval
        obtain ⟨rV, hREv, h2⟩ := except_bind_ok h1
        have hEL := eval_sound_cval hLEv hEnv hL
        have hER := eval_sound_cval hREv hEnv hR
        cases h2
        cases lV <;> cases rV
        all_goals first
          | exact .neu (.primBin hlTy hrTy hEL hER)
          | skip
        cases hEL; cases hER
        have hTy : lv.ty = rv.ty := hlTy.trans hrTy.symm
        have hCond : (lv.ty == ty && rv.ty == ty) = true := by
          simp [hlTy, hrTy]
        simp only [evalPrimBin, hCond, ↓reduceIte]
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
      | @divUnchecked _ op ty l r nz noOv a b q ha hb hNz hNoOv hDiv hL hR =>
        unfold Fun.Core.eval at hEval
        obtain ⟨lV, hLEv, h1⟩ := except_bind_ok hEval
        obtain ⟨rV, hREv, h2⟩ := except_bind_ok h1
        obtain ⟨nzV, _, h3⟩ := except_bind_ok h2
        obtain ⟨novV, _, h4⟩ := except_bind_ok h3
        have hEL := eval_sound_cval hLEv hEnv hL
        have hER := eval_sound_cval hREv hEnv hR
        cases lV <;> cases rV
        all_goals first
          | (cases h4; exact .neu (.divUnchecked ha hb hNz hNoOv hDiv hEL hER))
          | skip
        cases hEL; cases hER
        have hCond : (a.ty == ty && b.ty == ty && !b.isZero &&
            !IntVal.isDivOverflow a b) = true := by
          simp [ha, hb, hNz, hNoOv]
        cases op <;> (
          simp only [evalCoreDivOp] at hDiv
          simp only [hCond, ↓reduceIte, hDiv, Except.ok.injEq] at h4
          subst h4
          exact .intLit q)
      | unitRec hS hB =>
        unfold Fun.Core.eval at hEval
        obtain ⟨sV, hSEv, h1⟩ := except_bind_ok hEval
        obtain ⟨bV, hBEv, h2⟩ := except_bind_ok h1
        have hES := eval_sound_cval hSEv hEnv hS
        have hEB := eval_sound_cval hBEv hEnv hB
        cases sV with
        | unitLit =>
          simp only [Except.ok.injEq] at h2; subst h2; exact hEB
        | neu n =>
          simp only [Except.ok.injEq] at h2; subst h2
          cases hES with
          | neu hN => exact .neu (.unitRec hN hEB)
        | _ => cases hES
      | @boolRecTrue _ m s tBr eBr _ hS hT =>
        unfold Fun.Core.eval at hEval
        obtain ⟨sV, hSEv, h1⟩ := except_bind_ok hEval
        have hES := eval_sound_cval hSEv hEnv hS
        cases sV with
        | boolLit b =>
          cases hES
          exact eval_sound_cval h1 (.cons .trueIntro hEnv) hT
        | neu n =>
          cases hES with
          | neu hN =>
            dsimp only at h1
            split at h1
            · cases h1
              cases hT
              simpa using evalVal_boolNotVal (.neu hN)
            · cases h1
              exact .neu (.boolRecTrue hN hEnv hT)
        | _ => cases hES
      | @boolRecFalse _ m s tBr eBr _ hS hE =>
        unfold Fun.Core.eval at hEval
        obtain ⟨sV, hSEv, h1⟩ := except_bind_ok hEval
        have hES := eval_sound_cval hSEv hEnv hS
        cases sV with
        | boolLit b =>
          cases hES
          exact eval_sound_cval h1 (.cons .trueIntro hEnv) hE
        | neu n =>
          cases hES with
          | neu hN =>
            dsimp only at h1
            split at h1
            · cases h1
              cases hE
              simpa using evalVal_boolNotVal (.neu hN)
            · cases h1
              exact .neu (.boolRecFalse hN hEnv hE)
        | _ => cases hES
      | ann hIn =>
        unfold Fun.Core.eval at hEval
        exact eval_sound_cval hEval hEnv hIn
      | sigma hA =>
        unfold Fun.Core.eval at hEval
        obtain ⟨aV, hAEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        exact .sigma (eval_sound_cval hAEv hEnv hA) hEnv
      | pair hA hB =>
        unfold Fun.Core.eval at hEval
        obtain ⟨aV, hAEv, h1⟩ := except_bind_ok hEval
        obtain ⟨bV, hBEv, hOk⟩ := except_bind_ok h1
        cases hOk
        exact .pair (eval_sound_cval hAEv hEnv hA)
          (eval_sound_cval hBEv hEnv hB)
      | fst hP =>
        unfold Fun.Core.eval at hEval
        obtain ⟨pV, hPEv, hFst⟩ := except_bind_ok hEval
        exact fstVal_sound_cval hFst (eval_sound_cval hPEv hEnv hP)
      | snd hP =>
        unfold Fun.Core.eval at hEval
        obtain ⟨pV, hPEv, hSnd⟩ := except_bind_ok hEval
        exact sndVal_sound_cval hSnd (eval_sound_cval hPEv hEnv hP)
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
      | isTrue hC =>
        unfold Fun.Core.eval at hEval
        obtain ⟨cV, hCEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        exact .isTrue (eval_sound_cval hCEv hEnv hC)
  termination_by (fuel, (0 : Nat))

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
    cases fnV with
    | lam cl' =>
      cases cl' with
      | mk clEnv clBody =>
        simp only [applyVal] at hApp
        cases hFn with
        | lam hClEnv =>
          exact applyClosure_sound_cval hApp hClEnv hArg hBody
    | neu n =>
      simp only [applyVal, Except.ok.injEq] at hApp
      subst hApp
      cases hFn with
      | neu hN => exact .neu (.app hN hArg hBody)
    | _ => cases hFn
  termination_by (fuel, (1 : Nat))
  decreasing_by
    all_goals
      simp_wf
      try omega
end


end Proof.Core
