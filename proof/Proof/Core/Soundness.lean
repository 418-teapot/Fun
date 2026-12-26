module

public import Fun.Core.Check
public import Proof.Core.Soundness.CEval
public import Proof.Core.Soundness.Universe
import Proof.Core.Lia
import Proof.Core.Soundness.Conv
import Proof.Core.Soundness.SemEval
import Proof.Core.Soundness.SpaceBound

namespace Proof.Core

open Fun.Common
open Fun.Core
open Fun.Lower
open Fun.Runtime
open Proof.Lower
open Proof.Runtime

noncomputable section

/-! ## Typechecker Soundness and End-to-End Trap-Freedom -/

private def sEnvVals {prog : CProgram} (sEnv : List (SemEntry prog)) :
    List (Σ T : SemTy prog, SemVal T) :=
  sEnv.map (fun e => ⟨e.ty, e.sv⟩)

private def SEnvValidStrict (prog : CProgram) (Δ : DefTable prog)
    (lvl : Nat) (ρ : Nat → SemEntry prog) (tyEnv : List Val) : Prop :=
  tyEnv.length = lvl ∧
  ∀ l, l < lvl → ∃ ty, lookupLevel tyEnv l = some ty ∧
    EvalTySem prog Δ lvl ρ ty (ρ l).ty

private theorem SEnvValidStrict.toSEnvValid {prog : CProgram}
    {Δ : DefTable prog} {lvl : Nat} {ρ : Nat → SemEntry prog}
    {tyEnv : List Val} (h : SEnvValidStrict prog Δ lvl ρ tyEnv) :
    SEnvValid prog Δ lvl ρ tyEnv :=
  ⟨h.1, fun l hl =>
    let ⟨ty, hLook, hTy⟩ := h.2 l hl
    ⟨ty, hLook, Or.inr hTy⟩⟩

private theorem SEnvValidStrict.push {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValidStrict prog Δ lvl ρ tyEnv)
    {ty : Val} {e : SemEntry prog}
    (hTy : EvalTySem prog Δ lvl ρ ty e.ty) :
    SEnvValidStrict prog Δ (lvl + 1) (updateAssign ρ lvl e) (ty :: tyEnv) := by
  obtain ⟨hLen, hLook⟩ := hEnv
  refine ⟨by simp [hLen], fun l hl => ?_⟩
  by_cases hEq : l = lvl
  · subst hEq
    refine ⟨ty, ?_, ?_⟩
    · simp only [lookupLevel, List.length_cons, hLen, Nat.lt_succ_self,
        ↓reduceIte, Nat.add_sub_cancel, Nat.sub_self, List.getElem?_cons_zero]
    · rw [updateAssign_self]
      exact hTy.extend e
  · have hLt : l < lvl := by omega
    obtain ⟨tyL, hGet, hValid⟩ := hLook l hLt
    refine ⟨tyL, ?_, ?_⟩
    · simp only [lookupLevel, List.length_cons, hLen, hLt, ↓reduceIte] at hGet ⊢
      have hIdx : lvl + 1 - 1 - l = (lvl - 1 - l) + 1 := by omega
      simp only [hl, ↓reduceIte, hIdx, List.getElem?_cons_succ]
      exact hGet
    · rw [updateAssign_of_lt ρ lvl e hLt]
      exact hValid.extend e

private def CtxValid (prog : CProgram) (Δ : DefTable prog)
    (lvl : Nat) (ρ : Nat → SemEntry prog)
    (sEnv : List (SemEntry prog)) (ctx : CheckCtx) : Prop :=
  ctx.lvl = lvl ∧
  ctx.entries.length = sEnv.length ∧
  EvalValListSem prog Δ lvl ρ ctx.env sEnv ∧
  SEnvValidStrict prog Δ lvl ρ ctx.tyEnv ∧
  ∀ (i : Nat) (e : CheckEntry) (se : SemEntry prog), ctx.entries[i]? = some e →
    sEnv[i]? = some se →
    e.isCap = false ∧
    EvalTySem prog Δ lvl ρ e.ty se.ty ∧
    (∃ (s : TySort) (code : SortedCode prog s),
      SemTyEquiv se.ty (SemTy.ofSorted code))

private def CtxBundle (prog : CProgram) (Δ : DefTable prog)
    (lvl : Nat) (ctx : CheckCtx)
    (vs : List (Σ T : SemTy prog, SemVal T))
    (S : List (SemEntry prog) → (Nat → SemEntry prog) → Prop) : Prop :=
  (∃ sEnv ρ, S sEnv ρ) ∧
  ∀ sEnv ρ, S sEnv ρ →
    sEnvVals sEnv = vs ∧ CtxValid prog Δ lvl ρ sEnv ctx

private theorem CtxValid.empty {prog : CProgram} {Δ : DefTable prog}
    (ρ : Nat → SemEntry prog) :
    CtxValid prog Δ 0 ρ [] CheckCtx.empty :=
  ⟨rfl, rfl, .nil, ⟨rfl, fun _ h => by omega⟩, fun _ _ _ h _ => by cases h⟩

private theorem CtxValid.pushFresh {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {sEnv : List (SemEntry prog)}
    {ctx : CheckCtx} (hCtx : CtxValid prog Δ lvl ρ sEnv ctx)
    {mult : Mult} {tyVal : Val} {sA : TySort} {A : SortedCode prog sA}
    (hTy : EvalTySem prog Δ lvl ρ tyVal (SemTy.ofSorted A))
    (a : SemVal (SemTy.ofSorted A)) (cA : CVal)
    (hRel : (SemTy.ofSorted A).toSemType.valRel cA a) :
    CtxValid prog Δ (lvl + 1)
      (updateAssign ρ lvl ⟨SemTy.ofSorted A, a, cA, hRel⟩)
      (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv)
      (ctx.pushFresh mult tyVal false) := by
  obtain ⟨hLvl, hLen, hEnvList, hSEnv, hEnt⟩ := hCtx
  let e : SemEntry prog := ⟨SemTy.ofSorted A, a, cA, hRel⟩
  refine ⟨by simp [CheckCtx.pushFresh, CheckCtx.push, hLvl],
    by simp [CheckCtx.pushFresh, CheckCtx.push, hLen],
    ?_, hSEnv.push (e := e) hTy, ?_⟩
  · simp only [CheckCtx.pushFresh, CheckCtx.push, hLvl]
    exact EvalValListSem.consSem (EvalValSem.freshVar e) e.rel
      (hEnvList.extend e)
  · intro i ent se hE hS
    cases i with
    | zero =>
      simp only [CheckCtx.pushFresh, CheckCtx.push, List.getElem?_cons_zero,
        Option.some.injEq] at hE hS
      subst hE; subst hS
      exact ⟨rfl, hTy.extend e, ⟨sA, A, SemTyEquiv.refl _⟩⟩
    | succ i' =>
      simp only [CheckCtx.pushFresh, CheckCtx.push,
        List.getElem?_cons_succ] at hE hS
      obtain ⟨hCap, hTyI, hSort⟩ := hEnt i' ent se hE hS
      exact ⟨hCap, hTyI.extend e, hSort⟩

private theorem CtxValid.pushVal {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {sEnv : List (SemEntry prog)}
    {ctx : CheckCtx} (hCtx : CtxValid prog Δ lvl ρ sEnv ctx)
    {mult : Mult} {tyVal valSem : Val} {sA : TySort} {A : SortedCode prog sA}
    (hTy : EvalTySem prog Δ lvl ρ tyVal (SemTy.ofSorted A))
    {sv : SemVal (SemTy.ofSorted A)} {cV : CVal}
    (hVal : EvalValSem prog Δ lvl ρ valSem (SemTy.ofSorted A) sv cV) :
    CtxValid prog Δ (lvl + 1)
      (updateAssign ρ lvl ⟨SemTy.ofSorted A, sv, cV, hVal.toEvalVal.2⟩)
      (⟨SemTy.ofSorted A, sv, cV, hVal.toEvalVal.2⟩ :: sEnv)
      (ctx.push mult tyVal false valSem) := by
  obtain ⟨hLvl, hLen, hEnvList, hSEnv, hEnt⟩ := hCtx
  let e : SemEntry prog := ⟨SemTy.ofSorted A, sv, cV, hVal.toEvalVal.2⟩
  refine ⟨by simp [CheckCtx.push, hLvl],
    by simp [CheckCtx.push, hLen],
    EvalValListSem.consSem (hVal.extend e) hVal.toEvalVal.2
      (hEnvList.extend e),
    hSEnv.push (e := e) hTy, ?_⟩
  intro i ent se hE hS
  cases i with
  | zero =>
    simp only [CheckCtx.push, List.getElem?_cons_zero,
      Option.some.injEq] at hE hS
    subst hE; subst hS
    exact ⟨rfl, hTy.extend e, ⟨sA, A, SemTyEquiv.refl _⟩⟩
  | succ i' =>
    simp only [CheckCtx.push, List.getElem?_cons_succ] at hE hS
    obtain ⟨hCap, hTyI, hSort⟩ := hEnt i' ent se hE hS
    exact ⟨hCap, hTyI.extend e, hSort⟩

private theorem CtxBundle.singleton {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ctx : CheckCtx} {sEnv : List (SemEntry prog)} {ρ : Nat →
      SemEntry prog}
    (hCtx : CtxValid prog Δ lvl ρ sEnv ctx) :
    CtxBundle prog Δ lvl ctx (sEnvVals sEnv) (fun s r => s = sEnv ∧ r = ρ) :=
  ⟨⟨sEnv, ρ, rfl, rfl⟩, fun _ _ ⟨h1, h2⟩ => by subst h1; subst h2; exact ⟨rfl,
    hCtx⟩⟩

private theorem CtxBundle.pushFresh {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ctx : CheckCtx} {vs : List (Σ T : SemTy prog, SemVal T)}
    {S : List (SemEntry prog) → (Nat → SemEntry prog) → Prop}
    (hB : CtxBundle prog Δ lvl ctx vs S)
    {mult : Mult} {tyVal : Val} {sA : TySort} {A : SortedCode prog sA}
    (hTy : ∀ sEnv ρ, S sEnv ρ → EvalTySem prog Δ lvl ρ tyVal (SemTy.ofSorted A))
    (a : SemVal (SemTy.ofSorted A)) :
    CtxBundle prog Δ (lvl + 1) (ctx.pushFresh mult tyVal false)
      (⟨SemTy.ofSorted A, a⟩ :: vs)
      (fun sEnv' ρ' => ∃ sEnv ρ cA,
        ∃ (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
        sEnv' = ⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv ∧
        ρ' = updateAssign ρ lvl ⟨SemTy.ofSorted A, a, cA, hRel⟩ ∧
        S sEnv ρ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨sEnv0, ρ0, hS0⟩ := hB.1
    obtain ⟨cA0, hRel0⟩ := (SemTy.ofSorted A).toSemType.realized a
    exact ⟨_, _, sEnv0, ρ0, cA0, hRel0, rfl, rfl, hS0⟩
  · rintro _ _ ⟨sEnv, ρ, cA, hRel, rfl, rfl, hS⟩
    obtain ⟨hVs, hCtx⟩ := hB.2 sEnv ρ hS
    exact ⟨by simp only [sEnvVals, List.map_cons]; rw [← hVs]; rfl,
      hCtx.pushFresh (hTy sEnv ρ hS) a cA hRel⟩

private theorem CtxBundle.lvl_eq {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ctx : CheckCtx} {vs : List (Σ T : SemTy prog, SemVal T)}
    {S : List (SemEntry prog) → (Nat → SemEntry prog) → Prop}
    (hB : CtxBundle prog Δ lvl ctx vs S) : ctx.lvl = lvl := by
  obtain ⟨sEnv0, ρ0, hS0⟩ := hB.1
  exact (hB.2 sEnv0 ρ0 hS0).2.1

private theorem CtxBundle.empty {prog : CProgram} {Δ : DefTable prog} :
    CtxBundle prog Δ 0 CheckCtx.empty []
      (fun sEnv ρ => sEnv = [] ∧ ρ = fun _ => ⟨SemTy.unit, SemVal.mkUnit, .unit,
        rfl⟩) :=
  ⟨⟨[], _, rfl, rfl⟩, fun _ _ ⟨h1, h2⟩ => by subst h1; subst h2; exact ⟨rfl,
    CtxValid.empty _⟩⟩

private theorem SEnvValidStrict.mono {prog : CProgram} {Δ1 Δ2 : DefTable prog}
    (hExt : DefTableExtends Δ1 Δ2) {lvl : Nat} {ρ : Nat → SemEntry prog}
    {tyEnv : List Val} (h : SEnvValidStrict prog Δ1 lvl ρ tyEnv) :
    SEnvValidStrict prog Δ2 lvl ρ tyEnv :=
  ⟨h.1, fun l hl =>
    let ⟨ty, hLook, hTy⟩ := h.2 l hl
    ⟨ty, hLook, hTy.mono hExt⟩⟩

private theorem CtxValid.mono {prog : CProgram} {Δ1 Δ2 : DefTable prog}
    (hExt : DefTableExtends Δ1 Δ2) {lvl : Nat} {ρ : Nat → SemEntry prog}
    {sEnv : List (SemEntry prog)} {ctx : CheckCtx}
    (h : CtxValid prog Δ1 lvl ρ sEnv ctx) :
    CtxValid prog Δ2 lvl ρ sEnv ctx :=
  ⟨h.1, h.2.1, h.2.2.1.mono hExt, h.2.2.2.1.mono hExt,
    fun i e se hE hS =>
      let ⟨hCap, hTy, hSort⟩ := h.2.2.2.2 i e se hE hS
      ⟨hCap, hTy.mono hExt, hSort⟩⟩

private theorem CtxBundle.mono {prog : CProgram} {Δ1 Δ2 : DefTable prog}
    (hExt : DefTableExtends Δ1 Δ2) {lvl : Nat} {ctx : CheckCtx}
    {vs : List (Σ T : SemTy prog, SemVal T)}
    {S : List (SemEntry prog) → (Nat → SemEntry prog) → Prop}
    (hB : CtxBundle prog Δ1 lvl ctx vs S) :
    CtxBundle prog Δ2 lvl ctx vs S :=
  ⟨hB.1, fun sEnv ρ hS =>
    let ⟨hVs, hCtx⟩ := hB.2 sEnv ρ hS
    ⟨hVs, hCtx.mono hExt⟩⟩

private inductive RecTelSpecs (prog : CProgram) (Δ : DefTable prog) :
    {n : Nat} → {s : TySort} → RecTel prog n s →
    List CParam → Term → List (SemEntry prog) → Prop where
  | nil {ret : SortedCode prog .s0} {retTy : Term}
      {sPref : List (SemEntry prog)} :
      (∃ cR, SEval prog Δ sPref retTy (SemTy.sortTy .s0) ret.pack cR) →
      RecTelSpecs prog Δ (.nil ret) [] retTy sPref
  | pi {n : Nat} {sA sB : TySort} {A : SortedCode prog sA}
      {rest : SemVal (SemTy.ofSorted A) → RecTel prog n sB}
      {p : CParam} {ps : List CParam} {retTy : Term}
      {sPref : List (SemEntry prog)} :
      (∃ cD, SEval prog Δ sPref p.ty (SemTy.sortTy sA) A.pack cD) →
      (∀ (a : SemVal (SemTy.ofSorted A)) (cA : CVal)
        (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
        RecTelSpecs prog Δ (rest a) ps retTy
          (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sPref)) →
      RecTelSpecs prog Δ (.pi A rest) (p :: ps) retTy sPref

private theorem RecTelSpecs.mono {prog : CProgram} {Δ1 Δ2 : DefTable prog}
    (hExt : DefTableExtends Δ1 Δ2) :
    ∀ {n : Nat} {s : TySort} {tel : RecTel prog n s}
      {ps : List CParam} {retTy : Term} {sPref : List (SemEntry prog)},
      RecTelSpecs prog Δ1 tel ps retTy sPref →
      RecTelSpecs prog Δ2 tel ps retTy sPref
  | _, _, _, _, _, _, .nil hR =>
    .nil (let ⟨cR, hEv⟩ := hR; ⟨cR, SEval.mono hExt hEv⟩)
  | _, _, _, _, _, _, .pi hD hRest =>
    .pi (let ⟨cD, hEv⟩ := hD; ⟨cD, SEval.mono hExt hEv⟩)
      (fun a cA hRel => (hRest a cA hRel).mono hExt)

private def SelfRecValid (prog : CProgram) (Δ : DefTable prog)
    (lvl : Nat) (S : List (SemEntry prog) → (Nat → SemEntry prog) → Prop) :
    Option SelfRecInfo → Prop
  | none => True
  | some info => ∃ (r : SelfRecSem prog)
      (curMBits : BitVec r.mTy.width.bits),
      Δ.recHyp = some r ∧
      info.defId = r.defId ∧
      info.params = r.d.params ∧
      info.retTy = r.d.retTy ∧
      info.measureTy = r.mTy ∧
      info.measureTerm = r.mTerm ∧
      RecTelSpecs prog Δ r.tel r.d.params r.d.retTy [] ∧
      ValSpaceLe 1 lvl info.curMeasureVal ∧
      r.curMeasure = curMBits.toNat ∧
      (∀ (vs : List (Σ T : SemTy prog, SemVal T))
        (ret : SortedCode prog .s0),
        RecTelValMatch prog r.tel vs ret →
        ∃ mBits : BitVec r.mTy.width.bits,
          ∀ sArgs, semEnvVals sArgs = vs →
            ∃ (Tm : SemTy prog) (svm : SemVal Tm),
              SEvalRaw prog Δ sArgs.reverse r.mTerm Tm svm
                (.intLit ⟨r.mTy, mBits⟩) ∧
              SemTyEquiv Tm (SemTy.int r.mTy) ∧
              SemValEquiv Tm (SemTy.int r.mTy) svm (SemVal.mkInt mBits)) ∧
      (∀ sEnv ρ, S sEnv ρ →
        EvalValSem prog Δ lvl ρ info.curMeasureVal (.int r.mTy)
          (SemVal.mkInt curMBits) (.intLit { ty := r.mTy, bits := curMBits }))

private theorem SelfRecValid.spaceLe {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {S : List (SemEntry prog) → (Nat → SemEntry prog) → Prop}
    (hProg : progSpaceBounded 2 prog = true) :
    ∀ {selfRec : Option SelfRecInfo},
      SelfRecValid prog Δ lvl S selfRec → SelfRecSpaceLe selfRec
  | none, _ => trivial
  | some _, h => by
    obtain ⟨r, _, _, _, _, hRetEq, _⟩ := h
    rw [SelfRecSpaceLe, hRetEq]
    exact termSpaceLe_of_maxSort (defMaxSort_parts (progSpaceBounded_def hProg
      r.hDef)).2.1

private theorem SelfRecValid.subset {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {S S' : List (SemEntry prog) → (Nat → SemEntry prog) → Prop}
    (hSub : ∀ sEnv ρ, S' sEnv ρ → S sEnv ρ) :
    ∀ {selfRec : Option SelfRecInfo},
      SelfRecValid prog Δ lvl S selfRec → SelfRecValid prog Δ lvl S' selfRec
  | none, _ => trivial
  | some _, h => by
    obtain ⟨r, cB, hRec, hId, hPs, hRet, hMTy, hMTm, hSpecs, hSp, hCur, hMTmEv,
      hCurEv⟩ := h
    exact ⟨r, cB, hRec, hId, hPs, hRet, hMTy, hMTm, hSpecs, hSp, hCur, hMTmEv,
      fun sEnv ρ hS' => hCurEv sEnv ρ (hSub sEnv ρ hS')⟩

private theorem SelfRecValid.singleton {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {S : List (SemEntry prog) → (Nat → SemEntry prog) → Prop}
    {selfRec : Option SelfRecInfo}
    (h : SelfRecValid prog Δ lvl S selfRec)
    {sEnv : List (SemEntry prog)} {ρ : Nat → SemEntry prog} (hS : S sEnv ρ) :
    SelfRecValid prog Δ lvl (fun s r => s = sEnv ∧ r = ρ) selfRec :=
  h.subset (fun _ _ ⟨h1, h2⟩ => h1 ▸ h2 ▸ hS)

private theorem SelfRecValid.extend {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {S S' : List (SemEntry prog) → (Nat → SemEntry prog) → Prop}
    (hExt : ∀ sEnv' ρ', S' sEnv' ρ' →
      ∃ sEnv ρ e, ρ' = updateAssign ρ lvl e ∧ S sEnv ρ) :
    ∀ {selfRec : Option SelfRecInfo},
      SelfRecValid prog Δ lvl S selfRec →
      SelfRecValid prog Δ (lvl + 1) S' selfRec
  | none, _ => trivial
  | some _, h => by
    obtain ⟨r, cB, hRec, hId, hPs, hRet, hMTy, hMTm, hSpecs, hSp, hCur, hMTmEv,
      hCurEv⟩ := h
    refine ⟨r, cB, hRec, hId, hPs, hRet, hMTy, hMTm, hSpecs,
      hSp.mono_lvl (Nat.le_succ lvl), hCur, hMTmEv, fun sEnv' ρ' hS' => ?_⟩
    obtain ⟨sEnv, ρ, e, rfl, hS⟩ := hExt sEnv' ρ' hS'
    exact (hCurEv sEnv ρ hS).extend e

private theorem SelfRecValid.pushFresh {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {S : List (SemEntry prog) → (Nat → SemEntry prog) → Prop}
    {selfRec : Option SelfRecInfo} {sA : TySort} {A : SortedCode prog sA}
    {a : SemVal (SemTy.ofSorted A)}
    (h : SelfRecValid prog Δ lvl S selfRec) :
    SelfRecValid prog Δ (lvl + 1)
      (fun sEnv' ρ' => ∃ sEnv ρ cA,
        ∃ (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
        sEnv' = ⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv ∧
        ρ' = updateAssign ρ lvl ⟨SemTy.ofSorted A, a, cA, hRel⟩ ∧
        S sEnv ρ) selfRec :=
  h.extend (by
    rintro _ _ ⟨sEnv, ρ, cA, hRel, rfl, rfl, hS⟩
    exact ⟨sEnv, ρ, _, rfl, hS⟩)

private theorem evalValSem_evalPrimBin_ult {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {ty : IntType}
    (hUnsigned : ty.signed = false)
    {lVal rVal : Val} {lv rv : BitVec ty.width.bits}
    (hl : EvalValSem prog Δ lvl ρ lVal (SemTy.int ty) (SemVal.mkInt lv)
      (.intLit ⟨ty, lv⟩))
    (hr : EvalValSem prog Δ lvl ρ rVal (SemTy.int ty) (SemVal.mkInt rv)
      (.intLit ⟨ty, rv⟩)) :
    EvalValSem prog Δ lvl ρ (evalPrimBin .lt ty lVal rVal) SemTy.bool
      (SemVal.mkBool (BitVec.ult lv rv)) (.bool (BitVec.ult lv rv)) := by
  have hLU := evalValSem_unrefineForConv_base hl
    (BaseValEquiv.ofEquiv (SemTyEquiv.refl _) (SemValEquiv.refl _ _))
    (IsBaseTarget.baseView (not_isPropTy_int ty))
  have hRU := evalValSem_unrefineForConv_base hr
    (BaseValEquiv.ofEquiv (SemTyEquiv.refl _) (SemValEquiv.refl _ _))
    (IsBaseTarget.baseView (not_isPropTy_int ty))
  have hOp : evalPureCVal .lt ⟨ty, lv⟩ ⟨ty, rv⟩ = .bool (BitVec.ult lv rv) := by
    simp [evalPureCVal, IntVal.lt?, IntVal.castBits, hUnsigned]
  rcases evalValSem_intLit_of_unrefineForConv hLU with
    ⟨lw, hLUn, _, _, hLTy', hLBits⟩ | ⟨ln, Tl', sl', hLN, hLNp, hLB⟩ <;>
  rcases evalValSem_intLit_of_unrefineForConv hRU with
    ⟨rw_, hRUn, _, _, hRTy', hRBits⟩ | ⟨rn, Tr', sr', hRN, hRNp, hRB⟩
  · have hLwEq : lw = ⟨ty, lv⟩ := by
      cases lw; subst hLTy'; subst hLBits; rfl
    have hRwEq : rw_ = ⟨ty, rv⟩ := by
      cases rw_; subst hRTy'; subst hRBits; rfl
    subst hLwEq; subst hRwEq
    rw [unrefineForConv_idemp] at hLUn hRUn
    unfold evalPrimBin; dsimp only; rw [hLUn, hRUn]
    have hTyCond : (ty == ty && ty == ty) = true := by simp
    simp only [↓reduceIte, IntVal.lt?, IntVal.castBits, beq_self_eq_true,
      ↓reduceIte, hUnsigned, Bool.false_eq_true]
    exact EvalValSem.ofRaw (.boolLit (BitVec.ult lv rv))
  · rw [unrefineForConv_idemp] at hLUn hRN
    obtain ⟨_, _, hRawL, hTL, hVL⟩ := hLU
    obtain ⟨_, _, hRawR, hTR, hVR⟩ := hRU
    have hEqP : evalPrimBin .lt ty lVal rVal =
        .neu (.primBin .lt ty (unrefineForConv lVal)
          (unrefineForConv rVal)) := by
      unfold evalPrimBin; dsimp only; rw [hLUn, hRN]
    rw [hEqP]
    exact EvalValSem.ofRaw (.neu (.primBinCmp hOp hRawL
      (BaseValEquiv.ofEquiv hTL hVL) hRawR (BaseValEquiv.ofEquiv hTR hVR)))
  · rw [unrefineForConv_idemp] at hLN hRUn
    obtain ⟨_, _, hRawL, hTL, hVL⟩ := hLU
    obtain ⟨_, _, hRawR, hTR, hVR⟩ := hRU
    have hEqP : evalPrimBin .lt ty lVal rVal =
        .neu (.primBin .lt ty (unrefineForConv lVal)
          (unrefineForConv rVal)) := by
      unfold evalPrimBin; dsimp only; rw [hLN, hRUn]
    rw [hEqP]
    exact EvalValSem.ofRaw (.neu (.primBinCmp hOp hRawL
      (BaseValEquiv.ofEquiv hTL hVL) hRawR (BaseValEquiv.ofEquiv hTR hVR)))
  · rw [unrefineForConv_idemp] at hLN hRN
    obtain ⟨_, _, hRawL, hTL, hVL⟩ := hLU
    obtain ⟨_, _, hRawR, hTR, hVR⟩ := hRU
    have hEqP : evalPrimBin .lt ty lVal rVal =
        .neu (.primBin .lt ty (unrefineForConv lVal)
          (unrefineForConv rVal)) := by
      unfold evalPrimBin; dsimp only; rw [hLN, hRN]
    rw [hEqP]
    exact EvalValSem.ofRaw (.neu (.primBinCmp hOp hRawL
      (BaseValEquiv.ofEquiv hTL hVL) hRawR (BaseValEquiv.ofEquiv hTR hVR)))

private theorem evalTySem_space_of_sort {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {s : TySort} (hNe : s ≠ .prop) :
    EvalTySem prog Δ lvl ρ (.space s.toNat) (SemTy.sortTy s) := by
  cases s with
  | prop => exact False.elim (hNe rfl)
  | s0 => exact .sort (EvalValSem.ofRaw .space0) (SortedCode.unpack_pack _)
  | s1 => exact .sort (EvalValSem.ofRaw .space1) (SortedCode.unpack_pack _)
  | s2 => exact .space2

private theorem sortOfSpace_spec {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {n : Nat} {T : SemTy prog}
    (h : EvalTySem prog Δ lvl ρ (.space n) T) :
    ∃ s : TySort, s ≠ .prop ∧ s.toNat = n ∧ SemTyEquiv T (SemTy.sortTy s) := by
  rcases evalTySem_inv_space h with ⟨rfl, hE⟩ | ⟨rfl, hE⟩ | ⟨rfl, hE⟩
  · exact ⟨.s0, by decide, rfl, SemTyEquiv.symm hE⟩
  · exact ⟨.s1, by decide, rfl, SemTyEquiv.symm hE⟩
  · exact ⟨.s2, by decide, rfl, SemTyEquiv.symm hE⟩

private theorem evalTySem_of_piSort {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {sA sB : TySort}
    (hA : sA ≠ .prop) (hB : sB ≠ .prop) :
    EvalTySem prog Δ lvl ρ (.space (Nat.max sA.toNat sB.toNat))
      (SemTy.sortTy (TySort.piSort sA sB)) := by
  cases sA <;> cases sB <;> first
    | exact False.elim (hA rfl)
    | exact False.elim (hB rfl)
    | exact evalTySem_space_of_sort (s := .s0) (by decide)
    | exact evalTySem_space_of_sort (s := .s1) (by decide)
    | exact evalTySem_space_of_sort (s := .s2) (by decide)

private theorem liftSort_of_le {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {sA : TySort} {delta : Nat}
    (hNe : sA ≠ .prop) (hLe : sA.toNat + delta ≤ 2) :
    ∃ sO : TySort, sO ≠ .prop ∧ sO.toNat = sA.toNat + delta ∧
      TySort.liftSort delta sA = some sO ∧
      EvalTySem prog Δ lvl ρ (.space (sA.toNat + delta)) (SemTy.sortTy sO) := by
  cases sA with
  | prop => exact False.elim (hNe rfl)
  | s0 =>
    match delta with
    | 0 => exact ⟨.s0, by decide, rfl, rfl,
        evalTySem_space_of_sort (s := .s0) (by decide)⟩
    | 1 => exact ⟨.s1, by decide, rfl, rfl,
        evalTySem_space_of_sort (s := .s1) (by decide)⟩
    | 2 => exact ⟨.s2, by decide, rfl, rfl,
        evalTySem_space_of_sort (s := .s2) (by decide)⟩
    | _ + 3 => simp [TySort.toNat] at hLe
  | s1 =>
    match delta with
    | 0 => exact ⟨.s1, by decide, rfl, rfl,
        evalTySem_space_of_sort (s := .s1) (by decide)⟩
    | 1 => exact ⟨.s2, by decide, rfl, rfl,
        evalTySem_space_of_sort (s := .s2) (by decide)⟩
    | _ + 2 => simp [TySort.toNat] at hLe; omega
  | s2 =>
    match delta with
    | 0 => exact ⟨.s2, by decide, rfl, rfl,
        evalTySem_space_of_sort (s := .s2) (by decide)⟩
    | _ + 1 => simp [TySort.toNat] at hLe; omega

private theorem evalValSem_boolPathPremise {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {capMask : List Bool}
    {scrut : Term} {scrutVal : Val} {b : Bool} {negate : Bool}
    (hScrut : EvalValSem prog Δ lvl ρ scrutVal SemTy.bool (SemVal.mkBool b)
      (.bool b))
    (hCond : (if negate then !b else b) = true) :
    EvalTySem prog Δ lvl ρ (boolPathPremise prog capMask scrut scrutVal negate)
      (SemTy.prop (SemProp.isTrue true)) := by
  unfold boolPathPremise
  split
  · cases negate with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hCond; subst hCond
      have hU := evalValSem_unrefineForConv_base hScrut
        (BaseValEquiv.ofEquiv (SemTyEquiv.refl _) (SemValEquiv.refl _ _))
        (IsBaseTarget.baseView not_isPropTy_bool)
      obtain ⟨_, _, hRaw, hT, hV⟩ := hU
      exact .sort (EvalValSem.ofRaw (.isTrue hRaw hT hV))
        (SortedCode.unpack_pack _)
    | true =>
      simp only [↓reduceIte] at hCond
      have hNot := evalValSem_boolNotVal hScrut
      rw [hCond] at hNot
      obtain ⟨_, _, hRaw, hT, hV⟩ := hNot
      exact .sort (EvalValSem.ofRaw (.isTrue hRaw hT hV))
        (SortedCode.unpack_pack _)
  · exact .sort (EvalValSem.ofRaw (.isTrue (.boolLit true) (SemTyEquiv.refl _)
      (SemValEquiv.refl _ _)))
      (SortedCode.unpack_pack _)

private theorem conv_cap_zero_eq_cap {prog : CProgram} {tyEnv : List Val} :
    ∀ (v : Val), conv 1 prog tyEnv (.space 0) v .cap = .ok true → v = .cap := by
  intro v h
  cases v with
  | cap => rfl
  | space _ | prop | capRef _ =>
    unfold conv at h
    simp only [isPropVal, Bind.bind, Except.bind, Bool.false_eq_true,
      ↓reduceIte] at h
    cases h
  | propTrue | propAnd _ _ | isTrue _ =>
    unfold conv at h
    simp only [isPropVal, Bind.bind, Except.bind, Bool.false_eq_true,
      Bool.true_and, Bool.true_or, ↓reduceIte] at h
    cases h
  | neu n =>
    unfold conv at h
    simp only [isPropVal, Bind.bind, Except.bind, Bool.false_eq_true,
      ↓reduceIte] at h
    cases n <;> simp only [neutralType] at h <;> cases h
  | refineTy inner _ =>
    unfold conv at h
    simp only [isPropVal, baseOfVal, Bind.bind, Except.bind,
      Bool.false_eq_true, Bool.and_false, Bool.or_false, ↓reduceIte] at h
    cases hB : baseOfVal inner <;> rw [hB] at h <;> cases h
  | _ =>
    unfold conv at h
    simp only [isPropVal, baseOfVal, Bind.bind, Except.bind,
      Bool.false_eq_true, Bool.and_false, Bool.or_false, ↓reduceIte] at h
    cases h

private theorem conv_cap_right_inv {fuel : Nat} {prog : CProgram} {tyEnv : List
    Val}
    {v : Val} (hConv : conv fuel prog tyEnv (.space 0) v .cap = .ok true) :
    v = .cap := by
  cases fuel with
  | zero => simp [conv] at hConv
  | succ fuel' =>
    cases fuel' with
    | zero => exact conv_cap_zero_eq_cap v hConv
    | succ fuel'' =>
      have hSpace :
          isPropVal (fuel'' + 1) prog tyEnv (.space 0) = .ok false := by
        cases fuel'' <;> rfl
      have hCap : isPropVal (fuel'' + 1) prog tyEnv .cap = .ok false := by
        cases fuel'' <;> rfl
      have hBindOk : ∀ {α β : Type _} (x : α) (f : α → Except CoreError β),
          (Except.ok x >>= f) = f x := fun _ _ => rfl
      have hBody : ∀ v' : Val,
          (do
            let p1 ← isPropVal (fuel'' + 1) prog tyEnv v'
            let p2 ← isPropVal (fuel'' + 1) prog tyEnv .cap
            if p1 && p2 then do
              let ok1 ← clauseSubset (fuel'' + 1) prog tyEnv v' .cap
              if !ok1 then .ok false
              else clauseSubset (fuel'' + 1) prog tyEnv .cap v'
            else if p1 || p2 then .ok false
            else do
              let b1 ← baseOfVal v'
              let b2 ← baseOfVal .cap
              let baseOk ← convBaseType (fuel'' + 1) prog tyEnv b1 b2
              if !baseOk then .ok false
              else do
                let fresh := Val.neu (.var tyEnv.length)
                let tyEnv' := b1 :: tyEnv
                let p1 ← predOfVal (fuel'' + 1) prog v' fresh
                let p2 ← predOfVal (fuel'' + 1) prog .cap fresh
                conv (fuel'' + 1) prog tyEnv' .prop p1 p2) = .ok true →
          False := by
        intro v' hDo
        obtain ⟨p1, _, h1⟩ := except_bind_ok hDo
        rw [hCap] at h1
        simp only [Bind.bind, Except.bind, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte] at h1
        cases p1
        · simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h1
          obtain ⟨b1, _, h2⟩ := except_bind_ok h1
          simp [baseOfVal] at h2
        · simp at h1
      cases v <;> first
        | rfl
        | (
            unfold conv at hConv
            rw [hSpace, hBindOk] at hConv
            dsimp only at hConv
            simp only [Bool.false_eq_true, ↓reduceIte] at hConv
            exact False.elim (hBody _ hConv))

private theorem checkTerm_fallback {fuel : Nat} {prog : CProgram} {bound : Nat}
    {selfRec : Option SelfRecInfo} {stage : CheckStage} {allowCap : Bool}
    {ctx : CheckCtx} {t : Term} {expected : Val}
    (hNotLam : ∀ b, t ≠ .lam b)
    (hNotLet : ∀ m ty v b, t ≠ .letIn m ty v b)
    (hNotTupleLit : ∀ es, t ≠ .tupleLit es)
    (hNotRefineMk : ∀ v p, t ≠ .refineMk v p)
    (hNotPropAndIntro : ∀ l r, t ≠ .propAndIntro l r)
    (hNotLift : ∀ v, t ≠ .lift v) :
    checkTerm fuel prog bound selfRec stage allowCap ctx t expected = (do
      let actual ← inferTerm fuel prog bound selfRec stage allowCap ctx t
      let ok ← conv fuel prog ctx.tyEnv (.space 0) expected actual
      if ok then .ok () else .error (.typeError "type mismatch")) := by
  cases t with
  | lam b => exact False.elim (hNotLam b rfl)
  | letIn m ty v b => exact False.elim (hNotLet m ty v b rfl)
  | tupleLit es => exact False.elim (hNotTupleLit es rfl)
  | refineMk v p => exact False.elim (hNotRefineMk v p rfl)
  | propAndIntro l r => exact False.elim (hNotPropAndIntro l r rfl)
  | lift v => exact False.elim (hNotLift v rfl)
  | _ => unfold checkTerm; rfl

private theorem seval_lam_of_body {prog : CProgram} {Δ : DefTable prog}
    {sA sB : TySort} {A : SortedCode prog sA}
    {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
    {S : List (SemEntry prog) → (Nat → SemEntry prog) → Prop}
    (hNonEmpty : ∃ sEnv ρ, S sEnv ρ)
    {body : Term}
    (bVal : (a : SemVal (SemTy.ofSorted A)) → SemVal (SemTy.ofSorted (B a)))
    (hBody : ∀ (sEnv : List (SemEntry prog)) (ρ : Nat → SemEntry prog),
      S sEnv ρ →
      ∀ (a : SemVal (SemTy.ofSorted A)) (cA : CVal)
        (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
        ∃ cRes, SEval prog Δ (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv)
          body (SemTy.ofSorted (B a)) (bVal a) cRes) :
    ∃ f : SemVal (SemTy.ofSorted (SortedCode.mkPi A B)),
      ∀ sEnv ρ, S sEnv ρ →
        ∃ c,
          SEval prog Δ sEnv (.lam body) (SemTy.ofSorted (SortedCode.mkPi A B)) f
          c := by
  obtain ⟨sEnv0, ρ0, hS0⟩ := hNonEmpty
  let g : (SemType.pi prog (SemTy.ofSorted A).toSemType
      (fun a => (SemTy.ofSorted (B a)).toSemType)).Carrier :=
    ⟨bVal, Or.inr ⟨⟨semEnvCvals sEnv0, body⟩, fun a cA hRel => by
      obtain ⟨cRes, hSEv⟩ := hBody sEnv0 ρ0 hS0 a cA hRel
      rw [CClosure.env_mk, CClosure.body_mk]
      exact ⟨cRes, hSEv.toCEval, hSEv.toRel⟩⟩⟩
  obtain ⟨f, hf⟩ := (SortedCode.mkPi_app_bij A B).surj g
  refine ⟨f, fun sEnv ρ hS => ?_⟩
  have hEx : ∀ (a : SemVal (SemTy.ofSorted A)) (cA : CVal)
      (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
      ∃ (Tb : SemTy prog) (svb : SemVal Tb) (cRes : CVal),
        SEvalRaw prog Δ (⟨SemTy.ofSorted A, a, cA,
          hRel⟩ :: sEnv) body Tb svb cRes ∧
        SemTyEquiv Tb (SemTy.ofSorted (B a)) ∧
        SemValEquiv Tb (SemTy.ofSorted (B a)) svb (SortedCode.mkPi_app f a) :=
          by
    intro a cA hRel
    obtain ⟨cRes, Tb, svb, hRaw, hT, hV⟩ := hBody sEnv ρ hS a cA hRel
    refine ⟨Tb, svb, cRes, hRaw, hT, ?_⟩
    rw [hf a]; exact hV
  refine ⟨.lam ⟨semEnvCvals sEnv, body⟩, SEval.ofRaw (.lam
    (Tb := fun a cA hRel => Classical.choose (hEx a cA hRel))
    (svb := fun a cA hRel =>
      Classical.choose (Classical.choose_spec (hEx a cA hRel)))
    (cRes := fun a cA hRel =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hEx a cA
        hRel))))
    (fun a cA hRel =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEx
      a cA hRel)))).1)
    (fun a cA hRel =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEx
      a cA hRel)))).2.1)
    (fun a cA hRel =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEx
      a cA hRel)))).2.2))⟩

private theorem seval_pi_of_body {prog : CProgram} {Δ : DefTable prog}
    {sA sB : TySort} {m : Mult} {dom cod : Term} {sEnv : List (SemEntry prog)}
    {A : SortedCode prog sA} {B : SemVal (SemTy.ofSorted A) →
      SortedCode prog sB}
    {cDom : CVal}
    (hDom : SEval prog Δ sEnv dom (SemTy.sortTy sA) A.pack cDom)
    (hCod : ∀ (a : SemVal (SemTy.ofSorted A)) (cA : CVal)
      (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
      ∃ cCod, SEval prog Δ (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv)
        cod (SemTy.sortTy sB) (B a).pack cCod) :
    ∃ c, SEval prog Δ sEnv (.pi .pure m dom cod)
      (SemTy.sortTy (TySort.piSort sA sB)) (SortedCode.mkPi A B).pack c := by
  obtain ⟨Td, svd, hRawD, hTd, hVd⟩ := hDom
  have hEx : ∀ (a : SemVal (SemTy.ofSorted A)) (cA : CVal)
      (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
      ∃ (Tc : SemTy prog) (svc : SemVal Tc) (cCod : CVal),
        SEvalRaw prog Δ (⟨SemTy.ofSorted A, a, cA,
          hRel⟩ :: sEnv) cod Tc svc cCod ∧
        SemTyEquiv Tc (SemTy.sortTy sB) ∧
        SemValEquiv Tc (SemTy.sortTy sB) svc (B a).pack := by
    intro a cA hRel
    obtain ⟨cCod, Tc, svc, hRawC, hTc, hVc⟩ := hCod a cA hRel
    exact ⟨Tc, svc, cCod, hRawC, hTc, hVc⟩
  exact ⟨_, SEval.ofRaw (.pi hRawD hTd hVd
    (Tc := fun a cA hRel => Classical.choose (hEx a cA hRel))
    (svc := fun a cA hRel =>
      Classical.choose (Classical.choose_spec (hEx a cA hRel)))
    (cCod := fun a cA hRel =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hEx a cA
        hRel))))
    (fun a cA hRel =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEx
      a cA hRel)))).1)
    (fun a cA hRel =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEx
      a cA hRel)))).2.1)
    (fun a cA hRel =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEx
      a cA hRel)))).2.2))⟩

private theorem seval_unitRec_mk {prog : CProgram} {Δ : DefTable prog}
    {sEnv : List (SemEntry prog)} {motive scrut body : Term}
    {sM : TySort} {M : SemVal (SemTy.unit (prog := prog)) → SortedCode prog sM}
    {sv : SemVal (SemTy.ofSorted (M SemVal.mkUnit))} {cS cB : CVal}
    (hM : ∀ u cU (hRel : SemTy.unit.toSemType.valRel cU u),
      ∃ cM, SEval prog Δ (⟨SemTy.unit, u, cU, hRel⟩ :: sEnv)
        motive (SemTy.sortTy sM) (M u).pack cM)
    (hS : SEval prog Δ sEnv scrut SemTy.unit SemVal.mkUnit cS)
    (hB : SEval prog Δ sEnv body (SemTy.ofSorted (M SemVal.mkUnit)) sv cB) :
    SEval prog Δ sEnv (.unitRec motive scrut body)
      (SemTy.ofSorted (M SemVal.mkUnit)) sv cB := by
  have hCS : cS = .unit := hS.toRel
  subst hCS
  obtain ⟨Ts, s0, hRawS, hTs, hVs⟩ := hS
  obtain ⟨Tb, b0, hRawB, hTb, hVb⟩ := hB
  have hEx : ∀ u cU (hRel : SemTy.unit.toSemType.valRel cU u),
      ∃ (Tm : SemTy prog) (svm : SemVal Tm) (cM : CVal),
        SEvalRaw prog Δ (⟨SemTy.unit, u, cU, hRel⟩ :: sEnv) motive Tm svm cM ∧
        SemTyEquiv Tm (SemTy.sortTy sM) ∧
        SemValEquiv Tm (SemTy.sortTy sM) svm (M u).pack := by
    intro u cU hRel
    obtain ⟨cM, Tm, svm, hRawM, hTm, hVm⟩ := hM u cU hRel
    exact ⟨Tm, svm, cM, hRawM, hTm, hVm⟩
  exact SEval.ofRaw (.unitRec
    (Tm := fun u cU hRel => Classical.choose (hEx u cU hRel))
    (svm := fun u cU hRel =>
      Classical.choose (Classical.choose_spec (hEx u cU hRel)))
    (cM := fun u cU hRel =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hEx u cU
        hRel))))
    (fun u cU hRel =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEx
      u cU hRel)))).1)
    (fun u cU hRel =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEx
      u cU hRel)))).2.1)
    (fun u cU hRel =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEx
      u cU hRel)))).2.2)
    hRawS (BaseValEquiv.ofEquiv hTs hVs) hRawB hTb hVb)

private theorem seval_intEqSubst_mk {prog : CProgram} {Δ : DefTable prog}
    {sEnv : List (SemEntry prog)} (ty : IntType)
    {motive lhs rhs eqProof body : Term}
    {M : SemVal (SemTy.int ty) → SemProp}
    {lv rv : BitVec ty.width.bits}
    {eqSv : SemVal (SemTy.prop (SemProp.isTrue (lv == rv)))}
    {bSv : SemVal (SemTy.prop (M (SemVal.mkInt lv)))}
    {cL cR cEq cB : CVal}
    (hM : ∀ a cA (hRel : (SemTy.int ty).toSemType.valRel cA a),
      ∃ cM, SEval prog Δ (⟨SemTy.int ty, a, cA, hRel⟩ :: sEnv)
        motive (SemTy.sortTy .prop) (SortedCode.prop (M a)).pack cM)
    (hL : SEval prog Δ sEnv lhs (SemTy.int ty) (SemVal.mkInt lv) cL)
    (hR : SEval prog Δ sEnv rhs (SemTy.int ty) (SemVal.mkInt rv) cR)
    (hEq : SEval prog Δ sEnv eqProof
      (SemTy.prop (SemProp.isTrue (lv == rv))) eqSv cEq)
    (hB : SEval prog Δ sEnv body (SemTy.prop (M (SemVal.mkInt lv))) bSv cB) :
    SEval prog Δ sEnv (.intEqSubst ty motive lhs rhs eqProof body)
      (SemTy.prop (M (SemVal.mkInt rv)))
      (SemVal.mkProp ((beq_iff_eq.mp eqSv.prop_holds) ▸ bSv.prop_holds)
        ⟨.trueIntro, (M (SemVal.mkInt rv)).trueRel⟩)
      .trueIntro := by
  have hCL : cL = .intLit ⟨ty, lv⟩ := hL.toRel
  have hCR : cR = .intLit ⟨ty, rv⟩ := hR.toRel
  subst hCL; subst hCR
  obtain ⟨Tl, sl, hRawL, hTl, hVl⟩ := hL
  obtain ⟨Tr, sr, hRawR, hTr, hVr⟩ := hR
  obtain ⟨Teq, seq, hRawEq, hTeq, hVeq⟩ := hEq
  obtain ⟨Tb, sb, hRawB, hTb, hVb⟩ := hB
  have hEx : ∀ a cA (hRel : (SemTy.int ty).toSemType.valRel cA a),
      ∃ (Tm : SemTy prog) (svm : SemVal Tm) (cM : CVal),
        SEvalRaw prog Δ (⟨SemTy.int ty, a, cA, hRel⟩ :: sEnv) motive
          Tm svm cM ∧
        SemTyEquiv Tm (SemTy.sortTy .prop) ∧
        SemValEquiv Tm (SemTy.sortTy .prop) svm
          (SortedCode.prop (M a)).pack := by
    intro a cA hRel
    obtain ⟨cM, Tm, svm, hRawM, hTm, hVm⟩ := hM a cA hRel
    exact ⟨Tm, svm, cM, hRawM, hTm, hVm⟩
  exact SEval.ofRaw (.intEqSubst ty
    (Tm := fun a cA hRel => Classical.choose (hEx a cA hRel))
    (svm := fun a cA hRel =>
      Classical.choose (Classical.choose_spec (hEx a cA hRel)))
    (cM := fun a cA hRel =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec
        (hEx a cA hRel))))
    (fun a cA hRel =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (hEx a cA hRel)))).1)
    (fun a cA hRel =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (hEx a cA hRel)))).2.1)
    (fun a cA hRel =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (hEx a cA hRel)))).2.2)
    hRawL (BaseValEquiv.ofEquiv hTl hVl)
    hRawR (BaseValEquiv.ofEquiv hTr hVr)
    hRawEq hTeq hVeq hRawB hTb hVb)

private theorem seval_boolRecTrue_mk {prog : CProgram} {Δ : DefTable prog}
    {sEnv : List (SemEntry prog)} {motive scrut tBr eBr : Term}
    {sM : TySort} {M : SemVal (SemTy.bool (prog := prog)) → SortedCode prog sM}
    {sv : SemVal (SemTy.ofSorted (M (SemVal.mkBool true)))} {cS cT : CVal}
    (hM : ∀ b cB (hRel : SemTy.bool.toSemType.valRel cB b),
      ∃ cM, SEval prog Δ (⟨SemTy.bool, b, cB, hRel⟩ :: sEnv)
        motive (SemTy.sortTy sM) (M b).pack cM)
    (hS : SEval prog Δ sEnv scrut SemTy.bool (SemVal.mkBool true) cS)
    (hT : SEval prog Δ
      (⟨SemTy.prop (SemProp.isTrue true), SemVal.mkIsTrue rfl, .trueIntro,
        trivial⟩ :: sEnv)
      tBr (SemTy.ofSorted (M (SemVal.mkBool true))) sv cT) :
    SEval prog Δ sEnv (.boolRec motive scrut tBr eBr)
      (SemTy.ofSorted (M (SemVal.mkBool true))) sv cT := by
  have hCS : cS = .bool true := hS.toRel
  subst hCS
  obtain ⟨Ts, s0, hRawS, hTs, hVs⟩ := hS
  obtain ⟨Tt, t0, hRawT, hTt, hVt⟩ := hT
  have hEx : ∀ b cB (hRel : SemTy.bool.toSemType.valRel cB b),
      ∃ (Tm : SemTy prog) (svm : SemVal Tm) (cM : CVal),
        SEvalRaw prog Δ (⟨SemTy.bool, b, cB, hRel⟩ :: sEnv) motive Tm svm cM ∧
        SemTyEquiv Tm (SemTy.sortTy sM) ∧
        SemValEquiv Tm (SemTy.sortTy sM) svm (M b).pack := by
    intro b cB hRel
    obtain ⟨cM, Tm, svm, hRawM, hTm, hVm⟩ := hM b cB hRel
    exact ⟨Tm, svm, cM, hRawM, hTm, hVm⟩
  exact SEval.ofRaw (.boolRecTrue
    (Tm := fun b cB hRel => Classical.choose (hEx b cB hRel))
    (svm := fun b cB hRel =>
      Classical.choose (Classical.choose_spec (hEx b cB hRel)))
    (cM := fun b cB hRel =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hEx b cB
        hRel))))
    (fun b cB hRel =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEx
      b cB hRel)))).1)
    (fun b cB hRel =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEx
      b cB hRel)))).2.1)
    (fun b cB hRel =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEx
      b cB hRel)))).2.2)
    hRawS (BaseValEquiv.ofEquiv hTs hVs) hRawT hTt hVt)

private theorem seval_boolRecFalse_mk {prog : CProgram} {Δ : DefTable prog}
    {sEnv : List (SemEntry prog)} {motive scrut tBr eBr : Term}
    {sM : TySort} {M : SemVal (SemTy.bool (prog := prog)) → SortedCode prog sM}
    {sv : SemVal (SemTy.ofSorted (M (SemVal.mkBool false)))} {cS cE : CVal}
    (hM : ∀ b cB (hRel : SemTy.bool.toSemType.valRel cB b),
      ∃ cM, SEval prog Δ (⟨SemTy.bool, b, cB, hRel⟩ :: sEnv)
        motive (SemTy.sortTy sM) (M b).pack cM)
    (hS : SEval prog Δ sEnv scrut SemTy.bool (SemVal.mkBool false) cS)
    (hE : SEval prog Δ
      (⟨SemTy.prop (SemProp.isTrue true), SemVal.mkIsTrue rfl, .trueIntro,
        trivial⟩ :: sEnv)
      eBr (SemTy.ofSorted (M (SemVal.mkBool false))) sv cE) :
    SEval prog Δ sEnv (.boolRec motive scrut tBr eBr)
      (SemTy.ofSorted (M (SemVal.mkBool false))) sv cE := by
  have hCS : cS = .bool false := hS.toRel
  subst hCS
  obtain ⟨Ts, s0, hRawS, hTs, hVs⟩ := hS
  obtain ⟨Te, e0, hRawE, hTe, hVe⟩ := hE
  have hEx : ∀ b cB (hRel : SemTy.bool.toSemType.valRel cB b),
      ∃ (Tm : SemTy prog) (svm : SemVal Tm) (cM : CVal),
        SEvalRaw prog Δ (⟨SemTy.bool, b, cB, hRel⟩ :: sEnv) motive Tm svm cM ∧
        SemTyEquiv Tm (SemTy.sortTy sM) ∧
        SemValEquiv Tm (SemTy.sortTy sM) svm (M b).pack := by
    intro b cB hRel
    obtain ⟨cM, Tm, svm, hRawM, hTm, hVm⟩ := hM b cB hRel
    exact ⟨Tm, svm, cM, hRawM, hTm, hVm⟩
  exact SEval.ofRaw (.boolRecFalse
    (Tm := fun b cB hRel => Classical.choose (hEx b cB hRel))
    (svm := fun b cB hRel =>
      Classical.choose (Classical.choose_spec (hEx b cB hRel)))
    (cM := fun b cB hRel =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hEx b cB
        hRel))))
    (fun b cB hRel =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEx
      b cB hRel)))).1)
    (fun b cB hRel =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEx
      b cB hRel)))).2.1)
    (fun b cB hRel =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEx
      b cB hRel)))).2.2)
    hRawS (BaseValEquiv.ofEquiv hTs hVs) hRawE hTe hVe)

private theorem sortOfNatLe2 {n : Nat} (h : n ≤ 2) :
    ∃ s : TySort, s ≠ .prop ∧ s.toNat = n := by
  match n with
  | 0 => exact ⟨.s0, by decide, rfl⟩
  | 1 => exact ⟨.s1, by decide, rfl⟩
  | 2 => exact ⟨.s2, by decide, rfl⟩
  | _ + 3 => omega

private theorem sortTy_eq_of_space {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat →
      SemEntry prog} {n : Nat} {s : TySort} {T : SemTy prog}
    (hNe : s ≠ .prop) (hNat : s.toNat = n)
    (hTy : EvalTySem prog Δ lvl ρ (.space n) T) :
    SemTyEquiv T (SemTy.sortTy s) := by
  obtain ⟨s', hNe', hNat', hEq⟩ := sortOfSpace_spec hTy
  have hsEq : s' = s := by
    cases s' <;> cases s <;> simp [TySort.toNat] at hNe hNe' hNat hNat' <;>
      first | rfl | omega
  subst hsEq; exact hEq

private theorem ValSpaceLe.neIntVal {k lvl : Nat} {ty : IntType}
    {v : Val} {c : IntVal} (h : ValSpaceLe k lvl v) :
    ValSpaceLe k lvl (Fun.Core.neIntVal ty v c) := by
  have hU := h.unrefineForConv
  cases hUeq : Fun.Core.unrefineForConv v with
  | intLit n =>
    rw [hUeq] at hU
    simp only [Fun.Core.neIntVal, hUeq]
    split
    · exact .boolLit
    · exact .neu (.primBin hU .intLit)
  | _ =>
    rw [hUeq] at hU
    simp only [Fun.Core.neIntVal, hUeq]
    exact .neu (.primBin hU .intLit)

private theorem ValSpaceLe.neZeroVal {k lvl : Nat} {ty : IntType}
    {v : Val} (h : ValSpaceLe k lvl v) :
    ValSpaceLe k lvl (Fun.Core.neZeroVal ty v) :=
  h.neIntVal

private theorem ValSpaceLe.divNoOvVal {k lvl : Nat} {ty : IntType}
    {lVal rVal : Val} (hl : ValSpaceLe k lvl lVal)
    (hr : ValSpaceLe k lvl rVal) :
    ValSpaceLe k lvl (Fun.Core.divNoOvVal ty lVal rVal) := by
  unfold Fun.Core.divNoOvVal
  split
  · exact .boolLit
  · have hL : ValSpaceLe k lvl
        (Fun.Core.neIntVal ty lVal (IntVal.minVal ty)) := hl.neIntVal
    have hR : ValSpaceLe k lvl
        (Fun.Core.neIntVal ty rVal (IntVal.negOne ty)) := hr.neIntVal
    dsimp only
    split
    · exact .boolLit
    · exact .boolLit
    · exact hL
    · exact hR
    · rw [‹Fun.Core.neIntVal ty lVal (IntVal.minVal ty) = Val.neu _›] at hL
      cases hL with | neu hLN =>
      exact .neu (.boolRec .nil trivial hLN .nil trivial (.cons hr .nil)
        ⟨trivial, trivial⟩)
    · exact .boolLit

private theorem isCapDom_not_cap {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {domVal : Val} {T : SemTy prog}
    (h : EvalTySem prog Δ lvl ρ domVal T) :
    (∀ id, domVal ≠ .capRef id) ∧ (∀ m d c, domVal ≠ .pi .cap m d c) := by
  refine ⟨fun id hEq => ?_, fun m d c hEq => ?_⟩
  · subst hEq
    exact evalTySem_not_nonTy (Or.inr (Or.inr (Or.inr (Or.inl ⟨id, rfl⟩)))) h
  · subst hEq
    rcases c with ⟨e, b⟩
    obtain ⟨hPure, _⟩ := evalTySem_inv_pi h
    cases hPure

private theorem checkTerm_lam_inv {fuel : Nat} {prog : CProgram} {bound : Nat}
    {selfRec : Option SelfRecInfo} {stage : CheckStage} {ctx : CheckCtx}
    {kind : PiKind} {mult : Mult} {domVal : Val} {codCl : Closure}
    {body : Term}
    (hNotCap : ∀ id, domVal ≠ .capRef id)
    (hNotPiCap : ∀ m d c, domVal ≠ .pi .cap m d c)
    (hCheck : checkTerm fuel prog bound selfRec stage false ctx (.lam body)
      (.pi kind mult domVal codCl) = .ok ()) :
    ∃ codTy, applyClosure fuel prog codCl (.neu (.var ctx.lvl)) = .ok codTy ∧
      checkTerm fuel prog bound selfRec stage false
        (ctx.pushFresh mult domVal false) body codTy = .ok () := by
  unfold checkTerm at hCheck; dsimp only at hCheck
  split at hCheck
  · cases hCheck
  · obtain ⟨codTy, hCodApp, hChkBody⟩ := except_bind_ok hCheck
    have hBodyAllow : (if stage == .erased then false else (kind == .cap &&
      false)) = false := by
      cases stage <;> simp
    rw [hBodyAllow] at hChkBody
    refine ⟨codTy, hCodApp, ?_⟩
    cases domVal with
    | capRef id => exact False.elim (hNotCap id rfl)
    | pi k m d c =>
      cases k with
      | pure => exact hChkBody
      | cap => exact False.elim (hNotPiCap m d c rfl)
    | _ => exact hChkBody

private theorem evalTySem_not_cap {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {T : SemTy prog}
    (h : EvalTySem prog Δ lvl ρ .cap T) : False :=
  evalTySem_not_nonTy (Or.inl rfl) h

private theorem sortTy_not_space2 {prog : CProgram} {s : TySort} (h : s ≠ .s2) :
    ∃ (s' : TySort) (code : SortedCode prog s'),
      SemTyEquiv (SemTy.sortTy s) (SemTy.ofSorted code) := by
  cases s with
  | prop => exact ⟨.s1, _, SemTyEquiv.refl _⟩
  | s0 => exact ⟨.s1, _, SemTyEquiv.refl _⟩
  | s1 => exact ⟨.s2, _, SemTyEquiv.refl _⟩
  | s2 => exact False.elim (h rfl)

private theorem piSort_val_spec {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {sA sB : TySort} (hB : sB ≠ .prop) :
    EvalTySem prog Δ lvl ρ
      (.space (if sA == .prop then sB.toNat else Nat.max sA.toNat sB.toNat))
      (SemTy.sortTy (TySort.piSort sA sB)) ∧
    ((.space (if sA == .prop then sB.toNat else Nat.max sA.toNat sB.toNat) :
      Val) = .space 2 ∨
      ∃ (s : TySort) (code : SortedCode prog s),
        SemTyEquiv (SemTy.sortTy (TySort.piSort sA sB)) (SemTy.ofSorted
          code)) := by
  cases sA <;> cases sB <;> first
    | exact False.elim (hB rfl)
    | exact ⟨evalTySem_space_of_sort (s := .s2) (by decide), Or.inl rfl⟩
    | exact ⟨evalTySem_space_of_sort (s := .s0) (by decide),
        Or.inr (sortTy_not_space2 (s := .s0) (by decide))⟩
    | exact ⟨evalTySem_space_of_sort (s := .s1) (by decide),
        Or.inr (sortTy_not_space2 (s := .s1) (by decide))⟩

private theorem not_isPropTy_of_evalTySem_space {prog : CProgram} {Δ : DefTable
    prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {n : Nat} {T : SemTy prog}
    (h : EvalTySem prog Δ lvl ρ (.space n) T) : ¬ IsPropTy T := by
  obtain ⟨s, _, _, hEq⟩ := sortOfSpace_spec h
  exact fun hP => not_isPropTy_sortTy s (hP.of_equiv hEq)

private theorem not_isPropTy_of_evalTySem_prop {prog : CProgram} {Δ : DefTable
    prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {T : SemTy prog}
    (h : EvalTySem prog Δ lvl ρ .prop T) : ¬ IsPropTy T := by
  have hEq := SemTyEquiv.symm (evalTySem_inv_base.2.2.2.2 h)
  exact fun hP => not_isPropTy_sortTy .prop (hP.of_equiv hEq)

private theorem not_isPropTy_of_evalTySem_liftTy {prog : CProgram} {Δ : DefTable
    prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {d : Nat} {t : Val} {T : SemTy prog}
    (h : EvalTySem prog Δ lvl ρ (.liftTy d t) T) : ¬ IsPropTy T := by
  obtain ⟨_, _, A, hLift, _, _, hEq⟩ := evalTySem_inv_liftTy h
  exact fun hP =>
    not_isPropTy_lift d A hLift (hP.of_equiv (SemTyEquiv.symm hEq))

private theorem evalPureCVal_int_valTy {op : CoreBinOp} {ty : IntType}
    {a b iRes : IntVal} (h : evalPureCVal op a b = .intLit iRes)
    (hT : a.ty = b.ty) : coreBinOpValTy ty op = .intTy ty := by
  cases op <;> simp [evalPureCVal, coreBinOpValTy, IntVal.eq?_eq_some,
    IntVal.ne?_eq_some, IntVal.lt?_eq_some, IntVal.le?_eq_some, hT] at h ⊢

private theorem evalPureCVal_bool_valTy {op : CoreBinOp} {ty : IntType}
    {a b : IntVal} {bRes : Bool} (h : evalPureCVal op a b = .bool bRes)
    (hT : a.ty = b.ty) : coreBinOpValTy ty op = .boolTy := by
  cases op <;> simp [evalPureCVal, coreBinOpValTy,
    IntVal.wrappingAdd?_eq_some, IntVal.wrappingSub?_eq_some,
    IntVal.wrappingMul?_eq_some, hT] at h ⊢

private theorem neutralType_sound_strict {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ) :
    ∀ {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
      {n : Neutral} {outTy : Val} {Tn : SemTy prog}
      {sn : SemVal Tn} {cn : CVal},
      SEnvValidStrict prog Δ lvl ρ tyEnv →
      neutralType fuel prog tyEnv n = .ok (some outTy) →
      EvalNeuSem prog Δ lvl ρ n Tn sn cn →
      IsPropTy Tn ∨ EvalTySem prog Δ lvl ρ outTy Tn := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ h _; simp [neutralType] at h
  | succ fuel' ih =>
    intro lvl ρ tyEnv n outTy Tn sn cn hEnv hNT hN
    cases hN with
    | @var l hLt =>
      unfold neutralType at hNT; dsimp only at hNT
      obtain ⟨ty, hLook, hValid⟩ := hEnv.2 l hLt
      rw [hLook] at hNT
      simp only [Except.ok.injEq, Option.some.injEq] at hNT
      subst hNT
      exact Or.inr hValid
    | @defRef id d e hDef hPure hDelta _ =>
      unfold neutralType at hNT; dsimp only at hNT; rw [hDef] at hNT
      dsimp only at hNT
      obtain ⟨ty, hTyEv, hOk⟩ := except_bind_ok hNT
      simp only [Except.ok.injEq, Option.some.injEq] at hOk; subst hOk
      obtain ⟨d', hDef', _, _, s, tySv, tyC, hTySEv, hTyEq⟩ :=
        hDefValid.1 id e hDelta
      have hD'Eq : d' = d := Option.some.inj (hDef'.symm.trans hDef)
      have hPure' : d'.piKind = .pure := hD'Eq ▸ hPure
      rw [← hD'Eq, hPure'] at hTyEv
      rw [hPure'] at hTySEv
      exact Or.inr (.sort (eval_sound_sem hDefValid hTyEv
        (EvalValListSem.nil (lvl := lvl) (ρ := ρ)) hTySEv) hTyEq)
    | @app _ _ A B fn arg _ _ _ _ _ a _ cA _ hFn hBf hArg hTa hVa _ =>
      by_cases hPropOut : IsPropTy (SemTy.ofSorted (B a))
      · exact Or.inl hPropOut
      · unfold neutralType at hNT
        obtain ⟨opt, hFnNT, h1⟩ := except_bind_ok hNT
        cases opt with
        | none => cases h1
        | some fnTy =>
          dsimp only at h1
          cases hStr : stripRefineTyVal fnTy with
          | pi k m domTy codCl =>
            rw [hStr] at h1
            obtain ⟨cod, hCodApp, hOk⟩ := except_bind_ok h1
            simp only [Except.ok.injEq, Option.some.injEq] at hOk; subst hOk
            have hNotPi : ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkPi A B)) :=
              not_isPropTy_pi A B a hPropOut
            rcases ih hEnv hFnNT hFn with hPFn | hFnTySem
            · exact False.elim (hBf.toBaseEquiv.not_prop hNotPi hPFn)
            · obtain ⟨T', hPiSem, hPiEq⟩ :=
                evalTySem_stripRefineTyVal_pi hFnTySem hStr hBf.toBaseEquiv
                  hNotPi
              rcases codCl with ⟨clEnv, codBody⟩
              obtain ⟨_, sAs, sBs, As, Bs, sEnvS, _, _, _, hES, hCS,
                  hPiSEq⟩ := evalTySem_inv_pi hPiSem
              have hPiS1 := SemTyEquiv.trans hPiSEq hPiEq
              have hNotPiS :
                  ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkPi As Bs)) :=
                fun hp => hNotPi (hp.of_equiv hPiS1)
              obtain ⟨hDomS1, hCodS1⟩ :=
                SortedCode.mkPi_equiv_inv hNotPiS hPiS1
              have hDom1S := SemTyEquiv.symm hDomS1
              let aS := hDom1S.transport a
              have hAS : SemValEquiv (SemTy.ofSorted A) (SemTy.ofSorted As)
                  a aS := hDom1S.transport_spec a
              have hEvAS := EvalValSem.cast ⟨_, _, hArg, hTa, hVa⟩ hDom1S hAS
              have hCodEv := applyClosure_sound_sem hDefValid
                hEvAS.toEvalVal.2 hCodApp hES hEvAS
                  (hCS aS cA hEvAS.toEvalVal.2)
              exact Or.inr (.sort hCodEv
                (SemTyEquiv.trans (SortedCode.unpack_pack (Bs aS))
                  (hCodS1 aS a (SemValEquiv.symm hDom1S hAS))))
          | _ => rw [hStr] at h1; cases h1
    | @appTrueIntro _ _ _ B _ _ _ _ _ _ _ a _ _ _ _ _ _ hProp =>
      exact Or.inl (hProp a)
    | @primBinInt op ty _ _ _ _ _ _ _ _ _ hOp _ _ _ _ =>
      unfold neutralType at hNT
      simp only [Except.ok.injEq, Option.some.injEq] at hNT; subst hNT
      have hTy : coreBinOpValTy ty op = .intTy ty :=
        evalPureCVal_int_valTy hOp rfl
      rw [hTy]
      exact Or.inr (.sort (EvalValSem.ofRaw (.intTy ty))
        (SortedCode.unpack_pack _))
    | @primBinCmp op ty _ _ _ _ _ _ _ _ _ hOp _ _ _ _ =>
      unfold neutralType at hNT
      simp only [Except.ok.injEq, Option.some.injEq] at hNT; subst hNT
      have hTy : coreBinOpValTy ty op = .boolTy :=
        evalPureCVal_bool_valTy hOp rfl
      rw [hTy]
      exact Or.inr (.sort (EvalValSem.ofRaw .boolTy)
        (SortedCode.unpack_pack _))
    | divUnchecked _ _ _ _ _ _ _ _ _ _ _ _ =>
      unfold neutralType at hNT
      simp only [Except.ok.injEq, Option.some.injEq] at hNT; subst hNT
      exact Or.inr (.sort (EvalValSem.ofRaw (.intTy _))
        (SortedCode.unpack_pack _))
    | @unitRec _ _ s _ _ _ M _ _ _ _ _ _ _ hMEnv hM hS hTs _ _ _ =>
      unfold neutralType at hNT
      obtain ⟨resTy, hApp, hOk⟩ := except_bind_ok hNT
      simp only [Except.ok.injEq, Option.some.injEq] at hOk; subst hOk
      have hSEv : EvalValSem prog Δ lvl ρ (.neu s) SemTy.unit
          SemVal.mkUnit .unit := by
        rcases hTs with ⟨hT, hV⟩ | ⟨A, svA, hTA, hVA, hAB, hVB⟩
        · exact ⟨_, _, .neu hS, hT, hV⟩
        · exact ⟨_, _, .unrefineNeu hS hTA hVA, hAB, hVB⟩
      have hMv := applyClosure_sound_sem hDefValid hSEv.toEvalVal.2 hApp hMEnv
        hSEv (hM SemVal.mkUnit .unit rfl)
      exact Or.inr (.sort hMv (SortedCode.unpack_pack _))
    | @boolRecTrue _ _ _ _ _ s _ _ _ M _ _ _ _ _ hMEnv hM hS hTs _ _ =>
      unfold neutralType at hNT
      obtain ⟨resTy, hApp, hOk⟩ := except_bind_ok hNT
      simp only [Except.ok.injEq, Option.some.injEq] at hOk; subst hOk
      have hSEv : EvalValSem prog Δ lvl ρ (.neu s) SemTy.bool
          (SemVal.mkBool true) (.bool true) := by
        rcases hTs with ⟨hT, hV⟩ | ⟨A, svA, hTA, hVA, hAB, hVB⟩
        · exact ⟨_, _, .neu hS, hT, hV⟩
        · exact ⟨_, _, .unrefineNeu hS hTA hVA, hAB, hVB⟩
      have hMv := applyClosure_sound_sem hDefValid hSEv.toEvalVal.2 hApp hMEnv
        hSEv (hM (SemVal.mkBool true) (.bool true) rfl)
      exact Or.inr (.sort hMv (SortedCode.unpack_pack _))
    | @boolRecFalse _ _ _ _ _ s _ _ _ M _ _ _ _ _ hMEnv hM hS hTs _ _ =>
      unfold neutralType at hNT
      obtain ⟨resTy, hApp, hOk⟩ := except_bind_ok hNT
      simp only [Except.ok.injEq, Option.some.injEq] at hOk; subst hOk
      have hSEv : EvalValSem prog Δ lvl ρ (.neu s) SemTy.bool
          (SemVal.mkBool false) (.bool false) := by
        rcases hTs with ⟨hT, hV⟩ | ⟨A, svA, hTA, hVA, hAB, hVB⟩
        · exact ⟨_, _, .neu hS, hT, hV⟩
        · exact ⟨_, _, .unrefineNeu hS hTA hVA, hAB, hVB⟩
      have hMv := applyClosure_sound_sem hDefValid hSEv.toEvalVal.2 hApp hMEnv
        hSEv (hM (SemVal.mkBool false) (.bool false) rfl)
      exact Or.inr (.sort hMv (SortedCode.unpack_pack _))
    | baseOf _ _ _ _ =>
      unfold neutralType at hNT
      simp only [Except.ok.injEq, Option.some.injEq] at hNT; subst hNT
      exact Or.inr (evalTySem_space_of_sort (s := .s0) (by decide))
    | predOf _ _ _ _ _ _ _ =>
      unfold neutralType at hNT
      simp only [Except.ok.injEq, Option.some.injEq] at hNT; subst hNT
      exact Or.inr (.sort (EvalValSem.ofRaw .prop)
        (SortedCode.unpack_pack _))
    | tupleProj _ _ _ _ _ _ => simp [neutralType] at hNT
    | unrefine _ _ _ => simp [neutralType] at hNT
    | proofOf _ _ _ => exact Or.inl ⟨_, SemTyEquiv.refl _⟩
    | @lower sA sO d v Tv v0 A hL x cIn hV hTv =>
      unfold neutralType at hNT
      obtain ⟨opt, hVNT, h1⟩ := except_bind_ok hNT
      cases opt with
      | none => cases h1
      | some vTy =>
        dsimp only at h1
        cases hStr : stripRefineTyVal vTy with
        | liftTy d' inTy =>
          rw [hStr] at h1
          simp only [Except.ok.injEq, Option.some.injEq] at h1; subst h1
          have hNotL := not_isPropTy_lift d A hL
          rcases ih hEnv hVNT hV with hPV | hVTySem
          · exact False.elim (hTv.toBaseEquiv.not_prop hNotL hPV)
          · obtain ⟨T', hLiftSem, hLiftEq⟩ :=
              evalTySem_stripRefineTyVal_liftTy hVTySem hStr hTv.toBaseEquiv
            obtain ⟨_, _, As, hLs, _, hInS, hLiftSEq⟩ :=
              evalTySem_inv_liftTy hLiftSem
            have hInS1 := SortedCode.mkLift_equiv_inv
              (SemTyEquiv.trans hLiftSEq hLiftEq)
            exact Or.inr (.sort hInS
              (SemTyEquiv.trans (SortedCode.unpack_pack As) hInS1))
        | _ => rw [hStr] at h1; cases h1
    | @recApp r _ args _ ret _ _ _ _ hMatch hEq hRec hLen hArgs _ _ _ _ _ _ _ =>
      by_cases hPropOut : IsPropTy (SemTy.ofSorted ret)
      · exact Or.inl hPropOut
      · have hNT' : neutralType (fuel' + 1) prog tyEnv
            (args.foldl Neutral.app (.defRef r.defId)) = .ok (some outTy) :=
          hEq ▸ hNT
        obtain ⟨hLtFuel, initTy, hInitNT⟩ :=
          neutralType_foldl_app_base args hNT'
        have hSubEq : fuel' + 1 - args.length = (fuel' - args.length) + 1 := by
          omega
        have hInitNT' := hInitNT
        rw [hSubEq] at hInitNT'
        unfold neutralType at hInitNT'; dsimp only at hInitNT'
        rw [r.hDef] at hInitNT'; dsimp only at hInitNT'
        obtain ⟨defTy, hDefEv, hOk⟩ := except_bind_ok hInitNT'
        simp only [Except.ok.injEq, Option.some.injEq] at hOk; subst hOk
        obtain ⟨_, cTy, hDefPiSEv⟩ := hDefValid.2 r hRec
        rw [r.hPure] at hDefEv
        have hInitTy : EvalTySem prog Δ lvl ρ defTy
            (SemTy.ofSorted r.tel.toSortedCode) :=
          .sort (eval_sound_sem hDefValid hDefEv
            (EvalValListSem.nil (lvl := lvl) (ρ := ρ)) hDefPiSEv)
            (SortedCode.unpack_pack _)
        exact Or.inr (neutralType_foldl_app_recTel hDefValid r.tel hMatch hLen
          hLtFuel hArgs hInitNT hInitTy hNT' hPropOut)

private theorem isPropVal_sound {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    {v : Val} {s : TySort} {q : SemVal (SemTy.sortTy s)} {c : CVal}
    (hEnv : SEnvValidStrict prog Δ lvl ρ tyEnv)
    (hIsP : isPropVal fuel prog tyEnv v = .ok true)
    (hV : EvalValSem prog Δ lvl ρ v (SemTy.sortTy s) q c) :
    ∃ P : SemProp, s = .prop ∧
      EvalTySem prog Δ lvl ρ v (.prop P) ∧
      SemTyEquiv (.prop P) (SemTy.ofSorted (SortedCode.unpack s q)) := by
  cases v with
  | propTrue =>
    obtain ⟨rfl, hPEq⟩ := evalValSem_inv_sort_propTrue hV
    exact ⟨SemProp.propTrue, rfl, .sort hV (SemTyEquiv.symm hPEq), hPEq⟩
  | isTrue condV =>
    obtain ⟨rfl, b, _, hPEq⟩ := evalValSem_inv_sort_isTrue hV
    exact ⟨SemProp.isTrue b, rfl, .sort hV (SemTyEquiv.symm hPEq), hPEq⟩
  | propAnd l qCl =>
    have hV' := hV
    obtain ⟨T0, sv0, hRaw, hT0, hV0⟩ := hV'
    cases hRaw with
    | ofProp _ _ =>
      exact False.elim (not_isPropTy_sortTy s ⟨_, SemTyEquiv.symm hT0⟩)
    | propAndTrueLeft _ _ _ _ _ _ _ _
    | propAndVar1True _ _ _ _ _ _ _ _
    | propAndVar1 _ _ _ _ _ _ _ | propAnd _ _ _ _ _ _ _ =>
      have hs := SemTyEquiv.sortTy_eq hT0; subst hs
      have hq := (SemTy.sortTy_valEq_iff _ _ _).mp hV0; subst hq
      exact ⟨_, rfl, .sort hV (SortedCode.unpack_pack _), SemTyEquiv.refl _⟩
  | neu n =>
    unfold isPropVal at hIsP
    obtain ⟨opt, hNT, hOk⟩ := except_bind_ok hIsP
    cases opt with
    | none => cases hOk
    | some outTy =>
      cases outTy with
      | prop =>
        obtain ⟨T0, sv0, hRaw, hT0, hV0⟩ := hV
        cases hRaw with
        | ofProp _ _ =>
          exact False.elim (not_isPropTy_sortTy s ⟨_, SemTyEquiv.symm hT0⟩)
        | unrefineNeu _ _ _ =>
          exact False.elim (not_semTyEquiv_s0_sortTy _ s hT0)
        | neu hN =>
          rcases neutralType_sound_strict hDefValid hEnv hNT hN with
            hPr | hPropSem
          · exact False.elim (not_isPropTy_sortTy s (hPr.of_equiv hT0))
          · have hPEq := evalTySem_inv_base.2.2.2.2 hPropSem
            change SemTyEquiv (SemTy.sortTy .prop) _ at hPEq
            have hS :=
              (SemTyEquiv.sortTy_eq (SemTyEquiv.trans hPEq hT0)).symm
            subst hS
            cases hU : SortedCode.unpack .prop q with
            | prop P =>
              have hPack := SortedCode.pack_unpack .prop q
              rw [hU] at hPack
              have hEvPr :
                  EvalValSem prog Δ lvl ρ (.neu n) (SemTy.sortTy .prop)
                    (SortedCode.prop P).pack c :=
                ⟨_, _, .neu hN, hT0,
                  SemValEquiv.trans hT0 (SemTyEquiv.refl _) hV0
                    ((SemTy.sortTy_valEq_iff .prop _ _).mpr hPack.symm)⟩
              exact ⟨P, rfl, .sort hEvPr (SortedCode.unpack_pack _),
                SemTyEquiv.refl _⟩
      | _ => simp at hOk
  | _ => simp [isPropVal] at hIsP

private theorem evalTySem_baseOfVal_tupleTy_any {prog : CProgram}
    {Δ : DefTable prog} {lvl : Nat} {ρ : Nat → SemEntry prog} :
    ∀ {v : Val} {T : SemTy prog} {bo : Bool} {env : List Val}
      {fs : List Term},
      EvalTySem prog Δ lvl ρ v T →
      baseOfVal v = .ok (.tupleTy bo env fs) →
      ¬ IsPropTy T ∧
      ∃ (f1 f2 : Term) (rest : List Term) (sEnv : List (SemEntry prog))
        (T1 : TupleSem) (vT1 : TupleTail0 prog (rest.length + 2) T1)
        (P1 : T1.Carrier → SemProp) (A : Space0Ty prog),
        fs = f1 :: f2 :: rest ∧
        EvalValListSem prog Δ lvl ρ env sEnv ∧
        SEvalTupleTail prog Δ sEnv (f1 :: f2 :: rest) vT1 P1 ∧
        SemTyEquiv T (SemTy.ofSorted (.s0 A)) ∧
        SemTyEquiv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)
          (SemTy.ofSorted (SortedCode.mkTuple rest.length vT1))
  | .tupleTy bo' env' fs', T, bo, env, fs, hTy, hBase => by
    simp only [baseOfVal, Except.ok.injEq, Val.tupleTy.injEq] at hBase
    rcases hBase with ⟨_, rfl, rfl⟩
    obtain ⟨f1, f2, rest, sEnv, T1, vT1, P1, hFs, hEnvL, hTail, hOr⟩ :=
      evalTySem_inv_tupleTy hTy
    rcases hOr with ⟨rfl, hTEq⟩ | ⟨rfl, hTEq⟩
    · have hNot : ¬ IsPropTy T := fun hp =>
        SortedCode.not_isPropTy_tupleFull rest.length vT1 P1
          (hp.of_equiv (SemTyEquiv.symm hTEq))
      cases hMk : SortedCode.mkTupleFull rest.length vT1 P1 with
      | s0 A =>
        have hMkB := SortedCode.mkBaseOf_mkTupleFull rest.length vT1 P1
        rw [hMk] at hMkB
        refine ⟨hNot, f1, f2, rest, sEnv, T1, vT1, P1, A, hFs, hEnvL, hTail,
          ?_, ?_⟩
        · rw [← hMk]; exact SemTyEquiv.symm hTEq
        · rw [hMkB]; exact SemTyEquiv.refl _
    · have hNot : ¬ IsPropTy T := fun hp =>
        SortedCode.not_isPropTy_tuple rest.length vT1
          (hp.of_equiv (SemTyEquiv.symm hTEq))
      cases hMk : SortedCode.mkTuple rest.length vT1 with
      | s0 A =>
        have hMkB : (SortedCode.s0 A).mkBaseOf = SortedCode.s0 A := by
          rw [← hMk]; rfl
        refine ⟨hNot, f1, f2, rest, sEnv, T1, vT1, P1, A, hFs, hEnvL, hTail,
          ?_, ?_⟩
        · rw [← hMk]; exact SemTyEquiv.symm hTEq
        · rw [hMkB, ← hMk]; exact SemTyEquiv.refl _
  | .refineTy tyV pCl, T, bo, env, fs, hTy, hBase => by
    simp only [baseOfVal] at hBase
    obtain ⟨A0, P0, _, _, _, hTyV, _, _, hRefEq⟩ := evalTySem_inv_refineTy hTy
    obtain ⟨hNotA0, f1, f2, rest, sEnv, T1, vT1, P1, A1, hFs, hEnvL, hTail,
        hA0A1, hA1Tup⟩ :=
      evalTySem_baseOfVal_tupleTy_any (.sort hTyV (SortedCode.unpack_pack _))
        hBase
    cases hRef : (SortedCode.s0 A0).mkRefine P0 with
    | s0 AR =>
      have hMk := SortedCode.mkBaseOf_mkRefine (.s0 A0) P0
      rw [hRef] at hMk
      have hBaseA01 := SortedCode.mkBaseOf_equiv_notProp hNotA0 hA0A1
      have hBaseAR : SemTyEquiv (SemTy.ofSorted (SortedCode.s0 AR).mkBaseOf)
          (SemTy.ofSorted (SortedCode.mkTuple rest.length vT1)) := by
        rw [hMk]
        exact SemTyEquiv.trans hBaseA01 hA1Tup
      have hNotAR : ¬ IsPropTy (SemTy.ofSorted (.s0 AR)) := fun hp =>
        SortedCode.not_isPropTy_tuple rest.length vT1
          (((SortedCode.isProp_mkBaseOf_iff AR).mpr hp).of_equiv hBaseAR)
      have hNotT : ¬ IsPropTy T := fun hp =>
        hNotAR (hp.of_equiv (by rw [← hRef]; exact SemTyEquiv.symm hRefEq))
      exact ⟨hNotT, f1, f2, rest, sEnv, T1, vT1, P1, AR, hFs, hEnvL, hTail,
        by rw [← hRef]; exact SemTyEquiv.symm hRefEq, hBaseAR⟩
  | .space _, _, _, _, _, _, hBase
  | .cap, _, _, _, _, _, hBase
  | .intTy _, _, _, _, _, _, hBase
  | .unitTy, _, _, _, _, _, hBase
  | .unitLit, _, _, _, _, _, hBase
  | .boolTy, _, _, _, _, _, hBase
  | .boolLit _, _, _, _, _, _, hBase
  | .neverTy, _, _, _, _, _, hBase
  | .capRef _, _, _, _, _, _, hBase
  | .pi _ _ _ _, _, _, _, _, _, hBase
  | .lam _, _, _, _, _, _, hBase
  | .intLit _, _, _, _, _, _, hBase
  | .tupleLit _, _, _, _, _, _, hBase
  | .refineMk _ _, _, _, _, _, _, hBase
  | .liftTy _ _, _, _, _, _, _, hBase
  | .lift _, _, _, _, _, _, hBase
  | .prop, _, _, _, _, _, hBase
  | .propTrue, _, _, _, _, _, hBase
  | .propAnd _ _, _, _, _, _, _, hBase
  | .isTrue _, _, _, _, _, _, hBase
  | .trueIntro, _, _, _, _, _, hBase => by
    simp [baseOfVal] at hBase
  | .neu n, _, _, _, _, _, hBase => by
    cases n <;> simp [baseOfVal] at hBase

private theorem nextAsProp_isSome_of_codeProp.{u}
    {prog : CProgram} {L : SemLayer.{u} prog}
    {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}}
    {A : SemType.{u + 1}} (c : NextCode prog L Atom elAtom A)
    (h : (nextCodePropOf c).isSome = true) :
    (nextAsProp ⟨A, c⟩).isSome = true := by
  cases c with
  | lower p =>
    dsimp only [nextCodePropOf] at h
    dsimp only [nextAsProp]
    cases hP : L.asProp p with
    | none => simp [hP] at h
    | some _ => rfl
  | up v =>
    dsimp only [nextCodePropOf] at h
    dsimp only [nextAsProp]
    split
    · rename_i hV; rw [hV] at h; cases h
    · rfl

mutual
  private theorem baseView0_subsingleton_of_prop {prog : CProgram} :
      ∀ {A : SemType.{0}} (v : BaseView0 prog A),
        v.propOf.isSome → Subsingleton A.Carrier
    | _, .int _, h => by simp [BaseView0.propOf] at h
    | _, .bool, h => by simp [BaseView0.propOf] at h
    | _, .unit, h => by simp [BaseView0.propOf] at h
    | _, .never, h => by simp [BaseView0.propOf] at h
    | _, .tuple _ _, h => by simp [BaseView0.propOf] at h
    | _, .lift0 _, h => by simp [BaseView0.propOf] at h
    | _, .piP0 _ vB, h => by
      dsimp only [BaseView0.propOf] at h
      split at h
      · rename_i hAll
        exact ⟨fun f1 f2 => Subtype.ext (funext fun a =>
          @Subsingleton.elim _
            (tyView0_subsingleton_of_prop (vB a) (hAll a))
            (f1.val a) (f2.val a))⟩
      · cases h
    | _, .pi00 _ vB, h => by
      dsimp only [BaseView0.propOf] at h
      split at h
      · rename_i hAll
        exact ⟨fun f1 f2 => Subtype.ext (funext fun a =>
          @Subsingleton.elim _
            (tyView0_subsingleton_of_prop (vB a) (hAll a))
            (f1.val a) (f2.val a))⟩
      · cases h

  private theorem tyView0_subsingleton_of_prop {prog : CProgram} :
      ∀ {A : SemType.{0}} (v : TyView0 prog A),
        v.propOf.isSome → Subsingleton A.Carrier
    | _, .base b, h => baseView0_subsingleton_of_prop b h
    | _, .refine b _, h => by
      dsimp only [TyView0.propOf] at h
      cases hb : b.propOf with
      | none => simp [hb] at h
      | some _ =>
        haveI := baseView0_subsingleton_of_prop b (by simp [hb])
        exact ⟨fun x1 x2 => Subtype.ext (Subsingleton.elim x1.1 x2.1)⟩
end

mutual
  private theorem nextCode_subsingleton_of_prop.{u}
      {prog : CProgram} {L : SemLayer.{u} prog}
      {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}}
      (hL : ∀ p : L.Code, (L.asProp p).isSome → Subsingleton (L.el p).Carrier) :
      ∀ {A : SemType.{u + 1}} (c : NextCode prog L Atom elAtom A),
        (nextAsProp ⟨A, c⟩).isSome → Subsingleton A.Carrier
    | _, .lower p, h => by
      dsimp only [nextAsProp] at h
      cases hP : L.asProp p with
      | none => simp [hP] at h
      | some _ =>
        exact ⟨fun x1 x2 => ULift.ext
          (@Subsingleton.elim _ (hL p (by simp [hP])) x1.down x2.down)⟩
    | _, .up v, h =>
      nextView_subsingleton_of_prop hL v (by
        dsimp only [nextAsProp, nextCodePropOf] at h
        split at h
        · cases h
        · rename_i hV
          simp [hV])

  private theorem nextView_subsingleton_of_prop.{u}
      {prog : CProgram} {L : SemLayer.{u} prog}
      {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}}
      (hL : ∀ p : L.Code, (L.asProp p).isSome → Subsingleton (L.el p).Carrier) :
      ∀ {A : SemType.{u + 1}} (v : NextView prog L Atom elAtom A),
        (nextViewPropOf v).isSome → Subsingleton A.Carrier
    | _, .atom _, h => by simp [nextViewPropOf] at h
    | _, .lift _, h => by simp [nextViewPropOf] at h
    | _, .pi _ vB, h => by
      dsimp only [nextViewPropOf] at h
      split at h
      · rename_i hAll
        exact ⟨fun f1 f2 => Subtype.ext (funext fun a =>
          @Subsingleton.elim _
            (nextCode_subsingleton_of_prop hL (vB a)
              (nextAsProp_isSome_of_codeProp (vB a) (hAll a)))
            (f1.val a) (f2.val a))⟩
      · cases h
end

private theorem ty0OrP_subsingleton_of_prop {prog : CProgram}
    (T : Ty0OrP prog) (h : ((layer0 prog).asProp T).isSome) :
    Subsingleton ((layer0 prog).el T).Carrier := by
  cases T with
  | prop _ =>
    exact ⟨fun x1 x2 => by rcases x1 with ⟨_⟩; rcases x2 with ⟨_⟩; rfl⟩
  | s0 _ v =>
    have hV : v.propOf.isSome := by
      simpa [layer0, layer0AsProp] using
        (by
          dsimp only [layer0, layer0AsProp] at h
          split at h
          · cases h
          · rename_i hP; simp [Ty0OrP.propOf] at hP; simp [hP])
    exact tyView0_subsingleton_of_prop v hV

mutual
  private theorem tupleTail0_valEq_eq {prog : CProgram} :
      ∀ {n : Nat} {T : TupleSem} (vT : TupleTail0 prog n T)
        (x1 x2 : T.Carrier), TailValEq0 vT vT x1 x2 → x1 = x2
    | _, _, .last vA, x1, x2, h => baseView0_valEq_eq vA x1 x2 h
    | _, _, .cons vA vR, ⟨a1, r1⟩, ⟨a2, r2⟩, h => by
      obtain ⟨ha, hr⟩ := h
      have hEq := baseView0_valEq_eq vA a1 a2 ha
      subst hEq
      congr 1
      exact tupleTail0_valEq_eq (vR a1) r1 r2 hr

  private theorem baseView0_valEq_eq {prog : CProgram} :
      ∀ {A : SemType.{0}} (v : BaseView0 prog A) (x1 x2 : A.Carrier),
        BaseValEq0 v v x1 x2 → x1 = x2
    | _, .int _, x1, x2, h => by obtain ⟨h0, hEq⟩ := h; cases h0; exact hEq
    | _, .bool, x1, x2, h => h
    | _, .unit, x1, x2, _ => by cases x1; cases x2; rfl
    | _, .never, x1, _, _ => PEmpty.elim x1
    | _, .tuple _ vT, x1, x2, h => tupleTail0_valEq_eq vT x1 x2 h
    | _, .lift0 vA, x1, x2, h =>
      ULift.ext (tyView0_valEq_eq vA x1.down x2.down h)
    | _, .piP0 _ vB, f1, f2, h =>
      Subtype.ext (funext fun a =>
        tyView0_valEq_eq (vB a) (f1.val a) (f2.val a) (h a a))
    | _, .pi00 vA vB, f1, f2, h =>
      Subtype.ext (funext fun a =>
        tyView0_valEq_eq (vB a) (f1.val a) (f2.val a)
          (h a a ((layer0 prog).reflV (.s0 _ vA) a)))

  private theorem tyView0_valEq_eq {prog : CProgram} :
      ∀ {A : SemType.{0}} (v : TyView0 prog A) (x1 x2 : A.Carrier),
        ValEq0 v v x1 x2 → x1 = x2
    | _, .base b, x1, x2, h => by
      dsimp only [ValEq0] at h
      cases hb : b.propOf with
      | some _ =>
        haveI := baseView0_subsingleton_of_prop b (by simp [hb])
        exact Subsingleton.elim x1 x2
      | none =>
        rw [hb] at h; exact baseView0_valEq_eq b x1 x2 h
    | _, .refine b _, x1, x2, h => by
      dsimp only [ValEq0] at h
      cases hb : b.propOf with
      | some _ =>
        haveI := baseView0_subsingleton_of_prop b (by simp [hb])
        exact Subtype.ext (Subsingleton.elim x1.1 x2.1)
      | none =>
        rw [hb] at h; exact Subtype.ext (baseView0_valEq_eq b x1.1 x2.1 h)
end

private theorem ty0OrP_valEq_eq {prog : CProgram}
    (T : Ty0OrP prog) (x1 x2 : ((layer0 prog).el T).Carrier)
    (h : (layer0 prog).ValEq T T x1 x2) : x1 = x2 := by
  cases T with
  | prop _ =>
    rcases x1 with ⟨_⟩; rcases x2 with ⟨_⟩; rfl
  | s0 _ v =>
    exact tyView0_valEq_eq v x1 x2 h

private theorem nextCode_valEq_eq_of_pred.{u}
    {prog : CProgram} {L : SemLayer.{u} prog}
    {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}}
    (P : L.Code → Prop)
    (hLSub : ∀ p : L.Code, (L.asProp p).isSome →
      Subsingleton (L.el p).Carrier)
    (hPEq : ∀ p : L.Code, P p → ∀ x1 x2, L.ValEq p p x1 x2 → x1 = x2)
    (hPTrans : ∀ p1 p2, L.EqT p1 p2 → P p2 → P p1)
    (hPLift : ∀ p l, P p → L.asLift p = some l → P l.inner)
    (hPPi : ∀ p pi a, P p → L.asPi p = some pi → P (pi.cod a)) :
    ∀ {A : SemType.{u + 1}} (c : NextCode prog L Atom elAtom A),
      (∃ p : L.Code, P p ∧ NextEq c (.lower p)) →
      ∀ (x1 x2 : A.Carrier), NextValEq c c x1 x2 → x1 = x2
  | _, .lower p0, hLow, x1, x2, h => by
    obtain ⟨p, hPp, hEqP⟩ := hLow
    exact ULift.ext (hPEq p0 (hPTrans p0 p hEqP hPp) x1.down x2.down h)
  | _, .up (.atom a), hLow, x1, x2, h => by
    obtain ⟨p, _, hEqP⟩ := hLow
    simp [NextEq, NextEqView] at hEqP
  | _, .up (.lift vA), hLow, x1, x2, h => by
    by_cases hP : (nextViewPropOf (.lift vA)).isSome
    · haveI := nextView_subsingleton_of_prop hLSub (.lift vA) hP
      exact Subsingleton.elim x1 x2
    · obtain ⟨p, hPp, hEqP⟩ := hLow
      dsimp only [NextEq, NextEqView, nextAsLift] at hEqP
      cases hL : L.asLift p with
      | none => simp [hL] at hEqP
      | some l2 =>
        simp only [hL, Option.map] at hEqP
        have hEqA : NextEq vA (.lower l2.inner) := hEqP
        exact ULift.ext (nextCode_valEq_eq_of_pred P hLSub hPEq hPTrans
          hPLift hPPi vA ⟨l2.inner, hPLift p l2 hPp hL, hEqA⟩
          x1.down x2.down h)
  | _, .up (.pi vA vB), hLow, x1, x2, h => by
    by_cases hP : (nextViewPropOf (.pi vA vB)).isSome
    · haveI := nextView_subsingleton_of_prop hLSub (.pi vA vB) hP
      exact Subsingleton.elim x1 x2
    · obtain ⟨p, hPp, hEqP⟩ := hLow
      dsimp only [NextEq, NextEqView, nextAsPi] at hEqP
      have hNone : nextViewPropOf (.pi vA vB) = none := by
        cases hO : nextViewPropOf (.pi vA vB)
        · rfl
        · simp [hO] at hP
      rw [hNone] at hEqP
      cases hPi : L.asPi p with
      | none => simp [hPi] at hEqP
      | some pi2 =>
        simp only [hPi, Option.map] at hEqP
        obtain ⟨hDom, hCod⟩ := hEqP
        have hNotAll : ¬ ∀ a, (nextCodePropOf (vB a)).isSome := by
          intro hAll
          have hSome : (nextViewPropOf (.pi vA vB)).isSome = true := by
            unfold nextViewPropOf; simp [hAll]
          rw [hNone] at hSome; cases hSome
        dsimp only [NextValEq, NextValEqView] at h
        rw [hNone] at h
        simp only [nextAsPi, hNotAll, ↓reduceIte] at h
        refine Subtype.ext (funext fun a => ?_)
        have hDomSym := (nextLayer L Atom elAtom).symm ⟨_, vA⟩
          ⟨_, .lower pi2.dom⟩ hDom
        have hBijDom := ((nextLayer L Atom elAtom).bij
          ⟨_, .lower pi2.dom⟩ ⟨_, vA⟩ hDomSym)
        obtain ⟨a_p, ha_p⟩ := hBijDom.surj a
        have ha_p' : (nextLayer L Atom elAtom).ValEq ⟨_, vA⟩
            ⟨_, .lower pi2.dom⟩ a a_p :=
          ((nextLayer L Atom elAtom).symmV ⟨_, .lower pi2.dom⟩ ⟨_, vA⟩
            hDomSym a_p a).mp ha_p
        have hCodAt : NextEq (vB a) (.lower (pi2.cod a_p.down)) :=
          hCod a a_p ha_p'
        have hReflA : NextValEq vA vA a a :=
          (nextLayer L Atom elAtom).reflV ⟨_, vA⟩ a
        exact nextCode_valEq_eq_of_pred P hLSub hPEq hPTrans hPLift hPPi
          (vB a) ⟨pi2.cod a_p.down, hPPi p pi2 a_p.down hPp hPi, hCodAt⟩
          (x1.val a) (x2.val a) (h a a hReflA)

private theorem sortedCode_valEq_eq_of_equiv_s0_or_prop {prog : CProgram}
    {sort1 sort2 : TySort} (hs2 : sort2 = .prop ∨ sort2 = .s0)
    {C1 : SortedCode prog sort1} {C2 : SortedCode prog sort2}
    (hEq : SemTyEquiv (SemTy.ofSorted C1) (SemTy.ofSorted C2))
    (x1 x2 : SemVal (SemTy.ofSorted C1))
    (hV : SemValEquiv (SemTy.ofSorted C1) (SemTy.ofSorted C1) x1 x2) :
    x1 = x2 := by
  have h1Sub := ty0OrP_subsingleton_of_prop (prog := prog)
  have h1Eq := ty0OrP_valEq_eq (prog := prog)
  have h2Sub : ∀ p : Layer1Code prog, ((layer1 prog).asProp p).isSome →
      Subsingleton ((layer1 prog).el p).Carrier := fun p hp =>
    nextCode_subsingleton_of_prop h1Sub p.2 hp
  let P1 : Layer1Code prog → Prop := fun p =>
    ∃ q : Ty0OrP prog, (layer1 prog).EqT p ⟨_, NextCode.lower q⟩
  have hP1Eq : ∀ p, P1 p → ∀ y1 y2, (layer1 prog).ValEq p p y1 y2 →
      y1 = y2 := by
    rintro ⟨_, pc⟩ ⟨q, hq⟩ y1 y2 hy
    exact nextCode_valEq_eq_of_pred (fun _ => True) h1Sub
      (fun p0 _ => h1Eq p0) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
      pc ⟨q, trivial, hq⟩ y1 y2 hy
  have hP1Trans : ∀ p1 p2, (layer1 prog).EqT p1 p2 → P1 p2 → P1 p1 := by
    rintro p1 p2 h12 ⟨q, hq⟩
    exact ⟨q, (layer1 prog).trans p1 p2 ⟨_, NextCode.lower q⟩ h12 hq⟩
  have hP1Lift : ∀ p l, P1 p → (layer1 prog).asLift p = some l →
      P1 l.inner := by
    rintro p l ⟨q, hq⟩ hL
    have hIff := ((layer1 prog).eq_lift_iff l hL).mp hq
    dsimp only [layer1, nextLayer, nextAsLift] at hIff
    cases hLq : (layer0 prog).asLift q with
    | none => simp [hLq] at hIff
    | some lq =>
      simp only [hLq, Option.map] at hIff
      exact ⟨lq.inner, hIff⟩
  have hP1Pi : ∀ p pi a, P1 p → (layer1 prog).asPi p = some pi →
      P1 (pi.cod a) := by
    rintro p pi a ⟨q, hq⟩ hPi
    have hIff := ((layer1 prog).eq_pi_iff pi hPi).mp hq
    dsimp only [layer1, nextLayer, nextAsPi] at hIff
    cases hPq : (layer0 prog).asPi q with
    | none => simp [hPq] at hIff
    | some pq =>
      simp only [hPq, Option.map] at hIff
      have hDomSym := (layer1 prog).symm pi.dom
        ⟨_, NextCode.lower pq.dom⟩ hIff.1
      obtain ⟨a', ha'⟩ := ((layer1 prog).bij _ _ hDomSym).surj a
      have ha'' := ((layer1 prog).symmV ⟨_, NextCode.lower pq.dom⟩ pi.dom
        hDomSym a' a).mp ha'
      exact ⟨pq.cod a'.down, hIff.2 a a' ha''⟩
  have hLow2 : ∃ p : Layer1Code prog, P1 p ∧ NextEq C1.toCode.2 (.lower p) := by
    rcases hs2 with rfl | rfl
    · cases C2 with | prop p =>
      let p1 : Layer1Code prog := ⟨_, NextCode.lower (Ty0OrP.prop p)⟩
      exact ⟨p1, ⟨Ty0OrP.prop p, (layer1 prog).refl p1⟩, hEq⟩
    · cases C2 with | s0 t =>
      let p1 : Layer1Code prog := ⟨_, NextCode.lower (Ty0OrP.s0 t.1 t.2)⟩
      exact ⟨p1, ⟨Ty0OrP.s0 t.1 t.2, (layer1 prog).refl p1⟩, hEq⟩
  rcases hLow2 with ⟨p, hPp, hEqP⟩
  cases C1 with
  | prop _ =>
    rcases x1 with ⟨⟨⟨⟨_⟩⟩⟩⟩; rcases x2 with ⟨⟨⟨⟨_⟩⟩⟩⟩; rfl
  | s0 t1 =>
    exact ULift.ext (ULift.ext (ULift.ext (tyView0_valEq_eq t1.2 _ _ hV)))
  | s1 t1 =>
    exact ULift.ext (nextCode_valEq_eq_of_pred P1 h2Sub hP1Eq
      hP1Trans hP1Lift hP1Pi (SortedCode.s1 t1).toCode.snd ⟨p, hPp, hEqP⟩
      x1.down x2.down hV)
  | s2 t1 =>
    exact ULift.ext (nextCode_valEq_eq_of_pred P1 h2Sub hP1Eq
      hP1Trans hP1Lift hP1Pi (.up t1.2) ⟨p, hPp, hEqP⟩ x1.down x2.down hV)

private theorem valSortIsSpace0_sound {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ) :
    ∀ {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
      {v : Val} {T : SemTy prog},
      SEnvValidStrict prog Δ lvl ρ tyEnv →
      valSortIsSpace0 fuel prog tyEnv v = .ok true →
      EvalTySem prog Δ lvl ρ v T →
      ∃ A : Space0Ty prog, SemTyEquiv T (SemTy.ofSorted (.s0 A))
  | lvl, ρ, tyEnv, v, T, hEnv, hS0, hTy => by
    cases fuel with
    | zero => simp [valSortIsSpace0] at hS0
    | succ fuel' =>
      cases v with
      | intTy ty =>
        exact ⟨⟨SemType.int ty, .base (.int ty)⟩,
          SemTyEquiv.symm (evalTySem_inv_base.1 ty hTy)⟩
      | unitTy =>
        exact ⟨⟨SemType.unit, .base .unit⟩,
          SemTyEquiv.symm (evalTySem_inv_base.2.1 hTy)⟩
      | boolTy =>
        exact ⟨⟨SemType.bool, .base .bool⟩,
          SemTyEquiv.symm (evalTySem_inv_base.2.2.1 hTy)⟩
      | neverTy =>
        exact ⟨⟨SemType.never, .base .never⟩,
          SemTyEquiv.symm (evalTySem_inv_base.2.2.2.1 hTy)⟩
      | tupleTy _ _ _ =>
        obtain ⟨_, _, rest, _, T1, vT1, P1, _, _, _, hOr⟩ :=
          evalTySem_inv_tupleTy hTy
        rcases hOr with ⟨rfl, hTEq⟩ | ⟨rfl, hTEq⟩
        · cases hMk : SortedCode.mkTupleFull rest.length vT1 P1 with
          | s0 A => rw [hMk] at hTEq; exact ⟨A, SemTyEquiv.symm hTEq⟩
        · cases hMk : SortedCode.mkTuple rest.length vT1 with
          | s0 A => rw [hMk] at hTEq; exact ⟨A, SemTyEquiv.symm hTEq⟩
      | refineTy _ _ =>
        obtain ⟨A0, P0, _, _, _, _, _, _, hRefEq⟩ := evalTySem_inv_refineTy hTy
        cases hMk : (SortedCode.s0 A0).mkRefine P0 with
        | s0 A => rw [hMk] at hRefEq; exact ⟨A, SemTyEquiv.symm hRefEq⟩
      | liftTy d t =>
        unfold valSortIsSpace0 at hS0; dsimp only at hS0
        split at hS0
        · rename_i hd
          have hd0 : d = 0 := beq_iff_eq.mp hd
          subst hd0
          obtain ⟨sA, sO, A, hLift, _, hTyV, hLEq⟩ := evalTySem_inv_liftTy hTy
          obtain ⟨A0, hA0⟩ := valSortIsSpace0_sound hDefValid hEnv hS0
            (.sort hTyV (SortedCode.unpack_pack _))
          have hLiftEq := SortedCode.mkLift_equiv 0 0 hLift rfl hA0
          cases hMk : SortedCode.mkLift 0 (SortedCode.s0 A0) rfl with
          | s0 Aout =>
            rw [hMk] at hLiftEq
            exact ⟨Aout, SemTyEquiv.trans (SemTyEquiv.symm hLEq) hLiftEq⟩
        · cases hS0
      | pi pk m dom codCl =>
        cases pk with
        | cap => simp [valSortIsSpace0] at hS0
        | pure =>
          rcases codCl with ⟨codEnv, codBody⟩
          unfold valSortIsSpace0 at hS0; dsimp only at hS0
          obtain ⟨domIsProp, hDomP, h1⟩ := except_bind_ok hS0
          obtain ⟨_, sA, sB, A, B, sEnv, cDom, cCod, hDom, hClE, hCod,
            hPiEq⟩ := evalTySem_inv_pi hTy
          have hPiRes : ∃ (cod : Val),
              applyClosure fuel' prog ⟨codEnv, codBody⟩
                  (.neu (.var tyEnv.length)) = .ok cod ∧
              valSortIsSpace0 fuel' prog (dom :: tyEnv) cod = .ok true ∧
              ∃ (sA0 : TySort) (hsA0 : sA0 = .prop ∨ sA0 = .s0)
                (A0 : SortedCode prog sA0),
                SemTyEquiv (SemTy.ofSorted A) (SemTy.ofSorted A0) := by
            cases domIsProp with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h1
              obtain ⟨domOk, hDomOk, h2⟩ := except_bind_ok h1
              cases domOk
              · cases h2
              · obtain ⟨cod, hCodApp, hCodS0⟩ := except_bind_ok h2
                obtain ⟨A0, hA0⟩ := valSortIsSpace0_sound hDefValid hEnv hDomOk
                  (.sort hDom (SortedCode.unpack_pack A))
                exact ⟨cod, hCodApp, hCodS0, .s0, Or.inr rfl, .s0 A0, hA0⟩
            | true =>
              simp only [↓reduceIte, Bind.bind, Except.bind, Bool.not_true,
                Bool.false_eq_true] at h1
              obtain ⟨cod, hCodApp, hCodS0⟩ := except_bind_ok h1
              obtain ⟨p, _, _, hPEq⟩ := isPropVal_sound hDefValid
                hEnv hDomP hDom
              exact ⟨cod, hCodApp, hCodS0, .prop, Or.inl rfl, .prop p,
                SemTyEquiv.trans (SemTyEquiv.symm (SortedCode.unpack_pack A))
                  (SemTyEquiv.symm hPEq)⟩
          obtain ⟨cod, hCodApp, hCodS0, sA0, hsA0, A0, hA0⟩ := hPiRes
          have hCodAll : ∀ a1 : SemVal (SemTy.ofSorted A),
              ∃ B_cod : Space0Ty prog,
                SemTyEquiv (SemTy.ofSorted (B a1))
                  (SemTy.ofSorted (.s0 B_cod)) := by
            intro a1
            obtain ⟨cA, hRel⟩ := (SemTy.ofSorted A).toSemType.realized a1
            let e : SemEntry prog := ⟨SemTy.ofSorted A, a1, cA, hRel⟩
            have hEnv' := hEnv.push (e := e)
              (.sort hDom (SortedCode.unpack_pack A))
            have hFresh : EvalValSem prog Δ (lvl + 1)
                (updateAssign ρ lvl e) (.neu (.var tyEnv.length))
                (SemTy.ofSorted A) a1 cA := by
              rw [hEnv.1]; exact EvalValSem.freshVar e
            have hCodEv := applyClosure_sound_sem hDefValid hRel hCodApp
              (hClE.extend e) hFresh (hCod a1 cA hRel)
            exact valSortIsSpace0_sound hDefValid hEnv' hCodS0
              (.sort hCodEv (SortedCode.unpack_pack (B a1)))
          let B0 : SemVal (SemTy.ofSorted A0) → SortedCode prog .s0 :=
            fun a2 => .s0 (Classical.choose (hCodAll (hA0.symm.transport a2)))
          have hB0 : ∀ a1 a2,
              SemValEquiv (SemTy.ofSorted A) (SemTy.ofSorted A0) a1 a2 →
              SemTyEquiv (SemTy.ofSorted (B a1))
                (SemTy.ofSorted (B0 a2)) := by
            intro a1 a2 hA12
            let a1' := hA0.symm.transport a2
            have hA1' : SemValEquiv (SemTy.ofSorted A0) (SemTy.ofSorted A)
                a2 a1' := hA0.symm.transport_spec a2
            have hEq11' := SemValEquiv.trans hA0 (SemTyEquiv.symm hA0)
              hA12 hA1'
            have hEq1 := sortedCode_valEq_eq_of_equiv_s0_or_prop hsA0 hA0
              a1 a1' hEq11'
            rw [hEq1]
            exact Classical.choose_spec (hCodAll a1')
          have hPiEquiv := SortedCode.mkPi_equiv hA0 hB0
          rcases hsA0 with rfl | rfl
          · cases hMk : SortedCode.mkPi A0 B0 with
            | s0 Api =>
              rw [hMk] at hPiEquiv
              exact ⟨Api, SemTyEquiv.trans (SemTyEquiv.symm hPiEq) hPiEquiv⟩
          · cases hMk : SortedCode.mkPi A0 B0 with
            | s0 Api =>
              rw [hMk] at hPiEquiv
              exact ⟨Api, SemTyEquiv.trans (SemTyEquiv.symm hPiEq) hPiEquiv⟩
      | neu n =>
        cases n with
        | baseOf n0 =>
          cases hTy with
          | sort hV hEq =>
            obtain ⟨_, _, hRaw, hT0, hV0⟩ := hV
            cases hRaw with
            | ofProp _ _ =>
              exact False.elim (not_isPropTy_sortTy _ ⟨_, SemTyEquiv.symm hT0⟩)
            | unrefineNeu _ _ _ =>
              exact False.elim (not_semTyEquiv_s0_sortTy _ _ hT0)
            | neu hN =>
              cases hN with
              | baseOf _ _ _ _ =>
                have hs := SemTyEquiv.sortTy_eq hT0; subst hs
                cases hU : SortedCode.unpack .s0 _ with
                | s0 A => rw [hU] at hEq; exact ⟨A, SemTyEquiv.symm hEq⟩
              | recApp _ hEq _ _ _ _ _ _ _ _ _ _ =>
                exfalso; exact foldl_app_head_ne hEq (fun _ _ h => by cases h)
                  (fun h => by cases h)
        | var _ | defRef _ | app _ _ | primBin _ _ _ _ | unitRec _ _ _
        | boolRec _ _ _ _ | neverRec _ _ | trapAbort _ _ | tupleProj _ _ _
        | predOf _ _ | unrefine _ | proofOf _ | lower _ | falseElim _
        | divUnchecked _ _ _ _ _ _ =>
          unfold valSortIsSpace0 at hS0
          obtain ⟨opt, hNT, hOk⟩ := except_bind_ok hS0
          cases opt with
          | none => cases hOk
          | some outTy =>
            cases outTy with
            | space k =>
              cases k with
              | succ _ => simp at hOk
              | zero =>
                cases hTy with
                | sort hV hEq =>
                  obtain ⟨_, _, hRaw, hT0, hV0⟩ := hV
                  cases hRaw with
                  | ofProp _ _ =>
                    exact False.elim
                      (not_isPropTy_sortTy _ ⟨_, SemTyEquiv.symm hT0⟩)
                  | unrefineNeu _ _ _ =>
                    exact False.elim (not_semTyEquiv_s0_sortTy _ _ hT0)
                  | neu hN =>
                    rcases neutralType_sound_strict hDefValid hEnv hNT hN with
                      hPr | hOut
                    · exact False.elim
                        (not_isPropTy_sortTy _ (hPr.of_equiv hT0))
                    · have hS0Eq := sortOfSpace_spec hOut
                      obtain ⟨s', hNe', hNat', hSEq⟩ := hS0Eq
                      have hs0 : s' = .s0 := by
                        cases s' <;> simp [TySort.toNat] at hNe' hNat' <;> rfl
                      subst hs0
                      have hs := SemTyEquiv.sortTy_eq (SemTyEquiv.trans
                        (SemTyEquiv.symm hSEq) hT0)
                      subst hs
                      cases hU : SortedCode.unpack .s0 _ with
                      | s0 A => rw [hU] at hEq; exact ⟨A, SemTyEquiv.symm hEq⟩
            | _ => simp at hOk
      | space _ | cap | unitLit | boolLit _ | capRef _ | lam _ | intLit _
      | tupleLit _ | refineMk _ _ | lift _ | prop | propTrue | propAnd _ _
      | isTrue _ | trueIntro =>
        simp [valSortIsSpace0] at hS0

private theorem valSortIsSpace0_base_pred {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    {v : Val} {T : SemTy prog}
    (hEnv : SEnvValidStrict prog Δ lvl ρ tyEnv)
    (hS0 : valSortIsSpace0 fuel prog tyEnv v = .ok true)
    (hTy : EvalTySem prog Δ lvl ρ v T) :
    ∃ A0 : Space0Ty prog,
      SemTyEquiv T (SemTy.ofSorted (.s0 A0)) ∧
      ((∃ c, EvalValSem prog Δ lvl ρ v (SemTy.sortTy .s0)
          (SortedCode.s0 A0).pack c) ∨
        (∃ b0 : BaseView0 prog A0.1,
          A0.2 = .base b0 ∧
          ((∃ m d c, v = .pi .pure m d c) ∨ (∃ t, v = .liftTy 0 t)) ∧
          baseOfVal v = .ok v ∧
          ∀ f' vv out, predOfVal f' prog v vv = .ok out →
            out = .propTrue)) := by
  cases fuel with
  | zero => simp [valSortIsSpace0] at hS0
  | succ fuel' =>
    cases v with
    | intTy _ | unitTy | boolTy | neverTy | tupleTy _ _ _ | refineTy _ _ =>
      cases hTy with
      | sort hV hEq =>
        rename_i s q _
        have hS0Eq : s = .s0 := by
          obtain ⟨_, _, hRaw, hT0, _⟩ := hV
          cases hRaw <;> first
            | exact False.elim (not_isPropTy_sortTy _ ⟨_, SemTyEquiv.symm hT0⟩)
            | exact False.elim (not_semTyEquiv_s0_sortTy _ _ hT0)
            | exact (SemTyEquiv.symm hT0).sortTy_eq
        subst hS0Eq
        cases hU : SortedCode.unpack .s0 q with
        | s0 A0 =>
          have hPack := SortedCode.pack_unpack .s0 q
          rw [hU] at hPack
          exact ⟨A0, by rw [← hU]; exact SemTyEquiv.symm hEq,
            Or.inl ⟨_, by rw [← hPack] at hV; exact hV⟩⟩
    | liftTy d t =>
      unfold valSortIsSpace0 at hS0; dsimp only at hS0
      split at hS0
      · rename_i hd
        have hd0 : d = 0 := beq_iff_eq.mp hd
        subst hd0
        obtain ⟨_, _, _, hLift, _, hTyV, hLEq⟩ := evalTySem_inv_liftTy hTy
        obtain ⟨A0, hA0⟩ := valSortIsSpace0_sound hDefValid hEnv hS0
          (.sort hTyV (SortedCode.unpack_pack _))
        have hLiftEq := SortedCode.mkLift_equiv 0 0 hLift rfl hA0
        exact ⟨⟨_, .base (.lift0 A0.2)⟩,
          SemTyEquiv.trans (SemTyEquiv.symm hLEq) hLiftEq,
          Or.inr ⟨.lift0 A0.2, rfl, Or.inr ⟨t, rfl⟩,
            by unfold baseOfVal; rfl,
            fun f' vv out hP => by
              cases f' with
              | zero => unfold predOfVal at hP; cases hP
              | succ _ =>
                simp only [predOfVal, Except.ok.injEq] at hP
                exact hP.symm⟩⟩
      · cases hS0
    | pi pk m dom codCl =>
      cases pk with
      | cap => simp [valSortIsSpace0] at hS0
      | pure =>
        rcases codCl with ⟨codEnv, codBody⟩
        unfold valSortIsSpace0 at hS0; dsimp only at hS0
        obtain ⟨domIsProp, hDomP, h1⟩ := except_bind_ok hS0
        obtain ⟨_, _, _, A, B, sEnv, _, _, hDom, hClE, hCod, hPiEq⟩ :=
          evalTySem_inv_pi hTy
        have hPiRes : ∃ (cod : Val),
            applyClosure fuel' prog ⟨codEnv, codBody⟩
                (.neu (.var tyEnv.length)) = .ok cod ∧
            valSortIsSpace0 fuel' prog (dom :: tyEnv) cod = .ok true ∧
            ∃ (sA0 : TySort) (hsA0 : sA0 = .prop ∨ sA0 = .s0)
              (A0 : SortedCode prog sA0),
              SemTyEquiv (SemTy.ofSorted A) (SemTy.ofSorted A0) := by
          cases domIsProp with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h1
            obtain ⟨domOk, hDomOk, h2⟩ := except_bind_ok h1
            cases domOk
            · cases h2
            · obtain ⟨cod, hCodApp, hCodS0⟩ := except_bind_ok h2
              obtain ⟨A0, hA0⟩ := valSortIsSpace0_sound hDefValid hEnv hDomOk
                (.sort hDom (SortedCode.unpack_pack A))
              exact ⟨cod, hCodApp, hCodS0, .s0, Or.inr rfl, .s0 A0, hA0⟩
          | true =>
            simp only [↓reduceIte, Bind.bind, Except.bind, Bool.not_true,
              Bool.false_eq_true] at h1
            obtain ⟨cod, hCodApp, hCodS0⟩ := except_bind_ok h1
            obtain ⟨p, _, _, hPEq⟩ := isPropVal_sound hDefValid
              hEnv hDomP hDom
            exact ⟨cod, hCodApp, hCodS0, .prop, Or.inl rfl, .prop p,
              SemTyEquiv.trans (SemTyEquiv.symm (SortedCode.unpack_pack A))
                (SemTyEquiv.symm hPEq)⟩
        obtain ⟨cod, hCodApp, hCodS0, sA0, hsA0, A0, hA0⟩ := hPiRes
        have hCodAll : ∀ a1 : SemVal (SemTy.ofSorted A),
            ∃ B_cod : Space0Ty prog,
              SemTyEquiv (SemTy.ofSorted (B a1))
                (SemTy.ofSorted (.s0 B_cod)) := by
          intro a1
          obtain ⟨cA, hRel⟩ := (SemTy.ofSorted A).toSemType.realized a1
          let e : SemEntry prog := ⟨SemTy.ofSorted A, a1, cA, hRel⟩
          have hEnv' := hEnv.push (e := e)
            (.sort hDom (SortedCode.unpack_pack A))
          have hFresh : EvalValSem prog Δ (lvl + 1)
              (updateAssign ρ lvl e) (.neu (.var tyEnv.length))
              (SemTy.ofSorted A) a1 cA := by
            rw [hEnv.1]; exact EvalValSem.freshVar e
          have hCodEv := applyClosure_sound_sem hDefValid hRel hCodApp
            (hClE.extend e) hFresh (hCod a1 cA hRel)
          exact valSortIsSpace0_sound hDefValid hEnv' hCodS0
            (.sort hCodEv (SortedCode.unpack_pack (B a1)))
        let B0 : SemVal (SemTy.ofSorted A0) → SortedCode prog .s0 :=
          fun a2 => .s0 (Classical.choose (hCodAll (hA0.symm.transport a2)))
        have hB0 : ∀ a1 a2,
            SemValEquiv (SemTy.ofSorted A) (SemTy.ofSorted A0) a1 a2 →
            SemTyEquiv (SemTy.ofSorted (B a1))
              (SemTy.ofSorted (B0 a2)) := by
          intro a1 a2 hA12
          let a1' := hA0.symm.transport a2
          have hA1' : SemValEquiv (SemTy.ofSorted A0) (SemTy.ofSorted A)
              a2 a1' := hA0.symm.transport_spec a2
          have hEq11' := SemValEquiv.trans hA0 (SemTyEquiv.symm hA0)
            hA12 hA1'
          have hEq1 := sortedCode_valEq_eq_of_equiv_s0_or_prop hsA0 hA0
            a1 a1' hEq11'
          rw [hEq1]
          exact Classical.choose_spec (hCodAll a1')
        have hPiEquiv := SortedCode.mkPi_equiv hA0 hB0
        have hPredPi : ∀ f' vv out,
            predOfVal f' prog (.pi .pure m dom ⟨codEnv, codBody⟩) vv =
              .ok out → out = .propTrue := by
          intro f' vv out hP
          cases f' with
          | zero => unfold predOfVal at hP; cases hP
          | succ _ =>
            simp only [predOfVal, Except.ok.injEq] at hP
            exact hP.symm
        rcases hsA0 with rfl | rfl
        · cases A0 with | prop p =>
          cases hMk : SortedCode.mkPi (SortedCode.prop p) B0 with
          | s0 Api =>
            have hBase : ∃ b0, Api.2 = .base b0 := by
              dsimp only [SortedCode.mkPi] at hMk
              cases hMk
              exact ⟨_, rfl⟩
            obtain ⟨b0, hB0Eq⟩ := hBase
            rw [hMk] at hPiEquiv
            exact ⟨Api, SemTyEquiv.trans (SemTyEquiv.symm hPiEq) hPiEquiv,
              Or.inr ⟨b0, hB0Eq, Or.inl ⟨m, dom, ⟨codEnv, codBody⟩, rfl⟩,
                by unfold baseOfVal; rfl, hPredPi⟩⟩
        · cases A0 with | s0 tA =>
          cases hMk : SortedCode.mkPi (SortedCode.s0 tA) B0 with
          | s0 Api =>
            have hBase : ∃ b0, Api.2 = .base b0 := by
              dsimp only [SortedCode.mkPi] at hMk
              cases hMk
              exact ⟨_, rfl⟩
            obtain ⟨b0, hB0Eq⟩ := hBase
            rw [hMk] at hPiEquiv
            exact ⟨Api, SemTyEquiv.trans (SemTyEquiv.symm hPiEq) hPiEquiv,
              Or.inr ⟨b0, hB0Eq, Or.inl ⟨m, dom, ⟨codEnv, codBody⟩, rfl⟩,
                by unfold baseOfVal; rfl, hPredPi⟩⟩
    | neu n =>
      cases n with
      | baseOf n0 =>
        cases hTy with
        | sort hV hEq =>
          rename_i s q _
          have hS0Eq : s = .s0 := by
            obtain ⟨_, _, hRaw, hT0, _⟩ := hV
            cases hRaw with
            | ofProp _ _ =>
              exact False.elim (not_isPropTy_sortTy _ ⟨_, SemTyEquiv.symm hT0⟩)
            | unrefineNeu _ _ _ =>
              exact False.elim (not_semTyEquiv_s0_sortTy _ _ hT0)
            | neu hN =>
              cases hN with
              | baseOf _ _ _ _ => exact (SemTyEquiv.symm hT0).sortTy_eq
              | recApp _ hEq _ _ _ _ _ _ _ _ _ _ =>
                exfalso; exact foldl_app_head_ne hEq (fun _ _ h => by cases h)
                  (fun h => by cases h)
          subst hS0Eq
          cases hU : SortedCode.unpack .s0 q with
          | s0 A0 =>
            have hPack := SortedCode.pack_unpack .s0 q
            rw [hU] at hPack
            exact ⟨A0, by rw [← hU]; exact SemTyEquiv.symm hEq,
              Or.inl ⟨_, by rw [← hPack] at hV; exact hV⟩⟩
      | var _ | defRef _ | app _ _ | primBin _ _ _ _ | unitRec _ _ _
      | boolRec _ _ _ _ | neverRec _ _ | trapAbort _ _ | tupleProj _ _ _
      | predOf _ _ | unrefine _ | proofOf _ | lower _ | falseElim _
      | divUnchecked _ _ _ _ _ _ =>
        unfold valSortIsSpace0 at hS0
        obtain ⟨opt, hNT, hOk⟩ := except_bind_ok hS0
        cases opt with
        | none => cases hOk
        | some outTy =>
          cases outTy with
          | space k =>
            cases k with
            | succ _ => simp at hOk
            | zero =>
              cases hTy with
              | sort hV hEq =>
                rename_i s q _
                obtain ⟨_, _, hRaw, hT0, hV0⟩ := hV
                cases hRaw with
                | ofProp _ _ =>
                  exact False.elim
                    (not_isPropTy_sortTy _ ⟨_, SemTyEquiv.symm hT0⟩)
                | unrefineNeu _ _ _ =>
                  exact False.elim (not_semTyEquiv_s0_sortTy _ _ hT0)
                | neu hN =>
                  rcases neutralType_sound_strict hDefValid hEnv hNT hN with
                    hPr | hOut
                  · exact False.elim
                      (not_isPropTy_sortTy _ (hPr.of_equiv hT0))
                  · have hS0Eq := sortOfSpace_spec hOut
                    obtain ⟨s', hNe', hNat', hSEq⟩ := hS0Eq
                    have hs0 : s' = .s0 := by
                      cases s' <;> simp [TySort.toNat] at hNe' hNat' <;> rfl
                    subst hs0
                    have hs := SemTyEquiv.sortTy_eq (SemTyEquiv.trans
                      (SemTyEquiv.symm hSEq) hT0)
                    subst hs
                    cases hU : SortedCode.unpack .s0 q with
                    | s0 A0 =>
                      have hPack := SortedCode.pack_unpack .s0 q
                      rw [hU] at hPack
                      exact ⟨A0, by rw [← hU]; exact SemTyEquiv.symm hEq,
                        Or.inl ⟨_, by
                          rw [hPack]; exact ⟨_, _, .neu hN, hT0, hV0⟩⟩⟩
          | _ => simp at hOk
    | space _ | cap | unitLit | boolLit _ | capRef _ | lam _ | intLit _
    | tupleLit _ | refineMk _ _ | lift _ | prop | propTrue | propAnd _ _
    | isTrue _ | trueIntro =>
      simp [valSortIsSpace0] at hS0

private theorem evalTySem_inv_propAnd_app {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {lV : Val} {qCl : Closure}
    {T : SemTy prog} (h : EvalTySem prog Δ lvl ρ (.propAnd lV qCl) T) :
    ∃ (lp : SemProp) (q : (SemType.ofProp lp).Carrier → SemProp),
      EvalTySem prog Δ lvl ρ lV (.prop lp) ∧
      SemTyEquiv (.prop (SemProp.and lp q)) T ∧
      (∀ (a : (SemType.ofProp lp).Carrier) {fuel : Nat} {argV qVal : Val}
          {cA : CVal},
        EvalValSem prog Δ lvl ρ argV (.prop lp) (SemVal.ofPropCarrier a) cA →
        applyClosure fuel prog qCl argV = .ok qVal →
        EvalTySem prog Δ lvl ρ qVal (.prop (q a))) := by
  cases h with
  | sort hV hEq =>
    obtain ⟨T0, sv0, hRaw, hT, hV0⟩ := hV
    rcases qCl with ⟨qEnv, qBody⟩
    cases hRaw with
    | ofProp _ _ =>
      exact False.elim (not_isPropTy_sortTy _ ⟨_, SemTyEquiv.symm hT⟩)
    | @propAndTrueLeft _ _ _ lp q _ _ _ _ hL hTl hVl hEnv hAll _ _ _ =>
      have hsEq := SemTyEquiv.sortTy_eq hT; subst hsEq
      have hqEq := (SemTy.sortTy_valEq_iff _ _ _).mp hV0; subst hqEq
      have hPEq := SemTyEquiv.trans (SemTyEquiv.symm (SortedCode.unpack_pack
        _)) hEq
      refine ⟨lp, q, .sort ⟨_, _, hL, hTl, hVl⟩ (SortedCode.unpack_pack _),
        hPEq, fun a {fuel argV qVal cA} hArg hApp => ?_⟩
      obtain ⟨_, hSEv⟩ := hAll a cA hArg.toEvalVal.2
      have hEv := applyClosure_sound_sem (A := SortedCode.prop lp)
        hDefValid hArg.toEvalVal.2 hApp hEnv hArg hSEv
      exact .sort hEv (SortedCode.unpack_pack _)
    | @propAndVar1True _ _ lp q _ _ _ eQ _ hL hTl hVl _ _ hQ hAll =>
      have hsEq := SemTyEquiv.sortTy_eq hT; subst hsEq
      have hqEq := (SemTy.sortTy_valEq_iff _ _ _).mp hV0; subst hqEq
      have hPEq := SemTyEquiv.trans (SemTyEquiv.symm (SortedCode.unpack_pack
        _)) hEq
      refine ⟨lp, q, .sort ⟨_, _, hL, hTl, hVl⟩ (SortedCode.unpack_pack _),
        hPEq, fun a {fuel argV qVal cA} hArg hApp => ?_⟩
      have hEnvQ : EvalValListSem prog Δ lvl ρ [_] [eQ] :=
        .cons hQ (SemTyEquiv.refl _) (SemValEquiv.refl _ _) eQ.rel .nil
      obtain ⟨_, hSEv⟩ := hAll a cA hArg.toEvalVal.2
      have hEv := applyClosure_sound_sem (A := SortedCode.prop lp)
        hDefValid hArg.toEvalVal.2 hApp hEnvQ hArg hSEv
      exact .sort hEv (SortedCode.unpack_pack _)
    | @propAndVar1 _ _ lp q _ _ _ eQ _ hL hTl hVl _ hQ hAll =>
      have hsEq := SemTyEquiv.sortTy_eq hT; subst hsEq
      have hqEq := (SemTy.sortTy_valEq_iff _ _ _).mp hV0; subst hqEq
      have hPEq := SemTyEquiv.trans (SemTyEquiv.symm (SortedCode.unpack_pack
        _)) hEq
      refine ⟨lp, q, .sort ⟨_, _, hL, hTl, hVl⟩ (SortedCode.unpack_pack _),
        hPEq, fun a {fuel argV qVal cA} hArg hApp => ?_⟩
      have hEnvQ : EvalValListSem prog Δ lvl ρ [_] [eQ] :=
        .cons hQ (SemTyEquiv.refl _) (SemValEquiv.refl _ _) eQ.rel .nil
      obtain ⟨_, hSEv⟩ := hAll a cA hArg.toEvalVal.2
      have hEv := applyClosure_sound_sem (A := SortedCode.prop lp)
        hDefValid hArg.toEvalVal.2 hApp hEnvQ hArg hSEv
      exact .sort hEv (SortedCode.unpack_pack _)
    | @propAnd _ _ _ lp q _ _ _ _ hL hTl hVl _ _ hEnv hAll =>
      have hsEq := SemTyEquiv.sortTy_eq hT; subst hsEq
      have hqEq := (SemTy.sortTy_valEq_iff _ _ _).mp hV0; subst hqEq
      have hPEq := SemTyEquiv.trans (SemTyEquiv.symm (SortedCode.unpack_pack
        _)) hEq
      refine ⟨lp, q, .sort ⟨_, _, hL, hTl, hVl⟩ (SortedCode.unpack_pack _),
        hPEq, fun a {fuel argV qVal cA} hArg hApp => ?_⟩
      obtain ⟨_, hSEv⟩ := hAll a cA hArg.toEvalVal.2
      have hEv := applyClosure_sound_sem (A := SortedCode.prop lp)
        hDefValid hArg.toEvalVal.2 hApp hEnv hArg hSEv
      exact .sort hEv (SortedCode.unpack_pack _)


private theorem termMaxSortList_le {ts : List Term} {n : Nat}
    (h : termMaxSortList ts ≤ n) : ∀ t ∈ ts, termMaxSort t ≤ n := by
  induction ts with
  | nil => intro t ht; cases ht
  | cons t ts ih =>
    intro u hu
    simp only [termMaxSortList, Nat.max_le] at h
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact h.1
    · exact ih h.2 u hu'

private theorem nonPropEq0_of_equiv_s0 {prog : CProgram} {t1 t2 : Space0Ty prog}
    (h1 : ¬ IsPropTy (SemTy.ofSorted (.s0 t1)))
    (hEq : SemTyEquiv (SemTy.ofSorted (.s0 t1)) (SemTy.ofSorted (.s0 t2))) :
    NonPropEq0 t1 t2 := by
  have hN1 : t1.2.propOf = none := by
    cases h : t1.2.propOf with
    | none => rfl
    | some _ =>
      exact False.elim (h1 ((IsPropTy.code_iff _).mpr (by
        rw [SortedCode.asProp_isSome_s0, h]; rfl)))
  have hN2 : t2.2.propOf = none := by
    cases h : t2.2.propOf with
    | none => rfl
    | some _ =>
      have hP2 : IsPropTy (SemTy.ofSorted (.s0 t2)) :=
        (IsPropTy.code_iff _).mpr (by
          rw [SortedCode.asProp_isSome_s0, h]; rfl)
      exact False.elim (h1 (hP2.of_equiv (SemTyEquiv.symm hEq)))
  dsimp only [SemTyEquiv, SemTy.ofSorted, SortedCode.toCode, layer2,
    layer1, nextLayer, NextEq, NextEqLower, layer0, Eq0P] at hEq
  unfold Eq0 at hEq
  rcases t1 with ⟨_, v1⟩
  rcases t2 with ⟨_, v2⟩
  cases v1 with
  | base b1 =>
    cases v2 with
    | base b2 =>
      simp only [TyView0.propOf] at hN1 hN2
      dsimp only at hEq
      cases h1' : b1.propOf <;> rw [h1'] at hN1 <;> try cases hN1
      cases h2' : b2.propOf <;> rw [h2'] at hN2 <;> try cases hN2
      rw [h1', h2'] at hEq
      exact ⟨hEq, fun _ _ _ => EqProp.refl _,
        by dsimp only [Eq0]; rw [h1', h2']; exact hEq⟩
    | refine b2 P2 =>
      simp only [TyView0.propOf] at hN1 hN2
      dsimp only at hEq
      cases h1' : b1.propOf <;> rw [h1'] at hN1 <;> try cases hN1
      cases h2' : b2.propOf <;> rw [h2'] at hN2 <;> try cases hN2
      rw [h1', h2'] at hEq
      exact ⟨hEq.1, hEq.2, by dsimp only [Eq0]; rw [h1', h2']; exact hEq⟩
  | refine b1 P1 =>
    cases v2 with
    | base b2 =>
      simp only [TyView0.propOf] at hN1 hN2
      dsimp only at hEq
      cases h1' : b1.propOf <;> rw [h1'] at hN1 <;> try cases hN1
      cases h2' : b2.propOf <;> rw [h2'] at hN2 <;> try cases hN2
      rw [h1', h2'] at hEq
      exact ⟨hEq.1, hEq.2, by dsimp only [Eq0]; rw [h1', h2']; exact hEq⟩
    | refine b2 P2 =>
      simp only [TyView0.propOf] at hN1 hN2
      dsimp only at hEq
      cases h1' : b1.propOf <;> rw [h1'] at hN1 <;> try cases hN1
      cases h2' : b2.propOf <;> rw [h2'] at hN2 <;> try cases hN2
      rw [h1', h2'] at hEq
      exact ⟨hEq.1, hEq.2, by dsimp only [Eq0]; rw [h1', h2']; exact hEq⟩

private theorem evalValSem_unrefine_s0 {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val} {A : Space0Ty prog}
    {sv : SemVal (SemTy.ofSorted (.s0 A))} {c : CVal}
    (hV : EvalValSem prog Δ lvl ρ v (SemTy.ofSorted (.s0 A)) sv c) :
    EvalValSem prog Δ lvl ρ (unrefineVal v)
      (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)
      (SortedCode.unrefine sv) c := by
  by_cases hP : IsPropTy (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)
  · obtain ⟨p, hBp⟩ := hP
    have hRel0 :
        (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf).toSemType.valRel c
          (SortedCode.unrefine sv) :=
      (SortedCode.unrefine_valRel c sv).mpr hV.toEvalVal.2
    have hValEq :
        SemValEquiv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) (SemTy.prop p)
          (SortedCode.unrefine sv) (hBp.transport (SortedCode.unrefine sv)) :=
      IsPropTy.valEq ⟨p, hBp⟩ hBp _ _
    have hRelP : p.valRel c := (SemValEquiv.valRelIff hBp hValEq c).mp hRel0
    have hEv : EvalValSem prog Δ lvl ρ (unrefineVal v) (SemTy.prop p)
        (hBp.transport (SortedCode.unrefine sv)) c :=
      EvalValSem.ofProp
        (fun hExt => evalVal_unrefineVal (hV.monoAssign hExt).toEvalVal.1)
        hRelP
    exact hEv.cast (SemTyEquiv.symm hBp)
      (SemValEquiv.symm hBp hValEq)
  · exact evalValSem_unrefineVal_base hV (BaseValEquiv.ofUnrefine sv)
      (IsBaseTarget.baseView hP)

private theorem tupleTail0_listRel_length {prog : CProgram} :
    ∀ {n : Nat} {T : TupleSem}, TupleTail0 prog n T →
      ∀ {cs : List CVal} {x : T.Carrier}, T.listRel cs x → cs.length = n
  | _, _, .last _, _, _, ⟨_, rfl, _⟩ => rfl
  | _, _, .cons _ vR, _, _, ⟨_, _, rfl, _, _, hR⟩ => by
    simp [tupleTail0_listRel_length (vR _) hR]

private theorem space0_mkBaseOf_eq_of_base {prog : CProgram}
    (A : Space0Ty prog) (b0 : BaseView0 prog A.1) (h : A.2 = .base b0) :
    (SortedCode.s0 A).mkBaseOf = SortedCode.s0 A := by
  cases A with | mk t0 v0 =>
  dsimp only at h
  cases v0 with
  | base _ => cases h; rfl
  | refine _ _ => cases h

private theorem space0_predOf_eq_of_base {prog : CProgram}
    (A : Space0Ty prog) (b0 : BaseView0 prog A.1) (h : A.2 = .base b0)
    (y : SemVal (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)) :
    (SortedCode.s0 A).predOf y = SemProp.propTrue := by
  cases A with | mk t0 v0 =>
  dsimp only at h
  cases v0 with
  | base _ => cases h; rfl
  | refine _ _ => cases h

private theorem evalTySem_equiv_s0 {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val} {T : SemTy prog}
    {A : Space0Ty prog} (hTy : EvalTySem prog Δ lvl ρ v T)
    (hEq : SemTyEquiv T (SemTy.ofSorted (.s0 A))) :
    EvalTySem prog Δ lvl ρ v (SemTy.ofSorted (.s0 A)) := by
  cases hTy with
  | space2 => exact False.elim (not_semTyEquiv_s0_sortTy A .s2 hEq.symm)
  | sort hV hE => exact .sort hV (SemTyEquiv.trans hE hEq)

private theorem tupleTail_equiv_to_tailEq0 {prog : CProgram} {n : Nat}
    {T1 T2 : TupleSem} {vT1 : TupleTail0 prog (n + 2) T1}
    {vT2 : TupleTail0 prog (n + 2) T2}
    (hEq : SemTyEquiv (SemTy.ofSorted (SortedCode.mkTuple n vT1))
      (SemTy.ofSorted (SortedCode.mkTuple n vT2))) :
    TailEq0 vT1 vT2 := by
  dsimp only [SemTyEquiv, SemTy.ofSorted, SortedCode.mkTuple,
    SortedCode.toCode, layer2, layer1, nextLayer, NextEq, NextEqLower,
    layer0, Eq0P, Eq0, TyView0.propOf, BaseView0.propOf] at hEq
  exact hEq

private theorem tupleTail_valEq_to_tailValEq0 {prog : CProgram} {n : Nat}
    {T1 T2 : TupleSem} {vT1 : TupleTail0 prog (n + 2) T1}
    {vT2 : TupleTail0 prog (n + 2) T2}
    {x1 : SemVal (SemTy.ofSorted (SortedCode.mkTuple n vT1))}
    {x2 : SemVal (SemTy.ofSorted (SortedCode.mkTuple n vT2))}
    (hVal : SemValEquiv (SemTy.ofSorted (SortedCode.mkTuple n vT1))
      (SemTy.ofSorted (SortedCode.mkTuple n vT2)) x1 x2) :
    TailValEq0 vT1 vT2 x1.down.down.down x2.down.down.down := by
  dsimp only [SemValEquiv, SemTy.ofSorted, SortedCode.mkTuple,
    SortedCode.toCode, layer2, layer1, nextLayer, NextValEq,
    NextValEqLower, layer0, ValEq0P, ValEq0, TyView0.propOf,
    BaseView0.propOf] at hVal
  exact hVal

private theorem tupleTailProj_of_equiv {prog : CProgram}
    {n1 n2 : Nat} (hn : n1 = n2)
    {T1 T2 : TupleSem}
    (vT1 : TupleTail0 prog (n1 + 2) T1)
    (vT2 : TupleTail0 prog (n2 + 2) T2)
    (hEq : SemTyEquiv (SemTy.ofSorted (SortedCode.mkTuple n1 vT1))
      (SemTy.ofSorted (SortedCode.mkTuple n2 vT2)))
    (x1 : SemVal (SemTy.ofSorted (SortedCode.mkTuple n1 vT1)))
    (x2 : SemVal (SemTy.ofSorted (SortedCode.mkTuple n2 vT2)))
    (hVal : SemValEquiv (SemTy.ofSorted (SortedCode.mkTuple n1 vT1))
      (SemTy.ofSorted (SortedCode.mkTuple n2 vT2)) x1 x2)
    (ix : Nat) (hIx1 : ix < n1 + 2) (hIx2 : ix < n2 + 2) :
    SemTyEquiv
      (SemTy.ofSorted (tupleTailProjTy vT1 ix hIx1 x1.down.down.down))
      (SemTy.ofSorted (tupleTailProjTy vT2 ix hIx2 x2.down.down.down)) := by
  cases hn
  exact (tupleTailProjVal_valEq vT1 vT2 (tupleTail_equiv_to_tailEq0 hEq)
    (tupleTail_valEq_to_tailValEq0 hVal) ix hIx1).1

private theorem seval_refineTy_of_body {prog : CProgram} {Δ : DefTable prog}
    {sEnv : List (SemEntry prog)} {tyTerm predTerm : Term}
    {A : Space0Ty prog} {P : SemVal (SemTy.ofSorted (.s0 A)) → SemProp}
    {cTy : CVal}
    (hTy : SEval prog Δ sEnv tyTerm (SemTy.sortTy .s0)
      (SortedCode.s0 A).pack cTy)
    (hPred : ∀ a cA (hRel : (SemTy.ofSorted (.s0 A)).toSemType.valRel cA a),
      ∃ cP, SEval prog Δ (⟨SemTy.ofSorted (.s0 A), a, cA, hRel⟩ :: sEnv)
        predTerm (SemTy.sortTy .prop) (SortedCode.prop (P a)).pack cP) :
    SEval prog Δ sEnv (.refineTy tyTerm predTerm) (SemTy.sortTy .s0)
      (SortedCode.mkRefine (.s0 A) P).pack
      (.refineTy cTy { env := semEnvCvals sEnv, body := predTerm }) := by
  obtain ⟨Tt, svt, hRawT, hTt, hVt⟩ := hTy
  have hEx : ∀ a cA (hRel : (SemTy.ofSorted (.s0 A)).toSemType.valRel cA a),
      ∃ (Tp : SemTy prog) (svp : SemVal Tp) (cP : CVal),
        SEvalRaw prog Δ (⟨SemTy.ofSorted (.s0 A), a, cA, hRel⟩ :: sEnv)
          predTerm Tp svp cP ∧
        SemTyEquiv Tp (SemTy.sortTy .prop) ∧
        SemValEquiv Tp (SemTy.sortTy .prop) svp
          (SortedCode.prop (P a)).pack := by
    intro a cA hRel
    obtain ⟨cP, Tp, svp, hRawP, hTp, hVp⟩ := hPred a cA hRel
    exact ⟨Tp, svp, cP, hRawP, hTp, hVp⟩
  exact SEval.ofRaw (.refineTy hRawT hTt hVt
    (Tp := fun a cA hRel => Classical.choose (hEx a cA hRel))
    (svp := fun a cA hRel =>
      Classical.choose (Classical.choose_spec (hEx a cA hRel)))
    (cP := fun a cA hRel =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec
        (hEx a cA hRel))))
    (fun a cA hRel =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (hEx a cA hRel)))).1)
    (fun a cA hRel =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (hEx a cA hRel)))).2.1)
    (fun a cA hRel =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (hEx a cA hRel)))).2.2))

set_option maxRecDepth 4096 in
private theorem sevalList_length_eq {prog : CProgram} {Δ : DefTable prog} :
    ∀ {sEnv : List (SemEntry prog)} {es : List Term}
      {sArgs : List (SemEntry prog)},
      SEvalList prog Δ sEnv es sArgs → es.length = sArgs.length
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ _ _ hRest => by
    simp only [List.length_cons, sevalList_length_eq hRest]

private theorem recTelValMatch_length_eq {prog : CProgram} :
    ∀ {n : Nat} {s : TySort} {tel : RecTel prog n s}
      {vs : List (Σ T : SemTy prog, SemVal T)} {ret : SortedCode prog .s0},
      RecTelValMatch prog tel vs ret → vs.length = n
  | _, _, _, _, _, .nil _ => rfl
  | _, _, _, _, _, .cons hRest => by
    simp only [List.length_cons, recTelValMatch_length_eq hRest]

private theorem RecTelSpecs.uncons {prog : CProgram} {Δ : DefTable prog} :
    {n : Nat} → {s : TySort} → {tel : RecTel prog n s} →
    {ps : List CParam} → {retTy : Term} → {sPref : List (SemEntry prog)} →
    RecTelSpecs prog Δ tel ps retTy sPref →
    match ps, tel with
    | [], .nil ret =>
      ∃ cR, SEval prog Δ sPref retTy (SemTy.sortTy .s0) ret.pack cR
    | p :: ps', .pi (sA := sA) A rest =>
      (∃ cD, SEval prog Δ sPref p.ty (SemTy.sortTy sA) A.pack cD) ∧
      (∀ (a : SemVal (SemTy.ofSorted A)) (cA : CVal)
        (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
        RecTelSpecs prog Δ (rest a) ps' retTy
          (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sPref))
    | _, _ => True
  | _, _, _, _, _, _, .nil hR => hR
  | _, _, _, _, _, _, .pi hD hRest => ⟨hD, hRest⟩

private theorem RecTelValMatch.uncons {prog : CProgram} :
    {n : Nat} → {s : TySort} → {tel : RecTel prog n s} →
    {vs : List (Σ T : SemTy prog, SemVal T)} → {ret : SortedCode prog .s0} →
    RecTelValMatch prog tel vs ret →
    match tel with
    | .nil ret' => vs = [] ∧ ret = ret'
    | .pi (sA := _) A rest =>
      ∃ (a : SemVal (SemTy.ofSorted A))
        (vs' : List (Σ T : SemTy prog, SemVal T)),
        vs = ⟨SemTy.ofSorted A, a⟩ :: vs' ∧
        RecTelValMatch prog (rest a) vs' ret
  | _, _, _, _, _, .nil ret => ⟨rfl, rfl⟩
  | _, _, _, _, _, .cons (a := a) (vs := vs') hRest => ⟨a, vs', rfl, hRest⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
mutual
  private theorem inferTerm_sem_sound {fuel : Nat} {prog : CProgram} {bound :
      Nat}
      {Δ : DefTable prog}
      (hProg : progSpaceBounded 2 prog = true)
      (hDefValid : DefTableValid prog Δ)
      (hDefCov : DefTableCovers prog bound Δ)
      {selfRec : Option SelfRecInfo}
      {stage : CheckStage} {lvl : Nat} {ctx : CheckCtx}
      {vs : List (Σ T : SemTy prog, SemVal T)}
      {S : List (SemEntry prog) → (Nat → SemEntry prog) → Prop}
      (hCtxSp : CtxSpaceLe lvl ctx)
      (hBundle : CtxBundle prog Δ lvl ctx vs S)
      (hRec : SelfRecValid prog Δ lvl S selfRec)
      {t : Term} {tyVal : Val}
      (hMax : termMaxSort t ≤ 2)
      (hInfer : inferTerm fuel prog bound selfRec stage false ctx t =
        .ok tyVal) :
      tyVal = .cap ∨
      (∀ sEnv ρ, S sEnv ρ →
        ∃ (T : SemTy prog) (sv : SemVal T) (c : CVal),
          IsPropTy T ∧ EvalTySem prog Δ lvl ρ tyVal T ∧
            SEval prog Δ sEnv t T sv c) ∨
      ∃ (T : SemTy prog) (sv : SemVal T),
        (∀ sEnv ρ, S sEnv ρ → EvalTySem prog Δ lvl ρ tyVal T) ∧
        (tyVal = .space 2 ∨ ∃ (s : TySort) (code : SortedCode prog s),
          SemTyEquiv T (SemTy.ofSorted code)) ∧
        (∀ sEnv ρ, S sEnv ρ → ∃ c, SEval prog Δ sEnv t T sv c) := by
    match hTerm : t with
    | .space k =>
      subst hTerm
      unfold inferTerm at hInfer
      split at hInfer
      · cases hInfer
      · simp only [Except.ok.injEq] at hInfer; subst hInfer
        simp only [termMaxSort] at hMax
        match k with
        | 0 =>
          refine Or.inr (Or.inr ⟨SemTy.sortTy .s1, (sortedSpace0 prog).pack,
            fun _ _ _ => evalTySem_space_of_sort (s := .s1) (by decide),
            Or.inr ⟨.s2, _, SemTyEquiv.refl _⟩,
            fun sEnv _ _ => ⟨.space 0, SEval.ofRaw (.space0 sEnv)⟩⟩)
        | 1 =>
          refine Or.inr (Or.inr ⟨SemTy.sortTy .s2, (sortedSpace1 prog).pack,
            fun _ _ _ => .space2, Or.inl rfl,
            fun sEnv _ _ => ⟨.space 1, SEval.ofRaw (.space1 sEnv)⟩⟩)
        | _ + 2 => omega
    | .cap =>
      subst hTerm; simp [inferTerm] at hInfer
    | .intTy ty =>
      subst hTerm; unfold inferTerm at hInfer
      split at hInfer
      · cases hInfer
      · simp only [Except.ok.injEq] at hInfer; subst hInfer
        refine Or.inr (Or.inr ⟨SemTy.sortTy .s0, (sortedInt prog ty).pack,
          fun _ _ _ => evalTySem_space_of_sort (s := .s0) (by decide),
          Or.inr ⟨.s1, _, SemTyEquiv.refl _⟩,
          fun sEnv _ _ => ⟨.intTy ty, SEval.ofRaw (.intTy sEnv ty)⟩⟩)
    | .unitTy =>
      subst hTerm; unfold inferTerm at hInfer
      split at hInfer
      · cases hInfer
      · simp only [Except.ok.injEq] at hInfer; subst hInfer
        refine Or.inr (Or.inr ⟨SemTy.sortTy .s0, (sortedUnit prog).pack,
          fun _ _ _ => evalTySem_space_of_sort (s := .s0) (by decide),
          Or.inr ⟨.s1, _, SemTyEquiv.refl _⟩,
          fun sEnv _ _ => ⟨.unitTy, SEval.ofRaw (.unitTy sEnv)⟩⟩)
    | .unitLit =>
      subst hTerm; simp only [inferTerm,
        Except.ok.injEq] at hInfer; subst hInfer
      refine Or.inr (Or.inr ⟨SemTy.unit, SemVal.mkUnit,
        fun _ _ _ => .sort (EvalValSem.ofRaw .unitTy) (SortedCode.unpack_pack
          _),
        Or.inr ⟨.s0, _, SemTyEquiv.refl _⟩,
        fun sEnv _ _ => ⟨.unit, SEval.ofRaw (.unitLit sEnv)⟩⟩)
    | .boolTy =>
      subst hTerm; unfold inferTerm at hInfer
      split at hInfer
      · cases hInfer
      · simp only [Except.ok.injEq] at hInfer; subst hInfer
        refine Or.inr (Or.inr ⟨SemTy.sortTy .s0, (sortedBool prog).pack,
          fun _ _ _ => evalTySem_space_of_sort (s := .s0) (by decide),
          Or.inr ⟨.s1, _, SemTyEquiv.refl _⟩,
          fun sEnv _ _ => ⟨.boolTy, SEval.ofRaw (.boolTy sEnv)⟩⟩)
    | .boolLit b =>
      subst hTerm; simp only [inferTerm,
        Except.ok.injEq] at hInfer; subst hInfer
      refine Or.inr (Or.inr ⟨SemTy.bool, SemVal.mkBool b,
        fun _ _ _ => .sort (EvalValSem.ofRaw .boolTy) (SortedCode.unpack_pack
          _),
        Or.inr ⟨.s0, _, SemTyEquiv.refl _⟩,
        fun sEnv _ _ => ⟨.bool b, SEval.ofRaw (.boolLit sEnv b)⟩⟩)
    | .neverTy =>
      subst hTerm; unfold inferTerm at hInfer
      split at hInfer
      · cases hInfer
      · simp only [Except.ok.injEq] at hInfer; subst hInfer
        refine Or.inr (Or.inr ⟨SemTy.sortTy .s0, (sortedNever prog).pack,
          fun _ _ _ => evalTySem_space_of_sort (s := .s0) (by decide),
          Or.inr ⟨.s1, _, SemTyEquiv.refl _⟩,
          fun sEnv _ _ => ⟨.neverTy, SEval.ofRaw (.neverTy sEnv)⟩⟩)
    | .intLit w =>
      subst hTerm; simp only [inferTerm,
        Except.ok.injEq] at hInfer; subst hInfer
      refine Or.inr (Or.inr ⟨SemTy.int w.ty, SemVal.mkInt w.bits,
        fun _ _ _ => .sort (EvalValSem.ofRaw (.intTy w.ty))
          (SortedCode.unpack_pack _),
        Or.inr ⟨.s0, _, SemTyEquiv.refl _⟩,
        fun sEnv _ _ => ⟨.intLit w, SEval.ofRaw (.intLit sEnv w)⟩⟩)
    | .prop =>
      subst hTerm; unfold inferTerm at hInfer
      split at hInfer
      · cases hInfer
      · simp only [Except.ok.injEq] at hInfer; subst hInfer
        refine Or.inr (Or.inr ⟨SemTy.sortTy .s1, (sortedPropTy prog).pack,
          fun _ _ _ => evalTySem_space_of_sort (s := .s1) (by decide),
          Or.inr ⟨.s2, _, SemTyEquiv.refl _⟩,
          fun sEnv _ _ => ⟨.prop, SEval.ofRaw (.prop sEnv)⟩⟩)
    | .trueIntro =>
      subst hTerm; unfold inferTerm at hInfer
      split at hInfer
      · cases hInfer
      · simp only [Except.ok.injEq] at hInfer; subst hInfer
        refine Or.inr (Or.inr ⟨SemTy.prop (SemProp.isTrue true),
          SemVal.mkIsTrue rfl,
          fun _ _ _ => .sort (EvalValSem.ofRaw (.isTrue (.boolLit true)
            (SemTyEquiv.refl _) (SemValEquiv.refl _ _))) (SortedCode.unpack_pack
              _),
          Or.inr ⟨.prop, _, SemTyEquiv.refl _⟩,
          fun sEnv _ _ => ⟨.trueIntro, SEval.ofRaw (.trueIntro sEnv)⟩⟩)
    | .falseElim p =>
      subst hTerm; unfold inferTerm at hInfer
      split at hInfer
      · cases hInfer
      · obtain ⟨_, hChk, _⟩ := except_bind_ok hInfer
        have hMaxP : termMaxSort p ≤ 2 := by simpa [termMaxSort] using hMax
        obtain ⟨svP, _⟩ :=
          checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec hMaxP
          hChk
          (.isTrue .boolLit) (T := SemTy.prop (SemProp.isTrue false))
          (fun _ _ _ => .sort (EvalValSem.ofRaw (.isTrue (.boolLit false)
            (SemTyEquiv.refl _) (SemValEquiv.refl _ _)))
            (SortedCode.unpack_pack _))
          ⟨.prop, _, SemTyEquiv.refl _⟩
        exact False.elim (by cases SemVal.isTrue_holds svP)
    | .isTrue cTerm =>
      subst hTerm; unfold inferTerm at hInfer
      split at hInfer
      · cases hInfer
      · obtain ⟨_, hChk, hOk⟩ := except_bind_ok hInfer
        cases hOk
        have hMaxC : termMaxSort cTerm ≤ 2 := by simpa [termMaxSort] using hMax
        obtain ⟨svC, hSEvC⟩ :=
          checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec hMaxC
          hChk
          .boolTy (T := SemTy.bool)
          (fun _ _ _ => .sort (EvalValSem.ofRaw .boolTy) (SortedCode.unpack_pack
            _))
          ⟨.s0, _, SemTyEquiv.refl _⟩
        let b := svC.unBool
        have hSvEq : svC = SemVal.mkBool b := by rcases svC with ⟨⟨⟨b0⟩⟩⟩; rfl
        rw [hSvEq] at hSEvC
        refine Or.inr (Or.inr ⟨SemTy.sortTy .prop,
          (SortedCode.prop (SemProp.isTrue b)).pack,
          fun _ _ _ => .sort (EvalValSem.ofRaw .prop) (SortedCode.unpack_pack
            _),
          Or.inr ⟨.s1, _, SemTyEquiv.refl _⟩,
          fun sEnv ρ hS => by
            obtain ⟨cC, hEvC⟩ := hSEvC sEnv ρ hS
            have hCEq : cC = .bool b := hEvC.toRel; subst hCEq
            obtain ⟨_, _, hRawC, hTc, hVc⟩ := hEvC
            exact ⟨.isTrue (.bool b), SEval.ofRaw (.isTrue hRawC hTc hVc)⟩⟩)
    | .capRef capId =>
      subst hTerm; unfold inferTerm at hInfer
      split at hInfer
      · cases hInfer
      · split at hInfer
        · simp only [Except.ok.injEq] at hInfer; exact Or.inl hInfer.symm
        · cases hInfer
    | .trapAbort _ _ => subst hTerm; simp [inferTerm] at hInfer
    | .lam _ => subst hTerm; simp [inferTerm] at hInfer
    | .tupleLit _ => subst hTerm; simp [inferTerm] at hInfer
    | .refineMk _ _ => subst hTerm; simp [inferTerm] at hInfer
    | .propAndIntro _ _ => subst hTerm; simp [inferTerm] at hInfer
    | .lift _ => subst hTerm; simp [inferTerm] at hInfer
    | .var ix =>
      subst hTerm; unfold inferTerm at hInfer
      cases hGet : ctx.entries[ix]? with
      | none => rw [hGet] at hInfer; cases hInfer
      | some entry =>
        rw [hGet] at hInfer; dsimp only at hInfer
        split at hInfer
        · cases hInfer
        · split at hInfer
          · cases hInfer
          · simp only [Except.ok.injEq] at hInfer; subst hInfer
            obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
            obtain ⟨hVs0, hCtx0⟩ := hBundle.2 sEnv0 ρ0 hS0
            have hIxLt : ix < sEnv0.length := by
              rw [← hCtx0.2.1]; exact (List.getElem?_eq_some_iff.mp hGet).1
            let se0 := sEnv0[ix]'hIxLt
            have hSe0 : sEnv0[ix]? = some se0 := List.getElem?_eq_getElem hIxLt
            have hVsAt : vs[ix]? = some ⟨se0.ty, se0.sv⟩ := by
              rw [← hVs0]; simp [sEnvVals, hSe0]
            obtain ⟨_, _, sCode, code, hCodeEq⟩ :=
              hCtx0.2.2.2.2 ix entry se0 hGet hSe0
            refine Or.inr (Or.inr ⟨se0.ty, se0.sv, ?_, Or.inr ⟨sCode, code,
              hCodeEq⟩, ?_⟩)
            · intro sEnv ρ hS
              obtain ⟨hVs, hCtx⟩ := hBundle.2 sEnv ρ hS
              have hIxLt' : ix < sEnv.length := by
                rw [← hCtx.2.1]; exact (List.getElem?_eq_some_iff.mp hGet).1
              let se := sEnv[ix]'hIxLt'
              have hSe : sEnv[ix]? = some se := List.getElem?_eq_getElem hIxLt'
              have hEqPair : (⟨se.ty, se.sv⟩ : Σ T : SemTy prog,
                SemVal T) = ⟨se0.ty, se0.sv⟩ := by
                have h1 : vs[ix]? = some ⟨se.ty, se.sv⟩ := by
                  rw [← hVs]; simp [sEnvVals, hSe]
                exact Option.some.inj (h1.symm.trans hVsAt)
              obtain ⟨hTyEq, _⟩ := Sigma.mk.inj hEqPair
              have hEntTy := (hCtx.2.2.2.2 ix entry se hGet hSe).2.1
              rw [hTyEq] at hEntTy
              exact hEntTy
            · intro sEnv ρ hS
              obtain ⟨hVs, hCtx⟩ := hBundle.2 sEnv ρ hS
              have hIxLt' : ix < sEnv.length := by
                rw [← hCtx.2.1]; exact (List.getElem?_eq_some_iff.mp hGet).1
              let se := sEnv[ix]'hIxLt'
              have hSe : sEnv[ix]? = some se := List.getElem?_eq_getElem hIxLt'
              have hEqPair : (⟨se.ty, se.sv⟩ : Σ T : SemTy prog,
                SemVal T) = ⟨se0.ty, se0.sv⟩ := by
                have h1 : vs[ix]? = some ⟨se.ty, se.sv⟩ := by
                  rw [← hVs]; simp [sEnvVals, hSe]
                exact Option.some.inj (h1.symm.trans hVsAt)
              have hCast : ∀ {e1 e2 : SemEntry prog},
                  (⟨e1.ty, e1.sv⟩ : Σ T : SemTy prog, SemVal T) = ⟨e2.ty,
                    e2.sv⟩ →
                  SEval prog Δ sEnv (.var ix) e1.ty e1.sv e1.cval →
                  SEval prog Δ sEnv (.var ix) e2.ty e2.sv e1.cval := by
                intro e1 e2 hEq hEv
                cases e1; cases e2; dsimp only at hEq; cases hEq; exact hEv
              exact ⟨se.cval, hCast hEqPair (SEval.ofRaw (.var hSe))⟩
    | .defRef id =>
      subst hTerm; unfold inferTerm at hInfer
      split at hInfer
      · cases hInfer
      · rename_i hLt
        have hIdLt : id < bound := by omega
        cases hDef : prog.defs[id]? with
        | none => rw [hDef] at hInfer; cases hInfer
        | some d =>
          rw [hDef] at hInfer; dsimp only at hInfer
          split at hInfer
          · cases hInfer
          · rename_i hNotCap
            split at hInfer
            · cases hInfer
            · have hPure : d.piKind = .pure := by
                cases hK : d.piKind with
                | pure => rfl
                | cap => simp [hK] at hNotCap
              rw [hPure] at hInfer
              obtain ⟨e, hDelta⟩ := hDefCov id hIdLt d hDef hPure
              obtain ⟨d', hDef', hPure', hBodySEv, sDef, tySv, tyC, hTySEv,
                hTyEq⟩ := hDefValid.1 id e hDelta
              have hDEq : d' = d := Option.some.inj (hDef'.symm.trans hDef)
              subst hDEq
              rw [hPure'] at hTySEv
              refine Or.inr (Or.inr ⟨e.ty, e.sv, ?_,
                Or.inr ⟨sDef, SortedCode.unpack sDef tySv,
                  SemTyEquiv.symm hTyEq⟩,
                ?_⟩)
              · intro _ ρ _
                exact .sort (eval_sound_sem hDefValid hInfer .nil hTySEv) hTyEq
              · intro _ _ _
                exact ⟨e.cval,
                  SEval.ofRaw (.defRef hDef hPure hDelta hBodySEv.toCEval)⟩
    | .primBin op ty l r =>
      subst hTerm; unfold inferTerm at hInfer
      obtain ⟨_, hChkL, h1⟩ := except_bind_ok hInfer
      obtain ⟨_, hChkR, h2⟩ := except_bind_ok h1
      have hMaxL : termMaxSort l ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
      have hMaxR : termMaxSort r ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2
      have hIntTy : ∀ sEnv ρ, S sEnv ρ →
        EvalTySem prog Δ lvl ρ (.intTy ty) (SemTy.int ty) :=
        fun _ _ _ => .sort (EvalValSem.ofRaw (.intTy ty))
          (SortedCode.unpack_pack _)
      obtain ⟨svL, hSEvL⟩ :=
        checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec hMaxL
        hChkL .intTy hIntTy ⟨.s0, _, SemTyEquiv.refl _⟩
      obtain ⟨svR, hSEvR⟩ :=
        checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec hMaxR
        hChkR .intTy hIntTy ⟨.s0, _, SemTyEquiv.refl _⟩
      let lv := svL.unInt; let rv := svR.unInt
      have hLvEq : svL = SemVal.mkInt lv := by rcases svL with ⟨⟨⟨w⟩⟩⟩; rfl
      have hRvEq : svR = SemVal.mkInt rv := by rcases svR with ⟨⟨⟨w⟩⟩⟩; rfl
      rw [hLvEq] at hSEvL; rw [hRvEq] at hSEvR
      have hCmp : ∀ (op0 : CoreBinOp) (b : Bool),
          evalPureCVal op0 ⟨ty, lv⟩ ⟨ty, rv⟩ = .bool b →
          tyVal = .boolTy →
          ∃ (T : SemTy prog) (sv : SemVal T),
            (∀ sEnv ρ, S sEnv ρ → EvalTySem prog Δ lvl ρ tyVal T) ∧
            (tyVal = .space 2 ∨ ∃ (s : TySort) (code : SortedCode prog s),
              SemTyEquiv T (SemTy.ofSorted code)) ∧
            (∀ sEnv ρ, S sEnv ρ → ∃ c,
              SEval prog Δ sEnv (.primBin op0 ty l r) T sv c) := by
        intro op0 b hEval hTyEq
        subst hTyEq
        refine ⟨SemTy.bool, SemVal.mkBool b,
          fun _ _ _ => .sort (EvalValSem.ofRaw .boolTy) (SortedCode.unpack_pack
            _),
          Or.inr ⟨.s0, _, SemTyEquiv.refl _⟩,
          fun sEnv ρ hS => by
            obtain ⟨cL, hEvL⟩ := hSEvL sEnv ρ hS
            obtain ⟨cR, hEvR⟩ := hSEvR sEnv ρ hS
            have hCL : cL = .intLit ⟨ty, lv⟩ := hEvL.toRel; subst hCL
            have hCR : cR = .intLit ⟨ty, rv⟩ := hEvR.toRel; subst hCR
            obtain ⟨_, _, hRL, hTL, hVL⟩ := hEvL
            obtain ⟨_, _, hRR, hTR, hVR⟩ := hEvR
            exact ⟨.bool b, SEval.ofRaw (.primBinCmp (op := op0) hEval hRL
              (BaseValEquiv.ofEquiv hTL hVL) hRR
              (BaseValEquiv.ofEquiv hTR hVR))⟩⟩
      have hInt : ∀ (op0 : CoreBinOp) (res : BitVec ty.width.bits),
          evalPureCVal op0 ⟨ty, lv⟩ ⟨ty, rv⟩ = .intLit ⟨ty, res⟩ →
          tyVal = .intTy ty →
          ∃ (T : SemTy prog) (sv : SemVal T),
            (∀ sEnv ρ, S sEnv ρ → EvalTySem prog Δ lvl ρ tyVal T) ∧
            (tyVal = .space 2 ∨ ∃ (s : TySort) (code : SortedCode prog s),
              SemTyEquiv T (SemTy.ofSorted code)) ∧
            (∀ sEnv ρ, S sEnv ρ → ∃ c,
              SEval prog Δ sEnv (.primBin op0 ty l r) T sv c) := by
        intro op0 res hEval hTyEq
        subst hTyEq
        refine ⟨SemTy.int ty, SemVal.mkInt res, hIntTy,
          Or.inr ⟨.s0, _, SemTyEquiv.refl _⟩,
          fun sEnv ρ hS => by
            obtain ⟨cL, hEvL⟩ := hSEvL sEnv ρ hS
            obtain ⟨cR, hEvR⟩ := hSEvR sEnv ρ hS
            have hCL : cL = .intLit ⟨ty, lv⟩ := hEvL.toRel; subst hCL
            have hCR : cR = .intLit ⟨ty, rv⟩ := hEvR.toRel; subst hCR
            obtain ⟨_, _, hRL, hTL, hVL⟩ := hEvL
            obtain ⟨_, _, hRR, hTR, hVR⟩ := hEvR
            exact ⟨.intLit ⟨ty, res⟩, SEval.ofRaw (.primBinInt (op := op0) hEval
              hRL (BaseValEquiv.ofEquiv hTL hVL) hRR
              (BaseValEquiv.ofEquiv hTR hVR))⟩⟩
      cases op with
      | wrappingAdd =>
        simp only [Except.ok.injEq] at h2
        exact Or.inr (Or.inr (hInt .wrappingAdd (lv + rv)
          (by simp [evalPureCVal, IntVal.wrappingAdd?, IntVal.castBits])
          h2.symm))
      | wrappingSub =>
        simp only [Except.ok.injEq] at h2
        exact Or.inr (Or.inr (hInt .wrappingSub (lv - rv)
          (by simp [evalPureCVal, IntVal.wrappingSub?, IntVal.castBits])
          h2.symm))
      | wrappingMul =>
        simp only [Except.ok.injEq] at h2
        exact Or.inr (Or.inr (hInt .wrappingMul (lv * rv)
          (by simp [evalPureCVal, IntVal.wrappingMul?, IntVal.castBits])
          h2.symm))
      | eq =>
        simp only [Except.ok.injEq] at h2
        exact Or.inr (Or.inr (hCmp .eq (IntVal.mk ty lv == IntVal.mk ty rv)
          (evalPureCVal_eq_iff_beq rfl) h2.symm))
      | ne =>
        simp only [Except.ok.injEq] at h2
        exact Or.inr (Or.inr (hCmp .ne (IntVal.mk ty lv != IntVal.mk ty rv)
          (evalPureCVal_ne_iff_bne rfl) h2.symm))
      | lt =>
        simp only [Except.ok.injEq] at h2
        exact Or.inr (Or.inr (hCmp .lt
          (if ty.signed then BitVec.slt lv rv else BitVec.ult lv rv)
          (by simp [evalPureCVal, IntVal.lt?, IntVal.castBits]) h2.symm))
      | le =>
        simp only [Except.ok.injEq] at h2
        exact Or.inr (Or.inr (hCmp .le
          (if ty.signed then BitVec.sle lv rv else BitVec.ule lv rv)
          (by simp [evalPureCVal, IntVal.le?, IntVal.castBits]) h2.symm))
    | .divUnchecked op ty l r nzProof noOvProof =>
      subst hTerm; unfold inferTerm at hInfer
      obtain ⟨_, hChkL, h1⟩ := except_bind_ok hInfer
      obtain ⟨_, hChkR, h2⟩ := except_bind_ok h1
      obtain ⟨lVal, hLEv, h3⟩ := except_bind_ok h2
      obtain ⟨rVal, hREv, h4⟩ := except_bind_ok h3
      obtain ⟨_, hChkNz, h5⟩ := except_bind_ok h4
      obtain ⟨_, hChkNov, hOk⟩ := except_bind_ok h5
      cases hOk
      have hMaxL : termMaxSort l ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
      have hMaxR : termMaxSort r ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2.1
      have hMaxNz : termMaxSort nzProof ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2.2.1
      have hMaxNov : termMaxSort noOvProof ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2.2.2
      have hIntTy : ∀ sEnv ρ, S sEnv ρ →
        EvalTySem prog Δ lvl ρ (.intTy ty) (SemTy.int ty) :=
        fun _ _ _ => .sort (EvalValSem.ofRaw (.intTy ty))
          (SortedCode.unpack_pack _)
      obtain ⟨svL, hSEvL⟩ :=
        checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec hMaxL
        hChkL .intTy hIntTy ⟨.s0, _, SemTyEquiv.refl _⟩
      obtain ⟨svR, hSEvR⟩ :=
        checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec hMaxR
        hChkR .intTy hIntTy ⟨.s0, _, SemTyEquiv.refl _⟩
      let lv := svL.unInt; let rv := svR.unInt
      have hLvEq : svL = SemVal.mkInt lv := by rcases svL with ⟨⟨⟨w⟩⟩⟩; rfl
      have hRvEq : svR = SemVal.mkInt rv := by rcases svR with ⟨⟨⟨w⟩⟩⟩; rfl
      rw [hLvEq] at hSEvL; rw [hRvEq] at hSEvR
      have hLValSp : ValSpaceLe 1 lvl lVal :=
        eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hMaxL) hLEv
      have hRValSp : ValSpaceLe 1 lvl rVal :=
        eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hMaxR) hREv
      have hNzTy : ∀ sEnv ρ, S sEnv ρ →
          EvalTySem prog Δ lvl ρ (.isTrue (neZeroVal ty rVal))
            (SemTy.prop (SemProp.isTrue (!(IntVal.isZero ⟨ty, rv⟩)))) := by
        intro sEnv ρ hS
        obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
        obtain ⟨cR, hEvR⟩ := hSEvR sEnv ρ hS
        have hCR : cR = .intLit ⟨ty, rv⟩ := hEvR.toRel; subst hCR
        have hRVal := eval_sound_sem hDefValid hREv hCtx.2.2.1 hEvR
        obtain ⟨_, _, hRawNe, hTNe, hVNe⟩ := evalValSem_neZeroVal hRVal
        exact .sort (EvalValSem.ofRaw (.isTrue hRawNe hTNe hVNe))
          (SortedCode.unpack_pack _)
      have hNovTy : ∀ sEnv ρ, S sEnv ρ →
          EvalTySem prog Δ lvl ρ (.isTrue (divNoOvVal ty lVal rVal))
            (SemTy.prop (SemProp.isTrue
              (!IntVal.isDivOverflow ⟨ty, lv⟩ ⟨ty, rv⟩))) := by
        intro sEnv ρ hS
        obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
        obtain ⟨cL, hEvL⟩ := hSEvL sEnv ρ hS
        obtain ⟨cR, hEvR⟩ := hSEvR sEnv ρ hS
        have hCL : cL = .intLit ⟨ty, lv⟩ := hEvL.toRel; subst hCL
        have hCR : cR = .intLit ⟨ty, rv⟩ := hEvR.toRel; subst hCR
        have hLVal := eval_sound_sem hDefValid hLEv hCtx.2.2.1 hEvL
        have hRVal := eval_sound_sem hDefValid hREv hCtx.2.2.1 hEvR
        obtain ⟨_, _, hRawNov, hTNov, hVNov⟩ :=
          evalValSem_divNoOvVal hLVal hRVal
        exact .sort (EvalValSem.ofRaw (.isTrue hRawNov hTNov hVNov))
          (SortedCode.unpack_pack _)
      obtain ⟨svNz, hSEvNz⟩ :=
        checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec hMaxNz
        hChkNz (.isTrue hRValSp.neZeroVal) hNzTy ⟨.prop, _, SemTyEquiv.refl _⟩
      obtain ⟨svNov, hSEvNov⟩ :=
        checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec hMaxNov
        hChkNov (.isTrue (hLValSp.divNoOvVal hRValSp)) hNovTy
        ⟨.prop, _, SemTyEquiv.refl _⟩
      have hNz : (IntVal.mk ty rv).isZero = false := by
        have hB : (!(IntVal.isZero ⟨ty, rv⟩)) = true :=
          svNz.down.down.down.down.1
        simpa using hB
      have hOv : IntVal.isDivOverflow ⟨ty, lv⟩ ⟨ty, rv⟩ = false := by
        have hB : (!IntVal.isDivOverflow ⟨ty, lv⟩ ⟨ty, rv⟩) = true :=
          svNov.down.down.down.down.1
        simpa using hB
      refine Or.inr (Or.inr ⟨SemTy.int ty,
        SemVal.mkInt (evalBitVecDivOp op ty lv rv),
        hIntTy, Or.inr ⟨.s0, _, SemTyEquiv.refl _⟩,
        fun sEnv ρ hS => by
          obtain ⟨cL, hEvL⟩ := hSEvL sEnv ρ hS
          obtain ⟨cR, hEvR⟩ := hSEvR sEnv ρ hS
          obtain ⟨cNz, hEvNz⟩ := hSEvNz sEnv ρ hS
          obtain ⟨cNov, hEvNov⟩ := hSEvNov sEnv ρ hS
          have hCL : cL = .intLit ⟨ty, lv⟩ := hEvL.toRel; subst hCL
          have hCR : cR = .intLit ⟨ty, rv⟩ := hEvR.toRel; subst hCR
          obtain ⟨_, _, hRL, hTL, hVL⟩ := hEvL
          obtain ⟨_, _, hRR, hTR, hVR⟩ := hEvR
          obtain ⟨_, _, hRNz, hTNz, hVNz⟩ := hEvNz
          obtain ⟨_, _, hRNov, hTNov, hVNov⟩ := hEvNov
          exact ⟨.intLit ⟨ty, evalBitVecDivOp op ty lv rv⟩,
            SEval.ofRaw (.divUnchecked hRL (BaseValEquiv.ofEquiv hTL hVL) hRR
              (BaseValEquiv.ofEquiv hTR hVR) hRNz hTNz hVNz hRNov hTNov hVNov
              hNz hOv)⟩⟩)
    | .ann inner tyTerm =>
      subst hTerm; unfold inferTerm at hInfer
      obtain ⟨tySort, hTyInf, h1⟩ := except_bind_ok hInfer
      have hMaxInner : termMaxSort inner ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
      have hMaxTy : termMaxSort tyTerm ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2
      obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
      cases tySort with
      | space n =>
        dsimp only at h1; split at h1
        · cases h1
        · obtain ⟨tyV, hTyEv, h2⟩ := except_bind_ok h1
          obtain ⟨_, hChk, hOk⟩ := except_bind_ok h2; cases hOk
          rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec
            hMaxTy hTyInf with
            hCap | hP | ⟨TTy, svTy, hTySem, _, hTySEv⟩
          · cases hCap
          · obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv0 ρ0 hS0
            exact False.elim (not_isPropTy_of_evalTySem_space hTy0 hProp0)
          · obtain ⟨sTy, _, _, hSortEq⟩ :=
              sortOfSpace_spec (hTySem sEnv0 ρ0 hS0)
            let qTy := hSortEq.transport svTy
            have hQTy : SemValEquiv TTy (SemTy.sortTy sTy) svTy qTy :=
              hSortEq.transport_spec svTy
            let codeTy := SortedCode.unpack sTy qTy
            have hTyVSp : ValSpaceLe 1 lvl tyVal :=
              eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hMaxTy)
                hTyEv
            have hExpTy : ∀ sEnv ρ, S sEnv ρ →
              EvalTySem prog Δ lvl ρ tyVal (SemTy.ofSorted codeTy) := by
              intro sEnv ρ hS
              obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
              obtain ⟨cTy, hEvTy⟩ := hTySEv sEnv ρ hS
              have hVTy :=
                eval_sound_sem hDefValid hTyEv hCtx.2.2.1 (SEval.cast hEvTy
                hSortEq hQTy)
              exact .sort hVTy (SemTyEquiv.refl _)
            obtain ⟨svIn, hSEvIn⟩ :=
              checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec
              hMaxInner hChk hTyVSp hExpTy ⟨sTy, codeTy, SemTyEquiv.refl _⟩
            refine Or.inr (Or.inr ⟨SemTy.ofSorted codeTy, svIn, hExpTy,
              Or.inr ⟨sTy, codeTy, SemTyEquiv.refl _⟩,
              fun sEnv ρ hS => by
                obtain ⟨cIn, T0, sv0, hRaw, hT0, hV0⟩ := hSEvIn sEnv ρ hS
                exact ⟨cIn, ⟨T0, sv0, .ann hRaw, hT0, hV0⟩⟩⟩)
      | prop =>
        dsimp only at h1; split at h1
        · cases h1
        · obtain ⟨tyV, hTyEv, h2⟩ := except_bind_ok h1
          obtain ⟨_, hChk, hOk⟩ := except_bind_ok h2; cases hOk
          rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec
            hMaxTy hTyInf with
            hCap | hP | ⟨TTy, svTy, hTySem, _, hTySEv⟩
          · cases hCap
          · obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv0 ρ0 hS0
            exact False.elim (not_isPropTy_of_evalTySem_prop hTy0 hProp0)
          · have hSortEq : SemTyEquiv TTy (SemTy.sortTy .prop) :=
              SemTyEquiv.symm (evalTySem_inv_base.2.2.2.2 (hTySem sEnv0 ρ0 hS0))
            let qTy := hSortEq.transport svTy
            have hQTy : SemValEquiv TTy (SemTy.sortTy .prop) svTy qTy :=
              hSortEq.transport_spec svTy
            let codeTy := SortedCode.unpack .prop qTy
            have hTyVSp : ValSpaceLe 1 lvl tyVal :=
              eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hMaxTy)
                hTyEv
            have hExpTy : ∀ sEnv ρ, S sEnv ρ →
              EvalTySem prog Δ lvl ρ tyVal (SemTy.ofSorted codeTy) := by
              intro sEnv ρ hS
              obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
              obtain ⟨cTy, hEvTy⟩ := hTySEv sEnv ρ hS
              have hVTy :=
                eval_sound_sem hDefValid hTyEv hCtx.2.2.1 (SEval.cast hEvTy
                hSortEq hQTy)
              exact .sort hVTy (SemTyEquiv.refl _)
            obtain ⟨svIn, hSEvIn⟩ :=
              checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec
              hMaxInner hChk hTyVSp hExpTy ⟨.prop, codeTy, SemTyEquiv.refl _⟩
            refine Or.inr (Or.inr ⟨SemTy.ofSorted codeTy, svIn, hExpTy,
              Or.inr ⟨.prop, codeTy, SemTyEquiv.refl _⟩,
              fun sEnv ρ hS => by
                obtain ⟨cIn, T0, sv0, hRaw, hT0, hV0⟩ := hSEvIn sEnv ρ hS
                exact ⟨cIn, ⟨T0, sv0, .ann hRaw, hT0, hV0⟩⟩⟩)
      | cap => simp at h1
      | _ => cases h1
    | .pi kind mult dom cod =>
      subst hTerm; unfold inferTerm at hInfer
      split at hInfer
      · cases hInfer
      · obtain ⟨domSort, hDomInf, h1⟩ := except_bind_ok hInfer
        have hMaxDom : termMaxSort dom ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
        have hMaxCod : termMaxSort cod ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2
        obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
        cases kind with
        | cap =>
          cases domSort with
          | space n =>
            obtain ⟨_, _, h2⟩ := except_bind_ok h1
            obtain ⟨codSort, _, h3⟩ := except_bind_ok h2
            cases codSort with
            | space _ | cap =>
                simp only [Except.ok.injEq] at h3; exact Or.inl h3.symm
            | _ => cases h3
          | prop =>
            dsimp only at h1; split at h1
            · cases h1
            · obtain ⟨_, _, h2⟩ := except_bind_ok h1
              obtain ⟨codSort, _, h3⟩ := except_bind_ok h2
              cases codSort with
              | space _ | cap =>
                  simp only [Except.ok.injEq] at h3; exact Or.inl h3.symm
              | _ => cases h3
          | cap =>
            dsimp only at h1; split at h1
            · cases h1
            · obtain ⟨_, _, h2⟩ := except_bind_ok h1
              obtain ⟨codSort, _, h3⟩ := except_bind_ok h2
              cases codSort with
              | space _ | cap =>
                  simp only [Except.ok.injEq] at h3; exact Or.inl h3.symm
              | _ => cases h3
          | _ => cases h1
        | pure =>
          have hPurePi : ∀ (sA : TySort) (A : SortedCode prog sA) (domV : Val)
            (mult' : Mult)
              (hDomSEv : ∀ sEnv ρ, S sEnv ρ → ∃ c,
                SEval prog Δ sEnv dom (SemTy.sortTy sA) A.pack c)
              (hDomEv : eval fuel prog ctx.env dom = .ok domV)
              (codSort : Val)
              (hCodInf : inferTerm fuel prog bound selfRec .erased
                false (ctx.pushFresh mult' domV false) cod = .ok codSort)
              (hRet : (match codSort with
                | Val.space m =>
                    Except.ok (Val.space (if sA == TySort.prop then m else
                    Nat.max sA.toNat m))
                | Val.prop => Except.ok Val.prop
                | _ =>
                    Except.error (CoreError.typeError
                    "invalid Pi codomain sort")) = .ok tyVal),
              ∃ (T : SemTy prog) (sv : SemVal T),
                (∀ sEnv ρ, S sEnv ρ → EvalTySem prog Δ lvl ρ tyVal T) ∧
                (tyVal = .space 2 ∨ ∃ (s : TySort) (code : SortedCode prog s),
                  SemTyEquiv T (SemTy.ofSorted code)) ∧
                (∀ sEnv ρ, S sEnv ρ → ∃ c,
                  SEval prog Δ sEnv (.pi .pure mult dom cod) T sv c) := by
            intro sA A domV mult' hDomSEv hDomEv codSort hCodInf hRet
            have hDomVSp : ValSpaceLe 1 lvl domV :=
              eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hMaxDom)
                hDomEv
            have hDomTySem : ∀ sEnv ρ, S sEnv ρ →
              EvalTySem prog Δ lvl ρ domV (SemTy.ofSorted A) := by
              intro sEnv ρ hS
              obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
              obtain ⟨c, hEv⟩ := hDomSEv sEnv ρ hS
              exact .sort (eval_sound_sem hDefValid hDomEv hCtx.2.2.1 hEv)
                (SortedCode.unpack_pack A)
            cases codSort with
            | space m =>
              simp only [Except.ok.injEq] at hRet; subst hRet
              have hmLe : m ≤ 2 :=
                Nat.le_trans ((inferTerm_space_bound hProg (hRec.spaceLe hProg)
                  (hCtxSp.pushFresh hBundle.lvl_eq hDomVSp) hMaxCod hCodInf).1 m
                  rfl) hMaxCod
              obtain ⟨sB, hBNe, hBNat⟩ := sortOfNatLe2 hmLe
              have hCodAll : ∀ (a : SemVal (SemTy.ofSorted A)),
                  ∃ B : SortedCode prog sB,
                    ∀ sEnv ρ cA (hRel : (SemTy.ofSorted A).toSemType.valRel cA
                      a), S sEnv ρ →
                      ∃ cCod, SEval prog Δ (⟨SemTy.ofSorted A, a, cA,
                        hRel⟩ :: sEnv)
                        cod (SemTy.sortTy sB) B.pack cCod := by
                intro a
                have hB' := hBundle.pushFresh (mult := mult') hDomTySem a
                rcases inferTerm_sem_sound hProg hDefValid hDefCov
                  (hCtxSp.pushFresh hBundle.lvl_eq hDomVSp) hB' hRec.pushFresh
                  hMaxCod hCodInf with
                  hCap | hP | ⟨TC, svC, hTCSem, _, hCSEv⟩
                · cases hCap
                · obtain ⟨sEnv', ρ', hS'⟩ := hB'.1
                  obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv' ρ' hS'
                  exact False.elim (not_isPropTy_of_evalTySem_space hTy0 hProp0)
                · obtain ⟨sEnv', ρ', hS'⟩ := hB'.1
                  have hBSeEq :=
                    sortTy_eq_of_space hBNe hBNat (hTCSem sEnv' ρ' hS')
                  let qB := hBSeEq.transport svC
                  have hQB : SemValEquiv TC (SemTy.sortTy sB) svC qB :=
                    hBSeEq.transport_spec svC
                  refine ⟨SortedCode.unpack sB qB, fun sEnv ρ cA hRel hS => ?_⟩
                  obtain ⟨cCod, hEvC⟩ := hCSEv _ _ ⟨sEnv, ρ, cA, hRel, rfl, rfl,
                    hS⟩
                  rw [SortedCode.pack_unpack]
                  exact ⟨cCod, SEval.cast hEvC hBSeEq hQB⟩
              let B : SemVal (SemTy.ofSorted A) → SortedCode prog sB :=
                fun a => Classical.choose (hCodAll a)
              have hBSpec := fun a => Classical.choose_spec (hCodAll a)
              subst hBNat
              obtain ⟨_, hPiNotSp2⟩ :=
                piSort_val_spec (prog := prog) (Δ := Δ) (lvl := lvl) (ρ :=
                  ρ0) (sA := sA) hBNe
              refine ⟨SemTy.sortTy (TySort.piSort sA sB),
                (SortedCode.mkPi A B).pack,
                fun _ _ _ => (piSort_val_spec (sA := sA) hBNe).1, hPiNotSp2,
                fun sEnv ρ hS => ?_⟩
              obtain ⟨cD, hEvD⟩ := hDomSEv sEnv ρ hS
              exact seval_pi_of_body hEvD (fun a cA hRel =>
                hBSpec a sEnv ρ cA hRel hS)
            | prop =>
              simp only [Except.ok.injEq] at hRet; subst hRet
              have hCodAll : ∀ (a : SemVal (SemTy.ofSorted A)),
                  ∃ B : SortedCode prog .prop,
                    ∀ sEnv ρ cA (hRel : (SemTy.ofSorted A).toSemType.valRel cA
                      a), S sEnv ρ →
                      ∃ cCod, SEval prog Δ (⟨SemTy.ofSorted A, a, cA,
                        hRel⟩ :: sEnv)
                        cod (SemTy.sortTy .prop) B.pack cCod := by
                intro a
                have hB' := hBundle.pushFresh (mult := mult') hDomTySem a
                rcases inferTerm_sem_sound hProg hDefValid hDefCov
                  (hCtxSp.pushFresh hBundle.lvl_eq hDomVSp) hB' hRec.pushFresh
                  hMaxCod hCodInf with
                  hCap | hP | ⟨TC, svC, hTCSem, _, hCSEv⟩
                · cases hCap
                · obtain ⟨sEnv', ρ', hS'⟩ := hB'.1
                  obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv' ρ' hS'
                  exact False.elim (not_isPropTy_of_evalTySem_prop hTy0 hProp0)
                · obtain ⟨sEnv', ρ', hS'⟩ := hB'.1
                  have hBSeEq : SemTyEquiv TC (SemTy.sortTy .prop) :=
                    SemTyEquiv.symm (evalTySem_inv_base.2.2.2.2 (hTCSem sEnv' ρ'
                      hS'))
                  let qB := hBSeEq.transport svC
                  have hQB : SemValEquiv TC (SemTy.sortTy .prop) svC qB :=
                    hBSeEq.transport_spec svC
                  refine ⟨SortedCode.unpack .prop qB, fun sEnv ρ cA hRel hS =>
                    ?_⟩
                  obtain ⟨cCod, hEvC⟩ := hCSEv _ _ ⟨sEnv, ρ, cA, hRel, rfl, rfl,
                    hS⟩
                  rw [SortedCode.pack_unpack]
                  exact ⟨cCod, SEval.cast hEvC hBSeEq hQB⟩
              let B : SemVal (SemTy.ofSorted A) → SortedCode prog .prop :=
                fun a => Classical.choose (hCodAll a)
              have hBSpec := fun a => Classical.choose_spec (hCodAll a)
              have hPiSortProp : TySort.piSort sA .prop = .prop := by
                cases sA <;> rfl
              refine ⟨SemTy.sortTy (TySort.piSort sA .prop),
                (SortedCode.mkPi A B).pack,
                fun _ _ _ => by
                  rw [hPiSortProp]
                  exact .sort (EvalValSem.ofRaw .prop)
                    (SortedCode.unpack_pack _),
                Or.inr (by rw [hPiSortProp]; exact ⟨.s1, _, SemTyEquiv.refl _⟩),
                fun sEnv ρ hS => ?_⟩
              obtain ⟨cD, hEvD⟩ := hDomSEv sEnv ρ hS
              exact seval_pi_of_body hEvD (fun a cA hRel =>
                hBSpec a sEnv ρ cA hRel hS)
            | _ => cases hRet
          cases domSort with
          | space n =>
            obtain ⟨domV, hDomEv, h2⟩ := except_bind_ok h1
            obtain ⟨codSort, hCodInf, hRet⟩ := except_bind_ok h2
            rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
              hRec hMaxDom hDomInf with
              hCap | hP | ⟨TD, svD, hTDSem, _, hDSEv⟩
            · cases hCap
            · obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv0 ρ0 hS0
              exact False.elim (not_isPropTy_of_evalTySem_space hTy0 hProp0)
            · obtain ⟨sA, hANe, hANat, hTDEq⟩ :=
                sortOfSpace_spec (hTDSem sEnv0 ρ0 hS0)
              let qA := hTDEq.transport svD
              have hQA : SemValEquiv TD (SemTy.sortTy sA) svD qA :=
                hTDEq.transport_spec svD
              let A := SortedCode.unpack sA qA
              have hDomSEv : ∀ sEnv ρ, S sEnv ρ → ∃ c,
                SEval prog Δ sEnv dom (SemTy.sortTy sA) A.pack c := by
                intro sEnv ρ hS; obtain ⟨c, hEv⟩ := hDSEv sEnv ρ hS
                rw [SortedCode.pack_unpack]; exact ⟨c, SEval.cast hEv hTDEq hQA⟩
              have hNotPropA : (sA == .prop) = false := by
                cases sA <;> first | exact False.elim (hANe rfl) | rfl
              refine Or.inr (Or.inr (hPurePi sA A domV mult hDomSEv hDomEv
                codSort hCodInf ?_))
              cases codSort with
              | space m => simpa [hNotPropA, hANat] using hRet
              | _ => exact hRet
          | prop =>
            dsimp only at h1; split at h1
            · cases h1
            · obtain ⟨domV, hDomEv, h2⟩ := except_bind_ok h1
              obtain ⟨codSort, hCodInf, hRet⟩ := except_bind_ok h2
              rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
                hRec hMaxDom hDomInf with
                hCap | hP | ⟨TD, svD, hTDSem, _, hDSEv⟩
              · cases hCap
              · obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv0 ρ0 hS0
                exact False.elim (not_isPropTy_of_evalTySem_prop hTy0 hProp0)
              · have hTDEq : SemTyEquiv TD (SemTy.sortTy .prop) :=
                  SemTyEquiv.symm (evalTySem_inv_base.2.2.2.2 (hTDSem sEnv0 ρ0
                    hS0))
                let qA := hTDEq.transport svD
                have hQA : SemValEquiv TD (SemTy.sortTy .prop) svD qA :=
                  hTDEq.transport_spec svD
                let A := SortedCode.unpack .prop qA
                have hDomSEv : ∀ sEnv ρ, S sEnv ρ → ∃ c,
                  SEval prog Δ sEnv dom (SemTy.sortTy .prop) A.pack c := by
                  intro sEnv ρ hS; obtain ⟨c, hEv⟩ := hDSEv sEnv ρ hS
                  rw [SortedCode.pack_unpack]; exact ⟨c,
                    SEval.cast hEv hTDEq hQA⟩
                refine Or.inr (Or.inr (hPurePi .prop A domV .zero hDomSEv hDomEv
                  codSort hCodInf ?_))
                cases codSort with
                | space m => simpa using hRet
                | _ => exact hRet
          | cap =>
            have hNe : (PiKind.pure != PiKind.cap) = true := rfl
            simp [hNe] at h1
          | _ => cases h1
    | .tupleTy fs =>
      subst hTerm; unfold inferTerm at hInfer
      split at hInfer
      · cases hInfer
      · split at hInfer
        · cases hInfer
        · rename_i hLenGe2
          obtain ⟨_, hChkFs, hOk⟩ := except_bind_ok hInfer
          simp only [Except.ok.injEq] at hOk; subst hOk
          cases hFs : fs with
          | nil => rw [hFs] at hLenGe2; simp at hLenGe2
          | cons f1 rest1 =>
            cases hFs2 : rest1 with
            | nil => rw [hFs, hFs2] at hLenGe2; simp at hLenGe2
            | cons f2 rest =>
              have hMaxFs : ∀ g ∈ f1 :: f2 :: rest, termMaxSort g ≤ 2 := by
                have hAll :=
                  termMaxSortList_le (by simpa [termMaxSort] using hMax)
                intro g hg; apply hAll; rw [hFs, hFs2]; exact hg
              rw [hFs, hFs2] at hChkFs
              obtain ⟨T, vT, P, hTailAll⟩ :=
                checkTupleFields_sem_sound hProg hDefValid hDefCov hCtxSp
                  hBundle hRec hMaxFs hChkFs
              refine Or.inr (Or.inr ⟨SemTy.sortTy .s0,
                (SortedCode.mkTupleFull rest.length vT P).pack,
                fun _ _ _ => evalTySem_space_of_sort (s := .s0) (by decide),
                Or.inr ⟨.s1, _, SemTyEquiv.refl _⟩,
                fun sEnv ρ hS =>
                  ⟨_, SEval.ofRaw (.tupleTy (hTailAll sEnv ρ hS))⟩⟩)
    | .tupleProj ix arity tuple =>
      subst hTerm; unfold inferTerm at hInfer
      obtain ⟨tTy, hTInf, h1⟩ := except_bind_ok hInfer
      obtain ⟨bTy, hBase, h2⟩ := except_bind_ok h1
      have hMaxT : termMaxSort tuple ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax
      cases bTy with
      | tupleTy bo env fields =>
        dsimp only at h2
        split at h2
        · cases h2
        · rename_i hBounds
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq,
            decide_eq_true_eq] at hBounds
          have hLenAr : fields.length = arity :=
            Classical.byContradiction fun h => hBounds (Or.inl (Or.inl h))
          have hIxLt : ix < arity :=
            Nat.lt_of_not_le fun h => hBounds (Or.inr h)
          obtain ⟨tVal, hTEv, h3⟩ := except_bind_ok h2
          obtain ⟨fieldTy, hFTEv, hBaseField⟩ := except_bind_ok h3
          obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
          rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec
            hMaxT hTInf with
            hCap | hP | ⟨TT, svT, hTTySem, _, hTSEv⟩
          · subst hCap; simp [baseOfVal] at hBase
          · obtain ⟨_, _, _, hProp0, hTy0, _⟩ := hP sEnv0 ρ0 hS0
            have hNot := (evalTySem_baseOfVal_tupleTy_any hTy0 hBase).1
            exact False.elim (hNot hProp0)
          · obtain ⟨_, f1, f2, rest0, _, T0, vT0, _, A0, hFs0, _, _, hTA0,
                hA0Tup⟩ :=
              evalTySem_baseOfVal_tupleTy_any (hTTySem sEnv0 ρ0 hS0) hBase
            have hRestLen0 : rest0.length + 2 = arity := by
              rw [hFs0] at hLenAr; simpa using hLenAr
            have hIx0 : ix < rest0.length + 2 := by omega
            let pA0 := hTA0.transport svT
            have hPA0 : SemValEquiv TT (SemTy.ofSorted (.s0 A0)) svT pA0 :=
              hTA0.transport_spec svT
            let p0 : SemVal (SemTy.ofSorted (SortedCode.mkTuple rest0.length
                vT0)) :=
              hA0Tup.transport (SortedCode.unrefine pA0)
            have hBp0 : BaseValEquiv prog TT
                (SemTy.ofSorted (SortedCode.mkTuple rest0.length vT0))
                svT p0 :=
              Or.inr ⟨A0, pA0, hTA0, hPA0, hA0Tup, hA0Tup.transport_spec _⟩
            refine Or.inr (Or.inr
              ⟨SemTy.ofSorted (tupleTailProjTy vT0 ix hIx0 p0.down.down.down),
                tupleTailProjVal vT0 ix hIx0 p0.down.down.down,
                ?_, Or.inr ⟨.s0, _, SemTyEquiv.refl _⟩, ?_⟩)
            · intro sEnv ρ hS
              obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
              obtain ⟨_, f1', f2', rest', sEnvT, T', vT', P', A', hFs', hEnvL',
                  hTail', hTA', hA'Tup⟩ :=
                evalTySem_baseOfVal_tupleTy_any (hTTySem sEnv ρ hS) hBase
              have hRestEq : rest'.length = rest0.length := by
                have h1' : fields.length = rest'.length + 2 := by
                  rw [hFs']; rfl
                omega
              let pA' := hTA'.transport svT
              have hPA' : SemValEquiv TT (SemTy.ofSorted (.s0 A')) svT pA' :=
                hTA'.transport_spec svT
              let p' : SemVal (SemTy.ofSorted (SortedCode.mkTuple rest'.length
                  vT')) :=
                hA'Tup.transport (SortedCode.unrefine pA')
              have hBp' : BaseValEquiv prog TT
                  (SemTy.ofSorted (SortedCode.mkTuple rest'.length vT'))
                  svT p' :=
                Or.inr ⟨A', pA', hTA', hPA', hA'Tup, hA'Tup.transport_spec _⟩
              obtain ⟨cT, hEvT⟩ := hTSEv sEnv ρ hS
              have hTVal := eval_sound_sem hDefValid hTEv hCtx.2.2.1 hEvT
              have hTU := evalValSem_unrefineVal_base hTVal hBp'
                (IsBaseTarget.baseView (SortedCode.not_isPropTy_tuple _ _))
              have hArEq : arity = rest'.length + 2 := by
                rw [← hLenAr, hFs']; rfl
              cases hFs'
              obtain ⟨hIx', AF, cF, hFTEvRes, hAFEq⟩ :=
                evalTupleFieldType_sound_sem hDefValid
                  (vTFull := vT') (pVal := p')
                  (by rw [← hArEq]; exact hFTEv)
                  hEnvL' hTU (BaseValEquiv.ofEquiv (SemTyEquiv.refl _)
                    (SemValEquiv.refl _ _))
                  (TupleTailSlice.zero vT' p'.down.down.down) hTail'
              obtain ⟨bc, _, hBaseRes⟩ :=
                baseOfVal_sound_sem hFTEvRes (SemTyEquiv.refl _)
                  (SemValEquiv.refl _ _) hBaseField
              obtain ⟨hTupEq, hTupVal⟩ := BaseValEquiv.congr_of_base
                (SortedCode.not_isPropTy_tuple _ _) hBp' hBp0
                (SemTyEquiv.refl _) (SemValEquiv.refl _ _)
              have hProjEq :=
                tupleTailProj_of_equiv hRestEq vT' vT0 hTupEq p' p0
                  hTupVal ix (by omega) hIx0
              have hEqOut : SemTyEquiv
                  (SemTy.ofSorted (SortedCode.s0 AF).mkBaseOf)
                  (SemTy.ofSorted (tupleTailProjTy vT0 ix hIx0
                    p0.down.down.down)) :=
                SemTyEquiv.trans hAFEq hProjEq
              exact .sort hBaseRes (SemTyEquiv.trans
                (SortedCode.unpack_pack _) hEqOut)
            · intro sEnv ρ hS
              obtain ⟨cT, hEvT⟩ := hTSEv sEnv ρ hS
              have hRelT := (hBp0.valRel hEvT.toRel)
              obtain ⟨cs, _, hEqCT, hList⟩ := hRelT
              subst hEqCT
              have hLenCs : cs.length = arity := by
                have := tupleTail0_listRel_length vT0 hList; omega
              obtain ⟨cOut, hGet, _⟩ := tupleTailProjVal_valRel vT0 hList ix
                hIx0
              obtain ⟨Tp, p0raw, hRawT, hTpEq, hVpEq⟩ := hEvT
              have hBpRaw := hBp0.transLeft hTpEq hVpEq
              exact ⟨cOut, SEval.ofRaw (.tupleProj hLenCs hRestLen0.symm hIx0
                hRawT hBpRaw hGet)⟩
      | _ => cases h2
    | .refineTy tyTerm predTerm =>
      subst hTerm; unfold inferTerm at hInfer
      split at hInfer
      · cases hInfer
      · obtain ⟨tySort, hTyInf, h1⟩ := except_bind_ok hInfer
        have hMaxTy : termMaxSort tyTerm ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
        have hMaxPred : termMaxSort predTerm ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2
        obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
        cases tySort with
        | space n =>
          cases n with
          | succ _ => cases h1
          | zero =>
            obtain ⟨tyVal, hTyEv, h2⟩ := except_bind_ok h1
            obtain ⟨predSort, hPredInf, hOk⟩ := except_bind_ok h2
            cases predSort with
            | prop =>
              simp only [Except.ok.injEq] at hOk; subst hOk
              rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
                hRec hMaxTy hTyInf with
                hCap | hP | ⟨TT, svT, hTTySem, _, hTSEv⟩
              · cases hCap
              · obtain ⟨_, _, _, hProp0, hTy0, _⟩ := hP sEnv0 ρ0 hS0
                exact False.elim (not_isPropTy_of_evalTySem_space hTy0 hProp0)
              · have hSortEq := sortTy_eq_of_space (s := .s0) (by decide) rfl
                  (hTTySem sEnv0 ρ0 hS0)
                let qA := hSortEq.transport svT
                have hQA : SemValEquiv TT (SemTy.sortTy .s0) svT qA :=
                  hSortEq.transport_spec svT
                cases hUn : SortedCode.unpack .s0 qA with
                | s0 A =>
                  have hPack : (SortedCode.s0 A).pack = qA := by
                    rw [← hUn, SortedCode.pack_unpack]
                  have hTSEv' : ∀ sEnv ρ, S sEnv ρ →
                      ∃ cTy, SEval prog Δ sEnv tyTerm (SemTy.sortTy .s0)
                        (SortedCode.s0 A).pack cTy := by
                    intro sEnv ρ hS
                    obtain ⟨cTy, hEv⟩ := hTSEv sEnv ρ hS
                    rw [hPack]
                    exact ⟨cTy, SEval.cast hEv hSortEq hQA⟩
                  have hTyVSp : ValSpaceLe 1 lvl tyVal :=
                    eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort
                      hMaxTy) hTyEv
                  have hTySem : ∀ sEnv ρ, S sEnv ρ →
                      EvalTySem prog Δ lvl ρ tyVal
                        (SemTy.ofSorted (.s0 A)) := by
                    intro sEnv ρ hS
                    obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
                    obtain ⟨cTy, hEv⟩ := hTSEv' sEnv ρ hS
                    exact .sort (eval_sound_sem hDefValid hTyEv hCtx.2.2.1 hEv)
                      (SortedCode.unpack_pack _)
                  have hPredAll : ∀ a : SemVal (SemTy.ofSorted (.s0 A)),
                      ∃ P : SemProp,
                        ∀ sEnv ρ cA
                          (hRel : (SemTy.ofSorted (.s0 A)).toSemType.valRel cA
                            a), S sEnv ρ →
                          ∃ cP, SEval prog Δ
                            (⟨SemTy.ofSorted (.s0 A), a, cA, hRel⟩ :: sEnv)
                            predTerm (SemTy.sortTy .prop)
                            (SortedCode.prop P).pack cP := by
                    intro a
                    have hB' := hBundle.pushFresh (mult := .many) hTySem a
                    rcases inferTerm_sem_sound hProg hDefValid hDefCov
                      (hCtxSp.pushFresh hBundle.lvl_eq hTyVSp) hB'
                      hRec.pushFresh hMaxPred hPredInf with
                      hCap | hP | ⟨TP, svP, hTPSem, _, hPSEv⟩
                    · cases hCap
                    · obtain ⟨sEnv', ρ', hS'⟩ := hB'.1
                      obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv' ρ' hS'
                      exact False.elim
                        (not_isPropTy_of_evalTySem_prop hTy0 hProp0)
                    · obtain ⟨sEnv', ρ', hS'⟩ := hB'.1
                      have hTPEq : SemTyEquiv TP (SemTy.sortTy .prop) :=
                        SemTyEquiv.symm (evalTySem_inv_base.2.2.2.2
                          (hTPSem sEnv' ρ' hS'))
                      let qP := hTPEq.transport svP
                      have hQP : SemValEquiv TP (SemTy.sortTy .prop) svP qP :=
                        hTPEq.transport_spec svP
                      cases hUnP : SortedCode.unpack .prop qP with
                      | prop P =>
                        have hPackP : (SortedCode.prop P).pack = qP := by
                          rw [← hUnP, SortedCode.pack_unpack]
                        refine ⟨P, fun sEnv ρ cA hRel hS => ?_⟩
                        obtain ⟨cP, hEvP⟩ :=
                          hPSEv _ _ ⟨sEnv, ρ, cA, hRel, rfl, rfl, hS⟩
                        rw [hPackP]
                        exact ⟨cP, SEval.cast hEvP hTPEq hQP⟩
                  let P : SemVal (SemTy.ofSorted (.s0 A)) → SemProp :=
                    fun a => Classical.choose (hPredAll a)
                  have hPSpec := fun a => Classical.choose_spec (hPredAll a)
                  refine Or.inr (Or.inr ⟨SemTy.sortTy .s0,
                    (SortedCode.mkRefine (.s0 A) P).pack,
                    fun _ _ _ => evalTySem_space_of_sort (s := .s0)
                      (by decide),
                    Or.inr ⟨.s1, _, SemTyEquiv.refl _⟩,
                    fun sEnv ρ hS => ?_⟩)
                  obtain ⟨cTy, hEvTy⟩ := hTSEv' sEnv ρ hS
                  exact ⟨_, seval_refineTy_of_body hEvTy
                    (fun a cA hRel => hPSpec a sEnv ρ cA hRel hS)⟩
            | _ => cases hOk
        | _ => cases h1
    | .baseOf tyTerm =>
      subst hTerm; unfold inferTerm at hInfer
      split at hInfer
      · cases hInfer
      · obtain ⟨tySort, hTyInf, h1⟩ := except_bind_ok hInfer
        have hMaxTy : termMaxSort tyTerm ≤ 2 := by
          simp [termMaxSort] at hMax; exact hMax
        obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
        cases tySort with
        | space n =>
          cases n with
          | succ _ => cases h1
          | zero =>
            simp only [Except.ok.injEq] at h1; subst h1
            rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
              hRec hMaxTy hTyInf with
              hCap | hP | ⟨TT, svT, hTTySem, _, hTSEv⟩
            · cases hCap
            · obtain ⟨_, _, _, hProp0, hTy0, _⟩ := hP sEnv0 ρ0 hS0
              exact False.elim (not_isPropTy_of_evalTySem_space hTy0 hProp0)
            · have hSortEq := sortTy_eq_of_space (s := .s0) (by decide) rfl
                (hTTySem sEnv0 ρ0 hS0)
              let qA := hSortEq.transport svT
              have hQA : SemValEquiv TT (SemTy.sortTy .s0) svT qA :=
                hSortEq.transport_spec svT
              cases hUn : SortedCode.unpack .s0 qA with
              | s0 A =>
                have hPack : (SortedCode.s0 A).pack = qA := by
                  rw [← hUn, SortedCode.pack_unpack]
                refine Or.inr (Or.inr ⟨SemTy.sortTy .s0,
                  (SortedCode.s0 A).mkBaseOf.pack,
                  fun _ _ _ => evalTySem_space_of_sort (s := .s0) (by decide),
                  Or.inr ⟨.s1, _, SemTyEquiv.refl _⟩,
                  fun sEnv ρ hS => ?_⟩)
                obtain ⟨cTy, hEv⟩ := hTSEv sEnv ρ hS
                have hEv' : SEval prog Δ sEnv tyTerm (SemTy.sortTy .s0)
                    (SortedCode.s0 A).pack cTy := by
                  rw [hPack]; exact SEval.cast hEv hSortEq hQA
                obtain ⟨bc, hBc⟩ := hEv'.toRel.1
                obtain ⟨_, _, hRawT, hTt, hVt⟩ := hEv'
                exact ⟨bc, SEval.ofRaw (.baseOf hRawT hTt hVt hBc)⟩
        | _ => cases h1
    | .unrefine tTerm =>
      subst hTerm; unfold inferTerm at hInfer
      obtain ⟨tTy, hTInf, h1⟩ := except_bind_ok hInfer
      obtain ⟨isS0, hS0, h2⟩ := except_bind_ok h1
      cases isS0
      · cases h2
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
        have hMaxT : termMaxSort tTerm ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax
        obtain ⟨sEnv0, ρ0, hS0'⟩ := hBundle.1
        obtain ⟨_, hCtx0⟩ := hBundle.2 sEnv0 ρ0 hS0'
        rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec
          hMaxT hTInf with
          hCap | hP | ⟨TT, svT, hTTySem, _, hTSEv⟩
        · subst hCap
          cases fuel <;> (unfold valSortIsSpace0 at hS0; cases hS0)
        · refine Or.inr (Or.inl fun sEnv ρ hS => ?_)
          obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
          obtain ⟨T, sv, c, hProp, hTy, hEv⟩ := hP sEnv ρ hS
          obtain ⟨A', hTA', hOr⟩ := valSortIsSpace0_base_pred hDefValid
            hCtx.2.2.2.1 hS0 hTy
          have hBaseEv : EvalTySem prog Δ lvl ρ tyVal
              (SemTy.ofSorted (SortedCode.s0 A').mkBaseOf) := by
            rcases hOr with ⟨_, hVT'⟩ | ⟨b0, hA'B, _, hBaseEq, _⟩
            · obtain ⟨_, _, hB⟩ := baseOfVal_sound_sem hVT'
                (SemTyEquiv.refl _) (SemValEquiv.refl _ _) h2
              exact .sort hB (SortedCode.unpack_pack _)
            · rw [hBaseEq] at h2; cases h2
              rw [space0_mkBaseOf_eq_of_base A' b0 hA'B]
              exact evalTySem_equiv_s0 hTy hTA'
          have hPropA' : IsPropTy (SemTy.ofSorted (.s0 A')) :=
            hProp.of_equiv hTA'
          have hPropBase :
              IsPropTy (SemTy.ofSorted (SortedCode.s0 A').mkBaseOf) :=
            (SortedCode.isProp_mkBaseOf_iff A').mpr hPropA'
          have hEv' := SEval.cast hEv hTA' (hTA'.transport_spec sv)
          obtain ⟨_, _, hRaw, hT0, hV0⟩ := hEv'
          exact ⟨_, _, c, hPropBase, hBaseEv,
            SEval.ofRaw (.unrefine hRaw hT0 hV0)⟩
        · by_cases hPropT : IsPropTy TT
          · refine Or.inr (Or.inl fun sEnv ρ hS => ?_)
            obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
            obtain ⟨A', hTA', hOr⟩ := valSortIsSpace0_base_pred hDefValid
              hCtx.2.2.2.1 hS0 (hTTySem sEnv ρ hS)
            have hBaseEv : EvalTySem prog Δ lvl ρ tyVal
                (SemTy.ofSorted (SortedCode.s0 A').mkBaseOf) := by
              rcases hOr with ⟨_, hVT'⟩ | ⟨b0, hA'B, _, hBaseEq, _⟩
              · obtain ⟨_, _, hB⟩ := baseOfVal_sound_sem hVT'
                  (SemTyEquiv.refl _) (SemValEquiv.refl _ _) h2
                exact .sort hB (SortedCode.unpack_pack _)
              · rw [hBaseEq] at h2; cases h2
                rw [space0_mkBaseOf_eq_of_base A' b0 hA'B]
                exact evalTySem_equiv_s0 (hTTySem sEnv ρ hS) hTA'
            have hPropA' : IsPropTy (SemTy.ofSorted (.s0 A')) :=
              hPropT.of_equiv hTA'
            have hPropBase :
                IsPropTy (SemTy.ofSorted (SortedCode.s0 A').mkBaseOf) :=
              (SortedCode.isProp_mkBaseOf_iff A').mpr hPropA'
            obtain ⟨c, hEv⟩ := hTSEv sEnv ρ hS
            have hEv' := SEval.cast hEv hTA' (hTA'.transport_spec svT)
            obtain ⟨_, _, hRaw, hT0, hV0⟩ := hEv'
            exact ⟨_, _, c, hPropBase, hBaseEv,
              SEval.ofRaw (.unrefine hRaw hT0 hV0)⟩
          · obtain ⟨A0, hTA0⟩ := valSortIsSpace0_sound hDefValid hCtx0.2.2.2.1
              hS0 (hTTySem sEnv0 ρ0 hS0')
            have hNotA0 : ¬ IsPropTy (SemTy.ofSorted (.s0 A0)) := fun hp =>
              hPropT (hp.of_equiv (SemTyEquiv.symm hTA0))
            let svA0 := hTA0.transport svT
            have hSvA0 : SemValEquiv TT (SemTy.ofSorted (.s0 A0)) svT svA0 :=
              hTA0.transport_spec svT
            refine Or.inr (Or.inr
              ⟨SemTy.ofSorted (SortedCode.s0 A0).mkBaseOf,
                SortedCode.unrefine svA0, ?_,
                Or.inr ⟨.s0, _, SemTyEquiv.refl _⟩, ?_⟩)
            · intro sEnv ρ hS
              obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
              obtain ⟨A', hTA', hOr⟩ := valSortIsSpace0_base_pred hDefValid
                hCtx.2.2.2.1 hS0 (hTTySem sEnv ρ hS)
              have hA'A0 : SemTyEquiv (SemTy.ofSorted (.s0 A'))
                  (SemTy.ofSorted (.s0 A0)) :=
                SemTyEquiv.trans (SemTyEquiv.symm hTA') hTA0
              have hNotA' : ¬ IsPropTy (SemTy.ofSorted (.s0 A')) := fun hp =>
                hNotA0 (hp.of_equiv hA'A0)
              have hNon := nonPropEq0_of_equiv_s0 hNotA' hA'A0
              rcases hOr with ⟨cT, hVT'⟩ | ⟨b0, hA'B, _, hBaseEq, _⟩
              · have hPackEq := SortedCode.pack_eq_of_nonPropEq0 hNon
                have hVT0 : EvalValSem prog Δ lvl ρ tTy (SemTy.sortTy .s0)
                    (SortedCode.s0 A0).pack cT := by
                  rw [← hPackEq]; exact hVT'
                obtain ⟨_, _, hBaseEv⟩ := baseOfVal_sound_sem hVT0
                  (SemTyEquiv.refl _) (SemValEquiv.refl _ _) h2
                exact .sort hBaseEv (SortedCode.unpack_pack _)
              · rw [hBaseEq] at h2; cases h2
                have hBaseEqTy := SortedCode.mkBaseOf_equiv hNon
                rw [space0_mkBaseOf_eq_of_base A' b0 hA'B] at hBaseEqTy
                exact evalTySem_equiv_s0 (hTTySem sEnv ρ hS)
                  (SemTyEquiv.trans hTA' hBaseEqTy)
            · intro sEnv ρ hS
              obtain ⟨c, hEv⟩ := hTSEv sEnv ρ hS
              have hEv' := SEval.cast hEv hTA0 hSvA0
              obtain ⟨_, _, hRaw, hT0, hV0⟩ := hEv'
              exact ⟨c, SEval.ofRaw (.unrefine hRaw hT0 hV0)⟩
    | .proofOf tTerm =>
      subst hTerm; unfold inferTerm at hInfer
      split at hInfer
      · cases hInfer
      · obtain ⟨tTy, hTInf, h1⟩ := except_bind_ok hInfer
        obtain ⟨isS0, hS0, h2⟩ := except_bind_ok h1
        cases isS0
        · cases h2
        · obtain ⟨tVal, hTEv, hPred⟩ := except_bind_ok h2
          have hMaxT : termMaxSort tTerm ≤ 2 := by
            simp [termMaxSort, Nat.max_le] at hMax; exact hMax
          rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec
            hMaxT hTInf with
            hCap | hP | ⟨TT, svT, hTTySem, _, hTSEv⟩
          · subst hCap
            cases fuel <;> (unfold valSortIsSpace0 at hS0; cases hS0)
          · refine Or.inr (Or.inl fun sEnv ρ hS => ?_)
            obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
            obtain ⟨T, sv, c, _, hTy, hEv⟩ := hP sEnv ρ hS
            obtain ⟨A', hTA', hOr⟩ := valSortIsSpace0_base_pred hDefValid
              hCtx.2.2.2.1 hS0 hTy
            let sv' := hTA'.transport sv
            have hEv' := SEval.cast hEv hTA' (hTA'.transport_spec sv)
            have hTVal := eval_sound_sem hDefValid hTEv hCtx.2.2.1 hEv'
            have hUnVal := evalValSem_unrefine_s0 hTVal
            have hPredTy : EvalTySem prog Δ lvl ρ tyVal
                (SemTy.prop ((SortedCode.s0 A').predOf
                  (SortedCode.unrefine sv'))) := by
              rcases hOr with ⟨_, hVT'⟩ | ⟨b0, hA'B, _, _, hPredEq⟩
              · have hTyRel := hVT'.toEvalVal.2
                have hVRel := (SortedCode.unrefine_valRel c sv').mpr
                  hEv'.toRel
                obtain ⟨cOut, hCPred, _⟩ := space0_valRel_elim hTyRel hVRel
                exact .sort (predOfVal_sound_sem hDefValid hPred hVT'
                  (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hUnVal
                  (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hCPred)
                  (SortedCode.unpack_pack _)
              · have hPT := hPredEq _ _ _ hPred; subst hPT
                rw [space0_predOf_eq_of_base A' b0 hA'B]
                exact .sort (EvalValSem.ofRaw .propTrue)
                  (SortedCode.unpack_pack _)
            obtain ⟨_, _, hRaw, hT0, hV0⟩ := hEv'
            exact ⟨_, _, .trueIntro, ⟨_, SemTyEquiv.refl _⟩, hPredTy,
              SEval.ofRaw (.proofOf hRaw hT0 hV0)⟩
          · refine Or.inr (Or.inl fun sEnv ρ hS => ?_)
            obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
            obtain ⟨A', hTA', hOr⟩ := valSortIsSpace0_base_pred hDefValid
              hCtx.2.2.2.1 hS0 (hTTySem sEnv ρ hS)
            let sv' := hTA'.transport svT
            obtain ⟨c, hEv⟩ := hTSEv sEnv ρ hS
            have hEv' := SEval.cast hEv hTA' (hTA'.transport_spec svT)
            have hTVal := eval_sound_sem hDefValid hTEv hCtx.2.2.1 hEv'
            have hUnVal := evalValSem_unrefine_s0 hTVal
            have hPredTy : EvalTySem prog Δ lvl ρ tyVal
                (SemTy.prop ((SortedCode.s0 A').predOf
                  (SortedCode.unrefine sv'))) := by
              rcases hOr with ⟨_, hVT'⟩ | ⟨b0, hA'B, _, _, hPredEq⟩
              · have hTyRel := hVT'.toEvalVal.2
                have hVRel := (SortedCode.unrefine_valRel c sv').mpr
                  hEv'.toRel
                obtain ⟨cOut, hCPred, _⟩ := space0_valRel_elim hTyRel hVRel
                exact .sort (predOfVal_sound_sem hDefValid hPred hVT'
                  (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hUnVal
                  (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hCPred)
                  (SortedCode.unpack_pack _)
              · have hPT := hPredEq _ _ _ hPred; subst hPT
                rw [space0_predOf_eq_of_base A' b0 hA'B]
                exact .sort (EvalValSem.ofRaw .propTrue)
                  (SortedCode.unpack_pack _)
            obtain ⟨_, _, hRaw, hT0, hV0⟩ := hEv'
            exact ⟨_, _, .trueIntro, ⟨_, SemTyEquiv.refl _⟩, hPredTy,
              SEval.ofRaw (.proofOf hRaw hT0 hV0)⟩
    | .propTrue =>
      subst hTerm; unfold inferTerm at hInfer
      split at hInfer
      · cases hInfer
      · simp only [Except.ok.injEq] at hInfer; subst hInfer
        refine Or.inr (Or.inr ⟨SemTy.sortTy .prop,
          (SortedCode.prop SemProp.propTrue).pack,
          fun _ _ _ => .sort (EvalValSem.ofRaw .prop)
            (SortedCode.unpack_pack _),
          Or.inr ⟨.s1, _, SemTyEquiv.refl _⟩,
          fun sEnv _ _ => ⟨.propTrue, SEval.ofRaw (.propTrue sEnv)⟩⟩)
    | .propAnd left right =>
      subst hTerm; unfold inferTerm at hInfer
      split at hInfer
      · cases hInfer
      · obtain ⟨lSort, hLInf, h1⟩ := except_bind_ok hInfer
        have hMaxL : termMaxSort left ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
        have hMaxR : termMaxSort right ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2
        obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
        cases lSort with
        | prop =>
          obtain ⟨lVal, hLEv, h2⟩ := except_bind_ok h1
          obtain ⟨rSort, hRInf, hOk⟩ := except_bind_ok h2
          cases rSort with
          | prop =>
            simp only [Except.ok.injEq] at hOk; subst hOk
            rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
              hRec hMaxL hLInf with
              hCap | hP | ⟨TL, svL, hTLSem, _, hLSEv⟩
            · cases hCap
            · obtain ⟨_, _, _, hProp0, hTy0, _⟩ := hP sEnv0 ρ0 hS0
              exact False.elim (not_isPropTy_of_evalTySem_prop hTy0 hProp0)
            · have hTLEq : SemTyEquiv TL (SemTy.sortTy .prop) :=
                SemTyEquiv.symm (evalTySem_inv_base.2.2.2.2 (hTLSem sEnv0 ρ0
                  hS0))
              let qL := hTLEq.transport svL
              have hQL : SemValEquiv TL (SemTy.sortTy .prop) svL qL :=
                hTLEq.transport_spec svL
              cases hUnL : SortedCode.unpack .prop qL with
              | prop lp =>
                have hPackL : (SortedCode.prop lp).pack = qL := by
                  rw [← hUnL, SortedCode.pack_unpack]
                have hLSEv' : ∀ sEnv ρ, S sEnv ρ →
                    ∃ cL, SEval prog Δ sEnv left (SemTy.sortTy .prop)
                      (SortedCode.prop lp).pack cL := by
                  intro sEnv ρ hS
                  obtain ⟨cL, hEvL⟩ := hLSEv sEnv ρ hS
                  rw [hPackL]
                  exact ⟨cL, SEval.cast hEvL hTLEq hQL⟩
                have hLValSp : ValSpaceLe 1 lvl lVal :=
                  eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hMaxL)
                    hLEv
                have hLTySem : ∀ sEnv ρ, S sEnv ρ →
                    EvalTySem prog Δ lvl ρ lVal (SemTy.prop lp) := by
                  intro sEnv ρ hS
                  obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
                  obtain ⟨cL, hEvL⟩ := hLSEv' sEnv ρ hS
                  exact .sort (eval_sound_sem hDefValid hLEv hCtx.2.2.1 hEvL)
                    (SortedCode.unpack_pack _)
                have hQAll : ∀ a : (SemType.ofProp lp).Carrier,
                    ∃ q : SemProp,
                      ∀ sEnv ρ cA
                        (hRel : (SemTy.prop lp).toSemType.valRel cA
                          (SemVal.ofPropCarrier a)), S sEnv ρ →
                        ∃ cR, SEval prog Δ
                          (⟨SemTy.prop lp, SemVal.ofPropCarrier a, cA,
                            hRel⟩ :: sEnv)
                          right (SemTy.sortTy .prop)
                          (SortedCode.prop q).pack cR := by
                  intro a
                  have hB' := hBundle.pushFresh (mult := .zero) hLTySem
                    (SemVal.ofPropCarrier a)
                  rcases inferTerm_sem_sound hProg hDefValid hDefCov
                    (hCtxSp.pushFresh hBundle.lvl_eq hLValSp) hB' hRec.pushFresh
                    hMaxR hRInf with
                    hCap | hP | ⟨TR, svR, hTRSem, _, hRSEv⟩
                  · cases hCap
                  · obtain ⟨sEnv', ρ', hS'⟩ := hB'.1
                    obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv' ρ' hS'
                    exact False.elim
                      (not_isPropTy_of_evalTySem_prop hTy0 hProp0)
                  · obtain ⟨sEnv', ρ', hS'⟩ := hB'.1
                    have hTREq : SemTyEquiv TR (SemTy.sortTy .prop) :=
                      SemTyEquiv.symm (evalTySem_inv_base.2.2.2.2
                        (hTRSem sEnv' ρ' hS'))
                    let qR := hTREq.transport svR
                    have hQR : SemValEquiv TR (SemTy.sortTy .prop) svR qR :=
                      hTREq.transport_spec svR
                    cases hUnR : SortedCode.unpack .prop qR with
                    | prop q =>
                      have hPackR : (SortedCode.prop q).pack = qR := by
                        rw [← hUnR, SortedCode.pack_unpack]
                      refine ⟨q, fun sEnv ρ cA hRel hS => ?_⟩
                      obtain ⟨cR, hEvR⟩ :=
                        hRSEv _ _ ⟨sEnv, ρ, cA, hRel, rfl, rfl, hS⟩
                      rw [hPackR]
                      exact ⟨cR, SEval.cast hEvR hTREq hQR⟩
                let q : (SemType.ofProp lp).Carrier → SemProp :=
                  fun a => Classical.choose (hQAll a)
                have hQSpec := fun a => Classical.choose_spec (hQAll a)
                refine Or.inr (Or.inr ⟨SemTy.sortTy .prop,
                  (SortedCode.prop (SemProp.and lp q)).pack,
                  fun _ _ _ => .sort (EvalValSem.ofRaw .prop)
                    (SortedCode.unpack_pack _),
                  Or.inr ⟨.s1, _, SemTyEquiv.refl _⟩,
                  fun sEnv ρ hS => ?_⟩)
                obtain ⟨cL, Tl, svl, hRawL, hTl, hVl⟩ := hLSEv' sEnv ρ hS
                have hRelL := (SEval.ofRaw hRawL |>.cast hTl hVl).toRel
                have hExR : ∀ a cA
                    (hRel : (SemTy.prop lp).toSemType.valRel cA
                      (SemVal.ofPropCarrier a)),
                    ∃ (Tc : SemTy prog) (svc : SemVal Tc) (cR : CVal),
                      SEvalRaw prog Δ
                        (⟨SemTy.prop lp, SemVal.ofPropCarrier a, cA, hRel⟩ ::
                          sEnv)
                        right Tc svc cR ∧
                      SemTyEquiv Tc (SemTy.sortTy .prop) ∧
                      SemValEquiv Tc (SemTy.sortTy .prop) svc
                        (SortedCode.prop (q a)).pack := by
                  intro a cA hRel
                  obtain ⟨cR, Tc, svc, hRawR, hTc, hVc⟩ :=
                    hQSpec a sEnv ρ cA hRel hS
                  exact ⟨Tc, svc, cR, hRawR, hTc, hVc⟩
                by_cases hCL : cL = .propTrue
                · subst hCL
                  let a0 : (SemType.ofProp lp).Carrier :=
                    ⟨hRelL.2 rfl, .trueIntro, lp.trueRel⟩
                  obtain ⟨cR, Tr, svr, hRawR, hTr, hVr⟩ :=
                    hQSpec a0 sEnv ρ .trueIntro lp.trueRel hS
                  have hPropR : IsPropCVal cR :=
                    (SEval.ofRaw hRawR |>.cast hTr hVr).toRel.1
                  exact ⟨cR, SEval.ofRaw (.propAndTrueLeft hRawL hTl hVl
                    (TcAll := fun a cA hRel =>
                      Classical.choose (hExR a cA hRel))
                    (svcAll := fun a cA hRel =>
                      Classical.choose (Classical.choose_spec
                        (hExR a cA hRel)))
                    (cAll := fun a cA hRel =>
                      Classical.choose (Classical.choose_spec
                        (Classical.choose_spec (hExR a cA hRel))))
                    (fun a cA hRel =>
                      (Classical.choose_spec (Classical.choose_spec
                        (Classical.choose_spec (hExR a cA hRel)))).1)
                    (fun a cA hRel =>
                      (Classical.choose_spec (Classical.choose_spec
                        (Classical.choose_spec (hExR a cA hRel)))).2.1)
                    (fun a cA hRel =>
                      (Classical.choose_spec (Classical.choose_spec
                        (Classical.choose_spec (hExR a cA hRel)))).2.2)
                    hRawR hTr hVr hPropR)⟩
                · by_cases hSp : right = .var 1 ∧
                      semEnvCvals sEnv = [.propTrue]
                  · rcases hSp with ⟨rfl, hEnvEq⟩
                    cases sEnv with
                    | nil => simp [semEnvCvals] at hEnvEq
                    | cons eQ sRest =>
                      cases sRest with
                      | cons _ _ => simp [semEnvCvals] at hEnvEq
                      | nil =>
                        simp only [semEnvCvals, List.map_cons, List.map_nil,
                          List.cons.injEq, and_true] at hEnvEq
                        exact ⟨cL, SEval.ofRaw (.propAndTrueRight hEnvEq hRawL
                          hTl hVl hCL hRelL.1
                          (TcAll := fun a cA hRel =>
                            Classical.choose (hExR a cA hRel))
                          (svcAll := fun a cA hRel =>
                            Classical.choose (Classical.choose_spec
                              (hExR a cA hRel)))
                          (cAll := fun a cA hRel =>
                            Classical.choose (Classical.choose_spec
                              (Classical.choose_spec (hExR a cA hRel))))
                          (fun a cA hRel =>
                            (Classical.choose_spec (Classical.choose_spec
                              (Classical.choose_spec (hExR a cA hRel)))).1)
                          (fun a cA hRel =>
                            (Classical.choose_spec (Classical.choose_spec
                              (Classical.choose_spec (hExR a cA hRel)))).2.1)
                          (fun a cA hRel =>
                            (Classical.choose_spec (Classical.choose_spec
                              (Classical.choose_spec (hExR a cA hRel)))).2.2))⟩
                  · have hNot : right ≠ .var 1 ∨
                        semEnvCvals sEnv ≠ [.propTrue] := by
                      by_cases hR : right = .var 1
                      · exact Or.inr fun hE => hSp ⟨hR, hE⟩
                      · exact Or.inl hR
                    exact ⟨_, SEval.ofRaw (.propAnd hRawL hTl hVl hCL hNot
                      (TcAll := fun a cA hRel =>
                        Classical.choose (hExR a cA hRel))
                      (svcAll := fun a cA hRel =>
                        Classical.choose (Classical.choose_spec
                          (hExR a cA hRel)))
                      (cAll := fun a cA hRel =>
                        Classical.choose (Classical.choose_spec
                          (Classical.choose_spec (hExR a cA hRel))))
                      (fun a cA hRel =>
                        (Classical.choose_spec (Classical.choose_spec
                          (Classical.choose_spec (hExR a cA hRel)))).1)
                      (fun a cA hRel =>
                        (Classical.choose_spec (Classical.choose_spec
                          (Classical.choose_spec (hExR a cA hRel)))).2.1)
                      (fun a cA hRel =>
                        (Classical.choose_spec (Classical.choose_spec
                          (Classical.choose_spec (hExR a cA hRel)))).2.2))⟩
          | _ => cases hOk
        | _ => cases h1
    | .predOf tyTerm valTerm =>
      subst hTerm; unfold inferTerm at hInfer
      split at hInfer
      · cases hInfer
      · obtain ⟨tySort, hTyInf, h1⟩ := except_bind_ok hInfer
        have hMaxTy : termMaxSort tyTerm ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
        have hMaxVal : termMaxSort valTerm ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2
        obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
        cases tySort with
        | space n =>
          cases n with
          | succ _ => cases h1
          | zero =>
            obtain ⟨tyVal, hTyEv, h2⟩ := except_bind_ok h1
            obtain ⟨bTy, hBase, h3⟩ := except_bind_ok h2
            obtain ⟨_, hChkVal, hOk⟩ := except_bind_ok h3
            simp only [Except.ok.injEq] at hOk; subst hOk
            rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
              hRec hMaxTy hTyInf with
              hCap | hP | ⟨TT, svT, hTTySem, _, hTSEv⟩
            · cases hCap
            · obtain ⟨_, _, _, hProp0, hTy0, _⟩ := hP sEnv0 ρ0 hS0
              exact False.elim (not_isPropTy_of_evalTySem_space hTy0 hProp0)
            · have hSortEq := sortTy_eq_of_space (s := .s0) (by decide) rfl
                (hTTySem sEnv0 ρ0 hS0)
              let qA := hSortEq.transport svT
              have hQA : SemValEquiv TT (SemTy.sortTy .s0) svT qA :=
                hSortEq.transport_spec svT
              cases hUn : SortedCode.unpack .s0 qA with
              | s0 A =>
                have hPack : (SortedCode.s0 A).pack = qA := by
                  rw [← hUn, SortedCode.pack_unpack]
                have hTSEv' : ∀ sEnv ρ, S sEnv ρ →
                    ∃ cTy, SEval prog Δ sEnv tyTerm (SemTy.sortTy .s0)
                      (SortedCode.s0 A).pack cTy := by
                  intro sEnv ρ hS
                  obtain ⟨cTy, hEv⟩ := hTSEv sEnv ρ hS
                  rw [hPack]
                  exact ⟨cTy, SEval.cast hEv hSortEq hQA⟩
                have hTyVSp : ValSpaceLe 1 lvl tyVal :=
                  eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hMaxTy)
                    hTyEv
                have hBSp : ValSpaceLe 1 lvl bTy := hTyVSp.baseOfVal hBase
                have hBTySem : ∀ sEnv ρ, S sEnv ρ →
                    EvalTySem prog Δ lvl ρ bTy
                      (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) := by
                  intro sEnv ρ hS
                  obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
                  obtain ⟨cTy, hEv⟩ := hTSEv' sEnv ρ hS
                  have hTyV := eval_sound_sem hDefValid hTyEv hCtx.2.2.1 hEv
                  obtain ⟨bc, _, hBaseEv⟩ := baseOfVal_sound_sem hTyV
                    (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hBase
                  exact .sort hBaseEv (SortedCode.unpack_pack _)
                obtain ⟨y, hVSEv⟩ :=
                  checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
                    hRec hMaxVal hChkVal hBSp hBTySem
                    ⟨.s0, _, SemTyEquiv.refl _⟩
                refine Or.inr (Or.inr ⟨SemTy.sortTy .prop,
                  (SortedCode.prop ((SortedCode.s0 A).predOf y)).pack,
                  fun _ _ _ => .sort (EvalValSem.ofRaw .prop)
                    (SortedCode.unpack_pack _),
                  Or.inr ⟨.s1, _, SemTyEquiv.refl _⟩,
                  fun sEnv ρ hS => ?_⟩)
                obtain ⟨cTy, Tt, svt, hRawT, hTt, hVt⟩ := hTSEv' sEnv ρ hS
                obtain ⟨cV, Tv, svv, hRawV, hTv, hVv⟩ := hVSEv sEnv ρ hS
                have hTyRel := (SEval.ofRaw hRawT |>.cast hTt hVt).toRel
                have hVRel := (SEval.ofRaw hRawV |>.cast hTv hVv).toRel
                obtain ⟨cOut, hCPred, _⟩ := space0_valRel_elim hTyRel hVRel
                exact ⟨cOut, SEval.ofRaw (.predOf hRawT hTt hVt hRawV hTv hVv
                  hCPred)⟩
        | _ => cases h1
    | .propWeaken pTerm tgtTerm =>
      subst hTerm; unfold inferTerm at hInfer
      split at hInfer
      · cases hInfer
      · obtain ⟨pTy, hPInf, h1⟩ := except_bind_ok hInfer
        obtain ⟨pIsProp, hPIsP, h2⟩ := except_bind_ok h1
        cases pIsProp
        · cases h2
        · obtain ⟨tSort, hTInf, h3⟩ := except_bind_ok h2
          cases tSort with
          | prop =>
            obtain ⟨tVal, hTEv, h4⟩ := except_bind_ok h3
            obtain ⟨ok, hSub, hOk⟩ := except_bind_ok h4
            cases ok with
            | false => cases hOk
            | true =>
              simp only [↓reduceIte, Except.ok.injEq] at hOk; subst hOk
              have hMaxP : termMaxSort pTerm ≤ 2 := by
                simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
              have hMaxT : termMaxSort tgtTerm ≤ 2 := by
                simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2
              obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
              rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
                hRec hMaxT hTInf with
                hCap | hPT | ⟨TT, svT, hTTSem, _, hTSEv⟩
              · cases hCap
              · obtain ⟨_, _, _, hProp0, hTy0, _⟩ := hPT sEnv0 ρ0 hS0
                exact False.elim (not_isPropTy_of_evalTySem_prop hTy0 hProp0)
              · have hTTEq : SemTyEquiv TT (SemTy.sortTy .prop) :=
                  SemTyEquiv.symm (evalTySem_inv_base.2.2.2.2
                    (hTTSem sEnv0 ρ0 hS0))
                let qT := hTTEq.transport svT
                have hQT : SemValEquiv TT (SemTy.sortTy .prop) svT qT :=
                  hTTEq.transport_spec svT
                cases hUnT : SortedCode.unpack .prop qT with
                | prop pTgt =>
                  have hPackT : (SortedCode.prop pTgt).pack = qT := by
                    rw [← hUnT, SortedCode.pack_unpack]
                  have hTSEv' : ∀ sEnv ρ, S sEnv ρ →
                      ∃ cT, SEval prog Δ sEnv tgtTerm (SemTy.sortTy .prop)
                        (SortedCode.prop pTgt).pack cT := by
                    intro sEnv ρ hS
                    obtain ⟨cT, hEvT⟩ := hTSEv sEnv ρ hS
                    rw [hPackT]
                    exact ⟨cT, SEval.cast hEvT hTTEq hQT⟩
                  rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp
                    hBundle hRec hMaxP hPInf with
                    hCap | hPP | ⟨TP, svP, hTPSem, _, hPSEv⟩
                  · subst hCap; simp [isPropVal] at hPIsP
                  · refine Or.inr (Or.inl fun sEnv ρ hS => ?_)
                    obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
                    obtain ⟨Tp, svp, cP, _, hPTy, hEvP⟩ := hPP sEnv ρ hS
                    cases hPTy with
                    | space2 => simp [isPropVal] at hPIsP
                    | sort hVP hEqP =>
                      obtain ⟨pSrc, rfl, hPSrcTy, hPSrcEq⟩ :=
                        isPropVal_sound hDefValid hCtx.2.2.2.1 hPIsP hVP
                      obtain ⟨cT, hEvT⟩ := hTSEv' sEnv ρ hS
                      have hTgtTy : EvalTySem prog Δ lvl ρ tVal
                          (SemTy.prop pTgt) :=
                        .sort (eval_sound_sem hDefValid hTEv hCtx.2.2.1 hEvT)
                          (SortedCode.unpack_pack _)
                      have hImp := (clauseSubset_sound hDefValid
                        hCtx.2.2.2.1.toSEnvValid hSub hPSrcTy hTgtTy).1
                      have hPTyEq := SemTyEquiv.trans hPSrcEq (by
                        simpa using hEqP)
                      let sp' := (SemTyEquiv.symm hPTyEq).transport svp
                      have hEvP' := SEval.cast hEvP (SemTyEquiv.symm hPTyEq)
                        ((SemTyEquiv.symm hPTyEq).transport_spec svp)
                      obtain ⟨_, _, hRawP, hTp, hVp⟩ := hEvP'
                      obtain ⟨_, _, hRawT, hTt, hVt⟩ := hEvT
                      exact ⟨SemTy.prop pTgt,
                        SemVal.mkProp (hImp sp'.prop_holds)
                          ⟨.trueIntro, pTgt.trueRel⟩,
                        .trueIntro, ⟨pTgt, SemTyEquiv.refl _⟩, hTgtTy,
                        SEval.ofRaw (.propWeaken hRawP hTp hVp hRawT hTt hVt
                          hImp)⟩
                  · refine Or.inr (Or.inl fun sEnv ρ hS => ?_)
                    obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
                    cases hTPSem sEnv ρ hS with
                    | space2 => simp [isPropVal] at hPIsP
                    | sort hVP hEqP =>
                      obtain ⟨pSrc, rfl, hPSrcTy, hPSrcEq⟩ :=
                        isPropVal_sound hDefValid hCtx.2.2.2.1 hPIsP hVP
                      obtain ⟨cT, hEvT⟩ := hTSEv' sEnv ρ hS
                      have hTgtTy : EvalTySem prog Δ lvl ρ tVal
                          (SemTy.prop pTgt) :=
                        .sort (eval_sound_sem hDefValid hTEv hCtx.2.2.1 hEvT)
                          (SortedCode.unpack_pack _)
                      have hImp := (clauseSubset_sound hDefValid
                        hCtx.2.2.2.1.toSEnvValid hSub hPSrcTy hTgtTy).1
                      have hPTyEq := SemTyEquiv.trans hPSrcEq (by
                        simpa using hEqP)
                      let sp' := (SemTyEquiv.symm hPTyEq).transport svP
                      obtain ⟨cP, hEvP⟩ := hPSEv sEnv ρ hS
                      have hEvP' := SEval.cast hEvP (SemTyEquiv.symm hPTyEq)
                        ((SemTyEquiv.symm hPTyEq).transport_spec svP)
                      obtain ⟨_, _, hRawP, hTp, hVp⟩ := hEvP'
                      obtain ⟨_, _, hRawT, hTt, hVt⟩ := hEvT
                      exact ⟨SemTy.prop pTgt,
                        SemVal.mkProp (hImp sp'.prop_holds)
                          ⟨.trueIntro, pTgt.trueRel⟩,
                        .trueIntro, ⟨pTgt, SemTyEquiv.refl _⟩, hTgtTy,
                        SEval.ofRaw (.propWeaken hRawP hTp hVp hRawT hTt hVt
                          hImp)⟩
          | _ => cases h3
    | .liaProof ty pTerm tgtTerm cert =>
      subst hTerm; unfold inferTerm at hInfer
      split at hInfer
      · cases hInfer
      · obtain ⟨pTy, hPInf, h1⟩ := except_bind_ok hInfer
        obtain ⟨pIsProp, hPIsP, h2⟩ := except_bind_ok h1
        cases pIsProp
        · cases h2
        · obtain ⟨tSort, hTInf, h3⟩ := except_bind_ok h2
          cases tSort with
          | prop =>
            obtain ⟨tVal, hTEv, h4⟩ := except_bind_ok h3
            obtain ⟨ok, hLia, hOk⟩ := except_bind_ok h4
            cases ok with
            | false => cases hOk
            | true =>
              simp only [↓reduceIte, Except.ok.injEq] at hOk; subst hOk
              have hMaxP : termMaxSort pTerm ≤ 2 := by
                simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
              have hMaxT : termMaxSort tgtTerm ≤ 2 := by
                simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2
              obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
              rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
                hRec hMaxT hTInf with
                hCap | hPT | ⟨TT, svT, hTTSem, _, hTSEv⟩
              · cases hCap
              · obtain ⟨_, _, _, hProp0, hTy0, _⟩ := hPT sEnv0 ρ0 hS0
                exact False.elim (not_isPropTy_of_evalTySem_prop hTy0 hProp0)
              · have hTTEq : SemTyEquiv TT (SemTy.sortTy .prop) :=
                  SemTyEquiv.symm (evalTySem_inv_base.2.2.2.2
                    (hTTSem sEnv0 ρ0 hS0))
                let qT := hTTEq.transport svT
                have hQT : SemValEquiv TT (SemTy.sortTy .prop) svT qT :=
                  hTTEq.transport_spec svT
                cases hUnT : SortedCode.unpack .prop qT with
                | prop pTgt =>
                  have hPackT : (SortedCode.prop pTgt).pack = qT := by
                    rw [← hUnT, SortedCode.pack_unpack]
                  have hTSEv' : ∀ sEnv ρ, S sEnv ρ →
                      ∃ cT, SEval prog Δ sEnv tgtTerm (SemTy.sortTy .prop)
                        (SortedCode.prop pTgt).pack cT := by
                    intro sEnv ρ hS
                    obtain ⟨cT, hEvT⟩ := hTSEv sEnv ρ hS
                    rw [hPackT]
                    exact ⟨cT, SEval.cast hEvT hTTEq hQT⟩
                  rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp
                    hBundle hRec hMaxP hPInf with
                    hCap | hPP | ⟨TP, svP, hTPSem, _, hPSEv⟩
                  · subst hCap; simp [isPropVal] at hPIsP
                  · refine Or.inr (Or.inl fun sEnv ρ hS => ?_)
                    obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
                    obtain ⟨Tp, svp, cP, _, hPTy, hEvP⟩ := hPP sEnv ρ hS
                    cases hPTy with
                    | space2 => simp [isPropVal] at hPIsP
                    | sort hVP hEqP =>
                      obtain ⟨pSrc, rfl, hPSrcTy, hPSrcEq⟩ :=
                        isPropVal_sound hDefValid hCtx.2.2.2.1 hPIsP hVP
                      obtain ⟨cT, hEvT⟩ := hTSEv' sEnv ρ hS
                      have hTgtTy : EvalTySem prog Δ lvl ρ tVal
                          (SemTy.prop pTgt) :=
                        .sort (eval_sound_sem hDefValid hTEv hCtx.2.2.1 hEvT)
                          (SortedCode.unpack_pack _)
                      have hImp := liaCheck_sound hDefValid
                        hCtx.2.2.2.1.toSEnvValid hLia hPSrcTy hTgtTy
                      have hPTyEq := SemTyEquiv.trans hPSrcEq (by
                        simpa using hEqP)
                      let sp' := (SemTyEquiv.symm hPTyEq).transport svp
                      have hEvP' := SEval.cast hEvP (SemTyEquiv.symm hPTyEq)
                        ((SemTyEquiv.symm hPTyEq).transport_spec svp)
                      obtain ⟨_, _, hRawP, hTp, hVp⟩ := hEvP'
                      obtain ⟨_, _, hRawT, hTt, hVt⟩ := hEvT
                      exact ⟨SemTy.prop pTgt,
                        SemVal.mkProp (hImp sp'.prop_holds)
                          ⟨.trueIntro, pTgt.trueRel⟩,
                        .trueIntro, ⟨pTgt, SemTyEquiv.refl _⟩, hTgtTy,
                        SEval.ofRaw (.liaProof ty cert hRawP hTp hVp hRawT
                          hTt hVt hImp)⟩
                  · refine Or.inr (Or.inl fun sEnv ρ hS => ?_)
                    obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
                    cases hTPSem sEnv ρ hS with
                    | space2 => simp [isPropVal] at hPIsP
                    | sort hVP hEqP =>
                      obtain ⟨pSrc, rfl, hPSrcTy, hPSrcEq⟩ :=
                        isPropVal_sound hDefValid hCtx.2.2.2.1 hPIsP hVP
                      obtain ⟨cT, hEvT⟩ := hTSEv' sEnv ρ hS
                      have hTgtTy : EvalTySem prog Δ lvl ρ tVal
                          (SemTy.prop pTgt) :=
                        .sort (eval_sound_sem hDefValid hTEv hCtx.2.2.1 hEvT)
                          (SortedCode.unpack_pack _)
                      have hImp := liaCheck_sound hDefValid
                        hCtx.2.2.2.1.toSEnvValid hLia hPSrcTy hTgtTy
                      have hPTyEq := SemTyEquiv.trans hPSrcEq (by
                        simpa using hEqP)
                      let sp' := (SemTyEquiv.symm hPTyEq).transport svP
                      obtain ⟨cP, hEvP⟩ := hPSEv sEnv ρ hS
                      have hEvP' := SEval.cast hEvP (SemTyEquiv.symm hPTyEq)
                        ((SemTyEquiv.symm hPTyEq).transport_spec svP)
                      obtain ⟨_, _, hRawP, hTp, hVp⟩ := hEvP'
                      obtain ⟨_, _, hRawT, hTt, hVt⟩ := hEvT
                      exact ⟨SemTy.prop pTgt,
                        SemVal.mkProp (hImp sp'.prop_holds)
                          ⟨.trueIntro, pTgt.trueRel⟩,
                        .trueIntro, ⟨pTgt, SemTyEquiv.refl _⟩, hTgtTy,
                        SEval.ofRaw (.liaProof ty cert hRawP hTp hVp hRawT
                          hTt hVt hImp)⟩
          | _ => cases h3
    | .intEqSubst ty motive lhs rhs eqProof body =>
      subst hTerm; unfold inferTerm at hInfer
      split at hInfer
      · cases hInfer
      · obtain ⟨mSort, hMInf, h1⟩ := except_bind_ok hInfer
        cases mSort with
        | prop =>
          obtain ⟨_, hChkL, h2⟩ := except_bind_ok h1
          obtain ⟨lhsVal, hLEv, h3⟩ := except_bind_ok h2
          obtain ⟨_, hChkR, h4⟩ := except_bind_ok h3
          obtain ⟨rhsVal, hREv, h5⟩ := except_bind_ok h4
          obtain ⟨_, hChkEq, h6⟩ := except_bind_ok h5
          obtain ⟨motiveLhs, hMLhsEv, h7⟩ := except_bind_ok h6
          obtain ⟨_, hChkBody, hResEv⟩ := except_bind_ok h7
          have hMaxM : termMaxSort motive ≤ 2 := by
            simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
          have hMaxL : termMaxSort lhs ≤ 2 := by
            simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2.1
          have hMaxR : termMaxSort rhs ≤ 2 := by
            simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2.2.1
          have hMaxEq : termMaxSort eqProof ≤ 2 := by
            simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2.2.2.1
          have hMaxB : termMaxSort body ≤ 2 := by
            simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2.2.2.2
          have hIntTy : ∀ sEnv ρ, S sEnv ρ →
              EvalTySem prog Δ lvl ρ (.intTy ty) (SemTy.int ty) :=
            fun _ _ _ => .sort (EvalValSem.ofRaw (.intTy ty))
              (SortedCode.unpack_pack _)
          have hMAll : ∀ a : SemVal (SemTy.int ty),
              ∃ M : SemProp,
                ∀ sEnv ρ cA (hRel : (SemTy.int ty).toSemType.valRel cA a),
                  S sEnv ρ →
                  ∃ cM, SEval prog Δ (⟨SemTy.int ty, a, cA, hRel⟩ :: sEnv)
                    motive (SemTy.sortTy .prop) (SortedCode.prop M).pack cM :=
            fun a => by
              have hB' := hBundle.pushFresh (mult := .many) hIntTy a
              rcases inferTerm_sem_sound hProg hDefValid hDefCov
                (hCtxSp.pushFresh hBundle.lvl_eq .intTy) hB' hRec.pushFresh
                hMaxM hMInf with
                hCap | hP | ⟨TM, svM, hTMSem, _, hMSEv⟩
              · cases hCap
              · obtain ⟨sEnv', ρ', hS'⟩ := hB'.1
                obtain ⟨_, _, _, hProp0, hTy0, _⟩ := hP sEnv' ρ' hS'
                exact False.elim (not_isPropTy_of_evalTySem_prop hTy0 hProp0)
              · obtain ⟨sEnv', ρ', hS'⟩ := hB'.1
                have hMEq : SemTyEquiv TM (SemTy.sortTy .prop) :=
                  SemTyEquiv.symm (evalTySem_inv_base.2.2.2.2
                    (hTMSem sEnv' ρ' hS'))
                let qM := hMEq.transport svM
                have hQM : SemValEquiv TM (SemTy.sortTy .prop) svM qM :=
                  hMEq.transport_spec svM
                cases hUnM : SortedCode.unpack .prop qM with
                | prop M =>
                  have hPackM : (SortedCode.prop M).pack = qM := by
                    rw [← hUnM, SortedCode.pack_unpack]
                  refine ⟨M, fun sEnv ρ cA hRel hS => ?_⟩
                  obtain ⟨cM, hEvM⟩ :=
                    hMSEv _ _ ⟨sEnv, ρ, cA, hRel, rfl, rfl, hS⟩
                  rw [hPackM]
                  exact ⟨cM, SEval.cast hEvM hMEq hQM⟩
          let M : SemVal (SemTy.int ty) → SemProp :=
            fun a => Classical.choose (hMAll a)
          have hMSpec := fun a => Classical.choose_spec (hMAll a)
          obtain ⟨svL, hSEvL⟩ :=
            checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec
            hMaxL hChkL .intTy hIntTy ⟨.s0, _, SemTyEquiv.refl _⟩
          obtain ⟨svR, hSEvR⟩ :=
            checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec
            hMaxR hChkR .intTy hIntTy ⟨.s0, _, SemTyEquiv.refl _⟩
          let lv := svL.unInt; let rv := svR.unInt
          have hLvEq : svL = SemVal.mkInt lv := by
            rcases svL with ⟨⟨⟨w⟩⟩⟩; rfl
          have hRvEq : svR = SemVal.mkInt rv := by
            rcases svR with ⟨⟨⟨w⟩⟩⟩; rfl
          rw [hLvEq] at hSEvL; rw [hRvEq] at hSEvR
          have hLValSp : ValSpaceLe 1 lvl lhsVal :=
            eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hMaxL) hLEv
          have hRValSp : ValSpaceLe 1 lvl rhsVal :=
            eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hMaxR) hREv
          have hEqTy : ∀ sEnv ρ, S sEnv ρ →
              EvalTySem prog Δ lvl ρ
                (.isTrue (evalPrimBin .eq ty lhsVal rhsVal))
                (SemTy.prop (SemProp.isTrue (lv == rv))) := by
            intro sEnv ρ hS
            obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
            obtain ⟨cL, hEvL⟩ := hSEvL sEnv ρ hS
            obtain ⟨cR, hEvR⟩ := hSEvR sEnv ρ hS
            have hCL : cL = .intLit ⟨ty, lv⟩ := hEvL.toRel; subst hCL
            have hCR : cR = .intLit ⟨ty, rv⟩ := hEvR.toRel; subst hCR
            have hLVal := eval_sound_sem hDefValid hLEv hCtx.2.2.1 hEvL
            have hRVal := eval_sound_sem hDefValid hREv hCtx.2.2.1 hEvR
            obtain ⟨_, _, hRawEq, hTEq, hVEq⟩ :=
              evalValSem_evalPrimBin_eq hLVal hRVal
            exact .sort (EvalValSem.ofRaw (.isTrue hRawEq hTEq hVEq))
              (SortedCode.unpack_pack _)
          obtain ⟨svEq, hSEvEq⟩ :=
            checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec
            hMaxEq hChkEq (.isTrue (hLValSp.evalPrimBin hRValSp)) hEqTy
            ⟨.prop, _, SemTyEquiv.refl _⟩
          have hMLhsSp : ValSpaceLe 1 lvl motiveLhs :=
            eval_valSpaceLe hProg (.cons hLValSp hCtxSp.1)
              (termSpaceLe_of_maxSort hMaxM) hMLhsEv
          have hMLhsSem : ∀ sEnv ρ, S sEnv ρ →
              EvalTySem prog Δ lvl ρ motiveLhs
                (SemTy.prop (M (SemVal.mkInt lv))) := by
            intro sEnv ρ hS
            obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
            obtain ⟨cL, hEvL⟩ := hSEvL sEnv ρ hS
            have hCL : cL = .intLit ⟨ty, lv⟩ := hEvL.toRel; subst hCL
            have hLV := eval_sound_sem hDefValid hLEv hCtx.2.2.1 hEvL
            obtain ⟨cM, hEvM⟩ := hMSpec (SemVal.mkInt lv) sEnv ρ
              (.intLit ⟨ty, lv⟩) rfl hS
            have hEv := eval_sound_sem hDefValid hMLhsEv
              (EvalValListSem.consSem hLV hLV.toEvalVal.2 hCtx.2.2.1) hEvM
            exact .sort hEv (SortedCode.unpack_pack _)
          obtain ⟨svB, hSEvB⟩ :=
            checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec
            hMaxB hChkBody hMLhsSp hMLhsSem ⟨.prop, _, SemTyEquiv.refl _⟩
          refine Or.inr (Or.inl fun sEnv ρ hS => ?_)
          obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
          obtain ⟨cL, hEvL⟩ := hSEvL sEnv ρ hS
          obtain ⟨cR, hEvR⟩ := hSEvR sEnv ρ hS
          obtain ⟨cEq, hEvEq⟩ := hSEvEq sEnv ρ hS
          obtain ⟨cB, hEvB⟩ := hSEvB sEnv ρ hS
          have hCL : cL = .intLit ⟨ty, lv⟩ := hEvL.toRel; subst hCL
          have hCR : cR = .intLit ⟨ty, rv⟩ := hEvR.toRel; subst hCR
          have hRV := eval_sound_sem hDefValid hREv hCtx.2.2.1 hEvR
          obtain ⟨cM, hEvM⟩ := hMSpec (SemVal.mkInt rv) sEnv ρ
            (.intLit ⟨ty, rv⟩) rfl hS
          have hResTy : EvalTySem prog Δ lvl ρ tyVal
              (SemTy.prop (M (SemVal.mkInt rv))) :=
            .sort (eval_sound_sem hDefValid hResEv
              (EvalValListSem.consSem hRV hRV.toEvalVal.2 hCtx.2.2.1) hEvM)
              (SortedCode.unpack_pack _)
          exact ⟨SemTy.prop (M (SemVal.mkInt rv)),
            SemVal.mkProp ((beq_iff_eq.mp svEq.prop_holds) ▸ svB.prop_holds)
              ⟨.trueIntro, (M (SemVal.mkInt rv)).trueRel⟩,
            .trueIntro, ⟨M (SemVal.mkInt rv), SemTyEquiv.refl _⟩, hResTy,
            seval_intEqSubst_mk ty (fun a cA hRel => hMSpec a sEnv ρ cA hRel hS)
              hEvL hEvR hEvEq hEvB⟩
        | _ => cases h1
    | .liftTy delta tyTerm =>
      subst hTerm; unfold inferTerm at hInfer
      split at hInfer
      · cases hInfer
      · obtain ⟨tySort, hTyInf, h1⟩ := except_bind_ok hInfer
        have hMaxTy : termMaxSort tyTerm ≤ 2 := by
          simp [termMaxSort] at hMax; omega
        obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
        cases tySort with
        | space n =>
          simp only [Except.ok.injEq] at h1; subst h1
          have hnLe : n ≤ termMaxSort tyTerm :=
            (inferTerm_space_bound hProg (hRec.spaceLe hProg) hCtxSp hMaxTy
              hTyInf).1 n rfl
          have hSumLe : n + delta ≤ 2 := by simp [termMaxSort] at hMax; omega
          rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec
            hMaxTy hTyInf with
            hCap | hP | ⟨TTy, svTy, hTySem, _, hTySEv⟩
          · cases hCap
          · obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv0 ρ0 hS0
            exact False.elim (not_isPropTy_of_evalTySem_space hTy0 hProp0)
          · obtain ⟨sA, hANe, hANat, hSortEq⟩ :=
              sortOfSpace_spec (hTySem sEnv0 ρ0 hS0)
            subst hANat
            obtain ⟨sO, hONe, hONat, hLift, _⟩ :=
              liftSort_of_le (prog := prog) (Δ := Δ) (lvl := lvl) (ρ :=
                ρ0) hANe hSumLe
            let qA := hSortEq.transport svTy
            have hQA : SemValEquiv TTy (SemTy.sortTy sA) svTy qA :=
              hSortEq.transport_spec svTy
            let A := SortedCode.unpack sA qA
            have hNotSp2 : ((.space (sA.toNat + delta) : Val) = .space 2) ∨
                ∃ (s : TySort) (code : SortedCode prog s),
                  SemTyEquiv (SemTy.sortTy sO) (SemTy.ofSorted code) := by
              cases sO with
              | prop => exact False.elim (hONe rfl)
              | s0 => exact Or.inr ⟨.s1, _, SemTyEquiv.refl _⟩
              | s1 => exact Or.inr ⟨.s2, _, SemTyEquiv.refl _⟩
              | s2 => exact Or.inl (by rw [← hONat]; rfl)
            refine Or.inr (Or.inr ⟨SemTy.sortTy sO,
              (SortedCode.mkLift delta A hLift).pack,
              fun _ _ _ => by rw [← hONat]; exact evalTySem_space_of_sort hONe,
              hNotSp2,
              fun sEnv ρ hS => ?_⟩)
            obtain ⟨cTy, hEvTy⟩ := hTySEv sEnv ρ hS
            have hEvTy' : SEval prog Δ sEnv tyTerm (SemTy.sortTy sA) A.pack
              cTy := by
              rw [SortedCode.pack_unpack]; exact SEval.cast hEvTy hSortEq hQA
            obtain ⟨_, _, hRawT, hTt, hVt⟩ := hEvTy'
            exact ⟨.liftTy delta cTy, SEval.ofRaw (.liftTy (hLift :=
              hLift) hRawT hTt hVt)⟩
        | _ => cases h1
    | .app fn arg =>
      subst hTerm; unfold inferTerm at hInfer
      obtain ⟨fnTy, hFnInf, h1⟩ := except_bind_ok hInfer
      have hMaxFn : termMaxSort fn ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
      have hMaxArg : termMaxSort arg ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2
      cases fnTy with
      | pi kind mult domVal codCl =>
        rcases codCl with ⟨clEnv, codBody⟩
        dsimp only at h1; split at h1
        · cases h1
        · obtain ⟨_, hChkArg, h2⟩ := except_bind_ok h1
          obtain ⟨argVal, hArgEv, hResApp⟩ := except_bind_ok h2
          have hArgAllow : (if mult == .zero then false else false) = false :=
            by cases mult <;> rfl
          rw [hArgAllow] at hChkArg
          have hFnSp : ValSpaceLe 1 lvl (.pi kind mult domVal ⟨clEnv,
            codBody⟩) := by
            rcases (inferTerm_space_bound hProg (hRec.spaceLe hProg) hCtxSp
              hMaxFn hFnInf).2 with hV
              | ⟨_, hAbs, _⟩
            · exact hV
            · cases hAbs
          cases hFnSp with | pi hDomSp _ _ =>
          have hAppProp :
              (∀ sEnv ρ, S sEnv ρ →
                ∃ (TFn : SemTy prog) (svFn : SemVal TFn) (cFn : CVal),
                  IsPropTy TFn ∧
                  EvalTySem prog Δ lvl ρ (.pi kind mult domVal ⟨clEnv,
                    codBody⟩) TFn ∧
                  SEval prog Δ sEnv fn TFn svFn cFn) →
              ∀ sEnv ρ, S sEnv ρ →
                ∃ (T : SemTy prog) (sv : SemVal T) (c : CVal),
                  IsPropTy T ∧ EvalTySem prog Δ lvl ρ tyVal T ∧
                    SEval prog Δ sEnv (.app fn arg) T sv c := by
            intro hFnP sEnv ρ hS
            obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
            obtain ⟨TFn, svFn, cFn, hPropFn, hFnTySem, hFnSEv⟩ := hFnP sEnv ρ hS
            obtain ⟨_, sA, sB, A, B, sEnvCl, _, _, hDom, hClE, hClC, hPiEq⟩ :=
              evalTySem_inv_pi hFnTySem
            have hBSingle := CtxBundle.singleton hCtx
            obtain ⟨a, hArgSEv⟩ :=
              checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBSingle
              (hRec.singleton hS) hMaxArg hChkArg hDomSp
              (fun _ _ ⟨h1', h2'⟩ => by
                subst h1'; subst h2'
                exact .sort hDom (SortedCode.unpack_pack A))
              ⟨sA, A, SemTyEquiv.refl _⟩
            obtain ⟨cA, hEvArg⟩ := hArgSEv sEnv ρ ⟨rfl, rfl⟩
            have hPiSym := SemTyEquiv.symm hPiEq
            let f := hPiSym.transport svFn
            have hF : SemValEquiv TFn (SemTy.ofSorted (SortedCode.mkPi A B))
              svFn f :=
              hPiSym.transport_spec svFn
            have hFnSEv' := SEval.cast hFnSEv hPiSym hF
            rcases (SortedCode.mkPi_valRel cFn f).mp hFnSEv'.toRel with
              ⟨hAll, rfl⟩ | ⟨cl, rfl, hCl⟩
            · have hPropOut : ∀ x, IsPropTy (SemTy.ofSorted (B x)) := fun x =>
                sortedCode_isProp (B x) (hAll x)
              have hArgValEv :=
                eval_sound_sem hDefValid hArgEv hCtx.2.2.1 hEvArg
              have hResTyEv :=
                applyClosure_sound_sem hDefValid hEvArg.toRel hResApp
                hClE hArgValEv (hClC a cA hEvArg.toRel)
              obtain ⟨_, _, hRawFn, hTf, hVf⟩ := hFnSEv'
              obtain ⟨_, _, hRawArg, hTa, hVa⟩ := hEvArg
              exact ⟨SemTy.ofSorted (B a), SortedCode.mkPi_app f a, .trueIntro,
                hPropOut a,
                .sort hResTyEv (SortedCode.unpack_pack (B a)),
                SEval.ofRaw (.appTrueIntro hRawFn (BaseValEquiv.ofEquiv hTf hVf)
                  hRawArg hTa hVa hPropOut)⟩
            · obtain ⟨cRes, hCEvRes, _⟩ := hCl a cA hEvArg.toRel
              have hArgValEv :=
                eval_sound_sem hDefValid hArgEv hCtx.2.2.1 hEvArg
              have hResTyEv :=
                applyClosure_sound_sem hDefValid hEvArg.toRel hResApp
                hClE hArgValEv (hClC a cA hEvArg.toRel)
              obtain ⟨_, _, hRawFn, hTf, hVf⟩ := hFnSEv'
              obtain ⟨_, _, hRawArg, hTa, hVa⟩ := hEvArg
              have hPropPi : IsPropTy (SemTy.ofSorted (SortedCode.mkPi A B)) :=
                hPropFn.of_equiv hPiSym
              have hPropOut : IsPropTy (SemTy.ofSorted (B a)) :=
                Classical.byContradiction fun hNot =>
                  not_isPropTy_pi A B a hNot hPropPi
              exact ⟨SemTy.ofSorted (B a), SortedCode.mkPi_app f a, cRes,
                hPropOut,
                .sort hResTyEv (SortedCode.unpack_pack (B a)),
                SEval.ofRaw (.app hRawFn (BaseValEquiv.ofEquiv hTf hVf)
                  hRawArg hTa hVa hCEvRes)⟩
          rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
            hRec hMaxFn hFnInf with
            hCap | hFnP | ⟨TFn, svFn, hFnTySem, _, hFnSEv⟩
          · cases hCap
          · exact Or.inr (Or.inl (hAppProp hFnP))
          · by_cases hPropFn : IsPropTy TFn
            · exact Or.inr (Or.inl (hAppProp (fun sEnv ρ hS => by
                obtain ⟨cFn, hEvFn⟩ := hFnSEv sEnv ρ hS
                exact ⟨TFn, svFn, cFn, hPropFn, hFnTySem sEnv ρ hS, hEvFn⟩)))
            · obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
              obtain ⟨_, sA0, sB0, A0, B0, _, _, _, _, _, _, hPiEq0⟩ :=
                evalTySem_inv_pi (hFnTySem sEnv0 ρ0 hS0)
              have hNotPropPi0 : ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkPi A0
                B0)) :=
                fun hP => hPropFn (hP.of_equiv hPiEq0)
              have hDomAll : ∀ sEnv ρ, S sEnv ρ →
                EvalTySem prog Δ lvl ρ domVal (SemTy.ofSorted A0) := by
                intro sEnv ρ hS
                obtain ⟨_, _, _, A, B, _, _, _, hDom, _, _, hPiEq⟩ :=
                  evalTySem_inv_pi (hFnTySem sEnv ρ hS)
                obtain ⟨hDomEq, _⟩ := SortedCode.mkPi_equiv_inv hNotPropPi0
                  (SemTyEquiv.trans hPiEq0 (SemTyEquiv.symm hPiEq))
                exact .sort hDom (SemTyEquiv.trans (SortedCode.unpack_pack A)
                  (SemTyEquiv.symm hDomEq))
              obtain ⟨a0, hArgSEv⟩ :=
                checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
                hRec hMaxArg hChkArg hDomSp hDomAll ⟨sA0, A0, SemTyEquiv.refl _⟩
              have hPiSym0 := SemTyEquiv.symm hPiEq0
              let f0 := hPiSym0.transport svFn
              have hF0 : SemValEquiv TFn (SemTy.ofSorted (SortedCode.mkPi A0
                B0)) svFn f0 :=
                hPiSym0.transport_spec svFn
              refine Or.inr (Or.inr ⟨SemTy.ofSorted (B0 a0),
                SortedCode.mkPi_app f0 a0, ?_,
                Or.inr ⟨sB0, B0 a0, SemTyEquiv.refl _⟩, ?_⟩)
              · intro sEnv ρ hS
                obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
                obtain ⟨_, _, _, A, B, sEnvCl, _, _, _, hClE, hClC, hPiEq⟩ :=
                  evalTySem_inv_pi (hFnTySem sEnv ρ hS)
                obtain ⟨hDomEq, hCodEq⟩ := SortedCode.mkPi_equiv_inv hNotPropPi0
                  (SemTyEquiv.trans hPiEq0 (SemTyEquiv.symm hPiEq))
                let a := hDomEq.transport a0
                have hAV : SemValEquiv (SemTy.ofSorted A0) (SemTy.ofSorted A) a0
                  a :=
                  hDomEq.transport_spec a0
                obtain ⟨cA, hEvArg⟩ := hArgSEv sEnv ρ hS
                have hEvArg' := SEval.cast hEvArg hDomEq hAV
                have hArgValEv :=
                  eval_sound_sem hDefValid hArgEv hCtx.2.2.1 hEvArg'
                have hResTyEv :=
                  applyClosure_sound_sem hDefValid hEvArg'.toRel hResApp
                  hClE hArgValEv (hClC a cA hEvArg'.toRel)
                exact .sort hResTyEv (SemTyEquiv.trans (SortedCode.unpack_pack
                  (B a))
                  (SemTyEquiv.symm (hCodEq a0 a hAV)))
              · intro sEnv ρ hS
                obtain ⟨cFn, hEvFn⟩ := hFnSEv sEnv ρ hS
                obtain ⟨cA, hEvArg⟩ := hArgSEv sEnv ρ hS
                have hFnSEv' := SEval.cast hEvFn hPiSym0 hF0
                rcases (SortedCode.mkPi_valRel cFn f0).mp hFnSEv'.toRel with
                  ⟨hAll, rfl⟩ | ⟨cl, rfl, hCl⟩
                · obtain ⟨pv, hAsProp, _⟩ := SortedCode.mkPi_asProp A0 B0
                    (fun x => (IsPropTy.code_iff (B0 x).toCode).mp
                      (sortedCode_isProp (B0 x) (hAll x)))
                  exact False.elim (hNotPropPi0
                    ((IsPropTy.code_iff _).mpr (by rw [hAsProp]; rfl)))
                · obtain ⟨cRes, hCEvRes, _⟩ := hCl a0 cA hEvArg.toRel
                  obtain ⟨_, _, hRawFn, hTf, hVf⟩ := hFnSEv'
                  obtain ⟨_, _, hRawArg, hTa, hVa⟩ := hEvArg
                  exact ⟨cRes,
                    SEval.ofRaw (.app hRawFn (BaseValEquiv.ofEquiv hTf hVf)
                      hRawArg hTa hVa hCEvRes)⟩
      | _ => cases h1
    | .lower vTerm =>
      subst hTerm; unfold inferTerm at hInfer
      obtain ⟨vTy, hVInf, h1⟩ := except_bind_ok hInfer
      have hMaxV : termMaxSort vTerm ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax
      obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
      cases vTy with
      | liftTy delta innerTy =>
        simp only [Except.ok.injEq] at h1; subst h1
        rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec
          hMaxV hVInf with
          hCap | hP | ⟨TV, svV, hVTySem, _, hVSEv⟩
        · cases hCap
        · obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv0 ρ0 hS0
          exact False.elim (not_isPropTy_of_evalTySem_liftTy hTy0 hProp0)
        · obtain ⟨sA0, sO0, A0, hL0, _, _, hLiftEq0⟩ :=
            evalTySem_inv_liftTy (hVTySem sEnv0 ρ0 hS0)
          have hLiftSym0 := SemTyEquiv.symm hLiftEq0
          let x0 := hLiftSym0.transport svV
          have hX0 : SemValEquiv TV (SemTy.ofSorted (SortedCode.mkLift delta A0
            hL0)) svV x0 :=
            hLiftSym0.transport_spec svV
          refine Or.inr (Or.inr ⟨SemTy.ofSorted A0, SortedCode.mkLift_down x0,
            ?_,
            Or.inr ⟨sA0, A0, SemTyEquiv.refl _⟩, ?_⟩)
          · intro sEnv ρ hS
            obtain ⟨_, _, A, _, _, hIn, hLiftEq⟩ :=
              evalTySem_inv_liftTy (hVTySem sEnv ρ hS)
            have hInEq := SortedCode.mkLift_equiv_inv
              (SemTyEquiv.trans hLiftEq0 (SemTyEquiv.symm hLiftEq))
            exact .sort hIn (SemTyEquiv.trans (SortedCode.unpack_pack A)
              (SemTyEquiv.symm hInEq))
          · intro sEnv ρ hS
            obtain ⟨cV, hEvV⟩ := hVSEv sEnv ρ hS
            have hEvV' := SEval.cast hEvV hLiftSym0 hX0
            obtain ⟨cIn, hCEq, _⟩ :=
              (SortedCode.mkLift_valRel cV x0).mp hEvV'.toRel
            subst hCEq
            obtain ⟨_, _, hRawV, hTv, hVv⟩ := hEvV'
            exact ⟨cIn, SEval.ofRaw (.lower hRawV
              (BaseValEquiv.ofEquiv hTv hVv))⟩
      | _ => cases h1
    | .unitRec motive scrut body =>
      subst hTerm; unfold inferTerm at hInfer
      obtain ⟨mSort, hMInf, h1⟩ := except_bind_ok hInfer
      have hMaxM : termMaxSort motive ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
      have hMaxS : termMaxSort scrut ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2.1
      have hMaxB : termMaxSort body ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2.2
      cases mSort with
      | space n =>
        dsimp only at h1; split at h1
        · cases h1
        · obtain ⟨_, hChkS, h2⟩ := except_bind_ok h1
          obtain ⟨bodyTy, hBodyTyEv, h3⟩ := except_bind_ok h2
          obtain ⟨_, hChkB, h4⟩ := except_bind_ok h3
          obtain ⟨scrutVal, hScrutEv, hResEv⟩ := except_bind_ok h4
          have hnLe : n ≤ 2 :=
            Nat.le_trans ((inferTerm_space_bound hProg (hRec.spaceLe hProg)
              (hCtxSp.pushFresh hBundle.lvl_eq .unitTy) hMaxM hMInf).1 n rfl)
              hMaxM
          obtain ⟨sM, hMNe, hMNat⟩ := sortOfNatLe2 hnLe
          have hUnitTy : ∀ sEnv ρ, S sEnv ρ →
            EvalTySem prog Δ lvl ρ .unitTy SemTy.unit :=
            fun _ _ _ => .sort (EvalValSem.ofRaw .unitTy)
              (SortedCode.unpack_pack _)
          have hMAll : ∀ u : SemVal (SemTy.unit (prog := prog)),
              ∃ M : SortedCode prog sM,
                ∀ sEnv ρ cU (hRel : SemTy.unit.toSemType.valRel cU u),
                  S sEnv ρ →
                  ∃ cM, SEval prog Δ (⟨SemTy.unit, u, cU, hRel⟩ :: sEnv)
                    motive (SemTy.sortTy sM) M.pack cM := by
            intro u
            have hB' := hBundle.pushFresh (mult := .many) hUnitTy u
            rcases inferTerm_sem_sound hProg hDefValid hDefCov (hCtxSp.pushFresh
              hBundle.lvl_eq .unitTy) hB' hRec.pushFresh hMaxM hMInf with
              hCap | hP | ⟨TM, svM, hTMSem, _, hMSEv⟩
            · cases hCap
            · obtain ⟨sEnv', ρ', hS'⟩ := hB'.1
              obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv' ρ' hS'
              exact False.elim (not_isPropTy_of_evalTySem_space hTy0 hProp0)
            · obtain ⟨sEnv', ρ', hS'⟩ := hB'.1
              have hMSeEq := sortTy_eq_of_space hMNe hMNat (hTMSem sEnv' ρ' hS')
              let qM := hMSeEq.transport svM
              have hQM : SemValEquiv TM (SemTy.sortTy sM) svM qM :=
                hMSeEq.transport_spec svM
              refine ⟨SortedCode.unpack sM qM, fun sEnv ρ cU hRel hS => ?_⟩
              obtain ⟨cM, hEvM⟩ := hMSEv _ _ ⟨sEnv, ρ, cU, hRel, rfl, rfl, hS⟩
              rw [SortedCode.pack_unpack]
              exact ⟨cM, SEval.cast hEvM hMSeEq hQM⟩
          let M : SemVal (SemTy.unit (prog := prog)) → SortedCode prog sM :=
            fun u => Classical.choose (hMAll u)
          have hMSpec := fun u => Classical.choose_spec (hMAll u)
          obtain ⟨svS, hSEvS⟩ :=
            checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec
            hMaxS hChkS
            .unitTy hUnitTy ⟨.s0, _, SemTyEquiv.refl _⟩
          have hSvSEq : svS = SemVal.mkUnit := by rcases svS with ⟨⟨⟨⟨⟩⟩⟩⟩; rfl
          rw [hSvSEq] at hSEvS
          have hBodyTySp : ValSpaceLe 1 lvl bodyTy :=
            eval_valSpaceLe hProg (.cons .unitLit hCtxSp.1)
              (termSpaceLe_of_maxSort hMaxM) hBodyTyEv
          have hBodyTySem : ∀ sEnv ρ, S sEnv ρ →
              EvalTySem prog Δ lvl ρ bodyTy (SemTy.ofSorted (M
                SemVal.mkUnit)) := by
            intro sEnv ρ hS
            obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
            obtain ⟨cM, hEvM⟩ := hMSpec SemVal.mkUnit sEnv ρ .unit rfl hS
            have hEv := eval_sound_sem hDefValid hBodyTyEv
              (EvalValListSem.consSem (EvalValSem.ofRaw .unitLit)
                (EvalValSem.ofRaw (prog := prog) (Δ := Δ) (lvl := lvl)
                  (ρ := ρ) .unitLit).toEvalVal.2
                hCtx.2.2.1) hEvM
            exact .sort hEv (SortedCode.unpack_pack _)
          obtain ⟨svB, hSEvB⟩ :=
            checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec
            hMaxB hChkB
            hBodyTySp hBodyTySem ⟨sM, M SemVal.mkUnit, SemTyEquiv.refl _⟩
          refine Or.inr (Or.inr ⟨SemTy.ofSorted (M SemVal.mkUnit), svB, ?_,
            Or.inr ⟨sM, M SemVal.mkUnit, SemTyEquiv.refl _⟩, ?_⟩)
          · intro sEnv ρ hS
            obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
            obtain ⟨cS, hEvS⟩ := hSEvS sEnv ρ hS
            have hCS : cS = .unit := hEvS.toRel; subst hCS
            have hSV := eval_sound_sem hDefValid hScrutEv hCtx.2.2.1 hEvS
            obtain ⟨cM, hEvM⟩ := hMSpec SemVal.mkUnit sEnv ρ .unit rfl hS
            have hRes := eval_sound_sem hDefValid hResEv
              (EvalValListSem.consSem hSV hSV.toEvalVal.2 hCtx.2.2.1) hEvM
            exact .sort hRes (SortedCode.unpack_pack _)
          · intro sEnv ρ hS
            obtain ⟨cS, hEvS⟩ := hSEvS sEnv ρ hS
            obtain ⟨cB, hEvB⟩ := hSEvB sEnv ρ hS
            exact ⟨cB, seval_unitRec_mk (fun u cU hRel =>
              hMSpec u sEnv ρ cU hRel hS) hEvS hEvB⟩
      | _ => cases h1
    | .boolRec motive scrut tBr eBr =>
      subst hTerm; unfold inferTerm at hInfer
      obtain ⟨mSort, hMInf, h1⟩ := except_bind_ok hInfer
      have hMaxM : termMaxSort motive ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
      have hMaxS : termMaxSort scrut ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2.1
      have hMaxT : termMaxSort tBr ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2.2.1
      have hMaxE : termMaxSort eBr ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2.2.2
      dsimp only at h1; split at h1
      · cases h1
      · rename_i hValidM
        obtain ⟨_, hChkS, h2⟩ := except_bind_ok h1
        obtain ⟨scrutVal, hScrutEv, h3⟩ := except_bind_ok h2
        obtain ⟨thenTy, hThenTyEv, h4⟩ := except_bind_ok h3
        obtain ⟨_, hChkT, h5⟩ := except_bind_ok h4
        obtain ⟨elseTy, hElseTyEv, h6⟩ := except_bind_ok h5
        obtain ⟨_, hChkE, hResEv⟩ := except_bind_ok h6
        have hBoolTy : ∀ sEnv ρ, S sEnv ρ →
          EvalTySem prog Δ lvl ρ .boolTy SemTy.bool :=
          fun _ _ _ => .sort (EvalValSem.ofRaw .boolTy)
            (SortedCode.unpack_pack _)
        have hMotiveSort : ∃ (sM : TySort),
            ∀ b : SemVal (SemTy.bool (prog := prog)),
              ∃ M : SortedCode prog sM,
                ∀ sEnv ρ cB (hRel : SemTy.bool.toSemType.valRel cB b),
                  S sEnv ρ →
                  ∃ cM, SEval prog Δ (⟨SemTy.bool, b, cB, hRel⟩ :: sEnv)
                    motive (SemTy.sortTy sM) M.pack cM := by
          cases mSort with
          | space n =>
            have hnLe : n ≤ 2 :=
              Nat.le_trans ((inferTerm_space_bound hProg (hRec.spaceLe hProg)
                (hCtxSp.pushFresh hBundle.lvl_eq .boolTy) hMaxM hMInf).1 n rfl)
                hMaxM
            obtain ⟨sM, hMNe, hMNat⟩ := sortOfNatLe2 hnLe
            refine ⟨sM, fun b => ?_⟩
            have hB' := hBundle.pushFresh (mult := .many) hBoolTy b
            rcases inferTerm_sem_sound hProg hDefValid hDefCov (hCtxSp.pushFresh
              hBundle.lvl_eq .boolTy) hB' hRec.pushFresh hMaxM hMInf with
              hCap | hP | ⟨TM, svM, hTMSem, _, hMSEv⟩
            · cases hCap
            · obtain ⟨sEnv', ρ', hS'⟩ := hB'.1
              obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv' ρ' hS'
              exact False.elim (not_isPropTy_of_evalTySem_space hTy0 hProp0)
            · obtain ⟨sEnv', ρ', hS'⟩ := hB'.1
              have hMSeEq := sortTy_eq_of_space hMNe hMNat (hTMSem sEnv' ρ' hS')
              let qM := hMSeEq.transport svM
              have hQM : SemValEquiv TM (SemTy.sortTy sM) svM qM :=
                hMSeEq.transport_spec svM
              refine ⟨SortedCode.unpack sM qM, fun sEnv ρ cB hRel hS => ?_⟩
              obtain ⟨cM, hEvM⟩ := hMSEv _ _ ⟨sEnv, ρ, cB, hRel, rfl, rfl, hS⟩
              rw [SortedCode.pack_unpack]
              exact ⟨cM, SEval.cast hEvM hMSeEq hQM⟩
          | prop =>
            refine ⟨.prop, fun b => ?_⟩
            have hB' := hBundle.pushFresh (mult := .many) hBoolTy b
            rcases inferTerm_sem_sound hProg hDefValid hDefCov (hCtxSp.pushFresh
              hBundle.lvl_eq .boolTy) hB' hRec.pushFresh hMaxM hMInf with
              hCap | hP | ⟨TM, svM, hTMSem, _, hMSEv⟩
            · cases hCap
            · obtain ⟨sEnv', ρ', hS'⟩ := hB'.1
              obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv' ρ' hS'
              exact False.elim (not_isPropTy_of_evalTySem_prop hTy0 hProp0)
            · obtain ⟨sEnv', ρ', hS'⟩ := hB'.1
              have hMSeEq : SemTyEquiv TM (SemTy.sortTy .prop) :=
                SemTyEquiv.symm (evalTySem_inv_base.2.2.2.2
                  (hTMSem sEnv' ρ' hS'))
              let qM := hMSeEq.transport svM
              have hQM : SemValEquiv TM (SemTy.sortTy .prop) svM qM :=
                hMSeEq.transport_spec svM
              refine ⟨SortedCode.unpack .prop qM, fun sEnv ρ cB hRel hS => ?_⟩
              obtain ⟨cM, hEvM⟩ := hMSEv _ _ ⟨sEnv, ρ, cB, hRel, rfl, rfl, hS⟩
              rw [SortedCode.pack_unpack]
              exact ⟨cM, SEval.cast hEvM hMSeEq hQM⟩
          | _ => simp [isValidMotiveSort] at hValidM
        obtain ⟨sM, hMAll⟩ := hMotiveSort
        let M : SemVal (SemTy.bool (prog := prog)) → SortedCode prog sM :=
          fun b => Classical.choose (hMAll b)
        have hMSpec := fun b => Classical.choose_spec (hMAll b)
        obtain ⟨svS, hSEvS⟩ :=
          checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec hMaxS
          hChkS
          .boolTy hBoolTy ⟨.s0, _, SemTyEquiv.refl _⟩
        have hScrutSp : ValSpaceLe 1 lvl scrutVal :=
          eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hMaxS)
            hScrutEv
        let b := svS.unBool
        have hSvSEq : svS = SemVal.mkBool b := by
          rcases svS with ⟨⟨⟨b0⟩⟩⟩; rfl
        rw [hSvSEq] at hSEvS
        cases hB : b with
        | true =>
          rw [hB] at hSEvS
          have hPremTy : ∀ sEnv ρ, S sEnv ρ →
              EvalTySem prog Δ lvl ρ
                (boolPathPremise prog (ctx.entries.map (fun e =>
                  e.isCap)) scrut scrutVal false)
                (SemTy.prop (SemProp.isTrue true)) := by
            intro sEnv ρ hS
            obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
            obtain ⟨cS, hEvS⟩ := hSEvS sEnv ρ hS
            have hCS : cS = .bool true := hEvS.toRel; subst hCS
            exact evalValSem_boolPathPremise
              (eval_sound_sem hDefValid hScrutEv hCtx.2.2.1 hEvS) rfl
          let eP : SemEntry prog :=
            ⟨SemTy.prop (SemProp.isTrue true),
              SemVal.mkIsTrue rfl, .trueIntro, trivial⟩
          have hBT : CtxBundle prog Δ (lvl + 1)
              (ctx.pushFresh .zero
                (boolPathPremise prog (ctx.entries.map (fun e =>
                  e.isCap)) scrut scrutVal false) false)
              (⟨SemTy.prop (SemProp.isTrue true), SemVal.mkIsTrue rfl⟩ :: vs)
              (fun sEnv' ρ' => ∃ sEnv ρ, sEnv' = eP :: sEnv ∧
                ρ' = updateAssign ρ lvl eP ∧ S sEnv ρ) := by
            refine ⟨?_, ?_⟩
            · obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
              exact ⟨eP :: sEnv0, updateAssign ρ0 lvl eP, sEnv0, ρ0, rfl, rfl,
                hS0⟩
            · rintro _ _ ⟨sEnv, ρ, rfl, rfl, hS⟩
              obtain ⟨hVs, hCtx⟩ := hBundle.2 sEnv ρ hS
              exact ⟨by simp only [sEnvVals, List.map_cons]; rw [← hVs]; rfl,
                hCtx.pushFresh (hPremTy sEnv ρ hS) (SemVal.mkIsTrue
                  rfl) .trueIntro trivial⟩
          have hThenTySp : ValSpaceLe 1 lvl thenTy :=
            eval_valSpaceLe hProg (.cons .boolLit hCtxSp.1)
              (termSpaceLe_of_maxSort hMaxM) hThenTyEv
          have hThenTySem : ∀ sEnv' ρ',
              (∃ sEnv ρ, sEnv' = eP :: sEnv ∧ ρ' = updateAssign ρ lvl eP ∧
                S sEnv ρ) →
              EvalTySem prog Δ (lvl + 1) ρ' thenTy (SemTy.ofSorted (M
                (SemVal.mkBool true))) := by
            rintro _ _ ⟨sEnv, ρ, rfl, rfl, hS⟩
            obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
            obtain ⟨cM, hEvM⟩ :=
              hMSpec (SemVal.mkBool true) sEnv ρ (.bool true) rfl hS
            have hEv := eval_sound_sem hDefValid hThenTyEv
              (EvalValListSem.consSem (EvalValSem.ofRaw (.boolLit true))
                (EvalValSem.ofRaw (prog := prog) (Δ := Δ) (lvl := lvl)
                  (ρ := ρ) (.boolLit true)).toEvalVal.2
                hCtx.2.2.1) hEvM
            exact EvalTySem.extend (.sort hEv (SortedCode.unpack_pack _)) eP
          obtain ⟨svT, hSEvT⟩ := checkTerm_sem_sound hProg hDefValid hDefCov
            (hCtxSp.pushFresh hBundle.lvl_eq hScrutSp.boolPathPremise) hBT
            (hRec.extend (fun _ _ ⟨s, r, h1, h2, hS⟩ => ⟨s, r, eP, h2, hS⟩))
            hMaxT hChkT
            (hThenTySp.mono_lvl (Nat.le_succ lvl)) hThenTySem ⟨sM,
              M (SemVal.mkBool true), SemTyEquiv.refl _⟩
          refine Or.inr (Or.inr ⟨SemTy.ofSorted (M (SemVal.mkBool true)), svT,
            ?_,
            Or.inr ⟨sM, M (SemVal.mkBool true), SemTyEquiv.refl _⟩, ?_⟩)
          · intro sEnv ρ hS
            obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
            obtain ⟨cS, hEvS⟩ := hSEvS sEnv ρ hS
            have hCS : cS = .bool true := hEvS.toRel; subst hCS
            have hSV := eval_sound_sem hDefValid hScrutEv hCtx.2.2.1 hEvS
            obtain ⟨cM, hEvM⟩ :=
              hMSpec (SemVal.mkBool true) sEnv ρ (.bool true) rfl hS
            exact .sort (eval_sound_sem hDefValid hResEv
              (EvalValListSem.consSem hSV hSV.toEvalVal.2 hCtx.2.2.1) hEvM)
                (SortedCode.unpack_pack _)
          · intro sEnv ρ hS
            obtain ⟨cS, hEvS⟩ := hSEvS sEnv ρ hS
            obtain ⟨cT, hEvT⟩ :=
              hSEvT (eP :: sEnv) (updateAssign ρ lvl eP) ⟨sEnv, ρ, rfl, rfl,
              hS⟩
            exact ⟨cT, seval_boolRecTrue_mk (fun b0 cB hRel =>
              hMSpec b0 sEnv ρ cB hRel hS) hEvS hEvT⟩
        | false =>
          rw [hB] at hSEvS
          have hPremTy : ∀ sEnv ρ, S sEnv ρ →
              EvalTySem prog Δ lvl ρ
                (boolPathPremise prog (ctx.entries.map (fun e =>
                  e.isCap)) scrut scrutVal true)
                (SemTy.prop (SemProp.isTrue true)) := by
            intro sEnv ρ hS
            obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
            obtain ⟨cS, hEvS⟩ := hSEvS sEnv ρ hS
            have hCS : cS = .bool false := hEvS.toRel; subst hCS
            exact evalValSem_boolPathPremise
              (eval_sound_sem hDefValid hScrutEv hCtx.2.2.1 hEvS) rfl
          let eP : SemEntry prog :=
            ⟨SemTy.prop (SemProp.isTrue true),
              SemVal.mkIsTrue rfl, .trueIntro, trivial⟩
          have hBE : CtxBundle prog Δ (lvl + 1)
              (ctx.pushFresh .zero
                (boolPathPremise prog (ctx.entries.map (fun e =>
                  e.isCap)) scrut scrutVal true) false)
              (⟨SemTy.prop (SemProp.isTrue true), SemVal.mkIsTrue rfl⟩ :: vs)
              (fun sEnv' ρ' => ∃ sEnv ρ, sEnv' = eP :: sEnv ∧
                ρ' = updateAssign ρ lvl eP ∧ S sEnv ρ) := by
            refine ⟨?_, ?_⟩
            · obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
              exact ⟨eP :: sEnv0, updateAssign ρ0 lvl eP, sEnv0, ρ0, rfl, rfl,
                hS0⟩
            · rintro _ _ ⟨sEnv, ρ, rfl, rfl, hS⟩
              obtain ⟨hVs, hCtx⟩ := hBundle.2 sEnv ρ hS
              exact ⟨by simp only [sEnvVals, List.map_cons]; rw [← hVs]; rfl,
                hCtx.pushFresh (hPremTy sEnv ρ hS) (SemVal.mkIsTrue
                  rfl) .trueIntro trivial⟩
          have hElseTySp : ValSpaceLe 1 lvl elseTy :=
            eval_valSpaceLe hProg (.cons .boolLit hCtxSp.1)
              (termSpaceLe_of_maxSort hMaxM) hElseTyEv
          have hElseTySem : ∀ sEnv' ρ',
              (∃ sEnv ρ, sEnv' = eP :: sEnv ∧ ρ' = updateAssign ρ lvl eP ∧
                S sEnv ρ) →
              EvalTySem prog Δ (lvl + 1) ρ' elseTy (SemTy.ofSorted (M
                (SemVal.mkBool false))) := by
            rintro _ _ ⟨sEnv, ρ, rfl, rfl, hS⟩
            obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
            obtain ⟨cM, hEvM⟩ :=
              hMSpec (SemVal.mkBool false) sEnv ρ (.bool false) rfl hS
            have hEv := eval_sound_sem hDefValid hElseTyEv
              (EvalValListSem.consSem (EvalValSem.ofRaw (.boolLit false))
                (EvalValSem.ofRaw (prog := prog) (Δ := Δ) (lvl := lvl)
                  (ρ := ρ) (.boolLit false)).toEvalVal.2
                hCtx.2.2.1) hEvM
            exact EvalTySem.extend (.sort hEv (SortedCode.unpack_pack _)) eP
          obtain ⟨svE, hSEvE⟩ := checkTerm_sem_sound hProg hDefValid hDefCov
            (hCtxSp.pushFresh hBundle.lvl_eq hScrutSp.boolPathPremise) hBE
            (hRec.extend (fun _ _ ⟨s, r, h1, h2, hS⟩ => ⟨s, r, eP, h2, hS⟩))
            hMaxE hChkE
            (hElseTySp.mono_lvl (Nat.le_succ lvl)) hElseTySem ⟨sM,
              M (SemVal.mkBool false), SemTyEquiv.refl _⟩
          refine Or.inr (Or.inr ⟨SemTy.ofSorted (M (SemVal.mkBool false)),
            svE, ?_,
            Or.inr ⟨sM, M (SemVal.mkBool false), SemTyEquiv.refl _⟩, ?_⟩)
          · intro sEnv ρ hS
            obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
            obtain ⟨cS, hEvS⟩ := hSEvS sEnv ρ hS
            have hCS : cS = .bool false := hEvS.toRel; subst hCS
            have hSV := eval_sound_sem hDefValid hScrutEv hCtx.2.2.1 hEvS
            obtain ⟨cM, hEvM⟩ :=
              hMSpec (SemVal.mkBool false) sEnv ρ (.bool false) rfl hS
            exact .sort (eval_sound_sem hDefValid hResEv
              (EvalValListSem.consSem hSV hSV.toEvalVal.2 hCtx.2.2.1) hEvM)
                (SortedCode.unpack_pack _)
          · intro sEnv ρ hS
            obtain ⟨cS, hEvS⟩ := hSEvS sEnv ρ hS
            obtain ⟨cE, hEvE⟩ :=
              hSEvE (eP :: sEnv) (updateAssign ρ lvl eP) ⟨sEnv, ρ, rfl, rfl,
              hS⟩
            exact ⟨cE, seval_boolRecFalse_mk (fun b0 cB hRel =>
              hMSpec b0 sEnv ρ cB hRel hS) hEvS hEvE⟩
    | .neverRec motive scrut =>
      subst hTerm; unfold inferTerm at hInfer
      obtain ⟨mSort, _, h1⟩ := except_bind_ok hInfer
      have hMaxS : termMaxSort scrut ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2
      split at h1
      · cases h1
      · obtain ⟨_, hChkS, _⟩ := except_bind_ok h1
        obtain ⟨svS, _⟩ :=
          checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec hMaxS
          hChkS
          .neverTy (T := SemTy.never)
          (fun _ _ _ => .sort (EvalValSem.ofRaw .neverTy)
            (SortedCode.unpack_pack _))
          ⟨.s0, _, SemTyEquiv.refl _⟩
        exact SemVal.elimNever svS
    | .letIn mult ty val body =>
      subst hTerm; unfold inferTerm at hInfer
      obtain ⟨ctx', hHdr, hBodyInf⟩ := except_bind_ok hInfer
      have hMaxTy : termMaxSort ty ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
      have hMaxVal : termMaxSort val ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2.1
      have hMaxBody : termMaxSort body ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2.2
      obtain ⟨sA, A, svV, hCtxSpSame, hValSEv, hB'⟩ :=
        checkLetHeader_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec
          hMaxTy hMaxVal hHdr
      have hTySpOr :=
        (inferTerm_space_bound hProg (hRec.spaceLe hProg) hCtxSpSame hMaxBody
          hBodyInf).2
      have hDropEvalTy : ∀ {T : SemTy prog} {ρ : Nat →
        SemEntry prog} {e : SemEntry prog},
          EvalTySem prog Δ (lvl + 1) (updateAssign ρ lvl e) tyVal T →
          EvalTySem prog Δ lvl ρ tyVal T := by
        intro T ρ e hEv
        rcases hTySpOr with h1 | ⟨n, rfl, _⟩
        · exact hEv.strengthen h1
        · exact hEv.strengthen (.space (Nat.le_refl n))
      have hRecB' : SelfRecValid prog Δ (lvl + 1)
          (fun sEnv' ρ' => ∃ sEnv ρ cV,
            ∃ (hRel : (SemTy.ofSorted A).toSemType.valRel cV svV),
              sEnv' = ⟨SemTy.ofSorted A, svV, cV, hRel⟩ :: sEnv ∧
              ρ' = updateAssign ρ lvl ⟨SemTy.ofSorted A, svV, cV, hRel⟩ ∧
              S sEnv ρ ∧ SEval prog Δ sEnv val (SemTy.ofSorted A) svV cV)
          selfRec :=
        hRec.extend (by
          rintro _ _ ⟨sEnv, ρ, cV, hRel, rfl, rfl, hS, _⟩
          exact ⟨sEnv, ρ, _, rfl, hS⟩)
      rcases inferTerm_sem_sound hProg hDefValid hDefCov (hCtxSpSame.mono_lvl
        (Nat.le_succ lvl)) hB' hRecB' hMaxBody hBodyInf with
        hCap | hP | ⟨TB, svB, hTBSem, hBNotSp2, hBSEv⟩
      · exact Or.inl hCap
      · refine Or.inr (Or.inl fun sEnv ρ hS => ?_)
        obtain ⟨cV, hEvV⟩ := hValSEv sEnv ρ hS
        have hRelV := hEvV.toRel
        obtain ⟨TB, svB, cB, hPropB, hBTy, hEvB⟩ :=
          hP _ _ ⟨sEnv, ρ, cV, hRelV, rfl, rfl, hS, hEvV⟩
        obtain ⟨_, _, hRawV, hTv, hVv⟩ := hEvV
        obtain ⟨Tb0, sb0, hRawB, hTb0, hVb0⟩ := hEvB
        exact ⟨TB, svB, cB, hPropB, hDropEvalTy hBTy,
          ⟨Tb0, sb0, .letIn hRawV hTv hVv hRelV hRawB, hTb0, hVb0⟩⟩
      · refine Or.inr (Or.inr ⟨TB, svB,
          fun sEnv ρ hS => by
            obtain ⟨cV, hEvV⟩ := hValSEv sEnv ρ hS
            exact hDropEvalTy (hTBSem _ _ ⟨sEnv, ρ, cV, hEvV.toRel, rfl, rfl,
              hS, hEvV⟩),
          hBNotSp2,
          fun sEnv ρ hS => ?_⟩)
        obtain ⟨cV, hEvV⟩ := hValSEv sEnv ρ hS
        have hRelV := hEvV.toRel
        obtain ⟨cB, Tb0, sb0, hRawB, hTb0, hVb0⟩ :=
          hBSEv _ _ ⟨sEnv, ρ, cV, hRelV, rfl, rfl, hS, hEvV⟩
        obtain ⟨_, _, hRawV, hTv, hVv⟩ := hEvV
        exact ⟨cB, ⟨Tb0, sb0, .letIn hRawV hTv hVv hRelV hRawB, hTb0, hVb0⟩⟩
    | .recCall defId args decProof =>
      subst hTerm; unfold inferTerm at hInfer
      cases hSR : selfRec with
      | none => rw [hSR] at hInfer; cases hInfer
      | some info =>
        rw [hSR] at hInfer hRec
        dsimp only at hInfer
        split at hInfer
        · cases hInfer
        · rename_i hDefNe
          have hDefEq : defId = info.defId := by
            simpa using hDefNe
          obtain ⟨argEnv, hChkArgs, h1⟩ := except_bind_ok hInfer
          obtain ⟨nextMVal, hNextEv, h2⟩ := except_bind_ok h1
          obtain ⟨_, hChkDec, hRetEv⟩ := except_bind_ok h2
          obtain ⟨r, curMBits, hDeltaRec, hInfoId, hInfoPs, hInfoRet, hInfoMTy,
            hInfoMTm, hSpecs, hCurSp, hCurNat, hMTmEv, hCurEv⟩ := hRec
          have hDefEq' : defId = r.defId := hDefEq.trans hInfoId
          have hMaxArgs : termMaxSortList args ≤ 2 := by
            simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
          have hMaxDec : termMaxSort decProof ≤ 2 := by
            simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2
          have hPsMax : ∀ p ∈ r.d.params, termMaxSort p.ty ≤ 2 :=
            (defMaxSort_parts (progSpaceBounded_def hProg r.hDef)).1
          have hMTmMax : termMaxSort r.mTerm ≤ 2 :=
            defMaxSort_decreases (progSpaceBounded_def hProg r.hDef) r.hDec
          have hChkArgs' : checkRecArgs fuel prog bound (some info) stage ctx
              [] r.d.params args = .ok argEnv := by
            simpa [hInfoPs] using hChkArgs
          have hNextEv' : eval fuel prog argEnv r.mTerm = .ok nextMVal := by
            simpa [hInfoMTm] using hNextEv
          have hChkDec' : checkTerm fuel prog bound (some info) .erased false
              ctx decProof (.isTrue (evalPrimBin .lt r.mTy nextMVal
                info.curMeasureVal)) = .ok () := by
            simpa [hInfoMTy] using hChkDec
          have hRetEv' : eval fuel prog argEnv r.d.retTy = .ok tyVal := by
            simpa [hInfoRet] using hRetEv
          have hRecInfo : SelfRecValid prog Δ lvl S (some info) :=
            ⟨r, curMBits, hDeltaRec, hInfoId, hInfoPs, hInfoRet, hInfoMTy,
              hInfoMTm, hSpecs, hCurSp, hCurNat, hMTmEv, hCurEv⟩
          obtain ⟨ret, vsArgs, hMatch, hLenEq, hArgsAll⟩ :=
            checkRecArgs_sem_sound hProg hDefValid hDefCov
              (selfRec := some info) hCtxSp hBundle hRecInfo hPsMax
              hMaxArgs .nil
              (fun _ _ _ => EvalValListSem.nil)
              (fun _ _ _ => hSpecs) hChkArgs'
          obtain ⟨nextMBits, hNextSpec⟩ := hMTmEv vsArgs ret hMatch
          have hArgEnvSp : ValListSpaceLe 1 lvl argEnv :=
            checkRecArgs_argEnv_space_bound hProg hCtxSp.1 .nil
              (termListSpaceLe_of_maxSort hMaxArgs) hChkArgs'
          have hNextSp : ValSpaceLe 1 lvl nextMVal :=
            eval_valSpaceLe hProg hArgEnvSp (termSpaceLe_of_maxSort hMTmMax)
              hNextEv'
          have hCondSp : ValSpaceLe 1 lvl (.isTrue (evalPrimBin .lt r.mTy
              nextMVal info.curMeasureVal)) :=
            .isTrue (hNextSp.evalPrimBin hCurSp)
          have hCondTy : ∀ sEnv ρ, S sEnv ρ →
              EvalTySem prog Δ lvl ρ
                (.isTrue (evalPrimBin .lt r.mTy nextMVal info.curMeasureVal))
                (SemTy.prop (SemProp.isTrue (BitVec.ult nextMBits curMBits))) :=
            by
              intro sEnv ρ hS
              obtain ⟨sArgs, hSemEq, _, hArgEnvEv, _⟩ := hArgsAll sEnv ρ hS
              rw [List.append_nil] at hArgEnvEv
              obtain ⟨Tm, svm, hRawM, hTmEq, hVmEq⟩ := hNextSpec sArgs hSemEq
              have hEvM := SEval.cast (SEval.ofRaw hRawM) hTmEq hVmEq
              have hNextSem := eval_sound_sem hDefValid hNextEv' hArgEnvEv hEvM
              have hCurSem := hCurEv sEnv ρ hS
              obtain ⟨_, _, hRawUlt, hTUlt, hVUlt⟩ :=
                evalValSem_evalPrimBin_ult r.hUnsigned hNextSem hCurSem
              exact .sort (EvalValSem.ofRaw (.isTrue hRawUlt hTUlt hVUlt))
                (SortedCode.unpack_pack _)
          obtain ⟨svDec, _⟩ := checkTerm_sem_sound hProg hDefValid hDefCov
            hCtxSp hBundle hRecInfo hMaxDec hChkDec' hCondSp hCondTy
            ⟨.prop, _, SemTyEquiv.refl _⟩
          have hLt : nextMBits.toNat < r.curMeasure := by
            have hUlt : BitVec.ult nextMBits curMBits = true := svDec.prop_holds
            rw [BitVec.ult] at hUlt
            rw [hCurNat]
            exact of_decide_eq_true hUlt
          have hWitArgs :
              SelfRecSem.CallOk r.mTy r.mTerm r.curMeasure vsArgs := by
            obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
            obtain ⟨sArgs0, hSem0, _, _, _⟩ := hArgsAll sEnv0 ρ0 hS0
            obtain ⟨Tm0, svm0, hRawM0, hTm0, hVm0⟩ := hNextSpec sArgs0 hSem0
            exact ⟨sArgs0, nextMBits, hSem0, hLt,
              (SEval.cast (SEval.ofRaw hRawM0) hTm0 hVm0).toCEval⟩
          refine Or.inr (Or.inr ⟨SemTy.ofSorted ret,
            r.callSv vsArgs ret hMatch hWitArgs,
            ?_, Or.inr ⟨.s0, ret, SemTyEquiv.refl _⟩, ?_⟩)
          · intro sEnv ρ hS
            obtain ⟨sArgs, hSemEq, _, hArgEnvEv, cR, hEvRet⟩ :=
              hArgsAll sEnv ρ hS
            rw [List.append_nil] at hArgEnvEv hEvRet
            exact .sort (eval_sound_sem hDefValid hRetEv' hArgEnvEv hEvRet)
              (SortedCode.unpack_pack ret)
          · intro sEnv ρ hS
            obtain ⟨sArgs, hSemEq, hEvArgs, _, _, _⟩ := hArgsAll sEnv ρ hS
            have hMatch' : RecTelValMatch prog r.tel (semEnvVals sArgs) ret :=
              hSemEq ▸ hMatch
            obtain ⟨Tm, svm, hRawM, hTmEq, hVmEq⟩ := hNextSpec sArgs hSemEq
            have hCEvM : CEval prog (semEnvCvals sArgs.reverse) r.mTerm
                (.intLit ⟨r.mTy, nextMBits⟩) :=
              (SEval.cast (SEval.ofRaw hRawM) hTmEq hVmEq).toCEval
            obtain ⟨cRes, hCEvBody, hValRel⟩ :=
              r.callCEval sArgs ret hMatch' nextMBits hLt hCEvM
            have hWit : SelfRecSem.CallOk r.mTy r.mTerm r.curMeasure
                (semEnvVals sArgs) :=
              ⟨sArgs, nextMBits, rfl, hLt, hCEvM⟩
            have hSvEq : r.callSv (semEnvVals sArgs) ret hMatch' hWit =
                r.callSv vsArgs ret hMatch hWitArgs :=
              eq_of_heq (r.callSv_heq hMatch' hMatch hWit hWitArgs hSemEq rfl)
            rw [← hSvEq]
            exact ⟨cRes, SEval.ofRaw (.recCall hMatch' hDeltaRec hDefEq'
              hLenEq hEvArgs hRawM hTmEq hVmEq hLt hCEvBody hWit hValRel)⟩
  termination_by (termSize t, (0 : Nat))
  decreasing_by
    all_goals
      (try subst hTerm)
      (try rw [hFs, hFs2])
      dsimp only [termSize, termListSize]
      simp_wf
      try omega

  private theorem checkLetHeader_sem_sound {fuel : Nat} {prog : CProgram}
      {bound : Nat}
      {Δ : DefTable prog}
      (hProg : progSpaceBounded 2 prog = true)
      (hDefValid : DefTableValid prog Δ)
      (hDefCov : DefTableCovers prog bound Δ)
      {selfRec : Option SelfRecInfo}
      {stage : CheckStage} {lvl : Nat} {ctx ctx' : CheckCtx}
      {vs : List (Σ T : SemTy prog, SemVal T)}
      {S : List (SemEntry prog) → (Nat → SemEntry prog) → Prop}
      (hCtxSp : CtxSpaceLe lvl ctx)
      (hBundle : CtxBundle prog Δ lvl ctx vs S)
      (hRec : SelfRecValid prog Δ lvl S selfRec)
      {mult : Mult} {ty val : Term}
      (hMaxTy : termMaxSort ty ≤ 2) (hMaxVal : termMaxSort val ≤ 2)
      (hHdr : checkLetHeader fuel prog bound selfRec stage false ctx mult ty
        val = .ok ctx') :
      ∃ (sA : TySort) (A : SortedCode prog sA) (svV : SemVal (SemTy.ofSorted
        A)),
        CtxSpaceLe lvl ctx' ∧
        (∀ sEnv ρ, S sEnv ρ → ∃ cV,
          SEval prog Δ sEnv val (SemTy.ofSorted A) svV cV) ∧
        CtxBundle prog Δ (lvl + 1) ctx' (⟨SemTy.ofSorted A, svV⟩ :: vs)
          (fun sEnv' ρ' =>
            ∃ sEnv ρ cV, ∃ (hRel : (SemTy.ofSorted A).toSemType.valRel cV svV),
              sEnv' = ⟨SemTy.ofSorted A, svV, cV, hRel⟩ :: sEnv ∧
              ρ' = updateAssign ρ lvl ⟨SemTy.ofSorted A, svV, cV, hRel⟩ ∧
              S sEnv ρ ∧ SEval prog Δ sEnv val (SemTy.ofSorted A) svV cV) := by
    have _hTyPos : 0 < termSize ty := termSize_pos ty
    have _hValPos : 0 < termSize val := termSize_pos val
    unfold checkLetHeader at hHdr; dsimp only at hHdr
    obtain ⟨tySort, hTyInf, h1⟩ := except_bind_ok hHdr
    obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
    cases tySort with
    | space n =>
      dsimp only at h1; split at h1
      · cases h1
      · obtain ⟨tyVal, hTyEv, h2⟩ := except_bind_ok h1
        obtain ⟨_, hChkVal, h3⟩ := except_bind_ok h2
        obtain ⟨valSem, hValEv, hOk⟩ := except_bind_ok h3; cases hOk
        have hValAllow : (if mult == .zero then false else false) = false := by
          cases mult <;> rfl
        rw [hValAllow] at hChkVal
        rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec
          hMaxTy hTyInf with
          hCap | hP | ⟨TTy, svTy, hTySem, _, hTySEv⟩
        · cases hCap
        · obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv0 ρ0 hS0
          exact False.elim (not_isPropTy_of_evalTySem_space hTy0 hProp0)
        · obtain ⟨sA, _, _, hSortEq⟩ := sortOfSpace_spec (hTySem sEnv0 ρ0 hS0)
          let qA := hSortEq.transport svTy
          have hQA : SemValEquiv TTy (SemTy.sortTy sA) svTy qA :=
            hSortEq.transport_spec svTy
          let A := SortedCode.unpack sA qA
          have hTyVSp : ValSpaceLe 1 lvl tyVal :=
            eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hMaxTy) hTyEv
          have hValSp : ValSpaceLe 1 lvl valSem :=
            eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hMaxVal)
              hValEv
          have hExpTy : ∀ sEnv ρ, S sEnv ρ →
            EvalTySem prog Δ lvl ρ tyVal (SemTy.ofSorted A) := by
            intro sEnv ρ hS
            obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
            obtain ⟨cTy, hEvTy⟩ := hTySEv sEnv ρ hS
            exact .sort (eval_sound_sem hDefValid hTyEv hCtx.2.2.1 (SEval.cast
              hEvTy hSortEq hQA))
              (SemTyEquiv.refl _)
          obtain ⟨svV, hValSEv⟩ :=
            checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec
            hMaxVal hChkVal hTyVSp hExpTy ⟨sA, A, SemTyEquiv.refl _⟩
          refine ⟨sA, A, svV, hCtxSp.push hTyVSp hValSp, hValSEv, ?_, ?_⟩
          · obtain ⟨cV0, hEvV0⟩ := hValSEv sEnv0 ρ0 hS0
            exact ⟨_, _, sEnv0, ρ0, cV0, hEvV0.toRel, rfl, rfl, hS0, hEvV0⟩
          · rintro _ _ ⟨sEnv, ρ, cV, hRel, rfl, rfl, hS, hEvV⟩
            obtain ⟨hVs, hCtx⟩ := hBundle.2 sEnv ρ hS
            have hValSemEv := eval_sound_sem hDefValid hValEv hCtx.2.2.1 hEvV
            exact ⟨by simp only [sEnvVals, List.map_cons]; rw [← hVs]; rfl,
              hCtx.pushVal (hExpTy sEnv ρ hS) hValSemEv⟩
    | prop =>
      dsimp only at h1; split at h1
      · cases h1
      · obtain ⟨tyVal, hTyEv, h2⟩ := except_bind_ok h1
        obtain ⟨_, hChkVal, h3⟩ := except_bind_ok h2
        obtain ⟨valSem, hValEv, hOk⟩ := except_bind_ok h3; cases hOk
        rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec
          hMaxTy hTyInf with
          hCap | hP | ⟨TTy, svTy, hTySem, _, hTySEv⟩
        · cases hCap
        · obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv0 ρ0 hS0
          exact False.elim (not_isPropTy_of_evalTySem_prop hTy0 hProp0)
        · have hSortEq : SemTyEquiv TTy (SemTy.sortTy .prop) :=
            SemTyEquiv.symm (evalTySem_inv_base.2.2.2.2 (hTySem sEnv0 ρ0 hS0))
          let qA := hSortEq.transport svTy
          have hQA : SemValEquiv TTy (SemTy.sortTy .prop) svTy qA :=
            hSortEq.transport_spec svTy
          let A := SortedCode.unpack .prop qA
          have hTyVSp : ValSpaceLe 1 lvl tyVal :=
            eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hMaxTy) hTyEv
          have hValSp : ValSpaceLe 1 lvl valSem :=
            eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hMaxVal)
              hValEv
          have hExpTy : ∀ sEnv ρ, S sEnv ρ →
            EvalTySem prog Δ lvl ρ tyVal (SemTy.ofSorted A) := by
            intro sEnv ρ hS
            obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
            obtain ⟨cTy, hEvTy⟩ := hTySEv sEnv ρ hS
            exact .sort (eval_sound_sem hDefValid hTyEv hCtx.2.2.1 (SEval.cast
              hEvTy hSortEq hQA))
              (SemTyEquiv.refl _)
          obtain ⟨svV, hValSEv⟩ :=
            checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec
            hMaxVal hChkVal hTyVSp hExpTy ⟨.prop, A, SemTyEquiv.refl _⟩
          refine ⟨.prop, A, svV, hCtxSp.push hTyVSp hValSp, hValSEv, ?_, ?_⟩
          · obtain ⟨cV0, hEvV0⟩ := hValSEv sEnv0 ρ0 hS0
            exact ⟨_, _, sEnv0, ρ0, cV0, hEvV0.toRel, rfl, rfl, hS0, hEvV0⟩
          · rintro _ _ ⟨sEnv, ρ, cV, hRel, rfl, rfl, hS, hEvV⟩
            obtain ⟨hVs, hCtx⟩ := hBundle.2 sEnv ρ hS
            have hValSemEv := eval_sound_sem hDefValid hValEv hCtx.2.2.1 hEvV
            exact ⟨by simp only [sEnvVals, List.map_cons]; rw [← hVs]; rfl,
              hCtx.pushVal (hExpTy sEnv ρ hS) hValSemEv⟩
    | cap => simp at h1
    | _ => cases h1
  termination_by (termSize ty + termSize val, (2 : Nat))
  decreasing_by
    all_goals simp_wf; try omega

  private theorem checkTupleFields_sem_sound {fuel : Nat} {prog : CProgram}
      {bound : Nat} {Δ : DefTable prog}
      (hProg : progSpaceBounded 2 prog = true)
      (hDefValid : DefTableValid prog Δ)
      (hDefCov : DefTableCovers prog bound Δ) :
      ∀ {f : Term} {rest : List Term}
        {lvl : Nat} {ctx : CheckCtx}
        {vs : List (Σ T : SemTy prog, SemVal T)}
        {S : List (SemEntry prog) → (Nat → SemEntry prog) → Prop}
        {selfRec : Option SelfRecInfo},
      CtxSpaceLe lvl ctx →
      CtxBundle prog Δ lvl ctx vs S →
      SelfRecValid prog Δ lvl S selfRec →
      (∀ g ∈ f :: rest, termMaxSort g ≤ 2) →
      checkTupleFields fuel prog bound selfRec ctx (f :: rest) = .ok () →
      ∃ (T : TupleSem) (vT : TupleTail0 prog (rest.length + 1) T)
        (P : T.Carrier → SemProp),
        ∀ sEnv ρ, S sEnv ρ → SEvalTupleTail prog Δ sEnv (f :: rest) vT P
    | f, rest, lvl, ctx, vs, S, selfRec, hCtxSp, hBundle, hRec, hMaxFs, hChk =>
      by
      have _hFPos : 0 < termSize f := termSize_pos f
      unfold checkTupleFields at hChk; dsimp only at hChk
      obtain ⟨fSort, hFInf, h1⟩ := except_bind_ok hChk
      have hMaxF : termMaxSort f ≤ 2 := hMaxFs f (List.mem_cons_self ..)
      obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
      cases fSort with
      | space n =>
        cases n with
        | succ _ => cases h1
        | zero =>
          obtain ⟨fVal, hFEv, hRestChk⟩ := except_bind_ok h1
          obtain ⟨baseF, hBase, hRestChk'⟩ := except_bind_ok hRestChk
          rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
            hRec hMaxF hFInf with
            hCap | hP | ⟨Tf, svf, hTfSem, _, hFSEv⟩
          · cases hCap
          · obtain ⟨_, _, _, hProp0, hTy0, _⟩ := hP sEnv0 ρ0 hS0
            exact False.elim (not_isPropTy_of_evalTySem_space hTy0 hProp0)
          · have hSortEq := sortTy_eq_of_space (s := .s0) (by decide) rfl
              (hTfSem sEnv0 ρ0 hS0)
            let qF := hSortEq.transport svf
            have hQF : SemValEquiv Tf (SemTy.sortTy .s0) svf qF :=
              hSortEq.transport_spec svf
            cases hUn : SortedCode.unpack .s0 qF with
            | s0 A =>
              have hPack : (SortedCode.s0 A).pack = qF := by
                rw [← hUn, SortedCode.pack_unpack]
              have hFSEv' : ∀ sEnv ρ, S sEnv ρ →
                  ∃ cF, SEval prog Δ sEnv f (SemTy.sortTy .s0)
                    (SortedCode.s0 A).pack cF := by
                intro sEnv ρ hS
                obtain ⟨cF, hEvF⟩ := hFSEv sEnv ρ hS
                rw [hPack]
                exact ⟨cF, SEval.cast hEvF hSortEq hQF⟩
              cases hRest : rest with
              | nil =>
                refine ⟨TupleSem.last A.baseOf.1, .last A.2.baseView,
                  A.predFn, fun sEnv ρ hS => ?_⟩
                obtain ⟨cF, Tf0, svf0, hRawF, hTf0, hVf0⟩ := hFSEv' sEnv ρ hS
                exact .last hRawF hTf0 hVf0
              | cons f2 rest' =>
                rw [hRest] at hMaxFs hRestChk'
                have hFVSp : ValSpaceLe 1 lvl fVal :=
                  eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hMaxF)
                    hFEv
                have hBaseSp : ValSpaceLe 1 lvl baseF := hFVSp.baseOfVal hBase
                have hBaseSem : ∀ sEnv ρ, S sEnv ρ →
                    EvalTySem prog Δ lvl ρ baseF
                      (SemTy.ofSorted (.s0 A.baseOf)) := by
                  intro sEnv ρ hS
                  obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
                  obtain ⟨cF, hEvF⟩ := hFSEv' sEnv ρ hS
                  have hFValEv := eval_sound_sem hDefValid hFEv hCtx.2.2.1 hEvF
                  obtain ⟨bc, _, hBaseEv⟩ := baseOfVal_sound_sem hFValEv
                    (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hBase
                  exact .sort hBaseEv (SortedCode.unpack_pack _)
                have hStep : ∀ a : A.baseOf.1.Carrier,
                    ∃ (Ra : TupleSem)
                      (vRa : TupleTail0 prog (rest'.length + 1) Ra)
                      (PRa : Ra.Carrier → SemProp),
                      ∀ sEnv ρ cA (hRel : A.baseOf.1.valRel cA a), S sEnv ρ →
                        SEvalTupleTail prog Δ
                          (⟨SemTy.ofSorted (.s0 A.baseOf), ⟨⟨⟨a⟩⟩⟩, cA,
                            hRel⟩ :: sEnv)
                          (f2 :: rest') vRa PRa := by
                  intro a
                  have hB' := hBundle.pushFresh (mult := .many) hBaseSem
                    ⟨⟨⟨a⟩⟩⟩
                  have hMaxRest : ∀ g ∈ f2 :: rest', termMaxSort g ≤ 2 :=
                    fun g hg => hMaxFs g (List.mem_cons_of_mem _ hg)
                  obtain ⟨Ra, vRa, PRa, hTailR⟩ :=
                    checkTupleFields_sem_sound hProg hDefValid hDefCov
                      (hCtxSp.pushFresh hBundle.lvl_eq hBaseSp) hB'
                      hRec.pushFresh hMaxRest hRestChk'
                  exact ⟨Ra, vRa, PRa, fun sEnv ρ cA hRel hS =>
                    hTailR _ _ ⟨sEnv, ρ, cA, hRel, rfl, rfl, hS⟩⟩
                let R : A.baseOf.1.Carrier → TupleSem :=
                  fun a => Classical.choose (hStep a)
                let vR : ∀ a : A.baseOf.1.Carrier,
                    TupleTail0 prog (rest'.length + 1) (R a) :=
                  fun a => Classical.choose (Classical.choose_spec (hStep a))
                let PR : ∀ a : A.baseOf.1.Carrier, (R a).Carrier → SemProp :=
                  fun a => Classical.choose (Classical.choose_spec
                    (Classical.choose_spec (hStep a)))
                have hRSpec := fun a => Classical.choose_spec
                  (Classical.choose_spec (Classical.choose_spec (hStep a)))
                refine ⟨TupleSem.cons A.baseOf.1 R, .cons A.2.baseView vR,
                  fun p => mkPropAndSem (A.predFn p.1) (PR p.1 p.2),
                  fun sEnv ρ hS => ?_⟩
                obtain ⟨cF, Tf0, svf0, hRawF, hTf0, hVf0⟩ := hFSEv' sEnv ρ hS
                exact .cons hRawF hTf0 hVf0 (fun a cA hRel =>
                  hRSpec a sEnv ρ cA hRel hS)
      | _ => cases h1
  termination_by f rest => (termListSize (f :: rest), (3 : Nat))
  decreasing_by
    all_goals
      (try rw [hRest])
      (try dsimp only [termListSize])
      (try have _hPos : 0 < termSize f := termSize_pos f)
      simp_wf
      try omega

  private theorem checkTupleElems_sem_sound {fuel : Nat} {prog : CProgram}
      {bound : Nat} {Δ : DefTable prog}
      (hProg : progSpaceBounded 2 prog = true)
      (hDefValid : DefTableValid prog Δ)
      (hDefCov : DefTableCovers prog bound Δ) :
      ∀ {stage : CheckStage} {lvl : Nat} {ctx : CheckCtx}
        {vs : List (Σ T : SemTy prog, SemVal T)}
        {S : List (SemEntry prog) → (Nat → SemEntry prog) → Prop}
        {env : List Val} {fields : List Term}
        {T : TupleSem} (vT : TupleTail0 prog fields.length T)
        {es : List Term} {elemVals : List Val}
        {selfRec : Option SelfRecInfo},
      CtxSpaceLe lvl ctx →
      CtxBundle prog Δ lvl ctx vs S →
      SelfRecValid prog Δ lvl S selfRec →
      (fields ≠ []) →
      fields.length = es.length →
      (∀ e ∈ es, termMaxSort e ≤ 2) →
      ValListSpaceLe 1 lvl env →
      termListSpaceLe 1 fields →
      (∀ sEnv ρ, S sEnv ρ →
        ∃ (sEnvT : List (SemEntry prog)) (T' : TupleSem)
          (vT' : TupleTail0 prog fields.length T') (P' : T'.Carrier → SemProp),
          EvalValListSem prog Δ lvl ρ env sEnvT ∧
          SEvalTupleTail prog Δ sEnvT fields vT' P' ∧
          TailEq0 vT' vT) →
      checkTupleElems fuel prog bound selfRec stage false ctx env fields es =
        .ok elemVals →
      ∃ x : T.Carrier,
        elemVals.length = es.length ∧
        (∀ sEnv ρ, S sEnv ρ →
          ∃ cs, SEvalTupleElems prog Δ sEnv vT es x cs ∧
            EvalValTupleElems prog Δ lvl ρ vT elemVals x cs)
    | stage, lvl, ctx, vs, S, env, fields, T, vT, es, elemVals, selfRec,
        hCtxSp, hBundle, hRec, hNonEmpty, hLenEq, hMaxEs, hEnvSp, hFieldsSp,
        hTailAll, hChk => by
      cases fields with
      | nil => exact False.elim (hNonEmpty rfl)
      | cons f fRest =>
        cases hEs : es with
        | nil => rw [hEs] at hLenEq; simp at hLenEq
        | cons e eRest =>
          rw [hEs] at hLenEq hMaxEs hChk
          have _hEPos : 0 < termSize e := termSize_pos e
          unfold checkTupleElems at hChk; dsimp only at hChk
          obtain ⟨fTy, hFEv, h1⟩ := except_bind_ok hChk
          obtain ⟨baseF, hBase, h2⟩ := except_bind_ok h1
          obtain ⟨_, hChkE, h3⟩ := except_bind_ok h2
          obtain ⟨eVal, hEEv, h4⟩ := except_bind_ok h3
          obtain ⟨restVals, hRestChk, hOk⟩ := except_bind_ok h4
          simp only [Except.ok.injEq] at hOk; subst hOk
          have hMaxE : termMaxSort e ≤ 2 := hMaxEs e (List.mem_cons_self ..)
          have hFSp : termSpaceLe 1 f := hFieldsSp.1
          have hFRestSp : termListSpaceLe 1 fRest := hFieldsSp.2
          have hFTySp : ValSpaceLe 1 lvl fTy :=
            eval_valSpaceLe hProg hEnvSp hFSp hFEv
          have hBaseSp : ValSpaceLe 1 lvl baseF := hFTySp.baseOfVal hBase
          cases fRest with
          | nil =>
            cases hERest : eRest with
            | cons _ _ => rw [hERest] at hLenEq; simp at hLenEq
            | nil =>
              subst hERest
              cases vT with
              | last vA =>
                simp only [checkTupleElems, Except.ok.injEq] at hRestChk
                subst hRestChk
                have hBaseSem : ∀ sEnv ρ, S sEnv ρ →
                    EvalTySem prog Δ lvl ρ baseF
                      (SemTy.ofSorted (.s0 ⟨_, .base vA⟩)) := by
                  intro sEnv ρ hS
                  obtain ⟨sEnvT, T', vT', P', hEnvT, hTailT, hTEq⟩ :=
                    hTailAll sEnv ρ hS
                  cases hTailT with
                  | last hRawF hTf hVf =>
                    have hBaseEq : BaseEq0 _ vA := hTEq
                    have hEvF := eval_sound_sem hDefValid hFEv hEnvT
                      ⟨_, _, hRawF, hTf, hVf⟩
                    obtain ⟨bc, _, hBaseEv⟩ := baseOfVal_sound_sem hEvF
                      (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hBase
                    exact .sort hBaseEv (SemTyEquiv.trans
                      (SortedCode.unpack_pack _) (baseEq0_to_eq0 hBaseEq))
                obtain ⟨svE, hESEv⟩ :=
                  checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
                    hRec hMaxE hChkE hBaseSp hBaseSem
                    ⟨.s0, _, SemTyEquiv.refl _⟩
                refine ⟨svE.down.down.down, by simp,
                  fun sEnv ρ hS => ?_⟩
                obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
                obtain ⟨cE, hEvE⟩ := hESEv sEnv ρ hS
                have hEVal := eval_sound_sem hDefValid hEEv hCtx.2.2.1 hEvE
                obtain ⟨_, _, hRawE, hTe, hVe⟩ := hEvE
                obtain ⟨_, _, hRawEV, hTeV, hVeV⟩ := hEVal
                exact ⟨[cE], .last hRawE hTe hVe, .last hRawEV hTeV hVeV⟩
          | cons f2 fRest' =>
            cases hERest : eRest with
            | nil => rw [hERest] at hLenEq; simp at hLenEq
            | cons e2 eRest' =>
              subst hERest
              cases vT with
              | cons vA vR =>
                have hBaseSem : ∀ sEnv ρ, S sEnv ρ →
                    EvalTySem prog Δ lvl ρ baseF
                      (SemTy.ofSorted (.s0 ⟨_, .base vA⟩)) := by
                  intro sEnv ρ hS
                  obtain ⟨sEnvT, T', vT', P', hEnvT, hTailT, hTEq⟩ :=
                    hTailAll sEnv ρ hS
                  cases hTailT with
                  | cons hRawF hTf hVf _ =>
                    have hBaseEq : BaseEq0 _ vA := hTEq.1
                    have hEvF := eval_sound_sem hDefValid hFEv hEnvT
                      ⟨_, _, hRawF, hTf, hVf⟩
                    obtain ⟨bc, _, hBaseEv⟩ := baseOfVal_sound_sem hEvF
                      (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hBase
                    exact .sort hBaseEv (SemTyEquiv.trans
                      (SortedCode.unpack_pack _) (baseEq0_to_eq0 hBaseEq))
                obtain ⟨svE, hESEv⟩ :=
                  checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
                    hRec hMaxE hChkE hBaseSp hBaseSem
                    ⟨.s0, _, SemTyEquiv.refl _⟩
                have hEValSp : ValSpaceLe 1 lvl eVal :=
                  eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hMaxE)
                    hEEv
                have hEnvSp' :
                    ValListSpaceLe 1 lvl (unrefineVal eVal :: env) :=
                  .cons hEValSp.unrefineVal hEnvSp
                have hMaxRest : ∀ g ∈ e2 :: eRest', termMaxSort g ≤ 2 :=
                  fun g hg => hMaxEs g (List.mem_cons_of_mem _ hg)
                have hTailRest : ∀ sEnv ρ, S sEnv ρ →
                    ∃ (sEnvT : List (SemEntry prog)) (T' : TupleSem)
                      (vT' : TupleTail0 prog (f2 :: fRest').length T')
                      (P' : T'.Carrier → SemProp),
                      EvalValListSem prog Δ lvl ρ (unrefineVal eVal :: env)
                        sEnvT ∧
                      SEvalTupleTail prog Δ sEnvT (f2 :: fRest') vT' P' ∧
                      TailEq0 vT' (vR svE.down.down.down) := by
                  intro sEnv ρ hS
                  obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
                  obtain ⟨sEnvT, T', vT', P', hEnvT, hTailT, hTEq⟩ :=
                    hTailAll sEnv ρ hS
                  cases hTailT with
                  | @cons _ _ _ _ Tf0 svf0 cF0 A' R' vR' PR' hRawF hTf hVf
                      hRestTail =>
                    have hBaseEq : BaseEq0 A'.2.baseView vA := hTEq.1
                    have hEqCode1 : SemTyEquiv
                        (SemTy.ofSorted (.s0 A'.baseOf))
                        (SemTy.ofSorted (.s0 ⟨_, .base vA⟩)) :=
                      baseEq0_to_eq0 hBaseEq
                    have hEqCode := SemTyEquiv.symm hEqCode1
                    let a' := hEqCode.transport svE
                    have hA' : SemValEquiv
                        (SemTy.ofSorted (.s0 ⟨_, .base vA⟩))
                        (SemTy.ofSorted (.s0 A'.baseOf)) svE a' :=
                      hEqCode.transport_spec svE
                    have hBValEq : BaseValEq0 A'.2.baseView vA
                        a'.down.down.down svE.down.down.down :=
                      semValEquiv_to_baseValEq0 hBaseEq
                        (x1 := a'.down.down.down) (x2 := svE.down.down.down)
                        (SemValEquiv.symm hEqCode hA')
                    obtain ⟨cE, hEvE⟩ := hESEv sEnv ρ hS
                    have hEvE' := SEval.cast hEvE hEqCode hA'
                    have hEVal := eval_sound_sem hDefValid hEEv hCtx.2.2.1 hEvE'
                    have hEUn := evalValSem_unrefineVal_target (by
                      by_cases hP : IsPropTy (SemTy.ofSorted (.s0 A'.baseOf))
                      · exact Or.inl hP
                      · exact Or.inr (IsBaseTarget.baseView hP)) hEVal
                    let aVal : A'.baseOf.1.Carrier := a'.down.down.down
                    have hRelA' : A'.baseOf.1.valRel cE aVal := hEUn.toEvalVal.2
                    have hEqEntry : (⟨SemTy.ofSorted (.s0 A'.baseOf),
                        ⟨⟨⟨aVal⟩⟩⟩, cE, hRelA'⟩ : SemEntry prog) =
                        ⟨SemTy.ofSorted (.s0 A'.baseOf), a', cE,
                          hRelA'⟩ := by
                      rcases a' with ⟨⟨⟨_⟩⟩⟩; rfl
                    refine ⟨_, R' aVal, vR' aVal, PR' aVal,
                      .consSem hEUn hRelA' hEnvT, ?_,
                      hTEq.2 aVal svE.down.down.down hBValEq⟩
                    rw [← hEqEntry]
                    exact hRestTail aVal cE hRelA'
                obtain ⟨rest, hRestLen, hRestSEv⟩ :=
                  checkTupleElems_sem_sound hProg hDefValid hDefCov
                    (fields := f2 :: fRest')
                    (vT := vR svE.down.down.down) hCtxSp hBundle hRec (by simp)
                    (by simpa using hLenEq) hMaxRest hEnvSp' hFRestSp hTailRest
                    hRestChk
                refine ⟨⟨svE.down.down.down, rest⟩, by simp [hRestLen],
                  fun sEnv ρ hS => ?_⟩
                obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
                obtain ⟨cE, hEvE⟩ := hESEv sEnv ρ hS
                have hEVal := eval_sound_sem hDefValid hEEv hCtx.2.2.1 hEvE
                obtain ⟨csR, hElemsR, hValsR⟩ := hRestSEv sEnv ρ hS
                obtain ⟨_, _, hRawE, hTe, hVe⟩ := hEvE
                obtain ⟨_, _, hRawEV, hTeV, hVeV⟩ := hEVal
                exact ⟨cE :: csR, .cons hRawE hTe hVe hElemsR,
                  .cons hRawEV hTeV hVeV hValsR⟩
  termination_by _ _ _ _ _ _ _ _ _ es _ => (termListSize es, (3 : Nat))
  decreasing_by
    all_goals
      (try rw [hEs])
      (try rw [hERest])
      (try dsimp only [termListSize])
      (try have _hEPos : 0 < termSize e := termSize_pos e)
      simp_wf
      try omega

  private theorem checkTerm_sem_sound {fuel : Nat} {prog : CProgram} {bound :
      Nat}
      {Δ : DefTable prog}
      (hProg : progSpaceBounded 2 prog = true)
      (hDefValid : DefTableValid prog Δ)
      (hDefCov : DefTableCovers prog bound Δ)
      {selfRec : Option SelfRecInfo}
      {stage : CheckStage} {lvl : Nat} {ctx : CheckCtx}
      {vs : List (Σ T : SemTy prog, SemVal T)}
      {S : List (SemEntry prog) → (Nat → SemEntry prog) → Prop}
      (hCtxSp : CtxSpaceLe lvl ctx)
      (hBundle : CtxBundle prog Δ lvl ctx vs S)
      (hRec : SelfRecValid prog Δ lvl S selfRec)
      {t : Term} {expected : Val} {T : SemTy prog}
      (hMax : termMaxSort t ≤ 2)
      (hCheck : checkTerm fuel prog bound selfRec stage false ctx t expected =
        .ok ())
      (hExpSp : ValSpaceLe 1 lvl expected)
      (hExp : ∀ sEnv ρ, S sEnv ρ → EvalTySem prog Δ lvl ρ expected T)
      (hNotSp2 : ∃ (s : TySort) (code : SortedCode prog s),
        SemTyEquiv T (SemTy.ofSorted code)) :
      ∃ sv : SemVal T, ∀ sEnv ρ, S sEnv ρ → ∃ c, SEval prog Δ sEnv t T sv c :=
        by
    by_cases hSpecial : (∃ body, t = .lam body) ∨
        (∃ mult ty val body, t = .letIn mult ty val body) ∨
        (∃ es, t = .tupleLit es) ∨
        (∃ v p, t = .refineMk v p) ∨
        (∃ l r, t = .propAndIntro l r) ∨
        (∃ v, t = .lift v)
    · rcases hSpecial with ⟨body, hTEq⟩ | ⟨mult, ty, val, body, hTEq⟩ |
        ⟨es, hTEq⟩ | ⟨vTerm, pTerm, hTEq⟩ | ⟨lTerm, rTerm, hTEq⟩ |
        ⟨vTerm, hTEq⟩
      · -- `.lam body`
        simp only [hTEq] at hMax hCheck ⊢
        have hMaxB : termMaxSort body ≤ 2 := by simpa [termMaxSort] using hMax
        cases expected with
        | pi kind mult domVal codCl =>
          rcases codCl with ⟨clEnv, codBody⟩
          cases hExpSp with | pi hDomSp hClSp hCodSp =>
          obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
          obtain ⟨_, hCtx0⟩ := hBundle.2 sEnv0 ρ0 hS0
          obtain ⟨_, _, _, A_dom0, _, _, _, _, hD0, _, _, _⟩ :=
            evalTySem_inv_pi (hExp sEnv0 ρ0 hS0)
          obtain ⟨hNotCap, hNotPiCap⟩ :=
            isCapDom_not_cap (.sort hD0 (SortedCode.unpack_pack A_dom0))
          obtain ⟨codTy, hCodApp, hChkBody⟩ :=
            checkTerm_lam_inv hNotCap hNotPiCap hCheck
          have hCodTySp : ValSpaceLe 1 (lvl + 1) codTy :=
            applyClosure_valSpaceLe hProg (hClSp.mono_lvl (Nat.le_succ lvl))
              hCodSp
              (.neu (.var (by rw [hBundle.lvl_eq]; omega))) hCodApp
          by_cases hPropT : IsPropTy T
          · have hEach : ∀ sEnv ρ, S sEnv ρ →
                ∃ (sv : SemVal T) (c : CVal),
                  SEval prog Δ sEnv (.lam body) T sv c := by
              intro sEnv ρ hS
              obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
              obtain ⟨_, sA, sB, A, B, sEnvCl, _, _, hDom, hClE, hClC, hPiEq⟩ :=
                evalTySem_inv_pi (hExp sEnv ρ hS)
              have hBSing := CtxBundle.singleton hCtx
              have hDomSing : ∀ s r, (s = sEnv ∧ r = ρ) →
                EvalTySem prog Δ lvl r domVal (SemTy.ofSorted A) := by
                rintro _ _ ⟨rfl,
                  rfl⟩; exact .sort hDom (SortedCode.unpack_pack A)
              have hBodyAll : ∀ a : SemVal (SemTy.ofSorted A),
                  ∃ bV : SemVal (SemTy.ofSorted (B a)),
                    ∀ cA (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
                      ∃ cRes, SEval prog Δ (⟨SemTy.ofSorted A, a, cA,
                        hRel⟩ :: sEnv)
                        body (SemTy.ofSorted (B a)) bV cRes := by
                intro a
                have hB' := hBSing.pushFresh (mult := mult) hDomSing a
                have hCodTySem : ∀ sEnv' ρ',
                    (∃ s r cA,
                      ∃ (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
                      sEnv' = ⟨SemTy.ofSorted A, a, cA, hRel⟩ :: s ∧
                      ρ' = updateAssign r lvl ⟨SemTy.ofSorted A, a, cA, hRel⟩ ∧
                      (s = sEnv ∧ r = ρ)) →
                    EvalTySem prog Δ (lvl + 1) ρ' codTy (SemTy.ofSorted (B
                      a)) := by
                  rintro _ _ ⟨s, r, cA, hRel, rfl, rfl, h1', h2'⟩
                  subst h1'; subst h2'
                  let e : SemEntry prog := ⟨SemTy.ofSorted A, a, cA, hRel⟩
                  have hFresh : EvalValSem prog Δ (lvl + 1) (updateAssign r lvl
                    e)
                      (.neu (.var ctx.lvl)) (SemTy.ofSorted A) a cA := by
                    rw [hCtx.1]; exact EvalValSem.freshVar e
                  exact .sort (applyClosure_sound_sem hDefValid hRel hCodApp
                    (hClE.extend e)
                    hFresh (hClC a cA hRel)) (SortedCode.unpack_pack (B a))
                obtain ⟨bV, hSEvB⟩ :=
                  checkTerm_sem_sound hProg hDefValid hDefCov
                  (hCtxSp.pushFresh hBundle.lvl_eq hDomSp) hB'
                  (hRec.singleton hS).pushFresh hMaxB hChkBody
                    hCodTySp hCodTySem
                  ⟨sB, B a, SemTyEquiv.refl _⟩
                exact ⟨bV, fun cA hRel => hSEvB _ _ ⟨sEnv, ρ, cA, hRel, rfl,
                  rfl, rfl, rfl⟩⟩
              let bVal := fun a => Classical.choose (hBodyAll a)
              have hBSpec := fun a => Classical.choose_spec (hBodyAll a)
              obtain ⟨f, hLam⟩ := seval_lam_of_body (S := fun s r => s = sEnv ∧
                r = ρ)
                ⟨sEnv, ρ, rfl, rfl⟩ bVal
                (fun _ _ ⟨h1', _⟩ a cA hRel =>
                  by subst h1'; exact hBSpec a cA hRel)
              obtain ⟨c, hEvL⟩ := hLam sEnv ρ ⟨rfl, rfl⟩
              let sv := hPiEq.transport f
              exact ⟨sv, c, SEval.cast hEvL hPiEq (hPiEq.transport_spec f)⟩
            obtain ⟨sv0, _, _⟩ := hEach sEnv0 ρ0 hS0
            refine ⟨sv0, fun sEnv ρ hS => ?_⟩
            obtain ⟨sv, c, hEv⟩ := hEach sEnv ρ hS
            rw [hPropT.subsingleton sv sv0] at hEv
            exact ⟨c, hEv⟩
          · obtain ⟨_, sA0, sB0, A0, B0, _, _, _, _, _, _, hPiEq0⟩ :=
              evalTySem_inv_pi (hExp sEnv0 ρ0 hS0)
            have hNotPropPi0 : ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkPi A0
              B0)) :=
              fun hP => hPropT (hP.of_equiv hPiEq0)
            have hDomAll : ∀ sEnv ρ, S sEnv ρ →
              EvalTySem prog Δ lvl ρ domVal (SemTy.ofSorted A0) := by
              intro sEnv ρ hS
              obtain ⟨_, _, _, A, _, _, _, _, hD, _, _, hPiEq⟩ :=
                evalTySem_inv_pi (hExp sEnv ρ hS)
              obtain ⟨hDomEq, _⟩ := SortedCode.mkPi_equiv_inv hNotPropPi0
                (SemTyEquiv.trans hPiEq0 (SemTyEquiv.symm hPiEq))
              exact .sort hD (SemTyEquiv.trans (SortedCode.unpack_pack A)
                (SemTyEquiv.symm hDomEq))
            have hBodyAll : ∀ a0 : SemVal (SemTy.ofSorted A0),
                ∃ bV : SemVal (SemTy.ofSorted (B0 a0)),
                  ∀ sEnv ρ cA (hRel : (SemTy.ofSorted A0).toSemType.valRel cA
                    a0), S sEnv ρ →
                    ∃ cRes, SEval prog Δ (⟨SemTy.ofSorted A0, a0, cA,
                      hRel⟩ :: sEnv)
                      body (SemTy.ofSorted (B0 a0)) bV cRes := by
              intro a0
              have hB' := hBundle.pushFresh (mult := mult) hDomAll a0
              have hCodTySem : ∀ sEnv' ρ',
                  (∃ sEnv ρ cA,
                    ∃ (hRel : (SemTy.ofSorted A0).toSemType.valRel cA a0),
                    sEnv' = ⟨SemTy.ofSorted A0, a0, cA, hRel⟩ :: sEnv ∧
                    ρ' = updateAssign ρ lvl ⟨SemTy.ofSorted A0, a0, cA, hRel⟩ ∧
                      S sEnv ρ) →
                  EvalTySem prog Δ (lvl + 1) ρ' codTy (SemTy.ofSorted (B0
                    a0)) := by
                rintro _ _ ⟨sEnv, ρ, cA, hRel, rfl, rfl, hS⟩
                obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
                obtain ⟨_, _, _, A, B, sEnvCl, _, _, _, hClE, hClC, hPiEq⟩ :=
                  evalTySem_inv_pi (hExp sEnv ρ hS)
                obtain ⟨hDomEq, hCodEq⟩ := SortedCode.mkPi_equiv_inv hNotPropPi0
                  (SemTyEquiv.trans hPiEq0 (SemTyEquiv.symm hPiEq))
                let a := hDomEq.transport a0
                have hAV : SemValEquiv (SemTy.ofSorted A0) (SemTy.ofSorted A) a0
                  a :=
                  hDomEq.transport_spec a0
                have hRelA : (SemTy.ofSorted A).toSemType.valRel cA a :=
                  (hAV.valRelIff hDomEq cA).mp hRel
                let e : SemEntry prog := ⟨SemTy.ofSorted A0, a0, cA, hRel⟩
                have hFresh : EvalValSem prog Δ (lvl + 1) (updateAssign ρ lvl e)
                    (.neu (.var ctx.lvl)) (SemTy.ofSorted A0) a0 cA := by
                  rw [hCtx.1]; exact EvalValSem.freshVar e
                have hFreshA := EvalValSem.cast hFresh hDomEq hAV
                exact .sort (applyClosure_sound_sem hDefValid hRelA hCodApp
                  (hClE.extend e) hFreshA (hClC a cA hRelA))
                  (SemTyEquiv.trans (SortedCode.unpack_pack (B a))
                    (SemTyEquiv.symm (hCodEq a0 a hAV)))
              obtain ⟨bV, hSEvB⟩ := checkTerm_sem_sound hProg hDefValid hDefCov
                (hCtxSp.pushFresh hBundle.lvl_eq hDomSp) hB' hRec.pushFresh
                  hMaxB hChkBody hCodTySp hCodTySem
                ⟨sB0, B0 a0, SemTyEquiv.refl _⟩
              exact ⟨bV, fun sEnv ρ cA hRel hS => hSEvB _ _ ⟨sEnv, ρ, cA, hRel,
                rfl, rfl, hS⟩⟩
            let bVal := fun a0 => Classical.choose (hBodyAll a0)
            have hBSpec := fun a0 => Classical.choose_spec (hBodyAll a0)
            obtain ⟨f0, hLam⟩ := seval_lam_of_body hBundle.1 bVal
              (fun sEnv ρ hS a0 cA hRel => hBSpec a0 sEnv ρ cA hRel hS)
            let sv := hPiEq0.transport f0
            refine ⟨sv, fun sEnv ρ hS => ?_⟩
            obtain ⟨c, hEvL⟩ := hLam sEnv ρ hS
            exact ⟨c, SEval.cast hEvL hPiEq0 (hPiEq0.transport_spec f0)⟩
        | _ => unfold checkTerm at hCheck; cases hCheck
      · -- `.letIn mult ty val body`
        simp only [hTEq] at hMax hCheck ⊢
        unfold checkTerm at hCheck
        obtain ⟨ctx', hHdr, hChkBody⟩ := except_bind_ok hCheck
        have hMaxTy : termMaxSort ty ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
        have hMaxVal : termMaxSort val ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2.1
        have hMaxBody : termMaxSort body ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2.2
        obtain ⟨sA, A, svV, hCtxSpSame, hValSEv, hB'⟩ :=
          checkLetHeader_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec
            hMaxTy hMaxVal hHdr
        have hExp' : ∀ sEnv' ρ',
            (∃ sEnv ρ cV, ∃ (hRel : (SemTy.ofSorted A).toSemType.valRel cV svV),
              sEnv' = ⟨SemTy.ofSorted A, svV, cV, hRel⟩ :: sEnv ∧
              ρ' = updateAssign ρ lvl ⟨SemTy.ofSorted A, svV, cV, hRel⟩ ∧
              S sEnv ρ ∧ SEval prog Δ sEnv val (SemTy.ofSorted A) svV cV) →
            EvalTySem prog Δ (lvl + 1) ρ' expected T := by
          rintro _ _ ⟨sEnv, ρ, cV, hRel, rfl, rfl, hS, _⟩
          exact (hExp sEnv ρ hS).extend ⟨SemTy.ofSorted A, svV, cV, hRel⟩
        have hRecB' : SelfRecValid prog Δ (lvl + 1)
            (fun sEnv' ρ' => ∃ sEnv ρ cV,
              ∃ (hRel : (SemTy.ofSorted A).toSemType.valRel cV svV),
                sEnv' = ⟨SemTy.ofSorted A, svV, cV, hRel⟩ :: sEnv ∧
                ρ' = updateAssign ρ lvl ⟨SemTy.ofSorted A, svV, cV, hRel⟩ ∧
                S sEnv ρ ∧ SEval prog Δ sEnv val (SemTy.ofSorted A) svV cV)
            selfRec :=
          hRec.extend (by
            rintro _ _ ⟨sEnv, ρ, cV, hRel, rfl, rfl, hS, _⟩
            exact ⟨sEnv, ρ, _, rfl, hS⟩)
        obtain ⟨svB, hBodySEv⟩ := checkTerm_sem_sound hProg hDefValid hDefCov
          (hCtxSpSame.mono_lvl (Nat.le_succ lvl)) hB' hRecB'
          hMaxBody hChkBody (hExpSp.mono_lvl (Nat.le_succ lvl)) hExp' hNotSp2
        refine ⟨svB, fun sEnv ρ hS => ?_⟩
        obtain ⟨cV, hEvV⟩ := hValSEv sEnv ρ hS
        have hRelV := hEvV.toRel
        obtain ⟨cB, Tb0, sb0, hRawB, hTb0, hVb0⟩ :=
          hBodySEv _ _ ⟨sEnv, ρ, cV, hRelV, rfl, rfl, hS, hEvV⟩
        obtain ⟨_, _, hRawV, hTv, hVv⟩ := hEvV
        exact ⟨cB, ⟨Tb0, sb0, .letIn hRawV hTv hVv hRelV hRawB, hTb0, hVb0⟩⟩
      · -- `.tupleLit es`
        simp only [hTEq] at hMax hCheck ⊢
        unfold checkTerm at hCheck
        split at hCheck
        · cases hCheck
        · rename_i hLenGe2
          obtain ⟨isS0, hS0, h1⟩ := except_bind_ok hCheck
          cases isS0
          · cases h1
          · obtain ⟨bExp, hBase, h2⟩ := except_bind_ok h1
            cases bExp with
            | tupleTy bo env fields =>
              dsimp only at h2
              split at h2
              · cases h2
              · rename_i hLenMatch
                have hFieldsLen : fields.length = es.length :=
                  Classical.byContradiction fun h =>
                    hLenMatch (bne_iff_ne.mpr h)
                obtain ⟨elemVals, hElemsChk, h3⟩ := except_bind_ok h2
                obtain ⟨predTarget, hPred, h4⟩ := except_bind_ok h3
                obtain ⟨ok, hSub, hOk⟩ := except_bind_ok h4
                cases ok
                · cases hOk
                · cases es with
                  | nil => simp at hLenGe2
                  | cons e1 rest1 =>
                    cases rest1 with
                    | nil => simp at hLenGe2
                    | cons e2 eRest =>
                      obtain ⟨sEnv0, ρ0, hS0'⟩ := hBundle.1
                      obtain ⟨_, hCtx0⟩ := hBundle.2 sEnv0 ρ0 hS0'
                      obtain ⟨A0, hTA0⟩ := valSortIsSpace0_sound hDefValid
                        hCtx0.2.2.2.1 hS0 (hExp sEnv0 ρ0 hS0')
                      obtain ⟨hNotT, f1, f2, rest0, _, T0, vT0, _, A0', hFs0,
                          _, _, hTA0', hBase0'⟩ :=
                        evalTySem_baseOfVal_tupleTy_any (hExp sEnv0 ρ0 hS0')
                          hBase
                      have hNotA0 : ¬ IsPropTy (SemTy.ofSorted (.s0 A0)) :=
                        fun hp => hNotT (hp.of_equiv (SemTyEquiv.symm hTA0))
                      have hNotA0' : ¬ IsPropTy (SemTy.ofSorted (.s0 A0')) :=
                        fun hp => hNotT (hp.of_equiv (SemTyEquiv.symm hTA0'))
                      have hA0Base : SemTyEquiv
                          (SemTy.ofSorted (SortedCode.s0 A0).mkBaseOf)
                          (SemTy.ofSorted (SortedCode.mkTuple rest0.length
                            vT0)) :=
                        SemTyEquiv.trans
                          (SortedCode.mkBaseOf_equiv_notProp hNotA0
                            (SemTyEquiv.trans (SemTyEquiv.symm hTA0) hTA0'))
                          hBase0'
                      have hFieldsSp : ValSpaceLe 1 lvl
                          (.tupleTy bo env fields) :=
                        hExpSp.baseOfVal hBase
                      obtain ⟨hEnvSp, hFsSp⟩ :
                          ValListSpaceLe 1 lvl env ∧
                            termListSpaceLe 1 fields := by
                        cases hFieldsSp with | tupleTy he hfs => exact ⟨he, hfs⟩
                      let vTf : TupleTail0 prog fields.length T0 := hFs0 ▸ vT0
                      have hTailAll : ∀ sEnv ρ, S sEnv ρ →
                          ∃ (sEnvT : List (SemEntry prog)) (T' : TupleSem)
                            (vT' : TupleTail0 prog fields.length T')
                            (P' : T'.Carrier → SemProp),
                            EvalValListSem prog Δ lvl ρ env sEnvT ∧
                            SEvalTupleTail prog Δ sEnvT fields vT' P' ∧
                            TailEq0 vT' vTf := by
                        intro sEnv ρ hS
                        obtain ⟨_, f1', f2', rest', sEnvT, T', vT', P', A',
                            hFs', hEnvL', hTail', hTA', hBase'⟩ :=
                          evalTySem_baseOfVal_tupleTy_any (hExp sEnv ρ hS)
                            hBase
                        have hNotA' : ¬ IsPropTy (SemTy.ofSorted (.s0 A')) :=
                          fun hp => hNotT (hp.of_equiv (SemTyEquiv.symm hTA'))
                        have hFs0' := hFs0
                        cases hFs'
                        cases hFs0'
                        have hTupEq : SemTyEquiv
                            (SemTy.ofSorted (SortedCode.mkTuple rest0.length
                              vT'))
                            (SemTy.ofSorted (SortedCode.mkTuple rest0.length
                              vT0)) := by
                          have hA'Base := SortedCode.mkBaseOf_equiv_notProp
                            hNotA' (SemTyEquiv.trans (SemTyEquiv.symm hTA')
                              hTA0')
                          exact SemTyEquiv.trans (SemTyEquiv.symm hBase')
                            (SemTyEquiv.trans hA'Base hBase0')
                        exact ⟨sEnvT, T', vT', P', hEnvL', hTail',
                          tupleTail_equiv_to_tailEq0 hTupEq⟩
                      have hMaxEs := termMaxSortList_le
                        (by simpa [termMaxSort] using hMax)
                      obtain ⟨x0, hElemsLen, hElemsAll⟩ :=
                        checkTupleElems_sem_sound hProg hDefValid hDefCov
                          (vT := vTf)
                          hCtxSp hBundle hRec (by rw [hFs0]; simp) hFieldsLen
                          hMaxEs hEnvSp hFsSp hTailAll hElemsChk
                      have hLenRest : rest0.length = eRest.length := by
                        rw [hFs0] at hFieldsLen; simpa using hFieldsLen
                      let vT0' : TupleTail0 prog (eRest.length + 2) T0 :=
                        hLenRest ▸ vT0
                      have hBase0'' : SemTyEquiv
                          (SemTy.ofSorted (SortedCode.s0 A0).mkBaseOf)
                          (SemTy.ofSorted (SortedCode.mkTuple eRest.length
                            vT0')) := by
                        have hEqHelper : ∀ {m : Nat} (hm : m = eRest.length)
                            (v : TupleTail0 prog (m + 2) T0),
                            SemTyEquiv
                              (SemTy.ofSorted (SortedCode.s0 A0).mkBaseOf)
                              (SemTy.ofSorted (SortedCode.mkTuple m v)) →
                            SemTyEquiv
                              (SemTy.ofSorted (SortedCode.s0 A0).mkBaseOf)
                              (SemTy.ofSorted (SortedCode.mkTuple eRest.length
                                (hm ▸ v))) := by
                          intro m hm v h; cases hm; exact h
                        exact hEqHelper hLenRest vT0 hA0Base
                      obtain ⟨ev1, ev2, evRest, hElemEq⟩ : ∃ ev1 ev2 evRest,
                          elemVals = ev1 :: ev2 :: evRest := by
                        cases elemVals with
                        | nil => simp at hElemsLen
                        | cons ev1 r1 =>
                          cases r1 with
                          | nil => simp at hElemsLen
                          | cons ev2 evRest => exact ⟨ev1, ev2, evRest, rfl⟩
                      have hEvRestLen : evRest.length = eRest.length := by
                        rw [hElemEq] at hElemsLen; simpa using hElemsLen
                      have hLenEv : rest0.length = evRest.length := by
                        rw [hFs0] at hFieldsLen; rw [hElemEq] at hElemsLen
                        simpa using hFieldsLen.trans hElemsLen.symm
                      let vTEv : TupleTail0 prog (evRest.length + 2) T0 :=
                        hLenEv ▸ vT0
                      have hRecHeq : ∀ {a b : Nat}
                          (heq : a = b) (x : TupleTail0 prog (a + 2) T0),
                          HEq (heq ▸ x) x := fun heq x => by
                        cases heq; rfl
                      have hHeqTfEv : HEq vTf vTEv := by
                        have h1 : HEq vTf vT0 := by
                          dsimp only [vTf]; cases hFs0; rfl
                        exact h1.trans (hRecHeq hLenEv vT0).symm
                      have hHeqEv0' : HEq vTEv vT0' :=
                        (hRecHeq hLenEv vT0).trans (hRecHeq hLenRest vT0).symm
                      have hHeqTf0' : HEq vTf vT0' := hHeqTfEv.trans hHeqEv0'
                      have hCastEv :
                          SemTyEquiv
                            (SemTy.ofSorted (SortedCode.s0 A0).mkBaseOf)
                            (SemTy.ofSorted (SortedCode.mkTuple evRest.length
                              vTEv)) := by
                        have hCast : ∀ {m : Nat} (hm : m = evRest.length)
                            (v : TupleTail0 prog (m + 2) T0),
                            SemTyEquiv
                              (SemTy.ofSorted (SortedCode.s0 A0).mkBaseOf)
                              (SemTy.ofSorted (SortedCode.mkTuple m v)) →
                            SemTyEquiv
                              (SemTy.ofSorted (SortedCode.s0 A0).mkBaseOf)
                              (SemTy.ofSorted (SortedCode.mkTuple evRest.length
                                (hm ▸ v))) := by
                          intro m hm v h; cases hm; exact h
                        exact hCast hLenEv vT0 hA0Base
                      obtain ⟨cs0, _, hVals0⟩ := hElemsAll sEnv0 ρ0 hS0'
                      have hValsCast : ∀ {n1 n2 : Nat} (hn : n1 = n2)
                          {v1 : TupleTail0 prog n1 T0}
                          {v2 : TupleTail0 prog n2 T0},
                          HEq v1 v2 →
                          EvalValTupleElems prog Δ lvl ρ0 v1 elemVals x0
                              cs0 →
                          EvalValTupleElems prog Δ lvl ρ0 v2 elemVals x0
                              cs0 := by
                        rintro n1 _ rfl v1 _ rfl h; exact h
                      have hValsEv : EvalValTupleElems prog Δ lvl ρ0 vTEv
                          (ev1 :: ev2 :: evRest) x0 cs0 := by
                        rw [← hElemEq]
                        exact hValsCast (by rw [hFs0]; simpa using hLenEv)
                          hHeqTfEv hVals0
                      have hTupValEv : EvalValSem prog Δ lvl ρ0
                          (.tupleLit elemVals)
                          (SemTy.ofSorted (SortedCode.mkTuple evRest.length
                            vTEv))
                          ⟨⟨⟨x0⟩⟩⟩ (.tupleLit cs0) := by
                        rw [hElemEq]
                        let ATup : Space0Ty prog :=
                          ⟨SemType.ofTuple _, .base (.tuple evRest.length vTEv)⟩
                        have hRawTup : EvalValSemRaw prog Δ lvl ρ0
                            (.tupleLit (ev1 :: ev2 :: evRest))
                            (SemTy.ofSorted (.s0 ATup))
                            (SortedCode.mkRefineMk (.s0 ATup) ⟨⟨⟨x0⟩⟩⟩ trivial)
                            (.tupleLit cs0) :=
                          @EvalValSemRaw.tupleLit prog Δ lvl ρ0 ev1 ev2 evRest
                            ATup T0 vTEv x0 cs0 ⟨⟨⟨x0⟩⟩⟩
                            (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hValsEv
                            trivial
                        exact ⟨_, _, hRawTup, SemTyEquiv.refl _,
                          SemValEquiv.refl _ _⟩
                      obtain ⟨cExp, hExpS0⟩ : ∃ cExp, EvalValSem prog Δ lvl ρ0
                          expected (SemTy.sortTy .s0)
                          (SortedCode.s0 A0).pack cExp := by
                        obtain ⟨A', hTA', hOr⟩ := valSortIsSpace0_base_pred
                          hDefValid hCtx0.2.2.2.1 hS0 (hExp sEnv0 ρ0 hS0')
                        rcases hOr with ⟨cT, hVT'⟩ | ⟨_, _, hIs, _⟩
                        · have hA'A0 : SemTyEquiv (SemTy.ofSorted (.s0 A'))
                              (SemTy.ofSorted (.s0 A0)) :=
                            SemTyEquiv.trans (SemTyEquiv.symm hTA') hTA0
                          have hNotA' : ¬ IsPropTy (SemTy.ofSorted (.s0 A')) :=
                            fun hp => hNotA0 (hp.of_equiv hA'A0)
                          have hPackEq := SortedCode.pack_eq_of_nonPropEq0
                            (nonPropEq0_of_equiv_s0 hNotA' hA'A0)
                          exact ⟨cT, by rw [← hPackEq]; exact hVT'⟩
                        · exfalso
                          rcases hIs with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;>
                            simp [baseOfVal] at hBase
                      let yBase := (SemTyEquiv.symm hCastEv).transport
                        ⟨⟨⟨x0⟩⟩⟩
                      have hYBase : SemValEquiv
                          (SemTy.ofSorted (SortedCode.s0 A0).mkBaseOf)
                          (SemTy.ofSorted (SortedCode.mkTuple evRest.length
                            vTEv))
                          yBase ⟨⟨⟨x0⟩⟩⟩ := by
                        simpa only [yBase] using
                          SemValEquiv.symm (SemTyEquiv.symm hCastEv)
                            ((SemTyEquiv.symm hCastEv).transport_spec
                              ⟨⟨⟨x0⟩⟩⟩)
                      have hPredTy := hExpS0.toEvalVal.2
                      have hPredV :
                          (SemTy.ofSorted
                            (SortedCode.s0 A0).mkBaseOf).toSemType.valRel
                            (.tupleLit cs0) yBase :=
                        (SemValEquiv.valRelIff hCastEv hYBase
                          (.tupleLit cs0)).mpr hTupValEv.toEvalVal.2
                      obtain ⟨cPred, hCPred, _⟩ :=
                        space0_valRel_elim hPredTy hPredV
                      have hPredEv := predOfVal_sound_sem hDefValid hPred
                        hExpS0 (SemTyEquiv.refl _) (SemValEquiv.refl _ _)
                        hTupValEv (SemTyEquiv.symm hCastEv)
                        (SemValEquiv.symm hCastEv hYBase) hCPred
                      have hSubImp := (clauseSubset_sound hDefValid
                        hCtx0.2.2.2.1.toSEnvValid hSub
                        (.sort (EvalValSem.ofRaw .propTrue)
                          (SortedCode.unpack_pack _))
                        (.sort hPredEv (SortedCode.unpack_pack _))).1
                      have hPredHolds :
                          ((SortedCode.s0 A0).predOf yBase).holds :=
                        hSubImp trivial
                      let sv0 := SortedCode.mkRefineMk (.s0 A0) yBase hPredHolds
                      let sv := (SemTyEquiv.symm hTA0).transport sv0
                      have hYBase0'' : SemValEquiv
                          (SemTy.ofSorted (SortedCode.s0 A0).mkBaseOf)
                          (SemTy.ofSorted (SortedCode.mkTuple eRest.length
                            vT0')) yBase ⟨⟨⟨x0⟩⟩⟩ := by
                        have hCastV : ∀ {m1 m2 : Nat} (hm : m1 = m2)
                            {v1 : TupleTail0 prog (m1 + 2) T0}
                            {v2 : TupleTail0 prog (m2 + 2) T0},
                            HEq v1 v2 →
                            SemValEquiv
                              (SemTy.ofSorted (SortedCode.s0 A0).mkBaseOf)
                              (SemTy.ofSorted (SortedCode.mkTuple m1 v1))
                              yBase ⟨⟨⟨x0⟩⟩⟩ →
                            SemValEquiv
                              (SemTy.ofSorted (SortedCode.s0 A0).mkBaseOf)
                              (SemTy.ofSorted (SortedCode.mkTuple m2 v2))
                              yBase ⟨⟨⟨x0⟩⟩⟩ := by
                          rintro m1 _ rfl v1 _ rfl h; exact h
                        exact hCastV hEvRestLen hHeqEv0' hYBase
                      refine ⟨sv, fun sEnv ρ hS => ?_⟩
                      obtain ⟨cs, hElems, _⟩ := hElemsAll sEnv ρ hS
                      have hSElemCast : ∀ {n1 n2 : Nat} (hn : n1 = n2)
                          {v1 : TupleTail0 prog n1 T0}
                          {v2 : TupleTail0 prog n2 T0},
                          HEq v1 v2 →
                          SEvalTupleElems prog Δ sEnv v1 (e1 :: e2 :: eRest)
                            x0 cs →
                          SEvalTupleElems prog Δ sEnv v2 (e1 :: e2 :: eRest)
                            x0 cs := by
                        rintro n1 _ rfl v1 _ rfl h; exact h
                      have hElems' : SEvalTupleElems prog Δ sEnv vT0'
                          (e1 :: e2 :: eRest) x0 cs :=
                        hSElemCast (by rw [hFs0]; simpa using hLenRest)
                          hHeqTf0' hElems
                      exact ⟨.tupleLit cs,
                        SEval.cast (SEval.ofRaw (.tupleLit hBase0'' hYBase0''
                          hElems' hPredHolds))
                          (SemTyEquiv.symm hTA0)
                          ((SemTyEquiv.symm hTA0).transport_spec sv0)⟩
            | _ => cases h2
      · -- `.refineMk vTerm pTerm`
        simp only [hTEq] at hMax hCheck ⊢
        unfold checkTerm at hCheck
        have hMaxV : termMaxSort vTerm ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
        have hMaxP : termMaxSort pTerm ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2
        obtain ⟨isS0, hS0, h1⟩ := except_bind_ok hCheck
        cases isS0
        · cases h1
        · obtain ⟨baseExp, hBase, h2⟩ := except_bind_ok h1
          obtain ⟨_, hChkV, h3⟩ := except_bind_ok h2
          obtain ⟨vVal, hVEv, h4⟩ := except_bind_ok h3
          obtain ⟨predExp, hPred, hChkP⟩ := except_bind_ok h4
          have hBaseSp : ValSpaceLe 1 lvl baseExp := hExpSp.baseOfVal hBase
          have hVValSp : ValSpaceLe 1 lvl vVal :=
            eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hMaxV) hVEv
          have hPredSp : ValSpaceLe 1 lvl predExp :=
            predOfVal_valSpaceLe hProg hExpSp hVValSp.unrefineVal hPred
          obtain ⟨sEnv0, ρ0, hS0'⟩ := hBundle.1
          obtain ⟨_, hCtx0⟩ := hBundle.2 sEnv0 ρ0 hS0'
          by_cases hPropT : IsPropTy T
          · have hEach : ∀ sEnv ρ, S sEnv ρ →
                ∃ (sv : SemVal T) (c : CVal),
                  SEval prog Δ sEnv (.refineMk vTerm pTerm) T sv c := by
              intro sEnv ρ hS
              obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
              obtain ⟨A', hTA', hOr⟩ := valSortIsSpace0_base_pred hDefValid
                hCtx.2.2.2.1 hS0 (hExp sEnv ρ hS)
              have hBSing := CtxBundle.singleton hCtx
              rcases hOr with ⟨_, hVExp'⟩ | ⟨b0, hA'B, _, hBaseEq, hPredEq⟩
              · have hBaseSing : ∀ s r, (s = sEnv ∧ r = ρ) →
                    EvalTySem prog Δ lvl r baseExp
                      (SemTy.ofSorted (SortedCode.s0 A').mkBaseOf) := by
                  rintro _ _ ⟨rfl, rfl⟩
                  obtain ⟨bc, _, hBaseEv⟩ := baseOfVal_sound_sem hVExp'
                    (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hBase
                  exact .sort hBaseEv (SortedCode.unpack_pack _)
                obtain ⟨y, hVSEv⟩ := checkTerm_sem_sound hProg hDefValid
                  hDefCov hCtxSp hBSing (hRec.singleton hS) hMaxV hChkV
                  hBaseSp hBaseSing
                  ⟨.s0, _, SemTyEquiv.refl _⟩
                obtain ⟨cV, hEvV⟩ := hVSEv sEnv ρ ⟨rfl, rfl⟩
                have hVValEv := eval_sound_sem hDefValid hVEv hCtx.2.2.1 hEvV
                have hVUn := evalValSem_unrefineVal_target (by
                  by_cases hP :
                      IsPropTy (SemTy.ofSorted (SortedCode.s0 A').mkBaseOf)
                  · exact Or.inl hP
                  · exact Or.inr (IsBaseTarget.baseView hP)) hVValEv
                have hPredSing : ∀ s r, (s = sEnv ∧ r = ρ) →
                    EvalTySem prog Δ lvl r predExp
                      (SemTy.prop ((SortedCode.s0 A').predOf y)) := by
                  rintro _ _ ⟨rfl, rfl⟩
                  obtain ⟨cOut, hCPred, _⟩ := space0_valRel_elim
                    hVExp'.toEvalVal.2 hVUn.toEvalVal.2
                  exact .sort (predOfVal_sound_sem hDefValid hPred hVExp'
                    (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hVUn
                    (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hCPred)
                    (SortedCode.unpack_pack _)
                obtain ⟨pf, _⟩ := checkTerm_sem_sound hProg hDefValid hDefCov
                  hCtxSp hBSing (hRec.singleton hS) hMaxP hChkP hPredSp
                  hPredSing
                  ⟨.prop, _, SemTyEquiv.refl _⟩
                obtain ⟨_, _, hRawV, hTv, hVv⟩ := hEvV
                let sv' := SortedCode.mkRefineMk (.s0 A') y pf.prop_holds
                exact ⟨(SemTyEquiv.symm hTA').transport sv', cV, SEval.cast
                  (SEval.ofRaw (.refineMk hRawV hTv hVv pf.prop_holds))
                  (SemTyEquiv.symm hTA')
                  ((SemTyEquiv.symm hTA').transport_spec sv')⟩
              · have hBaseSing : ∀ s r, (s = sEnv ∧ r = ρ) →
                    EvalTySem prog Δ lvl r baseExp
                      (SemTy.ofSorted (SortedCode.s0 A').mkBaseOf) := by
                  rintro _ _ ⟨hSEq, hREq⟩
                  rw [hBaseEq] at hBase; cases hBase
                  rw [hREq, space0_mkBaseOf_eq_of_base A' b0 hA'B]
                  exact evalTySem_equiv_s0 (hExp sEnv ρ hS) hTA'
                obtain ⟨y, hVSEv⟩ := checkTerm_sem_sound hProg hDefValid
                  hDefCov hCtxSp hBSing (hRec.singleton hS) hMaxV hChkV
                  hBaseSp hBaseSing
                  ⟨.s0, _, SemTyEquiv.refl _⟩
                obtain ⟨cV, hEvV⟩ := hVSEv sEnv ρ ⟨rfl, rfl⟩
                have hPredSing : ∀ s r, (s = sEnv ∧ r = ρ) →
                    EvalTySem prog Δ lvl r predExp
                      (SemTy.prop ((SortedCode.s0 A').predOf y)) := by
                  rintro _ _ ⟨rfl, rfl⟩
                  have hPT := hPredEq _ _ _ hPred; subst hPT
                  rw [space0_predOf_eq_of_base A' b0 hA'B]
                  exact .sort (EvalValSem.ofRaw .propTrue)
                    (SortedCode.unpack_pack _)
                obtain ⟨pf, _⟩ := checkTerm_sem_sound hProg hDefValid hDefCov
                  hCtxSp hBSing (hRec.singleton hS) hMaxP hChkP hPredSp
                  hPredSing
                  ⟨.prop, _, SemTyEquiv.refl _⟩
                obtain ⟨_, _, hRawV, hTv, hVv⟩ := hEvV
                let sv' := SortedCode.mkRefineMk (.s0 A') y pf.prop_holds
                exact ⟨(SemTyEquiv.symm hTA').transport sv', cV, SEval.cast
                  (SEval.ofRaw (.refineMk hRawV hTv hVv pf.prop_holds))
                  (SemTyEquiv.symm hTA')
                  ((SemTyEquiv.symm hTA').transport_spec sv')⟩
            obtain ⟨sv0, _, _⟩ := hEach sEnv0 ρ0 hS0'
            refine ⟨sv0, fun sEnv ρ hS => ?_⟩
            obtain ⟨sv, c, hEv⟩ := hEach sEnv ρ hS
            rw [hPropT.subsingleton sv sv0] at hEv
            exact ⟨c, hEv⟩
          · obtain ⟨A0, hTA0⟩ := valSortIsSpace0_sound hDefValid hCtx0.2.2.2.1
              hS0 (hExp sEnv0 ρ0 hS0')
            have hNotA0 : ¬ IsPropTy (SemTy.ofSorted (.s0 A0)) := fun hp =>
              hPropT (hp.of_equiv (SemTyEquiv.symm hTA0))
            have hNotBase0 :
                ¬ IsPropTy (SemTy.ofSorted (SortedCode.s0 A0).mkBaseOf) :=
              fun hp => hNotA0 ((SortedCode.isProp_mkBaseOf_iff A0).mp hp)
            have hBaseAll : ∀ sEnv ρ, S sEnv ρ →
                EvalTySem prog Δ lvl ρ baseExp
                  (SemTy.ofSorted (SortedCode.s0 A0).mkBaseOf) := by
              intro sEnv ρ hS
              obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
              obtain ⟨A', hTA', hOr⟩ := valSortIsSpace0_base_pred hDefValid
                hCtx.2.2.2.1 hS0 (hExp sEnv ρ hS)
              have hA'A0 : SemTyEquiv (SemTy.ofSorted (.s0 A'))
                  (SemTy.ofSorted (.s0 A0)) :=
                SemTyEquiv.trans (SemTyEquiv.symm hTA') hTA0
              have hNotA' : ¬ IsPropTy (SemTy.ofSorted (.s0 A')) := fun hp =>
                hNotA0 (hp.of_equiv hA'A0)
              have hNon := nonPropEq0_of_equiv_s0 hNotA' hA'A0
              rcases hOr with ⟨cV, hV'⟩ | ⟨b0, hA'B, _, hBaseEq, _⟩
              · have hPackEq := SortedCode.pack_eq_of_nonPropEq0 hNon
                have hV0 : EvalValSem prog Δ lvl ρ expected
                    (SemTy.sortTy .s0) (SortedCode.s0 A0).pack cV := by
                  rw [← hPackEq]; exact hV'
                obtain ⟨_, _, hBaseEv⟩ := baseOfVal_sound_sem hV0
                  (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hBase
                exact .sort hBaseEv (SortedCode.unpack_pack _)
              · rw [hBaseEq] at hBase; cases hBase
                have hBaseEqTy := SortedCode.mkBaseOf_equiv hNon
                rw [space0_mkBaseOf_eq_of_base A' b0 hA'B] at hBaseEqTy
                exact evalTySem_equiv_s0 (hExp sEnv ρ hS)
                  (SemTyEquiv.trans hTA' hBaseEqTy)
            obtain ⟨y, hVSEv⟩ := checkTerm_sem_sound hProg hDefValid hDefCov
              hCtxSp hBundle hRec hMaxV hChkV hBaseSp hBaseAll
              ⟨.s0, _, SemTyEquiv.refl _⟩
            have hPredAll : ∀ sEnv ρ, S sEnv ρ →
                EvalTySem prog Δ lvl ρ predExp
                  (SemTy.prop ((SortedCode.s0 A0).predOf y)) := by
              intro sEnv ρ hS
              obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
              obtain ⟨A', hTA', hOr⟩ := valSortIsSpace0_base_pred hDefValid
                hCtx.2.2.2.1 hS0 (hExp sEnv ρ hS)
              have hA'A0 : SemTyEquiv (SemTy.ofSorted (.s0 A'))
                  (SemTy.ofSorted (.s0 A0)) :=
                SemTyEquiv.trans (SemTyEquiv.symm hTA') hTA0
              have hNotA' : ¬ IsPropTy (SemTy.ofSorted (.s0 A')) := fun hp =>
                hNotA0 (hp.of_equiv hA'A0)
              have hNon := nonPropEq0_of_equiv_s0 hNotA' hA'A0
              rcases hOr with ⟨cExp, hV'⟩ | ⟨b0, hA'B, _, _, hPredEq⟩
              · have hPackEq := SortedCode.pack_eq_of_nonPropEq0 hNon
                have hVExp : EvalValSem prog Δ lvl ρ expected
                    (SemTy.sortTy .s0) (SortedCode.s0 A0).pack cExp := by
                  rw [← hPackEq]; exact hV'
                obtain ⟨cV, hEvV⟩ := hVSEv sEnv ρ hS
                have hVValEv := eval_sound_sem hDefValid hVEv hCtx.2.2.1 hEvV
                have hVUn := evalValSem_unrefineVal_base hVValEv
                  (BaseValEquiv.ofEquiv (SemTyEquiv.refl _)
                    (SemValEquiv.refl _ _))
                  (IsBaseTarget.baseView hNotBase0)
                obtain ⟨cOut, hCPred, _⟩ := space0_valRel_elim
                  hVExp.toEvalVal.2 hVUn.toEvalVal.2
                exact .sort (predOfVal_sound_sem hDefValid hPred hVExp
                  (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hVUn
                  (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hCPred)
                  (SortedCode.unpack_pack _)
              · have hPT := hPredEq _ _ _ hPred; subst hPT
                have hBaseSym :=
                  SemTyEquiv.symm (SortedCode.mkBaseOf_equiv hNon)
                let y' : SemVal (SemTy.ofSorted (SortedCode.s0 A').mkBaseOf) :=
                  hBaseSym.transport y
                have hEqProp := SortedCode.predOf_eqProp hNon
                  (SemValEquiv.symm hBaseSym (hBaseSym.transport_spec y))
                rw [space0_predOf_eq_of_base A' b0 hA'B] at hEqProp
                have hPackEq := SortedCode.pack_eq_of_equiv (by decide)
                  ((SemTyEquiv.prop_iff_eqProp (prog := prog)).mpr hEqProp)
                have hPropRaw : EvalValSem prog Δ lvl ρ .propTrue
                    (SemTy.sortTy .prop)
                    (SortedCode.prop ((SortedCode.s0 A0).predOf y)).pack
                    .propTrue := by
                  rw [← hPackEq]
                  exact EvalValSem.ofRaw .propTrue
                exact .sort hPropRaw (SortedCode.unpack_pack _)
            obtain ⟨pf, _⟩ := checkTerm_sem_sound hProg hDefValid hDefCov
              hCtxSp hBundle hRec hMaxP hChkP hPredSp hPredAll
              ⟨.prop, _, SemTyEquiv.refl _⟩
            let sv0 := SortedCode.mkRefineMk (.s0 A0) y pf.prop_holds
            let sv := (SemTyEquiv.symm hTA0).transport sv0
            refine ⟨sv, fun sEnv ρ hS => ?_⟩
            obtain ⟨cV, _, _, hRawV, hTv, hVv⟩ := hVSEv sEnv ρ hS
            exact ⟨cV, SEval.cast
              (SEval.ofRaw (.refineMk hRawV hTv hVv pf.prop_holds))
              (SemTyEquiv.symm hTA0)
              ((SemTyEquiv.symm hTA0).transport_spec sv0)⟩
      · -- `.propAndIntro lTerm rTerm`
        simp only [hTEq] at hMax hCheck ⊢
        unfold checkTerm at hCheck
        have hMaxL : termMaxSort lTerm ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
        have hMaxR : termMaxSort rTerm ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2
        split at hCheck
        · cases hCheck
        · cases expected with
          | propAnd p qCl =>
            dsimp only at hCheck
            obtain ⟨_, hChkL, h1⟩ := except_bind_ok hCheck
            obtain ⟨lVal, hLEv, h2⟩ := except_bind_ok h1
            obtain ⟨qTy, hQApp, hChkR⟩ := except_bind_ok h2
            cases hExpSp with | propAnd hPSp hClSp hQSp =>
            have hLValSp : ValSpaceLe 1 lvl lVal :=
              eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hMaxL)
                hLEv
            have hQTySp : ValSpaceLe 1 lvl qTy :=
              applyClosure_valSpaceLe hProg hClSp hQSp hLValSp hQApp
            obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
            obtain ⟨lp0, q0, _, hAndEq0, _⟩ :=
              evalTySem_inv_propAnd_app hDefValid (hExp sEnv0 ρ0 hS0)
            have hPropT : IsPropTy T :=
              ⟨SemProp.and lp0 q0, SemTyEquiv.symm hAndEq0⟩
            have hEach : ∀ sEnv ρ, S sEnv ρ →
                ∃ (sv : SemVal T) (c : CVal),
                  SEval prog Δ sEnv (.propAndIntro lTerm rTerm) T sv c := by
              intro sEnv ρ hS
              obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
              obtain ⟨lp, q, hLTy, hAndEq, hQAppSem⟩ :=
                evalTySem_inv_propAnd_app hDefValid (hExp sEnv ρ hS)
              have hBSing := CtxBundle.singleton hCtx
              have hLSing : ∀ s r, (s = sEnv ∧ r = ρ) →
                  EvalTySem prog Δ lvl r p (SemTy.prop lp) := by
                rintro _ _ ⟨rfl, rfl⟩; exact hLTy
              obtain ⟨svL, hLSEv⟩ := checkTerm_sem_sound hProg hDefValid hDefCov
                hCtxSp hBSing (hRec.singleton hS) hMaxL hChkL hPSp hLSing
                ⟨.prop, _, SemTyEquiv.refl _⟩
              obtain ⟨cL, hEvL⟩ := hLSEv sEnv ρ ⟨rfl, rfl⟩
              have hLVal := eval_sound_sem hDefValid hLEv hCtx.2.2.1 hEvL
              let a : (SemType.ofProp lp).Carrier :=
                ⟨svL.down.down.down.down.1, svL.down.down.down.down.2⟩
              have hSvLEq : svL = SemVal.ofPropCarrier a := rfl
              rw [hSvLEq] at hLVal hEvL
              have hQSing : ∀ s r, (s = sEnv ∧ r = ρ) →
                  EvalTySem prog Δ lvl r qTy (SemTy.prop (q a)) := by
                rintro _ _ ⟨rfl, rfl⟩; exact hQAppSem a hLVal hQApp
              obtain ⟨svR, hRSEv⟩ := checkTerm_sem_sound hProg hDefValid hDefCov
                hCtxSp hBSing (hRec.singleton hS) hMaxR hChkR hQTySp hQSing
                ⟨.prop, _, SemTyEquiv.refl _⟩
              obtain ⟨cR, hEvR⟩ := hRSEv sEnv ρ ⟨rfl, rfl⟩
              let b : (SemType.ofProp (q a)).Carrier :=
                ⟨svR.down.down.down.down.1, svR.down.down.down.down.2⟩
              have hSvREq : svR = SemVal.ofPropCarrier b := rfl
              rw [hSvREq] at hEvR
              obtain ⟨_, _, hRawL, hTl, hVl⟩ := hEvL
              obtain ⟨_, _, hRawR, hTr, hVr⟩ := hEvR
              let svAnd : SemVal (SemTy.prop (SemProp.and lp q)) :=
                SemVal.mkProp (prog := prog)
                  ⟨a, b.down.1⟩ ⟨.trueIntro, (SemProp.and lp q).trueRel⟩
              exact ⟨hAndEq.transport svAnd, .trueIntro, SEval.cast
                (SEval.ofRaw (.propAndIntro hRawL hTl hVl hRawR hTr hVr))
                hAndEq (hAndEq.transport_spec svAnd)⟩
            obtain ⟨sv0, _, _⟩ := hEach sEnv0 ρ0 hS0
            refine ⟨sv0, fun sEnv ρ hS => ?_⟩
            obtain ⟨sv, c, hEv⟩ := hEach sEnv ρ hS
            rw [hPropT.subsingleton sv sv0] at hEv
            exact ⟨c, hEv⟩
          | _ => cases hCheck
      · -- `.lift vTerm`
        simp only [hTEq] at hMax hCheck ⊢
        unfold checkTerm at hCheck
        have hMaxV : termMaxSort vTerm ≤ 2 := by simpa [termMaxSort] using hMax
        cases expected with
        | liftTy delta innerTy =>
          dsimp only at hCheck
          cases hExpSp with | liftTy hInSp =>
          obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
          obtain ⟨sA0, sO0, A0, hL0, _, _, hLiftEq0⟩ :=
            evalTySem_inv_liftTy (hExp sEnv0 ρ0 hS0)
          have hInAll : ∀ sEnv ρ, S sEnv ρ →
            EvalTySem prog Δ lvl ρ innerTy (SemTy.ofSorted A0) := by
            intro sEnv ρ hS
            obtain ⟨_, _, A, _, _, hIn, hLiftEq⟩ :=
              evalTySem_inv_liftTy (hExp sEnv ρ hS)
            have hInEq := SortedCode.mkLift_equiv_inv
              (SemTyEquiv.trans hLiftEq0 (SemTyEquiv.symm hLiftEq))
            exact .sort hIn (SemTyEquiv.trans (SortedCode.unpack_pack A)
              (SemTyEquiv.symm hInEq))
          obtain ⟨va0, hSEvV⟩ :=
            checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec
            hMaxV hCheck hInSp hInAll ⟨sA0, A0, SemTyEquiv.refl _⟩
          let x0 := SortedCode.mkLift_up delta hL0 va0
          let sv := hLiftEq0.transport x0
          refine ⟨sv, fun sEnv ρ hS => ?_⟩
          obtain ⟨cA, _, _, hRawV, hTv, hVv⟩ := hSEvV sEnv ρ hS
          exact ⟨.lift cA,
            SEval.cast (SEval.ofRaw (.lift (hLift :=
              hL0) hRawV hTv hVv)) hLiftEq0 (hLiftEq0.transport_spec x0)⟩
        | _ => cases hCheck
    · -- Fallback: infer + conv
      rw [checkTerm_fallback
        (fun b h => hSpecial (Or.inl ⟨b, h⟩))
        (fun m ty v b h => hSpecial (Or.inr (Or.inl ⟨m, ty, v, b, h⟩)))
        (fun es h => hSpecial (Or.inr (Or.inr (Or.inl ⟨es, h⟩))))
        (fun v p h => hSpecial (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, p, h⟩)))))
        (fun l r h => hSpecial (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, r,
          h⟩))))))
        (fun v h => hSpecial (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v,
          h⟩))))))] at hCheck
      obtain ⟨actual, hInf, h1⟩ := except_bind_ok hCheck
      obtain ⟨ok, hConv, h2⟩ := except_bind_ok h1
      cases ok
      · cases h2
      · obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
        obtain ⟨_, hCtx0⟩ := hBundle.2 sEnv0 ρ0 hS0
        rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec
          hMax hInf with
          rfl | hP | ⟨TAct, svAct, hActSem, _, hActSEv⟩
        · have hExpCap := conv_cap_right_inv hConv
          rw [hExpCap] at hExp
          exact False.elim (evalTySem_not_cap (hExp sEnv0 ρ0 hS0))
        · obtain ⟨TAct0, svAct0, _, hProp0, hAct0, _⟩ := hP sEnv0 ρ0 hS0
          have hEq0 : SemTyEquiv T TAct0 :=
            conv_sound_ty hDefValid hCtx0.2.2.2.1.toSEnvValid hConv
              (hExp sEnv0 ρ0 hS0) hAct0
          have hPropT : IsPropTy T := hProp0.of_equiv (SemTyEquiv.symm hEq0)
          let sv0 := (SemTyEquiv.symm hEq0).transport svAct0
          refine ⟨sv0, fun sEnv ρ hS => ?_⟩
          obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
          obtain ⟨TAct, svAct, cAct, _, hAct, hEvAct⟩ := hP sEnv ρ hS
          have hEq :=
            conv_sound_ty hDefValid hCtx.2.2.2.1.toSEnvValid hConv
              (hExp sEnv ρ hS) hAct
          have hEqSym := SemTyEquiv.symm hEq
          have hEv := SEval.cast hEvAct hEqSym (hEqSym.transport_spec svAct)
          rw [hPropT.subsingleton (hEqSym.transport svAct) sv0] at hEv
          exact ⟨cAct, hEv⟩
        · have hEq : SemTyEquiv T TAct :=
            conv_sound_ty hDefValid hCtx0.2.2.2.1.toSEnvValid hConv
              (hExp sEnv0 ρ0 hS0) (hActSem sEnv0 ρ0 hS0)
          have hEqSym := SemTyEquiv.symm hEq
          let sv := hEqSym.transport svAct
          refine ⟨sv, fun sEnv ρ hS => ?_⟩
          obtain ⟨cAct, hEvAct⟩ := hActSEv sEnv ρ hS
          exact ⟨cAct, SEval.cast hEvAct hEqSym (hEqSym.transport_spec svAct)⟩
  termination_by (termSize t, (1 : Nat))
  decreasing_by
    all_goals
      (try rw [hTEq])
      (try dsimp only [termSize, termListSize])
      simp_wf
      try omega

  private theorem checkRecArgs_sem_sound {fuel : Nat} {prog : CProgram}
      {bound : Nat} {Δ : DefTable prog}
      (hProg : progSpaceBounded 2 prog = true)
      (hDefValid : DefTableValid prog Δ)
      (hDefCov : DefTableCovers prog bound Δ)
      {selfRec : Option SelfRecInfo}
      {stage : CheckStage} {lvl : Nat} {ctx : CheckCtx}
      {vs : List (Σ T : SemTy prog, SemVal T)}
      {S : List (SemEntry prog) → (Nat → SemEntry prog) → Prop}
      (hCtxSp : CtxSpaceLe lvl ctx)
      (hBundle : CtxBundle prog Δ lvl ctx vs S)
      (hRec : SelfRecValid prog Δ lvl S selfRec)
      {s : TySort} {params : List CParam}
      {tel : RecTel prog params.length s} {retTy : Term}
      {sPrefFun : List (SemEntry prog) → (Nat → SemEntry prog) →
        List (SemEntry prog)}
      {argEnv : List Val} {args : List Term} {resEnv : List Val}
      (hPsMax : ∀ p ∈ params, termMaxSort p.ty ≤ 2)
      (hMaxArgs : termMaxSortList args ≤ 2)
      (hArgSp : ValListSpaceLe 1 lvl argEnv)
      (hPrefEnv : ∀ sEnv ρ, S sEnv ρ →
        EvalValListSem prog Δ lvl ρ argEnv (sPrefFun sEnv ρ))
      (hPrefSpecs : ∀ sEnv ρ, S sEnv ρ →
        RecTelSpecs prog Δ tel params retTy (sPrefFun sEnv ρ))
      (hChk : checkRecArgs fuel prog bound selfRec stage ctx argEnv params
        args = .ok resEnv) :
      ∃ (ret : SortedCode prog .s0) (vsTail : List (Σ T : SemTy prog,
        SemVal T)),
        RecTelValMatch prog tel vsTail ret ∧
        args.length = params.length ∧
        (∀ sEnv ρ, S sEnv ρ →
          ∃ sArgsTail,
            semEnvVals sArgsTail = vsTail ∧
            SEvalList prog Δ sEnv args sArgsTail ∧
            EvalValListSem prog Δ lvl ρ resEnv
              (sArgsTail.reverse ++ sPrefFun sEnv ρ) ∧
            ∃ cR, SEval prog Δ (sArgsTail.reverse ++ sPrefFun sEnv ρ)
              retTy (SemTy.sortTy .s0) ret.pack cR) := by
    match params, args with
    | [], [] =>
      unfold checkRecArgs at hChk
      simp only [Except.ok.injEq] at hChk; subst hChk
      cases tel with
      | nil ret =>
        refine ⟨ret, [], .nil ret, rfl, fun sEnv ρ hS => ?_⟩
        obtain ⟨cR, hEvRet⟩ := (hPrefSpecs sEnv ρ hS).uncons
        exact ⟨[], rfl, .nil, hPrefEnv sEnv ρ hS, cR, hEvRet⟩
    | [], _ :: _ => simp [checkRecArgs] at hChk
    | _ :: _, [] => simp [checkRecArgs] at hChk
    | p :: ps, a :: as =>
      have _hAPos : 0 < termSize a := termSize_pos a
      unfold checkRecArgs at hChk; dsimp only at hChk
      obtain ⟨pTy, hPTyEv, h1⟩ := except_bind_ok hChk
      obtain ⟨_, hChkA, h2⟩ := except_bind_ok h1
      obtain ⟨argVal, hArgEv, hRestChk⟩ := except_bind_ok h2
      have hMaxA : termMaxSort a ≤ 2 := by
        simp [termMaxSortList, Nat.max_le] at hMaxArgs; exact hMaxArgs.1
      have hMaxAs : termMaxSortList as ≤ 2 := by
        simp [termMaxSortList, Nat.max_le] at hMaxArgs; exact hMaxArgs.2
      have hMaxPTy : termMaxSort p.ty ≤ 2 := hPsMax p (List.mem_cons_self ..)
      have hPsMax' : ∀ q ∈ ps, termMaxSort q.ty ≤ 2 :=
        fun q hq => hPsMax q (List.mem_cons_of_mem _ hq)
      cases tel with
      | pi A rest =>
        have hPTySp : ValSpaceLe 1 lvl pTy :=
          eval_valSpaceLe hProg hArgSp (termSpaceLe_of_maxSort hMaxPTy) hPTyEv
        have hExpA : ∀ sEnv ρ, S sEnv ρ →
            EvalTySem prog Δ lvl ρ pTy (SemTy.ofSorted A) := by
          intro sEnv ρ hS
          obtain ⟨⟨cD, hEvD⟩, _⟩ := (hPrefSpecs sEnv ρ hS).uncons
          exact .sort (eval_sound_sem hDefValid hPTyEv (hPrefEnv sEnv ρ hS)
            hEvD) (SortedCode.unpack_pack A)
        obtain ⟨svA, hASEv⟩ := checkTerm_sem_sound hProg hDefValid hDefCov
          hCtxSp hBundle hRec hMaxA hChkA hPTySp hExpA
          ⟨_, A, SemTyEquiv.refl _⟩
        have hArgSp' : ValListSpaceLe 1 lvl (argVal :: argEnv) :=
          .cons (eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hMaxA)
            hArgEv) hArgSp
        let sPref' : List (SemEntry prog) → (Nat → SemEntry prog) →
            List (SemEntry prog) := fun sEnv ρ =>
          @dite _ (S sEnv ρ) (Classical.propDecidable _)
            (fun hS =>
              let cA := Classical.choose (hASEv sEnv ρ hS)
              let hEvA := Classical.choose_spec (hASEv sEnv ρ hS)
              ⟨SemTy.ofSorted A, svA, cA, hEvA.toRel⟩ :: sPrefFun sEnv ρ)
            (fun _ => [])
        have hSPrefEq : ∀ sEnv ρ (hS : S sEnv ρ),
            sPref' sEnv ρ =
              ⟨SemTy.ofSorted A, svA, Classical.choose (hASEv sEnv ρ hS),
                (Classical.choose_spec (hASEv sEnv ρ hS)).toRel⟩ ::
                sPrefFun sEnv ρ := by
          intro sEnv ρ hS
          simp only [sPref']
          split
          · rfl
          · next hNot => exact False.elim (hNot hS)
        have hPrefEnv' : ∀ sEnv ρ, S sEnv ρ →
            EvalValListSem prog Δ lvl ρ (argVal :: argEnv) (sPref' sEnv ρ) := by
          intro sEnv ρ hS
          rw [hSPrefEq sEnv ρ hS]
          have hEvA := Classical.choose_spec (hASEv sEnv ρ hS)
          obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
          exact EvalValListSem.consSem
            (eval_sound_sem hDefValid hArgEv hCtx.2.2.1 hEvA) hEvA.toRel
            (hPrefEnv sEnv ρ hS)
        have hPrefSpecs' : ∀ sEnv ρ, S sEnv ρ →
            RecTelSpecs prog Δ (rest svA) ps retTy (sPref' sEnv ρ) := by
          intro sEnv ρ hS
          rw [hSPrefEq sEnv ρ hS]
          have hEvA := Classical.choose_spec (hASEv sEnv ρ hS)
          exact (hPrefSpecs sEnv ρ hS).uncons.2 svA _ hEvA.toRel
        obtain ⟨ret, vsTail, hMatchTail, hLenTail, hRestAll⟩ :=
          checkRecArgs_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRec
            hPsMax' hMaxAs hArgSp' hPrefEnv' hPrefSpecs' hRestChk
        refine ⟨ret, ⟨SemTy.ofSorted A, svA⟩ :: vsTail, .cons hMatchTail,
          by simp [hLenTail], fun sEnv ρ hS => ?_⟩
        obtain ⟨sArgsTail, hSemTail, hEvTail, hResEnv, cR, hEvRet⟩ :=
          hRestAll sEnv ρ hS
        rw [hSPrefEq sEnv ρ hS] at hResEnv hEvRet
        have hEvA := Classical.choose_spec (hASEv sEnv ρ hS)
        have hRelA := hEvA.toRel
        obtain ⟨_, _, hRawA, hTa, hVa⟩ := hEvA
        let eA : SemEntry prog :=
          ⟨SemTy.ofSorted A, svA, Classical.choose (hASEv sEnv ρ hS), hRelA⟩
        refine ⟨eA :: sArgsTail,
          by
            rw [show semEnvVals (eA :: sArgsTail) =
              ⟨SemTy.ofSorted A, svA⟩ :: semEnvVals sArgsTail from rfl,
              hSemTail],
          .cons hRawA hTa hVa hEvTail, ?_, cR, ?_⟩
        · simpa [eA, List.reverse_cons, List.append_assoc] using hResEnv
        · simpa [eA, List.reverse_cons, List.append_assoc] using hEvRet
  termination_by (termListSize args, (3 : Nat))
  decreasing_by
    all_goals
      (try dsimp only [termListSize])
      (try have _hPos : 0 < termSize a := termSize_pos a)
      simp_wf
      try omega
end

/-! ## Program-Level Soundness and End-to-End Trap-Freedom -/

private def natToTySort (n : Nat) : TySort :=
  match n with
  | 0 => .s0
  | 1 => .s1
  | _ => .s2

private theorem natToTySort_spec {n : Nat} (h : n ≤ 2) :
    natToTySort n ≠ .prop ∧ (natToTySort n).toNat = n := by
  match n with
  | 0 => exact ⟨by decide, rfl⟩
  | 1 => exact ⟨by decide, rfl⟩
  | 2 => exact ⟨by decide, rfl⟩
  | _ + 3 => omega

private def defPiSort (fuel : Nat) (prog : CProgram) (bound : Nat)
    (retSort : TySort) (ctx : CheckCtx) : List CParam → TySort
  | [] => retSort
  | p :: ps =>
    match inferTerm fuel prog bound none .erased false ctx p.ty with
    | .ok (.space n) =>
      match eval fuel prog ctx.env p.ty with
      | .ok tyVal =>
        TySort.piSort (natToTySort n)
          (defPiSort fuel prog bound retSort
            (ctx.pushFresh p.mult tyVal false) ps)
      | .error _ => retSort
    | .ok .prop =>
      match eval fuel prog ctx.env p.ty with
      | .ok tyVal =>
        TySort.piSort .prop
          (defPiSort fuel prog bound retSort
            (ctx.pushFresh .zero tyVal false) ps)
      | .error _ => retSort
    | _ => retSort

private theorem checkParams_sem_sound {fuel : Nat} {prog : CProgram} {bound :
    Nat}
    {Δ : DefTable prog}
    (hProg : progSpaceBounded 2 prog = true)
    (hDefValid : DefTableValid prog Δ)
    (hDefCov : DefTableCovers prog bound Δ)
    {params : List CParam} {retTy body : Term} {retSort : TySort} :
    ∀ {lvl : Nat} {ctx ctxEnd : CheckCtx}
      {vs : List (Σ T : SemTy prog, SemVal T)}
      {S : List (SemEntry prog) → (Nat → SemEntry prog) → Prop},
    CtxSpaceLe lvl ctx →
    CtxBundle prog Δ lvl ctx vs S →
    (∀ p ∈ params, termMaxSort p.ty ≤ 2) →
    termMaxSort retTy ≤ 2 →
    termMaxSort body ≤ 2 →
    checkParams fuel prog bound .pure ctx params = .ok ctxEnd →
    ((retSort = .s1 ∧ retTy = .space 0 ∧
        checkTerm fuel prog bound none .erased false ctxEnd body (.space 0) =
          .ok ()) ∨
      (retSort = .s0 ∧
        inferTerm fuel prog bound none .erased false ctxEnd retTy =
          .ok (.space 0) ∧
        ∃ retVal, eval fuel prog ctxEnd.env retTy = .ok retVal ∧
          checkTerm fuel prog bound none .runtime false ctxEnd body retVal =
            .ok ())) →
    ∃ (code : SortedCode prog (defPiSort fuel prog bound retSort ctx params))
      (sv : SemVal (SemTy.ofSorted code)),
      (∀ sEnv ρ, S sEnv ρ → ∃ cTy,
        SEval prog Δ sEnv (buildDefPi .pure params retTy)
          (SemTy.sortTy (defPiSort fuel prog bound retSort ctx params))
            code.pack cTy) ∧
      (∀ sEnv ρ, S sEnv ρ → ∃ cB,
        SEval prog Δ sEnv (wrapLams params.length body) (SemTy.ofSorted code) sv
          cB) := by
  induction params with
  | nil =>
    intro lvl ctx ctxEnd vs S hCtxSp hBundle _ hRetMax hBodyMax hPs hRetBody
    simp only [checkParams, Except.ok.injEq] at hPs; subst hPs
    simp only [defPiSort, buildDefPi, List.length_nil, wrapLams]
    obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
    rcases hRetBody with ⟨rfl, rfl, hBodyChk⟩ |
        ⟨rfl, hRetInf, retVal, hRetEv, hBodyChk⟩
    · have hRetValSp : ValSpaceLe 1 lvl (.space 0) :=
        ValSpaceLe.space (by decide)
      have hRetTySem : ∀ sEnv ρ, S sEnv ρ →
          EvalTySem prog Δ lvl ρ (.space 0)
            (SemTy.ofSorted (sortedSpace0 prog)) :=
        fun _ _ _ => evalTySem_space_of_sort (s := .s0) (by decide)
      obtain ⟨sv, hBodySEv⟩ :=
        checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
        (selfRec := none) trivial hBodyMax hBodyChk hRetValSp hRetTySem
        ⟨.s1, sortedSpace0 prog, SemTyEquiv.refl _⟩
      exact ⟨sortedSpace0 prog, sv,
        fun sEnv _ _ => ⟨.space 0, SEval.ofRaw (.space0 sEnv)⟩, hBodySEv⟩
    · rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
        (selfRec := none) trivial hRetMax hRetInf with
        hCap | hP | ⟨TR, svR, hTRSem, _, hRSEv⟩
      · cases hCap
      · obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv0 ρ0 hS0
        exact False.elim (not_isPropTy_of_evalTySem_space hTy0 hProp0)
      · have hSortEq :=
          sortTy_eq_of_space (s := .s0) (by decide) rfl (hTRSem sEnv0 ρ0 hS0)
        let qR := hSortEq.transport svR
        have hQR : SemValEquiv TR (SemTy.sortTy .s0) svR qR :=
          hSortEq.transport_spec svR
        let code := SortedCode.unpack .s0 qR
        have hRetValSp : ValSpaceLe 1 lvl retVal :=
          eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hRetMax) hRetEv
        have hRetTySem : ∀ sEnv ρ, S sEnv ρ →
          EvalTySem prog Δ lvl ρ retVal (SemTy.ofSorted code) := by
          intro sEnv ρ hS
          obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
          obtain ⟨cR, hEvR⟩ := hRSEv sEnv ρ hS
          exact .sort (eval_sound_sem hDefValid hRetEv hCtx.2.2.1 (SEval.cast
            hEvR hSortEq hQR))
            (SemTyEquiv.refl _)
        obtain ⟨sv, hBodySEv⟩ :=
          checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
          (selfRec := none) trivial hBodyMax hBodyChk hRetValSp hRetTySem
          ⟨.s0, code, SemTyEquiv.refl _⟩
        refine ⟨code, sv, fun sEnv ρ hS => ?_, hBodySEv⟩
        obtain ⟨cR, hEvR⟩ := hRSEv sEnv ρ hS
        rw [SortedCode.pack_unpack]
        exact ⟨cR, SEval.cast hEvR hSortEq hQR⟩
  | cons p ps ih =>
    intro lvl ctx ctxEnd vs S hCtxSp hBundle hPsMax hRetMax hBodyMax hPs
      hRetBody
    unfold checkParams at hPs; dsimp only at hPs
    obtain ⟨pSort, hPInf, h1⟩ := except_bind_ok hPs
    have hPMax : termMaxSort p.ty ≤ 2 := hPsMax p (List.mem_cons_self ..)
    have hPsMax' : ∀ q ∈ ps, termMaxSort q.ty ≤ 2 :=
      fun q hq => hPsMax q (List.mem_cons_of_mem _ hq)
    obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
    cases pSort with
    | space n =>
      dsimp only at h1; split at h1
      · cases h1
      · obtain ⟨tyVal, hTyEv, hPs'⟩ := except_bind_ok h1
        have hnLe : n ≤ 2 :=
          Nat.le_trans ((inferTerm_space_bound hProg (selfRec := none) trivial
            hCtxSp hPMax hPInf).1 n rfl) hPMax
        obtain ⟨hANe, hANat⟩ := natToTySort_spec hnLe
        rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
          (selfRec := none) trivial hPMax hPInf with
          hCap | hP | ⟨TD, svD, hTDSem, _, hDSEv⟩
        · cases hCap
        · obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv0 ρ0 hS0
          exact False.elim (not_isPropTy_of_evalTySem_space hTy0 hProp0)
        · have hSortEq := sortTy_eq_of_space hANe hANat (hTDSem sEnv0 ρ0 hS0)
          let qA := hSortEq.transport svD
          have hQA : SemValEquiv TD (SemTy.sortTy (natToTySort n)) svD qA :=
            hSortEq.transport_spec svD
          let A := SortedCode.unpack (natToTySort n) qA
          have hDomSEv : ∀ sEnv ρ, S sEnv ρ →
              ∃ cD,
                SEval prog Δ sEnv p.ty (SemTy.sortTy (natToTySort n)) A.pack
                cD := by
            intro sEnv ρ hS
            obtain ⟨cD, hEvD⟩ := hDSEv sEnv ρ hS
            rw [SortedCode.pack_unpack]
            exact ⟨cD, SEval.cast hEvD hSortEq hQA⟩
          have hTyVSp : ValSpaceLe 1 lvl tyVal :=
            eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hPMax) hTyEv
          have hDomTySem : ∀ sEnv ρ, S sEnv ρ →
            EvalTySem prog Δ lvl ρ tyVal (SemTy.ofSorted A) := by
            intro sEnv ρ hS
            obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
            obtain ⟨cD, hEvD⟩ := hDomSEv sEnv ρ hS
            exact .sort (eval_sound_sem hDefValid hTyEv hCtx.2.2.1 hEvD)
              (SortedCode.unpack_pack A)
          let sB :=
            defPiSort fuel prog bound retSort
              (ctx.pushFresh p.mult tyVal false) ps
          have hDefSortEq :
              defPiSort fuel prog bound retSort ctx (p :: ps) =
              TySort.piSort (natToTySort n) sB := by
            simp [defPiSort, hPInf, hTyEv, sB]
          have hStep : ∀ a : SemVal (SemTy.ofSorted A),
              ∃ (B : SortedCode prog sB) (bV : SemVal (SemTy.ofSorted B)),
                (∀ sEnv ρ cA (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
                  S sEnv ρ →
                  ∃ cCod, SEval prog Δ (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv)
                    (buildDefPi .pure ps retTy) (SemTy.sortTy sB) B.pack cCod) ∧
                (∀ sEnv ρ cA (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
                  S sEnv ρ →
                  ∃ cB, SEval prog Δ (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv)
                    (wrapLams ps.length body) (SemTy.ofSorted B) bV cB) := by
            intro a
            have hB' := hBundle.pushFresh (mult := p.mult) hDomTySem a
            obtain ⟨B, bV, hTyB, hBodyB⟩ :=
              ih (hCtxSp.pushFresh hBundle.lvl_eq hTyVSp) hB' hPsMax' hRetMax
                hBodyMax hPs' hRetBody
            exact ⟨B, bV,
              fun sEnv ρ cA hRel hS => hTyB _ _ ⟨sEnv, ρ, cA, hRel, rfl, rfl,
                hS⟩,
              fun sEnv ρ cA hRel hS => hBodyB _ _ ⟨sEnv, ρ, cA, hRel, rfl, rfl,
                hS⟩⟩
          let B : SemVal (SemTy.ofSorted A) → SortedCode prog sB :=
            fun a => Classical.choose (hStep a)
          let bVal : (a : SemVal (SemTy.ofSorted A)) →
            SemVal (SemTy.ofSorted (B a)) :=
            fun a => Classical.choose (Classical.choose_spec (hStep a))
          have hBSpec := fun a =>
            Classical.choose_spec (Classical.choose_spec (hStep a))
          obtain ⟨f, hLam⟩ := seval_lam_of_body hBundle.1 bVal
            (fun sEnv ρ hS a cA hRel => (hBSpec a).2 sEnv ρ cA hRel hS)
          rw [hDefSortEq]
          refine ⟨SortedCode.mkPi A B, f, fun sEnv ρ hS => ?_, fun sEnv ρ hS =>
            ?_⟩
          · obtain ⟨cD, hEvD⟩ := hDomSEv sEnv ρ hS
            exact seval_pi_of_body hEvD (fun a cA hRel =>
              (hBSpec a).1 sEnv ρ cA hRel hS)
          · simpa [List.length_cons, wrapLams] using hLam sEnv ρ hS
    | prop =>
      dsimp only at h1; split at h1
      · cases h1
      · obtain ⟨tyVal, hTyEv, hPs'⟩ := except_bind_ok h1
        rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
          (selfRec := none) trivial hPMax hPInf with
          hCap | hP | ⟨TD, svD, hTDSem, _, hDSEv⟩
        · cases hCap
        · obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv0 ρ0 hS0
          exact False.elim (not_isPropTy_of_evalTySem_prop hTy0 hProp0)
        · have hSortEq : SemTyEquiv TD (SemTy.sortTy .prop) :=
            SemTyEquiv.symm (evalTySem_inv_base.2.2.2.2 (hTDSem sEnv0 ρ0 hS0))
          let qA := hSortEq.transport svD
          have hQA : SemValEquiv TD (SemTy.sortTy .prop) svD qA :=
            hSortEq.transport_spec svD
          let A := SortedCode.unpack .prop qA
          have hDomSEv : ∀ sEnv ρ, S sEnv ρ →
              ∃ cD, SEval prog Δ sEnv p.ty (SemTy.sortTy .prop) A.pack cD := by
            intro sEnv ρ hS
            obtain ⟨cD, hEvD⟩ := hDSEv sEnv ρ hS
            rw [SortedCode.pack_unpack]
            exact ⟨cD, SEval.cast hEvD hSortEq hQA⟩
          have hTyVSp : ValSpaceLe 1 lvl tyVal :=
            eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hPMax) hTyEv
          have hDomTySem : ∀ sEnv ρ, S sEnv ρ →
            EvalTySem prog Δ lvl ρ tyVal (SemTy.ofSorted A) := by
            intro sEnv ρ hS
            obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
            obtain ⟨cD, hEvD⟩ := hDomSEv sEnv ρ hS
            exact .sort (eval_sound_sem hDefValid hTyEv hCtx.2.2.1 hEvD)
              (SortedCode.unpack_pack A)
          let sB :=
            defPiSort fuel prog bound retSort
              (ctx.pushFresh .zero tyVal false) ps
          have hDefSortEq :
              defPiSort fuel prog bound retSort ctx (p :: ps) =
              TySort.piSort .prop sB := by
            simp [defPiSort, hPInf, hTyEv, sB]
          have hStep : ∀ a : SemVal (SemTy.ofSorted A),
              ∃ (B : SortedCode prog sB) (bV : SemVal (SemTy.ofSorted B)),
                (∀ sEnv ρ cA (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
                  S sEnv ρ →
                  ∃ cCod, SEval prog Δ (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv)
                    (buildDefPi .pure ps retTy) (SemTy.sortTy sB) B.pack cCod) ∧
                (∀ sEnv ρ cA (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
                  S sEnv ρ →
                  ∃ cB, SEval prog Δ (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv)
                    (wrapLams ps.length body) (SemTy.ofSorted B) bV cB) := by
            intro a
            have hB' := hBundle.pushFresh (mult := .zero) hDomTySem a
            obtain ⟨B, bV, hTyB, hBodyB⟩ :=
              ih (hCtxSp.pushFresh hBundle.lvl_eq hTyVSp) hB' hPsMax' hRetMax
                hBodyMax hPs' hRetBody
            exact ⟨B, bV,
              fun sEnv ρ cA hRel hS => hTyB _ _ ⟨sEnv, ρ, cA, hRel, rfl, rfl,
                hS⟩,
              fun sEnv ρ cA hRel hS => hBodyB _ _ ⟨sEnv, ρ, cA, hRel, rfl, rfl,
                hS⟩⟩
          let B : SemVal (SemTy.ofSorted A) → SortedCode prog sB :=
            fun a => Classical.choose (hStep a)
          let bVal : (a : SemVal (SemTy.ofSorted A)) →
            SemVal (SemTy.ofSorted (B a)) :=
            fun a => Classical.choose (Classical.choose_spec (hStep a))
          have hBSpec := fun a =>
            Classical.choose_spec (Classical.choose_spec (hStep a))
          obtain ⟨f, hLam⟩ := seval_lam_of_body hBundle.1 bVal
            (fun sEnv ρ hS a cA hRel => (hBSpec a).2 sEnv ρ cA hRel hS)
          rw [hDefSortEq]
          refine ⟨SortedCode.mkPi A B, f, fun sEnv ρ hS => ?_, fun sEnv ρ hS =>
            ?_⟩
          · obtain ⟨cD, hEvD⟩ := hDomSEv sEnv ρ hS
            exact seval_pi_of_body hEvD (fun a cA hRel =>
              (hBSpec a).1 sEnv ρ cA hRel hS)
          · simpa [List.length_cons, wrapLams] using hLam sEnv ρ hS
    | cap =>
      have hNe : (PiKind.pure != PiKind.cap) = true := rfl
      simp [hNe] at h1
    | _ => cases h1

private theorem DefTableValid.withRec {prog : CProgram} {Δ : DefTable prog}
    (hValid : DefTableValid prog Δ) (hRecNone : Δ.recHyp = none)
    (r : SelfRecSem prog) (hNone : Δ.defs r.defId = none)
    (hTySEv : ∃ cTy, SEval prog Δ [] (buildDefPi .pure r.d.params r.d.retTy)
      (SemTy.sortTy r.piSort) r.tel.toSortedCode.pack cTy) :
    DefTableValid prog (Δ.withRec r) := by
  have hExt := DefTableExtends.withRec hRecNone r
  refine ⟨fun id e hDel => ?_, fun r' hRec => ?_⟩
  · obtain ⟨d0, hD0, hP0, hB0, st0, tySv0, tyC0, hTy0, hEq0⟩ :=
      hValid.1 id e hDel
    exact ⟨d0, hD0, hP0, SEval.mono hExt hB0,
      ⟨st0, tySv0, tyC0, SEval.mono hExt hTy0, hEq0⟩⟩
  · simp only [DefTable.withRec, Option.some.injEq] at hRec
    subst hRec
    refine ⟨hNone, ?_⟩
    obtain ⟨cTy, hTy⟩ := hTySEv
    exact ⟨cTy, SEval.mono hExt hTy⟩

private def RecTelFunRel {prog : CProgram} :
    {n : Nat} → {s : TySort} → (tel : RecTel prog n s) →
    SemVal (SemTy.ofSorted tel.toSortedCode) →
    ((vsTail : List (Σ T : SemTy prog, SemVal T)) →
      (ret : SortedCode prog .s0) → RecTelValMatch prog tel vsTail ret →
      SemVal (SemTy.ofSorted ret)) → Prop
  | _, _, .nil ret, f, fRet => f = fRet [] ret (.nil ret)
  | _, _, .pi A rest, f, fRet =>
    ∀ a : SemVal (SemTy.ofSorted A),
      RecTelFunRel (rest a) (SortedCode.mkPi_app f a)
        (fun vsTail ret hM =>
          fRet (⟨SemTy.ofSorted A, a⟩ :: vsTail) ret (.cons hM))

private theorem recTel_wrapLams_ceval {prog : CProgram} :
    ∀ {n : Nat} {s : TySort} (tel : RecTel prog n s)
      {S : List (SemEntry prog) → Prop} (_ : ∃ sEnv, S sEnv)
      {body : Term}
      (fRet : (vsTail : List (Σ T : SemTy prog, SemVal T)) →
        (ret : SortedCode prog .s0) → RecTelValMatch prog tel vsTail ret →
        SemVal (SemTy.ofSorted ret)),
      (∀ sEnv, S sEnv →
        ∀ (sArgsTail : List (SemEntry prog)) (ret : SortedCode prog .s0)
          (hM : RecTelValMatch prog tel (semEnvVals sArgsTail) ret),
          ∃ cRes,
            CEval prog (semEnvCvals (sArgsTail.reverse ++ sEnv)) body cRes ∧
            (SemTy.ofSorted ret).toSemType.valRel cRes
              (fRet (semEnvVals sArgsTail) ret hM)) →
      ∃ f : SemVal (SemTy.ofSorted tel.toSortedCode),
        RecTelFunRel tel f fRet ∧
        ∀ sEnv, S sEnv →
          ∃ cB,
            CEval prog (semEnvCvals sEnv) (wrapLams n body) cB ∧
            (SemTy.ofSorted tel.toSortedCode).toSemType.valRel cB f ∧
            ∀ (sArgsTail : List (SemEntry prog)) (ret : SortedCode prog .s0)
              (hM : RecTelValMatch prog tel (semEnvVals sArgsTail) ret)
              (cRes : CVal),
              CEval prog (semEnvCvals (sArgsTail.reverse ++ sEnv)) body cRes →
              ApplySemList prog (SemTy.ofSorted tel.toSortedCode) f cB
                sArgsTail (SemTy.ofSorted ret)
                (fRet (semEnvVals sArgsTail) ret hM) cRes
  | 0, .s0, .nil ret, S, _, body, fRet, hBody => by
    refine ⟨fRet [] ret (.nil ret), rfl, fun sEnv hS => ?_⟩
    obtain ⟨cB, hCEvB, hRelB⟩ := hBody sEnv hS [] ret (.nil ret)
    refine ⟨cB, hCEvB, hRelB, fun sArgsTail ret' hM cRes hCEv => ?_⟩
    cases sArgsTail with
    | nil =>
      obtain ⟨_, hRetEq⟩ := hM.uncons
      subst hRetEq
      have hEq := CEval_det hCEv hCEvB
      subst hEq
      exact .nil _ _
    | cons _ _ =>
      obtain ⟨hEmp, _⟩ := hM.uncons
      simp [semEnvVals] at hEmp
  | n' + 1, _, .pi A rest, S, hNonEmpty, body, fRet, hBody => by
    have hStep : ∀ a : SemVal (SemTy.ofSorted A),
        ∃ bVal : SemVal (SemTy.ofSorted (rest a).toSortedCode),
          RecTelFunRel (rest a) bVal (fun vsTail ret hM =>
            fRet (⟨SemTy.ofSorted A, a⟩ :: vsTail) ret (.cons hM)) ∧
          ∀ sEnv cA (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
            S sEnv →
            ∃ cMid,
              CEval prog (semEnvCvals (⟨SemTy.ofSorted A, a, cA, hRel⟩ ::
                sEnv)) (wrapLams n' body) cMid ∧
              (SemTy.ofSorted (rest a).toSortedCode).toSemType.valRel cMid
                bVal ∧
              ∀ (sArgsRest : List (SemEntry prog)) (ret : SortedCode prog .s0)
                (hM : RecTelValMatch prog (rest a) (semEnvVals sArgsRest) ret)
                (cRes : CVal),
                CEval prog (semEnvCvals (sArgsRest.reverse ++
                  (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv))) body cRes →
                ApplySemList prog (SemTy.ofSorted (rest a).toSortedCode)
                  bVal cMid sArgsRest (SemTy.ofSorted ret)
                  (fRet (⟨SemTy.ofSorted A, a⟩ :: semEnvVals sArgsRest) ret
                    (.cons hM)) cRes := by
      intro a
      let S_a : List (SemEntry prog) → Prop := fun sEnv' =>
        ∃ (sEnv : List (SemEntry prog)) (cA : CVal)
          (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
          sEnv' = ⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv ∧ S sEnv
      have hNE_a : ∃ sEnv', S_a sEnv' := by
        obtain ⟨sEnv0, hS0⟩ := hNonEmpty
        obtain ⟨cA0, hRel0⟩ := (SemTy.ofSorted A).toSemType.realized a
        exact ⟨_, sEnv0, cA0, hRel0, rfl, hS0⟩
      obtain ⟨bVal, hFun_a, hSpec_a⟩ :=
        recTel_wrapLams_ceval (rest a) hNE_a (body := body)
          (fun vsTail ret hM =>
            fRet (⟨SemTy.ofSorted A, a⟩ :: vsTail) ret (.cons hM))
          (fun sEnv' ⟨sEnv, cA, hRel, hEqS, hS⟩ sArgsRest ret hM => by
            subst hEqS
            have hM' : RecTelValMatch prog (.pi A rest)
                (semEnvVals (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sArgsRest))
                ret :=
              .cons hM
            obtain ⟨cRes, hCEv, hValR⟩ :=
              hBody sEnv hS (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sArgsRest)
                ret hM'
            refine ⟨cRes, ?_, hValR⟩
            simpa [semEnvCvals, List.reverse_cons, List.append_assoc] using
              hCEv)
      refine ⟨bVal, hFun_a, fun sEnv cA hRel hS => ?_⟩
      exact hSpec_a (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv)
        ⟨sEnv, cA, hRel, rfl, hS⟩
    let bValFn := fun a => Classical.choose (hStep a)
    have hBSpec := fun a => Classical.choose_spec (hStep a)
    obtain ⟨sEnv0, hS0⟩ := hNonEmpty
    let g : (SemType.pi prog (SemTy.ofSorted A).toSemType
        (fun a => (SemTy.ofSorted (rest a).toSortedCode).toSemType)).Carrier :=
      ⟨bValFn, Or.inr ⟨⟨semEnvCvals sEnv0, wrapLams n' body⟩,
        fun a cA hRel => by
          obtain ⟨cMid, hCEvM, hRelM, _⟩ := (hBSpec a).2 sEnv0 cA hRel hS0
          rw [CClosure.env_mk, CClosure.body_mk]
          exact ⟨cMid, hCEvM, hRelM⟩⟩⟩
    obtain ⟨f, hf⟩ :=
      (SortedCode.mkPi_app_bij A (fun a => (rest a).toSortedCode)).surj g
    refine ⟨f, fun a => by rw [hf a]; exact (hBSpec a).1, fun sEnv hS => ?_⟩
    let cB : CVal := .lam ⟨semEnvCvals sEnv, wrapLams n' body⟩
    have hCEvLam : CEval prog (semEnvCvals sEnv) (wrapLams (n' + 1) body) cB :=
      by simp only [wrapLams]; exact .lam (semEnvCvals sEnv) (wrapLams n' body)
    have hValRelLam :
        (SemTy.ofSorted (RecTel.pi A rest).toSortedCode).toSemType.valRel
          cB f := by
      refine (SortedCode.mkPi_valRel cB f).mpr (Or.inr ⟨_, rfl,
        fun a cA hRel => ?_⟩)
      obtain ⟨cMid, hCEvM, hRelM, _⟩ := (hBSpec a).2 sEnv cA hRel hS
      rw [CClosure.env_mk, CClosure.body_mk, hf a]
      exact ⟨cMid, hCEvM, hRelM⟩
    refine ⟨cB, hCEvLam, hValRelLam, fun sArgsTail ret hM cRes hCEv => ?_⟩
    cases sArgsTail with
    | nil =>
      obtain ⟨_, _, hEq, _⟩ := hM.uncons
      cases hEq
    | cons eA sArgsRest =>
      obtain ⟨a, vs', hEq, hMRest⟩ := hM.uncons
      rcases eA with ⟨Te, sve, cae, rele⟩
      simp only [semEnvVals, List.map_cons, List.cons.injEq] at hEq
      obtain ⟨hHead, hTail⟩ := hEq
      have hTeEq : Te = SemTy.ofSorted A := congrArg Sigma.fst hHead
      subst hTeEq
      have hSveEq : sve = a := eq_of_heq (Sigma.ext_iff.mp hHead).2
      subst hSveEq
      rw [← hTail] at hMRest
      obtain ⟨cMid, hCEvMid, _, hAppRest⟩ :=
        (hBSpec sve).2 sEnv cae rele hS
      have hCEv' : CEval prog (semEnvCvals (sArgsRest.reverse ++
          (⟨SemTy.ofSorted A, sve, cae, rele⟩ :: sEnv))) body cRes := by
        simpa [semEnvCvals, List.reverse_cons, List.append_assoc] using hCEv
      have hApp' := hAppRest sArgsRest ret hMRest cRes hCEv'
      rw [show Classical.choose (hStep sve) = SortedCode.mkPi_app f sve
        from (hf sve).symm] at hApp'
      let cl : CClosure := ⟨semEnvCvals sEnv, wrapLams n' body⟩
      have hCEvMid' : CEval prog
          ((⟨SemTy.ofSorted A, sve, cae, rele⟩ : SemEntry prog).cval :: cl.env)
          cl.body cMid := by
        rw [CClosure.env_mk, CClosure.body_mk]
        exact hCEvMid
      exact .cons (BaseValEquiv.ofEquiv (SemTyEquiv.refl _)
        (SemValEquiv.refl _ _)) (SemTyEquiv.refl _) (SemValEquiv.refl _ _)
        hCEvMid' hApp'

private theorem recTel_wrapLams_seval {prog : CProgram} {Δ : DefTable prog} :
    ∀ {n : Nat} {s : TySort} (tel : RecTel prog n s)
      {sEnv : List (SemEntry prog)} {body : Term}
      (f : SemVal (SemTy.ofSorted tel.toSortedCode))
      (fRet : (vsTail : List (Σ T : SemTy prog, SemVal T)) →
        (ret : SortedCode prog .s0) → RecTelValMatch prog tel vsTail ret →
        SemVal (SemTy.ofSorted ret)),
      RecTelFunRel tel f fRet →
      (∀ (sArgsTail : List (SemEntry prog)) (ret : SortedCode prog .s0)
        (hM : RecTelValMatch prog tel (semEnvVals sArgsTail) ret),
        ∃ cRes,
          SEval prog Δ (sArgsTail.reverse ++ sEnv) body (SemTy.ofSorted ret)
            (fRet (semEnvVals sArgsTail) ret hM) cRes) →
      ∃ cB,
        SEval prog Δ sEnv (wrapLams n body) (SemTy.ofSorted tel.toSortedCode)
          f cB
  | 0, .s0, .nil ret, sEnv, body, f, fRet, hFun, hBody => by
    obtain ⟨cRes, hSEv⟩ := hBody [] ret (.nil ret)
    exact ⟨cRes, hFun ▸ hSEv⟩
  | n' + 1, _, .pi A rest, sEnv, body, f, fRet, hFun, hBody => by
    simp only [wrapLams]
    have hEx : ∀ (a : SemVal (SemTy.ofSorted A)) (cA : CVal)
        (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
        ∃ (Tb : SemTy prog) (svb : SemVal Tb) (cRes : CVal),
          SEvalRaw prog Δ (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv)
            (wrapLams n' body) Tb svb cRes ∧
          SemTyEquiv Tb (SemTy.ofSorted (rest a).toSortedCode) ∧
          SemValEquiv Tb (SemTy.ofSorted (rest a).toSortedCode) svb
            (SortedCode.mkPi_app f a) := by
      intro a cA hRel
      obtain ⟨cMid, Tb, svb, hRaw, hTb, hVb⟩ :=
        recTel_wrapLams_seval (rest a) (SortedCode.mkPi_app f a)
          (fun vsTail ret hM =>
            fRet (⟨SemTy.ofSorted A, a⟩ :: vsTail) ret (.cons hM))
          (hFun a) (fun sArgsRest ret hM => by
            obtain ⟨cRes, hSEv⟩ :=
              hBody (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sArgsRest) ret
                (.cons hM)
            exact ⟨cRes, by
              simpa [semEnvVals, List.reverse_cons, List.append_assoc] using
                hSEv⟩)
      exact ⟨Tb, svb, cMid, hRaw, hTb, hVb⟩
    exact ⟨.lam ⟨semEnvCvals sEnv, wrapLams n' body⟩, SEval.ofRaw (.lam
      (Tb := fun a cA hRel => Classical.choose (hEx a cA hRel))
      (svb := fun a cA hRel =>
        Classical.choose (Classical.choose_spec (hEx a cA hRel)))
      (cRes := fun a cA hRel =>
        Classical.choose (Classical.choose_spec (Classical.choose_spec
          (hEx a cA hRel))))
      (fun a cA hRel =>
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (hEx a cA hRel)))).1)
      (fun a cA hRel =>
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (hEx a cA hRel)))).2.1)
      (fun a cA hRel =>
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (hEx a cA hRel)))).2.2))⟩

private theorem checkParams_space_le {fuel : Nat} {prog : CProgram}
    {bound : Nat} (hProg : progSpaceBounded 2 prog = true) :
    ∀ {params : List CParam} {lvl : Nat} {ctx ctxEnd : CheckCtx},
      ctx.lvl = lvl →
      CtxSpaceLe lvl ctx →
      (∀ p ∈ params, termMaxSort p.ty ≤ 2) →
      checkParams fuel prog bound .pure ctx params = .ok ctxEnd →
      ctxEnd.lvl = lvl + params.length ∧ CtxSpaceLe (lvl + params.length) ctxEnd
  | [], lvl, ctx, ctxEnd, hLvl, hCtxSp, _, hPs => by
    simp only [checkParams, Except.ok.injEq] at hPs; subst hPs
    exact ⟨hLvl, hCtxSp⟩
  | p :: ps, lvl, ctx, ctxEnd, hLvl, hCtxSp, hPsMax, hPs => by
    unfold checkParams at hPs; dsimp only at hPs
    obtain ⟨pSort, _, h1⟩ := except_bind_ok hPs
    have hPMax : termMaxSort p.ty ≤ 2 := hPsMax p (List.mem_cons_self ..)
    have hPsMax' : ∀ q ∈ ps, termMaxSort q.ty ≤ 2 :=
      fun q hq => hPsMax q (List.mem_cons_of_mem _ hq)
    cases pSort with
    | space n =>
      dsimp only at h1; split at h1
      · cases h1
      · obtain ⟨tyVal, hTyEv, hPs'⟩ := except_bind_ok h1
        have hTyVSp : ValSpaceLe 1 lvl tyVal :=
          eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hPMax) hTyEv
        have ⟨hL, hS⟩ := checkParams_space_le hProg
          (show (ctx.pushFresh p.mult tyVal false).lvl = lvl + 1 by
            simp [CheckCtx.pushFresh, CheckCtx.push, hLvl])
          (hCtxSp.pushFresh hLvl hTyVSp) hPsMax' hPs'
        refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 ps.length] using hL,
          by simpa [Nat.add_assoc, Nat.add_comm 1 ps.length] using hS⟩
    | prop =>
      dsimp only at h1; split at h1
      · cases h1
      · obtain ⟨tyVal, hTyEv, hPs'⟩ := except_bind_ok h1
        have hTyVSp : ValSpaceLe 1 lvl tyVal :=
          eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hPMax) hTyEv
        have ⟨hL, hS⟩ := checkParams_space_le hProg
          (show (ctx.pushFresh .zero tyVal false).lvl = lvl + 1 by
            simp [CheckCtx.pushFresh, CheckCtx.push, hLvl])
          (hCtxSp.pushFresh hLvl hTyVSp) hPsMax' hPs'
        refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 ps.length] using hL,
          by simpa [Nat.add_assoc, Nat.add_comm 1 ps.length] using hS⟩
    | cap =>
      have hNe : (PiKind.pure != PiKind.cap) = true := rfl
      simp [hNe] at h1
    | _ => cases h1

private theorem checkParams_tel_sem_sound {fuel : Nat} {prog : CProgram}
    {bound : Nat} {Δ : DefTable prog}
    (hProg : progSpaceBounded 2 prog = true)
    (hDefValid : DefTableValid prog Δ)
    (hDefCov : DefTableCovers prog bound Δ)
    {params : List CParam} {retTy : Term} :
    ∀ {lvl : Nat} {ctx ctxEnd : CheckCtx}
      {vs : List (Σ T : SemTy prog, SemVal T)}
      {S : List (SemEntry prog) → (Nat → SemEntry prog) → Prop},
    CtxSpaceLe lvl ctx →
    CtxBundle prog Δ lvl ctx vs S →
    (∀ p ∈ params, termMaxSort p.ty ≤ 2) →
    termMaxSort retTy ≤ 2 →
    checkParams fuel prog bound .pure ctx params = .ok ctxEnd →
    inferTerm fuel prog bound none .erased false ctxEnd retTy =
      .ok (.space 0) →
    ∀ {retVal : Val}, eval fuel prog ctxEnd.env retTy = .ok retVal →
    ∃ (tel : RecTel prog params.length
        (defPiSort fuel prog bound .s0 ctx params)),
      (∀ sEnv ρ, S sEnv ρ →
        ∃ cTy, SEval prog Δ sEnv (buildDefPi .pure params retTy)
          (SemTy.sortTy (defPiSort fuel prog bound .s0 ctx params))
          tel.toSortedCode.pack cTy) ∧
      (∀ sEnv ρ, S sEnv ρ → RecTelSpecs prog Δ tel params retTy sEnv) ∧
      CtxSpaceLe (lvl + params.length) ctxEnd ∧
      ValSpaceLe 1 (lvl + params.length) retVal ∧
      (∀ (vsTail : List (Σ T : SemTy prog, SemVal T))
          (ret : SortedCode prog .s0),
        RecTelValMatch prog tel vsTail ret →
        ∃ (S' : List (SemEntry prog) → (Nat → SemEntry prog) → Prop),
          CtxBundle prog Δ (lvl + params.length) ctxEnd
            (vsTail.reverse ++ vs) S' ∧
          (∀ sEnv' ρ', S' sEnv' ρ' →
            ∃ sArgs sEnv₀ ρ₀, semEnvVals sArgs = vsTail ∧
              sEnv' = sArgs.reverse ++ sEnv₀ ∧ S sEnv₀ ρ₀) ∧
          (∀ sArgs sEnv₀ ρ₀, semEnvVals sArgs = vsTail → S sEnv₀ ρ₀ →
            ∃ ρ', S' (sArgs.reverse ++ sEnv₀) ρ') ∧
          (∀ sEnv' ρ', S' sEnv' ρ' →
            EvalTySem prog Δ (lvl + params.length) ρ' retVal
              (SemTy.ofSorted ret)) ∧
          (∀ sEnv' ρ', S' sEnv' ρ' →
            ∃ cR, SEval prog Δ sEnv' retTy (SemTy.sortTy .s0) ret.pack cR)) :=
  by
  induction params with
  | nil =>
    intro lvl ctx ctxEnd vs S hCtxSp hBundle _ hRetMax hPs hRetInf retVal hRetEv
    simp only [checkParams, Except.ok.injEq] at hPs; subst hPs
    simp only [defPiSort, buildDefPi, List.length_nil, Nat.add_zero]
    obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
    rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
        (selfRec := none) trivial hRetMax hRetInf with
        hCap | hP | ⟨TR, svR, hTRSem, _, hRSEv⟩
    · cases hCap
    · obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv0 ρ0 hS0
      exact False.elim (not_isPropTy_of_evalTySem_space hTy0 hProp0)
    · have hSortEq :=
        sortTy_eq_of_space (s := .s0) (by decide) rfl (hTRSem sEnv0 ρ0 hS0)
      let qR := hSortEq.transport svR
      have hQR : SemValEquiv TR (SemTy.sortTy .s0) svR qR :=
        hSortEq.transport_spec svR
      let code := SortedCode.unpack .s0 qR
      have hRetValSp : ValSpaceLe 1 lvl retVal :=
        eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hRetMax) hRetEv
      have hRetSEv : ∀ sEnv ρ, S sEnv ρ →
          ∃ cR, SEval prog Δ sEnv retTy (SemTy.sortTy .s0) code.pack cR := by
        intro sEnv ρ hS
        obtain ⟨cR, hEvR⟩ := hRSEv sEnv ρ hS
        rw [SortedCode.pack_unpack]
        exact ⟨cR, SEval.cast hEvR hSortEq hQR⟩
      have hRetTySem : ∀ sEnv ρ, S sEnv ρ →
          EvalTySem prog Δ lvl ρ retVal (SemTy.ofSorted code) := by
        intro sEnv ρ hS
        obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
        obtain ⟨cR, hEvR⟩ := hRetSEv sEnv ρ hS
        exact .sort (eval_sound_sem hDefValid hRetEv hCtx.2.2.1 hEvR)
          (SortedCode.unpack_pack code)
      refine ⟨.nil code, hRetSEv, fun sEnv ρ hS => .nil (hRetSEv sEnv ρ hS),
        hCtxSp, hRetValSp, fun vsTail ret hM => ?_⟩
      cases hM
      refine ⟨S, by simpa using hBundle,
        fun sEnv' ρ' hS' => ⟨[], sEnv', ρ', rfl, rfl, hS'⟩,
        fun sArgs sEnv₀ ρ₀ hSem hS₀ => ?_, hRetTySem, hRetSEv⟩
      cases sArgs with
      | nil => exact ⟨ρ₀, by simpa using hS₀⟩
      | cons _ _ => simp [semEnvVals] at hSem
  | cons p ps ih =>
    intro lvl ctx ctxEnd vs S hCtxSp hBundle hPsMax hRetMax hPs hRetInf retVal
      hRetEv
    unfold checkParams at hPs; dsimp only at hPs
    obtain ⟨pSort, hPInf, h1⟩ := except_bind_ok hPs
    have hPMax : termMaxSort p.ty ≤ 2 := hPsMax p (List.mem_cons_self ..)
    have hPsMax' : ∀ q ∈ ps, termMaxSort q.ty ≤ 2 :=
      fun q hq => hPsMax q (List.mem_cons_of_mem _ hq)
    obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
    cases pSort with
    | space n =>
      dsimp only at h1; split at h1
      · cases h1
      · obtain ⟨tyVal, hTyEv, hPs'⟩ := except_bind_ok h1
        have hnLe : n ≤ 2 :=
          Nat.le_trans ((inferTerm_space_bound hProg (selfRec := none) trivial
            hCtxSp hPMax hPInf).1 n rfl) hPMax
        obtain ⟨hANe, hANat⟩ := natToTySort_spec hnLe
        rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
            (selfRec := none) trivial hPMax hPInf with
            hCap | hP | ⟨TD, svD, hTDSem, _, hDSEv⟩
        · cases hCap
        · obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv0 ρ0 hS0
          exact False.elim (not_isPropTy_of_evalTySem_space hTy0 hProp0)
        · have hSortEq := sortTy_eq_of_space hANe hANat (hTDSem sEnv0 ρ0 hS0)
          let qA := hSortEq.transport svD
          have hQA : SemValEquiv TD (SemTy.sortTy (natToTySort n)) svD qA :=
            hSortEq.transport_spec svD
          let A := SortedCode.unpack (natToTySort n) qA
          have hDomSEv : ∀ sEnv ρ, S sEnv ρ →
              ∃ cD,
                SEval prog Δ sEnv p.ty (SemTy.sortTy (natToTySort n)) A.pack
                  cD := by
            intro sEnv ρ hS
            obtain ⟨cD, hEvD⟩ := hDSEv sEnv ρ hS
            rw [SortedCode.pack_unpack]
            exact ⟨cD, SEval.cast hEvD hSortEq hQA⟩
          have hTyVSp : ValSpaceLe 1 lvl tyVal :=
            eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hPMax) hTyEv
          have hDomTySem : ∀ sEnv ρ, S sEnv ρ →
              EvalTySem prog Δ lvl ρ tyVal (SemTy.ofSorted A) := by
            intro sEnv ρ hS
            obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
            obtain ⟨cD, hEvD⟩ := hDomSEv sEnv ρ hS
            exact .sort (eval_sound_sem hDefValid hTyEv hCtx.2.2.1 hEvD)
              (SortedCode.unpack_pack A)
          let sB :=
            defPiSort fuel prog bound .s0 (ctx.pushFresh p.mult tyVal false) ps
          have hDefSortEq :
              defPiSort fuel prog bound .s0 ctx (p :: ps) =
              TySort.piSort (natToTySort n) sB := by
            simp [defPiSort, hPInf, hTyEv, sB]
          have hStep : ∀ a : SemVal (SemTy.ofSorted A),
              ∃ telR : RecTel prog ps.length sB,
                (∀ sEnv ρ cA
                    (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
                  S sEnv ρ →
                  ∃ cCod, SEval prog Δ (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv)
                    (buildDefPi .pure ps retTy) (SemTy.sortTy sB)
                    telR.toSortedCode.pack cCod) ∧
                (∀ sEnv ρ cA
                    (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
                  S sEnv ρ →
                  RecTelSpecs prog Δ telR ps retTy
                    (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv)) ∧
                CtxSpaceLe (lvl + 1 + ps.length) ctxEnd ∧
                ValSpaceLe 1 (lvl + 1 + ps.length) retVal ∧
                (∀ (vsRest : List (Σ T : SemTy prog, SemVal T))
                    (ret : SortedCode prog .s0),
                  RecTelValMatch prog telR vsRest ret →
                  ∃ S' : List (SemEntry prog) → (Nat → SemEntry prog) → Prop,
                    CtxBundle prog Δ (lvl + 1 + ps.length) ctxEnd
                      (vsRest.reverse ++ (⟨SemTy.ofSorted A, a⟩ :: vs)) S' ∧
                    (∀ sEnv' ρ', S' sEnv' ρ' →
                      ∃ sArgsRest sEnvMid ρMid,
                        semEnvVals sArgsRest = vsRest ∧
                        sEnv' = sArgsRest.reverse ++ sEnvMid ∧
                        ∃ (sEnv₀ : List (SemEntry prog))
                            (ρ₀ : Nat → SemEntry prog) (cA : CVal)
                            (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
                          sEnvMid = ⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv₀ ∧
                          ρMid = updateAssign ρ₀ lvl
                            ⟨SemTy.ofSorted A, a, cA, hRel⟩ ∧
                          S sEnv₀ ρ₀) ∧
                    (∀ sArgsRest sEnvMid ρMid,
                      semEnvVals sArgsRest = vsRest →
                      (∃ (sEnv₀ : List (SemEntry prog))
                          (ρ₀ : Nat → SemEntry prog) (cA : CVal)
                          (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
                        sEnvMid = ⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv₀ ∧
                        ρMid = updateAssign ρ₀ lvl
                          ⟨SemTy.ofSorted A, a, cA, hRel⟩ ∧
                        S sEnv₀ ρ₀) →
                      ∃ ρ', S' (sArgsRest.reverse ++ sEnvMid) ρ') ∧
                    (∀ sEnv' ρ', S' sEnv' ρ' →
                      EvalTySem prog Δ (lvl + 1 + ps.length) ρ' retVal
                        (SemTy.ofSorted ret)) ∧
                    (∀ sEnv' ρ', S' sEnv' ρ' →
                      ∃ cR, SEval prog Δ sEnv' retTy (SemTy.sortTy .s0)
                        ret.pack cR)) := by
            intro a
            have hB' := hBundle.pushFresh (mult := p.mult) hDomTySem a
            obtain ⟨telR, hTyR, hSpecsR, hSpR, hRetSpR, hMatchR⟩ :=
              ih (hCtxSp.pushFresh hBundle.lvl_eq hTyVSp) hB' hPsMax' hRetMax
                hPs' hRetInf hRetEv
            exact ⟨telR,
              fun sEnv ρ cA hRel hS => hTyR _ _ ⟨sEnv, ρ, cA, hRel, rfl, rfl,
                hS⟩,
              fun sEnv ρ cA hRel hS => hSpecsR _ _ ⟨sEnv, ρ, cA, hRel, rfl,
                rfl, hS⟩,
              hSpR, hRetSpR, hMatchR⟩
          let restFn : SemVal (SemTy.ofSorted A) → RecTel prog ps.length sB :=
            fun a => Classical.choose (hStep a)
          have hRestSpec := fun a => Classical.choose_spec (hStep a)
          have ⟨_, hCtxEndSp'⟩ := checkParams_space_le hProg
            (show (ctx.pushFresh p.mult tyVal false).lvl = lvl + 1 by
              simp [CheckCtx.pushFresh, CheckCtx.push, hBundle.lvl_eq])
            (hCtxSp.pushFresh hBundle.lvl_eq hTyVSp) hPsMax' hPs'
          have hCtxEndSp : CtxSpaceLe (lvl + (ps.length + 1)) ctxEnd := by
            simpa [Nat.add_assoc, Nat.add_comm 1 ps.length] using hCtxEndSp'
          have hRetValSp : ValSpaceLe 1 (lvl + (ps.length + 1)) retVal := by
            simpa [Nat.add_assoc, Nat.add_comm 1 ps.length] using
              eval_valSpaceLe hProg hCtxEndSp'.1
                (termSpaceLe_of_maxSort hRetMax) hRetEv
          rw [hDefSortEq]
          refine ⟨RecTel.pi A restFn, fun sEnv ρ hS => ?_,
            fun sEnv ρ hS => ?_, hCtxEndSp, hRetValSp, fun vsTail ret hM => ?_⟩
          · obtain ⟨cD, hEvD⟩ := hDomSEv sEnv ρ hS
            exact seval_pi_of_body hEvD (fun a cA hRel =>
              (hRestSpec a).1 sEnv ρ cA hRel hS)
          · exact .pi (hDomSEv sEnv ρ hS) (fun a cA hRel =>
              (hRestSpec a).2.1 sEnv ρ cA hRel hS)
          · have hUn := hM.uncons
            dsimp only [List.length] at hUn
            obtain ⟨a, vs', rfl, hMRest⟩ := hUn
            obtain ⟨S', hB', hPref', hPush', hRetTy', hRetSEv'⟩ :=
              (hRestSpec a).2.2.2.2 _ ret hMRest
            have hLvlEq : lvl + 1 + ps.length = lvl + (ps.length + 1) := by
              omega
            rw [hLvlEq] at hB' hRetTy'
            refine ⟨S', ?_, ?_, ?_, hRetTy', hRetSEv'⟩
            · simpa [List.reverse_cons, List.append_assoc] using hB'
            · intro sEnv' ρ' hS'
              obtain ⟨sArgsRest, sEnvMid, ρMid, hSemRest, hEqS, sEnv₀, ρ₀,
                cA, hRel, hEqMid, _, hS₀⟩ := hPref' sEnv' ρ' hS'
              subst hEqMid
              refine ⟨⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sArgsRest, sEnv₀,
                ρ₀, by
                  rw [show semEnvVals (⟨SemTy.ofSorted A, a, cA, hRel⟩ ::
                      sArgsRest) = ⟨SemTy.ofSorted A, a⟩ :: semEnvVals sArgsRest
                    from rfl, hSemRest],
                ?_, hS₀⟩
              simpa [List.reverse_cons, List.append_assoc] using hEqS
            · intro sArgs sEnv₀ ρ₀ hSem hS₀
              cases sArgs with
              | nil => simp [semEnvVals] at hSem
              | cons e sArgsRest =>
                simp only [semEnvVals, List.map_cons, List.cons.injEq] at hSem
                obtain ⟨hHead, hTail⟩ := hSem
                rcases e with ⟨Te, sve, cae, rele⟩
                dsimp only at hHead
                have hTeEq : Te = SemTy.ofSorted A := congrArg Sigma.fst hHead
                subst hTeEq
                have hSveEq : sve = a := eq_of_heq (Sigma.ext_iff.mp hHead).2
                subst hSveEq
                let eA : SemEntry prog := ⟨SemTy.ofSorted A, sve, cae, rele⟩
                obtain ⟨ρ', hS'⟩ := hPush' sArgsRest (eA :: sEnv₀)
                  (updateAssign ρ₀ lvl eA) hTail
                  ⟨sEnv₀, ρ₀, cae, rele, rfl, rfl, hS₀⟩
                refine ⟨ρ', ?_⟩
                simpa [eA, List.reverse_cons, List.append_assoc] using hS'
    | prop =>
      dsimp only at h1; split at h1
      · cases h1
      · obtain ⟨tyVal, hTyEv, hPs'⟩ := except_bind_ok h1
        rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
            (selfRec := none) trivial hPMax hPInf with
            hCap | hP | ⟨TD, svD, hTDSem, _, hDSEv⟩
        · cases hCap
        · obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv0 ρ0 hS0
          exact False.elim (not_isPropTy_of_evalTySem_prop hTy0 hProp0)
        · have hSortEq : SemTyEquiv TD (SemTy.sortTy .prop) :=
            SemTyEquiv.symm (evalTySem_inv_base.2.2.2.2 (hTDSem sEnv0 ρ0 hS0))
          let qA := hSortEq.transport svD
          have hQA : SemValEquiv TD (SemTy.sortTy .prop) svD qA :=
            hSortEq.transport_spec svD
          let A := SortedCode.unpack .prop qA
          have hDomSEv : ∀ sEnv ρ, S sEnv ρ →
              ∃ cD, SEval prog Δ sEnv p.ty (SemTy.sortTy .prop) A.pack cD := by
            intro sEnv ρ hS
            obtain ⟨cD, hEvD⟩ := hDSEv sEnv ρ hS
            rw [SortedCode.pack_unpack]
            exact ⟨cD, SEval.cast hEvD hSortEq hQA⟩
          have hTyVSp : ValSpaceLe 1 lvl tyVal :=
            eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hPMax) hTyEv
          have hDomTySem : ∀ sEnv ρ, S sEnv ρ →
              EvalTySem prog Δ lvl ρ tyVal (SemTy.ofSorted A) := by
            intro sEnv ρ hS
            obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
            obtain ⟨cD, hEvD⟩ := hDomSEv sEnv ρ hS
            exact .sort (eval_sound_sem hDefValid hTyEv hCtx.2.2.1 hEvD)
              (SortedCode.unpack_pack A)
          let sB :=
            defPiSort fuel prog bound .s0 (ctx.pushFresh .zero tyVal false) ps
          have hDefSortEq :
              defPiSort fuel prog bound .s0 ctx (p :: ps) =
              TySort.piSort .prop sB := by
            simp [defPiSort, hPInf, hTyEv, sB]
          have hStep : ∀ a : SemVal (SemTy.ofSorted A),
              ∃ telR : RecTel prog ps.length sB,
                (∀ sEnv ρ cA
                    (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
                  S sEnv ρ →
                  ∃ cCod, SEval prog Δ (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv)
                    (buildDefPi .pure ps retTy) (SemTy.sortTy sB)
                    telR.toSortedCode.pack cCod) ∧
                (∀ sEnv ρ cA
                    (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
                  S sEnv ρ →
                  RecTelSpecs prog Δ telR ps retTy
                    (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv)) ∧
                CtxSpaceLe (lvl + 1 + ps.length) ctxEnd ∧
                ValSpaceLe 1 (lvl + 1 + ps.length) retVal ∧
                (∀ (vsRest : List (Σ T : SemTy prog, SemVal T))
                    (ret : SortedCode prog .s0),
                  RecTelValMatch prog telR vsRest ret →
                  ∃ S' : List (SemEntry prog) → (Nat → SemEntry prog) → Prop,
                    CtxBundle prog Δ (lvl + 1 + ps.length) ctxEnd
                      (vsRest.reverse ++ (⟨SemTy.ofSorted A, a⟩ :: vs)) S' ∧
                    (∀ sEnv' ρ', S' sEnv' ρ' →
                      ∃ sArgsRest sEnvMid ρMid,
                        semEnvVals sArgsRest = vsRest ∧
                        sEnv' = sArgsRest.reverse ++ sEnvMid ∧
                        ∃ (sEnv₀ : List (SemEntry prog))
                            (ρ₀ : Nat → SemEntry prog) (cA : CVal)
                            (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
                          sEnvMid = ⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv₀ ∧
                          ρMid = updateAssign ρ₀ lvl
                            ⟨SemTy.ofSorted A, a, cA, hRel⟩ ∧
                          S sEnv₀ ρ₀) ∧
                    (∀ sArgsRest sEnvMid ρMid,
                      semEnvVals sArgsRest = vsRest →
                      (∃ (sEnv₀ : List (SemEntry prog))
                          (ρ₀ : Nat → SemEntry prog) (cA : CVal)
                          (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
                        sEnvMid = ⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv₀ ∧
                        ρMid = updateAssign ρ₀ lvl
                          ⟨SemTy.ofSorted A, a, cA, hRel⟩ ∧
                        S sEnv₀ ρ₀) →
                      ∃ ρ', S' (sArgsRest.reverse ++ sEnvMid) ρ') ∧
                    (∀ sEnv' ρ', S' sEnv' ρ' →
                      EvalTySem prog Δ (lvl + 1 + ps.length) ρ' retVal
                        (SemTy.ofSorted ret)) ∧
                    (∀ sEnv' ρ', S' sEnv' ρ' →
                      ∃ cR, SEval prog Δ sEnv' retTy (SemTy.sortTy .s0)
                        ret.pack cR)) := by
            intro a
            have hB' := hBundle.pushFresh (mult := .zero) hDomTySem a
            obtain ⟨telR, hTyR, hSpecsR, hSpR, hRetSpR, hMatchR⟩ :=
              ih (hCtxSp.pushFresh hBundle.lvl_eq hTyVSp) hB' hPsMax' hRetMax
                hPs' hRetInf hRetEv
            exact ⟨telR,
              fun sEnv ρ cA hRel hS => hTyR _ _ ⟨sEnv, ρ, cA, hRel, rfl, rfl,
                hS⟩,
              fun sEnv ρ cA hRel hS => hSpecsR _ _ ⟨sEnv, ρ, cA, hRel, rfl,
                rfl, hS⟩,
              hSpR, hRetSpR, hMatchR⟩
          let restFn : SemVal (SemTy.ofSorted A) → RecTel prog ps.length sB :=
            fun a => Classical.choose (hStep a)
          have hRestSpec := fun a => Classical.choose_spec (hStep a)
          have ⟨_, hCtxEndSp'⟩ := checkParams_space_le hProg
            (show (ctx.pushFresh .zero tyVal false).lvl = lvl + 1 by
              simp [CheckCtx.pushFresh, CheckCtx.push, hBundle.lvl_eq])
            (hCtxSp.pushFresh hBundle.lvl_eq hTyVSp) hPsMax' hPs'
          have hCtxEndSp : CtxSpaceLe (lvl + (ps.length + 1)) ctxEnd := by
            simpa [Nat.add_assoc, Nat.add_comm 1 ps.length] using hCtxEndSp'
          have hRetValSp : ValSpaceLe 1 (lvl + (ps.length + 1)) retVal := by
            simpa [Nat.add_assoc, Nat.add_comm 1 ps.length] using
              eval_valSpaceLe hProg hCtxEndSp'.1
                (termSpaceLe_of_maxSort hRetMax) hRetEv
          rw [hDefSortEq]
          refine ⟨RecTel.pi A restFn, fun sEnv ρ hS => ?_,
            fun sEnv ρ hS => ?_, hCtxEndSp, hRetValSp, fun vsTail ret hM => ?_⟩
          · obtain ⟨cD, hEvD⟩ := hDomSEv sEnv ρ hS
            exact seval_pi_of_body hEvD (fun a cA hRel =>
              (hRestSpec a).1 sEnv ρ cA hRel hS)
          · exact .pi (hDomSEv sEnv ρ hS) (fun a cA hRel =>
              (hRestSpec a).2.1 sEnv ρ cA hRel hS)
          · have hUn := hM.uncons
            dsimp only [List.length] at hUn
            obtain ⟨a, vs', rfl, hMRest⟩ := hUn
            obtain ⟨S', hB', hPref', hPush', hRetTy', hRetSEv'⟩ :=
              (hRestSpec a).2.2.2.2 _ ret hMRest
            have hLvlEq : lvl + 1 + ps.length = lvl + (ps.length + 1) := by
              omega
            rw [hLvlEq] at hB' hRetTy'
            refine ⟨S', ?_, ?_, ?_, hRetTy', hRetSEv'⟩
            · simpa [List.reverse_cons, List.append_assoc] using hB'
            · intro sEnv' ρ' hS'
              obtain ⟨sArgsRest, sEnvMid, ρMid, hSemRest, hEqS, sEnv₀, ρ₀,
                cA, hRel, hEqMid, _, hS₀⟩ := hPref' sEnv' ρ' hS'
              subst hEqMid
              refine ⟨⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sArgsRest, sEnv₀,
                ρ₀, by
                  rw [show semEnvVals (⟨SemTy.ofSorted A, a, cA, hRel⟩ ::
                      sArgsRest) = ⟨SemTy.ofSorted A, a⟩ :: semEnvVals sArgsRest
                    from rfl, hSemRest],
                ?_, hS₀⟩
              simpa [List.reverse_cons, List.append_assoc] using hEqS
            · intro sArgs sEnv₀ ρ₀ hSem hS₀
              cases sArgs with
              | nil => simp [semEnvVals] at hSem
              | cons e sArgsRest =>
                simp only [semEnvVals, List.map_cons, List.cons.injEq] at hSem
                obtain ⟨hHead, hTail⟩ := hSem
                rcases e with ⟨Te, sve, cae, rele⟩
                dsimp only at hHead
                have hTeEq : Te = SemTy.ofSorted A := congrArg Sigma.fst hHead
                subst hTeEq
                have hSveEq : sve = a := eq_of_heq (Sigma.ext_iff.mp hHead).2
                subst hSveEq
                let eA : SemEntry prog := ⟨SemTy.ofSorted A, sve, cae, rele⟩
                obtain ⟨ρ', hS'⟩ := hPush' sArgsRest (eA :: sEnv₀)
                  (updateAssign ρ₀ lvl eA) hTail
                  ⟨sEnv₀, ρ₀, cae, rele, rfl, rfl, hS₀⟩
                refine ⟨ρ', ?_⟩
                simpa [eA, List.reverse_cons, List.append_assoc] using hS'
    | cap =>
      have hNe : (PiKind.pure != PiKind.cap) = true := rfl
      simp [hNe] at h1
    | _ => cases h1

private theorem checkDef_pure_rec_sound {fuel : Nat} {prog : CProgram}
    {idx : Nat} {d : CDef} {Δ : DefTable prog}
    {mTy : IntType} {mTerm : Term}
    (hProg : progSpaceBounded 2 prog = true)
    (hDef : prog.defs[idx]? = some d)
    (hValid : DefTableValid prog Δ)
    (hCov : DefTableCovers prog idx Δ)
    (hNone : Δ.defs idx = none)
    (hRecNone : Δ.recHyp = none)
    (hDefMax : defMaxSort d ≤ 2)
    (hPure : d.piKind = .pure)
    (hDec : d.decreases = some (mTy, mTerm))
    (hChk : checkDef fuel prog idx d = .ok ()) :
    ∃ (s : TySort) (code : SortedCode prog s) (sv : SemVal (SemTy.ofSorted
      code)) (cTy cB : CVal)
      (hRel : (SemTy.ofSorted code).toSemType.valRel cB sv),
      let eNew : SemEntry prog := ⟨SemTy.ofSorted code, sv, cB, hRel⟩
      let Δ' : DefTable prog := DefTable.ofDefs
        (fun id => if id = idx then some eNew else Δ.defs id)
      DefTableExtends Δ Δ' ∧
      SEval prog Δ' [] (buildDefPi .pure d.params d.retTy) (SemTy.sortTy s)
        code.pack cTy ∧
      SEval prog Δ' [] (wrapLams d.params.length d.body) (SemTy.ofSorted code)
        sv cB := by
  unfold checkDef at hChk; dsimp only at hChk
  rw [hPure, hDec] at hChk
  have hCond1 : (d.unfold && (PiKind.pure == PiKind.cap)) = false := by
    cases d.unfold <;> rfl
  rw [hCond1] at hChk
  simp only [Option.isSome_some, Bool.true_and, Bool.false_eq_true,
    ↓reduceIte] at hChk
  split at hChk
  · cases hChk
  · rename_i hGuardFalse
    have hGuardParts : d.unfold = false ∧ idx ≠ prog.mainId ∧
        (d.retTy == .space 0) = false := by
      refine ⟨?_, ?_, ?_⟩
      · cases hU : d.unfold <;> simp_all
      · intro hM; simp_all
      · cases hR : (d.retTy == .space 0) <;> simp_all
    obtain ⟨hUnfold, hNotMain, hNotSpace0⟩ := hGuardParts
    obtain ⟨ctxEnd, hPs, h1⟩ := except_bind_ok hChk
    simp only [hNotSpace0, Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨retSort, hRetInf, h2⟩ := except_bind_ok h1
    cases retSort with
    | space n =>
      cases n with
      | succ _ => cases h2
      | zero =>
        obtain ⟨retVal, hRetEv, h3⟩ := except_bind_ok h2
        have hNotMainB : (idx == prog.mainId) = false :=
          beq_false_of_ne hNotMain
        simp only [hNotMainB, Bool.false_eq_true, ↓reduceIte] at h3
        split at h3
        · cases h3
        · rename_i hSignedFalse
          have hUnsigned : mTy.signed = false := by
            cases hS : mTy.signed
            · rfl
            · exact False.elim (hSignedFalse hS)
          obtain ⟨_, hChkMTm, h4⟩ := except_bind_ok h3
          obtain ⟨curMeasureVal, hCurMEv, hChkBody⟩ := except_bind_ok h4
          have hCapFalse : (PiKind.pure == PiKind.cap) = false := rfl
          rw [hCapFalse] at hChkBody
          obtain ⟨hPsMax, hRetMax, hBodyMax⟩ := defMaxSort_parts hDefMax
          have hMTmMax : termMaxSort mTerm ≤ 2 :=
            defMaxSort_decreases hDefMax hDec
          obtain ⟨tel, hTyAll, hSpecsAll, hCtxEndSp, hRetValSp, hTelMatch⟩ :=
            checkParams_tel_sem_sound hProg hValid hCov CtxSpaceLe.empty
              CtxBundle.empty hPsMax hRetMax hPs hRetInf hRetEv
          have hTySEv : ∃ cTy, SEval prog Δ [] (buildDefPi .pure d.params
              d.retTy) (SemTy.sortTy (defPiSort fuel prog idx .s0 CheckCtx.empty
              d.params)) tel.toSortedCode.pack cTy :=
            hTyAll [] _ ⟨rfl, rfl⟩
          have hSpecsBase : RecTelSpecs prog Δ tel d.params d.retTy [] :=
            hSpecsAll [] _ ⟨rfl, rfl⟩
          have hCurSp : ValSpaceLe 1 (0 + d.params.length) curMeasureVal :=
            eval_valSpaceLe hProg hCtxEndSp.1 (termSpaceLe_of_maxSort hMTmMax)
              hCurMEv
          have hMTmAll : ∀ (vs : List (Σ T : SemTy prog, SemVal T))
              (ret : SortedCode prog .s0)
              (hMatch : RecTelValMatch prog tel vs ret),
              ∃ mBits : BitVec mTy.width.bits,
                (∀ sArgs, semEnvVals sArgs = vs →
                  ∃ (Tm : SemTy prog) (svm : SemVal Tm),
                    SEvalRaw prog Δ sArgs.reverse mTerm Tm svm
                      (.intLit ⟨mTy, mBits⟩) ∧
                    SemTyEquiv Tm (SemTy.int mTy) ∧
                    SemValEquiv Tm (SemTy.int mTy) svm
                      (SemVal.mkInt mBits)) ∧
                (∀ sEnv ρ, (hTelMatch vs ret hMatch).choose sEnv ρ →
                  EvalValSem prog Δ (0 + d.params.length) ρ curMeasureVal
                    (.int mTy) (SemVal.mkInt mBits) (.intLit ⟨mTy, mBits⟩)) :=
            by
              intro vs ret hMatch
              let S_vs := (hTelMatch vs ret hMatch).choose
              have hS_spec := (hTelMatch vs ret hMatch).choose_spec
              obtain ⟨svM, hMSEv⟩ :=
                checkTerm_sem_sound hProg hValid hCov hCtxEndSp hS_spec.1
                  (selfRec := none) trivial hMTmMax hChkMTm .intTy
                  (fun _ _ _ => .sort (EvalValSem.ofRaw (.intTy mTy))
                    (SortedCode.unpack_pack _))
                  ⟨.s0, _, SemTyEquiv.refl _⟩
              let mBits := svM.unInt
              have hSvMEq : svM = SemVal.mkInt mBits := by
                rcases svM with ⟨⟨⟨w⟩⟩⟩; rfl
              rw [hSvMEq] at hMSEv
              refine ⟨mBits, fun sArgs hSemEq => ?_, fun sEnv ρ hS => ?_⟩
              · obtain ⟨ρ, hS⟩ := hS_spec.2.2.1 sArgs [] _ hSemEq ⟨rfl, rfl⟩
                have hS' :
                    (hTelMatch vs ret hMatch).choose sArgs.reverse ρ := by
                  simpa only [List.append_nil] using hS
                obtain ⟨cM, hEvM⟩ := hMSEv sArgs.reverse ρ hS'
                have hCM : cM = .intLit ⟨mTy, mBits⟩ := hEvM.toRel
                subst hCM
                exact hEvM
              · obtain ⟨_, hCtx⟩ := hS_spec.1.2 sEnv ρ hS
                obtain ⟨cM, hEvM⟩ := hMSEv sEnv ρ hS
                have hCM : cM = .intLit ⟨mTy, mBits⟩ := hEvM.toRel
                subst hCM
                exact eval_sound_sem hValid hCurMEv hCtx.2.2.1 hEvM
          let mBitsOf : (vs : List (Σ T : SemTy prog, SemVal T)) →
              (ret : SortedCode prog .s0) →
              RecTelValMatch prog tel vs ret → BitVec mTy.width.bits :=
            fun vs ret hMatch => Classical.choose (hMTmAll vs ret hMatch)
          have hMTmSpec := fun vs ret hMatch =>
            Classical.choose_spec (hMTmAll vs ret hMatch)
          let IHSig (k : Nat) : Type 3 :=
            ∀ k', k' < k →
              ∀ (vs : List (Σ T : SemTy prog, SemVal T))
                (ret : SortedCode prog .s0)
                (hMatch : RecTelValMatch prog tel vs ret),
                (mBitsOf vs ret hMatch).toNat = k' →
                Σ' sv : SemVal (SemTy.ofSorted ret),
                  ∀ sArgs, semEnvVals sArgs = vs →
                    ∃ cRes,
                      CEval prog (semEnvCvals sArgs.reverse) d.body cRes ∧
                      (SemTy.ofSorted ret).toSemType.valRel cRes sv
          let mkSelfRec (k : Nat) (ih : IHSig k) : SelfRecSem prog :=
            { defId := idx
              d := d
              hDef := hDef
              hPure := hPure
              hUnfold := hUnfold
              hNotMain := hNotMain
              mTy := mTy
              mTerm := mTerm
              hDec := hDec
              hUnsigned := hUnsigned
              curMeasure := k
              piSort := defPiSort fuel prog idx .s0 CheckCtx.empty d.params
              tel := tel
              callSv := fun vs' ret' h' hWit' =>
                let hLt : (mBitsOf vs' ret' h').toNat < k := by
                  obtain ⟨sArgs', mBitsW, hSemW, hLtW, hCEvMW⟩ := hWit'
                  obtain ⟨Tm, svm, hRawM, hTm, hVm⟩ :=
                    (hMTmSpec vs' ret' h').1 sArgs' hSemW
                  have hCEvCanon :=
                    (SEval.cast (SEval.ofRaw hRawM) hTm hVm).toCEval
                  have hEqLit := CEval_det hCEvMW hCEvCanon
                  cases hEqLit
                  exact hLtW
                (ih (mBitsOf vs' ret' h').toNat hLt vs' ret' h' rfl).1
              callCEval := fun sArgs' ret' h' mBits' hLt' hCEvM' => by
                obtain ⟨Tm, svm, hRawM, hTm, hVm⟩ :=
                  (hMTmSpec (semEnvVals sArgs') ret' h').1 sArgs' rfl
                have hCEvCanon :=
                  (SEval.cast (SEval.ofRaw hRawM) hTm hVm).toCEval
                have hEqLit := CEval_det hCEvM' hCEvCanon
                cases hEqLit
                exact (ih (mBitsOf (semEnvVals sArgs') ret' h').toNat hLt'
                  (semEnvVals sArgs') ret' h' rfl).2 sArgs' rfl }
          let recStepBody (k : Nat) (ih : IHSig k)
              (vs : List (Σ T : SemTy prog, SemVal T))
              (ret : SortedCode prog .s0)
              (hMatch : RecTelValMatch prog tel vs ret)
              (hkEq : (mBitsOf vs ret hMatch).toNat = k) :
              Σ' sv : SemVal (SemTy.ofSorted ret),
                (∀ sArgs, semEnvVals sArgs = vs →
                  ∃ cRes,
                    CEval prog (semEnvCvals sArgs.reverse) d.body cRes ∧
                    (SemTy.ofSorted ret).toSemType.valRel cRes sv) ∧
                (∀ sArgs, semEnvVals sArgs = vs →
                  ∃ cRes,
                    SEval prog (Δ.withRec (mkSelfRec k ih)) sArgs.reverse d.body
                      (SemTy.ofSorted ret) sv cRes) := by
            let r_k := mkSelfRec k ih
            let Δ_k := Δ.withRec r_k
            have hExt_k := DefTableExtends.withRec hRecNone r_k
            have hValid_k : DefTableValid prog Δ_k :=
              hValid.withRec hRecNone r_k hNone hTySEv
            have hCov_k : DefTableCovers prog idx Δ_k := hCov
            let S_vs := (hTelMatch vs ret hMatch).choose
            have hS_spec := (hTelMatch vs ret hMatch).choose_spec
            let info : SelfRecInfo :=
              { defId := idx
                params := d.params
                retTy := d.retTy
                measureTy := mTy
                measureTerm := mTerm
                curMeasureVal := curMeasureVal }
            have hRecValid_k : SelfRecValid prog Δ_k (0 + d.params.length)
                S_vs (some info) := by
              refine ⟨r_k, mBitsOf vs ret hMatch, rfl, rfl, rfl, rfl, rfl, rfl,
                hSpecsBase.mono hExt_k, hCurSp, hkEq.symm,
                fun vs' ret' h' => ⟨mBitsOf vs' ret' h', fun sArgs' hSem' => by
                  obtain ⟨Tm, svm, hRawM, hTm, hVm⟩ :=
                    (hMTmSpec vs' ret' h').1 sArgs' hSem'
                  exact ⟨Tm, svm, hRawM.mono hExt_k, hTm, hVm⟩⟩,
                fun sEnv ρ hS =>
                  ((hMTmSpec vs ret hMatch).2 sEnv ρ hS).mono hExt_k⟩
            have hBodyEx :=
              checkTerm_sem_sound hProg hValid_k hCov_k hCtxEndSp
                (hS_spec.1.mono hExt_k) hRecValid_k hBodyMax hChkBody hRetValSp
                (fun sEnv ρ hS => (hS_spec.2.2.2.1 sEnv ρ hS).mono hExt_k)
                ⟨.s0, ret, SemTyEquiv.refl _⟩
            let svBody := Classical.choose hBodyEx
            have hBodySEv_k := Classical.choose_spec hBodyEx
            have hSEvOut : ∀ sArgs, semEnvVals sArgs = vs →
                ∃ cRes, SEval prog Δ_k sArgs.reverse d.body (SemTy.ofSorted ret)
                  svBody cRes := by
              intro sArgs hSemEq
              obtain ⟨ρ, hS⟩ := hS_spec.2.2.1 sArgs [] _ hSemEq ⟨rfl, rfl⟩
              have hS' : (hTelMatch vs ret hMatch).choose sArgs.reverse ρ := by
                simpa only [List.append_nil] using hS
              exact hBodySEv_k sArgs.reverse ρ hS'
            refine ⟨svBody, fun sArgs hSemEq => ?_, hSEvOut⟩
            have ⟨cRes, hSEv⟩ := hSEvOut sArgs hSemEq
            exact ⟨cRes, hSEv.toCEval, hSEv.toRel⟩
          let step (k : Nat) (ih : IHSig k)
              (vs : List (Σ T : SemTy prog, SemVal T))
              (ret : SortedCode prog .s0)
              (hMatch : RecTelValMatch prog tel vs ret)
              (hkEq : (mBitsOf vs ret hMatch).toNat = k) :
              Σ' sv : SemVal (SemTy.ofSorted ret),
                ∀ sArgs, semEnvVals sArgs = vs →
                  ∃ cRes,
                    CEval prog (semEnvCvals sArgs.reverse) d.body cRes ∧
                    (SemTy.ofSorted ret).toSemType.valRel cRes sv :=
            let res := recStepBody k ih vs ret hMatch hkEq
            ⟨res.1, res.2.1⟩
          let G := Nat.lt_wfRel.wf.fix step
          let callFn (vs : List (Σ T : SemTy prog, SemVal T))
              (ret : SortedCode prog .s0)
              (hMatch : RecTelValMatch prog tel vs ret) :
              SemVal (SemTy.ofSorted ret) :=
            (G (mBitsOf vs ret hMatch).toNat vs ret hMatch rfl).1
          have hCallBody : ∀ (sEnv : List (SemEntry prog)), sEnv = [] →
              ∀ (sArgs : List (SemEntry prog)) (ret : SortedCode prog .s0)
                (hM : RecTelValMatch prog tel (semEnvVals sArgs) ret),
                ∃ cRes,
                  CEval prog (semEnvCvals (sArgs.reverse ++ sEnv)) d.body
                    cRes ∧
                  (SemTy.ofSorted ret).toSemType.valRel cRes
                    (callFn (semEnvVals sArgs) ret hM) := by
            rintro sEnv rfl sArgs ret hM
            simpa using
              (G (mBitsOf (semEnvVals sArgs) ret hM).toNat (semEnvVals sArgs)
                ret hM rfl).2 sArgs rfl
          obtain ⟨f, hFunRel, hWrapSpec⟩ :=
            recTel_wrapLams_ceval tel (S := fun s => s = []) ⟨[], rfl⟩
              callFn hCallBody
          obtain ⟨cB, hCEvWrap, hRelWrap, hAppList⟩ := hWrapSpec [] rfl
          let eNew : SemEntry prog :=
            ⟨SemTy.ofSorted tel.toSortedCode, f, cB, hRelWrap⟩
          let Δ' : DefTable prog := DefTable.ofDefs
            (fun id => if id = idx then some eNew else Δ.defs id)
          have hExtBase : DefTableExtends Δ Δ' := by
            refine ⟨fun id e hDel => ?_, fun _ hRec => by
              rw [hRecNone] at hRec; cases hRec⟩
            have hNe : id ≠ idx := by
              intro hEq; subst hEq; rw [hNone] at hDel; cases hDel
            simp [Δ', DefTable.ofDefs, hNe, hDel]
          have hExt_G : ∀ k,
              DefTableExtends (Δ.withRec (mkSelfRec k (fun k' _ => G k')))
                Δ' := by
            intro k
            refine ⟨hExtBase.1, fun r' hRec' => ?_⟩
            simp only [DefTable.withRec, Option.some.injEq] at hRec'
            subst hRec'
            refine Or.inr ⟨rfl, eNew, by
              dsimp [Δ', DefTable.ofDefs, mkSelfRec]; simp, hCEvWrap,
              fun sArgs ret hM mBits cRes hLt hCEvM hCEvBody => ?_⟩
            obtain ⟨Tm, svm, hRawM, hTm, hVm⟩ :=
              (hMTmSpec (semEnvVals sArgs) ret hM).1 sArgs rfl
            have hCEvCanon := (SEval.cast (SEval.ofRaw hRawM) hTm hVm).toCEval
            have hEqLit := CEval_det hCEvM hCEvCanon
            cases hEqLit
            exact hAppList sArgs ret hM cRes (by simpa using hCEvBody)
          have hSEvBody_G : ∀ (sArgs : List (SemEntry prog))
              (ret : SortedCode prog .s0)
              (hM : RecTelValMatch prog tel (semEnvVals sArgs) ret),
              ∃ cRes,
                SEval prog Δ' (sArgs.reverse ++ []) d.body (SemTy.ofSorted ret)
                  (callFn (semEnvVals sArgs) ret hM) cRes := by
            intro sArgs ret hM
            let k := (mBitsOf (semEnvVals sArgs) ret hM).toNat
            let ihG : IHSig k := fun k' _ => G k'
            let res := recStepBody k ihG (semEnvVals sArgs) ret hM rfl
            have hFix : G k = step k ihG :=
              WellFounded.fix_eq Nat.lt_wfRel.wf step k
            have hSvEq : res.1 = callFn (semEnvVals sArgs) ret hM := by
              change res.1 = (G k (semEnvVals sArgs) ret hM rfl).1
              rw [hFix]
            obtain ⟨cRes, hSEv_k⟩ := res.2.2 sArgs rfl
            rw [hSvEq] at hSEv_k
            exact ⟨cRes, by simpa using SEval.mono (hExt_G k) hSEv_k⟩
          obtain ⟨cB', hSEvWrap⟩ :=
            recTel_wrapLams_seval tel f callFn hFunRel hSEvBody_G
          have hCEq : cB' = cB := CEval_det hSEvWrap.toCEval hCEvWrap
          subst hCEq
          obtain ⟨cTy, hTy⟩ := hTySEv
          exact ⟨_, tel.toSortedCode, f, cTy, cB', hRelWrap, hExtBase,
            SEval.mono hExtBase hTy, hSEvWrap⟩
    | _ => cases h2

private theorem checkDef_pure_sound {fuel : Nat} {prog : CProgram} {idx : Nat}
    {d : CDef} {Δ : DefTable prog}
    (hProg : progSpaceBounded 2 prog = true)
    (hDef : prog.defs[idx]? = some d)
    (hDefValid : DefTableValid prog Δ)
    (hDefCov : DefTableCovers prog idx Δ)
    (hNone : Δ.defs idx = none)
    (hRecNone : Δ.recHyp = none)
    (hDefMax : defMaxSort d ≤ 2)
    (hPure : d.piKind = .pure)
    (hChk : checkDef fuel prog idx d = .ok ()) :
    ∃ (s : TySort) (code : SortedCode prog s) (sv : SemVal (SemTy.ofSorted
      code)) (cTy cB : CVal)
      (hRel : (SemTy.ofSorted code).toSemType.valRel cB sv),
      let eNew : SemEntry prog := ⟨SemTy.ofSorted code, sv, cB, hRel⟩
      let Δ' : DefTable prog := DefTable.ofDefs
        (fun id => if id = idx then some eNew else Δ.defs id)
      DefTableExtends Δ Δ' ∧
      SEval prog Δ' [] (buildDefPi .pure d.params d.retTy) (SemTy.sortTy s)
        code.pack cTy ∧
      SEval prog Δ' [] (wrapLams d.params.length d.body) (SemTy.ofSorted code)
        sv cB := by
  cases hDec : d.decreases with
  | some p =>
    exact checkDef_pure_rec_sound hProg hDef hDefValid hDefCov hNone hRecNone
      hDefMax hPure hDec hChk
  | none =>
    unfold checkDef at hChk; dsimp only at hChk
    rw [hPure, hDec] at hChk
    have hCond : (d.unfold && (PiKind.pure == PiKind.cap)) = false := by
      cases d.unfold <;> rfl
    rw [hCond] at hChk
    simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte] at hChk
    obtain ⟨ctxEnd, hPs, h1⟩ := except_bind_ok hChk
    obtain ⟨hPsMax, hRetMax, hBodyMax⟩ := defMaxSort_parts hDefMax
    by_cases hTypeDef : d.retTy == .space 0
    · simp only [hTypeDef, ↓reduceIte] at h1
      split at h1
      · cases h1
      · split at h1
        · cases h1
        · split at h1
          · cases h1
          · have hRetEq : d.retTy = .space 0 :=
              Term.eq_space_zero_of_beq (by simpa using hTypeDef)
            obtain ⟨code, sv, hTyAll, hBodyAll⟩ :=
              checkParams_sem_sound (retSort := .s1) hProg hDefValid hDefCov
                CtxSpaceLe.empty CtxBundle.empty
                hPsMax hRetMax hBodyMax hPs (Or.inl ⟨rfl, hRetEq, h1⟩)
            obtain ⟨cTy, hTy⟩ := hTyAll [] _ ⟨rfl, rfl⟩
            obtain ⟨cB, hB⟩ := hBodyAll [] _ ⟨rfl, rfl⟩
            let eNew : SemEntry prog := ⟨SemTy.ofSorted code, sv, cB, hB.toRel⟩
            let Δ' : DefTable prog := DefTable.ofDefs
              (fun id => if id = idx then some eNew else Δ.defs id)
            have hExt : DefTableExtends Δ Δ' := by
              refine ⟨fun id e hDel => ?_, fun _ hRec => by
                rw [hRecNone] at hRec; cases hRec⟩
              have hNe : id ≠ idx := by
                intro hEq; subst hEq; rw [hNone] at hDel; cases hDel
              simp [Δ', DefTable.ofDefs, hNe, hDel]
            exact ⟨_, code, sv, cTy, cB, hB.toRel, hExt, SEval.mono hExt hTy,
              SEval.mono hExt hB⟩
    · simp only [hTypeDef, Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨retSort, hRetInf, h2⟩ := except_bind_ok h1
      cases retSort with
      | space n =>
        cases n with
        | zero =>
          obtain ⟨retVal, hRetEv, h3⟩ := except_bind_ok h2
          have hBodyChk : checkTerm fuel prog idx none .runtime false ctxEnd
              d.body retVal = .ok () := by
            have hCapFalse : (PiKind.pure == PiKind.cap) = false := rfl
            split at h3
            · obtain ⟨baseRet, _, hRetInt⟩ := except_bind_ok h3
              cases baseRet with
              | intTy _ =>
                simp only [Bind.bind, Except.bind] at hRetInt
                rw [hCapFalse] at hRetInt; exact hRetInt
              | _ => cases hRetInt
            · rw [hCapFalse] at h3; exact h3
          obtain ⟨code, sv, hTyAll, hBodyAll⟩ :=
            checkParams_sem_sound (retSort := .s0) hProg hDefValid hDefCov
              CtxSpaceLe.empty CtxBundle.empty
              hPsMax hRetMax hBodyMax hPs
              (Or.inr ⟨rfl, hRetInf, retVal, hRetEv, hBodyChk⟩)
          obtain ⟨cTy, hTy⟩ := hTyAll [] _ ⟨rfl, rfl⟩
          obtain ⟨cB, hB⟩ := hBodyAll [] _ ⟨rfl, rfl⟩
          let eNew : SemEntry prog := ⟨SemTy.ofSorted code, sv, cB, hB.toRel⟩
          let Δ' : DefTable prog := DefTable.ofDefs
            (fun id => if id = idx then some eNew else Δ.defs id)
          have hExt : DefTableExtends Δ Δ' := by
            refine ⟨fun id e hDel => ?_, fun _ hRec => by
              rw [hRecNone] at hRec; cases hRec⟩
            have hNe : id ≠ idx := by
              intro hEq; subst hEq; rw [hNone] at hDel; cases hDel
            simp [Δ', DefTable.ofDefs, hNe, hDel]
          exact ⟨_, code, sv, cTy, cB, hB.toRel, hExt, SEval.mono hExt hTy,
            SEval.mono hExt hB⟩
        | succ _ => cases h2
      | _ => cases h2

private theorem checkDefsAux_get {fuel : Nat} {prog : CProgram} {start : Nat}
    (hAux : checkDefsAux fuel prog start = .ok ()) :
    ∀ idx, start ≤ idx → (hLt : idx < prog.defs.size) →
      checkDef fuel prog idx prog.defs[idx] = .ok () := by
  induction hN : prog.defs.size - start generalizing start with
  | zero =>
    intro idx hGe hLt; omega
  | succ m ih =>
    intro idx hGe hLt
    have hStartLt : start < prog.defs.size := by omega
    unfold checkDefsAux at hAux
    simp only [hStartLt, ↓reduceDIte] at hAux
    obtain ⟨_, hChkStart, hRest⟩ := except_bind_ok hAux
    by_cases hEq : idx = start
    · subst hEq; exact hChkStart
    · exact ih hRest (by omega) idx (by omega) hLt

private theorem checkDefsAux_sound {fuel : Nat} {prog : CProgram}
    (hProg : progSpaceBounded 2 prog = true)
    (hAux : checkDefsAux fuel prog 0 = .ok ()) :
    ∀ k, k ≤ prog.defs.size →
      ∃ Δ : DefTable prog,
        DefTableValid prog Δ ∧
        DefTableCovers prog k Δ ∧
        (∀ id, k ≤ id → Δ.defs id = none) ∧
        Δ.recHyp = none := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨DefTable.ofDefs (fun _ => none),
      ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩,
      fun _ h _ _ _ => (by omega),
      fun _ _ => rfl, rfl⟩
  | succ k ih =>
    intro hK
    obtain ⟨Δ, hValid, hCov, hNone, hRecNone⟩ := ih (by omega)
    have hKLt : k < prog.defs.size := by omega
    let d := prog.defs[k]'hKLt
    have hDefK : prog.defs[k]? = some d := by simp [d, hKLt]
    cases hKind : d.piKind with
    | cap =>
      refine ⟨Δ, hValid, ?_, fun id hGe => hNone id (by omega), hRecNone⟩
      intro id hLt d' hDef' hPure'
      by_cases hEq : id = k
      · subst hEq
        rw [hDefK, Option.some.injEq] at hDef'; subst hDef'
        rw [hKind] at hPure'; cases hPure'
      · exact hCov id (by omega) d' hDef' hPure'
    | pure =>
      have hChkDef : checkDef fuel prog k d = .ok () :=
        checkDefsAux_get hAux k (Nat.zero_le _) hKLt
      obtain ⟨s, code, sv, cTy, cB, hRel, hExt, hTySEv, hBodySEv⟩ :=
        checkDef_pure_sound hProg hDefK hValid hCov (hNone k (Nat.le_refl _))
          hRecNone (progSpaceBounded_def hProg hDefK) hKind hChkDef
      let eNew : SemEntry prog := ⟨SemTy.ofSorted code, sv, cB, hRel⟩
      let Δ' : DefTable prog := DefTable.ofDefs
        (fun id => if id = k then some eNew else Δ.defs id)
      refine ⟨Δ', ⟨fun id e hDel' => ?_, fun _ hRec => by cases hRec⟩,
        ?_, ?_, rfl⟩
      · by_cases hEq : id = k
        · subst hEq
          simp only [Δ', DefTable.ofDefs, ↓reduceIte,
            Option.some.injEq] at hDel'
          subst hDel'
          exact ⟨d, hDefK, hKind, hBodySEv,
            ⟨s, code.pack, cTy, hKind ▸ hTySEv, SortedCode.unpack_pack code⟩⟩
        · simp only [Δ', DefTable.ofDefs, hEq, ↓reduceIte] at hDel'
          obtain ⟨d0, hD0, hP0, hB0, st0, tySv0, tyC0, hTy0, hEq0⟩ :=
            hValid.1 id e hDel'
          exact ⟨d0, hD0, hP0, SEval.mono hExt hB0,
            ⟨st0, tySv0, tyC0, SEval.mono hExt hTy0, hEq0⟩⟩
      · intro id hLt d' hDef' hPure'
        by_cases hEq : id = k
        · subst hEq; exact ⟨eNew, by simp [Δ', DefTable.ofDefs]⟩
        · obtain ⟨e, hDel⟩ := hCov id (by omega) d' hDef' hPure'
          exact ⟨e, hExt.1 id e hDel⟩
      · intro id hGe
        have hNe : id ≠ k := by omega
        simp [Δ', DefTable.ofDefs, hNe, hNone id (by omega)]

private theorem buildParamMaskAux_any_true {caps : Array CCapDecl} :
    ∀ {ps : List CParam} {acc res : List Bool},
    acc.any id = true →
    buildParamMaskAux caps ps acc = .ok res →
    res.any id = true := by
  intro ps
  induction ps with
  | nil =>
    intro acc res hAcc hMask
    simp only [buildParamMaskAux,
      Except.ok.injEq] at hMask; subst hMask; exact hAcc
  | cons p ps ih =>
    intro acc res hAcc hMask
    unfold buildParamMaskAux at hMask
    obtain ⟨er, _, hRest⟩ := except_bind_ok hMask
    exact ih (by simp [hAcc]) hRest

private theorem mainDef_params_nil_of_pure {fuel : Nat} {prog : CProgram}
    {mainDef : CDef}
    (hMainDef : prog.defs[prog.mainId]? = some mainDef)
    (hMainPure : mainDef.piKind = .pure)
    (hCheck : checkProgram fuel prog = .ok ()) :
    mainDef.params = [] := by
  unfold checkProgram at hCheck
  rw [hMainDef] at hCheck; dsimp only at hCheck
  obtain ⟨mainMask, hMask, hRest⟩ := except_bind_ok hCheck
  split at hRest
  · cases hRest
  · rename_i hAnyFalse
    split at hRest
    · cases hRest
    · rename_i hZeroFalse
      cases hParams : mainDef.params with
      | nil => rfl
      | cons p ps =>
        rw [hParams] at hMask hZeroFalse
        have hMultNz : (p.mult == .zero) = false := by
          simp only [List.any_cons, Bool.or_eq_true, not_or] at hZeroFalse
          cases hM : (p.mult == .zero)
          · rfl
          · exact False.elim (hZeroFalse.1 hM)
        have hMainLt : prog.mainId < prog.defs.size :=
          (Array.getElem?_eq_some_iff.mp hMainDef).1
        have hChkMain :=
          checkDefsAux_get hRest prog.mainId (Nat.zero_le _) hMainLt
        have hDefEq : prog.defs[prog.mainId]'hMainLt = mainDef :=
          Option.some.inj (by rw [← Array.getElem?_eq_getElem hMainLt,
            hMainDef])
        rw [hDefEq] at hChkMain
        unfold checkDef at hChkMain; dsimp only at hChkMain
        rw [hMainPure, hParams] at hChkMain
        have hCond1 : (mainDef.unfold && (PiKind.pure == PiKind.cap)) = false :=
          by cases mainDef.unfold <;> rfl
        rw [hCond1] at hChkMain
        simp only [Bool.false_eq_true, ↓reduceIte] at hChkMain
        split at hChkMain
        · cases hChkMain
        · obtain ⟨_, hPs, _⟩ := except_bind_ok hChkMain
          unfold checkParams at hPs; dsimp only at hPs
          obtain ⟨pSort, hPInf, h1⟩ := except_bind_ok hPs
          have hNotCapRef : ∀ cid, p.ty ≠ .capRef cid := by
            intro cid hEq
            rw [hEq] at hPInf
            unfold inferTerm at hPInf
            split at hPInf
            · cases hPInf
            · split at hPInf
              · simp only [Except.ok.injEq] at hPInf; subst hPInf
                have hNe : (PiKind.pure != PiKind.cap) = true := rfl
                simp [hNe] at h1
              · cases hPInf
          have hZeroCapFalse : isZeroSizeCap prog.caps p.ty = false := by
            cases hTy : p.ty with
            | capRef cid => exact False.elim (hNotCapRef cid hTy)
            | _ => rfl
          have hErFalse : isErased prog.caps p.mult p.ty = false := by
            simp [isErased, hMultNz, hZeroCapFalse]
          have hChkEr : checkErased prog.caps p.mult p.ty = .ok false := by
            cases hTy : p.ty with
            | capRef cid => exact False.elim (hNotCapRef cid hTy)
            | _ =>
              rw [← hTy]
              unfold checkErased
              split
              · rename_i cid hEq; exact False.elim (hNotCapRef cid hEq)
              · simp [hErFalse]
          unfold buildParamMask buildParamMaskAux at hMask
          rw [hChkEr] at hMask
          have hAnyTrue := buildParamMaskAux_any_true (acc :=
            [true]) (by simp) hMask
          exact False.elim (hAnyFalse hAnyTrue)

/-- End-to-end termination and trap-freedom for all well-typed pure Core
    programs with universes bounded by `Space 2` (`progSpaceBounded 2 prog =
    true`), including verified `decreases` recursion and `divUnchecked`. -/
public theorem checkProgram_pure_div_trap_freedom {fuel : Nat}
    {prog : CProgram} {rProg : RProgram} {mainDef : CDef}
    (hSpace : progSpaceBounded 2 prog = true)
    (hMainDef : prog.defs[prog.mainId]? = some mainDef)
    (hMainPure : mainDef.piKind = .pure)
    (hCheck : checkProgram fuel prog = .ok ())
    (hErase : eraseProgram prog = .ok rProg) :
    (∃ v, Steps rProg (initState rProg (eraseProgram_main_lt hErase))
        (finalState (.ok v))) ∧
      (∃ n v, Fun.Runtime.evalFuel n rProg = some (.ok v)) ∧
      (∀ t : Trap,
        ¬ Steps rProg (initState rProg (eraseProgram_main_lt hErase))
          (finalState (.error t))) := by
  have hMainParams := mainDef_params_nil_of_pure hMainDef hMainPure hCheck
  have hAux : checkDefsAux fuel prog 0 = .ok () := by
    unfold checkProgram at hCheck
    rw [hMainDef] at hCheck; dsimp only at hCheck
    obtain ⟨_, _, hRest⟩ := except_bind_ok hCheck
    split at hRest
    · cases hRest
    · split at hRest
      · cases hRest
      · exact hRest
  obtain ⟨Δ, hValid, hCov, _, _⟩ :=
    checkDefsAux_sound hSpace hAux prog.defs.size (Nat.le_refl _)
  have hMainLt : prog.mainId < prog.defs.size :=
    (Array.getElem?_eq_some_iff.mp hMainDef).1
  obtain ⟨e, hDelta⟩ := hCov prog.mainId hMainLt mainDef hMainDef hMainPure
  obtain ⟨d', hDef', _, hSEv, _⟩ := hValid.1 prog.mainId e hDelta
  rw [hMainDef, Option.some.injEq] at hDef'; subst hDef'
  rw [hMainParams] at hSEv
  exact ceval_main_trap_freedom hErase hMainDef hMainParams hSEv.toCEval

end

end Proof.Core
