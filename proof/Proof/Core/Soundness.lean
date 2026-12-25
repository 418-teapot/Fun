module

public import Fun.Core.Check
public import Proof.Core.Soundness.CEval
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

private def CtxValid (prog : CProgram) (Δ : DefTable prog)
    (lvl : Nat) (ρ : Nat → SemEntry prog)
    (sEnv : List (SemEntry prog)) (ctx : CheckCtx) : Prop :=
  ctx.lvl = lvl ∧
  ctx.entries.length = sEnv.length ∧
  EvalValListSem prog Δ lvl ρ ctx.env sEnv ∧
  SEnvValid prog Δ lvl ρ ctx.tyEnv ∧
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
    ?_, hSEnv.push (e := e) (Or.inr hTy), ?_⟩
  · simp only [CheckCtx.pushFresh, CheckCtx.push, hLvl]
    exact EvalValListSem.consSem (EvalValSem.freshVar e) (hEnvList.extend e)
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
    EvalValListSem.consSem (hVal.extend e) (hEnvList.extend e),
    hSEnv.push (e := e) (Or.inr hTy), ?_⟩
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

private theorem evalTySem_of_sigmaSort {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {sA sB : TySort}
    (hA : sA ≠ .prop) (hB : sB ≠ .prop) :
    EvalTySem prog Δ lvl ρ (.space (Nat.max sA.toNat sB.toNat))
      (SemTy.sortTy (TySort.sigmaSort sA sB)) := by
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
      obtain ⟨_, _, hRaw, hT, hV⟩ := hScrut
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

private theorem conv_cap_right_inv {fuel : Nat} {prog : CProgram} {tyEnv : List
    Val}
    {v : Val} (hConv : conv fuel prog tyEnv (.space 0) v .cap = .ok true) :
    v = .cap := by
  cases fuel with
  | zero => simp [conv] at hConv
  | succ fuel' =>
    cases v with
    | cap => rfl
    | _ => simp [conv] at hConv

private theorem checkTerm_fallback {fuel : Nat} {prog : CProgram} {bound : Nat}
    {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx} {t : Term}
      {expected : Val}
    (hNotLam : ∀ b, t ≠ .lam b)
    (hNotLet : ∀ m ty v b, t ≠ .letIn m ty v b)
    (hNotPair : ∀ m1 m2 a b, t ≠ .pair m1 m2 a b)
    (hNotLift : ∀ v, t ≠ .lift v) :
    checkTerm fuel prog bound stage allowCap ctx t expected = (do
      let actual ← inferTerm fuel prog bound stage allowCap ctx t
      let ok ← conv fuel prog ctx.tyEnv (.space 0) expected actual
      if ok then .ok () else .error (.typeError "type mismatch")) := by
  cases t with
  | lam b => exact False.elim (hNotLam b rfl)
  | letIn m ty v b => exact False.elim (hNotLet m ty v b rfl)
  | pair m1 m2 a b => exact False.elim (hNotPair m1 m2 a b rfl)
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
    ⟨bVal, ⟨⟨semEnvCvals sEnv0, body⟩, fun a cA hRel => by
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

private theorem seval_sigma_of_body {prog : CProgram} {Δ : DefTable prog}
    {m1 m2 : Mult} {sA sB : TySort} {hA : sA ≠ .prop} {aTerm bTerm : Term}
    {sEnv : List (SemEntry prog)}
    {A : SortedCode prog sA} {B : SemVal (SemTy.ofSorted A) →
      SortedCode prog sB}
    {cA : CVal}
    (hFst : SEval prog Δ sEnv aTerm (SemTy.sortTy sA) A.pack cA)
    (hSnd : ∀ (a : SemVal (SemTy.ofSorted A)) (cArg : CVal)
      (hRel : (SemTy.ofSorted A).toSemType.valRel cArg a),
      ∃ cB, SEval prog Δ (⟨SemTy.ofSorted A, a, cArg, hRel⟩ :: sEnv)
        bTerm (SemTy.sortTy sB) (B a).pack cB) :
    ∃ c, SEval prog Δ sEnv (.sigma m1 m2 aTerm bTerm)
      (SemTy.sortTy (TySort.sigmaSort sA sB)) (SortedCode.mkSigma m1 m2 A hA
        B).pack c := by
  obtain ⟨Ta, sva, hRawA, hTa, hVa⟩ := hFst
  have hEx : ∀ (a : SemVal (SemTy.ofSorted A)) (cArg : CVal)
      (hRel : (SemTy.ofSorted A).toSemType.valRel cArg a),
      ∃ (Tb : SemTy prog) (svb : SemVal Tb) (cB : CVal),
        SEvalRaw prog Δ (⟨SemTy.ofSorted A, a, cArg,
          hRel⟩ :: sEnv) bTerm Tb svb cB ∧
        SemTyEquiv Tb (SemTy.sortTy sB) ∧
        SemValEquiv Tb (SemTy.sortTy sB) svb (B a).pack := by
    intro a cArg hRel
    obtain ⟨cB, Tb, svb, hRawB, hTb, hVb⟩ := hSnd a cArg hRel
    exact ⟨Tb, svb, cB, hRawB, hTb, hVb⟩
  exact ⟨_, SEval.ofRaw (.sigma (hA := hA) hRawA hTa hVa
    (Tb := fun a cArg hRel => Classical.choose (hEx a cArg hRel))
    (svb := fun a cArg hRel =>
      Classical.choose (Classical.choose_spec (hEx a cArg hRel)))
    (cB := fun a cArg hRel =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hEx a cArg
        hRel))))
    (fun a cArg hRel =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEx
      a cArg hRel)))).1)
    (fun a cArg hRel =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEx
      a cArg hRel)))).2.1)
    (fun a cArg hRel =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEx
      a cArg hRel)))).2.2))⟩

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
  obtain ⟨Ts, s0, hRawS, hTs, _⟩ := hS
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
    hRawS hTs hRawB hTb hVb)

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
    hRawS hTs hVs hRawT hTt hVt)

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
    hRawS hTs hVs hRawE hTe hVe)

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
  cases v with
  | intLit n =>
    unfold Fun.Core.neIntVal; dsimp only
    split
    · exact .boolLit
    · exact .neu (.primBin .intLit .intLit)
  | _ => exact .neu (.primBin h .intLit)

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
    {stage : CheckStage} {ctx : CheckCtx} {kind : PiKind} {mult : Mult}
    {domVal : Val} {codCl : Closure} {body : Term}
    (hNotCap : ∀ id, domVal ≠ .capRef id)
    (hNotPiCap : ∀ m d c, domVal ≠ .pi .cap m d c)
    (hCheck : checkTerm fuel prog bound stage false ctx (.lam body)
      (.pi kind mult domVal codCl) = .ok ()) :
    ∃ codTy, applyClosure fuel prog codCl (.neu (.var ctx.lvl)) = .ok codTy ∧
      checkTerm fuel prog bound stage false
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

private theorem sigmaSort_val_spec {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {sA sB : TySort} (hA : sA ≠ .prop) :
    EvalTySem prog Δ lvl ρ
      (.space (if sB == .prop then sA.toNat else Nat.max sA.toNat sB.toNat))
      (SemTy.sortTy (TySort.sigmaSort sA sB)) ∧
    ((.space (if sB == .prop then sA.toNat else Nat.max sA.toNat sB.toNat) :
      Val) = .space 2 ∨
      ∃ (s : TySort) (code : SortedCode prog s),
        SemTyEquiv (SemTy.sortTy (TySort.sigmaSort sA sB)) (SemTy.ofSorted
          code)) := by
  cases sA <;> cases sB <;> first
    | exact False.elim (hA rfl)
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

private theorem not_isPropTy_of_evalTySem_sigma {prog : CProgram} {Δ : DefTable
    prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {m1 m2 : Mult}
    {f : Val} {clEnv : List Val} {sndBody : Term} {T : SemTy prog}
    (h : EvalTySem prog Δ lvl ρ (.sigma m1 m2 f ⟨clEnv,
      sndBody⟩) T) : ¬ IsPropTy T := by
  obtain ⟨_, _, hA, A, B, _, _, _, _, _, _, hEq⟩ := evalTySem_inv_sigma h
  exact fun hP => not_isPropTy_sigma A hA B (hP.of_equiv (SemTyEquiv.symm hEq))

private theorem not_isPropTy_of_evalTySem_liftTy {prog : CProgram} {Δ : DefTable
    prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {d : Nat} {t : Val} {T : SemTy prog}
    (h : EvalTySem prog Δ lvl ρ (.liftTy d t) T) : ¬ IsPropTy T := by
  obtain ⟨_, _, A, hLift, _, _, hEq⟩ := evalTySem_inv_liftTy h
  exact fun hP =>
    not_isPropTy_lift d A hLift (hP.of_equiv (SemTyEquiv.symm hEq))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
mutual
  private theorem inferTerm_sem_sound {fuel : Nat} {prog : CProgram} {bound :
      Nat}
      {Δ : DefTable prog}
      (hProg : progSpaceBounded 2 prog = true)
      (hDefValid : DefTableValid prog Δ)
      (hDefCov : DefTableCovers prog bound Δ)
      {stage : CheckStage} {lvl : Nat} {ctx : CheckCtx}
      {vs : List (Σ T : SemTy prog, SemVal T)}
      {S : List (SemEntry prog) → (Nat → SemEntry prog) → Prop}
      (hCtxSp : CtxSpaceLe lvl ctx)
      (hBundle : CtxBundle prog Δ lvl ctx vs S)
      {t : Term} {tyVal : Val}
      (hMax : termMaxSort t ≤ 2)
      (hInfer : inferTerm fuel prog bound stage false ctx t = .ok tyVal) :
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
          checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hMaxP hChk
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
          checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hMaxC hChk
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
    | .pair _ _ _ _ => subst hTerm; simp [inferTerm] at hInfer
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
            have hPure : d.piKind = .pure := by
              cases hK : d.piKind with
              | pure => rfl
              | cap => simp [hK] at hNotCap
            rw [hPure] at hInfer
            obtain ⟨e, hDelta⟩ := hDefCov id hIdLt d hDef hPure
            obtain ⟨d', hDef', _, hBodySEv, sDef, tySv, tyC, hTySEv, hTyEq⟩ :=
              hDefValid id e hDelta
            have hDEq : d' = d := Option.some.inj (hDef'.symm.trans hDef)
            subst hDEq
            refine Or.inr (Or.inr ⟨e.ty, e.sv, ?_,
              Or.inr ⟨sDef, SortedCode.unpack sDef tySv, SemTyEquiv.symm hTyEq⟩,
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
        checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hMaxL hChkL
        .intTy hIntTy ⟨.s0, _, SemTyEquiv.refl _⟩
      obtain ⟨svR, hSEvR⟩ :=
        checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hMaxR hChkR
        .intTy hIntTy ⟨.s0, _, SemTyEquiv.refl _⟩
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
            exact ⟨.bool b, SEval.ofRaw (.primBinCmp (op :=
              op0) hEval hRL hTL hVL hRR hTR hVR)⟩⟩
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
            exact ⟨.intLit ⟨ty, res⟩, SEval.ofRaw (.primBinInt (op :=
              op0) hEval hRL hTL hVL hRR hTR hVR)⟩⟩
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
        checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hMaxL hChkL
        .intTy hIntTy ⟨.s0, _, SemTyEquiv.refl _⟩
      obtain ⟨svR, hSEvR⟩ :=
        checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hMaxR hChkR
        .intTy hIntTy ⟨.s0, _, SemTyEquiv.refl _⟩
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
        checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hMaxNz
        hChkNz (.isTrue hRValSp.neZeroVal) hNzTy ⟨.prop, _, SemTyEquiv.refl _⟩
      obtain ⟨svNov, hSEvNov⟩ :=
        checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hMaxNov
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
            SEval.ofRaw (.divUnchecked hRL hTL hVL hRR hTR hVR
              hRNz hTNz hVNz hRNov hTNov hVNov hNz hOv)⟩⟩)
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
          rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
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
              checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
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
          rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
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
              checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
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
              (codSort : Val) (hCodInf : inferTerm fuel prog bound .erased false
                (ctx.pushFresh mult' domV false) cod = .ok codSort)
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
                Nat.le_trans ((inferTerm_space_bound hProg (hCtxSp.pushFresh
                  hBundle.lvl_eq hDomVSp) hMaxCod hCodInf).1 m rfl) hMaxCod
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
                  (hCtxSp.pushFresh hBundle.lvl_eq hDomVSp) hB' hMaxCod hCodInf
                  with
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
                  (hCtxSp.pushFresh hBundle.lvl_eq hDomVSp) hB' hMaxCod hCodInf
                  with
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
              hMaxDom hDomInf with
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
                hMaxDom hDomInf with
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
    | .sigma m1 m2 aTerm bTerm =>
      subst hTerm; unfold inferTerm at hInfer
      split at hInfer
      · cases hInfer
      · obtain ⟨aSort, hAInf, h1⟩ := except_bind_ok hInfer
        have hMaxA : termMaxSort aTerm ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
        have hMaxB : termMaxSort bTerm ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2
        obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
        cases aSort with
        | space n =>
          obtain ⟨aV, hAEv, h2⟩ := except_bind_ok h1
          obtain ⟨bSort, hBInf, hRet⟩ := except_bind_ok h2
          rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
            hMaxA hAInf with
            hCap | hP | ⟨TA, svA, hTASem, _, hASEv⟩
          · cases hCap
          · obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv0 ρ0 hS0
            exact False.elim (not_isPropTy_of_evalTySem_space hTy0 hProp0)
          · obtain ⟨sA, hANe, hANat, hTAEq⟩ :=
              sortOfSpace_spec (hTASem sEnv0 ρ0 hS0)
            let qA := hTAEq.transport svA
            have hQA : SemValEquiv TA (SemTy.sortTy sA) svA qA :=
              hTAEq.transport_spec svA
            let A := SortedCode.unpack sA qA
            have hASEv' : ∀ sEnv ρ, S sEnv ρ → ∃ c,
              SEval prog Δ sEnv aTerm (SemTy.sortTy sA) A.pack c := by
              intro sEnv ρ hS; obtain ⟨c, hEv⟩ := hASEv sEnv ρ hS
              rw [SortedCode.pack_unpack]; exact ⟨c, SEval.cast hEv hTAEq hQA⟩
            have hAVSp : ValSpaceLe 1 lvl aV :=
              eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hMaxA) hAEv
            have hATySem : ∀ sEnv ρ, S sEnv ρ →
              EvalTySem prog Δ lvl ρ aV (SemTy.ofSorted A) := by
              intro sEnv ρ hS
              obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
              obtain ⟨c, hEv⟩ := hASEv' sEnv ρ hS
              exact .sort (eval_sound_sem hDefValid hAEv hCtx.2.2.1 hEv)
                (SortedCode.unpack_pack A)
            cases bSort with
            | space m =>
              simp only [Except.ok.injEq] at hRet; subst hRet
              have hmLe : m ≤ 2 :=
                Nat.le_trans ((inferTerm_space_bound hProg (hCtxSp.pushFresh
                  hBundle.lvl_eq hAVSp) hMaxB hBInf).1 m rfl) hMaxB
              obtain ⟨sB, hBNe, hBNat⟩ := sortOfNatLe2 hmLe
              have hBAll : ∀ (a : SemVal (SemTy.ofSorted A)),
                  ∃ B : SortedCode prog sB,
                    ∀ sEnv ρ cArg (hRel : (SemTy.ofSorted A).toSemType.valRel
                      cArg a), S sEnv ρ →
                      ∃ cB, SEval prog Δ (⟨SemTy.ofSorted A, a, cArg,
                        hRel⟩ :: sEnv)
                        bTerm (SemTy.sortTy sB) B.pack cB := by
                intro a
                have hB' := hBundle.pushFresh (mult := m1) hATySem a
                rcases inferTerm_sem_sound hProg hDefValid hDefCov
                  (hCtxSp.pushFresh hBundle.lvl_eq hAVSp) hB' hMaxB hBInf with
                  hCap | hP | ⟨TB, svB, hTBSem, _, hBSEv⟩
                · cases hCap
                · obtain ⟨sEnv', ρ', hS'⟩ := hB'.1
                  obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv' ρ' hS'
                  exact False.elim (not_isPropTy_of_evalTySem_space hTy0 hProp0)
                · obtain ⟨sEnv', ρ', hS'⟩ := hB'.1
                  have hTBEq :=
                    sortTy_eq_of_space hBNe hBNat (hTBSem sEnv' ρ' hS')
                  let qB := hTBEq.transport svB
                  have hQB : SemValEquiv TB (SemTy.sortTy sB) svB qB :=
                    hTBEq.transport_spec svB
                  refine ⟨SortedCode.unpack sB qB, fun sEnv ρ cArg hRel hS =>
                    ?_⟩
                  obtain ⟨cB, hEvB⟩ := hBSEv _ _ ⟨sEnv, ρ, cArg, hRel, rfl, rfl,
                    hS⟩
                  rw [SortedCode.pack_unpack]
                  exact ⟨cB, SEval.cast hEvB hTBEq hQB⟩
              let B : SemVal (SemTy.ofSorted A) → SortedCode prog sB :=
                fun a => Classical.choose (hBAll a)
              have hBSpec := fun a => Classical.choose_spec (hBAll a)
              subst hANat; subst hBNat
              have hNotPropB : (sB == .prop) = false := by
                cases sB <;> first | exact False.elim (hBNe rfl) | rfl
              have hSigSpec := sigmaSort_val_spec (prog := prog) (Δ :=
                Δ) (lvl := lvl) (ρ := ρ0) hANe (sB := sB)
              simp only [hNotPropB, Bool.false_eq_true, ↓reduceIte] at hSigSpec
              refine Or.inr (Or.inr ⟨SemTy.sortTy (TySort.sigmaSort sA sB),
                (SortedCode.mkSigma m1 m2 A hANe B).pack,
                fun _ ρ _ => by
                  have hS := (sigmaSort_val_spec (prog := prog) (Δ := Δ) (lvl :=
                    lvl) (ρ := ρ) hANe (sB := sB)).1
                  simpa [hNotPropB] using hS,
                hSigSpec.2,
                fun sEnv ρ hS => ?_⟩)
              obtain ⟨cA, hEvA⟩ := hASEv' sEnv ρ hS
              exact seval_sigma_of_body hEvA (fun a cArg hRel =>
                hBSpec a sEnv ρ cArg hRel hS)
            | prop =>
              dsimp only at hRet; split at hRet
              · cases hRet
              · simp only [Except.ok.injEq] at hRet; subst hRet
                have hBAll : ∀ (a : SemVal (SemTy.ofSorted A)),
                    ∃ B : SortedCode prog .prop,
                      ∀ sEnv ρ cArg (hRel : (SemTy.ofSorted A).toSemType.valRel
                        cArg a), S sEnv ρ →
                        ∃ cB, SEval prog Δ (⟨SemTy.ofSorted A, a, cArg,
                          hRel⟩ :: sEnv)
                          bTerm (SemTy.sortTy .prop) B.pack cB := by
                  intro a
                  have hB' := hBundle.pushFresh (mult := m1) hATySem a
                  rcases inferTerm_sem_sound hProg hDefValid hDefCov
                    (hCtxSp.pushFresh hBundle.lvl_eq hAVSp) hB' hMaxB hBInf with
                    hCap | hP | ⟨TB, svB, hTBSem, _, hBSEv⟩
                  · cases hCap
                  · obtain ⟨sEnv', ρ', hS'⟩ := hB'.1
                    obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv' ρ' hS'
                    exact False.elim (not_isPropTy_of_evalTySem_prop hTy0
                      hProp0)
                  · obtain ⟨sEnv', ρ', hS'⟩ := hB'.1
                    have hTBEq : SemTyEquiv TB (SemTy.sortTy .prop) :=
                      SemTyEquiv.symm (evalTySem_inv_base.2.2.2.2 (hTBSem sEnv'
                        ρ' hS'))
                    let qB := hTBEq.transport svB
                    have hQB : SemValEquiv TB (SemTy.sortTy .prop) svB qB :=
                      hTBEq.transport_spec svB
                    refine ⟨SortedCode.unpack .prop qB,
                      fun sEnv ρ cArg hRel hS => ?_⟩
                    obtain ⟨cB, hEvB⟩ := hBSEv _ _ ⟨sEnv, ρ, cArg, hRel, rfl,
                      rfl, hS⟩
                    rw [SortedCode.pack_unpack]
                    exact ⟨cB, SEval.cast hEvB hTBEq hQB⟩
                let B : SemVal (SemTy.ofSorted A) → SortedCode prog .prop :=
                  fun a => Classical.choose (hBAll a)
                have hBSpec := fun a => Classical.choose_spec (hBAll a)
                subst hANat
                have hSigSpec := sigmaSort_val_spec (prog := prog) (Δ :=
                  Δ) (lvl := lvl) (ρ := ρ0) hANe (sB := .prop)
                simp only [beq_self_eq_true, ↓reduceIte] at hSigSpec
                refine Or.inr (Or.inr ⟨SemTy.sortTy (TySort.sigmaSort sA .prop),
                  (SortedCode.mkSigma m1 m2 A hANe B).pack,
                  fun _ ρ _ => by
                    have hS := (sigmaSort_val_spec (prog := prog) (Δ :=
                      Δ) (lvl := lvl) (ρ := ρ) hANe (sB := .prop)).1
                    simpa using hS,
                  hSigSpec.2,
                  fun sEnv ρ hS => ?_⟩)
                obtain ⟨cA, hEvA⟩ := hASEv' sEnv ρ hS
                exact seval_sigma_of_body hEvA (fun a cArg hRel =>
                  hBSpec a sEnv ρ cArg hRel hS)
            | _ => cases hRet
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
            (inferTerm_space_bound hProg hCtxSp hMaxTy hTyInf).1 n rfl
          have hSumLe : n + delta ≤ 2 := by simp [termMaxSort] at hMax; omega
          rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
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
            rcases (inferTerm_space_bound hProg hCtxSp hMaxFn hFnInf).2 with hV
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
              hMaxArg hChkArg hDomSp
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
            obtain ⟨cl, hClEq, hCl⟩ :=
              (SortedCode.mkPi_valRel cFn f).mp hFnSEv'.toRel
            subst hClEq
            obtain ⟨cRes, hCEvRes, _⟩ := hCl a cA hEvArg.toRel
            have hArgValEv := eval_sound_sem hDefValid hArgEv hCtx.2.2.1 hEvArg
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
              SEval.ofRaw (.app hRawFn hTf hVf hRawArg hTa hVa hCEvRes)⟩
          rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
            hMaxFn hFnInf with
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
                hMaxArg hChkArg hDomSp hDomAll ⟨sA0, A0, SemTyEquiv.refl _⟩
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
                obtain ⟨cl, hClEq, hCl⟩ :=
                  (SortedCode.mkPi_valRel cFn f0).mp hFnSEv'.toRel
                subst hClEq
                obtain ⟨cRes, hCEvRes, _⟩ := hCl a0 cA hEvArg.toRel
                obtain ⟨_, _, hRawFn, hTf, hVf⟩ := hFnSEv'
                obtain ⟨_, _, hRawArg, hTa, hVa⟩ := hEvArg
                exact ⟨cRes,
                  SEval.ofRaw (.app hRawFn hTf hVf hRawArg hTa hVa hCEvRes)⟩
      | _ => cases h1
    | .fst m1 m2 pTerm =>
      subst hTerm; unfold inferTerm at hInfer
      obtain ⟨pTy, hPInf, h1⟩ := except_bind_ok hInfer
      have hMaxP : termMaxSort pTerm ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax
      obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
      cases pTy with
      | sigma m1' m2' fstTy sndCl =>
        rcases sndCl with ⟨clEnv, sndBody⟩
        dsimp only at h1; split at h1
        · cases h1
        · rename_i hMults
          simp only [Bool.or_eq_true, not_or] at hMults
          have hm1 := mult_bne_false hMults.1; have hm2 :=
            mult_bne_false hMults.2
          subst hm1; subst hm2
          split at h1
          · cases h1
          · simp only [Except.ok.injEq] at h1; subst h1
            rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
              hMaxP hPInf with
              hCap | hP | ⟨TP, svP, hPTySem, _, hPSEv⟩
            · cases hCap
            · obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv0 ρ0 hS0
              exact False.elim (not_isPropTy_of_evalTySem_sigma hTy0 hProp0)
            · obtain ⟨sA0, sB0, hA0, A0, B0, _, _, _, _, _, _, hSigEq0⟩ :=
                evalTySem_inv_sigma (hPTySem sEnv0 ρ0 hS0)
              have hSigSym0 := SemTyEquiv.symm hSigEq0
              let p0 := hSigSym0.transport svP
              have hP0 : SemValEquiv TP (SemTy.ofSorted (SortedCode.mkSigma m1
                m2 A0 hA0 B0)) svP p0 :=
                hSigSym0.transport_spec svP
              refine Or.inr (Or.inr ⟨SemTy.ofSorted A0,
                (SortedCode.mkSigma_toPair p0).1, ?_,
                Or.inr ⟨sA0, A0, SemTyEquiv.refl _⟩, ?_⟩)
              · intro sEnv ρ hS
                obtain ⟨_, _, _, A, _, _, _, _, hFst, _, _, hSigEq⟩ :=
                  evalTySem_inv_sigma (hPTySem sEnv ρ hS)
                obtain ⟨_, _, hDomEq, _⟩ :=
                  SortedCode.mkSigma_equiv_inv (SemTyEquiv.trans hSigEq0
                    (SemTyEquiv.symm hSigEq))
                exact .sort hFst (SemTyEquiv.trans (SortedCode.unpack_pack A)
                  (SemTyEquiv.symm hDomEq))
              · intro sEnv ρ hS
                obtain ⟨cP, hEvP⟩ := hPSEv sEnv ρ hS
                have hEvP' := SEval.cast hEvP hSigSym0 hP0
                obtain ⟨cA, cB, hCEq, _, _⟩ :=
                  (SortedCode.mkSigma_valRel cP p0).mp hEvP'.toRel
                subst hCEq
                obtain ⟨_, _, hRawP, hTp, hVp⟩ := hEvP'
                exact ⟨cA, SEval.ofRaw (.fst hRawP hTp hVp)⟩
      | _ => cases h1
    | .snd m1 m2 pTerm =>
      subst hTerm; unfold inferTerm at hInfer
      obtain ⟨pTy, hPInf, h1⟩ := except_bind_ok hInfer
      have hMaxP : termMaxSort pTerm ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax
      obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
      cases pTy with
      | sigma m1' m2' fstTy sndCl =>
        rcases sndCl with ⟨clEnv, sndBody⟩
        dsimp only at h1; split at h1
        · cases h1
        · rename_i hMults
          simp only [Bool.or_eq_true, not_or] at hMults
          have hm1 := mult_bne_false hMults.1; have hm2 :=
            mult_bne_false hMults.2
          subst hm1; subst hm2
          split at h1
          · cases h1
          · obtain ⟨pVal, hPEv, h2⟩ := except_bind_ok h1
            obtain ⟨pFst, hFst, hSndApp⟩ := except_bind_ok h2
            rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
              hMaxP hPInf with
              hCap | hP | ⟨TP, svP, hPTySem, _, hPSEv⟩
            · cases hCap
            · obtain ⟨T0, _, _, hProp0, hTy0, _⟩ := hP sEnv0 ρ0 hS0
              exact False.elim (not_isPropTy_of_evalTySem_sigma hTy0 hProp0)
            · obtain ⟨sA0, sB0, hA0, A0, B0, _, _, _, _, _, _, hSigEq0⟩ :=
                evalTySem_inv_sigma (hPTySem sEnv0 ρ0 hS0)
              have hSigSym0 := SemTyEquiv.symm hSigEq0
              let p0 := hSigSym0.transport svP
              have hP0 : SemValEquiv TP (SemTy.ofSorted (SortedCode.mkSigma m1
                m2 A0 hA0 B0)) svP p0 :=
                hSigSym0.transport_spec svP
              refine Or.inr (Or.inr ⟨SemTy.ofSorted (B0
                (SortedCode.mkSigma_toPair p0).1),
                (SortedCode.mkSigma_toPair p0).2, ?_,
                Or.inr ⟨sB0, B0 (SortedCode.mkSigma_toPair p0).1,
                  SemTyEquiv.refl _⟩, ?_⟩)
              · intro sEnv ρ hS
                obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
                obtain ⟨_, _, hA, A, B, sEnvCl, _, _, _, hClE, hClS, hSigEq⟩ :=
                  evalTySem_inv_sigma (hPTySem sEnv ρ hS)
                have hSig0S := SemTyEquiv.trans hSigEq0 (SemTyEquiv.symm hSigEq)
                obtain ⟨_, _, _, hCodEq⟩ := SortedCode.mkSigma_equiv_inv hSig0S
                let pS := hSig0S.transport p0
                have hPS : SemValEquiv (SemTy.ofSorted (SortedCode.mkSigma m1 m2
                  A0 hA0 B0))
                    (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B)) p0 pS :=
                  hSig0S.transport_spec p0
                obtain ⟨hFstV, _⟩ := SortedCode.mkSigma_valEq_proj hSig0S hPS
                obtain ⟨cP, hEvP⟩ := hPSEv sEnv ρ hS
                have hEvPS := SEval.cast hEvP (SemTyEquiv.symm hSigEq)
                  (SemValEquiv.trans hSigSym0 hSig0S hP0 hPS)
                obtain ⟨cA, cB, hCEq, _, _⟩ :=
                  (SortedCode.mkSigma_valRel cP pS).mp hEvPS.toRel
                subst hCEq
                have hPValEv := eval_sound_sem hDefValid hPEv hCtx.2.2.1 hEvPS
                have hPFstEv := fstVal_sound_sem hFst hPValEv
                have hSndTyEv :=
                  applyClosure_sound_sem hDefValid hPFstEv.toEvalVal.2 hSndApp
                  hClE hPFstEv (hClS _ cA hPFstEv.toEvalVal.2)
                exact .sort hSndTyEv (SemTyEquiv.trans (SortedCode.unpack_pack
                  _)
                  (SemTyEquiv.symm (hCodEq _ _ hFstV)))
              · intro sEnv ρ hS
                obtain ⟨cP, hEvP⟩ := hPSEv sEnv ρ hS
                have hEvP' := SEval.cast hEvP hSigSym0 hP0
                obtain ⟨cA, cB, hCEq, _, _⟩ :=
                  (SortedCode.mkSigma_valRel cP p0).mp hEvP'.toRel
                subst hCEq
                obtain ⟨_, _, hRawP, hTp, hVp⟩ := hEvP'
                exact ⟨cB, SEval.ofRaw (.snd hRawP hTp hVp)⟩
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
        rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hMaxV
          hVInf with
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
            exact ⟨cIn, SEval.ofRaw (.lower hRawV hTv hVv)⟩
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
            Nat.le_trans ((inferTerm_space_bound hProg (hCtxSp.pushFresh
              hBundle.lvl_eq .unitTy) hMaxM hMInf).1 n rfl) hMaxM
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
              hBundle.lvl_eq .unitTy) hB' hMaxM hMInf with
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
            checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hMaxS
            hChkS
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
              (EvalValListSem.consSem (EvalValSem.ofRaw .unitLit) hCtx.2.2.1)
                hEvM
            exact .sort hEv (SortedCode.unpack_pack _)
          obtain ⟨svB, hSEvB⟩ :=
            checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hMaxB
            hChkB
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
              (EvalValListSem.consSem hSV hCtx.2.2.1) hEvM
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
      cases mSort with
      | space n =>
        dsimp only at h1; split at h1
        · cases h1
        · obtain ⟨_, hChkS, h2⟩ := except_bind_ok h1
          obtain ⟨scrutVal, hScrutEv, h3⟩ := except_bind_ok h2
          obtain ⟨thenTy, hThenTyEv, h4⟩ := except_bind_ok h3
          obtain ⟨_, hChkT, h5⟩ := except_bind_ok h4
          obtain ⟨elseTy, hElseTyEv, h6⟩ := except_bind_ok h5
          obtain ⟨_, hChkE, hResEv⟩ := except_bind_ok h6
          have hnLe : n ≤ 2 :=
            Nat.le_trans ((inferTerm_space_bound hProg (hCtxSp.pushFresh
              hBundle.lvl_eq .boolTy) hMaxM hMInf).1 n rfl) hMaxM
          obtain ⟨sM, hMNe, hMNat⟩ := sortOfNatLe2 hnLe
          have hBoolTy : ∀ sEnv ρ, S sEnv ρ →
            EvalTySem prog Δ lvl ρ .boolTy SemTy.bool :=
            fun _ _ _ => .sort (EvalValSem.ofRaw .boolTy)
              (SortedCode.unpack_pack _)
          have hMAll : ∀ b : SemVal (SemTy.bool (prog := prog)),
              ∃ M : SortedCode prog sM,
                ∀ sEnv ρ cB (hRel : SemTy.bool.toSemType.valRel cB b),
                  S sEnv ρ →
                  ∃ cM, SEval prog Δ (⟨SemTy.bool, b, cB, hRel⟩ :: sEnv)
                    motive (SemTy.sortTy sM) M.pack cM := by
            intro b
            have hB' := hBundle.pushFresh (mult := .many) hBoolTy b
            rcases inferTerm_sem_sound hProg hDefValid hDefCov (hCtxSp.pushFresh
              hBundle.lvl_eq .boolTy) hB' hMaxM hMInf with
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
          let M : SemVal (SemTy.bool (prog := prog)) → SortedCode prog sM :=
            fun b => Classical.choose (hMAll b)
          have hMSpec := fun b => Classical.choose_spec (hMAll b)
          obtain ⟨svS, hSEvS⟩ :=
            checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hMaxS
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
                  hCtx.2.2.1) hEvM
              exact EvalTySem.extend (.sort hEv (SortedCode.unpack_pack _)) eP
            obtain ⟨svT, hSEvT⟩ := checkTerm_sem_sound hProg hDefValid hDefCov
              (hCtxSp.pushFresh hBundle.lvl_eq hScrutSp.boolPathPremise) hBT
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
                (EvalValListSem.consSem hSV hCtx.2.2.1) hEvM)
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
                  hCtx.2.2.1) hEvM
              exact EvalTySem.extend (.sort hEv (SortedCode.unpack_pack _)) eP
            obtain ⟨svE, hSEvE⟩ := checkTerm_sem_sound hProg hDefValid hDefCov
              (hCtxSp.pushFresh hBundle.lvl_eq hScrutSp.boolPathPremise) hBE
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
                (EvalValListSem.consSem hSV hCtx.2.2.1) hEvM)
                  (SortedCode.unpack_pack _)
            · intro sEnv ρ hS
              obtain ⟨cS, hEvS⟩ := hSEvS sEnv ρ hS
              obtain ⟨cE, hEvE⟩ :=
                hSEvE (eP :: sEnv) (updateAssign ρ lvl eP) ⟨sEnv, ρ, rfl, rfl,
                hS⟩
              exact ⟨cE, seval_boolRecFalse_mk (fun b0 cB hRel =>
                hMSpec b0 sEnv ρ cB hRel hS) hEvS hEvE⟩
      | _ => cases h1
    | .neverRec motive scrut =>
      subst hTerm; unfold inferTerm at hInfer
      obtain ⟨mSort, _, h1⟩ := except_bind_ok hInfer
      have hMaxS : termMaxSort scrut ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2
      cases mSort with
      | space n =>
        dsimp only at h1; split at h1
        · cases h1
        · obtain ⟨_, hChkS, _⟩ := except_bind_ok h1
          obtain ⟨svS, _⟩ :=
            checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hMaxS
            hChkS
            .neverTy (T := SemTy.never)
            (fun _ _ _ => .sort (EvalValSem.ofRaw .neverTy)
              (SortedCode.unpack_pack _))
            ⟨.s0, _, SemTyEquiv.refl _⟩
          exact SemVal.elimNever svS
      | _ => cases h1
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
        checkLetHeader_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hMaxTy
          hMaxVal hHdr
      have hTySpOr :=
        (inferTerm_space_bound hProg hCtxSpSame hMaxBody hBodyInf).2
      have hDropEvalTy : ∀ {T : SemTy prog} {ρ : Nat →
        SemEntry prog} {e : SemEntry prog},
          EvalTySem prog Δ (lvl + 1) (updateAssign ρ lvl e) tyVal T →
          EvalTySem prog Δ lvl ρ tyVal T := by
        intro T ρ e hEv
        rcases hTySpOr with h1 | ⟨n, rfl, _⟩
        · exact hEv.strengthen h1
        · exact hEv.strengthen (.space (Nat.le_refl n))
      rcases inferTerm_sem_sound hProg hDefValid hDefCov (hCtxSpSame.mono_lvl
        (Nat.le_succ lvl)) hB' hMaxBody hBodyInf with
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
  termination_by (termSize t, (0 : Nat))
  decreasing_by
    all_goals
      (try subst hTerm)
      (try dsimp [termSize] at *)
      simp_wf
      try omega

  private theorem checkLetHeader_sem_sound {fuel : Nat} {prog : CProgram}
      {bound : Nat}
      {Δ : DefTable prog}
      (hProg : progSpaceBounded 2 prog = true)
      (hDefValid : DefTableValid prog Δ)
      (hDefCov : DefTableCovers prog bound Δ)
      {stage : CheckStage} {lvl : Nat} {ctx ctx' : CheckCtx}
      {vs : List (Σ T : SemTy prog, SemVal T)}
      {S : List (SemEntry prog) → (Nat → SemEntry prog) → Prop}
      (hCtxSp : CtxSpaceLe lvl ctx)
      (hBundle : CtxBundle prog Δ lvl ctx vs S)
      {mult : Mult} {ty val : Term}
      (hMaxTy : termMaxSort ty ≤ 2) (hMaxVal : termMaxSort val ≤ 2)
      (hHdr : checkLetHeader fuel prog bound stage false ctx mult ty val = .ok
        ctx') :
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
        rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hMaxTy
          hTyInf with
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
            checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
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
        rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hMaxTy
          hTyInf with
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
            checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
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

  private theorem checkTerm_sem_sound {fuel : Nat} {prog : CProgram} {bound :
      Nat}
      {Δ : DefTable prog}
      (hProg : progSpaceBounded 2 prog = true)
      (hDefValid : DefTableValid prog Δ)
      (hDefCov : DefTableCovers prog bound Δ)
      {stage : CheckStage} {lvl : Nat} {ctx : CheckCtx}
      {vs : List (Σ T : SemTy prog, SemVal T)}
      {S : List (SemEntry prog) → (Nat → SemEntry prog) → Prop}
      (hCtxSp : CtxSpaceLe lvl ctx)
      (hBundle : CtxBundle prog Δ lvl ctx vs S)
      {t : Term} {expected : Val} {T : SemTy prog}
      (hMax : termMaxSort t ≤ 2)
      (hCheck : checkTerm fuel prog bound stage false ctx t expected = .ok ())
      (hExpSp : ValSpaceLe 1 lvl expected)
      (hExp : ∀ sEnv ρ, S sEnv ρ → EvalTySem prog Δ lvl ρ expected T)
      (hNotSp2 : ∃ (s : TySort) (code : SortedCode prog s),
        SemTyEquiv T (SemTy.ofSorted code)) :
      ∃ sv : SemVal T, ∀ sEnv ρ, S sEnv ρ → ∃ c, SEval prog Δ sEnv t T sv c :=
        by
    by_cases hSpecial : (∃ body, t = .lam body) ∨
        (∃ mult ty val body, t = .letIn mult ty val body) ∨
        (∃ m1 m2 a b, t = .pair m1 m2 a b) ∨
        (∃ v, t = .lift v)
    · rcases hSpecial with ⟨body, rfl⟩ | ⟨mult, ty, val, body, rfl⟩ |
        ⟨m1, m2, aTerm, bTerm, rfl⟩ | ⟨vTerm, rfl⟩
      · -- `.lam body`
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
                  (hCtxSp.pushFresh hBundle.lvl_eq hDomSp) hB' hMaxB hChkBody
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
                (hCtxSp.pushFresh hBundle.lvl_eq hDomSp) hB' hMaxB hChkBody
                  hCodTySp hCodTySem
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
        unfold checkTerm at hCheck
        obtain ⟨ctx', hHdr, hChkBody⟩ := except_bind_ok hCheck
        have hMaxTy : termMaxSort ty ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
        have hMaxVal : termMaxSort val ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2.1
        have hMaxBody : termMaxSort body ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2.2
        obtain ⟨sA, A, svV, hCtxSpSame, hValSEv, hB'⟩ :=
          checkLetHeader_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hMaxTy
            hMaxVal hHdr
        have hExp' : ∀ sEnv' ρ',
            (∃ sEnv ρ cV, ∃ (hRel : (SemTy.ofSorted A).toSemType.valRel cV svV),
              sEnv' = ⟨SemTy.ofSorted A, svV, cV, hRel⟩ :: sEnv ∧
              ρ' = updateAssign ρ lvl ⟨SemTy.ofSorted A, svV, cV, hRel⟩ ∧
              S sEnv ρ ∧ SEval prog Δ sEnv val (SemTy.ofSorted A) svV cV) →
            EvalTySem prog Δ (lvl + 1) ρ' expected T := by
          rintro _ _ ⟨sEnv, ρ, cV, hRel, rfl, rfl, hS, _⟩
          exact (hExp sEnv ρ hS).extend ⟨SemTy.ofSorted A, svV, cV, hRel⟩
        obtain ⟨svB, hBodySEv⟩ := checkTerm_sem_sound hProg hDefValid hDefCov
          (hCtxSpSame.mono_lvl (Nat.le_succ lvl)) hB'
          hMaxBody hChkBody (hExpSp.mono_lvl (Nat.le_succ lvl)) hExp' hNotSp2
        refine ⟨svB, fun sEnv ρ hS => ?_⟩
        obtain ⟨cV, hEvV⟩ := hValSEv sEnv ρ hS
        have hRelV := hEvV.toRel
        obtain ⟨cB, Tb0, sb0, hRawB, hTb0, hVb0⟩ :=
          hBodySEv _ _ ⟨sEnv, ρ, cV, hRelV, rfl, rfl, hS, hEvV⟩
        obtain ⟨_, _, hRawV, hTv, hVv⟩ := hEvV
        exact ⟨cB, ⟨Tb0, sb0, .letIn hRawV hTv hVv hRelV hRawB, hTb0, hVb0⟩⟩
      · -- `.pair m1 m2 aTerm bTerm`
        unfold checkTerm at hCheck; dsimp only at hCheck
        have hMaxA : termMaxSort aTerm ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
        have hMaxB : termMaxSort bTerm ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2
        cases expected with
        | sigma m1' m2' fstTy sndCl =>
          rcases sndCl with ⟨clEnv, sndBody⟩
          dsimp only at hCheck; split at hCheck
          · cases hCheck
          · rename_i hMults
            simp only [Bool.or_eq_true, not_or] at hMults
            have hm1 := mult_bne_false hMults.1; have hm2 :=
              mult_bne_false hMults.2
            subst hm1; subst hm2
            obtain ⟨_, hChkA, h1⟩ := except_bind_ok hCheck
            obtain ⟨aVal, hAEv, h2⟩ := except_bind_ok h1
            obtain ⟨sndTy, hSndApp, hChkB⟩ := except_bind_ok h2
            have hAAllow : (if m1 == .zero then false else false) = false := by
              cases m1 <;> rfl
            have hBAllow : (if m2 == .zero then false else false) = false := by
              cases m2 <;> rfl
            rw [hAAllow] at hChkA; rw [hBAllow] at hChkB
            cases hExpSp with | sigma hFstSp hClSp hSndSp =>
            have hAValSp : ValSpaceLe 1 lvl aVal :=
              eval_valSpaceLe hProg hCtxSp.1 (termSpaceLe_of_maxSort hMaxA) hAEv
            have hSndTySp : ValSpaceLe 1 lvl sndTy :=
              applyClosure_valSpaceLe hProg hClSp hSndSp hAValSp hSndApp
            obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
            obtain ⟨sA0, sB0, hA0, A0, B0, _, _, _, _, _, _, hSigEq0⟩ :=
              evalTySem_inv_sigma (hExp sEnv0 ρ0 hS0)
            have hFstAll : ∀ sEnv ρ, S sEnv ρ →
              EvalTySem prog Δ lvl ρ fstTy (SemTy.ofSorted A0) := by
              intro sEnv ρ hS
              obtain ⟨_, _, _, A, _, _, _, _, hF, _, _, hSigEq⟩ :=
                evalTySem_inv_sigma (hExp sEnv ρ hS)
              obtain ⟨_, _, hDomEq, _⟩ :=
                SortedCode.mkSigma_equiv_inv (SemTyEquiv.trans hSigEq0
                  (SemTyEquiv.symm hSigEq))
              exact .sort hF (SemTyEquiv.trans (SortedCode.unpack_pack A)
                (SemTyEquiv.symm hDomEq))
            obtain ⟨va0, hSEvA⟩ :=
              checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
              hMaxA hChkA hFstSp hFstAll ⟨sA0, A0, SemTyEquiv.refl _⟩
            have hSndAll : ∀ sEnv ρ, S sEnv ρ →
              EvalTySem prog Δ lvl ρ sndTy (SemTy.ofSorted (B0 va0)) := by
              intro sEnv ρ hS
              obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
              obtain ⟨_, _, _, A, B, sEnvCl, _, _, _, hClE, hClS, hSigEq⟩ :=
                evalTySem_inv_sigma (hExp sEnv ρ hS)
              obtain ⟨_, _, hDomEq, hCodEq⟩ :=
                SortedCode.mkSigma_equiv_inv (SemTyEquiv.trans hSigEq0
                  (SemTyEquiv.symm hSigEq))
              let va := hDomEq.transport va0
              have hVaV : SemValEquiv (SemTy.ofSorted A0) (SemTy.ofSorted A) va0
                va :=
                hDomEq.transport_spec va0
              obtain ⟨cA, hEvA⟩ := hSEvA sEnv ρ hS
              have hEvA' := SEval.cast hEvA hDomEq hVaV
              have hAValEv := eval_sound_sem hDefValid hAEv hCtx.2.2.1 hEvA'
              exact .sort (applyClosure_sound_sem hDefValid hEvA'.toRel hSndApp
                hClE hAValEv
                (hClS va cA hEvA'.toRel))
                (SemTyEquiv.trans (SortedCode.unpack_pack (B va))
                  (SemTyEquiv.symm (hCodEq va0 va hVaV)))
            obtain ⟨vb0, hSEvB⟩ :=
              checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
              hMaxB hChkB hSndTySp hSndAll ⟨sB0, B0 va0, SemTyEquiv.refl _⟩
            let p0 := SortedCode.mkSigma_pair (m1 := m1) (m2 := m2) (hA :=
              hA0) va0 vb0
            let sv := hSigEq0.transport p0
            refine ⟨sv, fun sEnv ρ hS => ?_⟩
            obtain ⟨cA, _, _, hRawA, hTa, hVa⟩ := hSEvA sEnv ρ hS
            obtain ⟨cB, _, _, hRawB, hTb, hVb⟩ := hSEvB sEnv ρ hS
            exact ⟨.pair m1 m2 cA cB,
              SEval.cast (SEval.ofRaw (.pair hRawA hTa hVa hRawB hTb hVb))
                hSigEq0 (hSigEq0.transport_spec p0)⟩
        | _ => cases hCheck
      · -- `.lift vTerm`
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
            checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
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
        (fun m1 m2 a b h => hSpecial (Or.inr (Or.inr (Or.inl ⟨m1, m2, a, b,
          h⟩))))
        (fun v h => hSpecial (Or.inr (Or.inr (Or.inr ⟨v, h⟩))))] at hCheck
      obtain ⟨actual, hInf, h1⟩ := except_bind_ok hCheck
      obtain ⟨ok, hConv, h2⟩ := except_bind_ok h1
      cases ok
      · cases h2
      · obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
        obtain ⟨_, hCtx0⟩ := hBundle.2 sEnv0 ρ0 hS0
        rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hMax
          hInf with
          rfl | hP | ⟨TAct, svAct, hActSem, _, hActSEv⟩
        · have hExpCap := conv_cap_right_inv hConv
          rw [hExpCap] at hExp
          exact False.elim (evalTySem_not_cap (hExp sEnv0 ρ0 hS0))
        · obtain ⟨TAct0, svAct0, _, hProp0, hAct0, _⟩ := hP sEnv0 ρ0 hS0
          have hEq0 : SemTyEquiv T TAct0 :=
            conv_sound_ty hDefValid hCtx0.2.2.2.1 hConv (hExp sEnv0 ρ0 hS0)
              hAct0
          have hPropT : IsPropTy T := hProp0.of_equiv (SemTyEquiv.symm hEq0)
          let sv0 := (SemTyEquiv.symm hEq0).transport svAct0
          refine ⟨sv0, fun sEnv ρ hS => ?_⟩
          obtain ⟨_, hCtx⟩ := hBundle.2 sEnv ρ hS
          obtain ⟨TAct, svAct, cAct, _, hAct, hEvAct⟩ := hP sEnv ρ hS
          have hEq :=
            conv_sound_ty hDefValid hCtx.2.2.2.1 hConv (hExp sEnv ρ hS) hAct
          have hEqSym := SemTyEquiv.symm hEq
          have hEv := SEval.cast hEvAct hEqSym (hEqSym.transport_spec svAct)
          rw [hPropT.subsingleton (hEqSym.transport svAct) sv0] at hEv
          exact ⟨cAct, hEv⟩
        · have hEq : SemTyEquiv T TAct :=
            conv_sound_ty hDefValid hCtx0.2.2.2.1 hConv (hExp sEnv0 ρ0 hS0)
              (hActSem sEnv0 ρ0 hS0)
          have hEqSym := SemTyEquiv.symm hEq
          let sv := hEqSym.transport svAct
          refine ⟨sv, fun sEnv ρ hS => ?_⟩
          obtain ⟨cAct, hEvAct⟩ := hActSEv sEnv ρ hS
          exact ⟨cAct, SEval.cast hEvAct hEqSym (hEqSym.transport_spec svAct)⟩
  termination_by (termSize t, (1 : Nat))
  decreasing_by
    all_goals
      (try subst_vars)
      (try dsimp [termSize] at *)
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
    (ctx : CheckCtx) : List CParam → TySort
  | [] => .s0
  | p :: ps =>
    match inferTerm fuel prog bound .erased false ctx p.ty with
    | .ok (.space n) =>
      match eval fuel prog ctx.env p.ty with
      | .ok tyVal =>
        TySort.piSort (natToTySort n)
          (defPiSort fuel prog bound (ctx.pushFresh p.mult tyVal false) ps)
      | .error _ => .s0
    | .ok .prop =>
      match eval fuel prog ctx.env p.ty with
      | .ok tyVal =>
        TySort.piSort .prop
          (defPiSort fuel prog bound (ctx.pushFresh .zero tyVal false) ps)
      | .error _ => .s0
    | _ => .s0

private theorem checkParams_sem_sound {fuel : Nat} {prog : CProgram} {bound :
    Nat}
    {Δ : DefTable prog}
    (hProg : progSpaceBounded 2 prog = true)
    (hDefValid : DefTableValid prog Δ)
    (hDefCov : DefTableCovers prog bound Δ)
    {params : List CParam} {retTy body : Term} :
    ∀ {lvl : Nat} {ctx ctxEnd : CheckCtx}
      {vs : List (Σ T : SemTy prog, SemVal T)}
      {S : List (SemEntry prog) → (Nat → SemEntry prog) → Prop},
    CtxSpaceLe lvl ctx →
    CtxBundle prog Δ lvl ctx vs S →
    (∀ p ∈ params, termMaxSort p.ty ≤ 2) →
    termMaxSort retTy ≤ 2 →
    termMaxSort body ≤ 2 →
    checkParams fuel prog bound .pure ctx params = .ok ctxEnd →
    inferTerm fuel prog bound .erased false ctxEnd retTy = .ok (.space 0) →
    ∀ {retVal : Val},
    eval fuel prog ctxEnd.env retTy = .ok retVal →
    checkTerm fuel prog bound .runtime false ctxEnd body retVal = .ok () →
    ∃ (code : SortedCode prog (defPiSort fuel prog bound ctx params))
      (sv : SemVal (SemTy.ofSorted code)),
      (∀ sEnv ρ, S sEnv ρ → ∃ cTy,
        SEval prog Δ sEnv (buildDefPi .pure params retTy)
          (SemTy.sortTy (defPiSort fuel prog bound ctx params)) code.pack cTy) ∧
      (∀ sEnv ρ, S sEnv ρ → ∃ cB,
        SEval prog Δ sEnv (wrapLams params.length body) (SemTy.ofSorted code) sv
          cB) := by
  induction params with
  | nil =>
    intro lvl ctx ctxEnd vs S hCtxSp hBundle _ hRetMax hBodyMax hPs hRetInf
      retVal hRetEv hBodyChk
    simp only [checkParams, Except.ok.injEq] at hPs; subst hPs
    simp only [defPiSort, buildDefPi, List.length_nil, wrapLams]
    obtain ⟨sEnv0, ρ0, hS0⟩ := hBundle.1
    rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hRetMax
      hRetInf with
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
        exact .sort (eval_sound_sem hDefValid hRetEv hCtx.2.2.1 (SEval.cast hEvR
          hSortEq hQR))
          (SemTyEquiv.refl _)
      obtain ⟨sv, hBodySEv⟩ :=
        checkTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle
        hBodyMax hBodyChk hRetValSp hRetTySem ⟨.s0, code, SemTyEquiv.refl _⟩
      refine ⟨code, sv, fun sEnv ρ hS => ?_, hBodySEv⟩
      obtain ⟨cR, hEvR⟩ := hRSEv sEnv ρ hS
      rw [SortedCode.pack_unpack]
      exact ⟨cR, SEval.cast hEvR hSortEq hQR⟩
  | cons p ps ih =>
    intro lvl ctx ctxEnd vs S hCtxSp hBundle hPsMax hRetMax hBodyMax hPs hRetInf
      retVal hRetEv hBodyChk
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
          Nat.le_trans ((inferTerm_space_bound hProg hCtxSp hPMax hPInf).1 n
            rfl) hPMax
        obtain ⟨hANe, hANat⟩ := natToTySort_spec hnLe
        rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hPMax
          hPInf with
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
            defPiSort fuel prog bound (ctx.pushFresh p.mult tyVal false) ps
          have hDefSortEq : defPiSort fuel prog bound ctx (p :: ps) =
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
                hBodyMax
                hPs' hRetInf hRetEv hBodyChk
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
        rcases inferTerm_sem_sound hProg hDefValid hDefCov hCtxSp hBundle hPMax
          hPInf with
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
            defPiSort fuel prog bound (ctx.pushFresh .zero tyVal false) ps
          have hDefSortEq : defPiSort fuel prog bound ctx (p :: ps) =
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
                hBodyMax
                hPs' hRetInf hRetEv hBodyChk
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

private theorem checkDef_pure_sound {fuel : Nat} {prog : CProgram} {idx : Nat}
    {d : CDef} {Δ : DefTable prog}
    (hProg : progSpaceBounded 2 prog = true)
    (hDefValid : DefTableValid prog Δ)
    (hDefCov : DefTableCovers prog idx Δ)
    (hDefMax : defMaxSort d ≤ 2)
    (hPure : d.piKind = .pure)
    (hChk : checkDef fuel prog idx d = .ok ()) :
    ∃ (s : TySort) (code : SortedCode prog s) (sv : SemVal (SemTy.ofSorted
      code)) (cTy cB : CVal),
      SEval prog Δ [] (buildDefPi .pure d.params d.retTy) (SemTy.sortTy s)
        code.pack cTy ∧
      SEval prog Δ [] (wrapLams d.params.length d.body) (SemTy.ofSorted code) sv
        cB := by
  unfold checkDef at hChk; dsimp only at hChk
  rw [hPure] at hChk
  have hCond : (d.unfold && (PiKind.pure == PiKind.cap)) = false := by
    cases d.unfold <;> rfl
  rw [hCond] at hChk; simp only [Bool.false_eq_true, ↓reduceIte] at hChk
  obtain ⟨ctxEnd, hPs, h1⟩ := except_bind_ok hChk
  obtain ⟨retSort, hRetInf, h2⟩ := except_bind_ok h1
  cases retSort with
  | space n =>
    cases n with
    | zero =>
      obtain ⟨retVal, hRetEv, h3⟩ := except_bind_ok h2
      have hBodyChk : checkTerm fuel prog idx .runtime false ctxEnd d.body
        retVal = .ok () := by
        have hCapFalse : (PiKind.pure == PiKind.cap) = false := rfl
        split at h3
        · split at h3
          · rw [hCapFalse] at h3; exact h3
          · cases h3
        · rw [hCapFalse] at h3; exact h3
      obtain ⟨hPsMax, hRetMax, hBodyMax⟩ := defMaxSort_parts hDefMax
      obtain ⟨code, sv, hTyAll, hBodyAll⟩ :=
        checkParams_sem_sound hProg hDefValid hDefCov CtxSpaceLe.empty
          CtxBundle.empty
          hPsMax hRetMax hBodyMax hPs hRetInf hRetEv hBodyChk
      obtain ⟨cTy, hTy⟩ := hTyAll [] _ ⟨rfl, rfl⟩
      obtain ⟨cB, hB⟩ := hBodyAll [] _ ⟨rfl, rfl⟩
      exact ⟨_, code, sv, cTy, cB, hTy, hB⟩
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
        (∀ id, k ≤ id → Δ id = none) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun _ => none,
      fun _ _ h => (by cases h),
      fun _ h _ _ _ => (by omega),
      fun _ _ => rfl⟩
  | succ k ih =>
    intro hK
    obtain ⟨Δ, hValid, hCov, hNone⟩ := ih (by omega)
    have hKLt : k < prog.defs.size := by omega
    let d := prog.defs[k]'hKLt
    have hDefK : prog.defs[k]? = some d := by simp [d, hKLt]
    cases hKind : d.piKind with
    | cap =>
      refine ⟨Δ, hValid, ?_, fun id hGe => hNone id (by omega)⟩
      intro id hLt d' hDef' hPure'
      by_cases hEq : id = k
      · subst hEq
        rw [hDefK, Option.some.injEq] at hDef'; subst hDef'
        rw [hKind] at hPure'; cases hPure'
      · exact hCov id (by omega) d' hDef' hPure'
    | pure =>
      have hChkDef : checkDef fuel prog k d = .ok () :=
        checkDefsAux_get hAux k (Nat.zero_le _) hKLt
      obtain ⟨s, code, sv, cTy, cB, hTySEv, hBodySEv⟩ :=
        checkDef_pure_sound hProg hValid hCov (progSpaceBounded_def hProg hDefK)
          hKind hChkDef
      let eNew : SemEntry prog := ⟨SemTy.ofSorted code, sv, cB, hBodySEv.toRel⟩
      let Δ' : DefTable prog := fun id => if id = k then some eNew else Δ id
      have hExt : DefTableExtends Δ Δ' := by
        intro id e hDel
        have hNe : id ≠ k := by
          intro hEq; subst hEq
          rw [hNone id (Nat.le_refl _)] at hDel; cases hDel
        simp [Δ', hNe, hDel]
      refine ⟨Δ', ?_, ?_, ?_⟩
      · intro id e hDel'
        by_cases hEq : id = k
        · subst hEq
          simp only [Δ', ↓reduceIte, Option.some.injEq] at hDel'; subst hDel'
          exact ⟨d, hDefK, hKind, SEval.mono hExt hBodySEv,
            ⟨s, code.pack, cTy, SEval.mono hExt hTySEv,
              SortedCode.unpack_pack code⟩⟩
        · simp only [Δ', hEq, ↓reduceIte] at hDel'
          obtain ⟨d0, hD0, hP0, hB0, st0, tySv0, tyC0, hTy0, hEq0⟩ :=
            hValid id e hDel'
          exact ⟨d0, hD0, hP0, SEval.mono hExt hB0,
            ⟨st0, tySv0, tyC0, SEval.mono hExt hTy0, hEq0⟩⟩
      · intro id hLt d' hDef' hPure'
        by_cases hEq : id = k
        · subst hEq; exact ⟨eNew, by simp [Δ']⟩
        · obtain ⟨e, hDel⟩ := hCov id (by omega) d' hDef' hPure'
          exact ⟨e, hExt id e hDel⟩
      · intro id hGe
        have hNe : id ≠ k := by omega
        simp [Δ', hNe, hNone id (by omega)]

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
        have hCond : (mainDef.unfold && (PiKind.pure == PiKind.cap)) = false :=
          by
          cases mainDef.unfold <;> rfl
        rw [hCond] at hChkMain; simp only [Bool.false_eq_true,
          ↓reduceIte] at hChkMain
        obtain ⟨_, hPs, _⟩ := except_bind_ok hChkMain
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

/-- End-to-end trap-freedom for all well-typed pure Core programs with universes
    bounded by `Space 2` (`progSpaceBounded 2 prog = true`), including programs
    that use `divUnchecked` with statically proven nonzero divisors and
    signed division no-overflow contracts. -/
public theorem checkProgram_pure_div_trap_freedom {fuel : Nat}
    {prog : CProgram} {rProg : RProgram} {mainDef : CDef}
    (hSpace : progSpaceBounded 2 prog = true)
    (hMainDef : prog.defs[prog.mainId]? = some mainDef)
    (hMainPure : mainDef.piKind = .pure)
    (hCheck : checkProgram fuel prog = .ok ())
    (hErase : eraseProgram prog = .ok rProg) :
    (∃ v, Fun.Runtime.eval rProg = .ok v) ∧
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
  obtain ⟨Δ, hValid, hCov, _⟩ :=
    checkDefsAux_sound hSpace hAux prog.defs.size (Nat.le_refl _)
  have hMainLt : prog.mainId < prog.defs.size :=
    (Array.getElem?_eq_some_iff.mp hMainDef).1
  obtain ⟨e, hDelta⟩ := hCov prog.mainId hMainLt mainDef hMainDef hMainPure
  obtain ⟨d', hDef', _, hSEv, _⟩ := hValid prog.mainId e hDelta
  rw [hMainDef, Option.some.injEq] at hDef'; subst hDef'
  rw [hMainParams] at hSEv
  exact ceval_main_trap_freedom hErase hMainDef hMainParams hSEv.toCEval

end

end Proof.Core
