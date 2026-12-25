module

public import Proof.Core.Soundness.SemEval

namespace Proof.Core

open Fun.Common
open Fun.Core

noncomputable section

/-! ## Inversion Lemmas and Conversion Soundness (`conv_sound`) -/

public theorem not_semValEquiv_bool_true_false {prog : CProgram} :
    ¬ SemValEquiv (SemTy.bool (prog := prog)) SemTy.bool
        (SemVal.mkBool true) (SemVal.mkBool false) := by
  intro h
  have hEq := congrArg SemVal.unBool (SemValEquiv.eq_of_same h)
  cases hEq

public theorem evalValSem_to_sort_ty {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val} {s : TySort}
    {q : SemVal (SemTy.sortTy s)} {c : CVal}
    (h : EvalValSem prog Δ lvl ρ v (SemTy.sortTy s) q c) :
    EvalTySem prog Δ lvl ρ v (SemTy.ofSorted (SortedCode.unpack s q)) :=
  .sort h (SemTyEquiv.refl _)

public theorem evalValSem_inv_sort_pi {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {k : PiKind} {m : Mult}
    {domV : Val} {clEnv : List Val} {codBody : Term} {s : TySort}
    {q : SemVal (SemTy.sortTy s)} {c : CVal}
    (h : EvalValSem prog Δ lvl ρ (.pi k m domV ⟨clEnv,
      codBody⟩) (SemTy.sortTy s) q c) :
    k = .pure ∧
    ∃ (sA sB : TySort) (A : SortedCode prog sA)
      (B : SemVal (SemTy.ofSorted A) → SortedCode prog sB)
      (sEnv : List (SemEntry prog)) (cDom : CVal)
      (cCod : (a : SemVal (SemTy.ofSorted A)) → (cA : CVal) →
        (SemTy.ofSorted A).toSemType.valRel cA a → CVal),
      s = TySort.piSort sA sB ∧
      EvalValSem prog Δ lvl ρ domV (SemTy.sortTy sA) A.pack cDom ∧
      EvalValListSem prog Δ lvl ρ clEnv sEnv ∧
      (∀ (a : SemVal (SemTy.ofSorted A)) (cA : CVal)
          (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
        SEval prog Δ (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv)
          codBody (SemTy.sortTy sB) (B a).pack (cCod a cA hRel)) ∧
      SemTyEquiv (SemTy.ofSorted (SortedCode.mkPi A B))
        (SemTy.ofSorted (SortedCode.unpack s q)) := by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := h
  cases hRaw with
  | ofProp _ _ => exact False.elim (not_isPropTy_sortTy s ⟨_,
      SemTyEquiv.symm hT⟩)
  | @pi sA sB _ _ _ _ sEnv cDom _ _ A B cCod hD hTd hVd hE hC =>
    have hsEq := SemTyEquiv.sortTy_eq hT
    subst hsEq
    have hqEq := (SemTy.sortTy_valEq_iff _ _ q).mp hV
    subst hqEq
    exact ⟨rfl, sA, sB, A, B, sEnv, cDom, cCod, rfl, ⟨_, _, hD, hTd, hVd⟩, hE,
      hC,
      SemTyEquiv.symm (SortedCode.unpack_pack _)⟩

public theorem evalValSem_inv_sort_sigma {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {m1 m2 : Mult}
    {fstV : Val} {clEnv : List Val} {sndBody : Term} {s : TySort}
    {q : SemVal (SemTy.sortTy s)} {c : CVal}
    (h : EvalValSem prog Δ lvl ρ (.sigma m1 m2 fstV ⟨clEnv,
      sndBody⟩) (SemTy.sortTy s) q c) :
    ∃ (sA sB : TySort) (hA : sA ≠ .prop) (A : SortedCode prog sA)
      (B : SemVal (SemTy.ofSorted A) → SortedCode prog sB)
      (sEnv : List (SemEntry prog)) (cFst : CVal)
      (cB : (a : SemVal (SemTy.ofSorted A)) → (cArg : CVal) →
        (SemTy.ofSorted A).toSemType.valRel cArg a → CVal),
      s = TySort.sigmaSort sA sB ∧
      EvalValSem prog Δ lvl ρ fstV (SemTy.sortTy sA) A.pack cFst ∧
      EvalValListSem prog Δ lvl ρ clEnv sEnv ∧
      (∀ (a : SemVal (SemTy.ofSorted A)) (cArg : CVal)
          (hRel : (SemTy.ofSorted A).toSemType.valRel cArg a),
        SEval prog Δ (⟨SemTy.ofSorted A, a, cArg, hRel⟩ :: sEnv)
          sndBody (SemTy.sortTy sB) (B a).pack (cB a cArg hRel)) ∧
      SemTyEquiv (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B))
        (SemTy.ofSorted (SortedCode.unpack s q)) := by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := h
  cases hRaw with
  | ofProp _ _ => exact False.elim (not_isPropTy_sortTy s ⟨_,
      SemTyEquiv.symm hT⟩)
  | @sigma _ _ sA sB hA _ _ _ sEnv cFst _ _ A B cB hF hTf hVf hE hS =>
    have hsEq := SemTyEquiv.sortTy_eq hT
    subst hsEq
    have hqEq := (SemTy.sortTy_valEq_iff _ _ q).mp hV
    subst hqEq
    exact ⟨sA, sB, hA, A, B, sEnv, cFst, cB, rfl, ⟨_, _, hF, hTf, hVf⟩, hE, hS,
      SemTyEquiv.symm (SortedCode.unpack_pack _)⟩

public theorem evalValSem_inv_sort_liftTy {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {delta : Nat} {tyV : Val} {s : TySort}
    {q : SemVal (SemTy.sortTy s)} {c : CVal}
    (h : EvalValSem prog Δ lvl ρ (.liftTy delta tyV) (SemTy.sortTy s) q c) :
    ∃ (sA : TySort) (A : SortedCode prog sA) (hLift : TySort.liftSort delta sA =
      some s)
      (cTy : CVal),
      EvalValSem prog Δ lvl ρ tyV (SemTy.sortTy sA) A.pack cTy ∧
      SemTyEquiv (SemTy.ofSorted (SortedCode.mkLift delta A hLift))
        (SemTy.ofSorted (SortedCode.unpack s q)) := by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := h
  cases hRaw with
  | ofProp _ _ => exact False.elim (not_isPropTy_sortTy s ⟨_,
      SemTyEquiv.symm hT⟩)
  | @liftTy sA sO _ _ cTy _ _ A hLift hTy hTt hVt =>
    have hsEq := SemTyEquiv.sortTy_eq hT
    subst hsEq
    have hqEq := (SemTy.sortTy_valEq_iff _ _ q).mp hV
    subst hqEq
    exact ⟨sA, A, hLift, cTy, ⟨_, _, hTy, hTt, hVt⟩,
      SemTyEquiv.symm (SortedCode.unpack_pack _)⟩

public theorem evalValSem_inv_sort_isTrue {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {condV : Val} {s : TySort}
    {q : SemVal (SemTy.sortTy s)} {c : CVal}
    (h : EvalValSem prog Δ lvl ρ (.isTrue condV) (SemTy.sortTy s) q c) :
    s = .prop ∧ ∃ b : Bool,
      EvalValSem prog Δ lvl ρ condV SemTy.bool (SemVal.mkBool b) (.bool b) ∧
      SemTyEquiv (SemTy.prop (SemProp.isTrue b))
        (SemTy.ofSorted (SortedCode.unpack s q)) := by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := h
  cases hRaw with
  | ofProp _ _ => exact False.elim (not_isPropTy_sortTy s ⟨_,
      SemTyEquiv.symm hT⟩)
  | @isTrue _ b _ _ hC hTc hVc =>
    have hsEq := SemTyEquiv.sortTy_eq hT
    subst hsEq
    have hqEq := (SemTy.sortTy_valEq_iff _ _ q).mp hV
    subst hqEq
    exact ⟨rfl, b, ⟨_, _, hC, hTc, hVc⟩,
      SemTyEquiv.symm (SortedCode.unpack_pack _)⟩

public theorem evalTySem_inv_pi {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {k : PiKind} {m : Mult}
    {domV : Val} {clEnv : List Val} {codBody : Term} {T : SemTy prog}
    (h : EvalTySem prog Δ lvl ρ (.pi k m domV ⟨clEnv, codBody⟩) T) :
    k = .pure ∧
    ∃ (sA sB : TySort) (A : SortedCode prog sA)
      (B : SemVal (SemTy.ofSorted A) → SortedCode prog sB)
      (sEnv : List (SemEntry prog)) (cDom : CVal)
      (cCod : (a : SemVal (SemTy.ofSorted A)) → (cA : CVal) →
        (SemTy.ofSorted A).toSemType.valRel cA a → CVal),
      EvalValSem prog Δ lvl ρ domV (SemTy.sortTy sA) A.pack cDom ∧
      EvalValListSem prog Δ lvl ρ clEnv sEnv ∧
      (∀ (a : SemVal (SemTy.ofSorted A)) (cA : CVal)
          (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
        SEval prog Δ (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv)
          codBody (SemTy.sortTy sB) (B a).pack (cCod a cA hRel)) ∧
      SemTyEquiv (SemTy.ofSorted (SortedCode.mkPi A B)) T := by
  cases h with
  | sort hV hEq =>
    obtain ⟨hk, sA, sB, A, B, sEnv, cDom, cCod, _, hD, hE, hC, hPiEq⟩ :=
      evalValSem_inv_sort_pi hV
    exact ⟨hk, sA, sB, A, B, sEnv, cDom, cCod, hD, hE, hC,
      SemTyEquiv.trans hPiEq hEq⟩

public theorem evalTySem_inv_sigma {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {m1 m2 : Mult}
    {fstV : Val} {clEnv : List Val} {sndBody : Term} {T : SemTy prog}
    (h : EvalTySem prog Δ lvl ρ (.sigma m1 m2 fstV ⟨clEnv, sndBody⟩) T) :
    ∃ (sA sB : TySort) (hA : sA ≠ .prop) (A : SortedCode prog sA)
      (B : SemVal (SemTy.ofSorted A) → SortedCode prog sB)
      (sEnv : List (SemEntry prog)) (cFst : CVal)
      (cB : (a : SemVal (SemTy.ofSorted A)) → (cArg : CVal) →
        (SemTy.ofSorted A).toSemType.valRel cArg a → CVal),
      EvalValSem prog Δ lvl ρ fstV (SemTy.sortTy sA) A.pack cFst ∧
      EvalValListSem prog Δ lvl ρ clEnv sEnv ∧
      (∀ (a : SemVal (SemTy.ofSorted A)) (cArg : CVal)
          (hRel : (SemTy.ofSorted A).toSemType.valRel cArg a),
        SEval prog Δ (⟨SemTy.ofSorted A, a, cArg, hRel⟩ :: sEnv)
          sndBody (SemTy.sortTy sB) (B a).pack (cB a cArg hRel)) ∧
      SemTyEquiv (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B)) T := by
  cases h with
  | sort hV hEq =>
    obtain ⟨sA, sB, hA, A, B, sEnv, cFst, cB, _, hF, hE, hS, hSigEq⟩ :=
      evalValSem_inv_sort_sigma hV
    exact ⟨sA, sB, hA, A, B, sEnv, cFst, cB, hF, hE, hS,
      SemTyEquiv.trans hSigEq hEq⟩

public theorem evalTySem_inv_liftTy {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat →
      SemEntry prog} {delta : Nat} {tyV : Val} {T : SemTy prog}
    (h : EvalTySem prog Δ lvl ρ (.liftTy delta tyV) T) :
    ∃ (sA sO : TySort) (A : SortedCode prog sA) (hLift : TySort.liftSort delta
      sA = some sO)
      (cTy : CVal),
      EvalValSem prog Δ lvl ρ tyV (SemTy.sortTy sA) A.pack cTy ∧
      SemTyEquiv (SemTy.ofSorted (SortedCode.mkLift delta A hLift)) T := by
  cases h with
  | sort hV hEq =>
    obtain ⟨sA, A, hLift, cTy, hTy, hLEq⟩ := evalValSem_inv_sort_liftTy hV
    exact ⟨sA, _, A, hLift, cTy, hTy, SemTyEquiv.trans hLEq hEq⟩

public theorem evalTySem_inv_isTrue {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {condV : Val} {T : SemTy prog}
    (h : EvalTySem prog Δ lvl ρ (.isTrue condV) T) :
    ∃ b : Bool,
      EvalValSem prog Δ lvl ρ condV SemTy.bool (SemVal.mkBool b) (.bool b) ∧
      SemTyEquiv (SemTy.prop (SemProp.isTrue b)) T := by
  cases h with
  | sort hV hEq =>
    obtain ⟨_, b, hC, hPEq⟩ := evalValSem_inv_sort_isTrue hV
    exact ⟨b, hC, SemTyEquiv.trans hPEq hEq⟩

public theorem evalTySem_inv_space {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {n : Nat} {T : SemTy prog}
    (h : EvalTySem prog Δ lvl ρ (.space n) T) :
    (n = 0 ∧ SemTyEquiv SemTy.space0 T) ∨
    (n = 1 ∧ SemTyEquiv SemTy.space1 T) ∨
    (n = 2 ∧ SemTyEquiv SemTy.space2 T) := by
  cases h with
  | space2 => exact Or.inr (Or.inr ⟨rfl, SemTyEquiv.refl _⟩)
  | sort hV hEq =>
    obtain ⟨T0, sv0, hRaw, hT, hVal⟩ := hV
    cases hRaw with
    | ofProp _ _ => exact False.elim (not_isPropTy_sortTy _ ⟨_,
        SemTyEquiv.symm hT⟩)
    | space0 =>
      have hs := SemTyEquiv.sortTy_eq hT; subst hs
      have hq := (SemTy.sortTy_valEq_iff _ _ _).mp hVal; subst hq
      exact Or.inl ⟨rfl,
        SemTyEquiv.trans (SemTyEquiv.symm (SortedCode.unpack_pack _)) hEq⟩
    | space1 =>
      have hs := SemTyEquiv.sortTy_eq hT; subst hs
      have hq := (SemTy.sortTy_valEq_iff _ _ _).mp hVal; subst hq
      exact Or.inr (Or.inl ⟨rfl,
        SemTyEquiv.trans (SemTyEquiv.symm (SortedCode.unpack_pack _)) hEq⟩)

public theorem evalTySem_inv_base {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {T : SemTy prog} :
    (∀ ty, EvalTySem prog Δ lvl ρ (.intTy ty) T →
      SemTyEquiv (SemTy.int ty) T) ∧
    (EvalTySem prog Δ lvl ρ .unitTy T → SemTyEquiv SemTy.unit T) ∧
    (EvalTySem prog Δ lvl ρ .boolTy T → SemTyEquiv SemTy.bool T) ∧
    (EvalTySem prog Δ lvl ρ .neverTy T → SemTyEquiv SemTy.never T) ∧
    (EvalTySem prog Δ lvl ρ .prop T → SemTyEquiv SemTy.propTy T) := by
  refine ⟨fun ty => ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro h
    cases h with
    | sort hV hEq =>
      obtain ⟨_, _, hRaw, hT, hVal⟩ := hV
      cases hRaw with
      | ofProp _ _ => exact False.elim (not_isPropTy_sortTy _ ⟨_,
          SemTyEquiv.symm hT⟩)
      | _ =>
        have hs := SemTyEquiv.sortTy_eq hT; subst hs
        have hq := (SemTy.sortTy_valEq_iff _ _ _).mp hVal; subst hq
        exact SemTyEquiv.trans (SemTyEquiv.symm (SortedCode.unpack_pack _)) hEq

public theorem evalValSem_inv_lam_nonprop {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat →
      SemEntry prog} {clEnv : List Val} {clBody : Term} {T : SemTy prog}
    {sv : SemVal T} {c : CVal} (hNotProp : ¬ IsPropTy T)
    (h : EvalValSem prog Δ lvl ρ (.lam ⟨clEnv, clBody⟩) T sv c) :
    ∃ (sA sB : TySort) (A : SortedCode prog sA)
      (B : SemVal (SemTy.ofSorted A) → SortedCode prog sB)
      (sEnv : List (SemEntry prog))
      (f : SemVal (SemTy.ofSorted (SortedCode.mkPi A B)))
      (cRes : (a : SemVal (SemTy.ofSorted A)) → (cA : CVal) →
        (SemTy.ofSorted A).toSemType.valRel cA a → CVal),
      ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkPi A B)) ∧
      EvalValListSem prog Δ lvl ρ clEnv sEnv ∧
      (∀ (a : SemVal (SemTy.ofSorted A)) (cA : CVal)
          (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
        SEval prog Δ (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv)
          clBody (SemTy.ofSorted (B a)) (SortedCode.mkPi_app f a) (cRes a cA
            hRel)) ∧
      SemTyEquiv (SemTy.ofSorted (SortedCode.mkPi A B)) T ∧
      SemValEquiv (SemTy.ofSorted (SortedCode.mkPi A B)) T f sv := by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := h
  cases hRaw with
  | ofProp _ _ => exact False.elim (hNotProp ⟨_, SemTyEquiv.symm hT⟩)
  | @lam sA sB _ _ sEnv A B f cRes hE hB =>
    exact ⟨sA, sB, A, B, sEnv, f, cRes, fun hP => hNotProp (hP.of_equiv hT), hE,
      hB, hT, hV⟩

public theorem evalValSem_inv_pair_nonprop {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {m1 m2 : Mult} {aV bV : Val}
    {T : SemTy prog} {sv : SemVal T} {c : CVal} (hNotProp : ¬ IsPropTy T)
    (h : EvalValSem prog Δ lvl ρ (.pair m1 m2 aV bV) T sv c) :
    ∃ (sA sB : TySort) (hA : sA ≠ .prop) (A : SortedCode prog sA)
      (B : SemVal (SemTy.ofSorted A) → SortedCode prog sB)
      (a : SemVal (SemTy.ofSorted A)) (b : SemVal (SemTy.ofSorted (B a)))
      (cA cB : CVal),
      EvalValSem prog Δ lvl ρ aV (SemTy.ofSorted A) a cA ∧
      EvalValSem prog Δ lvl ρ bV (SemTy.ofSorted (B a)) b cB ∧
      SemTyEquiv (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B)) T ∧
      SemValEquiv (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B)) T
        (SortedCode.mkSigma_pair (m1 := m1) (m2 := m2) (hA := hA) a b) sv := by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := h
  cases hRaw with
  | ofProp _ _ => exact False.elim (hNotProp ⟨_, SemTyEquiv.symm hT⟩)
  | @pair _ _ sA sB hA _ _ cA cB _ _ _ _ A B a b hAEv hTa hVa hBEv hTb hVb =>
    exact ⟨sA, sB, hA, A, B, a, b, cA, cB, ⟨_, _, hAEv, hTa, hVa⟩, ⟨_, _, hBEv,
      hTb, hVb⟩, hT, hV⟩

public theorem evalValSem_inv_lift_nonprop {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {vV : Val}
    {T : SemTy prog} {sv : SemVal T} {c : CVal} (hNotProp : ¬ IsPropTy T)
    (h : EvalValSem prog Δ lvl ρ (.lift vV) T sv c) :
    ∃ (sA sO : TySort) (delta : Nat) (A : SortedCode prog sA)
      (hLift : TySort.liftSort delta sA = some sO)
      (a : SemVal (SemTy.ofSorted A)) (cA : CVal),
      EvalValSem prog Δ lvl ρ vV (SemTy.ofSorted A) a cA ∧
      SemTyEquiv (SemTy.ofSorted (SortedCode.mkLift delta A hLift)) T ∧
      SemValEquiv (SemTy.ofSorted (SortedCode.mkLift delta A hLift)) T
        (SortedCode.mkLift_up delta hLift a) sv := by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := h
  cases hRaw with
  | ofProp _ _ => exact False.elim (hNotProp ⟨_, SemTyEquiv.symm hT⟩)
  | @lift sA sO delta _ cA _ _ A hLift a hVEv hTv hVv =>
    exact ⟨sA, sO, delta, A, hLift, a, cA, ⟨_, _, hVEv, hTv, hVv⟩, hT, hV⟩

public theorem evalValSem_isSort_of_tyForm {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val} {T : SemTy prog}
    {sv : SemVal T} {c : CVal}
    (hNotProp : ¬ IsPropTy T)
    (hTyForm : (∃ n, v = .space n) ∨ (∃ ty, v = .intTy ty) ∨
      v = .unitTy ∨ v = .boolTy ∨ v = .neverTy ∨ v = .prop ∨
      (∃ c0, v = .isTrue c0) ∨ (∃ k m d cl, v = .pi k m d cl) ∨
      (∃ m1 m2 f cl, v = .sigma m1 m2 f cl) ∨ (∃ d t, v = .liftTy d t))
    (h : EvalValSem prog Δ lvl ρ v T sv c) :
    ∃ (s : TySort) (q : SemVal (SemTy.sortTy s)),
      SemTyEquiv (SemTy.sortTy s) T ∧ SemValEquiv (SemTy.sortTy s) T q sv ∧
      EvalValSem prog Δ lvl ρ v (SemTy.sortTy s) q c := by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := h
  cases hRaw with
  | ofProp _ _ => exact False.elim (hNotProp ⟨_, SemTyEquiv.symm hT⟩)
  | space0 => exact ⟨.s1, _, hT, hV, EvalValSem.ofRaw .space0⟩
  | space1 => exact ⟨.s2, _, hT, hV, EvalValSem.ofRaw .space1⟩
  | prop => exact ⟨.s1, _, hT, hV, EvalValSem.ofRaw .prop⟩
  | intTy ty => exact ⟨.s0, _, hT, hV, EvalValSem.ofRaw (.intTy ty)⟩
  | unitTy => exact ⟨.s0, _, hT, hV, EvalValSem.ofRaw .unitTy⟩
  | boolTy => exact ⟨.s0, _, hT, hV, EvalValSem.ofRaw .boolTy⟩
  | neverTy => exact ⟨.s0, _, hT, hV, EvalValSem.ofRaw .neverTy⟩
  | isTrue hC hTc hVc => exact ⟨.prop, _, hT, hV,
      EvalValSem.ofRaw (.isTrue hC hTc hVc)⟩
  | pi hD hTd hVd hE hC => exact ⟨_, _, hT, hV,
      EvalValSem.ofRaw (.pi hD hTd hVd hE hC)⟩
  | sigma hF hTf hVf hE hS => exact ⟨_, _, hT, hV,
      EvalValSem.ofRaw (.sigma hF hTf hVf hE hS)⟩
  | liftTy hTy hTt hVt => exact ⟨_, _, hT, hV,
      EvalValSem.ofRaw (.liftTy hTy hTt hVt)⟩
  | _ =>
    rcases hTyForm with ⟨_, h⟩ | ⟨_, h⟩ | h | h | h | h | ⟨_, h⟩ |
      ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ <;>
      cases h

@[expose] public def SEnvValid (prog : CProgram) (Δ : DefTable prog)
    (lvl : Nat) (ρ : Nat → SemEntry prog) (tyEnv : List Val) : Prop :=
  tyEnv.length = lvl ∧
  ∀ l, l < lvl → ∃ ty, lookupLevel tyEnv l = some ty ∧
    (ty = .space 0 ∨ EvalTySem prog Δ lvl ρ ty (ρ l).ty)

public theorem SEnvValid.push {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {ty : Val} {e : SemEntry prog}
    (hTy : ty = .space 0 ∨ EvalTySem prog Δ lvl ρ ty e.ty) :
    SEnvValid prog Δ (lvl + 1) (updateAssign ρ lvl e) (ty :: tyEnv) := by
  obtain ⟨hLen, hLook⟩ := hEnv
  refine ⟨by simp [hLen], fun l hl => ?_⟩
  by_cases hEq : l = lvl
  · subst hEq
    refine ⟨ty, ?_, ?_⟩
    · simp only [lookupLevel, List.length_cons, hLen, Nat.lt_succ_self,
        ↓reduceIte,
        Nat.add_sub_cancel, Nat.sub_self, List.getElem?_cons_zero]
    · rw [updateAssign_self]
      rcases hTy with rfl | hT
      · exact Or.inl rfl
      · exact Or.inr (hT.extend e)
  · have hLt : l < lvl := by omega
    obtain ⟨tyL, hGet, hValid⟩ := hLook l hLt
    refine ⟨tyL, ?_, ?_⟩
    · simp only [lookupLevel, List.length_cons, hLen, hLt, ↓reduceIte] at hGet ⊢
      have hIdx : lvl + 1 - 1 - l = (lvl - 1 - l) + 1 := by omega
      simp only [hl, ↓reduceIte, hIdx, List.getElem?_cons_succ]
      exact hGet
    · rw [updateAssign_of_lt ρ lvl e hLt]
      rcases hValid with rfl | hT
      · exact Or.inl rfl
      · exact Or.inr (hT.extend e)

public theorem EvalValSem.freshVar {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} (e : SemEntry prog) :
    EvalValSem prog Δ (lvl + 1) (updateAssign ρ lvl e)
      (.neu (.var lvl)) e.ty e.sv e.cval := by
  have hVar := EvalValSem.ofRaw (.neu (.var (prog := prog) (Δ := Δ)
    (ρ := updateAssign ρ lvl e) (Nat.lt_succ_self lvl)))
  rw [updateAssign_self] at hVar
  exact hVar

public theorem evalValSem_inv_intLit {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : IntVal} {T : SemTy prog}
    {sv : SemVal T} {c : CVal} (hNotProp : ¬ IsPropTy T)
    (h : EvalValSem prog Δ lvl ρ (.intLit v) T sv c) :
    SemTyEquiv (SemTy.int v.ty) T ∧
    SemValEquiv (SemTy.int v.ty) T (SemVal.mkInt v.bits) sv := by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := h
  cases hRaw with
  | ofProp _ _ => exact False.elim (hNotProp ⟨_, SemTyEquiv.symm hT⟩)
  | intLit => exact ⟨hT, hV⟩

public theorem evalValSem_inv_boolLit {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {b : Bool} {T : SemTy prog}
    {sv : SemVal T} {c : CVal} (hNotProp : ¬ IsPropTy T)
    (h : EvalValSem prog Δ lvl ρ (.boolLit b) T sv c) :
    SemTyEquiv SemTy.bool T ∧ SemValEquiv SemTy.bool T (SemVal.mkBool b) sv :=
      by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := h
  cases hRaw with
  | ofProp _ _ => exact False.elim (hNotProp ⟨_, SemTyEquiv.symm hT⟩)
  | boolLit => exact ⟨hT, hV⟩

public theorem evalValSem_inv_unitLit {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {T : SemTy prog}
    {sv : SemVal T} {c : CVal} (hNotProp : ¬ IsPropTy T)
    (h : EvalValSem prog Δ lvl ρ .unitLit T sv c) :
    SemTyEquiv SemTy.unit T ∧ SemValEquiv SemTy.unit T SemVal.mkUnit sv := by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := h
  cases hRaw with
  | ofProp _ _ => exact False.elim (hNotProp ⟨_, SemTyEquiv.symm hT⟩)
  | unitLit => exact ⟨hT, hV⟩

public theorem evalValSem_not_cap {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {T : SemTy prog}
    {sv : SemVal T} {c : CVal} (hNotProp : ¬ IsPropTy T)
    (h : EvalValSem prog Δ lvl ρ .cap T sv c) : False := by
  obtain ⟨_, _, hRaw, hT, _⟩ := h
  cases hRaw with
  | ofProp _ _ => exact hNotProp ⟨_, SemTyEquiv.symm hT⟩

public theorem evalValSem_not_capRef {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {id : Nat} {T : SemTy prog}
    {sv : SemVal T} {c : CVal} (hNotProp : ¬ IsPropTy T)
    (h : EvalValSem prog Δ lvl ρ (.capRef id) T sv c) : False := by
  obtain ⟨_, _, hRaw, hT, _⟩ := h
  cases hRaw with
  | ofProp _ _ => exact hNotProp ⟨_, SemTyEquiv.symm hT⟩

public theorem evalValSem_not_trueIntro {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {T : SemTy prog}
    {sv : SemVal T} {c : CVal} (hNotProp : ¬ IsPropTy T)
    (h : EvalValSem prog Δ lvl ρ .trueIntro T sv c) : False := by
  obtain ⟨_, _, hRaw, hT, _⟩ := h
  cases hRaw with
  | ofProp _ _ => exact hNotProp ⟨_, SemTyEquiv.symm hT⟩
  | trueIntro => exact hNotProp ⟨_, SemTyEquiv.symm hT⟩

public theorem mult_bne_false {m1 m2 : Mult} (h : ¬ (m1 != m2) = true) : m1 =
    m2 := by
  cases m1 <;> cases m2 <;> first | rfl | exact False.elim (h rfl)

public theorem coreBinOp_bne_false {op1 op2 : CoreBinOp}
    (h : ¬ (op1 != op2) = true) : op1 = op2 := by
  cases op1 <;> cases op2 <;> first | rfl | exact False.elim (h rfl)

public theorem coreDivOp_bne_false {op1 op2 : CoreDivOp}
    (h : ¬ (op1 != op2) = true) : op1 = op2 := by
  cases op1 <;> cases op2 <;> first | rfl | exact False.elim (h rfl)

private theorem evalPureCVal_int_ne_bool {op : CoreBinOp} {a1 b1 a2 b2 : IntVal}
    {iRes : IntVal} {bRes : Bool}
    (h1 : evalPureCVal op a1 b1 = .intLit iRes) (hT1 : a1.ty = b1.ty)
    (h2 : evalPureCVal op a2 b2 = .bool bRes) (hT2 : a2.ty = b2.ty) :
    False := by
  cases op <;> simp [evalPureCVal, IntVal.wrappingAdd?_eq_some,
    IntVal.wrappingSub?_eq_some, IntVal.wrappingMul?_eq_some,
    IntVal.eq?_eq_some, IntVal.ne?_eq_some, IntVal.lt?_eq_some,
    IntVal.le?_eq_some, hT1, hT2] at h1 h2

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

public theorem evalTySem_not_nonTy {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val} {T : SemTy prog}
    (hNonTy : v = .cap ∨ v = .unitLit ∨ (∃ b, v = .boolLit b) ∨
      (∃ id, v = .capRef id) ∨ (∃ cl, v = .lam cl) ∨ (∃ w, v = .intLit w) ∨
      (∃ m1 m2 a b, v = .pair m1 m2 a b) ∨ (∃ a, v = .lift a) ∨ v = .trueIntro)
    (h : EvalTySem prog Δ lvl ρ v T) : False := by
  have hBase : ∀ {s : TySort} {c : Layer2Code prog},
      ((layer2 prog).asPi c).isSome ∨ ((layer2 prog).asSigma c).isSome ∨
        ((layer2 prog).asLift c).isSome →
      ¬ SemTyEquiv (SemTy.code c) (SemTy.sortTy s) := by
    intro s c hTag hEq
    rcases hTag with hPi | hSig | hL
    · obtain ⟨pv, hP⟩ := Option.isSome_iff_exists.mp hPi
      cases s with
      | prop | s0 | s1 => exact ((layer2 prog).eq_pi_iff pv hP).mp hEq
      | s2 => exact hEq
    · obtain ⟨sv, hS⟩ := Option.isSome_iff_exists.mp hSig
      cases s with
      | prop | s0 | s1 => exact ((layer2 prog).eq_sigma_iff sv hS).mp hEq
      | s2 => exact hEq
    · obtain ⟨lv, hL'⟩ := Option.isSome_iff_exists.mp hL
      cases s with
      | prop | s0 | s1 => exact ((layer2 prog).eq_lift_iff lv hL').mp hEq
      | s2 => exact hEq
  cases h with
  | space2 =>
    rcases hNonTy with h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _,
      h⟩ | ⟨_, h⟩ | h <;>
      cases h
  | @sort _ s _ _ _ hV _ =>
    obtain ⟨_, _, hRaw, hT, _⟩ := hV
    cases hRaw with
    | ofProp _ _ => exact not_isPropTy_sortTy s ⟨_, SemTyEquiv.symm hT⟩
    | unitLit => cases s <;> exact hT
    | boolLit _ => cases s <;> exact hT
    | intLit _ => cases s <;> exact hT
    | trueIntro => exact not_isPropTy_sortTy s ⟨_, SemTyEquiv.symm hT⟩
    | @lam sA sB _ _ _ A B _ _ _ _ =>
      by_cases hAll : ∀ a, ((layer2 prog).asProp (B a).toCode).isSome
      · obtain ⟨pv, hP, _⟩ := SortedCode.mkPi_asProp A B hAll
        exact not_isPropTy_sortTy s
          (((IsPropTy.code_iff _).mpr (by rw [hP]; rfl)).of_equiv hT)
      · obtain ⟨pv, hPi, _⟩ := SortedCode.mkPi_asPi A B hAll
        exact hBase (Or.inl (by rw [hPi]; rfl)) hT
    | @pair m1 m2 sA sB hA _ _ _ _ _ _ _ _ A B _ _ _ _ _ _ _ _ =>
      obtain ⟨sv, hSig, _⟩ := SortedCode.mkSigma_asSigma m1 m2 A hA B
      exact hBase (Or.inr (Or.inl (by rw [hSig]; rfl))) hT
    | @lift sA sO delta _ _ _ _ A hLift _ _ _ _ =>
      obtain ⟨lv, hL, _⟩ := SortedCode.mkLift_asLift delta A hLift
      exact hBase (Or.inr (Or.inr (by rw [hL]; rfl))) hT
    | _ =>
      rcases hNonTy with h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _,
        _, h⟩ | ⟨_, h⟩ | h <;>
        cases h

public theorem conv_ty_irrel {fuel : Nat} {prog : CProgram} {tyEnv : List Val}
    {ty v1 v2 : Val}
    (hNotIsTrue : ∀ c, ty ≠ .isTrue c)
    (hNotPi : ∀ k m d cl, ty ≠ .pi k m d cl)
    (hNotSigma : ∀ m1 m2 f cl, ty ≠ .sigma m1 m2 f cl)
    (hNotLift : ∀ d t, ty ≠ .liftTy d t) :
    conv (fuel + 1) prog tyEnv ty v1 v2 = conv (fuel + 1) prog tyEnv (.space 0)
      v1 v2 := by
  cases ty with
  | isTrue c => exact False.elim (hNotIsTrue c rfl)
  | pi k m d cl => exact False.elim (hNotPi k m d cl rfl)
  | sigma m1 m2 f cl => exact False.elim (hNotSigma m1 m2 f cl rfl)
  | liftTy d t => exact False.elim (hNotLift d t rfl)
  | _ => unfold conv; rfl

public theorem eq_subst_evalValSem {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {α : Type _} {F : α → SemTy prog}
    {a1 a2 : α} (hEq : a1 = a2) {v : Val} {sv : SemVal (F a2)} {c : CVal}
    (h : EvalValSem prog Δ lvl ρ v (F a2) sv c) :
    ∃ sv1 : SemVal (F a1), EvalValSem prog Δ lvl ρ v (F a1) sv1 c ∧
      SemValEquiv (F a1) (F a2) sv1 sv := by
  subst hEq; exact ⟨sv, h, SemValEquiv.refl _ _⟩

set_option maxHeartbeats 800000 in
mutual
  public theorem conv_sound_ty {fuel : Nat} {prog : CProgram} {Δ : DefTable
      prog}
      (hDefValid : DefTableValid prog Δ)
      {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
      (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
      {v1 v2 : Val} {T1 T2 : SemTy prog}
      (hConv : conv fuel prog tyEnv (.space 0) v1 v2 = .ok true)
      (hT1 : EvalTySem prog Δ lvl ρ v1 T1)
      (hT2 : EvalTySem prog Δ lvl ρ v2 T2) :
      SemTyEquiv T1 T2 := by
    cases fuel with
    | zero => simp [conv] at hConv
    | succ fuel' =>
      cases v1 with
      | space n1 =>
        cases v2 with
        | space n2 =>
          simp only [conv, Except.ok.injEq, beq_iff_eq] at hConv; subst hConv
          rcases evalTySem_inv_space hT1 with ⟨h1, hE1⟩ | ⟨h1, hE1⟩ | ⟨h1,
            hE1⟩ <;>
          rcases evalTySem_inv_space hT2 with ⟨h2, hE2⟩ | ⟨h2, hE2⟩ | ⟨h2,
            hE2⟩ <;>
            first | exact SemTyEquiv.trans (SemTyEquiv.symm hE1) hE2 | omega
        | _ => simp [conv] at hConv
      | intTy ty1 =>
        cases v2 with
        | intTy ty2 =>
          simp only [conv, Except.ok.injEq, beq_iff_eq] at hConv; subst hConv
          exact SemTyEquiv.trans
            (SemTyEquiv.symm (evalTySem_inv_base.1 ty1 hT1))
            (evalTySem_inv_base.1 ty1 hT2)
        | _ => simp [conv] at hConv
      | unitTy =>
        cases v2 with
        | unitTy =>
          exact SemTyEquiv.trans (SemTyEquiv.symm (evalTySem_inv_base.2.1 hT1))
            (evalTySem_inv_base.2.1 hT2)
        | _ => simp [conv] at hConv
      | boolTy =>
        cases v2 with
        | boolTy =>
          exact SemTyEquiv.trans (SemTyEquiv.symm (evalTySem_inv_base.2.2.1
            hT1))
            (evalTySem_inv_base.2.2.1 hT2)
        | _ => simp [conv] at hConv
      | neverTy =>
        cases v2 with
        | neverTy =>
          exact SemTyEquiv.trans (SemTyEquiv.symm (evalTySem_inv_base.2.2.2.1
            hT1))
            (evalTySem_inv_base.2.2.2.1 hT2)
        | _ => simp [conv] at hConv
      | prop =>
        cases v2 with
        | prop =>
          exact SemTyEquiv.trans (SemTyEquiv.symm (evalTySem_inv_base.2.2.2.2
            hT1))
            (evalTySem_inv_base.2.2.2.2 hT2)
        | _ => simp [conv] at hConv
      | isTrue c1 =>
        cases v2 with
        | isTrue c2 =>
          unfold conv at hConv; dsimp only at hConv
          obtain ⟨b1, hC1, hP1⟩ := evalTySem_inv_isTrue hT1
          obtain ⟨b2, hC2, hP2⟩ := evalTySem_inv_isTrue hT2
          have hBoolTy : EvalTySem prog Δ lvl ρ .boolTy SemTy.bool :=
            .sort (EvalValSem.ofRaw .boolTy) (SortedCode.unpack_pack _)
          have hValEq :=
            conv_sound_val hDefValid hEnv hConv (Or.inr hBoolTy) hC1 hC2
          have hbEq : b1 = b2 :=
            congrArg SemVal.unBool (SemValEquiv.eq_of_same hValEq)
          subst hbEq
          exact SemTyEquiv.trans (SemTyEquiv.symm hP1) hP2
        | _ => simp [conv] at hConv
      | pi k1 m1 d1 cl1 =>
        rcases cl1 with ⟨e1, b1⟩
        cases v2 with
        | pi k2 m2 d2 cl2 =>
          rcases cl2 with ⟨e2, b2⟩
          unfold conv at hConv; dsimp only at hConv
          split at hConv
          · cases hConv
          · obtain ⟨domOk, hDomConv, h1⟩ := except_bind_ok hConv
            cases domOk
            · cases h1
            · obtain ⟨cod1, hApp1, h2⟩ := except_bind_ok h1
              obtain ⟨cod2, hApp2, hCodConv⟩ := except_bind_ok h2
              obtain ⟨_, sA1, sB1, A1, B1, sEnv1, cDom1, cCod1, hD1, hE1, hC1,
                hPi1⟩ :=
                evalTySem_inv_pi hT1
              obtain ⟨_, sA2, sB2, A2, B2, sEnv2, cDom2, cCod2, hD2, hE2, hC2,
                hPi2⟩ :=
                evalTySem_inv_pi hT2
              have hDomEq : SemTyEquiv (SemTy.ofSorted A1) (SemTy.ofSorted
                A2) :=
                SemTyEquiv.trans (SemTyEquiv.symm (SortedCode.unpack_pack A1))
                  (SemTyEquiv.trans
                    (conv_sound_ty hDefValid hEnv hDomConv
                      (evalValSem_to_sort_ty hD1) (evalValSem_to_sort_ty hD2))
                    (SortedCode.unpack_pack A2))
              have hCodEq : ∀ a1 a2,
                  SemValEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2) a1 a2 →
                  SemTyEquiv (SemTy.ofSorted (B1 a1)) (SemTy.ofSorted (B2
                    a2)) := by
                intro a1 a2 hArgV
                obtain ⟨cA, hRel1⟩ := (SemTy.ofSorted A1).toSemType.realized a1
                have hRel2 : (SemTy.ofSorted A2).toSemType.valRel cA a2 :=
                  (hArgV.valRelIff hDomEq cA).mp hRel1
                let e : SemEntry prog := ⟨SemTy.ofSorted A1, a1, cA, hRel1⟩
                have hEnv' := hEnv.push (e := e)
                  (Or.inr (.sort hD1 (SortedCode.unpack_pack A1)))
                have hFresh1 : EvalValSem prog Δ (lvl + 1) (updateAssign ρ lvl
                  e)
                    (.neu (.var tyEnv.length)) (SemTy.ofSorted A1) a1 cA := by
                  rw [hEnv.1]; exact EvalValSem.freshVar e
                have hFresh2 : EvalValSem prog Δ (lvl + 1) (updateAssign ρ lvl
                  e)
                    (.neu (.var tyEnv.length)) (SemTy.ofSorted A2) a2 cA :=
                  EvalValSem.cast hFresh1 hDomEq hArgV
                have hCodEv1 := applyClosure_sound_sem hDefValid hRel1 hApp1
                  (hE1.extend e) hFresh1 (hC1 a1 cA hRel1)
                have hCodEv2 := applyClosure_sound_sem hDefValid hRel2 hApp2
                  (hE2.extend e) hFresh2 (hC2 a2 cA hRel2)
                exact SemTyEquiv.trans (SemTyEquiv.symm (SortedCode.unpack_pack
                  (B1 a1)))
                  (SemTyEquiv.trans
                    (conv_sound_ty hDefValid hEnv' hCodConv
                      (evalValSem_to_sort_ty hCodEv1) (evalValSem_to_sort_ty
                        hCodEv2))
                    (SortedCode.unpack_pack (B2 a2)))
              exact SemTyEquiv.trans (SemTyEquiv.symm hPi1)
                (SemTyEquiv.trans (SortedCode.mkPi_equiv hDomEq hCodEq) hPi2)
        | _ => simp [conv] at hConv
      | sigma m1a m2a f1 cl1 =>
        rcases cl1 with ⟨e1, b1⟩
        cases v2 with
        | sigma m1b m2b f2 cl2 =>
          rcases cl2 with ⟨e2, b2⟩
          unfold conv at hConv; dsimp only at hConv
          split at hConv
          · cases hConv
          · rename_i hMults
            simp only [Bool.or_eq_true, not_or] at hMults
            have hm1 := mult_bne_false hMults.1
            have hm2 := mult_bne_false hMults.2
            subst hm1; subst hm2
            obtain ⟨fstOk, hFstConv, h1⟩ := except_bind_ok hConv
            cases fstOk
            · cases h1
            · obtain ⟨snd1, hApp1, h2⟩ := except_bind_ok h1
              obtain ⟨snd2, hApp2, hSndConv⟩ := except_bind_ok h2
              obtain ⟨sA1, sB1, hA1, A1, B1, sEnv1, cFst1, cB1, hF1, hE1, hS1,
                hSig1⟩ :=
                evalTySem_inv_sigma hT1
              obtain ⟨sA2, sB2, hA2, A2, B2, sEnv2, cFst2, cB2, hF2, hE2, hS2,
                hSig2⟩ :=
                evalTySem_inv_sigma hT2
              have hFstEq : SemTyEquiv (SemTy.ofSorted A1) (SemTy.ofSorted
                A2) :=
                SemTyEquiv.trans (SemTyEquiv.symm (SortedCode.unpack_pack A1))
                  (SemTyEquiv.trans
                    (conv_sound_ty hDefValid hEnv hFstConv
                      (evalValSem_to_sort_ty hF1) (evalValSem_to_sort_ty hF2))
                    (SortedCode.unpack_pack A2))
              have hSndEq : ∀ a1 a2,
                  SemValEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2) a1 a2 →
                  SemTyEquiv (SemTy.ofSorted (B1 a1)) (SemTy.ofSorted (B2
                    a2)) := by
                intro a1 a2 hArgV
                obtain ⟨cA, hRel1⟩ := (SemTy.ofSorted A1).toSemType.realized a1
                have hRel2 : (SemTy.ofSorted A2).toSemType.valRel cA a2 :=
                  (hArgV.valRelIff hFstEq cA).mp hRel1
                let e : SemEntry prog := ⟨SemTy.ofSorted A1, a1, cA, hRel1⟩
                have hEnv' := hEnv.push (e := e)
                  (Or.inr (.sort hF1 (SortedCode.unpack_pack A1)))
                have hFresh1 : EvalValSem prog Δ (lvl + 1) (updateAssign ρ lvl
                  e)
                    (.neu (.var tyEnv.length)) (SemTy.ofSorted A1) a1 cA := by
                  rw [hEnv.1]; exact EvalValSem.freshVar e
                have hFresh2 : EvalValSem prog Δ (lvl + 1) (updateAssign ρ lvl
                  e)
                    (.neu (.var tyEnv.length)) (SemTy.ofSorted A2) a2 cA :=
                  EvalValSem.cast hFresh1 hFstEq hArgV
                have hSndEv1 := applyClosure_sound_sem hDefValid hRel1 hApp1
                  (hE1.extend e) hFresh1 (hS1 a1 cA hRel1)
                have hSndEv2 := applyClosure_sound_sem hDefValid hRel2 hApp2
                  (hE2.extend e) hFresh2 (hS2 a2 cA hRel2)
                exact SemTyEquiv.trans (SemTyEquiv.symm (SortedCode.unpack_pack
                  (B1 a1)))
                  (SemTyEquiv.trans
                    (conv_sound_ty hDefValid hEnv' hSndConv
                      (evalValSem_to_sort_ty hSndEv1) (evalValSem_to_sort_ty
                        hSndEv2))
                    (SortedCode.unpack_pack (B2 a2)))
              exact SemTyEquiv.trans (SemTyEquiv.symm hSig1)
                (SemTyEquiv.trans (SortedCode.mkSigma_equiv m1a m2a hFstEq
                  hSndEq) hSig2)
        | _ => simp [conv] at hConv
      | liftTy d1 t1 =>
        cases v2 with
        | liftTy d2 t2 =>
          unfold conv at hConv; dsimp only at hConv
          split at hConv
          · cases hConv
          · obtain ⟨sA1, sO1, A1, hL1, cTy1, hIn1, hLift1⟩ :=
              evalTySem_inv_liftTy hT1
            obtain ⟨sA2, sO2, A2, hL2, cTy2, hIn2, hLift2⟩ :=
              evalTySem_inv_liftTy hT2
            have hInEq : SemTyEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2) :=
              SemTyEquiv.trans (SemTyEquiv.symm (SortedCode.unpack_pack A1))
                (SemTyEquiv.trans
                  (conv_sound_ty hDefValid hEnv hConv
                    (evalValSem_to_sort_ty hIn1) (evalValSem_to_sort_ty hIn2))
                  (SortedCode.unpack_pack A2))
            exact SemTyEquiv.trans (SemTyEquiv.symm hLift1)
              (SemTyEquiv.trans (SortedCode.mkLift_equiv d1 d2 hL1 hL2 hInEq)
                hLift2)
        | _ => simp [conv] at hConv
      | neu n1 =>
        cases v2 with
        | neu n2 =>
          unfold conv at hConv; dsimp only at hConv
          obtain ⟨opt, hNeuConv, hIsSome⟩ := except_bind_ok hConv
          cases opt with
          | none => cases hIsSome
          | some synthTy =>
            cases hT1 with | sort hV1 hEq1 =>
            cases hT2 with | sort hV2 hEq2 =>
            rename_i sort1 q1 c1 sort2 q2 c2
            obtain ⟨T10, sv10, hN1, hT10, hV10⟩ :=
              evalValSem_to_neu (not_isPropTy_sortTy sort1) hV1
            obtain ⟨T20, sv20, hN2, hT20, hV20⟩ :=
              evalValSem_to_neu (not_isPropTy_sortTy sort2) hV2
            rcases convNeutral_sound hDefValid hEnv hNeuConv hN1 hN2 with
              hProp | ⟨hTEq, hVEq, _⟩
            · exact False.elim (not_isPropTy_sortTy sort1 (hProp.of_equiv hT10))
            · have hSortEq : SemTyEquiv (SemTy.sortTy sort1) (SemTy.sortTy
                sort2) :=
                SemTyEquiv.trans (SemTyEquiv.symm hT10) (SemTyEquiv.trans hTEq
                  hT20)
              have hsEq := SemTyEquiv.sortTy_eq hSortEq
              subst hsEq
              have hQEq : SemValEquiv (SemTy.sortTy sort1) (SemTy.sortTy sort1)
                q1 q2 :=
                SemValEquiv.trans (SemTyEquiv.symm hT10) (SemTyEquiv.trans hTEq
                  hT20)
                  (SemValEquiv.symm hT10 hV10)
                  (SemValEquiv.trans hTEq hT20 hVEq hV20)
              exact SemTyEquiv.trans (SemTyEquiv.symm hEq1)
                (SemTyEquiv.trans (SemTyEquiv.sortTy_val_eq hQEq) hEq2)
        | _ => simp [conv] at hConv
      | cap => exact False.elim (evalTySem_not_nonTy (Or.inl rfl) hT1)
      | unitLit =>
          exact False.elim (evalTySem_not_nonTy (Or.inr (Or.inl rfl)) hT1)
      | boolLit b =>
          exact False.elim (evalTySem_not_nonTy (Or.inr (Or.inr (Or.inl ⟨b,
          rfl⟩))) hT1)
      | capRef id =>
          exact False.elim (evalTySem_not_nonTy (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨id, rfl⟩)))) hT1)
      | lam cl =>
          exact False.elim (evalTySem_not_nonTy (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨cl, rfl⟩))))) hT1)
      | intLit w =>
          exact False.elim (evalTySem_not_nonTy (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨w, rfl⟩)))))) hT1)
      | pair m1 m2 a b =>
          exact False.elim (evalTySem_not_nonTy (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨m1, m2, a, b, rfl⟩))))))) hT1)
      | lift a =>
          exact False.elim (evalTySem_not_nonTy (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))))))) hT1)
      | trueIntro =>
          exact False.elim (evalTySem_not_nonTy (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))) hT1)
  termination_by (fuel, (0 : Nat))

  public theorem conv_sound_val {fuel : Nat} {prog : CProgram} {Δ : DefTable
      prog}
      (hDefValid : DefTableValid prog Δ)
      {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
      (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
      {ty v1 v2 : Val} {T : SemTy prog} {sv1 sv2 : SemVal T} {c1 c2 : CVal}
      (hConv : conv fuel prog tyEnv ty v1 v2 = .ok true)
      (hTy : ty = .space 0 ∨ EvalTySem prog Δ lvl ρ ty T)
      (hV1 : EvalValSem prog Δ lvl ρ v1 T sv1 c1)
      (hV2 : EvalValSem prog Δ lvl ρ v2 T sv2 c2) :
      SemValEquiv T T sv1 sv2 := by
    by_cases hProp : IsPropTy T
    · rw [hProp.subsingleton sv1 sv2]; exact SemValEquiv.refl T sv2
    · cases fuel with
      | zero => simp [conv] at hConv
      | succ fuel' =>
        have hTypeForm :
            ((∃ n, v1 = .space n) ∨ (∃ ty, v1 = .intTy ty) ∨ v1 = .unitTy ∨
              v1 = .boolTy ∨ v1 = .neverTy ∨ v1 = .prop ∨
              (∃ c0, v1 = .isTrue c0) ∨ (∃ k m d cl, v1 = .pi k m d cl) ∨
              (∃ m1 m2 f cl, v1 = .sigma m1 m2 f cl) ∨
              (∃ d t, v1 = .liftTy d t)) →
            ((∃ n, v2 = .space n) ∨ (∃ ty, v2 = .intTy ty) ∨ v2 = .unitTy ∨
              v2 = .boolTy ∨ v2 = .neverTy ∨ v2 = .prop ∨
              (∃ c0, v2 = .isTrue c0) ∨ (∃ k m d cl, v2 = .pi k m d cl) ∨
              (∃ m1 m2 f cl, v2 = .sigma m1 m2 f cl) ∨
              (∃ d t, v2 = .liftTy d t)) →
            conv (fuel' + 1) prog tyEnv (.space 0) v1 v2 = .ok true →
            SemValEquiv T T sv1 sv2 := by
          intro hF1 hF2 hC0
          obtain ⟨sort1, q1, hT1, hQ1, hEv1⟩ :=
            evalValSem_isSort_of_tyForm hProp hF1 hV1
          obtain ⟨sort2, q2, hT2, hQ2, hEv2⟩ :=
            evalValSem_isSort_of_tyForm hProp hF2 hV2
          have hsEq :=
            SemTyEquiv.sortTy_eq (SemTyEquiv.trans hT1 (SemTyEquiv.symm hT2))
          subst hsEq
          have hTyEq := conv_sound_ty hDefValid hEnv hC0
            (evalValSem_to_sort_ty hEv1) (evalValSem_to_sort_ty hEv2)
          have hqEq : q1 = q2 := by
            rw [← SortedCode.pack_unpack sort1 q1,
              ← SortedCode.pack_unpack sort1 q2]
            exact SortedCode.pack_eq_of_equiv hTyEq
          exact SemValEquiv.trans (SemTyEquiv.symm hT1) hT2
            (SemValEquiv.symm hT1 hQ1) (hqEq ▸ hQ2)
        have hFallback :
            conv (fuel' + 1) prog tyEnv (.space 0) v1 v2 = .ok true →
            SemValEquiv T T sv1 sv2 := by
          intro hC0
          cases v1 with
          | space n1 =>
            cases v2 with
            | space n2 =>
                exact hTypeForm
                  (Or.inl ⟨n1, rfl⟩) (Or.inl ⟨n2, rfl⟩) hC0
            | _ => simp [conv] at hC0
          | intTy ty1 =>
            cases v2 with
            | intTy ty2 =>
                exact hTypeForm (Or.inr (Or.inl ⟨ty1, rfl⟩))
                  (Or.inr (Or.inl ⟨ty2, rfl⟩)) hC0
            | _ => simp [conv] at hC0
          | unitTy =>
            cases v2 with
            | unitTy =>
                exact hTypeForm
                  (Or.inr (Or.inr (Or.inl rfl)))
                  (Or.inr (Or.inr (Or.inl rfl))) hC0
            | _ => simp [conv] at hC0
          | boolTy =>
            cases v2 with
            | boolTy =>
                exact hTypeForm
                  (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                  (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hC0
            | _ => simp [conv] at hC0
          | neverTy =>
            cases v2 with
            | neverTy =>
                exact hTypeForm
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hC0
            | _ => simp [conv] at hC0
          | prop =>
            cases v2 with
            | prop =>
                exact hTypeForm
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hC0
            | _ => simp [conv] at hC0
          | isTrue c01 =>
            cases v2 with
            | isTrue c02 =>
              exact hTypeForm
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c01,
                  rfl⟩)))))))
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c02,
                  rfl⟩))))))) hC0
            | _ => simp [conv] at hC0
          | pi k1 m1 d1 cl1 =>
            cases v2 with
            | pi k2 m2 d2 cl2 =>
              exact hTypeForm
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨k1, m1, d1, cl1, rfl⟩))))))))
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨k2, m2, d2, cl2, rfl⟩)))))))) hC0
            | _ => simp [conv] at hC0
          | sigma m1a m2a f1 cl1 =>
            cases v2 with
            | sigma m1b m2b f2 cl2 =>
              exact hTypeForm
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl ⟨m1a, m2a, f1, cl1, rfl⟩)))))))))
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl ⟨m1b, m2b, f2, cl2, rfl⟩))))))))) hC0
            | _ => simp [conv] at hC0
          | liftTy d1 t1 =>
            cases v2 with
            | liftTy d2 t2 =>
              exact hTypeForm
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr ⟨d1, t1, rfl⟩)))))))))
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr ⟨d2, t2, rfl⟩))))))))) hC0
            | _ => simp [conv] at hC0
          | cap => exact False.elim (evalValSem_not_cap hProp hV1)
          | capRef id => exact False.elim (evalValSem_not_capRef hProp hV1)
          | trueIntro => exact False.elim (evalValSem_not_trueIntro hProp hV1)
          | unitLit =>
            cases v2 with
            | unitLit =>
              obtain ⟨hT1, hU1⟩ := evalValSem_inv_unitLit hProp hV1
              obtain ⟨hT2, hU2⟩ := evalValSem_inv_unitLit hProp hV2
              exact SemValEquiv.trans (SemTyEquiv.symm hT1) hT2
                (SemValEquiv.symm hT1 hU1) hU2
            | _ => simp [conv] at hC0
          | boolLit b1 =>
            cases v2 with
            | boolLit b2 =>
              simp only [conv, Except.ok.injEq, beq_iff_eq] at hC0; subst hC0
              obtain ⟨hT1, hB1⟩ := evalValSem_inv_boolLit hProp hV1
              obtain ⟨hT2, hB2⟩ := evalValSem_inv_boolLit hProp hV2
              exact SemValEquiv.trans (SemTyEquiv.symm hT1) hT2
                (SemValEquiv.symm hT1 hB1) hB2
            | _ => simp [conv] at hC0
          | intLit w1 =>
            cases v2 with
            | intLit w2 =>
              simp only [conv, Except.ok.injEq, beq_iff_eq] at hC0; subst hC0
              obtain ⟨hT1, hW1⟩ := evalValSem_inv_intLit hProp hV1
              obtain ⟨hT2, hW2⟩ := evalValSem_inv_intLit hProp hV2
              exact SemValEquiv.trans (SemTyEquiv.symm hT1) hT2
                (SemValEquiv.symm hT1 hW1) hW2
            | _ => simp [conv] at hC0
          | lam cl1 =>
            rcases cl1 with ⟨e1, b1⟩
            cases v2 with
            | lam cl2 =>
              rcases cl2 with ⟨e2, b2⟩
              unfold conv at hC0; dsimp only at hC0
              obtain ⟨bv1, hApp1, h1⟩ := except_bind_ok hC0
              obtain ⟨bv2, hApp2, hBodyConv⟩ := except_bind_ok h1
              obtain ⟨sA1, sB1, A1, B1, sEnv1, f1, cRes1, hNotProp1, hE1, hB1,
                hT1, hF1⟩ :=
                evalValSem_inv_lam_nonprop hProp hV1
              obtain ⟨sA2, sB2, A2, B2, sEnv2, f2, cRes2, hNotProp2, hE2, hB2,
                hT2, hF2⟩ :=
                evalValSem_inv_lam_nonprop hProp hV2
              have hPiEq : SemTyEquiv (SemTy.ofSorted (SortedCode.mkPi A1 B1))
                  (SemTy.ofSorted (SortedCode.mkPi A2 B2)) :=
                SemTyEquiv.trans hT1 (SemTyEquiv.symm hT2)
              obtain ⟨hDomEq, hCodEq⟩ :=
                SortedCode.mkPi_equiv_inv hNotProp1 hPiEq
              let f2' := (SemTyEquiv.symm hPiEq).transport f2
              have hF2' : SemValEquiv (SemTy.ofSorted (SortedCode.mkPi A2 B2))
                  (SemTy.ofSorted (SortedCode.mkPi A1 B1)) f2 f2' :=
                (SemTyEquiv.symm hPiEq).transport_spec f2
              have hF1F2' : SemValEquiv (SemTy.ofSorted (SortedCode.mkPi A1 B1))
                  (SemTy.ofSorted (SortedCode.mkPi A1 B1)) f1 f2' := by
                refine (SortedCode.mkPi_valEq_iff f1 f2').mpr (fun a1 => ?_)
                let a2 := hDomEq.transport a1
                have hArgV : SemValEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2)
                  a1 a2 :=
                  hDomEq.transport_spec a1
                obtain ⟨cA, hRel1⟩ := (SemTy.ofSorted A1).toSemType.realized a1
                have hRel2 : (SemTy.ofSorted A2).toSemType.valRel cA a2 :=
                  (hArgV.valRelIff hDomEq cA).mp hRel1
                let e : SemEntry prog := ⟨SemTy.ofSorted A1, a1, cA, hRel1⟩
                have hEnv' := hEnv.push (e := e) (ty := .space 0) (Or.inl rfl)
                have hFresh1 : EvalValSem prog Δ (lvl + 1) (updateAssign ρ lvl
                  e)
                    (.neu (.var tyEnv.length)) (SemTy.ofSorted A1) a1 cA := by
                  rw [hEnv.1]; exact EvalValSem.freshVar e
                have hFresh2 := EvalValSem.cast hFresh1 hDomEq hArgV
                have hEv1 := applyClosure_sound_sem hDefValid hRel1 hApp1
                  (hE1.extend e) hFresh1 (hB1 a1 cA hRel1)
                have hEv2 := applyClosure_sound_sem hDefValid hRel2 hApp2
                  (hE2.extend e) hFresh2 (hB2 a2 cA hRel2)
                have hCodSym := SemTyEquiv.symm (hCodEq a1 a2 hArgV)
                let y2' := hCodSym.transport (SortedCode.mkPi_app f2 a2)
                have hY2' : SemValEquiv (SemTy.ofSorted (B2 a2)) (SemTy.ofSorted
                  (B1 a1))
                    (SortedCode.mkPi_app f2 a2) y2' := hCodSym.transport_spec _
                have hConvV :=
                  conv_sound_val hDefValid hEnv' hBodyConv (Or.inl rfl)
                  hEv1 (EvalValSem.cast hEv2 hCodSym hY2')
                have hAppF2' :=
                  SortedCode.mkPi_valEq_app hNotProp2 (SemTyEquiv.symm hPiEq)
                  hF2' (SemValEquiv.symm hDomEq hArgV)
                have hEq12 : SemValEquiv (SemTy.ofSorted (B1 a1))
                  (SemTy.ofSorted (B1 a1))
                    (SortedCode.mkPi_app f1 a1) (SortedCode.mkPi_app f2' a1) :=
                  SemValEquiv.trans (SemTyEquiv.refl _) (SemTyEquiv.refl _)
                    hConvV
                    (SemValEquiv.trans (SemTyEquiv.symm hCodSym) hCodSym
                      (SemValEquiv.symm hCodSym hY2') hAppF2')
                exact SemValEquiv.eq_of_same hEq12
              have hF1F2 : SemValEquiv (SemTy.ofSorted (SortedCode.mkPi A1 B1))
                  (SemTy.ofSorted (SortedCode.mkPi A2 B2)) f1 f2 :=
                SemValEquiv.trans (SemTyEquiv.refl _) hPiEq hF1F2'
                  (SemValEquiv.symm (SemTyEquiv.symm hPiEq) hF2')
              exact SemValEquiv.trans (SemTyEquiv.symm hT1) hT1
                (SemValEquiv.symm hT1 hF1)
                (SemValEquiv.trans hPiEq hT2 hF1F2 hF2)
            | _ => simp [conv] at hC0
          | pair m1a m2a a1 b1 =>
            cases v2 with
            | pair m1b m2b a2 b2 =>
              unfold conv at hC0; dsimp only at hC0
              split at hC0
              · cases hC0
              · rename_i hMults
                simp only [Bool.or_eq_true, not_or] at hMults
                have hm1 := mult_bne_false hMults.1
                have hm2 := mult_bne_false hMults.2
                subst hm1; subst hm2
                obtain ⟨ok1, hConv1, h1⟩ := except_bind_ok hC0
                cases ok1
                · cases h1
                · obtain ⟨sA1, sB1, hA1, A1, B1, va1, vb1, cA1, cB1, hEvA1,
                    hEvB1, hT1, hP1⟩ :=
                    evalValSem_inv_pair_nonprop hProp hV1
                  obtain ⟨sA2, sB2, hA2, A2, B2, va2, vb2, cA2, cB2, hEvA2,
                    hEvB2, hT2, hP2⟩ :=
                    evalValSem_inv_pair_nonprop hProp hV2
                  have hSigEq := SemTyEquiv.trans hT1 (SemTyEquiv.symm hT2)
                  obtain ⟨_, _, hDomEq, hCodEq⟩ :=
                    SortedCode.mkSigma_equiv_inv hSigEq
                  let p2' := (SemTyEquiv.symm hSigEq).transport
                    (SortedCode.mkSigma_pair (m1 := m1a) (m2 := m2a) (hA :=
                      hA2) va2 vb2)
                  have hP2' : SemValEquiv
                      (SemTy.ofSorted (SortedCode.mkSigma m1a m2a A2 hA2 B2))
                      (SemTy.ofSorted (SortedCode.mkSigma m1a m2a A1 hA1 B1))
                      (SortedCode.mkSigma_pair (m1 := m1a) (m2 := m2a) (hA :=
                        hA2) va2 vb2) p2' :=
                    (SemTyEquiv.symm hSigEq).transport_spec _
                  obtain ⟨hProjFst, hProjSnd⟩ :=
                    SortedCode.mkSigma_valEq_proj (SemTyEquiv.symm hSigEq) hP2'
                  rw [SortedCode.mkSigma_toPair_pair (m1 := m1a) (m2 :=
                    m2a) (hA := hA2) va2 vb2] at hProjFst hProjSnd
                  have hDomSym := SemTyEquiv.symm hDomEq
                  let va2' := hDomSym.transport va2
                  have hVa2' : SemValEquiv (SemTy.ofSorted A2) (SemTy.ofSorted
                    A1) va2 va2' :=
                    hDomSym.transport_spec va2
                  have hConvA :=
                    conv_sound_val hDefValid hEnv hConv1 (Or.inl rfl)
                    hEvA1 (EvalValSem.cast hEvA2 hDomSym hVa2')
                  have hVaEq : SemValEquiv (SemTy.ofSorted A1) (SemTy.ofSorted
                    A2) va1 va2 :=
                    SemValEquiv.trans (SemTyEquiv.refl _) hDomEq hConvA
                      (SemValEquiv.symm hDomSym hVa2')
                  have hFstEq : va1 = (SortedCode.mkSigma_toPair p2').1 :=
                    SemValEquiv.eq_of_same (SemValEquiv.trans hDomEq hDomSym
                      hVaEq hProjFst)
                  have hCodSym := SemTyEquiv.symm (hCodEq va1 va2 hVaEq)
                  let vb2' := hCodSym.transport vb2
                  have hVb2' : SemValEquiv (SemTy.ofSorted (B2 va2))
                    (SemTy.ofSorted (B1 va1))
                      vb2 vb2' := hCodSym.transport_spec vb2
                  have hConvB := conv_sound_val hDefValid hEnv h1 (Or.inl rfl)
                    hEvB1 (EvalValSem.cast hEvB2 hCodSym hVb2')
                  have hVbEq : SemValEquiv (SemTy.ofSorted (B1 va1))
                    (SemTy.ofSorted (B2 va2))
                      vb1 vb2 :=
                    SemValEquiv.trans (SemTyEquiv.refl _) (hCodEq va1 va2 hVaEq)
                      hConvB
                      (SemValEquiv.symm hCodSym hVb2')
                  have hSndEq : SemValEquiv
                      (SemTy.ofSorted (B1 (SortedCode.mkSigma_toPair
                        (SortedCode.mkSigma_pair (m1 := m1a) (m2 := m2a) (hA :=
                          hA1) va1 vb1)).1))
                      (SemTy.ofSorted (B1 (SortedCode.mkSigma_toPair p2').1))
                      (SortedCode.mkSigma_toPair
                        (SortedCode.mkSigma_pair (m1 := m1a) (m2 := m2a) (hA :=
                          hA1) va1 vb1)).2
                      (SortedCode.mkSigma_toPair p2').2 := by
                    rw [SortedCode.mkSigma_toPair_pair (m1 := m1a) (m2 :=
                      m2a) (hA := hA1) va1 vb1]
                    exact SemValEquiv.trans (hCodEq va1 va2 hVaEq)
                      (SemTyEquiv.symm (hCodEq _ va2 (SemValEquiv.symm hDomSym
                        hProjFst)))
                      hVbEq hProjSnd
                  have hPairEq' : SemValEquiv
                      (SemTy.ofSorted (SortedCode.mkSigma m1a m2a A1 hA1 B1))
                      (SemTy.ofSorted (SortedCode.mkSigma m1a m2a A1 hA1 B1))
                      (SortedCode.mkSigma_pair (m1 := m1a) (m2 := m2a) (hA :=
                        hA1) va1 vb1) p2' :=
                    SortedCode.mkSigma_valEq_of_proj
                      (by rw [SortedCode.mkSigma_toPair_pair (m1 := m1a) (m2 :=
                        m2a) (hA := hA1) va1 vb1]; exact hFstEq)
                      hSndEq
                  have hPairEq :=
                    SemValEquiv.trans (SemTyEquiv.refl _) hSigEq hPairEq'
                    (SemValEquiv.symm (SemTyEquiv.symm hSigEq) hP2')
                  exact SemValEquiv.trans (SemTyEquiv.symm hT1) hT1
                    (SemValEquiv.symm hT1 hP1)
                    (SemValEquiv.trans hSigEq hT2 hPairEq hP2)
            | _ => simp [conv] at hC0
          | lift a1 =>
            cases v2 with
            | lift a2 =>
              unfold conv at hC0; dsimp only at hC0
              obtain ⟨sA1, sO1, d1, A1, hL1, va1, cA1, hEvA1, hT1, hU1⟩ :=
                evalValSem_inv_lift_nonprop hProp hV1
              obtain ⟨sA2, sO2, d2, A2, hL2, va2, cA2, hEvA2, hT2, hU2⟩ :=
                evalValSem_inv_lift_nonprop hProp hV2
              have hLiftEq := SemTyEquiv.trans hT1 (SemTyEquiv.symm hT2)
              have hInEq := SortedCode.mkLift_equiv_inv hLiftEq
              let x2' :=
                (SemTyEquiv.symm hLiftEq).transport (SortedCode.mkLift_up d2 hL2
                va2)
              have hX2' : SemValEquiv (SemTy.ofSorted (SortedCode.mkLift d2 A2
                hL2))
                  (SemTy.ofSorted (SortedCode.mkLift d1 A1 hL1))
                  (SortedCode.mkLift_up d2 hL2 va2) x2' :=
                (SemTyEquiv.symm hLiftEq).transport_spec _
              have hDownProj :=
                SortedCode.mkLift_valEq_down (SemTyEquiv.symm hLiftEq) hX2'
              rw [SortedCode.mkLift_down_up d2 hL2 va2] at hDownProj
              have hInSym := SemTyEquiv.symm hInEq
              let va2' := hInSym.transport va2
              have hVa2' : SemValEquiv (SemTy.ofSorted A2) (SemTy.ofSorted A1)
                va2 va2' :=
                hInSym.transport_spec va2
              have hConvA := conv_sound_val hDefValid hEnv hC0 (Or.inl rfl)
                hEvA1 (EvalValSem.cast hEvA2 hInSym hVa2')
              have hVaEq : SemValEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2)
                va1 va2 :=
                SemValEquiv.trans (SemTyEquiv.refl _) hInEq hConvA
                  (SemValEquiv.symm hInSym hVa2')
              have hDownEq : SortedCode.mkLift_down (SortedCode.mkLift_up d1 hL1
                va1) =
                  SortedCode.mkLift_down x2' := by
                rw [SortedCode.mkLift_down_up d1 hL1 va1]
                exact SemValEquiv.eq_of_same (SemValEquiv.trans hInEq hInSym
                  hVaEq hDownProj)
              have hLiftV' := SortedCode.mkLift_valEq_of_down hDownEq
              have hLiftV :=
                SemValEquiv.trans (SemTyEquiv.refl _) hLiftEq hLiftV'
                (SemValEquiv.symm (SemTyEquiv.symm hLiftEq) hX2')
              exact SemValEquiv.trans (SemTyEquiv.symm hT1) hT1
                (SemValEquiv.symm hT1 hU1)
                (SemValEquiv.trans hLiftEq hT2 hLiftV hU2)
            | _ => simp [conv] at hC0
          | neu n1 =>
            cases v2 with
            | neu n2 =>
              unfold conv at hC0; dsimp only at hC0
              obtain ⟨opt, hNeuConv, hIsSome⟩ := except_bind_ok hC0
              cases opt with
              | none => cases hIsSome
              | some synthTy =>
                obtain ⟨T10, sv10, hN1, hT10, hV10⟩ :=
                  evalValSem_to_neu hProp hV1
                obtain ⟨T20, sv20, hN2, hT20, hV20⟩ :=
                  evalValSem_to_neu hProp hV2
                rcases convNeutral_sound hDefValid hEnv hNeuConv hN1 hN2 with
                  hP | ⟨hTEq, hVEq, _⟩
                · exact False.elim (hProp (hP.of_equiv hT10))
                · exact SemValEquiv.trans (SemTyEquiv.symm hT10)
                    (SemTyEquiv.trans hTEq hT20)
                    (SemValEquiv.symm hT10 hV10) (SemValEquiv.trans hTEq hT20
                      hVEq hV20)
            | _ => simp [conv] at hC0
        by_cases hSpecial : (∃ condV, ty = .isTrue condV) ∨
            (∃ k m domTy cod, ty = .pi k m domTy cod) ∨
            (∃ m1 m2 fstTy sndCl, ty = .sigma m1 m2 fstTy sndCl) ∨
            (∃ delta innerTy, ty = .liftTy delta innerTy)
        · rcases hSpecial with ⟨condV, rfl⟩ | ⟨k, m, domTy, ⟨clEnv, codBody⟩,
            rfl⟩ |
            ⟨m1, m2, fstTy, ⟨clEnv, sndBody⟩, rfl⟩ | ⟨delta, innerTy, rfl⟩
          · rcases hTy with hAbs | hTySem
            · cases hAbs
            · obtain ⟨b, _, hPEq⟩ := evalTySem_inv_isTrue hTySem
              exact False.elim (hProp ⟨_, SemTyEquiv.symm hPEq⟩)
          · rcases hTy with hAbs | hTySem
            · cases hAbs
            · unfold conv at hConv; dsimp only at hConv
              obtain ⟨codTy, hCodApp, h1⟩ := except_bind_ok hConv
              obtain ⟨lhs, hLhsApp, h2⟩ := except_bind_ok h1
              obtain ⟨rhs, hRhsApp, hResConv⟩ := except_bind_ok h2
              obtain ⟨_, sA, sB, A, B, sEnv, cDom, cCod, hD, hE, hC, hPiEq⟩ :=
                evalTySem_inv_pi hTySem
              have hPiSym := SemTyEquiv.symm hPiEq
              let f1 := hPiSym.transport sv1
              let f2 := hPiSym.transport sv2
              have hF1 : SemValEquiv T (SemTy.ofSorted (SortedCode.mkPi A B))
                sv1 f1 :=
                hPiSym.transport_spec sv1
              have hF2 : SemValEquiv T (SemTy.ofSorted (SortedCode.mkPi A B))
                sv2 f2 :=
                hPiSym.transport_spec sv2
              have hEvF1 := EvalValSem.cast hV1 hPiSym hF1
              have hEvF2 := EvalValSem.cast hV2 hPiSym hF2
              obtain ⟨cl1, hCl1Eq, hCl1⟩ :=
                (SortedCode.mkPi_valRel c1 f1).mp hEvF1.toEvalVal.2
              obtain ⟨cl2, hCl2Eq, hCl2⟩ :=
                (SortedCode.mkPi_valRel c2 f2).mp hEvF2.toEvalVal.2
              subst hCl1Eq; subst hCl2Eq
              have hF12 : SemValEquiv (SemTy.ofSorted (SortedCode.mkPi A B))
                  (SemTy.ofSorted (SortedCode.mkPi A B)) f1 f2 := by
                refine (SortedCode.mkPi_valEq_iff f1 f2).mpr (fun a => ?_)
                obtain ⟨cA, hRelA⟩ := (SemTy.ofSorted A).toSemType.realized a
                obtain ⟨cRes1, hCEv1, _⟩ := hCl1 a cA hRelA
                obtain ⟨cRes2, hCEv2, _⟩ := hCl2 a cA hRelA
                let e : SemEntry prog := ⟨SemTy.ofSorted A, a, cA, hRelA⟩
                have hEnv' := hEnv.push (e := e)
                  (Or.inr (.sort hD (SortedCode.unpack_pack A)))
                have hFresh : EvalValSem prog Δ (lvl + 1) (updateAssign ρ lvl e)
                    (.neu (.var tyEnv.length)) (SemTy.ofSorted A) a cA := by
                  rw [hEnv.1]; exact EvalValSem.freshVar e
                have hCodEv := applyClosure_sound_sem hDefValid hRelA hCodApp
                  (hE.extend e) hFresh (hC a cA hRelA)
                have hLhsEv := applyVal_sound_sem hDefValid hLhsApp
                  (hEvF1.extend e) hFresh hCEv1
                have hRhsEv := applyVal_sound_sem hDefValid hRhsApp
                  (hEvF2.extend e) hFresh hCEv2
                have hCodTySem : EvalTySem prog Δ (lvl + 1) (updateAssign ρ lvl
                  e)
                    codTy (SemTy.ofSorted (B a)) :=
                  .sort hCodEv (SortedCode.unpack_pack (B a))
                exact SemValEquiv.eq_of_same
                  (conv_sound_val hDefValid hEnv' hResConv (Or.inr hCodTySem)
                    hLhsEv hRhsEv)
              exact SemValEquiv.trans hPiSym hPiEq hF1
                (SemValEquiv.trans (SemTyEquiv.refl _) hPiEq hF12
                  (SemValEquiv.symm hPiSym hF2))
          · rcases hTy with hAbs | hTySem
            · cases hAbs
            · unfold conv at hConv; dsimp only at hConv
              obtain ⟨l1, hFst1, h1⟩ := except_bind_ok hConv
              obtain ⟨r1, hFst2, h2⟩ := except_bind_ok h1
              obtain ⟨ok1, hConv1, h3⟩ := except_bind_ok h2
              cases ok1
              · cases h3
              · obtain ⟨sndTy, hSndApp, h4⟩ := except_bind_ok h3
                obtain ⟨l2, hSnd1, h5⟩ := except_bind_ok h4
                obtain ⟨r2, hSnd2, hConv2⟩ := except_bind_ok h5
                obtain ⟨sA, sB, hA, A, B, sEnv, cFst, cB, hF, hE, hS, hSigEq⟩ :=
                  evalTySem_inv_sigma hTySem
                have hSigSym := SemTyEquiv.symm hSigEq
                let p1 := hSigSym.transport sv1
                let p2 := hSigSym.transport sv2
                have hP1 : SemValEquiv T (SemTy.ofSorted (SortedCode.mkSigma m1
                  m2 A hA B)) sv1 p1 :=
                  hSigSym.transport_spec sv1
                have hP2 : SemValEquiv T (SemTy.ofSorted (SortedCode.mkSigma m1
                  m2 A hA B)) sv2 p2 :=
                  hSigSym.transport_spec sv2
                have hEvP1 := EvalValSem.cast hV1 hSigSym hP1
                have hEvP2 := EvalValSem.cast hV2 hSigSym hP2
                obtain ⟨cA1, cB1, hC1Eq, _, _⟩ :=
                  (SortedCode.mkSigma_valRel c1 p1).mp hEvP1.toEvalVal.2
                obtain ⟨cA2, cB2, hC2Eq, _, _⟩ :=
                  (SortedCode.mkSigma_valRel c2 p2).mp hEvP2.toEvalVal.2
                subst hC1Eq; subst hC2Eq
                have hL1Ev := fstVal_sound_sem hFst1 hEvP1
                have hR1Ev := fstVal_sound_sem hFst2 hEvP2
                have hFstTySem : EvalTySem prog Δ lvl ρ fstTy (SemTy.ofSorted
                  A) :=
                  .sort hF (SortedCode.unpack_pack A)
                have hFstEq : (SortedCode.mkSigma_toPair p1).1 =
                  (SortedCode.mkSigma_toPair p2).1 :=
                  SemValEquiv.eq_of_same
                    (conv_sound_val hDefValid hEnv hConv1 (Or.inr hFstTySem)
                      hL1Ev hR1Ev)
                have hSndTyEv :=
                  applyClosure_sound_sem hDefValid hL1Ev.toEvalVal.2
                  hSndApp hE hL1Ev (hS _ cA1 hL1Ev.toEvalVal.2)
                have hSndTySem : EvalTySem prog Δ lvl ρ sndTy
                    (SemTy.ofSorted (B (SortedCode.mkSigma_toPair p1).1)) :=
                  .sort hSndTyEv (SortedCode.unpack_pack _)
                have hL2Ev := sndVal_sound_sem hSnd1 hEvP1
                have hR2Ev := sndVal_sound_sem hSnd2 hEvP2
                obtain ⟨r2Sv, hR2Cast, hR2Eq⟩ :=
                  eq_subst_evalValSem (F := fun a =>
                    SemTy.ofSorted (B a)) hFstEq hR2Ev
                have hSndEq0 :=
                  conv_sound_val hDefValid hEnv hConv2 (Or.inr hSndTySem) hL2Ev
                  hR2Cast
                have hSndEq : SemValEquiv
                    (SemTy.ofSorted (B (SortedCode.mkSigma_toPair p1).1))
                    (SemTy.ofSorted (B (SortedCode.mkSigma_toPair p2).1))
                    (SortedCode.mkSigma_toPair p1).2 (SortedCode.mkSigma_toPair
                      p2).2 :=
                  SemValEquiv.trans (SemTyEquiv.refl _)
                    (by rw [hFstEq]; exact SemTyEquiv.refl _) hSndEq0 hR2Eq
                have hP12 := SortedCode.mkSigma_valEq_of_proj hFstEq hSndEq
                exact SemValEquiv.trans hSigSym hSigEq hP1
                  (SemValEquiv.trans (SemTyEquiv.refl _) hSigEq hP12
                    (SemValEquiv.symm hSigSym hP2))
          · rcases hTy with hAbs | hTySem
            · cases hAbs
            · unfold conv at hConv; dsimp only at hConv
              obtain ⟨l1, hLow1, h1⟩ := except_bind_ok hConv
              obtain ⟨r1, hLow2, hConvIn⟩ := except_bind_ok h1
              obtain ⟨sA, sO, A, hLift, cTy, hIn, hLiftEq⟩ :=
                evalTySem_inv_liftTy hTySem
              have hLiftSym := SemTyEquiv.symm hLiftEq
              let x1 := hLiftSym.transport sv1
              let x2 := hLiftSym.transport sv2
              have hX1 : SemValEquiv T (SemTy.ofSorted (SortedCode.mkLift delta
                A hLift)) sv1 x1 :=
                hLiftSym.transport_spec sv1
              have hX2 : SemValEquiv T (SemTy.ofSorted (SortedCode.mkLift delta
                A hLift)) sv2 x2 :=
                hLiftSym.transport_spec sv2
              have hEvX1 := EvalValSem.cast hV1 hLiftSym hX1
              have hEvX2 := EvalValSem.cast hV2 hLiftSym hX2
              obtain ⟨cIn1, hC1Eq, _⟩ :=
                (SortedCode.mkLift_valRel c1 x1).mp hEvX1.toEvalVal.2
              obtain ⟨cIn2, hC2Eq, _⟩ :=
                (SortedCode.mkLift_valRel c2 x2).mp hEvX2.toEvalVal.2
              subst hC1Eq; subst hC2Eq
              have hL1Ev := lowerVal_sound_sem hLow1 hEvX1
              have hR1Ev := lowerVal_sound_sem hLow2 hEvX2
              have hInTySem : EvalTySem prog Δ lvl ρ innerTy (SemTy.ofSorted
                A) :=
                .sort hIn (SortedCode.unpack_pack A)
              have hDownEq : SortedCode.mkLift_down x1 = SortedCode.mkLift_down
                x2 :=
                SemValEquiv.eq_of_same
                  (conv_sound_val hDefValid hEnv hConvIn (Or.inr hInTySem) hL1Ev
                    hR1Ev)
              have hX12 := SortedCode.mkLift_valEq_of_down hDownEq
              exact SemValEquiv.trans hLiftSym hLiftEq hX1
                (SemValEquiv.trans (SemTyEquiv.refl _) hLiftEq hX12
                  (SemValEquiv.symm hLiftSym hX2))
        · exact hFallback (by
            rw [← conv_ty_irrel
              (fun c h => hSpecial (Or.inl ⟨c, h⟩))
              (fun k m d cl h => hSpecial (Or.inr (Or.inl ⟨k, m, d, cl, h⟩)))
              (fun m1 m2 f cl h => hSpecial (Or.inr (Or.inr (Or.inl ⟨m1, m2, f,
                cl, h⟩))))
              (fun d t h => hSpecial (Or.inr (Or.inr (Or.inr ⟨d, t, h⟩))))]
            exact hConv)
  termination_by (fuel, (1 : Nat))
  decreasing_by
    all_goals
      simp_wf
      try omega

  public theorem convNeutral_sound {fuel : Nat} {prog : CProgram} {Δ : DefTable
      prog}
      (hDefValid : DefTableValid prog Δ)
      {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
      (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
      {n1 n2 : Neutral} {synthTy : Val} {T1 T2 : SemTy prog}
      {sv1 : SemVal T1} {sv2 : SemVal T2} {c1 c2 : CVal}
      (hConv : convNeutral fuel prog tyEnv n1 n2 = .ok (some synthTy))
      (hN1 : EvalNeuSem prog Δ lvl ρ n1 T1 sv1 c1)
      (hN2 : EvalNeuSem prog Δ lvl ρ n2 T2 sv2 c2) :
      IsPropTy T1 ∨
        (SemTyEquiv T1 T2 ∧ SemValEquiv T1 T2 sv1 sv2 ∧
          (synthTy = .space 0 ∨ EvalTySem prog Δ lvl ρ synthTy T1)) := by
    cases fuel with
    | zero => simp [convNeutral] at hConv
    | succ fuel' =>
      cases hN1 with
      | @var l1 hLt1 =>
        cases hN2 with
        | @var l2 hLt2 =>
          unfold convNeutral at hConv; dsimp only at hConv
          split at hConv
          · cases hConv
          · rename_i hEq
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hEq; subst hEq
            obtain ⟨ty, hLook, hValid⟩ := hEnv.2 l1 hLt1
            rw [hLook] at hConv
            cases hConv
            exact Or.inr ⟨SemTyEquiv.refl _, SemValEquiv.refl _ _, hValid⟩
        | _ => simp [convNeutral] at hConv
      | @defRef id1 d1 e1 hDef1 hPure1 hDelta1 _ =>
        cases hN2 with
        | @defRef id2 d2 e2 hDef2 hPure2 hDelta2 _ =>
          unfold convNeutral at hConv; dsimp only at hConv
          split at hConv
          · cases hConv
          · rename_i hEq
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hEq; subst hEq
            have hDEq : d1 = d2 := Option.some.inj (hDef1.symm.trans hDef2)
            subst hDEq
            have hEEq : e1 = e2 := Option.some.inj (hDelta1.symm.trans hDelta2)
            subst hEEq
            rw [hDef1] at hConv; dsimp only at hConv
            obtain ⟨ty, hTyEv, hOk⟩ := except_bind_ok hConv
            cases hOk
            obtain ⟨d', hDef', _, _, s, tySv, tyC, hTySEv, hTyEq⟩ :=
              hDefValid id1 e1 hDelta1
            have hD'Eq : d' = d1 := Option.some.inj (hDef'.symm.trans hDef1)
            subst hD'Eq
            rw [hPure1] at hTyEv
            have hEvalTy := eval_sound_sem hDefValid hTyEv
              (EvalValListSem.nil (lvl := lvl) (ρ := ρ)) hTySEv
            exact Or.inr ⟨SemTyEquiv.refl _, SemValEquiv.refl _ _,
              Or.inr (.sort hEvalTy hTyEq)⟩
        | _ => simp [convNeutral] at hConv
      | @app fn1 arg1 Tf1 Ta1 f01 a01 sA1 sB1 A1 B1 f1 a1 cl1 cA1 cRes1
          hFn1 hTf1 hVf1 hArg1 hTa1 hVa1 _ =>
        cases hN2 with
        | @app fn2 arg2 Tf2 Ta2 f02 a02 sA2 sB2 A2 B2 f2 a2 cl2 cA2 cRes2
            hFn2 hTf2 hVf2 hArg2 hTa2 hVa2 _ =>
          by_cases hPropOut : IsPropTy (SemTy.ofSorted (B1 a1))
          · exact Or.inl hPropOut
          · unfold convNeutral at hConv; dsimp only at hConv
            obtain ⟨opt, hFnConv, h1⟩ := except_bind_ok hConv
            cases opt with
            | none => cases h1
            | some fnTy =>
              cases fnTy with
              | pi k m domTy codCl =>
                rcases codCl with ⟨clEnv, codBody⟩
                dsimp only at h1
                obtain ⟨argOk, hArgConv, h2⟩ := except_bind_ok h1
                cases argOk
                · cases h2
                · obtain ⟨resTy, hResApp, hOk⟩ := except_bind_ok h2
                  cases hOk
                  have hNotPropPi1 := not_isPropTy_pi A1 B1 a1 hPropOut
                  rcases convNeutral_sound hDefValid hEnv hFnConv hFn1 hFn2 with
                    hPropFn | ⟨hFnTEq, hFnVEq, hFnTySem⟩
                  · exact False.elim (hNotPropPi1 (hPropFn.of_equiv hTf1))
                  · rcases hFnTySem with hAbs | hFnPiSem
                    · cases hAbs
                    · obtain ⟨_, sAs, sBs, As, Bs, sEnvS, _, _, hDomS, hES, hCS,
                        hPiSEq⟩ :=
                        evalTySem_inv_pi hFnPiSem
                      have hPi12 : SemTyEquiv (SemTy.ofSorted (SortedCode.mkPi
                        A1 B1))
                          (SemTy.ofSorted (SortedCode.mkPi A2 B2)) :=
                        SemTyEquiv.trans (SemTyEquiv.symm hTf1)
                          (SemTyEquiv.trans hFnTEq hTf2)
                      have hPiS1 : SemTyEquiv (SemTy.ofSorted (SortedCode.mkPi
                        As Bs))
                          (SemTy.ofSorted (SortedCode.mkPi A1 B1)) :=
                        SemTyEquiv.trans hPiSEq hTf1
                      have hNotPropPiS : ¬ IsPropTy (SemTy.ofSorted
                        (SortedCode.mkPi As Bs)) :=
                        fun hP => hNotPropPi1 (hP.of_equiv hPiS1)
                      obtain ⟨hDom12, hCod12⟩ :=
                        SortedCode.mkPi_equiv_inv hNotPropPi1 hPi12
                      obtain ⟨hDomS1, hCodS1⟩ :=
                        SortedCode.mkPi_equiv_inv hNotPropPiS hPiS1
                      have hDomS2 := SemTyEquiv.trans hDomS1 hDom12
                      have hDom1S := SemTyEquiv.symm hDomS1
                      have hDom2S := SemTyEquiv.symm hDomS2
                      let a1s := hDom1S.transport a1
                      let a2s := hDom2S.transport a2
                      have hA1s : SemValEquiv (SemTy.ofSorted A1)
                        (SemTy.ofSorted As) a1 a1s :=
                        hDom1S.transport_spec a1
                      have hA2s : SemValEquiv (SemTy.ofSorted A2)
                        (SemTy.ofSorted As) a2 a2s :=
                        hDom2S.transport_spec a2
                      have hEvA1s := EvalValSem.cast ⟨_, _, hArg1, hTa1,
                        hVa1⟩ hDom1S hA1s
                      have hEvA2s := EvalValSem.cast ⟨_, _, hArg2, hTa2,
                        hVa2⟩ hDom2S hA2s
                      have hDomTySem : EvalTySem prog Δ lvl ρ domTy
                        (SemTy.ofSorted As) :=
                        .sort hDomS (SortedCode.unpack_pack As)
                      have hA12s := conv_sound_val hDefValid hEnv hArgConv
                        (Or.inr hDomTySem) hEvA1s hEvA2s
                      have hA12 : SemValEquiv (SemTy.ofSorted A1)
                        (SemTy.ofSorted A2) a1 a2 :=
                        SemValEquiv.trans hDom1S hDomS2 hA1s
                          (SemValEquiv.trans (SemTyEquiv.refl _) hDomS2 hA12s
                            (SemValEquiv.symm hDom2S hA2s))
                      have hF12 : SemValEquiv (SemTy.ofSorted (SortedCode.mkPi
                        A1 B1))
                          (SemTy.ofSorted (SortedCode.mkPi A2 B2)) f1 f2 :=
                        SemValEquiv.trans (SemTyEquiv.symm hTf1)
                          (SemTyEquiv.trans hFnTEq hTf2)
                          (SemValEquiv.symm hTf1 hVf1)
                          (SemValEquiv.trans hFnTEq hTf2 hFnVEq hVf2)
                      have hResTyEv :=
                        applyClosure_sound_sem hDefValid hEvA1s.toEvalVal.2
                        hResApp hES hEvA1s (hCS a1s cA1 hEvA1s.toEvalVal.2)
                      have hResTySem : EvalTySem prog Δ lvl ρ synthTy
                        (SemTy.ofSorted (B1 a1)) :=
                        .sort hResTyEv (SemTyEquiv.trans (SortedCode.unpack_pack
                          (Bs a1s))
                          (hCodS1 a1s a1 (SemValEquiv.symm hDom1S hA1s)))
                      exact Or.inr ⟨hCod12 a1 a2 hA12,
                        SortedCode.mkPi_valEq_app hNotPropPi1 hPi12 hF12 hA12,
                        Or.inr hResTySem⟩
              | _ => cases h1
        | _ => simp [convNeutral] at hConv
      | @primBinInt op1 ty1 l1 r1 lv1 rv1 res1 Tl1 Tr1 sl1 sr1 hOp1
          hL1 hTl1 hVl1 hR1 hTr1 hVr1 =>
        cases hN2 with
        | @primBinInt op2 ty2 l2 r2 lv2 rv2 res2 Tl2 Tr2 sl2 sr2 hOp2
            hL2 hTl2 hVl2 hR2 hTr2 hVr2 =>
          unfold convNeutral at hConv; dsimp only at hConv
          split at hConv
          · cases hConv
          · rename_i hCond
            simp only [Bool.or_eq_true, not_or] at hCond
            have hOp := coreBinOp_bne_false hCond.1; subst hOp
            have hTyEq : ty1 = ty2 := by simpa [bne_iff_ne] using hCond.2
            subst hTyEq
            obtain ⟨lOk, hLConv, h1⟩ := except_bind_ok hConv
            cases lOk
            · cases h1
            · obtain ⟨rOk, hRConv, h2⟩ := except_bind_ok h1
              cases rOk
              · cases h2
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  Except.ok.injEq, Option.some.injEq] at h2
                subst h2
                have hIntTy : EvalTySem prog Δ lvl ρ (.intTy ty1)
                    (SemTy.int ty1) :=
                  .sort (EvalValSem.ofRaw (.intTy ty1))
                    (SortedCode.unpack_pack _)
                have hLvEq : lv1 = lv2 :=
                  congrArg SemVal.unInt (SemValEquiv.eq_of_same
                  (conv_sound_val hDefValid hEnv hLConv (Or.inr hIntTy)
                    ⟨_, _, hL1, hTl1, hVl1⟩ ⟨_, _, hL2, hTl2, hVl2⟩))
                have hRvEq : rv1 = rv2 :=
                  congrArg SemVal.unInt (SemValEquiv.eq_of_same
                  (conv_sound_val hDefValid hEnv hRConv (Or.inr hIntTy)
                    ⟨_, _, hR1, hTr1, hVr1⟩ ⟨_, _, hR2, hTr2, hVr2⟩))
                subst hLvEq; subst hRvEq
                cases CVal.intLit.inj (hOp1.symm.trans hOp2)
                have hIntTy' : EvalTySem prog Δ lvl ρ (coreBinOpValTy ty1 op1)
                    (SemTy.int ty1) := by
                  rw [evalPureCVal_int_valTy hOp1 rfl]; exact hIntTy
                exact Or.inr ⟨SemTyEquiv.refl _, SemValEquiv.refl _ _,
                  Or.inr hIntTy'⟩
        | @primBinCmp op2 _ _ _ _ _ _ _ _ _ _ hOp2 _ _ _ _ _ _ =>
          unfold convNeutral at hConv; dsimp only at hConv
          split at hConv
          · cases hConv
          · rename_i hOpEq
            simp only [Bool.or_eq_true, not_or] at hOpEq
            have hOp := coreBinOp_bne_false hOpEq.1; subst hOp
            exact False.elim (evalPureCVal_int_ne_bool hOp1 rfl hOp2 rfl)
        | _ => simp [convNeutral] at hConv
      | @primBinCmp op1 ty1 l1 r1 lv1 rv1 b1 Tl1 Tr1 sl1 sr1
          hOp1 hL1 hTl1 hVl1 hR1 hTr1 hVr1 =>
        cases hN2 with
        | @primBinInt op2 _ _ _ _ _ _ _ _ _ _ hOp2 _ _ _ _ _ _ =>
          unfold convNeutral at hConv; dsimp only at hConv
          split at hConv
          · cases hConv
          · rename_i hOpEq
            simp only [Bool.or_eq_true, not_or] at hOpEq
            have hOp := coreBinOp_bne_false hOpEq.1; subst hOp
            exact False.elim (evalPureCVal_int_ne_bool hOp2 rfl hOp1 rfl)
        | @primBinCmp op2 ty2 l2 r2 lv2 rv2 b2 Tl2 Tr2 sl2 sr2
            hOp2 hL2 hTl2 hVl2 hR2 hTr2 hVr2 =>
          unfold convNeutral at hConv; dsimp only at hConv
          split at hConv
          · cases hConv
          · rename_i hCond
            simp only [Bool.or_eq_true, not_or] at hCond
            have hOp := coreBinOp_bne_false hCond.1; subst hOp
            have hTyEq : ty1 = ty2 := by simpa [bne_iff_ne] using hCond.2
            subst hTyEq
            obtain ⟨lOk, hLConv, h1⟩ := except_bind_ok hConv
            cases lOk
            · cases h1
            · obtain ⟨rOk, hRConv, h2⟩ := except_bind_ok h1
              cases rOk
              · cases h2
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  Except.ok.injEq, Option.some.injEq] at h2
                subst h2
                have hIntTy : EvalTySem prog Δ lvl ρ (.intTy ty1)
                    (SemTy.int ty1) :=
                  .sort (EvalValSem.ofRaw (.intTy ty1))
                    (SortedCode.unpack_pack _)
                have hLvEq : lv1 = lv2 :=
                  congrArg SemVal.unInt (SemValEquiv.eq_of_same
                  (conv_sound_val hDefValid hEnv hLConv (Or.inr hIntTy)
                    ⟨_, _, hL1, hTl1, hVl1⟩ ⟨_, _, hL2, hTl2, hVl2⟩))
                have hRvEq : rv1 = rv2 :=
                  congrArg SemVal.unInt (SemValEquiv.eq_of_same
                  (conv_sound_val hDefValid hEnv hRConv (Or.inr hIntTy)
                    ⟨_, _, hR1, hTr1, hVr1⟩ ⟨_, _, hR2, hTr2, hVr2⟩))
                subst hLvEq; subst hRvEq
                have hbEq : b1 = b2 := CVal.bool.inj (hOp1.symm.trans hOp2)
                subst hbEq
                have hBoolTy : EvalTySem prog Δ lvl ρ (coreBinOpValTy ty1 op1)
                  SemTy.bool := by
                  rw [evalPureCVal_bool_valTy hOp1 rfl]
                  exact .sort (EvalValSem.ofRaw .boolTy)
                    (SortedCode.unpack_pack _)
                exact Or.inr ⟨SemTyEquiv.refl _, SemValEquiv.refl _ _,
                  Or.inr hBoolTy⟩
        | _ => simp [convNeutral] at hConv
      | @divUnchecked op1 ty1 l1 r1 nz1 nov1 lv1 rv1 Tl1 Tr1 Tnz1 Tnov1
          sl1 sr1 snz1 snov1 nzSv1 novSv1 cNz1 cNov1
          hL1 hTl1 hVl1 hR1 hTr1 hVr1 _ _ _ _ _ _ _ _ =>
        cases hN2 with
        | @divUnchecked op2 ty2 l2 r2 nz2 nov2 lv2 rv2 Tl2 Tr2 Tnz2 Tnov2
            sl2 sr2 snz2 snov2 nzSv2 novSv2 cNz2 cNov2
            hL2 hTl2 hVl2 hR2 hTr2 hVr2 _ _ _ _ _ _ _ _ =>
          unfold convNeutral at hConv; dsimp only at hConv
          split at hConv
          · cases hConv
          · rename_i hCond
            simp only [Bool.or_eq_true, not_or] at hCond
            have hOp := coreDivOp_bne_false hCond.1; subst hOp
            have hEq : ty1 = ty2 := by simpa [bne_iff_ne] using hCond.2
            subst hEq
            obtain ⟨lOk, hLConv, h1⟩ := except_bind_ok hConv
            cases lOk
            · cases h1
            · obtain ⟨rOk, hRConv, h2⟩ := except_bind_ok h1
              cases rOk
              · cases h2
              · obtain ⟨nzOk, _, h3⟩ := except_bind_ok h2
                cases nzOk
                · cases h3
                · obtain ⟨novOk, _, h4⟩ := except_bind_ok h3
                  cases novOk
                  · cases h4
                  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                      Except.ok.injEq, Option.some.injEq] at h4
                    subst h4
                    have hIntTy : EvalTySem prog Δ lvl ρ (.intTy ty1)
                        (SemTy.int ty1) :=
                      .sort (EvalValSem.ofRaw (.intTy ty1))
                        (SortedCode.unpack_pack _)
                    have hLvEq : lv1 = lv2 :=
                      congrArg SemVal.unInt (SemValEquiv.eq_of_same
                      (conv_sound_val hDefValid hEnv hLConv (Or.inr hIntTy)
                        ⟨_, _, hL1, hTl1, hVl1⟩ ⟨_, _, hL2, hTl2, hVl2⟩))
                    have hRvEq : rv1 = rv2 :=
                      congrArg SemVal.unInt (SemValEquiv.eq_of_same
                      (conv_sound_val hDefValid hEnv hRConv (Or.inr hIntTy)
                        ⟨_, _, hR1, hTr1, hVr1⟩ ⟨_, _, hR2, hTr2, hVr2⟩))
                    subst hLvEq; subst hRvEq
                    exact Or.inr ⟨SemTyEquiv.refl _, SemValEquiv.refl _ _,
                      Or.inr hIntTy⟩
        | _ => simp [convNeutral] at hConv
      | @unitRec mEnv1 mBody1 sEnv1 scrut1 Ts1 Tb1 s01 b01 bodyV1 cB1 sM1 M1 sv1
          cM1
          hMEnv1 hM1 hS1 hTs1 hB1 hTb1 hVb1 =>
        cases hN2 with
        | @unitRec mEnv2 mBody2 sEnv2 scrut2 Ts2 Tb2 s02 b02 bodyV2 cB2 sM2 M2
            sv2 cM2
            hMEnv2 hM2 hS2 hTs2 hB2 hTb2 hVb2 =>
          unfold convNeutral at hConv; dsimp only at hConv
          obtain ⟨opt, _, h1⟩ := except_bind_ok hConv
          cases opt with
          | none => cases h1
          | some _ =>
            obtain ⟨mv1, hMv1, h2⟩ := except_bind_ok h1
            obtain ⟨mv2, hMv2, h3⟩ := except_bind_ok h2
            obtain ⟨mOk, hMConv, h4⟩ := except_bind_ok h3
            cases mOk
            · cases h4
            · obtain ⟨bodyTy, hBodyTyApp, h5⟩ := except_bind_ok h4
              obtain ⟨bOk, hBConv, h6⟩ := except_bind_ok h5
              cases bOk
              · cases h6
              · obtain ⟨resTy, hResApp, hOk⟩ := except_bind_ok h6
                cases hOk
                let eU : SemEntry prog := ⟨SemTy.unit, SemVal.mkUnit, .unit,
                  rfl⟩
                have hUnitTy : EvalTySem prog Δ lvl ρ .unitTy SemTy.unit :=
                  .sort (EvalValSem.ofRaw .unitTy) (SortedCode.unpack_pack _)
                have hEnvU := hEnv.push (e := eU) (Or.inr hUnitTy)
                have hFreshU : EvalValSem prog Δ (lvl + 1) (updateAssign ρ lvl
                  eU)
                    (.neu (.var tyEnv.length)) SemTy.unit SemVal.mkUnit .unit :=
                      by
                  rw [hEnv.1]; exact EvalValSem.freshVar eU
                have hMvEv1 :=
                  applyClosure_sound_sem hDefValid hFreshU.toEvalVal.2 hMv1
                  (hMEnv1.extend eU) hFreshU (hM1 SemVal.mkUnit .unit rfl)
                have hMvEv2 :=
                  applyClosure_sound_sem hDefValid hFreshU.toEvalVal.2 hMv2
                  (hMEnv2.extend eU) hFreshU (hM2 SemVal.mkUnit .unit rfl)
                have hMEq : SemTyEquiv (SemTy.ofSorted (M1 SemVal.mkUnit))
                    (SemTy.ofSorted (M2 SemVal.mkUnit)) :=
                  SemTyEquiv.trans (SemTyEquiv.symm (SortedCode.unpack_pack _))
                    (SemTyEquiv.trans
                      (conv_sound_ty hDefValid hEnvU hMConv
                        (evalValSem_to_sort_ty hMvEv1) (evalValSem_to_sort_ty
                          hMvEv2))
                      (SortedCode.unpack_pack _))
                have hUnitVal := EvalValSem.ofRaw (prog := prog) (Δ :=
                  Δ) (lvl := lvl) (ρ := ρ) .unitLit
                have hBodyTyEv :=
                  applyClosure_sound_sem hDefValid hUnitVal.toEvalVal.2
                  hBodyTyApp
                  hMEnv1 hUnitVal (hM1 SemVal.mkUnit .unit rfl)
                have hBodyTySem : EvalTySem prog Δ lvl ρ bodyTy
                    (SemTy.ofSorted (M1 SemVal.mkUnit)) :=
                  .sort hBodyTyEv (SortedCode.unpack_pack _)
                have hMSym := SemTyEquiv.symm hMEq
                let sv2' := hMSym.transport sv2
                have hSv2' : SemValEquiv (SemTy.ofSorted (M2 SemVal.mkUnit))
                    (SemTy.ofSorted (M1 SemVal.mkUnit)) sv2 sv2' :=
                  hMSym.transport_spec sv2
                have hBConvV :=
                  conv_sound_val hDefValid hEnv hBConv (Or.inr hBodyTySem)
                  ⟨_, _, hB1, hTb1, hVb1⟩
                  (EvalValSem.cast ⟨_, _, hB2, hTb2, hVb2⟩ hMSym hSv2')
                have hSvEq : SemValEquiv (SemTy.ofSorted (M1 SemVal.mkUnit))
                    (SemTy.ofSorted (M2 SemVal.mkUnit)) sv1 sv2 :=
                  SemValEquiv.trans (SemTyEquiv.refl _) hMEq hBConvV
                    (SemValEquiv.symm hMSym hSv2')
                have hS1Unit : EvalValSem prog Δ lvl ρ (.neu scrut1) SemTy.unit
                  SemVal.mkUnit .unit := by
                  obtain ⟨s', hs'⟩ := hTs1.bij.surj SemVal.mkUnit
                  have hEqU :=
                    SemTyEquiv.subsingleton_of_unit (SemTyEquiv.symm hTs1) s01
                    s'
                  rw [hEqU] at hS1
                  exact ⟨_, _, .neu hS1, hTs1, hs'⟩
                have hResTyEv :=
                  applyClosure_sound_sem hDefValid hS1Unit.toEvalVal.2 hResApp
                  hMEnv1 hS1Unit (hM1 SemVal.mkUnit .unit rfl)
                exact Or.inr ⟨hMEq, hSvEq,
                  Or.inr (.sort hResTyEv (SortedCode.unpack_pack _))⟩
        | _ => simp [convNeutral] at hConv
      | @boolRecTrue mEnv1 tEnv1 eEnv1 mBody1 tBody1 eBody1 smEnv1 stEnv1 scrut1
          Ts1 s01
          sM1 M1 sv1 cM1 cT1 hMEnv1 hM1 hS1 hTs1 hVs1 hTEnv1 hTBr1 =>
        cases hN2 with
        | @boolRecTrue mEnv2 tEnv2 eEnv2 mBody2 tBody2 eBody2 smEnv2 stEnv2
            scrut2 Ts2 s02
            sM2 M2 sv2 cM2 cT2 hMEnv2 hM2 hS2 hTs2 hVs2 hTEnv2 hTBr2 =>
          unfold convNeutral at hConv; dsimp only at hConv
          obtain ⟨opt, _, h1⟩ := except_bind_ok hConv
          cases opt with
          | none => cases h1
          | some _ =>
            obtain ⟨mv1, hMv1, h2⟩ := except_bind_ok h1
            obtain ⟨mv2, hMv2, h3⟩ := except_bind_ok h2
            obtain ⟨mOk, hMConv, h4⟩ := except_bind_ok h3
            cases mOk
            · cases h4
            · obtain ⟨thenTy, hThenTyApp, h5⟩ := except_bind_ok h4
              obtain ⟨tv1, hTv1, h6⟩ := except_bind_ok h5
              obtain ⟨tv2, hTv2, h7⟩ := except_bind_ok h6
              obtain ⟨tOk, hTConv, h8⟩ := except_bind_ok h7
              cases tOk
              · cases h8
              · obtain ⟨_, _, h9⟩ := except_bind_ok h8
                obtain ⟨_, _, h10⟩ := except_bind_ok h9
                obtain ⟨_, _, h11⟩ := except_bind_ok h10
                obtain ⟨eOk, _, h12⟩ := except_bind_ok h11
                cases eOk
                · cases h12
                · obtain ⟨resTy, hResApp, hOk⟩ := except_bind_ok h12
                  cases hOk
                  let eB : SemEntry prog := ⟨SemTy.bool,
                    SemVal.mkBool true, .bool true, rfl⟩
                  have hBoolTy : EvalTySem prog Δ lvl ρ .boolTy SemTy.bool :=
                    .sort (EvalValSem.ofRaw .boolTy) (SortedCode.unpack_pack _)
                  have hEnvB := hEnv.push (e := eB) (Or.inr hBoolTy)
                  have hFreshB : EvalValSem prog Δ (lvl + 1) (updateAssign ρ lvl
                    eB)
                      (.neu (.var tyEnv.length)) SemTy.bool (SemVal.mkBool true)
                        (.bool true) := by
                    rw [hEnv.1]; exact EvalValSem.freshVar eB
                  have hMvEv1 :=
                    applyClosure_sound_sem hDefValid hFreshB.toEvalVal.2 hMv1
                    (hMEnv1.extend eB) hFreshB (hM1 (SemVal.mkBool true) (.bool
                      true) rfl)
                  have hMvEv2 :=
                    applyClosure_sound_sem hDefValid hFreshB.toEvalVal.2 hMv2
                    (hMEnv2.extend eB) hFreshB (hM2 (SemVal.mkBool true) (.bool
                      true) rfl)
                  have hMEq : SemTyEquiv (SemTy.ofSorted (M1 (SemVal.mkBool
                    true)))
                      (SemTy.ofSorted (M2 (SemVal.mkBool true))) :=
                    SemTyEquiv.trans (SemTyEquiv.symm (SortedCode.unpack_pack
                      _))
                      (SemTyEquiv.trans
                        (conv_sound_ty hDefValid hEnvB hMConv
                          (evalValSem_to_sort_ty hMvEv1) (evalValSem_to_sort_ty
                            hMvEv2))
                        (SortedCode.unpack_pack _))
                  have hTrueVal := EvalValSem.ofRaw (prog := prog) (Δ :=
                    Δ) (lvl := lvl) (ρ := ρ) (.boolLit true)
                  have hThenTyEv :=
                    applyClosure_sound_sem hDefValid hTrueVal.toEvalVal.2
                    hThenTyApp
                    hMEnv1 hTrueVal
                    (hM1 (SemVal.mkBool true) (.bool true) rfl)
                  let eP : SemEntry prog :=
                    ⟨SemTy.prop (SemProp.isTrue true),
                      SemVal.mkIsTrue rfl, .trueIntro, trivial⟩
                  have hIsTrueTy : EvalTySem prog Δ lvl ρ (.isTrue (.neu
                    scrut1))
                      (SemTy.prop (SemProp.isTrue true)) :=
                    .sort (EvalValSem.ofRaw (.isTrue (.neu hS1) hTs1 hVs1))
                      (SortedCode.unpack_pack _)
                  have hEnvP := hEnv.push (e := eP) (Or.inr hIsTrueTy)
                  have hFreshP : EvalValSem prog Δ (lvl + 1) (updateAssign ρ lvl
                    eP)
                      (.neu (.var tyEnv.length))
                      (SemTy.prop (SemProp.isTrue true)) (SemVal.mkIsTrue
                        rfl) .trueIntro := by
                    rw [hEnv.1]; exact EvalValSem.freshVar eP
                  have hTvEv1 :=
                    applyClosure_sound_sem hDefValid hFreshP.toEvalVal.2 hTv1
                    (hTEnv1.extend eP) hFreshP hTBr1
                  have hTvEv2 :=
                    applyClosure_sound_sem hDefValid hFreshP.toEvalVal.2 hTv2
                    (hTEnv2.extend eP) hFreshP hTBr2
                  have hThenTySem : EvalTySem prog Δ (lvl + 1) (updateAssign ρ
                    lvl eP) thenTy
                      (SemTy.ofSorted (M1 (SemVal.mkBool true))) :=
                    EvalTySem.extend (.sort hThenTyEv (SortedCode.unpack_pack
                      _)) eP
                  have hMSym := SemTyEquiv.symm hMEq
                  let sv2' := hMSym.transport sv2
                  have hSv2' : SemValEquiv (SemTy.ofSorted (M2 (SemVal.mkBool
                    true)))
                      (SemTy.ofSorted (M1 (SemVal.mkBool true))) sv2 sv2' :=
                    hMSym.transport_spec sv2
                  have hTConvV :=
                    conv_sound_val hDefValid hEnvP hTConv (Or.inr hThenTySem)
                    hTvEv1 (EvalValSem.cast hTvEv2 hMSym hSv2')
                  have hSvEq : SemValEquiv (SemTy.ofSorted (M1 (SemVal.mkBool
                    true)))
                      (SemTy.ofSorted (M2 (SemVal.mkBool true))) sv1 sv2 :=
                    SemValEquiv.trans (SemTyEquiv.refl _) hMEq hTConvV
                      (SemValEquiv.symm hMSym hSv2')
                  have hS1Ev : EvalValSem prog Δ lvl ρ (.neu scrut1) SemTy.bool
                      (SemVal.mkBool true) (.bool true) := ⟨_, _, .neu hS1,
                        hTs1, hVs1⟩
                  have hResTyEv :=
                    applyClosure_sound_sem hDefValid hS1Ev.toEvalVal.2 hResApp
                    hMEnv1 hS1Ev (hM1 (SemVal.mkBool true) (.bool true) rfl)
                  exact Or.inr ⟨hMEq, hSvEq,
                    Or.inr (.sort hResTyEv (SortedCode.unpack_pack _))⟩
        | @boolRecFalse _ _ _ _ _ _ _ _ scrut2 Ts2 s02 _ _ _ _ _ _ _ hS2 hTs2
            hVs2 _ _ =>
          unfold convNeutral at hConv; dsimp only at hConv
          obtain ⟨opt, hSConv, h1⟩ := except_bind_ok hConv
          cases opt with
          | none => cases h1
          | some _ =>
            rcases convNeutral_sound hDefValid hEnv hSConv hS1 hS2 with
              hP | ⟨hSTEq, hSVEq, _⟩
            · exact False.elim (not_isPropTy_bool (hP.of_equiv hTs1))
            · have hTF : SemValEquiv SemTy.bool SemTy.bool
                  (SemVal.mkBool true) (SemVal.mkBool false) :=
                SemValEquiv.trans (SemTyEquiv.symm hTs1) (SemTyEquiv.trans hSTEq
                  hTs2)
                  (SemValEquiv.symm hTs1 hVs1) (SemValEquiv.trans hSTEq hTs2
                    hSVEq hVs2)
              exact False.elim (not_semValEquiv_bool_true_false hTF)
        | _ => simp [convNeutral] at hConv
      | @boolRecFalse mEnv1 tEnv1 eEnv1 mBody1 tBody1 eBody1 smEnv1 seEnv1
          scrut1 Ts1 s01
          sM1 M1 sv1 cM1 cE1 hMEnv1 hM1 hS1 hTs1 hVs1 hEEnv1 hEBr1 =>
        cases hN2 with
        | @boolRecTrue _ _ _ _ _ _ _ _ scrut2 Ts2 s02 _ _ _ _ _ _ _ hS2 hTs2
            hVs2 _ _ =>
          unfold convNeutral at hConv; dsimp only at hConv
          obtain ⟨opt, hSConv, h1⟩ := except_bind_ok hConv
          cases opt with
          | none => cases h1
          | some _ =>
            rcases convNeutral_sound hDefValid hEnv hSConv hS1 hS2 with
              hP | ⟨hSTEq, hSVEq, _⟩
            · exact False.elim (not_isPropTy_bool (hP.of_equiv hTs1))
            · have hFT : SemValEquiv SemTy.bool SemTy.bool
                  (SemVal.mkBool false) (SemVal.mkBool true) :=
                SemValEquiv.trans (SemTyEquiv.symm hTs1) (SemTyEquiv.trans hSTEq
                  hTs2)
                  (SemValEquiv.symm hTs1 hVs1) (SemValEquiv.trans hSTEq hTs2
                    hSVEq hVs2)
              exact False.elim (not_semValEquiv_bool_true_false
                (SemValEquiv.symm (SemTyEquiv.refl _) hFT))
        | @boolRecFalse mEnv2 tEnv2 eEnv2 mBody2 tBody2 eBody2 smEnv2 seEnv2
            scrut2 Ts2 s02
            sM2 M2 sv2 cM2 cE2 hMEnv2 hM2 hS2 hTs2 hVs2 hEEnv2 hEBr2 =>
          unfold convNeutral at hConv; dsimp only at hConv
          obtain ⟨opt, _, h1⟩ := except_bind_ok hConv
          cases opt with
          | none => cases h1
          | some _ =>
            obtain ⟨mv1, hMv1, h2⟩ := except_bind_ok h1
            obtain ⟨mv2, hMv2, h3⟩ := except_bind_ok h2
            obtain ⟨mOk, hMConv, h4⟩ := except_bind_ok h3
            cases mOk
            · cases h4
            · obtain ⟨_, _, h5⟩ := except_bind_ok h4
              obtain ⟨_, _, h6⟩ := except_bind_ok h5
              obtain ⟨_, _, h7⟩ := except_bind_ok h6
              obtain ⟨tOk, _, h8⟩ := except_bind_ok h7
              cases tOk
              · cases h8
              · obtain ⟨elseTy, hElseTyApp, h9⟩ := except_bind_ok h8
                obtain ⟨ev1, hEv1, h10⟩ := except_bind_ok h9
                obtain ⟨ev2, hEv2, h11⟩ := except_bind_ok h10
                obtain ⟨eOk, hEConv, h12⟩ := except_bind_ok h11
                cases eOk
                · cases h12
                · obtain ⟨resTy, hResApp, hOk⟩ := except_bind_ok h12
                  cases hOk
                  let eB : SemEntry prog := ⟨SemTy.bool,
                    SemVal.mkBool false, .bool false, rfl⟩
                  have hBoolTy : EvalTySem prog Δ lvl ρ .boolTy SemTy.bool :=
                    .sort (EvalValSem.ofRaw .boolTy) (SortedCode.unpack_pack _)
                  have hEnvB := hEnv.push (e := eB) (Or.inr hBoolTy)
                  have hFreshB : EvalValSem prog Δ (lvl + 1) (updateAssign ρ lvl
                    eB)
                      (.neu (.var tyEnv.length)) SemTy.bool (SemVal.mkBool
                        false) (.bool false) := by
                    rw [hEnv.1]; exact EvalValSem.freshVar eB
                  have hMvEv1 :=
                    applyClosure_sound_sem hDefValid hFreshB.toEvalVal.2 hMv1
                    (hMEnv1.extend eB) hFreshB (hM1 (SemVal.mkBool false) (.bool
                      false) rfl)
                  have hMvEv2 :=
                    applyClosure_sound_sem hDefValid hFreshB.toEvalVal.2 hMv2
                    (hMEnv2.extend eB) hFreshB (hM2 (SemVal.mkBool false) (.bool
                      false) rfl)
                  have hMEq : SemTyEquiv (SemTy.ofSorted (M1 (SemVal.mkBool
                    false)))
                      (SemTy.ofSorted (M2 (SemVal.mkBool false))) :=
                    SemTyEquiv.trans (SemTyEquiv.symm (SortedCode.unpack_pack
                      _))
                      (SemTyEquiv.trans
                        (conv_sound_ty hDefValid hEnvB hMConv
                          (evalValSem_to_sort_ty hMvEv1) (evalValSem_to_sort_ty
                            hMvEv2))
                        (SortedCode.unpack_pack _))
                  have hFalseVal := EvalValSem.ofRaw (prog := prog) (Δ :=
                    Δ) (lvl := lvl) (ρ := ρ) (.boolLit false)
                  have hElseTyEv :=
                    applyClosure_sound_sem hDefValid hFalseVal.toEvalVal.2
                    hElseTyApp
                    hMEnv1 hFalseVal
                    (hM1 (SemVal.mkBool false) (.bool false) rfl)
                  let eP : SemEntry prog :=
                    ⟨SemTy.prop (SemProp.isTrue true),
                      SemVal.mkIsTrue rfl, .trueIntro, trivial⟩
                  have hNotS1 := evalValSem_boolNotVal ⟨_, _, .neu hS1, hTs1,
                    hVs1⟩
                  obtain ⟨_, _, hNotRaw, hNotT, hNotV⟩ := hNotS1
                  have hIsTrueNotTy : EvalTySem prog Δ lvl ρ (.isTrue
                    (boolNotVal (.neu scrut1)))
                      (SemTy.prop (SemProp.isTrue true)) :=
                    .sort (EvalValSem.ofRaw (.isTrue hNotRaw hNotT hNotV))
                      (SortedCode.unpack_pack _)
                  have hEnvP := hEnv.push (e := eP) (Or.inr hIsTrueNotTy)
                  have hFreshP : EvalValSem prog Δ (lvl + 1) (updateAssign ρ lvl
                    eP)
                      (.neu (.var tyEnv.length))
                      (SemTy.prop (SemProp.isTrue true)) (SemVal.mkIsTrue
                        rfl) .trueIntro := by
                    rw [hEnv.1]; exact EvalValSem.freshVar eP
                  have hEvEv1 :=
                    applyClosure_sound_sem hDefValid hFreshP.toEvalVal.2 hEv1
                    (hEEnv1.extend eP) hFreshP hEBr1
                  have hEvEv2 :=
                    applyClosure_sound_sem hDefValid hFreshP.toEvalVal.2 hEv2
                    (hEEnv2.extend eP) hFreshP hEBr2
                  have hElseTySem : EvalTySem prog Δ (lvl + 1) (updateAssign ρ
                    lvl eP) elseTy
                      (SemTy.ofSorted (M1 (SemVal.mkBool false))) :=
                    EvalTySem.extend (.sort hElseTyEv (SortedCode.unpack_pack
                      _)) eP
                  have hMSym := SemTyEquiv.symm hMEq
                  let sv2' := hMSym.transport sv2
                  have hSv2' : SemValEquiv (SemTy.ofSorted (M2 (SemVal.mkBool
                    false)))
                      (SemTy.ofSorted (M1 (SemVal.mkBool false))) sv2 sv2' :=
                    hMSym.transport_spec sv2
                  have hEConvV :=
                    conv_sound_val hDefValid hEnvP hEConv (Or.inr hElseTySem)
                    hEvEv1 (EvalValSem.cast hEvEv2 hMSym hSv2')
                  have hSvEq : SemValEquiv (SemTy.ofSorted (M1 (SemVal.mkBool
                    false)))
                      (SemTy.ofSorted (M2 (SemVal.mkBool false))) sv1 sv2 :=
                    SemValEquiv.trans (SemTyEquiv.refl _) hMEq hEConvV
                      (SemValEquiv.symm hMSym hSv2')
                  have hS1Ev : EvalValSem prog Δ lvl ρ (.neu scrut1) SemTy.bool
                      (SemVal.mkBool false) (.bool false) := ⟨_, _, .neu hS1,
                        hTs1, hVs1⟩
                  have hResTyEv :=
                    applyClosure_sound_sem hDefValid hS1Ev.toEvalVal.2 hResApp
                    hMEnv1 hS1Ev (hM1 (SemVal.mkBool false) (.bool false) rfl)
                  exact Or.inr ⟨hMEq, hSvEq,
                    Or.inr (.sort hResTyEv (SortedCode.unpack_pack _))⟩
        | _ => simp [convNeutral] at hConv
      | @fst m1a m2a p1 Tp1 p01 cA1 cB1 sA1 sB1 A1 hA1 B1 pSig1 hP1 hTp1 hVp1 =>
        cases hN2 with
        | @fst m1b m2b p2 Tp2 p02 cA2 cB2 sA2 sB2 A2 hA2 B2 pSig2 hP2 hTp2
            hVp2 =>
          unfold convNeutral at hConv; dsimp only at hConv
          split at hConv
          · cases hConv
          · rename_i hMults
            simp only [Bool.or_eq_true, not_or] at hMults
            have hm1 := mult_bne_false hMults.1
            have hm2 := mult_bne_false hMults.2
            subst hm1; subst hm2
            obtain ⟨opt, hPConv, h1⟩ := except_bind_ok hConv
            cases opt with
            | none => cases h1
            | some pTy =>
              cases pTy with
              | sigma m1' m2' fstTy sndCl =>
                rcases sndCl with ⟨clEnv, sndBody⟩
                cases h1
                rcases convNeutral_sound hDefValid hEnv hPConv hP1 hP2 with
                  hPropP | ⟨hPTEq, hPVEq, hPTySem⟩
                · exact False.elim (not_isPropTy_sigma A1 hA1 B1
                    (hPropP.of_equiv hTp1))
                · rcases hPTySem with hAbs | hPSigSem
                  · cases hAbs
                  · obtain ⟨sAs, sBs, hAs, As, Bs, _, _, _, hFstS, _, _,
                      hSigSEq⟩ :=
                      evalTySem_inv_sigma hPSigSem
                    have hSig12 := SemTyEquiv.trans (SemTyEquiv.symm hTp1)
                      (SemTyEquiv.trans hPTEq hTp2)
                    obtain ⟨_, _, hDom12, _⟩ :=
                      SortedCode.mkSigma_equiv_inv hSig12
                    obtain ⟨_, _, hDomS1, _⟩ :=
                      SortedCode.mkSigma_equiv_inv (SemTyEquiv.trans hSigSEq
                        hTp1)
                    have hP12 := SemValEquiv.trans (SemTyEquiv.symm hTp1)
                      (SemTyEquiv.trans hPTEq hTp2)
                      (SemValEquiv.symm hTp1 hVp1)
                      (SemValEquiv.trans hPTEq hTp2 hPVEq hVp2)
                    obtain ⟨hFstV, _⟩ :=
                      SortedCode.mkSigma_valEq_proj hSig12 hP12
                    have hFstTySem : EvalTySem prog Δ lvl ρ synthTy
                      (SemTy.ofSorted A1) :=
                      .sort hFstS (SemTyEquiv.trans (SortedCode.unpack_pack As)
                        hDomS1)
                    exact Or.inr ⟨hDom12, hFstV, Or.inr hFstTySem⟩
              | _ => cases h1
        | _ => simp [convNeutral] at hConv
      | @snd m1a m2a p1 Tp1 p01 cA1 cB1 sA1 sB1 A1 hA1 B1 pSig1 hP1 hTp1 hVp1 =>
        cases hN2 with
        | @snd m1b m2b p2 Tp2 p02 cA2 cB2 sA2 sB2 A2 hA2 B2 pSig2 hP2 hTp2
            hVp2 =>
          unfold convNeutral at hConv; dsimp only at hConv
          split at hConv
          · cases hConv
          · rename_i hMults
            simp only [Bool.or_eq_true, not_or] at hMults
            have hm1 := mult_bne_false hMults.1
            have hm2 := mult_bne_false hMults.2
            subst hm1; subst hm2
            obtain ⟨opt, hPConv, h1⟩ := except_bind_ok hConv
            cases opt with
            | none => cases h1
            | some pTy =>
              cases pTy with
              | sigma m1' m2' fstTy sndCl =>
                rcases sndCl with ⟨clEnv, sndBody⟩
                dsimp only at h1
                obtain ⟨sndTy, hSndApp, hOk⟩ := except_bind_ok h1
                cases hOk
                rcases convNeutral_sound hDefValid hEnv hPConv hP1 hP2 with
                  hPropP | ⟨hPTEq, hPVEq, hPTySem⟩
                · exact False.elim (not_isPropTy_sigma A1 hA1 B1
                    (hPropP.of_equiv hTp1))
                · rcases hPTySem with hAbs | hPSigSem
                  · cases hAbs
                  · obtain ⟨sAs, sBs, hAs, As, Bs, sEnvS, _, _, _, hES, hSS,
                      hSigSEq⟩ :=
                      evalTySem_inv_sigma hPSigSem
                    have hSig12 := SemTyEquiv.trans (SemTyEquiv.symm hTp1)
                      (SemTyEquiv.trans hPTEq hTp2)
                    have hSigS1 := SemTyEquiv.trans hSigSEq hTp1
                    obtain ⟨_, _, _, hCod12⟩ :=
                      SortedCode.mkSigma_equiv_inv hSig12
                    obtain ⟨hm1Eq, hm2Eq, hDomS1, hCodS1⟩ :=
                      SortedCode.mkSigma_equiv_inv hSigS1
                    subst hm1Eq; subst hm2Eq
                    have hP12 := SemValEquiv.trans (SemTyEquiv.symm hTp1)
                      (SemTyEquiv.trans hPTEq hTp2)
                      (SemValEquiv.symm hTp1 hVp1)
                      (SemValEquiv.trans hPTEq hTp2 hPVEq hVp2)
                    obtain ⟨hFstV, hSndV⟩ :=
                      SortedCode.mkSigma_valEq_proj hSig12 hP12
                    have hDom1S := SemTyEquiv.symm hDomS1
                    let a1s :=
                      hDom1S.transport (SortedCode.mkSigma_toPair pSig1).1
                    have hA1s : SemValEquiv (SemTy.ofSorted A1) (SemTy.ofSorted
                      As)
                        (SortedCode.mkSigma_toPair pSig1).1 a1s :=
                          hDom1S.transport_spec _
                    have hFstEv1 := EvalValSem.cast
                      (EvalValSem.ofRaw (.neu (.fst hP1 hTp1 hVp1))) hDom1S hA1s
                    have hSndTyEv :=
                      applyClosure_sound_sem hDefValid hFstEv1.toEvalVal.2
                      hSndApp hES hFstEv1 (hSS a1s cA1 hFstEv1.toEvalVal.2)
                    have hSndTySem : EvalTySem prog Δ lvl ρ synthTy
                        (SemTy.ofSorted (B1 (SortedCode.mkSigma_toPair
                          pSig1).1)) :=
                      .sort hSndTyEv (SemTyEquiv.trans (SortedCode.unpack_pack
                        (Bs a1s))
                        (hCodS1 a1s _ (SemValEquiv.symm hDom1S hA1s)))
                    exact Or.inr ⟨hCod12 _ _ hFstV, hSndV, Or.inr hSndTySem⟩
              | _ => cases h1
        | _ => simp [convNeutral] at hConv
      | @lower v1 Tv1 v01 cIn1 sA1 sO1 d1 A1 hL1 x1 hV1 hTv1 hVv1 =>
        cases hN2 with
        | @lower v2 Tv2 v02 cIn2 sA2 sO2 d2 A2 hL2 x2 hV2 hTv2 hVv2 =>
          unfold convNeutral at hConv; dsimp only at hConv
          obtain ⟨opt, hVConv, h1⟩ := except_bind_ok hConv
          cases opt with
          | none => cases h1
          | some vTy =>
            cases vTy with
            | liftTy d' innerTy =>
              cases h1
              rcases convNeutral_sound hDefValid hEnv hVConv hV1 hV2 with
                hPropV | ⟨hVTEq, hVVEq, hVTySem⟩
              · exact False.elim (not_isPropTy_lift d1 A1 hL1 (hPropV.of_equiv
                  hTv1))
              · rcases hVTySem with hAbs | hVLiftSem
                · cases hAbs
                · obtain ⟨sAs, sOs, As, hLs, _, hInS, hLiftSEq⟩ :=
                    evalTySem_inv_liftTy hVLiftSem
                  have hLift12 := SemTyEquiv.trans (SemTyEquiv.symm hTv1)
                    (SemTyEquiv.trans hVTEq hTv2)
                  have hIn12 := SortedCode.mkLift_equiv_inv hLift12
                  have hInS1 :=
                    SortedCode.mkLift_equiv_inv (SemTyEquiv.trans hLiftSEq hTv1)
                  have hX12 := SemValEquiv.trans (SemTyEquiv.symm hTv1)
                    (SemTyEquiv.trans hVTEq hTv2)
                    (SemValEquiv.symm hTv1 hVv1)
                    (SemValEquiv.trans hVTEq hTv2 hVVEq hVv2)
                  have hDownV := SortedCode.mkLift_valEq_down hLift12 hX12
                  have hInTySem : EvalTySem prog Δ lvl ρ synthTy (SemTy.ofSorted
                    A1) :=
                    .sort hInS (SemTyEquiv.trans (SortedCode.unpack_pack As)
                      hInS1)
                  exact Or.inr ⟨hIn12, hDownV, Or.inr hInTySem⟩
            | _ => cases h1
        | _ => simp [convNeutral] at hConv
  termination_by (fuel, (2 : Nat))
end


end

end Proof.Core
