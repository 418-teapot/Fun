module

public import Proof.Core.Soundness.SemEval

namespace Proof.Core

open Fun.Common
open Fun.Core

noncomputable section

private theorem except_bind_ok_eq {ε α β : Type _} (x : α)
    (f : α → Except ε β) : (Except.ok x >>= f) = f x := rfl

private theorem eq0_propOf_some_false {prog : CProgram} :
    ∀ {A1 A2 : SemType.{0}} {t1 : TyView0 prog A1} {t2 : TyView0 prog A2}
      {p1 : SemProp},
      t1.propOf = some p1 → t2.propOf = none → ¬ Eq0 t1 t2
  | _, _, .base b1, .base b2, _, h1, h2, h => by
    dsimp only [TyView0.propOf] at h1 h2; dsimp only [Eq0] at h
    rw [h1, h2] at h; exact h
  | _, _, .base b1, .refine b2 _, _, h1, h2, h => by
    dsimp only [TyView0.propOf] at h1 h2; dsimp only [Eq0] at h
    cases h2' : b2.propOf with
    | none => rw [h1, h2'] at h; exact h
    | some _ => simp [h2'] at h2
  | _, _, .refine b1 _, .base b2, _, h1, h2, h => by
    dsimp only [TyView0.propOf] at h1 h2; dsimp only [Eq0] at h
    cases h1' : b1.propOf with
    | none => simp [h1'] at h1
    | some _ => rw [h1', h2] at h; exact h
  | _, _, .refine b1 _, .refine b2 _, _, h1, h2, h => by
    dsimp only [TyView0.propOf] at h1 h2; dsimp only [Eq0] at h
    cases h1' : b1.propOf with
    | none => simp [h1'] at h1
    | some _ =>
      cases h2' : b2.propOf with
      | none => rw [h1', h2'] at h; exact h
      | some _ => simp [h2'] at h2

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
      hC, SemTyEquiv.symm (SortedCode.unpack_pack _)⟩

public theorem evalValSem_inv_sort_tupleTy {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {bo : Bool} {env : List Val}
    {fs : List Term} {s : TySort} {q : SemVal (SemTy.sortTy s)} {c : CVal}
    (h : EvalValSem prog Δ lvl ρ (.tupleTy bo env fs) (SemTy.sortTy s) q c) :
    s = .s0 ∧
    ∃ (f1 f2 : Term) (rest : List Term) (sEnv : List (SemEntry prog))
      (T : TupleSem) (vT : TupleTail0 prog (rest.length + 2) T)
      (P : T.Carrier → SemProp),
      fs = f1 :: f2 :: rest ∧
      EvalValListSem prog Δ lvl ρ env sEnv ∧
      SEvalTupleTail prog Δ sEnv (f1 :: f2 :: rest) vT P ∧
      ((bo = false ∧
        SemValEquiv (SemTy.sortTy .s0) (SemTy.sortTy s)
          (SortedCode.mkTupleFull rest.length vT P).pack q ∧
        SemTyEquiv (SemTy.ofSorted (SortedCode.mkTupleFull rest.length vT P))
          (SemTy.ofSorted (SortedCode.unpack s q))) ∨
        (bo = true ∧
          SemValEquiv (SemTy.sortTy .s0) (SemTy.sortTy s)
          (SortedCode.mkTuple rest.length vT).pack q ∧
        SemTyEquiv (SemTy.ofSorted (SortedCode.mkTuple rest.length vT))
          (SemTy.ofSorted (SortedCode.unpack s q)))) := by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := h
  cases hRaw with
  | ofProp _ _ => exact False.elim (not_isPropTy_sortTy s ⟨_,
      SemTyEquiv.symm hT⟩)
  | @tupleTy f1 f2 rest _ sEnv T vT P hEnv hTail =>
    have hsEq := SemTyEquiv.sortTy_eq hT; subst hsEq
    have hqEq := (SemTy.sortTy_valEq_iff _ _ q).mp hV; subst hqEq
    exact ⟨rfl, f1, f2, rest, sEnv, T, vT, P, rfl, hEnv, hTail, Or.inl ⟨rfl,
      SemValEquiv.refl _ _, SemTyEquiv.symm (SortedCode.unpack_pack _)⟩⟩
  | @tupleTyBase f1 f2 rest _ sEnv T vT P hEnv hTail =>
    have hsEq := SemTyEquiv.sortTy_eq hT; subst hsEq
    have hqEq := (SemTy.sortTy_valEq_iff _ _ q).mp hV; subst hqEq
    exact ⟨rfl, f1, f2, rest, sEnv, T, vT, P, rfl, hEnv, hTail, Or.inr ⟨rfl,
      SemValEquiv.refl _ _, SemTyEquiv.symm (SortedCode.unpack_pack _)⟩⟩

public theorem evalValSem_inv_sort_refineTy {prog : CProgram}
    {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyV : Val} {pEnv : List Val}
    {pBody : Term} {s : TySort} {q : SemVal (SemTy.sortTy s)} {c : CVal}
    (h : EvalValSem prog Δ lvl ρ (.refineTy tyV ⟨pEnv, pBody⟩)
      (SemTy.sortTy s) q c) :
    s = .s0 ∧
    ∃ (A : Space0Ty prog)
      (P : SemVal (SemTy.ofSorted (.s0 A)) → SemProp)
      (sEnv : List (SemEntry prog)) (cTy : CVal)
      (cP : (a : SemVal (SemTy.ofSorted (.s0 A))) → (cA : CVal) →
        (SemTy.ofSorted (.s0 A)).toSemType.valRel cA a → CVal),
      EvalValSem prog Δ lvl ρ tyV (SemTy.sortTy .s0) (SortedCode.s0 A).pack
        cTy ∧
      EvalValListSem prog Δ lvl ρ pEnv sEnv ∧
      (∀ (a : SemVal (SemTy.ofSorted (.s0 A))) (cA : CVal)
          (hRel : (SemTy.ofSorted (.s0 A)).toSemType.valRel cA a),
        SEval prog Δ (⟨SemTy.ofSorted (.s0 A), a, cA, hRel⟩ :: sEnv)
          pBody (SemTy.sortTy .prop) (SortedCode.prop (P a)).pack
          (cP a cA hRel)) ∧
      SemValEquiv (SemTy.sortTy .s0) (SemTy.sortTy s)
        ((SortedCode.s0 A).mkRefine P).pack q ∧
      SemTyEquiv (SemTy.ofSorted ((SortedCode.s0 A).mkRefine P))
        (SemTy.ofSorted (SortedCode.unpack s q)) := by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := h
  cases hRaw with
  | ofProp _ _ => exact False.elim (not_isPropTy_sortTy s ⟨_,
      SemTyEquiv.symm hT⟩)
  | @refineTy _ _ _ sEnv A P _ _ cTy cP hTy hTt hVt hE hP =>
    have hsEq := SemTyEquiv.sortTy_eq hT; subst hsEq
    have hqEq := (SemTy.sortTy_valEq_iff _ _ q).mp hV; subst hqEq
    exact ⟨rfl, A, P, sEnv, cTy, cP, ⟨_, _, hTy, hTt, hVt⟩, hE, hP,
      SemValEquiv.refl _ _, SemTyEquiv.symm (SortedCode.unpack_pack _)⟩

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

public theorem evalValSem_inv_sort_propTrue {prog : CProgram}
    {Δ : DefTable prog} {lvl : Nat} {ρ : Nat → SemEntry prog} {s : TySort}
    {q : SemVal (SemTy.sortTy s)} {c : CVal}
    (h : EvalValSem prog Δ lvl ρ .propTrue (SemTy.sortTy s) q c) :
    s = .prop ∧
    SemTyEquiv (SemTy.prop SemProp.propTrue)
      (SemTy.ofSorted (SortedCode.unpack s q)) := by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := h
  cases hRaw with
  | ofProp _ _ => exact False.elim (not_isPropTy_sortTy s ⟨_,
      SemTyEquiv.symm hT⟩)
  | propTrue =>
    have hsEq := SemTyEquiv.sortTy_eq hT; subst hsEq
    have hqEq := (SemTy.sortTy_valEq_iff _ _ q).mp hV; subst hqEq
    exact ⟨rfl, SemTyEquiv.symm (SortedCode.unpack_pack _)⟩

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
  | @isTrue _ Tc svc b hC hTc hVc =>
    have hsEq := SemTyEquiv.sortTy_eq hT
    subst hsEq
    have hqEq := (SemTy.sortTy_valEq_iff _ _ q).mp hV
    subst hqEq
    exact ⟨rfl, b, ⟨_, _, hC, hTc, hVc⟩,
      SemTyEquiv.symm (SortedCode.unpack_pack _)⟩

public theorem evalTySem_inv_propAnd {prog : CProgram} {Δ : DefTable prog}
    (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {lV : Val} {qCl : Closure}
    {P : SemProp}
    (h : EvalTySem prog Δ lvl ρ (.propAnd lV qCl) (.prop P)) :
    ∃ (lp : SemProp) (q : (SemType.ofProp lp).Carrier → SemProp),
      EvalTySem prog Δ lvl ρ lV (.prop lp) ∧
      EqProp (SemProp.and lp q) P ∧
      (∀ (hLp : lp.holds) {fuel : Nat} {qVal : Val},
        applyClosure fuel prog qCl .trueIntro = .ok qVal →
        EvalTySem prog Δ lvl ρ qVal
          (.prop (q (PLift.up ⟨hLp, .trueIntro, lp.trueRel⟩)))) := by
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
      have hPEq : EqProp (SemProp.and lp q) P :=
        SemTyEquiv.prop_iff_eqProp.mp
          (SemTyEquiv.trans (SemTyEquiv.symm (SortedCode.unpack_pack _)) hEq)
      refine ⟨lp, q, .sort ⟨_, _, hL, hTl, hVl⟩ (SortedCode.unpack_pack _),
        hPEq, fun hLp' {fuel qVal} hApp => ?_⟩
      let a0 : (SemType.ofProp lp).Carrier :=
        PLift.up ⟨hLp', .trueIntro, lp.trueRel⟩
      have hTrue := EvalValSem.ofProp (prog := prog) (Δ := Δ) (lvl := lvl)
        (ρ := ρ) (sv := SemVal.ofPropCarrier a0) (fun _ => .trueIntro)
        lp.trueRel
      obtain ⟨_, hSEv⟩ := hAll a0 .trueIntro lp.trueRel
      have hEv := applyClosure_sound_sem (A := SortedCode.prop lp)
        hDefValid lp.trueRel hApp hEnv hTrue hSEv
      exact .sort hEv (SortedCode.unpack_pack _)
    | @propAndVar1True _ _ lp q _ _ _ eQ _ hL hTl hVl _ _ hQ hAll =>
      have hsEq := SemTyEquiv.sortTy_eq hT; subst hsEq
      have hqEq := (SemTy.sortTy_valEq_iff _ _ _).mp hV0; subst hqEq
      have hPEq : EqProp (SemProp.and lp q) P :=
        SemTyEquiv.prop_iff_eqProp.mp
          (SemTyEquiv.trans (SemTyEquiv.symm (SortedCode.unpack_pack _)) hEq)
      refine ⟨lp, q, .sort ⟨_, _, hL, hTl, hVl⟩ (SortedCode.unpack_pack _),
        hPEq, fun hLp' {fuel qVal} hApp => ?_⟩
      let a0 : (SemType.ofProp lp).Carrier :=
        PLift.up ⟨hLp', .trueIntro, lp.trueRel⟩
      have hTrue := EvalValSem.ofProp (prog := prog) (Δ := Δ) (lvl := lvl)
        (ρ := ρ) (sv := SemVal.ofPropCarrier a0) (fun _ => .trueIntro)
        lp.trueRel
      have hEnvQ : EvalValListSem prog Δ lvl ρ [_] [eQ] :=
        .cons hQ (SemTyEquiv.refl _) (SemValEquiv.refl _ _) eQ.rel .nil
      obtain ⟨_, hSEv⟩ := hAll a0 .trueIntro lp.trueRel
      have hEv := applyClosure_sound_sem (A := SortedCode.prop lp)
        hDefValid lp.trueRel hApp hEnvQ hTrue hSEv
      exact .sort hEv (SortedCode.unpack_pack _)
    | @propAndVar1 _ _ lp q _ _ _ eQ _ hL hTl hVl _ hQ hAll =>
      have hsEq := SemTyEquiv.sortTy_eq hT; subst hsEq
      have hqEq := (SemTy.sortTy_valEq_iff _ _ _).mp hV0; subst hqEq
      have hPEq : EqProp (SemProp.and lp q) P :=
        SemTyEquiv.prop_iff_eqProp.mp
          (SemTyEquiv.trans (SemTyEquiv.symm (SortedCode.unpack_pack _)) hEq)
      refine ⟨lp, q, .sort ⟨_, _, hL, hTl, hVl⟩ (SortedCode.unpack_pack _),
        hPEq, fun hLp' {fuel qVal} hApp => ?_⟩
      let a0 : (SemType.ofProp lp).Carrier :=
        PLift.up ⟨hLp', .trueIntro, lp.trueRel⟩
      have hTrue := EvalValSem.ofProp (prog := prog) (Δ := Δ) (lvl := lvl)
        (ρ := ρ) (sv := SemVal.ofPropCarrier a0) (fun _ => .trueIntro)
        lp.trueRel
      have hEnvQ : EvalValListSem prog Δ lvl ρ [_] [eQ] :=
        .cons hQ (SemTyEquiv.refl _) (SemValEquiv.refl _ _) eQ.rel .nil
      obtain ⟨_, hSEv⟩ := hAll a0 .trueIntro lp.trueRel
      have hEv := applyClosure_sound_sem (A := SortedCode.prop lp)
        hDefValid lp.trueRel hApp hEnvQ hTrue hSEv
      exact .sort hEv (SortedCode.unpack_pack _)
    | @propAnd _ _ _ lp q _ _ _ _ hL hTl hVl _ _ hEnv hAll =>
      have hsEq := SemTyEquiv.sortTy_eq hT; subst hsEq
      have hqEq := (SemTy.sortTy_valEq_iff _ _ _).mp hV0; subst hqEq
      have hPEq : EqProp (SemProp.and lp q) P :=
        SemTyEquiv.prop_iff_eqProp.mp
          (SemTyEquiv.trans (SemTyEquiv.symm (SortedCode.unpack_pack _)) hEq)
      refine ⟨lp, q, .sort ⟨_, _, hL, hTl, hVl⟩ (SortedCode.unpack_pack _),
        hPEq, fun hLp' {fuel qVal} hApp => ?_⟩
      let a0 : (SemType.ofProp lp).Carrier :=
        PLift.up ⟨hLp', .trueIntro, lp.trueRel⟩
      have hTrue := EvalValSem.ofProp (prog := prog) (Δ := Δ) (lvl := lvl)
        (ρ := ρ) (sv := SemVal.ofPropCarrier a0) (fun _ => .trueIntro)
        lp.trueRel
      obtain ⟨_, hSEv⟩ := hAll a0 .trueIntro lp.trueRel
      have hEv := applyClosure_sound_sem (A := SortedCode.prop lp)
        hDefValid lp.trueRel hApp hEnv hTrue hSEv
      exact .sort hEv (SortedCode.unpack_pack _)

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

public theorem evalTySem_inv_tupleTy {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {bo : Bool} {env : List Val}
    {fs : List Term} {T : SemTy prog}
    (h : EvalTySem prog Δ lvl ρ (.tupleTy bo env fs) T) :
    ∃ (f1 f2 : Term) (rest : List Term) (sEnv : List (SemEntry prog))
      (T0 : TupleSem) (vT : TupleTail0 prog (rest.length + 2) T0)
      (P : T0.Carrier → SemProp),
      fs = f1 :: f2 :: rest ∧
      EvalValListSem prog Δ lvl ρ env sEnv ∧
      SEvalTupleTail prog Δ sEnv (f1 :: f2 :: rest) vT P ∧
      ((bo = false ∧
        SemTyEquiv (SemTy.ofSorted (SortedCode.mkTupleFull rest.length vT P))
          T) ∨
        (bo = true ∧
          SemTyEquiv (SemTy.ofSorted (SortedCode.mkTuple rest.length vT))
          T)) := by
  cases h with
  | sort hV hEq =>
    obtain ⟨_, f1, f2, rest, sEnv, T0, vT, P, hFs, hEnv, hTail, hOr⟩ :=
      evalValSem_inv_sort_tupleTy hV
    rcases hOr with ⟨rfl, _, hTEq⟩ | ⟨rfl, _, hTEq⟩
    · exact ⟨f1, f2, rest, sEnv, T0, vT, P, hFs, hEnv, hTail,
        Or.inl ⟨rfl, SemTyEquiv.trans hTEq hEq⟩⟩
    · exact ⟨f1, f2, rest, sEnv, T0, vT, P, hFs, hEnv, hTail,
        Or.inr ⟨rfl, SemTyEquiv.trans hTEq hEq⟩⟩

public theorem evalTySem_inv_refineTy {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyV : Val} {pCl : Closure}
    {T : SemTy prog}
    (h : EvalTySem prog Δ lvl ρ (.refineTy tyV pCl) T) :
    ∃ (A : Space0Ty prog)
      (P : SemVal (SemTy.ofSorted (.s0 A)) → SemProp)
      (sEnv : List (SemEntry prog)) (cTy : CVal)
      (cP : (a : SemVal (SemTy.ofSorted (.s0 A))) → (cA : CVal) →
        (SemTy.ofSorted (.s0 A)).toSemType.valRel cA a → CVal),
      EvalValSem prog Δ lvl ρ tyV (SemTy.sortTy .s0) (SortedCode.s0 A).pack
        cTy ∧
      EvalValListSem prog Δ lvl ρ pCl.env sEnv ∧
      (∀ (a : SemVal (SemTy.ofSorted (.s0 A))) (cA : CVal)
          (hRel : (SemTy.ofSorted (.s0 A)).toSemType.valRel cA a),
        SEval prog Δ (⟨SemTy.ofSorted (.s0 A), a, cA, hRel⟩ :: sEnv)
          pCl.body (SemTy.sortTy .prop) (SortedCode.prop (P a)).pack
          (cP a cA hRel)) ∧
      SemTyEquiv (SemTy.ofSorted ((SortedCode.s0 A).mkRefine P)) T := by
  rcases pCl with ⟨pEnv, pBody⟩
  cases h with
  | sort hV hEq =>
    obtain ⟨_, A, P, sEnv, cTy, cP, hTy, hE, hP, _, hRefEq⟩ :=
      evalValSem_inv_sort_refineTy hV
    exact ⟨A, P, sEnv, cTy, cP, hTy,
      by simpa only [Closure.env_mk] using hE,
      by simpa only [Closure.body_mk] using hP,
      SemTyEquiv.trans hRefEq hEq⟩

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

public theorem evalTySem_stripRefineTyVal_pi {prog : CProgram}
    {Δ : DefTable prog} {lvl : Nat} {ρ : Nat → SemEntry prog} :
    ∀ {v : Val} {T : SemTy prog},
      EvalTySem prog Δ lvl ρ v T →
      ∀ {k m domV cl sA sB} {A0 : SortedCode prog sA}
        {B0 : SemVal (SemTy.ofSorted A0) → SortedCode prog sB},
        stripRefineTyVal v = .pi k m domV cl →
        BaseEquiv prog T (SemTy.ofSorted (SortedCode.mkPi A0 B0)) →
        ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkPi A0 B0)) →
        ∃ T' : SemTy prog,
          EvalTySem prog Δ lvl ρ (.pi k m domV cl) T' ∧
          SemTyEquiv T' (SemTy.ofSorted (SortedCode.mkPi A0 B0))
  | .refineTy tyV _, T, h, k, m, domV, cl, sA, sB, A0, B0, hStr, hBase,
      hNot => by
    obtain ⟨A, P, _, _, _, hTy, _, _, hRefEq⟩ := evalTySem_inv_refineTy h
    have hTgt := IsBaseTarget.mkPi A0 B0 hNot
    have hBaseA : BaseEquiv prog (SemTy.ofSorted (.s0 A))
        (SemTy.ofSorted (SortedCode.mkPi A0 B0)) := by
      have hRefB : BaseEquiv prog
          (SemTy.ofSorted ((SortedCode.s0 A).mkRefine P))
          (SemTy.ofSorted (SortedCode.mkPi A0 B0)) := by
        rcases hBase with hTB | ⟨A', hTA', hBase'⟩
        · exact Or.inl (SemTyEquiv.trans hRefEq hTB)
        · exact Or.inr ⟨A', SemTyEquiv.trans hRefEq hTA', hBase'⟩
      rcases hRefB with hTB | ⟨A', hTA', hBase'⟩
      · cases hRef : (SortedCode.s0 A).mkRefine P with
        | s0 AR =>
          have hBase1 := hTgt.2 AR (by rw [← hRef]; exact hTB)
          have hMk := SortedCode.mkBaseOf_mkRefine (.s0 A) P
          rw [hRef] at hMk
          rw [hMk] at hBase1
          exact Or.inr ⟨A, SemTyEquiv.refl _, hBase1⟩
      · have hNotBase' : ¬ IsPropTy (SemTy.ofSorted (SortedCode.s0
            A').mkBaseOf) :=
          fun hp => hNot (hp.of_equiv hBase')
        have hNotA' : ¬ IsPropTy (SemTy.ofSorted (.s0 A')) :=
          fun hp => hNotBase' ((SortedCode.isProp_mkBaseOf_iff A').mpr hp)
        have hNotRef : ¬ IsPropTy
            (SemTy.ofSorted ((SortedCode.s0 A).mkRefine P)) :=
          fun hp => hNotA' (hp.of_equiv hTA')
        have hEqBase := SortedCode.mkBaseOf_equiv_notProp hNotRef hTA'
        rw [SortedCode.mkBaseOf_mkRefine] at hEqBase
        exact Or.inr ⟨A, SemTyEquiv.refl _, SemTyEquiv.trans hEqBase hBase'⟩
    simp only [stripRefineTyVal] at hStr
    exact evalTySem_stripRefineTyVal_pi
      (.sort hTy (SortedCode.unpack_pack _)) hStr hBaseA hNot
  | .pi k' m' domV' cl', T, h, k, m, domV, cl, sA, sB, A0, B0, hStr, hBase,
      hNot => by
    simp only [stripRefineTyVal, Val.pi.injEq] at hStr
    rcases hStr with ⟨rfl, rfl, rfl, rfl⟩
    have hTgt := IsBaseTarget.mkPi A0 B0 hNot
    rcases hBase with hTB | ⟨A', hTA', hBase'⟩
    · exact ⟨T, h, hTB⟩
    · rcases cl' with ⟨clEnv, codBody⟩
      obtain ⟨_, _, _, A1, B1, _, _, _, _, _, _, hPiEq⟩ := evalTySem_inv_pi h
      have hNotBase' : ¬ IsPropTy (SemTy.ofSorted (SortedCode.s0
          A').mkBaseOf) :=
        fun hp => hNot (hp.of_equiv hBase')
      have hNotA' : ¬ IsPropTy (SemTy.ofSorted (.s0 A')) :=
        fun hp => hNotBase' ((SortedCode.isProp_mkBaseOf_iff A').mpr hp)
      have hNot1 : ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkPi A1 B1)) :=
        fun hp => hNotA' ((hp.of_equiv hPiEq).of_equiv hTA')
      have hTgt1 := IsBaseTarget.mkPi A1 B1 hNot1
      have hEq1 := hTgt1.2 A' (SemTyEquiv.symm (SemTyEquiv.trans hPiEq hTA'))
      exact ⟨T, h, SemTyEquiv.trans (SemTyEquiv.symm hPiEq)
        (SemTyEquiv.trans (SemTyEquiv.symm hEq1) hBase')⟩
  | .space _, _, _, _, _, _, _, _, _, _, _, hStr, _, _
  | .cap, _, _, _, _, _, _, _, _, _, _, hStr, _, _
  | .intTy _, _, _, _, _, _, _, _, _, _, _, hStr, _, _
  | .unitTy, _, _, _, _, _, _, _, _, _, _, hStr, _, _
  | .unitLit, _, _, _, _, _, _, _, _, _, _, hStr, _, _
  | .boolTy, _, _, _, _, _, _, _, _, _, _, hStr, _, _
  | .boolLit _, _, _, _, _, _, _, _, _, _, _, hStr, _, _
  | .neverTy, _, _, _, _, _, _, _, _, _, _, hStr, _, _
  | .capRef _, _, _, _, _, _, _, _, _, _, _, hStr, _, _
  | .lam _, _, _, _, _, _, _, _, _, _, _, hStr, _, _
  | .intLit _, _, _, _, _, _, _, _, _, _, _, hStr, _, _
  | .tupleTy _ _ _, _, _, _, _, _, _, _, _, _, _, hStr, _, _
  | .tupleLit _, _, _, _, _, _, _, _, _, _, _, hStr, _, _
  | .refineMk _ _, _, _, _, _, _, _, _, _, _, _, hStr, _, _
  | .liftTy _ _, _, _, _, _, _, _, _, _, _, _, hStr, _, _
  | .lift _, _, _, _, _, _, _, _, _, _, _, hStr, _, _
  | .prop, _, _, _, _, _, _, _, _, _, _, hStr, _, _
  | .propTrue, _, _, _, _, _, _, _, _, _, _, hStr, _, _
  | .propAnd _ _, _, _, _, _, _, _, _, _, _, _, hStr, _, _
  | .isTrue _, _, _, _, _, _, _, _, _, _, _, hStr, _, _
  | .trueIntro, _, _, _, _, _, _, _, _, _, _, hStr, _, _
  | .neu _, _, _, _, _, _, _, _, _, _, _, hStr, _, _ => by
    simp [stripRefineTyVal] at hStr

public theorem evalTySem_stripRefineTyVal_liftTy {prog : CProgram}
    {Δ : DefTable prog} {lvl : Nat} {ρ : Nat → SemEntry prog} :
    ∀ {v : Val} {T : SemTy prog},
      EvalTySem prog Δ lvl ρ v T →
      ∀ {d d0 inV sA sO} {A0 : SortedCode prog sA}
        {hL0 : TySort.liftSort d0 sA = some sO},
        stripRefineTyVal v = .liftTy d inV →
        BaseEquiv prog T (SemTy.ofSorted (SortedCode.mkLift d0 A0 hL0)) →
        ∃ T' : SemTy prog,
          EvalTySem prog Δ lvl ρ (.liftTy d inV) T' ∧
          SemTyEquiv T' (SemTy.ofSorted (SortedCode.mkLift d0 A0 hL0))
  | .refineTy tyV _, T, h, d, d0, inV, sA, sO, A0, hL0, hStr, hBase => by
    obtain ⟨A, P, _, _, _, hTy, _, _, hRefEq⟩ := evalTySem_inv_refineTy h
    have hTgt := IsBaseTarget.mkLift d0 A0 hL0
    have hBaseA : BaseEquiv prog (SemTy.ofSorted (.s0 A))
        (SemTy.ofSorted (SortedCode.mkLift d0 A0 hL0)) := by
      have hRefB : BaseEquiv prog
          (SemTy.ofSorted ((SortedCode.s0 A).mkRefine P))
          (SemTy.ofSorted (SortedCode.mkLift d0 A0 hL0)) := by
        rcases hBase with hTB | ⟨A', hTA', hBase'⟩
        · exact Or.inl (SemTyEquiv.trans hRefEq hTB)
        · exact Or.inr ⟨A', SemTyEquiv.trans hRefEq hTA', hBase'⟩
      rcases hRefB with hTB | ⟨A', hTA', hBase'⟩
      · cases hRef : (SortedCode.s0 A).mkRefine P with
        | s0 AR =>
          have hBase1 := hTgt.2 AR (by rw [← hRef]; exact hTB)
          have hMk := SortedCode.mkBaseOf_mkRefine (.s0 A) P
          rw [hRef] at hMk
          rw [hMk] at hBase1
          exact Or.inr ⟨A, SemTyEquiv.refl _, hBase1⟩
      · have hNotBase' : ¬ IsPropTy (SemTy.ofSorted (SortedCode.s0
            A').mkBaseOf) :=
          fun hp => hTgt.1 (hp.of_equiv hBase')
        have hNotA' : ¬ IsPropTy (SemTy.ofSorted (.s0 A')) :=
          fun hp => hNotBase' ((SortedCode.isProp_mkBaseOf_iff A').mpr hp)
        have hNotRef : ¬ IsPropTy
            (SemTy.ofSorted ((SortedCode.s0 A).mkRefine P)) :=
          fun hp => hNotA' (hp.of_equiv hTA')
        have hEqBase := SortedCode.mkBaseOf_equiv_notProp hNotRef hTA'
        rw [SortedCode.mkBaseOf_mkRefine] at hEqBase
        exact Or.inr ⟨A, SemTyEquiv.refl _, SemTyEquiv.trans hEqBase hBase'⟩
    simp only [stripRefineTyVal] at hStr
    exact evalTySem_stripRefineTyVal_liftTy
      (.sort hTy (SortedCode.unpack_pack _)) hStr hBaseA
  | .liftTy d' inV', T, h, d, d0, inV, sA, sO, A0, hL0, hStr, hBase => by
    simp only [stripRefineTyVal, Val.liftTy.injEq] at hStr
    rcases hStr with ⟨rfl, rfl⟩
    rcases hBase with hTB | ⟨A', hTA', hBase'⟩
    · exact ⟨T, h, hTB⟩
    · obtain ⟨_, _, A1, hL1, _, _, hLiftEq⟩ := evalTySem_inv_liftTy h
      have hTgt1 := IsBaseTarget.mkLift d' A1 hL1
      have hEq1 := hTgt1.2 A' (SemTyEquiv.symm (SemTyEquiv.trans hLiftEq hTA'))
      exact ⟨T, h, SemTyEquiv.trans (SemTyEquiv.symm hLiftEq)
        (SemTyEquiv.trans (SemTyEquiv.symm hEq1) hBase')⟩
  | .space _, _, _, _, _, _, _, _, _, _, hStr, _
  | .cap, _, _, _, _, _, _, _, _, _, hStr, _
  | .intTy _, _, _, _, _, _, _, _, _, _, hStr, _
  | .unitTy, _, _, _, _, _, _, _, _, _, hStr, _
  | .unitLit, _, _, _, _, _, _, _, _, _, hStr, _
  | .boolTy, _, _, _, _, _, _, _, _, _, hStr, _
  | .boolLit _, _, _, _, _, _, _, _, _, _, hStr, _
  | .neverTy, _, _, _, _, _, _, _, _, _, hStr, _
  | .capRef _, _, _, _, _, _, _, _, _, _, hStr, _
  | .pi _ _ _ _, _, _, _, _, _, _, _, _, _, hStr, _
  | .lam _, _, _, _, _, _, _, _, _, _, hStr, _
  | .intLit _, _, _, _, _, _, _, _, _, _, hStr, _
  | .tupleTy _ _ _, _, _, _, _, _, _, _, _, _, hStr, _
  | .tupleLit _, _, _, _, _, _, _, _, _, _, hStr, _
  | .refineMk _ _, _, _, _, _, _, _, _, _, _, hStr, _
  | .lift _, _, _, _, _, _, _, _, _, _, hStr, _
  | .prop, _, _, _, _, _, _, _, _, _, hStr, _
  | .propTrue, _, _, _, _, _, _, _, _, _, hStr, _
  | .propAnd _ _, _, _, _, _, _, _, _, _, _, hStr, _
  | .isTrue _, _, _, _, _, _, _, _, _, _, hStr, _
  | .trueIntro, _, _, _, _, _, _, _, _, _, hStr, _
  | .neu _, _, _, _, _, _, _, _, _, _, hStr, _ => by
    simp [stripRefineTyVal] at hStr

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
      v = .propTrue ∨ (∃ c0, v = .isTrue c0) ∨
      (∃ l qCl, v = .propAnd l qCl) ∨ (∃ k m d cl, v = .pi k m d cl) ∨
      (∃ bo env fs, v = .tupleTy bo env fs) ∨
      (∃ t cl, v = .refineTy t cl) ∨ (∃ d t, v = .liftTy d t))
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
  | propTrue => exact ⟨.prop, _, hT, hV, EvalValSem.ofRaw .propTrue⟩
  | intTy ty => exact ⟨.s0, _, hT, hV, EvalValSem.ofRaw (.intTy ty)⟩
  | unitTy => exact ⟨.s0, _, hT, hV, EvalValSem.ofRaw .unitTy⟩
  | boolTy => exact ⟨.s0, _, hT, hV, EvalValSem.ofRaw .boolTy⟩
  | neverTy => exact ⟨.s0, _, hT, hV, EvalValSem.ofRaw .neverTy⟩
  | isTrue hC hTc hVc => exact ⟨.prop, _, hT, hV,
      EvalValSem.ofRaw (.isTrue hC hTc hVc)⟩
  | propAndTrueLeft hL hTl hVl hEnv hAll hLp hR hProp =>
    exact ⟨.prop, _, hT, hV, EvalValSem.ofRaw
      (.propAndTrueLeft hL hTl hVl hEnv hAll hLp hR hProp)⟩
  | propAndVar1True heQ hL hTl hVl hNe hProp hQ hAll =>
    exact ⟨.prop, _, hT, hV, EvalValSem.ofRaw
      (.propAndVar1True heQ hL hTl hVl hNe hProp hQ hAll)⟩
  | propAndVar1 hNeQ hL hTl hVl hNe hQ hAll =>
    exact ⟨.prop, _, hT, hV, EvalValSem.ofRaw
      (.propAndVar1 hNeQ hL hTl hVl hNe hQ hAll)⟩
  | propAnd hL hTl hVl hNe hNot hEnv hAll =>
    exact ⟨.prop, _, hT, hV, EvalValSem.ofRaw
      (.propAnd hL hTl hVl hNe hNot hEnv hAll)⟩
  | pi hD hTd hVd hE hC => exact ⟨_, _, hT, hV,
      EvalValSem.ofRaw (.pi hD hTd hVd hE hC)⟩
  | tupleTy hE hTail => exact ⟨.s0, _, hT, hV,
      EvalValSem.ofRaw (.tupleTy hE hTail)⟩
  | tupleTyBase hE hTail => exact ⟨.s0, _, hT, hV,
      EvalValSem.ofRaw (.tupleTyBase hE hTail)⟩
  | refineTy hTy hTt hVt hE hP => exact ⟨.s0, _, hT, hV,
      EvalValSem.ofRaw (.refineTy hTy hTt hVt hE hP)⟩
  | liftTy hTy hTt hVt => exact ⟨_, _, hT, hV,
      EvalValSem.ofRaw (.liftTy hTy hTt hVt)⟩
  | _ =>
    rcases hTyForm with ⟨_, h⟩ | ⟨_, h⟩ | h | h | h | h | h | ⟨_, h⟩ |
      ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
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
      (∃ es, v = .tupleLit es) ∨ (∃ x p, v = .refineMk x p) ∨
      (∃ a, v = .lift a) ∨ v = .trueIntro)
    (h : EvalTySem prog Δ lvl ρ v T) : False := by
  have hBase : ∀ {s : TySort} {c : Layer2Code prog},
      ((layer2 prog).asPi c).isSome ∨ ((layer2 prog).asLift c).isSome →
      ¬ SemTyEquiv (SemTy.code c) (SemTy.sortTy s) := by
    intro s c hTag hEq
    rcases hTag with hPi | hL
    · obtain ⟨pv, hP⟩ := Option.isSome_iff_exists.mp hPi
      cases s with
      | prop | s0 | s1 => exact ((layer2 prog).eq_pi_iff pv hP).mp hEq
      | s2 => exact hEq
    · obtain ⟨lv, hL'⟩ := Option.isSome_iff_exists.mp hL
      cases s with
      | prop | s0 | s1 => exact ((layer2 prog).eq_lift_iff lv hL').mp hEq
      | s2 => exact hEq
  cases h with
  | space2 =>
    rcases hNonTy with h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
      ⟨_, _, h⟩ | ⟨_, h⟩ | h <;>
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
    | @tupleLit _ _ _ A _ _ _ _ _ _ _ _ =>
      exact not_semTyEquiv_s0_sortTy A s hT
    | @refineMk _ _ A _ _ _ _ _ _ _ _ =>
      exact not_semTyEquiv_s0_sortTy A s hT
    | @lift sA sO delta _ _ _ _ A hLift _ _ _ _ =>
      obtain ⟨lv, hL, _⟩ := SortedCode.mkLift_asLift delta A hLift
      exact hBase (Or.inr (by rw [hL]; rfl)) hT
    | _ =>
      rcases hNonTy with h | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
        ⟨_, _, h⟩ | ⟨_, h⟩ | h <;>
        cases h

public theorem eq_subst_evalValSem {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {α : Type _} {F : α → SemTy prog}
    {a1 a2 : α} (hEq : a1 = a2) {v : Val} {sv : SemVal (F a2)} {c : CVal}
    (h : EvalValSem prog Δ lvl ρ v (F a2) sv c) :
    ∃ sv1 : SemVal (F a1), EvalValSem prog Δ lvl ρ v (F a1) sv1 c ∧
      SemValEquiv (F a1) (F a2) sv1 sv := by
  subst hEq; exact ⟨sv, h, SemValEquiv.refl _ _⟩

public theorem nonPropEq0_of_base_pred {prog : CProgram}
    (t1 t2 : Space0Ty prog)
    (hBase : BaseEq0 t1.2.baseView t2.2.baseView)
    (hPred : ∀ x1 x2, BaseValEq0 t1.2.baseView t2.2.baseView x1 x2 →
      EqProp (t1.predFn x1) (t2.predFn x2)) :
    NonPropEq0 t1 t2 := by
  refine ⟨hBase, hPred, ?_⟩
  have hBij := (propsBase0 t1.2.baseView).bij t2.2.baseView hBase
  rcases t1 with ⟨A1, v1⟩
  rcases t2 with ⟨A2, v2⟩
  dsimp only [TyView0.baseView] at hBase hBij hPred
  cases v1 with
  | base b1 =>
    cases v2 with
    | base b2 =>
      dsimp only [TyView0.baseView, TyView0.baseType, TyView0.predFn] at *
      exact baseEq0_to_eq0 hBase
    | refine b2 P2 =>
      dsimp only [TyView0.baseView, TyView0.baseType, TyView0.predFn] at *
      cases h1 : b1.propOf with
      | none =>
        have h2 : b2.propOf = none := by
          cases h2' : b2.propOf with
          | none => rfl
          | some _ =>
            have hIff := hBij.isPropIff
            rw [BaseView0.isProp_iff_propOf b1, BaseView0.isProp_iff_propOf b2,
              h1, h2'] at hIff
            exact absurd (hIff.mpr rfl) (by simp)
        simpa [Eq0, h1, h2] using ⟨hBase, hPred⟩
      | some p1 =>
        have h2s : b2.propOf.isSome = true := by
          have hIff := hBij.isPropIff
          rw [BaseView0.isProp_iff_propOf b1, BaseView0.isProp_iff_propOf b2,
            h1] at hIff
          exact hIff.mp rfl
        cases h2 : b2.propOf with
        | none => simp [h2] at h2s
        | some p2 =>
          have hEqProp : EqProp p1 p2 := by
            have h0 := baseEq0_to_eq0 hBase
            dsimp only [Eq0] at h0; rw [h1, h2] at h0; exact h0
          have hBij1 := BaseView0.propOf_bij b1 h1
          have hBij2 := BaseView0.propOf_bij b2 h2
          have hEqRef : EqProp p1 (SemProp.refineProp _ P2) := by
            refine ⟨?_, fun c => ?_⟩
            · constructor
              · intro hp1
                obtain ⟨x1, _⟩ := hBij1.surj ⟨hp1, .trueIntro, p1.trueRel⟩
                obtain ⟨x2, hx2⟩ := hBij.total x1
                exact ⟨x2, (hPred x1 x2 hx2).1.mp trivial⟩
              · rintro ⟨x2, _⟩
                obtain ⟨x1, _⟩ := hBij.surj x2
                obtain ⟨y1, _⟩ := hBij1.total x1
                exact y1.down.1
            · constructor
              · intro hc
                by_cases hEx : ∃ a : _, (P2 a).holds
                · rcases hEx with ⟨a2, _⟩
                  obtain ⟨x1, hx1⟩ := hBij.surj a2
                  exact Or.inr (Or.inr ⟨a2, (hBij.valRelIff x1 a2 hx1 c).mp
                    (by
                      obtain ⟨y1, hy1⟩ := hBij1.total x1
                      exact (hBij1.valRelIff x1 y1 hy1 c).mpr hc)⟩)
                · exact Or.inl hEx
              · rintro (hNo | rfl | ⟨a2, hA2⟩)
                · by_cases hp1 : p1.holds
                  · obtain ⟨x1, _⟩ := hBij1.surj ⟨hp1, .trueIntro, p1.trueRel⟩
                    obtain ⟨x2, hx2⟩ := hBij.total x1
                    exact False.elim (hNo ⟨x2, (hPred x1 x2 hx2).1.mp trivial⟩)
                  · exact p1.falseRel hp1 c
                · exact p1.trueRel
                · obtain ⟨x1, hx1⟩ := hBij.surj a2
                  obtain ⟨y1, hy1⟩ := hBij1.total x1
                  exact (hBij1.valRelIff x1 y1 hy1 c).mp
                    ((hBij.valRelIff x1 a2 hx1 c).mpr hA2)
          simpa [Eq0, h1, h2] using hEqRef
  | refine b1 P1 =>
    cases v2 with
    | base b2 =>
      dsimp only [TyView0.baseView, TyView0.baseType, TyView0.predFn] at *
      cases h1 : b1.propOf with
      | none =>
        have h2 : b2.propOf = none := by
          cases h2' : b2.propOf with
          | none => rfl
          | some _ =>
            have hIff := hBij.isPropIff
            rw [BaseView0.isProp_iff_propOf b1, BaseView0.isProp_iff_propOf b2,
              h1, h2'] at hIff
            exact absurd (hIff.mpr rfl) (by simp)
        simpa [Eq0, h1, h2] using ⟨hBase, hPred⟩
      | some p1 =>
        have h2s : b2.propOf.isSome = true := by
          have hIff := hBij.isPropIff
          rw [BaseView0.isProp_iff_propOf b1, BaseView0.isProp_iff_propOf b2,
            h1] at hIff
          exact hIff.mp rfl
        cases h2 : b2.propOf with
        | none => simp [h2] at h2s
        | some p2 =>
          have hEqProp : EqProp p1 p2 := by
            have h0 := baseEq0_to_eq0 hBase
            dsimp only [Eq0] at h0; rw [h1, h2] at h0; exact h0
          have hBij1 := BaseView0.propOf_bij b1 h1
          have hBij2 := BaseView0.propOf_bij b2 h2
          have hEqRef : EqProp (SemProp.refineProp _ P1) p2 := by
            refine ⟨?_, fun c => ?_⟩
            · constructor
              · rintro ⟨x1, _⟩
                obtain ⟨x2, _⟩ := hBij.total x1
                obtain ⟨y2, _⟩ := hBij2.total x2
                exact y2.down.1
              · intro hp2
                obtain ⟨x2, _⟩ := hBij2.surj ⟨hp2, .trueIntro, p2.trueRel⟩
                obtain ⟨x1, hx1⟩ := hBij.surj x2
                exact ⟨x1, (hPred x1 x2 hx1).1.mpr trivial⟩
            · constructor
              · rintro (hNo | rfl | ⟨a1, hA1⟩)
                · by_cases hp2 : p2.holds
                  · obtain ⟨x2, _⟩ := hBij2.surj ⟨hp2, .trueIntro, p2.trueRel⟩
                    obtain ⟨x1, hx1⟩ := hBij.surj x2
                    exact False.elim (hNo ⟨x1, (hPred x1 x2 hx1).1.mpr trivial⟩)
                  · exact p2.falseRel hp2 c
                · exact p2.trueRel
                · obtain ⟨x2, hx2⟩ := hBij.total a1
                  obtain ⟨y2, hy2⟩ := hBij2.total x2
                  exact (hBij2.valRelIff x2 y2 hy2 c).mp
                    ((hBij.valRelIff a1 x2 hx2 c).mp hA1)
              · intro hc
                by_cases hEx : ∃ a : _, (P1 a).holds
                · rcases hEx with ⟨a1, _⟩
                  obtain ⟨x2, hx2⟩ := hBij.total a1
                  obtain ⟨y2, hy2⟩ := hBij2.total x2
                  exact Or.inr (Or.inr ⟨a1, (hBij.valRelIff a1 x2 hx2 c).mpr
                    ((hBij2.valRelIff x2 y2 hy2 c).mpr hc)⟩)
                · exact Or.inl hEx
          simpa [Eq0, h1, h2] using hEqRef
    | refine b2 P2 =>
      dsimp only [TyView0.baseView, TyView0.baseType, TyView0.predFn] at *
      cases h1 : b1.propOf with
      | none =>
        have h2 : b2.propOf = none := by
          cases h2' : b2.propOf with
          | none => rfl
          | some _ =>
            have hIff := hBij.isPropIff
            rw [BaseView0.isProp_iff_propOf b1, BaseView0.isProp_iff_propOf b2,
              h1, h2'] at hIff
            exact absurd (hIff.mpr rfl) (by simp)
        simpa [Eq0, h1, h2] using ⟨hBase, hPred⟩
      | some p1 =>
        have h2s : b2.propOf.isSome = true := by
          have hIff := hBij.isPropIff
          rw [BaseView0.isProp_iff_propOf b1, BaseView0.isProp_iff_propOf b2,
            h1] at hIff
          exact hIff.mp rfl
        cases h2 : b2.propOf with
        | none => simp [h2] at h2s
        | some p2 =>
          have hEqProp : EqProp p1 p2 := by
            have h0 := baseEq0_to_eq0 hBase
            dsimp only [Eq0] at h0; rw [h1, h2] at h0; exact h0
          have hBij1 := BaseView0.propOf_bij b1 h1
          have hBij2 := BaseView0.propOf_bij b2 h2
          have hEqRef :
              EqProp (SemProp.refineProp _ P1) (SemProp.refineProp _ P2) := by
            refine ⟨?_, fun c => ?_⟩
            · constructor
              · rintro ⟨x1, hx1⟩
                obtain ⟨x2, hx2⟩ := hBij.total x1
                exact ⟨x2, (hPred x1 x2 hx2).1.mp hx1⟩
              · rintro ⟨x2, hx2⟩
                obtain ⟨x1, hx1⟩ := hBij.surj x2
                exact ⟨x1, (hPred x1 x2 hx1).1.mpr hx2⟩
            · constructor
              · rintro (hNo | rfl | ⟨a1, hA1⟩)
                · refine Or.inl (fun ⟨a2, hA2⟩ => hNo ?_)
                  obtain ⟨a1, ha⟩ := hBij.surj a2
                  exact ⟨a1, (hPred a1 a2 ha).1.mpr hA2⟩
                · exact Or.inr (Or.inl rfl)
                · obtain ⟨a2, ha⟩ := hBij.total a1
                  exact Or.inr (Or.inr ⟨a2, (hBij.valRelIff a1 a2 ha c).mp hA1⟩)
              · rintro (hNo | rfl | ⟨a2, hA2⟩)
                · refine Or.inl (fun ⟨a1, hA1⟩ => hNo ?_)
                  obtain ⟨a2, ha⟩ := hBij.total a1
                  exact ⟨a2, (hPred a1 a2 ha).1.mp hA1⟩
                · exact Or.inr (Or.inl rfl)
                · obtain ⟨a1, ha⟩ := hBij.surj a2
                  exact Or.inr (Or.inr ⟨a1,
                    (hBij.valRelIff a1 a2 ha c).mpr hA2⟩)
          simpa [Eq0, h1, h2] using hEqRef

private def RecTel.MatchCons {prog : CProgram} :
    {n : Nat} → {s : TySort} → RecTel prog (n + 1) s →
    List (Σ T : SemTy prog, SemVal T) → SortedCode prog .s0 → Prop
  | _, _, .pi A rest => fun vs ret =>
    ∃ (a : SemVal (SemTy.ofSorted A))
      (vs' : List (Σ T : SemTy prog, SemVal T)),
      vs = ⟨SemTy.ofSorted A, a⟩ :: vs' ∧ RecTelValMatch prog (rest a) vs' ret

private theorem recTelValMatch_matchCons {prog : CProgram} :
    ∀ {m : Nat} {s : TySort} {t : RecTel prog m s}
      {vs : List (Σ T : SemTy prog, SemVal T)} {ret : SortedCode prog .s0},
      RecTelValMatch prog t vs ret →
      match m, t with
      | 0, _ => True
      | _ + 1, t' => RecTel.MatchCons t' vs ret
  | _, _, _, _, _, .nil _ => trivial
  | _, _, _, _, _, .cons h => ⟨_, _, rfl, h⟩

private theorem recTelValMatch_not_prop {prog : CProgram} :
    ∀ {n : Nat} {s : TySort} {tel : RecTel prog n s}
      {vs : List (Σ T : SemTy prog, SemVal T)} {ret : SortedCode prog .s0},
      RecTelValMatch prog tel vs ret →
      ¬ IsPropTy (SemTy.ofSorted ret) →
      ¬ IsPropTy (SemTy.ofSorted tel.toSortedCode)
  | _, _, _, _, _, .nil _, hNot => hNot
  | _, _, _, _, _, .cons (A := A) (rest := rest) (a := a0) hRest, hNot =>
    not_isPropTy_pi A (fun a => (rest a).toSortedCode) a0
      (recTelValMatch_not_prop hRest hNot)

public theorem neutralType_foldl_app_base {prog : CProgram}
    {tyEnv : List Val} :
    ∀ (args : List Val) {init : Neutral} {fuel : Nat} {outTy : Val},
      neutralType fuel prog tyEnv (args.foldl Neutral.app init) =
        .ok (some outTy) →
      args.length < fuel ∧
        ∃ initTy, neutralType (fuel - args.length) prog tyEnv init =
          .ok (some initTy)
  | [], init, fuel, outTy, h => by
    cases fuel with
    | zero => simp [neutralType] at h
    | succ _ => exact ⟨Nat.zero_lt_succ _, outTy, h⟩
  | a :: as, init, fuel, outTy, h => by
    obtain ⟨hLt, ty1, hApp⟩ := neutralType_foldl_app_base as h
    have hFuel : fuel - as.length = (fuel - (as.length + 1)) + 1 := by omega
    rw [hFuel] at hApp
    unfold neutralType at hApp
    obtain ⟨opt, hInit, h1⟩ := except_bind_ok hApp
    cases opt with
    | none => cases h1
    | some ty0 =>
      cases hSub : fuel - (as.length + 1) with
      | zero => rw [hSub] at hInit; simp [neutralType] at hInit
      | succ _ =>
        exact ⟨by simp only [List.length_cons]; omega, ty0, hSub ▸ hInit⟩

public theorem neutralType_foldl_app_recTel {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val} :
    ∀ {n : Nat} {s : TySort} (tel : RecTel prog n s)
      {args : List Val} {sArgs : List (SemEntry prog)}
      {ret : SortedCode prog .s0},
      RecTelValMatch prog tel (semEnvVals sArgs) ret →
      ∀ {init : Neutral} {fuel : Nat} {initTy outTy : Val},
      args.length = n →
      args.length < fuel →
      EvalValListSem prog Δ lvl ρ args sArgs →
      neutralType (fuel - args.length) prog tyEnv init = .ok (some initTy) →
      EvalTySem prog Δ lvl ρ initTy (SemTy.ofSorted tel.toSortedCode) →
      neutralType fuel prog tyEnv (args.foldl Neutral.app init) =
        .ok (some outTy) →
      ¬ IsPropTy (SemTy.ofSorted ret) →
      EvalTySem prog Δ lvl ρ outTy (SemTy.ofSorted ret)
  | _, _, .nil ret, [], [], _, hM, init, fuel, initTy, outTy,
      _, _, _, hInitNT, hInitTy, hNT, _ => by
    cases hM
    simp only [List.length_nil, Nat.sub_zero, List.foldl_nil] at hInitNT hNT
    rw [hInitNT] at hNT
    cases hNT
    exact hInitTy
  | _, _, .nil _, _ :: _, _, _, _, _, _, _, _, hLen, _, _, _, _, _, _ => by
    simp at hLen
  | _, _, .nil _, _, _ :: _, _, hMatch, _, _, _, _, _, _, _, _, _, _, _ => by
    cases hMatch
  | _, _, .pi A rest, [], _, _, hMatch, _, _, _, _, hLen, _, _, _, _, _, _ => by
    simp at hLen
  | _, _, .pi A rest, _ :: _, [], _, _, _, _, _, _, _, _, hArgs, _, _, _,
      _ => by
    cases hArgs
  | _, _, .pi A rest, arg :: restArgs, eA :: sRest, ret, hMatch,
      init, fuel, initTy, outTy, hLen, hLt, hArgs, hInitNT, hInitTy, hNT,
      hNotRet => by
    obtain ⟨a0, restVs, hEqVs, hMatchRest⟩ :=
      recTelValMatch_matchCons hMatch
    rcases eA with ⟨eTy, eSv, eC, eRel⟩
    simp only [semEnvVals, List.map_cons, List.cons.injEq] at hEqVs
    obtain ⟨hHeadEq, hTailEq⟩ := hEqVs
    have hETy : eTy = SemTy.ofSorted A := congrArg Sigma.fst hHeadEq
    subst hETy
    have hESv : eSv = a0 := eq_of_heq (Sigma.ext_iff.mp hHeadEq).2
    subst hESv
    rw [← hTailEq] at hMatchRest
    cases hArgs with
    | cons hArg hTa0 hVa0 _ hArgsRest =>
      have hNotPi : ¬ IsPropTy (SemTy.ofSorted
          (SortedCode.mkPi A (fun a => (rest a).toSortedCode))) :=
        not_isPropTy_pi A _ eSv (recTelValMatch_not_prop hMatchRest hNotRet)
      obtain ⟨hRestLt, stepTy, hStepNT⟩ :=
        neutralType_foldl_app_base restArgs hNT
      have hStepNT' := hStepNT
      have hFuelEq :
          fuel - restArgs.length = (fuel - (arg :: restArgs).length) + 1 := by
        simp only [List.length_cons]; omega
      rw [hFuelEq] at hStepNT'
      unfold neutralType at hStepNT'; dsimp only at hStepNT'
      rw [hInitNT] at hStepNT'
      simp only [bind, Except.bind] at hStepNT'
      cases hStr : stripRefineTyVal initTy with
      | pi k m domTy codCl =>
        rw [hStr] at hStepNT'
        obtain ⟨cod, hCodApp, hOk⟩ := except_bind_ok hStepNT'
        simp only [Except.ok.injEq, Option.some.injEq] at hOk; subst hOk
        obtain ⟨_, hPiSem, hPiEq⟩ :=
          evalTySem_stripRefineTyVal_pi hInitTy hStr
            (Or.inl (SemTyEquiv.refl _)) hNotPi
        rcases codCl with ⟨clEnv, codBody⟩
        obtain ⟨_, sAs, sBs, As, Bs, sEnvS, _, _, _, hES, hCS, hPiSEq⟩ :=
          evalTySem_inv_pi hPiSem
        have hPiS1 := SemTyEquiv.trans hPiSEq hPiEq
        have hNotPiS :
            ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkPi As Bs)) :=
          fun hp => hNotPi (hp.of_equiv hPiS1)
        obtain ⟨hDomS1, hCodS1⟩ :=
          SortedCode.mkPi_equiv_inv hNotPiS hPiS1
        have hDom1S := SemTyEquiv.symm hDomS1
        let aS := hDom1S.transport eSv
        have hAS : SemValEquiv (SemTy.ofSorted A) (SemTy.ofSorted As) eSv aS :=
          hDom1S.transport_spec eSv
        have hEvAS := EvalValSem.cast ⟨_, _, hArg, hTa0, hVa0⟩ hDom1S hAS
        have hCodEv := applyClosure_sound_sem hDefValid
          hEvAS.toEvalVal.2 hCodApp hES hEvAS
          (hCS aS eC hEvAS.toEvalVal.2)
        have hStepTy : EvalTySem prog Δ lvl ρ cod
            (SemTy.ofSorted (rest eSv).toSortedCode) :=
          .sort hCodEv (SemTyEquiv.trans (SortedCode.unpack_pack (Bs aS))
            (hCodS1 aS eSv (SemValEquiv.symm hDom1S hAS)))
        exact neutralType_foldl_app_recTel hDefValid (rest eSv) hMatchRest
          (by simpa using hLen) hRestLt hArgsRest hStepNT hStepTy hNT hNotRet
      | _ => rw [hStr] at hStepNT'; cases hStepNT'

public theorem neutralType_sound {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ) :
    ∀ {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
      {n : Neutral} {outTy : Val} {Tn : SemTy prog}
      {sn : SemVal Tn} {cn : CVal},
      SEnvValid prog Δ lvl ρ tyEnv →
      neutralType fuel prog tyEnv n = .ok (some outTy) →
      EvalNeuSem prog Δ lvl ρ n Tn sn cn →
      IsPropTy Tn ∨ outTy = .space 0 ∨ EvalTySem prog Δ lvl ρ outTy Tn := by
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
      exact Or.inr (Or.inr (.sort (eval_sound_sem hDefValid hTyEv
        (EvalValListSem.nil (lvl := lvl) (ρ := ρ)) hTySEv) hTyEq))
    | @recApp r _ args sArgs ret _ _ _ _
        hMatch hEq hRec hLen hArgs _ _ _ _ _ _ _ =>
      subst hEq
      by_cases hPropOut : IsPropTy (SemTy.ofSorted ret)
      · exact Or.inl hPropOut
      · obtain ⟨hLtFuel, initTy, hDefNT⟩ :=
          neutralType_foldl_app_base args hNT
        have hSubEq :
            fuel' + 1 - args.length = (fuel' - args.length) + 1 := by
          omega
        have hDefNT' := hDefNT
        rw [hSubEq] at hDefNT'
        unfold neutralType at hDefNT'; dsimp only at hDefNT'
        rw [r.hDef] at hDefNT'; dsimp only at hDefNT'
        obtain ⟨defTy, hEvalDefTy, hOk⟩ := except_bind_ok hDefNT'
        simp only [Except.ok.injEq, Option.some.injEq] at hOk; subst hOk
        obtain ⟨_, cTy, hDefPiSEv⟩ := hDefValid.2 r hRec
        rw [r.hPure] at hEvalDefTy
        have hInitTy : EvalTySem prog Δ lvl ρ defTy
            (SemTy.ofSorted r.tel.toSortedCode) :=
          .sort (eval_sound_sem hDefValid hEvalDefTy
            (EvalValListSem.nil (lvl := lvl) (ρ := ρ)) hDefPiSEv)
            (SortedCode.unpack_pack _)
        exact Or.inr (Or.inr (neutralType_foldl_app_recTel hDefValid r.tel
          hMatch hLen hLtFuel hArgs hDefNT hInitTy hNT hPropOut))
    | @app _ _ A B fn arg _ _ _ _ _ a _ cA _
        hFn hBf hArg hTa hVa _ =>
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
            rcases ih hEnv hFnNT hFn with hPFn | hS0 | hFnTySem
            · exact False.elim (hBf.toBaseEquiv.not_prop hNotPi hPFn)
            · subst hS0; simp [stripRefineTyVal] at hStr
            · obtain ⟨T', hPiSem, hPiEq⟩ :=
                evalTySem_stripRefineTyVal_pi hFnTySem hStr hBf.toBaseEquiv
                  hNotPi
              rcases codCl with ⟨clEnv, codBody⟩
              obtain ⟨_, sAs, sBs, As, Bs, sEnvS, _, _, _, hES, hCS,
                  hPiSEq⟩ :=
                evalTySem_inv_pi hPiSem
              have hPiS1 := SemTyEquiv.trans hPiSEq hPiEq
              have hNotPiS : ¬ IsPropTy
                  (SemTy.ofSorted (SortedCode.mkPi As Bs)) :=
                fun hp => hNotPi (hp.of_equiv hPiS1)
              obtain ⟨hDomS1, hCodS1⟩ :=
                SortedCode.mkPi_equiv_inv hNotPiS hPiS1
              have hDom1S := SemTyEquiv.symm hDomS1
              let aS := hDom1S.transport a
              have hAS : SemValEquiv (SemTy.ofSorted A) (SemTy.ofSorted As)
                  a aS :=
                hDom1S.transport_spec a
              have hEvAS := EvalValSem.cast ⟨_, _, hArg, hTa, hVa⟩ hDom1S hAS
              have hCodEv := applyClosure_sound_sem hDefValid
                hEvAS.toEvalVal.2 hCodApp hES hEvAS
                  (hCS aS cA hEvAS.toEvalVal.2)
              exact Or.inr (Or.inr (.sort hCodEv
                (SemTyEquiv.trans (SortedCode.unpack_pack (Bs aS))
                  (hCodS1 aS a (SemValEquiv.symm hDom1S hAS)))))
          | _ => rw [hStr] at h1; cases h1
    | @appTrueIntro _ _ _ B _ _ _ _ _ _ _ a _ _ _ _ _ _ hProp =>
      exact Or.inl (hProp a)
    | @primBinInt op ty _ _ _ _ _ _ _ _ _ hOp _ _ _ _ =>
      unfold neutralType at hNT
      simp only [Except.ok.injEq, Option.some.injEq] at hNT; subst hNT
      have hTy : coreBinOpValTy ty op = .intTy ty :=
        evalPureCVal_int_valTy hOp rfl
      rw [hTy]
      exact Or.inr (Or.inr (.sort (EvalValSem.ofRaw (.intTy ty))
        (SortedCode.unpack_pack _)))
    | @primBinCmp op ty _ _ _ _ _ _ _ _ _ hOp _ _ _ _ =>
      unfold neutralType at hNT
      simp only [Except.ok.injEq, Option.some.injEq] at hNT; subst hNT
      have hTy : coreBinOpValTy ty op = .boolTy :=
        evalPureCVal_bool_valTy hOp rfl
      rw [hTy]
      exact Or.inr (Or.inr (.sort (EvalValSem.ofRaw .boolTy)
        (SortedCode.unpack_pack _)))
    | divUnchecked _ _ _ _ _ _ _ _ _ _ _ _ =>
      unfold neutralType at hNT
      simp only [Except.ok.injEq, Option.some.injEq] at hNT; subst hNT
      exact Or.inr (Or.inr (.sort (EvalValSem.ofRaw (.intTy _))
        (SortedCode.unpack_pack _)))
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
      exact Or.inr (Or.inr (.sort hMv (SortedCode.unpack_pack _)))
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
      exact Or.inr (Or.inr (.sort hMv (SortedCode.unpack_pack _)))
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
      exact Or.inr (Or.inr (.sort hMv (SortedCode.unpack_pack _)))
    | baseOf _ _ _ _ =>
      unfold neutralType at hNT
      simp only [Except.ok.injEq, Option.some.injEq] at hNT; subst hNT
      exact Or.inr (Or.inl rfl)
    | predOf _ _ _ _ _ _ _ =>
      unfold neutralType at hNT
      simp only [Except.ok.injEq, Option.some.injEq] at hNT; subst hNT
      exact Or.inr (Or.inr (.sort (EvalValSem.ofRaw .prop)
        (SortedCode.unpack_pack _)))
    | tupleProj _ _ _ _ _ _ => simp [neutralType] at hNT
    | unrefine _ _ _ => simp [neutralType] at hNT
    | proofOf _ _ _ =>
      exact Or.inl ⟨_, SemTyEquiv.refl _⟩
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
          rcases ih hEnv hVNT hV with hPV | hS0 | hVTySem
          · exact False.elim (hTv.toBaseEquiv.not_prop hNotL hPV)
          · subst hS0; simp [stripRefineTyVal] at hStr
          · obtain ⟨T', hLiftSem, hLiftEq⟩ :=
              evalTySem_stripRefineTyVal_liftTy hVTySem hStr hTv.toBaseEquiv
            obtain ⟨_, _, As, hLs, _, hInS, hLiftSEq⟩ :=
              evalTySem_inv_liftTy hLiftSem
            have hInS1 := SortedCode.mkLift_equiv_inv
              (SemTyEquiv.trans hLiftSEq hLiftEq)
            exact Or.inr (Or.inr (.sort hInS
              (SemTyEquiv.trans (SortedCode.unpack_pack As) hInS1)))
        | _ => rw [hStr] at h1; cases h1

private theorem tupleTailSlice_step_last {prog : CProgram} :
    ∀ {m : Nat} {TFull : TupleSem} {vTFull : TupleTail0 prog m TFull}
      {xFull : TFull.Carrier} {ix : Nat} {A : SemType.{0}}
      {vA : BaseView0 prog A} {x : A.Carrier},
      TupleTailSlice vTFull xFull ix (.last vA) x →
      ∀ (hIx : ix < m),
        tupleTailProjTy vTFull ix hIx xFull = .s0 ⟨A, .base vA⟩ ∧
        HEq (tupleTailProjVal vTFull ix hIx xFull)
          (⟨⟨⟨x⟩⟩⟩ : SemVal (SemTy.ofSorted (.s0 ⟨A, .base vA⟩)))
  | _, _, _, _, _, _, _, _, .zero _ _, _ => ⟨rfl, HEq.rfl⟩
  | _, _, _, _, _, _, _, _, .succ _ hRest, hIx =>
    tupleTailSlice_step_last hRest (Nat.lt_of_succ_lt_succ hIx)

private theorem tupleTailSlice_step_cons {prog : CProgram} :
    ∀ {m : Nat} {TFull : TupleSem} {vTFull : TupleTail0 prog m TFull}
      {xFull : TFull.Carrier} {ix k : Nat} {A : SemType.{0}}
      {vA : BaseView0 prog A} {R : A.Carrier → TupleSem}
      {vR : ∀ a, TupleTail0 prog (k + 1) (R a)}
      {p : (TupleSem.cons A R).Carrier},
      TupleTailSlice vTFull xFull ix (.cons vA vR) p →
      ∀ (hIx : ix < m),
        tupleTailProjTy vTFull ix hIx xFull = .s0 ⟨A, .base vA⟩ ∧
        HEq (tupleTailProjVal vTFull ix hIx xFull)
          (⟨⟨⟨p.1⟩⟩⟩ : SemVal (SemTy.ofSorted (.s0 ⟨A, .base vA⟩))) ∧
        TupleTailSlice vTFull xFull (ix + 1) (vR p.1) p.2
  | _, _, _, _, _, _, _, _, _, _, p, .zero (.cons _ _) _, _ =>
    ⟨rfl, HEq.rfl, .succ p (.zero _ _)⟩
  | _, _, _, _, _, _, _, _, _, _, _, .succ q hRest, hIx =>
    let ⟨hTy, hVal, hNext⟩ :=
      tupleTailSlice_step_cons hRest (Nat.lt_of_succ_lt_succ hIx)
    ⟨hTy, hVal, .succ q hNext⟩

private theorem tupleTailSlice_lt {prog : CProgram} :
    ∀ {m : Nat} {TFull : TupleSem} {vTFull : TupleTail0 prog m TFull}
      {xFull : TFull.Carrier} {ix k : Nat} {T : TupleSem}
      {vT : TupleTail0 prog k T} {x : T.Carrier},
      TupleTailSlice vTFull xFull ix vT x → ix < m
  | _, _, _, _, _, _, _, _, _, .zero v _ => by
    cases v <;> exact Nat.zero_lt_succ _
  | _, _, _, _, _, _, _, _, _, .succ _ hRest =>
    Nat.succ_lt_succ (tupleTailSlice_lt hRest)

private theorem evalValSem_cast_heq {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val}
    {C1 C2 : SortedCode prog .s0} {sv1 : SemVal (SemTy.ofSorted C1)}
    {sv2 : SemVal (SemTy.ofSorted C2)} {c : CVal}
    (hC : C1 = C2) (hSv : HEq sv1 sv2)
    (h : EvalValSem prog Δ lvl ρ v (SemTy.ofSorted C1) sv1 c) :
    EvalValSem prog Δ lvl ρ v (SemTy.ofSorted C2) sv2 c := by
  subst hC; cases hSv; exact h

private theorem nonPropEq0_of_notProp {prog : CProgram} {t1 t2 : Space0Ty prog}
    (h1 : ¬ IsPropTy (SemTy.ofSorted (.s0 t1)))
    (_h2 : ¬ IsPropTy (SemTy.ofSorted (.s0 t2)))
    (hEq : SemTyEquiv (SemTy.ofSorted (.s0 t1)) (SemTy.ofSorted (.s0 t2))) :
    NonPropEq0 t1 t2 := by
  have hN1 : t1.2.propOf = none := by
    cases h : t1.2.propOf with
    | none => rfl
    | some _ =>
      exact False.elim (h1 ((IsPropTy.code_iff _).mpr (by
        rw [SortedCode.asProp_isSome_s0, h]; rfl)))
  exact nonPropEq0_of_nonProp hN1 (eq0_propOf_none_right hN1 hEq) hEq

public theorem evalTupleFieldType_sound_sem {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ) :
    ∀ {lvl : Nat} {ρ : Nat → SemEntry prog}
      {env : List Val} {sEnv : List (SemEntry prog)}
      {fields : List Term} {ix targetIx n : Nat}
      {TFull : TupleSem} {vTFull : TupleTail0 prog (n + 2) TFull}
      {pVal : SemVal (SemTy.ofSorted (SortedCode.mkTuple n vTFull))}
      {T : TupleSem} {vT : TupleTail0 prog fields.length T}
      {P : T.Carrier → SemProp} {x : T.Carrier}
      {tVal res : Val} {Tp : SemTy prog} {p0 : SemVal Tp} {cv : CVal},
      evalTupleFieldType fuel prog env fields ix targetIx (n + 2) tVal =
        .ok res →
      EvalValListSem prog Δ lvl ρ env sEnv →
      EvalValSem prog Δ lvl ρ tVal Tp p0 cv →
      BaseValEquiv prog Tp
        (SemTy.ofSorted (SortedCode.mkTuple n vTFull)) p0 pVal →
      TupleTailSlice vTFull pVal.down.down.down ix vT x →
      SEvalTupleTail prog Δ sEnv fields vT P →
      ∃ (hIx : targetIx < n + 2) (A : Space0Ty prog) (cF : CVal),
        EvalValSem prog Δ lvl ρ res (SemTy.sortTy .s0)
          (SortedCode.s0 A).pack cF ∧
        SemTyEquiv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)
          (SemTy.ofSorted (tupleTailProjTy vTFull targetIx hIx
            pVal.down.down.down))
  | lvl, ρ, env, sEnv, fields, ix, targetIx, n, TFull, vTFull, pVal, T, vT,
      P, x, tVal, res, Tp, p0, cv, hEval, hEnv, hT, hBp, hSlice, hTail => by
    cases hTail with
    | @last _ f Tf svf cF A hF hTf hVf =>
      unfold evalTupleFieldType at hEval
      obtain ⟨fTy, hFEv, h1⟩ := except_bind_ok hEval
      dsimp only at h1
      split at h1
      · rename_i hEq
        have hIxEq : ix = targetIx := beq_iff_eq.mp hEq
        subst hIxEq
        simp only [Except.ok.injEq] at h1; subst h1
        have hRes := eval_sound_sem hDefValid hFEv hEnv ⟨_, _, hF, hTf, hVf⟩
        have hLt : ix < n + 2 := tupleTailSlice_lt hSlice
        obtain ⟨hProjTy, _⟩ := tupleTailSlice_step_last hSlice hLt
        refine ⟨hLt, A, cF, hRes, ?_⟩
        rw [hProjTy]; exact SemTyEquiv.refl _
      · obtain ⟨_, _, hNext⟩ := except_bind_ok h1
        simp [evalTupleFieldType] at hNext
    | @cons _ f f2 rest Tf svf cF A R vR P' hF hTf hVf hRest =>
      unfold evalTupleFieldType at hEval
      obtain ⟨fTy, hFEv, h1⟩ := except_bind_ok hEval
      dsimp only at h1
      split at h1
      · rename_i hEq
        have hIxEq : ix = targetIx := beq_iff_eq.mp hEq
        subst hIxEq
        simp only [Except.ok.injEq] at h1; subst h1
        have hRes := eval_sound_sem hDefValid hFEv hEnv ⟨_, _, hF, hTf, hVf⟩
        have hLt : ix < n + 2 := tupleTailSlice_lt hSlice
        obtain ⟨hProjTy, _⟩ := tupleTailSlice_step_cons hSlice hLt
        refine ⟨hLt, A, cF, hRes, ?_⟩
        rw [hProjTy]; exact SemTyEquiv.refl _
      · obtain ⟨proj, hProj, hNext⟩ := except_bind_ok h1
        obtain ⟨hIx, cs, cP, _, _, _, hEProj⟩ :=
          tupleProjVal_sound_sem hT hBp hProj
        obtain ⟨hProjTy, hProjVal, hSliceNext⟩ :=
          tupleTailSlice_step_cons hSlice hIx
        have hEProj' : EvalValSem prog Δ lvl ρ proj
            (SemTy.ofSorted (.s0 ⟨_, .base A.2.baseView⟩)) ⟨⟨⟨x.1⟩⟩⟩ cP := by
          exact evalValSem_cast_heq hProjTy hProjVal hEProj
        have hEnv' := EvalValListSem.consSem hEProj' hEProj'.toEvalVal.2 hEnv
        exact evalTupleFieldType_sound_sem hDefValid hNext hEnv' hT hBp
          hSliceNext (hRest x.1 cP hEProj'.toEvalVal.2)

public theorem baseValEq0_of_propOf_some {prog : CProgram} :
    ∀ {A1 A2 : SemType.{0}} (b1 : BaseView0 prog A1) (b2 : BaseView0 prog A2)
      {p1 : SemProp},
      BaseEq0 b1 b2 → b1.propOf = some p1 →
      ∀ (x1 : A1.Carrier) (x2 : A2.Carrier), BaseValEq0 b1 b2 x1 x2
  | _, _, .int _, _, _, _, hP, _, _ => by simp [BaseView0.propOf] at hP
  | _, _, .bool, _, _, _, hP, _, _ => by simp [BaseView0.propOf] at hP
  | _, _, .unit, _, _, _, hP, _, _ => by simp [BaseView0.propOf] at hP
  | _, _, .never, _, _, _, hP, _, _ => by simp [BaseView0.propOf] at hP
  | _, _, .tuple _ _, _, _, _, hP, _, _ => by simp [BaseView0.propOf] at hP
  | _, _, .lift0 _, _, _, _, hP, _, _ => by simp [BaseView0.propOf] at hP
  | _, _, .piP0 p1 vB1, b2, _, hBase, hP, f1, f2 => by
    dsimp only [BaseView0.propOf] at hP
    split at hP
    · rename_i hAll
      cases b2 with
      | piP0 p2 vB2 =>
        intro a1 a2
        have hS1 := hAll a1
        obtain ⟨q1, hq1⟩ := Option.isSome_iff_exists.mp hS1
        have hEq0 := hBase.2 a1 a2
        cases hq2 : (vB2 a2).propOf with
        | none => exact False.elim (eq0_propOf_some_false hq1 hq2 hEq0)
        | some q2 =>
          exact (valEq0P_propOf_iff (.s0 _ (vB1 a1)) q1 hq1 (.s0 _ (vB2 a2))
            hEq0 _ _).mpr trivial
      | pi00 vA2 vB2 =>
        intro a1 a2 hS2
        have hS1 := hAll a1
        obtain ⟨q1, hq1⟩ := Option.isSome_iff_exists.mp hS1
        have hEq0 := hBase.2 a1 a2 hS2
        cases hq2 : (vB2 a2).propOf with
        | none => exact False.elim (eq0_propOf_some_false hq1 hq2 hEq0)
        | some q2 =>
          exact (valEq0P_propOf_iff (.s0 _ (vB1 a1)) q1 hq1 (.s0 _ (vB2 a2))
            hEq0 _ _).mpr trivial
      | _ => cases hBase
    · cases hP
  | _, _, .pi00 vA1 vB1, b2, _, hBase, hP, f1, f2 => by
    dsimp only [BaseView0.propOf] at hP
    split at hP
    · rename_i hAll
      cases b2 with
      | piP0 p2 vB2 =>
        intro a1 a2 hS1'
        have hS1 := hAll a1
        obtain ⟨q1, hq1⟩ := Option.isSome_iff_exists.mp hS1
        have hEq0 := hBase.2 a1 a2 hS1'
        cases hq2 : (vB2 a2).propOf with
        | none => exact False.elim (eq0_propOf_some_false hq1 hq2 hEq0)
        | some q2 =>
          exact (valEq0P_propOf_iff (.s0 _ (vB1 a1)) q1 hq1 (.s0 _ (vB2 a2))
            hEq0 _ _).mpr trivial
      | pi00 vA2 vB2 =>
        intro a1 a2 hVA
        have hS1 := hAll a1
        obtain ⟨q1, hq1⟩ := Option.isSome_iff_exists.mp hS1
        have hEq0 := hBase.2 a1 a2 hVA
        cases hq2 : (vB2 a2).propOf with
        | none => exact False.elim (eq0_propOf_some_false hq1 hq2 hEq0)
        | some q2 =>
          exact (valEq0P_propOf_iff (.s0 _ (vB1 a1)) q1 hq1 (.s0 _ (vB2 a2))
            hEq0 _ _).mpr trivial
      | _ => cases hBase
    · cases hP

public theorem semValEquiv_to_baseValEq0 {prog : CProgram}
    {A1 A2 : SemType.{0}} {b1 : BaseView0 prog A1} {b2 : BaseView0 prog A2}
    (hBase : BaseEq0 b1 b2) {x1 : A1.Carrier} {x2 : A2.Carrier}
    (hv : SemValEquiv (SemTy.ofSorted (.s0 ⟨A1, .base b1⟩))
      (SemTy.ofSorted (.s0 ⟨A2, .base b2⟩)) ⟨⟨⟨x1⟩⟩⟩ ⟨⟨⟨x2⟩⟩⟩) :
    BaseValEq0 b1 b2 x1 x2 := by
  cases h1 : b1.propOf with
  | none =>
    have h2 : b2.propOf = none := by
      cases h2' : b2.propOf with
      | none => rfl
      | some _ =>
        have hIff := ((propsBase0 b1).bij b2 hBase).isPropIff
        rw [BaseView0.isProp_iff_propOf, BaseView0.isProp_iff_propOf,
          h1, h2'] at hIff
        exact absurd (hIff.mpr rfl) (by simp)
    exact (valEq0_nonProp_iff (.base b1) (.base b2) x1 x2 h1 h2).mp hv
  | some p1 => exact baseValEq0_of_propOf_some b1 b2 hBase h1 x1 x2

public theorem conv_unrefineForConv_intTy {fuel : Nat} {prog : CProgram}
    {tyEnv : List Val} {ty : IntType} {v1 v2 : Val} :
    conv (fuel + 1) prog tyEnv (.intTy ty)
      (unrefineForConv v1) (unrefineForConv v2) =
    conv (fuel + 1) prog tyEnv (.intTy ty) v1 v2 := by
  simp [conv, isPropVal, unrefineForConv_idemp]

private theorem seval_boolTy_eq {prog : CProgram} {Δ : DefTable prog}
    {sEnv : List (SemEntry prog)} {sM : TySort} {cM : CVal}
    {M : SortedCode prog sM}
    (h : SEval prog Δ sEnv .boolTy (SemTy.sortTy sM) M.pack cM) :
    SemTyEquiv (SemTy.ofSorted M) SemTy.bool := by
  obtain ⟨_, _, hRaw, hT, hV⟩ := h
  cases hRaw with
  | boolTy =>
    have hs := SemTyEquiv.sortTy_eq hT; subst hs
    have h1 := SortedCode.unpack_pack M
    have h2 := SortedCode.unpack_pack (sortedBool prog)
    have hEq := congrArg (SortedCode.unpack .s0)
      ((SemTy.sortTy_valEq_iff _ _ _).mp hV)
    rw [hEq] at h2
    exact SemTyEquiv.trans (SemTyEquiv.symm h1) h2

private theorem evalValSem_sort_to_neu {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {n : Neutral} {s : TySort}
    {T : SemTy prog} {sv : SemVal T} {c : CVal}
    (hSort : SemTyEquiv (SemTy.sortTy s) T)
    (h : EvalValSem prog Δ lvl ρ (.neu n) T sv c) :
    ∃ (T0 : SemTy prog) (sv0 : SemVal T0),
      EvalNeuSem prog Δ lvl ρ n T0 sv0 c ∧ SemTyEquiv T0 T ∧
      SemValEquiv T0 T sv0 sv := by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := h
  cases hRaw with
  | ofProp _ _ =>
    exact False.elim (not_isPropTy_sortTy s
      ⟨_, SemTyEquiv.trans hSort (SemTyEquiv.symm hT)⟩)
  | unrefineNeu _ _ _ =>
    exact False.elim (not_semTyEquiv_s0_sortTy _ s
      (SemTyEquiv.trans hT (SemTyEquiv.symm hSort)))
  | neu hN => exact ⟨T0, sv0, hN, hT, hV⟩

private theorem evalValSem_to_neu_base {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {n : Neutral} {T : SemTy prog}
    {sv : SemVal T} {c : CVal}
    (hNot : ¬ IsPropTy T)
    (h : EvalValSem prog Δ lvl ρ (.neu n) T sv c) :
    ∃ (T0 : SemTy prog) (sv0 : SemVal T0),
      EvalNeuSem prog Δ lvl ρ n T0 sv0 c ∧ BaseValEquiv prog T0 T sv0 sv := by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := h
  cases hRaw with
  | ofProp _ _ => exact False.elim (hNot ⟨_, SemTyEquiv.symm hT⟩)
  | unrefineNeu hN hTA hVA =>
    exact ⟨_, _, hN, Or.inr ⟨_, _, hTA, hVA, hT, hV⟩⟩
  | neu hN => exact ⟨T0, sv0, hN, BaseValEquiv.ofEquiv hT hV⟩

@[expose] public def ListForall₂ {α β : Type _} (R : α → β → Prop) :
    List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ ListForall₂ R as bs
  | _, _ => False

private theorem list_forall₂_append {α β : Type _} {R : α → β → Prop} :
    ∀ {l1 l1' : List α} {l2 l2' : List β},
      ListForall₂ R l1 l2 → ListForall₂ R l1' l2' →
      ListForall₂ R (l1 ++ l1') (l2 ++ l2')
  | [], _, [], _, _, h2 => h2
  | [], _, _ :: _, _, h1, _ => False.elim h1
  | _ :: _, _, [], _, h1, _ => False.elim h1
  | _ :: _, _, _ :: _, _, ⟨ha, h1⟩, h2 => ⟨ha, list_forall₂_append h1 h2⟩

public theorem clausesOf_sound {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ) :
    ∀ {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val} {P : SemProp}
      {cs : List Val},
      clausesOf fuel prog v = .ok cs →
      EvalTySem prog Δ lvl ρ v (.prop P) →
      (P.holds → ∃ Qs : List SemProp,
        ListForall₂ (fun c Q => EvalTySem prog Δ lvl ρ c (.prop Q) ∧ Q.holds)
          cs Qs ∧
        ∀ cv, P.valRel cv ↔ ∀ Q ∈ Qs, Q.valRel cv) ∧
      (¬ P.holds → ∃ c ∈ cs, ∃ Q : SemProp,
        EvalTySem prog Δ lvl ρ c (.prop Q) ∧ ¬ Q.holds) := by
  induction fuel with
  | zero => intro _ _ _ _ _ h _; simp [clausesOf] at h
  | succ fuel' ih =>
    intro lvl ρ v P cs hCl hTy
    cases v with
    | propTrue =>
      simp only [clausesOf, Except.ok.injEq] at hCl; subst hCl
      cases hTy with | sort hV hEq =>
      obtain ⟨_, hPEq⟩ := evalValSem_inv_sort_propTrue hV
      have hEqP : EqProp SemProp.propTrue P :=
        SemTyEquiv.prop_iff_eqProp.mp (SemTyEquiv.trans hPEq hEq)
      exact ⟨fun _ => ⟨[], trivial, fun cv =>
          ⟨fun _ _ h => (by cases h), fun _ => (hEqP.2 cv).mp trivial⟩⟩,
        fun hNo => False.elim (hNo (hEqP.1.mp trivial))⟩
    | isTrue condV =>
      cases condV with
      | boolLit b =>
        cases b
        · simp only [clausesOf, Except.ok.injEq] at hCl; subst hCl
          obtain ⟨b', hB, hPEq⟩ := evalTySem_inv_isTrue hTy
          have hb : b' = false :=
            congrArg SemVal.unBool (SemValEquiv.eq_of_same
              (evalValSem_inv_boolLit (not_isPropTy_bool) hB).2).symm
          subst hb
          have hEqP : EqProp (SemProp.isTrue false) P :=
            SemTyEquiv.prop_iff_eqProp.mp hPEq
          exact ⟨fun hH => False.elim (by cases (hEqP.1.mpr hH)),
            fun hNo => ⟨_, List.mem_singleton.mpr rfl, P, hTy, hNo⟩⟩
        · simp only [clausesOf, Except.ok.injEq] at hCl; subst hCl
          obtain ⟨b', hB, hPEq⟩ := evalTySem_inv_isTrue hTy
          have hb : b' = true :=
            congrArg SemVal.unBool (SemValEquiv.eq_of_same
              (evalValSem_inv_boolLit (not_isPropTy_bool) hB).2).symm
          subst hb
          have hEqP : EqProp (SemProp.isTrue true) P :=
            SemTyEquiv.prop_iff_eqProp.mp hPEq
          exact ⟨fun _ => ⟨[], trivial, fun cv =>
              ⟨fun _ _ h => (by cases h), fun _ => (hEqP.2 cv).mp trivial⟩⟩,
            fun hNo => False.elim (hNo (hEqP.1.mp rfl))⟩
      | neu n =>
        cases n with
        | boolRec m s thenCl elseCl =>
          cases m with | mk mEnv mBody =>
          cases mBody with
          | boolTy =>
            unfold clausesOf at hCl; dsimp only at hCl
            obtain ⟨elseVal, hElseApp, hMatch⟩ := except_bind_ok hCl
            cases elseVal with
            | boolLit eb =>
              cases eb
              · obtain ⟨ps, hPs, h1⟩ := except_bind_ok hMatch
                obtain ⟨thenVal, hThenApp, h2⟩ := except_bind_ok h1
                obtain ⟨qs, hQs, hOk⟩ := except_bind_ok h2
                simp only [Except.ok.injEq] at hOk; subst hOk
                obtain ⟨b', hB, hPEq⟩ := evalTySem_inv_isTrue hTy
                have hEqP : EqProp (SemProp.isTrue b') P :=
                  SemTyEquiv.prop_iff_eqProp.mp hPEq
                obtain ⟨T0, sv0, hRawN, _⟩ :=
                  evalValSem_to_neu_base not_isPropTy_bool hB
                cases hRawN with
                | @boolRecTrue _ _ _ _ _ _ _ stEnv _ M _ _ _ _ _
                    _ hM hS hTs hTEnv hT =>
                  have hMBool : SemTyEquiv (SemTy.ofSorted (M (SemVal.mkBool
                      true))) SemTy.bool :=
                    seval_boolTy_eq (hM (SemVal.mkBool true) (.bool true) rfl)
                  have hSN : EvalTySem prog Δ lvl ρ (.isTrue (.neu s))
                      (.prop (SemProp.isTrue true)) := by
                    rcases hTs with ⟨hTs', hVs'⟩ | ⟨A, svA, hTA, hVA, hAB, hVB⟩
                    · exact .sort
                        (EvalValSem.ofRaw (.isTrue (.neu hS) hTs' hVs'))
                        (SortedCode.unpack_pack _)
                    · exact .sort (EvalValSem.ofRaw (.isTrue (.unrefineNeu hS
                        hTA hVA) hAB hVB)) (SortedCode.unpack_pack _)
                  have hTrue := EvalValSem.ofProp (prog := prog) (Δ := Δ)
                    (lvl := lvl) (ρ := ρ) (sv := SemVal.mkIsTrue rfl)
                    (fun _ => .trueIntro) trivial
                  have hThenEv := (applyClosure_sound_sem
                    (A := SortedCode.prop (SemProp.isTrue true))
                    hDefValid trivial hThenApp hTEnv hTrue hT).cast hMBool
                    (hMBool.transport_spec _)
                  have hbEq : b' = (hMBool.transport _).unBool :=
                    CVal.bool.inj hThenEv.toEvalVal.2
                  obtain ⟨T_t, sv_t, hRaw_t, hT_t, hV_t⟩ := hThenEv
                  have hV_t' : SemValEquiv T_t SemTy.bool sv_t
                      (SemVal.mkBool b') := by
                    have hEq := congrArg (SemVal.mkBool (prog := prog))
                      hbEq.symm
                    rw [SemVal.mkBool_unBool] at hEq
                    exact hEq ▸ hV_t
                  have hTN' : EvalTySem prog Δ lvl ρ (.isTrue thenVal)
                      (.prop (SemProp.isTrue b')) :=
                    .sort (EvalValSem.ofRaw (.isTrue hRaw_t hT_t hV_t'))
                      (SortedCode.unpack_pack _)
                  constructor
                  · intro hPHold
                    have hb : b' = true := hEqP.1.mpr hPHold
                    subst hb
                    obtain ⟨Qs1, hF1, hR1⟩ := (ih hPs hSN).1 rfl
                    obtain ⟨Qs2, hF2, hR2⟩ := (ih hQs hTN').1 rfl
                    refine ⟨Qs1 ++ Qs2, list_forall₂_append hF1 hF2,
                      fun cv => ?_⟩
                    constructor
                    · intro _ Q hMem
                      rcases List.mem_append.mp hMem with h1' | h2'
                      · exact (hR1 cv).mp trivial Q h1'
                      · exact (hR2 cv).mp trivial Q h2'
                    · intro _; exact (hEqP.2 cv).mp trivial
                  · intro hPNo
                    have hb : ¬ (SemProp.isTrue b').holds :=
                      fun h => hPNo (hEqP.1.mp h)
                    obtain ⟨c, hcMem, Q, hQ, hNQ⟩ := (ih hQs hTN').2 hb
                    exact ⟨c, List.mem_append_right _ hcMem, Q, hQ, hNQ⟩
                | @boolRecFalse _ _ _ _ _ _ _ seEnv _ M _ _ _ _ _
                    _ hM hS hTs hEEnv hE =>
                  have hMBool : SemTyEquiv (SemTy.ofSorted (M (SemVal.mkBool
                      false))) SemTy.bool :=
                    seval_boolTy_eq (hM (SemVal.mkBool false) (.bool false) rfl)
                  have hTrue := EvalValSem.ofProp (prog := prog) (Δ := Δ)
                    (lvl := lvl) (ρ := ρ) (sv := SemVal.mkIsTrue rfl)
                    (fun _ => .trueIntro) trivial
                  have hElseEv := (applyClosure_sound_sem
                    (A := SortedCode.prop (SemProp.isTrue true))
                    hDefValid trivial hElseApp hEEnv hTrue hE).cast hMBool
                    (hMBool.transport_spec _)
                  have hbEq : b' = (hMBool.transport _).unBool :=
                    CVal.bool.inj hElseEv.toEvalVal.2
                  have hb2 : (hMBool.transport _).unBool = false :=
                    congrArg SemVal.unBool (SemValEquiv.eq_of_same
                      (evalValSem_inv_boolLit not_isPropTy_bool hElseEv).2).symm
                  have hb : b' = false := hbEq.trans hb2
                  subst hb
                  have hSN : EvalTySem prog Δ lvl ρ (.isTrue (.neu s))
                      (.prop (SemProp.isTrue false)) := by
                    rcases hTs with ⟨hTs', hVs'⟩ | ⟨A, svA, hTA, hVA, hAB, hVB⟩
                    · exact .sort
                        (EvalValSem.ofRaw (.isTrue (.neu hS) hTs' hVs'))
                        (SortedCode.unpack_pack _)
                    · exact .sort (EvalValSem.ofRaw (.isTrue (.unrefineNeu hS
                        hTA hVA) hAB hVB)) (SortedCode.unpack_pack _)
                  have hIH := (ih hPs hSN).2 (fun h => by cases h)
                  obtain ⟨c, hcMem, Q, hQ, hNQ⟩ := hIH
                  exact ⟨fun hH => False.elim (by cases hEqP.1.mpr hH),
                    fun _ => ⟨c, List.mem_append_left _ hcMem, Q, hQ, hNQ⟩⟩
                | recApp _ hEq _ _ _ _ _ _ _ _ _ _ =>
                  exfalso
                  exact foldl_app_head_ne hEq (fun _ _ h => by cases h)
                    (fun h => by cases h)
              · simp only [Except.ok.injEq] at hMatch; subst hMatch
                exact ⟨fun hH => ⟨[P], ⟨⟨hTy, hH⟩, trivial⟩,
                    fun cv => ⟨fun hc _ h => (by
                      cases h with | head => exact hc | tail _ h => cases h),
                      fun hAll => hAll P (List.mem_singleton.mpr rfl)⟩⟩,
                  fun hNo => ⟨_, List.mem_singleton.mpr rfl, P, hTy, hNo⟩⟩
            | _ =>
              simp only [Except.ok.injEq] at hMatch; subst hMatch
              exact ⟨fun hH => ⟨[P], ⟨⟨hTy, hH⟩, trivial⟩,
                  fun cv => ⟨fun hc _ h => (by
                    cases h with | head => exact hc | tail _ h => cases h),
                    fun hAll => hAll P (List.mem_singleton.mpr rfl)⟩⟩,
                fun hNo => ⟨_, List.mem_singleton.mpr rfl, P, hTy, hNo⟩⟩
          | _ =>
            simp only [clausesOf, Except.ok.injEq] at hCl; subst hCl
            exact ⟨fun hH => ⟨[P], ⟨⟨hTy, hH⟩, trivial⟩,
                fun cv => ⟨fun hc _ h => (by
                  cases h with | head => exact hc | tail _ h => cases h),
                  fun hAll => hAll P (List.mem_singleton.mpr rfl)⟩⟩,
              fun hNo => ⟨_, List.mem_singleton.mpr rfl, P, hTy, hNo⟩⟩
        | _ =>
          simp only [clausesOf, Except.ok.injEq] at hCl; subst hCl
          exact ⟨fun hH => ⟨[P], ⟨⟨hTy, hH⟩, trivial⟩,
              fun cv => ⟨fun hc _ h => (by
                cases h with | head => exact hc | tail _ h => cases h),
                fun hAll => hAll P (List.mem_singleton.mpr rfl)⟩⟩,
            fun hNo => ⟨_, List.mem_singleton.mpr rfl, P, hTy, hNo⟩⟩
      | _ =>
        simp only [clausesOf, Except.ok.injEq] at hCl; subst hCl
        exact ⟨fun hH => ⟨[P], ⟨⟨hTy, hH⟩, trivial⟩,
            fun cv => ⟨fun hc _ h => (by
              cases h with | head => exact hc | tail _ h => cases h),
              fun hAll => hAll P (List.mem_singleton.mpr rfl)⟩⟩,
          fun hNo => ⟨_, List.mem_singleton.mpr rfl, P, hTy, hNo⟩⟩
    | propAnd p qCl =>
      unfold clausesOf at hCl; dsimp only at hCl
      obtain ⟨ps, hPs, h1⟩ := except_bind_ok hCl
      obtain ⟨qVal, hQApp, h2⟩ := except_bind_ok h1
      obtain ⟨qs, hQs, hOk⟩ := except_bind_ok h2
      simp only [Except.ok.injEq] at hOk; subst hOk
      obtain ⟨lp, q, hL, hPEq, hQFn⟩ := evalTySem_inv_propAnd hDefValid hTy
      constructor
      · intro hPHold
        obtain ⟨a0, hQHold⟩ := hPEq.1.mpr hPHold
        have hLp : lp.holds := a0.down.1
        have hR := hQFn hLp hQApp
        obtain ⟨Qs1, hF1, hR1⟩ := (ih hPs hL).1 hLp
        obtain ⟨Qs2, hF2, hR2⟩ := (ih hQs hR).1 (by
          have : a0 = PLift.up ⟨hLp, .trueIntro, lp.trueRel⟩ := rfl
          simpa [this] using hQHold)
        refine ⟨Qs1 ++ Qs2, list_forall₂_append hF1 hF2, fun cv => ?_⟩
        constructor
        · intro hCv Q hMem
          have hAnd := (hPEq.2 cv).mpr hCv
          rcases hAnd with hNo | ⟨hLpRel, hQRel⟩
          · exact False.elim (hNo ⟨a0, hQHold⟩)
          · rcases List.mem_append.mp hMem with h1' | h2'
            · exact (hR1 cv).mp hLpRel Q h1'
            · exact (hR2 cv).mp (hQRel _) Q h2'
        · intro hAll
          refine (hPEq.2 cv).mp (Or.inr ⟨(hR1 cv).mpr (fun Q hMem =>
            hAll Q (List.mem_append_left _ hMem)), fun _ =>
            (hR2 cv).mpr (fun Q hMem =>
              hAll Q (List.mem_append_right _ hMem))⟩)
      · intro hPNo
        by_cases hLp : lp.holds
        · let a0 : (SemType.ofProp lp).Carrier :=
            PLift.up ⟨hLp, .trueIntro, lp.trueRel⟩
          have hQNo : ¬ (q a0).holds :=
            fun hQ => hPNo (hPEq.1.mp ⟨a0, hQ⟩)
          have hR := hQFn hLp hQApp
          obtain ⟨c, hcMem, Q, hQ, hNQ⟩ := (ih hQs hR).2 hQNo
          exact ⟨c, List.mem_append_right _ hcMem, Q, hQ, hNQ⟩
        · obtain ⟨c, hcMem, Q, hQ, hNQ⟩ := (ih hPs hL).2 hLp
          exact ⟨c, List.mem_append_left _ hcMem, Q, hQ, hNQ⟩
    | _ =>
      simp only [clausesOf, Except.ok.injEq] at hCl; subst hCl
      exact ⟨fun hH => ⟨[P], ⟨⟨hTy, hH⟩, trivial⟩,
          fun cv => ⟨fun hc _ h => (by
            cases h with | head => exact hc | tail _ h => cases h),
            fun hAll => hAll P (List.mem_singleton.mpr rfl)⟩⟩,
        fun hNo => ⟨_, List.mem_singleton.mpr rfl, P, hTy, hNo⟩⟩

private theorem evalTySem_baseOfVal_tupleTy {prog : CProgram}
    {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} :
    ∀ {v : Val} {T : SemTy prog} {env : List Val} {fs : List Term}
      {n : Nat} {T0 : TupleSem} {vT : TupleTail0 prog (n + 2) T0},
      EvalTySem prog Δ lvl ρ v T →
      ¬ IsPropTy T →
      BaseEquiv prog T (SemTy.ofSorted (SortedCode.mkTuple n vT)) →
      baseOfVal v = .ok (.tupleTy true env fs) →
      ∃ (f1 f2 : Term) (rest : List Term) (sEnv : List (SemEntry prog))
        (T1 : TupleSem) (vT1 : TupleTail0 prog (rest.length + 2) T1)
        (P1 : T1.Carrier → SemProp),
        fs = f1 :: f2 :: rest ∧
        EvalValListSem prog Δ lvl ρ env sEnv ∧
        SEvalTupleTail prog Δ sEnv (f1 :: f2 :: rest) vT1 P1 ∧
        SemTyEquiv (SemTy.ofSorted (SortedCode.mkTuple rest.length vT1))
          (SemTy.ofSorted (SortedCode.mkTuple n vT))
  | .refineTy tyV _, T, env, fs, n, T0, vT, h, hNot, hBase, hB => by
    obtain ⟨A, P, _, _, _, hTy, _, _, hRefEq⟩ := evalTySem_inv_refineTy h
    have hTgt := IsBaseTarget.baseView (SortedCode.not_isPropTy_tuple n vT)
    have hNotRef : ¬ IsPropTy (SemTy.ofSorted ((SortedCode.s0 A).mkRefine P)) :=
      fun hp => hNot (hp.of_equiv hRefEq)
    cases hRef : (SortedCode.s0 A).mkRefine P with
    | s0 AR =>
      have hMk := SortedCode.mkBaseOf_mkRefine (.s0 A) P
      rw [hRef] at hMk
      have hNotAR : ¬ IsPropTy (SemTy.ofSorted (.s0 AR)) := by
        rw [← hRef]; exact hNotRef
      have hNotA : ¬ IsPropTy (SemTy.ofSorted (.s0 A)) := by
        intro hp
        have hB : IsPropTy (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) :=
          (SortedCode.isProp_mkBaseOf_iff A).mpr hp
        rw [← hMk] at hB
        exact hNotAR ((SortedCode.isProp_mkBaseOf_iff AR).mp hB)
      have hBaseA : BaseEquiv prog (SemTy.ofSorted (.s0 A))
          (SemTy.ofSorted (SortedCode.mkTuple n vT)) := by
        rcases hBase with hTB | ⟨A', hTA', hB'⟩
        · have hEq : SemTyEquiv (SemTy.ofSorted (.s0 AR))
              (SemTy.ofSorted (SortedCode.mkTuple n vT)) := by
            rw [← hRef]; exact SemTyEquiv.trans hRefEq hTB
          have hMkBase := SortedCode.mkBaseOf_equiv_notProp hNotAR hEq
          rw [hMk] at hMkBase
          exact Or.inr ⟨A, SemTyEquiv.refl _, hMkBase⟩
        · have hEqRef : SemTyEquiv (SemTy.ofSorted (.s0 AR))
              (SemTy.ofSorted (.s0 A')) := by
            rw [← hRef]; exact SemTyEquiv.trans hRefEq hTA'
          have hMkBase := SortedCode.mkBaseOf_equiv_notProp hNotAR hEqRef
          rw [hMk] at hMkBase
          exact Or.inr ⟨A, SemTyEquiv.refl _, SemTyEquiv.trans hMkBase hB'⟩
      simp only [baseOfVal] at hB
      exact evalTySem_baseOfVal_tupleTy (.sort hTy (SortedCode.unpack_pack _))
        hNotA hBaseA hB
  | .tupleTy bo env' fs', T, env, fs, n, T0, vT, h, hNot, hBase, hB => by
    simp only [baseOfVal, Except.ok.injEq, Val.tupleTy.injEq] at hB
    rcases hB with ⟨_, rfl, rfl⟩
    obtain ⟨f1, f2, rest, sEnv, T1, vT1, P1, hFs, hEnvL, hTail, hOr⟩ :=
      evalTySem_inv_tupleTy h
    have hTgt := IsBaseTarget.baseView (SortedCode.not_isPropTy_tuple n vT)
    have hEq1 : SemTyEquiv (SemTy.ofSorted (SortedCode.mkTuple rest.length vT1))
        (SemTy.ofSorted (SortedCode.mkTuple n vT)) := by
      rcases hOr with ⟨rfl, hTEq⟩ | ⟨rfl, hTEq⟩
      · rcases hBase with hTB | ⟨A', hTA', hB'⟩
        · have hFull := SemTyEquiv.trans hTEq hTB
          exact SortedCode.mkBaseOf_equiv_notProp
            (SortedCode.not_isPropTy_tupleFull rest.length vT1 P1) hFull
        · have hEqA := SemTyEquiv.trans hTEq hTA'
          have hMk := SortedCode.mkBaseOf_equiv_notProp
            (SortedCode.not_isPropTy_tupleFull rest.length vT1 P1) hEqA
          exact SemTyEquiv.trans hMk hB'
      · rcases hBase with hTB | ⟨A', hTA', hB'⟩
        · exact SemTyEquiv.trans hTEq hTB
        · have hEqA := SemTyEquiv.trans hTEq hTA'
          exact SemTyEquiv.trans
            (SortedCode.mkBaseOf_equiv_notProp
              (SortedCode.not_isPropTy_tuple rest.length vT1) hEqA) hB'
    exact ⟨f1, f2, rest, sEnv, T1, vT1, P1, hFs, hEnvL, hTail, hEq1⟩
  | .space _, _, _, _, _, _, _, _, _, _, hB
  | .cap, _, _, _, _, _, _, _, _, _, hB
  | .intTy _, _, _, _, _, _, _, _, _, _, hB
  | .unitTy, _, _, _, _, _, _, _, _, _, hB
  | .unitLit, _, _, _, _, _, _, _, _, _, hB
  | .boolTy, _, _, _, _, _, _, _, _, _, hB
  | .boolLit _, _, _, _, _, _, _, _, _, _, hB
  | .neverTy, _, _, _, _, _, _, _, _, _, hB
  | .capRef _, _, _, _, _, _, _, _, _, _, hB
  | .pi _ _ _ _, _, _, _, _, _, _, _, _, _, hB
  | .lam _, _, _, _, _, _, _, _, _, _, hB
  | .intLit _, _, _, _, _, _, _, _, _, _, hB
  | .tupleLit _, _, _, _, _, _, _, _, _, _, hB
  | .refineMk _ _, _, _, _, _, _, _, _, _, _, hB
  | .liftTy _ _, _, _, _, _, _, _, _, _, _, hB
  | .lift _, _, _, _, _, _, _, _, _, _, hB
  | .prop, _, _, _, _, _, _, _, _, _, hB
  | .propTrue, _, _, _, _, _, _, _, _, _, hB
  | .propAnd _ _, _, _, _, _, _, _, _, _, _, hB
  | .isTrue _, _, _, _, _, _, _, _, _, _, hB
  | .trueIntro, _, _, _, _, _, _, _, _, _, hB => by
    cases hB
  | .neu n, _, _, _, _, _, _, _, _, _, hB => by
    cases n <;> simp [baseOfVal] at hB

private theorem evalValSem_tupleLit_inv {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} :
    ∀ {v : Val} {T : SemTy prog} {sv : SemVal T} {c : CVal} {es : List Val},
      ¬ IsPropTy T →
      EvalValSem prog Δ lvl ρ v T sv c →
      unrefineForConv v = .tupleLit es →
      ∃ (A : Space0Ty prog) (n : Nat) (T0 : TupleSem)
        (vT : TupleTail0 prog (n + 2) T0) (x : T0.Carrier) (cs : List CVal)
        (yBase : SemVal (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf))
        (hp : ((SortedCode.s0 A).predOf yBase).holds),
        SemTyEquiv (SemTy.ofSorted (.s0 A)) T ∧
        SemValEquiv (SemTy.ofSorted (.s0 A)) T
          (SortedCode.mkRefineMk (.s0 A) yBase hp) sv ∧
        SemTyEquiv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)
          (SemTy.ofSorted (SortedCode.mkTuple n vT)) ∧
        SemValEquiv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)
          (SemTy.ofSorted (SortedCode.mkTuple n vT)) yBase ⟨⟨⟨x⟩⟩⟩ ∧
        EvalValTupleElems prog Δ lvl ρ vT es x cs
  | .tupleLit rawEs, T, sv, c, es, hNot, hV, hU => by
    simp only [unrefineForConv, Val.tupleLit.injEq] at hU
    subst hU
    obtain ⟨T0, sv0, hRaw, hT0, hV0⟩ := hV
    cases hRaw with
    | ofProp _ _ => exact False.elim (hNot ⟨_, SemTyEquiv.symm hT0⟩)
    | @tupleLit e1 e2 eRest A _ vT x cs yBase hTyEq hValEq hElems hPred =>
      exact ⟨A, eRest.length, _, vT, x, cs, yBase, hPred, hT0, hV0, hTyEq,
        hValEq, evalValTupleElems_unrefineForConv hElems⟩
  | .refineMk v' pf, T, sv, c, es, hNot, hV, hU => by
    simp only [unrefineForConv] at hU
    obtain ⟨T0, sv0, hRaw, hT0, hV0⟩ := hV
    cases hRaw with
    | ofProp _ _ => exact False.elim (hNot ⟨_, SemTyEquiv.symm hT0⟩)
    | @refineMk _ _ A _ _ y cV hRv hTv hVv hPred =>
      have hNotA : ¬ IsPropTy (SemTy.ofSorted (.s0 A)) :=
        fun hp => hNot (hp.of_equiv hT0)
      have hNotBase : ¬ IsPropTy (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) :=
        fun hp => hNotA ((SortedCode.isProp_mkBaseOf_iff A).mp hp)
      obtain ⟨A', n, T0', vT, x, cs, yBase', hp', hA'Base, hSv', hBase'Tup,
          hValTup, hElems⟩ :=
        evalValSem_tupleLit_inv hNotBase ⟨_, _, hRv, hTv, hVv⟩ hU
      have hA'Triv := SortedCode.baseView_predTrivial_of_equiv hNotBase
        (SemTyEquiv.symm hA'Base)
      have hBaseEq :
          SemTyEquiv (SemTy.ofSorted (SortedCode.s0 A').mkBaseOf)
            (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) :=
        SemTyEquiv.trans (SemTyEquiv.symm hA'Triv) hA'Base
      have hNotA' : ¬ IsPropTy (SemTy.ofSorted (.s0 A')) :=
        fun hp => hNotBase (hp.of_equiv hA'Base)
      have hUn := SortedCode.unrefine_valEq hNotA'
        (SortedCode.mkRefineMk (.s0 A') yBase' hp')
      rw [SortedCode.unrefine_mkRefineMk] at hUn
      have hYEq : SemValEquiv (SemTy.ofSorted (SortedCode.s0 A').mkBaseOf)
          (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) yBase' y :=
        SemValEquiv.trans (SemTyEquiv.symm hA'Triv) hA'Base
          (SemValEquiv.symm hA'Triv hUn) hSv'
      exact ⟨A, n, T0', vT, x, cs, y, hPred, hT0, hV0,
        SemTyEquiv.trans (SemTyEquiv.symm hBaseEq) hBase'Tup,
        SemValEquiv.trans (SemTyEquiv.symm hBaseEq) hBase'Tup
          (SemValEquiv.symm hBaseEq hYEq) hValTup, hElems⟩
  | .space _, _, _, _, _, _, _, hU
  | .cap, _, _, _, _, _, _, hU
  | .intTy _, _, _, _, _, _, _, hU
  | .unitTy, _, _, _, _, _, _, hU
  | .unitLit, _, _, _, _, _, _, hU
  | .boolTy, _, _, _, _, _, _, hU
  | .boolLit _, _, _, _, _, _, _, hU
  | .neverTy, _, _, _, _, _, _, hU
  | .capRef _, _, _, _, _, _, _, hU
  | .pi _ _ _ _, _, _, _, _, _, _, hU
  | .lam _, _, _, _, _, _, _, hU
  | .intLit _, _, _, _, _, _, _, hU
  | .tupleTy _ _ _, _, _, _, _, _, _, hU
  | .refineTy _ _, _, _, _, _, _, _, hU
  | .liftTy _ _, _, _, _, _, _, _, hU
  | .lift _, _, _, _, _, _, _, hU
  | .prop, _, _, _, _, _, _, hU
  | .propTrue, _, _, _, _, _, _, hU
  | .propAnd _ _, _, _, _, _, _, _, hU
  | .isTrue _, _, _, _, _, _, _, hU
  | .trueIntro, _, _, _, _, _, _, hU
  | .neu _, _, _, _, _, _, _, hU => by
    simp [unrefineForConv] at hU

@[expose] public def BaseTypeSemEq {prog : CProgram} (sr1 : TySort)
    (q1 : SemVal (SemTy.sortTy (prog := prog) sr1)) (sr2 : TySort)
    (q2 : SemVal (SemTy.sortTy (prog := prog) sr2)) : Prop :=
  SemTyEquiv (SemTy.ofSorted (SortedCode.unpack sr1 q1))
    (SemTy.ofSorted (SortedCode.unpack sr2 q2)) ∧
  match sr1, q1, sr2, q2 with
  | .s0, q1, .s0, q2 =>
    match SortedCode.unpack .s0 q1, SortedCode.unpack .s0 q2 with
    | .s0 B1, .s0 B2 => BaseEq0 B1.2.baseView B2.2.baseView
  | _, _, _, _ => True

private theorem baseTypeSemEq_baseEq0 {prog : CProgram}
    {B1 B2 : Space0Ty prog}
    (h : BaseTypeSemEq .s0 (SortedCode.s0 B1).pack .s0
      (SortedCode.s0 B2).pack) :
    BaseEq0 B1.2.baseView B2.2.baseView := by
  have hB := h.2
  dsimp only [BaseTypeSemEq] at hB
  have hU1 := SortedCode.pack_unpack .s0 (SortedCode.s0 B1).pack
  have hU2 := SortedCode.pack_unpack .s0 (SortedCode.s0 B2).pack
  cases hC1 : SortedCode.unpack .s0 (SortedCode.s0 B1).pack with
  | s0 B1' =>
    cases hC2 : SortedCode.unpack .s0 (SortedCode.s0 B2).pack with
    | s0 B2' =>
      rw [hC1, hC2] at hB
      have hEq1 : (SortedCode.s0 B1').pack = (SortedCode.s0 B1).pack := by
        rw [← hC1, hU1]
      have hEq2 : (SortedCode.s0 B2').pack = (SortedCode.s0 B2).pack := by
        rw [← hC2, hU2]
      have hN1 : NonPropEq0 B1 B1' :=
        Quotient.exact (congrArg (fun z => z.down.down)
          ((SemTy.sortTy_valEq_iff .s0 (SortedCode.s0 B1).pack
            (SortedCode.s0 B1').pack).mp (by
              rw [← hEq1]; exact SemValEquiv.refl _ _)))
      have hN2 : NonPropEq0 B2' B2 :=
        Quotient.exact (congrArg (fun z => z.down.down)
          ((SemTy.sortTy_valEq_iff .s0 (SortedCode.s0 B2').pack
            (SortedCode.s0 B2).pack).mp (by
              rw [← hEq2]; exact SemValEquiv.refl _ _)))
      exact (propsBase0 B1.2.baseView).trans B1'.2.baseView B2.2.baseView hN1.1
        ((propsBase0 B1'.2.baseView).trans B2'.2.baseView B2.2.baseView hB
          hN2.1)

private theorem baseTypeSemEq_mk_s0 {prog : CProgram}
    {q1 q2 : SemVal (SemTy.sortTy .s0)} {B1 B2 : Space0Ty prog}
    (hq1 : q1 = (SortedCode.s0 B1).pack)
    (hq2 : q2 = (SortedCode.s0 B2).pack)
    (hTy : SemTyEquiv (SemTy.ofSorted (SortedCode.unpack .s0 q1))
      (SemTy.ofSorted (SortedCode.unpack .s0 q2)))
    (hBase : BaseEq0 B1.2.baseView B2.2.baseView) :
    BaseTypeSemEq .s0 q1 .s0 q2 := by
  subst hq1; subst hq2
  refine ⟨hTy, ?_⟩
  dsimp only [BaseTypeSemEq]
  have hU1 := SortedCode.pack_unpack .s0 (SortedCode.s0 B1).pack
  have hU2 := SortedCode.pack_unpack .s0 (SortedCode.s0 B2).pack
  cases hC1 : SortedCode.unpack .s0 (SortedCode.s0 B1).pack with
  | s0 B1' =>
    cases hC2 : SortedCode.unpack .s0 (SortedCode.s0 B2).pack with
    | s0 B2' =>
      have hEq1 : (SortedCode.s0 B1').pack = (SortedCode.s0 B1).pack := by
        rw [← hC1, hU1]
      have hEq2 : (SortedCode.s0 B2').pack = (SortedCode.s0 B2).pack := by
        rw [← hC2, hU2]
      have hVEq1 : SemValEquiv (SemTy.sortTy .s0) (SemTy.sortTy .s0)
          (SortedCode.s0 B1').pack (SortedCode.s0 B1).pack := by
        rw [← hEq1]; exact SemValEquiv.refl _ _
      have hVEq2 : SemValEquiv (SemTy.sortTy .s0) (SemTy.sortTy .s0)
          (SortedCode.s0 B2).pack (SortedCode.s0 B2').pack := by
        rw [← hEq2]; exact SemValEquiv.refl _ _
      have hN1 : NonPropEq0 B1' B1 :=
        Quotient.exact (congrArg (fun z => z.down.down)
          ((SemTy.sortTy_valEq_iff .s0 (SortedCode.s0 B1').pack
            (SortedCode.s0 B1).pack).mp hVEq1))
      have hN2 : NonPropEq0 B2 B2' :=
        Quotient.exact (congrArg (fun z => z.down.down)
          ((SemTy.sortTy_valEq_iff .s0 (SortedCode.s0 B2).pack
            (SortedCode.s0 B2').pack).mp hVEq2))
      dsimp only
      exact (propsBase0 B1'.2.baseView).trans B1.2.baseView B2'.2.baseView hN1.1
        ((propsBase0 B1.2.baseView).trans B2.2.baseView B2'.2.baseView
          hBase hN2.1)

private theorem baseOfVal_not_tupleFalse :
    ∀ (v : Val) {out : Val}, baseOfVal v = .ok out →
      ∀ bo env fs, out = .tupleTy bo env fs → bo = true
  | .refineTy t _, out, h, bo, env, fs, hEq =>
    baseOfVal_not_tupleFalse t h bo env fs hEq
  | .tupleTy _ _ _, _, h, _, _, _, hEq => by
    simp only [baseOfVal, Except.ok.injEq] at h
    cases h.trans hEq; rfl
  | .intTy _, _, h, _, _, _, hEq | .boolTy, _, h, _, _, _, hEq
  | .unitTy, _, h, _, _, _, hEq | .neverTy, _, h, _, _, _, hEq
  | .pi _ _ _ _, _, h, _, _, _, hEq | .liftTy _ _, _, h, _, _, _, hEq
  | .capRef _, _, h, _, _, _, hEq => by
    simp only [baseOfVal, Except.ok.injEq] at h; subst h; cases hEq
  | .neu n, _, h, _, _, _, hEq => by
    cases n <;> simp only [baseOfVal, Except.ok.injEq] at h <;> subst h <;>
      cases hEq
  | .space _, _, h, _, _, _, _ | .cap, _, h, _, _, _, _
  | .unitLit, _, h, _, _, _, _ | .boolLit _, _, h, _, _, _, _
  | .lam _, _, h, _, _, _, _ | .intLit _, _, h, _, _, _, _
  | .tupleLit _, _, h, _, _, _, _ | .refineMk _ _, _, h, _, _, _, _
  | .lift _, _, h, _, _, _, _ | .prop, _, h, _, _, _, _
  | .propTrue, _, h, _, _, _, _ | .propAnd _ _, _, h, _, _, _, _
  | .isTrue _, _, h, _, _, _, _ | .trueIntro, _, h, _, _, _, _ => by
    simp [baseOfVal] at h

private theorem baseValEquiv_to_valEq {prog : CProgram} {T B : SemTy prog}
    {sv1 sv2 : SemVal T} {bv1 bv2 : SemVal B}
    (hNotB : ¬ IsPropTy B)
    (h1 : BaseValEquiv prog T B sv1 bv1)
    (h2 : BaseValEquiv prog T B sv2 bv2)
    (hEq : SemValEquiv B B bv1 bv2) :
    SemValEquiv T T sv1 sv2 := by
  rcases h1 with ⟨hTB1, hVB1⟩ | ⟨A1, svA1, hTA1, hVA1, hAB1, hVB1⟩ <;>
  rcases h2 with ⟨hTB2, hVB2⟩ | ⟨A2, svA2, hTA2, hVA2, hAB2, hVB2⟩
  · exact SemValEquiv.trans hTB1 (SemTyEquiv.symm hTB2) hVB1
      (SemValEquiv.trans (SemTyEquiv.refl _) (SemTyEquiv.symm hTB2) hEq
        (SemValEquiv.symm hTB2 hVB2))
  · have hNotA2Base :
        ¬ IsPropTy (SemTy.ofSorted (SortedCode.s0 A2).mkBaseOf) :=
      fun hp => hNotB (hp.of_equiv hAB2)
    have hEqA2Base : SemTyEquiv
        (SemTy.ofSorted (SortedCode.s0 A2).mkBaseOf)
        (SemTy.ofSorted (.s0 A2)) :=
      SemTyEquiv.trans hAB2 (SemTyEquiv.trans (SemTyEquiv.symm hTB1) hTA2)
    have hTriv := SortedCode.baseView_predTrivial_of_equiv hNotA2Base hEqA2Base
    have hUn2 := SortedCode.unrefine_valEq
      (fun hp => hNotB (hp.of_equiv (SemTyEquiv.trans hTriv hAB2))) svA2
    have hB2 := SemValEquiv.trans hTriv hAB2 hUn2 hVB2
    exact SemValEquiv.trans hTB1 (SemTyEquiv.symm hTB1) hVB1
      (SemValEquiv.trans (SemTyEquiv.refl _) (SemTyEquiv.symm hTB1) hEq
        (SemValEquiv.symm (SemTyEquiv.trans hTA2 (SemTyEquiv.trans hTriv hAB2))
          (SemValEquiv.trans hTA2 (SemTyEquiv.trans hTriv hAB2) hVA2 hB2)))
  · have hNotA1Base :
        ¬ IsPropTy (SemTy.ofSorted (SortedCode.s0 A1).mkBaseOf) :=
      fun hp => hNotB (hp.of_equiv hAB1)
    have hEqA1Base : SemTyEquiv
        (SemTy.ofSorted (SortedCode.s0 A1).mkBaseOf)
        (SemTy.ofSorted (.s0 A1)) :=
      SemTyEquiv.trans hAB1 (SemTyEquiv.trans (SemTyEquiv.symm hTB2) hTA1)
    have hTriv := SortedCode.baseView_predTrivial_of_equiv hNotA1Base hEqA1Base
    have hUn1 := SortedCode.unrefine_valEq
      (fun hp => hNotB (hp.of_equiv (SemTyEquiv.trans hTriv hAB1))) svA1
    have hB1 := SemValEquiv.trans hTriv hAB1 hUn1 hVB1
    exact SemValEquiv.trans
      (SemTyEquiv.trans hTA1 (SemTyEquiv.trans hTriv hAB1))
      (SemTyEquiv.symm hTB2)
      (SemValEquiv.trans hTA1 (SemTyEquiv.trans hTriv hAB1) hVA1 hB1)
      (SemValEquiv.trans (SemTyEquiv.refl _) (SemTyEquiv.symm hTB2) hEq
        (SemValEquiv.symm hTB2 hVB2))
  · have hNot1 : ¬ IsPropTy (SemTy.ofSorted (.s0 A1)) :=
      (BaseValEquiv.ofUnrefine svA1).toBaseEquiv.not_prop
        (fun h => hNotB (h.of_equiv hAB1))
    have hNot2 : ¬ IsPropTy (SemTy.ofSorted (.s0 A2)) :=
      (BaseValEquiv.ofUnrefine svA2).toBaseEquiv.not_prop
        (fun h => hNotB (h.of_equiv hAB2))
    have hEqA12 := SemTyEquiv.trans (SemTyEquiv.symm hTA1) hTA2
    have hNon := nonPropEq0_of_notProp hNot1 hNot2 hEqA12
    have hBaseVal : SemValEquiv (SemTy.ofSorted (SortedCode.s0 A1).mkBaseOf)
        (SemTy.ofSorted (SortedCode.s0 A2).mkBaseOf)
        (SortedCode.unrefine svA1) (SortedCode.unrefine svA2) :=
      SemValEquiv.trans hAB1 (SemTyEquiv.symm hAB2) hVB1
        (SemValEquiv.trans (SemTyEquiv.refl _) (SemTyEquiv.symm hAB2) hEq
          (SemValEquiv.symm hAB2 hVB2))
    have hRef := SortedCode.mkRefineMk_valEq hNon hBaseVal
      (SortedCode.predOf_holds_of_val svA1)
      (SortedCode.predOf_holds_of_val svA2)
    rw [SortedCode.mkRefineMk_unrefine, SortedCode.mkRefineMk_unrefine] at hRef
    exact SemValEquiv.trans hTA1 (SemTyEquiv.symm hTA1) hVA1
      (SemValEquiv.trans hEqA12 (SemTyEquiv.symm hTA2) hRef
        (SemValEquiv.symm hTA2 hVA2))

private theorem baseValEquiv_to_base_valEq {prog : CProgram}
    {T1 T2 B : SemTy prog} {sv1 : SemVal T1} {sv2 : SemVal T2}
    {bv1 bv2 : SemVal B} (hNotB : ¬ IsPropTy B)
    (h1 : BaseValEquiv prog T1 B sv1 bv1)
    (h2 : BaseValEquiv prog T2 B sv2 bv2)
    (hT : SemTyEquiv T1 T2) (hV : SemValEquiv T1 T2 sv1 sv2) :
    SemValEquiv B B bv1 bv2 := by
  have hNot1 := h1.toBaseEquiv.not_prop hNotB
  have hNot2 : ¬ IsPropTy T2 :=
    fun hp => hNot1 (hp.of_equiv (SemTyEquiv.symm hT))
  rcases h1 with ⟨hT1B, hV1B⟩ | ⟨A1, svA1, hTA1, hVA1, hAB1, hVB1⟩ <;>
  rcases h2 with ⟨hT2B, hV2B⟩ | ⟨A2, svA2, hTA2, hVA2, hAB2, hVB2⟩
  · exact SemValEquiv.trans (SemTyEquiv.symm hT1B) (SemTyEquiv.trans hT hT2B)
      (SemValEquiv.symm hT1B hV1B) (SemValEquiv.trans hT hT2B hV hV2B)
  · have hNotA2Base : ¬ IsPropTy (SemTy.ofSorted (SortedCode.s0 A2).mkBaseOf) :=
      fun hp => hNotB (hp.of_equiv hAB2)
    have hEqA2Base : SemTyEquiv (SemTy.ofSorted (SortedCode.s0 A2).mkBaseOf)
        (SemTy.ofSorted (.s0 A2)) :=
      SemTyEquiv.trans hAB2 (SemTyEquiv.trans (SemTyEquiv.symm hT1B)
        (SemTyEquiv.trans hT hTA2))
    have hTriv := SortedCode.baseView_predTrivial_of_equiv hNotA2Base hEqA2Base
    have hNotA2 : ¬ IsPropTy (SemTy.ofSorted (.s0 A2)) :=
      fun hp => hNot2 (hp.of_equiv (SemTyEquiv.symm hTA2))
    have hUn2 := SortedCode.unrefine_valEq hNotA2 svA2
    have hB2Eq := SemTyEquiv.trans hTriv hAB2
    have hB2Val := SemValEquiv.trans hTriv hAB2 hUn2 hVB2
    exact SemValEquiv.trans (SemTyEquiv.symm hT1B)
      (SemTyEquiv.trans hT (SemTyEquiv.trans hTA2 hB2Eq))
      (SemValEquiv.symm hT1B hV1B)
      (SemValEquiv.trans hT (SemTyEquiv.trans hTA2 hB2Eq) hV
        (SemValEquiv.trans hTA2 hB2Eq hVA2 hB2Val))
  · have hNotA1Base : ¬ IsPropTy (SemTy.ofSorted (SortedCode.s0 A1).mkBaseOf) :=
      fun hp => hNotB (hp.of_equiv hAB1)
    have hEqA1Base : SemTyEquiv (SemTy.ofSorted (SortedCode.s0 A1).mkBaseOf)
        (SemTy.ofSorted (.s0 A1)) :=
      SemTyEquiv.trans hAB1 (SemTyEquiv.trans (SemTyEquiv.symm hT2B)
        (SemTyEquiv.trans (SemTyEquiv.symm hT) hTA1))
    have hTriv := SortedCode.baseView_predTrivial_of_equiv hNotA1Base hEqA1Base
    have hNotA1 : ¬ IsPropTy (SemTy.ofSorted (.s0 A1)) :=
      fun hp => hNot1 (hp.of_equiv (SemTyEquiv.symm hTA1))
    have hUn1 := SortedCode.unrefine_valEq hNotA1 svA1
    have hB1Eq := SemTyEquiv.trans hTriv hAB1
    have hB1Val := SemValEquiv.trans hTriv hAB1 hUn1 hVB1
    exact SemValEquiv.trans (SemTyEquiv.symm (SemTyEquiv.trans hTA1 hB1Eq))
      (SemTyEquiv.trans hT hT2B)
      (SemValEquiv.symm (SemTyEquiv.trans hTA1 hB1Eq)
        (SemValEquiv.trans hTA1 hB1Eq hVA1 hB1Val))
      (SemValEquiv.trans hT hT2B hV hV2B)
  · have hNotA1 : ¬ IsPropTy (SemTy.ofSorted (.s0 A1)) :=
      fun hp => hNot1 (hp.of_equiv (SemTyEquiv.symm hTA1))
    have hEqA12 := SemTyEquiv.trans (SemTyEquiv.symm hTA1)
      (SemTyEquiv.trans hT hTA2)
    have hVA12 := SemValEquiv.trans (SemTyEquiv.symm hTA1)
      (SemTyEquiv.trans hT hTA2) (SemValEquiv.symm hTA1 hVA1)
      (SemValEquiv.trans hT hTA2 hV hVA2)
    exact SemValEquiv.trans (SemTyEquiv.symm hAB1)
      (SemTyEquiv.trans (SortedCode.mkBaseOf_equiv_notProp hNotA1 hEqA12) hAB2)
      (SemValEquiv.symm hAB1 hVB1)
      (SemValEquiv.trans (SortedCode.mkBaseOf_equiv_notProp hNotA1 hEqA12) hAB2
        (SortedCode.mkBaseOf_valEq_notProp hNotA1 hEqA12 hVA12) hVB2)

private theorem evalValSem_unrefine_head {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} :
    ∀ {v : Val} {T : SemTy prog} {sv : SemVal T} {c : CVal},
      ¬ IsPropTy T →
      EvalValSem prog Δ lvl ρ v T sv c →
      ∃ (B : SemTy prog) (bv : SemVal B) (v0 : Val),
        ¬ IsPropTy B ∧
        BaseValEquiv prog T B sv bv ∧
        EvalValSem prog Δ lvl ρ v0 B bv c ∧
        unrefineForConv v = unrefineForConv v0 ∧
        (∀ w pf, v0 ≠ .refineMk w pf)
  | .refineMk v' pf, T, sv, c, hNot, hV => by
    obtain ⟨T0, sv0, hRaw, hT0, hV0⟩ := hV
    cases hRaw with
    | ofProp _ _ => exact False.elim (hNot ⟨_, SemTyEquiv.symm hT0⟩)
    | @refineMk _ _ A _ _ y cV hRv hTv hVv hPred =>
      have hNotA : ¬ IsPropTy (SemTy.ofSorted (.s0 A)) :=
        fun hp => hNot (hp.of_equiv hT0)
      have hNotBase : ¬ IsPropTy (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) :=
        fun hp => hNotA ((SortedCode.isProp_mkBaseOf_iff A).mp hp)
      have hB : BaseValEquiv prog T (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)
          sv y := by
        refine Or.inr ⟨A, SortedCode.mkRefineMk (.s0 A) y hPred,
          SemTyEquiv.symm hT0, SemValEquiv.symm hT0 hV0, SemTyEquiv.refl _, ?_⟩
        rw [SortedCode.unrefine_mkRefineMk]; exact SemValEquiv.refl _ _
      obtain ⟨B, bv, v0, hNotB, hB', hEv0, hUn, hNoRef⟩ :=
        evalValSem_unrefine_head hNotBase ⟨_, _, hRv, hTv, hVv⟩
      have hBB : BaseValEquiv prog T B sv bv := by
        rcases hB' with ⟨h1, h2⟩ | ⟨A', svA', hTA', hVA', hAB', hVB'⟩
        · exact hB.transRight h1 h2
        · have hTriv := SortedCode.baseView_predTrivial_of_equiv hNotBase hTA'
          have hUnA' := SortedCode.unrefine_valEq
            (fun hp => hNotBase (hp.of_equiv (SemTyEquiv.symm hTA'))) svA'
          have hYEq := SemValEquiv.trans hTA' (SemTyEquiv.trans hTriv hAB')
            hVA' (SemValEquiv.trans hTriv hAB' hUnA' hVB')
          exact hB.transRight (SemTyEquiv.trans hTA' (SemTyEquiv.trans hTriv
            hAB')) hYEq
      exact ⟨B, bv, v0, hNotB, hBB, hEv0, by simpa [unrefineForConv] using hUn,
        hNoRef⟩
  | .space _, T, sv, _, hNot, hV | .cap, T, sv, _, hNot, hV
  | .intTy _, T, sv, _, hNot, hV | .unitTy, T, sv, _, hNot, hV
  | .unitLit, T, sv, _, hNot, hV | .boolTy, T, sv, _, hNot, hV
  | .boolLit _, T, sv, _, hNot, hV | .neverTy, T, sv, _, hNot, hV
  | .capRef _, T, sv, _, hNot, hV | .pi _ _ _ _, T, sv, _, hNot, hV
  | .lam _, T, sv, _, hNot, hV | .intLit _, T, sv, _, hNot, hV
  | .tupleTy _ _ _, T, sv, _, hNot, hV | .tupleLit _, T, sv, _, hNot, hV
  | .refineTy _ _, T, sv, _, hNot, hV | .liftTy _ _, T, sv, _, hNot, hV
  | .lift _, T, sv, _, hNot, hV | .prop, T, sv, _, hNot, hV
  | .propTrue, T, sv, _, hNot, hV | .propAnd _ _, T, sv, _, hNot, hV
  | .isTrue _, T, sv, _, hNot, hV | .trueIntro, T, sv, _, hNot, hV
  | .neu _, T, sv, _, hNot, hV =>
    ⟨T, sv, _, hNot, BaseValEquiv.ofEquiv (SemTyEquiv.refl _)
      (SemValEquiv.refl _ _), hV, rfl, fun _ _ h => by cases h⟩

private theorem baseValEquiv_mkPi_congr {prog : CProgram}
    {Tf1 Tf2 : SemTy prog} {sA1 sB1 sA2 sB2 : TySort}
    {A1 : SortedCode prog sA1} {B1 : SemVal (SemTy.ofSorted A1) → SortedCode
      prog sB1}
    {A2 : SortedCode prog sA2} {B2 : SemVal (SemTy.ofSorted A2) → SortedCode
      prog sB2}
    {f01 : SemVal Tf1} {f02 : SemVal Tf2}
    {f1 : SemVal (SemTy.ofSorted (SortedCode.mkPi A1 B1))}
    {f2 : SemVal (SemTy.ofSorted (SortedCode.mkPi A2 B2))}
    (hNot1 : ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkPi A1 B1)))
    (hB1 : BaseValEquiv prog Tf1 (SemTy.ofSorted (SortedCode.mkPi A1 B1)) f01
      f1)
    (hB2 : BaseValEquiv prog Tf2 (SemTy.ofSorted (SortedCode.mkPi A2 B2)) f02
      f2)
    (hT : SemTyEquiv Tf1 Tf2) (hV : SemValEquiv Tf1 Tf2 f01 f02) :
    SemTyEquiv (SemTy.ofSorted (SortedCode.mkPi A1 B1))
      (SemTy.ofSorted (SortedCode.mkPi A2 B2)) ∧
    SemValEquiv (SemTy.ofSorted (SortedCode.mkPi A1 B1))
      (SemTy.ofSorted (SortedCode.mkPi A2 B2)) f1 f2 := by
  have hNotTf1 := hB1.toBaseEquiv.not_prop hNot1
  have hNotTf2 : ¬ IsPropTy Tf2 := fun hp => hNotTf1 (hp.of_equiv
    (SemTyEquiv.symm hT))
  have hTgt1 := IsBaseTarget.mkPi A1 B1 hNot1
  rcases hB1 with ⟨hT1, hV1⟩ | ⟨A1', svA1', hTA1', hVA1', hAB1', hVB1'⟩ <;>
  rcases hB2 with ⟨hT2, hV2⟩ | ⟨A2', svA2', hTA2', hVA2', hAB2', hVB2'⟩
  · exact ⟨SemTyEquiv.trans (SemTyEquiv.symm hT1) (SemTyEquiv.trans hT hT2),
      SemValEquiv.trans (SemTyEquiv.symm hT1) (SemTyEquiv.trans hT hT2)
        (SemValEquiv.symm hT1 hV1) (SemValEquiv.trans hT hT2 hV hV2)⟩
  · have hEq2 := hTgt1.2 A2' (SemTyEquiv.trans (SemTyEquiv.symm hTA2')
      (SemTyEquiv.trans (SemTyEquiv.symm hT) hT1))
    have hA2Base := SemTyEquiv.trans (SemTyEquiv.symm hTA2')
      (SemTyEquiv.trans (SemTyEquiv.symm hT)
        (SemTyEquiv.trans hT1 (SemTyEquiv.symm hEq2)))
    have hUn2 := SortedCode.unrefine_valEq
      (fun hp => hNotTf2 (hp.of_equiv (SemTyEquiv.symm hTA2'))) svA2'
    have hB2Eq := SemTyEquiv.trans hA2Base hAB2'
    have hB2Val := SemValEquiv.trans hA2Base hAB2' hUn2 hVB2'
    exact ⟨SemTyEquiv.trans (SemTyEquiv.symm hT1) (SemTyEquiv.trans hT
        (SemTyEquiv.trans hTA2' hB2Eq)),
      SemValEquiv.trans (SemTyEquiv.symm hT1) (SemTyEquiv.trans hT
        (SemTyEquiv.trans hTA2' hB2Eq))
        (SemValEquiv.symm hT1 hV1) (SemValEquiv.trans hT (SemTyEquiv.trans
          hTA2' hB2Eq) hV (SemValEquiv.trans hTA2' hB2Eq hVA2' hB2Val))⟩
  · have hNot2 : ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkPi A2 B2)) :=
      fun hp => hNotTf2 (hp.of_equiv (SemTyEquiv.symm hT2))
    have hTgt2 := IsBaseTarget.mkPi A2 B2 hNot2
    have hEq1 := hTgt2.2 A1' (SemTyEquiv.trans (SemTyEquiv.symm hTA1')
      (SemTyEquiv.trans hT hT2))
    have hA1Base := SemTyEquiv.trans (SemTyEquiv.symm hTA1')
      (SemTyEquiv.trans hT (SemTyEquiv.trans hT2 (SemTyEquiv.symm hEq1)))
    have hUn1 := SortedCode.unrefine_valEq
      (fun hp => hNotTf1 (hp.of_equiv (SemTyEquiv.symm hTA1'))) svA1'
    have hB1Eq := SemTyEquiv.trans hA1Base hAB1'
    have hB1Val := SemValEquiv.trans hA1Base hAB1' hUn1 hVB1'
    exact ⟨SemTyEquiv.trans (SemTyEquiv.symm (SemTyEquiv.trans hTA1' hB1Eq))
        (SemTyEquiv.trans hT hT2),
      SemValEquiv.trans (SemTyEquiv.symm (SemTyEquiv.trans hTA1' hB1Eq))
        (SemTyEquiv.trans hT hT2)
        (SemValEquiv.symm (SemTyEquiv.trans hTA1' hB1Eq)
          (SemValEquiv.trans hTA1' hB1Eq hVA1' hB1Val))
        (SemValEquiv.trans hT hT2 hV hV2)⟩
  · have hNotA1' : ¬ IsPropTy (SemTy.ofSorted (.s0 A1')) :=
      fun hp => hNotTf1 (hp.of_equiv (SemTyEquiv.symm hTA1'))
    have hEqA12 := SemTyEquiv.trans (SemTyEquiv.symm hTA1')
      (SemTyEquiv.trans hT hTA2')
    have hVA12 := SemValEquiv.trans (SemTyEquiv.symm hTA1')
      (SemTyEquiv.trans hT hTA2') (SemValEquiv.symm hTA1' hVA1')
      (SemValEquiv.trans hT hTA2' hV hVA2')
    have hBaseEq := SortedCode.mkBaseOf_equiv_notProp hNotA1' hEqA12
    have hBaseVal := SortedCode.mkBaseOf_valEq_notProp hNotA1' hEqA12 hVA12
    exact ⟨SemTyEquiv.trans (SemTyEquiv.symm hAB1')
        (SemTyEquiv.trans hBaseEq hAB2'),
      SemValEquiv.trans (SemTyEquiv.symm hAB1')
        (SemTyEquiv.trans hBaseEq hAB2')
        (SemValEquiv.symm hAB1' hVB1')
        (SemValEquiv.trans hBaseEq hAB2' hBaseVal hVB2')⟩

private theorem baseValEquiv_mkLift_congr {prog : CProgram}
    {Tv1 Tv2 : SemTy prog} {sA1 sO1 sA2 sO2 : TySort} {d1 d2 : Nat}
    {A1 : SortedCode prog sA1} {hL1 : TySort.liftSort d1 sA1 = some sO1}
    {A2 : SortedCode prog sA2} {hL2 : TySort.liftSort d2 sA2 = some sO2}
    {v01 : SemVal Tv1} {v02 : SemVal Tv2}
    {x1 : SemVal (SemTy.ofSorted (SortedCode.mkLift d1 A1 hL1))}
    {x2 : SemVal (SemTy.ofSorted (SortedCode.mkLift d2 A2 hL2))}
    (hB1 : BaseValEquiv prog Tv1
      (SemTy.ofSorted (SortedCode.mkLift d1 A1 hL1)) v01 x1)
    (hB2 : BaseValEquiv prog Tv2
      (SemTy.ofSorted (SortedCode.mkLift d2 A2 hL2)) v02 x2)
    (hT : SemTyEquiv Tv1 Tv2) (hV : SemValEquiv Tv1 Tv2 v01 v02) :
    SemTyEquiv (SemTy.ofSorted (SortedCode.mkLift d1 A1 hL1))
      (SemTy.ofSorted (SortedCode.mkLift d2 A2 hL2)) ∧
    SemValEquiv (SemTy.ofSorted (SortedCode.mkLift d1 A1 hL1))
      (SemTy.ofSorted (SortedCode.mkLift d2 A2 hL2)) x1 x2 := by
  have hNot1 := not_isPropTy_lift d1 A1 hL1
  have hNot2 := not_isPropTy_lift d2 A2 hL2
  have hNotTv1 := hB1.toBaseEquiv.not_prop hNot1
  have hNotTv2 : ¬ IsPropTy Tv2 := fun hp => hNotTv1 (hp.of_equiv
    (SemTyEquiv.symm hT))
  have hTgt1 := IsBaseTarget.mkLift d1 A1 hL1
  have hTgt2 := IsBaseTarget.mkLift d2 A2 hL2
  rcases hB1 with ⟨hT1, hV1⟩ | ⟨A1', svA1', hTA1', hVA1', hAB1', hVB1'⟩ <;>
  rcases hB2 with ⟨hT2, hV2⟩ | ⟨A2', svA2', hTA2', hVA2', hAB2', hVB2'⟩
  · exact ⟨SemTyEquiv.trans (SemTyEquiv.symm hT1) (SemTyEquiv.trans hT hT2),
      SemValEquiv.trans (SemTyEquiv.symm hT1) (SemTyEquiv.trans hT hT2)
        (SemValEquiv.symm hT1 hV1) (SemValEquiv.trans hT hT2 hV hV2)⟩
  · have hEq2 := hTgt1.2 A2' (SemTyEquiv.trans (SemTyEquiv.symm hTA2')
      (SemTyEquiv.trans (SemTyEquiv.symm hT) hT1))
    have hA2Base := SemTyEquiv.trans (SemTyEquiv.symm hTA2')
      (SemTyEquiv.trans (SemTyEquiv.symm hT)
        (SemTyEquiv.trans hT1 (SemTyEquiv.symm hEq2)))
    have hUn2 := SortedCode.unrefine_valEq
      (fun hp => hNotTv2 (hp.of_equiv (SemTyEquiv.symm hTA2'))) svA2'
    have hB2Eq := SemTyEquiv.trans hA2Base hAB2'
    have hB2Val := SemValEquiv.trans hA2Base hAB2' hUn2 hVB2'
    exact ⟨SemTyEquiv.trans (SemTyEquiv.symm hT1) (SemTyEquiv.trans hT
        (SemTyEquiv.trans hTA2' hB2Eq)),
      SemValEquiv.trans (SemTyEquiv.symm hT1) (SemTyEquiv.trans hT
        (SemTyEquiv.trans hTA2' hB2Eq))
        (SemValEquiv.symm hT1 hV1) (SemValEquiv.trans hT (SemTyEquiv.trans
          hTA2' hB2Eq) hV (SemValEquiv.trans hTA2' hB2Eq hVA2' hB2Val))⟩
  · have hEq1 := hTgt2.2 A1' (SemTyEquiv.trans (SemTyEquiv.symm hTA1')
      (SemTyEquiv.trans hT hT2))
    have hA1Base := SemTyEquiv.trans (SemTyEquiv.symm hTA1')
      (SemTyEquiv.trans hT (SemTyEquiv.trans hT2 (SemTyEquiv.symm hEq1)))
    have hUn1 := SortedCode.unrefine_valEq
      (fun hp => hNotTv1 (hp.of_equiv (SemTyEquiv.symm hTA1'))) svA1'
    have hB1Eq := SemTyEquiv.trans hA1Base hAB1'
    have hB1Val := SemValEquiv.trans hA1Base hAB1' hUn1 hVB1'
    exact ⟨SemTyEquiv.trans (SemTyEquiv.symm (SemTyEquiv.trans hTA1' hB1Eq))
        (SemTyEquiv.trans hT hT2),
      SemValEquiv.trans (SemTyEquiv.symm (SemTyEquiv.trans hTA1' hB1Eq))
        (SemTyEquiv.trans hT hT2)
        (SemValEquiv.symm (SemTyEquiv.trans hTA1' hB1Eq)
          (SemValEquiv.trans hTA1' hB1Eq hVA1' hB1Val))
        (SemValEquiv.trans hT hT2 hV hV2)⟩
  · have hNotA1' : ¬ IsPropTy (SemTy.ofSorted (.s0 A1')) :=
      fun hp => hNotTv1 (hp.of_equiv (SemTyEquiv.symm hTA1'))
    have hEqA12 := SemTyEquiv.trans (SemTyEquiv.symm hTA1')
      (SemTyEquiv.trans hT hTA2')
    have hVA12 := SemValEquiv.trans (SemTyEquiv.symm hTA1')
      (SemTyEquiv.trans hT hTA2') (SemValEquiv.symm hTA1' hVA1')
      (SemValEquiv.trans hT hTA2' hV hVA2')
    have hBaseEq := SortedCode.mkBaseOf_equiv_notProp hNotA1' hEqA12
    have hBaseVal := SortedCode.mkBaseOf_valEq_notProp hNotA1' hEqA12 hVA12
    exact ⟨SemTyEquiv.trans (SemTyEquiv.symm hAB1')
        (SemTyEquiv.trans hBaseEq hAB2'),
      SemValEquiv.trans (SemTyEquiv.symm hAB1')
        (SemTyEquiv.trans hBaseEq hAB2')
        (SemValEquiv.symm hAB1' hVB1')
        (SemValEquiv.trans hBaseEq hAB2' hBaseVal hVB2')⟩

private theorem baseOfVal_neu_inv {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} :
    ∀ {v : Val} {s : TySort} {q : SemVal (SemTy.sortTy s)} {c : CVal}
      {bn : Neutral},
      EvalValSem prog Δ lvl ρ v (SemTy.sortTy s) q c →
      baseOfVal v = .ok (.neu bn) →
      ∃ (m : Neutral) (Tm : SemTy prog) (svm : SemVal Tm) (cm : CVal),
        bn = .baseOf m ∧ EvalNeuSem prog Δ lvl ρ m Tm svm cm ∧
        ((s = .s0 ∧ SemTyEquiv Tm (SemTy.sortTy .s0)) ∨
          (SemTyEquiv Tm (SemTy.sortTy s) ∧
            SemValEquiv Tm (SemTy.sortTy s) svm q))
  | .neu n, s, q, c, bn, hV, hB => by
    cases n with
    | baseOf m =>
      simp only [baseOfVal, Except.ok.injEq, Val.neu.injEq] at hB
      subst hB
      obtain ⟨_, _, hN, hT0, _⟩ := evalValSem_sort_to_neu (SemTyEquiv.refl _) hV
      cases hN with
      | baseOf hM hTm _ _ =>
        exact ⟨m, _, _, _, rfl, hM, Or.inl ⟨(SemTyEquiv.sortTy_eq hT0).symm,
          hTm⟩⟩
      | recApp _ hEq _ _ _ _ _ _ _ _ _ _ =>
        exfalso
        exact foldl_app_head_ne hEq (fun _ _ h => by cases h) (fun h => by
          cases h)
    | var _ | defRef _ | app _ _ | primBin _ _ _ _ | unitRec _ _ _
    | boolRec _ _ _ _ | neverRec _ _ | trapAbort _ _ | tupleProj _ _ _
    | predOf _ _ | unrefine _ | proofOf _ | lower _ | falseElim _
    | divUnchecked _ _ _ _ _ _ =>
      simp only [baseOfVal, Except.ok.injEq, Val.neu.injEq] at hB
      subst hB
      obtain ⟨_, _, hN, hT0, hV0⟩ :=
        evalValSem_sort_to_neu (SemTyEquiv.refl _) hV
      exact ⟨_, _, _, _, rfl, hN, Or.inr ⟨hT0, hV0⟩⟩
  | .refineTy t p, s, q, c, bn, hV, hB => by
    rcases p with ⟨pEnv, pBody⟩
    obtain ⟨hs, A, _, _, cTy, _, hTy, _, _, _, _⟩ :=
      evalValSem_inv_sort_refineTy hV
    subst hs
    simp only [baseOfVal] at hB
    obtain ⟨m, Tm, svm, cm, hBn, hM, hOr⟩ := baseOfVal_neu_inv hTy hB
    rcases hOr with ⟨_, hTm⟩ | ⟨hTm, _⟩
    · exact ⟨m, Tm, svm, cm, hBn, hM, Or.inl ⟨rfl, hTm⟩⟩
    · exact ⟨m, Tm, svm, cm, hBn, hM, Or.inl ⟨rfl, hTm⟩⟩
  | .space _, _, _, _, _, _, hB | .cap, _, _, _, _, _, hB
  | .intTy _, _, _, _, _, _, hB | .unitTy, _, _, _, _, _, hB
  | .unitLit, _, _, _, _, _, hB | .boolTy, _, _, _, _, _, hB
  | .boolLit _, _, _, _, _, _, hB | .neverTy, _, _, _, _, _, hB
  | .capRef _, _, _, _, _, _, hB | .pi _ _ _ _, _, _, _, _, _, hB
  | .lam _, _, _, _, _, _, hB | .intLit _, _, _, _, _, _, hB
  | .tupleTy _ _ _, _, _, _, _, _, hB | .tupleLit _, _, _, _, _, _, hB
  | .refineMk _ _, _, _, _, _, _, hB | .liftTy _ _, _, _, _, _, _, hB
  | .lift _, _, _, _, _, _, hB | .prop, _, _, _, _, _, hB
  | .propTrue, _, _, _, _, _, hB | .propAnd _ _, _, _, _, _, _, hB
  | .isTrue _, _, _, _, _, _, hB | .trueIntro, _, _, _, _, _, hB => by
    simp [baseOfVal] at hB

private theorem conv_unrefineForConv_intTy_gen {fuel : Nat} {prog : CProgram}
    {tyEnv : List Val} {ty : IntType} {v1 v2 : Val}
    (h : conv fuel prog tyEnv (.intTy ty) v1 v2 = .ok true) :
    conv fuel prog tyEnv (.intTy ty)
      (unrefineForConv v1) (unrefineForConv v2) = .ok true := by
  cases fuel with
  | zero => simp [conv] at h
  | succ fuel' => rw [conv_unrefineForConv_intTy]; exact h

private theorem listForall₂_mem_left {α β : Type _} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, ListForall₂ R xs ys →
      ∀ x ∈ xs, ∃ y, R x y
  | [], [], _, _, h => by cases h
  | [], _ :: _, h, _, _ => False.elim h
  | _ :: _, [], h, _, _ => False.elim h
  | _ :: _, _ :: _, ⟨hHd, hTl⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hR
    · exact ⟨_, hHd⟩
    · exact listForall₂_mem_left hTl _ hR

private theorem listForall₂_mem_right {α β : Type _} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, ListForall₂ R xs ys →
      ∀ y ∈ ys, ∃ x ∈ xs, R x y
  | [], [], _, _, h => by cases h
  | [], _ :: _, h, _, _ => False.elim h
  | _ :: _, [], h, _, _ => False.elim h
  | _ :: _, _ :: _, ⟨hHd, hTl⟩, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hR
    · exact ⟨_, List.mem_cons_self, hHd⟩
    · obtain ⟨x', hM', hR'⟩ := listForall₂_mem_right hTl _ hR
      exact ⟨x', List.mem_cons_of_mem _ hM', hR'⟩

private theorem convValList_length_eq {fuel : Nat} {prog : CProgram}
    {tyEnv : List Val} :
    ∀ {es1 es2 : List Val},
      convValList fuel prog tyEnv es1 es2 = .ok true →
      es1.length = es2.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [convValList] at h
  | _ :: _, [], h => by simp [convValList] at h
  | x1 :: xs1, x2 :: xs2, h => by
    unfold convValList at h
    obtain ⟨ok, _, hRest⟩ := except_bind_ok h
    cases ok
    · cases hRest
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRest
      exact congrArg Nat.succ (convValList_length_eq hRest)

private theorem evalValTupleElems_length {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} :
    ∀ {n : Nat} {T : TupleSem} {vT : TupleTail0 prog n T}
      {es : List Val} {x : T.Carrier} {cs : List CVal},
      EvalValTupleElems prog Δ lvl ρ vT es x cs → es.length = n
  | _, _, _, _, _, _, .last _ _ _ => rfl
  | _, _, _, _, _, _, .cons _ _ _ hRest =>
    congrArg Nat.succ (evalValTupleElems_length hRest)

private theorem baseValEquiv_to_baseOf {prog : CProgram}
    {X B : SemTy prog} {A : Space0Ty prog}
    {x : SemVal X} {bv : SemVal B}
    (hNotB : ¬ IsPropTy B)
    (hBA : SemTyEquiv B (SemTy.ofSorted (.s0 A)))
    (h : BaseValEquiv prog X B x bv) :
    BaseValEquiv prog X (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) x
      (SortedCode.unrefine (hBA.transport bv)) := by
  rcases h with ⟨hXB, hVx⟩ | ⟨A', svA', hXA', hVA', hA'B, hVB⟩
  · have hXA := SemTyEquiv.trans hXB hBA
    exact Or.inr ⟨A, hBA.transport bv, hXA,
      SemValEquiv.trans hXB hBA hVx (hBA.transport_spec bv),
      SemTyEquiv.refl _, SemValEquiv.refl _ _⟩
  · have hNotA'Base : ¬ IsPropTy (SemTy.ofSorted (.s0 A'.baseOf)) :=
      fun hp => hNotB (hp.of_equiv hA'B)
    have hA'A := SemTyEquiv.trans hA'B hBA
    have hEqBase := SortedCode.mkBaseOf_equiv_notProp hNotA'Base hA'A
    have hValBase := SortedCode.mkBaseOf_valEq_notProp hNotA'Base hA'A
      (SemValEquiv.trans hA'B hBA hVB (hBA.transport_spec bv))
    have hUn : SemValEquiv (SemTy.ofSorted (.s0 A'.baseOf))
        (SemTy.ofSorted (SortedCode.s0 A'.baseOf).mkBaseOf)
        (SortedCode.unrefine svA')
        (SortedCode.unrefine (SortedCode.unrefine svA')) :=
      SortedCode.unrefine_valEq hNotA'Base _
    exact Or.inr ⟨A', svA', hXA', hVA', hEqBase,
      SemValEquiv.trans (SemTyEquiv.refl _) hEqBase hUn hValBase⟩

private theorem baseValEquiv_conv_neu_pair {prog : CProgram}
    {T T1' T2' B1 B2 : SemTy prog}
    {sv1 sv2 : SemVal T} {sv1' : SemVal T1'} {sv2' : SemVal T2'}
    {bv1 : SemVal B1} {bv2 : SemVal B2}
    (hNotB1 : ¬ IsPropTy B1) (hNotB2 : ¬ IsPropTy B2)
    (hB1 : BaseValEquiv prog T B1 sv1 bv1)
    (hB2 : BaseValEquiv prog T B2 sv2 bv2)
    (hSB1 : BaseValEquiv prog T1' B1 sv1' bv1)
    (hSB2 : BaseValEquiv prog T2' B2 sv2' bv2)
    (hTEq : SemTyEquiv T1' T2') (hVEq : SemValEquiv T1' T2' sv1' sv2') :
    SemValEquiv T T sv1 sv2 := by
  rcases hB1 with ⟨hTB1, hVB1⟩ | ⟨A1, svA1, hTA1, hVA1, hAB1, hVB1⟩ <;>
  rcases hB2 with ⟨hTB2, hVB2⟩ | ⟨A2, svA2, hTA2, hVA2, hAB2, hVB2⟩
  · have hB12 := SemTyEquiv.trans (SemTyEquiv.symm hTB1) hTB2
    have hB2Sym := SemTyEquiv.symm hB12
    exact baseValEquiv_to_valEq hNotB1 (Or.inl ⟨hTB1, hVB1⟩)
      (BaseValEquiv.transRight (Or.inl ⟨hTB2, hVB2⟩)
        hB2Sym (hB2Sym.transport_spec bv2))
      (baseValEquiv_to_base_valEq hNotB1 hSB1
        (hSB2.transRight hB2Sym (hB2Sym.transport_spec bv2)) hTEq hVEq)
  · have hB1A2 := SemTyEquiv.trans (SemTyEquiv.symm hTB1) hTA2
    have hNotBase2 : ¬ IsPropTy (SemTy.ofSorted (SortedCode.s0 A2).mkBaseOf) :=
      fun hp => hNotB2 (hp.of_equiv hAB2)
    have hB1' := baseValEquiv_to_baseOf hNotB1 hB1A2 (Or.inl ⟨hTB1, hVB1⟩)
    have hSB1' := baseValEquiv_to_baseOf hNotB1 hB1A2 hSB1
    have hSym2 := SemTyEquiv.symm hAB2
    have hB2' : BaseValEquiv prog T
        (SemTy.ofSorted (SortedCode.s0 A2).mkBaseOf) sv2
        (hSym2.transport bv2) :=
      BaseValEquiv.transRight (Or.inr ⟨A2, svA2, hTA2, hVA2, hAB2, hVB2⟩)
        hSym2 (hSym2.transport_spec bv2)
    have hSB2' := hSB2.transRight hSym2 (hSym2.transport_spec bv2)
    exact baseValEquiv_to_valEq hNotBase2 hB1' hB2'
      (baseValEquiv_to_base_valEq hNotBase2 hSB1' hSB2' hTEq hVEq)
  · have hB2A1 := SemTyEquiv.trans (SemTyEquiv.symm hTB2) hTA1
    have hNotBase1 : ¬ IsPropTy (SemTy.ofSorted (SortedCode.s0 A1).mkBaseOf) :=
      fun hp => hNotB1 (hp.of_equiv hAB1)
    have hSym1 := SemTyEquiv.symm hAB1
    have hB1' : BaseValEquiv prog T
        (SemTy.ofSorted (SortedCode.s0 A1).mkBaseOf) sv1
        (hSym1.transport bv1) :=
      BaseValEquiv.transRight (Or.inr ⟨A1, svA1, hTA1, hVA1, hAB1, hVB1⟩)
        hSym1 (hSym1.transport_spec bv1)
    have hSB1' := hSB1.transRight hSym1 (hSym1.transport_spec bv1)
    have hB2' := baseValEquiv_to_baseOf hNotB2 hB2A1 (Or.inl ⟨hTB2, hVB2⟩)
    have hSB2' := baseValEquiv_to_baseOf hNotB2 hB2A1 hSB2
    exact SemValEquiv.symm (SemTyEquiv.refl _)
      (baseValEquiv_to_valEq hNotBase1 hB2' hB1'
        (baseValEquiv_to_base_valEq hNotBase1 hSB2' hSB1'
          (SemTyEquiv.symm hTEq) (SemValEquiv.symm hTEq hVEq)))
  · have hNotA1 : ¬ IsPropTy (SemTy.ofSorted (.s0 A1)) :=
      (BaseValEquiv.ofUnrefine svA1).toBaseEquiv.not_prop
        (fun hp => hNotB1 (hp.of_equiv hAB1))
    have hBase12 := SortedCode.mkBaseOf_equiv_notProp hNotA1
      (SemTyEquiv.trans (SemTyEquiv.symm hTA1) hTA2)
    have hB12 := SemTyEquiv.trans (SemTyEquiv.symm hAB1)
      (SemTyEquiv.trans hBase12 hAB2)
    have hSym := SemTyEquiv.symm hB12
    exact baseValEquiv_to_valEq hNotB1
      (Or.inr ⟨A1, svA1, hTA1, hVA1, hAB1, hVB1⟩)
      (BaseValEquiv.transRight (Or.inr ⟨A2, svA2, hTA2, hVA2, hAB2, hVB2⟩)
        hSym (hSym.transport_spec bv2))
      (baseValEquiv_to_base_valEq hNotB1 hSB1
        (hSB2.transRight hSym (hSym.transport_spec bv2)) hTEq hVEq)

private theorem baseOfVal_neu_not_baseOf {n : Neutral} {b : Val}
    (hNe : ∀ m, n ≠ .baseOf m) (h : baseOfVal (.neu n) = .ok b) :
    b = .neu (.baseOf n) := by
  cases n <;> first
    | exact False.elim (hNe _ rfl)
    | (simp only [baseOfVal, Except.ok.injEq] at h; exact h.symm)

private theorem baseOfVal_tupleTy_true :
    ∀ {v : Val} {bo : Bool} {env : List Val} {fs : List Term},
      baseOfVal v = .ok (.tupleTy bo env fs) → bo = true
  | .refineTy t _, bo, env, fs, h =>
    baseOfVal_tupleTy_true (v := t) (bo := bo) (env := env) (fs := fs) h
  | .tupleTy _ _ _, _, _, _, h => by
    simp only [baseOfVal, Except.ok.injEq, Val.tupleTy.injEq] at h
    exact h.1.symm
  | .neu n, _, _, _, h => by cases n <;> simp [baseOfVal] at h
  | .space _, _, _, _, h | .cap, _, _, _, h | .intTy _, _, _, _, h
  | .unitTy, _, _, _, h | .unitLit, _, _, _, h | .boolTy, _, _, _, h
  | .boolLit _, _, _, _, h | .neverTy, _, _, _, h | .capRef _, _, _, _, h
  | .pi _ _ _ _, _, _, _, h | .lam _, _, _, _, h | .intLit _, _, _, _, h
  | .tupleLit _, _, _, _, h | .refineMk _ _, _, _, _, h
  | .liftTy _ _, _, _, _, h | .lift _, _, _, _, h | .prop, _, _, _, h
  | .propTrue, _, _, _, h | .propAnd _ _, _, _, _, h | .isTrue _, _, _, _, h
  | .trueIntro, _, _, _, h => by
    simp [baseOfVal] at h
termination_by v _ _ _ _ => sizeOf v

private theorem asProp_toCode_prop {prog : CProgram} (p : SemProp) :
    ((layer2 prog).asProp (SortedCode.prop p).toCode).map PropView.prop =
      some p := by
  have h0 := layer0AsProp_map_prop (prog := prog) (.prop p)
  dsimp only [SortedCode.toCode, layer2, layer1, nextLayer, nextAsProp, layer0]
  cases h1 : layer0AsProp (prog := prog) (.prop p) with
  | none => rw [h1] at h0; cases h0
  | some pv => rw [h1] at h0; exact h0

private theorem tupleTailProjVal_valEq_len {prog : CProgram} {n0 n1 : Nat}
    (hn : n0 = n1) {T0 T1 : TupleSem}
    (vT0 : TupleTail0 prog (n0 + 2) T0) (vT1 : TupleTail0 prog (n1 + 2) T1)
    (hEq : BaseEq0 (.tuple n0 vT0) (.tuple n1 vT1))
    {x0 : T0.Carrier} {x1 : T1.Carrier}
    (hVal : BaseValEq0 (.tuple n0 vT0) (.tuple n1 vT1) x0 x1)
    (ix : Nat) (h0 : ix < n0 + 2) :
    SemTyEquiv (SemTy.ofSorted (tupleTailProjTy vT0 ix h0 x0))
      (SemTy.ofSorted (tupleTailProjTy vT1 ix (hn ▸ h0) x1)) ∧
    SemValEquiv (SemTy.ofSorted (tupleTailProjTy vT0 ix h0 x0))
      (SemTy.ofSorted (tupleTailProjTy vT1 ix (hn ▸ h0) x1))
      (tupleTailProjVal vT0 ix h0 x0)
      (tupleTailProjVal vT1 ix (hn ▸ h0) x1) := by
  subst hn; exact tupleTailProjVal_valEq vT0 vT1 hEq hVal ix h0

private def ConvTyStmt (fuel : Nat) (prog : CProgram) (Δ : DefTable prog) :
    Prop :=
  DefTableValid prog Δ →
  ∀ {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val},
    SEnvValid prog Δ lvl ρ tyEnv →
    ∀ {v1 v2 : Val} {T1 T2 : SemTy prog},
      conv fuel prog tyEnv (.space 0) v1 v2 = .ok true →
      EvalTySem prog Δ lvl ρ v1 T1 →
      EvalTySem prog Δ lvl ρ v2 T2 →
      SemTyEquiv T1 T2

private def ConvPropStmt (fuel : Nat) (prog : CProgram) (Δ : DefTable prog) :
    Prop :=
  DefTableValid prog Δ →
  ∀ {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val},
    SEnvValid prog Δ lvl ρ tyEnv →
    ∀ {v1 v2 : Val} {P1 P2 : SemProp} {c1 c2 : CVal},
      conv fuel prog tyEnv .prop v1 v2 = .ok true →
      EvalValSem prog Δ lvl ρ v1 (SemTy.sortTy .prop)
        (SortedCode.prop P1).pack c1 →
      EvalValSem prog Δ lvl ρ v2 (SemTy.sortTy .prop)
        (SortedCode.prop P2).pack c2 →
      EqProp P1 P2

set_option linter.constructorNameAsVariable false in
private def ConvBaseStmt (fuel : Nat) (prog : CProgram) (Δ : DefTable prog) :
    Prop :=
  DefTableValid prog Δ →
  ∀ {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val},
    SEnvValid prog Δ lvl ρ tyEnv →
    ∀ {b1 b2 : Val} {s1 s2 : TySort}
      {q1 : SemVal (SemTy.sortTy s1)} {q2 : SemVal (SemTy.sortTy s2)}
      {c1 c2 : CVal},
      convBaseType fuel prog tyEnv b1 b2 = .ok true →
      (∀ bo env fs, b1 = .tupleTy bo env fs → bo = true) →
      (∀ bo env fs, b2 = .tupleTy bo env fs → bo = true) →
      EvalValSem prog Δ lvl ρ b1 (SemTy.sortTy s1) q1 c1 →
      EvalValSem prog Δ lvl ρ b2 (SemTy.sortTy s2) q2 c2 →
      BaseTypeSemEq s1 q1 s2 q2

private def ConvValStmt (fuel : Nat) (prog : CProgram) (Δ : DefTable prog) :
    Prop :=
  DefTableValid prog Δ →
  ∀ {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val},
    SEnvValid prog Δ lvl ρ tyEnv →
    ∀ {ty v1 v2 : Val} {T : SemTy prog} {sv1 sv2 : SemVal T} {c1 c2 : CVal},
      conv fuel prog tyEnv ty v1 v2 = .ok true →
      (ty = .space 0 ∨ EvalTySem prog Δ lvl ρ ty T) →
      EvalValSem prog Δ lvl ρ v1 T sv1 c1 →
      EvalValSem prog Δ lvl ρ v2 T sv2 c2 →
      SemValEquiv T T sv1 sv2

private def ConvNeuStmt (fuel : Nat) (prog : CProgram) (Δ : DefTable prog) :
    Prop :=
  DefTableValid prog Δ →
  ∀ {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val},
    SEnvValid prog Δ lvl ρ tyEnv →
    ∀ {n1 n2 : Neutral} {synthTy : Val} {T1 T2 : SemTy prog}
      {sv1 : SemVal T1} {sv2 : SemVal T2} {c1 c2 : CVal},
      convNeutral fuel prog tyEnv n1 n2 = .ok (some synthTy) →
      EvalNeuSem prog Δ lvl ρ n1 T1 sv1 c1 →
      EvalNeuSem prog Δ lvl ρ n2 T2 sv2 c2 →
      IsPropTy T1 ∨
        (SemTyEquiv T1 T2 ∧ SemValEquiv T1 T2 sv1 sv2 ∧
          (synthTy = .space 0 ∨ EvalTySem prog Δ lvl ρ synthTy T1 ∨
            ∃ n, synthTy = .neu (.baseOf n)))

private structure ConvFuelHyp (fuel : Nat) (prog : CProgram)
    (Δ : DefTable prog) : Prop where
  ty : ∀ {k}, k < fuel → ConvTyStmt k prog Δ
  prop : ∀ {k}, k < fuel → ConvPropStmt k prog Δ
  base : ∀ {k}, k < fuel → ConvBaseStmt k prog Δ
  val : ∀ {k}, k < fuel → ConvValStmt k prog Δ
  neu : ∀ {k}, k < fuel → ConvNeuStmt k prog Δ

private theorem ConvFuelHyp.down {n m : Nat} {prog : CProgram}
    {Δ : DefTable prog}
    (ih : ConvFuelHyp n prog Δ) (h : m ≤ n) : ConvFuelHyp m prog Δ where
  ty hk := ih.ty (Nat.lt_of_lt_of_le hk h)
  prop hk := ih.prop (Nat.lt_of_lt_of_le hk h)
  base hk := ih.base (Nat.lt_of_lt_of_le hk h)
  val hk := ih.val (Nat.lt_of_lt_of_le hk h)
  neu hk := ih.neu (Nat.lt_of_lt_of_le hk h)


private theorem matchClause_sound_of {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (ih : ConvFuelHyp fuel prog Δ)
    (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {c d : Val} {Qc Qd : SemProp}
    (hMatch : matchClause fuel prog tyEnv c d = .ok true)
    (hC : EvalTySem prog Δ lvl ρ c (.prop Qc))
    (hD : EvalTySem prog Δ lvl ρ d (.prop Qd)) :
    EqProp Qc Qd := by
  cases fuel with
  | zero => simp [matchClause] at hMatch
  | succ fuel' =>
    cases c with
    | isTrue c1 =>
      cases d with
      | isTrue c2 =>
        unfold matchClause at hMatch
        obtain ⟨b1, hB1, hPE1⟩ := evalTySem_inv_isTrue hC
        obtain ⟨b2, hB2, hPE2⟩ := evalTySem_inv_isTrue hD
        have hBoolTy : EvalTySem prog Δ lvl ρ .boolTy SemTy.bool :=
          .sort (EvalValSem.ofRaw .boolTy) (SortedCode.unpack_pack _)
        have hVEq := ih.val (Nat.lt_succ_self _) hDefValid hEnv hMatch
          (Or.inr hBoolTy)
          hB1 hB2
        have hb : b1 = b2 :=
          congrArg SemVal.unBool (SemValEquiv.eq_of_same hVEq)
        subst hb
        exact SemTyEquiv.prop_iff_eqProp.mp
          (SemTyEquiv.trans (SemTyEquiv.symm hPE1) hPE2)
      | _ => simp [matchClause] at hMatch
    | neu n1 =>
      cases d with
      | neu n2 =>
        unfold matchClause at hMatch
        obtain ⟨opt, hNC, hIs⟩ := except_bind_ok hMatch
        cases opt with
        | none => cases hIs
        | some _ =>
          cases hC with | sort hVC hEqC =>
          cases hD with | sort hVD hEqD =>
          rename_i so1 q1 _ so2 q2 _
          obtain ⟨_, _, hN1, hT1, hV1⟩ :=
            evalValSem_sort_to_neu (SemTyEquiv.refl _) hVC
          obtain ⟨_, _, hN2, hT2, hV2⟩ :=
            evalValSem_sort_to_neu (SemTyEquiv.refl _) hVD
          rcases ih.neu (Nat.lt_succ_self _) hDefValid hEnv hNC hN1 hN2 with
            hPr | ⟨hTEq, hVEq, _⟩
          · exact False.elim (not_isPropTy_sortTy _ (hPr.of_equiv hT1))
          · have hs := SemTyEquiv.sortTy_eq (SemTyEquiv.trans
              (SemTyEquiv.symm hT1) (SemTyEquiv.trans hTEq hT2))
            subst hs
            have hq := (SemTy.sortTy_valEq_iff _ q1 q2).mp
              (SemValEquiv.trans
                (SemTyEquiv.trans (SemTyEquiv.symm hT1) hTEq) hT2
                (SemValEquiv.trans (SemTyEquiv.symm hT1) hTEq
                  (SemValEquiv.symm hT1 hV1) hVEq)
                hV2)
            subst hq
            exact SemTyEquiv.prop_iff_eqProp.mp
              (SemTyEquiv.trans (SemTyEquiv.symm hEqC) hEqD)
      | _ => simp [matchClause] at hMatch
    | _ => simp [matchClause] at hMatch

private theorem anyClauseMatches_sound_of {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (ih : ConvFuelHyp fuel prog Δ)
    (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {d : Val} {Qd : SemProp} {cs : List Val} {Qcs : List SemProp}
    (hAny : anyClauseMatches fuel prog tyEnv d cs = .ok true)
    (hCs : ListForall₂ (fun c Q => EvalTySem prog Δ lvl ρ c (.prop Q) ∧
      Q.holds) cs Qcs)
    (hD : EvalTySem prog Δ lvl ρ d (.prop Qd)) :
    ∃ Qc ∈ Qcs, Qc.holds ∧ EqProp Qc Qd := by
  cases cs with
  | nil => simp [anyClauseMatches] at hAny
  | cons c rest =>
    cases Qcs with
    | nil => exact False.elim hCs
    | cons Qc Qrest =>
      obtain ⟨hHead, hTail⟩ := hCs
      unfold anyClauseMatches at hAny
      obtain ⟨ok, hM, hRest⟩ := except_bind_ok hAny
      cases ok
      · have hRec := anyClauseMatches_sound_of ih hDefValid hEnv hRest hTail hD
        obtain ⟨Qc', hMem, hHold, hEq⟩ := hRec
        exact ⟨Qc', List.mem_cons_of_mem _ hMem, hHold, hEq⟩
      · exact ⟨Qc, List.mem_cons_self, hHead.2,
          matchClause_sound_of ih hDefValid hEnv hM hHead.1 hD⟩

private theorem allClausesCovered_sound_of {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (ih : ConvFuelHyp fuel prog Δ)
    (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {srcClauses : List Val} {Qcs : List SemProp}
    (hSrc : ListForall₂ (fun c Q => EvalTySem prog Δ lvl ρ c (.prop Q) ∧
      Q.holds) srcClauses Qcs)
    {ds : List Val}
    (hCov : allClausesCovered fuel prog tyEnv srcClauses ds = .ok true) :
    ∀ d ∈ ds, ∀ {Qd : SemProp},
      EvalTySem prog Δ lvl ρ d (.prop Qd) →
      ∃ Qc ∈ Qcs, Qc.holds ∧ EqProp Qc Qd := by
  intro d hMem Qd hD
  cases ds with
  | nil => cases hMem
  | cons d0 rest =>
    unfold allClausesCovered at hCov
    obtain ⟨ok, hAny, hTail⟩ := except_bind_ok hCov
    cases ok
    · cases hTail
    · rcases List.mem_cons.mp hMem with rfl | hMemRest
      · exact anyClauseMatches_sound_of ih hDefValid hEnv hAny hSrc hD
      · exact allClausesCovered_sound_of ih hDefValid hEnv hSrc hTail d
          hMemRest hD

private theorem clauseSubset_sound_of {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (ih : ConvFuelHyp fuel prog Δ)
    (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {src dst : Val} {P1 P2 : SemProp}
    (hSub : clauseSubset fuel prog tyEnv src dst = .ok true)
    (h1 : EvalTySem prog Δ lvl ρ src (.prop P1))
    (h2 : EvalTySem prog Δ lvl ρ dst (.prop P2)) :
    (P1.holds → P2.holds) ∧
    (P1.holds → ∀ cv, P1.valRel cv → P2.valRel cv) := by
  cases fuel with
  | zero => simp [clauseSubset] at hSub
  | succ fuel' =>
    unfold clauseSubset at hSub
    obtain ⟨srcClauses, hCl1, hRest⟩ := except_bind_ok hSub
    by_cases hAnyF : srcClauses.any isFalseClause = true
    · have hNot1 : ¬ P1.holds := by
        intro hH1
        obtain ⟨Qs1, hForall1, _⟩ := (clausesOf_sound hDefValid hCl1 h1).1 hH1
        obtain ⟨cF, hMemF, hIsF⟩ := List.any_eq_true.mp hAnyF
        cases cF with
        | isTrue condV =>
          cases condV with
          | boolLit b =>
            cases b
            · obtain ⟨QF, hTyF, hHoldF⟩ :=
                listForall₂_mem_left hForall1 _ hMemF
              obtain ⟨b', hB', hPEq⟩ := evalTySem_inv_isTrue hTyF
              have hb : b' = false :=
                congrArg SemVal.unBool (SemValEquiv.eq_of_same
                  (evalValSem_inv_boolLit not_isPropTy_bool hB').2).symm
              subst hb
              have hEqP := SemTyEquiv.prop_iff_eqProp.mp hPEq
              cases (hEqP.1.mpr hHoldF)
            · simp [isFalseClause] at hIsF
          | _ => simp [isFalseClause] at hIsF
        | _ => simp [isFalseClause] at hIsF
      exact ⟨fun h => False.elim (hNot1 h), fun h => False.elim (hNot1 h)⟩
    · simp only [hAnyF, Bool.false_eq_true, ↓reduceIte] at hRest
      obtain ⟨dstClauses, hCl2, hCov⟩ := except_bind_ok hRest
      have hImp : P1.holds → P2.holds := by
        intro hH1
        apply Classical.byContradiction
        intro hNo2
        obtain ⟨Qs1, hF1, _⟩ := (clausesOf_sound hDefValid hCl1 h1).1 hH1
        obtain ⟨d, hMemD, Qd, hTyD, hNoD⟩ :=
          (clausesOf_sound hDefValid hCl2 h2).2 hNo2
        obtain ⟨Qc, _, hHoldC, hEqC⟩ :=
          allClausesCovered_sound_of
            (ih.down (Nat.le_of_lt (Nat.lt_succ_self _))) hDefValid hEnv hF1
            hCov d hMemD hTyD
        exact hNoD (hEqC.1.mp hHoldC)
      refine ⟨hImp, fun hH1 cv hRel1 => ?_⟩
      obtain ⟨Qs1, hF1, hRelIff1⟩ := (clausesOf_sound hDefValid hCl1 h1).1 hH1
      obtain ⟨Qs2, hF2, hRelIff2⟩ :=
        (clausesOf_sound hDefValid hCl2 h2).1 (hImp hH1)
      refine (hRelIff2 cv).mpr (fun Qd hMemQ2 => ?_)
      obtain ⟨d, hMemD, hHd⟩ := listForall₂_mem_right hF2 Qd hMemQ2
      have hTyD := hHd.1
      obtain ⟨Qc, hMemQ1, _, hEqC⟩ :=
        allClausesCovered_sound_of
          (ih.down (Nat.le_of_lt (Nat.lt_succ_self _))) hDefValid hEnv hF1
          hCov d hMemD hTyD
      exact (hEqC.2 cv).mp ((hRelIff1 cv).mp hRel1 Qc hMemQ1)

private theorem clauseSubset_pair_sound_of {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (ih : ConvFuelHyp fuel prog Δ)
    (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {v1 v2 : Val} {P1 P2 : SemProp}
    (h12 : clauseSubset fuel prog tyEnv v1 v2 = .ok true)
    (h21 : clauseSubset fuel prog tyEnv v2 v1 = .ok true)
    (hT1 : EvalTySem prog Δ lvl ρ v1 (.prop P1))
    (hT2 : EvalTySem prog Δ lvl ρ v2 (.prop P2)) :
    EqProp P1 P2 := by
  obtain ⟨h12H, h12R⟩ := clauseSubset_sound_of ih hDefValid hEnv h12 hT1 hT2
  obtain ⟨h21H, h21R⟩ := clauseSubset_sound_of ih hDefValid hEnv h21 hT2 hT1
  refine ⟨⟨h12H, h21H⟩, fun cv => ?_⟩
  by_cases hp1 : P1.holds
  · exact ⟨h12R hp1 cv, h21R (h12H hp1) cv⟩
  · have hp2 : ¬ P2.holds := fun h => hp1 (h21H h)
    exact ⟨fun _ => P2.falseRel hp2 cv, fun _ => P1.falseRel hp1 cv⟩

set_option linter.constructorNameAsVariable false in
private theorem convBaseFields_sound_of {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (ih : ConvFuelHyp (fuel + 1) prog Δ)
    (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {env1 env2 : List Val} {sEnv1 sEnv2 : List (SemEntry prog)}
    {fs1 fs2 : List Term} {T1 T2 : TupleSem}
    {vT1 : TupleTail0 prog fs1.length T1}
    {vT2 : TupleTail0 prog fs2.length T2}
    {P1 : T1.Carrier → SemProp} {P2 : T2.Carrier → SemProp}
    (hLen : fs1.length = fs2.length)
    (hConv : convBaseFields fuel prog tyEnv env1 env2 fs1 fs2 = .ok true)
    (hEnv1 : EvalValListSem prog Δ lvl ρ env1 sEnv1)
    (hEnv2 : EvalValListSem prog Δ lvl ρ env2 sEnv2)
    (hTail1 : SEvalTupleTail prog Δ sEnv1 fs1 vT1 P1)
    (hTail2 : SEvalTupleTail prog Δ sEnv2 fs2 vT2 P2) :
    TailEq0 vT1 vT2 := by
  cases hTail1 with
  | @last _ f1 Tf1 svf1 cF1 A1 hF1 hTf1 hVf1 =>
    cases hTail2 with
    | @last _ f2 Tf2 svf2 cF2 A2 hF2 hTf2 hVf2 =>
      unfold convBaseFields at hConv; dsimp only at hConv
      obtain ⟨t1, hEv1, h1⟩ := except_bind_ok hConv
      obtain ⟨t2, hEv2, h2⟩ := except_bind_ok h1
      obtain ⟨b1, hB1, h3⟩ := except_bind_ok h2
      obtain ⟨b2, hB2, h4⟩ := except_bind_ok h3
      obtain ⟨ok, hBaseC, hRest⟩ := except_bind_ok h4
      cases ok
      · simp at hRest
      · have hSEv1 := eval_sound_sem hDefValid hEv1 hEnv1
          ⟨_, _, hF1, hTf1, hVf1⟩
        have hSEv2 := eval_sound_sem hDefValid hEv2 hEnv2
          ⟨_, _, hF2, hTf2, hVf2⟩
        obtain ⟨_, _, hEvB1⟩ := baseOfVal_sound_sem hSEv1
          (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hB1
        obtain ⟨_, _, hEvB2⟩ := baseOfVal_sound_sem hSEv2
          (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hB2
        exact @baseTypeSemEq_baseEq0 _ A1.baseOf A2.baseOf
          (ih.base (Nat.lt_succ_self _) hDefValid hEnv hBaseC
            (baseOfVal_not_tupleFalse _ hB1) (baseOfVal_not_tupleFalse _ hB2)
            hEvB1 hEvB2)
    | @cons _ f2 f2' rest2 _ _ _ _ _ _ _ _ _ _ _ =>
      simp at hLen
  | @cons _ f1 f1' rest1 Tf1 svf1 cF1 A1 R1 vR1 PR1 hF1 hTf1 hVf1 hRest1 =>
    cases hTail2 with
    | @last _ _ _ _ _ _ _ _ _ =>
      simp at hLen
    | @cons _ f2 f2' rest2 Tf2 svf2 cF2 A2 R2 vR2 PR2 hF2 hTf2 hVf2 hRest2 =>
      unfold convBaseFields at hConv; dsimp only at hConv
      obtain ⟨t1, hEv1, h1⟩ := except_bind_ok hConv
      obtain ⟨t2, hEv2, h2⟩ := except_bind_ok h1
      obtain ⟨b1, hB1, h3⟩ := except_bind_ok h2
      obtain ⟨b2, hB2, h4⟩ := except_bind_ok h3
      obtain ⟨ok, hBaseC, hTailC⟩ := except_bind_ok h4
      cases ok
      · cases hTailC
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hTailC
        have hSEv1 := eval_sound_sem hDefValid hEv1 hEnv1
          ⟨_, _, hF1, hTf1, hVf1⟩
        have hSEv2 := eval_sound_sem hDefValid hEv2 hEnv2
          ⟨_, _, hF2, hTf2, hVf2⟩
        obtain ⟨_, _, hEvB1⟩ := baseOfVal_sound_sem hSEv1
          (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hB1
        obtain ⟨_, _, hEvB2⟩ := baseOfVal_sound_sem hSEv2
          (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hB2
        have hBaseHead := @baseTypeSemEq_baseEq0 _ A1.baseOf A2.baseOf
          (ih.base (Nat.lt_succ_self _) hDefValid hEnv hBaseC
            (baseOfVal_not_tupleFalse _ hB1) (baseOfVal_not_tupleFalse _ hB2)
            hEvB1 hEvB2)
        refine ⟨hBaseHead, fun a1 a2 hA12 => ?_⟩
        let svA1 : SemVal (SemTy.ofSorted (.s0 A1.baseOf)) := ⟨⟨⟨a1⟩⟩⟩
        obtain ⟨cA, hRel1⟩ :=
          (SemTy.ofSorted (.s0 A1.baseOf)).toSemType.realized svA1
        have hRel1' : A1.baseOf.1.valRel cA a1 := hRel1
        have hBij := (propsBase0 A1.2.baseView).bij A2.2.baseView hBaseHead
        have hRel2' : A2.baseOf.1.valRel cA a2 :=
          (hBij.valRelIff a1 a2 hA12 cA).mp hRel1'
        let e1 : SemEntry prog :=
          ⟨SemTy.ofSorted (.s0 A1.baseOf), svA1, cA, hRel1⟩
        let e2 : SemEntry prog :=
          ⟨SemTy.ofSorted (.s0 A2.baseOf), ⟨⟨⟨a2⟩⟩⟩, cA, hRel2'⟩
        have hEnv' := hEnv.push (e := e1)
          (Or.inr (.sort hEvB1 (SortedCode.unpack_pack _)))
        have hFresh1 : EvalValSem prog Δ (lvl + 1) (updateAssign ρ lvl e1)
            (.neu (.var tyEnv.length)) (SemTy.ofSorted (.s0 A1.baseOf))
            svA1 cA := by
          rw [hEnv.1]; exact EvalValSem.freshVar e1
        obtain ⟨T_f1, sv_f1, hRawF1, hTF1, hVF1⟩ := hFresh1
        have hEnv1' := EvalValListSem.cons hRawF1 hTF1 hVF1 hRel1
          (hEnv1.extend e1)
        have hBaseTyEq : SemTyEquiv (SemTy.ofSorted (.s0 A1.baseOf))
            (SemTy.ofSorted (.s0 A2.baseOf)) :=
          baseEq0_to_eq0 hBaseHead
        have hBaseValEq : SemValEquiv (SemTy.ofSorted (.s0 A1.baseOf))
            (SemTy.ofSorted (.s0 A2.baseOf)) svA1 ⟨⟨⟨a2⟩⟩⟩ :=
          baseView0_valEq hBaseHead hA12
        have hEnv2' := EvalValListSem.cons hRawF1
          (SemTyEquiv.trans hTF1 hBaseTyEq)
          (SemValEquiv.trans hTF1 hBaseTyEq hVF1 hBaseValEq) hRel2'
          (hEnv2.extend e1)
        have hLenR : (f1' :: rest1).length = (f2' :: rest2).length := by
          simpa using hLen
        exact convBaseFields_sound_of ih hDefValid hEnv' hLenR hTailC hEnv1'
          hEnv2'
          (hRest1 a1 cA hRel1') (hRest2 a2 cA hRel2')

set_option linter.constructorNameAsVariable false in
private theorem conv_space0_nonPropEq0_of {fuel' : Nat} {prog : CProgram}
    {Δ : DefTable prog} (ih : ConvFuelHyp (fuel' + 1) prog Δ)
    (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {v1 v2 b1 b2 pr1 pr2 : Val} {A1 A2 : Space0Ty prog}
    {c1 c2 : CVal}
    (hB1 : baseOfVal v1 = .ok b1)
    (hB2 : baseOfVal v2 = .ok b2)
    (hBaseConv : convBaseType fuel' prog tyEnv b1 b2 = .ok true)
    (hP1 : predOfVal fuel' prog v1 (.neu (.var tyEnv.length)) = .ok pr1)
    (hP2 : predOfVal fuel' prog v2 (.neu (.var tyEnv.length)) = .ok pr2)
    (hPredConv : conv fuel' prog (b1 :: tyEnv) .prop pr1 pr2 = .ok true)
    (hV1 : EvalValSem prog Δ lvl ρ v1 (SemTy.sortTy .s0)
      (SortedCode.s0 A1).pack c1)
    (hV2 : EvalValSem prog Δ lvl ρ v2 (SemTy.sortTy .s0)
      (SortedCode.s0 A2).pack c2) :
    NonPropEq0 A1 A2 := by
  obtain ⟨_, _, hEvB1⟩ := baseOfVal_sound_sem hV1 (SemTyEquiv.refl _)
    (SemValEquiv.refl _ _) hB1
  obtain ⟨_, _, hEvB2⟩ := baseOfVal_sound_sem hV2 (SemTyEquiv.refl _)
    (SemValEquiv.refl _ _) hB2
  have hBaseEq : BaseEq0 A1.2.baseView A2.2.baseView :=
    baseTypeSemEq_baseEq0 (B1 := A1.baseOf) (B2 := A2.baseOf)
      (ih.base (Nat.lt_succ_self _) hDefValid hEnv hBaseConv
        (baseOfVal_not_tupleFalse _ hB1) (baseOfVal_not_tupleFalse _ hB2)
        hEvB1 hEvB2)
  refine nonPropEq0_of_base_pred A1 A2 hBaseEq (fun x1 x2 hX12 => ?_)
  let y1 : SemVal (SemTy.ofSorted (SortedCode.s0 A1).mkBaseOf) := ⟨⟨⟨x1⟩⟩⟩
  let y2 : SemVal (SemTy.ofSorted (SortedCode.s0 A2).mkBaseOf) := ⟨⟨⟨x2⟩⟩⟩
  obtain ⟨cy, hRel1⟩ :=
    (SemTy.ofSorted (SortedCode.s0 A1).mkBaseOf).toSemType.realized y1
  have hBij := (propsBase0 A1.2.baseView).bij A2.2.baseView hBaseEq
  have hRel2 : (SemTy.ofSorted
      (SortedCode.s0 A2).mkBaseOf).toSemType.valRel cy y2 :=
    (hBij.valRelIff x1 x2 hX12 cy).mp hRel1
  obtain ⟨cPr1, hCPred1, _⟩ := space0_valRel_elim hV1.toEvalVal.2 hRel1
  obtain ⟨cPr2, hCPred2, _⟩ := space0_valRel_elim hV2.toEvalVal.2 hRel2
  let eY : SemEntry prog :=
    ⟨SemTy.ofSorted (SortedCode.s0 A1).mkBaseOf, y1, cy, hRel1⟩
  have hEnv' := hEnv.push (e := eY)
    (Or.inr (.sort hEvB1 (SortedCode.unpack_pack _)))
  have hFresh1 : EvalValSem prog Δ (lvl + 1) (updateAssign ρ lvl eY)
      (.neu (.var tyEnv.length)) (SemTy.ofSorted (SortedCode.s0 A1).mkBaseOf)
      y1 cy := by
    rw [hEnv.1]; exact EvalValSem.freshVar eY
  have hBaseEqTy : SemTyEquiv (SemTy.ofSorted (SortedCode.s0 A1).mkBaseOf)
      (SemTy.ofSorted (SortedCode.s0 A2).mkBaseOf) := baseEq0_to_eq0 hBaseEq
  have hFresh2 := EvalValSem.cast hFresh1 hBaseEqTy
    (baseView0_valEq hBaseEq hX12)
  have hEvPr1 := predOfVal_sound_sem hDefValid hP1
    (hV1.monoAssign (AssignExt.updateAssign lvl ρ eY)) (SemTyEquiv.refl _)
    (SemValEquiv.refl _ _) hFresh1 (SemTyEquiv.refl _)
    (SemValEquiv.refl _ _) hCPred1
  have hEvPr2 := predOfVal_sound_sem hDefValid hP2
    (hV2.monoAssign (AssignExt.updateAssign lvl ρ eY)) (SemTyEquiv.refl _)
    (SemValEquiv.refl _ _) hFresh2 (SemTyEquiv.refl _)
    (SemValEquiv.refl _ _) hCPred2
  exact ih.prop (Nat.lt_succ_self _) hDefValid hEnv' hPredConv hEvPr1 hEvPr2

private theorem convTupleEta_sound_of {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (ih : ConvFuelHyp (fuel + 1) prog Δ)
    (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {env : List Val} {sEnv : List (SemEntry prog)}
    {fields : List Term} {ix n : Nat}
    {TFull : TupleSem} {vTFull : TupleTail0 prog (n + 2) TFull}
    {pVal1 pVal2 : SemVal (SemTy.ofSorted (SortedCode.mkTuple n vTFull))}
    {T1 T2 : TupleSem}
    {vT1 : TupleTail0 prog fields.length T1} :
    ∀ {vT2 : TupleTail0 prog fields.length T2}
      {P1 : T1.Carrier → SemProp}
      {x1 : T1.Carrier} {x2 : T2.Carrier}
      {v1 v2 : Val} {Tp1 Tp2 : SemTy prog}
      {sv1 : SemVal Tp1} {sv2 : SemVal Tp2} {c1 c2 : CVal},
      convTupleEta fuel prog tyEnv env fields ix (n + 2) v1 v2 = .ok true →
      EvalValListSem prog Δ lvl ρ env sEnv →
      EvalValSem prog Δ lvl ρ v1 Tp1 sv1 c1 →
      BaseValEquiv prog Tp1 (SemTy.ofSorted (SortedCode.mkTuple n
        vTFull)) sv1 pVal1 →
      EvalValSem prog Δ lvl ρ v2 Tp2 sv2 c2 →
      BaseValEquiv prog Tp2 (SemTy.ofSorted (SortedCode.mkTuple n
        vTFull)) sv2 pVal2 →
      TupleTailSlice vTFull pVal1.down.down.down ix vT1 x1 →
      TupleTailSlice vTFull pVal2.down.down.down ix vT2 x2 →
      TailEq0 vT1 vT2 →
      SEvalTupleTail prog Δ sEnv fields vT1 P1 →
      TailValEq0 vT1 vT2 x1 x2 := by
  suffices hMain : ∀ (len : Nat)
      {env : List Val} {sEnv : List (SemEntry prog)}
      {fields : List Term} (_hLen : fields.length = len) {ix : Nat}
      {T1 T2 : TupleSem} {vT1 : TupleTail0 prog fields.length T1}
      {vT2 : TupleTail0 prog fields.length T2}
      {P1 : T1.Carrier → SemProp}
      {x1 : T1.Carrier} {x2 : T2.Carrier}
      {v1 v2 : Val} {Tp1 Tp2 : SemTy prog}
      {sv1 : SemVal Tp1} {sv2 : SemVal Tp2} {c1 c2 : CVal},
      convTupleEta fuel prog tyEnv env fields ix (n + 2) v1 v2 = .ok true →
      EvalValListSem prog Δ lvl ρ env sEnv →
      EvalValSem prog Δ lvl ρ v1 Tp1 sv1 c1 →
      BaseValEquiv prog Tp1 (SemTy.ofSorted (SortedCode.mkTuple n
        vTFull)) sv1 pVal1 →
      EvalValSem prog Δ lvl ρ v2 Tp2 sv2 c2 →
      BaseValEquiv prog Tp2 (SemTy.ofSorted (SortedCode.mkTuple n
        vTFull)) sv2 pVal2 →
      TupleTailSlice vTFull pVal1.down.down.down ix vT1 x1 →
      TupleTailSlice vTFull pVal2.down.down.down ix vT2 x2 →
      TailEq0 vT1 vT2 →
      SEvalTupleTail prog Δ sEnv fields vT1 P1 →
      TailValEq0 vT1 vT2 x1 x2 by
    intro vT2 P1 x1 x2 v1 v2 Tp1 Tp2 sv1 sv2 c1 c2
    exact hMain fields.length rfl
  intro len
  induction len with
  | zero =>
    intro env sEnv fields hLen ix T1 T2 vT1 vT2 P1 x1 x2 v1 v2 Tp1 Tp2
      sv1 sv2 c1 c2 _ _ _ _ _ _ _ _ _ hTail
    cases hTail <;> simp at hLen
  | succ len' ihLen =>
    intro env sEnv fields hLen ix T1 T2 vT1 vT2 P1 x1 x2 v1 v2 Tp1 Tp2
      sv1 sv2 c1 c2 hConv hEnvL hV1 hBp1 hV2 hBp2 hSlice1 hSlice2 hTailEq hTail
    cases hTail with
    | @last _ f Tf svf cF A hF hTf hVf =>
      cases vT2 with
      | last vA2 =>
        unfold convTupleEta at hConv; dsimp only at hConv
        obtain ⟨fTy, hFEv, h1⟩ := except_bind_ok hConv
        obtain ⟨baseF, hBF, h2⟩ := except_bind_ok h1
        obtain ⟨l, hProjL, h3⟩ := except_bind_ok h2
        obtain ⟨r, hProjR, h4⟩ := except_bind_ok h3
        obtain ⟨ok, hFieldC, hRest⟩ := except_bind_ok h4
        cases ok
        · simp at hRest
        · have hEvFTy := eval_sound_sem hDefValid hFEv hEnvL
            ⟨_, _, hF, hTf, hVf⟩
          obtain ⟨_, _, hEvBF⟩ := baseOfVal_sound_sem hEvFTy
            (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hBF
          obtain ⟨hIx1, _, cl, _, _, _, hL⟩ :=
            tupleProjVal_sound_sem hV1 hBp1 hProjL
          obtain ⟨hIx2, _, cr, _, _, _, hR⟩ :=
            tupleProjVal_sound_sem hV2 hBp2 hProjR
          obtain ⟨hTy1, hVal1⟩ := tupleTailSlice_step_last hSlice1 hIx1
          obtain ⟨hTy2, hVal2⟩ := tupleTailSlice_step_last hSlice2 hIx2
          have hL' := evalValSem_cast_heq hTy1 hVal1 hL
          have hR' := evalValSem_cast_heq hTy2 hVal2 hR
          have hHeadEq : BaseEq0 A.2.baseView vA2 := hTailEq
          have hTy12 : SemTyEquiv
              (SemTy.ofSorted (.s0 ⟨_, .base A.2.baseView⟩))
              (SemTy.ofSorted (.s0 ⟨_, .base vA2⟩)) :=
            baseEq0_to_eq0 hHeadEq
          have hSym := SemTyEquiv.symm hTy12
          let rx := hSym.transport ⟨⟨⟨x2⟩⟩⟩
          have hRx : SemValEquiv (SemTy.ofSorted (.s0 ⟨_, .base vA2⟩))
              (SemTy.ofSorted (.s0 ⟨_, .base A.2.baseView⟩))
              ⟨⟨⟨x2⟩⟩⟩ rx := hSym.transport_spec _
          have hR'' := hR'.cast hSym hRx
          have hRes := ih.val (Nat.lt_succ_self _) hDefValid hEnv hFieldC
            (Or.inr (.sort hEvBF (SortedCode.unpack_pack _))) hL' hR''
          exact semValEquiv_to_baseValEq0 hHeadEq
            (SemValEquiv.trans (SemTyEquiv.refl _) hTy12 hRes
              (SemValEquiv.symm hSym hRx))
    | @cons _ f f2 rest Tf svf cF A R vR PR hF hTf hVf hRest =>
      cases vT2 with
      | cons vA2 vR2 =>
        unfold convTupleEta at hConv; dsimp only at hConv
        obtain ⟨fTy, hFEv, h1⟩ := except_bind_ok hConv
        obtain ⟨baseF, hBF, h2⟩ := except_bind_ok h1
        obtain ⟨l, hProjL, h3⟩ := except_bind_ok h2
        obtain ⟨r, hProjR, h4⟩ := except_bind_ok h3
        obtain ⟨ok, hFieldC, hTailC⟩ := except_bind_ok h4
        cases ok
        · cases hTailC
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hTailC
          have hEvFTy := eval_sound_sem hDefValid hFEv hEnvL
            ⟨_, _, hF, hTf, hVf⟩
          obtain ⟨_, _, hEvBF⟩ := baseOfVal_sound_sem hEvFTy
            (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hBF
          obtain ⟨hIx1, _, cl, _, _, _, hL⟩ :=
            tupleProjVal_sound_sem hV1 hBp1 hProjL
          obtain ⟨hIx2, _, cr, _, _, _, hR⟩ :=
            tupleProjVal_sound_sem hV2 hBp2 hProjR
          obtain ⟨hTy1, hVal1, hNext1⟩ :=
            tupleTailSlice_step_cons hSlice1 hIx1
          obtain ⟨hTy2, hVal2, hNext2⟩ :=
            tupleTailSlice_step_cons hSlice2 hIx2
          have hL' := evalValSem_cast_heq hTy1 hVal1 hL
          have hR' := evalValSem_cast_heq hTy2 hVal2 hR
          have hHeadEq : BaseEq0 A.2.baseView vA2 := hTailEq.1
          have hTy12 : SemTyEquiv
              (SemTy.ofSorted (.s0 ⟨_, .base A.2.baseView⟩))
              (SemTy.ofSorted (.s0 ⟨_, .base vA2⟩)) :=
            baseEq0_to_eq0 hHeadEq
          have hSym := SemTyEquiv.symm hTy12
          let rx := hSym.transport ⟨⟨⟨x2.1⟩⟩⟩
          have hRx : SemValEquiv (SemTy.ofSorted (.s0 ⟨_, .base vA2⟩))
              (SemTy.ofSorted (.s0 ⟨_, .base A.2.baseView⟩))
              ⟨⟨⟨x2.1⟩⟩⟩ rx := hSym.transport_spec _
          have hR'' := hR'.cast hSym hRx
          have hRes := ih.val (Nat.lt_succ_self _) hDefValid hEnv hFieldC
            (Or.inr (.sort hEvBF (SortedCode.unpack_pack _))) hL' hR''
          have hBV := semValEquiv_to_baseValEq0 hHeadEq
            (SemValEquiv.trans (SemTyEquiv.refl _) hTy12 hRes
              (SemValEquiv.symm hSym hRx))
          have hRel1 : A.baseOf.1.valRel cl x1.1 := hL'.toEvalVal.2
          obtain ⟨_, _, hRawL', hTL', hVL'⟩ := hL'
          have hEnvL' := EvalValListSem.cons hRawL' hTL' hVL' hRel1 hEnvL
          exact ⟨hBV, ihLen (by simpa using hLen) hTailC hEnvL' hV1 hBp1
            hV2 hBp2 hNext1 hNext2 (hTailEq.2 x1.1 x2.1 hBV)
            (hRest x1.1 cl hRel1)⟩

private theorem convValList_sound_of {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (ih : ConvFuelHyp (fuel + 1) prog Δ)
    (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {n : Nat} {T1 T2 : TupleSem}
    {vT1 : TupleTail0 prog n T1} {vT2 : TupleTail0 prog n T2}
    {es1 es2 : List Val} {x1 : T1.Carrier} {x2 : T2.Carrier}
    {cs1 cs2 : List CVal}
    (hConv : convValList fuel prog tyEnv es1 es2 = .ok true)
    (hTEq : TailEq0 vT1 vT2)
    (hEl1 : EvalValTupleElems prog Δ lvl ρ vT1 es1 x1 cs1)
    (hEl2 : EvalValTupleElems prog Δ lvl ρ vT2 es2 x2 cs2) :
    TailValEq0 vT1 vT2 x1 x2 := by
  cases hEl1 with
  | @last _ vA1 e1 Te1 sve1 a1 ca1 hE1 hTe1 hVe1 =>
    cases hEl2 with
    | @last _ vA2 e2 Te2 sve2 a2 ca2 hE2 hTe2 hVe2 =>
      unfold convValList at hConv
      obtain ⟨ok, hC, hRest⟩ := except_bind_ok hConv
      cases ok
      · cases hRest
      · have hBaseEq : BaseEq0 vA1 vA2 := hTEq
        have hTy12 : SemTyEquiv (SemTy.ofSorted (.s0 ⟨_, .base vA1⟩))
            (SemTy.ofSorted (.s0 ⟨_, .base vA2⟩)) :=
          baseEq0_to_eq0 hBaseEq
        have hEv1 : EvalValSem prog Δ lvl ρ e1
            (SemTy.ofSorted (.s0 ⟨_, .base vA1⟩)) a1 ca1 :=
          ⟨_, _, hE1, hTe1, hVe1⟩
        have hEv2 : EvalValSem prog Δ lvl ρ e2
            (SemTy.ofSorted (.s0 ⟨_, .base vA1⟩))
            ((SemTyEquiv.symm hTy12).transport a2) ca2 :=
          ⟨_, _, hE2, SemTyEquiv.trans hTe2 (SemTyEquiv.symm hTy12),
            SemValEquiv.trans hTe2 (SemTyEquiv.symm hTy12) hVe2
              ((SemTyEquiv.symm hTy12).transport_spec _)⟩
        have hEq := ih.val (Nat.lt_succ_self _) hDefValid hEnv hC (Or.inl rfl)
          hEv1 hEv2
        have hEq' : SemValEquiv (SemTy.ofSorted (.s0 ⟨_, .base vA1⟩))
            (SemTy.ofSorted (.s0 ⟨_, .base vA2⟩)) a1 a2 :=
          SemValEquiv.trans (SemTyEquiv.refl _) hTy12 hEq
            (SemValEquiv.symm (SemTyEquiv.symm hTy12)
              ((SemTyEquiv.symm hTy12).transport_spec _))
        exact semValEquiv_to_baseValEq0 hBaseEq hEq'
  | @cons _ _ vA1 R1 vR1 e1 rest1 Te1 sve1 a1 ca1 xRest1 csRest1
      hE1 hTe1 hVe1 hR1 =>
    cases hEl2 with
    | @cons _ _ vA2 R2 vR2 e2 rest2 Te2 sve2 a2 ca2 xRest2 csRest2
        hE2 hTe2 hVe2 hR2 =>
      unfold convValList at hConv
      obtain ⟨ok, hC, hRestC⟩ := except_bind_ok hConv
      cases ok
      · cases hRestC
      · have hBaseEq : BaseEq0 vA1 vA2 := hTEq.1
        have hTy12 : SemTyEquiv (SemTy.ofSorted (.s0 ⟨_, .base vA1⟩))
            (SemTy.ofSorted (.s0 ⟨_, .base vA2⟩)) :=
          baseEq0_to_eq0 hBaseEq
        have hEv1 : EvalValSem prog Δ lvl ρ e1
            (SemTy.ofSorted (.s0 ⟨_, .base vA1⟩)) a1 ca1 :=
          ⟨_, _, hE1, hTe1, hVe1⟩
        have hEv2 : EvalValSem prog Δ lvl ρ e2
            (SemTy.ofSorted (.s0 ⟨_, .base vA1⟩))
            ((SemTyEquiv.symm hTy12).transport a2) ca2 :=
          ⟨_, _, hE2, SemTyEquiv.trans hTe2 (SemTyEquiv.symm hTy12),
            SemValEquiv.trans hTe2 (SemTyEquiv.symm hTy12) hVe2
              ((SemTyEquiv.symm hTy12).transport_spec _)⟩
        have hEq := ih.val (Nat.lt_succ_self _) hDefValid hEnv hC (Or.inl rfl)
          hEv1 hEv2
        have hEq' : SemValEquiv (SemTy.ofSorted (.s0 ⟨_, .base vA1⟩))
            (SemTy.ofSorted (.s0 ⟨_, .base vA2⟩)) a1 a2 :=
          SemValEquiv.trans (SemTyEquiv.refl _) hTy12 hEq
            (SemValEquiv.symm (SemTyEquiv.symm hTy12)
              ((SemTyEquiv.symm hTy12).transport_spec _))
        have hBV := semValEquiv_to_baseValEq0 hBaseEq hEq'
        exact ⟨hBV, convValList_sound_of ih hDefValid hEnv hRestC
          (hTEq.2 a1.down.down.down a2.down.down.down hBV) hR1 hR2⟩

private theorem conv_prop_sound_step {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (ih : ConvFuelHyp fuel prog Δ)
    (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {v1 v2 : Val} {P1 P2 : SemProp} {c1 c2 : CVal}
    (hConv : conv fuel prog tyEnv .prop v1 v2 = .ok true)
    (hV1 : EvalValSem prog Δ lvl ρ v1 (SemTy.sortTy .prop)
      (SortedCode.prop P1).pack c1)
    (hV2 : EvalValSem prog Δ lvl ρ v2 (SemTy.sortTy .prop)
      (SortedCode.prop P2).pack c2) :
    EqProp P1 P2 := by
  cases fuel with
  | zero => simp [conv] at hConv
  | succ fuel' =>
    unfold conv at hConv
    simp only [isPropVal, except_bind_ok_eq, Bool.false_eq_true,
      ↓reduceIte] at hConv
    obtain ⟨ok1, hSub1, hSub2⟩ := except_bind_ok hConv
    cases ok1
    · cases hSub2
    · exact clauseSubset_pair_sound_of
        (ih.down (Nat.le_of_lt (Nat.lt_succ_self _))) hDefValid hEnv hSub1
        hSub2
        (.sort hV1 (SortedCode.unpack_pack _))
        (.sort hV2 (SortedCode.unpack_pack _))

set_option linter.constructorNameAsVariable false in
private theorem conv_sound_ty_step {fuel : Nat} {prog : CProgram} {Δ : DefTable
    prog}
    (ih : ConvFuelHyp fuel prog Δ)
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
    unfold conv at hConv
    simp only [isPropVal, except_bind_ok_eq, Bool.false_eq_true,
      ↓reduceIte] at hConv
    have hGeneral :
        (∀ p1 p2, isPropVal fuel' prog tyEnv v1 = .ok p1 →
          isPropVal fuel' prog tyEnv v2 = .ok p2 →
          (if (p1 && p2) = true then do
            let ok1 ← clauseSubset fuel' prog tyEnv v1 v2
            if !ok1 then .ok false else clauseSubset fuel' prog tyEnv v2 v1
          else if (p1 || p2) = true then .ok false
          else do
            let b1 ← baseOfVal v1
            let b2 ← baseOfVal v2
            let baseOk ← convBaseType fuel' prog tyEnv b1 b2
            if !baseOk then .ok false
            else do
              let fresh := Val.neu (.var tyEnv.length)
              let tyEnv' := b1 :: tyEnv
              let pr1 ← predOfVal fuel' prog v1 fresh
              let pr2 ← predOfVal fuel' prog v2 fresh
              conv fuel' prog tyEnv' .prop pr1 pr2) = .ok true →
          SemTyEquiv T1 T2) := by
      intro p1 p2 hp1 hp2 hRest
      by_cases hBoth : (p1 && p2) = true
      · simp only [hBoth, ↓reduceIte] at hRest
        obtain ⟨ok1, hSub1, hSub2⟩ := except_bind_ok hRest
        cases ok1
        · cases hSub2
        · have hp1t : p1 = true := (Bool.and_eq_true p1 p2).mp hBoth |>.1
          have hp2t : p2 = true := (Bool.and_eq_true p1 p2).mp hBoth |>.2
          subst hp1t; subst hp2t
          cases hT1 with
          | space2 => simp [isPropVal] at hp1
          | sort hV1 hEq1 =>
          cases hT2 with
          | space2 => simp [isPropVal] at hp2
          | sort hV2 hEq2 =>
          rename_i so1 q1 _ so2 q2 _
          have hToProp : ∀ {v : Val} {s : TySort} {q : SemVal (SemTy.sortTy s)}
              {c : CVal},
              isPropVal fuel' prog tyEnv v = .ok true →
              EvalValSem prog Δ lvl ρ v (SemTy.sortTy s) q c →
              ∃ P : SemProp, s = .prop ∧
                EvalTySem prog Δ lvl ρ v (.prop P) ∧
                SemTyEquiv (.prop P) (SemTy.ofSorted (SortedCode.unpack s q))
              := by
            intro v s q c hIsP hV
            cases v with
            | propTrue =>
              obtain ⟨rfl, hPEq⟩ := evalValSem_inv_sort_propTrue hV
              exact ⟨SemProp.propTrue, rfl,
                .sort hV (SemTyEquiv.symm hPEq), hPEq⟩
            | isTrue condV =>
              obtain ⟨rfl, b, hC, hPEq⟩ := evalValSem_inv_sort_isTrue hV
              exact ⟨SemProp.isTrue b, rfl,
                .sort hV (SemTyEquiv.symm hPEq), hPEq⟩
            | propAnd l qCl =>
              have hV' := hV
              obtain ⟨T0, sv0, hRaw, hT0, hV0⟩ := hV'
              cases hRaw with
              | ofProp _ _ =>
                exact False.elim
                  (not_isPropTy_sortTy s ⟨_, SemTyEquiv.symm hT0⟩)
              | propAndTrueLeft _ _ _ _ _ _ _ _
              | propAndVar1True _ _ _ _ _ _ _ _
              | propAndVar1 _ _ _ _ _ _ _ | propAnd _ _ _ _ _ _ _ =>
                have hs := SemTyEquiv.sortTy_eq hT0; subst hs
                have hq := (SemTy.sortTy_valEq_iff _ _ _).mp hV0; subst hq
                exact ⟨_, rfl, .sort hV (SortedCode.unpack_pack _),
                  SemTyEquiv.refl _⟩
            | neu n =>
              unfold isPropVal at hIsP
              obtain ⟨opt, hNT, hOk⟩ := except_bind_ok hIsP
              cases opt with
              | none => cases hOk
              | some outTy =>
                cases outTy with
                | prop =>
                  obtain ⟨_, _, hN, hT0, hV0⟩ :=
                    evalValSem_sort_to_neu (SemTyEquiv.refl _) hV
                  rcases neutralType_sound hDefValid hEnv hNT hN with
                    hPr | hS0 | hPropSem
                  · exact False.elim (not_isPropTy_sortTy s
                      (hPr.of_equiv hT0))
                  · cases hS0
                  · have hPEq := evalTySem_inv_base.2.2.2.2 hPropSem
                    change SemTyEquiv (SemTy.sortTy .prop) _ at hPEq
                    have hS := (SemTyEquiv.sortTy_eq
                      (SemTyEquiv.trans hPEq hT0)).symm
                    subst hS
                    cases hU : SortedCode.unpack .prop q with
                    | prop P =>
                      have hPack := SortedCode.pack_unpack .prop q
                      rw [hU] at hPack
                      have hEvPr := hV.cast (SemTyEquiv.refl _)
                        ((SemTy.sortTy_valEq_iff .prop _ _).mpr hPack.symm)
                      exact ⟨P, rfl, .sort hEvPr (SortedCode.unpack_pack _),
                        SemTyEquiv.refl _⟩
                | _ => simp at hOk
            | _ => simp [isPropVal] at hIsP
          obtain ⟨P1, rfl, hPT1, hPE1⟩ := hToProp hp1 hV1
          obtain ⟨P2, rfl, hPT2, hPE2⟩ := hToProp hp2 hV2
          have hEqP := clauseSubset_pair_sound_of
            (ih.down (Nat.le_of_lt (Nat.lt_succ_self _))) hDefValid hEnv hSub1
            hSub2
            hPT1 hPT2
          exact SemTyEquiv.trans (SemTyEquiv.symm hEq1)
            (SemTyEquiv.trans (SemTyEquiv.symm hPE1)
              (SemTyEquiv.trans ((SemTyEquiv.prop_iff_eqProp).mpr hEqP)
                (SemTyEquiv.trans hPE2 hEq2)))
      · simp only [hBoth, Bool.false_eq_true, ↓reduceIte] at hRest
        by_cases hOne : (p1 || p2) = true
        · simp only [hOne, ↓reduceIte] at hRest; cases hRest
        · simp only [hOne, Bool.false_eq_true, ↓reduceIte] at hRest
          obtain ⟨b1, hB1, h3⟩ := except_bind_ok hRest
          obtain ⟨b2, hB2, h4⟩ := except_bind_ok h3
          obtain ⟨bOk, hBaseConv, h5⟩ := except_bind_ok h4
          cases bOk
          · cases h5
          · obtain ⟨pr1, hP1, h6⟩ := except_bind_ok h5
            obtain ⟨pr2, hP2, hPredConv⟩ := except_bind_ok h6
            cases hT1 with
            | space2 => simp [baseOfVal] at hB1
            | sort hV1 hEq1 =>
            cases hT2 with
            | space2 => simp [baseOfVal] at hB2
            | sort hV2 hEq2 =>
            rename_i s1 q1 c1 s2 q2 c2
            by_cases hs : s1 = .s0 ∧ s2 = .s0
            · obtain ⟨rfl, rfl⟩ := hs
              have hU1 := SortedCode.pack_unpack .s0 q1
              have hU2 := SortedCode.pack_unpack .s0 q2
              cases hC1 : SortedCode.unpack .s0 q1 with
              | s0 A1 =>
                cases hC2 : SortedCode.unpack .s0 q2 with
                | s0 A2 =>
                  have hV1' := hV1.cast (SemTyEquiv.refl _)
                    (by rw [← hU1, hC1]; exact SemValEquiv.refl _ _)
                  have hV2' := hV2.cast (SemTyEquiv.refl _)
                    (by rw [← hU2, hC2]; exact SemValEquiv.refl _ _)
                  have hNon := conv_space0_nonPropEq0_of ih hDefValid hEnv
                    hB1 hB2 hBaseConv hP1 hP2 hPredConv hV1' hV2'
                  have hPack : q1 = q2 := by
                    rw [← hU1, hC1, ← hU2, hC2]
                    exact SortedCode.pack_eq_of_nonPropEq0 hNon
                  exact SemTyEquiv.trans (SemTyEquiv.symm hEq1)
                    (hPack ▸ hEq2)
            · by_cases hNeuB : (∃ bn1, b1 = .neu bn1) ∨ (∃ bn2, b2 = .neu bn2)
              · have hBothNeu : ∃ m1 m2 Tm1 Tm2 svm1 svm2 cm1 cm2,
                    EvalNeuSem prog Δ lvl ρ m1 Tm1 svm1 cm1 ∧
                    EvalNeuSem prog Δ lvl ρ m2 Tm2 svm2 cm2 ∧
                    ((s1 = .s0 ∧ SemTyEquiv Tm1 (SemTy.sortTy .s0)) ∨
                      (SemTyEquiv Tm1 (SemTy.sortTy s1) ∧
                        SemValEquiv Tm1 (SemTy.sortTy s1) svm1 q1)) ∧
                    ((s2 = .s0 ∧ SemTyEquiv Tm2 (SemTy.sortTy .s0)) ∨
                      (SemTyEquiv Tm2 (SemTy.sortTy s2) ∧
                        SemValEquiv Tm2 (SemTy.sortTy s2) svm2 q2)) ∧
                    (∃ f''', fuel' = f''' + 2 ∧
                      convNeutral f''' prog tyEnv m1 m2 =
                        .ok (some (.space 0))) := by
                  cases fuel' with
                  | zero => simp [convBaseType] at hBaseConv
                  | succ f'' =>
                    rcases hNeuB with ⟨bn1, rfl⟩ | ⟨bn2, rfl⟩
                    · cases b2 with
                      | neu bn2 =>
                        unfold convBaseType at hBaseConv
                        obtain ⟨opt, hNC, hIs⟩ := except_bind_ok hBaseConv
                        cases opt with
                        | none => cases hIs
                        | some _ =>
                          obtain ⟨m1, Tm1, svm1, cm1, hEqB1, hN1, hOr1⟩ :=
                            baseOfVal_neu_inv hV1 hB1
                          obtain ⟨m2, Tm2, svm2, cm2, hEqB2, hN2, hOr2⟩ :=
                            baseOfVal_neu_inv hV2 hB2
                          subst hEqB1; subst hEqB2
                          cases f'' with
                          | zero => simp [convNeutral] at hNC
                          | succ f''' =>
                            unfold convNeutral at hNC
                            obtain ⟨opt', hNC', hRest'⟩ := except_bind_ok hNC
                            cases opt' with
                            | none => cases hRest'
                            | some ty =>
                              cases ty with
                              | space l =>
                                cases l with
                                | zero =>
                                  exact ⟨m1, m2, Tm1, Tm2, svm1, svm2, cm1,
                                    cm2, hN1, hN2, hOr1, hOr2, f''', rfl, hNC'⟩
                                | succ _ => cases hRest'
                              | _ => cases hRest'
                      | _ => simp [convBaseType] at hBaseConv
                    · cases b1 with
                      | neu bn1 =>
                        unfold convBaseType at hBaseConv
                        obtain ⟨opt, hNC, hIs⟩ := except_bind_ok hBaseConv
                        cases opt with
                        | none => cases hIs
                        | some _ =>
                          obtain ⟨m1, Tm1, svm1, cm1, hEqB1, hN1, hOr1⟩ :=
                            baseOfVal_neu_inv hV1 hB1
                          obtain ⟨m2, Tm2, svm2, cm2, hEqB2, hN2, hOr2⟩ :=
                            baseOfVal_neu_inv hV2 hB2
                          subst hEqB1; subst hEqB2
                          cases f'' with
                          | zero => simp [convNeutral] at hNC
                          | succ f''' =>
                            unfold convNeutral at hNC
                            obtain ⟨opt', hNC', hRest'⟩ := except_bind_ok hNC
                            cases opt' with
                            | none => cases hRest'
                            | some ty =>
                              cases ty with
                              | space l =>
                                cases l with
                                | zero =>
                                  exact ⟨m1, m2, Tm1, Tm2, svm1, svm2, cm1,
                                    cm2, hN1, hN2, hOr1, hOr2, f''', rfl, hNC'⟩
                                | succ _ => cases hRest'
                              | _ => cases hRest'
                      | _ => simp [convBaseType] at hBaseConv
                obtain ⟨m1, m2, Tm1, Tm2, svm1, svm2, cm1, cm2, hN1, hN2,
                    hOr1, hOr2, f''', rfl, hNC'⟩ := hBothNeu
                rcases ih.neu (by omega) hDefValid hEnv hNC' hN1 hN2 with
                  hPr | ⟨hTmEq, hSmEq, _⟩
                · rcases hOr1 with ⟨_, hTm1⟩ | ⟨hTm1, _⟩
                  · exact False.elim (not_isPropTy_sortTy .s0
                      (hPr.of_equiv hTm1))
                  · exact False.elim (not_isPropTy_sortTy s1
                      (hPr.of_equiv hTm1))
                · rcases hOr1 with ⟨rfl, hTm1⟩ | ⟨hTm1, hVm1⟩ <;>
                  rcases hOr2 with ⟨rfl, hTm2⟩ | ⟨hTm2, hVm2⟩
                  · exact False.elim (hs ⟨rfl, rfl⟩)
                  · have hs2 : s2 = .s0 :=
                      (SemTyEquiv.sortTy_eq (SemTyEquiv.trans
                        (SemTyEquiv.symm hTm1)
                        (SemTyEquiv.trans hTmEq hTm2))).symm
                    exact False.elim (hs ⟨rfl, hs2⟩)
                  · have hs1 : s1 = .s0 :=
                      (SemTyEquiv.sortTy_eq (SemTyEquiv.trans
                        (SemTyEquiv.symm hTm2)
                        (SemTyEquiv.trans (SemTyEquiv.symm hTmEq) hTm1))).symm
                    exact False.elim (hs ⟨hs1, rfl⟩)
                  · have hs12 := SemTyEquiv.sortTy_eq
                      (SemTyEquiv.trans (SemTyEquiv.symm hTm1)
                        (SemTyEquiv.trans hTmEq hTm2))
                    subst hs12
                    have hqEq0 : SemValEquiv (SemTy.sortTy s1)
                        (SemTy.sortTy s1) q1 q2 :=
                      SemValEquiv.trans
                        (SemTyEquiv.trans (SemTyEquiv.symm hTm1) hTmEq) hTm2
                        (SemValEquiv.trans (SemTyEquiv.symm hTm1) hTmEq
                          (SemValEquiv.symm hTm1 hVm1) hSmEq)
                        hVm2
                    have hqEq : q1 = q2 :=
                      (SemTy.sortTy_valEq_iff s1 q1 q2).mp hqEq0
                    subst hqEq
                    exact SemTyEquiv.trans (SemTyEquiv.symm hEq1) hEq2
              · have hNotNeu1 : ¬ ∃ bn1, b1 = .neu bn1 :=
                  fun h => hNeuB (Or.inl h)
                have hNotNeu2 : ¬ ∃ bn2, b2 = .neu bn2 :=
                  fun h => hNeuB (Or.inr h)
                have hNonNeuKind : ∀ {v : Val} {s : TySort}
                    {q : SemVal (SemTy.sortTy s)} {c : CVal} {b : Val},
                    s ≠ .s0 →
                    (¬ ∃ bn, b = .neu bn) →
                    EvalValSem prog Δ lvl ρ v (SemTy.sortTy s) q c →
                    baseOfVal v = .ok b →
                    b = v ∧ ((∃ k m d cl, v = .pi k m d cl) ∨
                      (∃ d t, v = .liftTy d t)) := by
                  intro v s q c b hNe0 hNoNeu hV hB
                  cases v with
                  | pi k m d cl =>
                    simp only [baseOfVal, Except.ok.injEq] at hB
                    exact ⟨hB.symm, Or.inl ⟨k, m, d, cl, rfl⟩⟩
                  | liftTy d t =>
                    simp only [baseOfVal, Except.ok.injEq] at hB
                    exact ⟨hB.symm, Or.inr ⟨d, t, rfl⟩⟩
                  | neu n =>
                    cases n with
                    | baseOf _ =>
                      simp only [baseOfVal, Except.ok.injEq] at hB
                      exact False.elim (hNoNeu ⟨_, hB.symm⟩)
                    | var _ | defRef _ | app _ _ | primBin _ _ _ _
                    | unitRec _ _ _ | boolRec _ _ _ _ | neverRec _ _
                    | trapAbort _ _ | tupleProj _ _ _ | predOf _ _
                    | unrefine _ | proofOf _ | lower _ | falseElim _
                    | divUnchecked _ _ _ _ _ _ =>
                      simp only [baseOfVal, Except.ok.injEq] at hB
                      exact False.elim (hNoNeu ⟨_, hB.symm⟩)
                  | intTy _ | boolTy | unitTy | neverTy | tupleTy _ _ _
                  | refineTy _ _ =>
                    obtain ⟨_, _, hRaw, hT0, _⟩ := hV
                    cases hRaw with
                    | ofProp _ _ =>
                      exact False.elim (not_isPropTy_sortTy s
                        ⟨_, SemTyEquiv.symm hT0⟩)
                    | _ =>
                      exact False.elim (hNe0 (SemTyEquiv.sortTy_eq hT0).symm)
                  | capRef _ =>
                    exact False.elim (evalValSem_not_capRef
                      (not_isPropTy_sortTy s) hV)
                  | space _ | cap | unitLit | boolLit _ | lam _ | intLit _
                  | tupleLit _ | refineMk _ _ | lift _ | prop | propTrue
                  | propAnd _ _ | isTrue _ | trueIntro =>
                    simp [baseOfVal] at hB
                have hPredTrivS0 : ∀ {vA bA prA : Val} {A : Space0Ty prog}
                    {qA : SemVal (SemTy.sortTy .s0)} {cA : CVal},
                    EvalValSem prog Δ lvl ρ vA (SemTy.sortTy .s0) qA cA →
                    SemValEquiv (SemTy.sortTy .s0) (SemTy.sortTy .s0)
                      qA (SortedCode.s0 A).pack →
                    baseOfVal vA = .ok bA →
                    predOfVal fuel' prog vA (.neu (.var tyEnv.length)) =
                      .ok prA →
                    conv fuel' prog (b1 :: tyEnv) .prop prA .propTrue =
                      .ok true →
                    EvalTySem prog Δ lvl ρ b1
                      (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) →
                    SemTyEquiv (SemTy.ofSorted (.s0 A))
                      (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) := by
                  intro vA bA prA A qA cA hVA hqA hBA hPA hPC hB1Valid
                  have hNon : NonPropEq0 A A.baseOf := by
                    refine nonPropEq0_of_base_pred A A.baseOf
                      ((propsBase0 A.2.baseView).refl) (fun x1 _ _ => ?_)
                    let y1 : SemVal (SemTy.ofSorted
                        (SortedCode.s0 A).mkBaseOf) := ⟨⟨⟨x1⟩⟩⟩
                    obtain ⟨cy1, hRelY1⟩ :=
                      (SemTy.ofSorted
                        (SortedCode.s0 A).mkBaseOf).toSemType.realized y1
                    obtain ⟨cPr1, hCPred1, _⟩ :=
                      space0_valRel_elim ((hVA.cast (SemTyEquiv.refl _)
                        hqA).toEvalVal.2) hRelY1
                    let eY : SemEntry prog :=
                      ⟨SemTy.ofSorted (SortedCode.s0 A).mkBaseOf, y1, cy1,
                        hRelY1⟩
                    have hEnv' := hEnv.push (e := eY) (Or.inr hB1Valid)
                    have hFresh : EvalValSem prog Δ (lvl + 1)
                        (updateAssign ρ lvl eY) (.neu (.var tyEnv.length))
                        (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) y1 cy1 :=
                      by rw [hEnv.1]; exact EvalValSem.freshVar eY
                    have hEvPr1 := predOfVal_sound_sem hDefValid hPA
                      (hVA.monoAssign (AssignExt.updateAssign lvl ρ eY))
                      (SemTyEquiv.refl _) hqA hFresh (SemTyEquiv.refl _)
                      (SemValEquiv.refl _ _) hCPred1
                    have hEvTrue : EvalValSem prog Δ (lvl + 1)
                        (updateAssign ρ lvl eY) .propTrue
                        (SemTy.sortTy .prop)
                        (SortedCode.prop SemProp.propTrue).pack .propTrue :=
                      EvalValSem.ofRaw .propTrue
                    exact ih.prop (Nat.lt_succ_self _) hDefValid hEnv' hPC
                      hEvPr1 hEvTrue
                  exact hNon.2.2
                by_cases h01 : s1 = .s0
                · subst h01
                  have hNe2 : s2 ≠ .s0 := fun h => hs ⟨rfl, h⟩
                  obtain ⟨rfl, hKind2⟩ := hNonNeuKind hNe2 hNotNeu2 hV2 hB2
                  have hPr2 : pr2 = .propTrue := by
                    rcases hKind2 with ⟨k, m, d, cl, rfl⟩ | ⟨d, t, rfl⟩
                    · cases fuel' with
                      | zero => simp [predOfVal] at hP2
                      | succ _ =>
                        simp only [predOfVal, Except.ok.injEq] at hP2
                        exact hP2.symm
                    · cases fuel' with
                      | zero => simp [predOfVal] at hP2
                      | succ _ =>
                        simp only [predOfVal, Except.ok.injEq] at hP2
                        exact hP2.symm
                  subst hPr2
                  have hPack1 := SortedCode.pack_unpack .s0 q1
                  cases hU1 : SortedCode.unpack .s0 q1 with
                  | s0 A1 =>
                    have hq1' : SemValEquiv (SemTy.sortTy .s0)
                        (SemTy.sortTy .s0) q1 (SortedCode.s0 A1).pack := by
                      rw [← hPack1, hU1]; exact SemValEquiv.refl _ _
                    obtain ⟨bc1, _, hEvB1⟩ := baseOfVal_sound_sem hV1
                      (SemTyEquiv.refl _) hq1' hB1
                    have hBaseEq :=
                      (ih.base (Nat.lt_succ_self _) hDefValid hEnv hBaseConv
                        (baseOfVal_not_tupleFalse _ hB1)
                        (fun _ _ _ h => by
                          rcases hKind2 with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                            cases h)
                        hEvB1 hV2).1
                    have hRefl1 := hPredTrivS0 hV1 hq1' hB1 hP1 hPredConv
                      (.sort hEvB1 (SortedCode.unpack_pack _))
                    exact SemTyEquiv.trans (SemTyEquiv.symm hEq1)
                      (SemTyEquiv.trans
                        (by
                          have hL : SemTy.ofSorted
                              (SortedCode.unpack .s0 q1) =
                              SemTy.ofSorted (.s0 A1) :=
                            congrArg SemTy.ofSorted hU1
                          rw [hL]; exact hRefl1)
                        (SemTyEquiv.trans
                          (SemTyEquiv.symm (SortedCode.unpack_pack _))
                          (SemTyEquiv.trans hBaseEq hEq2)))
                · obtain ⟨rfl, hKind1⟩ := hNonNeuKind h01 hNotNeu1 hV1 hB1
                  by_cases h02 : s2 = .s0
                  · subst h02
                    have hPr1 : pr1 = .propTrue := by
                      rcases hKind1 with ⟨k, m, d, cl, rfl⟩ | ⟨d, t, rfl⟩
                      · cases fuel' with
                        | zero => simp [predOfVal] at hP1
                        | succ _ =>
                          simp only [predOfVal, Except.ok.injEq] at hP1
                          exact hP1.symm
                      · cases fuel' with
                        | zero => simp [predOfVal] at hP1
                        | succ _ =>
                          simp only [predOfVal, Except.ok.injEq] at hP1
                          exact hP1.symm
                    subst hPr1
                    have hPack2 := SortedCode.pack_unpack .s0 q2
                    cases hU2 : SortedCode.unpack .s0 q2 with
                    | s0 A2 =>
                      have hq2' : SemValEquiv (SemTy.sortTy .s0)
                          (SemTy.sortTy .s0) q2 (SortedCode.s0 A2).pack := by
                        rw [← hPack2, hU2]; exact SemValEquiv.refl _ _
                      obtain ⟨bc2, _, hEvB2⟩ := baseOfVal_sound_sem hV2
                        (SemTyEquiv.refl _) hq2' hB2
                      have hBaseEq :=
                        (ih.base (Nat.lt_succ_self _) hDefValid hEnv hBaseConv
                          (fun _ _ _ h => by
                            rcases hKind1 with
                              ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                              cases h)
                          (baseOfVal_not_tupleFalse _ hB2) hV1 hEvB2).1
                      have hPropSwap : ∀ (pB : Val),
                          conv fuel' prog (b1 :: tyEnv) .prop .propTrue pB =
                            .ok true →
                          conv fuel' prog (b1 :: tyEnv) .prop pB .propTrue =
                            .ok true := by
                        intro pB hC
                        cases fuel' with
                        | zero => simp [conv] at hC
                        | succ f'' =>
                          unfold conv at hC ⊢
                          simp only [isPropVal, except_bind_ok_eq,
                            Bool.false_eq_true, ↓reduceIte] at hC ⊢
                          obtain ⟨ok1, h1', h2'⟩ := except_bind_ok hC
                          cases ok1
                          · cases h2'
                          · simp only [Bool.not_true, Bool.false_eq_true,
                              ↓reduceIte] at h2'
                            rw [h2', except_bind_ok_eq]
                            simp only [Bool.not_true, Bool.false_eq_true,
                              ↓reduceIte]
                            exact h1'
                      have hBaseEq' := SemTyEquiv.trans hBaseEq
                        (SortedCode.unpack_pack _)
                      have hB1Valid : EvalTySem prog Δ lvl ρ b1
                          (SemTy.ofSorted (SortedCode.s0 A2).mkBaseOf) :=
                        .sort hV1 hBaseEq'
                      have hRefl2 := hPredTrivS0 hV2 hq2' hB2 hP2
                        (hPropSwap pr2 hPredConv) hB1Valid
                      exact SemTyEquiv.trans (SemTyEquiv.symm hEq1)
                        (SemTyEquiv.trans hBaseEq'
                          (SemTyEquiv.trans (SemTyEquiv.symm
                            (by
                              have hL : SemTy.ofSorted
                                  (SortedCode.unpack .s0 q2) =
                                  SemTy.ofSorted (.s0 A2) :=
                                congrArg SemTy.ofSorted hU2
                              rw [hL]; exact hRefl2)) hEq2))
                  · obtain ⟨rfl, hKind2⟩ := hNonNeuKind h02 hNotNeu2 hV2 hB2
                    have hBaseEq :=
                      (ih.base (Nat.lt_succ_self _) hDefValid hEnv hBaseConv
                        (fun _ _ _ h => by
                          rcases hKind1 with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                            cases h)
                        (fun _ _ _ h => by
                          rcases hKind2 with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                            cases h)
                        hV1 hV2).1
                    exact SemTyEquiv.trans (SemTyEquiv.symm hEq1)
                      (SemTyEquiv.trans hBaseEq hEq2)
    cases v1 with
    | space n1 =>
      cases v2 with
      | space n2 =>
        simp only [Except.ok.injEq, beq_iff_eq] at hConv; subst hConv
        rcases evalTySem_inv_space hT1 with ⟨h1, hE1⟩ | ⟨h1, hE1⟩ | ⟨h1,
          hE1⟩ <;>
        rcases evalTySem_inv_space hT2 with ⟨h2, hE2⟩ | ⟨h2, hE2⟩ | ⟨h2,
          hE2⟩ <;>
          first | exact SemTyEquiv.trans (SemTyEquiv.symm hE1) hE2 | omega
      | _ =>
        obtain ⟨p1, hp1, h1⟩ := except_bind_ok hConv
        obtain ⟨p2, hp2, h2⟩ := except_bind_ok h1
        exact hGeneral p1 p2 hp1 hp2 h2
    | prop =>
      cases v2 with
      | prop =>
        exact SemTyEquiv.trans (SemTyEquiv.symm (evalTySem_inv_base.2.2.2.2
          hT1))
          (evalTySem_inv_base.2.2.2.2 hT2)
      | _ =>
        obtain ⟨p1, hp1, h1⟩ := except_bind_ok hConv
        obtain ⟨p2, hp2, h2⟩ := except_bind_ok h1
        exact hGeneral p1 p2 hp1 hp2 h2
    | cap => exact False.elim (evalTySem_not_nonTy (Or.inl rfl) hT1)
    | capRef id =>
      exact False.elim (evalTySem_not_nonTy (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨id, rfl⟩)))) hT1)
    | _ =>
      obtain ⟨p1, hp1, h1⟩ := except_bind_ok hConv
      obtain ⟨p2, hp2, h2⟩ := except_bind_ok h1
      exact hGeneral p1 p2 hp1 hp2 h2

set_option linter.constructorNameAsVariable false in
private theorem convBaseType_sound_step {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (ih : ConvFuelHyp fuel prog Δ)
    (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {b1 b2 : Val} {s1 s2 : TySort}
    {q1 : SemVal (SemTy.sortTy s1)} {q2 : SemVal (SemTy.sortTy s2)}
    {c1 c2 : CVal}
    (hConv : convBaseType fuel prog tyEnv b1 b2 = .ok true)
    (hBo1 : ∀ bo env fs, b1 = .tupleTy bo env fs → bo = true)
    (hBo2 : ∀ bo env fs, b2 = .tupleTy bo env fs → bo = true)
    (hV1 : EvalValSem prog Δ lvl ρ b1 (SemTy.sortTy s1) q1 c1)
    (hV2 : EvalValSem prog Δ lvl ρ b2 (SemTy.sortTy s2) q2 c2) :
    BaseTypeSemEq s1 q1 s2 q2 := by
  cases fuel with
  | zero => simp [convBaseType] at hConv
  | succ fuel' =>
    cases b1 with
    | intTy t1 =>
      cases b2 with
      | intTy t2 =>
        simp only [convBaseType, Except.ok.injEq, beq_iff_eq] at hConv
        subst hConv
        have hE1 := evalTySem_inv_base.1 t1 (evalValSem_to_sort_ty hV1)
        have hE2 := evalTySem_inv_base.1 t1 (evalValSem_to_sort_ty hV2)
        have hS1 : s1 = .s0 := by
          obtain ⟨_, _, hRaw1, hT1, _⟩ := hV1
          cases hRaw1 with
          | ofProp _ _ =>
            exact False.elim (not_isPropTy_sortTy s1
              ⟨_, SemTyEquiv.symm hT1⟩)
          | intTy _ => exact (SemTyEquiv.sortTy_eq hT1).symm
        have hS2 : s2 = .s0 := by
          obtain ⟨_, _, hRaw2, hT2, _⟩ := hV2
          cases hRaw2 with
          | ofProp _ _ =>
            exact False.elim (not_isPropTy_sortTy s2
              ⟨_, SemTyEquiv.symm hT2⟩)
          | intTy _ => exact (SemTyEquiv.sortTy_eq hT2).symm
        subst hS1; subst hS2
        have hEq := SemTyEquiv.trans (SemTyEquiv.symm hE1) hE2
        have hU1 := SortedCode.pack_unpack .s0 q1
        have hU2 := SortedCode.pack_unpack .s0 q2
        refine ⟨hEq, ?_⟩
        cases hC1 : SortedCode.unpack .s0 q1 with
        | s0 B1 =>
          cases hC2 : SortedCode.unpack .s0 q2 with
          | s0 B2 =>
            have hEq1 : SemTyEquiv (SemTy.ofSorted (.s0 B1))
                (SemTy.int t1) := by
              rw [← hC1]; exact SemTyEquiv.symm hE1
            have hEq2 : SemTyEquiv (SemTy.ofSorted (.s0 B2))
                (SemTy.int t1) := by
              rw [← hC2]; exact SemTyEquiv.symm hE2
            have hB1 : BaseEq0 B1.2.baseView (.int t1) :=
              (nonPropEq0_of_notProp
                (fun hp => not_isPropTy_int t1 (hp.of_equiv hEq1))
                (not_isPropTy_int t1) hEq1).1
            have hB2 : BaseEq0 (.int t1) B2.2.baseView :=
              ((nonPropEq0_of_notProp
                (fun hp => not_isPropTy_int t1 (hp.of_equiv hEq2))
                (not_isPropTy_int t1) hEq2).1 |>
                (propsBase0 B2.2.baseView).symm (.int t1))
            dsimp only [BaseTypeSemEq]; rw [hC1, hC2]
            exact (propsBase0 B1.2.baseView).trans (.int t1) B2.2.baseView
              hB1 hB2
      | _ => simp [convBaseType] at hConv
    | unitTy =>
      cases b2 with
      | unitTy =>
        have hE1 := evalTySem_inv_base.2.1 (evalValSem_to_sort_ty hV1)
        have hE2 := evalTySem_inv_base.2.1 (evalValSem_to_sort_ty hV2)
        have hS1 : s1 = .s0 := by
          obtain ⟨_, _, hRaw1, hT1, _⟩ := hV1
          cases hRaw1 with
          | ofProp _ _ =>
            exact False.elim (not_isPropTy_sortTy s1
              ⟨_, SemTyEquiv.symm hT1⟩)
          | unitTy => exact (SemTyEquiv.sortTy_eq hT1).symm
        have hS2 : s2 = .s0 := by
          obtain ⟨_, _, hRaw2, hT2, _⟩ := hV2
          cases hRaw2 with
          | ofProp _ _ =>
            exact False.elim (not_isPropTy_sortTy s2
              ⟨_, SemTyEquiv.symm hT2⟩)
          | unitTy => exact (SemTyEquiv.sortTy_eq hT2).symm
        subst hS1; subst hS2
        refine ⟨SemTyEquiv.trans (SemTyEquiv.symm hE1) hE2, ?_⟩
        cases hC1 : SortedCode.unpack .s0 q1 with
        | s0 B1 =>
          cases hC2 : SortedCode.unpack .s0 q2 with
          | s0 B2 =>
            have hEq1 : SemTyEquiv (SemTy.ofSorted (.s0 B1)) SemTy.unit :=
              by rw [← hC1]; exact SemTyEquiv.symm hE1
            have hEq2 : SemTyEquiv (SemTy.ofSorted (.s0 B2)) SemTy.unit :=
              by rw [← hC2]; exact SemTyEquiv.symm hE2
            have hB1 : BaseEq0 B1.2.baseView .unit :=
              (nonPropEq0_of_notProp
                (fun hp => not_isPropTy_unit (hp.of_equiv hEq1))
                not_isPropTy_unit hEq1).1
            have hB2 : BaseEq0 .unit B2.2.baseView :=
              (propsBase0 B2.2.baseView).symm .unit
                (nonPropEq0_of_notProp
                  (fun hp => not_isPropTy_unit (hp.of_equiv hEq2))
                  not_isPropTy_unit hEq2).1
            dsimp only [BaseTypeSemEq]; rw [hC1, hC2]
            exact (propsBase0 B1.2.baseView).trans .unit B2.2.baseView
              hB1 hB2
      | _ => simp [convBaseType] at hConv
    | boolTy =>
      cases b2 with
      | boolTy =>
        have hE1 := evalTySem_inv_base.2.2.1 (evalValSem_to_sort_ty hV1)
        have hE2 := evalTySem_inv_base.2.2.1 (evalValSem_to_sort_ty hV2)
        have hS1 : s1 = .s0 := by
          obtain ⟨_, _, hRaw1, hT1, _⟩ := hV1
          cases hRaw1 with
          | ofProp _ _ =>
            exact False.elim (not_isPropTy_sortTy s1
              ⟨_, SemTyEquiv.symm hT1⟩)
          | boolTy => exact (SemTyEquiv.sortTy_eq hT1).symm
        have hS2 : s2 = .s0 := by
          obtain ⟨_, _, hRaw2, hT2, _⟩ := hV2
          cases hRaw2 with
          | ofProp _ _ =>
            exact False.elim (not_isPropTy_sortTy s2
              ⟨_, SemTyEquiv.symm hT2⟩)
          | boolTy => exact (SemTyEquiv.sortTy_eq hT2).symm
        subst hS1; subst hS2
        refine ⟨SemTyEquiv.trans (SemTyEquiv.symm hE1) hE2, ?_⟩
        cases hC1 : SortedCode.unpack .s0 q1 with
        | s0 B1 =>
          cases hC2 : SortedCode.unpack .s0 q2 with
          | s0 B2 =>
            have hEq1 : SemTyEquiv (SemTy.ofSorted (.s0 B1)) SemTy.bool :=
              by rw [← hC1]; exact SemTyEquiv.symm hE1
            have hEq2 : SemTyEquiv (SemTy.ofSorted (.s0 B2)) SemTy.bool :=
              by rw [← hC2]; exact SemTyEquiv.symm hE2
            have hB1 : BaseEq0 B1.2.baseView .bool :=
              (nonPropEq0_of_notProp
                (fun hp => not_isPropTy_bool (hp.of_equiv hEq1))
                not_isPropTy_bool hEq1).1
            have hB2 : BaseEq0 .bool B2.2.baseView :=
              (propsBase0 B2.2.baseView).symm .bool
                (nonPropEq0_of_notProp
                  (fun hp => not_isPropTy_bool (hp.of_equiv hEq2))
                  not_isPropTy_bool hEq2).1
            dsimp only [BaseTypeSemEq]; rw [hC1, hC2]
            exact (propsBase0 B1.2.baseView).trans .bool B2.2.baseView
              hB1 hB2
      | _ => simp [convBaseType] at hConv
    | neverTy =>
      cases b2 with
      | neverTy =>
        have hE1 := evalTySem_inv_base.2.2.2.1 (evalValSem_to_sort_ty hV1)
        have hE2 := evalTySem_inv_base.2.2.2.1 (evalValSem_to_sort_ty hV2)
        have hS1 : s1 = .s0 := by
          obtain ⟨_, _, hRaw1, hT1, _⟩ := hV1
          cases hRaw1 with
          | ofProp _ _ =>
            exact False.elim (not_isPropTy_sortTy s1
              ⟨_, SemTyEquiv.symm hT1⟩)
          | neverTy => exact (SemTyEquiv.sortTy_eq hT1).symm
        have hS2 : s2 = .s0 := by
          obtain ⟨_, _, hRaw2, hT2, _⟩ := hV2
          cases hRaw2 with
          | ofProp _ _ =>
            exact False.elim (not_isPropTy_sortTy s2
              ⟨_, SemTyEquiv.symm hT2⟩)
          | neverTy => exact (SemTyEquiv.sortTy_eq hT2).symm
        subst hS1; subst hS2
        refine ⟨SemTyEquiv.trans (SemTyEquiv.symm hE1) hE2, ?_⟩
        cases hC1 : SortedCode.unpack .s0 q1 with
        | s0 B1 =>
          cases hC2 : SortedCode.unpack .s0 q2 with
          | s0 B2 =>
            have hEq1 : SemTyEquiv (SemTy.ofSorted (.s0 B1)) SemTy.never :=
              by rw [← hC1]; exact SemTyEquiv.symm hE1
            have hEq2 : SemTyEquiv (SemTy.ofSorted (.s0 B2)) SemTy.never :=
              by rw [← hC2]; exact SemTyEquiv.symm hE2
            have hB1 : BaseEq0 B1.2.baseView .never :=
              (nonPropEq0_of_notProp
                (fun hp => not_isPropTy_never (hp.of_equiv hEq1))
                not_isPropTy_never hEq1).1
            have hB2 : BaseEq0 .never B2.2.baseView :=
              (propsBase0 B2.2.baseView).symm .never
                (nonPropEq0_of_notProp
                  (fun hp => not_isPropTy_never (hp.of_equiv hEq2))
                  not_isPropTy_never hEq2).1
            dsimp only [BaseTypeSemEq]; rw [hC1, hC2]
            exact (propsBase0 B1.2.baseView).trans .never B2.2.baseView
              hB1 hB2
      | _ => simp [convBaseType] at hConv
    | capRef id1 =>
      exact False.elim (evalValSem_not_capRef (not_isPropTy_sortTy s1) hV1)
    | liftTy d1 t1 =>
      cases b2 with
      | liftTy d2 t2 =>
        unfold convBaseType at hConv; dsimp only at hConv
        split at hConv
        · cases hConv
        · rename_i hNe
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hNe; subst hNe
          obtain ⟨sA1, A1, hL1, _, hIn1, hEq1⟩ :=
            evalValSem_inv_sort_liftTy hV1
          obtain ⟨sA2, A2, hL2, _, hIn2, hEq2⟩ :=
            evalValSem_inv_sort_liftTy hV2
          have hInEq := ih.ty (Nat.lt_succ_self _) hDefValid hEnv hConv
            (.sort hIn1 (SortedCode.unpack_pack A1))
            (.sort hIn2 (SortedCode.unpack_pack A2))
          have hLiftEq := SemTyEquiv.trans (SemTyEquiv.symm hEq1)
            (SemTyEquiv.trans (SortedCode.mkLift_equiv d1 d1 hL1 hL2 hInEq)
              hEq2)
          refine ⟨hLiftEq, ?_⟩
          cases s1 <;> cases s2 <;> try trivial
          obtain ⟨_, _, hRaw1, hT01, hV01⟩ := hV1
          obtain ⟨_, _, hRaw2, hT02, hV02⟩ := hV2
          cases hRaw1 with
          | ofProp _ _ =>
            exact False.elim (not_isPropTy_sortTy .s0
              ⟨_, SemTyEquiv.symm hT01⟩)
          | @liftTy sA1' _ _ _ _ _ _ A1' hL1' hIn1' hTt1' hVt1' =>
            cases hRaw2 with
            | ofProp _ _ =>
              exact False.elim (not_isPropTy_sortTy .s0
                ⟨_, SemTyEquiv.symm hT02⟩)
            | @liftTy sA2' _ _ _ _ _ _ A2' hL2' hIn2' hTt2' hVt2' =>
              have hs1' := SemTyEquiv.sortTy_eq hT01
              have hs2' := SemTyEquiv.sortTy_eq hT02
              subst hs1'; subst hs2'
              have hq1' := ((SemTy.sortTy_valEq_iff _ q1 _).mp
                (SemValEquiv.trans (SemTyEquiv.symm hT01)
                  (SemTyEquiv.refl _) (SemValEquiv.symm hT01 hV01)
                  (SemValEquiv.refl _ _))).symm
              have hq2' := ((SemTy.sortTy_valEq_iff _ q2 _).mp
                (SemValEquiv.trans (SemTyEquiv.symm hT02)
                  (SemTyEquiv.refl _) (SemValEquiv.symm hT02 hV02)
                  (SemValEquiv.refl _ _))).symm
              cases d1 with
              | succ n =>
                cases sA1' <;> rcases n with _ | _ | _ <;>
                  simp [TySort.liftSort] at hL1'
              | zero =>
                cases sA1' with
                | prop | s1 | s2 => simp [TySort.liftSort] at hL1'
                | s0 =>
                  cases A1' with | s0 B1 =>
                  cases sA2' with
                  | prop | s1 | s2 => simp [TySort.liftSort] at hL2'
                  | s0 =>
                    cases A2' with | s0 B2 =>
                    have hInEq' := ih.ty (Nat.lt_succ_self _) hDefValid hEnv
                      hConv
                      (.sort ⟨_, _, hIn1', hTt1', hVt1'⟩
                        (SortedCode.unpack_pack _))
                      (.sort ⟨_, _, hIn2', hTt2', hVt2'⟩
                        (SortedCode.unpack_pack _))
                    have hInBase : BaseEq0 (.lift0 B1.2) (.lift0 B2.2) :=
                      hInEq'
                    have hEqL1 : SortedCode.mkLift 0 (.s0 B1) hL1' =
                        .s0 ⟨_, .base (.lift0 B1.2)⟩ := rfl
                    have hEqL2 : SortedCode.mkLift 0 (.s0 B2) hL2' =
                        .s0 ⟨_, .base (.lift0 B2.2)⟩ := rfl
                    have hq1'' : q1 = (SortedCode.s0
                        ⟨_, .base (.lift0 B1.2)⟩).pack := by
                      rw [← hq1', hEqL1]
                    have hq2'' : q2 = (SortedCode.s0
                        ⟨_, .base (.lift0 B2.2)⟩).pack := by
                      rw [← hq2', hEqL2]
                    exact (baseTypeSemEq_mk_s0 hq1'' hq2'' hLiftEq
                      hInBase).2
      | _ => simp [convBaseType] at hConv
    | pi k1 m1 d1 c1 =>
      cases b2 with
      | pi k2 m2 d2 c2 =>
        unfold convBaseType at hConv; dsimp only at hConv
        split at hConv
        · cases hConv
        · obtain ⟨domOk, hDomC, hRest⟩ := except_bind_ok hConv
          cases domOk
          · cases hRest
          · obtain ⟨cod1, hApp1, h1⟩ := except_bind_ok hRest
            obtain ⟨cod2, hApp2, hCodC⟩ := except_bind_ok h1
            rcases c1 with ⟨e1, bd1⟩
            rcases c2 with ⟨e2, bd2⟩
            obtain ⟨rfl, sA1, sB1, A1, B1, sEnv1, _, _, hPiS1, hD1, hE1,
                hC1, hEq1⟩ := evalValSem_inv_sort_pi hV1
            obtain ⟨rfl, sA2, sB2, A2, B2, sEnv2, _, _, hPiS2, hD2, hE2,
                hC2, hEq2⟩ := evalValSem_inv_sort_pi hV2
            have hDomEq := ih.ty (Nat.lt_succ_self _) hDefValid hEnv hDomC
              (.sort hD1 (SortedCode.unpack_pack A1))
              (.sort hD2 (SortedCode.unpack_pack A2))
            have hCodEq : ∀ a1 a2,
                SemValEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2) a1 a2 →
                SemTyEquiv (SemTy.ofSorted (B1 a1))
                  (SemTy.ofSorted (B2 a2)) := by
              intro a1 a2 hA12
              obtain ⟨cA, hRel1⟩ :=
                (SemTy.ofSorted A1).toSemType.realized a1
              have hRel2 : (SemTy.ofSorted A2).toSemType.valRel cA a2 :=
                (hA12.valRelIff hDomEq cA).mp hRel1
              let e : SemEntry prog := ⟨SemTy.ofSorted A1, a1, cA, hRel1⟩
              have hEnv' := hEnv.push (e := e)
                (Or.inr (.sort hD1 (SortedCode.unpack_pack A1)))
              have hFresh1 : EvalValSem prog Δ (lvl + 1)
                  (updateAssign ρ lvl e) (.neu (.var tyEnv.length))
                  (SemTy.ofSorted A1) a1 cA := by
                rw [hEnv.1]; exact EvalValSem.freshVar e
              have hFresh2 := EvalValSem.cast hFresh1 hDomEq hA12
              have hEvC1 := applyClosure_sound_sem hDefValid hRel1 hApp1
                (hE1.extend e) hFresh1 (hC1 a1 cA hRel1)
              have hEvC2 := applyClosure_sound_sem hDefValid hRel2 hApp2
                (hE2.extend e) hFresh2 (hC2 a2 cA hRel2)
              exact SemTyEquiv.trans
                (SemTyEquiv.symm (SortedCode.unpack_pack (B1 a1)))
                (SemTyEquiv.trans
                  (ih.ty (Nat.lt_succ_self _) hDefValid hEnv' hCodC
                    (evalValSem_to_sort_ty hEvC1)
                    (evalValSem_to_sort_ty hEvC2))
                  (SortedCode.unpack_pack (B2 a2)))
            have hPiEq := SemTyEquiv.trans (SemTyEquiv.symm hEq1)
              (SemTyEquiv.trans (SortedCode.mkPi_equiv hDomEq hCodEq) hEq2)
            refine ⟨hPiEq, ?_⟩
            cases s1 <;> cases s2 <;> try trivial
            obtain ⟨_, _, hRaw1, hT01, hV01⟩ := hV1
            obtain ⟨_, _, hRaw2, hT02, hV02⟩ := hV2
            cases hRaw1 with
            | ofProp _ _ =>
              exact False.elim (not_isPropTy_sortTy .s0
                ⟨_, SemTyEquiv.symm hT01⟩)
            | @pi sA1' sB1' _ _ _ _ sEnv1' cDom1' _ _ A1' B1' cCod1'
                hD1' hTd1' hVd1' hE1' hC1' =>
              cases hRaw2 with
              | ofProp _ _ =>
                exact False.elim (not_isPropTy_sortTy .s0
                  ⟨_, SemTyEquiv.symm hT02⟩)
              | @pi sA2' sB2' _ _ _ _ sEnv2' cDom2' _ _ A2' B2' cCod2'
                  hD2' hTd2' hVd2' hE2' hC2' =>
                have hs1' := SemTyEquiv.sortTy_eq hT01
                have hs2' := SemTyEquiv.sortTy_eq hT02
                have hsB1 : sB1' = .s0 := by
                  cases sB1' <;> cases sA1' <;> first | rfl | cases hs1'
                subst hsB1
                have hsB2 : sB2' = .s0 := by
                  cases sB2' <;> cases sA2' <;> first | rfl | cases hs2'
                subst hsB2
                have hDomEq' := ih.ty (Nat.lt_succ_self _) hDefValid hEnv hDomC
                  (.sort ⟨_, _, hD1', hTd1', hVd1'⟩
                    (SortedCode.unpack_pack _))
                  (.sort ⟨_, _, hD2', hTd2', hVd2'⟩
                    (SortedCode.unpack_pack _))
                have hCodEq' : ∀ a1 a2,
                    SemValEquiv (SemTy.ofSorted A1') (SemTy.ofSorted A2')
                      a1 a2 →
                    SemTyEquiv (SemTy.ofSorted (B1' a1))
                      (SemTy.ofSorted (B2' a2)) := by
                  intro a1 a2 hA12
                  obtain ⟨cA, hRel1⟩ :=
                    (SemTy.ofSorted A1').toSemType.realized a1
                  have hRel2 : (SemTy.ofSorted A2').toSemType.valRel cA a2 :=
                    (hA12.valRelIff hDomEq' cA).mp hRel1
                  let e : SemEntry prog := ⟨SemTy.ofSorted A1', a1, cA, hRel1⟩
                  have hEnv' := hEnv.push (e := e)
                    (Or.inr (.sort ⟨_, _, hD1', hTd1', hVd1'⟩
                      (SortedCode.unpack_pack A1')))
                  have hFresh1 : EvalValSem prog Δ (lvl + 1)
                      (updateAssign ρ lvl e) (.neu (.var tyEnv.length))
                      (SemTy.ofSorted A1') a1 cA := by
                    rw [hEnv.1]; exact EvalValSem.freshVar e
                  have hFresh2 := EvalValSem.cast hFresh1 hDomEq' hA12
                  have hEvC1 := applyClosure_sound_sem hDefValid hRel1 hApp1
                    (hE1'.extend e) hFresh1 (hC1' a1 cA hRel1)
                  have hEvC2 := applyClosure_sound_sem hDefValid hRel2 hApp2
                    (hE2'.extend e) hFresh2 (hC2' a2 cA hRel2)
                  exact SemTyEquiv.trans
                    (SemTyEquiv.symm (SortedCode.unpack_pack (B1' a1)))
                    (SemTyEquiv.trans
                      (ih.ty (Nat.lt_succ_self _) hDefValid hEnv' hCodC
                        (evalValSem_to_sort_ty hEvC1)
                        (evalValSem_to_sort_ty hEvC2))
                      (SortedCode.unpack_pack (B2' a2)))
                have hDomBase := hDomEq'
                cases sA1' with
                | prop =>
                  cases A1' with | prop p1 =>
                  cases sA2' with
                  | prop =>
                    cases A2' with | prop p2 =>
                    have hEp : EqProp p1 p2 :=
                      SemTyEquiv.prop_iff_eqProp.mp hDomBase
                    have hEc : ∀ a1 a2, Eq0
                        (match B1' (SemVal.ofPropCarrier (prog := prog) a1)
                          with | .s0 t => t).2
                        (match B2' (SemVal.ofPropCarrier (prog := prog) a2)
                          with | .s0 t => t).2 := by
                      intro a1 a2
                      have hV : SemValEquiv (SemTy.ofSorted (.prop p1))
                          (SemTy.ofSorted (.prop p2))
                          (SemVal.ofPropCarrier (prog := prog) a1)
                          (SemVal.ofPropCarrier (prog := prog) a2) := by
                        obtain ⟨x2, hx2⟩ := hDomBase.bij.total
                          (SemVal.ofPropCarrier (prog := prog) a1)
                        have hPr : IsPropTy
                            (SemTy.prop (prog := prog) p2) :=
                          ⟨p2, SemTyEquiv.refl _⟩
                        rw [hPr.subsingleton
                          (SemVal.ofPropCarrier (prog := prog) a2) x2]
                        exact hx2
                      have hC := hCodEq'
                        (SemVal.ofPropCarrier (prog := prog) a1)
                        (SemVal.ofPropCarrier (prog := prog) a2) hV
                      cases hR1 : B1'
                          (SemVal.ofPropCarrier (prog := prog) a1) with
                      | s0 t1 =>
                        cases hR2 : B2'
                            (SemVal.ofPropCarrier (prog := prog) a2) with
                        | s0 t2 =>
                          rw [hR1, hR2] at hC; exact hC
                    cases hs1'; cases hs2'
                    dsimp only [TySort.piSort] at hV01 hV02
                    have hq1' := (SemTy.sortTy_valEq_iff .s0 _ q1).mp hV01
                    have hq2' := (SemTy.sortTy_valEq_iff .s0 _ q2).mp hV02
                    exact (baseTypeSemEq_mk_s0 hq1'.symm hq2'.symm hPiEq
                      ⟨hEp, hEc⟩).2
                  | s0 =>
                    cases A2' with | s0 tA2 =>
                    cases hAs1 : (layer2 prog).asProp
                        (SortedCode.prop p1).toCode with
                    | none =>
                      have hP := asProp_toCode_prop (prog := prog) p1
                      rw [hAs1] at hP; cases hP
                    | some pv1 =>
                      have hMp1 := asProp_toCode_prop (prog := prog) p1
                      rw [hAs1, Option.map_some, Option.some.injEq] at hMp1
                      have hIff := ((layer2 prog).eq_prop_iff pv1 hAs1).mp
                        hDomBase
                      cases hAs2 : (layer2 prog).asProp
                          (SortedCode.s0 tA2).toCode with
                      | none => rw [hAs2] at hIff; exact False.elim hIff
                      | some pv2 =>
                        rw [hAs2] at hIff
                        have hMap := SortedCode.asProp_toCode_s0 tA2
                        rw [hAs2, Option.map_some] at hMap
                        have hEp : match tA2.2.propOf with
                            | some p2 => EqProp p1 p2
                            | none => False := by
                          rw [← hMap, ← hMp1]; exact hIff
                        have hEc : ∀ a1 a2, tA2.2.propOf.isSome → Eq0
                            (match B1'
                                (SemVal.ofPropCarrier (prog := prog) a1) with
                              | .s0 t => t).2
                            (match B2' ⟨⟨⟨a2⟩⟩⟩ with | .s0 t => t).2 := by
                          intro a1 a2 _
                          have hV : SemValEquiv (SemTy.ofSorted (.prop p1))
                              (SemTy.ofSorted (.s0 tA2))
                              (SemVal.ofPropCarrier (prog := prog) a1)
                              ⟨⟨⟨a2⟩⟩⟩ := by
                            obtain ⟨x2, hx2⟩ := hDomBase.bij.total
                              (SemVal.ofPropCarrier (prog := prog) a1)
                            have hPr : IsPropTy (SemTy.ofSorted (.s0 tA2)) :=
                              ⟨p1, SemTyEquiv.symm hDomBase⟩
                            rw [hPr.subsingleton ⟨⟨⟨a2⟩⟩⟩ x2]; exact hx2
                          have hC := hCodEq'
                            (SemVal.ofPropCarrier (prog := prog) a1)
                            ⟨⟨⟨a2⟩⟩⟩ hV
                          cases hR1 : B1'
                              (SemVal.ofPropCarrier (prog := prog) a1) with
                          | s0 t1 =>
                            cases hR2 : B2' ⟨⟨⟨a2⟩⟩⟩ with
                            | s0 t2 =>
                              rw [hR1, hR2] at hC; exact hC
                        cases hs1'; cases hs2'
                        dsimp only [TySort.piSort] at hV01 hV02
                        have hq1' := (SemTy.sortTy_valEq_iff .s0 _ q1).mp hV01
                        have hq2' := (SemTy.sortTy_valEq_iff .s0 _ q2).mp hV02
                        exact (baseTypeSemEq_mk_s0 hq1'.symm hq2'.symm hPiEq
                          ⟨hEp, hEc⟩).2
                  | s1 | s2 =>
                    have := hPiEq; cases hs2'
                | s0 =>
                  cases A1' with | s0 tA1 =>
                  cases sA2' with
                  | prop =>
                    cases A2' with | prop p2 =>
                    cases hAs2 : (layer2 prog).asProp
                        (SortedCode.prop p2).toCode with
                    | none =>
                      have hP := asProp_toCode_prop (prog := prog) p2
                      rw [hAs2] at hP; cases hP
                    | some pv2 =>
                      have hMp2 := asProp_toCode_prop (prog := prog) p2
                      rw [hAs2, Option.map_some, Option.some.injEq] at hMp2
                      have hIff := ((layer2 prog).eq_prop_iff pv2 hAs2).mp
                        (SemTyEquiv.symm hDomBase)
                      cases hAs1 : (layer2 prog).asProp
                          (SortedCode.s0 tA1).toCode with
                      | none => rw [hAs1] at hIff; exact False.elim hIff
                      | some pv1 =>
                        rw [hAs1] at hIff
                        have hMap := SortedCode.asProp_toCode_s0 tA1
                        rw [hAs1, Option.map_some] at hMap
                        have hEp : match tA1.2.propOf with
                            | some p1 => EqProp p1 p2
                            | none => False := by
                          rw [← hMap, ← hMp2]
                          exact ⟨hIff.1.symm, fun c => (hIff.2 c).symm⟩
                        have hEc : ∀ a1 a2, tA1.2.propOf.isSome → Eq0
                            (match B1' ⟨⟨⟨a1⟩⟩⟩ with | .s0 t => t).2
                            (match B2'
                                (SemVal.ofPropCarrier (prog := prog) a2) with
                              | .s0 t => t).2 := by
                          intro a1 a2 _
                          have hV : SemValEquiv (SemTy.ofSorted (.s0 tA1))
                              (SemTy.ofSorted (.prop p2)) ⟨⟨⟨a1⟩⟩⟩
                              (SemVal.ofPropCarrier (prog := prog) a2) := by
                            obtain ⟨x2, hx2⟩ := hDomBase.bij.total ⟨⟨⟨a1⟩⟩⟩
                            have hPr : IsPropTy
                                (SemTy.prop (prog := prog) p2) :=
                              ⟨p2, SemTyEquiv.refl _⟩
                            rw [hPr.subsingleton
                              (SemVal.ofPropCarrier (prog := prog) a2) x2]
                            exact hx2
                          have hC := hCodEq' ⟨⟨⟨a1⟩⟩⟩
                            (SemVal.ofPropCarrier (prog := prog) a2) hV
                          cases hR1 : B1' ⟨⟨⟨a1⟩⟩⟩ with
                          | s0 t1 =>
                            cases hR2 : B2'
                                (SemVal.ofPropCarrier (prog := prog) a2) with
                            | s0 t2 =>
                              rw [hR1, hR2] at hC; exact hC
                        cases hs1'; cases hs2'
                        dsimp only [TySort.piSort] at hV01 hV02
                        have hq1' := (SemTy.sortTy_valEq_iff .s0 _ q1).mp hV01
                        have hq2' := (SemTy.sortTy_valEq_iff .s0 _ q2).mp hV02
                        exact (baseTypeSemEq_mk_s0 hq1'.symm hq2'.symm hPiEq
                          ⟨hEp, hEc⟩).2
                  | s0 =>
                    cases A2' with | s0 tA2 =>
                    have hEc : ∀ a1 a2, ValEq0 tA1.2 tA2.2 a1 a2 → Eq0
                        (match B1' ⟨⟨⟨a1⟩⟩⟩ with | .s0 t => t).2
                        (match B2' ⟨⟨⟨a2⟩⟩⟩ with | .s0 t => t).2 := by
                      intro a1 a2 hV
                      have hC := hCodEq' ⟨⟨⟨a1⟩⟩⟩ ⟨⟨⟨a2⟩⟩⟩ hV
                      cases hR1 : B1' ⟨⟨⟨a1⟩⟩⟩ with
                      | s0 t1 =>
                        cases hR2 : B2' ⟨⟨⟨a2⟩⟩⟩ with
                        | s0 t2 =>
                          rw [hR1, hR2] at hC; exact hC
                    cases hs1'; cases hs2'
                    dsimp only [TySort.piSort] at hV01 hV02
                    have hq1' := (SemTy.sortTy_valEq_iff .s0 _ q1).mp hV01
                    have hq2' := (SemTy.sortTy_valEq_iff .s0 _ q2).mp hV02
                    exact (baseTypeSemEq_mk_s0 hq1'.symm hq2'.symm hPiEq
                      ⟨hDomBase, hEc⟩).2
                  | s1 | s2 => cases hs2'
                | s1 | s2 => cases hs1'
      | _ => simp [convBaseType] at hConv
    | tupleTy bo1 env1 fs1 =>
      cases b2 with
      | tupleTy bo2 env2 fs2 =>
        unfold convBaseType at hConv; dsimp only at hConv
        split at hConv
        · cases hConv
        · rename_i hLenNe
          have hLen : fs1.length = fs2.length := by
            simpa [bne_iff_ne] using hLenNe
          have hBo1' : bo1 = true := hBo1 bo1 env1 fs1 rfl
          have hBo2' : bo2 = true := hBo2 bo2 env2 fs2 rfl
          obtain ⟨hs1, f1, f1', rest1, sEnv1, T1, vT1, P1, hFs1, hEnvL1,
              hTail1, hOr1⟩ :=
            evalValSem_inv_sort_tupleTy hV1
          obtain ⟨hs2, f2, f2', rest2, sEnv2, T2, vT2, P2, hFs2, hEnvL2,
              hTail2, hOr2⟩ :=
            evalValSem_inv_sort_tupleTy hV2
          subst hs1; subst hs2
          rcases hOr1 with ⟨hF1, _⟩ | ⟨_, hq1V, hEq1⟩
          · exact False.elim (by rw [hBo1'] at hF1; cases hF1)
          rcases hOr2 with ⟨hF2, _⟩ | ⟨_, hq2V, hEq2⟩
          · exact False.elim (by rw [hBo2'] at hF2; cases hF2)
          have hq1 : q1 = (SortedCode.mkTuple rest1.length vT1).pack :=
            ((SemTy.sortTy_valEq_iff .s0 _ _).mp hq1V).symm
          have hq2 : q2 = (SortedCode.mkTuple rest2.length vT2).pack :=
            ((SemTy.sortTy_valEq_iff .s0 _ _).mp hq2V).symm
          subst hFs1; subst hFs2
          have hTailEq : TailEq0 vT1 vT2 :=
            convBaseFields_sound_of ih hDefValid hEnv hLen hConv hEnvL1 hEnvL2
              hTail1 hTail2
          have hBaseEq : BaseEq0 (.tuple rest1.length vT1)
              (.tuple rest2.length vT2) := hTailEq
          have hBaseTyEq : SemTyEquiv
              (SemTy.ofSorted (SortedCode.mkTuple rest1.length vT1))
              (SemTy.ofSorted (SortedCode.mkTuple rest2.length vT2)) :=
            baseEq0_to_eq0 hBaseEq
          have hTyEq := SemTyEquiv.trans (SemTyEquiv.symm hEq1)
            (SemTyEquiv.trans hBaseTyEq hEq2)
          exact baseTypeSemEq_mk_s0 hq1 hq2 hTyEq hBaseEq
      | _ => simp [convBaseType] at hConv
    | neu n1 =>
      cases b2 with
      | neu n2 =>
        unfold convBaseType at hConv
        obtain ⟨opt, hNC, hIs⟩ := except_bind_ok hConv
        cases opt with
        | none => cases hIs
        | some _ =>
          obtain ⟨_, _, hN1, hT1, hV1'⟩ :=
            evalValSem_sort_to_neu (SemTyEquiv.refl _) hV1
          obtain ⟨_, _, hN2, hT2, hV2'⟩ :=
            evalValSem_sort_to_neu (SemTyEquiv.refl _) hV2
          rcases ih.neu (Nat.lt_succ_self _) hDefValid hEnv hNC hN1 hN2 with
            hPr | ⟨hTEq, hVEq, _⟩
          · exact False.elim (not_isPropTy_sortTy s1 (hPr.of_equiv hT1))
          · have hs := SemTyEquiv.sortTy_eq
              (SemTyEquiv.trans (SemTyEquiv.symm hT1)
                (SemTyEquiv.trans hTEq hT2))
            subst hs
            have hq : SemValEquiv (SemTy.sortTy s1) (SemTy.sortTy s1) q1 q2 :=
              SemValEquiv.trans
                (SemTyEquiv.trans (SemTyEquiv.symm hT1) hTEq) hT2
                (SemValEquiv.trans (SemTyEquiv.symm hT1) hTEq
                  (SemValEquiv.symm hT1 hV1') hVEq)
                hV2'
            have hTyEq : SemTyEquiv
                (SemTy.ofSorted (SortedCode.unpack s1 q1))
                (SemTy.ofSorted (SortedCode.unpack s1 q2)) :=
              SemTyEquiv.sortTy_val_eq hq
            refine ⟨hTyEq, ?_⟩
            cases s1 <;> try trivial
            have hEqQ : q1 = q2 := (SemTy.sortTy_valEq_iff .s0 q1 q2).mp hq
            subst hEqQ
            cases hC1 : SortedCode.unpack .s0 q1 with
            | s0 B1 =>
              dsimp only [BaseTypeSemEq]
              rw [hC1]
              exact (propsBase0 B1.2.baseView).refl
      | _ => simp [convBaseType] at hConv
    | space _ | cap | unitLit | boolLit _ | lam _ | intLit _ | tupleLit _
    | refineTy _ _ | refineMk _ _ | lift _ | prop | propTrue | propAnd _ _
    | isTrue _ | trueIntro =>
      simp [convBaseType] at hConv

set_option linter.constructorNameAsVariable false in
private theorem conv_sound_val_step {fuel : Nat} {prog : CProgram} {Δ : DefTable
    prog}
    (ih : ConvFuelHyp fuel prog Δ)
    (hTySelf : ConvTyStmt fuel prog Δ)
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
      unfold conv at hConv
      obtain ⟨tyIsProp, hTyProp, hRest⟩ := except_bind_ok hConv
      have hTyPropF : tyIsProp = false := by
        cases tyIsProp
        · rfl
        · rcases hTy with rfl | hTySem
          · simp [isPropVal] at hTyProp
          · cases ty with
            | propTrue =>
              cases hTySem with
              | sort hV hEq =>
                obtain ⟨_, hP⟩ := evalValSem_inv_sort_propTrue hV
                exact False.elim (hProp ⟨_, SemTyEquiv.symm
                  (SemTyEquiv.trans hP hEq)⟩)
            | isTrue _ =>
              obtain ⟨_, _, hPEq⟩ := evalTySem_inv_isTrue hTySem
              exact False.elim (hProp ⟨_, SemTyEquiv.symm hPEq⟩)
            | propAnd _ _ =>
              cases hTySem with
              | sort hV hEq =>
                obtain ⟨T0, sv0, hRaw, hT0, _⟩ := hV
                cases hRaw with
                | ofProp _ _ =>
                  exact False.elim (not_isPropTy_sortTy _
                    ⟨_, SemTyEquiv.symm hT0⟩)
                | propAndTrueLeft _ _ _ _ _ _ _ _
                | propAndVar1True _ _ _ _ _ _ _ _
                | propAndVar1 _ _ _ _ _ _ _ | propAnd _ _ _ _ _ _ _ =>
                  have hs := SemTyEquiv.sortTy_eq hT0; subst hs
                  exact False.elim (hProp ⟨_, SemTyEquiv.symm hEq⟩)
            | neu n =>
              unfold isPropVal at hTyProp
              obtain ⟨opt, hNT, hOk⟩ := except_bind_ok hTyProp
              cases opt with
              | none => cases hOk
              | some outTy =>
                cases outTy with
                | prop =>
                  cases hTySem with
                  | sort hV hEq =>
                    obtain ⟨_, _, hN, hT0, _⟩ :=
                      evalValSem_sort_to_neu (SemTyEquiv.refl _) hV
                    rcases neutralType_sound hDefValid hEnv hNT hN with
                      hP | hAbs | hPSem
                    · exact False.elim (not_isPropTy_sortTy _
                        (hP.of_equiv hT0))
                    · cases hAbs
                    · have hPEq := evalTySem_inv_base.2.2.2.2 hPSem
                      change SemTyEquiv (SemTy.sortTy .prop) _ at hPEq
                      have hS := (SemTyEquiv.sortTy_eq
                        (SemTyEquiv.trans hPEq hT0)).symm
                      subst hS
                      exact False.elim (hProp ⟨_, SemTyEquiv.symm hEq⟩)
                | _ => simp at hOk
            | _ => simp [isPropVal] at hTyProp
      subst hTyPropF
      dsimp only at hRest
      have hTyFormPack : ∀ {w1 w2 : Val},
          ((∃ n, w1 = .space n) ∨ (∃ t, w1 = .intTy t) ∨ w1 = .unitTy ∨
            w1 = .boolTy ∨ w1 = .neverTy ∨ w1 = .prop ∨
            w1 = .propTrue ∨ (∃ c0, w1 = .isTrue c0) ∨
            (∃ l qCl, w1 = .propAnd l qCl) ∨ (∃ k m d cl, w1 = .pi k m d cl) ∨
            (∃ bo env fs, w1 = .tupleTy bo env fs) ∨
            (∃ t cl, w1 = .refineTy t cl) ∨ (∃ d t, w1 = .liftTy d t)) →
          ((∃ n, w2 = .space n) ∨ (∃ t, w2 = .intTy t) ∨ w2 = .unitTy ∨
            w2 = .boolTy ∨ w2 = .neverTy ∨ w2 = .prop ∨
            w2 = .propTrue ∨ (∃ c0, w2 = .isTrue c0) ∨
            (∃ l qCl, w2 = .propAnd l qCl) ∨ (∃ k m d cl, w2 = .pi k m d cl) ∨
            (∃ bo env fs, w2 = .tupleTy bo env fs) ∨
            (∃ t cl, w2 = .refineTy t cl) ∨ (∃ d t, w2 = .liftTy d t)) →
          EvalValSem prog Δ lvl ρ w1 T sv1 c1 →
          EvalValSem prog Δ lvl ρ w2 T sv2 c2 →
          (∀ (s : TySort) (q1 q2 : SemVal (SemTy.sortTy s)),
            SemTyEquiv (SemTy.sortTy s) T →
            EvalValSem prog Δ lvl ρ w1 (SemTy.sortTy s) q1 c1 →
            EvalValSem prog Δ lvl ρ w2 (SemTy.sortTy s) q2 c2 →
            q1 = q2) →
          SemValEquiv T T sv1 sv2 := by
        intro w1 w2 hF1 hF2 hW1 hW2 hEqQ
        obtain ⟨s1, q1, hT1, hQ1, hEv1⟩ :=
          evalValSem_isSort_of_tyForm hProp hF1 hW1
        obtain ⟨s2, q2, hT2, hQ2, hEv2⟩ :=
          evalValSem_isSort_of_tyForm hProp hF2 hW2
        have hs := SemTyEquiv.sortTy_eq
          (SemTyEquiv.trans hT1 (SemTyEquiv.symm hT2))
        subst hs
        have hq := hEqQ s1 q1 q2 hT1 hEv1 hEv2
        exact SemValEquiv.trans (SemTyEquiv.symm hT1) hT2
          (SemValEquiv.symm hT1 hQ1) (hq ▸ hQ2)
      have hSpace0Sort :
          conv (fuel' + 1) prog tyEnv (.space 0) v1 v2 = .ok true →
          SemValEquiv T T sv1 sv2 := by
        intro hC0
        have hSpace0NotForm :
            (do
              let p1 ← isPropVal fuel' prog tyEnv v1
              let p2 ← isPropVal fuel' prog tyEnv v2
              if p1 && p2 then do
                let ok1 ← clauseSubset fuel' prog tyEnv v1 v2
                if !ok1 then .ok false
                else clauseSubset fuel' prog tyEnv v2 v1
              else if p1 || p2 then .ok false
              else do
                let b1 ← baseOfVal v1
                let b2 ← baseOfVal v2
                let baseOk ← convBaseType fuel' prog tyEnv b1 b2
                if !baseOk then .ok false
                else do
                  let fresh := Val.neu (.var tyEnv.length)
                  let tyEnv' := b1 :: tyEnv
                  let pr1 ← predOfVal fuel' prog v1 fresh
                  let pr2 ← predOfVal fuel' prog v2 fresh
                  conv fuel' prog tyEnv' .prop pr1 pr2) = .ok true →
            SemValEquiv T T sv1 sv2 := by
          intro hDo
          obtain ⟨p1, hp1, h1⟩ := except_bind_ok hDo
          obtain ⟨p2, hp2, h2⟩ := except_bind_ok h1
          by_cases hBoth : (p1 && p2) = true
          · simp only [hBoth, ↓reduceIte] at h2
            obtain ⟨ok1, hSub1, hSub2⟩ := except_bind_ok h2
            cases ok1
            · cases hSub2
            · have hp1t : p1 = true := (Bool.and_eq_true p1 p2).mp hBoth |>.1
              have hp2t : p2 = true := (Bool.and_eq_true p1 p2).mp hBoth |>.2
              subst hp1t; subst hp2t
              have hToPropVal : ∀ {v : Val} {sv : SemVal T} {c : CVal},
                  isPropVal fuel' prog tyEnv v = .ok true →
                  EvalValSem prog Δ lvl ρ v T sv c →
                  ∃ (P : SemProp),
                    SemTyEquiv (SemTy.sortTy .prop) T ∧
                    SemValEquiv (SemTy.sortTy .prop) T
                      (SortedCode.prop P).pack sv ∧
                    EvalTySem prog Δ lvl ρ v (.prop P) := by
                intro v sv c hIsP hV
                cases v with
                | propTrue =>
                  obtain ⟨s, q, hT, hQ, hEv⟩ := evalValSem_isSort_of_tyForm
                    hProp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      (Or.inl rfl))))))) hV
                  obtain ⟨rfl, hPEq⟩ := evalValSem_inv_sort_propTrue hEv
                  have hPack : (SortedCode.prop SemProp.propTrue).pack = q :=
                    by
                    rw [← SortedCode.pack_unpack .prop q]
                    exact SortedCode.pack_eq_of_equiv (by decide) hPEq
                  exact ⟨SemProp.propTrue, hT, hPack ▸ hQ,
                    .sort hEv (SemTyEquiv.symm hPEq)⟩
                | isTrue condV =>
                  obtain ⟨s, q, hT, hQ, hEv⟩ := evalValSem_isSort_of_tyForm
                    hProp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      (Or.inr (Or.inl ⟨condV, rfl⟩)))))))) hV
                  obtain ⟨rfl, b, _, hPEq⟩ := evalValSem_inv_sort_isTrue hEv
                  have hPack : (SortedCode.prop (SemProp.isTrue b)).pack = q
                      := by
                    rw [← SortedCode.pack_unpack .prop q]
                    exact SortedCode.pack_eq_of_equiv (by decide) hPEq
                  exact ⟨SemProp.isTrue b, hT, hPack ▸ hQ,
                    .sort hEv (SemTyEquiv.symm hPEq)⟩
                | propAnd l qCl =>
                  have hV' := hV
                  obtain ⟨T0, sv0, hRaw, hT0, hV0⟩ := hV'
                  cases hRaw with
                  | ofProp _ _ => exact False.elim (hProp ⟨_, SemTyEquiv.symm
                      hT0⟩)
                  | propAndTrueLeft _ _ _ _ _ _ _ _
                  | propAndVar1True _ _ _ _ _ _ _ _
                  | propAndVar1 _ _ _ _ _ _ _
                  | propAnd _ _ _ _ _ _ _ =>
                    exact ⟨_, hT0, hV0, .sort
                      (hV.cast (SemTyEquiv.symm hT0)
                        (SemValEquiv.symm hT0 hV0))
                      (SortedCode.unpack_pack _)⟩
                | neu n =>
                  unfold isPropVal at hIsP
                  obtain ⟨opt, hNT, hOk⟩ := except_bind_ok hIsP
                  cases opt with
                  | none => cases hOk
                  | some outTy =>
                    cases outTy with
                    | prop =>
                      obtain ⟨_, _, hN, hB⟩ :=
                        evalValSem_to_neu_base hProp hV
                      rcases neutralType_sound hDefValid hEnv hNT hN with
                        hPr | hS0 | hPropSem
                      · exact False.elim (hB.toBaseEquiv.not_prop hProp hPr)
                      · cases hS0
                      · have hPEq := evalTySem_inv_base.2.2.2.2 hPropSem
                        change SemTyEquiv (SemTy.sortTy .prop) _ at hPEq
                        rcases hB with ⟨hT0', _⟩ | ⟨A0, _, hTA0, _, _, _⟩
                        · have hTPr := SemTyEquiv.trans
                            (SemTyEquiv.symm hT0') (SemTyEquiv.symm hPEq)
                          have hVPr := hTPr.transport_spec sv
                          have hEvPr := hV.cast hTPr hVPr
                          cases hU : SortedCode.unpack .prop
                              (hTPr.transport sv) with
                          | prop P =>
                            have hPack := SortedCode.pack_unpack .prop
                              (hTPr.transport sv)
                            rw [hU] at hPack
                            have hEvPr' := hEvPr.cast (SemTyEquiv.refl _)
                              ((SemTy.sortTy_valEq_iff .prop _ _).mpr
                                hPack.symm)
                            exact ⟨P, SemTyEquiv.symm hTPr,
                              SemValEquiv.symm hTPr (hPack ▸ hVPr),
                              .sort hEvPr' (SortedCode.unpack_pack _)⟩
                        · exact False.elim (not_semTyEquiv_s0_sortTy A0 .prop
                            (SemTyEquiv.trans (SemTyEquiv.symm hTA0)
                              (SemTyEquiv.symm hPEq)))
                    | _ => simp at hOk
                | _ => simp [isPropVal] at hIsP
              obtain ⟨P1, hT1, hQ1, hPT1⟩ := hToPropVal hp1 hV1
              obtain ⟨P2, hT2, hQ2, hPT2⟩ := hToPropVal hp2 hV2
              have hEqP := clauseSubset_pair_sound_of
                (ih.down (Nat.le_of_lt (Nat.lt_succ_self _))) hDefValid hEnv
                hSub1 hSub2
                hPT1 hPT2
              have hPack : (SortedCode.prop (prog := prog) P1).pack =
                  (SortedCode.prop (prog := prog) P2).pack :=
                SortedCode.pack_eq_of_equiv (by decide)
                  ((SemTyEquiv.prop_iff_eqProp (prog := prog)).mpr hEqP)
              exact SemValEquiv.trans (SemTyEquiv.symm hT1) hT2
                (SemValEquiv.symm hT1 hQ1) (hPack ▸ hQ2)
          · simp only [hBoth, Bool.false_eq_true, ↓reduceIte] at h2
            by_cases hOne : (p1 || p2) = true
            · simp only [hOne, ↓reduceIte] at h2; cases h2
            · simp only [hOne, Bool.false_eq_true, ↓reduceIte] at h2
              obtain ⟨b1, hB1, h3⟩ := except_bind_ok h2
              obtain ⟨b2, hB2, h4⟩ := except_bind_ok h3
              obtain ⟨bOk, hBaseConv, h5⟩ := except_bind_ok h4
              cases bOk
              · cases h5
              · obtain ⟨pr1, hP1, h6⟩ := except_bind_ok h5
                obtain ⟨pr2, hP2, hPredConv⟩ := except_bind_ok h6
                have hResolveNonNeu : ∀ {w : Val} {bw : Val}
                    {svw : SemVal T} {cw : CVal},
                    EvalValSem prog Δ lvl ρ w T svw cw →
                    baseOfVal w = .ok bw →
                    (∃ m, w = .neu m) ∨
                    ∃ (s : TySort) (q : SemVal (SemTy.sortTy s)),
                      SemTyEquiv (SemTy.sortTy s) T ∧
                      SemValEquiv (SemTy.sortTy s) T q svw ∧
                      EvalValSem prog Δ lvl ρ w (SemTy.sortTy s) q cw := by
                  intro w bw svw cw hVw hBw
                  cases w with
                  | neu m => exact Or.inl ⟨m, rfl⟩
                  | intTy _ | boolTy | unitTy | neverTy | pi _ _ _ _
                  | liftTy _ _ | tupleTy _ _ _ | refineTy _ _ =>
                    exact Or.inr (evalValSem_isSort_of_tyForm hProp
                      (by simp) hVw)
                  | capRef _ =>
                    exact False.elim (evalValSem_not_capRef hProp hVw)
                  | space _ | cap | unitLit | boolLit _ | lam _ | intLit _
                  | tupleLit _ | refineMk _ _ | lift _ | prop | propTrue
                  | propAnd _ _ | isTrue _ | trueIntro =>
                    simp [baseOfVal] at hBw
                have hNonPropCase :
                    (∃ s1 q1 s2 q2,
                      SemTyEquiv (SemTy.sortTy s1) T ∧
                      SemValEquiv (SemTy.sortTy s1) T q1 sv1 ∧
                      EvalValSem prog Δ lvl ρ v1 (SemTy.sortTy s1) q1 c1 ∧
                      SemTyEquiv (SemTy.sortTy s2) T ∧
                      SemValEquiv (SemTy.sortTy s2) T q2 sv2 ∧
                      EvalValSem prog Δ lvl ρ v2 (SemTy.sortTy s2) q2 c2) →
                    SemValEquiv T T sv1 sv2 := by
                  rintro ⟨s1, q1, s2, q2, hT1, hQ1, hEv1, hT2, hQ2, hEv2⟩
                  have hs := SemTyEquiv.sortTy_eq
                    (SemTyEquiv.trans hT1 (SemTyEquiv.symm hT2))
                  subst hs
                  have hq : q1 = q2 := by
                    cases s1 with
                    | s0 =>
                      have hU1 := SortedCode.pack_unpack .s0 q1
                      have hU2 := SortedCode.pack_unpack .s0 q2
                      cases hC1 : SortedCode.unpack .s0 q1 with
                      | s0 A1 =>
                        cases hC2 : SortedCode.unpack .s0 q2 with
                        | s0 A2 =>
                          have hEv1' := hEv1.cast (SemTyEquiv.refl _)
                            (by rw [← hU1, hC1]; exact SemValEquiv.refl _ _)
                          have hEv2' := hEv2.cast (SemTyEquiv.refl _)
                            (by rw [← hU2, hC2]; exact SemValEquiv.refl _ _)
                          have hNon := conv_space0_nonPropEq0_of ih hDefValid
                            hEnv
                            hB1 hB2 hBaseConv hP1 hP2 hPredConv hEv1' hEv2'
                          rw [← hU1, hC1, ← hU2, hC2]
                          exact SortedCode.pack_eq_of_nonPropEq0 hNon
                    | s1 =>
                      have hTyEq := hTySelf hDefValid hEnv hC0
                        (evalValSem_to_sort_ty hEv1)
                        (evalValSem_to_sort_ty hEv2)
                      rw [← SortedCode.pack_unpack .s1 q1,
                        ← SortedCode.pack_unpack .s1 q2]
                      exact SortedCode.pack_eq_of_equiv (by decide) hTyEq
                    | s2 =>
                      have hTyEq := hTySelf hDefValid hEnv hC0
                        (evalValSem_to_sort_ty hEv1)
                        (evalValSem_to_sort_ty hEv2)
                      rw [← SortedCode.pack_unpack .s2 q1,
                        ← SortedCode.pack_unpack .s2 q2]
                      exact SortedCode.pack_eq_of_equiv (by decide) hTyEq
                    | prop =>
                      have hTyEq := hTySelf hDefValid hEnv hC0
                        (evalValSem_to_sort_ty hEv1)
                        (evalValSem_to_sort_ty hEv2)
                      rw [← SortedCode.pack_unpack .prop q1,
                        ← SortedCode.pack_unpack .prop q2]
                      exact SortedCode.pack_eq_of_equiv (by decide) hTyEq
                  exact SemValEquiv.trans (SemTyEquiv.symm hT1) hT2
                    (SemValEquiv.symm hT1 hQ1) (hq ▸ hQ2)
                rcases hResolveNonNeu hV1 hB1 with ⟨n1, hV1Eq⟩ |
                    ⟨s1, q1, hT1, hQ1, hEv1⟩
                · rcases hResolveNonNeu hV2 hB2 with ⟨n2, hV2Eq⟩ |
                      ⟨s2, q2, hT2, hQ2, hEv2⟩
                  · subst hV1Eq; subst hV2Eq
                    obtain ⟨Tm1, svm1, hN1, hBm1⟩ :=
                      evalValSem_to_neu_base hProp hV1
                    obtain ⟨Tm2, svm2, hN2, hBm2⟩ :=
                      evalValSem_to_neu_base hProp hV2
                    cases fuel' with
                    | zero => simp [convBaseType] at hBaseConv
                    | succ f'' =>
                      have hNonBaseNeuCase :
                          (∀ m1, n1 ≠ .baseOf m1) →
                          (∀ m2, n2 ≠ .baseOf m2) →
                          SemValEquiv T T sv1 sv2 := by
                        intro hNoB1 hNoB2
                        have hB1Eq := baseOfVal_neu_not_baseOf hNoB1 hB1
                        have hB2Eq := baseOfVal_neu_not_baseOf hNoB2 hB2
                        subst hB1Eq; subst hB2Eq
                        unfold convBaseType at hBaseConv
                        obtain ⟨opt, hNC, hIs⟩ :=
                          except_bind_ok hBaseConv
                        cases opt with
                        | none => cases hIs
                        | some _ =>
                          cases f'' with
                          | zero => simp [convNeutral] at hNC
                          | succ f''' =>
                            unfold convNeutral at hNC
                            obtain ⟨opt', hNC', hR'⟩ :=
                              except_bind_ok hNC
                            cases opt' with
                            | none => cases hR'
                            | some ty' =>
                              cases ty' with
                              | space l =>
                                cases l with
                                | zero =>
                                  rcases ih.neu (by omega) hDefValid hEnv
                                      hNC' hN1 hN2 with
                                    hP | ⟨hTEq, hVEq, _⟩
                                  · exact False.elim
                                      (hBm1.toBaseEquiv.not_prop hProp hP)
                                  · exact baseValEquiv_to_base_valEq hProp
                                      hBm1 hBm2 hTEq hVEq
                                | succ _ => cases hR'
                              | _ => cases hR'
                      have hRest1 :
                          (∀ m1, n1 ≠ .baseOf m1) →
                          SemValEquiv T T sv1 sv2 := by
                        intro hNoB1
                        have hN2' := hN2
                        cases hN2' with
                        | baseOf hM2 _ _ _ =>
                          have hS2 : SemTyEquiv (SemTy.sortTy .s0) T := by
                            rcases hBm2.toBaseEquiv with h2 | ⟨A2, hTA2, _⟩
                            · exact h2
                            · exact False.elim (not_semTyEquiv_s0_sortTy A2
                                .s0 (SemTyEquiv.symm hTA2))
                          let q1 := (SemTyEquiv.symm hS2).transport sv1
                          have hQ1 : SemValEquiv (SemTy.sortTy .s0) T q1 sv1 :=
                            SemValEquiv.symm (SemTyEquiv.symm hS2)
                              ((SemTyEquiv.symm hS2).transport_spec sv1)
                          let q2 := (SemTyEquiv.symm hS2).transport sv2
                          have hQ2 : SemValEquiv (SemTy.sortTy .s0) T q2 sv2 :=
                            SemValEquiv.symm (SemTyEquiv.symm hS2)
                              ((SemTyEquiv.symm hS2).transport_spec sv2)
                          exact hNonPropCase ⟨.s0, q1, .s0, q2, hS2, hQ1,
                            hV1.cast (SemTyEquiv.symm hS2)
                              ((SemTyEquiv.symm hS2).transport_spec sv1),
                            hS2, hQ2, hV2.cast (SemTyEquiv.symm hS2)
                              ((SemTyEquiv.symm hS2).transport_spec sv2)⟩
                        | recApp _ hEq _ _ _ _ _ _ _ _ _ _ =>
                          exact hNonBaseNeuCase hNoB1 (fun m2 hEqB =>
                            foldl_app_head_ne (hEqB.symm.trans hEq)
                              (fun _ _ h => by cases h) (fun h => by cases h))
                        | _ =>
                          exact hNonBaseNeuCase hNoB1
                            (fun m2 hEq => by cases hEq)
                      have hN1' := hN1
                      cases hN1' with
                      | baseOf hM1 _ _ _ =>
                        have hS1 : SemTyEquiv (SemTy.sortTy .s0) T := by
                          rcases hBm1.toBaseEquiv with h1 | ⟨A1, hTA1, _⟩
                          · exact h1
                          · exact False.elim (not_semTyEquiv_s0_sortTy A1
                              .s0 (SemTyEquiv.symm hTA1))
                        let q1 := (SemTyEquiv.symm hS1).transport sv1
                        have hQ1 : SemValEquiv (SemTy.sortTy .s0) T q1 sv1 :=
                          SemValEquiv.symm (SemTyEquiv.symm hS1)
                            ((SemTyEquiv.symm hS1).transport_spec sv1)
                        let q2 := (SemTyEquiv.symm hS1).transport sv2
                        have hQ2 : SemValEquiv (SemTy.sortTy .s0) T q2 sv2 :=
                          SemValEquiv.symm (SemTyEquiv.symm hS1)
                            ((SemTyEquiv.symm hS1).transport_spec sv2)
                        exact hNonPropCase ⟨.s0, q1, .s0, q2, hS1, hQ1,
                          hV1.cast (SemTyEquiv.symm hS1)
                            ((SemTyEquiv.symm hS1).transport_spec sv1),
                          hS1, hQ2, hV2.cast (SemTyEquiv.symm hS1)
                            ((SemTyEquiv.symm hS1).transport_spec sv2)⟩
                      | recApp _ hEq _ _ _ _ _ _ _ _ _ _ =>
                        exact hRest1 (fun m1 hEqB =>
                          foldl_app_head_ne (hEqB.symm.trans hEq)
                            (fun _ _ h => by cases h) (fun h => by cases h))
                      | _ => exact hRest1 (fun m1 hEq => by cases hEq)
                  · subst hV1Eq
                    let q1 := (SemTyEquiv.symm hT2).transport sv1
                    have hQ1 : SemValEquiv (SemTy.sortTy s2) T q1 sv1 :=
                      SemValEquiv.symm (SemTyEquiv.symm hT2)
                        ((SemTyEquiv.symm hT2).transport_spec sv1)
                    exact hNonPropCase ⟨s2, q1, s2, q2, hT2, hQ1,
                      hV1.cast (SemTyEquiv.symm hT2)
                        ((SemTyEquiv.symm hT2).transport_spec sv1),
                      hT2, hQ2, hEv2⟩
                · rcases hResolveNonNeu hV2 hB2 with ⟨n2, hV2Eq⟩ |
                      ⟨s2, q2, hT2, hQ2, hEv2⟩
                  · subst hV2Eq
                    let q2 := (SemTyEquiv.symm hT1).transport sv2
                    have hQ2 : SemValEquiv (SemTy.sortTy s1) T q2 sv2 :=
                      SemValEquiv.symm (SemTyEquiv.symm hT1)
                        ((SemTyEquiv.symm hT1).transport_spec sv2)
                    exact hNonPropCase ⟨s1, q1, s1, q2, hT1, hQ1, hEv1,
                      hT1, hQ2, hV2.cast (SemTyEquiv.symm hT1)
                        ((SemTyEquiv.symm hT1).transport_spec sv2)⟩
                  · exact hNonPropCase ⟨s1, q1, s2, q2, hT1, hQ1, hEv1, hT2,
                      hQ2, hEv2⟩
        have hC0Match :
            (match v1, v2 with
            | .space l1, .space l2 => Except.ok (l1 == l2)
            | .prop, .prop => Except.ok true
            | .cap, .cap => Except.ok true
            | .capRef id1, .capRef id2 => Except.ok (id1 == id2)
            | _, _ => do
              let p1 ← isPropVal fuel' prog tyEnv v1
              let p2 ← isPropVal fuel' prog tyEnv v2
              if p1 && p2 then do
                let ok1 ← clauseSubset fuel' prog tyEnv v1 v2
                if !ok1 then .ok false
                else clauseSubset fuel' prog tyEnv v2 v1
              else if p1 || p2 then .ok false
              else do
                let b1 ← baseOfVal v1
                let b2 ← baseOfVal v2
                let baseOk ← convBaseType fuel' prog tyEnv b1 b2
                if !baseOk then .ok false
                else do
                  let fresh := Val.neu (.var tyEnv.length)
                  let tyEnv' := b1 :: tyEnv
                  let pr1 ← predOfVal fuel' prog v1 fresh
                  let pr2 ← predOfVal fuel' prog v2 fresh
                  conv fuel' prog tyEnv' .prop pr1 pr2) = .ok true := by
          have h := hC0
          unfold conv at h
          rw [show isPropVal fuel' prog tyEnv (.space 0) = .ok false from rfl,
            except_bind_ok_eq] at h
          dsimp only [Bool.false_eq_true, ↓reduceIte] at h
          exact h
        cases v1 with
        | space l1 =>
          cases v2 with
          | space l2 =>
            refine hTyFormPack (Or.inl ⟨l1, rfl⟩) (Or.inl ⟨l2, rfl⟩)
              hV1 hV2 (fun s q1 q2 _ hEv1 hEv2 => ?_)
            have hTyEq := hTySelf hDefValid hEnv hC0
              (evalValSem_to_sort_ty hEv1) (evalValSem_to_sort_ty hEv2)
            have hs0 : s ≠ .s0 := by
              obtain ⟨_, _, hRaw, hT, _⟩ := hEv1
              cases hRaw with
              | ofProp _ _ =>
                exact False.elim (not_isPropTy_sortTy s
                  ⟨_, SemTyEquiv.symm hT⟩)
              | space0 =>
                have h := SemTyEquiv.sortTy_eq hT; subst h; decide
              | space1 =>
                have h := SemTyEquiv.sortTy_eq hT; subst h; decide
            rw [← SortedCode.pack_unpack s q1,
              ← SortedCode.pack_unpack s q2]
            exact SortedCode.pack_eq_of_equiv hs0 hTyEq
          | _ => dsimp only at hC0Match; exact hSpace0NotForm hC0Match
        | prop =>
          cases v2 with
          | prop =>
            refine hTyFormPack
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
              hV1 hV2 (fun s q1 q2 _ hEv1 hEv2 => ?_)
            have hTyEq := hTySelf hDefValid hEnv hC0
              (evalValSem_to_sort_ty hEv1) (evalValSem_to_sort_ty hEv2)
            have hs0 : s ≠ .s0 := by
              obtain ⟨_, _, hRaw, hT, _⟩ := hEv1
              cases hRaw with
              | ofProp _ _ =>
                exact False.elim (not_isPropTy_sortTy s
                  ⟨_, SemTyEquiv.symm hT⟩)
              | prop =>
                have h := SemTyEquiv.sortTy_eq hT; subst h; decide
            rw [← SortedCode.pack_unpack s q1,
              ← SortedCode.pack_unpack s q2]
            exact SortedCode.pack_eq_of_equiv hs0 hTyEq
          | _ => dsimp only at hC0Match; exact hSpace0NotForm hC0Match
        | cap => exact False.elim (evalValSem_not_cap hProp hV1)
        | capRef _ => exact False.elim (evalValSem_not_capRef hProp hV1)
        | _ => dsimp only at hC0Match; exact hSpace0NotForm hC0Match
      have hWildcard :
          (match unrefineForConv v1, unrefineForConv v2 with
          | .space l1, .space l2 => Except.ok (l1 == l2)
          | .cap, .cap => Except.ok true
          | .intTy t1, .intTy t2 => Except.ok (t1 == t2)
          | .unitTy, .unitTy => Except.ok true
          | .unitLit, .unitLit => Except.ok true
          | .boolTy, .boolTy => Except.ok true
          | .boolLit b1, .boolLit b2 => Except.ok (b1 == b2)
          | .neverTy, .neverTy => Except.ok true
          | .capRef id1, .capRef id2 => Except.ok (id1 == id2)
          | .intLit a, .intLit b => Except.ok (a == b)
          | .lam c1, .lam c2 => do
            let fresh := Val.neu (.var tyEnv.length)
            let b1 ← applyClosure fuel' prog c1 fresh
            let b2 ← applyClosure fuel' prog c2 fresh
            conv fuel' prog (.space 0 :: tyEnv) (.space 0) b1 b2
          | .tupleLit es1, .tupleLit es2 =>
            convValList fuel' prog tyEnv es1 es2
          | .liftTy d1 t1, .liftTy d2 t2 =>
            if d1 != d2 then .ok false
            else conv fuel' prog tyEnv (.space 0) t1 t2
          | .lift a1, .lift a2 =>
            conv fuel' prog tyEnv (.space 0) a1 a2
          | .prop, .prop => .ok true
          | .neu n1, .neu n2 => do
            let res ← convNeutral fuel' prog tyEnv n1 n2
            .ok res.isSome
          | _, _ => .ok false) = .ok true →
          SemValEquiv T T sv1 sv2 := by
        intro hWC
        obtain ⟨B1, bv1, w1, hNotB1, hB1, hEv1, hUn1, hNoRef1⟩ :=
          evalValSem_unrefine_head hProp hV1
        obtain ⟨B2, bv2, w2, hNotB2, hB2, hEv2, hUn2, hNoRef2⟩ :=
          evalValSem_unrefine_head hProp hV2
        have hW_un : ∀ w, (∀ a pf, w ≠ .refineMk a pf) →
            (∀ es, w ≠ .tupleLit es) → (∀ n, w ≠ .neu n) →
            unrefineForConv w = w := by
          intro w h1 h2 h3
          cases w with
          | refineMk _ _ => exact False.elim (h1 _ _ rfl)
          | tupleLit _ => exact False.elim (h2 _ rfl)
          | neu _ => exact False.elim (h3 _ rfl)
          | _ => simp only [unrefineForConv]
        have hSortUn : ∀ {w : Val} {Bw : SemTy prog} {bvw : SemVal Bw}
            {cw : CVal},
            (∀ a pf, w ≠ .refineMk a pf) →
            ((∃ n, w = .space n) ∨ (∃ t, w = .intTy t) ∨ w = .unitTy ∨
              w = .boolTy ∨ w = .neverTy ∨ w = .prop ∨
              (∃ d t, w = .liftTy d t)) →
            EvalValSem prog Δ lvl ρ w Bw bvw cw →
            B1 = B1 →
            ((∃ n, v1 = .space n) ∨ (∃ t, v1 = .intTy t) ∨ v1 = .unitTy ∨
              v1 = .boolTy ∨ v1 = .neverTy ∨ v1 = .prop ∨
              (∃ d t, v1 = .liftTy d t)) ∨ True := fun _ _ _ _ => Or.inr trivial
        cases hU1 : unrefineForConv w1 with
        | space l1 =>
          cases hU2 : unrefineForConv w2 with
          | space l2 =>
            rw [hUn1, hUn2, hU1, hU2] at hWC
            simp only [Except.ok.injEq, beq_iff_eq] at hWC; subst hWC
            have hW1Eq : w1 = .space l1 := by
              cases w1 <;> simp only [unrefineForConv] at hU1 <;> first
                | exact hU1
                | exact False.elim (hNoRef1 _ _ rfl)
                | cases hU1
            have hW2Eq : w2 = .space l1 := by
              cases w2 <;> simp only [unrefineForConv] at hU2 <;> first
                | exact hU2
                | exact False.elim (hNoRef2 _ _ rfl)
                | cases hU2
            subst hW1Eq; subst hW2Eq
            obtain ⟨_, _, hRaw1, hT01, hV01⟩ := hEv1
            obtain ⟨_, _, hRaw2, hT02, hV02⟩ := hEv2
            cases hRaw1 with
            | ofProp _ _ => exact False.elim (hNotB1 ⟨_, SemTyEquiv.symm
                hT01⟩)
            | space0 =>
              cases hRaw2 with
              | ofProp _ _ => exact False.elim (hNotB2 ⟨_, SemTyEquiv.symm
                  hT02⟩)
              | space0 =>
                exact baseValEquiv_to_valEq (not_isPropTy_sortTy .s1)
                  (hB1.transRight (SemTyEquiv.symm hT01)
                    (SemValEquiv.symm hT01 hV01))
                  (hB2.transRight (SemTyEquiv.symm hT02)
                    (SemValEquiv.symm hT02 hV02))
                  (SemValEquiv.refl _ _)
            | space1 =>
              cases hRaw2 with
              | ofProp _ _ => exact False.elim (hNotB2 ⟨_, SemTyEquiv.symm
                  hT02⟩)
              | space1 =>
                exact baseValEquiv_to_valEq (not_isPropTy_sortTy .s2)
                  (hB1.transRight (SemTyEquiv.symm hT01)
                    (SemValEquiv.symm hT01 hV01))
                  (hB2.transRight (SemTyEquiv.symm hT02)
                    (SemValEquiv.symm hT02 hV02))
                  (SemValEquiv.refl _ _)
          | _ =>
            rw [hUn1, hUn2, hU1, hU2] at hWC
            dsimp only at hWC
            cases hWC
        | cap =>
          have hW1Eq : w1 = .cap := by
            cases w1 <;> simp only [unrefineForConv] at hU1 <;> try cases hU1
            · rfl
            · exact False.elim (hNoRef1 _ _ rfl)
          subst hW1Eq; exact False.elim (evalValSem_not_cap hNotB1 hEv1)
        | capRef id1 =>
          have hW1Eq : w1 = .capRef id1 := by
            cases w1 <;> simp only [unrefineForConv] at hU1 <;> try cases hU1
            · rfl
            · exact False.elim (hNoRef1 _ _ rfl)
          subst hW1Eq
          exact False.elim (evalValSem_not_capRef hNotB1 hEv1)
        | intTy t1 =>
          cases hU2 : unrefineForConv w2 with
          | intTy t2 =>
            rw [hUn1, hUn2, hU1, hU2] at hWC
            simp only [Except.ok.injEq, beq_iff_eq] at hWC; subst hWC
            have hW1Eq : w1 = .intTy t1 := by
              cases w1 <;> simp only [unrefineForConv] at hU1 <;> first
                | exact hU1
                | exact False.elim (hNoRef1 _ _ rfl)
                | cases hU1
            have hW2Eq : w2 = .intTy t1 := by
              cases w2 <;> simp only [unrefineForConv] at hU2 <;> first
                | exact hU2
                | exact False.elim (hNoRef2 _ _ rfl)
                | cases hU2
            subst hW1Eq; subst hW2Eq
            obtain ⟨_, _, hRaw1, hT01, hV01⟩ := hEv1
            obtain ⟨_, _, hRaw2, hT02, hV02⟩ := hEv2
            cases hRaw1 with
            | ofProp _ _ => exact False.elim (hNotB1 ⟨_, SemTyEquiv.symm
                hT01⟩)
            | intTy _ =>
              cases hRaw2 with
              | ofProp _ _ => exact False.elim (hNotB2 ⟨_, SemTyEquiv.symm
                  hT02⟩)
              | intTy _ =>
                exact baseValEquiv_to_valEq (not_isPropTy_sortTy .s0)
                  (hB1.transRight (SemTyEquiv.symm hT01)
                    (SemValEquiv.symm hT01 hV01))
                  (hB2.transRight (SemTyEquiv.symm hT02)
                    (SemValEquiv.symm hT02 hV02))
                  (SemValEquiv.refl _ _)
          | _ =>
            rw [hUn1, hUn2, hU1, hU2] at hWC
            dsimp only at hWC
            cases hWC
        | unitTy =>
          cases hU2 : unrefineForConv w2 with
          | unitTy =>
            have hW1Eq : w1 = .unitTy := by
              cases w1 <;> simp only [unrefineForConv] at hU1 <;> first
                | rfl
                | exact False.elim (hNoRef1 _ _ rfl)
                | cases hU1
            have hW2Eq : w2 = .unitTy := by
              cases w2 <;> simp only [unrefineForConv] at hU2 <;> first
                | rfl
                | exact False.elim (hNoRef2 _ _ rfl)
                | cases hU2
            subst hW1Eq; subst hW2Eq
            obtain ⟨s1, q1, hT1, hQ1, hEvS1⟩ := evalValSem_isSort_of_tyForm
              hNotB1 (Or.inr (Or.inr (Or.inl rfl))) hEv1
            obtain ⟨s2, q2, hT2, hQ2, hEvS2⟩ := evalValSem_isSort_of_tyForm
              hNotB2 (Or.inr (Or.inr (Or.inl rfl))) hEv2
            have hEq1 : B1 = B1 := rfl
            obtain ⟨_, _, hRaw1, hT01, hV01⟩ := hEvS1
            obtain ⟨_, _, hRaw2, hT02, hV02⟩ := hEvS2
            cases hRaw1 with
            | ofProp _ _ => exact False.elim (hNotB1 ⟨_, SemTyEquiv.symm
                (SemTyEquiv.trans hT01 hT1)⟩)
            | unitTy =>
              cases hRaw2 with
              | ofProp _ _ => exact False.elim (hNotB2 ⟨_, SemTyEquiv.symm
                  (SemTyEquiv.trans hT02 hT2)⟩)
              | unitTy =>
                exact baseValEquiv_to_valEq (B := SemTy.sortTy .s0)
                  (not_isPropTy_sortTy .s0)
                  (hB1.transRight (SemTyEquiv.symm hT1) (SemValEquiv.symm hT1
                    hQ1) |>.transRight (SemTyEquiv.symm hT01)
                    (SemValEquiv.symm hT01 hV01))
                  (hB2.transRight (SemTyEquiv.symm hT2) (SemValEquiv.symm hT2
                    hQ2) |>.transRight (SemTyEquiv.symm hT02)
                    (SemValEquiv.symm hT02 hV02))
                  (SemValEquiv.refl _ _)
          | _ =>
            rw [hUn1, hUn2, hU1, hU2] at hWC
            dsimp only at hWC
            cases hWC
        | boolTy =>
          cases hU2 : unrefineForConv w2 with
          | boolTy =>
            have hW1Eq : w1 = .boolTy := by
              cases w1 <;> simp only [unrefineForConv] at hU1 <;> first
                | rfl
                | exact False.elim (hNoRef1 _ _ rfl)
                | cases hU1
            have hW2Eq : w2 = .boolTy := by
              cases w2 <;> simp only [unrefineForConv] at hU2 <;> first
                | rfl
                | exact False.elim (hNoRef2 _ _ rfl)
                | cases hU2
            subst hW1Eq; subst hW2Eq
            obtain ⟨_, _, hRaw1, hT01, hV01⟩ := hEv1
            obtain ⟨_, _, hRaw2, hT02, hV02⟩ := hEv2
            cases hRaw1 with
            | ofProp _ _ => exact False.elim (hNotB1 ⟨_, SemTyEquiv.symm
                hT01⟩)
            | boolTy =>
              cases hRaw2 with
              | ofProp _ _ => exact False.elim (hNotB2 ⟨_, SemTyEquiv.symm
                  hT02⟩)
              | boolTy =>
                exact baseValEquiv_to_valEq (not_isPropTy_sortTy .s0)
                  (hB1.transRight (SemTyEquiv.symm hT01)
                    (SemValEquiv.symm hT01 hV01))
                  (hB2.transRight (SemTyEquiv.symm hT02)
                    (SemValEquiv.symm hT02 hV02))
                  (SemValEquiv.refl _ _)
          | _ =>
            rw [hUn1, hUn2, hU1, hU2] at hWC
            dsimp only at hWC
            cases hWC
        | neverTy =>
          cases hU2 : unrefineForConv w2 with
          | neverTy =>
            have hW1Eq : w1 = .neverTy := by
              cases w1 <;> simp only [unrefineForConv] at hU1 <;> first
                | rfl
                | exact False.elim (hNoRef1 _ _ rfl)
                | cases hU1
            have hW2Eq : w2 = .neverTy := by
              cases w2 <;> simp only [unrefineForConv] at hU2 <;> first
                | rfl
                | exact False.elim (hNoRef2 _ _ rfl)
                | cases hU2
            subst hW1Eq; subst hW2Eq
            obtain ⟨_, _, hRaw1, hT01, hV01⟩ := hEv1
            obtain ⟨_, _, hRaw2, hT02, hV02⟩ := hEv2
            cases hRaw1 with
            | ofProp _ _ => exact False.elim (hNotB1 ⟨_, SemTyEquiv.symm
                hT01⟩)
            | neverTy =>
              cases hRaw2 with
              | ofProp _ _ => exact False.elim (hNotB2 ⟨_, SemTyEquiv.symm
                  hT02⟩)
              | neverTy =>
                exact baseValEquiv_to_valEq (not_isPropTy_sortTy .s0)
                  (hB1.transRight (SemTyEquiv.symm hT01)
                    (SemValEquiv.symm hT01 hV01))
                  (hB2.transRight (SemTyEquiv.symm hT02)
                    (SemValEquiv.symm hT02 hV02))
                  (SemValEquiv.refl _ _)
          | _ =>
            rw [hUn1, hUn2, hU1, hU2] at hWC
            dsimp only at hWC
            cases hWC
        | prop =>
          cases hU2 : unrefineForConv w2 with
          | prop =>
            have hW1Eq : w1 = .prop := by
              cases w1 <;> simp only [unrefineForConv] at hU1 <;> first
                | rfl
                | exact False.elim (hNoRef1 _ _ rfl)
                | cases hU1
            have hW2Eq : w2 = .prop := by
              cases w2 <;> simp only [unrefineForConv] at hU2 <;> first
                | rfl
                | exact False.elim (hNoRef2 _ _ rfl)
                | cases hU2
            subst hW1Eq; subst hW2Eq
            obtain ⟨_, _, hRaw1, hT01, hV01⟩ := hEv1
            obtain ⟨_, _, hRaw2, hT02, hV02⟩ := hEv2
            cases hRaw1 with
            | ofProp _ _ => exact False.elim (hNotB1 ⟨_, SemTyEquiv.symm
                hT01⟩)
            | prop =>
              cases hRaw2 with
              | ofProp _ _ => exact False.elim (hNotB2 ⟨_, SemTyEquiv.symm
                  hT02⟩)
              | prop =>
                exact baseValEquiv_to_valEq (not_isPropTy_sortTy .s1)
                  (hB1.transRight (SemTyEquiv.symm hT01)
                    (SemValEquiv.symm hT01 hV01))
                  (hB2.transRight (SemTyEquiv.symm hT02)
                    (SemValEquiv.symm hT02 hV02))
                  (SemValEquiv.refl _ _)
          | _ =>
            rw [hUn1, hUn2, hU1, hU2] at hWC
            dsimp only at hWC
            cases hWC
        | liftTy d1 t1 =>
          cases hU2 : unrefineForConv w2 with
          | liftTy d2 t2 =>
            rw [hUn1, hUn2, hU1, hU2] at hWC
            dsimp only at hWC
            split at hWC
            · cases hWC
            · rename_i hNe
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hNe
              subst hNe
              have hW1Eq : w1 = .liftTy d1 t1 := by
                cases w1 <;> simp only [unrefineForConv] at hU1 <;> first
                  | exact hU1
                  | exact False.elim (hNoRef1 _ _ rfl)
                  | cases hU1
              have hW2Eq : w2 = .liftTy d1 t2 := by
                cases w2 <;> simp only [unrefineForConv] at hU2 <;> first
                  | exact hU2
                  | exact False.elim (hNoRef2 _ _ rfl)
                  | cases hU2
              subst hW1Eq; subst hW2Eq
              obtain ⟨_, _, hRaw1, hT01, hV01⟩ := hEv1
              obtain ⟨_, _, hRaw2, hT02, hV02⟩ := hEv2
              cases hRaw1 with
              | ofProp _ _ => exact False.elim (hNotB1 ⟨_, SemTyEquiv.symm
                  hT01⟩)
              | @liftTy sA1 sO1 _ _ _ _ _ A1 hL1 hIn1 hTt1 hVt1 =>
                cases hRaw2 with
                | ofProp _ _ => exact False.elim (hNotB2 ⟨_, SemTyEquiv.symm
                    hT02⟩)
                | @liftTy sA2 sO2 _ _ _ _ _ A2 hL2 hIn2 hTt2 hVt2 =>
                  have hB1S := hB1.transRight (SemTyEquiv.symm hT01)
                    (SemValEquiv.symm hT01 hV01)
                  have hB2S := hB2.transRight (SemTyEquiv.symm hT02)
                    (SemValEquiv.symm hT02 hV02)
                  have hS12 : SemTyEquiv (SemTy.sortTy (prog := prog) sO1)
                      (SemTy.sortTy (prog := prog) sO2) := by
                    rcases hB1S.toBaseEquiv with h1 | ⟨A1', h1a, h1b⟩
                    · rcases hB2S.toBaseEquiv with h2 | ⟨A2', h2a, h2b⟩
                      · exact SemTyEquiv.trans (SemTyEquiv.symm h1) h2
                      · exact False.elim (not_semTyEquiv_s0_sortTy _ _ h2b)
                    · exact False.elim (not_semTyEquiv_s0_sortTy _ _ h1b)
                  have hsEq := SemTyEquiv.sortTy_eq hS12; subst hsEq
                  have hInEq := ih.ty (Nat.lt_succ_self _) hDefValid hEnv hWC
                    (.sort ⟨_, _, hIn1, hTt1, hVt1⟩ (SortedCode.unpack_pack
                      A1))
                    (.sort ⟨_, _, hIn2, hTt2, hVt2⟩ (SortedCode.unpack_pack
                      A2))
                  have hLiftEq := SortedCode.mkLift_equiv d1 d1 hL1 hL2 hInEq
                  have hPack : (SortedCode.mkLift d1 A1 hL1).pack =
                      (SortedCode.mkLift d1 A2 hL2).pack := by
                    cases sO1 with
                    | s0 =>
                      cases d1 with
                      | succ n =>
                        cases sA1 <;> rcases n with _ | _ | _ <;> cases hL1
                      | zero =>
                        cases sA1 <;> try cases hL1
                        cases sA2 <;> try cases hL2
                        cases A1 with | s0 B1 =>
                        cases A2 with | s0 B2 =>
                        have hBaseEq : BaseEq0 (.lift0 B1.2) (.lift0 B2.2) :=
                          hInEq
                        have hNon : NonPropEq0 ⟨_, .base (.lift0 B1.2)⟩
                            ⟨_, .base (.lift0 B2.2)⟩ :=
                          nonPropEq0_of_base_pred _ _ hBaseEq (fun _ _ _ =>
                            EqProp.refl _)
                        exact SortedCode.pack_eq_of_nonPropEq0 hNon
                    | s1 | s2 | prop =>
                      rw [← SortedCode.pack_unpack _
                          (SortedCode.mkLift d1 A1 hL1).pack,
                        ← SortedCode.pack_unpack _
                          (SortedCode.mkLift d1 A2 hL2).pack]
                      exact SortedCode.pack_eq_of_equiv (by decide)
                        (SemTyEquiv.trans (SortedCode.unpack_pack _)
                          (SemTyEquiv.trans hLiftEq (SemTyEquiv.symm
                            (SortedCode.unpack_pack _))))
                  exact baseValEquiv_to_valEq (not_isPropTy_sortTy sO1)
                    hB1S hB2S (hPack ▸ SemValEquiv.refl _ _)
          | _ =>
            rw [hUn1, hUn2, hU1, hU2] at hWC
            dsimp only at hWC
            cases hWC
        | unitLit =>
          cases hU2 : unrefineForConv w2 with
          | unitLit =>
            have hW1Eq : w1 = .unitLit := by
              cases w1 <;> simp only [unrefineForConv] at hU1 <;> first
                | rfl
                | exact False.elim (hNoRef1 _ _ rfl)
                | cases hU1
            have hW2Eq : w2 = .unitLit := by
              cases w2 <;> simp only [unrefineForConv] at hU2 <;> first
                | rfl
                | exact False.elim (hNoRef2 _ _ rfl)
                | cases hU2
            subst hW1Eq; subst hW2Eq
            obtain ⟨hT1, hU1'⟩ := evalValSem_inv_unitLit hNotB1 hEv1
            obtain ⟨hT2, hU2'⟩ := evalValSem_inv_unitLit hNotB2 hEv2
            exact baseValEquiv_to_valEq not_isPropTy_unit
              (hB1.transRight (SemTyEquiv.symm hT1)
                (SemValEquiv.symm hT1 hU1'))
              (hB2.transRight (SemTyEquiv.symm hT2)
                (SemValEquiv.symm hT2 hU2'))
              (SemValEquiv.refl _ _)
          | _ =>
            rw [hUn1, hUn2, hU1, hU2] at hWC
            dsimp only at hWC
            cases hWC
        | boolLit b1 =>
          cases hU2 : unrefineForConv w2 with
          | boolLit b2 =>
            rw [hUn1, hUn2, hU1, hU2] at hWC
            simp only [Except.ok.injEq, beq_iff_eq] at hWC; subst hWC
            have hW1Eq : w1 = .boolLit b1 := by
              cases w1 <;> simp only [unrefineForConv] at hU1 <;> first
                | exact hU1
                | exact False.elim (hNoRef1 _ _ rfl)
                | cases hU1
            have hW2Eq : w2 = .boolLit b1 := by
              cases w2 <;> simp only [unrefineForConv] at hU2 <;> first
                | exact hU2
                | exact False.elim (hNoRef2 _ _ rfl)
                | cases hU2
            subst hW1Eq; subst hW2Eq
            obtain ⟨hT1, hB1'⟩ := evalValSem_inv_boolLit hNotB1 hEv1
            obtain ⟨hT2, hB2'⟩ := evalValSem_inv_boolLit hNotB2 hEv2
            exact baseValEquiv_to_valEq not_isPropTy_bool
              (hB1.transRight (SemTyEquiv.symm hT1)
                (SemValEquiv.symm hT1 hB1'))
              (hB2.transRight (SemTyEquiv.symm hT2)
                (SemValEquiv.symm hT2 hB2'))
              (SemValEquiv.refl _ _)
          | _ =>
            rw [hUn1, hUn2, hU1, hU2] at hWC
            dsimp only at hWC
            cases hWC
        | intLit a1 =>
          cases hU2 : unrefineForConv w2 with
          | intLit a2 =>
            rw [hUn1, hUn2, hU1, hU2] at hWC
            simp only [Except.ok.injEq, beq_iff_eq] at hWC; subst hWC
            have hW1Eq : w1 = .intLit a1 := by
              cases w1 <;> simp only [unrefineForConv] at hU1 <;> first
                | exact hU1
                | exact False.elim (hNoRef1 _ _ rfl)
                | cases hU1
            have hW2Eq : w2 = .intLit a1 := by
              cases w2 <;> simp only [unrefineForConv] at hU2 <;> first
                | exact hU2
                | exact False.elim (hNoRef2 _ _ rfl)
                | cases hU2
            subst hW1Eq; subst hW2Eq
            obtain ⟨hT1, hW1'⟩ := evalValSem_inv_intLit hNotB1 hEv1
            obtain ⟨hT2, hW2'⟩ := evalValSem_inv_intLit hNotB2 hEv2
            exact baseValEquiv_to_valEq (not_isPropTy_int a1.ty)
              (hB1.transRight (SemTyEquiv.symm hT1)
                (SemValEquiv.symm hT1 hW1'))
              (hB2.transRight (SemTyEquiv.symm hT2)
                (SemValEquiv.symm hT2 hW2'))
              (SemValEquiv.refl _ _)
          | _ =>
            rw [hUn1, hUn2, hU1, hU2] at hWC
            dsimp only at hWC
            cases hWC
        | lam cl1 =>
          cases hU2 : unrefineForConv w2 with
          | lam cl2 =>
            rw [hUn1, hUn2, hU1, hU2] at hWC
            dsimp only at hWC
            obtain ⟨bv1', hApp1, h1⟩ := except_bind_ok hWC
            obtain ⟨bv2', hApp2, hBodyC⟩ := except_bind_ok h1
            have hW1Eq : w1 = .lam cl1 := by
              cases w1 <;> simp only [unrefineForConv] at hU1 <;> first
                | exact hU1
                | exact False.elim (hNoRef1 _ _ rfl)
                | cases hU1
            have hW2Eq : w2 = .lam cl2 := by
              cases w2 <;> simp only [unrefineForConv] at hU2 <;> first
                | exact hU2
                | exact False.elim (hNoRef2 _ _ rfl)
                | cases hU2
            subst hW1Eq; subst hW2Eq
            rcases cl1 with ⟨e1, b1⟩
            rcases cl2 with ⟨e2, b2⟩
            obtain ⟨sA1, sB1, A1, B1, sEnv1, f1, cRes1, hNotP1, hE1, hL1,
              hT1, hF1⟩ := evalValSem_inv_lam_nonprop hNotB1 hEv1
            obtain ⟨sA2, sB2, A2, B2, sEnv2, f2, cRes2, hNotP2, hE2, hL2,
              hT2, hF2⟩ := evalValSem_inv_lam_nonprop hNotB2 hEv2
            have hB1Pi := hB1.transRight (SemTyEquiv.symm hT1)
              (SemValEquiv.symm hT1 hF1)
            have hB2Pi := hB2.transRight (SemTyEquiv.symm hT2)
              (SemValEquiv.symm hT2 hF2)
            have hPi12 : SemTyEquiv (SemTy.ofSorted (SortedCode.mkPi A1 B1))
                (SemTy.ofSorted (SortedCode.mkPi A2 B2)) := by
              rcases hB1Pi.toBaseEquiv with h1 | ⟨A1', h1a, h1b⟩ <;>
              rcases hB2Pi.toBaseEquiv with h2 | ⟨A2', h2a, h2b⟩
              · exact SemTyEquiv.trans (SemTyEquiv.symm h1) h2
              · have hTgt := IsBaseTarget.mkPi A1 B1 hNotP1
                have hEq2 := hTgt.2 A2' (SemTyEquiv.trans
                  (SemTyEquiv.symm h2a) h1)
                exact SemTyEquiv.trans (SemTyEquiv.symm hEq2) h2b
              · have hTgt := IsBaseTarget.mkPi A2 B2 hNotP2
                have hEq1 := hTgt.2 A1' (SemTyEquiv.trans
                  (SemTyEquiv.symm h1a) h2)
                exact SemTyEquiv.symm (SemTyEquiv.trans
                  (SemTyEquiv.symm hEq1) h1b)
              · have hEqA := SemTyEquiv.trans (SemTyEquiv.symm h1a) h2a
                have hNotA1' : ¬ IsPropTy (SemTy.ofSorted (.s0 A1')) :=
                  fun hp => hNotP1
                    (((SortedCode.isProp_mkBaseOf_iff A1').mpr hp).of_equiv
                      h1b)
                have hBase12 := SortedCode.mkBaseOf_equiv_notProp hNotA1' hEqA
                exact SemTyEquiv.trans (SemTyEquiv.symm h1b)
                  (SemTyEquiv.trans hBase12 h2b)
            obtain ⟨hDomEq, hCodEq⟩ :=
              SortedCode.mkPi_equiv_inv hNotP1 hPi12
            let f2' := (SemTyEquiv.symm hPi12).transport f2
            have hF2' : SemValEquiv (SemTy.ofSorted (SortedCode.mkPi A2 B2))
                (SemTy.ofSorted (SortedCode.mkPi A1 B1)) f2 f2' :=
              (SemTyEquiv.symm hPi12).transport_spec f2
            have hF1F2' : SemValEquiv (SemTy.ofSorted (SortedCode.mkPi A1 B1))
                (SemTy.ofSorted (SortedCode.mkPi A1 B1)) f1 f2' := by
              refine (SortedCode.mkPi_valEq_iff f1 f2').mpr (fun a1 => ?_)
              let a2 := hDomEq.transport a1
              have hArgV : SemValEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2)
                  a1 a2 := hDomEq.transport_spec a1
              obtain ⟨cA, hRel1⟩ := (SemTy.ofSorted A1).toSemType.realized a1
              have hRel2 : (SemTy.ofSorted A2).toSemType.valRel cA a2 :=
                (hArgV.valRelIff hDomEq cA).mp hRel1
              let e : SemEntry prog := ⟨SemTy.ofSorted A1, a1, cA, hRel1⟩
              have hEnv' := hEnv.push (e := e) (ty := .space 0) (Or.inl rfl)
              have hFresh1 : EvalValSem prog Δ (lvl + 1)
                  (updateAssign ρ lvl e) (.neu (.var tyEnv.length))
                  (SemTy.ofSorted A1) a1 cA := by
                rw [hEnv.1]; exact EvalValSem.freshVar e
              have hFresh2 := EvalValSem.cast hFresh1 hDomEq hArgV
              have hEvC1 := applyClosure_sound_sem hDefValid hRel1 hApp1
                (hE1.extend e) hFresh1 (hL1 a1 cA hRel1)
              have hEvC2 := applyClosure_sound_sem hDefValid hRel2 hApp2
                (hE2.extend e) hFresh2 (hL2 a2 cA hRel2)
              have hCodSym := SemTyEquiv.symm (hCodEq a1 a2 hArgV)
              let y2' := hCodSym.transport (SortedCode.mkPi_app f2 a2)
              have hY2' : SemValEquiv (SemTy.ofSorted (B2 a2))
                  (SemTy.ofSorted (B1 a1)) (SortedCode.mkPi_app f2 a2) y2' :=
                hCodSym.transport_spec _
              have hConvV := ih.val (Nat.lt_succ_self _) hDefValid hEnv' hBodyC
                (Or.inl rfl)
                hEvC1 (EvalValSem.cast hEvC2 hCodSym hY2')
              have hAppF2' := SortedCode.mkPi_valEq_app hNotP2
                (SemTyEquiv.symm hPi12) hF2' (SemValEquiv.symm hDomEq hArgV)
              have hEq12 : SemValEquiv (SemTy.ofSorted (B1 a1))
                  (SemTy.ofSorted (B1 a1))
                  (SortedCode.mkPi_app f1 a1) (SortedCode.mkPi_app f2' a1) :=
                SemValEquiv.trans (SemTyEquiv.refl _) (SemTyEquiv.refl _)
                  hConvV (SemValEquiv.trans (SemTyEquiv.symm hCodSym) hCodSym
                    (SemValEquiv.symm hCodSym hY2') hAppF2')
              exact SemValEquiv.eq_of_same hEq12
            exact baseValEquiv_to_valEq hNotP1 hB1Pi
              (hB2Pi.transRight (SemTyEquiv.symm hPi12) hF2') hF1F2'
          | _ =>
            rw [hUn1, hUn2, hU1, hU2] at hWC
            dsimp only at hWC
            cases hWC
        | tupleLit es1 =>
          cases hU2 : unrefineForConv w2 with
          | tupleLit es2 =>
            rw [hUn1, hUn2, hU1, hU2] at hWC
            obtain ⟨A1, n1, T01, vT1, x1, cs1, yBase1, hp1, hA1T, hSv1,
                hBase1Tup, hVal1Tup, hEl1⟩ :=
              evalValSem_tupleLit_inv hProp hV1 (by rw [hUn1, hU1])
            obtain ⟨A2, n2, T02, vT2, x2, cs2, yBase2, hp2, hA2T, hSv2,
                hBase2Tup, hVal2Tup, hEl2⟩ :=
              evalValSem_tupleLit_inv hProp hV2 (by rw [hUn2, hU2])
            have hA12 : SemTyEquiv (SemTy.ofSorted (.s0 A1))
                (SemTy.ofSorted (.s0 A2)) :=
              SemTyEquiv.trans hA1T (SemTyEquiv.symm hA2T)
            have hNotA1 : ¬ IsPropTy (SemTy.ofSorted (.s0 A1)) :=
              fun hp => hProp (hp.of_equiv hA1T)
            have hNotA2 : ¬ IsPropTy (SemTy.ofSorted (.s0 A2)) :=
              fun hp => hProp (hp.of_equiv hA2T)
            have hBaseEq : SemTyEquiv
                (SemTy.ofSorted (SortedCode.mkTuple n1 vT1))
                (SemTy.ofSorted (SortedCode.mkTuple n2 vT2)) :=
              SemTyEquiv.trans (SemTyEquiv.symm hBase1Tup)
                (SemTyEquiv.trans (SortedCode.mkBaseOf_equiv_notProp hNotA1
                  hA12) hBase2Tup)
            have hn12 : n1 + 2 = n2 + 2 :=
              (evalValTupleElems_length hEl1).symm.trans
                ((convValList_length_eq hWC).trans
                  (evalValTupleElems_length hEl2))
            have hnEq : n1 = n2 := by omega
            subst hnEq
            have hTEq : TailEq0 vT1 vT2 :=
              (nonPropEq0_of_notProp (SortedCode.not_isPropTy_tuple n1 vT1)
                (SortedCode.not_isPropTy_tuple n1 vT2) hBaseEq).1
            have hTVal := convValList_sound_of ih hDefValid hEnv hWC hTEq
              hEl1 hEl2
            have hBV := baseView0_valEq (b1 := .tuple n1 vT1)
              (b2 := .tuple n1 vT2) hTEq hTVal
            have hY12 := SemValEquiv.trans hBase1Tup
              (SemTyEquiv.trans hBaseEq (SemTyEquiv.symm hBase2Tup))
              hVal1Tup
              (SemValEquiv.trans hBaseEq (SemTyEquiv.symm hBase2Tup) hBV
                (SemValEquiv.symm hBase2Tup hVal2Tup))
            have hNon := nonPropEq0_of_notProp hNotA1 hNotA2 hA12
            have hRef := SortedCode.mkRefineMk_valEq hNon hY12 hp1 hp2
            exact SemValEquiv.trans (SemTyEquiv.symm hA1T) hA1T
              (SemValEquiv.symm hA1T hSv1)
              (SemValEquiv.trans hA12 hA2T hRef hSv2)
          | _ =>
            rw [hUn1, hUn2, hU1, hU2] at hWC
            dsimp only at hWC
            cases hWC
        | lift a1 =>
          cases hU2 : unrefineForConv w2 with
          | lift a2 =>
            rw [hUn1, hUn2, hU1, hU2] at hWC
            have hW1Eq : w1 = .lift a1 := by
              cases w1 <;> simp only [unrefineForConv] at hU1 <;> first
                | exact hU1
                | exact False.elim (hNoRef1 _ _ rfl)
                | cases hU1
            have hW2Eq : w2 = .lift a2 := by
              cases w2 <;> simp only [unrefineForConv] at hU2 <;> first
                | exact hU2
                | exact False.elim (hNoRef2 _ _ rfl)
                | cases hU2
            subst hW1Eq; subst hW2Eq
            obtain ⟨sA1, sO1, d1, A1, hL1, va1, cA1, hEvA1, hT1, hU1'⟩ :=
              evalValSem_inv_lift_nonprop hNotB1 hEv1
            obtain ⟨sA2, sO2, d2, A2, hL2, va2, cA2, hEvA2, hT2, hU2'⟩ :=
              evalValSem_inv_lift_nonprop hNotB2 hEv2
            have hB1L := hB1.transRight (SemTyEquiv.symm hT1)
              (SemValEquiv.symm hT1 hU1')
            have hB2L := hB2.transRight (SemTyEquiv.symm hT2)
              (SemValEquiv.symm hT2 hU2')
            have hNotL1 := not_isPropTy_lift d1 A1 hL1
            have hNotL2 := not_isPropTy_lift d2 A2 hL2
            have hLift12 : SemTyEquiv
                (SemTy.ofSorted (SortedCode.mkLift d1 A1 hL1))
                (SemTy.ofSorted (SortedCode.mkLift d2 A2 hL2)) := by
              rcases hB1L.toBaseEquiv with h1 | ⟨A1', h1a, h1b⟩ <;>
              rcases hB2L.toBaseEquiv with h2 | ⟨A2', h2a, h2b⟩
              · exact SemTyEquiv.trans (SemTyEquiv.symm h1) h2
              · have hTgt := IsBaseTarget.mkLift d1 A1 hL1
                exact SemTyEquiv.trans (SemTyEquiv.symm
                  (hTgt.2 A2' (SemTyEquiv.trans (SemTyEquiv.symm h2a) h1)))
                  h2b
              · have hTgt := IsBaseTarget.mkLift d2 A2 hL2
                exact SemTyEquiv.symm (SemTyEquiv.trans (SemTyEquiv.symm
                  (hTgt.2 A1' (SemTyEquiv.trans (SemTyEquiv.symm h1a) h2)))
                  h1b)
              · have hEqA := SemTyEquiv.trans (SemTyEquiv.symm h1a) h2a
                have hNot1' := (IsBaseTarget.mkLift d1 A1 hL1).1
                have hNotA1' : ¬ IsPropTy (SemTy.ofSorted (.s0 A1')) :=
                  fun hp => hNot1'
                    (((SortedCode.isProp_mkBaseOf_iff A1').mpr hp).of_equiv
                      h1b)
                exact SemTyEquiv.trans (SemTyEquiv.symm h1b)
                  (SemTyEquiv.trans (SortedCode.mkBaseOf_equiv_notProp hNotA1'
                    hEqA) h2b)
            have hInEq := SortedCode.mkLift_equiv_inv hLift12
            let x2' := (SemTyEquiv.symm hLift12).transport
              (SortedCode.mkLift_up d2 hL2 va2)
            have hX2' : SemValEquiv
                (SemTy.ofSorted (SortedCode.mkLift d2 A2 hL2))
                (SemTy.ofSorted (SortedCode.mkLift d1 A1 hL1))
                (SortedCode.mkLift_up d2 hL2 va2) x2' :=
              (SemTyEquiv.symm hLift12).transport_spec _
            have hDownProj := SortedCode.mkLift_valEq_down
              (SemTyEquiv.symm hLift12) hX2'
            rw [SortedCode.mkLift_down_up d2 hL2 va2] at hDownProj
            have hInSym := SemTyEquiv.symm hInEq
            let va2' := hInSym.transport va2
            have hVa2' : SemValEquiv (SemTy.ofSorted A2) (SemTy.ofSorted A1)
                va2 va2' := hInSym.transport_spec va2
            have hConvA := ih.val (Nat.lt_succ_self _) hDefValid hEnv hWC
              (Or.inl rfl)
              hEvA1 (EvalValSem.cast hEvA2 hInSym hVa2')
            have hVaEq : SemValEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2)
                va1 va2 :=
              SemValEquiv.trans (SemTyEquiv.refl _) hInEq hConvA
                (SemValEquiv.symm hInSym hVa2')
            have hDownEq : SortedCode.mkLift_down
                (SortedCode.mkLift_up d1 hL1 va1) =
                SortedCode.mkLift_down x2' := by
              rw [SortedCode.mkLift_down_up d1 hL1 va1]
              exact SemValEquiv.eq_of_same (SemValEquiv.trans hInEq hInSym
                hVaEq hDownProj)
            have hLiftV' := SortedCode.mkLift_valEq_of_down hDownEq
            exact baseValEquiv_to_valEq hNotL1 hB1L
              (hB2L.transRight (SemTyEquiv.symm hLift12) hX2') hLiftV'
          | _ =>
            rw [hUn1, hUn2, hU1, hU2] at hWC
            dsimp only at hWC
            cases hWC
        | neu n1 =>
          cases hU2 : unrefineForConv w2 with
          | neu n2 =>
            rw [hUn1, hUn2, hU1, hU2] at hWC
            obtain ⟨opt, hNeuConv, hIsSome⟩ := except_bind_ok hWC
            cases opt with
            | none => cases hIsSome
            | some _ =>
              have hW1N : ∃ m1, w1 = .neu m1 ∧ n1 = stripUnrefineNeu m1 := by
                cases w1 with
                | neu m1 => exact ⟨m1, rfl, by simpa [unrefineForConv] using
                    hU1.symm⟩
                | refineMk _ _ => exact False.elim (hNoRef1 _ _ rfl)
                | _ => simp [unrefineForConv] at hU1
              have hW2N : ∃ m2, w2 = .neu m2 ∧ n2 = stripUnrefineNeu m2 := by
                cases w2 with
                | neu m2 => exact ⟨m2, rfl, by simpa [unrefineForConv] using
                    hU2.symm⟩
                | refineMk _ _ => exact False.elim (hNoRef2 _ _ rfl)
                | _ => simp [unrefineForConv] at hU2
              obtain ⟨m1, rfl, rfl⟩ := hW1N
              obtain ⟨m2, rfl, rfl⟩ := hW2N
              obtain ⟨Tm1, svm1, hN1, hBm1⟩ :=
                evalValSem_to_neu_base hNotB1 hEv1
              obtain ⟨Tm2, svm2, hN2, hBm2⟩ :=
                evalValSem_to_neu_base hNotB2 hEv2
              obtain ⟨T1', sv1', hS1', hSB1⟩ :=
                evalNeuSem_stripUnrefineNeu hN1 hBm1 hNotB1
              obtain ⟨T2', sv2', hS2', hSB2⟩ :=
                evalNeuSem_stripUnrefineNeu hN2 hBm2 hNotB2
              rcases ih.neu (by omega) hDefValid hEnv hNeuConv hS1' hS2' with
                hP | ⟨hTEq, hVEq, _⟩
              · exact False.elim (hSB1.toBaseEquiv.not_prop hNotB1 hP)
              · exact baseValEquiv_conv_neu_pair hNotB1 hNotB2 hB1 hB2 hSB1
                  hSB2 hTEq hVEq
          | _ =>
            rw [hUn1, hUn2, hU1, hU2] at hWC
            dsimp only at hWC
            cases hWC
        | refineMk _ _ =>
          exfalso
          cases w1 <;> simp only [unrefineForConv] at hU1 <;> try cases hU1
          exact hNoRef1 _ _ rfl
        | _ =>
          rw [hUn1, hUn2, hU1] at hWC
          dsimp only at hWC
          cases hWC
      cases ty with
      | prop =>
        obtain ⟨ok1, hSub1, hSub2⟩ := except_bind_ok hRest
        cases ok1
        · cases hSub2
        · rcases hTy with hAbs | hTySem
          · cases hAbs
          · have hPEq := evalTySem_inv_base.2.2.2.2 hTySem
            have hS1 := SemTyEquiv.symm hPEq
            let q1 := hS1.transport sv1
            let q2 := hS1.transport sv2
            have hQ1 : SemValEquiv T (SemTy.sortTy .prop) sv1 q1 :=
              hS1.transport_spec sv1
            have hQ2 : SemValEquiv T (SemTy.sortTy .prop) sv2 q2 :=
              hS1.transport_spec sv2
            have hEv1 := EvalValSem.cast hV1 hS1 hQ1
            have hEv2 := EvalValSem.cast hV2 hS1 hQ2
            change EvalValSem prog Δ lvl ρ v1 (SemTy.sortTy .prop) q1 c1 at hEv1
            change EvalValSem prog Δ lvl ρ v2 (SemTy.sortTy .prop) q2 c2 at hEv2
            cases hU1 : SortedCode.unpack .prop q1 with
            | prop P1 =>
              cases hU2 : SortedCode.unpack .prop q2 with
              | prop P2 =>
                have hP1 := SortedCode.pack_unpack .prop q1
                have hP2 := SortedCode.pack_unpack .prop q2
                rw [hU1] at hP1; rw [hU2] at hP2
                have hEqP := clauseSubset_pair_sound_of
                  (ih.down (Nat.le_of_lt (Nat.lt_succ_self _))) hDefValid hEnv
                  hSub1
                  hSub2 (.sort (hP1 ▸ hEv1) (SortedCode.unpack_pack _))
                  (.sort (hP2 ▸ hEv2) (SortedCode.unpack_pack _))
                have hPack : (SortedCode.prop (prog := prog) P1).pack =
                    (SortedCode.prop (prog := prog) P2).pack :=
                  SortedCode.pack_eq_of_equiv (by decide)
                    ((SemTyEquiv.prop_iff_eqProp (prog := prog)).mpr hEqP)
                have hqq : q1 = q2 := by rw [← hP1, ← hP2, hPack]
                exact SemValEquiv.trans hS1 hPEq hQ1
                  (hqq ▸ SemValEquiv.symm hS1 hQ2)
      | space l =>
        cases l with
        | zero =>
          exact hSpace0Sort (by
            unfold conv
            rw [hTyProp]; exact hRest)
        | succ _ => exact hWildcard hRest
      | pi k m domTy cod =>
        rcases hTy with hAbs | hTySem
        · cases hAbs
        · rcases cod with ⟨clEnv, codBody⟩
          obtain ⟨codTy, hCodApp, h1⟩ := except_bind_ok hRest
          obtain ⟨lhs, hLhsApp, h2⟩ := except_bind_ok h1
          obtain ⟨rhs, hRhsApp, hResConv⟩ := except_bind_ok h2
          obtain ⟨_, sA, sB, A, B, sEnv, cDom, cCod, hD, hE, hC, hPiEq⟩ :=
            evalTySem_inv_pi hTySem
          have hPiSym := SemTyEquiv.symm hPiEq
          let f1 := hPiSym.transport sv1
          let f2 := hPiSym.transport sv2
          have hF1 : SemValEquiv T (SemTy.ofSorted (SortedCode.mkPi A B))
              sv1 f1 := hPiSym.transport_spec sv1
          have hF2 : SemValEquiv T (SemTy.ofSorted (SortedCode.mkPi A B))
              sv2 f2 := hPiSym.transport_spec sv2
          have hEvF1 := EvalValSem.cast hV1 hPiSym hF1
          have hEvF2 := EvalValSem.cast hV2 hPiSym hF2
          have hNotCod : ∃ a, ¬ (SemTy.ofSorted (B a)).toSemType.isProp := by
            by_cases hAll : ∀ a, (SemTy.ofSorted (B a)).toSemType.isProp
            · exact False.elim ((SortedCode.mkPi_notAll_of_notProp
                  (fun hp => hProp (hp.of_equiv hPiEq)))
                  (fun a => (IsPropTy.code_iff _).mp
                    (sortedCode_isProp (B a) (hAll a))))
            · exact Classical.not_forall.mp hAll
          obtain ⟨cl1, hCl1Eq, hCl1⟩ :=
            (SortedCode.mkPi_valRel_notProp hNotCod c1 f1).mp
              hEvF1.toEvalVal.2
          obtain ⟨cl2, hCl2Eq, hCl2⟩ :=
            (SortedCode.mkPi_valRel_notProp hNotCod c2 f2).mp
              hEvF2.toEvalVal.2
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
                e) codTy (SemTy.ofSorted (B a)) :=
              .sort hCodEv (SortedCode.unpack_pack (B a))
            exact SemValEquiv.eq_of_same
              (ih.val (Nat.lt_succ_self _) hDefValid hEnv' hResConv
                (Or.inr hCodTySem)
                hLhsEv hRhsEv)
          exact SemValEquiv.trans hPiSym hPiEq hF1
            (SemValEquiv.trans (SemTyEquiv.refl _) hPiEq hF12
              (SemValEquiv.symm hPiSym hF2))
      | tupleTy bo env fs =>
        rcases hTy with hAbs | hTySem
        · cases hAbs
        · obtain ⟨f1, f2, rest, sEnv, T0, vT, P, hFs, hEnvL, hTail, hOr⟩ :=
            evalTySem_inv_tupleTy hTySem
          subst hFs
          rcases hOr with ⟨rfl, hTEq⟩ | ⟨rfl, hTEq⟩
          · have hSym := SemTyEquiv.symm hTEq
            let x1 := hSym.transport sv1
            let x2 := hSym.transport sv2
            have hX1 : SemValEquiv T
                (SemTy.ofSorted (SortedCode.mkTupleFull rest.length vT P))
                sv1 x1 := hSym.transport_spec sv1
            have hX2 : SemValEquiv T
                (SemTy.ofSorted (SortedCode.mkTupleFull rest.length vT P))
                sv2 x2 := hSym.transport_spec sv2
            have hEv1 := EvalValSem.cast hV1 hSym hX1
            have hEv2 := EvalValSem.cast hV2 hSym hX2
            have hBase := convTupleEta_sound_of ih hDefValid hEnv hRest hEnvL
              hEv1 (BaseValEquiv.ofUnrefine x1)
              hEv2 (BaseValEquiv.ofUnrefine x2)
              (.zero vT _) (.zero vT _) ((propsTail0 vT).refl) hTail
            have hBVal := baseView0_valEq (b1 := .tuple rest.length vT)
              (b2 := .tuple rest.length vT)
              ((propsBase0 (.tuple rest.length vT)).refl) hBase
            let tTup : Space0Ty prog :=
              ⟨SemType.refine (SemType.ofTuple T0) P,
                .refine (.tuple rest.length vT) P⟩
            have hBVal' : SemValEquiv
                (SemTy.ofSorted (SortedCode.s0 tTup).mkBaseOf)
                (SemTy.ofSorted (SortedCode.s0 tTup).mkBaseOf)
                (SortedCode.unrefine x1) (SortedCode.unrefine x2) := hBVal
            have hRef := SortedCode.mkRefineMk_valEq
              ((space0Setoid prog).iseqv.refl tTup) hBVal'
              (SortedCode.predOf_holds_of_val (A := .s0 tTup) x1)
              (SortedCode.predOf_holds_of_val (A := .s0 tTup) x2)
            rw [SortedCode.mkRefineMk_unrefine (A := .s0 tTup) x1,
              SortedCode.mkRefineMk_unrefine (A := .s0 tTup) x2] at hRef
            exact SemValEquiv.trans hSym hTEq hX1
              (SemValEquiv.trans (SemTyEquiv.refl _) hTEq hRef
                (SemValEquiv.symm hSym hX2))
          · have hSym := SemTyEquiv.symm hTEq
            let x1 := hSym.transport sv1
            let x2 := hSym.transport sv2
            have hX1 : SemValEquiv T
                (SemTy.ofSorted (SortedCode.mkTuple rest.length vT))
                sv1 x1 := hSym.transport_spec sv1
            have hX2 : SemValEquiv T
                (SemTy.ofSorted (SortedCode.mkTuple rest.length vT))
                sv2 x2 := hSym.transport_spec sv2
            have hEv1 := EvalValSem.cast hV1 hSym hX1
            have hEv2 := EvalValSem.cast hV2 hSym hX2
            have hBase := convTupleEta_sound_of ih hDefValid hEnv hRest hEnvL
              hEv1 (BaseValEquiv.ofEquiv (SemTyEquiv.refl _)
                (SemValEquiv.refl _ _))
              hEv2 (BaseValEquiv.ofEquiv (SemTyEquiv.refl _)
                (SemValEquiv.refl _ _))
              (.zero vT _) (.zero vT _) ((propsTail0 vT).refl) hTail
            have hBVal := baseView0_valEq (b1 := .tuple rest.length vT)
              (b2 := .tuple rest.length vT)
              ((propsBase0 (.tuple rest.length vT)).refl) hBase
            exact SemValEquiv.trans hSym hTEq hX1
              (SemValEquiv.trans (SemTyEquiv.refl _) hTEq hBVal
                (SemValEquiv.symm hSym hX2))
      | refineTy innerTy pCl =>
        rcases hTy with hAbs | hTySem
        · cases hAbs
        · obtain ⟨bTy, hB, hSubC⟩ := except_bind_ok hRest
          obtain ⟨A, P, _, _, _, hInner, _, _, hRefEq⟩ :=
            evalTySem_inv_refineTy hTySem
          cases hRM : (SortedCode.s0 A).mkRefine P with
          | s0 AR =>
            have hMk : (SortedCode.s0 AR).mkBaseOf =
                (SortedCode.s0 A).mkBaseOf := by
              rw [← hRM, SortedCode.mkBaseOf_mkRefine]
            have hNotA : ¬ IsPropTy (SemTy.ofSorted (.s0 A)) := by
              intro hp
              have hBaseP : IsPropTy
                  (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) :=
                (SortedCode.isProp_mkBaseOf_iff A).mpr hp
              rw [← hMk] at hBaseP
              have hPropAR : IsPropTy (SemTy.ofSorted (.s0 AR)) :=
                (SortedCode.isProp_mkBaseOf_iff AR).mp hBaseP
              rw [← hRM] at hPropAR
              exact hProp (hPropAR.of_equiv hRefEq)
            have hNotBaseAR : ¬ IsPropTy
                (SemTy.ofSorted (SortedCode.s0 AR).mkBaseOf) := by
              rw [hMk]
              exact fun hp => hNotA ((SortedCode.isProp_mkBaseOf_iff A).mp hp)
            have hTgt := IsBaseTarget.baseView hNotBaseAR
            obtain ⟨_, _, hEvB⟩ := baseOfVal_sound_sem hInner
              (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hB
            have hRefEq' : SemTyEquiv (SemTy.ofSorted (.s0 AR)) T := by
              rw [← hRM]; exact hRefEq
            have hSym := SemTyEquiv.symm hRefEq'
            let x1 := hSym.transport sv1
            let x2 := hSym.transport sv2
            have hX1 : SemValEquiv T (SemTy.ofSorted (.s0 AR)) sv1 x1 :=
              hSym.transport_spec sv1
            have hX2 : SemValEquiv T (SemTy.ofSorted (.s0 AR)) sv2 x2 :=
              hSym.transport_spec sv2
            have hEv1 := EvalValSem.cast hV1 hSym hX1
            have hEv2 := EvalValSem.cast hV2 hSym hX2
            have hUn1 := evalValSem_unrefineForConv_base hEv1
              (BaseValEquiv.ofUnrefine x1) hTgt
            have hUn2 := evalValSem_unrefineForConv_base hEv2
              (BaseValEquiv.ofUnrefine x2) hTgt
            rw [← hMk] at hEvB
            have hBaseEq := ih.val (Nat.lt_succ_self _) hDefValid hEnv hSubC
              (Or.inr (.sort hEvB (SortedCode.unpack_pack _))) hUn1 hUn2
            have hRefV := SortedCode.mkRefineMk_valEq
              ((space0Setoid prog).iseqv.refl AR) hBaseEq
              (SortedCode.predOf_holds_of_val x1)
              (SortedCode.predOf_holds_of_val x2)
            rw [SortedCode.mkRefineMk_unrefine,
              SortedCode.mkRefineMk_unrefine] at hRefV
            exact SemValEquiv.trans hSym hRefEq' hX1
              (SemValEquiv.trans (SemTyEquiv.refl _) hRefEq' hRefV
                (SemValEquiv.symm hSym hX2))
      | liftTy delta innerTy =>
        rcases hTy with hAbs | hTySem
        · cases hAbs
        · obtain ⟨l1, hLow1, h1⟩ := except_bind_ok hRest
          obtain ⟨r1, hLow2, hConvIn⟩ := except_bind_ok h1
          obtain ⟨sA, sO, A, hLift, _, hIn, hLiftEq⟩ :=
            evalTySem_inv_liftTy hTySem
          have hLiftSym := SemTyEquiv.symm hLiftEq
          let x1 := hLiftSym.transport sv1
          let x2 := hLiftSym.transport sv2
          have hX1 : SemValEquiv T (SemTy.ofSorted (SortedCode.mkLift delta
              A hLift)) sv1 x1 := hLiftSym.transport_spec sv1
          have hX2 : SemValEquiv T (SemTy.ofSorted (SortedCode.mkLift delta
              A hLift)) sv2 x2 := hLiftSym.transport_spec sv2
          have hEvX1 := EvalValSem.cast hV1 hLiftSym hX1
          have hEvX2 := EvalValSem.cast hV2 hLiftSym hX2
          obtain ⟨cIn1, hC1Eq, _⟩ :=
            (SortedCode.mkLift_valRel c1 x1).mp hEvX1.toEvalVal.2
          obtain ⟨cIn2, hC2Eq, _⟩ :=
            (SortedCode.mkLift_valRel c2 x2).mp hEvX2.toEvalVal.2
          subst hC1Eq; subst hC2Eq
          have hL1Ev := lowerVal_sound_sem hLow1 hEvX1
          have hR1Ev := lowerVal_sound_sem hLow2 hEvX2
          have hInTySem : EvalTySem prog Δ lvl ρ innerTy
              (SemTy.ofSorted A) :=
            .sort hIn (SortedCode.unpack_pack A)
          have hDownEq : SortedCode.mkLift_down x1 =
              SortedCode.mkLift_down x2 :=
            SemValEquiv.eq_of_same
              (ih.val (Nat.lt_succ_self _) hDefValid hEnv hConvIn
                (Or.inr hInTySem) hL1Ev
                hR1Ev)
          have hX12 := SortedCode.mkLift_valEq_of_down hDownEq
          exact SemValEquiv.trans hLiftSym hLiftEq hX1
            (SemValEquiv.trans (SemTyEquiv.refl _) hLiftEq hX12
              (SemValEquiv.symm hLiftSym hX2))
      | _ => exact hWildcard hRest

private theorem list_snoc_ind {α : Type _} {P : List α → Prop}
    (nil : P []) (snoc : ∀ xs x, P xs → P (xs ++ [x])) : ∀ xs, P xs := by
  intro xs
  suffices ∀ rev : List α, P rev.reverse by simpa using this xs.reverse
  intro rev
  induction rev with
  | nil => simpa using nil
  | cons x xs ih => simpa [List.reverse_cons] using snoc xs.reverse x ih

private theorem foldl_app_head_or_app_eq {n : Neutral} {args : List Val}
    {init : Neutral} (hEq : n = args.foldl Neutral.app init) :
    n = init ∨ ∃ f a, n = .app f a := by
  rcases foldl_app_head_or_app args init with h0 | ⟨f, a, h0⟩
  · exact Or.inl (hEq.trans h0)
  · exact Or.inr ⟨f, a, hEq.trans h0⟩

private theorem foldl_app_eq_app {args : List Val} {id : Nat} {fn : Neutral}
    {a : Val} (h : Neutral.app fn a = args.foldl Neutral.app (.defRef id)) :
    ∃ init, args = init ++ [a] ∧ fn = init.foldl Neutral.app (.defRef id) := by
  induction args using list_snoc_ind with
  | nil => cases h
  | snoc init last _ =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
      Neutral.app.injEq] at h
    exact ⟨init, h.2 ▸ rfl, h.1⟩

private theorem foldl_app_inj {id : Nat} :
    ∀ {xs ys : List Val},
      xs.foldl Neutral.app (.defRef id) =
        ys.foldl Neutral.app (.defRef id) →
      xs = ys := by
  intro xs
  induction xs using list_snoc_ind with
  | nil =>
    intro ys h
    induction ys using list_snoc_ind with
    | nil => rfl
    | snoc _ _ _ => simp at h
  | snoc xs' x ih =>
    intro ys h
    induction ys using list_snoc_ind with
    | nil => simp at h
    | snoc ys' y _ =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
        Neutral.app.injEq] at h
      rw [ih h.1, h.2]

private theorem evalNeuSem_defRef_spine_ge {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} :
    ∀ {n : Neutral} {T : SemTy prog} {sv : SemVal T} {c : CVal},
      EvalNeuSem prog Δ lvl ρ n T sv c →
      ∀ {r : SelfRecSem prog}, Δ.recHyp = some r →
      Δ.defs r.defId = none →
      ∀ {args : List Val},
        n = args.foldl Neutral.app (.defRef r.defId) →
        r.d.params.length ≤ args.length
  | _, _, _, _, .var _, _, _, _, _, hEq =>
    False.elim (foldl_app_head_ne hEq (fun _ _ h => by cases h)
      (fun h => by cases h))
  | _, _, _, _, .primBinInt _ _ _ _ _, _, _, _, _, hEq
  | _, _, _, _, .primBinCmp _ _ _ _ _, _, _, _, _, hEq
  | _, _, _, _, .divUnchecked _ _ _ _ _ _ _ _ _ _ _ _, _, _, _, _, hEq
  | _, _, _, _, .unitRec _ _ _ _ _ _ _, _, _, _, _, hEq
  | _, _, _, _, .boolRecTrue _ _ _ _ _ _, _, _, _, _, hEq
  | _, _, _, _, .boolRecFalse _ _ _ _ _ _, _, _, _, _, hEq
  | _, _, _, _, .tupleProj _ _ _ _ _ _, _, _, _, _, hEq
  | _, _, _, _, .baseOf _ _ _ _, _, _, _, _, hEq
  | _, _, _, _, .predOf _ _ _ _ _ _ _, _, _, _, _, hEq
  | _, _, _, _, .unrefine _ _ _, _, _, _, _, hEq
  | _, _, _, _, .proofOf _ _ _, _, _, _, _, hEq
  | _, _, _, _, .lower _ _, _, _, _, _, hEq =>
    False.elim (foldl_app_head_ne hEq (fun _ _ h => by cases h)
      (fun h => by cases h))
  | _, _, _, _, .defRef _ _ hDelta _, _, _, hNoDef, _, hEq =>
    False.elim (foldl_app_head_ne hEq (fun _ _ h => by cases h) (fun h => by
      cases h; rw [hNoDef] at hDelta; cases hDelta))
  | _, _, _, _, .recApp (r := r') _ hEq' hRec' hLen' _ _ _ _ _ _ _ _,
      r, hRec, _, args, hEq => by
    have hREq : r' = r := Option.some.inj (hRec'.symm.trans hRec)
    subst hREq
    have hArgsEq := foldl_app_inj (hEq'.symm.trans hEq)
    subst hArgsEq
    omega
  | _, _, _, _, .app hFn _ _ _ _ _, r, hRec, hNoDef, args, hEq => by
    obtain ⟨init, rfl, hFnEq⟩ := foldl_app_eq_app hEq
    exact Nat.le_trans
      (evalNeuSem_defRef_spine_ge hFn hRec hNoDef hFnEq) (by simp)
  | _, _, _, _, .appTrueIntro hFn _ _ _ _ _, r, hRec, hNoDef, args, hEq => by
    obtain ⟨init, rfl, hFnEq⟩ := foldl_app_eq_app hEq
    exact Nat.le_trans
      (evalNeuSem_defRef_spine_ge hFn hRec hNoDef hFnEq) (by simp)
termination_by n _ _ _ _ _ _ _ _ _ => sizeOf n

private theorem convNeutral_foldl_app_base {prog : CProgram}
    {tyEnv : List Val} :
    ∀ {args1 args2 : List Val} {init1 init2 : Neutral} {fuel : Nat}
      {outTy : Val},
      args1.length = args2.length →
      convNeutral fuel prog tyEnv (args1.foldl Neutral.app init1)
        (args2.foldl Neutral.app init2) = .ok (some outTy) →
      args1.length < fuel ∧
        ∃ initTy,
          convNeutral (fuel - args1.length) prog tyEnv init1 init2 =
            .ok (some initTy)
  | [], [], init1, init2, fuel, outTy, _, h => by
    cases fuel with
    | zero => simp [convNeutral] at h
    | succ _ => exact ⟨Nat.zero_lt_succ _, outTy, h⟩
  | [], _ :: _, _, _, _, _, hLen, _ => by simp at hLen
  | _ :: _, [], _, _, _, _, hLen, _ => by simp at hLen
  | a1 :: r1, a2 :: r2, init1, init2, fuel, outTy, hLen, h => by
    obtain ⟨hLt, stepTy, hStep⟩ :=
      convNeutral_foldl_app_base (args1 := r1) (args2 := r2)
        (init1 := .app init1 a1) (init2 := .app init2 a2)
        (by simpa using hLen) h
    have hFuel : fuel - r1.length = (fuel - (r1.length + 1)) + 1 := by omega
    rw [hFuel] at hStep
    unfold convNeutral at hStep
    obtain ⟨opt, hInit, h1⟩ := except_bind_ok hStep
    cases opt with
    | none => cases h1
    | some initTy =>
      cases hSub : fuel - (r1.length + 1) with
      | zero => rw [hSub] at hInit; simp [convNeutral] at hInit
      | succ _ =>
        exact ⟨by simp only [List.length_cons]; omega, initTy, hSub ▸ hInit⟩
termination_by args1 _ _ _ _ _ _ _ => args1.length

private theorem convNeutral_foldl_app_left {prog : CProgram} {tyEnv : List Val}
    {id : Nat} :
    ∀ {args1 : List Val} {n2 : Neutral} {fuel : Nat} {outTy : Val},
      convNeutral fuel prog tyEnv (args1.foldl Neutral.app (.defRef id)) n2 =
        .ok (some outTy) →
      ∃ args2 : List Val, args2.length = args1.length ∧
        n2 = args2.foldl Neutral.app (.defRef id) := by
  intro args1
  induction args1 using list_snoc_ind with
  | nil =>
    intro n2 fuel outTy h
    simp only [List.foldl_nil] at h
    cases fuel with
    | zero => simp [convNeutral] at h
    | succ _ =>
      cases n2 with
      | defRef id2 =>
        unfold convNeutral at h; dsimp only at h
        split at h
        · cases h
        · rename_i hNe
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hNe
          subst hNe
          exact ⟨[], rfl, rfl⟩
      | _ => simp [convNeutral] at h
  | snoc init1 a1 ih =>
    intro n2 fuel outTy h
    cases fuel with
    | zero => simp [convNeutral] at h
    | succ _ =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
      cases n2 with
      | app f2 a2 =>
        unfold convNeutral at h
        obtain ⟨opt, hFn, h1⟩ := except_bind_ok h
        cases opt with
        | none => cases h1
        | some _ =>
          obtain ⟨init2, hLen, rfl⟩ := ih hFn
          exact ⟨init2 ++ [a2], by simp [hLen], by simp [List.foldl_append]⟩
      | _ => simp [convNeutral] at h

private theorem convNeutral_foldl_app_right {prog : CProgram}
    {tyEnv : List Val} {id : Nat} :
    ∀ {args2 : List Val} {n1 : Neutral} {fuel : Nat} {outTy : Val},
      convNeutral fuel prog tyEnv n1 (args2.foldl Neutral.app (.defRef id)) =
        .ok (some outTy) →
      ∃ args1 : List Val, args1.length = args2.length ∧
        n1 = args1.foldl Neutral.app (.defRef id) := by
  intro args2
  induction args2 using list_snoc_ind with
  | nil =>
    intro n1 fuel outTy h
    simp only [List.foldl_nil] at h
    cases fuel with
    | zero => simp [convNeutral] at h
    | succ _ =>
      cases n1 with
      | defRef id1 =>
        unfold convNeutral at h; dsimp only at h
        split at h
        · cases h
        · rename_i hNe
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hNe
          subst hNe
          exact ⟨[], rfl, rfl⟩
      | _ => simp [convNeutral] at h
  | snoc init2 a2 ih =>
    intro n1 fuel outTy h
    cases fuel with
    | zero => simp [convNeutral] at h
    | succ _ =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
      cases n1 with
      | app f1 a1 =>
        unfold convNeutral at h
        obtain ⟨opt, hFn, h1⟩ := except_bind_ok h
        cases opt with
        | none => cases h1
        | some _ =>
          obtain ⟨init1, hLen, rfl⟩ := ih hFn
          exact ⟨init1 ++ [a1], by simp [hLen], by simp [List.foldl_append]⟩
      | _ => simp [convNeutral] at h

private theorem convNeutral_foldl_app_recTel {fuelBound : Nat}
    {prog : CProgram} {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
    (ih : ConvFuelHyp fuelBound prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv) :
    ∀ {n : Nat} {s : TySort} (tel : RecTel prog n s)
      {args1 args2 : List Val} {sArgs1 sArgs2 : List (SemEntry prog)}
      {ret1 ret2 : SortedCode prog .s0},
      RecTelValMatch prog tel (semEnvVals sArgs1) ret1 →
      RecTelValMatch prog tel (semEnvVals sArgs2) ret2 →
      ∀ {init1 init2 : Neutral} {fuel : Nat} {initTy outTy : Val},
      fuel ≤ fuelBound →
      args1.length = n →
      args2.length = n →
      args1.length < fuel →
      EvalValListSem prog Δ lvl ρ args1 sArgs1 →
      EvalValListSem prog Δ lvl ρ args2 sArgs2 →
      convNeutral (fuel - args1.length) prog tyEnv init1 init2 =
        .ok (some initTy) →
      EvalTySem prog Δ lvl ρ initTy (SemTy.ofSorted tel.toSortedCode) →
      convNeutral fuel prog tyEnv (args1.foldl Neutral.app init1)
        (args2.foldl Neutral.app init2) = .ok (some outTy) →
      ¬ IsPropTy (SemTy.ofSorted ret1) →
      EvalTySem prog Δ lvl ρ outTy (SemTy.ofSorted ret1) ∧
        semEnvVals sArgs1 = semEnvVals sArgs2 ∧ ret1 = ret2
  | _, _, .nil ret1, [], [], [], [], _, ret2, hM1, hM2,
      init1, init2, fuel, initTy, outTy, _, _, _, _, _, _,
      hInitCN, hInitTy, hCN, _ => by
    cases hM1
    cases hM2
    simp only [List.length_nil, Nat.sub_zero, List.foldl_nil] at hInitCN hCN
    rw [hInitCN] at hCN
    cases hCN
    exact ⟨hInitTy, rfl, rfl⟩
  | _, _, .nil _, _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hLen1, _, _, _, _, _, _, _, _ => by simp at hLen1
  | _, _, .nil _, _, _ :: _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, hLen2, _, _, _, _, _, _, _ => by simp at hLen2
  | _, _, .nil _, _, _, _ :: _, _, _, _, hM1, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _ => by cases hM1
  | _, _, .nil _, _, _, _, _ :: _, _, _, _, hM2, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _ => by cases hM2
  | _, _, .pi _ _, [], _, _, _, _, _, _, _, _, _, _, _, _, _,
      hLen1, _, _, _, _, _, _, _, _ => by simp at hLen1
  | _, _, .pi _ _, _, [], _, _, _, _, _, _, _, _, _, _, _, _,
      _, hLen2, _, _, _, _, _, _, _ => by simp at hLen2
  | _, _, .pi _ _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, hA1, _, _, _, _, _ => by cases hA1
  | _, _, .pi _ _, _ :: _, _ :: _, _, [], _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, hA2, _, _, _, _ => by cases hA2
  | _, _, .pi A rest, arg1 :: rest1, arg2 :: rest2, e1 :: sRest1, e2 :: sRest2,
      ret1, ret2, hMatch1, hMatch2, init1, init2, fuel, initTy, outTy,
      hFuelBound, hLen1, hLen2, hLt, hArgs1, hArgs2, hInitCN, hInitTy, hCN,
      hNotRet => by
    obtain ⟨a10, restVs1, hEqVs1, hM1Rest⟩ :=
      recTelValMatch_matchCons hMatch1
    obtain ⟨a20, restVs2, hEqVs2, hM2Rest⟩ :=
      recTelValMatch_matchCons hMatch2
    rcases e1 with ⟨eTy1, eSv1, eC1, eRel1⟩
    rcases e2 with ⟨eTy2, eSv2, eC2, eRel2⟩
    simp only [semEnvVals, List.map_cons, List.cons.injEq] at hEqVs1 hEqVs2
    obtain ⟨hHeadEq1, hTailEq1⟩ := hEqVs1
    obtain ⟨hHeadEq2, hTailEq2⟩ := hEqVs2
    have hETy1 : eTy1 = SemTy.ofSorted A := congrArg Sigma.fst hHeadEq1
    subst hETy1
    have hESv1 : eSv1 = a10 := eq_of_heq (Sigma.ext_iff.mp hHeadEq1).2
    subst hESv1
    have hETy2 : eTy2 = SemTy.ofSorted A := congrArg Sigma.fst hHeadEq2
    subst hETy2
    have hESv2 : eSv2 = a20 := eq_of_heq (Sigma.ext_iff.mp hHeadEq2).2
    subst hESv2
    rw [← hTailEq1] at hM1Rest
    rw [← hTailEq2] at hM2Rest
    cases hArgs1 with
    | cons hArg1 hTa1 hVa1 _ hArgs1Rest =>
      cases hArgs2 with
      | cons hArg2 hTa2 hVa2 _ hArgs2Rest =>
        have hNotPi : ¬ IsPropTy (SemTy.ofSorted
            (SortedCode.mkPi A (fun a => (rest a).toSortedCode))) :=
          not_isPropTy_pi A _ eSv1 (recTelValMatch_not_prop hM1Rest hNotRet)
        have hRestLen : rest1.length = rest2.length := by
          simp only [List.length_cons] at hLen1 hLen2; omega
        obtain ⟨hRestLt, stepTy, hStepCN⟩ :=
          convNeutral_foldl_app_base hRestLen hCN
        have hStepCN' := hStepCN
        have hFuelEq :
            fuel - rest1.length = (fuel - (arg1 :: rest1).length) + 1 := by
          simp only [List.length_cons]; omega
        rw [hFuelEq] at hStepCN'
        unfold convNeutral at hStepCN'; dsimp only at hStepCN'
        obtain ⟨opt, hInitCN', h1⟩ := except_bind_ok hStepCN'
        rw [hInitCN] at hInitCN'
        simp only [Except.ok.injEq] at hInitCN'
        subst hInitCN'
        dsimp only at h1
        cases hStr : stripRefineTyVal initTy with
        | pi k m domTy codCl =>
          rw [hStr] at h1; dsimp only at h1
          obtain ⟨argOk, hArgConv, h2⟩ := except_bind_ok h1
          cases argOk
          · cases h2
          · obtain ⟨cod, hCodApp, hOk⟩ := except_bind_ok h2
            simp only [Except.ok.injEq, Option.some.injEq] at hOk
            subst hOk
            obtain ⟨_, hPiSem, hPiEq⟩ :=
              evalTySem_stripRefineTyVal_pi hInitTy hStr
                (Or.inl (SemTyEquiv.refl _)) hNotPi
            rcases codCl with ⟨clEnv, codBody⟩
            obtain ⟨_, sAs, sBs, As, Bs, sEnvS, _, _, hDomS, hES, hCS,
                hPiSEq'⟩ :=
              evalTySem_inv_pi hPiSem
            have hPiS1 := SemTyEquiv.trans hPiSEq' hPiEq
            have hNotPiS :
                ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkPi As Bs)) :=
              fun hp => hNotPi (hp.of_equiv hPiS1)
            obtain ⟨hDomS1, hCodS1⟩ :=
              SortedCode.mkPi_equiv_inv hNotPiS hPiS1
            have hDom1S := SemTyEquiv.symm hDomS1
            let a1s := hDom1S.transport eSv1
            let a2s := hDom1S.transport eSv2
            have hA1s :
                SemValEquiv (SemTy.ofSorted A) (SemTy.ofSorted As) eSv1 a1s :=
              hDom1S.transport_spec eSv1
            have hA2s :
                SemValEquiv (SemTy.ofSorted A) (SemTy.ofSorted As) eSv2 a2s :=
              hDom1S.transport_spec eSv2
            have hEvA1s := EvalValSem.cast ⟨_, _, hArg1, hTa1, hVa1⟩
              hDom1S hA1s
            have hEvA2s := EvalValSem.cast ⟨_, _, hArg2, hTa2, hVa2⟩
              hDom1S hA2s
            have hDomTySem : EvalTySem prog Δ lvl ρ domTy
                (SemTy.ofSorted As) :=
              .sort hDomS (SortedCode.unpack_pack As)
            have hLtBound : fuel - (arg1 :: rest1).length < fuelBound := by
              simp only [List.length_cons]; omega
            have hA12s := ih.val hLtBound hDefValid hEnv hArgConv
              (Or.inr hDomTySem) hEvA1s hEvA2s
            have hA12 : SemValEquiv (SemTy.ofSorted A) (SemTy.ofSorted A)
                eSv1 eSv2 :=
              SemValEquiv.trans hDom1S hDomS1 hA1s
                (SemValEquiv.trans (SemTyEquiv.refl _) hDomS1 hA12s
                  (SemValEquiv.symm hDom1S hA2s))
            have hA12Eq : eSv1 = eSv2 := SemValEquiv.eq_of_same hA12
            subst hA12Eq
            have hCodEv := applyClosure_sound_sem hDefValid
              hEvA1s.toEvalVal.2 hCodApp hES hEvA1s
              (hCS a1s eC1 hEvA1s.toEvalVal.2)
            have hStepTy : EvalTySem prog Δ lvl ρ cod
                (SemTy.ofSorted (rest eSv1).toSortedCode) :=
              .sort hCodEv
                (SemTyEquiv.trans (SortedCode.unpack_pack (Bs a1s))
                  (hCodS1 a1s eSv1 (SemValEquiv.symm hDom1S hA1s)))
            obtain ⟨hOutTy, hTailVals, hRetEq⟩ :=
              convNeutral_foldl_app_recTel hDefValid ih hEnv (rest eSv1)
                hM1Rest hM2Rest hFuelBound (by simpa using hLen1)
                (by simpa using hLen2) hRestLt hArgs1Rest hArgs2Rest
                hStepCN hStepTy hCN hNotRet
            exact ⟨hOutTy, by simpa [semEnvVals] using hTailVals, hRetEq⟩
        | _ => rw [hStr] at h1; cases h1

set_option linter.constructorNameAsVariable false in
private theorem convNeutral_sound_step {fuel : Nat} {prog : CProgram}
    {Δ : DefTable
    prog}
    (ih : ConvFuelHyp fuel prog Δ)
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
        (synthTy = .space 0 ∨ EvalTySem prog Δ lvl ρ synthTy T1 ∨
          ∃ n, synthTy = .neu (.baseOf n))) := by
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
          exact Or.inr ⟨SemTyEquiv.refl _, SemValEquiv.refl _ _,
            hValid.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
      | recApp _ hEq2 _ _ _ _ _ _ _ _ _ _ =>
        rcases foldl_app_head_or_app_eq hEq2 with rfl | ⟨_, _, rfl⟩ <;>
          simp [convNeutral] at hConv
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
            hDefValid.1 id1 e1 hDelta1
          have hD'Eq : d' = d1 := Option.some.inj (hDef'.symm.trans hDef1)
          subst hD'Eq
          rw [hPure1] at hTyEv
          have hKP : d'.piKind = .pure := hPure1
          rw [hKP] at hTySEv
          have hEvalTy := eval_sound_sem hDefValid hTyEv
            (EvalValListSem.nil (lvl := lvl) (ρ := ρ)) hTySEv
          exact Or.inr ⟨SemTyEquiv.refl _, SemValEquiv.refl _ _,
            Or.inr (Or.inl (.sort hEvalTy hTyEq))⟩
      | @recApp r2 _ _ _ _ _ _ _ _ _ hEq2 hRec2 _ _ _ _ _ _ _ _ _ =>
        rcases foldl_app_head_or_app_eq hEq2 with hEqDef | ⟨_, _, rfl⟩
        · have hConv' := hEqDef ▸ hConv
          unfold convNeutral at hConv'; dsimp only at hConv'
          split at hConv'
          · cases hConv'
          · rename_i hIdEq
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hIdEq
            have hNone := (hDefValid.2 r2 hRec2).1
            rw [← hIdEq, hDelta1] at hNone
            cases hNone
        · simp [convNeutral] at hConv
      | _ => simp [convNeutral] at hConv
    | @app sA1 sB1 A1 B1 fn1 arg1 Tf1 Ta1 f01 a01 f1 a1 cl1 cA1 cRes1
        hFn1 hBf1 hArg1 hTa1 hVa1 _ =>
      cases hN2 with
      | @app sA2 sB2 A2 B2 fn2 arg2 Tf2 Ta2 f02 a02 f2 a2 cl2 cA2 cRes2
          hFn2 hBf2 hArg2 hTa2 hVa2 _ =>
        by_cases hPropOut : IsPropTy (SemTy.ofSorted (B1 a1))
        · exact Or.inl hPropOut
        · unfold convNeutral at hConv; dsimp only at hConv
          obtain ⟨opt, hFnConv, h1⟩ := except_bind_ok hConv
          cases opt with
          | none => cases h1
          | some fnTy =>
            dsimp only at h1
            cases hStr : stripRefineTyVal fnTy with
            | pi k m domTy codCl =>
              rw [hStr] at h1; dsimp only at h1
              rcases codCl with ⟨clEnv, codBody⟩
              obtain ⟨argOk, hArgConv, h2⟩ := except_bind_ok h1
              cases argOk
              · cases h2
              · obtain ⟨resTy, hResApp, hOk⟩ := except_bind_ok h2
                cases hOk
                have hNotPropPi1 := not_isPropTy_pi A1 B1 a1 hPropOut
                rcases ih.neu (Nat.lt_succ_self _) hDefValid hEnv hFnConv hFn1
                  hFn2 with
                  hPropFn | ⟨hFnTEq, hFnVEq, hFnTySem⟩
                · exact False.elim (hBf1.toBaseEquiv.not_prop hNotPropPi1
                    hPropFn)
                · rcases hFnTySem with rfl | hFnTySem | ⟨_, rfl⟩
                  · simp [stripRefineTyVal] at hStr
                  · obtain ⟨_, hPiSem, hPiSEq⟩ :=
                      evalTySem_stripRefineTyVal_pi hFnTySem hStr
                        hBf1.toBaseEquiv hNotPropPi1
                    obtain ⟨_, sAs, sBs, As, Bs, sEnvS, _, _, hDomS, hES, hCS,
                        hPiSEq'⟩ :=
                      evalTySem_inv_pi hPiSem
                    obtain ⟨hPi12, hF12⟩ := baseValEquiv_mkPi_congr hNotPropPi1
                      hBf1 hBf2 hFnTEq hFnVEq
                    have hPiS1 : SemTyEquiv (SemTy.ofSorted (SortedCode.mkPi
                        As Bs)) (SemTy.ofSorted (SortedCode.mkPi A1 B1)) :=
                      SemTyEquiv.trans hPiSEq' hPiSEq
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
                    have hA12s := ih.val (Nat.lt_succ_self _) hDefValid hEnv
                      hArgConv
                      (Or.inr hDomTySem) hEvA1s hEvA2s
                    have hA12 : SemValEquiv (SemTy.ofSorted A1)
                        (SemTy.ofSorted A2) a1 a2 :=
                      SemValEquiv.trans hDom1S hDomS2 hA1s
                        (SemValEquiv.trans (SemTyEquiv.refl _) hDomS2 hA12s
                          (SemValEquiv.symm hDom2S hA2s))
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
                      Or.inr (Or.inl hResTySem)⟩
                  · simp [stripRefineTyVal] at hStr
            | _ => rw [hStr] at h1; cases h1
      | @appTrueIntro _ _ _ _ _ _ _ _ _ _ _ a2 _ hFn2 hBf2 _ _ _ hProp2 =>
        by_cases hPropOut : IsPropTy (SemTy.ofSorted (B1 a1))
        · exact Or.inl hPropOut
        · exact False.elim (by
            unfold convNeutral at hConv
            obtain ⟨opt, hFnConv, h1⟩ := except_bind_ok hConv
            cases opt with
            | none => cases h1
            | some fnTy =>
              dsimp only at h1
              cases hStr : stripRefineTyVal fnTy with
              | pi k m domTy codCl =>
                rw [hStr] at h1; dsimp only at h1
                obtain ⟨argOk, _, h2⟩ := except_bind_ok h1
                cases argOk
                · cases h2
                · rcases ih.neu (Nat.lt_succ_self _) hDefValid hEnv hFnConv hFn1
                    hFn2
                      with hPropFn | ⟨hFnTEq, hFnVEq, _⟩
                  · exact hBf1.toBaseEquiv.not_prop
                      (not_isPropTy_pi A1 B1 a1 hPropOut) hPropFn
                  · obtain ⟨hPi12, _⟩ := baseValEquiv_mkPi_congr
                      (not_isPropTy_pi A1 B1 a1 hPropOut) hBf1 hBf2
                      hFnTEq hFnVEq
                    obtain ⟨_, hCod12⟩ := SortedCode.mkPi_equiv_inv
                      (not_isPropTy_pi A1 B1 a1 hPropOut) hPi12
                    obtain ⟨_, hA12⟩ := (SortedCode.mkPi_equiv_inv
                      (not_isPropTy_pi A1 B1 a1 hPropOut) hPi12).1.bij.total
                      a1
                    exact hPropOut ((hProp2 _).of_equiv
                      (SemTyEquiv.symm (hCod12 a1 _ hA12)))
              | _ => rw [hStr] at h1; cases h1)
      | @recApp r2 _ _ _ _ _ _ _ _ _ hEq2 hRec2 hLen2 _ _ _ _ _ _ _ _ =>
        rw [hEq2] at hConv
        obtain ⟨args1, hLen12, hEq1⟩ := convNeutral_foldl_app_right hConv
        obtain ⟨init1, rfl, hFn1Eq⟩ := foldl_app_eq_app hEq1
        have hGe := evalNeuSem_defRef_spine_ge hFn1 hRec2
          (hDefValid.2 r2 hRec2).1 hFn1Eq
        simp only [List.length_append, List.length_singleton] at hLen12
        omega
      | _ => simp [convNeutral] at hConv
    | @recApp r1 _ args1 sArgs1 ret1 _ _ _ _
        hMatch1 hEq1 hRec1 hLen1 hArgs1 _ _ _ _ _ hWit1 _ =>
      subst hEq1
      obtain ⟨args2, hLen12, hEq2⟩ := convNeutral_foldl_app_left hConv
      cases hN2 with
      | @recApp r2 _ args2' sArgs2 ret2 _ _ _ _
          hMatch2 hEq2' hRec2 hLen2 hArgs2 _ _ _ _ _ hWit2 _ =>
        have hREq : r1 = r2 := Option.some.inj (hRec1.symm.trans hRec2)
        subst hREq
        have hArgs2Eq := foldl_app_inj (hEq2'.symm.trans hEq2)
        subst hArgs2Eq
        by_cases hPropOut : IsPropTy (SemTy.ofSorted ret1)
        · exact Or.inl hPropOut
        · have hConv' :
              convNeutral (fuel' + 1) prog tyEnv
                (args1.foldl Neutral.app (.defRef r1.defId))
                (args2'.foldl Neutral.app (.defRef r1.defId)) =
                  .ok (some synthTy) :=
            hEq2 ▸ hConv
          obtain ⟨hLtFuel, initTy, hInitCN⟩ :=
            convNeutral_foldl_app_base hLen12.symm hConv'
          have hSubEq :
              fuel' + 1 - args1.length = (fuel' - args1.length) + 1 := by
            omega
          have hInitCN' := hInitCN
          rw [hSubEq] at hInitCN'
          unfold convNeutral at hInitCN'; dsimp only at hInitCN'
          simp only [bne_self_eq_false, Bool.false_eq_true] at hInitCN'
          rw [r1.hDef] at hInitCN'; dsimp only at hInitCN'
          obtain ⟨defTy, hEvalDefTy, hOk⟩ := except_bind_ok hInitCN'
          simp only [Except.ok.injEq, Option.some.injEq] at hOk; subst hOk
          obtain ⟨_, cTy, hDefPiSEv⟩ := hDefValid.2 r1 hRec1
          rw [r1.hPure] at hEvalDefTy
          have hInitTy : EvalTySem prog Δ lvl ρ defTy
              (SemTy.ofSorted r1.tel.toSortedCode) :=
            .sort (eval_sound_sem hDefValid hEvalDefTy
              (EvalValListSem.nil (lvl := lvl) (ρ := ρ)) hDefPiSEv)
              (SortedCode.unpack_pack _)
          obtain ⟨hOutTy, hValsEq, hRetEq⟩ :=
            convNeutral_foldl_app_recTel hDefValid ih hEnv r1.tel
              hMatch1 hMatch2 (Nat.le_refl _) hLen1 hLen2 hLtFuel
              hArgs1 hArgs2 hInitCN hInitTy hConv' hPropOut
          subst hRetEq
          have hCallEq := eq_of_heq (r1.callSv_heq hMatch1 hMatch2 hWit1 hWit2
            hValsEq rfl)
          exact Or.inr ⟨SemTyEquiv.refl _,
            by rw [hCallEq]; exact SemValEquiv.refl _ _, Or.inr (Or.inl hOutTy)⟩
      | defRef _ _ hDelta2 _ =>
        exfalso
        exact foldl_app_head_ne hEq2 (fun _ _ h => by cases h) (fun h => by
          cases h; have hNo := (hDefValid.2 r1 hRec1).1
          rw [hNo] at hDelta2; cases hDelta2)
      | app hFn2 _ _ _ _ _ | appTrueIntro hFn2 _ _ _ _ _ =>
        obtain ⟨init2, rfl, hFn2Eq⟩ := foldl_app_eq_app hEq2
        have hGe := evalNeuSem_defRef_spine_ge hFn2 hRec1
          (hDefValid.2 r1 hRec1).1 hFn2Eq
        simp only [List.length_append, List.length_singleton] at hLen12
        omega
      | var _ | primBinInt _ _ _ _ _ | primBinCmp _ _ _ _ _
      | divUnchecked _ _ _ _ _ _ _ _ _ _ _ _ | unitRec _ _ _ _ _ _ _
      | boolRecTrue _ _ _ _ _ _ | boolRecFalse _ _ _ _ _ _
      | tupleProj _ _ _ _ _ _ | baseOf _ _ _ _ | predOf _ _ _ _ _ _ _
      | unrefine _ _ _ | proofOf _ _ _ | lower _ _ =>
        exfalso
        exact foldl_app_head_ne hEq2 (fun _ _ h => by cases h) (fun h => by
          cases h)
    | @appTrueIntro _ _ _ _ _ _ _ _ _ _ _ a1 _ _ _ _ _ _ hProp1 =>
      exact Or.inl (hProp1 a1)
    | @primBinInt op1 ty1 l1 r1 lv1 rv1 res1 Tl1 Tr1 sl1 sr1 hOp1
        hL1 hTl1 hR1 hTr1 =>
      cases hN2 with
      | @primBinInt op2 ty2 l2 r2 lv2 rv2 res2 Tl2 Tr2 sl2 sr2 hOp2
          hL2 hTl2 hR2 hTr2 =>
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
                (ih.val (Nat.lt_succ_self _) hDefValid hEnv
                  (conv_unrefineForConv_intTy_gen hLConv) (Or.inr hIntTy)
                  (evalValSem_unrefineForConv_base
                    ⟨_, _, hL1, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩ hTl1
                    (IsBaseTarget.baseView (not_isPropTy_int ty1)))
                  (evalValSem_unrefineForConv_base
                    ⟨_, _, hL2, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩ hTl2
                    (IsBaseTarget.baseView (not_isPropTy_int ty1)))))
              have hRvEq : rv1 = rv2 :=
                congrArg SemVal.unInt (SemValEquiv.eq_of_same
                (ih.val (Nat.lt_succ_self _) hDefValid hEnv
                  (conv_unrefineForConv_intTy_gen hRConv) (Or.inr hIntTy)
                  (evalValSem_unrefineForConv_base
                    ⟨_, _, hR1, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩ hTr1
                    (IsBaseTarget.baseView (not_isPropTy_int ty1)))
                  (evalValSem_unrefineForConv_base
                    ⟨_, _, hR2, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩ hTr2
                    (IsBaseTarget.baseView (not_isPropTy_int ty1)))))
              subst hLvEq; subst hRvEq
              cases CVal.intLit.inj (hOp1.symm.trans hOp2)
              have hIntTy' : EvalTySem prog Δ lvl ρ (coreBinOpValTy ty1 op1)
                  (SemTy.int ty1) := by
                rw [evalPureCVal_int_valTy hOp1 rfl]; exact hIntTy
              exact Or.inr ⟨SemTyEquiv.refl _, SemValEquiv.refl _ _,
                Or.inr (Or.inl hIntTy')⟩
      | @primBinCmp op2 _ _ _ _ _ _ _ _ _ _ hOp2 _ _ _ _ =>
        unfold convNeutral at hConv; dsimp only at hConv
        split at hConv
        · cases hConv
        · rename_i hOpEq
          simp only [Bool.or_eq_true, not_or] at hOpEq
          have hOp := coreBinOp_bne_false hOpEq.1; subst hOp
          exact False.elim (evalPureCVal_int_ne_bool hOp1 rfl hOp2 rfl)
      | recApp _ hEq2 _ _ _ _ _ _ _ _ _ _ =>
        rcases foldl_app_head_or_app_eq hEq2 with rfl | ⟨_, _, rfl⟩ <;>
          simp [convNeutral] at hConv
      | _ => simp [convNeutral] at hConv
    | @primBinCmp op1 ty1 l1 r1 lv1 rv1 b1 Tl1 Tr1 sl1 sr1
        hOp1 hL1 hTl1 hR1 hTr1 =>
      cases hN2 with
      | @primBinInt op2 _ _ _ _ _ _ _ _ _ _ hOp2 _ _ _ _ =>
        unfold convNeutral at hConv; dsimp only at hConv
        split at hConv
        · cases hConv
        · rename_i hOpEq
          simp only [Bool.or_eq_true, not_or] at hOpEq
          have hOp := coreBinOp_bne_false hOpEq.1; subst hOp
          exact False.elim (evalPureCVal_int_ne_bool hOp2 rfl hOp1 rfl)
      | @primBinCmp op2 ty2 l2 r2 lv2 rv2 b2 Tl2 Tr2 sl2 sr2
          hOp2 hL2 hTl2 hR2 hTr2 =>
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
                (ih.val (Nat.lt_succ_self _) hDefValid hEnv
                  (conv_unrefineForConv_intTy_gen hLConv) (Or.inr hIntTy)
                  (evalValSem_unrefineForConv_base
                    ⟨_, _, hL1, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩ hTl1
                    (IsBaseTarget.baseView (not_isPropTy_int ty1)))
                  (evalValSem_unrefineForConv_base
                    ⟨_, _, hL2, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩ hTl2
                    (IsBaseTarget.baseView (not_isPropTy_int ty1)))))
              have hRvEq : rv1 = rv2 :=
                congrArg SemVal.unInt (SemValEquiv.eq_of_same
                (ih.val (Nat.lt_succ_self _) hDefValid hEnv
                  (conv_unrefineForConv_intTy_gen hRConv) (Or.inr hIntTy)
                  (evalValSem_unrefineForConv_base
                    ⟨_, _, hR1, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩ hTr1
                    (IsBaseTarget.baseView (not_isPropTy_int ty1)))
                  (evalValSem_unrefineForConv_base
                    ⟨_, _, hR2, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩ hTr2
                    (IsBaseTarget.baseView (not_isPropTy_int ty1)))))
              subst hLvEq; subst hRvEq
              have hbEq : b1 = b2 := CVal.bool.inj (hOp1.symm.trans hOp2)
              subst hbEq
              have hBoolTy : EvalTySem prog Δ lvl ρ (coreBinOpValTy ty1 op1)
                SemTy.bool := by
                rw [evalPureCVal_bool_valTy hOp1 rfl]
                exact .sort (EvalValSem.ofRaw .boolTy)
                  (SortedCode.unpack_pack _)
              exact Or.inr ⟨SemTyEquiv.refl _, SemValEquiv.refl _ _,
                Or.inr (Or.inl hBoolTy)⟩
      | recApp _ hEq2 _ _ _ _ _ _ _ _ _ _ =>
        rcases foldl_app_head_or_app_eq hEq2 with rfl | ⟨_, _, rfl⟩ <;>
          simp [convNeutral] at hConv
      | _ => simp [convNeutral] at hConv
    | @divUnchecked op1 ty1 l1 r1 nz1 nov1 lv1 rv1 Tl1 Tr1 Tnz1 Tnov1
        sl1 sr1 snz1 snov1 nzSv1 novSv1 cNz1 cNov1
        hL1 hTl1 hR1 hTr1 _ _ _ _ _ _ _ _ =>
      cases hN2 with
      | @divUnchecked op2 ty2 l2 r2 nz2 nov2 lv2 rv2 Tl2 Tr2 Tnz2 Tnov2
          sl2 sr2 snz2 snov2 nzSv2 novSv2 cNz2 cNov2
          hL2 hTl2 hR2 hTr2 _ _ _ _ _ _ _ _ =>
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
                    (ih.val (Nat.lt_succ_self _) hDefValid hEnv
                      (conv_unrefineForConv_intTy_gen hLConv) (Or.inr hIntTy)
                      (evalValSem_unrefineForConv_base
                        ⟨_, _, hL1, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩
                        hTl1 (IsBaseTarget.baseView (not_isPropTy_int ty1)))
                      (evalValSem_unrefineForConv_base
                        ⟨_, _, hL2, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩
                        hTl2
                        (IsBaseTarget.baseView (not_isPropTy_int ty1)))))
                  have hRvEq : rv1 = rv2 :=
                    congrArg SemVal.unInt (SemValEquiv.eq_of_same
                    (ih.val (Nat.lt_succ_self _) hDefValid hEnv
                      (conv_unrefineForConv_intTy_gen hRConv) (Or.inr hIntTy)
                      (evalValSem_unrefineForConv_base
                        ⟨_, _, hR1, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩
                        hTr1 (IsBaseTarget.baseView (not_isPropTy_int ty1)))
                      (evalValSem_unrefineForConv_base
                        ⟨_, _, hR2, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩
                        hTr2
                        (IsBaseTarget.baseView (not_isPropTy_int ty1)))))
                  subst hLvEq; subst hRvEq
                  exact Or.inr ⟨SemTyEquiv.refl _, SemValEquiv.refl _ _,
                    Or.inr (Or.inl hIntTy)⟩
      | recApp _ hEq2 _ _ _ _ _ _ _ _ _ _ =>
        rcases foldl_app_head_or_app_eq hEq2 with rfl | ⟨_, _, rfl⟩ <;>
          simp [convNeutral] at hConv
      | _ => simp [convNeutral] at hConv
    | @unitRec mEnv1 mBody1 scrut1 bodyV1 sEnv1 sM1 M1 Ts1 Tb1 s01 b01 sv1
        cB1 cM1 hMEnv1 hM1 hS1 hTs1 hB1 hTb1 hVb1 =>
      cases hN2 with
      | @unitRec mEnv2 mBody2 scrut2 bodyV2 sEnv2 sM2 M2 Ts2 Tb2 s02 b02 sv2
          cB2 cM2 hMEnv2 hM2 hS2 hTs2 hB2 hTb2 hVb2 =>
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
                    (ih.ty (Nat.lt_succ_self _) hDefValid hEnvU hMConv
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
                ih.val (Nat.lt_succ_self _) hDefValid hEnv hBConv
                  (Or.inr hBodyTySem)
                ⟨_, _, hB1, hTb1, hVb1⟩
                (EvalValSem.cast ⟨_, _, hB2, hTb2, hVb2⟩ hMSym hSv2')
              have hSvEq : SemValEquiv (SemTy.ofSorted (M1 SemVal.mkUnit))
                  (SemTy.ofSorted (M2 SemVal.mkUnit)) sv1 sv2 :=
                SemValEquiv.trans (SemTyEquiv.refl _) hMEq hBConvV
                  (SemValEquiv.symm hMSym hSv2')
              have hS1Unit : EvalValSem prog Δ lvl ρ (.neu scrut1) SemTy.unit
                  SemVal.mkUnit .unit := by
                rcases hTs1 with ⟨hT, hV⟩ | ⟨A, svA, hTA, hVA, hAB, hVB⟩
                · exact ⟨_, _, .neu hS1, hT, hV⟩
                · exact ⟨_, _, .unrefineNeu hS1 hTA hVA, hAB, hVB⟩
              have hResTyEv :=
                applyClosure_sound_sem hDefValid hS1Unit.toEvalVal.2 hResApp
                hMEnv1 hS1Unit (hM1 SemVal.mkUnit .unit rfl)
              exact Or.inr ⟨hMEq, hSvEq,
                Or.inr (Or.inl (.sort hResTyEv (SortedCode.unpack_pack _)))⟩
      | recApp _ hEq2 _ _ _ _ _ _ _ _ _ _ =>
        rcases foldl_app_head_or_app_eq hEq2 with rfl | ⟨_, _, rfl⟩ <;>
          simp [convNeutral] at hConv
      | _ => simp [convNeutral] at hConv
    | @boolRecTrue mEnv1 tEnv1 mBody1 tBody1 eCl1 scrut1 smEnv1 stEnv1
        sM1 M1 Ts1 s01 sv1 cT1 cM1 hMEnv1 hM1 hS1 hTs1 hTEnv1 hTBr1 =>
      cases hN2 with
      | @boolRecTrue mEnv2 tEnv2 mBody2 tBody2 eCl2 scrut2 smEnv2 stEnv2
          sM2 M2 Ts2 s02 sv2 cT2 cM2 hMEnv2 hM2 hS2 hTs2 hTEnv2 hTBr2 =>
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
                      (ih.ty (Nat.lt_succ_self _) hDefValid hEnvB hMConv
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
                have hS1Ev : EvalValSem prog Δ lvl ρ (.neu scrut1) SemTy.bool
                    (SemVal.mkBool true) (.bool true) := by
                  rcases hTs1 with ⟨hT, hV⟩ | ⟨A, svA, hTA, hVA, hAB, hVB⟩
                  · exact ⟨_, _, .neu hS1, hT, hV⟩
                  · exact ⟨_, _, .unrefineNeu hS1 hTA hVA, hAB, hVB⟩
                have hIsTrueTy : EvalTySem prog Δ lvl ρ (.isTrue (.neu
                    scrut1)) (SemTy.prop (SemProp.isTrue true)) := by
                  rcases hTs1 with ⟨hT, hV⟩ | ⟨A, svA, hTA, hVA, hAB, hVB⟩
                  · exact .sort (EvalValSem.ofRaw (.isTrue (.neu hS1) hT hV))
                      (SortedCode.unpack_pack _)
                  · exact .sort (EvalValSem.ofRaw (.isTrue (.unrefineNeu hS1
                      hTA hVA) hAB hVB)) (SortedCode.unpack_pack _)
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
                  ih.val (Nat.lt_succ_self _) hDefValid hEnvP hTConv
                    (Or.inr hThenTySem)
                  hTvEv1 (EvalValSem.cast hTvEv2 hMSym hSv2')
                have hSvEq : SemValEquiv (SemTy.ofSorted (M1 (SemVal.mkBool
                  true)))
                    (SemTy.ofSorted (M2 (SemVal.mkBool true))) sv1 sv2 :=
                  SemValEquiv.trans (SemTyEquiv.refl _) hMEq hTConvV
                    (SemValEquiv.symm hMSym hSv2')
                have hResTyEv :=
                  applyClosure_sound_sem hDefValid hS1Ev.toEvalVal.2 hResApp
                  hMEnv1 hS1Ev (hM1 (SemVal.mkBool true) (.bool true) rfl)
                exact Or.inr ⟨hMEq, hSvEq,
                  Or.inr (Or.inl (.sort hResTyEv (SortedCode.unpack_pack _)))⟩
      | @boolRecFalse _ _ _ _ _ scrut2 _ _ _ _ _ _ _ _ _ _ _ hS2 hTs2 _ _ =>
        unfold convNeutral at hConv; dsimp only at hConv
        obtain ⟨opt, hSConv, h1⟩ := except_bind_ok hConv
        cases opt with
        | none => cases h1
        | some _ =>
          rcases ih.neu (Nat.lt_succ_self _) hDefValid hEnv hSConv hS1 hS2 with
            hP | ⟨hSTEq, hSVEq, _⟩
          · exact False.elim (hTs1.toBaseEquiv.not_prop not_isPropTy_bool hP)
          · have hTF := (BaseValEquiv.congr_of_base not_isPropTy_bool
                hTs1 hTs2 hSTEq hSVEq).2
            exact False.elim (not_semValEquiv_bool_true_false hTF)
      | recApp _ hEq2 _ _ _ _ _ _ _ _ _ _ =>
        rcases foldl_app_head_or_app_eq hEq2 with rfl | ⟨_, _, rfl⟩ <;>
          simp [convNeutral] at hConv
      | _ => simp [convNeutral] at hConv
    | @boolRecFalse mEnv1 eEnv1 mBody1 eBody1 tCl1 scrut1 smEnv1 seEnv1
        sM1 M1 Ts1 s01 sv1 cE1 cM1 hMEnv1 hM1 hS1 hTs1 hEEnv1 hEBr1 =>
      cases hN2 with
      | @boolRecTrue _ _ _ _ _ scrut2 _ _ _ _ _ _ _ _ _ _ _ hS2 hTs2 _ _ =>
        unfold convNeutral at hConv; dsimp only at hConv
        obtain ⟨opt, hSConv, h1⟩ := except_bind_ok hConv
        cases opt with
        | none => cases h1
        | some _ =>
          rcases ih.neu (Nat.lt_succ_self _) hDefValid hEnv hSConv hS1 hS2 with
            hP | ⟨hSTEq, hSVEq, _⟩
          · exact False.elim (hTs1.toBaseEquiv.not_prop not_isPropTy_bool hP)
          · have hFT := (BaseValEquiv.congr_of_base not_isPropTy_bool
                hTs1 hTs2 hSTEq hSVEq).2
            exact False.elim (not_semValEquiv_bool_true_false
              (SemValEquiv.symm (SemTyEquiv.refl _) hFT))
      | @boolRecFalse mEnv2 eEnv2 mBody2 eBody2 tCl2 scrut2 smEnv2 seEnv2
          sM2 M2 Ts2 s02 sv2 cE2 cM2 hMEnv2 hM2 hS2 hTs2 hEEnv2 hEBr2 =>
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
                      (ih.ty (Nat.lt_succ_self _) hDefValid hEnvB hMConv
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
                have hS1Ev : EvalValSem prog Δ lvl ρ (.neu scrut1) SemTy.bool
                    (SemVal.mkBool false) (.bool false) := by
                  rcases hTs1 with ⟨hT, hV⟩ | ⟨A, svA, hTA, hVA, hAB, hVB⟩
                  · exact ⟨_, _, .neu hS1, hT, hV⟩
                  · exact ⟨_, _, .unrefineNeu hS1 hTA hVA, hAB, hVB⟩
                have hS1Un := evalValSem_unrefineForConv_base
                  ⟨_, _, .neu hS1, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩
                  hTs1 (IsBaseTarget.baseView not_isPropTy_bool)
                have hNotS1 := evalValSem_boolNotVal hS1Un
                rw [show boolNotVal (unrefineForConv (.neu scrut1)) =
                    boolNotVal (.neu scrut1) from by
                  simp only [boolNotVal, unrefineForConv_idemp]] at hNotS1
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
                  ih.val (Nat.lt_succ_self _) hDefValid hEnvP hEConv
                    (Or.inr hElseTySem)
                  hEvEv1 (EvalValSem.cast hEvEv2 hMSym hSv2')
                have hSvEq : SemValEquiv (SemTy.ofSorted (M1 (SemVal.mkBool
                  false)))
                    (SemTy.ofSorted (M2 (SemVal.mkBool false))) sv1 sv2 :=
                  SemValEquiv.trans (SemTyEquiv.refl _) hMEq hEConvV
                    (SemValEquiv.symm hMSym hSv2')
                have hResTyEv :=
                  applyClosure_sound_sem hDefValid hS1Ev.toEvalVal.2 hResApp
                  hMEnv1 hS1Ev (hM1 (SemVal.mkBool false) (.bool false) rfl)
                exact Or.inr ⟨hMEq, hSvEq,
                  Or.inr (Or.inl (.sort hResTyEv (SortedCode.unpack_pack _)))⟩
      | recApp _ hEq2 _ _ _ _ _ _ _ _ _ _ =>
        rcases foldl_app_head_or_app_eq hEq2 with rfl | ⟨_, _, rfl⟩ <;>
          simp [convNeutral] at hConv
      | _ => simp [convNeutral] at hConv
    | @tupleProj ix1 ar1 n1 t1 Tp1 p01 T1 vT1 pVal1 cs1 cOut1 hLen1 hAr1 hIx1
        hT1 hBp1 hGet1 =>
      cases hN2 with
      | @tupleProj ix2 ar2 n2 t2 Tp2 p02 T2 vT2 pVal2 cs2 cOut2 hLen2 hAr2
          hIx2 hT2 hBp2 hGet2 =>
        unfold convNeutral at hConv; dsimp only at hConv
        split at hConv
        · cases hConv
        · rename_i hCond
          simp only [Bool.or_eq_true, not_or, bne_iff_ne, ne_eq,
            Decidable.not_not] at hCond
          rcases hCond with ⟨rfl, rfl⟩
          have hnEq : n1 = n2 := by omega
          subst hnEq
          obtain ⟨opt, hTConv, h1⟩ := except_bind_ok hConv
          cases opt with
          | none => cases h1
          | some ty =>
            obtain ⟨bTy, hBaseTy, h2⟩ := except_bind_ok h1
            cases hBaseTy' : bTy with
            | tupleTy bo env fs =>
              rw [hBaseTy'] at hBaseTy h2; dsimp only at h2
              have hBo := baseOfVal_tupleTy_true hBaseTy
              subst hBo
              split at h2
              · cases h2
              · rename_i hOkCond
                simp only [Bool.or_eq_true, not_or, bne_iff_ne, ne_eq,
                  Decidable.not_not] at hOkCond
                rcases hOkCond with ⟨hFsLen, _⟩
                obtain ⟨fieldTy, hFieldEv, hOk⟩ := except_bind_ok h2
                obtain ⟨bFieldTy, hBField, h3⟩ := except_bind_ok hOk
                simp only [Except.ok.injEq, Option.some.injEq] at h3
                subst h3
                have hNot1 := SortedCode.not_isPropTy_tuple n1 vT1
                have hNot2 := SortedCode.not_isPropTy_tuple n1 vT2
                obtain ⟨T1', sv1', hS1', hSB1'⟩ :=
                  evalNeuSem_stripUnrefineNeu hT1 hBp1 hNot1
                obtain ⟨T2', sv2', hS2', hSB2'⟩ :=
                  evalNeuSem_stripUnrefineNeu hT2 hBp2 hNot2
                rcases ih.neu (Nat.lt_succ_self _) hDefValid hEnv hTConv hS1'
                  hS2' with
                  hPropT | ⟨hTTEq, hTVEq, hTTySem⟩
                · exact False.elim (hSB1'.toBaseEquiv.not_prop hNot1 hPropT)
                · obtain ⟨hTupEq, hP12⟩ := BaseValEquiv.congr_of_base hNot1
                      hSB1' hSB2' hTTEq hTVEq
                  have hTailEq : TailEq0 vT1 vT2 :=
                    (nonPropEq0_of_notProp hNot1 hNot2 hTupEq).1
                  have hTailVal : TailValEq0 vT1 vT2 pVal1.down.down.down
                      pVal2.down.down.down :=
                    semValEquiv_to_baseValEq0 (b1 := .tuple n1 vT1)
                      (b2 := .tuple n1 vT2) hTailEq hP12
                  have hRes := tupleTailProjVal_valEq vT1 vT2 hTailEq hTailVal
                    ix1 hIx1
                  rcases hTTySem with rfl | hTySem' | ⟨_, rfl⟩
                  · simp [baseOfVal] at hBaseTy
                  · have hNotT1' : ¬ IsPropTy T1' :=
                      hSB1'.toBaseEquiv.not_prop hNot1
                    obtain ⟨f1, f2, rest, sEnv, T0, vT0, P0, hFs, hEnvL,
                        hTail0, hMkTupEq⟩ :=
                      evalTySem_baseOfVal_tupleTy hTySem' hNotT1'
                        hSB1'.toBaseEquiv hBaseTy
                    subst hFs
                    rw [← hFsLen] at hFieldEv
                    have hSym := SemTyEquiv.symm hMkTupEq
                    let pVal0 := hSym.transport pVal1
                    have hP0 : SemValEquiv (SemTy.ofSorted (SortedCode.mkTuple
                        n1 vT1)) (SemTy.ofSorted (SortedCode.mkTuple
                        rest.length vT0)) pVal1 pVal0 :=
                      hSym.transport_spec pVal1
                    have hBp0 := hSB1'.transRight hSym hP0
                    have hEvT1' : EvalValSem prog Δ lvl ρ
                        (.neu (stripUnrefineNeu t1)) T1' sv1' _ :=
                      EvalValSem.ofRaw (.neu hS1')
                    have hSlice0 : TupleTailSlice vT0 pVal0.down.down.down 0
                        vT0 pVal0.down.down.down :=
                      .zero vT0 pVal0.down.down.down
                    obtain ⟨hIx0, A_f, cF, hFieldRes, hFieldEq⟩ :=
                      evalTupleFieldType_sound_sem hDefValid hFieldEv hEnvL
                        hEvT1' hBp0 hSlice0 hTail0
                    obtain ⟨_, _, hSynthEv⟩ := baseOfVal_sound_sem hFieldRes
                      (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hBField
                    have hRestN : rest.length = n1 := by
                      have h := hFsLen.trans hAr1
                      simp only [List.length_cons] at h
                      omega
                    have hBase01 :
                        BaseEq0 (.tuple rest.length vT0) (.tuple n1 vT1) :=
                      (nonPropEq0_of_notProp
                        (SortedCode.not_isPropTy_tuple rest.length vT0) hNot1
                        hMkTupEq).1
                    have hBaseVal01 : BaseValEq0 (.tuple rest.length vT0)
                        (.tuple n1 vT1) pVal0.down.down.down
                        pVal1.down.down.down :=
                      semValEquiv_to_baseValEq0 (b1 := .tuple rest.length vT0)
                        (b2 := .tuple n1 vT1) hBase01
                        (SemValEquiv.symm hSym hP0)
                    have hProj01 := tupleTailProjVal_valEq_len hRestN vT0 vT1
                      hBase01 hBaseVal01 ix1 hIx0
                    exact Or.inr ⟨hRes.1, hRes.2, Or.inr (Or.inl (.sort hSynthEv
                      (SemTyEquiv.trans (SortedCode.unpack_pack _)
                        (SemTyEquiv.trans hFieldEq hProj01.1))))⟩
                  · simp [baseOfVal] at hBaseTy
            | _ => rw [hBaseTy'] at h2; cases h2
      | recApp _ hEq2 _ _ _ _ _ _ _ _ _ _ =>
        rcases foldl_app_head_or_app_eq hEq2 with rfl | ⟨_, _, rfl⟩ <;>
          simp [convNeutral] at hConv
      | _ => simp [convNeutral] at hConv
    | @baseOf ty1 A1 Tt1 svt1 cTy1 bc1 hT1 hTt1 hVt1 hBc1 =>
      cases hN2 with
      | @baseOf ty2 A2 Tt2 svt2 cTy2 bc2 hT2 hTt2 hVt2 hBc2 =>
        unfold convNeutral at hConv; dsimp only at hConv
        obtain ⟨opt, hTConv, h1⟩ := except_bind_ok hConv
        cases opt with
        | none => cases h1
        | some outTy =>
          cases outTy with
          | space l =>
            cases l with
            | zero =>
              cases h1
              rcases ih.neu (Nat.lt_succ_self _) hDefValid hEnv hTConv hT1 hT2
                with
                hP | ⟨hTEq, hVEq, _⟩
              · exact False.elim (not_isPropTy_sortTy .s0 (hP.of_equiv hTt1))
              · have hQ12 : (SortedCode.s0 A1).pack =
                    (SortedCode.s0 A2).pack :=
                  (SemTy.sortTy_valEq_iff .s0 _ _).mp
                    (SemValEquiv.trans (SemTyEquiv.symm hTt1) hTt1
                      (SemValEquiv.symm hTt1 hVt1)
                      (SemValEquiv.trans hTEq hTt2 hVEq hVt2))
                have hNon : NonPropEq0 A1 A2 :=
                  Quotient.exact (congrArg (fun z => z.down.down) hQ12)
                have hPack : (SortedCode.s0 A1).mkBaseOf.pack =
                    (SortedCode.s0 A2).mkBaseOf.pack :=
                  SortedCode.pack_eq_of_nonPropEq0
                    (SortedCode.mkBaseOf_nonPropEq0 hNon)
                have hSp0 : EvalTySem prog Δ lvl ρ (.space 0)
                    (SemTy.sortTy .s0) :=
                  .sort (EvalValSem.ofRaw .space0) (SortedCode.unpack_pack _)
                exact Or.inr ⟨SemTyEquiv.refl _, hPack ▸ SemValEquiv.refl _ _,
                  Or.inr (Or.inl hSp0)⟩
            | succ _ => cases h1
          | _ => cases h1
      | recApp _ hEq2 _ _ _ _ _ _ _ _ _ _ =>
        rcases foldl_app_head_or_app_eq hEq2 with rfl | ⟨_, _, rfl⟩ <;>
          simp [convNeutral] at hConv
      | _ => simp [convNeutral] at hConv
    | @predOf ty1 val1 Tt1 Tv1 svt1 svv1 A1 y1 cTy1 cV1 cOut1 hT1 hTt1 hVt1
        hV1 hTv1 hVv1 hPred1 =>
      cases hN2 with
      | @predOf ty2 val2 Tt2 Tv2 svt2 svv2 A2 y2 cTy2 cV2 cOut2 hT2 hTt2 hVt2
          hV2 hTv2 hVv2 hPred2 =>
        unfold convNeutral at hConv; dsimp only at hConv
        obtain ⟨opt, hTConv, h1⟩ := except_bind_ok hConv
        cases opt with
        | none => cases h1
        | some outTy =>
          cases outTy with
          | space l =>
            cases l with
            | zero =>
              obtain ⟨bTy, hBTy, h2⟩ := except_bind_ok h1
              obtain ⟨vOk, hVConv, h3⟩ := except_bind_ok h2
              cases vOk
              · cases h3
              · cases h3
                rcases ih.neu (Nat.lt_succ_self _) hDefValid hEnv hTConv hT1 hT2
                  with
                  hP | ⟨hTEq, hVEq, _⟩
                · exact False.elim (not_isPropTy_sortTy .s0
                    (hP.of_equiv hTt1))
                · have hQ12 : (SortedCode.s0 A1).pack =
                      (SortedCode.s0 A2).pack :=
                    (SemTy.sortTy_valEq_iff .s0 _ _).mp
                      (SemValEquiv.trans (SemTyEquiv.symm hTt1) hTt1
                        (SemValEquiv.symm hTt1 hVt1)
                        (SemValEquiv.trans hTEq hTt2 hVEq hVt2))
                  have hNon : NonPropEq0 A1 A2 :=
                    Quotient.exact (congrArg (fun z => z.down.down) hQ12)
                  obtain ⟨_, _, hEvBTy⟩ := baseOfVal_sound_sem
                    ⟨_, _, .neu hT1, hTt1, hVt1⟩ (SemTyEquiv.refl _)
                    (SemValEquiv.refl _ _) hBTy
                  have hBaseTyEq := SortedCode.mkBaseOf_nonPropEq0 hNon
                  have hBaseSemEq : SemTyEquiv
                      (SemTy.ofSorted (SortedCode.s0 A1).mkBaseOf)
                      (SemTy.ofSorted (SortedCode.s0 A2).mkBaseOf) := by
                    have hP := SortedCode.pack_eq_of_nonPropEq0 hBaseTyEq
                    have hEq2 := SortedCode.unpack_pack
                      (SortedCode.s0 A2).mkBaseOf
                    dsimp only [SortedCode.mkBaseOf] at hEq2
                    rw [← hP] at hEq2
                    exact SemTyEquiv.trans
                      (SemTyEquiv.symm (SortedCode.unpack_pack _)) hEq2
                  have hSym := SemTyEquiv.symm hBaseSemEq
                  let y2' := hSym.transport y2
                  have hY2' : SemValEquiv
                      (SemTy.ofSorted (SortedCode.s0 A2).mkBaseOf)
                      (SemTy.ofSorted (SortedCode.s0 A1).mkBaseOf) y2 y2' :=
                    hSym.transport_spec y2
                  have hValEq0 := ih.val (Nat.lt_succ_self _) hDefValid hEnv
                    hVConv
                    (Or.inr (.sort hEvBTy (SortedCode.unpack_pack _)))
                    ⟨_, _, hV1, hTv1, hVv1⟩
                    (EvalValSem.cast ⟨_, _, hV2, hTv2, hVv2⟩ hSym hY2')
                  have hY12 : SemValEquiv
                      (SemTy.ofSorted (SortedCode.s0 A1).mkBaseOf)
                      (SemTy.ofSorted (SortedCode.s0 A2).mkBaseOf) y1 y2 :=
                    SemValEquiv.trans (SemTyEquiv.refl _) hBaseSemEq hValEq0
                      (SemValEquiv.symm hSym hY2')
                  have hEqP := SortedCode.predOf_eqProp hNon hY12
                  have hPack : (SortedCode.prop (prog := prog)
                      ((SortedCode.s0 A1).predOf y1)).pack =
                      (SortedCode.prop (prog := prog)
                        ((SortedCode.s0 A2).predOf y2)).pack :=
                    SortedCode.pack_eq_of_equiv (by decide)
                      ((SemTyEquiv.prop_iff_eqProp (prog := prog)).mpr hEqP)
                  have hPropTy : EvalTySem prog Δ lvl ρ .prop
                      (SemTy.sortTy .prop) :=
                    .sort (EvalValSem.ofRaw .prop) (SortedCode.unpack_pack _)
                  exact Or.inr ⟨SemTyEquiv.refl _,
                    hPack ▸ SemValEquiv.refl _ _, Or.inr (Or.inl hPropTy)⟩
            | succ _ => cases h1
          | _ => cases h1
      | recApp _ hEq2 _ _ _ _ _ _ _ _ _ _ =>
        rcases foldl_app_head_or_app_eq hEq2 with rfl | ⟨_, _, rfl⟩ <;>
          simp [convNeutral] at hConv
      | _ => simp [convNeutral] at hConv
    | @unrefine t1 A1 Tt1 t01 sv1 c1 hT1 hTt1 hVt1 =>
      cases hN2 with
      | @unrefine t2 A2 Tt2 t02 sv2 c2 hT2 hTt2 hVt2 =>
        by_cases hPropOut : IsPropTy
            (SemTy.ofSorted (SortedCode.s0 A1).mkBaseOf)
        · exact Or.inl hPropOut
        · unfold convNeutral at hConv; dsimp only at hConv
          obtain ⟨opt, hTConv, h1⟩ := except_bind_ok hConv
          cases opt with
          | none => cases h1
          | some ty =>
            obtain ⟨bTy, hBTy, hOk⟩ := except_bind_ok h1
            cases hOk
            have hNotA1 : ¬ IsPropTy (SemTy.ofSorted (.s0 A1)) :=
              fun hp => hPropOut ((SortedCode.isProp_mkBaseOf_iff A1).mpr hp)
            rcases ih.neu (Nat.lt_succ_self _) hDefValid hEnv hTConv hT1 hT2
              with
              hP | ⟨hTEq, hVEq, hTySem⟩
            · exact False.elim (hNotA1 (hP.of_equiv hTt1))
            · rcases hTySem with rfl | hTySem' | ⟨_, rfl⟩
              · simp [baseOfVal] at hBTy
              · have hA12 : SemTyEquiv (SemTy.ofSorted (.s0 A1))
                    (SemTy.ofSorted (.s0 A2)) :=
                  SemTyEquiv.trans (SemTyEquiv.symm hTt1)
                    (SemTyEquiv.trans hTEq hTt2)
                have hV12 : SemValEquiv (SemTy.ofSorted (.s0 A1))
                    (SemTy.ofSorted (.s0 A2)) sv1 sv2 :=
                  SemValEquiv.trans (SemTyEquiv.symm hTt1)
                    (SemTyEquiv.trans hTEq hTt2)
                    (SemValEquiv.symm hTt1 hVt1)
                    (SemValEquiv.trans hTEq hTt2 hVEq hVt2)
                have hBaseEq := SortedCode.mkBaseOf_equiv_notProp hNotA1 hA12
                have hBaseVal := SortedCode.mkBaseOf_valEq_notProp hNotA1
                  hA12 hV12
                cases hTySem' with
                | space2 => cases hTt1
                | sort hV hEq =>
                  rename_i s q _
                  by_cases hsP : s = .prop
                  · subst hsP
                    exact False.elim (hNotA1 ⟨_, SemTyEquiv.symm
                      (SemTyEquiv.trans hEq hTt1)⟩)
                  · by_cases hs0 : s = .s0
                    · subst hs0
                      cases hU : SortedCode.unpack .s0 q with
                      | s0 Aq =>
                        have hPack := SortedCode.pack_unpack .s0 q
                        rw [hU] at hPack
                        have hEq' : SemTyEquiv (SemTy.ofSorted (.s0 Aq))
                            (SemTy.ofSorted (.s0 A1)) := by
                          rw [← hU]; exact SemTyEquiv.trans hEq hTt1
                        have hNotAq : ¬ IsPropTy (SemTy.ofSorted (.s0 Aq)) :=
                          fun hp => hNotA1 (hp.of_equiv hEq')
                        have hBaseAq1 :=
                          SortedCode.mkBaseOf_equiv_notProp hNotAq hEq'
                        obtain ⟨_, _, hSynthEv⟩ := baseOfVal_sound_sem hV
                          (SemTyEquiv.refl _)
                          (by rw [← hPack]; exact SemValEquiv.refl _ _)
                          hBTy
                        exact Or.inr ⟨hBaseEq, hBaseVal, Or.inr (Or.inl (.sort
                          hSynthEv (SemTyEquiv.trans (SortedCode.unpack_pack _)
                            hBaseAq1)))⟩
                    · have hV' := hV
                      obtain ⟨_, _, hRaw, hT0, hV0⟩ := hV'
                      cases hRaw with
                      | ofProp _ _ =>
                        exact False.elim (not_isPropTy_sortTy s
                          ⟨_, SemTyEquiv.symm hT0⟩)
                      | space0 | space1 | prop | unitLit | boolLit _
                      | intLit _ | trueIntro | lam _ _ | tupleLit _ _ _ _
                      | refineMk _ _ _ _ | lift _ _ _ =>
                        simp [baseOfVal] at hBTy
                      | propTrue | isTrue _ _ _
                      | propAndTrueLeft _ _ _ _ _ _ _ _
                      | propAndVar1True _ _ _ _ _ _ _ _
                      | propAndVar1 _ _ _ _ _ _ _ | propAnd _ _ _ _ _ _ _ =>
                        exact False.elim (hsP (SemTyEquiv.sortTy_eq hT0).symm)
                      | intTy _ | unitTy | boolTy | neverTy | tupleTy _ _
                      | tupleTyBase _ _ | refineTy _ _ _ _ =>
                        exact False.elim (hs0 (SemTyEquiv.sortTy_eq hT0).symm)
                      | unrefineNeu _ _ _ =>
                        exact False.elim (not_semTyEquiv_s0_sortTy _ s hT0)
                      | @pi sA sB _ _ _ _ _ _ _ _ A B _ _ _ _ _ =>
                        simp only [baseOfVal, Except.ok.injEq] at hBTy
                        subst hBTy
                        have hsEq := SemTyEquiv.sortTy_eq hT0
                        subst hsEq
                        have hq := (SemTy.sortTy_valEq_iff _ _ q).mp hV0
                        subst hq
                        have hPiEq := SemTyEquiv.trans
                          (SemTyEquiv.symm (SortedCode.unpack_pack _))
                          (SemTyEquiv.trans hEq hTt1)
                        have hNotPi : ¬ IsPropTy
                            (SemTy.ofSorted (SortedCode.mkPi A B)) :=
                          fun hp => hNotA1 (hp.of_equiv hPiEq)
                        have hBaseA1 := (IsBaseTarget.mkPi A B hNotPi).2 A1
                          (SemTyEquiv.symm hPiEq)
                        exact Or.inr ⟨hBaseEq, hBaseVal, Or.inr (Or.inl (.sort
                          hV (SemTyEquiv.trans (SortedCode.unpack_pack _)
                            (SemTyEquiv.symm hBaseA1))))⟩
                      | @liftTy sA sO d _ _ _ _ A hLift _ _ _ =>
                        simp only [baseOfVal, Except.ok.injEq] at hBTy
                        subst hBTy
                        have hsEq := SemTyEquiv.sortTy_eq hT0
                        subst hsEq
                        have hq := (SemTy.sortTy_valEq_iff _ _ q).mp hV0
                        subst hq
                        have hLiftEq := SemTyEquiv.trans
                          (SemTyEquiv.symm (SortedCode.unpack_pack _))
                          (SemTyEquiv.trans hEq hTt1)
                        have hBaseA1 := (IsBaseTarget.mkLift d A hLift).2 A1
                          (SemTyEquiv.symm hLiftEq)
                        exact Or.inr ⟨hBaseEq, hBaseVal, Or.inr (Or.inl (.sort
                          hV (SemTyEquiv.trans (SortedCode.unpack_pack _)
                            (SemTyEquiv.symm hBaseA1))))⟩
                      | neu hN =>
                        cases hN with
                        | recApp _ hEq _ _ _ _ _ _ _ _ _ _ =>
                          rcases foldl_app_head_or_app_eq hEq with
                            rfl | ⟨_, _, rfl⟩
                          · simp only [baseOfVal, Except.ok.injEq] at hBTy
                            subst hBTy
                            exact Or.inr ⟨hBaseEq, hBaseVal,
                              Or.inr (Or.inr ⟨_, rfl⟩)⟩
                          · simp only [baseOfVal, Except.ok.injEq] at hBTy
                            subst hBTy
                            exact Or.inr ⟨hBaseEq, hBaseVal,
                              Or.inr (Or.inr ⟨_, rfl⟩)⟩
                        | _ =>
                          simp only [baseOfVal, Except.ok.injEq] at hBTy
                          subst hBTy
                          exact Or.inr ⟨hBaseEq, hBaseVal,
                            Or.inr (Or.inr ⟨_, rfl⟩)⟩
              · simp only [baseOfVal, Except.ok.injEq] at hBTy
                subst hBTy
                have hA12 : SemTyEquiv (SemTy.ofSorted (.s0 A1))
                    (SemTy.ofSorted (.s0 A2)) :=
                  SemTyEquiv.trans (SemTyEquiv.symm hTt1)
                    (SemTyEquiv.trans hTEq hTt2)
                have hV12 : SemValEquiv (SemTy.ofSorted (.s0 A1))
                    (SemTy.ofSorted (.s0 A2)) sv1 sv2 :=
                  SemValEquiv.trans (SemTyEquiv.symm hTt1)
                    (SemTyEquiv.trans hTEq hTt2)
                    (SemValEquiv.symm hTt1 hVt1)
                    (SemValEquiv.trans hTEq hTt2 hVEq hVt2)
                exact Or.inr ⟨SortedCode.mkBaseOf_equiv_notProp hNotA1 hA12,
                  SortedCode.mkBaseOf_valEq_notProp hNotA1 hA12 hV12,
                  Or.inr (Or.inr ⟨_, rfl⟩)⟩
      | recApp _ hEq2 _ _ _ _ _ _ _ _ _ _ =>
        rcases foldl_app_head_or_app_eq hEq2 with rfl | ⟨_, _, rfl⟩ <;>
          simp [convNeutral] at hConv
      | _ => simp [convNeutral] at hConv
    | @proofOf t1 A1 Tt1 t01 sv1 c1 hT1 hTt1 hVt1 =>
      exact Or.inl ⟨_, SemTyEquiv.refl _⟩
    | @lower sA1 sO1 d1 v1 Tv1 v01 A1 hL1 x1 cIn1 hV1 hTv1 =>
      cases hN2 with
      | @lower sA2 sO2 d2 v2 Tv2 v02 A2 hL2 x2 cIn2 hV2 hTv2 =>
        unfold convNeutral at hConv; dsimp only at hConv
        obtain ⟨opt, hVConv, h1⟩ := except_bind_ok hConv
        cases opt with
        | none => cases h1
        | some vTy =>
          dsimp only at h1
          cases hStr : stripRefineTyVal vTy with
          | liftTy d' innerTy =>
            rw [hStr] at h1; cases h1
            have hNotL1 := not_isPropTy_lift d1 A1 hL1
            rcases ih.neu (Nat.lt_succ_self _) hDefValid hEnv hVConv hV1 hV2
              with
              hPropV | ⟨hVTEq, hVVEq, hVTySem⟩
            · exact False.elim (hTv1.toBaseEquiv.not_prop hNotL1 hPropV)
            · rcases hVTySem with rfl | hVTySem | ⟨_, rfl⟩
              · simp [stripRefineTyVal] at hStr
              · obtain ⟨_, hLiftSem, hLiftSEq⟩ :=
                  evalTySem_stripRefineTyVal_liftTy hVTySem hStr
                    hTv1.toBaseEquiv
                obtain ⟨_, _, As, hLs, _, hInS, hLiftSEq'⟩ :=
                  evalTySem_inv_liftTy hLiftSem
                obtain ⟨hLift12, hX12⟩ := baseValEquiv_mkLift_congr hTv1 hTv2
                  hVTEq hVVEq
                have hIn12 := SortedCode.mkLift_equiv_inv hLift12
                have hInS1 := SortedCode.mkLift_equiv_inv
                  (SemTyEquiv.trans hLiftSEq' hLiftSEq)
                have hDownV := SortedCode.mkLift_valEq_down hLift12 hX12
                have hInTySem : EvalTySem prog Δ lvl ρ synthTy
                    (SemTy.ofSorted A1) :=
                  .sort hInS (SemTyEquiv.trans (SortedCode.unpack_pack As)
                    hInS1)
                exact Or.inr ⟨hIn12, hDownV, Or.inr (Or.inl hInTySem)⟩
              · simp [stripRefineTyVal] at hStr
          | _ => rw [hStr] at h1; cases h1
      | recApp _ hEq2 _ _ _ _ _ _ _ _ _ _ =>
        rcases foldl_app_head_or_app_eq hEq2 with rfl | ⟨_, _, rfl⟩ <;>
          simp [convNeutral] at hConv
      | _ => simp [convNeutral] at hConv

private theorem convFuelHyp_all (fuel : Nat) (prog : CProgram)
    (Δ : DefTable prog) : ConvFuelHyp fuel prog Δ :=
  Nat.lt_wfRel.wf.induction (C := fun m => ConvFuelHyp m prog Δ)
    fuel fun _ ih =>
    ⟨fun hk => conv_sound_ty_step (ih _ hk),
      fun hk => conv_prop_sound_step (ih _ hk),
      fun hk => convBaseType_sound_step (ih _ hk),
      fun hk => conv_sound_val_step (ih _ hk) (conv_sound_ty_step (ih _ hk)),
      fun hk => convNeutral_sound_step (ih _ hk)⟩

public theorem conv_sound_ty {fuel : Nat} {prog : CProgram} {Δ : DefTable prog}
    (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {v1 v2 : Val} {T1 T2 : SemTy prog}
    (hConv : conv fuel prog tyEnv (.space 0) v1 v2 = .ok true)
    (hT1 : EvalTySem prog Δ lvl ρ v1 T1)
    (hT2 : EvalTySem prog Δ lvl ρ v2 T2) :
    SemTyEquiv T1 T2 :=
  (convFuelHyp_all (fuel + 1) prog Δ).ty (Nat.lt_succ_self _) hDefValid
    hEnv hConv hT1 hT2

public theorem matchClause_sound {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {c d : Val} {Qc Qd : SemProp}
    (hMatch : matchClause fuel prog tyEnv c d = .ok true)
    (hC : EvalTySem prog Δ lvl ρ c (.prop Qc))
    (hD : EvalTySem prog Δ lvl ρ d (.prop Qd)) :
    EqProp Qc Qd :=
  matchClause_sound_of (convFuelHyp_all fuel prog Δ) hDefValid hEnv hMatch hC hD

public theorem anyClauseMatches_sound {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {d : Val} {Qd : SemProp} {cs : List Val} {Qcs : List SemProp}
    (hAny : anyClauseMatches fuel prog tyEnv d cs = .ok true)
    (hCs : ListForall₂ (fun c Q => EvalTySem prog Δ lvl ρ c (.prop Q) ∧
      Q.holds) cs Qcs)
    (hD : EvalTySem prog Δ lvl ρ d (.prop Qd)) :
    ∃ Qc ∈ Qcs, Qc.holds ∧ EqProp Qc Qd :=
  anyClauseMatches_sound_of (convFuelHyp_all fuel prog Δ) hDefValid hEnv hAny
    hCs hD

public theorem allClausesCovered_sound {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {srcClauses : List Val} {Qcs : List SemProp}
    (hSrc : ListForall₂ (fun c Q => EvalTySem prog Δ lvl ρ c (.prop Q) ∧
      Q.holds) srcClauses Qcs)
    {ds : List Val}
    (hCov : allClausesCovered fuel prog tyEnv srcClauses ds = .ok true) :
    ∀ d ∈ ds, ∀ {Qd : SemProp},
      EvalTySem prog Δ lvl ρ d (.prop Qd) →
      ∃ Qc ∈ Qcs, Qc.holds ∧ EqProp Qc Qd :=
  allClausesCovered_sound_of (convFuelHyp_all fuel prog Δ) hDefValid hEnv hSrc
    hCov

public theorem clauseSubset_sound {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {src dst : Val} {P1 P2 : SemProp}
    (hSub : clauseSubset fuel prog tyEnv src dst = .ok true)
    (h1 : EvalTySem prog Δ lvl ρ src (.prop P1))
    (h2 : EvalTySem prog Δ lvl ρ dst (.prop P2)) :
    (P1.holds → P2.holds) ∧
    (P1.holds → ∀ cv, P1.valRel cv → P2.valRel cv) :=
  clauseSubset_sound_of (convFuelHyp_all fuel prog Δ) hDefValid hEnv hSub h1 h2

public theorem clauseSubset_pair_sound {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {v1 v2 : Val} {P1 P2 : SemProp}
    (h12 : clauseSubset fuel prog tyEnv v1 v2 = .ok true)
    (h21 : clauseSubset fuel prog tyEnv v2 v1 = .ok true)
    (hT1 : EvalTySem prog Δ lvl ρ v1 (.prop P1))
    (hT2 : EvalTySem prog Δ lvl ρ v2 (.prop P2)) :
    EqProp P1 P2 :=
  clauseSubset_pair_sound_of (convFuelHyp_all fuel prog Δ) hDefValid hEnv
    h12 h21 hT1 hT2

public theorem conv_prop_sound {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {v1 v2 : Val} {P1 P2 : SemProp} {c1 c2 : CVal}
    (hConv : conv fuel prog tyEnv .prop v1 v2 = .ok true)
    (hV1 : EvalValSem prog Δ lvl ρ v1 (SemTy.sortTy .prop)
      (SortedCode.prop P1).pack c1)
    (hV2 : EvalValSem prog Δ lvl ρ v2 (SemTy.sortTy .prop)
      (SortedCode.prop P2).pack c2) :
    EqProp P1 P2 :=
  (convFuelHyp_all (fuel + 1) prog Δ).prop (Nat.lt_succ_self _) hDefValid hEnv
    hConv hV1 hV2

public theorem convBaseFields_sound {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {env1 env2 : List Val} {sEnv1 sEnv2 : List (SemEntry prog)}
    {fs1 fs2 : List Term} {T1 T2 : TupleSem}
    {vT1 : TupleTail0 prog fs1.length T1}
    {vT2 : TupleTail0 prog fs2.length T2}
    {P1 : T1.Carrier → SemProp} {P2 : T2.Carrier → SemProp}
    (hLen : fs1.length = fs2.length)
    (hConv : convBaseFields fuel prog tyEnv env1 env2 fs1 fs2 = .ok true)
    (hEnv1 : EvalValListSem prog Δ lvl ρ env1 sEnv1)
    (hEnv2 : EvalValListSem prog Δ lvl ρ env2 sEnv2)
    (hTail1 : SEvalTupleTail prog Δ sEnv1 fs1 vT1 P1)
    (hTail2 : SEvalTupleTail prog Δ sEnv2 fs2 vT2 P2) :
    TailEq0 vT1 vT2 :=
  convBaseFields_sound_of (convFuelHyp_all (fuel + 1) prog Δ) hDefValid hEnv
    hLen hConv hEnv1 hEnv2 hTail1 hTail2

set_option linter.constructorNameAsVariable false in
public theorem convBaseType_sound {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {b1 b2 : Val} {s1 s2 : TySort}
    {q1 : SemVal (SemTy.sortTy s1)} {q2 : SemVal (SemTy.sortTy s2)}
    {c1 c2 : CVal}
    (hConv : convBaseType fuel prog tyEnv b1 b2 = .ok true)
    (hBo1 : ∀ bo env fs, b1 = .tupleTy bo env fs → bo = true)
    (hBo2 : ∀ bo env fs, b2 = .tupleTy bo env fs → bo = true)
    (hV1 : EvalValSem prog Δ lvl ρ b1 (SemTy.sortTy s1) q1 c1)
    (hV2 : EvalValSem prog Δ lvl ρ b2 (SemTy.sortTy s2) q2 c2) :
    BaseTypeSemEq s1 q1 s2 q2 :=
  (convFuelHyp_all (fuel + 1) prog Δ).base (Nat.lt_succ_self _) hDefValid hEnv
    hConv hBo1 hBo2 hV1 hV2

set_option linter.constructorNameAsVariable false in
public theorem conv_space0_nonPropEq0 {fuel' : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {v1 v2 b1 b2 pr1 pr2 : Val} {A1 A2 : Space0Ty prog}
    {c1 c2 : CVal}
    (hB1 : baseOfVal v1 = .ok b1)
    (hB2 : baseOfVal v2 = .ok b2)
    (hBaseConv : convBaseType fuel' prog tyEnv b1 b2 = .ok true)
    (hP1 : predOfVal fuel' prog v1 (.neu (.var tyEnv.length)) = .ok pr1)
    (hP2 : predOfVal fuel' prog v2 (.neu (.var tyEnv.length)) = .ok pr2)
    (hPredConv : conv fuel' prog (b1 :: tyEnv) .prop pr1 pr2 = .ok true)
    (hV1 : EvalValSem prog Δ lvl ρ v1 (SemTy.sortTy .s0)
      (SortedCode.s0 A1).pack c1)
    (hV2 : EvalValSem prog Δ lvl ρ v2 (SemTy.sortTy .s0)
      (SortedCode.s0 A2).pack c2) :
    NonPropEq0 A1 A2 :=
  conv_space0_nonPropEq0_of (convFuelHyp_all (fuel' + 1) prog Δ) hDefValid hEnv
    hB1 hB2 hBaseConv hP1 hP2 hPredConv hV1 hV2

public theorem convTupleEta_sound {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {env : List Val} {sEnv : List (SemEntry prog)}
    {fields : List Term} {ix n : Nat}
    {TFull : TupleSem} {vTFull : TupleTail0 prog (n + 2) TFull}
    {pVal1 pVal2 : SemVal (SemTy.ofSorted (SortedCode.mkTuple n vTFull))}
    {T1 T2 : TupleSem}
    {vT1 : TupleTail0 prog fields.length T1} :
    ∀ {vT2 : TupleTail0 prog fields.length T2}
      {P1 : T1.Carrier → SemProp}
      {x1 : T1.Carrier} {x2 : T2.Carrier}
      {v1 v2 : Val} {Tp1 Tp2 : SemTy prog}
      {sv1 : SemVal Tp1} {sv2 : SemVal Tp2} {c1 c2 : CVal},
      convTupleEta fuel prog tyEnv env fields ix (n + 2) v1 v2 = .ok true →
      EvalValListSem prog Δ lvl ρ env sEnv →
      EvalValSem prog Δ lvl ρ v1 Tp1 sv1 c1 →
      BaseValEquiv prog Tp1 (SemTy.ofSorted (SortedCode.mkTuple n
        vTFull)) sv1 pVal1 →
      EvalValSem prog Δ lvl ρ v2 Tp2 sv2 c2 →
      BaseValEquiv prog Tp2 (SemTy.ofSorted (SortedCode.mkTuple n
        vTFull)) sv2 pVal2 →
      TupleTailSlice vTFull pVal1.down.down.down ix vT1 x1 →
      TupleTailSlice vTFull pVal2.down.down.down ix vT2 x2 →
      TailEq0 vT1 vT2 →
      SEvalTupleTail prog Δ sEnv fields vT1 P1 →
      TailValEq0 vT1 vT2 x1 x2 :=
  convTupleEta_sound_of (convFuelHyp_all (fuel + 1) prog Δ) hDefValid hEnv

public theorem convValList_sound {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {n : Nat} {T1 T2 : TupleSem}
    {vT1 : TupleTail0 prog n T1} {vT2 : TupleTail0 prog n T2}
    {es1 es2 : List Val} {x1 : T1.Carrier} {x2 : T2.Carrier}
    {cs1 cs2 : List CVal}
    (hConv : convValList fuel prog tyEnv es1 es2 = .ok true)
    (hTEq : TailEq0 vT1 vT2)
    (hEl1 : EvalValTupleElems prog Δ lvl ρ vT1 es1 x1 cs1)
    (hEl2 : EvalValTupleElems prog Δ lvl ρ vT2 es2 x2 cs2) :
    TailValEq0 vT1 vT2 x1 x2 :=
  convValList_sound_of (convFuelHyp_all (fuel + 1) prog Δ) hDefValid hEnv
    hConv hTEq hEl1 hEl2

public theorem conv_sound_val {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {ty v1 v2 : Val} {T : SemTy prog} {sv1 sv2 : SemVal T} {c1 c2 : CVal}
    (hConv : conv fuel prog tyEnv ty v1 v2 = .ok true)
    (hTy : ty = .space 0 ∨ EvalTySem prog Δ lvl ρ ty T)
    (hV1 : EvalValSem prog Δ lvl ρ v1 T sv1 c1)
    (hV2 : EvalValSem prog Δ lvl ρ v2 T sv2 c2) :
    SemValEquiv T T sv1 sv2 :=
  (convFuelHyp_all (fuel + 1) prog Δ).val (Nat.lt_succ_self _) hDefValid hEnv
    hConv hTy hV1 hV2

public theorem convNeutral_sound {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {n1 n2 : Neutral} {synthTy : Val} {T1 T2 : SemTy prog}
    {sv1 : SemVal T1} {sv2 : SemVal T2} {c1 c2 : CVal}
    (hConv : convNeutral fuel prog tyEnv n1 n2 = .ok (some synthTy))
    (hN1 : EvalNeuSem prog Δ lvl ρ n1 T1 sv1 c1)
    (hN2 : EvalNeuSem prog Δ lvl ρ n2 T2 sv2 c2) :
    IsPropTy T1 ∨
      (SemTyEquiv T1 T2 ∧ SemValEquiv T1 T2 sv1 sv2 ∧
        (synthTy = .space 0 ∨ EvalTySem prog Δ lvl ρ synthTy T1 ∨
          ∃ n, synthTy = .neu (.baseOf n))) :=
  (convFuelHyp_all (fuel + 1) prog Δ).neu (Nat.lt_succ_self _) hDefValid hEnv
    hConv hN1 hN2


end

end Proof.Core
