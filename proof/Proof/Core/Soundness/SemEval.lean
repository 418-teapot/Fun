module

public import Proof.Core.Soundness.Universe

namespace Proof.Core

open Fun.Common
open Fun.Core

noncomputable section

/-! ## Semantic Environments, Definition Tables, and `SEval` -/

public structure SemEntry (prog : CProgram) : Type 3 where
  ty   : SemTy prog
  sv   : SemVal ty
  cval : CVal
  rel  : ty.toSemType.valRel cval sv

@[expose] public def semEnvVals {prog : CProgram}
    (sEnv : List (SemEntry prog)) : List (Σ T : SemTy prog, SemVal T) :=
  sEnv.map (fun e => ⟨e.ty, e.sv⟩)

@[expose] public def updateAssign {prog : CProgram} (ρ : Nat → SemEntry prog)
    (lvl : Nat) (e : SemEntry prog) : Nat → SemEntry prog :=
  fun l => if l == lvl then e else ρ l

public theorem updateAssign_self {prog : CProgram} (ρ : Nat → SemEntry prog)
    (lvl : Nat) (e : SemEntry prog) :
    updateAssign ρ lvl e lvl = e := by
  simp [updateAssign]

public theorem updateAssign_of_lt {prog : CProgram} (ρ : Nat → SemEntry prog)
    (lvl : Nat) (e : SemEntry prog) {l : Nat} (hl : l < lvl) :
    updateAssign ρ lvl e l = ρ l := by
  have hNe : (l == lvl) = false := beq_false_of_ne (by omega)
  simp [updateAssign, hNe]

@[expose] public def semEnvCvals {prog : CProgram}
    (sEnv : List (SemEntry prog)) : List CVal :=
  sEnv.map (fun e => e.cval)

@[expose] public def semAssignCvals {prog : CProgram}
    (ρ : Nat → SemEntry prog) : Nat → CVal :=
  fun l => (ρ l).cval

@[expose] public def sortedInt (prog : CProgram) (ty : IntType) :
    SortedCode prog .s0 :=
  .s0 ⟨SemType.int ty, .base (.int ty)⟩

@[expose] public def sortedUnit (prog : CProgram) : SortedCode prog .s0 :=
  .s0 ⟨SemType.unit, .base .unit⟩

@[expose] public def sortedBool (prog : CProgram) : SortedCode prog .s0 :=
  .s0 ⟨SemType.bool, .base .bool⟩

@[expose] public def sortedNever (prog : CProgram) : SortedCode prog .s0 :=
  .s0 ⟨SemType.never, .base .never⟩

@[expose] public def sortedPropTy (prog : CProgram) : SortedCode prog .s1 :=
  .s1 ⟨SemType.prop, .atom (ULift.up false)⟩

@[expose] public def sortedSpace0 (prog : CProgram) : SortedCode prog .s1 :=
  .s1 ⟨SemType.space0 prog, .atom (ULift.up true)⟩

@[expose] public def sortedSpace1 (prog : CProgram) : SortedCode prog .s2 :=
  .s2 ⟨SemType.space1 prog, .atom (ULift.up ())⟩

/-! ### Prop Conjunction, Full Tuple Codes, and Base-Projection Relations -/

@[expose] public def mkPropAndSem (p q : SemProp) : SemProp where
  holds := p.holds ∧ q.holds
  valRel c := (¬ (p.holds ∧ q.holds)) ∨ (p.valRel c ∧ q.valRel c)
  trueRel := Or.inr ⟨p.trueRel, q.trueRel⟩
  falseRel h _ := Or.inl h

public theorem eqProp_mkPropAndSem_and (p q : SemProp) :
    EqProp (SemProp.and p (fun _ => q)) (mkPropAndSem p q) := by
  have hH : (∃ _ : (SemType.ofProp p).Carrier, q.holds) ↔
      (p.holds ∧ q.holds) := by
    constructor
    · rintro ⟨x, hq⟩; exact ⟨x.down.1, hq⟩
    · rintro ⟨hp, hq⟩
      exact ⟨⟨⟨hp, .trueIntro, p.trueRel⟩⟩, hq⟩
  refine ⟨hH, fun c => ?_⟩
  constructor
  · rintro (hNo | ⟨hP, hQ⟩)
    · exact Or.inl (fun h => hNo (hH.mpr h))
    · by_cases hPQ : p.holds ∧ q.holds
      · exact Or.inr ⟨hP, hQ ⟨⟨hPQ.1, .trueIntro, p.trueRel⟩⟩⟩
      · exact Or.inl hPQ
  · rintro (hNo | ⟨hP, hQ⟩)
    · exact Or.inl (fun h => hNo (hH.mp h))
    · exact Or.inr ⟨hP, fun _ => hQ⟩

public theorem eqProp_mkPropAndSem_true_left (q : SemProp) :
    EqProp (mkPropAndSem SemProp.propTrue q) q := by
  refine ⟨⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩, fun c => ?_⟩
  constructor
  · rintro (hNo | ⟨_, hQ⟩)
    · exact q.falseRel (fun h => hNo ⟨trivial, h⟩) c
    · exact hQ
  · intro hQ
    by_cases hq : q.holds
    · exact Or.inr ⟨trivial, hQ⟩
    · exact Or.inl (fun h => hq h.2)

public theorem eqProp_mkPropAndSem_true_right (p : SemProp) :
    EqProp (mkPropAndSem p SemProp.propTrue) p := by
  refine ⟨⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩, fun c => ?_⟩
  constructor
  · rintro (hNo | ⟨hP, _⟩)
    · exact p.falseRel (fun h => hNo ⟨h, trivial⟩) c
    · exact hP
  · intro hP
    by_cases hp : p.holds
    · exact Or.inr ⟨hP, trivial⟩
    · exact Or.inl (fun h => hp h.1)

public theorem mkPropAndCVal_prop_valRel {p q : SemProp}
    {cp cq : CVal}
    (hp : SemType.prop.valRel cp ⟨p⟩)
    (hq : SemType.prop.valRel cq ⟨q⟩) :
    SemType.prop.valRel (mkPropAndCVal cp cq) ⟨mkPropAndSem p q⟩ := by
  refine ⟨mkPropAndCVal_isProp hp.1 hq.1, fun hT => ?_⟩
  cases cp <;> cases cq <;> simp only [mkPropAndCVal] at hT
  all_goals
    try (cases hT)
  all_goals
    try exact ⟨hp.2 rfl, hq.2 rfl⟩

public theorem mkPropAndCVal_eq_propTrue_iff {cp cq : CVal} :
    mkPropAndCVal cp cq = .propTrue ↔ cp = .propTrue ∧ cq = .propTrue := by
  cases cp <;> cases cq <;> simp [mkPropAndCVal]

@[expose] public def SortedCode.mkTupleFull {prog : CProgram} (n : Nat)
    {T : TupleSem} (vT : TupleTail0 prog (n + 2) T)
    (P : T.Carrier → SemProp) : SortedCode prog .s0 :=
  .s0 ⟨SemType.refine (SemType.ofTuple T) P, .refine (.tuple n vT) P⟩

public theorem SortedCode.mkBaseOf_mkTupleFull {prog : CProgram} (n : Nat)
    {T : TupleSem} (vT : TupleTail0 prog (n + 2) T)
    (P : T.Carrier → SemProp) :
    (SortedCode.mkTupleFull n vT P).mkBaseOf = SortedCode.mkTuple n vT :=
  rfl

public theorem SortedCode.not_isPropTy_tupleFull {prog : CProgram} (n : Nat)
    {T : TupleSem} (vT : TupleTail0 prog (n + 2) T)
    (P : T.Carrier → SemProp) :
    ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkTupleFull n vT P)) := by
  change ¬ IsPropTy (SemTy.code (SortedCode.mkTupleFull n vT P).toCode)
  rw [IsPropTy.code_iff]
  dsimp only [SortedCode.mkTupleFull]
  rw [SortedCode.asProp_isSome_s0]
  intro h; cases h

public theorem SortedCode.mkBaseOf_valEq_notProp {prog : CProgram}
    {t1 t2 : Space0Ty prog}
    (hNot : ¬ IsPropTy (SemTy.ofSorted (.s0 t1)))
    (hEq : SemTyEquiv (SemTy.ofSorted (.s0 t1)) (SemTy.ofSorted (.s0 t2)))
    {v1 : SemVal (SemTy.ofSorted (.s0 t1))}
    {v2 : SemVal (SemTy.ofSorted (.s0 t2))}
    (hv : SemValEquiv (SemTy.ofSorted (.s0 t1)) (SemTy.ofSorted (.s0 t2))
      v1 v2) :
    SemValEquiv (SemTy.ofSorted (SortedCode.s0 t1).mkBaseOf)
      (SemTy.ofSorted (SortedCode.s0 t2).mkBaseOf)
      (SortedCode.unrefine v1) (SortedCode.unrefine v2) := by
  have hN1 : t1.2.propOf = none := by
    cases h1 : t1.2.propOf with
    | none => rfl
    | some _ =>
      exact False.elim (hNot ((IsPropTy.code_iff _).mpr (by
        rw [SortedCode.asProp_isSome_s0, h1]; rfl)))
  have hN2 : t2.2.propOf = none :=
    eq0_propOf_none_right hN1 hEq
  exact SortedCode.mkBaseOf_valEq (nonPropEq0_of_nonProp hN1 hN2 hEq) hv

public theorem SortedCode.unrefine_valEq {prog : CProgram}
    {A : Space0Ty prog}
    (hNot : ¬ IsPropTy (SemTy.ofSorted (.s0 A)))
    (x : SemVal (SemTy.ofSorted (.s0 A))) :
    SemValEquiv (SemTy.ofSorted (.s0 A))
      (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) x
      (SortedCode.unrefine x) := by
  rcases A with ⟨tA, vA⟩
  cases vA with
  | base b => exact SemValEquiv.refl _ x
  | refine b P =>
    have hN1 : b.propOf = none := by
      cases h1 : b.propOf with
      | none => rfl
      | some _ =>
        exact False.elim (hNot ((IsPropTy.code_iff _).mpr (by
          have hS := SortedCode.asProp_isSome_s0 (prog := prog)
            ⟨SemType.refine _ P, .refine b P⟩
          simp only [TyView0.propOf, h1] at hS
          exact hS)))
    have hN1v : (TyView0.refine b P).propOf = none := by
      simp [TyView0.propOf, hN1]
    have hN2v : (TyView0.base b).propOf = none := hN1
    exact (valEq0_nonProp_iff (TyView0.refine b P) (TyView0.base b)
      x.down.down.down x.down.down.down.val hN1v hN2v).mpr
      ((propsBase0 b).reflV _)

public theorem SortedCode.baseView_predTrivial_of_equiv {prog : CProgram}
    {A : Space0Ty prog} {B : SemType.{0}} {b : BaseView0 prog B}
    (hNot : ¬ IsPropTy (SemTy.ofSorted (.s0 ⟨B, .base b⟩)))
    (hEq : SemTyEquiv (SemTy.ofSorted (.s0 ⟨B, .base b⟩))
      (SemTy.ofSorted (.s0 A))) :
    SemTyEquiv (SemTy.ofSorted (.s0 A))
      (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) := by
  rcases A with ⟨tA, vA⟩
  cases vA with
  | base bA => exact SemTyEquiv.refl _
  | refine bA P =>
    have hNb : b.propOf = none := by
      cases h1 : b.propOf with
      | none => rfl
      | some _ =>
        exact False.elim (hNot ((IsPropTy.code_iff _).mpr (by
          have hS := SortedCode.asProp_isSome_s0 (prog := prog) ⟨B, .base b⟩
          simp only [TyView0.propOf, h1] at hS
          exact hS)))
    have hNA : (TyView0.refine bA P).propOf = none :=
      eq0_propOf_none_right (v1 := .base b) (v2 := .refine bA P) hNb hEq
    have hbA : bA.propOf = none := by
      cases hb1 : bA.propOf with
      | none => rfl
      | some _ => simp [TyView0.propOf, hb1] at hNA
    have hNP := (eq0_nonProp_iff (.base b) (.refine bA P) hNb hNA).mp hEq
    refine (eq0_nonProp_iff (.refine bA P) (.base bA) hNA hbA).mpr
      ⟨(propsBase0 bA).refl, fun x1 x2 hX => ?_⟩
    obtain ⟨x0, hx0⟩ := ((propsBase0 b).bij bA hNP.1).surj x1
    have hTrue := (hNP.2 x0 x1 hx0).symm
    have hEqX : x1 = x2 :=
      ((propsBase0 bA).bij bA (propsBase0 bA).refl).leftUnique
        x1 x2 x2 hX ((propsBase0 bA).reflV x2)
    subst hEqX
    exact hTrue.trans (EqProp.refl _)

@[expose] public def BaseEquiv (prog : CProgram) (T B : SemTy prog) : Prop :=
  SemTyEquiv T B ∨
    ∃ A : Space0Ty prog, SemTyEquiv T (SemTy.ofSorted (.s0 A)) ∧
      SemTyEquiv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) B

@[expose] public def BaseValEquiv (prog : CProgram) (T B : SemTy prog)
    (sv : SemVal T) (bv : SemVal B) : Prop :=
  (SemTyEquiv T B ∧ SemValEquiv T B sv bv) ∨
    ∃ (A : Space0Ty prog) (svA : SemVal (SemTy.ofSorted (.s0 A))),
      SemTyEquiv T (SemTy.ofSorted (.s0 A)) ∧
      SemValEquiv T (SemTy.ofSorted (.s0 A)) sv svA ∧
      SemTyEquiv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) B ∧
      SemValEquiv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) B
        (SortedCode.unrefine svA) bv

public theorem BaseEquiv.refl {prog : CProgram} (T : SemTy prog) :
    BaseEquiv prog T T := by
  unfold BaseEquiv
  exact Or.inl (SemTyEquiv.refl T)

public theorem BaseValEquiv.ofEquiv {prog : CProgram} {T B : SemTy prog}
    {sv : SemVal T} {bv : SemVal B}
    (hT : SemTyEquiv T B) (hV : SemValEquiv T B sv bv) :
    BaseValEquiv prog T B sv bv := by
  unfold BaseValEquiv
  exact Or.inl ⟨hT, hV⟩

public theorem BaseValEquiv.ofUnrefine {prog : CProgram}
    {A : Space0Ty prog} (sv : SemVal (SemTy.ofSorted (.s0 A))) :
    BaseValEquiv prog (SemTy.ofSorted (.s0 A))
      (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) sv
      (SortedCode.unrefine sv) := by
  unfold BaseValEquiv
  exact Or.inr ⟨A, sv, SemTyEquiv.refl _, SemValEquiv.refl _ _,
    SemTyEquiv.refl _, SemValEquiv.refl _ _⟩

public theorem BaseValEquiv.toBaseEquiv {prog : CProgram} {T B : SemTy prog}
    {sv : SemVal T} {bv : SemVal B} (h : BaseValEquiv prog T B sv bv) :
    BaseEquiv prog T B := by
  rcases h with ⟨hT, _⟩ | ⟨A, _, hTA, _, hAB, _⟩
  · exact Or.inl hT
  · exact Or.inr ⟨A, hTA, hAB⟩

public theorem BaseValEquiv.valRel {prog : CProgram} {T B : SemTy prog}
    {sv : SemVal T} {bv : SemVal B} (h : BaseValEquiv prog T B sv bv)
    {c : CVal} (hRel : T.toSemType.valRel c sv) :
    B.toSemType.valRel c bv := by
  rcases h with ⟨hT, hV⟩ | ⟨A, svA, hTA, hVA, hAB, hVB⟩
  · exact (SemValEquiv.valRelIff hT hV c).mp hRel
  · have h1 := (SemValEquiv.valRelIff hTA hVA c).mp hRel
    have h2 := (SortedCode.unrefine_valRel c svA).mpr h1
    exact (SemValEquiv.valRelIff hAB hVB c).mp h2

public theorem BaseValEquiv.transLeft {prog : CProgram} {T' T B : SemTy prog}
    {sv' : SemVal T'} {sv : SemVal T} {bv : SemVal B}
    (hT : SemTyEquiv T' T) (hV : SemValEquiv T' T sv' sv)
    (hB : BaseValEquiv prog T B sv bv) :
    BaseValEquiv prog T' B sv' bv := by
  rcases hB with ⟨hTB, hVB⟩ | ⟨A, svA, hTA, hVA, hAB, hVB⟩
  · exact Or.inl ⟨SemTyEquiv.trans hT hTB, SemValEquiv.trans hT hTB hV hVB⟩
  · exact Or.inr ⟨A, svA, SemTyEquiv.trans hT hTA,
      SemValEquiv.trans hT hTA hV hVA, hAB, hVB⟩

public theorem BaseValEquiv.transRight {prog : CProgram} {T B B' : SemTy prog}
    {sv : SemVal T} {bv : SemVal B} {bv' : SemVal B'}
    (hB : BaseValEquiv prog T B sv bv)
    (hT : SemTyEquiv B B') (hV : SemValEquiv B B' bv bv') :
    BaseValEquiv prog T B' sv bv' := by
  rcases hB with ⟨hTB, hVB⟩ | ⟨A, svA, hTA, hVA, hAB, hVB⟩
  · exact Or.inl ⟨SemTyEquiv.trans hTB hT, SemValEquiv.trans hTB hT hVB hV⟩
  · exact Or.inr ⟨A, svA, hTA, hVA, SemTyEquiv.trans hAB hT,
      SemValEquiv.trans hAB hT hVB hV⟩

public theorem BaseEquiv.not_prop {prog : CProgram} {T B : SemTy prog}
    (h : BaseEquiv prog T B) (hNotB : ¬ IsPropTy B) : ¬ IsPropTy T := by
  intro hPT
  rcases h with hTB | ⟨A, hTA, hAB⟩
  · exact hNotB (hPT.of_equiv hTB)
  · rcases A with ⟨tA, vA⟩
    have hPA := hPT.of_equiv hTA
    obtain ⟨p, hp⟩ := hPA
    have hSome :
        ((layer2 prog).asProp (SortedCode.s0 ⟨tA, vA⟩).toCode).isSome :=
      (IsPropTy.code_iff _).mp ⟨p, hp⟩
    rw [SortedCode.asProp_isSome_s0] at hSome
    have hBaseSome :
        (⟨tA, vA⟩ : Space0Ty prog).baseOf.2.propOf.isSome = true := by
      cases vA with
      | base b => exact hSome
      | refine b _ =>
        dsimp only [Space0Ty.baseOf, TyView0.propOf]
        cases hb : b.propOf with
        | none => simp [TyView0.propOf, hb] at hSome
        | some _ => change b.propOf.isSome = true; rw [hb]; rfl
    have hPBase :
        IsPropTy (SemTy.ofSorted (SortedCode.s0 ⟨tA, vA⟩).mkBaseOf) :=
      (IsPropTy.code_iff _).mpr (by
        change ((layer2 prog).asProp
          (SortedCode.s0 (Space0Ty.baseOf ⟨tA, vA⟩)).toCode).isSome = true
        rw [SortedCode.asProp_isSome_s0]; exact hBaseSome)
    exact hNotB (hPBase.of_equiv hAB)

public theorem BaseValEquiv.congr_of_base {prog : CProgram}
    {T1 T2 : SemTy prog} {S1 : SemType.{0}} {b1 : BaseView0 prog S1}
    {S2 : SemType.{0}} {b2 : BaseView0 prog S2}
    {sv1 : SemVal T1} {sv2 : SemVal T2}
    {bv1 : SemVal (SemTy.ofSorted (.s0 ⟨S1, .base b1⟩))}
    {bv2 : SemVal (SemTy.ofSorted (.s0 ⟨S2, .base b2⟩))}
    (hNot1 : ¬ IsPropTy (SemTy.ofSorted (.s0 ⟨S1, .base b1⟩)))
    (hB1 : BaseValEquiv prog T1 (SemTy.ofSorted (.s0 ⟨S1, .base b1⟩))
      sv1 bv1)
    (hB2 : BaseValEquiv prog T2 (SemTy.ofSorted (.s0 ⟨S2, .base b2⟩))
      sv2 bv2)
    (hT : SemTyEquiv T1 T2) (hV : SemValEquiv T1 T2 sv1 sv2) :
    SemTyEquiv (SemTy.ofSorted (.s0 ⟨S1, .base b1⟩))
      (SemTy.ofSorted (.s0 ⟨S2, .base b2⟩)) ∧
    SemValEquiv (SemTy.ofSorted (.s0 ⟨S1, .base b1⟩))
      (SemTy.ofSorted (.s0 ⟨S2, .base b2⟩)) bv1 bv2 := by
  have hNotT1 := hB1.toBaseEquiv.not_prop hNot1
  have hNotT2 : ¬ IsPropTy T2 :=
    fun hP => hNotT1 (hP.of_equiv (SemTyEquiv.symm hT))
  rcases hB1 with
    ⟨hT1B1, hV1B1⟩ | ⟨A1, svA1, hT1A1, hV1A1, hA1B1, hVA1B1⟩ <;>
    rcases hB2 with
      ⟨hT2B2, hV2B2⟩ | ⟨A2, svA2, hT2A2, hV2A2, hA2B2, hVA2B2⟩
  · exact ⟨SemTyEquiv.trans (SemTyEquiv.symm hT1B1)
      (SemTyEquiv.trans hT hT2B2),
      SemValEquiv.trans (SemTyEquiv.symm hT1B1) (SemTyEquiv.trans hT hT2B2)
        (SemValEquiv.symm hT1B1 hV1B1) (SemValEquiv.trans hT hT2B2 hV hV2B2)⟩
  · have hEqA2B1 := SemTyEquiv.trans (SemTyEquiv.symm hT2A2)
      (SemTyEquiv.trans (SemTyEquiv.symm hT) hT1B1)
    have hA2Base := SortedCode.baseView_predTrivial_of_equiv hNot1
      (SemTyEquiv.symm hEqA2B1)
    have hUn2 := SortedCode.unrefine_valEq
      (fun hP => hNotT2 (hP.of_equiv (SemTyEquiv.symm hT2A2))) svA2
    have hB2Equiv : SemTyEquiv (SemTy.ofSorted (.s0 A2))
        (SemTy.ofSorted (.s0 ⟨S2, .base b2⟩)) :=
      SemTyEquiv.trans hA2Base hA2B2
    have hB2Val : SemValEquiv (SemTy.ofSorted (.s0 A2))
        (SemTy.ofSorted (.s0 ⟨S2, .base b2⟩)) svA2 bv2 :=
      SemValEquiv.trans hA2Base hA2B2 hUn2 hVA2B2
    exact ⟨SemTyEquiv.trans (SemTyEquiv.symm hT1B1)
        (SemTyEquiv.trans hT (SemTyEquiv.trans hT2A2 hB2Equiv)),
      SemValEquiv.trans (SemTyEquiv.symm hT1B1)
        (SemTyEquiv.trans hT (SemTyEquiv.trans hT2A2 hB2Equiv))
        (SemValEquiv.symm hT1B1 hV1B1)
        (SemValEquiv.trans hT (SemTyEquiv.trans hT2A2 hB2Equiv) hV
          (SemValEquiv.trans hT2A2 hB2Equiv hV2A2 hB2Val))⟩
  · have hEqB2A1 := SemTyEquiv.trans (SemTyEquiv.symm hT2B2)
      (SemTyEquiv.trans (SemTyEquiv.symm hT) hT1A1)
    have hNot2 : ¬ IsPropTy (SemTy.ofSorted (.s0 ⟨S2, .base b2⟩)) :=
      fun hP => hNotT2 (hP.of_equiv (SemTyEquiv.symm hT2B2))
    have hA1Base := SortedCode.baseView_predTrivial_of_equiv hNot2 hEqB2A1
    have hUn1 := SortedCode.unrefine_valEq
      (fun hP => hNotT1 (hP.of_equiv (SemTyEquiv.symm hT1A1))) svA1
    have hB1Equiv : SemTyEquiv (SemTy.ofSorted (.s0 A1))
        (SemTy.ofSorted (.s0 ⟨S1, .base b1⟩)) :=
      SemTyEquiv.trans hA1Base hA1B1
    have hB1Val : SemValEquiv (SemTy.ofSorted (.s0 A1))
        (SemTy.ofSorted (.s0 ⟨S1, .base b1⟩)) svA1 bv1 :=
      SemValEquiv.trans hA1Base hA1B1 hUn1 hVA1B1
    exact ⟨SemTyEquiv.trans
      (SemTyEquiv.symm (SemTyEquiv.trans hT1A1 hB1Equiv))
        (SemTyEquiv.trans hT hT2B2),
      SemValEquiv.trans (SemTyEquiv.symm (SemTyEquiv.trans hT1A1 hB1Equiv))
        (SemTyEquiv.trans hT hT2B2)
        (SemValEquiv.symm (SemTyEquiv.trans hT1A1 hB1Equiv)
          (SemValEquiv.trans hT1A1 hB1Equiv hV1A1 hB1Val))
        (SemValEquiv.trans hT hT2B2 hV hV2B2)⟩
  · have hEqA12 := SemTyEquiv.trans (SemTyEquiv.symm hT1A1)
      (SemTyEquiv.trans hT hT2A2)
    have hVA12 := SemValEquiv.trans (SemTyEquiv.symm hT1A1)
      (SemTyEquiv.trans hT hT2A2) (SemValEquiv.symm hT1A1 hV1A1)
      (SemValEquiv.trans hT hT2A2 hV hV2A2)
    have hNotA1 : ¬ IsPropTy (SemTy.ofSorted (.s0 A1)) :=
      fun hP => hNotT1 (hP.of_equiv (SemTyEquiv.symm hT1A1))
    have hBaseEq := SortedCode.mkBaseOf_equiv_notProp
      (A1 := SortedCode.s0 A1) (A2 := SortedCode.s0 A2) hNotA1 hEqA12
    have hBaseVal := SortedCode.mkBaseOf_valEq_notProp hNotA1 hEqA12 hVA12
    exact ⟨SemTyEquiv.trans (SemTyEquiv.symm hA1B1)
        (SemTyEquiv.trans hBaseEq hA2B2),
      SemValEquiv.trans (SemTyEquiv.symm hA1B1) (SemTyEquiv.trans hBaseEq hA2B2)
        (SemValEquiv.symm hA1B1 hVA1B1)
        (SemValEquiv.trans hBaseEq hA2B2 hBaseVal hVA2B2)⟩

/-- Dependent semantic telescope for a recursive definition's parameters and
    return type (in `Type 3`). -/
public inductive RecTel (prog : CProgram) : Nat → TySort → Type 3 where
  | nil (ret : SortedCode prog .s0) : RecTel prog 0 .s0
  | pi {n : Nat} {sA sB : TySort} (A : SortedCode prog sA)
      (rest : SemVal (SemTy.ofSorted A) → RecTel prog n sB) :
      RecTel prog (n + 1) (TySort.piSort sA sB)

@[expose] public def RecTel.toSortedCode {prog : CProgram} :
    {n : Nat} → {s : TySort} → RecTel prog n s → SortedCode prog s
  | _, _, .nil ret => ret
  | _, _, .pi A rest => SortedCode.mkPi A (fun a => (rest a).toSortedCode)

/-- Matches a canonical list of `(SemTy, SemVal)` pairs against a `RecTel`
    and extracts the instantiated return `SortedCode prog .s0`. -/
public inductive RecTelValMatch (prog : CProgram) :
    {n : Nat} → {s : TySort} → RecTel prog n s →
    List (Σ T : SemTy prog, SemVal T) → SortedCode prog .s0 → Prop where
  | nil (ret : SortedCode prog .s0) :
    RecTelValMatch prog (.nil ret) [] ret
  | cons {n : Nat} {sA sB : TySort} {A : SortedCode prog sA}
      {rest : SemVal (SemTy.ofSorted A) → RecTel prog n sB}
      {vs : List (Σ T : SemTy prog, SemVal T)}
      {a : SemVal (SemTy.ofSorted A)} {ret : SortedCode prog .s0} :
      RecTelValMatch prog (rest a) vs ret →
      RecTelValMatch prog (.pi A rest) (⟨SemTy.ofSorted A, a⟩ :: vs) ret

/-- Multi-argument semantic application matching `CEval` closure steps. -/
public inductive ApplySemList (prog : CProgram) :
    (T : SemTy prog) → SemVal T → CVal → List (SemEntry prog) →
    (TOut : SemTy prog) → SemVal TOut → CVal → Prop where
  | nil {T : SemTy prog} (sv : SemVal T) (c : CVal) :
    ApplySemList prog T sv c [] T sv c
  | cons {sA sB : TySort} {A : SortedCode prog sA}
      {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
      {Tf : SemTy prog} {f0 : SemVal Tf}
      {f : SemVal (SemTy.ofSorted (SortedCode.mkPi A B))}
      {cl : CClosure} {eA : SemEntry prog} {rest : List (SemEntry prog)}
      {a : SemVal (SemTy.ofSorted A)} {cMid cOut : CVal}
      {TOut : SemTy prog} {svOut : SemVal TOut} :
      BaseValEquiv prog Tf (SemTy.ofSorted (SortedCode.mkPi A B)) f0 f →
      SemTyEquiv eA.ty (SemTy.ofSorted A) →
      SemValEquiv eA.ty (SemTy.ofSorted A) eA.sv a →
      CEval prog (eA.cval :: cl.env) cl.body cMid →
      ApplySemList prog (SemTy.ofSorted (B a)) (SortedCode.mkPi_app f a)
        cMid rest TOut svOut cOut →
      ApplySemList prog Tf f0 (.lam cl) (eA :: rest) TOut svOut cOut

public theorem applySemList_valRel {prog : CProgram} :
    ∀ {Tf : SemTy prog} {f0 : SemVal Tf} {cFn : CVal}
      {sArgs : List (SemEntry prog)} {TOut : SemTy prog}
      {svOut : SemVal TOut} {cOut : CVal},
      Tf.toSemType.valRel cFn f0 →
      ApplySemList prog Tf f0 cFn sArgs TOut svOut cOut →
      TOut.toSemType.valRel cOut svOut
  | _, _, _, [], _, _, _, hRel, .nil _ _ => hRel
  | _, _, _, eA :: _, _, _, _, hRel,
      .cons hBf hTa hVa hBody hRest => by
    have hRelPi := hBf.valRel hRel
    have hRelA := (SemValEquiv.valRelIff hTa hVa _).mp eA.rel
    obtain ⟨_, hClEq⟩ | ⟨cl', hClEq, hCl⟩ :=
      (SortedCode.mkPi_valRel _ _).mp hRelPi
    · cases hClEq
    · cases hClEq
      obtain ⟨cMid', hEv', hRelMid⟩ := hCl _ _ hRelA
      have hEq := CEval_det hBody hEv'
      subst hEq
      exact applySemList_valRel hRelMid hRest

public theorem applySemList_sameVals {prog : CProgram} :
    ∀ {cAcc1 cAcc2 : List CVal} {body : Term}
      {Tf : SemTy prog} {f0 : SemVal Tf} {cFn1 cFn2 : CVal}
      {sArgs1 sArgs2 : List (SemEntry prog)} {TOut : SemTy prog}
      {svOut : SemVal TOut} {cOut1 : CVal},
      CEval prog cAcc1 (wrapLams sArgs1.length body) cFn1 →
      CEval prog cAcc2 (wrapLams sArgs2.length body) cFn2 →
      Tf.toSemType.valRel cFn1 f0 →
      Tf.toSemType.valRel cFn2 f0 →
      ApplySemList prog Tf f0 cFn1 sArgs1 TOut svOut cOut1 →
      semEnvVals sArgs2 = semEnvVals sArgs1 →
      ∃ cOut2, ApplySemList prog Tf f0 cFn2 sArgs2 TOut svOut cOut2 ∧
        TOut.toSemType.valRel cOut2 svOut
  | _, _, _, _, _, _, cFn2, [], [], _, _, _, _, _, _, hRel2, .nil _ _, _ =>
    ⟨cFn2, .nil _ _, hRel2⟩
  | _, _, _, _, _, _, _, [], _ :: _, _, _, _, _, _, _, _, .nil _ _, hEq => by
    simp [semEnvVals] at hEq
  | _, _, _, _, _, _, _, _ :: _, [], _, _, _, _, _, _, _, .cons .., hEq => by
    simp [semEnvVals] at hEq
  | cAcc1, cAcc2, body, _, _, _, _, eA :: rest, eA' :: rest', _, _, _,
      hWrap1, hWrap2, hRel1, hRel2,
      .cons hBf hTa hVa hBody1 hRest, hEq => by
    simp only [List.length_cons, wrapLams] at hWrap1 hWrap2
    cases hWrap1
    cases hWrap2
    simp only [semEnvVals, List.map_cons, List.cons.injEq] at hEq
    obtain ⟨hHeadEq, hTailEq⟩ := hEq
    rcases eA with ⟨T1, sv1, c1, rel1⟩
    rcases eA' with ⟨T2, sv2, c2, rel2⟩
    dsimp only at hHeadEq
    have hT12 : T2 = T1 := congrArg Sigma.fst hHeadEq
    subst hT12
    have hSv12 : sv2 = sv1 := eq_of_heq (Sigma.ext_iff.mp hHeadEq).2
    subst hSv12
    have hRelPi1 := hBf.valRel hRel1
    have hRelA1 := (SemValEquiv.valRelIff hTa hVa c1).mp rel1
    obtain ⟨_, hClEq1⟩ | ⟨cl1', hClEq1, hCl1⟩ :=
      (SortedCode.mkPi_valRel _ _).mp hRelPi1
    · cases hClEq1
    · cases hClEq1
      obtain ⟨cMid1', hEv1, hRelMid1⟩ := hCl1 _ c1 hRelA1
      rw [CClosure.env_mk, CClosure.body_mk] at hBody1 hEv1
      have hMidEq := CEval_det hBody1 hEv1
      subst hMidEq
      have hRelPi2 := hBf.valRel hRel2
      have hRelA2 := (SemValEquiv.valRelIff hTa hVa c2).mp rel2
      obtain ⟨_, hClEq2⟩ | ⟨cl2', hClEq2, hCl2⟩ :=
        (SortedCode.mkPi_valRel _ _).mp hRelPi2
      · cases hClEq2
      · cases hClEq2
        obtain ⟨cMid2, hEv2, hRelMid2⟩ := hCl2 _ c2 hRelA2
        obtain ⟨cOut2, hApp2, hRelOut2⟩ := applySemList_sameVals
          (cAcc1 := c1 :: cAcc1) (cAcc2 := c2 :: cAcc2) (body := body)
          hBody1 (by simpa [CClosure.env_mk, CClosure.body_mk] using hEv2)
          hRelMid1 hRelMid2 hRest hTailEq
        exact ⟨cOut2, .cons hBf hTa hVa hEv2 hApp2, hRelOut2⟩

public theorem applySemList_wrapLams_toCEval {prog : CProgram} :
    ∀ {cAcc : List CVal} {k : Nat} {body : Term} {cFn : CVal}
      {Tf : SemTy prog} {f0 : SemVal Tf} {sArgs : List (SemEntry prog)}
      {TOut : SemTy prog} {svOut : SemVal TOut} {cOut : CVal},
      sArgs.length = k →
      CEval prog cAcc (wrapLams k body) cFn →
      ApplySemList prog Tf f0 cFn sArgs TOut svOut cOut →
      CEval prog (semEnvCvals sArgs.reverse ++ cAcc) body cOut
  | cAcc, 0, body, _, _, _, [], _, _, _, _, hWrap, .nil _ _ => by
    simpa [wrapLams, semEnvCvals] using hWrap
  | _, _ + 1, _, _, _, _, [], _, _, _, _, _, .nil _ _ => by
    simp at *
  | _, 0, _, _, _, _, _ :: _, _, _, _, hLen, _, .cons .. => by
    simp at hLen
  | cAcc, k' + 1, body, _, _, _, eA :: rest, _, _, _, hLen, hWrap,
      .cons _ _ _ hMid hRest => by
    simp only [wrapLams] at hWrap
    cases hWrap
    rw [CClosure.env_mk, CClosure.body_mk] at hMid
    have hBody' :=
      applySemList_wrapLams_toCEval (by simpa using hLen) hMid hRest
    simpa [semEnvCvals, List.reverse_cons, List.append_assoc] using hBody'

/-- Semantic witness that a `recCall` argument tuple has an unsigned
    measure strictly below `curMeasure`. -/
@[expose] public def SelfRecSem.CallOk {prog : CProgram}
    (mTy : IntType) (mTerm : Term) (curMeasure : Nat)
    (vs : List (Σ T : SemTy prog, SemVal T)) : Prop :=
  ∃ (sArgs : List (SemEntry prog)) (mBits : BitVec mTy.width.bits),
    semEnvVals sArgs = vs ∧
    mBits.toNat < curMeasure ∧
    CEval prog (semEnvCvals sArgs.reverse) mTerm (.intLit ⟨mTy, mBits⟩)

/-- Strong-induction semantic hypothesis for one verified recursive `CDef`. -/
public structure SelfRecSem (prog : CProgram) : Type 3 where
  defId      : Nat
  d          : CDef
  hDef       : prog.defs[defId]? = some d
  hPure      : d.piKind = .pure
  hUnfold    : d.unfold = false
  hNotMain   : defId ≠ prog.mainId
  mTy        : IntType
  mTerm      : Term
  hDec       : d.decreases = some (mTy, mTerm)
  hUnsigned  : mTy.signed = false
  curMeasure : Nat
  piSort     : TySort
  tel        : RecTel prog d.params.length piSort
  callSv     : (vs : List (Σ T : SemTy prog, SemVal T)) →
    (ret : SortedCode prog .s0) → RecTelValMatch prog tel vs ret →
    SelfRecSem.CallOk mTy mTerm curMeasure vs →
    SemVal (SemTy.ofSorted ret)
  callCEval  : ∀ (sArgs : List (SemEntry prog))
    (ret : SortedCode prog .s0)
    (hMatch : RecTelValMatch prog tel (semEnvVals sArgs) ret)
    (mBits : BitVec mTy.width.bits)
    (hLt : mBits.toNat < curMeasure)
    (hCEvM : CEval prog (semEnvCvals sArgs.reverse) mTerm
      (.intLit ⟨mTy, mBits⟩)),
    ∃ cRes,
      CEval prog (semEnvCvals sArgs.reverse) d.body cRes ∧
      (SemTy.ofSorted ret).toSemType.valRel cRes
        (callSv (semEnvVals sArgs) ret hMatch
          ⟨sArgs, mBits, rfl, hLt, hCEvM⟩)

public theorem SelfRecSem.callSv_heq {prog : CProgram} (r : SelfRecSem prog)
    {vs1 vs2 : List (Σ T : SemTy prog, SemVal T)}
    {ret1 ret2 : SortedCode prog .s0}
    (_h1 : RecTelValMatch prog r.tel vs1 ret1)
    (_h2 : RecTelValMatch prog r.tel vs2 ret2)
    (_hw1 : SelfRecSem.CallOk r.mTy r.mTerm r.curMeasure vs1)
    (_hw2 : SelfRecSem.CallOk r.mTy r.mTerm r.curMeasure vs2)
    (hVs : vs1 = vs2) (hRet : ret1 = ret2) :
    HEq (r.callSv vs1 ret1 _h1 _hw1) (r.callSv vs2 ret2 _h2 _hw2) := by
  subst hVs; subst hRet; rfl

public structure DefTable (prog : CProgram) : Type 3 where
  defs   : Nat → Option (SemEntry prog)
  recHyp : Option (SelfRecSem prog) := none

@[expose] public def DefTable.ofDefs {prog : CProgram}
    (defs : Nat → Option (SemEntry prog)) : DefTable prog :=
  { defs := defs, recHyp := none }

@[expose] public def DefTable.withRec {prog : CProgram}
    (Δ : DefTable prog) (r : SelfRecSem prog) : DefTable prog :=
  { defs := Δ.defs, recHyp := some r }

@[expose] public def DefTableExtends {prog : CProgram}
    (Δ1 Δ2 : DefTable prog) : Prop :=
  (∀ id e, Δ1.defs id = some e → Δ2.defs id = some e) ∧
  (∀ r, Δ1.recHyp = some r →
    Δ2.recHyp = some r ∨
    (Δ2.recHyp = none ∧
      ∃ e, Δ2.defs r.defId = some e ∧
        CEval prog [] (wrapLams r.d.params.length r.d.body) e.cval ∧
        ∀ (sArgs : List (SemEntry prog)) (ret : SortedCode prog .s0)
          (hMatch : RecTelValMatch prog r.tel (semEnvVals sArgs) ret)
          (mBits : BitVec r.mTy.width.bits) (cRes : CVal)
          (hLt : mBits.toNat < r.curMeasure)
          (hCEvM : CEval prog (semEnvCvals sArgs.reverse) r.mTerm
            (.intLit ⟨r.mTy, mBits⟩)),
          CEval prog (semEnvCvals sArgs.reverse) r.d.body cRes →
          ApplySemList prog e.ty e.sv e.cval sArgs
            (SemTy.ofSorted ret)
            (r.callSv (semEnvVals sArgs) ret hMatch
              ⟨sArgs, mBits, rfl, hLt, hCEvM⟩) cRes))

public theorem DefTableExtends.withRec {prog : CProgram} {Δ : DefTable prog}
    (hNone : Δ.recHyp = none) (r : SelfRecSem prog) :
    DefTableExtends Δ (Δ.withRec r) :=
  ⟨fun _ _ h => h, fun _ h => by simp [hNone] at h⟩

/-! ### `SEvalRaw`, `SEvalList`, `SEvalTupleTail`, `SEvalTupleElems`, `SEval` -/

public abbrev SemVal.ofPropCarrier {prog : CProgram} {p : SemProp}
    (a : (SemType.ofProp p).Carrier) :
    SemVal (SemTy.prop (prog := prog) p) :=
  SemVal.mkProp a.down.1 a.down.2

mutual
  /-- Raw typed semantic big-step evaluation (without leading casts). -/
  public inductive SEvalRaw (prog : CProgram) (Δ : DefTable prog) :
      List (SemEntry prog) → Term → (T : SemTy prog) → SemVal T →
      CVal →
        Prop where
    | space0 (sEnv : List (SemEntry prog)) :
        SEvalRaw prog Δ sEnv (.space 0) (SemTy.sortTy .s1)
          (sortedSpace0 prog).pack (.space 0)
    | space1 (sEnv : List (SemEntry prog)) :
        SEvalRaw prog Δ sEnv (.space 1) (SemTy.sortTy .s2)
          (sortedSpace1 prog).pack (.space 1)
    | prop (sEnv : List (SemEntry prog)) :
        SEvalRaw prog Δ sEnv .prop (SemTy.sortTy .s1)
          (sortedPropTy prog).pack .prop
    | propTrue (sEnv : List (SemEntry prog)) :
        SEvalRaw prog Δ sEnv .propTrue (SemTy.sortTy .prop)
          (SortedCode.prop SemProp.propTrue).pack .propTrue
    | intTy (sEnv : List (SemEntry prog)) (ty : IntType) :
        SEvalRaw prog Δ sEnv (.intTy ty) (SemTy.sortTy .s0)
          (sortedInt prog ty).pack (.intTy ty)
    | unitTy (sEnv : List (SemEntry prog)) :
        SEvalRaw prog Δ sEnv .unitTy (SemTy.sortTy .s0)
          (sortedUnit prog).pack .unitTy
    | boolTy (sEnv : List (SemEntry prog)) :
        SEvalRaw prog Δ sEnv .boolTy (SemTy.sortTy .s0)
          (sortedBool prog).pack .boolTy
    | neverTy (sEnv : List (SemEntry prog)) :
        SEvalRaw prog Δ sEnv .neverTy (SemTy.sortTy .s0)
          (sortedNever prog).pack .neverTy
    | unitLit (sEnv : List (SemEntry prog)) :
        SEvalRaw prog Δ sEnv .unitLit SemTy.unit SemVal.mkUnit .unit
    | boolLit (sEnv : List (SemEntry prog)) (b : Bool) :
        SEvalRaw prog Δ sEnv (.boolLit b) SemTy.bool
          (SemVal.mkBool b) (.bool b)
    | intLit (sEnv : List (SemEntry prog)) (v : IntVal) :
        SEvalRaw prog Δ sEnv (.intLit v) (SemTy.int v.ty)
          (SemVal.mkInt v.bits) (.intLit v)
    | trueIntro (sEnv : List (SemEntry prog)) :
        SEvalRaw prog Δ sEnv .trueIntro (SemTy.prop (SemProp.isTrue true))
          (SemVal.mkIsTrue rfl) .trueIntro
    | isTrue {sEnv : List (SemEntry prog)} {cond : Term} {b : Bool}
        {T0 : SemTy prog} {sv0 : SemVal T0} :
        SEvalRaw prog Δ sEnv cond T0 sv0 (.bool b) →
        SemTyEquiv T0 SemTy.bool →
        SemValEquiv T0 SemTy.bool sv0 (SemVal.mkBool b) →
        SEvalRaw prog Δ sEnv (.isTrue cond) (SemTy.sortTy .prop)
          (SortedCode.prop (SemProp.isTrue b)).pack (.isTrue (.bool b))
    | propAndTrueLeft {sEnv : List (SemEntry prog)} {l r : Term}
        {lp : SemProp} {q : (SemType.ofProp lp).Carrier → SemProp}
        {Tl Tr : SemTy prog} {sl : SemVal Tl} {sr : SemVal Tr}
        {a0 : (SemType.ofProp lp).Carrier} {cR : CVal}
        {hRel0 : (SemTy.prop lp).toSemType.valRel .trueIntro
          (SemVal.ofPropCarrier a0)}
        {TcAll : (a : (SemType.ofProp lp).Carrier) → (cA : CVal) →
          (SemTy.prop lp).toSemType.valRel cA (SemVal.ofPropCarrier a) →
          SemTy prog}
        {svcAll : (a : (SemType.ofProp lp).Carrier) → (cA : CVal) →
          (hRel : (SemTy.prop lp).toSemType.valRel cA
            (SemVal.ofPropCarrier a)) →
          SemVal (TcAll a cA hRel)}
        {cAll : (a : (SemType.ofProp lp).Carrier) → (cA : CVal) →
          (SemTy.prop lp).toSemType.valRel cA (SemVal.ofPropCarrier a) →
          CVal} :
        SEvalRaw prog Δ sEnv l Tl sl .propTrue →
        SemTyEquiv Tl (SemTy.sortTy .prop) →
        SemValEquiv Tl (SemTy.sortTy .prop) sl (SortedCode.prop lp).pack →
        (∀ (a : (SemType.ofProp lp).Carrier) (cA : CVal)
            (hRel : (SemTy.prop lp).toSemType.valRel cA
              (SemVal.ofPropCarrier a)),
          SEvalRaw prog Δ
            (⟨SemTy.prop lp, SemVal.ofPropCarrier a, cA, hRel⟩ :: sEnv)
            r (TcAll a cA hRel) (svcAll a cA hRel) (cAll a cA hRel)) →
        (∀ (a : (SemType.ofProp lp).Carrier) (cA : CVal)
            (hRel : (SemTy.prop lp).toSemType.valRel cA
              (SemVal.ofPropCarrier a)),
          SemTyEquiv (TcAll a cA hRel) (SemTy.sortTy .prop)) →
        (∀ (a : (SemType.ofProp lp).Carrier) (cA : CVal)
            (hRel : (SemTy.prop lp).toSemType.valRel cA
              (SemVal.ofPropCarrier a)),
          SemValEquiv (TcAll a cA hRel) (SemTy.sortTy .prop)
            (svcAll a cA hRel) (SortedCode.prop (q a)).pack) →
        SEvalRaw prog Δ
          (⟨SemTy.prop lp, SemVal.ofPropCarrier a0, .trueIntro, hRel0⟩ ::
            sEnv)
          r Tr sr cR →
        SemTyEquiv Tr (SemTy.sortTy .prop) →
        SemValEquiv Tr (SemTy.sortTy .prop) sr
          (SortedCode.prop (q a0)).pack →
        IsPropCVal cR →
        SEvalRaw prog Δ sEnv (.propAnd l r) (SemTy.sortTy .prop)
          (SortedCode.prop (SemProp.and lp q)).pack cR
    | propAndTrueRight {l : Term} {lp : SemProp}
        {q : (SemType.ofProp lp).Carrier → SemProp}
        {Tl : SemTy prog} {sl : SemVal Tl} {cL : CVal}
        {eQ : SemEntry prog}
        {TcAll : (a : (SemType.ofProp lp).Carrier) → (cA : CVal) →
          (SemTy.prop lp).toSemType.valRel cA (SemVal.ofPropCarrier a) →
          SemTy prog}
        {svcAll : (a : (SemType.ofProp lp).Carrier) → (cA : CVal) →
          (hRel : (SemTy.prop lp).toSemType.valRel cA
            (SemVal.ofPropCarrier a)) →
          SemVal (TcAll a cA hRel)}
        {cAll : (a : (SemType.ofProp lp).Carrier) → (cA : CVal) →
          (SemTy.prop lp).toSemType.valRel cA (SemVal.ofPropCarrier a) →
          CVal} :
        eQ.cval = .propTrue →
        SEvalRaw prog Δ [eQ] l Tl sl cL →
        SemTyEquiv Tl (SemTy.sortTy .prop) →
        SemValEquiv Tl (SemTy.sortTy .prop) sl (SortedCode.prop lp).pack →
        cL ≠ .propTrue →
        IsPropCVal cL →
        (∀ (a : (SemType.ofProp lp).Carrier) (cA : CVal)
            (hRel : (SemTy.prop lp).toSemType.valRel cA
              (SemVal.ofPropCarrier a)),
          SEvalRaw prog Δ
            (⟨SemTy.prop lp, SemVal.ofPropCarrier a, cA, hRel⟩ :: [eQ])
            (.var 1) (TcAll a cA hRel) (svcAll a cA hRel)
            (cAll a cA hRel)) →
        (∀ (a : (SemType.ofProp lp).Carrier) (cA : CVal)
            (hRel : (SemTy.prop lp).toSemType.valRel cA
              (SemVal.ofPropCarrier a)),
          SemTyEquiv (TcAll a cA hRel) (SemTy.sortTy .prop)) →
        (∀ (a : (SemType.ofProp lp).Carrier) (cA : CVal)
            (hRel : (SemTy.prop lp).toSemType.valRel cA
              (SemVal.ofPropCarrier a)),
          SemValEquiv (TcAll a cA hRel) (SemTy.sortTy .prop)
            (svcAll a cA hRel) (SortedCode.prop (q a)).pack) →
        SEvalRaw prog Δ [eQ] (.propAnd l (.var 1)) (SemTy.sortTy .prop)
          (SortedCode.prop (SemProp.and lp q)).pack cL
    | propAnd {sEnv : List (SemEntry prog)} {l r : Term}
        {lp : SemProp} {q : (SemType.ofProp lp).Carrier → SemProp}
        {Tl : SemTy prog} {sl : SemVal Tl} {cL : CVal}
        {TcAll : (a : (SemType.ofProp lp).Carrier) → (cA : CVal) →
          (SemTy.prop lp).toSemType.valRel cA (SemVal.ofPropCarrier a) →
          SemTy prog}
        {svcAll : (a : (SemType.ofProp lp).Carrier) → (cA : CVal) →
          (hRel : (SemTy.prop lp).toSemType.valRel cA
            (SemVal.ofPropCarrier a)) →
          SemVal (TcAll a cA hRel)}
        {cAll : (a : (SemType.ofProp lp).Carrier) → (cA : CVal) →
          (SemTy.prop lp).toSemType.valRel cA (SemVal.ofPropCarrier a) →
          CVal} :
        SEvalRaw prog Δ sEnv l Tl sl cL →
        SemTyEquiv Tl (SemTy.sortTy .prop) →
        SemValEquiv Tl (SemTy.sortTy .prop) sl (SortedCode.prop lp).pack →
        cL ≠ .propTrue →
        (r ≠ .var 1 ∨ semEnvCvals sEnv ≠ [.propTrue]) →
        (∀ (a : (SemType.ofProp lp).Carrier) (cA : CVal)
            (hRel : (SemTy.prop lp).toSemType.valRel cA
              (SemVal.ofPropCarrier a)),
          SEvalRaw prog Δ
            (⟨SemTy.prop lp, SemVal.ofPropCarrier a, cA, hRel⟩ :: sEnv)
            r (TcAll a cA hRel) (svcAll a cA hRel) (cAll a cA hRel)) →
        (∀ (a : (SemType.ofProp lp).Carrier) (cA : CVal)
            (hRel : (SemTy.prop lp).toSemType.valRel cA
              (SemVal.ofPropCarrier a)),
          SemTyEquiv (TcAll a cA hRel) (SemTy.sortTy .prop)) →
        (∀ (a : (SemType.ofProp lp).Carrier) (cA : CVal)
            (hRel : (SemTy.prop lp).toSemType.valRel cA
              (SemVal.ofPropCarrier a)),
          SemValEquiv (TcAll a cA hRel) (SemTy.sortTy .prop)
            (svcAll a cA hRel) (SortedCode.prop (q a)).pack) →
        SEvalRaw prog Δ sEnv (.propAnd l r) (SemTy.sortTy .prop)
          (SortedCode.prop (SemProp.and lp q)).pack
          (.propAnd cL (CClosure.mk (semEnvCvals sEnv) r))
    | predOf {sEnv : List (SemEntry prog)} {tyTerm valTerm : Term}
        {Tt Tv : SemTy prog} {svt : SemVal Tt} {svv : SemVal Tv}
        {A : Space0Ty prog}
        {y : SemVal (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)}
        {cTy cV cOut : CVal} :
        SEvalRaw prog Δ sEnv tyTerm Tt svt cTy →
        SemTyEquiv Tt (SemTy.sortTy .s0) →
        SemValEquiv Tt (SemTy.sortTy .s0) svt (SortedCode.s0 A).pack →
        SEvalRaw prog Δ sEnv valTerm Tv svv cV →
        SemTyEquiv Tv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) →
        SemValEquiv Tv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) svv y →
        PredOfCVal prog cTy cV cOut →
        SEvalRaw prog Δ sEnv (.predOf tyTerm valTerm) (SemTy.sortTy .prop)
          (SortedCode.prop ((SortedCode.s0 A).predOf y)).pack cOut
    | propAndIntro {sEnv : List (SemEntry prog)} {lTerm rTerm : Term}
        {lp : SemProp} {q : (SemType.ofProp lp).Carrier → SemProp}
        {Tl Tr : SemTy prog} {sl : SemVal Tl} {sr : SemVal Tr}
        {a : (SemType.ofProp lp).Carrier} {b : (SemType.ofProp (q a)).Carrier}
        {cL cR : CVal} :
        SEvalRaw prog Δ sEnv lTerm Tl sl cL →
        SemTyEquiv Tl (SemTy.prop lp) →
        SemValEquiv Tl (SemTy.prop lp) sl (SemVal.ofPropCarrier a) →
        SEvalRaw prog Δ sEnv rTerm Tr sr cR →
        SemTyEquiv Tr (SemTy.prop (q a)) →
        SemValEquiv Tr (SemTy.prop (q a)) sr (SemVal.ofPropCarrier b) →
        SEvalRaw prog Δ sEnv (.propAndIntro lTerm rTerm)
          (SemTy.prop (SemProp.and lp q))
          (SemVal.mkProp ⟨a, b.down.1⟩
            ⟨.trueIntro, (SemProp.and lp q).trueRel⟩)
          .trueIntro
    | propWeaken {sEnv : List (SemEntry prog)} {pTerm tgtTerm : Term}
        {pSrc pTgt : SemProp} {Tp Tt : SemTy prog}
        {sp : SemVal Tp} {st : SemVal Tt}
        {sp' : SemVal (SemTy.prop pSrc)} {cP cT : CVal} :
        SEvalRaw prog Δ sEnv pTerm Tp sp cP →
        SemTyEquiv Tp (SemTy.prop pSrc) →
        SemValEquiv Tp (SemTy.prop pSrc) sp sp' →
        SEvalRaw prog Δ sEnv tgtTerm Tt st cT →
        SemTyEquiv Tt (SemTy.sortTy .prop) →
        SemValEquiv Tt (SemTy.sortTy .prop) st
          (SortedCode.prop pTgt).pack →
        (hImp : pSrc.holds → pTgt.holds) →
        SEvalRaw prog Δ sEnv (.propWeaken pTerm tgtTerm)
          (SemTy.prop pTgt)
          (SemVal.mkProp (hImp sp'.prop_holds) ⟨.trueIntro, pTgt.trueRel⟩)
          .trueIntro
    | liaProof {sEnv : List (SemEntry prog)} (ty : IntType)
        {pTerm tgtTerm : Term} (cert : LiaCert)
        {pSrc pTgt : SemProp} {Tp Tt : SemTy prog}
        {sp : SemVal Tp} {st : SemVal Tt}
        {sp' : SemVal (SemTy.prop pSrc)} {cP cT : CVal} :
        SEvalRaw prog Δ sEnv pTerm Tp sp cP →
        SemTyEquiv Tp (SemTy.prop pSrc) →
        SemValEquiv Tp (SemTy.prop pSrc) sp sp' →
        SEvalRaw prog Δ sEnv tgtTerm Tt st cT →
        SemTyEquiv Tt (SemTy.sortTy .prop) →
        SemValEquiv Tt (SemTy.sortTy .prop) st
          (SortedCode.prop pTgt).pack →
        (hImp : pSrc.holds → pTgt.holds) →
        SEvalRaw prog Δ sEnv (.liaProof ty pTerm tgtTerm cert)
          (SemTy.prop pTgt)
          (SemVal.mkProp (hImp sp'.prop_holds) ⟨.trueIntro, pTgt.trueRel⟩)
          .trueIntro
    | intEqSubst {sEnv : List (SemEntry prog)} (ty : IntType)
        {motive lhs rhs eqProof body : Term}
        {M : SemVal (SemTy.int ty) → SemProp}
        {lv rv : BitVec ty.width.bits}
        {Tl Tr Teq Tb : SemTy prog}
        {sl : SemVal Tl} {sr : SemVal Tr}
        {seq : SemVal Teq} {sb : SemVal Tb}
        {eqSv : SemVal (SemTy.prop (SemProp.isTrue (lv == rv)))}
        {bSv : SemVal (SemTy.prop (M (SemVal.mkInt lv)))}
        {cEq cB : CVal}
        {Tm : (a : SemVal (SemTy.int ty)) → (cA : CVal) →
          (SemTy.int ty).toSemType.valRel cA a → SemTy prog}
        {svm : (a : SemVal (SemTy.int ty)) → (cA : CVal) →
          (hRel : (SemTy.int ty).toSemType.valRel cA a) →
            SemVal (Tm a cA hRel)}
        {cM : (a : SemVal (SemTy.int ty)) → (cA : CVal) →
          (SemTy.int ty).toSemType.valRel cA a → CVal} :
        (∀ a cA (hRel : (SemTy.int ty).toSemType.valRel cA a),
          SEvalRaw prog Δ (⟨SemTy.int ty, a, cA, hRel⟩ :: sEnv)
            motive (Tm a cA hRel) (svm a cA hRel) (cM a cA hRel)) →
        (∀ a cA (hRel : (SemTy.int ty).toSemType.valRel cA a),
          SemTyEquiv (Tm a cA hRel) (SemTy.sortTy .prop)) →
        (∀ a cA (hRel : (SemTy.int ty).toSemType.valRel cA a),
          SemValEquiv (Tm a cA hRel) (SemTy.sortTy .prop)
            (svm a cA hRel) (SortedCode.prop (M a)).pack) →
        SEvalRaw prog Δ sEnv lhs Tl sl (.intLit ⟨ty, lv⟩) →
        BaseValEquiv prog Tl (SemTy.int ty) sl (SemVal.mkInt lv) →
        SEvalRaw prog Δ sEnv rhs Tr sr (.intLit ⟨ty, rv⟩) →
        BaseValEquiv prog Tr (SemTy.int ty) sr (SemVal.mkInt rv) →
        SEvalRaw prog Δ sEnv eqProof Teq seq cEq →
        SemTyEquiv Teq (SemTy.prop (SemProp.isTrue (lv == rv))) →
        SemValEquiv Teq (SemTy.prop (SemProp.isTrue (lv == rv))) seq eqSv →
        SEvalRaw prog Δ sEnv body Tb sb cB →
        SemTyEquiv Tb (SemTy.prop (M (SemVal.mkInt lv))) →
        SemValEquiv Tb (SemTy.prop (M (SemVal.mkInt lv))) sb bSv →
        SEvalRaw prog Δ sEnv (.intEqSubst ty motive lhs rhs eqProof body)
          (SemTy.prop (M (SemVal.mkInt rv)))
          (SemVal.mkProp ((beq_iff_eq.mp eqSv.prop_holds) ▸ bSv.prop_holds)
            ⟨.trueIntro, (M (SemVal.mkInt rv)).trueRel⟩)
          .trueIntro
    | var {sEnv : List (SemEntry prog)} {ix : Nat} {e : SemEntry prog} :
        sEnv[ix]? = some e →
        SEvalRaw prog Δ sEnv (.var ix) e.ty e.sv e.cval
    | defRef {sEnv : List (SemEntry prog)} {id : Nat} {d : CDef}
        {e : SemEntry prog} :
        prog.defs[id]? = some d →
        d.piKind = .pure →
        Δ.defs id = some e →
        CEval prog [] (wrapLams d.params.length d.body) e.cval →
        SEvalRaw prog Δ sEnv (.defRef id) e.ty e.sv e.cval
    | recCall {sEnv : List (SemEntry prog)} {defId : Nat}
        {args : List Term} {decProof : Term} {r : SelfRecSem prog}
        {sArgs : List (SemEntry prog)} {ret : SortedCode prog .s0}
        {Tm : SemTy prog} {svm : SemVal Tm}
        {mBits : BitVec r.mTy.width.bits} {cRes : CVal}
        (hMatch : RecTelValMatch prog r.tel (semEnvVals sArgs) ret) :
        Δ.recHyp = some r →
        defId = r.defId →
        args.length = r.d.params.length →
        SEvalList prog Δ sEnv args sArgs →
        SEvalRaw prog Δ sArgs.reverse r.mTerm Tm svm (.intLit ⟨r.mTy, mBits⟩) →
        SemTyEquiv Tm (SemTy.int r.mTy) →
        SemValEquiv Tm (SemTy.int r.mTy) svm (SemVal.mkInt mBits) →
        mBits.toNat < r.curMeasure →
        CEval prog (semEnvCvals sArgs.reverse) r.d.body cRes →
        (hWit : SelfRecSem.CallOk r.mTy r.mTerm r.curMeasure
          (semEnvVals sArgs)) →
        (SemTy.ofSorted ret).toSemType.valRel cRes
          (r.callSv (semEnvVals sArgs) ret hMatch hWit) →
        SEvalRaw prog Δ sEnv (.recCall defId args decProof)
          (SemTy.ofSorted ret) (r.callSv (semEnvVals sArgs) ret hMatch hWit)
          cRes
    | recCallDef {sEnv : List (SemEntry prog)} {defId : Nat}
        {args : List Term} {decProof : Term} {d : CDef} {e : SemEntry prog}
        {sArgs : List (SemEntry prog)} {TOut : SemTy prog}
        {svOut : SemVal TOut} {cRes : CVal} :
        prog.defs[defId]? = some d →
        d.piKind = .pure →
        Δ.defs defId = some e →
        args.length = d.params.length →
        CEval prog [] (wrapLams d.params.length d.body) e.cval →
        SEvalList prog Δ sEnv args sArgs →
        ApplySemList prog e.ty e.sv e.cval sArgs TOut svOut cRes →
        CEval prog (semEnvCvals sArgs.reverse) d.body cRes →
        TOut.toSemType.valRel cRes svOut →
        SEvalRaw prog Δ sEnv (.recCall defId args decProof) TOut svOut cRes
    | pi {sEnv : List (SemEntry prog)} {sA sB : TySort} {m : Mult}
        {dom cod : Term}
        {A : SortedCode prog sA}
        {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
        {cDom : CVal} {Td : SemTy prog} {svd : SemVal Td}
        {Tc : (a : SemVal (SemTy.ofSorted A)) → (cA : CVal) →
          (SemTy.ofSorted A).toSemType.valRel cA a → SemTy prog}
        {svc : (a : SemVal (SemTy.ofSorted A)) → (cA : CVal) →
          (hRel : (SemTy.ofSorted A).toSemType.valRel cA a) →
            SemVal (Tc a cA hRel)}
        {cCod : (a : SemVal (SemTy.ofSorted A)) → (cA : CVal) →
          (SemTy.ofSorted A).toSemType.valRel cA a → CVal} :
        SEvalRaw prog Δ sEnv dom Td svd cDom →
        SemTyEquiv Td (SemTy.sortTy sA) →
        SemValEquiv Td (SemTy.sortTy sA) svd A.pack →
        (∀ (a : SemVal (SemTy.ofSorted A)) (cA : CVal)
            (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
          SEvalRaw prog Δ (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv)
            cod (Tc a cA hRel) (svc a cA hRel) (cCod a cA hRel)) →
        (∀ (a : SemVal (SemTy.ofSorted A)) (cA : CVal)
            (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
          SemTyEquiv (Tc a cA hRel) (SemTy.sortTy sB)) →
        (∀ (a : SemVal (SemTy.ofSorted A)) (cA : CVal)
            (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
          SemValEquiv (Tc a cA hRel) (SemTy.sortTy sB)
            (svc a cA hRel) (B a).pack) →
        SEvalRaw prog Δ sEnv (.pi .pure m dom cod)
          (SemTy.sortTy (TySort.piSort sA sB))
          (SortedCode.mkPi A B).pack (.pi m cDom ⟨semEnvCvals sEnv, cod⟩)
    | lam {sEnv : List (SemEntry prog)} {sA sB : TySort}
        {A : SortedCode prog sA}
        {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
        {body : Term} {f : SemVal (SemTy.ofSorted (SortedCode.mkPi A B))}
        {Tb : (a : SemVal (SemTy.ofSorted A)) → (cA : CVal) →
          (SemTy.ofSorted A).toSemType.valRel cA a → SemTy prog}
        {svb : (a : SemVal (SemTy.ofSorted A)) → (cA : CVal) →
          (hRel : (SemTy.ofSorted A).toSemType.valRel cA a) →
            SemVal (Tb a cA hRel)}
        {cRes : (a : SemVal (SemTy.ofSorted A)) → (cA : CVal) →
          (SemTy.ofSorted A).toSemType.valRel cA a → CVal} :
        (∀ (a : SemVal (SemTy.ofSorted A)) (cA : CVal)
            (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
          SEvalRaw prog Δ (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv)
            body (Tb a cA hRel) (svb a cA hRel) (cRes a cA hRel)) →
        (∀ (a : SemVal (SemTy.ofSorted A)) (cA : CVal)
            (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
          SemTyEquiv (Tb a cA hRel) (SemTy.ofSorted (B a))) →
        (∀ (a : SemVal (SemTy.ofSorted A)) (cA : CVal)
            (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
          SemValEquiv (Tb a cA hRel) (SemTy.ofSorted (B a)) (svb a cA hRel)
            (SortedCode.mkPi_app f a)) →
        SEvalRaw prog Δ sEnv (.lam body)
          (SemTy.ofSorted (SortedCode.mkPi A B)) f
          (.lam ⟨semEnvCvals sEnv, body⟩)
    | app {sEnv : List (SemEntry prog)} {sA sB : TySort}
        {A : SortedCode prog sA}
        {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
        {fn arg : Term} {Tf Ta : SemTy prog} {f0 : SemVal Tf} {a0 : SemVal Ta}
        {f : SemVal (SemTy.ofSorted (SortedCode.mkPi A B))}
        {a : SemVal (SemTy.ofSorted A)} {cl : CClosure} {cA cRes : CVal} :
        SEvalRaw prog Δ sEnv fn Tf f0 (.lam cl) →
        BaseValEquiv prog Tf (SemTy.ofSorted (SortedCode.mkPi A B)) f0 f →
        SEvalRaw prog Δ sEnv arg Ta a0 cA →
        SemTyEquiv Ta (SemTy.ofSorted A) →
        SemValEquiv Ta (SemTy.ofSorted A) a0 a →
        CEval prog (cA :: cl.env) cl.body cRes →
        SEvalRaw prog Δ sEnv (.app fn arg) (SemTy.ofSorted (B a))
          (SortedCode.mkPi_app f a) cRes
    | appTrueIntro {sEnv : List (SemEntry prog)} {sA sB : TySort}
        {A : SortedCode prog sA}
        {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
        {fn arg : Term} {Tf Ta : SemTy prog} {f0 : SemVal Tf} {a0 : SemVal Ta}
        {f : SemVal (SemTy.ofSorted (SortedCode.mkPi A B))}
        {a : SemVal (SemTy.ofSorted A)} {cA : CVal} :
        SEvalRaw prog Δ sEnv fn Tf f0 .trueIntro →
        BaseValEquiv prog Tf (SemTy.ofSorted (SortedCode.mkPi A B)) f0 f →
        SEvalRaw prog Δ sEnv arg Ta a0 cA →
        SemTyEquiv Ta (SemTy.ofSorted A) →
        SemValEquiv Ta (SemTy.ofSorted A) a0 a →
        (∀ x, IsPropTy (SemTy.ofSorted (B x))) →
        SEvalRaw prog Δ sEnv (.app fn arg) (SemTy.ofSorted (B a))
          (SortedCode.mkPi_app f a) .trueIntro
    | letIn {sEnv : List (SemEntry prog)} {m : Mult} {ty val body : Term}
        {Tv0 Tv Tb : SemTy prog} {sv0 : SemVal Tv0} {sv : SemVal Tv}
        {sb : SemVal Tb} {cV cB : CVal}
        (hVal : SEvalRaw prog Δ sEnv val Tv0 sv0 cV)
        (hTvEq : SemTyEquiv Tv0 Tv) (hSvEq : SemValEquiv Tv0 Tv sv0 sv)
        (hRel : Tv.toSemType.valRel cV sv) :
        SEvalRaw prog Δ (⟨Tv, sv, cV, hRel⟩ :: sEnv) body Tb sb cB →
        SEvalRaw prog Δ sEnv (.letIn m ty val body) Tb sb cB
    | primBinInt {sEnv : List (SemEntry prog)} {op : CoreBinOp}
        {ty : IntType} {l r : Term} {lv rv res : BitVec ty.width.bits}
        {Tl Tr : SemTy prog} {sl : SemVal Tl} {sr : SemVal Tr} :
        evalPureCVal op ⟨ty, lv⟩ ⟨ty, rv⟩ = .intLit ⟨ty, res⟩ →
        SEvalRaw prog Δ sEnv l Tl sl (.intLit ⟨ty, lv⟩) →
        BaseValEquiv prog Tl (SemTy.int ty) sl (SemVal.mkInt lv) →
        SEvalRaw prog Δ sEnv r Tr sr (.intLit ⟨ty, rv⟩) →
        BaseValEquiv prog Tr (SemTy.int ty) sr (SemVal.mkInt rv) →
        SEvalRaw prog Δ sEnv (.primBin op ty l r) (SemTy.int ty)
          (SemVal.mkInt res) (.intLit ⟨ty, res⟩)
    | primBinCmp {sEnv : List (SemEntry prog)} {op : CoreBinOp}
        {ty : IntType} {l r : Term} {lv rv : BitVec ty.width.bits} {b : Bool}
        {Tl Tr : SemTy prog} {sl : SemVal Tl} {sr : SemVal Tr} :
        evalPureCVal op ⟨ty, lv⟩ ⟨ty, rv⟩ = .bool b →
        SEvalRaw prog Δ sEnv l Tl sl (.intLit ⟨ty, lv⟩) →
        BaseValEquiv prog Tl (SemTy.int ty) sl (SemVal.mkInt lv) →
        SEvalRaw prog Δ sEnv r Tr sr (.intLit ⟨ty, rv⟩) →
        BaseValEquiv prog Tr (SemTy.int ty) sr (SemVal.mkInt rv) →
        SEvalRaw prog Δ sEnv (.primBin op ty l r) SemTy.bool
          (SemVal.mkBool b) (.bool b)
    | divUnchecked {sEnv : List (SemEntry prog)} {op : CoreDivOp}
        {ty : IntType} {l r nz noOv : Term} {lv rv : BitVec ty.width.bits}
        {Tl Tr Tnz Tnov : SemTy prog}
        {sl : SemVal Tl} {sr : SemVal Tr}
        {snz : SemVal Tnz} {snov : SemVal Tnov}
        {nzSv : SemVal (SemTy.prop (SemProp.isTrue
          (!(IntVal.isZero ⟨ty, rv⟩))))}
        {novSv : SemVal (SemTy.prop (SemProp.isTrue
          (!IntVal.isDivOverflow ⟨ty, lv⟩ ⟨ty, rv⟩)))}
        {cNz cNov : CVal} :
        SEvalRaw prog Δ sEnv l Tl sl (.intLit ⟨ty, lv⟩) →
        BaseValEquiv prog Tl (SemTy.int ty) sl (SemVal.mkInt lv) →
        SEvalRaw prog Δ sEnv r Tr sr (.intLit ⟨ty, rv⟩) →
        BaseValEquiv prog Tr (SemTy.int ty) sr (SemVal.mkInt rv) →
        SEvalRaw prog Δ sEnv nz Tnz snz cNz →
        SemTyEquiv Tnz (SemTy.prop (SemProp.isTrue
          (!(IntVal.isZero ⟨ty, rv⟩)))) →
        SemValEquiv Tnz (SemTy.prop (SemProp.isTrue
          (!(IntVal.isZero ⟨ty, rv⟩)))) snz nzSv →
        SEvalRaw prog Δ sEnv noOv Tnov snov cNov →
        SemTyEquiv Tnov (SemTy.prop (SemProp.isTrue
          (!IntVal.isDivOverflow ⟨ty, lv⟩ ⟨ty, rv⟩))) →
        SemValEquiv Tnov (SemTy.prop (SemProp.isTrue
          (!IntVal.isDivOverflow ⟨ty, lv⟩ ⟨ty, rv⟩))) snov novSv →
        (IntVal.mk ty rv).isZero = false →
        IntVal.isDivOverflow ⟨ty, lv⟩ ⟨ty, rv⟩ = false →
        SEvalRaw prog Δ sEnv (.divUnchecked op ty l r nz noOv) (SemTy.int ty)
          (SemVal.mkInt (evalBitVecDivOp op ty lv rv))
          (.intLit ⟨ty, evalBitVecDivOp op ty lv rv⟩)
    | tupleTy {sEnv : List (SemEntry prog)} {f1 f2 : Term} {rest : List Term}
        {T : TupleSem} {vT : TupleTail0 prog (rest.length + 2) T}
        {P : T.Carrier → SemProp} :
        SEvalTupleTail prog Δ sEnv (f1 :: f2 :: rest) vT P →
        SEvalRaw prog Δ sEnv (.tupleTy (f1 :: f2 :: rest)) (SemTy.sortTy .s0)
          (SortedCode.mkTupleFull rest.length vT P).pack
          (.tupleTy false (semEnvCvals sEnv) (f1 :: f2 :: rest))
    | tupleLit {sEnv : List (SemEntry prog)} {e1 e2 : Term} {eRest : List Term}
        {A : Space0Ty prog} {T : TupleSem}
        {vT : TupleTail0 prog (eRest.length + 2) T}
        {x : T.Carrier} {cs : List CVal}
        {yBase : SemVal (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)} :
        SemTyEquiv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)
          (SemTy.ofSorted (SortedCode.mkTuple eRest.length vT)) →
        SemValEquiv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)
          (SemTy.ofSorted (SortedCode.mkTuple eRest.length vT))
          yBase ⟨⟨⟨x⟩⟩⟩ →
        SEvalTupleElems prog Δ sEnv vT (e1 :: e2 :: eRest) x cs →
        (hPred : ((SortedCode.s0 A).predOf yBase).holds) →
        SEvalRaw prog Δ sEnv (.tupleLit (e1 :: e2 :: eRest))
          (SemTy.ofSorted (.s0 A))
          (SortedCode.mkRefineMk (SortedCode.s0 A) yBase hPred)
          (.tupleLit cs)
    | tupleProj {sEnv : List (SemEntry prog)} {ix arity n : Nat}
        {pTerm : Term} {Tp : SemTy prog} {p0 : SemVal Tp}
        {T : TupleSem} {vT : TupleTail0 prog (n + 2) T}
        {pVal : SemVal (SemTy.ofSorted (SortedCode.mkTuple n vT))}
        {cs : List CVal} {cOut : CVal}
        (hLen : cs.length = arity) (hAr : arity = n + 2)
        (hIx : ix < n + 2) :
        SEvalRaw prog Δ sEnv pTerm Tp p0 (.tupleLit cs) →
        BaseValEquiv prog Tp
          (SemTy.ofSorted (SortedCode.mkTuple n vT)) p0 pVal →
        cs[ix]? = some cOut →
        SEvalRaw prog Δ sEnv (.tupleProj ix arity pTerm)
          (SemTy.ofSorted (tupleTailProjTy vT ix hIx pVal.down.down.down))
          (tupleTailProjVal vT ix hIx pVal.down.down.down) cOut
    | refineTy {sEnv : List (SemEntry prog)} {tyTerm predTerm : Term}
        {A : Space0Ty prog} {P : SemVal (SemTy.ofSorted (.s0 A)) → SemProp}
        {Tt : SemTy prog} {svt : SemVal Tt} {cTy : CVal}
        {Tp : (a : SemVal (SemTy.ofSorted (.s0 A))) → (cA : CVal) →
          (SemTy.ofSorted (.s0 A)).toSemType.valRel cA a → SemTy prog}
        {svp : (a : SemVal (SemTy.ofSorted (.s0 A))) → (cA : CVal) →
          (hRel : (SemTy.ofSorted (.s0 A)).toSemType.valRel cA a) →
            SemVal (Tp a cA hRel)}
        {cP : (a : SemVal (SemTy.ofSorted (.s0 A))) → (cA : CVal) →
          (SemTy.ofSorted (.s0 A)).toSemType.valRel cA a → CVal} :
        SEvalRaw prog Δ sEnv tyTerm Tt svt cTy →
        SemTyEquiv Tt (SemTy.sortTy .s0) →
        SemValEquiv Tt (SemTy.sortTy .s0) svt (SortedCode.s0 A).pack →
        (∀ (a : SemVal (SemTy.ofSorted (.s0 A))) (cA : CVal)
            (hRel : (SemTy.ofSorted (.s0 A)).toSemType.valRel cA a),
          SEvalRaw prog Δ
            (⟨SemTy.ofSorted (.s0 A), a, cA, hRel⟩ :: sEnv)
            predTerm (Tp a cA hRel) (svp a cA hRel) (cP a cA hRel)) →
        (∀ (a : SemVal (SemTy.ofSorted (.s0 A))) (cA : CVal)
            (hRel : (SemTy.ofSorted (.s0 A)).toSemType.valRel cA a),
          SemTyEquiv (Tp a cA hRel) (SemTy.sortTy .prop)) →
        (∀ (a : SemVal (SemTy.ofSorted (.s0 A))) (cA : CVal)
            (hRel : (SemTy.ofSorted (.s0 A)).toSemType.valRel cA a),
          SemValEquiv (Tp a cA hRel) (SemTy.sortTy .prop)
            (svp a cA hRel) (SortedCode.prop (P a)).pack) →
        SEvalRaw prog Δ sEnv (.refineTy tyTerm predTerm) (SemTy.sortTy .s0)
          (SortedCode.mkRefine (.s0 A) P).pack
          (.refineTy cTy { env := semEnvCvals sEnv, body := predTerm })
    | baseOf {sEnv : List (SemEntry prog)} {tyTerm : Term}
        {A : Space0Ty prog} {Tt : SemTy prog} {svt : SemVal Tt}
        {cTy bc : CVal} :
        SEvalRaw prog Δ sEnv tyTerm Tt svt cTy →
        SemTyEquiv Tt (SemTy.sortTy .s0) →
        SemValEquiv Tt (SemTy.sortTy .s0) svt (SortedCode.s0 A).pack →
        baseOfCVal cTy = some bc →
        SEvalRaw prog Δ sEnv (.baseOf tyTerm) (SemTy.sortTy .s0)
          (SortedCode.s0 A).mkBaseOf.pack bc
    | refineMk {sEnv : List (SemEntry prog)} {vTerm pTerm : Term}
        {A : Space0Ty prog} {Tv : SemTy prog} {v0 : SemVal Tv}
        {y : SemVal (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)} {cV : CVal} :
        SEvalRaw prog Δ sEnv vTerm Tv v0 cV →
        SemTyEquiv Tv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) →
        SemValEquiv Tv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) v0 y →
        (hPred : ((SortedCode.s0 A).predOf y).holds) →
        SEvalRaw prog Δ sEnv (.refineMk vTerm pTerm)
          (SemTy.ofSorted (.s0 A))
          (SortedCode.mkRefineMk (SortedCode.s0 A) y hPred) cV
    | unrefine {sEnv : List (SemEntry prog)} {tTerm : Term}
        {A : Space0Ty prog} {Tt : SemTy prog} {t0 : SemVal Tt}
        {sv : SemVal (SemTy.ofSorted (.s0 A))} {c : CVal} :
        SEvalRaw prog Δ sEnv tTerm Tt t0 c →
        SemTyEquiv Tt (SemTy.ofSorted (.s0 A)) →
        SemValEquiv Tt (SemTy.ofSorted (.s0 A)) t0 sv →
        SEvalRaw prog Δ sEnv (.unrefine tTerm)
          (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)
          (SortedCode.unrefine sv) c
    | proofOf {sEnv : List (SemEntry prog)} {tTerm : Term}
        {A : Space0Ty prog} {Tt : SemTy prog} {t0 : SemVal Tt}
        {sv : SemVal (SemTy.ofSorted (.s0 A))} {c : CVal} :
        SEvalRaw prog Δ sEnv tTerm Tt t0 c →
        SemTyEquiv Tt (SemTy.ofSorted (.s0 A)) →
        SemValEquiv Tt (SemTy.ofSorted (.s0 A)) t0 sv →
        SEvalRaw prog Δ sEnv (.proofOf tTerm)
          (SemTy.prop ((SortedCode.s0 A).predOf (SortedCode.unrefine sv)))
          (SemVal.mkProp (SortedCode.predOf_holds_of_val sv)
            ⟨.trueIntro,
              ((SortedCode.s0 A).predOf (SortedCode.unrefine sv)).trueRel⟩)
          .trueIntro
    | liftTy {sEnv : List (SemEntry prog)} {sA sO : TySort} {delta : Nat}
        {tyTerm : Term} {Tt : SemTy prog} {st : SemVal Tt}
        {A : SortedCode prog sA} {hLift : TySort.liftSort delta sA = some sO}
        {cTy : CVal} :
        SEvalRaw prog Δ sEnv tyTerm Tt st cTy →
        SemTyEquiv Tt (SemTy.sortTy sA) →
        SemValEquiv Tt (SemTy.sortTy sA) st A.pack →
        SEvalRaw prog Δ sEnv (.liftTy delta tyTerm) (SemTy.sortTy sO)
          (SortedCode.mkLift delta A hLift).pack (.liftTy delta cTy)
    | lift {sEnv : List (SemEntry prog)} {sA sO : TySort} {delta : Nat}
        {vTerm : Term} {Tv : SemTy prog} {v0 : SemVal Tv}
        {A : SortedCode prog sA} {hLift : TySort.liftSort delta sA = some sO}
        {a : SemVal (SemTy.ofSorted A)} {cA : CVal} :
        SEvalRaw prog Δ sEnv vTerm Tv v0 cA →
        SemTyEquiv Tv (SemTy.ofSorted A) →
        SemValEquiv Tv (SemTy.ofSorted A) v0 a →
        SEvalRaw prog Δ sEnv (.lift vTerm)
          (SemTy.ofSorted (SortedCode.mkLift delta A hLift))
          (SortedCode.mkLift_up delta hLift a) (.lift cA)
    | lower {sEnv : List (SemEntry prog)} {sA sO : TySort} {delta : Nat}
        {vTerm : Term} {Tv : SemTy prog} {v0 : SemVal Tv}
        {A : SortedCode prog sA} {hLift : TySort.liftSort delta sA = some sO}
        {x : SemVal (SemTy.ofSorted (SortedCode.mkLift delta A hLift))}
        {cA : CVal} :
        SEvalRaw prog Δ sEnv vTerm Tv v0 (.lift cA) →
        BaseValEquiv prog Tv
          (SemTy.ofSorted (SortedCode.mkLift delta A hLift)) v0 x →
        SEvalRaw prog Δ sEnv (.lower vTerm) (SemTy.ofSorted A)
          (SortedCode.mkLift_down x) cA
    | unitRec {sEnv : List (SemEntry prog)} {motive scrut body : Term}
        {sM : TySort} {M : SemVal (SemTy.unit (prog := prog)) →
          SortedCode prog sM}
        {Ts Tb : SemTy prog} {s0 : SemVal Ts} {b0 : SemVal Tb}
        {sv : SemVal (SemTy.ofSorted (M SemVal.mkUnit))} {cB : CVal}
        {Tm : (u : SemVal (SemTy.unit (prog := prog))) → (cU : CVal) →
          SemTy.unit.toSemType.valRel cU u → SemTy prog}
        {svm : (u : SemVal (SemTy.unit (prog := prog))) → (cU : CVal) →
          (hRel : SemTy.unit.toSemType.valRel cU u) → SemVal (Tm u cU hRel)}
        {cM : (u : SemVal (SemTy.unit (prog := prog))) → (cU : CVal) →
          SemTy.unit.toSemType.valRel cU u → CVal} :
        (∀ u cU (hRel : SemTy.unit.toSemType.valRel cU u),
          SEvalRaw prog Δ (⟨SemTy.unit, u, cU, hRel⟩ :: sEnv)
            motive (Tm u cU hRel) (svm u cU hRel) (cM u cU hRel)) →
        (∀ u cU (hRel : SemTy.unit.toSemType.valRel cU u),
          SemTyEquiv (Tm u cU hRel) (SemTy.sortTy sM)) →
        (∀ u cU (hRel : SemTy.unit.toSemType.valRel cU u),
          SemValEquiv (Tm u cU hRel) (SemTy.sortTy sM)
            (svm u cU hRel) (M u).pack) →
        SEvalRaw prog Δ sEnv scrut Ts s0 .unit →
        BaseValEquiv prog Ts SemTy.unit s0 SemVal.mkUnit →
        SEvalRaw prog Δ sEnv body Tb b0 cB →
        SemTyEquiv Tb (SemTy.ofSorted (M SemVal.mkUnit)) →
        SemValEquiv Tb (SemTy.ofSorted (M SemVal.mkUnit)) b0 sv →
        SEvalRaw prog Δ sEnv (.unitRec motive scrut body)
          (SemTy.ofSorted (M SemVal.mkUnit)) sv cB
    | boolRecTrue {sEnv : List (SemEntry prog)} {motive scrut tBr eBr : Term}
        {sM : TySort} {M : SemVal (SemTy.bool (prog := prog)) →
          SortedCode prog sM}
        {Ts Tt : SemTy prog} {s0 : SemVal Ts} {t0 : SemVal Tt}
        {sv : SemVal (SemTy.ofSorted (M (SemVal.mkBool true)))} {cT : CVal}
        {Tm : (b : SemVal (SemTy.bool (prog := prog))) → (cB : CVal) →
          SemTy.bool.toSemType.valRel cB b → SemTy prog}
        {svm : (b : SemVal (SemTy.bool (prog := prog))) → (cB : CVal) →
          (hRel : SemTy.bool.toSemType.valRel cB b) → SemVal (Tm b cB hRel)}
        {cM : (b : SemVal (SemTy.bool (prog := prog))) → (cB : CVal) →
          SemTy.bool.toSemType.valRel cB b → CVal} :
        (∀ b cB (hRel : SemTy.bool.toSemType.valRel cB b),
          SEvalRaw prog Δ (⟨SemTy.bool, b, cB, hRel⟩ :: sEnv)
            motive (Tm b cB hRel) (svm b cB hRel) (cM b cB hRel)) →
        (∀ b cB (hRel : SemTy.bool.toSemType.valRel cB b),
          SemTyEquiv (Tm b cB hRel) (SemTy.sortTy sM)) →
        (∀ b cB (hRel : SemTy.bool.toSemType.valRel cB b),
          SemValEquiv (Tm b cB hRel) (SemTy.sortTy sM)
            (svm b cB hRel) (M b).pack) →
        SEvalRaw prog Δ sEnv scrut Ts s0 (.bool true) →
        BaseValEquiv prog Ts SemTy.bool s0 (SemVal.mkBool true) →
        SEvalRaw prog Δ (⟨SemTy.prop (SemProp.isTrue true),
          SemVal.mkIsTrue rfl, .trueIntro, trivial⟩ :: sEnv)
          tBr Tt t0 cT →
        SemTyEquiv Tt (SemTy.ofSorted (M (SemVal.mkBool true))) →
        SemValEquiv Tt (SemTy.ofSorted (M (SemVal.mkBool true))) t0 sv →
        SEvalRaw prog Δ sEnv (.boolRec motive scrut tBr eBr)
          (SemTy.ofSorted (M (SemVal.mkBool true))) sv cT
    | boolRecFalse {sEnv : List (SemEntry prog)} {motive scrut tBr eBr : Term}
        {sM : TySort} {M : SemVal (SemTy.bool (prog := prog)) →
          SortedCode prog sM}
        {Ts Te : SemTy prog} {s0 : SemVal Ts} {e0 : SemVal Te}
        {sv : SemVal (SemTy.ofSorted (M (SemVal.mkBool false)))} {cE : CVal}
        {Tm : (b : SemVal (SemTy.bool (prog := prog))) → (cB : CVal) →
          SemTy.bool.toSemType.valRel cB b → SemTy prog}
        {svm : (b : SemVal (SemTy.bool (prog := prog))) → (cB : CVal) →
          (hRel : SemTy.bool.toSemType.valRel cB b) → SemVal (Tm b cB hRel)}
        {cM : (b : SemVal (SemTy.bool (prog := prog))) → (cB : CVal) →
          SemTy.bool.toSemType.valRel cB b → CVal} :
        (∀ b cB (hRel : SemTy.bool.toSemType.valRel cB b),
          SEvalRaw prog Δ (⟨SemTy.bool, b, cB, hRel⟩ :: sEnv)
            motive (Tm b cB hRel) (svm b cB hRel) (cM b cB hRel)) →
        (∀ b cB (hRel : SemTy.bool.toSemType.valRel cB b),
          SemTyEquiv (Tm b cB hRel) (SemTy.sortTy sM)) →
        (∀ b cB (hRel : SemTy.bool.toSemType.valRel cB b),
          SemValEquiv (Tm b cB hRel) (SemTy.sortTy sM)
            (svm b cB hRel) (M b).pack) →
        SEvalRaw prog Δ sEnv scrut Ts s0 (.bool false) →
        BaseValEquiv prog Ts SemTy.bool s0 (SemVal.mkBool false) →
        SEvalRaw prog Δ (⟨SemTy.prop (SemProp.isTrue true),
          SemVal.mkIsTrue rfl, .trueIntro, trivial⟩ :: sEnv)
          eBr Te e0 cE →
        SemTyEquiv Te (SemTy.ofSorted (M (SemVal.mkBool false))) →
        SemValEquiv Te (SemTy.ofSorted (M (SemVal.mkBool false))) e0 sv →
        SEvalRaw prog Δ sEnv (.boolRec motive scrut tBr eBr)
          (SemTy.ofSorted (M (SemVal.mkBool false))) sv cE
    | ann {sEnv : List (SemEntry prog)} {t ty : Term} {T : SemTy prog}
        {sv : SemVal T} {c : CVal} :
        SEvalRaw prog Δ sEnv t T sv c →
        SEvalRaw prog Δ sEnv (.ann t ty) T sv c

  public inductive SEvalList (prog : CProgram) (Δ : DefTable prog) :
      List (SemEntry prog) → List Term → List (SemEntry prog) → Prop where
    | nil {sEnv : List (SemEntry prog)} : SEvalList prog Δ sEnv [] []
    | cons {sEnv : List (SemEntry prog)} {a : Term} {as : List Term}
        {T0 : SemTy prog} {sv0 : SemVal T0} {e : SemEntry prog}
        {rest : List (SemEntry prog)} :
        SEvalRaw prog Δ sEnv a T0 sv0 e.cval →
        SemTyEquiv T0 e.ty →
        SemValEquiv T0 e.ty sv0 e.sv →
        SEvalList prog Δ sEnv as rest →
        SEvalList prog Δ sEnv (a :: as) (e :: rest)

  public inductive SEvalTupleTail (prog : CProgram) (Δ : DefTable prog) :
      List (SemEntry prog) → (fs : List Term) → {T : TupleSem} →
      TupleTail0 prog fs.length T → (T.Carrier → SemProp) → Prop where
    | last {sEnv : List (SemEntry prog)} {f : Term}
        {Tf : SemTy prog} {svf : SemVal Tf} {cF : CVal}
        {A : Space0Ty prog} :
        SEvalRaw prog Δ sEnv f Tf svf cF →
        SemTyEquiv Tf (SemTy.sortTy .s0) →
        SemValEquiv Tf (SemTy.sortTy .s0) svf (SortedCode.s0 A).pack →
        SEvalTupleTail prog Δ sEnv [f] (.last A.2.baseView) A.predFn
    | cons {sEnv : List (SemEntry prog)} {f f2 : Term} {rest : List Term}
        {Tf : SemTy prog} {svf : SemVal Tf} {cF : CVal}
        {A : Space0Ty prog}
        {R : A.baseOf.1.Carrier → TupleSem}
        {vR : ∀ a : A.baseOf.1.Carrier,
          TupleTail0 prog (rest.length + 1) (R a)}
        {PR : ∀ a : A.baseOf.1.Carrier, (R a).Carrier → SemProp} :
        SEvalRaw prog Δ sEnv f Tf svf cF →
        SemTyEquiv Tf (SemTy.sortTy .s0) →
        SemValEquiv Tf (SemTy.sortTy .s0) svf (SortedCode.s0 A).pack →
        (∀ (a : A.baseOf.1.Carrier) (cA : CVal)
            (hRel : A.baseOf.1.valRel cA a),
          SEvalTupleTail prog Δ
            (⟨SemTy.ofSorted (.s0 A.baseOf), ⟨⟨⟨a⟩⟩⟩, cA,
              hRel⟩ ::
              sEnv)
            (f2 :: rest) (vR a) (PR a)) →
        SEvalTupleTail prog Δ sEnv (f :: f2 :: rest)
          (.cons A.2.baseView vR)
          (fun p => mkPropAndSem (A.predFn p.1) (PR p.1 p.2))

  public inductive SEvalTupleElems (prog : CProgram) (Δ : DefTable prog) :
      List (SemEntry prog) → {n : Nat} → {T : TupleSem} →
      TupleTail0 prog n T → List Term → T.Carrier → List CVal →
      Prop where
    | last {sEnv : List (SemEntry prog)} {A : SemType.{0}}
        {vA : BaseView0 prog A}
        {e : Term} {Te : SemTy prog} {sve : SemVal Te}
        {a : A.Carrier} {ca : CVal} :
        SEvalRaw prog Δ sEnv e Te sve ca →
        SemTyEquiv Te (SemTy.ofSorted (.s0 ⟨A, .base vA⟩)) →
        SemValEquiv Te (SemTy.ofSorted (.s0 ⟨A, .base vA⟩))
          sve ⟨⟨⟨a⟩⟩⟩ →
        SEvalTupleElems prog Δ sEnv (.last vA) [e] a [ca]
    | cons {sEnv : List (SemEntry prog)} {n : Nat} {A : SemType.{0}}
        {vA : BaseView0 prog A} {R : A.Carrier → TupleSem}
        {vR : ∀ a : A.Carrier, TupleTail0 prog (n + 1) (R a)}
        {e : Term} {es : List Term} {Te : SemTy prog} {sve : SemVal Te}
        {a : A.Carrier} {rest : (R a).Carrier}
        {ca : CVal} {cs : List CVal} :
        SEvalRaw prog Δ sEnv e Te sve ca →
        SemTyEquiv Te (SemTy.ofSorted (.s0 ⟨A, .base vA⟩)) →
        SemValEquiv Te (SemTy.ofSorted (.s0 ⟨A, .base vA⟩))
          sve ⟨⟨⟨a⟩⟩⟩ →
        SEvalTupleElems prog Δ sEnv (vR a) es rest cs →
        SEvalTupleElems prog Δ sEnv (.cons vA vR) (e :: es)
          ⟨a, rest⟩ (ca :: cs)
end

/-- Typed semantic big-step evaluation (wrapping `SEvalRaw` with one cast). -/
@[expose] public def SEval (prog : CProgram) (Δ : DefTable prog)
    (sEnv : List (SemEntry prog)) (t : Term) (T : SemTy prog) (sv : SemVal T)
    (c : CVal) : Prop :=
  ∃ (T0 : SemTy prog) (sv0 : SemVal T0),
    SEvalRaw prog Δ sEnv t T0 sv0 c ∧
    SemTyEquiv T0 T ∧ SemValEquiv T0 T sv0 sv

public theorem SEval.ofRaw {prog : CProgram} {Δ : DefTable prog}
    {sEnv : List (SemEntry prog)} {t : Term} {T : SemTy prog} {sv : SemVal T}
    {c : CVal} (h : SEvalRaw prog Δ sEnv t T sv c) :
    SEval prog Δ sEnv t T sv c :=
  ⟨T, sv, h, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩

public theorem SEval.cast {prog : CProgram} {Δ : DefTable prog}
    {sEnv : List (SemEntry prog)} {t : Term} {T1 T2 : SemTy prog}
    {sv1 : SemVal T1} {sv2 : SemVal T2} {c : CVal}
    (h : SEval prog Δ sEnv t T1 sv1 c)
    (hT : SemTyEquiv T1 T2) (hV : SemValEquiv T1 T2 sv1 sv2) :
    SEval prog Δ sEnv t T2 sv2 c := by
  obtain ⟨T0, sv0, hRaw, hT0, hV0⟩ := h
  exact ⟨T0, sv0, hRaw, SemTyEquiv.trans hT0 hT,
    SemValEquiv.trans hT0 hT hV0 hV⟩

mutual
  public theorem SEvalRaw.toCEval {prog : CProgram} {Δ : DefTable prog}
      {sEnv : List (SemEntry prog)} {t : Term} {T : SemTy prog}
      {sv : SemVal T} {c : CVal}
      (h : SEvalRaw prog Δ sEnv t T sv c) :
      CEval prog (semEnvCvals sEnv) t c := by
    match h with
    | .space0 _ => exact .space _ 0
    | .space1 _ => exact .space _ 1
    | .prop _ => exact .prop _
    | .propTrue _ => exact .propTrue _
    | .intTy _ ty => exact .intTy _ ty
    | .unitTy _ => exact .unitTy _
    | .boolTy _ => exact .boolTy _
    | .neverTy _ => exact .neverTy _
    | .unitLit _ => exact .unitLit _
    | .boolLit _ b => exact .boolLit _ b
    | .intLit _ v => exact .intLit _ v
    | .trueIntro _ => exact .trueIntro _
    | .isTrue hC _ _ => exact .isTrue hC.toCEval
    | .propAndTrueLeft hL _ _ _ _ _ hR _ _ hProp =>
      exact .propAndTrueLeft hProp hL.toCEval hR.toCEval
    | .propAndTrueRight (eQ := eQ) hEq hL _ _ hNe hProp _ _ _ =>
      have hEnv : semEnvCvals [eQ] = [.propTrue] := by
        simp [semEnvCvals, hEq]
      have hL' := hL.toCEval
      rw [hEnv] at hL'
      rw [hEnv]
      exact .propAndTrueRight hProp hL' hNe
    | .propAnd hL _ _ hNe hNot _ _ _ =>
      exact .propAnd hL.toCEval hNe hNot
    | .predOf hT _ _ hV _ _ hP =>
      exact .predOf hT.toCEval hV.toCEval hP
    | .propAndIntro _ _ _ _ _ _ => exact .propAndIntro _ _ _
    | .propWeaken _ _ _ _ _ _ _ => exact .propWeaken _ _ _
    | .liaProof _ _ _ _ _ _ _ _ _ => exact .liaProof _ _ _ _ _
    | .intEqSubst .. => exact .intEqSubst _ _ _ _ _ _ _
    | .var hGet => exact .var (by simp [semEnvCvals, hGet])
    | .defRef hDef hPure _ hBody => exact .defRef hDef hPure hBody
    | .pi hDom _ _ _ _ _ => exact .pi hDom.toCEval
    | .lam _ _ _ => exact .lam _ _
    | .app hFn _ hArg _ _ hBody =>
      exact .app hFn.toCEval hArg.toCEval hBody
    | .appTrueIntro hFn _ _ _ _ _ => exact .appTrueIntro hFn.toCEval
    | .letIn hVal _ _ _ hBody => exact .letIn hVal.toCEval hBody.toCEval
    | @SEvalRaw.primBinInt _ _ _ op ty _ _ lv rv _ _ _ _ _ hOp hL _ hR _ =>
      have hP := CEval.primBin (op := op) (ty := ty) rfl rfl
        hL.toCEval hR.toCEval
      rw [hOp] at hP; exact hP
    | @SEvalRaw.primBinCmp _ _ _ op ty _ _ lv rv _ _ _ _ _ hOp hL _ hR _ =>
      have hP := CEval.primBin (op := op) (ty := ty) rfl rfl
        hL.toCEval hR.toCEval
      rw [hOp] at hP; exact hP
    | @SEvalRaw.divUnchecked _ _ _ op ty _ _ _ _ lv rv _ _ _ _ _ _ _ _ _ _
        _ _ hL _ hR _ _ _ _ _ _ _ hZ hOv =>
      exact .divUnchecked rfl rfl hZ hOv (evalCoreDivOp_eq_some op lv rv)
        hL.toCEval hR.toCEval
    | .tupleTy _ => exact .tupleTy _ _
    | .tupleLit _ _ hElems _ =>
      exact .tupleLit (SEvalTupleElems.toCEvalList hElems)
    | .tupleProj hLen _ _ hP _ hGet =>
      exact .tupleProj hP.toCEval hLen hGet
    | .refineTy hTy _ _ _ _ _ => exact .refineTy hTy.toCEval
    | .baseOf hTy _ _ hBase => exact .baseOf hTy.toCEval hBase
    | .refineMk hV _ _ _ => exact .refineMk hV.toCEval
    | .unrefine hT _ _ => exact .unrefine hT.toCEval
    | .proofOf hT _ _ => exact .proofOf hT.toCEval
    | .liftTy hT _ _ => exact .liftTy hT.toCEval
    | .lift hV _ _ => exact .lift hV.toCEval
    | .lower hV _ => exact .lower hV.toCEval
    | .unitRec _ _ _ hS _ hB _ _ => exact .unitRec hS.toCEval hB.toCEval
    | .boolRecTrue _ _ _ hS _ hT _ _ => exact .boolRecTrue hS.toCEval hT.toCEval
    | .boolRecFalse _ _ _ hS _ hE _ _ =>
      exact .boolRecFalse hS.toCEval hE.toCEval
    | .ann hIn => exact .ann hIn.toCEval
    | .recCall (r := r) (sArgs := sArgs) _ _ hId hLen hArgs
        _ _ _ _ hCEv _ _ =>
      subst hId
      have hCEv' : CEval prog (semEnvCvals sArgs).reverse r.d.body c := by
        simpa [semEnvCvals, List.map_reverse] using hCEv
      exact .recCall r.hDef r.hPure hLen (SEvalList.toCEvalList hArgs) hCEv'
    | .recCallDef (d := d) (sArgs := sArgs) hDef hPure _ hLen _ hArgs _
        hBody _ =>
      have hBody' : CEval prog (semEnvCvals sArgs).reverse d.body c := by
        simpa [semEnvCvals, List.map_reverse] using hBody
      exact .recCall hDef hPure hLen (SEvalList.toCEvalList hArgs) hBody'
  termination_by structural h

  public theorem SEvalList.toCEvalList {prog : CProgram} {Δ : DefTable prog}
      {sEnv : List (SemEntry prog)} {es : List Term}
      {sArgs : List (SemEntry prog)} (h : SEvalList prog Δ sEnv es sArgs) :
      CEvalList prog (semEnvCvals sEnv) es (semEnvCvals sArgs) := by
    match h with
    | .nil => exact .nil
    | .cons hA _ _ hRest => exact .cons hA.toCEval hRest.toCEvalList
  termination_by structural h

  public theorem SEvalTupleElems.toCEvalList {prog : CProgram}
      {Δ : DefTable prog} {sEnv : List (SemEntry prog)} {n : Nat}
      {T : TupleSem} {vT : TupleTail0 prog n T} {es : List Term}
      {x : T.Carrier} {cs : List CVal}
      (h : SEvalTupleElems prog Δ sEnv vT es x cs) :
      CEvalList prog (semEnvCvals sEnv) es cs := by
    match h with
    | .last hE _ _ => exact .cons hE.toCEval .nil
    | .cons hE _ _ hRest => exact .cons hE.toCEval hRest.toCEvalList
  termination_by structural h
end

public theorem SEval.toCEval {prog : CProgram} {Δ : DefTable prog}
    {sEnv : List (SemEntry prog)} {t : Term} {T : SemTy prog} {sv : SemVal T}
    {c : CVal} (h : SEval prog Δ sEnv t T sv c) :
    CEval prog (semEnvCvals sEnv) t c := by
  obtain ⟨_, _, hRaw, _, _⟩ := h; exact hRaw.toCEval

public theorem SEvalRaw.shift_mono_var {prog : CProgram}
    {sEnv1 sEnvMid sEnv2 : List (SemEntry prog)} {ix : Nat}
    {e : SemEntry prog} (hGet : (sEnv1 ++ sEnv2)[ix]? = some e) :
    (sEnv1 ++ sEnvMid ++ sEnv2)[
      if ix < sEnv1.length then ix else ix + sEnvMid.length]? = some e := by
  by_cases hLt : ix < sEnv1.length
  · simp only [hLt, ↓reduceIte, List.append_assoc]
    rw [List.getElem?_append_left hLt] at hGet ⊢
    exact hGet
  · simp only [hLt, ↓reduceIte, List.append_assoc]
    have hGe : sEnv1.length ≤ ix := Nat.le_of_not_lt hLt
    rw [List.getElem?_append_right hGe] at hGet
    have hGe' : sEnv1.length ≤ ix + sEnvMid.length := by omega
    rw [List.getElem?_append_right hGe']
    have hGeMid : sEnvMid.length ≤ ix + sEnvMid.length - sEnv1.length := by
      omega
    rw [List.getElem?_append_right hGeMid]
    have hSub : ix + sEnvMid.length - sEnv1.length - sEnvMid.length =
        ix - sEnv1.length := by omega
    rw [hSub]; exact hGet

private def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

private def shiftRen (delta cutoff : Nat) : Nat → Nat :=
  fun ix => if ix < cutoff then ix else ix + delta

private theorem liftRen_shiftRen (delta cutoff : Nat) :
    liftRen (shiftRen delta cutoff) = shiftRen delta (cutoff + 1) := by
  funext x
  cases x with
  | zero => simp [liftRen, shiftRen]
  | succ n =>
    simp only [liftRen, shiftRen]
    split <;> split <;> omega

private theorem liftRen_comp (ρ2 ρ1 : Nat → Nat) :
    liftRen (ρ2 ∘ ρ1) = liftRen ρ2 ∘ liftRen ρ1 := by
  funext x
  cases x <;> rfl

mutual
  private def renameTerm (ρ : Nat → Nat) : Term → Term
    | .space l => .space l
    | .cap => .cap
    | .intTy ty => .intTy ty
    | .unitTy => .unitTy
    | .unitLit => .unitLit
    | .unitRec m s b =>
      .unitRec (renameTerm (liftRen ρ) m) (renameTerm ρ s) (renameTerm ρ b)
    | .boolTy => .boolTy
    | .boolLit b => .boolLit b
    | .boolRec m s t e =>
      .boolRec (renameTerm (liftRen ρ) m) (renameTerm ρ s)
        (renameTerm (liftRen ρ) t) (renameTerm (liftRen ρ) e)
    | .neverTy => .neverTy
    | .neverRec m s => .neverRec (renameTerm (liftRen ρ) m) (renameTerm ρ s)
    | .trapAbort r c => .trapAbort r (renameTerm ρ c)
    | .ann t ty => .ann (renameTerm ρ t) (renameTerm ρ ty)
    | .capRef id => .capRef id
    | .pi k m d c => .pi k m (renameTerm ρ d) (renameTerm (liftRen ρ) c)
    | .lam b => .lam (renameTerm (liftRen ρ) b)
    | .app f a => .app (renameTerm ρ f) (renameTerm ρ a)
    | .var ix => .var (ρ ix)
    | .defRef id => .defRef id
    | .letIn m ty v b =>
      .letIn m (renameTerm ρ ty) (renameTerm ρ v) (renameTerm (liftRen ρ) b)
    | .intLit v => .intLit v
    | .primBin op ty l r =>
      .primBin op ty (renameTerm ρ l) (renameTerm ρ r)
    | .tupleTy fs => .tupleTy (renameFields ρ fs)
    | .tupleLit es => .tupleLit (renameList ρ es)
    | .tupleProj ix ar t => .tupleProj ix ar (renameTerm ρ t)
    | .refineTy ty pred =>
      .refineTy (renameTerm ρ ty) (renameTerm (liftRen ρ) pred)
    | .baseOf ty => .baseOf (renameTerm ρ ty)
    | .refineMk v p => .refineMk (renameTerm ρ v) (renameTerm ρ p)
    | .unrefine t => .unrefine (renameTerm ρ t)
    | .proofOf t => .proofOf (renameTerm ρ t)
    | .liftTy d ty => .liftTy d (renameTerm ρ ty)
    | .lift v => .lift (renameTerm ρ v)
    | .lower v => .lower (renameTerm ρ v)
    | .prop => .prop
    | .propTrue => .propTrue
    | .propAnd l r => .propAnd (renameTerm ρ l) (renameTerm (liftRen ρ) r)
    | .predOf ty v => .predOf (renameTerm ρ ty) (renameTerm ρ v)
    | .propAndIntro l r => .propAndIntro (renameTerm ρ l) (renameTerm ρ r)
    | .propWeaken p tgt => .propWeaken (renameTerm ρ p) (renameTerm ρ tgt)
    | .liaProof ty p tgt c =>
      .liaProof ty (renameTerm ρ p) (renameTerm ρ tgt) c
    | .intEqSubst ty m l r p b =>
      .intEqSubst ty (renameTerm (liftRen ρ) m) (renameTerm ρ l)
        (renameTerm ρ r) (renameTerm ρ p) (renameTerm ρ b)
    | .isTrue c => .isTrue (renameTerm ρ c)
    | .trueIntro => .trueIntro
    | .falseElim p => .falseElim (renameTerm ρ p)
    | .divUnchecked op ty l r nz noOv =>
      .divUnchecked op ty (renameTerm ρ l) (renameTerm ρ r)
        (renameTerm ρ nz) (renameTerm ρ noOv)
    | .recCall defId args decProof =>
      .recCall defId (renameList ρ args) (renameTerm ρ decProof)

  private def renameFields (ρ : Nat → Nat) : List Term → List Term
    | [] => []
    | f :: fs => renameTerm ρ f :: renameFields (liftRen ρ) fs

  private def renameList (ρ : Nat → Nat) : List Term → List Term
    | [] => []
    | e :: es => renameTerm ρ e :: renameList ρ es
end

private theorem renameFields_length (ρ : Nat → Nat) :
    ∀ fs : List Term, (renameFields ρ fs).length = fs.length
  | [] => rfl
  | _ :: fs => by simp [renameFields, renameFields_length (liftRen ρ) fs]

private theorem renameList_length (ρ : Nat → Nat) :
    ∀ es : List Term, (renameList ρ es).length = es.length
  | [] => rfl
  | _ :: es => by simp [renameList, renameList_length ρ es]

mutual
  private theorem renameTerm_shiftRen (delta cutoff : Nat) :
      ∀ t : Term,
        renameTerm (shiftRen delta cutoff) t = shiftTerm delta cutoff t
    | .space _ | .cap | .intTy _ | .unitTy | .unitLit | .boolTy | .boolLit _
    | .neverTy | .capRef _ | .defRef _ | .intLit _ | .prop | .propTrue
    | .trueIntro => rfl
    | .var _ => by
      simp only [renameTerm, shiftTerm, shiftRen]
      split <;> rfl
    | .unitRec m s b => by
      simp [renameTerm, shiftTerm, liftRen_shiftRen, renameTerm_shiftRen]
    | .boolRec m s t e => by
      simp [renameTerm, shiftTerm, liftRen_shiftRen, renameTerm_shiftRen]
    | .neverRec m s => by
      simp [renameTerm, shiftTerm, liftRen_shiftRen, renameTerm_shiftRen]
    | .trapAbort _ c => by simp [renameTerm, shiftTerm, renameTerm_shiftRen]
    | .ann t ty => by simp [renameTerm, shiftTerm, renameTerm_shiftRen]
    | .pi _ _ d c => by
      simp [renameTerm, shiftTerm, liftRen_shiftRen, renameTerm_shiftRen]
    | .lam b => by
      simp [renameTerm, shiftTerm, liftRen_shiftRen, renameTerm_shiftRen]
    | .app f a => by simp [renameTerm, shiftTerm, renameTerm_shiftRen]
    | .letIn _ ty v b => by
      simp [renameTerm, shiftTerm, liftRen_shiftRen, renameTerm_shiftRen]
    | .primBin _ _ l r => by simp [renameTerm, shiftTerm, renameTerm_shiftRen]
    | .tupleTy fs => by
      simp [renameTerm, shiftTerm, renameFields_shiftRen]
    | .tupleLit es => by
      simp [renameTerm, shiftTerm, renameList_shiftRen]
    | .tupleProj _ _ t => by simp [renameTerm, shiftTerm, renameTerm_shiftRen]
    | .refineTy ty pred => by
      simp [renameTerm, shiftTerm, liftRen_shiftRen, renameTerm_shiftRen]
    | .baseOf ty => by simp [renameTerm, shiftTerm, renameTerm_shiftRen]
    | .refineMk v p => by simp [renameTerm, shiftTerm, renameTerm_shiftRen]
    | .unrefine t => by simp [renameTerm, shiftTerm, renameTerm_shiftRen]
    | .proofOf t => by simp [renameTerm, shiftTerm, renameTerm_shiftRen]
    | .liftTy _ ty => by simp [renameTerm, shiftTerm, renameTerm_shiftRen]
    | .lift v => by simp [renameTerm, shiftTerm, renameTerm_shiftRen]
    | .lower v => by simp [renameTerm, shiftTerm, renameTerm_shiftRen]
    | .propAnd l r => by
      simp [renameTerm, shiftTerm, liftRen_shiftRen, renameTerm_shiftRen]
    | .predOf ty v => by simp [renameTerm, shiftTerm, renameTerm_shiftRen]
    | .propAndIntro l r => by simp [renameTerm, shiftTerm, renameTerm_shiftRen]
    | .propWeaken p tgt => by simp [renameTerm, shiftTerm, renameTerm_shiftRen]
    | .liaProof _ p tgt _ => by
      simp [renameTerm, shiftTerm, renameTerm_shiftRen]
    | .intEqSubst _ m l r p b => by
      simp [renameTerm, shiftTerm, liftRen_shiftRen, renameTerm_shiftRen]
    | .isTrue c => by simp [renameTerm, shiftTerm, renameTerm_shiftRen]
    | .falseElim p => by simp [renameTerm, shiftTerm, renameTerm_shiftRen]
    | .divUnchecked _ _ l r nz noOv => by
      simp [renameTerm, shiftTerm, renameTerm_shiftRen]
    | .recCall _ args decProof => by
      simp [renameTerm, shiftTerm, renameList_shiftRen, renameTerm_shiftRen]

  private theorem renameFields_shiftRen (delta cutoff : Nat) :
      ∀ fs : List Term,
        renameFields (shiftRen delta cutoff) fs = shiftFields delta cutoff fs
    | [] => rfl
    | f :: fs => by
      simp [renameFields, shiftFields, renameTerm_shiftRen, liftRen_shiftRen,
        renameFields_shiftRen]

  private theorem renameList_shiftRen (delta cutoff : Nat) :
      ∀ es : List Term,
        renameList (shiftRen delta cutoff) es = shiftList delta cutoff es
    | [] => rfl
    | e :: es => by
      simp [renameList, shiftList, renameTerm_shiftRen, renameList_shiftRen]
end

mutual
  private theorem renameTerm_comp (ρ2 ρ1 : Nat → Nat) :
      ∀ t : Term,
        renameTerm ρ2 (renameTerm ρ1 t) = renameTerm (ρ2 ∘ ρ1) t
    | .space _ | .cap | .intTy _ | .unitTy | .unitLit | .boolTy | .boolLit _
    | .neverTy | .capRef _ | .defRef _ | .intLit _ | .prop | .propTrue
    | .trueIntro => rfl
    | .var _ => rfl
    | .unitRec _ _ _ | .boolRec _ _ _ _ | .neverRec _ _ | .trapAbort _ _
    | .ann _ _ | .pi _ _ _ _ | .lam _ | .app _ _ | .letIn _ _ _ _
    | .primBin _ _ _ _ | .tupleProj _ _ _ | .refineTy _ _ | .baseOf _
    | .refineMk _ _ | .unrefine _ | .proofOf _ | .liftTy _ _ | .lift _
    | .lower _ | .propAnd _ _ | .predOf _ _ | .propAndIntro _ _
    | .propWeaken _ _ | .liaProof _ _ _ _ | .intEqSubst _ _ _ _ _ _
    | .isTrue _ | .falseElim _
    | .divUnchecked _ _ _ _ _ _
    | .recCall _ _ _ => by
      simp [renameTerm, liftRen_comp, renameTerm_comp, renameList_comp]
    | .tupleTy _ => by simp [renameTerm, renameFields_comp]
    | .tupleLit _ => by simp [renameTerm, renameList_comp]

  private theorem renameFields_comp (ρ2 ρ1 : Nat → Nat) :
      ∀ fs : List Term,
        renameFields ρ2 (renameFields ρ1 fs) = renameFields (ρ2 ∘ ρ1) fs
    | [] => rfl
    | _ :: _ => by
      simp [renameFields, liftRen_comp, renameTerm_comp, renameFields_comp]

  private theorem renameList_comp (ρ2 ρ1 : Nat → Nat) :
      ∀ es : List Term,
        renameList ρ2 (renameList ρ1 es) = renameList (ρ2 ∘ ρ1) es
    | [] => rfl
    | _ :: _ => by simp [renameList, renameTerm_comp, renameList_comp]
end

private theorem liftRen_id : liftRen id = id := by
  funext x
  cases x <;> rfl

mutual
  private theorem renameTerm_id : ∀ t : Term, renameTerm id t = t
    | .space _ | .cap | .intTy _ | .unitTy | .unitLit | .boolTy | .boolLit _
    | .neverTy | .capRef _ | .defRef _ | .intLit _ | .prop | .propTrue
    | .trueIntro | .var _ => rfl
    | .unitRec _ _ _ | .boolRec _ _ _ _ | .neverRec _ _ | .trapAbort _ _
    | .ann _ _ | .pi _ _ _ _ | .lam _ | .app _ _ | .letIn _ _ _ _
    | .primBin _ _ _ _ | .tupleProj _ _ _ | .refineTy _ _ | .baseOf _
    | .refineMk _ _ | .unrefine _ | .proofOf _ | .liftTy _ _ | .lift _
    | .lower _ | .propAnd _ _ | .predOf _ _ | .propAndIntro _ _
    | .propWeaken _ _ | .liaProof _ _ _ _ | .intEqSubst _ _ _ _ _ _
    | .isTrue _ | .falseElim _
    | .divUnchecked _ _ _ _ _ _
    | .recCall _ _ _ => by
      simp [renameTerm, liftRen_id, renameTerm_id, renameList_id]
    | .tupleTy _ => by simp [renameTerm, renameFields_id]
    | .tupleLit _ => by simp [renameTerm, renameList_id]

  private theorem renameFields_id : ∀ fs : List Term, renameFields id fs = fs
    | [] => rfl
    | _ :: _ =>
      by simp [renameFields, liftRen_id, renameTerm_id, renameFields_id]

  private theorem renameList_id : ∀ es : List Term, renameList id es = es
    | [] => rfl
    | _ :: _ => by simp [renameList, renameTerm_id, renameList_id]
end

private def EnvRen {prog : CProgram} (ρ : Nat → Nat)
    (sEnv sEnv' : List (SemEntry prog)) : Prop :=
  ∀ ⦃ix e⦄, sEnv[ix]? = some e →
    ∃ e', sEnv'[ρ ix]? = some e' ∧ e'.ty = e.ty ∧ HEq e'.sv e.sv

private theorem EnvRen.liftEntry {prog : CProgram} {ρ : Nat → Nat}
    {sEnv sEnv' : List (SemEntry prog)} (h : EnvRen ρ sEnv sEnv')
    {e e' : SemEntry prog} (hTy : e'.ty = e.ty) (hSv : HEq e'.sv e.sv) :
    EnvRen (liftRen ρ) (e :: sEnv) (e' :: sEnv') := by
  intro ix x hx
  cases ix with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
    subst hx
    exact ⟨e', by simp [liftRen], hTy, hSv⟩
  | succ n =>
    simp only [List.getElem?_cons_succ] at hx
    obtain ⟨x', hx', hT, hS⟩ := h hx
    exact ⟨x', by simpa [liftRen] using hx', hT, hS⟩

private theorem EnvRen.lift {prog : CProgram} {ρ : Nat → Nat}
    {sEnv sEnv' : List (SemEntry prog)} (h : EnvRen ρ sEnv sEnv')
    (e : SemEntry prog) :
    EnvRen (liftRen ρ) (e :: sEnv) (e :: sEnv') :=
  h.liftEntry rfl HEq.rfl

private theorem EnvRen.comp {prog : CProgram} {ρ2 ρ1 : Nat → Nat}
    {s0 s1 s2 : List (SemEntry prog)}
    (h2 : EnvRen ρ2 s1 s2) (h1 : EnvRen ρ1 s0 s1) :
    EnvRen (ρ2 ∘ ρ1) s0 s2 := by
  intro ix e hx
  obtain ⟨e1, h1', hT1, hS1⟩ := h1 hx
  obtain ⟨e2, h2', hT2, hS2⟩ := h2 h1'
  exact ⟨e2, h2', hT2.trans hT1, hS2.trans hS1⟩

private theorem EnvRen.shift {prog : CProgram}
    (sEnv1 sEnvMid sEnv2 : List (SemEntry prog)) :
    EnvRen (shiftRen sEnvMid.length sEnv1.length)
      (sEnv1 ++ sEnv2) (sEnv1 ++ sEnvMid ++ sEnv2) :=
  fun _ _ hx => ⟨_, SEvalRaw.shift_mono_var hx, rfl, HEq.rfl⟩

private theorem EnvRen.of_semEnvVals_eq {prog : CProgram}
    {s1 s2 : List (SemEntry prog)} (h : semEnvVals s1 = semEnvVals s2) :
    EnvRen id s1.reverse s2.reverse := by
  intro ix e hGet
  have hRev : semEnvVals s1.reverse = semEnvVals s2.reverse := by
    simp only [semEnvVals, List.map_reverse] at h ⊢
    exact congrArg List.reverse h
  have hGet1 : (semEnvVals s1.reverse)[ix]? = some ⟨e.ty, e.sv⟩ := by
    simp only [semEnvVals, List.getElem?_map, hGet]
    rfl
  rw [hRev] at hGet1
  simp only [semEnvVals, List.getElem?_map, Option.map_eq_some_iff] at hGet1
  obtain ⟨e', hGet2, hEq⟩ := hGet1
  exact ⟨e', hGet2, congrArg Sigma.fst hEq, (Sigma.ext_iff.mp hEq).2⟩

private theorem SEvalList.length_eq {prog : CProgram} {Δ : DefTable prog}
    {sEnv : List (SemEntry prog)} {es : List Term}
    {sArgs : List (SemEntry prog)} (h : SEvalList prog Δ sEnv es sArgs) :
    sArgs.length = es.length := by
  match h with
  | .nil => rfl
  | .cons _ _ _ hRest => simp [hRest.length_eq]

private theorem mkTupleFull_heq {prog : CProgram} {n1 n2 : Nat} (hN : n1 = n2)
    {T : TupleSem} {vT1 : TupleTail0 prog (n1 + 2) T}
    {vT2 : TupleTail0 prog (n2 + 2) T}
    (hVT : HEq vT1 vT2) {P : T.Carrier → SemProp} :
    SortedCode.mkTupleFull n1 vT1 P =
      SortedCode.mkTupleFull n2 vT2 P := by
  subst hN; cases hVT; rfl

private theorem tupleTail0_cons_heq {prog : CProgram} {n1 n2 : Nat}
    (hN : n1 = n2) {A : SemType.{0}} (vA : BaseView0 prog A)
    {R : A.Carrier → TupleSem}
    {vR1 : ∀ a, TupleTail0 prog (n1 + 1) (R a)}
    {vR2 : ∀ a, TupleTail0 prog (n2 + 1) (R a)}
    (hR : ∀ a, HEq (vR1 a) (vR2 a)) :
    HEq (TupleTail0.cons vA vR1) (TupleTail0.cons vA vR2) := by
  subst hN
  have : vR1 = vR2 := funext (fun a => eq_of_heq (hR a))
  subst this
  exact HEq.rfl

private theorem sevalRaw_tupleLit_of_len {prog : CProgram} {Δ : DefTable prog}
    {sEnv : List (SemEntry prog)} {e1 e2 : Term} {eRest : List Term}
    {n : Nat} (hN : eRest.length = n)
    {A : Space0Ty prog} {T : TupleSem} {vT : TupleTail0 prog (n + 2) T}
    {x : T.Carrier} {cs : List CVal}
    {yBase : SemVal (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)}
    (hTyEq : SemTyEquiv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)
      (SemTy.ofSorted (SortedCode.mkTuple n vT)))
    (hValEq : SemValEquiv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)
      (SemTy.ofSorted (SortedCode.mkTuple n vT)) yBase ⟨⟨⟨x⟩⟩⟩)
    (hElems : SEvalTupleElems prog Δ sEnv vT (e1 :: e2 :: eRest) x cs)
    (hPred : ((SortedCode.s0 A).predOf yBase).holds) :
    SEvalRaw prog Δ sEnv (.tupleLit (e1 :: e2 :: eRest))
      (SemTy.ofSorted (.s0 A))
      (SortedCode.mkRefineMk (.s0 A) yBase hPred) (.tupleLit cs) := by
  subst hN
  exact .tupleLit hTyEq hValEq hElems hPred

private theorem SEvalRaw.toRel_of_tupleElems {prog : CProgram}
    {eRest : List Term} {A : Space0Ty prog} {T : TupleSem}
    {vT : TupleTail0 prog (eRest.length + 2) T}
    {x : T.Carrier} {cs : List CVal}
    {yBase : SemVal (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)}
    (hTyEq : SemTyEquiv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)
      (SemTy.ofSorted (SortedCode.mkTuple eRest.length vT)))
    (hValEq : SemValEquiv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)
      (SemTy.ofSorted (SortedCode.mkTuple eRest.length vT)) yBase
      ⟨⟨⟨x⟩⟩⟩)
    (hPred : ((SortedCode.s0 A).predOf yBase).holds)
    (hList : T.listRel cs x) (hLen : cs.length = eRest.length + 2) :
    (SemTy.ofSorted (.s0 A)).toSemType.valRel (.tupleLit cs)
      (SortedCode.mkRefineMk (.s0 A) yBase hPred) := by
  have hBaseRel :
      (SemTy.ofSorted (SortedCode.mkTuple eRest.length vT)).toSemType.valRel
        (.tupleLit cs) ⟨⟨⟨x⟩⟩⟩ :=
    ⟨cs, by omega, rfl, hList⟩
  have h1 := (SemValEquiv.valRelIff hTyEq hValEq (.tupleLit cs)).mpr hBaseRel
  rw [← SortedCode.unrefine_mkRefineMk (.s0 A) yBase hPred] at h1
  exact (SortedCode.unrefine_valRel (.tupleLit cs)
    (SortedCode.mkRefineMk (.s0 A) yBase hPred)).mp h1

private theorem SEvalRaw.toRel_of_tupleProj {prog : CProgram}
    {ix n : Nat} {T : TupleSem} {vT : TupleTail0 prog (n + 2) T}
    {pVal : SemVal (SemTy.ofSorted (SortedCode.mkTuple n vT))}
    {cs : List CVal} {cOut : CVal}
    (hIx : ix < n + 2)
    (hRel : (SemTy.ofSorted (SortedCode.mkTuple n vT)).toSemType.valRel
      (.tupleLit cs) pVal)
    (hGet : cs[ix]? = some cOut) :
    (SemTy.ofSorted (tupleTailProjTy vT ix hIx
      pVal.down.down.down)).toSemType.valRel cOut
      (tupleTailProjVal vT ix hIx pVal.down.down.down) := by
  obtain ⟨cs', _, hEq, hList⟩ := hRel
  cases hEq
  obtain ⟨cv, hCv, hRes⟩ := tupleTailProjVal_valRel vT hList ix hIx
  have hCEq := Option.some.inj (hGet.symm.trans hCv)
  subst hCEq; exact hRes

private theorem TupleTail0.listRel_length {prog : CProgram} :
    ∀ {n : Nat} {T : TupleSem} (_vT : TupleTail0 prog n T)
      {cs : List CVal} {x : T.Carrier}, T.listRel cs x → cs.length = n
  | _, _, .last _, _, _, ⟨_, rfl, _⟩ => rfl
  | _, _, .cons _ vR, _, ⟨a, _⟩, ⟨_, _, rfl, _, _, hR⟩ => by
    simp [TupleTail0.listRel_length (vR a) hR]

private theorem mkRefine_valRel {prog : CProgram} {A : Space0Ty prog}
    {P : SemVal (SemTy.ofSorted (SortedCode.s0 A)) → SemProp} {c : CVal}
    (hBase : ∃ bc, baseOfCVal c = some bc)
    (hPred : ∀ (x : A.baseOf.1.Carrier) (cv : CVal),
      A.baseOf.1.valRel cv x →
      ∃ cPred, PredOfCVal prog c cv cPred ∧
        (cPred = .propTrue →
          ∃ hHold : (A.predFn x).holds,
            (P (SortedCode.mkRefineMk (SortedCode.s0 A)
              ⟨⟨⟨x⟩⟩⟩ hHold)).holds)) :
    (SemTy.sortTy .s0).toSemType.valRel c
      ((SortedCode.s0 A).mkRefine P).pack := by
  rcases A with ⟨tA, vA⟩
  cases vA with
  | base b =>
    refine space0_valRel_intro hBase (fun x cv hx => ?_)
    obtain ⟨cPred, hP, hImpl⟩ := hPred x cv hx
    exact ⟨cPred, hP, fun hEq => (hImpl hEq).2⟩
  | refine b P0 =>
    refine space0_valRel_intro hBase (fun x cv hx => ?_)
    obtain ⟨cPred, hP, hImpl⟩ := hPred x cv hx
    refine ⟨cPred, hP, fun hEq => ?_⟩
    obtain ⟨h0, h1⟩ := hImpl hEq
    exact ⟨⟨⟨h0, .trueIntro, SemProp.trueRel _⟩⟩, h1⟩

mutual
  private theorem nextView_isProp_iff.{u} {prog : CProgram}
      {L : SemLayer.{u} prog} {Atom : Type (u + 1)}
      {elAtom : Atom → SemType.{u + 1}}
      (hLayer : ∀ c : L.Code, (L.el c).isProp ↔ (L.asProp c).isSome)
      (hAtom : ∀ a : Atom, ¬ (elAtom a).isProp)
      {A : SemType.{u + 1}} (v : NextView prog L Atom elAtom A) :
      A.isProp ↔ (nextViewPropOf v).isSome := by
    match v with
    | .atom a =>
      simp only [nextViewPropOf, Option.isSome_none, Bool.false_eq_true]
      exact ⟨fun h => False.elim (hAtom a h), False.elim⟩
    | .lift _ =>
      simp [nextViewPropOf, SemType.lift]
    | .pi _ vB =>
      constructor
      · intro hAll
        have hSub : ∀ a, (nextCodePropOf (vB a)).isSome := fun a =>
          (nextCode_isProp_iff hLayer hAtom (vB a)).mp (hAll a)
        unfold nextViewPropOf
        rw [dite_pos' hSub]
        rfl
      · intro hSome a
        unfold nextViewPropOf at hSome
        split at hSome
        · rename_i hAll
          exact (nextCode_isProp_iff hLayer hAtom (vB a)).mpr (hAll a)
        · cases hSome
  termination_by structural v

  private theorem nextCode_isProp_iff.{u} {prog : CProgram}
      {L : SemLayer.{u} prog} {Atom : Type (u + 1)}
      {elAtom : Atom → SemType.{u + 1}}
      (hLayer : ∀ c : L.Code, (L.el c).isProp ↔ (L.asProp c).isSome)
      (hAtom : ∀ a : Atom, ¬ (elAtom a).isProp)
      {A : SemType.{u + 1}} (c : NextCode prog L Atom elAtom A) :
      A.isProp ↔ (nextCodePropOf c).isSome := by
    match c with
    | .lower p =>
      simpa [nextCodePropOf, SemType.embed, Option.isSome_map] using hLayer p
    | .up v => exact nextView_isProp_iff hLayer hAtom v
  termination_by structural c
end

public theorem sortedCode_isProp {prog : CProgram} {s : TySort}
    (B : SortedCode prog s) :
    (SemTy.ofSorted B).toSemType.isProp → IsPropTy (SemTy.ofSorted B) := by
  intro h
  have hL0 : ∀ c : (layer0 prog).Code,
      ((layer0 prog).el c).isProp ↔ ((layer0 prog).asProp c).isSome := by
    intro c
    have hMap : ((layer0 prog).asProp c).isSome = c.propOf.isSome := by
      have hm := layer0AsProp_map_prop c
      exact (Option.isSome_map (f := PropView.prop)).symm.trans
        (congrArg Option.isSome hm)
    rw [hMap]
    cases c with
    | prop p => simp [layer0, Ty0OrP.toSemType, SemType.ofProp, Ty0OrP.propOf]
    | s0 _ v =>
      simpa [layer0, Ty0OrP.toSemType, Ty0OrP.propOf] using
        TyView0.isProp_iff_propOf v
  have hA1 : ∀ a : Atom1, ¬ (elAtom1 prog a).isProp := by
    rintro ⟨_ | _⟩ <;> simp [elAtom1, SemType.prop, SemType.space0]
  have hL1 : ∀ c : (layer1 prog).Code,
      ((layer1 prog).el c).isProp ↔ ((layer1 prog).asProp c).isSome := by
    intro ⟨_, c⟩
    cases c with
    | lower p =>
      simpa [layer1, nextLayer, nextAsProp, Option.isSome_map,
        SemType.embed] using hL0 p
    | up v =>
      have hm := nextAsProp_up_map_prop v
      have hIs : ((layer1 prog).asProp ⟨_, .up v⟩).isSome =
          (nextViewPropOf v).isSome :=
        (Option.isSome_map (f := PropView.prop)).symm.trans
          (congrArg Option.isSome hm)
      rw [hIs]
      exact nextView_isProp_iff hL0 hA1 v
  have hA2 : ∀ a : Atom2, ¬ (elAtom2 prog a).isProp := by
    intro _
    simp [elAtom2, SemType.space1, SemType.nextSpace]
  have hL2 : ∀ c : (layer2 prog).Code,
      ((layer2 prog).el c).isProp ↔ ((layer2 prog).asProp c).isSome := by
    intro ⟨_, c⟩
    cases c with
    | lower p =>
      simpa [layer2, nextLayer, nextAsProp, Option.isSome_map,
        SemType.embed] using hL1 p
    | up v =>
      have hm := nextAsProp_up_map_prop v
      have hIs : ((layer2 prog).asProp ⟨_, .up v⟩).isSome =
          (nextViewPropOf v).isSome :=
        (Option.isSome_map (f := PropView.prop)).symm.trans
          (congrArg Option.isSome hm)
      rw [hIs]
      exact nextView_isProp_iff hL1 hA2 v
  exact (IsPropTy.code_iff B.toCode).mpr ((hL2 B.toCode).mp h)

mutual
  private theorem SEvalTupleElems.toListRel_aux {prog : CProgram}
      {Δ : DefTable prog} {sEnv : List (SemEntry prog)} {n : Nat}
      {T : TupleSem} {vT : TupleTail0 prog n T} {es : List Term}
      {x : T.Carrier} {cs : List CVal}
      (h : SEvalTupleElems prog Δ sEnv vT es x cs) :
      T.listRel cs x ∧ cs.length = n := by
    match h with
    | .last hE hTe hVe =>
      have hR := (SemValEquiv.valRelIff hTe hVe _).mp
        (SEvalRaw.toRel_and_rename hE).1
      exact ⟨⟨_, rfl, hR⟩, rfl⟩
    | .cons hE hTe hVe hRest =>
      have hR := (SemValEquiv.valRelIff hTe hVe _).mp
        (SEvalRaw.toRel_and_rename hE).1
      obtain ⟨hTR, hLen⟩ := hRest.toListRel_aux
      exact ⟨⟨_, _, rfl, by simp [hLen], hR, hTR⟩, by simp [hLen]⟩
  termination_by structural h

  private theorem SEvalTupleTail.toPredOfTupleCVal_aux {prog : CProgram}
      {Δ : DefTable prog} :
      ∀ {sEnv : List (SemEntry prog)} {fs : List Term}
        {T : TupleSem} {vT : TupleTail0 prog fs.length T}
        {P : T.Carrier → SemProp},
        SEvalTupleTail prog Δ sEnv fs vT P →
        ∀ {prefixCs tailCs : List CVal} {x : T.Carrier},
          T.listRel tailCs x →
          ∃ cPred,
            PredOfTupleCVal prog (semEnvCvals sEnv) fs prefixCs.length
              (prefixCs.length + tailCs.length) (.tupleLit (prefixCs ++ tailCs))
              cPred ∧
            IsPropCVal cPred ∧ (cPred = .propTrue → (P x).holds)
    | _, _, _, _, _, .last hF hTf hVf, prefixCs, tailCs, x, hList => by
      obtain ⟨ca, rfl, ha⟩ := hList
      have hSp := (SemValEquiv.valRelIff hTf hVf _).mp
        (SEvalRaw.toRel_and_rename hF).1
      obtain ⟨cHead, hPHead, hImpl⟩ := space0_valRel_elim hSp ha
      have hGet : (prefixCs ++ [ca])[prefixCs.length]? = some ca := by simp
      refine ⟨mkPropAndCVal cHead .propTrue,
        .cons hF.toCEval (by simp) hGet hPHead
          (.nil (ca :: semEnvCvals _) (prefixCs.length + 1) _ _),
        mkPropAndCVal_isProp (predOfCVal_isProp hPHead) .propTrue,
        fun hEq => hImpl ((mkPropAndCVal_eq_propTrue_iff.mp hEq).1)⟩
    | _, _, _, _, _, .cons hF hTf hVf hRest, prefixCs, tailCs, ⟨a, r⟩,
        hList => by
      obtain ⟨ca, restCs, rfl, _, ha, hRestList⟩ := hList
      have hSp := (SemValEquiv.valRelIff hTf hVf _).mp
        (SEvalRaw.toRel_and_rename hF).1
      obtain ⟨cHead, hPHead, hImpl⟩ := space0_valRel_elim hSp ha
      obtain ⟨cTail, hPTail, hPropTail, hImplTail⟩ :=
        (hRest _ ca ha).toPredOfTupleCVal_aux (prefixCs := prefixCs ++ [ca])
          hRestList
      have hEqList :
          (prefixCs ++ [ca]) ++ restCs = prefixCs ++ (ca :: restCs) := by
        simp [List.append_assoc]
      have hEqLen1 : (prefixCs ++ [ca]).length = prefixCs.length + 1 := by simp
      have hEqLen2 : (prefixCs ++ [ca]).length + restCs.length =
          prefixCs.length + (ca :: restCs).length := by
        simp; omega
      rw [hEqList, hEqLen2, hEqLen1] at hPTail
      simp only [semEnvCvals] at hPTail
      have hGet : (prefixCs ++ (ca :: restCs))[prefixCs.length]? = some ca :=
        by simp
      refine ⟨mkPropAndCVal cHead cTail,
        .cons hF.toCEval (by simp) hGet hPHead hPTail,
        mkPropAndCVal_isProp (predOfCVal_isProp hPHead) hPropTail,
        fun hEq => ?_⟩
      obtain ⟨hH, hT⟩ := mkPropAndCVal_eq_propTrue_iff.mp hEq
      exact ⟨hImpl hH, hImplTail hT⟩
  termination_by structural _ _ _ _ _ hTail _ _ _ _ => hTail

  private theorem SEvalTupleTail.rename {prog : CProgram} {Δ : DefTable prog}
      {sEnv : List (SemEntry prog)} {fs : List Term} {T : TupleSem}
      {vT : TupleTail0 prog fs.length T} {P : T.Carrier → SemProp}
      (h : SEvalTupleTail prog Δ sEnv fs vT P) :
      ∀ (ρ : Nat → Nat) (sEnv' : List (SemEntry prog)),
        EnvRen ρ sEnv sEnv' →
        ∃ (vT' : TupleTail0 prog (renameFields ρ fs).length T),
          HEq vT' vT ∧
          SEvalTupleTail prog Δ sEnv' (renameFields ρ fs) vT' P ∧
          (∀ {prefixCs tailCs : List CVal} {x : T.Carrier},
            T.listRel tailCs x →
            ∃ cPred,
              PredOfTupleCVal prog (semEnvCvals sEnv') (renameFields ρ fs)
                prefixCs.length (prefixCs.length + tailCs.length)
                (.tupleLit (prefixCs ++ tailCs)) cPred ∧
              IsPropCVal cPred ∧ (cPred = .propTrue → (P x).holds)) := by
    intro ρ sEnv' hEnv
    match h with
    | .last hF hTf hVf =>
      obtain ⟨cF', ⟨Tf', svf', hRF', hTf', hVf'⟩, hRelF'⟩ :=
        (SEvalRaw.toRel_and_rename hF).2 ρ sEnv' hEnv
      have hSp := (SemValEquiv.valRelIff hTf hVf _).mp hRelF'
      refine ⟨.last _, HEq.rfl, .last hRF' (SemTyEquiv.trans hTf' hTf)
        (SemValEquiv.trans hTf' hTf hVf' hVf), ?_⟩
      intro prefixCs tailCs x hList
      obtain ⟨ca, rfl, ha⟩ := hList
      obtain ⟨cHead, hPHead, hImpl⟩ := space0_valRel_elim hSp ha
      have hGet : (prefixCs ++ [ca])[prefixCs.length]? = some ca := by simp
      refine ⟨mkPropAndCVal cHead .propTrue,
        .cons hRF'.toCEval (by simp) hGet hPHead
          (.nil (ca :: semEnvCvals sEnv') (prefixCs.length + 1) _ _),
        mkPropAndCVal_isProp (predOfCVal_isProp hPHead) .propTrue,
        fun hEq => hImpl ((mkPropAndCVal_eq_propTrue_iff.mp hEq).1)⟩
    | @SEvalTupleTail.cons _ _ _ f f2 rest _ _ _ A R vR PR hF hTf hVf hRest =>
      obtain ⟨cF', ⟨Tf', svf', hRF', hTf', hVf'⟩, hRelF'⟩ :=
        (SEvalRaw.toRel_and_rename hF).2 ρ sEnv' hEnv
      have hSp := (SemValEquiv.valRelIff hTf hVf _).mp hRelF'
      have hRest' : ∀ (a : A.baseOf.1.Carrier) (cA : CVal)
          (hRel : A.baseOf.1.valRel cA a),
          ∃ (vRa' : TupleTail0 prog
              (renameFields (liftRen ρ) (f2 :: rest)).length (R a)),
            HEq vRa' (vR a) ∧
            SEvalTupleTail prog Δ
              (⟨SemTy.ofSorted (.s0 A.baseOf), ⟨⟨⟨a⟩⟩⟩, cA,
              hRel⟩ ::
                sEnv')
              (renameFields (liftRen ρ) (f2 :: rest)) vRa' (PR a) ∧
            (∀ {prefixCs tailCs : List CVal} {x : (R a).Carrier},
              (R a).listRel tailCs x →
              ∃ cPred,
                PredOfTupleCVal prog
                  (cA :: semEnvCvals sEnv')
                  (renameFields (liftRen ρ) (f2 :: rest))
                  prefixCs.length (prefixCs.length + tailCs.length)
                  (.tupleLit (prefixCs ++ tailCs)) cPred ∧
                IsPropCVal cPred ∧
                (cPred = .propTrue → (PR a x).holds)) :=
        fun a cA hRel =>
          (hRest a cA hRel).rename (liftRen ρ) _ (hEnv.lift _)
      have hLen : (renameFields (liftRen (liftRen ρ)) rest).length =
          rest.length := renameFields_length _ rest
      let cChoice := fun a => (A.baseOf.1.realized a).choose
      let rChoice := fun a => (A.baseOf.1.realized a).choose_spec
      refine ⟨.cons A.2.baseView
          (fun a => (hRest' a (cChoice a) (rChoice a)).choose), ?_,
        .cons hRF' (SemTyEquiv.trans hTf' hTf)
          (SemValEquiv.trans hTf' hTf hVf' hVf) (fun a cA hRel => ?_), ?_⟩
      · exact tupleTail0_cons_heq hLen A.2.baseView
          (fun a => (hRest' a (cChoice a) (rChoice a)).choose_spec.1)
      · have hSame : (hRest' a (cChoice a) (rChoice a)).choose =
            (hRest' a cA hRel).choose :=
          eq_of_heq ((hRest' a (cChoice a) (rChoice a)).choose_spec.1.trans
            (hRest' a cA hRel).choose_spec.1.symm)
        rw [hSame]
        exact (hRest' a cA hRel).choose_spec.2.1
      · intro prefixCs tailCs ⟨a, r⟩ hList
        obtain ⟨ca, restCs, rfl, _, ha, hRestList⟩ := hList
        obtain ⟨cHead, hPHead, hImpl⟩ := space0_valRel_elim hSp ha
        obtain ⟨cTail, hPTail, hPropTail, hImplTail⟩ :=
          (hRest' a ca ha).choose_spec.2.2 (prefixCs := prefixCs ++ [ca])
            hRestList
        have hEqList :
            (prefixCs ++ [ca]) ++ restCs = prefixCs ++ (ca :: restCs) := by
          simp [List.append_assoc]
        have hEqLen1 : (prefixCs ++ [ca]).length = prefixCs.length + 1 := by
          simp
        have hEqLen2 : (prefixCs ++ [ca]).length + restCs.length =
            prefixCs.length + (ca :: restCs).length := by
          simp; omega
        rw [hEqList, hEqLen2, hEqLen1] at hPTail
        have hGet : (prefixCs ++ (ca :: restCs))[prefixCs.length]? = some ca :=
          by simp
        refine ⟨mkPropAndCVal cHead cTail,
          .cons hRF'.toCEval (by simp) hGet hPHead hPTail,
          mkPropAndCVal_isProp (predOfCVal_isProp hPHead) hPropTail,
          fun hEq => ?_⟩
        obtain ⟨hH, hT⟩ := mkPropAndCVal_eq_propTrue_iff.mp hEq
        exact ⟨hImpl hH, hImplTail hT⟩
  termination_by structural h

  private theorem SEvalTupleElems.rename {prog : CProgram} {Δ : DefTable prog}
      {sEnv : List (SemEntry prog)} {n : Nat} {T : TupleSem}
      {vT : TupleTail0 prog n T} {es : List Term} {x : T.Carrier}
      {cs : List CVal}
      (h : SEvalTupleElems prog Δ sEnv vT es x cs) :
      ∀ (ρ : Nat → Nat) (sEnv' : List (SemEntry prog)),
        EnvRen ρ sEnv sEnv' →
        ∃ cs',
          SEvalTupleElems prog Δ sEnv' vT (renameList ρ es) x cs' ∧
          T.listRel cs' x ∧ cs'.length = n := by
    intro ρ sEnv' hEnv
    match h with
    | .last hE hTe hVe =>
      obtain ⟨ca', ⟨Te', sve', hRE', hTe', hVe'⟩, hRel'⟩ :=
        (SEvalRaw.toRel_and_rename hE).2 ρ sEnv' hEnv
      have hTe'' := SemTyEquiv.trans hTe' hTe
      have hVe'' := SemValEquiv.trans hTe' hTe hVe' hVe
      have hR := (SemValEquiv.valRelIff hTe hVe _).mp hRel'
      exact ⟨[ca'], .last hRE' hTe'' hVe'', ⟨_, rfl, hR⟩, rfl⟩
    | .cons hE hTe hVe hRest =>
      obtain ⟨ca', ⟨Te', sve', hRE', hTe', hVe'⟩, hRel'⟩ :=
        (SEvalRaw.toRel_and_rename hE).2 ρ sEnv' hEnv
      have hTe'' := SemTyEquiv.trans hTe' hTe
      have hVe'' := SemValEquiv.trans hTe' hTe hVe' hVe
      have hR := (SemValEquiv.valRelIff hTe hVe _).mp hRel'
      obtain ⟨csR', hRest', hListR, hLenR⟩ := hRest.rename ρ sEnv' hEnv
      exact ⟨ca' :: csR', .cons hRE' hTe'' hVe'' hRest',
        ⟨_, _, rfl, by simp [hLenR], hR, hListR⟩, by simp [hLenR]⟩
  termination_by structural h

  private theorem SEvalRaw.toRel_and_rename {prog : CProgram}
      {Δ : DefTable prog} {sEnv : List (SemEntry prog)} {t : Term}
      {T : SemTy prog} {sv : SemVal T} {c : CVal}
      (h : SEvalRaw prog Δ sEnv t T sv c) :
      T.toSemType.valRel c sv ∧
        ∀ (ρ : Nat → Nat) (sEnv' : List (SemEntry prog)),
          EnvRen ρ sEnv sEnv' →
          ∃ c', SEval prog Δ sEnv' (renameTerm ρ t) T sv c' ∧
            T.toSemType.valRel c' sv := by
    constructor
    · match h with
      | .space0 _ | .space1 _ | .prop _ => trivial
      | .propTrue _ => exact ⟨.propTrue, fun _ => trivial⟩
      | .intTy _ _ | .unitTy _ | .boolTy _ | .neverTy _ =>
        refine space0_valRel_intro ⟨_, rfl⟩ (fun _ cv _ => ⟨.propTrue, ?_,
          fun _ => trivial⟩)
        first | exact .intTy _ cv | exact .unitTy cv | exact .boolTy cv |
          exact .neverTy cv
      | .unitLit _ | .boolLit _ _ | .intLit _ _ => rfl
      | .trueIntro _ => trivial
      | .isTrue _ _ _ => exact ⟨.isTrue _, fun h => by cases h⟩
      | .propAndTrueLeft _ _ _ _ _ _ hR _ hVr _ =>
        have hRelR := (SemValEquiv.valRelIff (by assumption) hVr _).mp
          (SEvalRaw.toRel_and_rename hR).1
        exact ⟨hRelR.1, fun hEq => ⟨_, hRelR.2 hEq⟩⟩
      | .propAndTrueRight _ _ _ _ hNe hProp _ _ _ =>
        exact ⟨hProp, fun hEq => False.elim (hNe hEq)⟩
      | .propAnd _ _ _ _ _ _ _ _ =>
        exact ⟨.propAnd _ _, fun h => by cases h⟩
      | .predOf hTy hTt hVt hV hTv hVv hP =>
        refine ⟨predOfCVal_isProp hP, fun hEq => ?_⟩
        have hRelTy := (SemValEquiv.valRelIff hTt hVt _).mp
          (SEvalRaw.toRel_and_rename hTy).1
        have hRelV := (SemValEquiv.valRelIff hTv hVv _).mp
          (SEvalRaw.toRel_and_rename hV).1
        obtain ⟨cPred, hPC, hImpl⟩ := space0_valRel_elim hRelTy hRelV
        exact hImpl ((PredOfCVal_det hP hPC).symm.trans hEq)
      | .propAndIntro _ _ _ _ _ _ => exact (SemProp.and _ _).trueRel
      | .propWeaken _ _ _ _ _ _ _ | .liaProof _ _ _ _ _ _ _ _ _
      | .intEqSubst .. =>
        exact SemProp.trueRel _
      | @SEvalRaw.var _ _ _ _ e _ => exact e.rel
      | @SEvalRaw.defRef _ _ _ _ _ e _ _ _ _ => exact e.rel
      | .recCall _ _ _ _ _ _ _ _ _ _ _ hRel => exact hRel
      | .recCallDef _ _ _ _ _ _ _ _ hRel => exact hRel
      | @SEvalRaw.pi _ _ _ sA sB _ _ _ A B _ _ _ _ _ _ _ _ _ _ _ _ =>
        cases sB with
        | prop => exact ⟨.pi _ _ _, fun h => by cases h⟩
        | s0 =>
          cases sA with
          | prop | s0 =>
            cases A
            refine space0_valRel_intro ⟨_, rfl⟩ (fun _ cv _ =>
              ⟨.propTrue, .pi _ _ _ cv, fun _ => ?_⟩)
            simp [Space0Ty.predFn, TyView0.predFn, SemProp.propTrue]
          | s1 | s2 => trivial
        | s1 | s2 => cases sA <;> trivial
      | @SEvalRaw.lam _ _ sEnv sA sB A B body f _ _ _ hBody hTb hVb =>
        refine (SortedCode.mkPi_valRel _ f).mpr
          (Or.inr ⟨⟨semEnvCvals sEnv, body⟩, rfl, fun a cA hRel => ?_⟩)
        rw [CClosure.env_mk, CClosure.body_mk]
        exact ⟨_, (hBody a cA hRel).toCEval, (SemValEquiv.valRelIff
          (hTb a cA hRel) (hVb a cA hRel) _).mp
          (SEvalRaw.toRel_and_rename (hBody a cA hRel)).1⟩
      | @SEvalRaw.app _ _ _ _ _ A B _ _ _ _ _ _ f a cl cA cRes hFn hBf hArg
          hTa hVa hBody =>
        have hRelFn := hBf.valRel (SEvalRaw.toRel_and_rename hFn).1
        have hRelA := (SemValEquiv.valRelIff hTa hVa _).mp
          (SEvalRaw.toRel_and_rename hArg).1
        obtain ⟨_, hClEq⟩ | ⟨cl', hClEq, hCl⟩ :=
          (SortedCode.mkPi_valRel _ f).mp hRelFn
        · cases hClEq
        · cases hClEq
          obtain ⟨cRes', hEv', hRel'⟩ := hCl a cA hRelA
          have hEq := CEval_det hBody hEv'
          subst hEq; exact hRel'
      | @SEvalRaw.appTrueIntro _ _ _ _ _ A B _ _ _ _ _ _ f a _ _ _ _
          _ _ hProp =>
        obtain ⟨p, hp⟩ := hProp a
        exact (SemValEquiv.valRelIff hp (hp.transport_spec _) .trueIntro).mpr
          p.trueRel
      | .letIn _ _ _ _ hBody => exact (SEvalRaw.toRel_and_rename hBody).1
      | .primBinInt _ _ _ _ _ | .primBinCmp _ _ _ _ _ => rfl
      | .divUnchecked _ _ _ _ _ _ _ _ _ _ _ _ => rfl
      | @SEvalRaw.tupleTy _ _ sEnv f1 f2 rest T vT P hTail =>
        refine space0_valRel_intro ⟨_, rfl⟩ (fun x cv hRel => ?_)
        obtain ⟨cs, _, rfl, hList⟩ := hRel
        obtain ⟨cPred, hPT, _, hImpl⟩ :=
          hTail.toPredOfTupleCVal_aux (prefixCs := []) hList
        have hLen : cs.length = rest.length + 2 :=
          TupleTail0.listRel_length vT hList
        simp only [List.nil_append] at hPT
        change ∃ cPred, PredOfCVal prog (.tupleTy false (semEnvCvals sEnv)
            (f1 :: f2 :: rest)) (.tupleLit cs) cPred ∧
          (cPred = .propTrue → (P x).holds)
        have hPT' : PredOfTupleCVal prog (semEnvCvals sEnv) (f1 :: f2 :: rest) 0
            (f1 :: f2 :: rest).length (.tupleLit cs) cPred := by
          simpa [hLen] using hPT
        exact ⟨cPred, .tupleFull hPT', hImpl⟩
      | @SEvalRaw.tupleLit _ _ _ _ _ _ A T vT x cs yBase hTyEq hValEq hElems
          hPred =>
        obtain ⟨hList, hLen⟩ := hElems.toListRel_aux
        exact SEvalRaw.toRel_of_tupleElems hTyEq hValEq hPred hList hLen
      | .tupleProj _ _ hIx hP hBp hGet =>
        exact SEvalRaw.toRel_of_tupleProj hIx
          (hBp.valRel (SEvalRaw.toRel_and_rename hP).1) hGet
      | @SEvalRaw.refineTy _ _ sEnv tyTerm predTerm A P Tt svt cTy Tp svp cP
          hTy hTt hVt hPred hTp hVp =>
        have hRelTy := (SemValEquiv.valRelIff hTt hVt _).mp
          (SEvalRaw.toRel_and_rename hTy).1
        refine mkRefine_valRel (c := cTy.refineTy _) hRelTy.1
          (fun x cv hx => ?_)
        obtain ⟨cPLeft, hPLeft, hImplLeft⟩ := space0_valRel_elim hRelTy hx
        by_cases hTrue : cPLeft = .propTrue
        · subst hTrue
          have hHoldA : (A.predFn x).holds := hImplLeft rfl
          let a : SemVal (SemTy.ofSorted (SortedCode.s0 A)) :=
            SortedCode.mkRefineMk (SortedCode.s0 A) ⟨⟨⟨x⟩⟩⟩ hHoldA
          have hRelA :
              (SemTy.ofSorted (SortedCode.s0 A)).toSemType.valRel cv a :=
            (SortedCode.unrefine_valRel cv a).mp
              ((SortedCode.unrefine_mkRefineMk (SortedCode.s0 A)
                ⟨⟨⟨x⟩⟩⟩ hHoldA).symm ▸ hx)
          let eA : SemEntry prog :=
            ⟨SemTy.ofSorted (SortedCode.s0 A), a, cv, hRelA⟩
          let eTrue : SemEntry prog :=
            ⟨SemTy.prop (SemProp.isTrue true), SemVal.mkIsTrue rfl,
              .trueIntro, trivial⟩
          let eBase : SemEntry prog :=
            ⟨SemTy.ofSorted (SortedCode.s0 A).mkBaseOf, ⟨⟨⟨x⟩⟩⟩,
              cv,
              hx⟩
          obtain ⟨cRight, hSh, hRelRight⟩ :=
            (SEvalRaw.toRel_and_rename (hPred a cv hRelA)).2
              (shiftRen 2 1) (eA :: eTrue :: eBase :: sEnv)
              (EnvRen.shift [eA] [eTrue, eBase] sEnv)
          have hRelRight' := (SemValEquiv.valRelIff (hTp a cv hRelA)
            (hVp a cv hRelA) _).mp hRelRight
          have hCEvRight : CEval prog
              (cv :: .trueIntro :: cv :: semEnvCvals sEnv)
              (shiftTerm 2 1 predTerm) cRight := by
            rw [← renameTerm_shiftRen]
            simpa [semEnvCvals, eA, eTrue, eBase] using hSh.toCEval
          have hLet : CEval prog (.trueIntro :: cv ::
              ({ env := semEnvCvals sEnv, body := predTerm } : CClosure).env)
              (.letIn .zero .propTrue (.refineMk (.var 1) (.var 0))
                (shiftTerm 2 1
                  ({ env := semEnvCvals sEnv, body := predTerm } :
                    CClosure).body))
              cRight := by
            simpa [CClosure.env_mk, CClosure.body_mk] using
              CEval.letIn (.refineMk (.var rfl)) hCEvRight
          exact ⟨cRight, .refineTrue hRelRight'.1 hPLeft hLet,
            fun hCR => ⟨hHoldA, hRelRight'.2 hCR⟩⟩
        · exact ⟨_, .refineAnd (pCl := ⟨semEnvCvals sEnv, predTerm⟩)
            hPLeft hTrue, fun h => by cases h⟩
      | .baseOf _ _ _ hBase =>
        exact space0_valRel_intro ⟨_, baseOfCVal_idem hBase⟩
          (fun _ cv _ => ⟨.propTrue, PredOfCVal.of_baseOfCVal cv hBase,
            fun _ => trivial⟩)
      | .refineMk hV hTv hVv hPred =>
        have hRelV := (SemValEquiv.valRelIff hTv hVv _).mp
          (SEvalRaw.toRel_and_rename hV).1
        rw [← SortedCode.unrefine_mkRefineMk (.s0 _) _ hPred] at hRelV
        exact (SortedCode.unrefine_valRel _ _).mp hRelV
      | .unrefine hT hTt hVt =>
        have hRelT := (SemValEquiv.valRelIff hTt hVt _).mp
          (SEvalRaw.toRel_and_rename hT).1
        exact (SortedCode.unrefine_valRel _ _).mpr hRelT
      | .proofOf _ _ _ => exact SemProp.trueRel _
      | @SEvalRaw.liftTy _ _ _ sA sO delta _ _ _ A hLift _ _ _ _ =>
        cases sO with
        | prop =>
          cases sA <;> rcases delta with _ | _ | _ | _ <;>
            simp [TySort.liftSort] at hLift
        | s0 =>
          cases sA with
          | s0 =>
            rcases delta with _ | _ | _ | _ <;> simp [TySort.liftSort] at hLift
            cases A
            refine space0_valRel_intro ⟨_, rfl⟩ (fun _ cv _ =>
              ⟨.propTrue, .liftTy 0 _ cv, fun _ => ?_⟩)
            simp [Space0Ty.predFn, TyView0.predFn, SemProp.propTrue]
          | prop | s1 | s2 =>
            rcases delta with _ | _ | _ | _ <;> simp [TySort.liftSort] at hLift
        | s1 | s2 => trivial
      | @SEvalRaw.lift _ _ _ sA sO delta _ _ _ A hLift a _ hV hTv hVv =>
        refine (SortedCode.mkLift_valRel _ _).mpr ?_
        rw [SortedCode.mkLift_down_up delta hLift a]
        exact ⟨_, rfl, (SemValEquiv.valRelIff hTv hVv _).mp
          (SEvalRaw.toRel_and_rename hV).1⟩
      | .lower hV hBv =>
        have hRelV := hBv.valRel (SEvalRaw.toRel_and_rename hV).1
        obtain ⟨inner, hEq, hRelIn⟩ :=
          (SortedCode.mkLift_valRel _ _).mp hRelV
        cases hEq; exact hRelIn
      | .unitRec _ _ _ _ _ hB hTb hVb =>
        exact (SemValEquiv.valRelIff hTb hVb _).mp
          (SEvalRaw.toRel_and_rename hB).1
      | .boolRecTrue _ _ _ _ _ hT hTt hVt =>
        exact (SemValEquiv.valRelIff hTt hVt _).mp
          (SEvalRaw.toRel_and_rename hT).1
      | .boolRecFalse _ _ _ _ _ hE hTe hVe =>
        exact (SemValEquiv.valRelIff hTe hVe _).mp
          (SEvalRaw.toRel_and_rename hE).1
      | .ann hIn => exact (SEvalRaw.toRel_and_rename hIn).1
    · intro ρ sEnv' hEnv
      match h with
      | .space0 _ => exact ⟨_, SEval.ofRaw (.space0 _), trivial⟩
      | .space1 _ => exact ⟨_, SEval.ofRaw (.space1 _), trivial⟩
      | .prop _ => exact ⟨_, SEval.ofRaw (.prop _), trivial⟩
      | .propTrue _ =>
        exact ⟨_, SEval.ofRaw (.propTrue _),
          ⟨.propTrue, fun _ => trivial⟩⟩
      | .intTy _ ty =>
        refine ⟨_, SEval.ofRaw (.intTy _ ty),
          space0_valRel_intro ⟨_, rfl⟩ (fun _ cv _ =>
            ⟨.propTrue, .intTy _ cv, fun _ => trivial⟩)⟩
      | .unitTy _ =>
        refine ⟨_, SEval.ofRaw (.unitTy _),
          space0_valRel_intro ⟨_, rfl⟩ (fun _ cv _ =>
            ⟨.propTrue, .unitTy cv, fun _ => trivial⟩)⟩
      | .boolTy _ =>
        refine ⟨_, SEval.ofRaw (.boolTy _),
          space0_valRel_intro ⟨_, rfl⟩ (fun _ cv _ =>
            ⟨.propTrue, .boolTy cv, fun _ => trivial⟩)⟩
      | .neverTy _ =>
        refine ⟨_, SEval.ofRaw (.neverTy _),
          space0_valRel_intro ⟨_, rfl⟩ (fun _ cv _ =>
            ⟨.propTrue, .neverTy cv, fun _ => trivial⟩)⟩
      | .unitLit _ => exact ⟨_, SEval.ofRaw (.unitLit _), rfl⟩
      | .boolLit _ b => exact ⟨_, SEval.ofRaw (.boolLit _ b), rfl⟩
      | .intLit _ v => exact ⟨_, SEval.ofRaw (.intLit _ v), rfl⟩
      | .trueIntro _ => exact ⟨_, SEval.ofRaw (.trueIntro _), trivial⟩
      | .isTrue hC hTc hVc =>
        obtain ⟨c', ⟨Tc', sc', hRC', hTc', hVc'⟩, hRelC'⟩ :=
          (SEvalRaw.toRel_and_rename hC).2 ρ sEnv' hEnv
        have hEqC : c' = .bool _ :=
          (SemValEquiv.valRelIff hTc hVc c').mp hRelC'
        subst hEqC
        exact ⟨_, SEval.ofRaw (.isTrue hRC' (SemTyEquiv.trans hTc' hTc)
          (SemValEquiv.trans hTc' hTc hVc' hVc)),
          ⟨.isTrue _, fun h => by cases h⟩⟩
      | .propAndTrueLeft (l := l) (r := r) (lp := lp) (q := q)
          hL hTl hVl hRAll hTcAll hVcAll hR hTr hVr hProp =>
        obtain ⟨cL', ⟨Tl', sl', hRL', hTl', hVl'⟩, hRelL'⟩ :=
          (SEvalRaw.toRel_and_rename hL).2 ρ sEnv' hEnv
        have hRelL := (SemValEquiv.valRelIff hTl hVl _).mp hRelL'
        have hTl'' := SemTyEquiv.trans hTl' hTl
        have hVl'' := SemValEquiv.trans hTl' hTl hVl' hVl
        have hRAll' : ∀ (a : (SemType.ofProp lp).Carrier) (cA : CVal)
            (hRel : (SemTy.prop lp).toSemType.valRel cA
              (SemVal.ofPropCarrier a)),
            ∃ Tc svc cRes,
              SEvalRaw prog Δ
                (⟨SemTy.prop lp, SemVal.ofPropCarrier a, cA, hRel⟩ :: sEnv')
                (renameTerm (liftRen ρ) r) Tc svc cRes ∧
              SemTyEquiv Tc (SemTy.sortTy .prop) ∧
              SemValEquiv Tc (SemTy.sortTy .prop) svc
                (SortedCode.prop (q a)).pack := fun a cA hRel => by
          obtain ⟨cR0', ⟨Tc', svc', hR', hTc', hVc'⟩, _⟩ :=
            (SEvalRaw.toRel_and_rename (hRAll a cA hRel)).2
              (liftRen ρ) _ (hEnv.lift _)
          exact ⟨Tc', svc', cR0', hR',
            SemTyEquiv.trans hTc' (hTcAll a cA hRel),
            SemValEquiv.trans hTc' (hTcAll a cA hRel) hVc' (hVcAll a cA hRel)⟩
        by_cases hCLTrue : cL' = .propTrue
        · subst hCLTrue
          obtain ⟨cR', ⟨Tr', sr', hRR', hTr', hVr'⟩, hRelR'⟩ :=
            (SEvalRaw.toRel_and_rename hR).2 (liftRen ρ) _ (hEnv.lift _)
          have hRelR := (SemValEquiv.valRelIff hTr hVr _).mp hRelR'
          have hTr'' := SemTyEquiv.trans hTr' hTr
          have hVr'' := SemValEquiv.trans hTr' hTr hVr' hVr
          refine ⟨cR', SEval.ofRaw (.propAndTrueLeft hRL' hTl'' hVl''
            (fun a cA hRel =>
              (hRAll' a cA hRel).choose_spec.choose_spec.choose_spec.1)
            (fun a cA hRel =>
              (hRAll' a cA hRel).choose_spec.choose_spec.choose_spec.2.1)
            (fun a cA hRel =>
              (hRAll' a cA hRel).choose_spec.choose_spec.choose_spec.2.2)
            hRR' hTr'' hVr'' hRelR.1), ?_⟩
          exact ⟨hRelR.1, fun hEq => ⟨_, hRelR.2 hEq⟩⟩
        · by_cases hCase : renameTerm (liftRen ρ) r = .var 1 ∧
              semEnvCvals sEnv' = [.propTrue]
          · obtain ⟨hRVar, hEnvProp⟩ := hCase
            cases hEnvEq : sEnv' with
            | nil => simp [hEnvEq, semEnvCvals] at hEnvProp
            | cons eQ rest =>
              cases rest with
              | nil =>
                have heQ : eQ.cval = .propTrue := by
                  simpa [hEnvEq, semEnvCvals] using hEnvProp
                rw [hEnvEq] at hRL' hRAll'
                have hR1 : ∀ (a : (SemType.ofProp lp).Carrier) (cA : CVal)
                    (hRel : (SemTy.prop lp).toSemType.valRel cA
                      (SemVal.ofPropCarrier a)),
                    ∃ Tc svc cRes,
                      SEvalRaw prog Δ
                        (⟨SemTy.prop lp, SemVal.ofPropCarrier a, cA,
                          hRel⟩ ::
                          [eQ])
                        (.var 1) Tc svc cRes ∧
                      SemTyEquiv Tc (SemTy.sortTy .prop) ∧
                      SemValEquiv Tc (SemTy.sortTy .prop) svc
                        (SortedCode.prop (q a)).pack := fun a cA hRel => by
                  have hEx := hRAll' a cA hRel
                  rw [hRVar] at hEx
                  exact hEx
                refine ⟨cL', ?_,
                  ⟨hRelL.1, fun h => False.elim (hCLTrue h)⟩⟩
                simpa [renameTerm, hRVar] using
                  SEval.ofRaw (.propAndTrueRight heQ hRL' hTl'' hVl''
                    hCLTrue hRelL.1
                    (fun a cA hRel =>
                      (hR1 a cA hRel).choose_spec.choose_spec.choose_spec.1)
                    (fun a cA hRel =>
                      (hR1 a cA hRel).choose_spec.choose_spec.choose_spec.2.1)
                    (fun a cA hRel =>
                      (hR1 a cA hRel).choose_spec.choose_spec.choose_spec.2.2))
              | cons _ _ => simp [hEnvEq, semEnvCvals] at hEnvProp
          · have hNot : renameTerm (liftRen ρ) r ≠ .var 1 ∨
                semEnvCvals sEnv' ≠ [.propTrue] := by
              by_cases hr1 : renameTerm (liftRen ρ) r = .var 1
              · exact Or.inr (fun hE => hCase ⟨hr1, hE⟩)
              · exact Or.inl hr1
            refine ⟨_, SEval.ofRaw (.propAnd hRL' hTl'' hVl'' hCLTrue hNot
              (fun a cA hRel =>
                (hRAll' a cA hRel).choose_spec.choose_spec.choose_spec.1)
              (fun a cA hRel =>
                (hRAll' a cA hRel).choose_spec.choose_spec.choose_spec.2.1)
              (fun a cA hRel =>
                (hRAll' a cA hRel).choose_spec.choose_spec.choose_spec.2.2)),
              ⟨.propAnd _ _, fun h => by cases h⟩⟩
      | @SEvalRaw.propAndTrueRight _ _ l lp q Tl sl cL eQ _ _ _ heQ
          hL hTl hVl hNe hProp hRAll hTcAll hVcAll =>
        obtain ⟨cL', ⟨Tl', sl', hRL', hTl', hVl'⟩, hRelL'⟩ :=
          (SEvalRaw.toRel_and_rename hL).2 ρ sEnv' hEnv
        have hRelL := (SemValEquiv.valRelIff hTl hVl _).mp hRelL'
        have hTl'' := SemTyEquiv.trans hTl' hTl
        have hVl'' := SemValEquiv.trans hTl' hTl hVl' hVl
        have hRAll' : ∀ (a : (SemType.ofProp lp).Carrier) (cA : CVal)
            (hRel : (SemTy.prop lp).toSemType.valRel cA
              (SemVal.ofPropCarrier a)),
            ∃ Tc svc cRes,
              SEvalRaw prog Δ
                (⟨SemTy.prop lp, SemVal.ofPropCarrier a, cA, hRel⟩ :: sEnv')
                (renameTerm (liftRen ρ) (.var 1)) Tc svc cRes ∧
              SemTyEquiv Tc (SemTy.sortTy .prop) ∧
              SemValEquiv Tc (SemTy.sortTy .prop) svc
                (SortedCode.prop (q a)).pack ∧
              (SemTy.sortTy .prop).toSemType.valRel cRes
                (SortedCode.prop (q a)).pack := fun a cA hRel => by
          obtain ⟨cR0', ⟨Tc', svc', hR', hTc', hVc'⟩, hRel0'⟩ :=
            (SEvalRaw.toRel_and_rename (hRAll a cA hRel)).2
              (liftRen ρ) _ (hEnv.lift _)
          exact ⟨Tc', svc', cR0', hR',
            SemTyEquiv.trans hTc' (hTcAll a cA hRel),
            SemValEquiv.trans hTc' (hTcAll a cA hRel) hVc' (hVcAll a cA hRel),
            (SemValEquiv.valRelIff (hTcAll a cA hRel)
              (hVcAll a cA hRel) _).mp hRel0'⟩
        by_cases hCLTrue : cL' = .propTrue
        · subst hCLTrue
          have hLpHolds : lp.holds := hRelL.2 rfl
          let a0 : (SemType.ofProp lp).Carrier :=
            PLift.up ⟨hLpHolds, .trueIntro, lp.trueRel⟩
          obtain ⟨Tr', sr', cR', hRR', hTr', hVr', hRelR'⟩ :=
            hRAll' a0 .trueIntro lp.trueRel
          refine ⟨cR', SEval.ofRaw (.propAndTrueLeft hRL' hTl'' hVl''
            (fun a cA hRel =>
              (hRAll' a cA hRel).choose_spec.choose_spec.choose_spec.1)
            (fun a cA hRel =>
              (hRAll' a cA hRel).choose_spec.choose_spec.choose_spec.2.1)
            (fun a cA hRel =>
              (hRAll' a cA hRel).choose_spec.choose_spec.choose_spec.2.2.1)
            hRR' hTr' hVr' hRelR'.1), ?_⟩
          exact ⟨hRelR'.1, fun hEq => ⟨_, hRelR'.2 hEq⟩⟩
        · by_cases hCase : renameTerm (liftRen ρ) (.var 1) = .var 1 ∧
              semEnvCvals sEnv' = [.propTrue]
          · obtain ⟨hRVar, hEnvProp⟩ := hCase
            cases hEnvEq : sEnv' with
            | nil => simp [hEnvEq, semEnvCvals] at hEnvProp
            | cons eQ' rest =>
              cases rest with
              | nil =>
                have heQ' : eQ'.cval = .propTrue := by
                  simpa [hEnvEq, semEnvCvals] using hEnvProp
                have hIdx : liftRen ρ 1 = 1 := Term.var.inj hRVar
                rw [hEnvEq] at hRL' hRAll'
                have hR1 : ∀ (a : (SemType.ofProp lp).Carrier) (cA : CVal)
                    (hRel : (SemTy.prop lp).toSemType.valRel cA
                      (SemVal.ofPropCarrier a)),
                    ∃ Tc svc cRes,
                      SEvalRaw prog Δ
                        (⟨SemTy.prop lp, SemVal.ofPropCarrier a, cA,
                          hRel⟩ ::
                          [eQ'])
                        (.var 1) Tc svc cRes ∧
                      SemTyEquiv Tc (SemTy.sortTy .prop) ∧
                      SemValEquiv Tc (SemTy.sortTy .prop) svc
                        (SortedCode.prop (q a)).pack ∧
                      (SemTy.sortTy .prop).toSemType.valRel cRes
                        (SortedCode.prop (q a)).pack := fun a cA hRel => by
                  have hEx := hRAll' a cA hRel
                  rw [hRVar] at hEx
                  exact hEx
                refine ⟨cL', ?_,
                  ⟨hRelL.1, fun h => False.elim (hCLTrue h)⟩⟩
                simpa [renameTerm, hIdx] using
                  SEval.ofRaw (.propAndTrueRight heQ' hRL' hTl'' hVl''
                    hCLTrue hRelL.1
                    (fun a cA hRel =>
                      (hR1 a cA hRel).choose_spec.choose_spec.choose_spec.1)
                    (fun a cA hRel =>
                      (hR1 a cA hRel).choose_spec.choose_spec.choose_spec.2.1)
                    (fun a cA hRel =>
                      let h := hR1 a cA hRel
                      h.choose_spec.choose_spec.choose_spec.2.2.1))
              | cons _ _ => simp [hEnvEq, semEnvCvals] at hEnvProp
          · have hNot : renameTerm (liftRen ρ) (.var 1) ≠ .var 1 ∨
                semEnvCvals sEnv' ≠ [.propTrue] := by
              by_cases hr1 : renameTerm (liftRen ρ) (.var 1) = .var 1
              · exact Or.inr (fun hE => hCase ⟨hr1, hE⟩)
              · exact Or.inl hr1
            refine ⟨_, SEval.ofRaw (.propAnd hRL' hTl'' hVl'' hCLTrue hNot
              (fun a cA hRel =>
                (hRAll' a cA hRel).choose_spec.choose_spec.choose_spec.1)
              (fun a cA hRel =>
                (hRAll' a cA hRel).choose_spec.choose_spec.choose_spec.2.1)
              (fun a cA hRel =>
                (hRAll' a cA hRel).choose_spec.choose_spec.choose_spec.2.2.1)),
              ⟨.propAnd _ _, fun h => by cases h⟩⟩
      | @SEvalRaw.propAnd _ _ _ l r lp q Tl sl cL _ _ _
          hL hTl hVl hNe hNot hRAll hTcAll hVcAll =>
        obtain ⟨cL', ⟨Tl', sl', hRL', hTl', hVl'⟩, hRelL'⟩ :=
          (SEvalRaw.toRel_and_rename hL).2 ρ sEnv' hEnv
        have hRelL := (SemValEquiv.valRelIff hTl hVl _).mp hRelL'
        have hTl'' := SemTyEquiv.trans hTl' hTl
        have hVl'' := SemValEquiv.trans hTl' hTl hVl' hVl
        have hRAll' : ∀ (a : (SemType.ofProp lp).Carrier) (cA : CVal)
            (hRel : (SemTy.prop lp).toSemType.valRel cA
              (SemVal.ofPropCarrier a)),
            ∃ Tc svc cRes,
              SEvalRaw prog Δ
                (⟨SemTy.prop lp, SemVal.ofPropCarrier a, cA, hRel⟩ :: sEnv')
                (renameTerm (liftRen ρ) r) Tc svc cRes ∧
              SemTyEquiv Tc (SemTy.sortTy .prop) ∧
              SemValEquiv Tc (SemTy.sortTy .prop) svc
                (SortedCode.prop (q a)).pack ∧
              (SemTy.sortTy .prop).toSemType.valRel cRes
                (SortedCode.prop (q a)).pack := fun a cA hRel => by
          obtain ⟨cR0', ⟨Tc', svc', hR', hTc', hVc'⟩, hRel0'⟩ :=
            (SEvalRaw.toRel_and_rename (hRAll a cA hRel)).2
              (liftRen ρ) _ (hEnv.lift _)
          exact ⟨Tc', svc', cR0', hR',
            SemTyEquiv.trans hTc' (hTcAll a cA hRel),
            SemValEquiv.trans hTc' (hTcAll a cA hRel) hVc' (hVcAll a cA hRel),
            (SemValEquiv.valRelIff (hTcAll a cA hRel)
              (hVcAll a cA hRel) _).mp hRel0'⟩
        by_cases hCLTrue : cL' = .propTrue
        · subst hCLTrue
          have hLpHolds : lp.holds := hRelL.2 rfl
          let a0 : (SemType.ofProp lp).Carrier :=
            PLift.up ⟨hLpHolds, .trueIntro, lp.trueRel⟩
          obtain ⟨Tr', sr', cR', hRR', hTr', hVr', hRelR'⟩ :=
            hRAll' a0 .trueIntro lp.trueRel
          refine ⟨cR', SEval.ofRaw (.propAndTrueLeft hRL' hTl'' hVl''
            (fun a cA hRel =>
              (hRAll' a cA hRel).choose_spec.choose_spec.choose_spec.1)
            (fun a cA hRel =>
              (hRAll' a cA hRel).choose_spec.choose_spec.choose_spec.2.1)
            (fun a cA hRel =>
              (hRAll' a cA hRel).choose_spec.choose_spec.choose_spec.2.2.1)
            hRR' hTr' hVr' hRelR'.1), ?_⟩
          exact ⟨hRelR'.1, fun hEq => ⟨_, hRelR'.2 hEq⟩⟩
        · by_cases hCase : renameTerm (liftRen ρ) r = .var 1 ∧
              semEnvCvals sEnv' = [.propTrue]
          · obtain ⟨hRVar, hEnvProp⟩ := hCase
            cases hEnvEq : sEnv' with
            | nil => simp [hEnvEq, semEnvCvals] at hEnvProp
            | cons eQ rest =>
              cases rest with
              | nil =>
                have heQ : eQ.cval = .propTrue := by
                  simpa [hEnvEq, semEnvCvals] using hEnvProp
                rw [hEnvEq] at hRL' hRAll'
                have hR1 : ∀ (a : (SemType.ofProp lp).Carrier) (cA : CVal)
                    (hRel : (SemTy.prop lp).toSemType.valRel cA
                      (SemVal.ofPropCarrier a)),
                    ∃ Tc svc cRes,
                      SEvalRaw prog Δ
                        (⟨SemTy.prop lp, SemVal.ofPropCarrier a, cA,
                          hRel⟩ ::
                          [eQ])
                        (.var 1) Tc svc cRes ∧
                      SemTyEquiv Tc (SemTy.sortTy .prop) ∧
                      SemValEquiv Tc (SemTy.sortTy .prop) svc
                        (SortedCode.prop (q a)).pack ∧
                      (SemTy.sortTy .prop).toSemType.valRel cRes
                        (SortedCode.prop (q a)).pack := fun a cA hRel => by
                  have hEx := hRAll' a cA hRel
                  rw [hRVar] at hEx
                  exact hEx
                refine ⟨cL', ?_,
                  ⟨hRelL.1, fun h => False.elim (hCLTrue h)⟩⟩
                simpa [renameTerm, hRVar] using
                  SEval.ofRaw (.propAndTrueRight heQ hRL' hTl'' hVl''
                    hCLTrue hRelL.1
                    (fun a cA hRel =>
                      (hR1 a cA hRel).choose_spec.choose_spec.choose_spec.1)
                    (fun a cA hRel =>
                      (hR1 a cA hRel).choose_spec.choose_spec.choose_spec.2.1)
                    (fun a cA hRel =>
                      let h := hR1 a cA hRel
                      h.choose_spec.choose_spec.choose_spec.2.2.1))
              | cons _ _ => simp [hEnvEq, semEnvCvals] at hEnvProp
          · have hNot' : renameTerm (liftRen ρ) r ≠ .var 1 ∨
                semEnvCvals sEnv' ≠ [.propTrue] := by
              by_cases hr1 : renameTerm (liftRen ρ) r = .var 1
              · exact Or.inr (fun hE => hCase ⟨hr1, hE⟩)
              · exact Or.inl hr1
            refine ⟨_, SEval.ofRaw (.propAnd hRL' hTl'' hVl'' hCLTrue hNot'
              (fun a cA hRel =>
                (hRAll' a cA hRel).choose_spec.choose_spec.choose_spec.1)
              (fun a cA hRel =>
                (hRAll' a cA hRel).choose_spec.choose_spec.choose_spec.2.1)
              (fun a cA hRel =>
                (hRAll' a cA hRel).choose_spec.choose_spec.choose_spec.2.2.1)),
              ⟨.propAnd _ _, fun h => by cases h⟩⟩
      | .predOf hTy hTt hVt hV hTv hVv _ =>
        obtain ⟨cTy', ⟨Tt', st', hRTy', hTt', hVt'⟩, hRelTy'⟩ :=
          (SEvalRaw.toRel_and_rename hTy).2 ρ sEnv' hEnv
        obtain ⟨cV', ⟨Tv', sv', hRV', hTv', hVv'⟩, hRelV'⟩ :=
          (SEvalRaw.toRel_and_rename hV).2 ρ sEnv' hEnv
        have hRelTy := (SemValEquiv.valRelIff hTt hVt _).mp hRelTy'
        have hRelV := (SemValEquiv.valRelIff hTv hVv _).mp hRelV'
        obtain ⟨cOut', hPC', hImpl'⟩ := space0_valRel_elim hRelTy hRelV
        refine ⟨cOut', SEval.ofRaw (.predOf hRTy' (SemTyEquiv.trans hTt' hTt)
          (SemValEquiv.trans hTt' hTt hVt' hVt) hRV'
          (SemTyEquiv.trans hTv' hTv) (SemValEquiv.trans hTv' hTv hVv' hVv)
          hPC'), ⟨predOfCVal_isProp hPC', hImpl'⟩⟩
      | .propAndIntro hL hTl hVl hR hTr hVr =>
        obtain ⟨cL', ⟨Tl', sl', hRL', hTl', hVl'⟩, _⟩ :=
          (SEvalRaw.toRel_and_rename hL).2 ρ sEnv' hEnv
        obtain ⟨cR', ⟨Tr', sr', hRR', hTr', hVr'⟩, _⟩ :=
          (SEvalRaw.toRel_and_rename hR).2 ρ sEnv' hEnv
        exact ⟨.trueIntro, SEval.ofRaw (.propAndIntro hRL'
          (SemTyEquiv.trans hTl' hTl) (SemValEquiv.trans hTl' hTl hVl' hVl)
          hRR' (SemTyEquiv.trans hTr' hTr)
          (SemValEquiv.trans hTr' hTr hVr' hVr)),
          (SemProp.and _ _).trueRel⟩
      | .propWeaken hP hTp hVp hT hTt hVt hImp =>
        obtain ⟨cP', ⟨Tp', sp'', hRP', hTp', hVp'⟩, _⟩ :=
          (SEvalRaw.toRel_and_rename hP).2 ρ sEnv' hEnv
        obtain ⟨cT', ⟨Tt', st', hRT', hTt', hVt'⟩, _⟩ :=
          (SEvalRaw.toRel_and_rename hT).2 ρ sEnv' hEnv
        exact ⟨.trueIntro, SEval.ofRaw (.propWeaken hRP'
          (SemTyEquiv.trans hTp' hTp) (SemValEquiv.trans hTp' hTp hVp' hVp)
          hRT' (SemTyEquiv.trans hTt' hTt)
          (SemValEquiv.trans hTt' hTt hVt' hVt) hImp), SemProp.trueRel _⟩
      | .liaProof ty cert hP hTp hVp hT hTt hVt hImp =>
        obtain ⟨cP', ⟨Tp', sp'', hRP', hTp', hVp'⟩, _⟩ :=
          (SEvalRaw.toRel_and_rename hP).2 ρ sEnv' hEnv
        obtain ⟨cT', ⟨Tt', st', hRT', hTt', hVt'⟩, _⟩ :=
          (SEvalRaw.toRel_and_rename hT).2 ρ sEnv' hEnv
        exact ⟨.trueIntro, SEval.ofRaw (.liaProof ty cert hRP'
          (SemTyEquiv.trans hTp' hTp) (SemValEquiv.trans hTp' hTp hVp' hVp)
          hRT' (SemTyEquiv.trans hTt' hTt)
          (SemValEquiv.trans hTt' hTt hVt' hVt) hImp), SemProp.trueRel _⟩
      | @SEvalRaw.intEqSubst _ _ _ ty motive lhs rhs eqProof body M lv rv
          Tl Tr Teq Tb sl sr seq sb eqSv bSv cEq cB Tm svm cM
          hM hTm hVm hL hBl hR hBr hEq hTeq hVeq hB hTb hVb =>
        have hM' : ∀ a cA (hRel : (SemTy.int ty).toSemType.valRel cA a),
            ∃ Tm' svm' cM',
              SEvalRaw prog Δ (⟨SemTy.int ty, a, cA, hRel⟩ :: sEnv')
                (renameTerm (liftRen ρ) motive) Tm' svm' cM' ∧
              SemTyEquiv Tm' (SemTy.sortTy .prop) ∧
              SemValEquiv Tm' (SemTy.sortTy .prop) svm'
                (SortedCode.prop (M a)).pack := fun a cA hRel => by
          obtain ⟨cM', ⟨Tm', svm', hRM', hTm', hVm'⟩, _⟩ :=
            (SEvalRaw.toRel_and_rename (hM a cA hRel)).2
              (liftRen ρ) _ (hEnv.lift _)
          exact ⟨Tm', svm', cM', hRM',
            SemTyEquiv.trans hTm' (hTm a cA hRel),
            SemValEquiv.trans hTm' (hTm a cA hRel) hVm' (hVm a cA hRel)⟩
        obtain ⟨cL', ⟨Tl', sl', hRL', hTl', hVl'⟩, hRelL'⟩ :=
          (SEvalRaw.toRel_and_rename hL).2 ρ sEnv' hEnv
        obtain ⟨cR', ⟨Tr', sr', hRR', hTr', hVr'⟩, hRelR'⟩ :=
          (SEvalRaw.toRel_and_rename hR).2 ρ sEnv' hEnv
        obtain ⟨cEq', ⟨Teq', seq', hREq', hTeq', hVeq'⟩, _⟩ :=
          (SEvalRaw.toRel_and_rename hEq).2 ρ sEnv' hEnv
        obtain ⟨cB', ⟨Tb', sb', hRB', hTb', hVb'⟩, _⟩ :=
          (SEvalRaw.toRel_and_rename hB).2 ρ sEnv' hEnv
        have hBl' := hBl.transLeft hTl' hVl'
        have hBr' := hBr.transLeft hTr' hVr'
        have hEqL : cL' = .intLit ⟨ty, lv⟩ := hBl.valRel hRelL'
        have hEqR : cR' = .intLit ⟨ty, rv⟩ := hBr.valRel hRelR'
        subst hEqL; subst hEqR
        exact ⟨.trueIntro, SEval.ofRaw (.intEqSubst ty
            (fun a cA hRel =>
              (hM' a cA hRel).choose_spec.choose_spec.choose_spec.1)
            (fun a cA hRel =>
              (hM' a cA hRel).choose_spec.choose_spec.choose_spec.2.1)
            (fun a cA hRel =>
              (hM' a cA hRel).choose_spec.choose_spec.choose_spec.2.2)
            hRL' hBl' hRR' hBr' hREq'
            (SemTyEquiv.trans hTeq' hTeq)
            (SemValEquiv.trans hTeq' hTeq hVeq' hVeq)
            hRB' (SemTyEquiv.trans hTb' hTb)
            (SemValEquiv.trans hTb' hTb hVb' hVb)),
          SemProp.trueRel _⟩
      | @SEvalRaw.var _ _ _ _ e hGet =>
        obtain ⟨⟨ty', sv', cval', rel'⟩, hGet', hTyEq, hSv⟩ := hEnv hGet
        dsimp only at hTyEq hSv
        subst hTyEq; cases hSv
        exact ⟨cval', SEval.ofRaw (.var hGet'), rel'⟩
      | .defRef hDef hPure hDelta hBody =>
        rename_i e
        exact ⟨e.cval, SEval.ofRaw (.defRef hDef hPure hDelta hBody), e.rel⟩
      | @SEvalRaw.pi _ _ _ sA sB m dom cod A B _ Td svd Tc svc cCod
          hDom hTd hVd hCod hTc hVc =>
        obtain ⟨cDom', ⟨Td', sd', hRDom', hTd', hVd'⟩, _⟩ :=
          (SEvalRaw.toRel_and_rename hDom).2 ρ sEnv' hEnv
        have hCod' : ∀ (a : SemVal (SemTy.ofSorted A)) (cA : CVal)
            (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
            ∃ Tc' svc' cCod',
              SEvalRaw prog Δ (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv')
                (renameTerm (liftRen ρ) cod) Tc' svc' cCod' ∧
              SemTyEquiv Tc' (SemTy.sortTy sB) ∧
              SemValEquiv Tc' (SemTy.sortTy sB) svc' (B a).pack :=
          fun a cA hRel => by
            obtain ⟨cCod', ⟨Tc', svc', hRCod', hTc', hVc'⟩, _⟩ :=
              (SEvalRaw.toRel_and_rename (hCod a cA hRel)).2
                (liftRen ρ) _ (hEnv.lift _)
            exact ⟨Tc', svc', cCod', hRCod',
              SemTyEquiv.trans hTc' (hTc a cA hRel),
              SemValEquiv.trans hTc' (hTc a cA hRel) hVc' (hVc a cA hRel)⟩
        refine ⟨_, SEval.ofRaw (.pi (m := m) hRDom'
          (SemTyEquiv.trans hTd' hTd)
          (SemValEquiv.trans hTd' hTd hVd' hVd)
          (fun a cA hRel =>
            (hCod' a cA hRel).choose_spec.choose_spec.choose_spec.1)
          (fun a cA hRel =>
            (hCod' a cA hRel).choose_spec.choose_spec.choose_spec.2.1)
          (fun a cA hRel =>
            (hCod' a cA hRel).choose_spec.choose_spec.choose_spec.2.2)),
          ?_⟩
        cases sB with
        | prop => exact ⟨.pi _ _ _, fun h => by cases h⟩
        | s0 =>
          cases sA with
          | prop | s0 =>
            cases A
            refine space0_valRel_intro ⟨_, rfl⟩ (fun _ cv _ =>
              ⟨.propTrue, .pi _ _ _ cv, fun _ => ?_⟩)
            simp [Space0Ty.predFn, TyView0.predFn, SemProp.propTrue]
          | s1 | s2 => trivial
        | s1 | s2 => cases sA <;> trivial
      | @SEvalRaw.lam _ _ _ sA sB A B body f Tb svb cRes hBody hTb hVb =>
        have hBody' : ∀ (a : SemVal (SemTy.ofSorted A)) (cA : CVal)
            (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
            ∃ Tb' svb' cRes',
              SEvalRaw prog Δ (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv')
                (renameTerm (liftRen ρ) body) Tb' svb' cRes' ∧
              SemTyEquiv Tb' (SemTy.ofSorted (B a)) ∧
              SemValEquiv Tb' (SemTy.ofSorted (B a)) svb'
                (SortedCode.mkPi_app f a) ∧
              (SemTy.ofSorted (B a)).toSemType.valRel cRes'
                (SortedCode.mkPi_app f a) := fun a cA hRel => by
          obtain ⟨cRes', ⟨Tb', svb', hRB', hTb', hVb'⟩, hRelB'⟩ :=
            (SEvalRaw.toRel_and_rename (hBody a cA hRel)).2
              (liftRen ρ) _ (hEnv.lift _)
          exact ⟨Tb', svb', cRes', hRB',
            SemTyEquiv.trans hTb' (hTb a cA hRel),
            SemValEquiv.trans hTb' (hTb a cA hRel) hVb' (hVb a cA hRel),
            (SemValEquiv.valRelIff (hTb a cA hRel)
              (hVb a cA hRel) _).mp hRelB'⟩
        let sLam := SEvalRaw.lam (prog := prog) (Δ := Δ) (sEnv := sEnv')
          (A := A) (B := B) (body := renameTerm (liftRen ρ) body) (f := f)
          (fun a cA hRel =>
            (hBody' a cA hRel).choose_spec.choose_spec.choose_spec.1)
          (fun a cA hRel =>
            (hBody' a cA hRel).choose_spec.choose_spec.choose_spec.2.1)
          (fun a cA hRel =>
            (hBody' a cA hRel).choose_spec.choose_spec.choose_spec.2.2.1)
        refine ⟨_, SEval.ofRaw sLam, (SortedCode.mkPi_valRel _ f).mpr
          (Or.inr ⟨⟨semEnvCvals sEnv', renameTerm (liftRen ρ) body⟩, rfl,
            fun a cA hRel => ?_⟩)⟩
        rw [CClosure.env_mk, CClosure.body_mk]
        have hB' := (hBody' a cA hRel).choose_spec.choose_spec.choose_spec.1
        have hRelB :=
          (hBody' a cA hRel).choose_spec.choose_spec.choose_spec.2.2.2
        exact ⟨_, hB'.toCEval, hRelB⟩
      | @SEvalRaw.app _ _ _ sA sB A B fn arg Tf Ta f0 a0 f a cl cA cRes
          hFn hBf hArg hTa hVa _ =>
        obtain ⟨cFn', ⟨Tf', f0', hRFn', hTf', hVf'⟩, hRelFn'⟩ :=
          (SEvalRaw.toRel_and_rename hFn).2 ρ sEnv' hEnv
        obtain ⟨cA', ⟨Ta', a0', hRArg', hTa', hVa'⟩, hRelArg'⟩ :=
          (SEvalRaw.toRel_and_rename hArg).2 ρ sEnv' hEnv
        have hBf' := hBf.transLeft hTf' hVf'
        have hRelPi := hBf.valRel hRelFn'
        have hTa'' := SemTyEquiv.trans hTa' hTa
        have hVa'' := SemValEquiv.trans hTa' hTa hVa' hVa
        have hRelA := (SemValEquiv.valRelIff hTa hVa _).mp hRelArg'
        obtain ⟨hAllProp, rfl⟩ | ⟨cl', rfl, hCl⟩ :=
          (SortedCode.mkPi_valRel _ f).mp hRelPi
        · have hPropB : ∀ x, IsPropTy (SemTy.ofSorted (B x)) := fun x =>
            sortedCode_isProp (B x) (hAllProp x)
          obtain ⟨p, hp⟩ := hPropB a
          exact ⟨.trueIntro, SEval.ofRaw (.appTrueIntro hRFn' hBf' hRArg'
              hTa'' hVa'' hPropB),
            (SemValEquiv.valRelIff hp (hp.transport_spec _) .trueIntro).mpr
              p.trueRel⟩
        · obtain ⟨cRes', hEv', hRelRes'⟩ := hCl a cA' hRelA
          exact ⟨cRes', SEval.ofRaw (.app hRFn' hBf' hRArg' hTa'' hVa'' hEv'),
            hRelRes'⟩
      | @SEvalRaw.appTrueIntro _ _ _ sA sB A B fn arg Tf Ta f0 a0 f a cA
          hFn hBf hArg hTa hVa hProp =>
        obtain ⟨cFn', ⟨Tf', f0', hRFn', hTf', hVf'⟩, hRelFn'⟩ :=
          (SEvalRaw.toRel_and_rename hFn).2 ρ sEnv' hEnv
        obtain ⟨cA', ⟨Ta', a0', hRArg', hTa', hVa'⟩, hRelArg'⟩ :=
          (SEvalRaw.toRel_and_rename hArg).2 ρ sEnv' hEnv
        have hBf' := hBf.transLeft hTf' hVf'
        have hRelPi := hBf.valRel hRelFn'
        have hTa'' := SemTyEquiv.trans hTa' hTa
        have hVa'' := SemValEquiv.trans hTa' hTa hVa' hVa
        have hRelA := (SemValEquiv.valRelIff hTa hVa _).mp hRelArg'
        obtain ⟨_, rfl⟩ | ⟨cl', rfl, hCl⟩ :=
          (SortedCode.mkPi_valRel _ f).mp hRelPi
        · obtain ⟨p, hp⟩ := hProp a
          exact ⟨.trueIntro, SEval.ofRaw (.appTrueIntro hRFn' hBf' hRArg'
              hTa'' hVa'' hProp),
            (SemValEquiv.valRelIff hp (hp.transport_spec _) .trueIntro).mpr
              p.trueRel⟩
        · obtain ⟨cRes', hEv', hRelRes'⟩ := hCl a cA' hRelA
          exact ⟨cRes', SEval.ofRaw (.app hRFn' hBf' hRArg' hTa'' hVa'' hEv'),
            hRelRes'⟩
      | .letIn (Tv := Tv) hVal hTv hVv _ hBody =>
        obtain ⟨cV', ⟨Tv0', sv0', hRV', hTv0', hVv0'⟩, hRelV'⟩ :=
          (SEvalRaw.toRel_and_rename hVal).2 ρ sEnv' hEnv
        have hTvEq := SemTyEquiv.trans hTv0' hTv
        have hSvEq := SemValEquiv.trans hTv0' hTv hVv0' hVv
        have hRel' := (SemValEquiv.valRelIff hTv hVv _).mp hRelV'
        obtain ⟨cB', ⟨Tb', sb', hRB', hTb', hVb'⟩, hRelB'⟩ :=
          (SEvalRaw.toRel_and_rename hBody).2 (liftRen ρ)
            (⟨Tv, _, cV', hRel'⟩ :: sEnv')
            (hEnv.liftEntry rfl HEq.rfl)
        exact ⟨cB', ⟨Tb', sb',
          .letIn hRV' hTvEq hSvEq hRel' hRB', hTb', hVb'⟩,
          hRelB'⟩
      | @SEvalRaw.primBinInt _ _ _ op ty l r lv rv res Tl Tr sl sr hOp
          hL hBl hR hBr =>
        obtain ⟨cL', ⟨Tl', sl', hRL', hTl', hVl'⟩, hRelL'⟩ :=
          (SEvalRaw.toRel_and_rename hL).2 ρ sEnv' hEnv
        obtain ⟨cR', ⟨Tr', sr', hRR', hTr', hVr'⟩, hRelR'⟩ :=
          (SEvalRaw.toRel_and_rename hR).2 ρ sEnv' hEnv
        have hBl' := hBl.transLeft hTl' hVl'
        have hBr' := hBr.transLeft hTr' hVr'
        have hEqL : cL' = .intLit ⟨ty, lv⟩ := hBl.valRel hRelL'
        have hEqR : cR' = .intLit ⟨ty, rv⟩ := hBr.valRel hRelR'
        subst hEqL; subst hEqR
        exact ⟨_, SEval.ofRaw (.primBinInt hOp hRL' hBl' hRR' hBr'), rfl⟩
      | @SEvalRaw.primBinCmp _ _ _ op ty l r lv rv b Tl Tr sl sr hOp
          hL hBl hR hBr =>
        obtain ⟨cL', ⟨Tl', sl', hRL', hTl', hVl'⟩, hRelL'⟩ :=
          (SEvalRaw.toRel_and_rename hL).2 ρ sEnv' hEnv
        obtain ⟨cR', ⟨Tr', sr', hRR', hTr', hVr'⟩, hRelR'⟩ :=
          (SEvalRaw.toRel_and_rename hR).2 ρ sEnv' hEnv
        have hBl' := hBl.transLeft hTl' hVl'
        have hBr' := hBr.transLeft hTr' hVr'
        have hEqL : cL' = .intLit ⟨ty, lv⟩ := hBl.valRel hRelL'
        have hEqR : cR' = .intLit ⟨ty, rv⟩ := hBr.valRel hRelR'
        subst hEqL; subst hEqR
        exact ⟨_, SEval.ofRaw (.primBinCmp hOp hRL' hBl' hRR' hBr'), rfl⟩
      | @SEvalRaw.divUnchecked _ _ _ op ty l r nz noOv lv rv Tl Tr Tnz Tnov
          sl sr snz snov nzSv novSv cNz cNov hL hBl hR hBr hNz hTnz hVnz
          hNov hTnov hVnov hZ hOv =>
        obtain ⟨cL', ⟨Tl', sl', hRL', hTl', hVl'⟩, hRelL'⟩ :=
          (SEvalRaw.toRel_and_rename hL).2 ρ sEnv' hEnv
        obtain ⟨cR', ⟨Tr', sr', hRR', hTr', hVr'⟩, hRelR'⟩ :=
          (SEvalRaw.toRel_and_rename hR).2 ρ sEnv' hEnv
        obtain ⟨cNz', ⟨Tnz', snz', hRNz', hTnz', hVnz'⟩, _⟩ :=
          (SEvalRaw.toRel_and_rename hNz).2 ρ sEnv' hEnv
        obtain ⟨cNov', ⟨Tnov', snov', hRNov', hTnov', hVnov'⟩, _⟩ :=
          (SEvalRaw.toRel_and_rename hNov).2 ρ sEnv' hEnv
        have hBl' := hBl.transLeft hTl' hVl'
        have hBr' := hBr.transLeft hTr' hVr'
        have hEqL : cL' = .intLit ⟨ty, lv⟩ := hBl.valRel hRelL'
        have hEqR : cR' = .intLit ⟨ty, rv⟩ := hBr.valRel hRelR'
        subst hEqL; subst hEqR
        exact ⟨_, SEval.ofRaw (.divUnchecked hRL' hBl' hRR' hBr' hRNz'
          (SemTyEquiv.trans hTnz' hTnz)
          (SemValEquiv.trans hTnz' hTnz hVnz' hVnz)
          hRNov' (SemTyEquiv.trans hTnov' hTnov)
          (SemValEquiv.trans hTnov' hTnov hVnov' hVnov) hZ hOv), rfl⟩
      | @SEvalRaw.tupleTy _ _ _ f1 f2 rest T vT P hTail =>
        obtain ⟨vT', hVTEq, hTail', hPred⟩ := hTail.rename ρ sEnv' hEnv
        have hLen : (renameFields (liftRen (liftRen ρ)) rest).length =
            rest.length := renameFields_length _ rest
        have hPack : (SortedCode.mkTupleFull
            (renameFields (liftRen (liftRen ρ)) rest).length vT' P).pack =
            (SortedCode.mkTupleFull rest.length vT P).pack :=
          congrArg SortedCode.pack (mkTupleFull_heq hLen hVTEq)
        refine ⟨_, SEval.cast (SEval.ofRaw (.tupleTy hTail'))
          (SemTyEquiv.refl _) (hPack ▸ SemValEquiv.refl _ _), ?_⟩
        rw [← hPack]
        refine space0_valRel_intro ⟨_, rfl⟩ (fun x cv hRel => ?_)
        obtain ⟨cs, _, rfl, hList⟩ := hRel
        obtain ⟨cPred, hPT, _, hImpl⟩ := hPred (prefixCs := []) hList
        have hLenCs : cs.length =
            (renameFields (liftRen (liftRen ρ)) rest).length + 2 :=
          TupleTail0.listRel_length vT' hList
        simp only [List.nil_append] at hPT
        change ∃ cPred, PredOfCVal prog (.tupleTy false (semEnvCvals sEnv')
            (renameFields ρ (f1 :: f2 :: rest))) (.tupleLit cs) cPred ∧
          (cPred = .propTrue → (P x).holds)
        have hPT' : PredOfTupleCVal prog (semEnvCvals sEnv')
            (renameFields ρ (f1 :: f2 :: rest)) 0
            (renameFields ρ (f1 :: f2 :: rest)).length (.tupleLit cs)
            cPred := by
          simpa [renameFields, hLenCs] using hPT
        exact ⟨cPred, .tupleFull hPT', hImpl⟩
      | @SEvalRaw.tupleLit _ _ _ e1 e2 eRest A T vT x cs yBase hTyEq hValEq
          hElems hPred =>
        obtain ⟨cs', hElems', hList', hLen'⟩ := hElems.rename ρ sEnv' hEnv
        have hN : (renameList ρ eRest).length = eRest.length :=
          renameList_length ρ eRest
        have hRaw' := sevalRaw_tupleLit_of_len hN hTyEq hValEq hElems' hPred
        have hRel' := SEvalRaw.toRel_of_tupleElems hTyEq hValEq hPred hList'
          (by simpa [hN] using hLen')
        exact ⟨.tupleLit cs', SEval.ofRaw hRaw', hRel'⟩
      | @SEvalRaw.tupleProj _ _ _ ix arity n _ _ _ T vT pVal cs cOut
          _ hAr hIx hP hBp hGet =>
        obtain ⟨cP', ⟨Tp', p0', hRP', hTp', hVp'⟩, hRelP'⟩ :=
          (SEvalRaw.toRel_and_rename hP).2 ρ sEnv' hEnv
        have hBp' := hBp.transLeft hTp' hVp'
        have hRelP := hBp.valRel hRelP'
        obtain ⟨cs', _, rfl, hList'⟩ := hRelP
        obtain ⟨cOut', hGet', hRes'⟩ :=
          tupleTailProjVal_valRel vT hList' ix hIx
        have hLen'' : cs'.length = arity :=
          (TupleTail0.listRel_length vT hList').trans hAr.symm
        exact ⟨cOut', SEval.ofRaw (.tupleProj hLen'' hAr hIx hRP' hBp' hGet'),
          hRes'⟩
      | @SEvalRaw.refineTy _ _ _ tyTerm predTerm A P Tt svt cTy Tp svp cP
          hTy hTt hVt hPred hTp hVp =>
        obtain ⟨cTy', ⟨Tt', st', hRTy', hTt', hVt'⟩, hRelTy'⟩ :=
          (SEvalRaw.toRel_and_rename hTy).2 ρ sEnv' hEnv
        have hTt'' := SemTyEquiv.trans hTt' hTt
        have hVt'' := SemValEquiv.trans hTt' hTt hVt' hVt
        have hRelTy := (SemValEquiv.valRelIff hTt hVt _).mp hRelTy'
        have hPred' : ∀ (a : SemVal (SemTy.ofSorted (.s0 A))) (cA : CVal)
            (hRel : (SemTy.ofSorted (.s0 A)).toSemType.valRel cA a),
            ∃ Tp' svp' cP',
              SEvalRaw prog Δ
                (⟨SemTy.ofSorted (.s0 A), a, cA, hRel⟩ :: sEnv')
                (renameTerm (liftRen ρ) predTerm) Tp' svp' cP' ∧
              SemTyEquiv Tp' (SemTy.sortTy .prop) ∧
              SemValEquiv Tp' (SemTy.sortTy .prop) svp'
                (SortedCode.prop (P a)).pack := fun a cA hRel => by
          obtain ⟨cP', ⟨Tp', svp', hRP', hTp', hVp'⟩, _⟩ :=
            (SEvalRaw.toRel_and_rename (hPred a cA hRel)).2
              (liftRen ρ) _ (hEnv.lift _)
          exact ⟨Tp', svp', cP', hRP',
            SemTyEquiv.trans hTp' (hTp a cA hRel),
            SemValEquiv.trans hTp' (hTp a cA hRel) hVp' (hVp a cA hRel)⟩
        let res := SEval.ofRaw (.refineTy hRTy' hTt'' hVt''
          (fun a cA hRel =>
            (hPred' a cA hRel).choose_spec.choose_spec.choose_spec.1)
          (fun a cA hRel =>
            (hPred' a cA hRel).choose_spec.choose_spec.choose_spec.2.1)
          (fun a cA hRel =>
            (hPred' a cA hRel).choose_spec.choose_spec.choose_spec.2.2))
        refine ⟨_, res, ?_⟩
        refine mkRefine_valRel (c := cTy'.refineTy _) hRelTy.1
          (fun x cv hx => ?_)
        obtain ⟨cPLeft, hPLeft, hImplLeft⟩ := space0_valRel_elim hRelTy hx
        by_cases hTrue : cPLeft = .propTrue
        · subst hTrue
          have hHoldA : (A.predFn x).holds := hImplLeft rfl
          let a : SemVal (SemTy.ofSorted (SortedCode.s0 A)) :=
            SortedCode.mkRefineMk (SortedCode.s0 A) ⟨⟨⟨x⟩⟩⟩ hHoldA
          have hRelA :
              (SemTy.ofSorted (SortedCode.s0 A)).toSemType.valRel cv a :=
            (SortedCode.unrefine_valRel cv a).mp
              ((SortedCode.unrefine_mkRefineMk (SortedCode.s0 A)
                ⟨⟨⟨x⟩⟩⟩ hHoldA).symm ▸ hx)
          let eA : SemEntry prog :=
            ⟨SemTy.ofSorted (SortedCode.s0 A), a, cv, hRelA⟩
          let eTrue : SemEntry prog :=
            ⟨SemTy.prop (SemProp.isTrue true), SemVal.mkIsTrue rfl,
              .trueIntro, trivial⟩
          let eBase : SemEntry prog :=
            ⟨SemTy.ofSorted (SortedCode.s0 A).mkBaseOf, ⟨⟨⟨x⟩⟩⟩,
              cv,
              hx⟩
          have hEnvComp :
              EnvRen (shiftRen 2 1 ∘ liftRen ρ)
                (eA :: sEnv) (eA :: eTrue :: eBase :: sEnv') :=
            EnvRen.comp (EnvRen.shift [eA] [eTrue, eBase] sEnv')
              (hEnv.lift eA)
          obtain ⟨cRight, hSh, hRelRight⟩ :=
            (SEvalRaw.toRel_and_rename (hPred a cv hRelA)).2
              (shiftRen 2 1 ∘ liftRen ρ) (eA :: eTrue :: eBase :: sEnv')
              hEnvComp
          have hRelRight' := (SemValEquiv.valRelIff (hTp a cv hRelA)
            (hVp a cv hRelA) _).mp hRelRight
          have hCEvRight :
              CEval prog (cv :: .trueIntro :: cv :: semEnvCvals sEnv')
                (shiftTerm 2 1 (renameTerm (liftRen ρ) predTerm))
                cRight := by
            rw [← renameTerm_shiftRen, renameTerm_comp]
            simpa [semEnvCvals, eA, eTrue, eBase] using hSh.toCEval
          have hLet : CEval prog (.trueIntro :: cv ::
              ({
                env := semEnvCvals sEnv',
                body := renameTerm (liftRen ρ) predTerm
              } : CClosure).env)
              (.letIn .zero .propTrue (.refineMk (.var 1) (.var 0))
                (shiftTerm 2 1
                  ({
                    env := semEnvCvals sEnv',
                    body := renameTerm (liftRen ρ) predTerm
                  } : CClosure).body))
              cRight := by
            simpa [CClosure.env_mk, CClosure.body_mk] using
              CEval.letIn (.refineMk (.var rfl)) hCEvRight
          exact ⟨cRight, .refineTrue hRelRight'.1 hPLeft hLet,
            fun hCR => ⟨hHoldA, hRelRight'.2 hCR⟩⟩
        · exact ⟨_, .refineAnd (pCl := ⟨semEnvCvals sEnv',
              renameTerm (liftRen ρ) predTerm⟩) hPLeft hTrue,
            fun h => by cases h⟩
      | .baseOf hTy hTt hVt hBase =>
        obtain ⟨cTy', ⟨Tt', st', hRTy', hTt', hVt'⟩, hRelTy'⟩ :=
          (SEvalRaw.toRel_and_rename hTy).2 ρ sEnv' hEnv
        have hRelTy := (SemValEquiv.valRelIff hTt hVt _).mp hRelTy'
        obtain ⟨bc', hBase'⟩ := hRelTy.1
        refine ⟨bc', SEval.ofRaw (.baseOf hRTy' (SemTyEquiv.trans hTt' hTt)
          (SemValEquiv.trans hTt' hTt hVt' hVt) hBase'), ?_⟩
        exact space0_valRel_intro ⟨_, baseOfCVal_idem hBase'⟩
          (fun _ cv _ => ⟨.propTrue, PredOfCVal.of_baseOfCVal cv hBase',
            fun _ => trivial⟩)
      | .refineMk hV hTv hVv hPred =>
        obtain ⟨cV', ⟨Tv', v0', hRV', hTv', hVv'⟩, hRelV'⟩ :=
          (SEvalRaw.toRel_and_rename hV).2 ρ sEnv' hEnv
        have hTv'' := SemTyEquiv.trans hTv' hTv
        have hVv'' := SemValEquiv.trans hTv' hTv hVv' hVv
        have hRelV := (SemValEquiv.valRelIff hTv hVv _).mp hRelV'
        rw [← SortedCode.unrefine_mkRefineMk (.s0 _) _ hPred] at hRelV
        exact ⟨cV', SEval.ofRaw (.refineMk hRV' hTv'' hVv'' hPred),
          (SortedCode.unrefine_valRel _ _).mp hRelV⟩
      | .unrefine hT hTt hVt =>
        obtain ⟨c', ⟨Tt', t0', hRT', hTt', hVt'⟩, hRelT'⟩ :=
          (SEvalRaw.toRel_and_rename hT).2 ρ sEnv' hEnv
        have hTt'' := SemTyEquiv.trans hTt' hTt
        have hVt'' := SemValEquiv.trans hTt' hTt hVt' hVt
        have hRelT := (SemValEquiv.valRelIff hTt hVt _).mp hRelT'
        exact ⟨c', SEval.ofRaw (.unrefine hRT' hTt'' hVt''),
          (SortedCode.unrefine_valRel _ _).mpr hRelT⟩
      | .proofOf hT hTt hVt =>
        obtain ⟨c', ⟨Tt', t0', hRT', hTt', hVt'⟩, _⟩ :=
          (SEvalRaw.toRel_and_rename hT).2 ρ sEnv' hEnv
        exact ⟨.trueIntro, SEval.ofRaw (.proofOf hRT'
          (SemTyEquiv.trans hTt' hTt)
          (SemValEquiv.trans hTt' hTt hVt' hVt)), SemProp.trueRel _⟩
      | @SEvalRaw.liftTy _ _ _ sA sO delta _ _ _ A hLift _ hTy hTt hVt =>
        obtain ⟨cTy', ⟨Tt', st', hRTy', hTt', hVt'⟩, _⟩ :=
          (SEvalRaw.toRel_and_rename hTy).2 ρ sEnv' hEnv
        refine ⟨_, SEval.ofRaw (.liftTy hRTy' (SemTyEquiv.trans hTt' hTt)
          (SemValEquiv.trans hTt' hTt hVt' hVt)), ?_⟩
        cases sO with
        | prop =>
          cases sA <;> rcases delta with _ | _ | _ | _ <;>
            simp [TySort.liftSort] at hLift
        | s0 =>
          cases sA with
          | s0 =>
            rcases delta with _ | _ | _ | _ <;> simp [TySort.liftSort] at hLift
            cases A
            refine space0_valRel_intro ⟨_, rfl⟩ (fun _ cv _ =>
              ⟨.propTrue, .liftTy 0 _ cv, fun _ => ?_⟩)
            simp [Space0Ty.predFn, TyView0.predFn, SemProp.propTrue]
          | prop | s1 | s2 =>
            rcases delta with _ | _ | _ | _ <;> simp [TySort.liftSort] at hLift
        | s1 | s2 => trivial
      | @SEvalRaw.lift _ _ _ sA sO delta _ _ _ A hLift a _ hV hTv hVv =>
        obtain ⟨cA', ⟨Tv', v0', hRV', hTv', hVv'⟩, hRelV'⟩ :=
          (SEvalRaw.toRel_and_rename hV).2 ρ sEnv' hEnv
        have hTv'' := SemTyEquiv.trans hTv' hTv
        have hVv'' := SemValEquiv.trans hTv' hTv hVv' hVv
        refine ⟨_, SEval.ofRaw (.lift hRV' hTv'' hVv''),
          (SortedCode.mkLift_valRel _ _).mpr ?_⟩
        rw [SortedCode.mkLift_down_up delta hLift a]
        exact ⟨_, rfl, (SemValEquiv.valRelIff hTv hVv _).mp hRelV'⟩
      | .lower hV hBv =>
        obtain ⟨cV', ⟨Tv', v0', hRV', hTv', hVv'⟩, hRelV'⟩ :=
          (SEvalRaw.toRel_and_rename hV).2 ρ sEnv' hEnv
        have hBv' := hBv.transLeft hTv' hVv'
        have hRelLift := hBv.valRel hRelV'
        obtain ⟨cIn', hEq, hRelIn'⟩ :=
          (SortedCode.mkLift_valRel _ _).mp hRelLift
        cases hEq
        exact ⟨cIn', SEval.ofRaw (.lower hRV' hBv'), hRelIn'⟩
      | .unitRec hM hTm hVm hS hBs hB hTb hVb =>
        obtain ⟨cS', ⟨Ts', s0', hRS', hTs', hVs'⟩, hRelS'⟩ :=
          (SEvalRaw.toRel_and_rename hS).2 ρ sEnv' hEnv
        have hBs' := hBs.transLeft hTs' hVs'
        have hEqU : cS' = .unit := hBs.valRel hRelS'
        subst hEqU
        obtain ⟨cB', ⟨Tb', b0', hRB', hTb', hVb'⟩, hRelB'⟩ :=
          (SEvalRaw.toRel_and_rename hB).2 ρ sEnv' hEnv
        have hM' : ∀ u cU (hRel : SemTy.unit.toSemType.valRel cU u),
            ∃ Tm' svm' cM',
              SEvalRaw prog Δ (⟨SemTy.unit, u, cU, hRel⟩ :: sEnv')
                (renameTerm (liftRen ρ) _) Tm' svm' cM' ∧
              SemTyEquiv Tm' (SemTy.sortTy _) ∧
              SemValEquiv Tm' (SemTy.sortTy _) svm' _ := fun u cU hRel => by
          obtain ⟨cM', ⟨Tm', svm', hRM', hTm', hVm'⟩, _⟩ :=
            (SEvalRaw.toRel_and_rename (hM u cU hRel)).2
              (liftRen ρ) _ (hEnv.lift _)
          exact ⟨Tm', svm', cM', hRM',
            SemTyEquiv.trans hTm' (hTm u cU hRel),
            SemValEquiv.trans hTm' (hTm u cU hRel) hVm' (hVm u cU hRel)⟩
        have hTb'' := SemTyEquiv.trans hTb' hTb
        have hVb'' := SemValEquiv.trans hTb' hTb hVb' hVb
        exact ⟨cB', SEval.ofRaw (.unitRec
            (fun u cU hRel =>
              (hM' u cU hRel).choose_spec.choose_spec.choose_spec.1)
            (fun u cU hRel =>
              (hM' u cU hRel).choose_spec.choose_spec.choose_spec.2.1)
            (fun u cU hRel =>
              (hM' u cU hRel).choose_spec.choose_spec.choose_spec.2.2)
            hRS' hBs' hRB' hTb'' hVb''),
          (SemValEquiv.valRelIff hTb hVb _).mp hRelB'⟩
      | .boolRecTrue hM hTm hVm hS hBs hT hTt hVt =>
        obtain ⟨cS', ⟨Ts', s0', hRS', hTs', hVs'⟩, hRelS'⟩ :=
          (SEvalRaw.toRel_and_rename hS).2 ρ sEnv' hEnv
        have hBs' := hBs.transLeft hTs' hVs'
        have hEqB : cS' = .bool true := hBs.valRel hRelS'
        subst hEqB
        let eP : SemEntry prog := ⟨SemTy.prop (SemProp.isTrue true),
          SemVal.mkIsTrue rfl, .trueIntro, trivial⟩
        obtain ⟨cT', ⟨Tt', t0', hRT', hTt', hVt'⟩, hRelT'⟩ :=
          (SEvalRaw.toRel_and_rename hT).2 (liftRen ρ) _ (hEnv.lift eP)
        have hM' : ∀ b cB (hRel : SemTy.bool.toSemType.valRel cB b),
            ∃ Tm' svm' cM',
              SEvalRaw prog Δ (⟨SemTy.bool, b, cB, hRel⟩ :: sEnv')
                (renameTerm (liftRen ρ) _) Tm' svm' cM' ∧
              SemTyEquiv Tm' (SemTy.sortTy _) ∧
              SemValEquiv Tm' (SemTy.sortTy _) svm' _ := fun b cB hRel => by
          obtain ⟨cM', ⟨Tm', svm', hRM', hTm', hVm'⟩, _⟩ :=
            (SEvalRaw.toRel_and_rename (hM b cB hRel)).2
              (liftRen ρ) _ (hEnv.lift _)
          exact ⟨Tm', svm', cM', hRM',
            SemTyEquiv.trans hTm' (hTm b cB hRel),
            SemValEquiv.trans hTm' (hTm b cB hRel) hVm' (hVm b cB hRel)⟩
        have hTt'' := SemTyEquiv.trans hTt' hTt
        have hVt'' := SemValEquiv.trans hTt' hTt hVt' hVt
        exact ⟨cT', SEval.ofRaw (.boolRecTrue
            (fun b cB hRel =>
              (hM' b cB hRel).choose_spec.choose_spec.choose_spec.1)
            (fun b cB hRel =>
              (hM' b cB hRel).choose_spec.choose_spec.choose_spec.2.1)
            (fun b cB hRel =>
              (hM' b cB hRel).choose_spec.choose_spec.choose_spec.2.2)
            hRS' hBs' hRT' hTt'' hVt''),
          (SemValEquiv.valRelIff hTt hVt _).mp hRelT'⟩
      | .boolRecFalse hM hTm hVm hS hBs hE hTe hVe =>
        obtain ⟨cS', ⟨Ts', s0', hRS', hTs', hVs'⟩, hRelS'⟩ :=
          (SEvalRaw.toRel_and_rename hS).2 ρ sEnv' hEnv
        have hBs' := hBs.transLeft hTs' hVs'
        have hEqB : cS' = .bool false := hBs.valRel hRelS'
        subst hEqB
        let eP : SemEntry prog := ⟨SemTy.prop (SemProp.isTrue true),
          SemVal.mkIsTrue rfl, .trueIntro, trivial⟩
        obtain ⟨cE', ⟨Te', e0', hRE', hTe', hVe'⟩, hRelE'⟩ :=
          (SEvalRaw.toRel_and_rename hE).2 (liftRen ρ) _ (hEnv.lift eP)
        have hM' : ∀ b cB (hRel : SemTy.bool.toSemType.valRel cB b),
            ∃ Tm' svm' cM',
              SEvalRaw prog Δ (⟨SemTy.bool, b, cB, hRel⟩ :: sEnv')
                (renameTerm (liftRen ρ) _) Tm' svm' cM' ∧
              SemTyEquiv Tm' (SemTy.sortTy _) ∧
              SemValEquiv Tm' (SemTy.sortTy _) svm' _ := fun b cB hRel => by
          obtain ⟨cM', ⟨Tm', svm', hRM', hTm', hVm'⟩, _⟩ :=
            (SEvalRaw.toRel_and_rename (hM b cB hRel)).2
              (liftRen ρ) _ (hEnv.lift _)
          exact ⟨Tm', svm', cM', hRM',
            SemTyEquiv.trans hTm' (hTm b cB hRel),
            SemValEquiv.trans hTm' (hTm b cB hRel) hVm' (hVm b cB hRel)⟩
        have hTe'' := SemTyEquiv.trans hTe' hTe
        have hVe'' := SemValEquiv.trans hTe' hTe hVe' hVe
        exact ⟨cE', SEval.ofRaw (.boolRecFalse
            (fun b cB hRel =>
              (hM' b cB hRel).choose_spec.choose_spec.choose_spec.1)
            (fun b cB hRel =>
              (hM' b cB hRel).choose_spec.choose_spec.choose_spec.2.1)
            (fun b cB hRel =>
              (hM' b cB hRel).choose_spec.choose_spec.choose_spec.2.2)
            hRS' hBs' hRE' hTe'' hVe''),
          (SemValEquiv.valRelIff hTe hVe _).mp hRelE'⟩
      | .ann hIn =>
        obtain ⟨c', ⟨T', sv', hRIn', hT', hV'⟩, hRel'⟩ :=
          (SEvalRaw.toRel_and_rename hIn).2 ρ sEnv' hEnv
        exact ⟨c', ⟨T', sv', .ann hRIn', hT', hV'⟩, hRel'⟩
      | @SEvalRaw.recCall _ _ _ defId args decProof r sArgs ret Tm svm mBits
          cRes hMatch hRec hId hLen hArgs hM hTm hVm hLt hCEv hWit hRel =>
        obtain ⟨sArgs', hArgs', hVals⟩ := hArgs.rename ρ sEnv' hEnv
        have hEnvRev : EnvRen id sArgs.reverse sArgs'.reverse :=
          EnvRen.of_semEnvVals_eq hVals.symm
        obtain ⟨cM', ⟨Tm', svm', hM', hTm', hVm'⟩, hRelM'⟩ :=
          (SEvalRaw.toRel_and_rename hM).2 id sArgs'.reverse hEnvRev
        rw [renameTerm_id] at hM'
        have hCMRel : (SemTy.int r.mTy).toSemType.valRel cM'
            (SemVal.mkInt mBits) :=
          (SemValEquiv.valRelIff hTm hVm cM').mp hRelM'
        have hCMEq : cM' = .intLit ⟨r.mTy, mBits⟩ := hCMRel
        subst hCMEq
        have hMatch' : RecTelValMatch prog r.tel (semEnvVals sArgs') ret := by
          rw [hVals]; exact hMatch
        obtain ⟨cRes', hCEv', hRel'⟩ :=
          r.callCEval sArgs' ret hMatch' mBits hLt hM'.toCEval
        have hWit' : SelfRecSem.CallOk r.mTy r.mTerm r.curMeasure
            (semEnvVals sArgs') :=
          ⟨sArgs', mBits, rfl, hLt, hM'.toCEval⟩
        have hSvEq : r.callSv (semEnvVals sArgs') ret hMatch' hWit' =
            r.callSv (semEnvVals sArgs) ret hMatch hWit :=
          eq_of_heq (r.callSv_heq hMatch' hMatch hWit' hWit hVals rfl)
        rw [hSvEq] at hRel'
        have hRaw' := SEvalRaw.recCall (decProof := renameTerm ρ decProof)
          hMatch' hRec hId (by simpa [renameList_length] using hLen) hArgs' hM'
          (SemTyEquiv.trans hTm' hTm)
          (SemValEquiv.trans hTm' hTm hVm' hVm)
          hLt hCEv' hWit' (by rw [hSvEq]; exact hRel')
        rw [hSvEq] at hRaw'
        exact ⟨cRes', SEval.ofRaw (by simpa [renameTerm] using hRaw'), hRel'⟩
      | @SEvalRaw.recCallDef _ _ _ defId args decProof d e sArgs TOut svOut
          cRes hDef hPure hDelta hLen hBodyE hArgs hAppList hBody _ =>
        obtain ⟨sArgs', hArgs', hVals⟩ := hArgs.rename ρ sEnv' hEnv
        have hLen1 : sArgs.length = d.params.length := by
          have hS1 := hArgs.length_eq; omega
        have hLen2 : sArgs'.length = d.params.length := by
          have hS2 := hArgs'.length_eq; rw [renameList_length] at hS2; omega
        obtain ⟨cRes', hAppList', hRel'⟩ :=
          applySemList_sameVals (by simpa [hLen1] using hBodyE)
            (by simpa [hLen2] using hBodyE) e.rel e.rel hAppList hVals
        have hBody' : CEval prog (semEnvCvals sArgs'.reverse) d.body cRes' := by
          simpa [semEnvCvals] using
            applySemList_wrapLams_toCEval hLen2 hBodyE hAppList'
        exact ⟨cRes', SEval.ofRaw (.recCallDef hDef hPure hDelta
          (by simpa [renameList_length] using hLen) hBodyE hArgs'
          hAppList' hBody' hRel'), hRel'⟩
  termination_by structural h

  private theorem SEvalList.rename {prog : CProgram} {Δ : DefTable prog}
      {sEnv : List (SemEntry prog)} {es : List Term}
      {sArgs : List (SemEntry prog)} (h : SEvalList prog Δ sEnv es sArgs) :
      ∀ (ρ : Nat → Nat) (sEnv' : List (SemEntry prog)),
        EnvRen ρ sEnv sEnv' →
        ∃ sArgs',
          SEvalList prog Δ sEnv' (renameList ρ es) sArgs' ∧
          semEnvVals sArgs' = semEnvVals sArgs := by
    intro ρ sEnv' hEnv
    match h with
    | .nil => exact ⟨[], .nil, rfl⟩
    | .cons hA hTa hVa hRest =>
      obtain ⟨cA', ⟨Ta', sva', hRA', hTa', hVa'⟩, hRel'⟩ :=
        (SEvalRaw.toRel_and_rename hA).2 ρ sEnv' hEnv
      have hTa'' := SemTyEquiv.trans hTa' hTa
      have hVa'' := SemValEquiv.trans hTa' hTa hVa' hVa
      have hRelA := (SemValEquiv.valRelIff hTa hVa _).mp hRel'
      obtain ⟨sRest', hRest', hValsRest⟩ := hRest.rename ρ sEnv' hEnv
      rename_i e _
      let e' : SemEntry prog := ⟨e.ty, e.sv, cA', hRelA⟩
      exact ⟨e' :: sRest', .cons hRA' hTa'' hVa'' hRest',
        by simpa [semEnvVals, e'] using hValsRest⟩
  termination_by structural h
end

public theorem SEvalTupleElems.toListRel {prog : CProgram} {Δ : DefTable prog}
    {sEnv : List (SemEntry prog)} {n : Nat} {T : TupleSem}
    {vT : TupleTail0 prog n T} {es : List Term} {x : T.Carrier}
    {cs : List CVal} (h : SEvalTupleElems prog Δ sEnv vT es x cs) :
    T.listRel cs x ∧ cs.length = n :=
  h.toListRel_aux

public theorem SEvalTupleTail.toPredOfTupleCVal {prog : CProgram}
    {Δ : DefTable prog} {sEnv : List (SemEntry prog)} {fs : List Term}
    {T : TupleSem} {vT : TupleTail0 prog fs.length T}
    {P : T.Carrier → SemProp}
    (hTail : SEvalTupleTail prog Δ sEnv fs vT P)
    {prefixCs tailCs : List CVal} {x : T.Carrier}
    (hList : T.listRel tailCs x) :
    ∃ cPred,
      PredOfTupleCVal prog (semEnvCvals sEnv) fs prefixCs.length
        (prefixCs.length + tailCs.length) (.tupleLit (prefixCs ++ tailCs))
        cPred ∧
      IsPropCVal cPred ∧ (cPred = .propTrue → (P x).holds) :=
  hTail.toPredOfTupleCVal_aux hList

public theorem SEvalRaw.toRel {prog : CProgram} {Δ : DefTable prog}
    {sEnv : List (SemEntry prog)} {t : Term} {T : SemTy prog} {sv : SemVal T}
    {c : CVal} (h : SEvalRaw prog Δ sEnv t T sv c) :
    T.toSemType.valRel c sv :=
  (SEvalRaw.toRel_and_rename h).1

public theorem SEval.toRel {prog : CProgram} {Δ : DefTable prog}
    {sEnv : List (SemEntry prog)} {t : Term} {T : SemTy prog} {sv : SemVal T}
    {c : CVal} (h : SEval prog Δ sEnv t T sv c) :
    T.toSemType.valRel c sv := by
  obtain ⟨_, _, hRaw, hT, hV⟩ := h
  exact (SemValEquiv.valRelIff hT hV c).mp hRaw.toRel

public theorem SEvalRaw.shift {prog : CProgram} {Δ : DefTable prog}
    {sEnv1 sEnvMid sEnv2 : List (SemEntry prog)} {t : Term} {T : SemTy prog}
    {sv : SemVal T} {c : CVal}
    (h : SEvalRaw prog Δ (sEnv1 ++ sEnv2) t T sv c) :
    ∃ c', SEval prog Δ (sEnv1 ++ sEnvMid ++ sEnv2)
      (shiftTerm sEnvMid.length sEnv1.length t) T sv c' := by
  obtain ⟨c', hS, _⟩ := (SEvalRaw.toRel_and_rename h).2
    (shiftRen sEnvMid.length sEnv1.length) _ (EnvRen.shift sEnv1 sEnvMid sEnv2)
  rw [renameTerm_shiftRen] at hS
  exact ⟨c', hS⟩

public theorem SEval.shift {prog : CProgram} {Δ : DefTable prog}
    {sEnv1 sEnvMid sEnv2 : List (SemEntry prog)} {t : Term} {T : SemTy prog}
    {sv : SemVal T} {c : CVal} (h : SEval prog Δ (sEnv1 ++ sEnv2) t T sv c) :
    ∃ c', SEval prog Δ (sEnv1 ++ sEnvMid ++ sEnv2)
      (shiftTerm sEnvMid.length sEnv1.length t) T sv c' := by
  obtain ⟨_, _, hRaw, hT, hV⟩ := h
  obtain ⟨c', hS⟩ := hRaw.shift (sEnvMid := sEnvMid)
  exact ⟨c', SEval.cast hS hT hV⟩

public theorem SEval.weaken {prog : CProgram} {Δ : DefTable prog}
    {sEnv : List (SemEntry prog)} (e : SemEntry prog)
    {t : Term} {T : SemTy prog} {sv : SemVal T} {c : CVal}
    (h : SEval prog Δ sEnv t T sv c) :
    ∃ c', SEval prog Δ (e :: sEnv) (shiftTerm 1 0 t) T sv c' :=
  h.shift (sEnv1 := []) (sEnvMid := [e])

mutual
  public theorem SEvalRaw.mono {prog : CProgram} {Δ1 Δ2 : DefTable prog}
      (hExt : DefTableExtends Δ1 Δ2) {sEnv : List (SemEntry prog)}
      {t : Term} {T : SemTy prog} {sv : SemVal T} {c : CVal}
      (h : SEvalRaw prog Δ1 sEnv t T sv c) :
      SEvalRaw prog Δ2 sEnv t T sv c := by
    match h with
    | .space0 _ => exact .space0 _
    | .space1 _ => exact .space1 _
    | .prop _ => exact .prop _
    | .propTrue _ => exact .propTrue _
    | .intTy _ ty => exact .intTy _ ty
    | .unitTy _ => exact .unitTy _
    | .boolTy _ => exact .boolTy _
    | .neverTy _ => exact .neverTy _
    | .unitLit _ => exact .unitLit _
    | .boolLit _ b => exact .boolLit _ b
    | .intLit _ v => exact .intLit _ v
    | .trueIntro _ => exact .trueIntro _
    | .isTrue hC hTc hVc => exact .isTrue (hC.mono hExt) hTc hVc
    | .propAndTrueLeft hL hTl hVl hRAll hTcAll hVcAll hR hTr hVr hProp =>
      exact .propAndTrueLeft (hL.mono hExt) hTl hVl
        (fun a cA hRel => (hRAll a cA hRel).mono hExt) hTcAll hVcAll
        (hR.mono hExt) hTr hVr hProp
    | .propAndTrueRight heQ hL hTl hVl hNe hProp hRAll hTcAll hVcAll =>
      exact .propAndTrueRight heQ (hL.mono hExt) hTl hVl hNe hProp
        (fun a cA hRel => (hRAll a cA hRel).mono hExt) hTcAll hVcAll
    | .propAnd hL hTl hVl hNe hNot hRAll hTcAll hVcAll =>
      exact .propAnd (hL.mono hExt) hTl hVl hNe hNot
        (fun a cA hRel => (hRAll a cA hRel).mono hExt) hTcAll hVcAll
    | .predOf hTy hTt hVt hV hTv hVv hP =>
      exact .predOf (hTy.mono hExt) hTt hVt (hV.mono hExt) hTv hVv hP
    | .propAndIntro hL hTl hVl hR hTr hVr =>
      exact .propAndIntro (hL.mono hExt) hTl hVl (hR.mono hExt) hTr hVr
    | .propWeaken hP hTp hVp hT hTt hVt hImp =>
      exact .propWeaken (hP.mono hExt) hTp hVp (hT.mono hExt) hTt hVt hImp
    | .liaProof ty cert hP hTp hVp hT hTt hVt hImp =>
      exact .liaProof ty cert (hP.mono hExt) hTp hVp (hT.mono hExt)
        hTt hVt hImp
    | .intEqSubst ty hM hTm hVm hL hBl hR hBr hEq hTeq hVeq hB hTb hVb =>
      exact .intEqSubst ty (fun a cA hRel => (hM a cA hRel).mono hExt)
        hTm hVm (hL.mono hExt) hBl (hR.mono hExt) hBr (hEq.mono hExt)
        hTeq hVeq (hB.mono hExt) hTb hVb
    | .var hGet => exact .var hGet
    | .defRef hDef hPure hDelta hBody =>
      exact .defRef hDef hPure (hExt.1 _ _ hDelta) hBody
    | .recCall (r := r) hMatch hRec hId hLen hArgs hM hTm hVm hLt hCEv hWit
        hRel =>
      rcases hExt.2 _ hRec with hRec2 | ⟨_, e, hDelta2, hBodyE, hAppList⟩
      · exact .recCall hMatch hRec2 hId hLen (hArgs.mono hExt) (hM.mono hExt)
          hTm hVm hLt hCEv hWit hRel
      · subst hId
        exact .recCallDef r.hDef r.hPure hDelta2 hLen hBodyE
          (hArgs.mono hExt)
          (hAppList _ _ hMatch _ _ hLt hM.toCEval hCEv) hCEv hRel
    | .recCallDef hDef hPure hDelta hLen hBodyE hArgs hAppList hBody hRel =>
      exact .recCallDef hDef hPure (hExt.1 _ _ hDelta) hLen hBodyE
        (hArgs.mono hExt) hAppList hBody hRel
    | .pi hDom hTd hVd hCod hTc hVc =>
      exact .pi (hDom.mono hExt) hTd hVd
        (fun a cA hRel => (hCod a cA hRel).mono hExt) hTc hVc
    | .lam hBody hTb hVb =>
      exact .lam (fun a cA hRel => (hBody a cA hRel).mono hExt) hTb hVb
    | .app hFn hBf hArg hTa hVa hBody =>
      exact .app (hFn.mono hExt) hBf (hArg.mono hExt) hTa hVa hBody
    | .appTrueIntro hFn hBf hArg hTa hVa hProp =>
      exact .appTrueIntro (hFn.mono hExt) hBf (hArg.mono hExt) hTa hVa hProp
    | .letIn hVal hTv hVv hRel hBody =>
      exact .letIn (hVal.mono hExt) hTv hVv hRel (hBody.mono hExt)
    | .primBinInt hOp hL hBl hR hBr =>
      exact .primBinInt hOp (hL.mono hExt) hBl (hR.mono hExt) hBr
    | .primBinCmp hOp hL hBl hR hBr =>
      exact .primBinCmp hOp (hL.mono hExt) hBl (hR.mono hExt) hBr
    | .divUnchecked hL hBl hR hBr hNz hTnz hVnz hNov hTnov hVnov hZ hOv =>
      exact .divUnchecked (hL.mono hExt) hBl (hR.mono hExt) hBr
        (hNz.mono hExt) hTnz hVnz (hNov.mono hExt) hTnov hVnov hZ hOv
    | .tupleTy hTail => exact .tupleTy (hTail.mono hExt)
    | .tupleLit hTyEq hValEq hElems hPred =>
      exact .tupleLit hTyEq hValEq (hElems.mono hExt) hPred
    | .tupleProj hLen hAr hIx hP hBp hGet =>
      exact .tupleProj hLen hAr hIx (hP.mono hExt) hBp hGet
    | .refineTy hTy hTt hVt hPred hTp hVp =>
      exact .refineTy (hTy.mono hExt) hTt hVt
        (fun a cA hRel => (hPred a cA hRel).mono hExt) hTp hVp
    | .baseOf hTy hTt hVt hBase => exact .baseOf (hTy.mono hExt) hTt hVt hBase
    | .refineMk hV hTv hVv hPred => exact .refineMk (hV.mono hExt) hTv hVv hPred
    | .unrefine hT hTt hVt => exact .unrefine (hT.mono hExt) hTt hVt
    | .proofOf hT hTt hVt => exact .proofOf (hT.mono hExt) hTt hVt
    | .liftTy hTy hTt hVt => exact .liftTy (hTy.mono hExt) hTt hVt
    | .lift hV hTv hVv => exact .lift (hV.mono hExt) hTv hVv
    | .lower hV hBv => exact .lower (hV.mono hExt) hBv
    | .unitRec hM hTm hVm hS hBs hB hTb hVb =>
      exact .unitRec (fun u cU hRel => (hM u cU hRel).mono hExt) hTm hVm
        (hS.mono hExt) hBs (hB.mono hExt) hTb hVb
    | .boolRecTrue hM hTm hVm hS hBs hT hTt hVt =>
      exact .boolRecTrue (fun b cB hRel => (hM b cB hRel).mono hExt) hTm hVm
        (hS.mono hExt) hBs (hT.mono hExt) hTt hVt
    | .boolRecFalse hM hTm hVm hS hBs hE hTe hVe =>
      exact .boolRecFalse (fun b cB hRel => (hM b cB hRel).mono hExt) hTm hVm
        (hS.mono hExt) hBs (hE.mono hExt) hTe hVe
    | .ann hIn => exact .ann (hIn.mono hExt)
  termination_by structural h

  public theorem SEvalTupleTail.mono {prog : CProgram} {Δ1 Δ2 : DefTable prog}
      (hExt : DefTableExtends Δ1 Δ2) {sEnv : List (SemEntry prog)}
      {fs : List Term} {T : TupleSem} {vT : TupleTail0 prog fs.length T}
      {P : T.Carrier → SemProp}
      (h : SEvalTupleTail prog Δ1 sEnv fs vT P) :
      SEvalTupleTail prog Δ2 sEnv fs vT P := by
    match h with
    | .last hF hTf hVf => exact .last (hF.mono hExt) hTf hVf
    | .cons hF hTf hVf hRest =>
      exact .cons (hF.mono hExt) hTf hVf
        (fun a cA hRel => (hRest a cA hRel).mono hExt)
  termination_by structural h

  public theorem SEvalTupleElems.mono {prog : CProgram}
      {Δ1 Δ2 : DefTable prog}
      (hExt : DefTableExtends Δ1 Δ2) {sEnv : List (SemEntry prog)} {n : Nat}
      {T : TupleSem} {vT : TupleTail0 prog n T} {es : List Term}
      {x : T.Carrier} {cs : List CVal}
      (h : SEvalTupleElems prog Δ1 sEnv vT es x cs) :
      SEvalTupleElems prog Δ2 sEnv vT es x cs := by
    match h with
    | .last hE hTe hVe => exact .last (hE.mono hExt) hTe hVe
    | .cons hE hTe hVe hRest =>
      exact .cons (hE.mono hExt) hTe hVe (hRest.mono hExt)
  termination_by structural h

  public theorem SEvalList.mono {prog : CProgram} {Δ1 Δ2 : DefTable prog}
      (hExt : DefTableExtends Δ1 Δ2) {sEnv : List (SemEntry prog)}
      {es : List Term} {sArgs : List (SemEntry prog)}
      (h : SEvalList prog Δ1 sEnv es sArgs) :
      SEvalList prog Δ2 sEnv es sArgs := by
    match h with
    | .nil => exact .nil
    | .cons hA hTa hVa hRest =>
      exact .cons (hA.mono hExt) hTa hVa (hRest.mono hExt)
  termination_by structural h
end

public theorem SEval.mono {prog : CProgram} {Δ1 Δ2 : DefTable prog}
    (hExt : DefTableExtends Δ1 Δ2) {sEnv : List (SemEntry prog)}
    {t : Term} {T : SemTy prog} {sv : SemVal T} {c : CVal}
    (h : SEval prog Δ1 sEnv t T sv c) :
    SEval prog Δ2 sEnv t T sv c := by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := h
  exact ⟨T0, sv0, hRaw.mono hExt, hT, hV⟩

@[expose] public def DefTableValid (prog : CProgram) (Δ : DefTable prog) :
    Prop :=
  (∀ id e, Δ.defs id = some e →
    ∃ d, prog.defs[id]? = some d ∧ d.piKind = .pure ∧
      SEval prog Δ [] (wrapLams d.params.length d.body) e.ty e.sv e.cval ∧
      ∃ (s : TySort) (tySv : SemVal (SemTy.sortTy s)) (cTy : CVal),
        SEval prog Δ [] (buildDefPi d.piKind d.params d.retTy)
          (SemTy.sortTy s) tySv cTy ∧
        SemTyEquiv (SemTy.ofSorted (SortedCode.unpack s tySv)) e.ty) ∧
  (∀ r, Δ.recHyp = some r →
    Δ.defs r.defId = none ∧
    ∃ cTy, SEval prog Δ [] (buildDefPi .pure r.d.params r.d.retTy)
      (SemTy.sortTy r.piSort) r.tel.toSortedCode.pack cTy)

@[expose] public def DefTableCovers (prog : CProgram) (bound : Nat)
    (Δ : DefTable prog) : Prop :=
  ∀ id, id < bound → ∀ d, prog.defs[id]? = some d → d.piKind = .pure →
    ∃ e, Δ.defs id = some e

/-! ## Semantic Evaluation for `Val` and `Neutral` -/

@[expose] public def evalValListCvals {prog : CProgram}
    (sEnv : List (SemEntry prog)) : List CVal :=
  semEnvCvals sEnv

@[expose] public def AssignExt {prog : CProgram} (lvl1 : Nat)
    (ρ1 : Nat → SemEntry prog) (lvl2 : Nat)
    (ρ2 : Nat → SemEntry prog) : Prop :=
  lvl1 ≤ lvl2 ∧ ∀ i, i < lvl1 → ρ2 i = ρ1 i

public theorem AssignExt.refl {prog : CProgram} (lvl : Nat)
    (ρ : Nat → SemEntry prog) : AssignExt lvl ρ lvl ρ :=
  ⟨Nat.le_refl lvl, fun _ _ => rfl⟩

public theorem AssignExt.trans {prog : CProgram} {l1 l2 l3 : Nat}
    {ρ1 ρ2 ρ3 : Nat → SemEntry prog}
    (h12 : AssignExt l1 ρ1 l2 ρ2) (h23 : AssignExt l2 ρ2 l3 ρ3) :
    AssignExt l1 ρ1 l3 ρ3 :=
  ⟨Nat.le_trans h12.1 h23.1, fun i hi =>
    (h23.2 i (Nat.lt_of_lt_of_le hi h12.1)).trans (h12.2 i hi)⟩

public theorem AssignExt.updateAssign {prog : CProgram} (lvl : Nat)
    (ρ : Nat → SemEntry prog) (e : SemEntry prog) :
    AssignExt lvl ρ (lvl + 1) (updateAssign ρ lvl e) :=
  ⟨Nat.le_succ lvl, fun _ hLt => updateAssign_of_lt ρ lvl e hLt⟩

mutual
  public inductive EvalValSemRaw (prog : CProgram) (Δ : DefTable prog) :
      Nat → (Nat → SemEntry prog) →
      Val → (T : SemTy prog) → SemVal T → CVal → Prop where
    | ofProp {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val} {p : SemProp}
        {sv : SemVal (SemTy.prop p)} {c : CVal} :
        (∀ {lvl' : Nat} {ρ' : Nat → SemEntry prog},
          AssignExt lvl ρ lvl' ρ' →
          EvalVal prog (fun i => (ρ' i).cval) v c) →
        p.valRel c →
        EvalValSemRaw prog Δ lvl ρ v (SemTy.prop p) sv c
    | space0 {lvl : Nat} {ρ : Nat → SemEntry prog} :
        EvalValSemRaw prog Δ lvl ρ (.space 0) (SemTy.sortTy .s1)
          (sortedSpace0 prog).pack (.space 0)
    | space1 {lvl : Nat} {ρ : Nat → SemEntry prog} :
        EvalValSemRaw prog Δ lvl ρ (.space 1) (SemTy.sortTy .s2)
          (sortedSpace1 prog).pack (.space 1)
    | prop {lvl : Nat} {ρ : Nat → SemEntry prog} :
        EvalValSemRaw prog Δ lvl ρ .prop (SemTy.sortTy .s1)
          (sortedPropTy prog).pack .prop
    | propTrue {lvl : Nat} {ρ : Nat → SemEntry prog} :
        EvalValSemRaw prog Δ lvl ρ .propTrue (SemTy.sortTy .prop)
          (SortedCode.prop SemProp.propTrue).pack .propTrue
    | intTy {lvl : Nat} {ρ : Nat → SemEntry prog} (ty : IntType) :
        EvalValSemRaw prog Δ lvl ρ (.intTy ty) (SemTy.sortTy .s0)
          (sortedInt prog ty).pack (.intTy ty)
    | unitTy {lvl : Nat} {ρ : Nat → SemEntry prog} :
        EvalValSemRaw prog Δ lvl ρ .unitTy (SemTy.sortTy .s0)
          (sortedUnit prog).pack .unitTy
    | boolTy {lvl : Nat} {ρ : Nat → SemEntry prog} :
        EvalValSemRaw prog Δ lvl ρ .boolTy (SemTy.sortTy .s0)
          (sortedBool prog).pack .boolTy
    | neverTy {lvl : Nat} {ρ : Nat → SemEntry prog} :
        EvalValSemRaw prog Δ lvl ρ .neverTy (SemTy.sortTy .s0)
          (sortedNever prog).pack .neverTy
    | unitLit {lvl : Nat} {ρ : Nat → SemEntry prog} :
        EvalValSemRaw prog Δ lvl ρ .unitLit SemTy.unit SemVal.mkUnit .unit
    | boolLit {lvl : Nat} {ρ : Nat → SemEntry prog} (b : Bool) :
        EvalValSemRaw prog Δ lvl ρ (.boolLit b) SemTy.bool
          (SemVal.mkBool b) (.bool b)
    | intLit {lvl : Nat} {ρ : Nat → SemEntry prog} (v : IntVal) :
        EvalValSemRaw prog Δ lvl ρ (.intLit v) (SemTy.int v.ty)
          (SemVal.mkInt v.bits) (.intLit v)
    | trueIntro {lvl : Nat} {ρ : Nat → SemEntry prog} :
        EvalValSemRaw prog Δ lvl ρ .trueIntro (SemTy.prop SemProp.propTrue)
          (SemVal.mkProp trivial ⟨.trueIntro, trivial⟩) .trueIntro
    | isTrue {lvl : Nat} {ρ : Nat → SemEntry prog} {cond : Val}
        {Tc : SemTy prog} {svc : SemVal Tc} {b : Bool} :
        EvalValSemRaw prog Δ lvl ρ cond Tc svc (.bool b) →
        SemTyEquiv Tc SemTy.bool →
        SemValEquiv Tc SemTy.bool svc (SemVal.mkBool b) →
        EvalValSemRaw prog Δ lvl ρ (.isTrue cond) (SemTy.sortTy .prop)
          (SortedCode.prop (SemProp.isTrue b)).pack (.isTrue (.bool b))
    | propAndTrueLeft {lvl : Nat} {ρ : Nat → SemEntry prog}
        {l : Val} {rEnv : List Val} {rBody : Term}
        {lp : SemProp} {q : (SemType.ofProp lp).Carrier → SemProp}
        {Tl : SemTy prog} {sl : SemVal Tl}
        {sEnv : List (SemEntry prog)} {cR : CVal} :
        EvalValSemRaw prog Δ lvl ρ l Tl sl .propTrue →
        SemTyEquiv Tl (SemTy.sortTy .prop) →
        SemValEquiv Tl (SemTy.sortTy .prop) sl (SortedCode.prop lp).pack →
        EvalValListSem prog Δ lvl ρ rEnv sEnv →
        (∀ (a : (SemType.ofProp lp).Carrier) (cA : CVal)
            (hRel : (SemTy.prop lp).toSemType.valRel cA
              (SemVal.ofPropCarrier a)),
          ∃ cRes, SEval prog Δ
            (⟨SemTy.prop lp, SemVal.ofPropCarrier a, cA, hRel⟩ :: sEnv)
            rBody (SemTy.sortTy .prop) (SortedCode.prop (q a)).pack cRes) →
        (hLp : lp.holds) →
        SEval prog Δ
          (⟨SemTy.prop lp, SemVal.mkProp hLp ⟨.trueIntro, lp.trueRel⟩,
            .trueIntro, lp.trueRel⟩ :: sEnv)
          rBody (SemTy.sortTy .prop)
          (SortedCode.prop
            (q (PLift.up ⟨hLp, .trueIntro, lp.trueRel⟩))).pack
          cR →
        IsPropCVal cR →
        EvalValSemRaw prog Δ lvl ρ (.propAnd l ⟨rEnv, rBody⟩)
          (SemTy.sortTy .prop) (SortedCode.prop (SemProp.and lp q)).pack cR
    | propAndVar1True {lvl : Nat} {ρ : Nat → SemEntry prog}
        {l qVal : Val}
        {lp : SemProp} {q : (SemType.ofProp lp).Carrier → SemProp}
        {Tl : SemTy prog} {sl : SemVal Tl} {cL : CVal}
        {eQ : SemEntry prog} :
        eQ.cval = .propTrue →
        EvalValSemRaw prog Δ lvl ρ l Tl sl cL →
        SemTyEquiv Tl (SemTy.sortTy .prop) →
        SemValEquiv Tl (SemTy.sortTy .prop) sl (SortedCode.prop lp).pack →
        cL ≠ .propTrue →
        IsPropCVal cL →
        EvalValSemRaw prog Δ lvl ρ qVal eQ.ty eQ.sv eQ.cval →
        (∀ (a : (SemType.ofProp lp).Carrier) (cA : CVal)
            (hRel : (SemTy.prop lp).toSemType.valRel cA
              (SemVal.ofPropCarrier a)),
          ∃ cRes, SEval prog Δ
            (⟨SemTy.prop lp, SemVal.ofPropCarrier a, cA, hRel⟩ :: [eQ])
            (.var 1) (SemTy.sortTy .prop) (SortedCode.prop (q a)).pack cRes) →
        EvalValSemRaw prog Δ lvl ρ (.propAnd l ⟨[qVal], .var 1⟩)
          (SemTy.sortTy .prop) (SortedCode.prop (SemProp.and lp q)).pack cL
    | propAndVar1 {lvl : Nat} {ρ : Nat → SemEntry prog}
        {l qVal : Val}
        {lp : SemProp} {q : (SemType.ofProp lp).Carrier → SemProp}
        {Tl : SemTy prog} {sl : SemVal Tl} {cL : CVal}
        {eQ : SemEntry prog} :
        eQ.cval ≠ .propTrue →
        EvalValSemRaw prog Δ lvl ρ l Tl sl cL →
        SemTyEquiv Tl (SemTy.sortTy .prop) →
        SemValEquiv Tl (SemTy.sortTy .prop) sl (SortedCode.prop lp).pack →
        cL ≠ .propTrue →
        EvalValSemRaw prog Δ lvl ρ qVal eQ.ty eQ.sv eQ.cval →
        (∀ (a : (SemType.ofProp lp).Carrier) (cA : CVal)
            (hRel : (SemTy.prop lp).toSemType.valRel cA
              (SemVal.ofPropCarrier a)),
          ∃ cRes, SEval prog Δ
            (⟨SemTy.prop lp, SemVal.ofPropCarrier a, cA, hRel⟩ :: [eQ])
            (.var 1) (SemTy.sortTy .prop) (SortedCode.prop (q a)).pack cRes) →
        EvalValSemRaw prog Δ lvl ρ (.propAnd l ⟨[qVal], .var 1⟩)
          (SemTy.sortTy .prop) (SortedCode.prop (SemProp.and lp q)).pack
          (.propAnd cL { env := [eQ.cval], body := .var 1 })
    | propAnd {lvl : Nat} {ρ : Nat → SemEntry prog}
        {l : Val} {rEnv : List Val} {rBody : Term}
        {lp : SemProp} {q : (SemType.ofProp lp).Carrier → SemProp}
        {Tl : SemTy prog} {sl : SemVal Tl} {cL : CVal}
        {sEnv : List (SemEntry prog)} :
        EvalValSemRaw prog Δ lvl ρ l Tl sl cL →
        SemTyEquiv Tl (SemTy.sortTy .prop) →
        SemValEquiv Tl (SemTy.sortTy .prop) sl (SortedCode.prop lp).pack →
        cL ≠ .propTrue →
        (rBody ≠ .var 1 ∨ rEnv.length ≠ 1) →
        EvalValListSem prog Δ lvl ρ rEnv sEnv →
        (∀ (a : (SemType.ofProp lp).Carrier) (cA : CVal)
            (hRel : (SemTy.prop lp).toSemType.valRel cA
              (SemVal.ofPropCarrier a)),
          ∃ cRes, SEval prog Δ
            (⟨SemTy.prop lp, SemVal.ofPropCarrier a, cA, hRel⟩ :: sEnv)
            rBody (SemTy.sortTy .prop) (SortedCode.prop (q a)).pack cRes) →
        EvalValSemRaw prog Δ lvl ρ (.propAnd l ⟨rEnv, rBody⟩)
          (SemTy.sortTy .prop) (SortedCode.prop (SemProp.and lp q)).pack
          (.propAnd cL { env := semEnvCvals sEnv, body := rBody })
    | pi {lvl : Nat} {ρ : Nat → SemEntry prog} {sA sB : TySort} {m : Mult}
        {dom : Val} {codEnv : List Val} {codBody : Term}
        {sEnv : List (SemEntry prog)} {cDom : CVal}
        {Td : SemTy prog} {svd : SemVal Td}
        {A : SortedCode prog sA}
        {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
        {cCod : (a : SemVal (SemTy.ofSorted A)) → (cA : CVal) →
          (SemTy.ofSorted A).toSemType.valRel cA a → CVal} :
        EvalValSemRaw prog Δ lvl ρ dom Td svd cDom →
        SemTyEquiv Td (SemTy.sortTy sA) →
        SemValEquiv Td (SemTy.sortTy sA) svd A.pack →
        EvalValListSem prog Δ lvl ρ codEnv sEnv →
        (∀ (a : SemVal (SemTy.ofSorted A)) (cA : CVal)
            (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
          SEval prog Δ (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv) codBody
            (SemTy.sortTy sB) (B a).pack (cCod a cA hRel)) →
        EvalValSemRaw prog Δ lvl ρ (.pi .pure m dom ⟨codEnv, codBody⟩)
          (SemTy.sortTy (TySort.piSort sA sB)) (SortedCode.mkPi A B).pack
          (.pi m cDom { env := semEnvCvals sEnv, body := codBody })
    | lam {lvl : Nat} {ρ : Nat → SemEntry prog} {sA sB : TySort}
        {clEnv : List Val} {clBody : Term} {sEnv : List (SemEntry prog)}
        {A : SortedCode prog sA}
        {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
        {f : SemVal (SemTy.ofSorted (SortedCode.mkPi A B))}
        {cRes : (a : SemVal (SemTy.ofSorted A)) → (cA : CVal) →
          (SemTy.ofSorted A).toSemType.valRel cA a → CVal} :
        EvalValListSem prog Δ lvl ρ clEnv sEnv →
        (∀ (a : SemVal (SemTy.ofSorted A)) (cA : CVal)
            (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
          SEval prog Δ (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv) clBody
            (SemTy.ofSorted (B a)) (SortedCode.mkPi_app f a)
            (cRes a cA hRel)) →
        EvalValSemRaw prog Δ lvl ρ (.lam ⟨clEnv, clBody⟩)
          (SemTy.ofSorted (SortedCode.mkPi A B)) f
          (.lam { env := semEnvCvals sEnv, body := clBody })
    | tupleTy {lvl : Nat} {ρ : Nat → SemEntry prog}
        {f1 f2 : Term} {rest : List Term} {env : List Val}
        {sEnv : List (SemEntry prog)} {T : TupleSem}
        {vT : TupleTail0 prog (rest.length + 2) T}
        {P : T.Carrier → SemProp} :
        EvalValListSem prog Δ lvl ρ env sEnv →
        SEvalTupleTail prog Δ sEnv (f1 :: f2 :: rest) vT P →
        EvalValSemRaw prog Δ lvl ρ (.tupleTy false env (f1 :: f2 :: rest))
          (SemTy.sortTy .s0) (SortedCode.mkTupleFull rest.length vT P).pack
          (.tupleTy false (semEnvCvals sEnv) (f1 :: f2 :: rest))
    | tupleTyBase {lvl : Nat} {ρ : Nat → SemEntry prog}
        {f1 f2 : Term} {rest : List Term} {env : List Val}
        {sEnv : List (SemEntry prog)} {T : TupleSem}
        {vT : TupleTail0 prog (rest.length + 2) T}
        {P : T.Carrier → SemProp} :
        EvalValListSem prog Δ lvl ρ env sEnv →
        SEvalTupleTail prog Δ sEnv (f1 :: f2 :: rest) vT P →
        EvalValSemRaw prog Δ lvl ρ (.tupleTy true env (f1 :: f2 :: rest))
          (SemTy.sortTy .s0) (SortedCode.mkTuple rest.length vT).pack
          (.tupleTy true (semEnvCvals sEnv) (f1 :: f2 :: rest))
    | tupleLit {lvl : Nat} {ρ : Nat → SemEntry prog}
        {e1 e2 : Val} {eRest : List Val} {A : Space0Ty prog} {T : TupleSem}
        {vT : TupleTail0 prog (eRest.length + 2) T}
        {x : T.Carrier} {cs : List CVal}
        {yBase : SemVal (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)} :
        SemTyEquiv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)
          (SemTy.ofSorted (SortedCode.mkTuple eRest.length vT)) →
        SemValEquiv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)
          (SemTy.ofSorted (SortedCode.mkTuple eRest.length vT))
          yBase ⟨⟨⟨x⟩⟩⟩ →
        EvalValTupleElems prog Δ lvl ρ vT (e1 :: e2 :: eRest) x cs →
        (hPred : ((SortedCode.s0 A).predOf yBase).holds) →
        EvalValSemRaw prog Δ lvl ρ (.tupleLit (e1 :: e2 :: eRest))
          (SemTy.ofSorted (.s0 A))
          (SortedCode.mkRefineMk (SortedCode.s0 A) yBase hPred)
          (.tupleLit cs)
    | refineTy {lvl : Nat} {ρ : Nat → SemEntry prog}
        {tyVal : Val} {pEnv : List Val} {pBody : Term}
        {sEnv : List (SemEntry prog)}
        {A : Space0Ty prog} {P : SemVal (SemTy.ofSorted (.s0 A)) → SemProp}
        {Tt : SemTy prog} {svt : SemVal Tt} {cTy : CVal}
        {cP : (a : SemVal (SemTy.ofSorted (.s0 A))) → (cA : CVal) →
          (SemTy.ofSorted (.s0 A)).toSemType.valRel cA a → CVal} :
        EvalValSemRaw prog Δ lvl ρ tyVal Tt svt cTy →
        SemTyEquiv Tt (SemTy.sortTy .s0) →
        SemValEquiv Tt (SemTy.sortTy .s0) svt (SortedCode.s0 A).pack →
        EvalValListSem prog Δ lvl ρ pEnv sEnv →
        (∀ (a : SemVal (SemTy.ofSorted (.s0 A))) (cA : CVal)
            (hRel : (SemTy.ofSorted (.s0 A)).toSemType.valRel cA a),
          SEval prog Δ
            (⟨SemTy.ofSorted (.s0 A), a, cA, hRel⟩ :: sEnv)
            pBody (SemTy.sortTy .prop) (SortedCode.prop (P a)).pack
            (cP a cA hRel)) →
        EvalValSemRaw prog Δ lvl ρ (.refineTy tyVal ⟨pEnv, pBody⟩)
          (SemTy.sortTy .s0) (SortedCode.mkRefine (.s0 A) P).pack
          (.refineTy cTy { env := semEnvCvals sEnv, body := pBody })
    | refineMk {lvl : Nat} {ρ : Nat → SemEntry prog} {vVal pVal : Val}
        {A : Space0Ty prog} {Tv : SemTy prog} {v0 : SemVal Tv}
        {y : SemVal (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)} {cV : CVal} :
        EvalValSemRaw prog Δ lvl ρ vVal Tv v0 cV →
        SemTyEquiv Tv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) →
        SemValEquiv Tv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) v0 y →
        (hPred : ((SortedCode.s0 A).predOf y).holds) →
        EvalValSemRaw prog Δ lvl ρ (.refineMk vVal pVal)
          (SemTy.ofSorted (.s0 A))
          (SortedCode.mkRefineMk (SortedCode.s0 A) y hPred) cV
    | liftTy {lvl : Nat} {ρ : Nat → SemEntry prog} {sA sO : TySort}
        {delta : Nat} {tyVal : Val} {cTy : CVal}
        {Tt : SemTy prog} {st : SemVal Tt}
        {A : SortedCode prog sA} {hLift : TySort.liftSort delta sA = some sO} :
        EvalValSemRaw prog Δ lvl ρ tyVal Tt st cTy →
        SemTyEquiv Tt (SemTy.sortTy sA) →
        SemValEquiv Tt (SemTy.sortTy sA) st A.pack →
        EvalValSemRaw prog Δ lvl ρ (.liftTy delta tyVal) (SemTy.sortTy sO)
          (SortedCode.mkLift delta A hLift).pack (.liftTy delta cTy)
    | lift {lvl : Nat} {ρ : Nat → SemEntry prog} {sA sO : TySort}
        {delta : Nat}
        {vVal : Val} {cA : CVal} {Tv : SemTy prog} {v0 : SemVal Tv}
        {A : SortedCode prog sA} {hLift : TySort.liftSort delta sA = some sO}
        {a : SemVal (SemTy.ofSorted A)} :
        EvalValSemRaw prog Δ lvl ρ vVal Tv v0 cA →
        SemTyEquiv Tv (SemTy.ofSorted A) →
        SemValEquiv Tv (SemTy.ofSorted A) v0 a →
        EvalValSemRaw prog Δ lvl ρ (.lift vVal)
          (SemTy.ofSorted (SortedCode.mkLift delta A hLift))
          (SortedCode.mkLift_up delta hLift a) (.lift cA)
    | neu {lvl : Nat} {ρ : Nat → SemEntry prog} {n : Neutral}
        {T : SemTy prog} {sv : SemVal T} {c : CVal} :
        EvalNeuSem prog Δ lvl ρ n T sv c →
        EvalValSemRaw prog Δ lvl ρ (.neu n) T sv c
    | unrefineNeu {lvl : Nat} {ρ : Nat → SemEntry prog} {n : Neutral}
        {A : Space0Ty prog} {Tt : SemTy prog} {t0 : SemVal Tt}
        {sv : SemVal (SemTy.ofSorted (.s0 A))} {c : CVal} :
        EvalNeuSem prog Δ lvl ρ n Tt t0 c →
        SemTyEquiv Tt (SemTy.ofSorted (.s0 A)) →
        SemValEquiv Tt (SemTy.ofSorted (.s0 A)) t0 sv →
        EvalValSemRaw prog Δ lvl ρ (.neu n)
          (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)
          (SortedCode.unrefine sv) c

  public inductive EvalNeuSem (prog : CProgram) (Δ : DefTable prog) :
      Nat → (Nat → SemEntry prog) →
      Neutral → (T : SemTy prog) → SemVal T → CVal → Prop where
    | var {lvl : Nat} {ρ : Nat → SemEntry prog} {vLvl : Nat} :
        vLvl < lvl →
        EvalNeuSem prog Δ lvl ρ (.var vLvl) (ρ vLvl).ty (ρ vLvl).sv
          (ρ vLvl).cval
    | defRef {lvl : Nat} {ρ : Nat → SemEntry prog} {id : Nat} {d : CDef}
        {e : SemEntry prog} :
        prog.defs[id]? = some d →
        d.piKind = .pure →
        Δ.defs id = some e →
        CEval prog [] (wrapLams d.params.length d.body) e.cval →
        EvalNeuSem prog Δ lvl ρ (.defRef id) e.ty e.sv e.cval
    | recApp {lvl : Nat} {ρ : Nat → SemEntry prog} {r : SelfRecSem prog}
        {n : Neutral} {args : List Val} {sArgs : List (SemEntry prog)}
        {ret : SortedCode prog .s0} {Tm : SemTy prog} {svm : SemVal Tm}
        {mBits : BitVec r.mTy.width.bits} {cRes : CVal}
        (hMatch : RecTelValMatch prog r.tel (semEnvVals sArgs) ret) :
        n = args.foldl Neutral.app (.defRef r.defId) →
        Δ.recHyp = some r →
        args.length = r.d.params.length →
        EvalValListSem prog Δ lvl ρ args sArgs →
        SEvalRaw prog Δ sArgs.reverse r.mTerm Tm svm (.intLit ⟨r.mTy, mBits⟩) →
        SemTyEquiv Tm (SemTy.int r.mTy) →
        SemValEquiv Tm (SemTy.int r.mTy) svm (SemVal.mkInt mBits) →
        mBits.toNat < r.curMeasure →
        CEval prog (semEnvCvals sArgs.reverse) r.d.body cRes →
        (hWit : SelfRecSem.CallOk r.mTy r.mTerm r.curMeasure
          (semEnvVals sArgs)) →
        (SemTy.ofSorted ret).toSemType.valRel cRes
          (r.callSv (semEnvVals sArgs) ret hMatch hWit) →
        EvalNeuSem prog Δ lvl ρ n (SemTy.ofSorted ret)
          (r.callSv (semEnvVals sArgs) ret hMatch hWit) cRes
    | app {lvl : Nat} {ρ : Nat → SemEntry prog} {sA sB : TySort}
        {A : SortedCode prog sA}
        {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
        {fn : Neutral} {arg : Val} {Tf Ta : SemTy prog}
        {f0 : SemVal Tf} {a0 : SemVal Ta}
        {f : SemVal (SemTy.ofSorted (SortedCode.mkPi A B))}
        {a : SemVal (SemTy.ofSorted A)} {cl : CClosure} {cA cRes : CVal} :
        EvalNeuSem prog Δ lvl ρ fn Tf f0 (.lam cl) →
        BaseValEquiv prog Tf (SemTy.ofSorted (SortedCode.mkPi A B)) f0 f →
        EvalValSemRaw prog Δ lvl ρ arg Ta a0 cA →
        SemTyEquiv Ta (SemTy.ofSorted A) →
        SemValEquiv Ta (SemTy.ofSorted A) a0 a →
        CEval prog (cA :: cl.env) cl.body cRes →
        EvalNeuSem prog Δ lvl ρ (.app fn arg) (SemTy.ofSorted (B a))
          (SortedCode.mkPi_app f a) cRes
    | appTrueIntro {lvl : Nat} {ρ : Nat → SemEntry prog} {sA sB : TySort}
        {A : SortedCode prog sA}
        {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
        {fn : Neutral} {arg : Val} {Tf Ta : SemTy prog}
        {f0 : SemVal Tf} {a0 : SemVal Ta}
        {f : SemVal (SemTy.ofSorted (SortedCode.mkPi A B))}
        {a : SemVal (SemTy.ofSorted A)} {cA : CVal} :
        EvalNeuSem prog Δ lvl ρ fn Tf f0 .trueIntro →
        BaseValEquiv prog Tf (SemTy.ofSorted (SortedCode.mkPi A B)) f0 f →
        EvalValSemRaw prog Δ lvl ρ arg Ta a0 cA →
        SemTyEquiv Ta (SemTy.ofSorted A) →
        SemValEquiv Ta (SemTy.ofSorted A) a0 a →
        (∀ x, IsPropTy (SemTy.ofSorted (B x))) →
        EvalNeuSem prog Δ lvl ρ (.app fn arg) (SemTy.ofSorted (B a))
          (SortedCode.mkPi_app f a) .trueIntro
    | primBinInt {lvl : Nat} {ρ : Nat → SemEntry prog} {op : CoreBinOp}
        {ty : IntType} {l r : Val} {lv rv res : BitVec ty.width.bits}
        {Tl Tr : SemTy prog} {sl : SemVal Tl} {sr : SemVal Tr} :
        evalPureCVal op ⟨ty, lv⟩ ⟨ty, rv⟩ = .intLit ⟨ty, res⟩ →
        EvalValSemRaw prog Δ lvl ρ l Tl sl (.intLit ⟨ty, lv⟩) →
        BaseValEquiv prog Tl (SemTy.int ty) sl (SemVal.mkInt lv) →
        EvalValSemRaw prog Δ lvl ρ r Tr sr (.intLit ⟨ty, rv⟩) →
        BaseValEquiv prog Tr (SemTy.int ty) sr (SemVal.mkInt rv) →
        EvalNeuSem prog Δ lvl ρ (.primBin op ty l r) (SemTy.int ty)
          (SemVal.mkInt res) (.intLit ⟨ty, res⟩)
    | primBinCmp {lvl : Nat} {ρ : Nat → SemEntry prog} {op : CoreBinOp}
        {ty : IntType} {l r : Val} {lv rv : BitVec ty.width.bits} {b : Bool}
        {Tl Tr : SemTy prog} {sl : SemVal Tl} {sr : SemVal Tr} :
        evalPureCVal op ⟨ty, lv⟩ ⟨ty, rv⟩ = .bool b →
        EvalValSemRaw prog Δ lvl ρ l Tl sl (.intLit ⟨ty, lv⟩) →
        BaseValEquiv prog Tl (SemTy.int ty) sl (SemVal.mkInt lv) →
        EvalValSemRaw prog Δ lvl ρ r Tr sr (.intLit ⟨ty, rv⟩) →
        BaseValEquiv prog Tr (SemTy.int ty) sr (SemVal.mkInt rv) →
        EvalNeuSem prog Δ lvl ρ (.primBin op ty l r) SemTy.bool
          (SemVal.mkBool b) (.bool b)
    | divUnchecked {lvl : Nat} {ρ : Nat → SemEntry prog} {op : CoreDivOp}
        {ty : IntType} {l r nz noOv : Val} {lv rv : BitVec ty.width.bits}
        {Tl Tr Tnz Tnov : SemTy prog} {sl : SemVal Tl} {sr : SemVal Tr}
        {snz : SemVal Tnz} {snov : SemVal Tnov}
        {nzSv : SemVal (SemTy.prop
          (SemProp.isTrue (!(IntVal.isZero ⟨ty, rv⟩))))}
        {novSv : SemVal (SemTy.prop (SemProp.isTrue
          (!IntVal.isDivOverflow ⟨ty, lv⟩ ⟨ty, rv⟩)))}
        {cNz cNov : CVal} :
        EvalValSemRaw prog Δ lvl ρ l Tl sl (.intLit ⟨ty, lv⟩) →
        BaseValEquiv prog Tl (SemTy.int ty) sl (SemVal.mkInt lv) →
        EvalValSemRaw prog Δ lvl ρ r Tr sr (.intLit ⟨ty, rv⟩) →
        BaseValEquiv prog Tr (SemTy.int ty) sr (SemVal.mkInt rv) →
        EvalValSemRaw prog Δ lvl ρ nz Tnz snz cNz →
        SemTyEquiv Tnz (SemTy.prop (SemProp.isTrue
          (!(IntVal.isZero ⟨ty, rv⟩)))) →
        SemValEquiv Tnz (SemTy.prop (SemProp.isTrue
          (!(IntVal.isZero ⟨ty, rv⟩)))) snz nzSv →
        EvalValSemRaw prog Δ lvl ρ noOv Tnov snov cNov →
        SemTyEquiv Tnov (SemTy.prop (SemProp.isTrue
          (!IntVal.isDivOverflow ⟨ty, lv⟩ ⟨ty, rv⟩))) →
        SemValEquiv Tnov (SemTy.prop (SemProp.isTrue
          (!IntVal.isDivOverflow ⟨ty, lv⟩ ⟨ty, rv⟩))) snov novSv →
        (IntVal.mk ty rv).isZero = false →
        IntVal.isDivOverflow ⟨ty, lv⟩ ⟨ty, rv⟩ = false →
        EvalNeuSem prog Δ lvl ρ (.divUnchecked op ty l r nz noOv)
          (SemTy.int ty) (SemVal.mkInt (evalBitVecDivOp op ty lv rv))
          (.intLit ⟨ty, evalBitVecDivOp op ty lv rv⟩)
    | unitRec {lvl : Nat} {ρ : Nat → SemEntry prog}
        {mEnv : List Val} {mBody : Term} {s : Neutral} {b : Val}
        {mSEnv : List (SemEntry prog)}
        {sM : TySort} {M : SemVal (SemTy.unit (prog := prog)) →
          SortedCode prog sM}
        {Ts Tb : SemTy prog} {s0 : SemVal Ts} {b0 : SemVal Tb}
        {sv : SemVal (SemTy.ofSorted (M SemVal.mkUnit))} {cB : CVal}
        {cM : (u : SemVal (SemTy.unit (prog := prog))) → (cU : CVal) →
          SemTy.unit.toSemType.valRel cU u → CVal} :
        EvalValListSem prog Δ lvl ρ mEnv mSEnv →
        (∀ u cU (hRel : SemTy.unit.toSemType.valRel cU u),
          SEval prog Δ (⟨SemTy.unit, u, cU, hRel⟩ :: mSEnv)
            mBody (SemTy.sortTy sM) (M u).pack (cM u cU hRel)) →
        EvalNeuSem prog Δ lvl ρ s Ts s0 .unit →
        BaseValEquiv prog Ts SemTy.unit s0 SemVal.mkUnit →
        EvalValSemRaw prog Δ lvl ρ b Tb b0 cB →
        SemTyEquiv Tb (SemTy.ofSorted (M SemVal.mkUnit)) →
        SemValEquiv Tb (SemTy.ofSorted (M SemVal.mkUnit)) b0 sv →
        EvalNeuSem prog Δ lvl ρ (.unitRec ⟨mEnv, mBody⟩ s b)
          (SemTy.ofSorted (M SemVal.mkUnit)) sv cB
    | boolRecTrue {lvl : Nat} {ρ : Nat → SemEntry prog}
        {mEnv tEnv : List Val} {mBody tBody : Term} {eCl : Closure}
        {s : Neutral} {mSEnv tSEnv : List (SemEntry prog)}
        {sM : TySort} {M : SemVal (SemTy.bool (prog := prog)) →
          SortedCode prog sM}
        {Ts : SemTy prog} {s0 : SemVal Ts}
        {sv : SemVal (SemTy.ofSorted (M (SemVal.mkBool true)))} {cT : CVal}
        {cM : (b : SemVal (SemTy.bool (prog := prog))) → (cB : CVal) →
          SemTy.bool.toSemType.valRel cB b → CVal} :
        EvalValListSem prog Δ lvl ρ mEnv mSEnv →
        (∀ b cB (hRel : SemTy.bool.toSemType.valRel cB b),
          SEval prog Δ (⟨SemTy.bool, b, cB, hRel⟩ :: mSEnv)
            mBody (SemTy.sortTy sM) (M b).pack (cM b cB hRel)) →
        EvalNeuSem prog Δ lvl ρ s Ts s0 (.bool true) →
        BaseValEquiv prog Ts SemTy.bool s0 (SemVal.mkBool true) →
        EvalValListSem prog Δ lvl ρ tEnv tSEnv →
        SEval prog Δ
          (⟨SemTy.prop (SemProp.isTrue true), SemVal.mkIsTrue rfl,
            .trueIntro, trivial⟩ :: tSEnv)
          tBody (SemTy.ofSorted (M (SemVal.mkBool true))) sv cT →
        EvalNeuSem prog Δ lvl ρ
          (.boolRec ⟨mEnv, mBody⟩ s ⟨tEnv, tBody⟩ eCl)
          (SemTy.ofSorted (M (SemVal.mkBool true))) sv cT
    | boolRecFalse {lvl : Nat} {ρ : Nat → SemEntry prog}
        {mEnv eEnv : List Val} {mBody eBody : Term} {tCl : Closure}
        {s : Neutral} {mSEnv eSEnv : List (SemEntry prog)}
        {sM : TySort} {M : SemVal (SemTy.bool (prog := prog)) →
          SortedCode prog sM}
        {Ts : SemTy prog} {s0 : SemVal Ts}
        {sv : SemVal (SemTy.ofSorted (M (SemVal.mkBool false)))} {cE : CVal}
        {cM : (b : SemVal (SemTy.bool (prog := prog))) → (cB : CVal) →
          SemTy.bool.toSemType.valRel cB b → CVal} :
        EvalValListSem prog Δ lvl ρ mEnv mSEnv →
        (∀ b cB (hRel : SemTy.bool.toSemType.valRel cB b),
          SEval prog Δ (⟨SemTy.bool, b, cB, hRel⟩ :: mSEnv)
            mBody (SemTy.sortTy sM) (M b).pack (cM b cB hRel)) →
        EvalNeuSem prog Δ lvl ρ s Ts s0 (.bool false) →
        BaseValEquiv prog Ts SemTy.bool s0 (SemVal.mkBool false) →
        EvalValListSem prog Δ lvl ρ eEnv eSEnv →
        SEval prog Δ
          (⟨SemTy.prop (SemProp.isTrue true), SemVal.mkIsTrue rfl,
            .trueIntro, trivial⟩ :: eSEnv)
          eBody (SemTy.ofSorted (M (SemVal.mkBool false))) sv cE →
        EvalNeuSem prog Δ lvl ρ
          (.boolRec ⟨mEnv, mBody⟩ s tCl ⟨eEnv, eBody⟩)
          (SemTy.ofSorted (M (SemVal.mkBool false))) sv cE
    | tupleProj {lvl : Nat} {ρ : Nat → SemEntry prog} {ix arity n : Nat}
        {t : Neutral} {Tp : SemTy prog} {p0 : SemVal Tp}
        {T : TupleSem} {vT : TupleTail0 prog (n + 2) T}
        {pVal : SemVal (SemTy.ofSorted (SortedCode.mkTuple n vT))}
        {cs : List CVal} {cOut : CVal}
        (hLen : cs.length = arity) (hAr : arity = n + 2)
        (hIx : ix < n + 2) :
        EvalNeuSem prog Δ lvl ρ t Tp p0 (.tupleLit cs) →
        BaseValEquiv prog Tp
          (SemTy.ofSorted (SortedCode.mkTuple n vT)) p0 pVal →
        cs[ix]? = some cOut →
        EvalNeuSem prog Δ lvl ρ (.tupleProj ix arity t)
          (SemTy.ofSorted (tupleTailProjTy vT ix hIx pVal.down.down.down))
          (tupleTailProjVal vT ix hIx pVal.down.down.down) cOut
    | baseOf {lvl : Nat} {ρ : Nat → SemEntry prog} {ty : Neutral}
        {A : Space0Ty prog} {Tt : SemTy prog} {svt : SemVal Tt}
        {cTy bc : CVal} :
        EvalNeuSem prog Δ lvl ρ ty Tt svt cTy →
        SemTyEquiv Tt (SemTy.sortTy .s0) →
        SemValEquiv Tt (SemTy.sortTy .s0) svt (SortedCode.s0 A).pack →
        baseOfCVal cTy = some bc →
        EvalNeuSem prog Δ lvl ρ (.baseOf ty) (SemTy.sortTy .s0)
          (SortedCode.s0 A).mkBaseOf.pack bc
    | predOf {lvl : Nat} {ρ : Nat → SemEntry prog} {ty : Neutral} {val : Val}
        {Tt Tv : SemTy prog} {svt : SemVal Tt} {svv : SemVal Tv}
        {A : Space0Ty prog}
        {y : SemVal (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)}
        {cTy cV cOut : CVal} :
        EvalNeuSem prog Δ lvl ρ ty Tt svt cTy →
        SemTyEquiv Tt (SemTy.sortTy .s0) →
        SemValEquiv Tt (SemTy.sortTy .s0) svt (SortedCode.s0 A).pack →
        EvalValSemRaw prog Δ lvl ρ val Tv svv cV →
        SemTyEquiv Tv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) →
        SemValEquiv Tv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) svv y →
        PredOfCVal prog cTy cV cOut →
        EvalNeuSem prog Δ lvl ρ (.predOf ty val) (SemTy.sortTy .prop)
          (SortedCode.prop ((SortedCode.s0 A).predOf y)).pack cOut
    | unrefine {lvl : Nat} {ρ : Nat → SemEntry prog} {t : Neutral}
        {A : Space0Ty prog} {Tt : SemTy prog} {t0 : SemVal Tt}
        {sv : SemVal (SemTy.ofSorted (.s0 A))} {c : CVal} :
        EvalNeuSem prog Δ lvl ρ t Tt t0 c →
        SemTyEquiv Tt (SemTy.ofSorted (.s0 A)) →
        SemValEquiv Tt (SemTy.ofSorted (.s0 A)) t0 sv →
        EvalNeuSem prog Δ lvl ρ (.unrefine t)
          (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)
          (SortedCode.unrefine sv) c
    | proofOf {lvl : Nat} {ρ : Nat → SemEntry prog} {t : Neutral}
        {A : Space0Ty prog} {Tt : SemTy prog} {t0 : SemVal Tt}
        {sv : SemVal (SemTy.ofSorted (.s0 A))} {c : CVal} :
        EvalNeuSem prog Δ lvl ρ t Tt t0 c →
        SemTyEquiv Tt (SemTy.ofSorted (.s0 A)) →
        SemValEquiv Tt (SemTy.ofSorted (.s0 A)) t0 sv →
        EvalNeuSem prog Δ lvl ρ (.proofOf t)
          (SemTy.prop ((SortedCode.s0 A).predOf (SortedCode.unrefine sv)))
          (SemVal.mkProp (SortedCode.predOf_holds_of_val sv)
            ⟨.trueIntro,
              ((SortedCode.s0 A).predOf (SortedCode.unrefine sv)).trueRel⟩)
          .trueIntro
    | lower {lvl : Nat} {ρ : Nat → SemEntry prog} {sA sO : TySort}
        {delta : Nat} {v : Neutral} {Tv : SemTy prog} {v0 : SemVal Tv}
        {A : SortedCode prog sA} {hLift : TySort.liftSort delta sA = some sO}
        {x : SemVal (SemTy.ofSorted (SortedCode.mkLift delta A hLift))}
        {cA : CVal} :
        EvalNeuSem prog Δ lvl ρ v Tv v0 (.lift cA) →
        BaseValEquiv prog Tv
          (SemTy.ofSorted (SortedCode.mkLift delta A hLift)) v0 x →
        EvalNeuSem prog Δ lvl ρ (.lower v) (SemTy.ofSorted A)
          (SortedCode.mkLift_down x) cA

  public inductive EvalValListSem (prog : CProgram) (Δ : DefTable prog) :
      Nat → (Nat → SemEntry prog) → List Val → List (SemEntry prog) →
      Prop where
    | nil {lvl : Nat} {ρ : Nat → SemEntry prog} :
        EvalValListSem prog Δ lvl ρ [] []
    | cons {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val} {vs : List Val}
        {T0 : SemTy prog} {sv0 : SemVal T0}
        {T : SemTy prog} {sv : SemVal T} {c : CVal}
        {sEnv : List (SemEntry prog)}
        (hHead : EvalValSemRaw prog Δ lvl ρ v T0 sv0 c)
        (hT : SemTyEquiv T0 T) (hV : SemValEquiv T0 T sv0 sv)
        (hRel : T.toSemType.valRel c sv)
        (hTail : EvalValListSem prog Δ lvl ρ vs sEnv) :
        EvalValListSem prog Δ lvl ρ (v :: vs) (⟨T, sv, c, hRel⟩ :: sEnv)

  public inductive EvalValTupleElems (prog : CProgram) (Δ : DefTable prog) :
      Nat → (Nat → SemEntry prog) →
      {n : Nat} → {T : TupleSem} → TupleTail0 prog n T →
      List Val → T.Carrier → List CVal → Prop where
    | last {lvl : Nat} {ρ : Nat → SemEntry prog}
        {A : SemType.{0}} {vA : BaseView0 prog A}
        {v : Val} {Tv : SemTy prog} {sv0 : SemVal Tv}
        {a : SemVal (SemTy.ofSorted (SortedCode.s0 ⟨A, .base vA⟩))}
        {ca : CVal} :
        EvalValSemRaw prog Δ lvl ρ v Tv sv0 ca →
        SemTyEquiv Tv (SemTy.ofSorted (SortedCode.s0 ⟨A, .base vA⟩)) →
        SemValEquiv Tv (SemTy.ofSorted (SortedCode.s0 ⟨A, .base vA⟩))
          sv0 a →
        EvalValTupleElems prog Δ lvl ρ (.last vA) [v] a.down.down.down [ca]
    | cons {lvl : Nat} {ρ : Nat → SemEntry prog}
        {n : Nat} {A : SemType.{0}} {vA : BaseView0 prog A}
        {R : A.Carrier → TupleSem}
        {vR : ∀ a, TupleTail0 prog (n + 1) (R a)}
        {v : Val} {vs : List Val}
        {Tv : SemTy prog} {sv0 : SemVal Tv}
        {a : SemVal (SemTy.ofSorted (SortedCode.s0 ⟨A, .base vA⟩))}
        {ca : CVal} {r : (R a.down.down.down).Carrier} {csR : List CVal} :
        EvalValSemRaw prog Δ lvl ρ v Tv sv0 ca →
        SemTyEquiv Tv (SemTy.ofSorted (SortedCode.s0 ⟨A, .base vA⟩)) →
        SemValEquiv Tv (SemTy.ofSorted (SortedCode.s0 ⟨A, .base vA⟩))
          sv0 a →
        EvalValTupleElems prog Δ lvl ρ (vR a.down.down.down) vs r csR →
        EvalValTupleElems prog Δ lvl ρ (.cons vA vR) (v :: vs)
          ⟨a.down.down.down, r⟩ (ca :: csR)
end

@[expose] public def EvalValSem (prog : CProgram) (Δ : DefTable prog)
    (lvl : Nat) (ρ : Nat → SemEntry prog) (v : Val)
    (T : SemTy prog) (sv : SemVal T) (c : CVal) : Prop :=
  ∃ (T0 : SemTy prog) (sv0 : SemVal T0),
    EvalValSemRaw prog Δ lvl ρ v T0 sv0 c ∧
    SemTyEquiv T0 T ∧ SemValEquiv T0 T sv0 sv

public theorem EvalValSem.ofRaw {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val}
    {T : SemTy prog} {sv : SemVal T} {c : CVal}
    (h : EvalValSemRaw prog Δ lvl ρ v T sv c) :
    EvalValSem prog Δ lvl ρ v T sv c :=
  ⟨T, sv, h, SemTyEquiv.refl T, SemValEquiv.refl T sv⟩

public theorem EvalValSem.cast {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val}
    {T1 T2 : SemTy prog} {sv1 : SemVal T1} {sv2 : SemVal T2} {c : CVal}
    (h : EvalValSem prog Δ lvl ρ v T1 sv1 c)
    (hT : SemTyEquiv T1 T2) (hV : SemValEquiv T1 T2 sv1 sv2) :
    EvalValSem prog Δ lvl ρ v T2 sv2 c := by
  obtain ⟨T0, sv0, hRaw, hT0, hV0⟩ := h
  exact ⟨T0, sv0, hRaw, SemTyEquiv.trans hT0 hT,
    SemValEquiv.trans hT0 hT hV0 hV⟩

public theorem EvalValSem.ofProp {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val} {p : SemProp}
    {sv : SemVal (SemTy.prop p)} {c : CVal}
    (hEv : ∀ {lvl' : Nat} {ρ' : Nat → SemEntry prog},
      AssignExt lvl ρ lvl' ρ' → EvalVal prog (fun i => (ρ' i).cval) v c)
    (hRel : p.valRel c) :
    EvalValSem prog Δ lvl ρ v (SemTy.prop p) sv c :=
  EvalValSem.ofRaw (.ofProp hEv hRel)

public theorem EvalValListSem.consSem {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val} {vs : List Val}
    {T : SemTy prog} {sv : SemVal T} {c : CVal}
    {sEnv : List (SemEntry prog)}
    (hHead : EvalValSem prog Δ lvl ρ v T sv c)
    (hRel : T.toSemType.valRel c sv)
    (hTail : EvalValListSem prog Δ lvl ρ vs sEnv) :
    EvalValListSem prog Δ lvl ρ (v :: vs) (⟨T, sv, c, hRel⟩ :: sEnv) := by
  obtain ⟨_, _, hRaw, hT, hV⟩ := hHead
  exact .cons hRaw hT hV hRel hTail

public inductive EvalTySem (prog : CProgram) (Δ : DefTable prog)
    (lvl : Nat) (ρ : Nat → SemEntry prog) : Val → SemTy prog → Prop where
  | sort {v : Val} {s : TySort} {q : SemVal (SemTy.sortTy s)} {c : CVal}
      {T : SemTy prog} :
      EvalValSem prog Δ lvl ρ v (SemTy.sortTy s) q c →
      SemTyEquiv (SemTy.ofSorted (SortedCode.unpack s q)) T →
      EvalTySem prog Δ lvl ρ v T
  | space2 : EvalTySem prog Δ lvl ρ (.space 2) SemTy.space2

public theorem EvalTySem.cast {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val} {T1 T2 : SemTy prog}
    (h : EvalTySem prog Δ lvl ρ v T1) (hEq : SemTyEquiv T1 T2) :
    EvalTySem prog Δ lvl ρ v T2 := by
  cases h with
  | sort hV hS => exact .sort hV (SemTyEquiv.trans hS hEq)
  | space2 =>
    cases T2 with
    | code _ => exact False.elim hEq
    | space2 => exact .space2

public theorem foldl_app_head_or_app :
    ∀ (args : List Val) (h : Neutral),
      args.foldl Neutral.app h = h ∨
      ∃ f a, args.foldl Neutral.app h = .app f a
  | [], _ => Or.inl rfl
  | a :: as, h => by
    rcases foldl_app_head_or_app as (.app h a) with hEq | hApp
    · exact Or.inr ⟨h, a, hEq⟩
    · exact Or.inr hApp

public theorem foldl_app_head_ne {n : Neutral} {args : List Val} {id : Nat}
    (hEq : n = args.foldl Neutral.app (.defRef id))
    (hNot : ∀ f a, n ≠ .app f a) (hNotDef : n ≠ .defRef id) : False := by
  rcases foldl_app_head_or_app args (.defRef id) with h0 | ⟨f, a, h0⟩
  · exact hNotDef (hEq.trans h0)
  · exact hNot f a (hEq.trans h0)

private theorem evalNeu_foldl_app_wrapLams {prog : CProgram} {γ : Nat → CVal} :
    ∀ {n : Neutral} {remArgs : List Val} {remCArgs accCEnv : List CVal}
      {body : Term} {cOut cFn : CVal},
      (match remCArgs with
        | [] => cFn = cOut
        | _ :: rest => cFn = .lam ⟨accCEnv, wrapLams rest.length body⟩) →
      EvalNeu prog γ n cFn →
      EvalValList prog γ remArgs remCArgs →
      CEval prog (remCArgs.reverse ++ accCEnv) body cOut →
      EvalNeu prog γ (remArgs.foldl Neutral.app n) cOut
  | n, [], _, _, _, _, cFn, hCFn, hNeu, .nil, _ => by
    simp only at hCFn
    subst hCFn
    exact hNeu
  | n, a :: as, remCArgs, accCEnv, body, cOut, cFn, hCFn, hNeu, hArgs,
      hBody => by
    cases hArgs with
    | @cons _ _ ca cas ha hRest =>
      simp only at hCFn
      subst hCFn
      have hBody' :
          CEval prog (cas.reverse ++ (ca :: accCEnv)) body cOut := by
        simpa [List.reverse_cons, List.append_assoc] using hBody
      cases cas with
      | nil =>
        simp only [List.reverse_nil, List.nil_append] at hBody' ⊢
        let cl0 : CClosure := ⟨accCEnv, wrapLams 0 body⟩
        have hCEv0 : CEval prog (ca :: cl0.env) cl0.body cOut := by
          simpa [cl0, CClosure.env_mk, CClosure.body_mk, wrapLams] using hBody'
        have hApp : EvalNeu prog γ (.app n a) cOut :=
          @EvalNeu.app prog γ n a cl0 ca cOut hNeu ha hCEv0
        exact evalNeu_foldl_app_wrapLams (n := .app n a) rfl hApp hRest hBody'
      | cons cb cas' =>
        let cl1 : CClosure := ⟨accCEnv, wrapLams (cb :: cas').length body⟩
        have hLam :
            CEval prog (ca :: cl1.env) cl1.body
              (.lam ⟨ca :: accCEnv, wrapLams cas'.length body⟩) := by
          simpa [cl1, CClosure.env_mk, CClosure.body_mk, wrapLams] using
            CEval.lam (prog := prog) (ca :: accCEnv) (wrapLams cas'.length body)
        have hApp : EvalNeu prog γ (.app n a)
            (.lam ⟨ca :: accCEnv, wrapLams cas'.length body⟩) :=
          @EvalNeu.app prog γ n a cl1 ca
            (.lam ⟨ca :: accCEnv, wrapLams cas'.length body⟩)
            hNeu ha hLam
        exact evalNeu_foldl_app_wrapLams (n := .app n a) rfl hApp hRest hBody'

private theorem evalNeuSem_applySemList {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} :
    ∀ {n : Neutral} {argVals : List Val} {sArgs : List (SemEntry prog)}
      {Tf : SemTy prog} {f0 : SemVal Tf} {cFn : CVal}
      {TOut : SemTy prog} {svOut : SemVal TOut} {cOut : CVal},
      EvalNeuSem prog Δ lvl ρ n Tf f0 cFn →
      EvalValListSem prog Δ lvl ρ argVals sArgs →
      ApplySemList prog Tf f0 cFn sArgs TOut svOut cOut →
      EvalNeuSem prog Δ lvl ρ (argVals.foldl Neutral.app n) TOut svOut cOut
  | _, [], [], _, _, _, _, _, _, hNeu, .nil, .nil _ _ => hNeu
  | n, a :: _, _ :: _, _, _, _, _, _, _, hNeu,
      .cons hHead hT hV _ hTail,
      .cons hBf hTa hVa hBody hRest =>
    evalNeuSem_applySemList (n := n.app a)
      (.app hNeu hBf hHead (SemTyEquiv.trans hT hTa)
        (SemValEquiv.trans hT hTa hV hVa) hBody)
      hTail hRest

private theorem applyArgVals_neu_foldl {fuel : Nat} {prog : CProgram} :
    ∀ {n : Neutral} {args : List Val} {vOut : Val},
      stripUnrefineNeu n = n →
      applyArgVals fuel prog (.neu n) args = .ok vOut →
      vOut = .neu (args.foldl Neutral.app n)
  | n, [], _, _, hApp => by
    unfold applyArgVals at hApp
    simp only [Except.ok.injEq] at hApp
    exact hApp.symm
  | n, a :: as, vOut, hStrip, hApp => by
    unfold applyArgVals at hApp
    have hStep :
        applyVal fuel prog (.neu n) a = .ok (.neu (.app n a)) := by
      unfold applyVal
      simp [unrefineForConv, hStrip]
    rw [hStep] at hApp
    exact applyArgVals_neu_foldl (n := .app n a) rfl hApp

private theorem applyArgVals_applySemList_sound_sem {fuel : Nat}
    {prog : CProgram} {Δ : DefTable prog} {lvl : Nat}
    {ρ : Nat → SemEntry prog} :
    ∀ {n : Neutral} {argVals : List Val} {sArgs : List (SemEntry prog)}
      {Tf : SemTy prog} {f0 : SemVal Tf} {cFn : CVal}
      {TOut : SemTy prog} {svOut : SemVal TOut} {cOut : CVal} {vOut : Val},
      stripUnrefineNeu n = n →
      EvalNeuSem prog Δ lvl ρ n Tf f0 cFn →
      EvalValListSem prog Δ lvl ρ argVals sArgs →
      ApplySemList prog Tf f0 cFn sArgs TOut svOut cOut →
      applyArgVals fuel prog (.neu n) argVals = .ok vOut →
      EvalValSem prog Δ lvl ρ vOut TOut svOut cOut
  | n, [], [], _, _, _, _, _, _, vOut, _, hNeu, .nil, .nil _ _, hApp => by
    unfold applyArgVals at hApp
    simp only [Except.ok.injEq] at hApp
    subst hApp
    exact EvalValSem.ofRaw (.neu hNeu)
  | n, a :: as, eA :: rest, _, _, _, _, _, _, vOut, hStrip, hNeu,
      .cons hHead hT hV _ hTail,
      .cons hBf hTa hVa hBody hRest, hApp => by
    unfold applyArgVals at hApp
    have hStep :
        applyVal fuel prog (.neu n) a = .ok (.neu (.app n a)) := by
      unfold applyVal
      simp [unrefineForConv, hStrip]
    rw [hStep] at hApp
    exact applyArgVals_applySemList_sound_sem (n := .app n a) rfl
      (.app hNeu hBf hHead (SemTyEquiv.trans hT hTa)
        (SemValEquiv.trans hT hTa hV hVa) hBody)
      hTail hRest hApp

private theorem list_sizeOf_pos {α : Type _} [SizeOf α] (xs : List α) :
    1 ≤ sizeOf xs := by
  cases xs <;> simp +arith

private theorem neutral_sizeOf_pos (n : Neutral) : 1 ≤ sizeOf n := by
  cases n <;> simp +arith

private theorem sizeOf_foldl_app_eq (args : List Val) :
    ∀ (init : Neutral),
      sizeOf (args.foldl Neutral.app init) =
        sizeOf init + (sizeOf args - 1) := by
  induction args with
  | nil => intro init; simp +arith
  | cons a as ih =>
    intro init
    have hPos := list_sizeOf_pos as
    rw [List.foldl_cons, ih (.app init a)]
    simp +arith
    omega

public theorem sizeOf_foldl_app_gt_list (args : List Val) (init : Neutral) :
    sizeOf args - 1 < sizeOf (args.foldl Neutral.app init) := by
  rw [sizeOf_foldl_app_eq]
  have hPos := neutral_sizeOf_pos init
  omega

public theorem val_lt_list_sub_one (v : Val) (vs : List Val) :
    sizeOf v < sizeOf (v :: vs) - 1 := by
  have hPos := list_sizeOf_pos vs
  simp +arith
  omega

public theorem list_sub_one_lt_cons (v : Val) (vs : List Val) :
    sizeOf vs - 1 < sizeOf (v :: vs) - 1 := by
  have hPos := list_sizeOf_pos vs
  simp +arith
  omega

mutual
  private theorem EvalValSemRaw.toEvalVal_aux {prog : CProgram}
      {Δ : DefTable prog} {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val}
      {T : SemTy prog} {sv : SemVal T} {c : CVal}
      (h : EvalValSemRaw prog Δ lvl ρ v T sv c) :
      EvalVal prog (fun i => (ρ i).cval) v c ∧ T.toSemType.valRel c sv := by
    cases h with
    | ofProp hEv hRel => exact ⟨hEv (AssignExt.refl _ _), hRel⟩
    | space0 => exact ⟨.space 0, trivial⟩
    | space1 => exact ⟨.space 1, trivial⟩
    | prop => exact ⟨.prop, trivial⟩
    | propTrue => exact ⟨.propTrue, ⟨.propTrue, fun _ => trivial⟩⟩
    | intTy ty =>
      exact ⟨.intTy ty, space0_valRel_intro ⟨_, rfl⟩ (fun _ cv _ =>
        ⟨.propTrue, .intTy _ cv, fun _ => trivial⟩)⟩
    | unitTy =>
      exact ⟨.unitTy, space0_valRel_intro ⟨_, rfl⟩ (fun _ cv _ =>
        ⟨.propTrue, .unitTy cv, fun _ => trivial⟩)⟩
    | boolTy =>
      exact ⟨.boolTy, space0_valRel_intro ⟨_, rfl⟩ (fun _ cv _ =>
        ⟨.propTrue, .boolTy cv, fun _ => trivial⟩)⟩
    | neverTy =>
      exact ⟨.neverTy, space0_valRel_intro ⟨_, rfl⟩ (fun _ cv _ =>
        ⟨.propTrue, .neverTy cv, fun _ => trivial⟩)⟩
    | unitLit => exact ⟨.unitLit, rfl⟩
    | boolLit b => exact ⟨.boolLit b, rfl⟩
    | intLit v => exact ⟨.intLit v, rfl⟩
    | trueIntro => exact ⟨.trueIntro, trivial⟩
    | isTrue hC hTc hVc =>
      obtain ⟨hEvC, hRelC⟩ := hC.toEvalVal_aux
      have hEq : _ = CVal.bool _ := (SemValEquiv.valRelIff hTc hVc _).mp hRelC
      cases hEq
      exact ⟨.isTrue hEvC, ⟨.isTrue _, fun h => by cases h⟩⟩
    | propAndTrueLeft hL hTl hVl hEnv _ hLp hS hProp =>
      obtain ⟨hEvL, _⟩ := hL.toEvalVal_aux
      obtain ⟨hEvEnv, _⟩ := hEnv.toEvalValList_aux
      have hRelR := hS.toRel
      refine ⟨.propAndTrueLeft hProp hEvL hEvEnv hS.toCEval,
        ⟨hRelR.1, fun hEq => ⟨_, hRelR.2 hEq⟩⟩⟩
    | propAndVar1True hEqQ hL hTl hVl hNe hProp hQ _ =>
      obtain ⟨hEvL, _⟩ := hL.toEvalVal_aux
      obtain ⟨hEvQ, _⟩ := hQ.toEvalVal_aux
      rw [hEqQ] at hEvQ
      exact ⟨.propAndVar1True hProp hEvL hNe hEvQ,
        ⟨hProp, fun hEq => False.elim (hNe hEq)⟩⟩
    | propAndVar1 hNeQ hL hTl hVl hNe hQ _ =>
      obtain ⟨hEvL, _⟩ := hL.toEvalVal_aux
      obtain ⟨hEvQ, _⟩ := hQ.toEvalVal_aux
      exact ⟨.propAndVar1 hEvL hNe hEvQ hNeQ,
        ⟨.propAnd _ _, fun hEq => by cases hEq⟩⟩
    | propAnd hL _ _ hNe hNot hEnv _ =>
      obtain ⟨hEvL, _⟩ := hL.toEvalVal_aux
      obtain ⟨hEvEnv, _⟩ := hEnv.toEvalValList_aux
      exact ⟨.propAnd hEvL hNe hNot hEvEnv,
        ⟨.propAnd _ _, fun hEq => by cases hEq⟩⟩
    | @pi sA sB _ _ _ _ _ _ _ _ A _ _ hD _ _ hEnv _ =>
      obtain ⟨hEvD, _⟩ := hD.toEvalVal_aux
      obtain ⟨hEvEnv, _⟩ := hEnv.toEvalValList_aux
      refine ⟨.pi hEvD hEvEnv, ?_⟩
      cases sB with
      | prop => exact ⟨.pi _ _ _, fun h => by cases h⟩
      | s0 =>
        cases sA with
        | prop | s0 =>
          cases A
          refine space0_valRel_intro ⟨_, rfl⟩ (fun _ cv _ =>
            ⟨.propTrue, .pi _ _ _ cv, fun _ => ?_⟩)
          simp [Space0Ty.predFn, TyView0.predFn, SemProp.propTrue]
        | s1 | s2 => trivial
      | s1 | s2 => cases sA <;> trivial
    | lam hEnv hBody =>
      rename_i sA sB _ _ _ A B f _
      obtain ⟨hEvEnv, _⟩ := hEnv.toEvalValList_aux
      refine ⟨.lam hEvEnv, (SortedCode.mkPi_valRel _ f).mpr
        (Or.inr ⟨{ env := semEnvCvals _, body := _ }, rfl,
          fun a cA hRel => ?_⟩)⟩
      rw [CClosure.env_mk, CClosure.body_mk]
      exact ⟨_, (hBody a cA hRel).toCEval, (hBody a cA hRel).toRel⟩
    | tupleTy hEnv hTail =>
      rename_i f1 f2 rest _ sEnv _ vT _
      obtain ⟨hEvEnv, _⟩ := hEnv.toEvalValList_aux
      refine ⟨.tupleTy hEvEnv,
        space0_valRel_intro ⟨_, rfl⟩ (fun x cv hRel => ?_)⟩
      obtain ⟨cs, _, rfl, hList⟩ := hRel
      obtain ⟨cPred, hPT, _, hImpl⟩ :=
        hTail.toPredOfTupleCVal (prefixCs := []) hList
      have hLen : cs.length = (f1 :: f2 :: rest).length := by
        simpa using TupleTail0.listRel_length vT hList
      simp only [List.nil_append] at hPT
      have hPT' : PredOfTupleCVal prog (semEnvCvals sEnv) (f1 :: f2 :: rest) 0
          (f1 :: f2 :: rest).length (.tupleLit cs) cPred := by
        simpa [hLen] using hPT
      exact ⟨cPred, .tupleFull hPT', hImpl⟩
    | tupleTyBase hEnv _ =>
      obtain ⟨hEvEnv, _⟩ := hEnv.toEvalValList_aux
      refine ⟨.tupleTy hEvEnv, space0_valRel_intro ⟨_, rfl⟩ (fun _ cv _ =>
        ⟨.propTrue, .tupleBase _ _ cv, fun _ => ?_⟩)⟩
      simp [Space0Ty.predFn, TyView0.predFn, SemProp.propTrue]
    | @tupleLit _ _ _ A _ vT x cs yBase hTyEq hValEq hElems hPred =>
      obtain ⟨hEvList, hList, hLen⟩ := hElems.toListRel_aux
      have hBaseRel :
          (SemTy.ofSorted (SortedCode.mkTuple _ vT)).toSemType.valRel
            (.tupleLit cs) ⟨⟨⟨x⟩⟩⟩ :=
        ⟨cs, by omega, rfl, hList⟩
      have h1 :=
        (SemValEquiv.valRelIff hTyEq hValEq (.tupleLit cs)).mpr hBaseRel
      rw [← SortedCode.unrefine_mkRefineMk (SortedCode.s0 A) yBase hPred]
        at h1
      exact ⟨.tupleLit hEvList, (SortedCode.unrefine_valRel _ _).mp h1⟩
    | refineTy hTy hTt hVt hEnv hPred =>
      rename_i _ _ pBody sEnv A P _ _ _ _
      obtain ⟨hEvTy, hRelTy0⟩ := hTy.toEvalVal_aux
      obtain ⟨hEvEnv, _⟩ := hEnv.toEvalValList_aux
      have hRelTy := (SemValEquiv.valRelIff hTt hVt _).mp hRelTy0
      refine ⟨.refineTy hEvTy hEvEnv,
        mkRefine_valRel (c := _) hRelTy.1 (fun x cv hx => ?_)⟩
      obtain ⟨cPLeft, hPLeft, hImplLeft⟩ := space0_valRel_elim hRelTy hx
      by_cases hTrue : cPLeft = .propTrue
      · subst hTrue
        have hHoldA : (A.predFn x).holds := hImplLeft rfl
        let a : SemVal (SemTy.ofSorted (SortedCode.s0 A)) :=
          SortedCode.mkRefineMk (SortedCode.s0 A) ⟨⟨⟨x⟩⟩⟩ hHoldA
        have hRelA :
            (SemTy.ofSorted (SortedCode.s0 A)).toSemType.valRel cv a :=
          (SortedCode.unrefine_valRel cv a).mp
            ((SortedCode.unrefine_mkRefineMk (SortedCode.s0 A)
              ⟨⟨⟨x⟩⟩⟩ hHoldA).symm ▸ hx)
        let eA : SemEntry prog :=
          ⟨SemTy.ofSorted (SortedCode.s0 A), a, cv, hRelA⟩
        let eTrue : SemEntry prog :=
          ⟨SemTy.prop (SemProp.isTrue true), SemVal.mkIsTrue rfl,
            .trueIntro, trivial⟩
        let eBase : SemEntry prog :=
          ⟨SemTy.ofSorted (SortedCode.s0 A).mkBaseOf, ⟨⟨⟨x⟩⟩⟩, cv,
            hx⟩
        obtain ⟨Tp', svp', hRawP, hTp', hVp'⟩ := hPred a cv hRelA
        obtain ⟨cRight, hSh, hRelRight⟩ :=
          (SEvalRaw.toRel_and_rename hRawP).2 (shiftRen 2 1)
            (eA :: eTrue :: eBase :: sEnv)
            (EnvRen.shift [eA] [eTrue, eBase] sEnv)
        have hRelRight' := (SemValEquiv.valRelIff hTp' hVp' _).mp hRelRight
        have hCEvRight : CEval prog
            (cv :: .trueIntro :: cv :: semEnvCvals sEnv)
            (shiftTerm 2 1 pBody) cRight := by
          rw [← renameTerm_shiftRen]
          simpa [semEnvCvals, eA, eTrue, eBase] using hSh.toCEval
        have hLet : CEval prog (.trueIntro :: cv ::
            ({ env := semEnvCvals sEnv, body := pBody } : CClosure).env)
            (.letIn .zero .propTrue (.refineMk (.var 1) (.var 0))
              (shiftTerm 2 1
                ({ env := semEnvCvals sEnv, body := pBody } : CClosure).body))
            cRight := by
          simpa [CClosure.env_mk, CClosure.body_mk] using
            CEval.letIn (.refineMk (.var rfl)) hCEvRight
        exact ⟨cRight, .refineTrue hRelRight'.1 hPLeft hLet,
          fun hCR => ⟨hHoldA, hRelRight'.2 hCR⟩⟩
      · exact ⟨_, .refineAnd (pCl := ⟨semEnvCvals sEnv, pBody⟩)
          hPLeft hTrue,
          fun h => by cases h⟩
    | refineMk hV hTv hVv hPred =>
      obtain ⟨hEvV, hRelV0⟩ := hV.toEvalVal_aux
      have hRelV := (SemValEquiv.valRelIff hTv hVv _).mp hRelV0
      rw [← SortedCode.unrefine_mkRefineMk (SortedCode.s0 _) _ hPred] at hRelV
      exact ⟨.refineMk hEvV, (SortedCode.unrefine_valRel _ _).mp hRelV⟩
    | liftTy hTy hTt hVt =>
      rename_i sA sO delta _ _ _ _ A hLift
      obtain ⟨hEvTy, _⟩ := hTy.toEvalVal_aux
      refine ⟨.liftTy hEvTy, ?_⟩
      cases sO with
      | prop =>
        cases sA <;> rcases delta with _ | _ | _ | _ <;>
          simp [TySort.liftSort] at hLift
      | s0 =>
        cases sA with
        | s0 =>
          rcases delta with _ | _ | _ | _ <;> simp [TySort.liftSort] at hLift
          cases A
          refine space0_valRel_intro ⟨_, rfl⟩ (fun _ cv _ =>
            ⟨.propTrue, .liftTy 0 _ cv, fun _ => ?_⟩)
          simp [Space0Ty.predFn, TyView0.predFn, SemProp.propTrue]
        | prop | s1 | s2 =>
          rcases delta with _ | _ | _ | _ <;> simp [TySort.liftSort] at hLift
      | s1 | s2 => trivial
    | lift hV hTv hVv =>
      rename_i sA sO delta _ _ _ _ A hLift a
      obtain ⟨hEvV, hRelV0⟩ := hV.toEvalVal_aux
      refine ⟨.lift hEvV, (SortedCode.mkLift_valRel _ _).mpr ?_⟩
      rw [SortedCode.mkLift_down_up delta hLift a]
      exact ⟨_, rfl, (SemValEquiv.valRelIff hTv hVv _).mp hRelV0⟩
    | neu hN =>
      obtain ⟨hEvN, hRelN⟩ := hN.toEvalNeu_aux
      exact ⟨.neu hEvN, hRelN⟩
    | unrefineNeu hN hT hV =>
      obtain ⟨hEvN, hRelN⟩ := hN.toEvalNeu_aux
      have hRel := (SemValEquiv.valRelIff hT hV _).mp hRelN
      exact ⟨.neu hEvN, (SortedCode.unrefine_valRel _ _).mpr hRel⟩
  termination_by sizeOf v
  decreasing_by
    all_goals first
      | decreasing_trivial
      | (simp +arith at *; omega)

  private theorem EvalNeuSem.toEvalNeu_aux {prog : CProgram}
      {Δ : DefTable prog} {lvl : Nat} {ρ : Nat → SemEntry prog}
      {n : Neutral}
      {T : SemTy prog} {sv : SemVal T} {c : CVal}
      (h : EvalNeuSem prog Δ lvl ρ n T sv c) :
      EvalNeu prog (fun i => (ρ i).cval) n c ∧ T.toSemType.valRel c sv := by
    match h with
    | @EvalNeuSem.var _ _ _ ρ vLvl _ => exact ⟨.var vLvl, (ρ vLvl).rel⟩
    | @EvalNeuSem.defRef _ _ _ _ _ _ e hDef hPure _ hBody =>
      exact ⟨.defRef hDef hPure hBody, e.rel⟩
    | @EvalNeuSem.app _ _ _ _ _ _ A B _ _ _ _ _ _ f a cl cA cRes
        hFn hBf hArg hTa hVa hBody =>
      obtain ⟨hEvFn, hRelFn0⟩ := hFn.toEvalNeu_aux
      obtain ⟨hEvArg, hRelArg0⟩ := hArg.toEvalVal_aux
      have hRelFn := hBf.valRel hRelFn0
      have hRelA := (SemValEquiv.valRelIff hTa hVa _).mp hRelArg0
      obtain ⟨_, hClEq⟩ | ⟨cl', hClEq, hCl⟩ :=
        (SortedCode.mkPi_valRel _ f).mp hRelFn
      · cases hClEq
      · cases hClEq
        obtain ⟨cRes', hEv', hRel'⟩ := hCl a cA hRelA
        have hEq := CEval_det hBody hEv'
        subst hEq
        exact ⟨.app hEvFn hEvArg hBody, hRel'⟩
    | @EvalNeuSem.appTrueIntro _ _ _ _ _ _ A B _ _ _ _ _ _ f a _ _ _ _
        _ _ hProp =>
      rename_i hFn _ _ _ _
      obtain ⟨hEvFn, _⟩ := hFn.toEvalNeu_aux
      obtain ⟨p, hp⟩ := hProp a
      exact ⟨.appTrueIntro hEvFn,
        (SemValEquiv.valRelIff hp (hp.transport_spec _) .trueIntro).mpr
          p.trueRel⟩
    | @EvalNeuSem.primBinInt _ _ _ _ op ty l r lv rv res _ _ _ _ hOp
        hL hBl hR hBr =>
      obtain ⟨hEvL, hRelL⟩ := hL.toEvalVal_aux
      obtain ⟨hEvR, hRelR⟩ := hR.toEvalVal_aux
      have hEqL : _ = CVal.intLit ⟨ty, lv⟩ := hBl.valRel hRelL
      have hEqR : _ = CVal.intLit ⟨ty, rv⟩ := hBr.valRel hRelR
      cases hEqL; cases hEqR
      exact ⟨hOp ▸ EvalNeu.primBin rfl rfl hEvL hEvR, rfl⟩
    | @EvalNeuSem.primBinCmp _ _ _ _ op ty l r lv rv b _ _ _ _ hOp
        hL hBl hR hBr =>
      obtain ⟨hEvL, hRelL⟩ := hL.toEvalVal_aux
      obtain ⟨hEvR, hRelR⟩ := hR.toEvalVal_aux
      have hEqL : _ = CVal.intLit ⟨ty, lv⟩ := hBl.valRel hRelL
      have hEqR : _ = CVal.intLit ⟨ty, rv⟩ := hBr.valRel hRelR
      cases hEqL; cases hEqR
      exact ⟨hOp ▸ EvalNeu.primBin rfl rfl hEvL hEvR, rfl⟩
    | .divUnchecked (op := op) (ty := ty) (lv := lv) (rv := rv)
        hL hBl hR hBr _ _ _ _ _ _ hZ hOv =>
      obtain ⟨hEvL, hRelL⟩ := hL.toEvalVal_aux
      obtain ⟨hEvR, hRelR⟩ := hR.toEvalVal_aux
      have hEqL : _ = CVal.intLit ⟨ty, lv⟩ := hBl.valRel hRelL
      have hEqR : _ = CVal.intLit ⟨ty, rv⟩ := hBr.valRel hRelR
      cases hEqL; cases hEqR
      exact ⟨.divUnchecked rfl rfl hZ hOv
        (evalCoreDivOp_eq_some op lv rv) hEvL hEvR, rfl⟩
    | .unitRec _ _ hS _ hB hTb hVb =>
      obtain ⟨hEvS, _⟩ := hS.toEvalNeu_aux
      obtain ⟨hEvB, hRelB⟩ := hB.toEvalVal_aux
      exact ⟨.unitRec hEvS hEvB,
        (SemValEquiv.valRelIff hTb hVb _).mp hRelB⟩
    | .boolRecTrue _ _ hS _ hEnv hT =>
      obtain ⟨hEvS, _⟩ := hS.toEvalNeu_aux
      obtain ⟨hEvEnv, _⟩ := hEnv.toEvalValList_aux
      exact ⟨.boolRecTrue hEvS hEvEnv hT.toCEval, hT.toRel⟩
    | .boolRecFalse _ _ hS _ hEnv hE =>
      obtain ⟨hEvS, _⟩ := hS.toEvalNeu_aux
      obtain ⟨hEvEnv, _⟩ := hEnv.toEvalValList_aux
      exact ⟨.boolRecFalse hEvS hEvEnv hE.toCEval, hE.toRel⟩
    | .tupleProj hLen _ hIx hP hBp hGet =>
      obtain ⟨hEvP, hRelP0⟩ := hP.toEvalNeu_aux
      exact ⟨.tupleProj hEvP hLen hGet,
        SEvalRaw.toRel_of_tupleProj hIx (hBp.valRel hRelP0) hGet⟩
    | .baseOf hTy _ _ hBase =>
      obtain ⟨hEvTy, _⟩ := hTy.toEvalNeu_aux
      exact ⟨.baseOf hEvTy hBase,
        space0_valRel_intro ⟨_, baseOfCVal_idem hBase⟩ (fun _ cv _ =>
          ⟨.propTrue, PredOfCVal.of_baseOfCVal cv hBase,
            fun _ => trivial⟩)⟩
    | .predOf hTy hTt hVt hV hTv hVv hP =>
      obtain ⟨hEvTy, hRelTy0⟩ := hTy.toEvalNeu_aux
      obtain ⟨hEvV, hRelV0⟩ := hV.toEvalVal_aux
      have hRelTy := (SemValEquiv.valRelIff hTt hVt _).mp hRelTy0
      have hRelV := (SemValEquiv.valRelIff hTv hVv _).mp hRelV0
      refine ⟨.predOf hEvTy hEvV hP, predOfCVal_isProp hP, fun hEq => ?_⟩
      obtain ⟨cPred, hPC, hImpl⟩ := space0_valRel_elim hRelTy hRelV
      exact hImpl ((PredOfCVal_det hP hPC).symm.trans hEq)
    | .unrefine hT hTt hVt =>
      obtain ⟨hEvT, hRelT0⟩ := hT.toEvalNeu_aux
      have hRelT := (SemValEquiv.valRelIff hTt hVt _).mp hRelT0
      exact ⟨.unrefine hEvT, (SortedCode.unrefine_valRel _ _).mpr hRelT⟩
    | .proofOf _ _ _ => exact ⟨.proofOf _, SemProp.trueRel _⟩
    | .lower hV hBv =>
      obtain ⟨hEvV, hRelV0⟩ := hV.toEvalNeu_aux
      have hRelV := hBv.valRel hRelV0
      obtain ⟨inner, hEq, hRelIn⟩ := (SortedCode.mkLift_valRel _ _).mp hRelV
      cases hEq
      exact ⟨.lower hEvV, hRelIn⟩
    | @EvalNeuSem.recApp _ _ _ _ r _ args sArgs _ _ _ _ cRes hMatch
        hEq _ hLen hArgs _ _ _ _ hCEv _ hRel =>
      have hRecSz : sizeOf args - 1 < sizeOf n := by
        rw [hEq]; exact sizeOf_foldl_app_gt_list _ _
      subst hEq
      obtain ⟨hEvArgs, hLenS⟩ := hArgs.toEvalValList_aux
      have hLenC : (semEnvCvals sArgs).length = r.d.params.length := by
        simp [semEnvCvals, hLenS, hLen]
      have hCEv' : CEval prog ((semEnvCvals sArgs).reverse ++ [])
          r.d.body cRes := by
        simpa [semEnvCvals, List.map_reverse] using hCEv
      have hNeu : EvalNeu prog (fun i => (ρ i).cval)
          (args.foldl Neutral.app (.defRef r.defId)) cRes := by
        cases hCA : semEnvCvals sArgs with
        | nil =>
          rw [hCA] at hLenC hCEv' hEvArgs
          simp only [List.length_nil] at hLenC
          have hWrap :
              CEval prog [] (wrapLams r.d.params.length r.d.body) cRes := by
            rw [← hLenC]
            simpa [wrapLams, List.reverse_nil, List.nil_append] using hCEv'
          have hBase : EvalNeu prog (fun i => (ρ i).cval)
              (.defRef r.defId) cRes :=
            .defRef r.hDef r.hPure hWrap
          cases hEvArgs
          exact hBase
        | cons ca cas =>
          rw [hCA] at hLenC hCEv' hEvArgs
          have hWrap :
              CEval prog [] (wrapLams r.d.params.length r.d.body)
                (.lam ⟨[], wrapLams cas.length r.d.body⟩) := by
            rw [← hLenC]
            simpa [wrapLams] using
              CEval.lam (prog := prog) ([] : List CVal)
                (wrapLams cas.length r.d.body)
          have hBase :
              EvalNeu prog (fun i => (ρ i).cval) (.defRef r.defId)
                (.lam ⟨[], wrapLams cas.length r.d.body⟩) :=
            .defRef r.hDef r.hPure hWrap
          exact evalNeu_foldl_app_wrapLams rfl hBase hEvArgs hCEv'
      exact ⟨hNeu, hRel⟩
  termination_by sizeOf n
  decreasing_by
    all_goals first
      | decreasing_trivial
      | exact hRecSz
      | (simp +arith at *; omega)

  private theorem EvalValListSem.toEvalValList_aux {prog : CProgram}
      {Δ : DefTable prog} {lvl : Nat} {ρ : Nat → SemEntry prog}
      {vs : List Val} {sEnv : List (SemEntry prog)}
      (h : EvalValListSem prog Δ lvl ρ vs sEnv) :
      EvalValList prog (fun i => (ρ i).cval) vs (semEnvCvals sEnv) ∧
        sEnv.length = vs.length := by
    match h with
    | .nil => exact ⟨.nil, rfl⟩
    | .cons hHead _ _ _ hTail =>
      obtain ⟨hEvH, _⟩ := hHead.toEvalVal_aux
      obtain ⟨hEvT, hLen⟩ := hTail.toEvalValList_aux
      exact ⟨.cons hEvH hEvT, by simp [hLen]⟩
  termination_by sizeOf vs - 1
  decreasing_by
    all_goals first
      | exact val_lt_list_sub_one _ _
      | exact list_sub_one_lt_cons _ _

  private theorem EvalValTupleElems.toListRel_aux {prog : CProgram}
      {Δ : DefTable prog} {lvl : Nat} {ρ : Nat → SemEntry prog}
      {n : Nat} {T : TupleSem} {vT : TupleTail0 prog n T}
      {es : List Val} {x : T.Carrier} {cs : List CVal}
      (h : EvalValTupleElems prog Δ lvl ρ vT es x cs) :
      EvalValList prog (fun i => (ρ i).cval) es cs ∧
        T.listRel cs x ∧ cs.length = n := by
    match h with
    | .last hE hTe hVe =>
      obtain ⟨hEvE, hRelE⟩ := hE.toEvalVal_aux
      have hR := (SemValEquiv.valRelIff hTe hVe _).mp hRelE
      exact ⟨.cons hEvE .nil, ⟨_, rfl, hR⟩, rfl⟩
    | .cons hE hTe hVe hRest =>
      obtain ⟨hEvE, hRelE⟩ := hE.toEvalVal_aux
      have hR := (SemValEquiv.valRelIff hTe hVe _).mp hRelE
      obtain ⟨hEvR, hTR, hLen⟩ := hRest.toListRel_aux
      exact ⟨.cons hEvE hEvR,
        ⟨_, _, rfl, by simp [hLen], hR, hTR⟩, by simp [hLen]⟩
  termination_by sizeOf es
end

public theorem EvalValSem.toEvalVal {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val}
    {T : SemTy prog} {sv : SemVal T} {c : CVal}
    (h : EvalValSem prog Δ lvl ρ v T sv c) :
    EvalVal prog (fun i => (ρ i).cval) v c ∧ T.toSemType.valRel c sv := by
  obtain ⟨_, _, hRaw, hT, hV⟩ := h
  obtain ⟨hEv, hRel⟩ := hRaw.toEvalVal_aux
  exact ⟨hEv, (SemValEquiv.valRelIff hT hV c).mp hRel⟩

public theorem EvalNeuSem.toEvalNeu {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {n : Neutral}
    {T : SemTy prog} {sv : SemVal T} {c : CVal}
    (h : EvalNeuSem prog Δ lvl ρ n T sv c) :
    EvalNeu prog (fun i => (ρ i).cval) n c ∧ T.toSemType.valRel c sv :=
  h.toEvalNeu_aux

public theorem EvalValListSem.toEvalValList {prog : CProgram}
    {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog}
    {vs : List Val} {sEnv : List (SemEntry prog)}
    (h : EvalValListSem prog Δ lvl ρ vs sEnv) :
    EvalValList prog (fun i => (ρ i).cval) vs (semEnvCvals sEnv) :=
  h.toEvalValList_aux.1

public theorem EvalValTupleElems.toListRel {prog : CProgram}
    {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog}
    {n : Nat} {T : TupleSem} {vT : TupleTail0 prog n T}
    {es : List Val} {x : T.Carrier} {cs : List CVal}
    (h : EvalValTupleElems prog Δ lvl ρ vT es x cs) :
    EvalValList prog (fun i => (ρ i).cval) es cs ∧
      T.listRel cs x ∧ cs.length = n :=
  h.toListRel_aux

/-! ### Monotonicity in `DefTable` and Semantic Level Environments -/

mutual
  public theorem EvalValSemRaw.mono {prog : CProgram} {Δ1 Δ2 : DefTable prog}
      (hExt : DefTableExtends Δ1 Δ2) {lvl : Nat} {ρ : Nat → SemEntry prog}
      {v : Val} {T : SemTy prog} {sv : SemVal T} {c : CVal}
      (h : EvalValSemRaw prog Δ1 lvl ρ v T sv c) :
      EvalValSemRaw prog Δ2 lvl ρ v T sv c := by
    cases h with
    | ofProp hEv hRel => exact .ofProp hEv hRel
    | space0 => exact .space0
    | space1 => exact .space1
    | prop => exact .prop
    | propTrue => exact .propTrue
    | intTy ty => exact .intTy ty
    | unitTy => exact .unitTy
    | boolTy => exact .boolTy
    | neverTy => exact .neverTy
    | unitLit => exact .unitLit
    | boolLit b => exact .boolLit b
    | intLit v => exact .intLit v
    | trueIntro => exact .trueIntro
    | isTrue hC hTc hVc => exact .isTrue (hC.mono hExt) hTc hVc
    | propAndTrueLeft hL hTl hVl hEnv hAll hLp hS hProp =>
      exact .propAndTrueLeft (hL.mono hExt) hTl hVl (hEnv.mono hExt)
        (fun a cA hRel =>
          let ⟨cR, hR⟩ := hAll a cA hRel; ⟨cR, hR.mono hExt⟩)
        hLp (hS.mono hExt) hProp
    | propAndVar1True hEqQ hL hTl hVl hNe hProp hQ hAll =>
      exact .propAndVar1True hEqQ (hL.mono hExt) hTl hVl hNe hProp
        (hQ.mono hExt)
        (fun a cA hRel =>
          let ⟨cR, hR⟩ := hAll a cA hRel; ⟨cR, hR.mono hExt⟩)
    | propAndVar1 hNeQ hL hTl hVl hNe hQ hAll =>
      exact .propAndVar1 hNeQ (hL.mono hExt) hTl hVl hNe (hQ.mono hExt)
        (fun a cA hRel =>
          let ⟨cR, hR⟩ := hAll a cA hRel; ⟨cR, hR.mono hExt⟩)
    | propAnd hL hTl hVl hNe hNot hEnv hAll =>
      exact .propAnd (hL.mono hExt) hTl hVl hNe hNot (hEnv.mono hExt)
        (fun a cA hRel =>
          let ⟨cR, hR⟩ := hAll a cA hRel; ⟨cR, hR.mono hExt⟩)
    | pi hD hTd hVd hEnv hCod =>
      exact .pi (hD.mono hExt) hTd hVd (hEnv.mono hExt)
        (fun a cA hRel => (hCod a cA hRel).mono hExt)
    | lam hEnv hBody =>
      exact .lam (hEnv.mono hExt) (fun a cA hRel => (hBody a cA hRel).mono hExt)
    | tupleTy hEnv hTail =>
      exact .tupleTy (hEnv.mono hExt) (hTail.mono hExt)
    | tupleTyBase hEnv hTail =>
      exact .tupleTyBase (hEnv.mono hExt) (hTail.mono hExt)
    | tupleLit hTy hVal hElems hPred =>
      exact .tupleLit hTy hVal (hElems.mono hExt) hPred
    | refineTy hTy hTt hVt hEnv hPred =>
      exact .refineTy (hTy.mono hExt) hTt hVt (hEnv.mono hExt)
        (fun a cA hRel => (hPred a cA hRel).mono hExt)
    | refineMk hV hTv hVv hPred =>
      exact .refineMk (hV.mono hExt) hTv hVv hPred
    | liftTy hTy hTt hVt => exact .liftTy (hTy.mono hExt) hTt hVt
    | lift hV hTv hVv => exact .lift (hV.mono hExt) hTv hVv
    | neu hN => exact .neu (hN.mono hExt)
    | unrefineNeu hN hT hV => exact .unrefineNeu (hN.mono hExt) hT hV
  termination_by sizeOf v
  decreasing_by
    all_goals first
      | decreasing_trivial
      | (simp +arith at *; omega)

  public theorem EvalNeuSem.mono {prog : CProgram} {Δ1 Δ2 : DefTable prog}
      (hExt : DefTableExtends Δ1 Δ2) {lvl : Nat} {ρ : Nat → SemEntry prog}
      {n : Neutral} {T : SemTy prog} {sv : SemVal T} {c : CVal}
      (h : EvalNeuSem prog Δ1 lvl ρ n T sv c) :
      EvalNeuSem prog Δ2 lvl ρ n T sv c := by
    match h with
    | .var hLt => exact .var hLt
    | .defRef hDef hPure hDelta hBody =>
      exact .defRef hDef hPure (hExt.1 _ _ hDelta) hBody
    | .recApp (r := r) (args := args) hMatch hEq hRec hLen hArgs hM hTm hVm
        hLt hCEv hWit hRel =>
      have hRecSz : sizeOf args - 1 < sizeOf n := by
        rw [hEq]; exact sizeOf_foldl_app_gt_list _ _
      subst hEq
      rcases hExt.2 _ hRec with hRec2 | ⟨_, e, hDelta2, hBodyE, hAppList⟩
      · exact .recApp hMatch rfl hRec2 hLen (hArgs.mono hExt) (hM.mono hExt)
          hTm hVm hLt hCEv hWit hRel
      · exact evalNeuSem_applySemList (.defRef r.hDef r.hPure hDelta2 hBodyE)
          (hArgs.mono hExt) (hAppList _ _ hMatch _ _ hLt hM.toCEval hCEv)
    | .app hFn hBf hArg hTa hVa hBody =>
      exact .app (hFn.mono hExt) hBf (hArg.mono hExt) hTa hVa hBody
    | .appTrueIntro hFn hBf hArg hTa hVa hProp =>
      exact .appTrueIntro (hFn.mono hExt) hBf (hArg.mono hExt) hTa hVa hProp
    | .primBinInt hOp hL hBl hR hBr =>
      exact .primBinInt hOp (hL.mono hExt) hBl (hR.mono hExt) hBr
    | .primBinCmp hOp hL hBl hR hBr =>
      exact .primBinCmp hOp (hL.mono hExt) hBl (hR.mono hExt) hBr
    | .divUnchecked hL hBl hR hBr hNz hTnz hVnz hNov hTnov hVnov hZ hOv =>
      exact .divUnchecked (hL.mono hExt) hBl (hR.mono hExt) hBr
        (hNz.mono hExt) hTnz hVnz (hNov.mono hExt) hTnov hVnov hZ hOv
    | .unitRec hEnv hM hS hBs hB hTb hVb =>
      exact .unitRec (hEnv.mono hExt) (fun u cU hR => (hM u cU hR).mono hExt)
        (hS.mono hExt) hBs (hB.mono hExt) hTb hVb
    | .boolRecTrue hMEnv hM hS hBs hTEnv hT =>
      exact .boolRecTrue (hMEnv.mono hExt)
        (fun b cB hR => (hM b cB hR).mono hExt)
        (hS.mono hExt) hBs (hTEnv.mono hExt) (hT.mono hExt)
    | .boolRecFalse hMEnv hM hS hBs hEEnv hE =>
      exact .boolRecFalse (hMEnv.mono hExt)
        (fun b cB hR => (hM b cB hR).mono hExt)
        (hS.mono hExt) hBs (hEEnv.mono hExt) (hE.mono hExt)
    | .tupleProj hLen hAr hIx hP hBp hGet =>
      exact .tupleProj hLen hAr hIx (hP.mono hExt) hBp hGet
    | .baseOf hTy hTt hVt hBase => exact .baseOf (hTy.mono hExt) hTt hVt hBase
    | .predOf hTy hTt hVt hV hTv hVv hP =>
      exact .predOf (hTy.mono hExt) hTt hVt (hV.mono hExt) hTv hVv hP
    | .unrefine hT hTt hVt => exact .unrefine (hT.mono hExt) hTt hVt
    | .proofOf hT hTt hVt => exact .proofOf (hT.mono hExt) hTt hVt
    | .lower hV hBv => exact .lower (hV.mono hExt) hBv
  termination_by sizeOf n
  decreasing_by
    all_goals first
      | decreasing_trivial
      | exact hRecSz
      | (simp +arith at *; omega)

  public theorem EvalValListSem.mono {prog : CProgram} {Δ1 Δ2 : DefTable prog}
      (hExt : DefTableExtends Δ1 Δ2) {lvl : Nat} {ρ : Nat → SemEntry prog}
      {vs : List Val} {sEnv : List (SemEntry prog)}
      (h : EvalValListSem prog Δ1 lvl ρ vs sEnv) :
      EvalValListSem prog Δ2 lvl ρ vs sEnv := by
    match h with
    | .nil => exact .nil
    | .cons hHead hT hV hRel hTail =>
      exact .cons (hHead.mono hExt) hT hV hRel (hTail.mono hExt)
  termination_by sizeOf vs - 1
  decreasing_by
    all_goals first
      | exact val_lt_list_sub_one _ _
      | exact list_sub_one_lt_cons _ _

  public theorem EvalValTupleElems.mono {prog : CProgram}
      {Δ1 Δ2 : DefTable prog} (hExt : DefTableExtends Δ1 Δ2) {lvl : Nat}
      {ρ : Nat → SemEntry prog} {n : Nat} {T : TupleSem}
      {vT : TupleTail0 prog n T} {es : List Val} {x : T.Carrier}
      {cs : List CVal}
      (h : EvalValTupleElems prog Δ1 lvl ρ vT es x cs) :
      EvalValTupleElems prog Δ2 lvl ρ vT es x cs := by
    match h with
    | .last hE hTe hVe => exact .last (hE.mono hExt) hTe hVe
    | .cons hE hTe hVe hRest =>
      exact .cons (hE.mono hExt) hTe hVe (hRest.mono hExt)
  termination_by sizeOf es
end

public theorem EvalValSem.mono {prog : CProgram} {Δ1 Δ2 : DefTable prog}
    (hExt : DefTableExtends Δ1 Δ2) {lvl : Nat} {ρ : Nat → SemEntry prog}
    {v : Val} {T : SemTy prog} {sv : SemVal T} {c : CVal}
    (h : EvalValSem prog Δ1 lvl ρ v T sv c) :
    EvalValSem prog Δ2 lvl ρ v T sv c := by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := h
  exact ⟨T0, sv0, hRaw.mono hExt, hT, hV⟩

public theorem EvalTySem.mono {prog : CProgram} {Δ1 Δ2 : DefTable prog}
    (hExt : DefTableExtends Δ1 Δ2) {lvl : Nat} {ρ : Nat → SemEntry prog}
    {v : Val} {T : SemTy prog} (h : EvalTySem prog Δ1 lvl ρ v T) :
    EvalTySem prog Δ2 lvl ρ v T := by
  cases h with
  | sort hV hS => exact .sort (hV.mono hExt) hS
  | space2 => exact .space2

mutual
  public theorem EvalValSemRaw.monoAssign {prog : CProgram} {Δ : DefTable prog}
      {lvl1 lvl2 : Nat} {ρ1 ρ2 : Nat → SemEntry prog}
      (hExt : AssignExt lvl1 ρ1 lvl2 ρ2) {v : Val} {T : SemTy prog}
      {sv : SemVal T} {c : CVal}
      (h : EvalValSemRaw prog Δ lvl1 ρ1 v T sv c) :
      EvalValSemRaw prog Δ lvl2 ρ2 v T sv c := by
    cases h with
    | ofProp hEv hRel =>
      exact .ofProp (fun h23 => hEv (AssignExt.trans hExt h23)) hRel
    | space0 => exact .space0
    | space1 => exact .space1
    | prop => exact .prop
    | propTrue => exact .propTrue
    | intTy ty => exact .intTy ty
    | unitTy => exact .unitTy
    | boolTy => exact .boolTy
    | neverTy => exact .neverTy
    | unitLit => exact .unitLit
    | boolLit b => exact .boolLit b
    | intLit v => exact .intLit v
    | trueIntro => exact .trueIntro
    | isTrue hC hTc hVc => exact .isTrue (hC.monoAssign hExt) hTc hVc
    | propAndTrueLeft hL hTl hVl hEnv hAll hLp hS hProp =>
      exact .propAndTrueLeft (hL.monoAssign hExt) hTl hVl
        (hEnv.monoAssign hExt) hAll hLp hS hProp
    | propAndVar1True hEqQ hL hTl hVl hNe hProp hQ hAll =>
      exact .propAndVar1True hEqQ (hL.monoAssign hExt) hTl hVl hNe hProp
        (hQ.monoAssign hExt) hAll
    | propAndVar1 hNeQ hL hTl hVl hNe hQ hAll =>
      exact .propAndVar1 hNeQ (hL.monoAssign hExt) hTl hVl hNe
        (hQ.monoAssign hExt) hAll
    | propAnd hL hTl hVl hNe hNot hEnv hAll =>
      exact .propAnd (hL.monoAssign hExt) hTl hVl hNe hNot
        (hEnv.monoAssign hExt) hAll
    | pi hD hTd hVd hEnv hCod =>
      exact .pi (hD.monoAssign hExt) hTd hVd (hEnv.monoAssign hExt) hCod
    | lam hEnv hBody => exact .lam (hEnv.monoAssign hExt) hBody
    | tupleTy hEnv hTail => exact .tupleTy (hEnv.monoAssign hExt) hTail
    | tupleTyBase hEnv hTail =>
      exact .tupleTyBase (hEnv.monoAssign hExt) hTail
    | tupleLit hTy hVal hElems hPred =>
      exact .tupleLit hTy hVal (hElems.monoAssign hExt) hPred
    | refineTy hTy hTt hVt hEnv hPred =>
      exact .refineTy (hTy.monoAssign hExt) hTt hVt
        (hEnv.monoAssign hExt) hPred
    | refineMk hV hTv hVv hPred =>
      exact .refineMk (hV.monoAssign hExt) hTv hVv hPred
    | liftTy hTy hTt hVt => exact .liftTy (hTy.monoAssign hExt) hTt hVt
    | lift hV hTv hVv => exact .lift (hV.monoAssign hExt) hTv hVv
    | neu hN => exact .neu (hN.monoAssign hExt)
    | unrefineNeu hN hT hV => exact .unrefineNeu (hN.monoAssign hExt) hT hV
  termination_by sizeOf v
  decreasing_by
    all_goals first
      | decreasing_trivial
      | (simp +arith at *; omega)

  public theorem EvalNeuSem.monoAssign {prog : CProgram} {Δ : DefTable prog}
      {lvl1 lvl2 : Nat} {ρ1 ρ2 : Nat → SemEntry prog}
      (hExt : AssignExt lvl1 ρ1 lvl2 ρ2) {n : Neutral} {T : SemTy prog}
      {sv : SemVal T} {c : CVal}
      (h : EvalNeuSem prog Δ lvl1 ρ1 n T sv c) :
      EvalNeuSem prog Δ lvl2 ρ2 n T sv c := by
    match h with
    | @EvalNeuSem.var _ _ _ _ vLvl hLt =>
      have hEq := hExt.2 vLvl hLt
      have hLt2 := Nat.lt_of_lt_of_le hLt hExt.1
      have hVar := EvalNeuSem.var (prog := prog) (Δ := Δ) (ρ := ρ2) hLt2
      rw [hEq] at hVar
      exact hVar
    | .defRef hDef hPure hDelta hBody =>
      exact .defRef hDef hPure hDelta hBody
    | .recApp (args := args) hMatch hEq hRec hLen hArgs hM hTm hVm hLt hCEv
        hWit hRel =>
      have hRecSz : sizeOf args - 1 < sizeOf n := by
        rw [hEq]; exact sizeOf_foldl_app_gt_list _ _
      subst hEq
      exact .recApp hMatch rfl hRec hLen (hArgs.monoAssign hExt) hM hTm hVm hLt
        hCEv hWit hRel
    | .app hFn hBf hArg hTa hVa hBody =>
      exact .app (hFn.monoAssign hExt) hBf (hArg.monoAssign hExt) hTa hVa hBody
    | .appTrueIntro hFn hBf hArg hTa hVa hProp =>
      exact .appTrueIntro (hFn.monoAssign hExt) hBf (hArg.monoAssign hExt)
        hTa hVa hProp
    | .primBinInt hOp hL hBl hR hBr =>
      exact .primBinInt hOp (hL.monoAssign hExt) hBl (hR.monoAssign hExt) hBr
    | .primBinCmp hOp hL hBl hR hBr =>
      exact .primBinCmp hOp (hL.monoAssign hExt) hBl (hR.monoAssign hExt) hBr
    | .divUnchecked hL hBl hR hBr hNz hTnz hVnz hNov hTnov hVnov hZ hOv =>
      exact .divUnchecked (hL.monoAssign hExt) hBl (hR.monoAssign hExt) hBr
        (hNz.monoAssign hExt) hTnz hVnz (hNov.monoAssign hExt) hTnov hVnov
        hZ hOv
    | .unitRec hEnv hM hS hBs hB hTb hVb =>
      exact .unitRec (hEnv.monoAssign hExt) hM (hS.monoAssign hExt) hBs
        (hB.monoAssign hExt) hTb hVb
    | .boolRecTrue hMEnv hM hS hBs hTEnv hT =>
      exact .boolRecTrue (hMEnv.monoAssign hExt) hM (hS.monoAssign hExt) hBs
        (hTEnv.monoAssign hExt) hT
    | .boolRecFalse hMEnv hM hS hBs hEEnv hE =>
      exact .boolRecFalse (hMEnv.monoAssign hExt) hM (hS.monoAssign hExt) hBs
        (hEEnv.monoAssign hExt) hE
    | .tupleProj hLen hAr hIx hP hBp hGet =>
      exact .tupleProj hLen hAr hIx (hP.monoAssign hExt) hBp hGet
    | .baseOf hTy hTt hVt hBase =>
      exact .baseOf (hTy.monoAssign hExt) hTt hVt hBase
    | .predOf hTy hTt hVt hV hTv hVv hP =>
      exact .predOf (hTy.monoAssign hExt) hTt hVt (hV.monoAssign hExt)
        hTv hVv hP
    | .unrefine hT hTt hVt => exact .unrefine (hT.monoAssign hExt) hTt hVt
    | .proofOf hT hTt hVt => exact .proofOf (hT.monoAssign hExt) hTt hVt
    | .lower hV hBv => exact .lower (hV.monoAssign hExt) hBv
  termination_by sizeOf n
  decreasing_by
    all_goals first
      | decreasing_trivial
      | exact hRecSz
      | (simp +arith at *; omega)

  public theorem EvalValListSem.monoAssign {prog : CProgram}
      {Δ : DefTable prog}
      {lvl1 lvl2 : Nat} {ρ1 ρ2 : Nat → SemEntry prog}
      (hExt : AssignExt lvl1 ρ1 lvl2 ρ2) {vs : List Val}
      {sEnv : List (SemEntry prog)}
      (h : EvalValListSem prog Δ lvl1 ρ1 vs sEnv) :
      EvalValListSem prog Δ lvl2 ρ2 vs sEnv := by
    match h with
    | .nil => exact .nil
    | .cons hHead hT hV hRel hTail =>
      exact .cons (hHead.monoAssign hExt) hT hV hRel (hTail.monoAssign hExt)
  termination_by sizeOf vs - 1
  decreasing_by
    all_goals first
      | exact val_lt_list_sub_one _ _
      | exact list_sub_one_lt_cons _ _

  public theorem EvalValTupleElems.monoAssign {prog : CProgram}
      {Δ : DefTable prog} {lvl1 lvl2 : Nat} {ρ1 ρ2 : Nat → SemEntry prog}
      (hExt : AssignExt lvl1 ρ1 lvl2 ρ2) {n : Nat} {T : TupleSem}
      {vT : TupleTail0 prog n T} {es : List Val} {x : T.Carrier}
      {cs : List CVal}
      (h : EvalValTupleElems prog Δ lvl1 ρ1 vT es x cs) :
      EvalValTupleElems prog Δ lvl2 ρ2 vT es x cs := by
    match h with
    | .last hE hTe hVe => exact .last (hE.monoAssign hExt) hTe hVe
    | .cons hE hTe hVe hRest =>
      exact .cons (hE.monoAssign hExt) hTe hVe (hRest.monoAssign hExt)
  termination_by sizeOf es
end

public theorem EvalValSem.monoAssign {prog : CProgram} {Δ : DefTable prog}
    {lvl1 lvl2 : Nat} {ρ1 ρ2 : Nat → SemEntry prog}
    (hExt : AssignExt lvl1 ρ1 lvl2 ρ2) {v : Val} {T : SemTy prog}
    {sv : SemVal T} {c : CVal}
    (h : EvalValSem prog Δ lvl1 ρ1 v T sv c) :
    EvalValSem prog Δ lvl2 ρ2 v T sv c := by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := h
  exact ⟨T0, sv0, hRaw.monoAssign hExt, hT, hV⟩

public theorem EvalTySem.monoAssign {prog : CProgram} {Δ : DefTable prog}
    {lvl1 lvl2 : Nat} {ρ1 ρ2 : Nat → SemEntry prog}
    (hExt : AssignExt lvl1 ρ1 lvl2 ρ2) {v : Val} {T : SemTy prog}
    (h : EvalTySem prog Δ lvl1 ρ1 v T) :
    EvalTySem prog Δ lvl2 ρ2 v T := by
  cases h with
  | sort hV hS => exact .sort (hV.monoAssign hExt) hS
  | space2 => exact .space2

public theorem EvalValSem.extend {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val} {T : SemTy prog}
    {sv : SemVal T} {c : CVal}
    (h : EvalValSem prog Δ lvl ρ v T sv c) (e : SemEntry prog) :
    EvalValSem prog Δ (lvl + 1) (updateAssign ρ lvl e) v T sv c :=
  h.monoAssign (AssignExt.updateAssign lvl ρ e)

public theorem EvalNeuSem.extend {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {n : Neutral} {T : SemTy prog}
    {sv : SemVal T} {c : CVal}
    (h : EvalNeuSem prog Δ lvl ρ n T sv c) (e : SemEntry prog) :
    EvalNeuSem prog Δ (lvl + 1) (updateAssign ρ lvl e) n T sv c :=
  h.monoAssign (AssignExt.updateAssign lvl ρ e)

public theorem EvalValListSem.extend {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {vs : List Val}
    {sEnv : List (SemEntry prog)}
    (h : EvalValListSem prog Δ lvl ρ vs sEnv) (e : SemEntry prog) :
    EvalValListSem prog Δ (lvl + 1) (updateAssign ρ lvl e) vs sEnv :=
  h.monoAssign (AssignExt.updateAssign lvl ρ e)

public theorem EvalTySem.extend {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val} {T : SemTy prog}
    (h : EvalTySem prog Δ lvl ρ v T) (e : SemEntry prog) :
    EvalTySem prog Δ (lvl + 1) (updateAssign ρ lvl e) v T :=
  h.monoAssign (AssignExt.updateAssign lvl ρ e)

public theorem evalValListSem_getElem? {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} :
    ∀ {vs : List Val} {sEnv : List (SemEntry prog)},
      EvalValListSem prog Δ lvl ρ vs sEnv →
      ∀ {ix : Nat} {e : SemEntry prog},
        sEnv[ix]? = some e →
        ∃ v, vs[ix]? = some v ∧ EvalValSem prog Δ lvl ρ v e.ty e.sv e.cval
  | _, _, .nil, _, _, h => by cases h
  | _ :: _, _ :: _, .cons hHead hT hV _ hTail, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, ⟨_, _, hHead, hT, hV⟩⟩
  | _ :: _, _ :: _, .cons _ _ _ _ hTail, ix + 1, _, h =>
    evalValListSem_getElem? hTail h

public theorem evalValListSem_length {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} :
    ∀ {vs : List Val} {sEnv : List (SemEntry prog)},
      EvalValListSem prog Δ lvl ρ vs sEnv → vs.length = sEnv.length
  | _, _, .nil => rfl
  | _ :: _, _ :: _, .cons _ _ _ _ hTail => by
    simp [evalValListSem_length hTail]

/-! ### `unrefineVal`, `stripUnrefineNeu`, `unrefineForConv`, and NbE Helpers -/

public theorem not_semTyEquiv_s0_sortTy {prog : CProgram} (t : Space0Ty prog)
    (s : TySort) :
    ¬ SemTyEquiv (SemTy.ofSorted (SortedCode.s0 t)) (SemTy.sortTy s) := by
  intro h
  cases s with
  | prop | s0 | s1 =>
    simp [SemTyEquiv, SemTy.ofSorted, SemTy.sortTy, SortedCode.toCode, layer2,
      layer1, nextLayer, NextEq, NextEqLower, NextEqLowerView, SemTy.propTy,
      SemTy.space0, SemTy.space1] at h
  | s2 =>
    exact h

public theorem SortedCode.isProp_mkBaseOf_iff {prog : CProgram}
    (t : Space0Ty prog) :
    IsPropTy (SemTy.ofSorted (SortedCode.s0 t).mkBaseOf) ↔
      IsPropTy (SemTy.ofSorted (.s0 t)) := by
  change IsPropTy (SemTy.code (SortedCode.s0 t.baseOf).toCode) ↔
    IsPropTy (SemTy.code (SortedCode.s0 t).toCode)
  rw [IsPropTy.code_iff, IsPropTy.code_iff, SortedCode.asProp_isSome_s0,
    SortedCode.asProp_isSome_s0]
  rcases t with ⟨_, v⟩
  cases v with
  | base _ => rfl
  | refine b _ =>
    rw [Space0Ty.baseOf]
    simp [TyView0.propOf, TyView0.baseView, TyView0.baseType]
    cases b.propOf <;> rfl

public theorem BaseValEquiv.equiv_of_baseView_notProp {prog : CProgram}
    {A : SemType.{0}} {v : BaseView0 prog A} {B : SemTy prog}
    {sv : SemVal (SemTy.ofSorted (SortedCode.s0 ⟨A, .base v⟩))}
    {bv : SemVal B}
    (hB : BaseValEquiv prog (SemTy.ofSorted (SortedCode.s0 ⟨A, .base v⟩))
      B sv bv)
    (hNot : ¬ IsPropTy B) :
    SemTyEquiv (SemTy.ofSorted (SortedCode.s0 ⟨A, .base v⟩)) B ∧
    SemValEquiv (SemTy.ofSorted (SortedCode.s0 ⟨A, .base v⟩)) B sv bv := by
  rcases hB with hEq | ⟨A', svA', hTA', hVA', hA'B, hVA'B⟩
  · exact hEq
  · have hNotBase' :
        ¬ IsPropTy (SemTy.ofSorted (SortedCode.s0 A').mkBaseOf) :=
      fun h => hNot (h.of_equiv hA'B)
    have hNotA' : ¬ IsPropTy (SemTy.ofSorted (.s0 A')) :=
      fun h => hNotBase' ((SortedCode.isProp_mkBaseOf_iff A').mpr h)
    have hNotBase : ¬ IsPropTy (SemTy.ofSorted (.s0 ⟨A, .base v⟩)) :=
      fun h => hNotA' (h.of_equiv hTA')
    have hBaseEq := SortedCode.baseView_predTrivial_of_equiv hNotBase hTA'
    have hUn := SortedCode.unrefine_valEq hNotA' svA'
    have hVA'Base := SemValEquiv.trans hTA' hBaseEq hVA' hUn
    exact ⟨SemTyEquiv.trans (SemTyEquiv.trans hTA' hBaseEq) hA'B,
      SemValEquiv.trans (SemTyEquiv.trans hTA' hBaseEq) hA'B hVA'Base hVA'B⟩

@[expose] public def IsBaseTarget {prog : CProgram} (B : SemTy prog) : Prop :=
  ¬ IsPropTy B ∧
  ∀ (A : Space0Ty prog),
    SemTyEquiv (SemTy.ofSorted (.s0 A)) B →
    SemTyEquiv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) B

public theorem IsBaseTarget.of_equiv {prog : CProgram} {B1 B2 : SemTy prog}
    (hB : IsBaseTarget B1) (hEq : SemTyEquiv B1 B2) :
    IsBaseTarget B2 :=
  ⟨fun hP => hB.1 (hP.of_equiv (SemTyEquiv.symm hEq)), fun A hA =>
    SemTyEquiv.trans (hB.2 A (SemTyEquiv.trans hA (SemTyEquiv.symm hEq))) hEq⟩

public theorem IsBaseTarget.baseView {prog : CProgram} {A : SemType.{0}}
    {v : BaseView0 prog A}
    (hNot : ¬ IsPropTy (SemTy.ofSorted (.s0 ⟨A, .base v⟩))) :
    IsBaseTarget (SemTy.ofSorted (.s0 ⟨A, .base v⟩)) :=
  ⟨hNot, fun _ hEq =>
    SemTyEquiv.trans (SemTyEquiv.symm
      (SortedCode.baseView_predTrivial_of_equiv hNot (SemTyEquiv.symm hEq)))
      hEq⟩

public theorem IsBaseTarget.sortTy {prog : CProgram} {s : TySort}
    (hNot : s ≠ .prop) :
    IsBaseTarget (SemTy.sortTy (prog := prog) s) := by
  refine ⟨fun ⟨p, hp⟩ => ?_, fun A hA =>
    False.elim (not_semTyEquiv_s0_sortTy A s hA)⟩
  cases s with
  | prop => exact hNot rfl
  | s0 =>
    have hCode := (IsPropTy.code_iff (sortedSpace0 prog).toCode).mp ⟨p, hp⟩
    cases hCode
  | s1 =>
    have hCode := (IsPropTy.code_iff (sortedSpace1 prog).toCode).mp ⟨p, hp⟩
    cases hCode
  | s2 => exact hp

public theorem BaseValEquiv.of_unrefine_target {prog : CProgram}
    {A : Space0Ty prog} {T B : SemTy prog} {sv : SemVal T} {bv : SemVal B}
    {y : SemVal (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)}
    {hPred : ((SortedCode.s0 A).predOf y).holds}
    (hT : SemTyEquiv (SemTy.ofSorted (.s0 A)) T)
    (hV : SemValEquiv (SemTy.ofSorted (.s0 A)) T
      (SortedCode.mkRefineMk (SortedCode.s0 A) y hPred) sv)
    (hB : BaseValEquiv prog T B sv bv)
    (hTarget : IsBaseTarget B) :
    SemTyEquiv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) B ∧
    SemValEquiv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) B y bv := by
  have hUn : BaseValEquiv prog (SemTy.ofSorted (.s0 A)) B
      (SortedCode.mkRefineMk (SortedCode.s0 A) y hPred) bv :=
    hB.transLeft hT hV
  rcases hUn with ⟨hAB, hVAB⟩ | ⟨A', svA', hTA', hVA', hA'B, hVA'B⟩
  · have hNotA : ¬ IsPropTy (SemTy.ofSorted (.s0 A)) :=
      fun h => hTarget.1 (h.of_equiv hAB)
    have hBaseEq := hTarget.2 A hAB
    have hSelfBase : SemTyEquiv (SemTy.ofSorted (.s0 A))
        (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) :=
      SemTyEquiv.trans hAB (SemTyEquiv.symm hBaseEq)
    have hBaseUn := SortedCode.unrefine_valEq hNotA
      (SortedCode.mkRefineMk (SortedCode.s0 A) y hPred)
    rw [SortedCode.unrefine_mkRefineMk] at hBaseUn
    exact ⟨hBaseEq,
      SemValEquiv.trans (SemTyEquiv.symm hSelfBase) hAB
        (SemValEquiv.symm hSelfBase hBaseUn) hVAB⟩
  · have hNotBase' :
        ¬ IsPropTy (SemTy.ofSorted (SortedCode.s0 A').mkBaseOf) :=
      fun h => hTarget.1 (h.of_equiv hA'B)
    have hNotA' : ¬ IsPropTy (SemTy.ofSorted (.s0 A')) :=
      fun h => hNotBase' ((SortedCode.isProp_mkBaseOf_iff A').mpr h)
    have hNotA : ¬ IsPropTy (SemTy.ofSorted (.s0 A)) :=
      fun h => hNotA' (h.of_equiv hTA')
    have hBaseEq := SortedCode.mkBaseOf_equiv_notProp
      (A1 := SortedCode.s0 A) (A2 := SortedCode.s0 A') hNotA hTA'
    have hBaseVal := SortedCode.mkBaseOf_valEq_notProp hNotA hTA' hVA'
    rw [SortedCode.unrefine_mkRefineMk] at hBaseVal
    exact ⟨SemTyEquiv.trans hBaseEq hA'B,
      SemValEquiv.trans hBaseEq hA'B hBaseVal hVA'B⟩

public theorem EvalNeuSem.to_unrefine_valSem {prog : CProgram}
    {Δ : DefTable prog} {lvl : Nat} {ρ : Nat → SemEntry prog} {n : Neutral}
    {T B : SemTy prog} {sv : SemVal T} {bv : SemVal B} {c : CVal}
    (hN : EvalNeuSem prog Δ lvl ρ n T sv c)
    (hB : BaseValEquiv prog T B sv bv) :
    EvalValSem prog Δ lvl ρ (.neu n) B bv c := by
  rcases hB with ⟨hT, hV⟩ | ⟨A, svA, hTA, hVA, hAB, hVB⟩
  · exact ⟨T, sv, .neu hN, hT, hV⟩
  · exact ⟨_, _, .unrefineNeu hN hTA hVA, hAB, hVB⟩

public theorem evalNeuSem_stripUnrefineNeu {prog : CProgram}
    {Δ : DefTable prog} {lvl : Nat} {ρ : Nat → SemEntry prog} :
    ∀ {n : Neutral} {T : SemTy prog} {sv : SemVal T} {c : CVal},
      EvalNeuSem prog Δ lvl ρ n T sv c →
      ∀ {B : SemTy prog} {bv : SemVal B},
        BaseValEquiv prog T B sv bv →
        ¬ IsPropTy B →
        ∃ (T' : SemTy prog) (sv' : SemVal T'),
          EvalNeuSem prog Δ lvl ρ (stripUnrefineNeu n) T' sv' c ∧
          BaseValEquiv prog T' B sv' bv
  | n, T, sv, c, hN, B, bv, hB, hNot => by
    cases n with
    | unrefine n' =>
      cases hN with
      | unrefine hN' hTt hVt =>
        rename_i A Tt t0 sv0
        simp only [stripUnrefineNeu]
        have hUn : BaseValEquiv prog Tt B t0 bv := by
          rcases hB with
            ⟨hAB, hVB⟩ | ⟨A', svA', hTA', hVA', hA'B, hVA'B⟩
          · exact Or.inr ⟨A, sv0, hTt, hVt, hAB, hVB⟩
          · have hBaseEq := BaseValEquiv.equiv_of_baseView_notProp
              (Or.inr ⟨A', svA', hTA', hVA', hA'B, hVA'B⟩) hNot
            exact Or.inr ⟨A, sv0, hTt, hVt, hBaseEq.1, hBaseEq.2⟩
        exact evalNeuSem_stripUnrefineNeu hN' hUn hNot
      | recApp =>
        exfalso
        exact foldl_app_head_ne (by assumption)
          (fun _ _ h => by cases h) (fun h => by cases h)
    | var _ | defRef _ | app _ _ | primBin _ _ _ _ | unitRec _ _ _
    | boolRec _ _ _ _ | neverRec _ _ | trapAbort _ _ | tupleProj _ _ _
    | baseOf _ | predOf _ _ | proofOf _ | lower _ | falseElim _
    | divUnchecked _ _ _ _ _ _ =>
      simpa [stripUnrefineNeu] using ⟨T, sv, hN, hB⟩

private theorem eq0_refine_of_forall_propTrue {prog : CProgram}
    {A : SemType.{0}} (b : BaseView0 prog A) (P : A.Carrier → SemProp)
    (hNb : b.propOf = none)
    (hAll : ∀ x, EqProp SemProp.propTrue (P x)) :
    SemTyEquiv (SemTy.ofSorted (.s0 ⟨SemType.refine A P, .refine b P⟩))
      (SemTy.ofSorted (SortedCode.s0 ⟨SemType.refine A P,
        .refine b P⟩).mkBaseOf) := by
  have hNA : (TyView0.refine b P).propOf = none := by
    simp [TyView0.propOf, hNb]
  refine (eq0_nonProp_iff (.refine b P) (.base b) hNA hNb).mpr
    ⟨(propsBase0 b).refl, fun x1 x2 hX => ?_⟩
  have hEqX : x1 = x2 :=
    ((propsBase0 b).bij b (propsBase0 b).refl).leftUnique
      x1 x2 x2 hX ((propsBase0 b).reflV x2)
  subst hEqX
  exact (hAll x1).symm.trans (EqProp.refl _)

private theorem semTyEquiv_mkBaseOf_of_asPi {prog : CProgram}
    (A : Space0Ty prog)
    (hPi : ((layer2 prog).asPi (SortedCode.s0 A).toCode).isSome) :
    SemTyEquiv (SemTy.ofSorted (.s0 A))
      (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) := by
  have hPi0 : (Ty0OrP.s0 A.1 A.2).asPi.isSome = true := by
    dsimp only [SortedCode.toCode, layer2, layer1, nextLayer, nextAsPi,
      layer0, layer0AsPi] at hPi
    cases hA : (Ty0OrP.s0 A.1 A.2).asPi with
    | none => simp [hA] at hPi
    | some _ => rfl
  cases A with | mk tA vA =>
  cases vA with
  | base _ => exact SemTyEquiv.refl _
  | refine bA P =>
    dsimp only [Ty0OrP.asPi] at hPi0
    cases bA with
    | piP0 _ _ | pi00 _ _ =>
      dsimp only [BaseView0.asPiRefine] at hPi0
      split at hPi0
      · rename_i hCond
        exact eq0_refine_of_forall_propTrue _ P
          (Option.not_isSome_iff_eq_none.mp hCond.1) hCond.2
      · cases hPi0
    | int _ | bool | unit | never | tuple _ _ | lift0 _ =>
      simp [BaseView0.asPiRefine] at hPi0

private theorem semTyEquiv_mkBaseOf_of_asLift {prog : CProgram}
    (A : Space0Ty prog)
    (hLift : ((layer2 prog).asLift (SortedCode.s0 A).toCode).isSome) :
    SemTyEquiv (SemTy.ofSorted (.s0 A))
      (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) := by
  have hLift0 : (Ty0OrP.s0 A.1 A.2).asLift.isSome = true := by
    dsimp only [SortedCode.toCode, layer2, layer1, nextLayer, nextAsLift,
      layer0, layer0AsLift] at hLift
    cases hA : (Ty0OrP.s0 A.1 A.2).asLift with
    | none => simp [hA] at hLift
    | some _ => rfl
  cases A with | mk tA vA =>
  cases vA with
  | base _ => exact SemTyEquiv.refl _
  | refine bA P =>
    dsimp only [Ty0OrP.asLift] at hLift0
    cases bA with
    | lift0 _ =>
      dsimp only [BaseView0.asLiftRefine] at hLift0
      split at hLift0
      · rename_i hAll
        exact eq0_refine_of_forall_propTrue _ P rfl hAll
      · cases hLift0
    | int _ | bool | unit | never | tuple _ _ | piP0 _ _ | pi00 _ _ =>
      simp [BaseView0.asLiftRefine] at hLift0

public theorem IsBaseTarget.mkPi {prog : CProgram} {sA sB : TySort}
    (A0 : SortedCode prog sA)
    (B0 : SemVal (SemTy.ofSorted A0) → SortedCode prog sB)
    (hNot : ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkPi A0 B0))) :
    IsBaseTarget (SemTy.ofSorted (SortedCode.mkPi A0 B0)) := by
  refine ⟨hNot, fun A hTA => ?_⟩
  have hNotAll : ¬ ∀ a, ((layer2 prog).asProp (B0 a).toCode).isSome := by
    intro hAll
    obtain ⟨pv, hAsProp, _⟩ := SortedCode.mkPi_asProp A0 B0 hAll
    exact hNot ((IsPropTy.code_iff _).mpr (by rw [hAsProp]; rfl))
  obtain ⟨pv, hPi, _⟩ := SortedCode.mkPi_asPi A0 B0 hNotAll
  have hPiA := ((layer2 prog).eq_pi_iff pv hPi).mp (SemTyEquiv.symm hTA)
  have hSome : ((layer2 prog).asPi (SortedCode.s0 A).toCode).isSome := by
    cases hEq2 : (layer2 prog).asPi (SortedCode.s0 A).toCode with
    | none => rw [hEq2] at hPiA; exact False.elim hPiA
    | some _ => rfl
  exact SemTyEquiv.trans
    (SemTyEquiv.symm (semTyEquiv_mkBaseOf_of_asPi A hSome)) hTA

public theorem IsBaseTarget.mkLift {prog : CProgram} {sA sO : TySort}
    (delta : Nat) (A0 : SortedCode prog sA)
    (hLift : TySort.liftSort delta sA = some sO) :
    IsBaseTarget (SemTy.ofSorted (SortedCode.mkLift delta A0 hLift)) := by
  have hNot :
      ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkLift delta A0 hLift)) := by
    intro ⟨p, hp⟩
    obtain ⟨lv, hL, _⟩ := SortedCode.mkLift_asLift delta A0 hLift
    have hTag := (layer2 prog).tag_lift lv hL
    have hProp := (IsPropTy.code_iff _).mp ⟨p, hp⟩
    cases hP : (layer2 prog).asProp
        (SortedCode.mkLift delta A0 hLift).toCode with
    | none => rw [hP] at hProp; cases hProp
    | some pv =>
      have hTag1 := (layer2 prog).tag_prop pv hP
      omega
  refine ⟨hNot, fun A hTA => ?_⟩
  obtain ⟨lv, hL, _⟩ := SortedCode.mkLift_asLift delta A0 hLift
  have hLA := ((layer2 prog).eq_lift_iff lv hL).mp (SemTyEquiv.symm hTA)
  have hSome : ((layer2 prog).asLift (SortedCode.s0 A).toCode).isSome := by
    cases hEq2 : (layer2 prog).asLift (SortedCode.s0 A).toCode with
    | none => rw [hEq2] at hLA; exact False.elim hLA
    | some _ => rfl
  exact SemTyEquiv.trans
    (SemTyEquiv.symm (semTyEquiv_mkBaseOf_of_asLift A hSome)) hTA

private theorem BaseValEquiv.equiv_of_pi_notProp {prog : CProgram}
    {sA0 sB0 : TySort} {A0 : SortedCode prog sA0}
    {B0 : SemVal (SemTy.ofSorted A0) → SortedCode prog sB0}
    {B : SemTy prog} {f : SemVal (SemTy.ofSorted (SortedCode.mkPi A0 B0))}
    {bv : SemVal B}
    (hB : BaseValEquiv prog (SemTy.ofSorted (SortedCode.mkPi A0 B0)) B f bv)
    (hNot : ¬ IsPropTy B) :
    SemTyEquiv (SemTy.ofSorted (SortedCode.mkPi A0 B0)) B ∧
    SemValEquiv (SemTy.ofSorted (SortedCode.mkPi A0 B0)) B f bv := by
  have hNotT := hB.toBaseEquiv.not_prop hNot
  rcases hB with ⟨hTB, hVB⟩ | ⟨A, svA, hTA, hVA, hAB, hVB⟩
  · exact ⟨hTB, hVB⟩
  · have hNotAll : ¬ ∀ a, ((layer2 prog).asProp (B0 a).toCode).isSome := by
      intro hAll
      obtain ⟨pv, hAsProp, _⟩ := SortedCode.mkPi_asProp A0 B0 hAll
      exact hNotT ((IsPropTy.code_iff _).mpr (by rw [hAsProp]; rfl))
    obtain ⟨pv, hPi, _⟩ := SortedCode.mkPi_asPi A0 B0 hNotAll
    have hPiA := ((layer2 prog).eq_pi_iff pv hPi).mp hTA
    have hSome : ((layer2 prog).asPi (SortedCode.s0 A).toCode).isSome := by
      cases hEq2 : (layer2 prog).asPi (SortedCode.s0 A).toCode with
      | none => rw [hEq2] at hPiA; exact False.elim hPiA
      | some _ => rfl
    have hBaseEq := semTyEquiv_mkBaseOf_of_asPi A hSome
    have hNotBase : ¬ IsPropTy (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) :=
      fun h => hNot (h.of_equiv hAB)
    have hNotA : ¬ IsPropTy (SemTy.ofSorted (.s0 A)) :=
      fun h => hNotBase ((SortedCode.isProp_mkBaseOf_iff A).mpr h)
    have hUn := SortedCode.unrefine_valEq hNotA svA
    refine ⟨SemTyEquiv.trans (SemTyEquiv.trans hTA hBaseEq) hAB,
      SemValEquiv.trans (SemTyEquiv.trans hTA hBaseEq) hAB ?_ hVB⟩
    exact SemValEquiv.trans hTA hBaseEq hVA hUn

private theorem BaseValEquiv.equiv_of_lift_notProp {prog : CProgram}
    {sA0 sO0 : TySort} {delta : Nat} {A0 : SortedCode prog sA0}
    {hLift : TySort.liftSort delta sA0 = some sO0} {B : SemTy prog}
    {x : SemVal (SemTy.ofSorted (SortedCode.mkLift delta A0 hLift))}
    {bv : SemVal B}
    (hB : BaseValEquiv prog (SemTy.ofSorted (SortedCode.mkLift delta A0 hLift))
      B x bv)
    (hNot : ¬ IsPropTy B) :
    SemTyEquiv (SemTy.ofSorted (SortedCode.mkLift delta A0 hLift)) B ∧
    SemValEquiv (SemTy.ofSorted (SortedCode.mkLift delta A0 hLift)) B x bv := by
  rcases hB with ⟨hTB, hVB⟩ | ⟨A, svA, hTA, hVA, hAB, hVB⟩
  · exact ⟨hTB, hVB⟩
  · obtain ⟨lv, hL, _⟩ := SortedCode.mkLift_asLift delta A0 hLift
    have hLA := ((layer2 prog).eq_lift_iff lv hL).mp hTA
    have hSome : ((layer2 prog).asLift (SortedCode.s0 A).toCode).isSome := by
      cases hEq2 : (layer2 prog).asLift (SortedCode.s0 A).toCode with
      | none => rw [hEq2] at hLA; exact False.elim hLA
      | some _ => rfl
    have hBaseEq := semTyEquiv_mkBaseOf_of_asLift A hSome
    have hNotBase : ¬ IsPropTy (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) :=
      fun h => hNot (h.of_equiv hAB)
    have hNotA : ¬ IsPropTy (SemTy.ofSorted (.s0 A)) :=
      fun h => hNotBase ((SortedCode.isProp_mkBaseOf_iff A).mpr h)
    have hUn := SortedCode.unrefine_valEq hNotA svA
    refine ⟨SemTyEquiv.trans (SemTyEquiv.trans hTA hBaseEq) hAB,
      SemValEquiv.trans (SemTyEquiv.trans hTA hBaseEq) hAB ?_ hVB⟩
    exact SemValEquiv.trans hTA hBaseEq hVA hUn

private theorem evalValSem_unrefine_atom {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog}
    {v : Val} {T0 B : SemTy prog} {sv0 : SemVal T0} {bv : SemVal B} {c : CVal}
    (hRaw : EvalValSemRaw prog Δ lvl ρ v T0 sv0 c)
    (hB : BaseValEquiv prog T0 B sv0 bv) (hNot : ¬ IsPropTy B)
    (hNotNeu : ∀ n, v ≠ .neu n)
    (hNotRef : ∀ x p, v ≠ .refineMk x p)
    (hNotTup : ∀ es, v ≠ .tupleLit es) :
    EvalValSem prog Δ lvl ρ v B bv c := by
  cases hRaw with
  | ofProp _ _ =>
    exact False.elim (hB.toBaseEquiv.not_prop hNot ⟨_, SemTyEquiv.refl _⟩)
  | trueIntro =>
    exact False.elim (hB.toBaseEquiv.not_prop hNot ⟨_, SemTyEquiv.refl _⟩)
  | space0 =>
    rcases hB with ⟨hT, hV⟩ | ⟨A, _, hTA, _⟩
    · exact (EvalValSem.ofRaw .space0).cast hT hV
    · exact False.elim (not_semTyEquiv_s0_sortTy A _ hTA.symm)
  | space1 =>
    rcases hB with ⟨hT, hV⟩ | ⟨A, _, hTA, _⟩
    · exact (EvalValSem.ofRaw .space1).cast hT hV
    · exact False.elim (not_semTyEquiv_s0_sortTy A _ hTA.symm)
  | prop =>
    rcases hB with ⟨hT, hV⟩ | ⟨A, _, hTA, _⟩
    · exact (EvalValSem.ofRaw .prop).cast hT hV
    · exact False.elim (not_semTyEquiv_s0_sortTy A _ hTA.symm)
  | propTrue =>
    rcases hB with ⟨hT, hV⟩ | ⟨A, _, hTA, _⟩
    · exact (EvalValSem.ofRaw .propTrue).cast hT hV
    · exact False.elim (not_semTyEquiv_s0_sortTy A _ hTA.symm)
  | intTy ty =>
    rcases hB with ⟨hT, hV⟩ | ⟨A, _, hTA, _⟩
    · exact (EvalValSem.ofRaw (.intTy ty)).cast hT hV
    · exact False.elim (not_semTyEquiv_s0_sortTy A _ hTA.symm)
  | unitTy =>
    rcases hB with ⟨hT, hV⟩ | ⟨A, _, hTA, _⟩
    · exact (EvalValSem.ofRaw .unitTy).cast hT hV
    · exact False.elim (not_semTyEquiv_s0_sortTy A _ hTA.symm)
  | boolTy =>
    rcases hB with ⟨hT, hV⟩ | ⟨A, _, hTA, _⟩
    · exact (EvalValSem.ofRaw .boolTy).cast hT hV
    · exact False.elim (not_semTyEquiv_s0_sortTy A _ hTA.symm)
  | neverTy =>
    rcases hB with ⟨hT, hV⟩ | ⟨A, _, hTA, _⟩
    · exact (EvalValSem.ofRaw .neverTy).cast hT hV
    · exact False.elim (not_semTyEquiv_s0_sortTy A _ hTA.symm)
  | isTrue hC hTc hVc =>
    rcases hB with ⟨hT, hV⟩ | ⟨A, _, hTA, _⟩
    · exact (EvalValSem.ofRaw (.isTrue hC hTc hVc)).cast hT hV
    · exact False.elim (not_semTyEquiv_s0_sortTy A _ hTA.symm)
  | propAndTrueLeft hL hTl hVl hEnv hAll hLp hS hProp =>
    rcases hB with ⟨hT, hV⟩ | ⟨A, _, hTA, _⟩
    · exact (EvalValSem.ofRaw (.propAndTrueLeft hL hTl hVl hEnv hAll hLp hS
        hProp)).cast hT hV
    · exact False.elim (not_semTyEquiv_s0_sortTy A _ hTA.symm)
  | propAndVar1True hEqQ hL hTl hVl hNe hProp hQ hAll =>
    rcases hB with ⟨hT, hV⟩ | ⟨A, _, hTA, _⟩
    · exact (EvalValSem.ofRaw (.propAndVar1True hEqQ hL hTl hVl hNe hProp hQ
        hAll)).cast hT hV
    · exact False.elim (not_semTyEquiv_s0_sortTy A _ hTA.symm)
  | propAndVar1 hNeQ hL hTl hVl hNe hQ hAll =>
    rcases hB with ⟨hT, hV⟩ | ⟨A, _, hTA, _⟩
    · exact (EvalValSem.ofRaw (.propAndVar1 hNeQ hL hTl hVl hNe hQ
        hAll)).cast hT hV
    · exact False.elim (not_semTyEquiv_s0_sortTy A _ hTA.symm)
  | propAnd hL hTl hVl hNe hNot hEnv hAll =>
    rcases hB with ⟨hT, hV⟩ | ⟨A, _, hTA, _⟩
    · exact (EvalValSem.ofRaw (.propAnd hL hTl hVl hNe hNot hEnv
        hAll)).cast hT hV
    · exact False.elim (not_semTyEquiv_s0_sortTy A _ hTA.symm)
  | pi hD hTd hVd hEnv hCod =>
    rcases hB with ⟨hT, hV⟩ | ⟨A, _, hTA, _⟩
    · exact (EvalValSem.ofRaw (.pi hD hTd hVd hEnv hCod)).cast hT hV
    · exact False.elim (not_semTyEquiv_s0_sortTy A _ hTA.symm)
  | tupleTy hEnv hTail =>
    rcases hB with ⟨hT, hV⟩ | ⟨A, _, hTA, _⟩
    · exact (EvalValSem.ofRaw (.tupleTy hEnv hTail)).cast hT hV
    · exact False.elim (not_semTyEquiv_s0_sortTy A _ hTA.symm)
  | tupleTyBase hEnv hTail =>
    rcases hB with ⟨hT, hV⟩ | ⟨A, _, hTA, _⟩
    · exact (EvalValSem.ofRaw (.tupleTyBase hEnv hTail)).cast hT hV
    · exact False.elim (not_semTyEquiv_s0_sortTy A _ hTA.symm)
  | refineTy hTy hTt hVt hEnv hPred =>
    rcases hB with ⟨hT, hV⟩ | ⟨A, _, hTA, _⟩
    · exact (EvalValSem.ofRaw (.refineTy hTy hTt hVt hEnv hPred)).cast hT hV
    · exact False.elim (not_semTyEquiv_s0_sortTy A _ hTA.symm)
  | liftTy hTy hTt hVt =>
    rcases hB with ⟨hT, hV⟩ | ⟨A, _, hTA, _⟩
    · exact (EvalValSem.ofRaw (.liftTy hTy hTt hVt)).cast hT hV
    · exact False.elim (not_semTyEquiv_s0_sortTy A _ hTA.symm)
  | unitLit =>
    have hEq := BaseValEquiv.equiv_of_baseView_notProp hB hNot
    exact (EvalValSem.ofRaw .unitLit).cast hEq.1 hEq.2
  | boolLit b =>
    have hEq := BaseValEquiv.equiv_of_baseView_notProp hB hNot
    exact (EvalValSem.ofRaw (.boolLit b)).cast hEq.1 hEq.2
  | intLit w =>
    have hEq := BaseValEquiv.equiv_of_baseView_notProp hB hNot
    exact (EvalValSem.ofRaw (.intLit w)).cast hEq.1 hEq.2
  | lam hEnv hBody =>
    have hEq := BaseValEquiv.equiv_of_pi_notProp hB hNot
    exact (EvalValSem.ofRaw (.lam hEnv hBody)).cast hEq.1 hEq.2
  | lift hV hTv hVv =>
    have hEq := BaseValEquiv.equiv_of_lift_notProp hB hNot
    exact (EvalValSem.ofRaw (.lift hV hTv hVv)).cast hEq.1 hEq.2
  | tupleLit _ _ _ _ => exact False.elim (hNotTup _ rfl)
  | refineMk _ _ _ _ => exact False.elim (hNotRef _ _ rfl)
  | neu _ | unrefineNeu _ _ _ => exact False.elim (hNotNeu _ rfl)

private theorem evalValSem_isProp_replace {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v v' : Val}
    {B : SemTy prog} {bv : SemVal B} {c : CVal}
    (hProp : IsPropTy B) (hV : EvalValSem prog Δ lvl ρ v B bv c)
    (hConv : ∀ {lvl' : Nat} {ρ' : Nat → SemEntry prog},
      AssignExt lvl ρ lvl' ρ' → EvalVal prog (fun i => (ρ' i).cval) v c →
      EvalVal prog (fun i => (ρ' i).cval) v' c) :
    EvalValSem prog Δ lvl ρ v' B bv c := by
  obtain ⟨p, hBp⟩ := hProp
  have hEv : ∀ {lvl' : Nat} {ρ' : Nat → SemEntry prog},
      AssignExt lvl ρ lvl' ρ' → EvalVal prog (fun i => (ρ' i).cval) v' c :=
    fun hExt => hConv hExt (hV.monoAssign hExt).toEvalVal.1
  have hValEq : SemValEquiv B (SemTy.prop p) bv (hBp.transport bv) :=
    IsPropTy.valEq ⟨p, hBp⟩ hBp bv (hBp.transport bv)
  have hRel : p.valRel c :=
    (SemValEquiv.valRelIff hBp hValEq c).mp hV.toEvalVal.2
  have hPropSem : EvalValSem prog Δ lvl ρ v' (SemTy.prop p)
      (hBp.transport bv) c :=
    EvalValSem.ofProp hEv hRel
  exact hPropSem.cast (SemTyEquiv.symm hBp)
    (IsPropTy.valEq ⟨p, SemTyEquiv.refl _⟩ (SemTyEquiv.symm hBp)
      (hBp.transport bv) bv)

public theorem EvalValTupleElems.proj {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} :
    ∀ {n : Nat} {T : TupleSem} {vT : TupleTail0 prog n T}
      {es : List Val} {x : T.Carrier} {cs : List CVal}
      (_hElems : EvalValTupleElems prog Δ lvl ρ vT es x cs)
      {ix : Nat} (hIx : ix < n) {e : Val} (_hGet : es[ix]? = some e),
      ∃ c, cs[ix]? = some c ∧
        EvalValSem prog Δ lvl ρ e
          (SemTy.ofSorted (tupleTailProjTy vT ix hIx x))
          (tupleTailProjVal vT ix hIx x) c
  | _, _, _, _, _, _, hElems, ix, hIx, e, hGet => by
    cases hElems with
    | last hRaw hT hV =>
      cases ix with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet
        subst hGet
        exact ⟨_, rfl, ⟨_, _, hRaw, hT, hV⟩⟩
      | succ k => omega
    | cons hRaw hT hV hTail =>
      cases ix with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet
        subst hGet
        exact ⟨_, rfl, ⟨_, _, hRaw, hT, hV⟩⟩
      | succ k =>
        simp only [List.getElem?_cons_succ] at hGet
        obtain ⟨c, hGetC, hEv⟩ :=
          EvalValTupleElems.proj hTail (Nat.lt_of_succ_lt_succ hIx) hGet
        exact ⟨c, by simpa using hGetC, hEv⟩

private theorem evalValTupleElems_map_raw {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {f : Val → Val}
    {e1 e2 : Val} {eRest : List Val} {T : TupleSem} :
    ∀ {n1 : Nat} {n2 : Nat} (_hN : n1 = n2)
      {vT1 : TupleTail0 prog (n1 + 2) T} {x : T.Carrier} {cs : List CVal},
      n2 = (List.map f eRest).length →
      EvalValTupleElems prog Δ lvl ρ vT1
        (f e1 :: f e2 :: List.map f eRest) x cs →
      ∃ (B : SemTy prog) (svB : SemVal B),
        EvalValSemRaw prog Δ lvl ρ
          (.tupleLit (f e1 :: f e2 :: List.map f eRest))
          B svB (.tupleLit cs) ∧
        SemTyEquiv B (SemTy.ofSorted (SortedCode.mkTuple n1 vT1)) ∧
        SemValEquiv B (SemTy.ofSorted (SortedCode.mkTuple n1 vT1))
          svB ⟨⟨⟨x⟩⟩⟩
  | _, _, rfl, vT1, _, _, rfl, hElems =>
    ⟨SemTy.ofSorted (SortedCode.mkTuple _ vT1), ⟨⟨⟨_⟩⟩⟩,
      EvalValSemRaw.tupleLit
        (A := ⟨SemType.ofTuple _, .base (.tuple _ vT1)⟩)
        (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hElems trivial,
      SemTyEquiv.refl _, SemValEquiv.refl _ _⟩

mutual
  public theorem evalValSem_unrefineVal_target {prog : CProgram}
      {Δ : DefTable prog} {lvl : Nat} {ρ : Nat → SemEntry prog} :
      ∀ {v : Val} {B : SemTy prog} {bv : SemVal B} {c : CVal},
        IsPropTy B ∨ IsBaseTarget B →
        EvalValSem prog Δ lvl ρ v B bv c →
        EvalValSem prog Δ lvl ρ (unrefineVal v) B bv c
    | v, B, bv, c, hKind, hV => by
      rcases hKind with hProp | hTarget
      · exact evalValSem_isProp_replace hProp hV (fun _ hEv =>
          evalVal_unrefineVal hEv)
      · obtain ⟨T0, sv0, hRaw, hT, hV0⟩ := hV
        have hB : BaseValEquiv prog T0 B sv0 bv :=
          BaseValEquiv.ofEquiv hT hV0
        cases v with
        | refineMk v' _ =>
          cases hRaw with
          | ofProp _ _ =>
            exact False.elim (hB.toBaseEquiv.not_prop hTarget.1
              ⟨_, SemTyEquiv.refl _⟩)
          | refineMk hRv hTv hVv _ =>
            have hUn := BaseValEquiv.of_unrefine_target (SemTyEquiv.refl _)
              (SemValEquiv.refl _ _) hB hTarget
            have hSub : EvalValSem prog Δ lvl ρ v' B bv c :=
              ⟨_, _, hRv, SemTyEquiv.trans hTv hUn.1,
                SemValEquiv.trans hTv hUn.1 hVv hUn.2⟩
            simpa [unrefineVal] using
              evalValSem_unrefineVal_target (Or.inr hTarget) hSub
        | tupleLit es =>
          cases hRaw with
          | ofProp _ _ =>
            exact False.elim (hB.toBaseEquiv.not_prop hTarget.1
              ⟨_, SemTyEquiv.refl _⟩)
          | @tupleLit e1 e2 eRest _ _ vT x cs _ hTyEq hValEq hElems _ =>
            have hElemsU := evalValTupleElems_unrefineVal hElems
            have hUn := BaseValEquiv.of_unrefine_target (SemTyEquiv.refl _)
              (SemValEquiv.refl _ _) hB hTarget
            have hTupEq : SemTyEquiv
                (SemTy.ofSorted (SortedCode.mkTuple eRest.length vT)) B :=
              SemTyEquiv.trans (SemTyEquiv.symm hTyEq) hUn.1
            have hTupVal : SemValEquiv
                (SemTy.ofSorted (SortedCode.mkTuple eRest.length vT)) B
                ⟨⟨⟨x⟩⟩⟩ bv :=
              SemValEquiv.trans (SemTyEquiv.symm hTyEq) hUn.1
                (SemValEquiv.symm hTyEq hValEq) hUn.2
            obtain ⟨_, _, hRawU, hTEq', hVEq'⟩ := evalValTupleElems_map_raw
              rfl (by simp) hElemsU
            exact ⟨_, _, by simpa [unrefineVal] using hRawU,
              SemTyEquiv.trans hTEq' hTupEq,
              SemValEquiv.trans hTEq' hTupEq hVEq' hTupVal⟩
        | neu n =>
          cases hRaw with
          | ofProp _ _ =>
            exact False.elim (hB.toBaseEquiv.not_prop hTarget.1
              ⟨_, SemTyEquiv.refl _⟩)
          | neu hN =>
            simpa [unrefineVal] using hN.to_unrefine_valSem hB
          | unrefineNeu hN hTt hVt =>
            have hBaseEq := BaseValEquiv.equiv_of_baseView_notProp hB hTarget.1
            have hBTt : BaseValEquiv prog _ B _ bv :=
              (BaseValEquiv.ofUnrefine _).transLeft hTt hVt
                |>.transRight hBaseEq.1 hBaseEq.2
            simpa [unrefineVal] using hN.to_unrefine_valSem hBTt
        | space _ | cap | intTy _ | unitTy | unitLit | boolTy | boolLit _
        | neverTy | capRef _ | pi _ _ _ _ | lam _ | intLit _ | tupleTy _ _ _
        | refineTy _ _ | liftTy _ _ | lift _ | prop | propTrue | propAnd _ _
        | isTrue _ | trueIntro =>
          simpa [unrefineVal] using evalValSem_unrefine_atom hRaw hB hTarget.1
            (by intro n h; cases h) (by intro x p h; cases h)
            (by intro es h; cases h)
  termination_by v _ _ _ _ _ => sizeOf v

  public theorem evalValTupleElems_unrefineVal {prog : CProgram}
      {Δ : DefTable prog} {lvl : Nat} {ρ : Nat → SemEntry prog} :
      ∀ {n : Nat} {T : TupleSem} {vT : TupleTail0 prog n T}
        {es : List Val} {x : T.Carrier} {cs : List CVal},
        EvalValTupleElems prog Δ lvl ρ vT es x cs →
        EvalValTupleElems prog Δ lvl ρ vT (es.map unrefineVal) x cs
    | _, _, vT, es, _, _, hElems => by
      match hElems with
      | .last (vA := vA) hRaw hT hV =>
        have hKind : IsPropTy (SemTy.ofSorted (.s0 ⟨_, .base vA⟩)) ∨
            IsBaseTarget (SemTy.ofSorted (.s0 ⟨_, .base vA⟩)) := by
          by_cases hP : IsPropTy (SemTy.ofSorted (.s0 ⟨_, .base vA⟩))
          · exact Or.inl hP
          · exact Or.inr (IsBaseTarget.baseView hP)
        obtain ⟨_, _, hRawU, hTU, hVU⟩ :=
          evalValSem_unrefineVal_target hKind ⟨_, _, hRaw, hT, hV⟩
        simpa using EvalValTupleElems.last hRawU hTU hVU
      | .cons (vA := vA) hRaw hT hV hTail =>
        have hKind : IsPropTy (SemTy.ofSorted (.s0 ⟨_, .base vA⟩)) ∨
            IsBaseTarget (SemTy.ofSorted (.s0 ⟨_, .base vA⟩)) := by
          by_cases hP : IsPropTy (SemTy.ofSorted (.s0 ⟨_, .base vA⟩))
          · exact Or.inl hP
          · exact Or.inr (IsBaseTarget.baseView hP)
        obtain ⟨_, _, hRawU, hTU, hVU⟩ :=
          evalValSem_unrefineVal_target hKind ⟨_, _, hRaw, hT, hV⟩
        simpa using EvalValTupleElems.cons hRawU hTU hVU
          (evalValTupleElems_unrefineVal hTail)
  termination_by _ _ _ es _ _ _ => sizeOf es
end

mutual
  public theorem evalValSem_unrefineForConv_target {prog : CProgram}
      {Δ : DefTable prog} {lvl : Nat} {ρ : Nat → SemEntry prog} :
      ∀ {v : Val} {B : SemTy prog} {bv : SemVal B} {c : CVal},
        IsPropTy B ∨ IsBaseTarget B →
        EvalValSem prog Δ lvl ρ v B bv c →
        EvalValSem prog Δ lvl ρ (unrefineForConv v) B bv c
    | v, B, bv, c, hKind, hV => by
      rcases hKind with hProp | hTarget
      · exact evalValSem_isProp_replace hProp hV (fun _ hEv =>
          evalVal_unrefineForConv hEv)
      · obtain ⟨T0, sv0, hRaw, hT, hV0⟩ := hV
        have hB : BaseValEquiv prog T0 B sv0 bv :=
          BaseValEquiv.ofEquiv hT hV0
        cases v with
        | refineMk v' _ =>
          cases hRaw with
          | ofProp _ _ =>
            exact False.elim (hB.toBaseEquiv.not_prop hTarget.1
              ⟨_, SemTyEquiv.refl _⟩)
          | refineMk hRv hTv hVv _ =>
            have hUn := BaseValEquiv.of_unrefine_target (SemTyEquiv.refl _)
              (SemValEquiv.refl _ _) hB hTarget
            have hSub : EvalValSem prog Δ lvl ρ v' B bv c :=
              ⟨_, _, hRv, SemTyEquiv.trans hTv hUn.1,
                SemValEquiv.trans hTv hUn.1 hVv hUn.2⟩
            simpa [unrefineForConv] using
              evalValSem_unrefineForConv_target (Or.inr hTarget) hSub
        | tupleLit es =>
          cases hRaw with
          | ofProp _ _ =>
            exact False.elim (hB.toBaseEquiv.not_prop hTarget.1
              ⟨_, SemTyEquiv.refl _⟩)
          | @tupleLit e1 e2 eRest _ _ vT x cs _ hTyEq hValEq hElems _ =>
            have hElemsU := evalValTupleElems_unrefineForConv hElems
            have hUn := BaseValEquiv.of_unrefine_target (SemTyEquiv.refl _)
              (SemValEquiv.refl _ _) hB hTarget
            have hTupEq : SemTyEquiv
                (SemTy.ofSorted (SortedCode.mkTuple eRest.length vT)) B :=
              SemTyEquiv.trans (SemTyEquiv.symm hTyEq) hUn.1
            have hTupVal : SemValEquiv
                (SemTy.ofSorted (SortedCode.mkTuple eRest.length vT)) B
                ⟨⟨⟨x⟩⟩⟩ bv :=
              SemValEquiv.trans (SemTyEquiv.symm hTyEq) hUn.1
                (SemValEquiv.symm hTyEq hValEq) hUn.2
            obtain ⟨_, _, hRawU, hTEq', hVEq'⟩ := evalValTupleElems_map_raw
              rfl (by simp) hElemsU
            exact ⟨_, _, by simpa [unrefineForConv] using hRawU,
              SemTyEquiv.trans hTEq' hTupEq,
              SemValEquiv.trans hTEq' hTupEq hVEq' hTupVal⟩
        | neu n =>
          cases hRaw with
          | ofProp _ _ =>
            exact False.elim (hB.toBaseEquiv.not_prop hTarget.1
              ⟨_, SemTyEquiv.refl _⟩)
          | neu hN =>
            obtain ⟨T', sv', hN', hB'⟩ :=
              evalNeuSem_stripUnrefineNeu hN hB hTarget.1
            simpa [unrefineForConv] using hN'.to_unrefine_valSem hB'
          | unrefineNeu hN hTt hVt =>
            have hBaseEq := BaseValEquiv.equiv_of_baseView_notProp hB hTarget.1
            have hBTt : BaseValEquiv prog _ B _ bv :=
              (BaseValEquiv.ofUnrefine _).transLeft hTt hVt
                |>.transRight hBaseEq.1 hBaseEq.2
            obtain ⟨T', sv', hN', hB'⟩ :=
              evalNeuSem_stripUnrefineNeu hN hBTt hTarget.1
            simpa [unrefineForConv] using hN'.to_unrefine_valSem hB'
        | space _ | cap | intTy _ | unitTy | unitLit | boolTy | boolLit _
        | neverTy | capRef _ | pi _ _ _ _ | lam _ | intLit _ | tupleTy _ _ _
        | refineTy _ _ | liftTy _ _ | lift _ | prop | propTrue | propAnd _ _
        | isTrue _ | trueIntro =>
          simpa [unrefineForConv] using evalValSem_unrefine_atom hRaw hB
            hTarget.1 (by intro n h; cases h) (by intro x p h; cases h)
            (by intro es h; cases h)
  termination_by v _ _ _ _ _ => sizeOf v

  public theorem evalValTupleElems_unrefineForConv {prog : CProgram}
      {Δ : DefTable prog} {lvl : Nat} {ρ : Nat → SemEntry prog} :
      ∀ {n : Nat} {T : TupleSem} {vT : TupleTail0 prog n T}
        {es : List Val} {x : T.Carrier} {cs : List CVal},
        EvalValTupleElems prog Δ lvl ρ vT es x cs →
        EvalValTupleElems prog Δ lvl ρ vT (es.map unrefineForConv) x cs
    | _, _, vT, es, _, _, hElems => by
      match hElems with
      | .last (vA := vA) hRaw hT hV =>
        have hKind : IsPropTy (SemTy.ofSorted (.s0 ⟨_, .base vA⟩)) ∨
            IsBaseTarget (SemTy.ofSorted (.s0 ⟨_, .base vA⟩)) := by
          by_cases hP : IsPropTy (SemTy.ofSorted (.s0 ⟨_, .base vA⟩))
          · exact Or.inl hP
          · exact Or.inr (IsBaseTarget.baseView hP)
        obtain ⟨_, _, hRawU, hTU, hVU⟩ :=
          evalValSem_unrefineForConv_target hKind ⟨_, _, hRaw, hT, hV⟩
        simpa using EvalValTupleElems.last hRawU hTU hVU
      | .cons (vA := vA) hRaw hT hV hTail =>
        have hKind : IsPropTy (SemTy.ofSorted (.s0 ⟨_, .base vA⟩)) ∨
            IsBaseTarget (SemTy.ofSorted (.s0 ⟨_, .base vA⟩)) := by
          by_cases hP : IsPropTy (SemTy.ofSorted (.s0 ⟨_, .base vA⟩))
          · exact Or.inl hP
          · exact Or.inr (IsBaseTarget.baseView hP)
        obtain ⟨_, _, hRawU, hTU, hVU⟩ :=
          evalValSem_unrefineForConv_target hKind ⟨_, _, hRaw, hT, hV⟩
        simpa using EvalValTupleElems.cons hRawU hTU hVU
          (evalValTupleElems_unrefineForConv hTail)
  termination_by _ _ _ es _ _ _ => sizeOf es
end

private theorem unrefineForConv_not_refineMk :
    ∀ (v x p : Val), unrefineForConv v ≠ .refineMk x p
  | .refineMk v' _, x, p => by
    simpa [unrefineForConv] using unrefineForConv_not_refineMk v' x p
  | .tupleLit _, _, _ => by simp [unrefineForConv]
  | .neu _, _, _ => by simp [unrefineForConv]
  | .space _, _, _ | .cap, _, _ | .intTy _, _, _ | .unitTy, _, _
  | .unitLit, _, _ | .boolTy, _, _ | .boolLit _, _, _ | .neverTy, _, _
  | .capRef _, _, _ | .pi _ _ _ _, _, _ | .lam _, _, _ | .intLit _, _, _
  | .tupleTy _ _ _, _, _ | .refineTy _ _, _, _ | .liftTy _ _, _, _
  | .lift _, _, _ | .prop, _, _ | .propTrue, _, _ | .propAnd _ _, _, _
  | .isTrue _, _, _ | .trueIntro, _, _ => by simp [unrefineForConv]

private theorem semTyEquiv_s0_base_false {prog : CProgram}
    {t1 t2 : Space0Ty prog}
    (h1 : t1.2.propOf = none) (h2 : t2.2.propOf = none)
    (hNotBase : ¬ BaseEq0 t1.2.baseView t2.2.baseView) :
    ¬ SemTyEquiv (SemTy.ofSorted (.s0 t1)) (SemTy.ofSorted (.s0 t2)) := by
  intro hEq
  have h1Not : ¬ IsPropTy (SemTy.ofSorted (SortedCode.s0 t1)) := by
    intro ⟨p, hp⟩
    have h := (IsPropTy.code_iff (SortedCode.s0 t1).toCode).mp ⟨p, hp⟩
    rw [SortedCode.asProp_isSome_s0, h1] at h; cases h
  have hB := SortedCode.mkBaseOf_equiv_notProp h1Not hEq
  have hb1 : t1.view.baseView.propOf = none := by
    rcases t1 with ⟨_, v1⟩
    cases v1 with
    | base b1 => exact h1
    | refine b1 _ =>
      cases hB1 : b1.propOf with
      | none => exact hB1
      | some _ => simp [TyView0.propOf, hB1] at h1
  have hb2 : t2.view.baseView.propOf = none := by
    rcases t2 with ⟨_, v2⟩
    cases v2 with
    | base b2 => exact h2
    | refine b2 _ =>
      cases hB2 : b2.propOf with
      | none => exact hB2
      | some _ => simp [TyView0.propOf, hB2] at h2
  dsimp only [SemTyEquiv, SemTy.ofSorted, SortedCode.mkBaseOf,
    Space0Ty.baseOf, TyView0.propOf, SortedCode.toCode, layer2, layer1,
    nextLayer, NextEq, NextEqLower, layer0, Eq0P, Eq0] at hB
  rw [hb1, hb2] at hB
  exact hNotBase hB

private theorem semValEquiv_int_inj {prog : CProgram} {t1 t2 : IntType}
    {b1 : BitVec t1.width.bits} {b2 : BitVec t2.width.bits}
    (hT : SemTyEquiv (SemTy.int (prog := prog) t1) (SemTy.int t2))
    (hV : SemValEquiv (SemTy.int (prog := prog) t1) (SemTy.int t2)
      (SemVal.mkInt b1) (SemVal.mkInt b2)) :
    ∃ hEq : t1 = t2, hEq ▸ b1 = b2 := by
  dsimp only [SemTyEquiv, SemTy.int, SemTy.ofSorted, SortedCode.toCode,
    layer2, layer1, nextLayer, NextEq, NextEqLower, layer0, Eq0P, Eq0,
    TyView0.propOf, BaseView0.propOf, BaseEq0] at hT
  subst hT
  dsimp only [SemValEquiv, SemTy.int, SemTy.ofSorted, SortedCode.toCode,
    layer2, layer1, nextLayer, NextValEq, NextValEqLower, layer0, ValEq0P,
    ValEq0, TyView0.propOf, BaseView0.propOf, BaseValEq0, SemVal.mkInt] at hV
  exact hV

private theorem semValEquiv_bool_inj {prog : CProgram} {b1 b2 : Bool}
    (hV : SemValEquiv (SemTy.bool (prog := prog)) SemTy.bool
      (SemVal.mkBool b1) (SemVal.mkBool b2)) :
    b1 = b2 := by
  dsimp only [SemValEquiv, SemTy.bool, SemTy.ofSorted, SortedCode.toCode,
    layer2, layer1, nextLayer, NextValEq, NextValEqLower, layer0, ValEq0P,
    ValEq0, TyView0.propOf, BaseView0.propOf, BaseValEq0, SemVal.mkBool] at hV
  exact hV

public theorem evalValSem_intLit_of_unrefineForConv {prog : CProgram}
    {Δ : DefTable prog} {lvl : Nat} {ρ : Nat → SemEntry prog}
    {v : Val} {ty : IntType} {bv : BitVec ty.width.bits} {c : CVal}
    (hV : EvalValSem prog Δ lvl ρ v (SemTy.int ty) (SemVal.mkInt bv) c) :
    (∃ w : IntVal, unrefineForConv v = .intLit w ∧
      w.ty = ty ∧ c = .intLit w ∧
      ∃ hTy : w.ty = ty, hTy ▸ w.bits = bv) ∨
    (∃ n T0 sv0, unrefineForConv v = .neu n ∧
      EvalNeuSem prog Δ lvl ρ n T0 sv0 c ∧
      BaseValEquiv prog T0 (SemTy.int ty) sv0 (SemVal.mkInt bv)) := by
  have hTarget : IsBaseTarget (SemTy.int (prog := prog) ty) :=
    IsBaseTarget.baseView (not_isPropTy_int ty)
  obtain ⟨T0, sv0, hRaw, hT, hV0⟩ :=
    evalValSem_unrefineForConv_target (Or.inr hTarget) hV
  generalize hUeq : unrefineForConv v = u at hRaw
  cases hRaw with
  | ofProp _ _ =>
    exact False.elim (not_isPropTy_int ty
      ((IsPropTy.of_equiv hT) ⟨_, SemTyEquiv.refl _⟩))
  | trueIntro =>
    exact False.elim (not_isPropTy_int ty
      ((IsPropTy.of_equiv hT) ⟨_, SemTyEquiv.refl _⟩))
  | space0 | space1 | prop | propTrue | intTy _ | unitTy | boolTy | neverTy
  | isTrue _ _ _ | propAndTrueLeft _ _ _ _ _ _ _ _
  | propAndVar1True _ _ _ _ _ _ _ _ | propAndVar1 _ _ _ _ _ _ _
  | propAnd _ _ _ _ _ _ _ | pi _ _ _ _ _ | tupleTy _ _ | tupleTyBase _ _
  | refineTy _ _ _ _ _ | liftTy _ _ _ =>
    exact False.elim (not_semTyEquiv_s0_sortTy _ _ hT.symm)
  | unitLit =>
    exact False.elim (semTyEquiv_s0_base_false (t1 := ⟨_, .base .unit⟩)
      (t2 := ⟨_, .base (.int ty)⟩) rfl rfl
      (by simp [TyView0.baseView, BaseEq0]) hT)
  | boolLit _ =>
    exact False.elim (semTyEquiv_s0_base_false (t1 := ⟨_, .base .bool⟩)
      (t2 := ⟨_, .base (.int ty)⟩) rfl rfl
      (by simp [TyView0.baseView, BaseEq0]) hT)
  | @lam _ _ _ _ _ A0 B0 _ _ _ _ =>
    have hBase := BaseValEquiv.equiv_of_pi_notProp
      (BaseValEquiv.ofEquiv hT hV0) (not_isPropTy_int ty)
    have hNotAll : ¬ ∀ a, ((layer2 prog).asProp (B0 a).toCode).isSome := by
      intro hAll
      obtain ⟨_, hP, _⟩ := SortedCode.mkPi_asProp A0 B0 hAll
      exact not_isPropTy_int ty
        ((IsPropTy.of_equiv hBase.1)
          ((IsPropTy.code_iff (A0.mkPi B0).toCode).mpr (by rw [hP]; rfl)))
    obtain ⟨pv, hPi, _⟩ := SortedCode.mkPi_asPi A0 B0 hNotAll
    have hIff := ((layer2 prog).eq_pi_iff pv hPi).mp hBase.1
    have hNone : (layer2 prog).asPi (SortedCode.s0 ⟨SemType.int ty,
        .base (.int ty)⟩).toCode = none := by
      simp [SortedCode.toCode, layer2, layer1, nextLayer, nextAsPi, layer0,
        layer0AsPi, Ty0OrP.asPi, BaseView0.asPi]
    rw [hNone] at hIff; cases hIff
  | lift _ _ _ =>
    obtain ⟨lv, hL, _⟩ := SortedCode.mkLift_asLift _ _ _
    have hIff := ((layer2 prog).eq_lift_iff lv hL).mp hT
    have hNone : (layer2 prog).asLift (SortedCode.s0 ⟨SemType.int ty,
        .base (.int ty)⟩).toCode = none := by
      simp [SortedCode.toCode, layer2, layer1, nextLayer, nextAsLift, layer0,
        layer0AsLift, Ty0OrP.asLift, BaseView0.asLift]
    rw [hNone] at hIff; cases hIff
  | @tupleLit _ _ eRest _ _ vT _ _ _ hTyEq _ _ _ =>
    have hUn := BaseValEquiv.of_unrefine_target (SemTyEquiv.refl _)
      (SemValEquiv.refl _ _) (BaseValEquiv.ofEquiv hT hV0) hTarget
    have hTupEq := SemTyEquiv.trans (SemTyEquiv.symm hTyEq) hUn.1
    exact False.elim (semTyEquiv_s0_base_false
      (t1 := ⟨_, .base (.tuple eRest.length vT)⟩)
      (t2 := ⟨_, .base (.int ty)⟩) rfl rfl
      (by simp [TyView0.baseView, BaseEq0]) hTupEq)
  | refineMk _ _ _ _ =>
    exact False.elim (unrefineForConv_not_refineMk v _ _ hUeq)
  | intLit w =>
    obtain ⟨hTy, hBits⟩ := semValEquiv_int_inj hT hV0
    exact Or.inl ⟨w, rfl, hTy, rfl, hTy, hBits⟩
  | neu hN =>
    exact Or.inr ⟨_, _, _, rfl, hN, BaseValEquiv.ofEquiv hT hV0⟩
  | unrefineNeu hN hTt hVt =>
    exact Or.inr ⟨_, _, _, rfl, hN,
      (BaseValEquiv.ofUnrefine _).transLeft hTt hVt |>.transRight hT hV0⟩

public theorem evalValSem_boolLit_of_unrefineForConv {prog : CProgram}
    {Δ : DefTable prog} {lvl : Nat} {ρ : Nat → SemEntry prog}
    {v : Val} {b : Bool} {c : CVal}
    (hV : EvalValSem prog Δ lvl ρ v SemTy.bool (SemVal.mkBool b) c) :
    (unrefineForConv v = .boolLit b ∧ c = .bool b) ∨
    (∃ n T0 sv0, unrefineForConv v = .neu n ∧
      EvalNeuSem prog Δ lvl ρ n T0 sv0 c ∧
      BaseValEquiv prog T0 SemTy.bool sv0 (SemVal.mkBool b)) := by
  have hTarget : IsBaseTarget (SemTy.bool (prog := prog)) :=
    IsBaseTarget.baseView not_isPropTy_bool
  obtain ⟨T0, sv0, hRaw, hT, hV0⟩ :=
    evalValSem_unrefineForConv_target (Or.inr hTarget) hV
  generalize hUeq : unrefineForConv v = u at hRaw
  cases hRaw with
  | ofProp _ _ =>
    exact False.elim (not_isPropTy_bool
      ((IsPropTy.of_equiv hT) ⟨_, SemTyEquiv.refl _⟩))
  | trueIntro =>
    exact False.elim (not_isPropTy_bool
      ((IsPropTy.of_equiv hT) ⟨_, SemTyEquiv.refl _⟩))
  | space0 | space1 | prop | propTrue | intTy _ | unitTy | boolTy | neverTy
  | isTrue _ _ _ | propAndTrueLeft _ _ _ _ _ _ _ _
  | propAndVar1True _ _ _ _ _ _ _ _ | propAndVar1 _ _ _ _ _ _ _
  | propAnd _ _ _ _ _ _ _ | pi _ _ _ _ _ | tupleTy _ _ | tupleTyBase _ _
  | refineTy _ _ _ _ _ | liftTy _ _ _ =>
    exact False.elim (not_semTyEquiv_s0_sortTy _ _ hT.symm)
  | unitLit =>
    exact False.elim (semTyEquiv_s0_base_false (t1 := ⟨_, .base .unit⟩)
      (t2 := ⟨_, .base .bool⟩) rfl rfl
      (by simp [TyView0.baseView, BaseEq0]) hT)
  | intLit w =>
    exact False.elim (semTyEquiv_s0_base_false
      (t1 := ⟨_, .base (.int w.ty)⟩)
      (t2 := ⟨_, .base .bool⟩) rfl rfl
      (by simp [TyView0.baseView, BaseEq0]) hT)
  | @lam _ _ _ _ _ A0 B0 _ _ _ _ =>
    have hBase := BaseValEquiv.equiv_of_pi_notProp
      (BaseValEquiv.ofEquiv hT hV0) not_isPropTy_bool
    have hNotAll : ¬ ∀ a, ((layer2 prog).asProp (B0 a).toCode).isSome := by
      intro hAll
      obtain ⟨_, hP, _⟩ := SortedCode.mkPi_asProp A0 B0 hAll
      exact not_isPropTy_bool
        ((IsPropTy.of_equiv hBase.1)
          ((IsPropTy.code_iff (A0.mkPi B0).toCode).mpr (by rw [hP]; rfl)))
    obtain ⟨pv, hPi, _⟩ := SortedCode.mkPi_asPi A0 B0 hNotAll
    have hIff := ((layer2 prog).eq_pi_iff pv hPi).mp hBase.1
    have hNone : (layer2 prog).asPi (SortedCode.s0 ⟨SemType.bool,
        .base .bool⟩).toCode = none := by
      simp [SortedCode.toCode, layer2, layer1, nextLayer, nextAsPi, layer0,
        layer0AsPi, Ty0OrP.asPi, BaseView0.asPi]
    rw [hNone] at hIff; cases hIff
  | lift _ _ _ =>
    obtain ⟨lv, hL, _⟩ := SortedCode.mkLift_asLift _ _ _
    have hIff := ((layer2 prog).eq_lift_iff lv hL).mp hT
    have hNone : (layer2 prog).asLift (SortedCode.s0 ⟨SemType.bool,
        .base .bool⟩).toCode = none := by
      simp [SortedCode.toCode, layer2, layer1, nextLayer, nextAsLift, layer0,
        layer0AsLift, Ty0OrP.asLift, BaseView0.asLift]
    rw [hNone] at hIff; cases hIff
  | @tupleLit _ _ eRest _ _ vT _ _ _ hTyEq _ _ _ =>
    have hUn := BaseValEquiv.of_unrefine_target (SemTyEquiv.refl _)
      (SemValEquiv.refl _ _) (BaseValEquiv.ofEquiv hT hV0) hTarget
    have hTupEq := SemTyEquiv.trans (SemTyEquiv.symm hTyEq) hUn.1
    exact False.elim (semTyEquiv_s0_base_false
      (t1 := ⟨_, .base (.tuple eRest.length vT)⟩)
      (t2 := ⟨_, .base .bool⟩) rfl rfl
      (by simp [TyView0.baseView, BaseEq0]) hTupEq)
  | refineMk _ _ _ _ =>
    exact False.elim (unrefineForConv_not_refineMk v _ _ hUeq)
  | boolLit b' =>
    have hEq := semValEquiv_bool_inj hV0
    subst hEq
    exact Or.inl ⟨rfl, rfl⟩
  | neu hN =>
    exact Or.inr ⟨_, _, _, rfl, hN, BaseValEquiv.ofEquiv hT hV0⟩
  | unrefineNeu hN hTt hVt =>
    exact Or.inr ⟨_, _, _, rfl, hN,
      (BaseValEquiv.ofUnrefine _).transLeft hTt hVt |>.transRight hT hV0⟩

public theorem evalValSem_unitLit_of_unrefineForConv {prog : CProgram}
    {Δ : DefTable prog} {lvl : Nat} {ρ : Nat → SemEntry prog}
    {v : Val} {c : CVal}
    (hV : EvalValSem prog Δ lvl ρ v SemTy.unit SemVal.mkUnit c) :
    (unrefineForConv v = .unitLit ∧ c = .unit) ∨
    (∃ n T0 sv0, unrefineForConv v = .neu n ∧
      EvalNeuSem prog Δ lvl ρ n T0 sv0 c ∧
      BaseValEquiv prog T0 SemTy.unit sv0 SemVal.mkUnit) := by
  have hTarget : IsBaseTarget (SemTy.unit (prog := prog)) :=
    IsBaseTarget.baseView not_isPropTy_unit
  obtain ⟨T0, sv0, hRaw, hT, hV0⟩ :=
    evalValSem_unrefineForConv_target (Or.inr hTarget) hV
  generalize hUeq : unrefineForConv v = u at hRaw
  cases hRaw with
  | ofProp _ _ =>
    exact False.elim (not_isPropTy_unit
      ((IsPropTy.of_equiv hT) ⟨_, SemTyEquiv.refl _⟩))
  | trueIntro =>
    exact False.elim (not_isPropTy_unit
      ((IsPropTy.of_equiv hT) ⟨_, SemTyEquiv.refl _⟩))
  | space0 | space1 | prop | propTrue | intTy _ | unitTy | boolTy | neverTy
  | isTrue _ _ _ | propAndTrueLeft _ _ _ _ _ _ _ _
  | propAndVar1True _ _ _ _ _ _ _ _ | propAndVar1 _ _ _ _ _ _ _
  | propAnd _ _ _ _ _ _ _ | pi _ _ _ _ _ | tupleTy _ _ | tupleTyBase _ _
  | refineTy _ _ _ _ _ | liftTy _ _ _ =>
    exact False.elim (not_semTyEquiv_s0_sortTy _ _ hT.symm)
  | boolLit _ =>
    exact False.elim (semTyEquiv_s0_base_false (t1 := ⟨_, .base .bool⟩)
      (t2 := ⟨_, .base .unit⟩) rfl rfl
      (by simp [TyView0.baseView, BaseEq0]) hT)
  | intLit w =>
    exact False.elim (semTyEquiv_s0_base_false
      (t1 := ⟨_, .base (.int w.ty)⟩)
      (t2 := ⟨_, .base .unit⟩) rfl rfl
      (by simp [TyView0.baseView, BaseEq0]) hT)
  | @lam _ _ _ _ _ A0 B0 _ _ _ _ =>
    have hBase := BaseValEquiv.equiv_of_pi_notProp
      (BaseValEquiv.ofEquiv hT hV0) not_isPropTy_unit
    have hNotAll : ¬ ∀ a, ((layer2 prog).asProp (B0 a).toCode).isSome := by
      intro hAll
      obtain ⟨_, hP, _⟩ := SortedCode.mkPi_asProp A0 B0 hAll
      exact not_isPropTy_unit
        ((IsPropTy.of_equiv hBase.1)
          ((IsPropTy.code_iff (A0.mkPi B0).toCode).mpr (by rw [hP]; rfl)))
    obtain ⟨pv, hPi, _⟩ := SortedCode.mkPi_asPi A0 B0 hNotAll
    have hIff := ((layer2 prog).eq_pi_iff pv hPi).mp hBase.1
    have hNone : (layer2 prog).asPi (SortedCode.s0 ⟨SemType.unit,
        .base .unit⟩).toCode = none := by
      simp [SortedCode.toCode, layer2, layer1, nextLayer, nextAsPi, layer0,
        layer0AsPi, Ty0OrP.asPi, BaseView0.asPi]
    rw [hNone] at hIff; cases hIff
  | lift _ _ _ =>
    obtain ⟨lv, hL, _⟩ := SortedCode.mkLift_asLift _ _ _
    have hIff := ((layer2 prog).eq_lift_iff lv hL).mp hT
    have hNone : (layer2 prog).asLift (SortedCode.s0 ⟨SemType.unit,
        .base .unit⟩).toCode = none := by
      simp [SortedCode.toCode, layer2, layer1, nextLayer, nextAsLift, layer0,
        layer0AsLift, Ty0OrP.asLift, BaseView0.asLift]
    rw [hNone] at hIff; cases hIff
  | @tupleLit _ _ eRest _ _ vT _ _ _ hTyEq _ _ _ =>
    have hUn := BaseValEquiv.of_unrefine_target (SemTyEquiv.refl _)
      (SemValEquiv.refl _ _) (BaseValEquiv.ofEquiv hT hV0) hTarget
    have hTupEq := SemTyEquiv.trans (SemTyEquiv.symm hTyEq) hUn.1
    exact False.elim (semTyEquiv_s0_base_false
      (t1 := ⟨_, .base (.tuple eRest.length vT)⟩)
      (t2 := ⟨_, .base .unit⟩) rfl rfl
      (by simp [TyView0.baseView, BaseEq0]) hTupEq)
  | refineMk _ _ _ _ =>
    exact False.elim (unrefineForConv_not_refineMk v _ _ hUeq)
  | unitLit => exact Or.inl ⟨rfl, rfl⟩
  | neu hN =>
    exact Or.inr ⟨_, _, _, rfl, hN, BaseValEquiv.ofEquiv hT hV0⟩
  | unrefineNeu hN hTt hVt =>
    exact Or.inr ⟨_, _, _, rfl, hN,
      (BaseValEquiv.ofUnrefine _).transLeft hTt hVt |>.transRight hT hV0⟩

public theorem evalValSem_lift_of_unrefineForConv {prog : CProgram}
    {Δ : DefTable prog} {lvl : Nat} {ρ : Nat → SemEntry prog}
    {sA sO : TySort} {delta : Nat} {A : SortedCode prog sA}
    {hLift : TySort.liftSort delta sA = some sO}
    {x : SemVal (SemTy.ofSorted (SortedCode.mkLift delta A hLift))}
    {v : Val} {cA : CVal}
    (hV : EvalValSem prog Δ lvl ρ v
      (SemTy.ofSorted (SortedCode.mkLift delta A hLift)) x (.lift cA)) :
    (∃ iv, unrefineForConv v = .lift iv ∧
      EvalValSem prog Δ lvl ρ iv (SemTy.ofSorted A)
        (SortedCode.mkLift_down x) cA) ∨
    (∃ n T0 sv0, unrefineForConv v = .neu n ∧
      EvalNeuSem prog Δ lvl ρ n T0 sv0 (.lift cA) ∧
      BaseValEquiv prog T0
        (SemTy.ofSorted (SortedCode.mkLift delta A hLift)) sv0 x) := by
  have hTarget := IsBaseTarget.mkLift delta A hLift
  obtain ⟨T0, sv0, hRaw, hT, hV0⟩ :=
    evalValSem_unrefineForConv_target (Or.inr hTarget) hV
  generalize hUeq : unrefineForConv v = u at hRaw
  cases hRaw with
  | ofProp _ _ =>
    exact False.elim
      (hTarget.1 ((IsPropTy.of_equiv hT) ⟨_, SemTyEquiv.refl _⟩))
  | propAndTrueLeft _ _ _ _ _ _ _ hProp =>
    cases hProp
  | propAndVar1True _ _ _ _ _ hProp _ _ =>
    cases hProp
  | refineMk _ _ _ _ =>
    exact False.elim (unrefineForConv_not_refineMk v _ _ hUeq)
  | lift hIn hT0 hV0' =>
    have hInEq := SortedCode.mkLift_equiv_inv hT
    have hDown := SortedCode.mkLift_valEq_down hT hV0
    rw [SortedCode.mkLift_down_up] at hDown
    exact Or.inl ⟨_, rfl, ⟨_, _, hIn,
      SemTyEquiv.trans hT0 hInEq, SemValEquiv.trans hT0 hInEq hV0' hDown⟩⟩
  | neu hN =>
    exact Or.inr ⟨_, _, _, rfl, hN, BaseValEquiv.ofEquiv hT hV0⟩
  | unrefineNeu hN hTt hVt =>
    exact Or.inr ⟨_, _, _, rfl, hN,
      (BaseValEquiv.ofUnrefine _).transLeft hTt hVt |>.transRight hT hV0⟩

public theorem evalValSem_lam_of_unrefineForConv {prog : CProgram}
    {Δ : DefTable prog} {lvl : Nat} {ρ : Nat → SemEntry prog}
    {sA sB : TySort} {A : SortedCode prog sA}
    {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
    {f : SemVal (SemTy.ofSorted (SortedCode.mkPi A B))}
    {v : Val} {cl : CClosure}
    (hNot : ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkPi A B)))
    (hV : EvalValSem prog Δ lvl ρ v
      (SemTy.ofSorted (SortedCode.mkPi A B)) f (.lam cl)) :
    (∃ (sA0 sB0 : TySort) (A0 : SortedCode prog sA0)
      (B0 : SemVal (SemTy.ofSorted A0) → SortedCode prog sB0)
      (f0 : SemVal (SemTy.ofSorted (SortedCode.mkPi A0 B0)))
      (clEnv : List Val) (clBody : Term) (sEnv : List (SemEntry prog)),
      unrefineForConv v = .lam ⟨clEnv, clBody⟩ ∧
      EvalValListSem prog Δ lvl ρ clEnv sEnv ∧
      SemTyEquiv (SemTy.ofSorted (SortedCode.mkPi A0 B0))
        (SemTy.ofSorted (SortedCode.mkPi A B)) ∧
      SemValEquiv (SemTy.ofSorted (SortedCode.mkPi A0 B0))
        (SemTy.ofSorted (SortedCode.mkPi A B)) f0 f ∧
      (∀ (a0 : SemVal (SemTy.ofSorted A0)) (cA0 : CVal)
          (hRel0 : (SemTy.ofSorted A0).toSemType.valRel cA0 a0),
        ∃ cRes, SEval prog Δ
          (⟨SemTy.ofSorted A0, a0, cA0, hRel0⟩ :: sEnv)
          clBody (SemTy.ofSorted (B0 a0)) (SortedCode.mkPi_app f0 a0) cRes) ∧
      cl = { env := semEnvCvals sEnv, body := clBody }) ∨
    (∃ n T0 sv0, unrefineForConv v = .neu n ∧
      EvalNeuSem prog Δ lvl ρ n T0 sv0 (.lam cl) ∧
      BaseValEquiv prog T0 (SemTy.ofSorted (SortedCode.mkPi A B)) sv0 f) := by
  have hTarget := IsBaseTarget.mkPi A B hNot
  obtain ⟨T0, sv0, hRaw, hT, hV0⟩ :=
    evalValSem_unrefineForConv_target (Or.inr hTarget) hV
  generalize hUeq : unrefineForConv v = u at hRaw
  cases hRaw with
  | ofProp _ _ =>
    exact False.elim (hNot ((IsPropTy.of_equiv hT) ⟨_, SemTyEquiv.refl _⟩))
  | propAndTrueLeft _ _ _ _ _ _ _ hProp =>
    cases hProp
  | propAndVar1True _ _ _ _ _ hProp _ _ =>
    cases hProp
  | refineMk _ _ _ _ =>
    exact False.elim (unrefineForConv_not_refineMk v _ _ hUeq)
  | lam hEnv hBody =>
    exact Or.inl ⟨_, _, _, _, _, _, _, _, rfl, hEnv, hT, hV0,
      fun a0 cA0 hRel0 => ⟨_, hBody a0 cA0 hRel0⟩, rfl⟩
  | neu hN =>
    exact Or.inr ⟨_, _, _, rfl, hN, BaseValEquiv.ofEquiv hT hV0⟩
  | unrefineNeu hN hTt hVt =>
    exact Or.inr ⟨_, _, _, rfl, hN,
      (BaseValEquiv.ofUnrefine _).transLeft hTt hVt |>.transRight hT hV0⟩

private theorem evalNeuSem_boolNot_fallback {prog : CProgram}
    {Δ : DefTable prog} {lvl : Nat} {ρ : Nat → SemEntry prog}
    {n : Neutral} {T0 : SemTy prog} {sv0 : SemVal T0} {b : Bool}
    (hN : EvalNeuSem prog Δ lvl ρ n T0 sv0 (.bool b))
    (hB : BaseValEquiv prog T0 SemTy.bool sv0 (SemVal.mkBool b)) :
    EvalValSem prog Δ lvl ρ
      (.neu (.boolRec { env := [], body := .boolTy } n
        { env := [], body := .boolLit false }
        { env := [], body := .boolLit true }))
      SemTy.bool (SemVal.mkBool (!b)) (.bool (!b)) := by
  let M : SemVal (SemTy.bool (prog := prog)) → SortedCode prog .s0 :=
    fun _ => sortedBool prog
  have hM : ∀ b0 cB (hRel : SemTy.bool.toSemType.valRel cB b0),
      SEval prog Δ (⟨SemTy.bool, b0, cB, hRel⟩ :: []) .boolTy
        (SemTy.sortTy .s0) (M b0).pack .boolTy :=
    fun _ _ _ => SEval.ofRaw (.boolTy _)
  cases b with
  | false =>
    exact EvalValSem.ofRaw (.neu (.boolRecFalse (M := M) .nil hM hN hB .nil
      (SEval.ofRaw (.boolLit _ true))))
  | true =>
    exact EvalValSem.ofRaw (.neu (.boolRecTrue (M := M) .nil hM hN hB .nil
      (SEval.ofRaw (.boolLit _ false))))

private theorem boolNotVal_neu_boolRec_fallback
    (mEnv : List Val) (mBody : Term) (s : Neutral)
    (tEnv : List Val) (tBody : Term) (eEnv : List Val) (eBody : Term)
    (hNe : ¬ (mBody = .boolTy ∧ tBody = .boolLit false ∧
      eBody = .boolLit true)) :
    boolNotVal (.neu (.boolRec ⟨mEnv, mBody⟩ s ⟨tEnv, tBody⟩
      ⟨eEnv, eBody⟩)) =
    .neu (.boolRec { env := [], body := .boolTy }
      (.boolRec ⟨mEnv, mBody⟩ s ⟨tEnv, tBody⟩ ⟨eEnv, eBody⟩)
      { env := [], body := .boolLit false }
      { env := [], body := .boolLit true }) := by
  cases hm : mBody with
  | boolTy =>
    cases ht : tBody with
    | boolLit bT =>
      cases bT with
      | false =>
        cases he : eBody with
        | boolLit bE =>
          cases bE with
          | true => exact False.elim (hNe ⟨hm, ht, he⟩)
          | false => simp [boolNotVal, unrefineForConv, stripUnrefineNeu]
        | _ => simp [boolNotVal, unrefineForConv, stripUnrefineNeu]
      | true => simp [boolNotVal, unrefineForConv, stripUnrefineNeu]
    | _ => simp [boolNotVal, unrefineForConv, stripUnrefineNeu]
  | _ => simp [boolNotVal, unrefineForConv, stripUnrefineNeu]

public theorem evalNeuSem_boolNotVal {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} :
    ∀ {n : Neutral} {T0 : SemTy prog} {sv0 : SemVal T0} {b : Bool},
      EvalNeuSem prog Δ lvl ρ n T0 sv0 (.bool b) →
      BaseValEquiv prog T0 SemTy.bool sv0 (SemVal.mkBool b) →
      EvalValSem prog Δ lvl ρ (boolNotVal (.neu n)) SemTy.bool
        (SemVal.mkBool (!b)) (.bool (!b))
  | .unrefine n', T0, sv0, b, hN, hB => by
    cases hN with
    | @unrefine _ A Tt t0 sv _ hN' hTt hVt =>
      have hBTt : BaseValEquiv prog Tt SemTy.bool t0 (SemVal.mkBool b) := by
        have hEq := BaseValEquiv.equiv_of_baseView_notProp hB not_isPropTy_bool
        exact (BaseValEquiv.ofUnrefine (A := A) sv).transLeft hTt hVt
          |>.transRight hEq.1 hEq.2
      simpa [boolNotVal, unrefineForConv, stripUnrefineNeu] using
        evalNeuSem_boolNotVal hN' hBTt
    | recApp =>
      exfalso
      exact foldl_app_head_ne (by assumption)
        (fun _ _ h => by cases h) (fun h => by cases h)
  | .primBin op ty l r, T0, sv0, b, hN, hB => by
    generalize hRes : CVal.bool b = res at hN
    cases hN with
    | primBinInt hOp _ _ _ _ => cases hRes
    | recApp =>
      exfalso
      exact foldl_app_head_ne (by assumption)
        (fun _ _ h => by cases h) (fun h => by cases h)
    | @primBinCmp _ _ _ _ lvB rvB bOut _ _ _ _ hOp hL hBl hR hBr =>
      have hBb : b = bOut := CVal.bool.inj hRes
      subst hBb
      let lv : IntVal := ⟨ty, lvB⟩
      let rv : IntVal := ⟨ty, rvB⟩
      have hTy : lv.ty = rv.ty := rfl
      have hOp' : evalPureCVal op lv rv = .bool b := hOp
      cases op with
      | eq =>
        rw [evalPureCVal_eq_iff_beq hTy] at hOp'
        have hBeq := CVal.bool.inj hOp'; subst hBeq
        have hNe : evalPureCVal .ne lv rv = .bool (!(lv == rv)) := by
          rw [evalPureCVal_ne_iff_bne hTy]; simp [bne]
        simpa [boolNotVal, unrefineForConv, stripUnrefineNeu] using
          EvalValSem.ofRaw (.neu (EvalNeuSem.primBinCmp (op := .ne) hNe hL hBl
            hR hBr))
      | ne =>
        rw [evalPureCVal_ne_iff_bne hTy] at hOp'
        have hBne := CVal.bool.inj hOp'; subst hBne
        have hEq : evalPureCVal .eq lv rv = .bool (!(lv != rv)) := by
          rw [evalPureCVal_eq_iff_beq hTy]; simp [bne]
        simpa [boolNotVal, unrefineForConv, stripUnrefineNeu] using
          EvalValSem.ofRaw (.neu (EvalNeuSem.primBinCmp (op := .eq) hEq hL hBl
            hR hBr))
      | lt =>
        have hMap := IntVal.not_lt?_eq_le? lv rv
        simp only [evalPureCVal, IntVal.lt?_eq_some hTy] at hOp'
        have hBlt := CVal.bool.inj hOp'; subst hBlt
        rw [IntVal.lt?_eq_some hTy, IntVal.le?_eq_some hTy.symm,
          Option.map_some, Option.some.injEq] at hMap
        have hLe : evalPureCVal .le rv lv = .bool (!(if lv.ty.signed then
            BitVec.slt lv.bits (IntVal.castBits hTy rv.bits) else
            BitVec.ult lv.bits (IntVal.castBits hTy rv.bits))) := by
          simpa [evalPureCVal, IntVal.le?_eq_some hTy.symm] using hMap.symm
        simpa [boolNotVal, unrefineForConv, stripUnrefineNeu] using
          EvalValSem.ofRaw (.neu (EvalNeuSem.primBinCmp (op := .le) hLe hR hBr
            hL hBl))
      | le =>
        have hMap := IntVal.not_le?_eq_lt? lv rv
        simp only [evalPureCVal, IntVal.le?_eq_some hTy] at hOp'
        have hBle := CVal.bool.inj hOp'; subst hBle
        rw [IntVal.le?_eq_some hTy, IntVal.lt?_eq_some hTy.symm,
          Option.map_some, Option.some.injEq] at hMap
        have hLt : evalPureCVal .lt rv lv = .bool (!(if lv.ty.signed then
            BitVec.sle lv.bits (IntVal.castBits hTy rv.bits) else
            BitVec.ule lv.bits (IntVal.castBits hTy rv.bits))) := by
          simpa [evalPureCVal, IntVal.lt?_eq_some hTy.symm] using hMap.symm
        simpa [boolNotVal, unrefineForConv, stripUnrefineNeu] using
          EvalValSem.ofRaw (.neu (EvalNeuSem.primBinCmp (op := .lt) hLt hR hBr
            hL hBl))
      | wrappingAdd =>
        simp only [evalPureCVal, IntVal.wrappingAdd?_eq_some hTy] at hOp'
        cases hOp'
      | wrappingSub =>
        simp only [evalPureCVal, IntVal.wrappingSub?_eq_some hTy] at hOp'
        cases hOp'
      | wrappingMul =>
        simp only [evalPureCVal, IntVal.wrappingMul?_eq_some hTy] at hOp'
        cases hOp'
  | .boolRec mCl s tCl eCl, T0, sv0, b, hN, hB => by
    rcases mCl with ⟨mEnv, mBody⟩
    rcases tCl with ⟨tEnv, tBody⟩
    rcases eCl with ⟨eEnv, eBody⟩
    by_cases hPat : mBody = .boolTy ∧ tBody = .boolLit false ∧
        eBody = .boolLit true
    · rcases hPat with ⟨rfl, rfl, rfl⟩
      simp only [boolNotVal, unrefineForConv, stripUnrefineNeu]
      cases hN with
      | boolRecTrue _ _ hNs hBs _ hTBody =>
        have hCT : CVal.bool b = .bool false := by
          cases hTBody.toCEval; rfl
        have hBf := CVal.bool.inj hCT; subst hBf
        exact hNs.to_unrefine_valSem hBs
      | boolRecFalse _ _ hNs hBs _ hEBody =>
        have hCE : CVal.bool b = .bool true := by
          cases hEBody.toCEval; rfl
        have hBt := CVal.bool.inj hCE; subst hBt
        exact hNs.to_unrefine_valSem hBs
      | recApp =>
        exfalso
        exact foldl_app_head_ne (by assumption)
          (fun _ _ h => by cases h) (fun h => by cases h)
    · have hFb := evalNeuSem_boolNot_fallback hN hB
      rw [boolNotVal_neu_boolRec_fallback
        mEnv mBody s tEnv tBody eEnv eBody hPat]
      exact hFb
  | .var _, T0, sv0, b, hN, hB
  | .defRef _, T0, sv0, b, hN, hB
  | .app _ _, T0, sv0, b, hN, hB
  | .unitRec _ _ _, T0, sv0, b, hN, hB
  | .neverRec _ _, T0, sv0, b, hN, hB
  | .trapAbort _ _, T0, sv0, b, hN, hB
  | .tupleProj _ _ _, T0, sv0, b, hN, hB
  | .baseOf _, T0, sv0, b, hN, hB
  | .predOf _ _, T0, sv0, b, hN, hB
  | .proofOf _, T0, sv0, b, hN, hB
  | .lower _, T0, sv0, b, hN, hB
  | .falseElim _, T0, sv0, b, hN, hB
  | .divUnchecked _ _ _ _ _ _, T0, sv0, b, hN, hB => by
    simpa [boolNotVal, unrefineForConv, stripUnrefineNeu] using
      evalNeuSem_boolNot_fallback hN hB

public theorem evalValSem_boolNotVal {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val} {b : Bool}
    (hV : EvalValSem prog Δ lvl ρ v SemTy.bool (SemVal.mkBool b) (.bool b)) :
    EvalValSem prog Δ lvl ρ (boolNotVal v) SemTy.bool
      (SemVal.mkBool (!b)) (.bool (!b)) := by
  have hIdemp : boolNotVal v = boolNotVal (unrefineForConv v) := by
    simp only [boolNotVal, unrefineForConv_idemp]
  rw [hIdemp]
  rcases evalValSem_boolLit_of_unrefineForConv hV with ⟨hB, _⟩ |
      ⟨n, T0, sv0, hN, hNp, hB⟩
  · rw [hB]
    simpa [boolNotVal, unrefineForConv] using
      EvalValSem.ofRaw (.boolLit (!b))
  · rw [hN]
    exact evalNeuSem_boolNotVal hNp hB

public theorem evalValSem_neIntVal {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {ty : IntType} {v : Val}
    {a : BitVec ty.width.bits} {c : IntVal} (hc : c.ty = ty)
    (hV : EvalValSem prog Δ lvl ρ v (SemTy.int ty) (SemVal.mkInt a)
      (.intLit ⟨ty, a⟩)) :
    EvalValSem prog Δ lvl ρ (neIntVal ty v c) SemTy.bool
      (SemVal.mkBool (IntVal.mk ty a != c))
      (.bool (IntVal.mk ty a != c)) := by
  have hTy : (IntVal.mk ty a).ty = c.ty := hc.symm
  rcases evalValSem_intLit_of_unrefineForConv hV with
      ⟨w, hW, hwTy, hC, hTyEq, hBits⟩ | ⟨n, T0, sv0, hN, hNp, hB⟩
  · have hEqW : IntVal.mk ty a = w := by
      cases hC; rfl
    subst hEqW
    unfold neIntVal; dsimp only
    rw [hW]
    have hNe : IntVal.ne? ⟨ty, a⟩ c = some (IntVal.mk ty a != c) := by
      cases hOpt : IntVal.ne? ⟨ty, a⟩ c with
      | none => rw [IntVal.ne?_eq_some hTy] at hOpt; cases hOpt
      | some res =>
        cases res
        · have hNot : ¬ (IntVal.mk ty a != c) = true := by
            intro hB
            have hNeq : IntVal.mk ty a ≠ c := by simpa [bne] using hB
            rw [(IntVal.ne?_iff _ c).mpr ⟨hTy, hNeq⟩] at hOpt
            cases hOpt
          rw [Bool.eq_false_iff.mpr hNot]
        · have hNeq := ((IntVal.ne?_iff _ c).mp hOpt).2
          rw [show (IntVal.mk ty a != c) = true by simpa [bne] using hNeq]
    simp only [hNe]
    exact EvalValSem.ofRaw (.boolLit _)
  · rcases c with ⟨cTy, cBits⟩
    change cTy = ty at hc
    subst cTy
    unfold neIntVal; dsimp only
    rw [hN]
    have hNe : evalPureCVal .ne ⟨ty, a⟩ ⟨ty, cBits⟩ =
        .bool (IntVal.mk ty a != ⟨ty, cBits⟩) := by
      rw [evalPureCVal_ne_iff_bne (a := ⟨ty, a⟩) (b := ⟨ty, cBits⟩) rfl]
    have hRawR : EvalValSemRaw prog Δ lvl ρ (.intLit ⟨ty, cBits⟩)
        (SemTy.int ty) (SemVal.mkInt cBits) (.intLit ⟨ty, cBits⟩) :=
      .intLit ⟨ty, cBits⟩
    have hBr : BaseValEquiv prog (SemTy.int ty) (SemTy.int ty)
        (SemVal.mkInt cBits) (SemVal.mkInt cBits) :=
      BaseValEquiv.ofEquiv (SemTyEquiv.refl _) (SemValEquiv.refl _ _)
    have hRawNp := hNp.to_unrefine_valSem hB
    obtain ⟨Tl, sl, hRawL, hTl, hVl⟩ := hRawNp
    have hBl : BaseValEquiv prog Tl (SemTy.int ty) sl (SemVal.mkInt a) :=
      BaseValEquiv.ofEquiv hTl hVl
    have hRawNe := EvalNeuSem.primBinCmp (op := .ne) hNe hRawL hBl hRawR hBr
    exact EvalValSem.ofRaw (.neu hRawNe)

public theorem evalValSem_neZeroVal {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {ty : IntType} {v : Val}
    {a : BitVec ty.width.bits}
    (hV : EvalValSem prog Δ lvl ρ v (SemTy.int ty) (SemVal.mkInt a)
      (.intLit ⟨ty, a⟩)) :
    EvalValSem prog Δ lvl ρ (neZeroVal ty v) SemTy.bool
      (SemVal.mkBool (!(IntVal.mk ty a).isZero))
      (.bool (!(IntVal.mk ty a).isZero)) := by
  have hNe := evalValSem_neIntVal (IntVal.zero_ty ty) hV
  have hEqBool : (IntVal.mk ty a != IntVal.zero ty) =
      !(IntVal.mk ty a).isZero := by
    apply Bool.eq_iff_iff.mpr
    have hIff := IntVal.isZero_iff ⟨ty, a⟩
    simp only [bne_iff_ne, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
    exact not_congr hIff.symm
  simpa [neZeroVal, hEqBool] using hNe

private theorem neIntVal_boolLit_or_neu (ty : IntType) (v : Val) (c : IntVal) :
    (∃ b, neIntVal ty v c = .boolLit b) ∨
    (∃ n, neIntVal ty v c = .neu n) := by
  unfold neIntVal; dsimp only
  cases unrefineForConv v with
  | intLit n =>
    cases hOpt : IntVal.ne? n c with
    | some b => exact Or.inl ⟨b, by simp [hOpt]⟩
    | none => exact Or.inr ⟨.primBin .ne ty (.intLit n) (.intLit c),
        by simp [hOpt]⟩
  | _ => exact Or.inr ⟨_, rfl⟩

public theorem evalValSem_divNoOvVal {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {ty : IntType} {lVal rVal : Val}
    {lv rv : BitVec ty.width.bits}
    (hl : EvalValSem prog Δ lvl ρ lVal (SemTy.int ty) (SemVal.mkInt lv)
      (.intLit ⟨ty, lv⟩))
    (hr : EvalValSem prog Δ lvl ρ rVal (SemTy.int ty) (SemVal.mkInt rv)
      (.intLit ⟨ty, rv⟩)) :
    EvalValSem prog Δ lvl ρ (divNoOvVal ty lVal rVal) SemTy.bool
      (SemVal.mkBool (!IntVal.isDivOverflow ⟨ty, lv⟩ ⟨ty, rv⟩))
      (.bool (!IntVal.isDivOverflow ⟨ty, lv⟩ ⟨ty, rv⟩)) := by
  unfold divNoOvVal
  cases hSgn : ty.signed with
  | false =>
    have hNoOv : IntVal.isDivOverflow ⟨ty, lv⟩ ⟨ty, rv⟩ = false := by
      simp [IntVal.isDivOverflow, hSgn]
    simp [hNoOv]
    exact EvalValSem.ofRaw (.boolLit true)
  | true =>
    have hLMin : (IntVal.mk ty lv != IntVal.minVal ty) =
        !(IntVal.mk ty lv).isMin := by
      apply Bool.eq_iff_iff.mpr
      have hIff := IntVal.isMin_iff ⟨ty, lv⟩ hSgn
      simp only [bne_iff_ne, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
      exact not_congr hIff.symm
    have hRNeg : (IntVal.mk ty rv != IntVal.negOne ty) =
        !(IntVal.mk ty rv).isNegOne := by
      apply Bool.eq_iff_iff.mpr
      have hIff := IntVal.isNegOne_iff ⟨ty, rv⟩
      simp only [bne_iff_ne, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
      exact not_congr hIff.symm
    have hOvEq : (!IntVal.isDivOverflow ⟨ty, lv⟩ ⟨ty, rv⟩) =
        (!(IntVal.mk ty lv).isMin || !(IntVal.mk ty rv).isNegOne) := by
      simp [IntVal.isDivOverflow, hSgn, Bool.not_and]
    rw [hOvEq]
    simp only [Bool.not_true]
    have hL := evalValSem_neIntVal (IntVal.minVal_ty ty) hl
    have hR := evalValSem_neIntVal (IntVal.negOne_ty ty) hr
    rw [hLMin] at hL; rw [hRNeg] at hR
    let M : SemVal (SemTy.bool (prog := prog)) → SortedCode prog .s0 :=
      fun _ => sortedBool prog
    have hM : ∀ b0 cB (hRel : SemTy.bool.toSemType.valRel cB b0),
        SEval prog Δ (⟨SemTy.bool, b0, cB, hRel⟩ :: []) .boolTy
          (SemTy.sortTy .s0) (M b0).pack .boolTy :=
      fun _ _ _ => SEval.ofRaw (.boolTy _)
    rcases neIntVal_boolLit_or_neu ty rVal (IntVal.negOne ty) with
      ⟨rb, hRV⟩ | ⟨rn, hRV⟩
    · rw [hRV] at hR ⊢
      obtain ⟨_, _, hRRaw, hTR, hVR⟩ := hR
      have hRb : rb = !(IntVal.mk ty rv).isNegOne := by
        cases hRRaw with
        | ofProp _ _ =>
          exact False.elim (not_isPropTy_bool
            ((IsPropTy.of_equiv hTR) ⟨_, SemTyEquiv.refl _⟩))
        | boolLit rb' => exact semValEquiv_bool_inj hVR
      subst hRb
      cases hBN : !(IntVal.mk ty rv).isNegOne
      · simp only [Bool.or_false]
        rcases neIntVal_boolLit_or_neu ty lVal (IntVal.minVal ty) with
          ⟨lb, hLV⟩ | ⟨ln, hLV⟩
        · rw [hLV] at hL ⊢
          obtain ⟨_, _, hLRaw, hTL, hVL⟩ := hL
          have hLb : lb = !(IntVal.mk ty lv).isMin := by
            cases hLRaw with
            | ofProp _ _ =>
              exact False.elim (not_isPropTy_bool
                ((IsPropTy.of_equiv hTL) ⟨_, SemTyEquiv.refl _⟩))
            | boolLit lb' => exact semValEquiv_bool_inj hVL
          subst hLb
          cases hLBool : !(IntVal.mk ty lv).isMin
          · rw [hLBool] at hLRaw hVL
            exact ⟨_, _, hLRaw, hTL, hVL⟩
          · exact EvalValSem.ofRaw (.boolLit true)
        · rw [hLV] at hL ⊢
          exact hL
      · simp only [Bool.or_true]
        exact EvalValSem.ofRaw (.boolLit true)
    · rw [hRV] at hR ⊢
      rcases neIntVal_boolLit_or_neu ty lVal (IntVal.minVal ty) with
        ⟨lb, hLV⟩ | ⟨ln, hLV⟩
      · rw [hLV] at hL ⊢
        obtain ⟨_, _, hLRaw, hTL, hVL⟩ := hL
        have hLb : lb = !(IntVal.mk ty lv).isMin := by
          cases hLRaw with
          | ofProp _ _ =>
            exact False.elim (not_isPropTy_bool
              ((IsPropTy.of_equiv hTL) ⟨_, SemTyEquiv.refl _⟩))
          | boolLit lb' => exact semValEquiv_bool_inj hVL
        subst hLb
        cases hLBool : !(IntVal.mk ty lv).isMin
        · simp only [Bool.false_or]; exact hR
        · simp only [Bool.true_or]; exact EvalValSem.ofRaw (.boolLit true)
      · rw [hLV] at hL ⊢
        obtain ⟨Tl, sl, hLRaw, hTL, hVL⟩ := hL
        have hLn : ∃ Tn sn, EvalNeuSem prog Δ lvl ρ ln Tn sn
            (.bool (!(IntVal.mk ty lv).isMin)) ∧
            BaseValEquiv prog Tn SemTy.bool sn
              (SemVal.mkBool (!(IntVal.mk ty lv).isMin)) := by
          cases hLRaw with
          | ofProp _ _ =>
            exact False.elim (not_isPropTy_bool
              ((IsPropTy.of_equiv hTL) ⟨_, SemTyEquiv.refl _⟩))
          | neu hN => exact ⟨_, _, hN, BaseValEquiv.ofEquiv hTL hVL⟩
          | @unrefineNeu _ _ _ _ sv0 _ hN hTt hVt =>
            exact ⟨_, _, hN,
              (BaseValEquiv.ofUnrefine sv0).transLeft hTt hVt
                |>.transRight hTL hVL⟩
        obtain ⟨Tn, sn, hLnN, hLnB⟩ := hLn
        obtain ⟨cRes, hCEvR⟩ :=
          hr.monoAssign (AssignExt.refl _ _) |>.toEvalVal
        have hSEvR : ∀ cB (hRel : (SemTy.bool (prog := prog)).toSemType.valRel
            cB
            (SemVal.mkBool (prog := prog) false)),
            SEval prog Δ
              (⟨SemTy.prop (SemProp.isTrue true), SemVal.mkIsTrue rfl,
                .trueIntro, trivial⟩ :: [⟨SemTy.int ty, SemVal.mkInt rv,
                  .intLit ⟨ty, rv⟩, rfl⟩])
              (.primBin .ne ty (.var 1) (.intLit (IntVal.negOne ty)))
              SemTy.bool (SemVal.mkBool (!(IntVal.mk ty rv).isNegOne))
              (.bool (!(IntVal.mk ty rv).isNegOne)) := by
          intro _ _
          have hNe : evalPureCVal .ne ⟨ty, rv⟩ (IntVal.negOne ty) =
              .bool (!(IntVal.mk ty rv).isNegOne) := by
            rw [evalPureCVal_ne_iff_bne (IntVal.negOne_ty ty).symm, hRNeg]
          let sEnvR : List (SemEntry prog) :=
            ⟨SemTy.prop (SemProp.isTrue true), SemVal.mkIsTrue rfl,
              .trueIntro, trivial⟩ :: [⟨SemTy.int ty, SemVal.mkInt rv,
                .intLit ⟨ty, rv⟩, rfl⟩]
          let eRv : SemEntry prog :=
            ⟨SemTy.int ty, SemVal.mkInt rv, .intLit ⟨ty, rv⟩, rfl⟩
          have hS1 : SEvalRaw prog Δ sEnvR (.var 1) (SemTy.int ty)
              (SemVal.mkInt rv) (.intLit ⟨ty, rv⟩) :=
            .var (e := eRv) rfl
          have hTyNeg := IntVal.negOne_ty ty
          rcases hNeg : IntVal.negOne ty with ⟨tn, bn⟩
          have hEqT : tn = ty := by rw [← hTyNeg, hNeg]
          subst hEqT
          have hS2 : SEvalRaw prog Δ sEnvR (.intLit ⟨tn, bn⟩)
            (SemTy.int tn)
              (SemVal.mkInt bn) (.intLit ⟨tn, bn⟩) := .intLit _ _
          have hOp' : evalPureCVal .ne ⟨tn, rv⟩ ⟨tn, bn⟩ =
              .bool (!(IntVal.mk tn rv).isNegOne) := by
            simpa [hNeg] using hNe
          simpa [hNeg] using SEval.ofRaw (.primBinCmp hOp' hS1
            (BaseValEquiv.ofEquiv (SemTyEquiv.refl _) (SemValEquiv.refl _ _))
            hS2
            (BaseValEquiv.ofEquiv (SemTyEquiv.refl _) (SemValEquiv.refl _ _)))
        have hSEvT : ∀ cB (hRel : (SemTy.bool (prog := prog)).toSemType.valRel
            cB
            (SemVal.mkBool (prog := prog) true)),
            SEval prog Δ
              (⟨SemTy.prop (SemProp.isTrue true), SemVal.mkIsTrue rfl,
                .trueIntro, trivial⟩ :: [])
              (.boolLit true)
              SemTy.bool (SemVal.mkBool true) (.bool true) :=
          fun _ _ => SEval.ofRaw (.boolLit _ true)
        obtain ⟨_, _, hRRaw, hTR, hVR⟩ := hr
        have hEnvR : EvalValListSem prog Δ lvl ρ [rVal]
            [⟨SemTy.int ty, SemVal.mkInt rv, .intLit ⟨ty, rv⟩, rfl⟩] :=
          .cons hRRaw hTR hVR rfl .nil
        cases hLM : !(IntVal.mk ty lv).isMin
        · simp only [Bool.false_or]
          have hNeuRes : EvalNeuSem prog Δ lvl ρ
              (.boolRec { env := [], body := .boolTy } ln
                { env := [], body := .boolLit true }
                { env := [rVal],
                  body := .primBin .ne ty (.var 1)
                    (.intLit (IntVal.negOne ty)) })
              SemTy.bool (SemVal.mkBool (!(IntVal.mk ty rv).isNegOne))
              (.bool (!(IntVal.mk ty rv).isNegOne)) :=
            EvalNeuSem.boolRecFalse (M := M) .nil hM
              (by simpa [hLM] using hLnN) (by simpa [hLM] using hLnB)
              hEnvR (hSEvR (.bool false) rfl)
          exact EvalValSem.ofRaw (.neu hNeuRes)
        · simp only [Bool.true_or]
          have hNeuRes : EvalNeuSem prog Δ lvl ρ
              (.boolRec { env := [], body := .boolTy } ln
                { env := [], body := .boolLit true }
                { env := [rVal],
                  body := .primBin .ne ty (.var 1)
                    (.intLit (IntVal.negOne ty)) })
              SemTy.bool (SemVal.mkBool true) (.bool true) :=
            EvalNeuSem.boolRecTrue (M := M) .nil hM
              (by simpa [hLM] using hLnN) (by simpa [hLM] using hLnB)
              .nil (hSEvT (.bool true) rfl)
          exact EvalValSem.ofRaw (.neu hNeuRes)

private theorem TailValEq0.len_eq {prog : CProgram} :
    ∀ {n1 n2 : Nat} {T1 T2 : TupleSem}
      {vT1 : TupleTail0 prog n1 T1} {vT2 : TupleTail0 prog n2 T2}
      {x1 : T1.Carrier} {x2 : T2.Carrier},
      TailEq0 vT1 vT2 → TailValEq0 vT1 vT2 x1 x2 → n1 = n2
  | _, _, _, _, .last _, .last _, _, _, _, _ => rfl
  | _, _, _, _, .last _, .cons _ _, _, _, h, _ => False.elim h
  | _, _, _, _, .cons _ _, .last _, _, _, h, _ => False.elim h
  | _, _, _, _, .cons _ vR1, .cons _ vR2, p1, p2, hEq, hx => by
    have hSub := TailValEq0.len_eq (hEq.2 p1.1 p2.1 hx.1) hx.2
    omega

private theorem tupleTailProjTy_isBase {prog : CProgram} :
    ∀ {n : Nat} {T : TupleSem} (vT : TupleTail0 prog n T)
      (ix : Nat) (hIx : ix < n) (x : T.Carrier),
      ∃ (S : SemType.{0}) (vB : BaseView0 prog S),
        tupleTailProjTy vT ix hIx x = .s0 ⟨S, .base vB⟩
  | _, _, .last vA, 0, _, _ => ⟨_, vA, rfl⟩
  | _, _, .cons vA _, 0, _, _ => ⟨_, vA, rfl⟩
  | _, _, .cons _ vR, ix + 1, hIx, p =>
    tupleTailProjTy_isBase (vR p.1) ix (Nat.lt_of_succ_lt_succ hIx) p.2

private theorem nonPropEq0_of_pack_valEq {prog : CProgram}
    {t1 t2 : Space0Ty prog}
    (hV : SemValEquiv (SemTy.sortTy .s0) (SemTy.sortTy .s0)
      (SortedCode.s0 t1).pack (SortedCode.s0 t2).pack) :
    NonPropEq0 t1 t2 := by
  have hPack := (SemTy.sortTy_valEq_iff (prog := prog) .s0
    (SortedCode.s0 t1).pack (SortedCode.s0 t2).pack).mp hV
  exact Quotient.exact (congrArg (fun z => z.down.down) hPack)

private def valRefineDepth : Val → Nat
  | .refineMk v _ => valRefineDepth v + 1
  | _ => 0

private theorem tupleProjVal_ok_cases {ix arity : Nat} {v out : Val}
    (h : tupleProjVal ix arity v = .ok out) :
    (∃ v' p, v = .refineMk v' p) ∨ (∃ es, v = .tupleLit es) ∨
    (∃ n, v = .neu n) := by
  cases v with
  | refineMk v' p => exact Or.inl ⟨v', p, rfl⟩
  | tupleLit es => exact Or.inr (Or.inl ⟨es, rfl⟩)
  | neu n => exact Or.inr (Or.inr ⟨n, rfl⟩)
  | _ => simp [tupleProjVal] at h

public theorem tupleProjVal_sound_sem {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {ix n : Nat}
    {T : TupleSem} {vT : TupleTail0 prog (n + 2) T}
    {pVal : SemVal (SemTy.ofSorted (SortedCode.mkTuple n vT))} :
    ∀ {tv v : Val} {Tp : SemTy prog} {p0 : SemVal Tp} {cv : CVal},
      EvalValSem prog Δ lvl ρ tv Tp p0 cv →
      BaseValEquiv prog Tp (SemTy.ofSorted (SortedCode.mkTuple n vT))
        p0 pVal →
      tupleProjVal ix (n + 2) tv = .ok v →
      ∃ (hIx : ix < n + 2) (cs : List CVal) (c : CVal),
        cv = .tupleLit cs ∧ cs.length = n + 2 ∧ cs[ix]? = some c ∧
        EvalValSem prog Δ lvl ρ v
          (SemTy.ofSorted (tupleTailProjTy vT ix hIx pVal.down.down.down))
          (tupleTailProjVal vT ix hIx pVal.down.down.down) c
  | tv, v, Tp, p0, cv, hTup, hBp, hProj => by
    have hTarget : IsBaseTarget
        (SemTy.ofSorted (SortedCode.mkTuple n vT)) :=
      IsBaseTarget.baseView (SortedCode.not_isPropTy_tuple n vT)
    obtain ⟨T0, sv0, hRaw, hT0, hV0⟩ := hTup
    have hB0 : BaseValEquiv prog T0
        (SemTy.ofSorted (SortedCode.mkTuple n vT)) sv0 pVal :=
      hBp.transLeft hT0 hV0
    cases tv with
    | refineMk tv' pf' =>
      cases hRaw with
      | ofProp _ _ =>
        exact False.elim (hB0.toBaseEquiv.not_prop
          (SortedCode.not_isPropTy_tuple n vT) ⟨_, SemTyEquiv.refl _⟩)
      | refineMk hRv hTv' hVv _ =>
        have hUn := BaseValEquiv.of_unrefine_target (SemTyEquiv.refl _)
          (SemValEquiv.refl _ _) hB0 hTarget
        simp only [tupleProjVal] at hProj
        exact tupleProjVal_sound_sem ⟨_, _, hRv, SemTyEquiv.refl _,
          SemValEquiv.refl _ _⟩
          (BaseValEquiv.ofEquiv (SemTyEquiv.trans hTv' hUn.1)
            (SemValEquiv.trans hTv' hUn.1 hVv hUn.2)) hProj
    | tupleLit es =>
      cases hRaw with
      | ofProp _ _ =>
        exact False.elim (hB0.toBaseEquiv.not_prop
          (SortedCode.not_isPropTy_tuple n vT) ⟨_, SemTyEquiv.refl _⟩)
      | @tupleLit e1 e2 eRest _ _ vT' x' cs _ hTyEq hValEq hElems _ =>
        have hUn := BaseValEquiv.of_unrefine_target (SemTyEquiv.refl _)
          (SemValEquiv.refl _ _) hB0 hTarget
        have hTEq : SemTyEquiv
            (SemTy.ofSorted (SortedCode.mkTuple eRest.length vT'))
            (SemTy.ofSorted (SortedCode.mkTuple n vT)) :=
          SemTyEquiv.trans (SemTyEquiv.symm hTyEq) hUn.1
        have hVEq : SemValEquiv
            (SemTy.ofSorted (SortedCode.mkTuple eRest.length vT'))
            (SemTy.ofSorted (SortedCode.mkTuple n vT))
            ⟨⟨⟨x'⟩⟩⟩ pVal :=
          SemValEquiv.trans (SemTyEquiv.symm hTyEq) hUn.1
            (SemValEquiv.symm hTyEq hValEq) hUn.2
        have hBaseEq : BaseEq0 (.tuple eRest.length vT') (.tuple n vT) := by
          dsimp only [SemTyEquiv, SemTy.ofSorted, SortedCode.mkTuple,
            SortedCode.toCode, layer2, layer1, nextLayer, NextEq, NextEqLower,
            layer0, Eq0P, Eq0, TyView0.propOf, BaseView0.propOf] at hTEq
          exact hTEq
        have hBaseVal : BaseValEq0 (.tuple eRest.length vT') (.tuple n vT)
            x' pVal.down.down.down := by
          dsimp only [SemValEquiv, SemTy.ofSorted, SortedCode.mkTuple,
            SortedCode.toCode, layer2, layer1, nextLayer, NextValEq,
            NextValEqLower, layer0, ValEq0P, ValEq0, TyView0.propOf,
            BaseView0.propOf] at hVEq
          exact hVEq
        have hElemsLen : cs.length = eRest.length + 2 := by
          obtain ⟨_, _, hLen⟩ := hElems.toListRel
          exact hLen
        have hLenN : eRest.length + 2 = n + 2 :=
          TailValEq0.len_eq hBaseEq hBaseVal
        have hLenEq : eRest.length = n := by omega
        have hListLen : (e1 :: e2 :: eRest).length = n + 2 := by
          obtain ⟨hEvList, _, _⟩ := hElems.toListRel
          rw [hEvList.length_eq]; omega
        unfold tupleProjVal at hProj
        have hNe : ((e1 :: e2 :: eRest).length != n + 2) = false := by
          simp [bne, BEq.beq, hListLen]
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hProj
        cases hGet : (e1 :: e2 :: eRest)[ix]? with
        | none => rw [hGet] at hProj; cases hProj
        | some e =>
          rw [hGet] at hProj; simp only [Except.ok.injEq] at hProj
          subst hProj
          have hIx : ix < n + 2 := by
            rw [← hListLen]; exact (List.getElem?_eq_some_iff.mp hGet).1
          have hIx' : ix < eRest.length + 2 := by omega
          obtain ⟨c, hGetC, hEvE⟩ := EvalValTupleElems.proj hElems hIx' hGet
          obtain ⟨S, vB, hBaseShape⟩ :=
            tupleTailProjTy_isBase vT' ix hIx' x'
          have hKind : IsPropTy (SemTy.ofSorted
              (tupleTailProjTy vT' ix hIx' x')) ∨
              IsBaseTarget (SemTy.ofSorted
                (tupleTailProjTy vT' ix hIx' x')) := by
            by_cases hP : IsPropTy (SemTy.ofSorted
                (tupleTailProjTy vT' ix hIx' x'))
            · exact Or.inl hP
            · rw [hBaseShape] at hP ⊢
              exact Or.inr (IsBaseTarget.baseView hP)
          have hEqs :
              SemTyEquiv (SemTy.ofSorted (tupleTailProjTy vT' ix hIx' x'))
                (SemTy.ofSorted
                  (tupleTailProjTy vT ix hIx pVal.down.down.down)) ∧
              SemValEquiv (SemTy.ofSorted (tupleTailProjTy vT' ix hIx' x'))
                (SemTy.ofSorted (tupleTailProjTy vT ix hIx pVal.down.down.down))
                (tupleTailProjVal vT' ix hIx' x')
                (tupleTailProjVal vT ix hIx pVal.down.down.down) := by
            subst hLenEq
            exact tupleTailProjVal_valEq vT' vT hBaseEq hBaseVal ix hIx
          have hEvU := evalValSem_unrefineVal_target hKind hEvE
          exact ⟨hIx, cs, c, rfl, by omega, hGetC,
            hEvU.cast hEqs.1 hEqs.2⟩
    | neu n0 =>
      unfold tupleProjVal at hProj
      split at hProj
      · rename_i hIx
        simp only [Except.ok.injEq] at hProj
        subst hProj
        have hRel := hB0.valRel (EvalValSem.ofRaw hRaw).toEvalVal.2
        obtain ⟨cs, _, rfl, hList⟩ := hRel
        have hLen : cs.length = n + 2 := TupleTail0.listRel_length vT hList
        obtain ⟨c, hGetC, _⟩ := tupleTailProjVal_valRel vT hList ix hIx
        cases hRaw with
        | ofProp _ _ =>
          exact False.elim (hB0.toBaseEquiv.not_prop
            (SortedCode.not_isPropTy_tuple n vT) ⟨_, SemTyEquiv.refl _⟩)
        | neu hN =>
          exact ⟨hIx, cs, c, rfl, hLen, hGetC, EvalValSem.ofRaw (.neu
            (.tupleProj hLen rfl hIx hN hB0 hGetC))⟩
        | unrefineNeu hN hTt hVt =>
          have hEq := BaseValEquiv.equiv_of_baseView_notProp hB0
            (SortedCode.not_isPropTy_tuple n vT)
          have hBTt := (BaseValEquiv.ofUnrefine _).transLeft hTt hVt
            |>.transRight hEq.1 hEq.2
          exact ⟨hIx, cs, c, rfl, hLen, hGetC, EvalValSem.ofRaw (.neu
            (.tupleProj hLen rfl hIx hN hBTt hGetC))⟩
      · cases hProj
    | space _ | cap | intTy _ | unitTy | unitLit | boolTy | boolLit _
    | neverTy | capRef _ | pi _ _ _ _ | lam _ | intLit _ | tupleTy _ _ _
    | refineTy _ _ | liftTy _ _ | lift _ | prop | propTrue | propAnd _ _
    | isTrue _ | trueIntro =>
      rcases tupleProjVal_ok_cases hProj with
        ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
        cases h
  termination_by tv _ _ _ _ _ _ _ => sizeOf tv

set_option maxHeartbeats 800000 in
public theorem baseOfVal_sound_sem {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {A : Space0Ty prog} :
    ∀ {tv out : Val} {Tt : SemTy prog} {svt : SemVal Tt} {cTy : CVal},
      EvalValSem prog Δ lvl ρ tv Tt svt cTy →
      SemTyEquiv Tt (SemTy.sortTy .s0) →
      SemValEquiv Tt (SemTy.sortTy .s0) svt (SortedCode.s0 A).pack →
      baseOfVal tv = .ok out →
      ∃ bc, baseOfCVal cTy = some bc ∧
        EvalValSem prog Δ lvl ρ out (SemTy.sortTy .s0)
          (SortedCode.s0 A).mkBaseOf.pack bc
  | tv, out, Tt, svt, cTy, hTy, hTeq, hVeq, hBase => by
    have hTyCast := hTy.cast hTeq hVeq
    obtain ⟨bc, hBc⟩ := hTyCast.toEvalVal.2.1
    obtain ⟨T0, sv0, hRaw, hT0, hV0⟩ := hTyCast
    have hNotPropS0 := (IsBaseTarget.sortTy (prog := prog) (s := .s0)
      (by decide)).1
    cases hRaw with
    | ofProp _ _ =>
      exact False.elim (hNotPropS0
        ((IsPropTy.of_equiv hT0) ⟨_, SemTyEquiv.refl _⟩))
    | space0 | space1 | prop | propTrue | isTrue _ _ _
    | propAndTrueLeft _ _ _ _ _ _ _ _ | propAndVar1True _ _ _ _ _ _ _ _
    | propAndVar1 _ _ _ _ _ _ _ | propAnd _ _ _ _ _ _ _ =>
      exact False.elim (by cases SemTyEquiv.sortTy_eq hT0)
    | unitLit | boolLit _ | intLit _ | lam _ _ | lift _ _ _ | trueIntro
    | tupleLit _ _ _ _ | refineMk _ _ _ _ =>
      simp [baseOfVal] at hBase
    | unrefineNeu _ _ _ =>
      exact False.elim (not_semTyEquiv_s0_sortTy _ .s0 hT0)
    | intTy ty =>
      simp only [baseOfVal, Except.ok.injEq] at hBase; subst hBase
      have hNon := nonPropEq0_of_pack_valEq hV0
      have hPackEq := SortedCode.pack_eq_of_nonPropEq0
        (SortedCode.mkBaseOf_nonPropEq0 hNon)
      refine ⟨.intTy ty, rfl, EvalValSem.ofRaw (.intTy ty) |>.cast
        (SemTyEquiv.refl _) ?_⟩
      change SemValEquiv (SemTy.sortTy .s0) (SemTy.sortTy .s0)
        (SortedCode.s0 ⟨_, .base (.int ty)⟩).mkBaseOf.pack
        (SortedCode.s0 A).mkBaseOf.pack
      dsimp only [SortedCode.mkBaseOf]
      rw [hPackEq]; exact SemValEquiv.refl _ _
    | unitTy =>
      simp only [baseOfVal, Except.ok.injEq] at hBase; subst hBase
      have hNon := nonPropEq0_of_pack_valEq hV0
      have hPackEq := SortedCode.pack_eq_of_nonPropEq0
        (SortedCode.mkBaseOf_nonPropEq0 hNon)
      refine ⟨.unitTy, rfl, EvalValSem.ofRaw .unitTy |>.cast
        (SemTyEquiv.refl _) ?_⟩
      change SemValEquiv (SemTy.sortTy .s0) (SemTy.sortTy .s0)
        (SortedCode.s0 ⟨_, .base .unit⟩).mkBaseOf.pack
        (SortedCode.s0 A).mkBaseOf.pack
      dsimp only [SortedCode.mkBaseOf]
      rw [hPackEq]; exact SemValEquiv.refl _ _
    | boolTy =>
      simp only [baseOfVal, Except.ok.injEq] at hBase; subst hBase
      have hNon := nonPropEq0_of_pack_valEq hV0
      have hPackEq := SortedCode.pack_eq_of_nonPropEq0
        (SortedCode.mkBaseOf_nonPropEq0 hNon)
      refine ⟨.boolTy, rfl, EvalValSem.ofRaw .boolTy |>.cast
        (SemTyEquiv.refl _) ?_⟩
      change SemValEquiv (SemTy.sortTy .s0) (SemTy.sortTy .s0)
        (SortedCode.s0 ⟨_, .base .bool⟩).mkBaseOf.pack
        (SortedCode.s0 A).mkBaseOf.pack
      dsimp only [SortedCode.mkBaseOf]
      rw [hPackEq]; exact SemValEquiv.refl _ _
    | neverTy =>
      simp only [baseOfVal, Except.ok.injEq] at hBase; subst hBase
      have hNon := nonPropEq0_of_pack_valEq hV0
      have hPackEq := SortedCode.pack_eq_of_nonPropEq0
        (SortedCode.mkBaseOf_nonPropEq0 hNon)
      refine ⟨.neverTy, rfl, EvalValSem.ofRaw .neverTy |>.cast
        (SemTyEquiv.refl _) ?_⟩
      change SemValEquiv (SemTy.sortTy .s0) (SemTy.sortTy .s0)
        (SortedCode.s0 ⟨_, .base .never⟩).mkBaseOf.pack
        (SortedCode.s0 A).mkBaseOf.pack
      dsimp only [SortedCode.mkBaseOf]
      rw [hPackEq]; exact SemValEquiv.refl _ _
    | @pi sA sB m _ _ _ _ _ _ _ A0 _ _ hD hTd hVd hEnv hCod =>
      simp only [baseOfVal, Except.ok.injEq] at hBase; subst hBase
      cases sB with
      | prop =>
        have hS := SemTyEquiv.sortTy_eq hT0
        cases sA <;> cases hS
      | s1 =>
        have hS := SemTyEquiv.sortTy_eq hT0
        cases sA <;> cases hS
      | s2 =>
        have hS := SemTyEquiv.sortTy_eq hT0
        cases sA <;> cases hS
      | s0 =>
        cases sA with
        | prop =>
          cases A0 with | prop p =>
          have hNon := nonPropEq0_of_pack_valEq hV0
          have hPackEq := SortedCode.pack_eq_of_nonPropEq0
            (SortedCode.mkBaseOf_nonPropEq0 hNon)
          have hPackEq' : (SortedCode.s0 ⟨_, .base (.piP0 p _)⟩).pack =
              (SortedCode.s0 A.baseOf).pack := hPackEq
          refine ⟨.pi m _ _, rfl,
            EvalValSem.ofRaw (.pi hD hTd hVd hEnv hCod) |>.cast
              (SemTyEquiv.refl _) ?_⟩
          dsimp only [TySort.piSort, SortedCode.mkPi, SortedCode.mkBaseOf]
          rw [hPackEq']; exact SemValEquiv.refl _ _
        | s0 =>
          cases A0 with | s0 tA =>
          have hNon := nonPropEq0_of_pack_valEq hV0
          have hPackEq := SortedCode.pack_eq_of_nonPropEq0
            (SortedCode.mkBaseOf_nonPropEq0 hNon)
          have hPackEq' : (SortedCode.s0 ⟨_, .base (.pi00 tA.2 _)⟩).pack =
              (SortedCode.s0 A.baseOf).pack := hPackEq
          refine ⟨.pi m _ _, rfl,
            EvalValSem.ofRaw (.pi hD hTd hVd hEnv hCod) |>.cast
              (SemTyEquiv.refl _) ?_⟩
          dsimp only [TySort.piSort, SortedCode.mkPi, SortedCode.mkBaseOf]
          rw [hPackEq']; exact SemValEquiv.refl _ _
        | s1 => cases (SemTyEquiv.sortTy_eq hT0)
        | s2 => cases (SemTyEquiv.sortTy_eq hT0)
    | tupleTy hEnv hTail =>
      simp only [baseOfVal, Except.ok.injEq] at hBase; subst hBase
      have hNon := nonPropEq0_of_pack_valEq hV0
      have hPackEq := SortedCode.pack_eq_of_nonPropEq0
        (SortedCode.mkBaseOf_nonPropEq0 hNon)
      have hPackEq' : (SortedCode.mkTuple _ _).pack =
          (SortedCode.s0 A.baseOf).pack := hPackEq
      refine ⟨.tupleTy true _ _, rfl,
        EvalValSem.ofRaw (.tupleTyBase hEnv hTail) |>.cast
          (SemTyEquiv.refl _) ?_⟩
      dsimp only [SortedCode.mkTupleFull, SortedCode.mkBaseOf]
      rw [hPackEq']; exact SemValEquiv.refl _ _
    | tupleTyBase hEnv hTail =>
      simp only [baseOfVal, Except.ok.injEq] at hBase; subst hBase
      have hNon := nonPropEq0_of_pack_valEq hV0
      have hPackEq := SortedCode.pack_eq_of_nonPropEq0
        (SortedCode.mkBaseOf_nonPropEq0 hNon)
      have hPackEq' : (SortedCode.s0 ⟨_, .base (.tuple _ _)⟩).pack =
          (SortedCode.s0 A.baseOf).pack := hPackEq
      refine ⟨.tupleTy true _ _, rfl,
        EvalValSem.ofRaw (.tupleTyBase hEnv hTail) |>.cast
          (SemTyEquiv.refl _) ?_⟩
      dsimp only [SortedCode.mkTuple, SortedCode.mkBaseOf]
      rw [hPackEq']; exact SemValEquiv.refl _ _
    | @refineTy tyVal pEnv pBody _ A0 P0 _ _ _ _ hTv hTt hVt _ _ =>
      simp only [baseOfVal] at hBase
      simp only [baseOfCVal] at hBc
      have hEqRef := SortedCode.mkBaseOf_mkRefine (SortedCode.s0 A0) P0
      rcases A0 with ⟨A0t, A0v⟩
      cases A0v with
      | base b0 =>
        have hNon := nonPropEq0_of_pack_valEq
          (by dsimp only [SortedCode.mkRefine] at hV0; exact hV0)
        have hPackEq := SortedCode.pack_eq_of_nonPropEq0
          (SortedCode.mkBaseOf_nonPropEq0 hNon)
        have hPackEq' :
            ((SortedCode.s0 ⟨A0t, .base b0⟩).mkRefine P0).mkBaseOf.pack =
            (SortedCode.s0 A.baseOf).pack := hPackEq
        obtain ⟨bc', hBc', hRes⟩ :=
          baseOfVal_sound_sem ⟨_, _, hTv, SemTyEquiv.refl _,
            SemValEquiv.refl _ _⟩ hTt hVt hBase
        refine ⟨bc', hBc', hRes.cast (SemTyEquiv.refl _) ?_⟩
        dsimp only [SortedCode.mkBaseOf] at hPackEq' ⊢
        change SemValEquiv (SemTy.sortTy .s0) (SemTy.sortTy .s0)
          (SortedCode.s0 ⟨A0t, .base b0⟩).mkBaseOf.pack
          (SortedCode.s0 A.baseOf).pack
        rw [← hEqRef]
        dsimp only [SortedCode.mkBaseOf]
        rw [hPackEq']; exact SemValEquiv.refl _ _
      | refine b0 P0' =>
        have hNon := nonPropEq0_of_pack_valEq
          (by dsimp only [SortedCode.mkRefine] at hV0; exact hV0)
        have hPackEq := SortedCode.pack_eq_of_nonPropEq0
          (SortedCode.mkBaseOf_nonPropEq0 hNon)
        have hPackEq' :
            ((SortedCode.s0 ⟨_, .refine b0 P0'⟩).mkRefine P0).mkBaseOf.pack
              =
            (SortedCode.s0 A.baseOf).pack := hPackEq
        obtain ⟨bc', hBc', hRes⟩ :=
          baseOfVal_sound_sem ⟨_, _, hTv, SemTyEquiv.refl _,
            SemValEquiv.refl _ _⟩ hTt hVt hBase
        refine ⟨bc', hBc', hRes.cast (SemTyEquiv.refl _) ?_⟩
        change SemValEquiv (SemTy.sortTy .s0) (SemTy.sortTy .s0)
          (SortedCode.s0 ⟨_, .refine b0 P0'⟩).mkBaseOf.pack
          (SortedCode.s0 A.baseOf).pack
        rw [← hEqRef]
        dsimp only [SortedCode.mkBaseOf] at hPackEq' ⊢
        rw [hPackEq']; exact SemValEquiv.refl _ _
    | liftTy hTv hTt hVt =>
      rename_i sA sO delta _ _ _ _ A0 hLift
      simp only [baseOfVal, Except.ok.injEq] at hBase; subst hBase
      rcases delta with _ | _ | _ | _ <;> cases sA <;> cases sO <;>
        simp [TySort.liftSort] at hLift
      · cases A0 with | s0 tA =>
        have hNon := nonPropEq0_of_pack_valEq hV0
        have hPackEq := SortedCode.pack_eq_of_nonPropEq0
          (SortedCode.mkBaseOf_nonPropEq0 hNon)
        have hPackEq' : (SortedCode.mkLift 0 (SortedCode.s0 tA) rfl).pack =
            (SortedCode.s0 A.baseOf).pack := hPackEq
        refine ⟨.liftTy 0 _, rfl,
          EvalValSem.ofRaw (.liftTy (hLift := rfl) hTv hTt hVt) |>.cast
            (SemTyEquiv.refl _) ?_⟩
        dsimp only [SortedCode.mkBaseOf]
        rw [hPackEq']; exact SemValEquiv.refl _ _
      all_goals
        exact False.elim (by cases SemTyEquiv.sortTy_eq hT0)
    | neu hN =>
      rename_i n0
      cases n0 with
      | baseOf n0' =>
        simp only [baseOfVal, Except.ok.injEq] at hBase; subst hBase
        cases hN with
        | baseOf hN0 hT0' hV0' hB0 =>
          have hEq := Option.some.inj ((baseOfCVal_idem hB0).symm.trans hBc)
          subst hEq
          have hNon := nonPropEq0_of_pack_valEq hV0
          have hPackEq := SortedCode.pack_eq_of_nonPropEq0
            (SortedCode.mkBaseOf_nonPropEq0 hNon)
          refine ⟨_, hBc, EvalValSem.ofRaw (.neu (.baseOf hN0 hT0' hV0' hB0))
            |>.cast (SemTyEquiv.refl _) ?_⟩
          have hIdem : ∀ (X : Space0Ty prog), X.baseOf.baseOf = X.baseOf :=
            fun X => by rcases X with ⟨_, _ | _⟩ <;> rfl
          rw [hIdem] at hPackEq
          dsimp only [SortedCode.mkBaseOf]
          rw [hPackEq]; exact SemValEquiv.refl _ _
        | recApp =>
          exfalso
          exact foldl_app_head_ne (by assumption)
            (fun _ _ h => by cases h) (fun h => by cases h)
      | var _ | defRef _ | app _ _ | primBin _ _ _ _ | unitRec _ _ _
      | boolRec _ _ _ _ | neverRec _ _ | trapAbort _ _ | tupleProj _ _ _
      | predOf _ _ | unrefine _ | proofOf _ | lower _ | falseElim _
      | divUnchecked _ _ _ _ _ _ =>
        simp only [baseOfVal, Except.ok.injEq] at hBase; subst hBase
        exact ⟨bc, hBc, EvalValSem.ofRaw (.neu (.baseOf hN hT0 hV0 hBc))⟩
  termination_by tv _ _ _ _ _ _ => sizeOf tv

public theorem proofOfVal_sound_sem {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {A : Space0Ty prog}
    {tv : Val} {Tt : SemTy prog} {t0 : SemVal Tt}
    {sv : SemVal (SemTy.ofSorted (.s0 A))} {c : CVal}
    (_hV : EvalValSem prog Δ lvl ρ tv Tt t0 c)
    (_hT : SemTyEquiv Tt (SemTy.ofSorted (.s0 A)))
    (_hVal : SemValEquiv Tt (SemTy.ofSorted (.s0 A)) t0 sv) :
    EvalValSem prog Δ lvl ρ (proofOfVal tv)
      (SemTy.prop ((SortedCode.s0 A).predOf (SortedCode.unrefine sv)))
      (SemVal.mkProp (SortedCode.predOf_holds_of_val sv)
        ⟨.trueIntro,
          ((SortedCode.s0 A).predOf (SortedCode.unrefine sv)).trueRel⟩)
      .trueIntro :=
  EvalValSem.ofProp (fun _ => proofOfVal_sound_cval)
    ((SortedCode.s0 A).predOf (SortedCode.unrefine sv)).trueRel

private theorem mkPropAndCVal_propTrue_right (cp : CVal) :
    mkPropAndCVal cp .propTrue = cp := by
  cases cp <;> rfl

private theorem mkPropAndVal_ne (p q : Val) (hp : p ≠ .propTrue)
    (hq : q ≠ .propTrue) :
    mkPropAndVal p q = .propAnd p { env := [q], body := .var 1 } := by
  unfold mkPropAndVal
  split
  · exact False.elim (hp rfl)
  · exact False.elim (hq rfl)
  · rfl

public theorem mkPropAndVal_sound_sem {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog}
    {p q : Val} {Tp Tq : SemTy prog} {svp : SemVal Tp} {svq : SemVal Tq}
    {sp sq : SemProp} {cp cq : CVal}
    (hp : EvalValSem prog Δ lvl ρ p Tp svp cp)
    (hTp : SemTyEquiv Tp (SemTy.sortTy .prop))
    (hVp : SemValEquiv Tp (SemTy.sortTy .prop) svp
      (SortedCode.prop sp).pack)
    (hq : EvalValSem prog Δ lvl ρ q Tq svq cq)
    (hTq : SemTyEquiv Tq (SemTy.sortTy .prop))
    (hVq : SemValEquiv Tq (SemTy.sortTy .prop) svq
      (SortedCode.prop sq).pack) :
    EvalValSem prog Δ lvl ρ (mkPropAndVal p q) (SemTy.sortTy .prop)
      (SortedCode.prop (mkPropAndSem sp sq)).pack (mkPropAndCVal cp cq) := by
  have hP := hp.cast hTp hVp
  have hQ := hq.cast hTq hVq
  have hRelP : SemType.prop.valRel cp ⟨sp⟩ := hP.toEvalVal.2
  have hRelQ : SemType.prop.valRel cq ⟨sq⟩ := hQ.toEvalVal.2
  obtain ⟨_, _, hRawP, hTp0, hVp0⟩ := id hP
  obtain ⟨_, _, hRawQ, hTq0, hVq0⟩ := id hQ
  have hNotProp : ¬ IsPropTy (SemTy.sortTy (prog := prog) .prop) := by
    intro ⟨pr, hp⟩
    have hCode := (IsPropTy.code_iff (sortedPropTy prog).toCode).mp ⟨pr, hp⟩
    cases hCode
  by_cases hPTrue : p = .propTrue
  · subst hPTrue
    cases hRawP with
    | ofProp _ _ =>
      exact False.elim (hNotProp ((IsPropTy.of_equiv hTp0)
        ⟨_, SemTyEquiv.refl _⟩))
    | propTrue =>
      have hSpEq : (SortedCode.prop SemProp.propTrue).pack =
          (SortedCode.prop sp).pack :=
        (SemTy.sortTy_valEq_iff .prop _ _).mp hVp0
      have hSp : SemProp.propTrue = sp := by
        simpa [SortedCode.pack] using congrArg (fun z => z.down.down.down) hSpEq
      subst hSp
      have hEqSem : SemTyEquiv
          (SemTy.ofSorted (SortedCode.prop (mkPropAndSem SemProp.propTrue sq)))
          (SemTy.ofSorted (SortedCode.prop sq)) :=
        (SemTyEquiv.prop_iff_eqProp (prog := prog)).mpr
          (eqProp_mkPropAndSem_true_left sq)
      have hPackEq : (SortedCode.prop sq).pack =
          (SortedCode.prop (mkPropAndSem SemProp.propTrue sq)).pack :=
        SortedCode.pack_eq_of_equiv (by decide) (SemTyEquiv.symm hEqSem)
      simpa [mkPropAndVal, mkPropAndCVal, hPackEq] using hQ
  · by_cases hQTrue : q = .propTrue
    · subst hQTrue
      cases hRawQ with
      | ofProp _ _ =>
        exact False.elim (hNotProp ((IsPropTy.of_equiv hTq0)
          ⟨_, SemTyEquiv.refl _⟩))
      | propTrue =>
        have hSqEq : (SortedCode.prop SemProp.propTrue).pack =
            (SortedCode.prop sq).pack :=
          (SemTy.sortTy_valEq_iff .prop _ _).mp hVq0
        have hSq : SemProp.propTrue = sq := by
          simpa [SortedCode.pack] using
            congrArg (fun z => z.down.down.down) hSqEq
        subst hSq
        have hEqSem : SemTyEquiv
            (SemTy.ofSorted
              (SortedCode.prop (mkPropAndSem sp SemProp.propTrue)))
            (SemTy.ofSorted (SortedCode.prop sp)) :=
          (SemTyEquiv.prop_iff_eqProp (prog := prog)).mpr
            (eqProp_mkPropAndSem_true_right sp)
        have hPackEq : (SortedCode.prop sp).pack =
            (SortedCode.prop (mkPropAndSem sp SemProp.propTrue)).pack :=
          SortedCode.pack_eq_of_equiv (by decide) (SemTyEquiv.symm hEqSem)
        have hOut : mkPropAndVal p .propTrue = p := by
          unfold mkPropAndVal
          split
          · exact False.elim (hPTrue rfl)
          · rfl
          · next hF => exact False.elim (hF rfl)
        rw [hOut, mkPropAndCVal_propTrue_right, ← hPackEq]
        exact hP
    · have hEqSem : SemTyEquiv
          (SemTy.ofSorted (SortedCode.prop (SemProp.and sp (fun _ => sq))))
          (SemTy.ofSorted (SortedCode.prop (mkPropAndSem sp sq))) :=
        (SemTyEquiv.prop_iff_eqProp (prog := prog)).mpr
          (eqProp_mkPropAndSem_and sp sq)
      have hPackAnd : (SortedCode.prop (SemProp.and sp (fun _ => sq))).pack =
          (SortedCode.prop (mkPropAndSem sp sq)).pack :=
        SortedCode.pack_eq_of_equiv (by decide) hEqSem
      let eQ : SemEntry prog :=
        ⟨_, _, cq, (SemValEquiv.valRelIff hTq0 hVq0 cq).mpr hRelQ⟩
      let eQStd : SemEntry prog :=
        ⟨SemTy.sortTy .prop, (SortedCode.prop sq).pack, cq, hRelQ⟩
      have hAllTrue : ∀ a cA (hRel : (SemTy.prop sp).toSemType.valRel cA
          (SemVal.ofPropCarrier a)),
          ∃ cRes, SEval prog Δ
            (⟨SemTy.prop sp, SemVal.ofPropCarrier a, cA, hRel⟩ :: [eQStd])
            (.var 1) (SemTy.sortTy .prop) (SortedCode.prop sq).pack cRes :=
        fun _ _ _ => ⟨cq, SEval.ofRaw (.var (e := eQStd) rfl)⟩
      have hAll : ∀ a cA (hRel : (SemTy.prop sp).toSemType.valRel cA
          (SemVal.ofPropCarrier a)),
          ∃ cRes, SEval prog Δ
            (⟨SemTy.prop sp, SemVal.ofPropCarrier a, cA, hRel⟩ :: [eQ])
            (.var 1) (SemTy.sortTy .prop) (SortedCode.prop sq).pack cRes :=
        fun _ _ _ => ⟨cq, (SEval.ofRaw (.var (e := eQ) rfl)).cast hTq0 hVq0⟩
      rw [mkPropAndVal_ne p q hPTrue hQTrue]
      by_cases hCp : cp = .propTrue
      · subst hCp
        simp only [mkPropAndCVal]
        have hRaw : EvalValSemRaw prog Δ lvl ρ
            (.propAnd _ ⟨[_], .var 1⟩) (SemTy.sortTy .prop)
            (SortedCode.prop (SemProp.and sp (fun _ => sq))).pack cq :=
          .propAndTrueLeft hRawP hTp0 hVp0
            (.cons hRawQ hTq0 hVq0 hRelQ .nil) hAllTrue (hRelP.2 rfl)
            (SEval.ofRaw (.var (e := eQStd) rfl)) hRelQ.1
        rw [hPackAnd] at hRaw
        exact EvalValSem.ofRaw hRaw
      · by_cases hCq : cq = .propTrue
        · subst hCq
          rw [mkPropAndCVal_propTrue_right]
          have hRaw : EvalValSemRaw prog Δ lvl ρ
              (.propAnd _ ⟨[_], .var 1⟩) (SemTy.sortTy .prop)
              (SortedCode.prop (SemProp.and sp (fun _ => sq))).pack cp :=
            .propAndVar1True rfl hRawP hTp0 hVp0 hCp hRelP.1 hRawQ hAll
          rw [hPackAnd] at hRaw
          exact EvalValSem.ofRaw hRaw
        · have hNotTrue : mkPropAndCVal cp cq =
              .propAnd cp { env := [cq], body := .var 1 } := by
            unfold mkPropAndCVal
            split
            · exact False.elim (hCp rfl)
            · exact False.elim (hCq rfl)
            · rfl
          rw [hNotTrue]
          have hRaw : EvalValSemRaw prog Δ lvl ρ
              (.propAnd _ ⟨[_], .var 1⟩) (SemTy.sortTy .prop)
              (SortedCode.prop (SemProp.and sp (fun _ => sq))).pack
              (.propAnd cp { env := [cq], body := .var 1 }) :=
            .propAndVar1 hCq hRawP hTp0 hVp0 hCp hRawQ hAll
          rw [hPackAnd] at hRaw
          exact EvalValSem.ofRaw hRaw

public theorem lowerVal_sound_sem {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog}
    {sA sO : TySort} {delta : Nat} {A : SortedCode prog sA}
    {hLift : TySort.liftSort delta sA = some sO}
    {x : SemVal (SemTy.ofSorted (SortedCode.mkLift delta A hLift))}
    {vv out : Val} {cA : CVal}
    (hLow : lowerVal vv = .ok out)
    (hEv : EvalValSem prog Δ lvl ρ vv
      (SemTy.ofSorted (SortedCode.mkLift delta A hLift)) x (.lift cA)) :
    EvalValSem prog Δ lvl ρ out (SemTy.ofSorted A)
      (SortedCode.mkLift_down x) cA := by
  rcases evalValSem_lift_of_unrefineForConv hEv with
      ⟨iv, hLiftEq, hIn⟩ | ⟨n, T0, sv0, hNeuEq, hN, hB⟩
  · unfold lowerVal at hLow
    rw [hLiftEq] at hLow
    simp only [Except.ok.injEq] at hLow
    subst hLow
    exact hIn
  · unfold lowerVal at hLow
    rw [hNeuEq] at hLow
    simp only [Except.ok.injEq] at hLow
    subst hLow
    exact EvalValSem.ofRaw (.neu (.lower hN hB))

public theorem evalValSem_unrefineVal_base {prog : CProgram}
    {Δ : DefTable prog} {lvl : Nat} {ρ : Nat → SemEntry prog} :
    ∀ {v : Val} {T B : SemTy prog} {sv : SemVal T} {bv : SemVal B} {c : CVal},
      EvalValSem prog Δ lvl ρ v T sv c →
      BaseValEquiv prog T B sv bv →
      IsBaseTarget B →
      EvalValSem prog Δ lvl ρ (unrefineVal v) B bv c
  | v, T, B, sv, bv, c, hV, hBase, hTarget => by
    obtain ⟨T0, sv0, hRaw, hT, hV0⟩ := hV
    have hB : BaseValEquiv prog T0 B sv0 bv := hBase.transLeft hT hV0
    cases v with
    | refineMk v' _ =>
      cases hRaw with
      | ofProp _ _ =>
        exact False.elim (hB.toBaseEquiv.not_prop hTarget.1
          ⟨_, SemTyEquiv.refl _⟩)
      | refineMk hRv hTv hVv _ =>
        have hUn := BaseValEquiv.of_unrefine_target (SemTyEquiv.refl _)
          (SemValEquiv.refl _ _) hB hTarget
        have hSub : EvalValSem prog Δ lvl ρ v' B bv c :=
          ⟨_, _, hRv, SemTyEquiv.trans hTv hUn.1,
            SemValEquiv.trans hTv hUn.1 hVv hUn.2⟩
        simpa [unrefineVal] using
          evalValSem_unrefineVal_target (Or.inr hTarget) hSub
    | tupleLit es =>
      cases hRaw with
      | ofProp _ _ =>
        exact False.elim (hB.toBaseEquiv.not_prop hTarget.1
          ⟨_, SemTyEquiv.refl _⟩)
      | @tupleLit e1 e2 eRest _ _ vT x cs _ hTyEq hValEq hElems _ =>
        have hElemsU := evalValTupleElems_unrefineVal hElems
        have hUn := BaseValEquiv.of_unrefine_target (SemTyEquiv.refl _)
          (SemValEquiv.refl _ _) hB hTarget
        have hTupEq : SemTyEquiv
            (SemTy.ofSorted (SortedCode.mkTuple eRest.length vT)) B :=
          SemTyEquiv.trans (SemTyEquiv.symm hTyEq) hUn.1
        have hTupVal : SemValEquiv
            (SemTy.ofSorted (SortedCode.mkTuple eRest.length vT)) B
            ⟨⟨⟨x⟩⟩⟩ bv :=
          SemValEquiv.trans (SemTyEquiv.symm hTyEq) hUn.1
            (SemValEquiv.symm hTyEq hValEq) hUn.2
        obtain ⟨_, _, hRawU, hTEq', hVEq'⟩ := evalValTupleElems_map_raw
          rfl (by simp) hElemsU
        exact ⟨_, _, by simpa [unrefineVal] using hRawU,
          SemTyEquiv.trans hTEq' hTupEq,
          SemValEquiv.trans hTEq' hTupEq hVEq' hTupVal⟩
    | neu n =>
      cases hRaw with
      | ofProp _ _ =>
        exact False.elim (hB.toBaseEquiv.not_prop hTarget.1
          ⟨_, SemTyEquiv.refl _⟩)
      | neu hN =>
        simpa [unrefineVal] using hN.to_unrefine_valSem hB
      | unrefineNeu hN hTt hVt =>
        have hBaseEq := BaseValEquiv.equiv_of_baseView_notProp hB hTarget.1
        have hBTt : BaseValEquiv prog _ B _ bv :=
          (BaseValEquiv.ofUnrefine _).transLeft hTt hVt
            |>.transRight hBaseEq.1 hBaseEq.2
        simpa [unrefineVal] using hN.to_unrefine_valSem hBTt
    | space _ | cap | intTy _ | unitTy | unitLit | boolTy | boolLit _
    | neverTy | capRef _ | pi _ _ _ _ | lam _ | intLit _ | tupleTy _ _ _
    | refineTy _ _ | liftTy _ _ | lift _ | prop | propTrue | propAnd _ _
    | isTrue _ | trueIntro =>
      simpa [unrefineVal] using evalValSem_unrefine_atom hRaw hB hTarget.1
        (by intro n h; cases h) (by intro x p h; cases h)
        (by intro es h; cases h)

public theorem evalValSem_unrefineForConv_base {prog : CProgram}
    {Δ : DefTable prog} {lvl : Nat} {ρ : Nat → SemEntry prog} :
    ∀ {v : Val} {T B : SemTy prog} {sv : SemVal T} {bv : SemVal B} {c : CVal},
      EvalValSem prog Δ lvl ρ v T sv c →
      BaseValEquiv prog T B sv bv →
      IsBaseTarget B →
      EvalValSem prog Δ lvl ρ (unrefineForConv v) B bv c
  | v, T, B, sv, bv, c, hV, hBase, hTarget => by
    obtain ⟨T0, sv0, hRaw, hT, hV0⟩ := hV
    have hB : BaseValEquiv prog T0 B sv0 bv := hBase.transLeft hT hV0
    cases v with
    | refineMk v' _ =>
      cases hRaw with
      | ofProp _ _ =>
        exact False.elim (hB.toBaseEquiv.not_prop hTarget.1
          ⟨_, SemTyEquiv.refl _⟩)
      | refineMk hRv hTv hVv _ =>
        have hUn := BaseValEquiv.of_unrefine_target (SemTyEquiv.refl _)
          (SemValEquiv.refl _ _) hB hTarget
        have hSub : EvalValSem prog Δ lvl ρ v' B bv c :=
          ⟨_, _, hRv, SemTyEquiv.trans hTv hUn.1,
            SemValEquiv.trans hTv hUn.1 hVv hUn.2⟩
        simpa [unrefineForConv] using
          evalValSem_unrefineForConv_target (Or.inr hTarget) hSub
    | tupleLit es =>
      cases hRaw with
      | ofProp _ _ =>
        exact False.elim (hB.toBaseEquiv.not_prop hTarget.1
          ⟨_, SemTyEquiv.refl _⟩)
      | @tupleLit e1 e2 eRest _ _ vT x cs _ hTyEq hValEq hElems _ =>
        have hElemsU := evalValTupleElems_unrefineForConv hElems
        have hUn := BaseValEquiv.of_unrefine_target (SemTyEquiv.refl _)
          (SemValEquiv.refl _ _) hB hTarget
        have hTupEq : SemTyEquiv
            (SemTy.ofSorted (SortedCode.mkTuple eRest.length vT)) B :=
          SemTyEquiv.trans (SemTyEquiv.symm hTyEq) hUn.1
        have hTupVal : SemValEquiv
            (SemTy.ofSorted (SortedCode.mkTuple eRest.length vT)) B
            ⟨⟨⟨x⟩⟩⟩ bv :=
          SemValEquiv.trans (SemTyEquiv.symm hTyEq) hUn.1
            (SemValEquiv.symm hTyEq hValEq) hUn.2
        obtain ⟨_, _, hRawU, hTEq', hVEq'⟩ := evalValTupleElems_map_raw
          rfl (by simp) hElemsU
        exact ⟨_, _, by simpa [unrefineForConv] using hRawU,
          SemTyEquiv.trans hTEq' hTupEq,
          SemValEquiv.trans hTEq' hTupEq hVEq' hTupVal⟩
    | neu n =>
      cases hRaw with
      | ofProp _ _ =>
        exact False.elim (hB.toBaseEquiv.not_prop hTarget.1
          ⟨_, SemTyEquiv.refl _⟩)
      | neu hN =>
        obtain ⟨T', sv', hN', hB'⟩ :=
          evalNeuSem_stripUnrefineNeu hN hB hTarget.1
        simpa [unrefineForConv] using hN'.to_unrefine_valSem hB'
      | unrefineNeu hN hTt hVt =>
        have hBaseEq := BaseValEquiv.equiv_of_baseView_notProp hB hTarget.1
        have hBTt : BaseValEquiv prog _ B _ bv :=
          (BaseValEquiv.ofUnrefine _).transLeft hTt hVt
            |>.transRight hBaseEq.1 hBaseEq.2
        obtain ⟨T', sv', hN', hB'⟩ :=
          evalNeuSem_stripUnrefineNeu hN hBTt hTarget.1
        simpa [unrefineForConv] using hN'.to_unrefine_valSem hB'
    | space _ | cap | intTy _ | unitTy | unitLit | boolTy | boolLit _
    | neverTy | capRef _ | pi _ _ _ _ | lam _ | intLit _ | tupleTy _ _ _
    | refineTy _ _ | liftTy _ _ | lift _ | prop | propTrue | propAnd _ _
    | isTrue _ | trueIntro =>
      simpa [unrefineForConv] using evalValSem_unrefine_atom hRaw hB
        hTarget.1 (by intro n h; cases h) (by intro x p h; cases h)
        (by intro es h; cases h)

public inductive TupleTailSlice {prog : CProgram} :
    {m : Nat} → {TFull : TupleSem} → TupleTail0 prog m TFull →
    TFull.Carrier → (ix : Nat) →
    {k : Nat} → {T : TupleSem} → TupleTail0 prog k T → T.Carrier →
    Prop where
  | zero {m : Nat} {T : TupleSem} (vT : TupleTail0 prog m T)
      (x : T.Carrier) :
      TupleTailSlice vT x 0 vT x
  | succ {m : Nat} {A : SemType.{0}} {vA : BaseView0 prog A}
      {R : A.Carrier → TupleSem}
      {vR : ∀ a, TupleTail0 prog (m + 1) (R a)}
      (p : (TupleSem.cons A R).Carrier) {ix k : Nat} {T : TupleSem}
      {vT : TupleTail0 prog k T} {x : T.Carrier} :
      TupleTailSlice (vR p.1) p.2 ix vT x →
      TupleTailSlice (.cons vA vR) p (ix + 1) vT x

private theorem TupleTailSlice.step_last {prog : CProgram} :
    ∀ {m : Nat} {TFull : TupleSem} {vTFull : TupleTail0 prog m TFull}
      {xFull : TFull.Carrier} {ix : Nat} {A : SemType.{0}}
      {vA : BaseView0 prog A} {x : A.Carrier},
      TupleTailSlice vTFull xFull ix (.last vA) x →
      ∀ (hIx : ix < m),
        tupleTailProjTy vTFull ix hIx xFull = .s0 ⟨A, .base vA⟩ ∧
        HEq (tupleTailProjVal vTFull ix hIx xFull)
          (⟨⟨⟨x⟩⟩⟩ :
            SemVal (SemTy.ofSorted (.s0 ⟨A, .base vA⟩)))
  | _, _, _, _, _, _, _, _, .zero _ _, _ =>
    ⟨rfl, HEq.rfl⟩
  | _, _, _, _, _, _, _, _, .succ p hRest, hIx =>
    TupleTailSlice.step_last hRest (Nat.lt_of_succ_lt_succ hIx)

private theorem TupleTailSlice.step_cons {prog : CProgram} :
    ∀ {m : Nat} {TFull : TupleSem} {vTFull : TupleTail0 prog m TFull}
      {xFull : TFull.Carrier} {ix k : Nat} {A : SemType.{0}}
      {vA : BaseView0 prog A} {R : A.Carrier → TupleSem}
      {vR : ∀ a, TupleTail0 prog (k + 1) (R a)}
      {p : (TupleSem.cons A R).Carrier},
      TupleTailSlice vTFull xFull ix (.cons vA vR) p →
      ∀ (hIx : ix < m),
        tupleTailProjTy vTFull ix hIx xFull = .s0 ⟨A, .base vA⟩ ∧
        HEq (tupleTailProjVal vTFull ix hIx xFull)
          (⟨⟨⟨p.1⟩⟩⟩ :
            SemVal (SemTy.ofSorted (.s0 ⟨A, .base vA⟩))) ∧
        TupleTailSlice vTFull xFull (ix + 1) (vR p.1) p.2
  | _, _, _, _, _, _, _, _, _, _, p, .zero (.cons _ _) _, _ =>
    ⟨rfl, HEq.rfl, .succ p (.zero _ _)⟩
  | _, _, _, _, _, _, _, _, _, _, _p, .succ q hRest, hIx =>
    let ⟨hTy, hVal, hNext⟩ :=
      TupleTailSlice.step_cons hRest (Nat.lt_of_succ_lt_succ hIx)
    ⟨hTy, hVal, .succ q hNext⟩

private theorem seval_prop_pack_of_eqProp {prog : CProgram} {p1 p2 : SemProp}
    (hEq : EqProp p1 p2) :
    (SortedCode.prop (prog := prog) p1).pack =
      (SortedCode.prop (prog := prog) p2).pack :=
  SortedCode.pack_eq_of_equiv (by decide)
    ((SemTyEquiv.prop_iff_eqProp (prog := prog)).mpr hEq)

private theorem evalValSem_cast_heq {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val}
    {C1 C2 : SortedCode prog .s0} {sv1 : SemVal (SemTy.ofSorted C1)}
    {sv2 : SemVal (SemTy.ofSorted C2)} {c : CVal}
    (hC : C1 = C2) (hSv : HEq sv1 sv2)
    (h : EvalValSem prog Δ lvl ρ v (SemTy.ofSorted C1) sv1 c) :
    EvalValSem prog Δ lvl ρ v (SemTy.ofSorted C2) sv2 c := by
  subst hC; cases hSv; exact h

private theorem s0_base_equiv_of_nonPropEq0 {prog : CProgram}
    {t1 t2 : Space0Ty prog} (h : NonPropEq0 t1 t2) :
    SemTyEquiv (SemTy.ofSorted (SortedCode.s0 t1).mkBaseOf)
      (SemTy.ofSorted (SortedCode.s0 t2).mkBaseOf) := by
  have hPack :=
    SortedCode.pack_eq_of_nonPropEq0 (SortedCode.mkBaseOf_nonPropEq0 h)
  have hU : SemTyEquiv
      (SemTy.ofSorted (SortedCode.unpack .s0
        (SortedCode.s0 t1).mkBaseOf.pack))
      (SemTy.ofSorted (SortedCode.unpack .s0
        (SortedCode.s0 t2).mkBaseOf.pack)) := by
    dsimp only [SortedCode.mkBaseOf] at hPack ⊢
    rw [hPack]; exact SemTyEquiv.refl _
  exact SemTyEquiv.trans (SemTyEquiv.symm (SortedCode.unpack_pack _))
    (SemTyEquiv.trans hU (SortedCode.unpack_pack _))

private theorem predOfVal_base_propTrue {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog}
    {A0 A : Space0Ty prog}
    (hBase0 : ∀ z, (SortedCode.s0 A0).predOf z = SemProp.propTrue)
    {y : SemVal (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)}
    (hV0 : SemValEquiv (SemTy.sortTy .s0) (SemTy.sortTy .s0)
      (SortedCode.s0 A0).pack (SortedCode.s0 A).pack) :
    EvalValSem prog Δ lvl ρ .propTrue (SemTy.sortTy .prop)
      (SortedCode.prop ((SortedCode.s0 A).predOf y)).pack .propTrue := by
  have hNon := nonPropEq0_of_pack_valEq hV0
  have hBaseEq := s0_base_equiv_of_nonPropEq0 hNon
  have hBaseSym := SemTyEquiv.symm hBaseEq
  let y0 := hBaseSym.transport y
  have hY0 : SemValEquiv (SemTy.ofSorted (SortedCode.s0 A0).mkBaseOf)
      (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) y0 y :=
    SemValEquiv.symm hBaseSym (hBaseSym.transport_spec y)
  have hEqProp := SortedCode.predOf_eqProp hNon hY0
  rw [hBase0 y0] at hEqProp
  have hPackEq := seval_prop_pack_of_eqProp (prog := prog) hEqProp
  rw [← hPackEq]
  exact EvalValSem.ofRaw .propTrue

private theorem EvalValTupleElems.val_len_eq {prog : CProgram}
    {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} :
    ∀ {n : Nat} {T : TupleSem} {vT : TupleTail0 prog n T}
      {vs : List Val} {x : T.Carrier} {cs : List CVal},
      EvalValTupleElems prog Δ lvl ρ vT vs x cs → vs.length = cs.length
  | _, _, _, _, _, _, .last _ _ _ => rfl
  | _, _, _, _, _, _, .cons _ _ _ hRest => by
    simp [EvalValTupleElems.val_len_eq hRest]

private theorem refineTy_pred_base_spec {prog : CProgram}
    (A1 : Space0Ty prog)
    (P1 : SemVal (SemTy.ofSorted (SortedCode.s0 A1)) → SemProp)
    (A : Space0Ty prog)
    (hV0 : SemValEquiv (SemTy.sortTy .s0) (SemTy.sortTy .s0)
      ((SortedCode.s0 A1).mkRefine P1).pack (SortedCode.s0 A).pack) :
    SemTyEquiv (SemTy.ofSorted (SortedCode.s0 A1).mkBaseOf)
      (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) := by
  have hEqRef := SortedCode.mkBaseOf_mkRefine (SortedCode.s0 A1) P1
  rcases A1 with ⟨A1t, A1v⟩
  cases A1v with
  | base b1 =>
    have hNon := nonPropEq0_of_pack_valEq
      (by dsimp only [SortedCode.mkRefine] at hV0; exact hV0)
    have hBase := s0_base_equiv_of_nonPropEq0 hNon
    rw [← hEqRef]
    dsimp only [SortedCode.mkBaseOf] at hBase ⊢
    simpa [SortedCode.mkRefine] using hBase
  | refine b1 P0 =>
    have hNon := nonPropEq0_of_pack_valEq
      (by dsimp only [SortedCode.mkRefine] at hV0; exact hV0)
    have hBase := s0_base_equiv_of_nonPropEq0 hNon
    rw [← hEqRef]
    dsimp only [SortedCode.mkBaseOf] at hBase ⊢
    simpa [SortedCode.mkRefine] using hBase

private theorem refineTy_pred_eqProp {prog : CProgram}
    (A1 : Space0Ty prog)
    (P1 : SemVal (SemTy.ofSorted (SortedCode.s0 A1)) → SemProp)
    (A : Space0Ty prog)
    (hV0 : SemValEquiv (SemTy.sortTy .s0) (SemTy.sortTy .s0)
      ((SortedCode.s0 A1).mkRefine P1).pack (SortedCode.s0 A).pack)
    (y : SemVal (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf))
    (hBaseEq : SemTyEquiv (SemTy.ofSorted (SortedCode.s0 A1).mkBaseOf)
      (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)) :
    let hBaseSym := SemTyEquiv.symm hBaseEq
    let y1 := hBaseSym.transport y
    let lp := (SortedCode.s0 A1).predOf y1
    let q : (SemType.ofProp lp).Carrier → SemProp := fun pf =>
      P1 (SortedCode.mkRefineMk (SortedCode.s0 A1) y1 pf.down.1)
    EqProp (SemProp.and lp q) ((SortedCode.s0 A).predOf y) := by
  intro hBaseSym y1 lp q
  have hY1 : SemValEquiv (SemTy.ofSorted (SortedCode.s0 A1).mkBaseOf)
      (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) y1 y :=
    SemValEquiv.symm hBaseSym (hBaseSym.transport_spec y)
  cases A1 with | mk A1t A1v =>
  cases A1v with
  | base b1 =>
    let A0 : Space0Ty prog :=
      ⟨SemType.refine _ (fun a => P1 ⟨⟨⟨a⟩⟩⟩),
        .refine b1 (fun a => P1 ⟨⟨⟨a⟩⟩⟩)⟩
    have hNon : NonPropEq0 A0 A := nonPropEq0_of_pack_valEq hV0
    have hEqRef := SortedCode.predOf_eqProp hNon hY1
    have hy1Eq : (⟨⟨⟨y1.down.down.down⟩⟩⟩ :
        SemVal (SemTy.ofSorted (SortedCode.s0 ⟨A1t, .base b1⟩))) = y1 := by
      rcases y1 with ⟨⟨⟨_⟩⟩⟩; rfl
    have hMid : EqProp (SemProp.and lp q) (A0.predFn y1.down.down.down) := by
      let x0 : (SemType.ofProp lp).Carrier :=
        PLift.up ⟨trivial, .trueIntro, SemProp.propTrue.trueRel⟩
      refine ⟨?_, ?_⟩
      · constructor
        · intro ⟨_, hQ⟩
          simpa [A0, Space0Ty.predFn, TyView0.predFn, q, SortedCode.mkRefineMk,
            hy1Eq] using hQ
        · intro hP
          refine ⟨x0, ?_⟩
          simpa [A0, Space0Ty.predFn, TyView0.predFn, q, SortedCode.mkRefineMk,
            hy1Eq] using hP
      · intro c
        constructor
        · intro hAnd
          rcases hAnd with hNo | ⟨_, hAll⟩
          · refine (A0.predFn y1.down.down.down).falseRel ?_ c
            intro hP
            apply hNo
            refine ⟨x0, ?_⟩
            simpa [A0, Space0Ty.predFn, TyView0.predFn, q,
              SortedCode.mkRefineMk, hy1Eq] using hP
          · simpa [A0, Space0Ty.predFn, TyView0.predFn, q,
              SortedCode.mkRefineMk, hy1Eq] using hAll x0
        · intro hC
          by_cases hP : (A0.predFn y1.down.down.down).holds
          · refine Or.inr ⟨SemProp.propTrue.trueRel, fun _ => ?_⟩
            simpa [A0, Space0Ty.predFn, TyView0.predFn, q,
              SortedCode.mkRefineMk, hy1Eq] using hC
          · refine Or.inl ?_
            intro ⟨_, hQ⟩
            apply hP
            simpa [A0, Space0Ty.predFn, TyView0.predFn, q,
              SortedCode.mkRefineMk, hy1Eq] using hQ
    exact hMid.trans hEqRef
  | refine b1 P0 =>
    let P' := fun a =>
      SemProp.and (P0 a) (fun pf => P1 ⟨⟨⟨⟨a, pf.down.1⟩⟩⟩⟩)
    let A0 : Space0Ty prog := ⟨SemType.refine _ P', .refine b1 P'⟩
    have hNon : NonPropEq0 A0 A := nonPropEq0_of_pack_valEq hV0
    have hEqRef := SortedCode.predOf_eqProp hNon hY1
    have hy1Eq : (⟨⟨⟨y1.down.down.down⟩⟩⟩ :
        SemVal (SemTy.ofSorted
          (SortedCode.s0 ⟨SemType.refine _ P0, .refine b1 P0⟩).mkBaseOf)) =
        y1 := by
      rcases y1 with ⟨⟨⟨_⟩⟩⟩; rfl
    have hMid : EqProp (SemProp.and lp q) (A0.predFn y1.down.down.down) := by
      simpa [A0, Space0Ty.predFn, TyView0.predFn, P', lp, q,
        SortedCode.predOf, SortedCode.mkRefineMk, hy1Eq] using
        EqProp.refl (SemProp.and lp q)
    exact hMid.trans hEqRef

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
mutual
  public theorem evalArgList_sound_sem {fuel : Nat} {prog : CProgram}
      {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
      {lvl : Nat} {ρ : Nat → SemEntry prog}
      {env : List Val} {sEnv : List (SemEntry prog)}
      {es : List Term} {vs : List Val} {sArgs : List (SemEntry prog)}
      (hEval : evalList fuel prog env es = .ok vs)
      (hEnv : EvalValListSem prog Δ lvl ρ env sEnv)
      (hS : SEvalList prog Δ sEnv es sArgs) :
      EvalValListSem prog Δ lvl ρ vs sArgs := by
    cases hS with
    | nil =>
      unfold evalList at hEval
      simp only [Except.ok.injEq] at hEval
      subst hEval
      exact .nil
    | @cons _ a as T0 sv0 e rest hA hTa hVa hRest =>
      unfold evalList at hEval
      obtain ⟨v, hV, h1⟩ := except_bind_ok hEval
      obtain ⟨vs', hVs', hOk⟩ := except_bind_ok h1
      cases hOk
      obtain ⟨Tv, sv', hRaw, hTv, hVv⟩ :=
        eval_sound_sem hDefValid hV hEnv ⟨_, _, hA, hTa, hVa⟩
      exact .cons hRaw hTv hVv e.rel
        (evalArgList_sound_sem hDefValid hVs' hEnv hRest)
  termination_by (fuel, es.length + 1)

  public theorem evalList_sound_sem {fuel : Nat} {prog : CProgram}
      {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
      {lvl : Nat} {ρ : Nat → SemEntry prog}
      {env : List Val} {sEnv : List (SemEntry prog)}
      {es : List Term} {vs : List Val}
      {n : Nat} {T : TupleSem} {vT : TupleTail0 prog n T}
      {x : T.Carrier} {cs : List CVal}
      (hEval : evalList fuel prog env es = .ok vs)
      (hEnv : EvalValListSem prog Δ lvl ρ env sEnv)
      (hS : SEvalTupleElems prog Δ sEnv vT es x cs) :
      EvalValTupleElems prog Δ lvl ρ vT vs x cs := by
    cases hS with
    | @last _ A vA e Te sve a ca hE hTe hVe =>
      unfold evalList at hEval
      obtain ⟨v, hV, h1⟩ := except_bind_ok hEval
      obtain ⟨vs', hNil, hOk⟩ := except_bind_ok h1
      simp only [evalList, Except.ok.injEq] at hNil
      subst hNil
      cases hOk
      obtain ⟨Tv, sv0, hRaw, hTv, hVv⟩ :=
        eval_sound_sem hDefValid hV hEnv ⟨_, _, hE, hTe, hVe⟩
      exact .last hRaw hTv hVv
    | @cons _ n' A vA R vR e es' Te sve a rest ca csR hE hTe hVe hRest =>
      unfold evalList at hEval
      obtain ⟨v, hV, h1⟩ := except_bind_ok hEval
      obtain ⟨vs', hVs', hOk⟩ := except_bind_ok h1
      cases hOk
      obtain ⟨Tv, sv0, hRaw, hTv, hVv⟩ :=
        eval_sound_sem hDefValid hV hEnv ⟨_, _, hE, hTe, hVe⟩
      exact .cons hRaw hTv hVv
        (evalList_sound_sem hDefValid hVs' hEnv hRest)
  termination_by (fuel, es.length + 1)

  public theorem eval_sound_sem {fuel : Nat} {prog : CProgram}
      {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
      {lvl : Nat} {ρ : Nat → SemEntry prog}
      {env : List Val} {sEnv : List (SemEntry prog)}
      {t : Term} {v : Val} {T : SemTy prog} {sv : SemVal T} {c : CVal}
      (hEval : eval fuel prog env t = .ok v)
      (hEnv : EvalValListSem prog Δ lvl ρ env sEnv)
      (hS : SEval prog Δ sEnv t T sv c) :
      EvalValSem prog Δ lvl ρ v T sv c := by
    cases fuel with
    | zero => simp [eval] at hEval
    | succ fuel' =>
      obtain ⟨T0, sv0, hRaw, hTOut, hVOut⟩ := hS
      suffices hOut : EvalValSem prog Δ lvl ρ v T0 sv0 c from
        hOut.cast hTOut hVOut
      cases hRaw with
      | space0 =>
        simp only [eval, Except.ok.injEq] at hEval; subst hEval
        exact EvalValSem.ofRaw .space0
      | space1 =>
        simp only [eval, Except.ok.injEq] at hEval; subst hEval
        exact EvalValSem.ofRaw .space1
      | prop =>
        simp only [eval, Except.ok.injEq] at hEval; subst hEval
        exact EvalValSem.ofRaw .prop
      | propTrue =>
        simp only [eval, Except.ok.injEq] at hEval; subst hEval
        exact EvalValSem.ofRaw .propTrue
      | intTy _ ty =>
        simp only [eval, Except.ok.injEq] at hEval; subst hEval
        exact EvalValSem.ofRaw (.intTy ty)
      | unitTy =>
        simp only [eval, Except.ok.injEq] at hEval; subst hEval
        exact EvalValSem.ofRaw .unitTy
      | boolTy =>
        simp only [eval, Except.ok.injEq] at hEval; subst hEval
        exact EvalValSem.ofRaw .boolTy
      | neverTy =>
        simp only [eval, Except.ok.injEq] at hEval; subst hEval
        exact EvalValSem.ofRaw .neverTy
      | unitLit =>
        simp only [eval, Except.ok.injEq] at hEval; subst hEval
        exact EvalValSem.ofRaw .unitLit
      | boolLit _ b =>
        simp only [eval, Except.ok.injEq] at hEval; subst hEval
        exact EvalValSem.ofRaw (.boolLit b)
      | intLit _ val =>
        simp only [eval, Except.ok.injEq] at hEval; subst hEval
        exact EvalValSem.ofRaw (.intLit val)
      | trueIntro =>
        simp only [eval, Except.ok.injEq] at hEval; subst hEval
        exact EvalValSem.ofProp (fun _ => .trueIntro)
          (SemProp.isTrue true).trueRel
      | isTrue hC hTc hVc =>
        unfold eval at hEval; dsimp only at hEval
        obtain ⟨cv, hCEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        obtain ⟨Tc', svc', hRawC, hTc', hVc'⟩ :=
          eval_sound_sem hDefValid hCEv hEnv ⟨_, _, hC, hTc, hVc⟩
        exact EvalValSem.ofRaw (.isTrue hRawC hTc' hVc')
      | @propAndTrueLeft _ l r lp q Tl Tr sl sr a0 _ hRel0 TcAll svcAll cAll
          hL hTl hVl hAll hTcAll hVcAll hR hTr hVr hProp =>
        unfold eval at hEval; dsimp only at hEval
        obtain ⟨lv, hLEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        obtain ⟨Tl', sl', hRawL, hTl', hVl'⟩ :=
          eval_sound_sem hDefValid hLEv hEnv ⟨_, _, hL, hTl, hVl⟩
        rcases a0 with ⟨⟨hLp, _⟩⟩
        have hAll' : ∀ a cA (hRel : (SemTy.prop lp).toSemType.valRel cA
              (SemVal.ofPropCarrier a)),
            ∃ cRes, SEval prog Δ
              (⟨SemTy.prop lp, SemVal.ofPropCarrier a, cA, hRel⟩ :: sEnv)
              r (SemTy.sortTy .prop) (SortedCode.prop (q a)).pack cRes :=
          fun a cA hRel => ⟨cAll a cA hRel,
            ⟨_, _, hAll a cA hRel, hTcAll a cA hRel, hVcAll a cA hRel⟩⟩
        have hR' : SEval prog Δ
            (⟨SemTy.prop lp, SemVal.mkProp hLp ⟨.trueIntro, lp.trueRel⟩,
              .trueIntro, lp.trueRel⟩ :: sEnv)
            r (SemTy.sortTy .prop)
            (SortedCode.prop
              (q (PLift.up ⟨hLp, .trueIntro, lp.trueRel⟩))).pack
            c := by
          have hSub : SEval prog Δ
              (⟨SemTy.prop lp, SemVal.ofPropCarrier ⟨⟨hLp, .trueIntro,
                lp.trueRel⟩⟩, .trueIntro, hRel0⟩ :: sEnv)
              r (SemTy.sortTy .prop)
              (SortedCode.prop
                (q ⟨⟨hLp, .trueIntro, lp.trueRel⟩⟩)).pack c :=
            ⟨_, _, hR, hTr, hVr⟩
          simpa [SemVal.ofPropCarrier, SemVal.mkProp] using hSub
        exact EvalValSem.ofRaw
          (.propAndTrueLeft hRawL hTl' hVl' hEnv hAll' hLp hR' hProp)
      | @propAndTrueRight l lp q Tl sl cL eQ TcAll svcAll cAll
          heQ hL hTl hVl hNe hProp hAll hTcAll hVcAll =>
        unfold eval at hEval; dsimp only at hEval
        obtain ⟨lv, hLEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        obtain ⟨Tl', sl', hRawL, hTl', hVl'⟩ :=
          eval_sound_sem hDefValid hLEv hEnv ⟨_, _, hL, hTl, hVl⟩
        cases hEnv with
        | cons hHead hTq hVq hRelq hTail =>
          cases hTail with
          | nil =>
            have hRelRaw : _ := (SemValEquiv.valRelIff hTq hVq _).mpr hRelq
            let eQ0 : SemEntry prog := ⟨_, _, _, hRelRaw⟩
            have heQ0 : eQ0.cval = .propTrue := heQ
            have hAllVar : ∀ a cA (hRel : (SemTy.prop lp).toSemType.valRel cA
                  (SemVal.ofPropCarrier a)),
                ∃ cRes, SEval prog Δ
                  (⟨SemTy.prop lp, SemVal.ofPropCarrier a, cA,
                    hRel⟩ :: [eQ0])
                  (.var 1) (SemTy.sortTy .prop)
                  (SortedCode.prop (q a)).pack cRes := by
              intro a cA hRel
              have hS1 := SEval.ofRaw (.var (prog := prog) (Δ := Δ)
                (sEnv := [⟨SemTy.prop lp, SemVal.ofPropCarrier a, cA, hRel⟩,
                  eQ0]) (ix := 1) (e := eQ0) rfl)
              have hAllEx : SEval prog Δ
                  (⟨SemTy.prop lp, SemVal.ofPropCarrier a, cA, hRel⟩ ::
                    [⟨_, _, _, hRelq⟩])
                  (.var 1) (SemTy.sortTy .prop)
                  (SortedCode.prop (q a)).pack (cAll a cA hRel) :=
                ⟨_, _, hAll a cA hRel, hTcAll a cA hRel, hVcAll a cA hRel⟩
              obtain ⟨T1, sv1, hRaw1, hT1, hV1⟩ := hAllEx
              generalize hc : cAll a cA hRel = c1 at hRaw1
              cases hRaw1 with
              | @var _ _ e1 hGet1 =>
                cases e1
                simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.some.injEq] at hGet1
                cases hGet1
                exact ⟨_, hS1.cast (SemTyEquiv.trans hTq hT1)
                  (SemValEquiv.trans hTq hT1 hVq hV1)⟩
            exact EvalValSem.ofRaw (.propAndVar1True (eQ := eQ0) heQ0 hRawL
              hTl' hVl' hNe hProp hHead hAllVar)
      | @propAnd _ l r lp q Tl sl cL TcAll svcAll cAll
          hL hTl hVl hNe hNot hAll hTcAll hVcAll =>
        unfold eval at hEval; dsimp only at hEval
        obtain ⟨lv, hLEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        obtain ⟨Tl', sl', hRawL, hTl', hVl'⟩ :=
          eval_sound_sem hDefValid hLEv hEnv ⟨_, _, hL, hTl, hVl⟩
        have hAll' : ∀ a cA (hRel : (SemTy.prop lp).toSemType.valRel cA
              (SemVal.ofPropCarrier a)),
            ∃ cRes, SEval prog Δ
              (⟨SemTy.prop lp, SemVal.ofPropCarrier a, cA, hRel⟩ :: sEnv)
              r (SemTy.sortTy .prop) (SortedCode.prop (q a)).pack cRes :=
          fun a cA hRel => ⟨cAll a cA hRel,
            ⟨_, _, hAll a cA hRel, hTcAll a cA hRel, hVcAll a cA hRel⟩⟩
        by_cases hCase : r = .var 1 ∧ env.length = 1
        · rcases hCase with ⟨rfl, hLen⟩
          cases hEnv with
          | nil => cases hLen
          | cons hHead hTq hVq hRelq hTail =>
            cases hTail with
            | cons _ _ _ _ _ => cases hLen
            | nil =>
              have hRelRaw : _ := (SemValEquiv.valRelIff hTq hVq _).mpr hRelq
              let eQ0 : SemEntry prog := ⟨_, _, _, hRelRaw⟩
              have heQNe : eQ0.cval ≠ .propTrue := by
                intro hEq
                rcases hNot with hNeR | hNeEnv
                · exact hNeR rfl
                · apply hNeEnv; simp [semEnvCvals]; exact hEq
              have hAllVar : ∀ a cA
                  (hRel : (SemTy.prop lp).toSemType.valRel cA
                    (SemVal.ofPropCarrier a)),
                  ∃ cRes, SEval prog Δ
                    (⟨SemTy.prop lp, SemVal.ofPropCarrier a, cA, hRel⟩ ::
                      [eQ0])
                    (.var 1) (SemTy.sortTy .prop)
                    (SortedCode.prop (q a)).pack cRes := by
                intro a cA hRel
                have hS1 := SEval.ofRaw (.var (prog := prog) (Δ := Δ)
                  (sEnv := [⟨SemTy.prop lp, SemVal.ofPropCarrier a, cA,
                    hRel⟩,
                    eQ0]) (ix := 1) (e := eQ0) rfl)
                obtain ⟨cRes, hAllEx⟩ := hAll' a cA hRel
                obtain ⟨T1, sv1, hRaw1, hT1, hV1⟩ := hAllEx
                cases hRaw1 with
                | var hGet1 =>
                  cases hGet1
                  exact ⟨_, hS1.cast (SemTyEquiv.trans hTq hT1)
                    (SemValEquiv.trans hTq hT1 hVq hV1)⟩
              exact EvalValSem.ofRaw
                (.propAndVar1 (eQ := eQ0) heQNe hRawL hTl' hVl' hNe hHead
                  hAllVar)
        · have hOr : r ≠ .var 1 ∨ env.length ≠ 1 := by
            by_cases hr : r = .var 1
            · exact Or.inr (fun hl => hCase ⟨hr, hl⟩)
            · exact Or.inl hr
          simpa [EvalValListSem.toEvalValList] using EvalValSem.ofRaw
            (.propAnd hRawL hTl' hVl' hNe hOr hEnv hAll')
      | predOf hTy hTt hVt hVal hTv hVv hP =>
        unfold eval at hEval; dsimp only at hEval
        obtain ⟨tv, hTEv, h1⟩ := except_bind_ok hEval
        obtain ⟨vv, hVEv, hPred⟩ := except_bind_ok h1
        have hTySem := eval_sound_sem hDefValid hTEv hEnv
          ⟨_, _, hTy, hTt, hVt⟩
        have hValSem :=
          eval_sound_sem hDefValid hVEv hEnv ⟨_, _, hVal, hTv, hVv⟩
        exact predOfVal_sound_sem hDefValid hPred hTySem (SemTyEquiv.refl _)
          (SemValEquiv.refl _ _) hValSem (SemTyEquiv.refl _)
          (SemValEquiv.refl _ _) hP
      | propAndIntro hL hTl hVl hR hTr hVr =>
        simp only [eval, Except.ok.injEq] at hEval; subst hEval
        exact EvalValSem.ofProp (fun _ => .trueIntro) (SemProp.and _ _).trueRel
      | propWeaken _ _ _ _ _ _ _ | liaProof _ _ _ _ _ _ _ _ _
      | intEqSubst _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        simp only [eval, Except.ok.injEq] at hEval; subst hEval
        exact EvalValSem.ofProp (fun _ => .trueIntro) (SemProp.trueRel _)
      | @var _ ix e hGet =>
        unfold eval at hEval; dsimp only at hEval
        obtain ⟨v', hSome, hRes⟩ := evalValListSem_getElem? hEnv hGet
        rw [hSome] at hEval
        simp only [Except.ok.injEq] at hEval
        subst hEval
        exact hRes
      | @defRef _ id d e hDef hPure hDelta hBody =>
        unfold eval at hEval; dsimp only at hEval
        rw [hDef] at hEval; dsimp only at hEval
        split at hEval
        · obtain ⟨d', hDef', _, hBodySem, _⟩ := hDefValid.1 id e hDelta
          have hDEq : d = d' := Option.some.inj (hDef.symm.trans hDef')
          subst hDEq
          exact eval_sound_sem hDefValid hEval .nil hBodySem
        · simp only [Except.ok.injEq] at hEval; subst hEval
          exact EvalValSem.ofRaw (.neu (.defRef hDef hPure hDelta hBody))
      | @pi _ sA sB m dom cod A B cDom Td svd Tc svc cCod
          hDom hTd hVd hCod hTc hVc =>
        unfold eval at hEval; dsimp only at hEval
        obtain ⟨domV, hDomEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        obtain ⟨Td', svd', hRawD, hTd', hVd'⟩ :=
          eval_sound_sem hDefValid hDomEv hEnv ⟨_, _, hDom, hTd, hVd⟩
        have hCod' : ∀ (a : SemVal (SemTy.ofSorted A)) (cA : CVal)
              (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
            SEval prog Δ (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv) cod
              (SemTy.sortTy sB) (B a).pack (cCod a cA hRel) :=
          fun a cA hRel =>
            ⟨_, _, hCod a cA hRel, hTc a cA hRel, hVc a cA hRel⟩
        exact EvalValSem.ofRaw (.pi hRawD hTd' hVd' hEnv hCod')
      | lam hBody hTb hVb =>
        simp only [eval, Except.ok.injEq] at hEval; subst hEval
        have hBody' : ∀ a cA
            (hRel : (SemTy.ofSorted _).toSemType.valRel cA a),
            SEval prog Δ (⟨_, a, cA, hRel⟩ :: sEnv) _ _ _ _ :=
          fun a cA hRel =>
            ⟨_, _, hBody a cA hRel, hTb a cA hRel, hVb a cA hRel⟩
        exact EvalValSem.ofRaw (.lam hEnv hBody')
      | @app _ sA sB A B fn arg Tf Ta f0 a0 f a cl cA _
          hFn hBf hArg hTa hVa hBody =>
        unfold eval at hEval; dsimp only at hEval
        obtain ⟨fnV, hFnEv, h1⟩ := except_bind_ok hEval
        obtain ⟨argV, hArgEv, hApp⟩ := except_bind_ok h1
        have hFnSem := eval_sound_sem hDefValid hFnEv hEnv
          ⟨_, _, hFn, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩
        have hArgSem := eval_sound_sem hDefValid hArgEv hEnv
          ⟨_, _, hArg, hTa, hVa⟩
        by_cases hPropOut : ∀ x, IsPropTy (SemTy.ofSorted (B x))
        · have hPropB : IsPropTy (SemTy.ofSorted (B a)) := hPropOut a
          have ⟨p, hp⟩ := hPropB
          have hPiRel := hFnSem.toEvalVal.2
          have hFRel : (SemTy.ofSorted (SortedCode.mkPi A B)).toSemType.valRel
              (.lam cl) f :=
            hBf.valRel hPiRel
          rcases (SortedCode.mkPi_valRel (.lam cl) f).mp hFRel with
            ⟨_, hAbs⟩ | ⟨cl', hClEq, hClSpec⟩
          · cases hAbs
          · have hClInj : cl = cl' := CVal.lam.inj hClEq
            subst hClInj
            obtain ⟨cRes', hBody', hRelRes'⟩ :=
              hClSpec a cA hArgSem.toEvalVal.2
            have hCEq : c = cRes' := CEval_det hBody hBody'
            subst hCEq
            have hPRel : p.valRel c :=
              (SemValEquiv.valRelIff hp (hp.transport_spec _) c).mp hRelRes'
            have hCEvalFn : ∀ {lvl' : Nat} {ρ' : Nat → SemEntry prog},
                AssignExt lvl ρ lvl' ρ' →
                EvalVal prog (fun i => (ρ' i).cval) v c := by
              intro lvl' ρ' hExt
              exact applyVal_sound_cval hApp
                (hFnSem.monoAssign hExt).toEvalVal.1
                (hArgSem.monoAssign hExt).toEvalVal.1 hBody
            exact (EvalValSem.ofProp
              (sv := hp.transport (SortedCode.mkPi_app f a))
              hCEvalFn hPRel).cast (SemTyEquiv.symm hp)
              (IsPropTy.valEq ⟨p, SemTyEquiv.refl _⟩
                (SemTyEquiv.symm hp) _ _)
        · obtain ⟨xNot, hxNot⟩ := Classical.not_forall.mp hPropOut
          have hNotPi : ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkPi A B)) :=
            not_isPropTy_pi A B xNot hxNot
          have hFnCast := evalValSem_unrefineForConv_base hFnSem hBf
            (IsBaseTarget.mkPi A B hNotPi)
          have hApp' : applyVal fuel' prog (unrefineForConv fnV) argV =
              .ok v := by
            simpa [applyVal, unrefineForConv_idemp] using hApp
          exact applyVal_sound_sem hDefValid hApp' hFnCast hArgSem hBody
      | @appTrueIntro _ sA sB A B fn arg Tf Ta f0 a0 f a cA
          hFn hBf hArg hTa hVa hPropOut =>
        unfold eval at hEval; dsimp only at hEval
        obtain ⟨fnV, hFnEv, h1⟩ := except_bind_ok hEval
        obtain ⟨argV, hArgEv, hApp⟩ := except_bind_ok h1
        have hFnSem := eval_sound_sem hDefValid hFnEv hEnv
          ⟨_, _, hFn, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩
        have hArgSem := eval_sound_sem hDefValid hArgEv hEnv
          ⟨_, _, hArg, hTa, hVa⟩
        have hPropB : IsPropTy (SemTy.ofSorted (B a)) := hPropOut a
        have ⟨p, hp⟩ := hPropB
        have hCEval : ∀ {lvl' : Nat} {ρ' : Nat → SemEntry prog},
            AssignExt lvl ρ lvl' ρ' →
            EvalVal prog (fun i => (ρ' i).cval) v .trueIntro := by
          intro lvl' ρ' hExt
          rcases evalVal_trueIntro_of_unrefineForConv
              (hFnSem.monoAssign hExt).toEvalVal.1 with hTI | ⟨n, hNeu, hN⟩
          · unfold applyVal at hApp
            rw [hTI] at hApp
            simp at hApp
          · unfold applyVal at hApp
            rw [hNeu] at hApp
            simp only [Except.ok.injEq] at hApp
            subst hApp
            exact .neu (.appTrueIntro hN)
        exact (EvalValSem.ofProp
          (sv := hp.transport (SortedCode.mkPi_app f a))
          hCEval p.trueRel).cast (SemTyEquiv.symm hp)
          (IsPropTy.valEq ⟨p, SemTyEquiv.refl _⟩ (SemTyEquiv.symm hp) _ _)
      | letIn hVal hTv hSv hRel hBody =>
        unfold eval at hEval; dsimp only at hEval
        obtain ⟨valV, hValEv, hBodyEv⟩ := except_bind_ok hEval
        have hValSem := eval_sound_sem hDefValid hValEv hEnv
          ⟨_, _, hVal, hTv, hSv⟩
        exact eval_sound_sem hDefValid hBodyEv
          (.consSem hValSem hRel hEnv)
          ⟨_, _, hBody, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩
      | @primBinInt _ op ty l r lv rv res Tl Tr sl sr hOp hL hBl hR hBr =>
        unfold eval at hEval; dsimp only at hEval
        obtain ⟨lV, hLEv, h1⟩ := except_bind_ok hEval
        obtain ⟨rV, hREv, h2⟩ := except_bind_ok h1
        cases h2
        have hLSem := eval_sound_sem hDefValid hLEv hEnv
          ⟨_, _, hL, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩
        have hRSem := eval_sound_sem hDefValid hREv hEnv
          ⟨_, _, hR, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩
        have hLU := evalValSem_unrefineForConv_base hLSem hBl
          (IsBaseTarget.baseView (not_isPropTy_int ty))
        have hRU := evalValSem_unrefineForConv_base hRSem hBr
          (IsBaseTarget.baseView (not_isPropTy_int ty))
        rcases evalValSem_intLit_of_unrefineForConv hLU with
          ⟨lw, hLUn, _, _, hLTy', hLBits⟩ |
          ⟨ln, Tl', sl', hLN, hLNp, hLB⟩ <;>
        rcases evalValSem_intLit_of_unrefineForConv hRU with
          ⟨rw_, hRUn, _, _, hRTy', hRBits⟩ |
          ⟨rn, Tr', sr', hRN, hRNp, hRB⟩
        · have hLwEq : lw = ⟨ty, lv⟩ := by
            cases lw; subst hLTy'; subst hLBits; rfl
          have hRwEq : rw_ = ⟨ty, rv⟩ := by
            cases rw_; subst hRTy'; subst hRBits; rfl
          subst hLwEq; subst hRwEq
          rw [unrefineForConv_idemp] at hLUn hRUn
          unfold evalPrimBin; dsimp only
          rw [hLUn, hRUn]
          have hTyCond : (ty == ty && ty == ty) = true := by simp
          simp only [hTyCond, ↓reduceIte]
          cases op with
          | wrappingAdd =>
            rw [IntVal.wrappingAdd?_eq_some (rfl : ty = ty)]
            have hInj := CVal.intLit.inj
              ((evalPureCVal_wrappingAdd_eq
                (IntVal.wrappingAdd?_eq_some (rfl : ty = ty))).symm.trans hOp)
            cases hInj
            exact EvalValSem.ofRaw (.intLit _)
          | wrappingSub =>
            rw [IntVal.wrappingSub?_eq_some (rfl : ty = ty)]
            have hInj := CVal.intLit.inj
              ((evalPureCVal_wrappingSub_eq
                (IntVal.wrappingSub?_eq_some (rfl : ty = ty))).symm.trans hOp)
            cases hInj
            exact EvalValSem.ofRaw (.intLit _)
          | wrappingMul =>
            rw [IntVal.wrappingMul?_eq_some (rfl : ty = ty)]
            have hInj := CVal.intLit.inj
              ((evalPureCVal_wrappingMul_eq
                (IntVal.wrappingMul?_eq_some (rfl : ty = ty))).symm.trans hOp)
            cases hInj
            exact EvalValSem.ofRaw (.intLit _)
          | eq =>
            simp [evalPureCVal,
              IntVal.eq?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩)
                rfl] at hOp
          | ne =>
            simp [evalPureCVal,
              IntVal.ne?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩)
                rfl] at hOp
          | lt =>
            simp [evalPureCVal,
              IntVal.lt?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩)
                rfl] at hOp
          | le =>
            simp [evalPureCVal,
              IntVal.le?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩)
                rfl] at hOp
        · rw [unrefineForConv_idemp] at hLUn hRN
          obtain ⟨_, _, hRawL, hTL, hVL⟩ := hLU
          obtain ⟨_, _, hRawR, hTR, hVR⟩ := hRU
          have hEqP : evalPrimBin op ty lV rV =
              .neu (.primBin op ty (unrefineForConv lV)
                (unrefineForConv rV)) := by
            unfold evalPrimBin; dsimp only; rw [hLUn, hRN]
          rw [hEqP]
          exact EvalValSem.ofRaw (.neu (.primBinInt hOp hRawL
            (BaseValEquiv.ofEquiv hTL hVL) hRawR
            (BaseValEquiv.ofEquiv hTR hVR)))
        · rw [unrefineForConv_idemp] at hLN hRUn
          obtain ⟨_, _, hRawL, hTL, hVL⟩ := hLU
          obtain ⟨_, _, hRawR, hTR, hVR⟩ := hRU
          have hEqP : evalPrimBin op ty lV rV =
              .neu (.primBin op ty (unrefineForConv lV)
                (unrefineForConv rV)) := by
            unfold evalPrimBin; dsimp only; rw [hLN, hRUn]
          rw [hEqP]
          exact EvalValSem.ofRaw (.neu (.primBinInt hOp hRawL
            (BaseValEquiv.ofEquiv hTL hVL) hRawR
            (BaseValEquiv.ofEquiv hTR hVR)))
        · rw [unrefineForConv_idemp] at hLN hRN
          obtain ⟨_, _, hRawL, hTL, hVL⟩ := hLU
          obtain ⟨_, _, hRawR, hTR, hVR⟩ := hRU
          have hEqP : evalPrimBin op ty lV rV =
              .neu (.primBin op ty (unrefineForConv lV)
                (unrefineForConv rV)) := by
            unfold evalPrimBin; dsimp only; rw [hLN, hRN]
          rw [hEqP]
          exact EvalValSem.ofRaw (.neu (.primBinInt hOp hRawL
            (BaseValEquiv.ofEquiv hTL hVL) hRawR
            (BaseValEquiv.ofEquiv hTR hVR)))
      | @primBinCmp _ op ty l r lv rv b Tl Tr sl sr hOp hL hBl hR hBr =>
        unfold eval at hEval; dsimp only at hEval
        obtain ⟨lV, hLEv, h1⟩ := except_bind_ok hEval
        obtain ⟨rV, hREv, h2⟩ := except_bind_ok h1
        cases h2
        have hLSem := eval_sound_sem hDefValid hLEv hEnv
          ⟨_, _, hL, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩
        have hRSem := eval_sound_sem hDefValid hREv hEnv
          ⟨_, _, hR, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩
        have hLU := evalValSem_unrefineForConv_base hLSem hBl
          (IsBaseTarget.baseView (not_isPropTy_int ty))
        have hRU := evalValSem_unrefineForConv_base hRSem hBr
          (IsBaseTarget.baseView (not_isPropTy_int ty))
        rcases evalValSem_intLit_of_unrefineForConv hLU with
          ⟨lw, hLUn, _, _, hLTy', hLBits⟩ |
          ⟨ln, Tl', sl', hLN, hLNp, hLB⟩ <;>
        rcases evalValSem_intLit_of_unrefineForConv hRU with
          ⟨rw_, hRUn, _, _, hRTy', hRBits⟩ |
          ⟨rn, Tr', sr', hRN, hRNp, hRB⟩
        · have hLwEq : lw = ⟨ty, lv⟩ := by
            cases lw; subst hLTy'; subst hLBits; rfl
          have hRwEq : rw_ = ⟨ty, rv⟩ := by
            cases rw_; subst hRTy'; subst hRBits; rfl
          subst hLwEq; subst hRwEq
          rw [unrefineForConv_idemp] at hLUn hRUn
          unfold evalPrimBin; dsimp only
          rw [hLUn, hRUn]
          have hTyCond : (ty == ty && ty == ty) = true := by simp
          simp only [hTyCond, ↓reduceIte]
          cases op with
          | wrappingAdd =>
            rw [evalPureCVal_wrappingAdd_eq
              (IntVal.wrappingAdd?_eq_some (rfl : ty = ty))] at hOp
            cases hOp
          | wrappingSub =>
            rw [evalPureCVal_wrappingSub_eq
              (IntVal.wrappingSub?_eq_some (rfl : ty = ty))] at hOp
            cases hOp
          | wrappingMul =>
            rw [evalPureCVal_wrappingMul_eq
              (IntVal.wrappingMul?_eq_some (rfl : ty = ty))] at hOp
            cases hOp
          | eq =>
            have hCmp :=
              IntVal.eq?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl
            rw [hCmp]
            have hbEq :=
              CVal.bool.inj ((evalPureCVal_eq_eq hCmp).symm.trans hOp)
            subst hbEq; exact EvalValSem.ofRaw (.boolLit _)
          | ne =>
            have hCmp :=
              IntVal.ne?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl
            rw [hCmp]
            have hbEq :=
              CVal.bool.inj ((evalPureCVal_ne_eq hCmp).symm.trans hOp)
            subst hbEq; exact EvalValSem.ofRaw (.boolLit _)
          | lt =>
            have hCmp :=
              IntVal.lt?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl
            rw [hCmp]
            have hbEq :=
              CVal.bool.inj ((evalPureCVal_lt_eq hCmp).symm.trans hOp)
            subst hbEq; exact EvalValSem.ofRaw (.boolLit _)
          | le =>
            have hCmp :=
              IntVal.le?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl
            rw [hCmp]
            have hbEq :=
              CVal.bool.inj ((evalPureCVal_le_eq hCmp).symm.trans hOp)
            subst hbEq; exact EvalValSem.ofRaw (.boolLit _)
        · rw [unrefineForConv_idemp] at hLUn hRN
          obtain ⟨_, _, hRawL, hTL, hVL⟩ := hLU
          obtain ⟨_, _, hRawR, hTR, hVR⟩ := hRU
          have hEqP : evalPrimBin op ty lV rV =
              .neu (.primBin op ty (unrefineForConv lV)
                (unrefineForConv rV)) := by
            unfold evalPrimBin; dsimp only; rw [hLUn, hRN]
          rw [hEqP]
          exact EvalValSem.ofRaw (.neu (.primBinCmp hOp hRawL
            (BaseValEquiv.ofEquiv hTL hVL) hRawR
            (BaseValEquiv.ofEquiv hTR hVR)))
        · rw [unrefineForConv_idemp] at hLN hRUn
          obtain ⟨_, _, hRawL, hTL, hVL⟩ := hLU
          obtain ⟨_, _, hRawR, hTR, hVR⟩ := hRU
          have hEqP : evalPrimBin op ty lV rV =
              .neu (.primBin op ty (unrefineForConv lV)
                (unrefineForConv rV)) := by
            unfold evalPrimBin; dsimp only; rw [hLN, hRUn]
          rw [hEqP]
          exact EvalValSem.ofRaw (.neu (.primBinCmp hOp hRawL
            (BaseValEquiv.ofEquiv hTL hVL) hRawR
            (BaseValEquiv.ofEquiv hTR hVR)))
        · rw [unrefineForConv_idemp] at hLN hRN
          obtain ⟨_, _, hRawL, hTL, hVL⟩ := hLU
          obtain ⟨_, _, hRawR, hTR, hVR⟩ := hRU
          have hEqP : evalPrimBin op ty lV rV =
              .neu (.primBin op ty (unrefineForConv lV)
                (unrefineForConv rV)) := by
            unfold evalPrimBin; dsimp only; rw [hLN, hRN]
          rw [hEqP]
          exact EvalValSem.ofRaw (.neu (.primBinCmp hOp hRawL
            (BaseValEquiv.ofEquiv hTL hVL) hRawR
            (BaseValEquiv.ofEquiv hTR hVR)))
      | @divUnchecked _ op ty l r nz noOv lv rv Tl Tr Tnz Tnov
          sl sr snz snov nzSv novSv cNz cNov
          hL hBl hR hBr hNz hTnz hVnz hNov hTnov hVnov hZ hOv =>
        unfold eval at hEval; dsimp only at hEval
        obtain ⟨lV, hLEv, h1⟩ := except_bind_ok hEval
        obtain ⟨rV, hREv, h2⟩ := except_bind_ok h1
        obtain ⟨nzV, hNzEv, h3⟩ := except_bind_ok h2
        obtain ⟨novV, hNovEv, h4⟩ := except_bind_ok h3
        have hLSem := eval_sound_sem hDefValid hLEv hEnv
          ⟨_, _, hL, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩
        have hRSem := eval_sound_sem hDefValid hREv hEnv
          ⟨_, _, hR, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩
        obtain ⟨Tnz', snz', hRawNz, hTnz', hVnz'⟩ :=
          eval_sound_sem hDefValid hNzEv hEnv ⟨_, _, hNz, hTnz, hVnz⟩
        obtain ⟨Tnov', snov', hRawNov, hTnov', hVnov'⟩ :=
          eval_sound_sem hDefValid hNovEv hEnv ⟨_, _, hNov, hTnov, hVnov⟩
        have hLU := evalValSem_unrefineForConv_base hLSem hBl
          (IsBaseTarget.baseView (not_isPropTy_int ty))
        have hRU := evalValSem_unrefineForConv_base hRSem hBr
          (IsBaseTarget.baseView (not_isPropTy_int ty))
        rcases evalValSem_intLit_of_unrefineForConv hLU with
          ⟨lw, hLUn, _, _, hLTy', hLBits⟩ |
          ⟨ln, Tl', sl', hLN, hLNp, hLB⟩ <;>
        rcases evalValSem_intLit_of_unrefineForConv hRU with
          ⟨rw_, hRUn, _, _, hRTy', hRBits⟩ |
          ⟨rn, Tr', sr', hRN, hRNp, hRB⟩
        · have hLwEq : lw = ⟨ty, lv⟩ := by
            cases lw; subst hLTy'; subst hLBits; rfl
          have hRwEq : rw_ = ⟨ty, rv⟩ := by
            cases rw_; subst hRTy'; subst hRBits; rfl
          subst hLwEq; subst hRwEq
          rw [unrefineForConv_idemp] at hLUn hRUn
          rw [hLUn, hRUn] at h4
          have hCond : (ty == ty && ty == ty &&
              !(IntVal.mk ty rv).isZero &&
              !IntVal.isDivOverflow ⟨ty, lv⟩ ⟨ty, rv⟩) = true := by
            simp [hZ, hOv]
          simp only [hCond, ↓reduceIte] at h4
          cases op with
          | div =>
            have hDiv := evalCoreDivOp_eq_some .div lv rv
            simp only [evalCoreDivOp] at hDiv
            simp only [hDiv, Except.ok.injEq] at h4
            subst h4
            exact EvalValSem.ofRaw (.intLit _)
          | rem =>
            have hDiv := evalCoreDivOp_eq_some .rem lv rv
            simp only [evalCoreDivOp] at hDiv
            simp only [hDiv, Except.ok.injEq] at h4
            subst h4
            exact EvalValSem.ofRaw (.intLit _)
        · rw [unrefineForConv_idemp] at hLUn hRN
          obtain ⟨_, _, hRawL, hTL, hVL⟩ := hLU
          obtain ⟨_, _, hRawR, hTR, hVR⟩ := hRU
          have hEqD : v = .neu (.divUnchecked op ty (unrefineForConv lV)
              (unrefineForConv rV) nzV novV) := by
            have h4' := h4; rw [hLUn, hRN] at h4'
            simp only [Except.ok.injEq] at h4'
            rw [← h4', hLUn, hRN]
          rw [hEqD]
          exact EvalValSem.ofRaw (.neu (.divUnchecked hRawL
            (BaseValEquiv.ofEquiv hTL hVL) hRawR
            (BaseValEquiv.ofEquiv hTR hVR) hRawNz hTnz' hVnz'
            hRawNov hTnov' hVnov' hZ hOv))
        · rw [unrefineForConv_idemp] at hLN hRUn
          obtain ⟨_, _, hRawL, hTL, hVL⟩ := hLU
          obtain ⟨_, _, hRawR, hTR, hVR⟩ := hRU
          have hEqD : v = .neu (.divUnchecked op ty (unrefineForConv lV)
              (unrefineForConv rV) nzV novV) := by
            have h4' := h4; rw [hLN, hRUn] at h4'
            simp only [Except.ok.injEq] at h4'
            rw [← h4', hLN, hRUn]
          rw [hEqD]
          exact EvalValSem.ofRaw (.neu (.divUnchecked hRawL
            (BaseValEquiv.ofEquiv hTL hVL) hRawR
            (BaseValEquiv.ofEquiv hTR hVR) hRawNz hTnz' hVnz'
            hRawNov hTnov' hVnov' hZ hOv))
        · rw [unrefineForConv_idemp] at hLN hRN
          obtain ⟨_, _, hRawL, hTL, hVL⟩ := hLU
          obtain ⟨_, _, hRawR, hTR, hVR⟩ := hRU
          have hEqD : v = .neu (.divUnchecked op ty (unrefineForConv lV)
              (unrefineForConv rV) nzV novV) := by
            have h4' := h4; rw [hLN, hRN] at h4'
            simp only [Except.ok.injEq] at h4'
            rw [← h4', hLN, hRN]
          rw [hEqD]
          exact EvalValSem.ofRaw (.neu (.divUnchecked hRawL
            (BaseValEquiv.ofEquiv hTL hVL) hRawR
            (BaseValEquiv.ofEquiv hTR hVR) hRawNz hTnz' hVnz'
            hRawNov hTnov' hVnov' hZ hOv))
      | tupleTy hTail =>
        simp only [eval, Except.ok.injEq] at hEval; subst hEval
        exact EvalValSem.ofRaw (.tupleTy hEnv hTail)
      | @tupleLit _ e1 e2 eRest _ _ vT x cs yBase hTyEq hValEq hElems hPred =>
        unfold eval at hEval
        obtain ⟨vs, hEsEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        have hElems' := evalList_sound_sem hDefValid hEsEv hEnv hElems
        have hLenEq : vs.length = eRest.length + 2 := by
          rw [hElems'.val_len_eq, hElems.toListRel.2]
        rcases vs with _ | ⟨v1, _ | ⟨v2, vRest⟩⟩
        · simp at hLenEq
        · simp at hLenEq
        · have hRLen : vRest.length = eRest.length := by
            simp only [List.length_cons] at hLenEq; omega
          generalize hN : eRest.length = n at vT hTyEq hValEq hElems'
          have hNEq : n = vRest.length := by
            simp only [List.length_cons] at hLenEq; omega
          subst hNEq
          exact EvalValSem.ofRaw (.tupleLit hTyEq hValEq hElems' hPred)
      | @tupleProj _ ix arity n pTerm Tp p0 T vT pVal cs _
          hLen hAr hIx hP hBp hGet =>
        unfold eval at hEval
        obtain ⟨tv, hTEv, hProj⟩ := except_bind_ok hEval
        have hPSem := eval_sound_sem hDefValid hTEv hEnv
          ⟨_, _, hP, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩
        rw [hAr] at hProj
        obtain ⟨hIx', cs', c', hCvEq, _, hGet', hRes⟩ :=
          tupleProjVal_sound_sem hPSem hBp hProj
        have hCsEq : cs' = cs := CVal.tupleLit.inj hCvEq.symm
        subst hCsEq
        have hCEq : c' = c := Option.some.inj (hGet'.symm.trans hGet)
        subst hCEq
        exact hRes
      | @refineTy _ tyTerm predTerm A P Tt svt cTy Tp svcP cP
          hTy hTt hVt hPred hTp hVp =>
        unfold eval at hEval
        obtain ⟨tv, hTEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        obtain ⟨Tt', svt', hRawTy, hTt', hVt'⟩ :=
          eval_sound_sem hDefValid hTEv hEnv ⟨_, _, hTy, hTt, hVt⟩
        have hPred' : ∀ (a : SemVal (SemTy.ofSorted (.s0 A))) (cA : CVal)
              (hRel : (SemTy.ofSorted (.s0 A)).toSemType.valRel cA a),
            SEval prog Δ
              (⟨SemTy.ofSorted (.s0 A), a, cA, hRel⟩ :: sEnv)
              predTerm (SemTy.sortTy .prop) (SortedCode.prop (P a)).pack
              (cP a cA hRel) :=
          fun a cA hRel =>
            ⟨_, _, hPred a cA hRel, hTp a cA hRel, hVp a cA hRel⟩
        exact EvalValSem.ofRaw (.refineTy hRawTy hTt' hVt' hEnv hPred')
      | baseOf hTy hTt hVt hBase =>
        unfold eval at hEval
        obtain ⟨tv, hTEv, hBaseVal⟩ := except_bind_ok hEval
        have hTySem := eval_sound_sem hDefValid hTEv hEnv
          ⟨_, _, hTy, hTt, hVt⟩
        obtain ⟨bc, hBc, hRes⟩ :=
          baseOfVal_sound_sem hTySem (SemTyEquiv.refl _)
          (SemValEquiv.refl _ _) hBaseVal
        have hEq : bc = _ := Option.some.inj (hBc.symm.trans hBase)
        subst hEq
        exact hRes
      | refineMk hVp hTv hVv hPred =>
        unfold eval at hEval
        obtain ⟨vv, hVEv, h1⟩ := except_bind_ok hEval
        obtain ⟨pv, _, hOk⟩ := except_bind_ok h1
        cases hOk
        obtain ⟨Tv', v0', hRawV, hTv', hVv'⟩ :=
          eval_sound_sem hDefValid hVEv hEnv ⟨_, _, hVp, hTv, hVv⟩
        exact EvalValSem.ofRaw (.refineMk hRawV hTv' hVv' hPred)
      | @unrefine _ tTerm A Tt t0 sv _ hTp hTt hVt =>
        unfold eval at hEval
        obtain ⟨tv, hTEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        have hTSem := eval_sound_sem hDefValid hTEv hEnv
          ⟨_, _, hTp, hTt, hVt⟩
        by_cases hPropB : IsPropTy (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)
        · have ⟨p, hp⟩ := hPropB
          have hRelU := (SortedCode.unrefine_valRel c sv).mpr hTSem.toEvalVal.2
          have hPRel : p.valRel c :=
            (SemValEquiv.valRelIff hp
              (hp.transport_spec (SortedCode.unrefine sv)) c).mp
              hRelU
          have hEvU : ∀ {lvl' : Nat} {ρ' : Nat → SemEntry prog},
              AssignExt lvl ρ lvl' ρ' →
              EvalVal prog (fun i => (ρ' i).cval) (unrefineVal tv) c :=
            fun hExt => evalVal_unrefineVal (hTSem.monoAssign hExt).toEvalVal.1
          exact (EvalValSem.ofProp
            (sv := hp.transport (SortedCode.unrefine sv))
            hEvU hPRel).cast (SemTyEquiv.symm hp)
            (IsPropTy.valEq ⟨p, SemTyEquiv.refl _⟩ (SemTyEquiv.symm hp) _ _)
        · exact evalValSem_unrefineVal_base hTSem (BaseValEquiv.ofUnrefine sv)
            (IsBaseTarget.baseView hPropB)
      | proofOf hTp hTt hVt =>
        unfold eval at hEval
        obtain ⟨tv, hTEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        have hTSem := eval_sound_sem hDefValid hTEv hEnv
          ⟨_, _, hTp, hTt, hVt⟩
        exact proofOfVal_sound_sem hTSem (SemTyEquiv.refl _)
          (SemValEquiv.refl _ _)
      | liftTy hTy hTt hVt =>
        unfold eval at hEval
        obtain ⟨tv, hTEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        obtain ⟨Tt', st', hRawTy, hTt', hVt'⟩ :=
          eval_sound_sem hDefValid hTEv hEnv ⟨_, _, hTy, hTt, hVt⟩
        exact EvalValSem.ofRaw (.liftTy hRawTy hTt' hVt')
      | lift hVp hTv hVv =>
        unfold eval at hEval
        obtain ⟨vv, hVEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        obtain ⟨Tv', v0', hRawV, hTv', hVv'⟩ :=
          eval_sound_sem hDefValid hVEv hEnv ⟨_, _, hVp, hTv, hVv⟩
        exact EvalValSem.ofRaw (.lift hRawV hTv' hVv')
      | @lower _ sA sO delta vTerm Tv v0 A hLift x cA hVp hBv =>
        unfold eval at hEval
        obtain ⟨vv, hVEv, hLow⟩ := except_bind_ok hEval
        have hVSem := eval_sound_sem hDefValid hVEv hEnv
          ⟨_, _, hVp, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩
        have hVU := evalValSem_unrefineForConv_base hVSem hBv
          (IsBaseTarget.mkLift delta A hLift)
        have hLow' : lowerVal (unrefineForConv vv) = .ok v := by
          simpa [lowerVal, unrefineForConv_idemp] using hLow
        exact lowerVal_sound_sem hLow' hVU
      | unitRec hM hTm hVm hS hBs hB hTb hVb =>
        unfold eval at hEval; dsimp only at hEval
        obtain ⟨sv, hSEv, h1⟩ := except_bind_ok hEval
        obtain ⟨bv, hBEv, hMatch⟩ := except_bind_ok h1
        have hSSem := eval_sound_sem hDefValid hSEv hEnv
          ⟨_, _, hS, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩
        have hSU := evalValSem_unrefineForConv_base hSSem hBs
          (IsBaseTarget.baseView not_isPropTy_unit)
        rcases evalValSem_unitLit_of_unrefineForConv hSU with
          ⟨hU, _⟩ | ⟨n, T0', s0', hNeu, hN, hB'⟩
        · rw [unrefineForConv_idemp] at hU
          rw [hU] at hMatch
          simp only [Except.ok.injEq] at hMatch
          subst hMatch
          exact eval_sound_sem hDefValid hBEv hEnv ⟨_, _, hB, hTb, hVb⟩
        · rw [unrefineForConv_idemp] at hNeu
          rw [hNeu] at hMatch
          simp only [Except.ok.injEq] at hMatch
          subst hMatch
          obtain ⟨Tb', b0', hRawB, hTb', hVb'⟩ :=
            eval_sound_sem hDefValid hBEv hEnv ⟨_, _, hB, hTb, hVb⟩
          have hM' : ∀ u cU (hRel : SemTy.unit.toSemType.valRel cU u),
              SEval prog Δ (⟨SemTy.unit, u, cU, hRel⟩ :: sEnv) _
                (SemTy.sortTy _) _ _ :=
            fun u cU hRel =>
              ⟨_, _, hM u cU hRel, hTm u cU hRel, hVm u cU hRel⟩
          exact EvalValSem.ofRaw
            (.neu (.unitRec hEnv hM' hN hB' hRawB hTb' hVb'))
      | @boolRecTrue _ motive scrut tBr eBr sM M Ts Tt s0 t0 sv cT Tm svm cM
          hM hTm hVm hS hBs hT hTt hVt =>
        unfold eval at hEval; dsimp only at hEval
        obtain ⟨svV, hSEv, hMatch⟩ := except_bind_ok hEval
        have hSSem := eval_sound_sem hDefValid hSEv hEnv
          ⟨_, _, hS, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩
        have hSU := evalValSem_unrefineForConv_base hSSem hBs
          (IsBaseTarget.baseView not_isPropTy_bool)
        rcases evalValSem_boolLit_of_unrefineForConv hSU with
          ⟨hB, _⟩ | ⟨n, T0', s0', hNeu, hN, hB'⟩
        · rw [unrefineForConv_idemp] at hB
          rw [hB] at hMatch
          let hIsTrue := EvalValSem.ofProp (prog := prog) (Δ := Δ)
            (lvl := lvl)
            (ρ := ρ) (sv := SemVal.mkIsTrue rfl) (fun _ => .trueIntro)
            (by simp [SemProp.isTrue])
          exact eval_sound_sem hDefValid hMatch
            (.consSem hIsTrue hIsTrue.toEvalVal.2 hEnv)
            ⟨_, _, hT, hTt, hVt⟩
        · rw [unrefineForConv_idemp] at hNeu
          rw [hNeu] at hMatch
          dsimp only at hMatch
          by_cases hNot : motive = .boolTy ∧ tBr = .boolLit false ∧
              eBr = .boolLit true
          · rcases hNot with ⟨rfl, rfl, rfl⟩
            simp only [Except.ok.injEq] at hMatch
            subst hMatch
            cases hT
            have hNotVal := evalNeuSem_boolNotVal hN hB'
            exact hNotVal.cast hTt hVt
          · have hRecEq : v = .neu (.boolRec ⟨env, motive⟩ n ⟨env, tBr⟩
                ⟨env, eBr⟩) := by
              split at hMatch
              · exact False.elim (hNot ⟨rfl, rfl, rfl⟩)
              · simp only [Except.ok.injEq] at hMatch
                exact hMatch.symm
            subst hRecEq
            have hM' : ∀ b cB (hRel : SemTy.bool.toSemType.valRel cB b),
                SEval prog Δ (⟨SemTy.bool, b, cB, hRel⟩ :: sEnv) motive
                  (SemTy.sortTy sM) (M b).pack (cM b cB hRel) :=
              fun b cB hRel =>
                ⟨_, _, hM b cB hRel, hTm b cB hRel, hVm b cB hRel⟩
            exact EvalValSem.ofRaw (.neu (.boolRecTrue hEnv hM' hN hB' hEnv
              ⟨_, _, hT, hTt, hVt⟩))
      | @boolRecFalse _ motive scrut tBr eBr sM M Ts Te s0 e0 sv cE Tm svm cM
          hM hTm hVm hS hBs hE hTe hVe =>
        unfold eval at hEval; dsimp only at hEval
        obtain ⟨svV, hSEv, hMatch⟩ := except_bind_ok hEval
        have hSSem := eval_sound_sem hDefValid hSEv hEnv
          ⟨_, _, hS, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩
        have hSU := evalValSem_unrefineForConv_base hSSem hBs
          (IsBaseTarget.baseView not_isPropTy_bool)
        rcases evalValSem_boolLit_of_unrefineForConv hSU with
          ⟨hB, _⟩ | ⟨n, T0', s0', hNeu, hN, hB'⟩
        · rw [unrefineForConv_idemp] at hB
          rw [hB] at hMatch
          let hIsTrue := EvalValSem.ofProp (prog := prog) (Δ := Δ)
            (lvl := lvl)
            (ρ := ρ) (sv := SemVal.mkIsTrue rfl) (fun _ => .trueIntro)
            (by simp [SemProp.isTrue])
          exact eval_sound_sem hDefValid hMatch
            (.consSem hIsTrue hIsTrue.toEvalVal.2 hEnv)
            ⟨_, _, hE, hTe, hVe⟩
        · rw [unrefineForConv_idemp] at hNeu
          rw [hNeu] at hMatch
          dsimp only at hMatch
          by_cases hNot : motive = .boolTy ∧ tBr = .boolLit false ∧
              eBr = .boolLit true
          · rcases hNot with ⟨rfl, rfl, rfl⟩
            simp only [Except.ok.injEq] at hMatch
            subst hMatch
            cases hE
            have hNotVal := evalNeuSem_boolNotVal hN hB'
            exact hNotVal.cast hTe hVe
          · have hRecEq : v = .neu (.boolRec ⟨env, motive⟩ n ⟨env, tBr⟩
                ⟨env, eBr⟩) := by
              split at hMatch
              · exact False.elim (hNot ⟨rfl, rfl, rfl⟩)
              · simp only [Except.ok.injEq] at hMatch
                exact hMatch.symm
            subst hRecEq
            have hM' : ∀ b cB (hRel : SemTy.bool.toSemType.valRel cB b),
                SEval prog Δ (⟨SemTy.bool, b, cB, hRel⟩ :: sEnv) motive
                  (SemTy.sortTy sM) (M b).pack (cM b cB hRel) :=
              fun b cB hRel =>
                ⟨_, _, hM b cB hRel, hTm b cB hRel, hVm b cB hRel⟩
            exact EvalValSem.ofRaw (.neu (.boolRecFalse hEnv hM' hN hB' hEnv
              ⟨_, _, hE, hTe, hVe⟩))
      | ann hIn =>
        unfold eval at hEval; dsimp only at hEval
        exact eval_sound_sem hDefValid hEval hEnv
          ⟨_, _, hIn, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩
      | @recCall _ defId args decProof r sArgs ret Tm svm mBits cRes
          hMatch hRec hId hLen hArgs hM hTm hVm hLt hCEv hWit hRel =>
        unfold eval at hEval; dsimp only at hEval
        obtain ⟨argVals, hArgsEv, hApp⟩ := except_bind_ok hEval
        have hArgSem := evalArgList_sound_sem hDefValid hArgsEv hEnv hArgs
        subst hId
        have hLenVals : argVals.length = r.d.params.length := by
          have h1 := hArgSem.toEvalValList_aux.2
          have h2 := hArgs.length_eq
          omega
        have hFold : v = .neu (argVals.foldl Neutral.app (.defRef r.defId)) :=
          applyArgVals_neu_foldl (n := .defRef r.defId) rfl hApp
        subst hFold
        exact EvalValSem.ofRaw (.neu (.recApp hMatch rfl hRec hLenVals hArgSem
          hM hTm hVm hLt hCEv hWit hRel))
      | @recCallDef _ defId args decProof d e sArgs TOut svOut cRes
          hDef hPure hDelta hLen hBodyE hArgs hAppList hBody _ =>
        unfold eval at hEval; dsimp only at hEval
        obtain ⟨argVals, hArgsEv, hApp⟩ := except_bind_ok hEval
        have hArgSem := evalArgList_sound_sem hDefValid hArgsEv hEnv hArgs
        exact applyArgVals_applySemList_sound_sem rfl
          (.defRef hDef hPure hDelta hBodyE) hArgSem hAppList hApp
  termination_by (fuel, 0)

  public theorem predOfTupleFields_sound_sem {fuel : Nat} {prog : CProgram}
      {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
      {lvl : Nat} {ρ : Nat → SemEntry prog}
      {env : List Val} {sEnv : List (SemEntry prog)}
      {n : Nat} {TFull : TupleSem} {vTFull : TupleTail0 prog (n + 2) TFull}
      {pVal : SemVal (SemTy.ofSorted (SortedCode.mkTuple n vTFull))}
      {tv res : Val} {Tp : SemTy prog} {p0 : SemVal Tp} {cv : CVal}
      {fs : List Term} {ix : Nat} {T : TupleSem}
      {vT : TupleTail0 prog fs.length T} {P : T.Carrier → SemProp}
      {x : T.Carrier} {cOut : CVal}
      (hPred : predOfTupleFields fuel prog env fs ix (n + 2) tv = .ok res)
      (hEnv : EvalValListSem prog Δ lvl ρ env sEnv)
      (hTv : EvalValSem prog Δ lvl ρ tv Tp p0 cv)
      (hBp : BaseValEquiv prog Tp
        (SemTy.ofSorted (SortedCode.mkTuple n vTFull)) p0 pVal)
      (hSlice : TupleTailSlice vTFull pVal.down.down.down ix vT x)
      (hTail : SEvalTupleTail prog Δ sEnv fs vT P)
      (hCPred : PredOfTupleCVal prog (semEnvCvals sEnv) fs ix (n + 2) cv cOut) :
      EvalValSem prog Δ lvl ρ res (SemTy.sortTy .prop)
        (SortedCode.prop (P x)).pack cOut := by
    cases hTail with
    | @last _ f Tf svf cF A1 hF hTf hVf =>
      unfold predOfTupleFields at hPred
      obtain ⟨fTy, hFEv, h1⟩ := except_bind_ok hPred
      obtain ⟨proj, hProj, h2⟩ := except_bind_ok h1
      obtain ⟨pHead, hHead, h3⟩ := except_bind_ok h2
      obtain ⟨pTail, hTail', hOk⟩ := except_bind_ok h3
      simp only [predOfTupleFields, Except.ok.injEq] at hTail'
      subst hTail'
      cases hOk
      cases hCPred with
      | cons hFC _ hGet hPH hPT =>
        cases hPT
        obtain ⟨hIx, cs, cP, hCvEq, _, hGet', hEProj⟩ :=
          tupleProjVal_sound_sem hTv hBp hProj
        have hCsEq : cs = _ := CVal.tupleLit.inj hCvEq.symm
        subst hCsEq
        have hFTyEq := CEval_det hF.toCEval hFC
        subst hFTyEq
        have hCEq : cP = _ := Option.some.inj (hGet'.symm.trans hGet)
        subst hCEq
        obtain ⟨hTyProj, hValProj⟩ := TupleTailSlice.step_last hSlice hIx
        have hProjCast := evalValSem_cast_heq hTyProj hValProj hEProj
        have hEfTy := eval_sound_sem hDefValid hFEv hEnv
          ⟨_, _, hF, hTf, hVf⟩
        have hEHead := predOfVal_sound_sem hDefValid hHead hEfTy
          (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hProjCast
          (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hPH
        have hRes := mkPropAndVal_sound_sem hEHead
          (SemTyEquiv.refl _) (SemValEquiv.refl _ _)
          (EvalValSem.ofRaw .propTrue) (SemTyEquiv.refl _)
          (SemValEquiv.refl _ _)
        have hEqPack : (SortedCode.prop (prog := prog)
            (mkPropAndSem (A1.predFn x) SemProp.propTrue)).pack =
            (SortedCode.prop (A1.predFn x)).pack :=
          seval_prop_pack_of_eqProp (eqProp_mkPropAndSem_true_right _)
        simpa [SortedCode.predOf, hEqPack] using hRes
    | @cons _ f f2 rest Tf svf cF A1 R1 vR1 PR1 hF hTf hVf hRest =>
      rcases x with ⟨hd, tl⟩
      unfold predOfTupleFields at hPred
      obtain ⟨fTy, hFEv, h1⟩ := except_bind_ok hPred
      obtain ⟨proj, hProj, h2⟩ := except_bind_ok h1
      obtain ⟨pHead, hHead, h3⟩ := except_bind_ok h2
      obtain ⟨pTail, hTail', hOk⟩ := except_bind_ok h3
      cases hOk
      cases hCPred with
      | cons hFC _ hGet hPH hPT =>
        obtain ⟨hIx, cs, cP, hCvEq, _, hGet', hEProj⟩ :=
          tupleProjVal_sound_sem hTv hBp hProj
        have hCsEq : cs = _ := CVal.tupleLit.inj hCvEq.symm
        subst hCsEq
        have hFTyEq := CEval_det hF.toCEval hFC
        subst hFTyEq
        have hCEq : cP = _ := Option.some.inj (hGet'.symm.trans hGet)
        subst hCEq
        obtain ⟨hTyProj, hValProj, hSliceNext⟩ :=
          TupleTailSlice.step_cons hSlice hIx
        have hProjCast := evalValSem_cast_heq hTyProj hValProj hEProj
        have hRelHd : A1.baseOf.1.valRel cP hd := hProjCast.toEvalVal.2
        have hEnv' : EvalValListSem prog Δ lvl ρ (proj :: env)
            (⟨SemTy.ofSorted (.s0 A1.baseOf), ⟨⟨⟨hd⟩⟩⟩, cP,
              hRelHd⟩ ::
              sEnv) :=
          EvalValListSem.consSem hProjCast hRelHd hEnv
        have hEfTy := eval_sound_sem hDefValid hFEv hEnv
          ⟨_, _, hF, hTf, hVf⟩
        have hEHead := predOfVal_sound_sem hDefValid hHead hEfTy
          (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hProjCast
          (SemTyEquiv.refl _) (SemValEquiv.refl _ _) hPH
        have hETail := predOfTupleFields_sound_sem hDefValid hTail' hEnv' hTv
          hBp hSliceNext (hRest hd cP hRelHd) hPT
        have hRes := mkPropAndVal_sound_sem hEHead
          (SemTyEquiv.refl _) (SemValEquiv.refl _ _)
          hETail (SemTyEquiv.refl _) (SemValEquiv.refl _ _)
        simpa [SortedCode.predOf] using hRes
  termination_by (fuel, fs.length + 2)

  public theorem predOfVal_sound_sem {fuel : Nat} {prog : CProgram}
      {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
      {lvl : Nat} {ρ : Nat → SemEntry prog}
      {A : Space0Ty prog}
      {y : SemVal (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)}
      {tv vv res : Val} {Tt Tv : SemTy prog} {svt : SemVal Tt} {svv : SemVal Tv}
      {cTy cV cOut : CVal}
      (hPred : predOfVal fuel prog tv vv = .ok res)
      (hTy : EvalValSem prog Δ lvl ρ tv Tt svt cTy)
      (hTt : SemTyEquiv Tt (SemTy.sortTy .s0))
      (hVt : SemValEquiv Tt (SemTy.sortTy .s0) svt (SortedCode.s0 A).pack)
      (hVal : EvalValSem prog Δ lvl ρ vv Tv svv cV)
      (hTv : SemTyEquiv Tv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf))
      (hVv : SemValEquiv Tv (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) svv y)
      (hCPred : PredOfCVal prog cTy cV cOut) :
      EvalValSem prog Δ lvl ρ res (SemTy.sortTy .prop)
        (SortedCode.prop ((SortedCode.s0 A).predOf y)).pack cOut := by
    cases fuel with
    | zero => simp [predOfVal] at hPred
    | succ fuel' =>
      have hKind : IsPropTy (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) ∨
          IsBaseTarget (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) := by
        by_cases hP : IsPropTy (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf)
        · exact Or.inl hP
        · exact Or.inr (IsBaseTarget.baseView hP)
      have hValU := evalValSem_unrefineForConv_target hKind (hVal.cast hTv hVv)
      obtain ⟨T0, sv0, hRawTy, hT0, hV0⟩ := hTy.cast hTt hVt
      have hNotPropS0 := (IsBaseTarget.sortTy (prog := prog) (s := .s0)
        (by decide)).1
      cases hRawTy with
      | ofProp _ _ =>
        exact False.elim (hNotPropS0
          ((IsPropTy.of_equiv hT0) ⟨_, SemTyEquiv.refl _⟩))
      | space0 | space1 | prop | propTrue | isTrue _ _ _
      | propAndTrueLeft _ _ _ _ _ _ _ _ | propAndVar1True _ _ _ _ _ _ _ _
      | propAndVar1 _ _ _ _ _ _ _ | propAnd _ _ _ _ _ _ _ =>
        exact False.elim (by cases SemTyEquiv.sortTy_eq hT0)
      | unitLit | boolLit _ | intLit _ | lam _ _ | lift _ _ _ | trueIntro
      | tupleLit _ _ _ _ | refineMk _ _ _ _ =>
        simp [predOfVal] at hPred
      | unrefineNeu _ _ _ =>
        exact False.elim (not_semTyEquiv_s0_sortTy _ .s0 hT0)
      | intTy ty =>
        simp only [predOfVal, Except.ok.injEq] at hPred; subst hPred
        cases hCPred
        exact predOfVal_base_propTrue (A0 := ⟨_, .base (.int ty)⟩)
          (fun _ => rfl) hV0
      | unitTy =>
        simp only [predOfVal, Except.ok.injEq] at hPred; subst hPred
        cases hCPred
        exact predOfVal_base_propTrue (A0 := ⟨_, .base .unit⟩)
          (fun _ => rfl) hV0
      | boolTy =>
        simp only [predOfVal, Except.ok.injEq] at hPred; subst hPred
        cases hCPred
        exact predOfVal_base_propTrue (A0 := ⟨_, .base .bool⟩)
          (fun _ => rfl) hV0
      | neverTy =>
        simp only [predOfVal, Except.ok.injEq] at hPred; subst hPred
        cases hCPred
        exact predOfVal_base_propTrue (A0 := ⟨_, .base .never⟩)
          (fun _ => rfl) hV0
      | @pi sA sB _ _ _ _ _ _ _ _ A0 B0 _ _ _ _ _ =>
        simp only [predOfVal, Except.ok.injEq] at hPred; subst hPred
        cases hCPred
        have hSortEq := SemTyEquiv.sortTy_eq hT0
        cases sA <;> cases sB <;> simp [TySort.piSort] at hSortEq
        · cases A0 with | prop p0 =>
          dsimp only [TySort.piSort, SortedCode.mkPi] at hV0
          exact predOfVal_base_propTrue (fun _ => rfl) hV0
        · cases A0 with | s0 tA0 =>
          dsimp only [TySort.piSort, SortedCode.mkPi] at hV0
          exact predOfVal_base_propTrue (fun _ => rfl) hV0
      | @liftTy sA sO delta _ _ _ _ A0 hLift _ _ _ =>
        simp only [predOfVal, Except.ok.injEq] at hPred; subst hPred
        cases hCPred
        have hSortEq := SemTyEquiv.sortTy_eq hT0
        rcases delta with _ | _ | _ | _ <;> cases sA <;> cases sO <;>
          simp [TySort.liftSort] at hLift <;> cases hSortEq
        cases A0 with | s0 tA0 =>
        exact predOfVal_base_propTrue (A0 := ⟨_, .base (.lift0 tA0.2)⟩)
          (fun _ => rfl) hV0
      | @tupleTyBase f1 f2 rest _ sEnv _ vT0 P0 hEnv hTail =>
        simp only [predOfVal, Except.ok.injEq] at hPred; subst hPred
        cases hCPred
        exact predOfVal_base_propTrue
          (A0 := ⟨_, .base (.tuple rest.length vT0)⟩) (fun _ => rfl) hV0
      | @tupleTy f1 f2 rest _ sEnv _ vT0 P0 hEnv hTail =>
        unfold predOfVal at hPred; dsimp only at hPred
        cases hCPred with
        | tupleFull hTuple =>
          let A0 : Space0Ty prog :=
            ⟨_, .refine (.tuple rest.length vT0) P0⟩
          have hNon := nonPropEq0_of_pack_valEq hV0
          have hBaseEq := s0_base_equiv_of_nonPropEq0 (t1 := A0) (t2 := A) hNon
          have hBaseSym := SemTyEquiv.symm hBaseEq
          let y0 : SemVal
              (SemTy.ofSorted (SortedCode.mkTuple rest.length vT0)) :=
            hBaseSym.transport y
          have hY0 : SemValEquiv
              (SemTy.ofSorted (SortedCode.mkTuple rest.length vT0))
              (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) y0 y :=
            SemValEquiv.symm hBaseSym (hBaseSym.transport_spec y)
          have hVal0 : EvalValSem prog Δ lvl ρ (unrefineForConv vv)
              (SemTy.ofSorted (SortedCode.mkTuple rest.length vT0)) y0 cV :=
            hValU.cast hBaseSym (hBaseSym.transport_spec y)
          have hRes := predOfTupleFields_sound_sem hDefValid hPred hEnv hVal0
            (Or.inl ⟨SemTyEquiv.refl _, SemValEquiv.refl _ _⟩)
            (.zero vT0 y0.down.down.down) hTail hTuple
          have hEqProp := SortedCode.predOf_eqProp hNon hY0
          have hPackEq := seval_prop_pack_of_eqProp (prog := prog) hEqProp
          have hPackEq' : (SortedCode.prop (P0 y0.down.down.down)).pack =
              (SortedCode.prop ((SortedCode.s0 A).predOf y)).pack := hPackEq
          rw [← hPackEq']
          exact hRes
      | @refineTy tyVal pEnv pBody sEnv A1 P1 Tt1 svt1 cTy1 cP1
          hTy1 hTt1 hVt1 hPEnv hPredBody =>
        unfold predOfVal at hPred
        obtain ⟨pLeft, hLeft, hMatch⟩ := except_bind_ok hPred
        rw [Closure.env_mk, Closure.body_mk] at hMatch
        have hBaseEq := refineTy_pred_base_spec A1 P1 A hV0
        have hBaseSym := SemTyEquiv.symm hBaseEq
        let y1 := hBaseSym.transport y
        have hVal1 := hValU.cast hBaseSym (hBaseSym.transport_spec y)
        let lp := (SortedCode.s0 A1).predOf y1
        let rBody : Term := .letIn .zero .propTrue (.refineMk (.var 1) (.var 0))
          (shiftTerm 2 1 pBody)
        let rightCl : Closure := {
          env := unrefineForConv vv :: pEnv
          body := rBody
        }
        let q : (SemType.ofProp lp).Carrier → SemProp := fun pf =>
          P1 (SortedCode.mkRefineMk (SortedCode.s0 A1) y1 pf.down.1)
        have hAndEqProp :
            EqProp (SemProp.and lp q) ((SortedCode.s0 A).predOf y) :=
          refineTy_pred_eqProp A1 P1 A hV0 y hBaseEq
        have hAndPack := seval_prop_pack_of_eqProp (prog := prog) hAndEqProp
        let eBase : SemEntry prog :=
          ⟨SemTy.ofSorted (SortedCode.s0 A1).mkBaseOf, y1, cV,
            hVal1.toEvalVal.2⟩
        have hPEnv' : EvalValListSem prog Δ lvl ρ
            (unrefineForConv vv :: pEnv) (eBase :: sEnv) :=
          EvalValListSem.consSem hVal1 hVal1.toEvalVal.2 hPEnv
        have hRightAll : ∀ (a : (SemType.ofProp lp).Carrier) (cA : CVal)
              (hRelA : (SemTy.prop lp).toSemType.valRel cA
                (SemVal.ofPropCarrier a)),
            ∃ cRes, SEval prog Δ
              (⟨SemTy.prop lp, SemVal.ofPropCarrier a, cA, hRelA⟩ ::
                eBase :: sEnv)
              rBody (SemTy.sortTy .prop)
              (SortedCode.prop (q a)).pack cRes := by
          intro a cA hRelA
          let aRef := SortedCode.mkRefineMk (SortedCode.s0 A1) y1 a.down.1
          have hRelRef : (SemTy.ofSorted (.s0 A1)).toSemType.valRel cV aRef :=
            (SortedCode.unrefine_valRel cV aRef).mp (by
              rw [SortedCode.unrefine_mkRefineMk]; exact hVal1.toEvalVal.2)
          let eProp : SemEntry prog :=
            ⟨SemTy.prop lp, SemVal.ofPropCarrier a, cA, hRelA⟩
          let eRef : SemEntry prog :=
            ⟨SemTy.ofSorted (.s0 A1), aRef, cV, hRelRef⟩
          obtain ⟨cRes, hShift⟩ := (hPredBody aRef cV hRelRef).shift
            (sEnv1 := [eRef]) (sEnvMid := [eProp, eBase])
          have hRefMk : SEvalRaw prog Δ (eProp :: eBase :: sEnv)
              (.refineMk (.var 1) (.var 0)) (SemTy.ofSorted (.s0 A1)) aRef cV :=
            .refineMk (.var (ix := 1) (e := eBase) rfl) (SemTyEquiv.refl _)
              (SemValEquiv.refl _ _) a.down.1
          obtain ⟨T0s, sv0s, hRaws, hTs, hVs⟩ := hShift
          exact ⟨cRes, _, _, .letIn (m := .zero) (ty := .propTrue) hRefMk
            (SemTyEquiv.refl _) (SemValEquiv.refl _ _)
            hRelRef hRaws, hTs, hVs⟩
        cases hCPred with
        | refineTrue hPropOut hPL hCR =>
          rw [CClosure.env_mk, CClosure.body_mk] at hCR
          have hEPL := predOfVal_sound_sem hDefValid hLeft
            (EvalValSem.ofRaw hTy1) hTt1 hVt1 hVal1 (SemTyEquiv.refl _)
            (SemValEquiv.refl _ _) hPL
          have hLp : lp.holds := hEPL.toEvalVal.2.2 rfl
          let a0 : (SemType.ofProp lp).Carrier :=
            PLift.up ⟨hLp, .trueIntro, lp.trueRel⟩
          have hA0Rel : (SemTy.prop lp).toSemType.valRel .trueIntro
              (SemVal.ofPropCarrier a0) :=
            (EvalValSem.ofProp (prog := prog) (Δ := Δ) (lvl := lvl) (ρ := ρ)
              (sv := SemVal.ofPropCarrier a0) (fun _ => .trueIntro)
              lp.trueRel).toEvalVal.2
          obtain ⟨cRes, hSEvRes⟩ := hRightAll a0 .trueIntro hA0Rel
          have hCEq : cRes = cOut := CEval_det
            (by simpa [semEnvCvals] using hSEvRes.toCEval) hCR
          subst hCEq
          dsimp only at hMatch
          split at hMatch
          · have hLpValRel : ∀ c, lp.valRel c := by
              obtain ⟨T0, sv0, hRaw0, hT0', hV0'⟩ := hEPL
              cases hRaw0 with
              | propTrue =>
                have hEqPack := SemValEquiv.eq_of_same hV0'
                have hLpEq : SemProp.propTrue = lp :=
                  congrArg (fun x => x.down.down.down) hEqPack
                intro c; rw [← hLpEq]; trivial
              | ofProp _ _ =>
                exact False.elim
                  (not_isPropTy_sortTy .prop ⟨_, SemTyEquiv.symm hT0'⟩)
            have hArgTrue : EvalValSem prog Δ lvl ρ .trueIntro
                (SemTy.ofSorted (SortedCode.prop lp))
                (SemVal.ofPropCarrier a0) .trueIntro :=
              EvalValSem.ofProp (sv := SemVal.ofPropCarrier a0)
                (fun _ => .trueIntro) (hLpValRel .trueIntro)
            have hAppRes := applyClosure_sound_sem hDefValid hA0Rel hMatch
              hPEnv' hArgTrue hSEvRes
            have hEqQ : EqProp (q a0) (SemProp.and lp q) := by
              refine ⟨⟨fun hq => ⟨a0, hq⟩,
                fun ⟨x, hq⟩ => by cases x; exact hq⟩,
                fun c => ⟨fun hC => ?_, fun hAnd => ?_⟩⟩
              · by_cases hH : (q a0).holds
                · exact Or.inr ⟨hLpValRel c, fun x => by cases x; exact hC⟩
                · exact Or.inl (fun ⟨x, hx⟩ => hH (by cases x; exact hx))
              · rcases hAnd with hNo | ⟨_, hAll⟩
                · exact (q a0).falseRel (fun h => hNo ⟨a0, h⟩) c
                · exact hAll a0
            have hQPack :=
              seval_prop_pack_of_eqProp (prog := prog) (hEqQ.trans hAndEqProp)
            rw [← hQPack]; exact hAppRes
          · cases hMatch
            obtain ⟨TpL, slL, hRawL, hTpL, hVpL⟩ := hEPL
            have hRes := EvalValSem.ofRaw (.propAndTrueLeft hRawL hTpL hVpL
              hPEnv' hRightAll hLp (by simpa [SemVal.ofPropCarrier,
                SemVal.mkProp] using hSEvRes) hPropOut)
            rw [← hAndPack]; exact hRes
        | refineAnd hPL hNe =>
          have hEPL := predOfVal_sound_sem hDefValid hLeft
            (EvalValSem.ofRaw hTy1) hTt1 hVt1 hVal1 (SemTyEquiv.refl _)
            (SemValEquiv.refl _ _) hPL
          dsimp only at hMatch
          split at hMatch
          · cases hEPL.toEvalVal.1
            exact False.elim (hNe rfl)
          · cases hMatch
            obtain ⟨TpL, slL, hRawL, hTpL, hVpL⟩ := hEPL
            have hRes := EvalValSem.ofRaw (.propAnd hRawL hTpL hVpL hNe
              (Or.inl (by simp [rBody])) hPEnv' hRightAll)
            rw [← hAndPack]
            simpa [semEnvCvals, CClosure.env_mk, CClosure.body_mk] using hRes
      | neu hN =>
        rename_i n0
        cases n0 with
        | baseOf n0' =>
          simp only [predOfVal, Except.ok.injEq] at hPred; subst hPred
          cases hN with
          | baseOf hN0 hT0' hV0' hB0 =>
            have hEq := predOfCVal_baseOf hB0 hCPred
            subst hEq
            have hNon := nonPropEq0_of_pack_valEq hV0
            have hBaseEq := s0_base_equiv_of_nonPropEq0 hNon
            have hBaseSym := SemTyEquiv.symm hBaseEq
            let y0 := hBaseSym.transport y
            have hY0 : SemValEquiv (SemTy.ofSorted (SortedCode.s0 _).mkBaseOf)
                (SemTy.ofSorted (SortedCode.s0 A).mkBaseOf) y0 y :=
              SemValEquiv.symm hBaseSym (hBaseSym.transport_spec y)
            have hEqProp := SortedCode.predOf_eqProp hNon hY0
            have hBaseProp : ∀ (A0 : Space0Ty prog) z,
                (SortedCode.s0 A0.baseOf).predOf z = SemProp.propTrue := by
              intro A0 z; rfl
            rw [hBaseProp] at hEqProp
            have hPackEq := seval_prop_pack_of_eqProp (prog := prog) hEqProp
            rw [← hPackEq]; exact EvalValSem.ofRaw .propTrue
          | recApp =>
            exfalso
            exact foldl_app_head_ne (by assumption)
              (fun _ _ h => by cases h) (fun h => by cases h)
        | var _ | defRef _ | app _ _ | primBin _ _ _ _ | unitRec _ _ _
        | boolRec _ _ _ _ | neverRec _ _ | trapAbort _ _ | tupleProj _ _ _
        | predOf _ _ | unrefine _ | proofOf _ | lower _ | falseElim _
        | divUnchecked _ _ _ _ _ _ =>
          simp only [predOfVal, Except.ok.injEq] at hPred; subst hPred
          obtain ⟨Tv0, svv0, hRawV, hTv0, hVv0⟩ := hValU
          exact EvalValSem.ofRaw
            (.neu (.predOf hN hT0 hV0 hRawV hTv0 hVv0 hCPred))
  termination_by (fuel, 1)

  public theorem applyClosure_sound_sem {fuel : Nat} {prog : CProgram}
      {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
      {lvl : Nat} {ρ : Nat → SemEntry prog}
      {sA : TySort} {A : SortedCode prog sA}
      {a : SemVal (SemTy.ofSorted A)} {cA : CVal}
      (hRel : (SemTy.ofSorted A).toSemType.valRel cA a)
      {clEnv : List Val} {clBody : Term} {sEnv : List (SemEntry prog)}
      {argV out : Val} {T : SemTy prog} {sv : SemVal T} {cOut : CVal}
      (hApp : applyClosure fuel prog ⟨clEnv, clBody⟩ argV = .ok out)
      (hEnv : EvalValListSem prog Δ lvl ρ clEnv sEnv)
      (hArg : EvalValSem prog Δ lvl ρ argV (SemTy.ofSorted A) a cA)
      (hBody : SEval prog Δ
        (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv) clBody T sv cOut) :
      EvalValSem prog Δ lvl ρ out T sv cOut := by
    cases fuel with
    | zero => simp [applyClosure] at hApp
    | succ fuel' =>
      simp only [applyClosure] at hApp
      exact eval_sound_sem hDefValid hApp (.consSem hArg hRel hEnv) hBody
  termination_by (fuel, 0)

  public theorem applyVal_sound_sem {fuel : Nat} {prog : CProgram}
      {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
      {lvl : Nat} {ρ : Nat → SemEntry prog}
      {sA sB : TySort} {A : SortedCode prog sA}
      {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
      {f : SemVal (SemTy.ofSorted (SortedCode.mkPi A B))}
      {a : SemVal (SemTy.ofSorted A)} {fnV argV out : Val}
      {cl : CClosure} {cA cRes : CVal}
      (hApp : applyVal fuel prog fnV argV = .ok out)
      (hFn : EvalValSem prog Δ lvl ρ fnV
        (SemTy.ofSorted (SortedCode.mkPi A B)) f (.lam cl))
      (hArg : EvalValSem prog Δ lvl ρ argV (SemTy.ofSorted A) a cA)
      (hBody : CEval prog (cA :: cl.env) cl.body cRes) :
      EvalValSem prog Δ lvl ρ out (SemTy.ofSorted (B a))
        (SortedCode.mkPi_app f a) cRes := by
    by_cases hPropOut : ∀ x, IsPropTy (SemTy.ofSorted (B x))
    · have hPropB : IsPropTy (SemTy.ofSorted (B a)) := hPropOut a
      have ⟨p, hp⟩ := hPropB
      rcases (SortedCode.mkPi_valRel (.lam cl) f).mp hFn.toEvalVal.2 with
        ⟨_, hAbs⟩ | ⟨cl', hClEq, hClSpec⟩
      · cases hAbs
      · have hClInj : cl = cl' := CVal.lam.inj hClEq
        subst hClInj
        obtain ⟨cRes', hBody', hRelRes'⟩ := hClSpec a cA hArg.toEvalVal.2
        have hCEq : cRes = cRes' := CEval_det hBody hBody'
        subst hCEq
        have hPRel : p.valRel cRes :=
          (SemValEquiv.valRelIff hp (hp.transport_spec _) cRes).mp hRelRes'
        have hCEvalFn : ∀ {lvl' : Nat} {ρ' : Nat → SemEntry prog},
            AssignExt lvl ρ lvl' ρ' →
            EvalVal prog (fun i => (ρ' i).cval) out cRes := by
          intro lvl' ρ' hExt
          exact applyVal_sound_cval hApp
            (hFn.monoAssign hExt).toEvalVal.1
            (hArg.monoAssign hExt).toEvalVal.1 hBody
        exact (EvalValSem.ofProp
          (sv := hp.transport (SortedCode.mkPi_app f a))
          hCEvalFn hPRel).cast (SemTyEquiv.symm hp)
          (IsPropTy.valEq ⟨p, SemTyEquiv.refl _⟩ (SemTyEquiv.symm hp) _ _)
    · obtain ⟨xNot, hxNot⟩ := Classical.not_forall.mp hPropOut
      have hNotPi : ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkPi A B)) :=
        not_isPropTy_pi A B xNot hxNot
      rcases evalValSem_lam_of_unrefineForConv hNotPi hFn with
        ⟨sA0, sB0, A0, B0, f0, clEnv, clBody, sEnv, hLam, hEnv0,
          hPiEq, hF0Eq, hBody0, rfl⟩ |
        ⟨n, T0, sv0, hNeu, hN, hBf⟩
      · unfold applyVal at hApp
        rw [hLam] at hApp
        have hNotPi0 : ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkPi A0 B0)) :=
          fun hP => hNotPi (hP.of_equiv hPiEq)
        obtain ⟨hDomEq, hCodEq⟩ := SortedCode.mkPi_equiv_inv hNotPi0 hPiEq
        have hDomSym := SemTyEquiv.symm hDomEq
        let a0 := hDomSym.transport a
        have hA0 : SemValEquiv (SemTy.ofSorted A) (SemTy.ofSorted A0) a a0 :=
          hDomSym.transport_spec a
        have hArg0 := hArg.cast hDomSym hA0
        obtain ⟨cRes0, hSEv0⟩ := hBody0 a0 cA hArg0.toEvalVal.2
        have hCEq : cRes = cRes0 := CEval_det hBody
          (by simpa [semEnvCvals, CClosure.env_mk, CClosure.body_mk] using
            hSEv0.toCEval)
        subst hCEq
        have hOut0 := applyClosure_sound_sem hDefValid hArg0.toEvalVal.2
          hApp hEnv0 hArg0 hSEv0
        have hCod0 : SemTyEquiv (SemTy.ofSorted (B0 a0))
            (SemTy.ofSorted (B a)) :=
          hCodEq a0 a (SemValEquiv.symm hDomSym hA0)
        have hAppEq : SemValEquiv (SemTy.ofSorted (B0 a0))
            (SemTy.ofSorted (B a)) (SortedCode.mkPi_app f0 a0)
            (SortedCode.mkPi_app f a) :=
          SortedCode.mkPi_valEq_app hNotPi0 hPiEq hF0Eq
            (SemValEquiv.symm hDomSym hA0)
        exact hOut0.cast hCod0 hAppEq
      · unfold applyVal at hApp
        rw [hNeu] at hApp
        simp only [Except.ok.injEq] at hApp
        subst hApp
        obtain ⟨Ta0, a00, hRawArg, hTa0, hVa0⟩ := hArg
        exact EvalValSem.ofRaw (.neu (.app hN hBf hRawArg hTa0 hVa0 hBody))
  termination_by (fuel, 1)
  decreasing_by
    all_goals
      simp_wf
      try omega
end

public theorem evalValSem_evalPrimBin_eq {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {ty : IntType}
    {lVal rVal : Val} {lv rv : BitVec ty.width.bits}
    (hl : EvalValSem prog Δ lvl ρ lVal (SemTy.int ty) (SemVal.mkInt lv)
      (.intLit ⟨ty, lv⟩))
    (hr : EvalValSem prog Δ lvl ρ rVal (SemTy.int ty) (SemVal.mkInt rv)
      (.intLit ⟨ty, rv⟩)) :
    EvalValSem prog Δ lvl ρ (evalPrimBin .eq ty lVal rVal) SemTy.bool
      (SemVal.mkBool (lv == rv)) (.bool (lv == rv)) := by
  have hLU := evalValSem_unrefineForConv_base hl
    (BaseValEquiv.ofEquiv (SemTyEquiv.refl _) (SemValEquiv.refl _ _))
    (IsBaseTarget.baseView (not_isPropTy_int ty))
  have hRU := evalValSem_unrefineForConv_base hr
    (BaseValEquiv.ofEquiv (SemTyEquiv.refl _) (SemValEquiv.refl _ _))
    (IsBaseTarget.baseView (not_isPropTy_int ty))
  have hOp : evalPureCVal .eq ⟨ty, lv⟩ ⟨ty, rv⟩ = .bool (lv == rv) := by
    simp [evalPureCVal, IntVal.eq?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl,
      IntVal.castBits]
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
    simp only [hTyCond, ↓reduceIte,
      IntVal.eq?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl, IntVal.castBits]
    exact EvalValSem.ofRaw (.boolLit (lv == rv))
  · rw [unrefineForConv_idemp] at hLUn hRN
    obtain ⟨_, _, hRawL, hTL, hVL⟩ := hLU
    obtain ⟨_, _, hRawR, hTR, hVR⟩ := hRU
    have hEqP : evalPrimBin .eq ty lVal rVal =
        .neu (.primBin .eq ty (unrefineForConv lVal)
          (unrefineForConv rVal)) := by
      unfold evalPrimBin; dsimp only; rw [hLUn, hRN]
    rw [hEqP]
    exact EvalValSem.ofRaw (.neu (.primBinCmp hOp hRawL
      (BaseValEquiv.ofEquiv hTL hVL) hRawR (BaseValEquiv.ofEquiv hTR hVR)))
  · rw [unrefineForConv_idemp] at hLN hRUn
    obtain ⟨_, _, hRawL, hTL, hVL⟩ := hLU
    obtain ⟨_, _, hRawR, hTR, hVR⟩ := hRU
    have hEqP : evalPrimBin .eq ty lVal rVal =
        .neu (.primBin .eq ty (unrefineForConv lVal)
          (unrefineForConv rVal)) := by
      unfold evalPrimBin; dsimp only; rw [hLN, hRUn]
    rw [hEqP]
    exact EvalValSem.ofRaw (.neu (.primBinCmp hOp hRawL
      (BaseValEquiv.ofEquiv hTL hVL) hRawR (BaseValEquiv.ofEquiv hTR hVR)))
  · rw [unrefineForConv_idemp] at hLN hRN
    obtain ⟨_, _, hRawL, hTL, hVL⟩ := hLU
    obtain ⟨_, _, hRawR, hTR, hVR⟩ := hRU
    have hEqP : evalPrimBin .eq ty lVal rVal =
        .neu (.primBin .eq ty (unrefineForConv lVal)
          (unrefineForConv rVal)) := by
      unfold evalPrimBin; dsimp only; rw [hLN, hRN]
    rw [hEqP]
    exact EvalValSem.ofRaw (.neu (.primBinCmp hOp hRawL
      (BaseValEquiv.ofEquiv hTL hVL) hRawR (BaseValEquiv.ofEquiv hTR hVR)))

end

end Proof.Core


