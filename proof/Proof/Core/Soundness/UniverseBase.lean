module

public import Proof.Core.Soundness.CEval

namespace Proof.Core

open Fun.Common
open Fun.Core

/-! ## Stratified Semantic Types and Values (`SemTy` / `SemVal`) -/



noncomputable section

/-- Universe-polymorphic semantic bijection between two `SemType`s preserving
    `CVal` realizability. Used uniformly across all universe levels. -/
public structure IsSemBij.{u, v} (A1 : SemType.{u}) (A2 : SemType.{v})
    (R : A1.Carrier → A2.Carrier → Prop) : Prop where
  leftUnique  : ∀ a1 a1' a2, R a1 a2 → R a1' a2 → a1 = a1'
  rightUnique : ∀ a1 a2 a2', R a1 a2 → R a1 a2' → a2 = a2'
  total       : ∀ a1, ∃ a2, R a1 a2
  surj        : ∀ a2, ∃ a1, R a1 a2
  valRelIff   : ∀ a1 a2, R a1 a2 → ∀ c, A1.valRel c a1 ↔ A2.valRel c a2

public theorem IsSemBij.refl.{u} (A : SemType.{u}) : IsSemBij A A Eq where
  leftUnique _ _ _ h1 h2 := h1.trans h2.symm
  rightUnique _ _ _ h1 h2 := h1.symm.trans h2
  total a := ⟨a, rfl⟩
  surj a := ⟨a, rfl⟩
  valRelIff _ _ h _ := h ▸ Iff.rfl

public theorem IsSemBij.symm.{u, v} {A1 : SemType.{u}} {A2 : SemType.{v}}
    {R : A1.Carrier → A2.Carrier → Prop} (h : IsSemBij A1 A2 R) :
    IsSemBij A2 A1 (fun a2 a1 => R a1 a2) where
  leftUnique _ _ _ h1 h2 := h.rightUnique _ _ _ h1 h2
  rightUnique _ _ _ h1 h2 := h.leftUnique _ _ _ h1 h2
  total := h.surj
  surj := h.total
  valRelIff _ _ hR c := (h.valRelIff _ _ hR c).symm

public theorem IsSemBij.congr.{u, v} {A1 : SemType.{u}} {A2 : SemType.{v}}
    {R1 R2 : A1.Carrier → A2.Carrier → Prop} (h : IsSemBij A1 A2 R1)
    (hIff : ∀ a1 a2, R1 a1 a2 ↔ R2 a1 a2) : IsSemBij A1 A2 R2 where
  leftUnique a1 a1' a2 h1 h2 :=
    h.leftUnique a1 a1' a2 ((hIff _ _).mpr h1) ((hIff _ _).mpr h2)
  rightUnique a1 a2 a2' h1 h2 :=
    h.rightUnique a1 a2 a2' ((hIff _ _).mpr h1) ((hIff _ _).mpr h2)
  total a1 := let ⟨a2, ha⟩ := h.total a1; ⟨a2, (hIff _ _).mp ha⟩
  surj a2 := let ⟨a1, ha⟩ := h.surj a2; ⟨a1, (hIff _ _).mp ha⟩
  valRelIff a1 a2 ha := h.valRelIff a1 a2 ((hIff _ _).mpr ha)

public theorem IsSemBij.trans.{u, v, w} {A1 : SemType.{u}} {A2 : SemType.{v}}
    {A3 : SemType.{w}} {R1 : A1.Carrier → A2.Carrier → Prop}
    {R2 : A2.Carrier → A3.Carrier → Prop}
    (h1 : IsSemBij A1 A2 R1) (h2 : IsSemBij A2 A3 R2) :
    IsSemBij A1 A3 (fun a1 a3 => ∃ a2, R1 a1 a2 ∧ R2 a2 a3) where
  leftUnique := by
    rintro a1 a1' a3 ⟨a2, ha1, ha2⟩ ⟨a2', ha1', ha2'⟩
    have hEq := h2.leftUnique a2 a2' a3 ha2 ha2'
    subst hEq
    exact h1.leftUnique a1 a1' a2 ha1 ha1'
  rightUnique := by
    rintro a1 a3 a3' ⟨a2, ha1, ha2⟩ ⟨a2', ha1', ha2'⟩
    have hEq := h1.rightUnique a1 a2 a2' ha1 ha1'
    subst hEq
    exact h2.rightUnique a2 a3 a3' ha2 ha2'
  total a1 :=
    let ⟨a2, h12⟩ := h1.total a1
    let ⟨a3, h23⟩ := h2.total a2
    ⟨a3, a2, h12, h23⟩
  surj a3 :=
    let ⟨a2, h23⟩ := h2.surj a3
    let ⟨a1, h12⟩ := h1.surj a2
    ⟨a1, a2, h12, h23⟩
  valRelIff := by
    rintro a1 a3 ⟨a2, h12, h23⟩ c
    exact (h1.valRelIff a1 a2 h12 c).trans (h2.valRelIff a2 a3 h23 c)

public theorem IsSemBij.nonempty_iff.{u, v} {A1 : SemType.{u}}
    {A2 : SemType.{v}} {R : A1.Carrier → A2.Carrier → Prop}
    (h : IsSemBij A1 A2 R) : Nonempty A1.Carrier ↔ Nonempty A2.Carrier :=
  ⟨fun ⟨a1⟩ => let ⟨a2, _⟩ := h.total a1; ⟨a2⟩,
    fun ⟨a2⟩ => let ⟨a1, _⟩ := h.surj a2; ⟨a1⟩⟩

public theorem IsSemBij.ofProp {p1 p2 : SemProp}
    (hH : p1.holds ↔ p2.holds) (hR : ∀ c, p1.valRel c ↔ p2.valRel c) :
    IsSemBij (SemType.ofProp p1) (SemType.ofProp p2) (fun _ _ => True) where
  leftUnique a1 a1' _ _ _ := by cases a1; cases a1'; rfl
  rightUnique _ a2 a2' _ _ := by cases a2; cases a2'; rfl
  total a1 :=
    let ⟨c, hc⟩ := a1.down.2
    ⟨⟨⟨hH.mp a1.down.1, c, (hR c).mp hc⟩⟩, trivial⟩
  surj a2 :=
    let ⟨c, hc⟩ := a2.down.2
    ⟨⟨⟨hH.mpr a2.down.1, c, (hR c).mpr hc⟩⟩, trivial⟩
  valRelIff _ _ _ c := hR c

public theorem IsSemBij.ofPropBij.{u, v} {A1 : SemType.{u}} {A2 : SemType.{v}}
    {p1 p2 : SemProp}
    (h1 : IsSemBij A1 (SemType.ofProp p1) (fun _ _ => True))
    (h2 : IsSemBij A2 (SemType.ofProp p2) (fun _ _ => True))
    (hH : p1.holds ↔ p2.holds) (hR : ∀ c, p1.valRel c ↔ p2.valRel c) :
    IsSemBij A1 A2 (fun _ _ => True) :=
  (h1.trans ((IsSemBij.ofProp hH hR).trans h2.symm)).congr (fun x1 x2 =>
    ⟨fun _ => trivial, fun _ =>
      let ⟨y1, _⟩ := h1.total x1
      let ⟨y2, _⟩ := h2.total x2
      ⟨y1, trivial, y2, trivial, trivial⟩⟩)

public theorem IsSemBij.pi_ofProp.{u, v} {prog : CProgram}
    {A : SemType.{u}} {B : A.Carrier → SemType.{v}} {pB : A.Carrier → SemProp}
    (hB : ∀ a, IsSemBij (B a) (SemType.ofProp (pB a)) (fun _ _ => True)) :
    IsSemBij (SemType.pi prog A B) (SemType.ofProp (SemProp.pi prog A pB))
      (fun _ _ => True) where
  leftUnique f1 f1' _ _ _ := by
    apply Subtype.ext; funext a
    obtain ⟨b2, _⟩ := (hB a).total (f1.val a)
    exact (hB a).leftUnique (f1.val a) (f1'.val a) b2 trivial trivial
  rightUnique _ a2 a2' _ _ := by cases a2; cases a2'; rfl
  total f1 := by
    obtain ⟨cl, hCl⟩ := f1.property
    refine ⟨⟨⟨fun a => (Classical.choose ((hB a).total (f1.val a))).down.1,
      .lam cl, cl, rfl, fun a cA hRelA => ?_⟩⟩, trivial⟩
    obtain ⟨cRes, hEv, hRes⟩ := hCl a cA hRelA
    obtain ⟨b2, _⟩ := (hB a).total (f1.val a)
    exact ⟨cRes, hEv, ((hB a).valRelIff (f1.val a) b2 trivial cRes).mp hRes⟩
  surj a2 := by
    obtain ⟨hH, c, cl, rfl, hApp⟩ := a2.down
    have hEx : ∀ a : A.Carrier, ∃ b : (B a).Carrier, True := fun a => by
      obtain ⟨cA, hRelA⟩ := A.realized a
      obtain ⟨cRes, _, hPB⟩ := hApp a cA hRelA
      exact (hB a).surj ⟨⟨hH a, cRes, hPB⟩⟩
    refine ⟨⟨fun a => Classical.choose (hEx a), cl, fun a cA hRelA => ?_⟩,
      trivial⟩
    obtain ⟨cRes, hEv, hPB⟩ := hApp a cA hRelA
    exact ⟨cRes, hEv,
      ((hB a).valRelIff (Classical.choose (hEx a)) ⟨⟨hH a, cRes,
        hPB⟩⟩ trivial cRes).mpr hPB⟩
  valRelIff f1 _ _ c := by
    constructor
    · rintro ⟨cl, rfl, hApp⟩
      refine ⟨cl, rfl, fun a cA hRelA => ?_⟩
      obtain ⟨cRes, hEv, hRes⟩ := hApp a cA hRelA
      obtain ⟨b2, _⟩ := (hB a).total (f1.val a)
      exact ⟨cRes, hEv, ((hB a).valRelIff (f1.val a) b2 trivial cRes).mp hRes⟩
    · rintro ⟨cl, rfl, hApp⟩
      refine ⟨cl, rfl, fun a cA hRelA => ?_⟩
      obtain ⟨cRes, hEv, hPB⟩ := hApp a cA hRelA
      obtain ⟨b2, _⟩ := (hB a).total (f1.val a)
      exact ⟨cRes, hEv, ((hB a).valRelIff (f1.val a) b2 trivial cRes).mpr hPB⟩

public theorem IsSemBij.pi.{u, v, u', v'} {prog : CProgram}
    {A1 : SemType.{u}} {B1 : A1.Carrier → SemType.{v}}
    {A2 : SemType.{u'}} {B2 : A2.Carrier → SemType.{v'}}
    {RA : A1.Carrier → A2.Carrier → Prop}
    {RB : (a1 : A1.Carrier) → (a2 : A2.Carrier) →
      (B1 a1).Carrier → (B2 a2).Carrier → Prop}
    (hA : IsSemBij A1 A2 RA)
    (hB : ∀ a1 a2, RA a1 a2 → IsSemBij (B1 a1) (B2 a2) (RB a1 a2)) :
    IsSemBij (SemType.pi prog A1 B1) (SemType.pi prog A2 B2)
      (fun f1 f2 => ∀ a1 a2, RA a1 a2 → RB a1 a2 (f1.val a1) (f2.val a2)) where
  leftUnique f1 f1' f2 h1 h2 := by
    apply Subtype.ext; funext a1
    obtain ⟨a2, hRA⟩ := hA.total a1
    exact (hB a1 a2 hRA).leftUnique _ _ _ (h1 a1 a2 hRA) (h2 a1 a2 hRA)
  rightUnique f1 f2 f2' h1 h2 := by
    apply Subtype.ext; funext a2
    obtain ⟨a1, hRA⟩ := hA.surj a2
    exact (hB a1 a2 hRA).rightUnique _ _ _ (h1 a1 a2 hRA) (h2 a1 a2 hRA)
  total f1 := by
    obtain ⟨cl, hCl⟩ := f1.property
    let pickA1 (a2 : A2.Carrier) : A1.Carrier := Classical.choose (hA.surj a2)
    have hPickA1 (a2 : A2.Carrier) : RA (pickA1 a2) a2 :=
      Classical.choose_spec (hA.surj a2)
    let f2fn (a2 : A2.Carrier) : (B2 a2).Carrier :=
      Classical.choose ((hB (pickA1 a2) a2 (hPickA1 a2)).total (f1.val (pickA1
        a2)))
    have hf2 (a2 : A2.Carrier) :
        RB (pickA1 a2) a2 (f1.val (pickA1 a2)) (f2fn a2) :=
      Classical.choose_spec
        ((hB (pickA1 a2) a2 (hPickA1 a2)).total (f1.val (pickA1 a2)))
    refine ⟨⟨f2fn, cl, fun a2 cA hRel2 => ?_⟩, fun a1 a2 hRA => ?_⟩
    · have hRel1 := (hA.valRelIff (pickA1 a2) a2 (hPickA1 a2) cA).mpr hRel2
      obtain ⟨cRes, hEv, hRes1⟩ := hCl (pickA1 a2) cA hRel1
      have hRes2 :=
        ((hB (pickA1 a2) a2 (hPickA1 a2)).valRelIff _ _ (hf2 a2) cRes).mp hRes1
      exact ⟨cRes, hEv, hRes2⟩
    · have hEq := hA.leftUnique a1 (pickA1 a2) a2 hRA (hPickA1 a2)
      subst hEq
      exact hf2 a2
  surj f2 := by
    obtain ⟨cl, hCl⟩ := f2.property
    let pickA2 (a1 : A1.Carrier) : A2.Carrier := Classical.choose (hA.total a1)
    have hPickA2 (a1 : A1.Carrier) : RA a1 (pickA2 a1) :=
      Classical.choose_spec (hA.total a1)
    let f1fn (a1 : A1.Carrier) : (B1 a1).Carrier :=
      Classical.choose ((hB a1 (pickA2 a1) (hPickA2 a1)).surj (f2.val (pickA2
        a1)))
    have hf1 (a1 : A1.Carrier) :
        RB a1 (pickA2 a1) (f1fn a1) (f2.val (pickA2 a1)) :=
      Classical.choose_spec
        ((hB a1 (pickA2 a1) (hPickA2 a1)).surj (f2.val (pickA2 a1)))
    refine ⟨⟨f1fn, cl, fun a1 cA hRel1 => ?_⟩, fun a1 a2 hRA => ?_⟩
    · have hRel2 := (hA.valRelIff a1 (pickA2 a1) (hPickA2 a1) cA).mp hRel1
      obtain ⟨cRes, hEv, hRes2⟩ := hCl (pickA2 a1) cA hRel2
      have hRes1 :=
        ((hB a1 (pickA2 a1) (hPickA2 a1)).valRelIff _ _ (hf1 a1) cRes).mpr hRes2
      exact ⟨cRes, hEv, hRes1⟩
    · have hEq := hA.rightUnique a1 a2 (pickA2 a1) hRA (hPickA2 a1)
      subst hEq
      exact hf1 a1
  valRelIff f1 f2 hF c := by
    constructor
    · rintro ⟨cl, rfl, hApp⟩
      refine ⟨cl, rfl, fun a2 cA hRel2 => ?_⟩
      obtain ⟨a1, hRA⟩ := hA.surj a2
      have hRel1 := (hA.valRelIff a1 a2 hRA cA).mpr hRel2
      obtain ⟨cRes, hEv, hRes1⟩ := hApp a1 cA hRel1
      exact ⟨cRes, hEv,
        ((hB a1 a2 hRA).valRelIff _ _ (hF a1 a2 hRA) cRes).mp hRes1⟩
    · rintro ⟨cl, rfl, hApp⟩
      refine ⟨cl, rfl, fun a1 cA hRel1 => ?_⟩
      obtain ⟨a2, hRA⟩ := hA.total a1
      have hRel2 := (hA.valRelIff a1 a2 hRA cA).mp hRel1
      obtain ⟨cRes, hEv, hRes2⟩ := hApp a2 cA hRel2
      exact ⟨cRes, hEv,
        ((hB a1 a2 hRA).valRelIff _ _ (hF a1 a2 hRA) cRes).mpr hRes2⟩

public theorem IsSemBij.sigma.{u, v, u', v'} {m1 m2 : Mult}
    {A1 : SemType.{u}} {B1 : A1.Carrier → SemType.{v}}
    {A2 : SemType.{u'}} {B2 : A2.Carrier → SemType.{v'}}
    {RA : A1.Carrier → A2.Carrier → Prop}
    {RB : (a1 : A1.Carrier) → (a2 : A2.Carrier) →
      (B1 a1).Carrier → (B2 a2).Carrier → Prop}
    (hA : IsSemBij A1 A2 RA)
    (hB : ∀ a1 a2, RA a1 a2 → IsSemBij (B1 a1) (B2 a2) (RB a1 a2)) :
    IsSemBij (SemType.sigma m1 m2 A1 B1) (SemType.sigma m1 m2 A2 B2)
      (fun p1 p2 => RA p1.1 p2.1 ∧ RB p1.1 p2.1 p1.2 p2.2) where
  leftUnique := by
    rintro ⟨a1, b1⟩ ⟨a1', b1'⟩ ⟨a2, b2⟩ ⟨h1, h2⟩ ⟨h1', h2'⟩
    have hEq := hA.leftUnique a1 a1' a2 h1 h1'
    subst hEq
    have hEqB := (hB a1 a2 h1).leftUnique b1 b1' b2 h2 h2'
    subst hEqB; rfl
  rightUnique := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a2', b2'⟩ ⟨h1, h2⟩ ⟨h1', h2'⟩
    have hEq := hA.rightUnique a1 a2 a2' h1 h1'
    subst hEq
    have hEqB := (hB a1 a2 h1).rightUnique b1 b2 b2' h2 h2'
    subst hEqB; rfl
  total := by
    rintro ⟨a1, b1⟩
    obtain ⟨a2, hRA⟩ := hA.total a1
    obtain ⟨b2, hRB⟩ := (hB a1 a2 hRA).total b1
    exact ⟨⟨a2, b2⟩, hRA, hRB⟩
  surj := by
    rintro ⟨a2, b2⟩
    obtain ⟨a1, hRA⟩ := hA.surj a2
    obtain ⟨b1, hRB⟩ := (hB a1 a2 hRA).surj b2
    exact ⟨⟨a1, b1⟩, hRA, hRB⟩
  valRelIff := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨hRA, hRB⟩ c
    constructor
    · rintro ⟨ca, cb, rfl, h1, h2⟩
      exact ⟨ca, cb, rfl, (hA.valRelIff a1 a2 hRA ca).mp h1,
        ((hB a1 a2 hRA).valRelIff b1 b2 hRB cb).mp h2⟩
    · rintro ⟨ca, cb, rfl, h1, h2⟩
      exact ⟨ca, cb, rfl, (hA.valRelIff a1 a2 hRA ca).mpr h1,
        ((hB a1 a2 hRA).valRelIff b1 b2 hRB cb).mpr h2⟩

public theorem IsSemBij.lift.{u, v, u', v'}
    {A1 : SemType.{u}} {A2 : SemType.{u'}}
    {RA : A1.Carrier → A2.Carrier → Prop} (hA : IsSemBij A1 A2 RA) :
    IsSemBij (SemType.lift.{u, v} A1) (SemType.lift.{u', v'} A2)
      (fun x1 x2 => RA x1.down x2.down) where
  leftUnique := by
    rintro ⟨a1⟩ ⟨a1'⟩ ⟨a2⟩ h1 h2
    exact congrArg ULift.up (hA.leftUnique a1 a1' a2 h1 h2)
  rightUnique := by
    rintro ⟨a1⟩ ⟨a2⟩ ⟨a2'⟩ h1 h2
    exact congrArg ULift.up (hA.rightUnique a1 a2 a2' h1 h2)
  total := by
    rintro ⟨a1⟩
    obtain ⟨a2, hRA⟩ := hA.total a1
    exact ⟨⟨a2⟩, hRA⟩
  surj := by
    rintro ⟨a2⟩
    obtain ⟨a1, hRA⟩ := hA.surj a2
    exact ⟨⟨a1⟩, hRA⟩
  valRelIff := by
    rintro ⟨a1⟩ ⟨a2⟩ hRA c
    constructor
    · rintro ⟨inner, rfl, h⟩
      exact ⟨inner, rfl, (hA.valRelIff a1 a2 hRA inner).mp h⟩
    · rintro ⟨inner, rfl, h⟩
      exact ⟨inner, rfl, (hA.valRelIff a1 a2 hRA inner).mpr h⟩

/-- Universe sort tag within the `progSpaceBounded 2` hierarchy. -/
public inductive SemSort : Type 0 where
  | prop | s0 | s1 | s2 | s3
  deriving DecidableEq

/-! ### Level 0 Structural Codes & Quotient Universe `Space 0` -/

public inductive TyView0 (prog : CProgram) : SemType.{0} → Type 1 where
  | int (ty : IntType) : TyView0 prog (SemType.int ty)
  | bool : TyView0 prog SemType.bool
  | unit : TyView0 prog SemType.unit
  | never : TyView0 prog SemType.never
  | piP0 {p : SemProp} {B : (SemType.ofProp p).Carrier → SemType.{0}}
      (vB : (a : (SemType.ofProp p).Carrier) → TyView0 prog (B a)) :
      TyView0 prog (SemType.pi prog (SemType.ofProp p) B)
  | pi00 {A : SemType.{0}} {B : A.Carrier → SemType.{0}}
      (vA : TyView0 prog A) (vB : (a : A.Carrier) → TyView0 prog (B a)) :
      TyView0 prog (SemType.pi prog A B)
  | sigma0P (m1 m2 : Mult) {A : SemType.{0}} (B : A.Carrier → SemProp)
      (vA : TyView0 prog A) :
      TyView0 prog (SemType.sigma m1 m2 A (fun a => SemType.ofProp (B a)))
  | sigma00 (m1 m2 : Mult) {A : SemType.{0}} {B : A.Carrier → SemType.{0}}
      (vA : TyView0 prog A) (vB : (a : A.Carrier) → TyView0 prog (B a)) :
      TyView0 prog (SemType.sigma m1 m2 A B)
  | lift00 {A : SemType.{0}} (vA : TyView0 prog A) :
      TyView0 prog (SemType.lift.{0, 0} A)

@[expose] public def TyView0.propOf {prog : CProgram} :
    {A : SemType.{0}} → TyView0 prog A → Option SemProp
  | _, .int _ => none
  | _, .bool => none
  | _, .unit => none
  | _, .never => none
  | _, .piP0 (p := p) vB =>
    open Classical in
    if h : ∀ a, (TyView0.propOf (vB a)).isSome then
      some (SemProp.pi prog (SemType.ofProp p)
        (fun a => (TyView0.propOf (vB a)).get (h a)))
    else none
  | _, .pi00 (A := A) _ vB =>
    open Classical in
    if h : ∀ a, (TyView0.propOf (vB a)).isSome then
      some (SemProp.pi prog A
        (fun a => (TyView0.propOf (vB a)).get (h a)))
    else none
  | _, .sigma0P _ _ _ _ => none
  | _, .sigma00 _ _ _ _ => none
  | _, .lift00 _ => none

public theorem TyView0.propOf_bij {prog : CProgram} :
    ∀ {A : SemType.{0}} (v : TyView0 prog A) {p : SemProp},
      v.propOf = some p → IsSemBij A (SemType.ofProp p) (fun _ _ => True)
  | _, .int _, _, h => by cases h
  | _, .bool, _, h => by cases h
  | _, .unit, _, h => by cases h
  | _, .never, _, h => by cases h
  | _, .sigma0P _ _ _ _, _, h => by cases h
  | _, .sigma00 _ _ _ _, _, h => by cases h
  | _, .lift00 _, _, h => by cases h
  | _, .piP0 (p := p0) vB, p, h => by
    unfold TyView0.propOf at h
    split at h
    · rename_i hAll
      cases h
      exact IsSemBij.pi_ofProp (fun a =>
        TyView0.propOf_bij (vB a) (Option.some_get (hAll a)).symm)
    · cases h
  | _, .pi00 (A := A0) _ vB, p, h => by
    unfold TyView0.propOf at h
    split at h
    · rename_i hAll
      cases h
      exact IsSemBij.pi_ofProp (fun a =>
        TyView0.propOf_bij (vB a) (Option.some_get (hAll a)).symm)
    · cases h

public abbrev Space0Ty (prog : CProgram) := (A : SemType.{0}) × TyView0 prog A

/-- Level-0 semantic type (either `Prop` or `Space 0`), used to define `Eq0P`
    and quotient `Space 0` before constructing `TyView1`. -/
public inductive Ty0OrP (prog : CProgram) : Type 1 where
  | prop (p : SemProp)
  | s0   (A : SemType.{0}) (v : TyView0 prog A)

@[expose] public def Ty0OrP.toSemType {prog : CProgram} : Ty0OrP prog →
    SemType.{0}
  | .prop p => SemType.ofProp p
  | .s0 A _ => A

@[expose] public def Ty0OrP.propOf {prog : CProgram} : Ty0OrP prog →
    Option SemProp
  | .prop p => some p
  | .s0 _ v => v.propOf

public theorem Ty0OrP.propOf_bij {prog : CProgram} (T : Ty0OrP prog)
    {p : SemProp} (h : T.propOf = some p) :
    IsSemBij T.toSemType (SemType.ofProp p) (fun _ _ => True) := by
  cases T with
  | prop _ =>
    cases h
    exact (IsSemBij.refl (SemType.ofProp p)).congr (fun a b => by
      cases a; cases b; exact ⟨fun _ => trivial, fun _ => rfl⟩)
  | s0 _ v => exact TyView0.propOf_bij v h

@[expose] public def Ty0OrP.asPi {prog : CProgram} :
    Ty0OrP prog → Option ((A : Ty0OrP prog) × (A.toSemType.Carrier →
      Space0Ty prog))
  | .s0 _ (.piP0 (p := p) vB) =>
    open Classical in
    if ∀ a, (vB a).propOf.isSome then none
    else some ⟨.prop p, fun a => ⟨_, vB a⟩⟩
  | .s0 _ (.pi00 (A := A0) vA vB) =>
    open Classical in
    if ∀ a, (vB a).propOf.isSome then none
    else some ⟨.s0 A0 vA, fun a => ⟨_, vB a⟩⟩
  | _ => none

public theorem Ty0OrP.asPi_eq {prog : CProgram} {T A : Ty0OrP prog}
    {B : A.toSemType.Carrier → Space0Ty prog}
    (h : T.asPi = some ⟨A, B⟩) :
    T.toSemType = SemType.pi prog A.toSemType (fun a => (B a).1) := by
  cases T with
  | prop _ => cases h
  | s0 A0 v0 =>
    cases v0 <;> simp only [Ty0OrP.asPi] at h
    any_goals cases h
    · split at h <;> cases h; rfl
    · split at h <;> cases h; rfl

public theorem Ty0OrP.asPi_propOf_none {prog : CProgram} {T A : Ty0OrP prog}
    {B : A.toSemType.Carrier → Space0Ty prog}
    (h : T.asPi = some ⟨A, B⟩) : T.propOf = none := by
  cases T with
  | prop _ => cases h
  | s0 A0 v0 =>
    cases v0 <;> simp only [Ty0OrP.asPi] at h
    any_goals cases h
    · split at h
      · cases h
      · rename_i hNot; simp [Ty0OrP.propOf, TyView0.propOf, hNot]
    · split at h
      · cases h
      · rename_i hNot; simp [Ty0OrP.propOf, TyView0.propOf, hNot]

@[expose] public def Ty0OrP.asSigma {prog : CProgram} :
    Ty0OrP prog →
      Option (Mult × Mult × (A : Space0Ty prog) × (A.1.Carrier → Ty0OrP prog))
  | .s0 _ (.sigma0P m1 m2 (A := A0) B vA) =>
    some ⟨m1, m2, ⟨A0, vA⟩, fun a => .prop (B a)⟩
  | .s0 _ (.sigma00 m1 m2 (A := A0) vA vB) =>
    some ⟨m1, m2, ⟨A0, vA⟩, fun a => .s0 _ (vB a)⟩
  | _ => none

public theorem Ty0OrP.asSigma_eq {prog : CProgram} {T : Ty0OrP prog}
    {m1 m2 : Mult} {A : Space0Ty prog} {B : A.1.Carrier → Ty0OrP prog}
    (h : T.asSigma = some ⟨m1, m2, A, B⟩) :
    T.toSemType = SemType.sigma m1 m2 A.1 (fun a => (B a).toSemType) := by
  cases T with
  | prop _ => cases h
  | s0 A0 v0 =>
    cases v0 <;> simp only [Ty0OrP.asSigma] at h <;> cases h <;> rfl

@[expose] public def Ty0OrP.asLift {prog : CProgram} :
    Ty0OrP prog → Option (Space0Ty prog)
  | .s0 _ (.lift00 (A := A0) vA) => some ⟨A0, vA⟩
  | _ => none

public theorem Ty0OrP.asLift_eq {prog : CProgram} {T : Ty0OrP prog}
    {A : Space0Ty prog} (h : T.asLift = some A) :
    T.toSemType = SemType.lift.{0, 0} A.1 := by
  cases T with
  | prop _ => cases h
  | s0 A0 v0 =>
    cases v0 <;> simp only [Ty0OrP.asLift] at h <;> cases h <;> rfl

@[expose] public def Eq0P_prop {prog : CProgram} (p1 : SemProp)
    (T2 : Ty0OrP prog) : Prop :=
  match T2.propOf with
  | some p2 =>
    (p1.holds ↔ p2.holds) ∧ ∀ c, p1.valRel c ↔ p2.valRel c
  | none => False

public abbrev pi0EqAux {prog : CProgram} (A1 : Ty0OrP prog)
    (domEq : Ty0OrP prog → Prop)
    (domVal : (A2 : Ty0OrP prog) → A1.toSemType.Carrier →
      A2.toSemType.Carrier → Prop)
    (codEq : A1.toSemType.Carrier → Ty0OrP prog → Prop)
    (T2 : Ty0OrP prog) : Prop :=
  match T2.asPi with
  | some ⟨A2, B2⟩ =>
    domEq A2 ∧
    ∀ a1 a2, domVal A2 a1 a2 → codEq a1 (.s0 (B2 a2).1 (B2 a2).2)
  | none => False

public abbrev pi0ValAux {prog : CProgram} (A1 : Ty0OrP prog)
    (B1 : A1.toSemType.Carrier → SemType.{0})
    (domVal : (A2 : Ty0OrP prog) → A1.toSemType.Carrier →
      A2.toSemType.Carrier → Prop)
    (codVal : (a1 : A1.toSemType.Carrier) → (T2 : Ty0OrP prog) →
      (B1 a1).Carrier → T2.toSemType.Carrier → Prop)
    (T2 : Ty0OrP prog)
    (f1 : (SemType.pi prog A1.toSemType B1).Carrier)
    (x2 : T2.toSemType.Carrier) : Prop :=
  match h : T2.asPi with
  | some ⟨A2, B2⟩ =>
    let f2 : (SemType.pi prog A2.toSemType (fun a => (B2 a).1)).Carrier :=
      Ty0OrP.asPi_eq h ▸ x2
    ∀ a1 a2, domVal A2 a1 a2 →
      codVal a1 (.s0 (B2 a2).1 (B2 a2).2) (f1.val a1) (f2.val a2)
  | none => False

public abbrev sig0EqAux {prog : CProgram} (m1 m2 : Mult) (A1 : SemType.{0})
    (domEq : Ty0OrP prog → Prop)
    (domVal : (A2 : Ty0OrP prog) → A1.Carrier → A2.toSemType.Carrier → Prop)
    (codEq : A1.Carrier → Ty0OrP prog → Prop)
    (T2 : Ty0OrP prog) : Prop :=
  match T2.asSigma with
  | some ⟨m1', m2', A2, B2⟩ =>
    m1 = m1' ∧ m2 = m2' ∧ domEq (.s0 A2.1 A2.2) ∧
    ∀ a1 a2, domVal (.s0 A2.1 A2.2) a1 a2 → codEq a1 (B2 a2)
  | none => False

public abbrev sig0ValAux {prog : CProgram} (m1 m2 : Mult) (A1 : SemType.{0})
    (B1 : A1.Carrier → SemType.{0})
    (domVal : (A2 : Ty0OrP prog) → A1.Carrier → A2.toSemType.Carrier → Prop)
    (codVal : (a1 : A1.Carrier) → (T2 : Ty0OrP prog) →
      (B1 a1).Carrier → T2.toSemType.Carrier → Prop)
    (T2 : Ty0OrP prog)
    (p1 : (SemType.sigma m1 m2 A1 B1).Carrier)
    (x2 : T2.toSemType.Carrier) : Prop :=
  match h : T2.asSigma with
  | some ⟨m1', m2', A2, B2⟩ =>
    let p2 : (SemType.sigma m1' m2' A2.1 (fun a => (B2 a).toSemType)).Carrier :=
      Ty0OrP.asSigma_eq h ▸ x2
    m1 = m1' ∧ m2 = m2' ∧
    domVal (.s0 A2.1 A2.2) p1.1 p2.1 ∧
    codVal p1.1 (B2 p2.1) p1.2 p2.2
  | none => False

mutual
  @[expose] public def Eq0 {prog : CProgram} :
      {A1 : SemType.{0}} → TyView0 prog A1 → Ty0OrP prog → Prop
    | _, .int ty1, T2 => T2 = .s0 (SemType.int ty1) (.int ty1)
    | _, .bool, T2 => T2 = .s0 SemType.bool .bool
    | _, .unit, T2 => T2 = .s0 SemType.unit .unit
    | _, .never, T2 => T2 = .s0 SemType.never .never
    | _, .piP0 (p := p) vB, T2 =>
      match (TyView0.piP0 (p := p) vB).propOf with
      | some p1 => Eq0P_prop p1 T2
      | none =>
        pi0EqAux (.prop p) (Eq0P_prop p) (fun _ _ _ => True)
          (fun a1 B2 => Eq0 (vB a1) B2) T2
    | _, .pi00 vA vB, T2 =>
      match (TyView0.pi00 vA vB).propOf with
      | some p1 => Eq0P_prop p1 T2
      | none =>
        pi0EqAux (.s0 _ vA) (Eq0 vA) (ValEq0 vA)
          (fun a1 B2 => Eq0 (vB a1) B2) T2
    | _, .sigma0P m1 m2 B vA, T2 =>
      sig0EqAux m1 m2 _ (Eq0 vA) (ValEq0 vA)
        (fun a1 B2 => Eq0P_prop (B a1) B2) T2
    | _, .sigma00 m1 m2 vA vB, T2 =>
      sig0EqAux m1 m2 _ (Eq0 vA) (ValEq0 vA)
        (fun a1 B2 => Eq0 (vB a1) B2) T2
    | _, .lift00 vA, T2 =>
      match T2.asLift with
      | some A2 => Eq0 vA (.s0 A2.1 A2.2)
      | none => False

  @[expose] public def ValEq0 {prog : CProgram} :
      {A1 : SemType.{0}} → TyView0 prog A1 → (T2 : Ty0OrP prog) →
      A1.Carrier → T2.toSemType.Carrier → Prop
    | _, .int ty1, .s0 _ (.int ty2), w1, w2 => ty1 = ty2 ∧ HEq w1 w2
    | _, .int _, _, _, _ => False
    | _, .bool, .s0 _ .bool, b1, b2 => b1 = b2
    | _, .bool, _, _, _ => False
    | _, .unit, .s0 _ .unit, _, _ => True
    | _, .unit, _, _, _ => False
    | _, .never, _, x, _ => PEmpty.elim x
    | _, .piP0 (p := p) vB, T2, f1, x2 =>
      match (TyView0.piP0 (p := p) vB).propOf with
      | some _ => True
      | none =>
        pi0ValAux (.prop p) _ (fun _ _ _ => True) (fun a1 B2 =>
          ValEq0 (vB a1) B2)
          T2 f1 x2
    | _, .pi00 vA vB, T2, f1, x2 =>
      match (TyView0.pi00 vA vB).propOf with
      | some _ => True
      | none =>
        pi0ValAux (.s0 _ vA) _ (ValEq0 vA) (fun a1 B2 => ValEq0 (vB a1) B2)
          T2 f1 x2
    | _, .sigma0P m1 m2 B vA, T2, p1, x2 =>
      sig0ValAux m1 m2 _ (fun a => SemType.ofProp (B a)) (ValEq0 vA)
        (fun _ _ _ _ => True) T2 p1 x2
    | _, .sigma00 m1 m2 vA vB, T2, p1, x2 =>
      sig0ValAux m1 m2 _ _ (ValEq0 vA) (fun a1 B2 => ValEq0 (vB a1) B2)
        T2 p1 x2
    | _, .lift00 vA, T2, x1, x2 =>
      match h : T2.asLift with
      | some A2 =>
        let y2 : (SemType.lift.{0, 0} A2.1).Carrier := Ty0OrP.asLift_eq h ▸ x2
        ValEq0 vA (.s0 A2.1 A2.2) x1.down y2.down
      | none => False
end

@[expose] public def Eq0P {prog : CProgram} : Ty0OrP prog → Ty0OrP prog → Prop
  | .prop p, T2 => Eq0P_prop p T2
  | .s0 _ v, T2 => Eq0 v T2

@[expose] public def ValEq0P {prog : CProgram} :
    (T1 T2 : Ty0OrP prog) → T1.toSemType.Carrier → T2.toSemType.Carrier → Prop
  | .prop _, _, _, _ => True
  | .s0 _ v, T2, x1, x2 => ValEq0 v T2 x1 x2

/-- Equivalence + bijection properties for a level-0 semantic type `T1`. -/
public structure Props0P (prog : CProgram) (T1 : Ty0OrP prog) : Prop where
  refl   : Eq0P T1 T1
  reflV  : ∀ x, ValEq0P T1 T1 x x
  symm   : ∀ T2, Eq0P T1 T2 → Eq0P T2 T1
  trans  : ∀ T2 T3, Eq0P T1 T2 → Eq0P T2 T3 → Eq0P T1 T3
  bij    : ∀ T2, Eq0P T1 T2 → IsSemBij T1.toSemType T2.toSemType (ValEq0P T1 T2)
  symmV  : ∀ T2, Eq0P T1 T2 → ∀ x1 x2, ValEq0P T1 T2 x1 x2 ↔ ValEq0P T2 T1 x2 x1
  transV : ∀ T2 T3, Eq0P T1 T2 → Eq0P T2 T3 →
    ∀ x1 x2 x3, ValEq0P T1 T2 x1 x2 → ValEq0P T2 T3 x2 x3 → ValEq0P T1 T3 x1 x3
  triV   : ∀ T2 T3, Eq0P T1 T2 → Eq0P T2 T3 →
    ∀ x1 x2 x3, ValEq0P T1 T2 x1 x2 → ValEq0P T1 T3 x1 x3 → ValEq0P T2 T3 x2 x3

public theorem eq0P_propOf_iff {prog : CProgram} (T1 : Ty0OrP prog)
    (p1 : SemProp) (hP1 : T1.propOf = some p1) (T2 : Ty0OrP prog) :
    Eq0P T1 T2 ↔ Eq0P_prop p1 T2 := by
  cases T1 with
  | prop q1 =>
    simp only [Ty0OrP.propOf, Option.some.injEq] at hP1
    subst hP1; exact Iff.rfl
  | s0 A1 v1 =>
    cases v1 <;> simp only [Ty0OrP.propOf] at hP1
    any_goals simp only [TyView0.propOf] at hP1; cases hP1
    · dsimp only [Eq0P]; rw [Eq0.eq_def]; dsimp only; rw [hP1]
    · dsimp only [Eq0P]; rw [Eq0.eq_def]; dsimp only; rw [hP1]

public theorem valEq0P_propOf_iff {prog : CProgram} (T1 : Ty0OrP prog)
    (p1 : SemProp) (hP1 : T1.propOf = some p1) (T2 : Ty0OrP prog)
    (x1 : T1.toSemType.Carrier) (x2 : T2.toSemType.Carrier) :
    ValEq0P T1 T2 x1 x2 ↔ True := by
  cases T1 with
  | prop _ => exact Iff.rfl
  | s0 A1 v1 =>
    cases v1 <;> simp only [Ty0OrP.propOf] at hP1
    any_goals simp only [TyView0.propOf] at hP1; cases hP1
    · dsimp only [ValEq0P, Ty0OrP.toSemType] at x1 ⊢
      rw [ValEq0.eq_def]; dsimp only; rw [hP1]
    · dsimp only [ValEq0P, Ty0OrP.toSemType] at x1 ⊢
      rw [ValEq0.eq_def]; dsimp only; rw [hP1]

public theorem props0P_propOf {prog : CProgram} (T1 : Ty0OrP prog)
    (p1 : SemProp) (hP1 : T1.propOf = some p1) :
    Props0P prog T1 where
  refl := by
    rw [eq0P_propOf_iff T1 p1 hP1 T1]
    dsimp only [Eq0P_prop]; rw [hP1]
    exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
  reflV x := (valEq0P_propOf_iff T1 p1 hP1 T1 x x).mpr trivial
  symm T2 h := by
    rw [eq0P_propOf_iff T1 p1 hP1 T2] at h
    dsimp only [Eq0P_prop] at h
    cases hP2 : T2.propOf with
    | none => rw [hP2] at h; exact False.elim h
    | some p2 =>
      rw [hP2] at h
      rw [eq0P_propOf_iff T2 p2 hP2 T1]
      simp only [Eq0P_prop, hP1]
      exact ⟨h.1.symm, fun c => (h.2 c).symm⟩
  trans T2 T3 h12 h23 := by
    rw [eq0P_propOf_iff T1 p1 hP1 T2] at h12
    dsimp only [Eq0P_prop] at h12
    cases hP2 : T2.propOf with
    | none => rw [hP2] at h12; exact False.elim h12
    | some p2 =>
      rw [hP2] at h12
      rw [eq0P_propOf_iff T2 p2 hP2 T3] at h23
      dsimp only [Eq0P_prop] at h23
      cases hP3 : T3.propOf with
      | none => rw [hP3] at h23; exact False.elim h23
      | some p3 =>
        rw [hP3] at h23
        rw [eq0P_propOf_iff T1 p1 hP1 T3]
        simp only [Eq0P_prop, hP3]
        exact ⟨h12.1.trans h23.1, fun c => (h12.2 c).trans (h23.2 c)⟩
  bij T2 h := by
    rw [eq0P_propOf_iff T1 p1 hP1 T2] at h
    dsimp only [Eq0P_prop] at h
    cases hP2 : T2.propOf with
    | none => rw [hP2] at h; exact False.elim h
    | some p2 =>
      rw [hP2] at h
      refine (IsSemBij.ofPropBij (Ty0OrP.propOf_bij T1 hP1)
        (Ty0OrP.propOf_bij T2 hP2) h.1 h.2).congr (fun x1 x2 => ?_)
      exact (valEq0P_propOf_iff T1 p1 hP1 T2 x1 x2).symm
  symmV T2 h x1 x2 := by
    rw [eq0P_propOf_iff T1 p1 hP1 T2] at h
    dsimp only [Eq0P_prop] at h
    cases hP2 : T2.propOf with
    | none => rw [hP2] at h; exact False.elim h
    | some p2 =>
      rw [valEq0P_propOf_iff T1 p1 hP1 T2 x1 x2,
        valEq0P_propOf_iff T2 p2 hP2 T1 x2 x1]
  transV _ T3 _ _ x1 _ x3 _ _ :=
    (valEq0P_propOf_iff T1 p1 hP1 T3 x1 x3).mpr trivial
  triV T2 T3 h12 _ _ x2 x3 _ _ := by
    rw [eq0P_propOf_iff T1 p1 hP1 T2] at h12
    dsimp only [Eq0P_prop] at h12
    cases hP2 : T2.propOf with
    | none => rw [hP2] at h12; exact False.elim h12
    | some p2 => exact (valEq0P_propOf_iff T2 p2 hP2 T3 x2 x3).mpr trivial

public theorem props0P_prop {prog : CProgram} (p1 : SemProp) :
    Props0P prog (.prop p1) :=
  props0P_propOf (.prop p1) p1 rfl

public theorem eq0P_pi_iff {prog : CProgram} (T1 A1 : Ty0OrP prog)
    (B1 : A1.toSemType.Carrier → Space0Ty prog)
    (hPi : T1.asPi = some ⟨A1, B1⟩) (T2 : Ty0OrP prog) :
    Eq0P T1 T2 ↔
      pi0EqAux A1 (Eq0P A1) (ValEq0P A1)
        (fun a1 T => Eq0P (.s0 (B1 a1).1 (B1 a1).2) T) T2 := by
  have hNone := Ty0OrP.asPi_propOf_none hPi
  cases T1 with
  | prop _ => cases hPi
  | s0 A0 v0 =>
    cases v0 <;> simp only [Ty0OrP.asPi] at hPi
    any_goals cases hPi
    · split at hPi
      · cases hPi
      · cases hPi
        dsimp only [Eq0P]; rw [Eq0.eq_def]; dsimp only [Ty0OrP.propOf] at hNone
        dsimp only; rw [hNone]; rfl
    · split at hPi
      · cases hPi
      · cases hPi
        dsimp only [Eq0P]; rw [Eq0.eq_def]; dsimp only [Ty0OrP.propOf] at hNone
        dsimp only; rw [hNone]; rfl

public theorem valEq0P_pi_pi_iff {prog : CProgram} (T1 A1 T2 A2 : Ty0OrP prog)
    (B1 : A1.toSemType.Carrier → Space0Ty prog)
    (B2 : A2.toSemType.Carrier → Space0Ty prog)
    (hPi1 : T1.asPi = some ⟨A1, B1⟩) (hPi2 : T2.asPi = some ⟨A2, B2⟩)
    (x1 : T1.toSemType.Carrier) (x2 : T2.toSemType.Carrier) :
    ValEq0P T1 T2 x1 x2 ↔
      ∀ a1 a2, ValEq0P A1 A2 a1 a2 →
        ValEq0P (.s0 (B1 a1).1 (B1 a1).2) (.s0 (B2 a2).1 (B2 a2).2)
          ((Ty0OrP.asPi_eq hPi1 ▸ x1).val a1)
          ((Ty0OrP.asPi_eq hPi2 ▸ x2).val a2) := by
  have hNone := Ty0OrP.asPi_propOf_none hPi1
  cases T1 with
  | prop _ => cases hPi1
  | s0 A0 v0 =>
    cases v0 <;> simp only [Ty0OrP.asPi] at hPi1
    any_goals cases hPi1
    all_goals
      split at hPi1
      · cases hPi1
      · cases hPi1
        dsimp only [ValEq0P, Ty0OrP.toSemType] at x1 ⊢
        rw [ValEq0.eq_def]
        dsimp only [Ty0OrP.propOf] at hNone
        dsimp only
        rw [hNone]
        dsimp only [pi0ValAux]
        split
        · rename_i A2' B2' hEq
          have hInj := Option.some.inj (hEq.symm.trans hPi2)
          cases hInj; rfl
        · rename_i hN; rw [hPi2] at hN; cases hN

public theorem props0P_pi {prog : CProgram} (T1 A1 : Ty0OrP prog)
    (B1 : A1.toSemType.Carrier → Space0Ty prog)
    (hPi1 : T1.asPi = some ⟨A1, B1⟩)
    (ihA : Props0P prog A1)
    (ihB : ∀ a1, Props0P prog (.s0 (B1 a1).1 (B1 a1).2)) :
    Props0P prog T1 where
  refl := by
    rw [eq0P_pi_iff T1 A1 B1 hPi1 T1]
    dsimp only [pi0EqAux]; rw [hPi1]
    refine ⟨ihA.refl, fun a1 a2 hV => ?_⟩
    have hEq := (ihA.bij A1 ihA.refl).leftUnique a1 a2 a2 hV (ihA.reflV a2)
    subst hEq; exact (ihB a1).refl
  reflV x := by
    rw [valEq0P_pi_pi_iff T1 A1 T1 A1 B1 B1 hPi1 hPi1 x x]
    intro a1 a2 hV
    have hEq := (ihA.bij A1 ihA.refl).leftUnique a1 a2 a2 hV (ihA.reflV a2)
    subst hEq; exact (ihB a1).reflV _
  symm T2 h12 := by
    rw [eq0P_pi_iff T1 A1 B1 hPi1 T2] at h12
    dsimp only [pi0EqAux] at h12
    cases hPi2 : T2.asPi with
    | none => rw [hPi2] at h12; exact False.elim h12
    | some p2 =>
      rcases p2 with ⟨A2, B2⟩
      rw [hPi2] at h12
      rw [eq0P_pi_iff T2 A2 B2 hPi2 T1]
      dsimp only [pi0EqAux]; rw [hPi1]
      refine ⟨ihA.symm A2 h12.1, fun a2 a1 hV21 => ?_⟩
      have hV12 := (ihA.symmV A2 h12.1 a1 a2).mpr hV21
      exact (ihB a1).symm _ (h12.2 a1 a2 hV12)
  trans T2 T3 h12 h23 := by
    rw [eq0P_pi_iff T1 A1 B1 hPi1 T2] at h12
    dsimp only [pi0EqAux] at h12
    cases hPi2 : T2.asPi with
    | none => rw [hPi2] at h12; exact False.elim h12
    | some p2 =>
      rcases p2 with ⟨A2, B2⟩
      rw [hPi2] at h12
      rw [eq0P_pi_iff T2 A2 B2 hPi2 T3] at h23
      dsimp only [pi0EqAux] at h23
      cases hPi3 : T3.asPi with
      | none => rw [hPi3] at h23; exact False.elim h23
      | some p3 =>
        rcases p3 with ⟨A3, B3⟩
        rw [hPi3] at h23
        rw [eq0P_pi_iff T1 A1 B1 hPi1 T3]
        dsimp only [pi0EqAux]; rw [hPi3]
        refine ⟨ihA.trans A2 A3 h12.1 h23.1, fun a1 a3 hV13 => ?_⟩
        obtain ⟨a2, hV12⟩ := (ihA.bij A2 h12.1).total a1
        have hV23 := ihA.triV A2 A3 h12.1 h23.1 a1 a2 a3 hV12 hV13
        exact (ihB a1).trans _ _ (h12.2 a1 a2 hV12) (h23.2 a2 a3 hV23)
  bij T2 h12 := by
    rw [eq0P_pi_iff T1 A1 B1 hPi1 T2] at h12
    dsimp only [pi0EqAux] at h12
    cases hPi2 : T2.asPi with
    | none => rw [hPi2] at h12; exact False.elim h12
    | some p2 =>
      rcases p2 with ⟨A2, B2⟩
      rw [hPi2] at h12
      have hB := IsSemBij.pi (prog := prog)
        (ihA.bij A2 h12.1) (fun a1 a2 hV => (ihB a1).bij _ (h12.2 a1 a2 hV))
      have hEq1 := Ty0OrP.asPi_eq hPi1
      have hEq2 := Ty0OrP.asPi_eq hPi2
      suffices ∀ (S1 S2 : SemType.{0})
          (e1 : S1 = SemType.pi prog A1.toSemType (fun a => (B1 a).1))
          (e2 : S2 = SemType.pi prog A2.toSemType (fun a => (B2 a).1)),
          IsSemBij S1 S2 (fun x1 x2 => ∀ a1 a2, ValEq0P A1 A2 a1 a2 →
            ValEq0P (.s0 (B1 a1).1 (B1 a1).2) (.s0 (B2 a2).1 (B2 a2).2)
              ((e1 ▸ x1).val a1) ((e2 ▸ x2).val a2)) by
        refine (this _ _ hEq1 hEq2).congr (fun x1 x2 => ?_)
        exact (valEq0P_pi_pi_iff T1 A1 T2 A2 B1 B2 hPi1 hPi2 x1 x2).symm
      intro S1 S2 e1 e2; subst e1; subst e2; exact hB
  symmV T2 h12 x1 x2 := by
    rw [eq0P_pi_iff T1 A1 B1 hPi1 T2] at h12
    dsimp only [pi0EqAux] at h12
    cases hPi2 : T2.asPi with
    | none => rw [hPi2] at h12; exact False.elim h12
    | some p2 =>
      rcases p2 with ⟨A2, B2⟩
      rw [hPi2] at h12
      rw [valEq0P_pi_pi_iff T1 A1 T2 A2 B1 B2 hPi1 hPi2 x1 x2,
        valEq0P_pi_pi_iff T2 A2 T1 A1 B2 B1 hPi2 hPi1 x2 x1]
      constructor <;> intro hF a b hV
      · have hV' := (ihA.symmV A2 h12.1 b a).mpr hV
        exact ((ihB b).symmV _ (h12.2 b a hV') _ _).mp (hF b a hV')
      · have hV' := (ihA.symmV A2 h12.1 a b).mp hV
        exact ((ihB a).symmV _ (h12.2 a b hV) _ _).mpr (hF b a hV')
  transV T2 T3 h12 h23 x1 x2 x3 hV12 hV23 := by
    rw [eq0P_pi_iff T1 A1 B1 hPi1 T2] at h12
    dsimp only [pi0EqAux] at h12
    cases hPi2 : T2.asPi with
    | none => rw [hPi2] at h12; exact False.elim h12
    | some p2 =>
      rcases p2 with ⟨A2, B2⟩
      rw [hPi2] at h12
      rw [eq0P_pi_iff T2 A2 B2 hPi2 T3] at h23
      dsimp only [pi0EqAux] at h23
      cases hPi3 : T3.asPi with
      | none => rw [hPi3] at h23; exact False.elim h23
      | some p3 =>
        rcases p3 with ⟨A3, B3⟩
        rw [hPi3] at h23
        rw [valEq0P_pi_pi_iff T1 A1 T3 A3 B1 B3 hPi1 hPi3 x1 x3]
        rw [valEq0P_pi_pi_iff T1 A1 T2 A2 B1 B2 hPi1 hPi2 x1 x2] at hV12
        rw [valEq0P_pi_pi_iff T2 A2 T3 A3 B2 B3 hPi2 hPi3 x2 x3] at hV23
        intro a1 a3 hA13
        obtain ⟨a2, hA12⟩ := (ihA.bij A2 h12.1).total a1
        have hA23 := ihA.triV A2 A3 h12.1 h23.1 a1 a2 a3 hA12 hA13
        exact (ihB a1).transV _ _ (h12.2 a1 a2 hA12) (h23.2 a2 a3 hA23)
          _ _ _ (hV12 a1 a2 hA12) (hV23 a2 a3 hA23)
  triV T2 T3 h12 h23 x1 x2 x3 hV12 hV13 := by
    rw [eq0P_pi_iff T1 A1 B1 hPi1 T2] at h12
    dsimp only [pi0EqAux] at h12
    cases hPi2 : T2.asPi with
    | none => rw [hPi2] at h12; exact False.elim h12
    | some p2 =>
      rcases p2 with ⟨A2, B2⟩
      rw [hPi2] at h12
      rw [eq0P_pi_iff T2 A2 B2 hPi2 T3] at h23
      dsimp only [pi0EqAux] at h23
      cases hPi3 : T3.asPi with
      | none => rw [hPi3] at h23; exact False.elim h23
      | some p3 =>
        rcases p3 with ⟨A3, B3⟩
        rw [hPi3] at h23
        rw [valEq0P_pi_pi_iff T2 A2 T3 A3 B2 B3 hPi2 hPi3 x2 x3]
        rw [valEq0P_pi_pi_iff T1 A1 T2 A2 B1 B2 hPi1 hPi2 x1 x2] at hV12
        rw [valEq0P_pi_pi_iff T1 A1 T3 A3 B1 B3 hPi1 hPi3 x1 x3] at hV13
        intro a2 a3 hA23
        obtain ⟨a1, hA12⟩ := (ihA.bij A2 h12.1).surj a2
        have hA13 := ihA.transV A2 A3 h12.1 h23.1 a1 a2 a3 hA12 hA23
        exact (ihB a1).triV _ _ (h12.2 a1 a2 hA12) (h23.2 a2 a3 hA23)
          _ _ _ (hV12 a1 a2 hA12) (hV13 a1 a3 hA13)

public theorem eq0P_sigma_iff {prog : CProgram} (T1 : Ty0OrP prog)
    (m1 m2 : Mult) (A1 : Space0Ty prog) (B1 : A1.1.Carrier → Ty0OrP prog)
    (hSig : T1.asSigma = some ⟨m1, m2, A1, B1⟩) (T2 : Ty0OrP prog) :
    Eq0P T1 T2 ↔
      sig0EqAux m1 m2 A1.1 (Eq0P (.s0 A1.1 A1.2)) (ValEq0P (.s0 A1.1 A1.2))
        (fun a1 T => Eq0P (B1 a1) T) T2 := by
  cases T1 with
  | prop _ => cases hSig
  | s0 A0 v0 =>
    cases v0 <;> simp only [Ty0OrP.asSigma] at hSig <;> cases hSig
    all_goals simp only [Eq0P, Eq0, sig0EqAux]; rfl

public theorem valEq0P_sigma_sigma_iff {prog : CProgram} (T1 T2 : Ty0OrP prog)
    (m1 m2 m1' m2' : Mult) (A1 A2 : Space0Ty prog)
    (B1 : A1.1.Carrier → Ty0OrP prog) (B2 : A2.1.Carrier → Ty0OrP prog)
    (hSig1 : T1.asSigma = some ⟨m1, m2, A1, B1⟩)
    (hSig2 : T2.asSigma = some ⟨m1', m2', A2, B2⟩)
    (x1 : T1.toSemType.Carrier) (x2 : T2.toSemType.Carrier) :
    ValEq0P T1 T2 x1 x2 ↔
      m1 = m1' ∧ m2 = m2' ∧
      ValEq0P (.s0 A1.1 A1.2) (.s0 A2.1 A2.2)
        (Ty0OrP.asSigma_eq hSig1 ▸ x1).1 (Ty0OrP.asSigma_eq hSig2 ▸ x2).1 ∧
      ValEq0P (B1 (Ty0OrP.asSigma_eq hSig1 ▸ x1).1)
        (B2 (Ty0OrP.asSigma_eq hSig2 ▸ x2).1)
        (Ty0OrP.asSigma_eq hSig1 ▸ x1).2 (Ty0OrP.asSigma_eq hSig2 ▸ x2).2 := by
  cases T1 with
  | prop _ => cases hSig1
  | s0 A0 v0 =>
    cases v0 <;> simp only [Ty0OrP.asSigma] at hSig1 <;> cases hSig1
    all_goals
      dsimp only [ValEq0P, Ty0OrP.toSemType] at x1 ⊢
      rw [ValEq0.eq_def]
      dsimp only [sig0ValAux]
      split
      · rename_i m1a m2a A2a B2a hEq
        have hInj := Option.some.inj (hEq.symm.trans hSig2)
        cases hInj; rfl
      · rename_i hNone; rw [hSig2] at hNone; cases hNone

public theorem props0P_sigma {prog : CProgram} (T1 : Ty0OrP prog)
    (m1 m2 : Mult) (A1 : Space0Ty prog) (B1 : A1.1.Carrier → Ty0OrP prog)
    (hSig1 : T1.asSigma = some ⟨m1, m2, A1, B1⟩)
    (ihA : Props0P prog (.s0 A1.1 A1.2))
    (ihB : ∀ a1, Props0P prog (B1 a1)) :
    Props0P prog T1 where
  refl := by
    rw [eq0P_sigma_iff T1 m1 m2 A1 B1 hSig1 T1]
    dsimp only [sig0EqAux]; rw [hSig1]
    refine ⟨rfl, rfl, ihA.refl, fun a1 a2 hV => ?_⟩
    have hEq := (ihA.bij _ ihA.refl).leftUnique a1 a2 a2 hV (ihA.reflV a2)
    subst hEq; exact (ihB a1).refl
  reflV x := by
    rw [valEq0P_sigma_sigma_iff T1 T1 m1 m2 m1 m2 A1 A1 B1 B1 hSig1 hSig1 x x]
    exact ⟨rfl, rfl, ihA.reflV _, (ihB _).reflV _⟩
  symm T2 h12 := by
    rw [eq0P_sigma_iff T1 m1 m2 A1 B1 hSig1 T2] at h12
    dsimp only [sig0EqAux] at h12
    cases hSig2 : T2.asSigma with
    | none => rw [hSig2] at h12; exact False.elim h12
    | some p2 =>
      rcases p2 with ⟨m1', m2', A2, B2⟩
      rw [hSig2] at h12
      rcases h12 with ⟨rfl, rfl, hDom, hCod⟩
      rw [eq0P_sigma_iff T2 m1 m2 A2 B2 hSig2 T1]
      dsimp only [sig0EqAux]; rw [hSig1]
      refine ⟨rfl, rfl, ihA.symm _ hDom, fun a2 a1 hV21 => ?_⟩
      have hV12 := (ihA.symmV _ hDom a1 a2).mpr hV21
      exact (ihB a1).symm _ (hCod a1 a2 hV12)
  trans T2 T3 h12 h23 := by
    rw [eq0P_sigma_iff T1 m1 m2 A1 B1 hSig1 T2] at h12
    dsimp only [sig0EqAux] at h12
    cases hSig2 : T2.asSigma with
    | none => rw [hSig2] at h12; exact False.elim h12
    | some p2 =>
      rcases p2 with ⟨m1', m2', A2, B2⟩
      rw [hSig2] at h12
      rcases h12 with ⟨rfl, rfl, hDom12, hCod12⟩
      rw [eq0P_sigma_iff T2 m1 m2 A2 B2 hSig2 T3] at h23
      dsimp only [sig0EqAux] at h23
      cases hSig3 : T3.asSigma with
      | none => rw [hSig3] at h23; exact False.elim h23
      | some p3 =>
        rcases p3 with ⟨m1'', m2'', A3, B3⟩
        rw [hSig3] at h23
        rcases h23 with ⟨rfl, rfl, hDom23, hCod23⟩
        rw [eq0P_sigma_iff T1 m1 m2 A1 B1 hSig1 T3]
        dsimp only [sig0EqAux]; rw [hSig3]
        refine ⟨rfl, rfl, ihA.trans _ _ hDom12 hDom23, fun a1 a3 hV13 => ?_⟩
        obtain ⟨a2, hV12⟩ := (ihA.bij _ hDom12).total a1
        have hV23 := ihA.triV _ _ hDom12 hDom23 a1 a2 a3 hV12 hV13
        exact (ihB a1).trans _ _ (hCod12 a1 a2 hV12) (hCod23 a2 a3 hV23)
  bij T2 h12 := by
    rw [eq0P_sigma_iff T1 m1 m2 A1 B1 hSig1 T2] at h12
    dsimp only [sig0EqAux] at h12
    cases hSig2 : T2.asSigma with
    | none => rw [hSig2] at h12; exact False.elim h12
    | some p2 =>
      rcases p2 with ⟨m1', m2', A2, B2⟩
      rw [hSig2] at h12
      rcases h12 with ⟨rfl, rfl, hDom, hCod⟩
      have hB := IsSemBij.sigma (m1 := m1) (m2 := m2)
        (ihA.bij _ hDom) (fun a1 a2 hV => (ihB a1).bij _ (hCod a1 a2 hV))
      have hEq1 := Ty0OrP.asSigma_eq hSig1
      have hEq2 := Ty0OrP.asSigma_eq hSig2
      suffices ∀ (S1 S2 : SemType.{0})
          (e1 : S1 = SemType.sigma m1 m2 A1.1 (fun a => (B1 a).toSemType))
          (e2 : S2 = SemType.sigma m1 m2 A2.1 (fun a => (B2 a).toSemType)),
          IsSemBij S1 S2 (fun x1 x2 =>
            ValEq0P (.s0 A1.1 A1.2) (.s0 A2.1 A2.2) (e1 ▸ x1).1 (e2 ▸ x2).1 ∧
            ValEq0P (B1 (e1 ▸ x1).1) (B2 (e2 ▸ x2).1)
              (e1 ▸ x1).2 (e2 ▸ x2).2) by
        refine (this _ _ hEq1 hEq2).congr (fun x1 x2 => ?_)
        rw [valEq0P_sigma_sigma_iff T1 T2 m1 m2 m1 m2 A1 A2 B1 B2 hSig1 hSig2 x1
          x2]
        exact ⟨fun ⟨h1, h2⟩ => ⟨rfl, rfl, h1, h2⟩, fun ⟨_, _, h1, h2⟩ => ⟨h1,
          h2⟩⟩
      intro S1 S2 e1 e2; subst e1; subst e2; exact hB
  symmV T2 h12 x1 x2 := by
    rw [eq0P_sigma_iff T1 m1 m2 A1 B1 hSig1 T2] at h12
    dsimp only [sig0EqAux] at h12
    cases hSig2 : T2.asSigma with
    | none => rw [hSig2] at h12; exact False.elim h12
    | some p2 =>
      rcases p2 with ⟨m1', m2', A2, B2⟩
      rw [hSig2] at h12
      rcases h12 with ⟨rfl, rfl, hDom, hCod⟩
      rw [valEq0P_sigma_sigma_iff T1 T2 m1 m2 m1 m2 A1 A2 B1 B2 hSig1 hSig2 x1
        x2,
        valEq0P_sigma_sigma_iff T2 T1 m1 m2 m1 m2 A2 A1 B2 B1 hSig2 hSig1 x2 x1]
      constructor
      · rintro ⟨_, _, h1, h2⟩
        exact ⟨rfl, rfl, (ihA.symmV _ hDom _ _).mp h1,
          ((ihB _).symmV _ (hCod _ _ h1) _ _).mp h2⟩
      · rintro ⟨_, _, h1, h2⟩
        have h1' := (ihA.symmV _ hDom _ _).mpr h1
        exact ⟨rfl, rfl, h1', ((ihB _).symmV _ (hCod _ _ h1') _ _).mpr h2⟩
  transV T2 T3 h12 h23 x1 x2 x3 hV12 hV23 := by
    rw [eq0P_sigma_iff T1 m1 m2 A1 B1 hSig1 T2] at h12
    dsimp only [sig0EqAux] at h12
    cases hSig2 : T2.asSigma with
    | none => rw [hSig2] at h12; exact False.elim h12
    | some p2 =>
      rcases p2 with ⟨m1', m2', A2, B2⟩
      rw [hSig2] at h12
      rcases h12 with ⟨rfl, rfl, hDom12, hCod12⟩
      rw [eq0P_sigma_iff T2 m1 m2 A2 B2 hSig2 T3] at h23
      dsimp only [sig0EqAux] at h23
      cases hSig3 : T3.asSigma with
      | none => rw [hSig3] at h23; exact False.elim h23
      | some p3 =>
        rcases p3 with ⟨m1'', m2'', A3, B3⟩
        rw [hSig3] at h23
        rcases h23 with ⟨rfl, rfl, hDom23, hCod23⟩
        rw [valEq0P_sigma_sigma_iff T1 T3 m1 m2 m1 m2 A1 A3 B1 B3 hSig1 hSig3 x1
          x3]
        rw [valEq0P_sigma_sigma_iff T1 T2 m1 m2 m1 m2 A1 A2 B1 B2 hSig1 hSig2 x1
          x2] at hV12
        rw [valEq0P_sigma_sigma_iff T2 T3 m1 m2 m1 m2 A2 A3 B2 B3 hSig2 hSig3 x2
          x3] at hV23
        exact ⟨rfl, rfl,
          ihA.transV _ _ hDom12 hDom23 _ _ _ hV12.2.2.1 hV23.2.2.1,
          (ihB _).transV _ _ (hCod12 _ _ hV12.2.2.1) (hCod23 _ _ hV23.2.2.1)
            _ _ _ hV12.2.2.2 hV23.2.2.2⟩
  triV T2 T3 h12 h23 x1 x2 x3 hV12 hV13 := by
    rw [eq0P_sigma_iff T1 m1 m2 A1 B1 hSig1 T2] at h12
    dsimp only [sig0EqAux] at h12
    cases hSig2 : T2.asSigma with
    | none => rw [hSig2] at h12; exact False.elim h12
    | some p2 =>
      rcases p2 with ⟨m1', m2', A2, B2⟩
      rw [hSig2] at h12
      rcases h12 with ⟨rfl, rfl, hDom12, hCod12⟩
      rw [eq0P_sigma_iff T2 m1 m2 A2 B2 hSig2 T3] at h23
      dsimp only [sig0EqAux] at h23
      cases hSig3 : T3.asSigma with
      | none => rw [hSig3] at h23; exact False.elim h23
      | some p3 =>
        rcases p3 with ⟨m1'', m2'', A3, B3⟩
        rw [hSig3] at h23
        rcases h23 with ⟨rfl, rfl, hDom23, hCod23⟩
        rw [valEq0P_sigma_sigma_iff T2 T3 m1 m2 m1 m2 A2 A3 B2 B3 hSig2 hSig3 x2
          x3]
        rw [valEq0P_sigma_sigma_iff T1 T2 m1 m2 m1 m2 A1 A2 B1 B2 hSig1 hSig2 x1
          x2] at hV12
        rw [valEq0P_sigma_sigma_iff T1 T3 m1 m2 m1 m2 A1 A3 B1 B3 hSig1 hSig3 x1
          x3] at hV13
        have hFst23 := ihA.triV _ _ hDom12 hDom23 _ _ _ hV12.2.2.1 hV13.2.2.1
        exact ⟨rfl, rfl, hFst23,
          (ihB _).triV _ _ (hCod12 _ _ hV12.2.2.1) (hCod23 _ _ hFst23)
            _ _ _ hV12.2.2.2 hV13.2.2.2⟩

public theorem props0P_view {prog : CProgram} :
    ∀ {A : SemType.{0}} (v : TyView0 prog A), Props0P prog (.s0 A v)
  | _, .int ty =>
    { refl := rfl
      reflV := fun _ => ⟨rfl, HEq.rfl⟩
      symm := fun T2 h => by cases h; rfl
      trans := fun T2 T3 h12 h23 => by cases h12; exact h23
      bij := fun T2 h => by
        cases h
        exact (IsSemBij.refl (SemType.int ty)).congr (fun a b =>
          ⟨fun hEq => ⟨rfl, heq_of_eq hEq⟩, fun ⟨_, hEq⟩ => eq_of_heq hEq⟩)
      symmV := fun T2 h _ _ => by
        cases h
        exact ⟨fun ⟨_, hEq⟩ => ⟨rfl, hEq.symm⟩,
          fun ⟨_, hEq⟩ => ⟨rfl, hEq.symm⟩⟩
      transV := fun T2 T3 h12 h23 _ _ _ h1 h2 => by
        cases h12; cases h23; exact ⟨rfl, h1.2.trans h2.2⟩
      triV := fun T2 T3 h12 h23 _ _ _ h1 h2 => by
        cases h12; cases h23; exact ⟨rfl, h1.2.symm.trans h2.2⟩ }
  | _, .bool =>
    { refl := rfl
      reflV := fun _ => rfl
      symm := fun T2 h => by cases h; rfl
      trans := fun T2 T3 h12 h23 => by cases h12; exact h23
      bij := fun T2 h => by cases h; exact IsSemBij.refl SemType.bool
      symmV := fun T2 h _ _ => by cases h; exact Eq.comm
      transV := fun T2 T3 h12 h23 _ _ _ h1 h2 => by
        cases h12; cases h23; exact h1.trans h2
      triV := fun T2 T3 h12 h23 _ _ _ h1 h2 => by
        cases h12; cases h23; exact h1.symm.trans h2 }
  | _, .unit =>
    { refl := rfl
      reflV := fun _ => trivial
      symm := fun T2 h => by cases h; rfl
      trans := fun T2 T3 h12 h23 => by cases h12; exact h23
      bij := fun T2 h => by
        cases h
        exact (IsSemBij.refl SemType.unit).congr (fun a b => by
          cases a; cases b; exact ⟨fun _ => trivial, fun _ => rfl⟩)
      symmV := fun T2 h _ _ => by cases h; exact Iff.rfl
      transV := fun T2 T3 h12 h23 _ _ _ _ _ => by
        cases h12; cases h23; trivial
      triV := fun T2 T3 h12 h23 _ _ _ _ _ => by
        cases h12; cases h23; trivial }
  | _, .never =>
    { refl := rfl
      reflV := fun x => PEmpty.elim x
      symm := fun T2 h => by cases h; rfl
      trans := fun T2 T3 h12 h23 => by cases h12; exact h23
      bij := fun T2 h => by
        cases h
        exact (IsSemBij.refl SemType.never).congr (fun x => PEmpty.elim x)
      symmV := fun T2 h x _ => by cases h; exact PEmpty.elim x
      transV := fun T2 T3 h12 h23 x _ _ _ _ => by
        cases h12; exact PEmpty.elim x
      triV := fun T2 T3 h12 h23 x _ _ _ _ => by
        cases h12; exact PEmpty.elim x }
  | _, .piP0 (p := p) vB =>
    match hP : (TyView0.piP0 (p := p) vB).propOf with
    | some p1 => props0P_propOf (.s0 _ (.piP0 vB)) p1 hP
    | none =>
      have hPi : (Ty0OrP.s0 _ (.piP0 (p := p) vB)).asPi =
          some ⟨.prop p, fun a => ⟨_, vB a⟩⟩ := by
        unfold TyView0.propOf at hP
        split at hP
        · cases hP
        · rename_i hNot; simp [Ty0OrP.asPi, hNot]
      props0P_pi (.s0 _ (.piP0 vB)) (.prop p) (fun a => ⟨_, vB a⟩) hPi
        (props0P_prop p) (fun a => props0P_view (vB a))
  | _, .pi00 vA vB =>
    match hP : (TyView0.pi00 vA vB).propOf with
    | some p1 => props0P_propOf (.s0 _ (.pi00 vA vB)) p1 hP
    | none =>
      have hPi : (Ty0OrP.s0 _ (.pi00 vA vB)).asPi =
          some ⟨.s0 _ vA, fun a => ⟨_, vB a⟩⟩ := by
        unfold TyView0.propOf at hP
        split at hP
        · cases hP
        · rename_i hNot; simp [Ty0OrP.asPi, hNot]
      props0P_pi (.s0 _ (.pi00 vA vB)) (.s0 _ vA) (fun a => ⟨_, vB a⟩) hPi
        (props0P_view vA) (fun a => props0P_view (vB a))
  | _, .sigma0P m1 m2 B vA =>
    props0P_sigma (.s0 _ (.sigma0P m1 m2 B vA)) m1 m2 ⟨_, vA⟩
      (fun a => .prop (B a)) rfl (props0P_view vA) (fun a => props0P_prop (B a))
  | _, .sigma00 m1 m2 vA vB =>
    props0P_sigma (.s0 _ (.sigma00 m1 m2 vA vB)) m1 m2 ⟨_, vA⟩
      (fun a => .s0 _ (vB a)) rfl (props0P_view vA) (fun a =>
        props0P_view (vB a))
  | _, .lift00 vA =>
    let ihA := props0P_view vA
    have hLiftVal : ∀ {B1 B2 : SemType.{0}} (w1 : TyView0 prog B1)
        (w2 : TyView0 prog B2)
        (y1 : (Ty0OrP.s0 B1.lift (.lift00 w1)).toSemType.Carrier)
        (y2 : (Ty0OrP.s0 B2.lift (.lift00 w2)).toSemType.Carrier),
        ValEq0P (.s0 B1.lift (.lift00 w1)) (.s0 B2.lift (.lift00 w2)) y1 y2 ↔
          ValEq0P (.s0 B1 w1) (.s0 B2 w2) y1.down y2.down := by
      intro B1 B2 w1 w2 y1 y2
      dsimp only [ValEq0P, Ty0OrP.toSemType] at y1 ⊢
      rw [ValEq0.eq_def]
      rfl
    { refl := ihA.refl
      reflV := fun x => (hLiftVal vA vA x x).mpr (ihA.reflV x.down)
      symm := fun T2 h => by
        change (match T2.asLift with
          | some A2 => Eq0P (.s0 _ vA) (.s0 A2.1 A2.2)
          | none => False) at h
        cases hL2 : T2.asLift with
        | none => rw [hL2] at h; exact False.elim h
        | some A2 =>
          rw [hL2] at h
          cases T2 with
          | prop _ => cases hL2
          | s0 _ v2 =>
            cases v2 <;> simp only [Ty0OrP.asLift] at hL2 <;> cases hL2
            exact ihA.symm _ h
      trans := fun T2 T3 h12 h23 => by
        change (match T2.asLift with
          | some A2 => Eq0P (.s0 _ vA) (.s0 A2.1 A2.2)
          | none => False) at h12
        cases hL2 : T2.asLift with
        | none => rw [hL2] at h12; exact False.elim h12
        | some A2 =>
          rw [hL2] at h12
          cases T2 with
          | prop _ => cases hL2
          | s0 _ v2 =>
            cases v2 <;> simp only [Ty0OrP.asLift] at hL2 <;> cases hL2
            change (match T3.asLift with
              | some A3 => Eq0P (.s0 _ _) (.s0 A3.1 A3.2)
              | none => False) at h23
            change (match T3.asLift with
              | some A3 => Eq0P (.s0 _ vA) (.s0 A3.1 A3.2)
              | none => False)
            cases hL3 : T3.asLift with
            | none => rw [hL3] at h23; exact False.elim h23
            | some A3 =>
              rw [hL3] at h23
              exact ihA.trans _ _ h12 h23
      bij := fun T2 h => by
        change (match T2.asLift with
          | some A2 => Eq0P (.s0 _ vA) (.s0 A2.1 A2.2)
          | none => False) at h
        cases hL2 : T2.asLift with
        | none => rw [hL2] at h; exact False.elim h
        | some A2 =>
          rw [hL2] at h
          cases T2 with
          | prop _ => cases hL2
          | s0 _ v2 =>
            cases v2 <;> simp only [Ty0OrP.asLift] at hL2 <;> cases hL2
            refine (IsSemBij.lift (ihA.bij _ h)).congr (fun x1 x2 => ?_)
            exact (hLiftVal vA _ x1 x2).symm
      symmV := fun T2 h x1 x2 => by
        change (match T2.asLift with
          | some A2 => Eq0P (.s0 _ vA) (.s0 A2.1 A2.2)
          | none => False) at h
        cases hL2 : T2.asLift with
        | none => rw [hL2] at h; exact False.elim h
        | some A2 =>
          rw [hL2] at h
          cases T2 with
          | prop _ => cases hL2
          | s0 _ v2 =>
            cases v2 <;> simp only [Ty0OrP.asLift] at hL2 <;> cases hL2
            rw [hLiftVal vA _, hLiftVal _ vA]
            exact ihA.symmV _ h x1.down x2.down
      transV := fun T2 T3 h12 h23 x1 x2 x3 hV12 hV23 => by
        change (match T2.asLift with
          | some A2 => Eq0P (.s0 _ vA) (.s0 A2.1 A2.2)
          | none => False) at h12
        cases hL2 : T2.asLift with
        | none => rw [hL2] at h12; exact False.elim h12
        | some A2 =>
          rw [hL2] at h12
          cases T2 with
          | prop _ => cases hL2
          | s0 _ v2 =>
            cases v2 <;> simp only [Ty0OrP.asLift] at hL2 <;> cases hL2
            change (match T3.asLift with
              | some A3 => Eq0P (.s0 _ _) (.s0 A3.1 A3.2)
              | none => False) at h23
            cases hL3 : T3.asLift with
            | none => rw [hL3] at h23; exact False.elim h23
            | some A3 =>
              rw [hL3] at h23
              cases T3 with
              | prop _ => cases hL3
              | s0 _ v3 =>
                cases v3 <;> simp only [Ty0OrP.asLift] at hL3 <;> cases hL3
                rw [hLiftVal vA _] at hV12 ⊢
                rw [hLiftVal _ _] at hV23
                exact ihA.transV _ _ h12 h23 x1.down x2.down x3.down hV12 hV23
      triV := fun T2 T3 h12 h23 x1 x2 x3 hV12 hV13 => by
        change (match T2.asLift with
          | some A2 => Eq0P (.s0 _ vA) (.s0 A2.1 A2.2)
          | none => False) at h12
        cases hL2 : T2.asLift with
        | none => rw [hL2] at h12; exact False.elim h12
        | some A2 =>
          rw [hL2] at h12
          cases T2 with
          | prop _ => cases hL2
          | s0 _ v2 =>
            cases v2 <;> simp only [Ty0OrP.asLift] at hL2 <;> cases hL2
            change (match T3.asLift with
              | some A3 => Eq0P (.s0 _ _) (.s0 A3.1 A3.2)
              | none => False) at h23
            cases hL3 : T3.asLift with
            | none => rw [hL3] at h23; exact False.elim h23
            | some A3 =>
              rw [hL3] at h23
              cases T3 with
              | prop _ => cases hL3
              | s0 _ v3 =>
                cases v3 <;> simp only [Ty0OrP.asLift] at hL3 <;> cases hL3
                rw [hLiftVal vA _] at hV12 hV13
                rw [hLiftVal _ _]
                exact ihA.triV _ _ h12 h23 x1.down x2.down x3.down hV12 hV13 }

@[expose] public def space0Setoid (prog : CProgram) : Setoid (Space0Ty prog)
    where
  r t1 t2 := Eq0P (.s0 t1.1 t1.2) (.s0 t2.1 t2.2)
  iseqv :=
    { refl := fun t => (props0P_view t.2).refl
      symm := fun {t1 _} h => (props0P_view t1.2).symm _ h
      trans := fun {t1 _ _} h1 h2 => (props0P_view t1.2).trans _ _ h1 h2 }

@[expose] public def SemType.space0 (prog : CProgram) : SemType.{1} where
  Carrier := Quotient (space0Setoid prog)
  valRel _ _ := True
  realized _ := ⟨.intTy .u64, trivial⟩


end

end Proof.Core
