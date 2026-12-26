module

public import Proof.Core.Soundness.CEval

namespace Proof.Core

open Fun.Common
open Fun.Core

/-! ## Stratified Semantic Types and Values (`SemTy` / `SemVal`) -/

noncomputable section

/-- Universe-polymorphic semantic bijection between two `SemType`s preserving
    `CVal` realizability and `isProp` status. -/
public structure IsSemBij.{u, v} (A1 : SemType.{u}) (A2 : SemType.{v})
    (R : A1.Carrier → A2.Carrier → Prop) : Prop where
  leftUnique  : ∀ a1 a1' a2, R a1 a2 → R a1' a2 → a1 = a1'
  rightUnique : ∀ a1 a2 a2', R a1 a2 → R a1 a2' → a2 = a2'
  total       : ∀ a1, ∃ a2, R a1 a2
  surj        : ∀ a2, ∃ a1, R a1 a2
  valRelIff   : ∀ a1 a2, R a1 a2 → ∀ c, A1.valRel c a1 ↔ A2.valRel c a2
  isPropIff   : A1.isProp ↔ A2.isProp

public theorem IsSemBij.refl.{u} (A : SemType.{u}) : IsSemBij A A Eq where
  leftUnique _ _ _ h1 h2 := h1.trans h2.symm
  rightUnique _ _ _ h1 h2 := h1.symm.trans h2
  total a := ⟨a, rfl⟩
  surj a := ⟨a, rfl⟩
  valRelIff _ _ h _ := h ▸ Iff.rfl
  isPropIff := Iff.rfl

public theorem IsSemBij.symm.{u, v} {A1 : SemType.{u}} {A2 : SemType.{v}}
    {R : A1.Carrier → A2.Carrier → Prop} (h : IsSemBij A1 A2 R) :
    IsSemBij A2 A1 (fun a2 a1 => R a1 a2) where
  leftUnique _ _ _ h1 h2 := h.rightUnique _ _ _ h1 h2
  rightUnique _ _ _ h1 h2 := h.leftUnique _ _ _ h1 h2
  total := h.surj
  surj := h.total
  valRelIff _ _ hR c := (h.valRelIff _ _ hR c).symm
  isPropIff := h.isPropIff.symm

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
  isPropIff := h.isPropIff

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
  isPropIff := h1.isPropIff.trans h2.isPropIff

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
  isPropIff := Iff.rfl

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
  total f1 :=
    ⟨⟨⟨fun a => (Classical.choose ((hB a).total (f1.val a))).down.1,
      .trueIntro, (SemProp.pi prog A pB).trueRel⟩⟩, trivial⟩
  surj a2 := by
    have hProp : ∀ a, (B a).isProp := fun a => ((hB a).isPropIff).mpr trivial
    exact ⟨⟨fun a =>
      Classical.choose ((hB a).surj ⟨⟨a2.down.1 a, .trueIntro,
        (pB a).trueRel⟩⟩),
      Or.inl hProp⟩, trivial⟩
  valRelIff f1 _ _ c := by
    constructor
    · rintro (⟨_, rfl⟩ | ⟨cl, rfl, hApp⟩)
      · exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr ⟨cl, rfl, fun a cA hRelA => ?_⟩)
        obtain ⟨cRes, hEv, hRes⟩ := hApp a cA hRelA
        obtain ⟨b2, _⟩ := (hB a).total (f1.val a)
        exact ⟨cRes, hEv, ((hB a).valRelIff (f1.val a) b2 trivial cRes).mp hRes⟩
    · intro hRel
      rcases hRel with hFalse | rfl | ⟨cl, rfl, hApp⟩
      · exact False.elim (hFalse fun a =>
          (Classical.choose ((hB a).total (f1.val a))).down.1)
      · exact Or.inl ⟨fun a => ((hB a).isPropIff).mpr trivial, rfl⟩
      · refine Or.inr ⟨cl, rfl, fun a cA hRelA => ?_⟩
        obtain ⟨cRes, hEv, hPB⟩ := hApp a cA hRelA
        obtain ⟨b2, _⟩ := (hB a).total (f1.val a)
        exact ⟨cRes, hEv, ((hB a).valRelIff (f1.val a) b2 trivial cRes).mpr hPB⟩
  isPropIff :=
    ⟨fun _ => trivial, fun _ a => ((hB a).isPropIff).mpr trivial⟩

public theorem IsSemBij.pi.{u1, v1, u2, v2} {prog : CProgram}
    {A1 : SemType.{u1}} {B1 : A1.Carrier → SemType.{v1}}
    {A2 : SemType.{u2}} {B2 : A2.Carrier → SemType.{v2}}
    {RA : A1.Carrier → A2.Carrier → Prop}
    {RB : ∀ a1 a2, (B1 a1).Carrier → (B2 a2).Carrier → Prop}
    (hA : IsSemBij A1 A2 RA)
    (hB : ∀ a1 a2, RA a1 a2 → IsSemBij (B1 a1) (B2 a2) (RB a1 a2)) :
    IsSemBij (SemType.pi prog A1 B1) (SemType.pi prog A2 B2)
      (fun f1 f2 => ∀ a1 a2, RA a1 a2 → RB a1 a2 (f1.val a1) (f2.val a2))
      where
  leftUnique f1 f1' f2 h1 h2 := by
    apply Subtype.ext; funext a1
    obtain ⟨a2, ha⟩ := hA.total a1
    exact (hB a1 a2 ha).leftUnique _ _ _ (h1 a1 a2 ha) (h2 a1 a2 ha)
  rightUnique f1 f2 f2' h1 h2 := by
    apply Subtype.ext; funext a2
    obtain ⟨a1, ha⟩ := hA.surj a2
    exact (hB a1 a2 ha).rightUnique _ _ _ (h1 a1 a2 ha) (h2 a1 a2 ha)
  total f1 := by
    have hEx : ∀ a2 : A2.Carrier, ∃ b2 : (B2 a2).Carrier,
        ∀ a1, RA a1 a2 → RB a1 a2 (f1.val a1) b2 := fun a2 => by
      obtain ⟨a1, ha1⟩ := hA.surj a2
      obtain ⟨b2, hb2⟩ := (hB a1 a2 ha1).total (f1.val a1)
      refine ⟨b2, fun a1' ha1' => ?_⟩
      have hEq : a1' = a1 := hA.leftUnique a1' a1 a2 ha1' ha1
      subst hEq; exact hb2
    let f2fn : (a2 : A2.Carrier) → (B2 a2).Carrier :=
      fun a2 => Classical.choose (hEx a2)
    have hRelF2 : ∀ a1 a2, RA a1 a2 → RB a1 a2 (f1.val a1) (f2fn a2) :=
      fun a1 a2 ha => Classical.choose_spec (hEx a2) a1 ha
    have hF2Prop : (∀ a2, (B2 a2).isProp) ∨
        ∃ cl : CClosure, ∀ a2 cA2, A2.valRel cA2 a2 →
          ∃ cRes, CEval prog (cA2 :: cl.env) cl.body cRes ∧
            (B2 a2).valRel cRes (f2fn a2) := by
      rcases f1.property with hP1 | ⟨cl, hCl⟩
      · left; intro a2
        obtain ⟨a1, ha⟩ := hA.surj a2
        exact ((hB a1 a2 ha).isPropIff).mp (hP1 a1)
      · right; refine ⟨cl, fun a2 cA2 hA2 => ?_⟩
        obtain ⟨a1, ha⟩ := hA.surj a2
        have hA1 : A1.valRel cA2 a1 := (hA.valRelIff a1 a2 ha cA2).mpr hA2
        obtain ⟨cRes, hEv, hRes1⟩ := hCl a1 cA2 hA1
        exact ⟨cRes, hEv,
          ((hB a1 a2 ha).valRelIff _ _ (hRelF2 a1 a2 ha) cRes).mp hRes1⟩
    exact ⟨⟨f2fn, hF2Prop⟩, hRelF2⟩
  surj f2 := by
    have hEx : ∀ a1 : A1.Carrier, ∃ b1 : (B1 a1).Carrier,
        ∀ a2, RA a1 a2 → RB a1 a2 b1 (f2.val a2) := fun a1 => by
      obtain ⟨a2, ha2⟩ := hA.total a1
      obtain ⟨b1, hb1⟩ := (hB a1 a2 ha2).surj (f2.val a2)
      refine ⟨b1, fun a2' ha2' => ?_⟩
      have hEq : a2' = a2 := hA.rightUnique a1 a2' a2 ha2' ha2
      subst hEq; exact hb1
    let f1fn : (a1 : A1.Carrier) → (B1 a1).Carrier :=
      fun a1 => Classical.choose (hEx a1)
    have hRelF1 : ∀ a1 a2, RA a1 a2 → RB a1 a2 (f1fn a1) (f2.val a2) :=
      fun a1 a2 ha => Classical.choose_spec (hEx a1) a2 ha
    have hF1Prop : (∀ a1, (B1 a1).isProp) ∨
        ∃ cl : CClosure, ∀ a1 cA1, A1.valRel cA1 a1 →
          ∃ cRes, CEval prog (cA1 :: cl.env) cl.body cRes ∧
            (B1 a1).valRel cRes (f1fn a1) := by
      rcases f2.property with hP2 | ⟨cl, hCl⟩
      · left; intro a1
        obtain ⟨a2, ha⟩ := hA.total a1
        exact ((hB a1 a2 ha).isPropIff).mpr (hP2 a2)
      · right; refine ⟨cl, fun a1 cA1 hA1 => ?_⟩
        obtain ⟨a2, ha⟩ := hA.total a1
        have hA2 : A2.valRel cA1 a2 := (hA.valRelIff a1 a2 ha cA1).mp hA1
        obtain ⟨cRes, hEv, hRes2⟩ := hCl a2 cA1 hA2
        exact ⟨cRes, hEv,
          ((hB a1 a2 ha).valRelIff _ _ (hRelF1 a1 a2 ha) cRes).mpr hRes2⟩
    exact ⟨⟨f1fn, hF1Prop⟩, hRelF1⟩
  valRelIff f1 f2 hRel c := by
    constructor
    · rintro (⟨hP1, rfl⟩ | ⟨cl, rfl, hApp⟩)
      · refine Or.inl ⟨fun a2 => ?_, rfl⟩
        obtain ⟨a1, ha⟩ := hA.surj a2
        exact ((hB a1 a2 ha).isPropIff).mp (hP1 a1)
      · refine Or.inr ⟨cl, rfl, fun a2 cA2 hA2 => ?_⟩
        obtain ⟨a1, ha⟩ := hA.surj a2
        have hA1 : A1.valRel cA2 a1 := (hA.valRelIff a1 a2 ha cA2).mpr hA2
        obtain ⟨cRes, hEv, hRes1⟩ := hApp a1 cA2 hA1
        exact ⟨cRes, hEv,
          ((hB a1 a2 ha).valRelIff _ _ (hRel a1 a2 ha) cRes).mp hRes1⟩
    · rintro (⟨hP2, rfl⟩ | ⟨cl, rfl, hApp⟩)
      · refine Or.inl ⟨fun a1 => ?_, rfl⟩
        obtain ⟨a2, ha⟩ := hA.total a1
        exact ((hB a1 a2 ha).isPropIff).mpr (hP2 a2)
      · refine Or.inr ⟨cl, rfl, fun a1 cA1 hA1 => ?_⟩
        obtain ⟨a2, ha⟩ := hA.total a1
        have hA2 : A2.valRel cA1 a2 := (hA.valRelIff a1 a2 ha cA1).mp hA1
        obtain ⟨cRes, hEv, hRes2⟩ := hApp a2 cA1 hA2
        exact ⟨cRes, hEv,
          ((hB a1 a2 ha).valRelIff _ _ (hRel a1 a2 ha) cRes).mpr hRes2⟩
  isPropIff := by
    constructor
    · intro h1 a2
      obtain ⟨a1, ha⟩ := hA.surj a2
      exact ((hB a1 a2 ha).isPropIff).mp (h1 a1)
    · intro h2 a1
      obtain ⟨a2, ha⟩ := hA.total a1
      exact ((hB a1 a2 ha).isPropIff).mpr (h2 a2)

public theorem IsSemBij.lift.{u1, v1, u2, v2} {A1 : SemType.{u1}}
    {A2 : SemType.{u2}} {R : A1.Carrier → A2.Carrier → Prop}
    (h : IsSemBij A1 A2 R) :
    IsSemBij (SemType.lift.{u1, v1} A1) (SemType.lift.{u2, v2} A2)
      (fun x1 x2 => R x1.down x2.down) where
  leftUnique x1 x1' x2 h1 h2 :=
    ULift.ext (h.leftUnique x1.down x1'.down x2.down h1 h2)
  rightUnique x1 x2 x2' h1 h2 :=
    ULift.ext (h.rightUnique x1.down x2.down x2'.down h1 h2)
  total x1 := let ⟨a2, ha⟩ := h.total x1.down; ⟨ULift.up a2, ha⟩
  surj x2 := let ⟨a1, ha⟩ := h.surj x2.down; ⟨ULift.up a1, ha⟩
  valRelIff x1 x2 hx c := by
    constructor
    · rintro ⟨inner, rfl, hIn⟩
      exact ⟨inner, rfl, (h.valRelIff x1.down x2.down hx inner).mp hIn⟩
    · rintro ⟨inner, rfl, hIn⟩
      exact ⟨inner, rfl, (h.valRelIff x1.down x2.down hx inner).mpr hIn⟩
  isPropIff := Iff.rfl

/-- Bijection between two `TupleSem` telescopes preserving `listRel`. -/
public structure IsTupleBij (T1 T2 : TupleSem)
    (R : T1.Carrier → T2.Carrier → Prop) : Prop where
  leftUnique  : ∀ a1 a1' a2, R a1 a2 → R a1' a2 → a1 = a1'
  rightUnique : ∀ a1 a2 a2', R a1 a2 → R a1 a2' → a2 = a2'
  total       : ∀ a1, ∃ a2, R a1 a2
  surj        : ∀ a2, ∃ a1, R a1 a2
  listRelIff  : ∀ a1 a2, R a1 a2 → ∀ cs, T1.listRel cs a1 ↔ T2.listRel cs a2

public theorem IsTupleBij.toSemBij {T1 T2 : TupleSem}
    {R : T1.Carrier → T2.Carrier → Prop} (h : IsTupleBij T1 T2 R) :
    IsSemBij (SemType.ofTuple T1) (SemType.ofTuple T2) R where
  leftUnique := h.leftUnique
  rightUnique := h.rightUnique
  total := h.total
  surj := h.surj
  valRelIff a1 a2 hR c := by
    constructor
    · rintro ⟨cs, hLen, rfl, hL⟩
      exact ⟨cs, hLen, rfl, (h.listRelIff a1 a2 hR cs).mp hL⟩
    · rintro ⟨cs, hLen, rfl, hL⟩
      exact ⟨cs, hLen, rfl, (h.listRelIff a1 a2 hR cs).mpr hL⟩
  isPropIff := Iff.rfl

public theorem IsTupleBij.last {A1 A2 : SemType.{0}}
    {RA : A1.Carrier → A2.Carrier → Prop} (hA : IsSemBij A1 A2 RA) :
    IsTupleBij (TupleSem.last A1) (TupleSem.last A2) RA where
  leftUnique := hA.leftUnique
  rightUnique := hA.rightUnique
  total := hA.total
  surj := hA.surj
  listRelIff a1 a2 hR cs := by
    constructor
    · rintro ⟨ca, rfl, h1⟩
      exact ⟨ca, rfl, (hA.valRelIff a1 a2 hR ca).mp h1⟩
    · rintro ⟨ca, rfl, h2⟩
      exact ⟨ca, rfl, (hA.valRelIff a1 a2 hR ca).mpr h2⟩

public theorem IsTupleBij.cons {A1 A2 : SemType.{0}}
    {R1 : A1.Carrier → TupleSem} {R2 : A2.Carrier → TupleSem}
    {RA : A1.Carrier → A2.Carrier → Prop}
    {RR : ∀ a1 a2, (R1 a1).Carrier → (R2 a2).Carrier → Prop}
    (hA : IsSemBij A1 A2 RA)
    (hR : ∀ a1 a2, RA a1 a2 → IsTupleBij (R1 a1) (R2 a2) (RR a1 a2)) :
    IsTupleBij (TupleSem.cons A1 R1) (TupleSem.cons A2 R2)
      (fun p1 p2 => RA p1.1 p2.1 ∧ RR p1.1 p2.1 p1.2 p2.2) where
  leftUnique p1 p1' p2 h1 h2 := by
    rcases p1 with ⟨a1, b1⟩; rcases p1' with ⟨a1', b1'⟩
    rcases p2 with ⟨a2, b2⟩
    have hEq := hA.leftUnique a1 a1' a2 h1.1 h2.1
    subst hEq
    have hBEq := (hR a1 a2 h1.1).leftUnique b1 b1' b2 h1.2 h2.2
    subst hBEq; rfl
  rightUnique p1 p2 p2' h1 h2 := by
    rcases p1 with ⟨a1, b1⟩; rcases p2 with ⟨a2, b2⟩
    rcases p2' with ⟨a2', b2'⟩
    have hEq := hA.rightUnique a1 a2 a2' h1.1 h2.1
    subst hEq
    have hBEq := (hR a1 a2 h1.1).rightUnique b1 b2 b2' h1.2 h2.2
    subst hBEq; rfl
  total p1 := by
    obtain ⟨a2, ha⟩ := hA.total p1.1
    obtain ⟨b2, hb⟩ := (hR p1.1 a2 ha).total p1.2
    exact ⟨⟨a2, b2⟩, ha, hb⟩
  surj p2 := by
    obtain ⟨a1, ha⟩ := hA.surj p2.1
    obtain ⟨b1, hb⟩ := (hR a1 p2.1 ha).surj p2.2
    exact ⟨⟨a1, b1⟩, ha, hb⟩
  listRelIff p1 p2 hP cs := by
    constructor
    · rintro ⟨ca, rest, rfl, hLen, hHead, hTail⟩
      exact ⟨ca, rest, rfl, hLen, (hA.valRelIff p1.1 p2.1 hP.1 ca).mp hHead,
        ((hR p1.1 p2.1 hP.1).listRelIff p1.2 p2.2 hP.2 rest).mp hTail⟩
    · rintro ⟨ca, rest, rfl, hLen, hHead, hTail⟩
      exact ⟨ca, rest, rfl, hLen, (hA.valRelIff p1.1 p2.1 hP.1 ca).mpr hHead,
        ((hR p1.1 p2.1 hP.1).listRelIff p1.2 p2.2 hP.2 rest).mpr hTail⟩

@[expose] public def EqProp (p1 p2 : SemProp) : Prop :=
  (p1.holds ↔ p2.holds) ∧ ∀ c, p1.valRel c ↔ p2.valRel c

public theorem EqProp.refl (p : SemProp) : EqProp p p :=
  ⟨Iff.rfl, fun _ => Iff.rfl⟩

public theorem EqProp.symm {p1 p2 : SemProp} (h : EqProp p1 p2) :
    EqProp p2 p1 :=
  ⟨h.1.symm, fun c => (h.2 c).symm⟩

public theorem EqProp.trans {p1 p2 p3 : SemProp}
    (h12 : EqProp p1 p2) (h23 : EqProp p2 p3) : EqProp p1 p3 :=
  ⟨h12.1.trans h23.1, fun c => (h12.2 c).trans (h23.2 c)⟩

public theorem SemProp.pi_congr.{u1, u2} {prog : CProgram}
    {A1 : SemType.{u1}} {A2 : SemType.{u2}}
    {R : A1.Carrier → A2.Carrier → Prop}
    {B1 : A1.Carrier → SemProp} {B2 : A2.Carrier → SemProp}
    (hA : IsSemBij A1 A2 R)
    (hB : ∀ a1 a2, R a1 a2 → EqProp (B1 a1) (B2 a2)) :
    EqProp (SemProp.pi prog A1 B1) (SemProp.pi prog A2 B2) := by
  have hH : (∀ a1, (B1 a1).holds) ↔ (∀ a2, (B2 a2).holds) := by
    constructor
    · intro h1 a2
      obtain ⟨a1, ha⟩ := hA.surj a2
      exact (hB a1 a2 ha).1.mp (h1 a1)
    · intro h2 a1
      obtain ⟨a2, ha⟩ := hA.total a1
      exact (hB a1 a2 ha).1.mpr (h2 a2)
  refine ⟨hH, fun c => ?_⟩
  constructor
  · rintro (hF | rfl | ⟨cl, rfl, hApp⟩)
    · exact Or.inl (fun h2 => hF (hH.mpr h2))
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr ⟨cl, rfl, fun a2 cA2 hA2 => ?_⟩)
      obtain ⟨a1, ha⟩ := hA.surj a2
      have hA1 : A1.valRel cA2 a1 := (hA.valRelIff a1 a2 ha cA2).mpr hA2
      obtain ⟨cRes, hEv, hRes1⟩ := hApp a1 cA2 hA1
      exact ⟨cRes, hEv, ((hB a1 a2 ha).2 cRes).mp hRes1⟩
  · rintro (hF | rfl | ⟨cl, rfl, hApp⟩)
    · exact Or.inl (fun h1 => hF (hH.mp h1))
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr ⟨cl, rfl, fun a1 cA1 hA1 => ?_⟩)
      obtain ⟨a2, ha⟩ := hA.total a1
      have hA2 : A2.valRel cA1 a2 := (hA.valRelIff a1 a2 ha cA1).mp hA1
      obtain ⟨cRes, hEv, hRes2⟩ := hApp a2 cA1 hA2
      exact ⟨cRes, hEv, ((hB a1 a2 ha).2 cRes).mpr hRes2⟩

public theorem SemProp.and_congr {p1 p2 : SemProp}
    {q1 : (SemType.ofProp p1).Carrier → SemProp}
    {q2 : (SemType.ofProp p2).Carrier → SemProp}
    (hP : EqProp p1 p2) (hQ : ∀ x1 x2, EqProp (q1 x1) (q2 x2)) :
    EqProp (SemProp.and p1 q1) (SemProp.and p2 q2) := by
  have hH : (∃ x1 : (SemType.ofProp p1).Carrier, (q1 x1).holds) ↔
      (∃ x2 : (SemType.ofProp p2).Carrier, (q2 x2).holds) := by
    constructor
    · rintro ⟨x1, hx1⟩
      obtain ⟨c, hc⟩ := x1.down.2
      let x2 : (SemType.ofProp p2).Carrier :=
        ⟨⟨hP.1.mp x1.down.1, c, (hP.2 c).mp hc⟩⟩
      exact ⟨x2, (hQ x1 x2).1.mp hx1⟩
    · rintro ⟨x2, hx2⟩
      obtain ⟨c, hc⟩ := x2.down.2
      let x1 : (SemType.ofProp p1).Carrier :=
        ⟨⟨hP.1.mpr x2.down.1, c, (hP.2 c).mpr hc⟩⟩
      exact ⟨x1, (hQ x1 x2).1.mpr hx2⟩
  refine ⟨hH, fun c => ?_⟩
  constructor
  · rintro (hF | ⟨hR1, hQ1⟩)
    · exact Or.inl (fun h2 => hF (hH.mpr h2))
    · refine Or.inr ⟨(hP.2 c).mp hR1, fun x2 => ?_⟩
      obtain ⟨c2, hc2⟩ := x2.down.2
      let x1 : (SemType.ofProp p1).Carrier :=
        ⟨⟨hP.1.mpr x2.down.1, c2, (hP.2 c2).mpr hc2⟩⟩
      exact ((hQ x1 x2).2 c).mp (hQ1 x1)
  · rintro (hF | ⟨hR2, hQ2⟩)
    · exact Or.inl (fun h1 => hF (hH.mp h1))
    · refine Or.inr ⟨(hP.2 c).mpr hR2, fun x1 => ?_⟩
      obtain ⟨c1, hc1⟩ := x1.down.2
      let x2 : (SemType.ofProp p2).Carrier :=
        ⟨⟨hP.1.mp x1.down.1, c1, (hP.2 c1).mp hc1⟩⟩
      exact ((hQ x1 x2).2 c).mpr (hQ2 x2)

public theorem IsSemBij.refine {A1 A2 : SemType.{0}}
    {R : A1.Carrier → A2.Carrier → Prop}
    {P1 : A1.Carrier → SemProp} {P2 : A2.Carrier → SemProp}
    (hA : IsSemBij A1 A2 R)
    (hP : ∀ a1 a2, R a1 a2 → EqProp (P1 a1) (P2 a2)) :
    IsSemBij (SemType.refine A1 P1) (SemType.refine A2 P2)
      (fun x1 x2 => R x1.1 x2.1) where
  leftUnique x1 x1' x2 h1 h2 :=
    Subtype.ext (hA.leftUnique x1.1 x1'.1 x2.1 h1 h2)
  rightUnique x1 x2 x2' h1 h2 :=
    Subtype.ext (hA.rightUnique x1.1 x2.1 x2'.1 h1 h2)
  total x1 :=
    let ⟨a2, ha⟩ := hA.total x1.1
    ⟨⟨a2, (hP _ _ ha).1.mp x1.2⟩, ha⟩
  surj x2 :=
    let ⟨a1, ha⟩ := hA.surj x2.1
    ⟨⟨a1, (hP _ _ ha).1.mpr x2.2⟩, ha⟩
  valRelIff x1 x2 hx c := hA.valRelIff x1.1 x2.1 hx c
  isPropIff := hA.isPropIff

public theorem IsSemBij.refineLeft {A1 A2 : SemType.{0}}
    {R : A1.Carrier → A2.Carrier → Prop} {P1 : A1.Carrier → SemProp}
    (hA : IsSemBij A1 A2 R)
    (hP : ∀ a1 a2, R a1 a2 → EqProp (P1 a1) SemProp.propTrue) :
    IsSemBij (SemType.refine A1 P1) A2 (fun x1 x2 => R x1.1 x2) where
  leftUnique x1 x1' x2 h1 h2 :=
    Subtype.ext (hA.leftUnique x1.1 x1'.1 x2 h1 h2)
  rightUnique x1 x2 x2' h1 h2 := hA.rightUnique x1.1 x2 x2' h1 h2
  total x1 := hA.total x1.1
  surj x2 :=
    let ⟨a1, ha⟩ := hA.surj x2
    ⟨⟨a1, (hP a1 x2 ha).1.mpr trivial⟩, ha⟩
  valRelIff x1 x2 hx c := hA.valRelIff x1.1 x2 hx c
  isPropIff := hA.isPropIff

public theorem IsSemBij.refineRight {A1 A2 : SemType.{0}}
    {R : A1.Carrier → A2.Carrier → Prop} {P2 : A2.Carrier → SemProp}
    (hA : IsSemBij A1 A2 R)
    (hP : ∀ a1 a2, R a1 a2 → EqProp SemProp.propTrue (P2 a2)) :
    IsSemBij A1 (SemType.refine A2 P2) (fun x1 x2 => R x1 x2.1) where
  leftUnique x1 x1' x2 h1 h2 := hA.leftUnique x1 x1' x2.1 h1 h2
  rightUnique x1 x2 x2' h1 h2 :=
    Subtype.ext (hA.rightUnique x1 x2.1 x2'.1 h1 h2)
  total x1 :=
    let ⟨a2, ha⟩ := hA.total x1
    ⟨⟨a2, (hP x1 a2 ha).1.mp trivial⟩, ha⟩
  surj x2 := hA.surj x2.1
  valRelIff x1 x2 hx c := hA.valRelIff x1 x2.1 hx c
  isPropIff := hA.isPropIff

/-! ### Base `Space 0` / `Prop` Views -/

mutual
  public inductive BaseView0 (prog : CProgram) : SemType.{0} → Type 1 where
    | int (ty : IntType) : BaseView0 prog (SemType.int ty)
    | bool : BaseView0 prog SemType.bool
    | unit : BaseView0 prog SemType.unit
    | never : BaseView0 prog SemType.never
    | tuple (n : Nat) {T : TupleSem} (vT : TupleTail0 prog (n + 2) T) :
        BaseView0 prog (SemType.ofTuple T)
    | piP0 (p : SemProp) {B : (SemType.ofProp p).Carrier → SemType.{0}}
        (vB : ∀ a, TyView0 prog (B a)) :
        BaseView0 prog (SemType.pi prog (SemType.ofProp p) B)
    | pi00 {A : SemType.{0}} (vA : TyView0 prog A)
        {B : A.Carrier → SemType.{0}} (vB : ∀ a, TyView0 prog (B a)) :
        BaseView0 prog (SemType.pi prog A B)
    | lift0 {A : SemType.{0}} (vA : TyView0 prog A) :
        BaseView0 prog (SemType.lift.{0, 0} A)

  public inductive TupleTail0 (prog : CProgram) :
      Nat → TupleSem → Type 1 where
    | last {A : SemType.{0}} (vA : BaseView0 prog A) :
        TupleTail0 prog 1 (TupleSem.last A)
    | cons {n : Nat} {A : SemType.{0}} (vA : BaseView0 prog A)
        {R : A.Carrier → TupleSem}
        (vR : ∀ a, TupleTail0 prog (n + 1) (R a)) :
        TupleTail0 prog (n + 2) (TupleSem.cons A R)

  public inductive TyView0 (prog : CProgram) : SemType.{0} → Type 1 where
    | base {A : SemType.{0}} (v : BaseView0 prog A) : TyView0 prog A
    | refine {A : SemType.{0}} (v : BaseView0 prog A)
        (P : A.Carrier → SemProp) :
        TyView0 prog (SemType.refine A P)
end

mutual
  @[expose] public def BaseView0.propOf {prog : CProgram} :
      {A : SemType.{0}} → BaseView0 prog A → Option SemProp
    | _, .int _ => none
    | _, .bool => none
    | _, .unit => none
    | _, .never => none
    | _, .tuple _ _ => none
    | _, .lift0 _ => none
    | _, .piP0 p vB =>
      open Classical in
      if h : ∀ a, (TyView0.propOf (vB a)).isSome then
        some (SemProp.pi prog (SemType.ofProp p)
          (fun a => (TyView0.propOf (vB a)).get (h a)))
      else none
    | _, .pi00 (A := A) _ vB =>
      open Classical in
      if h : ∀ a, (TyView0.propOf (vB a)).isSome then
        some (SemProp.pi prog A (fun a => (TyView0.propOf (vB a)).get (h a)))
      else none

  @[expose] public def TyView0.propOf {prog : CProgram} :
      {A : SemType.{0}} → TyView0 prog A → Option SemProp
    | _, .base v => v.propOf
    | _, .refine (A := ABase) v P =>
      match v.propOf with
      | none => none
      | some _ => some (SemProp.refineProp ABase P)
end

mutual
  public theorem BaseView0.propOf_bij {prog : CProgram} :
      ∀ {A : SemType.{0}} (v : BaseView0 prog A) {p : SemProp},
        v.propOf = some p → IsSemBij A (SemType.ofProp p) (fun _ _ => True)
    | _, .int _, _, h => by cases h
    | _, .bool, _, h => by cases h
    | _, .unit, _, h => by cases h
    | _, .never, _, h => by cases h
    | _, .tuple _ _, _, h => by cases h
    | _, .lift0 _, _, h => by cases h
    | _, .piP0 _ vB, p, h => by
      dsimp only [BaseView0.propOf] at h
      split at h
      · rename_i hAll; cases h
        exact IsSemBij.pi_ofProp (fun a =>
          TyView0.propOf_bij (vB a) (Option.some_get (hAll a)).symm)
      · cases h
    | _, .pi00 _ vB, p, h => by
      dsimp only [BaseView0.propOf] at h
      split at h
      · rename_i hAll; cases h
        exact IsSemBij.pi_ofProp (fun a =>
          TyView0.propOf_bij (vB a) (Option.some_get (hAll a)).symm)
      · cases h

  public theorem TyView0.propOf_bij {prog : CProgram} :
      ∀ {A : SemType.{0}} (v : TyView0 prog A) {p : SemProp},
        v.propOf = some p → IsSemBij A (SemType.ofProp p) (fun _ _ => True)
    | _, .base v, _, h => BaseView0.propOf_bij v h
    | _, .refine (A := ABase) v P, _, h => by
      dsimp only [TyView0.propOf] at h
      cases hV : v.propOf with
      | none => simp [hV] at h
      | some p0 =>
        simp only [hV, Option.some.injEq] at h
        subst h
        have hBij := BaseView0.propOf_bij v hV
        exact
          { leftUnique := fun x1 x2 _ _ _ =>
              let ⟨y, hy⟩ := hBij.total x1.1
              Subtype.ext (hBij.leftUnique x1.1 x2.1 y hy trivial)
            rightUnique := fun _ y1 y2 _ _ => by
              rcases y1 with ⟨_⟩; rcases y2 with ⟨_⟩; rfl
            total := fun ⟨a, ha⟩ =>
              ⟨PLift.up ⟨⟨a, ha⟩, .trueIntro, Or.inr (Or.inl rfl)⟩, trivial⟩
            surj := fun ⟨⟨⟨a, ha⟩, _⟩⟩ => ⟨⟨a, ha⟩, trivial⟩
            valRelIff := fun ⟨a, ha⟩ _ _ c => by
              dsimp only [SemType.refine, SemType.ofProp, SemProp.refineProp]
              constructor
              · intro hA; exact Or.inr (Or.inr ⟨a, hA⟩)
              · rintro (hNo | rfl | ⟨a', hA'⟩)
                · exact False.elim (hNo ⟨a, ha⟩)
                · obtain ⟨y, hy⟩ := hBij.total a
                  exact (hBij.valRelIff a y hy .trueIntro).mpr p0.trueRel
                · obtain ⟨y, hy⟩ := hBij.total a
                  have hEq := hBij.leftUnique a' a y trivial hy
                  subst hEq; exact hA'
            isPropIff := by
              dsimp only [SemType.refine, SemType.ofProp]
              exact ⟨fun _ => trivial, fun _ => hBij.isPropIff.mpr trivial⟩ }
end

mutual
  public theorem BaseView0.isProp_iff_propOf {prog : CProgram} :
      ∀ {A : SemType.{0}} (v : BaseView0 prog A),
        A.isProp ↔ v.propOf.isSome
    | _, .int _ => by simp [SemType.int, BaseView0.propOf]
    | _, .bool => by simp [SemType.bool, BaseView0.propOf]
    | _, .unit => by simp [SemType.unit, BaseView0.propOf]
    | _, .never => by simp [SemType.never, BaseView0.propOf]
    | _, .tuple _ _ => by simp [SemType.ofTuple, BaseView0.propOf]
    | _, .lift0 _ => by simp [SemType.lift, BaseView0.propOf]
    | _, .piP0 _ vB => by
      dsimp only [SemType.pi, BaseView0.propOf]
      split
      · rename_i hAll
        simp only [Option.isSome_some, iff_true]
        intro a; exact (TyView0.isProp_iff_propOf (vB a)).mpr (hAll a)
      · rename_i hNot
        simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
        intro hAll; apply hNot
        intro a; exact (TyView0.isProp_iff_propOf (vB a)).mp (hAll a)
    | _, .pi00 _ vB => by
      dsimp only [SemType.pi, BaseView0.propOf]
      split
      · rename_i hAll
        simp only [Option.isSome_some, iff_true]
        intro a; exact (TyView0.isProp_iff_propOf (vB a)).mpr (hAll a)
      · rename_i hNot
        simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
        intro hAll; apply hNot
        intro a; exact (TyView0.isProp_iff_propOf (vB a)).mp (hAll a)

  public theorem TyView0.isProp_iff_propOf {prog : CProgram} :
      ∀ {A : SemType.{0}} (v : TyView0 prog A),
        A.isProp ↔ v.propOf.isSome
    | _, .base v => BaseView0.isProp_iff_propOf v
    | _, .refine v P => by
      dsimp only [SemType.refine, TyView0.propOf]
      cases hV : v.propOf with
      | none =>
        simpa [hV] using BaseView0.isProp_iff_propOf v
      | some _ =>
        simpa [hV] using BaseView0.isProp_iff_propOf v
end

public theorem BaseView0.not_isProp_of_propOf_none {prog : CProgram}
    {A : SemType.{0}} {v : BaseView0 prog A} (h : v.propOf = none) :
    ¬ A.isProp := by
  intro hP
  have hSome := (v.isProp_iff_propOf).mp hP
  rw [h] at hSome; cases hSome

public inductive Ty0OrP (prog : CProgram) : Type 1 where
  | prop (p : SemProp) : Ty0OrP prog
  | s0   (A : SemType.{0}) (v : TyView0 prog A) : Ty0OrP prog

public structure Space0Ty (prog : CProgram) : Type 1 where
  type : SemType.{0}
  view : TyView0 prog type

@[expose] public def Ty0OrP.toSemType {prog : CProgram} :
    Ty0OrP prog → SemType.{0}
  | .prop p => SemType.ofProp p
  | .s0 A _ => A

@[expose] public def Ty0OrP.propOf {prog : CProgram} :
    Ty0OrP prog → Option SemProp
  | .prop p => some p
  | .s0 _ v => v.propOf

public theorem Ty0OrP.propOf_bij {prog : CProgram} :
    ∀ (T : Ty0OrP prog) {p : SemProp},
      T.propOf = some p →
      IsSemBij T.toSemType (SemType.ofProp p) (fun _ _ => True)
  | .prop p, _, h => by
    simp only [Ty0OrP.propOf, Option.some.injEq] at h
    subst h
    exact (IsSemBij.refl _).congr (fun _ _ => ⟨fun _ => trivial, fun _ => by
      rename_i a b; cases a; cases b; rfl⟩)
  | .s0 _ v, _, h => TyView0.propOf_bij v h

public structure PiData0 (prog : CProgram) (T : Ty0OrP prog) : Type 1 where
  dom   : Ty0OrP prog
  cod   : dom.toSemType.Carrier → Space0Ty prog
  apply : T.toSemType.Carrier → (a : dom.toSemType.Carrier) → (cod a).1.Carrier
  bijPi : IsSemBij T.toSemType
    (SemType.pi prog dom.toSemType (fun a => (cod a).1))
    (fun f g => ∀ a, apply f a = g.val a)

public structure LiftData0 (prog : CProgram) (T : Ty0OrP prog) : Type 1 where
  inner   : Space0Ty prog
  unlift  : T.toSemType.Carrier → inner.1.Carrier
  bijLift : IsSemBij T.toSemType (SemType.lift.{0, 0} inner.1)
    (fun x y => unlift x = y.down)

@[expose] public def BaseView0.asPi {prog : CProgram} :
    {A : SemType.{0}} → (b : BaseView0 prog A) →
    Option (PiData0 prog (.s0 A (.base b)))
  | _, .piP0 p vB =>
    open Classical in
    if _h : (BaseView0.piP0 p vB).propOf.isSome then none
    else some
      { dom := .prop p
        cod := fun a => ⟨_, vB a⟩
        apply := fun f a => f.val a
        bijPi := (IsSemBij.refl _).congr (fun _f _g =>
          ⟨fun hEq _a => hEq ▸ rfl, fun hF => Subtype.ext (funext hF)⟩) }
  | _, .pi00 vA vB =>
    open Classical in
    if _h : (BaseView0.pi00 vA vB).propOf.isSome then none
    else some
      { dom := .s0 _ vA
        cod := fun a => ⟨_, vB a⟩
        apply := fun f a => f.val a
        bijPi := (IsSemBij.refl _).congr (fun _f _g =>
          ⟨fun hEq _a => hEq ▸ rfl, fun hF => Subtype.ext (funext hF)⟩) }
  | _, .int _ | _, .bool | _, .unit | _, .never | _, .tuple _ _
  | _, .lift0 _ => none

@[expose] public def BaseView0.asPiRefine {prog : CProgram} :
    {A : SemType.{0}} → (b : BaseView0 prog A) → (P : A.Carrier → SemProp) →
    Option (PiData0 prog (.s0 (SemType.refine A P) (.refine b P)))
  | _, .piP0 p vB, P =>
    open Classical in
    if h : ¬ (BaseView0.piP0 p vB).propOf.isSome ∧
        (∀ x, EqProp SemProp.propTrue (P x)) then
      some
        { dom := .prop p
          cod := fun a => ⟨_, vB a⟩
          apply := fun f a => f.1.val a
          bijPi :=
            (IsSemBij.refineLeft (IsSemBij.refl _)
              (fun _ _ hEq => hEq ▸ (h.2 _).symm)).congr (fun _f _g =>
              ⟨fun hEq _a => hEq ▸ rfl, fun hF => Subtype.ext (funext hF)⟩) }
    else none
  | _, .pi00 vA vB, P =>
    open Classical in
    if h : ¬ (BaseView0.pi00 vA vB).propOf.isSome ∧
        (∀ x, EqProp SemProp.propTrue (P x)) then
      some
        { dom := .s0 _ vA
          cod := fun a => ⟨_, vB a⟩
          apply := fun f a => f.1.val a
          bijPi :=
            (IsSemBij.refineLeft (IsSemBij.refl _)
              (fun _ _ hEq => hEq ▸ (h.2 _).symm)).congr (fun _f _g =>
              ⟨fun hEq _a => hEq ▸ rfl, fun hF => Subtype.ext (funext hF)⟩) }
    else none
  | _, .int _, _ | _, .bool, _ | _, .unit, _ | _, .never, _
  | _, .tuple _ _, _ | _, .lift0 _, _ => none

@[expose] public def BaseView0.asLift {prog : CProgram} :
    {A : SemType.{0}} → (b : BaseView0 prog A) →
    Option (LiftData0 prog (.s0 A (.base b)))
  | _, .lift0 vA => some
      { inner := ⟨_, vA⟩
        unlift := fun x => x.down
        bijLift := (IsSemBij.refl _).congr (fun _x _y =>
          ⟨fun h => h ▸ rfl, fun h => ULift.ext h⟩) }
  | _, .int _ | _, .bool | _, .unit | _, .never | _, .tuple _ _
  | _, .piP0 _ _ | _, .pi00 _ _ => none

@[expose] public def BaseView0.asLiftRefine {prog : CProgram} :
    {A : SemType.{0}} → (b : BaseView0 prog A) → (P : A.Carrier → SemProp) →
    Option (LiftData0 prog (.s0 (SemType.refine A P) (.refine b P)))
  | _, .lift0 vA, P =>
    open Classical in
    if h : ∀ x, EqProp SemProp.propTrue (P x) then
      some
        { inner := ⟨_, vA⟩
          unlift := fun x => x.1.down
          bijLift :=
            (IsSemBij.refineLeft (IsSemBij.refl _)
              (fun _ _ hEq => hEq ▸ (h _).symm)).congr (fun _x _y =>
              ⟨fun hEq => hEq ▸ rfl, fun hEq => ULift.ext hEq⟩) }
    else none
  | _, .int _, _ | _, .bool, _ | _, .unit, _ | _, .never, _
  | _, .tuple _ _, _ | _, .piP0 _ _, _ | _, .pi00 _ _, _ => none

@[expose] public def Ty0OrP.asPi {prog : CProgram} :
    (T : Ty0OrP prog) → Option (PiData0 prog T)
  | .prop _ => none
  | .s0 _ (.base b) => b.asPi
  | .s0 _ (.refine b P) => b.asPiRefine P

@[expose] public def Ty0OrP.asLift {prog : CProgram} :
    (T : Ty0OrP prog) → Option (LiftData0 prog T)
  | .prop _ => none
  | .s0 _ (.base b) => b.asLift
  | .s0 _ (.refine b P) => b.asLiftRefine P

public theorem Ty0OrP.asPi_propOf_none {prog : CProgram} :
    ∀ {T : Ty0OrP prog} {d : PiData0 prog T},
      T.asPi = some d → T.propOf = none
  | .prop _, _, h => by simp [Ty0OrP.asPi] at h
  | .s0 _ (.base (.int _)), _, h => by simp [Ty0OrP.asPi, BaseView0.asPi] at h
  | .s0 _ (.base .bool), _, h => by simp [Ty0OrP.asPi, BaseView0.asPi] at h
  | .s0 _ (.base .unit), _, h => by simp [Ty0OrP.asPi, BaseView0.asPi] at h
  | .s0 _ (.base .never), _, h => by simp [Ty0OrP.asPi, BaseView0.asPi] at h
  | .s0 _ (.base (.tuple _ _)), _, h => by
    simp [Ty0OrP.asPi, BaseView0.asPi] at h
  | .s0 _ (.base (.lift0 _)), _, h => by simp [Ty0OrP.asPi, BaseView0.asPi] at h
  | .s0 _ (.base (.piP0 p vB)), _, h => by
    dsimp only [Ty0OrP.asPi, BaseView0.asPi] at h
    split at h
    · cases h
    · rename_i hF
      cases hP : (BaseView0.piP0 p vB).propOf with
      | none => simp [Ty0OrP.propOf, TyView0.propOf, hP]
      | some _ => exact False.elim (hF (by simp [hP]))
  | .s0 _ (.base (.pi00 vA vB)), _, h => by
    dsimp only [Ty0OrP.asPi, BaseView0.asPi] at h
    split at h
    · cases h
    · rename_i hF
      cases hP : (BaseView0.pi00 vA vB).propOf with
      | none => simp [Ty0OrP.propOf, TyView0.propOf, hP]
      | some _ => exact False.elim (hF (by simp [hP]))
  | .s0 _ (.refine (.piP0 p vB) P), _, h => by
    dsimp only [Ty0OrP.asPi, BaseView0.asPiRefine] at h
    split at h
    · rename_i hCond
      cases hP : (BaseView0.piP0 p vB).propOf with
      | none => simp [Ty0OrP.propOf, TyView0.propOf, hP]
      | some _ => exact False.elim (hCond.1 (by simp [hP]))
    · cases h
  | .s0 _ (.refine (.pi00 vA vB) P), _, h => by
    dsimp only [Ty0OrP.asPi, BaseView0.asPiRefine] at h
    split at h
    · rename_i hCond
      cases hP : (BaseView0.pi00 vA vB).propOf with
      | none => simp [Ty0OrP.propOf, TyView0.propOf, hP]
      | some _ => exact False.elim (hCond.1 (by simp [hP]))
    · cases h
  | .s0 _ (.refine (.int _) _), _, h | .s0 _ (.refine .bool _), _, h
  | .s0 _ (.refine .unit _), _, h | .s0 _ (.refine .never _), _, h
  | .s0 _ (.refine (.tuple _ _) _), _, h | .s0 _ (.refine (.lift0 _) _), _, h =>
    by simp [Ty0OrP.asPi, BaseView0.asPiRefine] at h

public theorem Ty0OrP.asLift_propOf_none {prog : CProgram} :
    ∀ {T : Ty0OrP prog} {d : LiftData0 prog T},
      T.asLift = some d → T.propOf = none
  | .s0 _ (.base (.lift0 _)), _, _ => rfl
  | .s0 _ (.refine (.lift0 _) _), _, _ => rfl
  | .prop _, _, h => by simp [Ty0OrP.asLift] at h
  | .s0 _ (.base (.int _)), _, h => by
    simp [Ty0OrP.asLift, BaseView0.asLift] at h
  | .s0 _ (.base .bool), _, h => by simp [Ty0OrP.asLift, BaseView0.asLift] at h
  | .s0 _ (.base .unit), _, h => by simp [Ty0OrP.asLift, BaseView0.asLift] at h
  | .s0 _ (.base .never), _, h => by
    simp [Ty0OrP.asLift, BaseView0.asLift] at h
  | .s0 _ (.base (.tuple _ _)), _, h => by
    simp [Ty0OrP.asLift, BaseView0.asLift] at h
  | .s0 _ (.base (.piP0 _ _)), _, h => by
    simp [Ty0OrP.asLift, BaseView0.asLift] at h
  | .s0 _ (.base (.pi00 _ _)), _, h => by
    simp [Ty0OrP.asLift, BaseView0.asLift] at h
  | .s0 _ (.refine (.int _) _), _, h => by
    simp [Ty0OrP.asLift, BaseView0.asLiftRefine] at h
  | .s0 _ (.refine .bool _), _, h => by
    simp [Ty0OrP.asLift, BaseView0.asLiftRefine] at h
  | .s0 _ (.refine .unit _), _, h => by
    simp [Ty0OrP.asLift, BaseView0.asLiftRefine] at h
  | .s0 _ (.refine .never _), _, h => by
    simp [Ty0OrP.asLift, BaseView0.asLiftRefine] at h
  | .s0 _ (.refine (.tuple _ _) _), _, h => by
    simp [Ty0OrP.asLift, BaseView0.asLiftRefine] at h
  | .s0 _ (.refine (.piP0 _ _) _), _, h => by
    simp [Ty0OrP.asLift, BaseView0.asLiftRefine] at h
  | .s0 _ (.refine (.pi00 _ _) _), _, h => by
    simp [Ty0OrP.asLift, BaseView0.asLiftRefine] at h

public theorem Ty0OrP.asLift_asPi_none {prog : CProgram} :
    ∀ {T : Ty0OrP prog} {d : LiftData0 prog T},
      T.asLift = some d → T.asPi = none
  | .s0 _ (.base (.lift0 _)), _, _ => rfl
  | .s0 _ (.refine (.lift0 _) _), _, _ => rfl
  | .prop _, _, h => by simp [Ty0OrP.asLift] at h
  | .s0 _ (.base (.int _)), _, h => by
    simp [Ty0OrP.asLift, BaseView0.asLift] at h
  | .s0 _ (.base .bool), _, h => by simp [Ty0OrP.asLift, BaseView0.asLift] at h
  | .s0 _ (.base .unit), _, h => by simp [Ty0OrP.asLift, BaseView0.asLift] at h
  | .s0 _ (.base .never), _, h => by
    simp [Ty0OrP.asLift, BaseView0.asLift] at h
  | .s0 _ (.base (.tuple _ _)), _, h => by
    simp [Ty0OrP.asLift, BaseView0.asLift] at h
  | .s0 _ (.base (.piP0 _ _)), _, h => by
    simp [Ty0OrP.asLift, BaseView0.asLift] at h
  | .s0 _ (.base (.pi00 _ _)), _, h => by
    simp [Ty0OrP.asLift, BaseView0.asLift] at h
  | .s0 _ (.refine (.int _) _), _, h => by
    simp [Ty0OrP.asLift, BaseView0.asLiftRefine] at h
  | .s0 _ (.refine .bool _), _, h => by
    simp [Ty0OrP.asLift, BaseView0.asLiftRefine] at h
  | .s0 _ (.refine .unit _), _, h => by
    simp [Ty0OrP.asLift, BaseView0.asLiftRefine] at h
  | .s0 _ (.refine .never _), _, h => by
    simp [Ty0OrP.asLift, BaseView0.asLiftRefine] at h
  | .s0 _ (.refine (.tuple _ _) _), _, h => by
    simp [Ty0OrP.asLift, BaseView0.asLiftRefine] at h
  | .s0 _ (.refine (.piP0 _ _) _), _, h => by
    simp [Ty0OrP.asLift, BaseView0.asLiftRefine] at h
  | .s0 _ (.refine (.pi00 _ _) _), _, h => by
    simp [Ty0OrP.asLift, BaseView0.asLiftRefine] at h

/-! ### Recursive Type Equality (`BaseEq0` / `TailEq0` / `Eq0`) and Value
    Equality (`BaseValEq0` / `TailValEq0` / `ValEq0`) -/

mutual
  @[expose] public def BaseEq0 {prog : CProgram} :
      {A1 A2 : SemType.{0}} →
      BaseView0 prog A1 → BaseView0 prog A2 → Prop
    | _, _, .int t1, v2 =>
      match v2 with | .int t2 => t1 = t2 | _ => False
    | _, _, .bool, v2 =>
      match v2 with | .bool => True | _ => False
    | _, _, .unit, v2 =>
      match v2 with | .unit => True | _ => False
    | _, _, .never, v2 =>
      match v2 with | .never => True | _ => False
    | _, _, .tuple _ vT1, v2 =>
      match v2 with | .tuple _ vT2 => TailEq0 vT1 vT2 | _ => False
    | _, _, .piP0 p1 vB1, v2 =>
      match v2 with
      | .piP0 p2 vB2 => EqProp p1 p2 ∧ ∀ a1 a2, Eq0 (vB1 a1) (vB2 a2)
      | .pi00 vA2 vB2 =>
        (match vA2.propOf with | some p2 => EqProp p1 p2 | none => False) ∧
          ∀ a1 a2, vA2.propOf.isSome → Eq0 (vB1 a1) (vB2 a2)
      | _ => False
    | _, _, .pi00 vA1 vB1, v2 =>
      match v2 with
      | .piP0 p2 vB2 =>
        (match vA1.propOf with | some p1 => EqProp p1 p2 | none => False) ∧
          ∀ a1 a2, vA1.propOf.isSome → Eq0 (vB1 a1) (vB2 a2)
      | .pi00 vA2 vB2 =>
        Eq0 vA1 vA2 ∧ ∀ a1 a2, ValEq0 vA1 vA2 a1 a2 → Eq0 (vB1 a1) (vB2 a2)
      | _ => False
    | _, _, .lift0 vA1, v2 =>
      match v2 with | .lift0 vA2 => Eq0 vA1 vA2 | _ => False

  @[expose] public def TailEq0 {prog : CProgram} :
      {n1 n2 : Nat} → {T1 T2 : TupleSem} →
      TupleTail0 prog n1 T1 → TupleTail0 prog n2 T2 → Prop
    | _, _, _, _, .last vA1, v2 =>
      match v2 with | .last vA2 => BaseEq0 vA1 vA2 | _ => False
    | _, _, _, _, .cons vA1 vR1, v2 =>
      match v2 with
      | .cons vA2 vR2 =>
        BaseEq0 vA1 vA2 ∧
          ∀ a1 a2, BaseValEq0 vA1 vA2 a1 a2 → TailEq0 (vR1 a1) (vR2 a2)
      | _ => False

  @[expose] public def Eq0 {prog : CProgram} :
      {A1 A2 : SemType.{0}} → TyView0 prog A1 → TyView0 prog A2 → Prop
    | _, _, .base b1, .base b2 =>
      match b1.propOf, b2.propOf with
      | some p1, some p2 => EqProp p1 p2
      | some _, none => False
      | none, some _ => False
      | none, none => BaseEq0 b1 b2
    | _, _, .base b1, .refine (A := A2) b2 P2 =>
      match b1.propOf, b2.propOf with
      | some p1, some _ => EqProp p1 (SemProp.refineProp A2 P2)
      | none, none =>
        BaseEq0 b1 b2 ∧
          ∀ x1 x2, BaseValEq0 b1 b2 x1 x2 → EqProp SemProp.propTrue (P2 x2)
      | _, _ => False
    | _, _, .refine (A := A1) b1 P1, .base b2 =>
      match b1.propOf, b2.propOf with
      | some _, some p2 => EqProp (SemProp.refineProp A1 P1) p2
      | none, none =>
        BaseEq0 b1 b2 ∧
          ∀ x1 x2, BaseValEq0 b1 b2 x1 x2 → EqProp (P1 x1) SemProp.propTrue
      | _, _ => False
    | _, _, .refine (A := A1) b1 P1, .refine (A := A2) b2 P2 =>
      match b1.propOf, b2.propOf with
      | some _, some _ =>
        EqProp (SemProp.refineProp A1 P1) (SemProp.refineProp A2 P2)
      | none, none =>
        BaseEq0 b1 b2 ∧
          ∀ x1 x2, BaseValEq0 b1 b2 x1 x2 → EqProp (P1 x1) (P2 x2)
      | _, _ => False

  @[expose] public def BaseValEq0 {prog : CProgram} :
      {A1 A2 : SemType.{0}} →
      (v1 : BaseView0 prog A1) → (v2 : BaseView0 prog A2) →
      A1.Carrier → A2.Carrier → Prop
    | _, _, .int t1, v2, w1, w2 =>
      match v2, w2 with
      | .int t2, w2 => ∃ h : t1 = t2, (h ▸ w1) = w2
      | _, _ => False
    | _, _, .bool, v2, b1, b2 =>
      match v2, b2 with | .bool, b2 => b1 = b2 | _, _ => False
    | _, _, .unit, v2, _, _ =>
      match v2 with | .unit => True | _ => False
    | _, _, .never, v2, x1, _ =>
      match v2 with | .never => PEmpty.elim x1 | _ => False
    | _, _, .tuple _ vT1, v2, x1, x2 =>
      match v2, x2 with
      | .tuple _ vT2, x2 => TailValEq0 vT1 vT2 x1 x2
      | _, _ => False
    | _, _, .piP0 _ vB1, v2, f1, f2 =>
      match v2, f2 with
      | .piP0 _ vB2, f2 =>
        ∀ a1 a2, ValEq0 (vB1 a1) (vB2 a2) (f1.val a1) (f2.val a2)
      | .pi00 vA2 vB2, f2 =>
        ∀ a1 a2, vA2.propOf.isSome →
          ValEq0 (vB1 a1) (vB2 a2) (f1.val a1) (f2.val a2)
      | _, _ => False
    | _, _, .pi00 vA1 vB1, v2, f1, f2 =>
      match v2, f2 with
      | .piP0 _ vB2, f2 =>
        ∀ a1 a2, vA1.propOf.isSome →
          ValEq0 (vB1 a1) (vB2 a2) (f1.val a1) (f2.val a2)
      | .pi00 vA2 vB2, f2 =>
        ∀ a1 a2, ValEq0 vA1 vA2 a1 a2 →
          ValEq0 (vB1 a1) (vB2 a2) (f1.val a1) (f2.val a2)
      | _, _ => False
    | _, _, .lift0 vA1, v2, x1, x2 =>
      match v2, x2 with
      | .lift0 vA2, x2 => ValEq0 vA1 vA2 x1.down x2.down
      | _, _ => False

  @[expose] public def TailValEq0 {prog : CProgram} :
      {n1 n2 : Nat} → {T1 T2 : TupleSem} →
      (v1 : TupleTail0 prog n1 T1) → (v2 : TupleTail0 prog n2 T2) →
      T1.Carrier → T2.Carrier → Prop
    | _, _, _, _, .last vA1, v2, x1, x2 =>
      match v2, x2 with
      | .last vA2, x2 => BaseValEq0 vA1 vA2 x1 x2
      | _, _ => False
    | _, _, _, _, .cons vA1 vR1, v2, p1, p2 =>
      match v2, p2 with
      | .cons vA2 vR2, p2 =>
        BaseValEq0 vA1 vA2 p1.1 p2.1 ∧
          TailValEq0 (vR1 p1.1) (vR2 p2.1) p1.2 p2.2
      | _, _ => False

  @[expose] public def ValEq0 {prog : CProgram} :
      {A1 A2 : SemType.{0}} →
      (v1 : TyView0 prog A1) → (v2 : TyView0 prog A2) →
      A1.Carrier → A2.Carrier → Prop
    | _, _, .base b1, .base b2, y1, y2 =>
      match b1.propOf, b2.propOf with
      | some _, some _ => True
      | some _, none => False
      | none, some _ => False
      | none, none => BaseValEq0 b1 b2 y1 y2
    | _, _, .base b1, .refine b2 _, y1, y2 =>
      match b1.propOf, b2.propOf with
      | some _, some _ => True
      | none, none => BaseValEq0 b1 b2 y1 y2.1
      | _, _ => False
    | _, _, .refine b1 _, .base b2, y1, y2 =>
      match b1.propOf, b2.propOf with
      | some _, some _ => True
      | none, none => BaseValEq0 b1 b2 y1.1 y2
      | _, _ => False
    | _, _, .refine b1 _, .refine b2 _, y1, y2 =>
      match b1.propOf, b2.propOf with
      | some _, some _ => True
      | none, none => BaseValEq0 b1 b2 y1.1 y2.1
      | _, _ => False
end

@[expose] public def Eq0P {prog : CProgram} :
    Ty0OrP prog → Ty0OrP prog → Prop
  | .prop p1, .prop p2 => EqProp p1 p2
  | .prop p1, .s0 _ v2 =>
    match v2.propOf with
    | some p2 => EqProp p1 p2
    | none => False
  | .s0 _ v1, .prop p2 =>
    match v1.propOf with
    | some p1 => EqProp p1 p2
    | none => False
  | .s0 _ v1, .s0 _ v2 => Eq0 v1 v2

@[expose] public def ValEq0P {prog : CProgram} :
    (T1 T2 : Ty0OrP prog) →
    T1.toSemType.Carrier → T2.toSemType.Carrier → Prop
  | .prop _, .prop _, _, _ => True
  | .prop _, .s0 _ v2, _, _ => v2.propOf.isSome
  | .s0 _ v1, .prop _, _, _ => v1.propOf.isSome
  | .s0 _ v1, .s0 _ v2, y1, y2 => ValEq0 v1 v2 y1 y2

/-! ### Equivalence Properties of `BaseEq0`, `TailEq0`, `Eq0` -/

public structure PropsBase0 {prog : CProgram} {A1 : SemType.{0}}
    (v1 : BaseView0 prog A1) : Type 1 where
  refl  : BaseEq0 v1 v1
  reflV : ∀ x, BaseValEq0 v1 v1 x x
  symm  : ∀ {A2} (v2 : BaseView0 prog A2), BaseEq0 v1 v2 → BaseEq0 v2 v1
  trans : ∀ {A2 A3} (v2 : BaseView0 prog A2) (v3 : BaseView0 prog A3),
    BaseEq0 v1 v2 → BaseEq0 v2 v3 → BaseEq0 v1 v3
  bij   : ∀ {A2} (v2 : BaseView0 prog A2),
    BaseEq0 v1 v2 → IsSemBij A1 A2 (BaseValEq0 v1 v2)
  symmV : ∀ {A2} (v2 : BaseView0 prog A2), BaseEq0 v1 v2 →
    ∀ x1 x2, BaseValEq0 v1 v2 x1 x2 ↔ BaseValEq0 v2 v1 x2 x1
  transV : ∀ {A2 A3} (v2 : BaseView0 prog A2) (v3 : BaseView0 prog A3),
    BaseEq0 v1 v2 → BaseEq0 v2 v3 → ∀ x1 x2 x3,
      BaseValEq0 v1 v2 x1 x2 → BaseValEq0 v2 v3 x2 x3 → BaseValEq0 v1 v3 x1 x3
  triV : ∀ {A2 A3} (v2 : BaseView0 prog A2) (v3 : BaseView0 prog A3),
    BaseEq0 v1 v2 → BaseEq0 v2 v3 → ∀ x1 x2 x3,
      BaseValEq0 v1 v2 x1 x2 → BaseValEq0 v1 v3 x1 x3 → BaseValEq0 v2 v3 x2 x3

public structure PropsTail0 {prog : CProgram} {n1 : Nat} {T1 : TupleSem}
    (v1 : TupleTail0 prog n1 T1) : Type 1 where
  refl  : TailEq0 v1 v1
  reflV : ∀ x, TailValEq0 v1 v1 x x
  symm  : ∀ {n2} {T2} (v2 : TupleTail0 prog n2 T2),
    TailEq0 v1 v2 → TailEq0 v2 v1
  trans : ∀ {n2 n3} {T2 T3} (v2 : TupleTail0 prog n2 T2)
    (v3 : TupleTail0 prog n3 T3),
    TailEq0 v1 v2 → TailEq0 v2 v3 → TailEq0 v1 v3
  bij   : ∀ {n2} {T2} (v2 : TupleTail0 prog n2 T2),
    TailEq0 v1 v2 → IsTupleBij T1 T2 (TailValEq0 v1 v2)
  symmV : ∀ {n2} {T2} (v2 : TupleTail0 prog n2 T2), TailEq0 v1 v2 →
    ∀ x1 x2, TailValEq0 v1 v2 x1 x2 ↔ TailValEq0 v2 v1 x2 x1
  transV : ∀ {n2 n3} {T2 T3} (v2 : TupleTail0 prog n2 T2)
    (v3 : TupleTail0 prog n3 T3),
    TailEq0 v1 v2 → TailEq0 v2 v3 → ∀ x1 x2 x3,
      TailValEq0 v1 v2 x1 x2 → TailValEq0 v2 v3 x2 x3 → TailValEq0 v1 v3 x1 x3
  triV : ∀ {n2 n3} {T2 T3} (v2 : TupleTail0 prog n2 T2)
    (v3 : TupleTail0 prog n3 T3),
    TailEq0 v1 v2 → TailEq0 v2 v3 → ∀ x1 x2 x3,
      TailValEq0 v1 v2 x1 x2 → TailValEq0 v1 v3 x1 x3 → TailValEq0 v2 v3 x2 x3

public structure Props0 {prog : CProgram} {A1 : SemType.{0}}
    (v1 : TyView0 prog A1) : Type 1 where
  refl  : Eq0 v1 v1
  reflV : ∀ x, ValEq0 v1 v1 x x
  symm  : ∀ {A2} (v2 : TyView0 prog A2), Eq0 v1 v2 → Eq0 v2 v1
  trans : ∀ {A2 A3} (v2 : TyView0 prog A2) (v3 : TyView0 prog A3),
    Eq0 v1 v2 → Eq0 v2 v3 → Eq0 v1 v3
  bij   : ∀ {A2} (v2 : TyView0 prog A2),
    Eq0 v1 v2 → IsSemBij A1 A2 (ValEq0 v1 v2)
  symmV : ∀ {A2} (v2 : TyView0 prog A2), Eq0 v1 v2 →
    ∀ x1 x2, ValEq0 v1 v2 x1 x2 ↔ ValEq0 v2 v1 x2 x1
  transV : ∀ {A2 A3} (v2 : TyView0 prog A2) (v3 : TyView0 prog A3),
    Eq0 v1 v2 → Eq0 v2 v3 → ∀ x1 x2 x3,
      ValEq0 v1 v2 x1 x2 → ValEq0 v2 v3 x2 x3 → ValEq0 v1 v3 x1 x3
  triV : ∀ {A2 A3} (v2 : TyView0 prog A2) (v3 : TyView0 prog A3),
    Eq0 v1 v2 → Eq0 v2 v3 → ∀ x1 x2 x3,
      ValEq0 v1 v2 x1 x2 → ValEq0 v1 v3 x1 x3 → ValEq0 v2 v3 x2 x3

public structure Props0P {prog : CProgram} (T1 : Ty0OrP prog) : Type 1 where
  refl  : Eq0P T1 T1
  reflV : ∀ x, ValEq0P T1 T1 x x
  symm  : ∀ T2, Eq0P T1 T2 → Eq0P T2 T1
  trans : ∀ T2 T3, Eq0P T1 T2 → Eq0P T2 T3 → Eq0P T1 T3
  bij   : ∀ T2, Eq0P T1 T2 → IsSemBij T1.toSemType T2.toSemType (ValEq0P T1 T2)
  symmV : ∀ T2, Eq0P T1 T2 → ∀ x1 x2, ValEq0P T1 T2 x1 x2 ↔ ValEq0P T2 T1 x2 x1
  transV : ∀ T2 T3, Eq0P T1 T2 → Eq0P T2 T3 → ∀ x1 x2 x3,
    ValEq0P T1 T2 x1 x2 → ValEq0P T2 T3 x2 x3 → ValEq0P T1 T3 x1 x3
  triV : ∀ T2 T3, Eq0P T1 T2 → Eq0P T2 T3 → ∀ x1 x2 x3,
    ValEq0P T1 T2 x1 x2 → ValEq0P T1 T3 x1 x3 → ValEq0P T2 T3 x2 x3

@[expose] public def TyView0.baseType {prog : CProgram} :
    {A : SemType.{0}} → TyView0 prog A → SemType.{0}
  | A, .base _ => A
  | _, .refine (A := ABase) _ _ => ABase

@[expose] public def TyView0.baseView {prog : CProgram} :
    {A : SemType.{0}} → (v : TyView0 prog A) → BaseView0 prog v.baseType
  | _, .base v => v
  | _, .refine v _ => v

@[expose] public def TyView0.predFn {prog : CProgram} :
    {A : SemType.{0}} → (v : TyView0 prog A) → v.baseType.Carrier → SemProp
  | _, .base _ => fun _ => SemProp.propTrue
  | _, .refine _ P => P

@[expose] public def TyView0.unrefineFn {prog : CProgram} :
    {A : SemType.{0}} → (v : TyView0 prog A) → A.Carrier → v.baseType.Carrier
  | _, .base _ => id
  | _, .refine _ _ => Subtype.val

public theorem eq0_nonProp_iff {prog : CProgram} :
    ∀ {A1 A2 : SemType.{0}} (v1 : TyView0 prog A1) (v2 : TyView0 prog A2),
      v1.propOf = none → v2.propOf = none →
      (Eq0 v1 v2 ↔
        BaseEq0 v1.baseView v2.baseView ∧
        ∀ x1 x2, BaseValEq0 v1.baseView v2.baseView x1 x2 →
          EqProp (v1.predFn x1) (v2.predFn x2))
  | _, _, .base b1, .base b2, h1, h2 => by
    simp only [TyView0.propOf] at h1 h2
    simp [Eq0, h1, h2, TyView0.baseView, TyView0.predFn]
    exact ⟨fun hB => ⟨hB, fun _ _ _ => EqProp.refl _⟩, fun ⟨hB, _⟩ => hB⟩
  | _, _, .base b1, .refine b2 P2, h1, h2 => by
    simp only [TyView0.propOf] at h1 h2
    cases h2' : b2.propOf <;> simp [h2'] at h2
    simp [Eq0, h1, h2', TyView0.baseView, TyView0.predFn]; exact Iff.rfl
  | _, _, .refine b1 P1, .base b2, h1, h2 => by
    simp only [TyView0.propOf] at h1 h2
    cases h1' : b1.propOf <;> simp [h1'] at h1
    simp [Eq0, h1', h2, TyView0.baseView, TyView0.predFn]; exact Iff.rfl
  | _, _, .refine b1 P1, .refine b2 P2, h1, h2 => by
    simp only [TyView0.propOf] at h1 h2
    cases h1' : b1.propOf <;> simp [h1'] at h1
    cases h2' : b2.propOf <;> simp [h2'] at h2
    simp [Eq0, h1', h2', TyView0.baseView, TyView0.predFn]; exact Iff.rfl

public theorem valEq0_nonProp_iff {prog : CProgram} :
    ∀ {A1 A2 : SemType.{0}} (v1 : TyView0 prog A1) (v2 : TyView0 prog A2)
      (y1 : A1.Carrier) (y2 : A2.Carrier),
      v1.propOf = none → v2.propOf = none →
      (ValEq0 v1 v2 y1 y2 ↔
        BaseValEq0 v1.baseView v2.baseView
          (v1.unrefineFn y1) (v2.unrefineFn y2))
  | _, _, .base b1, .base b2, _, _, h1, h2 => by
    simp only [TyView0.propOf] at h1 h2
    simp [ValEq0, h1, h2, TyView0.baseView, TyView0.unrefineFn]; exact Iff.rfl
  | _, _, .base b1, .refine b2 _, _, _, h1, h2 => by
    simp only [TyView0.propOf] at h1 h2
    cases h2' : b2.propOf <;> simp [h2'] at h2
    simp [ValEq0, h1, h2', TyView0.baseView, TyView0.unrefineFn]; exact Iff.rfl
  | _, _, .refine b1 _, .base b2, _, _, h1, h2 => by
    simp only [TyView0.propOf] at h1 h2
    cases h1' : b1.propOf <;> simp [h1'] at h1
    simp [ValEq0, h1', h2, TyView0.baseView, TyView0.unrefineFn]; exact Iff.rfl
  | _, _, .refine b1 _, .refine b2 _, _, _, h1, h2 => by
    simp only [TyView0.propOf] at h1 h2
    cases h1' : b1.propOf <;> simp [h1'] at h1
    cases h2' : b2.propOf <;> simp [h2'] at h2
    simp [ValEq0, h1', h2', TyView0.baseView, TyView0.unrefineFn]; exact Iff.rfl

public theorem eq0_propOf_none_right {prog : CProgram} {A1 A2 : SemType.{0}}
    {v1 : TyView0 prog A1} {v2 : TyView0 prog A2}
    (h1 : v1.propOf = none) (h : Eq0 v1 v2) : v2.propOf = none := by
  cases v1 with
  | base b1 =>
    simp only [TyView0.propOf] at h1
    cases v2 with
    | base b2 =>
      simp only [Eq0, h1] at h
      cases h2 : b2.propOf with
      | some _ => simp [h2] at h
      | none => exact h2
    | refine b2 _ =>
      simp only [Eq0, h1] at h
      cases h2 : b2.propOf with
      | some _ => simp [h2] at h
      | none => simp [TyView0.propOf, h2]
  | refine b1 _ =>
    simp only [TyView0.propOf] at h1
    cases h1' : b1.propOf with
    | some _ => simp [h1'] at h1
    | none =>
      cases v2 with
      | base b2 =>
        simp only [Eq0, h1'] at h
        cases h2 : b2.propOf with
        | some _ => simp [h2] at h
        | none => exact h2
      | refine b2 _ =>
        simp only [Eq0, h1'] at h
        cases h2 : b2.propOf with
        | some _ => simp [h2] at h
        | none => simp [TyView0.propOf, h2]

public theorem eq0_propOf_none_left {prog : CProgram} {A1 A2 : SemType.{0}}
    {v1 : TyView0 prog A1} {v2 : TyView0 prog A2}
    (h2 : v2.propOf = none) (h : Eq0 v1 v2) : v1.propOf = none := by
  cases v2 with
  | base b2 =>
    simp only [TyView0.propOf] at h2
    cases v1 with
    | base b1 =>
      simp only [Eq0, h2] at h
      cases h1 : b1.propOf with
      | some _ => simp [h1] at h
      | none => exact h1
    | refine b1 _ =>
      simp only [Eq0, h2] at h
      cases h1 : b1.propOf with
      | some _ => simp [h1] at h
      | none => simp [TyView0.propOf, h1]
  | refine b2 _ =>
    simp only [TyView0.propOf] at h2
    cases h2' : b2.propOf with
    | some _ => simp [h2'] at h2
    | none =>
      cases v1 with
      | base b1 =>
        simp only [Eq0, h2'] at h
        cases h1 : b1.propOf with
        | some _ => simp [h1] at h
        | none => exact h1
      | refine b1 _ =>
        simp only [Eq0, h2'] at h
        cases h1 : b1.propOf with
        | some _ => simp [h1] at h
        | none => simp [TyView0.propOf, h1]

public theorem eqProp_of_eq0_propOf {prog : CProgram} {A1 A2 : SemType.{0}}
    {v1 : TyView0 prog A1} {v2 : TyView0 prog A2} {p1 p2 : SemProp}
    (h1 : v1.propOf = some p1) (h2 : v2.propOf = some p2)
    (h : Eq0 v1 v2) : EqProp p1 p2 := by
  cases v1 with
  | base b1 =>
    simp only [TyView0.propOf] at h1
    cases v2 with
    | base b2 =>
      simp only [TyView0.propOf] at h2
      simpa [Eq0, h1, h2] using h
    | refine b2 P2 =>
      simp only [TyView0.propOf] at h2
      cases h2' : b2.propOf with
      | none => simp [h2'] at h2
      | some _ =>
        simp only [h2', Option.some.injEq] at h2; subst h2
        simpa [Eq0, h1, h2'] using h
  | refine b1 P1 =>
    simp only [TyView0.propOf] at h1
    cases h1' : b1.propOf with
    | none => simp [h1'] at h1
    | some _ =>
      simp only [h1', Option.some.injEq] at h1; subst h1
      cases v2 with
      | base b2 =>
        simp only [TyView0.propOf] at h2
        simpa [Eq0, h1', h2] using h
      | refine b2 P2 =>
        simp only [TyView0.propOf] at h2
        cases h2' : b2.propOf with
        | none => simp [h2'] at h2
        | some _ =>
          simp only [h2', Option.some.injEq] at h2; subst h2
          simpa [Eq0, h1', h2'] using h

private theorem eq0_of_propOf_some {prog : CProgram} {A1 A2 : SemType.{0}}
    {v1 : TyView0 prog A1} {v2 : TyView0 prog A2} {p1 p2 : SemProp}
    (h1 : v1.propOf = some p1) (h2 : v2.propOf = some p2)
    (h : EqProp p1 p2) : Eq0 v1 v2 := by
  cases v1 with
  | base b1 =>
    simp only [TyView0.propOf] at h1
    cases v2 with
    | base b2 =>
      simp only [TyView0.propOf] at h2
      simpa [Eq0, h1, h2] using h
    | refine b2 P2 =>
      simp only [TyView0.propOf] at h2
      cases h2' : b2.propOf with
      | none => simp [h2'] at h2
      | some _ =>
        simp only [h2', Option.some.injEq] at h2; subst h2
        simpa [Eq0, h1, h2'] using h
  | refine b1 P1 =>
    simp only [TyView0.propOf] at h1
    cases h1' : b1.propOf with
    | none => simp [h1'] at h1
    | some _ =>
      simp only [h1', Option.some.injEq] at h1; subst h1
      cases v2 with
      | base b2 =>
        simp only [TyView0.propOf] at h2
        simpa [Eq0, h1', h2] using h
      | refine b2 P2 =>
        simp only [TyView0.propOf] at h2
        cases h2' : b2.propOf with
        | none => simp [h2'] at h2
        | some _ =>
          simp only [h2', Option.some.injEq] at h2; subst h2
          simpa [Eq0, h1', h2'] using h

private theorem valEq0_of_propOf_some {prog : CProgram} {A1 A2 : SemType.{0}}
    {v1 : TyView0 prog A1} {v2 : TyView0 prog A2} {p1 p2 : SemProp}
    (h1 : v1.propOf = some p1) (h2 : v2.propOf = some p2)
    (x1 : A1.Carrier) (x2 : A2.Carrier) : ValEq0 v1 v2 x1 x2 := by
  cases v1 with
  | base b1 =>
    simp only [TyView0.propOf] at h1
    cases v2 with
    | base b2 =>
      simp only [TyView0.propOf] at h2; simp [ValEq0, h1, h2]
    | refine b2 P2 =>
      simp only [TyView0.propOf] at h2
      cases h2' : b2.propOf with
      | none => simp [h2'] at h2
      | some _ => simp [ValEq0, h1, h2']
  | refine b1 P1 =>
    simp only [TyView0.propOf] at h1
    cases h1' : b1.propOf with
    | none => simp [h1'] at h1
    | some _ =>
      cases v2 with
      | base b2 =>
        simp only [TyView0.propOf] at h2; simp [ValEq0, h1', h2]
      | refine b2 P2 =>
        simp only [TyView0.propOf] at h2
        cases h2' : b2.propOf with
        | none => simp [h2'] at h2
        | some _ => simp [ValEq0, h1', h2']

private def props0OfBase {prog : CProgram} {A1 : SemType.{0}}
    (v1 : TyView0 prog A1) (ihB : PropsBase0 v1.baseView) : Props0 v1 where
  refl := by
    cases h1 : v1.propOf with
    | some p1 => exact eq0_of_propOf_some h1 h1 (EqProp.refl p1)
    | none =>
      refine (eq0_nonProp_iff v1 v1 h1 h1).mpr ⟨ihB.refl, fun x1 x2 hx => ?_⟩
      have hEq := (ihB.bij _ ihB.refl).leftUnique x1 x2 x2 hx (ihB.reflV x2)
      subst hEq; exact EqProp.refl _
  reflV x := by
    cases h1 : v1.propOf with
    | some p1 => exact valEq0_of_propOf_some h1 h1 x x
    | none =>
      exact (valEq0_nonProp_iff v1 v1 x x h1 h1).mpr
        (ihB.reflV (v1.unrefineFn x))
  symm := by
    intro _ v2 h
    cases h1 : v1.propOf with
    | some p1 =>
      have hNe : ¬ v2.propOf = none := fun h2 =>
        by have := eq0_propOf_none_left h2 h; simp [h1] at this
      obtain ⟨p2, h2⟩ := Option.ne_none_iff_exists'.mp hNe
      exact eq0_of_propOf_some h2 h1 (eqProp_of_eq0_propOf h1 h2 h).symm
    | none =>
      have h2 := eq0_propOf_none_right h1 h
      obtain ⟨hB, hP⟩ := (eq0_nonProp_iff v1 v2 h1 h2).mp h
      refine (eq0_nonProp_iff v2 v1 h2 h1).mpr
        ⟨ihB.symm _ hB, fun x2 x1 hx => ?_⟩
      exact (hP x1 x2 ((ihB.symmV _ hB x1 x2).mpr hx)).symm
  trans := by
    intro _ _ v2 v3 h12 h23
    cases h1 : v1.propOf with
    | some p1 =>
      have hNe2 : ¬ v2.propOf = none := fun h2 =>
        by have := eq0_propOf_none_left h2 h12; simp [h1] at this
      obtain ⟨p2, h2⟩ := Option.ne_none_iff_exists'.mp hNe2
      have hNe3 : ¬ v3.propOf = none := fun h3 =>
        by have := eq0_propOf_none_left h3 h23; simp [h2] at this
      obtain ⟨p3, h3⟩ := Option.ne_none_iff_exists'.mp hNe3
      exact eq0_of_propOf_some h1 h3
        ((eqProp_of_eq0_propOf h1 h2 h12).trans
          (eqProp_of_eq0_propOf h2 h3 h23))
    | none =>
      have h2 := eq0_propOf_none_right h1 h12
      have h3 := eq0_propOf_none_right h2 h23
      obtain ⟨hB12, hP12⟩ := (eq0_nonProp_iff v1 v2 h1 h2).mp h12
      obtain ⟨hB23, hP23⟩ := (eq0_nonProp_iff v2 v3 h2 h3).mp h23
      refine (eq0_nonProp_iff v1 v3 h1 h3).mpr
        ⟨ihB.trans _ _ hB12 hB23, fun x1 x3 h13 => ?_⟩
      obtain ⟨x2, hx12⟩ := (ihB.bij _ hB12).total x1
      have hx23 := ihB.triV _ _ hB12 hB23 x1 x2 x3 hx12 h13
      exact (hP12 x1 x2 hx12).trans (hP23 x2 x3 hx23)
  bij := by
    intro _ v2 h
    cases h1 : v1.propOf with
    | some p1 =>
      have hNe2 : ¬ v2.propOf = none := fun h2 =>
        by have := eq0_propOf_none_left h2 h; simp [h1] at this
      obtain ⟨p2, h2⟩ := Option.ne_none_iff_exists'.mp hNe2
      have hProp := eqProp_of_eq0_propOf h1 h2 h
      have hVal : ValEq0 v1 v2 = (fun _ _ => True) := by
        funext x1 x2; exact propext ⟨fun _ => trivial,
          fun _ => valEq0_of_propOf_some h1 h2 x1 x2⟩
      rw [hVal]
      exact IsSemBij.ofPropBij (v1.propOf_bij h1) (v2.propOf_bij h2)
        hProp.1 hProp.2
    | none =>
      have h2 := eq0_propOf_none_right h1 h
      obtain ⟨hB, hP⟩ := (eq0_nonProp_iff v1 v2 h1 h2).mp h
      have hBijB := ihB.bij _ hB
      have hVal : ValEq0 v1 v2 = (fun x1 x2 =>
          BaseValEq0 v1.baseView v2.baseView
            (v1.unrefineFn x1) (v2.unrefineFn x2)) := by
        funext x1 x2; exact propext (valEq0_nonProp_iff v1 v2 x1 x2 h1 h2)
      rw [hVal]
      cases v1 with
      | base _ =>
        cases v2 with
        | base _ => exact hBijB
        | refine _ _ => exact IsSemBij.refineRight hBijB hP
      | refine _ _ =>
        cases v2 with
        | base _ => exact IsSemBij.refineLeft hBijB hP
        | refine _ _ => exact IsSemBij.refine hBijB hP
  symmV := by
    intro _ v2 h x1 x2
    cases h1 : v1.propOf with
    | some p1 =>
      have hNe2 : ¬ v2.propOf = none := fun h2 =>
        by have := eq0_propOf_none_left h2 h; simp [h1] at this
      obtain ⟨p2, h2⟩ := Option.ne_none_iff_exists'.mp hNe2
      exact ⟨fun _ => valEq0_of_propOf_some h2 h1 x2 x1,
        fun _ => valEq0_of_propOf_some h1 h2 x1 x2⟩
    | none =>
      have h2 := eq0_propOf_none_right h1 h
      obtain ⟨hB, _⟩ := (eq0_nonProp_iff v1 v2 h1 h2).mp h
      rw [valEq0_nonProp_iff v1 v2 x1 x2 h1 h2,
        valEq0_nonProp_iff v2 v1 x2 x1 h2 h1]
      exact ihB.symmV _ hB _ _
  transV := by
    intro _ _ v2 v3 h12 h23 x1 x2 x3 hV1 hV2
    cases h1 : v1.propOf with
    | some p1 =>
      have hNe2 : ¬ v2.propOf = none := fun h2 =>
        by have := eq0_propOf_none_left h2 h12; simp [h1] at this
      obtain ⟨p2, h2⟩ := Option.ne_none_iff_exists'.mp hNe2
      have hNe3 : ¬ v3.propOf = none := fun h3 =>
        by have := eq0_propOf_none_left h3 h23; simp [h2] at this
      obtain ⟨p3, h3⟩ := Option.ne_none_iff_exists'.mp hNe3
      exact valEq0_of_propOf_some h1 h3 x1 x3
    | none =>
      have h2 := eq0_propOf_none_right h1 h12
      have h3 := eq0_propOf_none_right h2 h23
      obtain ⟨hB12, _⟩ := (eq0_nonProp_iff v1 v2 h1 h2).mp h12
      obtain ⟨hB23, _⟩ := (eq0_nonProp_iff v2 v3 h2 h3).mp h23
      have hB1 := (valEq0_nonProp_iff v1 v2 x1 x2 h1 h2).mp hV1
      have hB2 := (valEq0_nonProp_iff v2 v3 x2 x3 h2 h3).mp hV2
      exact (valEq0_nonProp_iff v1 v3 x1 x3 h1 h3).mpr
        (ihB.transV _ _ hB12 hB23 _ _ _ hB1 hB2)
  triV := by
    intro _ _ v2 v3 h12 h23 x1 x2 x3 hV1 hV2
    cases h1 : v1.propOf with
    | some p1 =>
      have hNe2 : ¬ v2.propOf = none := fun h2 =>
        by have := eq0_propOf_none_left h2 h12; simp [h1] at this
      obtain ⟨p2, h2⟩ := Option.ne_none_iff_exists'.mp hNe2
      have hNe3 : ¬ v3.propOf = none := fun h3 =>
        by have := eq0_propOf_none_left h3 h23; simp [h2] at this
      obtain ⟨p3, h3⟩ := Option.ne_none_iff_exists'.mp hNe3
      exact valEq0_of_propOf_some h2 h3 x2 x3
    | none =>
      have h2 := eq0_propOf_none_right h1 h12
      have h3 := eq0_propOf_none_right h2 h23
      obtain ⟨hB12, _⟩ := (eq0_nonProp_iff v1 v2 h1 h2).mp h12
      obtain ⟨hB23, _⟩ := (eq0_nonProp_iff v2 v3 h2 h3).mp h23
      have hB1 := (valEq0_nonProp_iff v1 v2 x1 x2 h1 h2).mp hV1
      have hB2 := (valEq0_nonProp_iff v1 v3 x1 x3 h1 h3).mp hV2
      exact (valEq0_nonProp_iff v2 v3 x2 x3 h2 h3).mpr
        (ihB.triV _ _ hB12 hB23 _ _ _ hB1 hB2)

mutual
  public def propsBase0 {prog : CProgram} :
      {A1 : SemType.{0}} → (v1 : BaseView0 prog A1) → PropsBase0 v1
    | _, .int t1 =>
      { refl := rfl
        reflV := fun _ => ⟨rfl, rfl⟩
        symm := by
          intro _ v2 h; cases v2 <;> simp only [BaseEq0] at h ⊢ <;>
            try exact False.elim h
          exact h.symm
        trans := by
          intro _ _ v2 v3 h12 h23
          cases v2 <;> simp only [BaseEq0] at h12 <;>
            try exact False.elim h12
          cases v3 <;> simp only [BaseEq0] at h23 ⊢ <;>
            try exact False.elim h23
          exact h12.trans h23
        bij := by
          intro _ v2 h; cases v2 <;> simp only [BaseEq0] at h <;>
            try exact False.elim h
          subst h
          exact
            { leftUnique := fun x x' y ⟨_, hx⟩ ⟨_, hy⟩ => hx.trans hy.symm
              rightUnique := fun x y y' ⟨_, hx⟩ ⟨_, hy⟩ => hx.symm.trans hy
              total := fun x => ⟨x, rfl, rfl⟩
              surj := fun y => ⟨y, rfl, rfl⟩
              valRelIff := fun x y ⟨_, hxy⟩ c => by subst hxy; exact Iff.rfl
              isPropIff := Iff.rfl }
        symmV := by
          intro _ v2 h x1 x2; cases v2 <;> simp only [BaseEq0] at h <;>
            try exact False.elim h
          subst h; dsimp only [BaseValEq0]
          exact ⟨fun ⟨h', e⟩ => by cases h'; exact ⟨rfl, e.symm⟩,
            fun ⟨h', e⟩ => by cases h'; exact ⟨rfl, e.symm⟩⟩
        transV := by
          intro _ _ v2 v3 h12 h23 x1 x2 x3 h1 h2
          cases v2 <;> simp only [BaseEq0] at h12 <;>
            try exact False.elim h12
          cases v3 <;> simp only [BaseEq0] at h23 <;>
            try exact False.elim h23
          subst h12; subst h23
          rcases h1 with ⟨_, h1'⟩; rcases h2 with ⟨_, h2'⟩
          exact ⟨rfl, h1'.trans h2'⟩
        triV := by
          intro _ _ v2 v3 h12 h23 x1 x2 x3 h1 h2
          cases v2 <;> simp only [BaseEq0] at h12 <;>
            try exact False.elim h12
          cases v3 <;> simp only [BaseEq0] at h23 <;>
            try exact False.elim h23
          subst h12; subst h23
          rcases h1 with ⟨_, h1'⟩; rcases h2 with ⟨_, h2'⟩
          exact ⟨rfl, h1'.symm.trans h2'⟩ }
    | _, .bool =>
      { refl := trivial
        reflV := fun _ => rfl
        symm := by
          intro _ v2 h; cases v2 <;> simp only [BaseEq0] at h ⊢ <;>
            try exact False.elim h
          try trivial
        trans := by
          intro _ _ v2 v3 h12 h23
          cases v2 <;> simp only [BaseEq0] at h12 <;>
            try exact False.elim h12
          cases v3 <;> simp only [BaseEq0] at h23 ⊢ <;>
            try exact False.elim h23
          try trivial
        bij := by
          intro _ v2 h; cases v2 <;> simp only [BaseEq0] at h <;>
            try exact False.elim h
          exact IsSemBij.refl _
        symmV := by
          intro _ v2 h x1 x2; cases v2 <;> simp only [BaseEq0] at h <;>
            try exact False.elim h
          exact eq_comm
        transV := by
          intro _ _ v2 v3 h12 h23 x1 x2 x3 h1 h2
          cases v2 <;> simp only [BaseEq0] at h12 <;>
            try exact False.elim h12
          cases v3 <;> simp only [BaseEq0] at h23 <;>
            try exact False.elim h23
          exact h1.trans h2
        triV := by
          intro _ _ v2 v3 h12 h23 x1 x2 x3 h1 h2
          cases v2 <;> simp only [BaseEq0] at h12 <;>
            try exact False.elim h12
          cases v3 <;> simp only [BaseEq0] at h23 <;>
            try exact False.elim h23
          exact h1.symm.trans h2 }
    | _, .unit =>
      { refl := trivial
        reflV := fun _ => trivial
        symm := by
          intro _ v2 h; cases v2 <;> simp only [BaseEq0] at h ⊢ <;>
            try exact False.elim h
          try trivial
        trans := by
          intro _ _ v2 v3 h12 h23
          cases v2 <;> simp only [BaseEq0] at h12 <;>
            try exact False.elim h12
          cases v3 <;> simp only [BaseEq0] at h23 ⊢ <;>
            try exact False.elim h23
          try trivial
        bij := by
          intro _ v2 h; cases v2 <;> simp only [BaseEq0] at h <;>
            try exact False.elim h
          exact (IsSemBij.refl _).congr (fun _ _ => ⟨fun _ => trivial,
            fun _ => by rename_i a b; cases a; cases b; rfl⟩)
        symmV := by
          intro _ v2 h _ _; cases v2 <;> simp only [BaseEq0] at h <;>
            try exact False.elim h
          exact Iff.rfl
        transV := by
          intro _ _ v2 v3 h12 h23 _ _ _ _ _
          cases v2 <;> simp only [BaseEq0] at h12 <;>
            try exact False.elim h12
          cases v3 <;> simp only [BaseEq0] at h23 <;>
            try exact False.elim h23
          trivial
        triV := by
          intro _ _ v2 v3 h12 h23 _ _ _ _ _
          cases v2 <;> simp only [BaseEq0] at h12 <;>
            try exact False.elim h12
          cases v3 <;> simp only [BaseEq0] at h23 <;>
            try exact False.elim h23
          trivial }
    | _, .never =>
      { refl := trivial
        reflV := fun x => PEmpty.elim x
        symm := by
          intro _ v2 h; cases v2 <;> simp only [BaseEq0] at h ⊢ <;>
            try exact False.elim h
          try trivial
        trans := by
          intro _ _ v2 v3 h12 h23
          cases v2 <;> simp only [BaseEq0] at h12 <;>
            try exact False.elim h12
          cases v3 <;> simp only [BaseEq0] at h23 ⊢ <;>
            try exact False.elim h23
          try trivial
        bij := by
          intro _ v2 h; cases v2 <;> simp only [BaseEq0] at h <;>
            try exact False.elim h
          exact
            { leftUnique := fun x => PEmpty.elim x
              rightUnique := fun x => PEmpty.elim x
              total := fun x => PEmpty.elim x
              surj := fun x => PEmpty.elim x
              valRelIff := fun x => PEmpty.elim x
              isPropIff := Iff.rfl }
        symmV := by
          intro _ v2 h x1 _; cases v2 <;> simp only [BaseEq0] at h <;>
            try exact False.elim h
          exact PEmpty.elim x1
        transV := by
          intro _ _ v2 v3 h12 h23 x1 _ _ _ _
          cases v2 <;> simp only [BaseEq0] at h12 <;>
            try exact False.elim h12
          cases v3 <;> simp only [BaseEq0] at h23 <;>
            try exact False.elim h23
          exact PEmpty.elim x1
        triV := by
          intro _ _ v2 v3 h12 h23 x1 _ _ _ _
          cases v2 <;> simp only [BaseEq0] at h12 <;>
            try exact False.elim h12
          cases v3 <;> simp only [BaseEq0] at h23 <;>
            try exact False.elim h23
          exact PEmpty.elim x1 }
    | _, .tuple n1 vT1 =>
      let ihT := propsTail0 vT1
      { refl := ihT.refl
        reflV := ihT.reflV
        symm := by
          intro _ v2 h; cases v2 <;> simp only [BaseEq0] at h ⊢ <;>
            try exact False.elim h
          exact ihT.symm _ h
        trans := by
          intro _ _ v2 v3 h12 h23
          cases v2 <;> simp only [BaseEq0] at h12 <;>
            try exact False.elim h12
          cases v3 <;> simp only [BaseEq0] at h23 ⊢ <;>
            try exact False.elim h23
          exact ihT.trans _ _ h12 h23
        bij := by
          intro _ v2 h; cases v2 <;> simp only [BaseEq0] at h <;>
            try exact False.elim h
          exact (ihT.bij _ h).toSemBij
        symmV := by
          intro _ v2 h x1 x2; cases v2 <;> simp only [BaseEq0] at h <;>
            try exact False.elim h
          exact ihT.symmV _ h x1 x2
        transV := by
          intro _ _ v2 v3 h12 h23 x1 x2 x3 h1 h2
          cases v2 <;> simp only [BaseEq0] at h12 <;>
            try exact False.elim h12
          cases v3 <;> simp only [BaseEq0] at h23 <;>
            try exact False.elim h23
          exact ihT.transV _ _ h12 h23 x1 x2 x3 h1 h2
        triV := by
          intro _ _ v2 v3 h12 h23 x1 x2 x3 h1 h2
          cases v2 <;> simp only [BaseEq0] at h12 <;>
            try exact False.elim h12
          cases v3 <;> simp only [BaseEq0] at h23 <;>
            try exact False.elim h23
          exact ihT.triV _ _ h12 h23 x1 x2 x3 h1 h2 }
    | _, .piP0 p1 vB1 =>
      let ihB := fun a => props0 (vB1 a)
      { refl := ⟨EqProp.refl p1, fun a1 a2 => by
          have hEq : a1 = a2 := by cases a1; cases a2; rfl
          subst hEq; exact (ihB a1).refl⟩
        reflV := fun f a1 a2 => by
          have hEq : a1 = a2 := by cases a1; cases a2; rfl
          subst hEq; exact (ihB a1).reflV (f.val a1)
        symm := by
          intro _ v2 h; cases v2 with
          | piP0 p2 vB2 =>
            simp only [BaseEq0] at h ⊢
            exact ⟨h.1.symm, fun a2 a1 => (ihB a1).symm _ (h.2 a1 a2)⟩
          | pi00 vA2 vB2 =>
            simp only [BaseEq0] at h ⊢
            rcases h with ⟨hDom, hCod⟩
            cases h2 : vA2.propOf with
            | none => simp [h2] at hDom
            | some p2 =>
              simp only [h2] at hDom ⊢
              exact ⟨hDom.symm, fun a2 a1 _ =>
                (ihB a1).symm _ (hCod a1 a2 (by simp [h2]))⟩
          | _ => simp only [BaseEq0] at h
        trans := by
          intro _ _ v2 v3 h12 h23
          cases v2 with
          | piP0 p2 vB2 =>
            simp only [BaseEq0] at h12
            cases v3 with
            | piP0 p3 vB3 =>
              simp only [BaseEq0] at h23 ⊢
              refine ⟨h12.1.trans h23.1, fun a1 a3 => ?_⟩
              let a2 : (SemType.ofProp p2).Carrier :=
                ⟨⟨h12.1.1.mp a1.down.1, .trueIntro, p2.trueRel⟩⟩
              exact (ihB a1).trans _ _ (h12.2 a1 a2) (h23.2 a2 a3)
            | pi00 vA3 vB3 =>
              simp only [BaseEq0] at h23 ⊢
              cases h3 : vA3.propOf with
              | none => simp [h3] at h23
              | some p3 =>
                simp only [h3] at h23 ⊢
                refine ⟨h12.1.trans h23.1, fun a1 a3 _ => ?_⟩
                let a2 : (SemType.ofProp p2).Carrier :=
                  ⟨⟨h12.1.1.mp a1.down.1, .trueIntro, p2.trueRel⟩⟩
                exact (ihB a1).trans _ _ (h12.2 a1 a2)
                  (h23.2 a2 a3 (by simp))
            | _ => simp only [BaseEq0] at h23
          | pi00 vA2 vB2 =>
            simp only [BaseEq0] at h12
            cases v3 with
            | piP0 p3 vB3 =>
              simp only [BaseEq0] at h23 ⊢
              cases h2 : vA2.propOf with
              | none => simp [h2] at h12
              | some p2 =>
                simp only [h2] at h12 h23 ⊢
                refine ⟨h12.1.trans h23.1, fun a1 a3 => ?_⟩
                obtain ⟨a2, _⟩ := (vA2.propOf_bij h2).surj
                  ⟨⟨h12.1.1.mp a1.down.1, .trueIntro, p2.trueRel⟩⟩
                exact (ihB a1).trans _ _ (h12.2 a1 a2 (by simp))
                  (h23.2 a2 a3 (by simp))
            | pi00 vA3 vB3 =>
              simp only [BaseEq0] at h23 ⊢
              cases h2 : vA2.propOf with
              | none => simp [h2] at h12
              | some p2 =>
                simp only [h2] at h12
                cases h3 : vA3.propOf with
                | none =>
                  have := eq0_propOf_none_left h3 h23.1
                  rw [h2] at this; cases this
                | some p3 =>
                  have hP23 : EqProp p2 p3 :=
                    eqProp_of_eq0_propOf h2 h3 h23.1
                  refine ⟨h12.1.trans hP23, fun a1 a3 _ => ?_⟩
                  obtain ⟨a2, _⟩ := (vA2.propOf_bij h2).surj
                    ⟨⟨h12.1.1.mp a1.down.1, .trueIntro, p2.trueRel⟩⟩
                  have hV23 : ValEq0 vA2 vA3 a2 a3 :=
                    valEq0_of_propOf_some h2 h3 a2 a3
                  exact (ihB a1).trans _ _ (h12.2 a1 a2 (by simp))
                    (h23.2 a2 a3 hV23)
            | _ => simp only [BaseEq0] at h23
          | _ => simp only [BaseEq0] at h12
        bij := by
          intro _ v2 h; cases v2 with
          | piP0 p2 vB2 =>
            simp only [BaseEq0] at h
            exact (IsSemBij.pi (IsSemBij.ofProp h.1.1 h.1.2)
              (fun a1 a2 _ => (ihB a1).bij (vB2 a2) (h.2 a1 a2))).congr
              (fun _ _ => by simp [BaseValEq0])
          | pi00 vA2 vB2 =>
            simp only [BaseEq0] at h
            cases h2 : vA2.propOf with
            | none => simp [h2] at h
            | some p2 =>
              simp only [h2] at h
              have hDom := IsSemBij.ofPropBij
                (IsSemBij.ofProp Iff.rfl (fun _ => Iff.rfl))
                (vA2.propOf_bij h2) h.1.1 h.1.2
              exact (IsSemBij.pi hDom (fun a1 a2 _ =>
                (ihB a1).bij (vB2 a2)
                  (h.2 a1 a2 (by simp)))).congr (fun f1 f2 => by
                simp [BaseValEq0, h2])
          | _ => simp only [BaseEq0] at h
        symmV := by
          intro _ v2 h f1 f2; cases v2 with
          | piP0 p2 vB2 =>
            simp only [BaseEq0] at h
            simp only [BaseValEq0]
            constructor
            · intro hf a2 a1
              exact ((ihB a1).symmV (vB2 a2) (h.2 a1 a2) _ _).mp (hf a1 a2)
            · intro hf a1 a2
              exact ((ihB a1).symmV (vB2 a2) (h.2 a1 a2) _ _).mpr (hf a2 a1)
          | pi00 vA2 vB2 =>
            simp only [BaseEq0] at h
            cases h2 : vA2.propOf with
            | none => simp [h2] at h
            | some _ =>
              simp only [h2] at h
              simp only [BaseValEq0, h2, Option.isSome_some, true_implies]
              constructor
              · intro hf a2 a1
                exact ((ihB a1).symmV (vB2 a2)
                  (h.2 a1 a2 (by simp)) _ _).mp (hf a1 a2)
              · intro hf a1 a2
                exact ((ihB a1).symmV (vB2 a2)
                  (h.2 a1 a2 (by simp)) _ _).mpr (hf a2 a1)
          | _ => simp only [BaseEq0] at h
        transV := by
          intro _ _ v2 v3 h12 h23 f1 f2 f3 h1 h2
          cases v2 with
          | piP0 p2 vB2 =>
            simp only [BaseEq0] at h12
            cases v3 with
            | piP0 p3 vB3 =>
              simp only [BaseEq0] at h23
              intro a1 a3
              let a2 : (SemType.ofProp p2).Carrier :=
                ⟨⟨h12.1.1.mp a1.down.1, .trueIntro, p2.trueRel⟩⟩
              exact (ihB a1).transV _ _ (h12.2 a1 a2) (h23.2 a2 a3) _ _ _
                (h1 a1 a2) (h2 a2 a3)
            | pi00 vA3 vB3 =>
              simp only [BaseEq0] at h23
              cases h3' : vA3.propOf with
              | none => simp [h3'] at h23
              | some p3 =>
                simp only [h3'] at h23
                intro a1 a3 _
                let a2 : (SemType.ofProp p2).Carrier :=
                  ⟨⟨h12.1.1.mp a1.down.1, .trueIntro, p2.trueRel⟩⟩
                exact (ihB a1).transV _ _ (h12.2 a1 a2)
                  (h23.2 a2 a3 (by simp)) _ _ _ (h1 a1 a2)
                  (h2 a2 a3 (by simp [h3']))
            | _ => simp only [BaseEq0] at h23
          | pi00 vA2 vB2 =>
            simp only [BaseEq0] at h12
            cases v3 with
            | piP0 p3 vB3 =>
              simp only [BaseEq0] at h23
              cases h2' : vA2.propOf with
              | none => simp [h2'] at h12
              | some p2 =>
                simp only [h2'] at h12
                intro a1 a3
                obtain ⟨a2, _⟩ := (vA2.propOf_bij h2').surj
                  ⟨⟨h12.1.1.mp a1.down.1, .trueIntro, p2.trueRel⟩⟩
                exact (ihB a1).transV _ _ (h12.2 a1 a2 (by simp))
                  (h23.2 a2 a3 (by simp [h2'])) _ _ _
                  (h1 a1 a2 (by simp [h2'])) (h2 a2 a3 (by simp [h2']))
            | pi00 vA3 vB3 =>
              simp only [BaseEq0] at h23
              cases h2' : vA2.propOf with
              | none => simp [h2'] at h12
              | some p2 =>
                simp only [h2'] at h12
                intro a1 a3 _
                obtain ⟨a2, _⟩ := (vA2.propOf_bij h2').surj
                  ⟨⟨h12.1.1.mp a1.down.1, .trueIntro, p2.trueRel⟩⟩
                have hV23 : ValEq0 vA2 vA3 a2 a3 := by
                  have hNe3 : ¬ vA3.propOf = none := fun h3 => by
                    have := eq0_propOf_none_left h3 h23.1
                    rw [h2'] at this; cases this
                  obtain ⟨p3, h3'⟩ := Option.ne_none_iff_exists'.mp hNe3
                  exact valEq0_of_propOf_some h2' h3' a2 a3
                exact (ihB a1).transV _ _ (h12.2 a1 a2 (by simp))
                  (h23.2 a2 a3 hV23) _ _ _ (h1 a1 a2 (by simp [h2']))
                  (h2 a2 a3 hV23)
            | _ => simp only [BaseEq0] at h23
          | _ => simp only [BaseEq0] at h12
        triV := by
          intro _ _ v2 v3 h12 h23 f1 f2 f3 h1 h2
          cases v2 with
          | piP0 p2 vB2 =>
            simp only [BaseEq0] at h12
            cases v3 with
            | piP0 p3 vB3 =>
              simp only [BaseEq0] at h23
              intro a2 a3
              let a1 : (SemType.ofProp p1).Carrier :=
                ⟨⟨h12.1.1.mpr a2.down.1, .trueIntro, p1.trueRel⟩⟩
              exact (ihB a1).triV _ _ (h12.2 a1 a2) (h23.2 a2 a3) _ _ _
                (h1 a1 a2) (h2 a1 a3)
            | pi00 vA3 vB3 =>
              simp only [BaseEq0] at h23
              cases h3' : vA3.propOf with
              | none => simp [h3'] at h23
              | some p3 =>
                simp only [h3'] at h23
                intro a2 a3 _
                let a1 : (SemType.ofProp p1).Carrier :=
                  ⟨⟨h12.1.1.mpr a2.down.1, .trueIntro, p1.trueRel⟩⟩
                exact (ihB a1).triV _ _ (h12.2 a1 a2)
                  (h23.2 a2 a3 (by simp)) _ _ _ (h1 a1 a2)
                  (h2 a1 a3 (by simp [h3']))
            | _ => simp only [BaseEq0] at h23
          | pi00 vA2 vB2 =>
            simp only [BaseEq0] at h12
            cases v3 with
            | piP0 p3 vB3 =>
              simp only [BaseEq0] at h23
              cases h2' : vA2.propOf with
              | none => simp [h2'] at h12
              | some p2 =>
                simp only [h2'] at h12 h23
                intro a2 a3 _
                let p2v := Classical.choose ((vA2.propOf_bij h2').total a2)
                let a1 : (SemType.ofProp p1).Carrier :=
                  ⟨⟨h12.1.1.mpr p2v.down.1, .trueIntro, p1.trueRel⟩⟩
                exact (ihB a1).triV _ _ (h12.2 a1 a2 (by simp))
                  (h23.2 a2 a3 (by simp)) _ _ _
                  (h1 a1 a2 (by simp [h2'])) (h2 a1 a3)
            | pi00 vA3 vB3 =>
              simp only [BaseEq0] at h23
              cases h2' : vA2.propOf with
              | none => simp [h2'] at h12
              | some p2 =>
                simp only [h2'] at h12 h23
                cases h3' : vA3.propOf with
                | none =>
                  have := eq0_propOf_none_left h3' h23.1
                  rw [h2'] at this; cases this
                | some p3 =>
                  have hP23 : EqProp p2 p3 :=
                    eqProp_of_eq0_propOf h2' h3' h23.1
                  intro a2 a3 _
                  let p2v := Classical.choose ((vA2.propOf_bij h2').total a2)
                  let a1 : (SemType.ofProp p1).Carrier :=
                    ⟨⟨h12.1.1.mpr p2v.down.1, .trueIntro, p1.trueRel⟩⟩
                  have hV23 : ValEq0 vA2 vA3 a2 a3 :=
                    valEq0_of_propOf_some h2' h3' a2 a3
                  exact (ihB a1).triV _ _ (h12.2 a1 a2 (by simp))
                    (h23.2 a2 a3 hV23) _ _ _
                    (h1 a1 a2 (by simp [h2'])) (h2 a1 a3 (by simp [h3']))
            | _ => simp only [BaseEq0] at h23
          | _ => simp only [BaseEq0] at h12 }
    | _, .pi00 vA1 vB1 =>
      let ihA := props0 vA1
      let ihB := fun a => props0 (vB1 a)
      { refl := ⟨ihA.refl, fun a1 a2 ha => by
          have hEq : a1 = a2 :=
            (ihA.bij _ ihA.refl).leftUnique a1 a2 a2 ha (ihA.reflV a2)
          subst hEq; exact (ihB a1).refl⟩
        reflV := fun f a1 a2 ha => by
          have hEq : a1 = a2 :=
            (ihA.bij _ ihA.refl).leftUnique a1 a2 a2 ha (ihA.reflV a2)
          subst hEq; exact (ihB a1).reflV (f.val a1)
        symm := by
          intro _ v2 h; cases v2 with
          | piP0 p2 vB2 =>
            simp only [BaseEq0] at h ⊢
            rcases h with ⟨hDom, hCod⟩
            cases h1 : vA1.propOf with
            | none => simp [h1] at hDom
            | some p1 =>
              simp only [h1] at hDom ⊢
              exact ⟨hDom.symm, fun a2 a1 _ =>
                (ihB a1).symm _ (hCod a1 a2 (by simp [h1]))⟩
          | pi00 vA2 vB2 =>
            simp only [BaseEq0] at h ⊢
            refine ⟨ihA.symm _ h.1, fun a2 a1 ha => ?_⟩
            exact (ihB a1).symm _
              (h.2 a1 a2 ((ihA.symmV _ h.1 a1 a2).mpr ha))
          | _ => simp only [BaseEq0] at h
        trans := by
          intro _ _ v2 v3 h12 h23
          cases v2 with
          | piP0 p2 vB2 =>
            simp only [BaseEq0] at h12
            cases v3 with
            | piP0 p3 vB3 =>
              simp only [BaseEq0] at h23 ⊢
              cases h1 : vA1.propOf with
              | none => simp [h1] at h12
              | some p1 =>
                simp only [h1] at h12 ⊢
                refine ⟨h12.1.trans h23.1, fun a1 a3 _ => ?_⟩
                let a2 : (SemType.ofProp p2).Carrier :=
                  ⟨⟨h12.1.1.mp (Classical.choose ((vA1.propOf_bij h1).total
                    a1)).down.1, .trueIntro, p2.trueRel⟩⟩
                exact (ihB a1).trans _ _ (h12.2 a1 a2 (by simp))
                  (h23.2 a2 a3)
            | pi00 vA3 vB3 =>
              simp only [BaseEq0] at h23 ⊢
              cases h1 : vA1.propOf with
              | none => simp [h1] at h12
              | some p1 =>
                simp only [h1] at h12
                cases h3 : vA3.propOf with
                | none => simp [h3] at h23
                | some p3 =>
                  simp only [h3] at h23
                  have hDom : Eq0 vA1 vA3 :=
                    eq0_of_propOf_some h1 h3 (h12.1.trans h23.1)
                  refine ⟨hDom, fun a1 a3 _ => ?_⟩
                  let a2 : (SemType.ofProp p2).Carrier :=
                    ⟨⟨h12.1.1.mp (Classical.choose ((vA1.propOf_bij h1).total
                      a1)).down.1, .trueIntro, p2.trueRel⟩⟩
                  exact (ihB a1).trans _ _ (h12.2 a1 a2 (by simp))
                    (h23.2 a2 a3 (by simp))
            | _ => simp only [BaseEq0] at h23
          | pi00 vA2 vB2 =>
            simp only [BaseEq0] at h12
            cases v3 with
            | piP0 p3 vB3 =>
              simp only [BaseEq0] at h23 ⊢
              cases h2 : vA2.propOf with
              | none => simp [h2] at h23
              | some p2 =>
                simp only [h2] at h23
                cases h1 : vA1.propOf with
                | none =>
                  have := eq0_propOf_none_right h1 h12.1
                  rw [h2] at this; cases this
                | some p1 =>
                  have hP12 : EqProp p1 p2 :=
                    eqProp_of_eq0_propOf h1 h2 h12.1
                  refine ⟨hP12.trans h23.1, fun a1 a3 _ => ?_⟩
                  let p1v := Classical.choose ((vA1.propOf_bij h1).total a1)
                  obtain ⟨a2, _⟩ := (vA2.propOf_bij h2).surj
                    ⟨⟨hP12.1.mp p1v.down.1, .trueIntro, p2.trueRel⟩⟩
                  have hV12 : ValEq0 vA1 vA2 a1 a2 :=
                    valEq0_of_propOf_some h1 h2 a1 a2
                  exact (ihB a1).trans _ _ (h12.2 a1 a2 hV12)
                    (h23.2 a2 a3 (by simp))
            | pi00 vA3 vB3 =>
              simp only [BaseEq0] at h23 ⊢
              refine ⟨ihA.trans _ _ h12.1 h23.1, fun a1 a3 ha13 => ?_⟩
              obtain ⟨a2, ha12⟩ := (ihA.bij _ h12.1).total a1
              have ha23 := ihA.triV _ _ h12.1 h23.1 a1 a2 a3 ha12 ha13
              exact (ihB a1).trans _ _ (h12.2 a1 a2 ha12) (h23.2 a2 a3 ha23)
            | _ => simp only [BaseEq0] at h23
          | _ => simp only [BaseEq0] at h12
        bij := by
          intro _ v2 h; cases v2 with
          | piP0 p2 vB2 =>
            simp only [BaseEq0] at h
            cases h1 : vA1.propOf with
            | none => simp [h1] at h
            | some p1 =>
              simp only [h1] at h
              have hDom := IsSemBij.ofPropBij
                (vA1.propOf_bij h1) (IsSemBij.ofProp Iff.rfl (fun _ => Iff.rfl))
                h.1.1 h.1.2
              exact (IsSemBij.pi hDom (fun a1 a2 _ =>
                (ihB a1).bij (vB2 a2) (h.2 a1 a2 (by simp)))).congr
                (fun f1 f2 => by simp [BaseValEq0, h1])
          | pi00 vA2 vB2 =>
            simp only [BaseEq0] at h
            exact IsSemBij.pi (ihA.bij _ h.1)
              (fun a1 a2 ha => (ihB a1).bij _ (h.2 a1 a2 ha))
          | _ => simp only [BaseEq0] at h
        symmV := by
          intro _ v2 h f1 f2; cases v2 with
          | piP0 p2 vB2 =>
            simp only [BaseEq0] at h
            cases h1 : vA1.propOf with
            | none => simp [h1] at h
            | some _ =>
              simp only [h1] at h
              simp only [BaseValEq0, h1, Option.isSome_some, true_implies]
              constructor
              · intro hf a2 a1
                exact ((ihB a1).symmV (vB2 a2)
                  (h.2 a1 a2 (by simp)) _ _).mp (hf a1 a2)
              · intro hf a1 a2
                exact ((ihB a1).symmV (vB2 a2)
                  (h.2 a1 a2 (by simp)) _ _).mpr (hf a2 a1)
          | pi00 vA2 vB2 =>
            simp only [BaseEq0] at h
            simp only [BaseValEq0]
            constructor
            · intro hf a2 a1 ha21
              have ha12 := (ihA.symmV _ h.1 a1 a2).mpr ha21
              exact ((ihB a1).symmV _ (h.2 a1 a2 ha12) _ _).mp
                (hf a1 a2 ha12)
            · intro hf a1 a2 ha12
              have ha21 := (ihA.symmV _ h.1 a1 a2).mp ha12
              exact ((ihB a1).symmV _ (h.2 a1 a2 ha12) _ _).mpr
                (hf a2 a1 ha21)
          | _ => simp only [BaseEq0] at h
        transV := by
          intro _ _ v2 v3 h12 h23 f1 f2 f3 h1 h2
          cases v2 with
          | piP0 p2 vB2 =>
            simp only [BaseEq0] at h12
            cases v3 with
            | piP0 p3 vB3 =>
              simp only [BaseEq0] at h23
              cases h1' : vA1.propOf with
              | none => simp [h1'] at h12
              | some p1 =>
                simp only [h1'] at h12
                intro a1 a3 _
                let p1v := Classical.choose ((vA1.propOf_bij h1').total a1)
                let a2 : (SemType.ofProp p2).Carrier :=
                  ⟨⟨h12.1.1.mp p1v.down.1, .trueIntro, p2.trueRel⟩⟩
                exact (ihB a1).transV _ _ (h12.2 a1 a2 (by simp))
                  (h23.2 a2 a3) _ _ _ (h1 a1 a2 (by simp [h1'])) (h2 a2 a3)
            | pi00 vA3 vB3 =>
              simp only [BaseEq0] at h23
              cases h1' : vA1.propOf with
              | none => simp [h1'] at h12
              | some p1 =>
                simp only [h1'] at h12
                cases h3' : vA3.propOf with
                | none => simp [h3'] at h23
                | some _ =>
                  simp only [h3'] at h23
                  intro a1 a3 _
                  let p1v := Classical.choose ((vA1.propOf_bij h1').total a1)
                  let a2 : (SemType.ofProp p2).Carrier :=
                    ⟨⟨h12.1.1.mp p1v.down.1, .trueIntro, p2.trueRel⟩⟩
                  exact (ihB a1).transV _ _ (h12.2 a1 a2 (by simp))
                    (h23.2 a2 a3 (by simp)) _ _ _
                    (h1 a1 a2 (by simp [h1'])) (h2 a2 a3 (by simp [h3']))
            | _ => simp only [BaseEq0] at h23
          | pi00 vA2 vB2 =>
            simp only [BaseEq0] at h12
            cases v3 with
            | piP0 p3 vB3 =>
              simp only [BaseEq0] at h23
              cases h2' : vA2.propOf with
              | none => simp [h2'] at h23
              | some p2 =>
                simp only [h2'] at h23
                cases h1' : vA1.propOf with
                | none =>
                  have := eq0_propOf_none_right h1' h12.1
                  rw [h2'] at this; cases this
                | some p1 =>
                  intro a1 a3 _
                  have hP12 : EqProp p1 p2 :=
                    eqProp_of_eq0_propOf h1' h2' h12.1
                  let p1v := Classical.choose ((vA1.propOf_bij h1').total a1)
                  obtain ⟨a2, _⟩ := (vA2.propOf_bij h2').surj
                    ⟨⟨hP12.1.mp p1v.down.1, .trueIntro, p2.trueRel⟩⟩
                  have hV12 : ValEq0 vA1 vA2 a1 a2 :=
                    valEq0_of_propOf_some h1' h2' a1 a2
                  exact (ihB a1).transV _ _ (h12.2 a1 a2 hV12)
                    (h23.2 a2 a3 (by simp)) _ _ _ (h1 a1 a2 hV12)
                    (h2 a2 a3 (by simp [h2']))
            | pi00 vA3 vB3 =>
              simp only [BaseEq0] at h23
              intro a1 a3 ha13
              obtain ⟨a2, ha12⟩ := (ihA.bij _ h12.1).total a1
              have ha23 := ihA.triV _ _ h12.1 h23.1 a1 a2 a3 ha12 ha13
              exact (ihB a1).transV _ _ (h12.2 a1 a2 ha12) (h23.2 a2 a3 ha23)
                _ _ _ (h1 a1 a2 ha12) (h2 a2 a3 ha23)
            | _ => simp only [BaseEq0] at h23
          | _ => simp only [BaseEq0] at h12
        triV := by
          intro _ _ v2 v3 h12 h23 f1 f2 f3 h1 h2
          cases v2 with
          | piP0 p2 vB2 =>
            simp only [BaseEq0] at h12
            cases v3 with
            | piP0 p3 vB3 =>
              simp only [BaseEq0] at h23
              cases h1' : vA1.propOf with
              | none => simp [h1'] at h12
              | some p1 =>
                simp only [h1'] at h12 h23
                intro a2 a3
                let a1 := Classical.choose ((vA1.propOf_bij h1').surj
                  ⟨⟨h12.1.1.mpr a2.down.1, .trueIntro, p1.trueRel⟩⟩)
                exact (ihB a1).triV _ _ (h12.2 a1 a2 (by simp))
                  (h23.2 a2 a3) _ _ _ (h1 a1 a2 (by simp [h1']))
                  (h2 a1 a3 (by simp [h1']))
            | pi00 vA3 vB3 =>
              simp only [BaseEq0] at h23
              cases h1' : vA1.propOf with
              | none => simp [h1'] at h12
              | some p1 =>
                simp only [h1'] at h12
                cases h3' : vA3.propOf with
                | none =>
                  have hL := h23.1
                  simp only [h3'] at hL
                | some p3 =>
                  rw [h3'] at h23; dsimp only at h23
                  intro a2 a3 _
                  let a1 := Classical.choose ((vA1.propOf_bij h1').surj
                    ⟨⟨h12.1.1.mpr a2.down.1, .trueIntro, p1.trueRel⟩⟩)
                  exact (ihB a1).triV _ _ (h12.2 a1 a2 (by simp))
                    (h23.2 a2 a3 (by simp)) _ _ _ (h1 a1 a2 (by simp [h1']))
                    (h2 a1 a3 (valEq0_of_propOf_some h1' h3' a1 a3))
            | _ => simp only [BaseEq0] at h23
          | pi00 vA2 vB2 =>
            simp only [BaseEq0] at h12
            cases v3 with
            | piP0 p3 vB3 =>
              simp only [BaseEq0] at h23
              cases h2' : vA2.propOf with
              | none => simp [h2'] at h23
              | some p2 =>
                simp only [h2'] at h23
                cases h1' : vA1.propOf with
                | none =>
                  have := eq0_propOf_none_right h1' h12.1
                  rw [h2'] at this; cases this
                | some p1 =>
                  intro a2 a3 _
                  have hP12 : EqProp p1 p2 :=
                    eqProp_of_eq0_propOf h1' h2' h12.1
                  let p2v := Classical.choose ((vA2.propOf_bij h2').total a2)
                  obtain ⟨a1, _⟩ := (vA1.propOf_bij h1').surj
                    ⟨⟨hP12.1.mpr p2v.down.1, .trueIntro, p1.trueRel⟩⟩
                  have hV12 : ValEq0 vA1 vA2 a1 a2 :=
                    valEq0_of_propOf_some h1' h2' a1 a2
                  exact (ihB a1).triV _ _ (h12.2 a1 a2 hV12)
                    (h23.2 a2 a3 (by simp)) _ _ _ (h1 a1 a2 hV12)
                    (h2 a1 a3 (by simp [h1']))
            | pi00 vA3 vB3 =>
              simp only [BaseEq0] at h23
              intro a2 a3 ha23
              obtain ⟨a1, ha12⟩ := (ihA.bij _ h12.1).surj a2
              have ha13 := ihA.transV _ _ h12.1 h23.1 a1 a2 a3 ha12 ha23
              exact (ihB a1).triV _ _ (h12.2 a1 a2 ha12) (h23.2 a2 a3 ha23)
                _ _ _ (h1 a1 a2 ha12) (h2 a1 a3 ha13)
            | _ => simp only [BaseEq0] at h23
          | _ => simp only [BaseEq0] at h12 }
    | _, .lift0 vA1 =>
      let ihA := props0 vA1
      { refl := ihA.refl
        reflV := fun x => ihA.reflV x.down
        symm := by
          intro _ v2 h; cases v2 <;> simp only [BaseEq0] at h ⊢ <;>
            try exact False.elim h
          exact ihA.symm _ h
        trans := by
          intro _ _ v2 v3 h12 h23
          cases v2 <;> simp only [BaseEq0] at h12 <;>
            try exact False.elim h12
          cases v3 <;> simp only [BaseEq0] at h23 ⊢ <;>
            try exact False.elim h23
          exact ihA.trans _ _ h12 h23
        bij := by
          intro _ v2 h; cases v2 <;> simp only [BaseEq0] at h <;>
            try exact False.elim h
          exact IsSemBij.lift (ihA.bij _ h)
        symmV := by
          intro _ v2 h x1 x2; cases v2 <;> simp only [BaseEq0] at h <;>
            try exact False.elim h
          exact ihA.symmV _ h x1.down x2.down
        transV := by
          intro _ _ v2 v3 h12 h23 x1 x2 x3 h1 h2
          cases v2 <;> simp only [BaseEq0] at h12 <;>
            try exact False.elim h12
          cases v3 <;> simp only [BaseEq0] at h23 <;>
            try exact False.elim h23
          exact ihA.transV _ _ h12 h23 x1.down x2.down x3.down h1 h2
        triV := by
          intro _ _ v2 v3 h12 h23 x1 x2 x3 h1 h2
          cases v2 <;> simp only [BaseEq0] at h12 <;>
            try exact False.elim h12
          cases v3 <;> simp only [BaseEq0] at h23 <;>
            try exact False.elim h23
          exact ihA.triV _ _ h12 h23 x1.down x2.down x3.down h1 h2 }

  public def propsTail0 {prog : CProgram} :
      {n1 : Nat} → {T1 : TupleSem} → (v1 : TupleTail0 prog n1 T1) →
      PropsTail0 v1
    | _, _, .last vA1 =>
      let ihA := propsBase0 vA1
      { refl := ihA.refl
        reflV := ihA.reflV
        symm := by
          intro _ _ v2 h; cases v2 <;> simp only [TailEq0] at h ⊢ <;>
            try exact False.elim h
          exact ihA.symm _ h
        trans := by
          intro _ _ _ _ v2 v3 h12 h23
          cases v2 <;> simp only [TailEq0] at h12 <;>
            try exact False.elim h12
          cases v3 <;> simp only [TailEq0] at h23 ⊢ <;>
            try exact False.elim h23
          exact ihA.trans _ _ h12 h23
        bij := by
          intro _ _ v2 h; cases v2 <;> simp only [TailEq0] at h <;>
            try exact False.elim h
          exact IsTupleBij.last (ihA.bij _ h)
        symmV := by
          intro _ _ v2 h x1 x2; cases v2 <;> simp only [TailEq0] at h <;>
            try exact False.elim h
          exact ihA.symmV _ h x1 x2
        transV := by
          intro _ _ _ _ v2 v3 h12 h23 x1 x2 x3 h1 h2
          cases v2 <;> simp only [TailEq0] at h12 <;>
            try exact False.elim h12
          cases v3 <;> simp only [TailEq0] at h23 <;>
            try exact False.elim h23
          exact ihA.transV _ _ h12 h23 x1 x2 x3 h1 h2
        triV := by
          intro _ _ _ _ v2 v3 h12 h23 x1 x2 x3 h1 h2
          cases v2 <;> simp only [TailEq0] at h12 <;>
            try exact False.elim h12
          cases v3 <;> simp only [TailEq0] at h23 <;>
            try exact False.elim h23
          exact ihA.triV _ _ h12 h23 x1 x2 x3 h1 h2 }
    | _, _, .cons vA1 vR1 =>
      let ihA := propsBase0 vA1
      let ihR := fun a => propsTail0 (vR1 a)
      { refl := ⟨ihA.refl, fun a1 a2 ha => by
          have hEq : a1 = a2 :=
            (ihA.bij _ ihA.refl).leftUnique a1 a2 a2 ha (ihA.reflV a2)
          subst hEq; exact (ihR a1).refl⟩
        reflV := fun p => ⟨ihA.reflV p.1, (ihR p.1).reflV p.2⟩
        symm := by
          intro _ _ v2 h; cases v2 <;> simp only [TailEq0] at h ⊢ <;>
            try exact False.elim h
          rename_i vA2 vR2
          refine ⟨ihA.symm _ h.1, fun a2 a1 ha => ?_⟩
          exact (ihR a1).symm _ (h.2 a1 a2 ((ihA.symmV _ h.1 a1 a2).mpr ha))
        trans := by
          intro _ _ _ _ v2 v3 h12 h23
          cases v2 <;> simp only [TailEq0] at h12 <;>
            try exact False.elim h12
          cases v3 <;> simp only [TailEq0] at h23 ⊢ <;>
            try exact False.elim h23
          rename_i vA2 vR2 vA3 vR3
          refine ⟨ihA.trans _ _ h12.1 h23.1, fun a1 a3 ha13 => ?_⟩
          obtain ⟨a2, ha12⟩ := (ihA.bij _ h12.1).total a1
          have ha23 := ihA.triV _ _ h12.1 h23.1 a1 a2 a3 ha12 ha13
          exact (ihR a1).trans _ _ (h12.2 a1 a2 ha12) (h23.2 a2 a3 ha23)
        bij := by
          intro _ _ v2 h; cases v2 <;> simp only [TailEq0] at h <;>
            try exact False.elim h
          rename_i vA2 vR2
          exact IsTupleBij.cons (ihA.bij _ h.1)
            (fun a1 a2 ha => (ihR a1).bij _ (h.2 a1 a2 ha))
        symmV := by
          intro _ _ v2 h p1 p2; cases v2 <;> simp only [TailEq0] at h <;>
            try exact False.elim h
          rename_i vA2 vR2
          simp only [TailValEq0]
          constructor
          · rintro ⟨ha, hr⟩
            have ha' := (ihA.symmV _ h.1 p1.1 p2.1).mp ha
            exact ⟨ha', ((ihR p1.1).symmV _ (h.2 p1.1 p2.1 ha) _ _).mp hr⟩
          · rintro ⟨ha, hr⟩
            have ha' := (ihA.symmV _ h.1 p1.1 p2.1).mpr ha
            exact ⟨ha', ((ihR p1.1).symmV _ (h.2 p1.1 p2.1 ha') _ _).mpr hr⟩
        transV := by
          intro _ _ _ _ v2 v3 h12 h23 p1 p2 p3 h1 h2
          cases v2 <;> simp only [TailEq0] at h12 <;>
            try exact False.elim h12
          cases v3 <;> simp only [TailEq0] at h23 <;>
            try exact False.elim h23
          rename_i vA2 vR2 vA3 vR3
          refine ⟨ihA.transV _ _ h12.1 h23.1 _ _ _ h1.1 h2.1, ?_⟩
          exact (ihR p1.1).transV _ _ (h12.2 _ _ h1.1) (h23.2 _ _ h2.1)
            _ _ _ h1.2 h2.2
        triV := by
          intro _ _ _ _ v2 v3 h12 h23 p1 p2 p3 h1 h2
          cases v2 <;> simp only [TailEq0] at h12 <;>
            try exact False.elim h12
          cases v3 <;> simp only [TailEq0] at h23 <;>
            try exact False.elim h23
          rename_i vA2 vR2 vA3 vR3
          refine ⟨ihA.triV _ _ h12.1 h23.1 _ _ _ h1.1 h2.1, ?_⟩
          exact (ihR p1.1).triV _ _ (h12.2 _ _ h1.1)
            (h23.2 _ _ (ihA.triV _ _ h12.1 h23.1 _ _ _ h1.1 h2.1))
            _ _ _ h1.2 h2.2 }

  public def props0 {prog : CProgram} :
      {A1 : SemType.{0}} → (v1 : TyView0 prog A1) → Props0 v1
    | _, .base b1 => props0OfBase (.base b1) (propsBase0 b1)
    | _, .refine b1 P1 => props0OfBase (.refine b1 P1) (propsBase0 b1)
end

/-! ### `Props0P` and Layer-0 View Bridge Lemmas -/

public def props0P_prop {prog : CProgram} (p1 : SemProp) :
    Props0P (prog := prog) (.prop p1) where
  refl := EqProp.refl p1
  reflV _ := trivial
  symm T2 h := by
    cases T2 with
    | prop p2 => exact h.symm
    | s0 _ v2 =>
      dsimp only [Eq0P] at h ⊢
      cases h2 : v2.propOf with
      | none => simp [h2] at h
      | some p2 => simp only [h2] at h ⊢; exact h.symm
  trans T2 T3 h12 h23 := by
    cases T2 with
    | prop p2 =>
      cases T3 with
      | prop p3 => exact h12.trans h23
      | s0 _ v3 =>
        dsimp only [Eq0P] at h23 ⊢
        cases h3 : v3.propOf with
        | none => simp [h3] at h23
        | some p3 => simp only [h3] at h23 ⊢; exact h12.trans h23
    | s0 _ v2 =>
      dsimp only [Eq0P] at h12
      cases h2 : v2.propOf with
      | none => simp [h2] at h12
      | some p2 =>
        simp only [h2] at h12
        cases T3 with
        | prop p3 =>
          dsimp only [Eq0P] at h23 ⊢
          rw [h2] at h23; exact h12.trans h23
        | s0 _ v3 =>
          dsimp only [Eq0P] at h23 ⊢
          have hNe3 : ¬ v3.propOf = none := fun h3 => by
            have := eq0_propOf_none_left h3 h23; rw [h2] at this; cases this
          obtain ⟨p3, h3⟩ := Option.ne_none_iff_exists'.mp hNe3
          have hProp23 := eqProp_of_eq0_propOf h2 h3 h23
          rw [h3]; exact h12.trans hProp23
  bij T2 h := by
    cases T2 with
    | prop p2 => exact IsSemBij.ofProp h.1 h.2
    | s0 _ v2 =>
      dsimp only [Eq0P] at h
      cases h2 : v2.propOf with
      | none => simp [h2] at h
      | some p2 =>
        simp only [h2] at h
        have hVal : ValEq0P (.prop p1) (.s0 _ v2) = (fun _ _ => True) := by
          funext x1 x2; simp [ValEq0P, h2]
        rw [hVal]
        exact IsSemBij.ofPropBij
          (Ty0OrP.propOf_bij (.prop p1) rfl) (v2.propOf_bij h2) h.1 h.2
  symmV T2 h x1 x2 := by
    cases T2 with
    | prop _ => exact Iff.rfl
    | s0 _ v2 =>
      dsimp only [Eq0P] at h
      cases h2 : v2.propOf with
      | none => simp [h2] at h
      | some _ => simp [ValEq0P, h2]
  transV T2 T3 h12 h23 x1 x2 x3 h1 h2 := by
    cases T2 with
    | prop _ =>
      cases T3 with
      | prop _ => trivial
      | s0 _ v3 =>
        dsimp only [Eq0P] at h23
        cases h3 : v3.propOf with
        | none => simp [h3] at h23
        | some _ => simp [ValEq0P, h3]
    | s0 _ v2 =>
      dsimp only [Eq0P] at h12
      cases h2P : v2.propOf with
      | none => simp [h2P] at h12
      | some _ =>
        cases T3 with
        | prop _ => trivial
        | s0 _ v3 =>
          dsimp only [Eq0P] at h23
          have hNe3 : ¬ v3.propOf = none := fun h3 => by
            have := eq0_propOf_none_left h3 h23; rw [h2P] at this; cases this
          obtain ⟨_, h3⟩ := Option.ne_none_iff_exists'.mp hNe3
          simp [ValEq0P, h3]
  triV T2 T3 h12 h23 x1 x2 x3 h1 h2 := by
    cases T2 with
    | prop _ =>
      cases T3 with
      | prop _ => trivial
      | s0 _ v3 =>
        dsimp only [Eq0P] at h23
        cases h3 : v3.propOf with
        | none => simp [h3] at h23
        | some _ => simp [ValEq0P, h3]
    | s0 _ v2 =>
      dsimp only [Eq0P] at h12
      cases h2P : v2.propOf with
      | none => simp [h2P] at h12
      | some _ =>
        cases T3 with
        | prop _ => trivial
        | s0 _ v3 =>
          dsimp only [Eq0P] at h23
          have hNe3 : ¬ v3.propOf = none := fun h3 => by
            have := eq0_propOf_none_left h3 h23; rw [h2P] at this; cases this
          obtain ⟨_, h3⟩ := Option.ne_none_iff_exists'.mp hNe3
          exact valEq0_of_propOf_some h2P h3 x2 x3

public def props0P_view {prog : CProgram} {A1 : SemType.{0}}
    (v1 : TyView0 prog A1) : Props0P (.s0 A1 v1) :=
  let ih := props0 v1
  { refl := ih.refl
    reflV := ih.reflV
    symm := fun T2 h => by
      cases T2 with
      | s0 _ v2 => exact ih.symm v2 h
      | prop p2 =>
        dsimp only [Eq0P] at h ⊢
        cases h1 : v1.propOf with
        | none => simp [h1] at h
        | some p1 => simp only [h1] at h ⊢; exact h.symm
    trans := fun T2 T3 h12 h23 => by
      cases T2 with
      | s0 _ v2 =>
        cases T3 with
        | s0 _ v3 => exact ih.trans v2 v3 h12 h23
        | prop p3 =>
          dsimp only [Eq0P] at h23 ⊢
          cases h2 : v2.propOf with
          | none => simp [h2] at h23
          | some p2 =>
            simp only [h2] at h23
            have hNe1 : ¬ v1.propOf = none := fun h1 => by
              have := eq0_propOf_none_right h1 h12; rw [h2] at this; cases this
            obtain ⟨p1, h1⟩ := Option.ne_none_iff_exists'.mp hNe1
            have hProp12 := eqProp_of_eq0_propOf h1 h2 h12
            rw [h1]; exact hProp12.trans h23
      | prop p2 =>
        dsimp only [Eq0P] at h12
        cases h1 : v1.propOf with
        | none => simp [h1] at h12
        | some p1 =>
          simp only [h1] at h12
          cases T3 with
          | prop p3 =>
            dsimp only [Eq0P] at h23 ⊢
            rw [h1]; exact h12.trans h23
          | s0 _ v3 =>
            dsimp only [Eq0P] at h23 ⊢
            cases h3 : v3.propOf with
            | none => simp [h3] at h23
            | some p3 =>
              simp only [h3] at h23
              exact eq0_of_propOf_some h1 h3 (h12.trans h23)
    bij := fun T2 h => by
      cases T2 with
      | s0 _ v2 => exact ih.bij v2 h
      | prop p2 =>
        dsimp only [Eq0P] at h
        cases h1 : v1.propOf with
        | none => simp [h1] at h
        | some p1 =>
          simp only [h1] at h
          have hVal : ValEq0P (.s0 A1 v1) (.prop p2) = (fun _ _ => True) := by
            funext x1 x2; simp [ValEq0P, h1]
          rw [hVal]
          exact IsSemBij.ofPropBij
            (v1.propOf_bij h1) (Ty0OrP.propOf_bij (.prop p2) rfl) h.1 h.2
    symmV := fun T2 h x1 x2 => by
      cases T2 with
      | s0 _ v2 => exact ih.symmV v2 h x1 x2
      | prop _ =>
        dsimp only [Eq0P] at h
        cases h1 : v1.propOf with
        | none => simp [h1] at h
        | some _ => simp [ValEq0P, h1]
    transV := fun T2 T3 h12 h23 x1 x2 x3 h1 h2 => by
      cases T2 with
      | s0 _ v2 =>
        cases T3 with
        | s0 _ v3 => exact ih.transV v2 v3 h12 h23 x1 x2 x3 h1 h2
        | prop _ =>
          dsimp only [Eq0P] at h23
          cases h2' : v2.propOf with
          | none => simp [h2'] at h23
          | some _ =>
            have hNe1 : ¬ v1.propOf = none := fun h1' => by
              have := eq0_propOf_none_right h1' h12
              rw [h2'] at this; cases this
            obtain ⟨_, h1'⟩ := Option.ne_none_iff_exists'.mp hNe1
            simp [ValEq0P, h1']
      | prop _ =>
        dsimp only [Eq0P] at h12
        cases h1' : v1.propOf with
        | none => simp [h1'] at h12
        | some _ =>
          cases T3 with
          | prop _ => simp [ValEq0P, h1']
          | s0 _ v3 =>
            dsimp only [Eq0P] at h23
            cases h3' : v3.propOf with
            | none => simp [h3'] at h23
            | some _ => exact valEq0_of_propOf_some h1' h3' x1 x3
    triV := fun T2 T3 h12 h23 x1 x2 x3 h1 h2 => by
      cases T2 with
      | s0 _ v2 =>
        cases T3 with
        | s0 _ v3 => exact ih.triV v2 v3 h12 h23 x1 x2 x3 h1 h2
        | prop _ =>
          dsimp only [Eq0P] at h23
          cases h2' : v2.propOf with
          | none => simp [h2'] at h23
          | some _ => simp [ValEq0P, h2']
      | prop _ =>
        dsimp only [Eq0P] at h12
        cases h1' : v1.propOf with
        | none => simp [h1'] at h12
        | some _ =>
          cases T3 with
          | prop _ => trivial
          | s0 _ v3 =>
            dsimp only [Eq0P] at h23
            cases h3' : v3.propOf with
            | none => simp [h3'] at h23
            | some _ => simp [ValEq0P, h3'] }

public theorem eq0P_propOf_iff {prog : CProgram} (T1 : Ty0OrP prog)
    (p1 : SemProp) (hP1 : T1.propOf = some p1) (T2 : Ty0OrP prog) :
    Eq0P T1 T2 ↔
      match T2.propOf with
      | some p2 => EqProp p1 p2
      | none => False := by
  cases T1 with
  | prop q1 =>
    simp only [Ty0OrP.propOf, Option.some.injEq] at hP1
    subst hP1
    cases T2 <;> simp [Eq0P, Ty0OrP.propOf]
  | s0 _ v1 =>
    simp only [Ty0OrP.propOf] at hP1
    cases T2 with
    | prop p2 => simp [Eq0P, Ty0OrP.propOf, hP1]
    | s0 _ v2 =>
      simp only [Eq0P, Ty0OrP.propOf]
      cases h2 : v2.propOf with
      | some p2 =>
        exact ⟨fun h => eqProp_of_eq0_propOf hP1 h2 h,
          fun h => eq0_of_propOf_some hP1 h2 h⟩
      | none =>
        exact ⟨fun h => by
            have := eq0_propOf_none_left h2 h; simp [hP1] at this,
          False.elim⟩

public theorem valEq0P_propOf_iff {prog : CProgram} (T1 : Ty0OrP prog)
    (p1 : SemProp) (hP1 : T1.propOf = some p1) (T2 : Ty0OrP prog)
    (hEq : Eq0P T1 T2) (x1 : T1.toSemType.Carrier)
    (x2 : T2.toSemType.Carrier) :
    ValEq0P T1 T2 x1 x2 ↔ True := by
  rw [eq0P_propOf_iff T1 p1 hP1 T2] at hEq
  cases T1 with
  | prop _ =>
    cases T2 with
    | prop _ => simp [ValEq0P]
    | s0 _ v2 =>
      simp only [Ty0OrP.propOf] at hEq
      cases h2 : v2.propOf with
      | none => simp [h2] at hEq
      | some _ => simp [ValEq0P, h2]
  | s0 _ v1 =>
    simp only [Ty0OrP.propOf] at hP1
    cases T2 with
    | prop _ => simp [ValEq0P, hP1]
    | s0 _ v2 =>
      simp only [Ty0OrP.propOf] at hEq
      cases h2 : v2.propOf with
      | none => simp [h2] at hEq
      | some _ =>
        simp only [ValEq0P]
        exact ⟨fun _ => trivial, fun _ => valEq0_of_propOf_some hP1 h2 x1 x2⟩

private theorem baseEq0_propOf_eq {prog : CProgram} {A1 A2 : SemType.{0}}
    {b1 : BaseView0 prog A1} {b2 : BaseView0 prog A2} (h : BaseEq0 b1 b2) :
    b1.propOf.isSome = b2.propOf.isSome := by
  have hBij := (propsBase0 b1).bij b2 h
  apply Bool.eq_iff_iff.mpr
  rw [← b1.isProp_iff_propOf, ← b2.isProp_iff_propOf]
  exact hBij.isPropIff

private theorem pred_trivial_iff_of_baseEq0 {prog : CProgram}
    {A1 A2 : SemType.{0}} {b1 : BaseView0 prog A1} {b2 : BaseView0 prog A2}
    (hB : BaseEq0 b1 b2) {P1 : A1.Carrier → SemProp}
    {P2 : A2.Carrier → SemProp}
    (hT1 : ∀ x1, EqProp SemProp.propTrue (P1 x1)) :
    (∀ x1 x2, BaseValEq0 b1 b2 x1 x2 → EqProp (P1 x1) (P2 x2)) ↔
      (∀ x2, EqProp SemProp.propTrue (P2 x2)) := by
  have hBij := (propsBase0 b1).bij b2 hB
  constructor
  · intro h x2
    obtain ⟨x1, hx⟩ := hBij.surj x2
    exact (hT1 x1).trans (h x1 x2 hx)
  · intro h x1 x2 _
    exact (hT1 x1).symm.trans (h x2)

private theorem predTrivial_of_asPi {prog : CProgram} :
    ∀ {A : SemType.{0}} {v : TyView0 prog A} {d : PiData0 prog (.s0 A v)},
      (Ty0OrP.s0 A v).asPi = some d →
      ∀ x, EqProp SemProp.propTrue (v.predFn x)
  | _, .base _, _, _ => fun _ => EqProp.refl _
  | _, .refine b P, d, h => by
    cases b with
    | piP0 p vB =>
      dsimp only [Ty0OrP.asPi, BaseView0.asPiRefine] at h
      split at h
      · rename_i hCond; exact hCond.2
      · cases h
    | pi00 vA vB =>
      dsimp only [Ty0OrP.asPi, BaseView0.asPiRefine] at h
      split at h
      · rename_i hCond; exact hCond.2
      · cases h
    | int _ | bool | unit | never | tuple _ _ | lift0 _ =>
      simp [Ty0OrP.asPi, BaseView0.asPiRefine] at h

private theorem predTrivial_of_asLift {prog : CProgram} :
    ∀ {A : SemType.{0}} {v : TyView0 prog A} {d : LiftData0 prog (.s0 A v)},
      (Ty0OrP.s0 A v).asLift = some d →
      ∀ x, EqProp SemProp.propTrue (v.predFn x)
  | _, .base _, _, _ => fun _ => EqProp.refl _
  | _, .refine b P, d, h => by
    cases b with
    | lift0 vA =>
      dsimp only [Ty0OrP.asLift, BaseView0.asLiftRefine] at h
      split at h
      · rename_i hCond; exact hCond
      · cases h
    | int _ | bool | unit | never | tuple _ _ | piP0 _ _ | pi00 _ _ =>
      simp [Ty0OrP.asLift, BaseView0.asLiftRefine] at h

private theorem baseView_propOf_none_of_asPi {prog : CProgram} :
    ∀ {A : SemType.{0}} {v : TyView0 prog A} {d : PiData0 prog (.s0 A v)},
      (Ty0OrP.s0 A v).asPi = some d → v.baseView.propOf = none
  | _, .base (.piP0 p vB), _, h => by
    dsimp only [Ty0OrP.asPi, BaseView0.asPi] at h
    split at h
    · cases h
    · rename_i hF
      cases hP : (BaseView0.piP0 p vB).propOf with
      | none => exact hP
      | some _ => exact False.elim (hF (by simp [hP]))
  | _, .base (.pi00 vA vB), _, h => by
    dsimp only [Ty0OrP.asPi, BaseView0.asPi] at h
    split at h
    · cases h
    · rename_i hF
      cases hP : (BaseView0.pi00 vA vB).propOf with
      | none => exact hP
      | some _ => exact False.elim (hF (by simp [hP]))
  | _, .refine (.piP0 p vB) P, _, h => by
    dsimp only [Ty0OrP.asPi, BaseView0.asPiRefine] at h
    split at h
    · rename_i hCond
      cases hP : (BaseView0.piP0 p vB).propOf with
      | none => exact hP
      | some _ => exact False.elim (hCond.1 (by simp [hP]))
    · cases h
  | _, .refine (.pi00 vA vB) P, _, h => by
    dsimp only [Ty0OrP.asPi, BaseView0.asPiRefine] at h
    split at h
    · rename_i hCond
      cases hP : (BaseView0.pi00 vA vB).propOf with
      | none => exact hP
      | some _ => exact False.elim (hCond.1 (by simp [hP]))
    · cases h
  | _, .base (.int _), _, h | _, .base .bool, _, h
  | _, .base .unit, _, h | _, .base .never, _, h
  | _, .base (.tuple _ _), _, h | _, .base (.lift0 _), _, h => by
    simp [Ty0OrP.asPi, BaseView0.asPi] at h
  | _, .refine (.int _) _, _, h | _, .refine .bool _, _, h
  | _, .refine .unit _, _, h | _, .refine .never _, _, h
  | _, .refine (.tuple _ _) _, _, h | _, .refine (.lift0 _) _, _, h => by
    simp [Ty0OrP.asPi, BaseView0.asPiRefine] at h

private theorem piData_eq_iff_baseEq0 {prog : CProgram}
    {A1 A2 : SemType.{0}} {v1 : TyView0 prog A1} {v2 : TyView0 prog A2}
    {d1 : PiData0 prog (.s0 A1 v1)} {d2 : PiData0 prog (.s0 A2 v2)}
    (hPi1 : (Ty0OrP.s0 A1 v1).asPi = some d1)
    (hPi2 : (Ty0OrP.s0 A2 v2).asPi = some d2) :
    BaseEq0 v1.baseView v2.baseView ↔
      (Eq0P d1.dom d2.dom ∧
        ∀ a1 a2, ValEq0P d1.dom d2.dom a1 a2 →
          Eq0P (.s0 (d1.cod a1).1 (d1.cod a1).2)
            (.s0 (d2.cod a2).1 (d2.cod a2).2)) := by
  cases v1 with
  | base b1 | refine b1 _ =>
    cases b1 with
    | int _ | bool | unit | never | tuple _ _ | lift0 _ =>
      simp [Ty0OrP.asPi, BaseView0.asPi, BaseView0.asPiRefine] at hPi1
    | piP0 p1 vB1 =>
      dsimp only [Ty0OrP.asPi, BaseView0.asPi, BaseView0.asPiRefine] at hPi1
      split at hPi1 <;> cases hPi1
      cases v2 with
      | base b2 | refine b2 _ =>
        cases b2 with
        | int _ | bool | unit | never | tuple _ _ | lift0 _ =>
          simp [Ty0OrP.asPi, BaseView0.asPi, BaseView0.asPiRefine] at hPi2
        | piP0 p2 vB2 =>
          dsimp only [Ty0OrP.asPi, BaseView0.asPi,
            BaseView0.asPiRefine] at hPi2
          split at hPi2 <;> cases hPi2
          simp [TyView0.baseView, BaseEq0, Eq0P, ValEq0P, Ty0OrP.toSemType]
        | pi00 vA2 vB2 =>
          dsimp only [Ty0OrP.asPi, BaseView0.asPi,
            BaseView0.asPiRefine] at hPi2
          split at hPi2 <;> cases hPi2
          simp [TyView0.baseView, BaseEq0, Eq0P, ValEq0P, Ty0OrP.toSemType]
    | pi00 vA1 vB1 =>
      dsimp only [Ty0OrP.asPi, BaseView0.asPi, BaseView0.asPiRefine] at hPi1
      split at hPi1 <;> cases hPi1
      cases v2 with
      | base b2 | refine b2 _ =>
        cases b2 with
        | int _ | bool | unit | never | tuple _ _ | lift0 _ =>
          simp [Ty0OrP.asPi, BaseView0.asPi, BaseView0.asPiRefine] at hPi2
        | piP0 p2 vB2 =>
          dsimp only [Ty0OrP.asPi, BaseView0.asPi,
            BaseView0.asPiRefine] at hPi2
          split at hPi2 <;> cases hPi2
          simp [TyView0.baseView, BaseEq0, Eq0P, ValEq0P, Ty0OrP.toSemType]
        | pi00 vA2 vB2 =>
          dsimp only [Ty0OrP.asPi, BaseView0.asPi,
            BaseView0.asPiRefine] at hPi2
          split at hPi2 <;> cases hPi2
          simp [TyView0.baseView, BaseEq0, Eq0P, ValEq0P, Ty0OrP.toSemType]

private theorem baseEq0_pi_asPi_some {prog : CProgram}
    {A1 A2 : SemType.{0}} {v1 : TyView0 prog A1} {v2 : TyView0 prog A2}
    {d1 : PiData0 prog (.s0 A1 v1)}
    (hPi1 : (Ty0OrP.s0 A1 v1).asPi = some d1)
    (hB : BaseEq0 v1.baseView v2.baseView)
    (hTr2 : ∀ x, EqProp SemProp.propTrue (v2.predFn x)) :
    ∃ d2, (Ty0OrP.s0 A2 v2).asPi = some d2 := by
  have hN1 := baseView_propOf_none_of_asPi hPi1
  have hPropEq := baseEq0_propOf_eq hB
  rw [hN1] at hPropEq
  have hN2 : v2.baseView.propOf = none := by
    cases hP : v2.baseView.propOf with
    | none => rfl
    | some _ => simp [hP] at hPropEq
  cases v1 with
  | base b1 | refine b1 _ =>
    cases b1 with
    | int _ | bool | unit | never | tuple _ _ | lift0 _ =>
      simp [Ty0OrP.asPi, BaseView0.asPi, BaseView0.asPiRefine] at hPi1
    | piP0 p1 vB1 =>
      cases v2 with
      | base b2 =>
        cases b2 <;> simp only [TyView0.baseView, BaseEq0] at hB hN2 <;>
          try exact False.elim hB
        all_goals
          dsimp only [Ty0OrP.asPi, BaseView0.asPi]
          split
          · rename_i hT; erw [hN2] at hT; cases hT
          · exact ⟨_, rfl⟩
      | refine b2 P2 =>
        cases b2 <;> simp only [TyView0.baseView, BaseEq0] at hB hN2 <;>
          try exact False.elim hB
        all_goals
          simp only [TyView0.predFn] at hTr2
          dsimp only [Ty0OrP.asPi, BaseView0.asPiRefine]
          split
          · exact ⟨_, rfl⟩
          · rename_i hF; exact False.elim (hF ⟨by erw [hN2]; decide, hTr2⟩)
    | pi00 vA1 vB1 =>
      cases v2 with
      | base b2 =>
        cases b2 <;> simp only [TyView0.baseView, BaseEq0] at hB hN2 <;>
          try exact False.elim hB
        all_goals
          dsimp only [Ty0OrP.asPi, BaseView0.asPi]
          split
          · rename_i hT; erw [hN2] at hT; cases hT
          · exact ⟨_, rfl⟩
      | refine b2 P2 =>
        cases b2 <;> simp only [TyView0.baseView, BaseEq0] at hB hN2 <;>
          try exact False.elim hB
        all_goals
          simp only [TyView0.predFn] at hTr2
          dsimp only [Ty0OrP.asPi, BaseView0.asPiRefine]
          split
          · exact ⟨_, rfl⟩
          · rename_i hF; exact False.elim (hF ⟨by erw [hN2]; decide, hTr2⟩)

public theorem eq0P_pi_iff {prog : CProgram} (T1 : Ty0OrP prog)
    (d1 : PiData0 prog T1) (hPi1 : T1.asPi = some d1) (T2 : Ty0OrP prog) :
    Eq0P T1 T2 ↔
      match T2.asPi with
      | some d2 =>
        Eq0P d1.dom d2.dom ∧
        ∀ a1 a2, ValEq0P d1.dom d2.dom a1 a2 →
          Eq0P (.s0 (d1.cod a1).1 (d1.cod a1).2)
            (.s0 (d2.cod a2).1 (d2.cod a2).2)
      | none => False := by
  have hN1 := Ty0OrP.asPi_propOf_none hPi1
  cases T1 with
  | prop _ => cases hPi1
  | s0 _ v1 =>
    have hT1 := predTrivial_of_asPi hPi1
    cases T2 with
    | prop _ =>
      simp only [Ty0OrP.propOf] at hN1
      simp only [Eq0P, hN1]
      exact ⟨False.elim, False.elim⟩
    | s0 _ v2 =>
      dsimp only [Eq0P]
      cases h2P : v2.propOf with
      | some _ =>
        have hPi2None : (Ty0OrP.s0 _ v2).asPi = none := by
          cases hA2 : (Ty0OrP.s0 _ v2).asPi with
          | none => rfl
          | some d2 =>
            have := Ty0OrP.asPi_propOf_none hA2
            simp [Ty0OrP.propOf, h2P] at this
        rw [hPi2None]
        have hL : ¬ Eq0 v1 v2 := fun hE => by
          have := eq0_propOf_none_right hN1 hE
          rw [h2P] at this; cases this
        simp [hL]
      | none =>
        rw [eq0_nonProp_iff v1 v2 hN1 h2P]
        constructor
        · rintro ⟨hB, hPred⟩
          have hT2 := (pred_trivial_iff_of_baseEq0 hB hT1).mp hPred
          obtain ⟨d2, hPi2⟩ := baseEq0_pi_asPi_some hPi1 hB hT2
          rw [hPi2]
          exact (piData_eq_iff_baseEq0 hPi1 hPi2).mp hB
        · intro hR
          cases hPi2 : (Ty0OrP.s0 _ v2).asPi with
          | none => rw [hPi2] at hR; cases hR
          | some d2 =>
            rw [hPi2] at hR
            have hB := (piData_eq_iff_baseEq0 hPi1 hPi2).mpr hR
            have hT2 := predTrivial_of_asPi hPi2
            exact ⟨hB, (pred_trivial_iff_of_baseEq0 hB hT1).mpr hT2⟩

public theorem valEq0P_pi_pi_iff {prog : CProgram} (T1 T2 : Ty0OrP prog)
    (d1 : PiData0 prog T1) (d2 : PiData0 prog T2)
    (hPi1 : T1.asPi = some d1) (hPi2 : T2.asPi = some d2)
    (x1 : T1.toSemType.Carrier) (x2 : T2.toSemType.Carrier) :
    ValEq0P T1 T2 x1 x2 ↔
      ∀ a1 a2, ValEq0P d1.dom d2.dom a1 a2 →
        ValEq0P (.s0 (d1.cod a1).1 (d1.cod a1).2)
          (.s0 (d2.cod a2).1 (d2.cod a2).2) (d1.apply x1 a1)
          (d2.apply x2 a2) := by
  have hN1 := Ty0OrP.asPi_propOf_none hPi1
  have hN2 := Ty0OrP.asPi_propOf_none hPi2
  cases T1 with
  | prop _ => cases hPi1
  | s0 _ v1 =>
    cases T2 with
    | prop _ => cases hPi2
    | s0 _ v2 =>
      dsimp only [ValEq0P]
      rw [valEq0_nonProp_iff v1 v2 x1 x2 hN1 hN2]
      cases v1 with
      | base b1 | refine b1 _ =>
        cases b1 with
        | int _ | bool | unit | never | tuple _ _ | lift0 _ =>
          simp [Ty0OrP.asPi, BaseView0.asPi, BaseView0.asPiRefine] at hPi1
        | piP0 p1 vB1 =>
          dsimp only [Ty0OrP.asPi, BaseView0.asPi,
            BaseView0.asPiRefine] at hPi1
          split at hPi1 <;> cases hPi1
          cases v2 with
          | base b2 | refine b2 _ =>
            cases b2 with
            | int _ | bool | unit | never | tuple _ _ | lift0 _ =>
              simp [Ty0OrP.asPi, BaseView0.asPi, BaseView0.asPiRefine] at hPi2
            | piP0 p2 vB2 =>
              dsimp only [Ty0OrP.asPi, BaseView0.asPi,
                BaseView0.asPiRefine] at hPi2
              split at hPi2 <;> cases hPi2
              simp [TyView0.baseView, TyView0.unrefineFn, BaseValEq0,
                Ty0OrP.toSemType, id]
            | pi00 vA2 vB2 =>
              dsimp only [Ty0OrP.asPi, BaseView0.asPi,
                BaseView0.asPiRefine] at hPi2
              split at hPi2 <;> cases hPi2
              simp [TyView0.baseView, TyView0.unrefineFn, BaseValEq0,
                Ty0OrP.toSemType, id]
        | pi00 vA1 vB1 =>
          dsimp only [Ty0OrP.asPi, BaseView0.asPi,
            BaseView0.asPiRefine] at hPi1
          split at hPi1 <;> cases hPi1
          cases v2 with
          | base b2 | refine b2 _ =>
            cases b2 with
            | int _ | bool | unit | never | tuple _ _ | lift0 _ =>
              simp [Ty0OrP.asPi, BaseView0.asPi, BaseView0.asPiRefine] at hPi2
            | piP0 p2 vB2 =>
              dsimp only [Ty0OrP.asPi, BaseView0.asPi,
                BaseView0.asPiRefine] at hPi2
              split at hPi2 <;> cases hPi2
              simp [TyView0.baseView, TyView0.unrefineFn, BaseValEq0,
                Ty0OrP.toSemType, id]
            | pi00 vA2 vB2 =>
              dsimp only [Ty0OrP.asPi, BaseView0.asPi,
                BaseView0.asPiRefine] at hPi2
              split at hPi2 <;> cases hPi2
              simp [TyView0.baseView, TyView0.unrefineFn, BaseValEq0,
                Ty0OrP.toSemType, id]

public theorem eq0P_lift_iff {prog : CProgram} (T1 : Ty0OrP prog)
    (d1 : LiftData0 prog T1) (hL1 : T1.asLift = some d1) (T2 : Ty0OrP prog) :
    Eq0P T1 T2 ↔
      match T2.asLift with
      | some d2 => Eq0P (.s0 d1.inner.1 d1.inner.2)
          (.s0 d2.inner.1 d2.inner.2)
      | none => False := by
  have hN1 := Ty0OrP.asLift_propOf_none hL1
  cases T1 with
  | prop _ => cases hL1
  | s0 _ v1 =>
    have hT1 := predTrivial_of_asLift hL1
    cases v1 with
    | base b1 =>
      cases b1 with
      | int _ | bool | unit | never | tuple _ _ | piP0 _ _ | pi00 _ _ =>
        simp [Ty0OrP.asLift, BaseView0.asLift] at hL1
      | lift0 vA1 =>
        cases hL1
        cases T2 with
        | prop _ =>
          simp only [Ty0OrP.propOf] at hN1
          simp only [Eq0P, hN1]
          exact ⟨False.elim, False.elim⟩
        | s0 _ v2 =>
          dsimp only [Eq0P]
          cases h2P : v2.propOf with
          | some _ =>
            have hL2None : (Ty0OrP.s0 _ v2).asLift = none := by
              cases hA2 : (Ty0OrP.s0 _ v2).asLift with
              | none => rfl
              | some d2 =>
                have := Ty0OrP.asLift_propOf_none hA2
                simp [Ty0OrP.propOf, h2P] at this
            rw [hL2None]
            have hL : ¬ Eq0 _ v2 := fun hE => by
              have := eq0_propOf_none_right hN1 hE
              rw [h2P] at this; cases this
            simp [hL]
          | none =>
            rw [eq0_nonProp_iff _ v2 hN1 h2P]
            cases v2 with
            | base b2 =>
              cases b2 with
              | lift0 vA2 =>
                simp only [TyView0.baseView, BaseEq0, Ty0OrP.asLift,
                  BaseView0.asLift, TyView0.predFn]
                exact ⟨And.left, fun hE => ⟨hE, fun _ _ _ => EqProp.refl _⟩⟩
              | _ =>
                simp [TyView0.baseView, BaseEq0, Ty0OrP.asLift,
                  BaseView0.asLift]
            | refine b2 P2 =>
              cases b2 with
              | int _ | bool | unit | never | tuple _ _ | piP0 _ _
              | pi00 _ _ =>
                simp [TyView0.baseView, BaseEq0, Ty0OrP.asLift,
                  BaseView0.asLiftRefine]
              | lift0 vA2 =>
                dsimp only [Ty0OrP.asLift, BaseView0.asLiftRefine,
                  TyView0.baseView, TyView0.predFn]
                split
                · rename_i d2 hCond
                  split at hCond
                  · cases hCond
                    constructor
                    · rintro ⟨hE, _⟩; exact hE
                    · intro hE
                      rename_i hP
                      exact ⟨hE, (pred_trivial_iff_of_baseEq0
                        (b1 := .lift0 vA1) (b2 := .lift0 vA2)
                        hE hT1).mpr hP⟩
                  · cases hCond
                · rename_i hNot
                  split at hNot
                  · cases hNot
                  · rename_i hNP
                    constructor
                    · rintro ⟨hE, hPred⟩
                      exact False.elim (hNP
                        ((pred_trivial_iff_of_baseEq0 (b1 := .lift0 vA1)
                          (b2 := .lift0 vA2) hE hT1).mp hPred))
                    · exact False.elim
    | refine b1 P1 =>
      cases b1 with
      | int _ | bool | unit | never | tuple _ _ | piP0 _ _ | pi00 _ _ =>
        simp [Ty0OrP.asLift, BaseView0.asLiftRefine] at hL1
      | lift0 vA1 =>
        dsimp only [Ty0OrP.asLift, BaseView0.asLiftRefine] at hL1
        split at hL1
        · cases hL1
          cases T2 with
          | prop _ =>
            simp only [Ty0OrP.propOf] at hN1
            simp only [Eq0P, hN1]
            exact ⟨False.elim, False.elim⟩
          | s0 _ v2 =>
            dsimp only [Eq0P]
            cases h2P : v2.propOf with
            | some _ =>
              have hL2None : (Ty0OrP.s0 _ v2).asLift = none := by
                cases hA2 : (Ty0OrP.s0 _ v2).asLift with
                | none => rfl
                | some d2 =>
                  have := Ty0OrP.asLift_propOf_none hA2
                  simp [Ty0OrP.propOf, h2P] at this
              rw [hL2None]
              have hL : ¬ Eq0 _ v2 := fun hE => by
                have := eq0_propOf_none_right hN1 hE
                rw [h2P] at this; cases this
              simp [hL]
            | none =>
              rw [eq0_nonProp_iff _ v2 hN1 h2P]
              cases v2 with
              | base b2 =>
                cases b2 with
                | lift0 vA2 =>
                  simp only [TyView0.baseView, BaseEq0, Ty0OrP.asLift,
                    BaseView0.asLift, TyView0.predFn]
                  exact ⟨And.left, fun hE => ⟨hE, (pred_trivial_iff_of_baseEq0
                    (b1 := .lift0 vA1) (b2 := .lift0 vA2) hE hT1).mpr
                    (fun _ => EqProp.refl _)⟩⟩
                | _ =>
                  simp [TyView0.baseView, BaseEq0, Ty0OrP.asLift,
                    BaseView0.asLift]
              | refine b2 P2 =>
                cases b2 with
                | int _ | bool | unit | never | tuple _ _ | piP0 _ _
                | pi00 _ _ =>
                  simp [TyView0.baseView, BaseEq0, Ty0OrP.asLift,
                    BaseView0.asLiftRefine]
                | lift0 vA2 =>
                  dsimp only [Ty0OrP.asLift, BaseView0.asLiftRefine,
                    TyView0.baseView, TyView0.predFn]
                  split
                  · rename_i d2 hCond
                    split at hCond
                    · cases hCond
                      constructor
                      · rintro ⟨hE, _⟩; exact hE
                      · intro hE
                        rename_i hP
                        exact ⟨hE, (pred_trivial_iff_of_baseEq0
                          (b1 := .lift0 vA1) (b2 := .lift0 vA2)
                          hE hT1).mpr hP⟩
                    · cases hCond
                  · rename_i hNot
                    split at hNot
                    · cases hNot
                    · rename_i hNP
                      constructor
                      · rintro ⟨hE, hPred⟩
                        exact False.elim (hNP
                          ((pred_trivial_iff_of_baseEq0 (b1 := .lift0 vA1)
                            (b2 := .lift0 vA2) hE hT1).mp hPred))
                      · exact False.elim
        · cases hL1

public theorem valEq0P_lift_lift_iff {prog : CProgram} (T1 T2 : Ty0OrP prog)
    (d1 : LiftData0 prog T1) (d2 : LiftData0 prog T2)
    (hL1 : T1.asLift = some d1) (hL2 : T2.asLift = some d2)
    (x1 : T1.toSemType.Carrier) (x2 : T2.toSemType.Carrier) :
    ValEq0P T1 T2 x1 x2 ↔
      ValEq0P (.s0 d1.inner.1 d1.inner.2) (.s0 d2.inner.1 d2.inner.2)
        (d1.unlift x1) (d2.unlift x2) := by
  have hN1 := Ty0OrP.asLift_propOf_none hL1
  have hN2 := Ty0OrP.asLift_propOf_none hL2
  cases T1 with
  | prop _ => cases hL1
  | s0 _ v1 =>
    cases T2 with
    | prop _ => cases hL2
    | s0 _ v2 =>
      dsimp only [Ty0OrP.toSemType] at x1 x2 d1 d2 hL1 hL2
      dsimp only [ValEq0P]
      rw [valEq0_nonProp_iff v1 v2 x1 x2 hN1 hN2]
      cases v1 with
      | base b1 =>
        cases b1 <;> try simp [Ty0OrP.asLift, BaseView0.asLift] at hL1
        subst hL1
        cases v2 with
        | base b2 =>
          cases b2 <;> try simp [Ty0OrP.asLift, BaseView0.asLift] at hL2
          subst hL2
          simp [TyView0.baseView, TyView0.unrefineFn, BaseValEq0, id]
        | refine b2 P2 =>
          cases b2 with
          | int _ | bool | unit | never | tuple _ _ | piP0 _ _ | pi00 _ _ =>
            simp [Ty0OrP.asLift, BaseView0.asLiftRefine] at hL2
          | lift0 vA2 =>
            dsimp only [Ty0OrP.asLift, BaseView0.asLiftRefine] at hL2
            split at hL2
            · cases hL2
              simp [TyView0.baseView, TyView0.unrefineFn, BaseValEq0]
            · cases hL2
      | refine b1 P1 =>
        cases b1 with
        | int _ | bool | unit | never | tuple _ _ | piP0 _ _ | pi00 _ _ =>
          simp [Ty0OrP.asLift, BaseView0.asLiftRefine] at hL1
        | lift0 vA1 =>
          dsimp only [Ty0OrP.asLift, BaseView0.asLiftRefine] at hL1
          split at hL1
          · cases hL1
            cases v2 with
            | base b2 =>
              cases b2 <;> try simp [Ty0OrP.asLift, BaseView0.asLift] at hL2
              subst hL2
              simp [TyView0.baseView, TyView0.unrefineFn, BaseValEq0, id]
            | refine b2 P2 =>
              cases b2 with
              | int _ | bool | unit | never | tuple _ _ | piP0 _ _
              | pi00 _ _ =>
                simp [Ty0OrP.asLift, BaseView0.asLiftRefine] at hL2
              | lift0 vA2 =>
                dsimp only [Ty0OrP.asLift, BaseView0.asLiftRefine] at hL2
                split at hL2
                · cases hL2
                  simp [TyView0.baseView, TyView0.unrefineFn, BaseValEq0]
                · cases hL2
          · cases hL1

/-! ### `Space 0` Universe Quotient -/

@[expose] public def NonPropEq0 {prog : CProgram}
    (t1 t2 : Space0Ty prog) : Prop :=
  BaseEq0 t1.2.baseView t2.2.baseView ∧
  (∀ x1 x2, BaseValEq0 t1.2.baseView t2.2.baseView x1 x2 →
    EqProp (TyView0.predFn t1.2 x1) (TyView0.predFn t2.2 x2)) ∧
  Eq0 t1.2 t2.2

public theorem nonPropEq0_refl {prog : CProgram} (t : Space0Ty prog) :
    NonPropEq0 t t := by
  have hB := (propsBase0 t.2.baseView).refl
  have hBij := (propsBase0 t.2.baseView).bij _ hB
  have hR := (propsBase0 t.2.baseView).reflV
  refine ⟨hB, ?_, (props0 t.2).refl⟩
  intro x1 x2 h12
  have hEq : x1 = x2 := hBij.leftUnique x1 x2 x2 h12 (hR x2)
  subst hEq
  exact EqProp.refl _

public theorem nonPropEq0_symm {prog : CProgram} {t1 t2 : Space0Ty prog}
    (h : NonPropEq0 t1 t2) : NonPropEq0 t2 t1 := by
  refine ⟨(propsBase0 t1.2.baseView).symm t2.2.baseView h.1, ?_,
    (props0 t1.2).symm t2.2 h.2.2⟩
  intro x2 x1 h21
  have h12 := ((propsBase0 t1.2.baseView).symmV t2.2.baseView h.1 x1 x2).mpr h21
  exact (h.2.1 x1 x2 h12).symm

public theorem nonPropEq0_trans {prog : CProgram}
    {t1 t2 t3 : Space0Ty prog}
    (h12 : NonPropEq0 t1 t2) (h23 : NonPropEq0 t2 t3) :
    NonPropEq0 t1 t3 := by
  have hB := (propsBase0 t1.2.baseView).trans t2.2.baseView t3.2.baseView
    h12.1 h23.1
  have hBij12 := (propsBase0 t1.2.baseView).bij t2.2.baseView h12.1
  refine ⟨hB, ?_, (props0 t1.2).trans t2.2 t3.2 h12.2.2 h23.2.2⟩
  intro x1 x3 h13
  obtain ⟨x2, hx12⟩ := hBij12.total x1
  have hx23 := (propsBase0 t1.2.baseView).triV t2.2.baseView t3.2.baseView
    h12.1 h23.1 x1 x2 x3 hx12 h13
  exact (h12.2.1 x1 x2 hx12).trans (h23.2.1 x2 x3 hx23)

public theorem nonPropEq0_to_eq0 {prog : CProgram} {t1 t2 : Space0Ty prog}
    (h : NonPropEq0 t1 t2) : Eq0 t1.2 t2.2 :=
  h.2.2

public theorem nonPropEq0_of_nonProp {prog : CProgram}
    {t1 t2 : Space0Ty prog} (h1 : t1.2.propOf = none)
    (h2 : t2.2.propOf = none) (h : Eq0 t1.2 t2.2) :
    NonPropEq0 t1 t2 := by
  have hNP := (eq0_nonProp_iff t1.2 t2.2 h1 h2).mp h
  exact ⟨hNP.1, hNP.2, h⟩

@[expose] public def space0Setoid (prog : CProgram) :
    Setoid (Space0Ty prog) where
  r := NonPropEq0
  iseqv :=
    { refl := nonPropEq0_refl
      symm := nonPropEq0_symm
      trans := nonPropEq0_trans }

@[expose] public def Space0Ty.baseOf {prog : CProgram} (t : Space0Ty prog) :
    Space0Ty prog :=
  ⟨t.2.baseType, .base t.2.baseView⟩

@[expose] public def Space0Ty.predFn {prog : CProgram} (t : Space0Ty prog) :
    t.baseOf.1.Carrier → SemProp :=
  t.2.predFn

@[expose] public def Space0Ty.unrefine {prog : CProgram} (t : Space0Ty prog) :
    t.1.Carrier → t.baseOf.1.Carrier :=
  t.2.unrefineFn

public theorem Space0Ty.baseOf_idem {prog : CProgram} (t : Space0Ty prog) :
    t.baseOf.baseOf = t.baseOf := rfl

public theorem Space0Ty.baseOf_propOf_none {prog : CProgram}
    {t : Space0Ty prog} (h : t.2.baseView.propOf = none) :
    t.baseOf.2.propOf = none := by
  simpa [Space0Ty.baseOf, TyView0.propOf] using h

@[expose] public def SemType.space0 (prog : CProgram) : SemType.{1} where
  Carrier := Quotient (space0Setoid prog)
  valRel c q :=
    (∃ bc, baseOfCVal c = some bc) ∧
    ∀ t : Space0Ty prog, Quotient.mk (space0Setoid prog) t = q →
      ∀ x : t.baseOf.1.Carrier, ∀ cv : CVal,
        t.baseOf.1.valRel cv x →
        ∃ cPred, PredOfCVal prog c cv cPred ∧
          (cPred = .propTrue → (t.predFn x).holds)
  realized _ :=
    ⟨.refineTy .unitTy { env := [], body := .isTrue (.boolLit false) },
      ⟨.unitTy, rfl⟩,
      fun _ _ _ cv _ =>
        ⟨.isTrue (.bool false),
          PredOfCVal.refineTrue (.isTrue _) (.unitTy cv)
            (.letIn (.refineMk (.var rfl)) (by
              have hS : shiftTerm 2 1
                  (CClosure.mk [] (.isTrue (.boolLit false))).body =
                  .isTrue (.boolLit false) := by
                simp only [CClosure.body_mk, shiftTerm]
              rw [hS]
              exact CEval.isTrue (.boolLit _ false))),
          fun h => by cases h⟩⟩

end

end Proof.Core



