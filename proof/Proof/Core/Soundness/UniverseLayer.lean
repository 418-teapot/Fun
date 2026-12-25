module

public import Proof.Core.Soundness.UniverseBase

namespace Proof.Core

open Fun.Core

noncomputable section

/-! ### Generic Stratified Universe Layer (`SemLayer` & `nextLayer`) -/

@[expose] public def SemType.embed.{u,
    v} (A : SemType.{u}) : SemType.{max u v} where
  Carrier := ULift.{v, u} A.Carrier
  valRel c x := A.valRel c x.down
  realized x := A.realized x.down

public theorem IsSemBij.embedLeft.{u, v, w} {A1 : SemType.{u}}
    {A2 : SemType.{v}} {R : A1.Carrier → A2.Carrier → Prop}
    (h : IsSemBij A1 A2 R) :
    IsSemBij (SemType.embed.{u, w} A1) A2 (fun x1 x2 => R x1.down x2) where
  leftUnique := by
    rintro ⟨a1⟩ ⟨a1'⟩ a2 h1 h2
    exact congrArg ULift.up (h.leftUnique a1 a1' a2 h1 h2)
  rightUnique := fun x1 a2 a2' h1 h2 => h.rightUnique x1.down a2 a2' h1 h2
  total x1 := h.total x1.down
  surj a2 := let ⟨a1, ha⟩ := h.surj a2; ⟨⟨a1⟩, ha⟩
  valRelIff x1 a2 ha := h.valRelIff x1.down a2 ha

public theorem IsSemBij.embedRight.{u, v, w} {A1 : SemType.{u}}
    {A2 : SemType.{v}} {R : A1.Carrier → A2.Carrier → Prop}
    (h : IsSemBij A1 A2 R) :
    IsSemBij A1 (SemType.embed.{v, w} A2) (fun x1 x2 => R x1 x2.down) where
  leftUnique := fun a1 a1' x2 h1 h2 => h.leftUnique a1 a1' x2.down h1 h2
  rightUnique := by
    rintro a1 ⟨a2⟩ ⟨a2'⟩ h1 h2
    exact congrArg ULift.up (h.rightUnique a1 a2 a2' h1 h2)
  total a1 := let ⟨a2, ha⟩ := h.total a1; ⟨⟨a2⟩, ha⟩
  surj x2 := h.surj x2.down
  valRelIff a1 x2 ha := h.valRelIff a1 x2.down ha

public structure PropView.{u} (Self : Type (u + 1)) (el : Self → SemType.{u})
    (T : Self) : Type u where
  prop    : SemProp
  bijProp : IsSemBij (el T) (SemType.ofProp prop) (fun _ _ => True)

public structure PiView.{u} (prog : CProgram) (Self : Type (u + 1))
    (el : Self → SemType.{u}) (T : Self) : Type (u + 1) where
  dom   : Self
  cod   : (el dom).Carrier → Self
  apply : (el T).Carrier → (a : (el dom).Carrier) → (el (cod a)).Carrier
  bijPi : IsSemBij (el T) (SemType.pi prog (el dom) (fun a => el (cod a)))
    (fun f g => ∀ a, apply f a = g.val a)

public structure SigmaView.{u} (Self : Type (u + 1)) (el : Self → SemType.{u})
    (T : Self) : Type (u + 1) where
  m1       : Mult
  m2       : Mult
  fstTy    : Self
  sndTy    : (el fstTy).Carrier → Self
  toPair   : (el T).Carrier → (a : (el fstTy).Carrier) × (el (sndTy a)).Carrier
  bijSigma : IsSemBij (el T)
    (SemType.sigma m1 m2 (el fstTy) (fun a => el (sndTy a)))
    (fun x p => toPair x = p)

public structure LiftView.{u} (Self : Type (u + 1)) (el : Self → SemType.{u})
    (T : Self) : Type (u + 1) where
  inner   : Self
  unlift  : (el T).Carrier → (el inner).Carrier
  bijLift : IsSemBij (el T) (SemType.lift.{u, u} (el inner))
    (fun x y => unlift x = y.down)

public structure SemLayer.{u} (prog : CProgram) : Type (u + 2) where
  Code    : Type (u + 1)
  el      : Code → SemType.{u}
  EqT     : Code → Code → Prop
  ValEq   : (T1 T2 : Code) → (el T1).Carrier → (el T2).Carrier → Prop
  asProp  : (T : Code) → Option (PropView Code el T)
  asPi    : (T : Code) → Option (PiView prog Code el T)
  asSigma : (T : Code) → Option (SigmaView Code el T)
  asLift  : (T : Code) → Option (LiftView Code el T)
  refl    : ∀ T, EqT T T
  reflV   : ∀ T x, ValEq T T x x
  symm    : ∀ T1 T2, EqT T1 T2 → EqT T2 T1
  trans   : ∀ T1 T2 T3, EqT T1 T2 → EqT T2 T3 → EqT T1 T3
  bij     : ∀ T1 T2, EqT T1 T2 → IsSemBij (el T1) (el T2) (ValEq T1 T2)
  symmV   : ∀ T1 T2, EqT T1 T2 → ∀ x1 x2, ValEq T1 T2 x1 x2 ↔ ValEq T2 T1 x2 x1
  transV  : ∀ T1 T2 T3, EqT T1 T2 → EqT T2 T3 → ∀ x1 x2 x3,
    ValEq T1 T2 x1 x2 → ValEq T2 T3 x2 x3 → ValEq T1 T3 x1 x3
  triV    : ∀ T1 T2 T3, EqT T1 T2 → EqT T2 T3 → ∀ x1 x2 x3,
    ValEq T1 T2 x1 x2 → ValEq T1 T3 x1 x3 → ValEq T2 T3 x2 x3
  viewTag   : Code → Nat
  tag_prop  : ∀ {T} (p : PropView Code el T), asProp T = some p → viewTag T = 1
  tag_pi    : ∀ {T} (pi : PiView prog Code el T), asPi T = some pi →
    viewTag T = 2
  tag_sigma : ∀ {T} (s : SigmaView Code el T), asSigma T = some s →
    viewTag T = 3
  tag_lift  : ∀ {T} (l : LiftView Code el T), asLift T = some l → viewTag T = 4
  eq_prop_iff : ∀ {T1 T2} (p1 : PropView Code el T1),
    asProp T1 = some p1 →
    (EqT T1 T2 ↔
      match asProp T2 with
      | some p2 =>
        (p1.prop.holds ↔ p2.prop.holds) ∧
        ∀ c, p1.prop.valRel c ↔ p2.prop.valRel c
      | none => False)
  valEq_prop : ∀ {T1 T2} (p1 : PropView Code el T1),
    asProp T1 = some p1 → EqT T1 T2 → ∀ x1 x2, ValEq T1 T2 x1 x2 ↔ True
  eq_pi_iff : ∀ {T1 T2} (pi1 : PiView prog Code el T1),
    asPi T1 = some pi1 →
    (EqT T1 T2 ↔
      match asPi T2 with
      | some pi2 =>
        EqT pi1.dom pi2.dom ∧
        ∀ a1 a2, ValEq pi1.dom pi2.dom a1 a2 → EqT (pi1.cod a1) (pi2.cod a2)
      | none => False)
  valEq_pi_pi : ∀ {T1 T2} (pi1 : PiView prog Code el T1)
    (pi2 : PiView prog Code el T2),
    asPi T1 = some pi1 → asPi T2 = some pi2 →
    ∀ x1 x2, ValEq T1 T2 x1 x2 ↔
      ∀ a1 a2, ValEq pi1.dom pi2.dom a1 a2 →
        ValEq (pi1.cod a1) (pi2.cod a2) (pi1.apply x1 a1) (pi2.apply x2 a2)
  eq_sigma_iff : ∀ {T1 T2} (s1 : SigmaView Code el T1),
    asSigma T1 = some s1 →
    (EqT T1 T2 ↔
      match asSigma T2 with
      | some s2 =>
        s1.m1 = s2.m1 ∧ s1.m2 = s2.m2 ∧ EqT s1.fstTy s2.fstTy ∧
        ∀ a1 a2, ValEq s1.fstTy s2.fstTy a1 a2 →
          EqT (s1.sndTy a1) (s2.sndTy a2)
      | none => False)
  valEq_sigma_sigma : ∀ {T1 T2} (s1 : SigmaView Code el T1)
    (s2 : SigmaView Code el T2),
    asSigma T1 = some s1 → asSigma T2 = some s2 →
    ∀ x1 x2, ValEq T1 T2 x1 x2 ↔
      s1.m1 = s2.m1 ∧ s1.m2 = s2.m2 ∧
      ValEq s1.fstTy s2.fstTy (s1.toPair x1).1 (s2.toPair x2).1 ∧
      ValEq (s1.sndTy (s1.toPair x1).1) (s2.sndTy (s2.toPair x2).1)
        (s1.toPair x1).2 (s2.toPair x2).2
  eq_lift_iff : ∀ {T1 T2} (l1 : LiftView Code el T1),
    asLift T1 = some l1 →
    (EqT T1 T2 ↔
      match asLift T2 with
      | some l2 => EqT l1.inner l2.inner
      | none => False)
  valEq_lift_lift : ∀ {T1 T2} (l1 : LiftView Code el T1)
    (l2 : LiftView Code el T2),
    asLift T1 = some l1 → asLift T2 = some l2 →
    ∀ x1 x2, ValEq T1 T2 x1 x2 ↔
      ValEq l1.inner l2.inner (l1.unlift x1) (l2.unlift x2)

public theorem SemLayer.asProp_none_of_ne.{u} {prog : CProgram}
    (L : SemLayer.{u} prog) {T : L.Code} (h : L.viewTag T ≠ 1) :
    L.asProp T = none := by
  cases hP : L.asProp T with
  | none => rfl
  | some p => exact False.elim (h (L.tag_prop p hP))

public theorem SemLayer.asPi_none_of_ne.{u} {prog : CProgram}
    (L : SemLayer.{u} prog) {T : L.Code} (h : L.viewTag T ≠ 2) :
    L.asPi T = none := by
  cases hP : L.asPi T with
  | none => rfl
  | some p => exact False.elim (h (L.tag_pi p hP))

public theorem SemLayer.asSigma_none_of_ne.{u} {prog : CProgram}
    (L : SemLayer.{u} prog) {T : L.Code} (h : L.viewTag T ≠ 3) :
    L.asSigma T = none := by
  cases hP : L.asSigma T with
  | none => rfl
  | some p => exact False.elim (h (L.tag_sigma p hP))

public theorem SemLayer.asLift_none_of_ne.{u} {prog : CProgram}
    (L : SemLayer.{u} prog) {T : L.Code} (h : L.viewTag T ≠ 4) :
    L.asLift T = none := by
  cases hP : L.asLift T with
  | none => rfl
  | some p => exact False.elim (h (L.tag_lift p hP))

public theorem props0P {prog : CProgram} : (T : Ty0OrP prog) → Props0P prog T
  | .prop p => props0P_prop p
  | .s0 _ v => props0P_view v

@[expose] public def layer0AsProp {prog : CProgram} (T : Ty0OrP prog) :
    Option (PropView (Ty0OrP prog) Ty0OrP.toSemType T) :=
  match h : T.propOf with
  | none => none
  | some p => some
      { prop := p
        bijProp := Ty0OrP.propOf_bij T h }

@[expose] public def layer0AsPi {prog : CProgram} (T : Ty0OrP prog) :
    Option (PiView prog (Ty0OrP prog) Ty0OrP.toSemType T) :=
  match h : T.asPi with
  | none => none
  | some ⟨A, B⟩ => some
      { dom := A
        cod := fun a => .s0 (B a).1 (B a).2
        apply := fun f a => (Ty0OrP.asPi_eq h ▸ f).val a
        bijPi := by
          have hEq := Ty0OrP.asPi_eq h
          suffices ∀ (S : SemType.{0})
              (e : S = SemType.pi prog A.toSemType (fun a => (B a).1)),
              IsSemBij S (SemType.pi prog A.toSemType (fun a => (B a).1))
                (fun f g => ∀ a, (e ▸ f).val a = g.val a) from this _ hEq
          intro S e; subst e
          exact (IsSemBij.refl _).congr (fun f g =>
            ⟨fun hEq a => hEq ▸ rfl, fun hF => Subtype.ext (funext hF)⟩) }

@[expose] public def layer0AsSigma {prog : CProgram} (T : Ty0OrP prog) :
    Option (SigmaView (Ty0OrP prog) Ty0OrP.toSemType T) :=
  match h : T.asSigma with
  | none => none
  | some ⟨m1, m2, A, B⟩ => some
      { m1 := m1
        m2 := m2
        fstTy := .s0 A.1 A.2
        sndTy := B
        toPair := fun x =>
          (Ty0OrP.asSigma_eq h ▸ x :
            (SemType.sigma m1 m2 A.1 (fun a => (B a).toSemType)).Carrier)
        bijSigma := by
          have hEq := Ty0OrP.asSigma_eq h
          suffices ∀ (S : SemType.{0})
              (e : S = SemType.sigma m1 m2 A.1 (fun a => (B a).toSemType)),
              IsSemBij S (SemType.sigma m1 m2 A.1 (fun a => (B a).toSemType))
                (fun x p => (e ▸ x) = p) from this _ hEq
          intro S e; subst e
          exact IsSemBij.refl _ }

@[expose] public def layer0AsLift {prog : CProgram} (T : Ty0OrP prog) :
    Option (LiftView (Ty0OrP prog) Ty0OrP.toSemType T) :=
  match h : T.asLift with
  | none => none
  | some A => some
      { inner := .s0 A.1 A.2
        unlift := fun x => (Ty0OrP.asLift_eq h ▸ x).down
        bijLift := by
          have hEq := Ty0OrP.asLift_eq h
          suffices ∀ (S : SemType.{0}) (e : S = SemType.lift.{0, 0} A.1),
              IsSemBij S (SemType.lift.{0, 0} A.1)
                (fun x y => (e ▸ x).down = y.down) from this _ hEq
          intro S e; subst e
          exact (IsSemBij.refl _).congr (fun x y => by
            cases x; cases y; exact ⟨fun h => by cases h; rfl, fun h =>
              by cases h; rfl⟩) }

public theorem layer0AsProp_map_prop {prog : CProgram} (T : Ty0OrP prog) :
    (layer0AsProp T).map PropView.prop = T.propOf := by
  dsimp only [layer0AsProp]
  split
  · rename_i h; exact h.symm
  · rename_i p h; exact h.symm

@[expose] public def layer0 (prog : CProgram) : SemLayer.{0} prog where
  Code := Ty0OrP prog
  el := Ty0OrP.toSemType
  EqT := Eq0P
  ValEq := ValEq0P
  asProp := layer0AsProp
  asPi := layer0AsPi
  asSigma := layer0AsSigma
  asLift := layer0AsLift
  refl T := (props0P T).refl
  reflV T x := (props0P T).reflV x
  symm T1 T2 h := (props0P T1).symm T2 h
  trans T1 T2 T3 h1 h2 := (props0P T1).trans T2 T3 h1 h2
  bij T1 T2 h := (props0P T1).bij T2 h
  symmV T1 T2 h x1 x2 := (props0P T1).symmV T2 h x1 x2
  transV T1 T2 T3 h1 h2 x1 x2 x3 := (props0P T1).transV T2 T3 h1 h2 x1 x2 x3
  triV T1 T2 T3 h1 h2 x1 x2 x3 := (props0P T1).triV T2 T3 h1 h2 x1 x2 x3
  viewTag T :=
    if T.propOf.isSome then 1
    else if T.asPi.isSome then 2
    else if T.asSigma.isSome then 3
    else if T.asLift.isSome then 4
    else 0
  tag_prop {T} _ h := by
    dsimp only [layer0AsProp] at h
    split at h
    · cases h
    · rename_i p hP; simp [hP]
  tag_pi {T} _ h := by
    dsimp only [layer0AsPi] at h
    split at h
    · cases h
    · rename_i A B hPi
      have hNone := Ty0OrP.asPi_propOf_none hPi
      simp [hNone, hPi]
  tag_sigma {T} _ h := by
    cases T with
    | prop _ => simp [layer0AsSigma, Ty0OrP.asSigma] at h
    | s0 _ v =>
      cases v <;> simp [layer0AsSigma, Ty0OrP.asSigma] at h
      all_goals simp [Ty0OrP.propOf, TyView0.propOf, Ty0OrP.asPi,
        Ty0OrP.asSigma]
  tag_lift {T} _ h := by
    cases T with
    | prop _ => simp [layer0AsLift, Ty0OrP.asLift] at h
    | s0 _ v =>
      cases v <;> simp [layer0AsLift, Ty0OrP.asLift] at h
      simp [Ty0OrP.propOf, TyView0.propOf, Ty0OrP.asPi, Ty0OrP.asSigma,
        Ty0OrP.asLift]
  eq_prop_iff {T1 T2} p1 hP1 := by
    dsimp only [layer0AsProp] at hP1
    split at hP1
    · cases hP1
    · rename_i q1 hQ1
      cases hP1
      rw [eq0P_propOf_iff T1 q1 hQ1 T2]
      dsimp only [layer0AsProp]
      split
      · rename_i _ p2 hS
        split at hS
        · cases hS
        · rename_i q2 hQ2; cases hS; dsimp only [Eq0P_prop]; rw [hQ2]
      · rename_i _ hN
        split at hN
        · rename_i hQ2; dsimp only [Eq0P_prop]; rw [hQ2]
        · cases hN
  valEq_prop {T1 T2} p1 hP1 _ x1 x2 := by
    dsimp only [layer0AsProp] at hP1
    split at hP1
    · cases hP1
    · rename_i q1 hQ1
      cases hP1
      exact valEq0P_propOf_iff T1 q1 hQ1 T2 x1 x2
  eq_pi_iff {T1 T2} pi1 hPi1 := by
    dsimp only [layer0AsPi] at hPi1
    split at hPi1
    · cases hPi1
    · rename_i A1 B1 hA1
      cases hPi1
      rw [eq0P_pi_iff T1 A1 B1 hA1 T2]
      dsimp only [layer0AsPi]
      split
      · rename_i _ pi2 hS
        split at hS
        · cases hS
        · rename_i A2 B2 hA2; cases hS; dsimp only [pi0EqAux]; rw [hA2]
      · rename_i _ hN
        split at hN
        · rename_i hA2; dsimp only [pi0EqAux]; rw [hA2]
        · cases hN
  valEq_pi_pi {T1 T2} pi1 pi2 hPi1 hPi2 x1 x2 := by
    dsimp only [layer0AsPi] at hPi1 hPi2
    split at hPi1
    · cases hPi1
    · rename_i A1 B1 hA1
      cases hPi1
      split at hPi2
      · cases hPi2
      · rename_i A2 B2 hA2
        cases hPi2
        exact valEq0P_pi_pi_iff T1 A1 T2 A2 B1 B2 hA1 hA2 x1 x2
  eq_sigma_iff {T1 T2} s1 hSig1 := by
    dsimp only [layer0AsSigma] at hSig1
    split at hSig1
    · cases hSig1
    · rename_i m1 m2 A1 B1 hA1
      cases hSig1
      rw [eq0P_sigma_iff T1 m1 m2 A1 B1 hA1 T2]
      dsimp only [sig0EqAux, layer0AsSigma]
      cases T2 with
      | prop _ => exact Iff.rfl
      | s0 _ v2 => cases v2 <;> exact Iff.rfl
  valEq_sigma_sigma {T1 T2} s1 s2 hSig1 hSig2 x1 x2 := by
    dsimp only [layer0AsSigma] at hSig1 hSig2
    split at hSig1
    · cases hSig1
    · rename_i m1 m2 A1 B1 hA1
      cases hSig1
      split at hSig2
      · cases hSig2
      · rename_i m1' m2' A2 B2 hA2
        cases hSig2
        exact valEq0P_sigma_sigma_iff T1 T2 m1 m2 m1' m2' A1 A2 B1 B2 hA1 hA2 x1
          x2
  eq_lift_iff {T1 T2} l1 hL1 := by
    dsimp only [layer0AsLift] at hL1
    split at hL1
    · cases hL1
    · rename_i A1 hA1
      cases hL1
      cases T1 with
      | prop _ => cases hA1
      | s0 _ v1 =>
        cases v1 <;> simp only [Ty0OrP.asLift] at hA1 <;> cases hA1
        dsimp only [Eq0P, Eq0, layer0AsLift]
        cases T2 with
        | prop _ => exact Iff.rfl
        | s0 _ v2 => cases v2 <;> exact Iff.rfl
  valEq_lift_lift {T1 T2} l1 l2 hL1 hL2 x1 x2 := by
    dsimp only [layer0AsLift] at hL1 hL2
    split at hL1
    · cases hL1
    · rename_i A1 hA1
      cases hL1
      split at hL2
      · cases hL2
      · rename_i A2 hA2
        cases hL2
        cases T1 with
        | prop _ => cases hA1
        | s0 _ v1 =>
          cases v1 <;> simp only [Ty0OrP.asLift] at hA1 <;> cases hA1
          cases T2 with
          | prop _ => cases hA2
          | s0 _ v2 =>
            cases v2 <;> simp only [Ty0OrP.asLift] at hA2 <;> cases hA2
            dsimp only [ValEq0P, Ty0OrP.toSemType] at x1 ⊢
            rw [ValEq0.eq_def]
            rfl

mutual
  public inductive NextView.{u} (prog : CProgram) (L : SemLayer.{u} prog)
      (Atom : Type (u + 1)) (elAtom : Atom → SemType.{u + 1}) :
      SemType.{u + 1} → Type (u + 2) where
    | atom  (a : Atom) : NextView prog L Atom elAtom (elAtom a)
    | pi    {A : SemType.{u + 1}} {B : A.Carrier → SemType.{u + 1}}
        (vA : NextCode prog L Atom elAtom A)
        (vB : (a : A.Carrier) → NextCode prog L Atom elAtom (B a)) :
        NextView prog L Atom elAtom (SemType.pi prog A B)
    | sigma (m1 m2 : Mult) {A : SemType.{u + 1}}
        {B : A.Carrier → SemType.{u + 1}}
        (vA : NextCode prog L Atom elAtom A)
        (vB : (a : A.Carrier) → NextCode prog L Atom elAtom (B a)) :
        NextView prog L Atom elAtom (SemType.sigma m1 m2 A B)
    | lift  {A : SemType.{u + 1}}
        (vA : NextCode prog L Atom elAtom A) :
        NextView prog L Atom elAtom (SemType.lift.{u + 1, u + 1} A)

  public inductive NextCode.{u} (prog : CProgram) (L : SemLayer.{u} prog)
      (Atom : Type (u + 1)) (elAtom : Atom → SemType.{u + 1}) :
      SemType.{u + 1} → Type (u + 2) where
    | lower (p : L.Code) :
        NextCode prog L Atom elAtom (SemType.embed.{u, u + 1} (L.el p))
    | up    {A : SemType.{u + 1}}
        (v : NextView prog L Atom elAtom A) :
        NextCode prog L Atom elAtom A
end

public abbrev NextCodeTy.{u} (prog : CProgram) (L : SemLayer.{u} prog)
    (Atom : Type (u + 1)) (elAtom : Atom → SemType.{u + 1}) : Type (u + 2) :=
  (A : SemType.{u + 1}) × NextCode prog L Atom elAtom A

public abbrev NextSpaceTy.{u} (prog : CProgram) (L : SemLayer.{u} prog)
    (Atom : Type (u + 1)) (elAtom : Atom → SemType.{u + 1}) : Type (u + 2) :=
  (A : SemType.{u + 1}) × NextView prog L Atom elAtom A

mutual
  @[expose] public def nextViewPropOf.{u} {prog : CProgram} {L : SemLayer.{u}
      prog}
      {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}} :
      {A : SemType.{u + 1}} → NextView prog L Atom elAtom A → Option SemProp
    | _, .atom _ => none
    | _, .pi (A := A) _ vB =>
      open Classical in
      if h : ∀ a, (nextCodePropOf (vB a)).isSome then
        some (SemProp.pi prog A (fun a => (nextCodePropOf (vB a)).get (h a)))
      else none
    | _, .sigma _ _ _ _ => none
    | _, .lift _ => none

  @[expose] public def nextCodePropOf.{u} {prog : CProgram} {L : SemLayer.{u}
      prog}
      {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}} :
      {A : SemType.{u + 1}} → NextCode prog L Atom elAtom A → Option SemProp
    | _, .lower p => (L.asProp p).map PropView.prop
    | _, .up v => nextViewPropOf v
end

mutual
  public theorem nextViewPropOf_bij.{u} {prog : CProgram} {L : SemLayer.{u}
      prog}
      {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}} :
      ∀ {A : SemType.{u + 1}} (v : NextView prog L Atom elAtom A) {p : SemProp},
        nextViewPropOf v = some p →
        IsSemBij A (SemType.ofProp p) (fun _ _ => True)
    | _, .atom _, _, h => by cases h
    | _, .sigma _ _ _ _, _, h => by cases h
    | _, .lift _, _, h => by cases h
    | _, .pi (A := D) _ vB, p, h => by
      unfold nextViewPropOf at h
      split at h
      · rename_i hAll
        cases h
        exact IsSemBij.pi_ofProp (fun a =>
          nextCodePropOf_bij (vB a) (Option.some_get (hAll a)).symm)
      · cases h

  public theorem nextCodePropOf_bij.{u} {prog : CProgram} {L : SemLayer.{u}
      prog}
      {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}} :
      ∀ {A : SemType.{u + 1}} (v : NextCode prog L Atom elAtom A) {p : SemProp},
        nextCodePropOf v = some p →
        IsSemBij A (SemType.ofProp p) (fun _ _ => True)
    | _, .lower p0, p, h => by
      dsimp only [nextCodePropOf] at h
      cases hP : L.asProp p0 with
      | none => rw [hP] at h; cases h
      | some pv =>
        rw [hP] at h; cases h
        exact IsSemBij.embedLeft pv.bijProp
    | _, .up v, p, h => nextViewPropOf_bij v h
end

@[expose] public def nextAsProp.{u} {prog : CProgram} {L : SemLayer.{u} prog}
    {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}} :
    (T : NextCodeTy prog L Atom elAtom) →
    Option (PropView (NextCodeTy prog L Atom elAtom) Sigma.fst T)
  | ⟨_, .lower p⟩ =>
    (L.asProp p).map (fun pv =>
      { prop := pv.prop
        bijProp := IsSemBij.embedLeft pv.bijProp })
  | ⟨_, .up v⟩ =>
    match h : nextViewPropOf v with
    | none => none
    | some p => some
        { prop := p
          bijProp := nextViewPropOf_bij v h }

@[expose] public def nextAsPi.{u} {prog : CProgram} {L : SemLayer.{u} prog}
    {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}} :
    (T : NextCodeTy prog L Atom elAtom) →
    Option (PiView prog (NextCodeTy prog L Atom elAtom) Sigma.fst T)
  | ⟨_, .lower p⟩ =>
    (L.asPi p).map (fun pv =>
      { dom := ⟨_, .lower pv.dom⟩
        cod := fun a => ⟨_, .lower (pv.cod a.down)⟩
        apply := fun f a => ULift.up (pv.apply f.down a.down)
        bijPi := by
          have h1 := pv.bijPi
          have h2 : IsSemBij (SemType.pi prog (L.el pv.dom) (fun a =>
            L.el (pv.cod a)))
              (SemType.pi prog (SemType.embed.{u, u + 1} (L.el pv.dom))
                (fun a => SemType.embed.{u, u + 1} (L.el (pv.cod a.down))))
              (fun g1 g2 => ∀ a : (SemType.embed.{u,
                u + 1} (L.el pv.dom)).Carrier,
                g1.val a.down = (g2.val a).down) := by
            have hRaw := IsSemBij.pi (prog := prog)
              (A1 := L.el pv.dom) (B1 := fun a => L.el (pv.cod a))
              (A2 := SemType.embed.{u, u + 1} (L.el pv.dom))
              (B2 := fun a => SemType.embed.{u, u + 1} (L.el (pv.cod a.down)))
              (RA := fun a1 a2 => a1 = a2.down)
              (RB := fun a1 a2 x1 x2 => ∃ h : a1 = a2.down, (h ▸ x1) = x2.down)
              (IsSemBij.embedRight (IsSemBij.refl (L.el pv.dom)))
              (fun a1 a2 (h : a1 = a2.down) => by
                rcases a2 with ⟨a2⟩; dsimp only at h; subst h
                exact (IsSemBij.embedRight (IsSemBij.refl (L.el (pv.cod
                  a1)))).congr
                  (fun _ _ => ⟨fun hx => ⟨rfl, hx⟩, fun ⟨_, hx⟩ => hx⟩))
            refine hRaw.congr (fun g1 g2 => ?_)
            constructor
            · intro h a
              obtain ⟨_, hx⟩ := h a.down a rfl
              exact hx
            · intro h a1 a2 ha
              rcases a2 with ⟨a2⟩; dsimp only at ha; subst ha
              exact ⟨rfl, h ⟨a1⟩⟩
          refine (IsSemBij.embedLeft (h1.trans h2)).congr (fun f g2 => ?_)
          constructor
          · rintro ⟨g1, hfg, hgg⟩ a
            exact ULift.ext ((hfg a.down).trans (hgg a))
          · intro h
            obtain ⟨g1, hg1⟩ := h1.total f.down
            exact ⟨g1, hg1, fun a =>
              (hg1 a.down).symm.trans (congrArg ULift.down (h a))⟩ })
  | ⟨_, .up v⟩ =>
    match v with
    | .pi vA vB =>
      open Classical in
      if ∀ a, (nextCodePropOf (vB a)).isSome then none
      else some
        { dom := ⟨_, vA⟩
          cod := fun a => ⟨_, vB a⟩
          apply := fun f a => f.val a
          bijPi := (IsSemBij.refl _).congr (fun f g =>
            ⟨fun h a => h ▸ rfl, fun h => Subtype.ext (funext h)⟩) }
    | _ => none

public theorem nextAsProp_up_map_prop.{u} {prog : CProgram} {L : SemLayer.{u}
    prog}
    {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}}
    {A : SemType.{u + 1}} (v : NextView prog L Atom elAtom A) :
    (nextAsProp ⟨A, .up v⟩).map PropView.prop = nextViewPropOf v := by
  dsimp only [nextAsProp]
  split
  · rename_i h; exact h.symm
  · rename_i p h; exact h.symm

public theorem nextAsProp_up_eq_some.{u} {prog : CProgram} {L : SemLayer.{u}
    prog}
    {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}}
    {A : SemType.{u + 1}} (v : NextView prog L Atom elAtom A) {p : SemProp}
    (hSome : nextViewPropOf v = some p) :
    nextAsProp ⟨A, .up v⟩ =
      some { prop := p, bijProp := nextViewPropOf_bij v hSome } := by
  dsimp only [nextAsProp]
  split
  · rename_i hN; rw [hSome] at hN; cases hN
  · rename_i q hEq; rw [hSome] at hEq; cases hEq; rfl

public theorem nextAsPi_up_pi_eq_some.{u} {prog : CProgram} {L : SemLayer.{u}
    prog}
    {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}}
    {D : SemType.{u + 1}} {C : D.Carrier → SemType.{u + 1}}
    (vA : NextCode prog L Atom elAtom D)
    (vB : (a : D.Carrier) → NextCode prog L Atom elAtom (C a))
    (hNone : nextViewPropOf (.pi vA vB) = none) :
    nextAsPi ⟨_, .up (.pi vA vB)⟩ = some
      { dom := ⟨_, vA⟩
        cod := fun a => ⟨_, vB a⟩
        apply := fun f a => f.val a
        bijPi := (IsSemBij.refl _).congr (fun _ _ =>
          ⟨fun h _ => h ▸ rfl, fun h => Subtype.ext (funext h)⟩) } := by
  unfold nextViewPropOf at hNone
  split at hNone
  · cases hNone
  · rename_i hNot
    dsimp only [nextAsPi]
    split
    · exact False.elim (hNot ‹_›)
    · rfl

public theorem nextAsPi_up_pi_eq_none.{u} {prog : CProgram} {L : SemLayer.{u}
    prog}
    {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}}
    {D : SemType.{u + 1}} {C : D.Carrier → SemType.{u + 1}}
    (vA : NextCode prog L Atom elAtom D)
    (vB : (a : D.Carrier) → NextCode prog L Atom elAtom (C a))
    {p : SemProp} (hSome : nextViewPropOf (.pi vA vB) = some p) :
    nextAsPi ⟨_, .up (.pi vA vB)⟩ = none := by
  unfold nextViewPropOf at hSome
  split at hSome
  · rename_i hAll
    dsimp only [nextAsPi]
    split
    · rfl
    · rename_i hNot; exact False.elim (hNot hAll)
  · cases hSome

public theorem nextViewPropOf_none_of_asPi.{u} {prog : CProgram}
    {L : SemLayer.{u} prog} {Atom : Type (u + 1)} {elAtom : Atom →
      SemType.{u + 1}}
    {D : SemType.{u + 1}} {C : D.Carrier → SemType.{u + 1}}
    (vA : NextCode prog L Atom elAtom D)
    (vB : (a : D.Carrier) → NextCode prog L Atom elAtom (C a))
    {pi : PiView prog (NextCodeTy prog L Atom elAtom) Sigma.fst ⟨_, .up (.pi vA
      vB)⟩}
    (hPi : nextAsPi ⟨_, .up (.pi vA vB)⟩ = some pi) :
    nextViewPropOf (.pi vA vB) = none := by
  cases hP : nextViewPropOf (.pi vA vB) with
  | none => rfl
  | some p => rw [nextAsPi_up_pi_eq_none vA vB hP] at hPi; cases hPi

@[expose] public def nextAsSigma.{u} {prog : CProgram} {L : SemLayer.{u} prog}
    {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}} :
    (T : NextCodeTy prog L Atom elAtom) →
    Option (SigmaView (NextCodeTy prog L Atom elAtom) Sigma.fst T)
  | ⟨_, .up (.sigma m1 m2 vA vB)⟩ =>
    some
      { m1 := m1
        m2 := m2
        fstTy := ⟨_, vA⟩
        sndTy := fun a => ⟨_, vB a⟩
        toPair := id
        bijSigma := IsSemBij.refl _ }
  | ⟨_, .lower p⟩ =>
    (L.asSigma p).map (fun sv =>
      { m1 := sv.m1
        m2 := sv.m2
        fstTy := ⟨_, .lower sv.fstTy⟩
        sndTy := fun a => ⟨_, .lower (sv.sndTy a.down)⟩
        toPair := fun x =>
          ⟨ULift.up (sv.toPair x.down).1, ULift.up (sv.toPair x.down).2⟩
        bijSigma := by
          have h1 := sv.bijSigma
          have h2 : IsSemBij
              (SemType.sigma sv.m1 sv.m2 (L.el sv.fstTy) (fun a =>
                L.el (sv.sndTy a)))
              (SemType.sigma sv.m1 sv.m2 (SemType.embed.{u,
                u + 1} (L.el sv.fstTy))
                (fun a => SemType.embed.{u, u + 1} (L.el (sv.sndTy a.down))))
              (fun p1 p2 => p1.1 = p2.1.down ∧
                ∃ (h : p1.1 = p2.1.down), (h ▸ p1.2) = p2.2.down) :=
            IsSemBij.sigma
              (A1 := L.el sv.fstTy) (B1 := fun a => L.el (sv.sndTy a))
              (A2 := SemType.embed.{u, u + 1} (L.el sv.fstTy))
              (B2 := fun a => SemType.embed.{u, u + 1} (L.el (sv.sndTy a.down)))
              (RA := fun a1 a2 => a1 = a2.down)
              (RB := fun a1 a2 x1 x2 => ∃ h : a1 = a2.down, (h ▸ x1) = x2.down)
              (IsSemBij.embedRight (IsSemBij.refl (L.el sv.fstTy)))
              (fun a1 a2 (h : a1 = a2.down) => by
                rcases a2 with ⟨a2⟩; dsimp only at h; subst h
                exact (IsSemBij.embedRight (IsSemBij.refl (L.el (sv.sndTy
                  a1)))).congr
                  (fun _ _ => ⟨fun hx => ⟨rfl, hx⟩, fun ⟨_, hx⟩ => hx⟩))
          refine (IsSemBij.embedLeft (h1.trans h2)).congr (fun x p2 => ?_)
          rcases p2 with ⟨⟨a2⟩, ⟨b2⟩⟩
          constructor
          · rintro ⟨⟨a1, b1⟩, hEq, h1', h1'', h2'⟩
            have hPair : sv.toPair x.down = ⟨a1, b1⟩ := hEq
            cases h1'
            dsimp only at h2'
            subst h2'
            rw [hPair]
          · intro h
            have h1' : (sv.toPair x.down).1 = a2 :=
              congrArg (fun p => p.1.down) h
            refine ⟨sv.toPair x.down, rfl, h1', h1', ?_⟩
            cases h
            rfl })
  | ⟨_, .up _⟩ => none

@[expose] public def nextAsLift.{u} {prog : CProgram} {L : SemLayer.{u} prog}
    {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}} :
    (T : NextCodeTy prog L Atom elAtom) →
    Option (LiftView (NextCodeTy prog L Atom elAtom) Sigma.fst T)
  | ⟨_, .up (.lift vA)⟩ =>
    some
      { inner := ⟨_, vA⟩
        unlift := ULift.down
        bijLift := (IsSemBij.refl _).congr (fun x y => by
          cases x; cases y
          exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩) }
  | ⟨_, .lower p⟩ =>
    (L.asLift p).map (fun lv =>
      { inner := ⟨_, .lower lv.inner⟩
        unlift := fun x => ULift.up (lv.unlift x.down)
        bijLift := by
          have h1 := lv.bijLift
          have h2 : IsSemBij (SemType.lift.{u, u} (L.el lv.inner))
              (SemType.lift.{u + 1, u + 1} (SemType.embed.{u,
                u + 1} (L.el lv.inner)))
              (fun y1 y2 => y1.down = y2.down.down) :=
            IsSemBij.lift (IsSemBij.embedRight (IsSemBij.refl (L.el lv.inner)))
          refine (IsSemBij.embedLeft (h1.trans h2)).congr (fun x y2 => ?_)
          constructor
          · rintro ⟨y1, hy1, hy2⟩
            exact ULift.ext (hy1.trans hy2)
          · intro h
            exact ⟨ULift.up (lv.unlift x.down), rfl, congrArg ULift.down h⟩ })
  | ⟨_, .up _⟩ => none

mutual
  @[expose] public def NextEqLower.{u} {prog : CProgram} {L : SemLayer.{u} prog}
      {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}}
      (p1 : L.Code) : {A2 : SemType.{u + 1}} →
      NextCode prog L Atom elAtom A2 → Prop
    | _, .lower p2 => L.EqT p1 p2
    | _, .up v2 => NextEqLowerView p1 v2

  @[expose] public def NextEqLowerView.{u} {prog : CProgram} {L : SemLayer.{u}
      prog}
      {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}}
      (p1 : L.Code) : {A2 : SemType.{u + 1}} →
      NextView prog L Atom elAtom A2 → Prop
    | _, .atom _ => False
    | _, .pi vA2 vB2 =>
      match nextViewPropOf (.pi vA2 vB2) with
      | some p2 =>
        match L.asProp p1 with
        | some pr1 =>
          (pr1.prop.holds ↔ p2.holds) ∧ ∀ c, pr1.prop.valRel c ↔ p2.valRel c
        | none => False
      | none =>
        match L.asPi p1 with
        | some pi1 =>
          NextEqLower pi1.dom vA2 ∧
          ∀ a1 a2, NextValEqLower pi1.dom vA2 a1 a2 →
            NextEqLower (pi1.cod a1) (vB2 a2)
        | none => False
    | _, .sigma m1 m2 vA2 vB2 =>
      match L.asSigma p1 with
      | some s1 =>
        s1.m1 = m1 ∧ s1.m2 = m2 ∧ NextEqLower s1.fstTy vA2 ∧
        ∀ a1 a2, NextValEqLower s1.fstTy vA2 a1 a2 →
          NextEqLower (s1.sndTy a1) (vB2 a2)
      | none => False
    | _, .lift vA2 =>
      match L.asLift p1 with
      | some l1 => NextEqLower l1.inner vA2
      | none => False

  @[expose] public def NextValEqLower.{u} {prog : CProgram} {L : SemLayer.{u}
      prog}
      {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}}
      (p1 : L.Code) : {A2 : SemType.{u + 1}} →
      (T2 : NextCode prog L Atom elAtom A2) →
      (L.el p1).Carrier → A2.Carrier → Prop
    | _, .lower p2, x1, x2 => L.ValEq p1 p2 x1 x2.down
    | _, .up v2, x1, x2 => NextValEqLowerView p1 v2 x1 x2

  @[expose] public def NextValEqLowerView.{u} {prog : CProgram} {L :
      SemLayer.{u} prog}
      {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}}
      (p1 : L.Code) : {A2 : SemType.{u + 1}} →
      (v2 : NextView prog L Atom elAtom A2) →
      (L.el p1).Carrier → A2.Carrier → Prop
    | _, .atom _, _, _ => False
    | _, .pi vA2 vB2, x1, x2 =>
      match nextViewPropOf (.pi vA2 vB2) with
      | some _ => True
      | none =>
        match L.asPi p1 with
        | some pi1 =>
          ∀ a1 a2, NextValEqLower pi1.dom vA2 a1 a2 →
            NextValEqLower (pi1.cod a1) (vB2 a2) (pi1.apply x1 a1) (x2.val a2)
        | none => False
    | _, .sigma m1 m2 vA2 vB2, x1, x2 =>
      match L.asSigma p1 with
      | some s1 =>
        s1.m1 = m1 ∧ s1.m2 = m2 ∧
        NextValEqLower s1.fstTy vA2 (s1.toPair x1).1 x2.1 ∧
        NextValEqLower (s1.sndTy (s1.toPair x1).1) (vB2 x2.1)
          (s1.toPair x1).2 x2.2
      | none => False
    | _, .lift vA2, x1, x2 =>
      match L.asLift p1 with
      | some l1 => NextValEqLower l1.inner vA2 (l1.unlift x1) x2.down
      | none => False
end

mutual
  @[expose] public def NextEq.{u} {prog : CProgram} {L : SemLayer.{u} prog}
      {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}} :
      {A1 A2 : SemType.{u + 1}} →
      NextCode prog L Atom elAtom A1 → NextCode prog L Atom elAtom A2 → Prop
    | _, _, .lower p1, T2 => NextEqLower p1 T2
    | _, _, .up v1, T2 => NextEqView v1 T2

  @[expose] public def NextEqView.{u} {prog : CProgram} {L : SemLayer.{u} prog}
      {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}} :
      {A1 A2 : SemType.{u + 1}} →
      NextView prog L Atom elAtom A1 → NextCode prog L Atom elAtom A2 → Prop
    | _, _, .atom a1, .up (.atom a2) => a1 = a2
    | _, _, .atom _, _ => False
    | _, _, .pi vA1 vB1, T2 =>
      match nextViewPropOf (.pi vA1 vB1) with
      | some p1 =>
        match nextAsProp ⟨_, T2⟩ with
        | some pr2 =>
          (p1.holds ↔ pr2.prop.holds) ∧ ∀ c, p1.valRel c ↔ pr2.prop.valRel c
        | none => False
      | none =>
        match nextAsPi ⟨_, T2⟩ with
        | some pi2 =>
          NextEq vA1 pi2.dom.2 ∧
          ∀ a1 a2, NextValEq vA1 pi2.dom.2 a1 a2 →
            NextEq (vB1 a1) (pi2.cod a2).2
        | none => False
    | _, _, .sigma m1 m2 vA1 vB1, T2 =>
      match nextAsSigma ⟨_, T2⟩ with
      | some s2 =>
        m1 = s2.m1 ∧ m2 = s2.m2 ∧ NextEq vA1 s2.fstTy.2 ∧
        ∀ a1 a2, NextValEq vA1 s2.fstTy.2 a1 a2 →
          NextEq (vB1 a1) (s2.sndTy a2).2
      | none => False
    | _, _, .lift vA1, T2 =>
      match nextAsLift ⟨_, T2⟩ with
      | some l2 => NextEq vA1 l2.inner.2
      | none => False

  @[expose] public def NextValEq.{u} {prog : CProgram} {L : SemLayer.{u} prog}
      {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}} :
      {A1 A2 : SemType.{u + 1}} →
      (T1 : NextCode prog L Atom elAtom A1) →
      (T2 : NextCode prog L Atom elAtom A2) →
      A1.Carrier → A2.Carrier → Prop
    | _, _, .lower p1, T2, x1, x2 => NextValEqLower p1 T2 x1.down x2
    | _, _, .up v1, T2, x1, x2 => NextValEqView v1 T2 x1 x2

  @[expose] public def NextValEqView.{u} {prog : CProgram} {L : SemLayer.{u}
      prog}
      {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}} :
      {A1 A2 : SemType.{u + 1}} →
      (v1 : NextView prog L Atom elAtom A1) →
      (T2 : NextCode prog L Atom elAtom A2) →
      A1.Carrier → A2.Carrier → Prop
    | _, _, .atom a1, .up (.atom a2), x1, x2 => ∃ h : a1 = a2, h ▸ x1 = x2
    | _, _, .atom _, _, _, _ => False
    | _, _, .pi vA1 vB1, T2, x1, x2 =>
      match nextViewPropOf (.pi vA1 vB1) with
      | some _ => True
      | none =>
        match nextAsPi ⟨_, T2⟩ with
        | some pi2 =>
          ∀ a1 a2, NextValEq vA1 pi2.dom.2 a1 a2 →
            NextValEq (vB1 a1) (pi2.cod a2).2 (x1.val a1) (pi2.apply x2 a2)
        | none => False
    | _, _, .sigma m1 m2 vA1 vB1, T2, x1, x2 =>
      match nextAsSigma ⟨_, T2⟩ with
      | some s2 =>
        m1 = s2.m1 ∧ m2 = s2.m2 ∧
        NextValEq vA1 s2.fstTy.2 x1.1 (s2.toPair x2).1 ∧
        NextValEq (vB1 x1.1) (s2.sndTy (s2.toPair x2).1).2 x1.2 (s2.toPair x2).2
      | none => False
    | _, _, .lift vA1, T2, x1, x2 =>
      match nextAsLift ⟨_, T2⟩ with
      | some l2 => NextValEq vA1 l2.inner.2 x1.down (l2.unlift x2)
      | none => False
end

public theorem nextEqLowerView_pi_false_of_none.{u} {prog : CProgram}
    {L : SemLayer.{u} prog} {Atom : Type (u + 1)} {elAtom : Atom →
      SemType.{u + 1}}
    {p : L.Code} {D : SemType.{u + 1}} {C : D.Carrier → SemType.{u + 1}}
    (vA : NextCode prog L Atom elAtom D)
    (vB : (a : D.Carrier) → NextCode prog L Atom elAtom (C a))
    (hP : L.asProp p = none) (hPi : L.asPi p = none) :
    ¬ NextEqLowerView p (.pi vA vB) := by
  dsimp only [NextEqLowerView]
  cases nextViewPropOf (.pi vA vB) with
  | some _ => rw [hP]; exact id
  | none => rw [hPi]; exact id

public theorem nextEq_prop_iff.{u} {prog : CProgram} {L : SemLayer.{u} prog}
    {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}}
    {A1 A2 : SemType.{u + 1}}
    {c1 : NextCode prog L Atom elAtom A1} {c2 : NextCode prog L Atom elAtom A2}
    (p1 : PropView (NextCodeTy prog L Atom elAtom) Sigma.fst ⟨A1, c1⟩)
    (hP1 : nextAsProp ⟨A1, c1⟩ = some p1) :
    NextEq c1 c2 ↔
      match nextAsProp ⟨A2, c2⟩ with
      | some p2 =>
        (p1.prop.holds ↔ p2.prop.holds) ∧
        ∀ c, p1.prop.valRel c ↔ p2.prop.valRel c
      | none => False := by
  cases c1 with
  | up v1 =>
    dsimp only [nextAsProp] at hP1
    split at hP1
    · cases hP1
    · rename_i q1 hV1
      cases hP1
      cases v1 with
      | atom _ => cases hV1
      | sigma _ _ _ _ => cases hV1
      | lift _ => cases hV1
      | pi vA1 vB1 =>
        dsimp only [NextEq, NextEqView]; rw [hV1]
  | lower p1' =>
    dsimp only [nextAsProp] at hP1
    cases hP1' : L.asProp p1' with
    | none => rw [hP1'] at hP1; cases hP1
    | some pr1 =>
      rw [hP1'] at hP1; dsimp only [Option.map] at hP1; cases hP1
      cases c2 with
      | lower p2' =>
        dsimp only [NextEq, NextEqLower, nextAsProp]
        rw [L.eq_prop_iff pr1 hP1']
        cases L.asProp p2' <;> rfl
      | up v2 =>
        cases v2 with
        | atom _ => rfl
        | sigma _ _ _ _ =>
          dsimp only [NextEq, NextEqLower, NextEqLowerView, nextAsProp,
            nextViewPropOf]
          rw [L.asSigma_none_of_ne (by rw [L.tag_prop pr1 hP1']; decide)]
        | lift _ =>
          dsimp only [NextEq, NextEqLower, NextEqLowerView, nextAsProp,
            nextViewPropOf]
          rw [L.asLift_none_of_ne (by rw [L.tag_prop pr1 hP1']; decide)]
        | pi vA2 vB2 =>
          dsimp only [NextEq, NextEqLower, nextAsProp]
          split
          · rename_i _ p2 hS
            split at hS
            · cases hS
            · rename_i q2 hQ2; cases hS
              dsimp only [NextEqLowerView]; rw [hQ2, hP1']
          · rename_i _ hN
            split at hN
            · rename_i hQ2
              dsimp only [NextEqLowerView]
              rw [hQ2, L.asPi_none_of_ne (by rw [L.tag_prop pr1 hP1']; decide)]
            · cases hN

public theorem nextValEq_prop_iff.{u} {prog : CProgram} {L : SemLayer.{u} prog}
    {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}}
    {A1 A2 : SemType.{u + 1}}
    {c1 : NextCode prog L Atom elAtom A1} {c2 : NextCode prog L Atom elAtom A2}
    (p1 : PropView (NextCodeTy prog L Atom elAtom) Sigma.fst ⟨A1, c1⟩)
    (hP1 : nextAsProp ⟨A1, c1⟩ = some p1) (hEq : NextEq c1 c2)
    (x1 : A1.Carrier) (x2 : A2.Carrier) :
    NextValEq c1 c2 x1 x2 ↔ True := by
  cases c1 with
  | up v1 =>
    dsimp only [nextAsProp] at hP1
    split at hP1
    · cases hP1
    · rename_i q1 hV1
      cases v1 with
      | atom _ => cases hV1
      | sigma _ _ _ _ => cases hV1
      | lift _ => cases hV1
      | pi vA1 vB1 =>
        dsimp only [NextValEq, NextValEqView]; rw [hV1]
  | lower p1' =>
    dsimp only [nextAsProp] at hP1
    cases hP1' : L.asProp p1' with
    | none => rw [hP1'] at hP1; cases hP1
    | some pr1 =>
      cases c2 with
      | lower p2' => exact L.valEq_prop pr1 hP1' hEq x1.down x2.down
      | up v2 =>
        cases v2 with
        | atom _ => exact False.elim hEq
        | sigma _ _ _ _ =>
          dsimp only [NextEq, NextEqLower, NextEqLowerView] at hEq
          rw [L.asSigma_none_of_ne (by rw [L.tag_prop pr1 hP1']; decide)] at hEq
          exact False.elim hEq
        | lift _ =>
          dsimp only [NextEq, NextEqLower, NextEqLowerView] at hEq
          rw [L.asLift_none_of_ne (by rw [L.tag_prop pr1 hP1']; decide)] at hEq
          exact False.elim hEq
        | pi vA2 vB2 =>
          dsimp only [NextEq, NextEqLower, NextEqLowerView] at hEq
          dsimp only [NextValEq, NextValEqLower, NextValEqLowerView]
          cases hV2 : nextViewPropOf (.pi vA2 vB2) with
          | some _ => exact Iff.rfl
          | none =>
            rw [hV2,
              L.asPi_none_of_ne (by rw [L.tag_prop pr1 hP1']; decide)] at hEq
            exact False.elim hEq

public structure LeftCongrNext.{u} {prog : CProgram} {L : SemLayer.{u} prog}
    {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}}
    {A3 : SemType.{u + 1}} (T3 : NextCode prog L Atom elAtom A3) : Prop where
  congrEq : ∀ p1 p2, L.EqT p1 p2 → NextEqLower p2 T3 → NextEqLower p1 T3
  congrVal : ∀ p1 p2, L.EqT p1 p2 → NextEqLower p2 T3 → ∀ x1 x2 x3,
    L.ValEq p1 p2 x1 x2 → NextValEqLower p2 T3 x2 x3 →
      NextValEqLower p1 T3 x1 x3
  congrTri : ∀ p1 p2, L.EqT p1 p2 → NextEqLower p2 T3 → ∀ x1 x2 x3,
    L.ValEq p1 p2 x1 x2 → NextValEqLower p1 T3 x1 x3 →
      NextValEqLower p2 T3 x2 x3

mutual
  public theorem leftCongr_code.{u} {prog : CProgram} {L : SemLayer.{u} prog}
      {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}} :
      {A3 : SemType.{u + 1}} → (T3 : NextCode prog L Atom elAtom A3) →
      LeftCongrNext T3
    | _, .lower p3 =>
      { congrEq := fun p1 p2 h12 h23 => L.trans p1 p2 p3 h12 h23
        congrVal := fun p1 p2 h12 h23 x1 x2 x3 hV12 hV23 =>
          L.transV p1 p2 p3 h12 h23 x1 x2 x3.down hV12 hV23
        congrTri := fun p1 p2 h12 h23 x1 x2 x3 hV12 hV13 =>
          L.triV p1 p2 p3 h12 h23 x1 x2 x3.down hV12 hV13 }
    | _, .up v3 => leftCongr_view v3

  public theorem leftCongr_view.{u} {prog : CProgram} {L : SemLayer.{u} prog}
      {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}} :
      {A3 : SemType.{u + 1}} → (v3 : NextView prog L Atom elAtom A3) →
      LeftCongrNext (.up v3)
    | _, .atom _ =>
      { congrEq := fun _ _ _ h => False.elim h
        congrVal := fun _ _ _ h => False.elim h
        congrTri := fun _ _ _ h => False.elim h }
    | _, .pi (A := D3) vA3 vB3 =>
      let ihA := leftCongr_code vA3
      let ihB (a3 : D3.Carrier) := leftCongr_code (vB3 a3)
      { congrEq := fun p1 p2 h12 h23 => by
          dsimp only [NextEqLower, NextEqLowerView] at h23 ⊢
          cases hP3 : nextViewPropOf (.pi vA3 vB3) with
          | some q3 =>
            rw [hP3] at h23; dsimp only at h23 ⊢
            cases hP2 : L.asProp p2 with
            | none => rw [hP2] at h23; exact False.elim h23
            | some pr2 =>
              rw [hP2] at h23
              have h21 := L.symm p1 p2 h12
              rw [L.eq_prop_iff pr2 hP2] at h21
              cases hP1 : L.asProp p1 with
              | none => rw [hP1] at h21; exact False.elim h21
              | some pr1 =>
                rw [hP1] at h21
                exact ⟨h21.1.symm.trans h23.1, fun c =>
                  (h21.2 c).symm.trans (h23.2 c)⟩
          | none =>
            rw [hP3] at h23; dsimp only at h23 ⊢
            cases hPi2 : L.asPi p2 with
            | none => rw [hPi2] at h23; exact False.elim h23
            | some pi2 =>
              rw [hPi2] at h23
              have h21 := L.symm p1 p2 h12
              rw [L.eq_pi_iff pi2 hPi2] at h21
              cases hPi1 : L.asPi p1 with
              | none => rw [hPi1] at h21; exact False.elim h21
              | some pi1 =>
                rw [hPi1] at h21
                have hDom12 := L.symm _ _ h21.1
                refine ⟨ihA.congrEq _ _ hDom12 h23.1, fun a1 a3 hV13 => ?_⟩
                obtain ⟨a2, hV12⟩ := (L.bij _ _ hDom12).total a1
                have hV21 := (L.symmV _ _ hDom12 a1 a2).mp hV12
                have hV23 := ihA.congrTri _ _ hDom12 h23.1 a1 a2 a3 hV12 hV13
                exact (ihB a3).congrEq _ _ (L.symm _ _ (h21.2 a2 a1 hV21))
                  (h23.2 a2 a3 hV23)
        congrVal := fun p1 p2 h12 h23 x1 x2 x3 hV12 hV23 => by
          dsimp only [NextEqLower, NextEqLowerView] at h23
          dsimp only [NextValEqLower, NextValEqLowerView] at hV23 ⊢
          cases hP3 : nextViewPropOf (.pi vA3 vB3) with
          | some _ => trivial
          | none =>
            rw [hP3] at h23 hV23; dsimp only at h23 hV23 ⊢
            cases hPi2 : L.asPi p2 with
            | none => rw [hPi2] at h23; exact False.elim h23
            | some pi2 =>
              rw [hPi2] at h23 hV23
              have h21 := L.symm p1 p2 h12
              rw [L.eq_pi_iff pi2 hPi2] at h21
              cases hPi1 : L.asPi p1 with
              | none => rw [hPi1] at h21; exact False.elim h21
              | some pi1 =>
                rw [hPi1] at h21
                rw [L.valEq_pi_pi pi1 pi2 hPi1 hPi2] at hV12
                have hDom12 := L.symm _ _ h21.1
                intro a1 a3 hV13
                obtain ⟨a2, hV12a⟩ := (L.bij _ _ hDom12).total a1
                have hV21a := (L.symmV _ _ hDom12 a1 a2).mp hV12a
                have hV23a := ihA.congrTri _ _ hDom12 h23.1 a1 a2 a3 hV12a hV13
                exact (ihB a3).congrVal _ _
                  (L.symm _ _ (h21.2 a2 a1 hV21a)) (h23.2 a2 a3 hV23a)
                  _ _ _ (hV12 a1 a2 hV12a) (hV23 a2 a3 hV23a)
        congrTri := fun p1 p2 h12 h23 x1 x2 x3 hV12 hV13 => by
          dsimp only [NextEqLower, NextEqLowerView] at h23
          dsimp only [NextValEqLower, NextValEqLowerView] at hV13 ⊢
          cases hP3 : nextViewPropOf (.pi vA3 vB3) with
          | some _ => trivial
          | none =>
            rw [hP3] at h23 hV13; dsimp only at h23 hV13 ⊢
            cases hPi2 : L.asPi p2 with
            | none => rw [hPi2] at h23; exact False.elim h23
            | some pi2 =>
              rw [hPi2] at h23
              have h21 := L.symm p1 p2 h12
              rw [L.eq_pi_iff pi2 hPi2] at h21
              cases hPi1 : L.asPi p1 with
              | none => rw [hPi1] at h21; exact False.elim h21
              | some pi1 =>
                rw [hPi1] at h21 hV13
                rw [L.valEq_pi_pi pi1 pi2 hPi1 hPi2] at hV12
                have hDom12 := L.symm _ _ h21.1
                intro a2 a3 hV23a
                obtain ⟨a1, hV12a⟩ := (L.bij _ _ hDom12).surj a2
                have hV21a := (L.symmV _ _ hDom12 a1 a2).mp hV12a
                have hV13a := ihA.congrVal _ _ hDom12 h23.1 a1 a2 a3 hV12a hV23a
                exact (ihB a3).congrTri _ _
                  (L.symm _ _ (h21.2 a2 a1 hV21a)) (h23.2 a2 a3 hV23a)
                  _ _ _ (hV12 a1 a2 hV12a) (hV13 a1 a3 hV13a) }
    | _, .sigma m1 m2 (A := D3) vA3 vB3 =>
      let ihA := leftCongr_code vA3
      let ihB (a3 : D3.Carrier) := leftCongr_code (vB3 a3)
      { congrEq := fun p1 p2 h12 h23 => by
          dsimp only [NextEqLower, NextEqLowerView] at h23 ⊢
          cases hS2 : L.asSigma p2 with
          | none => rw [hS2] at h23; exact False.elim h23
          | some s2 =>
            rw [hS2] at h23
            have h21 := L.symm p1 p2 h12
            rw [L.eq_sigma_iff s2 hS2] at h21
            cases hS1 : L.asSigma p1 with
            | none => rw [hS1] at h21; exact False.elim h21
            | some s1 =>
              rw [hS1] at h21
              rcases h21 with ⟨hm1, hm2, hF21, hSnd21⟩
              rcases h23 with ⟨hm1', hm2', hF23, hSnd23⟩
              have hF12 := L.symm _ _ hF21
              refine ⟨hm1.symm.trans hm1', hm2.symm.trans hm2',
                ihA.congrEq _ _ hF12 hF23, fun a1 a3 hV13 => ?_⟩
              obtain ⟨a2, hV12⟩ := (L.bij _ _ hF12).total a1
              have hV21 := (L.symmV _ _ hF12 a1 a2).mp hV12
              have hV23 := ihA.congrTri _ _ hF12 hF23 a1 a2 a3 hV12 hV13
              exact (ihB a3).congrEq _ _ (L.symm _ _ (hSnd21 a2 a1 hV21))
                (hSnd23 a2 a3 hV23)
        congrVal := fun p1 p2 h12 h23 x1 x2 x3 hV12 hV23 => by
          dsimp only [NextEqLower, NextEqLowerView] at h23
          dsimp only [NextValEqLower, NextValEqLowerView] at hV23 ⊢
          cases hS2 : L.asSigma p2 with
          | none => rw [hS2] at h23; exact False.elim h23
          | some s2 =>
            rw [hS2] at h23 hV23
            have h21 := L.symm p1 p2 h12
            rw [L.eq_sigma_iff s2 hS2] at h21
            cases hS1 : L.asSigma p1 with
            | none => rw [hS1] at h21; exact False.elim h21
            | some s1 =>
              rw [hS1] at h21
              rw [L.valEq_sigma_sigma s1 s2 hS1 hS2] at hV12
              rcases h21 with ⟨hm1, hm2, hF21, hSnd21⟩
              rcases h23 with ⟨hm1', hm2', hF23, hSnd23⟩
              have hF12 := L.symm _ _ hF21
              have hV21f := (L.symmV _ _ hF12 _ _).mp hV12.2.2.1
              refine ⟨hm1.symm.trans hm1', hm2.symm.trans hm2',
                ihA.congrVal _ _ hF12 hF23 _ _ _ hV12.2.2.1 hV23.2.2.1,
                (ihB x3.1).congrVal _ _ (L.symm _ _ (hSnd21 _ _ hV21f))
                  (hSnd23 _ _ hV23.2.2.1) _ _ _ hV12.2.2.2 hV23.2.2.2⟩
        congrTri := fun p1 p2 h12 h23 x1 x2 x3 hV12 hV13 => by
          dsimp only [NextEqLower, NextEqLowerView] at h23
          dsimp only [NextValEqLower, NextValEqLowerView] at hV13 ⊢
          cases hS2 : L.asSigma p2 with
          | none => rw [hS2] at h23; exact False.elim h23
          | some s2 =>
            rw [hS2] at h23
            have h21 := L.symm p1 p2 h12
            rw [L.eq_sigma_iff s2 hS2] at h21
            cases hS1 : L.asSigma p1 with
            | none => rw [hS1] at h21; exact False.elim h21
            | some s1 =>
              rw [hS1] at h21 hV13
              rw [L.valEq_sigma_sigma s1 s2 hS1 hS2] at hV12
              rcases h21 with ⟨_, _, hF21, hSnd21⟩
              rcases h23 with ⟨hm1', hm2', hF23, hSnd23⟩
              have hF12 := L.symm _ _ hF21
              have hV21f := (L.symmV _ _ hF12 _ _).mp hV12.2.2.1
              have hV23f :=
                ihA.congrTri _ _ hF12 hF23 _ _ _ hV12.2.2.1 hV13.2.2.1
              refine ⟨hm1', hm2', hV23f,
                (ihB x3.1).congrTri _ _ (L.symm _ _ (hSnd21 _ _ hV21f))
                  (hSnd23 _ _ hV23f) _ _ _ hV12.2.2.2 hV13.2.2.2⟩ }
    | _, .lift vA3 =>
      let ihA := leftCongr_code vA3
      { congrEq := fun p1 p2 h12 h23 => by
          dsimp only [NextEqLower, NextEqLowerView] at h23 ⊢
          cases hL2 : L.asLift p2 with
          | none => rw [hL2] at h23; exact False.elim h23
          | some l2 =>
            rw [hL2] at h23
            have h21 := L.symm p1 p2 h12
            rw [L.eq_lift_iff l2 hL2] at h21
            cases hL1 : L.asLift p1 with
            | none => rw [hL1] at h21; exact False.elim h21
            | some l1 =>
              rw [hL1] at h21
              exact ihA.congrEq _ _ (L.symm _ _ h21) h23
        congrVal := fun p1 p2 h12 h23 x1 x2 x3 hV12 hV23 => by
          dsimp only [NextEqLower, NextEqLowerView] at h23
          dsimp only [NextValEqLower, NextValEqLowerView] at hV23 ⊢
          cases hL2 : L.asLift p2 with
          | none => rw [hL2] at h23; exact False.elim h23
          | some l2 =>
            rw [hL2] at h23 hV23
            have h21 := L.symm p1 p2 h12
            rw [L.eq_lift_iff l2 hL2] at h21
            cases hL1 : L.asLift p1 with
            | none => rw [hL1] at h21; exact False.elim h21
            | some l1 =>
              rw [hL1] at h21
              rw [L.valEq_lift_lift l1 l2 hL1 hL2] at hV12
              exact ihA.congrVal _ _ (L.symm _ _ h21) h23 _ _ _ hV12 hV23
        congrTri := fun p1 p2 h12 h23 x1 x2 x3 hV12 hV13 => by
          dsimp only [NextEqLower, NextEqLowerView] at h23
          dsimp only [NextValEqLower, NextValEqLowerView] at hV13 ⊢
          cases hL2 : L.asLift p2 with
          | none => rw [hL2] at h23; exact False.elim h23
          | some l2 =>
            rw [hL2] at h23
            have h21 := L.symm p1 p2 h12
            rw [L.eq_lift_iff l2 hL2] at h21
            cases hL1 : L.asLift p1 with
            | none => rw [hL1] at h21; exact False.elim h21
            | some l1 =>
              rw [hL1] at h21 hV13
              rw [L.valEq_lift_lift l1 l2 hL1 hL2] at hV12
              exact ihA.congrTri _ _ (L.symm _ _ h21) h23 _ _ _ hV12 hV13 }
end

public structure PropsLowerNext.{u} {prog : CProgram} {L : SemLayer.{u} prog}
    {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}}
    {A2 : SemType.{u + 1}} (T2 : NextCode prog L Atom elAtom A2) : Prop where
  symm : ∀ p1, NextEqLower p1 T2 → NextEq T2 (.lower p1)
  trans : ∀ p1 {A3 : SemType.{u + 1}} (T3 : NextCode prog L Atom elAtom A3),
    NextEqLower p1 T2 → NextEq T2 T3 → NextEqLower p1 T3
  bij : ∀ p1, NextEqLower p1 T2 → IsSemBij (L.el p1) A2 (NextValEqLower p1 T2)
  symmV : ∀ p1, NextEqLower p1 T2 → ∀ x1 x2,
    NextValEqLower p1 T2 x1 x2 ↔ NextValEq T2 (.lower p1) x2 (ULift.up x1)
  transV : ∀ p1 {A3 : SemType.{u + 1}} (T3 : NextCode prog L Atom elAtom A3),
    NextEqLower p1 T2 → NextEq T2 T3 → ∀ x1 x2 x3,
    NextValEqLower p1 T2 x1 x2 → NextValEq T2 T3 x2 x3 →
      NextValEqLower p1 T3 x1 x3
  triV : ∀ p1 {A3 : SemType.{u + 1}} (T3 : NextCode prog L Atom elAtom A3),
    NextEqLower p1 T2 → NextEq T2 T3 → ∀ x1 x2 x3,
    NextValEqLower p1 T2 x1 x2 → NextValEqLower p1 T3 x1 x3 →
      NextValEq T2 T3 x2 x3

mutual
  public theorem propsLower_code.{u} {prog : CProgram} {L : SemLayer.{u} prog}
      {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}} :
      {A2 : SemType.{u + 1}} → (T2 : NextCode prog L Atom elAtom A2) →
      PropsLowerNext T2
    | _, .lower p2 =>
      { symm := fun p1 h => L.symm p1 p2 h
        trans := fun p1 {_} T3 h12 h23 =>
          (leftCongr_code T3).congrEq p1 p2 h12 h23
        bij := fun p1 h => IsSemBij.embedRight (L.bij p1 p2 h)
        symmV := fun p1 h x1 x2 => L.symmV p1 p2 h x1 x2.down
        transV := fun p1 {_} T3 h12 h23 x1 x2 x3 hV12 hV23 =>
          (leftCongr_code T3).congrVal p1 p2 h12 h23 x1 x2.down x3 hV12 hV23
        triV := fun p1 {_} T3 h12 h23 x1 x2 x3 hV12 hV13 =>
          (leftCongr_code T3).congrTri p1 p2 h12 h23 x1 x2.down x3 hV12 hV13 }
    | _, .up v2 => propsLower_view v2

  public theorem propsLower_view.{u} {prog : CProgram} {L : SemLayer.{u} prog}
      {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}} :
      {A2 : SemType.{u + 1}} → (v2 : NextView prog L Atom elAtom A2) →
      PropsLowerNext (.up v2)
    | _, .atom _ =>
      { symm := fun _ h => False.elim h
        trans := fun _ {_} _ h _ => False.elim h
        bij := fun _ h => False.elim h
        symmV := fun _ h => False.elim h
        transV := fun _ {_} _ h _ => False.elim h
        triV := fun _ {_} _ h _ => False.elim h }
    | _, .pi (A := D2) (B := C2) vA2 vB2 =>
      let ihA := propsLower_code vA2
      let ihB (a2 : D2.Carrier) := propsLower_code (vB2 a2)
      match hP2 : nextViewPropOf (.pi vA2 vB2) with
      | some q2 =>
        { symm := fun p1 h12 => by
            dsimp only [NextEqLower, NextEqLowerView] at h12
            rw [hP2] at h12
            cases hP1 : L.asProp p1 with
            | none => rw [hP1] at h12; exact False.elim h12
            | some pr1 =>
              rw [hP1] at h12
              dsimp only [NextEq, NextEqView, nextAsProp]
              rw [hP2, hP1]
              exact ⟨h12.1.symm, fun c => (h12.2 c).symm⟩
          trans := fun p1 {_} T3 h12 h23 => by
            dsimp only [NextEqLower, NextEqLowerView] at h12
            rw [hP2] at h12
            cases hP1 : L.asProp p1 with
            | none => rw [hP1] at h12; exact False.elim h12
            | some pr1 =>
              rw [hP1] at h12
              dsimp only [NextEq, NextEqView] at h23
              rw [hP2] at h23
              cases hP3 : nextAsProp ⟨_, T3⟩ with
              | none => rw [hP3] at h23; exact False.elim h23
              | some pr3 =>
                rw [hP3] at h23
                change NextEq (NextCode.lower p1) T3
                have hP1N : nextAsProp (Atom := Atom) (elAtom :=
                  elAtom) ⟨_, .lower p1⟩ =
                    some { prop := pr1.prop, bijProp :=
                      IsSemBij.embedLeft pr1.bijProp } := by
                  simp [nextAsProp, hP1]
                rw [nextEq_prop_iff _ hP1N, hP3]
                exact ⟨h12.1.trans h23.1, fun c => (h12.2 c).trans (h23.2 c)⟩
          bij := fun p1 h12 => by
            dsimp only [NextEqLower, NextEqLowerView] at h12
            rw [hP2] at h12
            cases hP1 : L.asProp p1 with
            | none => rw [hP1] at h12; exact False.elim h12
            | some pr1 =>
              rw [hP1] at h12
              refine (IsSemBij.ofPropBij pr1.bijProp (nextViewPropOf_bij (.pi
                vA2 vB2) hP2)
                h12.1 h12.2).congr (fun x1 x2 => ?_)
              dsimp only [NextValEqLower, NextValEqLowerView]; rw [hP2]
          symmV := fun p1 _ x1 x2 => by
            dsimp only [NextValEqLower, NextValEqLowerView, NextValEq,
              NextValEqView]
            rw [hP2]
          transV := fun p1 {_} T3 h12 h23 x1 x2 x3 _ _ => by
            dsimp only [NextEqLower, NextEqLowerView] at h12
            rw [hP2] at h12
            cases hP1 : L.asProp p1 with
            | none => rw [hP1] at h12; exact False.elim h12
            | some pr1 =>
              rw [hP1] at h12
              dsimp only [NextEq, NextEqView] at h23
              rw [hP2] at h23
              cases hP3 : nextAsProp ⟨_, T3⟩ with
              | none => rw [hP3] at h23; exact False.elim h23
              | some pr3 =>
                rw [hP3] at h23
                have hP1N : nextAsProp (Atom := Atom) (elAtom :=
                  elAtom) ⟨_, .lower p1⟩ =
                    some { prop := pr1.prop, bijProp :=
                      IsSemBij.embedLeft pr1.bijProp } := by
                  simp [nextAsProp, hP1]
                have h13 : NextEq (.lower p1) T3 := by
                  rw [nextEq_prop_iff _ hP1N, hP3]
                  exact ⟨h12.1.trans h23.1, fun c => (h12.2 c).trans (h23.2 c)⟩
                exact (nextValEq_prop_iff _ hP1N h13 (ULift.up x1) x3).mpr
                  trivial
          triV := fun _ {_} _ _ _ _ _ _ _ _ => by
            dsimp only [NextValEq, NextValEqView]; rw [hP2]; trivial }
      | none =>
        { symm := fun p1 h12 => by
            dsimp only [NextEqLower, NextEqLowerView] at h12
            rw [hP2] at h12
            dsimp only [NextEq, NextEqView, nextAsPi]
            rw [hP2]
            cases hPi1 : L.asPi p1 with
            | none => rw [hPi1] at h12; exact False.elim h12
            | some pi1 =>
              rw [hPi1] at h12; dsimp only [Option.map]
              refine ⟨ihA.symm pi1.dom h12.1, fun a2 a1 hV21 => ?_⟩
              have hV12 := (ihA.symmV pi1.dom h12.1 a1.down a2).mpr hV21
              exact (ihB a2).symm (pi1.cod a1.down) (h12.2 a1.down a2 hV12)
          trans := fun p1 {_} T3 h12 h23 => by
            dsimp only [NextEqLower, NextEqLowerView] at h12
            rw [hP2] at h12
            dsimp only [NextEq, NextEqView] at h23
            rw [hP2] at h23
            cases hPi1 : L.asPi p1 with
            | none => rw [hPi1] at h12; exact False.elim h12
            | some pi1 =>
              rw [hPi1] at h12
              cases T3 with
              | lower p3 =>
                dsimp only [nextAsPi] at h23
                dsimp only [NextEqLower]
                rw [L.eq_pi_iff pi1 hPi1]
                cases hPi3 : L.asPi p3 with
                | none => rw [hPi3] at h23; exact False.elim h23
                | some pi3 =>
                  rw [hPi3] at h23; dsimp only [Option.map] at h23
                  refine ⟨ihA.trans pi1.dom (.lower pi3.dom) h12.1 h23.1,
                    fun a1 a3 hV13 => ?_⟩
                  obtain ⟨a2, hV12⟩ := (ihA.bij pi1.dom h12.1).total a1
                  have hV23 := ihA.triV pi1.dom (.lower pi3.dom) h12.1 h23.1
                    a1 a2 (ULift.up a3) hV12 hV13
                  exact (ihB a2).trans (pi1.cod a1) (.lower (pi3.cod a3))
                    (h12.2 a1 a2 hV12) (h23.2 a2 (ULift.up a3) hV23)
              | up v3 =>
                cases v3 with
                | atom _ => exact False.elim h23
                | sigma _ _ _ _ => exact False.elim h23
                | lift _ => exact False.elim h23
                | pi vA3 vB3 =>
                  cases hP3 : nextViewPropOf (.pi vA3 vB3) with
                  | some q3 =>
                    rw [nextAsPi_up_pi_eq_none vA3 vB3 hP3] at h23
                    exact False.elim h23
                  | none =>
                    rw [nextAsPi_up_pi_eq_some vA3 vB3 hP3] at h23
                    dsimp only [NextEqLower, NextEqLowerView]
                    rw [hP3, hPi1]
                    refine ⟨ihA.trans pi1.dom vA3 h12.1 h23.1, fun a1 a3 hV13 =>
                      ?_⟩
                    obtain ⟨a2, hV12⟩ := (ihA.bij pi1.dom h12.1).total a1
                    have hV23 :=
                      ihA.triV pi1.dom vA3 h12.1 h23.1 a1 a2 a3 hV12 hV13
                    exact (ihB a2).trans (pi1.cod a1) (vB3 a3)
                      (h12.2 a1 a2 hV12) (h23.2 a2 a3 hV23)
          bij := fun p1 h12 => by
            dsimp only [NextEqLower, NextEqLowerView] at h12
            rw [hP2] at h12
            cases hPi1 : L.asPi p1 with
            | none => rw [hPi1] at h12; exact False.elim h12
            | some pi1 =>
              rw [hPi1] at h12
              have hPiB := IsSemBij.pi (prog := prog) (ihA.bij pi1.dom h12.1)
                (fun a1 a2 hV => (ihB a2).bij (pi1.cod a1) (h12.2 a1 a2 hV))
              refine (pi1.bijPi.trans hPiB).congr (fun x1 x2 => ?_)
              dsimp only [NextValEqLower, NextValEqLowerView]; rw [hP2, hPi1]
              constructor
              · rintro ⟨g, hfg, hg2⟩ a1 a2 hV
                rw [hfg a1]; exact hg2 a1 a2 hV
              · intro h
                obtain ⟨g, hg⟩ := pi1.bijPi.total x1
                refine ⟨g, hg, fun a1 a2 hV => ?_⟩
                rw [← hg a1]; exact h a1 a2 hV
          symmV := fun p1 h12 x1 x2 => by
            dsimp only [NextEqLower, NextEqLowerView] at h12
            rw [hP2] at h12
            dsimp only [NextValEqLower, NextValEqLowerView, NextValEq,
              NextValEqView, nextAsPi]
            rw [hP2]
            cases hPi1 : L.asPi p1 with
            | none => rw [hPi1] at h12; exact False.elim h12
            | some pi1 =>
              rw [hPi1] at h12; dsimp only [Option.map]
              constructor
              · intro h a2 a1 hV21
                have hV12 := (ihA.symmV pi1.dom h12.1 a1.down a2).mpr hV21
                exact ((ihB a2).symmV (pi1.cod a1.down) (h12.2 a1.down a2 hV12)
                  _ _).mp
                  (h a1.down a2 hV12)
              · intro h a1 a2 hV12
                have hV21 := (ihA.symmV pi1.dom h12.1 a1 a2).mp hV12
                exact ((ihB a2).symmV (pi1.cod a1) (h12.2 a1 a2 hV12) _ _).mpr
                  (h a2 (ULift.up a1) hV21)
          transV := fun p1 {_} T3 h12 h23 x1 x2 x3 hV12 hV23 => by
            dsimp only [NextEqLower, NextEqLowerView] at h12
            dsimp only [NextEq, NextEqView] at h23
            dsimp only [NextValEqLower, NextValEqLowerView] at hV12
            dsimp only [NextValEq, NextValEqView] at hV23
            rw [hP2] at h12 h23 hV12 hV23
            cases hPi1 : L.asPi p1 with
            | none => rw [hPi1] at h12; exact False.elim h12
            | some pi1 =>
              rw [hPi1] at h12 hV12
              cases T3 with
              | lower p3 =>
                dsimp only [nextAsPi] at h23 hV23
                cases hPi3 : L.asPi p3 with
                | none => rw [hPi3] at h23; exact False.elim h23
                | some pi3 =>
                  rw [hPi3] at h23 hV23; dsimp only [Option.map] at h23 hV23
                  dsimp only [NextValEqLower]
                  rw [L.valEq_pi_pi pi1 pi3 hPi1 hPi3]
                  intro a1 a3 hV13a
                  obtain ⟨a2, hV12a⟩ := (ihA.bij pi1.dom h12.1).total a1
                  have hV23a := ihA.triV pi1.dom (.lower pi3.dom) h12.1 h23.1
                    a1 a2 (ULift.up a3) hV12a hV13a
                  exact (ihB a2).transV (pi1.cod a1) (.lower (pi3.cod a3))
                    (h12.2 a1 a2 hV12a) (h23.2 a2 (ULift.up a3) hV23a)
                    _ _ _ (hV12 a1 a2 hV12a) (hV23 a2 (ULift.up a3) hV23a)
              | up v3 =>
                cases v3 with
                | atom _ => exact False.elim h23
                | sigma _ _ _ _ => exact False.elim h23
                | lift _ => exact False.elim h23
                | pi vA3 vB3 =>
                  cases hP3 : nextViewPropOf (.pi vA3 vB3) with
                  | some q3 =>
                    rw [nextAsPi_up_pi_eq_none vA3 vB3 hP3] at h23
                    exact False.elim h23
                  | none =>
                    rw [nextAsPi_up_pi_eq_some vA3 vB3 hP3] at h23 hV23
                    dsimp only [NextValEqLower, NextValEqLowerView]; rw [hP3,
                      hPi1]
                    intro a1 a3 hV13a
                    obtain ⟨a2, hV12a⟩ := (ihA.bij pi1.dom h12.1).total a1
                    have hV23a :=
                      ihA.triV pi1.dom vA3 h12.1 h23.1 a1 a2 a3 hV12a hV13a
                    exact (ihB a2).transV (pi1.cod a1) (vB3 a3)
                      (h12.2 a1 a2 hV12a) (h23.2 a2 a3 hV23a)
                      _ _ _ (hV12 a1 a2 hV12a) (hV23 a2 a3 hV23a)
          triV := fun p1 {_} T3 h12 h23 x1 x2 x3 hV12 hV13 => by
            dsimp only [NextEqLower, NextEqLowerView] at h12
            dsimp only [NextEq, NextEqView] at h23
            dsimp only [NextValEqLower, NextValEqLowerView] at hV12
            dsimp only [NextValEq, NextValEqView]
            rw [hP2] at h12 h23 hV12 ⊢
            cases hPi1 : L.asPi p1 with
            | none => rw [hPi1] at h12; exact False.elim h12
            | some pi1 =>
              rw [hPi1] at h12 hV12
              cases T3 with
              | lower p3 =>
                dsimp only [nextAsPi] at h23 ⊢
                cases hPi3 : L.asPi p3 with
                | none => rw [hPi3] at h23; exact False.elim h23
                | some pi3 =>
                  rw [hPi3] at h23; dsimp only [Option.map] at h23 ⊢
                  dsimp only [NextValEqLower] at hV13
                  rw [L.valEq_pi_pi pi1 pi3 hPi1 hPi3] at hV13
                  intro a2 a3 hV23a
                  obtain ⟨a1, hV12a⟩ := (ihA.bij pi1.dom h12.1).surj a2
                  have hV13a := ihA.transV pi1.dom (.lower pi3.dom) h12.1 h23.1
                    a1 a2 a3 hV12a hV23a
                  exact (ihB a2).triV (pi1.cod a1) (.lower (pi3.cod a3.down))
                    (h12.2 a1 a2 hV12a) (h23.2 a2 a3 hV23a)
                    _ _ _ (hV12 a1 a2 hV12a) (hV13 a1 a3.down hV13a)
              | up v3 =>
                cases v3 with
                | atom _ => exact False.elim h23
                | sigma _ _ _ _ => exact False.elim h23
                | lift _ => exact False.elim h23
                | pi vA3 vB3 =>
                  cases hP3 : nextViewPropOf (.pi vA3 vB3) with
                  | some q3 =>
                    rw [nextAsPi_up_pi_eq_none vA3 vB3 hP3] at h23
                    exact False.elim h23
                  | none =>
                    rw [nextAsPi_up_pi_eq_some vA3 vB3 hP3] at h23 ⊢
                    dsimp only [NextValEqLower, NextValEqLowerView] at hV13
                    rw [hP3, hPi1] at hV13
                    intro a2 a3 hV23a
                    obtain ⟨a1, hV12a⟩ := (ihA.bij pi1.dom h12.1).surj a2
                    have hV13a :=
                      ihA.transV pi1.dom vA3 h12.1 h23.1 a1 a2 a3 hV12a hV23a
                    exact (ihB a2).triV (pi1.cod a1) (vB3 a3)
                      (h12.2 a1 a2 hV12a) (h23.2 a2 a3 hV23a)
                      _ _ _ (hV12 a1 a2 hV12a) (hV13 a1 a3 hV13a) }
    | _, .sigma m1 m2 (A := D2) (B := C2) vA2 vB2 =>
      let ihA := propsLower_code vA2
      let ihB (a2 : D2.Carrier) := propsLower_code (vB2 a2)
      { symm := fun p1 h12 => by
          dsimp only [NextEqLower, NextEqLowerView] at h12
          dsimp only [NextEq, NextEqView, nextAsSigma]
          cases hS1 : L.asSigma p1 with
          | none => rw [hS1] at h12; exact False.elim h12
          | some s1 =>
            rw [hS1] at h12; dsimp only [Option.map]
            rcases h12 with ⟨hm1, hm2, hF, hSnd⟩
            refine ⟨hm1.symm, hm2.symm, ihA.symm s1.fstTy hF, fun a2 a1 hV21 =>
              ?_⟩
            have hV12 := (ihA.symmV s1.fstTy hF a1.down a2).mpr hV21
            exact (ihB a2).symm (s1.sndTy a1.down) (hSnd a1.down a2 hV12)
        trans := fun p1 {_} T3 h12 h23 => by
          dsimp only [NextEqLower, NextEqLowerView] at h12
          dsimp only [NextEq, NextEqView] at h23
          cases hS1 : L.asSigma p1 with
          | none => rw [hS1] at h12; exact False.elim h12
          | some s1 =>
            rw [hS1] at h12
            rcases h12 with ⟨hm1, hm2, hF12, hSnd12⟩
            cases T3 with
            | lower p3 =>
              dsimp only [nextAsSigma] at h23
              dsimp only [NextEqLower]
              rw [L.eq_sigma_iff s1 hS1]
              cases hS3 : L.asSigma p3 with
              | none => rw [hS3] at h23; exact False.elim h23
              | some s3 =>
                rw [hS3] at h23; dsimp only [Option.map] at h23
                rcases h23 with ⟨hm1', hm2', hF23, hSnd23⟩
                refine ⟨hm1.trans hm1', hm2.trans hm2',
                  ihA.trans s1.fstTy (.lower s3.fstTy) hF12 hF23,
                    fun a1 a3 hV13 => ?_⟩
                obtain ⟨a2, hV12⟩ := (ihA.bij s1.fstTy hF12).total a1
                have hV23 := ihA.triV s1.fstTy (.lower s3.fstTy) hF12 hF23
                  a1 a2 (ULift.up a3) hV12 hV13
                exact (ihB a2).trans (s1.sndTy a1) (.lower (s3.sndTy a3))
                  (hSnd12 a1 a2 hV12) (hSnd23 a2 (ULift.up a3) hV23)
            | up v3 =>
              cases v3 with
              | atom _ => exact False.elim h23
              | pi _ _ => exact False.elim h23
              | lift _ => exact False.elim h23
              | sigma m1' m2' vA3 vB3 =>
                dsimp only [nextAsSigma] at h23
                dsimp only [NextEqLower, NextEqLowerView]; rw [hS1]
                rcases h23 with ⟨hm1', hm2', hF23, hSnd23⟩
                refine ⟨hm1.trans hm1', hm2.trans hm2',
                  ihA.trans s1.fstTy vA3 hF12 hF23, fun a1 a3 hV13 => ?_⟩
                obtain ⟨a2, hV12⟩ := (ihA.bij s1.fstTy hF12).total a1
                have hV23 := ihA.triV s1.fstTy vA3 hF12 hF23 a1 a2 a3 hV12 hV13
                exact (ihB a2).trans (s1.sndTy a1) (vB3 a3)
                  (hSnd12 a1 a2 hV12) (hSnd23 a2 a3 hV23)
        bij := fun p1 h12 => by
          dsimp only [NextEqLower, NextEqLowerView] at h12
          cases hS1 : L.asSigma p1 with
          | none => rw [hS1] at h12; exact False.elim h12
          | some s1 =>
            rw [hS1] at h12
            rcases h12 with ⟨hm1, hm2, hF, hSnd⟩
            have hSigB : IsSemBij
                (SemType.sigma s1.m1 s1.m2 (L.el s1.fstTy) (fun a =>
                  L.el (s1.sndTy a)))
                (SemType.sigma m1 m2 D2 C2)
                (fun p q => NextValEqLower s1.fstTy vA2 p.1 q.1 ∧
                  NextValEqLower (s1.sndTy p.1) (vB2 q.1) p.2 q.2) := by
              subst hm1; subst hm2
              exact IsSemBij.sigma (ihA.bij s1.fstTy hF)
                (fun a1 a2 hV => (ihB a2).bij (s1.sndTy a1) (hSnd a1 a2 hV))
            refine (s1.bijSigma.trans hSigB).congr (fun x1 x2 => ?_)
            dsimp only [NextValEqLower, NextValEqLowerView]; rw [hS1]
            constructor
            · rintro ⟨p, rfl, hf, hs⟩
              exact ⟨hm1, hm2, hf, hs⟩
            · rintro ⟨_, _, hf, hs⟩
              exact ⟨s1.toPair x1, rfl, hf, hs⟩
        symmV := fun p1 h12 x1 x2 => by
          dsimp only [NextEqLower, NextEqLowerView] at h12
          dsimp only [NextValEqLower, NextValEqLowerView, NextValEq,
            NextValEqView,
            nextAsSigma]
          cases hS1 : L.asSigma p1 with
          | none => rw [hS1] at h12; exact False.elim h12
          | some s1 =>
            rw [hS1] at h12; dsimp only [Option.map]
            rcases h12 with ⟨hm1, hm2, hF, hSnd⟩
            constructor
            · rintro ⟨_, _, hf, hs⟩
              have hf' := (ihA.symmV s1.fstTy hF _ _).mp hf
              have hs' :=
                ((ihB x2.1).symmV (s1.sndTy _) (hSnd _ _ hf) _ _).mp hs
              exact ⟨hm1.symm, hm2.symm, hf', hs'⟩
            · rintro ⟨_, _, hf', hs'⟩
              have hf := (ihA.symmV s1.fstTy hF _ _).mpr hf'
              have hs :=
                ((ihB x2.1).symmV (s1.sndTy _) (hSnd _ _ hf) _ _).mpr hs'
              exact ⟨hm1, hm2, hf, hs⟩
        transV := fun p1 {_} T3 h12 h23 x1 x2 x3 hV12 hV23 => by
          dsimp only [NextEqLower, NextEqLowerView] at h12
          dsimp only [NextEq, NextEqView] at h23
          dsimp only [NextValEqLower, NextValEqLowerView] at hV12
          dsimp only [NextValEq, NextValEqView] at hV23
          cases hS1 : L.asSigma p1 with
          | none => rw [hS1] at h12; exact False.elim h12
          | some s1 =>
            rw [hS1] at h12 hV12
            rcases h12 with ⟨hm1, hm2, hF12, hSnd12⟩
            cases T3 with
            | lower p3 =>
              dsimp only [nextAsSigma] at h23 hV23
              cases hS3 : L.asSigma p3 with
              | none => rw [hS3] at h23; exact False.elim h23
              | some s3 =>
                rw [hS3] at h23 hV23; dsimp only [Option.map] at h23 hV23
                dsimp only [NextValEqLower]
                rw [L.valEq_sigma_sigma s1 s3 hS1 hS3]
                refine ⟨hm1.trans h23.1, hm2.trans h23.2.1,
                  ihA.transV s1.fstTy (.lower s3.fstTy) hF12 h23.2.2.1
                    _ _ _ hV12.2.2.1 hV23.2.2.1,
                  (ihB x2.1).transV (s1.sndTy _) (.lower (s3.sndTy _))
                    (hSnd12 _ _ hV12.2.2.1) (h23.2.2.2 _ _ hV23.2.2.1)
                    _ _ _ hV12.2.2.2 hV23.2.2.2⟩
            | up v3 =>
              cases v3 with
              | atom _ => exact False.elim h23
              | pi _ _ => exact False.elim h23
              | lift _ => exact False.elim h23
              | sigma m1' m2' vA3 vB3 =>
                dsimp only [nextAsSigma] at h23 hV23
                dsimp only [NextValEqLower, NextValEqLowerView]; rw [hS1]
                refine ⟨hm1.trans h23.1, hm2.trans h23.2.1,
                  ihA.transV s1.fstTy vA3 hF12 h23.2.2.1
                    _ _ _ hV12.2.2.1 hV23.2.2.1,
                  (ihB x2.1).transV (s1.sndTy _) (vB3 _)
                    (hSnd12 _ _ hV12.2.2.1) (h23.2.2.2 _ _ hV23.2.2.1)
                    _ _ _ hV12.2.2.2 hV23.2.2.2⟩
        triV := fun p1 {_} T3 h12 h23 x1 x2 x3 hV12 hV13 => by
          dsimp only [NextEqLower, NextEqLowerView] at h12
          dsimp only [NextEq, NextEqView] at h23
          dsimp only [NextValEqLower, NextValEqLowerView] at hV12
          dsimp only [NextValEq, NextValEqView]
          cases hS1 : L.asSigma p1 with
          | none => rw [hS1] at h12; exact False.elim h12
          | some s1 =>
            rw [hS1] at h12 hV12
            rcases h12 with ⟨_, _, hF12, hSnd12⟩
            cases T3 with
            | lower p3 =>
              dsimp only [nextAsSigma] at h23 ⊢
              cases hS3 : L.asSigma p3 with
              | none => rw [hS3] at h23; exact False.elim h23
              | some s3 =>
                rw [hS3] at h23; dsimp only [Option.map] at h23 ⊢
                dsimp only [NextValEqLower] at hV13
                rw [L.valEq_sigma_sigma s1 s3 hS1 hS3] at hV13
                have hV23f := ihA.triV s1.fstTy (.lower s3.fstTy) hF12 h23.2.2.1
                  _ _ (ULift.up (s3.toPair x3.down).1) hV12.2.2.1 hV13.2.2.1
                refine ⟨h23.1, h23.2.1, hV23f,
                  (ihB x2.1).triV (s1.sndTy _) (.lower (s3.sndTy _))
                    (hSnd12 _ _ hV12.2.2.1) (h23.2.2.2 _ _ hV23f)
                    _ _ (ULift.up (s3.toPair x3.down).2) hV12.2.2.2 hV13.2.2.2⟩
            | up v3 =>
              cases v3 with
              | atom _ => exact False.elim h23
              | pi _ _ => exact False.elim h23
              | lift _ => exact False.elim h23
              | sigma m1' m2' vA3 vB3 =>
                dsimp only [nextAsSigma] at h23 ⊢
                dsimp only [NextValEqLower, NextValEqLowerView] at hV13
                rw [hS1] at hV13
                have hV23f := ihA.triV s1.fstTy vA3 hF12 h23.2.2.1
                  _ _ _ hV12.2.2.1 hV13.2.2.1
                refine ⟨h23.1, h23.2.1, hV23f,
                  (ihB x2.1).triV (s1.sndTy _) (vB3 _)
                    (hSnd12 _ _ hV12.2.2.1) (h23.2.2.2 _ _ hV23f)
                    _ _ _ hV12.2.2.2 hV13.2.2.2⟩ }
    | _, .lift vA2 =>
      let ihA := propsLower_code vA2
      { symm := fun p1 h12 => by
          dsimp only [NextEqLower, NextEqLowerView] at h12
          dsimp only [NextEq, NextEqView, nextAsLift]
          cases hL1 : L.asLift p1 with
          | none => rw [hL1] at h12; exact False.elim h12
          | some l1 =>
            rw [hL1] at h12; dsimp only [Option.map]
            exact ihA.symm l1.inner h12
        trans := fun p1 {_} T3 h12 h23 => by
          dsimp only [NextEqLower, NextEqLowerView] at h12
          dsimp only [NextEq, NextEqView] at h23
          cases hL1 : L.asLift p1 with
          | none => rw [hL1] at h12; exact False.elim h12
          | some l1 =>
            rw [hL1] at h12
            cases T3 with
            | lower p3 =>
              dsimp only [nextAsLift] at h23
              dsimp only [NextEqLower]
              rw [L.eq_lift_iff l1 hL1]
              cases hL3 : L.asLift p3 with
              | none => rw [hL3] at h23; exact False.elim h23
              | some l3 =>
                rw [hL3] at h23; dsimp only [Option.map] at h23
                exact ihA.trans l1.inner (.lower l3.inner) h12 h23
            | up v3 =>
              cases v3 with
              | atom _ => exact False.elim h23
              | pi _ _ => exact False.elim h23
              | sigma _ _ _ _ => exact False.elim h23
              | lift vA3 =>
                dsimp only [nextAsLift] at h23
                dsimp only [NextEqLower, NextEqLowerView]; rw [hL1]
                exact ihA.trans l1.inner vA3 h12 h23
        bij := fun p1 h12 => by
          dsimp only [NextEqLower, NextEqLowerView] at h12
          cases hL1 : L.asLift p1 with
          | none => rw [hL1] at h12; exact False.elim h12
          | some l1 =>
            rw [hL1] at h12
            refine (l1.bijLift.trans (IsSemBij.lift (ihA.bij l1.inner
              h12))).congr
              (fun x1 x2 => ?_)
            dsimp only [NextValEqLower, NextValEqLowerView]; rw [hL1]
            constructor
            · rintro ⟨y1, hy1, hy2⟩; dsimp only; exact hy1.symm ▸ hy2
            · intro h; exact ⟨ULift.up (l1.unlift x1), rfl, h⟩
        symmV := fun p1 h12 x1 x2 => by
          dsimp only [NextEqLower, NextEqLowerView] at h12
          dsimp only [NextValEqLower, NextValEqLowerView, NextValEq,
            NextValEqView,
            nextAsLift]
          cases hL1 : L.asLift p1 with
          | none => rw [hL1] at h12; exact False.elim h12
          | some l1 =>
            rw [hL1] at h12; dsimp only [Option.map]
            exact ihA.symmV l1.inner h12 (l1.unlift x1) x2.down
        transV := fun p1 {_} T3 h12 h23 x1 x2 x3 hV12 hV23 => by
          dsimp only [NextEqLower, NextEqLowerView] at h12
          dsimp only [NextEq, NextEqView] at h23
          dsimp only [NextValEqLower, NextValEqLowerView] at hV12
          dsimp only [NextValEq, NextValEqView] at hV23
          cases hL1 : L.asLift p1 with
          | none => rw [hL1] at h12; exact False.elim h12
          | some l1 =>
            rw [hL1] at h12 hV12
            cases T3 with
            | lower p3 =>
              dsimp only [nextAsLift] at h23 hV23
              cases hL3 : L.asLift p3 with
              | none => rw [hL3] at h23; exact False.elim h23
              | some l3 =>
                rw [hL3] at h23 hV23; dsimp only [Option.map] at h23 hV23
                dsimp only [NextValEqLower]
                rw [L.valEq_lift_lift l1 l3 hL1 hL3]
                exact ihA.transV l1.inner (.lower l3.inner) h12 h23 _ _ _ hV12
                  hV23
            | up v3 =>
              cases v3 with
              | atom _ => exact False.elim h23
              | pi _ _ => exact False.elim h23
              | sigma _ _ _ _ => exact False.elim h23
              | lift vA3 =>
                dsimp only [nextAsLift] at h23 hV23
                dsimp only [NextValEqLower, NextValEqLowerView]; rw [hL1]
                exact ihA.transV l1.inner vA3 h12 h23 _ _ _ hV12 hV23
        triV := fun p1 {_} T3 h12 h23 x1 x2 x3 hV12 hV13 => by
          dsimp only [NextEqLower, NextEqLowerView] at h12
          dsimp only [NextEq, NextEqView] at h23
          dsimp only [NextValEqLower, NextValEqLowerView] at hV12
          dsimp only [NextValEq, NextValEqView]
          cases hL1 : L.asLift p1 with
          | none => rw [hL1] at h12; exact False.elim h12
          | some l1 =>
            rw [hL1] at h12 hV12
            cases T3 with
            | lower p3 =>
              dsimp only [nextAsLift] at h23 ⊢
              cases hL3 : L.asLift p3 with
              | none => rw [hL3] at h23; exact False.elim h23
              | some l3 =>
                rw [hL3] at h23; dsimp only [Option.map] at h23 ⊢
                dsimp only [NextValEqLower] at hV13
                rw [L.valEq_lift_lift l1 l3 hL1 hL3] at hV13
                exact ihA.triV l1.inner (.lower l3.inner) h12 h23
                  _ _ (ULift.up (l3.unlift x3.down)) hV12 hV13
            | up v3 =>
              cases v3 with
              | atom _ => exact False.elim h23
              | pi _ _ => exact False.elim h23
              | sigma _ _ _ _ => exact False.elim h23
              | lift vA3 =>
                dsimp only [nextAsLift] at h23 ⊢
                dsimp only [NextValEqLower, NextValEqLowerView] at hV13
                rw [hL1] at hV13
                exact ihA.triV l1.inner vA3 h12 h23 _ _ _ hV12 hV13 }
end

public structure PropsNext.{u} {prog : CProgram} {L : SemLayer.{u} prog}
    {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}}
    {A1 : SemType.{u + 1}} (T1 : NextCode prog L Atom elAtom A1) : Prop where
  refl : NextEq T1 T1
  reflV : ∀ x, NextValEq T1 T1 x x
  symm : ∀ {A2 : SemType.{u + 1}} (T2 : NextCode prog L Atom elAtom A2),
    NextEq T1 T2 → NextEq T2 T1
  trans : ∀ {A2 A3 : SemType.{u + 1}} (T2 : NextCode prog L Atom elAtom A2)
    (T3 : NextCode prog L Atom elAtom A3), NextEq T1 T2 → NextEq T2 T3 →
      NextEq T1 T3
  bij : ∀ {A2 : SemType.{u + 1}} (T2 : NextCode prog L Atom elAtom A2),
    NextEq T1 T2 → IsSemBij A1 A2 (NextValEq T1 T2)
  symmV : ∀ {A2 : SemType.{u + 1}} (T2 : NextCode prog L Atom elAtom A2),
    NextEq T1 T2 → ∀ x1 x2, NextValEq T1 T2 x1 x2 ↔ NextValEq T2 T1 x2 x1
  transV : ∀ {A2 A3 : SemType.{u + 1}} (T2 : NextCode prog L Atom elAtom A2)
    (T3 : NextCode prog L Atom elAtom A3), NextEq T1 T2 → NextEq T2 T3 →
    ∀ x1 x2 x3, NextValEq T1 T2 x1 x2 → NextValEq T2 T3 x2 x3 →
      NextValEq T1 T3 x1 x3
  triV : ∀ {A2 A3 : SemType.{u + 1}} (T2 : NextCode prog L Atom elAtom A2)
    (T3 : NextCode prog L Atom elAtom A3), NextEq T1 T2 → NextEq T2 T3 →
    ∀ x1 x2 x3, NextValEq T1 T2 x1 x2 → NextValEq T1 T3 x1 x3 →
      NextValEq T2 T3 x2 x3

mutual
  public theorem propsNext_code.{u} {prog : CProgram} {L : SemLayer.{u} prog}
      {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}} :
      {A1 : SemType.{u + 1}} → (T1 : NextCode prog L Atom elAtom A1) →
      PropsNext T1
    | _, .lower p1 =>
      { refl := L.refl p1
        reflV := fun x => L.reflV p1 x.down
        symm := fun {_} T2 h => (propsLower_code T2).symm p1 h
        trans := fun {_ _} T2 T3 h12 h23 =>
          (propsLower_code T2).trans p1 T3 h12 h23
        bij := fun {_} T2 h =>
          IsSemBij.embedLeft ((propsLower_code T2).bij p1 h)
        symmV := fun {_} T2 h x1 x2 =>
          (propsLower_code T2).symmV p1 h x1.down x2
        transV := fun {_ _} T2 T3 h12 h23 x1 x2 x3 hV12 hV23 =>
          (propsLower_code T2).transV p1 T3 h12 h23 x1.down x2 x3 hV12 hV23
        triV := fun {_ _} T2 T3 h12 h23 x1 x2 x3 hV12 hV13 =>
          (propsLower_code T2).triV p1 T3 h12 h23 x1.down x2 x3 hV12 hV13 }
    | _, .up v1 => propsNext_view v1

  public theorem propsNext_view.{u} {prog : CProgram} {L : SemLayer.{u} prog}
      {Atom : Type (u + 1)} {elAtom : Atom → SemType.{u + 1}} :
      {A1 : SemType.{u + 1}} → (v1 : NextView prog L Atom elAtom A1) →
      PropsNext (.up v1)
    | _, .atom a1 =>
      { refl := rfl
        reflV := fun _ => ⟨rfl, rfl⟩
        symm := fun {_} T2 h => by
          cases T2 with
          | lower _ => exact False.elim h
          | up v2 => cases v2 with
            | atom a2 => exact h.symm
            | _ => exact False.elim h
        trans := fun {_ _} T2 T3 h12 h23 => by
          cases T2 with
          | lower _ => exact False.elim h12
          | up v2 => cases v2 with
            | atom a2 =>
              cases T3 with
              | lower _ => exact False.elim h23
              | up v3 => cases v3 with
                | atom a3 => exact h12.trans h23
                | _ => exact False.elim h23
            | _ => exact False.elim h12
        bij := fun {_} T2 h => by
          cases T2 with
          | lower _ => exact False.elim h
          | up v2 => cases v2 with
            | atom a2 =>
              dsimp only [NextEq, NextEqView] at h; subst h
              exact (IsSemBij.refl _).congr (fun x1 x2 =>
                ⟨fun hx => ⟨rfl, hx⟩, fun ⟨_, hx⟩ => hx⟩)
            | _ => exact False.elim h
        symmV := fun {_} T2 h x1 x2 => by
          cases T2 with
          | lower _ => exact False.elim h
          | up v2 => cases v2 with
            | atom a2 =>
              dsimp only [NextEq, NextEqView] at h; subst h
              exact ⟨fun ⟨_, hx⟩ => ⟨rfl, hx.symm⟩, fun ⟨_, hx⟩ => ⟨rfl,
                hx.symm⟩⟩
            | _ => exact False.elim h
        transV := fun {_ _} T2 T3 h12 h23 x1 x2 x3 hV12 hV23 => by
          cases T2 with
          | lower _ => exact False.elim h12
          | up v2 => cases v2 with
            | atom a2 =>
              dsimp only [NextEq, NextEqView] at h12; subst h12
              cases T3 with
              | lower _ => exact False.elim h23
              | up v3 => cases v3 with
                | atom a3 =>
                  dsimp only [NextEq, NextEqView] at h23; subst h23
                  rcases hV12 with ⟨_, hx12⟩; rcases hV23 with ⟨_, hx23⟩
                  exact ⟨rfl, hx12.trans hx23⟩
                | _ => exact False.elim h23
            | _ => exact False.elim h12
        triV := fun {_ _} T2 T3 h12 h23 x1 x2 x3 hV12 hV13 => by
          cases T2 with
          | lower _ => exact False.elim h12
          | up v2 => cases v2 with
            | atom a2 =>
              dsimp only [NextEq, NextEqView] at h12; subst h12
              cases T3 with
              | lower _ => exact False.elim h23
              | up v3 => cases v3 with
                | atom a3 =>
                  dsimp only [NextEq, NextEqView] at h23; subst h23
                  rcases hV12 with ⟨_, hx12⟩; rcases hV13 with ⟨_, hx13⟩
                  exact ⟨rfl, hx12.symm.trans hx13⟩
                | _ => exact False.elim h23
            | _ => exact False.elim h12 }
    | _, .pi (A := D1) (B := C1) vA1 vB1 =>
      let ihA := propsNext_code vA1
      let ihB (a1 : D1.Carrier) := propsNext_code (vB1 a1)
      match hP1 : nextViewPropOf (.pi vA1 vB1) with
      | some q1 =>
        have hP1N := nextAsProp_up_eq_some (.pi vA1 vB1) hP1
        { refl := by
            rw [nextEq_prop_iff _ hP1N, hP1N]
            exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
          reflV := fun _ => by
            dsimp only [NextValEq, NextValEqView]; rw [hP1]; trivial
          symm := fun {_} T2 h12 => by
            rw [nextEq_prop_iff _ hP1N] at h12
            cases hP2 : nextAsProp ⟨_, T2⟩ with
            | none => rw [hP2] at h12; exact False.elim h12
            | some pr2 =>
              rw [hP2] at h12
              rw [nextEq_prop_iff pr2 hP2, hP1N]
              exact ⟨h12.1.symm, fun c => (h12.2 c).symm⟩
          trans := fun {_ _} T2 T3 h12 h23 => by
            rw [nextEq_prop_iff _ hP1N] at h12
            cases hP2 : nextAsProp ⟨_, T2⟩ with
            | none => rw [hP2] at h12; exact False.elim h12
            | some pr2 =>
              rw [hP2] at h12
              rw [nextEq_prop_iff pr2 hP2] at h23
              cases hP3 : nextAsProp ⟨_, T3⟩ with
              | none => rw [hP3] at h23; exact False.elim h23
              | some pr3 =>
                rw [hP3] at h23
                rw [nextEq_prop_iff _ hP1N, hP3]
                exact ⟨h12.1.trans h23.1, fun c => (h12.2 c).trans (h23.2 c)⟩
          bij := fun {_} T2 h12 => by
            rw [nextEq_prop_iff _ hP1N] at h12
            cases hP2 : nextAsProp ⟨_, T2⟩ with
            | none => rw [hP2] at h12; exact False.elim h12
            | some pr2 =>
              rw [hP2] at h12
              refine (IsSemBij.ofPropBij (nextViewPropOf_bij (.pi vA1 vB1) hP1)
                pr2.bijProp h12.1 h12.2).congr (fun x1 x2 => ?_)
              dsimp only [NextValEq, NextValEqView]; rw [hP1]
          symmV := fun {_} T2 h12 x1 x2 => by
            rw [nextEq_prop_iff _ hP1N] at h12
            cases hP2 : nextAsProp ⟨_, T2⟩ with
            | none => rw [hP2] at h12; exact False.elim h12
            | some pr2 =>
              rw [hP2] at h12
              have h21 : NextEq T2 (.up (.pi vA1 vB1)) := by
                rw [nextEq_prop_iff pr2 hP2, hP1N]
                exact ⟨h12.1.symm, fun c => (h12.2 c).symm⟩
              have hL : NextValEq (.up (.pi vA1 vB1)) T2 x1 x2 ↔ True := by
                dsimp only [NextValEq, NextValEqView]; rw [hP1]
              exact hL.trans (nextValEq_prop_iff pr2 hP2 h21 x2 x1).symm
          transV := fun {_ _} _ _ _ _ _ _ _ _ _ => by
            dsimp only [NextValEq, NextValEqView]; rw [hP1]; trivial
          triV := fun {_ _} T2 T3 h12 h23 _ x2 x3 _ _ => by
            rw [nextEq_prop_iff _ hP1N] at h12
            cases hP2 : nextAsProp ⟨_, T2⟩ with
            | none => rw [hP2] at h12; exact False.elim h12
            | some pr2 =>
                exact (nextValEq_prop_iff pr2 hP2 h23 x2 x3).mpr trivial }
      | none =>
        have hPi1N := nextAsPi_up_pi_eq_some vA1 vB1 hP1
        { refl := by
            dsimp only [NextEq, NextEqView]; rw [hP1, hPi1N]
            refine ⟨ihA.refl, fun a1 a2 hV => ?_⟩
            have hEq :=
              (ihA.bij vA1 ihA.refl).leftUnique a1 a2 a2 hV (ihA.reflV a2)
            subst hEq; exact (ihB a1).refl
          reflV := fun x => by
            dsimp only [NextValEq, NextValEqView]; rw [hP1, hPi1N]
            intro a1 a2 hV
            have hEq :=
              (ihA.bij vA1 ihA.refl).leftUnique a1 a2 a2 hV (ihA.reflV a2)
            subst hEq; exact (ihB a1).reflV _
          symm := fun {_} T2 h12 => by
            dsimp only [NextEq, NextEqView] at h12; rw [hP1] at h12
            cases T2 with
            | lower p2 =>
              dsimp only [nextAsPi] at h12
              dsimp only [NextEq, NextEqLower, NextEqLowerView]; rw [hP1]
              cases hPi2 : L.asPi p2 with
              | none => rw [hPi2] at h12; exact False.elim h12
              | some pi2 =>
                rw [hPi2] at h12; dsimp only [Option.map] at h12
                refine ⟨ihA.symm (.lower pi2.dom) h12.1, fun a2 a1 hV21 => ?_⟩
                have hV12 :=
                  (ihA.symmV (.lower pi2.dom) h12.1 a1 (ULift.up a2)).mpr hV21
                exact (ihB a1).symm (.lower (pi2.cod a2)) (h12.2 a1 (ULift.up
                  a2) hV12)
            | up v2 =>
              cases v2 with
              | atom _ => exact False.elim h12
              | sigma _ _ _ _ => exact False.elim h12
              | lift _ => exact False.elim h12
              | pi vA2 vB2 =>
                cases hP2 : nextViewPropOf (.pi vA2 vB2) with
                | some q2 =>
                  rw [nextAsPi_up_pi_eq_none vA2 vB2 hP2] at h12
                  exact False.elim h12
                | none =>
                  rw [nextAsPi_up_pi_eq_some vA2 vB2 hP2] at h12
                  dsimp only [NextEq, NextEqView]; rw [hP2, hPi1N]
                  refine ⟨ihA.symm vA2 h12.1, fun a2 a1 hV21 => ?_⟩
                  have hV12 := (ihA.symmV vA2 h12.1 a1 a2).mpr hV21
                  exact (ihB a1).symm (vB2 a2) (h12.2 a1 a2 hV12)
          trans := fun {_ _} T2 T3 h12 h23 => by
            dsimp only [NextEq, NextEqView] at h12 ⊢; rw [hP1] at h12 ⊢
            cases T2 with
            | lower p2 =>
              dsimp only [nextAsPi] at h12
              cases hPi2 : L.asPi p2 with
              | none => rw [hPi2] at h12; exact False.elim h12
              | some pi2 =>
                rw [hPi2] at h12; dsimp only [Option.map] at h12
                cases T3 with
                | lower p3 =>
                  dsimp only [NextEq, NextEqLower] at h23
                  rw [L.eq_pi_iff pi2 hPi2] at h23
                  dsimp only [nextAsPi]
                  cases hPi3 : L.asPi p3 with
                  | none => rw [hPi3] at h23; exact False.elim h23
                  | some pi3 =>
                    rw [hPi3] at h23; dsimp only [Option.map]
                    refine ⟨ihA.trans (.lower pi2.dom) (.lower pi3.dom) h12.1
                      h23.1,
                      fun a1 a3 hV13 => ?_⟩
                    obtain ⟨a2, hV12⟩ :=
                      (ihA.bij (.lower pi2.dom) h12.1).total a1
                    have hV23 := ihA.triV (.lower pi2.dom) (.lower pi3.dom)
                      h12.1 h23.1 a1 a2 a3 hV12 hV13
                    exact (ihB a1).trans (.lower (pi2.cod a2.down))
                      (.lower (pi3.cod a3.down))
                      (h12.2 a1 a2 hV12) (h23.2 a2.down a3.down hV23)
                | up v3 =>
                  cases v3 with
                  | atom _ => exact False.elim h23
                  | sigma _ _ _ _ =>
                    dsimp only [NextEq, NextEqLower, NextEqLowerView] at h23
                    rw [L.asSigma_none_of_ne
                      (by rw [L.tag_pi pi2 hPi2]; decide)] at h23
                    exact False.elim h23
                  | lift _ =>
                    dsimp only [NextEq, NextEqLower, NextEqLowerView] at h23
                    rw [L.asLift_none_of_ne (by rw [L.tag_pi pi2 hPi2]; decide)]
                      at h23
                    exact False.elim h23
                  | pi vA3 vB3 =>
                    dsimp only [NextEq, NextEqLower, NextEqLowerView] at h23
                    cases hP3 : nextViewPropOf (.pi vA3 vB3) with
                    | some q3 =>
                      rw [hP3,
                        L.asProp_none_of_ne (by rw [L.tag_pi pi2 hPi2]; decide)]
                        at h23
                      exact False.elim h23
                    | none =>
                      rw [hP3, hPi2] at h23
                      rw [nextAsPi_up_pi_eq_some vA3 vB3 hP3]
                      refine ⟨ihA.trans (.lower pi2.dom) vA3 h12.1 h23.1,
                        fun a1 a3 hV13 => ?_⟩
                      obtain ⟨a2, hV12⟩ :=
                        (ihA.bij (.lower pi2.dom) h12.1).total a1
                      have hV23 := ihA.triV (.lower pi2.dom) vA3
                        h12.1 h23.1 a1 a2 a3 hV12 hV13
                      exact (ihB a1).trans (.lower (pi2.cod a2.down)) (vB3 a3)
                        (h12.2 a1 a2 hV12) (h23.2 a2.down a3 hV23)
            | up v2 =>
              cases v2 with
              | atom _ => exact False.elim h12
              | sigma _ _ _ _ => exact False.elim h12
              | lift _ => exact False.elim h12
              | pi vA2 vB2 =>
                cases hP2 : nextViewPropOf (.pi vA2 vB2) with
                | some q2 =>
                  rw [nextAsPi_up_pi_eq_none vA2 vB2 hP2] at h12
                  exact False.elim h12
                | none =>
                  rw [nextAsPi_up_pi_eq_some vA2 vB2 hP2] at h12
                  dsimp only [NextEq, NextEqView] at h23; rw [hP2] at h23
                  cases hPi3 : nextAsPi ⟨_, T3⟩ with
                  | none => rw [hPi3] at h23; exact False.elim h23
                  | some pi3 =>
                    rw [hPi3] at h23
                    refine ⟨ihA.trans vA2 pi3.dom.2 h12.1 h23.1,
                      fun a1 a3 hV13 => ?_⟩
                    obtain ⟨a2, hV12⟩ := (ihA.bij vA2 h12.1).total a1
                    have hV23 :=
                      ihA.triV vA2 pi3.dom.2 h12.1 h23.1 a1 a2 a3 hV12 hV13
                    exact (ihB a1).trans (vB2 a2) (pi3.cod a3).2
                      (h12.2 a1 a2 hV12) (h23.2 a2 a3 hV23)
          bij := fun {_} T2 h12 => by
            dsimp only [NextEq, NextEqView] at h12; rw [hP1] at h12
            cases hPi2 : nextAsPi ⟨_, T2⟩ with
            | none => rw [hPi2] at h12; exact False.elim h12
            | some pi2 =>
              rw [hPi2] at h12
              have hPiB := (IsSemBij.pi (prog := prog) (ihA.bij pi2.dom.2 h12.1)
                (fun a1 a2 hV =>
                  (ihB a1).bij (pi2.cod a2).2 (h12.2 a1 a2 hV))).trans
                pi2.bijPi.symm
              refine hPiB.congr (fun x1 x2 => ?_)
              dsimp only [NextValEq, NextValEqView]; rw [hP1, hPi2]
              constructor
              · rintro ⟨g, hg1, hg2⟩ a1 a2 hV
                rw [hg2 a2]; exact hg1 a1 a2 hV
              · intro h
                obtain ⟨g, hg⟩ := pi2.bijPi.total x2
                refine ⟨g, fun a1 a2 hV => ?_, hg⟩
                rw [← hg a2]; exact h a1 a2 hV
          symmV := fun {_} T2 h12 x1 x2 => by
            dsimp only [NextEq, NextEqView] at h12; rw [hP1] at h12
            cases T2 with
            | lower p2 =>
              dsimp only [nextAsPi] at h12
              dsimp only [NextValEq, NextValEqView, NextValEqLower,
                NextValEqLowerView, nextAsPi]
              rw [hP1]
              cases hPi2 : L.asPi p2 with
              | none => rw [hPi2] at h12; exact False.elim h12
              | some pi2 =>
                rw [hPi2] at h12; dsimp only [Option.map] at h12 ⊢
                constructor
                · intro h a2 a1 hV21
                  have hV12 :=
                    (ihA.symmV (.lower pi2.dom) h12.1 a1 (ULift.up a2)).mpr hV21
                  exact ((ihB a1).symmV (.lower (pi2.cod a2))
                    (h12.2 a1 (ULift.up a2) hV12) _ _).mp (h a1 (ULift.up a2)
                      hV12)
                · intro h a1 a2 hV12
                  have hV21 := (ihA.symmV (.lower pi2.dom) h12.1 a1 a2).mp hV12
                  exact ((ihB a1).symmV (.lower (pi2.cod a2.down))
                    (h12.2 a1 a2 hV12) _ _).mpr (h a2.down a1 hV21)
            | up v2 =>
              cases v2 with
              | atom _ => exact False.elim h12
              | sigma _ _ _ _ => exact False.elim h12
              | lift _ => exact False.elim h12
              | pi vA2 vB2 =>
                cases hP2 : nextViewPropOf (.pi vA2 vB2) with
                | some q2 =>
                  rw [nextAsPi_up_pi_eq_none vA2 vB2 hP2] at h12
                  exact False.elim h12
                | none =>
                  rw [nextAsPi_up_pi_eq_some vA2 vB2 hP2] at h12
                  dsimp only [NextValEq, NextValEqView]
                  rw [hP1, hP2, nextAsPi_up_pi_eq_some vA2 vB2 hP2, hPi1N]
                  constructor
                  · intro h a2 a1 hV21
                    have hV12 := (ihA.symmV vA2 h12.1 a1 a2).mpr hV21
                    exact ((ihB a1).symmV (vB2 a2) (h12.2 a1 a2 hV12) _ _).mp (h
                      a1 a2 hV12)
                  · intro h a1 a2 hV12
                    have hV21 := (ihA.symmV vA2 h12.1 a1 a2).mp hV12
                    exact ((ihB a1).symmV (vB2 a2) (h12.2 a1 a2 hV12) _ _).mpr
                      (h a2 a1 hV21)
          transV := fun {_ _} T2 T3 h12 h23 x1 x2 x3 hV12 hV23 => by
            dsimp only [NextEq, NextEqView] at h12
            dsimp only [NextValEq, NextValEqView] at hV12 ⊢
            rw [hP1] at h12 hV12 ⊢
            cases T2 with
            | lower p2 =>
              dsimp only [nextAsPi] at h12 hV12
              cases hPi2 : L.asPi p2 with
              | none => rw [hPi2] at h12; exact False.elim h12
              | some pi2 =>
                rw [hPi2] at h12 hV12; dsimp only [Option.map] at h12 hV12
                cases T3 with
                | lower p3 =>
                  dsimp only [NextEq, NextEqLower] at h23
                  dsimp only [NextValEq, NextValEqLower] at hV23
                  rw [L.eq_pi_iff pi2 hPi2] at h23
                  dsimp only [nextAsPi]
                  cases hPi3 : L.asPi p3 with
                  | none => rw [hPi3] at h23; exact False.elim h23
                  | some pi3 =>
                    rw [hPi3] at h23; dsimp only [Option.map]
                    rw [L.valEq_pi_pi pi2 pi3 hPi2 hPi3] at hV23
                    intro a1 a3 hV13a
                    obtain ⟨a2, hV12a⟩ :=
                      (ihA.bij (.lower pi2.dom) h12.1).total a1
                    have hV23a := ihA.triV (.lower pi2.dom) (.lower pi3.dom)
                      h12.1 h23.1 a1 a2 a3 hV12a hV13a
                    exact (ihB a1).transV (.lower (pi2.cod a2.down))
                      (.lower (pi3.cod a3.down))
                      (h12.2 a1 a2 hV12a) (h23.2 a2.down a3.down hV23a)
                      _ _ _ (hV12 a1 a2 hV12a) (hV23 a2.down a3.down hV23a)
                | up v3 =>
                  cases v3 with
                  | atom _ => exact False.elim h23
                  | sigma _ _ _ _ =>
                    dsimp only [NextEq, NextEqLower, NextEqLowerView] at h23
                    rw [L.asSigma_none_of_ne
                      (by rw [L.tag_pi pi2 hPi2]; decide)] at h23
                    exact False.elim h23
                  | lift _ =>
                    dsimp only [NextEq, NextEqLower, NextEqLowerView] at h23
                    rw [L.asLift_none_of_ne (by rw [L.tag_pi pi2 hPi2]; decide)]
                      at h23
                    exact False.elim h23
                  | pi vA3 vB3 =>
                    dsimp only [NextEq, NextEqLower, NextEqLowerView] at h23
                    dsimp only [NextValEq, NextValEqLower,
                      NextValEqLowerView] at hV23
                    cases hP3 : nextViewPropOf (.pi vA3 vB3) with
                    | some q3 =>
                      rw [hP3,
                        L.asProp_none_of_ne (by rw [L.tag_pi pi2 hPi2]; decide)]
                        at h23
                      exact False.elim h23
                    | none =>
                      rw [hP3, hPi2] at h23 hV23
                      rw [nextAsPi_up_pi_eq_some vA3 vB3 hP3]
                      intro a1 a3 hV13a
                      obtain ⟨a2, hV12a⟩ :=
                        (ihA.bij (.lower pi2.dom) h12.1).total a1
                      have hV23a := ihA.triV (.lower pi2.dom) vA3
                        h12.1 h23.1 a1 a2 a3 hV12a hV13a
                      exact (ihB a1).transV (.lower (pi2.cod a2.down)) (vB3 a3)
                        (h12.2 a1 a2 hV12a) (h23.2 a2.down a3 hV23a)
                        _ _ _ (hV12 a1 a2 hV12a) (hV23 a2.down a3 hV23a)
            | up v2 =>
              cases v2 with
              | atom _ => exact False.elim h12
              | sigma _ _ _ _ => exact False.elim h12
              | lift _ => exact False.elim h12
              | pi vA2 vB2 =>
                cases hP2 : nextViewPropOf (.pi vA2 vB2) with
                | some q2 =>
                  rw [nextAsPi_up_pi_eq_none vA2 vB2 hP2] at h12
                  exact False.elim h12
                | none =>
                  rw [nextAsPi_up_pi_eq_some vA2 vB2 hP2] at h12 hV12
                  dsimp only [NextEq, NextEqView] at h23
                  dsimp only [NextValEq, NextValEqView] at hV23
                  rw [hP2] at h23 hV23
                  cases hPi3 : nextAsPi ⟨_, T3⟩ with
                  | none => rw [hPi3] at h23; exact False.elim h23
                  | some pi3 =>
                    rw [hPi3] at h23 hV23
                    intro a1 a3 hV13a
                    obtain ⟨a2, hV12a⟩ := (ihA.bij vA2 h12.1).total a1
                    have hV23a :=
                      ihA.triV vA2 pi3.dom.2 h12.1 h23.1 a1 a2 a3 hV12a hV13a
                    exact (ihB a1).transV (vB2 a2) (pi3.cod a3).2
                      (h12.2 a1 a2 hV12a) (h23.2 a2 a3 hV23a)
                      _ _ _ (hV12 a1 a2 hV12a) (hV23 a2 a3 hV23a)
          triV := fun {_ _} T2 T3 h12 h23 x1 x2 x3 hV12 hV13 => by
            dsimp only [NextEq, NextEqView] at h12
            dsimp only [NextValEq, NextValEqView] at hV12 hV13
            rw [hP1] at h12 hV12 hV13
            cases T2 with
            | lower p2 =>
              dsimp only [nextAsPi] at h12 hV12
              cases hPi2 : L.asPi p2 with
              | none => rw [hPi2] at h12; exact False.elim h12
              | some pi2 =>
                rw [hPi2] at h12 hV12; dsimp only [Option.map] at h12 hV12
                cases T3 with
                | lower p3 =>
                  dsimp only [NextEq, NextEqLower] at h23
                  dsimp only [NextValEq, NextValEqLower]
                  rw [L.eq_pi_iff pi2 hPi2] at h23
                  cases hPi3 : L.asPi p3 with
                  | none => rw [hPi3] at h23; exact False.elim h23
                  | some pi3 =>
                    rw [hPi3] at h23
                    rw [L.valEq_pi_pi pi2 pi3 hPi2 hPi3]
                    dsimp only [nextAsPi] at hV13
                    rw [hPi3] at hV13; dsimp only [Option.map] at hV13
                    intro a2 a3 hV23a
                    obtain ⟨a1, hV12a⟩ :=
                      (ihA.bij (.lower pi2.dom) h12.1).surj (ULift.up a2)
                    have hV13a := ihA.transV (.lower pi2.dom) (.lower pi3.dom)
                      h12.1 h23.1 a1 (ULift.up a2) (ULift.up a3) hV12a hV23a
                    exact (ihB a1).triV (.lower (pi2.cod a2)) (.lower (pi3.cod
                      a3))
                      (h12.2 a1 (ULift.up a2) hV12a) (h23.2 a2 a3 hV23a)
                      _ _ _ (hV12 a1 (ULift.up a2) hV12a) (hV13 a1 (ULift.up a3)
                        hV13a)
                | up v3 =>
                  cases v3 with
                  | atom _ => exact False.elim h23
                  | sigma _ _ _ _ =>
                    dsimp only [NextEq, NextEqLower, NextEqLowerView] at h23
                    rw [L.asSigma_none_of_ne
                      (by rw [L.tag_pi pi2 hPi2]; decide)] at h23
                    exact False.elim h23
                  | lift _ =>
                    dsimp only [NextEq, NextEqLower, NextEqLowerView] at h23
                    rw [L.asLift_none_of_ne (by rw [L.tag_pi pi2 hPi2]; decide)]
                      at h23
                    exact False.elim h23
                  | pi vA3 vB3 =>
                    dsimp only [NextEq, NextEqLower, NextEqLowerView] at h23
                    dsimp only [NextValEq, NextValEqLower, NextValEqLowerView]
                    cases hP3 : nextViewPropOf (.pi vA3 vB3) with
                    | some q3 =>
                      rw [hP3,
                        L.asProp_none_of_ne (by rw [L.tag_pi pi2 hPi2]; decide)]
                        at h23
                      exact False.elim h23
                    | none =>
                      rw [hP3] at h23; dsimp only at h23 ⊢; rw [hPi2] at h23 ⊢
                      rw [nextAsPi_up_pi_eq_some vA3 vB3 hP3] at hV13
                      intro a2 a3 hV23a
                      obtain ⟨a1, hV12a⟩ :=
                        (ihA.bij (.lower pi2.dom) h12.1).surj (ULift.up a2)
                      have hV13a := ihA.transV (.lower pi2.dom) vA3
                        h12.1 h23.1 a1 (ULift.up a2) a3 hV12a hV23a
                      exact (ihB a1).triV (.lower (pi2.cod a2)) (vB3 a3)
                        (h12.2 a1 (ULift.up a2) hV12a) (h23.2 a2 a3 hV23a)
                        _ _ _ (hV12 a1 (ULift.up a2) hV12a) (hV13 a1 a3 hV13a)
            | up v2 =>
              cases v2 with
              | atom _ => exact False.elim h12
              | sigma _ _ _ _ => exact False.elim h12
              | lift _ => exact False.elim h12
              | pi vA2 vB2 =>
                cases hP2 : nextViewPropOf (.pi vA2 vB2) with
                | some q2 =>
                  rw [nextAsPi_up_pi_eq_none vA2 vB2 hP2] at h12
                  exact False.elim h12
                | none =>
                  rw [nextAsPi_up_pi_eq_some vA2 vB2 hP2] at h12 hV12
                  dsimp only [NextEq, NextEqView] at h23
                  dsimp only [NextValEq, NextValEqView]
                  rw [hP2] at h23 ⊢
                  cases hPi3 : nextAsPi ⟨_, T3⟩ with
                  | none => rw [hPi3] at h23; exact False.elim h23
                  | some pi3 =>
                    rw [hPi3] at h23 hV13
                    intro a2 a3 hV23a
                    obtain ⟨a1, hV12a⟩ := (ihA.bij vA2 h12.1).surj a2
                    have hV13a :=
                      ihA.transV vA2 pi3.dom.2 h12.1 h23.1 a1 a2 a3 hV12a hV23a
                    exact (ihB a1).triV (vB2 a2) (pi3.cod a3).2
                      (h12.2 a1 a2 hV12a) (h23.2 a2 a3 hV23a)
                      _ _ _ (hV12 a1 a2 hV12a) (hV13 a1 a3 hV13a) }
    | _, .sigma m1 m2 (A := D1) (B := C1) vA1 vB1 =>
      let ihA := propsNext_code vA1
      let ihB (a1 : D1.Carrier) := propsNext_code (vB1 a1)
      { refl := by
          dsimp only [NextEq, NextEqView, nextAsSigma]
          refine ⟨rfl, rfl, ihA.refl, fun a1 a2 hV => ?_⟩
          have hEq :=
            (ihA.bij vA1 ihA.refl).leftUnique a1 a2 a2 hV (ihA.reflV a2)
          subst hEq; exact (ihB a1).refl
        reflV := fun x => by
          dsimp only [NextValEq, NextValEqView, nextAsSigma]
          exact ⟨rfl, rfl, ihA.reflV x.1, (ihB x.1).reflV x.2⟩
        symm := fun {_} T2 h12 => by
          dsimp only [NextEq, NextEqView] at h12
          cases T2 with
          | lower p2 =>
            dsimp only [nextAsSigma] at h12
            dsimp only [NextEq, NextEqLower, NextEqLowerView]
            cases hS2 : L.asSigma p2 with
            | none => rw [hS2] at h12; exact False.elim h12
            | some s2 =>
              rw [hS2] at h12; dsimp only [Option.map] at h12
              rcases h12 with ⟨hm1, hm2, hF, hSnd⟩
              refine ⟨hm1.symm, hm2.symm, ihA.symm (.lower s2.fstTy) hF,
                fun a2 a1 hV21 => ?_⟩
              have hV12 :=
                (ihA.symmV (.lower s2.fstTy) hF a1 (ULift.up a2)).mpr hV21
              exact (ihB a1).symm (.lower (s2.sndTy a2)) (hSnd a1 (ULift.up a2)
                hV12)
          | up v2 =>
            cases v2 with
            | sigma m1' m2' vA2 vB2 =>
              dsimp only [nextAsSigma] at h12
              dsimp only [NextEq, NextEqView, nextAsSigma]
              rcases h12 with ⟨hm1, hm2, hF, hSnd⟩
              refine ⟨hm1.symm, hm2.symm, ihA.symm vA2 hF, fun a2 a1 hV21 => ?_⟩
              have hV12 := (ihA.symmV vA2 hF a1 a2).mpr hV21
              exact (ihB a1).symm (vB2 a2) (hSnd a1 a2 hV12)
            | _ => exact False.elim h12
        trans := fun {_ _} T2 T3 h12 h23 => by
          dsimp only [NextEq, NextEqView] at h12 ⊢
          cases T2 with
          | lower p2 =>
            dsimp only [nextAsSigma] at h12
            cases hS2 : L.asSigma p2 with
            | none => rw [hS2] at h12; exact False.elim h12
            | some s2 =>
              rw [hS2] at h12; dsimp only [Option.map] at h12
              rcases h12 with ⟨hm1, hm2, hF12, hSnd12⟩
              cases T3 with
              | lower p3 =>
                dsimp only [NextEq, NextEqLower] at h23
                rw [L.eq_sigma_iff s2 hS2] at h23
                dsimp only [nextAsSigma]
                cases hS3 : L.asSigma p3 with
                | none => rw [hS3] at h23; exact False.elim h23
                | some s3 =>
                  rw [hS3] at h23; dsimp only [Option.map]
                  rcases h23 with ⟨hm1', hm2', hF23, hSnd23⟩
                  refine ⟨hm1.trans hm1', hm2.trans hm2',
                    ihA.trans (.lower s2.fstTy) (.lower s3.fstTy) hF12 hF23,
                    fun a1 a3 hV13 => ?_⟩
                  obtain ⟨a2, hV12⟩ := (ihA.bij (.lower s2.fstTy) hF12).total a1
                  have hV23 := ihA.triV (.lower s2.fstTy) (.lower s3.fstTy)
                    hF12 hF23 a1 a2 a3 hV12 hV13
                  exact (ihB a1).trans (.lower (s2.sndTy a2.down)) (.lower
                    (s3.sndTy a3.down))
                    (hSnd12 a1 a2 hV12) (hSnd23 a2.down a3.down hV23)
              | up v3 =>
                cases v3 with
                | sigma m1' m2' vA3 vB3 =>
                  dsimp only [NextEq, NextEqLower, NextEqLowerView] at h23
                  rw [hS2] at h23
                  dsimp only [nextAsSigma]
                  rcases h23 with ⟨hm1', hm2', hF23, hSnd23⟩
                  refine ⟨hm1.trans hm1', hm2.trans hm2',
                    ihA.trans (.lower s2.fstTy) vA3 hF12 hF23, fun a1 a3 hV13 =>
                      ?_⟩
                  obtain ⟨a2, hV12⟩ := (ihA.bij (.lower s2.fstTy) hF12).total a1
                  have hV23 :=
                    ihA.triV (.lower s2.fstTy) vA3 hF12 hF23 a1 a2 a3 hV12 hV13
                  exact (ihB a1).trans (.lower (s2.sndTy a2.down)) (vB3 a3)
                    (hSnd12 a1 a2 hV12) (hSnd23 a2.down a3 hV23)
                | atom _ => exact False.elim h23
                | pi vA3 vB3 =>
                  exact False.elim (nextEqLowerView_pi_false_of_none vA3 vB3
                    (L.asProp_none_of_ne (by rw [L.tag_sigma s2 hS2]; decide))
                    (L.asPi_none_of_ne (by rw [L.tag_sigma s2 hS2]; decide))
                      h23)
                | lift _ =>
                  dsimp only [NextEq, NextEqLower, NextEqLowerView] at h23
                  rw [L.asLift_none_of_ne (by rw [L.tag_sigma s2 hS2]; decide)]
                    at h23
                  exact False.elim h23
          | up v2 =>
            cases v2 with
            | sigma m1' m2' vA2 vB2 =>
              dsimp only [nextAsSigma] at h12
              dsimp only [NextEq, NextEqView] at h23
              cases hS3 : nextAsSigma ⟨_, T3⟩ with
              | none => rw [hS3] at h23; exact False.elim h23
              | some s3 =>
                rw [hS3] at h23
                rcases h12 with ⟨hm1, hm2, hF12, hSnd12⟩
                rcases h23 with ⟨hm1', hm2', hF23, hSnd23⟩
                refine ⟨hm1.trans hm1', hm2.trans hm2',
                  ihA.trans vA2 s3.fstTy.2 hF12 hF23, fun a1 a3 hV13 => ?_⟩
                obtain ⟨a2, hV12⟩ := (ihA.bij vA2 hF12).total a1
                have hV23 :=
                  ihA.triV vA2 s3.fstTy.2 hF12 hF23 a1 a2 a3 hV12 hV13
                exact (ihB a1).trans (vB2 a2) (s3.sndTy a3).2
                  (hSnd12 a1 a2 hV12) (hSnd23 a2 a3 hV23)
            | _ => exact False.elim h12
        bij := fun {_} T2 h12 => by
          dsimp only [NextEq, NextEqView] at h12
          cases hS2 : nextAsSigma ⟨_, T2⟩ with
          | none => rw [hS2] at h12; exact False.elim h12
          | some s2 =>
            rw [hS2] at h12
            rcases h12 with ⟨hm1, hm2, hF, hSnd⟩
            have hSigB : IsSemBij (SemType.sigma m1 m2 D1 C1)
                (SemType.sigma s2.m1 s2.m2 s2.fstTy.1 (fun a => (s2.sndTy a).1))
                (fun p q => NextValEq vA1 s2.fstTy.2 p.1 q.1 ∧
                  NextValEq (vB1 p.1) (s2.sndTy q.1).2 p.2 q.2) := by
              rw [← hm1, ← hm2]
              exact IsSemBij.sigma (ihA.bij s2.fstTy.2 hF)
                (fun a1 a2 hV => (ihB a1).bij (s2.sndTy a2).2 (hSnd a1 a2 hV))
            refine (hSigB.trans s2.bijSigma.symm).congr (fun x1 x2 => ?_)
            dsimp only [NextValEq, NextValEqView]; rw [hS2]
            constructor
            · rintro ⟨q, ⟨hf, hs⟩, hEq⟩
              subst hEq; exact ⟨hm1, hm2, hf, hs⟩
            · rintro ⟨_, _, hf, hs⟩
              exact ⟨s2.toPair x2, ⟨hf, hs⟩, rfl⟩
        symmV := fun {_} T2 h12 x1 x2 => by
          dsimp only [NextEq, NextEqView] at h12
          cases T2 with
          | lower p2 =>
            dsimp only [nextAsSigma] at h12
            dsimp only [NextValEq, NextValEqView, NextValEqLower,
              NextValEqLowerView,
              nextAsSigma]
            cases hS2 : L.asSigma p2 with
            | none => rw [hS2] at h12; exact False.elim h12
            | some s2 =>
              rw [hS2] at h12; dsimp only [Option.map] at h12 ⊢
              rcases h12 with ⟨hm1, hm2, hF, hSnd⟩
              constructor
              · rintro ⟨_, _, hf, hs⟩
                have hf' := (ihA.symmV (.lower s2.fstTy) hF _ _).mp hf
                have hs' :=
                  ((ihB x1.1).symmV (.lower (s2.sndTy _)) (hSnd _ _ hf) _ _).mp
                  hs
                exact ⟨hm1.symm, hm2.symm, hf', hs'⟩
              · rintro ⟨_, _, hf', hs'⟩
                have hf :=
                  (ihA.symmV (.lower s2.fstTy) hF x1.1 (ULift.up (s2.toPair
                  x2.down).1)).mpr hf'
                have hs :=
                  ((ihB x1.1).symmV (.lower (s2.sndTy (s2.toPair x2.down).1))
                  (hSnd _ _ hf) x1.2 (ULift.up (s2.toPair x2.down).2)).mpr hs'
                exact ⟨hm1, hm2, hf, hs⟩
          | up v2 =>
            cases v2 with
            | sigma m1' m2' vA2 vB2 =>
              dsimp only [nextAsSigma] at h12
              dsimp only [NextValEq, NextValEqView, nextAsSigma]
              rcases h12 with ⟨hm1, hm2, hF, hSnd⟩
              constructor
              · rintro ⟨_, _, hf, hs⟩
                have hf' := (ihA.symmV vA2 hF _ _).mp hf
                have hs' := ((ihB x1.1).symmV (vB2 _) (hSnd _ _ hf) _ _).mp hs
                exact ⟨hm1.symm, hm2.symm, hf', hs'⟩
              · rintro ⟨_, _, hf', hs'⟩
                have hf := (ihA.symmV vA2 hF _ _).mpr hf'
                have hs := ((ihB x1.1).symmV (vB2 _) (hSnd _ _ hf) _ _).mpr hs'
                exact ⟨hm1, hm2, hf, hs⟩
            | _ => exact False.elim h12
        transV := fun {_ _} T2 T3 h12 h23 x1 x2 x3 hV12 hV23 => by
          dsimp only [NextEq, NextEqView] at h12
          dsimp only [NextValEq, NextValEqView] at hV12 ⊢
          cases T2 with
          | lower p2 =>
            dsimp only [nextAsSigma] at h12 hV12
            cases hS2 : L.asSigma p2 with
            | none => rw [hS2] at h12; exact False.elim h12
            | some s2 =>
              rw [hS2] at h12 hV12; dsimp only [Option.map] at h12 hV12
              rcases h12 with ⟨hm1, hm2, hF12, hSnd12⟩
              cases T3 with
              | lower p3 =>
                dsimp only [NextEq, NextEqLower] at h23
                dsimp only [NextValEq, NextValEqLower] at hV23
                rw [L.eq_sigma_iff s2 hS2] at h23
                dsimp only [nextAsSigma]
                cases hS3 : L.asSigma p3 with
                | none => rw [hS3] at h23; exact False.elim h23
                | some s3 =>
                  rw [hS3] at h23; dsimp only [Option.map]
                  rw [L.valEq_sigma_sigma s2 s3 hS2 hS3] at hV23
                  refine ⟨hm1.trans h23.1, hm2.trans h23.2.1,
                    ihA.transV (.lower s2.fstTy) (.lower s3.fstTy) hF12
                      h23.2.2.1
                      _ _ _ hV12.2.2.1 hV23.2.2.1,
                    (ihB x1.1).transV (.lower (s2.sndTy (s2.toPair x2.down).1))
                      (.lower (s3.sndTy (s3.toPair x3.down).1))
                      (hSnd12 _ _ hV12.2.2.1) (h23.2.2.2 _ _ hV23.2.2.1)
                      _ _ _ hV12.2.2.2 hV23.2.2.2⟩
              | up v3 =>
                cases v3 with
                | sigma m1' m2' vA3 vB3 =>
                  dsimp only [NextEq, NextEqLower, NextEqLowerView] at h23
                  dsimp only [NextValEq, NextValEqLower,
                    NextValEqLowerView] at hV23
                  rw [hS2] at h23 hV23
                  dsimp only [nextAsSigma]
                  refine ⟨hm1.trans h23.1, hm2.trans h23.2.1,
                    ihA.transV (.lower s2.fstTy) vA3 hF12 h23.2.2.1
                      _ _ _ hV12.2.2.1 hV23.2.2.1,
                    (ihB x1.1).transV (.lower (s2.sndTy _)) (vB3 _)
                      (hSnd12 _ _ hV12.2.2.1) (h23.2.2.2 _ _ hV23.2.2.1)
                      _ _ _ hV12.2.2.2 hV23.2.2.2⟩
                | atom _ => exact False.elim h23
                | pi vA3 vB3 =>
                  exact False.elim (nextEqLowerView_pi_false_of_none vA3 vB3
                    (L.asProp_none_of_ne (by rw [L.tag_sigma s2 hS2]; decide))
                    (L.asPi_none_of_ne (by rw [L.tag_sigma s2 hS2]; decide))
                      h23)
                | lift _ =>
                  dsimp only [NextEq, NextEqLower, NextEqLowerView] at h23
                  rw [L.asLift_none_of_ne (by rw [L.tag_sigma s2 hS2]; decide)]
                    at h23
                  exact False.elim h23
          | up v2 =>
            cases v2 with
            | sigma m1' m2' vA2 vB2 =>
              dsimp only [nextAsSigma] at h12 hV12
              dsimp only [NextEq, NextEqView] at h23
              dsimp only [NextValEq, NextValEqView] at hV23
              cases hS3 : nextAsSigma ⟨_, T3⟩ with
              | none => rw [hS3] at h23; exact False.elim h23
              | some s3 =>
                rw [hS3] at h23 hV23
                refine ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1,
                  ihA.transV vA2 s3.fstTy.2 h12.2.2.1 h23.2.2.1
                    _ _ _ hV12.2.2.1 hV23.2.2.1,
                  (ihB x1.1).transV (vB2 _) (s3.sndTy _).2
                    (h12.2.2.2 _ _ hV12.2.2.1) (h23.2.2.2 _ _ hV23.2.2.1)
                    _ _ _ hV12.2.2.2 hV23.2.2.2⟩
            | _ => exact False.elim h12
        triV := fun {_ _} T2 T3 h12 h23 x1 x2 x3 hV12 hV13 => by
          dsimp only [NextEq, NextEqView] at h12
          dsimp only [NextValEq, NextValEqView] at hV12 hV13
          cases T2 with
          | lower p2 =>
            dsimp only [nextAsSigma] at h12 hV12
            cases hS2 : L.asSigma p2 with
            | none => rw [hS2] at h12; exact False.elim h12
            | some s2 =>
              rw [hS2] at h12 hV12; dsimp only [Option.map] at h12 hV12
              rcases h12 with ⟨_, _, hF12, hSnd12⟩
              cases T3 with
              | lower p3 =>
                dsimp only [NextEq, NextEqLower] at h23
                dsimp only [NextValEq, NextValEqLower]
                rw [L.eq_sigma_iff s2 hS2] at h23
                cases hS3 : L.asSigma p3 with
                | none => rw [hS3] at h23; exact False.elim h23
                | some s3 =>
                  rw [hS3] at h23
                  dsimp only [nextAsSigma] at hV13; rw [hS3] at hV13
                  dsimp only [Option.map] at hV13
                  rw [L.valEq_sigma_sigma s2 s3 hS2 hS3]
                  have hV23f := ihA.triV (.lower s2.fstTy) (.lower s3.fstTy)
                    hF12 h23.2.2.1 _ _ _ hV12.2.2.1 hV13.2.2.1
                  refine ⟨h23.1, h23.2.1, hV23f,
                    (ihB x1.1).triV (.lower (s2.sndTy (s2.toPair x2.down).1))
                      (.lower (s3.sndTy (s3.toPair x3.down).1))
                      (hSnd12 _ _ hV12.2.2.1) (h23.2.2.2 _ _ hV23f)
                      _ _ _ hV12.2.2.2 hV13.2.2.2⟩
              | up v3 =>
                cases v3 with
                | sigma m1' m2' vA3 vB3 =>
                  dsimp only [NextEq, NextEqLower, NextEqLowerView] at h23
                  dsimp only [NextValEq, NextValEqLower, NextValEqLowerView]
                  rw [hS2] at h23 ⊢
                  dsimp only [nextAsSigma] at hV13
                  have hV23f := ihA.triV (.lower s2.fstTy) vA3
                    hF12 h23.2.2.1 _ _ _ hV12.2.2.1 hV13.2.2.1
                  refine ⟨h23.1, h23.2.1, hV23f,
                    (ihB x1.1).triV (.lower (s2.sndTy _)) (vB3 _)
                      (hSnd12 _ _ hV12.2.2.1) (h23.2.2.2 _ _ hV23f)
                      _ _ _ hV12.2.2.2 hV13.2.2.2⟩
                | atom _ => exact False.elim h23
                | pi vA3 vB3 =>
                  exact False.elim (nextEqLowerView_pi_false_of_none vA3 vB3
                    (L.asProp_none_of_ne (by rw [L.tag_sigma s2 hS2]; decide))
                    (L.asPi_none_of_ne (by rw [L.tag_sigma s2 hS2]; decide))
                      h23)
                | lift _ =>
                  dsimp only [NextEq, NextEqLower, NextEqLowerView] at h23
                  rw [L.asLift_none_of_ne (by rw [L.tag_sigma s2 hS2]; decide)]
                    at h23
                  exact False.elim h23
          | up v2 =>
            cases v2 with
            | sigma m1' m2' vA2 vB2 =>
              dsimp only [nextAsSigma] at h12 hV12
              dsimp only [NextEq, NextEqView] at h23
              dsimp only [NextValEq, NextValEqView]
              cases hS3 : nextAsSigma ⟨_, T3⟩ with
              | none => rw [hS3] at h23; exact False.elim h23
              | some s3 =>
                rw [hS3] at h23 hV13
                have hV23f := ihA.triV vA2 s3.fstTy.2 h12.2.2.1 h23.2.2.1
                  _ _ _ hV12.2.2.1 hV13.2.2.1
                refine ⟨h23.1, h23.2.1, hV23f,
                  (ihB x1.1).triV (vB2 _) (s3.sndTy _).2
                    (h12.2.2.2 _ _ hV12.2.2.1) (h23.2.2.2 _ _ hV23f)
                    _ _ _ hV12.2.2.2 hV13.2.2.2⟩
            | _ => exact False.elim h12 }
    | _, .lift vA1 =>
      let ihA := propsNext_code vA1
      { refl := ihA.refl
        reflV := fun x => ihA.reflV x.down
        symm := fun {_} T2 h12 => by
          dsimp only [NextEq, NextEqView] at h12
          cases T2 with
          | lower p2 =>
            dsimp only [nextAsLift] at h12
            dsimp only [NextEq, NextEqLower, NextEqLowerView]
            cases hL2 : L.asLift p2 with
            | none => rw [hL2] at h12; exact False.elim h12
            | some l2 =>
              rw [hL2] at h12; dsimp only [Option.map] at h12
              exact ihA.symm (.lower l2.inner) h12
          | up v2 =>
            cases v2 with
            | lift vA2 => exact ihA.symm vA2 h12
            | _ => exact False.elim h12
        trans := fun {_ _} T2 T3 h12 h23 => by
          dsimp only [NextEq, NextEqView] at h12 ⊢
          cases T2 with
          | lower p2 =>
            dsimp only [nextAsLift] at h12
            cases hL2 : L.asLift p2 with
            | none => rw [hL2] at h12; exact False.elim h12
            | some l2 =>
              rw [hL2] at h12; dsimp only [Option.map] at h12
              cases T3 with
              | lower p3 =>
                dsimp only [NextEq, NextEqLower] at h23
                rw [L.eq_lift_iff l2 hL2] at h23
                dsimp only [nextAsLift]
                cases hL3 : L.asLift p3 with
                | none => rw [hL3] at h23; exact False.elim h23
                | some l3 =>
                  rw [hL3] at h23; dsimp only [Option.map]
                  exact ihA.trans (.lower l2.inner) (.lower l3.inner) h12 h23
              | up v3 =>
                cases v3 with
                | lift vA3 =>
                  dsimp only [NextEq, NextEqLower, NextEqLowerView] at h23
                  rw [hL2] at h23
                  exact ihA.trans (.lower l2.inner) vA3 h12 h23
                | atom _ => exact False.elim h23
                | pi vA3 vB3 =>
                  exact False.elim (nextEqLowerView_pi_false_of_none vA3 vB3
                    (L.asProp_none_of_ne (by rw [L.tag_lift l2 hL2]; decide))
                    (L.asPi_none_of_ne (by rw [L.tag_lift l2 hL2]; decide)) h23)
                | sigma _ _ _ _ =>
                  dsimp only [NextEq, NextEqLower, NextEqLowerView] at h23
                  rw [L.asSigma_none_of_ne (by rw [L.tag_lift l2 hL2]; decide)]
                    at h23
                  exact False.elim h23
          | up v2 =>
            cases v2 with
            | lift vA2 =>
              dsimp only [NextEq, NextEqView] at h23
              cases hL3 : nextAsLift ⟨_, T3⟩ with
              | none => rw [hL3] at h23; exact False.elim h23
              | some l3 =>
                  rw [hL3] at h23; exact ihA.trans vA2 l3.inner.2 h12 h23
            | _ => exact False.elim h12
        bij := fun {_} T2 h12 => by
          dsimp only [NextEq, NextEqView] at h12
          cases hL2 : nextAsLift ⟨_, T2⟩ with
          | none => rw [hL2] at h12; exact False.elim h12
          | some l2 =>
            rw [hL2] at h12
            refine ((IsSemBij.lift (ihA.bij l2.inner.2 h12)).trans
              l2.bijLift.symm).congr
              (fun x1 x2 => ?_)
            dsimp only [NextValEq, NextValEqView]; rw [hL2]
            constructor
            · rintro ⟨y2, hy1, hy2⟩; dsimp only; exact hy2.symm ▸ hy1
            · intro h; exact ⟨ULift.up (l2.unlift x2), h, rfl⟩
        symmV := fun {_} T2 h12 x1 x2 => by
          dsimp only [NextEq, NextEqView] at h12
          cases T2 with
          | lower p2 =>
            dsimp only [nextAsLift] at h12
            dsimp only [NextValEq, NextValEqView, NextValEqLower,
              NextValEqLowerView,
              nextAsLift]
            cases hL2 : L.asLift p2 with
            | none => rw [hL2] at h12; exact False.elim h12
            | some l2 =>
              rw [hL2] at h12; dsimp only [Option.map] at h12 ⊢
              exact ihA.symmV (.lower l2.inner) h12 x1.down (ULift.up (l2.unlift
                x2.down))
          | up v2 =>
            cases v2 with
            | lift vA2 => exact ihA.symmV vA2 h12 x1.down x2.down
            | _ => exact False.elim h12
        transV := fun {_ _} T2 T3 h12 h23 x1 x2 x3 hV12 hV23 => by
          dsimp only [NextEq, NextEqView] at h12
          dsimp only [NextValEq, NextValEqView] at hV12 ⊢
          cases T2 with
          | lower p2 =>
            dsimp only [nextAsLift] at h12 hV12
            cases hL2 : L.asLift p2 with
            | none => rw [hL2] at h12; exact False.elim h12
            | some l2 =>
              rw [hL2] at h12 hV12; dsimp only [Option.map] at h12 hV12
              cases T3 with
              | lower p3 =>
                dsimp only [NextEq, NextEqLower] at h23
                dsimp only [NextValEq, NextValEqLower] at hV23
                rw [L.eq_lift_iff l2 hL2] at h23
                dsimp only [nextAsLift]
                cases hL3 : L.asLift p3 with
                | none => rw [hL3] at h23; exact False.elim h23
                | some l3 =>
                  rw [hL3] at h23; dsimp only [Option.map]
                  rw [L.valEq_lift_lift l2 l3 hL2 hL3] at hV23
                  exact ihA.transV (.lower l2.inner) (.lower l3.inner) h12 h23
                    _ _ _ hV12 hV23
              | up v3 =>
                cases v3 with
                | lift vA3 =>
                  dsimp only [NextEq, NextEqLower, NextEqLowerView] at h23
                  dsimp only [NextValEq, NextValEqLower,
                    NextValEqLowerView] at hV23
                  rw [hL2] at h23 hV23
                  exact ihA.transV (.lower l2.inner) vA3 h12 h23 _ _ _ hV12 hV23
                | atom _ => exact False.elim h23
                | pi vA3 vB3 =>
                  exact False.elim (nextEqLowerView_pi_false_of_none vA3 vB3
                    (L.asProp_none_of_ne (by rw [L.tag_lift l2 hL2]; decide))
                    (L.asPi_none_of_ne (by rw [L.tag_lift l2 hL2]; decide)) h23)
                | sigma _ _ _ _ =>
                  dsimp only [NextEq, NextEqLower, NextEqLowerView] at h23
                  rw [L.asSigma_none_of_ne (by rw [L.tag_lift l2 hL2]; decide)]
                    at h23
                  exact False.elim h23
          | up v2 =>
            cases v2 with
            | lift vA2 =>
              dsimp only [NextEq, NextEqView] at h23
              dsimp only [NextValEq, NextValEqView] at hV23
              cases hL3 : nextAsLift ⟨_, T3⟩ with
              | none => rw [hL3] at h23; exact False.elim h23
              | some l3 =>
                rw [hL3] at h23 hV23
                exact ihA.transV vA2 l3.inner.2 h12 h23 _ _ _ hV12 hV23
            | _ => exact False.elim h12
        triV := fun {_ _} T2 T3 h12 h23 x1 x2 x3 hV12 hV13 => by
          dsimp only [NextEq, NextEqView] at h12
          dsimp only [NextValEq, NextValEqView] at hV12 hV13
          cases T2 with
          | lower p2 =>
            dsimp only [nextAsLift] at h12 hV12
            cases hL2 : L.asLift p2 with
            | none => rw [hL2] at h12; exact False.elim h12
            | some l2 =>
              rw [hL2] at h12 hV12; dsimp only [Option.map] at h12 hV12
              cases T3 with
              | lower p3 =>
                dsimp only [NextEq, NextEqLower] at h23
                dsimp only [NextValEq, NextValEqLower]
                rw [L.eq_lift_iff l2 hL2] at h23
                cases hL3 : L.asLift p3 with
                | none => rw [hL3] at h23; exact False.elim h23
                | some l3 =>
                  rw [hL3] at h23
                  dsimp only [nextAsLift] at hV13; rw [hL3] at hV13
                  dsimp only [Option.map] at hV13
                  rw [L.valEq_lift_lift l2 l3 hL2 hL3]
                  exact ihA.triV (.lower l2.inner) (.lower l3.inner) h12 h23
                    _ _ _ hV12 hV13
              | up v3 =>
                cases v3 with
                | lift vA3 =>
                  dsimp only [NextEq, NextEqLower, NextEqLowerView] at h23
                  dsimp only [NextValEq, NextValEqLower, NextValEqLowerView]
                  rw [hL2] at h23 ⊢
                  exact ihA.triV (.lower l2.inner) vA3 h12 h23 _ _ _ hV12 hV13
                | atom _ => exact False.elim h23
                | pi vA3 vB3 =>
                  exact False.elim (nextEqLowerView_pi_false_of_none vA3 vB3
                    (L.asProp_none_of_ne (by rw [L.tag_lift l2 hL2]; decide))
                    (L.asPi_none_of_ne (by rw [L.tag_lift l2 hL2]; decide)) h23)
                | sigma _ _ _ _ =>
                  dsimp only [NextEq, NextEqLower, NextEqLowerView] at h23
                  rw [L.asSigma_none_of_ne (by rw [L.tag_lift l2 hL2]; decide)]
                    at h23
                  exact False.elim h23
          | up v2 =>
            cases v2 with
            | lift vA2 =>
              dsimp only [NextEq, NextEqView] at h23
              dsimp only [NextValEq, NextValEqView]
              cases hL3 : nextAsLift ⟨_, T3⟩ with
              | none => rw [hL3] at h23; exact False.elim h23
              | some l3 =>
                rw [hL3] at h23 hV13
                exact ihA.triV vA2 l3.inner.2 h12 h23 _ _ _ hV12 hV13
            | _ => exact False.elim h12 }
end

@[expose] public def nextSpaceSetoid.{u} {prog : CProgram} (L : SemLayer.{u}
    prog)
    (Atom : Type (u + 1)) (elAtom : Atom → SemType.{u + 1}) :
    Setoid (NextSpaceTy prog L Atom elAtom) where
  r t1 t2 := NextEq (.up t1.2) (.up t2.2)
  iseqv :=
    { refl := fun t => (propsNext_view t.2).refl
      symm := fun {t1 _} h => (propsNext_view t1.2).symm _ h
      trans := fun {t1 _ _} h1 h2 => (propsNext_view t1.2).trans _ _ h1 h2 }

@[expose] public def SemType.nextSpace.{u} {prog : CProgram} (L : SemLayer.{u}
    prog)
    (Atom : Type (u + 1)) (elAtom : Atom → SemType.{u + 1}) :
    SemType.{u + 2} where
  Carrier := Quotient (nextSpaceSetoid L Atom elAtom)
  valRel _ _ := True
  realized _ := ⟨.intTy .u64, trivial⟩

@[expose] public def nextLayer.{u} {prog : CProgram} (L : SemLayer.{u} prog)
    (Atom : Type (u + 1)) (elAtom : Atom → SemType.{u + 1}) :
    SemLayer.{u + 1} prog where
  Code := NextCodeTy prog L Atom elAtom
  el := Sigma.fst
  EqT T1 T2 := NextEq T1.2 T2.2
  ValEq T1 T2 x1 x2 := NextValEq T1.2 T2.2 x1 x2
  asProp := nextAsProp
  asPi := nextAsPi
  asSigma := nextAsSigma
  asLift := nextAsLift
  refl T := (propsNext_code T.2).refl
  reflV T x := (propsNext_code T.2).reflV x
  symm T1 T2 h := (propsNext_code T1.2).symm T2.2 h
  trans T1 T2 T3 h1 h2 := (propsNext_code T1.2).trans T2.2 T3.2 h1 h2
  bij T1 T2 h := (propsNext_code T1.2).bij T2.2 h
  symmV T1 T2 h x1 x2 := (propsNext_code T1.2).symmV T2.2 h x1 x2
  transV T1 T2 T3 h1 h2 x1 x2 x3 :=
    (propsNext_code T1.2).transV T2.2 T3.2 h1 h2 x1 x2 x3
  triV T1 T2 T3 h1 h2 x1 x2 x3 :=
    (propsNext_code T1.2).triV T2.2 T3.2 h1 h2 x1 x2 x3
  viewTag T :=
    match T with
    | ⟨_, .lower p⟩ => L.viewTag p
    | ⟨_, .up (.atom _)⟩ => 0
    | ⟨_, .up (.pi vA vB)⟩ =>
      if (nextViewPropOf (.pi vA vB)).isSome then 1 else 2
    | ⟨_, .up (.sigma _ _ _ _)⟩ => 3
    | ⟨_, .up (.lift _)⟩ => 4
  tag_prop {T} p h := by
    rcases T with ⟨_, c⟩
    cases c with
    | up v =>
      dsimp only [nextAsProp] at h
      split at h
      · cases h
      · rename_i q hV
        cases v with
        | atom _ => cases hV
        | sigma _ _ _ _ => cases hV
        | lift _ => cases hV
        | pi vA vB => simp [hV]
    | lower q =>
      dsimp only [nextAsProp] at h
      cases hQ : L.asProp q with
      | none => rw [hQ] at h; cases h
      | some pr => exact L.tag_prop pr hQ
  tag_pi {T} pi h := by
    rcases T with ⟨_, c⟩
    cases c with
    | up v =>
      cases v with
      | atom _ => cases h
      | sigma _ _ _ _ => cases h
      | lift _ => cases h
      | pi vA vB =>
        have hNone := nextViewPropOf_none_of_asPi vA vB h
        simp [hNone]
    | lower q =>
      dsimp only [nextAsPi] at h
      cases hQ : L.asPi q with
      | none => rw [hQ] at h; cases h
      | some pv => exact L.tag_pi pv hQ
  tag_sigma {T} s h := by
    rcases T with ⟨_, c⟩
    cases c with
    | up v => cases v <;> first | rfl | cases h
    | lower q =>
      dsimp only [nextAsSigma] at h
      cases hQ : L.asSigma q with
      | none => rw [hQ] at h; cases h
      | some sv => exact L.tag_sigma sv hQ
  tag_lift {T} l h := by
    rcases T with ⟨_, c⟩
    cases c with
    | up v => cases v <;> first | rfl | cases h
    | lower q =>
      dsimp only [nextAsLift] at h
      cases hQ : L.asLift q with
      | none => rw [hQ] at h; cases h
      | some lv => exact L.tag_lift lv hQ
  eq_prop_iff {T1 T2} p1 hP1 := by
    rcases T1 with ⟨A1, c1⟩; rcases T2 with ⟨A2, c2⟩
    refine (nextEq_prop_iff (c1 := c1) (c2 := c2) p1 hP1).trans ?_
    cases nextAsProp ⟨A2, c2⟩ <;> exact Iff.rfl
  valEq_prop {T1 T2} p1 hP1 hEq x1 x2 := by
    rcases T1 with ⟨A1, c1⟩; rcases T2 with ⟨A2, c2⟩
    exact nextValEq_prop_iff (c1 := c1) (c2 := c2) p1 hP1 hEq x1 x2
  eq_pi_iff {T1 T2} pi1 hPi1 := by
    rcases T1 with ⟨_, c1⟩
    cases c1 with
    | up v1 =>
      cases v1 with
      | pi vA1 vB1 =>
        have hNone := nextViewPropOf_none_of_asPi vA1 vB1 hPi1
        rw [nextAsPi_up_pi_eq_some vA1 vB1 hNone] at hPi1; cases hPi1
        rcases T2 with ⟨_, c2⟩
        dsimp only [NextEq, NextEqView]; rw [hNone]
        cases nextAsPi ⟨_, c2⟩ <;> exact Iff.rfl
      | atom _ => cases hPi1
      | sigma _ _ _ _ => cases hPi1
      | lift _ => cases hPi1
    | lower p1' =>
      dsimp only [nextAsPi] at hPi1
      cases hPi1' : L.asPi p1' with
      | none => rw [hPi1'] at hPi1; cases hPi1
      | some pv1 =>
        rw [hPi1'] at hPi1; dsimp only [Option.map] at hPi1; cases hPi1
        have hP1None : L.asProp p1' = none :=
          L.asProp_none_of_ne (by rw [L.tag_pi pv1 hPi1']; decide)
        rcases T2 with ⟨_, c2⟩
        cases c2 with
        | lower p2' =>
          dsimp only [NextEq, NextEqLower, nextAsPi]
          rw [L.eq_pi_iff pv1 hPi1']
          cases hPi2 : L.asPi p2' with
          | none => rfl
          | some pv2 =>
            dsimp only [Option.map]
            exact ⟨fun ⟨hDom, hCod⟩ => ⟨hDom, fun a1 a2 hV =>
              hCod a1.down a2.down hV⟩,
              fun ⟨hDom, hCod⟩ => ⟨hDom, fun a1 a2 hV => hCod ⟨a1⟩ ⟨a2⟩ hV⟩⟩
        | up v2 =>
          cases v2 with
          | pi vA2 vB2 =>
            dsimp only [NextEq, NextEqLower, NextEqLowerView]
            cases hP2 : nextViewPropOf (.pi vA2 vB2) with
            | some q2 =>
              rw [nextAsPi_up_pi_eq_none vA2 vB2 hP2, hP1None]
            | none =>
              rw [nextAsPi_up_pi_eq_some vA2 vB2 hP2, hPi1']
              exact ⟨fun ⟨hDom, hCod⟩ => ⟨hDom, fun a1 a2 hV =>
                hCod a1.down a2 hV⟩,
                fun ⟨hDom, hCod⟩ => ⟨hDom, fun a1 a2 hV => hCod ⟨a1⟩ a2 hV⟩⟩
          | atom _ => rfl
          | sigma _ _ _ _ =>
            dsimp only [NextEq, NextEqLower, NextEqLowerView, nextAsPi]
            rw [L.asSigma_none_of_ne (by rw [L.tag_pi pv1 hPi1']; decide)]
          | lift _ =>
            dsimp only [NextEq, NextEqLower, NextEqLowerView, nextAsPi]
            rw [L.asLift_none_of_ne (by rw [L.tag_pi pv1 hPi1']; decide)]
  valEq_pi_pi {T1 T2} pi1 pi2 hPi1 hPi2 x1 x2 := by
    rcases T1 with ⟨_, c1⟩
    cases c1 with
    | up v1 =>
      cases v1 with
      | pi vA1 vB1 =>
        have hNone := nextViewPropOf_none_of_asPi vA1 vB1 hPi1
        rw [nextAsPi_up_pi_eq_some vA1 vB1 hNone] at hPi1; cases hPi1
        rcases T2 with ⟨_, c2⟩
        dsimp only [NextValEq, NextValEqView]
        rw [hNone, hPi2]
      | atom _ => cases hPi1
      | sigma _ _ _ _ => cases hPi1
      | lift _ => cases hPi1
    | lower p1' =>
      dsimp only [nextAsPi] at hPi1
      cases hPi1' : L.asPi p1' with
      | none => rw [hPi1'] at hPi1; cases hPi1
      | some pv1 =>
        rw [hPi1'] at hPi1; dsimp only [Option.map] at hPi1; cases hPi1
        rcases T2 with ⟨_, c2⟩
        cases c2 with
        | lower p2' =>
          dsimp only [nextAsPi] at hPi2
          cases hPi2' : L.asPi p2' with
          | none => rw [hPi2'] at hPi2; cases hPi2
          | some pv2 =>
            rw [hPi2'] at hPi2; dsimp only [Option.map] at hPi2; cases hPi2
            dsimp only [NextValEq, NextValEqLower]
            rw [L.valEq_pi_pi pv1 pv2 hPi1' hPi2']
            exact ⟨fun h a1 a2 hV => h a1.down a2.down hV,
              fun h a1 a2 hV => h ⟨a1⟩ ⟨a2⟩ hV⟩
        | up v2 =>
          cases v2 with
          | pi vA2 vB2 =>
            have hNone2 := nextViewPropOf_none_of_asPi vA2 vB2 hPi2
            rw [nextAsPi_up_pi_eq_some vA2 vB2 hNone2] at hPi2; cases hPi2
            dsimp only [NextValEq, NextValEqLower, NextValEqLowerView]
            rw [hNone2, hPi1']
            exact ⟨fun h a1 a2 hV => h a1.down a2 hV,
              fun h a1 a2 hV => h ⟨a1⟩ a2 hV⟩
          | atom _ => cases hPi2
          | sigma _ _ _ _ => cases hPi2
          | lift _ => cases hPi2
  eq_sigma_iff {T1 T2} s1 hSig1 := by
    rcases T1 with ⟨_, c1⟩
    cases c1 with
    | up v1 =>
      cases v1 with
      | sigma _ _ _ _ =>
        dsimp only [nextAsSigma] at hSig1; cases hSig1
        rcases T2 with ⟨_, c2⟩; dsimp only [NextEq, NextEqView]
        cases nextAsSigma ⟨_, c2⟩ <;> exact Iff.rfl
      | atom _ => cases hSig1
      | pi _ _ => cases hSig1
      | lift _ => cases hSig1
    | lower p1' =>
      dsimp only [nextAsSigma] at hSig1
      cases hS1' : L.asSigma p1' with
      | none => rw [hS1'] at hSig1; cases hSig1
      | some sv1 =>
        rw [hS1'] at hSig1; dsimp only [Option.map] at hSig1; cases hSig1
        rcases T2 with ⟨_, c2⟩
        cases c2 with
        | lower p2' =>
          dsimp only [NextEq, NextEqLower, nextAsSigma]
          rw [L.eq_sigma_iff sv1 hS1']
          cases hS2' : L.asSigma p2' with
          | none => rfl
          | some sv2 =>
            dsimp only [Option.map]
            exact ⟨fun ⟨h1, h2, hF, hS⟩ => ⟨h1, h2, hF, fun a1 a2 hV =>
              hS a1.down a2.down hV⟩,
              fun ⟨h1, h2, hF, hS⟩ => ⟨h1, h2, hF, fun a1 a2 hV =>
                hS ⟨a1⟩ ⟨a2⟩ hV⟩⟩
        | up v2 =>
          cases v2 with
          | sigma m1 m2 vA2 vB2 =>
            dsimp only [NextEq, NextEqLower, NextEqLowerView, nextAsSigma]
            rw [hS1']
            exact ⟨fun ⟨h1, h2, hF, hS⟩ => ⟨h1, h2, hF, fun a1 a2 hV =>
              hS a1.down a2 hV⟩,
              fun ⟨h1, h2, hF, hS⟩ => ⟨h1, h2, hF, fun a1 a2 hV =>
                hS ⟨a1⟩ a2 hV⟩⟩
          | atom _ => rfl
          | pi vA2 vB2 =>
            exact ⟨fun h => False.elim (nextEqLowerView_pi_false_of_none vA2 vB2
              (L.asProp_none_of_ne (by rw [L.tag_sigma sv1 hS1']; decide))
              (L.asPi_none_of_ne (by rw [L.tag_sigma sv1 hS1']; decide)) h),
              False.elim⟩
          | lift _ =>
            dsimp only [NextEq, NextEqLower, NextEqLowerView, nextAsSigma]
            rw [L.asLift_none_of_ne (by rw [L.tag_sigma sv1 hS1']; decide)]
  valEq_sigma_sigma {T1 T2} s1 s2 hSig1 hSig2 x1 x2 := by
    rcases T1 with ⟨_, c1⟩
    cases c1 with
    | up v1 =>
      cases v1 with
      | sigma _ _ _ _ =>
        dsimp only [nextAsSigma] at hSig1; cases hSig1
        rcases T2 with ⟨_, c2⟩
        dsimp only [NextValEq, NextValEqView]; rw [hSig2]; exact Iff.rfl
      | atom _ => cases hSig1
      | pi _ _ => cases hSig1
      | lift _ => cases hSig1
    | lower p1' =>
      dsimp only [nextAsSigma] at hSig1
      cases hS1' : L.asSigma p1' with
      | none => rw [hS1'] at hSig1; cases hSig1
      | some sv1 =>
        rw [hS1'] at hSig1; dsimp only [Option.map] at hSig1; cases hSig1
        rcases T2 with ⟨_, c2⟩
        cases c2 with
        | lower p2' =>
          dsimp only [nextAsSigma] at hSig2
          cases hS2' : L.asSigma p2' with
          | none => rw [hS2'] at hSig2; cases hSig2
          | some sv2 =>
            rw [hS2'] at hSig2; dsimp only [Option.map] at hSig2; cases hSig2
            exact L.valEq_sigma_sigma sv1 sv2 hS1' hS2' x1.down x2.down
        | up v2 =>
          cases v2 with
          | sigma _ _ _ _ =>
            dsimp only [nextAsSigma] at hSig2; cases hSig2
            dsimp only [NextValEq, NextValEqLower, NextValEqLowerView]
            rw [hS1']; exact Iff.rfl
          | atom _ => cases hSig2
          | pi _ _ => cases hSig2
          | lift _ => cases hSig2
  eq_lift_iff {T1 T2} l1 hL1 := by
    rcases T1 with ⟨_, c1⟩
    cases c1 with
    | up v1 =>
      cases v1 with
      | lift _ =>
        dsimp only [nextAsLift] at hL1; cases hL1
        rcases T2 with ⟨_, c2⟩; dsimp only [NextEq, NextEqView]
        cases nextAsLift ⟨_, c2⟩ <;> exact Iff.rfl
      | atom _ => cases hL1
      | pi _ _ => cases hL1
      | sigma _ _ _ _ => cases hL1
    | lower p1' =>
      dsimp only [nextAsLift] at hL1
      cases hL1' : L.asLift p1' with
      | none => rw [hL1'] at hL1; cases hL1
      | some lv1 =>
        rw [hL1'] at hL1; dsimp only [Option.map] at hL1; cases hL1
        rcases T2 with ⟨_, c2⟩
        cases c2 with
        | lower p2' =>
          dsimp only [NextEq, NextEqLower, nextAsLift]
          rw [L.eq_lift_iff lv1 hL1']
          cases hL2' : L.asLift p2' <;> rfl
        | up v2 =>
          cases v2 with
          | lift _ =>
            dsimp only [NextEq, NextEqLower, NextEqLowerView, nextAsLift]
            rw [hL1']; exact Iff.rfl
          | atom _ => rfl
          | pi vA2 vB2 =>
            exact ⟨fun h => False.elim (nextEqLowerView_pi_false_of_none vA2 vB2
              (L.asProp_none_of_ne (by rw [L.tag_lift lv1 hL1']; decide))
              (L.asPi_none_of_ne (by rw [L.tag_lift lv1 hL1']; decide)) h),
              False.elim⟩
          | sigma _ _ _ _ =>
            dsimp only [NextEq, NextEqLower, NextEqLowerView, nextAsLift]
            rw [L.asSigma_none_of_ne (by rw [L.tag_lift lv1 hL1']; decide)]
  valEq_lift_lift {T1 T2} l1 l2 hL1 hL2 x1 x2 := by
    rcases T1 with ⟨_, c1⟩
    cases c1 with
    | up v1 =>
      cases v1 with
      | lift _ =>
        dsimp only [nextAsLift] at hL1; cases hL1
        rcases T2 with ⟨_, c2⟩
        dsimp only [NextValEq, NextValEqView]; rw [hL2]
      | atom _ => cases hL1
      | pi _ _ => cases hL1
      | sigma _ _ _ _ => cases hL1
    | lower p1' =>
      dsimp only [nextAsLift] at hL1
      cases hL1' : L.asLift p1' with
      | none => rw [hL1'] at hL1; cases hL1
      | some lv1 =>
        rw [hL1'] at hL1; dsimp only [Option.map] at hL1; cases hL1
        rcases T2 with ⟨_, c2⟩
        cases c2 with
        | lower p2' =>
          dsimp only [nextAsLift] at hL2
          cases hL2' : L.asLift p2' with
          | none => rw [hL2'] at hL2; cases hL2
          | some lv2 =>
            rw [hL2'] at hL2; dsimp only [Option.map] at hL2; cases hL2
            exact L.valEq_lift_lift lv1 lv2 hL1' hL2' x1.down x2.down
        | up v2 =>
          cases v2 with
          | lift _ =>
            dsimp only [nextAsLift] at hL2; cases hL2
            dsimp only [NextValEq, NextValEqLower,
              NextValEqLowerView]; rw [hL1']
          | atom _ => cases hL2
          | pi _ _ => cases hL2
          | sigma _ _ _ _ => cases hL2


end

end Proof.Core
