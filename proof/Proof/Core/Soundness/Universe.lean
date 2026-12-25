module

public import Proof.Core.Soundness.UniverseLayer

namespace Proof.Core

open Fun.Common
open Fun.Core

noncomputable section

/-! ### Level 1 (`Space 1`) & Level 2 (`Space 2`) Instantiations -/

@[expose] public def Atom1 : Type 1 := ULift.{1, 0} Bool

@[expose] public def elAtom1 (prog : CProgram) (a : Atom1) : SemType.{1} :=
  match a.down with
  | false => SemType.prop
  | true => SemType.space0 prog

public abbrev Space1Ty (prog : CProgram) : Type 2 :=
  NextSpaceTy prog (layer0 prog) Atom1 (elAtom1 prog)

@[expose] public def space1Setoid (prog : CProgram) : Setoid (Space1Ty prog) :=
  nextSpaceSetoid (layer0 prog) Atom1 (elAtom1 prog)

@[expose] public def SemType.space1 (prog : CProgram) : SemType.{2} :=
  SemType.nextSpace (layer0 prog) Atom1 (elAtom1 prog)

@[expose] public def layer1 (prog : CProgram) : SemLayer.{1} prog :=
  nextLayer (layer0 prog) Atom1 (elAtom1 prog)

@[expose] public def Atom2 : Type 2 := ULift.{2, 0} Unit

@[expose] public def elAtom2 (prog : CProgram) (_ : Atom2) : SemType.{2} :=
  SemType.space1 prog

public abbrev Space2Ty (prog : CProgram) : Type 3 :=
  NextSpaceTy prog (layer1 prog) Atom2 (elAtom2 prog)

@[expose] public def space2Setoid (prog : CProgram) : Setoid (Space2Ty prog) :=
  nextSpaceSetoid (layer1 prog) Atom2 (elAtom2 prog)

@[expose] public def SemType.space2 (prog : CProgram) : SemType.{3} :=
  SemType.nextSpace (layer1 prog) Atom2 (elAtom2 prog)

@[expose] public def layer2 (prog : CProgram) : SemLayer.{2} prog :=
  nextLayer (layer1 prog) Atom2 (elAtom2 prog)

/-! ### Unified `SemTy`, `SortedCode`, Packing, and Type Formers -/

/-- Valid sort tags for types inside `progSpaceBounded 2`. -/
public inductive TySort : Type 0 where
  | prop | s0 | s1 | s2
  deriving DecidableEq

@[expose] public def TySort.toNat : TySort → Nat
  | .prop => 0
  | .s0 => 0
  | .s1 => 1
  | .s2 => 2

@[expose] public def TySort.piSort : TySort → TySort → TySort
  | _, .prop => .prop
  | _, .s2 => .s2
  | .s2, _ => .s2
  | .prop, sB => sB
  | .s0, sB => sB
  | .s1, .s0 => .s1
  | .s1, .s1 => .s1

@[expose] public def TySort.sigmaSort : TySort → TySort → TySort
  | .s2, _ => .s2
  | _, .s2 => .s2
  | sA, .prop => sA
  | .prop, sB => sB
  | .s0, sB => sB
  | .s1, .s0 => .s1
  | .s1, .s1 => .s1

public abbrev Layer1Code (prog : CProgram) : Type 2 :=
  NextCodeTy prog (layer0 prog) Atom1 (elAtom1 prog)

public abbrev Layer2Code (prog : CProgram) : Type 3 :=
  NextCodeTy prog (layer1 prog) Atom2 (elAtom2 prog)

public inductive SortedCode (prog : CProgram) : TySort → Type 3 where
  | prop (p : SemProp) : SortedCode prog .prop
  | s0   (t : Space0Ty prog) : SortedCode prog .s0
  | s1   (t : Space1Ty prog) : SortedCode prog .s1
  | s2   (t : Space2Ty prog) : SortedCode prog .s2

@[expose] public def SortedCode.toLayer1 {prog : CProgram} :
    {s : TySort} → (t : SortedCode prog s) → (s ≠ .s2) → Layer1Code prog
  | .prop, .prop p, _ => ⟨_, NextCode.lower (Ty0OrP.prop p)⟩
  | .s0, .s0 t, _ => ⟨_, NextCode.lower (Ty0OrP.s0 t.1 t.2)⟩
  | .s1, .s1 t, _ => ⟨_, NextCode.up t.2⟩
  | .s2, _, h => False.elim (h rfl)

@[expose] public def SortedCode.toCode {prog : CProgram} :
    {s : TySort} → SortedCode prog s → Layer2Code prog
  | .prop, .prop p =>
    ⟨_, NextCode.lower (⟨_, NextCode.lower (Ty0OrP.prop p)⟩ : Layer1Code prog)⟩
  | .s0, .s0 t =>
    ⟨_, NextCode.lower (⟨_,
      NextCode.lower (Ty0OrP.s0 t.1 t.2)⟩ : Layer1Code prog)⟩
  | .s1, .s1 t =>
    ⟨_, NextCode.lower (⟨_, NextCode.up t.2⟩ : Layer1Code prog)⟩
  | .s2, .s2 t => ⟨_, NextCode.up t.2⟩

public inductive SemTy (prog : CProgram) : Type 3 where
  | code   (c : Layer2Code prog)
  | space2

@[expose] public def SemTy.ofSorted {prog : CProgram} {s : TySort}
    (t : SortedCode prog s) : SemTy prog :=
  .code t.toCode

@[expose] public def SemTy.toSemType {prog : CProgram} : SemTy prog →
    SemType.{3}
  | .code c => SemType.embed.{2, 3} c.1
  | .space2 => SemType.space2 prog

public abbrev SemVal {prog : CProgram} (T : SemTy prog) : Type 3 :=
  T.toSemType.Carrier

@[expose] public def SemTyEquiv {prog : CProgram} : SemTy prog → SemTy prog →
    Prop
  | .code c1, .code c2 => (layer2 prog).EqT c1 c2
  | .space2, .space2 => True
  | _, _ => False

@[expose] public def SemValEquiv {prog : CProgram} :
    (T1 T2 : SemTy prog) → SemVal T1 → SemVal T2 → Prop
  | .code c1, .code c2, x1, x2 => (layer2 prog).ValEq c1 c2 x1.down x2.down
  | .space2, .space2, q1, q2 => q1 = q2
  | _, _, _, _ => False

public theorem SemTyEquiv.refl {prog : CProgram} (T : SemTy prog) :
    SemTyEquiv T T := by
  cases T with
  | code c => exact (layer2 prog).refl c
  | space2 => trivial

public theorem SemTyEquiv.symm {prog : CProgram} {T1 T2 : SemTy prog}
    (h : SemTyEquiv T1 T2) : SemTyEquiv T2 T1 := by
  cases T1 <;> cases T2
  · exact (layer2 prog).symm _ _ h
  · exact False.elim h
  · exact False.elim h
  · trivial

public theorem SemTyEquiv.trans {prog : CProgram} {T1 T2 T3 : SemTy prog}
    (h1 : SemTyEquiv T1 T2) (h2 : SemTyEquiv T2 T3) : SemTyEquiv T1 T3 := by
  cases T1 <;> cases T2 <;> cases T3
  · exact (layer2 prog).trans _ _ _ h1 h2
  · exact False.elim h2
  · exact False.elim h1
  · exact False.elim h1
  · exact False.elim h1
  · exact False.elim h1
  · exact False.elim h2
  · trivial

public theorem SemTyEquiv.bij {prog : CProgram} {T1 T2 : SemTy prog}
    (h : SemTyEquiv T1 T2) :
    IsSemBij T1.toSemType T2.toSemType (SemValEquiv T1 T2) := by
  cases T1 <;> cases T2
  · exact IsSemBij.embedLeft (IsSemBij.embedRight ((layer2 prog).bij _ _ h))
  · exact False.elim h
  · exact False.elim h
  · exact IsSemBij.refl (SemType.space2 prog)

public theorem SemValEquiv.refl {prog : CProgram} (T : SemTy prog)
    (x : SemVal T) : SemValEquiv T T x x := by
  cases T with
  | code c => exact (layer2 prog).reflV c x.down
  | space2 => rfl

public theorem SemValEquiv.symm {prog : CProgram} {T1 T2 : SemTy prog}
    (h : SemTyEquiv T1 T2) {x1 : SemVal T1} {x2 : SemVal T2}
    (hV : SemValEquiv T1 T2 x1 x2) : SemValEquiv T2 T1 x2 x1 := by
  cases T1 <;> cases T2
  · exact ((layer2 prog).symmV _ _ h x1.down x2.down).mp hV
  · exact False.elim h
  · exact False.elim h
  · exact Eq.symm hV

public theorem SemValEquiv.trans {prog : CProgram} {T1 T2 T3 : SemTy prog}
    (h1 : SemTyEquiv T1 T2) (h2 : SemTyEquiv T2 T3)
    {x1 : SemVal T1} {x2 : SemVal T2} {x3 : SemVal T3}
    (hV1 : SemValEquiv T1 T2 x1 x2) (hV2 : SemValEquiv T2 T3 x2 x3) :
    SemValEquiv T1 T3 x1 x3 := by
  cases T1 <;> cases T2 <;> cases T3
  · exact (layer2 prog).transV _ _ _ h1 h2 x1.down x2.down x3.down hV1 hV2
  · exact False.elim h2
  · exact False.elim h1
  · exact False.elim h1
  · exact False.elim h1
  · exact False.elim h1
  · exact False.elim h2
  · exact Eq.trans hV1 hV2

public theorem SemValEquiv.tri {prog : CProgram} {T1 T2 T3 : SemTy prog}
    (h1 : SemTyEquiv T1 T2) (h2 : SemTyEquiv T2 T3)
    {x1 : SemVal T1} {x2 : SemVal T2} {x3 : SemVal T3}
    (hV1 : SemValEquiv T1 T2 x1 x2) (hV2 : SemValEquiv T1 T3 x1 x3) :
    SemValEquiv T2 T3 x2 x3 := by
  cases T1 <;> cases T2 <;> cases T3
  · exact (layer2 prog).triV _ _ _ h1 h2 x1.down x2.down x3.down hV1 hV2
  · exact False.elim h2
  · exact False.elim h1
  · exact False.elim h1
  · exact False.elim h1
  · exact False.elim h1
  · exact False.elim h2
  · exact Eq.trans (Eq.symm hV1) hV2

public theorem SemValEquiv.eq_of_same {prog : CProgram} {T : SemTy prog}
    {x1 x2 : SemVal T} (h : SemValEquiv T T x1 x2) : x1 = x2 :=
  (SemTyEquiv.refl T).bij.leftUnique x1 x2 x2 h (SemValEquiv.refl T x2)

public theorem SemValEquiv.valRelIff {prog : CProgram} {T1 T2 : SemTy prog}
    (h : SemTyEquiv T1 T2) {x1 : SemVal T1} {x2 : SemVal T2}
    (hV : SemValEquiv T1 T2 x1 x2) (c : CVal) :
    T1.toSemType.valRel c x1 ↔ T2.toSemType.valRel c x2 :=
  h.bij.valRelIff x1 x2 hV c

@[expose] public def SemTyEquiv.transport {prog : CProgram} {T1 T2 : SemTy prog}
    (h : SemTyEquiv T1 T2) (x1 : SemVal T1) : SemVal T2 :=
  Classical.choose (h.bij.total x1)

public theorem SemTyEquiv.transport_spec {prog : CProgram} {T1 T2 : SemTy prog}
    (h : SemTyEquiv T1 T2) (x1 : SemVal T1) :
    SemValEquiv T1 T2 x1 (h.transport x1) :=
  Classical.choose_spec (h.bij.total x1)

-- Base `SemTy` constructors and sort universes.
@[expose] public def SemTy.prop {prog : CProgram} (p : SemProp) : SemTy prog :=
  SemTy.ofSorted (.prop p)

@[expose] public def SemTy.int {prog : CProgram} (ty : IntType) :
    SemTy prog :=
  SemTy.ofSorted (.s0 ⟨SemType.int ty, .int ty⟩)

@[expose] public def SemTy.bool {prog : CProgram} : SemTy prog :=
  SemTy.ofSorted (.s0 ⟨SemType.bool, .bool⟩)

@[expose] public def SemTy.unit {prog : CProgram} : SemTy prog :=
  SemTy.ofSorted (.s0 ⟨SemType.unit, .unit⟩)

@[expose] public def SemTy.never {prog : CProgram} : SemTy prog :=
  SemTy.ofSorted (.s0 ⟨SemType.never, .never⟩)

@[expose] public def SemTy.propTy {prog : CProgram} : SemTy prog :=
  SemTy.ofSorted (.s1 ⟨SemType.prop, .atom (ULift.up false)⟩)

@[expose] public def SemTy.space0 {prog : CProgram} : SemTy prog :=
  SemTy.ofSorted (.s1 ⟨SemType.space0 prog, .atom (ULift.up true)⟩)

@[expose] public def SemTy.space1 {prog : CProgram} : SemTy prog :=
  SemTy.ofSorted (.s2 ⟨SemType.space1 prog, .atom (ULift.up ())⟩)

@[expose] public def SemTy.sortTy {prog : CProgram} : TySort → SemTy prog
  | .prop => SemTy.propTy
  | .s0 => SemTy.space0
  | .s1 => SemTy.space1
  | .s2 => SemTy.space2

@[expose] public def SortedCode.pack {prog : CProgram} :
    {s : TySort} → SortedCode prog s → SemVal (SemTy.sortTy (prog := prog) s)
  | .prop, .prop p => ULift.up (ULift.up (ULift.up p))
  | .s0, .s0 t => ULift.up (ULift.up (Quotient.mk (space0Setoid prog) t))
  | .s1, .s1 t => ULift.up (Quotient.mk (space1Setoid prog) t)
  | .s2, .s2 t => Quotient.mk (space2Setoid prog) t

@[expose] public def quotOut.{u} {α : Sort u} {s : Setoid α} (q : Quotient s) :
    α :=
  Classical.choose (Quot.exists_rep q)

public theorem quotOut_eq.{u} {α : Sort u} {s : Setoid α} (q : Quotient s) :
    Quotient.mk s (quotOut q) = q :=
  Classical.choose_spec (Quot.exists_rep q)

@[expose] public def SortedCode.unpack {prog : CProgram} :
    (s : TySort) → SemVal (SemTy.sortTy (prog := prog) s) → SortedCode prog s
  | .prop, q => .prop q.down.down.down
  | .s0, q => .s0 (quotOut q.down.down)
  | .s1, q => .s1 (quotOut q.down)
  | .s2, q => .s2 (quotOut q)

public theorem SortedCode.unpack_pack {prog : CProgram} {s : TySort}
    (t : SortedCode prog s) :
    SemTyEquiv (SemTy.ofSorted (SortedCode.unpack s t.pack)) (SemTy.ofSorted
      t) := by
  cases t with
  | prop p => exact SemTyEquiv.refl _
  | s0 t =>
    change Eq0P (.s0 (quotOut (Quotient.mk (space0Setoid prog) t)).1
      (quotOut (Quotient.mk (space0Setoid prog) t)).2) (.s0 t.1 t.2)
    exact Quotient.exact (quotOut_eq (Quotient.mk (space0Setoid prog) t))
  | s1 t =>
    change NextEq (.up (quotOut (Quotient.mk (space1Setoid prog) t)).2) (.up
      t.2)
    exact Quotient.exact (quotOut_eq (Quotient.mk (space1Setoid prog) t))
  | s2 t =>
    change NextEq (.up (quotOut (Quotient.mk (space2Setoid prog) t)).2) (.up
      t.2)
    exact Quotient.exact (quotOut_eq (Quotient.mk (space2Setoid prog) t))

public theorem SortedCode.pack_unpack {prog : CProgram} (s : TySort)
    (q : SemVal (SemTy.sortTy (prog := prog) s)) :
    (SortedCode.unpack s q).pack = q := by
  cases s with
  | prop => rfl
  | s0 =>
    rcases q with ⟨⟨q⟩⟩
    exact congrArg (fun x => ULift.up (ULift.up x)) (quotOut_eq q)
  | s1 =>
    rcases q with ⟨q⟩
    exact congrArg ULift.up (quotOut_eq q)
  | s2 => exact quotOut_eq q

public theorem SortedCode.pack_eq_of_equiv {prog : CProgram} {s : TySort}
    {t1 t2 : SortedCode prog s}
    (h : SemTyEquiv (SemTy.ofSorted t1) (SemTy.ofSorted t2)) :
    t1.pack = t2.pack := by
  cases t1 <;> cases t2
  · dsimp only [SemTyEquiv, SemTy.ofSorted, SortedCode.toCode, layer2, layer1,
      nextLayer, NextEq, NextEqLower, layer0, Eq0P, Eq0P_prop] at h
    exact congrArg (fun x =>
      ULift.up (ULift.up (ULift.up x))) (SemProp.ext h.1 h.2)
  · exact congrArg (fun x => ULift.up (ULift.up x)) (Quotient.sound h)
  · exact congrArg ULift.up (Quotient.sound h)
  · exact Quotient.sound h

public theorem SemTy.sortTy_valEq_iff {prog : CProgram} (s : TySort)
    (q1 q2 : SemVal (SemTy.sortTy (prog := prog) s)) :
    SemValEquiv (SemTy.sortTy s) (SemTy.sortTy s) q1 q2 ↔ q1 = q2 :=
  ⟨SemValEquiv.eq_of_same, fun h => h ▸ SemValEquiv.refl _ _⟩

@[expose] public def SortedCode.mkPi {prog : CProgram} {sA sB : TySort}
    (A : SortedCode prog sA)
    (B : SemVal (SemTy.ofSorted A) → SortedCode prog sB) :
    SortedCode prog (TySort.piSort sA sB) :=
  match sB, B with
  | .prop, B =>
    .prop (SemProp.pi prog (SemTy.ofSorted A).toSemType (fun a =>
      match B a with | .prop p => p))
  | .s0, B =>
    match sA, A, B with
    | .prop, .prop _, B =>
      .s0 ⟨_, .piP0 (fun a => (match B ⟨⟨⟨a⟩⟩⟩ with | .s0 t => t).2)⟩
    | .s0, .s0 tA, B =>
      .s0 ⟨_, .pi00 tA.2 (fun a => (match B ⟨⟨⟨a⟩⟩⟩ with | .s0 t => t).2)⟩
    | .s1, .s1 tA, B =>
      .s1 ⟨_, .pi (NextCode.up tA.2) (fun a =>
        NextCode.lower (Ty0OrP.s0 (match B ⟨⟨a⟩⟩ with | .s0 t => t).1
          (match B ⟨⟨a⟩⟩ with | .s0 t => t).2))⟩
    | .s2, .s2 tA, B =>
      .s2 ⟨_, .pi (NextCode.up tA.2) (fun a =>
        NextCode.lower (⟨_, NextCode.lower
          (Ty0OrP.s0 (match B ⟨a⟩ with | .s0 t => t).1
            (match B ⟨a⟩ with | .s0 t => t).2)⟩ : Layer1Code prog))⟩
  | .s1, B =>
    match sA, A, B with
    | .prop, .prop p, B =>
      .s1 ⟨_, .pi (NextCode.lower (Ty0OrP.prop p)) (fun a =>
        NextCode.up (match B ⟨⟨a⟩⟩ with | .s1 t => t).2)⟩
    | .s0, .s0 tA, B =>
      .s1 ⟨_, .pi (NextCode.lower (Ty0OrP.s0 tA.1 tA.2)) (fun a =>
        NextCode.up (match B ⟨⟨a⟩⟩ with | .s1 t => t).2)⟩
    | .s1, .s1 tA, B =>
      .s1 ⟨_, .pi (NextCode.up tA.2) (fun a =>
        NextCode.up (match B ⟨⟨a⟩⟩ with | .s1 t => t).2)⟩
    | .s2, .s2 tA, B =>
      .s2 ⟨_, .pi (NextCode.up tA.2) (fun a =>
        NextCode.lower (⟨_, NextCode.up
          (match B ⟨a⟩ with | .s1 t => t).2⟩ : Layer1Code prog))⟩
  | .s2, B =>
    .s2 ⟨_, .pi A.toCode.2 (fun a =>
      NextCode.up (match B ⟨a⟩ with | .s2 t => t).2)⟩

@[expose] public def SortedCode.mkSigma {prog : CProgram} (m1 m2 : Mult) {sA
    sB : TySort}
    (A : SortedCode prog sA) (hA : sA ≠ .prop)
    (B : SemVal (SemTy.ofSorted A) → SortedCode prog sB) :
    SortedCode prog (TySort.sigmaSort sA sB) :=
  match sA, A, hA, B with
  | .prop, _, hA, _ => False.elim (hA rfl)
  | .s0, .s0 tA, _, B =>
    match sB, B with
    | .prop, B =>
      .s0 ⟨_, .sigma0P m1 m2
        (fun a => match B ⟨⟨⟨a⟩⟩⟩ with | .prop p => p) tA.2⟩
    | .s0, B =>
      .s0 ⟨_, .sigma00 m1 m2 tA.2
        (fun a => (match B ⟨⟨⟨a⟩⟩⟩ with | .s0 t => t).2)⟩
    | .s1, B =>
      .s1 ⟨_, .sigma m1 m2 (NextCode.lower (Ty0OrP.s0 tA.1 tA.2)) (fun a =>
        NextCode.up (match B ⟨⟨a⟩⟩ with | .s1 t => t).2)⟩
    | .s2, B =>
      .s2 ⟨_, .sigma m1 m2
        (NextCode.lower (⟨_,
          NextCode.lower (Ty0OrP.s0 tA.1 tA.2)⟩ : Layer1Code prog))
        (fun a => NextCode.up (match B ⟨a⟩ with | .s2 t => t).2)⟩
  | .s1, .s1 tA, _, B =>
    match sB, B with
    | .prop, B =>
      .s1 ⟨_, .sigma m1 m2 (NextCode.up tA.2) (fun a =>
        NextCode.lower (Ty0OrP.prop (match B ⟨⟨a⟩⟩ with | .prop p => p)))⟩
    | .s0, B =>
      .s1 ⟨_, .sigma m1 m2 (NextCode.up tA.2) (fun a =>
        NextCode.lower (Ty0OrP.s0 (match B ⟨⟨a⟩⟩ with | .s0 t => t).1
          (match B ⟨⟨a⟩⟩ with | .s0 t => t).2))⟩
    | .s1, B =>
      .s1 ⟨_, .sigma m1 m2 (NextCode.up tA.2) (fun a =>
        NextCode.up (match B ⟨⟨a⟩⟩ with | .s1 t => t).2)⟩
    | .s2, B =>
      .s2 ⟨_, .sigma m1 m2
        (NextCode.lower (⟨_, NextCode.up tA.2⟩ : Layer1Code prog))
        (fun a => NextCode.up (match B ⟨a⟩ with | .s2 t => t).2)⟩
  | .s2, .s2 tA, _, B =>
    .s2 ⟨_, .sigma m1 m2 (NextCode.up tA.2) (fun a => (B ⟨a⟩).toCode.2)⟩

@[expose] public def TySort.liftSort (delta : Nat) : TySort → Option TySort
  | .prop => none
  | .s0 =>
    match delta with
    | 0 => some .s0
    | 1 => some .s1
    | 2 => some .s2
    | _ => none
  | .s1 =>
    match delta with
    | 0 => some .s1
    | 1 => some .s2
    | _ => none
  | .s2 =>
    match delta with
    | 0 => some .s2
    | _ => none

@[expose] public def SortedCode.mkLift {prog : CProgram} {sA sOut : TySort}
    (delta : Nat)
    (A : SortedCode prog sA) (h : TySort.liftSort delta sA = some sOut) :
    SortedCode prog sOut :=
  match sA, A, delta, h with
  | .prop, _, _, h => by cases h
  | .s0, .s0 tA, 0, h => by cases h; exact .s0 ⟨_, .lift00 tA.2⟩
  | .s0, .s0 tA, 1, h =>
      by cases h; exact .s1 ⟨_, .lift (NextCode.lower (Ty0OrP.s0 tA.1 tA.2))⟩
  | .s0, .s0 tA, 2, h => by
    cases h
    exact .s2 ⟨_, .lift (NextCode.lower (⟨_,
      NextCode.lower (Ty0OrP.s0 tA.1 tA.2)⟩ : Layer1Code prog))⟩
  | .s0, _, n + 3, h => by cases h
  | .s1, .s1 tA, 0, h => by cases h; exact .s1 ⟨_, .lift (NextCode.up tA.2)⟩
  | .s1, .s1 tA, 1, h => by
    cases h; exact .s2 ⟨_, .lift (NextCode.lower (⟨_,
      NextCode.up tA.2⟩ : Layer1Code prog))⟩
  | .s1, _, n + 2, h => by cases h
  | .s2, .s2 tA, 0, h => by cases h; exact .s2 ⟨_, .lift (NextCode.up tA.2)⟩
  | .s2, _, n + 1, h => by cases h

-- Base-type value constructors and destructors.
@[expose] public def SemVal.mkInt {prog : CProgram} {ty : IntType}
    (w : BitVec ty.width.bits) : SemVal (SemTy.int (prog := prog) ty) :=
  ULift.up (ULift.up (ULift.up w))

@[expose] public def SemVal.unInt {prog : CProgram} {ty : IntType}
    (x : SemVal (SemTy.int (prog := prog) ty)) : BitVec ty.width.bits :=
  x.down.down.down

@[expose] public def SemVal.mkBool {prog : CProgram} (b : Bool) : SemVal
    (SemTy.bool (prog := prog)) :=
  ULift.up (ULift.up (ULift.up b))

@[expose] public def SemVal.unBool {prog : CProgram} (x : SemVal (SemTy.bool
    (prog := prog))) : Bool :=
  x.down.down.down

@[expose] public def SemVal.mkUnit {prog : CProgram} : SemVal (SemTy.unit
    (prog := prog)) :=
  ULift.up (ULift.up (ULift.up ()))

@[expose] public def SemVal.elimNever.{u} {prog : CProgram} {α : Sort u}
    (x : SemVal (SemTy.never (prog := prog))) : α :=
  PEmpty.elim x.down.down.down

@[expose] public def SemVal.mkProp {prog : CProgram} {p : SemProp}
    (hH : p.holds) (hEx : ∃ c, p.valRel c) :
    SemVal (SemTy.ofSorted (prog := prog) (.prop p)) :=
  ULift.up (ULift.up (ULift.up (PLift.up ⟨hH, hEx⟩)))

@[expose] public def SemVal.mkIsTrue {prog : CProgram} {b : Bool} (h : b =
    true) :
    SemVal (SemTy.prop (prog := prog) (SemProp.isTrue b)) :=
  ULift.up (ULift.up (ULift.up (PLift.up ⟨h, .trueIntro, trivial⟩)))

-- Materialize `SemVal.mkIsTrue.congr_simp` here so downstream modules do not
-- regenerate it as a public declaration.
private theorem semVal_mkIsTrue_congr_probe {prog : CProgram} {b : Bool}
    (h : b = true) :
    @SemVal.mkIsTrue prog (id b) h = @SemVal.mkIsTrue prog b h := by
  simp only [id_eq]

public theorem SemVal.isTrue_holds {prog : CProgram} {b : Bool}
    (x : SemVal (SemTy.prop (prog := prog) (SemProp.isTrue b))) : b = true :=
  x.down.down.down.down.1

-- Uniform Pi / Sigma / Lift view lemmas on `SortedCode`.
@[expose] public def SortedCode.unProp {prog : CProgram} : SortedCode prog .prop
    → SemProp
  | .prop p => p

public theorem SortedCode.eq_prop {prog : CProgram} (b : SortedCode
    prog .prop) :
    b = .prop b.unProp := by
  cases b; rfl

public theorem SemProp.pi_congr.{u, v} {prog : CProgram}
    {A1 : SemType.{u}} {A2 : SemType.{v}} {R : A1.Carrier → A2.Carrier → Prop}
    {p1 : A1.Carrier → SemProp} {p2 : A2.Carrier → SemProp}
    (hA : IsSemBij A1 A2 R)
    (hB : ∀ a1 a2, R a1 a2 →
      ((p1 a1).holds ↔ (p2 a2).holds) ∧ ∀ c, (p1 a1).valRel c ↔
        (p2 a2).valRel c) :
    ((SemProp.pi prog A1 p1).holds ↔ (SemProp.pi prog A2 p2).holds) ∧
    ∀ c, (SemProp.pi prog A1 p1).valRel c ↔ (SemProp.pi prog A2 p2).valRel c :=
      by
  constructor
  · constructor
    · intro h1 a2
      obtain ⟨a1, hR⟩ := hA.surj a2
      exact (hB a1 a2 hR).1.mp (h1 a1)
    · intro h2 a1
      obtain ⟨a2, hR⟩ := hA.total a1
      exact (hB a1 a2 hR).1.mpr (h2 a2)
  · intro c
    constructor
    · rintro ⟨cl, rfl, hCl⟩
      refine ⟨cl, rfl, fun a2 cA hRel2 => ?_⟩
      obtain ⟨a1, hR⟩ := hA.surj a2
      obtain ⟨cRes, hEv, hRes1⟩ :=
        hCl a1 cA ((hA.valRelIff a1 a2 hR cA).mpr hRel2)
      exact ⟨cRes, hEv, (hB a1 a2 hR).2 cRes |>.mp hRes1⟩
    · rintro ⟨cl, rfl, hCl⟩
      refine ⟨cl, rfl, fun a1 cA hRel1 => ?_⟩
      obtain ⟨a2, hR⟩ := hA.total a1
      obtain ⟨cRes, hEv, hRes2⟩ :=
        hCl a2 cA ((hA.valRelIff a1 a2 hR cA).mp hRel1)
      exact ⟨cRes, hEv, (hB a1 a2 hR).2 cRes |>.mpr hRes2⟩

public theorem SortedCode.asProp_toCode_s0 {prog : CProgram} (t : Space0Ty
    prog) :
    ((layer2 prog).asProp (SortedCode.s0 t).toCode).map PropView.prop =
      t.2.propOf := by
  have h0 := layer0AsProp_map_prop (.s0 t.1 t.2)
  change (((layer0AsProp (.s0 t.1 t.2)).map _).map _).map PropView.prop =
    t.2.propOf
  revert h0
  generalize layer0AsProp (.s0 t.1 t.2) = o
  cases o <;> intro h0 <;> exact h0

public theorem SortedCode.asProp_toCode_s1 {prog : CProgram} (t : Space1Ty
    prog) :
    ((layer2 prog).asProp (SortedCode.s1 t).toCode).map PropView.prop =
      nextViewPropOf t.2 := by
  have h0 := nextAsProp_up_map_prop t.2
  change ((nextAsProp ⟨_, .up t.2⟩).map _).map PropView.prop = nextViewPropOf
    t.2
  revert h0
  generalize nextAsProp ⟨_, .up t.2⟩ = o
  cases o <;> intro h0 <;> exact h0

public theorem SortedCode.asProp_toCode_s2 {prog : CProgram} (t : Space2Ty
    prog) :
    ((layer2 prog).asProp (SortedCode.s2 t).toCode).map PropView.prop =
      nextViewPropOf t.2 :=
  nextAsProp_up_map_prop t.2

public theorem SortedCode.asProp_propOf_get {prog : CProgram} {s : TySort}
    (B : SortedCode prog s) {p : SemProp}
    (hMap : ((layer2 prog).asProp B.toCode).map PropView.prop = some p)
    (hSome : ((layer2 prog).asProp B.toCode).isSome) :
    (((layer2 prog).asProp B.toCode).get hSome).prop = p := by
  obtain ⟨pv, hA⟩ := Option.isSome_iff_exists.mp hSome
  simp only [hA, Option.map_some, Option.some.injEq, Option.get_some] at hMap ⊢
  exact hMap

public theorem SortedCode.asProp_isSome_s0 {prog : CProgram} (t : Space0Ty
    prog) :
    ((layer2 prog).asProp (SortedCode.s0 t).toCode).isSome =
      t.2.propOf.isSome := by
  have h := SortedCode.asProp_toCode_s0 t
  exact (Option.isSome_map (f :=
    PropView.prop)).symm.trans (congrArg Option.isSome h)

public theorem SortedCode.asProp_isSome_s1 {prog : CProgram} (t : Space1Ty
    prog) :
    ((layer2 prog).asProp (SortedCode.s1 t).toCode).isSome = (nextViewPropOf
      t.2).isSome := by
  have h := SortedCode.asProp_toCode_s1 t
  exact (Option.isSome_map (f :=
    PropView.prop)).symm.trans (congrArg Option.isSome h)

public theorem SortedCode.asProp_isSome_s2 {prog : CProgram} (t : Space2Ty
    prog) :
    ((layer2 prog).asProp (SortedCode.s2 t).toCode).isSome = (nextViewPropOf
      t.2).isSome := by
  have h := SortedCode.asProp_toCode_s2 t
  exact (Option.isSome_map (f :=
    PropView.prop)).symm.trans (congrArg Option.isSome h)

public theorem dite_pos'.{u} {p : Prop} {inst : Decidable p} {α : Sort u}
    {t : p → α} {e : ¬ p → α} (h : p) :
    @dite α p inst t e = t h := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hN => exact False.elim (hN h)

public theorem SortedCode.mkPi_asProp {prog : CProgram} {sA sB : TySort}
    (A : SortedCode prog sA)
    (B : SemVal (SemTy.ofSorted A) → SortedCode prog sB)
    (hAll : ∀ a, ((layer2 prog).asProp (B a).toCode).isSome) :
    ∃ (pv : PropView (layer2 prog).Code (layer2 prog).el (SortedCode.mkPi A
      B).toCode),
      (layer2 prog).asProp (SortedCode.mkPi A B).toCode = some pv ∧
      ((pv.prop.holds ↔
        (SemProp.pi prog (SemTy.ofSorted A).toSemType
          (fun a =>
            (((layer2 prog).asProp (B a).toCode).get (hAll a)).prop)).holds) ∧
      ∀ c, pv.prop.valRel c ↔
        (SemProp.pi prog (SemTy.ofSorted A).toSemType
          (fun a =>
            (((layer2 prog).asProp (B a).toCode).get (hAll a)).prop)).valRel
            c) := by
  have hMapProp : ∀ {s : TySort} (X : SortedCode prog s) (hX : ((layer2
    prog).asProp X.toCode).isSome),
      ∀ {p : SemProp},
        ((layer2 prog).asProp X.toCode).map PropView.prop = some p →
        p = (((layer2 prog).asProp X.toCode).get hX).prop := fun X hX p hM =>
    (SortedCode.asProp_propOf_get X hM hX).symm
  have hGetEq : ∀ {s : TySort} {o : Option SemProp} (ho : o.isSome)
      (X : SortedCode prog s) (hX : ((layer2 prog).asProp X.toCode).isSome),
      ((layer2 prog).asProp X.toCode).map PropView.prop = o →
      o.get ho = (((layer2 prog).asProp X.toCode).get hX).prop :=
        fun ho X hX hM =>
    hMapProp X hX (hM.trans (Option.some_get ho).symm)
  have hFromMap : ∀ {q : SemProp},
      ((layer2 prog).asProp (SortedCode.mkPi A B).toCode).map PropView.prop =
        some q →
      ((q.holds ↔
          (SemProp.pi prog (SemTy.ofSorted A).toSemType
            (fun a =>
              (((layer2 prog).asProp (B a).toCode).get (hAll a)).prop)).holds) ∧
        ∀ c, q.valRel c ↔
          (SemProp.pi prog (SemTy.ofSorted A).toSemType
            (fun a =>
              (((layer2 prog).asProp (B a).toCode).get (hAll a)).prop)).valRel
              c) →
      ∃ (pv : PropView (layer2 prog).Code (layer2 prog).el (SortedCode.mkPi A
        B).toCode),
        (layer2 prog).asProp (SortedCode.mkPi A B).toCode = some pv ∧
        ((pv.prop.holds ↔
          (SemProp.pi prog (SemTy.ofSorted A).toSemType
            (fun a =>
              (((layer2 prog).asProp (B a).toCode).get (hAll a)).prop)).holds) ∧
        ∀ c, pv.prop.valRel c ↔
          (SemProp.pi prog (SemTy.ofSorted A).toSemType
            (fun a =>
              (((layer2 prog).asProp (B a).toCode).get (hAll a)).prop)).valRel
              c) := by
    intro q hMap hEq
    obtain ⟨pv, hPv, hQ⟩ := Option.map_eq_some_iff.mp hMap
    subst hQ; exact ⟨pv, hPv, hEq⟩
  have hNC_s0_l1 : ∀ (t : Space0Ty prog),
      nextCodePropOf (L := layer0 prog) (Atom := Atom1) (elAtom := elAtom1 prog)
        (NextCode.lower (Ty0OrP.s0 t.1 t.2)) = t.2.propOf := fun t =>
    layer0AsProp_map_prop (.s0 t.1 t.2)
  have hNC_s0_l2 : ∀ (t : Space0Ty prog),
      nextCodePropOf (L := layer1 prog) (Atom := Atom2) (elAtom := elAtom2 prog)
        (NextCode.lower (⟨_,
          NextCode.lower (Ty0OrP.s0 t.1 t.2)⟩ : Layer1Code prog)) =
          t.2.propOf := fun t => by
    have h0 := layer0AsProp_map_prop (.s0 t.1 t.2)
    change ((layer0AsProp (.s0 t.1 t.2)).map _).map PropView.prop = t.2.propOf
    revert h0; generalize layer0AsProp (.s0 t.1 t.2) = o
    cases o <;> intro h0 <;> exact h0
  have hNC_s1_l2 : ∀ (t : Space1Ty prog),
      nextCodePropOf (L := layer1 prog) (Atom := Atom2) (elAtom := elAtom2 prog)
        (NextCode.lower (⟨_,
          NextCode.up t.2⟩ : Layer1Code prog)) = nextViewPropOf t.2 := fun t =>
    nextAsProp_up_map_prop t.2
  cases sB with
  | prop =>
    refine ⟨_, rfl, ?_⟩
    dsimp only
    have hEq : (fun a => match B a with | .prop p => p) =
        (fun a => (((layer2 prog).asProp (B a).toCode).get (hAll a)).prop) := by
      funext a
      exact hMapProp (B a) (hAll a) (by cases B a; rfl)
    rw [hEq]
    exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
  | s0 =>
    cases sA with
    | prop =>
      cases A with | prop pA =>
      have hAll0 : ∀ a : (SemType.ofProp pA).Carrier,
          (match B ⟨⟨⟨a⟩⟩⟩ with | .s0 t => t).2.propOf.isSome := fun a => by
        have h := hAll ⟨⟨⟨a⟩⟩⟩
        cases hB : B ⟨⟨⟨a⟩⟩⟩ with | s0 t =>
        rw [hB] at h; exact (SortedCode.asProp_isSome_s0 t).symm.trans h
      refine hFromMap ((SortedCode.asProp_toCode_s0 _).trans (by
        unfold TyView0.propOf; exact dite_pos' hAll0)) ?_
      refine SemProp.pi_congr
        (IsSemBij.embedRight (IsSemBij.embedRight (IsSemBij.embedRight
          (IsSemBij.refl _))))
        (fun a1 a2 hR => ?_)
      rcases a2 with ⟨⟨⟨a2⟩⟩⟩; dsimp only at hR; subst hR
      have hEq := hGetEq (hAll0 a1) (B ⟨⟨⟨a1⟩⟩⟩) (hAll ⟨⟨⟨a1⟩⟩⟩)
        (by cases B ⟨⟨⟨a1⟩⟩⟩ with | s0 t => exact SortedCode.asProp_toCode_s0 t)
      rw [hEq]; exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
    | s0 =>
      cases A with | s0 tA =>
      have hAll0 : ∀ a : tA.1.Carrier,
          (match B ⟨⟨⟨a⟩⟩⟩ with | .s0 t => t).2.propOf.isSome := fun a => by
        have h := hAll ⟨⟨⟨a⟩⟩⟩
        cases hB : B ⟨⟨⟨a⟩⟩⟩ with | s0 t =>
        rw [hB] at h; exact (SortedCode.asProp_isSome_s0 t).symm.trans h
      refine hFromMap ((SortedCode.asProp_toCode_s0 _).trans (by
        unfold TyView0.propOf; exact dite_pos' hAll0)) ?_
      refine SemProp.pi_congr
        (IsSemBij.embedRight (IsSemBij.embedRight (IsSemBij.embedRight
          (IsSemBij.refl _))))
        (fun a1 a2 hR => ?_)
      rcases a2 with ⟨⟨⟨a2⟩⟩⟩; dsimp only at hR; subst hR
      have hEq := hGetEq (hAll0 a1) (B ⟨⟨⟨a1⟩⟩⟩) (hAll ⟨⟨⟨a1⟩⟩⟩)
        (by cases B ⟨⟨⟨a1⟩⟩⟩ with | s0 t => exact SortedCode.asProp_toCode_s0 t)
      rw [hEq]; exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
    | s1 =>
      cases A with | s1 tA =>
      have hAll1 : ∀ a : tA.1.Carrier,
          (nextCodePropOf (L := layer0 prog) (Atom := Atom1) (elAtom :=
            elAtom1 prog)
            (NextCode.lower (Ty0OrP.s0 (match B ⟨⟨a⟩⟩ with | .s0 t => t).1
              (match B ⟨⟨a⟩⟩ with | .s0 t => t).2))).isSome := fun a => by
        have h := hAll ⟨⟨a⟩⟩
        cases hB : B ⟨⟨a⟩⟩ with | s0 t =>
        rw [hB] at h; exact (congrArg Option.isSome (hNC_s0_l1 t)).trans
          ((SortedCode.asProp_isSome_s0 t).symm.trans h)
      refine hFromMap ((SortedCode.asProp_toCode_s1 _).trans (by
        unfold nextViewPropOf; exact dite_pos' hAll1)) ?_
      refine SemProp.pi_congr
        (IsSemBij.embedRight (IsSemBij.embedRight (IsSemBij.refl _)))
        (fun a1 a2 hR => ?_)
      rcases a2 with ⟨⟨a2⟩⟩; dsimp only at hR; subst hR
      have hEq := hGetEq (hAll1 a1) (B ⟨⟨a1⟩⟩) (hAll ⟨⟨a1⟩⟩)
        (by cases B ⟨⟨a1⟩⟩ with | s0 t =>
          exact (SortedCode.asProp_toCode_s0 t).trans (hNC_s0_l1 t).symm)
      rw [hEq]; exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
    | s2 =>
      cases A with | s2 tA =>
      have hAll2 : ∀ a : tA.1.Carrier,
          (nextCodePropOf (L := layer1 prog) (Atom := Atom2) (elAtom :=
            elAtom2 prog)
            (NextCode.lower (⟨_, NextCode.lower
              (Ty0OrP.s0 (match B ⟨a⟩ with | .s0 t => t).1
                (match B ⟨a⟩ with | .s0 t => t).2)⟩
                : Layer1Code prog))).isSome := fun a => by
        have h := hAll ⟨a⟩
        cases hB : B ⟨a⟩ with | s0 t =>
        rw [hB] at h; exact (congrArg Option.isSome (hNC_s0_l2 t)).trans
          ((SortedCode.asProp_isSome_s0 t).symm.trans h)
      refine hFromMap ((SortedCode.asProp_toCode_s2 _).trans (by
        unfold nextViewPropOf; exact dite_pos' hAll2)) ?_
      refine SemProp.pi_congr
        (IsSemBij.embedRight (IsSemBij.refl _)) (fun a1 a2 hR => ?_)
      rcases a2 with ⟨a2⟩; dsimp only at hR; subst hR
      have hEq := hGetEq (hAll2 a1) (B ⟨a1⟩) (hAll ⟨a1⟩)
        (by cases B ⟨a1⟩ with | s0 t =>
          exact (SortedCode.asProp_toCode_s0 t).trans (hNC_s0_l2 t).symm)
      rw [hEq]; exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
  | s1 =>
    cases sA with
    | prop =>
      cases A with | prop pA =>
      have hAll1 : ∀ a : (SemType.embed.{0, 1} (SemType.ofProp pA)).Carrier,
          (nextCodePropOf (L := layer0 prog) (Atom := Atom1) (elAtom :=
            elAtom1 prog)
            (NextCode.up (match B ⟨⟨a⟩⟩ with | .s1 t => t).2)).isSome :=
              fun a => by
        have h := hAll ⟨⟨a⟩⟩
        cases hB : B ⟨⟨a⟩⟩ with | s1 t =>
        rw [hB] at h; exact (SortedCode.asProp_isSome_s1 t).symm.trans h
      refine hFromMap ((SortedCode.asProp_toCode_s1 _).trans (by
        unfold nextViewPropOf; exact dite_pos' hAll1)) ?_
      refine SemProp.pi_congr
        (IsSemBij.embedRight (IsSemBij.embedRight (IsSemBij.refl _)))
        (fun a1 a2 hR => ?_)
      rcases a2 with ⟨⟨a2⟩⟩; dsimp only at hR; subst hR
      have hEq := hGetEq (hAll1 a1) (B ⟨⟨a1⟩⟩) (hAll ⟨⟨a1⟩⟩)
        (by cases B ⟨⟨a1⟩⟩ with | s1 t => exact SortedCode.asProp_toCode_s1 t)
      rw [hEq]; exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
    | s0 =>
      cases A with | s0 tA =>
      have hAll1 : ∀ a : (SemType.embed.{0, 1} tA.1).Carrier,
          (nextCodePropOf (L := layer0 prog) (Atom := Atom1) (elAtom :=
            elAtom1 prog)
            (NextCode.up (match B ⟨⟨a⟩⟩ with | .s1 t => t).2)).isSome :=
              fun a => by
        have h := hAll ⟨⟨a⟩⟩
        cases hB : B ⟨⟨a⟩⟩ with | s1 t =>
        rw [hB] at h; exact (SortedCode.asProp_isSome_s1 t).symm.trans h
      refine hFromMap ((SortedCode.asProp_toCode_s1 _).trans (by
        unfold nextViewPropOf; exact dite_pos' hAll1)) ?_
      refine SemProp.pi_congr
        (IsSemBij.embedRight (IsSemBij.embedRight (IsSemBij.refl _)))
        (fun a1 a2 hR => ?_)
      rcases a2 with ⟨⟨a2⟩⟩; dsimp only at hR; subst hR
      have hEq := hGetEq (hAll1 a1) (B ⟨⟨a1⟩⟩) (hAll ⟨⟨a1⟩⟩)
        (by cases B ⟨⟨a1⟩⟩ with | s1 t => exact SortedCode.asProp_toCode_s1 t)
      rw [hEq]; exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
    | s1 =>
      cases A with | s1 tA =>
      have hAll1 : ∀ a : tA.1.Carrier,
          (nextCodePropOf (L := layer0 prog) (Atom := Atom1) (elAtom :=
            elAtom1 prog)
            (NextCode.up (match B ⟨⟨a⟩⟩ with | .s1 t => t).2)).isSome :=
              fun a => by
        have h := hAll ⟨⟨a⟩⟩
        cases hB : B ⟨⟨a⟩⟩ with | s1 t =>
        rw [hB] at h; exact (SortedCode.asProp_isSome_s1 t).symm.trans h
      refine hFromMap ((SortedCode.asProp_toCode_s1 _).trans (by
        unfold nextViewPropOf; exact dite_pos' hAll1)) ?_
      refine SemProp.pi_congr
        (IsSemBij.embedRight (IsSemBij.embedRight (IsSemBij.refl _)))
        (fun a1 a2 hR => ?_)
      rcases a2 with ⟨⟨a2⟩⟩; dsimp only at hR; subst hR
      have hEq := hGetEq (hAll1 a1) (B ⟨⟨a1⟩⟩) (hAll ⟨⟨a1⟩⟩)
        (by cases B ⟨⟨a1⟩⟩ with | s1 t => exact SortedCode.asProp_toCode_s1 t)
      rw [hEq]; exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
    | s2 =>
      cases A with | s2 tA =>
      have hAll2 : ∀ a : tA.1.Carrier,
          (nextCodePropOf (L := layer1 prog) (Atom := Atom2) (elAtom :=
            elAtom2 prog)
            (NextCode.lower (⟨_, NextCode.up
              (match B ⟨a⟩ with | .s1 t => t).2⟩ : Layer1Code prog))).isSome :=
                fun a => by
        have h := hAll ⟨a⟩
        cases hB : B ⟨a⟩ with | s1 t =>
        rw [hB] at h; exact (congrArg Option.isSome (hNC_s1_l2 t)).trans
          ((SortedCode.asProp_isSome_s1 t).symm.trans h)
      refine hFromMap ((SortedCode.asProp_toCode_s2 _).trans (by
        unfold nextViewPropOf; exact dite_pos' hAll2)) ?_
      refine SemProp.pi_congr
        (IsSemBij.embedRight (IsSemBij.refl _)) (fun a1 a2 hR => ?_)
      rcases a2 with ⟨a2⟩; dsimp only at hR; subst hR
      have hEq := hGetEq (hAll2 a1) (B ⟨a1⟩) (hAll ⟨a1⟩)
        (by cases B ⟨a1⟩ with | s1 t =>
          exact (SortedCode.asProp_toCode_s1 t).trans (hNC_s1_l2 t).symm)
      rw [hEq]; exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
  | s2 =>
    have hAll2 : ∀ a : A.toCode.1.Carrier,
        (nextCodePropOf (L := layer1 prog) (Atom := Atom2) (elAtom :=
          elAtom2 prog)
          (NextCode.up (match B ⟨a⟩ with | .s2 t => t).2)).isSome := fun a => by
      have h := hAll ⟨a⟩
      cases hB : B ⟨a⟩ with | s2 t =>
      rw [hB] at h; exact (SortedCode.asProp_isSome_s2 t).symm.trans h
    refine hFromMap ((SortedCode.asProp_toCode_s2 _).trans (by
      unfold nextViewPropOf; exact dite_pos' hAll2)) ?_
    refine SemProp.pi_congr
      (IsSemBij.embedRight (IsSemBij.refl _)) (fun a1 a2 hR => ?_)
    rcases a2 with ⟨a2⟩; dsimp only at hR; subst hR
    have hEq := hGetEq (hAll2 a1) (B ⟨a1⟩) (hAll ⟨a1⟩)
      (by cases B ⟨a1⟩ with | s2 t => exact SortedCode.asProp_toCode_s2 t)
    rw [hEq]; exact ⟨Iff.rfl, fun _ => Iff.rfl⟩

public theorem SortedCode.mkPi_asPi {prog : CProgram} {sA sB : TySort}
    (A : SortedCode prog sA)
    (B : SemVal (SemTy.ofSorted A) → SortedCode prog sB)
    (hNot : ¬ ∀ a, ((layer2 prog).asProp (B a).toCode).isSome) :
    ∃ (pv : PiView prog (layer2 prog).Code (layer2 prog).el (SortedCode.mkPi A
      B).toCode),
      (layer2 prog).asPi (SortedCode.mkPi A B).toCode = some pv ∧
      ∃ (hDom : pv.dom = A.toCode),
        ∀ a, pv.cod a = (B (ULift.up (hDom ▸ a))).toCode := by
  have hNC_s0_l1 : ∀ (t : Space0Ty prog),
      nextCodePropOf (L := layer0 prog) (Atom := Atom1) (elAtom := elAtom1 prog)
        (NextCode.lower (Ty0OrP.s0 t.1 t.2)) = t.2.propOf := fun t =>
    layer0AsProp_map_prop (.s0 t.1 t.2)
  have hNC_s0_l2 : ∀ (t : Space0Ty prog),
      nextCodePropOf (L := layer1 prog) (Atom := Atom2) (elAtom := elAtom2 prog)
        (NextCode.lower (⟨_,
          NextCode.lower (Ty0OrP.s0 t.1 t.2)⟩ : Layer1Code prog)) =
          t.2.propOf := fun t => by
    have h0 := layer0AsProp_map_prop (.s0 t.1 t.2)
    change ((layer0AsProp (.s0 t.1 t.2)).map _).map PropView.prop = t.2.propOf
    revert h0; generalize layer0AsProp (.s0 t.1 t.2) = o
    cases o <;> intro h0 <;> exact h0
  have hNC_s1_l2 : ∀ (t : Space1Ty prog),
      nextCodePropOf (L := layer1 prog) (Atom := Atom2) (elAtom := elAtom2 prog)
        (NextCode.lower (⟨_,
          NextCode.up t.2⟩ : Layer1Code prog)) = nextViewPropOf t.2 := fun t =>
    nextAsProp_up_map_prop t.2
  cases sB with
  | prop =>
    exact False.elim (hNot fun a => by cases B a; rfl)
  | s0 =>
    cases sA with
    | prop =>
      cases A with | prop pA =>
      have hNot0 : ¬ ∀ a : (SemType.ofProp pA).Carrier,
          (match B ⟨⟨⟨a⟩⟩⟩ with | .s0 t => t).2.propOf.isSome := fun h0 =>
        hNot fun ⟨⟨⟨a⟩⟩⟩ => by
          have ha := h0 a; cases hB : B ⟨⟨⟨a⟩⟩⟩ with | s0 t =>
          rw [hB] at ha; exact (SortedCode.asProp_isSome_s0 t).trans ha
      have hPi0 : (Ty0OrP.s0 _ (.piP0 (p := pA)
          (fun a => (match B ⟨⟨⟨a⟩⟩⟩ with | .s0 t => t).2))).asPi =
          some ⟨.prop pA, fun a =>
            ⟨_, (match B ⟨⟨⟨a⟩⟩⟩ with | .s0 t => t).2⟩⟩ := by
        dsimp only [Ty0OrP.asPi]
        split
        · exact False.elim (hNot0 ‹_›)
        · rfl
      have hPi : (layer2 prog).asPi (SortedCode.mkPi (.prop pA) B).toCode =
          ((layer0AsPi (.s0 _ (.piP0 (p := pA) _))).map _).map _ := rfl
      dsimp only [layer0AsPi] at hPi
      split at hPi
      · rename_i hN; rw [hPi0] at hN; cases hN
      · rename_i p0 hS
        have hInj := Option.some.inj (hS.symm.trans hPi0); cases hInj
        refine ⟨_, hPi, rfl, fun a =>
          by rcases a with ⟨⟨a⟩⟩; dsimp only; cases B ⟨⟨⟨a⟩⟩⟩; rfl⟩
    | s0 =>
      cases A with | s0 tA =>
      have hNot0 : ¬ ∀ a : tA.1.Carrier,
          (match B ⟨⟨⟨a⟩⟩⟩ with | .s0 t => t).2.propOf.isSome := fun h0 =>
        hNot fun ⟨⟨⟨a⟩⟩⟩ => by
          have ha := h0 a; cases hB : B ⟨⟨⟨a⟩⟩⟩ with | s0 t =>
          rw [hB] at ha; exact (SortedCode.asProp_isSome_s0 t).trans ha
      have hPi0 : (Ty0OrP.s0 _ (.pi00 tA.2
          (fun a => (match B ⟨⟨⟨a⟩⟩⟩ with | .s0 t => t).2))).asPi =
          some ⟨.s0 tA.1 tA.2, fun a =>
            ⟨_, (match B ⟨⟨⟨a⟩⟩⟩ with | .s0 t => t).2⟩⟩ := by
        dsimp only [Ty0OrP.asPi]
        split
        · exact False.elim (hNot0 ‹_›)
        · rfl
      have hPi : (layer2 prog).asPi (SortedCode.mkPi (.s0 tA) B).toCode =
          ((layer0AsPi (.s0 _ (.pi00 tA.2 _))).map _).map _ := rfl
      dsimp only [layer0AsPi] at hPi
      split at hPi
      · rename_i hN; rw [hPi0] at hN; cases hN
      · rename_i p0 hS
        have hInj := Option.some.inj (hS.symm.trans hPi0); cases hInj
        refine ⟨_, hPi, rfl, fun a =>
          by rcases a with ⟨⟨a⟩⟩; dsimp only; cases B ⟨⟨⟨a⟩⟩⟩; rfl⟩
    | s1 =>
      cases A with | s1 tA =>
      have hNot1 : ¬ ∀ a : tA.1.Carrier,
          (nextCodePropOf (L := layer0 prog) (Atom := Atom1) (elAtom :=
            elAtom1 prog)
            (NextCode.lower (Ty0OrP.s0 (match B ⟨⟨a⟩⟩ with | .s0 t => t).1
              (match B ⟨⟨a⟩⟩ with | .s0 t => t).2))).isSome := fun h1 =>
        hNot fun ⟨⟨a⟩⟩ => by
          have ha := h1 a
          simp only [hNC_s0_l1] at ha
          revert ha; cases B ⟨⟨a⟩⟩ with | s0 t =>
          intro ha; exact (SortedCode.asProp_isSome_s0 t).trans ha
      have hPi : (layer2 prog).asPi (SortedCode.mkPi (.s1 tA) B).toCode =
          (nextAsPi ⟨_, .up (.pi (NextCode.up tA.2) _)⟩).map _ := rfl
      dsimp only [nextAsPi] at hPi
      split at hPi
      · exact False.elim (hNot1 ‹_›)
      · refine ⟨_, hPi, rfl, fun a =>
          by rcases a with ⟨a⟩; dsimp only; cases B ⟨⟨a⟩⟩; rfl⟩
    | s2 =>
      cases A with | s2 tA =>
      have hNot2 : ¬ ∀ a : tA.1.Carrier,
          (nextCodePropOf (L := layer1 prog) (Atom := Atom2) (elAtom :=
            elAtom2 prog)
            (NextCode.lower (⟨_, NextCode.lower
              (Ty0OrP.s0 (match B ⟨a⟩ with | .s0 t => t).1
                (match B ⟨a⟩ with | .s0 t => t).2)⟩
                : Layer1Code prog))).isSome := fun h2 =>
        hNot fun ⟨a⟩ => by
          have ha := h2 a
          simp only [hNC_s0_l2] at ha
          revert ha; cases B ⟨a⟩ with | s0 t =>
          intro ha; exact (SortedCode.asProp_isSome_s0 t).trans ha
      have hPi : (layer2 prog).asPi (SortedCode.mkPi (.s2 tA) B).toCode =
          nextAsPi ⟨_, .up (.pi (NextCode.up tA.2) _)⟩ := rfl
      dsimp only [nextAsPi] at hPi
      split at hPi
      · exact False.elim (hNot2 ‹_›)
      · refine ⟨_, hPi, rfl, fun a => by dsimp only; cases B ⟨a⟩; rfl⟩
  | s1 =>
    cases sA with
    | prop =>
      cases A with | prop pA =>
      have hNot1 : ¬ ∀ a : (SemType.embed.{0, 1} (SemType.ofProp pA)).Carrier,
          (nextCodePropOf (L := layer0 prog) (Atom := Atom1) (elAtom :=
            elAtom1 prog)
            (NextCode.up (match B ⟨⟨a⟩⟩ with | .s1 t => t).2)).isSome :=
              fun h1 =>
        hNot fun ⟨⟨a⟩⟩ => by
          have ha := h1 a
          simp only [nextCodePropOf] at ha
          revert ha; cases B ⟨⟨a⟩⟩ with | s1 t =>
          intro ha; exact (SortedCode.asProp_isSome_s1 t).trans ha
      have hPi : (layer2 prog).asPi (SortedCode.mkPi (.prop pA) B).toCode =
          (nextAsPi (L := layer0 prog) (Atom := Atom1) (elAtom := elAtom1 prog)
            ⟨_, .up (.pi (NextCode.lower (Ty0OrP.prop pA))
              (fun a =>
                NextCode.up (match B ⟨⟨a⟩⟩ with | .s1 t => t).2))⟩).map _ := rfl
      dsimp only [nextAsPi] at hPi
      split at hPi
      · exact False.elim (hNot1 ‹_›)
      · refine ⟨_, hPi, rfl, fun a =>
          by rcases a with ⟨a⟩; dsimp only; cases B ⟨⟨a⟩⟩; rfl⟩
    | s0 =>
      cases A with | s0 tA =>
      have hNot1 : ¬ ∀ a : (SemType.embed.{0, 1} tA.1).Carrier,
          (nextCodePropOf (L := layer0 prog) (Atom := Atom1) (elAtom :=
            elAtom1 prog)
            (NextCode.up (match B ⟨⟨a⟩⟩ with | .s1 t => t).2)).isSome :=
              fun h1 =>
        hNot fun ⟨⟨a⟩⟩ => by
          have ha := h1 a
          simp only [nextCodePropOf] at ha
          revert ha; cases B ⟨⟨a⟩⟩ with | s1 t =>
          intro ha; exact (SortedCode.asProp_isSome_s1 t).trans ha
      have hPi : (layer2 prog).asPi (SortedCode.mkPi (.s0 tA) B).toCode =
          (nextAsPi (L := layer0 prog) (Atom := Atom1) (elAtom := elAtom1 prog)
            ⟨_, .up (.pi (NextCode.lower (Ty0OrP.s0 tA.1 tA.2))
              (fun a =>
                NextCode.up (match B ⟨⟨a⟩⟩ with | .s1 t => t).2))⟩).map _ := rfl
      dsimp only [nextAsPi] at hPi
      split at hPi
      · exact False.elim (hNot1 ‹_›)
      · refine ⟨_, hPi, rfl, fun a =>
          by rcases a with ⟨a⟩; dsimp only; cases B ⟨⟨a⟩⟩; rfl⟩
    | s1 =>
      cases A with | s1 tA =>
      have hNot1 : ¬ ∀ a : tA.1.Carrier,
          (nextCodePropOf (L := layer0 prog) (Atom := Atom1) (elAtom :=
            elAtom1 prog)
            (NextCode.up (match B ⟨⟨a⟩⟩ with | .s1 t => t).2)).isSome :=
              fun h1 =>
        hNot fun ⟨⟨a⟩⟩ => by
          have ha := h1 a
          simp only [nextCodePropOf] at ha
          revert ha; cases B ⟨⟨a⟩⟩ with | s1 t =>
          intro ha; exact (SortedCode.asProp_isSome_s1 t).trans ha
      have hPi : (layer2 prog).asPi (SortedCode.mkPi (.s1 tA) B).toCode =
          (nextAsPi ⟨_, .up (.pi (NextCode.up tA.2) _)⟩).map _ := rfl
      dsimp only [nextAsPi] at hPi
      split at hPi
      · exact False.elim (hNot1 ‹_›)
      · refine ⟨_, hPi, rfl, fun a =>
          by rcases a with ⟨a⟩; dsimp only; cases B ⟨⟨a⟩⟩; rfl⟩
    | s2 =>
      cases A with | s2 tA =>
      have hNot2 : ¬ ∀ a : tA.1.Carrier,
          (nextCodePropOf (L := layer1 prog) (Atom := Atom2) (elAtom :=
            elAtom2 prog)
            (NextCode.lower (⟨_, NextCode.up
              (match B ⟨a⟩ with | .s1 t => t).2⟩ : Layer1Code prog))).isSome :=
                fun h2 =>
        hNot fun ⟨a⟩ => by
          have ha := h2 a
          simp only [hNC_s1_l2] at ha
          revert ha; cases B ⟨a⟩ with | s1 t =>
          intro ha; exact (SortedCode.asProp_isSome_s1 t).trans ha
      have hPi : (layer2 prog).asPi (SortedCode.mkPi (.s2 tA) B).toCode =
          nextAsPi ⟨_, .up (.pi (NextCode.up tA.2) _)⟩ := rfl
      dsimp only [nextAsPi] at hPi
      split at hPi
      · exact False.elim (hNot2 ‹_›)
      · refine ⟨_, hPi, rfl, fun a => by dsimp only; cases B ⟨a⟩; rfl⟩
  | s2 =>
    have hNot2 : ¬ ∀ a : A.toCode.1.Carrier,
        (nextCodePropOf (L := layer1 prog) (Atom := Atom2) (elAtom :=
          elAtom2 prog)
          (NextCode.up (match B ⟨a⟩ with | .s2 t => t).2)).isSome := fun h2 =>
      hNot fun ⟨a⟩ => by
        have ha := h2 a
        simp only [nextCodePropOf] at ha
        revert ha; cases B ⟨a⟩ with | s2 t =>
        intro ha; exact (SortedCode.asProp_isSome_s2 t).trans ha
    have hPi : (layer2 prog).asPi (SortedCode.mkPi A B).toCode =
        nextAsPi ⟨_, .up (.pi A.toCode.2 _)⟩ := rfl
    dsimp only [nextAsPi] at hPi
    split at hPi
    · exact False.elim (hNot2 ‹_›)
    · refine ⟨_, hPi, rfl, fun a => by dsimp only; cases B ⟨a⟩; rfl⟩

public theorem SortedCode.mkPi_bij {prog : CProgram} {sA sB : TySort}
    (A : SortedCode prog sA)
    (B : SemVal (SemTy.ofSorted A) → SortedCode prog sB) :
    ∃ (app : SemVal (SemTy.ofSorted (SortedCode.mkPi A B)) →
        (a : SemVal (SemTy.ofSorted A)) → SemVal (SemTy.ofSorted (B a))),
      IsSemBij (SemTy.ofSorted (SortedCode.mkPi A B)).toSemType
        (SemType.pi prog (SemTy.ofSorted A).toSemType
          (fun a => (SemTy.ofSorted (B a)).toSemType))
        (fun f g => ∀ a, app f a = g.val a) ∧
      (∀ pv, (layer2 prog).asPi (SortedCode.mkPi A B).toCode = some pv →
        ∀ (hD : pv.dom = A.toCode) (_hC : ∀ a,
          pv.cod a = (B ⟨hD ▸ a⟩).toCode) f a,
          (layer2 prog).ValEq (B a).toCode (pv.cod (hD.symm ▸ a.down))
            (app f a).down (pv.apply f.down (hD.symm ▸ a.down))) := by
  by_cases hAll : ∀ a, ((layer2 prog).asProp (B a).toCode).isSome
  · obtain ⟨pvProp, hAsProp, hH, hR⟩ := SortedCode.mkPi_asProp A B hAll
    have hB1 : IsSemBij (SemTy.ofSorted (SortedCode.mkPi A B)).toSemType
        (SemType.ofProp pvProp.prop) (fun _ _ => True) :=
      IsSemBij.embedLeft pvProp.bijProp
    have hB2 : IsSemBij
        (SemType.pi prog (SemTy.ofSorted A).toSemType
          (fun a => (SemTy.ofSorted (B a)).toSemType))
        (SemType.ofProp (SemProp.pi prog (SemTy.ofSorted A).toSemType
          (fun a => (((layer2 prog).asProp (B a).toCode).get (hAll a)).prop)))
        (fun _ _ => True) :=
      IsSemBij.pi_ofProp (fun a => IsSemBij.embedLeft
        (((layer2 prog).asProp (B a).toCode).get (hAll a)).bijProp)
    have hBij : IsSemBij (SemTy.ofSorted (SortedCode.mkPi A B)).toSemType
        (SemType.pi prog (SemTy.ofSorted A).toSemType
          (fun a => (SemTy.ofSorted (B a)).toSemType)) (fun _ _ => True) :=
      IsSemBij.ofPropBij hB1 hB2 hH hR
    let app : SemVal (SemTy.ofSorted (SortedCode.mkPi A B)) →
        (a : SemVal (SemTy.ofSorted A)) → SemVal (SemTy.ofSorted (B a)) :=
      fun f a => (Classical.choose (hBij.total f)).val a
    refine ⟨app, hBij.congr (fun f g => ?_), fun pv hPi => ?_⟩
    · constructor
      · intro _ a
        have hEq :=
          hBij.rightUnique f (Classical.choose (hBij.total f)) g trivial trivial
        exact congrFun (congrArg Subtype.val hEq) a
      · intro _; trivial
    · have h1 := (layer2 prog).tag_prop pvProp hAsProp
      have h2 := (layer2 prog).tag_pi pv hPi
      rw [h1] at h2; cases h2
  · obtain ⟨pv0, hPi0, hDom0, hCod0⟩ := SortedCode.mkPi_asPi A B hAll
    suffices ∀ (pv : PiView prog (layer2 prog).Code (layer2 prog).el
      (SortedCode.mkPi A B).toCode)
        (hPi : (layer2 prog).asPi (SortedCode.mkPi A B).toCode = some pv)
        (D : Layer2Code prog) (C : D.1.Carrier → Layer2Code prog)
        (app : (SortedCode.mkPi A B).toCode.1.Carrier → (a : D.1.Carrier) →
          (C a).1.Carrier)
        (_hBij : IsSemBij (SortedCode.mkPi A B).toCode.1
          (SemType.pi prog D.1 (fun a => (C a).1)) (fun f g => ∀ a,
            app f a = g.val a))
        (hD : D = A.toCode) (hC : ∀ a, C a = (B (ULift.up (hD ▸ a))).toCode)
        (hAppEq : ∀ (hD' : pv.dom = D) (hC' : ∀ a, pv.cod a = C (hD' ▸ a)) f a,
          (layer2 prog).ValEq (C (hD' ▸ a)) (pv.cod a) (app f (hD' ▸ a))
            (pv.apply f a)),
        ∃ (app' : SemVal (SemTy.ofSorted (SortedCode.mkPi A B)) →
            (a : SemVal (SemTy.ofSorted A)) → SemVal (SemTy.ofSorted (B a))),
          IsSemBij (SemTy.ofSorted (SortedCode.mkPi A B)).toSemType
            (SemType.pi prog (SemTy.ofSorted A).toSemType
              (fun a => (SemTy.ofSorted (B a)).toSemType))
            (fun f g => ∀ a, app' f a = g.val a) ∧
          (∀ pv', (layer2 prog).asPi (SortedCode.mkPi A B).toCode = some pv' →
            ∀ (hD1 : pv'.dom = A.toCode) (hC1 : ∀ a,
              pv'.cod a = (B ⟨hD1 ▸ a⟩).toCode) f a,
              (layer2 prog).ValEq (B a).toCode (pv'.cod (hD1.symm ▸ a.down))
                (app' f a).down (pv'.apply f.down (hD1.symm ▸ a.down))) from
      this pv0 hPi0 pv0.dom pv0.cod pv0.apply pv0.bijPi hDom0 hCod0
        (fun hD' _ f a => by cases hD'; exact (layer2 prog).reflV _ _)
    intro pv hPi D C app hBij hD hC hAppEq
    subst hD
    have hCFn : C = fun a => (B (ULift.up a)).toCode := funext hC
    subst hCFn
    have hBij1 := IsSemBij.embedLeft hBij
    have hBij2 : IsSemBij
        (SemType.pi prog A.toCode.1 (fun a => (B (ULift.up a)).toCode.1))
        (SemType.pi prog (SemTy.ofSorted A).toSemType
          (fun a => (SemTy.ofSorted (B a)).toSemType))
        (fun g1 g2 => ∀ a, ULift.up (g1.val a.down) = g2.val a) := by
      have hRaw := IsSemBij.pi (prog := prog)
        (A1 := A.toCode.1) (B1 := fun a => (B (ULift.up a)).toCode.1)
        (A2 := (SemTy.ofSorted A).toSemType)
        (B2 := fun a => (SemTy.ofSorted (B a)).toSemType)
        (RA := fun a1 a2 => ULift.up a1 = a2)
        (RB := fun a1 a2 x1 x2 => ∃ h : ULift.up a1 = a2, (h ▸ x1) = x2.down)
        ((IsSemBij.embedRight (IsSemBij.refl A.toCode.1)).congr (fun a1 a2 => by
          rcases a2 with ⟨a2⟩
          exact ⟨fun h => congrArg ULift.up h, fun h => congrArg ULift.down h⟩))
        (fun a1 a2 (h : ULift.up a1 = a2) => by
          subst h
          exact (IsSemBij.embedRight (IsSemBij.refl (B ⟨a1⟩).toCode.1)).congr
            (fun _ _ => ⟨fun hx => ⟨rfl, hx⟩, fun ⟨_, hx⟩ => hx⟩))
      refine hRaw.congr (fun g1 g2 => ?_)
      constructor
      · intro h a
        obtain ⟨_, hx⟩ := h a.down a rfl
        exact ULift.ext hx
      · intro h a1 a2 ha
        subst ha
        exact ⟨rfl, congrArg ULift.down (h ⟨a1⟩)⟩
    refine ⟨fun f a => ULift.up (app f.down a.down),
      (hBij1.trans hBij2).congr (fun f g2 => ?_),
      fun pv' hPi' hD1 hC1 f a => ?_⟩
    · constructor
      · rintro ⟨g1, hfg, hgg⟩ a
        exact (congrArg ULift.up (hfg a.down)).trans (hgg a)
      · intro h
        obtain ⟨g1, hg1⟩ := hBij.total f.down
        refine ⟨g1, hg1, fun a => ?_⟩
        exact (congrArg ULift.up (hg1 a.down)).symm.trans (h a)
    · have hPvEq : pv' = pv := Option.some.inj (hPi'.symm.trans hPi)
      subst hPvEq
      have hRes := hAppEq hD1 hC1 f.down (hD1.symm ▸ a.down)
      suffices ∀ (D0 : Layer2Code prog) (hD0 : D0 = A.toCode)
          (C0 : D0.1.Carrier → Layer2Code prog)
          (app0 : (SortedCode.mkPi A B).toCode.1.Carrier → (x : D0.1.Carrier) →
            (C0 x).1.Carrier)
          (x : A.toCode.1.Carrier),
          (layer2 prog).ValEq (B ⟨hD0 ▸ (hD0.symm ▸ x)⟩).toCode (C0 (hD0.symm ▸
            x))
            (app f.down (hD0 ▸ (hD0.symm ▸ x))) (app0 f.down (hD0.symm ▸ x)) →
          (layer2 prog).ValEq (B ⟨x⟩).toCode (C0 (hD0.symm ▸ x))
            (app f.down x) (app0 f.down (hD0.symm ▸ x)) from
        this pv'.dom hD1 pv'.cod pv'.apply a.down hRes
      intro D0 hD0 C0 app0 x hR; subst hD0; exact hR

@[expose] public def SortedCode.mkPi_app {prog : CProgram} {sA sB : TySort}
    {A : SortedCode prog sA}
    {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
    (f : SemVal (SemTy.ofSorted (SortedCode.mkPi A B)))
    (a : SemVal (SemTy.ofSorted A)) : SemVal (SemTy.ofSorted (B a)) :=
  Classical.choose (SortedCode.mkPi_bij A B) f a

public theorem SortedCode.mkPi_app_bij {prog : CProgram} {sA sB : TySort}
    (A : SortedCode prog sA)
    (B : SemVal (SemTy.ofSorted A) → SortedCode prog sB) :
    IsSemBij (SemTy.ofSorted (SortedCode.mkPi A B)).toSemType
      (SemType.pi prog (SemTy.ofSorted A).toSemType
        (fun a => (SemTy.ofSorted (B a)).toSemType))
      (fun f g => ∀ a, SortedCode.mkPi_app f a = g.val a) :=
  (Classical.choose_spec (SortedCode.mkPi_bij A B)).1

public theorem SortedCode.mkPi_app_view {prog : CProgram} {sA sB : TySort}
    (A : SortedCode prog sA)
    (B : SemVal (SemTy.ofSorted A) → SortedCode prog sB)
    (pv : PiView prog (layer2 prog).Code (layer2 prog).el (SortedCode.mkPi A
      B).toCode)
    (hPi : (layer2 prog).asPi (SortedCode.mkPi A B).toCode = some pv)
    (hD : pv.dom = A.toCode) (hC : ∀ a, pv.cod a = (B ⟨hD ▸ a⟩).toCode)
    (f : SemVal (SemTy.ofSorted (SortedCode.mkPi A B)))
    (a : SemVal (SemTy.ofSorted A)) :
    (layer2 prog).ValEq (B a).toCode (pv.cod (hD.symm ▸ a.down))
      (SortedCode.mkPi_app f a).down (pv.apply f.down (hD.symm ▸ a.down)) :=
  (Classical.choose_spec (SortedCode.mkPi_bij A B)).2 pv hPi hD hC f a

@[expose] public def SortedCode.mkPi_lam {prog : CProgram} {sA sB : TySort}
    {A : SortedCode prog sA}
    {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
    (fn : (a : SemVal (SemTy.ofSorted A)) → SemVal (SemTy.ofSorted (B a)))
    (hReal : ∃ cl : CClosure, ∀ a cA, (SemTy.ofSorted A).toSemType.valRel cA a →
      ∃ cRes, CEval prog (cA :: cl.env) cl.body cRes ∧
        (SemTy.ofSorted (B a)).toSemType.valRel cRes (fn a)) :
    SemVal (SemTy.ofSorted (SortedCode.mkPi A B)) :=
  Classical.choose ((SortedCode.mkPi_app_bij A B).surj ⟨fn, hReal⟩)

public theorem SortedCode.mkPi_app_lam {prog : CProgram} {sA sB : TySort}
    {A : SortedCode prog sA}
    {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
    (fn : (a : SemVal (SemTy.ofSorted A)) → SemVal (SemTy.ofSorted (B a)))
    (hReal : ∃ cl : CClosure, ∀ a cA, (SemTy.ofSorted A).toSemType.valRel cA a →
      ∃ cRes, CEval prog (cA :: cl.env) cl.body cRes ∧
        (SemTy.ofSorted (B a)).toSemType.valRel cRes (fn a))
    (a : SemVal (SemTy.ofSorted A)) :
    SortedCode.mkPi_app (SortedCode.mkPi_lam fn hReal) a = fn a :=
  Classical.choose_spec ((SortedCode.mkPi_app_bij A B).surj ⟨fn, hReal⟩) a

public theorem SortedCode.mkPi_valRel {prog : CProgram} {sA sB : TySort}
    {A : SortedCode prog sA}
    {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
    (c : CVal) (f : SemVal (SemTy.ofSorted (SortedCode.mkPi A B))) :
    (SemTy.ofSorted (SortedCode.mkPi A B)).toSemType.valRel c f ↔
      ∃ cl, c = .lam cl ∧
        ∀ a cA, (SemTy.ofSorted A).toSemType.valRel cA a →
          ∃ cRes, CEval prog (cA :: cl.env) cl.body cRes ∧
            (SemTy.ofSorted (B a)).toSemType.valRel cRes (SortedCode.mkPi_app f
              a) := by
  have hB := SortedCode.mkPi_app_bij A B
  obtain ⟨g, hg⟩ := hB.total f
  rw [hB.valRelIff f g hg c]
  constructor
  · rintro ⟨cl, rfl, hCl⟩
    refine ⟨cl, rfl, fun a cA hA => ?_⟩
    rw [hg a]; exact hCl a cA hA
  · rintro ⟨cl, rfl, hCl⟩
    refine ⟨cl, rfl, fun a cA hA => ?_⟩
    rw [← hg a]; exact hCl a cA hA

public theorem SortedCode.mkSigma_asSigma {prog : CProgram} (m1 m2 : Mult)
    {sA sB : TySort} (A : SortedCode prog sA) (hA : sA ≠ .prop)
    (B : SemVal (SemTy.ofSorted A) → SortedCode prog sB) :
    ∃ (sv : SigmaView (layer2 prog).Code (layer2 prog).el
        (SortedCode.mkSigma m1 m2 A hA B).toCode),
      (layer2 prog).asSigma (SortedCode.mkSigma m1 m2 A hA B).toCode = some sv ∧
      sv.m1 = m1 ∧ sv.m2 = m2 ∧
      ∃ (hFst : sv.fstTy = A.toCode),
        ∀ a, sv.sndTy a = (B (ULift.up (hFst ▸ a))).toCode := by
  cases sA with
  | prop => exact False.elim (hA rfl)
  | s0 =>
    cases A
    cases sB with
    | prop => exact ⟨_, rfl, rfl, rfl, rfl, fun a =>
        by rcases a with ⟨⟨a⟩⟩; dsimp only; cases hB' : B ⟨⟨⟨a⟩⟩⟩; exact
        congrArg SortedCode.toCode hB'.symm⟩
    | s0 => exact ⟨_, rfl, rfl, rfl, rfl, fun a =>
        by rcases a with ⟨⟨a⟩⟩; dsimp only; cases B ⟨⟨⟨a⟩⟩⟩; rfl⟩
    | s1 => exact ⟨_, rfl, rfl, rfl, rfl, fun a =>
        by rcases a with ⟨a⟩; dsimp only; cases B ⟨⟨a⟩⟩; rfl⟩
    | s2 => exact ⟨_, rfl, rfl, rfl, rfl, fun a =>
        by dsimp only; cases B ⟨a⟩; rfl⟩
  | s1 =>
    cases A
    cases sB with
    | prop => exact ⟨_, rfl, rfl, rfl, rfl, fun a =>
        by rcases a with ⟨a⟩; dsimp only; cases B ⟨⟨a⟩⟩; rfl⟩
    | s0 => exact ⟨_, rfl, rfl, rfl, rfl, fun a =>
        by rcases a with ⟨a⟩; dsimp only; cases B ⟨⟨a⟩⟩; rfl⟩
    | s1 => exact ⟨_, rfl, rfl, rfl, rfl, fun a =>
        by rcases a with ⟨a⟩; dsimp only; cases B ⟨⟨a⟩⟩; rfl⟩
    | s2 => exact ⟨_, rfl, rfl, rfl, rfl, fun a =>
        by dsimp only; cases B ⟨a⟩; rfl⟩
  | s2 =>
    cases A
    exact ⟨_, rfl, rfl, rfl, rfl, fun _ => rfl⟩

public theorem SortedCode.mkSigma_bij {prog : CProgram} (m1 m2 : Mult)
    {sA sB : TySort} (A : SortedCode prog sA) (hA : sA ≠ .prop)
    (B : SemVal (SemTy.ofSorted A) → SortedCode prog sB) :
    ∃ (toPair : SemVal (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B)) →
        (a : SemVal (SemTy.ofSorted A)) × SemVal (SemTy.ofSorted (B a))),
      IsSemBij (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B)).toSemType
        (SemType.sigma m1 m2 (SemTy.ofSorted A).toSemType
          (fun a => (SemTy.ofSorted (B a)).toSemType))
        (fun x p => toPair x = p) ∧
      (∀ sv,
        (layer2 prog).asSigma (SortedCode.mkSigma m1 m2 A hA B).toCode = some sv
        →
        ∀ (hF : sv.fstTy = A.toCode) (_hS : ∀ a,
          sv.sndTy a = (B ⟨hF ▸ a⟩).toCode) x,
          (layer2 prog).ValEq A.toCode sv.fstTy (toPair x).1.down (sv.toPair
            x.down).1 ∧
          (layer2 prog).ValEq (B (toPair x).1).toCode (sv.sndTy (sv.toPair
            x.down).1)
            (toPair x).2.down (sv.toPair x.down).2) := by
  obtain ⟨sv0, hS0, hm1, hm2, hFst, hSnd⟩ :=
    SortedCode.mkSigma_asSigma m1 m2 A hA B
  suffices ∀ (sv : SigmaView (layer2 prog).Code (layer2 prog).el
        (SortedCode.mkSigma m1 m2 A hA B).toCode)
      (hSig : (layer2 prog).asSigma (SortedCode.mkSigma m1 m2 A hA B).toCode =
        some sv)
      (m1' m2' : Mult) (D : Layer2Code prog) (C : D.1.Carrier → Layer2Code prog)
      (toP : (SortedCode.mkSigma m1 m2 A hA B).toCode.1.Carrier →
        (a : D.1.Carrier) × (C a).1.Carrier)
      (_hBij : IsSemBij (SortedCode.mkSigma m1 m2 A hA B).toCode.1
        (SemType.sigma m1' m2' D.1 (fun a => (C a).1)) (fun x p => toP x = p))
      (h1 : m1' = m1) (h2 : m2' = m2) (hD : D = A.toCode)
      (hC : ∀ a, C a = (B (ULift.up (hD ▸ a))).toCode)
      (hPEq : ∀ (hF' : sv.fstTy = D) (hS' : ∀ a, sv.sndTy a = C (hF' ▸ a)) x,
        (layer2 prog).ValEq D sv.fstTy (toP x).1 (sv.toPair x).1 ∧
        (layer2 prog).ValEq (C (toP x).1) (sv.sndTy (sv.toPair x).1) (toP x).2
          (sv.toPair x).2),
      ∃ (toPair : SemVal (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B)) →
          (a : SemVal (SemTy.ofSorted A)) × SemVal (SemTy.ofSorted (B a))),
        IsSemBij (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B)).toSemType
          (SemType.sigma m1 m2 (SemTy.ofSorted A).toSemType
            (fun a => (SemTy.ofSorted (B a)).toSemType))
          (fun x p => toPair x = p) ∧
        (∀ sv',
          (layer2 prog).asSigma (SortedCode.mkSigma m1 m2 A hA B).toCode = some
          sv' →
          ∀ (hF1 : sv'.fstTy = A.toCode) (hS1 : ∀ a,
            sv'.sndTy a = (B ⟨hF1 ▸ a⟩).toCode) x,
            (layer2 prog).ValEq A.toCode sv'.fstTy (toPair x).1.down (sv'.toPair
              x.down).1 ∧
            (layer2 prog).ValEq (B (toPair x).1).toCode (sv'.sndTy (sv'.toPair
              x.down).1)
              (toPair x).2.down (sv'.toPair x.down).2) from
    this sv0 hS0 sv0.m1 sv0.m2 sv0.fstTy sv0.sndTy sv0.toPair sv0.bijSigma hm1
      hm2 hFst hSnd
      (fun hF' _ x => by cases hF'; exact ⟨(layer2 prog).reflV _ _,
        (layer2 prog).reflV _ _⟩)
  intro sv hSig m1' m2' D C toP hBij h1 h2 hD hC hPEq
  subst h1; subst h2; subst hD
  have hCFn : C = fun a => (B (ULift.up a)).toCode := funext hC
  subst hCFn
  have hBij1 := IsSemBij.embedLeft hBij
  have hBij2 : IsSemBij
      (SemType.sigma m1' m2' A.toCode.1 (fun a => (B (ULift.up a)).toCode.1))
      (SemType.sigma m1' m2' (SemTy.ofSorted A).toSemType
        (fun a => (SemTy.ofSorted (B a)).toSemType))
      (fun p1 p2 => (⟨ULift.up p1.1, ULift.up p1.2⟩ :
        (a : SemVal (SemTy.ofSorted A)) × SemVal (SemTy.ofSorted (B a))) =
          p2) := by
    have hRaw := IsSemBij.sigma (m1 := m1') (m2 := m2')
      (A1 := A.toCode.1) (B1 := fun a => (B (ULift.up a)).toCode.1)
      (A2 := (SemTy.ofSorted A).toSemType)
      (B2 := fun a => (SemTy.ofSorted (B a)).toSemType)
      (RA := fun a1 a2 => ULift.up a1 = a2)
      (RB := fun a1 a2 x1 x2 => ∃ h : ULift.up a1 = a2, (h ▸ x1) = x2.down)
      ((IsSemBij.embedRight (IsSemBij.refl A.toCode.1)).congr (fun a1 a2 => by
        rcases a2 with ⟨a2⟩
        exact ⟨fun h => congrArg ULift.up h, fun h => congrArg ULift.down h⟩))
      (fun a1 a2 (h : ULift.up a1 = a2) => by
        subst h
        exact (IsSemBij.embedRight (IsSemBij.refl (B ⟨a1⟩).toCode.1)).congr
          (fun _ _ => ⟨fun hx => ⟨rfl, hx⟩, fun ⟨_, hx⟩ => hx⟩))
    refine hRaw.congr (fun p1 p2 => ?_)
    rcases p1 with ⟨a1, b1⟩; rcases p2 with ⟨a2, ⟨b2⟩⟩
    constructor
    · rintro ⟨ha, _, hb⟩; subst ha; dsimp only at hb; subst hb; rfl
    · intro hEq; cases hEq; exact ⟨rfl, rfl, rfl⟩
  refine ⟨fun x => ⟨ULift.up (toP x.down).1, ULift.up (toP x.down).2⟩,
    (hBij1.trans hBij2).congr (fun x p2 => ?_),
    fun sv' hSig' hF1 hS1 x => ?_⟩
  · constructor
    · rintro ⟨p1, rfl, hEq⟩; exact hEq
    · intro hEq; exact ⟨toP x.down, rfl, hEq⟩
  · have hSvEq : sv' = sv := Option.some.inj (hSig'.symm.trans hSig)
    subst hSvEq
    exact hPEq hF1 hS1 x.down

@[expose] public def SortedCode.mkSigma_toPair {prog : CProgram} {m1 m2 : Mult}
    {sA sB : TySort} {A : SortedCode prog sA} {hA : sA ≠ .prop}
    {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
    (x : SemVal (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B))) :
    (a : SemVal (SemTy.ofSorted A)) × SemVal (SemTy.ofSorted (B a)) :=
  Classical.choose (SortedCode.mkSigma_bij m1 m2 A hA B) x

public theorem SortedCode.mkSigma_toPair_bij {prog : CProgram} (m1 m2 : Mult)
    {sA sB : TySort} (A : SortedCode prog sA) (hA : sA ≠ .prop)
    (B : SemVal (SemTy.ofSorted A) → SortedCode prog sB) :
    IsSemBij (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B)).toSemType
      (SemType.sigma m1 m2 (SemTy.ofSorted A).toSemType
        (fun a => (SemTy.ofSorted (B a)).toSemType))
      (fun x p => SortedCode.mkSigma_toPair x = p) :=
  (Classical.choose_spec (SortedCode.mkSigma_bij m1 m2 A hA B)).1

public theorem SortedCode.mkSigma_toPair_view {prog : CProgram} (m1 m2 : Mult)
    {sA sB : TySort} (A : SortedCode prog sA) (hA : sA ≠ .prop)
    (B : SemVal (SemTy.ofSorted A) → SortedCode prog sB)
    (sv : SigmaView (layer2 prog).Code (layer2 prog).el
      (SortedCode.mkSigma m1 m2 A hA B).toCode)
    (hSig : (layer2 prog).asSigma (SortedCode.mkSigma m1 m2 A hA B).toCode =
      some sv)
    (hF : sv.fstTy = A.toCode) (hS : ∀ a, sv.sndTy a = (B ⟨hF ▸ a⟩).toCode)
    (x : SemVal (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B))) :
    (layer2 prog).ValEq A.toCode sv.fstTy (SortedCode.mkSigma_toPair x).1.down
      (sv.toPair x.down).1 ∧
    (layer2 prog).ValEq (B (SortedCode.mkSigma_toPair x).1).toCode (sv.sndTy
      (sv.toPair x.down).1)
      (SortedCode.mkSigma_toPair x).2.down (sv.toPair x.down).2 :=
  (Classical.choose_spec (SortedCode.mkSigma_bij m1 m2 A hA B)).2 sv hSig hF hS
    x

@[expose] public def SortedCode.mkSigma_pair {prog : CProgram} {m1 m2 : Mult}
    {sA sB : TySort} {A : SortedCode prog sA} {hA : sA ≠ .prop}
    {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
    (a : SemVal (SemTy.ofSorted A)) (b : SemVal (SemTy.ofSorted (B a))) :
    SemVal (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B)) :=
  Classical.choose ((SortedCode.mkSigma_toPair_bij m1 m2 A hA B).surj ⟨a, b⟩)

public theorem SortedCode.mkSigma_toPair_pair {prog : CProgram} {m1 m2 : Mult}
    {sA sB : TySort} {A : SortedCode prog sA} {hA : sA ≠ .prop}
    {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
    (a : SemVal (SemTy.ofSorted A)) (b : SemVal (SemTy.ofSorted (B a))) :
    SortedCode.mkSigma_toPair (SortedCode.mkSigma_pair (m1 := m1) (m2 :=
      m2) (hA := hA) a b) =
      ⟨a, b⟩ :=
  Classical.choose_spec ((SortedCode.mkSigma_toPair_bij m1 m2 A hA B).surj ⟨a,
    b⟩)

public theorem SortedCode.mkSigma_valRel {prog : CProgram} {m1 m2 : Mult}
    {sA sB : TySort} {A : SortedCode prog sA} {hA : sA ≠ .prop}
    {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
    (c : CVal) (x : SemVal (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B))) :
    (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B)).toSemType.valRel c x ↔
      ∃ ca cb, c = .pair m1 m2 ca cb ∧
        (SemTy.ofSorted A).toSemType.valRel ca (SortedCode.mkSigma_toPair x).1 ∧
        (SemTy.ofSorted (B (SortedCode.mkSigma_toPair x).1)).toSemType.valRel cb
          (SortedCode.mkSigma_toPair x).2 :=
  (SortedCode.mkSigma_toPair_bij m1 m2 A hA B).valRelIff x
    (SortedCode.mkSigma_toPair x) rfl c

public theorem SortedCode.mkLift_asLift {prog : CProgram} {sA sOut : TySort}
    (delta : Nat) (A : SortedCode prog sA) (h : TySort.liftSort delta sA = some
      sOut) :
    ∃ (lv : LiftView (layer2 prog).Code (layer2 prog).el
        (SortedCode.mkLift delta A h).toCode),
      (layer2 prog).asLift (SortedCode.mkLift delta A h).toCode = some lv ∧
      lv.inner = A.toCode := by
  cases sA with
  | prop => cases h
  | s0 =>
    cases A
    match delta, h with
    | 0, h => cases h; exact ⟨_, rfl, rfl⟩
    | 1, h => cases h; exact ⟨_, rfl, rfl⟩
    | 2, h => cases h; exact ⟨_, rfl, rfl⟩
    | _ + 3, h => cases h
  | s1 =>
    cases A
    match delta, h with
    | 0, h => cases h; exact ⟨_, rfl, rfl⟩
    | 1, h => cases h; exact ⟨_, rfl, rfl⟩
    | _ + 2, h => cases h
  | s2 =>
    cases A
    match delta, h with
    | 0, h => cases h; exact ⟨_, rfl, rfl⟩
    | _ + 1, h => cases h

public theorem SortedCode.mkLift_bij {prog : CProgram} {sA sOut : TySort}
    (delta : Nat) (A : SortedCode prog sA) (h : TySort.liftSort delta sA = some
      sOut) :
    ∃ (unlift : SemVal (SemTy.ofSorted (SortedCode.mkLift delta A h)) →
        SemVal (SemTy.ofSorted A)),
      IsSemBij (SemTy.ofSorted (SortedCode.mkLift delta A h)).toSemType
        (SemType.lift.{3, 3} (SemTy.ofSorted A).toSemType)
        (fun x y => unlift x = y.down) ∧
      (∀ lv,
        (layer2 prog).asLift (SortedCode.mkLift delta A h).toCode = some lv →
        ∀ (_hIn : lv.inner = A.toCode) x,
          (layer2 prog).ValEq A.toCode lv.inner (unlift x).down (lv.unlift
            x.down)) := by
  obtain ⟨lv0, hL0, hIn0⟩ := SortedCode.mkLift_asLift delta A h
  suffices ∀ (lv : LiftView (layer2 prog).Code (layer2 prog).el
        (SortedCode.mkLift delta A h).toCode)
      (hL : (layer2 prog).asLift (SortedCode.mkLift delta A h).toCode = some lv)
      (D : Layer2Code prog)
      (unl : (SortedCode.mkLift delta A h).toCode.1.Carrier → D.1.Carrier)
      (_hBij : IsSemBij (SortedCode.mkLift delta A h).toCode.1
        (SemType.lift.{2, 2} D.1) (fun x y => unl x = y.down))
      (hD : D = A.toCode)
      (hUEq : ∀ (hIn' : lv.inner = D) x,
        (layer2 prog).ValEq D lv.inner (unl x) (lv.unlift x)),
      ∃ (unlift : SemVal (SemTy.ofSorted (SortedCode.mkLift delta A h)) →
          SemVal (SemTy.ofSorted A)),
        IsSemBij (SemTy.ofSorted (SortedCode.mkLift delta A h)).toSemType
          (SemType.lift.{3, 3} (SemTy.ofSorted A).toSemType)
          (fun x y => unlift x = y.down) ∧
        (∀ lv',
          (layer2 prog).asLift (SortedCode.mkLift delta A h).toCode = some lv' →
          ∀ (hIn1 : lv'.inner = A.toCode) x,
            (layer2 prog).ValEq A.toCode lv'.inner (unlift x).down (lv'.unlift
              x.down)) from
    this lv0 hL0 lv0.inner lv0.unlift lv0.bijLift hIn0
      (fun hIn' x => by cases hIn'; exact (layer2 prog).reflV _ _)
  intro lv hL D unl hBij hD hUEq
  subst hD
  have hBij1 := IsSemBij.embedLeft hBij
  have hBij2 : IsSemBij (SemType.lift.{2, 2} A.toCode.1)
      (SemType.lift.{3, 3} (SemTy.ofSorted A).toSemType)
      (fun y1 y2 => ULift.up y1.down = y2.down) :=
    (IsSemBij.lift (IsSemBij.embedRight (IsSemBij.refl A.toCode.1))).congr
      (fun y1 y2 => by
        rcases y1 with ⟨y1⟩; rcases y2 with ⟨⟨y2⟩⟩
        exact ⟨fun hy => congrArg ULift.up hy, fun hy => by cases hy; rfl⟩)
  refine ⟨fun x => ULift.up (unl x.down),
    (hBij1.trans hBij2).congr (fun x y2 => ?_),
    fun lv' hL' hIn1 x => ?_⟩
  · constructor
    · rintro ⟨y1, hy1, hy2⟩; exact (congrArg ULift.up hy1).trans hy2
    · intro hy; exact ⟨ULift.up (unl x.down), rfl, hy⟩
  · have hLvEq : lv' = lv := Option.some.inj (hL'.symm.trans hL)
    subst hLvEq
    exact hUEq hIn1 x.down

@[expose] public def SortedCode.mkLift_down {prog : CProgram} {sA sOut : TySort}
    {delta : Nat} {A : SortedCode prog sA} {h : TySort.liftSort delta sA = some
      sOut}
    (x : SemVal (SemTy.ofSorted (SortedCode.mkLift delta A h))) :
    SemVal (SemTy.ofSorted A) :=
  Classical.choose (SortedCode.mkLift_bij delta A h) x

public theorem SortedCode.mkLift_down_bij {prog : CProgram} {sA sOut : TySort}
    (delta : Nat) (A : SortedCode prog sA) (h : TySort.liftSort delta sA = some
      sOut) :
    IsSemBij (SemTy.ofSorted (SortedCode.mkLift delta A h)).toSemType
      (SemType.lift.{3, 3} (SemTy.ofSorted A).toSemType)
      (fun x y => SortedCode.mkLift_down x = y.down) :=
  (Classical.choose_spec (SortedCode.mkLift_bij delta A h)).1

public theorem SortedCode.mkLift_down_view {prog : CProgram} {sA sOut : TySort}
    (delta : Nat) (A : SortedCode prog sA) (h : TySort.liftSort delta sA = some
      sOut)
    (lv : LiftView (layer2 prog).Code (layer2 prog).el
      (SortedCode.mkLift delta A h).toCode)
    (hL : (layer2 prog).asLift (SortedCode.mkLift delta A h).toCode = some lv)
    (hIn : lv.inner = A.toCode)
    (x : SemVal (SemTy.ofSorted (SortedCode.mkLift delta A h))) :
    (layer2 prog).ValEq A.toCode lv.inner (SortedCode.mkLift_down x).down
      (lv.unlift x.down) :=
  (Classical.choose_spec (SortedCode.mkLift_bij delta A h)).2 lv hL hIn x

@[expose] public def SortedCode.mkLift_up {prog : CProgram} {sA sOut : TySort}
    (delta : Nat) {A : SortedCode prog sA} (h : TySort.liftSort delta sA = some
      sOut)
    (a : SemVal (SemTy.ofSorted A)) :
    SemVal (SemTy.ofSorted (SortedCode.mkLift delta A h)) :=
  Classical.choose ((SortedCode.mkLift_down_bij delta A h).surj (ULift.up a))

public theorem SortedCode.mkLift_down_up {prog : CProgram} {sA sOut : TySort}
    (delta : Nat) {A : SortedCode prog sA} (h : TySort.liftSort delta sA = some
      sOut)
    (a : SemVal (SemTy.ofSorted A)) :
    SortedCode.mkLift_down (SortedCode.mkLift_up delta h a) = a :=
  Classical.choose_spec ((SortedCode.mkLift_down_bij delta A h).surj (ULift.up
    a))

public theorem SortedCode.mkLift_valRel {prog : CProgram} {sA sOut : TySort}
    {delta : Nat} {A : SortedCode prog sA} {h : TySort.liftSort delta sA = some
      sOut}
    (c : CVal) (x : SemVal (SemTy.ofSorted (SortedCode.mkLift delta A h))) :
    (SemTy.ofSorted (SortedCode.mkLift delta A h)).toSemType.valRel c x ↔
      ∃ inner, c = .lift inner ∧
        (SemTy.ofSorted A).toSemType.valRel inner (SortedCode.mkLift_down x) :=
  (SortedCode.mkLift_down_bij delta A h).valRelIff x (ULift.up
    (SortedCode.mkLift_down x)) rfl c

-- Equivalence & inversion lemmas for `mkPi`, `mkSigma`, `mkLift`, and `prop`.
public theorem SemTyEquiv.prop_iff {prog : CProgram} {p1 p2 : SemProp} :
    SemTyEquiv (SemTy.prop (prog := prog) p1) (SemTy.prop p2) ↔
      (p1.holds ↔ p2.holds) ∧ ∀ c, p1.valRel c ↔ p2.valRel c :=
  Iff.rfl

public theorem SortedCode.mkPi_equiv {prog : CProgram} {sA1 sB1 sA2 sB2 :
    TySort}
    {A1 : SortedCode prog sA1} {A2 : SortedCode prog sA2}
    {B1 : SemVal (SemTy.ofSorted A1) → SortedCode prog sB1}
    {B2 : SemVal (SemTy.ofSorted A2) → SortedCode prog sB2}
    (hA : SemTyEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2))
    (hB : ∀ a1 a2, SemValEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2) a1 a2 →
      SemTyEquiv (SemTy.ofSorted (B1 a1)) (SemTy.ofSorted (B2 a2))) :
    SemTyEquiv (SemTy.ofSorted (SortedCode.mkPi A1 B1))
      (SemTy.ofSorted (SortedCode.mkPi A2 B2)) := by
  by_cases hAll1 : ∀ a1, ((layer2 prog).asProp (B1 a1).toCode).isSome
  · have hAll2 : ∀ a2, ((layer2 prog).asProp (B2 a2).toCode).isSome := fun a2 =>
      by
      obtain ⟨a1, hV⟩ := hA.bij.surj a2
      have hEq := hB a1 a2 hV
      cases hP1 : (layer2 prog).asProp (B1 a1).toCode with
      | none => have h := hAll1 a1; rw [hP1] at h; cases h
      | some pv1 =>
        have hIff := ((layer2 prog).eq_prop_iff pv1 hP1).mp hEq
        cases hP2 : (layer2 prog).asProp (B2 a2).toCode with
        | none => rw [hP2] at hIff; exact False.elim hIff
        | some _ => rfl
    obtain ⟨pv1, hP1, hH1, hR1⟩ := SortedCode.mkPi_asProp A1 B1 hAll1
    obtain ⟨pv2, hP2, hH2, hR2⟩ := SortedCode.mkPi_asProp A2 B2 hAll2
    refine ((layer2 prog).eq_prop_iff pv1 hP1).mpr ?_
    rw [hP2]; dsimp only
    have hCongr := SemProp.pi_congr (prog := prog) hA.bij (p1 := fun a1 =>
        (((layer2 prog).asProp (B1 a1).toCode).get (hAll1 a1)).prop)
      (p2 := fun a2 =>
        (((layer2 prog).asProp (B2 a2).toCode).get (hAll2 a2)).prop)
      (fun a1 a2 hV => by
        have hEq := hB a1 a2 hV
        obtain ⟨q1, h1⟩ := Option.isSome_iff_exists.mp (hAll1 a1)
        obtain ⟨q2, h2⟩ := Option.isSome_iff_exists.mp (hAll2 a2)
        have hIff := ((layer2 prog).eq_prop_iff q1 h1).mp hEq
        rw [h2] at hIff
        simp only [h1, h2, Option.get_some]
        exact hIff)
    exact ⟨hH1.trans (hCongr.1.trans hH2.symm),
      fun c => (hR1 c).trans ((hCongr.2 c).trans (hR2 c).symm)⟩
  · have hNot2 : ¬ ∀ a2, ((layer2 prog).asProp (B2 a2).toCode).isSome :=
      fun hAll2 =>
      hAll1 fun a1 => by
        obtain ⟨a2, hV⟩ := hA.bij.total a1
        have hEq := SemTyEquiv.symm (hB a1 a2 hV)
        cases hP2 : (layer2 prog).asProp (B2 a2).toCode with
        | none => have h := hAll2 a2; rw [hP2] at h; cases h
        | some pv2 =>
          have hIff := ((layer2 prog).eq_prop_iff pv2 hP2).mp hEq
          cases hP1 : (layer2 prog).asProp (B1 a1).toCode with
          | none => rw [hP1] at hIff; exact False.elim hIff
          | some _ => rfl
    obtain ⟨pv1, hPi1, hD1, hC1⟩ := SortedCode.mkPi_asPi A1 B1 hAll1
    obtain ⟨pv2, hPi2, hD2, hC2⟩ := SortedCode.mkPi_asPi A2 B2 hNot2
    refine ((layer2 prog).eq_pi_iff pv1 hPi1).mpr ?_
    rw [hPi2]; dsimp only
    suffices ∀ (D1 D2 : Layer2Code prog)
        (C1 : D1.1.Carrier → Layer2Code prog) (C2 : D2.1.Carrier →
          Layer2Code prog)
        (hD1' : D1 = A1.toCode) (hD2' : D2 = A2.toCode)
        (_hC1' : ∀ a, C1 a = (B1 ⟨hD1' ▸ a⟩).toCode)
        (_hC2' : ∀ a, C2 a = (B2 ⟨hD2' ▸ a⟩).toCode),
        (layer2 prog).EqT D1 D2 ∧
          ∀ a1 a2, (layer2 prog).ValEq D1 D2 a1 a2 →
            (layer2 prog).EqT (C1 a1) (C2 a2) from
      this pv1.dom pv2.dom pv1.cod pv2.cod hD1 hD2 hC1 hC2
    intro D1 D2 C1 C2 hD1' hD2' hC1' hC2'
    subst hD1'; subst hD2'
    refine ⟨hA, fun a1 a2 hV => ?_⟩
    rw [hC1' a1, hC2' a2]
    exact hB ⟨a1⟩ ⟨a2⟩ hV

public theorem SortedCode.mkPi_equiv_inv_notAll {prog : CProgram} {sA1 sB1 sA2
    sB2 : TySort}
    {A1 : SortedCode prog sA1} {A2 : SortedCode prog sA2}
    {B1 : SemVal (SemTy.ofSorted A1) → SortedCode prog sB1}
    {B2 : SemVal (SemTy.ofSorted A2) → SortedCode prog sB2}
    (hNot1 : ¬ ∀ a1, ((layer2 prog).asProp (B1 a1).toCode).isSome)
    (hEq : SemTyEquiv (SemTy.ofSorted (SortedCode.mkPi A1 B1))
      (SemTy.ofSorted (SortedCode.mkPi A2 B2))) :
    SemTyEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2) ∧
      ∀ a1 a2, SemValEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2) a1 a2 →
        SemTyEquiv (SemTy.ofSorted (B1 a1)) (SemTy.ofSorted (B2 a2)) := by
  obtain ⟨pv1, hPi1, hD1, hC1⟩ := SortedCode.mkPi_asPi A1 B1 hNot1
  have hNot2 : ¬ ∀ a2, ((layer2 prog).asProp (B2 a2).toCode).isSome :=
    fun hAll2 => by
    obtain ⟨pv2, hP2, _⟩ := SortedCode.mkPi_asProp A2 B2 hAll2
    have hIff := ((layer2 prog).eq_pi_iff pv1 hPi1).mp hEq
    have hPiNone : (layer2 prog).asPi (SortedCode.mkPi A2 B2).toCode = none :=
      (layer2 prog).asPi_none_of_ne
        (by rw [(layer2 prog).tag_prop pv2 hP2]; decide)
    rw [hPiNone] at hIff
    exact hIff
  obtain ⟨pv2, hPi2, hD2, hC2⟩ := SortedCode.mkPi_asPi A2 B2 hNot2
  have hEq' := ((layer2 prog).eq_pi_iff pv1 hPi1).mp hEq
  rw [hPi2] at hEq'; dsimp only at hEq'
  suffices ∀ (D1 D2 : Layer2Code prog)
      (C1 : D1.1.Carrier → Layer2Code prog) (C2 : D2.1.Carrier →
        Layer2Code prog)
      (hD1' : D1 = A1.toCode) (hD2' : D2 = A2.toCode)
      (_hC1' : ∀ a, C1 a = (B1 ⟨hD1' ▸ a⟩).toCode)
      (_hC2' : ∀ a, C2 a = (B2 ⟨hD2' ▸ a⟩).toCode),
      ((layer2 prog).EqT D1 D2 ∧
        ∀ a1 a2, (layer2 prog).ValEq D1 D2 a1 a2 →
          (layer2 prog).EqT (C1 a1) (C2 a2)) →
      SemTyEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2) ∧
        ∀ a1 a2, SemValEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2) a1 a2 →
          SemTyEquiv (SemTy.ofSorted (B1 a1)) (SemTy.ofSorted (B2 a2)) from
    this pv1.dom pv2.dom pv1.cod pv2.cod hD1 hD2 hC1 hC2 hEq'
  intro D1 D2 C1 C2 hD1' hD2' hC1' hC2' ⟨hDom, hCod⟩
  subst hD1'; subst hD2'
  refine ⟨hDom, fun a1 a2 hV => ?_⟩
  have hRes := hCod a1.down a2.down hV
  rw [hC1', hC2'] at hRes
  exact hRes

public theorem SortedCode.mkPi_valEq_iff {prog : CProgram} {sA sB : TySort}
    {A : SortedCode prog sA}
    {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
    (f1 f2 : SemVal (SemTy.ofSorted (SortedCode.mkPi A B))) :
    SemValEquiv (SemTy.ofSorted (SortedCode.mkPi A B))
      (SemTy.ofSorted (SortedCode.mkPi A B)) f1 f2 ↔
      ∀ a, SortedCode.mkPi_app f1 a = SortedCode.mkPi_app f2 a := by
  have hB := SortedCode.mkPi_app_bij A B
  constructor
  · intro h a
    have hEq := SemValEquiv.eq_of_same h
    rw [hEq]
  · intro h
    obtain ⟨g, hg⟩ := hB.total f2
    have hEq := hB.leftUnique f1 f2 g (fun a => (h a).trans (hg a)) hg
    rw [hEq]; exact SemValEquiv.refl _ _

public theorem SortedCode.mkSigma_equiv {prog : CProgram} (m1 m2 : Mult)
    {sA1 sB1 sA2 sB2 : TySort}
    {A1 : SortedCode prog sA1} {hA1 : sA1 ≠ .prop}
    {A2 : SortedCode prog sA2} {hA2 : sA2 ≠ .prop}
    {B1 : SemVal (SemTy.ofSorted A1) → SortedCode prog sB1}
    {B2 : SemVal (SemTy.ofSorted A2) → SortedCode prog sB2}
    (hA : SemTyEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2))
    (hB : ∀ a1 a2, SemValEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2) a1 a2 →
      SemTyEquiv (SemTy.ofSorted (B1 a1)) (SemTy.ofSorted (B2 a2))) :
    SemTyEquiv (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A1 hA1 B1))
      (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A2 hA2 B2)) := by
  obtain ⟨sv1, hS1, hm11, hm21, hF1, hSnd1⟩ :=
    SortedCode.mkSigma_asSigma m1 m2 A1 hA1 B1
  obtain ⟨sv2, hS2, hm12, hm22, hF2, hSnd2⟩ :=
    SortedCode.mkSigma_asSigma m1 m2 A2 hA2 B2
  refine ((layer2 prog).eq_sigma_iff sv1 hS1).mpr ?_
  rw [hS2]; dsimp only
  refine ⟨hm11.trans hm12.symm, hm21.trans hm22.symm, ?_⟩
  suffices ∀ (F1 F2 : Layer2Code prog)
      (S1 : F1.1.Carrier → Layer2Code prog) (S2 : F2.1.Carrier →
        Layer2Code prog)
      (hF1' : F1 = A1.toCode) (hF2' : F2 = A2.toCode)
      (_hS1' : ∀ a, S1 a = (B1 ⟨hF1' ▸ a⟩).toCode)
      (_hS2' : ∀ a, S2 a = (B2 ⟨hF2' ▸ a⟩).toCode),
      (layer2 prog).EqT F1 F2 ∧
        ∀ a1 a2, (layer2 prog).ValEq F1 F2 a1 a2 →
          (layer2 prog).EqT (S1 a1) (S2 a2) from
    this sv1.fstTy sv2.fstTy sv1.sndTy sv2.sndTy hF1 hF2 hSnd1 hSnd2
  intro F1 F2 S1 S2 hF1' hF2' hS1' hS2'
  subst hF1'; subst hF2'
  refine ⟨hA, fun a1 a2 hV => ?_⟩
  rw [hS1' a1, hS2' a2]
  exact hB ⟨a1⟩ ⟨a2⟩ hV

public theorem SortedCode.mkSigma_equiv_inv {prog : CProgram} {m1 m2 m1' m2' :
    Mult}
    {sA1 sB1 sA2 sB2 : TySort}
    {A1 : SortedCode prog sA1} {hA1 : sA1 ≠ .prop}
    {A2 : SortedCode prog sA2} {hA2 : sA2 ≠ .prop}
    {B1 : SemVal (SemTy.ofSorted A1) → SortedCode prog sB1}
    {B2 : SemVal (SemTy.ofSorted A2) → SortedCode prog sB2}
    (hEq : SemTyEquiv (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A1 hA1 B1))
      (SemTy.ofSorted (SortedCode.mkSigma m1' m2' A2 hA2 B2))) :
    m1 = m1' ∧ m2 = m2' ∧ SemTyEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2) ∧
      ∀ a1 a2, SemValEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2) a1 a2 →
        SemTyEquiv (SemTy.ofSorted (B1 a1)) (SemTy.ofSorted (B2 a2)) := by
  obtain ⟨sv1, hS1, hm11, hm21, hF1, hSnd1⟩ :=
    SortedCode.mkSigma_asSigma m1 m2 A1 hA1 B1
  obtain ⟨sv2, hS2, hm12, hm22, hF2, hSnd2⟩ :=
    SortedCode.mkSigma_asSigma m1' m2' A2 hA2 B2
  have hEq' := ((layer2 prog).eq_sigma_iff sv1 hS1).mp hEq
  rw [hS2] at hEq'; dsimp only at hEq'
  rcases hEq' with ⟨hm1, hm2, hFst, hSnd⟩
  refine ⟨hm11.symm.trans (hm1.trans hm12), hm21.symm.trans (hm2.trans hm22),
    ?_⟩
  suffices ∀ (F1 F2 : Layer2Code prog)
      (S1 : F1.1.Carrier → Layer2Code prog) (S2 : F2.1.Carrier →
        Layer2Code prog)
      (hF1' : F1 = A1.toCode) (hF2' : F2 = A2.toCode)
      (_hS1' : ∀ a, S1 a = (B1 ⟨hF1' ▸ a⟩).toCode)
      (_hS2' : ∀ a, S2 a = (B2 ⟨hF2' ▸ a⟩).toCode),
      (layer2 prog).EqT F1 F2 →
      (∀ a1 a2, (layer2 prog).ValEq F1 F2 a1 a2 →
        (layer2 prog).EqT (S1 a1) (S2 a2)) →
      SemTyEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2) ∧
        ∀ a1 a2, SemValEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2) a1 a2 →
          SemTyEquiv (SemTy.ofSorted (B1 a1)) (SemTy.ofSorted (B2 a2)) from
    this sv1.fstTy sv2.fstTy sv1.sndTy sv2.sndTy hF1 hF2 hSnd1 hSnd2 hFst hSnd
  intro F1 F2 S1 S2 hF1' hF2' hS1' hS2' hF hS
  subst hF1'; subst hF2'
  refine ⟨hF, fun a1 a2 hV => ?_⟩
  have hRes := hS a1.down a2.down hV
  rw [hS1', hS2'] at hRes
  exact hRes

public theorem SortedCode.mkLift_equiv {prog : CProgram} {sA1 sO1 sA2 sO2 :
    TySort}
    (d1 d2 : Nat) {A1 : SortedCode prog sA1} {A2 : SortedCode prog sA2}
    (h1 : TySort.liftSort d1 sA1 = some sO1) (h2 : TySort.liftSort d2 sA2 = some
      sO2)
    (hA : SemTyEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2)) :
    SemTyEquiv (SemTy.ofSorted (SortedCode.mkLift d1 A1 h1))
      (SemTy.ofSorted (SortedCode.mkLift d2 A2 h2)) := by
  obtain ⟨lv1, hL1, hIn1⟩ := SortedCode.mkLift_asLift d1 A1 h1
  obtain ⟨lv2, hL2, hIn2⟩ := SortedCode.mkLift_asLift d2 A2 h2
  refine ((layer2 prog).eq_lift_iff lv1 hL1).mpr ?_
  rw [hL2]; dsimp only
  rw [hIn1, hIn2]
  exact hA

public theorem SortedCode.mkLift_equiv_inv {prog : CProgram} {sA1 sO1 sA2 sO2 :
    TySort}
    {d1 d2 : Nat} {A1 : SortedCode prog sA1} {A2 : SortedCode prog sA2}
    {h1 : TySort.liftSort d1 sA1 = some sO1} {h2 : TySort.liftSort d2 sA2 = some
      sO2}
    (hEq : SemTyEquiv (SemTy.ofSorted (SortedCode.mkLift d1 A1 h1))
      (SemTy.ofSorted (SortedCode.mkLift d2 A2 h2))) :
    SemTyEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2) := by
  obtain ⟨lv1, hL1, hIn1⟩ := SortedCode.mkLift_asLift d1 A1 h1
  obtain ⟨lv2, hL2, hIn2⟩ := SortedCode.mkLift_asLift d2 A2 h2
  have hEq' := ((layer2 prog).eq_lift_iff lv1 hL1).mp hEq
  rw [hL2] at hEq'; dsimp only at hEq'
  rw [hIn1, hIn2] at hEq'
  exact hEq'

public theorem SortedCode.mkSigma_valEq_of_proj {prog : CProgram} {m1 m2 : Mult}
    {sA sB : TySort} {A : SortedCode prog sA} {hA : sA ≠ .prop}
    {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
    {p1 p2 : SemVal (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B))}
    (hFst : (SortedCode.mkSigma_toPair p1).1 = (SortedCode.mkSigma_toPair p2).1)
    (hSnd : SemValEquiv (SemTy.ofSorted (B (SortedCode.mkSigma_toPair p1).1))
      (SemTy.ofSorted (B (SortedCode.mkSigma_toPair p2).1))
      (SortedCode.mkSigma_toPair p1).2 (SortedCode.mkSigma_toPair p2).2) :
    SemValEquiv (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B))
      (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B)) p1 p2 := by
  have hB := SortedCode.mkSigma_toPair_bij m1 m2 A hA B
  have hPairEq : SortedCode.mkSigma_toPair p1 = SortedCode.mkSigma_toPair p2 :=
    by
    cases hP1 : SortedCode.mkSigma_toPair p1 with
    | mk a1 b1 =>
      cases hP2 : SortedCode.mkSigma_toPair p2 with
      | mk a2 b2 =>
        rw [hP1, hP2] at hFst hSnd
        dsimp only at hFst hSnd
        subst hFst
        have hb := SemValEquiv.eq_of_same hSnd
        subst hb; rfl
  have hEq := hB.leftUnique p1 p2 (SortedCode.mkSigma_toPair p2) hPairEq rfl
  rw [hEq]; exact SemValEquiv.refl _ _

public theorem SortedCode.mkLift_valEq_of_down {prog : CProgram} {sA sO :
    TySort}
    {d : Nat} {A : SortedCode prog sA} {h : TySort.liftSort d sA = some sO}
    {x1 x2 : SemVal (SemTy.ofSorted (SortedCode.mkLift d A h))}
    (hDown : SortedCode.mkLift_down x1 = SortedCode.mkLift_down x2) :
    SemValEquiv (SemTy.ofSorted (SortedCode.mkLift d A h))
      (SemTy.ofSorted (SortedCode.mkLift d A h)) x1 x2 := by
  have hB := SortedCode.mkLift_down_bij d A h
  have hEq :=
    hB.leftUnique x1 x2 (ULift.up (SortedCode.mkLift_down x2)) hDown rfl
  rw [hEq]; exact SemValEquiv.refl _ _

public theorem SemTyEquiv.subsingleton_of_prop {prog : CProgram} {T : SemTy
    prog}
    {p : SemProp} (hEq : SemTyEquiv (SemTy.prop p) T) (x1 x2 : SemVal T) :
    x1 = x2 := by
  obtain ⟨y1, hy1⟩ := hEq.bij.surj x1
  obtain ⟨y2, hy2⟩ := hEq.bij.surj x2
  have hY : y1 = y2 := by
    rcases y1 with ⟨⟨⟨⟨_⟩⟩⟩⟩; rcases y2 with ⟨⟨⟨⟨_⟩⟩⟩⟩; rfl
  subst hY
  exact hEq.bij.rightUnique y1 x1 x2 hy1 hy2

public theorem SemTyEquiv.subsingleton_of_unit {prog : CProgram} {T : SemTy
    prog}
    (hEq : SemTyEquiv SemTy.unit T) (x1 x2 : SemVal T) :
    x1 = x2 := by
  obtain ⟨y1, hy1⟩ := hEq.bij.surj x1
  obtain ⟨y2, hy2⟩ := hEq.bij.surj x2
  have hY : y1 = y2 := by
    rcases y1 with ⟨⟨⟨⟨⟩⟩⟩⟩; rcases y2 with ⟨⟨⟨⟨⟩⟩⟩⟩; rfl
  subst hY
  exact hEq.bij.rightUnique y1 x1 x2 hy1 hy2

public theorem SemTyEquiv.subsingleton_of_empty_pi {prog : CProgram} {T : SemTy
    prog}
    {sA sB : TySort} {A : SortedCode prog sA}
    {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
    (hEmpty : ¬ Nonempty (SemVal (SemTy.ofSorted A)))
    (hEq : SemTyEquiv (SemTy.ofSorted (SortedCode.mkPi A B)) T) (x1 x2 : SemVal
      T) :
    x1 = x2 := by
  obtain ⟨y1, hy1⟩ := hEq.bij.surj x1
  obtain ⟨y2, hy2⟩ := hEq.bij.surj x2
  have hY : y1 = y2 := SemValEquiv.eq_of_same
    ((SortedCode.mkPi_valEq_iff y1 y2).mpr (fun a => False.elim (hEmpty ⟨a⟩)))
  subst hY
  exact hEq.bij.rightUnique y1 x1 x2 hy1 hy2

public theorem SemTyEquiv.sortTy_eq {prog : CProgram} {sa sb : TySort}
    (h : SemTyEquiv (SemTy.sortTy (prog := prog) sa) (SemTy.sortTy (prog :=
      prog) sb)) :
    sa = sb := by
  cases sa <;> cases sb <;> first | rfl | exact False.elim h | cases h

public theorem SemTyEquiv.sortTy_val_eq {prog : CProgram} {s : TySort}
    {q1 q2 : SemVal (SemTy.sortTy (prog := prog) s)}
    (h : SemValEquiv (SemTy.sortTy s) (SemTy.sortTy s) q1 q2) :
    SemTyEquiv (SemTy.ofSorted (SortedCode.unpack s q1))
      (SemTy.ofSorted (SortedCode.unpack s q2)) := by
  have hEq := (SemTy.sortTy_valEq_iff s q1 q2).mp h
  rw [hEq]; exact SemTyEquiv.refl _

public theorem SortedCode.mkPi_valEq_app_notAll {prog : CProgram} {sA1 sB1 sA2
    sB2 : TySort}
    {A1 : SortedCode prog sA1} {A2 : SortedCode prog sA2}
    {B1 : SemVal (SemTy.ofSorted A1) → SortedCode prog sB1}
    {B2 : SemVal (SemTy.ofSorted A2) → SortedCode prog sB2}
    {f1 : SemVal (SemTy.ofSorted (SortedCode.mkPi A1 B1))}
    {f2 : SemVal (SemTy.ofSorted (SortedCode.mkPi A2 B2))}
    (hNot1 : ¬ ∀ a1, ((layer2 prog).asProp (B1 a1).toCode).isSome)
    (hEq : SemTyEquiv (SemTy.ofSorted (SortedCode.mkPi A1 B1))
      (SemTy.ofSorted (SortedCode.mkPi A2 B2)))
    (hF : SemValEquiv (SemTy.ofSorted (SortedCode.mkPi A1 B1))
      (SemTy.ofSorted (SortedCode.mkPi A2 B2)) f1 f2)
    {a1 : SemVal (SemTy.ofSorted A1)} {a2 : SemVal (SemTy.ofSorted A2)}
    (hA : SemValEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2) a1 a2) :
    SemValEquiv (SemTy.ofSorted (B1 a1)) (SemTy.ofSorted (B2 a2))
      (SortedCode.mkPi_app f1 a1) (SortedCode.mkPi_app f2 a2) := by
  obtain ⟨pv1, hPi1, hD1, hC1⟩ := SortedCode.mkPi_asPi A1 B1 hNot1
  have hNot2 : ¬ ∀ a2, ((layer2 prog).asProp (B2 a2).toCode).isSome :=
    fun hAll2 => by
    obtain ⟨pv2, hP2, _⟩ := SortedCode.mkPi_asProp A2 B2 hAll2
    have hIff := ((layer2 prog).eq_pi_iff pv1 hPi1).mp hEq
    have hPiNone : (layer2 prog).asPi (SortedCode.mkPi A2 B2).toCode = none :=
      (layer2 prog).asPi_none_of_ne
        (by rw [(layer2 prog).tag_prop pv2 hP2]; decide)
    rw [hPiNone] at hIff
    exact hIff
  obtain ⟨pv2, hPi2, hD2, hC2⟩ := SortedCode.mkPi_asPi A2 B2 hNot2
  obtain ⟨_, hCodEq⟩ := SortedCode.mkPi_equiv_inv_notAll hNot1 hEq
  have hStep :=
    ((layer2 prog).valEq_pi_pi pv1 pv2 hPi1 hPi2 f1.down f2.down).mp hF
  have hV1 := SortedCode.mkPi_app_view A1 B1 pv1 hPi1 hD1 hC1 f1 a1
  have hV2 := SortedCode.mkPi_app_view A2 B2 pv2 hPi2 hD2 hC2 f2 a2
  have hDomV : (layer2 prog).ValEq pv1.dom pv2.dom (hD1.symm ▸ a1.down)
    (hD2.symm ▸ a2.down) := by
    suffices ∀ (D1 D2 : Layer2Code prog) (h1 : D1 = A1.toCode) (h2 : D2 =
      A2.toCode),
        (layer2 prog).ValEq D1 D2 (h1.symm ▸ a1.down) (h2.symm ▸ a2.down) from
      this pv1.dom pv2.dom hD1 hD2
    intro D1 D2 h1 h2; subst h1; subst h2; exact hA
  have hMid := hStep (hD1.symm ▸ a1.down) (hD2.symm ▸ a2.down) hDomV
  have hEq1 : (layer2 prog).EqT (B1 a1).toCode (pv1.cod (hD1.symm ▸ a1.down)) :=
    by
    suffices ∀ (D1 : Layer2Code prog) (h1 : D1 = A1.toCode) (C1 : D1.1.Carrier →
      Layer2Code prog),
        (∀ x, C1 x = (B1 ⟨h1 ▸ x⟩).toCode) →
        (layer2 prog).EqT (B1 a1).toCode (C1 (h1.symm ▸ a1.down)) from
      this pv1.dom hD1 pv1.cod hC1
    intro D1 h1 C1 hC; subst h1; rw [hC a1.down]; exact (layer2 prog).refl _
  have hEq2 : (layer2 prog).EqT (B2 a2).toCode (pv2.cod (hD2.symm ▸ a2.down)) :=
    by
    suffices ∀ (D2 : Layer2Code prog) (h2 : D2 = A2.toCode) (C2 : D2.1.Carrier →
      Layer2Code prog),
        (∀ x, C2 x = (B2 ⟨h2 ▸ x⟩).toCode) →
        (layer2 prog).EqT (B2 a2).toCode (C2 (h2.symm ▸ a2.down)) from
      this pv2.dom hD2 pv2.cod hC2
    intro D2 h2 C2 hC; subst h2; rw [hC a2.down]; exact (layer2 prog).refl _
  have hEqMid : (layer2 prog).EqT (pv1.cod (hD1.symm ▸ a1.down)) (pv2.cod
    (hD2.symm ▸ a2.down)) :=
    (layer2 prog).trans _ _ _ ((layer2 prog).symm _ _ hEq1)
      ((layer2 prog).trans _ _ _ (hCodEq a1 a2 hA) hEq2)
  exact (layer2 prog).transV _ _ _
    ((layer2 prog).trans _ _ _ hEq1 hEqMid) ((layer2 prog).symm _ _ hEq2) _ _ _
    ((layer2 prog).transV _ _ _ hEq1 hEqMid _ _ _ hV1 hMid)
    (((layer2 prog).symmV _ _ hEq2 _ _).mp hV2)

public theorem SortedCode.mkSigma_valEq_proj {prog : CProgram} {m1 m2 m1' m2' :
    Mult}
    {sA1 sB1 sA2 sB2 : TySort}
    {A1 : SortedCode prog sA1} {hA1 : sA1 ≠ .prop}
    {A2 : SortedCode prog sA2} {hA2 : sA2 ≠ .prop}
    {B1 : SemVal (SemTy.ofSorted A1) → SortedCode prog sB1}
    {B2 : SemVal (SemTy.ofSorted A2) → SortedCode prog sB2}
    {x1 : SemVal (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A1 hA1 B1))}
    {x2 : SemVal (SemTy.ofSorted (SortedCode.mkSigma m1' m2' A2 hA2 B2))}
    (hEq : SemTyEquiv (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A1 hA1 B1))
      (SemTy.ofSorted (SortedCode.mkSigma m1' m2' A2 hA2 B2)))
    (hX : SemValEquiv (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A1 hA1 B1))
      (SemTy.ofSorted (SortedCode.mkSigma m1' m2' A2 hA2 B2)) x1 x2) :
    SemValEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2)
      (SortedCode.mkSigma_toPair x1).1 (SortedCode.mkSigma_toPair x2).1 ∧
    SemValEquiv (SemTy.ofSorted (B1 (SortedCode.mkSigma_toPair x1).1))
      (SemTy.ofSorted (B2 (SortedCode.mkSigma_toPair x2).1))
      (SortedCode.mkSigma_toPair x1).2 (SortedCode.mkSigma_toPair x2).2 := by
  obtain ⟨sv1, hS1, _, _, hF1, hSnd1⟩ :=
    SortedCode.mkSigma_asSigma m1 m2 A1 hA1 B1
  obtain ⟨sv2, hS2, _, _, hF2, hSnd2⟩ :=
    SortedCode.mkSigma_asSigma m1' m2' A2 hA2 B2
  obtain ⟨_, _, hDomEq, hCodEq⟩ := SortedCode.mkSigma_equiv_inv hEq
  obtain ⟨_, _, hMidFst, hMidSnd⟩ :=
    ((layer2 prog).valEq_sigma_sigma sv1 sv2 hS1 hS2 x1.down x2.down).mp hX
  obtain ⟨hV1Fst, hV1Snd⟩ :=
    SortedCode.mkSigma_toPair_view m1 m2 A1 hA1 B1 sv1 hS1 hF1 hSnd1 x1
  obtain ⟨hV2Fst, hV2Snd⟩ :=
    SortedCode.mkSigma_toPair_view m1' m2' A2 hA2 B2 sv2 hS2 hF2 hSnd2 x2
  have hFst1Eq : (layer2 prog).EqT A1.toCode sv1.fstTy := by
    rw [hF1]; exact (layer2 prog).refl _
  have hFst2Eq : (layer2 prog).EqT A2.toCode sv2.fstTy := by
    rw [hF2]; exact (layer2 prog).refl _
  have hFstMidEq : (layer2 prog).EqT sv1.fstTy sv2.fstTy := by
    rw [hF1, hF2]; exact hDomEq
  have hFstRes : SemValEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2)
      (SortedCode.mkSigma_toPair x1).1 (SortedCode.mkSigma_toPair x2).1 :=
    (layer2 prog).transV _ _ _
      ((layer2 prog).trans _ _ _ hFst1Eq hFstMidEq) ((layer2 prog).symm _ _
        hFst2Eq) _ _ _
      ((layer2 prog).transV _ _ _ hFst1Eq hFstMidEq _ _ _ hV1Fst hMidFst)
      (((layer2 prog).symmV _ _ hFst2Eq _ _).mp hV2Fst)
  refine ⟨hFstRes, ?_⟩
  have hSnd1Eq : (layer2 prog).EqT (B1 (SortedCode.mkSigma_toPair x1).1).toCode
      (sv1.sndTy (sv1.toPair x1.down).1) := by
    rw [hSnd1]
    have hV1' : SemValEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A1)
        (SortedCode.mkSigma_toPair x1).1 ⟨hF1 ▸ (sv1.toPair x1.down).1⟩ := by
      suffices ∀ (F : Layer2Code prog) (hF : F = A1.toCode) (v : F.1.Carrier),
          (layer2 prog).ValEq A1.toCode F (SortedCode.mkSigma_toPair x1).1.down
            v →
          (layer2 prog).ValEq A1.toCode A1.toCode (SortedCode.mkSigma_toPair
            x1).1.down (hF ▸ v) from
        this sv1.fstTy hF1 (sv1.toPair x1.down).1 hV1Fst
      intro F hF v hv; subst hF; exact hv
    have hEqA := SemValEquiv.eq_of_same hV1'
    rw [hEqA]; exact (layer2 prog).refl _
  have hSnd2Eq : (layer2 prog).EqT (B2 (SortedCode.mkSigma_toPair x2).1).toCode
      (sv2.sndTy (sv2.toPair x2.down).1) := by
    rw [hSnd2]
    have hV2' : SemValEquiv (SemTy.ofSorted A2) (SemTy.ofSorted A2)
        (SortedCode.mkSigma_toPair x2).1 ⟨hF2 ▸ (sv2.toPair x2.down).1⟩ := by
      suffices ∀ (F : Layer2Code prog) (hF : F = A2.toCode) (v : F.1.Carrier),
          (layer2 prog).ValEq A2.toCode F (SortedCode.mkSigma_toPair x2).1.down
            v →
          (layer2 prog).ValEq A2.toCode A2.toCode (SortedCode.mkSigma_toPair
            x2).1.down (hF ▸ v) from
        this sv2.fstTy hF2 (sv2.toPair x2.down).1 hV2Fst
      intro F hF v hv; subst hF; exact hv
    have hEqA := SemValEquiv.eq_of_same hV2'
    rw [hEqA]; exact (layer2 prog).refl _
  have hSndMidEq : (layer2 prog).EqT (sv1.sndTy (sv1.toPair x1.down).1)
      (sv2.sndTy (sv2.toPair x2.down).1) :=
    (layer2 prog).trans _ _ _ ((layer2 prog).symm _ _ hSnd1Eq)
      ((layer2 prog).trans _ _ _ (hCodEq _ _ hFstRes) hSnd2Eq)
  exact (layer2 prog).transV _ _ _
    ((layer2 prog).trans _ _ _ hSnd1Eq hSndMidEq) ((layer2 prog).symm _ _
      hSnd2Eq) _ _ _
    ((layer2 prog).transV _ _ _ hSnd1Eq hSndMidEq _ _ _ hV1Snd hMidSnd)
    (((layer2 prog).symmV _ _ hSnd2Eq _ _).mp hV2Snd)

public theorem SortedCode.mkLift_valEq_down {prog : CProgram} {sA1 sO1 sA2 sO2 :
    TySort}
    {d1 d2 : Nat} {A1 : SortedCode prog sA1} {A2 : SortedCode prog sA2}
    {h1 : TySort.liftSort d1 sA1 = some sO1} {h2 : TySort.liftSort d2 sA2 = some
      sO2}
    {x1 : SemVal (SemTy.ofSorted (SortedCode.mkLift d1 A1 h1))}
    {x2 : SemVal (SemTy.ofSorted (SortedCode.mkLift d2 A2 h2))}
    (hEq : SemTyEquiv (SemTy.ofSorted (SortedCode.mkLift d1 A1 h1))
      (SemTy.ofSorted (SortedCode.mkLift d2 A2 h2)))
    (hX : SemValEquiv (SemTy.ofSorted (SortedCode.mkLift d1 A1 h1))
      (SemTy.ofSorted (SortedCode.mkLift d2 A2 h2)) x1 x2) :
    SemValEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2)
      (SortedCode.mkLift_down x1) (SortedCode.mkLift_down x2) := by
  obtain ⟨lv1, hL1, hIn1⟩ := SortedCode.mkLift_asLift d1 A1 h1
  obtain ⟨lv2, hL2, hIn2⟩ := SortedCode.mkLift_asLift d2 A2 h2
  have hInEq := SortedCode.mkLift_equiv_inv hEq
  have hMid :=
    ((layer2 prog).valEq_lift_lift lv1 lv2 hL1 hL2 x1.down x2.down).mp hX
  have hV1 := SortedCode.mkLift_down_view d1 A1 h1 lv1 hL1 hIn1 x1
  have hV2 := SortedCode.mkLift_down_view d2 A2 h2 lv2 hL2 hIn2 x2
  have h1Eq : (layer2 prog).EqT A1.toCode lv1.inner := by
    rw [hIn1]; exact (layer2 prog).refl _
  have h2Eq : (layer2 prog).EqT A2.toCode lv2.inner := by
    rw [hIn2]; exact (layer2 prog).refl _
  have hMidEq : (layer2 prog).EqT lv1.inner lv2.inner := by
    rw [hIn1, hIn2]; exact hInEq
  exact (layer2 prog).transV _ _ _
    ((layer2 prog).trans _ _ _ h1Eq hMidEq) ((layer2 prog).symm _ _ h2Eq) _ _ _
    ((layer2 prog).transV _ _ _ h1Eq hMidEq _ _ _ hV1 hMid)
    (((layer2 prog).symmV _ _ h2Eq _ _).mp hV2)

-- Base-type semantic equivalence and non-Prop classification helpers.
@[expose] public def IsPropTy {prog : CProgram} (T : SemTy prog) : Prop :=
  ∃ p : SemProp, SemTyEquiv T (SemTy.prop p)

public theorem IsPropTy.of_equiv {prog : CProgram} {T1 T2 : SemTy prog}
    (hEq : SemTyEquiv T1 T2) (h : IsPropTy T1) : IsPropTy T2 :=
  let ⟨p, hp⟩ := h
  ⟨p, SemTyEquiv.trans (SemTyEquiv.symm hEq) hp⟩

public theorem IsPropTy.subsingleton {prog : CProgram} {T : SemTy prog}
    (h : IsPropTy T) (x1 x2 : SemVal T) : x1 = x2 :=
  let ⟨_, hp⟩ := h
  SemTyEquiv.subsingleton_of_prop (SemTyEquiv.symm hp) x1 x2

public theorem IsPropTy.code_iff {prog : CProgram} (c : Layer2Code prog) :
    IsPropTy (SemTy.code c) ↔ ((layer2 prog).asProp c).isSome := by
  constructor
  · rintro ⟨p, hEq⟩
    obtain ⟨pv, hP⟩ : ∃ pv,
      (layer2 prog).asProp (SortedCode.prop p).toCode = some pv :=
      ⟨_, rfl⟩
    have hIff := ((layer2 prog).eq_prop_iff pv hP).mp (SemTyEquiv.symm hEq)
    cases hC : (layer2 prog).asProp c with
    | none => rw [hC] at hIff; exact False.elim hIff
    | some _ => rfl
  · intro hSome
    cases hC : (layer2 prog).asProp c with
    | none => rw [hC] at hSome; cases hSome
    | some pv =>
      refine ⟨pv.prop, ((layer2 prog).eq_prop_iff pv hC).mpr ?_⟩
      change (pv.prop.holds ↔ pv.prop.holds) ∧ ∀ x, pv.prop.valRel x ↔
        pv.prop.valRel x
      exact ⟨Iff.rfl, fun _ => Iff.rfl⟩

public theorem IsPropTy.valEq {prog : CProgram} {T1 T2 : SemTy prog}
    (hP : IsPropTy T1) (hEq : SemTyEquiv T1 T2)
    (x1 : SemVal T1) (x2 : SemVal T2) : SemValEquiv T1 T2 x1 x2 := by
  obtain ⟨p, hp⟩ := hP
  have hp2 : SemTyEquiv T2 (SemTy.prop p) :=
    SemTyEquiv.trans (SemTyEquiv.symm hEq) hp
  have h1 := hp.transport_spec x1
  have h2 := hp2.transport_spec x2
  have hEqP : hp.transport x1 = hp2.transport x2 := by
    rcases hp.transport x1 with ⟨⟨⟨⟨_⟩⟩⟩⟩
    rcases hp2.transport x2 with ⟨⟨⟨⟨_⟩⟩⟩⟩
    rfl
  rw [hEqP] at h1
  exact SemValEquiv.trans hp (SemTyEquiv.symm hp2) h1 (SemValEquiv.symm hp2 h2)

public theorem SemTyEquiv.not_prop_of_ne_tag {prog : CProgram}
    {c : Layer2Code prog} (hTag : (layer2 prog).viewTag c ≠ 1) :
    ¬ IsPropTy (SemTy.code c) := by
  rw [IsPropTy.code_iff]
  rw [(layer2 prog).asProp_none_of_ne hTag]
  intro h; cases h

public theorem not_isPropTy_int {prog : CProgram} (ty : IntType) :
    ¬ IsPropTy (SemTy.int (prog := prog) ty) :=
  SemTyEquiv.not_prop_of_ne_tag (by intro h; cases h)

public theorem not_isPropTy_bool {prog : CProgram} : ¬ IsPropTy (SemTy.bool
    (prog := prog)) :=
  SemTyEquiv.not_prop_of_ne_tag (by intro h; cases h)

public theorem not_isPropTy_unit {prog : CProgram} : ¬ IsPropTy (SemTy.unit
    (prog := prog)) :=
  SemTyEquiv.not_prop_of_ne_tag (by intro h; cases h)

public theorem not_isPropTy_never {prog : CProgram} : ¬ IsPropTy (SemTy.never
    (prog := prog)) :=
  SemTyEquiv.not_prop_of_ne_tag (by intro h; cases h)

public theorem not_isPropTy_sortTy {prog : CProgram} (s : TySort) :
    ¬ IsPropTy (SemTy.sortTy (prog := prog) s) := by
  cases s with
  | prop => exact SemTyEquiv.not_prop_of_ne_tag (by intro h; cases h)
  | s0 => exact SemTyEquiv.not_prop_of_ne_tag (by intro h; cases h)
  | s1 => exact SemTyEquiv.not_prop_of_ne_tag (by intro h; cases h)
  | s2 => rintro ⟨_, hEq⟩; exact hEq

public theorem not_isPropTy_sigma {prog : CProgram} {m1 m2 : Mult} {sA sB :
    TySort}
    (A : SortedCode prog sA) (hA : sA ≠ .prop)
    (B : SemVal (SemTy.ofSorted A) → SortedCode prog sB) :
    ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B)) := by
  obtain ⟨sv, hSig, _⟩ := SortedCode.mkSigma_asSigma m1 m2 A hA B
  have hTag := (layer2 prog).tag_sigma sv hSig
  exact SemTyEquiv.not_prop_of_ne_tag (by omega)

public theorem not_isPropTy_lift {prog : CProgram} {sA sO : TySort}
    (d : Nat) (A : SortedCode prog sA) (h : TySort.liftSort d sA = some sO) :
    ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkLift d A h)) := by
  obtain ⟨lv, hL, _⟩ := SortedCode.mkLift_asLift d A h
  have hTag := (layer2 prog).tag_lift lv hL
  exact SemTyEquiv.not_prop_of_ne_tag (by omega)

public theorem not_isPropTy_pi {prog : CProgram} {sA sB : TySort}
    (A : SortedCode prog sA)
    (B : SemVal (SemTy.ofSorted A) → SortedCode prog sB)
    (a : SemVal (SemTy.ofSorted A))
    (hNotB : ¬ IsPropTy (SemTy.ofSorted (B a))) :
    ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkPi A B)) := by
  have hNotAll : ¬ ∀ x, ((layer2 prog).asProp (B x).toCode).isSome :=
    fun hAll =>
    hNotB ((IsPropTy.code_iff (B a).toCode).mpr (hAll a))
  obtain ⟨pv, hPi, _⟩ := SortedCode.mkPi_asPi A B hNotAll
  have hTag := (layer2 prog).tag_pi pv hPi
  exact SemTyEquiv.not_prop_of_ne_tag (by omega)

public theorem SortedCode.mkPi_notAll_of_notProp {prog : CProgram} {sA sB :
    TySort}
    {A : SortedCode prog sA} {B : SemVal (SemTy.ofSorted A) →
      SortedCode prog sB}
    (hNot : ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkPi A B))) :
    ¬ ∀ a, ((layer2 prog).asProp (B a).toCode).isSome := fun hAll => by
  obtain ⟨pv, hP, _⟩ := SortedCode.mkPi_asProp A B hAll
  exact hNot ((IsPropTy.code_iff _).mpr (by rw [hP]; rfl))

public theorem SortedCode.mkPi_equiv_inv {prog : CProgram} {sA1 sB1 sA2 sB2 :
    TySort}
    {A1 : SortedCode prog sA1} {A2 : SortedCode prog sA2}
    {B1 : SemVal (SemTy.ofSorted A1) → SortedCode prog sB1}
    {B2 : SemVal (SemTy.ofSorted A2) → SortedCode prog sB2}
    (hNot1 : ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkPi A1 B1)))
    (hEq : SemTyEquiv (SemTy.ofSorted (SortedCode.mkPi A1 B1))
      (SemTy.ofSorted (SortedCode.mkPi A2 B2))) :
    SemTyEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2) ∧
      ∀ a1 a2, SemValEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2) a1 a2 →
        SemTyEquiv (SemTy.ofSorted (B1 a1)) (SemTy.ofSorted (B2 a2)) :=
  SortedCode.mkPi_equiv_inv_notAll (SortedCode.mkPi_notAll_of_notProp hNot1) hEq

public theorem SortedCode.mkPi_valEq_app {prog : CProgram} {sA1 sB1 sA2 sB2 :
    TySort}
    {A1 : SortedCode prog sA1} {A2 : SortedCode prog sA2}
    {B1 : SemVal (SemTy.ofSorted A1) → SortedCode prog sB1}
    {B2 : SemVal (SemTy.ofSorted A2) → SortedCode prog sB2}
    {f1 : SemVal (SemTy.ofSorted (SortedCode.mkPi A1 B1))}
    {f2 : SemVal (SemTy.ofSorted (SortedCode.mkPi A2 B2))}
    (hNot1 : ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkPi A1 B1)))
    (hEq : SemTyEquiv (SemTy.ofSorted (SortedCode.mkPi A1 B1))
      (SemTy.ofSorted (SortedCode.mkPi A2 B2)))
    (hF : SemValEquiv (SemTy.ofSorted (SortedCode.mkPi A1 B1))
      (SemTy.ofSorted (SortedCode.mkPi A2 B2)) f1 f2)
    {a1 : SemVal (SemTy.ofSorted A1)} {a2 : SemVal (SemTy.ofSorted A2)}
    (hA : SemValEquiv (SemTy.ofSorted A1) (SemTy.ofSorted A2) a1 a2) :
    SemValEquiv (SemTy.ofSorted (B1 a1)) (SemTy.ofSorted (B2 a2))
      (SortedCode.mkPi_app f1 a1) (SortedCode.mkPi_app f2 a2) :=
  SortedCode.mkPi_valEq_app_notAll (SortedCode.mkPi_notAll_of_notProp hNot1) hEq
    hF hA

public theorem SemVal.mkInt_unInt {prog : CProgram} {ty : IntType}
    (x : SemVal (SemTy.int (prog := prog) ty)) : SemVal.mkInt x.unInt = x := by
  rcases x with ⟨⟨⟨w⟩⟩⟩; rfl

public theorem SemVal.mkBool_unBool {prog : CProgram}
    (x : SemVal (SemTy.bool (prog := prog))) : SemVal.mkBool x.unBool = x := by
  rcases x with ⟨⟨⟨b⟩⟩⟩; rfl

public theorem SemVal.eq_mkUnit {prog : CProgram}
    (x : SemVal (SemTy.unit (prog := prog))) : x = SemVal.mkUnit := by
  rcases x with ⟨⟨⟨⟨⟩⟩⟩⟩; rfl


end

end Proof.Core
