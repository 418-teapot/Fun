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

public abbrev DefTable (prog : CProgram) : Type 3 :=
  Nat → Option (SemEntry prog)

@[expose] public def DefTableExtends {prog : CProgram} (Δ1 Δ2 : DefTable prog) :
    Prop :=
  ∀ id e, Δ1 id = some e → Δ2 id = some e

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

@[expose] public def semEnvCvals {prog : CProgram} (sEnv : List (SemEntry
    prog)) : List CVal :=
  sEnv.map (fun e => e.cval)

@[expose] public def semAssignCvals {prog : CProgram} (ρ : Nat →
    SemEntry prog) : Nat → CVal :=
  fun l => (ρ l).cval

@[expose] public def sortedInt (prog : CProgram) (ty : IntType) :
    SortedCode prog .s0 :=
  .s0 ⟨SemType.int ty, .int ty⟩

@[expose] public def sortedUnit (prog : CProgram) : SortedCode prog .s0 :=
  .s0 ⟨SemType.unit, .unit⟩

@[expose] public def sortedBool (prog : CProgram) : SortedCode prog .s0 :=
  .s0 ⟨SemType.bool, .bool⟩

@[expose] public def sortedNever (prog : CProgram) : SortedCode prog .s0 :=
  .s0 ⟨SemType.never, .never⟩

@[expose] public def sortedPropTy (prog : CProgram) : SortedCode prog .s1 :=
  .s1 ⟨SemType.prop, .atom (ULift.up false)⟩

@[expose] public def sortedSpace0 (prog : CProgram) : SortedCode prog .s1 :=
  .s1 ⟨SemType.space0 prog, .atom (ULift.up true)⟩

@[expose] public def sortedSpace1 (prog : CProgram) : SortedCode prog .s2 :=
  .s2 ⟨SemType.space1 prog, .atom (ULift.up ())⟩

/-- Raw typed semantic big-step evaluation (without leading casts). -/
public inductive SEvalRaw (prog : CProgram) (Δ : DefTable prog) :
    List (SemEntry prog) → Term → (T : SemTy prog) → SemVal T → CVal →
      Prop where
  | space0 (sEnv : List (SemEntry prog)) :
      SEvalRaw prog Δ sEnv (.space 0) (SemTy.sortTy .s1) (sortedSpace0
        prog).pack (.space 0)
  | space1 (sEnv : List (SemEntry prog)) :
      SEvalRaw prog Δ sEnv (.space 1) (SemTy.sortTy .s2) (sortedSpace1
        prog).pack (.space 1)
  | prop (sEnv : List (SemEntry prog)) :
      SEvalRaw prog Δ sEnv .prop (SemTy.sortTy .s1) (sortedPropTy
        prog).pack .prop
  | intTy (sEnv : List (SemEntry prog)) (ty : IntType) :
      SEvalRaw prog Δ sEnv (.intTy ty) (SemTy.sortTy .s0) (sortedInt prog
        ty).pack (.intTy ty)
  | unitTy (sEnv : List (SemEntry prog)) :
      SEvalRaw prog Δ sEnv .unitTy (SemTy.sortTy .s0) (sortedUnit
        prog).pack .unitTy
  | boolTy (sEnv : List (SemEntry prog)) :
      SEvalRaw prog Δ sEnv .boolTy (SemTy.sortTy .s0) (sortedBool
        prog).pack .boolTy
  | neverTy (sEnv : List (SemEntry prog)) :
      SEvalRaw prog Δ sEnv .neverTy (SemTy.sortTy .s0) (sortedNever
        prog).pack .neverTy
  | unitLit (sEnv : List (SemEntry prog)) :
      SEvalRaw prog Δ sEnv .unitLit SemTy.unit SemVal.mkUnit .unit
  | boolLit (sEnv : List (SemEntry prog)) (b : Bool) :
      SEvalRaw prog Δ sEnv (.boolLit b) SemTy.bool (SemVal.mkBool b) (.bool b)
  | intLit (sEnv : List (SemEntry prog)) (v : IntVal) :
      SEvalRaw prog Δ sEnv (.intLit v) (SemTy.int v.ty) (SemVal.mkInt v.bits)
        (.intLit v)
  | trueIntro (sEnv : List (SemEntry prog)) :
      SEvalRaw prog Δ sEnv .trueIntro (SemTy.prop (SemProp.isTrue true))
        (SemVal.mkIsTrue rfl) .trueIntro
  | isTrue {sEnv : List (SemEntry prog)} {cond : Term} {b : Bool} {T0 : SemTy
      prog} {sv0 : SemVal T0} :
      SEvalRaw prog Δ sEnv cond T0 sv0 (.bool b) →
      SemTyEquiv T0 SemTy.bool →
        SemValEquiv T0 SemTy.bool sv0 (SemVal.mkBool b) →
      SEvalRaw prog Δ sEnv (.isTrue cond) (SemTy.sortTy .prop)
        (SortedCode.prop (SemProp.isTrue b)).pack (.isTrue (.bool b))
  | var {sEnv : List (SemEntry prog)} {ix : Nat} {e : SemEntry prog} :
      sEnv[ix]? = some e →
      SEvalRaw prog Δ sEnv (.var ix) e.ty e.sv e.cval
  | defRef {sEnv : List (SemEntry prog)} {id : Nat} {d : CDef} {e : SemEntry
      prog} :
      prog.defs[id]? = some d →
      d.piKind = .pure →
      Δ id = some e →
      CEval prog [] (wrapLams d.params.length d.body) e.cval →
      SEvalRaw prog Δ sEnv (.defRef id) e.ty e.sv e.cval
  | pi {sEnv : List (SemEntry prog)} {sA sB : TySort} {m : Mult} {dom cod :
      Term}
      {A : SortedCode prog sA} {B : SemVal (SemTy.ofSorted A) →
        SortedCode prog sB}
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
        SemValEquiv (Tc a cA hRel) (SemTy.sortTy sB) (svc a cA hRel) (B a).pack)
          →
      SEvalRaw prog Δ sEnv (.pi .pure m dom cod) (SemTy.sortTy (TySort.piSort sA
        sB))
        (SortedCode.mkPi A B).pack (.pi m cDom ⟨semEnvCvals sEnv, cod⟩)
  | lam {sEnv : List (SemEntry prog)} {sA sB : TySort}
      {A : SortedCode prog sA} {B : SemVal (SemTy.ofSorted A) →
        SortedCode prog sB}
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
      SEvalRaw prog Δ sEnv (.lam body) (SemTy.ofSorted (SortedCode.mkPi A B)) f
        (.lam ⟨semEnvCvals sEnv, body⟩)
  | app {sEnv : List (SemEntry prog)} {sA sB : TySort}
      {A : SortedCode prog sA} {B : SemVal (SemTy.ofSorted A) →
        SortedCode prog sB}
      {fn arg : Term} {Tf Ta : SemTy prog} {f0 : SemVal Tf} {a0 : SemVal Ta}
      {f : SemVal (SemTy.ofSorted (SortedCode.mkPi A B))}
      {a : SemVal (SemTy.ofSorted A)} {cl : CClosure} {cA cRes : CVal} :
      SEvalRaw prog Δ sEnv fn Tf f0 (.lam cl) →
      SemTyEquiv Tf (SemTy.ofSorted (SortedCode.mkPi A B)) →
      SemValEquiv Tf (SemTy.ofSorted (SortedCode.mkPi A B)) f0 f →
      SEvalRaw prog Δ sEnv arg Ta a0 cA →
      SemTyEquiv Ta (SemTy.ofSorted A) →
      SemValEquiv Ta (SemTy.ofSorted A) a0 a →
      CEval prog (cA :: cl.env) cl.body cRes →
      SEvalRaw prog Δ sEnv (.app fn arg) (SemTy.ofSorted (B a))
        (SortedCode.mkPi_app f a) cRes
  | letIn {sEnv : List (SemEntry prog)} {m : Mult} {ty val body : Term}
      {Tv0 Tv Tb : SemTy prog} {sv0 : SemVal Tv0} {sv : SemVal Tv} {sb : SemVal
        Tb} {cV cB : CVal}
      (hVal : SEvalRaw prog Δ sEnv val Tv0 sv0 cV)
      (hTvEq : SemTyEquiv Tv0 Tv) (hSvEq : SemValEquiv Tv0 Tv sv0 sv)
      (hRel : Tv.toSemType.valRel cV sv) :
      SEvalRaw prog Δ (⟨Tv, sv, cV, hRel⟩ :: sEnv) body Tb sb cB →
      SEvalRaw prog Δ sEnv (.letIn m ty val body) Tb sb cB
  | primBinInt {sEnv : List (SemEntry prog)} {op : CoreBinOp} {ty : IntType}
      {l r : Term} {lv rv res : BitVec ty.width.bits}
      {Tl Tr : SemTy prog} {sl : SemVal Tl} {sr : SemVal Tr} :
      evalPureCVal op ⟨ty, lv⟩ ⟨ty, rv⟩ = .intLit ⟨ty, res⟩ →
      SEvalRaw prog Δ sEnv l Tl sl (.intLit ⟨ty, lv⟩) →
      SemTyEquiv Tl (SemTy.int ty) →
        SemValEquiv Tl (SemTy.int ty) sl (SemVal.mkInt lv) →
      SEvalRaw prog Δ sEnv r Tr sr (.intLit ⟨ty, rv⟩) →
      SemTyEquiv Tr (SemTy.int ty) →
        SemValEquiv Tr (SemTy.int ty) sr (SemVal.mkInt rv) →
      SEvalRaw prog Δ sEnv (.primBin op ty l r) (SemTy.int ty)
        (SemVal.mkInt res) (.intLit ⟨ty, res⟩)
  | primBinCmp {sEnv : List (SemEntry prog)} {op : CoreBinOp} {ty : IntType}
      {l r : Term} {lv rv : BitVec ty.width.bits} {b : Bool}
      {Tl Tr : SemTy prog} {sl : SemVal Tl} {sr : SemVal Tr} :
      evalPureCVal op ⟨ty, lv⟩ ⟨ty, rv⟩ = .bool b →
      SEvalRaw prog Δ sEnv l Tl sl (.intLit ⟨ty, lv⟩) →
      SemTyEquiv Tl (SemTy.int ty) →
        SemValEquiv Tl (SemTy.int ty) sl (SemVal.mkInt lv) →
      SEvalRaw prog Δ sEnv r Tr sr (.intLit ⟨ty, rv⟩) →
      SemTyEquiv Tr (SemTy.int ty) →
        SemValEquiv Tr (SemTy.int ty) sr (SemVal.mkInt rv) →
      SEvalRaw prog Δ sEnv (.primBin op ty l r) SemTy.bool (SemVal.mkBool b)
        (.bool b)
  | divUnchecked {sEnv : List (SemEntry prog)} {op : CoreDivOp}
      {ty : IntType} {l r nz noOv : Term} {lv rv : BitVec ty.width.bits}
      {Tl Tr Tnz Tnov : SemTy prog}
      {sl : SemVal Tl} {sr : SemVal Tr} {snz : SemVal Tnz} {snov : SemVal Tnov}
      {nzSv : SemVal (SemTy.prop (SemProp.isTrue (!(IntVal.isZero ⟨ty, rv⟩))))}
      {novSv : SemVal (SemTy.prop (SemProp.isTrue
        (!IntVal.isDivOverflow ⟨ty, lv⟩ ⟨ty, rv⟩)))}
      {cNz cNov : CVal} :
      SEvalRaw prog Δ sEnv l Tl sl (.intLit ⟨ty, lv⟩) →
      SemTyEquiv Tl (SemTy.int ty) →
        SemValEquiv Tl (SemTy.int ty) sl (SemVal.mkInt lv) →
      SEvalRaw prog Δ sEnv r Tr sr (.intLit ⟨ty, rv⟩) →
      SemTyEquiv Tr (SemTy.int ty) →
        SemValEquiv Tr (SemTy.int ty) sr (SemVal.mkInt rv) →
      SEvalRaw prog Δ sEnv nz Tnz snz cNz →
      SemTyEquiv Tnz (SemTy.prop (SemProp.isTrue (!(IntVal.isZero ⟨ty, rv⟩)))) →
      SemValEquiv Tnz (SemTy.prop (SemProp.isTrue (!(IntVal.isZero ⟨ty, rv⟩))))
        snz nzSv →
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
  | sigma {sEnv : List (SemEntry prog)} {m1 m2 : Mult} {sA sB : TySort}
      {hA : sA ≠ .prop} {aTerm bTerm : Term}
      {A : SortedCode prog sA} {B : SemVal (SemTy.ofSorted A) →
        SortedCode prog sB}
      {cA : CVal} {Ta : SemTy prog} {sva : SemVal Ta}
      {Tb : (a : SemVal (SemTy.ofSorted A)) → (cArg : CVal) →
        (SemTy.ofSorted A).toSemType.valRel cArg a → SemTy prog}
      {svb : (a : SemVal (SemTy.ofSorted A)) → (cArg : CVal) →
        (hRel : (SemTy.ofSorted A).toSemType.valRel cArg a) →
          SemVal (Tb a cArg hRel)}
      {cB : (a : SemVal (SemTy.ofSorted A)) → (cArg : CVal) →
        (SemTy.ofSorted A).toSemType.valRel cArg a → CVal} :
      SEvalRaw prog Δ sEnv aTerm Ta sva cA →
      SemTyEquiv Ta (SemTy.sortTy sA) →
        SemValEquiv Ta (SemTy.sortTy sA) sva A.pack →
      (∀ (a : SemVal (SemTy.ofSorted A)) (cArg : CVal)
          (hRel : (SemTy.ofSorted A).toSemType.valRel cArg a),
        SEvalRaw prog Δ (⟨SemTy.ofSorted A, a, cArg, hRel⟩ :: sEnv)
          bTerm (Tb a cArg hRel) (svb a cArg hRel) (cB a cArg hRel)) →
      (∀ (a : SemVal (SemTy.ofSorted A)) (cArg : CVal)
          (hRel : (SemTy.ofSorted A).toSemType.valRel cArg a),
        SemTyEquiv (Tb a cArg hRel) (SemTy.sortTy sB)) →
      (∀ (a : SemVal (SemTy.ofSorted A)) (cArg : CVal)
          (hRel : (SemTy.ofSorted A).toSemType.valRel cArg a),
        SemValEquiv (Tb a cArg hRel) (SemTy.sortTy sB) (svb a cArg hRel) (B
          a).pack) →
      SEvalRaw prog Δ sEnv (.sigma m1 m2 aTerm bTerm) (SemTy.sortTy
        (TySort.sigmaSort sA sB))
        (SortedCode.mkSigma m1 m2 A hA B).pack (.sigma m1 m2 cA ⟨semEnvCvals
          sEnv, bTerm⟩)
  | pair {sEnv : List (SemEntry prog)} {m1 m2 : Mult} {sA sB : TySort}
      {hA : sA ≠ .prop} {aTerm bTerm : Term}
      {A : SortedCode prog sA} {B : SemVal (SemTy.ofSorted A) →
        SortedCode prog sB}
      {Ta Tb : SemTy prog} {a0 : SemVal Ta} {b0 : SemVal Tb}
      {a : SemVal (SemTy.ofSorted A)} {b : SemVal (SemTy.ofSorted (B a))} {cA
        cB : CVal} :
      SEvalRaw prog Δ sEnv aTerm Ta a0 cA →
      SemTyEquiv Ta (SemTy.ofSorted A) →
        SemValEquiv Ta (SemTy.ofSorted A) a0 a →
      SEvalRaw prog Δ sEnv bTerm Tb b0 cB →
      SemTyEquiv Tb (SemTy.ofSorted (B a)) →
        SemValEquiv Tb (SemTy.ofSorted (B a)) b0 b →
      SEvalRaw prog Δ sEnv (.pair m1 m2 aTerm bTerm)
        (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B))
        (SortedCode.mkSigma_pair (m1 := m1) (m2 := m2) (hA := hA) a b)
        (.pair m1 m2 cA cB)
  | fst {sEnv : List (SemEntry prog)} {m1 m2 : Mult} {sA sB : TySort}
      {hA : sA ≠ .prop} {pTerm : Term} {Tp : SemTy prog} {p0 : SemVal Tp}
      {A : SortedCode prog sA} {B : SemVal (SemTy.ofSorted A) →
        SortedCode prog sB}
      {p : SemVal (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B))} {cA cB :
        CVal} :
      SEvalRaw prog Δ sEnv pTerm Tp p0 (.pair m1 m2 cA cB) →
      SemTyEquiv Tp (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B)) →
      SemValEquiv Tp (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B)) p0 p →
      SEvalRaw prog Δ sEnv (.fst m1 m2 pTerm) (SemTy.ofSorted A)
        (SortedCode.mkSigma_toPair p).1 cA
  | snd {sEnv : List (SemEntry prog)} {m1 m2 : Mult} {sA sB : TySort}
      {hA : sA ≠ .prop} {pTerm : Term} {Tp : SemTy prog} {p0 : SemVal Tp}
      {A : SortedCode prog sA} {B : SemVal (SemTy.ofSorted A) →
        SortedCode prog sB}
      {p : SemVal (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B))} {cA cB :
        CVal} :
      SEvalRaw prog Δ sEnv pTerm Tp p0 (.pair m1 m2 cA cB) →
      SemTyEquiv Tp (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B)) →
      SemValEquiv Tp (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B)) p0 p →
      SEvalRaw prog Δ sEnv (.snd m1 m2 pTerm) (SemTy.ofSorted (B
        (SortedCode.mkSigma_toPair p).1))
        (SortedCode.mkSigma_toPair p).2 cB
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
      SEvalRaw prog Δ sEnv (.lift vTerm) (SemTy.ofSorted (SortedCode.mkLift
        delta A hLift))
        (SortedCode.mkLift_up delta hLift a) (.lift cA)
  | lower {sEnv : List (SemEntry prog)} {sA sO : TySort} {delta : Nat}
      {vTerm : Term} {Tv : SemTy prog} {v0 : SemVal Tv}
      {A : SortedCode prog sA} {hLift : TySort.liftSort delta sA = some sO}
      {x : SemVal (SemTy.ofSorted (SortedCode.mkLift delta A hLift))} {cA :
        CVal} :
      SEvalRaw prog Δ sEnv vTerm Tv v0 (.lift cA) →
      SemTyEquiv Tv (SemTy.ofSorted (SortedCode.mkLift delta A hLift)) →
      SemValEquiv Tv (SemTy.ofSorted (SortedCode.mkLift delta A hLift)) v0 x →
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
        SemValEquiv (Tm u cU hRel) (SemTy.sortTy sM) (svm u cU hRel) (M u).pack)
          →
      SEvalRaw prog Δ sEnv scrut Ts s0 .unit →
      SemTyEquiv Ts SemTy.unit →
      SEvalRaw prog Δ sEnv body Tb b0 cB →
      SemTyEquiv Tb (SemTy.ofSorted (M SemVal.mkUnit)) →
      SemValEquiv Tb (SemTy.ofSorted (M SemVal.mkUnit)) b0 sv →
      SEvalRaw prog Δ sEnv (.unitRec motive scrut body) (SemTy.ofSorted (M
        SemVal.mkUnit)) sv cB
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
        SemValEquiv (Tm b cB hRel) (SemTy.sortTy sM) (svm b cB hRel) (M b).pack)
          →
      SEvalRaw prog Δ sEnv scrut Ts s0 (.bool true) →
      SemTyEquiv Ts SemTy.bool →
        SemValEquiv Ts SemTy.bool s0 (SemVal.mkBool true) →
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
        SemValEquiv (Tm b cB hRel) (SemTy.sortTy sM) (svm b cB hRel) (M b).pack)
          →
      SEvalRaw prog Δ sEnv scrut Ts s0 (.bool false) →
      SemTyEquiv Ts SemTy.bool →
        SemValEquiv Ts SemTy.bool s0 (SemVal.mkBool false) →
      SEvalRaw prog Δ (⟨SemTy.prop (SemProp.isTrue true),
        SemVal.mkIsTrue rfl, .trueIntro, trivial⟩ :: sEnv)
        eBr Te e0 cE →
      SemTyEquiv Te (SemTy.ofSorted (M (SemVal.mkBool false))) →
      SemValEquiv Te (SemTy.ofSorted (M (SemVal.mkBool false))) e0 sv →
      SEvalRaw prog Δ sEnv (.boolRec motive scrut tBr eBr)
        (SemTy.ofSorted (M (SemVal.mkBool false))) sv cE
  | ann {sEnv : List (SemEntry prog)} {t ty : Term} {T : SemTy prog} {sv :
      SemVal T} {c : CVal} :
      SEvalRaw prog Δ sEnv t T sv c →
      SEvalRaw prog Δ sEnv (.ann t ty) T sv c

/-- Typed semantic big-step evaluation (wrapping `SEvalRaw` with one cast). -/
@[expose] public def SEval (prog : CProgram) (Δ : DefTable prog)
    (sEnv : List (SemEntry prog)) (t : Term) (T : SemTy prog) (sv : SemVal T)
      (c : CVal) : Prop :=
  ∃ (T0 : SemTy prog) (sv0 : SemVal T0),
    SEvalRaw prog Δ sEnv t T0 sv0 c ∧ SemTyEquiv T0 T ∧ SemValEquiv T0 T sv0 sv

public theorem SEval.ofRaw {prog : CProgram} {Δ : DefTable prog}
    {sEnv : List (SemEntry prog)} {t : Term} {T : SemTy prog} {sv : SemVal T}
      {c : CVal}
    (h : SEvalRaw prog Δ sEnv t T sv c) : SEval prog Δ sEnv t T sv c :=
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

public theorem SEvalRaw.toCEval {prog : CProgram} {Δ : DefTable prog}
    {sEnv : List (SemEntry prog)} {t : Term} {T : SemTy prog} {sv : SemVal T}
      {c : CVal}
    (h : SEvalRaw prog Δ sEnv t T sv c) :
    CEval prog (semEnvCvals sEnv) t c := by
  induction h with
  | space0 => exact .space _ 0
  | space1 => exact .space _ 1
  | prop => exact .prop _
  | intTy _ ty => exact .intTy _ ty
  | unitTy => exact .unitTy _
  | boolTy => exact .boolTy _
  | neverTy => exact .neverTy _
  | unitLit => exact .unitLit _
  | boolLit _ b => exact .boolLit _ b
  | intLit _ v => exact .intLit _ v
  | trueIntro => exact .trueIntro _
  | isTrue _ _ _ ih => exact .isTrue ih
  | var hGet => exact .var (by simp [semEnvCvals, hGet])
  | defRef hDef hPure _ hBody => exact .defRef hDef hPure hBody
  | pi _ _ _ _ _ _ ihDom _ => exact .pi ihDom
  | lam => exact .lam _ _
  | app _ _ _ _ _ _ hBody ihFn ihArg => exact .app ihFn ihArg hBody
  | letIn _ _ _ _ _ ihV ihB => exact .letIn ihV ihB
  | @primBinInt _ op ty _ _ lv rv _ _ _ _ _ hOp _ _ _ _ _ _ ihL ihR =>
    have hP := CEval.primBin (op := op) (ty := ty) rfl rfl ihL ihR
    rw [hOp] at hP; exact hP
  | @primBinCmp _ op ty _ _ lv rv _ _ _ _ _ hOp _ _ _ _ _ _ ihL ihR =>
    have hP := CEval.primBin (op := op) (ty := ty) rfl rfl ihL ihR
    rw [hOp] at hP; exact hP
  | @divUnchecked _ op ty _ _ _ _ lv rv _ _ _ _ _ _ _ _ _ _ _ _ hL _ _ hR _ _
      _ _ _ _ _ _ hZ hOv ihL ihR _ _ =>
    exact .divUnchecked rfl rfl hZ hOv (evalCoreDivOp_eq_some op lv rv) ihL ihR
  | sigma _ _ _ _ _ _ ihA _ => exact .sigma ihA
  | pair _ _ _ _ _ _ ihA ihB => exact .pair ihA ihB
  | fst _ _ _ ihP => exact .fst ihP
  | snd _ _ _ ihP => exact .snd ihP
  | liftTy _ _ _ ihT => exact .liftTy ihT
  | lift _ _ _ ihV => exact .lift ihV
  | lower _ _ _ ihV => exact .lower ihV
  | unitRec _ _ _ _ _ _ _ _ _ ihS ihB => exact .unitRec ihS ihB
  | boolRecTrue _ _ _ _ _ _ _ _ _ _ ihS ihT => exact .boolRecTrue ihS ihT
  | boolRecFalse _ _ _ _ _ _ _ _ _ _ ihS ihE => exact .boolRecFalse ihS ihE
  | ann _ ih => exact .ann ih

public theorem SEval.toCEval {prog : CProgram} {Δ : DefTable prog}
    {sEnv : List (SemEntry prog)} {t : Term} {T : SemTy prog} {sv : SemVal T}
      {c : CVal}
    (h : SEval prog Δ sEnv t T sv c) :
    CEval prog (semEnvCvals sEnv) t c := by
  obtain ⟨_, _, hRaw, _, _⟩ := h; exact hRaw.toCEval

public theorem sortTy_valRel_true {prog : CProgram} (s : TySort) (c : CVal)
    (q : SemVal (SemTy.sortTy (prog := prog) s)) :
    (SemTy.sortTy s).toSemType.valRel c q := by
  cases s <;> trivial

public theorem SEvalRaw.toRel {prog : CProgram} {Δ : DefTable prog}
    {sEnv : List (SemEntry prog)} {t : Term} {T : SemTy prog} {sv : SemVal T}
      {c : CVal}
    (h : SEvalRaw prog Δ sEnv t T sv c) :
    T.toSemType.valRel c sv := by
  induction h with
  | space0 | space1 | prop | intTy | unitTy | boolTy | neverTy | trueIntro
      | isTrue => trivial
  | unitLit | boolLit | intLit => rfl
  | @var _ _ e _ => exact e.rel
  | @defRef _ _ _ e _ _ _ _ => exact e.rel
  | pi | sigma | liftTy => exact sortTy_valRel_true _ _ _
  | @lam sEnv sA sB A B body f Tb svb cRes hBody hTb hVb ihBody =>
    refine (SortedCode.mkPi_valRel _ f).mpr ⟨⟨semEnvCvals sEnv, body⟩, rfl,
      fun a cA hRel => ?_⟩
    rw [CClosure.env_mk, CClosure.body_mk]
    exact ⟨cRes a cA hRel, (hBody a cA hRel).toCEval,
      (SemValEquiv.valRelIff (hTb a cA hRel) (hVb a cA hRel) _).mp (ihBody a cA
        hRel)⟩
  | @app _ _ _ A B _ _ _ _ _ _ f a cl cA cRes _ hTf hVf _ hTa hVa hBody ihFn
      ihArg =>
    have hRelFn := (SemValEquiv.valRelIff hTf hVf _).mp ihFn
    have hRelA := (SemValEquiv.valRelIff hTa hVa _).mp ihArg
    obtain ⟨cl', hClEq, hCl⟩ := (SortedCode.mkPi_valRel _ f).mp hRelFn
    cases hClEq
    obtain ⟨cRes', hEv', hRel'⟩ := hCl a cA hRelA
    have hEq := CEval_det hBody hEv'
    subst hEq; exact hRel'
  | letIn _ _ _ _ _ _ ihB => exact ihB
  | primBinInt | primBinCmp | divUnchecked => rfl
  | @pair _ m1 m2 _ _ hA _ _ A B _ _ _ _ a b cA cB _ hTa hVa _ hTb hVb ihA
      ihB =>
    refine (SortedCode.mkSigma_valRel _ _).mpr ?_
    rw [SortedCode.mkSigma_toPair_pair (m1 := m1) (m2 := m2) (hA := hA) a b]
    exact ⟨cA, cB, rfl, (SemValEquiv.valRelIff hTa hVa _).mp ihA,
      (SemValEquiv.valRelIff hTb hVb _).mp ihB⟩
  | @fst _ m1 m2 _ _ hA _ _ _ A B p cA cB _ hTp hVp ihP =>
    have hRelP := (SemValEquiv.valRelIff hTp hVp _).mp ihP
    obtain ⟨ca', cb', hEq, hRelA, _⟩ := (SortedCode.mkSigma_valRel _ p).mp hRelP
    cases hEq; exact hRelA
  | @snd _ m1 m2 _ _ hA _ _ _ A B p cA cB _ hTp hVp ihP =>
    have hRelP := (SemValEquiv.valRelIff hTp hVp _).mp ihP
    obtain ⟨ca', cb', hEq, _, hRelB⟩ := (SortedCode.mkSigma_valRel _ p).mp hRelP
    cases hEq; exact hRelB
  | @lift _ _ _ delta _ _ _ A hLift a cA _ hTv hVv ihV =>
    refine (SortedCode.mkLift_valRel _ _).mpr ?_
    rw [SortedCode.mkLift_down_up delta hLift a]
    exact ⟨cA, rfl, (SemValEquiv.valRelIff hTv hVv _).mp ihV⟩
  | @lower _ _ _ delta _ _ _ A hLift x cA _ hTv hVv ihV =>
    have hRelX := (SemValEquiv.valRelIff hTv hVv _).mp ihV
    obtain ⟨inner, hEq, hRelIn⟩ := (SortedCode.mkLift_valRel _ x).mp hRelX
    cases hEq; exact hRelIn
  | unitRec _ _ _ _ _ _ hTb hVb _ _ ihB =>
      exact (SemValEquiv.valRelIff hTb hVb _).mp ihB
  | boolRecTrue _ _ _ _ _ _ _ hTt hVt _ _ ihT =>
      exact (SemValEquiv.valRelIff hTt hVt _).mp ihT
  | boolRecFalse _ _ _ _ _ _ _ hTe hVe _ _ ihE =>
      exact (SemValEquiv.valRelIff hTe hVe _).mp ihE
  | ann _ ih => exact ih

public theorem SEval.toRel {prog : CProgram} {Δ : DefTable prog}
    {sEnv : List (SemEntry prog)} {t : Term} {T : SemTy prog} {sv : SemVal T}
      {c : CVal}
    (h : SEval prog Δ sEnv t T sv c) :
    T.toSemType.valRel c sv := by
  obtain ⟨_, _, hRaw, hT, hV⟩ := h
  exact (SemValEquiv.valRelIff hT hV _).mp hRaw.toRel

public theorem SEvalRaw.mono {prog : CProgram} {Δ1 Δ2 : DefTable prog}
    (hExt : DefTableExtends Δ1 Δ2)
    {sEnv : List (SemEntry prog)} {t : Term} {T : SemTy prog} {sv : SemVal T}
      {c : CVal}
    (h : SEvalRaw prog Δ1 sEnv t T sv c) :
    SEvalRaw prog Δ2 sEnv t T sv c := by
  induction h with
  | space0 => exact .space0 _
  | space1 => exact .space1 _
  | prop => exact .prop _
  | intTy _ ty => exact .intTy _ ty
  | unitTy => exact .unitTy _
  | boolTy => exact .boolTy _
  | neverTy => exact .neverTy _
  | unitLit => exact .unitLit _
  | boolLit _ b => exact .boolLit _ b
  | intLit _ v => exact .intLit _ v
  | trueIntro => exact .trueIntro _
  | isTrue _ hT hV ih => exact .isTrue ih hT hV
  | var hGet => exact .var hGet
  | defRef hDef hPure hDelta hBody =>
      exact .defRef hDef hPure (hExt _ _ hDelta) hBody
  | pi _ hT hV _ hTc hVc ihDom ihCod => exact .pi ihDom hT hV ihCod hTc hVc
  | lam _ hTb hVb ihBody => exact .lam ihBody hTb hVb
  | app _ hTf hVf _ hTa hVa hBody ihFn ihArg =>
    exact .app ihFn hTf hVf ihArg hTa hVa hBody
  | letIn _ hT hV hRel _ ihV ihB => exact .letIn ihV hT hV hRel ihB
  | primBinInt hOp _ hTl hVl _ hTr hVr ihL ihR =>
    exact .primBinInt hOp ihL hTl hVl ihR hTr hVr
  | primBinCmp hOp _ hTl hVl _ hTr hVr ihL ihR =>
    exact .primBinCmp hOp ihL hTl hVl ihR hTr hVr
  | divUnchecked _ hTl hVl _ hTr hVr _ hTnz hVnz _ hTnov hVnov hNz hNoOv
      ihL ihR ihNz ihNov =>
    exact .divUnchecked ihL hTl hVl ihR hTr hVr ihNz hTnz hVnz ihNov hTnov
      hVnov hNz hNoOv
  | sigma _ hT hV _ hTb hVb ihA ihB => exact .sigma ihA hT hV ihB hTb hVb
  | pair _ hTa hVa _ hTb hVb ihA ihB => exact .pair ihA hTa hVa ihB hTb hVb
  | fst _ hT hV ihP => exact .fst ihP hT hV
  | snd _ hT hV ihP => exact .snd ihP hT hV
  | liftTy _ hT hV ihT => exact .liftTy ihT hT hV
  | lift _ hT hV ihV => exact .lift ihV hT hV
  | lower _ hT hV ihV => exact .lower ihV hT hV
  | unitRec _ hTm hVm _ hTs _ hTb hVb ihM ihS ihB =>
    exact .unitRec ihM hTm hVm ihS hTs ihB hTb hVb
  | boolRecTrue _ hTm hVm _ hTs hVs _ hTt hVt ihM ihS ihT =>
    exact .boolRecTrue ihM hTm hVm ihS hTs hVs ihT hTt hVt
  | boolRecFalse _ hTm hVm _ hTs hVs _ hTe hVe ihM ihS ihE =>
    exact .boolRecFalse ihM hTm hVm ihS hTs hVs ihE hTe hVe
  | ann _ ih => exact .ann ih

public theorem SEval.mono {prog : CProgram} {Δ1 Δ2 : DefTable prog}
    (hExt : DefTableExtends Δ1 Δ2)
    {sEnv : List (SemEntry prog)} {t : Term} {T : SemTy prog} {sv : SemVal T}
      {c : CVal}
    (h : SEval prog Δ1 sEnv t T sv c) :
    SEval prog Δ2 sEnv t T sv c := by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := h
  exact ⟨T0, sv0, hRaw.mono hExt, hT, hV⟩

@[expose] public def DefTableValid (prog : CProgram) (Δ : DefTable prog) :
    Prop :=
  ∀ id e, Δ id = some e →
    ∃ d, prog.defs[id]? = some d ∧ d.piKind = .pure ∧
      SEval prog Δ [] (wrapLams d.params.length d.body) e.ty e.sv e.cval ∧
      (∃ s tySv tyC,
        SEval prog Δ [] (buildDefPi .pure d.params d.retTy) (SemTy.sortTy s)
          tySv tyC ∧
        SemTyEquiv (SemTy.ofSorted (SortedCode.unpack s tySv)) e.ty)

@[expose] public def DefTableCovers (prog : CProgram) (bound : Nat) (Δ :
    DefTable prog) : Prop :=
  ∀ id, id < bound → ∀ d, prog.defs[id]? = some d → d.piKind = .pure →
    ∃ e, Δ id = some e

/-! ## Typed NbE Semantic Values (`EvalValSem`, `EvalNeuSem`, `EvalTySem`) -/

mutual
  public inductive EvalValSemRaw (prog : CProgram) (Δ : DefTable prog)
      (lvl : Nat) (ρ : Nat → SemEntry prog) :
      Val → (T : SemTy prog) → SemVal T → CVal → Prop where
    | ofProp {v : Val} {p : SemProp} {c : CVal} {sv : SemVal (SemTy.prop p)} :
        (∀ lvl' ρ', lvl ≤ lvl' → (∀ l, l < lvl → ρ l = ρ' l) →
          EvalVal prog (semAssignCvals ρ') v c) →
        p.valRel c →
        EvalValSemRaw prog Δ lvl ρ v (SemTy.prop p) sv c
    | neu {n : Neutral} {T : SemTy prog} {sv : SemVal T} {c : CVal} :
        EvalNeuSem prog Δ lvl ρ n T sv c →
        EvalValSemRaw prog Δ lvl ρ (.neu n) T sv c
    | space0 :
        EvalValSemRaw prog Δ lvl ρ (.space 0) (SemTy.sortTy .s1) (sortedSpace0
          prog).pack (.space 0)
    | space1 :
        EvalValSemRaw prog Δ lvl ρ (.space 1) (SemTy.sortTy .s2) (sortedSpace1
          prog).pack (.space 1)
    | prop :
        EvalValSemRaw prog Δ lvl ρ .prop (SemTy.sortTy .s1) (sortedPropTy
          prog).pack .prop
    | intTy (ty : IntType) :
        EvalValSemRaw prog Δ lvl ρ (.intTy ty) (SemTy.sortTy .s0) (sortedInt
          prog ty).pack (.intTy ty)
    | unitTy :
        EvalValSemRaw prog Δ lvl ρ .unitTy (SemTy.sortTy .s0) (sortedUnit
          prog).pack .unitTy
    | boolTy :
        EvalValSemRaw prog Δ lvl ρ .boolTy (SemTy.sortTy .s0) (sortedBool
          prog).pack .boolTy
    | neverTy :
        EvalValSemRaw prog Δ lvl ρ .neverTy (SemTy.sortTy .s0) (sortedNever
          prog).pack .neverTy
    | unitLit :
        EvalValSemRaw prog Δ lvl ρ .unitLit SemTy.unit SemVal.mkUnit .unit
    | boolLit (b : Bool) :
        EvalValSemRaw prog Δ lvl ρ (.boolLit b) SemTy.bool (SemVal.mkBool b)
          (.bool b)
    | intLit (v : IntVal) :
        EvalValSemRaw prog Δ lvl ρ (.intLit v) (SemTy.int v.ty)
          (SemVal.mkInt v.bits) (.intLit v)
    | trueIntro :
        EvalValSemRaw prog Δ lvl ρ .trueIntro (SemTy.prop (SemProp.isTrue true))
          (SemVal.mkIsTrue rfl) .trueIntro
    | isTrue {condV : Val} {b : Bool} {Tc : SemTy prog} {sc : SemVal Tc} :
        EvalValSemRaw prog Δ lvl ρ condV Tc sc (.bool b) →
        SemTyEquiv Tc SemTy.bool →
          SemValEquiv Tc SemTy.bool sc (SemVal.mkBool b) →
        EvalValSemRaw prog Δ lvl ρ (.isTrue condV) (SemTy.sortTy .prop)
          (SortedCode.prop (SemProp.isTrue b)).pack (.isTrue (.bool b))
    | pi {sA sB : TySort} {m : Mult} {domV : Val} {clEnv : List Val} {codBody :
        Term}
        {sEnv : List (SemEntry prog)} {cDom : CVal} {Td : SemTy prog} {svd :
          SemVal Td}
        {A : SortedCode prog sA} {B : SemVal (SemTy.ofSorted A) →
          SortedCode prog sB}
        {cCod : (a : SemVal (SemTy.ofSorted A)) → (cA : CVal) →
          (SemTy.ofSorted A).toSemType.valRel cA a → CVal} :
        EvalValSemRaw prog Δ lvl ρ domV Td svd cDom →
        SemTyEquiv Td (SemTy.sortTy sA) →
          SemValEquiv Td (SemTy.sortTy sA) svd A.pack →
        EvalValListSem prog Δ lvl ρ clEnv sEnv →
        (∀ (a : SemVal (SemTy.ofSorted A)) (cA : CVal)
            (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
          SEval prog Δ (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv)
            codBody (SemTy.sortTy sB) (B a).pack (cCod a cA hRel)) →
        EvalValSemRaw prog Δ lvl ρ (.pi .pure m domV ⟨clEnv, codBody⟩)
          (SemTy.sortTy (TySort.piSort sA sB)) (SortedCode.mkPi A B).pack
          (.pi m cDom ⟨semEnvCvals sEnv, codBody⟩)
    | lam {sA sB : TySort} {clEnv : List Val} {clBody : Term}
        {sEnv : List (SemEntry prog)}
        {A : SortedCode prog sA} {B : SemVal (SemTy.ofSorted A) →
          SortedCode prog sB}
        {f : SemVal (SemTy.ofSorted (SortedCode.mkPi A B))}
        {cRes : (a : SemVal (SemTy.ofSorted A)) → (cA : CVal) →
          (SemTy.ofSorted A).toSemType.valRel cA a → CVal} :
        EvalValListSem prog Δ lvl ρ clEnv sEnv →
        (∀ (a : SemVal (SemTy.ofSorted A)) (cA : CVal)
            (hRel : (SemTy.ofSorted A).toSemType.valRel cA a),
          SEval prog Δ (⟨SemTy.ofSorted A, a, cA, hRel⟩ :: sEnv)
            clBody (SemTy.ofSorted (B a)) (SortedCode.mkPi_app f a) (cRes a cA
              hRel)) →
        EvalValSemRaw prog Δ lvl ρ (.lam ⟨clEnv, clBody⟩)
          (SemTy.ofSorted (SortedCode.mkPi A B)) f
          (.lam ⟨semEnvCvals sEnv, clBody⟩)
    | sigma {m1 m2 : Mult} {sA sB : TySort} {hA : sA ≠ .prop}
        {fstV : Val} {clEnv : List Val} {sndBody : Term}
        {sEnv : List (SemEntry prog)} {cFst : CVal} {Tf : SemTy prog} {svf :
          SemVal Tf}
        {A : SortedCode prog sA} {B : SemVal (SemTy.ofSorted A) →
          SortedCode prog sB}
        {cB : (a : SemVal (SemTy.ofSorted A)) → (cArg : CVal) →
          (SemTy.ofSorted A).toSemType.valRel cArg a → CVal} :
        EvalValSemRaw prog Δ lvl ρ fstV Tf svf cFst →
        SemTyEquiv Tf (SemTy.sortTy sA) →
          SemValEquiv Tf (SemTy.sortTy sA) svf A.pack →
        EvalValListSem prog Δ lvl ρ clEnv sEnv →
        (∀ (a : SemVal (SemTy.ofSorted A)) (cArg : CVal)
            (hRel : (SemTy.ofSorted A).toSemType.valRel cArg a),
          SEval prog Δ (⟨SemTy.ofSorted A, a, cArg, hRel⟩ :: sEnv)
            sndBody (SemTy.sortTy sB) (B a).pack (cB a cArg hRel)) →
        EvalValSemRaw prog Δ lvl ρ (.sigma m1 m2 fstV ⟨clEnv, sndBody⟩)
          (SemTy.sortTy (TySort.sigmaSort sA sB)) (SortedCode.mkSigma m1 m2 A hA
            B).pack
          (.sigma m1 m2 cFst ⟨semEnvCvals sEnv, sndBody⟩)
    | pair {m1 m2 : Mult} {sA sB : TySort} {hA : sA ≠ .prop}
        {aV bV : Val} {cA cB : CVal} {Ta Tb : SemTy prog} {a0 : SemVal Ta} {b0 :
          SemVal Tb}
        {A : SortedCode prog sA} {B : SemVal (SemTy.ofSorted A) →
          SortedCode prog sB}
        {a : SemVal (SemTy.ofSorted A)} {b : SemVal (SemTy.ofSorted (B a))} :
        EvalValSemRaw prog Δ lvl ρ aV Ta a0 cA →
        SemTyEquiv Ta (SemTy.ofSorted A) →
          SemValEquiv Ta (SemTy.ofSorted A) a0 a →
        EvalValSemRaw prog Δ lvl ρ bV Tb b0 cB →
        SemTyEquiv Tb (SemTy.ofSorted (B a)) →
          SemValEquiv Tb (SemTy.ofSorted (B a)) b0 b →
        EvalValSemRaw prog Δ lvl ρ (.pair m1 m2 aV bV)
          (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B))
          (SortedCode.mkSigma_pair (m1 := m1) (m2 := m2) (hA := hA) a b)
          (.pair m1 m2 cA cB)
    | liftTy {sA sO : TySort} {delta : Nat} {tyV : Val} {cTy : CVal}
        {Tt : SemTy prog} {st : SemVal Tt}
        {A : SortedCode prog sA} {hLift : TySort.liftSort delta sA = some sO} :
        EvalValSemRaw prog Δ lvl ρ tyV Tt st cTy →
        SemTyEquiv Tt (SemTy.sortTy sA) →
          SemValEquiv Tt (SemTy.sortTy sA) st A.pack →
        EvalValSemRaw prog Δ lvl ρ (.liftTy delta tyV) (SemTy.sortTy sO)
          (SortedCode.mkLift delta A hLift).pack (.liftTy delta cTy)
    | lift {sA sO : TySort} {delta : Nat} {vV : Val} {cA : CVal}
        {Tv : SemTy prog} {v0 : SemVal Tv}
        {A : SortedCode prog sA} {hLift : TySort.liftSort delta sA = some sO}
        {a : SemVal (SemTy.ofSorted A)} :
        EvalValSemRaw prog Δ lvl ρ vV Tv v0 cA →
        SemTyEquiv Tv (SemTy.ofSorted A) →
          SemValEquiv Tv (SemTy.ofSorted A) v0 a →
        EvalValSemRaw prog Δ lvl ρ (.lift vV)
          (SemTy.ofSorted (SortedCode.mkLift delta A hLift))
          (SortedCode.mkLift_up delta hLift a) (.lift cA)

  public inductive EvalNeuSem (prog : CProgram) (Δ : DefTable prog)
      (lvl : Nat) (ρ : Nat → SemEntry prog) :
      Neutral → (T : SemTy prog) → SemVal T → CVal → Prop where
    | var {l : Nat} :
        l < lvl →
        EvalNeuSem prog Δ lvl ρ (.var l) (ρ l).ty (ρ l).sv (ρ l).cval
    | defRef {id : Nat} {d : CDef} {e : SemEntry prog} :
        prog.defs[id]? = some d →
        d.piKind = .pure →
        Δ id = some e →
        CEval prog [] (wrapLams d.params.length d.body) e.cval →
        EvalNeuSem prog Δ lvl ρ (.defRef id) e.ty e.sv e.cval
    | app {fn : Neutral} {arg : Val} {Tf Ta : SemTy prog} {f0 : SemVal Tf} {a0 :
        SemVal Ta}
        {sA sB : TySort} {A : SortedCode prog sA}
        {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
        {f : SemVal (SemTy.ofSorted (SortedCode.mkPi A B))}
        {a : SemVal (SemTy.ofSorted A)} {cl : CClosure} {cA cRes : CVal} :
        EvalNeuSem prog Δ lvl ρ fn Tf f0 (.lam cl) →
        SemTyEquiv Tf (SemTy.ofSorted (SortedCode.mkPi A B)) →
        SemValEquiv Tf (SemTy.ofSorted (SortedCode.mkPi A B)) f0 f →
        EvalValSemRaw prog Δ lvl ρ arg Ta a0 cA →
        SemTyEquiv Ta (SemTy.ofSorted A) →
        SemValEquiv Ta (SemTy.ofSorted A) a0 a →
        CEval prog (cA :: cl.env) cl.body cRes →
        EvalNeuSem prog Δ lvl ρ (.app fn arg)
          (SemTy.ofSorted (B a)) (SortedCode.mkPi_app f a) cRes
    | primBinInt {op : CoreBinOp} {ty : IntType} {l r : Val}
        {lv rv res : BitVec ty.width.bits}
        {Tl Tr : SemTy prog} {sl : SemVal Tl} {sr : SemVal Tr} :
        evalPureCVal op ⟨ty, lv⟩ ⟨ty, rv⟩ = .intLit ⟨ty, res⟩ →
        EvalValSemRaw prog Δ lvl ρ l Tl sl (.intLit ⟨ty, lv⟩) →
        SemTyEquiv Tl (SemTy.int ty) →
          SemValEquiv Tl (SemTy.int ty) sl (SemVal.mkInt lv) →
        EvalValSemRaw prog Δ lvl ρ r Tr sr (.intLit ⟨ty, rv⟩) →
        SemTyEquiv Tr (SemTy.int ty) →
          SemValEquiv Tr (SemTy.int ty) sr (SemVal.mkInt rv) →
        EvalNeuSem prog Δ lvl ρ (.primBin op ty l r)
          (SemTy.int ty) (SemVal.mkInt res) (.intLit ⟨ty, res⟩)
    | primBinCmp {op : CoreBinOp} {ty : IntType} {l r : Val}
        {lv rv : BitVec ty.width.bits} {b : Bool}
        {Tl Tr : SemTy prog} {sl : SemVal Tl} {sr : SemVal Tr} :
        evalPureCVal op ⟨ty, lv⟩ ⟨ty, rv⟩ = .bool b →
        EvalValSemRaw prog Δ lvl ρ l Tl sl (.intLit ⟨ty, lv⟩) →
        SemTyEquiv Tl (SemTy.int ty) →
          SemValEquiv Tl (SemTy.int ty) sl (SemVal.mkInt lv) →
        EvalValSemRaw prog Δ lvl ρ r Tr sr (.intLit ⟨ty, rv⟩) →
        SemTyEquiv Tr (SemTy.int ty) →
          SemValEquiv Tr (SemTy.int ty) sr (SemVal.mkInt rv) →
        EvalNeuSem prog Δ lvl ρ (.primBin op ty l r)
          SemTy.bool (SemVal.mkBool b) (.bool b)
    | divUnchecked {op : CoreDivOp} {ty : IntType} {l r nz noOv : Val}
        {lv rv : BitVec ty.width.bits} {Tl Tr Tnz Tnov : SemTy prog}
        {sl : SemVal Tl} {sr : SemVal Tr}
        {snz : SemVal Tnz} {snov : SemVal Tnov}
        {nzSv : SemVal (SemTy.prop (SemProp.isTrue
          (!(IntVal.isZero ⟨ty, rv⟩))))}
        {novSv : SemVal (SemTy.prop (SemProp.isTrue
          (!IntVal.isDivOverflow ⟨ty, lv⟩ ⟨ty, rv⟩)))}
        {cNz cNov : CVal} :
        EvalValSemRaw prog Δ lvl ρ l Tl sl (.intLit ⟨ty, lv⟩) →
        SemTyEquiv Tl (SemTy.int ty) →
          SemValEquiv Tl (SemTy.int ty) sl (SemVal.mkInt lv) →
        EvalValSemRaw prog Δ lvl ρ r Tr sr (.intLit ⟨ty, rv⟩) →
        SemTyEquiv Tr (SemTy.int ty) →
          SemValEquiv Tr (SemTy.int ty) sr (SemVal.mkInt rv) →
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
          (SemTy.int ty)
          (SemVal.mkInt (evalBitVecDivOp op ty lv rv))
          (.intLit ⟨ty, evalBitVecDivOp op ty lv rv⟩)
    | unitRec {mEnv : List Val} {mBody : Term} {sEnv : List (SemEntry prog)}
        {scrut : Neutral} {Ts Tb : SemTy prog} {s0 : SemVal Ts} {b0 : SemVal Tb}
        {bodyV : Val} {cB : CVal}
        {sM : TySort} {M : SemVal (SemTy.unit (prog := prog)) →
          SortedCode prog sM}
        {sv : SemVal (SemTy.ofSorted (M SemVal.mkUnit))}
        {cM : (u : SemVal (SemTy.unit (prog := prog))) → (cU : CVal) →
          SemTy.unit.toSemType.valRel cU u → CVal} :
        EvalValListSem prog Δ lvl ρ mEnv sEnv →
        (∀ u cU (hRel : SemTy.unit.toSemType.valRel cU u),
          SEval prog Δ (⟨SemTy.unit, u, cU, hRel⟩ :: sEnv)
            mBody (SemTy.sortTy sM) (M u).pack (cM u cU hRel)) →
        EvalNeuSem prog Δ lvl ρ scrut Ts s0 .unit →
        SemTyEquiv Ts SemTy.unit →
        EvalValSemRaw prog Δ lvl ρ bodyV Tb b0 cB →
        SemTyEquiv Tb (SemTy.ofSorted (M SemVal.mkUnit)) →
        SemValEquiv Tb (SemTy.ofSorted (M SemVal.mkUnit)) b0 sv →
        EvalNeuSem prog Δ lvl ρ (.unitRec ⟨mEnv, mBody⟩ scrut bodyV)
          (SemTy.ofSorted (M SemVal.mkUnit)) sv cB
    | boolRecTrue {mEnv tEnv eEnv : List Val} {mBody tBody eBody : Term}
        {smEnv stEnv : List (SemEntry prog)}
        {scrut : Neutral} {Ts : SemTy prog} {s0 : SemVal Ts}
        {sM : TySort} {M : SemVal (SemTy.bool (prog := prog)) →
          SortedCode prog sM}
        {sv : SemVal (SemTy.ofSorted (M (SemVal.mkBool true)))}
        {cM : (b : SemVal (SemTy.bool (prog := prog))) → (cB : CVal) →
          SemTy.bool.toSemType.valRel cB b → CVal} {cT : CVal} :
        EvalValListSem prog Δ lvl ρ mEnv smEnv →
        (∀ b cB (hRel : SemTy.bool.toSemType.valRel cB b),
          SEval prog Δ (⟨SemTy.bool, b, cB, hRel⟩ :: smEnv)
            mBody (SemTy.sortTy sM) (M b).pack (cM b cB hRel)) →
        EvalNeuSem prog Δ lvl ρ scrut Ts s0 (.bool true) →
        SemTyEquiv Ts SemTy.bool →
        SemValEquiv Ts SemTy.bool s0 (SemVal.mkBool true) →
        EvalValListSem prog Δ lvl ρ tEnv stEnv →
        SEval prog Δ (⟨SemTy.prop (SemProp.isTrue true),
          SemVal.mkIsTrue rfl, .trueIntro, trivial⟩ :: stEnv)
          tBody (SemTy.ofSorted (M (SemVal.mkBool true))) sv cT →
        EvalNeuSem prog Δ lvl ρ
          (.boolRec ⟨mEnv, mBody⟩ scrut ⟨tEnv, tBody⟩ ⟨eEnv, eBody⟩)
          (SemTy.ofSorted (M (SemVal.mkBool true))) sv cT
    | boolRecFalse {mEnv tEnv eEnv : List Val} {mBody tBody eBody : Term}
        {smEnv seEnv : List (SemEntry prog)}
        {scrut : Neutral} {Ts : SemTy prog} {s0 : SemVal Ts}
        {sM : TySort} {M : SemVal (SemTy.bool (prog := prog)) →
          SortedCode prog sM}
        {sv : SemVal (SemTy.ofSorted (M (SemVal.mkBool false)))}
        {cM : (b : SemVal (SemTy.bool (prog := prog))) → (cB : CVal) →
          SemTy.bool.toSemType.valRel cB b → CVal} {cE : CVal} :
        EvalValListSem prog Δ lvl ρ mEnv smEnv →
        (∀ b cB (hRel : SemTy.bool.toSemType.valRel cB b),
          SEval prog Δ (⟨SemTy.bool, b, cB, hRel⟩ :: smEnv)
            mBody (SemTy.sortTy sM) (M b).pack (cM b cB hRel)) →
        EvalNeuSem prog Δ lvl ρ scrut Ts s0 (.bool false) →
        SemTyEquiv Ts SemTy.bool →
        SemValEquiv Ts SemTy.bool s0 (SemVal.mkBool false) →
        EvalValListSem prog Δ lvl ρ eEnv seEnv →
        SEval prog Δ (⟨SemTy.prop (SemProp.isTrue true),
          SemVal.mkIsTrue rfl, .trueIntro, trivial⟩ :: seEnv)
          eBody (SemTy.ofSorted (M (SemVal.mkBool false))) sv cE →
        EvalNeuSem prog Δ lvl ρ
          (.boolRec ⟨mEnv, mBody⟩ scrut ⟨tEnv, tBody⟩ ⟨eEnv, eBody⟩)
          (SemTy.ofSorted (M (SemVal.mkBool false))) sv cE
    | fst {m1 m2 : Mult} {p : Neutral} {Tp : SemTy prog} {p0 : SemVal Tp} {cA
        cB : CVal}
        {sA sB : TySort} {A : SortedCode prog sA} {hA : sA ≠ .prop}
        {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
        {pSig : SemVal (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B))} :
        EvalNeuSem prog Δ lvl ρ p Tp p0 (.pair m1 m2 cA cB) →
        SemTyEquiv Tp (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B)) →
        SemValEquiv Tp (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B)) p0
          pSig →
        EvalNeuSem prog Δ lvl ρ (.fst m1 m2 p)
          (SemTy.ofSorted A) (SortedCode.mkSigma_toPair pSig).1 cA
    | snd {m1 m2 : Mult} {p : Neutral} {Tp : SemTy prog} {p0 : SemVal Tp} {cA
        cB : CVal}
        {sA sB : TySort} {A : SortedCode prog sA} {hA : sA ≠ .prop}
        {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
        {pSig : SemVal (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B))} :
        EvalNeuSem prog Δ lvl ρ p Tp p0 (.pair m1 m2 cA cB) →
        SemTyEquiv Tp (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B)) →
        SemValEquiv Tp (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B)) p0
          pSig →
        EvalNeuSem prog Δ lvl ρ (.snd m1 m2 p)
          (SemTy.ofSorted (B (SortedCode.mkSigma_toPair pSig).1))
          (SortedCode.mkSigma_toPair pSig).2 cB
    | lower {v : Neutral} {Tv : SemTy prog} {v0 : SemVal Tv} {cIn : CVal}
        {sA sO : TySort} {delta : Nat} {A : SortedCode prog sA}
        {hLift : TySort.liftSort delta sA = some sO}
        {x : SemVal (SemTy.ofSorted (SortedCode.mkLift delta A hLift))} :
        EvalNeuSem prog Δ lvl ρ v Tv v0 (.lift cIn) →
        SemTyEquiv Tv (SemTy.ofSorted (SortedCode.mkLift delta A hLift)) →
        SemValEquiv Tv (SemTy.ofSorted (SortedCode.mkLift delta A hLift)) v0 x →
        EvalNeuSem prog Δ lvl ρ (.lower v)
          (SemTy.ofSorted A) (SortedCode.mkLift_down x) cIn

  public inductive EvalValListSem (prog : CProgram) (Δ : DefTable prog)
      (lvl : Nat) (ρ : Nat → SemEntry prog) :
      List Val → List (SemEntry prog) → Prop where
    | nil : EvalValListSem prog Δ lvl ρ [] []
    | cons {v : Val} {T0 : SemTy prog} {sv0 : SemVal T0} {e : SemEntry prog}
        {vs : List Val} {es : List (SemEntry prog)} :
        EvalValSemRaw prog Δ lvl ρ v T0 sv0 e.cval →
        SemTyEquiv T0 e.ty → SemValEquiv T0 e.ty sv0 e.sv →
        EvalValListSem prog Δ lvl ρ vs es →
        EvalValListSem prog Δ lvl ρ (v :: vs) (e :: es)
end

@[expose] public def EvalValSem (prog : CProgram) (Δ : DefTable prog)
    (lvl : Nat) (ρ : Nat → SemEntry prog)
    (v : Val) (T : SemTy prog) (sv : SemVal T) (c : CVal) : Prop :=
  ∃ (T0 : SemTy prog) (sv0 : SemVal T0),
    EvalValSemRaw prog Δ lvl ρ v T0 sv0 c ∧ SemTyEquiv T0 T ∧
      SemValEquiv T0 T sv0 sv

public theorem EvalValSem.ofRaw {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val} {T : SemTy prog}
    {sv : SemVal T} {c : CVal} (h : EvalValSemRaw prog Δ lvl ρ v T sv c) :
    EvalValSem prog Δ lvl ρ v T sv c :=
  ⟨T, sv, h, SemTyEquiv.refl _, SemValEquiv.refl _ _⟩

public theorem EvalValSem.cast {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val} {T1 T2 : SemTy prog}
    {sv1 : SemVal T1} {sv2 : SemVal T2} {c : CVal}
    (h : EvalValSem prog Δ lvl ρ v T1 sv1 c)
    (hT : SemTyEquiv T1 T2) (hV : SemValEquiv T1 T2 sv1 sv2) :
    EvalValSem prog Δ lvl ρ v T2 sv2 c := by
  obtain ⟨T0, sv0, hRaw, hT0, hV0⟩ := h
  exact ⟨T0, sv0, hRaw, SemTyEquiv.trans hT0 hT,
    SemValEquiv.trans hT0 hT hV0 hV⟩

public theorem EvalValListSem.consSem {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val} {e : SemEntry prog}
    {vs : List Val} {es : List (SemEntry prog)}
    (hv : EvalValSem prog Δ lvl ρ v e.ty e.sv e.cval)
    (hr : EvalValListSem prog Δ lvl ρ vs es) :
    EvalValListSem prog Δ lvl ρ (v :: vs) (e :: es) := by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := hv
  exact .cons hRaw hT hV hr

public inductive EvalTySem (prog : CProgram) (Δ : DefTable prog)
    (lvl : Nat) (ρ : Nat → SemEntry prog) : Val → SemTy prog → Prop where
  | sort {v : Val} {s : TySort} {sv : SemVal (SemTy.sortTy s)} {c : CVal} {T :
      SemTy prog} :
      EvalValSem prog Δ lvl ρ v (SemTy.sortTy s) sv c →
      SemTyEquiv (SemTy.ofSorted (SortedCode.unpack s sv)) T →
      EvalTySem prog Δ lvl ρ v T
  | space2 :
      EvalTySem prog Δ lvl ρ (.space 2) SemTy.space2

public theorem EvalTySem.of_equiv {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val} {T1 T2 : SemTy prog}
    (h : EvalTySem prog Δ lvl ρ v T1) (hEq : SemTyEquiv T1 T2) :
    EvalTySem prog Δ lvl ρ v T2 := by
  cases h with
  | sort hV hT => exact .sort hV (SemTyEquiv.trans hT hEq)
  | space2 =>
    cases T2 with
    | code _ => exact False.elim hEq
    | space2 => exact .space2

-- Weakening of `EvalValSemRaw` / `EvalNeuSem` / `EvalValListSem` / `EvalValSem`
-- / `EvalTySem`.
mutual
  public theorem EvalValSemRaw.weaken {prog : CProgram} {Δ : DefTable prog}
      {lvl1 lvl2 : Nat} {ρ1 ρ2 : Nat → SemEntry prog}
      (hLe : lvl1 ≤ lvl2) (hAg : ∀ l, l < lvl1 → ρ1 l = ρ2 l)
      {v : Val} {T : SemTy prog} {sv : SemVal T} {c : CVal}
      (h : EvalValSemRaw prog Δ lvl1 ρ1 v T sv c) :
      EvalValSemRaw prog Δ lvl2 ρ2 v T sv c := by
    cases h with
    | ofProp hEv hRel =>
      exact .ofProp (fun lvl3 ρ3 hLe2 hAg2 =>
        hEv lvl3 ρ3 (Nat.le_trans hLe hLe2)
          (fun l hl =>
            (hAg l hl).trans (hAg2 l (Nat.lt_of_lt_of_le hl hLe)))) hRel
    | neu hN => exact .neu (hN.weaken hLe hAg)
    | space0 => exact .space0
    | space1 => exact .space1
    | prop => exact .prop
    | intTy ty => exact .intTy ty
    | unitTy => exact .unitTy
    | boolTy => exact .boolTy
    | neverTy => exact .neverTy
    | unitLit => exact .unitLit
    | boolLit b => exact .boolLit b
    | intLit v => exact .intLit v
    | trueIntro => exact .trueIntro
    | isTrue hC hT hV => exact .isTrue (hC.weaken hLe hAg) hT hV
    | pi hD hT hV hE hC =>
        exact .pi (hD.weaken hLe hAg) hT hV (hE.weaken hLe hAg) hC
    | lam hE hB => exact .lam (hE.weaken hLe hAg) hB
    | sigma hF hT hV hE hS =>
        exact .sigma (hF.weaken hLe hAg) hT hV (hE.weaken hLe hAg) hS
    | pair hA hTa hVa hB hTb hVb =>
        exact .pair (hA.weaken hLe hAg) hTa hVa (hB.weaken hLe hAg) hTb hVb
    | liftTy hTy hT hV => exact .liftTy (hTy.weaken hLe hAg) hT hV
    | lift hV hT hVv => exact .lift (hV.weaken hLe hAg) hT hVv
  termination_by sizeOf v

  public theorem EvalNeuSem.weaken {prog : CProgram} {Δ : DefTable prog}
      {lvl1 lvl2 : Nat} {ρ1 ρ2 : Nat → SemEntry prog}
      (hLe : lvl1 ≤ lvl2) (hAg : ∀ l, l < lvl1 → ρ1 l = ρ2 l)
      {n : Neutral} {T : SemTy prog} {sv : SemVal T} {c : CVal}
      (h : EvalNeuSem prog Δ lvl1 ρ1 n T sv c) :
      EvalNeuSem prog Δ lvl2 ρ2 n T sv c := by
    cases h with
    | @var l hl =>
      have hEq := hAg l hl
      have hRes : EvalNeuSem prog Δ lvl2 ρ2 (.var l) (ρ2 l).ty (ρ2 l).sv (ρ2
        l).cval :=
        .var (Nat.lt_of_lt_of_le hl hLe)
      rw [← hEq] at hRes
      exact hRes
    | defRef hDef hP hD hB => exact .defRef hDef hP hD hB
    | app hFn hTf hVf hArg hTa hVa hCEv =>
      exact .app (hFn.weaken hLe hAg) hTf hVf (hArg.weaken hLe hAg) hTa hVa hCEv
    | primBinInt hOp hL hTl hVl hR hTr hVr =>
      exact .primBinInt hOp (hL.weaken hLe hAg) hTl hVl (hR.weaken hLe hAg) hTr
        hVr
    | primBinCmp hOp hL hTl hVl hR hTr hVr =>
      exact .primBinCmp hOp (hL.weaken hLe hAg) hTl hVl (hR.weaken hLe hAg) hTr
        hVr
    | divUnchecked hL hTl hVl hR hTr hVr hNz hTnz hVnz hNov hTnov hVnov hZ
        hOv =>
      exact .divUnchecked (hL.weaken hLe hAg) hTl hVl (hR.weaken hLe hAg) hTr
        hVr (hNz.weaken hLe hAg) hTnz hVnz (hNov.weaken hLe hAg) hTnov hVnov
        hZ hOv
    | unitRec hME hM hS hTs hB hTb hVb =>
      exact .unitRec (hME.weaken hLe hAg) hM (hS.weaken hLe hAg) hTs (hB.weaken
        hLe hAg) hTb hVb
    | boolRecTrue hME hM hS hT hV hTE hTB =>
      exact .boolRecTrue (hME.weaken hLe hAg) hM (hS.weaken hLe hAg) hT hV
        (hTE.weaken hLe hAg) hTB
    | boolRecFalse hME hM hS hT hV hEE hEB =>
      exact .boolRecFalse (hME.weaken hLe hAg) hM (hS.weaken hLe hAg) hT hV
        (hEE.weaken hLe hAg) hEB
    | fst hP hT hV => exact .fst (hP.weaken hLe hAg) hT hV
    | snd hP hT hV => exact .snd (hP.weaken hLe hAg) hT hV
    | lower hV hT hV' => exact .lower (hV.weaken hLe hAg) hT hV'
  termination_by sizeOf n

  public theorem EvalValListSem.weaken {prog : CProgram} {Δ : DefTable prog}
      {lvl1 lvl2 : Nat} {ρ1 ρ2 : Nat → SemEntry prog}
      (hLe : lvl1 ≤ lvl2) (hAg : ∀ l, l < lvl1 → ρ1 l = ρ2 l)
      {vs : List Val} {es : List (SemEntry prog)}
      (h : EvalValListSem prog Δ lvl1 ρ1 vs es) :
      EvalValListSem prog Δ lvl2 ρ2 vs es := by
    cases h with
    | nil => exact .nil
    | cons hV hT hVv hR =>
        exact .cons (hV.weaken hLe hAg) hT hVv (hR.weaken hLe hAg)
  termination_by sizeOf vs
end

public theorem EvalValSem.weaken {prog : CProgram} {Δ : DefTable prog}
    {lvl1 lvl2 : Nat} {ρ1 ρ2 : Nat → SemEntry prog}
    (hLe : lvl1 ≤ lvl2) (hAg : ∀ l, l < lvl1 → ρ1 l = ρ2 l)
    {v : Val} {T : SemTy prog} {sv : SemVal T} {c : CVal}
    (h : EvalValSem prog Δ lvl1 ρ1 v T sv c) :
    EvalValSem prog Δ lvl2 ρ2 v T sv c := by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := h
  exact ⟨T0, sv0, hRaw.weaken hLe hAg, hT, hV⟩

public theorem EvalValSem.extend {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val} {T : SemTy prog}
    {sv : SemVal T} {c : CVal}
    (h : EvalValSem prog Δ lvl ρ v T sv c) (e : SemEntry prog) :
    EvalValSem prog Δ (lvl + 1) (updateAssign ρ lvl e) v T sv c :=
  h.weaken (Nat.le_succ lvl) (fun _ hl => (updateAssign_of_lt ρ lvl e hl).symm)

public theorem EvalValListSem.extend {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat →
      SemEntry prog} {vs : List Val} {es : List (SemEntry prog)}
    (h : EvalValListSem prog Δ lvl ρ vs es) (e : SemEntry prog) :
    EvalValListSem prog Δ (lvl + 1) (updateAssign ρ lvl e) vs es :=
  h.weaken (Nat.le_succ lvl) (fun _ hl => (updateAssign_of_lt ρ lvl e hl).symm)

public theorem EvalTySem.weaken {prog : CProgram} {Δ : DefTable prog}
    {lvl1 lvl2 : Nat} {ρ1 ρ2 : Nat → SemEntry prog}
    (hLe : lvl1 ≤ lvl2) (hAg : ∀ l, l < lvl1 → ρ1 l = ρ2 l)
    {v : Val} {T : SemTy prog} (h : EvalTySem prog Δ lvl1 ρ1 v T) :
    EvalTySem prog Δ lvl2 ρ2 v T := by
  cases h with
  | sort hV hT => exact .sort (hV.weaken hLe hAg) hT
  | space2 => exact .space2

public theorem EvalTySem.extend {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val} {T : SemTy prog}
    (h : EvalTySem prog Δ lvl ρ v T) (e : SemEntry prog) :
    EvalTySem prog Δ (lvl + 1) (updateAssign ρ lvl e) v T :=
  h.weaken (Nat.le_succ lvl) (fun _ hl => (updateAssign_of_lt ρ lvl e hl).symm)

-- Extraction of `CVal`-level `EvalVal` and `valRel` from `EvalValSemRaw`.
mutual
  public theorem EvalValSemRaw.toEvalVal {prog : CProgram} {Δ : DefTable prog}
      {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val} {T : SemTy prog}
      {sv : SemVal T} {c : CVal}
      (h : EvalValSemRaw prog Δ lvl ρ v T sv c) :
      EvalVal prog (semAssignCvals ρ) v c ∧ T.toSemType.valRel c sv := by
    cases h with
    | @ofProp _ p _ _ hEv hRel =>
      exact ⟨hEv lvl ρ (Nat.le_refl _) (fun _ _ => rfl), hRel⟩
    | neu hN =>
      obtain ⟨hEv, hRel⟩ := hN.toEvalVal
      exact ⟨.neu hEv, hRel⟩
    | space0 => exact ⟨.space 0, trivial⟩
    | space1 => exact ⟨.space 1, trivial⟩
    | prop => exact ⟨.prop, trivial⟩
    | intTy ty => exact ⟨.intTy ty, trivial⟩
    | unitTy => exact ⟨.unitTy, trivial⟩
    | boolTy => exact ⟨.boolTy, trivial⟩
    | neverTy => exact ⟨.neverTy, trivial⟩
    | unitLit => exact ⟨.unitLit, rfl⟩
    | boolLit b => exact ⟨.boolLit b, rfl⟩
    | intLit v => exact ⟨.intLit v, rfl⟩
    | trueIntro => exact ⟨.trueIntro, trivial⟩
    | isTrue hC _ _ =>
      exact ⟨.isTrue hC.toEvalVal.1, trivial⟩
    | pi hD _ _ hE _ =>
      exact ⟨.pi hD.toEvalVal.1 hE.toEvalValList, sortTy_valRel_true _ _ _⟩
    | @lam _ _ _ clBody sEnv A B f cRes hE hB =>
      refine ⟨.lam hE.toEvalValList, ?_⟩
      refine (SortedCode.mkPi_valRel _ f).mpr ⟨⟨semEnvCvals sEnv, clBody⟩, rfl,
        fun a cA hRel => ?_⟩
      rw [CClosure.env_mk, CClosure.body_mk]
      exact ⟨cRes a cA hRel, (hB a cA hRel).toCEval, (hB a cA hRel).toRel⟩
    | sigma hF _ _ hE _ =>
      exact ⟨.sigma hF.toEvalVal.1 hE.toEvalValList, sortTy_valRel_true _ _ _⟩
    | @pair m1 m2 _ _ hA _ _ cA cB _ _ _ _ A B a b hAEv hTa hVa hBEv hTb hVb =>
      obtain ⟨hEvA, hRelA0⟩ := hAEv.toEvalVal
      obtain ⟨hEvB, hRelB0⟩ := hBEv.toEvalVal
      refine ⟨.pair hEvA hEvB, (SortedCode.mkSigma_valRel _ _).mpr ?_⟩
      rw [SortedCode.mkSigma_toPair_pair (m1 := m1) (m2 := m2) (hA := hA) a b]
      exact ⟨cA, cB, rfl, (SemValEquiv.valRelIff hTa hVa _).mp hRelA0,
        (SemValEquiv.valRelIff hTb hVb _).mp hRelB0⟩
    | liftTy hT _ _ =>
      exact ⟨.liftTy hT.toEvalVal.1, sortTy_valRel_true _ _ _⟩
    | @lift _ _ delta _ cA _ _ A hLift a hV hTv hVv =>
      obtain ⟨hEvA, hRelA0⟩ := hV.toEvalVal
      refine ⟨.lift hEvA, (SortedCode.mkLift_valRel _ _).mpr ?_⟩
      rw [SortedCode.mkLift_down_up delta hLift a]
      exact ⟨cA, rfl, (SemValEquiv.valRelIff hTv hVv _).mp hRelA0⟩
  termination_by sizeOf v

  public theorem EvalNeuSem.toEvalVal {prog : CProgram} {Δ : DefTable prog}
      {lvl : Nat} {ρ : Nat → SemEntry prog} {n : Neutral} {T : SemTy prog}
      {sv : SemVal T} {c : CVal}
      (h : EvalNeuSem prog Δ lvl ρ n T sv c) :
      EvalNeu prog (semAssignCvals ρ) n c ∧ T.toSemType.valRel c sv := by
    cases h with
    | @var l _ => exact ⟨.var l, (ρ l).rel⟩
    | @defRef _ _ e hDef hP _ hB => exact ⟨.defRef hDef hP hB, e.rel⟩
    | @app _ _ _ _ _ _ _ _ A B f a cl cA cRes hFn hTf hVf hArg hTa hVa hCEv =>
      obtain ⟨hEvFn, hRelFn⟩ := hFn.toEvalVal
      have hRelPi := (SemValEquiv.valRelIff hTf hVf _).mp hRelFn
      obtain ⟨cl', hClEq, hCl⟩ := (SortedCode.mkPi_valRel _ f).mp hRelPi
      cases hClEq
      obtain ⟨hEvA, hRelA0⟩ := hArg.toEvalVal
      have hRelA := (SemValEquiv.valRelIff hTa hVa _).mp hRelA0
      obtain ⟨cRes', hCEv', hRelRes⟩ := hCl a cA hRelA
      have hEq := CEval_det hCEv hCEv'
      subst hEq
      exact ⟨.app hEvFn hEvA hCEv, hRelRes⟩
    | @primBinInt op ty _ _ lv rv _ _ _ _ _ hOp hL _ _ hR _ _ =>
      have hEv := EvalNeu.primBin (op := op) (ty := ty) rfl rfl
        hL.toEvalVal.1 hR.toEvalVal.1
      rw [hOp] at hEv
      exact ⟨hEv, rfl⟩
    | @primBinCmp op ty _ _ lv rv _ _ _ _ _ hOp hL _ _ hR _ _ =>
      have hEv := EvalNeu.primBin (op := op) (ty := ty) rfl rfl
        hL.toEvalVal.1 hR.toEvalVal.1
      rw [hOp] at hEv
      exact ⟨hEv, rfl⟩
    | @divUnchecked op ty _ _ _ _ lv rv _ _ _ _ _ _ _ _ _ _ _ _ hL _ _ hR _ _
        _ _ _ _ _ _ hZ hOv =>
      exact ⟨.divUnchecked rfl rfl hZ hOv (evalCoreDivOp_eq_some op lv rv)
        hL.toEvalVal.1 hR.toEvalVal.1, rfl⟩
    | unitRec _ _ hS _ hB hTb hVb =>
      exact ⟨.unitRec hS.toEvalVal.1 hB.toEvalVal.1,
        (SemValEquiv.valRelIff hTb hVb _).mp hB.toEvalVal.2⟩
    | boolRecTrue _ _ hS _ _ hTE hTB =>
      exact ⟨.boolRecTrue hS.toEvalVal.1 hTE.toEvalValList hTB.toCEval,
        hTB.toRel⟩
    | boolRecFalse _ _ hS _ _ hEE hEB =>
      exact ⟨.boolRecFalse hS.toEvalVal.1 hEE.toEvalValList hEB.toCEval,
        hEB.toRel⟩
    | @fst m1 m2 _ _ _ _ _ _ _ A hA B pSig hP hT hV =>
      obtain ⟨hEvP, hRelP⟩ := hP.toEvalVal
      have hRelSig := (SemValEquiv.valRelIff hT hV _).mp hRelP
      obtain ⟨ca', cb', hEq, hRelA, _⟩ :=
        (SortedCode.mkSigma_valRel _ pSig).mp hRelSig
      cases hEq
      exact ⟨.fst hEvP, hRelA⟩
    | @snd m1 m2 _ _ _ _ _ _ _ A hA B pSig hP hT hV =>
      obtain ⟨hEvP, hRelP⟩ := hP.toEvalVal
      have hRelSig := (SemValEquiv.valRelIff hT hV _).mp hRelP
      obtain ⟨ca', cb', hEq, _, hRelB⟩ :=
        (SortedCode.mkSigma_valRel _ pSig).mp hRelSig
      cases hEq
      exact ⟨.snd hEvP, hRelB⟩
    | @lower _ _ _ _ _ _ delta A hLift x hV hT hV' =>
      obtain ⟨hEvV, hRelV⟩ := hV.toEvalVal
      have hRelLift := (SemValEquiv.valRelIff hT hV' _).mp hRelV
      obtain ⟨inner, hEq, hRelIn⟩ := (SortedCode.mkLift_valRel _ x).mp hRelLift
      cases hEq
      exact ⟨.lower hEvV, hRelIn⟩
  termination_by sizeOf n

  public theorem EvalValListSem.toEvalValList {prog : CProgram} {Δ : DefTable
      prog}
      {lvl : Nat} {ρ : Nat → SemEntry prog}
      {vs : List Val} {es : List (SemEntry prog)}
      (h : EvalValListSem prog Δ lvl ρ vs es) :
      EvalValList prog (semAssignCvals ρ) vs (semEnvCvals es) := by
    cases h with
    | nil => exact .nil
    | cons hV _ _ hR => exact .cons hV.toEvalVal.1 hR.toEvalValList
  termination_by sizeOf vs
end

public theorem EvalValSem.toEvalVal {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val} {T : SemTy prog}
    {sv : SemVal T} {c : CVal}
    (h : EvalValSem prog Δ lvl ρ v T sv c) :
    EvalVal prog (semAssignCvals ρ) v c ∧ T.toSemType.valRel c sv := by
  obtain ⟨_, _, hRaw, hT, hV⟩ := h
  obtain ⟨hEv, hRel⟩ := hRaw.toEvalVal
  exact ⟨hEv, (SemValEquiv.valRelIff hT hV _).mp hRel⟩

-- Helper lookups and `boolNotVal` / `neZeroVal` / `fstVal` / `sndVal` /
-- `lowerVal` soundness.
public theorem evalValListSem_lookup {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog}
    {env : List Val} {sEnv : List (SemEntry prog)} {ix : Nat} {v : Val} {e :
      SemEntry prog}
    (hEnv : EvalValListSem prog Δ lvl ρ env sEnv)
    (hV : env[ix]? = some v) (hE : sEnv[ix]? = some e) :
    EvalValSem prog Δ lvl ρ v e.ty e.sv e.cval := by
  cases hEnv with
  | nil => simp at hV
  | cons hv hT hVv hRest =>
    cases ix with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hV hE
      subst hV; subst hE; exact ⟨_, _, hv, hT, hVv⟩
    | succ ix' =>
      simp only [List.getElem?_cons_succ] at hV hE
      exact evalValListSem_lookup hRest hV hE

public theorem evalValSem_to_neu {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {n : Neutral} {T : SemTy prog}
    {sv : SemVal T} {c : CVal}
    (hNotProp : ¬ IsPropTy T)
    (h : EvalValSem prog Δ lvl ρ (.neu n) T sv c) :
    ∃ (T0 : SemTy prog) (sv0 : SemVal T0),
      EvalNeuSem prog Δ lvl ρ n T0 sv0 c ∧
      SemTyEquiv T0 T ∧ SemValEquiv T0 T sv0 sv := by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := h
  cases hRaw with
  | ofProp _ _ => exact False.elim (hNotProp ⟨_, SemTyEquiv.symm hT⟩)
  | neu hN => exact ⟨T0, sv0, hN, hT, hV⟩

private theorem evalPureCVal_not_lt {ty : IntType}
    {lv rv : BitVec ty.width.bits} {b : Bool}
    (h : evalPureCVal .lt ⟨ty, lv⟩ ⟨ty, rv⟩ = .bool b) :
    evalPureCVal .le ⟨ty, rv⟩ ⟨ty, lv⟩ = .bool (!b) := by
  have hMap := IntVal.not_lt?_eq_le? ⟨ty, lv⟩ ⟨ty, rv⟩
  have hLt := IntVal.lt?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl
  have hLe := IntVal.le?_eq_some (a := ⟨ty, rv⟩) (b := ⟨ty, lv⟩) rfl
  simp only [evalPureCVal, hLt, CVal.bool.injEq] at h
  subst h
  rw [hLt, hLe, Option.map_some, Option.some.injEq] at hMap
  simp [evalPureCVal, hLe, hMap]

private theorem evalPureCVal_not_le {ty : IntType}
    {lv rv : BitVec ty.width.bits} {b : Bool}
    (h : evalPureCVal .le ⟨ty, lv⟩ ⟨ty, rv⟩ = .bool b) :
    evalPureCVal .lt ⟨ty, rv⟩ ⟨ty, lv⟩ = .bool (!b) := by
  have hMap := IntVal.not_le?_eq_lt? ⟨ty, lv⟩ ⟨ty, rv⟩
  have hLe := IntVal.le?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl
  have hLt := IntVal.lt?_eq_some (a := ⟨ty, rv⟩) (b := ⟨ty, lv⟩) rfl
  simp only [evalPureCVal, hLe, CVal.bool.injEq] at h
  subst h
  rw [hLe, hLt, Option.map_some, Option.some.injEq] at hMap
  simp [evalPureCVal, hLt, hMap]

public theorem evalValSem_boolNotVal {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {v : Val} {b : Bool}
    (h : EvalValSem prog Δ lvl ρ v SemTy.bool (SemVal.mkBool b) (.bool b)) :
    EvalValSem prog Δ lvl ρ (boolNotVal v) SemTy.bool (SemVal.mkBool (!b))
      (.bool (!b)) := by
  have hEv : EvalVal prog (semAssignCvals ρ) v (.bool b) := h.toEvalVal.1
  cases v with
  | boolLit b' =>
    cases hEv
    exact EvalValSem.ofRaw (.boolLit (!b))
  | neu n =>
    obtain ⟨T0, sv0, hN, hT0, hV0⟩ := evalValSem_to_neu not_isPropTy_bool h
    have mkFallback : EvalValSem prog Δ lvl ρ
        (.neu (.boolRec ⟨[], .boolTy⟩ n ⟨[], .boolLit false⟩ ⟨[], .boolLit
          true⟩))
        SemTy.bool (SemVal.mkBool (!b)) (.bool (!b)) := by
      cases b with
      | true =>
        exact EvalValSem.ofRaw (.neu (.boolRecTrue (M := fun _ =>
          sortedBool prog) .nil
          (fun _ _ _ => SEval.ofRaw (.boolTy _))
          hN hT0 hV0 .nil (SEval.ofRaw (.boolLit _ false))))
      | false =>
        exact EvalValSem.ofRaw (.neu (.boolRecFalse (M := fun _ =>
          sortedBool prog) .nil
          (fun _ _ _ =>
            SEval.ofRaw (.boolTy _)) hN hT0 hV0 .nil (SEval.ofRaw (.boolLit _
            true))))
    cases n with
    | primBin op ty l r =>
      cases hN with
      | @primBinCmp _ _ _ _ lv rv _ _ _ _ _ hOp hL hTl hVl hR hTr hVr =>
        cases op with
        | wrappingAdd =>
          have hAdd :=
            IntVal.wrappingAdd?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl
          simp [evalPureCVal, hAdd] at hOp
        | wrappingSub =>
          have hSub :=
            IntVal.wrappingSub?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl
          simp [evalPureCVal, hSub] at hOp
        | wrappingMul =>
          have hMul :=
            IntVal.wrappingMul?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl
          simp [evalPureCVal, hMul] at hOp
        | eq =>
          rw [evalPureCVal_eq_iff_beq
            (a := IntVal.mk ty lv) (b := IntVal.mk ty rv) rfl] at hOp
          cases CVal.bool.inj hOp
          have hNeg : evalPureCVal .ne (IntVal.mk ty lv) (IntVal.mk ty rv) =
              .bool (!(IntVal.mk ty lv == IntVal.mk ty rv)) := by
            rw [evalPureCVal_ne_iff_bne
              (a := IntVal.mk ty lv) (b := IntVal.mk ty rv) rfl]
            simp [bne]
          exact EvalValSem.ofRaw (.neu (.primBinCmp hNeg hL hTl hVl hR hTr hVr))
        | ne =>
          rw [evalPureCVal_ne_iff_bne
            (a := IntVal.mk ty lv) (b := IntVal.mk ty rv) rfl] at hOp
          cases CVal.bool.inj hOp
          have hNeg : evalPureCVal .eq (IntVal.mk ty lv) (IntVal.mk ty rv) =
              .bool (!(IntVal.mk ty lv != IntVal.mk ty rv)) := by
            rw [evalPureCVal_eq_iff_beq
              (a := IntVal.mk ty lv) (b := IntVal.mk ty rv) rfl]
            simp [bne]
          exact EvalValSem.ofRaw (.neu (.primBinCmp hNeg hL hTl hVl hR hTr hVr))
        | lt =>
          exact EvalValSem.ofRaw
            (.neu (.primBinCmp (evalPureCVal_not_lt hOp) hR hTr hVr hL hTl hVl))
        | le =>
          exact EvalValSem.ofRaw
            (.neu (.primBinCmp (evalPureCVal_not_le hOp) hR hTr hVr hL hTl hVl))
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
                      | boolRecTrue _ _ hS hTs hVs _ hTB =>
                        have hEqB : b = false := by
                          have hC := hTB.toCEval
                          cases hC
                          have hEv0 := h.toEvalVal.1
                          cases hEv0 with
                          | neu hN0 =>
                            cases hN0 with
                            | boolRecTrue _ _ hT0' => cases hT0'; rfl
                            | boolRecFalse hS' _ _ =>
                                cases evalNeu_det hS.toEvalVal.1 hS'
                        subst hEqB
                        exact EvalValSem.cast (EvalValSem.ofRaw (.neu hS)) hTs
                          hVs
                      | boolRecFalse _ _ hS hTs hVs _ hEB =>
                        have hEqB : b = true := by
                          have hC := hEB.toCEval
                          cases hC
                          have hEv0 := h.toEvalVal.1
                          cases hEv0 with
                          | neu hN0 =>
                            cases hN0 with
                            | boolRecTrue hS' _ _ =>
                                cases evalNeu_det hS.toEvalVal.1 hS'
                            | boolRecFalse _ _ hE0' => cases hE0'; rfl
                        subst hEqB
                        exact EvalValSem.cast (EvalValSem.ofRaw (.neu hS)) hTs
                          hVs
                    | false => exact mkFallback
                  | _ => exact mkFallback
              | true => exact mkFallback
            | _ => exact mkFallback
        | _ => exact mkFallback
    | _ => exact mkFallback
  | _ => cases hEv

public theorem evalValSem_neIntVal {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {ty : IntType} {v : Val}
    {w : BitVec ty.width.bits} {c : IntVal} (hc : c.ty = ty)
    (h : EvalValSem prog Δ lvl ρ v (SemTy.int ty) (SemVal.mkInt w)
      (.intLit ⟨ty, w⟩)) :
    EvalValSem prog Δ lvl ρ (neIntVal ty v c) SemTy.bool
      (SemVal.mkBool (⟨ty, w⟩ != c)) (.bool (⟨ty, w⟩ != c)) := by
  have hEv := h.toEvalVal.1
  cases c with | mk tc bc =>
  have hTyEq : tc = ty := hc
  subst tc
  cases v with
  | intLit n =>
    cases hEv
    have hNe : IntVal.ne? (IntVal.mk ty w) (IntVal.mk ty bc) =
        some (IntVal.mk ty w != IntVal.mk ty bc) := by
      have hEq := IntVal.ne?_eq_some
        (a := IntVal.mk ty w) (b := IntVal.mk ty bc) rfl
      rw [hEq]
      congr 1
      apply Bool.eq_iff_iff.mpr
      have hIff := IntVal.ne?_iff (IntVal.mk ty w) (IntVal.mk ty bc)
      rw [hEq, Option.some.injEq] at hIff
      simpa [bne_iff_ne] using hIff
    simp only [neIntVal, hNe]
    exact EvalValSem.ofRaw (.boolLit _)
  | neu n =>
    obtain ⟨T0, sv0, hRaw, hT, hV⟩ := h
    exact EvalValSem.ofRaw (.neu (.primBinCmp (op := .ne)
      (evalPureCVal_ne_iff_bne rfl)
      hRaw hT hV (.intLit ⟨ty, bc⟩) (SemTyEquiv.refl _)
      (SemValEquiv.refl _ _)))
  | _ => cases hEv

public theorem evalValSem_neZeroVal {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {ty : IntType} {v : Val}
    {w : BitVec ty.width.bits}
    (h : EvalValSem prog Δ lvl ρ v (SemTy.int ty) (SemVal.mkInt w)
      (.intLit ⟨ty, w⟩)) :
    EvalValSem prog Δ lvl ρ (neZeroVal ty v) SemTy.bool
      (SemVal.mkBool (!(IntVal.isZero ⟨ty, w⟩)))
      (.bool (!(IntVal.isZero ⟨ty, w⟩))) := by
  have hNe := evalValSem_neIntVal (IntVal.zero_ty ty) h
  have hEqBool : (IntVal.mk ty w != IntVal.zero ty) =
      (!(IntVal.isZero ⟨ty, w⟩)) := by
    apply Bool.eq_iff_iff.mpr
    have hIff := IntVal.isZero_iff ⟨ty, w⟩
    simp only [bne_iff_ne, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
    exact not_congr hIff.symm
  simpa [neZeroVal, hEqBool] using hNe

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
        (!(IntVal.isMin ⟨ty, lv⟩)) := by
      apply Bool.eq_iff_iff.mpr
      have hIff := IntVal.isMin_iff ⟨ty, lv⟩ hSgn
      simp only [bne_iff_ne, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
      exact not_congr hIff.symm
    have hRNeg : (IntVal.mk ty rv != IntVal.negOne ty) =
        (!(IntVal.isNegOne ⟨ty, rv⟩)) := by
      apply Bool.eq_iff_iff.mpr
      have hIff := IntVal.isNegOne_iff ⟨ty, rv⟩
      simp only [bne_iff_ne, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
      exact not_congr hIff.symm
    have hOvEq : (!IntVal.isDivOverflow ⟨ty, lv⟩ ⟨ty, rv⟩) =
        (!(IntVal.isMin ⟨ty, lv⟩) || !(IntVal.isNegOne ⟨ty, rv⟩)) := by
      simp [IntVal.isDivOverflow, hSgn, Bool.not_and]
    rw [hOvEq]
    simp only [Bool.not_true]
    have hL := evalValSem_neIntVal (IntVal.minVal_ty ty) hl
    have hR := evalValSem_neIntVal (IntVal.negOne_ty ty) hr
    rw [hLMin] at hL
    rw [hRNeg] at hR
    cases hRV : neIntVal ty rVal (IntVal.negOne ty) with
    | boolLit rb =>
      rw [hRV] at hR
      have hREv := hR.toEvalVal.1
      cases hREv
      cases hBN : !(IntVal.isNegOne ⟨ty, rv⟩)
      · simp only [Bool.or_false]
        cases hLV : neIntVal ty lVal (IntVal.minVal ty) with
        | boolLit lb =>
          rw [hLV] at hL
          have hLEv := hL.toEvalVal.1
          cases hLEv
          cases !(IntVal.isMin ⟨ty, lv⟩) <;> exact EvalValSem.ofRaw (.boolLit _)
        | neu ln =>
          rw [hLV] at hL; exact hL
        | _ => rw [hLV] at hL; cases hL.toEvalVal.1
      · simp only [Bool.or_true]
        cases hLV : neIntVal ty lVal (IntVal.minVal ty) with
        | boolLit lb =>
          cases lb <;> exact EvalValSem.ofRaw (.boolLit true)
        | _ => exact EvalValSem.ofRaw (.boolLit true)
    | neu rn =>
      rw [hRV] at hR
      cases hLV : neIntVal ty lVal (IntVal.minVal ty) with
      | boolLit lb =>
        rw [hLV] at hL
        have hLEv := hL.toEvalVal.1
        cases hLEv
        cases hAN : !(IntVal.isMin ⟨ty, lv⟩)
        · simp only [Bool.false_or]; exact hR
        · simp only [Bool.true_or]; exact EvalValSem.ofRaw (.boolLit true)
      | neu ln =>
        rw [hLV] at hL
        obtain ⟨T0, sv0, hLN, hT0, hV0⟩ :=
          evalValSem_to_neu not_isPropTy_bool hL
        cases hMin : !(IntVal.isMin ⟨ty, lv⟩)
        · simp only [Bool.false_or]
          have hVar1 : SEval prog Δ
              [⟨SemTy.prop (SemProp.isTrue true), SemVal.mkIsTrue rfl,
                .trueIntro, trivial⟩,
                ⟨SemTy.int ty, SemVal.mkInt rv, .intLit ⟨ty, rv⟩,
                  hr.toEvalVal.2⟩]
              (.var 1) (SemTy.int ty) (SemVal.mkInt rv) (.intLit ⟨ty, rv⟩) :=
            SEval.ofRaw (.var (e := ⟨SemTy.int ty, SemVal.mkInt rv,
              .intLit ⟨ty, rv⟩, hr.toEvalVal.2⟩) rfl)
          have hNeg1 : SEval prog Δ
              [⟨SemTy.prop (SemProp.isTrue true), SemVal.mkIsTrue rfl,
                .trueIntro, trivial⟩,
                ⟨SemTy.int ty, SemVal.mkInt rv, .intLit ⟨ty, rv⟩,
                  hr.toEvalVal.2⟩]
              (.intLit (IntVal.negOne ty)) (SemTy.int ty)
              (SemVal.mkInt (BitVec.allOnes ty.width.bits))
              (.intLit (IntVal.negOne ty)) :=
            SEval.ofRaw (.intLit _ (IntVal.negOne ty))
          obtain ⟨_, _, hRVar, hTVar, hVVar⟩ := hVar1
          obtain ⟨_, _, hRNeg1, hTNeg1, hVNeg1⟩ := hNeg1
          have hOp : evalPureCVal .ne ⟨ty, rv⟩ (IntVal.negOne ty) =
              .bool (!(IntVal.isNegOne ⟨ty, rv⟩)) := by
            rw [evalPureCVal_ne_iff_bne (IntVal.negOne_ty ty).symm, hRNeg]
          have hBody := SEval.ofRaw (.primBinCmp hOp hRVar hTVar hVVar
            hRNeg1 hTNeg1 hVNeg1)
          rw [hMin] at hLN hV0
          exact EvalValSem.ofRaw (.neu (.boolRecFalse (M := fun _ =>
            sortedBool prog) .nil (fun _ _ _ => SEval.ofRaw (.boolTy _))
            hLN hT0 hV0 (EvalValListSem.consSem hr .nil) hBody))
        · simp only [Bool.true_or]
          rw [hMin] at hLN hV0
          exact EvalValSem.ofRaw (.neu (.boolRecTrue (M := fun _ =>
            sortedBool prog) .nil (fun _ _ _ => SEval.ofRaw (.boolTy _))
            hLN hT0 hV0 .nil (SEval.ofRaw (.boolLit _ true))))
      | _ => rw [hLV] at hL; cases hL.toEvalVal.1
    | _ => rw [hRV] at hR; cases hR.toEvalVal.1

public theorem fstVal_sound_sem {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {m1 m2 : Mult}
    {sA sB : TySort} {A : SortedCode prog sA} {hA : sA ≠ .prop}
    {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
    {pv v : Val} {p : SemVal (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B))}
    {cA cB : CVal}
    (hFst : fstVal m1 m2 pv = .ok v)
    (hP : EvalValSem prog Δ lvl ρ pv
      (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B)) p (.pair m1 m2 cA
        cB)) :
    EvalValSem prog Δ lvl ρ v (SemTy.ofSorted A) (SortedCode.mkSigma_toPair p).1
      cA := by
  obtain ⟨T0, p0, hRaw, hTEq, hVEq⟩ := hP
  cases hRaw with
  | ofProp _ _ =>
    exact False.elim (not_isPropTy_sigma A hA B ⟨_, SemTyEquiv.symm hTEq⟩)
  | neu hN =>
    simp only [fstVal, Except.ok.injEq] at hFst; subst hFst
    exact EvalValSem.ofRaw (.neu (.fst hN hTEq hVEq))
  | @pair _ _ _ _ hA' aV bV cA' cB' _ _ _ _ A' B' a' b' hAEv hTa hVa _ _ _ =>
    simp only [fstVal, Except.ok.injEq] at hFst; subst hFst
    obtain ⟨_, _, hDomEq, _⟩ := SortedCode.mkSigma_equiv_inv hTEq
    obtain ⟨hFstV, _⟩ := SortedCode.mkSigma_valEq_proj hTEq hVEq
    rw [SortedCode.mkSigma_toPair_pair (m1 := m1) (m2 := m2) (hA :=
      hA') a' b'] at hFstV
    exact EvalValSem.cast ⟨_, _, hAEv, hTa, hVa⟩ hDomEq hFstV
  | _ => simp [fstVal] at hFst

public theorem sndVal_sound_sem {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {m1 m2 : Mult}
    {sA sB : TySort} {A : SortedCode prog sA} {hA : sA ≠ .prop}
    {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
    {pv v : Val} {p : SemVal (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B))}
    {cA cB : CVal}
    (hSnd : sndVal m1 m2 pv = .ok v)
    (hP : EvalValSem prog Δ lvl ρ pv
      (SemTy.ofSorted (SortedCode.mkSigma m1 m2 A hA B)) p (.pair m1 m2 cA
        cB)) :
    EvalValSem prog Δ lvl ρ v (SemTy.ofSorted (B (SortedCode.mkSigma_toPair
      p).1))
      (SortedCode.mkSigma_toPair p).2 cB := by
  obtain ⟨T0, p0, hRaw, hTEq, hVEq⟩ := hP
  cases hRaw with
  | ofProp _ _ =>
    exact False.elim (not_isPropTy_sigma A hA B ⟨_, SemTyEquiv.symm hTEq⟩)
  | neu hN =>
    simp only [sndVal, Except.ok.injEq] at hSnd; subst hSnd
    exact EvalValSem.ofRaw (.neu (.snd hN hTEq hVEq))
  | @pair _ _ _ _ hA' aV bV cA' cB' _ _ _ _ A' B' a' b' _ _ _ hBEv hTb hVb =>
    simp only [sndVal, Except.ok.injEq] at hSnd; subst hSnd
    obtain ⟨_, _, _, hCodEq⟩ := SortedCode.mkSigma_equiv_inv hTEq
    obtain ⟨hFstV, hSndV⟩ := SortedCode.mkSigma_valEq_proj hTEq hVEq
    rw [SortedCode.mkSigma_toPair_pair (m1 := m1) (m2 := m2) (hA :=
      hA') a' b'] at hFstV hSndV
    exact EvalValSem.cast ⟨_, _, hBEv, hTb, hVb⟩ (hCodEq a' _ hFstV) hSndV
  | _ => simp [sndVal] at hSnd

public theorem lowerVal_sound_sem {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {sA sO : TySort} {delta : Nat}
    {A : SortedCode prog sA} {hLift : TySort.liftSort delta sA = some sO}
    {vv v : Val} {x : SemVal (SemTy.ofSorted (SortedCode.mkLift delta A hLift))}
    {cIn : CVal}
    (hLow : lowerVal vv = .ok v)
    (hX : EvalValSem prog Δ lvl ρ vv
      (SemTy.ofSorted (SortedCode.mkLift delta A hLift)) x (.lift cIn)) :
    EvalValSem prog Δ lvl ρ v (SemTy.ofSorted A) (SortedCode.mkLift_down x)
      cIn := by
  obtain ⟨T0, x0, hRaw, hTEq, hVEq⟩ := hX
  cases hRaw with
  | ofProp _ _ =>
    exact False.elim (not_isPropTy_lift delta A hLift ⟨_, SemTyEquiv.symm hTEq⟩)
  | neu hN =>
    simp only [lowerVal, Except.ok.injEq] at hLow; subst hLow
    exact EvalValSem.ofRaw (.neu (.lower hN hTEq hVEq))
  | @lift _ _ delta' _ _ _ _ A' hLift' a' hVEv hTv hVv =>
    simp only [lowerVal, Except.ok.injEq] at hLow; subst hLow
    have hInEq := SortedCode.mkLift_equiv_inv hTEq
    have hDownV := SortedCode.mkLift_valEq_down hTEq hVEq
    rw [SortedCode.mkLift_down_up delta' hLift' a'] at hDownV
    exact EvalValSem.cast ⟨_, _, hVEv, hTv, hVv⟩ hInEq hDownV
  | _ => simp [lowerVal] at hLow

public theorem SEval.inv_boolLit {prog : CProgram} {Δ : DefTable prog}
    {sEnv : List (SemEntry prog)} {b : Bool} {T : SemTy prog} {sv : SemVal T}
      {c : CVal}
    (h : SEval prog Δ sEnv (.boolLit b) T sv c) :
    SemTyEquiv SemTy.bool T ∧ SemValEquiv SemTy.bool T (SemVal.mkBool b) sv ∧
      c = .bool b := by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := h
  cases hRaw with
  | boolLit => exact ⟨hT, hV, rfl⟩

mutual
  /-- Semantic NbE evaluation soundness: `Fun.Core.eval` preserves `SEval`. -/
  public theorem eval_sound_sem {fuel : Nat} {prog : CProgram} {Δ : DefTable
      prog}
      (hDefValid : DefTableValid prog Δ)
      {lvl : Nat} {ρ : Nat → SemEntry prog}
      {env : List Val} {sEnv : List (SemEntry prog)}
      {t : Term} {v : Val} {T : SemTy prog} {sv : SemVal T} {c : CVal}
      (hEval : Fun.Core.eval fuel prog env t = .ok v)
      (hEnv : EvalValListSem prog Δ lvl ρ env sEnv)
      (hSEval : SEval prog Δ sEnv t T sv c) :
      EvalValSem prog Δ lvl ρ v T sv c := by
    obtain ⟨T0, sv0, hRaw, hTOut, hVOut⟩ := hSEval
    refine EvalValSem.cast ?_ hTOut hVOut
    cases fuel with
    | zero => simp [Fun.Core.eval] at hEval
    | succ fuel' =>
      cases hRaw with
      | space0 =>
        simp only [Fun.Core.eval,
          Except.ok.injEq] at hEval; subst hEval; exact EvalValSem.ofRaw .space0
      | space1 =>
        simp only [Fun.Core.eval,
          Except.ok.injEq] at hEval; subst hEval; exact EvalValSem.ofRaw .space1
      | prop =>
        simp only [Fun.Core.eval,
          Except.ok.injEq] at hEval; subst hEval; exact EvalValSem.ofRaw .prop
      | intTy _ ty =>
        simp only [Fun.Core.eval,
          Except.ok.injEq] at hEval; subst hEval; exact EvalValSem.ofRaw
          (.intTy ty)
      | unitTy =>
        simp only [Fun.Core.eval,
          Except.ok.injEq] at hEval; subst hEval; exact EvalValSem.ofRaw .unitTy
      | boolTy =>
        simp only [Fun.Core.eval,
          Except.ok.injEq] at hEval; subst hEval; exact EvalValSem.ofRaw .boolTy
      | neverTy =>
        simp only [Fun.Core.eval,
          Except.ok.injEq] at hEval; subst hEval; exact
          EvalValSem.ofRaw .neverTy
      | unitLit =>
        simp only [Fun.Core.eval,
          Except.ok.injEq] at hEval; subst hEval; exact
          EvalValSem.ofRaw .unitLit
      | boolLit _ b =>
        simp only [Fun.Core.eval,
          Except.ok.injEq] at hEval; subst hEval; exact EvalValSem.ofRaw
          (.boolLit b)
      | intLit _ v =>
        simp only [Fun.Core.eval,
          Except.ok.injEq] at hEval; subst hEval; exact EvalValSem.ofRaw
          (.intLit v)
      | trueIntro =>
        simp only [Fun.Core.eval,
          Except.ok.injEq] at hEval; subst hEval; exact
          EvalValSem.ofRaw .trueIntro
      | isTrue hC hTc hVc =>
        unfold Fun.Core.eval at hEval
        obtain ⟨cV, hCEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        obtain ⟨Tc', sc', hRawC, hTc', hVc'⟩ :=
          eval_sound_sem hDefValid hCEv hEnv ⟨_, _, hC, hTc, hVc⟩
        exact EvalValSem.ofRaw (.isTrue hRawC hTc' hVc')
      | @var _ ix _ hGet =>
        unfold Fun.Core.eval at hEval
        cases hV : env[ix]? with
        | none => simp [hV] at hEval
        | some v' =>
          simp only [hV, Except.ok.injEq] at hEval; subst hEval
          exact evalValListSem_lookup hEnv hV hGet
      | @defRef _ id d e hDef hPure hDelta hBody =>
        unfold Fun.Core.eval at hEval
        simp only [hDef] at hEval
        split at hEval
        · obtain ⟨d', hDef', _, hSEvDef, _⟩ := hDefValid id e hDelta
          have hdEq := Option.some.inj (hDef.symm.trans hDef')
          subst hdEq
          exact eval_sound_sem hDefValid hEval .nil hSEvDef
        · cases hEval
          exact EvalValSem.ofRaw (.neu (.defRef hDef hPure hDelta hBody))
      | pi hDom hTd hVd hCod hTc hVc =>
        unfold Fun.Core.eval at hEval
        obtain ⟨domV, hDomEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        obtain ⟨Td', sd', hRawD, hTd', hVd'⟩ :=
          eval_sound_sem hDefValid hDomEv hEnv ⟨_, _, hDom, hTd, hVd⟩
        exact EvalValSem.ofRaw (.pi hRawD hTd' hVd' hEnv
          (fun a cA hRel => ⟨_, _, hCod a cA hRel, hTc a cA hRel,
            hVc a cA hRel⟩))
      | lam hBody hTb hVb =>
        simp only [Fun.Core.eval, Except.ok.injEq] at hEval; subst hEval
        exact EvalValSem.ofRaw (.lam hEnv
          (fun a cA hRel => ⟨_, _, hBody a cA hRel, hTb a cA hRel,
            hVb a cA hRel⟩))
      | app hFn hTf hVf hArg hTa hVa hBody =>
        unfold Fun.Core.eval at hEval
        obtain ⟨fnV, hFnEv, h1⟩ := except_bind_ok hEval
        obtain ⟨argV, hArgEv, hApp⟩ := except_bind_ok h1
        exact applyVal_sound_sem hDefValid hApp
          (eval_sound_sem hDefValid hFnEv hEnv ⟨_, _, hFn, hTf, hVf⟩)
          (eval_sound_sem hDefValid hArgEv hEnv ⟨_, _, hArg, hTa, hVa⟩) hBody
      | letIn hVal hTv hVv hRel hBody =>
        unfold Fun.Core.eval at hEval
        obtain ⟨valV, hValEv, hBodyEv⟩ := except_bind_ok hEval
        exact eval_sound_sem hDefValid hBodyEv
          (EvalValListSem.consSem (eval_sound_sem hDefValid hValEv hEnv ⟨_, _,
            hVal, hTv, hVv⟩) hEnv)
          (SEval.ofRaw hBody)
      | @primBinInt _ op ty _ _ lv rv res _ _ _ _ hOp hL hTl hVl hR hTr hVr =>
        unfold Fun.Core.eval at hEval
        obtain ⟨lV, hLEv, h1⟩ := except_bind_ok hEval
        obtain ⟨rV, hREv, h2⟩ := except_bind_ok h1
        have hEL := eval_sound_sem hDefValid hLEv hEnv ⟨_, _, hL, hTl, hVl⟩
        have hER := eval_sound_sem hDefValid hREv hEnv ⟨_, _, hR, hTr, hVr⟩
        cases lV with
        | intLit a' =>
          cases rV with
          | intLit b' =>
            cases hEL.toEvalVal.1; cases hER.toEvalVal.1
            simp only [evalPrimBin, beq_self_eq_true, Bool.and_self,
              ↓reduceIte] at h2
            cases op with
            | wrappingAdd =>
              have hAdd :=
                IntVal.wrappingAdd?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl
              rw [hAdd] at h2
              simp only [evalPureCVal, hAdd, CVal.intLit.injEq] at hOp
              cases hOp; cases h2; exact EvalValSem.ofRaw (.intLit _)
            | wrappingSub =>
              have hSub :=
                IntVal.wrappingSub?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl
              rw [hSub] at h2
              simp only [evalPureCVal, hSub, CVal.intLit.injEq] at hOp
              cases hOp; cases h2; exact EvalValSem.ofRaw (.intLit _)
            | wrappingMul =>
              have hMul :=
                IntVal.wrappingMul?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl
              rw [hMul] at h2
              simp only [evalPureCVal, hMul, CVal.intLit.injEq] at hOp
              cases hOp; cases h2; exact EvalValSem.ofRaw (.intLit _)
            | eq =>
              simp [evalPureCVal,
                IntVal.eq?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl] at hOp
            | ne =>
              simp [evalPureCVal,
                IntVal.ne?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl] at hOp
            | lt =>
              simp [evalPureCVal,
                IntVal.lt?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl] at hOp
            | le =>
              simp [evalPureCVal,
                IntVal.le?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl] at hOp
          | _ =>
            simp only [Except.ok.injEq] at h2; subst h2
            obtain ⟨_, _, hRL, hTL, hVL⟩ := hEL
            obtain ⟨_, _, hRR, hTR, hVR⟩ := hER
            exact EvalValSem.ofRaw (.neu (.primBinInt hOp hRL hTL hVL hRR hTR
              hVR))
        | _ =>
          simp only [Except.ok.injEq] at h2; subst h2
          obtain ⟨_, _, hRL, hTL, hVL⟩ := hEL
          obtain ⟨_, _, hRR, hTR, hVR⟩ := hER
          exact EvalValSem.ofRaw (.neu (.primBinInt hOp hRL hTL hVL hRR hTR
            hVR))
      | @primBinCmp _ op ty _ _ lv rv b _ _ _ _ hOp hL hTl hVl hR hTr hVr =>
        unfold Fun.Core.eval at hEval
        obtain ⟨lV, hLEv, h1⟩ := except_bind_ok hEval
        obtain ⟨rV, hREv, h2⟩ := except_bind_ok h1
        have hEL := eval_sound_sem hDefValid hLEv hEnv ⟨_, _, hL, hTl, hVl⟩
        have hER := eval_sound_sem hDefValid hREv hEnv ⟨_, _, hR, hTr, hVr⟩
        cases lV with
        | intLit a' =>
          cases rV with
          | intLit b' =>
            cases hEL.toEvalVal.1; cases hER.toEvalVal.1
            simp only [evalPrimBin, beq_self_eq_true, Bool.and_self,
              ↓reduceIte] at h2
            cases op
            · have hAdd :=
                IntVal.wrappingAdd?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl
              simp [evalPureCVal, hAdd] at hOp
            · have hSub :=
                IntVal.wrappingSub?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl
              simp [evalPureCVal, hSub] at hOp
            · have hMul :=
                IntVal.wrappingMul?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl
              simp [evalPureCVal, hMul] at hOp
            · have hEq :=
                IntVal.eq?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl
              rw [hEq] at h2
              simp only [evalPureCVal, hEq, CVal.bool.injEq] at hOp
              subst hOp; cases h2; exact EvalValSem.ofRaw (.boolLit _)
            · have hNe :=
                IntVal.ne?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl
              rw [hNe] at h2
              simp only [evalPureCVal, hNe, CVal.bool.injEq] at hOp
              subst hOp; cases h2; exact EvalValSem.ofRaw (.boolLit _)
            · have hLt :=
                IntVal.lt?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl
              rw [hLt] at h2
              simp only [evalPureCVal, hLt, CVal.bool.injEq] at hOp
              subst hOp; cases h2; exact EvalValSem.ofRaw (.boolLit _)
            · have hLe :=
                IntVal.le?_eq_some (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl
              rw [hLe] at h2
              simp only [evalPureCVal, hLe, CVal.bool.injEq] at hOp
              subst hOp; cases h2; exact EvalValSem.ofRaw (.boolLit _)
          | _ =>
            simp only [Except.ok.injEq] at h2; subst h2
            obtain ⟨_, _, hRL, hTL, hVL⟩ := hEL
            obtain ⟨_, _, hRR, hTR, hVR⟩ := hER
            exact EvalValSem.ofRaw (.neu (.primBinCmp hOp hRL hTL hVL hRR hTR
              hVR))
        | _ =>
          simp only [Except.ok.injEq] at h2; subst h2
          obtain ⟨_, _, hRL, hTL, hVL⟩ := hEL
          obtain ⟨_, _, hRR, hTR, hVR⟩ := hER
          exact EvalValSem.ofRaw (.neu (.primBinCmp hOp hRL hTL hVL hRR hTR
            hVR))
      | @divUnchecked _ op ty _ _ _ _ lv rv _ _ _ _ _ _ _ _ _ _ _ _ hL hTl hVl
          hR hTr hVr hNz hTnz hVnz hNov hTnov hVnov hZ hOv =>
        unfold Fun.Core.eval at hEval
        obtain ⟨lV, hLEv, h1⟩ := except_bind_ok hEval
        obtain ⟨rV, hREv, h2⟩ := except_bind_ok h1
        obtain ⟨nzV, hNzEv, h3⟩ := except_bind_ok h2
        obtain ⟨novV, hNovEv, h4⟩ := except_bind_ok h3
        have hEL := eval_sound_sem hDefValid hLEv hEnv ⟨_, _, hL, hTl, hVl⟩
        have hER := eval_sound_sem hDefValid hREv hEnv ⟨_, _, hR, hTr, hVr⟩
        have hENz := eval_sound_sem hDefValid hNzEv hEnv ⟨_, _, hNz, hTnz, hVnz⟩
        have hENov := eval_sound_sem hDefValid hNovEv hEnv
          ⟨_, _, hNov, hTnov, hVnov⟩
        cases lV with
        | intLit a' =>
          cases rV with
          | intLit b' =>
            cases hEL.toEvalVal.1; cases hER.toEvalVal.1
            have hCond : (ty == ty && ty == ty && !(IntVal.mk ty rv).isZero &&
                !IntVal.isDivOverflow ⟨ty, lv⟩ ⟨ty, rv⟩) = true := by
              simp [hZ, hOv]
            cases op with
            | div =>
              have hDiv : IntVal.div? ⟨ty, lv⟩ ⟨ty, rv⟩ =
                  some ⟨ty, evalBitVecDivOp .div ty lv rv⟩ := by
                simp [evalBitVecDivOp, IntVal.div?, IntVal.castBits]
              simp only [hCond, ↓reduceIte, hDiv, Except.ok.injEq] at h4
              subst h4
              exact EvalValSem.ofRaw (.intLit _)
            | rem =>
              have hRem : IntVal.rem? ⟨ty, lv⟩ ⟨ty, rv⟩ =
                  some ⟨ty, evalBitVecDivOp .rem ty lv rv⟩ := by
                simp [evalBitVecDivOp, IntVal.rem?, IntVal.castBits]
              simp only [hCond, ↓reduceIte, hRem, Except.ok.injEq] at h4
              subst h4
              exact EvalValSem.ofRaw (.intLit _)
          | _ =>
            cases h4
            obtain ⟨_, _, hRL, hTL, hVL⟩ := hEL
            obtain ⟨_, _, hRR, hTR, hVR⟩ := hER
            obtain ⟨_, _, hRNz, hTNz, hVNz⟩ := hENz
            obtain ⟨_, _, hRNov, hTNov, hVNov⟩ := hENov
            exact EvalValSem.ofRaw (.neu (.divUnchecked hRL hTL hVL hRR hTR hVR
              hRNz hTNz hVNz hRNov hTNov hVNov hZ hOv))
        | _ =>
          cases h4
          obtain ⟨_, _, hRL, hTL, hVL⟩ := hEL
          obtain ⟨_, _, hRR, hTR, hVR⟩ := hER
          obtain ⟨_, _, hRNz, hTNz, hVNz⟩ := hENz
          obtain ⟨_, _, hRNov, hTNov, hVNov⟩ := hENov
          exact EvalValSem.ofRaw (.neu (.divUnchecked hRL hTL hVL hRR hTR hVR
            hRNz hTNz hVNz hRNov hTNov hVNov hZ hOv))
      | sigma hA hTa hVa hB hTb hVb =>
        unfold Fun.Core.eval at hEval
        obtain ⟨aV, hAEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        obtain ⟨Ta', sa', hRawA, hTa', hVa'⟩ :=
          eval_sound_sem hDefValid hAEv hEnv ⟨_, _, hA, hTa, hVa⟩
        exact EvalValSem.ofRaw (.sigma hRawA hTa' hVa' hEnv
          (fun a cA hRel => ⟨_, _, hB a cA hRel, hTb a cA hRel, hVb a cA hRel⟩))
      | pair hA hTa hVa hB hTb hVb =>
        unfold Fun.Core.eval at hEval
        obtain ⟨aV, hAEv, h1⟩ := except_bind_ok hEval
        obtain ⟨bV, hBEv, hOk⟩ := except_bind_ok h1
        cases hOk
        obtain ⟨_, _, hRawA, hTa', hVa'⟩ :=
          eval_sound_sem hDefValid hAEv hEnv ⟨_, _, hA, hTa, hVa⟩
        obtain ⟨_, _, hRawB, hTb', hVb'⟩ :=
          eval_sound_sem hDefValid hBEv hEnv ⟨_, _, hB, hTb, hVb⟩
        exact EvalValSem.ofRaw (.pair hRawA hTa' hVa' hRawB hTb' hVb')
      | fst hP hTp hVp =>
        unfold Fun.Core.eval at hEval
        obtain ⟨pV, hPEv, hFst⟩ := except_bind_ok hEval
        exact fstVal_sound_sem hFst
          (eval_sound_sem hDefValid hPEv hEnv ⟨_, _, hP, hTp, hVp⟩)
      | snd hP hTp hVp =>
        unfold Fun.Core.eval at hEval
        obtain ⟨pV, hPEv, hSnd⟩ := except_bind_ok hEval
        exact sndVal_sound_sem hSnd
          (eval_sound_sem hDefValid hPEv hEnv ⟨_, _, hP, hTp, hVp⟩)
      | liftTy hTy hTt hVt =>
        unfold Fun.Core.eval at hEval
        obtain ⟨tV, hTEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        obtain ⟨_, _, hRawT, hTt', hVt'⟩ :=
          eval_sound_sem hDefValid hTEv hEnv ⟨_, _, hTy, hTt, hVt⟩
        exact EvalValSem.ofRaw (.liftTy hRawT hTt' hVt')
      | lift hV hTv hVv =>
        unfold Fun.Core.eval at hEval
        obtain ⟨vV, hVEv, hOk⟩ := except_bind_ok hEval
        cases hOk
        obtain ⟨_, _, hRawV, hTv', hVv'⟩ :=
          eval_sound_sem hDefValid hVEv hEnv ⟨_, _, hV, hTv, hVv⟩
        exact EvalValSem.ofRaw (.lift hRawV hTv' hVv')
      | lower hV hTv hVv =>
        unfold Fun.Core.eval at hEval
        obtain ⟨vV, hVEv, hLow⟩ := except_bind_ok hEval
        exact lowerVal_sound_sem hLow
          (eval_sound_sem hDefValid hVEv hEnv ⟨_, _, hV, hTv, hVv⟩)
      | @unitRec _ _ _ _ _ _ _ _ s0 _ _ _ _ _ _ hM hTm hVm hS hTs hB hTb hVb =>
        unfold Fun.Core.eval at hEval
        obtain ⟨sV, hSEv, h1⟩ := except_bind_ok hEval
        obtain ⟨bV, hBEv, h2⟩ := except_bind_ok h1
        have hES := eval_sound_sem hDefValid hSEv hEnv ⟨_, _, hS, hTs, by
          obtain ⟨s', hs'⟩ := hTs.bij.surj SemVal.mkUnit
          have hEq :=
            SemTyEquiv.subsingleton_of_unit (SemTyEquiv.symm hTs) s0 s'
          rw [hEq]; exact hs'⟩
        have hEB := eval_sound_sem hDefValid hBEv hEnv ⟨_, _, hB, hTb, hVb⟩
        cases sV with
        | unitLit => simp only [Except.ok.injEq] at h2; subst h2; exact hEB
        | neu n =>
          simp only [Except.ok.injEq] at h2; subst h2
          obtain ⟨Ts', s0', hN, hTs', _⟩ :=
            evalValSem_to_neu not_isPropTy_unit hES
          obtain ⟨_, _, hRawB, hTb', hVb'⟩ := hEB
          exact EvalValSem.ofRaw (.neu (.unitRec hEnv
            (fun u cU hRel => ⟨_, _, hM u cU hRel, hTm u cU hRel,
              hVm u cU hRel⟩)
            hN hTs' hRawB hTb' hVb'))
        | _ => cases hES.toEvalVal.1
      | @boolRecTrue _ motive scrut tBr eBr sM M _ _ _ _ sv cT _ _ _ hM hTm hVm
          hS hTs hVs hT hTt hVt =>
        unfold Fun.Core.eval at hEval
        obtain ⟨sV, hSEv, h1⟩ := except_bind_ok hEval
        have hES := eval_sound_sem hDefValid hSEv hEnv ⟨_, _, hS, hTs, hVs⟩
        cases sV with
        | boolLit b =>
          cases hES.toEvalVal.1
          exact eval_sound_sem hDefValid h1
            (EvalValListSem.consSem (EvalValSem.ofRaw .trueIntro) hEnv) ⟨_, _,
              hT, hTt, hVt⟩
        | neu n =>
          obtain ⟨Ts', s0', hN, hTs', hVs'⟩ :=
            evalValSem_to_neu not_isPropTy_bool hES
          dsimp only at h1
          split at h1
          · cases h1
            obtain ⟨hEqT, hEqV, hEqC⟩ := SEval.inv_boolLit ⟨_, _, hT, hTt, hVt⟩
            subst hEqC
            exact EvalValSem.cast (evalValSem_boolNotVal hES) hEqT hEqV
          · cases h1
            exact EvalValSem.ofRaw (.neu (.boolRecTrue hEnv
              (fun b cB hRel => ⟨_, _, hM b cB hRel, hTm b cB hRel,
                hVm b cB hRel⟩)
              hN hTs' hVs' hEnv ⟨_, _, hT, hTt, hVt⟩))
        | _ => cases hES.toEvalVal.1
      | @boolRecFalse _ motive scrut tBr eBr sM M _ _ _ _ sv cE _ _ _ hM hTm hVm
          hS hTs hVs hE hTe hVe =>
        unfold Fun.Core.eval at hEval
        obtain ⟨sV, hSEv, h1⟩ := except_bind_ok hEval
        have hES := eval_sound_sem hDefValid hSEv hEnv ⟨_, _, hS, hTs, hVs⟩
        cases sV with
        | boolLit b =>
          cases hES.toEvalVal.1
          exact eval_sound_sem hDefValid h1
            (EvalValListSem.consSem (EvalValSem.ofRaw .trueIntro) hEnv) ⟨_, _,
              hE, hTe, hVe⟩
        | neu n =>
          obtain ⟨Ts', s0', hN, hTs', hVs'⟩ :=
            evalValSem_to_neu not_isPropTy_bool hES
          dsimp only at h1
          split at h1
          · cases h1
            obtain ⟨hEqT, hEqV, hEqC⟩ := SEval.inv_boolLit ⟨_, _, hE, hTe, hVe⟩
            subst hEqC
            exact EvalValSem.cast (evalValSem_boolNotVal hES) hEqT hEqV
          · cases h1
            exact EvalValSem.ofRaw (.neu (.boolRecFalse hEnv
              (fun b cB hRel => ⟨_, _, hM b cB hRel, hTm b cB hRel,
                hVm b cB hRel⟩)
              hN hTs' hVs' hEnv ⟨_, _, hE, hTe, hVe⟩))
        | _ => cases hES.toEvalVal.1
      | ann hIn =>
        unfold Fun.Core.eval at hEval
        exact eval_sound_sem hDefValid hEval hEnv (SEval.ofRaw hIn)
  termination_by (fuel, (0 : Nat))

  public theorem applyClosure_sound_sem {fuel : Nat} {prog : CProgram} {Δ :
      DefTable prog}
      (hDefValid : DefTableValid prog Δ)
      {lvl : Nat} {ρ : Nat → SemEntry prog}
      {clEnv : List Val} {clBody : Term} {sEnv : List (SemEntry prog)}
      {argV v : Val} {Ta Tb : SemTy prog} {a : SemVal Ta} {b : SemVal Tb}
      {cA cRes : CVal} (hRel : Ta.toSemType.valRel cA a)
      (hApp : applyClosure fuel prog ⟨clEnv, clBody⟩ argV = .ok v)
      (hEnv : EvalValListSem prog Δ lvl ρ clEnv sEnv)
      (hArg : EvalValSem prog Δ lvl ρ argV Ta a cA)
      (hBody : SEval prog Δ (⟨Ta, a, cA, hRel⟩ :: sEnv) clBody Tb b cRes) :
      EvalValSem prog Δ lvl ρ v Tb b cRes := by
    cases fuel with
    | zero => simp [applyClosure] at hApp
    | succ fuel' =>
      simp only [applyClosure] at hApp
      exact eval_sound_sem hDefValid hApp (EvalValListSem.consSem hArg hEnv)
        hBody
  termination_by (fuel, (0 : Nat))

  public theorem applyVal_sound_sem {fuel : Nat} {prog : CProgram} {Δ : DefTable
      prog}
      (hDefValid : DefTableValid prog Δ)
      {lvl : Nat} {ρ : Nat → SemEntry prog}
      {sA sB : TySort} {A : SortedCode prog sA}
      {B : SemVal (SemTy.ofSorted A) → SortedCode prog sB}
      {fnV argV v : Val} {f : SemVal (SemTy.ofSorted (SortedCode.mkPi A B))}
      {a : SemVal (SemTy.ofSorted A)} {cl : CClosure} {cA cRes : CVal}
      (hApp : applyVal fuel prog fnV argV = .ok v)
      (hFn : EvalValSem prog Δ lvl ρ fnV (SemTy.ofSorted (SortedCode.mkPi A B))
        f (.lam cl))
      (hArg : EvalValSem prog Δ lvl ρ argV (SemTy.ofSorted A) a cA)
      (hBody : CEval prog (cA :: cl.env) cl.body cRes) :
      EvalValSem prog Δ lvl ρ v (SemTy.ofSorted (B a)) (SortedCode.mkPi_app f a)
        cRes := by
    by_cases hPropB : IsPropTy (SemTy.ofSorted (B a))
    · obtain ⟨p, hPEq⟩ := hPropB
      have hRelFn : (SemTy.ofSorted (SortedCode.mkPi A B)).toSemType.valRel
        (.lam cl) f :=
        hFn.toEvalVal.2
      obtain ⟨cl', hClEq, hCl⟩ := (SortedCode.mkPi_valRel _ f).mp hRelFn
      cases hClEq
      obtain ⟨cRes', hEv', hRelRes⟩ := hCl a cA hArg.toEvalVal.2
      have hEq := CEval_det hBody hEv'
      subst hEq
      have hRelP : (SemTy.prop (prog := prog) p).toSemType.valRel cRes
          (hPEq.transport (SortedCode.mkPi_app f a)) :=
        (hPEq.bij.valRelIff _ _ (hPEq.transport_spec _) cRes).mp hRelRes
      exact EvalValSem.cast (EvalValSem.ofRaw (.ofProp (fun lvl' ρ' hLe hAg =>
        applyVal_sound_cval hApp (hFn.weaken hLe hAg).toEvalVal.1
          (hArg.weaken hLe hAg).toEvalVal.1 hBody) hRelP))
        (SemTyEquiv.symm hPEq) (SemValEquiv.symm hPEq (hPEq.transport_spec _))
    · have hNotPropPi : ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkPi A B)) :=
        not_isPropTy_pi A B a hPropB
      obtain ⟨T0, f0, hRawFn, hTEq, hVEq⟩ := hFn
      cases hRawFn with
      | ofProp _ _ =>
        exact False.elim (hNotPropPi ⟨_, SemTyEquiv.symm hTEq⟩)
      | neu hN =>
        simp only [applyVal, Except.ok.injEq] at hApp; subst hApp
        obtain ⟨Ta0, a0, hRawArg, hTa, hVa⟩ := hArg
        exact EvalValSem.ofRaw (.neu (.app hN hTEq hVEq hRawArg hTa hVa hBody))
      | @lam sA0 sB0 clEnv clBody sEnv A0 B0 f0 cRes0 hClEnv hClBody =>
        simp only [applyVal] at hApp
        have hNotProp0 : ¬ IsPropTy (SemTy.ofSorted (SortedCode.mkPi A0 B0)) :=
          fun hP => hNotPropPi (hP.of_equiv hTEq)
        obtain ⟨hDomEq, hCodEq⟩ :=
          SortedCode.mkPi_equiv_inv hNotPropPi (SemTyEquiv.symm hTEq)
        let a0 := hDomEq.transport a
        have hArgV : SemValEquiv (SemTy.ofSorted A) (SemTy.ofSorted A0) a a0 :=
          hDomEq.transport_spec a
        have hArg0 := EvalValSem.cast hArg hDomEq hArgV
        have hSEv0 := hClBody a0 cA hArg0.toEvalVal.2
        have hCEv0 := hSEv0.toCEval
        rw [CClosure.env_mk, CClosure.body_mk] at hBody
        have hCEq : cRes0 a0 cA hArg0.toEvalVal.2 = cRes :=
          CEval_det hCEv0 hBody
        rw [hCEq] at hSEv0
        have hRes0 := applyClosure_sound_sem hDefValid hArg0.toEvalVal.2
          hApp hClEnv hArg0 hSEv0
        have hCodEq' := SemTyEquiv.symm (hCodEq a a0 hArgV)
        have hAppV := SortedCode.mkPi_valEq_app hNotProp0 hTEq hVEq
          (SemValEquiv.symm hDomEq hArgV)
        exact EvalValSem.cast hRes0 hCodEq' hAppV
      | _ => simp [applyVal] at hApp
  termination_by (fuel, (1 : Nat))
  decreasing_by
    all_goals
      simp_wf
      try omega
end


-- Materialize `SemEntry.mk.congr_simp` here so downstream modules do not
-- regenerate it as a public declaration.
private theorem semEntry_mk_congr_probe {prog : CProgram} {T : SemTy prog}
    {sv : SemVal T} {c : CVal} {h : T.toSemType.valRel c sv} :
    SemEntry.mk T sv (id c) h = SemEntry.mk T sv c h := by
  simp only [id_eq]

end

end Proof.Core
