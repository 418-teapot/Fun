module

public import Fun.Core.Check
public import Proof.Core.Soundness.SemEval

namespace Proof.Core

open Fun.Common
open Fun.Core

noncomputable section

/-! ## Syntactic Universe Bound Preservation (`inferTerm_space_bound`) -/

@[expose] public def termSpaceLe (k : Nat) : Term → Prop
  | .space lvl => lvl ≤ k
  | .cap | .intTy _ | .unitTy | .unitLit | .boolTy | .boolLit _
  | .neverTy | .capRef _ | .var _ | .defRef _ | .intLit _
  | .prop | .trueIntro => True
  | .unitRec m s b => termSpaceLe k m ∧ termSpaceLe k s ∧ termSpaceLe k b
  | .boolRec m s t e => termSpaceLe k m ∧ termSpaceLe k s ∧ termSpaceLe k t ∧
      termSpaceLe k e
  | .neverRec m s => termSpaceLe k m ∧ termSpaceLe k s
  | .trapAbort _ c => termSpaceLe k c
  | .ann t ty => termSpaceLe k t ∧ termSpaceLe k ty
  | .pi _ _ a b | .sigma _ _ a b | .pair _ _ a b | .primBin _ _ a b =>
    termSpaceLe k a ∧ termSpaceLe k b
  | .app a b => termSpaceLe k a ∧ termSpaceLe k b
  | .lam b | .fst _ _ b | .snd _ _ b | .liftTy _ b | .lift b | .lower b
      | .isTrue b | .falseElim b =>
    termSpaceLe k b
  | .letIn _ ty v b => termSpaceLe k ty ∧ termSpaceLe k v ∧ termSpaceLe k b
  | .divUnchecked _ _ l r nz noOv =>
    termSpaceLe k l ∧ termSpaceLe k r ∧ termSpaceLe k nz ∧ termSpaceLe k noOv

public theorem termSpaceLe_of_maxSort {k : Nat} :
    ∀ {t : Term}, termMaxSort t ≤ k + 1 → termSpaceLe k t := by
  intro t
  induction t with
  | space lvl =>
    intro h; simp only [termMaxSort] at h; simp only [termSpaceLe]; omega
  | cap | intTy _ | unitTy | unitLit | boolTy | boolLit _
  | neverTy | capRef _ | var _ | defRef _ | intLit _
  | prop | trueIntro =>
    intro _; trivial
  | unitRec m s b ihm ihs ihb =>
    intro h; simp only [termMaxSort, Nat.max_le] at h
    exact ⟨ihm h.2.1, ihs h.2.2.1, ihb h.2.2.2⟩
  | boolRec m s t e ihm ihs iht ihe =>
    intro h; simp only [termMaxSort, Nat.max_le] at h
    exact ⟨ihm h.2.1, ihs h.2.2.1, iht h.2.2.2.1, ihe h.2.2.2.2⟩
  | neverRec m s ihm ihs =>
    intro h; simp only [termMaxSort, Nat.max_le] at h
    exact ⟨ihm h.2.1, ihs h.2.2⟩
  | trapAbort _ c ihc =>
    intro h; simp only [termMaxSort] at h; exact ihc h
  | ann t ty iht ihty =>
    intro h; simp only [termMaxSort, Nat.max_le] at h
    exact ⟨iht h.2.1, ihty h.2.2⟩
  | pi _ _ a b iha ihb | sigma _ _ a b iha ihb
  | pair _ _ a b iha ihb | primBin _ _ a b iha ihb =>
    intro h; simp only [termMaxSort, Nat.max_le] at h
    exact ⟨iha h.1, ihb h.2⟩
  | app a b iha ihb =>
    intro h; simp only [termMaxSort, Nat.max_le] at h
    exact ⟨iha h.2.1, ihb h.2.2⟩
  | lam b ihb | lift b ihb | isTrue b ihb | falseElim b ihb =>
    intro h; simp only [termMaxSort] at h; exact ihb h
  | fst _ _ b ihb | snd _ _ b ihb | lower b ihb =>
    intro h; simp only [termMaxSort, Nat.max_le] at h; exact ihb h.2
  | liftTy _ b ihb =>
    intro h; simp only [termMaxSort] at h; exact ihb (by omega)
  | letIn _ ty v b ihty ihv ihb =>
    intro h; simp only [termMaxSort, Nat.max_le] at h
    exact ⟨ihty h.2.1, ihv h.2.2.1, ihb h.2.2.2⟩
  | divUnchecked _ _ l r nz noOv ihl ihr ihnz ihnov =>
    intro h; simp only [termMaxSort, Nat.max_le] at h
    exact ⟨ihl h.1, ihr h.2.1, ihnz h.2.2.1, ihnov h.2.2.2⟩

public theorem termSpaceLe_wrapLams {k : Nat} {t : Term} (h : termSpaceLe k t) :
    ∀ n, termSpaceLe k (wrapLams n t)
  | 0 => h
  | n + 1 => termSpaceLe_wrapLams h n

public theorem foldl_max_ge (ps : List CParam) (init : Nat) :
    init ≤ ps.foldl (fun acc p => Nat.max acc (termMaxSort p.ty)) init ∧
    ∀ p ∈ ps, termMaxSort p.ty ≤ ps.foldl (fun acc p =>
      Nat.max acc (termMaxSort p.ty)) init := by
  induction ps generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons p ps ih =>
    simp only [List.foldl_cons]
    obtain ⟨hInit, hMem⟩ := ih (Nat.max init (termMaxSort p.ty))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) hInit, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact Nat.le_trans (Nat.le_max_right _ _) hInit
    · exact hMem q hq'

public theorem termSpaceLe_buildDefPi {k : Nat} {kind : PiKind} {ps : List
    CParam} {retTy : Term}
    (hPs : ∀ p ∈ ps, termSpaceLe k p.ty) (hRet : termSpaceLe k retTy) :
    termSpaceLe k (buildDefPi kind ps retTy) := by
  induction ps with
  | nil => exact hRet
  | cons p ps ih =>
    exact ⟨hPs p (List.mem_cons_self ..), ih (fun q hq =>
      hPs q (List.mem_cons_of_mem _ hq))⟩

public theorem progSpaceBounded_def {maxLvl : Nat} {prog : CProgram}
    (hB : progSpaceBounded maxLvl prog = true) {id : Nat} {d : CDef}
    (hDef : prog.defs[id]? = some d) :
    defMaxSort d ≤ maxLvl := by
  unfold progSpaceBounded at hB
  have hAll := Array.all_iff_forall.mp hB
  obtain ⟨hLt, hEq⟩ := Array.getElem?_eq_some_iff.mp hDef
  have hDec := hAll id hLt ⟨Nat.zero_le _, hLt⟩
  rw [hEq] at hDec
  exact of_decide_eq_true hDec

public theorem defMaxSort_parts {d : CDef} {maxLvl : Nat} (h : defMaxSort d ≤
    maxLvl) :
    (∀ p ∈ d.params, termMaxSort p.ty ≤ maxLvl) ∧
    termMaxSort d.retTy ≤ maxLvl ∧ termMaxSort d.body ≤ maxLvl := by
  unfold defMaxSort at h
  have hP : d.params.foldl (fun acc p =>
    Nat.max acc (termMaxSort p.ty)) 0 ≤ maxLvl :=
    Nat.le_trans (Nat.le_max_left _ _) h
  have hRB : Nat.max (termMaxSort d.retTy) (termMaxSort d.body) ≤ maxLvl :=
    Nat.le_trans (Nat.le_max_right _ _) h
  exact ⟨fun p hp => Nat.le_trans ((foldl_max_ge d.params 0).2 p hp) hP,
    Nat.le_trans (Nat.le_max_left _ _) hRB,
      Nat.le_trans (Nat.le_max_right _ _) hRB⟩

mutual
  public inductive ValSpaceLe (k lvl : Nat) : Val → Prop where
    | space {l} : l ≤ k → ValSpaceLe k lvl (.space l)
    | cap : ValSpaceLe k lvl .cap
    | intTy {ty} : ValSpaceLe k lvl (.intTy ty)
    | unitTy : ValSpaceLe k lvl .unitTy
    | unitLit : ValSpaceLe k lvl .unitLit
    | boolTy : ValSpaceLe k lvl .boolTy
    | boolLit {b} : ValSpaceLe k lvl (.boolLit b)
    | neverTy : ValSpaceLe k lvl .neverTy
    | capRef {id} : ValSpaceLe k lvl (.capRef id)
    | intLit {w} : ValSpaceLe k lvl (.intLit w)
    | prop : ValSpaceLe k lvl .prop
    | trueIntro : ValSpaceLe k lvl .trueIntro
    | pi {pk m dom clEnv codBody} :
        ValSpaceLe k lvl dom → ValListSpaceLe k lvl clEnv →
          termSpaceLe k codBody →
        ValSpaceLe k lvl (.pi pk m dom ⟨clEnv, codBody⟩)
    | lam {clEnv body} :
        ValListSpaceLe k lvl clEnv → termSpaceLe k body →
        ValSpaceLe k lvl (.lam ⟨clEnv, body⟩)
    | sigma {m1 m2 fst clEnv sndBody} :
        ValSpaceLe k lvl fst → ValListSpaceLe k lvl clEnv →
          termSpaceLe k sndBody →
        ValSpaceLe k lvl (.sigma m1 m2 fst ⟨clEnv, sndBody⟩)
    | pair {m1 m2 a b} :
        ValSpaceLe k lvl a → ValSpaceLe k lvl b →
          ValSpaceLe k lvl (.pair m1 m2 a b)
    | liftTy {d t} : ValSpaceLe k lvl t → ValSpaceLe k lvl (.liftTy d t)
    | lift {v} : ValSpaceLe k lvl v → ValSpaceLe k lvl (.lift v)
    | isTrue {c} : ValSpaceLe k lvl c → ValSpaceLe k lvl (.isTrue c)
    | neu {n} : NeuSpaceLe k lvl n → ValSpaceLe k lvl (.neu n)

  public inductive NeuSpaceLe (k lvl : Nat) : Neutral → Prop where
    | var {l} : l < lvl → NeuSpaceLe k lvl (.var l)
    | defRef {id} : NeuSpaceLe k lvl (.defRef id)
    | app {f a} : NeuSpaceLe k lvl f → ValSpaceLe k lvl a →
        NeuSpaceLe k lvl (.app f a)
    | primBin {op ty l r} : ValSpaceLe k lvl l → ValSpaceLe k lvl r →
        NeuSpaceLe k lvl (.primBin op ty l r)
    | unitRec {mEnv mBody s b} :
        ValListSpaceLe k lvl mEnv → termSpaceLe k mBody →
        NeuSpaceLe k lvl s → ValSpaceLe k lvl b →
        NeuSpaceLe k lvl (.unitRec ⟨mEnv, mBody⟩ s b)
    | boolRec {mEnv mBody s tEnv tBody eEnv eBody} :
        ValListSpaceLe k lvl mEnv → termSpaceLe k mBody → NeuSpaceLe k lvl s →
        ValListSpaceLe k lvl tEnv → termSpaceLe k tBody →
        ValListSpaceLe k lvl eEnv → termSpaceLe k eBody →
        NeuSpaceLe k lvl (.boolRec ⟨mEnv, mBody⟩ s ⟨tEnv, tBody⟩ ⟨eEnv, eBody⟩)
    | neverRec {mEnv mBody s} :
        ValListSpaceLe k lvl mEnv → termSpaceLe k mBody → NeuSpaceLe k lvl s →
        NeuSpaceLe k lvl (.neverRec ⟨mEnv, mBody⟩ s)
    | trapAbort {r c} : ValSpaceLe k lvl c → NeuSpaceLe k lvl (.trapAbort r c)
    | fst {m1 m2 p} : NeuSpaceLe k lvl p → NeuSpaceLe k lvl (.fst m1 m2 p)
    | snd {m1 m2 p} : NeuSpaceLe k lvl p → NeuSpaceLe k lvl (.snd m1 m2 p)
    | lower {v} : NeuSpaceLe k lvl v → NeuSpaceLe k lvl (.lower v)
    | falseElim {p} : ValSpaceLe k lvl p → NeuSpaceLe k lvl (.falseElim p)
    | divUnchecked {op ty l r nz noOv} :
        ValSpaceLe k lvl l → ValSpaceLe k lvl r →
        ValSpaceLe k lvl nz → ValSpaceLe k lvl noOv →
        NeuSpaceLe k lvl (.divUnchecked op ty l r nz noOv)

  public inductive ValListSpaceLe (k lvl : Nat) : List Val → Prop where
    | nil : ValListSpaceLe k lvl []
    | cons {v vs} : ValSpaceLe k lvl v → ValListSpaceLe k lvl vs →
        ValListSpaceLe k lvl (v :: vs)
end

mutual
  public theorem ValSpaceLe.mono_lvl {k lvl lvl' : Nat} (hLe : lvl ≤ lvl')
      {v : Val} (h : ValSpaceLe k lvl v) : ValSpaceLe k lvl' v := by
    cases h with
    | space hl => exact .space hl
    | cap => exact .cap
    | intTy => exact .intTy
    | unitTy => exact .unitTy
    | unitLit => exact .unitLit
    | boolTy => exact .boolTy
    | boolLit => exact .boolLit
    | neverTy => exact .neverTy
    | capRef => exact .capRef
    | intLit => exact .intLit
    | prop => exact .prop
    | trueIntro => exact .trueIntro
    | pi hd he hc => exact .pi (hd.mono_lvl hLe) (he.mono_lvl hLe) hc
    | lam he hb => exact .lam (he.mono_lvl hLe) hb
    | sigma hf he hs => exact .sigma (hf.mono_lvl hLe) (he.mono_lvl hLe) hs
    | pair ha hb => exact .pair (ha.mono_lvl hLe) (hb.mono_lvl hLe)
    | liftTy ht => exact .liftTy (ht.mono_lvl hLe)
    | lift hv => exact .lift (hv.mono_lvl hLe)
    | isTrue hc => exact .isTrue (hc.mono_lvl hLe)
    | neu hn => exact .neu (hn.mono_lvl hLe)

  public theorem NeuSpaceLe.mono_lvl {k lvl lvl' : Nat} (hLe : lvl ≤ lvl')
      {n : Neutral} (h : NeuSpaceLe k lvl n) : NeuSpaceLe k lvl' n := by
    cases h with
    | var hl => exact .var (Nat.lt_of_lt_of_le hl hLe)
    | defRef => exact .defRef
    | app hf ha => exact .app (hf.mono_lvl hLe) (ha.mono_lvl hLe)
    | primBin hl hr => exact .primBin (hl.mono_lvl hLe) (hr.mono_lvl hLe)
    | unitRec hm hmb hs hb =>
        exact .unitRec (hm.mono_lvl hLe) hmb (hs.mono_lvl hLe) (hb.mono_lvl hLe)
    | boolRec hm hmb hs ht htb he heb =>
      exact .boolRec (hm.mono_lvl hLe) hmb (hs.mono_lvl hLe)
        (ht.mono_lvl hLe) htb (he.mono_lvl hLe) heb
    | neverRec hm hmb hs =>
        exact .neverRec (hm.mono_lvl hLe) hmb (hs.mono_lvl hLe)
    | trapAbort hc => exact .trapAbort (hc.mono_lvl hLe)
    | fst hp => exact .fst (hp.mono_lvl hLe)
    | snd hp => exact .snd (hp.mono_lvl hLe)
    | lower hv => exact .lower (hv.mono_lvl hLe)
    | falseElim hp => exact .falseElim (hp.mono_lvl hLe)
    | divUnchecked hl hr hnz hnov =>
        exact .divUnchecked (hl.mono_lvl hLe) (hr.mono_lvl hLe)
          (hnz.mono_lvl hLe) (hnov.mono_lvl hLe)

  public theorem ValListSpaceLe.mono_lvl {k lvl lvl' : Nat} (hLe : lvl ≤ lvl')
      {vs : List Val} (h : ValListSpaceLe k lvl vs) : ValListSpaceLe k lvl'
        vs := by
    cases h with
    | nil => exact .nil
    | cons hv hvs => exact .cons (hv.mono_lvl hLe) (hvs.mono_lvl hLe)
end

mutual
  public theorem EvalVal.agree_lt {prog : CProgram} {k lvl : Nat} {γ1 γ2 : Nat →
      CVal}
      (hAgree : ∀ l, l < lvl → γ1 l = γ2 l)
      {v : Val} {c : CVal} (hSp : ValSpaceLe k lvl v)
      (hEv : EvalVal prog γ1 v c) : EvalVal prog γ2 v c := by
    cases hEv with
    | space l => exact .space l
    | intTy _ => exact .intTy _
    | unitTy => exact .unitTy
    | unitLit => exact .unitLit
    | boolTy => exact .boolTy
    | boolLit b => exact .boolLit b
    | neverTy => exact .neverTy
    | prop => exact .prop
    | trueIntro => exact .trueIntro
    | intLit w => exact .intLit w
    | pi hD hE =>
      cases hSp with | pi hSD hSE _ =>
      exact .pi (hD.agree_lt hAgree hSD) (hE.agree_lt hAgree hSE)
    | lam hE =>
      cases hSp with | lam hSE _ =>
      exact .lam (hE.agree_lt hAgree hSE)
    | sigma hF hE =>
      cases hSp with | sigma hSF hSE _ =>
      exact .sigma (hF.agree_lt hAgree hSF) (hE.agree_lt hAgree hSE)
    | pair hA hB =>
      cases hSp with | pair hSA hSB =>
      exact .pair (hA.agree_lt hAgree hSA) (hB.agree_lt hAgree hSB)
    | liftTy hT =>
      cases hSp with | liftTy hST =>
      exact .liftTy (hT.agree_lt hAgree hST)
    | lift hV =>
      cases hSp with | lift hSV =>
      exact .lift (hV.agree_lt hAgree hSV)
    | isTrue hC =>
      cases hSp with | isTrue hSC =>
      exact .isTrue (hC.agree_lt hAgree hSC)
    | neu hN =>
      cases hSp with | neu hSN =>
      exact .neu (hN.agree_lt hAgree hSN)

  public theorem EvalNeu.agree_lt {prog : CProgram} {k lvl : Nat} {γ1 γ2 : Nat →
      CVal}
      (hAgree : ∀ l, l < lvl → γ1 l = γ2 l)
      {n : Neutral} {c : CVal} (hSp : NeuSpaceLe k lvl n)
      (hEv : EvalNeu prog γ1 n c) : EvalNeu prog γ2 n c := by
    cases hEv with
    | var l =>
      cases hSp with | var hLt =>
      rw [hAgree l hLt]; exact .var l
    | defRef hD hP hC => exact .defRef hD hP hC
    | app hF hA hC =>
      cases hSp with | app hSF hSA =>
      exact .app (hF.agree_lt hAgree hSF) (hA.agree_lt hAgree hSA) hC
    | primBin hlTy hrTy hL hR =>
      cases hSp with | primBin hSL hSR =>
      exact .primBin hlTy hrTy (hL.agree_lt hAgree hSL) (hR.agree_lt hAgree hSR)
    | unitRec hS hB =>
      cases hSp with | unitRec _ _ hSS hSB =>
      exact .unitRec (hS.agree_lt hAgree hSS) (hB.agree_lt hAgree hSB)
    | boolRecTrue hS hT hC =>
      cases hSp with | boolRec _ _ hSS hST _ _ _ =>
      exact .boolRecTrue (hS.agree_lt hAgree hSS) (hT.agree_lt hAgree hST) hC
    | boolRecFalse hS hE hC =>
      cases hSp with | boolRec _ _ hSS _ _ hSE _ =>
      exact .boolRecFalse (hS.agree_lt hAgree hSS) (hE.agree_lt hAgree hSE) hC
    | fst hP =>
      cases hSp with | fst hSP => exact .fst (hP.agree_lt hAgree hSP)
    | snd hP =>
      cases hSp with | snd hSP => exact .snd (hP.agree_lt hAgree hSP)
    | lower hV =>
      cases hSp with | lower hSV => exact .lower (hV.agree_lt hAgree hSV)
    | divUnchecked ha hb hZ hOv hDiv hL hR =>
      cases hSp with | divUnchecked hSL hSR _ _ =>
      exact .divUnchecked ha hb hZ hOv hDiv (hL.agree_lt hAgree hSL)
        (hR.agree_lt hAgree hSR)

  public theorem EvalValList.agree_lt {prog : CProgram} {k lvl : Nat} {γ1 γ2 :
      Nat → CVal}
      (hAgree : ∀ l, l < lvl → γ1 l = γ2 l)
      {vs : List Val} {cs : List CVal} (hSp : ValListSpaceLe k lvl vs)
      (hEv : EvalValList prog γ1 vs cs) : EvalValList prog γ2 vs cs := by
    cases hEv with
    | nil => exact .nil
    | cons hV hVs =>
      cases hSp with | cons hSV hSVs =>
      exact .cons (hV.agree_lt hAgree hSV) (hVs.agree_lt hAgree hSVs)
end

mutual
  public theorem EvalValSemRaw.strengthen {prog : CProgram} {Δ : DefTable prog}
      {k lvl : Nat} {ρ : Nat → SemEntry prog} {e : SemEntry prog}
      {v : Val} {T : SemTy prog} {sv : SemVal T} {c : CVal}
      (hSp : ValSpaceLe k lvl v)
      (hEv : EvalValSemRaw prog Δ (lvl + 1) (updateAssign ρ lvl e) v T sv c) :
      EvalValSemRaw prog Δ lvl ρ v T sv c := by
    cases hEv with
    | ofProp hAll hRel =>
      refine .ofProp (fun lvl' ρ' hLe hAg => ?_) hRel
      have hEv' := hAll (Nat.max (lvl + 1) lvl') (updateAssign ρ' lvl e)
        (Nat.le_max_left _ _) (fun l hLt => by
          by_cases hEq : l = lvl
          · subst hEq; simp [updateAssign]
          · have hLt' : l < lvl := by omega
            simp [updateAssign, hEq, hAg l hLt'])
      exact hEv'.agree_lt (fun l hLt => by
        simp [semAssignCvals, updateAssign, Nat.ne_of_lt hLt]) hSp
    | neu hN =>
      cases hSp with | neu hSN => exact .neu (hN.strengthen hSN)
    | space0 => exact .space0
    | space1 => exact .space1
    | prop => exact .prop
    | intTy ty => exact .intTy ty
    | unitTy => exact .unitTy
    | boolTy => exact .boolTy
    | neverTy => exact .neverTy
    | unitLit => exact .unitLit
    | boolLit b => exact .boolLit b
    | intLit w => exact .intLit w
    | trueIntro => exact .trueIntro
    | isTrue hC hT hV =>
      cases hSp with | isTrue hSC => exact .isTrue (hC.strengthen hSC) hT hV
    | pi hD hTd hVd hE hCod =>
      cases hSp with | pi hSD hSE _ =>
      exact .pi (hD.strengthen hSD) hTd hVd (hE.strengthen hSE) hCod
    | lam hE hBody =>
      cases hSp with | lam hSE _ =>
      exact .lam (hE.strengthen hSE) hBody
    | sigma hF hTf hVf hE hSnd =>
      cases hSp with | sigma hSF hSE _ =>
      exact .sigma (hF.strengthen hSF) hTf hVf (hE.strengthen hSE) hSnd
    | pair hA hTa hVa hB hTb hVb =>
      cases hSp with | pair hSA hSB =>
      exact .pair (hA.strengthen hSA) hTa hVa (hB.strengthen hSB) hTb hVb
    | liftTy hT hTt hVt =>
      cases hSp with | liftTy hST =>
      exact .liftTy (hT.strengthen hST) hTt hVt
    | lift hV hTv hVv =>
      cases hSp with | lift hSV =>
      exact .lift (hV.strengthen hSV) hTv hVv

  public theorem EvalNeuSem.strengthen {prog : CProgram} {Δ : DefTable prog}
      {k lvl : Nat} {ρ : Nat → SemEntry prog} {e : SemEntry prog}
      {n : Neutral} {T : SemTy prog} {sv : SemVal T} {c : CVal}
      (hSp : NeuSpaceLe k lvl n)
      (hEv : EvalNeuSem prog Δ (lvl + 1) (updateAssign ρ lvl e) n T sv c) :
      EvalNeuSem prog Δ lvl ρ n T sv c := by
    cases hEv with
    | @var l _ =>
      cases hSp with | var hLt =>
      have hUp : updateAssign ρ lvl e l = ρ l := by
        simp [updateAssign, Nat.ne_of_lt hLt]
      rw [hUp]; exact .var hLt
    | defRef hD hP hDel hC => exact .defRef hD hP hDel hC
    | app hF hTf hVf hA hTa hVa hC =>
      cases hSp with | app hSF hSA =>
      exact .app (hF.strengthen hSF) hTf hVf (hA.strengthen hSA) hTa hVa hC
    | primBinInt hOp hL hTl hVl hR hTr hVr =>
      cases hSp with | primBin hSL hSR =>
      exact .primBinInt hOp (hL.strengthen hSL) hTl hVl (hR.strengthen hSR) hTr
        hVr
    | primBinCmp hOp hL hTl hVl hR hTr hVr =>
      cases hSp with | primBin hSL hSR =>
      exact .primBinCmp hOp (hL.strengthen hSL) hTl hVl (hR.strengthen hSR) hTr
        hVr
    | divUnchecked hL hTl hVl hR hTr hVr hNz hTnz hVnz hNov hTnov hVnov hZ
        hOv =>
      cases hSp with | divUnchecked hSL hSR hSNz hSNov =>
      exact .divUnchecked (hL.strengthen hSL) hTl hVl (hR.strengthen hSR) hTr
        hVr (hNz.strengthen hSNz) hTnz hVnz (hNov.strengthen hSNov) hTnov
        hVnov hZ hOv
    | unitRec hM hMS hS hTs hB hTb hVb =>
      cases hSp with | unitRec hSM _ hSS hSB =>
      exact .unitRec (hM.strengthen hSM) hMS (hS.strengthen hSS) hTs
        (hB.strengthen hSB) hTb hVb
    | boolRecTrue hM hMS hS hTs hVs hT hTS =>
      cases hSp with | boolRec hSM _ hSS hST _ _ _ =>
      exact .boolRecTrue (hM.strengthen hSM) hMS (hS.strengthen hSS) hTs hVs
        (hT.strengthen hST) hTS
    | boolRecFalse hM hMS hS hTs hVs hE hES =>
      cases hSp with | boolRec hSM _ hSS _ _ hSE _ =>
      exact .boolRecFalse (hM.strengthen hSM) hMS (hS.strengthen hSS) hTs hVs
        (hE.strengthen hSE) hES
    | fst hP hTp hVp =>
      cases hSp with | fst hSP => exact .fst (hP.strengthen hSP) hTp hVp
    | snd hP hTp hVp =>
      cases hSp with | snd hSP => exact .snd (hP.strengthen hSP) hTp hVp
    | lower hV hTv hVv =>
      cases hSp with | lower hSV => exact .lower (hV.strengthen hSV) hTv hVv

  public theorem EvalValListSem.strengthen {prog : CProgram} {Δ : DefTable prog}
      {k lvl : Nat} {ρ : Nat → SemEntry prog} {e : SemEntry prog}
      {vs : List Val} {sEnv : List (SemEntry prog)}
      (hSp : ValListSpaceLe k lvl vs)
      (hEv : EvalValListSem prog Δ (lvl + 1) (updateAssign ρ lvl e) vs sEnv) :
      EvalValListSem prog Δ lvl ρ vs sEnv := by
    cases hEv with
    | nil => exact .nil
    | cons hV hT hSv hVs =>
      cases hSp with | cons hSV hSVs =>
      exact .cons (hV.strengthen hSV) hT hSv (hVs.strengthen hSVs)
end

public theorem EvalValSem.strengthen {prog : CProgram} {Δ : DefTable prog}
    {k lvl : Nat} {ρ : Nat → SemEntry prog} {e : SemEntry prog}
    {v : Val} {T : SemTy prog} {sv : SemVal T} {c : CVal}
    (hSp : ValSpaceLe k lvl v)
    (hEv : EvalValSem prog Δ (lvl + 1) (updateAssign ρ lvl e) v T sv c) :
    EvalValSem prog Δ lvl ρ v T sv c := by
  obtain ⟨T0, sv0, hRaw, hT, hV⟩ := hEv
  exact ⟨T0, sv0, hRaw.strengthen hSp, hT, hV⟩

public theorem EvalTySem.strengthen {prog : CProgram} {Δ : DefTable prog}
    {k lvl : Nat} {ρ : Nat → SemEntry prog} {e : SemEntry prog}
    {v : Val} {T : SemTy prog}
    (hSp : ValSpaceLe k lvl v)
    (hEv : EvalTySem prog Δ (lvl + 1) (updateAssign ρ lvl e) v T) :
    EvalTySem prog Δ lvl ρ v T := by
  cases hEv with
  | space2 => exact .space2
  | sort hVal hEq => exact .sort (hVal.strengthen hSp) hEq

public theorem ValListSpaceLe.getElem? {k lvl : Nat} :
    ∀ {vs : List Val}, ValListSpaceLe k lvl vs →
    ∀ {i : Nat} {v : Val}, vs[i]? = some v → ValSpaceLe k lvl v
  | [], .nil, _, _, hGet => by cases hGet
  | _ :: _, .cons hv hvs, 0, _, hGet => by
    simp only [List.getElem?_cons_zero,
      Option.some.injEq] at hGet; subst hGet; exact hv
  | _ :: _, .cons _ hvs, _ + 1, _, hGet => hvs.getElem? hGet

public theorem ValSpaceLe.fstVal {k lvl : Nat} {m1 m2 : Mult} {pv v : Val}
    (h : ValSpaceLe k lvl pv) (hFst : fstVal m1 m2 pv = .ok v) : ValSpaceLe k
      lvl v := by
  cases pv with
  | pair _ _ a b =>
    simp only [Fun.Core.fstVal, Except.ok.injEq] at hFst; subst hFst
    cases h with | pair ha _ => exact ha
  | neu n =>
    simp only [Fun.Core.fstVal, Except.ok.injEq] at hFst; subst hFst
    cases h with | neu hn => exact .neu (.fst hn)
  | _ => simp [Fun.Core.fstVal] at hFst

public theorem ValSpaceLe.sndVal {k lvl : Nat} {m1 m2 : Mult} {pv v : Val}
    (h : ValSpaceLe k lvl pv) (hSnd : sndVal m1 m2 pv = .ok v) : ValSpaceLe k
      lvl v := by
  cases pv with
  | pair _ _ a b =>
    simp only [Fun.Core.sndVal, Except.ok.injEq] at hSnd; subst hSnd
    cases h with | pair _ hb => exact hb
  | neu n =>
    simp only [Fun.Core.sndVal, Except.ok.injEq] at hSnd; subst hSnd
    cases h with | neu hn => exact .neu (.snd hn)
  | _ => simp [Fun.Core.sndVal] at hSnd

public theorem ValSpaceLe.lowerVal {k lvl : Nat} {vv v : Val}
    (h : ValSpaceLe k lvl vv) (hLow : lowerVal vv = .ok v) : ValSpaceLe k lvl
      v := by
  cases vv with
  | lift a =>
    simp only [Fun.Core.lowerVal, Except.ok.injEq] at hLow; subst hLow
    cases h with | lift ha => exact ha
  | neu n =>
    simp only [Fun.Core.lowerVal, Except.ok.injEq] at hLow; subst hLow
    cases h with | neu hn => exact .neu (.lower hn)
  | _ => simp [Fun.Core.lowerVal] at hLow

public theorem ValSpaceLe.boolNotVal {k lvl : Nat} {v : Val} (h : ValSpaceLe k
    lvl v) :
    ValSpaceLe k lvl (boolNotVal v) := by
  have mkFallback : ∀ {n : Neutral}, NeuSpaceLe k lvl n →
      ValSpaceLe k lvl (.neu (.boolRec ⟨[], .boolTy⟩ n ⟨[], .boolLit false⟩
        ⟨[], .boolLit true⟩)) :=
    fun hn => .neu (.boolRec .nil trivial hn .nil trivial .nil trivial)
  cases v with
  | boolLit b => exact .boolLit
  | neu n =>
    cases h with | neu hn =>
    cases n with
    | primBin op ty l r =>
      cases hn with | primBin hl hr =>
      cases op <;> first
        | exact .neu (.primBin hl hr)
        | exact .neu (.primBin hr hl)
        | exact mkFallback (.primBin hl hr)
    | boolRec m s t e =>
      cases m with | mk mEnv mBody =>
      cases mBody with
      | boolTy =>
        cases t with | mk tEnv tBody =>
        cases tBody with
        | boolLit tb =>
          cases tb with
          | false =>
            cases e with | mk eEnv eBody =>
            cases eBody with
            | boolLit eb =>
              cases eb with
              | true => cases hn with | boolRec _ _ hs _ _ _ _ => exact .neu hs
              | false => exact mkFallback hn
            | _ => exact mkFallback hn
          | true => exact mkFallback hn
        | _ => exact mkFallback hn
      | _ => exact mkFallback hn
    | _ => exact mkFallback hn
  | _ => exact h

public theorem ValSpaceLe.boolPathPremise {k lvl : Nat} {prog : CProgram}
    {capMask : List Bool} {scrut : Term} {scrutVal : Val} {negate : Bool}
    (h : ValSpaceLe k lvl scrutVal) :
    ValSpaceLe k lvl (boolPathPremise prog capMask scrut scrutVal negate) := by
  unfold Fun.Core.boolPathPremise
  split
  · cases negate
    · exact .isTrue h
    · exact .isTrue h.boolNotVal
  · exact .isTrue .boolLit

private theorem ValSpaceLe.evalPrimBin {k lvl : Nat} {op : CoreBinOp}
    {ty : IntType} {lv rv : Val}
    (hl : ValSpaceLe k lvl lv) (hr : ValSpaceLe k lvl rv) :
    ValSpaceLe k lvl (Fun.Core.evalPrimBin op ty lv rv) := by
  cases lv with
  | intLit a =>
    cases rv with
    | intLit b =>
      unfold Fun.Core.evalPrimBin
      dsimp only
      split
      · cases op <;> dsimp only <;> split <;>
          (first | exact .intLit | exact .boolLit |
            exact .neu (.primBin hl hr))
      · exact .neu (.primBin hl hr)
    | _ => exact .neu (.primBin hl hr)
  | _ => exact .neu (.primBin hl hr)

mutual
  public theorem eval_valSpaceLe {fuel : Nat} {prog : CProgram} {lvl : Nat}
      (hProg : progSpaceBounded 2 prog = true)
      {env : List Val} {t : Term} {v : Val}
      (hEnv : ValListSpaceLe 1 lvl env) (hT : termSpaceLe 1 t)
      (hEv : Fun.Core.eval fuel prog env t = .ok v) :
      ValSpaceLe 1 lvl v := by
    cases fuel with
    | zero => simp [Fun.Core.eval] at hEv
    | succ fuel' =>
      cases t with
      | space l =>
        simp only [Fun.Core.eval, Except.ok.injEq] at hEv; subst hEv
        exact .space hT
      | cap => simp only [Fun.Core.eval,
          Except.ok.injEq] at hEv; subst hEv; exact .cap
      | intTy _ => simp only [Fun.Core.eval,
          Except.ok.injEq] at hEv; subst hEv; exact .intTy
      | unitTy => simp only [Fun.Core.eval,
          Except.ok.injEq] at hEv; subst hEv; exact .unitTy
      | unitLit => simp only [Fun.Core.eval,
          Except.ok.injEq] at hEv; subst hEv; exact .unitLit
      | boolTy => simp only [Fun.Core.eval,
          Except.ok.injEq] at hEv; subst hEv; exact .boolTy
      | boolLit b => simp only [Fun.Core.eval,
          Except.ok.injEq] at hEv; subst hEv; exact .boolLit
      | neverTy => simp only [Fun.Core.eval,
          Except.ok.injEq] at hEv; subst hEv; exact .neverTy
      | capRef id =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        split at hEv
        · cases hEv; exact .capRef
        · cases hEv
      | intLit w => simp only [Fun.Core.eval,
          Except.ok.injEq] at hEv; subst hEv; exact .intLit
      | prop => simp only [Fun.Core.eval,
          Except.ok.injEq] at hEv; subst hEv; exact .prop
      | trueIntro => simp only [Fun.Core.eval,
          Except.ok.injEq] at hEv; subst hEv; exact .trueIntro
      | var ix =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        cases hGet : env[ix]? with
        | none => rw [hGet] at hEv; cases hEv
        | some u => rw [hGet] at hEv; cases hEv; exact hEnv.getElem? hGet
      | defRef id =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        cases hDef : prog.defs[id]? with
        | none => rw [hDef] at hEv; cases hEv
        | some d =>
          rw [hDef] at hEv; dsimp only at hEv
          split at hEv
          · have hBody :=
              (defMaxSort_parts (progSpaceBounded_def hProg hDef)).2.2
            exact eval_valSpaceLe hProg .nil
              (termSpaceLe_wrapLams (termSpaceLe_of_maxSort hBody)
                d.params.length) hEv
          · cases hEv; exact .neu .defRef
      | pi pk m d c =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨dv, hDv, hOk⟩ := except_bind_ok hEv; cases hOk
        exact .pi (eval_valSpaceLe hProg hEnv hT.1 hDv) hEnv hT.2
      | lam b =>
        simp only [Fun.Core.eval, Except.ok.injEq] at hEv; subst hEv
        exact .lam hEnv hT
      | app fn arg =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨fv, hFv, h1⟩ := except_bind_ok hEv
        obtain ⟨av, hAv, hApp⟩ := except_bind_ok h1
        exact applyVal_valSpaceLe hProg (eval_valSpaceLe hProg hEnv hT.1 hFv)
          (eval_valSpaceLe hProg hEnv hT.2 hAv) hApp
      | letIn m ty val body =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨vv, hVv, hBv⟩ := except_bind_ok hEv
        exact eval_valSpaceLe hProg (.cons (eval_valSpaceLe hProg hEnv hT.2.1
          hVv) hEnv) hT.2.2 hBv
      | primBin op ty l r =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨lv, hLv, h1⟩ := except_bind_ok hEv
        obtain ⟨rv, hRv, h2⟩ := except_bind_ok h1
        cases h2
        exact ValSpaceLe.evalPrimBin
          (eval_valSpaceLe hProg hEnv hT.1 hLv)
          (eval_valSpaceLe hProg hEnv hT.2 hRv)
      | divUnchecked op ty l r nz noOv =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨lv, hLv, h1⟩ := except_bind_ok hEv
        obtain ⟨rv, hRv, h2⟩ := except_bind_ok h1
        obtain ⟨nzv, hNzv, h3⟩ := except_bind_ok h2
        obtain ⟨novv, hNovv, h4⟩ := except_bind_ok h3
        have hL := eval_valSpaceLe hProg hEnv hT.1 hLv
        have hR := eval_valSpaceLe hProg hEnv hT.2.1 hRv
        have hNz := eval_valSpaceLe hProg hEnv hT.2.2.1 hNzv
        have hNov := eval_valSpaceLe hProg hEnv hT.2.2.2 hNovv
        split at h4
        · split at h4
          · split at h4 <;> (cases h4; first | exact .intLit |
              exact .neu (.divUnchecked hL hR hNz hNov))
          · cases h4; exact .neu (.divUnchecked hL hR hNz hNov)
        · cases h4; exact .neu (.divUnchecked hL hR hNz hNov)
      | sigma m1 m2 a b =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨av, hAv, hOk⟩ := except_bind_ok hEv; cases hOk
        exact .sigma (eval_valSpaceLe hProg hEnv hT.1 hAv) hEnv hT.2
      | pair m1 m2 a b =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨av, hAv, h1⟩ := except_bind_ok hEv
        obtain ⟨bv, hBv, hOk⟩ := except_bind_ok h1; cases hOk
        exact .pair (eval_valSpaceLe hProg hEnv hT.1 hAv) (eval_valSpaceLe hProg
          hEnv hT.2 hBv)
      | fst m1 m2 p =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨pv, hPv, hFst⟩ := except_bind_ok hEv
        change termSpaceLe 1 p at hT
        exact (eval_valSpaceLe hProg hEnv hT hPv).fstVal hFst
      | snd m1 m2 p =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨pv, hPv, hSnd⟩ := except_bind_ok hEv
        change termSpaceLe 1 p at hT
        exact (eval_valSpaceLe hProg hEnv hT hPv).sndVal hSnd
      | liftTy d ty =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨tv, hTv, hOk⟩ := except_bind_ok hEv; cases hOk
        change termSpaceLe 1 ty at hT
        exact .liftTy (eval_valSpaceLe hProg hEnv hT hTv)
      | lift a =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨av, hAv, hOk⟩ := except_bind_ok hEv; cases hOk
        change termSpaceLe 1 a at hT
        exact .lift (eval_valSpaceLe hProg hEnv hT hAv)
      | lower a =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨av, hAv, hLow⟩ := except_bind_ok hEv
        change termSpaceLe 1 a at hT
        exact (eval_valSpaceLe hProg hEnv hT hAv).lowerVal hLow
      | isTrue c =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨cv, hCv, hOk⟩ := except_bind_ok hEv; cases hOk
        change termSpaceLe 1 c at hT
        exact .isTrue (eval_valSpaceLe hProg hEnv hT hCv)
      | falseElim p =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨pv, hPv, hOk⟩ := except_bind_ok hEv; cases hOk
        change termSpaceLe 1 p at hT
        exact .neu (.falseElim (eval_valSpaceLe hProg hEnv hT hPv))
      | unitRec m s b =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨sv, hSv, h1⟩ := except_bind_ok hEv
        obtain ⟨bv, hBv, h2⟩ := except_bind_ok h1
        have hS := eval_valSpaceLe hProg hEnv hT.2.1 hSv
        have hB := eval_valSpaceLe hProg hEnv hT.2.2 hBv
        cases sv with
        | unitLit => cases h2; exact hB
        | neu n =>
          cases h2; cases hS with | neu hn =>
            exact .neu (.unitRec hEnv hT.1 hn hB)
        | _ => cases h2
      | boolRec m s tBr eBr =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨sv, hSv, h1⟩ := except_bind_ok hEv
        have hS := eval_valSpaceLe hProg hEnv hT.2.1 hSv
        cases sv with
        | boolLit b =>
          cases b
          · exact eval_valSpaceLe hProg (.cons .trueIntro hEnv) hT.2.2.2 h1
          · exact eval_valSpaceLe hProg (.cons .trueIntro hEnv) hT.2.2.1 h1
        | neu n =>
          cases hS with | neu hn =>
          dsimp only at h1
          split at h1
          · cases h1; exact (ValSpaceLe.neu hn).boolNotVal
          · cases h1; exact .neu (.boolRec hEnv hT.1 hn hEnv hT.2.2.1 hEnv
              hT.2.2.2)
        | _ => cases h1
      | neverRec m s =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨sv, hSv, h1⟩ := except_bind_ok hEv
        have hS := eval_valSpaceLe hProg hEnv hT.2 hSv
        cases sv with
        | neu n => cases h1; cases hS with | neu hn =>
            exact .neu (.neverRec hEnv hT.1 hn)
        | _ => cases h1
      | trapAbort r c =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨cv, hCv, hOk⟩ := except_bind_ok hEv; cases hOk
        change termSpaceLe 1 c at hT
        exact .neu (.trapAbort (eval_valSpaceLe hProg hEnv hT hCv))
      | ann inner _ =>
        unfold Fun.Core.eval at hEv
        exact eval_valSpaceLe hProg hEnv hT.1 hEv
  termination_by (fuel, (0 : Nat))

  public theorem applyClosure_valSpaceLe {fuel : Nat} {prog : CProgram} {lvl :
      Nat}
      (hProg : progSpaceBounded 2 prog = true)
      {clEnv : List Val} {clBody : Term} {arg v : Val}
      (hEnv : ValListSpaceLe 1 lvl clEnv) (hBody : termSpaceLe 1 clBody)
      (hArg : ValSpaceLe 1 lvl arg)
      (hApp : applyClosure fuel prog ⟨clEnv, clBody⟩ arg = .ok v) :
      ValSpaceLe 1 lvl v := by
    cases fuel with
    | zero => simp [applyClosure] at hApp
    | succ fuel' =>
      simp only [applyClosure] at hApp
      exact eval_valSpaceLe hProg (.cons hArg hEnv) hBody hApp
  termination_by (fuel, (0 : Nat))

  public theorem applyVal_valSpaceLe {fuel : Nat} {prog : CProgram} {lvl : Nat}
      (hProg : progSpaceBounded 2 prog = true)
      {fn arg v : Val} (hFn : ValSpaceLe 1 lvl fn) (hArg : ValSpaceLe 1 lvl arg)
      (hApp : applyVal fuel prog fn arg = .ok v) :
      ValSpaceLe 1 lvl v := by
    cases fn with
    | lam cl =>
      rcases cl with ⟨clEnv, clBody⟩
      cases hFn with | lam hEnv hBody =>
      simp only [applyVal] at hApp
      exact applyClosure_valSpaceLe hProg hEnv hBody hArg hApp
    | neu n =>
      cases hFn with | neu hn =>
      simp only [applyVal, Except.ok.injEq] at hApp; subst hApp
      exact .neu (.app hn hArg)
    | _ => simp [applyVal] at hApp
  termination_by (fuel, (1 : Nat))
end

@[expose] public def CtxSpaceLe (lvl : Nat) (ctx : CheckCtx) : Prop :=
  ValListSpaceLe 1 lvl ctx.env ∧ ∀ e ∈ ctx.entries, ValSpaceLe 1 lvl e.ty

public theorem CtxSpaceLe.empty : CtxSpaceLe 0 CheckCtx.empty :=
  ⟨.nil, fun _ h => by cases h⟩

public theorem CtxSpaceLe.mono_lvl {lvl lvl' : Nat} {ctx : CheckCtx}
    (hLe : lvl ≤ lvl') (h : CtxSpaceLe lvl ctx) : CtxSpaceLe lvl' ctx :=
  ⟨h.1.mono_lvl hLe, fun e he => (h.2 e he).mono_lvl hLe⟩

public theorem CtxSpaceLe.pushFresh_of {lvl lvl' : Nat} {ctx : CheckCtx}
    (h : CtxSpaceLe lvl ctx) (hLe : lvl ≤ lvl') (hLt : ctx.lvl < lvl')
    {mult : Mult} {ty : Val} {isCap : Bool} (hTy : ValSpaceLe 1 lvl ty) :
    CtxSpaceLe lvl' (ctx.pushFresh mult ty isCap) :=
  ⟨.cons (.neu (.var hLt)) (h.1.mono_lvl hLe), fun e he => by
    rcases List.mem_cons.mp he with rfl | he'
    · exact hTy.mono_lvl hLe
    · exact (h.2 e he').mono_lvl hLe⟩

public theorem CtxSpaceLe.pushFresh {lvl : Nat} {ctx : CheckCtx}
    (h : CtxSpaceLe lvl ctx) (hLvl : ctx.lvl = lvl)
    {mult : Mult} {ty : Val} {isCap : Bool} (hTy : ValSpaceLe 1 lvl ty) :
    CtxSpaceLe (lvl + 1) (ctx.pushFresh mult ty isCap) :=
  h.pushFresh_of (Nat.le_succ lvl) (by omega) hTy

public theorem CtxSpaceLe.pushFresh_max {lvl : Nat} {ctx : CheckCtx}
    (h : CtxSpaceLe lvl ctx)
    {mult : Mult} {ty : Val} {isCap : Bool} (hTy : ValSpaceLe 1 lvl ty) :
    CtxSpaceLe (Nat.max lvl ctx.lvl + 1) (ctx.pushFresh mult ty isCap) :=
  h.pushFresh_of (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _))
    (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hTy

public theorem CtxSpaceLe.push {lvl : Nat} {ctx : CheckCtx} (h : CtxSpaceLe lvl
    ctx)
    {mult : Mult} {ty v : Val} {isCap : Bool}
    (hTy : ValSpaceLe 1 lvl ty) (hV : ValSpaceLe 1 lvl v) :
    CtxSpaceLe lvl (ctx.push mult ty isCap v) :=
  ⟨.cons hV h.1, fun e he => by
    rcases List.mem_cons.mp he with rfl | he'
    · exact hTy
    · exact h.2 e he'⟩

mutual
  public theorem inferTerm_space_bound {fuel : Nat} {prog : CProgram} {bound
      lvl : Nat}
      (hProg : progSpaceBounded 2 prog = true)
      {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
      (hCtx : CtxSpaceLe lvl ctx) {t : Term} {tyVal : Val}
      (hMax : termMaxSort t ≤ 2)
      (hInf : inferTerm fuel prog bound stage allowCap ctx t = .ok tyVal) :
      (∀ n, tyVal = .space n → n ≤ termMaxSort t) ∧
      (ValSpaceLe 1 lvl tyVal ∨ ∃ n, tyVal = .space n ∧ n ≤ termMaxSort t) := by
    have ofVal : ValSpaceLe 1 lvl tyVal → (∀ n, tyVal = .space n → n ≤ 1) →
        1 ≤ termMaxSort t →
        (∀ n, tyVal = .space n → n ≤ termMaxSort t) ∧
        (ValSpaceLe 1 lvl tyVal ∨ ∃ n, tyVal = .space n ∧ n ≤ termMaxSort t) :=
      fun hV hLe h1 => ⟨fun n hn => Nat.le_trans (hLe n hn) h1, Or.inl hV⟩
    have ofVal1 : ValSpaceLe 1 lvl tyVal → 1 ≤ termMaxSort t →
        (∀ n, tyVal = .space n → n ≤ termMaxSort t) ∧
        (ValSpaceLe 1 lvl tyVal ∨ ∃ n, tyVal = .space n ∧ n ≤ termMaxSort t) :=
      fun hV h1 => ofVal hV (fun n hn =>
        by subst hn; cases hV with | space hl => exact hl) h1
    match hTerm : t with
    | .space l =>
      subst hTerm; unfold inferTerm at hInf
      split at hInf
      · cases hInf
      · simp only [Except.ok.injEq] at hInf; subst hInf
        exact ⟨fun n hn => by cases hn; exact Nat.le_refl _, Or.inr ⟨l + 1, rfl,
          Nat.le_refl _⟩⟩
    | .cap => subst hTerm; simp [inferTerm] at hInf
    | .intTy _ | .unitTy | .boolTy | .neverTy =>
      subst hTerm; unfold inferTerm at hInf
      split at hInf
      · cases hInf
      · simp only [Except.ok.injEq] at hInf; subst hInf
        exact ⟨fun n hn => by cases hn; exact Nat.zero_le _,
          Or.inl (.space (by omega))⟩
    | .unitLit | .boolLit _ | .intLit _ =>
      subst hTerm; simp only [inferTerm, Except.ok.injEq] at hInf; subst hInf
      exact ⟨fun _ hn => (by cases hn),
        Or.inl (by first | exact .unitTy | exact .boolTy | exact .intTy)⟩
    | .prop =>
      subst hTerm; unfold inferTerm at hInf
      split at hInf
      · cases hInf
      · simp only [Except.ok.injEq] at hInf; subst hInf
        exact ⟨fun n hn => by cases hn; simp [termMaxSort],
          Or.inl (.space (by omega))⟩
    | .trueIntro =>
      subst hTerm; unfold inferTerm at hInf
      split at hInf
      · cases hInf
      · simp only [Except.ok.injEq] at hInf; subst hInf
        exact ⟨fun _ hn => (by cases hn), Or.inl (.isTrue .boolLit)⟩
    | .isTrue _ =>
      subst hTerm; unfold inferTerm at hInf
      split at hInf
      · cases hInf
      · obtain ⟨_, _, hOk⟩ := except_bind_ok hInf; cases hOk
        exact ⟨fun _ hn => (by cases hn), Or.inl .prop⟩
    | .falseElim _ =>
      subst hTerm; unfold inferTerm at hInf
      split at hInf
      · cases hInf
      · obtain ⟨_, _, hOk⟩ := except_bind_ok hInf; cases hOk
        exact ⟨fun _ hn => (by cases hn), Or.inl .neverTy⟩
    | .capRef _ =>
      subst hTerm; unfold inferTerm at hInf
      split at hInf
      · cases hInf
      · split at hInf
        · simp only [Except.ok.injEq] at hInf; subst hInf
          exact ⟨fun _ hn => (by cases hn), Or.inl .cap⟩
        · cases hInf
    | .trapAbort _ _ =>
      subst hTerm; unfold inferTerm at hInf
      split at hInf
      · cases hInf
      · split at hInf
        · cases hInf
        · obtain ⟨_, _, hOk⟩ := except_bind_ok hInf; cases hOk
          exact ⟨fun _ hn => (by cases hn), Or.inl .neverTy⟩
    | .lam _ | .pair _ _ _ _ | .lift _ => subst hTerm; simp [inferTerm] at hInf
    | .primBin op _ _ _ =>
      subst hTerm; unfold inferTerm at hInf
      obtain ⟨_, _, h1⟩ := except_bind_ok hInf
      obtain ⟨_, _, h2⟩ := except_bind_ok h1
      cases op <;> (
        simp only [Except.ok.injEq] at h2
        subst h2
        exact ⟨fun _ hn => (by cases hn),
          Or.inl (by first | exact .intTy | exact .boolTy)⟩)
    | .divUnchecked _ _ _ _ _ _ =>
      subst hTerm; unfold inferTerm at hInf
      obtain ⟨_, _, h1⟩ := except_bind_ok hInf
      obtain ⟨_, _, h2⟩ := except_bind_ok h1
      obtain ⟨_, _, h3⟩ := except_bind_ok h2
      obtain ⟨_, _, h4⟩ := except_bind_ok h3
      obtain ⟨_, _, h5⟩ := except_bind_ok h4
      obtain ⟨_, _, hOk⟩ := except_bind_ok h5; cases hOk
      exact ⟨fun _ hn => (by cases hn), Or.inl .intTy⟩
    | .var ix =>
      subst hTerm; unfold inferTerm at hInf
      cases hGet : ctx.entries[ix]? with
      | none => rw [hGet] at hInf; cases hInf
      | some e =>
        rw [hGet] at hInf; dsimp only at hInf
        split at hInf
        · cases hInf
        · split at hInf
          · cases hInf
          · simp only [Except.ok.injEq] at hInf; subst hInf
            exact ofVal1 (hCtx.2 e (List.mem_of_getElem? hGet)) (by simp
              [termMaxSort])
    | .defRef id =>
      subst hTerm; unfold inferTerm at hInf
      split at hInf
      · cases hInf
      · cases hDef : prog.defs[id]? with
        | none => rw [hDef] at hInf; cases hInf
        | some d =>
          rw [hDef] at hInf; dsimp only at hInf
          split at hInf
          · cases hInf
          · obtain ⟨hPs, hRet, _⟩ :=
              defMaxSort_parts (progSpaceBounded_def hProg hDef)
            have hDefPi := termSpaceLe_buildDefPi (kind := d.piKind)
              (fun p hp =>
                termSpaceLe_of_maxSort (hPs p hp)) (termSpaceLe_of_maxSort hRet)
            exact ofVal1 (eval_valSpaceLe hProg .nil hDefPi hInf) (by simp
              [termMaxSort])
    | .unitRec m s b =>
      subst hTerm; unfold inferTerm at hInf
      obtain ⟨mSort, _, h1⟩ := except_bind_ok hInf
      cases mSort with
      | space n =>
        dsimp only at h1; split at h1
        · cases h1
        · obtain ⟨_, _, h2⟩ := except_bind_ok h1
          obtain ⟨_, _, h3⟩ := except_bind_ok h2
          obtain ⟨_, _, h4⟩ := except_bind_ok h3
          obtain ⟨sv, hSv, hMev⟩ := except_bind_ok h4
          have hMaxM : termMaxSort m ≤ 2 := by
            simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
          have hMaxS : termMaxSort s ≤ 2 := by
            simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2.1
          have hSV :=
            eval_valSpaceLe hProg hCtx.1 (termSpaceLe_of_maxSort hMaxS) hSv
          exact ofVal1 (eval_valSpaceLe hProg (.cons hSV hCtx.1)
            (termSpaceLe_of_maxSort hMaxM) hMev)
            (by simp only [termMaxSort]; exact Nat.le_max_left _ _)
      | _ => cases h1
    | .boolRec m s tBr eBr =>
      subst hTerm; unfold inferTerm at hInf
      obtain ⟨mSort, _, h1⟩ := except_bind_ok hInf
      cases mSort with
      | space n =>
        dsimp only at h1; split at h1
        · cases h1
        · obtain ⟨_, _, h2⟩ := except_bind_ok h1
          obtain ⟨sv, hSv, h3⟩ := except_bind_ok h2
          obtain ⟨_, _, h4⟩ := except_bind_ok h3
          obtain ⟨_, _, h5⟩ := except_bind_ok h4
          obtain ⟨_, _, h6⟩ := except_bind_ok h5
          obtain ⟨_, _, hMev⟩ := except_bind_ok h6
          have hMaxM : termMaxSort m ≤ 2 := by
            simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
          have hMaxS : termMaxSort s ≤ 2 := by
            simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2.1
          have hSV :=
            eval_valSpaceLe hProg hCtx.1 (termSpaceLe_of_maxSort hMaxS) hSv
          exact ofVal1 (eval_valSpaceLe hProg (.cons hSV hCtx.1)
            (termSpaceLe_of_maxSort hMaxM) hMev)
            (by simp only [termMaxSort]; exact Nat.le_max_left _ _)
      | _ => cases h1
    | .neverRec m s =>
      subst hTerm; unfold inferTerm at hInf
      obtain ⟨mSort, _, h1⟩ := except_bind_ok hInf
      cases mSort with
      | space n =>
        dsimp only at h1; split at h1
        · cases h1
        · obtain ⟨_, _, h2⟩ := except_bind_ok h1
          obtain ⟨sv, hSv, hMev⟩ := except_bind_ok h2
          have hMaxM : termMaxSort m ≤ 2 := by
            simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
          have hMaxS : termMaxSort s ≤ 2 := by
            simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2
          have hSV :=
            eval_valSpaceLe hProg hCtx.1 (termSpaceLe_of_maxSort hMaxS) hSv
          exact ofVal1 (eval_valSpaceLe hProg (.cons hSV hCtx.1)
            (termSpaceLe_of_maxSort hMaxM) hMev)
            (by simp only [termMaxSort]; exact Nat.le_max_left _ _)
      | _ => cases h1
    | .ann inner ty =>
      subst hTerm; unfold inferTerm at hInf
      obtain ⟨tySort, _, h1⟩ := except_bind_ok hInf
      have hMaxTy : termMaxSort ty ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2
      cases tySort with
      | space _ | cap | prop =>
        dsimp only at h1; split at h1
        · cases h1
        · obtain ⟨tv, hTv, h2⟩ := except_bind_ok h1
          obtain ⟨_, _, hOk⟩ := except_bind_ok h2; cases hOk
          exact ofVal1 (eval_valSpaceLe hProg hCtx.1 (termSpaceLe_of_maxSort
            hMaxTy) hTv)
            (by simp only [termMaxSort]; exact Nat.le_max_left _ _)
      | _ => cases h1
    | .pi kind mult dom cod =>
      subst hTerm; unfold inferTerm at hInf
      split at hInf
      · cases hInf
      · obtain ⟨domSort, hDomInf, h1⟩ := except_bind_ok hInf
        have hMaxDom : termMaxSort dom ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
        have hMaxCod : termMaxSort cod ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2
        have hDomB := (inferTerm_space_bound hProg hCtx hMaxDom hDomInf).1
        cases domSort with
        | space n =>
          obtain ⟨domV, hDomEv, h2⟩ := except_bind_ok h1
          obtain ⟨codSort, hCodInf, h3⟩ := except_bind_ok h2
          have hDomV :=
            eval_valSpaceLe hProg hCtx.1 (termSpaceLe_of_maxSort hMaxDom) hDomEv
          have hCodB :=
            (inferTerm_space_bound hProg (hCtx.pushFresh_max hDomV) hMaxCod
            hCodInf).1
          cases kind with
          | pure =>
            cases codSort with
            | space m =>
              simp only [Except.ok.injEq] at h3; subst h3
              have hLe : Nat.max n m ≤ termMaxSort (.pi .pure mult dom cod) :=
                by
                simp only [termMaxSort]; exact Nat.max_le.mpr ⟨Nat.le_trans
                  (hDomB n rfl) (Nat.le_max_left _ _),
                  Nat.le_trans (hCodB m rfl) (Nat.le_max_right _ _)⟩
              exact ⟨fun k hk => by cases hk; exact hLe, Or.inr ⟨Nat.max n m,
                rfl, hLe⟩⟩
            | prop =>
              simp only [Except.ok.injEq] at h3; subst h3
              exact ⟨fun _ hk => (by cases hk), Or.inl .prop⟩
            | _ => cases h3
          | cap =>
            cases codSort with
            | space _ | cap =>
              simp only [Except.ok.injEq] at h3; subst h3
              exact ⟨fun _ hk => (by cases hk), Or.inl .cap⟩
            | _ => cases h3
        | prop =>
          dsimp only at h1; split at h1
          · cases h1
          · obtain ⟨domV, hDomEv, h2⟩ := except_bind_ok h1
            obtain ⟨codSort, hCodInf, h3⟩ := except_bind_ok h2
            have hDomV :=
              eval_valSpaceLe hProg hCtx.1 (termSpaceLe_of_maxSort hMaxDom)
              hDomEv
            have hCodB :=
              (inferTerm_space_bound hProg (hCtx.pushFresh_max hDomV) hMaxCod
              hCodInf).1
            cases kind with
            | pure =>
              cases codSort with
              | space m =>
                simp only [Except.ok.injEq] at h3; subst h3
                have hLe : m ≤ termMaxSort (.pi .pure mult dom cod) := by
                  simp only [termMaxSort]; exact Nat.le_trans (hCodB m rfl)
                    (Nat.le_max_right _ _)
                exact ⟨fun k hk => by cases hk; exact hLe, Or.inr ⟨m, rfl, hLe⟩⟩
              | prop =>
                simp only [Except.ok.injEq] at h3; subst h3
                exact ⟨fun _ hk => (by cases hk), Or.inl .prop⟩
              | _ => cases h3
            | cap =>
              cases codSort with
              | space _ | cap =>
                simp only [Except.ok.injEq] at h3; subst h3
                exact ⟨fun _ hk => (by cases hk), Or.inl .cap⟩
              | _ => cases h3
        | cap =>
          dsimp only at h1; split at h1
          · cases h1
          · obtain ⟨_, _, h2⟩ := except_bind_ok h1
            obtain ⟨codSort, _, h3⟩ := except_bind_ok h2
            cases codSort with
            | space _ | cap =>
              simp only [Except.ok.injEq] at h3; subst h3
              exact ⟨fun _ hk => (by cases hk), Or.inl .cap⟩
            | _ => cases h3
        | _ => cases h1
    | .sigma m1 m2 a b =>
      subst hTerm; unfold inferTerm at hInf
      split at hInf
      · cases hInf
      · obtain ⟨aSort, hAInf, h1⟩ := except_bind_ok hInf
        have hMaxA : termMaxSort a ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
        have hMaxB : termMaxSort b ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2
        have hAB := (inferTerm_space_bound hProg hCtx hMaxA hAInf).1
        cases aSort with
        | space n =>
          obtain ⟨aV, hAEv, h2⟩ := except_bind_ok h1
          obtain ⟨bSort, hBInf, h3⟩ := except_bind_ok h2
          have hAV :=
            eval_valSpaceLe hProg hCtx.1 (termSpaceLe_of_maxSort hMaxA) hAEv
          have hBB :=
            (inferTerm_space_bound hProg (hCtx.pushFresh_max hAV) hMaxB hBInf).1
          cases bSort with
          | space m =>
            simp only [Except.ok.injEq] at h3; subst h3
            have hLe : Nat.max n m ≤ termMaxSort (.sigma m1 m2 a b) := by
              simp only [termMaxSort]; exact Nat.max_le.mpr ⟨Nat.le_trans (hAB n
                rfl) (Nat.le_max_left _ _),
                Nat.le_trans (hBB m rfl) (Nat.le_max_right _ _)⟩
            exact ⟨fun k hk => by cases hk; exact hLe, Or.inr ⟨Nat.max n m, rfl,
              hLe⟩⟩
          | prop =>
            dsimp only at h3; split at h3
            · cases h3
            · simp only [Except.ok.injEq] at h3; subst h3
              have hLe : n ≤ termMaxSort (.sigma m1 m2 a b) := by
                simp only [termMaxSort]; exact Nat.le_trans (hAB n rfl)
                  (Nat.le_max_left _ _)
              exact ⟨fun k hk => by cases hk; exact hLe, Or.inr ⟨n, rfl, hLe⟩⟩
          | _ => cases h3
        | _ => cases h1
    | .liftTy delta ty =>
      subst hTerm; unfold inferTerm at hInf
      split at hInf
      · cases hInf
      · obtain ⟨tySort, hTyInf, h1⟩ := except_bind_ok hInf
        have hMaxTy : termMaxSort ty ≤ 2 := by simp [termMaxSort] at hMax; omega
        have hTyB := (inferTerm_space_bound hProg hCtx hMaxTy hTyInf).1
        cases tySort with
        | space n =>
          simp only [Except.ok.injEq] at h1; subst h1
          have hLe : n + delta ≤ termMaxSort (.liftTy delta ty) := by
            simp only [termMaxSort]; have := hTyB n rfl; omega
          exact ⟨fun k hk => by cases hk; exact hLe, Or.inr ⟨n + delta, rfl,
            hLe⟩⟩
        | _ => cases h1
    | .app fn arg =>
      subst hTerm; unfold inferTerm at hInf
      obtain ⟨fnTy, hFnInf, h1⟩ := except_bind_ok hInf
      have hMaxFn : termMaxSort fn ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
      have hMaxArg : termMaxSort arg ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2
      have hFnV := (inferTerm_space_bound hProg hCtx hMaxFn hFnInf).2
      cases fnTy with
      | pi k m domVal codCl =>
        rcases codCl with ⟨clEnv, codBody⟩
        dsimp only at h1; split at h1
        · cases h1
        · obtain ⟨_, _, h2⟩ := except_bind_ok h1
          obtain ⟨argVal, hArgEv, hApp⟩ := except_bind_ok h2
          rcases hFnV with hPiV | ⟨_, hAbs, _⟩
          · cases hPiV with | pi _ hClEnv hCodBody =>
            have hArgV :=
              eval_valSpaceLe hProg hCtx.1 (termSpaceLe_of_maxSort hMaxArg)
              hArgEv
            exact ofVal1 (applyClosure_valSpaceLe hProg hClEnv hCodBody hArgV
              hApp)
              (by simp only [termMaxSort]; exact Nat.le_max_left _ _)
          · cases hAbs
      | _ => cases h1
    | .fst m1 m2 p =>
      subst hTerm; unfold inferTerm at hInf
      obtain ⟨pTy, hPInf, h1⟩ := except_bind_ok hInf
      have hMaxP : termMaxSort p ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax
      have hPV := (inferTerm_space_bound hProg hCtx hMaxP hPInf).2
      cases pTy with
      | sigma m1' m2' fstTy _ =>
        dsimp only at h1; split at h1
        · cases h1
        · split at h1
          · cases h1
          · simp only [Except.ok.injEq] at h1; subst h1
            rcases hPV with hSigV | ⟨_, hAbs, _⟩
            · cases hSigV with | sigma hFst _ _ =>
              exact ofVal1 hFst
                (by simp only [termMaxSort]; exact Nat.le_max_left _ _)
            · cases hAbs
      | _ => cases h1
    | .snd m1 m2 p =>
      subst hTerm; unfold inferTerm at hInf
      obtain ⟨pTy, hPInf, h1⟩ := except_bind_ok hInf
      have hMaxP : termMaxSort p ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax
      have hPV := (inferTerm_space_bound hProg hCtx hMaxP hPInf).2
      cases pTy with
      | sigma m1' m2' _ sndCl =>
        rcases sndCl with ⟨clEnv, sndBody⟩
        dsimp only at h1; split at h1
        · cases h1
        · split at h1
          · cases h1
          · obtain ⟨pVal, hPEv, h2⟩ := except_bind_ok h1
            obtain ⟨pFst, hFst, hApp⟩ := except_bind_ok h2
            rcases hPV with hSigV | ⟨_, hAbs, _⟩
            · cases hSigV with | sigma _ hClEnv hSndBody =>
              have hPFstV :=
                (eval_valSpaceLe hProg hCtx.1 (termSpaceLe_of_maxSort hMaxP)
                hPEv).fstVal hFst
              exact ofVal1 (applyClosure_valSpaceLe hProg hClEnv hSndBody hPFstV
                hApp)
                (by simp only [termMaxSort]; exact Nat.le_max_left _ _)
            · cases hAbs
      | _ => cases h1
    | .lower v =>
      subst hTerm; unfold inferTerm at hInf
      obtain ⟨vTy, hVInf, h1⟩ := except_bind_ok hInf
      have hMaxV : termMaxSort v ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax
      have hVV := (inferTerm_space_bound hProg hCtx hMaxV hVInf).2
      cases vTy with
      | liftTy _ innerTy =>
        simp only [Except.ok.injEq] at h1; subst h1
        rcases hVV with hLV | ⟨_, hAbs, _⟩
        · cases hLV with | liftTy hIn =>
          exact ofVal1 hIn
            (by simp only [termMaxSort]; exact Nat.le_max_left _ _)
        · cases hAbs
      | _ => cases h1
    | .letIn mult ty val body =>
      subst hTerm; unfold inferTerm at hInf
      obtain ⟨ctx', hHdr, hBodyInf⟩ := except_bind_ok hInf
      have hMaxTy : termMaxSort ty ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
      have hMaxVal : termMaxSort val ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2.1
      have hMaxBody : termMaxSort body ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2.2
      have hCtx' := checkLetHeader_space_bound hProg hCtx hMaxTy hMaxVal hHdr
      obtain ⟨hB1, hB2⟩ := inferTerm_space_bound hProg hCtx' hMaxBody hBodyInf
      have hBodyLe : termMaxSort body ≤ termMaxSort (.letIn mult ty val body) :=
        by
        simp only [termMaxSort]
        exact Nat.le_trans (Nat.le_max_right _ _)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      refine ⟨fun n hn => Nat.le_trans (hB1 n hn) hBodyLe, ?_⟩
      rcases hB2 with hV | ⟨n, rfl, hN⟩
      · exact Or.inl hV
      · exact Or.inr ⟨n, rfl, Nat.le_trans hN hBodyLe⟩
  termination_by (termSize t, (0 : Nat))
  decreasing_by
    all_goals
      (try subst hTerm)
      (try dsimp [termSize] at *)
      simp_wf
      try omega

  public theorem checkLetHeader_space_bound {fuel : Nat} {prog : CProgram}
      {bound lvl : Nat}
      (hProg : progSpaceBounded 2 prog = true)
      {stage : CheckStage} {allowCap : Bool} {ctx ctx' : CheckCtx}
      (hCtx : CtxSpaceLe lvl ctx) {mult : Mult} {ty val : Term}
      (hMaxTy : termMaxSort ty ≤ 2) (hMaxVal : termMaxSort val ≤ 2)
      (hHdr : checkLetHeader fuel prog bound stage allowCap ctx mult ty val
        = .ok ctx') :
      CtxSpaceLe lvl ctx' := by
    unfold checkLetHeader at hHdr; dsimp only at hHdr
    obtain ⟨tySort, _, h1⟩ := except_bind_ok hHdr
    cases tySort with
    | space _ | cap | prop =>
      dsimp only at h1; split at h1
      · cases h1
      · obtain ⟨tyVal, hTyEv, h2⟩ := except_bind_ok h1
        obtain ⟨_, _, h3⟩ := except_bind_ok h2
        obtain ⟨valSem, hValEv, hOk⟩ := except_bind_ok h3
        cases hOk
        exact hCtx.push (eval_valSpaceLe hProg hCtx.1 (termSpaceLe_of_maxSort
          hMaxTy) hTyEv)
          (eval_valSpaceLe hProg hCtx.1 (termSpaceLe_of_maxSort hMaxVal) hValEv)
    | _ => cases h1
end


end

end Proof.Core
