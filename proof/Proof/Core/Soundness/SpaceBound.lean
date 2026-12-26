module

public import Fun.Core.Check
public import Proof.Core.Soundness.SemEval

namespace Proof.Core

open Fun.Common
open Fun.Core

noncomputable section

/-! ## Syntactic Universe Bound Preservation (`inferTerm_space_bound`) -/

mutual
  @[expose] public def termSpaceLe (k : Nat) : Term → Prop
    | .space lvl => lvl ≤ k
    | .cap | .intTy _ | .unitTy | .unitLit | .boolTy | .boolLit _
    | .neverTy | .capRef _ | .var _ | .defRef _ | .intLit _
    | .prop | .propTrue | .trueIntro => True
    | .unitRec m s b => termSpaceLe k m ∧ termSpaceLe k s ∧ termSpaceLe k b
    | .boolRec m s t e =>
      termSpaceLe k m ∧ termSpaceLe k s ∧ termSpaceLe k t ∧ termSpaceLe k e
    | .neverRec m s => termSpaceLe k m ∧ termSpaceLe k s
    | .trapAbort _ c => termSpaceLe k c
    | .ann t ty => termSpaceLe k t ∧ termSpaceLe k ty
    | .pi _ _ a b | .primBin _ _ a b | .app a b
    | .refineTy a b | .refineMk a b | .propAnd a b
    | .predOf a b | .propAndIntro a b | .propWeaken a b
    | .liaProof _ a b _ =>
      termSpaceLe k a ∧ termSpaceLe k b
    | .intEqSubst _ m l r p b =>
      termSpaceLe k m ∧ termSpaceLe k l ∧ termSpaceLe k r ∧
        termSpaceLe k p ∧ termSpaceLe k b
    | .lam b | .tupleProj _ _ b | .baseOf b | .unrefine b | .proofOf b
    | .liftTy _ b | .lift b | .lower b | .isTrue b | .falseElim b =>
      termSpaceLe k b
    | .tupleTy fs => termListSpaceLe k fs
    | .tupleLit es => termListSpaceLe k es
    | .letIn _ ty v b => termSpaceLe k ty ∧ termSpaceLe k v ∧ termSpaceLe k b
    | .divUnchecked _ _ l r nz noOv =>
      termSpaceLe k l ∧ termSpaceLe k r ∧ termSpaceLe k nz ∧ termSpaceLe k noOv
    | .recCall _ args decProof =>
      termListSpaceLe k args ∧ termSpaceLe k decProof

  @[expose] public def termListSpaceLe (k : Nat) : List Term → Prop
    | [] => True
    | t :: ts => termSpaceLe k t ∧ termListSpaceLe k ts
end

mutual
  public theorem termSpaceLe_of_maxSort {k : Nat} {t : Term}
      (h : termMaxSort t ≤ k + 1) : termSpaceLe k t := by
    match t with
    | .space lvl =>
      simp only [termMaxSort] at h; simp only [termSpaceLe]; omega
    | .cap | .intTy _ | .unitTy | .unitLit | .boolTy
    | .boolLit _ | .neverTy | .capRef _ | .var _
    | .defRef _ | .intLit _ | .prop | .propTrue
    | .trueIntro => trivial
    | .unitRec m s b =>
      simp only [termMaxSort, Nat.max_le] at h
      exact ⟨termSpaceLe_of_maxSort h.2.1, termSpaceLe_of_maxSort h.2.2.1,
        termSpaceLe_of_maxSort h.2.2.2⟩
    | .boolRec m s t e =>
      simp only [termMaxSort, Nat.max_le] at h
      exact ⟨termSpaceLe_of_maxSort h.2.1, termSpaceLe_of_maxSort h.2.2.1,
        termSpaceLe_of_maxSort h.2.2.2.1, termSpaceLe_of_maxSort h.2.2.2.2⟩
    | .neverRec m s =>
      simp only [termMaxSort, Nat.max_le] at h
      exact ⟨termSpaceLe_of_maxSort h.2.1, termSpaceLe_of_maxSort h.2.2⟩
    | .trapAbort _ c =>
      dsimp only [termSpaceLe]; simp only [termMaxSort] at h
      exact termSpaceLe_of_maxSort h
    | .ann t ty =>
      simp only [termMaxSort, Nat.max_le] at h
      exact ⟨termSpaceLe_of_maxSort h.2.1, termSpaceLe_of_maxSort h.2.2⟩
    | .pi _ _ a b | .primBin _ _ a b | .refineTy a b
    | .propAnd a b | .predOf a b | .propAndIntro a b =>
      simp only [termMaxSort, Nat.max_le] at h
      exact ⟨termSpaceLe_of_maxSort h.1, termSpaceLe_of_maxSort h.2⟩
    | .app a b | .refineMk a b | .propWeaken a b | .liaProof _ a b _ =>
      simp only [termMaxSort, Nat.max_le] at h
      exact ⟨termSpaceLe_of_maxSort h.2.1, termSpaceLe_of_maxSort h.2.2⟩
    | .intEqSubst _ m l r p b =>
      simp only [termMaxSort, Nat.max_le] at h
      exact ⟨termSpaceLe_of_maxSort h.2.1, termSpaceLe_of_maxSort h.2.2.1,
        termSpaceLe_of_maxSort h.2.2.2.1, termSpaceLe_of_maxSort h.2.2.2.2.1,
        termSpaceLe_of_maxSort h.2.2.2.2.2⟩
    | .lam b | .lift b | .isTrue b | .falseElim b
    | .baseOf b =>
      dsimp only [termSpaceLe]; simp only [termMaxSort] at h
      exact termSpaceLe_of_maxSort h
    | .tupleProj _ _ b | .unrefine b | .proofOf b
    | .lower b =>
      dsimp only [termSpaceLe]; simp only [termMaxSort, Nat.max_le] at h
      exact termSpaceLe_of_maxSort h.2
    | .liftTy _ b =>
      dsimp only [termSpaceLe]; simp only [termMaxSort] at h
      exact termSpaceLe_of_maxSort (Nat.le_trans (Nat.le_add_left _ _) h)
    | .tupleTy fs =>
      simp only [termMaxSort] at h; exact termListSpaceLe_of_maxSort h
    | .tupleLit es =>
      simp only [termMaxSort] at h; exact termListSpaceLe_of_maxSort h
    | .letIn _ ty v b =>
      simp only [termMaxSort, Nat.max_le] at h
      exact ⟨termSpaceLe_of_maxSort h.2.1, termSpaceLe_of_maxSort h.2.2.1,
        termSpaceLe_of_maxSort h.2.2.2⟩
    | .divUnchecked _ _ l r nz noOv =>
      simp only [termMaxSort, Nat.max_le] at h
      exact ⟨termSpaceLe_of_maxSort h.1, termSpaceLe_of_maxSort h.2.1,
        termSpaceLe_of_maxSort h.2.2.1, termSpaceLe_of_maxSort h.2.2.2⟩
    | .recCall _ args decProof =>
      simp only [termMaxSort, Nat.max_le] at h
      exact ⟨termListSpaceLe_of_maxSort h.2.1, termSpaceLe_of_maxSort h.2.2⟩
  termination_by sizeOf t

  public theorem termListSpaceLe_of_maxSort {k : Nat} {ts : List Term}
      (h : termMaxSortList ts ≤ k + 1) : termListSpaceLe k ts := by
    match ts with
    | [] => trivial
    | t :: ts =>
      simp only [termMaxSortList, Nat.max_le] at h
      exact ⟨termSpaceLe_of_maxSort h.1, termListSpaceLe_of_maxSort h.2⟩
  termination_by sizeOf ts
end

mutual
  public theorem termSpaceLe_shiftTerm {k : Nat} {t : Term}
      {delta cutoff : Nat} (h : termSpaceLe k t) :
      termSpaceLe k (shiftTerm delta cutoff t) := by
    match t with
    | .space _ => exact h
    | .cap | .intTy _ | .unitTy | .unitLit | .boolTy
    | .boolLit _ | .neverTy | .capRef _ | .defRef _ | .intLit _
    | .prop | .propTrue | .trueIntro => trivial
    | .var ix =>
      dsimp only [shiftTerm]; split <;> trivial
    | .unitRec _ _ _ =>
      exact ⟨termSpaceLe_shiftTerm h.1, termSpaceLe_shiftTerm h.2.1,
        termSpaceLe_shiftTerm h.2.2⟩
    | .boolRec _ _ _ _ =>
      exact ⟨termSpaceLe_shiftTerm h.1, termSpaceLe_shiftTerm h.2.1,
        termSpaceLe_shiftTerm h.2.2.1, termSpaceLe_shiftTerm h.2.2.2⟩
    | .neverRec _ _ =>
      exact ⟨termSpaceLe_shiftTerm h.1, termSpaceLe_shiftTerm h.2⟩
    | .trapAbort _ c =>
      dsimp only [termSpaceLe] at h; exact termSpaceLe_shiftTerm (t := c) h
    | .ann _ _ =>
      exact ⟨termSpaceLe_shiftTerm h.1, termSpaceLe_shiftTerm h.2⟩
    | .pi _ _ _ _ | .primBin _ _ _ _ | .app _ _ | .refineTy _ _
    | .refineMk _ _ | .propAnd _ _ | .predOf _ _ | .propAndIntro _ _
    | .propWeaken _ _ | .liaProof _ _ _ _ =>
      exact ⟨termSpaceLe_shiftTerm h.1, termSpaceLe_shiftTerm h.2⟩
    | .intEqSubst _ _ _ _ _ _ =>
      exact ⟨termSpaceLe_shiftTerm h.1, termSpaceLe_shiftTerm h.2.1,
        termSpaceLe_shiftTerm h.2.2.1, termSpaceLe_shiftTerm h.2.2.2.1,
        termSpaceLe_shiftTerm h.2.2.2.2⟩
    | .lam b | .tupleProj _ _ b | .baseOf b | .unrefine b | .proofOf b
    | .liftTy _ b | .lift b | .lower b | .isTrue b | .falseElim b =>
      dsimp only [termSpaceLe] at h; exact termSpaceLe_shiftTerm (t := b) h
    | .tupleTy fs =>
      dsimp only [termSpaceLe] at h
      exact termListSpaceLe_shiftFields (fs := fs) h
    | .tupleLit es =>
      dsimp only [termSpaceLe] at h
      exact termListSpaceLe_shiftList (es := es) h
    | .letIn _ _ _ _ =>
      exact ⟨termSpaceLe_shiftTerm h.1, termSpaceLe_shiftTerm h.2.1,
        termSpaceLe_shiftTerm h.2.2⟩
    | .divUnchecked _ _ _ _ _ _ =>
      exact ⟨termSpaceLe_shiftTerm h.1, termSpaceLe_shiftTerm h.2.1,
        termSpaceLe_shiftTerm h.2.2.1, termSpaceLe_shiftTerm h.2.2.2⟩
    | .recCall _ _ _ =>
      exact ⟨termListSpaceLe_shiftList h.1, termSpaceLe_shiftTerm h.2⟩
  termination_by sizeOf t

  public theorem termListSpaceLe_shiftFields {k : Nat} {fs : List Term}
      {delta cutoff : Nat} (h : termListSpaceLe k fs) :
      termListSpaceLe k (shiftFields delta cutoff fs) := by
    match fs with
    | [] => trivial
    | _ :: _ =>
      exact ⟨termSpaceLe_shiftTerm h.1, termListSpaceLe_shiftFields h.2⟩
  termination_by sizeOf fs

  public theorem termListSpaceLe_shiftList {k : Nat} {es : List Term}
      {delta cutoff : Nat} (h : termListSpaceLe k es) :
      termListSpaceLe k (shiftList delta cutoff es) := by
    match es with
    | [] => trivial
    | _ :: _ =>
      exact ⟨termSpaceLe_shiftTerm h.1, termListSpaceLe_shiftList h.2⟩
  termination_by sizeOf es
end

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
    Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) h)
  exact ⟨fun p hp => Nat.le_trans ((foldl_max_ge d.params 0).2 p hp) hP,
    Nat.le_trans (Nat.le_max_left _ _) hRB,
      Nat.le_trans (Nat.le_max_right _ _) hRB⟩

public theorem defMaxSort_decreases {d : CDef} {maxLvl : Nat}
    (h : defMaxSort d ≤ maxLvl) {mTy : IntType} {mTerm : Term}
    (hDec : d.decreases = some (mTy, mTerm)) :
    termMaxSort mTerm ≤ maxLvl := by
  unfold defMaxSort at h
  rw [hDec] at h
  exact Nat.le_trans (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_right _ _) h)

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
    | propTrue : ValSpaceLe k lvl .propTrue
    | propAnd {l rEnv rBody} :
        ValSpaceLe k lvl l → ValListSpaceLe k lvl rEnv →
          termSpaceLe k rBody →
        ValSpaceLe k lvl (.propAnd l ⟨rEnv, rBody⟩)
    | trueIntro : ValSpaceLe k lvl .trueIntro
    | pi {pk m dom clEnv codBody} :
        ValSpaceLe k lvl dom → ValListSpaceLe k lvl clEnv →
          termSpaceLe k codBody →
        ValSpaceLe k lvl (.pi pk m dom ⟨clEnv, codBody⟩)
    | lam {clEnv body} :
        ValListSpaceLe k lvl clEnv → termSpaceLe k body →
        ValSpaceLe k lvl (.lam ⟨clEnv, body⟩)
    | tupleTy {baseOnly env fields} :
        ValListSpaceLe k lvl env → termListSpaceLe k fields →
        ValSpaceLe k lvl (.tupleTy baseOnly env fields)
    | tupleLit {elems} :
        ValListSpaceLe k lvl elems → ValSpaceLe k lvl (.tupleLit elems)
    | refineTy {ty pEnv pBody} :
        ValSpaceLe k lvl ty → ValListSpaceLe k lvl pEnv →
          termSpaceLe k pBody →
        ValSpaceLe k lvl (.refineTy ty ⟨pEnv, pBody⟩)
    | refineMk {v pf} :
        ValSpaceLe k lvl v → ValSpaceLe k lvl pf →
        ValSpaceLe k lvl (.refineMk v pf)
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
    | tupleProj {ix arity t} :
        NeuSpaceLe k lvl t → NeuSpaceLe k lvl (.tupleProj ix arity t)
    | baseOf {ty} : NeuSpaceLe k lvl ty → NeuSpaceLe k lvl (.baseOf ty)
    | predOf {ty v} :
        NeuSpaceLe k lvl ty → ValSpaceLe k lvl v →
        NeuSpaceLe k lvl (.predOf ty v)
    | unrefine {t} : NeuSpaceLe k lvl t → NeuSpaceLe k lvl (.unrefine t)
    | proofOf {t} : NeuSpaceLe k lvl t → NeuSpaceLe k lvl (.proofOf t)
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
    | propTrue => exact .propTrue
    | propAnd hl he hr => exact .propAnd (hl.mono_lvl hLe) (he.mono_lvl hLe) hr
    | trueIntro => exact .trueIntro
    | pi hd he hc => exact .pi (hd.mono_lvl hLe) (he.mono_lvl hLe) hc
    | lam he hb => exact .lam (he.mono_lvl hLe) hb
    | tupleTy he hfs => exact .tupleTy (he.mono_lvl hLe) hfs
    | tupleLit hes => exact .tupleLit (hes.mono_lvl hLe)
    | refineTy ht he hp =>
      exact .refineTy (ht.mono_lvl hLe) (he.mono_lvl hLe) hp
    | refineMk hv hp => exact .refineMk (hv.mono_lvl hLe) (hp.mono_lvl hLe)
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
    | tupleProj ht => exact .tupleProj (ht.mono_lvl hLe)
    | baseOf hty => exact .baseOf (hty.mono_lvl hLe)
    | predOf hty hv => exact .predOf (hty.mono_lvl hLe) (hv.mono_lvl hLe)
    | unrefine ht => exact .unrefine (ht.mono_lvl hLe)
    | proofOf ht => exact .proofOf (ht.mono_lvl hLe)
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
    | propTrue => exact .propTrue
    | trueIntro => exact .trueIntro
    | intLit w => exact .intLit w
    | pi hD hE =>
      cases hSp with | pi hSD hSE _ =>
      exact .pi (hD.agree_lt hAgree hSD) (hE.agree_lt hAgree hSE)
    | lam hE =>
      cases hSp with | lam hSE _ =>
      exact .lam (hE.agree_lt hAgree hSE)
    | tupleTy hE =>
      cases hSp with | tupleTy hSE _ =>
      exact .tupleTy (hE.agree_lt hAgree hSE)
    | tupleLit hEs =>
      cases hSp with | tupleLit hSEs =>
      exact .tupleLit (hEs.agree_lt hAgree hSEs)
    | refineTy hT hE =>
      cases hSp with | refineTy hST hSE _ =>
      exact .refineTy (hT.agree_lt hAgree hST) (hE.agree_lt hAgree hSE)
    | refineMk hV =>
      cases hSp with | refineMk hSV _ =>
      exact .refineMk (hV.agree_lt hAgree hSV)
    | propAndTrueLeft hP hL hE hB =>
      cases hSp with | propAnd hSL hSE _ =>
      exact .propAndTrueLeft hP (hL.agree_lt hAgree hSL)
        (hE.agree_lt hAgree hSE) hB
    | propAndVar1True hP hL hNe hQ =>
      cases hSp with | propAnd hSL hSE _ =>
      cases hSE with | cons hSQ _ =>
      exact .propAndVar1True hP (hL.agree_lt hAgree hSL) hNe
        (hQ.agree_lt hAgree hSQ)
    | propAndVar1 hL hLNe hQ hQNe =>
      cases hSp with | propAnd hSL hSE _ =>
      cases hSE with | cons hSQ _ =>
      exact .propAndVar1 (hL.agree_lt hAgree hSL) hLNe
        (hQ.agree_lt hAgree hSQ) hQNe
    | propAnd hL hNe hBody hE =>
      cases hSp with | propAnd hSL hSE _ =>
      exact .propAnd (hL.agree_lt hAgree hSL) hNe hBody
        (hE.agree_lt hAgree hSE)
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
    | appTrueIntro hF =>
      cases hSp with | app hSF _ =>
      exact .appTrueIntro (hF.agree_lt hAgree hSF)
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
    | tupleProj hT hLen hGet =>
      cases hSp with | tupleProj hST =>
      exact .tupleProj (hT.agree_lt hAgree hST) hLen hGet
    | baseOf hT hB =>
      cases hSp with | baseOf hST =>
      exact .baseOf (hT.agree_lt hAgree hST) hB
    | predOf hT hV hP =>
      cases hSp with | predOf hST hSV =>
      exact .predOf (hT.agree_lt hAgree hST) (hV.agree_lt hAgree hSV) hP
    | unrefine hT =>
      cases hSp with | unrefine hST =>
      exact .unrefine (hT.agree_lt hAgree hST)
    | proofOf _ => exact .proofOf _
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

public theorem neuSpaceLe_foldl_app_inv {k lvl : Nat} :
    ∀ {args : List Val} {init : Neutral},
      NeuSpaceLe k lvl (args.foldl Neutral.app init) →
      NeuSpaceLe k lvl init ∧ ValListSpaceLe k lvl args
  | [], _, h => ⟨h, .nil⟩
  | a :: rest, init, h => by
    simp only [List.foldl_cons] at h
    obtain ⟨hStep, hRest⟩ := neuSpaceLe_foldl_app_inv (args := rest) h
    cases hStep with | app hInit hA => exact ⟨hInit, .cons hA hRest⟩

mutual
  private theorem EvalValSemRaw.strengthen_aux {prog : CProgram}
      {Δ : DefTable prog} {k lvl lvl' : Nat} {ρ ρ' : Nat → SemEntry prog}
      {e : SemEntry prog} (hLvl : lvl' = lvl + 1)
      (hRho : ρ' = updateAssign ρ lvl e)
      {v : Val} {T : SemTy prog} {sv : SemVal T} {c : CVal}
      (hEv : EvalValSemRaw prog Δ lvl' ρ' v T sv c) :
      ValSpaceLe k lvl v →
      EvalValSemRaw prog Δ lvl ρ v T sv c := by
    cases hEv with
    | ofProp hAll hRel =>
      subst hLvl hRho; intro hSp
      refine .ofProp (fun {lvl'' ρ''} hExt => ?_) hRel
      have hEv' := hAll (lvl' := Nat.max (lvl + 1) lvl'')
        (ρ' := updateAssign ρ'' lvl e) ⟨Nat.le_max_left _ _, fun l hLt => by
          by_cases hEq : l = lvl
          · subst hEq; simp [updateAssign]
          · have hLt' : l < lvl := by omega
            simp [updateAssign, hEq, hExt.2 l hLt']⟩
      exact hEv'.agree_lt (fun l hLt => by
        simp [updateAssign, Nat.ne_of_lt hLt]) hSp
    | neu hN =>
      intro hSp; cases hSp with | neu hSN =>
      exact .neu (hN.strengthen_aux hLvl hRho hSN)
    | space0 => exact fun _ => .space0
    | space1 => exact fun _ => .space1
    | prop => exact fun _ => .prop
    | propTrue => exact fun _ => .propTrue
    | intTy ty => exact fun _ => .intTy ty
    | unitTy => exact fun _ => .unitTy
    | boolTy => exact fun _ => .boolTy
    | neverTy => exact fun _ => .neverTy
    | unitLit => exact fun _ => .unitLit
    | boolLit b => exact fun _ => .boolLit b
    | intLit w => exact fun _ => .intLit w
    | trueIntro => exact fun _ => .trueIntro
    | isTrue hC hT hV =>
      intro hSp; cases hSp with | isTrue hSC =>
      exact .isTrue (hC.strengthen_aux hLvl hRho hSC) hT hV
    | propAndTrueLeft hL hTl hVl hE hAll hLp hR hP =>
      intro hSp; cases hSp with | propAnd hSL hSE _ =>
      exact .propAndTrueLeft (hL.strengthen_aux hLvl hRho hSL) hTl hVl
        (hE.strengthen_aux hLvl hRho hSE) hAll hLp hR hP
    | propAndVar1True heQ hL hTl hVl hNe hP hQ hAll =>
      intro hSp; cases hSp with | propAnd hSL hSE _ =>
      cases hSE with | cons hSQ _ =>
      exact .propAndVar1True heQ (hL.strengthen_aux hLvl hRho hSL) hTl hVl hNe
        hP (hQ.strengthen_aux hLvl hRho hSQ) hAll
    | propAndVar1 hNeQ hL hTl hVl hNe hQ hAll =>
      intro hSp; cases hSp with | propAnd hSL hSE _ =>
      cases hSE with | cons hSQ _ =>
      exact .propAndVar1 hNeQ (hL.strengthen_aux hLvl hRho hSL) hTl hVl hNe
        (hQ.strengthen_aux hLvl hRho hSQ) hAll
    | propAnd hL hTl hVl hNe hNot hE hAll =>
      intro hSp; cases hSp with | propAnd hSL hSE _ =>
      exact .propAnd (hL.strengthen_aux hLvl hRho hSL) hTl hVl hNe hNot
        (hE.strengthen_aux hLvl hRho hSE) hAll
    | pi hD hTd hVd hE hCod =>
      intro hSp; cases hSp with | pi hSD hSE _ =>
      exact .pi (hD.strengthen_aux hLvl hRho hSD) hTd hVd
        (hE.strengthen_aux hLvl hRho hSE) hCod
    | lam hE hBody =>
      intro hSp; cases hSp with | lam hSE _ =>
      exact .lam (hE.strengthen_aux hLvl hRho hSE) hBody
    | tupleTy hE hT =>
      intro hSp; cases hSp with | tupleTy hSE _ =>
      exact .tupleTy (hE.strengthen_aux hLvl hRho hSE) hT
    | tupleTyBase hE hT =>
      intro hSp; cases hSp with | tupleTy hSE _ =>
      exact .tupleTyBase (hE.strengthen_aux hLvl hRho hSE) hT
    | tupleLit hTy hVal hElems hP =>
      intro hSp; cases hSp with | tupleLit hSE =>
      exact .tupleLit hTy hVal (hElems.strengthen_aux hLvl hRho hSE) hP
    | refineTy hTy hTt hVt hE hP =>
      intro hSp; cases hSp with | refineTy hST hSE _ =>
      exact .refineTy (hTy.strengthen_aux hLvl hRho hST) hTt hVt
        (hE.strengthen_aux hLvl hRho hSE) hP
    | refineMk hV hTv hVv hP =>
      intro hSp; cases hSp with | refineMk hSV _ =>
      exact .refineMk (hV.strengthen_aux hLvl hRho hSV) hTv hVv hP
    | liftTy hT hTt hVt =>
      intro hSp; cases hSp with | liftTy hST =>
      exact .liftTy (hT.strengthen_aux hLvl hRho hST) hTt hVt
    | lift hV hTv hVv =>
      intro hSp; cases hSp with | lift hSV =>
      exact .lift (hV.strengthen_aux hLvl hRho hSV) hTv hVv
    | unrefineNeu hN hT hV =>
      intro hSp; cases hSp with | neu hSN =>
      exact .unrefineNeu (hN.strengthen_aux hLvl hRho hSN) hT hV
  termination_by sizeOf v
  decreasing_by
    all_goals first
      | decreasing_trivial
      | (simp +arith at *; omega)

  private theorem EvalNeuSem.strengthen_aux {prog : CProgram}
      {Δ : DefTable prog} {k lvl lvl' : Nat} {ρ ρ' : Nat → SemEntry prog}
      {e : SemEntry prog} (hLvl : lvl' = lvl + 1)
      (hRho : ρ' = updateAssign ρ lvl e)
      {n : Neutral} {T : SemTy prog} {sv : SemVal T} {c : CVal}
      (hSp : NeuSpaceLe k lvl n)
      (hEv : EvalNeuSem prog Δ lvl' ρ' n T sv c) :
      EvalNeuSem prog Δ lvl ρ n T sv c := by
    match hEv with
    | .var (vLvl := l) _ =>
      subst hLvl hRho
      cases hSp with | var hLt =>
      have hUp : updateAssign ρ lvl e l = ρ l := by
        simp [updateAssign, Nat.ne_of_lt hLt]
      rw [hUp]; exact .var hLt
    | .defRef hD hP hDel hC => exact .defRef hD hP hDel hC
    | .recApp (args := args) hMatch hEq hRec hLen hArgs hM hTm hVm hLt hCEv
        hWit hRel =>
      have hRecSz : sizeOf args - 1 < sizeOf n := by
        rw [hEq]; exact sizeOf_foldl_app_gt_list _ _
      subst hEq
      have hArgsSp := (neuSpaceLe_foldl_app_inv hSp).2
      exact .recApp hMatch rfl hRec hLen
        (hArgs.strengthen_aux hLvl hRho hArgsSp) hM hTm hVm hLt hCEv hWit hRel
    | .app hF hBf hA hTa hVa hC =>
      cases hSp with | app hSF hSA =>
      exact .app (hF.strengthen_aux hLvl hRho hSF) hBf
        (hA.strengthen_aux hLvl hRho hSA) hTa hVa hC
    | .appTrueIntro hF hBf hA hTa hVa hP =>
      cases hSp with | app hSF hSA =>
      exact .appTrueIntro (hF.strengthen_aux hLvl hRho hSF) hBf
        (hA.strengthen_aux hLvl hRho hSA) hTa hVa hP
    | .primBinInt hOp hL hBl hR hBr =>
      cases hSp with | primBin hSL hSR =>
      exact .primBinInt hOp (hL.strengthen_aux hLvl hRho hSL) hBl
        (hR.strengthen_aux hLvl hRho hSR) hBr
    | .primBinCmp hOp hL hBl hR hBr =>
      cases hSp with | primBin hSL hSR =>
      exact .primBinCmp hOp (hL.strengthen_aux hLvl hRho hSL) hBl
        (hR.strengthen_aux hLvl hRho hSR) hBr
    | .divUnchecked hL hBl hR hBr hNz hTnz hVnz hNov hTnov hVnov hZ hOv =>
      cases hSp with | divUnchecked hSL hSR hSNz hSNov =>
      exact .divUnchecked (hL.strengthen_aux hLvl hRho hSL) hBl
        (hR.strengthen_aux hLvl hRho hSR) hBr
        (hNz.strengthen_aux hLvl hRho hSNz) hTnz hVnz
        (hNov.strengthen_aux hLvl hRho hSNov) hTnov hVnov hZ hOv
    | .unitRec hM hMS hS hTs hB hTb hVb =>
      cases hSp with | unitRec hSM _ hSS hSB =>
      exact .unitRec (hM.strengthen_aux hLvl hRho hSM) hMS
        (hS.strengthen_aux hLvl hRho hSS) hTs
        (hB.strengthen_aux hLvl hRho hSB) hTb hVb
    | .boolRecTrue hM hMS hS hBs hTEnv hT =>
      cases hSp with | boolRec hSM _ hSS hST _ _ _ =>
      exact .boolRecTrue (hM.strengthen_aux hLvl hRho hSM) hMS
        (hS.strengthen_aux hLvl hRho hSS) hBs
        (hTEnv.strengthen_aux hLvl hRho hST) hT
    | .boolRecFalse hM hMS hS hBs hEEnv hE =>
      cases hSp with | boolRec hSM _ hSS _ _ hSE _ =>
      exact .boolRecFalse (hM.strengthen_aux hLvl hRho hSM) hMS
        (hS.strengthen_aux hLvl hRho hSS) hBs
        (hEEnv.strengthen_aux hLvl hRho hSE) hE
    | .tupleProj hLen hAr hIx hT hBt hGet =>
      cases hSp with | tupleProj hST =>
      exact .tupleProj hLen hAr hIx (hT.strengthen_aux hLvl hRho hST) hBt hGet
    | .baseOf hT hTt hVt hB =>
      cases hSp with | baseOf hST =>
      exact .baseOf (hT.strengthen_aux hLvl hRho hST) hTt hVt hB
    | .predOf hT hTt hVt hV hTv hVv hP =>
      cases hSp with | predOf hST hSV =>
      exact .predOf (hT.strengthen_aux hLvl hRho hST) hTt hVt
        (hV.strengthen_aux hLvl hRho hSV) hTv hVv hP
    | .unrefine hT hTt hVt =>
      cases hSp with | unrefine hST =>
      exact .unrefine (hT.strengthen_aux hLvl hRho hST) hTt hVt
    | .proofOf hT hTt hVt =>
      cases hSp with | proofOf hST =>
      exact .proofOf (hT.strengthen_aux hLvl hRho hST) hTt hVt
    | .lower hV hBv =>
      cases hSp with | lower hSV =>
      exact .lower (hV.strengthen_aux hLvl hRho hSV) hBv
  termination_by sizeOf n
  decreasing_by
    all_goals first
      | decreasing_trivial
      | exact hRecSz
      | (simp +arith at *; omega)

  private theorem EvalValListSem.strengthen_aux {prog : CProgram}
      {Δ : DefTable prog} {k lvl lvl' : Nat} {ρ ρ' : Nat → SemEntry prog}
      {e : SemEntry prog} (hLvl : lvl' = lvl + 1)
      (hRho : ρ' = updateAssign ρ lvl e)
      {vs : List Val} {sEnv : List (SemEntry prog)}
      (hSp : ValListSpaceLe k lvl vs)
      (hEv : EvalValListSem prog Δ lvl' ρ' vs sEnv) :
      EvalValListSem prog Δ lvl ρ vs sEnv := by
    match hEv with
    | .nil => exact .nil
    | .cons hV hT hSv hRel hVs =>
      cases hSp with | cons hSV hSVs =>
      exact .cons (hV.strengthen_aux hLvl hRho hSV) hT hSv hRel
        (hVs.strengthen_aux hLvl hRho hSVs)
  termination_by sizeOf vs - 1
  decreasing_by
    all_goals first
      | exact val_lt_list_sub_one _ _
      | exact list_sub_one_lt_cons _ _

  private theorem EvalValTupleElems.strengthen_aux {prog : CProgram}
      {Δ : DefTable prog} {k lvl lvl' : Nat} {ρ ρ' : Nat → SemEntry prog}
      {e : SemEntry prog} (hLvl : lvl' = lvl + 1)
      (hRho : ρ' = updateAssign ρ lvl e)
      {n : Nat} {T : TupleSem}
      {vT : TupleTail0 prog n T} {vs : List Val} {x : T.Carrier}
      {cs : List CVal}
      (hSp : ValListSpaceLe k lvl vs)
      (hEv : EvalValTupleElems prog Δ lvl' ρ' vT vs x cs) :
      EvalValTupleElems prog Δ lvl ρ vT vs x cs := by
    match hEv with
    | .last hV hT hV' =>
      cases hSp with | cons hSV _ =>
      exact .last (hV.strengthen_aux hLvl hRho hSV) hT hV'
    | .cons hV hT hV' hRest =>
      cases hSp with | cons hSV hSVs =>
      exact .cons (hV.strengthen_aux hLvl hRho hSV) hT hV'
        (hRest.strengthen_aux hLvl hRho hSVs)
  termination_by sizeOf vs
end

public theorem EvalValSemRaw.strengthen {prog : CProgram} {Δ : DefTable prog}
    {k lvl : Nat} {ρ : Nat → SemEntry prog} {e : SemEntry prog}
    {v : Val} {T : SemTy prog} {sv : SemVal T} {c : CVal}
    (hSp : ValSpaceLe k lvl v)
    (hEv : EvalValSemRaw prog Δ (lvl + 1) (updateAssign ρ lvl e) v T sv c) :
    EvalValSemRaw prog Δ lvl ρ v T sv c :=
  hEv.strengthen_aux rfl rfl hSp

public theorem EvalNeuSem.strengthen {prog : CProgram} {Δ : DefTable prog}
    {k lvl : Nat} {ρ : Nat → SemEntry prog} {e : SemEntry prog}
    {n : Neutral} {T : SemTy prog} {sv : SemVal T} {c : CVal}
    (hSp : NeuSpaceLe k lvl n)
    (hEv : EvalNeuSem prog Δ (lvl + 1) (updateAssign ρ lvl e) n T sv c) :
    EvalNeuSem prog Δ lvl ρ n T sv c :=
  hEv.strengthen_aux rfl rfl hSp

public theorem EvalValListSem.strengthen {prog : CProgram} {Δ : DefTable prog}
    {k lvl : Nat} {ρ : Nat → SemEntry prog} {e : SemEntry prog}
    {vs : List Val} {sEnv : List (SemEntry prog)}
    (hSp : ValListSpaceLe k lvl vs)
    (hEv : EvalValListSem prog Δ (lvl + 1) (updateAssign ρ lvl e) vs sEnv) :
    EvalValListSem prog Δ lvl ρ vs sEnv :=
  hEv.strengthen_aux rfl rfl hSp

public theorem EvalValTupleElems.strengthen {prog : CProgram}
    {Δ : DefTable prog} {k lvl : Nat} {ρ : Nat → SemEntry prog}
    {e : SemEntry prog} {n : Nat} {T : TupleSem}
    {vT : TupleTail0 prog n T} {vs : List Val} {x : T.Carrier}
    {cs : List CVal}
    (hSp : ValListSpaceLe k lvl vs)
    (hEv : EvalValTupleElems prog Δ (lvl + 1)
      (updateAssign ρ lvl e) vT vs x cs) :
    EvalValTupleElems prog Δ lvl ρ vT vs x cs :=
  hEv.strengthen_aux rfl rfl hSp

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

public theorem NeuSpaceLe.stripUnrefineNeu {k lvl : Nat} :
    ∀ {n : Neutral}, NeuSpaceLe k lvl n → NeuSpaceLe k lvl (stripUnrefineNeu n)
  | .unrefine n, h => by
    cases h with | unrefine hn => exact hn.stripUnrefineNeu
  | .var _, h | .defRef _, h | .app _ _, h | .primBin _ _ _ _, h
  | .unitRec _ _ _, h | .boolRec _ _ _ _, h | .neverRec _ _, h
  | .trapAbort _ _, h | .tupleProj _ _ _, h | .baseOf _, h | .predOf _ _, h
  | .proofOf _, h | .lower _, h | .falseElim _, h
  | .divUnchecked _ _ _ _ _ _, h => h

mutual
  public theorem ValSpaceLe.unrefineVal {k lvl : Nat} :
      ∀ {v : Val},
        ValSpaceLe k lvl v → ValSpaceLe k lvl (Fun.Core.unrefineVal v)
    | .refineMk v _, h => by
      cases h with | refineMk hv _ =>
      simp only [Fun.Core.unrefineVal]; exact hv.unrefineVal
    | .tupleLit es, h => by
      cases h with | tupleLit hes =>
      simp only [Fun.Core.unrefineVal]
      exact .tupleLit (ValListSpaceLe.map_unrefineVal hes)
    | .space _, h | .cap, h | .intTy _, h | .unitTy, h | .unitLit, h
    | .boolTy, h | .boolLit _, h | .neverTy, h | .capRef _, h
    | .pi _ _ _ _, h | .lam _, h | .intLit _, h | .tupleTy _ _ _, h
    | .refineTy _ _, h | .liftTy _ _, h | .lift _, h | .prop, h
    | .propTrue, h | .propAnd _ _, h | .isTrue _, h | .trueIntro, h
    | .neu _, h => by simp only [Fun.Core.unrefineVal]; exact h

  public theorem ValListSpaceLe.map_unrefineVal {k lvl : Nat} :
      ∀ {vs : List Val}, ValListSpaceLe k lvl vs →
      ValListSpaceLe k lvl (vs.map Fun.Core.unrefineVal)
    | [], _ => .nil
    | _ :: _, .cons hv hvs =>
      .cons (ValSpaceLe.unrefineVal hv) (ValListSpaceLe.map_unrefineVal hvs)
end

mutual
  public theorem ValSpaceLe.unrefineForConv {k lvl : Nat} :
      ∀ {v : Val},
      ValSpaceLe k lvl v → ValSpaceLe k lvl (Fun.Core.unrefineForConv v)
    | .refineMk v _, h => by
      cases h with | refineMk hv _ =>
      simp only [Fun.Core.unrefineForConv]; exact hv.unrefineForConv
    | .tupleLit es, h => by
      cases h with | tupleLit hes =>
      simp only [Fun.Core.unrefineForConv]
      exact .tupleLit (ValListSpaceLe.map_unrefineForConv hes)
    | .neu n, h => by
      cases h with | neu hn =>
      simp only [Fun.Core.unrefineForConv]
      exact .neu hn.stripUnrefineNeu
    | .space _, h | .cap, h | .intTy _, h | .unitTy, h | .unitLit, h
    | .boolTy, h | .boolLit _, h | .neverTy, h | .capRef _, h
    | .pi _ _ _ _, h | .lam _, h | .intLit _, h | .tupleTy _ _ _, h
    | .refineTy _ _, h | .liftTy _ _, h | .lift _, h | .prop, h
    | .propTrue, h | .propAnd _ _, h | .isTrue _, h | .trueIntro, h => by
      simp only [Fun.Core.unrefineForConv]; exact h

  public theorem ValListSpaceLe.map_unrefineForConv {k lvl : Nat} :
      ∀ {vs : List Val}, ValListSpaceLe k lvl vs →
      ValListSpaceLe k lvl (vs.map Fun.Core.unrefineForConv)
    | [], _ => .nil
    | _ :: _, .cons hv hvs =>
      .cons (ValSpaceLe.unrefineForConv hv)
        (ValListSpaceLe.map_unrefineForConv hvs)
end

public theorem ValSpaceLe.baseOfVal {k lvl : Nat} :
    ∀ {tv v : Val}, ValSpaceLe k lvl tv → baseOfVal tv = .ok v →
    ValSpaceLe k lvl v
  | .intTy ty, _, h, hOk => by
    simp only [Fun.Core.baseOfVal, Except.ok.injEq] at hOk
    subst hOk; exact h
  | .boolTy, _, h, hOk | .unitTy, _, h, hOk | .neverTy, _, h, hOk
  | .pi _ _ _ _, _, h, hOk | .liftTy _ _, _, h, hOk | .capRef _, _, h, hOk => by
    simp only [Fun.Core.baseOfVal, Except.ok.injEq] at hOk
    subst hOk; exact h
  | .tupleTy _ env fs, _, h, hOk => by
    simp only [Fun.Core.baseOfVal, Except.ok.injEq] at hOk; subst hOk
    cases h with | tupleTy henv hfs => exact .tupleTy henv hfs
  | .refineTy t _, _, h, hOk => by
    cases h with | refineTy ht _ _ => exact ht.baseOfVal hOk
  | .neu n, _, h, hOk => by
    cases h with | neu hn =>
    cases n with
    | baseOf _ =>
      simp only [Fun.Core.baseOfVal, Except.ok.injEq] at hOk; subst hOk
      exact .neu hn
    | var _ | defRef _ | app _ _ | primBin _ _ _ _ | unitRec _ _ _
    | boolRec _ _ _ _ | neverRec _ _ | trapAbort _ _ | tupleProj _ _ _
    | predOf _ _ | unrefine _ | proofOf _ | lower _ | falseElim _
    | divUnchecked _ _ _ _ _ _ =>
      simp only [Fun.Core.baseOfVal, Except.ok.injEq] at hOk; subst hOk
      exact .neu (.baseOf hn)
  | .space _, _, _, hOk | .cap, _, _, hOk | .unitLit, _, _, hOk
  | .boolLit _, _, _, hOk | .lam _, _, _, hOk | .intLit _, _, _, hOk
  | .tupleLit _, _, _, hOk | .refineMk _ _, _, _, hOk | .lift _, _, _, hOk
  | .prop, _, _, hOk | .propTrue, _, _, hOk | .propAnd _ _, _, _, hOk
  | .isTrue _, _, _, hOk | .trueIntro, _, _, hOk => by
    simp [Fun.Core.baseOfVal] at hOk

public theorem ValSpaceLe.tupleProjVal {k lvl : Nat} {ix arity : Nat} :
    ∀ {pv v : Val}, ValSpaceLe k lvl pv →
    tupleProjVal ix arity pv = .ok v → ValSpaceLe k lvl v
  | .refineMk p _, _, h, hProj => by
    cases h with | refineMk hp _ => exact hp.tupleProjVal hProj
  | .tupleLit es, _, h, hProj => by
    unfold Fun.Core.tupleProjVal at hProj
    split at hProj
    · cases hProj
    · cases hGet : es[ix]? with
      | none => rw [hGet] at hProj; cases hProj
      | some e =>
        rw [hGet] at hProj
        simp only [Except.ok.injEq] at hProj; subst hProj
        cases h with | tupleLit hes => exact (hes.getElem? hGet).unrefineVal
  | .neu n, _, h, hProj => by
    unfold Fun.Core.tupleProjVal at hProj
    split at hProj
    · simp only [Except.ok.injEq] at hProj; subst hProj
      cases h with | neu hn => exact .neu (.tupleProj hn)
    · cases hProj
  | .space _, _, _, hProj | .cap, _, _, hProj | .intTy _, _, _, hProj
  | .unitTy, _, _, hProj | .unitLit, _, _, hProj | .boolTy, _, _, hProj
  | .boolLit _, _, _, hProj | .neverTy, _, _, hProj | .capRef _, _, _, hProj
  | .pi _ _ _ _, _, _, hProj | .lam _, _, _, hProj | .intLit _, _, _, hProj
  | .tupleTy _ _ _, _, _, hProj | .refineTy _ _, _, _, hProj
  | .liftTy _ _, _, _, hProj | .lift _, _, _, hProj | .prop, _, _, hProj
  | .propTrue, _, _, hProj | .propAnd _ _, _, _, hProj
  | .isTrue _, _, _, hProj | .trueIntro, _, _, hProj => by
    simp [Fun.Core.tupleProjVal] at hProj

public theorem ValSpaceLe.proofOfVal {k lvl : Nat} :
    ∀ {v : Val}, ValSpaceLe k lvl v → ValSpaceLe k lvl (Fun.Core.proofOfVal v)
  | .neu _, h => by
    cases h with | neu hn => exact .neu (.proofOf hn)
  | .space _, _ | .cap, _ | .intTy _, _ | .unitTy, _ | .unitLit, _
  | .boolTy, _ | .boolLit _, _ | .neverTy, _ | .capRef _, _
  | .pi _ _ _ _, _ | .lam _, _ | .intLit _, _ | .tupleTy _ _ _, _
  | .tupleLit _, _ | .refineTy _ _, _ | .refineMk _ _, _ | .liftTy _ _, _
  | .lift _, _ | .prop, _ | .propTrue, _ | .propAnd _ _, _
  | .isTrue _, _ | .trueIntro, _ => .trueIntro

public theorem ValSpaceLe.mkPropAndVal {k lvl : Nat} {p q : Val}
    (hp : ValSpaceLe k lvl p) (hq : ValSpaceLe k lvl q) :
    ValSpaceLe k lvl (Fun.Core.mkPropAndVal p q) := by
  cases p <;> cases q <;> first
    | exact hp | exact hq | exact .propAnd hp (.cons hq .nil) trivial

public theorem ValSpaceLe.lowerVal {k lvl : Nat} {vv v : Val}
    (h : ValSpaceLe k lvl vv) (hLow : lowerVal vv = .ok v) :
    ValSpaceLe k lvl v := by
  have hU := h.unrefineForConv
  unfold Fun.Core.lowerVal at hLow
  cases hUeq : Fun.Core.unrefineForConv vv with
  | lift a =>
    rw [hUeq] at hU hLow
    simp only [Except.ok.injEq] at hLow; subst hLow
    cases hU with | lift ha => exact ha
  | neu n =>
    rw [hUeq] at hU hLow
    simp only [Except.ok.injEq] at hLow; subst hLow
    cases hU with | neu hn => exact .neu (.lower hn)
  | _ => rw [hUeq] at hLow; simp at hLow

public theorem ValSpaceLe.boolNotVal {k lvl : Nat} {v : Val}
    (h : ValSpaceLe k lvl v) :
    ValSpaceLe k lvl (boolNotVal v) := by
  have mkFallback : ∀ {n : Neutral}, NeuSpaceLe k lvl n →
      ValSpaceLe k lvl (.neu (.boolRec ⟨[], .boolTy⟩ n ⟨[], .boolLit false⟩
        ⟨[], .boolLit true⟩)) :=
    fun hn => .neu (.boolRec .nil trivial hn .nil trivial .nil trivial)
  have hU := h.unrefineForConv
  unfold Fun.Core.boolNotVal
  cases hUeq : Fun.Core.unrefineForConv v with
  | boolLit _ => exact .boolLit
  | neu n =>
    rw [hUeq] at hU
    cases hU with | neu hn =>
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
  | _ => rw [hUeq] at hU; exact hU

public theorem ValSpaceLe.boolPathPremise {k lvl : Nat} {prog : CProgram}
    {capMask : List Bool} {scrut : Term} {scrutVal : Val} {negate : Bool}
    (h : ValSpaceLe k lvl scrutVal) :
    ValSpaceLe k lvl (boolPathPremise prog capMask scrut scrutVal negate) := by
  unfold Fun.Core.boolPathPremise
  split
  · cases negate
    · exact .isTrue h.unrefineForConv
    · exact .isTrue h.boolNotVal
  · exact .isTrue .boolLit

public theorem ValSpaceLe.evalPrimBin {k lvl : Nat} {op : CoreBinOp}
    {ty : IntType} {lv rv : Val}
    (hl : ValSpaceLe k lvl lv) (hr : ValSpaceLe k lvl rv) :
    ValSpaceLe k lvl (Fun.Core.evalPrimBin op ty lv rv) := by
  have hLu := hl.unrefineForConv
  have hRu := hr.unrefineForConv
  unfold Fun.Core.evalPrimBin
  dsimp only
  cases hL : Fun.Core.unrefineForConv lv with
  | intLit a =>
    rw [hL] at hLu
    cases hR : Fun.Core.unrefineForConv rv with
    | intLit b =>
      rw [hR] at hRu
      dsimp only
      split
      · cases op <;> dsimp only <;> split <;>
          (first | exact .intLit | exact .boolLit |
            exact .neu (.primBin hLu hRu))
      · exact .neu (.primBin hLu hRu)
    | _ => rw [hR] at hRu; exact .neu (.primBin hLu hRu)
  | _ => rw [hL] at hLu; exact .neu (.primBin hLu hRu)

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
      | propTrue => simp only [Fun.Core.eval,
          Except.ok.injEq] at hEv; subst hEv; exact .propTrue
      | trueIntro => simp only [Fun.Core.eval,
          Except.ok.injEq] at hEv; subst hEv; exact .trueIntro
      | propAndIntro _ _ | propWeaken _ _ | liaProof _ _ _ _
      | intEqSubst _ _ _ _ _ _ =>
        simp only [Fun.Core.eval, Except.ok.injEq] at hEv; subst hEv
        exact .trueIntro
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
        have hL := (eval_valSpaceLe hProg hEnv hT.1 hLv).unrefineForConv
        have hR := (eval_valSpaceLe hProg hEnv hT.2.1 hRv).unrefineForConv
        have hNz := eval_valSpaceLe hProg hEnv hT.2.2.1 hNzv
        have hNov := eval_valSpaceLe hProg hEnv hT.2.2.2 hNovv
        split at h4
        · split at h4
          · split at h4 <;> (cases h4; first | exact .intLit |
              exact .neu (.divUnchecked hL hR hNz hNov))
          · cases h4; exact .neu (.divUnchecked hL hR hNz hNov)
        · cases h4; exact .neu (.divUnchecked hL hR hNz hNov)
      | tupleTy fs =>
        simp only [Fun.Core.eval, Except.ok.injEq] at hEv; subst hEv
        exact .tupleTy hEnv hT
      | tupleLit es =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨vs, hVs, hOk⟩ := except_bind_ok hEv; cases hOk
        exact .tupleLit (evalList_valSpaceLe hProg hEnv hT hVs)
      | tupleProj ix arity tuple =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨tv, hTv, hProj⟩ := except_bind_ok hEv
        dsimp only [termSpaceLe] at hT
        exact (eval_valSpaceLe hProg hEnv (t := tuple) hT hTv).tupleProjVal
          hProj
      | refineTy ty pred =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨tv, hTv, hOk⟩ := except_bind_ok hEv; cases hOk
        exact .refineTy (eval_valSpaceLe hProg hEnv hT.1 hTv) hEnv hT.2
      | baseOf ty =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨tv, hTv, hBase⟩ := except_bind_ok hEv
        dsimp only [termSpaceLe] at hT
        exact (eval_valSpaceLe hProg hEnv (t := ty) hT hTv).baseOfVal hBase
      | refineMk val pf =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨vv, hVv, h1⟩ := except_bind_ok hEv
        obtain ⟨pv, hPv, hOk⟩ := except_bind_ok h1; cases hOk
        exact .refineMk (eval_valSpaceLe hProg hEnv hT.1 hVv)
          (eval_valSpaceLe hProg hEnv hT.2 hPv)
      | unrefine term =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨tv, hTv, hOk⟩ := except_bind_ok hEv; cases hOk
        dsimp only [termSpaceLe] at hT
        exact (eval_valSpaceLe hProg hEnv (t := term) hT hTv).unrefineVal
      | proofOf term =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨tv, hTv, hOk⟩ := except_bind_ok hEv; cases hOk
        dsimp only [termSpaceLe] at hT
        exact (eval_valSpaceLe hProg hEnv (t := term) hT hTv).proofOfVal
      | propAnd l r =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨lv, hLv, hOk⟩ := except_bind_ok hEv; cases hOk
        exact .propAnd (eval_valSpaceLe hProg hEnv hT.1 hLv) hEnv hT.2
      | predOf ty val =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨tv, hTv, h1⟩ := except_bind_ok hEv
        obtain ⟨vv, hVv, hPred⟩ := except_bind_ok h1
        exact predOfVal_valSpaceLe hProg
          (eval_valSpaceLe hProg hEnv hT.1 hTv)
          (eval_valSpaceLe hProg hEnv hT.2 hVv) hPred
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
        have hS := (eval_valSpaceLe hProg hEnv hT.2.1 hSv).unrefineForConv
        have hB := eval_valSpaceLe hProg hEnv hT.2.2 hBv
        cases hSu : Fun.Core.unrefineForConv sv with
        | unitLit => rw [hSu] at h2; cases h2; exact hB
        | neu n =>
          rw [hSu] at h2 hS; cases h2; cases hS with | neu hn =>
            exact .neu (.unitRec hEnv hT.1 hn hB)
        | _ => rw [hSu] at h2; cases h2
      | boolRec m s tBr eBr =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨sv, hSv, h1⟩ := except_bind_ok hEv
        have hS := (eval_valSpaceLe hProg hEnv hT.2.1 hSv).unrefineForConv
        cases hSu : Fun.Core.unrefineForConv sv with
        | boolLit b =>
          rw [hSu] at h1
          cases b
          · exact eval_valSpaceLe hProg (.cons .trueIntro hEnv) hT.2.2.2 h1
          · exact eval_valSpaceLe hProg (.cons .trueIntro hEnv) hT.2.2.1 h1
        | neu n =>
          rw [hSu] at h1 hS
          cases hS with | neu hn =>
          dsimp only at h1
          split at h1
          · cases h1; exact (ValSpaceLe.neu hn).boolNotVal
          · cases h1; exact .neu (.boolRec hEnv hT.1 hn hEnv hT.2.2.1 hEnv
              hT.2.2.2)
        | _ => rw [hSu] at h1; cases h1
      | neverRec m s =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨sv, hSv, h1⟩ := except_bind_ok hEv
        have hS := (eval_valSpaceLe hProg hEnv hT.2 hSv).unrefineForConv
        cases hSu : Fun.Core.unrefineForConv sv with
        | neu n =>
          rw [hSu] at h1 hS; cases h1; cases hS with | neu hn =>
            exact .neu (.neverRec hEnv hT.1 hn)
        | _ => rw [hSu] at h1; cases h1
      | trapAbort r c =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨cv, hCv, hOk⟩ := except_bind_ok hEv; cases hOk
        change termSpaceLe 1 c at hT
        exact .neu (.trapAbort (eval_valSpaceLe hProg hEnv hT hCv))
      | ann inner _ =>
        unfold Fun.Core.eval at hEv
        exact eval_valSpaceLe hProg hEnv hT.1 hEv
      | recCall defId args _ =>
        unfold Fun.Core.eval at hEv; dsimp only at hEv
        obtain ⟨argVals, hArgsEv, hApp⟩ := except_bind_ok hEv
        have hArgVs := evalList_valSpaceLe hProg hEnv hT.1 hArgsEv
        exact applyArgVals_valSpaceLe hProg (.neu .defRef) hArgVs hApp
  termination_by (fuel, (0 : Nat))

  public theorem evalList_valSpaceLe {fuel : Nat} {prog : CProgram} {lvl : Nat}
      (hProg : progSpaceBounded 2 prog = true)
      {env : List Val} {es : List Term} {vs : List Val}
      (hEnv : ValListSpaceLe 1 lvl env) (hEs : termListSpaceLe 1 es)
      (hEv : evalList fuel prog env es = .ok vs) :
      ValListSpaceLe 1 lvl vs := by
    cases es with
    | nil =>
      simp only [evalList, Except.ok.injEq] at hEv; subst hEv; exact .nil
    | cons e rest =>
      unfold evalList at hEv
      obtain ⟨v, hV, h1⟩ := except_bind_ok hEv
      obtain ⟨vs', hVs', hOk⟩ := except_bind_ok h1; cases hOk
      exact .cons (eval_valSpaceLe hProg hEnv hEs.1 hV)
        (evalList_valSpaceLe hProg hEnv hEs.2 hVs')
  termination_by (fuel, es.length + 1)

  public theorem predOfTupleFields_valSpaceLe {fuel : Nat} {prog : CProgram}
      {lvl : Nat} (hProg : progSpaceBounded 2 prog = true)
      {env : List Val} {fs : List Term} {ix arity : Nat} {v res : Val}
      (hEnv : ValListSpaceLe 1 lvl env) (hFs : termListSpaceLe 1 fs)
      (hV : ValSpaceLe 1 lvl v)
      (hPred : predOfTupleFields fuel prog env fs ix arity v = .ok res) :
      ValSpaceLe 1 lvl res := by
    cases fs with
    | nil =>
      simp only [predOfTupleFields, Except.ok.injEq] at hPred; subst hPred
      exact .propTrue
    | cons f rest =>
      unfold predOfTupleFields at hPred; dsimp only at hPred
      obtain ⟨fTy, hFEv, h1⟩ := except_bind_ok hPred
      obtain ⟨proj, hProj, h2⟩ := except_bind_ok h1
      obtain ⟨pHead, hHead, h3⟩ := except_bind_ok h2
      obtain ⟨pTail, hTail, hOk⟩ := except_bind_ok h3; cases hOk
      have hFTy := eval_valSpaceLe hProg hEnv hFs.1 hFEv
      have hProjLe := hV.tupleProjVal hProj
      have hHeadLe := predOfVal_valSpaceLe hProg hFTy hProjLe hHead
      have hTailLe := predOfTupleFields_valSpaceLe hProg
        (.cons hProjLe hEnv) hFs.2 hV hTail
      exact hHeadLe.mkPropAndVal hTailLe
  termination_by (fuel, fs.length + 2)

  public theorem predOfVal_valSpaceLe {fuel : Nat} {prog : CProgram} {lvl : Nat}
      (hProg : progSpaceBounded 2 prog = true)
      {ty v res : Val} (hTy : ValSpaceLe 1 lvl ty) (hV : ValSpaceLe 1 lvl v)
      (hPred : predOfVal fuel prog ty v = .ok res) :
      ValSpaceLe 1 lvl res := by
    cases fuel with
    | zero => simp [predOfVal] at hPred
    | succ fuel' =>
      have hU := hV.unrefineForConv
      unfold predOfVal at hPred; dsimp only at hPred
      cases ty with
      | intTy _ | boolTy | unitTy | neverTy | pi _ _ _ _ | liftTy _ _ =>
        simp only [Except.ok.injEq] at hPred; subst hPred; exact .propTrue
      | tupleTy bo env fs =>
        cases bo with
        | true =>
          simp only [Except.ok.injEq] at hPred; subst hPred; exact .propTrue
        | false =>
          cases hTy with | tupleTy hEnv hFs =>
          exact predOfTupleFields_valSpaceLe hProg hEnv hFs hU hPred
      | refineTy t pCl =>
        rcases pCl with ⟨pEnv, pBody⟩
        cases hTy with | refineTy hT hPEnv hPBody =>
        obtain ⟨pLeft, hLeft, hMatch⟩ := except_bind_ok hPred
        have hLeftLe := predOfVal_valSpaceLe hProg hT hU hLeft
        have hRBody : termSpaceLe 1 (.letIn .zero .propTrue
            (.refineMk (.var 1) (.var 0)) (shiftTerm 2 1 pBody)) :=
          ⟨trivial, ⟨trivial, trivial⟩, termSpaceLe_shiftTerm hPBody⟩
        have hREnv : ValListSpaceLe 1 lvl (unrefineForConv v :: pEnv) :=
          .cons hU hPEnv
        split at hMatch
        · simp only [Closure.env_mk, Closure.body_mk] at hMatch
          exact applyClosure_valSpaceLe hProg hREnv hRBody .trueIntro hMatch
        · cases hMatch
          simp only [Closure.env_mk, Closure.body_mk]
          exact .propAnd hLeftLe hREnv hRBody
      | neu n =>
        cases hTy with | neu hn =>
        cases n with
        | baseOf _ =>
          simp only [Except.ok.injEq] at hPred; subst hPred; exact .propTrue
        | var _ | defRef _ | app _ _ | primBin _ _ _ _ | unitRec _ _ _
        | boolRec _ _ _ _ | neverRec _ _ | trapAbort _ _ | tupleProj _ _ _
        | predOf _ _ | unrefine _ | proofOf _ | lower _ | falseElim _
        | divUnchecked _ _ _ _ _ _ =>
          simp only [Except.ok.injEq] at hPred; subst hPred
          exact .neu (.predOf hn hU)
      | space _ | cap | unitLit | boolLit _ | capRef _ | lam _ | intLit _
      | tupleLit _ | refineMk _ _ | lift _ | prop | propTrue | propAnd _ _
      | isTrue _ | trueIntro =>
        simp at hPred
  termination_by (fuel, (1 : Nat))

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
    have hU := hFn.unrefineForConv
    unfold applyVal at hApp
    cases hUeq : unrefineForConv fn with
    | lam cl =>
      rcases cl with ⟨clEnv, clBody⟩
      rw [hUeq] at hU hApp
      cases hU with | lam hEnv hBody =>
      exact applyClosure_valSpaceLe hProg hEnv hBody hArg hApp
    | neu n =>
      rw [hUeq] at hU hApp
      cases hU with | neu hn =>
      simp only [Except.ok.injEq] at hApp; subst hApp
      exact .neu (.app hn hArg)
    | _ => rw [hUeq] at hApp; simp at hApp
  termination_by (fuel, (1 : Nat))

  public theorem applyArgVals_valSpaceLe {fuel : Nat} {prog : CProgram}
      {lvl : Nat} (hProg : progSpaceBounded 2 prog = true)
      {fn : Val} {args : List Val} {v : Val}
      (hFn : ValSpaceLe 1 lvl fn) (hArgs : ValListSpaceLe 1 lvl args)
      (hApp : applyArgVals fuel prog fn args = .ok v) :
      ValSpaceLe 1 lvl v := by
    cases args with
    | nil =>
      simp only [applyArgVals, Except.ok.injEq] at hApp; subst hApp; exact hFn
    | cons a rest =>
      cases hArgs with | cons hA hRest =>
      unfold applyArgVals at hApp
      obtain ⟨fn', hStep, hNext⟩ := except_bind_ok hApp
      exact applyArgVals_valSpaceLe hProg
        (applyVal_valSpaceLe hProg hFn hA hStep) hRest hNext
  termination_by (fuel, args.length + 2)
end

public theorem evalTupleFieldType_valSpaceLe {fuel : Nat} {prog : CProgram}
    {lvl : Nat} (hProg : progSpaceBounded 2 prog = true)
    {env : List Val} {fields : List Term} {ix targetIx arity : Nat}
    {tVal res : Val}
    (hEnv : ValListSpaceLe 1 lvl env) (hFields : termListSpaceLe 1 fields)
    (hTVal : ValSpaceLe 1 lvl tVal)
    (hEval : evalTupleFieldType fuel prog env fields ix targetIx arity
      tVal = .ok res) :
    ValSpaceLe 1 lvl res := by
  induction fields generalizing env ix with
  | nil => simp [Fun.Core.evalTupleFieldType] at hEval
  | cons f rest ih =>
    unfold Fun.Core.evalTupleFieldType at hEval
    obtain ⟨fTy, hFEv, h1⟩ := except_bind_ok hEval
    have hFTy := eval_valSpaceLe hProg hEnv hFields.1 hFEv
    dsimp only at h1
    split at h1
    · simp only [Except.ok.injEq] at h1; subst h1; exact hFTy
    · obtain ⟨proj, hProj, hNext⟩ := except_bind_ok h1
      exact ih (.cons (hTVal.tupleProjVal hProj) hEnv) hFields.2 hNext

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

@[expose] public def SelfRecSpaceLe : Option SelfRecInfo → Prop
  | none => True
  | some info => termSpaceLe 1 info.retTy

public theorem checkRecArgs_argEnv_space_bound {fuel : Nat} {prog : CProgram}
    {bound lvl : Nat} (hProg : progSpaceBounded 2 prog = true)
    {selfRec : Option SelfRecInfo} {stage : CheckStage} {ctx : CheckCtx} :
    ∀ {params : List CParam} {args : List Term} {argEnv res : List Val},
      ValListSpaceLe 1 lvl ctx.env →
      ValListSpaceLe 1 lvl argEnv →
      termListSpaceLe 1 args →
      checkRecArgs fuel prog bound selfRec stage ctx argEnv params args =
        .ok res →
      ValListSpaceLe 1 lvl res
  | [], [], _, _, _, hArgEnv, _, hOk => by
    simp only [checkRecArgs, Except.ok.injEq] at hOk; subst hOk; exact hArgEnv
  | [], _ :: _, _, _, _, _, _, hOk => by simp [checkRecArgs] at hOk
  | _ :: _, [], _, _, _, _, _, hOk => by simp [checkRecArgs] at hOk
  | p :: ps, a :: as, argEnv, res, hCtxEnv, hArgEnv, hArgs, hOk => by
    unfold checkRecArgs at hOk
    obtain ⟨_, _, h1⟩ := except_bind_ok hOk
    obtain ⟨_, _, h2⟩ := except_bind_ok h1
    obtain ⟨argVal, hEv, hRest⟩ := except_bind_ok h2
    exact checkRecArgs_argEnv_space_bound hProg hCtxEnv
      (.cons (eval_valSpaceLe hProg hCtxEnv hArgs.1 hEv) hArgEnv) hArgs.2 hRest

mutual
  public theorem inferTerm_space_bound {fuel : Nat} {prog : CProgram} {bound
      lvl : Nat}
      (hProg : progSpaceBounded 2 prog = true)
      {selfRec : Option SelfRecInfo} (hRec : SelfRecSpaceLe selfRec)
      {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
      (hCtx : CtxSpaceLe lvl ctx) {t : Term} {tyVal : Val}
      (hMax : termMaxSort t ≤ 2)
      (hInf : inferTerm fuel prog bound selfRec stage allowCap ctx t =
        .ok tyVal) :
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
    | .propTrue =>
      subst hTerm; unfold inferTerm at hInf
      split at hInf
      · cases hInf
      · simp only [Except.ok.injEq] at hInf; subst hInf
        exact ⟨fun _ hn => (by cases hn), Or.inl .prop⟩
    | .propAnd _ _ =>
      subst hTerm; unfold inferTerm at hInf
      split at hInf
      · cases hInf
      · obtain ⟨lSort, _, h1⟩ := except_bind_ok hInf
        cases lSort with
        | prop =>
          obtain ⟨_, _, h2⟩ := except_bind_ok h1
          obtain ⟨rSort, _, h3⟩ := except_bind_ok h2
          cases rSort with
          | prop =>
            simp only [Except.ok.injEq] at h3; subst h3
            exact ⟨fun _ hn => (by cases hn), Or.inl .prop⟩
          | _ => cases h3
        | _ => cases h1
    | .predOf _ _ =>
      subst hTerm; unfold inferTerm at hInf
      split at hInf
      · cases hInf
      · obtain ⟨tySort, _, h1⟩ := except_bind_ok hInf
        cases tySort with
        | space n =>
          cases n with
          | zero =>
            obtain ⟨_, _, h2⟩ := except_bind_ok h1
            obtain ⟨_, _, h3⟩ := except_bind_ok h2
            obtain ⟨_, _, hOk⟩ := except_bind_ok h3; cases hOk
            exact ⟨fun _ hn => (by cases hn), Or.inl .prop⟩
          | succ _ => cases h1
        | _ => cases h1
    | .propAndIntro _ _ => subst hTerm; simp [inferTerm] at hInf
    | .propWeaken proof target | .liaProof _ proof target _ =>
      subst hTerm; unfold inferTerm at hInf
      split at hInf
      · cases hInf
      · obtain ⟨_, _, h1⟩ := except_bind_ok hInf
        obtain ⟨_, _, h2⟩ := except_bind_ok h1
        split at h2
        · cases h2
        · obtain ⟨tSort, _, h3⟩ := except_bind_ok h2
          cases tSort with
          | prop =>
            obtain ⟨tVal, hTEv, h4⟩ := except_bind_ok h3
            obtain ⟨ok, _, h5⟩ := except_bind_ok h4
            split at h5
            · simp only [Except.ok.injEq] at h5; subst h5
              have hMaxTgt : termMaxSort target ≤ 2 := by
                simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2
              exact ofVal1 (eval_valSpaceLe hProg hCtx.1
                (termSpaceLe_of_maxSort hMaxTgt) hTEv)
                (by simp only [termMaxSort]; exact Nat.le_max_left _ _)
            · cases h5
          | _ => cases h3
    | .intEqSubst ty motive lhs rhs eqProof body =>
      subst hTerm; unfold inferTerm at hInf
      split at hInf
      · cases hInf
      · obtain ⟨mSort, _, h1⟩ := except_bind_ok hInf
        cases mSort with
        | prop =>
          obtain ⟨_, _, h2⟩ := except_bind_ok h1
          obtain ⟨_, _, h3⟩ := except_bind_ok h2
          obtain ⟨_, _, h4⟩ := except_bind_ok h3
          obtain ⟨rhsVal, hREv, h5⟩ := except_bind_ok h4
          obtain ⟨_, _, h6⟩ := except_bind_ok h5
          obtain ⟨_, _, h7⟩ := except_bind_ok h6
          obtain ⟨_, _, hResEv⟩ := except_bind_ok h7
          have hMaxM : termMaxSort motive ≤ 2 := by
            simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
          have hMaxR : termMaxSort rhs ≤ 2 := by
            simp [termMaxSort, Nat.max_le] at hMax; exact hMax.2.2.1
          have hRV :=
            eval_valSpaceLe hProg hCtx.1 (termSpaceLe_of_maxSort hMaxR) hREv
          exact ofVal1 (eval_valSpaceLe hProg (.cons hRV hCtx.1)
            (termSpaceLe_of_maxSort hMaxM) hResEv)
            (by simp only [termMaxSort]; exact Nat.le_max_left _ _)
        | _ => cases h1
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
    | .lam _ | .tupleLit _ | .refineMk _ _ | .lift _ =>
      subst hTerm; simp [inferTerm] at hInf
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
          · split at hInf
            · cases hInf
            · obtain ⟨hPs, hRet, _⟩ :=
                defMaxSort_parts (progSpaceBounded_def hProg hDef)
              have hDefPi := termSpaceLe_buildDefPi (kind := d.piKind)
                (fun p hp => termSpaceLe_of_maxSort (hPs p hp))
                (termSpaceLe_of_maxSort hRet)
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
    | .neverRec m s =>
      subst hTerm; unfold inferTerm at hInf
      obtain ⟨mSort, _, h1⟩ := except_bind_ok hInf
      split at h1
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
        have hDomB := (inferTerm_space_bound hProg hRec hCtx hMaxDom hDomInf).1
        cases domSort with
        | space n =>
          obtain ⟨domV, hDomEv, h2⟩ := except_bind_ok h1
          obtain ⟨codSort, hCodInf, h3⟩ := except_bind_ok h2
          have hDomV :=
            eval_valSpaceLe hProg hCtx.1 (termSpaceLe_of_maxSort hMaxDom) hDomEv
          have hCodB :=
            (inferTerm_space_bound hProg hRec (hCtx.pushFresh_max hDomV) hMaxCod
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
              (inferTerm_space_bound hProg hRec (hCtx.pushFresh_max hDomV)
              hMaxCod hCodInf).1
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
    | .tupleTy fs =>
      subst hTerm; unfold inferTerm at hInf
      split at hInf
      · cases hInf
      · split at hInf
        · cases hInf
        · obtain ⟨_, _, hOk⟩ := except_bind_ok hInf; cases hOk
          exact ⟨fun n hn => by cases hn; exact Nat.zero_le _,
            Or.inl (.space (by omega))⟩
    | .tupleProj ix arity tuple =>
      subst hTerm; unfold inferTerm at hInf
      obtain ⟨tTy, hTInf, h1⟩ := except_bind_ok hInf
      obtain ⟨bTy, hBase, h2⟩ := except_bind_ok h1
      have hMaxT : termMaxSort tuple ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax
      have hTV := (inferTerm_space_bound hProg hRec hCtx hMaxT hTInf).2
      cases bTy with
      | tupleTy bo env fields =>
        dsimp only at h2
        split at h2
        · cases h2
        · obtain ⟨tVal, hTEv, h3⟩ := except_bind_ok h2
          obtain ⟨fieldTy, hField, hBaseF⟩ := except_bind_ok h3
          rcases hTV with hTLe | ⟨_, hSpace, _⟩
          · have hBLe := hTLe.baseOfVal hBase
            cases hBLe with | tupleTy hEnv hFs =>
            have hTValLe := (eval_valSpaceLe hProg hCtx.1
              (termSpaceLe_of_maxSort hMaxT) hTEv).unrefineVal
            have hFTyLe := evalTupleFieldType_valSpaceLe hProg hEnv hFs
              hTValLe hField
            exact ofVal1 (hFTyLe.baseOfVal hBaseF)
              (by simp only [termMaxSort]; exact Nat.le_max_left _ _)
          · subst hSpace; simp [Fun.Core.baseOfVal] at hBase
      | _ => cases h2
    | .refineTy _ _ =>
      subst hTerm; unfold inferTerm at hInf
      split at hInf
      · cases hInf
      · obtain ⟨tySort, _, h1⟩ := except_bind_ok hInf
        cases tySort with
        | space n =>
          cases n with
          | zero =>
            obtain ⟨_, _, h2⟩ := except_bind_ok h1
            obtain ⟨pSort, _, h3⟩ := except_bind_ok h2
            cases pSort with
            | prop =>
              simp only [Except.ok.injEq] at h3; subst h3
              exact ⟨fun n hn => by cases hn; exact Nat.zero_le _,
                Or.inl (.space (by omega))⟩
            | _ => cases h3
          | succ _ => cases h1
        | _ => cases h1
    | .baseOf _ =>
      subst hTerm; unfold inferTerm at hInf
      split at hInf
      · cases hInf
      · obtain ⟨tySort, _, h1⟩ := except_bind_ok hInf
        cases tySort with
        | space n =>
          cases n with
          | zero =>
            simp only [Except.ok.injEq] at h1; subst h1
            exact ⟨fun n hn => by cases hn; exact Nat.zero_le _,
              Or.inl (.space (by omega))⟩
          | succ _ => cases h1
        | _ => cases h1
    | .unrefine term =>
      subst hTerm; unfold inferTerm at hInf
      obtain ⟨tTy, hTInf, h1⟩ := except_bind_ok hInf
      obtain ⟨isS0, _, h2⟩ := except_bind_ok h1
      have hMaxT : termMaxSort term ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax
      have hTV := (inferTerm_space_bound hProg hRec hCtx hMaxT hTInf).2
      split at h2
      · cases h2
      · rcases hTV with hTLe | ⟨_, hSpace, _⟩
        · exact ofVal1 (hTLe.baseOfVal h2)
            (by simp only [termMaxSort]; exact Nat.le_max_left _ _)
        · subst hSpace; simp [Fun.Core.baseOfVal] at h2
    | .proofOf term =>
      subst hTerm; unfold inferTerm at hInf
      split at hInf
      · cases hInf
      · obtain ⟨tTy, hTInf, h1⟩ := except_bind_ok hInf
        obtain ⟨isS0, _, h2⟩ := except_bind_ok h1
        have hMaxT : termMaxSort term ≤ 2 := by
          simp [termMaxSort, Nat.max_le] at hMax; exact hMax
        have hTV := (inferTerm_space_bound hProg hRec hCtx hMaxT hTInf).2
        split at h2
        · cases h2
        · obtain ⟨tVal, hTEv, hPred⟩ := except_bind_ok h2
          rcases hTV with hTLe | ⟨_, hSpace, _⟩
          · have hU := (eval_valSpaceLe hProg hCtx.1
              (termSpaceLe_of_maxSort hMaxT) hTEv).unrefineVal
            exact ofVal1 (predOfVal_valSpaceLe hProg hTLe hU hPred)
              (by simp only [termMaxSort]; exact Nat.le_max_left _ _)
          · subst hSpace; cases fuel <;> simp [predOfVal] at hPred
    | .liftTy delta ty =>
      subst hTerm; unfold inferTerm at hInf
      split at hInf
      · cases hInf
      · obtain ⟨tySort, hTyInf, h1⟩ := except_bind_ok hInf
        have hMaxTy : termMaxSort ty ≤ 2 := by simp [termMaxSort] at hMax; omega
        have hTyB := (inferTerm_space_bound hProg hRec hCtx hMaxTy hTyInf).1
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
      have hFnV := (inferTerm_space_bound hProg hRec hCtx hMaxFn hFnInf).2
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
    | .lower v =>
      subst hTerm; unfold inferTerm at hInf
      obtain ⟨vTy, hVInf, h1⟩ := except_bind_ok hInf
      have hMaxV : termMaxSort v ≤ 2 := by
        simp [termMaxSort, Nat.max_le] at hMax; exact hMax
      have hVV := (inferTerm_space_bound hProg hRec hCtx hMaxV hVInf).2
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
      obtain ⟨hB1, hB2⟩ := inferTerm_space_bound hProg hRec hCtx' hMaxBody
        hBodyInf
      have hBodyLe : termMaxSort body ≤ termMaxSort (.letIn mult ty val body) :=
        by
        simp only [termMaxSort]
        exact Nat.le_trans (Nat.le_max_right _ _)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      refine ⟨fun n hn => Nat.le_trans (hB1 n hn) hBodyLe, ?_⟩
      rcases hB2 with hV | ⟨n, rfl, hN⟩
      · exact Or.inl hV
      · exact Or.inr ⟨n, rfl, Nat.le_trans hN hBodyLe⟩
    | .recCall defId args decProof =>
      subst hTerm; unfold inferTerm at hInf
      cases selfRec with
      | none => simp at hInf
      | some info =>
        dsimp only at hInf
        split at hInf
        · cases hInf
        · obtain ⟨argEnv, hArgs, h1⟩ := except_bind_ok hInf
          obtain ⟨_, _, h2⟩ := except_bind_ok h1
          obtain ⟨_, _, hRetEv⟩ := except_bind_ok h2
          have hMaxArgs : termMaxSortList args ≤ 2 := by
            simp [termMaxSort, Nat.max_le] at hMax; exact hMax.1
          have hArgEnv := checkRecArgs_argEnv_space_bound hProg hCtx.1
            .nil (termListSpaceLe_of_maxSort hMaxArgs) hArgs
          exact ofVal1 (eval_valSpaceLe hProg hArgEnv hRec hRetEv)
            (by simp only [termMaxSort]; exact Nat.le_max_left _ _)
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
      {selfRec : Option SelfRecInfo}
      {stage : CheckStage} {allowCap : Bool} {ctx ctx' : CheckCtx}
      (hCtx : CtxSpaceLe lvl ctx) {mult : Mult} {ty val : Term}
      (hMaxTy : termMaxSort ty ≤ 2) (hMaxVal : termMaxSort val ≤ 2)
      (hHdr : checkLetHeader fuel prog bound selfRec stage allowCap ctx mult
        ty val = .ok ctx') :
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
