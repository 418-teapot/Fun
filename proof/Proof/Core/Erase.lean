module

public import Fun.Core.Erase
public import Proof.Runtime.Eval

namespace Proof.Core

open Fun.Core
open Fun.Runtime
open Proof.Runtime

/-- Pure Core term: every primitive binary operation is `.wrappingAdd`
    with `capArg = none`. -/
public inductive CorePureTerm : Term → Prop where
  | space (lvl : Nat) : CorePureTerm (.space lvl)
  | cap : CorePureTerm .cap
  | u64Ty : CorePureTerm .u64Ty
  | capRef (capId : Nat) : CorePureTerm (.capRef capId)
  | pi {k : PiKind} {m : Mult} {dom cod : Term} :
    CorePureTerm dom → CorePureTerm cod →
    CorePureTerm (.pi k m dom cod)
  | lam {body : Term} :
    CorePureTerm body → CorePureTerm (.lam body)
  | app {fn arg : Term} :
    CorePureTerm fn → CorePureTerm arg → CorePureTerm (.app fn arg)
  | var (ix : Nat) : CorePureTerm (.var ix)
  | defRef (targetId : Nat) : CorePureTerm (.defRef targetId)
  | letIn {m : Mult} {ty val body : Term} :
    CorePureTerm ty → CorePureTerm val → CorePureTerm body →
    CorePureTerm (.letIn m ty val body)
  | u64Lit (v : BitVec 64) : CorePureTerm (.u64Lit v)
  | primBinNone {l r : Term} :
    CorePureTerm l → CorePureTerm r →
    CorePureTerm (.primBin .wrappingAdd l r none)

/-- Pure Core program: every definition body uses only `.wrappingAdd`. -/
public structure CorePure (prog : CProgram) : Prop where
  defs_pure : ∀ (fid : Nat) (h : fid < prog.defs.size),
    CorePureTerm (prog.defs[fid]).body

/-- Runtime expression containing only `.wrappingAdd` binary ops. -/
public inductive RuntimeTrapFree : RExpr → Prop where
  | num (v : BitVec 64) : RuntimeTrapFree (.num v)
  | bool (b : Bool) : RuntimeTrapFree (.bool b)
  | var (idx : Nat) : RuntimeTrapFree (.var idx)
  | letIn {val body : RExpr} :
    RuntimeTrapFree val → RuntimeTrapFree body →
    RuntimeTrapFree (.letIn val body)
  | bin {l r : RExpr} :
    RuntimeTrapFree l → RuntimeTrapFree r →
    RuntimeTrapFree (.bin .wrappingAdd l r)
  | call {targetId : Nat} {args : List RExpr} :
    (∀ a ∈ args, RuntimeTrapFree a) →
    RuntimeTrapFree (.call targetId args)

/-- Runtime program whose functions all satisfy `RuntimeTrapFree`. -/
public structure RProgramTrapFree (rProg : RProgram) : Prop where
  funcs_trapFree : ∀ (fid : Nat) (h : fid < rProg.funcs.size),
    RuntimeTrapFree (rProg.funcs[fid]).body

private def keptMask (prog : CProgram) (d : CDef) : List Bool :=
  (d.params.map (fun p => !isErased prog.caps p.mult p.ty)).reverse

private def keptParamsCount (prog : CProgram) : List CParam → Nat
  | [] => 0
  | p :: ps =>
    if isErased prog.caps p.mult p.ty then
      keptParamsCount prog ps
    else
      keptParamsCount prog ps + 1

private theorem keptMask_filter_length (prog : CProgram) (d : CDef) :
    ((keptMask prog d).filter _root_.id).length =
      keptParamsCount prog d.params := by
  have hAux : ∀ (ps : List CParam),
      (((ps.map (fun p => !isErased prog.caps p.mult p.ty)).reverse).filter
        _root_.id).length = keptParamsCount prog ps := by
    intro ps
    rw [List.filter_reverse, List.length_reverse]
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, keptParamsCount]
      cases hEr : isErased prog.caps p.mult p.ty with
      | true => simp [ih]
      | false => simp [ih]
  exact hAux d.params

private theorem keptParamsCount_all_erased {prog : CProgram}
    {ps : List CParam}
    (hAll :
      (ps.map (fun p => !isErased prog.caps p.mult p.ty)).reverse.any
        _root_.id = false) :
    keptParamsCount prog ps = 0 := by
  rw [List.any_reverse] at hAll
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.any_cons, Bool.or_eq_false_iff,
      id_eq] at hAll
    have hEr : isErased prog.caps p.mult p.ty = true := by
      cases h : isErased prog.caps p.mult p.ty with
      | true => rfl
      | false =>
        have h1 := hAll.1
        simp [h] at h1
    simp only [keptParamsCount, hEr, ↓reduceIte]
    exact ih hAll.2

private def buildSigs (prog : CProgram) : Array FuncSig :=
  prog.defs.map (fun d =>
    { params := List.replicate ((keptMask prog d).filter _root_.id).length .u64
      ret := .u64 })

private theorem buildSigs_size (prog : CProgram) :
    (buildSigs prog).size = prog.defs.size := by
  simp [buildSigs]

private theorem buildSigs_get {prog : CProgram} {fid : Nat}
    (h : fid < prog.defs.size) :
    (buildSigs prog)[fid]'(by simpa [buildSigs_size] using h) =
      { params :=
          List.replicate
            ((keptMask prog prog.defs[fid]).filter _root_.id).length .u64
        ret := .u64 } := by
  simp [buildSigs]

private theorem checkErased_ok {caps : Array CCapDecl} {mult : Mult}
    {ty : Term} {b : Bool}
    (h : checkErased caps mult ty = .ok b) :
    b = isErased caps mult ty := by
  cases ty with
  | capRef id =>
    simp only [checkErased] at h
    cases hCap : caps[id]? with
    | none => simp [hCap] at h
    | some _ =>
      simp only [hCap, Except.ok.injEq] at h
      exact h.symm
  | space _ | cap | u64Ty | pi _ _ _ _ | lam _ | app _ _
  | var _ | defRef _ | letIn _ _ _ _ | u64Lit _ | primBin _ _ _ _ =>
    simp only [checkErased, Except.ok.injEq] at h
    exact h.symm

private theorem buildParamMaskAux_ok {caps : Array CCapDecl}
    {params : List CParam} {acc mask : List Bool}
    (h : buildParamMaskAux caps params acc = .ok mask) :
    mask =
      (params.map (fun p => !isErased caps p.mult p.ty)).reverse ++ acc := by
  induction params generalizing acc with
  | nil =>
    simp only [buildParamMaskAux, Except.ok.injEq] at h
    subst h
    rfl
  | cons p ps ih =>
    simp only [buildParamMaskAux, Bind.bind, Except.bind] at h
    cases hP : checkErased caps p.mult p.ty with
    | error e => simp [hP] at h
    | ok er =>
      simp only [hP] at h
      have hEr := checkErased_ok hP
      rw [ih h, hEr]
      simp

private theorem buildParamMask_ok {caps : Array CCapDecl}
    {params : List CParam} {mask : List Bool}
    (h : buildParamMask caps params = .ok mask) :
    mask = (params.map (fun p => !isErased caps p.mult p.ty)).reverse := by
  simpa using buildParamMaskAux_ok h

private theorem eraseDefsAux_ok (prog : CProgram) :
    ∀ (n idx : Nat) (acc funcs : Array RFunc),
      prog.defs.size - idx = n →
      acc.size = idx →
      idx ≤ prog.defs.size →
      eraseDefsAux prog idx acc = .ok funcs →
      funcs.size = prog.defs.size ∧
        (∀ (i : Nat) (_ : i < idx), funcs[i]? = acc[i]?) ∧
        (∀ (i : Nat) (_ : idx ≤ i) (hi2 : i < prog.defs.size),
          ∃ rf,
            eraseDef prog i prog.defs[i] = .ok rf ∧
              funcs[i]? = some rf) := by
  intro n
  induction n with
  | zero =>
    intro idx acc funcs hN hAcc hIdx hAux
    have hGe : ¬ (idx < prog.defs.size) := by omega
    unfold eraseDefsAux at hAux
    simp only [hGe, ↓reduceDIte, Except.ok.injEq] at hAux
    subst hAux
    refine ⟨by omega, fun i hi => rfl, fun i hi1 hi2 => by omega⟩
  | succ n ih =>
    intro idx acc funcs hN hAcc hIdx hAux
    have hLt : idx < prog.defs.size := by omega
    unfold eraseDefsAux at hAux
    simp only [hLt, ↓reduceDIte, Bind.bind, Except.bind] at hAux
    cases hDef : eraseDef prog idx prog.defs[idx] with
    | error e => simp [hDef] at hAux
    | ok rf =>
      simp only [hDef] at hAux
      have hN' : prog.defs.size - (idx + 1) = n := by omega
      have hAcc' : (acc.push rf).size = idx + 1 := by
        simp [Array.size_push, hAcc]
      have hIdx' : idx + 1 ≤ prog.defs.size := by omega
      obtain ⟨hSize, hPrefix, hSuffix⟩ :=
        ih (idx + 1) (acc.push rf) funcs hN' hAcc' hIdx' hAux
      refine ⟨hSize, ?_, ?_⟩
      · intro i hi
        have hiPush : i < idx + 1 := by omega
        have hGet := hPrefix i hiPush
        have hiAcc : i < acc.size := by omega
        rw [hGet, Array.getElem?_eq_getElem (by simp [Array.size_push]; omega),
          Array.getElem?_eq_getElem hiAcc, Array.getElem_push_lt hiAcc]
      · intro i hi1 hi2
        by_cases hEq : i = idx
        · subst hEq
          have hiPush : i < i + 1 := by omega
          have hGet := hPrefix i hiPush
          refine ⟨rf, hDef, ?_⟩
          rw [hGet, Array.getElem?_eq_getElem (by simp [Array.size_push, hAcc])]
          have hElemEq : (acc.push rf)[i] = rf := by
            simp [Array.getElem_push, hAcc]
          rw [hElemEq]
        · have hi1' : idx + 1 ≤ i := by omega
          exact hSuffix i hi1' hi2

private theorem eraseDef_ok {prog : CProgram} {fid : Nat} {d : CDef}
    {rf : RFunc}
    (h : eraseDef prog fid d = .ok rf) :
    rf.arity = ((keptMask prog d).filter _root_.id).length ∧
      eraseExpr prog fid (keptMask prog d) d.body = .ok rf.body := by
  unfold eraseDef at h
  simp only [Bind.bind, Except.bind] at h
  cases hMask : buildParamMask prog.caps d.params with
  | error e => simp [hMask] at h
  | ok mask =>
    have hMaskEq := buildParamMask_ok hMask
    simp only [keptMask] at hMaskEq ⊢
    rw [← hMaskEq]
    simp only [hMask] at h
    cases hBody : eraseExpr prog fid mask d.body with
    | error e => simp [hBody] at h
    | ok rBody =>
      simp only [hBody, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, rfl⟩

private theorem eraseVarAux_lt {origIx ix kept : Nat} {mask : List Bool}
    {rIx : Nat}
    (h : eraseVarAux origIx ix kept mask = .ok rIx) :
    rIx < kept + (mask.filter _root_.id).length := by
  induction mask generalizing ix kept with
  | nil =>
    simp [eraseVarAux] at h
  | cons isKept rest ih =>
    cases ix with
    | zero =>
      cases isKept with
      | true =>
        simp only [eraseVarAux, ↓reduceIte, Except.ok.injEq] at h
        subst h
        simp
      | false =>
        simp [eraseVarAux] at h
    | succ ix' =>
      simp only [eraseVarAux] at h
      have hIh := ih h
      cases isKept with
      | true =>
        simp only [↓reduceIte] at hIh
        simp only [List.filter_cons, id_eq, ↓reduceIte, List.length_cons]
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hIh
        simp only [List.filter_cons, id_eq, Bool.false_eq_true, ↓reduceIte]
        exact hIh

private theorem eraseVar_lt {ix kept : Nat} {mask : List Bool} {rIx : Nat}
    (h : eraseVar ix kept mask = .ok rIx) :
    rIx < kept + (mask.filter _root_.id).length :=
  eraseVarAux_lt h

private theorem collectAppSpine_pure {t : Term} {acc : List Term}
    (ht : CorePureTerm t)
    (hAcc : ∀ a ∈ acc, CorePureTerm a) :
    CorePureTerm (collectAppSpine t acc).1 ∧
      ∀ a ∈ (collectAppSpine t acc).2, CorePureTerm a :=
  match t with
  | .app fn arg => by
    cases ht with
    | app hFn hArg =>
      simp only [collectAppSpine]
      apply collectAppSpine_pure hFn
      intro a ha
      simp only [List.mem_cons] at ha
      cases ha with
      | inl hEq => subst hEq; exact hArg
      | inr hMem => exact hAcc a hMem
  | .space _ | .cap | .u64Ty | .capRef _ | .pi _ _ _ _ | .lam _
  | .var _ | .defRef _ | .letIn _ _ _ _ | .u64Lit _ | .primBin _ _ _ _ =>
    ⟨ht, hAcc⟩
termination_by termSize t
decreasing_by
  dsimp only [termSize]
  omega

mutual
  private theorem eraseExpr_hasType {prog : CProgram} {bound : Nat}
      {mask : List Bool} {t : Term} {re : RExpr}
      (hEr : eraseExpr prog bound mask t = .ok re) :
      ExprHasType (buildSigs prog) bound
        (List.replicate (mask.filter _root_.id).length .u64) re .u64 := by
    match hTerm : t with
    | .var ix =>
      subst hTerm
      simp only [eraseExpr, Bind.bind, Except.bind] at hEr
      cases hVar : eraseVar ix 0 mask with
      | error e =>
        simp [hVar] at hEr
      | ok rIx =>
        simp only [hVar, Except.ok.injEq] at hEr
        subst hEr
        have hLt := eraseVar_lt hVar
        simp only [Nat.zero_add] at hLt
        have hGet :
            (List.replicate (mask.filter _root_.id).length RTy.u64)[rIx]? =
              some .u64 := by
          simp [hLt]
        exact .var hGet
    | .letIn mult ty val body =>
      subst hTerm
      unfold eraseExpr at hEr
      simp only [Bind.bind, Except.bind] at hEr
      cases hChk : checkErased prog.caps mult ty with
      | error e =>
        simp [hChk] at hEr
      | ok erased =>
        simp only [hChk] at hEr
        cases erased with
        | true =>
          simp only [↓reduceIte] at hEr
          simpa [List.filter_cons] using eraseExpr_hasType hEr
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hEr
          cases hValEr : eraseExpr prog bound mask val with
          | error e =>
            simp [hValEr] at hEr
          | ok rVal =>
            cases hBodyEr : eraseExpr prog bound (true :: mask) body with
            | error e =>
              simp [hValEr, hBodyEr] at hEr
            | ok rBody =>
              simp only [hValEr, hBodyEr, Except.ok.injEq] at hEr
              subst hEr
              have hValTy := eraseExpr_hasType hValEr
              have hBodyTy := eraseExpr_hasType hBodyEr
              simp only [List.filter_cons, id_eq, ↓reduceIte,
                List.length_cons, List.replicate_succ] at hBodyTy
              exact .letIn hValTy hBodyTy
    | .u64Lit v =>
      subst hTerm
      simp only [eraseExpr, Except.ok.injEq] at hEr
      subst hEr
      exact .num v
    | .primBin op l r capArg =>
      subst hTerm
      unfold eraseExpr at hEr
      cases hOp : erasePrimBinOp op capArg with
      | none =>
        simp [hOp] at hEr
      | some rOp =>
        simp only [hOp, Bind.bind, Except.bind] at hEr
        cases hLEr : eraseExpr prog bound mask l with
        | error e =>
          simp [hLEr] at hEr
        | ok rl =>
          cases hREr : eraseExpr prog bound mask r with
          | error e =>
            simp [hLEr, hREr] at hEr
          | ok rr =>
            simp only [hLEr, hREr, Except.ok.injEq] at hEr
            subst hEr
            exact .bin (eraseExpr_hasType hLEr) (eraseExpr_hasType hREr)
    | .app fn arg =>
      subst hTerm
      have hb := collectAppSpine_bound fn [arg]
      unfold eraseExpr at hEr
      dsimp only at hEr
      cases hHead : (collectAppSpine fn [arg]).1 with
      | defRef targetId =>
        rw [hHead] at hEr
        cases hDef : prog.defs[targetId]? with
        | none =>
          simp [hDef] at hEr
        | some d =>
          simp only [hDef] at hEr
          by_cases hBound : targetId < bound
          · simp only [hBound, ↓reduceIte] at hEr
            by_cases hLen :
                ((collectAppSpine fn [arg]).2.length == d.params.length) =
                  true
            · simp only [hLen, ↓reduceIte, Bind.bind, Except.bind] at hEr
              cases hArgsEr :
                  eraseCallArgs prog bound mask d.params
                    (collectAppSpine fn [arg]).2 with
              | error e =>
                simp [hArgsEr] at hEr
              | ok rArgs =>
                simp only [hArgsEr, Except.ok.injEq] at hEr
                subst hEr
                have hTargetProg : targetId < prog.defs.size := by
                  cases hLt : decide (targetId < prog.defs.size) with
                  | true => exact of_decide_eq_true hLt
                  | false =>
                    have hGe : prog.defs.size ≤ targetId :=
                      Nat.le_of_not_lt (of_decide_eq_false hLt)
                    simp [Array.getElem?_eq_none hGe] at hDef
                have hTargetSig : targetId < (buildSigs prog).size := by
                  simpa [buildSigs_size] using hTargetProg
                have hDefEq : prog.defs[targetId] = d := by
                  have hSome : some prog.defs[targetId] = some d := by
                    rw [← Array.getElem?_eq_getElem hTargetProg, hDef]
                  exact Option.some.inj hSome
                have _hPos :
                    2 * sumTermSize (collectAppSpine fn [arg]).2 + 1 <
                      2 * termSize (.app fn arg) := by
                  simp only [sumTermSize, termSize] at hb ⊢
                  omega
                have hArgsTy := eraseCallArgs_hasType hArgsEr
                have hSigGet := buildSigs_get hTargetProg
                have hParamsEq :
                    ((buildSigs prog)[targetId]'hTargetSig).params =
                      List.replicate (keptParamsCount prog d.params)
                        .u64 := by
                  rw [hSigGet]
                  dsimp only
                  rw [hDefEq, keptMask_filter_length]
                have hRetEq :
                    ((buildSigs prog)[targetId]'hTargetSig).ret = .u64 := by
                  rw [hSigGet]
                rw [← hParamsEq] at hArgsTy
                have hCall :
                    ExprHasType (buildSigs prog) bound
                      (List.replicate (mask.filter _root_.id).length .u64)
                      (.call targetId rArgs)
                      ((buildSigs prog)[targetId]'hTargetSig).ret :=
                  .call hBound hTargetSig hArgsTy
                rwa [hRetEq] at hCall
            · simp [hLen] at hEr
          · simp [hBound] at hEr
      | space _ | cap | u64Ty | capRef _ | pi _ _ _ _ | lam _
      | app _ _ | var _ | letIn _ _ _ _ | u64Lit _ | primBin _ _ _ _ =>
        simp [hHead] at hEr
    | .defRef targetId =>
      subst hTerm
      unfold eraseExpr at hEr
      cases hDef : prog.defs[targetId]? with
      | none =>
        simp [hDef] at hEr
      | some d =>
        simp only [hDef] at hEr
        by_cases hBound : targetId < bound
        · simp only [hBound, ↓reduceIte] at hEr
          by_cases hEmpty : d.params.isEmpty = true
          · simp only [hEmpty, ↓reduceIte, Except.ok.injEq] at hEr
            subst hEr
            have hTargetProg : targetId < prog.defs.size := by
              cases hLt : decide (targetId < prog.defs.size) with
              | true => exact of_decide_eq_true hLt
              | false =>
                have hGe : prog.defs.size ≤ targetId :=
                  Nat.le_of_not_lt (of_decide_eq_false hLt)
                simp [Array.getElem?_eq_none hGe] at hDef
            have hTargetSig : targetId < (buildSigs prog).size := by
              simpa [buildSigs_size] using hTargetProg
            have hDefEq : prog.defs[targetId] = d := by
              have hSome : some prog.defs[targetId] = some d := by
                rw [← Array.getElem?_eq_getElem hTargetProg, hDef]
              exact Option.some.inj hSome
            have hParamsNil : d.params = [] := by
              cases hPs : d.params with
              | nil => rfl
              | cons _ _ => simp [hPs] at hEmpty
            have hSigGet := buildSigs_get hTargetProg
            have hParamsEq :
                ((buildSigs prog)[targetId]'hTargetSig).params = [] := by
              rw [hSigGet]
              dsimp only
              rw [hDefEq]
              simp [keptMask, hParamsNil]
            have hRetEq :
                ((buildSigs prog)[targetId]'hTargetSig).ret = .u64 := by
              rw [hSigGet]
            have hCall :
                ExprHasType (buildSigs prog) bound
                  (List.replicate (mask.filter _root_.id).length .u64)
                  (.call targetId [])
                  ((buildSigs prog)[targetId]'hTargetSig).ret := by
              refine .call hBound hTargetSig ?_
              rw [hParamsEq]
              exact .nil
            rwa [hRetEq] at hCall
          · simp [hEmpty] at hEr
        · simp [hBound] at hEr
    | .space _ | .cap | .u64Ty | .capRef _ | .pi _ _ _ _ | .lam _ =>
      subst hTerm
      simp [eraseExpr] at hEr
  termination_by 2 * termSize t
  decreasing_by
    all_goals
      (try dsimp only [termSize, sumTermSize] at *)
      omega

  private theorem eraseCallArgs_hasType {prog : CProgram} {bound : Nat}
      {mask : List Bool} {params : List CParam} {args : List Term}
      {rArgs : List RExpr}
      (hEr : eraseCallArgs prog bound mask params args = .ok rArgs) :
      ArgsHasType (buildSigs prog) bound
        (List.replicate (mask.filter _root_.id).length .u64) rArgs
        (List.replicate (keptParamsCount prog params) .u64) := by
    match hPs : params, hAs : args with
    | [], [] =>
      simp only [eraseCallArgs, Except.ok.injEq] at hEr
      subst hEr
      exact .nil
    | [], _ :: _ =>
      simp [eraseCallArgs] at hEr
    | _ :: _, [] =>
      simp [eraseCallArgs] at hEr
    | p :: ps, a :: as =>
      subst hPs hAs
      have _hPos : 0 < termSize a := termSize_pos a
      unfold eraseCallArgs at hEr
      simp only [Bind.bind, Except.bind] at hEr
      cases hChk : checkErased prog.caps p.mult p.ty with
      | error e =>
        simp [hChk] at hEr
      | ok erased =>
        have hErEq := checkErased_ok hChk
        simp only [hChk] at hEr
        cases erased with
        | true =>
          simp only [↓reduceIte] at hEr
          simp only [keptParamsCount, ← hErEq, ↓reduceIte]
          exact eraseCallArgs_hasType hEr
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hEr
          cases hAEr : eraseExpr prog bound mask a with
          | error e =>
            simp [hAEr] at hEr
          | ok ra =>
            cases hRestEr : eraseCallArgs prog bound mask ps as with
            | error e =>
              simp [hAEr, hRestEr] at hEr
            | ok rest =>
              simp only [hAEr, hRestEr, Except.ok.injEq] at hEr
              subst hEr
              have hATy := eraseExpr_hasType hAEr
              have hRestTy := eraseCallArgs_hasType hRestEr
              simp only [keptParamsCount, ← hErEq, Bool.false_eq_true,
                ↓reduceIte, List.replicate_succ]
              exact .cons hATy hRestTy
  termination_by 2 * sumTermSize args + 1
  decreasing_by
    all_goals
      (try dsimp only [sumTermSize] at *)
      omega
end

/-- Well-formedness of erased runtime programs; acyclicity and arity
    constraints are established directly by `eraseProgram`. -/
public theorem eraseProgram_wellFormed {prog : CProgram} {rProg : RProgram}
    (hErase : eraseProgram prog = .ok rProg) :
    WellFormed rProg := by
  unfold eraseProgram at hErase
  cases hMainDef : prog.defs[prog.mainId]? with
  | none =>
    simp [hMainDef] at hErase
  | some mainDef =>
    simp only [hMainDef, Bind.bind, Except.bind] at hErase
    cases hMask : buildParamMask prog.caps mainDef.params with
    | error e =>
      simp [hMask] at hErase
    | ok mainMask =>
      have hMaskEq := buildParamMask_ok hMask
      simp only [hMask] at hErase
      by_cases hAny : mainMask.any _root_.id = true
      · simp [hAny] at hErase
      · have hAnyFalse : mainMask.any _root_.id = false := by
          cases h : mainMask.any _root_.id with
          | true => exact absurd h hAny
          | false => rfl
        simp only [hAnyFalse, Bool.false_eq_true, ↓reduceIte] at hErase
        cases hAux : eraseDefsAux prog 0 #[] with
        | error e =>
          simp [hAux] at hErase
        | ok funcs =>
          simp only [hAux, Except.ok.injEq] at hErase
          subst hErase
          obtain ⟨hSize, _, hElem⟩ :=
            eraseDefsAux_ok prog prog.defs.size 0 #[] funcs rfl rfl
              (Nat.zero_le _) hAux
          have hMainLt : prog.mainId < prog.defs.size := by
            cases hLt : decide (prog.mainId < prog.defs.size) with
            | true => exact of_decide_eq_true hLt
            | false =>
              have hGe : prog.defs.size ≤ prog.mainId :=
                Nat.le_of_not_lt (of_decide_eq_false hLt)
              simp [Array.getElem?_eq_none hGe] at hMainDef
          have hMainEq : prog.defs[prog.mainId] = mainDef := by
            have hSome : some prog.defs[prog.mainId] = some mainDef := by
              rw [← Array.getElem?_eq_getElem hMainLt, hMainDef]
            exact Option.some.inj hSome
          have hSigsSize : funcs.size = (buildSigs prog).size := by
            rw [hSize, buildSigs_size]
          refine .intro (buildSigs prog) ?_
          refine
            { size_eq := hSigsSize
              main_lt := by simpa [hSize] using hMainLt
              main_params := ?_
              funcs_typed := ?_ }
          · have hSigGet := buildSigs_get hMainLt
            rw [hSigGet]
            dsimp only
            rw [hMaskEq] at hAnyFalse
            rw [hMainEq, keptMask_filter_length,
              keptParamsCount_all_erased hAnyFalse]
            rfl
          · intro fid hFid
            have hFidDefs : fid < prog.defs.size := by
              simpa [hSize] using hFid
            obtain ⟨rf, hErDef, hRfGet⟩ :=
              hElem fid (Nat.zero_le _) hFidDefs
            have hFuncsEq : funcs[fid] = rf := by
              have hSome : some funcs[fid] = some rf := by
                rw [← Array.getElem?_eq_getElem hFid, hRfGet]
              exact Option.some.inj hSome
            obtain ⟨hRfArity, hRfBody⟩ := eraseDef_ok hErDef
            have hSigGet := buildSigs_get hFidDefs
            have hArity :
                (funcs[fid]).arity =
                  ((buildSigs prog)[fid]'(hSigsSize ▸ hFid)).params.length := by
              rw [hFuncsEq, hRfArity, hSigGet]
              simp
            have hBodyTy := eraseExpr_hasType hRfBody
            refine
              { arity_eq := hArity
                body_typed := ?_ }
            rw [hFuncsEq, hSigGet]
            simpa using hBodyTy

/-- Derives `rProg.mainId < rProg.funcs.size` from successful erasure. -/
public theorem eraseProgram_main_lt {prog : CProgram} {rProg : RProgram}
    (hErase : eraseProgram prog = .ok rProg) :
    rProg.mainId < rProg.funcs.size := by
  obtain ⟨_, hProg⟩ := eraseProgram_wellFormed hErase
  exact hProg.main_lt

/-- Composes erasure well-formedness with `Proof.Runtime.eval_correct`. -/
public theorem eraseProgram_eval_correct {prog : CProgram} {rProg : RProgram}
    (hErase : eraseProgram prog = .ok rProg)
    (res : Except Trap Value) :
    Fun.Runtime.eval rProg = res ↔
      Steps rProg (initState rProg (eraseProgram_main_lt hErase))
        (finalState res) :=
  eval_correct (eraseProgram_wellFormed hErase)
    (eraseProgram_main_lt hErase) res

mutual
  private theorem eraseExpr_trapFree {prog : CProgram} {bound : Nat}
      {mask : List Bool} {t : Term} {re : RExpr}
      (hPure : CorePureTerm t)
      (hEr : eraseExpr prog bound mask t = .ok re) :
      RuntimeTrapFree re := by
    match hTerm : t with
    | .var ix =>
      subst hTerm
      simp only [eraseExpr, Bind.bind, Except.bind] at hEr
      cases hVar : eraseVar ix 0 mask with
      | error e => simp [hVar] at hEr
      | ok rIx =>
        simp only [hVar, Except.ok.injEq] at hEr
        subst hEr
        exact .var rIx
    | .letIn mult ty val body =>
      subst hTerm
      cases hPure with
      | letIn _ hValPure hBodyPure =>
        unfold eraseExpr at hEr
        simp only [Bind.bind, Except.bind] at hEr
        cases hChk : checkErased prog.caps mult ty with
        | error e => simp [hChk] at hEr
        | ok erased =>
          simp only [hChk] at hEr
          cases erased with
          | true =>
            simp only [↓reduceIte] at hEr
            exact eraseExpr_trapFree hBodyPure hEr
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hEr
            cases hValEr : eraseExpr prog bound mask val with
            | error e => simp [hValEr] at hEr
            | ok rVal =>
              cases hBodyEr : eraseExpr prog bound (true :: mask) body with
              | error e => simp [hValEr, hBodyEr] at hEr
              | ok rBody =>
                simp only [hValEr, hBodyEr, Except.ok.injEq] at hEr
                subst hEr
                exact .letIn (eraseExpr_trapFree hValPure hValEr)
                  (eraseExpr_trapFree hBodyPure hBodyEr)
    | .u64Lit v =>
      subst hTerm
      simp only [eraseExpr, Except.ok.injEq] at hEr
      subst hEr
      exact .num v
    | .primBin op l r capArg =>
      subst hTerm
      cases hPure with
      | primBinNone hLPure hRPure =>
        unfold eraseExpr at hEr
        simp only [erasePrimBinOp, Bind.bind, Except.bind] at hEr
        cases hLEr : eraseExpr prog bound mask l with
        | error e => simp [hLEr] at hEr
        | ok rl =>
          cases hREr : eraseExpr prog bound mask r with
          | error e => simp [hLEr, hREr] at hEr
          | ok rr =>
            simp only [hLEr, hREr, Except.ok.injEq] at hEr
            subst hEr
            exact .bin (eraseExpr_trapFree hLPure hLEr)
              (eraseExpr_trapFree hRPure hREr)
    | .app fn arg =>
      subst hTerm
      cases hPure with
      | app hFnPure hArgPure =>
        have hSpinePure := collectAppSpine_pure hFnPure (fun a ha => by
          cases List.mem_singleton.mp ha
          exact hArgPure)
        have hb := collectAppSpine_bound fn [arg]
        unfold eraseExpr at hEr
        dsimp only at hEr
        cases hHead : (collectAppSpine fn [arg]).1 with
        | defRef targetId =>
          rw [hHead] at hEr
          cases hDef : prog.defs[targetId]? with
          | none => simp [hDef] at hEr
          | some d =>
            simp only [hDef] at hEr
            by_cases hBound : targetId < bound
            · simp only [hBound, ↓reduceIte] at hEr
              by_cases hLen :
                  ((collectAppSpine fn [arg]).2.length == d.params.length) =
                    true
              · simp only [hLen, ↓reduceIte, Bind.bind, Except.bind] at hEr
                cases hArgsEr :
                    eraseCallArgs prog bound mask d.params
                      (collectAppSpine fn [arg]).2 with
                | error e => simp [hArgsEr] at hEr
                | ok rArgs =>
                  simp only [hArgsEr, Except.ok.injEq] at hEr
                  subst hEr
                  have _hPos :
                      2 * sumTermSize (collectAppSpine fn [arg]).2 + 1 <
                        2 * termSize (.app fn arg) := by
                    simp only [sumTermSize, termSize] at hb ⊢
                    omega
                  exact .call (eraseCallArgs_trapFree hSpinePure.2 hArgsEr)
              · simp [hLen] at hEr
            · simp [hBound] at hEr
        | space _ | cap | u64Ty | capRef _ | pi _ _ _ _ | lam _
        | app _ _ | var _ | letIn _ _ _ _ | u64Lit _ | primBin _ _ _ _ =>
          simp [hHead] at hEr
    | .defRef targetId =>
      subst hTerm
      unfold eraseExpr at hEr
      cases hDef : prog.defs[targetId]? with
      | none => simp [hDef] at hEr
      | some d =>
        simp only [hDef] at hEr
        by_cases hBound : targetId < bound
        · simp only [hBound, ↓reduceIte] at hEr
          by_cases hEmpty : d.params.isEmpty = true
          · simp only [hEmpty, ↓reduceIte, Except.ok.injEq] at hEr
            subst hEr
            exact .call (fun _ hMem => by simp at hMem)
          · simp [hEmpty] at hEr
        · simp [hBound] at hEr
    | .space _ | .cap | .u64Ty | .capRef _ | .pi _ _ _ _ | .lam _ =>
      subst hTerm
      simp [eraseExpr] at hEr
  termination_by 2 * termSize t
  decreasing_by
    all_goals
      (try dsimp only [termSize, sumTermSize] at *)
      omega

  private theorem eraseCallArgs_trapFree {prog : CProgram} {bound : Nat}
      {mask : List Bool} {params : List CParam} {args : List Term}
      {rArgs : List RExpr}
      (hPure : ∀ a ∈ args, CorePureTerm a)
      (hEr : eraseCallArgs prog bound mask params args = .ok rArgs) :
      ∀ a ∈ rArgs, RuntimeTrapFree a := by
    match hPs : params, hAs : args with
    | [], [] =>
      simp only [eraseCallArgs, Except.ok.injEq] at hEr
      subst hEr
      intro a ha
      simp at ha
    | [], _ :: _ =>
      simp [eraseCallArgs] at hEr
    | _ :: _, [] =>
      simp [eraseCallArgs] at hEr
    | p :: ps, a :: as =>
      subst hPs hAs
      have hAPure : CorePureTerm a := hPure a (by simp)
      have hAsPure : ∀ x ∈ as, CorePureTerm x :=
        fun x hx => hPure x (by simp [hx])
      have _hPos : 0 < termSize a := termSize_pos a
      unfold eraseCallArgs at hEr
      simp only [Bind.bind, Except.bind] at hEr
      cases hChk : checkErased prog.caps p.mult p.ty with
      | error e => simp [hChk] at hEr
      | ok erased =>
        simp only [hChk] at hEr
        cases erased with
        | true =>
          simp only [↓reduceIte] at hEr
          exact eraseCallArgs_trapFree hAsPure hEr
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hEr
          cases hAEr : eraseExpr prog bound mask a with
          | error e => simp [hAEr] at hEr
          | ok ra =>
            cases hRestEr : eraseCallArgs prog bound mask ps as with
            | error e => simp [hAEr, hRestEr] at hEr
            | ok rest =>
              simp only [hAEr, hRestEr, Except.ok.injEq] at hEr
              subst hEr
              intro x hx
              simp only [List.mem_cons] at hx
              cases hx with
              | inl hEq =>
                subst hEq
                exact eraseExpr_trapFree hAPure hAEr
              | inr hMem =>
                exact eraseCallArgs_trapFree hAsPure hRestEr x hMem
  termination_by 2 * sumTermSize args + 1
  decreasing_by
    all_goals
      (try dsimp only [sumTermSize] at *)
      omega
end

/-- Pure Core TT programs erase to trap-free runtime programs. -/
public theorem eraseProgram_trapFree {prog : CProgram} {rProg : RProgram}
    (hPure : CorePure prog)
    (hErase : eraseProgram prog = .ok rProg) :
    RProgramTrapFree rProg := by
  unfold eraseProgram at hErase
  cases hMainDef : prog.defs[prog.mainId]? with
  | none =>
    simp [hMainDef] at hErase
  | some mainDef =>
    simp only [hMainDef, Bind.bind, Except.bind] at hErase
    cases hMask : buildParamMask prog.caps mainDef.params with
    | error e => simp [hMask] at hErase
    | ok mainMask =>
      simp only [hMask] at hErase
      by_cases hAny : mainMask.any _root_.id = true
      · simp [hAny] at hErase
      · have hAnyFalse : mainMask.any _root_.id = false := by
          cases h : mainMask.any _root_.id with
          | true => exact absurd h hAny
          | false => rfl
        simp only [hAnyFalse, Bool.false_eq_true, ↓reduceIte] at hErase
        cases hAux : eraseDefsAux prog 0 #[] with
        | error e => simp [hAux] at hErase
        | ok funcs =>
          simp only [hAux, Except.ok.injEq] at hErase
          subst hErase
          obtain ⟨hSize, _, hElem⟩ :=
            eraseDefsAux_ok prog prog.defs.size 0 #[] funcs rfl rfl
              (Nat.zero_le _) hAux
          refine ⟨?_⟩
          intro fid hFid
          have hFidDefs : fid < prog.defs.size := by
            simpa [hSize] using hFid
          obtain ⟨rf, hErDef, hRfGet⟩ :=
            hElem fid (Nat.zero_le _) hFidDefs
          have hFuncsEq : funcs[fid] = rf := by
            have hSome : some funcs[fid] = some rf := by
              rw [← Array.getElem?_eq_getElem hFid, hRfGet]
            exact Option.some.inj hSome
          obtain ⟨_, hRfBody⟩ := eraseDef_ok hErDef
          rw [hFuncsEq]
          exact eraseExpr_trapFree (hPure.defs_pure fid hFidDefs) hRfBody

mutual
  private theorem evalExpr_trapFree_ok {rProg : RProgram}
      (hTf : RProgramTrapFree rProg) (bound : Nat) (env : List Value)
      {expr : RExpr} (hExpr : RuntimeTrapFree expr) :
      ∃ v, Fun.Runtime.evalExpr rProg bound env expr = .ok v := by
    cases hExpr with
    | num v => exact ⟨.u64 v, by simp [Fun.Runtime.evalExpr]⟩
    | bool b => exact ⟨.bool b, by simp [Fun.Runtime.evalExpr]⟩
    | var idx =>
      simp only [Fun.Runtime.evalExpr]
      cases env[idx]? with
      | none => exact ⟨.u64 0, rfl⟩
      | some v => exact ⟨v, rfl⟩
    | @letIn val body hVal hBody =>
      obtain ⟨v, hv⟩ := evalExpr_trapFree_ok hTf bound env hVal
      obtain ⟨w, hw⟩ := evalExpr_trapFree_ok hTf bound (v :: env) hBody
      exact ⟨w, by simp [Fun.Runtime.evalExpr, Bind.bind, Except.bind, hv, hw]⟩
    | @bin l r hL hR =>
      obtain ⟨lv, hlv⟩ := evalExpr_trapFree_ok hTf bound env hL
      obtain ⟨rv, hrv⟩ := evalExpr_trapFree_ok hTf bound env hR
      simp only [Fun.Runtime.evalExpr, Bind.bind, Except.bind, hlv, hrv]
      cases lv with
      | u64 a =>
        cases rv with
        | u64 b => exact ⟨.u64 (a + b), rfl⟩
        | bool _ => exact ⟨.u64 0, rfl⟩
      | bool _ => exact ⟨.u64 0, rfl⟩
    | @call targetId args hArgs =>
      simp only [Fun.Runtime.evalExpr]
      by_cases hBound : targetId < bound
      · by_cases hFuncs : targetId < rProg.funcs.size
        · obtain ⟨argVals, hArgVals⟩ :=
            evalArgs_trapFree_ok hTf bound env hArgs
          simp only [hBound, hFuncs, ↓reduceDIte, Bind.bind, Except.bind,
            hArgVals]
          by_cases hLen :
              (argVals.length == (rProg.funcs[targetId]).arity) = true
          · simp only [hLen, ↓reduceIte]
            exact evalExpr_trapFree_ok hTf targetId argVals.reverse
              (hTf.funcs_trapFree targetId hFuncs)
          · simp only [hLen, Bool.false_eq_true, ↓reduceIte]
            exact ⟨.u64 0, rfl⟩
        · simp [hBound, hFuncs]
      · simp [hBound]
  termination_by (bound, sizeOf expr)

  private theorem evalArgs_trapFree_ok {rProg : RProgram}
      (hTf : RProgramTrapFree rProg) (bound : Nat) (env : List Value)
      {args : List RExpr} (hArgs : ∀ a ∈ args, RuntimeTrapFree a) :
      ∃ vs, Fun.Runtime.evalArgs rProg bound env args = .ok vs := by
    cases args with
    | nil => exact ⟨[], by simp [Fun.Runtime.evalArgs]⟩
    | cons a rest =>
      have hA : RuntimeTrapFree a := hArgs a (by simp)
      have hRest : ∀ x ∈ rest, RuntimeTrapFree x :=
        fun x hx => hArgs x (by simp [hx])
      obtain ⟨v, hv⟩ := evalExpr_trapFree_ok hTf bound env hA
      obtain ⟨vs, hvs⟩ := evalArgs_trapFree_ok hTf bound env hRest
      exact ⟨v :: vs, by
        simp [Fun.Runtime.evalArgs, Bind.bind, Except.bind, hv, hvs]⟩
  termination_by (bound, sizeOf args)
end

/-- Pure Core TT programs that erase successfully always evaluate to a
    value without trapping in both `Fun.Runtime.eval` and CEK semantics. -/
public theorem eraseProgram_pure_trap_freedom {prog : CProgram}
    {rProg : RProgram}
    (hPure : CorePure prog)
    (hErase : eraseProgram prog = .ok rProg) :
    (∃ v, Fun.Runtime.eval rProg = .ok v) ∧
      (∀ t : Trap,
        ¬ Steps rProg (initState rProg (eraseProgram_main_lt hErase))
          (finalState (.error t))) := by
  have hTf := eraseProgram_trapFree hPure hErase
  have hMain := eraseProgram_main_lt hErase
  have hEvalOk : ∃ v, Fun.Runtime.eval rProg = .ok v := by
    unfold Fun.Runtime.eval
    simp only [hMain, ↓reduceDIte]
    exact evalExpr_trapFree_ok hTf rProg.mainId []
      (hTf.funcs_trapFree rProg.mainId hMain)
  refine ⟨hEvalOk, ?_⟩
  intro t hSteps
  have hErr := (eraseProgram_eval_correct hErase (.error t)).mpr hSteps
  obtain ⟨v, hv⟩ := hEvalOk
  rw [hv] at hErr
  cases hErr

end Proof.Core
