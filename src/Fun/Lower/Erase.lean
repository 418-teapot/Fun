module

public import Fun.Core.Syntax
public import Fun.Runtime.IR

namespace Fun.Lower

open Fun.Core
open Fun.Runtime

@[expose] public def eraseTrapReason : CoreTrapReason -> Trap
  | .divideByZero => .divideByZero
  | .overflow => .overflow
  | .contractViolation => .contractViolation

@[expose] public def eraseBinOp : CoreBinOp -> RBinOp
  | .wrappingAdd => .wrappingAdd
  | .wrappingSub => .wrappingSub
  | .wrappingMul => .wrappingMul
  | .eq => .eq
  | .ne => .ne
  | .lt => .lt
  | .le => .le

@[expose] public def eraseDivOp : CoreDivOp -> RBinOp
  | .div => .divUnchecked
  | .rem => .remUnchecked

@[expose] public def eraseVarAux (origIx ix kept : Nat) :
    List Bool -> Except CoreError Nat
  | [] => .error (.invalidVar origIx)
  | isKept :: rest =>
    match ix with
    | 0 =>
      if isKept then .ok kept
      else .error (.eraseError "reference to erased variable")
    | ix' + 1 =>
      let nextKept := if isKept then kept + 1 else kept
      eraseVarAux origIx ix' nextKept rest

@[expose] public def eraseVar (ix kept : Nat) (mask : List Bool) :
    Except CoreError Nat :=
  eraseVarAux ix ix kept mask

@[expose] public def wrapTupleProj (ix arity : Nat) (t : RExpr) : RExpr :=
  let rec go : Nat -> RExpr -> RExpr
    | 0, acc => acc
    | n + 1, acc => go n (.snd acc)
  let shifted := go ix t
  if ix + 1 < arity then .fst shifted else shifted

@[expose] public def collectAppSpine (t : Term) (acc : List Term) :
    Prod Term (List Term) :=
  match t with
  | .app f a => collectAppSpine f (a :: acc)
  | .ann f _ => collectAppSpine f acc
  | _ => (t, acc)

/-- Bounds collected spine argument sizes so `eraseExpr` terminates
    structurally over `2 * termSize t` without fuel. -/
public theorem collectAppSpine_bound (t : Term) (acc : List Term) :
    termListSize (collectAppSpine t acc).2 <= termSize t + termListSize acc :=
  match t with
  | .app f a => by
    have h := collectAppSpine_bound f (a :: acc)
    simp only [collectAppSpine]
    simp only [termListSize, termSize] at h |-
    omega
  | .ann f ty => by
    have h := collectAppSpine_bound f acc
    have _hTy : 0 < termSize ty := termSize_pos ty
    simp only [collectAppSpine]
    simp only [termSize] at h |-
    omega
  | .space _ | .cap | .intTy _ | .unitTy | .unitLit | .boolTy | .boolLit _
  | .neverTy | .capRef _ | .pi _ _ _ _ | .lam _ | .var _ | .defRef _
  | .letIn _ _ _ _ | .intLit _ | .primBin _ _ _ _ | .unitRec _ _ _
  | .boolRec _ _ _ _ | .neverRec _ _ | .trapAbort _ _
  | .tupleTy _ | .tupleLit _ | .tupleProj _ _ _ | .refineTy _ _
  | .baseOf _ | .refineMk _ _ | .unrefine _ | .proofOf _
  | .liftTy _ _ | .lift _ | .lower _
  | .prop | .propTrue | .propAnd _ _ | .predOf _ _ | .propAndIntro _ _
  | .propWeaken _ _ | .liaProof _ _ _ _ | .intEqSubst _ _ _ _ _ _
  | .isTrue _ | .trueIntro | .falseElim _
  | .divUnchecked _ _ _ _ _ _ => by
    simp [collectAppSpine]

mutual
  @[expose] public def eraseExpr (prog : CProgram) (bound : Nat)
      (mask : List Bool) (t : Term) : Except CoreError RExpr :=
    match hTerm : t with
    | .var ix => do
      let rIx <- eraseVar ix 0 mask
      .ok (.var rIx)
    | .letIn mult ty val body => do
      let erased <- checkErased prog.caps mult ty
      if erased then
        eraseExpr prog bound (false :: mask) body
      else do
        let rVal <- eraseExpr prog bound mask val
        let rBody <- eraseExpr prog bound (true :: mask) body
        .ok (.letIn rVal rBody)
    | .intLit v => .ok (.int v)
    | .unitLit => .ok .unit
    | .unitRec _ scrut body => do
      let rs <- eraseExpr prog bound mask scrut
      let rb <- eraseExpr prog bound mask body
      .ok (.seq rs rb)
    | .boolLit b => .ok (.bool b)
    | .boolRec _ scrut thenBranch elseBranch => do
      let rc <- eraseExpr prog bound mask scrut
      let rt <- eraseExpr prog bound (false :: mask) thenBranch
      let re <- eraseExpr prog bound (false :: mask) elseBranch
      .ok (.ifElse rc rt re)
    | .neverRec _ scrut => eraseExpr prog bound mask scrut
    | .trapAbort reason _ => .ok (.trap (eraseTrapReason reason))
    | .ann t _ => eraseExpr prog bound mask t
    | .primBin op _ l r => do
      let rl <- eraseExpr prog bound mask l
      let rr <- eraseExpr prog bound mask r
      .ok (.bin (eraseBinOp op) rl rr)
    | .app fn arg =>
      have _hSpine : 2 * termListSize (collectAppSpine fn [arg]).2 + 1 <
          2 * termSize t := by
        have hb := collectAppSpine_bound fn [arg]
        subst hTerm
        simp only [termListSize, termSize] at hb |-
        omega
      let spine := collectAppSpine fn [arg]
      match spine.1 with
      | .defRef id =>
        match prog.defs[id]? with
        | none => .error (.invalidDef id)
        | some d =>
          if d.retTy == .space 0 then
            let msg := s!"type-level def {d.name} cannot be called at runtime"
            .error (.eraseError msg)
          else if id < bound then
            if spine.2.length == d.params.length then do
              let rArgs <- eraseCallArgs prog bound mask d.params spine.2
              .ok (.call id rArgs)
            else
              .error (.eraseError s!"arity mismatch calling {d.name}")
          else
            .error (.eraseError s!"forward or recursive call to def {id}")
      | _ => .error (.eraseError "expected top-level defRef in application")
    | .defRef id =>
      match prog.defs[id]? with
      | none => .error (.invalidDef id)
      | some d =>
        if d.retTy == .space 0 then
          let msg := s!"type-level def {d.name} cannot be used at runtime"
          .error (.eraseError msg)
        else if id < bound then
          if d.params.isEmpty then
            .ok (.call id [])
          else
            .error (.eraseError s!"missing arguments calling {d.name}")
        else
          .error (.eraseError s!"forward or recursive call to def {id}")
    | .space _ | .cap | .intTy _ | .unitTy | .boolTy | .neverTy | .capRef _
    | .pi _ _ _ _ | .lam _ | .tupleTy _ | .refineTy _ _ | .baseOf _
    | .proofOf _ | .liftTy _ _ | .prop | .propTrue | .propAnd _ _
    | .predOf _ _ | .propAndIntro _ _ | .propWeaken _ _ | .liaProof _ _ _ _
    | .intEqSubst _ _ _ _ _ _ | .isTrue _ | .trueIntro =>
      .error (.eraseError "non-runtime term in erased value position")
    | .falseElim _ =>
      .error (.eraseError "falseElim in runtime expression")
    | .tupleLit es =>
      have _hEs : 2 * termListSize es + 1 < 2 * termSize t := by
        subst hTerm
        simp [termSize]
        omega
      eraseTupleElems prog bound mask es
    | .tupleProj ix arity tuple =>
      if arity < 2 || ix >= arity then
        .error (.eraseError "invalid tuple projection index or arity")
      else do
        let rt <- eraseExpr prog bound mask tuple
        .ok (wrapTupleProj ix arity rt)
    | .refineMk v _ => eraseExpr prog bound mask v
    | .unrefine t => eraseExpr prog bound mask t
    | .lift v => eraseExpr prog bound mask v
    | .lower v => eraseExpr prog bound mask v
    | .divUnchecked op _ l r _ _ => do
      let rl <- eraseExpr prog bound mask l
      let rr <- eraseExpr prog bound mask r
      .ok (.bin (eraseDivOp op) rl rr)
  termination_by 2 * termSize t
  decreasing_by
    all_goals
      (try subst hTerm)
      (try dsimp [termSize, termListSize] at *)
      omega

  @[expose] public def eraseTupleElems (prog : CProgram) (bound : Nat)
      (mask : List Bool) (es : List Term) : Except CoreError RExpr :=
    match es with
    | [a, b] => do
      let ra <- eraseExpr prog bound mask a
      let rb <- eraseExpr prog bound mask b
      .ok (.pair ra rb)
    | a :: b :: c :: rest => do
      have _hA : 0 < termSize a := termSize_pos a
      let ra <- eraseExpr prog bound mask a
      let rRest <- eraseTupleElems prog bound mask (b :: c :: rest)
      .ok (.pair ra rRest)
    | _ => .error (.eraseError "tupleLit requires at least 2 elements")
  termination_by 2 * termListSize es + 1
  decreasing_by
    all_goals
      (try dsimp [termListSize] at *)
      omega

  @[expose] public def eraseCallArgs (prog : CProgram) (bound : Nat)
      (mask : List Bool) (params : List CParam) (args : List Term) :
      Except CoreError (List RExpr) :=
    match params, args with
    | [], [] => .ok []
    | p :: ps, a :: as => do
      have _hPos : 0 < termSize a := termSize_pos a
      let erased <- checkErased prog.caps p.mult p.ty
      if erased then
        eraseCallArgs prog bound mask ps as
      else do
        let ra <- eraseExpr prog bound mask a
        let rest <- eraseCallArgs prog bound mask ps as
        .ok (ra :: rest)
    | _, _ => .error (.eraseError "argument count mismatch")
  termination_by 2 * termListSize args + 1
  decreasing_by
    all_goals
      (try dsimp [termListSize] at *)
      omega
end

@[expose] public def eraseDef (prog : CProgram) (fid : Nat) (d : CDef) :
    Except CoreError RFunc :=
  if d.retTy == .space 0 then
    .ok { arity := 0, body := .unit }
  else do
    let mask <- buildParamMask prog.caps d.params
    let arity := (mask.filter id).length
    let rBody <- eraseExpr prog fid mask d.body
    .ok { arity := arity, body := rBody }

@[expose] public def eraseDefsAux (prog : CProgram) (idx : Nat)
    (acc : Array RFunc) : Except CoreError (Array RFunc) :=
  if h : idx < prog.defs.size then do
    let rf <- eraseDef prog idx prog.defs[idx]
    eraseDefsAux prog (idx + 1) (acc.push rf)
  else
    .ok acc
termination_by prog.defs.size - idx

/-- Lowers saturated Core TT definitions to untyped `RProgram`, stripping
    erased parameters and remapping de Bruijn indices. -/
@[expose] public def eraseProgram (prog : CProgram) :
    Except CoreError RProgram := do
  match prog.defs[prog.mainId]? with
  | none => .error (.invalidDef prog.mainId)
  | some mainDef => do
    let mainMask <- buildParamMask prog.caps mainDef.params
    if mainMask.any id then
      .error (.eraseError "main must have 0 runtime parameters")
    else if mainDef.params.any (fun p => p.mult == .zero) then
      .error (.eraseError "main cannot have erased parameters")
    else do
      let funcs <- eraseDefsAux prog 0 #[]
      .ok { funcs := funcs, mainId := prog.mainId }

end Fun.Lower
