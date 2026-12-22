module

public import Fun.Core.Syntax
public import Fun.Runtime.IR

namespace Fun.Core

open Fun.Runtime

@[expose] public def isZeroSizeCap (caps : Array CCapDecl) : Term -> Bool
  | .capRef id =>
    match caps[id]? with
    | some decl => decl.fields.isEmpty
    | none => false
  | _ => false

/-- Erases 0-multiplicity terms and zero-size capability tokens
    (declarations with empty `fields`). -/
@[expose] public def isErased (caps : Array CCapDecl) (mult : Mult)
    (ty : Term) : Bool :=
  mult == .zero || isZeroSizeCap caps ty

@[expose] public def checkErased (caps : Array CCapDecl) (mult : Mult)
    (ty : Term) : Except CoreError Bool :=
  match ty with
  | .capRef id =>
    match caps[id]? with
    | some _ => .ok (isErased caps mult ty)
    | none => .error (.invalidCap id)
  | _ => .ok (isErased caps mult ty)

@[expose] public def buildParamMaskAux (caps : Array CCapDecl) :
    List CParam -> List Bool -> Except CoreError (List Bool)
  | [], acc => .ok acc
  | p :: ps, acc => do
    let er <- checkErased caps p.mult p.ty
    buildParamMaskAux caps ps ((!er) :: acc)

@[expose] public def buildParamMask (caps : Array CCapDecl)
    (params : List CParam) : Except CoreError (List Bool) :=
  buildParamMaskAux caps params []

@[expose] public def eraseTrapReason : CoreTrapReason -> Trap
  | .divideByZero => .divideByZero
  | .overflow => .overflow
  | .contractViolation => .contractViolation

@[expose] public def erasePrimBinOp : CoreBinOp -> Option Term -> Option RBinOp
  | .wrappingAdd, none => some .wrappingAdd
  | .checkedAdd, some _ => some .checkedAdd
  | .checkedDiv, some _ => some .checkedDiv
  | .eq, none => some .eq
  | .ne, none => some .ne
  | .lt, none => some .lt
  | .le, none => some .le
  | _, _ => none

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

mutual
  @[expose] public def termSize : Term -> Nat
    | .space _ => 1
    | .cap => 1
    | .u64Ty => 1
    | .unitTy => 1
    | .unitLit => 1
    | .unitRec m s b => 1 + termSize m + termSize s + termSize b
    | .boolTy => 1
    | .boolLit _ => 1
    | .boolRec m s t e =>
      1 + termSize m + termSize s + termSize t + termSize e
    | .neverTy => 1
    | .neverRec m s => 1 + termSize m + termSize s
    | .trapAbort _ c => 1 + termSize c
    | .ann t ty => 1 + termSize t + termSize ty
    | .capRef _ => 1
    | .pi _ _ d c => 1 + termSize d + termSize c
    | .lam b => 1 + termSize b
    | .app f a => 1 + termSize f + termSize a
    | .var _ => 1
    | .defRef _ => 1
    | .letIn _ ty v b => 1 + termSize ty + termSize v + termSize b
    | .u64Lit _ => 1
    | .primBin _ l r c => 1 + termSize l + termSize r + optTermSize c
    | .sigma _ _ f s => 1 + termSize f + termSize s
    | .pair _ _ f s => 1 + termSize f + termSize s
    | .fst _ _ p => 1 + termSize p
    | .snd _ _ p => 1 + termSize p
    | .liftTy _ ty => 1 + termSize ty
    | .lift v => 1 + termSize v
    | .lower v => 1 + termSize v

  @[expose] public def optTermSize : Option Term -> Nat
    | none => 0
    | some x => termSize x
end

public theorem termSize_pos (t : Term) : 0 < termSize t := by
  cases t <;> simp [termSize] <;> omega

@[expose] public def sumTermSize : List Term -> Nat
  | [] => 0
  | x :: xs => termSize x + sumTermSize xs

@[expose] public def collectAppSpine (t : Term) (acc : List Term) :
    Prod Term (List Term) :=
  match t with
  | .app f a => collectAppSpine f (a :: acc)
  | .ann f _ => collectAppSpine f acc
  | _ => (t, acc)

/-- Bounds collected spine argument sizes so `eraseExpr` terminates
    structurally over `2 * termSize t` without fuel. -/
public theorem collectAppSpine_bound (t : Term) (acc : List Term) :
    sumTermSize (collectAppSpine t acc).2 <= termSize t + sumTermSize acc :=
  match t with
  | .app f a => by
    have h := collectAppSpine_bound f (a :: acc)
    simp only [collectAppSpine]
    simp only [sumTermSize, termSize] at h |-
    omega
  | .ann f ty => by
    have h := collectAppSpine_bound f acc
    have _hTy : 0 < termSize ty := termSize_pos ty
    simp only [collectAppSpine]
    simp only [termSize] at h |-
    omega
  | .space _ | .cap | .u64Ty | .unitTy | .unitLit | .boolTy | .boolLit _
  | .neverTy | .capRef _ | .pi _ _ _ _ | .lam _ | .var _ | .defRef _
  | .letIn _ _ _ _ | .u64Lit _ | .primBin _ _ _ _ | .unitRec _ _ _
  | .boolRec _ _ _ _ | .neverRec _ _ | .trapAbort _ _
  | .sigma _ _ _ _ | .pair _ _ _ _ | .fst _ _ _ | .snd _ _ _
  | .liftTy _ _ | .lift _ | .lower _ => by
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
    | .u64Lit v => .ok (.num v)
    | .unitLit => .ok .unit
    | .unitRec _ scrut body => do
      let rs <- eraseExpr prog bound mask scrut
      let rb <- eraseExpr prog bound mask body
      .ok (.seq rs rb)
    | .boolLit b => .ok (.bool b)
    | .boolRec _ scrut thenBranch elseBranch => do
      let rc <- eraseExpr prog bound mask scrut
      let rt <- eraseExpr prog bound mask thenBranch
      let re <- eraseExpr prog bound mask elseBranch
      .ok (.ifElse rc rt re)
    | .neverRec _ scrut => eraseExpr prog bound mask scrut
    | .trapAbort reason _ => .ok (.trap (eraseTrapReason reason))
    | .ann t _ => eraseExpr prog bound mask t
    | .primBin op l r capArg =>
      match erasePrimBinOp op capArg with
      | none => .error (.eraseError "malformed primitive binary op")
      | some rOp => do
        let rl <- eraseExpr prog bound mask l
        let rr <- eraseExpr prog bound mask r
        .ok (.bin rOp rl rr)
    | .app fn arg =>
      have _hSpine : 2 * sumTermSize (collectAppSpine fn [arg]).2 + 1 <
          2 * termSize t := by
        have hb := collectAppSpine_bound fn [arg]
        subst hTerm
        simp only [sumTermSize, termSize] at hb |-
        omega
      let spine := collectAppSpine fn [arg]
      match spine.1 with
      | .defRef id =>
        match prog.defs[id]? with
        | none => .error (.invalidDef id)
        | some d =>
          if id < bound then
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
        if id < bound then
          if d.params.isEmpty then
            .ok (.call id [])
          else
            .error (.eraseError s!"missing arguments calling {d.name}")
        else
          .error (.eraseError s!"forward or recursive call to def {id}")
    | .space _ | .cap | .u64Ty | .unitTy | .boolTy | .neverTy | .capRef _
    | .pi _ _ _ _ | .lam _ | .sigma _ _ _ _ | .liftTy _ _ =>
      .error (.eraseError "non-runtime term in erased value position")
    | .pair m1 m2 a b =>
      if m1 != .zero && m2 != .zero then do
        let ra <- eraseExpr prog bound mask a
        let rb <- eraseExpr prog bound mask b
        .ok (.pair ra rb)
      else if m1 != .zero && m2 == .zero then
        eraseExpr prog bound mask a
      else if m1 == .zero && m2 != .zero then
        eraseExpr prog bound mask b
      else
        .ok .unit
    | .fst m1 m2 p =>
      if m1 == .zero then
        .error (.eraseError "projection of erased component")
      else if m2 == .zero then
        eraseExpr prog bound mask p
      else do
        let rp <- eraseExpr prog bound mask p
        .ok (.fst rp)
    | .snd m1 m2 p =>
      if m2 == .zero then
        .error (.eraseError "projection of erased component")
      else if m1 == .zero then
        eraseExpr prog bound mask p
      else do
        let rp <- eraseExpr prog bound mask p
        .ok (.snd rp)
    | .lift v => eraseExpr prog bound mask v
    | .lower v => eraseExpr prog bound mask v
  termination_by 2 * termSize t
  decreasing_by
    all_goals
      (try subst hTerm)
      (try dsimp [termSize, sumTermSize] at *)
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
  termination_by 2 * sumTermSize args + 1
  decreasing_by
    all_goals
      (try dsimp [sumTermSize] at *)
      omega
end

@[expose] public def eraseDef (prog : CProgram) (fid : Nat) (d : CDef) :
    Except CoreError RFunc := do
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
    else do
      let funcs <- eraseDefsAux prog 0 #[]
      .ok { funcs := funcs, mainId := prog.mainId }

end Fun.Core
