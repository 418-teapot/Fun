module

public import Fun.Core.NbE

namespace Fun.Core

public inductive CheckStage where
  | runtime
  | erased
  deriving Repr, DecidableEq

public instance : BEq CheckStage where
  beq
    | .runtime, .runtime => true
    | .erased, .erased => true
    | _, _ => false

public structure CheckEntry where
  mult  : Mult
  ty    : Val
  isCap : Bool
  deriving Repr

public structure CheckCtx where
  entries : List CheckEntry
  env     : List Val
  lvl     : Nat
  deriving Repr

@[expose] public def CheckCtx.empty : CheckCtx :=
  { entries := [], env := [], lvl := 0 }

@[expose] public def CheckCtx.push (ctx : CheckCtx) (mult : Mult) (ty : Val)
    (isCap : Bool) (v : Val) : CheckCtx :=
  { entries := { mult := mult, ty := ty, isCap := isCap } :: ctx.entries
    env := v :: ctx.env, lvl := ctx.lvl + 1 }

@[expose] public def CheckCtx.pushFresh (ctx : CheckCtx) (mult : Mult)
    (ty : Val) (isCap : Bool) : CheckCtx :=
  ctx.push mult ty isCap (.neu (.var ctx.lvl))

@[expose] public def buildDefPi (kind : PiKind) :
    List CParam -> Term -> Term
  | [], retTy => retTy
  | p :: ps, retTy => .pi kind p.mult p.ty (buildDefPi kind ps retTy)

mutual
  /-- Bidirectional Core TT type inference (`stage` tracks runtime vs erased,
      `allowCap` gates capability usage). -/
  @[expose] public def inferTerm (fuel : Nat) (prog : CProgram) (bound : Nat)
      (stage : CheckStage) (allowCap : Bool) (ctx : CheckCtx) (t : Term) :
      Except CoreError Val :=
    match hTerm : t with
    | .space lvl =>
      if stage != .erased then
        .error (.typeError "universe not allowed at runtime")
      else
        .ok (.space (lvl + 1))
    | .cap =>
      .error (.typeError "Cap is a sort, not a term")
    | .u64Ty =>
      if stage != .erased then
        .error (.typeError "u64 type not allowed at runtime")
      else
        .ok (.space 0)
    | .unitTy =>
      if stage != .erased then
        .error (.typeError "unit type not allowed at runtime")
      else
        .ok (.space 0)
    | .unitLit => .ok .unitTy
    | .unitRec motive scrut body => do
      let mSort <- inferTerm fuel prog bound .erased false
        (ctx.pushFresh .many .unitTy false) motive
      match mSort with
      | .space n =>
        if stage == .runtime && n != 0 then
          .error (.typeError "runtime unitRec motive must live in Type 0")
        else do
          checkTerm fuel prog bound stage allowCap ctx scrut .unitTy
          let bodyTy <- eval fuel prog (.unitLit :: ctx.env) motive
          checkTerm fuel prog bound stage allowCap ctx body bodyTy
          let scrutVal <- eval fuel prog ctx.env scrut
          eval fuel prog (scrutVal :: ctx.env) motive
      | _ => .error (.typeError "unitRec motive must be a type")
    | .boolTy =>
      if stage != .erased then
        .error (.typeError "bool type not allowed at runtime")
      else
        .ok (.space 0)
    | .boolLit _ => .ok .boolTy
    | .boolRec motive scrut thenBranch elseBranch => do
      let mSort <- inferTerm fuel prog bound .erased false
        (ctx.pushFresh .many .boolTy false) motive
      match mSort with
      | .space n =>
        if stage == .runtime && n != 0 then
          .error (.typeError "runtime boolRec motive must live in Type 0")
        else do
          checkTerm fuel prog bound stage allowCap ctx scrut .boolTy
          let scrutVal <- eval fuel prog ctx.env scrut
          let capMask := ctx.entries.map (fun e => e.isCap)
          let thenTy <- eval fuel prog (.boolLit true :: ctx.env) motive
          let thenPremise := boolPathPremise prog capMask scrut scrutVal false
          let thenCtx := ctx.pushFresh .zero thenPremise false
          checkTerm fuel prog bound stage allowCap thenCtx thenBranch thenTy
          let elseTy <- eval fuel prog (.boolLit false :: ctx.env) motive
          let elsePremise := boolPathPremise prog capMask scrut scrutVal true
          let elseCtx := ctx.pushFresh .zero elsePremise false
          checkTerm fuel prog bound stage allowCap elseCtx elseBranch elseTy
          eval fuel prog (scrutVal :: ctx.env) motive
      | _ => .error (.typeError "boolRec motive must be a type")
    | .neverTy =>
      if stage != .erased then
        .error (.typeError "never type not allowed at runtime")
      else
        .ok (.space 0)
    | .neverRec motive scrut => do
      let mSort <- inferTerm fuel prog bound .erased false
        (ctx.pushFresh .many .neverTy false) motive
      match mSort with
      | .space n =>
        if stage == .runtime && n != 0 then
          .error (.typeError "runtime neverRec motive must live in Type 0")
        else do
          checkTerm fuel prog bound stage allowCap ctx scrut .neverTy
          let scrutVal <- eval fuel prog ctx.env scrut
          eval fuel prog (scrutVal :: ctx.env) motive
      | _ => .error (.typeError "neverRec motive must be a type")
    | .trapAbort _ capArg =>
      if stage != .runtime || !allowCap then
        .error (.typeError "trapAbort not allowed in pure or erased position")
      else if !(0 < prog.caps.size) then
        .error (.invalidCap 0)
      else do
        checkTerm fuel prog bound .runtime true ctx capArg (.capRef 0)
        .ok .neverTy
    | .ann term ty => do
      let tySort <- inferTerm fuel prog bound .erased false ctx ty
      match tySort with
      | .space n =>
        if stage == .runtime && n != 0 then
          .error (.typeError "runtime annotation must have type in Type 0")
        else do
          let tyVal <- eval fuel prog ctx.env ty
          checkTerm fuel prog bound stage allowCap ctx term tyVal
          .ok tyVal
      | .cap =>
        if stage != .runtime || !allowCap then
          .error (.typeError "capability annotation not allowed here")
        else do
          let tyVal <- eval fuel prog ctx.env ty
          checkTerm fuel prog bound .runtime true ctx term tyVal
          .ok tyVal
      | .prop =>
        if stage != .erased then
          .error (.typeError "Prop annotation not allowed at runtime")
        else do
          let tyVal <- eval fuel prog ctx.env ty
          checkTerm fuel prog bound .erased false ctx term tyVal
          .ok tyVal
      | _ => .error (.typeError "annotation type must be a type or capability")
    | .capRef capId =>
      if stage != .erased then
        .error (.typeError "capability type not allowed at runtime")
      else if capId < prog.caps.size then
        .ok .cap
      else
        .error (.invalidCap capId)
    | .pi kind mult dom cod =>
      if stage != .erased then
        .error (.typeError "Pi type not allowed at runtime")
      else do
        let domSort <- inferTerm fuel prog bound .erased false ctx dom
        match domSort with
        | .space n => do
          let domVal <- eval fuel prog ctx.env dom
          let ctx' := ctx.pushFresh mult domVal false
          let codSort <- inferTerm fuel prog bound .erased false ctx' cod
          match kind, codSort with
          | .pure, .space m => .ok (.space (Nat.max n m))
          | .pure, .prop => .ok .prop
          | .cap, .space _ => .ok .cap
          | .cap, .cap => .ok .cap
          | _, _ => .error (.typeError "invalid Pi codomain sort")
        | .prop =>
          if mult != .zero then
            .error (.typeError "Prop Pi domain requires zero multiplicity")
          else do
            let domVal <- eval fuel prog ctx.env dom
            let ctx' := ctx.pushFresh .zero domVal false
            let codSort <- inferTerm fuel prog bound .erased false ctx' cod
            match kind, codSort with
            | .pure, .space m => .ok (.space m)
            | .pure, .prop => .ok .prop
            | .cap, .space _ | .cap, .cap => .ok .cap
            | _, _ => .error (.typeError "invalid Pi codomain sort")
        | .cap =>
          if kind != .cap || mult == .zero then
            let msg := "capability Pi requires cap kind and nonzero mult"
            .error (.typeError msg)
          else do
            let domVal <- eval fuel prog ctx.env dom
            let ctx' := ctx.pushFresh mult domVal true
            let codSort <- inferTerm fuel prog bound .erased false ctx' cod
            match codSort with
            | .space _ | .cap => .ok .cap
            | _ => .error (.typeError "invalid Pi codomain sort")
        | _ => .error (.typeError "Pi domain must be a type or capability")
    | .lam _ =>
      .error (.typeError "cannot infer type of lambda")
    | .app fn arg => do
      let fnTy <- inferTerm fuel prog bound stage allowCap ctx fn
      match fnTy with
      | .pi kind mult domVal codCl =>
        if kind == .cap && (stage != .runtime || !allowCap) then
          .error (.typeError "cannot apply capability function here")
        else do
          let argStage :=
            if mult == .zero then CheckStage.erased else stage
          let argAllowCap :=
            if mult == .zero then false else allowCap
          checkTerm fuel prog bound argStage argAllowCap ctx arg domVal
          let argVal <- eval fuel prog ctx.env arg
          applyClosure fuel prog codCl argVal
      | _ => .error .notAFunction
    | .var ix =>
      match ctx.entries[ix]? with
      | none => .error (.invalidVar ix)
      | some entry =>
        if stage == .runtime && entry.mult == .zero then
          .error (.typeError "erased variable used at runtime")
        else if entry.isCap && (stage == .erased || !allowCap) then
          .error (.typeError "capability variable not allowed here")
        else
          .ok entry.ty
    | .defRef id =>
      if id >= bound then
        .error (.typeError s!"forward or recursive reference to def {id}")
      else
        match prog.defs[id]? with
        | none => .error (.invalidDef id)
        | some d =>
          if d.piKind == .cap && (stage == .erased || !allowCap) then
            .error (.typeError "capability definition not allowed here")
          else
            eval fuel prog [] (buildDefPi d.piKind d.params d.retTy)
    | .letIn mult ty val body => do
      let ctx' <- checkLetHeader fuel prog bound stage allowCap ctx mult ty val
      inferTerm fuel prog bound stage allowCap ctx' body
    | .u64Lit _ => .ok .u64Ty
    | .primBin op left right capArg =>
      match op, capArg with
      | .wrappingAdd, none => do
        checkTerm fuel prog bound stage allowCap ctx left .u64Ty
        checkTerm fuel prog bound stage allowCap ctx right .u64Ty
        .ok .u64Ty
      | .eq, none | .ne, none | .lt, none | .le, none => do
        checkTerm fuel prog bound stage allowCap ctx left .u64Ty
        checkTerm fuel prog bound stage allowCap ctx right .u64Ty
        .ok .boolTy
      | .checkedAdd, some c | .checkedDiv, some c =>
        if stage != .runtime || !allowCap then
          .error (.typeError "capability primitive op not allowed here")
        else if !(0 < prog.caps.size) then
          .error (.invalidCap 0)
        else do
          checkTerm fuel prog bound .runtime true ctx left .u64Ty
          checkTerm fuel prog bound .runtime true ctx right .u64Ty
          checkTerm fuel prog bound .runtime true ctx c (.capRef 0)
          .ok .u64Ty
      | _, _ => .error (.typeError "malformed primitive binary op")
    | .sigma m1 m2 a b =>
      if stage != .erased then
        .error (.typeError "Sigma type not allowed at runtime")
      else do
        let aSort <- inferTerm fuel prog bound .erased false ctx a
        match aSort with
        | .space n => do
          let aVal <- eval fuel prog ctx.env a
          let ctx' := ctx.pushFresh m1 aVal false
          let bSort <- inferTerm fuel prog bound .erased false ctx' b
          match bSort with
          | .space m => .ok (.space (Nat.max n m))
          | .prop =>
            if m2 != .zero then
              let msg := "Sigma Prop component requires zero multiplicity"
              .error (.typeError msg)
            else
              .ok (.space n)
          | _ => .error (.typeError "invalid Sigma second component sort")
        | _ => .error (.typeError "Sigma first component must be a type")
    | .pair _ _ _ _ =>
      .error (.typeError "cannot infer type of pair")
    | .fst m1 m2 p => do
      let pTy <- inferTerm fuel prog bound stage allowCap ctx p
      match pTy with
      | .sigma m1' m2' fstTy _ =>
        if m1 != m1' || m2 != m2' then
          .error (.typeError "sigma multiplicity mismatch in fst")
        else if stage == .runtime && m1 == .zero then
          .error (.typeError "cannot project erased component at runtime")
        else
          .ok fstTy
      | _ => .error (.typeError "expected Sigma type in fst")
    | .snd m1 m2 p => do
      let pTy <- inferTerm fuel prog bound stage allowCap ctx p
      match pTy with
      | .sigma m1' m2' _ sndCl =>
        if m1 != m1' || m2 != m2' then
          .error (.typeError "sigma multiplicity mismatch in snd")
        else if stage == .runtime && m2 == .zero then
          .error (.typeError "cannot project erased component at runtime")
        else do
          let pVal <- eval fuel prog ctx.env p
          let pFst <- fstVal m1 m2 pVal
          applyClosure fuel prog sndCl pFst
      | _ => .error (.typeError "expected Sigma type in snd")
    | .liftTy delta ty =>
      if stage != .erased then
        .error (.typeError "Lift type not allowed at runtime")
      else do
        let tySort <- inferTerm fuel prog bound .erased false ctx ty
        match tySort with
        | .space n => .ok (.space (n + delta))
        | _ => .error (.typeError "Lift argument must be a type")
    | .lift _ =>
      .error (.typeError "cannot infer type of lift")
    | .lower v => do
      let vTy <- inferTerm fuel prog bound stage allowCap ctx v
      match vTy with
      | .liftTy _ innerTy => .ok innerTy
      | _ => .error (.typeError "expected Lift type in lower")
    | .prop =>
      if stage != .erased then
        .error (.typeError "Prop not allowed at runtime")
      else
        .ok (.space 1)
    | .isTrue c =>
      if stage != .erased then
        .error (.typeError "isTrue not allowed at runtime")
      else do
        checkTerm fuel prog bound .erased false ctx c .boolTy
        .ok .prop
    | .trueIntro =>
      if stage != .erased then
        .error (.typeError "trueIntro not allowed at runtime")
      else
        .ok (.isTrue (.boolLit true))
    | .divUnchecked l r p => do
      checkTerm fuel prog bound stage allowCap ctx l .u64Ty
      checkTerm fuel prog bound stage allowCap ctx r .u64Ty
      let rVal <- eval fuel prog ctx.env r
      checkTerm fuel prog bound .erased false ctx p (.isTrue (neZeroVal rVal))
      .ok .u64Ty
  termination_by (termSize t, (0 : Nat))
  decreasing_by
    all_goals
      (try subst hTerm)
      (try dsimp [termSize, optTermSize] at *)
      first
        | exact Prod.Lex.right _ (by omega)
        | exact Prod.Lex.left _ _ (by omega)

  @[expose] public def checkLetHeader (fuel : Nat) (prog : CProgram)
      (bound : Nat) (stage : CheckStage) (allowCap : Bool) (ctx : CheckCtx)
      (mult : Mult) (ty val : Term) : Except CoreError CheckCtx := do
    have _hTy : 0 < termSize ty := termSize_pos ty
    have _hVal : 0 < termSize val := termSize_pos val
    let tySort <- inferTerm fuel prog bound .erased false ctx ty
    match tySort with
    | .space n =>
      if stage == .runtime && mult != .zero && n != 0 then
        .error (.typeError "runtime let binding must have type in Type 0")
      else do
        let tyVal <- eval fuel prog ctx.env ty
        let valStage :=
          if mult == .zero then CheckStage.erased else stage
        let valAllowCap :=
          if mult == .zero then false else allowCap
        checkTerm fuel prog bound valStage valAllowCap ctx val tyVal
        let valSem <- eval fuel prog ctx.env val
        .ok (ctx.push mult tyVal false valSem)
    | .cap =>
      if stage != .runtime || !allowCap || mult == .zero then
        .error (.typeError "capability let binding not allowed here")
      else do
        let tyVal <- eval fuel prog ctx.env ty
        checkTerm fuel prog bound .runtime true ctx val tyVal
        let valSem <- eval fuel prog ctx.env val
        .ok (ctx.push mult tyVal true valSem)
    | .prop =>
      if mult != .zero then
        .error (.typeError "Prop let binding requires zero multiplicity")
      else do
        let tyVal <- eval fuel prog ctx.env ty
        checkTerm fuel prog bound .erased false ctx val tyVal
        let valSem <- eval fuel prog ctx.env val
        .ok (ctx.push .zero tyVal false valSem)
    | _ => .error (.typeError "let binding type must be a type or capability")
  termination_by (termSize ty + termSize val, (2 : Nat))
  decreasing_by
    all_goals
      first
        | exact Prod.Lex.right _ (by omega)
        | exact Prod.Lex.left _ _ (by omega)

  @[expose] public def checkTerm (fuel : Nat) (prog : CProgram) (bound : Nat)
      (stage : CheckStage) (allowCap : Bool) (ctx : CheckCtx) (t : Term)
      (expected : Val) : Except CoreError Unit :=
    match _hTerm : t with
    | .lam body =>
      match expected with
      | .pi kind mult domVal codCl =>
        if kind == .cap && (stage == .erased || !allowCap) then
          .error (.typeError "capability lambda not allowed here")
        else do
          let codTy <- applyClosure fuel prog codCl (.neu (.var ctx.lvl))
          let isCapDom := match domVal with
            | .capRef _ | .pi .cap _ _ _ => true
            | _ => false
          let bodyAllowCap :=
            if stage == .erased then false
            else kind == .cap && allowCap
          checkTerm fuel prog bound stage bodyAllowCap
            (ctx.pushFresh mult domVal isCapDom) body codTy
      | _ => .error (.typeError "expected Pi type for lambda")
    | .letIn mult ty val body => do
      let ctx' <- checkLetHeader fuel prog bound stage allowCap ctx mult ty val
      checkTerm fuel prog bound stage allowCap ctx' body expected
    | .pair m1 m2 a b =>
      match expected with
      | .sigma m1' m2' fstTy sndCl =>
        if m1 != m1' || m2 != m2' then
          .error (.typeError "sigma multiplicity mismatch in pair")
        else do
          let aStage := if m1 == .zero then CheckStage.erased else stage
          let aAllowCap := if m1 == .zero then false else allowCap
          checkTerm fuel prog bound aStage aAllowCap ctx a fstTy
          let aVal <- eval fuel prog ctx.env a
          let sndTy <- applyClosure fuel prog sndCl aVal
          let bStage := if m2 == .zero then CheckStage.erased else stage
          let bAllowCap := if m2 == .zero then false else allowCap
          checkTerm fuel prog bound bStage bAllowCap ctx b sndTy
      | _ => .error (.typeError "expected Sigma type for pair")
    | .lift v =>
      match expected with
      | .liftTy _ innerTy =>
        checkTerm fuel prog bound stage allowCap ctx v innerTy
      | _ => .error (.typeError "expected Lift type for lift")
    | _ => do
      let actual <- inferTerm fuel prog bound stage allowCap ctx t
      let ok <- conv fuel prog ctx.lvl (.space 0) expected actual
      if ok then .ok ()
      else .error (.typeError "type mismatch")
  termination_by (termSize t, (1 : Nat))
  decreasing_by
    all_goals
      (try subst _hTerm)
      (try dsimp [termSize] at *)
      first
        | exact Prod.Lex.right _ (by omega)
        | exact Prod.Lex.left _ _ (by omega)
end

@[expose] public def checkParams (fuel : Nat) (prog : CProgram)
    (bound : Nat) (kind : PiKind) (ctx : CheckCtx) :
    List CParam -> Except CoreError CheckCtx
  | [] => .ok ctx
  | p :: ps => do
    let sort <- inferTerm fuel prog bound .erased false ctx p.ty
    match sort with
    | .space n =>
      if p.mult != .zero && n != 0 then
        .error (.typeError "runtime parameter must have type in Type 0")
      else do
        let tyVal <- eval fuel prog ctx.env p.ty
        checkParams fuel prog bound kind (ctx.pushFresh p.mult tyVal false) ps
    | .cap =>
      if kind != .cap || p.mult == .zero then
        let msg := "capability parameter requires cap def and nonzero mult"
        .error (.typeError msg)
      else do
        let tyVal <- eval fuel prog ctx.env p.ty
        checkParams fuel prog bound kind (ctx.pushFresh p.mult tyVal true) ps
    | .prop =>
      if p.mult != .zero then
        .error (.typeError "Prop parameter requires zero multiplicity")
      else do
        let tyVal <- eval fuel prog ctx.env p.ty
        checkParams fuel prog bound kind (ctx.pushFresh .zero tyVal false) ps
    | _ => .error (.typeError "parameter type must be a type or capability")

@[expose] public def checkDef (fuel : Nat) (prog : CProgram) (idx : Nat)
    (d : CDef) : Except CoreError Unit := do
  if d.unfold && d.piKind == .cap then
    .error (.typeError "unfold definition cannot require capability")
  else do
    let ctx <- checkParams fuel prog idx d.piKind CheckCtx.empty d.params
    let retSort <- inferTerm fuel prog idx .erased false ctx d.retTy
    match retSort with
    | .space 0 => do
      let retVal <- eval fuel prog ctx.env d.retTy
      if idx == prog.mainId then do
        let isU64 <- conv fuel prog ctx.lvl (.space 0) retVal .u64Ty
        if !isU64 then
          .error (.typeError "main return type must be u64")
      checkTerm fuel prog idx .runtime (d.piKind == .cap) ctx d.body retVal
    | _ => .error (.typeError "return type must be in Type 0")

@[expose] public def checkDefsAux (fuel : Nat) (prog : CProgram)
    (idx : Nat) : Except CoreError Unit :=
  if h : idx < prog.defs.size then do
    checkDef fuel prog idx prog.defs[idx]
    checkDefsAux fuel prog (idx + 1)
  else
    .ok ()
termination_by prog.defs.size - idx

/-- Independent Core TT kernel type checker run before erasure. -/
@[expose] public def checkProgram (fuel : Nat) (prog : CProgram) :
    Except CoreError Unit := do
  match prog.defs[prog.mainId]? with
  | none => .error (.invalidDef prog.mainId)
  | some mainDef => do
    let mainMask <- buildParamMask prog.caps mainDef.params
    if mainMask.any id then
      .error (.typeError "main must have 0 runtime parameters")
    else if mainDef.params.any (fun p => p.mult == .zero) then
      .error (.typeError "main cannot have erased parameters")
    else
      checkDefsAux fuel prog 0

end Fun.Core
