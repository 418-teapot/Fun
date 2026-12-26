module

public import Fun.Core.Lia

namespace Fun.Core

open Fun.Common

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

@[expose] public def CheckCtx.tyEnv (ctx : CheckCtx) : List Val :=
  ctx.entries.map (fun e => e.ty)

@[expose] public def valSortIsSpace0 (fuel : Nat) (prog : CProgram)
    (tyEnv : List Val) (v : Val) : Except CoreError Bool :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel + 1 =>
    match v with
    | .intTy _ | .unitTy | .boolTy | .neverTy
    | .tupleTy _ _ _ | .refineTy _ _ => .ok true
    | .liftTy d t =>
      if d == 0 then valSortIsSpace0 fuel prog tyEnv t else .ok false
    | .pi .pure _ dom codCl => do
      let domIsProp <- isPropVal fuel prog tyEnv dom
      let domOk <-
        if domIsProp then .ok true else valSortIsSpace0 fuel prog tyEnv dom
      if !domOk then .ok false
      else do
        let cod <- applyClosure fuel prog codCl (.neu (.var tyEnv.length))
        valSortIsSpace0 fuel prog (dom :: tyEnv) cod
    | .neu (.baseOf _) => .ok true
    | .neu n => do
      match <- neutralType fuel prog tyEnv n with
      | some (.space 0) => .ok true
      | _ => .ok false
    | _ => .ok false
termination_by fuel

@[expose] public def isValidMotiveSort (stage : CheckStage) : Val -> Bool
  | .space 0 => true
  | .space _ => stage == .erased
  | .prop => stage == .erased
  | _ => false

public structure SelfRecInfo where
  defId         : Nat
  params        : List CParam
  retTy         : Term
  measureTy     : IntType
  measureTerm   : Term
  curMeasureVal : Val
  deriving Repr

mutual
  /-- Bidirectional Core TT type inference (`stage` tracks runtime vs erased,
      `allowCap` gates capability usage). -/
  @[expose] public def inferTerm (fuel : Nat) (prog : CProgram) (bound : Nat)
      (selfRec : Option SelfRecInfo) (stage : CheckStage) (allowCap : Bool)
      (ctx : CheckCtx) (t : Term) : Except CoreError Val :=
    match hTerm : t with
    | .space lvl =>
      if stage != .erased then
        .error (.typeError "universe not allowed at runtime")
      else
        .ok (.space (lvl + 1))
    | .cap =>
      .error (.typeError "Cap is a sort, not a term")
    | .intTy _ =>
      if stage != .erased then
        .error (.typeError "int type not allowed at runtime")
      else
        .ok (.space 0)
    | .unitTy =>
      if stage != .erased then
        .error (.typeError "unit type not allowed at runtime")
      else
        .ok (.space 0)
    | .unitLit => .ok .unitTy
    | .unitRec motive scrut body => do
      let mSort <- inferTerm fuel prog bound selfRec .erased false
        (ctx.pushFresh .many .unitTy false) motive
      match mSort with
      | .space n =>
        if stage == .runtime && n != 0 then
          .error (.typeError "runtime unitRec motive must live in Type 0")
        else do
          checkTerm fuel prog bound selfRec stage allowCap ctx scrut .unitTy
          let bodyTy <- eval fuel prog (.unitLit :: ctx.env) motive
          checkTerm fuel prog bound selfRec stage allowCap ctx body bodyTy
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
      let mSort <- inferTerm fuel prog bound selfRec .erased false
        (ctx.pushFresh .many .boolTy false) motive
      if !isValidMotiveSort stage mSort then
        .error (.typeError "invalid boolRec motive sort")
      else do
        checkTerm fuel prog bound selfRec stage allowCap ctx scrut .boolTy
        let scrutVal <- eval fuel prog ctx.env scrut
        let capMask := ctx.entries.map (fun e => e.isCap)
        let thenTy <- eval fuel prog (.boolLit true :: ctx.env) motive
        let thenPremise := boolPathPremise prog capMask scrut scrutVal false
        let thenCtx := ctx.pushFresh .zero thenPremise false
        checkTerm fuel prog bound selfRec stage allowCap thenCtx
          thenBranch thenTy
        let elseTy <- eval fuel prog (.boolLit false :: ctx.env) motive
        let elsePremise := boolPathPremise prog capMask scrut scrutVal true
        let elseCtx := ctx.pushFresh .zero elsePremise false
        checkTerm fuel prog bound selfRec stage allowCap elseCtx
          elseBranch elseTy
        eval fuel prog (scrutVal :: ctx.env) motive
    | .neverTy =>
      if stage != .erased then
        .error (.typeError "never type not allowed at runtime")
      else
        .ok (.space 0)
    | .neverRec motive scrut => do
      let mSort <- inferTerm fuel prog bound selfRec .erased false
        (ctx.pushFresh .many .neverTy false) motive
      if !isValidMotiveSort stage mSort then
        .error (.typeError "invalid neverRec motive sort")
      else do
        checkTerm fuel prog bound selfRec stage allowCap ctx scrut .neverTy
        let scrutVal <- eval fuel prog ctx.env scrut
        eval fuel prog (scrutVal :: ctx.env) motive
    | .trapAbort _ capArg =>
      if stage != .runtime || !allowCap then
        .error (.typeError "trapAbort not allowed in pure or erased position")
      else if !(0 < prog.caps.size) then
        .error (.invalidCap 0)
      else do
        checkTerm fuel prog bound selfRec .runtime true ctx capArg (.capRef 0)
        .ok .neverTy
    | .ann term ty => do
      let tySort <- inferTerm fuel prog bound selfRec .erased false ctx ty
      match tySort with
      | .space n =>
        if stage == .runtime && n != 0 then
          .error (.typeError "runtime annotation must have type in Type 0")
        else do
          let tyVal <- eval fuel prog ctx.env ty
          checkTerm fuel prog bound selfRec stage allowCap ctx term tyVal
          .ok tyVal
      | .cap =>
        if stage != .runtime || !allowCap then
          .error (.typeError "capability annotation not allowed here")
        else do
          let tyVal <- eval fuel prog ctx.env ty
          checkTerm fuel prog bound selfRec .runtime true ctx term tyVal
          .ok tyVal
      | .prop =>
        if stage != .erased then
          .error (.typeError "Prop annotation not allowed at runtime")
        else do
          let tyVal <- eval fuel prog ctx.env ty
          checkTerm fuel prog bound selfRec .erased false ctx term tyVal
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
        let domSort <- inferTerm fuel prog bound selfRec .erased false ctx dom
        match domSort with
        | .space n => do
          let domVal <- eval fuel prog ctx.env dom
          let ctx' := ctx.pushFresh mult domVal false
          let codSort <- inferTerm fuel prog bound selfRec .erased false
            ctx' cod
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
            let codSort <- inferTerm fuel prog bound selfRec .erased false
              ctx' cod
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
            let codSort <- inferTerm fuel prog bound selfRec .erased false
              ctx' cod
            match codSort with
            | .space _ | .cap => .ok .cap
            | _ => .error (.typeError "invalid Pi codomain sort")
        | _ => .error (.typeError "Pi domain must be a type or capability")
    | .lam _ =>
      .error (.typeError "cannot infer type of lambda")
    | .app fn arg => do
      let fnTy <- inferTerm fuel prog bound selfRec stage allowCap ctx fn
      match fnTy with
      | .pi kind mult domVal codCl =>
        if kind == .cap && (stage != .runtime || !allowCap) then
          .error (.typeError "cannot apply capability function here")
        else do
          let argStage :=
            if mult == .zero then CheckStage.erased else stage
          let argAllowCap :=
            if mult == .zero then false else allowCap
          checkTerm fuel prog bound selfRec argStage argAllowCap ctx arg domVal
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
          else if d.retTy == .space 0 && stage != .erased then
            .error (.typeError "type-level definition not allowed at runtime")
          else
            eval fuel prog [] (buildDefPi d.piKind d.params d.retTy)
    | .letIn mult ty val body => do
      let ctx' <- checkLetHeader fuel prog bound selfRec stage allowCap ctx
        mult ty val
      inferTerm fuel prog bound selfRec stage allowCap ctx' body
    | .intLit v => .ok (.intTy v.ty)
    | .primBin op ty left right => do
      checkTerm fuel prog bound selfRec stage allowCap ctx left (.intTy ty)
      checkTerm fuel prog bound selfRec stage allowCap ctx right (.intTy ty)
      match op with
      | .wrappingAdd | .wrappingSub | .wrappingMul => .ok (.intTy ty)
      | .eq | .ne | .lt | .le => .ok .boolTy
    | .tupleTy fs =>
      if stage != .erased then
        .error (.typeError "tuple type not allowed at runtime")
      else if fs.length < 2 then
        .error (.typeError "tuple type requires at least 2 fields")
      else do
        checkTupleFields fuel prog bound selfRec ctx fs
        .ok (.space 0)
    | .tupleLit _ =>
      .error (.typeError "cannot infer type of tuple literal")
    | .tupleProj ix arity tuple => do
      let tTy <- inferTerm fuel prog bound selfRec stage allowCap ctx tuple
      let bTy <- baseOfVal tTy
      match bTy with
      | .tupleTy _ env fields =>
        if fields.length != arity || arity < 2 || ix >= arity then
          .error (.typeError "invalid tuple projection index or arity")
        else do
          let tVal <- eval fuel prog ctx.env tuple
          let fieldTy <- evalTupleFieldType fuel prog env fields 0 ix arity
            (unrefineVal tVal)
          baseOfVal fieldTy
      | _ => .error (.typeError "expected tuple type in tupleProj")
    | .refineTy ty pred =>
      if stage != .erased then
        .error (.typeError "refinement type not allowed at runtime")
      else do
        let tySort <- inferTerm fuel prog bound selfRec .erased false ctx ty
        match tySort with
        | .space 0 => do
          let tyVal <- eval fuel prog ctx.env ty
          let predSort <- inferTerm fuel prog bound selfRec .erased false
            (ctx.pushFresh .many tyVal false) pred
          match predSort with
          | .prop => .ok (.space 0)
          | _ => .error (.typeError "refinement predicate must be a Prop")
        | _ => .error (.typeError "refinement base must live in Type 0")
    | .baseOf ty =>
      if stage != .erased then
        .error (.typeError "baseOf not allowed at runtime")
      else do
        let tySort <- inferTerm fuel prog bound selfRec .erased false ctx ty
        match tySort with
        | .space 0 => .ok (.space 0)
        | _ => .error (.typeError "baseOf argument must live in Type 0")
    | .refineMk _ _ =>
      .error (.typeError "cannot infer type of refineMk")
    | .unrefine term => do
      let tTy <- inferTerm fuel prog bound selfRec stage allowCap ctx term
      let isS0 <- valSortIsSpace0 fuel prog ctx.tyEnv tTy
      if !isS0 then
        .error (.typeError "unrefine requires value of Type 0")
      else
        baseOfVal tTy
    | .proofOf term =>
      if stage != .erased then
        .error (.typeError "proofOf not allowed at runtime")
      else do
        let tTy <- inferTerm fuel prog bound selfRec .erased false ctx term
        let isS0 <- valSortIsSpace0 fuel prog ctx.tyEnv tTy
        if !isS0 then
          .error (.typeError "proofOf requires value of Type 0")
        else do
          let tVal <- eval fuel prog ctx.env term
          predOfVal fuel prog tTy (unrefineVal tVal)
    | .liftTy delta ty =>
      if stage != .erased then
        .error (.typeError "Lift type not allowed at runtime")
      else do
        let tySort <- inferTerm fuel prog bound selfRec .erased false ctx ty
        match tySort with
        | .space n => .ok (.space (n + delta))
        | _ => .error (.typeError "Lift argument must be a type")
    | .lift _ =>
      .error (.typeError "cannot infer type of lift")
    | .lower v => do
      let vTy <- inferTerm fuel prog bound selfRec stage allowCap ctx v
      match vTy with
      | .liftTy _ innerTy => .ok innerTy
      | _ => .error (.typeError "expected Lift type in lower")
    | .prop =>
      if stage != .erased then
        .error (.typeError "Prop not allowed at runtime")
      else
        .ok (.space 1)
    | .propTrue =>
      if stage != .erased then
        .error (.typeError "propTrue not allowed at runtime")
      else
        .ok .prop
    | .propAnd left right =>
      if stage != .erased then
        .error (.typeError "propAnd not allowed at runtime")
      else do
        let lSort <- inferTerm fuel prog bound selfRec .erased false ctx left
        match lSort with
        | .prop => do
          let lVal <- eval fuel prog ctx.env left
          let rSort <- inferTerm fuel prog bound selfRec .erased false
            (ctx.pushFresh .zero lVal false) right
          match rSort with
          | .prop => .ok .prop
          | _ => .error (.typeError "propAnd right branch must be a Prop")
        | _ => .error (.typeError "propAnd left branch must be a Prop")
    | .predOf ty val =>
      if stage != .erased then
        .error (.typeError "predOf not allowed at runtime")
      else do
        let tySort <- inferTerm fuel prog bound selfRec .erased false ctx ty
        match tySort with
        | .space 0 => do
          let tyVal <- eval fuel prog ctx.env ty
          let bTy <- baseOfVal tyVal
          checkTerm fuel prog bound selfRec .erased false ctx val bTy
          .ok .prop
        | _ => .error (.typeError "predOf type argument must live in Type 0")
    | .propAndIntro _ _ =>
      .error (.typeError "cannot infer type of propAndIntro")
    | .propWeaken proof target =>
      if stage != .erased then
        .error (.typeError "propWeaken not allowed at runtime")
      else do
        let pTy <- inferTerm fuel prog bound selfRec .erased false ctx proof
        let pIsProp <- isPropVal fuel prog ctx.tyEnv pTy
        if !pIsProp then
          .error (.typeError "propWeaken proof must have a Prop type")
        else do
          let tSort <- inferTerm fuel prog bound selfRec .erased false ctx
            target
          match tSort with
          | .prop => do
            let tVal <- eval fuel prog ctx.env target
            let ok <- clauseSubset fuel prog ctx.tyEnv pTy tVal
            if ok then .ok tVal
            else .error (.typeError "propWeaken target not entailed by proof")
          | _ => .error (.typeError "propWeaken target must be a Prop")
    | .liaProof ty proof target cert =>
      if stage != .erased then
        .error (.typeError "liaProof not allowed at runtime")
      else do
        let pTy <- inferTerm fuel prog bound selfRec .erased false ctx proof
        let pIsProp <- isPropVal fuel prog ctx.tyEnv pTy
        if !pIsProp then
          .error (.typeError "liaProof proof must have a Prop type")
        else do
          let tSort <- inferTerm fuel prog bound selfRec .erased false ctx
            target
          match tSort with
          | .prop => do
            let tVal <- eval fuel prog ctx.env target
            let ok <- liaCheck fuel prog ctx.tyEnv ty pTy tVal cert
            if ok then .ok tVal
            else .error (.typeError "liaProof target not proved by certificate")
          | _ => .error (.typeError "liaProof target must be a Prop")
    | .intEqSubst ty motive lhs rhs eqProof body =>
      if stage != .erased then
        .error (.typeError "intEqSubst not allowed at runtime")
      else do
        let mSort <- inferTerm fuel prog bound selfRec .erased false
          (ctx.pushFresh .many (.intTy ty) false) motive
        match mSort with
        | .prop => do
          checkTerm fuel prog bound selfRec .erased false ctx lhs (.intTy ty)
          let lhsVal <- eval fuel prog ctx.env lhs
          checkTerm fuel prog bound selfRec .erased false ctx rhs (.intTy ty)
          let rhsVal <- eval fuel prog ctx.env rhs
          let eqCond := evalPrimBin .eq ty lhsVal rhsVal
          checkTerm fuel prog bound selfRec .erased false ctx eqProof
            (.isTrue eqCond)
          let motiveLhs <- eval fuel prog (lhsVal :: ctx.env) motive
          checkTerm fuel prog bound selfRec .erased false ctx body motiveLhs
          eval fuel prog (rhsVal :: ctx.env) motive
        | _ => .error (.typeError "intEqSubst motive must be a Prop")
    | .isTrue c =>
      if stage != .erased then
        .error (.typeError "isTrue not allowed at runtime")
      else do
        checkTerm fuel prog bound selfRec .erased false ctx c .boolTy
        .ok .prop
    | .trueIntro =>
      if stage != .erased then
        .error (.typeError "trueIntro not allowed at runtime")
      else
        .ok (.isTrue (.boolLit true))
    | .falseElim p =>
      if stage != .erased then
        .error (.typeError "falseElim not allowed at runtime")
      else do
        checkTerm fuel prog bound selfRec .erased false ctx p
          (.isTrue (.boolLit false))
        .ok .neverTy
    | .divUnchecked _ ty l r nzProof noOvProof => do
      checkTerm fuel prog bound selfRec stage allowCap ctx l (.intTy ty)
      checkTerm fuel prog bound selfRec stage allowCap ctx r (.intTy ty)
      let lVal <- eval fuel prog ctx.env l
      let rVal <- eval fuel prog ctx.env r
      checkTerm fuel prog bound selfRec .erased false ctx nzProof
        (.isTrue (neZeroVal ty rVal))
      checkTerm fuel prog bound selfRec .erased false ctx noOvProof
        (.isTrue (divNoOvVal ty lVal rVal))
      .ok (.intTy ty)
    | .recCall defId args decProof =>
      match selfRec with
      | none =>
        .error (.typeError "recCall not allowed outside recursive definition")
      | some info =>
        if defId != info.defId then
          .error (.typeError "recCall target does not match current definition")
        else do
          let argEnv <- checkRecArgs fuel prog bound selfRec stage ctx []
            info.params args
          let nextMeasureVal <- eval fuel prog argEnv info.measureTerm
          let ltCond := evalPrimBin .lt info.measureTy
            nextMeasureVal info.curMeasureVal
          checkTerm fuel prog bound selfRec .erased false ctx decProof
            (.isTrue ltCond)
          eval fuel prog argEnv info.retTy
  termination_by (termSize t, (0 : Nat))
  decreasing_by
    all_goals
      (try subst hTerm)
      (try dsimp [termSize, termListSize] at *)
      first
        | exact Prod.Lex.right _ (by omega)
        | exact Prod.Lex.left _ _ (by omega)

  @[expose] public def checkTupleFields (fuel : Nat) (prog : CProgram)
      (bound : Nat) (selfRec : Option SelfRecInfo) (ctx : CheckCtx)
      (fs : List Term) : Except CoreError Unit :=
    match fs with
    | [] => .ok ()
    | f :: rest => do
      have _hF : 0 < termSize f := termSize_pos f
      let fSort <- inferTerm fuel prog bound selfRec .erased false ctx f
      match fSort with
      | .space 0 => do
        let fVal <- eval fuel prog ctx.env f
        let baseF <- baseOfVal fVal
        checkTupleFields fuel prog bound selfRec
          (ctx.pushFresh .many baseF false) rest
      | _ => .error (.typeError "tuple field must live in Type 0")
  termination_by (termListSize fs, (3 : Nat))
  decreasing_by
    all_goals
      (try dsimp [termListSize] at *)
      first
        | exact Prod.Lex.left _ _ (by omega)
        | exact Prod.Lex.right _ (by omega)
        | (cases hRest : termListSize rest with
          | zero => exact Prod.Lex.right _ (by omega)
          | succ _ => exact Prod.Lex.left _ _ (by omega))

  @[expose] public def checkTupleElems (fuel : Nat) (prog : CProgram)
      (bound : Nat) (selfRec : Option SelfRecInfo) (stage : CheckStage)
      (allowCap : Bool) (ctx : CheckCtx) (env : List Val)
      (fields es : List Term) : Except CoreError (List Val) :=
    match fields, es with
    | [], [] => .ok []
    | f :: fRest, e :: eRest => do
      have _hE : 0 < termSize e := termSize_pos e
      let fTy <- eval fuel prog env f
      let baseF <- baseOfVal fTy
      checkTerm fuel prog bound selfRec stage allowCap ctx e baseF
      let eVal <- eval fuel prog ctx.env e
      let env' := unrefineVal eVal :: env
      let restVals <- checkTupleElems fuel prog bound selfRec stage allowCap
        ctx env' fRest eRest
      .ok (eVal :: restVals)
    | _, _ => .error (.typeError "tuple arity mismatch")
  termination_by (termListSize es, (3 : Nat))
  decreasing_by
    all_goals
      (try dsimp [termListSize] at *)
      first
        | exact Prod.Lex.left _ _ (by omega)
        | exact Prod.Lex.right _ (by omega)
        | (cases hRest : termListSize eRest with
          | zero => exact Prod.Lex.right _ (by omega)
          | succ _ => exact Prod.Lex.left _ _ (by omega))

  @[expose] public def checkRecArgs (fuel : Nat) (prog : CProgram)
      (bound : Nat) (selfRec : Option SelfRecInfo) (stage : CheckStage)
      (ctx : CheckCtx) (argEnv : List Val) (params : List CParam)
      (args : List Term) : Except CoreError (List Val) :=
    match params, args with
    | [], [] => .ok argEnv
    | p :: ps, a :: as => do
      have _hA : 0 < termSize a := termSize_pos a
      let pTy <- eval fuel prog argEnv p.ty
      let argStage := if p.mult == .zero then CheckStage.erased else stage
      checkTerm fuel prog bound selfRec argStage false ctx a pTy
      let argVal <- eval fuel prog ctx.env a
      checkRecArgs fuel prog bound selfRec stage ctx (argVal :: argEnv) ps as
    | _, _ => .error (.typeError "recCall arity mismatch")
  termination_by (termListSize args, (3 : Nat))
  decreasing_by
    all_goals
      (try dsimp [termListSize] at *)
      first
        | exact Prod.Lex.left _ _ (by omega)
        | exact Prod.Lex.right _ (by omega)
        | (cases hRest : termListSize as with
          | zero => exact Prod.Lex.right _ (by omega)
          | succ _ => exact Prod.Lex.left _ _ (by omega))

  @[expose] public def checkLetHeader (fuel : Nat) (prog : CProgram)
      (bound : Nat) (selfRec : Option SelfRecInfo) (stage : CheckStage)
      (allowCap : Bool) (ctx : CheckCtx) (mult : Mult) (ty val : Term) :
      Except CoreError CheckCtx := do
    have _hTy : 0 < termSize ty := termSize_pos ty
    have _hVal : 0 < termSize val := termSize_pos val
    let tySort <- inferTerm fuel prog bound selfRec .erased false ctx ty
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
        checkTerm fuel prog bound selfRec valStage valAllowCap ctx val tyVal
        let valSem <- eval fuel prog ctx.env val
        .ok (ctx.push mult tyVal false valSem)
    | .cap =>
      if stage != .runtime || !allowCap || mult == .zero then
        .error (.typeError "capability let binding not allowed here")
      else do
        let tyVal <- eval fuel prog ctx.env ty
        checkTerm fuel prog bound selfRec .runtime true ctx val tyVal
        let valSem <- eval fuel prog ctx.env val
        .ok (ctx.push mult tyVal true valSem)
    | .prop =>
      if mult != .zero then
        .error (.typeError "Prop let binding requires zero multiplicity")
      else do
        let tyVal <- eval fuel prog ctx.env ty
        checkTerm fuel prog bound selfRec .erased false ctx val tyVal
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
      (selfRec : Option SelfRecInfo) (stage : CheckStage) (allowCap : Bool)
      (ctx : CheckCtx) (t : Term) (expected : Val) :
      Except CoreError Unit :=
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
          checkTerm fuel prog bound selfRec stage bodyAllowCap
            (ctx.pushFresh mult domVal isCapDom) body codTy
      | _ => .error (.typeError "expected Pi type for lambda")
    | .letIn mult ty val body => do
      let ctx' <- checkLetHeader fuel prog bound selfRec stage allowCap ctx
        mult ty val
      checkTerm fuel prog bound selfRec stage allowCap ctx' body expected
    | .tupleLit es => do
      if es.length < 2 then
        .error (.typeError "tuple literal requires at least 2 elements")
      else do
        let isS0 <- valSortIsSpace0 fuel prog ctx.tyEnv expected
        if !isS0 then
          .error (.typeError "expected Type 0 tuple type for tuple literal")
        else do
          let bExp <- baseOfVal expected
          match bExp with
          | .tupleTy _ env fields =>
            if fields.length != es.length then
              .error (.typeError "tuple literal arity mismatch")
            else do
              let elemVals <- checkTupleElems fuel prog bound selfRec stage
                allowCap ctx env fields es
              let predTarget <-
                predOfVal fuel prog expected (.tupleLit elemVals)
              let ok <- clauseSubset fuel prog ctx.tyEnv .propTrue predTarget
              if ok then .ok ()
              else
                .error (.typeError "tuple literal fails refinement predicate")
          | _ => .error (.typeError "expected tuple type for tuple literal")
    | .refineMk val proof => do
      let isS0 <- valSortIsSpace0 fuel prog ctx.tyEnv expected
      if !isS0 then
        .error (.typeError "expected Type 0 type for refineMk")
      else do
        let baseExp <- baseOfVal expected
        checkTerm fuel prog bound selfRec stage allowCap ctx val baseExp
        let vVal <- eval fuel prog ctx.env val
        let predExp <- predOfVal fuel prog expected (unrefineVal vVal)
        checkTerm fuel prog bound selfRec .erased false ctx proof predExp
    | .propAndIntro l r =>
      if stage != .erased then
        .error (.typeError "propAndIntro not allowed at runtime")
      else
        match expected with
        | .propAnd p qCl => do
          checkTerm fuel prog bound selfRec .erased false ctx l p
          let lVal <- eval fuel prog ctx.env l
          let qTy <- applyClosure fuel prog qCl lVal
          checkTerm fuel prog bound selfRec .erased false ctx r qTy
        | _ => .error (.typeError "expected propAnd type for propAndIntro")
    | .lift v =>
      match expected with
      | .liftTy _ innerTy =>
        checkTerm fuel prog bound selfRec stage allowCap ctx v innerTy
      | _ => .error (.typeError "expected Lift type for lift")
    | _ => do
      let actual <- inferTerm fuel prog bound selfRec stage allowCap ctx t
      let ok <- conv fuel prog ctx.tyEnv (.space 0) expected actual
      if ok then .ok ()
      else .error (.typeError "type mismatch")
  termination_by (termSize t, (1 : Nat))
  decreasing_by
    all_goals
      (try subst _hTerm)
      (try dsimp [termSize, termListSize] at *)
      first
        | exact Prod.Lex.right _ (by omega)
        | exact Prod.Lex.left _ _ (by omega)
end

@[expose] public def checkParams (fuel : Nat) (prog : CProgram)
    (bound : Nat) (kind : PiKind) (ctx : CheckCtx) :
    List CParam -> Except CoreError CheckCtx
  | [] => .ok ctx
  | p :: ps => do
    let sort <- inferTerm fuel prog bound none .erased false ctx p.ty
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
  else if d.decreases.isSome &&
      (d.piKind != .pure || d.unfold || idx == prog.mainId ||
        d.retTy == .space 0) then
    let msg := "decreases requires pure non-unfold non-main value definition"
    .error (.typeError msg)
  else do
    let ctx <- checkParams fuel prog idx d.piKind CheckCtx.empty d.params
    if d.retTy == .space 0 then
      if d.piKind != .pure then
        .error (.typeError "type-level definition must be pure")
      else if idx == prog.mainId then
        .error (.typeError "main cannot be a type-level definition")
      else if d.params.any (fun p => p.mult != .zero) then
        let msg := "type-level definition parameters must have zero mult"
        .error (.typeError msg)
      else
        checkTerm fuel prog idx none .erased false ctx d.body (.space 0)
    else do
      let retSort <- inferTerm fuel prog idx none .erased false ctx d.retTy
      match retSort with
      | .space 0 => do
        let retVal <- eval fuel prog ctx.env d.retTy
        if idx == prog.mainId then do
          let baseRet <- baseOfVal retVal
          match baseRet with
          | .intTy _ => .ok ()
          | _ => .error (.typeError "main return type must be an integer type")
        let selfRec <- match d.decreases with
          | none => .ok none
          | some (mTy, mTerm) =>
            if mTy.signed then
              let msg := "decreases measure must have unsigned integer type"
              .error (.typeError msg)
            else do
              checkTerm fuel prog idx none .erased false ctx mTerm (.intTy mTy)
              let curMeasureVal <- eval fuel prog ctx.env mTerm
              .ok (some {
                defId := idx
                params := d.params
                retTy := d.retTy
                measureTy := mTy
                measureTerm := mTerm
                curMeasureVal := curMeasureVal
              })
        checkTerm fuel prog idx selfRec .runtime (d.piKind == .cap) ctx d.body
          retVal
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
