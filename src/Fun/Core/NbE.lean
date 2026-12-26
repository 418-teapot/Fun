module

public import Fun.Core.Syntax

namespace Fun.Core

open Fun.Common

mutual
  /-- NbE semantic domain using de Bruijn levels (`0` is the outermost
      binder) to avoid shifting during `quote` and `conv`. -/
  public inductive Val where
    | space   (lvl : Nat)
    | cap
    | intTy   (ty : IntType)
    | unitTy
    | unitLit
    | boolTy
    | boolLit (value : Bool)
    | neverTy
    | capRef  (capId : Nat)
    | pi      (kind : PiKind) (mult : Mult) (dom : Val) (cod : Closure)
    | lam     (body : Closure)
    | intLit    (value : IntVal)
    | tupleTy   (baseOnly : Bool) (env : List Val) (fields : List Term)
    | tupleLit  (elems : List Val)
    | refineTy  (ty : Val) (pred : Closure)
    | refineMk  (val proof : Val)
    | liftTy    (delta : Nat) (ty : Val)
    | lift      (val : Val)
    | prop
    | propTrue
    | propAnd   (left : Val) (right : Closure)
    | isTrue    (cond : Val)
    | trueIntro
    | neu       (n : Neutral)
    deriving Repr

  public inductive Neutral where
    | var          (lvl : Nat)
    | defRef       (id : Nat)
    | app          (fn : Neutral) (arg : Val)
    | primBin      (op : CoreBinOp) (ty : IntType) (left right : Val)
    | unitRec      (motive : Closure) (scrutinee : Neutral) (body : Val)
    | boolRec      (motive : Closure) (scrutinee : Neutral)
        (thenBranch elseBranch : Closure)
    | neverRec     (motive : Closure) (scrutinee : Neutral)
    | trapAbort    (reason : CoreTrapReason) (capArg : Val)
    | tupleProj    (ix arity : Nat) (tuple : Neutral)
    | baseOf       (ty : Neutral)
    | predOf       (ty : Neutral) (val : Val)
    | unrefine     (term : Neutral)
    | proofOf      (term : Neutral)
    | lower        (val : Neutral)
    | falseElim    (proof : Val)
    | divUnchecked (op : CoreDivOp) (ty : IntType)
        (left right nzProof noOvProof : Val)
    deriving Repr

  public structure Closure where
    env  : List Val
    body : Term
    deriving Repr
end

public def defaultFuel : Nat := 100000

@[expose] public def wrapLams : Nat -> Term -> Term
  | 0, body => body
  | n + 1, body => .lam (wrapLams n body)

@[expose] public def stripUnrefineNeu : Neutral -> Neutral
  | .unrefine n => stripUnrefineNeu n
  | n => n

@[expose] public def unrefineVal : Val -> Val
  | .refineMk v _ => unrefineVal v
  | .tupleLit es => .tupleLit (es.map unrefineVal)
  | v => v

@[expose] public def unrefineForConv : Val -> Val
  | .refineMk v _ => unrefineForConv v
  | .tupleLit es => .tupleLit (es.map unrefineForConv)
  | .neu n => .neu (stripUnrefineNeu n)
  | v => v

@[expose] public def stripRefineTyVal : Val -> Val
  | .refineTy t _ => stripRefineTyVal t
  | v => v

@[expose] public def baseOfVal : Val -> Except CoreError Val
  | .intTy ty => .ok (.intTy ty)
  | .boolTy => .ok .boolTy
  | .unitTy => .ok .unitTy
  | .neverTy => .ok .neverTy
  | .pi k m d c => .ok (.pi k m d c)
  | .liftTy d t => .ok (.liftTy d t)
  | .capRef id => .ok (.capRef id)
  | .tupleTy _ env fs => .ok (.tupleTy true env fs)
  | .refineTy t _ => baseOfVal t
  | .neu (.baseOf n) => .ok (.neu (.baseOf n))
  | .neu n => .ok (.neu (.baseOf n))
  | _ => .error (.typeError "expected Type 0 type in baseOf")

@[expose] public def tupleProjVal (ix arity : Nat) :
    Val -> Except CoreError Val
  | .refineMk v _ => tupleProjVal ix arity v
  | .tupleLit es =>
    if es.length != arity then
      .error (.typeError "tuple arity mismatch in tupleProj")
    else
      match es[ix]? with
      | some e => .ok (unrefineVal e)
      | none => .error (.typeError "tuple index out of bounds")
  | .neu n =>
    if ix < arity then .ok (.neu (.tupleProj ix arity n))
    else .error (.typeError "tuple index out of bounds")
  | _ => .error (.typeError "expected tuple in tupleProj")

@[expose] public def proofOfVal : Val -> Val
  | .neu n => .neu (.proofOf n)
  | _ => .trueIntro

@[expose] public def mkPropAndVal (p q : Val) : Val :=
  match p, q with
  | .propTrue, _ => q
  | _, .propTrue => p
  | _, _ => .propAnd p { env := [q], body := .var 1 }

@[expose] public def lowerVal (v : Val) : Except CoreError Val :=
  match unrefineForConv v with
  | .lift inner => .ok inner
  | .neu n => .ok (.neu (.lower n))
  | _ => .error (.typeError "expected lift in lower")

@[expose] public def boolNotVal (v : Val) : Val :=
  match unrefineForConv v with
  | .boolLit b => .boolLit (!b)
  | .neu (.primBin .eq ty l r) => .neu (.primBin .ne ty l r)
  | .neu (.primBin .ne ty l r) => .neu (.primBin .eq ty l r)
  | .neu (.primBin .lt ty l r) => .neu (.primBin .le ty r l)
  | .neu (.primBin .le ty l r) => .neu (.primBin .lt ty r l)
  | .neu (.boolRec { env := _, body := .boolTy } s
      { env := _, body := .boolLit false }
      { env := _, body := .boolLit true }) => .neu s
  | .neu n =>
    .neu (.boolRec { env := [], body := .boolTy } n
      { env := [], body := .boolLit false }
      { env := [], body := .boolLit true })
  | v' => v'

@[expose] public def neIntVal (ty : IntType) (v : Val) (c : IntVal) : Val :=
  let v' := unrefineForConv v
  match v' with
  | .intLit n =>
    match IntVal.ne? n c with
    | some b => .boolLit b
    | none => .neu (.primBin .ne ty (.intLit n) (.intLit c))
  | _ => .neu (.primBin .ne ty v' (.intLit c))

@[expose] public def neZeroVal (ty : IntType) (v : Val) : Val :=
  neIntVal ty v (IntVal.zero ty)

@[expose] public def divNoOvVal (ty : IntType) (lVal rVal : Val) : Val :=
  if !ty.signed then
    .boolLit true
  else
    let lNeMin := neIntVal ty lVal (IntVal.minVal ty)
    let rNeNegOne := neIntVal ty rVal (IntVal.negOne ty)
    match rNeNegOne, lNeMin with
    | .boolLit true, _ => .boolLit true
    | _, .boolLit true => .boolLit true
    | .boolLit false, v => v
    | v, .boolLit false => v
    | _, .neu n =>
      .neu (.boolRec { env := [], body := .boolTy } n
        { env := [], body := .boolLit true }
        { env := [rVal],
          body := .primBin .ne ty (.var 1) (.intLit (IntVal.negOne ty)) })
    | _, _ => .boolLit false

/-- Path premise bound in a `boolRec` branch; falls back to trivial `true`
    when the scrutinee may touch capabilities, preserving `isTrue` purity. -/
@[expose] public def boolPathPremise (prog : CProgram) (capMask : List Bool)
    (scrut : Term) (scrutVal : Val) (negate : Bool) : Val :=
  if isNoCapTerm prog capMask scrut then
    .isTrue (if negate then boolNotVal scrutVal else unrefineForConv scrutVal)
  else
    .isTrue (.boolLit true)

/-- Looks up the type of de Bruijn level `varLvl` in a newest-first `tyEnv`. -/
@[expose] public def lookupLevel (tyEnv : List Val) (varLvl : Nat) :
    Option Val :=
  if varLvl < tyEnv.length then
    tyEnv[tyEnv.length - 1 - varLvl]?
  else
    none

@[expose] public def coreBinOpValTy (ty : IntType) : CoreBinOp -> Val
  | .eq | .ne | .lt | .le => .boolTy
  | _ => .intTy ty

@[expose] public def evalPrimBin (op : CoreBinOp) (ty : IntType)
    (lv rv : Val) : Val :=
  let lv' := unrefineForConv lv
  let rv' := unrefineForConv rv
  match lv', rv' with
  | .intLit a, .intLit b =>
    if a.ty == ty && b.ty == ty then
      match op with
      | .wrappingAdd =>
        match IntVal.wrappingAdd? a b with
        | some res => .intLit res
        | none => .neu (.primBin op ty lv' rv')
      | .wrappingSub =>
        match IntVal.wrappingSub? a b with
        | some res => .intLit res
        | none => .neu (.primBin op ty lv' rv')
      | .wrappingMul =>
        match IntVal.wrappingMul? a b with
        | some res => .intLit res
        | none => .neu (.primBin op ty lv' rv')
      | .eq =>
        match IntVal.eq? a b with
        | some res => .boolLit res
        | none => .neu (.primBin op ty lv' rv')
      | .ne =>
        match IntVal.ne? a b with
        | some res => .boolLit res
        | none => .neu (.primBin op ty lv' rv')
      | .lt =>
        match IntVal.lt? a b with
        | some res => .boolLit res
        | none => .neu (.primBin op ty lv' rv')
      | .le =>
        match IntVal.le? a b with
        | some res => .boolLit res
        | none => .neu (.primBin op ty lv' rv')
    else
      .neu (.primBin op ty lv' rv')
  | _, _ => .neu (.primBin op ty lv' rv')

mutual
  @[expose] public def applyClosure (fuel : Nat) (prog : CProgram)
      (cl : Closure) (arg : Val) : Except CoreError Val :=
    match fuel with
    | 0 => .error .outOfFuel
    | fuel + 1 =>
      match cl with
      | { env := clEnv, body := clBody } => eval fuel prog (arg :: clEnv) clBody
  termination_by (fuel, (0 : Nat))

  @[expose] public def applyVal (fuel : Nat) (prog : CProgram)
      (fn arg : Val) : Except CoreError Val :=
    match unrefineForConv fn with
    | .lam cl => applyClosure fuel prog cl arg
    | .neu n => .ok (.neu (.app n arg))
    | _ => .error .notAFunction
  termination_by (fuel, (1 : Nat))

  @[expose] public def applyArgVals (fuel : Nat) (prog : CProgram)
      (fn : Val) : List Val -> Except CoreError Val
    | [] => .ok fn
    | a :: rest => do
      let fn' <- applyVal fuel prog fn a
      applyArgVals fuel prog fn' rest
  termination_by args => (fuel, args.length + 2)

  @[expose] public def evalList (fuel : Nat) (prog : CProgram)
      (env : List Val) : List Term -> Except CoreError (List Val)
    | [] => .ok []
    | e :: es => do
      let v <- eval fuel prog env e
      let vs <- evalList fuel prog env es
      .ok (v :: vs)
  termination_by l => (fuel, l.length + 1)

  @[expose] public def predOfTupleFields (fuel : Nat) (prog : CProgram)
      (env : List Val) (fields : List Term) (ix arity : Nat) (v : Val) :
      Except CoreError Val :=
    match fields with
    | [] => .ok .propTrue
    | f :: rest => do
      let fTy <- eval fuel prog env f
      let proj <- tupleProjVal ix arity v
      let pHead <- predOfVal fuel prog fTy proj
      let env' := proj :: env
      let pTail <- predOfTupleFields fuel prog env' rest (ix + 1) arity v
      .ok (mkPropAndVal pHead pTail)
  termination_by (fuel, fields.length + 2)

  @[expose] public def predOfVal (fuel : Nat) (prog : CProgram) (ty v : Val) :
      Except CoreError Val :=
    match fuel with
    | 0 => .error .outOfFuel
    | fuel + 1 =>
      let v' := unrefineForConv v
      match ty with
      | .intTy _ | .boolTy | .unitTy | .neverTy
      | .pi _ _ _ _ | .liftTy _ _ | .tupleTy true _ _ => .ok .propTrue
      | .tupleTy false env fs =>
        predOfTupleFields fuel prog env fs 0 fs.length v'
      | .refineTy t pCl => do
        let pLeft <- predOfVal fuel prog t v'
        let rightCl : Closure := {
          env := v' :: pCl.env
          body := .letIn .zero .propTrue (.refineMk (.var 1) (.var 0))
            (shiftTerm 2 1 pCl.body)
        }
        match pLeft with
        | .propTrue => applyClosure fuel prog rightCl .trueIntro
        | _ => .ok (.propAnd pLeft rightCl)
      | .neu (.baseOf _) => .ok .propTrue
      | .neu n => .ok (.neu (.predOf n v'))
      | _ => .error (.typeError "expected Type 0 type in predOf")
  termination_by (fuel, (1 : Nat))

  /-- Total fuel-indexed NbE evaluator; opaque definitions and impure
      capability primitives stay neutral and never trap. -/
  @[expose] public def eval (fuel : Nat) (prog : CProgram) (env : List Val)
      (t : Term) : Except CoreError Val :=
    match fuel with
    | 0 => .error .outOfFuel
    | fuel + 1 =>
      match t with
      | .space lvl => .ok (.space lvl)
      | .cap => .ok .cap
      | .intTy ty => .ok (.intTy ty)
      | .unitTy => .ok .unitTy
      | .unitLit => .ok .unitLit
      | .unitRec motive scrut body => do
        let sv <- eval fuel prog env scrut
        let bv <- eval fuel prog env body
        match unrefineForConv sv with
        | .unitLit => .ok bv
        | .neu n => .ok (.neu (.unitRec { env := env, body := motive } n bv))
        | _ => .error (.typeError "expected unit in unitRec")
      | .boolTy => .ok .boolTy
      | .boolLit b => .ok (.boolLit b)
      | .boolRec motive scrut thenBranch elseBranch => do
        let sv <- eval fuel prog env scrut
        match unrefineForConv sv with
        | .boolLit true => eval fuel prog (.trueIntro :: env) thenBranch
        | .boolLit false => eval fuel prog (.trueIntro :: env) elseBranch
        | .neu n =>
          match motive, thenBranch, elseBranch with
          | .boolTy, .boolLit false, .boolLit true => .ok (boolNotVal (.neu n))
          | _, _, _ =>
            let mCl : Closure := { env := env, body := motive }
            let tCl : Closure := { env := env, body := thenBranch }
            let eCl : Closure := { env := env, body := elseBranch }
            .ok (.neu (.boolRec mCl n tCl eCl))
        | _ => .error (.typeError "expected bool in boolRec")
      | .neverTy => .ok .neverTy
      | .neverRec motive scrut => do
        let sv <- eval fuel prog env scrut
        match unrefineForConv sv with
        | .neu n => .ok (.neu (.neverRec { env := env, body := motive } n))
        | _ => .error (.typeError "expected neutral in neverRec")
      | .trapAbort reason capArg => do
        let cv <- eval fuel prog env capArg
        .ok (.neu (.trapAbort reason cv))
      | .ann term _ => eval fuel prog env term
      | .capRef capId =>
        if capId < prog.caps.size then .ok (.capRef capId)
        else .error (.invalidCap capId)
      | .pi kind mult dom cod => do
        let domVal <- eval fuel prog env dom
        .ok (.pi kind mult domVal { env := env, body := cod })
      | .lam body => .ok (.lam { env := env, body := body })
      | .app fn arg => do
        let fnVal <- eval fuel prog env fn
        let argVal <- eval fuel prog env arg
        applyVal fuel prog fnVal argVal
      | .var ix =>
        match env[ix]? with
        | some v => .ok v
        | none => .error (.invalidVar ix)
      | .defRef id =>
        match prog.defs[id]? with
        | none => .error (.invalidDef id)
        | some d =>
          if d.unfold && d.piKind == .pure then
            eval fuel prog [] (wrapLams d.params.length d.body)
          else
            .ok (.neu (.defRef id))
      | .letIn _ _ val body => do
        let v <- eval fuel prog env val
        eval fuel prog (v :: env) body
      | .intLit value => .ok (.intLit value)
      | .primBin op ty left right => do
        let lv <- eval fuel prog env left
        let rv <- eval fuel prog env right
        .ok (evalPrimBin op ty lv rv)
      | .tupleTy fields => .ok (.tupleTy false env fields)
      | .tupleLit elems => do
        let vs <- evalList fuel prog env elems
        .ok (.tupleLit vs)
      | .tupleProj ix arity tuple => do
        let tv <- eval fuel prog env tuple
        tupleProjVal ix arity tv
      | .refineTy ty pred => do
        let tv <- eval fuel prog env ty
        .ok (.refineTy tv { env := env, body := pred })
      | .baseOf ty => do
        let tv <- eval fuel prog env ty
        baseOfVal tv
      | .refineMk val proof => do
        let vv <- eval fuel prog env val
        let pv <- eval fuel prog env proof
        .ok (.refineMk vv pv)
      | .unrefine term => do
        let tv <- eval fuel prog env term
        .ok (unrefineVal tv)
      | .proofOf term => do
        let tv <- eval fuel prog env term
        .ok (proofOfVal tv)
      | .liftTy delta ty => do
        let tv <- eval fuel prog env ty
        .ok (.liftTy delta tv)
      | .lift val => do
        let vv <- eval fuel prog env val
        .ok (.lift vv)
      | .lower val => do
        let vv <- eval fuel prog env val
        lowerVal vv
      | .prop => .ok .prop
      | .propTrue => .ok .propTrue
      | .propAnd left right => do
        let lv <- eval fuel prog env left
        .ok (.propAnd lv { env := env, body := right })
      | .predOf ty val => do
        let tv <- eval fuel prog env ty
        let vv <- eval fuel prog env val
        predOfVal fuel prog tv vv
      | .propAndIntro _ _ => .ok .trueIntro
      | .propWeaken _ _ => .ok .trueIntro
      | .liaProof _ _ _ _ => .ok .trueIntro
      | .intEqSubst _ _ _ _ _ _ => .ok .trueIntro
      | .isTrue c => do
        let cv <- eval fuel prog env c
        .ok (.isTrue cv)
      | .trueIntro => .ok .trueIntro
      | .falseElim p => do
        let pv <- eval fuel prog env p
        .ok (.neu (.falseElim pv))
      | .divUnchecked op ty l r nzProof noOvProof => do
        let lv <- eval fuel prog env l
        let rv <- eval fuel prog env r
        let nzv <- eval fuel prog env nzProof
        let novv <- eval fuel prog env noOvProof
        let lv' := unrefineForConv lv
        let rv' := unrefineForConv rv
        match lv', rv' with
        | .intLit a, .intLit b =>
          if a.ty == ty && b.ty == ty && !b.isZero &&
              !IntVal.isDivOverflow a b then
            let res := match op with
              | .div => IntVal.div? a b
              | .rem => IntVal.rem? a b
            match res with
            | some q => .ok (.intLit q)
            | none => .ok (.neu (.divUnchecked op ty lv' rv' nzv novv))
          else
            .ok (.neu (.divUnchecked op ty lv' rv' nzv novv))
        | _, _ => .ok (.neu (.divUnchecked op ty lv' rv' nzv novv))
      | .recCall defId args _ => do
        let argVals <- evalList fuel prog env args
        applyArgVals fuel prog (.neu (.defRef defId)) argVals
  termination_by (fuel, (0 : Nat))
end

@[expose] public def evalTupleFieldType (fuel : Nat) (prog : CProgram)
    (env : List Val) (fields : List Term) (ix targetIx arity : Nat)
    (tVal : Val) : Except CoreError Val :=
  match fields with
  | [] => .error (.typeError "tuple index out of bounds")
  | f :: rest => do
    let fTy <- eval fuel prog env f
    if ix == targetIx then
      .ok fTy
    else do
      let proj <- tupleProjVal ix arity tVal
      let env' := proj :: env
      evalTupleFieldType fuel prog env' rest (ix + 1) targetIx arity tVal

mutual
  @[expose] public def quoteList (fuel : Nat) (prog : CProgram) (lvl : Nat) :
      List Val -> Except CoreError (List Term)
    | [] => .ok []
    | v :: vs => do
      let qv <- quote fuel prog lvl v
      let qvs <- quoteList fuel prog lvl vs
      .ok (qv :: qvs)
  termination_by vs => (fuel, vs.length + 1)

  @[expose] public def quoteTupleFields (fuel : Nat) (prog : CProgram)
      (baseOnly : Bool) (env : List Val) (lvl : Nat) :
      List Term -> Except CoreError (List Term)
    | [] => .ok []
    | f :: fs => do
      let fVal <- eval fuel prog env f
      let fVal' <- if baseOnly then baseOfVal fVal else .ok fVal
      let qf <- quote fuel prog lvl fVal'
      let qfs <- quoteTupleFields fuel prog baseOnly
        (.neu (.var lvl) :: env) (lvl + 1) fs
      .ok (qf :: qfs)
  termination_by fs => (fuel, fs.length + 1)

  /-- Reads semantic values back to de Bruijn indices
      (`ix = lvl - varLvl - 1`). -/
  @[expose] public def quote (fuel : Nat) (prog : CProgram) (lvl : Nat)
      (v : Val) : Except CoreError Term :=
    match fuel with
    | 0 => .error .outOfFuel
    | fuel + 1 =>
      match v with
      | .space n => .ok (.space n)
      | .cap => .ok .cap
      | .intTy ty => .ok (.intTy ty)
      | .unitTy => .ok .unitTy
      | .unitLit => .ok .unitLit
      | .boolTy => .ok .boolTy
      | .boolLit b => .ok (.boolLit b)
      | .neverTy => .ok .neverTy
      | .capRef capId => .ok (.capRef capId)
      | .pi kind mult dom cod => do
        let qDom <- quote fuel prog lvl dom
        let bodyVal <- applyClosure fuel prog cod (.neu (.var lvl))
        let qCod <- quote fuel prog (lvl + 1) bodyVal
        .ok (.pi kind mult qDom qCod)
      | .lam cl => do
        let bodyVal <- applyClosure fuel prog cl (.neu (.var lvl))
        let qBody <- quote fuel prog (lvl + 1) bodyVal
        .ok (.lam qBody)
      | .intLit value => .ok (.intLit value)
      | .tupleTy baseOnly env fields => do
        let qFields <- quoteTupleFields fuel prog baseOnly env lvl fields
        .ok (.tupleTy qFields)
      | .tupleLit elems => do
        let qElems <- quoteList fuel prog lvl elems
        .ok (.tupleLit qElems)
      | .refineTy ty pred => do
        let qTy <- quote fuel prog lvl ty
        let predVal <- applyClosure fuel prog pred (.neu (.var lvl))
        let qPred <- quote fuel prog (lvl + 1) predVal
        .ok (.refineTy qTy qPred)
      | .refineMk val proof => do
        let qVal <- quote fuel prog lvl val
        let qProof <- quote fuel prog lvl proof
        .ok (.refineMk qVal qProof)
      | .liftTy delta ty => do
        let qTy <- quote fuel prog lvl ty
        .ok (.liftTy delta qTy)
      | .lift val => do
        let qVal <- quote fuel prog lvl val
        .ok (.lift qVal)
      | .prop => .ok .prop
      | .propTrue => .ok .propTrue
      | .propAnd left right => do
        let qLeft <- quote fuel prog lvl left
        let rightVal <- applyClosure fuel prog right (.neu (.var lvl))
        let qRight <- quote fuel prog (lvl + 1) rightVal
        .ok (.propAnd qLeft qRight)
      | .isTrue c => do
        let qc <- quote fuel prog lvl c
        .ok (.isTrue qc)
      | .trueIntro => .ok .trueIntro
      | .neu n => quoteNeutral fuel prog lvl n
  termination_by (fuel, (0 : Nat))

  @[expose] public def quoteNeutral (fuel : Nat) (prog : CProgram) (lvl : Nat)
      (n : Neutral) : Except CoreError Term :=
    match fuel with
    | 0 => .error .outOfFuel
    | fuel + 1 =>
      match n with
      | .var varLvl =>
        if varLvl < lvl then .ok (.var (lvl - varLvl - 1))
        else .error (.invalidVar varLvl)
      | .defRef id => .ok (.defRef id)
      | .app fn arg => do
        let qFn <- quoteNeutral fuel prog lvl fn
        let qArg <- quote fuel prog lvl arg
        .ok (.app qFn qArg)
      | .primBin op ty left right => do
        let qL <- quote fuel prog lvl left
        let qR <- quote fuel prog lvl right
        .ok (.primBin op ty qL qR)
      | .unitRec motive scrut body => do
        let mVal <- applyClosure fuel prog motive (.neu (.var lvl))
        let qMotive <- quote fuel prog (lvl + 1) mVal
        let qScrut <- quoteNeutral fuel prog lvl scrut
        let qBody <- quote fuel prog lvl body
        .ok (.unitRec qMotive qScrut qBody)
      | .boolRec motive scrut thenBranch elseBranch => do
        let fresh := Val.neu (.var lvl)
        let mVal <- applyClosure fuel prog motive fresh
        let qMotive <- quote fuel prog (lvl + 1) mVal
        let qScrut <- quoteNeutral fuel prog lvl scrut
        let tVal <- applyClosure fuel prog thenBranch fresh
        let qThen <- quote fuel prog (lvl + 1) tVal
        let eVal <- applyClosure fuel prog elseBranch fresh
        let qElse <- quote fuel prog (lvl + 1) eVal
        .ok (.boolRec qMotive qScrut qThen qElse)
      | .neverRec motive scrut => do
        let mVal <- applyClosure fuel prog motive (.neu (.var lvl))
        let qMotive <- quote fuel prog (lvl + 1) mVal
        let qScrut <- quoteNeutral fuel prog lvl scrut
        .ok (.neverRec qMotive qScrut)
      | .trapAbort reason capArg => do
        let qCap <- quote fuel prog lvl capArg
        .ok (.trapAbort reason qCap)
      | .tupleProj ix arity tuple => do
        let qTuple <- quoteNeutral fuel prog lvl tuple
        .ok (.tupleProj ix arity qTuple)
      | .baseOf ty => do
        let qTy <- quoteNeutral fuel prog lvl ty
        .ok (.baseOf qTy)
      | .predOf ty val => do
        let qTy <- quoteNeutral fuel prog lvl ty
        let qVal <- quote fuel prog lvl val
        .ok (.predOf qTy qVal)
      | .unrefine term => do
        let qTerm <- quoteNeutral fuel prog lvl term
        .ok (.unrefine qTerm)
      | .proofOf term => do
        let qTerm <- quoteNeutral fuel prog lvl term
        .ok (.proofOf qTerm)
      | .lower val => do
        let qVal <- quoteNeutral fuel prog lvl val
        .ok (.lower qVal)
      | .falseElim p => do
        let qp <- quote fuel prog lvl p
        .ok (.falseElim qp)
      | .divUnchecked op ty l r nz noOv => do
        let qL <- quote fuel prog lvl l
        let qR <- quote fuel prog lvl r
        let qNz <- quote fuel prog lvl nz
        let qNoOv <- quote fuel prog lvl noOv
        .ok (.divUnchecked op ty qL qR qNz qNoOv)
  termination_by (fuel, (0 : Nat))
end

@[expose] public def clausesOf (fuel : Nat) (prog : CProgram) (v : Val) :
    Except CoreError (List Val) :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel + 1 =>
    match v with
    | .propTrue => .ok []
    | .isTrue (.boolLit true) => .ok []
    | .propAnd p qCl => do
      let ps <- clausesOf fuel prog p
      let qVal <- applyClosure fuel prog qCl .trueIntro
      let qs <- clausesOf fuel prog qVal
      .ok (ps ++ qs)
    | .isTrue (.neu (.boolRec { env := _, body := .boolTy } s thenCl elseCl)) =>
      do
      match <- applyClosure fuel prog elseCl .trueIntro with
      | .boolLit false =>
        let ps <- clausesOf fuel prog (.isTrue (.neu s))
        let thenVal <- applyClosure fuel prog thenCl .trueIntro
        let qs <- clausesOf fuel prog (.isTrue thenVal)
        .ok (ps ++ qs)
      | _ => .ok [v]
    | _ => .ok [v]
termination_by fuel

@[expose] public def neutralType (fuel : Nat) (prog : CProgram)
    (tyEnv : List Val) (n : Neutral) : Except CoreError (Option Val) :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel + 1 =>
    match n with
    | .var varLvl => .ok (lookupLevel tyEnv varLvl)
    | .defRef id =>
      match prog.defs[id]? with
      | some d => do
        let ty <- eval fuel prog [] (buildDefPi d.piKind d.params d.retTy)
        .ok (some ty)
      | none => .ok none
    | .app fn arg => do
      match <- neutralType fuel prog tyEnv fn with
      | some ty =>
        match stripRefineTyVal ty with
        | .pi _ _ _ codCl => do
          let cod <- applyClosure fuel prog codCl arg
          .ok (some cod)
        | _ => .ok none
      | none => .ok none
    | .primBin op ty _ _ => .ok (some (coreBinOpValTy ty op))
    | .unitRec m s _ | .boolRec m s _ _ | .neverRec m s => do
      let resTy <- applyClosure fuel prog m (.neu s)
      .ok (some resTy)
    | .trapAbort _ _ | .falseElim _ => .ok (some .neverTy)
    | .baseOf _ => .ok (some (.space 0))
    | .predOf _ _ => .ok (some .prop)
    | .divUnchecked _ ty _ _ _ _ => .ok (some (.intTy ty))
    | .lower v => do
      match <- neutralType fuel prog tyEnv v with
      | some ty =>
        match stripRefineTyVal ty with
        | .liftTy _ innerTy => .ok (some innerTy)
        | _ => .ok none
      | none => .ok none
    | _ => .ok none
termination_by fuel

@[expose] public def isPropVal (fuel : Nat) (prog : CProgram)
    (tyEnv : List Val) : Val -> Except CoreError Bool
  | .propTrue | .isTrue _ | .propAnd _ _ => .ok true
  | .neu n => do
    match <- neutralType fuel prog tyEnv n with
    | some .prop => .ok true
    | _ => .ok false
  | _ => .ok false

@[expose] public def isFalseClause : Val -> Bool
  | .isTrue (.boolLit false) => true
  | _ => false

mutual
  @[expose] public def matchClause (fuel : Nat) (prog : CProgram)
      (tyEnv : List Val) (c d : Val) : Except CoreError Bool :=
    match fuel with
    | 0 => .error .outOfFuel
    | fuel + 1 =>
      match c, d with
      | .isTrue c1, .isTrue c2 => conv fuel prog tyEnv .boolTy c1 c2
      | .neu n1, .neu n2 => do
        let res <- convNeutral fuel prog tyEnv n1 n2
        .ok res.isSome
      | _, _ => .ok false
  termination_by (fuel, (0 : Nat), (0 : Nat))

  @[expose] public def anyClauseMatches (fuel : Nat) (prog : CProgram)
      (tyEnv : List Val) (d : Val) : List Val -> Except CoreError Bool
    | [] => .ok false
    | c :: cs => do
      let ok <- matchClause fuel prog tyEnv c d
      if ok then .ok true else anyClauseMatches fuel prog tyEnv d cs
  termination_by cs => (fuel, (1 : Nat), cs.length)

  @[expose] public def allClausesCovered (fuel : Nat) (prog : CProgram)
      (tyEnv : List Val) (srcClauses : List Val) :
      List Val -> Except CoreError Bool
    | [] => .ok true
    | d :: ds => do
      let ok <- anyClauseMatches fuel prog tyEnv d srcClauses
      if !ok then .ok false else allClausesCovered fuel prog tyEnv srcClauses ds
  termination_by ds => (fuel, (2 : Nat), ds.length)

  @[expose] public def clauseSubset (fuel : Nat) (prog : CProgram)
      (tyEnv : List Val) (src dst : Val) : Except CoreError Bool :=
    match fuel with
    | 0 => .error .outOfFuel
    | fuel + 1 => do
      let srcClauses <- clausesOf fuel prog src
      if srcClauses.any isFalseClause then
        .ok true
      else do
        let dstClauses <- clausesOf fuel prog dst
        allClausesCovered fuel prog tyEnv srcClauses dstClauses
  termination_by (fuel, (0 : Nat), (0 : Nat))

  @[expose] public def convBaseFields (fuel : Nat) (prog : CProgram)
      (tyEnv env1 env2 : List Val) (fs1 fs2 : List Term) :
      Except CoreError Bool :=
    match fs1, fs2 with
    | [], [] => .ok true
    | f1 :: rest1, f2 :: rest2 => do
      let t1 <- eval fuel prog env1 f1
      let t2 <- eval fuel prog env2 f2
      let b1 <- baseOfVal t1
      let b2 <- baseOfVal t2
      let ok <- convBaseType fuel prog tyEnv b1 b2
      if !ok then .ok false
      else
        let fresh := Val.neu (.var tyEnv.length)
        convBaseFields fuel prog (b1 :: tyEnv) (fresh :: env1) (fresh :: env2)
          rest1 rest2
    | _, _ => .ok false
  termination_by (fuel, (2 : Nat), fs1.length)

  @[expose] public def convBaseType (fuel : Nat) (prog : CProgram)
      (tyEnv : List Val) (b1 b2 : Val) : Except CoreError Bool :=
    match fuel with
    | 0 => .error .outOfFuel
    | fuel + 1 =>
      match b1, b2 with
      | .intTy t1, .intTy t2 => .ok (t1 == t2)
      | .unitTy, .unitTy => .ok true
      | .boolTy, .boolTy => .ok true
      | .neverTy, .neverTy => .ok true
      | .capRef id1, .capRef id2 => .ok (id1 == id2)
      | .liftTy d1 t1, .liftTy d2 t2 =>
        if d1 != d2 then .ok false
        else conv fuel prog tyEnv (.space 0) t1 t2
      | .pi k1 m1 d1 c1, .pi k2 m2 d2 c2 =>
        if k1 != k2 || m1 != m2 then .ok false
        else do
          let domOk <- conv fuel prog tyEnv (.space 0) d1 d2
          if !domOk then .ok false
          else do
            let fresh := Val.neu (.var tyEnv.length)
            let cod1 <- applyClosure fuel prog c1 fresh
            let cod2 <- applyClosure fuel prog c2 fresh
            conv fuel prog (d1 :: tyEnv) (.space 0) cod1 cod2
      | .tupleTy _ env1 fs1, .tupleTy _ env2 fs2 =>
        if fs1.length != fs2.length then .ok false
        else convBaseFields fuel prog tyEnv env1 env2 fs1 fs2
      | .neu n1, .neu n2 => do
        let res <- convNeutral fuel prog tyEnv n1 n2
        .ok res.isSome
      | _, _ => .ok false
  termination_by (fuel, (1 : Nat), (0 : Nat))

  @[expose] public def convTupleEta (fuel : Nat) (prog : CProgram)
      (tyEnv env : List Val) (fields : List Term) (ix arity : Nat)
      (v1 v2 : Val) : Except CoreError Bool :=
    match fields with
    | [] => .ok true
    | f :: rest => do
      let fTy <- eval fuel prog env f
      let baseF <- baseOfVal fTy
      let l <- tupleProjVal ix arity v1
      let r <- tupleProjVal ix arity v2
      let ok <- conv fuel prog tyEnv baseF l r
      if !ok then .ok false
      else
        let env' := l :: env
        convTupleEta fuel prog tyEnv env' rest (ix + 1) arity v1 v2
  termination_by (fuel, (2 : Nat), fields.length)

  @[expose] public def convValList (fuel : Nat) (prog : CProgram)
      (tyEnv : List Val) (l1 l2 : List Val) : Except CoreError Bool :=
    match l1, l2 with
    | [], [] => .ok true
    | x1 :: xs1, x2 :: xs2 => do
      let ok <- conv fuel prog tyEnv (.space 0) x1 x2
      if !ok then .ok false else convValList fuel prog tyEnv xs1 xs2
    | _, _ => .ok false
  termination_by (fuel, (2 : Nat), l1.length)

  /-- Type-directed conversion check indexed by a newest-first typing
      environment `tyEnv` (whose length is the current de Bruijn level).
      Applies proof irrelevance on `Prop` inhabitants, clause-set equality on
      `Prop`, base+pred equality on `Space 0` types, and eta on `.pi`,
      `.tupleTy`, `.refineTy`, and `.liftTy`. -/
  @[expose] public def conv (fuel : Nat) (prog : CProgram)
      (tyEnv : List Val) (ty v1 v2 : Val) : Except CoreError Bool :=
    match fuel with
    | 0 => .error .outOfFuel
    | fuel + 1 => do
      let tyIsProp <- isPropVal fuel prog tyEnv ty
      if tyIsProp then
        .ok true
      else
        match ty with
        | .prop => do
          let ok1 <- clauseSubset fuel prog tyEnv v1 v2
          if !ok1 then .ok false else clauseSubset fuel prog tyEnv v2 v1
        | .space 0 =>
          match v1, v2 with
          | .space l1, .space l2 => .ok (l1 == l2)
          | .prop, .prop => .ok true
          | .cap, .cap => .ok true
          | .capRef id1, .capRef id2 => .ok (id1 == id2)
          | _, _ => do
            let p1 <- isPropVal fuel prog tyEnv v1
            let p2 <- isPropVal fuel prog tyEnv v2
            if p1 && p2 then
              do
              let ok1 <- clauseSubset fuel prog tyEnv v1 v2
              if !ok1 then .ok false else clauseSubset fuel prog tyEnv v2 v1
            else if p1 || p2 then
              .ok false
            else do
              let b1 <- baseOfVal v1
              let b2 <- baseOfVal v2
              let baseOk <- convBaseType fuel prog tyEnv b1 b2
              if !baseOk then .ok false
              else do
                let fresh := Val.neu (.var tyEnv.length)
                let tyEnv' := b1 :: tyEnv
                let p1 <- predOfVal fuel prog v1 fresh
                let p2 <- predOfVal fuel prog v2 fresh
                conv fuel prog tyEnv' .prop p1 p2
        | .pi _ _ domTy cod => do
          let fresh := Val.neu (.var tyEnv.length)
          let codTy <- applyClosure fuel prog cod fresh
          let lhs <- applyVal fuel prog v1 fresh
          let rhs <- applyVal fuel prog v2 fresh
          conv fuel prog (domTy :: tyEnv) codTy lhs rhs
        | .tupleTy _ env fs =>
          convTupleEta fuel prog tyEnv env fs 0 fs.length v1 v2
        | .refineTy innerTy _ => do
          let bTy <- baseOfVal innerTy
          conv fuel prog tyEnv bTy (unrefineForConv v1) (unrefineForConv v2)
        | .liftTy _ innerTy => do
          let l1 <- lowerVal v1
          let r1 <- lowerVal v2
          conv fuel prog tyEnv innerTy l1 r1
        | _ =>
          match unrefineForConv v1, unrefineForConv v2 with
          | .space l1, .space l2 => .ok (l1 == l2)
          | .cap, .cap => .ok true
          | .intTy t1, .intTy t2 => .ok (t1 == t2)
          | .unitTy, .unitTy => .ok true
          | .unitLit, .unitLit => .ok true
          | .boolTy, .boolTy => .ok true
          | .boolLit b1, .boolLit b2 => .ok (b1 == b2)
          | .neverTy, .neverTy => .ok true
          | .capRef id1, .capRef id2 => .ok (id1 == id2)
          | .intLit a, .intLit b => .ok (a == b)
          | .lam c1, .lam c2 => do
            let fresh := Val.neu (.var tyEnv.length)
            let b1 <- applyClosure fuel prog c1 fresh
            let b2 <- applyClosure fuel prog c2 fresh
            conv fuel prog (.space 0 :: tyEnv) (.space 0) b1 b2
          | .tupleLit es1, .tupleLit es2 =>
            convValList fuel prog tyEnv es1 es2
          | .liftTy d1 t1, .liftTy d2 t2 =>
            if d1 != d2 then .ok false
            else conv fuel prog tyEnv (.space 0) t1 t2
          | .lift a1, .lift a2 =>
            conv fuel prog tyEnv (.space 0) a1 a2
          | .prop, .prop => .ok true
          | .neu n1, .neu n2 => do
            let res <- convNeutral fuel prog tyEnv n1 n2
            .ok res.isSome
          | _, _ => .ok false
  termination_by (fuel, (0 : Nat), (0 : Nat))

  /-- Structural conversion for neutral terms that also synthesizes their
      type on match (`some ty`) so subterms are compared type-directedly. -/
  @[expose] public def convNeutral (fuel : Nat) (prog : CProgram)
      (tyEnv : List Val) (n1 n2 : Neutral) :
      Except CoreError (Option Val) :=
    match fuel with
    | 0 => .error .outOfFuel
    | fuel + 1 =>
      match n1, n2 with
      | .var l1, .var l2 =>
        if l1 != l2 then .ok none
        else
          match lookupLevel tyEnv l1 with
          | some ty => .ok (some ty)
          | none => .error (.invalidVar l1)
      | .defRef id1, .defRef id2 =>
        if id1 != id2 then .ok none
        else
          match prog.defs[id1]? with
          | some d => do
            let ty <- eval fuel prog [] (buildDefPi d.piKind d.params d.retTy)
            .ok (some ty)
          | none => .error (.invalidDef id1)
      | .app f1 a1, .app f2 a2 => do
        match <- convNeutral fuel prog tyEnv f1 f2 with
        | none => .ok none
        | some fnTy =>
          match stripRefineTyVal fnTy with
          | .pi _ _ domTy codCl => do
            let argOk <- conv fuel prog tyEnv domTy a1 a2
            if !argOk then .ok none
            else do
              let resTy <- applyClosure fuel prog codCl a1
              .ok (some resTy)
          | _ => .ok none
      | .primBin op1 ty1 l1 r1, .primBin op2 ty2 l2 r2 =>
        if op1 != op2 || ty1 != ty2 then .ok none
        else do
          let lOk <- conv fuel prog tyEnv (.intTy ty1) l1 l2
          if !lOk then .ok none
          else do
            let rOk <- conv fuel prog tyEnv (.intTy ty1) r1 r2
            if !rOk then .ok none
            else .ok (some (coreBinOpValTy ty1 op1))
      | .unitRec m1 s1 b1, .unitRec m2 s2 b2 => do
        match <- convNeutral fuel prog tyEnv s1 s2 with
        | none => .ok none
        | some _ => do
          let fresh := Val.neu (.var tyEnv.length)
          let mv1 <- applyClosure fuel prog m1 fresh
          let mv2 <- applyClosure fuel prog m2 fresh
          let mOk <- conv fuel prog (.unitTy :: tyEnv) (.space 0) mv1 mv2
          if !mOk then .ok none
          else do
            let bodyTy <- applyClosure fuel prog m1 .unitLit
            let bOk <- conv fuel prog tyEnv bodyTy b1 b2
            if !bOk then .ok none
            else do
              let resTy <- applyClosure fuel prog m1 (.neu s1)
              .ok (some resTy)
      | .boolRec m1 s1 t1 e1, .boolRec m2 s2 t2 e2 => do
        match <- convNeutral fuel prog tyEnv s1 s2 with
        | none => .ok none
        | some _ => do
          let fresh := Val.neu (.var tyEnv.length)
          let mv1 <- applyClosure fuel prog m1 fresh
          let mv2 <- applyClosure fuel prog m2 fresh
          let mOk <- conv fuel prog (.boolTy :: tyEnv) (.space 0) mv1 mv2
          if !mOk then .ok none
          else do
            let thenTy <- applyClosure fuel prog m1 (.boolLit true)
            let tv1 <- applyClosure fuel prog t1 fresh
            let tv2 <- applyClosure fuel prog t2 fresh
            let tEnv := Val.isTrue (.neu s1) :: tyEnv
            let tOk <- conv fuel prog tEnv thenTy tv1 tv2
            if !tOk then .ok none
            else do
              let elseTy <- applyClosure fuel prog m1 (.boolLit false)
              let ev1 <- applyClosure fuel prog e1 fresh
              let ev2 <- applyClosure fuel prog e2 fresh
              let eEnv := Val.isTrue (boolNotVal (.neu s1)) :: tyEnv
              let eOk <- conv fuel prog eEnv elseTy ev1 ev2
              if !eOk then .ok none
              else do
                let resTy <- applyClosure fuel prog m1 (.neu s1)
                .ok (some resTy)
      | .neverRec m1 s1, .neverRec m2 s2 => do
        match <- convNeutral fuel prog tyEnv s1 s2 with
        | none => .ok none
        | some _ => do
          let fresh := Val.neu (.var tyEnv.length)
          let mv1 <- applyClosure fuel prog m1 fresh
          let mv2 <- applyClosure fuel prog m2 fresh
          let mOk <- conv fuel prog (.neverTy :: tyEnv) (.space 0) mv1 mv2
          if !mOk then .ok none
          else do
            let resTy <- applyClosure fuel prog m1 (.neu s1)
            .ok (some resTy)
      | .trapAbort r1 c1, .trapAbort r2 c2 =>
        if r1 != r2 then .ok none
        else do
          let cOk <- conv fuel prog tyEnv (.capRef 0) c1 c2
          if !cOk then .ok none
          else .ok (some .neverTy)
      | .tupleProj ix1 ar1 t1, .tupleProj ix2 ar2 t2 =>
        if ix1 != ix2 || ar1 != ar2 then .ok none
        else do
          let t1' := stripUnrefineNeu t1
          let t2' := stripUnrefineNeu t2
          match <- convNeutral fuel prog tyEnv t1' t2' with
          | some ty =>
            match <- baseOfVal ty with
            | .tupleTy _ env fs =>
              if fs.length != ar1 || ix1 >= ar1 then .ok none
              else do
                let fieldTy <- evalTupleFieldType fuel prog env fs 0 ix1 ar1
                  (.neu t1')
                .ok (some (<- baseOfVal fieldTy))
            | _ => .ok none
          | none => .ok none
      | .baseOf t1, .baseOf t2 => do
        match <- convNeutral fuel prog tyEnv t1 t2 with
        | some (.space 0) => .ok (some (.space 0))
        | _ => .ok none
      | .predOf t1 v1, .predOf t2 v2 => do
        match <- convNeutral fuel prog tyEnv t1 t2 with
        | some (.space 0) => do
          let bTy <- baseOfVal (.neu t1)
          let vOk <- conv fuel prog tyEnv bTy v1 v2
          if !vOk then .ok none else .ok (some .prop)
        | _ => .ok none
      | .unrefine t1, .unrefine t2 => do
        match <- convNeutral fuel prog tyEnv t1 t2 with
        | some ty => .ok (some (<- baseOfVal ty))
        | none => .ok none
      | .proofOf t1, .proofOf t2 => do
        match <- convNeutral fuel prog tyEnv t1 t2 with
        | some ty => do
          let pTy <- predOfVal fuel prog ty (unrefineForConv (.neu t1))
          .ok (some pTy)
        | none => .ok none
      | .lower v1, .lower v2 => do
        match <- convNeutral fuel prog tyEnv v1 v2 with
        | some ty =>
          match stripRefineTyVal ty with
          | .liftTy _ innerTy => .ok (some innerTy)
          | _ => .ok none
        | none => .ok none
      | .falseElim p1, .falseElim p2 => do
        let pOk <- conv fuel prog tyEnv (.isTrue (.boolLit false)) p1 p2
        if !pOk then .ok none
        else .ok (some .neverTy)
      | .divUnchecked op1 ty1 l1 r1 nz1 nov1,
        .divUnchecked op2 ty2 l2 r2 nz2 nov2 =>
        if op1 != op2 || ty1 != ty2 then .ok none
        else do
          let lOk <- conv fuel prog tyEnv (.intTy ty1) l1 l2
          if !lOk then .ok none
          else do
            let rOk <- conv fuel prog tyEnv (.intTy ty1) r1 r2
            if !rOk then .ok none
            else do
              let nzOk <- conv fuel prog tyEnv (.isTrue (neZeroVal ty1 r1))
                nz1 nz2
              if !nzOk then .ok none
              else do
                let novOk <- conv fuel prog tyEnv
                  (.isTrue (divNoOvVal ty1 l1 r1)) nov1 nov2
                if !novOk then .ok none
                else .ok (some (.intTy ty1))
      | _, _ => .ok none
  termination_by (fuel, (0 : Nat), (0 : Nat))
end

end Fun.Core
