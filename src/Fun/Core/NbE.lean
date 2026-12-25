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
    | intLit  (value : IntVal)
    | sigma   (m1 m2 : Mult) (fstTy : Val) (sndTy : Closure)
    | pair    (m1 m2 : Mult) (fst snd : Val)
    | liftTy  (delta : Nat) (ty : Val)
    | lift    (val : Val)
    | prop
    | isTrue  (cond : Val)
    | trueIntro
    | neu     (n : Neutral)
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
    | fst          (m1 m2 : Mult) (pair : Neutral)
    | snd          (m1 m2 : Mult) (pair : Neutral)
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

@[expose] public def fstVal (m1 m2 : Mult) : Val -> Except CoreError Val
  | .pair _ _ a _ => .ok a
  | .neu n => .ok (.neu (.fst m1 m2 n))
  | _ => .error (.typeError "expected pair in fst")

@[expose] public def sndVal (m1 m2 : Mult) : Val -> Except CoreError Val
  | .pair _ _ _ b => .ok b
  | .neu n => .ok (.neu (.snd m1 m2 n))
  | _ => .error (.typeError "expected pair in snd")

@[expose] public def lowerVal : Val -> Except CoreError Val
  | .lift v => .ok v
  | .neu n => .ok (.neu (.lower n))
  | _ => .error (.typeError "expected lift in lower")

@[expose] public def boolNotVal : Val -> Val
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
  | v => v

@[expose] public def neIntVal (ty : IntType) (v : Val) (c : IntVal) : Val :=
  match v with
  | .intLit n =>
    match IntVal.ne? n c with
    | some b => .boolLit b
    | none => .neu (.primBin .ne ty (.intLit n) (.intLit c))
  | _ => .neu (.primBin .ne ty v (.intLit c))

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
    .isTrue (if negate then boolNotVal scrutVal else scrutVal)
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
  match lv, rv with
  | .intLit a, .intLit b =>
    if a.ty == ty && b.ty == ty then
      match op with
      | .wrappingAdd =>
        match IntVal.wrappingAdd? a b with
        | some res => .intLit res
        | none => .neu (.primBin op ty lv rv)
      | .wrappingSub =>
        match IntVal.wrappingSub? a b with
        | some res => .intLit res
        | none => .neu (.primBin op ty lv rv)
      | .wrappingMul =>
        match IntVal.wrappingMul? a b with
        | some res => .intLit res
        | none => .neu (.primBin op ty lv rv)
      | .eq =>
        match IntVal.eq? a b with
        | some res => .boolLit res
        | none => .neu (.primBin op ty lv rv)
      | .ne =>
        match IntVal.ne? a b with
        | some res => .boolLit res
        | none => .neu (.primBin op ty lv rv)
      | .lt =>
        match IntVal.lt? a b with
        | some res => .boolLit res
        | none => .neu (.primBin op ty lv rv)
      | .le =>
        match IntVal.le? a b with
        | some res => .boolLit res
        | none => .neu (.primBin op ty lv rv)
    else
      .neu (.primBin op ty lv rv)
  | _, _ => .neu (.primBin op ty lv rv)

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
    match fn with
    | .lam cl => applyClosure fuel prog cl arg
    | .neu n => .ok (.neu (.app n arg))
    | _ => .error .notAFunction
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
        match sv with
        | .unitLit => .ok bv
        | .neu n => .ok (.neu (.unitRec { env := env, body := motive } n bv))
        | _ => .error (.typeError "expected unit in unitRec")
      | .boolTy => .ok .boolTy
      | .boolLit b => .ok (.boolLit b)
      | .boolRec motive scrut thenBranch elseBranch => do
        let sv <- eval fuel prog env scrut
        match sv with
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
        match sv with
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
      | .sigma m1 m2 fstTy sndTy => do
        let fv <- eval fuel prog env fstTy
        .ok (.sigma m1 m2 fv { env := env, body := sndTy })
      | .pair m1 m2 fst snd => do
        let fv <- eval fuel prog env fst
        let sv <- eval fuel prog env snd
        .ok (.pair m1 m2 fv sv)
      | .fst m1 m2 pair => do
        let pv <- eval fuel prog env pair
        fstVal m1 m2 pv
      | .snd m1 m2 pair => do
        let pv <- eval fuel prog env pair
        sndVal m1 m2 pv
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
        match lv, rv with
        | .intLit a, .intLit b =>
          if a.ty == ty && b.ty == ty && !b.isZero &&
              !IntVal.isDivOverflow a b then
            let res := match op with
              | .div => IntVal.div? a b
              | .rem => IntVal.rem? a b
            match res with
            | some q => .ok (.intLit q)
            | none => .ok (.neu (.divUnchecked op ty lv rv nzv novv))
          else
            .ok (.neu (.divUnchecked op ty lv rv nzv novv))
        | _, _ => .ok (.neu (.divUnchecked op ty lv rv nzv novv))
  termination_by (fuel, (0 : Nat))
end

mutual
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
      | .sigma m1 m2 fstTy sndCl => do
        let qFst <- quote fuel prog lvl fstTy
        let sndVal <- applyClosure fuel prog sndCl (.neu (.var lvl))
        let qSnd <- quote fuel prog (lvl + 1) sndVal
        .ok (.sigma m1 m2 qFst qSnd)
      | .pair m1 m2 fst snd => do
        let qFst <- quote fuel prog lvl fst
        let qSnd <- quote fuel prog lvl snd
        .ok (.pair m1 m2 qFst qSnd)
      | .liftTy delta ty => do
        let qTy <- quote fuel prog lvl ty
        .ok (.liftTy delta qTy)
      | .lift val => do
        let qVal <- quote fuel prog lvl val
        .ok (.lift qVal)
      | .prop => .ok .prop
      | .isTrue c => do
        let qc <- quote fuel prog lvl c
        .ok (.isTrue qc)
      | .trueIntro => .ok .trueIntro
      | .neu n => quoteNeutral fuel prog lvl n
  termination_by fuel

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
      | .fst m1 m2 pair => do
        let qPair <- quoteNeutral fuel prog lvl pair
        .ok (.fst m1 m2 qPair)
      | .snd m1 m2 pair => do
        let qPair <- quoteNeutral fuel prog lvl pair
        .ok (.snd m1 m2 qPair)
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
  termination_by fuel
end

mutual
  /-- Type-directed conversion check indexed by a newest-first typing
      environment `tyEnv` (whose length is the current de Bruijn level).
      Applies proof irrelevance under `.isTrue` and definitional eta under
      `.pi`, `.sigma`, and `.liftTy`, including inside neutral subterms. -/
  @[expose] public def conv (fuel : Nat) (prog : CProgram)
      (tyEnv : List Val) (ty v1 v2 : Val) : Except CoreError Bool :=
    match fuel with
    | 0 => .error .outOfFuel
    | fuel + 1 =>
      match ty with
      | .isTrue _ => .ok true
      | .pi _ _ domTy cod => do
        let fresh := Val.neu (.var tyEnv.length)
        let codTy <- applyClosure fuel prog cod fresh
        let lhs <- applyVal fuel prog v1 fresh
        let rhs <- applyVal fuel prog v2 fresh
        conv fuel prog (domTy :: tyEnv) codTy lhs rhs
      | .sigma m1 m2 fstTy sndCl => do
        let l1 <- fstVal m1 m2 v1
        let r1 <- fstVal m1 m2 v2
        let ok1 <- conv fuel prog tyEnv fstTy l1 r1
        if !ok1 then .ok false
        else do
          let sndTy <- applyClosure fuel prog sndCl l1
          let l2 <- sndVal m1 m2 v1
          let r2 <- sndVal m1 m2 v2
          conv fuel prog tyEnv sndTy l2 r2
      | .liftTy _ innerTy => do
        let l1 <- lowerVal v1
        let r1 <- lowerVal v2
        conv fuel prog tyEnv innerTy l1 r1
      | _ =>
        match v1, v2 with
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
        | .pi k1 m1 d1 c1, .pi k2 m2 d2 c2 =>
          if k1 != k2 || m1 != m2 then
            .ok false
          else do
            let domOk <- conv fuel prog tyEnv (.space 0) d1 d2
            if !domOk then
              .ok false
            else do
              let fresh := Val.neu (.var tyEnv.length)
              let cod1 <- applyClosure fuel prog c1 fresh
              let cod2 <- applyClosure fuel prog c2 fresh
              conv fuel prog (d1 :: tyEnv) (.space 0) cod1 cod2
        | .lam c1, .lam c2 => do
          let fresh := Val.neu (.var tyEnv.length)
          let b1 <- applyClosure fuel prog c1 fresh
          let b2 <- applyClosure fuel prog c2 fresh
          conv fuel prog (.space 0 :: tyEnv) (.space 0) b1 b2
        | .sigma m1a m2a f1 s1, .sigma m1b m2b f2 s2 =>
          if m1a != m1b || m2a != m2b then
            .ok false
          else do
            let fstOk <- conv fuel prog tyEnv (.space 0) f1 f2
            if !fstOk then
              .ok false
            else do
              let fresh := Val.neu (.var tyEnv.length)
              let snd1 <- applyClosure fuel prog s1 fresh
              let snd2 <- applyClosure fuel prog s2 fresh
              conv fuel prog (f1 :: tyEnv) (.space 0) snd1 snd2
        | .pair m1a m2a a1 b1, .pair m1b m2b a2 b2 =>
          if m1a != m1b || m2a != m2b then
            .ok false
          else do
            let ok1 <- conv fuel prog tyEnv (.space 0) a1 a2
            if !ok1 then .ok false
            else conv fuel prog tyEnv (.space 0) b1 b2
        | .liftTy d1 t1, .liftTy d2 t2 =>
          if d1 != d2 then .ok false
          else conv fuel prog tyEnv (.space 0) t1 t2
        | .lift a1, .lift a2 =>
          conv fuel prog tyEnv (.space 0) a1 a2
        | .prop, .prop => .ok true
        | .isTrue c1, .isTrue c2 =>
          conv fuel prog tyEnv .boolTy c1 c2
        | .trueIntro, .trueIntro => .ok true
        | .neu n1, .neu n2 => do
          let res <- convNeutral fuel prog tyEnv n1 n2
          .ok res.isSome
        | _, _ => .ok false
  termination_by fuel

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
        | some (.pi _ _ domTy codCl) => do
          let argOk <- conv fuel prog tyEnv domTy a1 a2
          if !argOk then .ok none
          else do
            let resTy <- applyClosure fuel prog codCl a1
            .ok (some resTy)
        | some _ => .ok none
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
      | .fst m1a m2a p1, .fst m1b m2b p2 =>
        if m1a != m1b || m2a != m2b then .ok none
        else do
          match <- convNeutral fuel prog tyEnv p1 p2 with
          | some (.sigma _ _ fstTy _) => .ok (some fstTy)
          | _ => .ok none
      | .snd m1a m2a p1, .snd m1b m2b p2 =>
        if m1a != m1b || m2a != m2b then .ok none
        else do
          match <- convNeutral fuel prog tyEnv p1 p2 with
          | some (.sigma m1 m2 _ sndCl) => do
            let sndTy <- applyClosure fuel prog sndCl (.neu (.fst m1 m2 p1))
            .ok (some sndTy)
          | _ => .ok none
      | .lower v1, .lower v2 => do
        match <- convNeutral fuel prog tyEnv v1 v2 with
        | some (.liftTy _ innerTy) => .ok (some innerTy)
        | _ => .ok none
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
  termination_by fuel
end

end Fun.Core
