module

public import Fun.Elab.Context
import Fun.Elab.Lia

namespace Fun.Elab

open Fun.Common
open Fun.Core

public def elabCtxToCheckCtx (ctx : ElabCtx) : CheckCtx :=
  { entries := ctx.locals.map fun b =>
      { mult := b.mult, ty := b.ty, isCap := b.isCap }
    env := ctx.locals.map fun b => b.val
    lvl := ctx.lvl }

public def ensureBaseTerm (prog : CProgram) (bound : Nat)
    (selfRec : Option SelfRecInfo) (cctx : CheckCtx) (t : Term)
    (expectedBase : Val) : Term :=
  match inferTerm defaultFuel prog bound selfRec .erased false cctx t with
  | .ok actualTy =>
    match conv defaultFuel prog cctx.tyEnv (.space 0) expectedBase actualTy with
    | .ok true => t
    | _ => .unrefine t
  | .error _ => t

mutual
  public def fixQuotedTerm (prog : CProgram) (bound : Nat)
      (selfRec : Option SelfRecInfo) (cctx : CheckCtx) : Term -> Term
    | .isTrue c => .isTrue (fixQuotedTerm prog bound selfRec cctx c)
    | .propAnd l r =>
      let l' := fixQuotedTerm prog bound selfRec cctx l
      let r' := match eval defaultFuel prog cctx.env l' with
        | .ok lVal =>
          fixQuotedTerm prog bound selfRec (cctx.pushFresh .zero lVal false) r
        | .error _ => r
      .propAnd l' r'
    | .primBin op ty l r =>
      let l' := ensureBaseTerm prog bound selfRec cctx
        (fixQuotedTerm prog bound selfRec cctx l) (.intTy ty)
      let r' := ensureBaseTerm prog bound selfRec cctx
        (fixQuotedTerm prog bound selfRec cctx r) (.intTy ty)
      .primBin op ty l' r'
    | .divUnchecked op ty l r nz noOv =>
      let l' := ensureBaseTerm prog bound selfRec cctx
        (fixQuotedTerm prog bound selfRec cctx l) (.intTy ty)
      let r' := ensureBaseTerm prog bound selfRec cctx
        (fixQuotedTerm prog bound selfRec cctx r) (.intTy ty)
      .divUnchecked op ty l' r' nz noOv
    | .predOf ty val =>
      let ty' := fixQuotedTerm prog bound selfRec cctx ty
      let val0 := fixQuotedTerm prog bound selfRec cctx val
      let val' :=
        match eval defaultFuel prog cctx.env ty' with
        | .ok tyVal =>
          match baseOfVal tyVal with
          | .ok bTy => ensureBaseTerm prog bound selfRec cctx val0 bTy
          | .error _ => val0
        | .error _ => val0
      .predOf ty' val'
    | .boolRec m s t e =>
      let s' := ensureBaseTerm prog bound selfRec cctx
        (fixQuotedTerm prog bound selfRec cctx s) .boolTy
      let m' :=
        fixQuotedTerm prog bound selfRec (cctx.pushFresh .many .boolTy false) m
      let t' := fixQuotedTerm prog bound selfRec
        (cctx.pushFresh .zero .propTrue false) t
      let e' := fixQuotedTerm prog bound selfRec
        (cctx.pushFresh .zero .propTrue false) e
      .boolRec m' s' t' e'
    | .app f a =>
      .app (fixQuotedTerm prog bound selfRec cctx f)
        (fixQuotedTerm prog bound selfRec cctx a)
    | .tupleProj ix ar t =>
      .tupleProj ix ar (fixQuotedTerm prog bound selfRec cctx t)
    | .unrefine t => .unrefine (fixQuotedTerm prog bound selfRec cctx t)
    | .letIn m ty v b =>
      let ty' := fixQuotedTerm prog bound selfRec cctx ty
      let v' := fixQuotedTerm prog bound selfRec cctx v
      let b' := match eval defaultFuel prog cctx.env ty',
          eval defaultFuel prog cctx.env v' with
        | .ok tyVal, .ok vVal =>
          fixQuotedTerm prog bound selfRec (cctx.push m tyVal false vVal) b
        | _, _ => b
      .letIn m ty' v' b'
    | .refineTy ty pred =>
      let ty' := fixQuotedTerm prog bound selfRec cctx ty
      let pred' := match eval defaultFuel prog cctx.env ty' with
        | .ok tyVal =>
          fixQuotedTerm prog bound selfRec
            (cctx.pushFresh .many tyVal false) pred
        | .error _ => pred
      .refineTy ty' pred'
    | .tupleLit es => .tupleLit (fixQuotedList prog bound selfRec cctx es)
    | .refineMk v p => .refineMk (fixQuotedTerm prog bound selfRec cctx v) p
    | .liaProof ty p tgt c =>
      .liaProof ty (fixQuotedTerm prog bound selfRec cctx p)
        (fixQuotedTerm prog bound selfRec cctx tgt) c
    | .intEqSubst ty motive lhs rhs eqProof body =>
      .intEqSubst ty
        (fixQuotedTerm prog bound selfRec
          (cctx.pushFresh .many (.intTy ty) false) motive)
        (fixQuotedTerm prog bound selfRec cctx lhs)
        (fixQuotedTerm prog bound selfRec cctx rhs)
        (fixQuotedTerm prog bound selfRec cctx eqProof)
        (fixQuotedTerm prog bound selfRec cctx body)
    | .propWeaken p tgt =>
      .propWeaken (fixQuotedTerm prog bound selfRec cctx p)
        (fixQuotedTerm prog bound selfRec cctx tgt)
    | .propAndIntro l r =>
      .propAndIntro (fixQuotedTerm prog bound selfRec cctx l)
        (fixQuotedTerm prog bound selfRec cctx r)
    | .ann t ty =>
      .ann (fixQuotedTerm prog bound selfRec cctx t)
        (fixQuotedTerm prog bound selfRec cctx ty)
    | .recCall id args p =>
      .recCall id (fixQuotedList prog bound selfRec cctx args)
        (fixQuotedTerm prog bound selfRec cctx p)
    | t => t
  termination_by t => (termSize t, (0 : Nat))
  decreasing_by
    all_goals
      (try dsimp [termSize, termListSize] at *)
      omega

  public def fixQuotedList (prog : CProgram) (bound : Nat)
      (selfRec : Option SelfRecInfo) (cctx : CheckCtx) (es : List Term) :
      List Term :=
    match _hL : es with
    | [] => []
    | e :: rest =>
      have _hPos : 0 < termSize e := termSize_pos e
      fixQuotedTerm prog bound selfRec cctx e ::
        fixQuotedList prog bound selfRec cctx rest
  termination_by (termListSize es, (1 : Nat))
  decreasing_by
    all_goals
      (try subst _hL)
      (try dsimp [termSize, termListSize] at *)
      omega
end

mutual
  public def substTerm (depth : Nat) (rep : Term) : Term -> Term
    | .space l => .space l
    | .cap => .cap
    | .intTy ty => .intTy ty
    | .unitTy => .unitTy
    | .unitLit => .unitLit
    | .unitRec m s b =>
      .unitRec (substTerm (depth + 1) rep m) (substTerm depth rep s)
        (substTerm depth rep b)
    | .boolTy => .boolTy
    | .boolLit b => .boolLit b
    | .boolRec m s t e =>
      .boolRec (substTerm (depth + 1) rep m) (substTerm depth rep s)
        (substTerm (depth + 1) rep t) (substTerm (depth + 1) rep e)
    | .neverTy => .neverTy
    | .neverRec m s =>
      .neverRec (substTerm (depth + 1) rep m) (substTerm depth rep s)
    | .trapAbort r c => .trapAbort r (substTerm depth rep c)
    | .ann t ty => .ann (substTerm depth rep t) (substTerm depth rep ty)
    | .capRef id => .capRef id
    | .pi k m d c =>
      .pi k m (substTerm depth rep d) (substTerm (depth + 1) rep c)
    | .lam b => .lam (substTerm (depth + 1) rep b)
    | .app f a => .app (substTerm depth rep f) (substTerm depth rep a)
    | .var ix =>
      if ix < depth then .var ix
      else if ix == depth then shiftTerm depth 0 rep
      else .var (ix - 1)
    | .defRef id => .defRef id
    | .letIn m ty v b =>
      .letIn m (substTerm depth rep ty) (substTerm depth rep v)
        (substTerm (depth + 1) rep b)
    | .intLit v => .intLit v
    | .primBin op ty l r =>
      .primBin op ty (substTerm depth rep l) (substTerm depth rep r)
    | .tupleTy fs => .tupleTy (substFields depth rep fs)
    | .tupleLit es => .tupleLit (substList depth rep es)
    | .tupleProj ix ar t => .tupleProj ix ar (substTerm depth rep t)
    | .refineTy ty pred =>
      .refineTy (substTerm depth rep ty) (substTerm (depth + 1) rep pred)
    | .baseOf ty => .baseOf (substTerm depth rep ty)
    | .refineMk v p =>
      .refineMk (substTerm depth rep v) (substTerm depth rep p)
    | .unrefine t => .unrefine (substTerm depth rep t)
    | .proofOf t => .proofOf (substTerm depth rep t)
    | .liftTy d ty => .liftTy d (substTerm depth rep ty)
    | .lift v => .lift (substTerm depth rep v)
    | .lower v => .lower (substTerm depth rep v)
    | .prop => .prop
    | .propTrue => .propTrue
    | .propAnd l r =>
      .propAnd (substTerm depth rep l) (substTerm (depth + 1) rep r)
    | .predOf ty v =>
      .predOf (substTerm depth rep ty) (substTerm depth rep v)
    | .propAndIntro l r =>
      .propAndIntro (substTerm depth rep l) (substTerm depth rep r)
    | .propWeaken p tgt =>
      .propWeaken (substTerm depth rep p) (substTerm depth rep tgt)
    | .liaProof ty p tgt c =>
      .liaProof ty (substTerm depth rep p) (substTerm depth rep tgt) c
    | .intEqSubst ty motive lhs rhs eqProof body =>
      .intEqSubst ty (substTerm (depth + 1) rep motive)
        (substTerm depth rep lhs) (substTerm depth rep rhs)
        (substTerm depth rep eqProof) (substTerm depth rep body)
    | .isTrue c => .isTrue (substTerm depth rep c)
    | .trueIntro => .trueIntro
    | .falseElim p => .falseElim (substTerm depth rep p)
    | .divUnchecked op ty l r nz noOv =>
      .divUnchecked op ty (substTerm depth rep l) (substTerm depth rep r)
        (substTerm depth rep nz) (substTerm depth rep noOv)
    | .recCall id args decProof =>
      .recCall id (substList depth rep args) (substTerm depth rep decProof)

  public def substFields (depth : Nat) (rep : Term) :
      List Term -> List Term
    | [] => []
    | f :: fs => substTerm depth rep f :: substFields (depth + 1) rep fs

  public def substList (depth : Nat) (rep : Term) : List Term -> List Term
    | [] => []
    | e :: es => substTerm depth rep e :: substList depth rep es
end

mutual
  /-- Abstracts occurrences of `shiftTerm depth 0 src` in `target` to
      `.var depth` while shifting existing free vars `>= depth` by `+1`. -/
  public def abstractIntSubterm (depth : Nat) (src target : Term) :
      Prod Bool Term :=
    if target == shiftTerm depth 0 src then
      (true, .var depth)
    else
      match _hT : target with
      | .space _ | .cap | .intTy _ | .unitTy | .unitLit | .boolTy
      | .boolLit _ | .neverTy | .capRef _ | .defRef _ | .intLit _ | .prop
      | .propTrue | .trueIntro => (false, target)
      | .var ix =>
        (false, if ix < depth then .var ix else .var (ix + 1))
      | .unitRec m s b =>
        let (c1, m') := abstractIntSubterm (depth + 1) src m
        let (c2, s') := abstractIntSubterm depth src s
        let (c3, b') := abstractIntSubterm depth src b
        (c1 || c2 || c3, .unitRec m' s' b')
      | .boolRec m s t e =>
        let (c1, m') := abstractIntSubterm (depth + 1) src m
        let (c2, s') := abstractIntSubterm depth src s
        let (c3, t') := abstractIntSubterm (depth + 1) src t
        let (c4, e') := abstractIntSubterm (depth + 1) src e
        (c1 || c2 || c3 || c4, .boolRec m' s' t' e')
      | .neverRec m s =>
        let (c1, m') := abstractIntSubterm (depth + 1) src m
        let (c2, s') := abstractIntSubterm depth src s
        (c1 || c2, .neverRec m' s')
      | .trapAbort r c =>
        let (ch, c') := abstractIntSubterm depth src c
        (ch, .trapAbort r c')
      | .ann t ty =>
        let (c1, t') := abstractIntSubterm depth src t
        let (c2, ty') := abstractIntSubterm depth src ty
        (c1 || c2, .ann t' ty')
      | .pi k m d c =>
        let (c1, d') := abstractIntSubterm depth src d
        let (c2, c') := abstractIntSubterm (depth + 1) src c
        (c1 || c2, .pi k m d' c')
      | .lam b =>
        let (ch, b') := abstractIntSubterm (depth + 1) src b
        (ch, .lam b')
      | .app f a =>
        let (c1, f') := abstractIntSubterm depth src f
        let (c2, a') := abstractIntSubterm depth src a
        (c1 || c2, .app f' a')
      | .letIn m ty v b =>
        let (c1, ty') := abstractIntSubterm depth src ty
        let (c2, v') := abstractIntSubterm depth src v
        let (c3, b') := abstractIntSubterm (depth + 1) src b
        (c1 || c2 || c3, .letIn m ty' v' b')
      | .primBin op ty l r =>
        let (c1, l') := abstractIntSubterm depth src l
        let (c2, r') := abstractIntSubterm depth src r
        (c1 || c2, .primBin op ty l' r')
      | .tupleTy fs =>
        let (ch, fs') := abstractIntFields depth src fs
        (ch, .tupleTy fs')
      | .tupleLit es =>
        let (ch, es') := abstractIntList depth src es
        (ch, .tupleLit es')
      | .tupleProj ix ar t =>
        let (ch, t') := abstractIntSubterm depth src t
        (ch, .tupleProj ix ar t')
      | .refineTy ty pred =>
        let (c1, ty') := abstractIntSubterm depth src ty
        let (c2, pred') := abstractIntSubterm (depth + 1) src pred
        (c1 || c2, .refineTy ty' pred')
      | .baseOf ty =>
        let (ch, ty') := abstractIntSubterm depth src ty
        (ch, .baseOf ty')
      | .refineMk v p =>
        let (ch, v') := abstractIntSubterm depth src v
        (ch, .refineMk v' (shiftTerm 1 depth p))
      | .unrefine t =>
        let (ch, t') := abstractIntSubterm depth src t
        (ch, .unrefine t')
      | .proofOf t =>
        let (ch, t') := abstractIntSubterm depth src t
        (ch, .proofOf t')
      | .liftTy d ty =>
        let (ch, ty') := abstractIntSubterm depth src ty
        (ch, .liftTy d ty')
      | .lift v =>
        let (ch, v') := abstractIntSubterm depth src v
        (ch, .lift v')
      | .lower v =>
        let (ch, v') := abstractIntSubterm depth src v
        (ch, .lower v')
      | .propAnd l r =>
        let (c1, l') := abstractIntSubterm depth src l
        let (c2, r') := abstractIntSubterm (depth + 1) src r
        (c1 || c2, .propAnd l' r')
      | .predOf ty v =>
        let (c1, ty') := abstractIntSubterm depth src ty
        let (c2, v') := abstractIntSubterm depth src v
        (c1 || c2, .predOf ty' v')
      | .propAndIntro l r =>
        (false, .propAndIntro (shiftTerm 1 depth l) (shiftTerm 1 depth r))
      | .propWeaken p tgt =>
        (false, .propWeaken (shiftTerm 1 depth p) (shiftTerm 1 depth tgt))
      | .liaProof ty p tgt c =>
        (false, .liaProof ty (shiftTerm 1 depth p) (shiftTerm 1 depth tgt) c)
      | .intEqSubst ty m l r eq b =>
        let (c1, m') := abstractIntSubterm (depth + 1) src m
        let (c2, l') := abstractIntSubterm depth src l
        let (c3, r') := abstractIntSubterm depth src r
        (c1 || c2 || c3, .intEqSubst ty m' l' r'
          (shiftTerm 1 depth eq) (shiftTerm 1 depth b))
      | .isTrue c =>
        let (ch, c') := abstractIntSubterm depth src c
        (ch, .isTrue c')
      | .falseElim p =>
        let (ch, p') := abstractIntSubterm depth src p
        (ch, .falseElim p')
      | .divUnchecked op ty l r nz noOv =>
        let (c1, l') := abstractIntSubterm depth src l
        let (c2, r') := abstractIntSubterm depth src r
        (c1 || c2, .divUnchecked op ty l' r'
          (shiftTerm 1 depth nz) (shiftTerm 1 depth noOv))
      | .recCall id args decProof =>
        let (ch, args') := abstractIntList depth src args
        (ch, .recCall id args' (shiftTerm 1 depth decProof))
  termination_by (termSize target, (0 : Nat))
  decreasing_by
    all_goals
      (try subst _hT)
      (try dsimp [termSize, termListSize] at *)
      omega

  public def abstractIntFields (depth : Nat) (src : Term)
      (fs : List Term) : Prod Bool (List Term) :=
    match _hF : fs with
    | [] => (false, [])
    | f :: rest =>
      have _hPos : 0 < termSize f := termSize_pos f
      let (c1, f') := abstractIntSubterm depth src f
      let (c2, fs') := abstractIntFields (depth + 1) src rest
      (c1 || c2, f' :: fs')
  termination_by (termListSize fs, (1 : Nat))
  decreasing_by
    all_goals
      (try subst _hF)
      (try dsimp [termSize, termListSize] at *)
      omega

  public def abstractIntList (depth : Nat) (src : Term)
      (es : List Term) : Prod Bool (List Term) :=
    match _hE : es with
    | [] => (false, [])
    | e :: rest =>
      have _hPos : 0 < termSize e := termSize_pos e
      let (c1, e') := abstractIntSubterm depth src e
      let (c2, es') := abstractIntList depth src rest
      (c1 || c2, e' :: es')
  termination_by (termListSize es, (1 : Nat))
  decreasing_by
    all_goals
      (try subst _hE)
      (try dsimp [termSize, termListSize] at *)
      omega
end

private structure EqRule where
  ty         : IntType
  canonTerm  : Term
  srcTerm    : Term
  eqCanonSrc : Term
  eqSrcCanon : Term

private structure RewriteStep where
  ty         : IntType
  motive     : Term
  canon      : Term
  src        : Term
  eqCanonSrc : Term
  eqSrcCanon : Term

private def shiftEqRule (delta : Nat) (r : EqRule) : EqRule :=
  { ty := r.ty
    canonTerm := shiftTerm delta 0 r.canonTerm
    srcTerm := shiftTerm delta 0 r.srcTerm
    eqCanonSrc := shiftTerm delta 0 r.eqCanonSrc
    eqSrcCanon := shiftTerm delta 0 r.eqSrcCanon }

private def addDistinctTy (acc : List IntType) (ty : IntType) :
    List IntType :=
  if acc.contains ty then acc else acc ++ [ty]

private def collectCondEqs (fuel : Nat) (prog : CProgram) (cond : Val)
    (acc : List (Prod IntType (Prod Val Val))) :
    Except CoreError (List (Prod IntType (Prod Val Val))) :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel + 1 =>
    match unrefineForConv cond with
    | .neu (.primBin .eq ty l r) =>
      .ok (acc ++ [(ty, unrefineForConv l, unrefineForConv r)])
    | .neu (.boolRec { env := _, body := .boolTy } s tBr
        { env := _, body := .boolLit false }) => do
      let acc1 <- collectCondEqs fuel prog (.neu s) acc
      let thenVal <- applyClosure fuel prog tBr .trueIntro
      collectCondEqs fuel prog thenVal acc1
    | .neu (.boolRec { env := _, body := .boolTy } s
        { env := _, body := .boolLit false }
        { env := _, body := .boolLit true }) =>
      match s with
      | .primBin .eq _ _ _ | .primBin .ne _ _ _
      | .primBin .lt _ _ _ | .primBin .le _ _ _
      | .boolRec { env := _, body := .boolTy } _
          { env := _, body := .boolLit false }
          { env := _, body := .boolLit true } =>
        collectCondEqs fuel prog (boolNotVal (.neu s)) acc
      | _ => .ok acc
    | _ => .ok acc
termination_by fuel

private def collectClauseEqs (prog : CProgram) (clauses : List Val)
    (acc : List (Prod IntType (Prod Val Val))) :
    Except CoreError (List (Prod IntType (Prod Val Val))) :=
  match clauses with
  | [] => .ok acc
  | c :: cs => do
    let acc1 <- match c with
      | .isTrue cond => collectCondEqs defaultFuel prog cond acc
      | _ => .ok acc
    collectClauseEqs prog cs acc1

private def collectHypsEqFacts (ctx : ElabCtx) (loc : Loc)
    (hyps : List (Prod Term Val)) :
    Except FunError (List (Prod IntType (Prod Val Val))) := do
  let mut acc : List (Prod IntType (Prod Val Val)) := []
  for (_, hVal) in hyps do
    match clausesOf defaultFuel ctx.prog hVal with
    | .error e => throw (FunError.elabError loc (toString e))
    | .ok clauses =>
      match collectClauseEqs ctx.prog clauses acc with
      | .error e => throw (FunError.elabError loc (toString e))
      | .ok next => acc := next
  .ok acc

private def findConvNode (prog : CProgram) (tyEnv : List Val) (ty : IntType)
    (v : Val) (ix : Nat) : List Val -> Except CoreError (Option Nat)
  | [] => .ok none
  | a :: rest => do
    let eq <- conv defaultFuel prog tyEnv (.intTy ty) v a
    if eq then .ok (some ix)
    else findConvNode prog tyEnv ty v (ix + 1) rest

private def quoteTypedInt (ctx : ElabCtx) (loc : Loc) (ty : IntType)
    (repairFn : ElabCtx -> Loc -> Term -> Term) (v : Val) :
    Except FunError (Option Term) := do
  let raw <- ctx.quoteVal loc ctx.lvl v
  let cctx := elabCtxToCheckCtx ctx
  let bound := ctx.checkBound
  let preFixed := fixQuotedTerm ctx.prog bound ctx.selfRec cctx raw
  let fixed := fixQuotedTerm ctx.prog bound ctx.selfRec cctx
    (repairFn ctx loc preFixed)
  let t := ensureBaseTerm ctx.prog bound ctx.selfRec cctx fixed (.intTy ty)
  match inferTerm defaultFuel ctx.prog bound ctx.selfRec .erased false
      cctx t with
  | .ok actualTy =>
    match conv defaultFuel ctx.prog cctx.tyEnv (.space 0) (.intTy ty)
        actualTy with
    | .ok true => .ok (some t)
    | _ => .ok none
  | .error _ => .ok none

private def valRank (v : Val) (t : Term) : Prod Nat (Prod Nat Nat) :=
  match v with
  | .intLit _ => (0, (0, termSize t))
  | .neu (.var lvl) => (1, (lvl, termSize t))
  | _ => (2, (0, termSize t))

private def rankLt (a b : Prod Nat (Prod Nat Nat)) : Bool :=
  if a.1 != b.1 then a.1 < b.1
  else if a.2.1 != b.2.1 then a.2.1 < b.2.1
  else a.2.2 < b.2.2

private def pickCanonMember (members : List (Prod Val Term)) :
    Option (Prod (Prod Val Term) (List (Prod Val Term))) :=
  match members with
  | [] => none
  | first :: rest =>
    let best := rest.foldl (fun cur cand =>
      if rankLt (valRank cand.1 cand.2) (valRank cur.1 cur.2) then cand
      else cur) first
    let others := members.filter (fun m => !(m.2 == best.2))
    some (best, others)

private def proveEq (ctx : ElabCtx) (loc : Loc) (ty : IntType)
    (combTerm : Term) (combTy : Val) (lhsTerm rhsTerm : Term)
    (lhsVal rhsVal : Val) : Except FunError (Option Term) := do
  let eqCond := Term.primBin .eq ty lhsTerm rhsTerm
  let eqGoalTerm := Term.isTrue eqCond
  let eqCondVal := evalPrimBin .eq ty lhsVal rhsVal
  let eqGoalVal := Val.isTrue eqCondVal
  match eqCondVal with
  | .boolLit true => .ok (some .trueIntro)
  | _ =>
    match synthesizeLiaCert defaultFuel ctx.prog ctx.tyEnv combTy
        eqGoalVal with
    | .ok (some (certTy, cert)) =>
      .ok (some (.liaProof certTy combTerm eqGoalTerm cert))
    | .ok none => .ok none
    | .error e => .error (FunError.elabError loc (toString e))

private def insertRuleDesc (r : EqRule) : List EqRule -> List EqRule
  | [] => [r]
  | x :: xs =>
    if termSize x.srcTerm < termSize r.srcTerm then r :: x :: xs
    else x :: insertRuleDesc r xs

private def buildEqRulesForTy (ctx : ElabCtx) (loc : Loc) (ty : IntType)
    (combTerm : Term) (combTy : Val) (pairs : List (Prod Val Val))
    (repairFn : ElabCtx -> Loc -> Term -> Term) :
    Except FunError (List EqRule) := do
  let mut nodes : List Val := []
  let mut edges : List (Prod Nat Nat) := []
  for (l, r) in pairs do
    let lIx <- match findConvNode ctx.prog ctx.tyEnv ty l 0 nodes with
      | .ok (some ix) => pure ix
      | .ok none =>
        let ix := nodes.length
        nodes := nodes ++ [l]
        pure ix
      | .error e => throw (FunError.elabError loc (toString e))
    let rIx <- match findConvNode ctx.prog ctx.tyEnv ty r 0 nodes with
      | .ok (some ix) => pure ix
      | .ok none =>
        let ix := nodes.length
        nodes := nodes ++ [r]
        pure ix
      | .error e => throw (FunError.elabError loc (toString e))
    if lIx != rIx then
      edges := edges ++ [(lIx, rIx)]
  let mut comp : Array Nat := (List.range nodes.length).toArray
  for (u, v) in edges do
    let ru := comp[u]?.getD u
    let rv := comp[v]?.getD v
    if ru != rv then
      let keep := min ru rv
      let drop := max ru rv
      comp := comp.map (fun c => if c == drop then keep else c)
  let mut rules : List EqRule := []
  for cid in List.range nodes.length do
    let mut members : List (Prod Val Term) := []
    for ix in List.range nodes.length do
      if comp[ix]? == some cid then
        match nodes[ix]? with
        | some v =>
          match <- quoteTypedInt ctx loc ty repairFn v with
          | some qT => members := members ++ [(v, qT)]
          | none => pure ()
        | none => pure ()
    if members.length >= 2 then
      match pickCanonMember members with
      | none => pure ()
      | some ((canonVal, canonTerm), others) =>
        for (srcVal, srcTerm) in others do
          match <- proveEq ctx loc ty combTerm combTy canonTerm srcTerm
              canonVal srcVal with
          | some eqCS =>
            match <- proveEq ctx loc ty combTerm combTy srcTerm canonTerm
                srcVal canonVal with
            | some eqSC =>
              rules := insertRuleDesc {
                ty := ty
                canonTerm := canonTerm
                srcTerm := srcTerm
                eqCanonSrc := eqCS
                eqSrcCanon := eqSC
              } rules
            | none => pure ()
          | none => pure ()
  .ok rules

private def buildEqRules (ctx : ElabCtx) (loc : Loc)
    (hyps : List (Prod Term Val)) (combTerm : Term) (combTy : Val)
    (repairFn : ElabCtx -> Loc -> Term -> Term) :
    Except FunError (List EqRule) := do
  let facts <- collectHypsEqFacts ctx loc hyps
  let tys := facts.foldl (fun acc (ty, _) => addDistinctTy acc ty) []
  let mut allRules : List EqRule := []
  for ty in tys do
    let tyPairs := facts.filterMap (fun (t, pair) =>
      if t == ty then some pair else none)
    let tyRules <- buildEqRulesForTy ctx loc ty combTerm combTy tyPairs
      repairFn
    for r in tyRules do
      allRules := insertRuleDesc r allRules
  .ok allRules

private def checkMotiveProp (ctx : ElabCtx) (ty : IntType)
    (motive : Term) : Bool :=
  let mCtx := (elabCtxToCheckCtx ctx).pushFresh .many (.intTy ty) false
  match inferTerm defaultFuel ctx.prog ctx.checkBound ctx.selfRec .erased false
      mCtx motive with
  | .ok .prop => true
  | _ => false

private def maxRewriteSteps : Nat := 16

private def rewriteWithRules (ctx : ElabCtx) (rules : List EqRule)
    (initTerm : Term) : Prod Term (List RewriteStep) := Id.run do
  let maxPasses := min 4 (rules.length + 1)
  let mut cur := initTerm
  let mut steps : List RewriteStep := []
  for _ in List.range maxPasses do
    let mut passChanged := false
    for r in rules do
      if steps.length < maxRewriteSteps then
        let (changed, motive) := abstractIntSubterm 0 r.srcTerm cur
        if changed && checkMotiveProp ctx r.ty motive then
          let next := substTerm 0 r.canonTerm motive
          if next != cur then
            cur := next
            steps := steps ++ [{
              ty := r.ty
              motive := motive
              canon := r.canonTerm
              src := r.srcTerm
              eqCanonSrc := r.eqCanonSrc
              eqSrcCanon := r.eqSrcCanon
            }]
            passChanged := true
    if !passChanged || steps.length >= maxRewriteSteps then
      return (cur, steps)
  (cur, steps)

private def isBareIntEqHyp : Val -> Bool
  | .isTrue v =>
    match unrefineForConv v with
    | .neu (.primBin .eq _ _ _) => true
    | _ => false
  | _ => false

/-- Synthesizes `Term.intEqSubst` congruence and equality-substitution proofs
    by canonicalizing integer subterms in local hypotheses and the goal. -/
public def tryEqCongrProof (ctx : ElabCtx) (loc : Loc)
    (hyps : List (Prod Term Val)) (combOpt : Option (Prod Term Val))
    (targetTerm : Term)
    (repairFn : ElabCtx -> Loc -> Term -> Term)
    (proveFn : ElabCtx -> Loc -> Val -> Val -> Except FunError Term) :
    Except FunError (Option Term) := do
  match combOpt with
  | none => .ok none
  | some (combTerm, combTy) =>
    let rules0 <- buildEqRules ctx loc hyps combTerm combTy repairFn
    if rules0.isEmpty then
      .ok none
    else
      let mut ctx' := ctx
      let mut wrappers : List (Prod Term Term) := []
      for (hTerm0, hVal0) in hyps do
        if !isBareIntEqHyp hVal0 then
          let rawHTy <- ctx.quoteVal loc ctx.lvl hVal0
          let cctx := elabCtxToCheckCtx ctx
          let preHTy := fixQuotedTerm ctx.prog ctx.checkBound ctx.selfRec cctx
            rawHTy
          let hTy0 := fixQuotedTerm ctx.prog ctx.checkBound ctx.selfRec cctx
            (repairFn ctx loc preHTy)
          let shiftK := wrappers.length
          let hTyShifted := shiftTerm shiftK 0 hTy0
          let hTermShifted := shiftTerm shiftK 0 hTerm0
          let rulesShifted := rules0.map (shiftEqRule shiftK)
          let (hCanonTyTerm, hypSteps) :=
            rewriteWithRules ctx' rulesShifted hTyShifted
          if !hypSteps.isEmpty then
            let hCanonVal <- ctx'.evalTerm loc hCanonTyTerm
            match hCanonVal with
            | .propTrue | .isTrue (.boolLit true) => pure ()
            | _ =>
              let hCanonTerm := hypSteps.foldl (fun acc s =>
                .intEqSubst s.ty s.motive s.src s.canon s.eqSrcCanon acc)
                hTermShifted
              wrappers := wrappers ++ [(hCanonTyTerm, hCanonTerm)]
              ctx' := ctx'.pushLocal "" .zero hCanonVal .trueIntro false
      let shiftK := wrappers.length
      let goalShifted := shiftTerm shiftK 0 targetTerm
      let rulesShifted := rules0.map (shiftEqRule shiftK)
      let (canonGoalTerm, goalSteps) :=
        rewriteWithRules ctx' rulesShifted goalShifted
      if wrappers.isEmpty && goalSteps.isEmpty then
        .ok none
      else
        let canonGoalVal <- ctx'.evalTerm loc canonGoalTerm
        match proveFn ctx' loc canonGoalVal canonGoalVal with
        | .error _ => .ok none
        | .ok innerProof =>
          let wrappedGoal := goalSteps.foldr (fun s acc =>
            .intEqSubst s.ty s.motive s.canon s.src s.eqCanonSrc acc)
            innerProof
          let finalProof := wrappers.foldr (fun (tyT, valT) acc =>
            .letIn .zero tyT valT acc) wrappedGoal
          .ok (some finalProof)

end Fun.Elab
