module

public import Fun.Core.NbE
import Fun.Core.Lia

namespace Fun.Elab

open Fun.Common
open Fun.Core

private def maxFmSteps : Nat := 64
private def maxFmIneqs : Nat := 256
private def defaultSplitDepth : Nat := 3
private def unwrapBoundSplitDepth : Nat := 2

private def addDistinctTy (acc : List IntType) (ty : IntType) :
    List IntType :=
  if acc.contains ty then acc else acc ++ [ty]

private def unwrapGoalCond (fuel : Nat) (cond : Val) :
    Except CoreError (Option Val) :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel + 1 =>
    match unrefineForConv cond with
    | .boolLit false => .ok (some (.boolLit false))
    | .neu (.primBin op ty l r) =>
      if isCmpOp op then .ok (some (.neu (.primBin op ty l r)))
      else .ok none
    | .neu (.boolRec { env := _, body := .boolTy } s
        { env := _, body := .boolLit false }
        { env := _, body := .boolLit true }) =>
      match s with
      | .primBin .eq _ _ _ | .primBin .ne _ _ _
      | .primBin .lt _ _ _ | .primBin .le _ _ _
      | .boolRec { env := _, body := .boolTy } _
          { env := _, body := .boolLit false }
          { env := _, body := .boolLit true } =>
        unwrapGoalCond fuel (boolNotVal (.neu s))
      | _ => .ok none
    | _ => .ok none
termination_by fuel

private def collectCondIntTypes (fuel : Nat) (prog : CProgram) (cond : Val)
    (acc : List IntType) : Except CoreError (List IntType) :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel + 1 =>
    match unrefineForConv cond with
    | .neu (.primBin op ty _ _) =>
      .ok (if isCmpOp op then addDistinctTy acc ty else acc)
    | .neu (.boolRec { env := _, body := .boolTy } s tBr
        { env := _, body := .boolLit false }) => do
      let acc1 <- collectCondIntTypes fuel prog (.neu s) acc
      let thenVal <- applyClosure fuel prog tBr .trueIntro
      collectCondIntTypes fuel prog thenVal acc1
    | .neu (.boolRec { env := _, body := .boolTy } s
        { env := _, body := .boolLit false }
        { env := _, body := .boolLit true }) =>
      match s with
      | .primBin .eq _ _ _ | .primBin .ne _ _ _
      | .primBin .lt _ _ _ | .primBin .le _ _ _
      | .boolRec { env := _, body := .boolTy } _
          { env := _, body := .boolLit false }
          { env := _, body := .boolLit true } =>
        collectCondIntTypes fuel prog (boolNotVal (.neu s)) acc
      | _ => .ok acc
    | _ => .ok acc
termination_by fuel

private def collectClauseIntTypes (fuel : Nat) (prog : CProgram)
    (clauses : List Val) (acc : List IntType) :
    Except CoreError (List IntType) :=
  match clauses with
  | [] => .ok acc
  | c :: cs => do
    let acc1 <- match c with
      | .isTrue cond => collectCondIntTypes fuel prog cond acc
      | _ => .ok acc
    collectClauseIntTypes fuel prog cs acc1

/-- Infers candidate fixed-width integer types for LIA proof synthesis. -/
public def inferLiaTargetTy (fuel : Nat) (prog : CProgram)
    (pVal tVal : Val) : Except CoreError (List IntType) :=
  match tVal with
  | .isTrue goalCond => do
    match <- unwrapGoalCond fuel goalCond with
    | none => .ok []
    | some (.neu (.primBin _ ty _ _)) => .ok [ty]
    | some (.boolLit false) => do
      let clauses <- clausesOf fuel prog pVal
      collectClauseIntTypes fuel prog clauses []
    | some _ => .ok []
  | _ => .ok []

private structure ActiveIneq where
  coeffs  : List Int
  const   : Int
  weights : List (Prod Nat Nat)

private inductive NormalizeRes where
  | found (weights : List (Prod Nat Nat))
  | ok    (active : List ActiveIneq)

private def isAllZero (cs : List Int) : Bool :=
  cs.all (fun c => c == 0)

private def scaleWeights (k : Nat) (ws : List (Prod Nat Nat)) :
    List (Prod Nat Nat) :=
  if k == 0 then []
  else ws.map (fun (idx, w) => (idx, k * w))

private def mergeWeights (ws1 ws2 : List (Prod Nat Nat)) :
    List (Prod Nat Nat) :=
  match ws1, ws2 with
  | [], _ => ws2
  | _, [] => ws1
  | (i1, w1) :: r1, (i2, w2) :: r2 =>
    if i1 < i2 then
      (i1, w1) :: mergeWeights r1 ((i2, w2) :: r2)
    else if i2 < i1 then
      (i2, w2) :: mergeWeights ((i1, w1) :: r1) r2
    else
      (i1, w1 + w2) :: mergeWeights r1 r2
termination_by ws1.length + ws2.length

private def addScaledWeights (m1 : Nat) (ws1 : List (Prod Nat Nat))
    (m2 : Nat) (ws2 : List (Prod Nat Nat)) : List (Prod Nat Nat) :=
  mergeWeights (scaleWeights m1 ws1) (scaleWeights m2 ws2)

private def insertDedup (q : ActiveIneq) :
    List ActiveIneq -> List ActiveIneq
  | [] => [q]
  | x :: xs =>
    if x.coeffs == q.coeffs then
      if q.const > x.const then q :: xs else x :: xs
    else
      x :: insertDedup q xs

private def insertBounded (q : ActiveIneq) (acc : List ActiveIneq) :
    List ActiveIneq :=
  let next := insertDedup q acc
  if next.length <= maxFmIneqs then next else acc

private def initActiveAux (ix : Nat) (acc : List ActiveIneq) :
    List LinIneq -> NormalizeRes
  | [] => .ok acc
  | q :: rest =>
    if isAllZero q.coeffs then
      if 0 < q.const then .found [(ix, 1)]
      else initActiveAux (ix + 1) acc rest
    else
      let item : ActiveIneq := {
        coeffs := q.coeffs
        const := q.const
        weights := [(ix, 1)]
      }
      initActiveAux (ix + 1) (insertBounded item acc) rest

private def splitOnVar (v : Nat) :
    List ActiveIneq ->
    Prod (List ActiveIneq) (Prod (List ActiveIneq) (List ActiveIneq))
  | [] => ([], ([], []))
  | q :: rest =>
    let (pos, (neg, zero)) := splitOnVar v rest
    let c := q.coeffs[v]?.getD 0
    if c > 0 then (q :: pos, (neg, zero))
    else if c < 0 then (pos, (q :: neg, zero))
    else (pos, (neg, q :: zero))

private def dropPureSignAux (v numAtoms : Nat) (active : List ActiveIneq) :
    List ActiveIneq :=
  if v < numAtoms then
    let (pos, (neg, zero)) := splitOnVar v active
    let next := if pos.isEmpty || neg.isEmpty then zero else active
    dropPureSignAux (v + 1) numAtoms next
  else
    active
termination_by numAtoms - v

private def dropPureSignLoop (rounds numAtoms : Nat)
    (active : List ActiveIneq) : List ActiveIneq :=
  match rounds with
  | 0 => active
  | rounds + 1 =>
    let next := dropPureSignAux 0 numAtoms active
    if next.length == active.length then next
    else dropPureSignLoop rounds numAtoms next

private def pickBestVarAux (v numAtoms : Nat) (active : List ActiveIneq)
    (best : Option (Prod Nat Nat)) : Option Nat :=
  if v < numAtoms then
    let (pos, (neg, _)) := splitOnVar v active
    let nextBest :=
      if pos.isEmpty || neg.isEmpty then best
      else
        let score := pos.length * neg.length
        match best with
        | none => some (v, score)
        | some (_, bScore) =>
          if score < bScore then some (v, score) else best
    pickBestVarAux (v + 1) numAtoms active nextBest
  else
    best.map Prod.fst
termination_by numAtoms - v

private def combinePair (v : Nat) (qPos qNeg : ActiveIneq) : ActiveIneq :=
  let a := (qPos.coeffs[v]?.getD 0).toNat
  let b := (-(qNeg.coeffs[v]?.getD 0)).toNat
  let g := Nat.gcd a b
  let mb := if g == 0 then 1 else b / g
  let ma := if g == 0 then 1 else a / g
  { coeffs := List.zipWith (fun c1 c2 => (mb : Int) * c1 + (ma : Int) * c2)
      qPos.coeffs qNeg.coeffs
    const := (mb : Int) * qPos.const + (ma : Int) * qNeg.const
    weights := addScaledWeights mb qPos.weights ma qNeg.weights }

private def combineWithNegs (v : Nat) (qPos : ActiveIneq)
    (negs acc : List ActiveIneq) : NormalizeRes :=
  match negs with
  | [] => .ok acc
  | qNeg :: rest =>
    let res := combinePair v qPos qNeg
    if isAllZero res.coeffs then
      if 0 < res.const then .found res.weights
      else combineWithNegs v qPos rest acc
    else
      let next := insertBounded res acc
      if next.length >= maxFmIneqs then .ok next
      else combineWithNegs v qPos rest next

private def combinePairs (v : Nat) (poss negs acc : List ActiveIneq) :
    NormalizeRes :=
  match poss with
  | [] => .ok acc
  | qPos :: rest =>
    match combineWithNegs v qPos negs acc with
    | .found ws => .found ws
    | .ok next =>
      if next.length >= maxFmIneqs then .ok next
      else combinePairs v rest negs next

private def fmStepLoop (steps numAtoms : Nat) (active : List ActiveIneq) :
    Option (List (Prod Nat Nat)) :=
  match steps with
  | 0 => none
  | steps + 1 =>
    let pruned := dropPureSignLoop 2 numAtoms active
    if pruned.isEmpty then none
    else
      match pickBestVarAux 0 numAtoms pruned none with
      | none => none
      | some v =>
        let (pos, (neg, zero)) := splitOnVar v pruned
        match combinePairs v pos neg zero with
        | .found ws => some ws
        | .ok next => fmStepLoop steps numAtoms next

/-- Fourier-Motzkin solver returning exact `Nat` Farkas weights. -/
private def solveFarkas (numAtoms : Nat) (ineqs : List LinIneq) :
    Option (List (Prod Nat Nat)) :=
  match initActiveAux 0 [] ineqs with
  | .found ws => some ws
  | .ok active => fmStepLoop maxFmSteps numAtoms active

mutual
  private def trySplitIndices (depth numAtoms k : Nat)
      (ineqs : List LinIneq) (nePool : List (Prod AtomRef AtomRef)) :
      Option LiaCert :=
    match k with
    | 0 => none
    | idx + 1 =>
      match nePool[idx]? with
      | none => trySplitIndices depth numAtoms idx ineqs nePool
      | some (l, r) =>
        let ltIneq := ineqSub numAtoms l r 1
        let gtIneq := ineqSub numAtoms r l 1
        match solveWithSplits depth numAtoms idx (ineqs ++ [ltIneq]) nePool with
        | some ltCert =>
          match solveWithSplits depth numAtoms idx (ineqs ++ [gtIneq])
              nePool with
          | some gtCert => some (.splitNe idx ltCert gtCert)
          | none => trySplitIndices depth numAtoms idx ineqs nePool
        | none => trySplitIndices depth numAtoms idx ineqs nePool
  termination_by (depth + 1, k)

  private def solveWithSplits (depth numAtoms maxIdx : Nat)
      (ineqs : List LinIneq) (nePool : List (Prod AtomRef AtomRef)) :
      Option LiaCert :=
    match solveFarkas numAtoms ineqs with
    | some ws => some (.farkas ws)
    | none =>
      match depth with
      | 0 => none
      | depth' + 1 =>
        trySplitIndices depth' numAtoms maxIdx ineqs nePool
  termination_by (depth + 1, 0)
end

private def solveWithUnwraps (ty : IntType) (numAtoms : Nat)
    (ineqs : List LinIneq) (nePool : List (Prod AtomRef AtomRef))
    (wraps : List WrapCand) (wrapIdx : Nat) : Option LiaCert :=
  match solveWithSplits defaultSplitDepth numAtoms nePool.length
      ineqs nePool with
  | some cert => some cert
  | none =>
    if wrapIdx < wraps.length then
      match wraps[wrapIdx]? with
      | none => none
      | some w =>
        if numAtoms <= w.resAtom then
          solveWithUnwraps ty numAtoms ineqs nePool wraps (wrapIdx + 1)
        else
          let expr := if w.isAdd then
            ineqAdd numAtoms w.lhs w.rhs 0
          else
            ineqSub numAtoms w.lhs w.rhs 0
          let loIneq : LinIneq := {
            coeffs := expr.coeffs
            const := expr.const - ty.minInt + 1
          }
          let hiIneq : LinIneq := {
            coeffs := expr.coeffs.map (fun c => -c)
            const := -expr.const + ty.maxInt + 1
          }
          let boundCerts :=
            match solveWithSplits unwrapBoundSplitDepth numAtoms nePool.length
                (ineqs ++ [loIneq]) nePool with
            | some loCert =>
              match solveWithSplits unwrapBoundSplitDepth numAtoms nePool.length
                  (ineqs ++ [hiIneq]) nePool with
              | some hiCert => some (loCert, hiCert)
              | none => none
            | none => none
          match boundCerts with
          | some (loCert, hiCert) =>
            let resCoeffs := unitCoeffs numAtoms w.resAtom 1
            let eqLo : LinIneq := {
              coeffs := List.zipWith (fun a b => a - b) resCoeffs expr.coeffs
              const := -expr.const
            }
            let eqHi : LinIneq := {
              coeffs := List.zipWith (fun a b => a - b) expr.coeffs resCoeffs
              const := expr.const
            }
            match solveWithUnwraps ty numAtoms (ineqs ++ [eqLo, eqHi])
                nePool wraps (wrapIdx + 1) with
            | some cont => some (.unwrap wrapIdx loCert hiCert cont)
            | none => none
          | none =>
            solveWithUnwraps ty numAtoms ineqs nePool wraps (wrapIdx + 1)
    else
      none
termination_by wraps.length - wrapIdx

private def trySynthForTys (fuel : Nat) (prog : CProgram)
    (tyEnv : List Val) (pVal tVal : Val) :
    List IntType -> Except CoreError (Option (Prod IntType LiaCert))
  | [] => .ok none
  | ty :: rest => do
    match <- extractLiaProblem fuel prog tyEnv ty pVal tVal with
    | none => trySynthForTys fuel prog tyEnv pVal tVal rest
    | some prob =>
      match solveWithUnwraps prob.ty prob.atoms.length prob.ineqs
          prob.nePool prob.wraps 0 with
      | some cert =>
        if verifyLiaCert prob.ty prob.atoms.length prob.ineqs
            prob.nePool prob.wraps cert then
          .ok (some (ty, cert))
        else
          trySynthForTys fuel prog tyEnv pVal tVal rest
      | none => trySynthForTys fuel prog tyEnv pVal tVal rest

/-- Synthesizes and self-checks a `LiaCert` proving `pVal |- tVal`. -/
public def synthesizeLiaCert (fuel : Nat) (prog : CProgram)
    (tyEnv : List Val) (pVal tVal : Val) :
    Except CoreError (Option (Prod IntType LiaCert)) := do
  let tys <- inferLiaTargetTy fuel prog pVal tVal
  trySynthForTys fuel prog tyEnv pVal tVal tys

end Fun.Elab
