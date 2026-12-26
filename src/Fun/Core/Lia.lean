module

public import Fun.Core.NbE

namespace Fun.Core

open Fun.Common

public inductive AtomRef where
  | const (n : Int)
  | atom  (ix : Nat)
  deriving Repr, DecidableEq

public instance : BEq AtomRef := instBEqOfDecidableEq

public instance : LawfulBEq AtomRef where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

public structure LinIneq where
  coeffs : List Int
  const  : Int
  deriving Repr, DecidableEq

public structure WrapCand where
  resAtom : Nat
  isAdd   : Bool
  lhs     : AtomRef
  rhs     : AtomRef
  deriving Repr, DecidableEq

public structure RemCand where
  resAtom : Nat
  rhs     : AtomRef
  deriving Repr, DecidableEq

public structure LiaProblem where
  ty     : IntType
  atoms  : List Val
  ineqs  : List LinIneq
  nePool : List (Prod AtomRef AtomRef)
  wraps  : List WrapCand
  deriving Repr

public inductive LiaAtom where
  | falseLit
  | cmp (op : CoreBinOp) (lhs rhs : Val)
  deriving Repr

public inductive EncodedAtom where
  | falseLit
  | cmp (op : CoreBinOp) (lhs rhs : AtomRef)
  deriving Repr

public structure RegState where
  atoms : List Val
  wraps : List WrapCand
  rems  : List RemCand
  deriving Repr

@[expose] public def isCmpOp : CoreBinOp -> Bool
  | .eq | .ne | .lt | .le => true
  | _ => false

@[expose] public def unpackCond (fuel : Nat) (prog : CProgram) (ty : IntType)
    (cond : Val) : Except CoreError (List LiaAtom) :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel + 1 =>
    match unrefineForConv cond with
    | .boolLit false => .ok [.falseLit]
    | .neu (.primBin op ty' l r) =>
      if ty' == ty && isCmpOp op then
        .ok [.cmp op l r]
      else
        .ok []
    | .neu (.boolRec { env := _, body := .boolTy } s tBr
        { env := _, body := .boolLit false }) => do
      let ps <- unpackCond fuel prog ty (.neu s)
      let thenVal <- applyClosure fuel prog tBr .trueIntro
      let qs <- unpackCond fuel prog ty thenVal
      .ok (ps ++ qs)
    | .neu (.boolRec { env := _, body := .boolTy } s
        { env := _, body := .boolLit false }
        { env := _, body := .boolLit true }) =>
      match s with
      | .primBin .eq _ _ _ | .primBin .ne _ _ _
      | .primBin .lt _ _ _ | .primBin .le _ _ _
      | .boolRec { env := _, body := .boolTy } _
          { env := _, body := .boolLit false }
          { env := _, body := .boolLit true } =>
        unpackCond fuel prog ty (boolNotVal (.neu s))
      | _ => .ok []
    | _ => .ok []
termination_by fuel

@[expose] public def unpackClauseList (fuel : Nat) (prog : CProgram)
    (ty : IntType) : List Val -> Except CoreError (List LiaAtom)
  | [] => .ok []
  | c :: cs => do
    let head <- match c with
      | .isTrue cond => unpackCond fuel prog ty cond
      | _ => .ok []
    let tail <- unpackClauseList fuel prog ty cs
    .ok (head ++ tail)

@[expose] public def normalizeGoal (fuel : Nat) (ty : IntType)
    (cond : Val) : Except CoreError (Option LiaAtom) :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel + 1 =>
    match unrefineForConv cond with
    | .boolLit false => .ok (some .falseLit)
    | .neu (.primBin op ty' l r) =>
      if ty' == ty && isCmpOp op then
        .ok (some (.cmp op l r))
      else
        .ok none
    | .neu (.boolRec { env := _, body := .boolTy } s
        { env := _, body := .boolLit false }
        { env := _, body := .boolLit true }) =>
      match s with
      | .primBin .eq _ _ _ | .primBin .ne _ _ _
      | .primBin .lt _ _ _ | .primBin .le _ _ _
      | .boolRec { env := _, body := .boolTy } _
          { env := _, body := .boolLit false }
          { env := _, body := .boolLit true } =>
        normalizeGoal fuel ty (boolNotVal (.neu s))
      | _ => .ok none
    | _ => .ok none
termination_by fuel

@[expose] public def findAtomAux (fuel : Nat) (prog : CProgram)
    (tyEnv : List Val) (ty : IntType) (v : Val) (ix : Nat) :
    List Val -> Except CoreError (Option Nat)
  | [] => .ok none
  | a :: rest => do
    let eq <- conv fuel prog tyEnv (.intTy ty) v a
    if eq then .ok (some ix)
    else findAtomAux fuel prog tyEnv ty v (ix + 1) rest

@[expose] public def registerAtom (fuel : Nat) (prog : CProgram)
    (tyEnv : List Val) (ty : IntType) (st : RegState) (v : Val) :
    Except CoreError (Prod AtomRef RegState) :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel + 1 =>
    let v' := unrefineForConv v
    match v' with
    | .intLit iv =>
      if iv.ty == ty then .ok (.const iv.toInt, st)
      else do
        match <- findAtomAux fuel prog tyEnv ty v' 0 st.atoms with
        | some ix => .ok (.atom ix, st)
        | none =>
          let ix := st.atoms.length
          .ok (.atom ix, { st with atoms := st.atoms ++ [v'] })
    | _ => do
      match <- findAtomAux fuel prog tyEnv ty v' 0 st.atoms with
      | some ix => .ok (.atom ix, st)
      | none =>
        match v' with
        | .neu (.primBin op ty' a b) =>
          if ty' == ty && (op == .wrappingAdd || op == .wrappingSub) then do
            let (aRef, st1) <- registerAtom fuel prog tyEnv ty st a
            let (bRef, st2) <- registerAtom fuel prog tyEnv ty st1 b
            match <- findAtomAux fuel prog tyEnv ty v' 0 st2.atoms with
            | some ix => .ok (.atom ix, st2)
            | none =>
              let ix := st2.atoms.length
              let cand : WrapCand := {
                resAtom := ix
                isAdd := (op == .wrappingAdd)
                lhs := aRef
                rhs := bRef
              }
              let st3 : RegState := {
                atoms := st2.atoms ++ [v']
                wraps := st2.wraps ++ [cand]
                rems := st2.rems
              }
              .ok (.atom ix, st3)
          else
            let ix := st.atoms.length
            .ok (.atom ix, { st with atoms := st.atoms ++ [v'] })
        | .neu (.divUnchecked .rem ty' _ b _ _) =>
          if ty' == ty && !ty.signed then do
            let (bRef, st1) <- registerAtom fuel prog tyEnv ty st b
            match <- findAtomAux fuel prog tyEnv ty v' 0 st1.atoms with
            | some ix => .ok (.atom ix, st1)
            | none =>
              let ix := st1.atoms.length
              let cand : RemCand := { resAtom := ix, rhs := bRef }
              let st2 : RegState := {
                atoms := st1.atoms ++ [v']
                wraps := st1.wraps
                rems := st1.rems ++ [cand]
              }
              .ok (.atom ix, st2)
          else
            let ix := st.atoms.length
            .ok (.atom ix, { st with atoms := st.atoms ++ [v'] })
        | _ =>
          let ix := st.atoms.length
          .ok (.atom ix, { st with atoms := st.atoms ++ [v'] })
termination_by fuel

@[expose] public def encodeAtoms (fuel : Nat) (prog : CProgram)
    (tyEnv : List Val) (ty : IntType) (st : RegState) :
    List LiaAtom -> Except CoreError (Prod (List EncodedAtom) RegState)
  | [] => .ok ([], st)
  | .falseLit :: rest => do
    let (es, st') <- encodeAtoms fuel prog tyEnv ty st rest
    .ok (.falseLit :: es, st')
  | .cmp op l r :: rest => do
    let (lRef, st1) <- registerAtom fuel prog tyEnv ty st l
    let (rRef, st2) <- registerAtom fuel prog tyEnv ty st1 r
    let (es, st3) <- encodeAtoms fuel prog tyEnv ty st2 rest
    .ok (.cmp op lRef rRef :: es, st3)

@[expose] public def zeroCoeffs (numAtoms : Nat) : List Int :=
  List.replicate numAtoms 0

@[expose] public def unitCoeffs (numAtoms ix : Nat) (v : Int) : List Int :=
  (List.range numAtoms).map (fun j => if j == ix then v else 0)

@[expose] public def atomCoeffs (numAtoms : Nat) (sign : Int) :
    AtomRef -> List Int
  | .const _ => zeroCoeffs numAtoms
  | .atom ix => unitCoeffs numAtoms ix sign

@[expose] public def atomConst (sign : Int) : AtomRef -> Int
  | .const n => sign * n
  | .atom _ => 0

@[expose] public def ineqSub (numAtoms : Nat) (l r : AtomRef)
    (c : Int) : LinIneq :=
  let lCoeffs := atomCoeffs numAtoms 1 l
  let rCoeffs := atomCoeffs numAtoms (-1) r
  { coeffs := List.zipWith (fun a b => a + b) lCoeffs rCoeffs
    const := atomConst 1 l + atomConst (-1) r + c }

@[expose] public def ineqAdd (numAtoms : Nat) (l r : AtomRef)
    (c : Int) : LinIneq :=
  let lCoeffs := atomCoeffs numAtoms 1 l
  let rCoeffs := atomCoeffs numAtoms 1 r
  { coeffs := List.zipWith (fun a b => a + b) lCoeffs rCoeffs
    const := atomConst 1 l + atomConst 1 r + c }

@[expose] public def boundIneqsAux (ty : IntType) (numAtoms ix : Nat) :
    List LinIneq :=
  if ix < numAtoms then
    let lo : LinIneq := {
      coeffs := unitCoeffs numAtoms ix (-1)
      const := ty.minInt
    }
    let hi : LinIneq := {
      coeffs := unitCoeffs numAtoms ix 1
      const := -ty.maxInt
    }
    lo :: hi :: boundIneqsAux ty numAtoms (ix + 1)
  else
    []
termination_by numAtoms - ix

@[expose] public def hypIneqs (numAtoms : Nat) :
    EncodedAtom -> Prod (List LinIneq) (List (Prod AtomRef AtomRef))
  | .falseLit => ([{ coeffs := zeroCoeffs numAtoms, const := 1 }], [])
  | .cmp .le l r => ([ineqSub numAtoms l r 0], [])
  | .cmp .lt l r => ([ineqSub numAtoms l r 1], [])
  | .cmp .eq l r =>
    ([ineqSub numAtoms l r 0, ineqSub numAtoms r l 0], [])
  | .cmp .ne l r => ([], [(l, r)])
  | .cmp _ _ _ => ([], [])

@[expose] public def collectHypIneqs (numAtoms : Nat) :
    List EncodedAtom -> Prod (List LinIneq) (List (Prod AtomRef AtomRef))
  | [] => ([], [])
  | h :: rest =>
    let (hIneqs, hNe) := hypIneqs numAtoms h
    let (rIneqs, rNe) := collectHypIneqs numAtoms rest
    (hIneqs ++ rIneqs, hNe ++ rNe)

@[expose] public def goalIneqs (numAtoms : Nat) :
    EncodedAtom -> Prod (List LinIneq) (List (Prod AtomRef AtomRef))
  | .falseLit => ([], [])
  | .cmp .le l r => ([ineqSub numAtoms r l 1], [])
  | .cmp .lt l r => ([ineqSub numAtoms r l 0], [])
  | .cmp .ne l r =>
    ([ineqSub numAtoms l r 0, ineqSub numAtoms r l 0], [])
  | .cmp .eq l r => ([], [(l, r)])
  | .cmp _ _ _ => ([], [])

@[expose] public def collectRemIneqs (numAtoms : Nat) :
    List RemCand -> List LinIneq
  | [] => []
  | r :: rest =>
    ineqSub numAtoms (.atom r.resAtom) r.rhs 1 ::
      collectRemIneqs numAtoms rest

@[expose] public def extractLiaProblem (fuel : Nat) (prog : CProgram)
    (tyEnv : List Val) (ty : IntType) (pVal tVal : Val) :
    Except CoreError (Option LiaProblem) :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel + 1 => do
    match tVal with
    | .isTrue goalCond =>
      match <- normalizeGoal fuel ty goalCond with
      | none => .ok none
      | some goalAtom => do
        let clauses <- clausesOf fuel prog pVal
        let hypAtoms <- unpackClauseList fuel prog ty clauses
        let initSt : RegState := { atoms := [], wraps := [], rems := [] }
        let (encHyps, st1) <- encodeAtoms fuel prog tyEnv ty initSt hypAtoms
        let (encGoals, st2) <-
          encodeAtoms fuel prog tyEnv ty st1 [goalAtom]
        match encGoals with
        | [encGoal] =>
          let numAtoms := st2.atoms.length
          let bounds := boundIneqsAux ty numAtoms 0
          let (hIneqs, hNe) := collectHypIneqs numAtoms encHyps
          let (gIneqs, gNe) := goalIneqs numAtoms encGoal
          let remIneqs := collectRemIneqs numAtoms st2.rems
          .ok (some {
            ty := ty
            atoms := st2.atoms
            ineqs := bounds ++ hIneqs ++ gIneqs ++ remIneqs
            nePool := hNe ++ gNe
            wraps := st2.wraps
          })
        | _ => .ok none
    | _ => .ok none

@[expose] public def sumFarkasTerms (numAtoms : Nat) (ineqs : List LinIneq)
    (acc : LinIneq) : List (Prod Nat Nat) -> Option LinIneq
  | [] => some acc
  | (idx, w) :: rest =>
    match ineqs[idx]? with
    | none => none
    | some q =>
      if q.coeffs.length != numAtoms then none
      else
        let next : LinIneq := {
          coeffs := List.zipWith (fun a b => a + (w : Int) * b)
            acc.coeffs q.coeffs
          const := acc.const + (w : Int) * q.const
        }
        sumFarkasTerms numAtoms ineqs next rest

@[expose] public def verifyLiaCert (ty : IntType) (numAtoms : Nat)
    (ineqs : List LinIneq) (nePool : List (Prod AtomRef AtomRef))
    (wraps : List WrapCand) : LiaCert -> Bool
  | .farkas terms =>
    let zero : LinIneq := { coeffs := zeroCoeffs numAtoms, const := 0 }
    match sumFarkasTerms numAtoms ineqs zero terms with
    | none => false
    | some sum => sum.coeffs.all (fun c => c == 0) && decide (0 < sum.const)
  | .unwrap idx loCert hiCert cont =>
    match wraps[idx]? with
    | none => false
    | some w =>
      if numAtoms <= w.resAtom then false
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
        let resCoeffs := unitCoeffs numAtoms w.resAtom 1
        let eqLo : LinIneq := {
          coeffs := List.zipWith (fun a b => a - b) resCoeffs expr.coeffs
          const := -expr.const
        }
        let eqHi : LinIneq := {
          coeffs := List.zipWith (fun a b => a - b) expr.coeffs resCoeffs
          const := expr.const
        }
        verifyLiaCert ty numAtoms (ineqs ++ [loIneq]) nePool wraps loCert &&
          verifyLiaCert ty numAtoms (ineqs ++ [hiIneq]) nePool wraps hiCert &&
          verifyLiaCert ty numAtoms (ineqs ++ [eqLo, eqHi]) nePool wraps cont
  | .splitNe idx ltCert gtCert =>
    match nePool[idx]? with
    | none => false
    | some (l, r) =>
      let ltIneq := ineqSub numAtoms l r 1
      let gtIneq := ineqSub numAtoms r l 1
      verifyLiaCert ty numAtoms (ineqs ++ [ltIneq]) nePool wraps ltCert &&
        verifyLiaCert ty numAtoms (ineqs ++ [gtIneq]) nePool wraps gtCert

@[expose] public def liaCheck (fuel : Nat) (prog : CProgram)
    (tyEnv : List Val) (ty : IntType) (pVal tVal : Val)
    (cert : LiaCert) : Except CoreError Bool := do
  match <- extractLiaProblem fuel prog tyEnv ty pVal tVal with
  | none => .ok false
  | some prob =>
    .ok (verifyLiaCert prob.ty prob.atoms.length prob.ineqs
      prob.nePool prob.wraps cert)

end Fun.Core
