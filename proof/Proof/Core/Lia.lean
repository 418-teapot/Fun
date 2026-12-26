module

public import Fun.Core.Lia
public import Proof.Core.Soundness.Conv
import Proof.Core.NbE

namespace Proof.Core

open Fun.Common
open Fun.Core

noncomputable section

private theorem except_bind_mono {α β ε : Type}
    {x1 x2 : Except ε α} {f1 f2 : α → Except ε β} {b : β}
    (hx : ∀ a, x1 = .ok a → x2 = .ok a)
    (hf : ∀ a, x1 = .ok a → f1 a = .ok b → f2 a = .ok b)
    (h : (x1 >>= f1) = .ok b) :
    (x2 >>= f2) = .ok b := by
  cases hx1 : x1 with
  | error e => simp [hx1, Bind.bind, Except.bind] at h
  | ok a =>
    simp [hx1, Bind.bind, Except.bind] at h
    simp [hx a hx1, Bind.bind, Except.bind, hf a hx1 h]

local macro "bind_step" h:ident fx:term : tactic =>
  `(tactic| (
    refine except_bind_mono (fun _ => $fx) (fun _ _ $h => ?_) $h
    try dsimp only at $h ⊢))

local macro "bind_as" h:ident x:ident ":=" fx:term : tactic =>
  `(tactic| (
    refine except_bind_mono (fun _ => $fx) (fun $x _ $h => ?_) $h
    try dsimp only at $h ⊢))

/-! ## Fuel Monotonicity for LIA Checking -/

private theorem unpackCond_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {ty : IntType} {cond : Val} {res : List LiaAtom}
    (hle : f1 ≤ f2)
    (hok : unpackCond f1 prog ty cond = .ok res) :
    unpackCond f2 prog ty cond = .ok res := by
  cases f1 with
  | zero => simp [unpackCond] at hok
  | succ f1' =>
    cases f2 with
    | zero => omega
    | succ f2' =>
      have hle' : f1' ≤ f2' := by omega
      unfold unpackCond at hok ⊢
      generalize hU : unrefineForConv cond = u at hok ⊢
      cases u with
      | boolLit b =>
        cases b <;> exact hok
      | neu n =>
        cases n with
        | primBin op ty' l r => exact hok
        | boolRec m s tBr eBr =>
          rcases m with ⟨mEnv, mBody⟩
          cases mBody with
          | boolTy =>
            rcases eBr with ⟨eEnv, eBody⟩
            cases eBody with
            | boolLit eb =>
              cases eb with
              | false =>
                dsimp only at hok ⊢
                bind_step hok (unpackCond_fuel_mono hle')
                bind_step hok (applyClosure_fuel_mono hle')
                bind_step hok (unpackCond_fuel_mono hle')
                exact hok
              | true =>
                rcases tBr with ⟨tEnv, tBody⟩
                cases tBody with
                | boolLit tb =>
                  cases tb with
                  | false =>
                    dsimp only at hok ⊢
                    cases s with
                    | primBin op _ _ _ =>
                      cases op with
                      | eq | ne | lt | le =>
                        exact unpackCond_fuel_mono hle' hok
                      | wrappingAdd | wrappingSub | wrappingMul => exact hok
                    | boolRec sm _ st se =>
                      rcases sm with ⟨_, smB⟩
                      rcases st with ⟨_, stB⟩
                      rcases se with ⟨_, seB⟩
                      cases smB with
                      | boolTy =>
                        cases stB with
                        | boolLit b1 =>
                          cases b1 with
                          | true => exact hok
                          | false =>
                            cases seB with
                            | boolLit b2 =>
                              cases b2 with
                              | true => exact unpackCond_fuel_mono hle' hok
                              | false => exact hok
                            | _ => exact hok
                        | _ => exact hok
                      | _ => exact hok
                    | _ => exact hok
                  | true => exact hok
                | _ => exact hok
            | _ => exact hok
          | _ => exact hok
        | _ => exact hok
      | _ => exact hok
termination_by f1

private theorem unpackClauseList_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {ty : IntType} {cs : List Val} {res : List LiaAtom}
    (hle : f1 ≤ f2)
    (hok : unpackClauseList f1 prog ty cs = .ok res) :
    unpackClauseList f2 prog ty cs = .ok res := by
  induction cs generalizing res with
  | nil => simpa [unpackClauseList] using hok
  | cons c rest ih =>
    unfold unpackClauseList at hok ⊢
    cases c with
    | isTrue cond =>
      dsimp only at hok ⊢
      bind_step hok (unpackCond_fuel_mono hle)
      bind_step hok ih
      exact hok
    | _ =>
      dsimp only at hok ⊢
      bind_step hok _root_.id
      bind_step hok ih
      exact hok

private theorem normalizeGoal_fuel_mono {f1 f2 : Nat}
    {ty : IntType} {cond : Val} {res : Option LiaAtom}
    (hle : f1 ≤ f2)
    (hok : normalizeGoal f1 ty cond = .ok res) :
    normalizeGoal f2 ty cond = .ok res := by
  cases f1 with
  | zero => simp [normalizeGoal] at hok
  | succ f1' =>
    cases f2 with
    | zero => omega
    | succ f2' =>
      have hle' : f1' ≤ f2' := by omega
      unfold normalizeGoal at hok ⊢
      generalize hU : unrefineForConv cond = u at hok ⊢
      cases u with
      | boolLit b =>
        cases b <;> exact hok
      | neu n =>
        cases n with
        | primBin op ty' l r => exact hok
        | boolRec m s tBr eBr =>
          rcases m with ⟨mEnv, mBody⟩
          rcases tBr with ⟨tEnv, tBody⟩
          rcases eBr with ⟨eEnv, eBody⟩
          cases mBody with
          | boolTy =>
            cases tBody with
            | boolLit tb =>
              cases tb with
              | true => exact hok
              | false =>
                cases eBody with
                | boolLit eb =>
                  cases eb with
                  | false => exact hok
                  | true =>
                    dsimp only at hok ⊢
                    cases s with
                    | primBin op _ _ _ =>
                      cases op with
                      | eq | ne | lt | le =>
                        exact normalizeGoal_fuel_mono hle' hok
                      | wrappingAdd | wrappingSub | wrappingMul => exact hok
                    | boolRec sm _ st se =>
                      rcases sm with ⟨_, smB⟩
                      rcases st with ⟨_, stB⟩
                      rcases se with ⟨_, seB⟩
                      cases smB with
                      | boolTy =>
                        cases stB with
                        | boolLit b1 =>
                          cases b1 with
                          | true => exact hok
                          | false =>
                            cases seB with
                            | boolLit b2 =>
                              cases b2 with
                              | true => exact normalizeGoal_fuel_mono hle' hok
                              | false => exact hok
                            | _ => exact hok
                        | _ => exact hok
                      | _ => exact hok
                    | _ => exact hok
                | _ => exact hok
            | _ => exact hok
          | _ => exact hok
        | _ => exact hok
      | _ => exact hok
termination_by f1

private theorem findAtomAux_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {tyEnv : List Val} {ty : IntType} {v : Val} {ix : Nat}
    {atoms : List Val} {res : Option Nat}
    (hle : f1 ≤ f2)
    (hok : findAtomAux f1 prog tyEnv ty v ix atoms = .ok res) :
    findAtomAux f2 prog tyEnv ty v ix atoms = .ok res := by
  induction atoms generalizing ix res with
  | nil => simpa [findAtomAux] using hok
  | cons a rest ih =>
    unfold findAtomAux at hok ⊢
    bind_as hok eq := conv_fuel_mono hle
    cases eq with
    | true => exact hok
    | false => exact ih hok

private theorem registerAtom_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {tyEnv : List Val} {ty : IntType} {st : RegState} {v : Val}
    {res : AtomRef × RegState}
    (hle : f1 ≤ f2)
    (hok : registerAtom f1 prog tyEnv ty st v = .ok res) :
    registerAtom f2 prog tyEnv ty st v = .ok res := by
  cases f1 with
  | zero => simp [registerAtom] at hok
  | succ f1' =>
    cases f2 with
    | zero => omega
    | succ f2' =>
      have hle' : f1' ≤ f2' := by omega
      unfold registerAtom at hok ⊢
      dsimp only at hok ⊢
      generalize hU : unrefineForConv v = u at hok ⊢
      cases u with
      | intLit iv =>
        dsimp only at hok ⊢
        split at hok <;> rename_i hTy
        · simp only [hTy, ↓reduceIte]; exact hok
        · simp only [hTy, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          bind_as hok opt := findAtomAux_fuel_mono hle'
          cases opt <;> exact hok
      | neu n =>
        dsimp only at hok ⊢
        bind_as hok opt := findAtomAux_fuel_mono hle'
        cases opt with
        | some ix => exact hok
        | none =>
          dsimp only at hok ⊢
          cases n with
          | primBin op ty' a b =>
            dsimp only at hok ⊢
            split at hok <;> rename_i hCond
            · simp only [hCond, ↓reduceIte] at hok ⊢
              bind_step hok (registerAtom_fuel_mono hle')
              bind_step hok (registerAtom_fuel_mono hle')
              bind_as hok opt2 := findAtomAux_fuel_mono hle'
              cases opt2 <;> exact hok
            · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hok ⊢
              exact hok
          | divUnchecked op ty' a b nz noOv =>
            cases op with
            | div => exact hok
            | rem =>
              dsimp only at hok ⊢
              split at hok <;> rename_i hCond
              · simp only [hCond, ↓reduceIte] at hok ⊢
                bind_step hok (registerAtom_fuel_mono hle')
                bind_as hok opt2 := findAtomAux_fuel_mono hle'
                cases opt2 <;> exact hok
              · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hok ⊢
                exact hok
          | _ => exact hok
      | _ =>
        dsimp only at hok ⊢
        bind_as hok opt := findAtomAux_fuel_mono hle'
        cases opt <;> exact hok
termination_by f1

private theorem encodeAtoms_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {tyEnv : List Val} {ty : IntType} {st : RegState} {atoms : List LiaAtom}
    {res : List EncodedAtom × RegState}
    (hle : f1 ≤ f2)
    (hok : encodeAtoms f1 prog tyEnv ty st atoms = .ok res) :
    encodeAtoms f2 prog tyEnv ty st atoms = .ok res := by
  induction atoms generalizing st res with
  | nil => simpa [encodeAtoms] using hok
  | cons a rest ih =>
    cases a with
    | falseLit =>
      unfold encodeAtoms at hok ⊢
      bind_step hok ih
      exact hok
    | cmp op l r =>
      unfold encodeAtoms at hok ⊢
      bind_step hok (registerAtom_fuel_mono hle)
      bind_step hok (registerAtom_fuel_mono hle)
      bind_step hok ih
      exact hok

private theorem extractLiaProblem_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {tyEnv : List Val} {ty : IntType} {pVal tVal : Val}
    {res : Option LiaProblem}
    (hle : f1 ≤ f2)
    (hok : extractLiaProblem f1 prog tyEnv ty pVal tVal = .ok res) :
    extractLiaProblem f2 prog tyEnv ty pVal tVal = .ok res := by
  cases f1 with
  | zero => simp [extractLiaProblem] at hok
  | succ f1' =>
    cases f2 with
    | zero => omega
    | succ f2' =>
      have hle' : f1' ≤ f2' := by omega
      unfold extractLiaProblem at hok ⊢
      cases tVal with
      | isTrue goalCond =>
        dsimp only at hok ⊢
        bind_as hok goalOpt := normalizeGoal_fuel_mono hle'
        cases goalOpt with
        | none => exact hok
        | some goalAtom =>
          dsimp only at hok ⊢
          bind_step hok (clausesOf_fuel_mono hle')
          bind_step hok (unpackClauseList_fuel_mono hle')
          bind_step hok (encodeAtoms_fuel_mono hle')
          bind_step hok (encodeAtoms_fuel_mono hle')
          exact hok
      | _ => exact hok

/-- Fuel monotonicity for `liaCheck`. -/
public theorem liaCheck_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {tyEnv : List Val} {ty : IntType} {pVal tVal : Val}
    {cert : LiaCert} {b : Bool}
    (hle : f1 ≤ f2)
    (hok : liaCheck f1 prog tyEnv ty pVal tVal cert = .ok b) :
    liaCheck f2 prog tyEnv ty pVal tVal cert = .ok b := by
  unfold liaCheck at hok ⊢
  bind_as hok probOpt := extractLiaProblem_fuel_mono hle
  cases probOpt <;> exact hok

/-! ## Certificate Verification Soundness (`verifyLiaCert_sound`) -/

@[expose] public def evalAtomRef (env : Nat → Int) : AtomRef → Int
  | .const n => n
  | .atom ix => env ix

@[expose] public def dotCoeffs (env : Nat → Int) (ix : Nat) : List Int → Int
  | [] => 0
  | c :: cs => c * env ix + dotCoeffs env (ix + 1) cs

@[expose] public def IneqValid (numAtoms : Nat) (env : Nat → Int)
    (q : LinIneq) : Prop :=
  q.coeffs.length = numAtoms ∧ dotCoeffs env 0 q.coeffs + q.const ≤ 0

@[expose] public def NeValid (env : Nat → Int)
    (p : AtomRef × AtomRef) : Prop :=
  evalAtomRef env p.1 ≠ evalAtomRef env p.2

@[expose] public def WrapValid (ty : IntType) (env : Nat → Int)
    (w : WrapCand) : Prop :=
  let lhs := evalAtomRef env w.lhs
  let rhs := evalAtomRef env w.rhs
  let expr := if w.isAdd then lhs + rhs else lhs - rhs
  ty.inRange expr = true → env w.resAtom = expr

private theorem zeroCoeffs_length (n : Nat) :
    (zeroCoeffs n).length = n := by
  simp [zeroCoeffs]

private theorem dotCoeffs_zeroCoeffs (env : Nat → Int) (ix n : Nat) :
    dotCoeffs env ix (zeroCoeffs n) = 0 := by
  induction n generalizing ix with
  | zero => rfl
  | succ n ih =>
    change dotCoeffs env ix (0 :: zeroCoeffs n) = 0
    simp [dotCoeffs, ih]

private theorem unitCoeffs_length (numAtoms ix : Nat) (v : Int) :
    (unitCoeffs numAtoms ix v).length = numAtoms := by
  simp [unitCoeffs]

private theorem dotCoeffs_unitCoeffs_range' (env : Nat → Int)
    (j : Nat) (v : Int) :
    ∀ (len start : Nat),
      dotCoeffs env start
        ((List.range' start len).map (fun k => if k == j then v else 0)) =
      if start ≤ j ∧ j < start + len then v * env j else 0
  | 0, _ => by simp [dotCoeffs]; omega
  | len + 1, start => by
    simp only [List.range'_succ, List.map_cons, dotCoeffs]
    rw [dotCoeffs_unitCoeffs_range' env j v len (start + 1)]
    by_cases hEq : start = j
    · subst hEq
      have hNot : ¬ (start + 1 ≤ start ∧ start < start + 1 + len) := by omega
      have hIn : start ≤ start ∧ start < start + (len + 1) := by omega
      simp [hNot, hIn]
    · have hBeq : (start == j) = false := beq_false_of_ne hEq
      have hIff : (start + 1 ≤ j ∧ j < start + 1 + len) ↔
          (start ≤ j ∧ j < start + (len + 1)) := by omega
      simp [hBeq, hIff]

private theorem dotCoeffs_unitCoeffs (env : Nat → Int)
    (numAtoms j : Nat) (v : Int) (hj : j < numAtoms) :
    dotCoeffs env 0 (unitCoeffs numAtoms j v) = v * env j := by
  unfold unitCoeffs
  rw [List.range_eq_range', dotCoeffs_unitCoeffs_range']
  simp [hj]

private theorem atomCoeffs_length (numAtoms : Nat) (sign : Int)
    (ref : AtomRef) :
    (atomCoeffs numAtoms sign ref).length = numAtoms := by
  cases ref with
  | const _ => exact zeroCoeffs_length numAtoms
  | atom ix => exact unitCoeffs_length numAtoms ix sign

private theorem dotCoeffs_atom (env : Nat → Int) (numAtoms : Nat)
    (sign : Int) (ref : AtomRef)
    (hBound : ∀ ix, ref = .atom ix → ix < numAtoms) :
    dotCoeffs env 0 (atomCoeffs numAtoms sign ref) + atomConst sign ref =
      sign * evalAtomRef env ref := by
  cases ref with
  | const n =>
    simp [atomCoeffs, atomConst, evalAtomRef, dotCoeffs_zeroCoeffs]
  | atom ix =>
    have hLt := hBound ix rfl
    simp [atomCoeffs, atomConst, evalAtomRef,
      dotCoeffs_unitCoeffs env numAtoms ix sign hLt]

private theorem dotCoeffs_zipWith_add (env : Nat → Int) :
    ∀ (ix : Nat) (xs ys : List Int),
      xs.length = ys.length →
      dotCoeffs env ix (List.zipWith (fun a b => a + b) xs ys) =
        dotCoeffs env ix xs + dotCoeffs env ix ys
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => by cases h
  | _, _ :: _, [], h => by cases h
  | ix, x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [List.zipWith_cons_cons, dotCoeffs]
    rw [dotCoeffs_zipWith_add env (ix + 1) xs ys h]
    rw [Int.add_mul]
    omega

private theorem dotCoeffs_zipWith_sub (env : Nat → Int) :
    ∀ (ix : Nat) (xs ys : List Int),
      xs.length = ys.length →
      dotCoeffs env ix (List.zipWith (fun a b => a - b) xs ys) =
        dotCoeffs env ix xs - dotCoeffs env ix ys
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => by cases h
  | _, _ :: _, [], h => by cases h
  | ix, x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [List.zipWith_cons_cons, dotCoeffs]
    rw [dotCoeffs_zipWith_sub env (ix + 1) xs ys h]
    rw [Int.sub_mul]
    omega

private theorem dotCoeffs_zipWith_add_mul (env : Nat → Int) (w : Int) :
    ∀ (ix : Nat) (xs ys : List Int),
      xs.length = ys.length →
      dotCoeffs env ix (List.zipWith (fun a b => a + w * b) xs ys) =
        dotCoeffs env ix xs + w * dotCoeffs env ix ys
  | _, [], [], _ => by simp [dotCoeffs]
  | _, [], _ :: _, h => by cases h
  | _, _ :: _, [], h => by cases h
  | ix, x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [List.zipWith_cons_cons, dotCoeffs]
    rw [dotCoeffs_zipWith_add_mul env w (ix + 1) xs ys h]
    rw [Int.add_mul, Int.mul_add, Int.mul_assoc]
    omega

private theorem dotCoeffs_map_neg (env : Nat → Int) :
    ∀ (ix : Nat) (xs : List Int),
      dotCoeffs env ix (xs.map (fun c => -c)) = -dotCoeffs env ix xs
  | _, [] => rfl
  | ix, x :: xs => by
    simp only [List.map_cons, dotCoeffs]
    rw [dotCoeffs_map_neg env (ix + 1) xs, Int.neg_mul]
    omega

private theorem dotCoeffs_all_zero (env : Nat → Int) :
    ∀ (ix : Nat) (cs : List Int),
      cs.all (fun c => c == 0) = true →
      dotCoeffs env ix cs = 0
  | _, [], _ => rfl
  | ix, c :: cs, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [dotCoeffs, h.1, dotCoeffs_all_zero env (ix + 1) cs h.2]
    simp

private theorem ineqSub_eval (env : Nat → Int) (numAtoms : Nat)
    (l r : AtomRef) (c : Int)
    (hL : ∀ ix, l = .atom ix → ix < numAtoms)
    (hR : ∀ ix, r = .atom ix → ix < numAtoms) :
    (ineqSub numAtoms l r c).coeffs.length = numAtoms ∧
    dotCoeffs env 0 (ineqSub numAtoms l r c).coeffs +
      (ineqSub numAtoms l r c).const =
      evalAtomRef env l - evalAtomRef env r + c := by
  have hLenL := atomCoeffs_length numAtoms 1 l
  have hLenR := atomCoeffs_length numAtoms (-1) r
  have hEqLen : (atomCoeffs numAtoms 1 l).length =
      (atomCoeffs numAtoms (-1) r).length := hLenL.trans hLenR.symm
  constructor
  · simp [ineqSub, hLenL, hLenR]
  · unfold ineqSub
    dsimp only
    rw [dotCoeffs_zipWith_add env 0 _ _ hEqLen]
    have hl := dotCoeffs_atom env numAtoms 1 l hL
    have hr := dotCoeffs_atom env numAtoms (-1) r hR
    omega

private theorem ineqAdd_eval (env : Nat → Int) (numAtoms : Nat)
    (l r : AtomRef) (c : Int)
    (hL : ∀ ix, l = .atom ix → ix < numAtoms)
    (hR : ∀ ix, r = .atom ix → ix < numAtoms) :
    (ineqAdd numAtoms l r c).coeffs.length = numAtoms ∧
    dotCoeffs env 0 (ineqAdd numAtoms l r c).coeffs +
      (ineqAdd numAtoms l r c).const =
      evalAtomRef env l + evalAtomRef env r + c := by
  have hLenL := atomCoeffs_length numAtoms 1 l
  have hLenR := atomCoeffs_length numAtoms 1 r
  have hEqLen : (atomCoeffs numAtoms 1 l).length =
      (atomCoeffs numAtoms 1 r).length := hLenL.trans hLenR.symm
  constructor
  · simp [ineqAdd, hLenL, hLenR]
  · unfold ineqAdd
    dsimp only
    rw [dotCoeffs_zipWith_add env 0 _ _ hEqLen]
    have hl := dotCoeffs_atom env numAtoms 1 l hL
    have hr := dotCoeffs_atom env numAtoms 1 r hR
    omega

private theorem sumFarkasTerms_sound {numAtoms : Nat}
    {ineqs : List LinIneq} {env : Nat → Int}
    (hIneqs : ∀ q ∈ ineqs, IneqValid numAtoms env q) :
    ∀ {acc sum : LinIneq} {terms : List (Nat × Nat)},
      IneqValid numAtoms env acc →
      sumFarkasTerms numAtoms ineqs acc terms = some sum →
      IneqValid numAtoms env sum
  | acc, sum, [], hAcc, hSum => by
    simp only [sumFarkasTerms, Option.some.injEq] at hSum
    subst hSum; exact hAcc
  | acc, sum, (idx, w) :: rest, hAcc, hSum => by
    unfold sumFarkasTerms at hSum
    cases hGet : ineqs[idx]? with
    | none => rw [hGet] at hSum; cases hSum
    | some q =>
      rw [hGet] at hSum
      dsimp only at hSum
      have hQ := hIneqs q (List.mem_of_getElem? hGet)
      have hQLen : q.coeffs.length = numAtoms := hQ.1
      simp only [hQLen, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte] at hSum
      have hEqLen : acc.coeffs.length = q.coeffs.length :=
        hAcc.1.trans hQLen.symm
      have hNextLen : (List.zipWith (fun a b => a + (w : Int) * b)
          acc.coeffs q.coeffs).length = numAtoms := by
        simp [hAcc.1, hQLen]
      have hDot : dotCoeffs env 0
          (List.zipWith (fun a b => a + (w : Int) * b) acc.coeffs q.coeffs) +
          (acc.const + (w : Int) * q.const) =
          (dotCoeffs env 0 acc.coeffs + acc.const) +
            (w : Int) * (dotCoeffs env 0 q.coeffs + q.const) := by
        rw [dotCoeffs_zipWith_add_mul env (w : Int) 0 _ _ hEqLen]
        rw [Int.mul_add]
        omega
      have hWNeg : 0 ≤ -(dotCoeffs env 0 q.coeffs + q.const) := by
        have := hQ.2; omega
      have hMulNonneg : 0 ≤ (w : Int) * -(dotCoeffs env 0 q.coeffs + q.const) :=
        Int.mul_nonneg (Int.natCast_nonneg w) hWNeg
      have hMulNonpos :
          (w : Int) * (dotCoeffs env 0 q.coeffs + q.const) ≤ 0 := by
        rw [Int.mul_neg] at hMulNonneg; omega
      have hNextLe : dotCoeffs env 0
          (List.zipWith (fun a b => a + (w : Int) * b) acc.coeffs q.coeffs) +
          (acc.const + (w : Int) * q.const) ≤ 0 := by
        rw [hDot]; have := hAcc.2; omega
      exact sumFarkasTerms_sound hIneqs ⟨hNextLen, hNextLe⟩ hSum

/-- Soundness of `verifyLiaCert`: any verified certificate implies `False`
    under any valid interpretation of the inequalities, disequalities, and
    wrapping candidates. -/
public theorem verifyLiaCert_sound {ty : IntType} {numAtoms : Nat}
    {ineqs : List LinIneq} {nePool : List (AtomRef × AtomRef)}
    {wraps : List WrapCand} {cert : LiaCert} {env : Nat → Int}
    (hIneqs : ∀ q ∈ ineqs, IneqValid numAtoms env q)
    (hNe : ∀ p ∈ nePool, NeValid env p)
    (hWraps : ∀ w ∈ wraps,
      w.resAtom < numAtoms ∧
      (∀ ix, w.lhs = .atom ix → ix < numAtoms) ∧
      (∀ ix, w.rhs = .atom ix → ix < numAtoms) ∧
      WrapValid ty env w)
    (hNeBounds : ∀ p ∈ nePool,
      (∀ ix, p.1 = .atom ix → ix < numAtoms) ∧
      (∀ ix, p.2 = .atom ix → ix < numAtoms))
    (hVerify : verifyLiaCert ty numAtoms ineqs nePool wraps cert = true) :
    False := by
  induction cert generalizing ineqs with
  | farkas terms =>
    unfold verifyLiaCert at hVerify
    dsimp only at hVerify
    cases hSum : sumFarkasTerms numAtoms ineqs
        { coeffs := zeroCoeffs numAtoms, const := 0 } terms with
    | none => rw [hSum] at hVerify; cases hVerify
    | some sum =>
      rw [hSum] at hVerify
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hVerify
      have hZero : IneqValid numAtoms env
          { coeffs := zeroCoeffs numAtoms, const := 0 } :=
        ⟨zeroCoeffs_length numAtoms,
          by simp [dotCoeffs_zeroCoeffs]⟩
      have hValidSum := sumFarkasTerms_sound hIneqs hZero hSum
      have hDotZero := dotCoeffs_all_zero env 0 sum.coeffs hVerify.1
      have hSumLe := hValidSum.2
      rw [hDotZero] at hSumLe
      omega
  | unwrap idx loCert hiCert cont ihLo ihHi ihCont =>
    unfold verifyLiaCert at hVerify
    cases hGet : wraps[idx]? with
    | none => rw [hGet] at hVerify; cases hVerify
    | some w =>
      rw [hGet] at hVerify
      dsimp only at hVerify
      split at hVerify
      · cases hVerify
      · simp only [Bool.and_eq_true] at hVerify
        have hWInfo := hWraps w (List.mem_of_getElem? hGet)
        have hResLt := hWInfo.1
        have hLBound := hWInfo.2.1
        have hRBound := hWInfo.2.2.1
        have hWrap := hWInfo.2.2.2
        let expr := if w.isAdd then ineqAdd numAtoms w.lhs w.rhs 0
          else ineqSub numAtoms w.lhs w.rhs 0
        let exprVal := if w.isAdd then
          evalAtomRef env w.lhs + evalAtomRef env w.rhs
          else evalAtomRef env w.lhs - evalAtomRef env w.rhs
        have hExpr : expr.coeffs.length = numAtoms ∧
            dotCoeffs env 0 expr.coeffs + expr.const = exprVal := by
          cases hAdd : w.isAdd with
          | true =>
            simpa [expr, exprVal, hAdd] using
              ineqAdd_eval env numAtoms w.lhs w.rhs 0 hLBound hRBound
          | false =>
            simpa [expr, exprVal, hAdd] using
              ineqSub_eval env numAtoms w.lhs w.rhs 0 hLBound hRBound
        by_cases hLo : exprVal < ty.minInt
        · let loIneq : LinIneq := {
            coeffs := expr.coeffs
            const := expr.const - ty.minInt + 1
          }
          have hLoValid : IneqValid numAtoms env loIneq :=
            ⟨hExpr.1, by dsimp only [loIneq]; omega⟩
          refine ihLo (fun q hq => ?_) hVerify.1.1
          rcases List.mem_append.mp hq with hIn | hNew
          · exact hIneqs q hIn
          · simp only [List.mem_singleton] at hNew; subst hNew; exact hLoValid
        · by_cases hHi : ty.maxInt < exprVal
          · let hiIneq : LinIneq := {
              coeffs := expr.coeffs.map (fun c => -c)
              const := -expr.const + ty.maxInt + 1
            }
            have hHiValid : IneqValid numAtoms env hiIneq := by
              refine ⟨by simp [hiIneq, hExpr.1], ?_⟩
              dsimp only [hiIneq]
              rw [dotCoeffs_map_neg]
              omega
            refine ihHi (fun q hq => ?_) hVerify.1.2
            rcases List.mem_append.mp hq with hIn | hNew
            · exact hIneqs q hIn
            · simp only [List.mem_singleton] at hNew
              subst hNew; exact hHiValid
          · have hGeMin : ty.minInt ≤ exprVal := by omega
            have hLeMax : exprVal ≤ ty.maxInt := by omega
            have hInRange : ty.inRange exprVal = true := by
              simp [IntType.inRange, hGeMin, hLeMax]
            have hResEq : env w.resAtom = exprVal := hWrap hInRange
            let resCoeffs := unitCoeffs numAtoms w.resAtom 1
            have hResLen : resCoeffs.length = numAtoms :=
              unitCoeffs_length numAtoms w.resAtom 1
            have hEqLen : resCoeffs.length = expr.coeffs.length :=
              hResLen.trans hExpr.1.symm
            have hResDot : dotCoeffs env 0 resCoeffs = env w.resAtom := by
              simpa using dotCoeffs_unitCoeffs env numAtoms w.resAtom 1 hResLt
            let eqLo : LinIneq := {
              coeffs := List.zipWith (fun a b => a - b) resCoeffs expr.coeffs
              const := -expr.const
            }
            let eqHi : LinIneq := {
              coeffs := List.zipWith (fun a b => a - b) expr.coeffs resCoeffs
              const := expr.const
            }
            have hEqLoValid : IneqValid numAtoms env eqLo := by
              refine ⟨by simp [eqLo, hResLen, hExpr.1], ?_⟩
              dsimp only [eqLo]
              rw [dotCoeffs_zipWith_sub env 0 _ _ hEqLen, hResDot]
              omega
            have hEqHiValid : IneqValid numAtoms env eqHi := by
              refine ⟨by simp [eqHi, hResLen, hExpr.1], ?_⟩
              dsimp only [eqHi]
              rw [dotCoeffs_zipWith_sub env 0 _ _ hEqLen.symm, hResDot]
              omega
            refine ihCont (fun q hq => ?_) hVerify.2
            rcases List.mem_append.mp hq with hIn | hNew
            · exact hIneqs q hIn
            · rcases List.mem_cons.mp hNew with rfl | hNew2
              · exact hEqLoValid
              · simp only [List.mem_singleton] at hNew2
                subst hNew2; exact hEqHiValid
  | splitNe idx ltCert gtCert ihLt ihGt =>
    unfold verifyLiaCert at hVerify
    cases hGet : nePool[idx]? with
    | none => rw [hGet] at hVerify; cases hVerify
    | some p =>
      rcases p with ⟨l, r⟩
      rw [hGet] at hVerify
      simp only [Bool.and_eq_true] at hVerify
      have hMem := List.mem_of_getElem? hGet
      have hNeLR : evalAtomRef env l ≠ evalAtomRef env r := hNe (l, r) hMem
      have hB := hNeBounds (l, r) hMem
      by_cases hLt : evalAtomRef env l < evalAtomRef env r
      · have hEval := ineqSub_eval env numAtoms l r 1 hB.1 hB.2
        have hLtValid : IneqValid numAtoms env (ineqSub numAtoms l r 1) :=
          ⟨hEval.1, by omega⟩
        refine ihLt (fun q hq => ?_) hVerify.1
        rcases List.mem_append.mp hq with hIn | hNew
        · exact hIneqs q hIn
        · simp only [List.mem_singleton] at hNew; subst hNew; exact hLtValid
      · have hGt : evalAtomRef env r < evalAtomRef env l := by omega
        have hEval := ineqSub_eval env numAtoms r l 1 hB.2 hB.1
        have hGtValid : IneqValid numAtoms env (ineqSub numAtoms r l 1) :=
          ⟨hEval.1, by omega⟩
        refine ihGt (fun q hq => ?_) hVerify.2
        rcases List.mem_append.mp hq with hIn | hNew
        · exact hIneqs q hIn
        · simp only [List.mem_singleton] at hNew; subst hNew; exact hGtValid

/-! ## Semantic Extraction and `liaCheck_sound` -/

private theorem semValEquiv_int_inj {prog : CProgram} {t1 t2 : IntType}
    {b1 : BitVec t1.width.bits} {b2 : BitVec t2.width.bits}
    (hT : SemTyEquiv (SemTy.int (prog := prog) t1) (SemTy.int t2))
    (hV : SemValEquiv (SemTy.int (prog := prog) t1) (SemTy.int t2)
      (SemVal.mkInt b1) (SemVal.mkInt b2)) :
    ∃ hEq : t1 = t2, hEq ▸ b1 = b2 := by
  dsimp only [SemTyEquiv, SemTy.int, SemTy.ofSorted, SortedCode.toCode,
    layer2, layer1, nextLayer, NextEq, NextEqLower, layer0, Eq0P, Eq0,
    TyView0.propOf, BaseView0.propOf, BaseEq0] at hT
  subst hT
  dsimp only [SemValEquiv, SemTy.int, SemTy.ofSorted, SortedCode.toCode,
    layer2, layer1, nextLayer, NextValEq, NextValEqLower, layer0, ValEq0P,
    ValEq0, TyView0.propOf, BaseView0.propOf, BaseValEq0, SemVal.mkInt] at hV
  exact hV

private theorem seval_boolTy_eq {prog : CProgram} {Δ : DefTable prog}
    {sEnv : List (SemEntry prog)} {sM : TySort} {cM : CVal}
    {M : SortedCode prog sM}
    (h : SEval prog Δ sEnv .boolTy (SemTy.sortTy sM) M.pack cM) :
    SemTyEquiv (SemTy.ofSorted M) SemTy.bool := by
  obtain ⟨_, _, hRaw, hT, hV⟩ := h
  cases hRaw with
  | boolTy =>
    have hs := SemTyEquiv.sortTy_eq hT; subst hs
    have h1 := SortedCode.unpack_pack M
    have h2 := SortedCode.unpack_pack (sortedBool prog)
    have hEq := congrArg (SortedCode.unpack .s0)
      ((SemTy.sortTy_valEq_iff _ _ _).mp hV)
    rw [hEq] at h2
    exact SemTyEquiv.trans (SemTyEquiv.symm h1) h2

private theorem evalNeuSem_to_valSem_bool {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {n : Neutral} {T0 : SemTy prog}
    {sv0 : SemVal T0} {b : Bool}
    (hN : EvalNeuSem prog Δ lvl ρ n T0 sv0 (.bool b))
    (hB : BaseValEquiv prog T0 SemTy.bool sv0 (SemVal.mkBool b)) :
    EvalValSem prog Δ lvl ρ (.neu n) SemTy.bool
      (SemVal.mkBool b) (.bool b) := by
  rcases hB with ⟨hT, hV⟩ | ⟨A, svA, hTA, hVA, hAB, hVB⟩
  · exact ⟨_, _, .neu hN, hT, hV⟩
  · exact ⟨_, _, .unrefineNeu hN hTA hVA, hAB, hVB⟩

private theorem seval_boolLit_cval_eq {prog : CProgram} {Δ : DefTable prog}
    {sEnv : List (SemEntry prog)} {b : Bool} {T : SemTy prog} {sv : SemVal T}
    {c : CVal} (h : SEval prog Δ sEnv (.boolLit b) T sv c) :
    c = .bool b := by
  obtain ⟨_, _, hRaw, _, _⟩ := h
  cases hRaw with
  | boolLit _ => rfl

private def IntValSem (prog : CProgram) (Δ : DefTable prog) (lvl : Nat)
    (ρ : Nat → SemEntry prog) (ty : IntType) (v : Val)
    (bv : BitVec ty.width.bits) : Prop :=
  ∃ T sv, EvalValSem prog Δ lvl ρ v T sv (.intLit ⟨ty, bv⟩) ∧
    BaseValEquiv prog T (SemTy.int ty) sv (SemVal.mkInt bv)

private def LiaAtomHolds (prog : CProgram) (Δ : DefTable prog) (lvl : Nat)
    (ρ : Nat → SemEntry prog) (ty : IntType)
    (a : LiaAtom) (expected : Bool) : Prop :=
  match a with
  | .falseLit => expected = false
  | .cmp op l r =>
    isCmpOp op = true ∧
    ∃ lv rv : BitVec ty.width.bits,
      IntValSem prog Δ lvl ρ ty l lv ∧
      IntValSem prog Δ lvl ρ ty r rv ∧
      evalPureCVal op ⟨ty, lv⟩ ⟨ty, rv⟩ = .bool expected

private theorem unpackCond_sound {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {ty : IntType} {cond : Val}
    {atoms : List LiaAtom}
    (hUn : unpackCond fuel prog ty cond = .ok atoms)
    (hCond : EvalValSem prog Δ lvl ρ cond SemTy.bool
      (SemVal.mkBool true) (.bool true)) :
    ∀ a ∈ atoms, LiaAtomHolds prog Δ lvl ρ ty a true := by
  induction fuel generalizing cond atoms with
  | zero => simp [unpackCond] at hUn
  | succ fuel' ih =>
    rcases evalValSem_boolLit_of_unrefineForConv hCond with
      ⟨hB, _⟩ | ⟨n, T0, sv0, hN, hNp, hB⟩
    · simp [unpackCond, hB] at hUn
      subst hUn
      intro a ha; cases ha
    · unfold unpackCond at hUn
      rw [hN] at hUn
      cases n with
      | primBin op ty' l r =>
        cases hNp with
        | recApp _ hEq _ _ _ _ _ _ _ _ _ _ =>
          exfalso
          exact foldl_app_head_ne hEq (fun _ _ h => by cases h)
            (fun h => by cases h)
        | @primBinCmp _ _ _ _ lv rv bOut _ _ _ _ hOp hL hBl hR hBr =>
          dsimp only at hUn
          split at hUn <;> rename_i hCondOp
          · simp only [Bool.and_eq_true, beq_iff_eq] at hCondOp
            rcases hCondOp with ⟨rfl, hIsCmp⟩
            simp only [Except.ok.injEq] at hUn
            subst hUn
            intro a ha
            simp only [List.mem_singleton] at ha
            subst ha
            refine ⟨hIsCmp, lv, rv,
              ⟨_, _, EvalValSem.ofRaw hL, hBl⟩,
              ⟨_, _, EvalValSem.ofRaw hR, hBr⟩, hOp⟩
          · simp only [Except.ok.injEq] at hUn
            subst hUn
            intro a ha; cases ha
      | boolRec m s tBr eBr =>
        rcases m with ⟨mEnv, mBody⟩
        cases mBody with
        | boolTy =>
          rcases eBr with ⟨eEnv, eBody⟩
          cases eBody with
          | boolLit eb =>
            cases eb with
            | false =>
              dsimp only at hUn
              obtain ⟨ps, hPs, h1⟩ := except_bind_ok hUn
              obtain ⟨thenVal, hApp, h2⟩ := except_bind_ok h1
              obtain ⟨qs, hQs, hOk⟩ := except_bind_ok h2
              simp only [Except.ok.injEq] at hOk
              subst hOk
              cases hNp with
              | recApp _ hEq _ _ _ _ _ _ _ _ _ _ =>
                exfalso
                exact foldl_app_head_ne hEq (fun _ _ h => by cases h)
                  (fun h => by cases h)
              | @boolRecTrue _ _ _ _ _ _ _ stEnv _ M _ _ sv _ _ _
                  hM hS hBs hTEnv hT =>
                have hSEv := evalNeuSem_to_valSem_bool hS hBs
                have hPsHolds := ih hPs hSEv
                have hMBool : SemTyEquiv (SemTy.ofSorted (M (SemVal.mkBool
                    true))) SemTy.bool :=
                  seval_boolTy_eq (hM (SemVal.mkBool true) (.bool true) rfl)
                have hTrue := EvalValSem.ofProp (prog := prog) (Δ := Δ)
                  (lvl := lvl) (ρ := ρ) (sv := SemVal.mkIsTrue rfl)
                  (fun _ => .trueIntro) trivial
                have hThenEv := (applyClosure_sound_sem
                  (A := SortedCode.prop (SemProp.isTrue true))
                  hDefValid trivial hApp hTEnv hTrue hT).cast hMBool
                  (hMBool.transport_spec sv)
                have hUnBool : (hMBool.transport sv).unBool = true :=
                  CVal.bool.inj hThenEv.toEvalVal.2.symm
                have hThenEv' : EvalValSem prog Δ lvl ρ thenVal SemTy.bool
                    (SemVal.mkBool true) (.bool true) := by
                  have hEqSv : hMBool.transport sv =
                      SemVal.mkBool (prog := prog) true := by
                    have h := congrArg (SemVal.mkBool (prog := prog)) hUnBool
                    rwa [SemVal.mkBool_unBool] at h
                  rwa [hEqSv] at hThenEv
                have hQsHolds := ih hQs hThenEv'
                intro a ha
                rcases List.mem_append.mp ha with haP | haQ
                · exact hPsHolds a haP
                · exact hQsHolds a haQ
              | boolRecFalse _ _ _ _ _ hE =>
                cases seval_boolLit_cval_eq hE
            | true =>
              rcases tBr with ⟨tEnv, tBody⟩
              cases tBody with
              | boolLit tb =>
                cases tb with
                | false =>
                  dsimp only at hUn
                  have hNegCase : unpackCond fuel' prog ty
                      (boolNotVal (.neu s)) = .ok atoms →
                      ∀ a ∈ atoms, LiaAtomHolds prog Δ lvl ρ ty a true := by
                    intro hNeg
                    cases hNp with
                    | recApp _ hEq _ _ _ _ _ _ _ _ _ _ =>
                      exfalso
                      exact foldl_app_head_ne hEq (fun _ _ h => by cases h)
                        (fun h => by cases h)
                    | boolRecTrue _ _ _ _ _ hT =>
                      cases seval_boolLit_cval_eq hT
                    | boolRecFalse _ _ hS hBs _ _ =>
                      exact ih hNeg (evalNeuSem_boolNotVal hS hBs)
                  cases s with
                  | primBin op _ _ _ =>
                    cases op with
                    | eq | ne | lt | le => exact hNegCase hUn
                    | _ =>
                      simp only [Except.ok.injEq] at hUn; subst hUn
                      intro a ha; cases ha
                  | boolRec sm _ st se =>
                    rcases sm with ⟨_, smB⟩
                    rcases st with ⟨_, stB⟩
                    rcases se with ⟨_, seB⟩
                    cases smB with
                    | boolTy =>
                      cases stB with
                      | boolLit b1 =>
                        cases b1 with
                        | true =>
                          simp only [Except.ok.injEq] at hUn; subst hUn
                          intro a ha; cases ha
                        | false =>
                          cases seB with
                          | boolLit b2 =>
                            cases b2 with
                            | true => exact hNegCase hUn
                            | false =>
                              simp only [Except.ok.injEq] at hUn; subst hUn
                              intro a ha; cases ha
                          | _ =>
                            simp only [Except.ok.injEq] at hUn; subst hUn
                            intro a ha; cases ha
                      | _ =>
                        simp only [Except.ok.injEq] at hUn; subst hUn
                        intro a ha; cases ha
                    | _ =>
                      simp only [Except.ok.injEq] at hUn; subst hUn
                      intro a ha; cases ha
                  | _ =>
                    simp only [Except.ok.injEq] at hUn; subst hUn
                    intro a ha; cases ha
                | true =>
                  simp only [Except.ok.injEq] at hUn; subst hUn
                  intro a ha; cases ha
              | _ =>
                simp only [Except.ok.injEq] at hUn; subst hUn
                intro a ha; cases ha
          | _ =>
            simp only [Except.ok.injEq] at hUn; subst hUn
            intro a ha; cases ha
        | _ =>
          simp only [Except.ok.injEq] at hUn; subst hUn
          intro a ha; cases ha
      | _ =>
        simp only [Except.ok.injEq] at hUn; subst hUn
        intro a ha; cases ha

private theorem unpackClauseList_sound {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {ty : IntType}
    {cs : List Val} {Qs : List SemProp} {atoms : List LiaAtom}
    (hUn : unpackClauseList fuel prog ty cs = .ok atoms)
    (hCs : ListForall₂ (fun c Q => EvalTySem prog Δ lvl ρ c (.prop Q) ∧
      Q.holds) cs Qs) :
    ∀ a ∈ atoms, LiaAtomHolds prog Δ lvl ρ ty a true := by
  induction cs generalizing Qs atoms with
  | nil =>
    cases Qs with
    | nil =>
      simp only [unpackClauseList, Except.ok.injEq] at hUn
      subst hUn
      intro a ha; cases ha
    | cons _ _ => cases hCs
  | cons c rest ih =>
    cases Qs with
    | nil => cases hCs
    | cons Q qRest =>
      rcases hCs with ⟨⟨hTy, hHold⟩, hTail⟩
      unfold unpackClauseList at hUn
      cases c with
      | isTrue cond =>
        dsimp only at hUn
        obtain ⟨head, hHead, h1⟩ := except_bind_ok hUn
        obtain ⟨tail, hTailUn, hOk⟩ := except_bind_ok h1
        simp only [Except.ok.injEq] at hOk
        subst hOk
        have hTailHolds := ih hTailUn hTail
        have hHeadHolds : ∀ a ∈ head, LiaAtomHolds prog Δ lvl ρ ty a true := by
          obtain ⟨b, hB, hPEq⟩ := evalTySem_inv_isTrue hTy
          have hEqP := SemTyEquiv.prop_iff_eqProp.mp hPEq
          have hb : b = true := hEqP.1.mpr hHold
          subst hb
          exact unpackCond_sound hDefValid hHead hB
        intro a ha
        rcases List.mem_append.mp ha with haH | haT
        · exact hHeadHolds a haH
        · exact hTailHolds a haT
      | _ =>
        dsimp only at hUn
        obtain ⟨head, hHead, h1⟩ := except_bind_ok hUn
        obtain ⟨tail, hTailUn, hOk⟩ := except_bind_ok h1
        simp only [Except.ok.injEq] at hOk
        subst hOk
        have hTailHolds := ih hTailUn hTail
        simp only [Except.ok.injEq] at hHead
        subst hHead
        intro a ha
        rcases List.mem_append.mp ha with haH | haT
        · cases haH
        · exact hTailHolds a haT

private theorem normalizeGoal_sound {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} {lvl : Nat} {ρ : Nat → SemEntry prog}
    {ty : IntType} {cond : Val} {goalAtom : LiaAtom}
    (hNorm : normalizeGoal fuel ty cond = .ok (some goalAtom))
    (hCond : EvalValSem prog Δ lvl ρ cond SemTy.bool
      (SemVal.mkBool false) (.bool false)) :
    LiaAtomHolds prog Δ lvl ρ ty goalAtom false := by
  induction fuel generalizing cond with
  | zero => simp [normalizeGoal] at hNorm
  | succ fuel' ih =>
    rcases evalValSem_boolLit_of_unrefineForConv hCond with
      ⟨hB, _⟩ | ⟨n, T0, sv0, hN, hNp, hB⟩
    · simp only [normalizeGoal, hB, Except.ok.injEq, Option.some.injEq] at hNorm
      subst hNorm
      rfl
    · unfold normalizeGoal at hNorm
      rw [hN] at hNorm
      cases n with
      | primBin op ty' l r =>
        cases hNp with
        | recApp _ hEq _ _ _ _ _ _ _ _ _ _ =>
          exfalso
          exact foldl_app_head_ne hEq (fun _ _ h => by cases h)
            (fun h => by cases h)
        | @primBinCmp _ _ _ _ lv rv bOut _ _ _ _ hOp hL hBl hR hBr =>
          dsimp only at hNorm
          split at hNorm <;> rename_i hCondOp
          · simp only [Bool.and_eq_true, beq_iff_eq] at hCondOp
            rcases hCondOp with ⟨rfl, hIsCmp⟩
            simp only [Except.ok.injEq, Option.some.injEq] at hNorm
            subst hNorm
            exact ⟨hIsCmp, lv, rv,
              ⟨_, _, EvalValSem.ofRaw hL, hBl⟩,
              ⟨_, _, EvalValSem.ofRaw hR, hBr⟩, hOp⟩
          · cases hNorm
      | boolRec m s tBr eBr =>
        rcases m with ⟨mEnv, mBody⟩
        rcases tBr with ⟨tEnv, tBody⟩
        rcases eBr with ⟨eEnv, eBody⟩
        cases mBody with
        | boolTy =>
          cases tBody with
          | boolLit bt =>
            cases bt with
            | true => cases hNorm
            | false =>
              cases eBody with
              | boolLit be =>
                cases be with
                | false => cases hNorm
                | true =>
                  dsimp only at hNorm
                  have hNegCase : normalizeGoal fuel' ty (boolNotVal (.neu s)) =
                      .ok (some goalAtom) →
                      LiaAtomHolds prog Δ lvl ρ ty goalAtom false := by
                    intro hNeg
                    cases hNp with
                    | recApp _ hEq _ _ _ _ _ _ _ _ _ _ =>
                      exfalso
                      exact foldl_app_head_ne hEq (fun _ _ h => by cases h)
                        (fun h => by cases h)
                    | boolRecTrue _ _ hS hBs _ _ =>
                      exact ih hNeg (evalNeuSem_boolNotVal hS hBs)
                    | boolRecFalse _ _ _ _ _ hE =>
                      cases seval_boolLit_cval_eq hE
                  cases s with
                  | primBin op _ _ _ =>
                    cases op with
                    | eq | ne | lt | le => exact hNegCase hNorm
                    | wrappingAdd | wrappingSub | wrappingMul => cases hNorm
                  | boolRec sm _ st se =>
                    rcases sm with ⟨_, smB⟩
                    rcases st with ⟨_, stB⟩
                    rcases se with ⟨_, seB⟩
                    cases smB with
                    | boolTy =>
                      cases stB with
                      | boolLit b1 =>
                        cases b1 with
                        | true => cases hNorm
                        | false =>
                          cases seB with
                          | boolLit b2 =>
                            cases b2 with
                            | true => exact hNegCase hNorm
                            | false => cases hNorm
                          | _ => cases hNorm
                      | _ => cases hNorm
                    | _ => cases hNorm
                  | _ => cases hNorm
              | _ => cases hNorm
          | _ => cases hNorm
        | _ => cases hNorm
      | _ => cases hNorm

private def envOfBits (ty : IntType)
    (bits : List (BitVec ty.width.bits)) : Nat → Int :=
  fun ix => match bits[ix]? with
    | some bv => (IntVal.mk ty bv).toInt
    | none => 0

private def AtomListValid (prog : CProgram) (Δ : DefTable prog) (lvl : Nat)
    (ρ : Nat → SemEntry prog) (ty : IntType) (atoms : List Val)
    (bits : List (BitVec ty.width.bits)) : Prop :=
  ListForall₂ (fun a bv => EvalValSem prog Δ lvl ρ a (SemTy.int ty)
    (SemVal.mkInt bv) (.intLit ⟨ty, bv⟩)) atoms bits

private def RefSem (ty : IntType) (bits : List (BitVec ty.width.bits))
    (ref : AtomRef) (bv : BitVec ty.width.bits) : Prop :=
  match ref with
  | .const n => n = (IntVal.mk ty bv).toInt
  | .atom ix => bits[ix]? = some bv

private structure RegStateValid (prog : CProgram) (Δ : DefTable prog)
    (lvl : Nat) (ρ : Nat → SemEntry prog) (ty : IntType)
    (st : RegState) (bits : List (BitVec ty.width.bits)) : Prop where
  atoms_valid : AtomListValid prog Δ lvl ρ ty st.atoms bits
  wraps_valid : ∀ w ∈ st.wraps,
    w.resAtom < bits.length ∧
    (∀ ix, w.lhs = .atom ix → ix < bits.length) ∧
    (∀ ix, w.rhs = .atom ix → ix < bits.length) ∧
    WrapValid ty (envOfBits ty bits) w
  rems_valid : ∀ r ∈ st.rems,
    r.resAtom < bits.length ∧
    (∀ ix, r.rhs = .atom ix → ix < bits.length) ∧
    envOfBits ty bits r.resAtom < evalAtomRef (envOfBits ty bits) r.rhs

private theorem listForall₂_length {α β : Type _} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, ListForall₂ R xs ys → xs.length = ys.length
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: _, _ :: _, ⟨_, h⟩ => congrArg Nat.succ (listForall₂_length h)

private theorem listForall₂_append {α β : Type _} {R : α → β → Prop} :
    ∀ {xs1 xs2 : List α} {ys1 ys2 : List β},
      ListForall₂ R xs1 ys1 → ListForall₂ R xs2 ys2 →
      ListForall₂ R (xs1 ++ xs2) (ys1 ++ ys2)
  | [], _, [], _, _, h2 => h2
  | [], _, _ :: _, _, h1, _ => False.elim h1
  | _ :: _, _, [], _, h1, _ => False.elim h1
  | _ :: _, _, _ :: _, _, ⟨ha, h1⟩, h2 => ⟨ha, listForall₂_append h1 h2⟩

private theorem getElem?_append_left {α : Type _} {xs ys : List α}
    {ix : Nat} {v : α} (h : xs[ix]? = some v) :
    (xs ++ ys)[ix]? = some v := by
  have hLt : ix < xs.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_left hLt]
  exact h

private theorem evalAtomRef_append (ty : IntType)
    {bits extra : List (BitVec ty.width.bits)} {ref : AtomRef}
    (hBound : ∀ ix, ref = .atom ix → ix < bits.length) :
    evalAtomRef (envOfBits ty (bits ++ extra)) ref =
      evalAtomRef (envOfBits ty bits) ref := by
  cases ref with
  | const _ => rfl
  | atom ix =>
    have hLt := hBound ix rfl
    simp [evalAtomRef, envOfBits, List.getElem?_append_left hLt]

private theorem refSem_append (ty : IntType)
    {bits extra : List (BitVec ty.width.bits)} {ref : AtomRef}
    {bv : BitVec ty.width.bits} (h : RefSem ty bits ref bv) :
    RefSem ty (bits ++ extra) ref bv := by
  cases ref with
  | const _ => exact h
  | atom _ => exact getElem?_append_left h

private theorem refSem_to_eval (ty : IntType)
    {bits : List (BitVec ty.width.bits)} {ref : AtomRef}
    {bv : BitVec ty.width.bits} (h : RefSem ty bits ref bv) :
    evalAtomRef (envOfBits ty bits) ref = (IntVal.mk ty bv).toInt ∧
    (∀ ix, ref = .atom ix → ix < bits.length) := by
  cases ref with
  | const n => exact ⟨h, fun _ hc => by cases hc⟩
  | atom ix =>
    dsimp only [RefSem] at h
    have hLt : ix < bits.length := (List.getElem?_eq_some_iff.mp h).1
    refine ⟨?_, fun _ hEq => by cases hEq; exact hLt⟩
    simp [evalAtomRef, envOfBits, h]

private theorem regStateValid_append_atom {prog : CProgram} {Δ : DefTable prog}
    {lvl : Nat} {ρ : Nat → SemEntry prog} {ty : IntType}
    {st : RegState} {bits : List (BitVec ty.width.bits)}
    {v' : Val} {bv : BitVec ty.width.bits}
    (hSt : RegStateValid prog Δ lvl ρ ty st bits)
    (hV' : EvalValSem prog Δ lvl ρ v' (SemTy.int ty) (SemVal.mkInt bv)
      (.intLit ⟨ty, bv⟩)) :
    RegStateValid prog Δ lvl ρ ty
      { st with atoms := st.atoms ++ [v'] } (bits ++ [bv]) := by
  have hLen : bits.length < (bits ++ [bv]).length := by simp
  refine ⟨listForall₂_append hSt.atoms_valid ⟨hV', trivial⟩,
    fun w hw => ?_, fun r hr => ?_⟩
  · have hW := hSt.wraps_valid w hw
    refine ⟨Nat.lt_trans hW.1 hLen,
      fun ix hL => Nat.lt_trans (hW.2.1 ix hL) hLen,
      fun ix hR => Nat.lt_trans (hW.2.2.1 ix hR) hLen, ?_⟩
    intro hRange
    have hEnvRes : envOfBits ty (bits ++ [bv]) w.resAtom =
        envOfBits ty bits w.resAtom := by
      simp [envOfBits, List.getElem?_append_left hW.1]
    have hL := evalAtomRef_append ty (extra := [bv]) hW.2.1
    have hR := evalAtomRef_append ty (extra := [bv]) hW.2.2.1
    rw [hL, hR] at hRange ⊢
    rw [hEnvRes]
    exact hW.2.2.2 hRange
  · have hR := hSt.rems_valid r hr
    refine ⟨Nat.lt_trans hR.1 hLen,
      fun ix hRhs => Nat.lt_trans (hR.2.1 ix hRhs) hLen, ?_⟩
    have hEnvRes : envOfBits ty (bits ++ [bv]) r.resAtom =
        envOfBits ty bits r.resAtom := by
      simp [envOfBits, List.getElem?_append_left hR.1]
    have hRhs := evalAtomRef_append ty (extra := [bv]) hR.2.1
    rw [hEnvRes, hRhs]
    exact hR.2.2

private theorem findAtomAux_sound {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {ty : IntType} {v' : Val} {bv : BitVec ty.width.bits}
    (hV' : EvalValSem prog Δ lvl ρ v' (SemTy.int ty) (SemVal.mkInt bv)
      (.intLit ⟨ty, bv⟩)) :
    ∀ {atoms : List Val} {bits : List (BitVec ty.width.bits)}
      {ix resIx : Nat},
      AtomListValid prog Δ lvl ρ ty atoms bits →
      findAtomAux fuel prog tyEnv ty v' ix atoms = .ok (some resIx) →
      ∃ k, resIx = ix + k ∧ bits[k]? = some bv
  | [], [], _, _, _, hFind => by simp [findAtomAux] at hFind
  | [], _ :: _, _, _, hAt, _ => False.elim hAt
  | _ :: _, [], _, _, hAt, _ => False.elim hAt
  | a :: rest, b :: bRest, ix, resIx, ⟨hA, hRest⟩, hFind => by
    unfold findAtomAux at hFind
    obtain ⟨eq, hConv, hTail⟩ := except_bind_ok hFind
    cases eq with
    | true =>
      simp only [↓reduceIte, Except.ok.injEq, Option.some.injEq] at hTail
      subst hTail
      have hIntTy : EvalTySem prog Δ lvl ρ (.intTy ty) (SemTy.int ty) :=
        .sort (EvalValSem.ofRaw (.intTy ty)) (SortedCode.unpack_pack _)
      have hSvEq := conv_sound_val hDefValid hEnv hConv (Or.inr hIntTy) hV' hA
      have hBitsEq := congrArg SemVal.unInt (SemValEquiv.eq_of_same hSvEq)
      dsimp only [SemVal.mkInt, SemVal.unInt] at hBitsEq
      subst hBitsEq
      exact ⟨0, rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hTail
      obtain ⟨k, hRes, hGet⟩ := findAtomAux_sound hDefValid hEnv hV' hRest hTail
      exact ⟨k + 1, by omega, hGet⟩

private theorem registerAtom_sound {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {ty : IntType} {st st' : RegState} {v : Val}
    {bits : List (BitVec ty.width.bits)} {ref : AtomRef}
    {bv : BitVec ty.width.bits}
    (hReg : registerAtom fuel prog tyEnv ty st v = .ok (ref, st'))
    (hSt : RegStateValid prog Δ lvl ρ ty st bits)
    (hV : IntValSem prog Δ lvl ρ ty v bv) :
    ∃ extra : List (BitVec ty.width.bits),
      RegStateValid prog Δ lvl ρ ty st' (bits ++ extra) ∧
      RefSem ty (bits ++ extra) ref bv := by
  induction fuel generalizing st st' v bits ref bv with
  | zero => simp [registerAtom] at hReg
  | succ fuel' ih =>
    obtain ⟨Tv, svv, hVEv, hBaseV⟩ := hV
    have hTarget : IsBaseTarget (SemTy.int (prog := prog) ty) :=
      IsBaseTarget.baseView (not_isPropTy_int ty)
    have hV' := evalValSem_unrefineForConv_base hVEv hBaseV hTarget
    have hV'Id : EvalValSem prog Δ lvl ρ (unrefineForConv v) (SemTy.int ty)
        (SemVal.mkInt bv) (.intLit ⟨ty, bv⟩) := hV'
    rcases evalValSem_intLit_of_unrefineForConv hV' with
      ⟨w, hW, hwTy, _, hTyEq, hBits⟩ | ⟨n, T0, sv0, hN, hNp, hBn⟩
    · rw [unrefineForConv_idemp] at hW
      unfold registerAtom at hReg
      dsimp only at hReg
      rw [hW] at hReg
      simp only [hwTy, beq_self_eq_true, ↓reduceIte, Except.ok.injEq,
        Prod.mk.injEq] at hReg
      rcases hReg with ⟨rfl, rfl⟩
      refine ⟨[], by simpa using hSt, ?_⟩
      cases w with | mk wTy wBits =>
      dsimp only at hwTy hTyEq hBits
      subst hwTy
      dsimp only at hBits
      subst hBits
      rfl
    · rw [unrefineForConv_idemp] at hN
      unfold registerAtom at hReg
      dsimp only at hReg
      rw [hN] at hReg
      dsimp only at hReg
      obtain ⟨opt, hFind, hTail⟩ := except_bind_ok hReg
      cases opt with
      | some ix =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at hTail
        rcases hTail with ⟨rfl, rfl⟩
        obtain ⟨k, hRes, hGet⟩ := findAtomAux_sound hDefValid hEnv (hN ▸ hV'Id)
          hSt.atoms_valid hFind
        simp only [Nat.zero_add] at hRes
        subst hRes
        exact ⟨[], by simpa using hSt, by simpa [RefSem] using hGet⟩
      | none =>
        dsimp only at hTail
        have hFallback : (.atom st.atoms.length = ref ∧
            { st with atoms := st.atoms ++ [.neu n] } = st') →
            ∃ extra : List (BitVec ty.width.bits),
              RegStateValid prog Δ lvl ρ ty st' (bits ++ extra) ∧
              RefSem ty (bits ++ extra) ref bv := by
          rintro ⟨rfl, rfl⟩
          have hLen : st.atoms.length = bits.length :=
            listForall₂_length hSt.atoms_valid
          refine ⟨[bv], regStateValid_append_atom hSt (hN ▸ hV'Id), ?_⟩
          simp [RefSem, hLen]
        cases n with
        | primBin op ty' a b =>
          dsimp only at hTail
          split at hTail <;> rename_i hCond
          · simp only [Bool.and_eq_true, Bool.or_eq_true,
              beq_iff_eq] at hCond
            rcases hCond with ⟨hTyEq, hOpKind⟩
            subst ty'
            cases hNp with
            | recApp _ hEq _ _ _ _ _ _ _ _ _ _ =>
              exfalso
              exact foldl_app_head_ne hEq (fun _ _ h => by cases h)
                (fun h => by cases h)
            | @primBinInt _ _ _ _ lv rv _ _ _ _ _ hOp hL hBl hR hBr =>
              obtain ⟨⟨aRef, st1⟩, hRegA, hTail1⟩ := except_bind_ok hTail
              obtain ⟨⟨bRef, st2⟩, hRegB, hTail2⟩ := except_bind_ok hTail1
              obtain ⟨opt2, hFind2, hTail3⟩ := except_bind_ok hTail2
              obtain ⟨extra1, hSt1, hRefA⟩ := ih hRegA hSt
                ⟨_, _, EvalValSem.ofRaw hL, hBl⟩
              obtain ⟨extra2, hSt2, hRefB⟩ := ih hRegB hSt1
                ⟨_, _, EvalValSem.ofRaw hR, hBr⟩
              have hRefA2 : RefSem ty (bits ++ (extra1 ++ extra2)) aRef lv := by
                rw [← List.append_assoc]
                exact refSem_append ty hRefA
              have hRefB2 : RefSem ty (bits ++ (extra1 ++ extra2)) bRef rv := by
                rw [← List.append_assoc]
                exact hRefB
              have hSt2' : RegStateValid prog Δ lvl ρ ty st2
                  (bits ++ (extra1 ++ extra2)) := by
                simpa [List.append_assoc] using hSt2
              cases opt2 with
              | some ix =>
                simp only [Except.ok.injEq, Prod.mk.injEq] at hTail3
                rcases hTail3 with ⟨rfl, rfl⟩
                obtain ⟨k, hRes, hGet⟩ := findAtomAux_sound hDefValid hEnv
                  (hN ▸ hV'Id) hSt2'.atoms_valid hFind2
                simp only [Nat.zero_add] at hRes
                subst hRes
                exact ⟨extra1 ++ extra2, hSt2', by simpa [RefSem] using hGet⟩
              | none =>
                simp only [Except.ok.injEq, Prod.mk.injEq] at hTail3
                rcases hTail3 with ⟨rfl, rfl⟩
                have hLen2 : st2.atoms.length =
                    (bits ++ (extra1 ++ extra2)).length :=
                  listForall₂_length hSt2'.atoms_valid
                let cand : WrapCand := {
                  resAtom := st2.atoms.length
                  isAdd := (op == .wrappingAdd)
                  lhs := aRef
                  rhs := bRef
                }
                let extra3 := extra1 ++ extra2 ++ [bv]
                have hBits3 : bits ++ extra3 =
                    (bits ++ (extra1 ++ extra2)) ++ [bv] := by
                  simp [extra3, List.append_assoc]
                have hBaseSt3 := regStateValid_append_atom hSt2' (hN ▸ hV'Id)
                have hRefA3 := refSem_to_eval ty
                  (refSem_append ty (extra := [bv]) hRefA2)
                have hRefB3 := refSem_to_eval ty
                  (refSem_append ty (extra := [bv]) hRefB2)
                have hCandValid : cand.resAtom <
                    ((bits ++ (extra1 ++ extra2)) ++ [bv]).length ∧
                    (∀ ix, cand.lhs = .atom ix →
                      ix < ((bits ++ (extra1 ++ extra2)) ++ [bv]).length) ∧
                    (∀ ix, cand.rhs = .atom ix →
                      ix < ((bits ++ (extra1 ++ extra2)) ++ [bv]).length) ∧
                    WrapValid ty
                      (envOfBits ty ((bits ++ (extra1 ++ extra2)) ++ [bv]))
                      cand := by
                  refine ⟨by simp [cand, hLen2], hRefA3.2, hRefB3.2, ?_⟩
                  intro hRange
                  have hResGet :
                      ((bits ++ (extra1 ++ extra2)) ++ [bv])[cand.resAtom]? =
                        some bv := by
                    simp [cand, hLen2]
                  have hEnvRes : envOfBits ty
                      ((bits ++ (extra1 ++ extra2)) ++ [bv]) cand.resAtom =
                      (IntVal.mk ty bv).toInt := by
                    rw [envOfBits, hResGet]
                  rw [hEnvRes]
                  dsimp only [cand] at hRange ⊢
                  rw [hRefA3.1, hRefB3.1] at hRange ⊢
                  have hTyEq : (IntVal.mk ty lv).ty = (IntVal.mk ty rv).ty :=
                    rfl
                  cases op with
                  | wrappingAdd =>
                    have hAdd : (IntVal.mk ty lv).wrappingAdd? ⟨ty, rv⟩ =
                        some ⟨ty, bv⟩ := by
                      simp only [evalPureCVal,
                        IntVal.wrappingAdd?_eq_some hTyEq,
                        CVal.intLit.injEq] at hOp
                      rw [IntVal.wrappingAdd?_eq_some hTyEq, hOp]
                    exact (IntVal.wrappingAdd?_toInt_of_inRange
                      (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl rfl hRange hAdd).2
                  | wrappingSub =>
                    have hSub : (IntVal.mk ty lv).wrappingSub? ⟨ty, rv⟩ =
                        some ⟨ty, bv⟩ := by
                      simp only [evalPureCVal,
                        IntVal.wrappingSub?_eq_some hTyEq,
                        CVal.intLit.injEq] at hOp
                      rw [IntVal.wrappingSub?_eq_some hTyEq, hOp]
                    exact (IntVal.wrappingSub?_toInt_of_inRange
                      (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl rfl hRange hSub).2
                  | _ => simp at hOpKind
                refine ⟨extra3, ?_, ?_⟩
                · rw [hBits3]
                  refine ⟨hBaseSt3.atoms_valid, fun w hw => ?_,
                    hBaseSt3.rems_valid⟩
                  rcases List.mem_append.mp hw with hwOld | hwNew
                  · exact hBaseSt3.wraps_valid w hwOld
                  · simp only [List.mem_singleton] at hwNew
                    subst hwNew; exact hCandValid
                · rw [hBits3]
                  simp [RefSem, hLen2]
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hTail
            exact hFallback hTail
        | divUnchecked op ty' a b nz noOv =>
          cases op with
          | div =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at hTail
            exact hFallback hTail
          | rem =>
            dsimp only at hTail
            split at hTail <;> rename_i hCond
            · simp only [Bool.and_eq_true, Bool.not_eq_true',
                beq_iff_eq] at hCond
              rcases hCond with ⟨hTyEq, hUnsigned⟩
              subst ty'
              match hNp with
              | .recApp _ hEq _ _ _ _ _ _ _ _ _ _ =>
                exfalso
                exact foldl_app_head_ne hEq (fun _ _ h => by cases h)
                  (fun h => by cases h)
              | .divUnchecked (lv := lv) (rv := rv) _ _ hR hBr _ _ _ _ _ _
                  hZ _ =>
                obtain ⟨⟨bRef, st1⟩, hRegB, hTail1⟩ := except_bind_ok hTail
                obtain ⟨opt2, hFind2, hTail2⟩ := except_bind_ok hTail1
                obtain ⟨extra1, hSt1, hRefB⟩ := ih hRegB hSt
                  ⟨_, _, EvalValSem.ofRaw hR, hBr⟩
                cases opt2 with
                | some ix =>
                  simp only [Except.ok.injEq, Prod.mk.injEq] at hTail2
                  rcases hTail2 with ⟨rfl, rfl⟩
                  obtain ⟨k, hRes, hGet⟩ := findAtomAux_sound hDefValid hEnv
                    (hN ▸ hV'Id) hSt1.atoms_valid hFind2
                  simp only [Nat.zero_add] at hRes
                  subst hRes
                  exact ⟨extra1, hSt1, by simpa [RefSem] using hGet⟩
                | none =>
                  simp only [Except.ok.injEq, Prod.mk.injEq] at hTail2
                  rcases hTail2 with ⟨rfl, rfl⟩
                  have hLen1 : st1.atoms.length = (bits ++ extra1).length :=
                    listForall₂_length hSt1.atoms_valid
                  let cand : RemCand := {
                    resAtom := st1.atoms.length
                    rhs := bRef
                  }
                  let remBits := evalBitVecDivOp .rem ty lv rv
                  let extra2 := extra1 ++ [remBits]
                  have hBits2 :
                      bits ++ extra2 = (bits ++ extra1) ++ [remBits] := by
                    simp [extra2, List.append_assoc]
                  have hBaseSt2 := regStateValid_append_atom hSt1 (hN ▸ hV'Id)
                  have hRefB2 := refSem_to_eval ty
                    (refSem_append ty (extra := [remBits]) hRefB)
                  have hCandValid : cand.resAtom <
                      ((bits ++ extra1) ++ [remBits]).length ∧
                      (∀ ix, cand.rhs = .atom ix →
                        ix < ((bits ++ extra1) ++ [remBits]).length) ∧
                      envOfBits ty ((bits ++ extra1) ++ [remBits])
                        cand.resAtom <
                        evalAtomRef
                          (envOfBits ty ((bits ++ extra1) ++ [remBits]))
                          cand.rhs := by
                    refine ⟨by simp [cand, hLen1], hRefB2.2, ?_⟩
                    have hResGet :
                        ((bits ++ extra1) ++ [remBits])[cand.resAtom]? =
                          some remBits := by
                      simp [cand, hLen1]
                    have hEnvRes : envOfBits ty
                        ((bits ++ extra1) ++ [remBits]) cand.resAtom =
                        (IntVal.mk ty remBits).toInt := by
                      rw [envOfBits, hResGet]
                    rw [hEnvRes]
                    dsimp only [cand]
                    rw [hRefB2.1]
                    have hBvEq : remBits = BitVec.umod lv rv := by
                      simp [remBits, evalBitVecDivOp, hUnsigned]
                    have hRvPos : 0 < rv.toNat := by
                      have hNe : rv ≠ 0 := by
                        intro hEq0
                        have hZTrue : (IntVal.mk ty rv).isZero = true := by
                          simp [IntVal.isZero, hEq0]
                        rw [hZTrue] at hZ
                        cases hZ
                      have hNatNe : rv.toNat ≠ 0 := by
                        intro h0
                        apply hNe
                        exact BitVec.eq_of_toNat_eq (by simpa using h0)
                      omega
                    have hModLt : (BitVec.umod lv rv).toNat < rv.toNat := by
                      change (lv % rv).toNat < rv.toNat
                      rw [BitVec.toNat_umod]
                      exact Nat.mod_lt lv.toNat hRvPos
                    simp only [IntVal.toInt, hUnsigned, Bool.false_eq_true,
                      ↓reduceIte, hBvEq]
                    exact Int.ofNat_lt.mpr hModLt
                  refine ⟨extra2, ?_, ?_⟩
                  · rw [hBits2]
                    refine ⟨hBaseSt2.atoms_valid, hBaseSt2.wraps_valid,
                      fun r hr => ?_⟩
                    rcases List.mem_append.mp hr with hrOld | hrNew
                    · exact hBaseSt2.rems_valid r hrOld
                    · simp only [List.mem_singleton] at hrNew
                      subst hrNew; exact hCandValid
                  · rw [hBits2]
                    simp [RefSem, hLen1, remBits]
            · simp only [Except.ok.injEq, Prod.mk.injEq] at hTail
              exact hFallback hTail
        | _ =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at hTail
          exact hFallback hTail

private def EncodedAtomHolds (ty : IntType) (env : Nat → Int)
    (a : EncodedAtom) (expected : Bool) : Prop :=
  match a with
  | .falseLit => expected = false
  | .cmp op l r =>
    isCmpOp op = true ∧
    ∃ lv rv : BitVec ty.width.bits,
      evalAtomRef env l = (IntVal.mk ty lv).toInt ∧
      evalAtomRef env r = (IntVal.mk ty rv).toInt ∧
      evalPureCVal op ⟨ty, lv⟩ ⟨ty, rv⟩ = .bool expected

private def EncodedAtomBound (numAtoms : Nat) : EncodedAtom → Prop
  | .falseLit => True
  | .cmp _ l r =>
    (∀ ix, l = .atom ix → ix < numAtoms) ∧
    (∀ ix, r = .atom ix → ix < numAtoms)

private theorem encodeAtoms_sound {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {ty : IntType} {st st' : RegState}
    {bits : List (BitVec ty.width.bits)}
    {atoms : List LiaAtom} {enc : List EncodedAtom} {expected : Bool}
    (hEnc : encodeAtoms fuel prog tyEnv ty st atoms = .ok (enc, st'))
    (hSt : RegStateValid prog Δ lvl ρ ty st bits)
    (hAtoms : ∀ a ∈ atoms, LiaAtomHolds prog Δ lvl ρ ty a expected) :
    ∃ extra : List (BitVec ty.width.bits),
      let bits' := bits ++ extra
      RegStateValid prog Δ lvl ρ ty st' bits' ∧
      (∀ e ∈ enc, EncodedAtomHolds ty (envOfBits ty bits') e expected ∧
        EncodedAtomBound bits'.length e) := by
  induction atoms generalizing st st' bits enc with
  | nil =>
    simp only [encodeAtoms, Except.ok.injEq, Prod.mk.injEq] at hEnc
    rcases hEnc with ⟨rfl, rfl⟩
    refine ⟨[], by simpa using hSt, fun e he => by cases he⟩
  | cons a rest ih =>
    cases a with
    | falseLit =>
      unfold encodeAtoms at hEnc
      obtain ⟨⟨es, st1⟩, hRest, hOk⟩ := except_bind_ok hEnc
      simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨rfl, rfl⟩
      have hHead : expected = false := hAtoms .falseLit (by simp)
      obtain ⟨extra, hSt', hEs⟩ := ih hRest hSt
        (fun x hx => hAtoms x (by simp [hx]))
      refine ⟨extra, hSt', fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | hMem
      · exact ⟨hHead, trivial⟩
      · exact hEs e hMem
    | cmp op l r =>
      unfold encodeAtoms at hEnc
      obtain ⟨⟨lRef, st1⟩, hRegL, h1⟩ := except_bind_ok hEnc
      obtain ⟨⟨rRef, st2⟩, hRegR, h2⟩ := except_bind_ok h1
      obtain ⟨⟨es, st3⟩, hRest, hOk⟩ := except_bind_ok h2
      simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨rfl, rfl⟩
      obtain ⟨hCmp, lv, rv, hL, hR, hOp⟩ :=
        hAtoms (.cmp op l r) (by simp)
      obtain ⟨ex1, hSt1, hRefL⟩ :=
        registerAtom_sound hDefValid hEnv hRegL hSt hL
      obtain ⟨ex2, hSt2, hRefR⟩ :=
        registerAtom_sound hDefValid hEnv hRegR hSt1 hR
      obtain ⟨ex3, hSt3, hEs⟩ :=
        ih hRest hSt2 (fun x hx => hAtoms x (by simp [hx]))
      let extra := ex1 ++ ex2 ++ ex3
      have hBitsEq : bits ++ extra = ((bits ++ ex1) ++ ex2) ++ ex3 := by
        simp [extra, List.append_assoc]
      have hRefL3 : RefSem ty (bits ++ extra) lRef lv := by
        rw [hBitsEq]
        exact refSem_append ty (refSem_append ty hRefL)
      have hRefR3 : RefSem ty (bits ++ extra) rRef rv := by
        rw [hBitsEq]
        exact refSem_append ty hRefR
      have hL3 := refSem_to_eval ty hRefL3
      have hR3 := refSem_to_eval ty hRefR3
      refine ⟨extra, ?_, fun e he => ?_⟩
      · simpa [hBitsEq] using hSt3
      · rcases List.mem_cons.mp he with rfl | hMem
        · exact ⟨⟨hCmp, lv, rv, hL3.1, hR3.1, hOp⟩, ⟨hL3.2, hR3.2⟩⟩
        · simpa [hBitsEq] using hEs e hMem

private theorem boundIneqsAux_sound (ty : IntType)
    (bits : List (BitVec ty.width.bits)) :
    ∀ ix, ∀ q ∈ boundIneqsAux ty bits.length ix,
      IneqValid bits.length (envOfBits ty bits) q := by
  intro ix q hq
  unfold boundIneqsAux at hq
  split at hq
  · rename_i hLt
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | hTail
    · refine ⟨unitCoeffs_length bits.length ix (-1), ?_⟩
      dsimp only
      rw [dotCoeffs_unitCoeffs (envOfBits ty bits) bits.length ix (-1) hLt]
      have hGet : bits[ix]? = some bits[ix] := List.getElem?_eq_getElem hLt
      have hEnvIx : envOfBits ty bits ix = (IntVal.mk ty bits[ix]).toInt := by
        simp [envOfBits, hGet]
      rw [hEnvIx]
      have hMin := IntVal.minInt_le_toInt (IntVal.mk ty bits[ix])
      dsimp only at hMin
      omega
    · refine ⟨unitCoeffs_length bits.length ix 1, ?_⟩
      dsimp only
      rw [dotCoeffs_unitCoeffs (envOfBits ty bits) bits.length ix 1 hLt]
      have hGet : bits[ix]? = some bits[ix] := List.getElem?_eq_getElem hLt
      have hEnvIx : envOfBits ty bits ix = (IntVal.mk ty bits[ix]).toInt := by
        simp [envOfBits, hGet]
      rw [hEnvIx]
      have hMax := IntVal.toInt_le_maxInt (IntVal.mk ty bits[ix])
      dsimp only at hMax
      omega
    · exact boundIneqsAux_sound ty bits (ix + 1) q hTail
  · cases hq
termination_by ix => bits.length - ix

private theorem hypIneqs_sound {ty : IntType} {numAtoms : Nat}
    {env : Nat → Int} {h : EncodedAtom}
    (hH : EncodedAtomHolds ty env h true)
    (hB : EncodedAtomBound numAtoms h) :
    (∀ q ∈ (hypIneqs numAtoms h).1, IneqValid numAtoms env q) ∧
    (∀ p ∈ (hypIneqs numAtoms h).2,
      NeValid env p ∧
      (∀ ix, p.1 = .atom ix → ix < numAtoms) ∧
      (∀ ix, p.2 = .atom ix → ix < numAtoms)) := by
  cases h with
  | falseLit => cases hH
  | cmp op l r =>
    rcases hH with ⟨hCmp, lv, rv, hL, hR, hOp⟩
    rcases hB with ⟨hBL, hBR⟩
    have hTyEq : (IntVal.mk ty lv).ty = (IntVal.mk ty rv).ty := rfl
    cases op with
    | wrappingAdd | wrappingSub | wrappingMul => cases hCmp
    | le =>
      have hLe : (IntVal.mk ty lv).toInt ≤ (IntVal.mk ty rv).toInt :=
        (IntVal.le?_iff_toInt (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl rfl).mp
          (by
            simp only [evalPureCVal, IntVal.le?_eq_some hTyEq,
              CVal.bool.injEq] at hOp
            rw [IntVal.le?_eq_some hTyEq, hOp])
      have hEv := ineqSub_eval env numAtoms l r 0 hBL hBR
      refine ⟨fun q hq => ?_, fun p hp => by cases hp⟩
      simp only [hypIneqs, List.mem_singleton] at hq
      subst hq
      exact ⟨hEv.1, by omega⟩
    | lt =>
      have hLt : (IntVal.mk ty lv).toInt < (IntVal.mk ty rv).toInt :=
        (IntVal.lt?_iff_toInt (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl rfl).mp
          (by
            simp only [evalPureCVal, IntVal.lt?_eq_some hTyEq,
              CVal.bool.injEq] at hOp
            rw [IntVal.lt?_eq_some hTyEq, hOp])
      have hEv := ineqSub_eval env numAtoms l r 1 hBL hBR
      refine ⟨fun q hq => ?_, fun p hp => by cases hp⟩
      simp only [hypIneqs, List.mem_singleton] at hq
      subst hq
      exact ⟨hEv.1, by omega⟩
    | eq =>
      have hEq : (IntVal.mk ty lv).toInt = (IntVal.mk ty rv).toInt :=
        (IntVal.eq?_iff_toInt (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl rfl).mp
          (by
            simp only [evalPureCVal, IntVal.eq?_eq_some hTyEq,
              CVal.bool.injEq] at hOp
            rw [IntVal.eq?_eq_some hTyEq, hOp])
      have hEv1 := ineqSub_eval env numAtoms l r 0 hBL hBR
      have hEv2 := ineqSub_eval env numAtoms r l 0 hBR hBL
      refine ⟨fun q hq => ?_, fun p hp => by cases hp⟩
      rcases List.mem_cons.mp hq with rfl | hq2
      · exact ⟨hEv1.1, by omega⟩
      · simp only [List.mem_singleton] at hq2
        subst hq2; exact ⟨hEv2.1, by omega⟩
    | ne =>
      have hNe : (IntVal.mk ty lv).toInt ≠ (IntVal.mk ty rv).toInt :=
        (IntVal.ne?_iff_toInt (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl rfl).mp
          (by
            simp only [evalPureCVal, IntVal.ne?_eq_some hTyEq,
              CVal.bool.injEq] at hOp
            rw [IntVal.ne?_eq_some hTyEq, hOp])
      refine ⟨(fun q hq => by cases hq), fun p hp => ?_⟩
      simp only [hypIneqs, List.mem_singleton] at hp
      subst hp
      exact ⟨by simp [NeValid]; omega, hBL, hBR⟩

private theorem collectHypIneqs_sound {ty : IntType} {numAtoms : Nat}
    {env : Nat → Int} :
    ∀ {hs : List EncodedAtom},
      (∀ h ∈ hs, EncodedAtomHolds ty env h true ∧
        EncodedAtomBound numAtoms h) →
      (∀ q ∈ (collectHypIneqs numAtoms hs).1, IneqValid numAtoms env q) ∧
      (∀ p ∈ (collectHypIneqs numAtoms hs).2,
        NeValid env p ∧
        (∀ ix, p.1 = .atom ix → ix < numAtoms) ∧
        (∀ ix, p.2 = .atom ix → ix < numAtoms))
  | [], _ => ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | h :: rest, hAll => by
    have hHead := hypIneqs_sound (hAll h (by simp)).1 (hAll h (by simp)).2
    have hTail := collectHypIneqs_sound (hs := rest)
      (fun x hx => hAll x (by simp [hx]))
    unfold collectHypIneqs
    dsimp only
    constructor
    · intro q hq
      rcases List.mem_append.mp hq with h1 | h2
      · exact hHead.1 q h1
      · exact hTail.1 q h2
    · intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hHead.2 p h1
      · exact hTail.2 p h2

private theorem goalIneqs_sound {ty : IntType} {numAtoms : Nat}
    {env : Nat → Int} {g : EncodedAtom}
    (hG : EncodedAtomHolds ty env g false)
    (hB : EncodedAtomBound numAtoms g) :
    (∀ q ∈ (goalIneqs numAtoms g).1, IneqValid numAtoms env q) ∧
    (∀ p ∈ (goalIneqs numAtoms g).2,
      NeValid env p ∧
      (∀ ix, p.1 = .atom ix → ix < numAtoms) ∧
      (∀ ix, p.2 = .atom ix → ix < numAtoms)) := by
  cases g with
  | falseLit =>
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cmp op l r =>
    rcases hG with ⟨hCmp, lv, rv, hL, hR, hOp⟩
    rcases hB with ⟨hBL, hBR⟩
    have hTyEq : (IntVal.mk ty lv).ty = (IntVal.mk ty rv).ty := rfl
    cases op with
    | wrappingAdd | wrappingSub | wrappingMul => cases hCmp
    | le =>
      have hLeFalse : (IntVal.mk ty lv).le? ⟨ty, rv⟩ = some false := by
        simp only [evalPureCVal, IntVal.le?_eq_some hTyEq,
          CVal.bool.injEq] at hOp
        rw [IntVal.le?_eq_some hTyEq, hOp]
      have hLtTrue := (IntVal.not_le_iff_lt (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩)
        rfl).mp hLeFalse
      have hLt : (IntVal.mk ty rv).toInt < (IntVal.mk ty lv).toInt :=
        (IntVal.lt?_iff_toInt (a := ⟨ty, rv⟩) (b := ⟨ty, lv⟩) rfl rfl).mp
          hLtTrue
      have hEv := ineqSub_eval env numAtoms r l 1 hBR hBL
      refine ⟨fun q hq => ?_, fun p hp => by cases hp⟩
      simp only [goalIneqs, List.mem_singleton] at hq
      subst hq
      exact ⟨hEv.1, by omega⟩
    | lt =>
      have hLtFalse : (IntVal.mk ty lv).lt? ⟨ty, rv⟩ = some false := by
        simp only [evalPureCVal, IntVal.lt?_eq_some hTyEq,
          CVal.bool.injEq] at hOp
        rw [IntVal.lt?_eq_some hTyEq, hOp]
      have hLeTrue := (IntVal.not_lt_iff_le (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩)
        rfl).mp hLtFalse
      have hLe : (IntVal.mk ty rv).toInt ≤ (IntVal.mk ty lv).toInt :=
        (IntVal.le?_iff_toInt (a := ⟨ty, rv⟩) (b := ⟨ty, lv⟩) rfl rfl).mp
          hLeTrue
      have hEv := ineqSub_eval env numAtoms r l 0 hBR hBL
      refine ⟨fun q hq => ?_, fun p hp => by cases hp⟩
      simp only [goalIneqs, List.mem_singleton] at hq
      subst hq
      exact ⟨hEv.1, by omega⟩
    | ne =>
      have hNeFalse : (IntVal.mk ty lv).ne? ⟨ty, rv⟩ = some false := by
        simp only [evalPureCVal, IntVal.ne?_eq_some hTyEq,
          CVal.bool.injEq] at hOp
        rw [IntVal.ne?_eq_some hTyEq, hOp]
      have hEqTrue : (IntVal.mk ty lv).eq? ⟨ty, rv⟩ = some true := by
        simp only [IntVal.ne?, IntVal.eq?, IntVal.castBits, dite_eq_left,
          Option.some.injEq, bne_eq_false_iff_eq, beq_iff_eq] at hNeFalse ⊢
        exact hNeFalse
      have hEq : (IntVal.mk ty lv).toInt = (IntVal.mk ty rv).toInt :=
        (IntVal.eq?_iff_toInt (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl rfl).mp
          hEqTrue
      have hEv1 := ineqSub_eval env numAtoms l r 0 hBL hBR
      have hEv2 := ineqSub_eval env numAtoms r l 0 hBR hBL
      refine ⟨fun q hq => ?_, fun p hp => by cases hp⟩
      rcases List.mem_cons.mp hq with rfl | hq2
      · exact ⟨hEv1.1, by omega⟩
      · simp only [List.mem_singleton] at hq2
        subst hq2; exact ⟨hEv2.1, by omega⟩
    | eq =>
      have hEqFalse : (IntVal.mk ty lv).eq? ⟨ty, rv⟩ = some false := by
        simp only [evalPureCVal, IntVal.eq?_eq_some hTyEq,
          CVal.bool.injEq] at hOp
        rw [IntVal.eq?_eq_some hTyEq, hOp]
      have hNeTrue : (IntVal.mk ty lv).ne? ⟨ty, rv⟩ = some true := by
        simp only [IntVal.eq?, IntVal.ne?, IntVal.castBits, dite_eq_left,
          Option.some.injEq, beq_eq_false_iff_ne, bne_iff_ne] at hEqFalse ⊢
        exact hEqFalse
      have hNe : (IntVal.mk ty lv).toInt ≠ (IntVal.mk ty rv).toInt :=
        (IntVal.ne?_iff_toInt (a := ⟨ty, lv⟩) (b := ⟨ty, rv⟩) rfl rfl).mp
          hNeTrue
      refine ⟨(fun q hq => by cases hq), fun p hp => ?_⟩
      simp only [goalIneqs, List.mem_singleton] at hp
      subst hp
      exact ⟨by simp [NeValid]; omega, hBL, hBR⟩

private theorem collectRemIneqs_sound (ty : IntType)
    (bits : List (BitVec ty.width.bits)) (rems : List RemCand)
    (hRems : ∀ r ∈ rems,
      r.resAtom < bits.length ∧
      (∀ ix, r.rhs = .atom ix → ix < bits.length) ∧
      envOfBits ty bits r.resAtom < evalAtomRef (envOfBits ty bits) r.rhs) :
    ∀ q ∈ collectRemIneqs bits.length rems,
      IneqValid bits.length (envOfBits ty bits) q := by
  induction rems with
  | nil => intro q hq; cases hq
  | cons r rest ih =>
    intro q hq
    simp only [collectRemIneqs, List.mem_cons] at hq
    rcases hq with rfl | hRest
    · have hR := hRems r (by simp)
      have hEv := ineqSub_eval (envOfBits ty bits) bits.length
        (.atom r.resAtom) r.rhs 1
        (fun ix hEq => by cases hEq; exact hR.1) hR.2.1
      refine ⟨hEv.1, ?_⟩
      rw [hEv.2]
      have hRes : evalAtomRef (envOfBits ty bits) (.atom r.resAtom) =
          envOfBits ty bits r.resAtom := rfl
      rw [hRes]
      have := hR.2.2
      omega
    · exact ih (fun r' hr' => hRems r' (List.mem_cons_of_mem r hr')) q hRest

/-- Soundness of `liaCheck`: if `liaCheck` returns `.ok true` on semantically
    valid source and target propositions, then `pSrc.holds → pTgt.holds`. -/
public theorem liaCheck_sound {fuel : Nat} {prog : CProgram}
    {Δ : DefTable prog} (hDefValid : DefTableValid prog Δ)
    {lvl : Nat} {ρ : Nat → SemEntry prog} {tyEnv : List Val}
    (hEnv : SEnvValid prog Δ lvl ρ tyEnv)
    {ty : IntType} {pVal tVal : Val} {cert : LiaCert}
    {pSrc pTgt : SemProp}
    (hCheck : liaCheck fuel prog tyEnv ty pVal tVal cert = .ok true)
    (hP : EvalTySem prog Δ lvl ρ pVal (.prop pSrc))
    (hT : EvalTySem prog Δ lvl ρ tVal (.prop pTgt)) :
    pSrc.holds → pTgt.holds := by
  intro hSrc
  apply Classical.byContradiction
  intro hNotTgt
  unfold liaCheck at hCheck
  obtain ⟨probOpt, hExt, hVer⟩ := except_bind_ok hCheck
  cases probOpt with
  | none => cases hVer
  | some prob =>
    simp only [Except.ok.injEq] at hVer
    cases fuel with
    | zero => simp [extractLiaProblem] at hExt
    | succ fuel' =>
      unfold extractLiaProblem at hExt
      cases tVal with
      | isTrue goalCond =>
        dsimp only at hExt
        obtain ⟨goalOpt, hNorm, h1⟩ := except_bind_ok hExt
        cases goalOpt with
        | none => cases h1
        | some goalAtom =>
          dsimp only at h1
          obtain ⟨clauses, hCl, h2⟩ := except_bind_ok h1
          obtain ⟨hypAtoms, hUn, h3⟩ := except_bind_ok h2
          obtain ⟨⟨encHyps, st1⟩, hEncH, h4⟩ := except_bind_ok h3
          obtain ⟨⟨encGoals, st2⟩, hEncG, h5⟩ := except_bind_ok h4
          cases encGoals with
          | nil => cases h5
          | cons encGoal restG =>
            cases restG with
            | cons _ _ => cases h5
            | nil =>
              simp only [Except.ok.injEq, Option.some.injEq] at h5
              subst h5
              obtain ⟨bTgt, hGoalCond, hTEq⟩ := evalTySem_inv_isTrue hT
              have hEqPTgt := SemTyEquiv.prop_iff_eqProp.mp hTEq
              have hbTgt : bTgt = false := by
                cases bTgt with
                | false => rfl
                | true => exact False.elim (hNotTgt (hEqPTgt.1.mp rfl))
              subst hbTgt
              have hGoalHolds := normalizeGoal_sound hNorm hGoalCond
              obtain ⟨Qs, hForall, _⟩ :=
                (clausesOf_sound hDefValid hCl hP).1 hSrc
              have hHypHolds := unpackClauseList_sound hDefValid hUn hForall
              have hInitSt : RegStateValid prog Δ lvl ρ ty
                  { atoms := [], wraps := [], rems := [] } [] :=
                ⟨trivial, (fun _ hw => by cases hw),
                  (fun _ hr => by cases hr)⟩
              obtain ⟨ex1, hSt1, hEncHValid⟩ := encodeAtoms_sound hDefValid
                hEnv hEncH hInitSt hHypHolds
              obtain ⟨ex2, hSt2, hEncGValid⟩ := encodeAtoms_sound hDefValid
                hEnv hEncG hSt1 (fun x hx => by
                  simp only [List.mem_singleton] at hx
                  subst hx; exact hGoalHolds)
              let bits := ([] ++ ex1) ++ ex2
              have hLenAtoms : st2.atoms.length = bits.length :=
                listForall₂_length hSt2.atoms_valid
              have hEncHValid' : ∀ h ∈ encHyps,
                  EncodedAtomHolds ty (envOfBits ty bits) h true ∧
                  EncodedAtomBound st2.atoms.length h := by
                intro h hh
                obtain ⟨hHold, hBound⟩ := hEncHValid h hh
                have hBound' : EncodedAtomBound ([] ++ ex1).length h := by
                  simpa using hBound
                have hHold' :
                    EncodedAtomHolds ty (envOfBits ty bits) h true := by
                  cases h with
                  | falseLit => exact hHold
                  | cmp op l r =>
                    rcases hHold with ⟨hCmp, lv, rv, hL, hR, hOp⟩
                    refine ⟨hCmp, lv, rv, ?_, ?_, hOp⟩
                    · rw [evalAtomRef_append ty hBound'.1]; exact hL
                    · rw [evalAtomRef_append ty hBound'.2]; exact hR
                have hBound'' : EncodedAtomBound bits.length h := by
                  cases h with
                  | falseLit => trivial
                  | cmp _ l r =>
                    have hLe : ([] ++ ex1).length ≤ bits.length := by
                      simp [bits]
                    exact ⟨fun ix hix =>
                        Nat.lt_of_lt_of_le (hBound'.1 ix hix) hLe,
                      fun ix hix =>
                        Nat.lt_of_lt_of_le (hBound'.2 ix hix) hLe⟩
                exact ⟨hHold', hLenAtoms ▸ hBound''⟩
              have hEncG' := hEncGValid encGoal (by simp)
              have hBoundsValid := boundIneqsAux_sound ty bits 0
              have hHypsValid := collectHypIneqs_sound
                (numAtoms := st2.atoms.length) (env := envOfBits ty bits)
                hEncHValid'
              have hGoalValid := goalIneqs_sound
                (numAtoms := st2.atoms.length) (env := envOfBits ty bits)
                hEncG'.1 (hLenAtoms ▸ hEncG'.2)
              have hRemValid := collectRemIneqs_sound ty bits st2.rems
                hSt2.rems_valid
              dsimp only at hVer
              refine verifyLiaCert_sound (env := envOfBits ty bits)
                (fun q hq => ?_) (fun p hp => ?_) (fun w hw => ?_)
                (fun p hp => ?_) hVer
              · rcases List.mem_append.mp hq with hBHG | hRem
                · rcases List.mem_append.mp hBHG with hBH | hG
                  · rcases List.mem_append.mp hBH with hB | hH
                    · have hBoundQ := hBoundsValid q (hLenAtoms ▸ hB)
                      exact ⟨hLenAtoms ▸ hBoundQ.1, hBoundQ.2⟩
                    · exact hHypsValid.1 q hH
                  · exact hGoalValid.1 q hG
                · have hRemQ := hRemValid q (hLenAtoms ▸ hRem)
                  exact ⟨hLenAtoms ▸ hRemQ.1, hRemQ.2⟩
              · rcases List.mem_append.mp hp with hH | hG
                · exact (hHypsValid.2 p hH).1
                · exact (hGoalValid.2 p hG).1
              · have hW := hSt2.wraps_valid w hw
                exact ⟨hLenAtoms ▸ hW.1,
                  fun ix hL => hLenAtoms ▸ hW.2.1 ix hL,
                  fun ix hR => hLenAtoms ▸ hW.2.2.1 ix hR,
                  hW.2.2.2⟩
              · rcases List.mem_append.mp hp with hH | hG
                · exact (hHypsValid.2 p hH).2
                · exact (hGoalValid.2 p hG).2
      | _ => cases hExt

end

end Proof.Core
