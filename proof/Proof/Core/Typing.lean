module

public import Fun.Core.Check
public import Proof.Lower.Erase
import Proof.Core.Lia
import Proof.Core.NbE

namespace Proof.Core

open Fun.Common
open Fun.Core
open Fun.Lower
open Proof.Lower

/-- Valid codomain sorts for a capability Pi type (`Space m` or `Cap`). -/
public def IsCapCodSort (v : Val) : Prop :=
  (∃ m, v = .space m) ∨ v = .cap

/-- Fuel monotonicity for `Type 0` sort checking. -/
public theorem valSortIsSpace0_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {tyEnv : List Val} {v : Val} {b : Bool}
    (hle : f1 ≤ f2)
    (hok : valSortIsSpace0 f1 prog tyEnv v = .ok b) :
    valSortIsSpace0 f2 prog tyEnv v = .ok b := by
  induction f1 generalizing f2 tyEnv v b with
  | zero => simp [valSortIsSpace0] at hok
  | succ f1' ih =>
    cases f2 with
    | zero => omega
    | succ f2' =>
      have hle' : f1' ≤ f2' := by omega
      unfold valSortIsSpace0 at hok ⊢
      cases v with
      | intTy _ | unitTy | boolTy | neverTy | tupleTy _ _ _ | refineTy _ _ =>
        exact hok
      | liftTy d t =>
        dsimp only at hok ⊢
        split at hok <;> rename_i hD
        · simp only [hD, ↓reduceIte]
          exact ih hle' hok
        · simp only [hD]
          exact hok
      | pi k m dom codCl =>
        cases k with
        | cap => exact hok
        | pure =>
          dsimp only [Bind.bind, Except.bind] at hok ⊢
          cases hIp : isPropVal f1' prog tyEnv dom with
          | error e => simp [hIp] at hok
          | ok ip =>
            rw [hIp] at hok
            rw [isPropVal_fuel_mono hle' hIp]
            cases ip with
            | true =>
              simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hok ⊢
              cases hCod : applyClosure f1' prog codCl
                  (.neu (.var tyEnv.length)) with
              | error e => simp [hCod] at hok
              | ok cod =>
                rw [hCod] at hok
                rw [applyClosure_fuel_mono hle' hCod]
                exact ih hle' hok
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
              cases hD : valSortIsSpace0 f1' prog tyEnv dom with
              | error e => simp [hD] at hok
              | ok db =>
                rw [hD] at hok
                rw [ih hle' hD]
                cases db with
                | false => exact hok
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    at hok ⊢
                  cases hCod : applyClosure f1' prog codCl
                      (.neu (.var tyEnv.length)) with
                  | error e => simp [hCod] at hok
                  | ok cod =>
                    rw [hCod] at hok
                    rw [applyClosure_fuel_mono hle' hCod]
                    exact ih hle' hok
      | neu n =>
        have hNeu : ∀ {n' : Neutral},
            (do
              match ← neutralType f1' prog tyEnv n' with
              | some (.space 0) => .ok true
              | _ => .ok false) = .ok b →
            (do
              match ← neutralType f2' prog tyEnv n' with
              | some (.space 0) => .ok true
              | _ => .ok false) = .ok b := by
          intro n' hn
          dsimp only [Bind.bind, Except.bind] at hn ⊢
          cases hNt : neutralType f1' prog tyEnv n' with
          | error e => simp [hNt] at hn
          | ok opt =>
            rw [hNt] at hn
            rw [neutralType_fuel_mono hle' hNt]
            exact hn
        cases n <;> first | exact hok | exact hNeu hok
      | _ => exact hok

mutual
  /-- Declarative Core TT typing judgment mirroring `Fun.Core.Check`. -/
  public inductive HasType (fuel : Nat) (prog : CProgram) (bound : Nat)
      (selfRec : Option SelfRecInfo) :
      CheckStage → Bool → CheckCtx → Term → Val → Prop where
    | space {allowCap : Bool} {ctx : CheckCtx} (lvl : Nat) :
      HasType fuel prog bound selfRec .erased allowCap ctx
        (.space lvl) (.space (lvl + 1))
    | intTy {allowCap : Bool} {ctx : CheckCtx} (ty : IntType) :
      HasType fuel prog bound selfRec .erased allowCap ctx
        (.intTy ty) (.space 0)
    | unitTy {allowCap : Bool} {ctx : CheckCtx} :
      HasType fuel prog bound selfRec .erased allowCap ctx .unitTy (.space 0)
    | unitLit {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx} :
      HasType fuel prog bound selfRec stage allowCap ctx .unitLit .unitTy
    | unitRec {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        {motive scrut body : Term} {n : Nat}
        {bodyTy scrutVal resTy : Val} :
      HasType fuel prog bound selfRec .erased false
        (ctx.pushFresh .many .unitTy false) motive (.space n) →
      (stage = .runtime → n = 0) →
      HasType fuel prog bound selfRec stage allowCap ctx scrut .unitTy →
      eval fuel prog (.unitLit :: ctx.env) motive = .ok bodyTy →
      HasType fuel prog bound selfRec stage allowCap ctx body bodyTy →
      eval fuel prog ctx.env scrut = .ok scrutVal →
      eval fuel prog (scrutVal :: ctx.env) motive = .ok resTy →
      HasType fuel prog bound selfRec stage allowCap ctx
        (.unitRec motive scrut body) resTy
    | boolTy {allowCap : Bool} {ctx : CheckCtx} :
      HasType fuel prog bound selfRec .erased allowCap ctx .boolTy (.space 0)
    | boolLit {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        (b : Bool) :
      HasType fuel prog bound selfRec stage allowCap ctx (.boolLit b) .boolTy
    | boolRec {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        {motive scrut thenBranch elseBranch : Term} {mSort : Val}
        {scrutVal thenTy elseTy resTy : Val} :
      HasType fuel prog bound selfRec .erased false
        (ctx.pushFresh .many .boolTy false) motive mSort →
      isValidMotiveSort stage mSort = true →
      HasType fuel prog bound selfRec stage allowCap ctx scrut .boolTy →
      eval fuel prog ctx.env scrut = .ok scrutVal →
      eval fuel prog (.boolLit true :: ctx.env) motive = .ok thenTy →
      HasType fuel prog bound selfRec stage allowCap
        (ctx.pushFresh .zero
          (boolPathPremise prog (ctx.entries.map (fun e => e.isCap))
            scrut scrutVal false) false)
        thenBranch thenTy →
      eval fuel prog (.boolLit false :: ctx.env) motive = .ok elseTy →
      HasType fuel prog bound selfRec stage allowCap
        (ctx.pushFresh .zero
          (boolPathPremise prog (ctx.entries.map (fun e => e.isCap))
            scrut scrutVal true) false)
        elseBranch elseTy →
      eval fuel prog (scrutVal :: ctx.env) motive = .ok resTy →
      HasType fuel prog bound selfRec stage allowCap ctx
        (.boolRec motive scrut thenBranch elseBranch) resTy
    | neverTy {allowCap : Bool} {ctx : CheckCtx} :
      HasType fuel prog bound selfRec .erased allowCap ctx .neverTy (.space 0)
    | neverRec {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        {motive scrut : Term} {mSort scrutVal resTy : Val} :
      HasType fuel prog bound selfRec .erased false
        (ctx.pushFresh .many .neverTy false) motive mSort →
      isValidMotiveSort stage mSort = true →
      HasType fuel prog bound selfRec stage allowCap ctx scrut .neverTy →
      eval fuel prog ctx.env scrut = .ok scrutVal →
      eval fuel prog (scrutVal :: ctx.env) motive = .ok resTy →
      HasType fuel prog bound selfRec stage allowCap ctx
        (.neverRec motive scrut) resTy
    | trapAbort {ctx : CheckCtx} (reason : CoreTrapReason) {capArg : Term} :
      0 < prog.caps.size →
      HasType fuel prog bound selfRec .runtime true ctx capArg (.capRef 0) →
      HasType fuel prog bound selfRec .runtime true ctx
        (.trapAbort reason capArg) .neverTy
    | annSpace {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        {term ty : Term} {n : Nat} {tyVal : Val} :
      HasType fuel prog bound selfRec .erased false ctx ty (.space n) →
      (stage = .runtime → n = 0) →
      eval fuel prog ctx.env ty = .ok tyVal →
      HasType fuel prog bound selfRec stage allowCap ctx term tyVal →
      HasType fuel prog bound selfRec stage allowCap ctx (.ann term ty) tyVal
    | annCap {ctx : CheckCtx} {term ty : Term} {tyVal : Val} :
      HasType fuel prog bound selfRec .erased false ctx ty .cap →
      eval fuel prog ctx.env ty = .ok tyVal →
      HasType fuel prog bound selfRec .runtime true ctx term tyVal →
      HasType fuel prog bound selfRec .runtime true ctx (.ann term ty) tyVal
    | annProp {allowCap : Bool} {ctx : CheckCtx}
        {term ty : Term} {tyVal : Val} :
      HasType fuel prog bound selfRec .erased false ctx ty .prop →
      eval fuel prog ctx.env ty = .ok tyVal →
      HasType fuel prog bound selfRec .erased false ctx term tyVal →
      HasType fuel prog bound selfRec .erased allowCap ctx (.ann term ty) tyVal
    | capRef {allowCap : Bool} {ctx : CheckCtx} {capId : Nat} :
      capId < prog.caps.size →
      HasType fuel prog bound selfRec .erased allowCap ctx (.capRef capId) .cap
    | piPure {allowCap : Bool} {ctx : CheckCtx}
        {mult : Mult} {dom cod : Term}
        {n m : Nat} {domVal : Val} :
      HasType fuel prog bound selfRec .erased false ctx dom (.space n) →
      eval fuel prog ctx.env dom = .ok domVal →
      HasType fuel prog bound selfRec .erased false
        (ctx.pushFresh mult domVal false) cod (.space m) →
      HasType fuel prog bound selfRec .erased allowCap ctx
        (.pi .pure mult dom cod) (.space (Nat.max n m))
    | piPureProp {allowCap : Bool} {ctx : CheckCtx}
        {mult : Mult} {dom cod : Term} {n : Nat} {domVal : Val} :
      HasType fuel prog bound selfRec .erased false ctx dom (.space n) →
      eval fuel prog ctx.env dom = .ok domVal →
      HasType fuel prog bound selfRec .erased false
        (ctx.pushFresh mult domVal false) cod .prop →
      HasType fuel prog bound selfRec .erased allowCap ctx
        (.pi .pure mult dom cod) .prop
    | piCapSpace {allowCap : Bool} {ctx : CheckCtx}
        {mult : Mult} {dom cod : Term}
        {n : Nat} {domVal codSort : Val} :
      HasType fuel prog bound selfRec .erased false ctx dom (.space n) →
      eval fuel prog ctx.env dom = .ok domVal →
      HasType fuel prog bound selfRec .erased false
        (ctx.pushFresh mult domVal false) cod codSort →
      IsCapCodSort codSort →
      HasType fuel prog bound selfRec .erased allowCap ctx
        (.pi .cap mult dom cod) .cap
    | piPropSpace {allowCap : Bool} {ctx : CheckCtx}
        {dom cod : Term} {m : Nat} {domVal : Val} :
      HasType fuel prog bound selfRec .erased false ctx dom .prop →
      eval fuel prog ctx.env dom = .ok domVal →
      HasType fuel prog bound selfRec .erased false
        (ctx.pushFresh .zero domVal false) cod (.space m) →
      HasType fuel prog bound selfRec .erased allowCap ctx
        (.pi .pure .zero dom cod) (.space m)
    | piPropProp {allowCap : Bool} {ctx : CheckCtx}
        {dom cod : Term} {domVal : Val} :
      HasType fuel prog bound selfRec .erased false ctx dom .prop →
      eval fuel prog ctx.env dom = .ok domVal →
      HasType fuel prog bound selfRec .erased false
        (ctx.pushFresh .zero domVal false) cod .prop →
      HasType fuel prog bound selfRec .erased allowCap ctx
        (.pi .pure .zero dom cod) .prop
    | piPropCap {allowCap : Bool} {ctx : CheckCtx}
        {dom cod : Term} {domVal codSort : Val} :
      HasType fuel prog bound selfRec .erased false ctx dom .prop →
      eval fuel prog ctx.env dom = .ok domVal →
      HasType fuel prog bound selfRec .erased false
        (ctx.pushFresh .zero domVal false) cod codSort →
      IsCapCodSort codSort →
      HasType fuel prog bound selfRec .erased allowCap ctx
        (.pi .cap .zero dom cod) .cap
    | piCapCap {allowCap : Bool} {ctx : CheckCtx}
        {mult : Mult} {dom cod : Term}
        {domVal codSort : Val} :
      mult ≠ .zero →
      HasType fuel prog bound selfRec .erased false ctx dom .cap →
      eval fuel prog ctx.env dom = .ok domVal →
      HasType fuel prog bound selfRec .erased false
        (ctx.pushFresh mult domVal true) cod codSort →
      IsCapCodSort codSort →
      HasType fuel prog bound selfRec .erased allowCap ctx
        (.pi .cap mult dom cod) .cap
    | lam {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        {kind : PiKind} {mult : Mult} {domVal : Val} {codCl : Closure}
        {body : Term} {codTy : Val} :
      (kind = .cap → stage = .runtime ∧ allowCap = true) →
      applyClosure fuel prog codCl (.neu (.var ctx.lvl)) = .ok codTy →
      HasType fuel prog bound selfRec stage
        (if stage == .erased then false else kind == .cap && allowCap)
        (ctx.pushFresh mult domVal
          (match domVal with
            | .capRef _ | .pi .cap _ _ _ => true
            | _ => false))
        body codTy →
      HasType fuel prog bound selfRec stage allowCap ctx
        (.lam body) (.pi kind mult domVal codCl)
    | app {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        {fn arg : Term} {kind : PiKind} {mult : Mult} {domVal : Val}
        {codCl : Closure} {argVal resTy : Val} :
      HasType fuel prog bound selfRec stage allowCap ctx fn
        (.pi kind mult domVal codCl) →
      (kind = .cap → stage = .runtime ∧ allowCap = true) →
      HasType fuel prog bound selfRec
        (if mult == .zero then .erased else stage)
        (if mult == .zero then false else allowCap)
        ctx arg domVal →
      eval fuel prog ctx.env arg = .ok argVal →
      applyClosure fuel prog codCl argVal = .ok resTy →
      HasType fuel prog bound selfRec stage allowCap ctx (.app fn arg) resTy
    | var {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        {ix : Nat} {entry : CheckEntry} :
      ctx.entries[ix]? = some entry →
      (stage = .runtime → entry.mult ≠ .zero) →
      (entry.isCap = true → stage = .runtime ∧ allowCap = true) →
      HasType fuel prog bound selfRec stage allowCap ctx (.var ix) entry.ty
    | defRef {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        {id : Nat} {d : CDef} {ty : Val} :
      id < bound →
      prog.defs[id]? = some d →
      (d.piKind = .cap → stage = .runtime ∧ allowCap = true) →
      ((d.retTy == .space 0) = true → stage = .erased) →
      eval fuel prog [] (buildDefPi d.piKind d.params d.retTy) = .ok ty →
      HasType fuel prog bound selfRec stage allowCap ctx (.defRef id) ty
    | letSpace {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        {mult : Mult} {ty val body : Term} {n : Nat}
        {tyVal valSem bodyTy : Val} :
      HasType fuel prog bound selfRec .erased false ctx ty (.space n) →
      (stage = .runtime → mult ≠ .zero → n = 0) →
      eval fuel prog ctx.env ty = .ok tyVal →
      HasType fuel prog bound selfRec
        (if mult == .zero then .erased else stage)
        (if mult == .zero then false else allowCap)
        ctx val tyVal →
      eval fuel prog ctx.env val = .ok valSem →
      HasType fuel prog bound selfRec stage allowCap
        (ctx.push mult tyVal false valSem) body bodyTy →
      HasType fuel prog bound selfRec stage allowCap ctx
        (.letIn mult ty val body) bodyTy
    | letCap {ctx : CheckCtx} {mult : Mult} {ty val body : Term}
        {tyVal valSem bodyTy : Val} :
      mult ≠ .zero →
      HasType fuel prog bound selfRec .erased false ctx ty .cap →
      eval fuel prog ctx.env ty = .ok tyVal →
      HasType fuel prog bound selfRec .runtime true ctx val tyVal →
      eval fuel prog ctx.env val = .ok valSem →
      HasType fuel prog bound selfRec .runtime true
        (ctx.push mult tyVal true valSem) body bodyTy →
      HasType fuel prog bound selfRec .runtime true ctx
        (.letIn mult ty val body) bodyTy
    | letProp {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        {ty val body : Term} {tyVal valSem bodyTy : Val} :
      HasType fuel prog bound selfRec .erased false ctx ty .prop →
      eval fuel prog ctx.env ty = .ok tyVal →
      HasType fuel prog bound selfRec .erased false ctx val tyVal →
      eval fuel prog ctx.env val = .ok valSem →
      HasType fuel prog bound selfRec stage allowCap
        (ctx.push .zero tyVal false valSem) body bodyTy →
      HasType fuel prog bound selfRec stage allowCap ctx
        (.letIn .zero ty val body) bodyTy
    | intLit {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        (v : IntVal) :
      HasType fuel prog bound selfRec stage allowCap ctx (.intLit v)
        (.intTy v.ty)
    | primWrapping {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        {op : CoreBinOp} (ty : IntType) {left right : Term} :
      IsIntBinOp op →
      HasType fuel prog bound selfRec stage allowCap ctx left (.intTy ty) →
      HasType fuel prog bound selfRec stage allowCap ctx right (.intTy ty) →
      HasType fuel prog bound selfRec stage allowCap ctx
        (.primBin op ty left right) (.intTy ty)
    | primCmp {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        {op : CoreBinOp} (ty : IntType) {left right : Term} :
      IsCmpBinOp op →
      HasType fuel prog bound selfRec stage allowCap ctx left (.intTy ty) →
      HasType fuel prog bound selfRec stage allowCap ctx right (.intTy ty) →
      HasType fuel prog bound selfRec stage allowCap ctx
        (.primBin op ty left right) .boolTy
    | tupleTy {allowCap : Bool} {ctx : CheckCtx} {fs : List Term} :
      2 ≤ fs.length →
      WellTypedTupleFields fuel prog bound selfRec ctx fs →
      HasType fuel prog bound selfRec .erased allowCap ctx (.tupleTy fs)
        (.space 0)
    | tupleLit {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        {es : List Term} {expected : Val} {baseOnly : Bool}
        {env : List Val} {fields : List Term} {elemVals : List Val}
        {predTarget : Val} :
      2 ≤ es.length →
      valSortIsSpace0 fuel prog ctx.tyEnv expected = .ok true →
      baseOfVal expected = .ok (.tupleTy baseOnly env fields) →
      fields.length = es.length →
      WellTypedTupleElems fuel prog bound selfRec stage allowCap ctx env fields
        es elemVals →
      predOfVal fuel prog expected (.tupleLit elemVals) = .ok predTarget →
      clauseSubset fuel prog ctx.tyEnv .propTrue predTarget = .ok true →
      HasType fuel prog bound selfRec stage allowCap ctx (.tupleLit es) expected
    | tupleProj {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        {ix arity : Nat} {tuple : Term} {tTy : Val} {baseOnly : Bool}
        {env : List Val} {fields : List Term} {tVal fieldTy resTy : Val} :
      HasType fuel prog bound selfRec stage allowCap ctx tuple tTy →
      baseOfVal tTy = .ok (.tupleTy baseOnly env fields) →
      fields.length = arity → 2 ≤ arity → ix < arity →
      eval fuel prog ctx.env tuple = .ok tVal →
      evalTupleFieldType fuel prog env fields 0 ix arity
        (unrefineVal tVal) = .ok fieldTy →
      baseOfVal fieldTy = .ok resTy →
      HasType fuel prog bound selfRec stage allowCap ctx
        (.tupleProj ix arity tuple) resTy
    | refineTy {allowCap : Bool} {ctx : CheckCtx} {ty pred : Term}
        {tyVal : Val} :
      HasType fuel prog bound selfRec .erased false ctx ty (.space 0) →
      eval fuel prog ctx.env ty = .ok tyVal →
      HasType fuel prog bound selfRec .erased false
        (ctx.pushFresh .many tyVal false) pred .prop →
      HasType fuel prog bound selfRec .erased allowCap ctx
        (.refineTy ty pred) (.space 0)
    | baseOf {allowCap : Bool} {ctx : CheckCtx} {ty : Term} :
      HasType fuel prog bound selfRec .erased false ctx ty (.space 0) →
      HasType fuel prog bound selfRec .erased allowCap ctx (.baseOf ty)
        (.space 0)
    | refineMk {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        {val proof : Term} {expected baseExp vVal predExp : Val} :
      valSortIsSpace0 fuel prog ctx.tyEnv expected = .ok true →
      baseOfVal expected = .ok baseExp →
      HasType fuel prog bound selfRec stage allowCap ctx val baseExp →
      eval fuel prog ctx.env val = .ok vVal →
      predOfVal fuel prog expected (unrefineVal vVal) = .ok predExp →
      HasType fuel prog bound selfRec .erased false ctx proof predExp →
      HasType fuel prog bound selfRec stage allowCap ctx
        (.refineMk val proof) expected
    | unrefine {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        {term : Term} {tTy resTy : Val} :
      HasType fuel prog bound selfRec stage allowCap ctx term tTy →
      valSortIsSpace0 fuel prog ctx.tyEnv tTy = .ok true →
      baseOfVal tTy = .ok resTy →
      HasType fuel prog bound selfRec stage allowCap ctx (.unrefine term) resTy
    | proofOf {allowCap : Bool} {ctx : CheckCtx} {term : Term}
        {tTy tVal resTy : Val} :
      HasType fuel prog bound selfRec .erased false ctx term tTy →
      valSortIsSpace0 fuel prog ctx.tyEnv tTy = .ok true →
      eval fuel prog ctx.env term = .ok tVal →
      predOfVal fuel prog tTy (unrefineVal tVal) = .ok resTy →
      HasType fuel prog bound selfRec .erased allowCap ctx (.proofOf term) resTy
    | liftTy {allowCap : Bool} {ctx : CheckCtx}
        {delta : Nat} {ty : Term} {n : Nat} :
      HasType fuel prog bound selfRec .erased false ctx ty (.space n) →
      HasType fuel prog bound selfRec .erased allowCap ctx
        (.liftTy delta ty) (.space (n + delta))
    | lift {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        {delta : Nat} {v : Term} {innerTy : Val} :
      HasType fuel prog bound selfRec stage allowCap ctx v innerTy →
      HasType fuel prog bound selfRec stage allowCap ctx
        (.lift v) (.liftTy delta innerTy)
    | lower {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        {delta : Nat} {v : Term} {innerTy : Val} :
      HasType fuel prog bound selfRec stage allowCap ctx v
        (.liftTy delta innerTy) →
      HasType fuel prog bound selfRec stage allowCap ctx (.lower v) innerTy
    | prop {allowCap : Bool} {ctx : CheckCtx} :
      HasType fuel prog bound selfRec .erased allowCap ctx .prop (.space 1)
    | propTrue {allowCap : Bool} {ctx : CheckCtx} :
      HasType fuel prog bound selfRec .erased allowCap ctx .propTrue .prop
    | propAnd {allowCap : Bool} {ctx : CheckCtx} {left right : Term}
        {lVal : Val} :
      HasType fuel prog bound selfRec .erased false ctx left .prop →
      eval fuel prog ctx.env left = .ok lVal →
      HasType fuel prog bound selfRec .erased false
        (ctx.pushFresh .zero lVal false) right .prop →
      HasType fuel prog bound selfRec .erased allowCap ctx
        (.propAnd left right) .prop
    | predOf {allowCap : Bool} {ctx : CheckCtx} {ty val : Term}
        {tyVal bTy : Val} :
      HasType fuel prog bound selfRec .erased false ctx ty (.space 0) →
      eval fuel prog ctx.env ty = .ok tyVal →
      baseOfVal tyVal = .ok bTy →
      HasType fuel prog bound selfRec .erased false ctx val bTy →
      HasType fuel prog bound selfRec .erased allowCap ctx (.predOf ty val)
        .prop
    | propAndIntro {allowCap : Bool} {ctx : CheckCtx} {l r : Term}
        {p : Val} {qCl : Closure} {lVal qTy : Val} :
      HasType fuel prog bound selfRec .erased false ctx l p →
      eval fuel prog ctx.env l = .ok lVal →
      applyClosure fuel prog qCl lVal = .ok qTy →
      HasType fuel prog bound selfRec .erased false ctx r qTy →
      HasType fuel prog bound selfRec .erased allowCap ctx
        (.propAndIntro l r) (.propAnd p qCl)
    | propWeaken {allowCap : Bool} {ctx : CheckCtx} {proof target : Term}
        {pTy tVal : Val} :
      HasType fuel prog bound selfRec .erased false ctx proof pTy →
      isPropVal fuel prog ctx.tyEnv pTy = .ok true →
      HasType fuel prog bound selfRec .erased false ctx target .prop →
      eval fuel prog ctx.env target = .ok tVal →
      clauseSubset fuel prog ctx.tyEnv pTy tVal = .ok true →
      HasType fuel prog bound selfRec .erased allowCap ctx
        (.propWeaken proof target) tVal
    | liaProof {allowCap : Bool} {ctx : CheckCtx} (ty : IntType)
        {proof target : Term} (cert : LiaCert) {pTy tVal : Val} :
      HasType fuel prog bound selfRec .erased false ctx proof pTy →
      isPropVal fuel prog ctx.tyEnv pTy = .ok true →
      HasType fuel prog bound selfRec .erased false ctx target .prop →
      eval fuel prog ctx.env target = .ok tVal →
      liaCheck fuel prog ctx.tyEnv ty pTy tVal cert = .ok true →
      HasType fuel prog bound selfRec .erased allowCap ctx
        (.liaProof ty proof target cert) tVal
    | intEqSubst {allowCap : Bool} {ctx : CheckCtx} (ty : IntType)
        {motive lhs rhs eqProof body : Term}
        {lhsVal rhsVal motiveLhs resTy : Val} :
      HasType fuel prog bound selfRec .erased false
        (ctx.pushFresh .many (.intTy ty) false) motive .prop →
      HasType fuel prog bound selfRec .erased false ctx lhs (.intTy ty) →
      eval fuel prog ctx.env lhs = .ok lhsVal →
      HasType fuel prog bound selfRec .erased false ctx rhs (.intTy ty) →
      eval fuel prog ctx.env rhs = .ok rhsVal →
      HasType fuel prog bound selfRec .erased false ctx eqProof
        (.isTrue (evalPrimBin .eq ty lhsVal rhsVal)) →
      eval fuel prog (lhsVal :: ctx.env) motive = .ok motiveLhs →
      HasType fuel prog bound selfRec .erased false ctx body motiveLhs →
      eval fuel prog (rhsVal :: ctx.env) motive = .ok resTy →
      HasType fuel prog bound selfRec .erased allowCap ctx
        (.intEqSubst ty motive lhs rhs eqProof body) resTy
    | isTrue {allowCap : Bool} {ctx : CheckCtx} {c : Term} :
      HasType fuel prog bound selfRec .erased false ctx c .boolTy →
      HasType fuel prog bound selfRec .erased allowCap ctx (.isTrue c) .prop
    | trueIntro {allowCap : Bool} {ctx : CheckCtx} :
      HasType fuel prog bound selfRec .erased allowCap ctx
        .trueIntro (.isTrue (.boolLit true))
    | falseElim {allowCap : Bool} {ctx : CheckCtx} {p : Term} :
      HasType fuel prog bound selfRec .erased false ctx p
        (.isTrue (.boolLit false)) →
      HasType fuel prog bound selfRec .erased allowCap ctx (.falseElim p)
        .neverTy
    | divUnchecked {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        (op : CoreDivOp) (ty : IntType) {l r nz noOv : Term}
        {lVal rVal : Val} :
      HasType fuel prog bound selfRec stage allowCap ctx l (.intTy ty) →
      HasType fuel prog bound selfRec stage allowCap ctx r (.intTy ty) →
      eval fuel prog ctx.env l = .ok lVal →
      eval fuel prog ctx.env r = .ok rVal →
      HasType fuel prog bound selfRec .erased false ctx nz
        (.isTrue (neZeroVal ty rVal)) →
      HasType fuel prog bound selfRec .erased false ctx noOv
        (.isTrue (divNoOvVal ty lVal rVal)) →
      HasType fuel prog bound selfRec stage allowCap ctx
        (.divUnchecked op ty l r nz noOv) (.intTy ty)
    | recCall {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        {defId : Nat} {args : List Term} {decProof : Term}
        {info : SelfRecInfo} {argEnv : List Val}
        {nextMeasureVal resTy : Val} :
      selfRec = some info →
      defId = info.defId →
      WellTypedRecArgs fuel prog bound selfRec stage ctx [] info.params args
        argEnv →
      eval fuel prog argEnv info.measureTerm = .ok nextMeasureVal →
      HasType fuel prog bound selfRec .erased false ctx decProof
        (.isTrue (evalPrimBin .lt info.measureTy nextMeasureVal
          info.curMeasureVal)) →
      eval fuel prog argEnv info.retTy = .ok resTy →
      HasType fuel prog bound selfRec stage allowCap ctx
        (.recCall defId args decProof) resTy
    | conv {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        {t : Term} {actual expected : Val} :
      HasType fuel prog bound selfRec stage allowCap ctx t actual →
      conv fuel prog ctx.tyEnv (.space 0) expected actual = .ok true →
      HasType fuel prog bound selfRec stage allowCap ctx t expected

  /-- Declarative well-typedness of tuple type field telescopes. -/
  public inductive WellTypedTupleFields (fuel : Nat) (prog : CProgram)
      (bound : Nat) (selfRec : Option SelfRecInfo) :
      CheckCtx → List Term → Prop where
    | nil {ctx : CheckCtx} : WellTypedTupleFields fuel prog bound selfRec ctx []
    | cons {ctx : CheckCtx} {f : Term} {rest : List Term} {fVal baseF : Val} :
      HasType fuel prog bound selfRec .erased false ctx f (.space 0) →
      eval fuel prog ctx.env f = .ok fVal →
      baseOfVal fVal = .ok baseF →
      WellTypedTupleFields fuel prog bound selfRec
        (ctx.pushFresh .many baseF false) rest →
      WellTypedTupleFields fuel prog bound selfRec ctx (f :: rest)

  /-- Declarative well-typedness of tuple literal elements against base
      field types. -/
  public inductive WellTypedTupleElems (fuel : Nat) (prog : CProgram)
      (bound : Nat) (selfRec : Option SelfRecInfo) :
      CheckStage → Bool → CheckCtx →
      List Val → List Term → List Term → List Val → Prop
    where
    | nil {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        {env : List Val} :
      WellTypedTupleElems fuel prog bound selfRec stage allowCap ctx env
        [] [] []
    | cons {stage : CheckStage} {allowCap : Bool} {ctx : CheckCtx}
        {env : List Val} {f : Term} {fRest : List Term}
        {e : Term} {eRest : List Term} {fTy baseF eVal : Val}
        {restVals : List Val} :
      eval fuel prog env f = .ok fTy →
      baseOfVal fTy = .ok baseF →
      HasType fuel prog bound selfRec stage allowCap ctx e baseF →
      eval fuel prog ctx.env e = .ok eVal →
      WellTypedTupleElems fuel prog bound selfRec stage allowCap ctx
        (unrefineVal eVal :: env) fRest eRest restVals →
      WellTypedTupleElems fuel prog bound selfRec stage allowCap ctx env
        (f :: fRest) (e :: eRest) (eVal :: restVals)

  /-- Declarative well-typedness of self-recursive call arguments. -/
  public inductive WellTypedRecArgs (fuel : Nat) (prog : CProgram)
      (bound : Nat) (selfRec : Option SelfRecInfo) :
      CheckStage → CheckCtx → List Val → List CParam → List Term →
      List Val → Prop where
    | nil {stage : CheckStage} {ctx : CheckCtx} {argEnv : List Val} :
      WellTypedRecArgs fuel prog bound selfRec stage ctx argEnv [] [] argEnv
    | cons {stage : CheckStage} {ctx : CheckCtx} {argEnv : List Val}
        {p : CParam} {ps : List CParam} {a : Term} {as : List Term}
        {pTy argVal : Val} {outEnv : List Val} :
      eval fuel prog argEnv p.ty = .ok pTy →
      HasType fuel prog bound selfRec
        (if p.mult == .zero then .erased else stage) false ctx a pTy →
      eval fuel prog ctx.env a = .ok argVal →
      WellTypedRecArgs fuel prog bound selfRec stage ctx (argVal :: argEnv)
        ps as outEnv →
      WellTypedRecArgs fuel prog bound selfRec stage ctx argEnv (p :: ps)
        (a :: as) outEnv
end

/-- Declarative well-typedness of a definition's parameter telescope. -/
public inductive WellTypedParams (fuel : Nat) (prog : CProgram)
    (bound : Nat) (kind : PiKind) :
    CheckCtx → List CParam → CheckCtx → Prop where
  | nil (ctx : CheckCtx) :
    WellTypedParams fuel prog bound kind ctx [] ctx
  | consSpace {ctx ctxOut : CheckCtx} {p : CParam} {ps : List CParam}
      {n : Nat} {tyVal : Val} :
    HasType fuel prog bound none .erased false ctx p.ty (.space n) →
    (p.mult ≠ .zero → n = 0) →
    eval fuel prog ctx.env p.ty = .ok tyVal →
    WellTypedParams fuel prog bound kind
      (ctx.pushFresh p.mult tyVal false) ps ctxOut →
    WellTypedParams fuel prog bound kind ctx (p :: ps) ctxOut
  | consCap {ctx ctxOut : CheckCtx} {p : CParam} {ps : List CParam}
      {tyVal : Val} :
    kind = .cap →
    p.mult ≠ .zero →
    HasType fuel prog bound none .erased false ctx p.ty .cap →
    eval fuel prog ctx.env p.ty = .ok tyVal →
    WellTypedParams fuel prog bound kind
      (ctx.pushFresh p.mult tyVal true) ps ctxOut →
    WellTypedParams fuel prog bound kind ctx (p :: ps) ctxOut
  | consProp {ctx ctxOut : CheckCtx} {p : CParam} {ps : List CParam}
      {tyVal : Val} :
    p.mult = .zero →
    HasType fuel prog bound none .erased false ctx p.ty .prop →
    eval fuel prog ctx.env p.ty = .ok tyVal →
    WellTypedParams fuel prog bound kind
      (ctx.pushFresh .zero tyVal false) ps ctxOut →
    WellTypedParams fuel prog bound kind ctx (p :: ps) ctxOut

/-- Well-formed `SelfRecInfo` specification matching `d.decreases`. -/
public def WellTypedSelfRec (fuel : Nat) (prog : CProgram) (fid : Nat)
    (d : CDef) (ctx : CheckCtx) (selfRec : Option SelfRecInfo) : Prop :=
  (d.decreases = none ∧ selfRec = none) ∨
  (∃ mTy mTerm curM,
    d.decreases = some (mTy, mTerm) ∧
    d.piKind = .pure ∧ d.unfold = false ∧ fid ≠ prog.mainId ∧
    mTy.signed = false ∧
    HasType fuel prog fid none .erased false ctx mTerm (.intTy mTy) ∧
    eval fuel prog ctx.env mTerm = .ok curM ∧
    selfRec = some {
      defId := fid
      params := d.params
      retTy := d.retTy
      measureTy := mTy
      measureTerm := mTerm
      curMeasureVal := curM
    })

/-- Declarative well-typedness of a top-level definition. -/
public structure WellTypedDef (fuel : Nat) (prog : CProgram)
    (fid : Nat) (d : CDef) : Prop where
  unfold_pure : d.unfold = true → d.piKind = .pure
  body_typed :
    ((d.retTy == .space 0) = true ∧ d.piKind = .pure ∧ fid ≠ prog.mainId ∧
      d.decreases = none ∧
      (∀ p ∈ d.params, p.mult = .zero) ∧
      ∃ ctx : CheckCtx,
        WellTypedParams fuel prog fid .pure CheckCtx.empty d.params ctx ∧
        HasType fuel prog fid none .erased false ctx d.body (.space 0)) ∨
    ((d.retTy == .space 0) = false ∧
      ∃ (ctx : CheckCtx) (retVal : Val) (selfRec : Option SelfRecInfo),
        WellTypedParams fuel prog fid d.piKind CheckCtx.empty d.params ctx ∧
        HasType fuel prog fid none .erased false ctx d.retTy (.space 0) ∧
        eval fuel prog ctx.env d.retTy = .ok retVal ∧
        (fid = prog.mainId →
          ∃ ty : IntType, baseOfVal retVal = .ok (.intTy ty)) ∧
        WellTypedSelfRec fuel prog fid d ctx selfRec ∧
        HasType fuel prog fid selfRec .runtime (d.piKind == .cap) ctx d.body
          retVal)

/-- Declarative well-typedness of a Core TT program. -/
public structure WellTypedProgram (fuel : Nat) (prog : CProgram) : Prop where
  main_lt : prog.mainId < prog.defs.size
  main_mask : ∃ mask : List Bool,
    buildParamMask prog.caps (prog.defs[prog.mainId]).params = .ok mask ∧
      mask.any _root_.id = false
  main_no_zero :
    (prog.defs[prog.mainId]).params.any (fun p => p.mult == .zero) = false
  defs_wt : ∀ (fid : Nat) (h : fid < prog.defs.size),
    WellTypedDef fuel prog fid prog.defs[fid]

private theorem typing_except_bind_ok {α β ε : Type} {x : Except ε α}
    {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem except_bind_unit_ok {β ε : Type} {x : Except ε Unit}
    {f : Unit → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) :
    x = .ok () ∧ f () = .ok b := by
  cases x with
  | error e => cases h
  | ok u => cases u; exact ⟨rfl, h⟩

private theorem ite_err_ok {α ε : Type} {c : Bool} {err : ε}
    {rest : Except ε α} {a : α}
    (h : (if c = true then .error err else rest) = .ok a) :
    c = false ∧ rest = .ok a := by
  cases c <;> simp at h
  exact ⟨rfl, h⟩

private theorem dite_err_ok {α ε : Type} {P : Prop} [Decidable P]
    {err : ε} {rest : Except ε α} {a : α}
    (h : (if P then .error err else rest) = .ok a) :
    ¬P ∧ rest = .ok a := by
  by_cases hP : P <;> simp [hP] at h ⊢
  exact h

private theorem dite_ok_err {α ε : Type} {P : Prop} [Decidable P]
    {err : ε} {rest : Except ε α} {a : α}
    (h : (if P then rest else .error err) = .ok a) :
    P ∧ rest = .ok a := by
  by_cases hP : P <;> simp [hP] at h ⊢
  exact h

private theorem guard_stage_erased {stage : CheckStage}
    (h : (stage != .erased) = false) : stage = .erased := by
  cases stage <;> simp [bne, BEq.beq] at h ⊢

private theorem guard_runtime_zero {stage : CheckStage} {n : Nat}
    (h : (stage == .runtime && n != 0) = false) :
    stage = .runtime → n = 0 := by
  intro hSt; subst hSt; cases n <;> simp [bne, BEq.beq] at h ⊢

private theorem guard_runtime_cap {stage : CheckStage} {allowCap : Bool}
    (h : (stage != .runtime || !allowCap) = false) :
    stage = .runtime ∧ allowCap = true := by
  cases stage <;> cases allowCap <;> simp [bne, BEq.beq] at h ⊢

private theorem guard_cap_use {k : PiKind} {stage : CheckStage}
    {allowCap : Bool}
    (h : (k == .cap && (stage == .erased || !allowCap)) = false) :
    k = .cap → stage = .runtime ∧ allowCap = true := by
  intro hk; subst hk; cases stage <;> cases allowCap <;> simp [BEq.beq] at h ⊢

private theorem guard_cap_app {k : PiKind} {stage : CheckStage}
    {allowCap : Bool}
    (h : (k == .cap && (stage != .runtime || !allowCap)) = false) :
    k = .cap → stage = .runtime ∧ allowCap = true := by
  intro hk; subst hk
  cases stage <;> cases allowCap <;> simp [bne, BEq.beq] at h ⊢

private theorem guard_cap_flag {flag : Bool} {stage : CheckStage}
    {allowCap : Bool}
    (h : (flag && (stage == .erased || !allowCap)) = false) :
    flag = true → stage = .runtime ∧ allowCap = true := by
  intro hf; subst hf; cases stage <;> cases allowCap <;> simp at h ⊢

private theorem guard_mult_nonzero_rt {stage : CheckStage} {m : Mult}
    (h : (stage == .runtime && m == .zero) = false) :
    stage = .runtime → m ≠ .zero := by
  intro hSt hZ; subst hSt hZ; simp at h

private theorem guard_mult_nonzero_let {stage : CheckStage} {m : Mult} {n : Nat}
    (h : (stage == .runtime && m != .zero && n != 0) = false) :
    stage = .runtime → m ≠ .zero → n = 0 := by
  intro hSt hMz; subst hSt
  cases m with
  | zero => exact absurd rfl hMz
  | one | many => cases n <;> simp [bne, BEq.beq] at h ⊢

private theorem guard_runtime_cap_let {stage : CheckStage} {allowCap : Bool}
    {m : Mult}
    (h : (stage != .runtime || !allowCap || m == .zero) = false) :
    stage = .runtime ∧ allowCap = true ∧ m ≠ .zero := by
  cases stage <;> cases allowCap <;> cases m <;> simp [bne, BEq.beq] at h ⊢

private theorem guard_cap_param {k : PiKind} {m : Mult}
    (h : (k != .cap || m == .zero) = false) :
    k = .cap ∧ m ≠ .zero := by
  cases k <;> cases m <;> simp [bne, BEq.beq] at h ⊢

private theorem guard_mult_eq {m1 m2 : Mult}
    (h : (m1 != m2) = false) : m1 = m2 := by
  cases m1 <;> cases m2 <;> simp [bne, BEq.beq] at h ⊢

private theorem guard_mult_pair_eq {m1 m1' m2 m2' : Mult}
    (h : (m1 != m1' || m2 != m2') = false) : m1 = m1' ∧ m2 = m2' :=
  let ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
  ⟨guard_mult_eq h1, guard_mult_eq h2⟩

private theorem guard_motive_sort {stage : CheckStage} {mSort : Val}
    (h : (!isValidMotiveSort stage mSort) = false) :
    isValidMotiveSort stage mSort = true := by
  cases hb : isValidMotiveSort stage mSort <;> simp_all

private theorem guard_type_def {d : CDef} {stage : CheckStage}
    (h : ((d.retTy == .space 0) && (stage != .erased)) = false) :
    (d.retTy == .space 0) = true → stage = .erased := by
  intro hEq
  rw [hEq, Bool.true_and] at h
  exact guard_stage_erased h

private theorem guard_bool_true {b : Bool} (h : (!b) = false) : b = true := by
  cases b <;> simp_all

private theorem guard_tuple_proj_bounds {len arity ix : Nat}
    (h : (len != arity || arity < 2 || decide (ix ≥ arity)) = false) :
    len = arity ∧ 2 ≤ arity ∧ ix < arity := by
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not,
    Nat.not_lt] at h
  exact ⟨h.1.1, h.1.2, by omega⟩

private theorem infer_erased_guard {α : Type} {stage : CheckStage}
    {err : CoreError} {rest : Except CoreError α} {a : α}
    (h : (if (stage != .erased) = true then .error err else rest) = .ok a) :
    stage = .erased ∧ rest = .ok a :=
  let ⟨hSt, hRest⟩ := ite_err_ok h
  ⟨guard_stage_erased hSt, hRest⟩

local macro "erased_only" h:ident : tactic => do
  let hp ← `(Lean.Parser.Tactic.rcasesPatLo| $h:ident)
  `(tactic| (
    have htmp := $h
    unfold inferTerm at htmp
    clear $h
    obtain ⟨hEr, $hp⟩ := infer_erased_guard htmp
    subst hEr))

local macro "finish_ok" h:ident t:term : tactic =>
  `(tactic| (have hEq := Except.ok.inj $h; subst hEq; exact $t))

local macro "unpack_bind" h:ident "=>" v:ident "," hv:ident : tactic => do
  let vp ← `(Lean.Parser.Tactic.rcasesPatLo| $v:ident)
  let hvp ← `(Lean.Parser.Tactic.rcasesPatLo| $hv:ident)
  let hp ← `(Lean.Parser.Tactic.rcasesPatLo| $h:ident)
  `(tactic| (
    have htmp := typing_except_bind_ok $h
    clear $h
    obtain ⟨$vp, $hvp, $hp⟩ := htmp))

local macro "unpack_unit" h:ident "=>" hv:ident : tactic => do
  let hvp ← `(Lean.Parser.Tactic.rcasesPatLo| $hv:ident)
  let hp ← `(Lean.Parser.Tactic.rcasesPatLo| $h:ident)
  `(tactic| (
    have htmp := except_bind_unit_ok $h
    clear $h
    obtain ⟨$hvp, $hp⟩ := htmp))

local macro "unpack_guard" h:ident "=>" hg:ident : tactic => do
  let hgp ← `(Lean.Parser.Tactic.rcasesPatLo| $hg:ident)
  let hp ← `(Lean.Parser.Tactic.rcasesPatLo| $h:ident)
  `(tactic| (
    have htmp := ite_err_ok $h
    clear $h
    obtain ⟨$hgp, $hp⟩ := htmp))

private theorem checkTerm_other_eq {fuel : Nat} {prog : CProgram}
    {bound : Nat} {selfRec : Option SelfRecInfo} {stage : CheckStage}
    {allowCap : Bool} {ctx : CheckCtx} {t : Term} {expected : Val}
    (hNotLam : ∀ b, t ≠ .lam b)
    (hNotLet : ∀ m ty v b, t ≠ .letIn m ty v b)
    (hNotTuple : ∀ es, t ≠ .tupleLit es)
    (hNotRefine : ∀ v p, t ≠ .refineMk v p)
    (hNotAnd : ∀ l r, t ≠ .propAndIntro l r)
    (hNotLift : ∀ v, t ≠ .lift v) :
    checkTerm fuel prog bound selfRec stage allowCap ctx t expected =
      (do
        let actual <- inferTerm fuel prog bound selfRec stage allowCap ctx t
        let ok <- conv fuel prog ctx.tyEnv (.space 0) expected actual
        if ok then .ok () else .error (.typeError "type mismatch")) := by
  cases t <;> first
    | exact absurd rfl (hNotLam _)
    | exact absurd rfl (hNotLet _ _ _ _)
    | exact absurd rfl (hNotTuple _)
    | exact absurd rfl (hNotRefine _ _)
    | exact absurd rfl (hNotAnd _ _)
    | exact absurd rfl (hNotLift _)
    | simp [checkTerm]

private theorem inferTerm_intEqSubst_inv {fuel : Nat} {prog : CProgram}
    {bound : Nat} {selfRec : Option SelfRecInfo} {stage : CheckStage}
    {allowCap : Bool} {ctx : CheckCtx}
    {ty : IntType} {motive lhs rhs eqProof body : Term} {resTy : Val}
    (h : inferTerm fuel prog bound selfRec stage allowCap ctx
      (.intEqSubst ty motive lhs rhs eqProof body) = .ok resTy) :
    ∃ lhsVal rhsVal motiveLhs,
      stage = .erased ∧
      inferTerm fuel prog bound selfRec .erased false
        (ctx.pushFresh .many (.intTy ty) false) motive = .ok .prop ∧
      checkTerm fuel prog bound selfRec .erased false ctx lhs (.intTy ty) =
        .ok () ∧
      eval fuel prog ctx.env lhs = .ok lhsVal ∧
      checkTerm fuel prog bound selfRec .erased false ctx rhs (.intTy ty) =
        .ok () ∧
      eval fuel prog ctx.env rhs = .ok rhsVal ∧
      checkTerm fuel prog bound selfRec .erased false ctx eqProof
        (.isTrue (evalPrimBin .eq ty lhsVal rhsVal)) = .ok () ∧
      eval fuel prog (lhsVal :: ctx.env) motive = .ok motiveLhs ∧
      checkTerm fuel prog bound selfRec .erased false ctx body motiveLhs =
        .ok () ∧
      eval fuel prog (rhsVal :: ctx.env) motive = .ok resTy := by
  erased_only h
  unpack_bind h => mSort, hM
  cases mSort with
  | prop =>
    unpack_unit h => hL
    unpack_bind h => lhsVal, hLEv
    unpack_unit h => hR
    unpack_bind h => rhsVal, hREv
    unpack_unit h => hEq
    unpack_bind h => motiveLhs, hMLhs
    unpack_unit h => hBody
    exact ⟨lhsVal, rhsVal, motiveLhs, rfl, hM, hL, hLEv, hR, hREv, hEq,
      hMLhs, hBody, h⟩
  | _ => cases h

mutual
  /-- Soundness of bidirectional type inference against `HasType`. -/
  public theorem inferTerm_sound {fuel : Nat} {prog : CProgram}
      {bound : Nat} {selfRec : Option SelfRecInfo} {stage : CheckStage}
      {allowCap : Bool} {ctx : CheckCtx} {t : Term} {ty : Val}
      (hOk : inferTerm fuel prog bound selfRec stage allowCap ctx t = .ok ty) :
      HasType fuel prog bound selfRec stage allowCap ctx t ty := by
    match hTerm : t with
    | .space lvl => subst hTerm; erased_only hOk; finish_ok hOk (.space lvl)
    | .cap => subst hTerm; simp [inferTerm] at hOk
    | .intTy ty => subst hTerm; erased_only hOk; finish_ok hOk (.intTy ty)
    | .unitTy => subst hTerm; erased_only hOk; finish_ok hOk .unitTy
    | .unitLit =>
      subst hTerm; simp only [inferTerm] at hOk; finish_ok hOk .unitLit
    | .unitRec motive scrut body =>
      subst hTerm
      unfold inferTerm at hOk
      unpack_bind hOk => mSort, hM
      cases mSort <;> first
        | (simp at hOk; done)
        | (
          rename_i n
          unpack_guard hOk => hGuard
          unpack_unit hOk => hScrut
          unpack_bind hOk => bodyTy, hBodyTy
          unpack_unit hOk => hBody
          unpack_bind hOk => scrutVal, hScrutVal
          exact .unitRec (inferTerm_sound hM) (guard_runtime_zero hGuard)
            (checkTerm_sound hScrut) hBodyTy (checkTerm_sound hBody)
            hScrutVal hOk)
    | .boolTy => subst hTerm; erased_only hOk; finish_ok hOk .boolTy
    | .boolLit b =>
      subst hTerm; simp only [inferTerm] at hOk; finish_ok hOk (.boolLit b)
    | .boolRec motive scrut thenBranch elseBranch =>
      subst hTerm
      unfold inferTerm at hOk
      unpack_bind hOk => mSort, hM
      unpack_guard hOk => hGuard
      unpack_unit hOk => hScrut
      unpack_bind hOk => scrutVal, hScrutVal
      unpack_bind hOk => thenTy, hThenTy
      unpack_unit hOk => hThen
      unpack_bind hOk => elseTy, hElseTy
      unpack_unit hOk => hElse
      exact .boolRec (inferTerm_sound hM) (guard_motive_sort hGuard)
        (checkTerm_sound hScrut) hScrutVal hThenTy
        (checkTerm_sound hThen) hElseTy (checkTerm_sound hElse) hOk
    | .neverTy => subst hTerm; erased_only hOk; finish_ok hOk .neverTy
    | .neverRec motive scrut =>
      subst hTerm
      unfold inferTerm at hOk
      unpack_bind hOk => mSort, hM
      unpack_guard hOk => hGuard
      unpack_unit hOk => hScrut
      unpack_bind hOk => scrutVal, hScrutVal
      exact .neverRec (inferTerm_sound hM) (guard_motive_sort hGuard)
        (checkTerm_sound hScrut) hScrutVal hOk
    | .trapAbort reason capArg =>
      subst hTerm
      unfold inferTerm at hOk
      unpack_guard hOk => hGuard
      obtain ⟨hSt, hCap⟩ := guard_runtime_cap hGuard; subst hSt hCap
      unpack_guard hOk => hCaps
      have hCaps' : 0 < prog.caps.size := by simpa using hCaps
      unpack_unit hOk => hC
      finish_ok hOk (.trapAbort reason hCaps' (checkTerm_sound hC))
    | .ann term ty =>
      subst hTerm
      unfold inferTerm at hOk
      unpack_bind hOk => tySort, hTySort
      cases tySort <;> first
        | (simp at hOk; done)
        | (
          rename_i n
          unpack_guard hOk => hGuard
          unpack_bind hOk => tyVal, hTyEv
          unpack_unit hOk => hTermChk
          finish_ok hOk (.annSpace (inferTerm_sound hTySort)
            (guard_runtime_zero hGuard) hTyEv (checkTerm_sound hTermChk)))
        | (
          unpack_guard hOk => hGuard
          obtain ⟨hSt, hCap⟩ := guard_runtime_cap hGuard; subst hSt hCap
          unpack_bind hOk => tyVal, hTyEv
          unpack_unit hOk => hTermChk
          finish_ok hOk (.annCap (inferTerm_sound hTySort) hTyEv
            (checkTerm_sound hTermChk)))
        | (
          unpack_guard hOk => hSt
          have hEr := guard_stage_erased hSt; subst hEr
          unpack_bind hOk => tyVal, hTyEv
          unpack_unit hOk => hTermChk
          finish_ok hOk (.annProp (inferTerm_sound hTySort) hTyEv
            (checkTerm_sound hTermChk)))
    | .capRef capId =>
      subst hTerm; erased_only hOk
      obtain ⟨hCap, hOk⟩ := dite_ok_err hOk
      finish_ok hOk (.capRef hCap)
    | .pi kind mult dom cod =>
      subst hTerm; erased_only hOk
      unpack_bind hOk => domSort, hDom
      cases domSort <;> first
        | (simp at hOk; done)
        | (
          rename_i n
          unpack_bind hOk => domVal, hDomVal
          unpack_bind hOk => codSort, hCod
          cases kind <;> cases codSort <;> first
            | (simp at hOk; done)
            | finish_ok hOk (.piPure (inferTerm_sound hDom) hDomVal
                (inferTerm_sound hCod))
            | finish_ok hOk (.piPureProp (inferTerm_sound hDom) hDomVal
                (inferTerm_sound hCod))
            | finish_ok hOk (.piCapSpace (inferTerm_sound hDom) hDomVal
                (inferTerm_sound hCod) (Or.inl ⟨_, rfl⟩))
            | finish_ok hOk (.piCapSpace (inferTerm_sound hDom) hDomVal
                (inferTerm_sound hCod) (Or.inr rfl)))
        | (
          unpack_guard hOk => hMult
          have hZ := guard_mult_eq hMult; subst hZ
          unpack_bind hOk => domVal, hDomVal
          unpack_bind hOk => codSort, hCod
          cases kind <;> cases codSort <;> first
            | (simp at hOk; done)
            | finish_ok hOk (.piPropSpace (inferTerm_sound hDom) hDomVal
                (inferTerm_sound hCod))
            | finish_ok hOk (.piPropProp (inferTerm_sound hDom) hDomVal
                (inferTerm_sound hCod))
            | finish_ok hOk (.piPropCap (inferTerm_sound hDom) hDomVal
                (inferTerm_sound hCod) (Or.inl ⟨_, rfl⟩))
            | finish_ok hOk (.piPropCap (inferTerm_sound hDom) hDomVal
                (inferTerm_sound hCod) (Or.inr rfl)))
        | (
          unpack_guard hOk => hGuard
          obtain ⟨rfl, hMult⟩ := guard_cap_param hGuard
          unpack_bind hOk => domVal, hDomVal
          unpack_bind hOk => codSort, hCod
          cases codSort <;> first
            | (simp at hOk; done)
            | finish_ok hOk (.piCapCap hMult (inferTerm_sound hDom) hDomVal
                (inferTerm_sound hCod) (Or.inl ⟨_, rfl⟩))
            | finish_ok hOk (.piCapCap hMult (inferTerm_sound hDom) hDomVal
                (inferTerm_sound hCod) (Or.inr rfl)))
    | .lam _ => subst hTerm; simp [inferTerm] at hOk
    | .app fn arg =>
      subst hTerm
      unfold inferTerm at hOk
      unpack_bind hOk => fnTy, hFn
      cases fnTy <;> first
        | (simp at hOk; done)
        | (
          rename_i kind mult domVal codCl
          unpack_guard hOk => hGuard
          unpack_unit hOk => hArg
          unpack_bind hOk => argVal, hArgVal
          exact .app (inferTerm_sound hFn) (guard_cap_app hGuard)
            (checkTerm_sound hArg) hArgVal hOk)
    | .var ix =>
      subst hTerm; unfold inferTerm at hOk
      cases hEntry : ctx.entries[ix]? with
      | none => simp [hEntry] at hOk
      | some entry =>
        simp only [hEntry] at hOk
        unpack_guard hOk => hMult
        unpack_guard hOk => hCap
        finish_ok hOk (.var hEntry (guard_mult_nonzero_rt hMult)
          (guard_cap_flag hCap))
    | .defRef id =>
      subst hTerm; unfold inferTerm at hOk
      obtain ⟨hGe, hOk⟩ := dite_err_ok hOk
      cases hDef : prog.defs[id]? with
      | none => simp [hDef] at hOk
      | some d =>
        simp only [hDef] at hOk
        unpack_guard hOk => hCap
        unpack_guard hOk => hTypeDef
        exact .defRef (Nat.lt_of_not_ge hGe) hDef
          (fun hk => guard_cap_flag hCap (by rw [hk]; decide))
          (guard_type_def hTypeDef) hOk
    | .letIn mult ty val body =>
      subst hTerm; unfold inferTerm at hOk
      unpack_bind hOk => ctx', hHdr
      exact checkLetHeader_sound hHdr (inferTerm_sound hOk)
    | .intLit v =>
      subst hTerm
      simp only [inferTerm, Except.ok.injEq] at hOk; subst hOk
      exact .intLit v
    | .primBin op ty left right =>
      subst hTerm; unfold inferTerm at hOk
      unpack_unit hOk => hL
      unpack_unit hOk => hR
      cases op <;> simp only [Except.ok.injEq] at hOk <;> subst hOk
      · exact .primWrapping ty (by constructor)
          (checkTerm_sound hL) (checkTerm_sound hR)
      · exact .primWrapping ty (by constructor)
          (checkTerm_sound hL) (checkTerm_sound hR)
      · exact .primWrapping ty (by constructor)
          (checkTerm_sound hL) (checkTerm_sound hR)
      · exact .primCmp ty (by constructor)
          (checkTerm_sound hL) (checkTerm_sound hR)
      · exact .primCmp ty (by constructor)
          (checkTerm_sound hL) (checkTerm_sound hR)
      · exact .primCmp ty (by constructor)
          (checkTerm_sound hL) (checkTerm_sound hR)
      · exact .primCmp ty (by constructor)
          (checkTerm_sound hL) (checkTerm_sound hR)
    | .tupleTy fs =>
      subst hTerm; erased_only hOk
      by_cases hLt : fs.length < 2
      · simp [hLt] at hOk
      · simp only [hLt, ↓reduceIte] at hOk
        have hLen' : 2 ≤ fs.length := Nat.le_of_not_lt hLt
        unpack_unit hOk => hFs
        finish_ok hOk (.tupleTy hLen' (checkTupleFields_sound hFs))
    | .tupleLit _ => subst hTerm; simp [inferTerm] at hOk
    | .tupleProj ix arity tuple =>
      subst hTerm
      unfold inferTerm at hOk
      unpack_bind hOk => tTy, hT
      unpack_bind hOk => bTy, hBase
      cases bTy <;> first
        | (simp at hOk; done)
        | (
          rename_i bo env fields
          unpack_guard hOk => hBounds
          obtain ⟨hLen, hAr, hIx⟩ := guard_tuple_proj_bounds hBounds
          unpack_bind hOk => tVal, hTVal
          unpack_bind hOk => fieldTy, hFieldTy
          exact .tupleProj (inferTerm_sound hT) hBase hLen hAr hIx hTVal
            hFieldTy hOk)
    | .refineTy ty pred =>
      subst hTerm; erased_only hOk
      unpack_bind hOk => tySort, hTy
      cases tySort <;> first
        | (simp at hOk; done)
        | (
          rename_i n
          cases n with
          | succ _ => simp at hOk
          | zero =>
            unpack_bind hOk => tyVal, hTyEv
            unpack_bind hOk => predSort, hPred
            cases predSort <;> first
              | (simp at hOk; done)
              | finish_ok hOk (.refineTy (inferTerm_sound hTy) hTyEv
                  (inferTerm_sound hPred)))
    | .baseOf ty =>
      subst hTerm; erased_only hOk
      unpack_bind hOk => tySort, hTy
      cases tySort <;> first
        | (simp at hOk; done)
        | (
          rename_i n
          cases n with
          | succ _ => simp at hOk
          | zero => finish_ok hOk (.baseOf (inferTerm_sound hTy)))
    | .refineMk _ _ => subst hTerm; simp [inferTerm] at hOk
    | .unrefine term =>
      subst hTerm
      unfold inferTerm at hOk
      unpack_bind hOk => tTy, hT
      unpack_bind hOk => isS0, hS0
      unpack_guard hOk => hIsS0
      rw [guard_bool_true hIsS0] at hS0
      exact .unrefine (inferTerm_sound hT) hS0 hOk
    | .proofOf term =>
      subst hTerm; erased_only hOk
      unpack_bind hOk => tTy, hT
      unpack_bind hOk => isS0, hS0
      unpack_guard hOk => hIsS0
      rw [guard_bool_true hIsS0] at hS0
      unpack_bind hOk => tVal, hTEv
      exact .proofOf (inferTerm_sound hT) hS0 hTEv hOk
    | .liftTy delta ty =>
      subst hTerm; erased_only hOk
      unpack_bind hOk => tySort, hTy
      cases tySort <;> first
        | (simp at hOk; done)
        | finish_ok hOk (.liftTy (inferTerm_sound hTy))
    | .lift _ => subst hTerm; simp [inferTerm] at hOk
    | .lower v =>
      subst hTerm
      unfold inferTerm at hOk
      unpack_bind hOk => vTy, hV
      cases vTy <;> first
        | (simp at hOk; done)
        | finish_ok hOk (.lower (inferTerm_sound hV))
    | .prop => subst hTerm; erased_only hOk; finish_ok hOk .prop
    | .propTrue => subst hTerm; erased_only hOk; finish_ok hOk .propTrue
    | .propAnd left right =>
      subst hTerm; erased_only hOk
      unpack_bind hOk => lSort, hL
      cases lSort <;> first
        | (simp at hOk; done)
        | (
          unpack_bind hOk => lVal, hLEv
          unpack_bind hOk => rSort, hR
          cases rSort <;> first
            | (simp at hOk; done)
            | finish_ok hOk (.propAnd (inferTerm_sound hL) hLEv
                (inferTerm_sound hR)))
    | .predOf ty val =>
      subst hTerm; erased_only hOk
      unpack_bind hOk => tySort, hTy
      cases tySort <;> first
        | (simp at hOk; done)
        | (
          rename_i n
          cases n with
          | succ _ => simp at hOk
          | zero =>
            unpack_bind hOk => tyVal, hTyEv
            unpack_bind hOk => bTy, hBase
            unpack_unit hOk => hVal
            finish_ok hOk (.predOf (inferTerm_sound hTy) hTyEv hBase
              (checkTerm_sound hVal)))
    | .propAndIntro _ _ => subst hTerm; simp [inferTerm] at hOk
    | .propWeaken proof target =>
      subst hTerm; erased_only hOk
      unpack_bind hOk => pTy, hP
      unpack_bind hOk => pIsProp, hIsProp
      unpack_guard hOk => hIsPropT
      rw [guard_bool_true hIsPropT] at hIsProp
      unpack_bind hOk => tSort, hT
      cases tSort <;> first
        | (simp at hOk; done)
        | (
          unpack_bind hOk => tVal, hTEv
          unpack_bind hOk => subOk, hSub
          cases subOk with
          | false => simp at hOk
          | true =>
            finish_ok hOk (.propWeaken (inferTerm_sound hP) hIsProp
              (inferTerm_sound hT) hTEv hSub))
    | .liaProof ty proof target cert =>
      subst hTerm; erased_only hOk
      unpack_bind hOk => pTy, hP
      unpack_bind hOk => pIsProp, hIsProp
      unpack_guard hOk => hIsPropT
      rw [guard_bool_true hIsPropT] at hIsProp
      unpack_bind hOk => tSort, hT
      cases tSort <;> first
        | (simp at hOk; done)
        | (
          unpack_bind hOk => tVal, hTEv
          unpack_bind hOk => liaOk, hLia
          cases liaOk with
          | false => simp at hOk
          | true =>
            finish_ok hOk (.liaProof ty cert (inferTerm_sound hP) hIsProp
              (inferTerm_sound hT) hTEv hLia))
    | .intEqSubst ty motive lhs rhs eqProof body =>
      subst hTerm
      obtain ⟨lhsVal, rhsVal, motiveLhs, rfl, hM, hL, hLEv, hR, hREv, hEq,
        hMLhs, hBody, hRes⟩ := inferTerm_intEqSubst_inv hOk
      exact .intEqSubst ty (inferTerm_sound hM) (checkTerm_sound hL) hLEv
        (checkTerm_sound hR) hREv (checkTerm_sound hEq) hMLhs
        (checkTerm_sound hBody) hRes
    | .isTrue c =>
      subst hTerm; erased_only hOk
      unpack_unit hOk => hC
      finish_ok hOk (.isTrue (checkTerm_sound hC))
    | .trueIntro => subst hTerm; erased_only hOk; finish_ok hOk .trueIntro
    | .falseElim p =>
      subst hTerm; erased_only hOk
      unpack_unit hOk => hP
      finish_ok hOk (.falseElim (checkTerm_sound hP))
    | .divUnchecked op ty l r nz noOv =>
      subst hTerm
      unfold inferTerm at hOk
      unpack_unit hOk => hL
      unpack_unit hOk => hR
      unpack_bind hOk => lVal, hLEv
      unpack_bind hOk => rVal, hREv
      unpack_unit hOk => hNz
      unpack_unit hOk => hNoOv
      finish_ok hOk (.divUnchecked op ty (checkTerm_sound hL)
        (checkTerm_sound hR) hLEv hREv (checkTerm_sound hNz)
        (checkTerm_sound hNoOv))
    | .recCall defId args decProof =>
      subst hTerm
      unfold inferTerm at hOk
      cases hSelf : selfRec with
      | none => rw [hSelf] at hOk; simp at hOk
      | some info =>
        rw [hSelf] at hOk
        dsimp only at hOk
        unpack_guard hOk => hDefId
        have hIdEq : defId = info.defId := by
          simpa [bne_iff_ne, ne_eq] using hDefId
        unpack_bind hOk => argEnv, hArgs
        unpack_bind hOk => nextMeasureVal, hNext
        unpack_unit hOk => hDec
        exact .recCall rfl hIdEq (checkRecArgs_sound hArgs) hNext
          (checkTerm_sound hDec) hOk
  termination_by (termSize t, (0 : Nat))
  decreasing_by
    all_goals
      (try subst hTerm)
      (try dsimp only [termSize, termListSize])
      (try clear hOk)
      first
        | exact Prod.Lex.right _ (by omega)
        | exact Prod.Lex.left _ _ (by omega)

  private theorem checkTupleFields_sound {fuel : Nat} {prog : CProgram}
      {bound : Nat} {selfRec : Option SelfRecInfo} {ctx : CheckCtx}
      {fs : List Term}
      (hOk : checkTupleFields fuel prog bound selfRec ctx fs = .ok ()) :
      WellTypedTupleFields fuel prog bound selfRec ctx fs := by
    match fs with
    | [] => exact .nil
    | f :: rest =>
      have _hF : 0 < termSize f := termSize_pos f
      unfold checkTupleFields at hOk
      unpack_bind hOk => fSort, hF
      cases fSort <;> first
        | (simp at hOk; done)
        | (
          rename_i n
          cases n with
          | succ _ => simp at hOk
          | zero =>
            unpack_bind hOk => fVal, hFEv
            unpack_bind hOk => baseF, hBase
            exact .cons (inferTerm_sound hF) hFEv hBase
              (checkTupleFields_sound hOk))
  termination_by (termListSize fs, (3 : Nat))
  decreasing_by
    all_goals
      (try clear hOk)
      (try dsimp only [termSize, termListSize])
      first
        | exact Prod.Lex.left _ _ (by omega)
        | exact Prod.Lex.right _ (by omega)
        | (cases hRest : termListSize rest with
          | zero => exact Prod.Lex.right _ (by omega)
          | succ _ => exact Prod.Lex.left _ _ (by omega))

  private theorem checkTupleElems_sound {fuel : Nat} {prog : CProgram}
      {bound : Nat} {selfRec : Option SelfRecInfo} {stage : CheckStage}
      {allowCap : Bool} {ctx : CheckCtx}
      {env : List Val} {fields es : List Term} {elemVals : List Val}
      (hOk : checkTupleElems fuel prog bound selfRec stage allowCap ctx env
        fields es = .ok elemVals) :
      WellTypedTupleElems fuel prog bound selfRec stage allowCap ctx env
        fields es elemVals := by
    match fields, es with
    | [], [] =>
      simp only [checkTupleElems, Except.ok.injEq] at hOk
      subst hOk; exact .nil
    | [], _ :: _ | _ :: _, [] => simp [checkTupleElems] at hOk
    | f :: fRest, e :: eRest =>
      have _hE : 0 < termSize e := termSize_pos e
      unfold checkTupleElems at hOk
      unpack_bind hOk => fTy, hFTy
      unpack_bind hOk => baseF, hBase
      unpack_unit hOk => hE
      unpack_bind hOk => eVal, hEEv
      unpack_bind hOk => restVals, hRest
      finish_ok hOk (.cons hFTy hBase (checkTerm_sound hE) hEEv
        (checkTupleElems_sound hRest))
  termination_by (termListSize es, (3 : Nat))
  decreasing_by
    all_goals
      (try clear hOk)
      (try dsimp only [termSize, termListSize])
      first
        | exact Prod.Lex.left _ _ (by omega)
        | exact Prod.Lex.right _ (by omega)
        | (cases hRest : termListSize eRest with
          | zero => exact Prod.Lex.right _ (by omega)
          | succ _ => exact Prod.Lex.left _ _ (by omega))

  private theorem checkRecArgs_sound {fuel : Nat} {prog : CProgram}
      {bound : Nat} {selfRec : Option SelfRecInfo} {stage : CheckStage}
      {ctx : CheckCtx} {argEnv outEnv : List Val} {params : List CParam}
      {args : List Term}
      (hOk : checkRecArgs fuel prog bound selfRec stage ctx argEnv params args =
        .ok outEnv) :
      WellTypedRecArgs fuel prog bound selfRec stage ctx argEnv params args
        outEnv := by
    match params, args with
    | [], [] =>
      simp only [checkRecArgs, Except.ok.injEq] at hOk
      subst hOk; exact .nil
    | [], _ :: _ | _ :: _, [] => simp [checkRecArgs] at hOk
    | p :: ps, a :: as =>
      have _hA : 0 < termSize a := termSize_pos a
      unfold checkRecArgs at hOk
      unpack_bind hOk => pTy, hPTy
      unpack_unit hOk => hA
      unpack_bind hOk => argVal, hAEv
      exact .cons hPTy (checkTerm_sound hA) hAEv (checkRecArgs_sound hOk)
  termination_by (termListSize args, (3 : Nat))
  decreasing_by
    all_goals
      (try clear hOk)
      (try dsimp only [termSize, termListSize])
      first
        | exact Prod.Lex.left _ _ (by omega)
        | exact Prod.Lex.right _ (by omega)
        | (cases hRest : termListSize as with
          | zero => exact Prod.Lex.right _ (by omega)
          | succ _ => exact Prod.Lex.left _ _ (by omega))

  private theorem checkLetHeader_sound {fuel : Nat} {prog : CProgram}
      {bound : Nat} {selfRec : Option SelfRecInfo} {stage : CheckStage}
      {allowCap : Bool} {ctx ctx' : CheckCtx} {mult : Mult}
      {ty val body : Term} {bodyTy : Val}
      (hOk : checkLetHeader fuel prog bound selfRec stage allowCap ctx
        mult ty val = .ok ctx')
      (hBody : HasType fuel prog bound selfRec stage allowCap ctx' body
        bodyTy) :
      HasType fuel prog bound selfRec stage allowCap ctx
        (.letIn mult ty val body) bodyTy := by
    have _hTyPos : 0 < termSize ty := termSize_pos ty
    have _hValPos : 0 < termSize val := termSize_pos val
    unfold checkLetHeader at hOk
    unpack_bind hOk => tySort, hTy
    cases tySort <;> first
      | (simp at hOk; done)
      | (
        rename_i n
        unpack_guard hOk => hGuard
        unpack_bind hOk => tyVal, hTyEv
        unpack_unit hOk => hVal
        unpack_bind hOk => valSem, hValEv
        simp only [Except.ok.injEq] at hOk; subst hOk
        exact .letSpace (inferTerm_sound hTy) (guard_mult_nonzero_let hGuard)
          hTyEv (checkTerm_sound hVal) hValEv hBody)
      | (
        unpack_guard hOk => hGuard
        obtain ⟨hSt, hCap, hMult⟩ := guard_runtime_cap_let hGuard
        subst hSt hCap
        unpack_bind hOk => tyVal, hTyEv
        unpack_unit hOk => hVal
        unpack_bind hOk => valSem, hValEv
        simp only [Except.ok.injEq] at hOk; subst hOk
        exact .letCap hMult (inferTerm_sound hTy) hTyEv
          (checkTerm_sound hVal) hValEv hBody)
      | (
        unpack_guard hOk => hMult
        have hZ := guard_mult_eq hMult; subst hZ
        unpack_bind hOk => tyVal, hTyEv
        unpack_unit hOk => hVal
        unpack_bind hOk => valSem, hValEv
        simp only [Except.ok.injEq] at hOk; subst hOk
        exact .letProp (inferTerm_sound hTy) hTyEv
          (checkTerm_sound hVal) hValEv hBody)
  termination_by (termSize ty + termSize val, (2 : Nat))
  decreasing_by
    all_goals
      first
        | exact Prod.Lex.right _ (by omega)
        | exact Prod.Lex.left _ _ (by omega)

  /-- Soundness of bidirectional type checking against `HasType`. -/
  public theorem checkTerm_sound {fuel : Nat} {prog : CProgram}
      {bound : Nat} {selfRec : Option SelfRecInfo} {stage : CheckStage}
      {allowCap : Bool} {ctx : CheckCtx} {t : Term} {expected : Val}
      (hOk : checkTerm fuel prog bound selfRec stage allowCap ctx t expected =
        .ok ()) :
      HasType fuel prog bound selfRec stage allowCap ctx t expected := by
    by_cases hLam : ∃ body, t = .lam body
    · obtain ⟨body, hEq⟩ := hLam
      have _hBodySz : termSize body < termSize t := by
        rw [hEq]; dsimp [termSize]; omega
      subst hEq
      unfold checkTerm at hOk; dsimp only at hOk
      cases expected <;> first
        | (simp at hOk; done)
        | (
          rename_i kind mult domVal codCl
          unpack_guard hOk => hGuard
          unpack_bind hOk => codTy, hCodTy
          exact .lam (guard_cap_use hGuard) hCodTy (checkTerm_sound hOk))
    · by_cases hLet : ∃ m ty val body, t = .letIn m ty val body
      · obtain ⟨mult, ty, val, body, hEq⟩ := hLet
        have _hHdrSz : termSize ty + termSize val < termSize t := by
          rw [hEq]; dsimp [termSize]; omega
        have _hBodySz : termSize body < termSize t := by
          rw [hEq]; dsimp [termSize]; omega
        subst hEq
        unfold checkTerm at hOk
        unpack_bind hOk => ctx', hHdr
        exact checkLetHeader_sound hHdr (checkTerm_sound hOk)
      · by_cases hTuple : ∃ es, t = .tupleLit es
        · obtain ⟨es, hEq⟩ := hTuple
          have _hEs : termListSize es < termSize t := by
            rw [hEq]; dsimp [termSize]; omega
          subst hEq
          unfold checkTerm at hOk
          by_cases hLt : es.length < 2
          · simp [hLt] at hOk
          · simp only [hLt, ↓reduceIte] at hOk
            have hLen' : 2 ≤ es.length := Nat.le_of_not_lt hLt
            unpack_bind hOk => isS0, hS0
            unpack_guard hOk => hIsS0
            rw [guard_bool_true hIsS0] at hS0
            unpack_bind hOk => bExp, hBase
            cases bExp <;> first
              | (simp at hOk; done)
              | (
                rename_i bo env fields
                unpack_guard hOk => hAr
                have hAr' : fields.length = es.length := by
                  simp only [bne_eq_false_iff_eq] at hAr; exact hAr
                unpack_bind hOk => elemVals, hElems
                unpack_bind hOk => predTarget, hPred
                unpack_bind hOk => subOk, hSub
                cases subOk with
                | false => simp at hOk
                | true =>
                  exact .tupleLit hLen' hS0 hBase hAr'
                    (checkTupleElems_sound hElems) hPred hSub)
        · by_cases hRef : ∃ val proof, t = .refineMk val proof
          · obtain ⟨val, proof, hEq⟩ := hRef
            have _hVSz : termSize val < termSize t := by
              rw [hEq]; dsimp [termSize]; omega
            have _hPSz : termSize proof < termSize t := by
              rw [hEq]; dsimp [termSize]; omega
            subst hEq
            unfold checkTerm at hOk
            unpack_bind hOk => isS0, hS0
            unpack_guard hOk => hIsS0
            rw [guard_bool_true hIsS0] at hS0
            unpack_bind hOk => baseExp, hBase
            unpack_unit hOk => hVal
            unpack_bind hOk => vVal, hVEv
            unpack_bind hOk => predExp, hPred
            exact .refineMk hS0 hBase (checkTerm_sound hVal) hVEv hPred
              (checkTerm_sound hOk)
          · by_cases hAnd : ∃ l r, t = .propAndIntro l r
            · obtain ⟨l, r, hEq⟩ := hAnd
              have _hLSz : termSize l < termSize t := by
                rw [hEq]; dsimp [termSize]; omega
              have _hRSz : termSize r < termSize t := by
                rw [hEq]; dsimp [termSize]; omega
              subst hEq
              unfold checkTerm at hOk
              unpack_guard hOk => hSt
              have hEr := guard_stage_erased hSt; subst hEr
              cases expected <;> first
                | (simp at hOk; done)
                | (
                  rename_i p qCl
                  unpack_unit hOk => hL
                  unpack_bind hOk => lVal, hLEv
                  unpack_bind hOk => qTy, hQTy
                  exact .propAndIntro (checkTerm_sound hL) hLEv hQTy
                    (checkTerm_sound hOk))
            · by_cases hLift : ∃ v, t = .lift v
              · obtain ⟨v, hEq⟩ := hLift
                have _hVSz : termSize v < termSize t := by
                  rw [hEq]; dsimp [termSize]; omega
                subst hEq
                unfold checkTerm at hOk
                cases expected <;> first
                  | (simp at hOk; done)
                  | exact .lift (checkTerm_sound hOk)
              · rw [checkTerm_other_eq (fun b h => hLam ⟨b, h⟩)
                  (fun m ty v b h => hLet ⟨m, ty, v, b, h⟩)
                  (fun es h => hTuple ⟨es, h⟩)
                  (fun v p h => hRef ⟨v, p, h⟩)
                  (fun l r h => hAnd ⟨l, r, h⟩)
                  (fun v h => hLift ⟨v, h⟩)] at hOk
                unpack_bind hOk => actual, hInf
                unpack_bind hOk => isEq, hConv
                cases isEq with
                | false => simp at hOk
                | true => exact .conv (inferTerm_sound hInf) hConv
  termination_by (termSize t, (1 : Nat))
  decreasing_by
    all_goals
      (try clear hOk)
      (try dsimp only [termSize, termListSize])
      first
        | exact Prod.Lex.right _ (by omega)
        | exact Prod.Lex.left _ _ (by omega)
end

/-- Soundness of parameter telescope checking. -/
public theorem checkParams_sound {fuel : Nat} {prog : CProgram}
    {bound : Nat} {kind : PiKind} {ctx ctxOut : CheckCtx}
    {ps : List CParam}
    (hOk : checkParams fuel prog bound kind ctx ps = .ok ctxOut) :
    WellTypedParams fuel prog bound kind ctx ps ctxOut := by
  induction ps generalizing ctx with
  | nil =>
    simp only [checkParams, Except.ok.injEq] at hOk; subst hOk
    exact .nil ctx
  | cons p ps ih =>
    unfold checkParams at hOk
    unpack_bind hOk => sort, hSort
    cases sort with
    | space n =>
      unpack_guard hOk => hGuard
      have hMult : p.mult ≠ .zero → n = 0 := fun hm =>
        guard_mult_nonzero_let (stage := .runtime) hGuard rfl hm
      unpack_bind hOk => tyVal, hEv
      exact .consSpace (inferTerm_sound hSort) hMult hEv (ih hOk)
    | cap =>
      unpack_guard hOk => hGuard
      obtain ⟨hKind, hMult⟩ := guard_cap_param hGuard
      unpack_bind hOk => tyVal, hEv
      exact .consCap hKind hMult (inferTerm_sound hSort) hEv (ih hOk)
    | prop =>
      unpack_guard hOk => hMult
      have hZ := guard_mult_eq hMult
      unpack_bind hOk => tyVal, hEv
      exact .consProp hZ (inferTerm_sound hSort) hEv (ih hOk)
    | _ => simp at hOk

/-- Soundness of top-level definition checking. -/
public theorem checkDef_sound {fuel : Nat} {prog : CProgram}
    {fid : Nat} {d : CDef}
    (hOk : checkDef fuel prog fid d = .ok ()) :
    WellTypedDef fuel prog fid d := by
  unfold checkDef at hOk
  unpack_guard hOk => hUnfCap
  have hUnfPure : d.unfold = true → d.piKind = .pure := by
    intro hUnf
    cases hk : d.piKind <;> simp [hUnf, hk, BEq.beq] at hUnfCap ⊢
  unpack_guard hOk => hDecGuard
  have hDecCond : ∀ mTy mTerm, d.decreases = some (mTy, mTerm) →
      d.piKind = .pure ∧ d.unfold = false ∧ fid ≠ prog.mainId ∧
        (d.retTy == .space 0) = false := by
    intro mTy mTerm hDec
    rw [hDec] at hDecGuard
    simp only [Option.isSome_some, Bool.true_and,
      Bool.or_eq_false_iff] at hDecGuard
    have hP : d.piKind = .pure := by
      cases hk : d.piKind <;> simp [hk, bne, BEq.beq] at hDecGuard ⊢
    have hNM : fid ≠ prog.mainId := by
      intro hEq; subst hEq; simp at hDecGuard
    exact ⟨hP, hDecGuard.1.1.2, hNM, hDecGuard.2⟩
  unpack_bind hOk => ctx, hParams
  cases hRetTy : (d.retTy == .space 0) with
  | true =>
    simp only [hRetTy, ↓reduceIte] at hOk
    unpack_guard hOk => hPure
    have hPure' : d.piKind = .pure := by
      cases hk : d.piKind <;> simp [hk, bne, BEq.beq] at hPure ⊢
    unpack_guard hOk => hNotMain
    have hNotMain' : fid ≠ prog.mainId := by
      intro hEq; subst hEq; simp at hNotMain
    unpack_guard hOk => hParamsZ
    have hParamsZ' : ∀ p ∈ d.params, p.mult = .zero := by
      intro p hp
      have hAny : d.params.any (fun p => p.mult != .zero) = false := hParamsZ
      have := List.any_eq_false.mp hAny p hp
      cases hm : p.mult <;> simp [hm, bne, BEq.beq] at this ⊢
    have hDecNone : d.decreases = none := by
      cases hDec : d.decreases with
      | none => rfl
      | some p =>
        have hFalse := (hDecCond p.1 p.2 hDec).2.2.2
        rw [hRetTy] at hFalse; cases hFalse
    rw [hPure'] at hParams
    exact
      { unfold_pure := hUnfPure
        body_typed := Or.inl ⟨hRetTy, hPure', hNotMain', hDecNone, hParamsZ',
          ctx, checkParams_sound hParams, checkTerm_sound hOk⟩ }
  | false =>
    simp only [hRetTy, Bool.false_eq_true, ↓reduceIte] at hOk
    unpack_bind hOk => retSort, hRetSort
    cases retSort <;> first
      | (simp at hOk; done)
      | (
        rename_i n
        cases n with
        | succ _ => simp at hOk
        | zero =>
          unpack_bind hOk => retVal, hRetEv
          have hBodyHelper :
              (((do
                  let selfRec ← match d.decreases with
                    | none => Except.ok none
                    | some (mTy, mTerm) =>
                      if mTy.signed then
                        let msg :=
                          "decreases measure must have unsigned integer type"
                        Except.error (CoreError.typeError msg)
                      else do
                        checkTerm fuel prog fid none .erased false ctx mTerm
                          (.intTy mTy)
                        let curMeasureVal ← eval fuel prog ctx.env mTerm
                        Except.ok (some {
                          defId := fid
                          params := d.params
                          retTy := d.retTy
                          measureTy := mTy
                          measureTerm := mTerm
                          curMeasureVal := curMeasureVal
                        })
                  checkTerm fuel prog fid selfRec .runtime
                    (d.piKind == PiKind.cap) ctx d.body retVal) :
                Except CoreError Unit) = .ok ()) →
                ∃ selfRec, WellTypedSelfRec fuel prog fid d ctx selfRec ∧
                  HasType fuel prog fid selfRec .runtime (d.piKind == .cap)
                    ctx d.body retVal := by
            intro hSub
            cases hD : d.decreases with
            | none =>
              rw [hD] at hSub
              dsimp only at hSub
              simp only [Bind.bind, Except.bind] at hSub
              exact ⟨none, Or.inl ⟨hD, rfl⟩, checkTerm_sound hSub⟩
            | some p =>
              rcases p with ⟨mTy, mTerm⟩
              rw [hD] at hSub
              dsimp only at hSub
              simp only [Bind.bind, Except.bind] at hSub
              unpack_guard hSub => hSigned
              have hUnsigned : mTy.signed = false := hSigned
              unpack_unit hSub => hMTerm
              unpack_bind hSub => curM, hMEv
              obtain ⟨hPure', hUnf', hNotMain', _⟩ := hDecCond mTy mTerm hD
              exact ⟨some {
                defId := fid
                params := d.params
                retTy := d.retTy
                measureTy := mTy
                measureTerm := mTerm
                curMeasureVal := curM
              }, Or.inr ⟨mTy, mTerm, curM, hD, hPure', hUnf', hNotMain',
                hUnsigned, checkTerm_sound hMTerm, hMEv, rfl⟩,
                checkTerm_sound hSub⟩
          by_cases hMain : fid = prog.mainId
          · simp only [beq_iff_eq.mpr hMain, ↓reduceIte] at hOk
            unpack_bind hOk => baseRet, hBaseRet
            cases hBase : baseRet with
            | intTy ty =>
              rw [hBase] at hBaseRet
              simp only [hBase] at hOk
              obtain ⟨selfRec, hSelfRec, hBody⟩ := hBodyHelper hOk
              exact
                { unfold_pure := hUnfPure
                  body_typed := Or.inr ⟨hRetTy, ctx, retVal, selfRec,
                    checkParams_sound hParams, inferTerm_sound hRetSort, hRetEv,
                    fun _ => ⟨ty, hBaseRet⟩, hSelfRec, hBody⟩ }
            | _ =>
              simp [hBase, Bind.bind, Except.bind] at hOk
          · simp only [beq_false_of_ne hMain, Bool.false_eq_true,
              ↓reduceIte] at hOk
            obtain ⟨selfRec, hSelfRec, hBody⟩ := hBodyHelper hOk
            exact
              { unfold_pure := hUnfPure
                body_typed := Or.inr ⟨hRetTy, ctx, retVal, selfRec,
                  checkParams_sound hParams, inferTerm_sound hRetSort, hRetEv,
                  fun hEq => absurd hEq hMain,
                  hSelfRec, hBody⟩ })

private theorem checkDefsAux_sound {fuel : Nat} {prog : CProgram} :
    ∀ (n idx : Nat),
      prog.defs.size - idx = n →
      checkDefsAux fuel prog idx = .ok () →
      ∀ (fid : Nat), idx ≤ fid → (hHi : fid < prog.defs.size) →
        WellTypedDef fuel prog fid prog.defs[fid] := by
  intro n
  induction n with
  | zero => intro idx hN _ fid hLo hHi; omega
  | succ n ih =>
    intro idx hN hOk fid hLo hHi
    have hLt : idx < prog.defs.size := by omega
    unfold checkDefsAux at hOk
    simp only [hLt, ↓reduceDIte] at hOk
    unpack_unit hOk => hDef
    by_cases hEq : fid = idx
    · subst hEq; exact checkDef_sound hDef
    · exact ih (idx + 1) (by omega) hOk fid (by omega) hHi

/-- Soundness of whole-program checking against `WellTypedProgram`. -/
public theorem checkProgram_sound {fuel : Nat} {prog : CProgram}
    (hOk : checkProgram fuel prog = .ok ()) :
    WellTypedProgram fuel prog := by
  unfold checkProgram at hOk
  cases hMain : prog.defs[prog.mainId]? with
  | none => simp [hMain] at hOk
  | some mainDef =>
    simp only [hMain] at hOk
    have hMainLt : prog.mainId < prog.defs.size :=
      Nat.lt_of_not_ge fun hGe => by simp [Array.getElem?_eq_none hGe] at hMain
    have hMainEq : prog.defs[prog.mainId] = mainDef :=
      Option.some.inj (by rw [← Array.getElem?_eq_getElem hMainLt, hMain])
    unpack_bind hOk => mainMask, hMask
    unpack_guard hOk => hAnyFalse
    unpack_guard hOk => hZeroFalse
    exact
      { main_lt := hMainLt
        main_mask := ⟨mainMask, hMainEq ▸ hMask, hAnyFalse⟩
        main_no_zero := hMainEq ▸ hZeroFalse
        defs_wt := fun fid hFid =>
          checkDefsAux_sound prog.defs.size 0 rfl hOk fid
            (Nat.zero_le _) hFid }

private theorem hasType_pure_aux {fuel : Nat} {prog : CProgram} {bound : Nat}
    {selfRec : Option SelfRecInfo} {stage : CheckStage} {allowCap : Bool}
    {ctx : CheckCtx} {t : Term} {ty : Val}
    (h : HasType fuel prog bound selfRec stage allowCap ctx t ty)
    (hPure : allowCap = false) : CoreNoCapTerm t := by
  revert hPure
  induction h using HasType.rec
      (motive_2 := fun _ fs _ => ∀ f ∈ fs, CoreNoCapTerm f)
      (motive_3 := fun _ allowCap _ _ _ es _ _ =>
        allowCap = false → ∀ e ∈ es, CoreNoCapTerm e)
      (motive_4 := fun _ _ _ _ args _ _ => ∀ a ∈ args, CoreNoCapTerm a) with
  | trapAbort _ _ _ | annCap _ _ _ | letCap _ _ _ _ _ _ =>
    intro hPure; cases hPure
  | unitRec _ _ _ _ _ _ _ ihM ihS ihB =>
    intro hPure
    exact .unitRec (ihM rfl) (ihS hPure) (ihB hPure)
  | boolRec _ _ _ _ _ _ _ _ _ ihM ihS ihT ihE =>
    intro hPure
    exact .boolRec (ihM rfl) (ihS hPure) (ihT hPure) (ihE hPure)
  | neverRec _ _ _ _ _ ihM ihS =>
    intro hPure
    exact .neverRec (ihM rfl) (ihS hPure)
  | annSpace _ _ _ _ ihTy ihTm =>
    intro hPure
    exact .ann (ihTm hPure) (ihTy rfl)
  | annProp _ _ _ ihTy ihTm =>
    intro _
    exact .ann (ihTm rfl) (ihTy rfl)
  | piPure _ _ _ ihD ihC | piPureProp _ _ _ ihD ihC
  | piCapSpace _ _ _ _ ihD ihC | piPropSpace _ _ _ ihD ihC
  | piPropProp _ _ _ ihD ihC | piPropCap _ _ _ _ ihD ihC
  | piCapCap _ _ _ _ _ ihD ihC =>
    intro _
    exact .pi (ihD rfl) (ihC rfl)
  | lam _ _ _ ihBody =>
    intro hPure
    refine .lam (ihBody ?_); split <;> simp [hPure]
  | app _ _ _ _ _ ihFn ihArg =>
    intro hPure
    refine .app (ihFn hPure) (ihArg ?_); split <;> simp [hPure]
  | letSpace _ _ _ _ _ _ ihTy ihVal ihBody =>
    intro hPure
    refine .letIn (ihTy rfl) (ihVal ?_) (ihBody hPure); split <;> simp [hPure]
  | letProp _ _ _ _ _ ihTy ihVal ihBody =>
    intro hPure
    exact .letIn (ihTy rfl) (ihVal rfl) (ihBody hPure)
  | primWrapping ty hOp _ _ ihL ihR =>
    intro hPure
    cases hOp
    · exact .primBin .wrappingAdd ty (ihL hPure) (ihR hPure)
    · exact .primBin .wrappingSub ty (ihL hPure) (ihR hPure)
    · exact .primBin .wrappingMul ty (ihL hPure) (ihR hPure)
  | primCmp ty hOp _ _ ihL ihR =>
    intro hPure
    cases hOp
    · exact .primBin .eq ty (ihL hPure) (ihR hPure)
    · exact .primBin .ne ty (ihL hPure) (ihR hPure)
    · exact .primBin .lt ty (ihL hPure) (ihR hPure)
    · exact .primBin .le ty (ihL hPure) (ihR hPure)
  | tupleTy _ _ ihFs =>
    intro _; exact .tupleTy ihFs
  | tupleLit _ _ _ _ _ _ _ ihEs =>
    intro hPure; exact .tupleLit (ihEs hPure)
  | tupleProj _ _ _ _ _ _ _ _ ihT =>
    intro hPure; exact .tupleProj _ _ (ihT hPure)
  | refineTy _ _ _ ihTy ihPred =>
    intro _; exact .refineTy (ihTy rfl) (ihPred rfl)
  | baseOf _ ihTy => intro _; exact .baseOf (ihTy rfl)
  | refineMk _ _ _ _ _ _ ihV ihP =>
    intro hPure; exact .refineMk (ihV hPure) (ihP rfl)
  | unrefine _ _ _ ihT => intro hPure; exact .unrefine (ihT hPure)
  | proofOf _ _ _ _ ihT => intro _; exact .proofOf (ihT rfl)
  | liftTy _ ihTy => intro _; exact .liftTy _ (ihTy rfl)
  | lift _ ihV => intro hPure; exact .lift (ihV hPure)
  | lower _ ihV => intro hPure; exact .lower (ihV hPure)
  | propAnd _ _ _ ihL ihR =>
    intro _; exact .propAnd (ihL rfl) (ihR rfl)
  | predOf _ _ _ _ ihTy ihV =>
    intro _; exact .predOf (ihTy rfl) (ihV rfl)
  | propAndIntro _ _ _ _ ihL ihR =>
    intro _; exact .propAndIntro (ihL rfl) (ihR rfl)
  | propWeaken _ _ _ _ _ ihP ihT =>
    intro _; exact .propWeaken (ihP rfl) (ihT rfl)
  | liaProof ty cert _ _ _ _ _ ihP ihT =>
    intro _; exact .liaProof ty cert (ihP rfl) (ihT rfl)
  | intEqSubst ty _ _ _ _ _ _ _ _ _ ihM ihL ihR ihEq ihB =>
    intro _
    exact .intEqSubst ty (ihM rfl) (ihL rfl) (ihR rfl) (ihEq rfl) (ihB rfl)
  | isTrue _ ihC => intro _; exact .isTrue (ihC rfl)
  | falseElim _ ihP => intro _; exact .falseElim (ihP rfl)
  | divUnchecked op ty _ _ _ _ _ _ ihL ihR ihNz ihNoOv =>
    intro hPure
    exact .divUnchecked op ty (ihL hPure) (ihR hPure) (ihNz rfl) (ihNoOv rfl)
  | recCall _ _ _ _ _ _ ihArgs ihDec =>
    intro _
    exact .recCall _ ihArgs (ihDec rfl)
  | conv _ _ ihT => intro hPure; exact ihT hPure
  | space lvl => intro _; exact .space lvl
  | intTy ty => intro _; exact .intTy ty
  | unitTy => intro _; exact .unitTy
  | unitLit => intro _; exact .unitLit
  | boolTy => intro _; exact .boolTy
  | boolLit b => intro _; exact .boolLit b
  | neverTy => intro _; exact .neverTy
  | capRef _ => intro _; exact .capRef _
  | var _ _ _ => intro _; exact .var _
  | defRef _ _ _ _ _ => intro _; exact .defRef _
  | intLit v => intro _; exact .intLit v
  | prop => intro _; exact .prop
  | propTrue => intro _; exact .propTrue
  | trueIntro => intro _; exact .trueIntro
  | _ =>
    repeat intro
    first
      | (have hNil : _ ∈ ([] : List Term) := ‹_›; simp at hNil)
      | (
        rcases List.mem_cons.mp ‹_ ∈ _ :: _› with rfl | hMem
        · first
            | exact ‹_ → CoreNoCapTerm _› rfl
            | exact ‹_ → CoreNoCapTerm _› ‹_ = false›
            | exact ‹CoreNoCapTerm _›
        · first
            | exact ‹∀ f ∈ _, CoreNoCapTerm f› _ hMem
            | exact ‹_ → ∀ e ∈ _, CoreNoCapTerm e› ‹_ = false› _ hMem
            | exact ‹_ → ∀ e ∈ _, CoreNoCapTerm e› rfl _ hMem
            | exact ‹∀ a ∈ _, CoreNoCapTerm a› _ hMem)

/-- Terms typed without capability permission avoid capability ops. -/
public theorem hasType_pure_is_coreNoCapTerm {fuel : Nat} {prog : CProgram}
    {bound : Nat} {selfRec : Option SelfRecInfo} {stage : CheckStage}
    {ctx : CheckCtx} {t : Term} {ty : Val}
    (h : HasType fuel prog bound selfRec stage false ctx t ty) :
    CoreNoCapTerm t :=
  hasType_pure_aux h rfl

/-- Unfoldable well-typed definitions are pure and avoid capability ops. -/
public theorem wellTyped_unfold_def_pure {fuel : Nat} {prog : CProgram}
    {fid : Nat} {d : CDef}
    (hDef : WellTypedDef fuel prog fid d)
    (hUnf : d.unfold = true) :
    d.piKind = .pure ∧ CoreNoCapTerm d.body := by
  have hPureKind : d.piKind = .pure := hDef.unfold_pure hUnf
  rcases hDef.body_typed with
    ⟨_, _, _, _, _, _, _, hBody⟩ | ⟨_, _, _, _, _, _, _, _, _, hBody⟩
  · exact ⟨hPureKind, hasType_pure_is_coreNoCapTerm hBody⟩
  · rw [hPureKind] at hBody
    have hFalse : (PiKind.pure == PiKind.cap) = false := by decide
    rw [hFalse] at hBody
    exact ⟨hPureKind, hasType_pure_is_coreNoCapTerm hBody⟩

/-- Well-typed programs whose definitions are all `.pure` and contain no
    `.divUnchecked` satisfy `CorePure`. -/
public theorem wellTyped_pure_program_corePure {fuel : Nat} {prog : CProgram}
    (hWT : WellTypedProgram fuel prog)
    (hPure : ∀ (fid : Nat) (h : fid < prog.defs.size),
      (prog.defs[fid]).piKind = .pure)
    (hNoDiv : ∀ (fid : Nat) (h : fid < prog.defs.size),
      noDivUnchecked (prog.defs[fid]).body = true) :
    CorePure prog := by
  refine ⟨fun fid hFid => ?_⟩
  have hDef := hWT.defs_wt fid hFid
  rcases hDef.body_typed with
    ⟨_, _, _, _, _, _, _, hBody⟩ | ⟨_, _, _, _, _, _, _, _, _, hBody⟩
  · exact coreNoCapTerm_noDivUnchecked_is_corePureTerm
      (hasType_pure_is_coreNoCapTerm hBody) (hNoDiv fid hFid)
  · rw [hPure fid hFid] at hBody
    have hFalse : (PiKind.pure == PiKind.cap) = false := by decide
    rw [hFalse] at hBody
    exact coreNoCapTerm_noDivUnchecked_is_corePureTerm
      (hasType_pure_is_coreNoCapTerm hBody) (hNoDiv fid hFid)

/-- End-to-end trap freedom for checked pure Core TT programs without
    `.divUnchecked`. -/
public theorem checkProgram_pure_trap_freedom {fuel : Nat} {prog : CProgram}
    {rProg : Fun.Runtime.RProgram}
    (hCheck : checkProgram fuel prog = .ok ())
    (hPure : ∀ (fid : Nat) (h : fid < prog.defs.size),
      (prog.defs[fid]).piKind = .pure)
    (hNoDiv : ∀ (fid : Nat) (h : fid < prog.defs.size),
      noDivUnchecked (prog.defs[fid]).body = true)
    (hErase : eraseProgram prog = .ok rProg) :
    ∀ t : Fun.Runtime.Trap,
      ¬ Proof.Runtime.Steps rProg
        (Proof.Runtime.initState rProg (eraseProgram_main_lt hErase))
        (Proof.Runtime.finalState (.error t)) :=
  eraseProgram_pure_trap_freedom
    (wellTyped_pure_program_corePure (checkProgram_sound hCheck) hPure hNoDiv)
    hErase

/-- Fuel monotonicity for declarative Core TT typing. -/
public theorem hasType_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {bound : Nat} {selfRec : Option SelfRecInfo} {stage : CheckStage}
    {allowCap : Bool} {ctx : CheckCtx} {t : Term} {ty : Val}
    (hle : f1 ≤ f2)
    (h : HasType f1 prog bound selfRec stage allowCap ctx t ty) :
    HasType f2 prog bound selfRec stage allowCap ctx t ty := by
  induction h using HasType.rec
      (motive_2 := fun ctx fs _ =>
        WellTypedTupleFields f2 prog bound selfRec ctx fs)
      (motive_3 := fun stage allowCap ctx env fs es vs _ =>
        WellTypedTupleElems f2 prog bound selfRec stage allowCap ctx env fs es
          vs)
      (motive_4 := fun stage ctx argEnv ps args outEnv _ =>
        WellTypedRecArgs f2 prog bound selfRec stage ctx argEnv ps args
          outEnv) with
  | space lvl => exact .space lvl
  | intTy ty => exact .intTy ty
  | unitTy => exact .unitTy
  | unitLit => exact .unitLit
  | unitRec _ hN _ hB _ hScEv hResEv ihM ihS ihB =>
    exact .unitRec ihM hN ihS (eval_fuel_mono hle hB) ihB
      (eval_fuel_mono hle hScEv) (eval_fuel_mono hle hResEv)
  | boolTy => exact .boolTy
  | boolLit b => exact .boolLit b
  | boolRec _ hV _ hSEv hTEv _ hEEv _ hREv ihM ihS ihT ihE =>
    exact .boolRec ihM hV ihS (eval_fuel_mono hle hSEv)
      (eval_fuel_mono hle hTEv) ihT (eval_fuel_mono hle hEEv)
      ihE (eval_fuel_mono hle hREv)
  | neverTy => exact .neverTy
  | neverRec _ hV _ hSEv hREv ihM ihS =>
    exact .neverRec ihM hV ihS (eval_fuel_mono hle hSEv)
      (eval_fuel_mono hle hREv)
  | trapAbort reason hPos _ ihCap =>
    exact .trapAbort reason hPos ihCap
  | annSpace _ hN hE _ ihT ihTm =>
    exact .annSpace ihT hN (eval_fuel_mono hle hE) ihTm
  | annCap _ hE _ ihT ihTm =>
    exact .annCap ihT (eval_fuel_mono hle hE) ihTm
  | annProp _ hE _ ihT ihTm =>
    exact .annProp ihT (eval_fuel_mono hle hE) ihTm
  | capRef hLt => exact .capRef hLt
  | piPure _ hE _ ihD ihC =>
    exact .piPure ihD (eval_fuel_mono hle hE) ihC
  | piPureProp _ hE _ ihD ihC =>
    exact .piPureProp ihD (eval_fuel_mono hle hE) ihC
  | piCapSpace _ hE _ hCS ihD ihC =>
    exact .piCapSpace ihD (eval_fuel_mono hle hE) ihC hCS
  | piPropSpace _ hE _ ihD ihC =>
    exact .piPropSpace ihD (eval_fuel_mono hle hE) ihC
  | piPropProp _ hE _ ihD ihC =>
    exact .piPropProp ihD (eval_fuel_mono hle hE) ihC
  | piPropCap _ hE _ hCS ihD ihC =>
    exact .piPropCap ihD (eval_fuel_mono hle hE) ihC hCS
  | piCapCap hM _ hE _ hCS ihD ihC =>
    exact .piCapCap hM ihD (eval_fuel_mono hle hE) ihC hCS
  | lam hC hCl _ ihB =>
    exact .lam hC (applyClosure_fuel_mono hle hCl) ihB
  | app _ hC _ hE hCl ihF ihA =>
    exact .app ihF hC ihA (eval_fuel_mono hle hE)
      (applyClosure_fuel_mono hle hCl)
  | var hE hZ hC => exact .var hE hZ hC
  | defRef hLt hD hC hTy0 hE =>
    exact .defRef hLt hD hC hTy0 (eval_fuel_mono hle hE)
  | letSpace _ hM hTE _ hVE _ ihT ihV ihB =>
    exact .letSpace ihT hM (eval_fuel_mono hle hTE) ihV
      (eval_fuel_mono hle hVE) ihB
  | letCap hM _ hTE _ hVE _ ihT ihV ihB =>
    exact .letCap hM ihT (eval_fuel_mono hle hTE) ihV
      (eval_fuel_mono hle hVE) ihB
  | letProp _ hTE _ hVE _ ihT ihV ihB =>
    exact .letProp ihT (eval_fuel_mono hle hTE) ihV
      (eval_fuel_mono hle hVE) ihB
  | intLit v => exact .intLit v
  | primWrapping ty hOp _ _ ihL ihR =>
    exact .primWrapping ty hOp ihL ihR
  | primCmp ty hOp _ _ ihL ihR =>
    exact .primCmp ty hOp ihL ihR
  | tupleTy hLen _ ihFs =>
    exact .tupleTy hLen ihFs
  | tupleLit hLen hS0 hBase hFLen _ hPred hSub ihEs =>
    exact .tupleLit hLen (valSortIsSpace0_fuel_mono hle hS0) hBase hFLen
      ihEs (predOfVal_fuel_mono hle hPred) (clauseSubset_fuel_mono hle hSub)
  | tupleProj _ hBase hFLen hAr hIx hTEv hFTy hRes ihT =>
    exact .tupleProj ihT hBase hFLen hAr hIx
      (eval_fuel_mono hle hTEv) (evalTupleFieldType_fuel_mono hle hFTy) hRes
  | refineTy _ hEv _ ihTy ihPred =>
    exact .refineTy ihTy (eval_fuel_mono hle hEv) ihPred
  | baseOf _ ihTy => exact .baseOf ihTy
  | refineMk hS0 hBase _ hVEv hPred _ ihV ihP =>
    exact .refineMk (valSortIsSpace0_fuel_mono hle hS0) hBase
      ihV (eval_fuel_mono hle hVEv) (predOfVal_fuel_mono hle hPred) ihP
  | unrefine _ hS0 hBase ihT =>
    exact .unrefine ihT (valSortIsSpace0_fuel_mono hle hS0) hBase
  | proofOf _ hS0 hTEv hPred ihT =>
    exact .proofOf ihT (valSortIsSpace0_fuel_mono hle hS0)
      (eval_fuel_mono hle hTEv) (predOfVal_fuel_mono hle hPred)
  | liftTy _ ihTy => exact .liftTy ihTy
  | lift _ ihV => exact .lift ihV
  | lower _ ihV => exact .lower ihV
  | prop => exact .prop
  | propTrue => exact .propTrue
  | propAnd _ hLEv _ ihL ihR =>
    exact .propAnd ihL (eval_fuel_mono hle hLEv) ihR
  | predOf _ hEv hBase _ ihTy ihV =>
    exact .predOf ihTy (eval_fuel_mono hle hEv) hBase ihV
  | propAndIntro _ hLEv hQ _ ihL ihR =>
    exact .propAndIntro ihL (eval_fuel_mono hle hLEv)
      (applyClosure_fuel_mono hle hQ) ihR
  | propWeaken _ hIsP _ hTEv hSub ihP ihT =>
    exact .propWeaken ihP (isPropVal_fuel_mono hle hIsP) ihT
      (eval_fuel_mono hle hTEv) (clauseSubset_fuel_mono hle hSub)
  | liaProof ty cert _ hIsP _ hTEv hLia ihP ihT =>
    exact .liaProof ty cert ihP (isPropVal_fuel_mono hle hIsP) ihT
      (eval_fuel_mono hle hTEv) (liaCheck_fuel_mono hle hLia)
  | intEqSubst ty _ _ hLE _ hRE _ hML _ hMR ihM ihL ihR ihEq ihB =>
    exact .intEqSubst ty ihM ihL (eval_fuel_mono hle hLE) ihR
      (eval_fuel_mono hle hRE) ihEq (eval_fuel_mono hle hML) ihB
      (eval_fuel_mono hle hMR)
  | isTrue _ ihC => exact .isTrue ihC
  | trueIntro => exact .trueIntro
  | falseElim _ ihP => exact .falseElim ihP
  | divUnchecked op ty _ _ hLE hRE _ _ ihL ihR ihNz ihNoOv =>
    exact .divUnchecked op ty ihL ihR (eval_fuel_mono hle hLE)
      (eval_fuel_mono hle hRE) ihNz ihNoOv
  | recCall hSelf hEq _ hNext _ hRet ihArgs ihDec =>
    exact .recCall hSelf hEq ihArgs (eval_fuel_mono hle hNext) ihDec
      (eval_fuel_mono hle hRet)
  | conv _ hConv ihT =>
    exact .conv ihT (conv_fuel_mono hle hConv)
  | _ =>
    repeat intro
    first
      | exact .nil
      | exact .cons ‹_› (eval_fuel_mono hle ‹_›) ‹_› ‹_›
      | exact .cons (eval_fuel_mono hle ‹_›) ‹_› (eval_fuel_mono hle ‹_›) ‹_›
      | exact .cons (eval_fuel_mono hle ‹_›) ‹_› ‹_›
          (eval_fuel_mono hle ‹_›) ‹_›

/-- Fuel monotonicity for tuple field telescope typing. -/
public theorem wellTypedTupleFields_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {bound : Nat} {selfRec : Option SelfRecInfo} {ctx : CheckCtx}
    {fs : List Term}
    (hle : f1 ≤ f2)
    (h : WellTypedTupleFields f1 prog bound selfRec ctx fs) :
    WellTypedTupleFields f2 prog bound selfRec ctx fs := by
  induction fs generalizing ctx with
  | nil => cases h; exact .nil
  | cons f rest ih =>
    cases h with
    | cons hF hEv hBase hRest =>
      exact .cons (hasType_fuel_mono hle hF) (eval_fuel_mono hle hEv) hBase
        (ih hRest)

/-- Fuel monotonicity for tuple element typing. -/
public theorem wellTypedTupleElems_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {bound : Nat} {selfRec : Option SelfRecInfo} {stage : CheckStage}
    {allowCap : Bool} {ctx : CheckCtx}
    {env : List Val} {fs es : List Term} {vs : List Val}
    (hle : f1 ≤ f2)
    (h : WellTypedTupleElems f1 prog bound selfRec stage allowCap ctx env fs es
      vs) :
    WellTypedTupleElems f2 prog bound selfRec stage allowCap ctx env fs es
      vs := by
  induction fs generalizing env es vs with
  | nil => cases h; exact .nil
  | cons f fRest ih =>
    cases h with
    | cons hFTy hBase hE hEEv hRest =>
      exact .cons (eval_fuel_mono hle hFTy) hBase (hasType_fuel_mono hle hE)
        (eval_fuel_mono hle hEEv) (ih hRest)

/-- Fuel monotonicity for parameter telescope typing. -/
public theorem wellTypedParams_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {bound : Nat} {kind : PiKind} {ctx ctxOut : CheckCtx}
    {ps : List CParam}
    (hle : f1 ≤ f2)
    (h : WellTypedParams f1 prog bound kind ctx ps ctxOut) :
    WellTypedParams f2 prog bound kind ctx ps ctxOut := by
  induction h <;> first
    | exact .nil _
    | exact .consSpace (hasType_fuel_mono hle ‹_›) ‹_›
        (eval_fuel_mono hle ‹_›) ‹_›
    | exact .consCap ‹_› ‹_› (hasType_fuel_mono hle ‹_›)
        (eval_fuel_mono hle ‹_›) ‹_›
    | exact .consProp ‹_› (hasType_fuel_mono hle ‹_›)
        (eval_fuel_mono hle ‹_›) ‹_›

/-- Fuel monotonicity for `WellTypedSelfRec`. -/
public theorem wellTypedSelfRec_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {fid : Nat} {d : CDef} {ctx : CheckCtx} {selfRec : Option SelfRecInfo}
    (hle : f1 ≤ f2)
    (h : WellTypedSelfRec f1 prog fid d ctx selfRec) :
    WellTypedSelfRec f2 prog fid d ctx selfRec := by
  rcases h with ⟨h1, h2⟩ |
    ⟨mTy, mTerm, curM, hDec, hP, hU, hNM, hS, hT, hE, hSR⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨mTy, mTerm, curM, hDec, hP, hU, hNM, hS,
      hasType_fuel_mono hle hT, eval_fuel_mono hle hE, hSR⟩

/-- Fuel monotonicity for top-level definition typing. -/
public theorem wellTypedDef_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {fid : Nat} {d : CDef}
    (hle : f1 ≤ f2)
    (h : WellTypedDef f1 prog fid d) :
    WellTypedDef f2 prog fid d := by
  rcases h.body_typed with
    ⟨hTy0, hPure, hNotMain, hDec, hZero, ctx, hParams, hBody⟩ |
    ⟨hNotTy0, ctx, retVal, selfRec, hParams, hRet, hRetEv, hMainRet, hSR, hBody⟩
  · exact
      { unfold_pure := h.unfold_pure
        body_typed := Or.inl ⟨hTy0, hPure, hNotMain, hDec, hZero, ctx,
          wellTypedParams_fuel_mono hle hParams, hasType_fuel_mono hle hBody⟩ }
  · exact
      { unfold_pure := h.unfold_pure
        body_typed := Or.inr ⟨hNotTy0, ctx, retVal, selfRec,
          wellTypedParams_fuel_mono hle hParams, hasType_fuel_mono hle hRet,
          eval_fuel_mono hle hRetEv, hMainRet,
          wellTypedSelfRec_fuel_mono hle hSR, hasType_fuel_mono hle hBody⟩ }

/-- Fuel monotonicity for whole-program typing. -/
public theorem wellTypedProgram_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    (hle : f1 ≤ f2)
    (h : WellTypedProgram f1 prog) :
    WellTypedProgram f2 prog :=
  { main_lt := h.main_lt
    main_mask := h.main_mask
    main_no_zero := h.main_no_zero
    defs_wt := fun fid hFid =>
      wellTypedDef_fuel_mono hle (h.defs_wt fid hFid) }

end Proof.Core
