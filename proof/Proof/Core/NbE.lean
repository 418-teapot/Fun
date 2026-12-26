module

public import Fun.Core.NbE

namespace Proof.Core

open Fun.Core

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

mutual
  /-- Fuel monotonicity for closure application. -/
  public theorem applyClosure_fuel_mono {f1 f2 : Nat} {prog : CProgram}
      {cl : Closure} {arg v : Val}
      (hle : f1 ≤ f2)
      (hok : applyClosure f1 prog cl arg = .ok v) :
      applyClosure f2 prog cl arg = .ok v := by
    cases f1 with
    | zero => simp [applyClosure] at hok
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        cases cl
        simp only [applyClosure] at hok ⊢
        exact eval_fuel_mono (by omega) hok
  termination_by (f1, 0)

  /-- Fuel monotonicity for semantic value application. -/
  public theorem applyVal_fuel_mono {f1 f2 : Nat} {prog : CProgram}
      {fn arg v : Val}
      (hle : f1 ≤ f2)
      (hok : applyVal f1 prog fn arg = .ok v) :
      applyVal f2 prog fn arg = .ok v := by
    unfold applyVal at hok ⊢
    split at hok
    · exact applyClosure_fuel_mono hle hok
    · exact hok
    · simp at hok
  termination_by (f1, 1)

  /-- Fuel monotonicity for applying a list of argument values. -/
  public theorem applyArgVals_fuel_mono {f1 f2 : Nat} {prog : CProgram}
      {fn : Val} {args : List Val} {v : Val}
      (hle : f1 ≤ f2)
      (hok : applyArgVals f1 prog fn args = .ok v) :
      applyArgVals f2 prog fn args = .ok v := by
    cases args with
    | nil => simpa [applyArgVals] using hok
    | cons a rest =>
      unfold applyArgVals at hok ⊢
      bind_step hok (applyVal_fuel_mono hle)
      exact applyArgVals_fuel_mono hle hok
  termination_by (f1, args.length + 2)

  /-- Fuel monotonicity for evaluating a list of terms. -/
  public theorem evalList_fuel_mono {f1 f2 : Nat} {prog : CProgram}
      {env : List Val} {es : List Term} {vs : List Val}
      (hle : f1 ≤ f2)
      (hok : evalList f1 prog env es = .ok vs) :
      evalList f2 prog env es = .ok vs := by
    cases es with
    | nil => simpa [evalList] using hok
    | cons e rest =>
      unfold evalList at hok ⊢
      bind_step hok (eval_fuel_mono hle)
      bind_step hok (evalList_fuel_mono hle)
      exact hok
  termination_by (f1, es.length + 1)

  /-- Fuel monotonicity for tuple field predicate evaluation. -/
  public theorem predOfTupleFields_fuel_mono {f1 f2 : Nat} {prog : CProgram}
      {env : List Val} {fields : List Term} {ix arity : Nat} {v res : Val}
      (hle : f1 ≤ f2)
      (hok : predOfTupleFields f1 prog env fields ix arity v = .ok res) :
      predOfTupleFields f2 prog env fields ix arity v = .ok res := by
    cases fields with
    | nil => simpa [predOfTupleFields] using hok
    | cons f rest =>
      unfold predOfTupleFields at hok ⊢
      bind_step hok (eval_fuel_mono hle)
      bind_step hok _root_.id
      bind_step hok (predOfVal_fuel_mono hle)
      bind_step hok (predOfTupleFields_fuel_mono hle)
      exact hok
  termination_by (f1, fields.length + 2)

  /-- Fuel monotonicity for semantic predicate extraction. -/
  public theorem predOfVal_fuel_mono {f1 f2 : Nat} {prog : CProgram}
      {ty v res : Val}
      (hle : f1 ≤ f2)
      (hok : predOfVal f1 prog ty v = .ok res) :
      predOfVal f2 prog ty v = .ok res := by
    cases f1 with
    | zero => simp [predOfVal] at hok
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        have hle' : f1' ≤ f2' := by omega
        unfold predOfVal at hok ⊢
        dsimp only at hok ⊢
        cases ty with
        | intTy _ | boolTy | unitTy | neverTy | pi _ _ _ _ | liftTy _ _ =>
          exact hok
        | tupleTy baseOnly env fs =>
          cases baseOnly with
          | true => exact hok
          | false => exact predOfTupleFields_fuel_mono hle' hok
        | refineTy t pCl =>
          dsimp only at hok ⊢
          bind_as hok pLeft := predOfVal_fuel_mono hle'
          cases pLeft with
          | propTrue => exact applyClosure_fuel_mono hle' hok
          | _ => exact hok
        | neu n =>
          cases n with
          | baseOf _ => exact hok
          | _ => exact hok
        | _ => simp at hok
  termination_by (f1, 1)

  /-- Fuel monotonicity for the core NbE evaluator. -/
  public theorem eval_fuel_mono {f1 f2 : Nat} {prog : CProgram}
      {env : List Val} {t : Term} {v : Val}
      (hle : f1 ≤ f2)
      (hok : eval f1 prog env t = .ok v) :
      eval f2 prog env t = .ok v := by
    cases f1 with
    | zero => simp [eval] at hok
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        have hle' : f1' ≤ f2' := by omega
        unfold eval at hok ⊢
        cases t with
        | boolRec motive scrut thenBranch elseBranch =>
          dsimp only at hok ⊢
          bind_as hok sv := eval_fuel_mono hle'
          cases hSv : unrefineForConv sv <;> simp only [hSv] at hok ⊢
          · exact hok
          · exact hok
          · exact hok
          · exact hok
          · exact hok
          · exact hok
          · rename_i b; cases b <;> exact eval_fuel_mono hle' hok
          · exact hok
          · exact hok
          · exact hok
          · exact hok
          · exact hok
          · exact hok
          · exact hok
          · exact hok
          · exact hok
          · exact hok
          · exact hok
          · exact hok
          · exact hok
          · exact hok
          · exact hok
          · exact hok
          · exact hok
        | defRef id =>
          dsimp only at hok ⊢
          cases hDef : prog.defs[id]? with
          | none => simp [hDef] at hok
          | some d =>
            simp only [hDef] at hok ⊢
            split at hok <;> rename_i hCond
            · simp only [hCond, ↓reduceIte]
              exact eval_fuel_mono hle' hok
            · simp [hCond, hok]
        | _ =>
          dsimp only at hok ⊢
          first
            | exact hok
            | exact eval_fuel_mono hle' hok
            | (bind_step hok (evalList_fuel_mono hle');
                first
                  | exact hok
                  | exact applyArgVals_fuel_mono hle' hok)
            | (
              repeat bind_step hok (eval_fuel_mono hle')
              first
                | exact hok
                | exact applyVal_fuel_mono hle' hok
                | exact eval_fuel_mono hle' hok
                | exact predOfVal_fuel_mono hle' hok)
  termination_by (f1, 0)
end

/-- Fuel monotonicity for tuple field type evaluation. -/
public theorem evalTupleFieldType_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {env : List Val} {fields : List Term} {ix targetIx arity : Nat}
    {tVal res : Val}
    (hle : f1 ≤ f2)
    (hok : evalTupleFieldType f1 prog env fields ix targetIx arity tVal =
      .ok res) :
    evalTupleFieldType f2 prog env fields ix targetIx arity tVal =
      .ok res := by
  cases fields with
  | nil => simp [evalTupleFieldType] at hok ⊢
  | cons f rest =>
    unfold evalTupleFieldType at hok ⊢
    bind_step hok (eval_fuel_mono hle)
    split at hok <;> rename_i hEq
    · simp only [hEq, ↓reduceIte] at hok ⊢; exact hok
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      bind_step hok _root_.id
      exact evalTupleFieldType_fuel_mono hle hok

mutual
  /-- Fuel monotonicity for quoting a list of values. -/
  public theorem quoteList_fuel_mono {f1 f2 : Nat} {prog : CProgram}
      {lvl : Nat} {vs : List Val} {ts : List Term}
      (hle : f1 ≤ f2)
      (hok : quoteList f1 prog lvl vs = .ok ts) :
      quoteList f2 prog lvl vs = .ok ts := by
    cases vs with
    | nil => simp [quoteList] at hok ⊢; exact hok
    | cons v rest =>
      unfold quoteList at hok ⊢
      bind_step hok (quote_fuel_mono hle)
      bind_step hok (quoteList_fuel_mono hle)
      exact hok
  termination_by (f1, vs.length + 1)

  /-- Fuel monotonicity for quoting tuple field types. -/
  public theorem quoteTupleFields_fuel_mono {f1 f2 : Nat} {prog : CProgram}
      {baseOnly : Bool} {env : List Val} {lvl : Nat} {fs qs : List Term}
      (hle : f1 ≤ f2)
      (hok : quoteTupleFields f1 prog baseOnly env lvl fs = .ok qs) :
      quoteTupleFields f2 prog baseOnly env lvl fs = .ok qs := by
    cases fs with
    | nil => simp [quoteTupleFields] at hok ⊢; exact hok
    | cons f rest =>
      unfold quoteTupleFields at hok ⊢
      bind_step hok (eval_fuel_mono hle)
      cases baseOnly <;> (try dsimp only at hok ⊢)
      · bind_step hok _root_.id
        bind_step hok (quote_fuel_mono hle)
        bind_step hok (quoteTupleFields_fuel_mono hle)
        exact hok
      · bind_step hok _root_.id
        bind_step hok (quote_fuel_mono hle)
        bind_step hok (quoteTupleFields_fuel_mono hle)
        exact hok
  termination_by (f1, fs.length + 1)

  /-- Fuel monotonicity for NbE quotation. -/
  public theorem quote_fuel_mono {f1 f2 : Nat} {prog : CProgram}
      {lvl : Nat} {v : Val} {t : Term}
      (hle : f1 ≤ f2)
      (hok : quote f1 prog lvl v = .ok t) :
      quote f2 prog lvl v = .ok t := by
    cases f1 with
    | zero => simp [quote] at hok
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        have hle' : f1' ≤ f2' := by omega
        unfold quote at hok ⊢
        cases v <;> dsimp only at hok ⊢ <;> first
          | exact hok
          | exact quoteNeutral_fuel_mono hle' hok
          | (
            repeat (first
              | bind_step hok (quote_fuel_mono hle')
              | bind_step hok (quoteList_fuel_mono hle')
              | bind_step hok (quoteTupleFields_fuel_mono hle')
              | bind_step hok (applyClosure_fuel_mono hle'))
            exact hok)
  termination_by (f1, 0)

  /-- Fuel monotonicity for neutral quotation. -/
  public theorem quoteNeutral_fuel_mono {f1 f2 : Nat} {prog : CProgram}
      {lvl : Nat} {n : Neutral} {t : Term}
      (hle : f1 ≤ f2)
      (hok : quoteNeutral f1 prog lvl n = .ok t) :
      quoteNeutral f2 prog lvl n = .ok t := by
    cases f1 with
    | zero => simp [quoteNeutral] at hok
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        have hle' : f1' ≤ f2' := by omega
        unfold quoteNeutral at hok ⊢
        cases n <;> dsimp only at hok ⊢ <;> first
          | exact hok
          | (
            repeat (first
              | bind_step hok (quote_fuel_mono hle')
              | bind_step hok (quoteNeutral_fuel_mono hle')
              | bind_step hok (applyClosure_fuel_mono hle'))
            exact hok)
  termination_by (f1, 0)
end

/-- Fuel monotonicity for proposition clause decomposition. -/
public theorem clausesOf_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {v : Val} {cs : List Val}
    (hle : f1 ≤ f2)
    (hok : clausesOf f1 prog v = .ok cs) :
    clausesOf f2 prog v = .ok cs := by
  cases f1 with
  | zero => simp [clausesOf] at hok
  | succ f1' =>
    cases f2 with
    | zero => omega
    | succ f2' =>
      have hle' : f1' ≤ f2' := by omega
      unfold clausesOf at hok ⊢
      try dsimp only at hok ⊢
      cases v with
      | propAnd p qCl =>
        bind_step hok (clausesOf_fuel_mono hle')
        bind_step hok (applyClosure_fuel_mono hle')
        bind_step hok (clausesOf_fuel_mono hle')
        exact hok
      | isTrue c =>
        cases c with
        | boolLit b => cases b <;> exact hok
        | neu n =>
          cases n with
          | boolRec m s thenCl elseCl =>
            cases m with
            | mk mEnv mBody =>
              cases mBody with
              | boolTy =>
                dsimp only at hok ⊢
                bind_as hok eVal := applyClosure_fuel_mono hle'
                cases eVal with
                | boolLit eb =>
                  cases eb with
                  | true => exact hok
                  | false =>
                    dsimp only at hok ⊢
                    bind_step hok (clausesOf_fuel_mono hle')
                    bind_step hok (applyClosure_fuel_mono hle')
                    bind_step hok (clausesOf_fuel_mono hle')
                    exact hok
                | _ => exact hok
              | _ => exact hok
          | _ => exact hok
        | _ => exact hok
      | _ => exact hok

/-- Fuel monotonicity for neutral type synthesis. -/
public theorem neutralType_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {tyEnv : List Val} {n : Neutral} {r : Option Val}
    (hle : f1 ≤ f2)
    (hok : neutralType f1 prog tyEnv n = .ok r) :
    neutralType f2 prog tyEnv n = .ok r := by
  cases f1 with
  | zero => simp [neutralType] at hok
  | succ f1' =>
    cases f2 with
    | zero => omega
    | succ f2' =>
      have hle' : f1' ≤ f2' := by omega
      unfold neutralType at hok ⊢
      try dsimp only at hok ⊢
      cases n with
      | var _ | primBin _ _ _ _ | trapAbort _ _ | baseOf _
      | predOf _ _ | falseElim _ | divUnchecked _ _ _ _ _ _
      | tupleProj _ _ _ | unrefine _ | proofOf _ => exact hok
      | defRef id =>
        cases hDef : prog.defs[id]? with
        | none => simp [hDef] at hok ⊢; exact hok
        | some d =>
          simp only [hDef] at hok ⊢
          bind_step hok (eval_fuel_mono hle')
          exact hok
      | app fn arg =>
        bind_as hok fnTy := neutralType_fuel_mono hle'
        cases fnTy with
        | none => exact hok
        | some v =>
          dsimp only at hok ⊢
          generalize stripRefineTyVal v = sv at hok ⊢
          cases sv with
          | pi _ _ _ codCl =>
            dsimp only at hok ⊢
            bind_step hok (applyClosure_fuel_mono hle')
            exact hok
          | _ => exact hok
      | unitRec m s _ | boolRec m s _ _ | neverRec m s =>
        bind_step hok (applyClosure_fuel_mono hle')
        exact hok
      | lower v =>
        bind_as hok vTy := neutralType_fuel_mono hle'
        cases vTy with
        | none => exact hok
        | some tv =>
          cases tv <;> exact hok

/-- Fuel monotonicity for proposition sort detection. -/
public theorem isPropVal_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {tyEnv : List Val} {v : Val} {b : Bool}
    (hle : f1 ≤ f2)
    (hok : isPropVal f1 prog tyEnv v = .ok b) :
    isPropVal f2 prog tyEnv v = .ok b := by
  unfold isPropVal at hok ⊢
  cases v with
  | propTrue | isTrue _ | propAnd _ _ => exact hok
  | neu n =>
    bind_as hok r := neutralType_fuel_mono hle
    cases r with
    | none => exact hok
    | some tv => cases tv <;> exact hok
  | _ => exact hok

private theorem anyClauseMatches_fuel_mono_step {f1 f2 : Nat} {prog : CProgram}
    {tyEnv : List Val} {d : Val} {cs : List Val} {b : Bool}
    (ihMatch : ∀ {c b'},
      matchClause f1 prog tyEnv c d = .ok b' →
      matchClause f2 prog tyEnv c d = .ok b')
    (hok : anyClauseMatches f1 prog tyEnv d cs = .ok b) :
    anyClauseMatches f2 prog tyEnv d cs = .ok b := by
  cases cs with
  | nil => simpa [anyClauseMatches] using hok
  | cons c rest =>
    unfold anyClauseMatches at hok ⊢
    bind_as hok ok := ihMatch
    cases ok with
    | true => exact hok
    | false => exact anyClauseMatches_fuel_mono_step ihMatch hok

private theorem allClausesCovered_fuel_mono_step {f1 f2 : Nat} {prog : CProgram}
    {tyEnv : List Val} {srcClauses ds : List Val} {b : Bool}
    (ihMatch : ∀ {c d b'},
      matchClause f1 prog tyEnv c d = .ok b' →
      matchClause f2 prog tyEnv c d = .ok b')
    (hok : allClausesCovered f1 prog tyEnv srcClauses ds = .ok b) :
    allClausesCovered f2 prog tyEnv srcClauses ds = .ok b := by
  cases ds with
  | nil => simpa [allClausesCovered] using hok
  | cons d rest =>
    unfold allClausesCovered at hok ⊢
    bind_as hok ok := anyClauseMatches_fuel_mono_step (ihMatch (d := d))
    cases ok with
    | false => exact hok
    | true => exact allClausesCovered_fuel_mono_step ihMatch hok

private theorem convBaseFields_fuel_mono_step {f1 f2 : Nat} {prog : CProgram}
    {tyEnv env1 env2 : List Val} {fs1 fs2 : List Term} {b : Bool}
    (hle : f1 ≤ f2)
    (ihBase : ∀ {tyEnv' b1 b2 res},
      convBaseType f1 prog tyEnv' b1 b2 = .ok res →
      convBaseType f2 prog tyEnv' b1 b2 = .ok res)
    (hok : convBaseFields f1 prog tyEnv env1 env2 fs1 fs2 = .ok b) :
    convBaseFields f2 prog tyEnv env1 env2 fs1 fs2 = .ok b := by
  cases fs1 with
  | nil => cases fs2 <;> simpa [convBaseFields] using hok
  | cons f1Head rest1 =>
    cases fs2 with
    | nil => simpa [convBaseFields] using hok
    | cons f2Head rest2 =>
      unfold convBaseFields at hok ⊢
      bind_step hok (eval_fuel_mono hle)
      bind_step hok (eval_fuel_mono hle)
      bind_step hok _root_.id
      bind_step hok _root_.id
      bind_as hok ok := ihBase
      cases ok with
      | false => exact hok
      | true => exact convBaseFields_fuel_mono_step hle ihBase hok

private theorem convTupleEta_fuel_mono_step {f1 f2 : Nat} {prog : CProgram}
    {tyEnv env : List Val} {fields : List Term} {ix arity : Nat}
    {v1 v2 : Val} {b : Bool}
    (hle : f1 ≤ f2)
    (ihConv : ∀ {ty v1' v2' b'},
      conv f1 prog tyEnv ty v1' v2' = .ok b' →
      conv f2 prog tyEnv ty v1' v2' = .ok b')
    (hok : convTupleEta f1 prog tyEnv env fields ix arity v1 v2 = .ok b) :
    convTupleEta f2 prog tyEnv env fields ix arity v1 v2 = .ok b := by
  cases fields with
  | nil => simpa [convTupleEta] using hok
  | cons f rest =>
    unfold convTupleEta at hok ⊢
    bind_step hok (eval_fuel_mono hle)
    bind_step hok _root_.id
    bind_step hok _root_.id
    bind_step hok _root_.id
    bind_as hok ok := ihConv
    cases ok with
    | false => exact hok
    | true =>
      rw [ite_eq_right (fun h => absurd h (by decide))] at hok ⊢
      exact convTupleEta_fuel_mono_step hle ihConv hok

private theorem convValList_fuel_mono_step {f1 f2 : Nat} {prog : CProgram}
    {tyEnv l1 l2 : List Val} {b : Bool}
    (ihConv : ∀ {ty v1' v2' b'},
      conv f1 prog tyEnv ty v1' v2' = .ok b' →
      conv f2 prog tyEnv ty v1' v2' = .ok b')
    (hok : convValList f1 prog tyEnv l1 l2 = .ok b) :
    convValList f2 prog tyEnv l1 l2 = .ok b := by
  cases l1 with
  | nil => cases l2 <;> simpa [convValList] using hok
  | cons x1 xs1 =>
    cases l2 with
    | nil => simpa [convValList] using hok
    | cons x2 xs2 =>
      unfold convValList at hok ⊢
      bind_as hok ok := ihConv
      cases ok with
      | false => exact hok
      | true => exact convValList_fuel_mono_step ihConv hok

mutual
  /-- Fuel monotonicity for single clause matching. -/
  public theorem matchClause_fuel_mono {f1 f2 : Nat} {prog : CProgram}
      {tyEnv : List Val} {c d : Val} {b : Bool}
      (hle : f1 ≤ f2)
      (hok : matchClause f1 prog tyEnv c d = .ok b) :
      matchClause f2 prog tyEnv c d = .ok b := by
    cases f1 with
    | zero => simp [matchClause] at hok
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        have hle' : f1' ≤ f2' := by omega
        unfold matchClause at hok ⊢
        cases c <;> cases d <;> dsimp only at hok ⊢ <;> first
          | exact hok
          | exact conv_fuel_mono hle' hok
          | (bind_step hok (convNeutral_fuel_mono hle'); exact hok)
  termination_by f1

  /-- Fuel monotonicity for clause-set entailment. -/
  public theorem clauseSubset_fuel_mono {f1 f2 : Nat} {prog : CProgram}
      {tyEnv : List Val} {src dst : Val} {b : Bool}
      (hle : f1 ≤ f2)
      (hok : clauseSubset f1 prog tyEnv src dst = .ok b) :
      clauseSubset f2 prog tyEnv src dst = .ok b := by
    cases f1 with
    | zero => simp [clauseSubset] at hok
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        have hle' : f1' ≤ f2' := by omega
        unfold clauseSubset at hok ⊢
        bind_as hok srcCs := clausesOf_fuel_mono hle'
        cases hAny : srcCs.any isFalseClause <;> simp only [hAny] at hok ⊢
        · try dsimp only at hok ⊢
          bind_step hok (clausesOf_fuel_mono hle')
          exact allClausesCovered_fuel_mono_step
            (fun h => matchClause_fuel_mono hle' h) hok
        · exact hok
  termination_by f1

  /-- Fuel monotonicity for base type conversion. -/
  public theorem convBaseType_fuel_mono {f1 f2 : Nat} {prog : CProgram}
      {tyEnv : List Val} {b1 b2 : Val} {res : Bool}
      (hle : f1 ≤ f2)
      (hok : convBaseType f1 prog tyEnv b1 b2 = .ok res) :
      convBaseType f2 prog tyEnv b1 b2 = .ok res := by
    cases f1 with
    | zero => simp [convBaseType] at hok
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        have hle' : f1' ≤ f2' := by omega
        unfold convBaseType at hok ⊢
        cases b1 with
        | intTy t1 =>
          cases b2 <;> exact hok
        | unitTy =>
          cases b2 <;> exact hok
        | boolTy =>
          cases b2 <;> exact hok
        | neverTy =>
          cases b2 <;> exact hok
        | capRef id1 =>
          cases b2 <;> exact hok
        | liftTy d1 t1 =>
          cases b2 with
          | liftTy d2 t2 =>
            dsimp only at hok ⊢
            split at hok <;> rename_i hCond
            · simp only [hCond, ↓reduceIte]; exact hok
            · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hok ⊢
              exact conv_fuel_mono hle' hok
          | _ => exact hok
        | pi k1 m1 d1 c1 =>
          cases b2 with
          | pi k2 m2 d2 c2 =>
            dsimp only at hok ⊢
            split at hok <;> rename_i hCond
            · simp only [hCond, ↓reduceIte]; exact hok
            · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hok ⊢
              bind_as hok domOk := conv_fuel_mono hle'
              cases domOk with
              | false => exact hok
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true,
                  ↓reduceIte] at hok ⊢
                bind_step hok (applyClosure_fuel_mono hle')
                bind_step hok (applyClosure_fuel_mono hle')
                exact conv_fuel_mono hle' hok
          | _ => exact hok
        | tupleTy bo1 env1 fs1 =>
          cases b2 with
          | tupleTy bo2 env2 fs2 =>
            dsimp only at hok ⊢
            split at hok <;> rename_i hCond
            · simp only [hCond, ↓reduceIte]; exact hok
            · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hok ⊢
              exact convBaseFields_fuel_mono_step hle'
                (fun h => convBaseType_fuel_mono hle' h) hok
          | _ => exact hok
        | neu n1 =>
          cases b2 with
          | neu n2 =>
            dsimp only at hok ⊢
            bind_step hok (convNeutral_fuel_mono hle')
            exact hok
          | _ => exact hok
        | _ => exact hok
  termination_by f1

  /-- Fuel monotonicity for type-directed conversion checking. -/
  public theorem conv_fuel_mono {f1 f2 : Nat} {prog : CProgram}
      {tyEnv : List Val} {ty v1 v2 : Val} {b : Bool}
      (hle : f1 ≤ f2)
      (hok : conv f1 prog tyEnv ty v1 v2 = .ok b) :
      conv f2 prog tyEnv ty v1 v2 = .ok b := by
    cases f1 with
    | zero => simp [conv] at hok
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        have hle' : f1' ≤ f2' := by omega
        by_cases hProp : ty = .prop
        · subst hProp
          unfold conv at hok ⊢
          bind_as hok tyIsProp := isPropVal_fuel_mono hle'
          cases tyIsProp with
          | true => exact hok
          | false =>
            try dsimp only at hok ⊢
            bind_as hok ok1 := clauseSubset_fuel_mono hle'
            cases ok1 with
            | false => exact hok
            | true => exact clauseSubset_fuel_mono hle' hok
        · by_cases hS0 : ty = .space 0
          · subst hS0
            unfold conv at hok ⊢
            bind_as hok tyIsProp := isPropVal_fuel_mono hle'
            cases tyIsProp with
            | true => exact hok
            | false =>
              try dsimp only at hok ⊢
              have hTail : ∀ {w1 w2 : Val},
                  (do
                    let p1 ← isPropVal f1' prog tyEnv w1
                    let p2 ← isPropVal f1' prog tyEnv w2
                    if (p1 && p2) = true then do
                      let ok1 ← clauseSubset f1' prog tyEnv w1 w2
                      if (!ok1) = true then .ok false
                      else clauseSubset f1' prog tyEnv w2 w1
                    else if (p1 || p2) = true then .ok false
                    else do
                      let b1 ← baseOfVal w1
                      let b2 ← baseOfVal w2
                      let baseOk ← convBaseType f1' prog tyEnv b1 b2
                      if (!baseOk) = true then .ok false
                      else do
                        let fresh := Val.neu (.var tyEnv.length)
                        let p1 ← predOfVal f1' prog w1 fresh
                        let p2 ← predOfVal f1' prog w2 fresh
                        conv f1' prog (b1 :: tyEnv) .prop p1 p2) = .ok b →
                  (do
                    let p1 ← isPropVal f2' prog tyEnv w1
                    let p2 ← isPropVal f2' prog tyEnv w2
                    if (p1 && p2) = true then do
                      let ok1 ← clauseSubset f2' prog tyEnv w1 w2
                      if (!ok1) = true then .ok false
                      else clauseSubset f2' prog tyEnv w2 w1
                    else if (p1 || p2) = true then .ok false
                    else do
                      let b1 ← baseOfVal w1
                      let b2 ← baseOfVal w2
                      let baseOk ← convBaseType f2' prog tyEnv b1 b2
                      if (!baseOk) = true then .ok false
                      else do
                        let fresh := Val.neu (.var tyEnv.length)
                        let p1 ← predOfVal f2' prog w1 fresh
                        let p2 ← predOfVal f2' prog w2 fresh
                        conv f2' prog (b1 :: tyEnv) .prop p1 p2) = .ok b := by
                intro w1 w2 ht
                bind_as ht p1 := isPropVal_fuel_mono hle'
                bind_as ht p2 := isPropVal_fuel_mono hle'
                cases p1 <;> cases p2 <;> simp only [Bool.true_and,
                  Bool.false_and, Bool.true_or, Bool.false_or,
                  Bool.false_eq_true, ↓reduceIte] at ht ⊢
                · bind_step ht _root_.id
                  bind_step ht _root_.id
                  bind_as ht baseOk := convBaseType_fuel_mono hle'
                  cases baseOk with
                  | false => exact ht
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true,
                      ↓reduceIte] at ht ⊢
                    bind_step ht (predOfVal_fuel_mono hle')
                    bind_step ht (predOfVal_fuel_mono hle')
                    exact conv_fuel_mono hle' ht
                · exact ht
                · exact ht
                · bind_as ht ok1 := clauseSubset_fuel_mono hle'
                  cases ok1 with
                  | false => exact ht
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true,
                      ↓reduceIte] at ht ⊢
                    exact clauseSubset_fuel_mono hle' ht
              cases v1 with
              | space l1 =>
                cases v2 with
                | space l2 => exact hok
                | _ => exact hTail hok
              | prop =>
                cases v2 with
                | prop => exact hok
                | _ => exact hTail hok
              | cap =>
                cases v2 with
                | cap => exact hok
                | _ => exact hTail hok
              | capRef id1 =>
                cases v2 with
                | capRef id2 => exact hok
                | _ => exact hTail hok
              | _ => exact hTail hok
          · by_cases hPi : ∃ k m d c, ty = .pi k m d c
            · rcases hPi with ⟨k, m, d, cod, rfl⟩
              unfold conv at hok ⊢
              bind_as hok tyIsProp := isPropVal_fuel_mono hle'
              cases tyIsProp with
              | true => exact hok
              | false =>
                try dsimp only at hok ⊢
                bind_step hok (applyClosure_fuel_mono hle')
                bind_step hok (applyVal_fuel_mono hle')
                bind_step hok (applyVal_fuel_mono hle')
                exact conv_fuel_mono hle' hok
            · by_cases hTup : ∃ bo env fs, ty = .tupleTy bo env fs
              · rcases hTup with ⟨bo, env, fs, rfl⟩
                unfold conv at hok ⊢
                bind_as hok tyIsProp := isPropVal_fuel_mono hle'
                cases tyIsProp with
                | true => exact hok
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
                  exact convTupleEta_fuel_mono_step hle'
                    (fun h => conv_fuel_mono hle' h) hok
              · by_cases hRef : ∃ t p, ty = .refineTy t p
                · rcases hRef with ⟨innerTy, p, rfl⟩
                  unfold conv at hok ⊢
                  bind_as hok tyIsProp := isPropVal_fuel_mono hle'
                  cases tyIsProp with
                  | true => exact hok
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
                    bind_step hok _root_.id
                    exact conv_fuel_mono hle' hok
                · by_cases hLift : ∃ d t, ty = .liftTy d t
                  · rcases hLift with ⟨d, innerTy, rfl⟩
                    unfold conv at hok ⊢
                    bind_as hok tyIsProp := isPropVal_fuel_mono hle'
                    cases tyIsProp with
                    | true => exact hok
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
                      bind_step hok _root_.id
                      bind_step hok _root_.id
                      exact conv_fuel_mono hle' hok
                  · have hFallback :
                        (do
                          let tyIsProp ← isPropVal f1' prog tyEnv ty
                          if tyIsProp = true then .ok true
                          else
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
                              let b1 ← applyClosure f1' prog c1 fresh
                              let b2 ← applyClosure f1' prog c2 fresh
                              conv f1' prog (.space 0 :: tyEnv) (.space 0) b1 b2
                            | .tupleLit es1, .tupleLit es2 =>
                              convValList f1' prog tyEnv es1 es2
                            | .liftTy d1 t1, .liftTy d2 t2 =>
                              if (d1 != d2) = true then .ok false
                              else conv f1' prog tyEnv (.space 0) t1 t2
                            | .lift a1, .lift a2 =>
                              conv f1' prog tyEnv (.space 0) a1 a2
                            | .prop, .prop => .ok true
                            | .neu n1, .neu n2 => do
                              let res ← convNeutral f1' prog tyEnv n1 n2
                              .ok res.isSome
                            | _, _ => .ok false) = .ok b →
                        (do
                          let tyIsProp ← isPropVal f2' prog tyEnv ty
                          if tyIsProp = true then .ok true
                          else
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
                              let b1 ← applyClosure f2' prog c1 fresh
                              let b2 ← applyClosure f2' prog c2 fresh
                              conv f2' prog (.space 0 :: tyEnv) (.space 0) b1 b2
                            | .tupleLit es1, .tupleLit es2 =>
                              convValList f2' prog tyEnv es1 es2
                            | .liftTy d1 t1, .liftTy d2 t2 =>
                              if (d1 != d2) = true then .ok false
                              else conv f2' prog tyEnv (.space 0) t1 t2
                            | .lift a1, .lift a2 =>
                              conv f2' prog tyEnv (.space 0) a1 a2
                            | .prop, .prop => .ok true
                            | .neu n1, .neu n2 => do
                              let res ← convNeutral f2' prog tyEnv n1 n2
                              .ok res.isSome
                            | _, _ => .ok false) = .ok b := by
                      intro hFb
                      bind_as hFb tyIsProp := isPropVal_fuel_mono hle'
                      cases tyIsProp with
                      | true => exact hFb
                      | false =>
                        rw [ite_eq_right (fun h => absurd h Bool.false_ne_true)]
                          at hFb ⊢
                        generalize unrefineForConv v1 = u1 at hFb ⊢
                        generalize unrefineForConv v2 = u2 at hFb ⊢
                        cases u1 with
                        | space _ | cap | intTy _ | unitTy | unitLit | boolTy
                        | boolLit _ | neverTy | capRef _ | intLit _ | prop =>
                          cases u2 <;> exact hFb
                        | lam c1 =>
                          cases u2 with
                          | lam c2 =>
                            try dsimp only at hFb ⊢
                            bind_step hFb (applyClosure_fuel_mono hle')
                            bind_step hFb (applyClosure_fuel_mono hle')
                            exact conv_fuel_mono hle' hFb
                          | _ => exact hFb
                        | tupleLit es1 =>
                          cases u2 with
                          | tupleLit es2 =>
                            exact convValList_fuel_mono_step
                              (fun h => conv_fuel_mono hle' h) hFb
                          | _ => exact hFb
                        | liftTy d1 t1 =>
                          cases u2 with
                          | liftTy d2 t2 =>
                            try dsimp only at hFb ⊢
                            split at hFb <;> rename_i hNe
                            · simp only [hNe, ↓reduceIte]; exact hFb
                            · simp only [hNe, Bool.false_eq_true,
                                ↓reduceIte] at hFb ⊢
                              exact conv_fuel_mono hle' hFb
                          | _ => exact hFb
                        | lift a1 =>
                          cases u2 with
                          | lift a2 => exact conv_fuel_mono hle' hFb
                          | _ => exact hFb
                        | neu n1 =>
                          cases u2 with
                          | neu n2 =>
                            try dsimp only at hFb ⊢
                            bind_step hFb (convNeutral_fuel_mono hle')
                            exact hFb
                          | _ => exact hFb
                        | _ => exact hFb
                    cases ty with
                    | prop => exact absurd rfl hProp
                    | space l =>
                      cases l with
                      | zero => exact absurd rfl hS0
                      | succ _ => unfold conv at hok ⊢; exact hFallback hok
                    | pi k m d c => exact absurd ⟨k, m, d, c, rfl⟩ hPi
                    | tupleTy bo env fs =>
                      exact absurd ⟨bo, env, fs, rfl⟩ hTup
                    | refineTy t p => exact absurd ⟨t, p, rfl⟩ hRef
                    | liftTy d t => exact absurd ⟨d, t, rfl⟩ hLift
                    | _ => unfold conv at hok ⊢; exact hFallback hok
  termination_by f1

  /-- Fuel monotonicity for neutral conversion checking. -/
  public theorem convNeutral_fuel_mono {f1 f2 : Nat} {prog : CProgram}
      {tyEnv : List Val} {n1 n2 : Neutral} {r : Option Val}
      (hle : f1 ≤ f2)
      (hok : convNeutral f1 prog tyEnv n1 n2 = .ok r) :
      convNeutral f2 prog tyEnv n1 n2 = .ok r := by
    cases f1 with
    | zero => simp [convNeutral] at hok
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        have hle' : f1' ≤ f2' := by omega
        unfold convNeutral at hok ⊢
        cases n1 with
        | var l1 =>
          cases n2 with
          | var l2 =>
            dsimp only at hok ⊢
            split at hok <;> rename_i hNe
            · simp only [hNe, ↓reduceIte]; exact hok
            · simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hok ⊢
              exact hok
          | _ => exact hok
        | defRef id1 =>
          cases n2 with
          | defRef id2 =>
            dsimp only at hok ⊢
            split at hok <;> rename_i hNe
            · simp only [hNe, ↓reduceIte]; exact hok
            · simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hok ⊢
              cases hDef : prog.defs[id1]? with
              | none => simp [hDef] at hok
              | some d =>
                simp only [hDef] at hok ⊢
                bind_step hok (eval_fuel_mono hle')
                exact hok
          | _ => exact hok
        | app f1 a1 =>
          cases n2 with
          | app f2 a2 =>
            dsimp only at hok ⊢
            bind_as hok fRes := convNeutral_fuel_mono hle'
            cases fRes with
            | none => exact hok
            | some fTy =>
              dsimp only at hok ⊢
              generalize stripRefineTyVal fTy = sfTy at hok ⊢
              cases sfTy with
              | pi _ _ domTy codCl =>
                dsimp only at hok ⊢
                bind_as hok argOk := conv_fuel_mono hle'
                cases argOk with
                | false => exact hok
                | true =>
                  try dsimp only at hok ⊢
                  bind_step hok (applyClosure_fuel_mono hle')
                  exact hok
              | _ => exact hok
          | _ => exact hok
        | primBin op1 ty1 l1 r1 =>
          cases n2 with
          | primBin op2 ty2 l2 r2 =>
            dsimp only at hok ⊢
            split at hok <;> rename_i hNe
            · simp only [hNe, ↓reduceIte]; exact hok
            · simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hok ⊢
              bind_as hok lOk := conv_fuel_mono hle'
              cases lOk with
              | false => exact hok
              | true =>
                try dsimp only at hok ⊢
                bind_as hok rOk := conv_fuel_mono hle'
                cases rOk <;> exact hok
          | _ => exact hok
        | unitRec m1 s1 b1 =>
          cases n2 with
          | unitRec m2 s2 b2 =>
            dsimp only at hok ⊢
            bind_as hok sRes := convNeutral_fuel_mono hle'
            cases sRes with
            | none => exact hok
            | some _ =>
              try dsimp only at hok ⊢
              bind_step hok (applyClosure_fuel_mono hle')
              bind_step hok (applyClosure_fuel_mono hle')
              bind_as hok mOk := conv_fuel_mono hle'
              cases mOk with
              | false => exact hok
              | true =>
                try dsimp only at hok ⊢
                bind_step hok (applyClosure_fuel_mono hle')
                bind_as hok bOk := conv_fuel_mono hle'
                cases bOk with
                | false => exact hok
                | true =>
                  try dsimp only at hok ⊢
                  bind_step hok (applyClosure_fuel_mono hle')
                  exact hok
          | _ => exact hok
        | boolRec m1 s1 t1 e1 =>
          cases n2 with
          | boolRec m2 s2 t2 e2 =>
            dsimp only at hok ⊢
            bind_as hok sRes := convNeutral_fuel_mono hle'
            cases sRes with
            | none => exact hok
            | some _ =>
              try dsimp only at hok ⊢
              bind_step hok (applyClosure_fuel_mono hle')
              bind_step hok (applyClosure_fuel_mono hle')
              bind_as hok mOk := conv_fuel_mono hle'
              cases mOk with
              | false => exact hok
              | true =>
                try dsimp only at hok ⊢
                bind_step hok (applyClosure_fuel_mono hle')
                bind_step hok (applyClosure_fuel_mono hle')
                bind_step hok (applyClosure_fuel_mono hle')
                bind_as hok tOk := conv_fuel_mono hle'
                cases tOk with
                | false => exact hok
                | true =>
                  try dsimp only at hok ⊢
                  bind_step hok (applyClosure_fuel_mono hle')
                  bind_step hok (applyClosure_fuel_mono hle')
                  bind_step hok (applyClosure_fuel_mono hle')
                  bind_as hok eOk := conv_fuel_mono hle'
                  cases eOk with
                  | false => exact hok
                  | true =>
                    try dsimp only at hok ⊢
                    bind_step hok (applyClosure_fuel_mono hle')
                    exact hok
          | _ => exact hok
        | neverRec m1 s1 =>
          cases n2 with
          | neverRec m2 s2 =>
            dsimp only at hok ⊢
            bind_as hok sRes := convNeutral_fuel_mono hle'
            cases sRes with
            | none => exact hok
            | some _ =>
              try dsimp only at hok ⊢
              bind_step hok (applyClosure_fuel_mono hle')
              bind_step hok (applyClosure_fuel_mono hle')
              bind_as hok mOk := conv_fuel_mono hle'
              cases mOk with
              | false => exact hok
              | true =>
                try dsimp only at hok ⊢
                bind_step hok (applyClosure_fuel_mono hle')
                exact hok
          | _ => exact hok
        | trapAbort r1 c1 =>
          cases n2 with
          | trapAbort r2 c2 =>
            dsimp only at hok ⊢
            split at hok <;> rename_i hNe
            · simp only [hNe, ↓reduceIte]; exact hok
            · simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hok ⊢
              bind_step hok (conv_fuel_mono hle')
              exact hok
          | _ => exact hok
        | tupleProj ix1 ar1 t1 =>
          cases n2 with
          | tupleProj ix2 ar2 t2 =>
            dsimp only at hok ⊢
            split at hok <;> rename_i hNe
            · simp only [hNe, ↓reduceIte]; exact hok
            · simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hok ⊢
              bind_as hok tRes := convNeutral_fuel_mono hle'
              cases tRes with
              | none => exact hok
              | some ty =>
                try dsimp only at hok ⊢
                bind_step hok _root_.id
                cases ‹Val› <;> (try dsimp only at hok ⊢) <;> first
                  | exact hok
                  | (
                    split at hok <;> rename_i hBnd
                    · simp only [hBnd, ↓reduceIte]; exact hok
                    · simp only [hBnd, Bool.false_eq_true,
                        ↓reduceIte] at hok ⊢
                      bind_step hok (evalTupleFieldType_fuel_mono hle')
                      bind_step hok _root_.id
                      exact hok)
          | _ => exact hok
        | baseOf t1 =>
          cases n2 with
          | baseOf t2 =>
            dsimp only at hok ⊢
            bind_as hok tRes := convNeutral_fuel_mono hle'
            cases tRes with
            | none => exact hok
            | some ty => cases ty <;> exact hok
          | _ => exact hok
        | predOf t1 v1 =>
          cases n2 with
          | predOf t2 v2 =>
            dsimp only at hok ⊢
            bind_as hok tRes := convNeutral_fuel_mono hle'
            cases tRes with
            | none => exact hok
            | some ty =>
              cases ty with
              | space n =>
                cases n with
                | zero =>
                  try dsimp only at hok ⊢
                  bind_step hok _root_.id
                  bind_as hok vOk := conv_fuel_mono hle'
                  cases vOk <;> exact hok
                | succ _ => exact hok
              | _ => exact hok
          | _ => exact hok
        | unrefine t1 =>
          cases n2 with
          | unrefine t2 =>
            dsimp only at hok ⊢
            bind_as hok tRes := convNeutral_fuel_mono hle'
            cases tRes with
            | none => exact hok
            | some ty =>
              try dsimp only at hok ⊢
              bind_step hok _root_.id
              exact hok
          | _ => exact hok
        | proofOf t1 =>
          cases n2 with
          | proofOf t2 =>
            dsimp only at hok ⊢
            bind_as hok tRes := convNeutral_fuel_mono hle'
            cases tRes with
            | none => exact hok
            | some ty =>
              try dsimp only at hok ⊢
              bind_step hok (predOfVal_fuel_mono hle')
              exact hok
          | _ => exact hok
        | lower v1 =>
          cases n2 with
          | lower v2 =>
            dsimp only at hok ⊢
            bind_as hok vRes := convNeutral_fuel_mono hle'
            cases vRes with
            | none => exact hok
            | some ty => cases ty <;> exact hok
          | _ => exact hok
        | falseElim p1 =>
          cases n2 with
          | falseElim p2 =>
            dsimp only at hok ⊢
            bind_as hok pOk := conv_fuel_mono hle'
            cases pOk <;> exact hok
          | _ => exact hok
        | divUnchecked op1 ty1 l1 r1 nz1 nov1 =>
          cases n2 with
          | divUnchecked op2 ty2 l2 r2 nz2 nov2 =>
            dsimp only at hok ⊢
            split at hok <;> rename_i hNe
            · simp only [hNe, ↓reduceIte]; exact hok
            · simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hok ⊢
              bind_as hok lOk := conv_fuel_mono hle'
              cases lOk with
              | false => exact hok
              | true =>
                try dsimp only at hok ⊢
                bind_as hok rOk := conv_fuel_mono hle'
                cases rOk with
                | false => exact hok
                | true =>
                  try dsimp only at hok ⊢
                  bind_as hok nzOk := conv_fuel_mono hle'
                  cases nzOk with
                  | false => exact hok
                  | true =>
                    try dsimp only at hok ⊢
                    bind_as hok novOk := conv_fuel_mono hle'
                    cases novOk <;> exact hok
          | _ => exact hok
  termination_by f1
end

/-- Fuel monotonicity for existential clause matching. -/
public theorem anyClauseMatches_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {tyEnv : List Val} {d : Val} {cs : List Val} {b : Bool}
    (hle : f1 ≤ f2)
    (hok : anyClauseMatches f1 prog tyEnv d cs = .ok b) :
    anyClauseMatches f2 prog tyEnv d cs = .ok b :=
  anyClauseMatches_fuel_mono_step (fun h => matchClause_fuel_mono hle h) hok

/-- Fuel monotonicity for universal clause coverage. -/
public theorem allClausesCovered_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {tyEnv : List Val} {srcClauses ds : List Val} {b : Bool}
    (hle : f1 ≤ f2)
    (hok : allClausesCovered f1 prog tyEnv srcClauses ds = .ok b) :
    allClausesCovered f2 prog tyEnv srcClauses ds = .ok b :=
  allClausesCovered_fuel_mono_step (fun h => matchClause_fuel_mono hle h) hok

/-- Fuel monotonicity for base tuple field type conversion. -/
public theorem convBaseFields_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {tyEnv env1 env2 : List Val} {fs1 fs2 : List Term} {b : Bool}
    (hle : f1 ≤ f2)
    (hok : convBaseFields f1 prog tyEnv env1 env2 fs1 fs2 = .ok b) :
    convBaseFields f2 prog tyEnv env1 env2 fs1 fs2 = .ok b :=
  convBaseFields_fuel_mono_step hle (fun h => convBaseType_fuel_mono hle h) hok

/-- Fuel monotonicity for tuple eta conversion. -/
public theorem convTupleEta_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {tyEnv env : List Val} {fields : List Term} {ix arity : Nat}
    {v1 v2 : Val} {b : Bool}
    (hle : f1 ≤ f2)
    (hok : convTupleEta f1 prog tyEnv env fields ix arity v1 v2 = .ok b) :
    convTupleEta f2 prog tyEnv env fields ix arity v1 v2 = .ok b :=
  convTupleEta_fuel_mono_step hle (fun h => conv_fuel_mono hle h) hok

/-- Fuel monotonicity for list conversion. -/
public theorem convValList_fuel_mono {f1 f2 : Nat} {prog : CProgram}
    {tyEnv l1 l2 : List Val} {b : Bool}
    (hle : f1 ≤ f2)
    (hok : convValList f1 prog tyEnv l1 l2 = .ok b) :
    convValList f2 prog tyEnv l1 l2 = .ok b :=
  convValList_fuel_mono_step (fun h => conv_fuel_mono hle h) hok

public theorem eval_opaque_def_neutral {fuel : Nat} {prog : CProgram}
    {env : List Val} {id : Nat} {d : CDef}
    (hDef : prog.defs[id]? = some d)
    (hOpaque : d.unfold = false) :
    eval (fuel + 1) prog env (.defRef id) = .ok (.neu (.defRef id)) := by
  simp [eval, hDef, hOpaque]

public theorem eval_cap_def_neutral {fuel : Nat} {prog : CProgram}
    {env : List Val} {id : Nat} {d : CDef}
    (hDef : prog.defs[id]? = some d)
    (hCap : d.piKind = .cap) :
    eval (fuel + 1) prog env (.defRef id) = .ok (.neu (.defRef id)) := by
  simp only [eval, hDef, hCap]
  have hFalse : (PiKind.cap == PiKind.pure) = false := by decide
  simp [hFalse]

public theorem eval_trapAbort_neutral {fuel : Nat} {prog : CProgram}
    {env : List Val} {reason : CoreTrapReason} {capArg : Term} {cv : Val}
    (hc : eval fuel prog env capArg = .ok cv) :
    eval (fuel + 1) prog env (.trapAbort reason capArg) =
      .ok (.neu (.trapAbort reason cv)) := by
  simp [eval, Bind.bind, Except.bind, hc]

end Proof.Core
