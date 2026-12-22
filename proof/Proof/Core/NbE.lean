module

public import Fun.Core.NbE

namespace Proof.Core

open Fun.Core

mutual
  /-- Fuel monotonicity for closure application. -/
  public theorem applyClosure_fuel_mono {f1 f2 : Nat} {prog : CProgram}
      {cl : Closure} {arg v : Val}
      (hle : f1 ≤ f2)
      (hok : applyClosure f1 prog cl arg = .ok v) :
      applyClosure f2 prog cl arg = .ok v := by
    cases f1 with
    | zero =>
      simp [applyClosure] at hok
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        have hle' : f1' ≤ f2' := by omega
        simp only [applyClosure] at hok ⊢
        exact eval_fuel_mono hle' hok
  termination_by (f1, 0)

  /-- Fuel monotonicity for semantic value application. -/
  public theorem applyVal_fuel_mono {f1 f2 : Nat} {prog : CProgram}
      {fn arg v : Val}
      (hle : f1 ≤ f2)
      (hok : applyVal f1 prog fn arg = .ok v) :
      applyVal f2 prog fn arg = .ok v := by
    cases fn with
    | lam cl =>
      simp only [applyVal] at hok ⊢
      exact applyClosure_fuel_mono hle hok
    | neu n =>
      simpa [applyVal] using hok
    | space _ | cap | u64Ty | unitTy | unitLit | neverTy | capRef _
    | pi _ _ _ _ | u64Lit _ =>
      simp [applyVal] at hok
  termination_by (f1, 1)

  /-- Fuel monotonicity for the core NbE evaluator. -/
  public theorem eval_fuel_mono {f1 f2 : Nat} {prog : CProgram}
      {env : List Val} {t : Term} {v : Val}
      (hle : f1 ≤ f2)
      (hok : eval f1 prog env t = .ok v) :
      eval f2 prog env t = .ok v := by
    cases f1 with
    | zero =>
      simp [eval] at hok
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        have hle' : f1' ≤ f2' := by omega
        cases t with
        | space lvl =>
          simpa [eval] using hok
        | cap =>
          simpa [eval] using hok
        | u64Ty =>
          simpa [eval] using hok
        | unitTy =>
          simpa [eval] using hok
        | unitLit =>
          simpa [eval] using hok
        | unitRec motive scrut body =>
          simp only [eval, Bind.bind, Except.bind] at hok ⊢
          cases hS : eval f1' prog env scrut with
          | error e => simp [hS] at hok
          | ok sv =>
            cases hB : eval f1' prog env body with
            | error e => simp [hS, hB] at hok
            | ok bv =>
              have hS2 := eval_fuel_mono hle' hS
              have hB2 := eval_fuel_mono hle' hB
              simp only [hS, hB] at hok
              simp only [hS2, hB2]
              cases sv with
              | unitLit => exact hok
              | neu n => exact hok
              | space _ | cap | u64Ty | unitTy | neverTy | capRef _
              | pi _ _ _ _ | lam _ | u64Lit _ => simp at hok
        | neverTy =>
          simpa [eval] using hok
        | neverRec motive scrut =>
          simp only [eval, Bind.bind, Except.bind] at hok ⊢
          cases hS : eval f1' prog env scrut with
          | error e => simp [hS] at hok
          | ok sv =>
            have hS2 := eval_fuel_mono hle' hS
            simp only [hS] at hok
            simp only [hS2]
            cases sv with
            | neu n => exact hok
            | space _ | cap | u64Ty | unitTy | unitLit | neverTy | capRef _
            | pi _ _ _ _ | lam _ | u64Lit _ => simp at hok
        | trapAbort reason capArg =>
          simp only [eval, Bind.bind, Except.bind] at hok ⊢
          cases hC : eval f1' prog env capArg with
          | error e => simp [hC] at hok
          | ok cv =>
            have hC2 := eval_fuel_mono hle' hC
            simp only [hC] at hok
            simp only [hC2]
            exact hok
        | ann term _ =>
          simp only [eval] at hok ⊢
          exact eval_fuel_mono hle' hok
        | capRef capId =>
          simpa [eval] using hok
        | pi kind mult dom cod =>
          simp only [eval, Bind.bind, Except.bind] at hok ⊢
          cases hDom : eval f1' prog env dom with
          | error e =>
            simp [hDom] at hok
          | ok dv =>
            simp [hDom] at hok
            have hDom2 := eval_fuel_mono hle' hDom
            simp [hDom2, hok]
        | lam body =>
          simpa [eval] using hok
        | app fn arg =>
          simp only [eval, Bind.bind, Except.bind] at hok ⊢
          cases hFn : eval f1' prog env fn with
          | error e =>
            simp [hFn] at hok
          | ok fnVal =>
            cases hArg : eval f1' prog env arg with
            | error e =>
              simp [hFn, hArg] at hok
            | ok argVal =>
              have hFn2 := eval_fuel_mono hle' hFn
              have hArg2 := eval_fuel_mono hle' hArg
              simp only [hFn, hArg] at hok
              simp only [hFn2, hArg2]
              exact applyVal_fuel_mono hle' hok
        | var ix =>
          simpa [eval] using hok
        | defRef id =>
          simp only [eval] at hok ⊢
          cases hDef : prog.defs[id]? with
          | none =>
            simp [hDef] at hok
          | some d =>
            simp only [hDef] at hok ⊢
            split at hok <;> rename_i hCond
            · simp only [hCond, ↓reduceIte]
              exact eval_fuel_mono hle' hok
            · simp [hCond, hok]
        | letIn mult ty val body =>
          simp only [eval, Bind.bind, Except.bind] at hok ⊢
          cases hVal : eval f1' prog env val with
          | error e =>
            simp [hVal] at hok
          | ok w =>
            simp only [hVal] at hok
            have hVal2 := eval_fuel_mono hle' hVal
            simp only [hVal2]
            exact eval_fuel_mono hle' hok
        | u64Lit value =>
          simpa [eval] using hok
        | primBin op left right capArg =>
          simp only [eval, Bind.bind, Except.bind] at hok ⊢
          cases hL : eval f1' prog env left with
          | error e =>
            simp [hL] at hok
          | ok lv =>
            cases hR : eval f1' prog env right with
            | error e =>
              simp [hL, hR] at hok
            | ok rv =>
              have hL2 := eval_fuel_mono hle' hL
              have hR2 := eval_fuel_mono hle' hR
              simp only [hL, hR] at hok
              simp only [hL2, hR2]
              cases capArg with
              | none =>
                exact hok
              | some c =>
                cases hC : eval f1' prog env c with
                | error e =>
                  simp [hC] at hok
                | ok cv =>
                  have hC2 := eval_fuel_mono hle' hC
                  simp only [hC] at hok
                  simp only [hC2]
                  exact hok
  termination_by (f1, 0)
end

mutual
  /-- Fuel monotonicity for NbE quotation. -/
  public theorem quote_fuel_mono {f1 f2 : Nat} {prog : CProgram}
      {lvl : Nat} {v : Val} {t : Term}
      (hle : f1 ≤ f2)
      (hok : quote f1 prog lvl v = .ok t) :
      quote f2 prog lvl v = .ok t := by
    cases f1 with
    | zero =>
      simp [quote] at hok
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        have hle' : f1' ≤ f2' := by omega
        cases v with
        | space n => simpa [quote] using hok
        | cap => simpa [quote] using hok
        | u64Ty => simpa [quote] using hok
        | unitTy => simpa [quote] using hok
        | unitLit => simpa [quote] using hok
        | neverTy => simpa [quote] using hok
        | capRef capId => simpa [quote] using hok
        | u64Lit value => simpa [quote] using hok
        | pi kind mult dom cod =>
          simp only [quote, Bind.bind, Except.bind] at hok ⊢
          cases hDom : quote f1' prog lvl dom with
          | error e => simp [hDom] at hok
          | ok qDom =>
            cases hBody : applyClosure f1' prog cod (.neu (.var lvl)) with
            | error e => simp [hDom, hBody] at hok
            | ok bodyVal =>
              cases hCod : quote f1' prog (lvl + 1) bodyVal with
              | error e => simp [hDom, hBody, hCod] at hok
              | ok qCod =>
                simp only [hDom, hBody, hCod, Except.ok.injEq] at hok
                subst hok
                have hDom2 := quote_fuel_mono hle' hDom
                have hBody2 := applyClosure_fuel_mono hle' hBody
                have hCod2 := quote_fuel_mono hle' hCod
                simp [hDom2, hBody2, hCod2]
        | lam cl =>
          simp only [quote, Bind.bind, Except.bind] at hok ⊢
          cases hBody : applyClosure f1' prog cl (.neu (.var lvl)) with
          | error e => simp [hBody] at hok
          | ok bodyVal =>
            cases hQ : quote f1' prog (lvl + 1) bodyVal with
            | error e => simp [hBody, hQ] at hok
            | ok qBody =>
              simp only [hBody, hQ, Except.ok.injEq] at hok
              subst hok
              have hBody2 := applyClosure_fuel_mono hle' hBody
              have hQ2 := quote_fuel_mono hle' hQ
              simp [hBody2, hQ2]
        | neu n =>
          simp only [quote] at hok ⊢
          exact quoteNeutral_fuel_mono hle' hok
  termination_by f1

  /-- Fuel monotonicity for neutral quotation. -/
  public theorem quoteNeutral_fuel_mono {f1 f2 : Nat} {prog : CProgram}
      {lvl : Nat} {n : Neutral} {t : Term}
      (hle : f1 ≤ f2)
      (hok : quoteNeutral f1 prog lvl n = .ok t) :
      quoteNeutral f2 prog lvl n = .ok t := by
    cases f1 with
    | zero =>
      simp [quoteNeutral] at hok
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        have hle' : f1' ≤ f2' := by omega
        cases n with
        | var varLvl => simpa [quoteNeutral] using hok
        | defRef id => simpa [quoteNeutral] using hok
        | app fn arg =>
          simp only [quoteNeutral, Bind.bind, Except.bind] at hok ⊢
          cases hFn : quoteNeutral f1' prog lvl fn with
          | error e => simp [hFn] at hok
          | ok qFn =>
            cases hArg : quote f1' prog lvl arg with
            | error e => simp [hFn, hArg] at hok
            | ok qArg =>
              simp only [hFn, hArg, Except.ok.injEq] at hok
              subst hok
              have hFn2 := quoteNeutral_fuel_mono hle' hFn
              have hArg2 := quote_fuel_mono hle' hArg
              simp [hFn2, hArg2]
        | primBin op left right capArg =>
          simp only [quoteNeutral, Bind.bind, Except.bind] at hok ⊢
          cases hL : quote f1' prog lvl left with
          | error e => simp [hL] at hok
          | ok qL =>
            cases hR : quote f1' prog lvl right with
            | error e => simp [hL, hR] at hok
            | ok qR =>
              have hL2 := quote_fuel_mono hle' hL
              have hR2 := quote_fuel_mono hle' hR
              simp only [hL, hR] at hok
              simp only [hL2, hR2]
              cases capArg with
              | none => exact hok
              | some c =>
                cases hC : quote f1' prog lvl c with
                | error e => simp [hC] at hok
                | ok qC =>
                  have hC2 := quote_fuel_mono hle' hC
                  simp only [hC] at hok
                  simp only [hC2]
                  exact hok
        | unitRec motive scrut body =>
          simp only [quoteNeutral, Bind.bind, Except.bind] at hok ⊢
          cases hM : applyClosure f1' prog motive (.neu (.var lvl)) with
          | error e => simp [hM] at hok
          | ok mVal =>
            cases hQM : quote f1' prog (lvl + 1) mVal with
            | error e => simp [hM, hQM] at hok
            | ok qM =>
              cases hQS : quoteNeutral f1' prog lvl scrut with
              | error e => simp [hM, hQM, hQS] at hok
              | ok qS =>
                cases hQB : quote f1' prog lvl body with
                | error e => simp [hM, hQM, hQS, hQB] at hok
                | ok qB =>
                  simp only [hM, hQM, hQS, hQB, Except.ok.injEq] at hok
                  subst hok
                  have hM2 := applyClosure_fuel_mono hle' hM
                  have hQM2 := quote_fuel_mono hle' hQM
                  have hQS2 := quoteNeutral_fuel_mono hle' hQS
                  have hQB2 := quote_fuel_mono hle' hQB
                  simp [hM2, hQM2, hQS2, hQB2]
        | neverRec motive scrut =>
          simp only [quoteNeutral, Bind.bind, Except.bind] at hok ⊢
          cases hM : applyClosure f1' prog motive (.neu (.var lvl)) with
          | error e => simp [hM] at hok
          | ok mVal =>
            cases hQM : quote f1' prog (lvl + 1) mVal with
            | error e => simp [hM, hQM] at hok
            | ok qM =>
              cases hQS : quoteNeutral f1' prog lvl scrut with
              | error e => simp [hM, hQM, hQS] at hok
              | ok qS =>
                simp only [hM, hQM, hQS, Except.ok.injEq] at hok
                subst hok
                have hM2 := applyClosure_fuel_mono hle' hM
                have hQM2 := quote_fuel_mono hle' hQM
                have hQS2 := quoteNeutral_fuel_mono hle' hQS
                simp [hM2, hQM2, hQS2]
        | trapAbort reason capArg =>
          simp only [quoteNeutral, Bind.bind, Except.bind] at hok ⊢
          cases hC : quote f1' prog lvl capArg with
          | error e => simp [hC] at hok
          | ok qC =>
            simp only [hC, Except.ok.injEq] at hok
            subst hok
            have hC2 := quote_fuel_mono hle' hC
            simp [hC2]
  termination_by f1
end

mutual
  /-- Fuel monotonicity for type-directed conversion checking. -/
  public theorem conv_fuel_mono {f1 f2 : Nat} {prog : CProgram}
      {lvl : Nat} {ty v1 v2 : Val} {b : Bool}
      (hle : f1 ≤ f2)
      (hok : conv f1 prog lvl ty v1 v2 = .ok b) :
      conv f2 prog lvl ty v1 v2 = .ok b := by
    cases f1 with
    | zero =>
      simp [conv] at hok
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        have hle' : f1' ≤ f2' := by omega
        cases ty with
        | pi _ _ _ cod =>
          simp only [conv, Bind.bind, Except.bind] at hok ⊢
          cases hCod : applyClosure f1' prog cod (.neu (.var lvl)) with
          | error e => simp [hCod] at hok
          | ok codTy =>
            cases hLhs : applyVal f1' prog v1 (.neu (.var lvl)) with
            | error e => simp [hCod, hLhs] at hok
            | ok lhs =>
              cases hRhs : applyVal f1' prog v2 (.neu (.var lvl)) with
              | error e => simp [hCod, hLhs, hRhs] at hok
              | ok rhs =>
                simp only [hCod, hLhs, hRhs] at hok
                have hCod2 := applyClosure_fuel_mono hle' hCod
                have hLhs2 := applyVal_fuel_mono hle' hLhs
                have hRhs2 := applyVal_fuel_mono hle' hRhs
                simp only [hCod2, hLhs2, hRhs2]
                exact conv_fuel_mono hle' hok
        | space _ | cap | u64Ty | unitTy | unitLit | neverTy | capRef _
        | lam _ | u64Lit _ | neu _ =>
          all_goals
            unfold conv at hok ⊢
            dsimp only at hok ⊢
            cases v1 with
            | space l1 =>
              cases v2 <;> simpa using hok
            | cap =>
              cases v2 <;> simpa using hok
            | u64Ty =>
              cases v2 <;> simpa using hok
            | unitTy =>
              cases v2 <;> simpa using hok
            | unitLit =>
              cases v2 <;> simpa using hok
            | neverTy =>
              cases v2 <;> simpa using hok
            | capRef id1 =>
              cases v2 <;> simpa using hok
            | u64Lit a =>
              cases v2 <;> simpa using hok
            | pi k1 m1 d1 c1 =>
              cases v2 with
              | pi k2 m2 d2 c2 =>
                dsimp only [Bind.bind, Except.bind] at hok ⊢
                split at hok <;> rename_i hNe
                · simp only [hNe, ↓reduceIte]
                  exact hok
                · simp only [hNe, Bool.false_eq_true, ↓reduceIte]
                  cases hDom : conv f1' prog lvl (.space 0) d1 d2 with
                  | error e => simp [hDom] at hok
                  | ok domOk =>
                    simp only [hDom] at hok
                    have hDom2 := conv_fuel_mono hle' hDom
                    simp only [hDom2]
                    cases domOk with
                    | false => simpa using hok
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true,
                        ↓reduceIte] at hok ⊢
                      cases hC1 :
                          applyClosure f1' prog c1 (.neu (.var lvl)) with
                      | error e => simp [hC1] at hok
                      | ok cod1 =>
                        cases hC2 :
                            applyClosure f1' prog c2 (.neu (.var lvl)) with
                        | error e => simp [hC1, hC2] at hok
                        | ok cod2 =>
                          simp only [hC1, hC2] at hok
                          have hC1' := applyClosure_fuel_mono hle' hC1
                          have hC2' := applyClosure_fuel_mono hle' hC2
                          simp only [hC1', hC2']
                          exact conv_fuel_mono hle' hok
              | space _ | cap | u64Ty | unitTy | unitLit | neverTy | capRef _
              | lam _ | u64Lit _ | neu _ =>
                simpa using hok
            | lam c1 =>
              cases v2 with
              | lam c2 =>
                dsimp only [Bind.bind, Except.bind] at hok ⊢
                cases hB1 : applyClosure f1' prog c1 (.neu (.var lvl)) with
                | error e => simp [hB1] at hok
                | ok b1 =>
                  cases hB2 : applyClosure f1' prog c2 (.neu (.var lvl)) with
                  | error e => simp [hB1, hB2] at hok
                  | ok b2 =>
                    simp only [hB1, hB2] at hok
                    have hB1' := applyClosure_fuel_mono hle' hB1
                    have hB2' := applyClosure_fuel_mono hle' hB2
                    simp only [hB1', hB2']
                    exact conv_fuel_mono hle' hok
              | space _ | cap | u64Ty | unitTy | unitLit | neverTy | capRef _
              | pi _ _ _ _ | u64Lit _ | neu _ =>
                simpa using hok
            | neu n1 =>
              cases v2 with
              | neu n2 =>
                exact convNeutral_fuel_mono hle' hok
              | space _ | cap | u64Ty | unitTy | unitLit | neverTy | capRef _
              | pi _ _ _ _ | lam _ | u64Lit _ =>
                simpa using hok
  termination_by f1

  /-- Fuel monotonicity for neutral conversion checking. -/
  public theorem convNeutral_fuel_mono {f1 f2 : Nat} {prog : CProgram}
      {lvl : Nat} {n1 n2 : Neutral} {b : Bool}
      (hle : f1 ≤ f2)
      (hok : convNeutral f1 prog lvl n1 n2 = .ok b) :
      convNeutral f2 prog lvl n1 n2 = .ok b := by
    cases f1 with
    | zero =>
      simp [convNeutral] at hok
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        have hle' : f1' ≤ f2' := by omega
        cases n1 with
        | var l1 =>
          cases n2 <;> simpa [convNeutral] using hok
        | defRef id1 =>
          cases n2 <;> simpa [convNeutral] using hok
        | app fn1 a1 =>
          cases n2 with
          | app fn2 a2 =>
            simp only [convNeutral, Bind.bind, Except.bind] at hok ⊢
            cases hFn : convNeutral f1' prog lvl fn1 fn2 with
            | error e => simp [hFn] at hok
            | ok fnOk =>
              simp only [hFn] at hok
              have hFn2 := convNeutral_fuel_mono hle' hFn
              simp only [hFn2]
              cases fnOk with
              | false => simpa using hok
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  at hok ⊢
                exact conv_fuel_mono hle' hok
          | var _ | defRef _ | primBin _ _ _ _ | unitRec _ _ _
          | neverRec _ _ | trapAbort _ _ =>
            simpa [convNeutral] using hok
        | primBin op1 l1 r1 c1 =>
          cases n2 with
          | primBin op2 l2 r2 c2 =>
            unfold convNeutral at hok ⊢
            dsimp only at hok ⊢
            split at hok <;> rename_i hOp
            · simp only [hOp, ↓reduceIte]
              exact hok
            · simp only [hOp, Bool.false_eq_true, ↓reduceIte,
                Bind.bind, Except.bind] at hok ⊢
              cases hL : conv f1' prog lvl .u64Ty l1 l2 with
              | error e => simp [hL] at hok
              | ok lOk =>
                simp only [hL] at hok
                have hL2 := conv_fuel_mono hle' hL
                simp only [hL2]
                cases lOk with
                | false => simpa using hok
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    at hok ⊢
                  cases hR : conv f1' prog lvl .u64Ty r1 r2 with
                  | error e => simp [hR] at hok
                  | ok rOk =>
                    simp only [hR] at hok
                    have hR2 := conv_fuel_mono hle' hR
                    simp only [hR2]
                    cases rOk with
                    | false => simpa using hok
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true,
                        ↓reduceIte] at hok ⊢
                      cases c1 with
                      | none =>
                        cases c2 <;> simpa using hok
                      | some cv1 =>
                        cases c2 with
                        | none => simpa using hok
                        | some cv2 => exact conv_fuel_mono hle' hok
          | var _ | defRef _ | app _ _ | unitRec _ _ _ | neverRec _ _
          | trapAbort _ _ =>
            simpa [convNeutral] using hok
        | unitRec m1 s1 b1 =>
          cases n2 with
          | unitRec m2 s2 b2 =>
            simp only [convNeutral, Bind.bind, Except.bind] at hok ⊢
            cases hS : convNeutral f1' prog lvl s1 s2 with
            | error e => simp [hS] at hok
            | ok sOk =>
              simp only [hS] at hok
              have hS2 := convNeutral_fuel_mono hle' hS
              simp only [hS2]
              cases sOk with
              | false => simpa using hok
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  at hok ⊢
                cases hM1 : applyClosure f1' prog m1 (.neu (.var lvl)) with
                | error e => simp [hM1] at hok
                | ok mv1 =>
                  cases hM2 : applyClosure f1' prog m2 (.neu (.var lvl)) with
                  | error e => simp [hM1, hM2] at hok
                  | ok mv2 =>
                    simp only [hM1, hM2] at hok
                    have hM1' := applyClosure_fuel_mono hle' hM1
                    have hM2' := applyClosure_fuel_mono hle' hM2
                    simp only [hM1', hM2']
                    cases hM : conv f1' prog (lvl + 1) (.space 0) mv1 mv2 with
                    | error e => simp [hM] at hok
                    | ok mOk =>
                      simp only [hM] at hok
                      have hM' := conv_fuel_mono hle' hM
                      simp only [hM']
                      cases mOk with
                      | false => simpa using hok
                      | true =>
                        simp only [Bool.not_true, Bool.false_eq_true,
                          ↓reduceIte] at hok ⊢
                        exact conv_fuel_mono hle' hok
          | var _ | defRef _ | app _ _ | primBin _ _ _ _ | neverRec _ _
          | trapAbort _ _ =>
            simpa [convNeutral] using hok
        | neverRec m1 s1 =>
          cases n2 with
          | neverRec m2 s2 =>
            simp only [convNeutral, Bind.bind, Except.bind] at hok ⊢
            cases hS : convNeutral f1' prog lvl s1 s2 with
            | error e => simp [hS] at hok
            | ok sOk =>
              simp only [hS] at hok
              have hS2 := convNeutral_fuel_mono hle' hS
              simp only [hS2]
              cases sOk with
              | false => simpa using hok
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  at hok ⊢
                cases hM1 : applyClosure f1' prog m1 (.neu (.var lvl)) with
                | error e => simp [hM1] at hok
                | ok mv1 =>
                  cases hM2 : applyClosure f1' prog m2 (.neu (.var lvl)) with
                  | error e => simp [hM1, hM2] at hok
                  | ok mv2 =>
                    simp only [hM1, hM2] at hok
                    have hM1' := applyClosure_fuel_mono hle' hM1
                    have hM2' := applyClosure_fuel_mono hle' hM2
                    simp only [hM1', hM2']
                    exact conv_fuel_mono hle' hok
          | var _ | defRef _ | app _ _ | primBin _ _ _ _ | unitRec _ _ _
          | trapAbort _ _ =>
            simpa [convNeutral] using hok
        | trapAbort r1 c1 =>
          cases n2 with
          | trapAbort r2 c2 =>
            unfold convNeutral at hok ⊢
            dsimp only at hok ⊢
            split at hok <;> rename_i hR
            · simp only [hR, ↓reduceIte]
              exact hok
            · simp only [hR, Bool.false_eq_true, ↓reduceIte] at hok ⊢
              exact conv_fuel_mono hle' hok
          | var _ | defRef _ | app _ _ | primBin _ _ _ _ | unitRec _ _ _
          | neverRec _ _ =>
            simpa [convNeutral] using hok
  termination_by f1
end

public theorem eval_opaque_def_neutral {fuel : Nat} {prog : CProgram}
    {env : List Val} {id : Nat} {d : CDef}
    (hDef : prog.defs[id]? = some d)
    (hOpaque : d.isExposed = false) :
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

public theorem eval_checkedAdd_neutral {fuel : Nat} {prog : CProgram}
    {env : List Val} {l r c : Term} {lv rv cv : Val}
    (hl : eval fuel prog env l = .ok lv)
    (hr : eval fuel prog env r = .ok rv)
    (hc : eval fuel prog env c = .ok cv) :
    eval (fuel + 1) prog env (.primBin .checkedAdd l r (some c)) =
      .ok (.neu (.primBin .checkedAdd lv rv (some cv))) := by
  simp [eval, Bind.bind, Except.bind, hl, hr, hc]

public theorem eval_checkedDiv_neutral {fuel : Nat} {prog : CProgram}
    {env : List Val} {l r c : Term} {lv rv cv : Val}
    (hl : eval fuel prog env l = .ok lv)
    (hr : eval fuel prog env r = .ok rv)
    (hc : eval fuel prog env c = .ok cv) :
    eval (fuel + 1) prog env (.primBin .checkedDiv l r (some c)) =
      .ok (.neu (.primBin .checkedDiv lv rv (some cv))) := by
  simp [eval, Bind.bind, Except.bind, hl, hr, hc]

public theorem eval_trapAbort_neutral {fuel : Nat} {prog : CProgram}
    {env : List Val} {reason : CoreTrapReason} {capArg : Term} {cv : Val}
    (hc : eval fuel prog env capArg = .ok cv) :
    eval (fuel + 1) prog env (.trapAbort reason capArg) =
      .ok (.neu (.trapAbort reason cv)) := by
  simp [eval, Bind.bind, Except.bind, hc]

end Proof.Core
