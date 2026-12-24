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
    | space _ | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _ | neverTy
    | capRef _ | pi _ _ _ _ | u64Lit _ | sigma _ _ _ _ | pair _ _ _ _
    | liftTy _ _ | lift _ | prop | isTrue _ | trueIntro =>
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
              | boolTy | boolLit _ | pi _ _ _ _ | lam _ | u64Lit _
              | sigma _ _ _ _ | pair _ _ _ _ | liftTy _ _ | lift _
              | prop | isTrue _ | trueIntro =>
                simp at hok
        | boolTy =>
          simpa [eval] using hok
        | boolLit b =>
          simpa [eval] using hok
        | boolRec motive scrut thenBranch elseBranch =>
          simp only [eval, Bind.bind, Except.bind] at hok ⊢
          cases hS : eval f1' prog env scrut with
          | error e => simp [hS] at hok
          | ok sv =>
            have hS2 := eval_fuel_mono hle' hS
            simp only [hS] at hok
            simp only [hS2]
            cases sv with
            | boolLit b =>
              cases b <;> exact eval_fuel_mono hle' hok
            | neu n =>
              exact hok
            | space _ | cap | u64Ty | unitTy | unitLit | boolTy | neverTy
            | capRef _ | pi _ _ _ _ | lam _ | u64Lit _ | sigma _ _ _ _
            | pair _ _ _ _ | liftTy _ _ | lift _
            | prop | isTrue _ | trueIntro =>
              simp at hok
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
            | space _ | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _
            | neverTy | capRef _ | pi _ _ _ _ | lam _ | u64Lit _
            | sigma _ _ _ _ | pair _ _ _ _ | liftTy _ _ | lift _
            | prop | isTrue _ | trueIntro =>
              simp at hok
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
        | sigma m1 m2 fstTy sndTy =>
          simp only [eval, Bind.bind, Except.bind] at hok ⊢
          cases hF : eval f1' prog env fstTy with
          | error e => simp [hF] at hok
          | ok fv =>
            simp only [hF] at hok
            have hF2 := eval_fuel_mono hle' hF
            simp [hF2, hok]
        | pair m1 m2 fst snd =>
          simp only [eval, Bind.bind, Except.bind] at hok ⊢
          cases hF : eval f1' prog env fst with
          | error e => simp [hF] at hok
          | ok fv =>
            cases hS : eval f1' prog env snd with
            | error e => simp [hF, hS] at hok
            | ok sv =>
              simp only [hF, hS] at hok
              have hF2 := eval_fuel_mono hle' hF
              have hS2 := eval_fuel_mono hle' hS
              simp [hF2, hS2, hok]
        | fst m1 m2 pair =>
          simp only [eval, Bind.bind, Except.bind] at hok ⊢
          cases hP : eval f1' prog env pair with
          | error e => simp [hP] at hok
          | ok pv =>
            simp only [hP] at hok
            have hP2 := eval_fuel_mono hle' hP
            simp [hP2, hok]
        | snd m1 m2 pair =>
          simp only [eval, Bind.bind, Except.bind] at hok ⊢
          cases hP : eval f1' prog env pair with
          | error e => simp [hP] at hok
          | ok pv =>
            simp only [hP] at hok
            have hP2 := eval_fuel_mono hle' hP
            simp [hP2, hok]
        | liftTy delta ty =>
          simp only [eval, Bind.bind, Except.bind] at hok ⊢
          cases hT : eval f1' prog env ty with
          | error e => simp [hT] at hok
          | ok tv =>
            simp only [hT] at hok
            have hT2 := eval_fuel_mono hle' hT
            simp [hT2, hok]
        | lift val =>
          simp only [eval, Bind.bind, Except.bind] at hok ⊢
          cases hV : eval f1' prog env val with
          | error e => simp [hV] at hok
          | ok vv =>
            simp only [hV] at hok
            have hV2 := eval_fuel_mono hle' hV
            simp [hV2, hok]
        | lower val =>
          simp only [eval, Bind.bind, Except.bind] at hok ⊢
          cases hV : eval f1' prog env val with
          | error e => simp [hV] at hok
          | ok vv =>
            simp only [hV] at hok
            have hV2 := eval_fuel_mono hle' hV
            simp [hV2, hok]
        | prop =>
          simpa [eval] using hok
        | isTrue c =>
          simp only [eval, Bind.bind, Except.bind] at hok ⊢
          cases hC : eval f1' prog env c with
          | error e => simp [hC] at hok
          | ok cv =>
            simp only [hC] at hok
            have hC2 := eval_fuel_mono hle' hC
            simp [hC2, hok]
        | trueIntro =>
          simpa [eval] using hok
        | divUnchecked l r p =>
          simp only [eval, Bind.bind, Except.bind] at hok ⊢
          cases hL : eval f1' prog env l with
          | error e => simp [hL] at hok
          | ok lv =>
            cases hR : eval f1' prog env r with
            | error e => simp [hL, hR] at hok
            | ok rv =>
              cases hP : eval f1' prog env p with
              | error e => simp [hL, hR, hP] at hok
              | ok pv =>
                have hL2 := eval_fuel_mono hle' hL
                have hR2 := eval_fuel_mono hle' hR
                have hP2 := eval_fuel_mono hle' hP
                simp only [hL, hR, hP] at hok
                simp only [hL2, hR2, hP2]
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
        | boolTy => simpa [quote] using hok
        | boolLit _ => simpa [quote] using hok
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
        | sigma m1 m2 fstTy sndCl =>
          simp only [quote, Bind.bind, Except.bind] at hok ⊢
          cases hFst : quote f1' prog lvl fstTy with
          | error e => simp [hFst] at hok
          | ok qFst =>
            cases hSndV : applyClosure f1' prog sndCl (.neu (.var lvl)) with
            | error e => simp [hFst, hSndV] at hok
            | ok sndVal =>
              cases hSnd : quote f1' prog (lvl + 1) sndVal with
              | error e => simp [hFst, hSndV, hSnd] at hok
              | ok qSnd =>
                simp only [hFst, hSndV, hSnd, Except.ok.injEq] at hok
                subst hok
                have hFst2 := quote_fuel_mono hle' hFst
                have hSndV2 := applyClosure_fuel_mono hle' hSndV
                have hSnd2 := quote_fuel_mono hle' hSnd
                simp [hFst2, hSndV2, hSnd2]
        | pair m1 m2 fst snd =>
          simp only [quote, Bind.bind, Except.bind] at hok ⊢
          cases hFst : quote f1' prog lvl fst with
          | error e => simp [hFst] at hok
          | ok qFst =>
            cases hSnd : quote f1' prog lvl snd with
            | error e => simp [hFst, hSnd] at hok
            | ok qSnd =>
              simp only [hFst, hSnd, Except.ok.injEq] at hok
              subst hok
              have hFst2 := quote_fuel_mono hle' hFst
              have hSnd2 := quote_fuel_mono hle' hSnd
              simp [hFst2, hSnd2]
        | liftTy delta ty =>
          simp only [quote, Bind.bind, Except.bind] at hok ⊢
          cases hTy : quote f1' prog lvl ty with
          | error e => simp [hTy] at hok
          | ok qTy =>
            simp only [hTy, Except.ok.injEq] at hok
            subst hok
            have hTy2 := quote_fuel_mono hle' hTy
            simp [hTy2]
        | lift val =>
          simp only [quote, Bind.bind, Except.bind] at hok ⊢
          cases hVal : quote f1' prog lvl val with
          | error e => simp [hVal] at hok
          | ok qVal =>
            simp only [hVal, Except.ok.injEq] at hok
            subst hok
            have hVal2 := quote_fuel_mono hle' hVal
            simp [hVal2]
        | prop => simpa [quote] using hok
        | isTrue c =>
          simp only [quote, Bind.bind, Except.bind] at hok ⊢
          cases hC : quote f1' prog lvl c with
          | error e => simp [hC] at hok
          | ok qc =>
            simp only [hC, Except.ok.injEq] at hok
            subst hok
            have hC2 := quote_fuel_mono hle' hC
            simp [hC2]
        | trueIntro => simpa [quote] using hok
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
        | boolRec motive scrut thenBranch elseBranch =>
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
                cases hT :
                    applyClosure f1' prog thenBranch (.neu (.var lvl)) with
                | error e => simp [hM, hQM, hQS, hT] at hok
                | ok tVal =>
                  cases hQT : quote f1' prog (lvl + 1) tVal with
                  | error e => simp [hM, hQM, hQS, hT, hQT] at hok
                  | ok qT =>
                    cases hE :
                        applyClosure f1' prog elseBranch (.neu (.var lvl)) with
                    | error e => simp [hM, hQM, hQS, hT, hQT, hE] at hok
                    | ok eVal =>
                      cases hQE : quote f1' prog (lvl + 1) eVal with
                      | error e => simp [hM, hQM, hQS, hT, hQT, hE, hQE] at hok
                      | ok qE =>
                        simp only [hM, hQM, hQS, hT, hQT, hE, hQE,
                          Except.ok.injEq] at hok
                        subst hok
                        have hM2 := applyClosure_fuel_mono hle' hM
                        have hQM2 := quote_fuel_mono hle' hQM
                        have hQS2 := quoteNeutral_fuel_mono hle' hQS
                        have hT2 := applyClosure_fuel_mono hle' hT
                        have hQT2 := quote_fuel_mono hle' hQT
                        have hE2 := applyClosure_fuel_mono hle' hE
                        have hQE2 := quote_fuel_mono hle' hQE
                        simp [hM2, hQM2, hQS2, hT2, hQT2, hE2, hQE2]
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
        | fst m1 m2 pair =>
          simp only [quoteNeutral, Bind.bind, Except.bind] at hok ⊢
          cases hP : quoteNeutral f1' prog lvl pair with
          | error e => simp [hP] at hok
          | ok qP =>
            simp only [hP, Except.ok.injEq] at hok
            subst hok
            have hP2 := quoteNeutral_fuel_mono hle' hP
            simp [hP2]
        | snd m1 m2 pair =>
          simp only [quoteNeutral, Bind.bind, Except.bind] at hok ⊢
          cases hP : quoteNeutral f1' prog lvl pair with
          | error e => simp [hP] at hok
          | ok qP =>
            simp only [hP, Except.ok.injEq] at hok
            subst hok
            have hP2 := quoteNeutral_fuel_mono hle' hP
            simp [hP2]
        | lower val =>
          simp only [quoteNeutral, Bind.bind, Except.bind] at hok ⊢
          cases hV : quoteNeutral f1' prog lvl val with
          | error e => simp [hV] at hok
          | ok qV =>
            simp only [hV, Except.ok.injEq] at hok
            subst hok
            have hV2 := quoteNeutral_fuel_mono hle' hV
            simp [hV2]
        | divUnchecked l r p =>
          simp only [quoteNeutral, Bind.bind, Except.bind] at hok ⊢
          cases hL : quote f1' prog lvl l with
          | error e => simp [hL] at hok
          | ok qL =>
            cases hR : quote f1' prog lvl r with
            | error e => simp [hL, hR] at hok
            | ok qR =>
              cases hP : quote f1' prog lvl p with
              | error e => simp [hL, hR, hP] at hok
              | ok qP =>
                simp only [hL, hR, hP, Except.ok.injEq] at hok
                subst hok
                have hL2 := quote_fuel_mono hle' hL
                have hR2 := quote_fuel_mono hle' hR
                have hP2 := quote_fuel_mono hle' hP
                simp [hL2, hR2, hP2]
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
        by_cases hIsTrue : ∃ c, ty = .isTrue c
        · rcases hIsTrue with ⟨c, rfl⟩
          simpa [conv] using hok
        · by_cases hPi : ∃ k m d c, ty = .pi k m d c
          · rcases hPi with ⟨k, m, d, cod, rfl⟩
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
          · by_cases hSig : ∃ m1 m2 f s, ty = .sigma m1 m2 f s
            · rcases hSig with ⟨m1, m2, fstTy, sndCl, rfl⟩
              simp only [conv, Bind.bind, Except.bind] at hok ⊢
              cases hL1 : fstVal m1 m2 v1 with
              | error e => simp [hL1] at hok
              | ok l1 =>
                cases hR1 : fstVal m1 m2 v2 with
                | error e => simp [hL1, hR1] at hok
                | ok r1 =>
                  simp only [hL1, hR1] at hok
                  cases hOk1 : conv f1' prog lvl fstTy l1 r1 with
                  | error e => simp [hOk1] at hok
                  | ok ok1 =>
                    simp only [hOk1] at hok
                    have hOk1' := conv_fuel_mono hle' hOk1
                    simp only [hOk1']
                    cases ok1 with
                    | false => simpa using hok
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        at hok ⊢
                      cases hSndTy : applyClosure f1' prog sndCl l1 with
                      | error e => simp [hSndTy] at hok
                      | ok sndTy =>
                        cases hL2 : sndVal m1 m2 v1 with
                        | error e => simp [hSndTy, hL2] at hok
                        | ok l2 =>
                          cases hR2 : sndVal m1 m2 v2 with
                          | error e => simp [hSndTy, hL2, hR2] at hok
                          | ok r2 =>
                            simp only [hSndTy, hL2, hR2] at hok
                            have hSndTy' := applyClosure_fuel_mono hle' hSndTy
                            simp only [hSndTy']
                            exact conv_fuel_mono hle' hok
            · by_cases hLift : ∃ d t, ty = .liftTy d t
              · rcases hLift with ⟨d, innerTy, rfl⟩
                simp only [conv, Bind.bind, Except.bind] at hok ⊢
                cases hL1 : lowerVal v1 with
                | error e => simp [hL1] at hok
                | ok l1 =>
                  cases hR1 : lowerVal v2 with
                  | error e => simp [hL1, hR1] at hok
                  | ok r1 =>
                    simp only [hL1, hR1] at hok
                    exact conv_fuel_mono hle' hok
              · have hUnit1 :
                    conv (f1' + 1) prog lvl ty v1 v2 =
                      conv (f1' + 1) prog lvl .unitTy v1 v2 := by
                  cases ty <;> first
                    | exact absurd ⟨_, rfl⟩ hIsTrue
                    | exact absurd ⟨_, _, _, _, rfl⟩ hPi
                    | exact absurd ⟨_, _, _, _, rfl⟩ hSig
                    | exact absurd ⟨_, _, rfl⟩ hLift
                    | (unfold conv; rfl)
                have hUnit2 :
                    conv (f2' + 1) prog lvl ty v1 v2 =
                      conv (f2' + 1) prog lvl .unitTy v1 v2 := by
                  cases ty <;> first
                    | exact absurd ⟨_, rfl⟩ hIsTrue
                    | exact absurd ⟨_, _, _, _, rfl⟩ hPi
                    | exact absurd ⟨_, _, _, _, rfl⟩ hSig
                    | exact absurd ⟨_, _, rfl⟩ hLift
                    | (unfold conv; rfl)
                rw [hUnit1] at hok
                rw [hUnit2]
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
            | boolTy =>
              cases v2 <;> simpa using hok
            | boolLit _ =>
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
              | space _ | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _
              | neverTy | capRef _ | lam _ | u64Lit _ | sigma _ _ _ _
              | pair _ _ _ _ | liftTy _ _ | lift _ | prop | isTrue _ | trueIntro
              | neu _ =>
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
              | space _ | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _
              | neverTy | capRef _ | pi _ _ _ _ | u64Lit _ | sigma _ _ _ _
              | pair _ _ _ _ | liftTy _ _ | lift _ | prop | isTrue _ | trueIntro
              | neu _ =>
                simpa using hok
            | sigma m1a m2a f1 s1 =>
              cases v2 with
              | sigma m1b m2b f2 s2 =>
                dsimp only [Bind.bind, Except.bind] at hok ⊢
                split at hok <;> rename_i hNe
                · simp only [hNe, ↓reduceIte]
                  exact hok
                · simp only [hNe, Bool.false_eq_true, ↓reduceIte]
                  cases hFst : conv f1' prog lvl (.space 0) f1 f2 with
                  | error e => simp [hFst] at hok
                  | ok fstOk =>
                    simp only [hFst] at hok
                    have hFst2 := conv_fuel_mono hle' hFst
                    simp only [hFst2]
                    cases fstOk with
                    | false => simpa using hok
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true,
                        ↓reduceIte] at hok ⊢
                      cases hS1 :
                          applyClosure f1' prog s1 (.neu (.var lvl)) with
                      | error e => simp [hS1] at hok
                      | ok snd1 =>
                        cases hS2 :
                            applyClosure f1' prog s2 (.neu (.var lvl)) with
                        | error e => simp [hS1, hS2] at hok
                        | ok snd2 =>
                          simp only [hS1, hS2] at hok
                          have hS1' := applyClosure_fuel_mono hle' hS1
                          have hS2' := applyClosure_fuel_mono hle' hS2
                          simp only [hS1', hS2']
                          exact conv_fuel_mono hle' hok
              | space _ | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _
              | neverTy | capRef _ | pi _ _ _ _ | lam _ | u64Lit _
              | pair _ _ _ _ | liftTy _ _ | lift _ | prop | isTrue _ | trueIntro
              | neu _ =>
                simpa using hok
            | pair m1a m2a a1 b1 =>
              cases v2 with
              | pair m1b m2b a2 b2 =>
                dsimp only [Bind.bind, Except.bind] at hok ⊢
                split at hok <;> rename_i hNe
                · simp only [hNe, ↓reduceIte]
                  exact hok
                · simp only [hNe, Bool.false_eq_true, ↓reduceIte]
                  cases hA : conv f1' prog lvl (.space 0) a1 a2 with
                  | error e => simp [hA] at hok
                  | ok ok1 =>
                    simp only [hA] at hok
                    have hA2 := conv_fuel_mono hle' hA
                    simp only [hA2]
                    cases ok1 with
                    | false => simpa using hok
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true,
                        ↓reduceIte] at hok ⊢
                      exact conv_fuel_mono hle' hok
              | space _ | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _
              | neverTy | capRef _ | pi _ _ _ _ | lam _ | u64Lit _
              | sigma _ _ _ _ | liftTy _ _ | lift _ | prop | isTrue _
              | trueIntro | neu _ =>
                simpa using hok
            | liftTy d1 t1 =>
              cases v2 with
              | liftTy d2 t2 =>
                dsimp only at hok ⊢
                split at hok <;> rename_i hNe
                · simp only [hNe, ↓reduceIte]
                  exact hok
                · simp only [hNe, Bool.false_eq_true, ↓reduceIte]
                  exact conv_fuel_mono hle' hok
              | space _ | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _
              | neverTy | capRef _ | pi _ _ _ _ | lam _ | u64Lit _
              | sigma _ _ _ _ | pair _ _ _ _ | lift _ | prop | isTrue _
              | trueIntro | neu _ =>
                simpa using hok
            | lift a1 =>
              cases v2 with
              | lift a2 =>
                exact conv_fuel_mono hle' hok
              | space _ | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _
              | neverTy | capRef _ | pi _ _ _ _ | lam _ | u64Lit _
              | sigma _ _ _ _ | pair _ _ _ _ | liftTy _ _ | prop | isTrue _
              | trueIntro | neu _ =>
                simpa using hok
            | prop =>
              cases v2 <;> simpa using hok
            | isTrue c1 =>
              cases v2 with
              | isTrue c2 =>
                exact conv_fuel_mono hle' hok
              | space _ | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _
              | neverTy | capRef _ | pi _ _ _ _ | lam _ | u64Lit _
              | sigma _ _ _ _ | pair _ _ _ _ | liftTy _ _ | lift _ | prop
              | trueIntro | neu _ =>
                simpa using hok
            | trueIntro =>
              cases v2 <;> simpa using hok
            | neu n1 =>
              cases v2 with
              | neu n2 =>
                exact convNeutral_fuel_mono hle' hok
              | space _ | cap | u64Ty | unitTy | unitLit | boolTy | boolLit _
              | neverTy | capRef _ | pi _ _ _ _ | lam _ | u64Lit _
              | sigma _ _ _ _ | pair _ _ _ _ | liftTy _ _ | lift _
              | prop | isTrue _ | trueIntro =>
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
          | boolRec _ _ _ _ | neverRec _ _ | trapAbort _ _ | fst _ _ _
          | snd _ _ _ | lower _ | divUnchecked _ _ _ =>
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
          | var _ | defRef _ | app _ _ | unitRec _ _ _ | boolRec _ _ _ _
          | neverRec _ _ | trapAbort _ _ | fst _ _ _ | snd _ _ _ | lower _
          | divUnchecked _ _ _ =>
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
          | var _ | defRef _ | app _ _ | primBin _ _ _ _ | boolRec _ _ _ _
          | neverRec _ _ | trapAbort _ _ | fst _ _ _ | snd _ _ _ | lower _
          | divUnchecked _ _ _ =>
            simpa [convNeutral] using hok
        | boolRec m1 s1 t1 e1 =>
          cases n2 with
          | boolRec m2 s2 t2 e2 =>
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
                        cases hT1 :
                            applyClosure f1' prog t1 (.neu (.var lvl)) with
                        | error e => simp [hT1] at hok
                        | ok tv1 =>
                          cases hT2 :
                              applyClosure f1' prog t2 (.neu (.var lvl)) with
                          | error e => simp [hT1, hT2] at hok
                          | ok tv2 =>
                            simp only [hT1, hT2] at hok
                            have hT1' := applyClosure_fuel_mono hle' hT1
                            have hT2' := applyClosure_fuel_mono hle' hT2
                            simp only [hT1', hT2']
                            cases hT :
                                conv f1' prog (lvl + 1) (.space 0) tv1 tv2 with
                            | error e => simp [hT] at hok
                            | ok tOk =>
                              simp only [hT] at hok
                              have hT' := conv_fuel_mono hle' hT
                              simp only [hT']
                              cases tOk with
                              | false => simpa using hok
                              | true =>
                                simp only [Bool.not_true, Bool.false_eq_true,
                                  ↓reduceIte] at hok ⊢
                                cases hE1 :
                                    applyClosure f1' prog e1
                                      (.neu (.var lvl)) with
                                | error e => simp [hE1] at hok
                                | ok ev1 =>
                                  cases hE2 :
                                      applyClosure f1' prog e2
                                        (.neu (.var lvl)) with
                                  | error e => simp [hE1, hE2] at hok
                                  | ok ev2 =>
                                    simp only [hE1, hE2] at hok
                                    have hE1' :=
                                      applyClosure_fuel_mono hle' hE1
                                    have hE2' :=
                                      applyClosure_fuel_mono hle' hE2
                                    simp only [hE1', hE2']
                                    exact conv_fuel_mono hle' hok
          | var _ | defRef _ | app _ _ | primBin _ _ _ _ | unitRec _ _ _
          | neverRec _ _ | trapAbort _ _ | fst _ _ _ | snd _ _ _ | lower _
          | divUnchecked _ _ _ =>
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
          | boolRec _ _ _ _ | trapAbort _ _ | fst _ _ _ | snd _ _ _
          | lower _ | divUnchecked _ _ _ =>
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
          | boolRec _ _ _ _ | neverRec _ _ | fst _ _ _ | snd _ _ _
          | lower _ | divUnchecked _ _ _ =>
            simpa [convNeutral] using hok
        | fst m1a m2a p1 =>
          cases n2 with
          | fst m1b m2b p2 =>
            unfold convNeutral at hok ⊢
            dsimp only at hok ⊢
            split at hok <;> rename_i hNe
            · simp only [hNe, ↓reduceIte]
              exact hok
            · simp only [hNe, Bool.false_eq_true, ↓reduceIte]
              exact convNeutral_fuel_mono hle' hok
          | var _ | defRef _ | app _ _ | primBin _ _ _ _ | unitRec _ _ _
          | boolRec _ _ _ _ | neverRec _ _ | trapAbort _ _ | snd _ _ _
          | lower _ | divUnchecked _ _ _ =>
            simpa [convNeutral] using hok
        | snd m1a m2a p1 =>
          cases n2 with
          | snd m1b m2b p2 =>
            unfold convNeutral at hok ⊢
            dsimp only at hok ⊢
            split at hok <;> rename_i hNe
            · simp only [hNe, ↓reduceIte]
              exact hok
            · simp only [hNe, Bool.false_eq_true, ↓reduceIte]
              exact convNeutral_fuel_mono hle' hok
          | var _ | defRef _ | app _ _ | primBin _ _ _ _ | unitRec _ _ _
          | boolRec _ _ _ _ | neverRec _ _ | trapAbort _ _ | fst _ _ _
          | lower _ | divUnchecked _ _ _ =>
            simpa [convNeutral] using hok
        | lower v1 =>
          cases n2 with
          | lower v2 =>
            unfold convNeutral at hok ⊢
            exact convNeutral_fuel_mono hle' hok
          | var _ | defRef _ | app _ _ | primBin _ _ _ _ | unitRec _ _ _
          | boolRec _ _ _ _ | neverRec _ _ | trapAbort _ _ | fst _ _ _
          | snd _ _ _ | divUnchecked _ _ _ =>
            simpa [convNeutral] using hok
        | divUnchecked l1 r1 p1 =>
          cases n2 with
          | divUnchecked l2 r2 p2 =>
            simp only [convNeutral, Bind.bind, Except.bind] at hok ⊢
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
                exact conv_fuel_mono hle' hok
          | var _ | defRef _ | app _ _ | primBin _ _ _ _ | unitRec _ _ _
          | boolRec _ _ _ _ | neverRec _ _ | trapAbort _ _ | fst _ _ _
          | snd _ _ _ | lower _ =>
            simpa [convNeutral] using hok
  termination_by f1
end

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
