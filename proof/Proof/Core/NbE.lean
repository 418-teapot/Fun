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
        cases t <;> dsimp only at hok ⊢ <;> first
          | exact hok
          | exact eval_fuel_mono hle' hok
          | (
            repeat bind_step hok (eval_fuel_mono hle')
            first
              | exact hok
              | exact applyVal_fuel_mono hle' hok
              | exact eval_fuel_mono hle' hok
              | (
                cases ‹Option Term› <;> (try dsimp only at hok ⊢) <;> first
                  | exact hok
                  | (
                    bind_step hok (eval_fuel_mono hle')
                    try bind_step hok _root_.id
                    exact hok)))
          | (
            bind_as hok sv := eval_fuel_mono hle'
            cases sv <;> first
              | exact hok
              | (cases ‹Bool› <;> exact eval_fuel_mono hle' hok))
          | (
            rename_i id
            cases hDef : prog.defs[id]? with
            | none => simp [hDef] at hok
            | some d =>
              simp only [hDef] at hok ⊢
              split at hok <;> rename_i hCond
              · simp only [hCond, ↓reduceIte]
                exact eval_fuel_mono hle' hok
              · simp [hCond, hok])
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
              | bind_step hok (applyClosure_fuel_mono hle'))
            exact hok)
  termination_by f1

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
            first
              | exact hok
              | (
                cases ‹Option Val› <;> (try dsimp only at hok ⊢) <;> first
                  | exact hok
                  | (
                    bind_step hok (quote_fuel_mono hle')
                    try bind_step hok _root_.id
                    exact hok)))
  termination_by f1
end

private theorem conv_fallback_eq {f : Nat} {prog : CProgram}
    {tyEnv : List Val} {ty v1 v2 : Val}
    (h1 : ∀ c, ty ≠ .isTrue c) (h2 : ∀ k m d c, ty ≠ .pi k m d c)
    (h3 : ∀ m1 m2 f s, ty ≠ .sigma m1 m2 f s)
    (h4 : ∀ d t, ty ≠ .liftTy d t) :
    conv (f + 1) prog tyEnv ty v1 v2 =
      conv (f + 1) prog tyEnv .unitTy v1 v2 := by
  cases ty <;> first
    | exact absurd rfl (h1 _) | exact absurd rfl (h2 _ _ _ _)
    | exact absurd rfl (h3 _ _ _ _) | exact absurd rfl (h4 _ _)
    | (unfold conv; rfl)

mutual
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
        by_cases hIsTrue : ∃ c, ty = .isTrue c
        · rcases hIsTrue with ⟨c, rfl⟩
          simpa [conv] using hok
        · by_cases hPi : ∃ k m d c, ty = .pi k m d c
          · rcases hPi with ⟨k, m, d, cod, rfl⟩
            unfold conv at hok ⊢
            dsimp only at hok ⊢
            repeat (first
              | bind_step hok (applyClosure_fuel_mono hle')
              | bind_step hok (applyVal_fuel_mono hle'))
            exact conv_fuel_mono hle' hok
          · by_cases hSig : ∃ m1 m2 f s, ty = .sigma m1 m2 f s
            · rcases hSig with ⟨m1, m2, fstTy, sndCl, rfl⟩
              unfold conv at hok ⊢
              dsimp only at hok ⊢
              bind_step hok _root_.id
              bind_step hok _root_.id
              bind_as hok ok1 := conv_fuel_mono hle'
              cases ok1 with
              | false => exact hok
              | true =>
                try dsimp only at hok ⊢
                bind_step hok (applyClosure_fuel_mono hle')
                bind_step hok _root_.id
                bind_step hok _root_.id
                exact conv_fuel_mono hle' hok
            · by_cases hLift : ∃ d t, ty = .liftTy d t
              · rcases hLift with ⟨d, innerTy, rfl⟩
                unfold conv at hok ⊢
                dsimp only at hok ⊢
                bind_step hok _root_.id
                bind_step hok _root_.id
                exact conv_fuel_mono hle' hok
              · rw [conv_fallback_eq (fun c h => hIsTrue ⟨c, h⟩)
                  (fun k m d c h => hPi ⟨k, m, d, c, h⟩)
                  (fun m1 m2 f s h => hSig ⟨m1, m2, f, s, h⟩)
                  (fun d t h => hLift ⟨d, t, h⟩)] at hok ⊢
                unfold conv at hok ⊢
                cases v1 <;> cases v2 <;> dsimp only at hok ⊢ <;> first
                  | exact hok
                  | exact conv_fuel_mono hle' hok
                  | (
                    repeat bind_step hok (applyClosure_fuel_mono hle')
                    exact conv_fuel_mono hle' hok)
                  | (
                    bind_step hok (convNeutral_fuel_mono hle')
                    exact hok)
                  | (
                    split at hok <;> rename_i hNe
                    · simp only [hNe, ↓reduceIte]; exact hok
                    · simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hok ⊢
                      first
                        | exact conv_fuel_mono hle' hok
                        | (
                          bind_as hok ok1 := conv_fuel_mono hle'
                          cases ok1 with
                          | false => exact hok
                          | true =>
                            try dsimp only at hok ⊢
                            repeat bind_step hok (applyClosure_fuel_mono hle')
                            exact conv_fuel_mono hle' hok))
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
        cases n1 <;> cases n2 <;> (try dsimp only at hok ⊢) <;> first
          | exact hok
          | (
            split at hok <;> rename_i hNe
            · simp only [hNe, ↓reduceIte]; exact hok
            · simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hok ⊢
              first
                | (
                  rename_i id1 id2
                  cases hDef : prog.defs[id1]? with
                  | none => simp [hDef] at hok
                  | some d =>
                    simp only [hDef] at hok ⊢
                    try dsimp only at hok ⊢
                    bind_step hok (eval_fuel_mono hle')
                    exact hok)
                | (
                  bind_step hok (conv_fuel_mono hle')
                  exact hok)
                | (
                  bind_as hok pRes := convNeutral_fuel_mono hle'
                  cases pRes <;> (try dsimp only at hok ⊢) <;> first
                    | exact hok
                    | (
                      cases ‹Val› <;> (try dsimp only at hok ⊢) <;> first
                        | exact hok
                        | (
                          bind_step hok (applyClosure_fuel_mono hle')
                          exact hok)))
                | (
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
                      cases ‹Option Val› with
                      | none => cases ‹Option Val› <;> exact hok
                      | some v1 =>
                        cases ‹Option Val› with
                        | none => exact hok
                        | some v2 =>
                          bind_as hok cOk := conv_fuel_mono hle'
                          cases cOk <;> exact hok))
          | (
            bind_as hok fRes := convNeutral_fuel_mono hle'
            cases fRes with
            | none => exact hok
            | some fTy =>
              cases fTy <;> (try dsimp only at hok ⊢) <;> first
                | exact hok
                | (
                  bind_as hok argOk := conv_fuel_mono hle'
                  cases argOk with
                  | false => exact hok
                  | true =>
                    try dsimp only at hok ⊢
                    bind_step hok (applyClosure_fuel_mono hle')
                    exact hok))
          | (
            bind_as hok sRes := convNeutral_fuel_mono hle'
            cases sRes with
            | none => exact hok
            | some _ =>
              try dsimp only at hok ⊢
              repeat bind_step hok (applyClosure_fuel_mono hle')
              bind_as hok mOk := conv_fuel_mono hle'
              cases mOk with
              | false => exact hok
              | true =>
                try dsimp only at hok ⊢
                first
                  | (
                    bind_step hok (applyClosure_fuel_mono hle')
                    exact hok)
                  | (
                    bind_step hok (applyClosure_fuel_mono hle')
                    bind_as hok bOk := conv_fuel_mono hle'
                    cases bOk with
                    | false => exact hok
                    | true =>
                      try dsimp only at hok ⊢
                      bind_step hok (applyClosure_fuel_mono hle')
                      exact hok)
                  | (
                    repeat bind_step hok (applyClosure_fuel_mono hle')
                    bind_as hok tOk := conv_fuel_mono hle'
                    cases tOk with
                    | false => exact hok
                    | true =>
                      try dsimp only at hok ⊢
                      repeat bind_step hok (applyClosure_fuel_mono hle')
                      bind_as hok eOk := conv_fuel_mono hle'
                      cases eOk with
                      | false => exact hok
                      | true =>
                        try dsimp only at hok ⊢
                        bind_step hok (applyClosure_fuel_mono hle')
                        exact hok))
          | (
            bind_step hok (convNeutral_fuel_mono hle')
            exact hok)
          | (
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
                bind_step hok (conv_fuel_mono hle')
                exact hok)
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
