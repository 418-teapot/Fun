module

public import Fun.Runtime.Eval
public import Proof.Runtime.SmallStep

namespace Proof.Runtime

open Fun.Common
open Fun.Runtime

public inductive RTy where
  | int  (ty : IntType)
  | bool
  | unit
  | pair (t1 t2 : RTy)
  deriving Repr, BEq, DecidableEq

@[expose] public def binOpRetTy (ty : IntType) : RBinOp → RTy
  | .wrappingAdd | .wrappingSub | .wrappingMul
  | .divUnchecked | .remUnchecked => .int ty
  | .eq | .ne | .lt | .le => .bool

public structure FuncSig where
  params : List RTy
  ret    : RTy
  deriving Repr, BEq, DecidableEq

public inductive ValHasType : Value → RTy → Prop where
  | int {v : IntVal} {ty : IntType} :
    v.ty = ty → ValHasType (.int v) (.int ty)
  | bool (b : Bool) : ValHasType (.bool b) .bool
  | unit : ValHasType .unit .unit
  | pair {v1 v2 : Value} {t1 t2 : RTy} :
    ValHasType v1 t1 → ValHasType v2 t2 →
    ValHasType (.pair v1 v2) (.pair t1 t2)

public inductive EnvHasType : List Value → List RTy → Prop where
  | nil : EnvHasType [] []
  | cons {v : Value} {t : RTy} {vs : List Value} {ts : List RTy} :
    ValHasType v t → EnvHasType vs ts → EnvHasType (v :: vs) (t :: ts)

private theorem EnvHasType.length_eq {vs : List Value} {ts : List RTy}
    (h : EnvHasType vs ts) : vs.length = ts.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem EnvHasType.lookup {vs : List Value} {ts : List RTy}
    {idx : Nat} {ty : RTy} (h : EnvHasType vs ts)
    (hGet : ts[idx]? = some ty) :
    ∃ v, vs[idx]? = some v ∧ ValHasType v ty := by
  induction h generalizing idx with
  | nil => simp at hGet
  | cons hv _ ih =>
    cases idx with
    | zero =>
      simp at hGet
      subst hGet
      exact ⟨_, rfl, hv⟩
    | succ n =>
      simp only [List.getElem?_cons_succ] at hGet ⊢
      exact ih hGet

private theorem EnvHasType.append {vs1 vs2 : List Value} {ts1 ts2 : List RTy}
    (h1 : EnvHasType vs1 ts1) (h2 : EnvHasType vs2 ts2) :
    EnvHasType (vs1 ++ vs2) (ts1 ++ ts2) := by
  induction h1 with
  | nil => simpa using h2
  | cons hv _ ih => exact .cons hv ih

private theorem EnvHasType.reverse {vs : List Value} {ts : List RTy}
    (h : EnvHasType vs ts) : EnvHasType vs.reverse ts.reverse := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih =>
    simpa using ih.append (.cons hv .nil)

mutual
  public inductive ExprHasType (sigs : Array FuncSig) (bound : Nat) :
      List RTy → RExpr → RTy → Prop where
    | int {ctx : List RTy} (v : IntVal) :
      ExprHasType sigs bound ctx (.int v) (.int v.ty)
    | bool {ctx : List RTy} (b : Bool) :
      ExprHasType sigs bound ctx (.bool b) .bool
    | unit {ctx : List RTy} :
      ExprHasType sigs bound ctx .unit .unit
    | trap {ctx : List RTy} (t : Trap) (ty : RTy) :
      ExprHasType sigs bound ctx (.trap t) ty
    | var {ctx : List RTy} {idx : Nat} {ty : RTy} :
      ctx[idx]? = some ty →
      ExprHasType sigs bound ctx (.var idx) ty
    | letIn {ctx : List RTy} {val body : RExpr} {t1 t2 : RTy} :
      ExprHasType sigs bound ctx val t1 →
      ExprHasType sigs bound (t1 :: ctx) body t2 →
      ExprHasType sigs bound ctx (.letIn val body) t2
    | seq {ctx : List RTy} {first second : RExpr} {t1 t2 : RTy} :
      ExprHasType sigs bound ctx first t1 →
      ExprHasType sigs bound ctx second t2 →
      ExprHasType sigs bound ctx (.seq first second) t2
    | ifElse {ctx : List RTy} {cond thenBranch elseBranch : RExpr}
        {ty : RTy} :
      ExprHasType sigs bound ctx cond .bool →
      ExprHasType sigs bound ctx thenBranch ty →
      ExprHasType sigs bound ctx elseBranch ty →
      ExprHasType sigs bound ctx (.ifElse cond thenBranch elseBranch) ty
    | bin {ctx : List RTy} {op : RBinOp} {ty : IntType} {l r : RExpr} :
      ExprHasType sigs bound ctx l (.int ty) →
      ExprHasType sigs bound ctx r (.int ty) →
      ExprHasType sigs bound ctx (.bin op l r) (binOpRetTy ty op)
    | call {ctx : List RTy} {targetId : Nat} {args : List RExpr}
        (hBound : targetId ≤ bound) (hSig : targetId < sigs.size) :
      ArgsHasType sigs bound ctx args (sigs[targetId]).params →
      ExprHasType sigs bound ctx (.call targetId args) (sigs[targetId]).ret
    | pair {ctx : List RTy} {a b : RExpr} {t1 t2 : RTy} :
      ExprHasType sigs bound ctx a t1 →
      ExprHasType sigs bound ctx b t2 →
      ExprHasType sigs bound ctx (.pair a b) (.pair t1 t2)
    | fst {ctx : List RTy} {p : RExpr} {t1 t2 : RTy} :
      ExprHasType sigs bound ctx p (.pair t1 t2) →
      ExprHasType sigs bound ctx (.fst p) t1
    | snd {ctx : List RTy} {p : RExpr} {t1 t2 : RTy} :
      ExprHasType sigs bound ctx p (.pair t1 t2) →
      ExprHasType sigs bound ctx (.snd p) t2

  public inductive ArgsHasType (sigs : Array FuncSig) (bound : Nat) :
      List RTy → List RExpr → List RTy → Prop where
    | nil {ctx : List RTy} :
      ArgsHasType sigs bound ctx [] []
    | cons {ctx : List RTy} {a : RExpr} {rest : List RExpr} {t : RTy}
        {ts : List RTy} :
      ExprHasType sigs bound ctx a t →
      ArgsHasType sigs bound ctx rest ts →
      ArgsHasType sigs bound ctx (a :: rest) (t :: ts)
end

private theorem ArgsHasType.length_eq {sigs : Array FuncSig} {bound : Nat}
    {ctx : List RTy} {args : List RExpr} {ts : List RTy}
    (h : ArgsHasType sigs bound ctx args ts) : args.length = ts.length :=
  match args, ts, h with
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ hRest => by simp [ArgsHasType.length_eq hRest]

public structure FuncWellTyped (prog : RProgram) (sigs : Array FuncSig)
    (fid : Nat) (hProg : fid < prog.funcs.size)
    (hSig : fid < sigs.size) : Prop where
  arity_eq : (prog.funcs[fid]).arity = (sigs[fid]).params.length
  body_typed :
    ExprHasType sigs fid (sigs[fid]).params.reverse
      (prog.funcs[fid]).body (sigs[fid]).ret

public structure ProgramTyping (prog : RProgram)
    (sigs : Array FuncSig) : Prop where
  size_eq : prog.funcs.size = sigs.size
  main_lt : prog.mainId < prog.funcs.size
  main_params :
    (sigs[prog.mainId]'(size_eq ▸ main_lt)).params = []
  funcs_typed :
    ∀ (fid : Nat) (hProg : fid < prog.funcs.size),
      FuncWellTyped prog sigs fid hProg (size_eq ▸ hProg)

/-- Well-formedness: `targetId ≤ fid` calls (earlier or self-recursive),
    reversed param de Bruijn binding, typed ops, and zero-arg `main`. -/
public inductive WellFormed (prog : RProgram) : Prop where
  | intro (sigs : Array FuncSig) (typing : ProgramTyping prog sigs) :
    WellFormed prog

mutual
  /-- Fuel monotonicity for `evalExprFuel`. -/
  public theorem evalExprFuel_mono {f1 f2 : Nat} {prog : RProgram}
      {env : List Value} {expr : RExpr} {res : Except Trap Value}
      (hle : f1 ≤ f2)
      (h : evalExprFuel f1 prog env expr = some res) :
      evalExprFuel f2 prog env expr = some res := by
    cases expr with
    | int _ | bool _ | unit | trap _ | var _ =>
      simpa [evalExprFuel] using h
    | letIn val body =>
      unfold evalExprFuel at h ⊢
      cases hVal : evalExprFuel f1 prog env val with
      | none => simp [hVal] at h
      | some rVal =>
        rw [hVal] at h
        rw [evalExprFuel_mono hle hVal]
        cases rVal with
        | error t => exact h
        | ok v => exact evalExprFuel_mono hle h
    | seq first second =>
      unfold evalExprFuel at h ⊢
      cases hFirst : evalExprFuel f1 prog env first with
      | none => simp [hFirst] at h
      | some rFirst =>
        rw [hFirst] at h
        rw [evalExprFuel_mono hle hFirst]
        cases rFirst with
        | error t => exact h
        | ok _ => exact evalExprFuel_mono hle h
    | ifElse cond t e =>
      unfold evalExprFuel at h ⊢
      cases hC : evalExprFuel f1 prog env cond with
      | none => simp [hC] at h
      | some rC =>
        rw [hC] at h
        rw [evalExprFuel_mono hle hC]
        cases rC with
        | error err => exact h
        | ok cv =>
          cases cv with
          | bool b =>
            cases b with
            | false => exact evalExprFuel_mono hle h
            | true => exact evalExprFuel_mono hle h
          | int _ | unit | pair _ _ => exact h
    | bin op l r =>
      unfold evalExprFuel at h ⊢
      cases hL : evalExprFuel f1 prog env l with
      | none => simp [hL] at h
      | some rL =>
        rw [hL] at h
        rw [evalExprFuel_mono hle hL]
        cases rL with
        | error t => exact h
        | ok lv =>
          cases hR : evalExprFuel f1 prog env r with
          | none => simp [hR] at h
          | some rR =>
            rw [hR] at h
            rw [evalExprFuel_mono hle hR]
            cases rR with
            | error t => exact h
            | ok rv => exact h
    | call targetId args =>
      unfold evalExprFuel at h ⊢
      split at h <;> rename_i hFuncs
      · simp only [hFuncs, ↓reduceDIte]
        cases hArgs : evalArgsFuel f1 prog env args with
        | none => simp [hArgs] at h
        | some rArgs =>
          rw [hArgs] at h
          rw [evalArgsFuel_mono hle hArgs]
          cases rArgs with
          | error t => exact h
          | ok argVals =>
            by_cases hLen : (argVals.length == (prog.funcs[targetId]).arity) =
                true
            · simp only [hLen, ↓reduceIte] at h ⊢
              cases f1 with
              | zero => simp at h
              | succ f1' =>
                cases f2 with
                | zero => omega
                | succ f2' =>
                  exact evalExprFuel_mono (by omega) h
            · simpa [hLen] using h
      · simpa [hFuncs] using h
    | pair a b =>
      unfold evalExprFuel at h ⊢
      cases hA : evalExprFuel f1 prog env a with
      | none => simp [hA] at h
      | some rA =>
        rw [hA] at h
        rw [evalExprFuel_mono hle hA]
        cases rA with
        | error t => exact h
        | ok va =>
          cases hB : evalExprFuel f1 prog env b with
          | none => simp [hB] at h
          | some rB =>
            rw [hB] at h
            rw [evalExprFuel_mono hle hB]
            cases rB with
            | error t => exact h
            | ok vb => exact h
    | fst p =>
      unfold evalExprFuel at h ⊢
      cases hP : evalExprFuel f1 prog env p with
      | none => simp [hP] at h
      | some rP =>
        rw [hP] at h
        rw [evalExprFuel_mono hle hP]
        cases rP with
        | error t => exact h
        | ok vp => cases vp <;> exact h
    | snd p =>
      unfold evalExprFuel at h ⊢
      cases hP : evalExprFuel f1 prog env p with
      | none => simp [hP] at h
      | some rP =>
        rw [hP] at h
        rw [evalExprFuel_mono hle hP]
        cases rP with
        | error t => exact h
        | ok vp => cases vp <;> exact h
  termination_by (f1, sizeOf expr)

  /-- Fuel monotonicity for `evalArgsFuel`. -/
  public theorem evalArgsFuel_mono {f1 f2 : Nat} {prog : RProgram}
      {env : List Value} {args : List RExpr} {res : Except Trap (List Value)}
      (hle : f1 ≤ f2)
      (h : evalArgsFuel f1 prog env args = some res) :
      evalArgsFuel f2 prog env args = some res := by
    cases args with
    | nil => simpa [evalArgsFuel] using h
    | cons a rest =>
      unfold evalArgsFuel at h ⊢
      cases hA : evalExprFuel f1 prog env a with
      | none => simp [hA] at h
      | some rA =>
        rw [hA] at h
        rw [evalExprFuel_mono hle hA]
        cases rA with
        | error t => exact h
        | ok v =>
          cases hRest : evalArgsFuel f1 prog env rest with
          | none => simp [hRest] at h
          | some rRest =>
            rw [hRest] at h
            rw [evalArgsFuel_mono hle hRest]
            cases rRest with
            | error t => exact h
            | ok vs => exact h
  termination_by (f1, sizeOf args)
end

/-- Fuel monotonicity for `evalFuel`. -/
public theorem evalFuel_mono {f1 f2 : Nat} {prog : RProgram}
    {res : Except Trap Value} (hle : f1 ≤ f2)
    (h : evalFuel f1 prog = some res) :
    evalFuel f2 prog = some res := by
  unfold evalFuel at h ⊢
  cases hMain : prog.funcs[prog.mainId]? with
  | none =>
    simp only [hMain] at h ⊢
    exact h
  | some mainFn =>
    simp only [hMain] at h ⊢
    exact evalExprFuel_mono hle h

mutual
  public theorem evalExprFuel_preserves_type {prog : RProgram}
      {sigs : Array FuncSig} (hProg : ProgramTyping prog sigs)
      {fuel bound : Nat} {ctx : List RTy} {env : List Value}
      {expr : RExpr} {ty : RTy} {v : Value}
      (hEnv : EnvHasType env ctx)
      (hExpr : ExprHasType sigs bound ctx expr ty)
      (hEval : evalExprFuel fuel prog env expr = some (.ok v)) :
      ValHasType v ty := by
    cases hExpr with
    | int _ =>
      simp [evalExprFuel] at hEval
      subst hEval
      exact .int rfl
    | bool _ =>
      simp [evalExprFuel] at hEval
      subst hEval
      exact .bool _
    | unit =>
      simp [evalExprFuel] at hEval
      subst hEval
      exact .unit
    | trap _ _ =>
      simp [evalExprFuel] at hEval
    | var hGet =>
      obtain ⟨w, hw, hTy⟩ := hEnv.lookup hGet
      simp [evalExprFuel, hw] at hEval
      subst hEval
      exact hTy
    | @letIn _ val body t1 _ hVal hBody =>
      unfold evalExprFuel at hEval
      cases hValEval : evalExprFuel fuel prog env val with
      | none => simp [hValEval] at hEval
      | some rVal =>
        cases rVal with
        | error t => simp [hValEval] at hEval
        | ok w =>
          simp only [hValEval] at hEval
          have hwTy := evalExprFuel_preserves_type hProg hEnv hVal hValEval
          exact evalExprFuel_preserves_type hProg (.cons hwTy hEnv) hBody hEval
    | @seq _ first second _ _ hFirst hSecond =>
      unfold evalExprFuel at hEval
      cases hFirstEval : evalExprFuel fuel prog env first with
      | none => simp [hFirstEval] at hEval
      | some rFirst =>
        cases rFirst with
        | error t => simp [hFirstEval] at hEval
        | ok _ =>
          simp only [hFirstEval] at hEval
          exact evalExprFuel_preserves_type hProg hEnv hSecond hEval
    | @ifElse _ cond thenBranch elseBranch _ hC hT hE =>
      unfold evalExprFuel at hEval
      cases hCEval : evalExprFuel fuel prog env cond with
      | none => simp [hCEval] at hEval
      | some rC =>
        cases rC with
        | error t => simp [hCEval] at hEval
        | ok cv =>
          have hCTy := evalExprFuel_preserves_type hProg hEnv hC hCEval
          cases hCTy with
          | bool b =>
            cases b with
            | false =>
              simp only [hCEval] at hEval
              exact evalExprFuel_preserves_type hProg hEnv hE hEval
            | true =>
              simp only [hCEval] at hEval
              exact evalExprFuel_preserves_type hProg hEnv hT hEval
    | @bin _ op ty l r hL hR =>
      unfold evalExprFuel at hEval
      cases hLEval : evalExprFuel fuel prog env l with
      | none => simp [hLEval] at hEval
      | some rL =>
        cases rL with
        | error t => simp [hLEval] at hEval
        | ok lv =>
          cases hREval : evalExprFuel fuel prog env r with
          | none => simp [hLEval, hREval] at hEval
          | some rR =>
            cases rR with
            | error t => simp [hLEval, hREval] at hEval
            | ok rv =>
              have hLTy := evalExprFuel_preserves_type hProg hEnv hL hLEval
              have hRTy := evalExprFuel_preserves_type hProg hEnv hR hREval
              cases hLTy with | int ha =>
              cases hRTy with | int hb =>
              have hTy := ha.trans hb.symm
              cases op <;> simp [hLEval, hREval, evalBinOp] at hEval
              · rw [IntVal.wrappingAdd?_eq_some hTy] at hEval
                cases hEval
                exact .int (by simp [ha])
              · rw [IntVal.wrappingSub?_eq_some hTy] at hEval
                cases hEval
                exact .int (by simp [ha])
              · rw [IntVal.wrappingMul?_eq_some hTy] at hEval
                cases hEval
                exact .int (by simp [ha])
              · simp only [evalDivRem, hTy, beq_self_eq_true, ↓reduceIte]
                  at hEval
                split at hEval
                · simp at hEval
                · split at hEval
                  · simp at hEval
                  · rw [IntVal.div?_eq_some hTy] at hEval
                    cases hEval
                    exact .int (by simp [ha])
              · simp only [evalDivRem, hTy, beq_self_eq_true, ↓reduceIte]
                  at hEval
                split at hEval
                · simp at hEval
                · split at hEval
                  · simp at hEval
                  · rw [IntVal.rem?_eq_some hTy] at hEval
                    cases hEval
                    exact .int (by simp [ha])
              · rw [IntVal.eq?_eq_some hTy] at hEval
                cases hEval
                exact .bool _
              · rw [IntVal.ne?_eq_some hTy] at hEval
                cases hEval
                exact .bool _
              · rw [IntVal.lt?_eq_some hTy] at hEval
                cases hEval
                exact .bool _
              · rw [IntVal.le?_eq_some hTy] at hEval
                cases hEval
                exact .bool _
    | @call _ targetId args _ hSig hArgs =>
      have hTargetProg : targetId < prog.funcs.size := hProg.size_eq ▸ hSig
      have hFn := hProg.funcs_typed targetId hTargetProg
      unfold evalExprFuel at hEval
      simp only [hTargetProg, ↓reduceDIte] at hEval
      cases hArgsEval : evalArgsFuel fuel prog env args with
      | none => simp [hArgsEval] at hEval
      | some rArgs =>
        cases rArgs with
        | error t => simp [hArgsEval] at hEval
        | ok argVals =>
          have hArgValsTy :=
            evalArgsFuel_preserves_type hProg hEnv hArgs hArgsEval
          have hLen : argVals.length = (prog.funcs[targetId]).arity := by
            rw [hArgValsTy.length_eq, hFn.arity_eq]
          simp only [hArgsEval, hLen, beq_self_eq_true, ↓reduceIte] at hEval
          cases fuel with
          | zero => simp at hEval
          | succ fuel' =>
            exact evalExprFuel_preserves_type hProg hArgValsTy.reverse
              hFn.body_typed hEval
    | @pair _ a b _ _ hA hB =>
      unfold evalExprFuel at hEval
      cases hAEval : evalExprFuel fuel prog env a with
      | none => simp [hAEval] at hEval
      | some rA =>
        cases rA with
        | error t => simp [hAEval] at hEval
        | ok va =>
          cases hBEval : evalExprFuel fuel prog env b with
          | none => simp [hAEval, hBEval] at hEval
          | some rB =>
            cases rB with
            | error t => simp [hAEval, hBEval] at hEval
            | ok vb =>
              simp only [hAEval, hBEval, Option.some.injEq,
                Except.ok.injEq] at hEval
              subst hEval
              exact .pair (evalExprFuel_preserves_type hProg hEnv hA hAEval)
                (evalExprFuel_preserves_type hProg hEnv hB hBEval)
    | @fst _ p _ _ hP =>
      unfold evalExprFuel at hEval
      cases hPEval : evalExprFuel fuel prog env p with
      | none => simp [hPEval] at hEval
      | some rP =>
        cases rP with
        | error t => simp [hPEval] at hEval
        | ok vp =>
          have hPTy := evalExprFuel_preserves_type hProg hEnv hP hPEval
          cases hPTy with
          | pair hA _ =>
            simp only [hPEval, Option.some.injEq, Except.ok.injEq] at hEval
            subst hEval
            exact hA
    | @snd _ p _ _ hP =>
      unfold evalExprFuel at hEval
      cases hPEval : evalExprFuel fuel prog env p with
      | none => simp [hPEval] at hEval
      | some rP =>
        cases rP with
        | error t => simp [hPEval] at hEval
        | ok vp =>
          have hPTy := evalExprFuel_preserves_type hProg hEnv hP hPEval
          cases hPTy with
          | pair _ hB =>
            simp only [hPEval, Option.some.injEq, Except.ok.injEq] at hEval
            subst hEval
            exact hB
  termination_by (fuel, sizeOf expr)

  public theorem evalArgsFuel_preserves_type {prog : RProgram}
      {sigs : Array FuncSig} (hProg : ProgramTyping prog sigs)
      {fuel bound : Nat} {ctx : List RTy} {env : List Value}
      {args : List RExpr} {ts : List RTy} {vs : List Value}
      (hEnv : EnvHasType env ctx)
      (hArgs : ArgsHasType sigs bound ctx args ts)
      (hEval : evalArgsFuel fuel prog env args = some (.ok vs)) :
      EnvHasType vs ts := by
    cases hArgs with
    | nil =>
      simp [evalArgsFuel] at hEval
      subst hEval
      exact .nil
    | @cons _ a rest t ts' hA hRest =>
      unfold evalArgsFuel at hEval
      cases hAEval : evalExprFuel fuel prog env a with
      | none => simp [hAEval] at hEval
      | some rA =>
        cases rA with
        | error err => simp [hAEval] at hEval
        | ok v =>
          cases hRestEval : evalArgsFuel fuel prog env rest with
          | none => simp [hAEval, hRestEval] at hEval
          | some rRest =>
            cases rRest with
            | error err => simp [hAEval, hRestEval] at hEval
            | ok restVals =>
              simp only [hAEval, hRestEval, Option.some.injEq,
                Except.ok.injEq] at hEval
              subst hEval
              have hvTy := evalExprFuel_preserves_type hProg hEnv hA hAEval
              have hRestTy :=
                evalArgsFuel_preserves_type hProg hEnv hRest hRestEval
              exact .cons hvTy hRestTy
  termination_by (fuel, sizeOf args)
end

mutual
  /-- Well-founded mutual induction over `(fuel, sizeOf expr)` matching
      `evalExprFuel`, generalized over arbitrary continuation stack `k`. -/
  public theorem evalExprFuel_sound {prog : RProgram} {sigs : Array FuncSig}
      (hProg : ProgramTyping prog sigs) {fuel bound : Nat} {ctx : List RTy}
      {env : List Value} {expr : RExpr} {ty : RTy}
      (hEnv : EnvHasType env ctx)
      (hExpr : ExprHasType sigs bound ctx expr ty)
      (k : List Frame) :
      match evalExprFuel fuel prog env expr with
      | none => True
      | some (.ok v) => Steps prog (.eval env expr k) (.ret v k)
      | some (.error t) => Steps prog (.eval env expr k) (.trap t k) := by
    cases hExpr with
    | int _ =>
      simp only [evalExprFuel]
      exact .single .int
    | bool _ =>
      simp only [evalExprFuel]
      exact .single .bool
    | unit =>
      simp only [evalExprFuel]
      exact .single .unit
    | trap _ _ =>
      simp only [evalExprFuel]
      exact .single .trap
    | var hGet =>
      obtain ⟨w, hw, _⟩ := hEnv.lookup hGet
      simp only [evalExprFuel, hw]
      exact .single (.var hw)
    | @letIn _ val body t1 t2 hVal hBody =>
      have ihVal :=
        evalExprFuel_sound hProg hEnv hVal (.letBody env body :: k)
          (fuel := fuel)
      unfold evalExprFuel
      cases hValEval : evalExprFuel fuel prog env val with
      | none => trivial
      | some rVal =>
        cases rVal with
        | error t =>
          simp only [hValEval] at ihVal
          exact .step .letIn (ihVal.trans (.single .trapBubble))
        | ok v =>
          simp only [hValEval] at ihVal
          have hvTy := evalExprFuel_preserves_type hProg hEnv hVal hValEval
          have ihBody :=
            evalExprFuel_sound hProg (.cons hvTy hEnv) hBody k (fuel := fuel)
          cases hBodyEval : evalExprFuel fuel prog (v :: env) body with
          | none => simp only [hBodyEval]
          | some rBody =>
            cases rBody with
            | error t =>
              simp only [hBodyEval] at ihBody ⊢
              exact .step .letIn (ihVal.trans (.step .retLetBody ihBody))
            | ok res =>
              simp only [hBodyEval] at ihBody ⊢
              exact .step .letIn (ihVal.trans (.step .retLetBody ihBody))
    | @seq _ first second _ _ hFirst hSecond =>
      have ihFirst :=
        evalExprFuel_sound hProg hEnv hFirst (.seqR env second :: k)
          (fuel := fuel)
      unfold evalExprFuel
      cases hFirstEval : evalExprFuel fuel prog env first with
      | none => trivial
      | some rFirst =>
        cases rFirst with
        | error t =>
          simp only [hFirstEval] at ihFirst
          exact .step .seq (ihFirst.trans (.single .trapBubble))
        | ok _ =>
          simp only [hFirstEval] at ihFirst
          have ihSecond :=
            evalExprFuel_sound hProg hEnv hSecond k (fuel := fuel)
          cases hSecondEval : evalExprFuel fuel prog env second with
          | none => trivial
          | some rSecond =>
            cases rSecond with
            | error t =>
              simp only [hSecondEval] at ihSecond
              exact .step .seq (ihFirst.trans (.step .retSeq ihSecond))
            | ok _ =>
              simp only [hSecondEval] at ihSecond
              exact .step .seq (ihFirst.trans (.step .retSeq ihSecond))
    | @ifElse _ cond thenBranch elseBranch _ hC hT hE =>
      have ihC :=
        evalExprFuel_sound hProg hEnv hC
          (.ifBranch env thenBranch elseBranch :: k) (fuel := fuel)
      unfold evalExprFuel
      cases hCEval : evalExprFuel fuel prog env cond with
      | none => trivial
      | some rC =>
        cases rC with
        | error t =>
          simp only [hCEval] at ihC
          exact .step .ifElse (ihC.trans (.single .trapBubble))
        | ok cv =>
          simp only [hCEval] at ihC
          have hCTy := evalExprFuel_preserves_type hProg hEnv hC hCEval
          cases hCTy with
          | bool b =>
            cases b with
            | false =>
              have ihE := evalExprFuel_sound hProg hEnv hE k (fuel := fuel)
              cases hEEval : evalExprFuel fuel prog env elseBranch with
              | none => trivial
              | some rE =>
                cases rE with
                | error t =>
                  simp only [hEEval] at ihE
                  exact .step .ifElse (ihC.trans (.step .retIfFalse ihE))
                | ok _ =>
                  simp only [hEEval] at ihE
                  exact .step .ifElse (ihC.trans (.step .retIfFalse ihE))
            | true =>
              have ihT := evalExprFuel_sound hProg hEnv hT k (fuel := fuel)
              cases hTEval : evalExprFuel fuel prog env thenBranch with
              | none => trivial
              | some rT =>
                cases rT with
                | error t =>
                  simp only [hTEval] at ihT
                  exact .step .ifElse (ihC.trans (.step .retIfTrue ihT))
                | ok _ =>
                  simp only [hTEval] at ihT
                  exact .step .ifElse (ihC.trans (.step .retIfTrue ihT))
    | @bin _ op ty l r hL hR =>
      have ihL :=
        evalExprFuel_sound hProg hEnv hL (.binLeft op env r :: k) (fuel := fuel)
      unfold evalExprFuel
      cases hLEval : evalExprFuel fuel prog env l with
      | none => trivial
      | some rL =>
        cases rL with
        | error t =>
          simp only [hLEval] at ihL
          exact .step .bin (ihL.trans (.single .trapBubble))
        | ok lv =>
          simp only [hLEval] at ihL
          have hLTy := evalExprFuel_preserves_type hProg hEnv hL hLEval
          cases hLTy with | int ha =>
          rename_i a
          have ihR :=
            evalExprFuel_sound hProg hEnv hR (.binRight op (.int a) :: k)
              (fuel := fuel)
          cases hREval : evalExprFuel fuel prog env r with
          | none => trivial
          | some rR =>
            cases rR with
            | error t =>
              simp only [hREval] at ihR
              exact .step .bin
                (ihL.trans (.step .retBinLeft
                  (ihR.trans (.single .trapBubble))))
            | ok rv =>
              simp only [hREval] at ihR
              have hRTy := evalExprFuel_preserves_type hProg hEnv hR hREval
              cases hRTy with | int hb =>
              rename_i b
              have hTy := ha.trans hb.symm
              cases op <;> simp only [evalBinOp]
              · rw [IntVal.wrappingAdd?_eq_some hTy]
                exact .step .bin
                  (ihL.trans (.step .retBinLeft
                    (ihR.trans (.single
                      (.retBinWrappingAdd (IntVal.wrappingAdd?_eq_some hTy))))))
              · rw [IntVal.wrappingSub?_eq_some hTy]
                exact .step .bin
                  (ihL.trans (.step .retBinLeft
                    (ihR.trans (.single
                      (.retBinWrappingSub (IntVal.wrappingSub?_eq_some hTy))))))
              · rw [IntVal.wrappingMul?_eq_some hTy]
                exact .step .bin
                  (ihL.trans (.step .retBinLeft
                    (ihR.trans (.single
                      (.retBinWrappingMul (IntVal.wrappingMul?_eq_some hTy))))))
              · simp only [evalDivRem, hTy, beq_self_eq_true, ↓reduceIte]
                by_cases hZero : b.isZero = true
                · simp only [hZero, ↓reduceIte]
                  exact .step .bin
                    (ihL.trans (.step .retBinLeft
                      (ihR.trans (.single
                        (.retBinDivUncheckedZero hTy hZero)))))
                · simp only [hZero]
                  by_cases hOv : IntVal.isDivOverflow a b = true
                  · simp only [hOv, ↓reduceIte]
                    exact .step .bin
                      (ihL.trans (.step .retBinLeft
                        (ihR.trans (.single
                          (.retBinDivUncheckedOverflow hTy hZero hOv)))))
                  · simp only [hOv]
                    rw [IntVal.div?_eq_some hTy]
                    exact .step .bin
                      (ihL.trans (.step .retBinLeft
                        (ihR.trans (.single
                          (.retBinDivUncheckedOk hTy hZero hOv
                            (IntVal.div?_eq_some hTy))))))
              · simp only [evalDivRem, hTy, beq_self_eq_true, ↓reduceIte]
                by_cases hZero : b.isZero = true
                · simp only [hZero, ↓reduceIte]
                  exact .step .bin
                    (ihL.trans (.step .retBinLeft
                      (ihR.trans (.single
                        (.retBinRemUncheckedZero hTy hZero)))))
                · simp only [hZero]
                  by_cases hOv : IntVal.isDivOverflow a b = true
                  · simp only [hOv, ↓reduceIte]
                    exact .step .bin
                      (ihL.trans (.step .retBinLeft
                        (ihR.trans (.single
                          (.retBinRemUncheckedOverflow hTy hZero hOv)))))
                  · simp only [hOv]
                    rw [IntVal.rem?_eq_some hTy]
                    exact .step .bin
                      (ihL.trans (.step .retBinLeft
                        (ihR.trans (.single
                          (.retBinRemUncheckedOk hTy hZero hOv
                            (IntVal.rem?_eq_some hTy))))))
              · rw [IntVal.eq?_eq_some hTy]
                exact .step .bin
                  (ihL.trans (.step .retBinLeft
                    (ihR.trans (.single (.retBinEq (IntVal.eq?_eq_some hTy))))))
              · rw [IntVal.ne?_eq_some hTy]
                exact .step .bin
                  (ihL.trans (.step .retBinLeft
                    (ihR.trans (.single (.retBinNe (IntVal.ne?_eq_some hTy))))))
              · rw [IntVal.lt?_eq_some hTy]
                exact .step .bin
                  (ihL.trans (.step .retBinLeft
                    (ihR.trans (.single (.retBinLt (IntVal.lt?_eq_some hTy))))))
              · rw [IntVal.le?_eq_some hTy]
                exact .step .bin
                  (ihL.trans (.step .retBinLeft
                    (ihR.trans (.single (.retBinLe (IntVal.le?_eq_some hTy))))))
    | @call _ targetId args hBound hSig hArgs =>
      have hTargetProg : targetId < prog.funcs.size := hProg.size_eq ▸ hSig
      have hFn := hProg.funcs_typed targetId hTargetProg
      generalize hParams : (sigs[targetId]).params = ps at hArgs
      cases hArgs with
      | nil =>
        have hArity : (prog.funcs[targetId]).arity = 0 := by
          rw [hFn.arity_eq, hParams, List.length_nil]
        have hBodyTyped :
            ExprHasType sigs targetId [] (prog.funcs[targetId]).body
              (sigs[targetId]).ret := by
          simpa [hParams] using hFn.body_typed
        unfold evalExprFuel
        simp only [hTargetProg, ↓reduceDIte, evalArgsFuel, List.length_nil,
          hArity, beq_self_eq_true, ↓reduceIte, List.reverse_nil]
        cases fuel with
        | zero => trivial
        | succ fuel' =>
          have hBodySound :=
            evalExprFuel_sound hProg .nil hBodyTyped k (fuel := fuel')
          cases hBodyEval :
              evalExprFuel fuel' prog [] (prog.funcs[targetId]).body with
          | none => simp only [hBodyEval]
          | some rBody =>
            cases rBody with
            | error t =>
              simp only [hBodyEval] at hBodySound ⊢
              exact .step (.callEmpty hTargetProg hArity) hBodySound
            | ok v =>
              simp only [hBodyEval] at hBodySound ⊢
              exact .step (.callEmpty hTargetProg hArity) hBodySound
      | @cons _ a rest t ts hA hRest =>
        have hArgsLen : (a :: rest).length = (prog.funcs[targetId]).arity := by
          have := ArgsHasType.cons hA hRest
          rw [this.length_eq, ← hParams, hFn.arity_eq]
        have hArgsSound :=
          evalArgsFuel_sound hProg hBound hSig hEnv hA hRest [] k (fuel := fuel)
        unfold evalExprFuel
        simp only [hTargetProg, ↓reduceDIte]
        cases hArgsEval : evalArgsFuel fuel prog env (a :: rest) with
        | none => trivial
        | some rArgs =>
          cases rArgs with
          | error err =>
            simp only [hArgsEval] at hArgsSound
            exact .step (.callCons hTargetProg hArgsLen) hArgsSound
          | ok argVals =>
            simp only [hArgsEval, List.append_nil] at hArgsSound
            have hArgValsTy := evalArgsFuel_preserves_type hProg hEnv
              (hParams ▸ ArgsHasType.cons hA hRest) hArgsEval
            have hLen : argVals.length = (prog.funcs[targetId]).arity := by
              rw [hArgValsTy.length_eq, hFn.arity_eq]
            simp only [hLen, beq_self_eq_true, ↓reduceIte]
            cases fuel with
            | zero => trivial
            | succ fuel' =>
              have hBodySound :=
                evalExprFuel_sound hProg hArgValsTy.reverse hFn.body_typed k
                  (fuel := fuel')
              cases hBodyEval :
                  evalExprFuel fuel' prog argVals.reverse
                    (prog.funcs[targetId]).body with
              | none => simp only [hBodyEval]
              | some rBody =>
                cases rBody with
                | error err =>
                  simp only [hBodyEval] at hBodySound ⊢
                  exact .step (.callCons hTargetProg hArgsLen)
                    (hArgsSound.trans hBodySound)
                | ok v =>
                  simp only [hBodyEval] at hBodySound ⊢
                  exact .step (.callCons hTargetProg hArgsLen)
                    (hArgsSound.trans hBodySound)
    | @pair _ a b _ _ hA hB =>
      have ihA :=
        evalExprFuel_sound hProg hEnv hA (.pairLeft env b :: k) (fuel := fuel)
      unfold evalExprFuel
      cases hAEval : evalExprFuel fuel prog env a with
      | none => trivial
      | some rA =>
        cases rA with
        | error t =>
          simp only [hAEval] at ihA
          exact .step .pair (ihA.trans (.single .trapBubble))
        | ok va =>
          simp only [hAEval] at ihA
          have ihB :=
            evalExprFuel_sound hProg hEnv hB (.pairRight va :: k) (fuel := fuel)
          cases hBEval : evalExprFuel fuel prog env b with
          | none => trivial
          | some rB =>
            cases rB with
            | error t =>
              simp only [hBEval] at ihB
              exact .step .pair
                (ihA.trans (.step .retPairLeft
                  (ihB.trans (.single .trapBubble))))
            | ok vb =>
              simp only [hBEval] at ihB
              exact .step .pair
                (ihA.trans (.step .retPairLeft
                  (ihB.trans (.single .retPairRight))))
    | @fst _ p _ _ hP =>
      have ihP :=
        evalExprFuel_sound hProg hEnv hP (.fstFrame :: k) (fuel := fuel)
      unfold evalExprFuel
      cases hPEval : evalExprFuel fuel prog env p with
      | none => trivial
      | some rP =>
        cases rP with
        | error t =>
          simp only [hPEval] at ihP
          exact .step .fst (ihP.trans (.single .trapBubble))
        | ok vp =>
          simp only [hPEval] at ihP
          have hPTy := evalExprFuel_preserves_type hProg hEnv hP hPEval
          cases hPTy
          exact .step .fst (ihP.trans (.single .retFst))
    | @snd _ p _ _ hP =>
      have ihP :=
        evalExprFuel_sound hProg hEnv hP (.sndFrame :: k) (fuel := fuel)
      unfold evalExprFuel
      cases hPEval : evalExprFuel fuel prog env p with
      | none => trivial
      | some rP =>
        cases rP with
        | error t =>
          simp only [hPEval] at ihP
          exact .step .snd (ihP.trans (.single .trapBubble))
        | ok vp =>
          simp only [hPEval] at ihP
          have hPTy := evalExprFuel_preserves_type hProg hEnv hP hPEval
          cases hPTy
          exact .step .snd (ihP.trans (.single .retSnd))
  termination_by (fuel, sizeOf expr)

  public theorem evalArgsFuel_sound {prog : RProgram} {sigs : Array FuncSig}
      (hProg : ProgramTyping prog sigs) {fuel bound : Nat} {ctx : List RTy}
      {env : List Value} {targetId : Nat}
      (hBound : targetId ≤ bound) (hSig : targetId < sigs.size)
      {a : RExpr} {rest : List RExpr} {t : RTy} {ts : List RTy}
      (hEnv : EnvHasType env ctx)
      (hA : ExprHasType sigs bound ctx a t)
      (hRest : ArgsHasType sigs bound ctx rest ts)
      (done : List Value) (k : List Frame) :
      match evalArgsFuel fuel prog env (a :: rest) with
      | none => True
      | some (.ok argVals) =>
        Steps prog (.eval env a (.callArg targetId env done rest :: k))
          (.eval (argVals.reverse ++ done)
            (prog.funcs[targetId]'(hProg.size_eq ▸ hSig)).body k)
      | some (.error err) =>
        Steps prog (.eval env a (.callArg targetId env done rest :: k))
          (.trap err k) := by
    have hTargetProg : targetId < prog.funcs.size := hProg.size_eq ▸ hSig
    have ihA :=
      evalExprFuel_sound hProg hEnv hA (.callArg targetId env done rest :: k)
        (fuel := fuel)
    unfold evalArgsFuel
    cases hAEval : evalExprFuel fuel prog env a with
    | none => trivial
    | some rA =>
      cases rA with
      | error err =>
        simp only [hAEval] at ihA
        exact ihA.trans (.single .trapBubble)
      | ok v =>
        simp only [hAEval] at ihA
        cases hRest with
        | nil =>
          simp only [evalArgsFuel, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.singleton_append]
          exact ihA.trans (.single (.retCallArgDone hTargetProg))
        | @cons _ next rest' tNext ts' hNext hRest' =>
          have ihRest := evalArgsFuel_sound hProg hBound hSig hEnv hNext hRest'
            (v :: done) k (fuel := fuel)
          cases hRestEval : evalArgsFuel fuel prog env (next :: rest') with
          | none => trivial
          | some rRest =>
            cases rRest with
            | error err =>
              simp only [hRestEval] at ihRest
              exact ihA.trans (.step .retCallArgNext ihRest)
            | ok restVals =>
              simp only [hRestEval] at ihRest
              simp only [List.reverse_cons, List.append_assoc,
                List.singleton_append]
              exact ihA.trans (.step .retCallArgNext ihRest)
  termination_by (fuel, sizeOf (a :: rest))
end

public theorem evalFuel_sound {prog : RProgram} (hWf : WellFormed prog)
    (hMain : prog.mainId < prog.funcs.size) {fuel : Nat}
    {res : Except Trap Value} (hEval : evalFuel fuel prog = some res) :
    Steps prog (initState prog hMain) (finalState res) := by
  obtain ⟨sigs, hProg⟩ := hWf
  have hFn := hProg.funcs_typed prog.mainId hMain
  have hBodyTyped :
      ExprHasType sigs prog.mainId [] (prog.funcs[prog.mainId]).body
        (sigs[prog.mainId]'(hProg.size_eq ▸ hMain)).ret := by
    have h := hFn.body_typed
    simpa [hProg.main_params] using h
  have hSound := evalExprFuel_sound hProg .nil hBodyTyped [] (fuel := fuel)
  have hEvalUnfold :
      evalFuel fuel prog =
        evalExprFuel fuel prog [] (prog.funcs[prog.mainId]).body := by
    simp [evalFuel, hMain]
  rw [← hEvalUnfold, hEval] at hSound
  cases res with
  | ok v => exact hSound
  | error t => exact hSound

private inductive StepsN (prog : RProgram) : Nat → State → State → Prop where
  | zero (s : State) : StepsN prog 0 s s
  | succ {n : Nat} {s1 s2 s3 : State} :
    Step prog s1 s2 → StepsN prog n s2 s3 → StepsN prog (n + 1) s1 s3

private theorem steps_to_stepsN {prog : RProgram} {s1 s2 : State}
    (h : Steps prog s1 s2) : ∃ n, StepsN prog n s1 s2 := by
  induction h with
  | refl s => exact ⟨0, .zero s⟩
  | step hs _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .succ hs hn⟩

private def StepsPlus (prog : RProgram) (s1 s2 : State) : Prop :=
  ∃ sm, Step prog s1 sm ∧ Steps prog sm s2

private theorem stepsPlus_single {prog : RProgram} {s1 s2 : State}
    (h : Step prog s1 s2) : StepsPlus prog s1 s2 :=
  ⟨s2, h, .refl s2⟩

private theorem stepsPlus_step_steps {prog : RProgram} {s1 s2 s3 : State}
    (h1 : Step prog s1 s2) (h2 : Steps prog s2 s3) : StepsPlus prog s1 s3 :=
  ⟨s2, h1, h2⟩

private theorem stepsPlus_trans_left {prog : RProgram} {s1 s2 s3 : State}
    (h1 : StepsPlus prog s1 s2) (h2 : Steps prog s2 s3) :
    StepsPlus prog s1 s3 :=
  let ⟨sm, hs, hr⟩ := h1
  ⟨sm, hs, hr.trans h2⟩

private theorem stepsN_after_steps {prog : RProgram} {s1 s2 : State}
    {n : Nat} {res : Except Trap Value}
    (h1 : Steps prog s1 s2)
    (hN : StepsN prog n s1 (finalState res)) :
    ∃ n' ≤ n, StepsN prog n' s2 (finalState res) := by
  induction h1 generalizing n with
  | refl => exact ⟨n, Nat.le_refl n, hN⟩
  | step hStep _ ih =>
    cases hN with
    | zero => exact False.elim (finalState_irreducible hStep)
    | succ hStep' hN' =>
      cases step_deterministic hStep hStep'
      obtain ⟨n', hLe, hRes⟩ := ih hN'
      exact ⟨n', Nat.le_trans hLe (Nat.le_succ _), hRes⟩

private theorem stepsN_after_stepsPlus {prog : RProgram} {s1 s2 : State}
    {n : Nat} {res : Except Trap Value}
    (h1 : StepsPlus prog s1 s2)
    (hN : StepsN prog n s1 (finalState res)) :
    ∃ n' < n, StepsN prog n' s2 (finalState res) := by
  obtain ⟨sm, hStep, hRest⟩ := h1
  cases hN with
  | zero => exact False.elim (finalState_irreducible hStep)
  | succ hStep' hN' =>
    cases step_deterministic hStep hStep'
    obtain ⟨n', hLe, hRes⟩ := stepsN_after_steps hRest hN'
    exact ⟨n', Nat.lt_succ_of_le hLe, hRes⟩

private theorem stepsN_eval_pos {prog : RProgram} {env : List Value}
    {expr : RExpr} {k : List Frame} {n : Nat} {res : Except Trap Value}
    (hN : StepsN prog n (.eval env expr k) (finalState res)) : 0 < n := by
  generalize hS : finalState res = sEnd at hN
  cases hN with
  | zero => cases res <;> simp [finalState] at hS
  | succ => exact Nat.succ_pos _

mutual
  private theorem evalExprFuel_none_min_steps {prog : RProgram}
      {sigs : Array FuncSig} (hProg : ProgramTyping prog sigs)
      {fuel bound : Nat} {ctx : List RTy} {env : List Value}
      {expr : RExpr} {ty : RTy}
      (hEnv : EnvHasType env ctx)
      (hExpr : ExprHasType sigs bound ctx expr ty)
      (hNone : evalExprFuel fuel prog env expr = none)
      {k : List Frame} {n : Nat} {res : Except Trap Value}
      (hN : StepsN prog n (.eval env expr k) (finalState res)) :
      fuel < n := by
    cases hExpr with
    | int _ | bool _ | unit | trap _ _ =>
      simp [evalExprFuel] at hNone
    | @var _ idx _ =>
      simp only [evalExprFuel] at hNone
      cases hGet : env[idx]? <;> simp [hGet] at hNone
    | @letIn _ val body _ _ hVal hBody =>
      unfold evalExprFuel at hNone
      cases hValEv : evalExprFuel fuel prog env val with
      | none =>
        obtain ⟨n', hLt, hN'⟩ :=
          stepsN_after_stepsPlus (stepsPlus_single .letIn) hN
        have hFuel := evalExprFuel_none_min_steps hProg hEnv hVal hValEv hN'
        omega
      | some rVal =>
        cases rVal with
        | error t => simp [hValEv] at hNone
        | ok v =>
          simp only [hValEv] at hNone
          have hValSound :=
            evalExprFuel_sound hProg hEnv hVal (.letBody env body :: k)
              (fuel := fuel)
          rw [hValEv] at hValSound
          have hPlus :
              StepsPlus prog (.eval env (.letIn val body) k)
                (.eval (v :: env) body k) :=
            stepsPlus_step_steps .letIn
              (hValSound.trans (.single .retLetBody))
          obtain ⟨n', hLt, hN'⟩ := stepsN_after_stepsPlus hPlus hN
          have hvTy := evalExprFuel_preserves_type hProg hEnv hVal hValEv
          have hFuel :=
            evalExprFuel_none_min_steps hProg (.cons hvTy hEnv) hBody hNone hN'
          omega
    | @seq _ first second _ _ hFirst hSecond =>
      unfold evalExprFuel at hNone
      cases hFirstEv : evalExprFuel fuel prog env first with
      | none =>
        obtain ⟨n', hLt, hN'⟩ :=
          stepsN_after_stepsPlus (stepsPlus_single .seq) hN
        have hFuel :=
          evalExprFuel_none_min_steps hProg hEnv hFirst hFirstEv hN'
        omega
      | some rFirst =>
        cases rFirst with
        | error t => simp [hFirstEv] at hNone
        | ok _ =>
          simp only [hFirstEv] at hNone
          have hFirstSound :=
            evalExprFuel_sound hProg hEnv hFirst (.seqR env second :: k)
              (fuel := fuel)
          rw [hFirstEv] at hFirstSound
          have hPlus :
              StepsPlus prog (.eval env (.seq first second) k)
                (.eval env second k) :=
            stepsPlus_step_steps .seq (hFirstSound.trans (.single .retSeq))
          obtain ⟨n', hLt, hN'⟩ := stepsN_after_stepsPlus hPlus hN
          have hFuel :=
            evalExprFuel_none_min_steps hProg hEnv hSecond hNone hN'
          omega
    | @ifElse _ cond thenBranch elseBranch _ hC hT hE =>
      unfold evalExprFuel at hNone
      cases hCEv : evalExprFuel fuel prog env cond with
      | none =>
        obtain ⟨n', hLt, hN'⟩ :=
          stepsN_after_stepsPlus (stepsPlus_single .ifElse) hN
        have hFuel := evalExprFuel_none_min_steps hProg hEnv hC hCEv hN'
        omega
      | some rC =>
        cases rC with
        | error t => simp [hCEv] at hNone
        | ok cv =>
          have hCTy := evalExprFuel_preserves_type hProg hEnv hC hCEv
          have hCSound :=
            evalExprFuel_sound hProg hEnv hC
              (.ifBranch env thenBranch elseBranch :: k) (fuel := fuel)
          rw [hCEv] at hCSound
          cases hCTy with
          | bool b =>
            cases b with
            | false =>
              simp only [hCEv] at hNone
              have hPlus :
                  StepsPlus prog
                    (.eval env (.ifElse cond thenBranch elseBranch) k)
                    (.eval env elseBranch k) :=
                stepsPlus_step_steps .ifElse
                  (hCSound.trans (.single .retIfFalse))
              obtain ⟨n', hLt, hN'⟩ := stepsN_after_stepsPlus hPlus hN
              have hFuel :=
                evalExprFuel_none_min_steps hProg hEnv hE hNone hN'
              omega
            | true =>
              simp only [hCEv] at hNone
              have hPlus :
                  StepsPlus prog
                    (.eval env (.ifElse cond thenBranch elseBranch) k)
                    (.eval env thenBranch k) :=
                stepsPlus_step_steps .ifElse
                  (hCSound.trans (.single .retIfTrue))
              obtain ⟨n', hLt, hN'⟩ := stepsN_after_stepsPlus hPlus hN
              have hFuel :=
                evalExprFuel_none_min_steps hProg hEnv hT hNone hN'
              omega
    | @bin _ op ty l r hL hR =>
      unfold evalExprFuel at hNone
      cases hLEv : evalExprFuel fuel prog env l with
      | none =>
        obtain ⟨n', hLt, hN'⟩ :=
          stepsN_after_stepsPlus (stepsPlus_single .bin) hN
        have hFuel := evalExprFuel_none_min_steps hProg hEnv hL hLEv hN'
        omega
      | some rL =>
        cases rL with
        | error t => simp [hLEv] at hNone
        | ok lv =>
          cases hREv : evalExprFuel fuel prog env r with
          | none =>
            have hLSound :=
              evalExprFuel_sound hProg hEnv hL (.binLeft op env r :: k)
                (fuel := fuel)
            rw [hLEv] at hLSound
            have hPlus :
                StepsPlus prog (.eval env (.bin op l r) k)
                  (.eval env r (.binRight op lv :: k)) :=
              stepsPlus_step_steps .bin
                (hLSound.trans (.single .retBinLeft))
            obtain ⟨n', hLt, hN'⟩ := stepsN_after_stepsPlus hPlus hN
            have hFuel := evalExprFuel_none_min_steps hProg hEnv hR hREv hN'
            omega
          | some rR =>
            cases rR with
            | error t => simp [hLEv, hREv] at hNone
            | ok rv => simp [hLEv, hREv] at hNone
    | @call _ targetId args hBound hSig hArgs =>
      have hTargetProg : targetId < prog.funcs.size := hProg.size_eq ▸ hSig
      have hFn := hProg.funcs_typed targetId hTargetProg
      unfold evalExprFuel at hNone
      simp only [hTargetProg, ↓reduceDIte] at hNone
      generalize hParams : (sigs[targetId]).params = ps at hArgs
      cases hArgsEv : evalArgsFuel fuel prog env args with
      | none =>
        cases hArgs with
        | nil => simp [evalArgsFuel] at hArgsEv
        | @cons _ a rest t ts hA hRest =>
          have hArity : (a :: rest).length = (prog.funcs[targetId]).arity := by
            have := ArgsHasType.cons hA hRest
            rw [this.length_eq, ← hParams, hFn.arity_eq]
          obtain ⟨n', hLt, hN'⟩ :=
            stepsN_after_stepsPlus
              (stepsPlus_single (.callCons hTargetProg hArity)) hN
          have hFuel :=
            evalArgsFuel_none_min_steps hProg hEnv hA hRest hArgsEv hN'
          omega
      | some rArgs =>
        cases rArgs with
        | error t => simp [hArgsEv] at hNone
        | ok argVals =>
          have hArgValsTy :=
            evalArgsFuel_preserves_type hProg hEnv hArgs hArgsEv
          have hLen : argVals.length = (prog.funcs[targetId]).arity := by
            rw [hArgValsTy.length_eq, ← hParams, hFn.arity_eq]
          simp only [hArgsEv, hLen, beq_self_eq_true, ↓reduceIte] at hNone
          cases fuel with
          | zero => exact stepsN_eval_pos hN
          | succ fuel' =>
            have hPlus :
                StepsPlus prog (.eval env (.call targetId args) k)
                  (.eval argVals.reverse (prog.funcs[targetId]).body k) := by
              cases hArgs with
              | nil =>
                simp only [evalArgsFuel, Option.some.injEq,
                  Except.ok.injEq] at hArgsEv
                subst hArgsEv
                have hArity0 : (prog.funcs[targetId]).arity = 0 := by
                  simpa using hLen.symm
                exact stepsPlus_single (.callEmpty hTargetProg hArity0)
              | @cons _ a rest t ts hA hRest =>
                have hArgsSound :=
                  evalArgsFuel_sound hProg hBound hSig hEnv hA hRest [] k
                    (fuel := fuel' + 1)
                rw [hArgsEv] at hArgsSound
                simp only [List.append_nil] at hArgsSound
                have hArityC :
                    (a :: rest).length = (prog.funcs[targetId]).arity := by
                  have := ArgsHasType.cons hA hRest
                  rw [this.length_eq, ← hParams, hFn.arity_eq]
                exact stepsPlus_step_steps (.callCons hTargetProg hArityC)
                  hArgsSound
            obtain ⟨n', hLt, hN'⟩ := stepsN_after_stepsPlus hPlus hN
            have hBodyTyped :
                ExprHasType sigs targetId ps.reverse
                  (prog.funcs[targetId]).body (sigs[targetId]).ret := by
              simpa [hParams] using hFn.body_typed
            have hFuel :=
              evalExprFuel_none_min_steps hProg hArgValsTy.reverse
                hBodyTyped hNone hN'
            omega
    | @pair _ a b _ _ hA hB =>
      unfold evalExprFuel at hNone
      cases hAEv : evalExprFuel fuel prog env a with
      | none =>
        obtain ⟨n', hLt, hN'⟩ :=
          stepsN_after_stepsPlus (stepsPlus_single .pair) hN
        have hFuel := evalExprFuel_none_min_steps hProg hEnv hA hAEv hN'
        omega
      | some rA =>
        cases rA with
        | error t => simp [hAEv] at hNone
        | ok va =>
          cases hBEv : evalExprFuel fuel prog env b with
          | none =>
            have hASound :=
              evalExprFuel_sound hProg hEnv hA (.pairLeft env b :: k)
                (fuel := fuel)
            rw [hAEv] at hASound
            have hPlus :
                StepsPlus prog (.eval env (.pair a b) k)
                  (.eval env b (.pairRight va :: k)) :=
              stepsPlus_step_steps .pair
                (hASound.trans (.single .retPairLeft))
            obtain ⟨n', hLt, hN'⟩ := stepsN_after_stepsPlus hPlus hN
            have hFuel := evalExprFuel_none_min_steps hProg hEnv hB hBEv hN'
            omega
          | some rB =>
            cases rB with
            | error t => simp [hAEv, hBEv] at hNone
            | ok vb => simp [hAEv, hBEv] at hNone
    | @fst _ p _ _ hP =>
      unfold evalExprFuel at hNone
      cases hPEv : evalExprFuel fuel prog env p with
      | none =>
        obtain ⟨n', hLt, hN'⟩ :=
          stepsN_after_stepsPlus (stepsPlus_single .fst) hN
        have hFuel := evalExprFuel_none_min_steps hProg hEnv hP hPEv hN'
        omega
      | some rP =>
        cases rP with
        | error t => simp [hPEv] at hNone
        | ok vp =>
          cases vp <;> simp [hPEv] at hNone
    | @snd _ p _ _ hP =>
      unfold evalExprFuel at hNone
      cases hPEv : evalExprFuel fuel prog env p with
      | none =>
        obtain ⟨n', hLt, hN'⟩ :=
          stepsN_after_stepsPlus (stepsPlus_single .snd) hN
        have hFuel := evalExprFuel_none_min_steps hProg hEnv hP hPEv hN'
        omega
      | some rP =>
        cases rP with
        | error t => simp [hPEv] at hNone
        | ok vp =>
          cases vp <;> simp [hPEv] at hNone
  termination_by (fuel, sizeOf expr)

  private theorem evalArgsFuel_none_min_steps {prog : RProgram}
      {sigs : Array FuncSig} (hProg : ProgramTyping prog sigs)
      {fuel bound : Nat} {ctx : List RTy} {env : List Value}
      {targetId : Nat} {done : List Value}
      {a : RExpr} {rest : List RExpr} {t : RTy} {ts : List RTy}
      (hEnv : EnvHasType env ctx)
      (hA : ExprHasType sigs bound ctx a t)
      (hRest : ArgsHasType sigs bound ctx rest ts)
      (hNone : evalArgsFuel fuel prog env (a :: rest) = none)
      {k : List Frame} {n : Nat} {res : Except Trap Value}
      (hN : StepsN prog n (.eval env a (.callArg targetId env done rest :: k))
        (finalState res)) :
      fuel < n := by
    unfold evalArgsFuel at hNone
    cases hAEv : evalExprFuel fuel prog env a with
    | none =>
      exact evalExprFuel_none_min_steps hProg hEnv hA hAEv hN
    | some rA =>
      cases rA with
      | error t => simp [hAEv] at hNone
      | ok v =>
        simp only [hAEv] at hNone
        cases hRest with
        | nil => simp [evalArgsFuel] at hNone
        | @cons _ next rest' tNext ts' hNext hRest' =>
          have hASound :=
            evalExprFuel_sound hProg hEnv hA
              (.callArg targetId env done (next :: rest') :: k) (fuel := fuel)
          rw [hAEv] at hASound
          have hPlus :
              StepsPlus prog
                (.eval env a (.callArg targetId env done (next :: rest') :: k))
                (.eval env next
                  (.callArg targetId env (v :: done) rest' :: k)) := by
            cases hASound with
            | step hS hR =>
              exact ⟨_, hS, hR.trans (.single .retCallArgNext)⟩
          obtain ⟨n', hLt, hN'⟩ := stepsN_after_stepsPlus hPlus hN
          cases hRestEv : evalArgsFuel fuel prog env (next :: rest') with
          | none =>
            have hFuel :=
              evalArgsFuel_none_min_steps hProg hEnv hNext hRest' hRestEv hN'
            omega
          | some rRest =>
            cases rRest <;> simp [hRestEv] at hNone
  termination_by (fuel, sizeOf (a :: rest))
end

public theorem evalExprFuel_complete_of_steps {prog : RProgram}
    {sigs : Array FuncSig} (hProg : ProgramTyping prog sigs)
    {bound : Nat} {ctx : List RTy} {env : List Value}
    {expr : RExpr} {ty : RTy} {res : Except Trap Value}
    (hEnv : EnvHasType env ctx)
    (hExpr : ExprHasType sigs bound ctx expr ty)
    (hSteps : Steps prog (.eval env expr []) (finalState res)) :
    ∃ n, evalExprFuel n prog env expr = some res := by
  obtain ⟨n, hN⟩ := steps_to_stepsN hSteps
  cases hEv : evalExprFuel n prog env expr with
  | none =>
    have hLt := evalExprFuel_none_min_steps hProg hEnv hExpr hEv hN
    omega
  | some res' =>
    have hSound := evalExprFuel_sound hProg hEnv hExpr [] (fuel := n)
    rw [hEv] at hSound
    have hSound' : Steps prog (.eval env expr []) (finalState res') := by
      cases res' with
      | ok v => exact hSound
      | error t => exact hSound
    have hEq := steps_deterministic_final hSound' hSteps
    subst hEq
    exact ⟨n, hEv⟩

public theorem evalFuel_complete_of_steps {prog : RProgram}
    (hWf : WellFormed prog) (hMain : prog.mainId < prog.funcs.size)
    {res : Except Trap Value}
    (hSteps : Steps prog (initState prog hMain) (finalState res)) :
    ∃ n, evalFuel n prog = some res := by
  obtain ⟨sigs, hProg⟩ := hWf
  have hFn := hProg.funcs_typed prog.mainId hMain
  have hBodyTyped :
      ExprHasType sigs prog.mainId [] (prog.funcs[prog.mainId]).body
        (sigs[prog.mainId]'(hProg.size_eq ▸ hMain)).ret := by
    have h := hFn.body_typed
    simpa [hProg.main_params] using h
  obtain ⟨n, hEv⟩ := evalExprFuel_complete_of_steps hProg .nil hBodyTyped hSteps
  refine ⟨n, ?_⟩
  simp [evalFuel, hMain, hEv]

/-- Main theorem: for well-formed programs, fuel-indexed `evalFuel` matches
    CEK small-step semantics across both `Value` and `Trap` bubbling. -/
public theorem eval_correct {prog : RProgram} (hWf : WellFormed prog)
    (hMain : prog.mainId < prog.funcs.size) (res : Except Trap Value) :
    (∃ n, evalFuel n prog = some res) ↔
      Steps prog (initState prog hMain) (finalState res) :=
  ⟨fun ⟨_, h⟩ => evalFuel_sound hWf hMain h,
    evalFuel_complete_of_steps hWf hMain⟩

end Proof.Runtime
