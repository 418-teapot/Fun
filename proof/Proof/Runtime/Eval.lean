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
        (hBound : targetId < bound) (hSig : targetId < sigs.size) :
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

/-- Well-formedness: `targetId < fid` acyclic calls, reversed param
    de Bruijn binding, typed ops, and zero-arg `main`. -/
public inductive WellFormed (prog : RProgram) : Prop where
  | intro (sigs : Array FuncSig) (typing : ProgramTyping prog sigs) :
    WellFormed prog

mutual
  public theorem evalExpr_preserves_type {prog : RProgram}
      {sigs : Array FuncSig} (hProg : ProgramTyping prog sigs)
      {bound : Nat} {ctx : List RTy} {env : List Value}
      {expr : RExpr} {ty : RTy} {v : Value}
      (hEnv : EnvHasType env ctx)
      (hExpr : ExprHasType sigs bound ctx expr ty)
      (hEval : evalExpr prog bound env expr = .ok v) :
      ValHasType v ty := by
    cases hExpr with
    | int _ =>
      simp [evalExpr] at hEval
      subst hEval
      exact .int rfl
    | bool _ =>
      simp [evalExpr] at hEval
      subst hEval
      exact .bool _
    | unit =>
      simp [evalExpr] at hEval
      subst hEval
      exact .unit
    | trap _ _ =>
      simp [evalExpr] at hEval
    | var hGet =>
      obtain ⟨w, hw, hTy⟩ := hEnv.lookup hGet
      simp [evalExpr, hw] at hEval
      subst hEval
      exact hTy
    | @letIn _ val body t1 _ hVal hBody =>
      unfold evalExpr at hEval
      cases hValEval : evalExpr prog bound env val with
      | error t =>
        simp [hValEval, Bind.bind, Except.bind] at hEval
      | ok w =>
        simp [hValEval, Bind.bind, Except.bind] at hEval
        have hwTy := evalExpr_preserves_type hProg hEnv hVal hValEval
        exact evalExpr_preserves_type hProg (.cons hwTy hEnv) hBody hEval
    | @seq _ first second _ _ hFirst hSecond =>
      unfold evalExpr at hEval
      cases hFirstEval : evalExpr prog bound env first with
      | error t =>
        simp [hFirstEval, Bind.bind, Except.bind] at hEval
      | ok _ =>
        simp [hFirstEval, Bind.bind, Except.bind] at hEval
        exact evalExpr_preserves_type hProg hEnv hSecond hEval
    | @ifElse _ cond thenBranch elseBranch _ hC hT hE =>
      unfold evalExpr at hEval
      cases hCEval : evalExpr prog bound env cond with
      | error t =>
        simp [hCEval, Bind.bind, Except.bind] at hEval
      | ok cv =>
        have hCTy := evalExpr_preserves_type hProg hEnv hC hCEval
        cases hCTy with
        | bool b =>
          cases b with
          | false =>
            simp [hCEval, Bind.bind, Except.bind] at hEval
            exact evalExpr_preserves_type hProg hEnv hE hEval
          | true =>
            simp [hCEval, Bind.bind, Except.bind] at hEval
            exact evalExpr_preserves_type hProg hEnv hT hEval
    | @bin _ op ty l r hL hR =>
      unfold evalExpr at hEval
      cases hLEval : evalExpr prog bound env l with
      | error t =>
        simp [hLEval, Bind.bind, Except.bind] at hEval
      | ok lv =>
        cases hREval : evalExpr prog bound env r with
        | error t =>
          simp [hLEval, hREval, Bind.bind, Except.bind] at hEval
        | ok rv =>
          have hLTy := evalExpr_preserves_type hProg hEnv hL hLEval
          have hRTy := evalExpr_preserves_type hProg hEnv hR hREval
          cases hLTy with | int ha =>
          cases hRTy with | int hb =>
          have hTy := ha.trans hb.symm
          cases op <;> simp [hLEval, hREval, Bind.bind, Except.bind] at hEval
          · rw [IntVal.wrappingAdd?_eq_some hTy] at hEval
            cases hEval
            exact .int (by simp [ha])
          · rw [IntVal.wrappingSub?_eq_some hTy] at hEval
            cases hEval
            exact .int (by simp [ha])
          · rw [IntVal.wrappingMul?_eq_some hTy] at hEval
            cases hEval
            exact .int (by simp [ha])
          · simp only [evalDivRem, hTy, beq_self_eq_true, ↓reduceIte] at hEval
            split at hEval
            · simp at hEval
            · split at hEval
              · simp at hEval
              · rw [IntVal.div?_eq_some hTy] at hEval
                cases hEval
                exact .int (by simp [ha])
          · simp only [evalDivRem, hTy, beq_self_eq_true, ↓reduceIte] at hEval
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
    | @call _ targetId args hBound hSig hArgs =>
      have hTargetProg : targetId < prog.funcs.size := hProg.size_eq ▸ hSig
      have hFn := hProg.funcs_typed targetId hTargetProg
      unfold evalExpr at hEval
      simp only [hBound, hTargetProg, ↓reduceDIte] at hEval
      cases hArgsEval : evalArgs prog bound env args with
      | error t =>
        simp [hArgsEval, Bind.bind, Except.bind] at hEval
      | ok argVals =>
        have hArgValsTy := evalArgs_preserves_type hProg hEnv hArgs hArgsEval
        have hLen : argVals.length = (prog.funcs[targetId]).arity := by
          rw [hArgValsTy.length_eq, hFn.arity_eq]
        simp [hArgsEval, hLen, Bind.bind, Except.bind] at hEval
        exact evalExpr_preserves_type hProg hArgValsTy.reverse
          hFn.body_typed hEval
    | @pair _ a b _ _ hA hB =>
      unfold evalExpr at hEval
      cases hAEval : evalExpr prog bound env a with
      | error t =>
        simp [hAEval, Bind.bind, Except.bind] at hEval
      | ok va =>
        cases hBEval : evalExpr prog bound env b with
        | error t =>
          simp [hAEval, hBEval, Bind.bind, Except.bind] at hEval
        | ok vb =>
          simp [hAEval, hBEval, Bind.bind, Except.bind] at hEval
          subst hEval
          exact .pair (evalExpr_preserves_type hProg hEnv hA hAEval)
            (evalExpr_preserves_type hProg hEnv hB hBEval)
    | @fst _ p _ _ hP =>
      unfold evalExpr at hEval
      cases hPEval : evalExpr prog bound env p with
      | error t =>
        simp [hPEval, Bind.bind, Except.bind] at hEval
      | ok vp =>
        have hPTy := evalExpr_preserves_type hProg hEnv hP hPEval
        cases hPTy with
        | pair hA _ =>
          simp [hPEval, Bind.bind, Except.bind] at hEval
          subst hEval
          exact hA
    | @snd _ p _ _ hP =>
      unfold evalExpr at hEval
      cases hPEval : evalExpr prog bound env p with
      | error t =>
        simp [hPEval, Bind.bind, Except.bind] at hEval
      | ok vp =>
        have hPTy := evalExpr_preserves_type hProg hEnv hP hPEval
        cases hPTy with
        | pair _ hB =>
          simp [hPEval, Bind.bind, Except.bind] at hEval
          subst hEval
          exact hB
  termination_by (bound, sizeOf expr)

  public theorem evalArgs_preserves_type {prog : RProgram}
      {sigs : Array FuncSig} (hProg : ProgramTyping prog sigs)
      {bound : Nat} {ctx : List RTy} {env : List Value}
      {args : List RExpr} {ts : List RTy} {vs : List Value}
      (hEnv : EnvHasType env ctx)
      (hArgs : ArgsHasType sigs bound ctx args ts)
      (hEval : evalArgs prog bound env args = .ok vs) :
      EnvHasType vs ts := by
    cases hArgs with
    | nil =>
      simp [evalArgs] at hEval
      subst hEval
      exact .nil
    | @cons _ a rest t ts' hA hRest =>
      unfold evalArgs at hEval
      cases hAEval : evalExpr prog bound env a with
      | error err =>
        simp [hAEval, Bind.bind, Except.bind] at hEval
      | ok v =>
        cases hRestEval : evalArgs prog bound env rest with
        | error err =>
          simp [hAEval, hRestEval, Bind.bind, Except.bind] at hEval
        | ok restVals =>
          simp [hAEval, hRestEval, Bind.bind, Except.bind] at hEval
          subst hEval
          have hvTy := evalExpr_preserves_type hProg hEnv hA hAEval
          have hRestTy :=
            evalArgs_preserves_type hProg hEnv hRest hRestEval
          exact .cons hvTy hRestTy
  termination_by (bound, sizeOf args)
end

mutual
  /-- Well-founded mutual induction over `(bound, sizeOf expr)` matching
      `Eval.lean`, generalized over arbitrary continuation stack `k`. -/
  public theorem evalExpr_sound {prog : RProgram} {sigs : Array FuncSig}
      (hProg : ProgramTyping prog sigs) {bound : Nat} {ctx : List RTy}
      {env : List Value} {expr : RExpr} {ty : RTy}
      (hEnv : EnvHasType env ctx)
      (hExpr : ExprHasType sigs bound ctx expr ty)
      (k : List Frame) :
      match evalExpr prog bound env expr with
      | .ok v => Steps prog (.eval env expr k) (.ret v k)
      | .error t => Steps prog (.eval env expr k) (.trap t k) := by
    cases hExpr with
    | int _ =>
      simp only [evalExpr]
      exact .single .int
    | bool _ =>
      simp only [evalExpr]
      exact .single .bool
    | unit =>
      simp only [evalExpr]
      exact .single .unit
    | trap _ _ =>
      simp only [evalExpr]
      exact .single .trap
    | var hGet =>
      obtain ⟨w, hw, _⟩ := hEnv.lookup hGet
      simp only [evalExpr, hw]
      exact .single (.var hw)
    | @letIn _ val body t1 t2 hVal hBody =>
      have ihVal := evalExpr_sound hProg hEnv hVal (.letBody env body :: k)
      unfold evalExpr
      cases hValEval : evalExpr prog bound env val with
      | error t =>
        simp only [hValEval] at ihVal
        simp only [Bind.bind, Except.bind]
        exact .step .letIn (ihVal.trans (.single .trapBubble))
      | ok v =>
        simp only [hValEval] at ihVal
        have hvTy := evalExpr_preserves_type hProg hEnv hVal hValEval
        have ihBody := evalExpr_sound hProg (.cons hvTy hEnv) hBody k
        simp only [Bind.bind, Except.bind]
        cases hBodyEval : evalExpr prog bound (v :: env) body with
        | error t =>
          simp only [hBodyEval] at ihBody
          exact .step .letIn (ihVal.trans (.step .retLetBody ihBody))
        | ok res =>
          simp only [hBodyEval] at ihBody
          exact .step .letIn (ihVal.trans (.step .retLetBody ihBody))
    | @seq _ first second _ _ hFirst hSecond =>
      have ihFirst := evalExpr_sound hProg hEnv hFirst (.seqR env second :: k)
      unfold evalExpr
      cases hFirstEval : evalExpr prog bound env first with
      | error t =>
        simp only [hFirstEval] at ihFirst
        simp only [Bind.bind, Except.bind]
        exact .step .seq (ihFirst.trans (.single .trapBubble))
      | ok _ =>
        simp only [hFirstEval] at ihFirst
        have ihSecond := evalExpr_sound hProg hEnv hSecond k
        simp only [Bind.bind, Except.bind]
        cases hSecondEval : evalExpr prog bound env second with
        | error t =>
          simp only [hSecondEval] at ihSecond
          exact .step .seq (ihFirst.trans (.step .retSeq ihSecond))
        | ok _ =>
          simp only [hSecondEval] at ihSecond
          exact .step .seq (ihFirst.trans (.step .retSeq ihSecond))
    | @ifElse _ cond thenBranch elseBranch _ hC hT hE =>
      have ihC :=
        evalExpr_sound hProg hEnv hC (.ifBranch env thenBranch elseBranch :: k)
      unfold evalExpr
      cases hCEval : evalExpr prog bound env cond with
      | error t =>
        simp only [hCEval] at ihC
        simp only [Bind.bind, Except.bind]
        exact .step .ifElse (ihC.trans (.single .trapBubble))
      | ok cv =>
        simp only [hCEval] at ihC
        have hCTy := evalExpr_preserves_type hProg hEnv hC hCEval
        cases hCTy with
        | bool b =>
          cases b with
          | false =>
            have ihE := evalExpr_sound hProg hEnv hE k
            simp only [Bind.bind, Except.bind]
            cases hEEval : evalExpr prog bound env elseBranch with
            | error t =>
              simp only [hEEval] at ihE
              exact .step .ifElse (ihC.trans (.step .retIfFalse ihE))
            | ok _ =>
              simp only [hEEval] at ihE
              exact .step .ifElse (ihC.trans (.step .retIfFalse ihE))
          | true =>
            have ihT := evalExpr_sound hProg hEnv hT k
            simp only [Bind.bind, Except.bind]
            cases hTEval : evalExpr prog bound env thenBranch with
            | error t =>
              simp only [hTEval] at ihT
              exact .step .ifElse (ihC.trans (.step .retIfTrue ihT))
            | ok _ =>
              simp only [hTEval] at ihT
              exact .step .ifElse (ihC.trans (.step .retIfTrue ihT))
    | @bin _ op ty l r hL hR =>
      have ihL := evalExpr_sound hProg hEnv hL (.binLeft op env r :: k)
      unfold evalExpr
      cases hLEval : evalExpr prog bound env l with
      | error t =>
        simp only [hLEval] at ihL
        simp only [Bind.bind, Except.bind]
        exact .step .bin (ihL.trans (.single .trapBubble))
      | ok lv =>
        simp only [hLEval] at ihL
        have hLTy := evalExpr_preserves_type hProg hEnv hL hLEval
        cases hLTy with | int ha =>
        rename_i a
        have ihR :=
          evalExpr_sound hProg hEnv hR (.binRight op (.int a) :: k)
        cases hREval : evalExpr prog bound env r with
        | error t =>
          simp only [hREval] at ihR
          simp only [Bind.bind, Except.bind]
          exact .step .bin
            (ihL.trans (.step .retBinLeft (ihR.trans (.single .trapBubble))))
        | ok rv =>
          simp only [hREval] at ihR
          have hRTy := evalExpr_preserves_type hProg hEnv hR hREval
          cases hRTy with | int hb =>
          rename_i b
          have hTy := ha.trans hb.symm
          cases op <;> simp only [Bind.bind, Except.bind]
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
                  (ihR.trans (.single (.retBinDivUncheckedZero hTy hZero)))))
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
                  (ihR.trans (.single (.retBinRemUncheckedZero hTy hZero)))))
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
        have hBodySound := evalExpr_sound hProg .nil hBodyTyped k
        unfold evalExpr
        simp only [hBound, hTargetProg, ↓reduceDIte, evalArgs, List.length_nil,
          hArity, beq_self_eq_true, ↓reduceIte, List.reverse_nil,
          Bind.bind, Except.bind]
        cases hBodyEval :
            evalExpr prog targetId [] (prog.funcs[targetId]).body with
        | error t =>
          simp only [hBodyEval] at hBodySound
          exact .step (.callEmpty hTargetProg hArity) hBodySound
        | ok v =>
          simp only [hBodyEval] at hBodySound
          exact .step (.callEmpty hTargetProg hArity) hBodySound
      | @cons _ a rest t ts hA hRest =>
        have hArgsLen : (a :: rest).length = (prog.funcs[targetId]).arity := by
          have := ArgsHasType.cons hA hRest
          rw [this.length_eq, ← hParams, hFn.arity_eq]
        have hArgsSound :=
          evalArgs_sound hProg hBound hSig hEnv hA hRest [] k
        unfold evalExpr
        simp only [hBound, hTargetProg, ↓reduceDIte]
        cases hArgsEval : evalArgs prog bound env (a :: rest) with
        | error err =>
          simp only [hArgsEval] at hArgsSound
          simp only [Bind.bind, Except.bind]
          exact .step (.callCons hTargetProg hArgsLen) hArgsSound
        | ok argVals =>
          simp only [hArgsEval, List.append_nil] at hArgsSound
          have hArgValsTy := evalArgs_preserves_type hProg hEnv
            (hParams ▸ ArgsHasType.cons hA hRest) hArgsEval
          have hLen : argVals.length = (prog.funcs[targetId]).arity := by
            rw [hArgValsTy.length_eq, hFn.arity_eq]
          have hBodySound :=
            evalExpr_sound hProg hArgValsTy.reverse hFn.body_typed k
          simp only [hLen, beq_self_eq_true, ↓reduceIte,
            Bind.bind, Except.bind]
          cases hBodyEval :
              evalExpr prog targetId argVals.reverse
                (prog.funcs[targetId]).body with
          | error err =>
            simp only [hBodyEval] at hBodySound
            exact .step (.callCons hTargetProg hArgsLen)
              (hArgsSound.trans hBodySound)
          | ok v =>
            simp only [hBodyEval] at hBodySound
            exact .step (.callCons hTargetProg hArgsLen)
              (hArgsSound.trans hBodySound)
    | @pair _ a b _ _ hA hB =>
      have ihA := evalExpr_sound hProg hEnv hA (.pairLeft env b :: k)
      unfold evalExpr
      cases hAEval : evalExpr prog bound env a with
      | error t =>
        simp only [hAEval] at ihA
        simp only [Bind.bind, Except.bind]
        exact .step .pair (ihA.trans (.single .trapBubble))
      | ok va =>
        simp only [hAEval] at ihA
        have ihB := evalExpr_sound hProg hEnv hB (.pairRight va :: k)
        cases hBEval : evalExpr prog bound env b with
        | error t =>
          simp only [hBEval] at ihB
          simp only [Bind.bind, Except.bind]
          exact .step .pair
            (ihA.trans (.step .retPairLeft (ihB.trans (.single .trapBubble))))
        | ok vb =>
          simp only [hBEval] at ihB
          simp only [Bind.bind, Except.bind]
          exact .step .pair
            (ihA.trans (.step .retPairLeft (ihB.trans (.single .retPairRight))))
    | @fst _ p _ _ hP =>
      have ihP := evalExpr_sound hProg hEnv hP (.fstFrame :: k)
      unfold evalExpr
      cases hPEval : evalExpr prog bound env p with
      | error t =>
        simp only [hPEval] at ihP
        simp only [Bind.bind, Except.bind]
        exact .step .fst (ihP.trans (.single .trapBubble))
      | ok vp =>
        simp only [hPEval] at ihP
        have hPTy := evalExpr_preserves_type hProg hEnv hP hPEval
        cases hPTy
        simp only [Bind.bind, Except.bind]
        exact .step .fst (ihP.trans (.single .retFst))
    | @snd _ p _ _ hP =>
      have ihP := evalExpr_sound hProg hEnv hP (.sndFrame :: k)
      unfold evalExpr
      cases hPEval : evalExpr prog bound env p with
      | error t =>
        simp only [hPEval] at ihP
        simp only [Bind.bind, Except.bind]
        exact .step .snd (ihP.trans (.single .trapBubble))
      | ok vp =>
        simp only [hPEval] at ihP
        have hPTy := evalExpr_preserves_type hProg hEnv hP hPEval
        cases hPTy
        simp only [Bind.bind, Except.bind]
        exact .step .snd (ihP.trans (.single .retSnd))
  termination_by (bound, sizeOf expr)

  public theorem evalArgs_sound {prog : RProgram} {sigs : Array FuncSig}
      (hProg : ProgramTyping prog sigs) {bound : Nat} {ctx : List RTy}
      {env : List Value} {targetId : Nat}
      (hBound : targetId < bound) (hSig : targetId < sigs.size)
      {a : RExpr} {rest : List RExpr} {t : RTy} {ts : List RTy}
      (hEnv : EnvHasType env ctx)
      (hA : ExprHasType sigs bound ctx a t)
      (hRest : ArgsHasType sigs bound ctx rest ts)
      (done : List Value) (k : List Frame) :
      match evalArgs prog bound env (a :: rest) with
      | .ok argVals =>
        Steps prog (.eval env a (.callArg targetId env done rest :: k))
          (.eval (argVals.reverse ++ done)
            (prog.funcs[targetId]'(hProg.size_eq ▸ hSig)).body k)
      | .error err =>
        Steps prog (.eval env a (.callArg targetId env done rest :: k))
          (.trap err k) := by
    have hTargetProg : targetId < prog.funcs.size := hProg.size_eq ▸ hSig
    have ihA :=
      evalExpr_sound hProg hEnv hA (.callArg targetId env done rest :: k)
    unfold evalArgs
    cases hAEval : evalExpr prog bound env a with
    | error err =>
      simp only [hAEval] at ihA
      simp only [Bind.bind, Except.bind]
      exact ihA.trans (.single .trapBubble)
    | ok v =>
      simp only [hAEval] at ihA
      cases hRest with
      | nil =>
        simp only [evalArgs, Bind.bind, Except.bind, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.singleton_append]
        exact ihA.trans (.single (.retCallArgDone hTargetProg))
      | @cons _ next rest' tNext ts' hNext hRest' =>
        have ihRest := evalArgs_sound hProg hBound hSig hEnv hNext hRest'
          (v :: done) k
        cases hRestEval : evalArgs prog bound env (next :: rest') with
        | error err =>
          simp only [hRestEval] at ihRest
          simp only [Bind.bind, Except.bind]
          exact ihA.trans (.step .retCallArgNext ihRest)
        | ok restVals =>
          simp only [hRestEval] at ihRest
          simp only [Bind.bind, Except.bind, List.reverse_cons,
            List.append_assoc, List.singleton_append]
          exact ihA.trans (.step .retCallArgNext ihRest)
  termination_by (bound, sizeOf (a :: rest))
end

public theorem eval_sound {prog : RProgram} (hWf : WellFormed prog)
    (hMain : prog.mainId < prog.funcs.size) {res : Except Trap Value}
    (hEval : eval prog = res) :
    Steps prog (initState prog hMain) (finalState res) := by
  obtain ⟨sigs, hProg⟩ := hWf
  have hFn := hProg.funcs_typed prog.mainId hMain
  have hBodyTyped :
      ExprHasType sigs prog.mainId [] (prog.funcs[prog.mainId]).body
        (sigs[prog.mainId]'(hProg.size_eq ▸ hMain)).ret := by
    have h := hFn.body_typed
    simpa [hProg.main_params] using h
  have hSound := evalExpr_sound hProg .nil hBodyTyped []
  have hEvalUnfold :
      eval prog =
        evalExpr prog prog.mainId [] (prog.funcs[prog.mainId]).body := by
    simp [eval, hMain]
  rw [← hEvalUnfold, hEval] at hSound
  cases res with
  | ok v => exact hSound
  | error t => exact hSound

public theorem eval_complete {prog : RProgram} (hWf : WellFormed prog)
    (hMain : prog.mainId < prog.funcs.size) {res : Except Trap Value}
    (hSteps : Steps prog (initState prog hMain) (finalState res)) :
    eval prog = res := by
  have hSound := eval_sound hWf hMain rfl
  exact steps_deterministic_final hSound hSteps

/-- Main theorem: for well-formed programs, fuel-free `eval` matches CEK
    small-step semantics (iff) across both `Value` and `Trap` bubbling. -/
public theorem eval_correct {prog : RProgram} (hWf : WellFormed prog)
    (hMain : prog.mainId < prog.funcs.size) (res : Except Trap Value) :
    eval prog = res ↔ Steps prog (initState prog hMain) (finalState res) :=
  ⟨eval_sound hWf hMain, eval_complete hWf hMain⟩

end Proof.Runtime
