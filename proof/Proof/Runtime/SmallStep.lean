module

public import Fun.Runtime.IR

namespace Proof.Runtime

open Fun.Runtime

public inductive Frame where
  | letBody (env : List Value) (body : RExpr)
  | seqR (env : List Value) (second : RExpr)
  | ifBranch (env : List Value) (thenBranch elseBranch : RExpr)
  | binLeft (op : RBinOp) (env : List Value) (right : RExpr)
  | binRight (op : RBinOp) (lv : Value)
  | callArg (targetId : Nat) (env : List Value)
      (done : List Value) (rest : List RExpr)
  | pairLeft (env : List Value) (snd : RExpr)
  | pairRight (fstVal : Value)
  | fstFrame
  | sndFrame
  deriving Repr, BEq

public inductive State where
  | eval (env : List Value) (expr : RExpr) (stack : List Frame)
  | ret (val : Value) (stack : List Frame)
  | trap (t : Trap) (stack : List Frame)
  deriving Repr, BEq

/-- Independent CEK small-step spec with explicit frames: strict
    left-to-right, no fallback rules, `trapBubble` propagates all `Trap`s. -/
public inductive Step (prog : RProgram) : State → State → Prop where
  | num {env : List Value} {v : BitVec 64} {k : List Frame} :
    Step prog (.eval env (.num v) k) (.ret (.u64 v) k)
  | bool {env : List Value} {b : Bool} {k : List Frame} :
    Step prog (.eval env (.bool b) k) (.ret (.bool b) k)
  | unit {env : List Value} {k : List Frame} :
    Step prog (.eval env .unit k) (.ret .unit k)
  | trap {env : List Value} {t : Trap} {k : List Frame} :
    Step prog (.eval env (.trap t) k) (.trap t k)
  | var {env : List Value} {idx : Nat} {v : Value} {k : List Frame} :
    env[idx]? = some v →
    Step prog (.eval env (.var idx) k) (.ret v k)
  | letIn {env : List Value} {val body : RExpr} {k : List Frame} :
    Step prog (.eval env (.letIn val body) k)
      (.eval env val (.letBody env body :: k))
  | retLetBody {v : Value} {env : List Value} {body : RExpr}
      {k : List Frame} :
    Step prog (.ret v (.letBody env body :: k)) (.eval (v :: env) body k)
  | seq {env : List Value} {first second : RExpr} {k : List Frame} :
    Step prog (.eval env (.seq first second) k)
      (.eval env first (.seqR env second :: k))
  | retSeq {v : Value} {env : List Value} {second : RExpr} {k : List Frame} :
    Step prog (.ret v (.seqR env second :: k)) (.eval env second k)
  | ifElse {env : List Value} {c t e : RExpr} {k : List Frame} :
    Step prog (.eval env (.ifElse c t e) k)
      (.eval env c (.ifBranch env t e :: k))
  | retIfTrue {env : List Value} {t e : RExpr} {k : List Frame} :
    Step prog (.ret (.bool true) (.ifBranch env t e :: k)) (.eval env t k)
  | retIfFalse {env : List Value} {t e : RExpr} {k : List Frame} :
    Step prog (.ret (.bool false) (.ifBranch env t e :: k)) (.eval env e k)
  | bin {env : List Value} {op : RBinOp} {l r : RExpr} {k : List Frame} :
    Step prog (.eval env (.bin op l r) k)
      (.eval env l (.binLeft op env r :: k))
  | retBinLeft {lv : Value} {op : RBinOp} {env : List Value} {r : RExpr}
      {k : List Frame} :
    Step prog (.ret lv (.binLeft op env r :: k))
      (.eval env r (.binRight op lv :: k))
  | retBinWrappingAdd {a b : BitVec 64} {k : List Frame} :
    Step prog (.ret (.u64 b) (.binRight .wrappingAdd (.u64 a) :: k))
      (.ret (.u64 (a + b)) k)
  | retBinCheckedAddOk {a b : BitVec 64} {k : List Frame} :
    a.toNat + b.toNat ≤ 18446744073709551615 →
    Step prog (.ret (.u64 b) (.binRight .checkedAdd (.u64 a) :: k))
      (.ret (.u64 (a + b)) k)
  | retBinCheckedAddOverflow {a b : BitVec 64} {k : List Frame} :
    a.toNat + b.toNat > 18446744073709551615 →
    Step prog (.ret (.u64 b) (.binRight .checkedAdd (.u64 a) :: k))
      (.trap .overflow k)
  | retBinCheckedDivOk {a b : BitVec 64} {k : List Frame} :
    b ≠ 0 →
    Step prog (.ret (.u64 b) (.binRight .checkedDiv (.u64 a) :: k))
      (.ret (.u64 (a / b)) k)
  | retBinCheckedDivZero {a : BitVec 64} {k : List Frame} :
    Step prog (.ret (.u64 0) (.binRight .checkedDiv (.u64 a) :: k))
      (.trap .divideByZero k)
  | retBinDivUncheckedOk {a b : BitVec 64} {k : List Frame} :
    b ≠ 0 →
    Step prog (.ret (.u64 b) (.binRight .divUnchecked (.u64 a) :: k))
      (.ret (.u64 (a / b)) k)
  | retBinDivUncheckedZero {a : BitVec 64} {k : List Frame} :
    Step prog (.ret (.u64 0) (.binRight .divUnchecked (.u64 a) :: k))
      (.trap .divideByZero k)
  | retBinEq {a b : BitVec 64} {k : List Frame} :
    Step prog (.ret (.u64 b) (.binRight .eq (.u64 a) :: k))
      (.ret (.bool (a == b)) k)
  | retBinNe {a b : BitVec 64} {k : List Frame} :
    Step prog (.ret (.u64 b) (.binRight .ne (.u64 a) :: k))
      (.ret (.bool (a != b)) k)
  | retBinLt {a b : BitVec 64} {k : List Frame} :
    Step prog (.ret (.u64 b) (.binRight .lt (.u64 a) :: k))
      (.ret (.bool (BitVec.ult a b)) k)
  | retBinLe {a b : BitVec 64} {k : List Frame} :
    Step prog (.ret (.u64 b) (.binRight .le (.u64 a) :: k))
      (.ret (.bool (BitVec.ule a b)) k)
  | callEmpty {env : List Value} {targetId : Nat} {k : List Frame}
      (h : targetId < prog.funcs.size) :
    (prog.funcs[targetId]).arity = 0 →
    Step prog (.eval env (.call targetId []) k)
      (.eval [] (prog.funcs[targetId]).body k)
  | callCons {env : List Value} {targetId : Nat} {a : RExpr}
      {rest : List RExpr} {k : List Frame}
      (h : targetId < prog.funcs.size) :
    (a :: rest).length = (prog.funcs[targetId]).arity →
    Step prog (.eval env (.call targetId (a :: rest)) k)
      (.eval env a (.callArg targetId env [] rest :: k))
  | retCallArgNext {v : Value} {targetId : Nat} {env done : List Value}
      {next : RExpr} {rest : List RExpr} {k : List Frame} :
    Step prog (.ret v (.callArg targetId env done (next :: rest) :: k))
      (.eval env next (.callArg targetId env (v :: done) rest :: k))
  | retCallArgDone {v : Value} {targetId : Nat} {env done : List Value}
      {k : List Frame} (h : targetId < prog.funcs.size) :
    Step prog (.ret v (.callArg targetId env done [] :: k))
      (.eval (v :: done) (prog.funcs[targetId]).body k)
  | pair {env : List Value} {a b : RExpr} {k : List Frame} :
    Step prog (.eval env (.pair a b) k) (.eval env a (.pairLeft env b :: k))
  | retPairLeft {va : Value} {env : List Value} {b : RExpr} {k : List Frame} :
    Step prog (.ret va (.pairLeft env b :: k))
      (.eval env b (.pairRight va :: k))
  | retPairRight {vb va : Value} {k : List Frame} :
    Step prog (.ret vb (.pairRight va :: k)) (.ret (.pair va vb) k)
  | fst {env : List Value} {p : RExpr} {k : List Frame} :
    Step prog (.eval env (.fst p) k) (.eval env p (.fstFrame :: k))
  | retFst {va vb : Value} {k : List Frame} :
    Step prog (.ret (.pair va vb) (.fstFrame :: k)) (.ret va k)
  | snd {env : List Value} {p : RExpr} {k : List Frame} :
    Step prog (.eval env (.snd p) k) (.eval env p (.sndFrame :: k))
  | retSnd {va vb : Value} {k : List Frame} :
    Step prog (.ret (.pair va vb) (.sndFrame :: k)) (.ret vb k)
  | trapBubble {t : Trap} {f : Frame} {k : List Frame} :
    Step prog (.trap t (f :: k)) (.trap t k)

public inductive Steps (prog : RProgram) : State → State → Prop where
  | refl (s : State) : Steps prog s s
  | step {s1 s2 s3 : State} :
    Step prog s1 s2 → Steps prog s2 s3 → Steps prog s1 s3

public theorem Steps.single {prog : RProgram} {s1 s2 : State}
    (h : Step prog s1 s2) : Steps prog s1 s2 :=
  .step h (.refl s2)

public theorem Steps.trans {prog : RProgram} {s1 s2 s3 : State}
    (h1 : Steps prog s1 s2) (h2 : Steps prog s2 s3) :
    Steps prog s1 s3 := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact .step hs (ih h2)

@[expose] public def initState (prog : RProgram)
    (hMain : prog.mainId < prog.funcs.size) : State :=
  .eval [] (prog.funcs[prog.mainId]).body []

@[expose] public def finalState : Except Trap Value → State
  | .ok v => .ret v []
  | .error t => .trap t []

public theorem step_deterministic {prog : RProgram} {s s1 s2 : State}
    (h1 : Step prog s s1) (h2 : Step prog s s2) : s1 = s2 := by
  cases h1 <;> cases h2 <;> try rfl
  case var.var =>
    rename_i hv1 _ hv2
    rw [hv1] at hv2
    cases hv2
    rfl
  case retBinCheckedAddOk.retBinCheckedAddOverflow =>
    rename_i hle hgt
    exact False.elim (Nat.not_lt.mpr hle hgt)
  case retBinCheckedAddOverflow.retBinCheckedAddOk =>
    rename_i hgt hle
    exact False.elim (Nat.not_lt.mpr hle hgt)
  case retBinCheckedDivOk.retBinCheckedDivZero =>
    rename_i hb
    exact False.elim (hb rfl)
  case retBinCheckedDivZero.retBinCheckedDivOk =>
    rename_i hb
    exact False.elim (hb rfl)
  case retBinDivUncheckedOk.retBinDivUncheckedZero =>
    rename_i hb
    exact False.elim (hb rfl)
  case retBinDivUncheckedZero.retBinDivUncheckedOk =>
    rename_i hb
    exact False.elim (hb rfl)

public theorem finalState_irreducible {prog : RProgram}
    {res : Except Trap Value} {s' : State} :
    ¬ Step prog (finalState res) s' := by
  cases res <;> intro h <;> cases h

private theorem finalState_inj {r1 r2 : Except Trap Value}
    (h : finalState r1 = finalState r2) : r1 = r2 := by
  cases r1 with
  | ok v1 =>
    cases r2 with
    | ok v2 => simp [finalState] at h; rw [h]
    | error _ => simp [finalState] at h
  | error t1 =>
    cases r2 with
    | ok _ => simp [finalState] at h
    | error t2 =>
      cases t1 <;> cases t2 <;> simp [finalState] at h <;> rfl

/-- Combines `step_deterministic` and `finalState_irreducible` to prove
    final states unique (used by `eval_complete`). -/
public theorem steps_deterministic_final {prog : RProgram} {s : State}
    {r1 r2 : Except Trap Value}
    (h1 : Steps prog s (finalState r1))
    (h2 : Steps prog s (finalState r2)) :
    r1 = r2 := by
  generalize hsEnd : finalState r1 = sEnd at h1
  induction h1 generalizing r2 with
  | refl =>
    cases h2 with
    | refl => exact finalState_inj hsEnd
    | step hs _ =>
      rw [← hsEnd] at hs
      exact False.elim (finalState_irreducible hs)
  | step hs1 _ ih =>
    cases h2 with
    | refl => exact False.elim (finalState_irreducible hs1)
    | step hs2 h2' =>
      cases step_deterministic hs1 hs2
      exact ih h2' hsEnd

end Proof.Runtime
