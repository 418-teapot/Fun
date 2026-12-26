module

namespace Fun.Common

public inductive IntWidth where
  | w8
  | w16
  | w32
  | w64
  deriving Repr, DecidableEq, BEq

public instance : LawfulBEq IntWidth where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by
    cases a <;> rfl

namespace IntWidth

@[expose] public def bits : IntWidth -> Nat
  | .w8  => 8
  | .w16 => 16
  | .w32 => 32
  | .w64 => 64

public theorem bits_pos (w : IntWidth) : 0 < w.bits := by
  cases w <;> decide

end IntWidth

public structure IntType where
  signed : Bool
  width  : IntWidth
  deriving Repr, DecidableEq

public instance : BEq IntType := instBEqOfDecidableEq

public instance : LawfulBEq IntType where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

namespace IntType

@[expose] public def u8 : IntType := { signed := false, width := .w8 }
@[expose] public def u16 : IntType := { signed := false, width := .w16 }
@[expose] public def u32 : IntType := { signed := false, width := .w32 }
@[expose] public def u64 : IntType := { signed := false, width := .w64 }
@[expose] public def s8 : IntType := { signed := true, width := .w8 }
@[expose] public def s16 : IntType := { signed := true, width := .w16 }
@[expose] public def s32 : IntType := { signed := true, width := .w32 }
@[expose] public def s64 : IntType := { signed := true, width := .w64 }

@[expose] public def fromName : String -> Option IntType
  | "u8"  => some u8
  | "u16" => some u16
  | "u32" => some u32
  | "u64" => some u64
  | "s8"  => some s8
  | "s16" => some s16
  | "s32" => some s32
  | "s64" => some s64
  | _     => none

@[expose] public def name : IntType -> String
  | { signed := false, width := .w8 }  => "u8"
  | { signed := false, width := .w16 } => "u16"
  | { signed := false, width := .w32 } => "u32"
  | { signed := false, width := .w64 } => "u64"
  | { signed := true, width := .w8 }   => "s8"
  | { signed := true, width := .w16 }  => "s16"
  | { signed := true, width := .w32 }  => "s32"
  | { signed := true, width := .w64 }  => "s64"

public instance : ToString IntType where
  toString := name

public theorem fromName_name (ty : IntType) :
    fromName ty.name = some ty := by
  cases ty with
  | mk signed width =>
    cases signed <;> cases width <;> rfl

@[expose] public def minInt (ty : IntType) : Int :=
  if ty.signed then
    -((2 ^ (ty.width.bits - 1) : Nat) : Int)
  else
    0

@[expose] public def maxInt (ty : IntType) : Int :=
  if ty.signed then
    ((2 ^ (ty.width.bits - 1) : Nat) : Int) - 1
  else
    ((2 ^ ty.width.bits : Nat) : Int) - 1

@[expose] public def inRange (ty : IntType) (n : Int) : Bool :=
  decide (ty.minInt <= n) && decide (n <= ty.maxInt)

end IntType

public structure IntVal where
  ty   : IntType
  bits : BitVec ty.width.bits
  deriving Repr, DecidableEq

public instance : BEq IntVal := instBEqOfDecidableEq

public instance : LawfulBEq IntVal where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

namespace IntVal

@[expose] public def ofInt? (ty : IntType) (n : Int) : Option IntVal :=
  if ty.inRange n then
    some { ty := ty, bits := BitVec.ofInt ty.width.bits n }
  else
    none

@[expose] public def zero (ty : IntType) : IntVal :=
  { ty := ty, bits := 0 }

@[expose] public def one (ty : IntType) : IntVal :=
  { ty := ty, bits := 1 }

@[expose] public def negOne (ty : IntType) : IntVal :=
  { ty := ty, bits := BitVec.allOnes ty.width.bits }

@[expose] public def minVal (ty : IntType) : IntVal :=
  { ty := ty, bits := if ty.signed then BitVec.intMin ty.width.bits else 0 }

@[expose] public def maxVal (ty : IntType) : IntVal :=
  { ty := ty
    bits :=
      if ty.signed then BitVec.intMax ty.width.bits
      else BitVec.allOnes ty.width.bits }

@[expose] public def u64 (v : BitVec 64) : IntVal :=
  { ty := .u64, bits := v }

@[expose] public def toInt (v : IntVal) : Int :=
  if v.ty.signed then v.bits.toInt else (v.bits.toNat : Int)

@[expose] public def toDecimalString (v : IntVal) : String :=
  toString v.toInt

@[expose] public def isZero (v : IntVal) : Bool :=
  v.bits == 0

@[expose] public def isNegOne (v : IntVal) : Bool :=
  v.bits == BitVec.allOnes v.ty.width.bits

@[expose] public def isMin (v : IntVal) : Bool :=
  if v.ty.signed then v.bits == BitVec.intMin v.ty.width.bits else v.bits == 0

@[expose] public def isDivOverflow (a b : IntVal) : Bool :=
  a.ty == b.ty && a.ty.signed && a.isMin && b.isNegOne

@[expose] public def isAddOverflow (a b : IntVal) : Bool :=
  a.ty == b.ty && !a.ty.inRange (a.toInt + b.toInt)

@[expose] public def isSubOverflow (a b : IntVal) : Bool :=
  a.ty == b.ty && !a.ty.inRange (a.toInt - b.toInt)

@[expose] public def isMulOverflow (a b : IntVal) : Bool :=
  a.ty == b.ty && !a.ty.inRange (a.toInt * b.toInt)

@[expose] public def castBits {t1 t2 : IntType} (h : t1 = t2)
    (v : BitVec t2.width.bits) : BitVec t1.width.bits :=
  cast (congrArg (fun t => BitVec t.width.bits) h.symm) v

@[expose] public def wrappingAdd? (a b : IntVal) : Option IntVal :=
  if h : a.ty = b.ty then
    some { ty := a.ty, bits := a.bits + castBits h b.bits }
  else
    none

@[expose] public def wrappingSub? (a b : IntVal) : Option IntVal :=
  if h : a.ty = b.ty then
    some { ty := a.ty, bits := a.bits - castBits h b.bits }
  else
    none

@[expose] public def wrappingMul? (a b : IntVal) : Option IntVal :=
  if h : a.ty = b.ty then
    some { ty := a.ty, bits := a.bits * castBits h b.bits }
  else
    none

@[expose] public def eq? (a b : IntVal) : Option Bool :=
  if h : a.ty = b.ty then
    some (a.bits == castBits h b.bits)
  else
    none

@[expose] public def ne? (a b : IntVal) : Option Bool :=
  if h : a.ty = b.ty then
    some (a.bits != castBits h b.bits)
  else
    none

@[expose] public def lt? (a b : IntVal) : Option Bool :=
  if h : a.ty = b.ty then
    let bb := castBits h b.bits
    some (if a.ty.signed then BitVec.slt a.bits bb else BitVec.ult a.bits bb)
  else
    none

@[expose] public def le? (a b : IntVal) : Option Bool :=
  if h : a.ty = b.ty then
    let bb := castBits h b.bits
    some (if a.ty.signed then BitVec.sle a.bits bb else BitVec.ule a.bits bb)
  else
    none

@[expose] public def div? (a b : IntVal) : Option IntVal :=
  if h : a.ty = b.ty then
    let bb := castBits h b.bits
    let q :=
      if a.ty.signed then BitVec.sdiv a.bits bb else BitVec.udiv a.bits bb
    some { ty := a.ty, bits := q }
  else
    none

@[expose] public def rem? (a b : IntVal) : Option IntVal :=
  if h : a.ty = b.ty then
    let bb := castBits h b.bits
    let r :=
      if a.ty.signed then BitVec.srem a.bits bb else BitVec.umod a.bits bb
    some { ty := a.ty, bits := r }
  else
    none

public theorem ofInt?_ty {ty : IntType} {n : Int} {v : IntVal}
    (h : ofInt? ty n = some v) : v.ty = ty := by
  unfold ofInt? at h
  split at h
  { cases h; rfl }
  { simp at h }

public theorem zero_ty (ty : IntType) : (zero ty).ty = ty := rfl

public theorem one_ty (ty : IntType) : (one ty).ty = ty := rfl

public theorem negOne_ty (ty : IntType) : (negOne ty).ty = ty := rfl

public theorem minVal_ty (ty : IntType) : (minVal ty).ty = ty := rfl

public theorem maxVal_ty (ty : IntType) : (maxVal ty).ty = ty := rfl

public theorem u64_ty (v : BitVec 64) : (u64 v).ty = .u64 := rfl

public theorem isDivOverflow_ty_eq {a b : IntVal}
    (h : isDivOverflow a b = true) : a.ty = b.ty := by
  unfold isDivOverflow at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1

public theorem isDivOverflow_signed {a b : IntVal}
    (h : isDivOverflow a b = true) : a.ty.signed = true := by
  unfold isDivOverflow at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2

public theorem wrappingAdd?_eq_some {a b : IntVal} (h : a.ty = b.ty) :
    a.wrappingAdd? b =
      some { ty := a.ty, bits := a.bits + castBits h b.bits } := by
  simp [wrappingAdd?, h]

public theorem wrappingAdd?_ty {a b res : IntVal}
    (h : a.wrappingAdd? b = some res) : res.ty = a.ty := by
  unfold wrappingAdd? at h
  split at h
  { cases h; rfl }
  { simp at h }

public theorem wrappingSub?_eq_some {a b : IntVal} (h : a.ty = b.ty) :
    a.wrappingSub? b =
      some { ty := a.ty, bits := a.bits - castBits h b.bits } := by
  simp [wrappingSub?, h]

public theorem wrappingSub?_ty {a b res : IntVal}
    (h : a.wrappingSub? b = some res) : res.ty = a.ty := by
  unfold wrappingSub? at h
  split at h
  { cases h; rfl }
  { simp at h }

public theorem wrappingMul?_eq_some {a b : IntVal} (h : a.ty = b.ty) :
    a.wrappingMul? b =
      some { ty := a.ty, bits := a.bits * castBits h b.bits } := by
  simp [wrappingMul?, h]

public theorem wrappingMul?_ty {a b res : IntVal}
    (h : a.wrappingMul? b = some res) : res.ty = a.ty := by
  unfold wrappingMul? at h
  split at h
  { cases h; rfl }
  { simp at h }

public theorem div?_eq_some {a b : IntVal} (h : a.ty = b.ty) :
    a.div? b =
      some {
        ty := a.ty
        bits :=
          if a.ty.signed then BitVec.sdiv a.bits (castBits h b.bits)
          else BitVec.udiv a.bits (castBits h b.bits)
      } := by
  simp [div?, h]

public theorem div?_ty {a b res : IntVal}
    (h : a.div? b = some res) : res.ty = a.ty := by
  unfold div? at h
  split at h
  { cases h; rfl }
  { simp at h }

public theorem rem?_eq_some {a b : IntVal} (h : a.ty = b.ty) :
    a.rem? b =
      some {
        ty := a.ty
        bits :=
          if a.ty.signed then BitVec.srem a.bits (castBits h b.bits)
          else BitVec.umod a.bits (castBits h b.bits)
      } := by
  simp [rem?, h]

public theorem rem?_ty {a b res : IntVal}
    (h : a.rem? b = some res) : res.ty = a.ty := by
  unfold rem? at h
  split at h
  { cases h; rfl }
  { simp at h }

public theorem eq?_eq_some {a b : IntVal} (h : a.ty = b.ty) :
    a.eq? b = some (a.bits == castBits h b.bits) := by
  simp [eq?, h]

public theorem ne?_eq_some {a b : IntVal} (h : a.ty = b.ty) :
    a.ne? b = some (a.bits != castBits h b.bits) := by
  simp [ne?, h]

public theorem lt?_eq_some {a b : IntVal} (h : a.ty = b.ty) :
    a.lt? b =
      some (if a.ty.signed then BitVec.slt a.bits (castBits h b.bits)
            else BitVec.ult a.bits (castBits h b.bits)) := by
  simp [lt?, h]

public theorem le?_eq_some {a b : IntVal} (h : a.ty = b.ty) :
    a.le? b =
      some (if a.ty.signed then BitVec.sle a.bits (castBits h b.bits)
            else BitVec.ule a.bits (castBits h b.bits)) := by
  simp [le?, h]

public theorem isZero_iff (v : IntVal) :
    Iff (v.isZero = true) (v = zero v.ty) := by
  cases v with
  | mk ty bits =>
    simp only [isZero, beq_iff_eq]
    apply Iff.intro
    { intro hb; rw [hb]; rfl }
    { intro he; exact eq_of_heq (IntVal.mk.inj he).2 }

public theorem isNegOne_iff (v : IntVal) :
    Iff (v.isNegOne = true) (v = negOne v.ty) := by
  cases v with
  | mk ty bits =>
    simp only [isNegOne, beq_iff_eq]
    apply Iff.intro
    { intro hb; rw [hb]; rfl }
    { intro he; exact eq_of_heq (IntVal.mk.inj he).2 }

public theorem isMin_iff (v : IntVal) (h : v.ty.signed = true) :
    Iff (v.isMin = true) (v = minVal v.ty) := by
  cases v with
  | mk ty bits =>
    simp only at h
    simp only [isMin, h, ite_true, beq_iff_eq]
    apply Iff.intro
    { intro hb; rw [hb]; simp [minVal, h] }
    { intro he
      have hBits := eq_of_heq (IntVal.mk.inj he).2
      simpa [minVal, h] using hBits }

public theorem isMin_iff_minVal (v : IntVal) :
    Iff (v.isMin = true) (v = minVal v.ty) := by
  cases v with
  | mk ty bits =>
    simp only [isMin]
    cases h : ty.signed
    { simp only [Bool.false_eq_true, ite_false, beq_iff_eq]
      apply Iff.intro
      { intro hb; rw [hb]; simp [minVal, h] }
      { intro he
        have hBits := eq_of_heq (IntVal.mk.inj he).2
        simpa [minVal, h] using hBits } }
    { simp only [ite_true, beq_iff_eq]
      apply Iff.intro
      { intro hb; rw [hb]; simp [minVal, h] }
      { intro he
        have hBits := eq_of_heq (IntVal.mk.inj he).2
        simpa [minVal, h] using hBits } }

public theorem eq?_iff (a b : IntVal) :
    Iff (a.eq? b = some true) (a = b) := by
  apply Iff.intro
  { intro h
    unfold eq? at h
    split at h
    { next hTy =>
      cases a with | mk ta ba =>
      cases b with | mk tb bb =>
      simp only at hTy
      subst hTy
      simp only [Option.some.injEq, beq_iff_eq, castBits, cast_eq] at h
      subst h
      rfl }
    { simp at h } }
  { intro h
    subst h
    simp [eq?, castBits] }

public theorem ne?_iff (a b : IntVal) :
    Iff (a.ne? b = some true) (And (a.ty = b.ty) (Not (a = b))) := by
  apply Iff.intro
  { intro h
    unfold ne? at h
    split at h
    { next hTy =>
      apply And.intro hTy
      intro hEq
      subst hEq
      simp [castBits] at h }
    { simp at h } }
  { intro hPair
    cases hPair with | intro hTy hNe =>
    cases a with | mk ta ba =>
    cases b with | mk tb bb =>
    simp only at hTy
    subst hTy
    simp only [ne?, dite_eq_left, castBits, cast_eq, Option.some.injEq,
      bne_iff_ne]
    intro hBits
    subst hBits
    exact hNe rfl }

public theorem ne?_zero_true_iff (a : IntVal) :
    Iff (a.ne? (zero a.ty) = some true) (a.isZero = false) := by
  rw [ne?_iff]
  simp only [zero_ty, true_and, isZero, beq_eq_false_iff_ne]
  cases a with
  | mk ty bits =>
    apply Iff.intro
    { intro hNe hBits
      apply hNe
      simp only at hBits
      rw [hBits]
      rfl }
    { intro hBits hEq
      apply hBits
      exact eq_of_heq (IntVal.mk.inj hEq).2 }

private theorem not_slt_eq_sle {w : Nat} (a b : BitVec w) :
    (!BitVec.slt a b) = BitVec.sle b a := by
  apply Bool.eq_iff_iff.mpr
  simp [Bool.eq_false_iff, BitVec.slt_iff_toInt_lt, BitVec.sle_iff_toInt_le]

private theorem not_sle_eq_slt {w : Nat} (a b : BitVec w) :
    (!BitVec.sle a b) = BitVec.slt b a := by
  apply Bool.eq_iff_iff.mpr
  simp [Bool.eq_false_iff, BitVec.slt_iff_toInt_lt, BitVec.sle_iff_toInt_le]

private theorem not_ult_eq_ule {w : Nat} (a b : BitVec w) :
    (!BitVec.ult a b) = BitVec.ule b a := by
  apply Bool.eq_iff_iff.mpr
  simp [Bool.eq_false_iff, BitVec.ult_iff_toNat_lt, BitVec.ule_iff_toNat_le]

private theorem not_ule_eq_ult {w : Nat} (a b : BitVec w) :
    (!BitVec.ule a b) = BitVec.ult b a := by
  apply Bool.eq_iff_iff.mpr
  simp [Bool.eq_false_iff, BitVec.ult_iff_toNat_lt, BitVec.ule_iff_toNat_le]

public theorem not_lt?_eq_le? (a b : IntVal) :
    (a.lt? b).map not = b.le? a := by
  unfold lt? le?
  by_cases h : a.ty = b.ty
  { cases a with | mk ta ba =>
    cases b with | mk tb bb =>
    simp only at h
    subst h
    simp only [dite_eq_left, Option.map_some, castBits, cast_eq]
    cases ta.signed <;> simp [not_slt_eq_sle, not_ult_eq_ule] }
  { have hSym : Not (b.ty = a.ty) := fun hba => h hba.symm
    simp [h, hSym] }

public theorem not_le?_eq_lt? (a b : IntVal) :
    (a.le? b).map not = b.lt? a := by
  unfold le? lt?
  by_cases h : a.ty = b.ty
  { cases a with | mk ta ba =>
    cases b with | mk tb bb =>
    simp only at h
    subst h
    simp only [dite_eq_left, Option.map_some, castBits, cast_eq]
    cases ta.signed <;> simp [not_sle_eq_slt, not_ule_eq_ult] }
  { have hSym : Not (b.ty = a.ty) := fun hba => h hba.symm
    simp [h, hSym] }

public theorem not_lt_iff_le {a b : IntVal} (h : a.ty = b.ty) :
    Iff (a.lt? b = some false) (b.le? a = some true) := by
  have hMap := not_lt?_eq_le? a b
  cases hLt : a.lt? b with
  | none =>
    rw [lt?_eq_some h] at hLt
    cases hLt
  | some v =>
    rw [hLt, Option.map_some] at hMap
    rw [hMap.symm]
    cases v <;> simp

public theorem not_le_iff_lt {a b : IntVal} (h : a.ty = b.ty) :
    Iff (a.le? b = some false) (b.lt? a = some true) := by
  have hMap := not_le?_eq_lt? a b
  cases hLe : a.le? b with
  | none =>
    rw [le?_eq_some h] at hLe
    cases hLe
  | some v =>
    rw [hLe, Option.map_some] at hMap
    rw [hMap.symm]
    cases v <;> simp

public theorem minInt_le_toInt (v : IntVal) : v.ty.minInt <= v.toInt := by
  cases v with
  | mk ty bits =>
    simp only [toInt, IntType.minInt]
    cases ty.signed with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact Int.natCast_nonneg _
    | true =>
      simp only [ite_true]
      have h := BitVec.le_toInt bits
      simpa using h

public theorem toInt_le_maxInt (v : IntVal) : v.toInt <= v.ty.maxInt := by
  cases v with
  | mk ty bits =>
    simp only [toInt, IntType.maxInt]
    cases ty.signed with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have h : bits.toNat < 2 ^ ty.width.bits := BitVec.isLt bits
      omega
    | true =>
      simp only [ite_true]
      have h := BitVec.toInt_lt (x := bits)
      have hCast : ((2 ^ (ty.width.bits - 1) : Nat) : Int) =
          (2 : Int) ^ (ty.width.bits - 1) := by
        push_cast; rfl
      omega

public theorem toInt_inj {a b : IntVal} (hTy : a.ty = b.ty)
    (hInt : a.toInt = b.toInt) : a = b := by
  cases a with | mk ta ba =>
  cases b with | mk tb bb =>
  simp only at hTy
  subst hTy
  simp only [toInt] at hInt
  cases hS : ta.signed with
  | false =>
    simp only [hS, Bool.false_eq_true, ite_false] at hInt
    have hNat : ba.toNat = bb.toNat := Int.ofNat.inj hInt
    have hBits : ba = bb := BitVec.eq_of_toNat_eq hNat
    subst hBits
    rfl
  | true =>
    simp only [hS, ite_true] at hInt
    have hBits : ba = bb := BitVec.eq_of_toInt_eq hInt
    subst hBits
    rfl

private theorem two_pow_pred_add_pred (w : IntWidth) :
    (2 ^ (w.bits - 1) : Nat) + (2 ^ (w.bits - 1) : Nat) = 2 ^ w.bits := by
  cases w <;> decide

public theorem wrappingAdd?_toInt_of_inRange {a b r : IntVal} {ty : IntType}
    (ha : a.ty = ty) (hb : b.ty = ty)
    (hRange : ty.inRange (a.toInt + b.toInt) = true)
    (hAdd : a.wrappingAdd? b = some r) :
    r.ty = ty /\ r.toInt = a.toInt + b.toInt := by
  cases a with | mk ta ba =>
  cases b with | mk tb bb =>
  simp only at ha hb
  subst ha
  subst hb
  rw [wrappingAdd?_eq_some (by rfl)] at hAdd
  cases hAdd
  simp only [castBits, cast_eq, true_and]
  simp only [IntType.inRange, Bool.and_eq_true, decide_eq_true_eq,
    IntType.minInt, IntType.maxInt, toInt] at hRange |-
  cases hS : tb.signed with
  | false =>
    simp only [hS, Bool.false_eq_true, ite_false] at hRange |-
    rw [BitVec.toNat_add]
    have hLt : ba.toNat + bb.toNat < 2 ^ tb.width.bits := by omega
    rw [Nat.mod_eq_of_lt hLt]
    omega
  | true =>
    simp only [hS, ite_true] at hRange |-
    rw [BitVec.toInt_add]
    have hSplit := two_pow_pred_add_pred tb.width
    have hLo : -(((2 ^ tb.width.bits : Nat) : Int) / 2) <=
        ba.toInt + bb.toInt := by
      omega
    have hHi : ba.toInt + bb.toInt <
        (((2 ^ tb.width.bits : Nat) : Int) + 1) / 2 := by
      omega
    exact Int.bmod_eq_of_le hLo hHi

public theorem wrappingSub?_toInt_of_inRange {a b r : IntVal} {ty : IntType}
    (ha : a.ty = ty) (hb : b.ty = ty)
    (hRange : ty.inRange (a.toInt - b.toInt) = true)
    (hSub : a.wrappingSub? b = some r) :
    r.ty = ty /\ r.toInt = a.toInt - b.toInt := by
  cases a with | mk ta ba =>
  cases b with | mk tb bb =>
  simp only at ha hb
  subst ha
  subst hb
  rw [wrappingSub?_eq_some (by rfl)] at hSub
  cases hSub
  simp only [castBits, cast_eq, true_and]
  simp only [IntType.inRange, Bool.and_eq_true, decide_eq_true_eq,
    IntType.minInt, IntType.maxInt, toInt] at hRange |-
  cases hS : tb.signed with
  | false =>
    simp only [hS, Bool.false_eq_true, ite_false] at hRange |-
    rw [BitVec.toNat_sub]
    have hGe : bb.toNat <= ba.toNat := by omega
    have hLt : ba.toNat < 2 ^ tb.width.bits := BitVec.isLt ba
    have hMod : (2 ^ tb.width.bits - bb.toNat + ba.toNat) %
        2 ^ tb.width.bits = ba.toNat - bb.toNat := by
      have hEq : 2 ^ tb.width.bits - bb.toNat + ba.toNat =
          (ba.toNat - bb.toNat) + 2 ^ tb.width.bits := by omega
      rw [hEq, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hMod]
    omega
  | true =>
    simp only [hS, ite_true] at hRange |-
    rw [BitVec.toInt_sub]
    have hSplit := two_pow_pred_add_pred tb.width
    have hLo : -(((2 ^ tb.width.bits : Nat) : Int) / 2) <=
        ba.toInt - bb.toInt := by
      omega
    have hHi : ba.toInt - bb.toInt <
        (((2 ^ tb.width.bits : Nat) : Int) + 1) / 2 := by
      omega
    exact Int.bmod_eq_of_le hLo hHi

public theorem eq?_iff_toInt {a b : IntVal} {ty : IntType}
    (ha : a.ty = ty) (hb : b.ty = ty) :
    Iff (a.eq? b = some true) (a.toInt = b.toInt) := by
  rw [eq?_iff]
  apply Iff.intro
  { intro h; subst h; rfl }
  { intro h; exact toInt_inj (ha.trans hb.symm) h }

public theorem ne?_iff_toInt {a b : IntVal} {ty : IntType}
    (ha : a.ty = ty) (hb : b.ty = ty) :
    Iff (a.ne? b = some true) (Not (a.toInt = b.toInt)) := by
  rw [ne?_iff]
  apply Iff.intro
  { intro h hInt; exact h.2 (toInt_inj (ha.trans hb.symm) hInt) }
  { intro hNe
    exact And.intro (ha.trans hb.symm) (fun h => hNe (congrArg toInt h)) }

public theorem lt?_iff_toInt {a b : IntVal} {ty : IntType}
    (ha : a.ty = ty) (hb : b.ty = ty) :
    Iff (a.lt? b = some true) (a.toInt < b.toInt) := by
  cases a with | mk ta ba =>
  cases b with | mk tb bb =>
  simp only at ha hb
  subst ha
  subst hb
  rw [lt?_eq_some (by rfl)]
  simp only [castBits, cast_eq, Option.some.injEq, toInt]
  cases tb.signed with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    simpa [Int.ofNat_lt] using BitVec.ult_iff_toNat_lt (x := ba) (y := bb)
  | true =>
    simp only [ite_true]
    exact BitVec.slt_iff_toInt_lt

public theorem le?_iff_toInt {a b : IntVal} {ty : IntType}
    (ha : a.ty = ty) (hb : b.ty = ty) :
    Iff (a.le? b = some true) (a.toInt <= b.toInt) := by
  cases a with | mk ta ba =>
  cases b with | mk tb bb =>
  simp only at ha hb
  subst ha
  subst hb
  rw [le?_eq_some (by rfl)]
  simp only [castBits, cast_eq, Option.some.injEq, toInt]
  cases tb.signed with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    simpa [Int.ofNat_le] using BitVec.ule_iff_toNat_le (x := ba) (y := bb)
  | true =>
    simp only [ite_true]
    exact BitVec.sle_iff_toInt_le

end IntVal

end Fun.Common
