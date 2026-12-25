import JuliaLean.Proofs.base.rational.FloatEquality

namespace JuliaLean.Proofs.base.rational

namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean JuliaLean.base.rational

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem rationalIntCmpMinusOne (a b : Int) : intCmp a b = -1 ↔ a < b := by
  by_cases hl : a < b <;> by_cases hg : b < a <;>
    simp [intCmp, hl, hg] <;> omega

theorem rationalIntCmpZero (a b : Int) : intCmp a b = 0 ↔ a = b := by
  by_cases hl : a < b <;> by_cases hg : b < a <;>
    simp [intCmp, hl, hg] <;> omega

theorem rationalIntCmpOne (a b : Int) : intCmp a b = 1 ↔ b < a := by
  by_cases hl : a < b <;> by_cases hg : b < a <;>
    simp [intCmp, hl, hg] <;> omega

theorem rationalIntCmpLtZero (a b : Int) : intCmp a b < 0 ↔ a < b := by
  by_cases hl : a < b <;> by_cases hg : b < a <;>
    simp [intCmp, hl, hg] <;> omega

theorem rationalIntCmpLeZero (a b : Int) : intCmp a b ≤ 0 ↔ a ≤ b := by
  by_cases hl : a < b <;> by_cases hg : b < a <;>
    simp [intCmp, hl, hg] <;> omega

theorem rationalIntCmpSwap (a b : Int) : intCmp b a = -intCmp a b := by
  by_cases hl : a < b <;> by_cases hg : b < a <;>
    simp [intCmp, hl, hg] <;> omega

/-- A single comparison identity supplies every ordered relation used by rational comparisons. -/
theorem rationalIntCmpTransport (a b c d : Int) (h : intCmp a b = intCmp c d) :
    (a < b ↔ c < d) ∧ (a ≤ b ↔ c ≤ d) ∧ (a = b ↔ c = d) ∧
      (b < a ↔ d < c) ∧ (b ≤ a ↔ d ≤ c) := by
  have hl : a < b ↔ c < d := by
    rw [← rationalIntCmpLtZero a b, h, rationalIntCmpLtZero c d]
  have he : a = b ↔ c = d := by
    rw [← rationalIntCmpZero a b, h, rationalIntCmpZero c d]
  have hg : b < a ↔ d < c := by
    rw [← rationalIntCmpOne a b, h, rationalIntCmpOne c d]
  exact ⟨hl, by omega, he, hg, by omega⟩

theorem rationalIntCmpTransportBool (a b c d : Int) (h : intCmp a b = intCmp c d) :
    decide (a < b) = decide (c < d) ∧ decide (a ≤ b) = decide (c ≤ d) ∧
    decide (a = b) = decide (c = d) ∧ decide (b < a) = decide (d < c) ∧
    decide (b ≤ a) = decide (d ≤ c) := by
  obtain ⟨hl, hle, he, hg, hge⟩ := rationalIntCmpTransport a b c d h
  simp only [hl, hle, he, hg, hge, and_self]

theorem rationalIntCmpTransportReverse (a b c d : Int) (h : intCmp a b = intCmp c d) :
    intCmp b a = intCmp d c := by
  rw [rationalIntCmpSwap a b, h, rationalIntCmpSwap c d]

/-- Multiplication by one positive common factor preserves the three-way comparison. -/
theorem rationalIntCmpScaleRight (a b scale : Int) (hs : 0 < scale) :
    intCmp (a * scale) (b * scale) = intCmp a b := by
  by_cases hl : a < b
  · have hm := Int.mul_lt_mul_of_pos_right hl hs
    simp only [intCmp, hl, hm, ite_true]
  · by_cases hg : b < a
    · have hm := Int.mul_lt_mul_of_pos_right hg hs
      simp only [intCmp, hl, hg, hm, show ¬ a * scale < b * scale by omega,
        ite_true, ite_false]
    · have he : a = b := by omega
      subst b
      simp only [intCmp, Int.lt_irrefl, ite_false]

theorem rationalIntCmpScaleLeft (a b scale : Int) (hs : 0 < scale) :
    intCmp (scale * a) (scale * b) = intCmp a b := by
  rw [Int.mul_comm scale a, Int.mul_comm scale b]
  exact rationalIntCmpScaleRight a b scale hs

theorem rationalIntCmpCommonPower (a b : Int) (k : Nat) :
    intCmp (a * (2 : Int) ^ k) (b * (2 : Int) ^ k) = intCmp a b :=
  rationalIntCmpScaleRight a b _ (Int.pow_pos (by decide))

end JuliaLean.Derived.Topic3.Group3


namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean JuliaLean.base.rational

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem rationalDecideCmpLt (a b : Int) :
    decide (intCmp a b < 0) = decide (a < b) := by
  simp only [rationalIntCmpLtZero]

theorem rationalDecideCmpLe (a b : Int) :
    decide (intCmp a b ≤ 0) = decide (a ≤ b) := by
  simp only [rationalIntCmpLeZero]

theorem rationalNativeLtRelation {s u : IntTy} (a : JInt s) (b : JInt u) :
    JuliaLean.base.int.lt a b = decide (intCmp a.val b.val < 0) := by
  rw [JuliaLean.Proofs.base.int.lt_eq]
  exact (rationalDecideCmpLt a.val b.val).symm

theorem rationalNativeLeRelation {s u : IntTy} (a : JInt s) (b : JInt u) :
    JuliaLean.base.int.le a b = decide (intCmp a.val b.val ≤ 0) := by
  rw [JuliaLean.Proofs.base.int.le_eq]
  exact (rationalDecideCmpLe a.val b.val).symm

end JuliaLean.Derived.Topic3.Group3


namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- The comparison control flow parameterized by all native arithmetic callbacks. -/
def rationalCoreProgram {X E R : Type}
    (sign : X → Jl X) (digits : X → Jl E) (promote : X → X → Jl (X × X))
    (different : X → X → Bool) (zero : X → Bool) (add : E → E → E)
    (same : E → E → Bool) (greater : E → E → Bool) (subtract : E → E → E)
    (shift : X → E → X) (positive : X → Bool)
    (relX : X → X → R) (relE : E → E → R) (zeroResult : Jl R)
    (a b : X) (xp yp : E) : Jl R := do
  let sa ← sign a
  let sb ← sign b
  if different sa sb then pure (relX sa sb)
  else if zero sa then zeroResult
  else
    let xb := add (← digits a) xp
    let yb := add (← digits b) yp
    if same xb yb then
      let pair ← promote a b
      if greater xp yp then pure (relX (shift pair.1 (subtract xp yp)) pair.2)
      else pure (relX pair.1 (shift pair.2 (subtract yp xp)))
    else if positive a then pure (relE xb yb)
    else pure (relE yb xb)

/-- The pure branches after successful abstract sign, digit, and promotion calls. -/
def rationalCoreProgramPure {X E R : Type}
    (different : X → X → Bool) (zero : X → Bool) (add : E → E → E)
    (same : E → E → Bool) (greater : E → E → Bool) (subtract : E → E → E)
    (shift : X → E → X) (positive : X → Bool)
    (relX : X → X → R) (relE : E → E → R) (zeroResult : Jl R)
    (a b sa sb : X) (xp yp ca cb : E) : Jl R :=
  if different sa sb then .ok (relX sa sb)
  else if zero sa then zeroResult
  else
    let xb := add ca xp
    let yb := add cb yp
    if same xb yb then
      if greater xp yp then .ok (relX (shift a (subtract xp yp)) b)
      else .ok (relX a (shift b (subtract yp xp)))
    else if positive a then .ok (relE xb yb)
    else .ok (relE yb xb)

/-- All monadic calls are discharged from their supplied exact results. -/
theorem rationalCoreProgramExpand {X E R : Type}
    (sign : X → Jl X) (digits : X → Jl E) (promote : X → X → Jl (X × X))
    (different : X → X → Bool) (zero : X → Bool) (add : E → E → E)
    (same : E → E → Bool) (greater : E → E → Bool) (subtract : E → E → E)
    (shift : X → E → X) (positive : X → Bool)
    (relX : X → X → R) (relE : E → E → R) (zeroResult : Jl R)
    (a b sa sb : X) (xp yp ca cb : E)
    (hsa : sign a = .ok sa) (hsb : sign b = .ok sb)
    (hca : digits a = .ok ca) (hcb : digits b = .ok cb)
    (hp : promote a b = .ok (a, b)) :
    rationalCoreProgram sign digits promote different zero add same greater subtract shift positive
      relX relE zeroResult a b xp yp =
    rationalCoreProgramPure different zero add same greater subtract shift positive
      relX relE zeroResult a b sa sb xp yp ca cb := by
  simp only [rationalCoreProgram, rationalCoreProgramPure, hsa, hsb, hca, hcb, hp,
    bind, Except.bind, pure, Except.pure]

end JuliaLean.Derived.Topic3.Group3


namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean JuliaLean.base.rational JuliaLean.base.float JuliaLean.base.int
open JuliaLean.Proofs.base.int JuliaLean.Proofs.base.rational

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- An in-range native conversion returns the same wrapped integer value. -/
theorem rationalConvertWrap (name : String) (t : IntTy) (v : Int)
    (h : t.min ≤ v ∧ v ≤ t.max) :
    JInt.convert name t v = .ok (JInt.wrap t v) := by
  rw [JInt.convert, dif_pos h]
  apply congrArg Except.ok
  apply Subtype.ext
  exact (wrapInt_of_inRange t v h).symm

/-- Every supported bounded rational component has its documented wider integer type. -/
theorem rationalWidenExists (t : IntTy) (h : t ≠ .i128 ∧ t ≠ .u128) :
    ∃ w, widenType t = some w := by
  cases t <;> simp only [widenType]
  all_goals first | exact ⟨_, rfl⟩ | exact False.elim (h.1 rfl) | exact False.elim (h.2 rfl)

/-- Widening preserves the entire original representable interval. -/
theorem rationalWidenFits {t w : IntTy} (hw : widenType t = some w) (x : JInt t) :
    w.min ≤ x.val ∧ x.val ≤ w.max := by
  have hx := x.property
  cases t <;>
    simp only [widenType, widen_Int8, widen_Int16, widen_Int32, widen_Int64,
      widen_UInt8, widen_UInt16, widen_UInt32, widen_UInt64,
      Option.some.injEq, reduceCtorEq] at hw
  all_goals try contradiction
  all_goals
    subst w
    simp [IntTy.min, IntTy.max, IntTy.bits, IntTy.signed] at hx ⊢
    omega

/-- A supported rational component fits signed 128-bit arithmetic before multiplication. -/
theorem rationalFits128 {t : IntTy} (ht : t ≠ .i128 ∧ t ≠ .u128) (x : JInt t) :
    IntTy.i128.min ≤ x.val ∧ x.val ≤ IntTy.i128.max := by
  have hx := x.property
  cases t <;> simp [IntTy.min, IntTy.max, IntTy.bits, IntTy.signed] at hx ⊢
  all_goals first | omega | exact False.elim (ht.1 rfl) | exact False.elim (ht.2 rfl)

/-- The native Int64 operand embeds exactly into signed 128-bit arithmetic. -/
theorem rationalI64Fits128 (x : JInt .i64) :
    IntTy.i128.min ≤ x.val ∧ x.val ≤ IntTy.i128.max := by
  have hx := x.property
  change -9223372036854775808 ≤ x.val ∧ x.val ≤ 9223372036854775807 at hx
  change -170141183460469231731687303715884105728 ≤ x.val ∧
    x.val ≤ 170141183460469231731687303715884105727
  omega

/-- Products of supported rational components and native Int64 values fit signed 128 bits. -/
theorem rationalProductFits128 {t : IntTy} (ht : t ≠ .i128 ∧ t ≠ .u128)
    (x : JInt t) (y : JInt .i64) :
    IntTy.i128.min ≤ x.val * y.val ∧ x.val * y.val ≤ IntTy.i128.max := by
  have hx : x.val.natAbs ≤ 18446744073709551615 := by
    have h := x.property
    cases t <;> simp [IntTy.min, IntTy.max, IntTy.bits, IntTy.signed] at h
    all_goals first | omega | exact False.elim (ht.1 rfl) | exact False.elim (ht.2 rfl)
  have hy : y.val.natAbs ≤ 9223372036854775808 := by
    have h := y.property
    change -9223372036854775808 ≤ y.val ∧ y.val ≤ 9223372036854775807 at h
    omega
  have hp := mul_natAbs_le hx hy
  change -170141183460469231731687303715884105728 ≤ x.val * y.val ∧
    x.val * y.val ≤ 170141183460469231731687303715884105727
  omega

/-- A signed widened rational component promotes with Int128 to Int128 in either order. -/
theorem rationalSignedPromote128 {t w : IntTy} (hs : t.signed = true)
    (hw : widenType t = some w) :
    w.promote .i128 = .i128 ∧ IntTy.i128.promote w = .i128 := by
  cases t <;>
    simp only [IntTy.signed, widenType, widen_Int8, widen_Int16, widen_Int32, widen_Int64,
      widen_UInt8, widen_UInt16, widen_UInt32, widen_UInt64,
      Option.some.injEq, reduceCtorEq] at hs hw
  all_goals try contradiction
  all_goals subst w; decide

/-- The signed branch of rational widening returns the exact mathematical product. -/
theorem rationalWideSigned {t w : IntTy} (ht : t ≠ .i128 ∧ t ≠ .u128)
    (hs : t.signed = true) (hw : widenType t = some w)
    (x : JInt t) (y : JInt .i64) :
    widemulBitIntI64 x y = .ok (JInt.wrap .i128 (x.val * y.val)) ∧
    widemulI64BitInt y x = .ok (JInt.wrap .i128 (y.val * x.val)) := by
  have hwx := rationalWidenFits hw x
  have hix := rationalFits128 ht x
  have hiy := rationalI64Fits128 y
  have hprod := rationalProductFits128 ht x y
  have hp := rationalSignedPromote128 hs hw
  have hcX : JInt.convert w.name w x.val = .ok (widenTo w x) := rationalConvertWrap _ _ _ hwx
  have hcY : JInt.convert IntTy.i128.name .i128 y.val = .ok (widenTo .i128 y) :=
    rationalConvertWrap _ _ _ hiy
  have hleft : (binop mulSame (widenTo w x) (widenTo .i128 y)).val = x.val * y.val := by
    rw [binop_eq, mulSame_val, remT_val, remT_val, widenTo_val, widenTo_val, hp.1,
      wrapInt_of_inRange w x.val hwx, wrapInt_of_inRange .i128 y.val hiy,
      wrapInt_of_inRange .i128 x.val hix, wrapInt_of_inRange .i128 y.val hiy,
      wrapInt_of_inRange .i128 (x.val * y.val) hprod]
  have hright : (binop mulSame (widenTo .i128 y) (widenTo w x)).val = y.val * x.val := by
    rw [binop_eq, mulSame_val, remT_val, remT_val, widenTo_val, widenTo_val, hp.2,
      wrapInt_of_inRange w x.val hwx, wrapInt_of_inRange .i128 y.val hiy,
      wrapInt_of_inRange .i128 y.val hiy, wrapInt_of_inRange .i128 x.val hix,
      wrapInt_of_inRange .i128 (y.val * x.val) (by rw [Int.mul_comm]; exact hprod)]
  constructor
  · simp only [widemulBitIntI64, hw, hs, ite_true, JuliaLean.base.number.widemul,
      hcX, hcY, bind, Except.bind, hleft]
    exact rationalConvertWrap _ _ _ hprod
  · simp only [widemulI64BitInt, hw, hs, ite_true, JuliaLean.base.number.widemul,
      hcX, hcY, bind, Except.bind, hright]
    exact rationalConvertWrap _ _ _ (by rw [Int.mul_comm]; exact hprod)

/-- The mixed unsigned/signed widening branch is exact in either operand order. -/
theorem rationalWideUnsigned {t w : IntTy} (ht : t ≠ .i128 ∧ t ≠ .u128)
    (hs : t.signed = false) (hw : widenType t = some w)
    (x : JInt t) (y : JInt .i64) :
    widemulBitIntI64 x y = .ok (JInt.wrap .i128 (x.val * y.val)) ∧
    widemulI64BitInt y x = .ok (JInt.wrap .i128 (y.val * x.val)) := by
  have hS (z : JInt .i64) : (widenTo .i128 z).val = z.val := by
    rw [widenTo_val, wrapInt_of_inRange .i128 z.val (rationalI64Fits128 z)]
  have hU (z : JInt t) : (widenTo w z).val = z.val := by
    rw [widenTo_val, wrapInt_of_inRange w z.val (rationalWidenFits hw z)]
  have hprod := rationalProductFits128 ht x y
  have hp := widemulExact_proven.1 .i64 t .i128 w rfl hs rfl hw
    (widenTo .i128) (widenTo w) hS hU y x
  constructor
  · simp only [widemulBitIntI64, hw, hs, Bool.false_eq_true, ite_false, hp.2]
    exact rationalConvertWrap _ _ _ hprod
  · simp only [widemulI64BitInt, hw, hs, Bool.false_eq_true, ite_false, hp.1]
    exact rationalConvertWrap _ _ _ (by rw [Int.mul_comm]; exact hprod)

/-- Every supported bounded component type has successful exact cross multiplication. -/
theorem rationalWideExact {t : IntTy} (ht : t ≠ .i128 ∧ t ≠ .u128)
    (x : JInt t) (y : JInt .i64) :
    widemulBitIntI64 x y = .ok (JInt.wrap .i128 (x.val * y.val)) ∧
    widemulI64BitInt y x = .ok (JInt.wrap .i128 (y.val * x.val)) := by
  obtain ⟨w, hw⟩ := rationalWidenExists t ht
  cases hs : t.signed with
  | false => exact rationalWideUnsigned ht hs hw x y
  | true => exact rationalWideSigned ht hs hw x y

/-- Successful supported widening stores the unwrapped product in its returned native value. -/
theorem rationalWideExactValues {t : IntTy} (ht : t ≠ .i128 ∧ t ≠ .u128)
    (x : JInt t) (y : JInt .i64) :
    ∃ a b : JInt .i128,
      widemulBitIntI64 x y = .ok a ∧ a.val = x.val * y.val ∧
      widemulI64BitInt y x = .ok b ∧ b.val = y.val * x.val := by
  have h := rationalWideExact ht x y
  refine ⟨JInt.wrap .i128 (x.val * y.val), JInt.wrap .i128 (y.val * x.val), h.1, ?_, h.2, ?_⟩
  · exact wrapInt_of_inRange .i128 _ (rationalProductFits128 ht x y)
  · exact wrapInt_of_inRange .i128 _ (by rw [Int.mul_comm]; exact rationalProductFits128 ht x y)

end JuliaLean.Derived.Topic3.Group3


namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean JuliaLean.base.rational JuliaLean.base.float JuliaLean.base.int
open JuliaLean.Proofs.base.int JuliaLean.Proofs.base.rational

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Native zero and one literals retain their ordinary values in every component type. -/
theorem rationalSmallLiterals (t : IntTy) :
    (JInt.lit t 0).val = 0 ∧ (JInt.lit t 1).val = 1 := by
  cases t <;> decide

/-- Rewrapping the value of a native integer returns that same integer. -/
theorem rationalWrapValue {t : IntTy} (x : JInt t) : JInt.wrap t x.val = x := by
  apply Subtype.ext
  exact wrapInt_of_inRange t x.val x.property

/-- Every signed component type represents negative one exactly. -/
theorem rationalMinusOneFits {t : IntTy} (ht : t.signed = true) :
    t.min ≤ -1 ∧ -1 ≤ t.max := by
  cases t <;> simp only [IntTy.signed, Bool.false_eq_true] at ht
  all_goals first | contradiction | decide

/-- The concrete integer sign call succeeds and agrees with the mathematical three-way sign. -/
theorem rationalSignRun {t : IntTy} (x : JInt t) :
    signBitInteger x = .ok (JInt.lit t (intSign x.val)) := by
  have h0 := (rationalSmallLiterals t).1
  have h1 := (rationalSmallLiterals t).2
  cases hs : t.signed with
  | false =>
    have hnonneg := nonneg_of_unsigned hs x
    have hzero : t.min ≤ 0 ∧ 0 ≤ t.max := by cases t <;> decide
    have hc : JInt.convert t.name t 0 = .ok (JInt.lit t 0) :=
      rationalConvertWrap _ _ _ hzero
    simp only [signBitInteger, hs, Bool.false_eq_true, ite_false,
      JuliaLean.base.number.signUnsigned, bind, Except.bind, hc, lt_eq, h0,
      JuliaLean.base.int.ifelse, pure, Except.pure, intSign]
    simp only [show ¬ x.val < 0 by omega, ite_false]
    by_cases hp : x.val > 0 <;>
      simp only [hp, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
  | true =>
    have hc : JInt.convert t.name t (-1) = .ok (JInt.lit t (-1)) :=
      rationalConvertWrap _ _ _ (rationalMinusOneFits hs)
    simp only [signBitInteger, hs, ite_true, JuliaLean.base.number.signReal,
      bind, Except.bind, hc, lt_eq, h0, JuliaLean.base.int.ifelse,
      pure, Except.pure, intSign]
    by_cases hm : x.val < 0
    · simp only [hm, decide_true, ite_true]
    · simp only [hm, decide_false, Bool.false_eq_true, ite_false]
      by_cases hp : x.val > 0
      · simp only [hp, decide_true, ite_true]
      · simp only [hp, decide_false, Bool.false_eq_true, ite_false]
        have hz : x.val = 0 := by omega
        exact congrArg Except.ok (by
          have h := rationalWrapValue x
          rw [hz] at h
          exact h.symm)

/-- The three-way integer sign always lies between negative one and one. -/
theorem rationalSignRange (v : Int) : -1 ≤ intSign v ∧ intSign v ≤ 1 := by
  unfold intSign
  split <;> omega

/-- Mathematical sign is zero exactly at zero. -/
theorem rationalSignZero (v : Int) : intSign v = 0 ↔ v = 0 := by
  unfold intSign
  split <;> omega

/-- The sign of a native integer is itself representable in that native type. -/
theorem rationalSignFits {t : IntTy} (x : JInt t) :
    t.min ≤ intSign x.val ∧ intSign x.val ≤ t.max := by
  have hr := rationalSignRange x.val
  have hx := x.property
  cases hs : t.signed with
  | false =>
    have hnn := nonneg_of_unsigned hs x
    have hsnn : 0 ≤ intSign x.val := by
      unfold intSign
      rw [if_neg (by omega)]
      split <;> omega
    cases t <;> simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hs ⊢ <;> omega
  | true =>
    cases t <;> simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hs ⊢ <;> omega

/-- Successful native sign stores exactly the mathematical sign value. -/
theorem rationalSignValue {t : IntTy} (x : JInt t) :
    (JInt.lit t (intSign x.val)).val = intSign x.val :=
  wrapInt_of_inRange t _ (rationalSignFits x)

/-- The concrete comparison dispatcher returns the mathematical three-way comparison. -/
theorem rationalCmpInteger {s t : IntTy} (x : JInt s) (y : JInt t) :
    cmpBitIntegers x y = JInt.lit .i64 (intCmp x.val y.val) := by
  simp only [cmpBitIntegers, JuliaLean.base.operators.cmpInteger,
    JuliaLean.base.operators.ifelseValue, lt_eq, intCmp]
  by_cases hxy : x.val < y.val <;> by_cases hyx : y.val < x.val <;>
    simp only [hxy, hyx, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]

/-- Promoting already equal product types returns the same pair without conversion. -/
theorem rationalPromotePair {α : Type} (x y : α) :
    promoteSamePair x y = .ok (x, y) := by
  rfl

end JuliaLean.Derived.Topic3.Group3


namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean JuliaLean.base.rational JuliaLean.base.intfuncs

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- The number of magnitude bits, with the zero convention used by rational comparisons. -/
def rationalBinaryDigits (z : Int) : Nat :=
  if z = 0 then 0 else z.natAbs.log2 + 1

theorem rationalUnsignedMagnitude {t : IntTy} (x : JInt t) :
    (JuliaLean.base.int.unsigned (JuliaLean.base.int.abs x)).val = (x.val.natAbs : Int) := by
  exact (JuliaLean.Proofs.base.intfuncs.splitSignExact_proven.1 t x).1

theorem rationalMagnitudePattern {t : IntTy} (x : JInt t) :
    JuliaLean.Proofs.base.int.pattern
      (JuliaLean.base.int.unsigned (JuliaLean.base.int.abs x)) = x.val.natAbs := by
  rw [JuliaLean.Proofs.base.int.pattern_of_unsigned
    (by cases t <;> rfl), rationalUnsignedMagnitude, Int.toNat_natCast]

theorem rationalTopBitNonzero {t : IntTy} (x : JInt t)
    (hx : JuliaLean.Proofs.base.int.pattern x ≠ 0) :
    topBit x = (JuliaLean.Proofs.base.int.pattern x).log2 + 1 := by
  have h8 : (JuliaLean.base.int.mul (JuliaLean.base.int.lit .i64 8)
      (JuliaLean.base.int.sizeof x)).val = t.bits := by
    simp only [JuliaLean.base.int.sizeof]
    cases t <;> decide
  unfold topBit JuliaLean.base.int.top_set_bit
  rw [JuliaLean.base.int.sub, JuliaLean.Proofs.base.int.sub_int_val, h8,
    JuliaLean.Proofs.base.int.leading_zeros_val, if_neg hx]
  have hl := JuliaLean.Proofs.base.int.log2_lt_bits x hx
  have hbits : t.bits ≤ 128 := by cases t <;> decide
  rw [wrapInt_of_inRange]
  · omega
  · simp only [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]
    omega

theorem rationalMagnitudeTopBit {t : IntTy} (x : JInt t) (hx : x.val ≠ 0) :
    topBit (JuliaLean.base.int.unsigned (JuliaLean.base.int.abs x)) =
      x.val.natAbs.log2 + 1 := by
  rw [rationalTopBitNonzero, rationalMagnitudePattern]
  rw [rationalMagnitudePattern]
  exact Int.natAbs_ne_zero.mpr hx

theorem rationalBinaryDigitsBound {t : IntTy} (x : JInt t) :
    rationalBinaryDigits x.val ≤ t.bits := by
  unfold rationalBinaryDigits
  split
  · omega
  · next hx =>
    have hp : JuliaLean.Proofs.base.int.pattern
        (JuliaLean.base.int.unsigned (JuliaLean.base.int.abs x)) ≠ 0 := by
      rw [rationalMagnitudePattern]
      exact Int.natAbs_ne_zero.mpr hx
    have hl := JuliaLean.Proofs.base.int.log2_lt_bits _ hp
    rw [rationalMagnitudePattern] at hl
    have ht : t.toUnsigned.bits = t.bits := by cases t <;> rfl
    rw [ht] at hl
    omega

/-- Binary digit counting never calls a quotient routine and succeeds for every bounded integer. -/
theorem rationalBinaryDigitsRun {t : IntTy} (x : JInt t) :
    ndigits0zBitInteger x (JInt.lit .i64 2) =
      .ok (JInt.lit .i64 (rationalBinaryDigits x.val)) := by
  unfold ndigits0zBitInteger ndigitsZeroBits ndigitsZero
  have hb : (JInt.lit .i64 2).val = 2 := rfl
  rw [hb, if_neg (by omega), if_pos (by omega)]
  unfold ndigitsPositiveBits ndigitsPositive
  by_cases hx : x.val = 0
  · rw [if_pos hx]
    simp only [rationalBinaryDigits, hx, ↓reduceIte]
    rfl
  · rw [if_neg hx]
    have hc : JuliaLean.base.int.convert .i64 (JInt.lit .i64 2) =
        .ok (JInt.lit .i64 2) := rfl
    rw [hc]
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hb,
      decide_true, Bool.true_and, ↓reduceIte]
    rw [rationalMagnitudeTopBit x hx]
    simp only [rationalBinaryDigits, hx, ↓reduceIte]
    rfl

theorem rationalBinaryDigitsLiteralValue {t : IntTy} (x : JInt t) :
    (JInt.lit .i64 (rationalBinaryDigits x.val)).val = rationalBinaryDigits x.val := by
  have hn := rationalBinaryDigitsBound x
  have hb : t.bits ≤ 128 := by cases t <;> decide
  change wrapInt .i64 _ = _
  apply wrapInt_of_inRange
  change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807
  omega

theorem rationalBinaryDigitsSuccess {t : IntTy} (x : JInt t) :
    ∃ count, ndigits0zBitInteger x (JInt.lit .i64 2) = .ok count ∧
      count.val = rationalBinaryDigits x.val ∧ 0 ≤ count.val ∧ count.val ≤ t.bits := by
  refine ⟨_, rationalBinaryDigitsRun x, rationalBinaryDigitsLiteralValue x, ?_, ?_⟩
  · rw [rationalBinaryDigitsLiteralValue]
    omega
  · rw [rationalBinaryDigitsLiteralValue]
    exact Int.ofNat_le.mpr (rationalBinaryDigitsBound x)

theorem rationalBinaryDigitsZeroIff (z : Int) : rationalBinaryDigits z = 0 ↔ z = 0 := by
  unfold rationalBinaryDigits
  split <;> simp_all

theorem rationalBinaryDigitsPowerBounds (z : Int) (hz : z ≠ 0) :
    2 ^ (rationalBinaryDigits z - 1) ≤ z.natAbs ∧
      z.natAbs < 2 ^ rationalBinaryDigits z := by
  simp only [rationalBinaryDigits, hz, ↓reduceIte, Nat.add_sub_cancel]
  exact ⟨Nat.log2_self_le (Int.natAbs_ne_zero.mpr hz), Nat.lt_log2_self⟩

end JuliaLean.Derived.Topic3.Group3


namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean JuliaLean.base.rational JuliaLean.base.float JuliaLean.base.int
open JuliaLean.Proofs.base.int JuliaLean.Proofs.base.rational

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Supported cross-products have magnitude strictly below the signed 128-bit limit. -/
theorem rationalProductMagnitude {t : IntTy} (ht : t ≠ .i128 ∧ t ≠ .u128)
    (x : JInt t) (y : JInt .i64) : (x.val * y.val).natAbs < 2 ^ 127 := by
  have hx : x.val.natAbs ≤ 18446744073709551615 := by
    have h := x.property
    cases t <;> simp [IntTy.min, IntTy.max, IntTy.bits, IntTy.signed] at h
    all_goals first | omega | exact False.elim (ht.1 rfl) | exact False.elim (ht.2 rfl)
  have hy : y.val.natAbs ≤ 9223372036854775808 := by
    have h := y.property
    change -9223372036854775808 ≤ y.val ∧ y.val ≤ 9223372036854775807 at h
    omega
  have hp := mul_natAbs_le hx hy
  omega

/-- The magnitude bit count of every supported cross-product is at most 127. -/
theorem rationalProductDigits {t : IntTy} (ht : t ≠ .i128 ∧ t ≠ .u128)
    (x : JInt t) (y : JInt .i64) : rationalBinaryDigits (x.val * y.val) ≤ 127 := by
  by_cases hz : x.val * y.val = 0
  · simp only [rationalBinaryDigits, hz, ite_true]
    omega
  · have hp := rationalProductMagnitude ht x y
    have hn : (x.val * y.val).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
    have hl := (Nat.log2_lt hn).mpr hp
    simp only [rationalBinaryDigits, hz, ite_false]
    omega

/-- Three-way comparison is determined solely by its strict comparisons in both directions. -/
theorem rationalCmpCongr (a b c d : Int) (hlt : a < b ↔ c < d) (hgt : b < a ↔ d < c) :
    intCmp a b = intCmp c d := by
  unfold intCmp
  simp only [hlt, hgt]

/-- Three-way comparison reverses when both operands are negated. -/
theorem rationalCmpNeg (a b : Int) : intCmp (-a) (-b) = intCmp b a := by
  apply rationalCmpCongr <;> omega

/-- Different mathematical signs order their original integers the same way. -/
theorem rationalDifferentSignsLt (a b : Int) (hne : intSign a ≠ intSign b) :
    intSign a < intSign b ↔ a < b := by
  by_cases ha : a < 0 <;> by_cases hpa : a > 0 <;>
    by_cases hb : b < 0 <;> by_cases hpb : b > 0 <;>
    simp only [intSign, ha, hpa, hb, hpb, ite_true, ite_false] at hne ⊢ <;> omega

/-- Multiplication by a positive scale preserves mathematical sign. -/
theorem rationalSignScale (a scale : Int) (hp : 0 < scale) :
    intSign (a * scale) = intSign a := by
  by_cases ha : a < 0
  · have hm : a * scale < 0 := Int.mul_neg_of_neg_of_pos ha hp
    simp only [intSign, ha, hm, ite_true]
  · by_cases hpa : 0 < a
    · have hm : 0 < a * scale := Int.mul_pos hpa hp
      simp only [intSign, ha, hpa, show ¬ a * scale < 0 by omega,
        hm, ite_true, ite_false]
    · have hz : a = 0 := by omega
      rw [hz, Int.zero_mul]

/-- The sign-shortcut branch compares every pair of positive rescalings exactly. -/
theorem rationalDifferentSignsCompare (a b leftScale rightScale : Int)
    (hl : 0 < leftScale) (hr : 0 < rightScale) (hne : intSign a ≠ intSign b) :
    intCmp (intSign a) (intSign b) = intCmp (a * leftScale) (b * rightScale) := by
  have hn : intSign (a * leftScale) ≠ intSign (b * rightScale) := by
    rw [rationalSignScale a leftScale hl, rationalSignScale b rightScale hr]
    exact hne
  apply rationalCmpCongr
  · have h := rationalDifferentSignsLt (a * leftScale) (b * rightScale) hn
    simpa only [rationalSignScale a leftScale hl, rationalSignScale b rightScale hr] using h
  · have h := rationalDifferentSignsLt (b * rightScale) (a * leftScale) (Ne.symm hn)
    simpa only [rationalSignScale a leftScale hl, rationalSignScale b rightScale hr] using h

/-- A strict difference in binary exponents determines the order of scaled positive magnitudes. -/
theorem rationalLog2ShiftLt {A B : Nat} {p : Int} (hA : 0 < A) (hB : 0 < B)
    (h : (A.log2 : Int) + 1 < (B.log2 : Int) + 1 + p) :
    A * 2 ^ ((-p).toNat) < B * 2 ^ (p.toNat) := by
  have hBne : B ≠ 0 := by omega
  by_cases hp : 0 ≤ p
  · have hneg : (-p).toNat = 0 := by omega
    rw [hneg]
    calc A * 2 ^ 0
      _ = A := by simp only [Nat.pow_zero, Nat.mul_one]
      _ < 2 ^ (A.log2 + 1) := Nat.lt_log2_self
      _ ≤ 2 ^ (B.log2 + p.toNat) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2 ^ B.log2 * 2 ^ p.toNat := Nat.pow_add 2 B.log2 p.toNat
      _ ≤ B * 2 ^ p.toNat := Nat.mul_le_mul_right _ (Nat.log2_self_le hBne)
  · have hpos : p.toNat = 0 := by omega
    rw [hpos]
    calc A * 2 ^ ((-p).toNat)
      _ < 2 ^ (A.log2 + 1) * 2 ^ ((-p).toNat) :=
          Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos _)
      _ = 2 ^ (A.log2 + 1 + (-p).toNat) := (Nat.pow_add 2 (A.log2 + 1) ((-p).toNat)).symm
      _ ≤ 2 ^ B.log2 := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ B := Nat.log2_self_le hBne
      _ = B * 2 ^ 0 := by simp only [Nat.pow_zero, Nat.mul_one]

/-- Unequal effective binary lengths order exact dyadic magnitudes. -/
theorem rationalMagnitudeBitsCompare (a b p : Int) (ha : a ≠ 0) (hb : b ≠ 0)
    (hne : (rationalBinaryDigits a : Int) ≠ (rationalBinaryDigits b : Int) + p) :
    intCmp (rationalBinaryDigits a : Int) ((rationalBinaryDigits b : Int) + p) =
      intCmp ((a.natAbs : Int) * ((2 ^ (-p).toNat : Nat) : Int))
        ((b.natAbs : Int) * ((2 ^ p.toNat : Nat) : Int)) := by
  have ha0 : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  have hb0 : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  have hda : (rationalBinaryDigits a : Int) = (a.natAbs.log2 : Int) + 1 := by
    simp only [rationalBinaryDigits, ha, ite_false, Int.natCast_add, Int.natCast_one]
  have hdb : (rationalBinaryDigits b : Int) = (b.natAbs.log2 : Int) + 1 := by
    simp only [rationalBinaryDigits, hb, ite_false, Int.natCast_add, Int.natCast_one]
  by_cases hlt : (rationalBinaryDigits a : Int) < (rationalBinaryDigits b : Int) + p
  · have hnat := rationalLog2ShiftLt ha0 hb0 (by rw [← hda, ← hdb]; exact hlt)
    have hscaled : (a.natAbs : Int) * ((2 ^ (-p).toNat : Nat) : Int) <
        (b.natAbs : Int) * ((2 ^ p.toNat : Nat) : Int) := by
      simpa only [Int.natCast_mul] using (Int.ofNat_lt.mpr hnat)
    simp only [intCmp, hlt, hscaled, ite_true]
  · have hgt : (rationalBinaryDigits b : Int) + p < (rationalBinaryDigits a : Int) := by omega
    have hnat := rationalLog2ShiftLt hb0 ha0 (p := -p) (by rw [← hda, ← hdb]; omega)
    rw [Int.neg_neg] at hnat
    have hscaled : (b.natAbs : Int) * ((2 ^ p.toNat : Nat) : Int) <
        (a.natAbs : Int) * ((2 ^ (-p).toNat : Nat) : Int) := by
      simpa only [Int.natCast_mul] using (Int.ofNat_lt.mpr hnat)
    simp only [intCmp, hlt, hgt, show ¬ (a.natAbs : Int) * ((2 ^ (-p).toNat : Nat) : Int) <
        (b.natAbs : Int) * ((2 ^ p.toNat : Nat) : Int) by omega,
      hscaled, ite_true, ite_false]

/-- Equal nonzero signs preserve positivity or negativity of both operands together. -/
theorem rationalSameSignCases (a b : Int) (hs : intSign a = intSign b)
    (hz : intSign a ≠ 0) : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) := by
  by_cases ha : a < 0 <;> by_cases hpa : a > 0 <;>
    by_cases hb : b < 0 <;> by_cases hpb : b > 0 <;>
    simp only [intSign, ha, hpa, hb, hpb, ite_true, ite_false] at hs hz <;> omega

/-- The unequal-effective-length branch respects the reversal of order for negative numbers. -/
theorem rationalBitsCompare (a b p : Int) (hs : intSign a = intSign b)
    (hz : intSign a ≠ 0)
    (hne : (rationalBinaryDigits a : Int) ≠ (rationalBinaryDigits b : Int) + p) :
    (if 0 < a then
      intCmp (rationalBinaryDigits a : Int) ((rationalBinaryDigits b : Int) + p)
     else intCmp ((rationalBinaryDigits b : Int) + p) (rationalBinaryDigits a : Int)) =
      intCmp (a * ((2 ^ (-p).toNat : Nat) : Int))
        (b * ((2 ^ p.toNat : Nat) : Int)) := by
  rcases rationalSameSignCases a b hs hz with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [if_pos ha]
    have h := rationalMagnitudeBitsCompare a b p (by omega) (by omega) hne
    rw [Int.natAbs_of_nonneg (by omega), Int.natAbs_of_nonneg (by omega)] at h
    exact h
  · rw [if_neg (by omega)]
    have h := rationalMagnitudeBitsCompare b a (-p) (by omega) (by omega) (by omega)
    rw [Int.neg_neg, Int.ofNat_natAbs_of_nonpos (by omega),
      Int.ofNat_natAbs_of_nonpos (by omega)] at h
    have hmove : intCmp ((rationalBinaryDigits b : Int) + p) (rationalBinaryDigits a : Int) =
        intCmp (rationalBinaryDigits b : Int) ((rationalBinaryDigits a : Int) + -p) := by
      apply rationalCmpCongr <;> omega
    rw [hmove, h]
    rw [Int.neg_mul, Int.neg_mul, rationalCmpNeg]

end JuliaLean.Derived.Topic3.Group3


namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean JuliaLean.base.rational

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem rationalBinaryDigitsUpper (z : Int) : z.natAbs < 2 ^ rationalBinaryDigits z := by
  by_cases hz : z = 0
  · subst z
    decide
  · exact (rationalBinaryDigitsPowerBounds z hz).2

/-- A binary alignment whose final magnitude has at most127 bits cannot overflow Int128. -/
theorem rationalShiftMagnitudeBound (z : Int) (k : Nat)
    (hbits : rationalBinaryDigits z + k ≤ 127) :
    (z * (2 : Int) ^ k).natAbs < 2 ^ 127 := by
  rw [Int.natAbs_mul, Int.natAbs_pow]
  change z.natAbs * 2 ^ k < 2 ^ 127
  calc
    z.natAbs * 2 ^ k < 2 ^ rationalBinaryDigits z * 2 ^ k :=
      Nat.mul_lt_mul_of_pos_right (rationalBinaryDigitsUpper z) (Nat.two_pow_pos k)
    _ = 2 ^ (rationalBinaryDigits z + k) := (Nat.pow_add _ _ _).symm
    _ ≤ 2 ^ 127 := Nat.pow_le_pow_right (by decide) hbits

theorem rationalShiftFits128 (z : Int) (k : Nat)
    (hbits : rationalBinaryDigits z + k ≤ 127) :
    IntTy.i128.min ≤ z * (2 : Int) ^ k ∧ z * (2 : Int) ^ k ≤ IntTy.i128.max := by
  have hm := rationalShiftMagnitudeBound z k hbits
  change (z * (2 : Int) ^ k).natAbs < 170141183460469231731687303715884105728 at hm
  change -170141183460469231731687303715884105728 ≤ _ ∧ _ ≤ 170141183460469231731687303715884105727
  omega

/-- A nonnegative native left shift agrees with multiplication whenever that product fits. -/
theorem rationalShiftExactOfFits {t : IntTy} (x : JInt t) (k : JInt .i64)
    (hk : 0 ≤ k.val)
    (hfit : t.min ≤ x.val * (2 : Int) ^ k.val.toNat ∧
      x.val * (2 : Int) ^ k.val.toNat ≤ t.max) :
    (JuliaLean.base.int.shl_Int x k).val = x.val * (2 : Int) ^ k.val.toNat := by
  rw [(JuliaLean.Proofs.base.int.shiftIntCount_proven t x k).2.1, if_pos hk]
  exact wrapInt_of_inRange t _ hfit

theorem rationalShiftExact128 (x : JInt .i128) (k : JInt .i64)
    (hk : 0 ≤ k.val) (hbits : rationalBinaryDigits x.val + k.val.toNat ≤ 127) :
    (JuliaLean.base.int.shl_Int x k).val = x.val * (2 : Int) ^ k.val.toNat :=
  rationalShiftExactOfFits x k hk (rationalShiftFits128 x.val k.val.toNat hbits)

/-- Adding a binary digit count to any finite Float64 exponent uses exact native arithmetic. -/
theorem rationalExponentAdditionValue (count exponent : JInt .i64)
    (hc : 0 ≤ count.val ∧ count.val ≤ 128)
    (he : -1074 ≤ exponent.val ∧ exponent.val ≤ 971) :
    (JuliaLean.base.int.add count exponent).val = count.val + exponent.val := by
  rw [JuliaLean.base.int.add, JuliaLean.Proofs.base.int.add_int_val]
  apply wrapInt_of_inRange
  change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807
  omega

theorem rationalBinaryExponentValue {t : IntTy} (x : JInt t) (exponent : JInt .i64)
    (he : -1074 ≤ exponent.val ∧ exponent.val ≤ 971) :
    (JuliaLean.base.int.add (JInt.lit .i64 (rationalBinaryDigits x.val)) exponent).val =
      (rationalBinaryDigits x.val : Int) + exponent.val := by
  have hc : 0 ≤ (JInt.lit .i64 (rationalBinaryDigits x.val)).val ∧
      (JInt.lit .i64 (rationalBinaryDigits x.val)).val ≤ 128 := by
    rw [rationalBinaryDigitsLiteralValue]
    have hb := rationalBinaryDigitsBound x
    have ht : t.bits ≤ 128 := by cases t <;> decide
    omega
  rw [rationalExponentAdditionValue _ _ hc he, rationalBinaryDigitsLiteralValue]

/-- Subtracting two finite Float64 exponents stays in the exact Int64 interval. -/
theorem rationalExponentSubtractValue (xp yp : JInt .i64)
    (hx : -1074 ≤ xp.val ∧ xp.val ≤ 971)
    (hy : -1074 ≤ yp.val ∧ yp.val ≤ 971) :
    (JuliaLean.base.int.sub xp yp).val = xp.val - yp.val := by
  rw [JuliaLean.base.int.sub, JuliaLean.Proofs.base.int.sub_int_val]
  apply wrapInt_of_inRange
  change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807
  omega

theorem rationalEqualBitAlignment (a b xp yp : Int)
    (heq : (rationalBinaryDigits a : Int) + xp = (rationalBinaryDigits b : Int) + yp)
    (hge : yp ≤ xp) :
    rationalBinaryDigits a + (xp - yp).toNat = rationalBinaryDigits b := by
  omega

/-- Equal total binary lengths ensure that aligning the left product preserves its full value. -/
theorem rationalAlignedLeftExact (a b : JInt .i128) (xp yp : JInt .i64)
    (hx : -1074 ≤ xp.val ∧ xp.val ≤ 971)
    (hy : -1074 ≤ yp.val ∧ yp.val ≤ 971)
    (hb : rationalBinaryDigits b.val ≤ 127)
    (heq : (rationalBinaryDigits a.val : Int) + xp.val =
      (rationalBinaryDigits b.val : Int) + yp.val)
    (hge : yp.val ≤ xp.val) :
    (JuliaLean.base.int.shl_Int a (JuliaLean.base.int.sub xp yp)).val =
      a.val * (2 : Int) ^ (xp.val - yp.val).toNat := by
  have hs := rationalExponentSubtractValue xp yp hx hy
  have hk : 0 ≤ (JuliaLean.base.int.sub xp yp).val := by rw [hs]; omega
  have hbits : rationalBinaryDigits a.val + (JuliaLean.base.int.sub xp yp).val.toNat ≤ 127 := by
    rw [hs, rationalEqualBitAlignment a.val b.val xp.val yp.val heq hge]
    exact hb
  rw [rationalShiftExact128 a _ hk hbits, hs]

/-- The symmetric alignment branch has the same no-overflow guarantee. -/
theorem rationalAlignedRightExact (a b : JInt .i128) (xp yp : JInt .i64)
    (hx : -1074 ≤ xp.val ∧ xp.val ≤ 971)
    (hy : -1074 ≤ yp.val ∧ yp.val ≤ 971)
    (ha : rationalBinaryDigits a.val ≤ 127)
    (heq : (rationalBinaryDigits a.val : Int) + xp.val =
      (rationalBinaryDigits b.val : Int) + yp.val)
    (hle : xp.val ≤ yp.val) :
    (JuliaLean.base.int.shl_Int b (JuliaLean.base.int.sub yp xp)).val =
      b.val * (2 : Int) ^ (yp.val - xp.val).toNat :=
  rationalAlignedLeftExact b a yp xp hy hx ha heq.symm hle

end JuliaLean.Derived.Topic3.Group3


namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean JuliaLean.base.rational JuliaLean.base.float JuliaLean.base.int
open JuliaLean.Proofs.base.int JuliaLean.Proofs.base.rational

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- The native post-multiplication comparison program, with its relation callbacks explicit. -/
def rationalNativeCore {R : Type}
    (rel128 : JInt .i128 → JInt .i128 → R)
    (rel64 : JInt .i64 → JInt .i64 → R) (zeroResult : Jl R)
    (a b : JInt .i128) (xp yp : JInt .i64) : Jl R :=
  rationalCoreProgram signBitInteger (fun a => ndigits0zBitInteger a (JInt.lit .i64 2))
    promoteSamePair (fun a b => !JuliaLean.base.int.eq a b)
    (fun s => JuliaLean.base.int.eq s (JInt.lit .i64 0))
    JuliaLean.base.int.add JuliaLean.base.int.eq (fun xp yp => JuliaLean.base.int.lt yp xp)
    JuliaLean.base.int.sub JuliaLean.base.int.shl_Int
    (fun a => JuliaLean.base.int.lt (JInt.lit .i64 0) a)
    rel128 rel64 zeroResult a b xp yp

/-- Moving a common exponent between both effective bit counts does not affect comparison. -/
theorem rationalBitsCompareOffsets (a b xp yp : Int)
    (hs : intSign a = intSign b) (hz : intSign a ≠ 0)
    (hne : (rationalBinaryDigits a : Int) + xp ≠ (rationalBinaryDigits b : Int) + yp) :
    (if 0 < a then
      intCmp ((rationalBinaryDigits a : Int) + xp) ((rationalBinaryDigits b : Int) + yp)
     else intCmp ((rationalBinaryDigits b : Int) + yp) ((rationalBinaryDigits a : Int) + xp)) =
      intCmp (a * ((2 ^ (xp - yp).toNat : Nat) : Int))
        (b * ((2 ^ (yp - xp).toNat : Nat) : Int)) := by
  have h := rationalBitsCompare a b (yp - xp) hs hz (by omega)
  rw [show -(yp - xp) = xp - yp by omega] at h
  have hleft : intCmp ((rationalBinaryDigits a : Int) + xp) ((rationalBinaryDigits b : Int) + yp) =
      intCmp (rationalBinaryDigits a : Int) ((rationalBinaryDigits b : Int) + (yp - xp)) := by
    apply rationalCmpCongr <;> omega
  have hright : intCmp ((rationalBinaryDigits b : Int) + yp) ((rationalBinaryDigits a : Int) + xp) =
      intCmp ((rationalBinaryDigits b : Int) + (yp - xp)) (rationalBinaryDigits a : Int) := by
    apply rationalCmpCongr <;> omega
  simpa only [hleft, hright] using h


end JuliaLean.Derived.Topic3.Group3


namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean JuliaLean.base.rational JuliaLean.base.int

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- A pure observation of the comparison branches after sign and digit calls return. -/
def rationalNativeCorePure {R : Type}
    (rel128 : JInt .i128 → JInt .i128 → R)
    (rel64 : JInt .i64 → JInt .i64 → R) (zeroResult : Jl R)
    (a b sa sb : JInt .i128) (xp yp ca cb : JInt .i64) : Jl R :=
  rationalCoreProgramPure (fun a b => !JuliaLean.base.int.eq a b)
    (fun s => JuliaLean.base.int.eq s (JInt.lit .i64 0))
    JuliaLean.base.int.add JuliaLean.base.int.eq (fun xp yp => JuliaLean.base.int.lt yp xp)
    JuliaLean.base.int.sub JuliaLean.base.int.shl_Int
    (fun a => JuliaLean.base.int.lt (JInt.lit .i64 0) a)
    rel128 rel64 zeroResult a b sa sb xp yp ca cb

/-- The native program can be reduced using only successful abstract callback results. -/
theorem rationalNativeCoreExpand {R : Type}
    (rel128 : JInt .i128 → JInt .i128 → R)
    (rel64 : JInt .i64 → JInt .i64 → R) (zeroResult : Jl R)
    (a b sa sb : JInt .i128) (xp yp ca cb : JInt .i64)
    (hsa : signBitInteger a = .ok sa) (hsb : signBitInteger b = .ok sb)
    (hca : ndigits0zBitInteger a (JInt.lit .i64 2) = .ok ca)
    (hcb : ndigits0zBitInteger b (JInt.lit .i64 2) = .ok cb) :
    rationalNativeCore rel128 rel64 zeroResult a b xp yp =
      rationalNativeCorePure rel128 rel64 zeroResult a b sa sb xp yp ca cb := by
  exact rationalCoreProgramExpand signBitInteger
    (fun a => ndigits0zBitInteger a (JInt.lit .i64 2)) promoteSamePair
    (fun a b => !JuliaLean.base.int.eq a b)
    (fun s => JuliaLean.base.int.eq s (JInt.lit .i64 0))
    JuliaLean.base.int.add JuliaLean.base.int.eq (fun xp yp => JuliaLean.base.int.lt yp xp)
    JuliaLean.base.int.sub JuliaLean.base.int.shl_Int
    (fun a => JuliaLean.base.int.lt (JInt.lit .i64 0) a)
    rel128 rel64 zeroResult a b sa sb xp yp ca cb hsa hsb hca hcb (rationalPromotePair a b)

end JuliaLean.Derived.Topic3.Group3


namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean JuliaLean.base.rational JuliaLean.base.float JuliaLean.base.int
open JuliaLean.Proofs.base.int JuliaLean.Proofs.base.rational

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Every branch of the native comparison core agrees with exact dyadic cross-comparison. -/
theorem rationalNativeCorePureCorrect {R : Type} (f : Int → R)
    (rel128 : JInt .i128 → JInt .i128 → R)
    (rel64 : JInt .i64 → JInt .i64 → R) (zeroResult : Jl R)
    (hrel128 : ∀ a b, rel128 a b = f (intCmp a.val b.val))
    (hrel64 : ∀ a b, rel64 a b = f (intCmp a.val b.val))
    (a b : JInt .i128) (xp yp : JInt .i64)
    (hx : -1074 ≤ xp.val ∧ xp.val ≤ 971)
    (hy : -1074 ≤ yp.val ∧ yp.val ≤ 971)
    (ha : rationalBinaryDigits a.val ≤ 127)
    (hb : rationalBinaryDigits b.val ≤ 127)
    (hzero : a.val = 0 → b.val = 0 → zeroResult = .ok (f 0)) :
    rationalNativeCorePure rel128 rel64 zeroResult a b
      (JInt.lit .i128 (intSign a.val)) (JInt.lit .i128 (intSign b.val)) xp yp
      (JInt.lit .i64 (rationalBinaryDigits a.val)) (JInt.lit .i64 (rationalBinaryDigits b.val)) =
      .ok (f (intCmp (a.val * ((2 ^ (xp.val - yp.val).toNat : Nat) : Int))
        (b.val * ((2 ^ (yp.val - xp.val).toNat : Nat) : Int)))) := by
  have h0 : (JInt.lit .i64 0).val = 0 := rfl
  simp only [rationalNativeCorePure, rationalCoreProgramPure, eq_eq, rationalSignValue, h0]
  by_cases hs : intSign a.val = intSign b.val
  · have hsBool : decide (intSign a.val = intSign b.val) = true := decide_eq_true hs
    simp only [hsBool, Bool.not_true, Bool.false_eq_true, ite_false]
    by_cases hz : intSign a.val = 0
    · have haz : a.val = 0 := (rationalSignZero a.val).mp hz
      have hbz : b.val = 0 := (rationalSignZero b.val).mp (hs.symm.trans hz)
      simp only [hz, decide_true, ite_true]
      rw [hzero haz hbz, haz, hbz]
      simp only [Int.zero_mul, intCmp, Int.lt_irrefl, ite_false]
    · simp only [hz, decide_false, Bool.false_eq_true, ite_false,
        rationalBinaryExponentValue a xp hx,
        rationalBinaryExponentValue b yp hy]
      by_cases heq : (rationalBinaryDigits a.val : Int) + xp.val =
          (rationalBinaryDigits b.val : Int) + yp.val
      · simp only [heq, decide_true, ite_true, lt_eq]
        by_cases hgt : yp.val < xp.val
        · have hshift := rationalAlignedLeftExact a b xp yp hx hy hb heq (by omega)
          have hzpow : (yp.val - xp.val).toNat = 0 := by omega
          simp only [hgt, decide_true, ite_true, hrel128, hshift, hzpow, Nat.pow_zero,
            Int.natCast_one, Int.mul_one, Int.natCast_pow]
          rfl
        · have hshift := rationalAlignedRightExact a b xp yp hx hy ha heq (by omega)
          have hzpow : (xp.val - yp.val).toNat = 0 := by omega
          simp only [hgt, decide_false, Bool.false_eq_true, ite_false, hrel128,
            hshift, hzpow, Nat.pow_zero, Int.natCast_one, Int.mul_one, Int.natCast_pow]
          rfl
      · have hcmp := rationalBitsCompareOffsets a.val b.val xp.val yp.val hs hz heq
        simp only [heq, decide_false, Bool.false_eq_true, ite_false, lt_eq, h0]
        by_cases hpos : 0 < a.val
        · simp only [hpos, decide_true, ite_true, hrel64,
            rationalBinaryExponentValue a xp hx, rationalBinaryExponentValue b yp hy]
          simp only [hpos, ite_true] at hcmp
          rw [hcmp]
        · simp only [hpos, decide_false, Bool.false_eq_true, ite_false, hrel64,
            rationalBinaryExponentValue a xp hx, rationalBinaryExponentValue b yp hy]
          simp only [hpos, ite_false] at hcmp
          rw [hcmp]
  · have hcmp := rationalDifferentSignsCompare a.val b.val
      (((2 ^ (xp.val - yp.val).toNat : Nat) : Int))
      (((2 ^ (yp.val - xp.val).toNat : Nat) : Int))
      (Int.natCast_pos.mpr (Nat.two_pow_pos _))
      (Int.natCast_pos.mpr (Nat.two_pow_pos _)) hs
    simp only [hs, decide_false, Bool.not_false, ite_true, hrel128, rationalSignValue, hcmp]

/-- Every branch of the native comparison core agrees with exact dyadic cross-comparison. -/
theorem rationalNativeCoreCorrect {R : Type} (f : Int → R)
    (rel128 : JInt .i128 → JInt .i128 → R)
    (rel64 : JInt .i64 → JInt .i64 → R) (zeroResult : Jl R)
    (hrel128 : ∀ a b, rel128 a b = f (intCmp a.val b.val))
    (hrel64 : ∀ a b, rel64 a b = f (intCmp a.val b.val))
    (a b : JInt .i128) (xp yp : JInt .i64)
    (hx : -1074 ≤ xp.val ∧ xp.val ≤ 971)
    (hy : -1074 ≤ yp.val ∧ yp.val ≤ 971)
    (ha : rationalBinaryDigits a.val ≤ 127)
    (hb : rationalBinaryDigits b.val ≤ 127)
    (hzero : a.val = 0 → b.val = 0 → zeroResult = .ok (f 0)) :
    rationalNativeCore rel128 rel64 zeroResult a b xp yp =
      .ok (f (intCmp (a.val * ((2 ^ (xp.val - yp.val).toNat : Nat) : Int))
        (b.val * ((2 ^ (yp.val - xp.val).toNat : Nat) : Int)))) := by
  have hex := rationalNativeCoreExpand rel128 rel64 zeroResult a b
    (JInt.lit .i128 (intSign a.val)) (JInt.lit .i128 (intSign b.val)) xp yp
    (JInt.lit .i64 (rationalBinaryDigits a.val)) (JInt.lit .i64 (rationalBinaryDigits b.val))
    (rationalSignRun a) (rationalSignRun b) (rationalBinaryDigitsRun a) (rationalBinaryDigitsRun b)
  exact hex.trans (rationalNativeCorePureCorrect f rel128 rel64 zeroResult hrel128 hrel64
    a b xp yp hx hy ha hb hzero)

end JuliaLean.Derived.Topic3.Group3


end JuliaLean.Proofs.base.rational
