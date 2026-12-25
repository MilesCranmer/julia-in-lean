import JuliaLean.Proofs.base.rational.ScaledIntegerComparison

namespace JuliaLean.Proofs.base.rational

namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean JuliaLean.base.rational JuliaLean.base.float
open JuliaLean.Promotion (Fl)

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- The two public exceptional classifications exhaust the nonfinite cases. -/
theorem rationalFloatFinite {T : FTy} (x : FV T)
    (hn : isnan_IEEEFloat x = false) (hi : isinf_IEEEFloat x = false) :
    x.isfinite = true := by
  rw [JuliaLean.Proofs.base.float.isnan_IEEEFloat_eq] at hn
  rw [JuliaLean.Proofs.base.float.isinf_IEEEFloat_eq] at hi
  by_cases he : x.expField = T.fmt.emax
  · by_cases hz : x.frac = 0 <;> simp_all [Fl.isnan, Fl.isinf, Fl.isfinite]
  · simp [Fl.isfinite, he]

theorem rationalFloatNumeratorBounds (x : FV .f64) (hf : x.isfinite = true) :
    0 ≤ (decompose x).1.val ∧ (decompose x).1.val < 9007199254740992 := by
  have hn := ((JuliaLean.Proofs.base.float.decompose_spec .f64 x).2.2 hf).1
  rw [hn]
  have hfrac : x.frac < 4503599627370496 := Nat.mod_lt _ (by decide)
  unfold JuliaLean.Proofs.base.float.TruncProofs.mantissaNat
  rw [show (2 : Nat) ^ FTy.f64.fmt.sb = 4503599627370496 from rfl]
  split <;> omega

theorem rationalFloatExponentBounds (x : FV .f64) (hf : x.isfinite = true) :
    -1074 ≤ (decompose x).2.1.val ∧ (decompose x).2.1.val ≤ 971 := by
  have hp := ((JuliaLean.Proofs.base.float.decompose_spec .f64 x).2.2 hf).2.1
  rw [hp]
  have he : x.expField < 2047 :=
    JuliaLean.Proofs.base.float.RemainderProofs.finite_exp_lt x hf
  rw [show (FTy.f64.fmt.bias : Int) = 1023 from rfl,
    show (FTy.f64.fmt.sb : Int) = 52 from rfl]
  split <;> omega

theorem rationalFloatDenominatorSign (x : FV .f64) (hf : x.isfinite = true) :
    (decompose x).2.2.val = (if x.signbit then -1 else 1) :=
  ((JuliaLean.Proofs.base.float.decompose_spec .f64 x).2.2 hf).2.2.1

theorem rationalFloatDenominatorUnit (x : FV .f64) (hf : x.isfinite = true) :
    (decompose x).2.2.val = -1 ∨ (decompose x).2.2.val = 1 := by
  rw [rationalFloatDenominatorSign x hf]
  cases x.signbit <;> simp

/-- All finite decomposition components lie far inside the signed native range. -/
theorem rationalFloatDecomposeBounds (x : FV .f64)
    (hn : isnan_IEEEFloat x = false) (hi : isinf_IEEEFloat x = false) :
    0 ≤ (decompose x).1.val ∧ (decompose x).1.val < 9007199254740992 ∧
    -1074 ≤ (decompose x).2.1.val ∧ (decompose x).2.1.val ≤ 971 ∧
    ((decompose x).2.2.val = -1 ∨ (decompose x).2.2.val = 1) := by
  have hf := rationalFloatFinite x hn hi
  exact ⟨(rationalFloatNumeratorBounds x hf).1, (rationalFloatNumeratorBounds x hf).2,
    (rationalFloatExponentBounds x hf).1, (rationalFloatExponentBounds x hf).2,
    rationalFloatDenominatorUnit x hf⟩

theorem rationalFloatNegNumeratorExact (x : FV .f64) (hf : x.isfinite = true) :
    (JuliaLean.base.int.neg (decompose x).1).val = -(decompose x).1.val := by
  rw [JuliaLean.base.int.neg, JuliaLean.Proofs.base.int.neg_int_val]
  apply wrapInt_of_inRange
  have hn := rationalFloatNumeratorBounds x hf
  change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807
  omega

theorem rationalFloatNegDenominatorExact (x : FV .f64) (hf : x.isfinite = true) :
    (JuliaLean.base.int.neg (decompose x).2.2).val = -(decompose x).2.2.val := by
  rw [JuliaLean.base.int.neg, JuliaLean.Proofs.base.int.neg_int_val]
  apply wrapInt_of_inRange
  have hd := rationalFloatDenominatorUnit x hf
  change -9223372036854775808 ≤ _ ∧ _ ≤ 9223372036854775807
  omega

theorem rationalFloatDenominatorNegative (x : FV .f64) (hf : x.isfinite = true) :
    ((decompose x).2.2.val < 0 ↔ x.signbit = true) := by
  rw [rationalFloatDenominatorSign x hf]
  cases x.signbit <;> simp

theorem rationalFloatSignedNumeratorBounds (x : FV .f64) (hf : x.isfinite = true) :
    let yn := if (decompose x).2.2.val < 0 then -(decompose x).1.val else (decompose x).1.val;
    -9007199254740992 < yn ∧ yn < 9007199254740992 := by
  have hn := rationalFloatNumeratorBounds x hf
  dsimp only
  split <;> omega

theorem rationalFloatSignedNumerator (x : FV .f64) (hf : x.isfinite = true) :
    (if (decompose x).2.2.val < 0 then -(decompose x).1.val else (decompose x).1.val) =
      (decompose x).2.2.val * (decompose x).1.val := by
  rcases rationalFloatDenominatorUnit x hf with hd | hd <;> rw [hd] <;> simp

/-- The dyadic numerator used by the six comparison methods represents the finite float exactly. -/
theorem rationalFloatExactDyadic (x : FV .f64) (hf : x.isfinite = true) :
    let yn := if (decompose x).2.2.val < 0 then -(decompose x).1.val else (decompose x).1.val
    let yp := (decompose x).2.1.val
    x.toRat = (yn * (if 0 ≤ yp then ((2 ^ yp.toNat : Nat) : Int) else 1),
      if 0 ≤ yp then 1 else 2 ^ (-yp).toNat) := by
  dsimp only
  rw [rationalFloatSignedNumerator x hf]
  by_cases hp : 0 ≤ (decompose x).2.1.val <;>
    simpa only [hp, ite_true, ite_false, Int.natCast_one] using
      ((JuliaLean.Proofs.base.float.decompose_spec .f64 x).2.2 hf).2.2.2

end JuliaLean.Derived.Topic3.Group3


namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean JuliaLean.base.rational JuliaLean.base.float

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- The zero-aware binary digit bound is equivalent to the usual power-of-two magnitude bound. -/
theorem rationalBinaryDigitsLeIff (z : Int) (k : Nat) :
    rationalBinaryDigits z ≤ k ↔ z.natAbs < 2 ^ k := by
  by_cases hz : z = 0
  · subst z
    simp only [rationalBinaryDigits, ite_true, Int.natAbs_zero, Nat.zero_le]
    exact iff_of_true trivial (Nat.two_pow_pos k)
  · simp only [rationalBinaryDigits, hz, ite_false]
    constructor
    · intro h
      exact (Nat.log2_lt (Int.natAbs_ne_zero.mpr hz)).mp (by omega)
    · intro h
      have hl := (Nat.log2_lt (Int.natAbs_ne_zero.mpr hz)).mpr h
      omega

theorem rationalSupportedMagnitude {t : IntTy}
    (ht : t ≠ .i128 ∧ t ≠ .u128) (x : JInt t) :
    x.val.natAbs < 18446744073709551616 := by
  have hx := x.property
  cases t <;> simp [IntTy.min, IntTy.max, IntTy.bits, IntTy.signed] at hx
  all_goals first | omega | exact False.elim (ht.1 rfl) | exact False.elim (ht.2 rfl)

theorem rationalSupportedDigits {t : IntTy}
    (ht : t ≠ .i128 ∧ t ≠ .u128) (x : JInt t) :
    rationalBinaryDigits x.val ≤ 64 := by
  apply (rationalBinaryDigitsLeIff x.val 64).mpr
  exact rationalSupportedMagnitude ht x

theorem rationalFloatSignedNumeratorMagnitude (x : FV .f64) (hf : x.isfinite = true) :
    (if (decompose x).2.2.val < 0 then -(decompose x).1.val else (decompose x).1.val).natAbs <
      9007199254740992 := by
  have h := rationalFloatSignedNumeratorBounds x hf
  dsimp only at h
  omega

theorem rationalFloatSignedNumeratorDigits (x : FV .f64) (hf : x.isfinite = true) :
    rationalBinaryDigits
      (if (decompose x).2.2.val < 0 then -(decompose x).1.val else (decompose x).1.val) ≤ 53 := by
  apply (rationalBinaryDigitsLeIff _ 53).mpr
  exact rationalFloatSignedNumeratorMagnitude x hf

/-- A finite Float64 mantissa multiplied by any supported rational denominator uses at most117 bits. -/
theorem rationalFiniteCrossProductMagnitude {t : IntTy}
    (ht : t ≠ .i128 ∧ t ≠ .u128) (den : JInt t) (x : FV .f64) (hf : x.isfinite = true) :
    ((if (decompose x).2.2.val < 0 then -(decompose x).1.val else (decompose x).1.val) *
      den.val).natAbs < 2 ^ 117 := by
  let yn := if (decompose x).2.2.val < 0 then -(decompose x).1.val else (decompose x).1.val
  have hy : yn.natAbs < 2 ^ 53 := rationalFloatSignedNumeratorMagnitude x hf
  have hd : den.val.natAbs < 2 ^ 64 := rationalSupportedMagnitude ht den
  change (yn * den.val).natAbs < 2 ^ 117
  rw [Int.natAbs_mul]
  calc
    yn.natAbs * den.val.natAbs ≤ yn.natAbs * 2 ^ 64 :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt hd)
    _ < 2 ^ 53 * 2 ^ 64 := Nat.mul_lt_mul_of_pos_right hy (Nat.two_pow_pos 64)
    _ = 2 ^ 117 := rfl

theorem rationalFiniteCrossProductDigits {t : IntTy}
    (ht : t ≠ .i128 ∧ t ≠ .u128) (den : JInt t) (x : FV .f64) (hf : x.isfinite = true) :
    rationalBinaryDigits
      ((if (decompose x).2.2.val < 0 then -(decompose x).1.val else (decompose x).1.val) *
        den.val) ≤ 117 :=
  (rationalBinaryDigitsLeIff _ 117).mpr (rationalFiniteCrossProductMagnitude ht den x hf)

theorem rationalFiniteProductDigits {t : IntTy}
    (ht : t ≠ .i128 ∧ t ≠ .u128) (q : Rat t) (x : FV .f64) (hf : x.isfinite = true) :
    rationalBinaryDigits q.num.val ≤ 64 ∧
    rationalBinaryDigits
      ((if (decompose x).2.2.val < 0 then -(decompose x).1.val else (decompose x).1.val) *
        q.den.val) ≤ 117 :=
  ⟨rationalSupportedDigits ht q.num, rationalFiniteCrossProductDigits ht q.den x hf⟩

/-- Either signed denominator is normalized to the positive unit without changing the dyadic value. -/
theorem rationalFloatNormalizedDenominator (x : FV .f64) (hf : x.isfinite = true) :
    (if (decompose x).2.2.val < 0 then -(decompose x).2.2.val else (decompose x).2.2.val) = 1 := by
  rcases rationalFloatDenominatorUnit x hf with hd | hd <;> rw [hd] <;> decide

end JuliaLean.Derived.Topic3.Group3


namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean JuliaLean.base.rational JuliaLean.base.float JuliaLean.base.int
open JuliaLean.Proofs.base.int JuliaLean.Proofs.base.rational

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- The finite float decomposition after moving its sign into the numerator. -/
def rationalFloatNormalizedPair (x : FV .f64) : JInt .i64 × JInt .i64 :=
  if JuliaLean.base.int.lt (decompose x).2.2 (JInt.lit .i64 0) then
    (-(decompose x).1, -(decompose x).2.2)
  else ((decompose x).1, (decompose x).2.2)

/-- The shared forward comparison program after its non-NaN and denominator tests. -/
def rationalForwardCore {t : IntTy} {R : Type}
    (rel : {s u : IntTy} → JInt s → JInt u → R) (q : Rat t) (x : FV .f64) : Jl R := do
  let a ← widemulBitIntI64 q.num (rationalFloatNormalizedPair x).2
  let b ← widemulI64BitInt (rationalFloatNormalizedPair x).1 q.den
  rationalNativeCore (@rel .i128 .i128) (@rel .i64 .i64)
    (.ok (rel q.num (rationalFloatNormalizedPair x).1))
    a b (JInt.lit .i64 0) (decompose x).2.1

/-- The same comparison program with the float and rational arguments interchanged. -/
def rationalReverseCore {t : IntTy} {R : Type}
    (rel : {s u : IntTy} → JInt s → JInt u → R) (x : FV .f64) (q : Rat t) : Jl R := do
  let a ← widemulI64BitInt (rationalFloatNormalizedPair x).1 q.den
  let b ← widemulBitIntI64 q.num (rationalFloatNormalizedPair x).2
  rationalNativeCore (@rel .i128 .i128) (@rel .i64 .i64)
    (.ok (rel (rationalFloatNormalizedPair x).1 q.num))
    a b (decompose x).2.1 (JInt.lit .i64 0)

/-- Normalization preserves the exact signed numerator supplied by float decomposition. -/
theorem rationalFloatNormalizedNumeratorValue (x : FV .f64) (hf : x.isfinite = true) :
    (rationalFloatNormalizedPair x).1.val =
      if (decompose x).2.2.val < 0 then -(decompose x).1.val else (decompose x).1.val := by
  have h0 : (JInt.lit .i64 0).val = 0 := rfl
  simp only [rationalFloatNormalizedPair, lt_eq, h0]
  by_cases h : (decompose x).2.2.val < 0
  · simp only [h, decide_true, ite_true]
    change wrapInt .i64 (-(decompose x).1.val) = _
    simpa only [JuliaLean.base.int.neg, neg_int_val] using rationalFloatNegNumeratorExact x hf
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]

/-- Every finite normalized float denominator is the exact native positive unit. -/
theorem rationalFloatNormalizedDenominatorValue (x : FV .f64) (hf : x.isfinite = true) :
    (rationalFloatNormalizedPair x).2.val = 1 := by
  have h0 : (JInt.lit .i64 0).val = 0 := rfl
  have hn := rationalFloatNormalizedDenominator x hf
  simp only [rationalFloatNormalizedPair, lt_eq, h0]
  by_cases h : (decompose x).2.2.val < 0
  · simp only [h, decide_true, ite_true]
    change wrapInt .i64 (-(decompose x).2.2.val) = 1
    have hd : wrapInt .i64 (-(decompose x).2.2.val) = -(decompose x).2.2.val := by
      simpa only [JuliaLean.base.int.neg, neg_int_val] using rationalFloatNegDenominatorExact x hf
    rw [hd]
    simpa only [h, ite_true] using hn
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    simpa only [h, ite_false] using hn

end JuliaLean.Derived.Topic3.Group3


namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean JuliaLean.base.rational JuliaLean.base.float JuliaLean.base.int
open JuliaLean.Proofs.base.int JuliaLean.Proofs.base.rational

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Exactness of every forward relation callback for finite floats and supported component widths. -/
theorem rationalForwardCoreCorrect {t : IntTy} {R : Type}
    (ht : t ≠ .i128 ∧ t ≠ .u128) (f : Int → R)
    (rel : {s u : IntTy} → JInt s → JInt u → R)
    (hrel : ∀ {s u} (a : JInt s) (b : JInt u), rel a b = f (intCmp a.val b.val))
    (q : Rat t) (x : FV .f64) (hq : 0 < q.den.val) (hf : x.isfinite = true) :
    rationalForwardCore rel q x =
      .ok (f (intCmp
        (q.num.val * ((2 ^ (-(decompose x).2.1.val).toNat : Nat) : Int))
        (((if (decompose x).2.2.val < 0 then -(decompose x).1.val else (decompose x).1.val) *
          q.den.val) * ((2 ^ (decompose x).2.1.val.toNat : Nat) : Int)))) := by
  obtain ⟨a, unusedA, hra, hav, _, _⟩ :=
    rationalWideExactValues ht q.num (rationalFloatNormalizedPair x).2
  obtain ⟨unusedB, b, _, _, hrb, hbv⟩ :=
    rationalWideExactValues ht q.den (rationalFloatNormalizedPair x).1
  rw [rationalFloatNormalizedDenominatorValue x hf, Int.mul_one] at hav
  have hnv := rationalFloatNormalizedNumeratorValue x hf
  have hda : rationalBinaryDigits a.val ≤ 127 := by
    rw [hav]
    have h := rationalSupportedDigits ht q.num
    omega
  have hdb : rationalBinaryDigits b.val ≤ 127 := by
    rw [hbv, hnv]
    have h := rationalFiniteCrossProductDigits ht q.den x hf
    omega
  have hzero : a.val = 0 → b.val = 0 →
      (.ok (rel q.num (rationalFloatNormalizedPair x).1) : Jl R) = .ok (f 0) := by
    intro hza hzb
    have hqn : q.num.val = 0 := hav.symm.trans hza
    have hyn : (rationalFloatNormalizedPair x).1.val = 0 := by
      have hm : (rationalFloatNormalizedPair x).1.val * q.den.val = 0 := hbv.symm.trans hzb
      rcases Int.mul_eq_zero.mp hm with h | h
      · exact h
      · omega
    rw [hrel, hqn, hyn]
    rfl
  have hc := rationalNativeCoreCorrect f (@rel .i128 .i128) (@rel .i64 .i64)
    (.ok (rel q.num (rationalFloatNormalizedPair x).1))
    (fun a b => hrel a b) (fun a b => hrel a b) a b (JInt.lit .i64 0) (decompose x).2.1
    (by decide) (rationalFloatExponentBounds x hf) hda hdb hzero
  have hex : rationalForwardCore rel q x =
      rationalNativeCore (@rel .i128 .i128) (@rel .i64 .i64)
        (.ok (rel q.num (rationalFloatNormalizedPair x).1))
        a b (JInt.lit .i64 0) (decompose x).2.1 := by
    simp only [rationalForwardCore, hra, hrb, bind, Except.bind]
  exact hex.trans (hc.trans (by
    have h0 : (JInt.lit .i64 0).val = 0 := rfl
    simp only [h0, hav, hbv, hnv, Int.zero_sub, Int.sub_zero]))

/-- Interchanging the source arguments gives the opposite exact dyadic relation. -/
theorem rationalReverseCoreCorrect {t : IntTy} {R : Type}
    (ht : t ≠ .i128 ∧ t ≠ .u128) (f : Int → R)
    (rel : {s u : IntTy} → JInt s → JInt u → R)
    (hrel : ∀ {s u} (a : JInt s) (b : JInt u), rel a b = f (intCmp a.val b.val))
    (x : FV .f64) (q : Rat t) (hq : 0 < q.den.val) (hf : x.isfinite = true) :
    rationalReverseCore rel x q =
      .ok (f (intCmp
        (((if (decompose x).2.2.val < 0 then -(decompose x).1.val else (decompose x).1.val) *
          q.den.val) * ((2 ^ (decompose x).2.1.val.toNat : Nat) : Int))
        (q.num.val * ((2 ^ (-(decompose x).2.1.val).toNat : Nat) : Int)))) := by
  obtain ⟨unusedA, a, _, _, hra, hav⟩ :=
    rationalWideExactValues ht q.den (rationalFloatNormalizedPair x).1
  obtain ⟨b, unusedB, hrb, hbv, _, _⟩ :=
    rationalWideExactValues ht q.num (rationalFloatNormalizedPair x).2
  rw [rationalFloatNormalizedDenominatorValue x hf, Int.mul_one] at hbv
  have hnv := rationalFloatNormalizedNumeratorValue x hf
  have hda : rationalBinaryDigits a.val ≤ 127 := by
    rw [hav, hnv]
    have h := rationalFiniteCrossProductDigits ht q.den x hf
    omega
  have hdb : rationalBinaryDigits b.val ≤ 127 := by
    rw [hbv]
    have h := rationalSupportedDigits ht q.num
    omega
  have hzero : a.val = 0 → b.val = 0 →
      (.ok (rel (rationalFloatNormalizedPair x).1 q.num) : Jl R) = .ok (f 0) := by
    intro hza hzb
    have hqn : q.num.val = 0 := hbv.symm.trans hzb
    have hyn : (rationalFloatNormalizedPair x).1.val = 0 := by
      have hm : (rationalFloatNormalizedPair x).1.val * q.den.val = 0 := hav.symm.trans hza
      rcases Int.mul_eq_zero.mp hm with h | h
      · exact h
      · omega
    rw [hrel, hqn, hyn]
    rfl
  have hc := rationalNativeCoreCorrect f (@rel .i128 .i128) (@rel .i64 .i64)
    (.ok (rel (rationalFloatNormalizedPair x).1 q.num))
    (fun a b => hrel a b) (fun a b => hrel a b) a b (decompose x).2.1 (JInt.lit .i64 0)
    (rationalFloatExponentBounds x hf) (by decide) hda hdb hzero
  have hex : rationalReverseCore rel x q =
      rationalNativeCore (@rel .i128 .i128) (@rel .i64 .i64)
        (.ok (rel (rationalFloatNormalizedPair x).1 q.num))
        a b (decompose x).2.1 (JInt.lit .i64 0) := by
    simp only [rationalReverseCore, hra, hrb, bind, Except.bind]
  exact hex.trans (hc.trans (by
    have h0 : (JInt.lit .i64 0).val = 0 := rfl
    simp only [h0, hav, hbv, hnv, Int.zero_sub, Int.sub_zero]))

end JuliaLean.Derived.Topic3.Group3


namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean JuliaLean.base.rational JuliaLean.base.float

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- The exact dyadic integer on the rational side of the finite comparison contract. -/
def rationalFiniteLeft {t : IntTy} (q : Rat t) (x : FV .f64) : Int :=
  q.num.val * ((2 ^ (-(decompose x).2.1.val).toNat : Nat) : Int)

/-- The exact dyadic integer on the normalized float side of that contract. -/
def rationalFiniteRight {t : IntTy} (q : Rat t) (x : FV .f64) : Int :=
  ((if (decompose x).2.2.val < 0 then -(decompose x).1.val else (decompose x).1.val) *
    q.den.val) * ((2 ^ (decompose x).2.1.val.toNat : Nat) : Int)

/-- The dyadic products are precisely the two cross-products of the exact float fraction. -/
theorem rationalFiniteValueProducts {t : IntTy} (q : Rat t) (x : FV .f64)
    (hf : x.isfinite = true) :
    rationalFiniteLeft q x = q.num.val * (x.toRat.2 : Int) ∧
    rationalFiniteRight q x = x.toRat.1 * q.den.val := by
  have hd := rationalFloatExactDyadic x hf
  dsimp only at hd
  rw [hd]
  by_cases hp : 0 ≤ (decompose x).2.1.val
  · have hz : (-(decompose x).2.1.val).toNat = 0 := by omega
    simp only [rationalFiniteLeft, rationalFiniteRight, hp, ite_true, hz, Nat.pow_zero,
      Int.natCast_one, Int.mul_one]
    exact ⟨trivial, by rw [Int.mul_assoc, Int.mul_comm q.den.val, ← Int.mul_assoc]⟩
  · have hz : (decompose x).2.1.val.toNat = 0 := by omega
    simp only [rationalFiniteLeft, rationalFiniteRight, hp, ite_false, hz, Nat.pow_zero,
      Int.natCast_one, Int.mul_one]
    exact ⟨trivial, trivial⟩

end JuliaLean.Derived.Topic3.Group3


namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean JuliaLean.base.rational

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem rationalExceptOkBind {A B : Type} (a : A) (f : A → Jl B) :
    ((Except.ok a : Jl A) >>= f) = f a := rfl

theorem rationalExceptPure {A : Type} (a : A) : (pure a : Jl A) = Except.ok a := rfl

/-- Execute the normalization branches before an arbitrary continuation. -/
def rationalNormalizeApply {N D R : Type} (negative : D → Jl Bool)
    (negN : N → Jl N) (negD : D → Jl D) (n : N) (d : D)
    (continuation : N → D → Jl R) : Jl R := do
  if ← negative d then
    let n ← negN n
    let d ← negD d
    continuation n d
  else continuation n d

theorem rationalNormalizeApplyFrom {N D R : Type} (negative : D → Jl Bool)
    (negN : N → Jl N) (negD : D → Jl D) (n n' : N) (d d' : D)
    (continuation : N → D → Jl R)
    (h : (do
      if ← negative d then
        let n ← negN n
        let d ← negD d
        pure (n, d)
      else pure (n, d)) = (.ok (n', d') : Jl (N × D))) :
    rationalNormalizeApply negative negN negD n d continuation = continuation n' d' := by
  unfold rationalNormalizeApply
  cases ht : negative d with
  | error e => simp only [ht, Bind.bind, Except.bind] at h; cases h
  | ok flag =>
    cases flag
    · simp only [ht, Bind.bind, Except.bind, Bool.false_eq_true, ite_false,
        Pure.pure, Except.pure] at h ⊢
      have hp := Except.ok.inj h
      have hn := congrArg Prod.fst hp
      have hd := congrArg Prod.snd hp
      cases hn
      cases hd
      rfl
    · simp only [ht, Bind.bind, Except.bind, ite_true] at h ⊢
      cases hn : negN n with
      | error e => simp only [hn, Except.bind] at h; cases h
      | ok nn =>
        cases hd : negD d with
        | error e => simp only [hn, hd, Except.bind] at h; cases h
        | ok dd =>
          simp only [hn, hd, Except.bind, Pure.pure, Except.pure] at h ⊢
          have hp := Except.ok.inj h
          have hn' := congrArg Prod.fst hp
          have hd' := congrArg Prod.snd hp
          cases hn'
          cases hd'
          rfl

/-- The source comparison prefix factors through successful decomposition and normalization calls. -/
theorem rationalRelationPrefix
    {X Y NX DX NY DY C E R : Type}
    (mode : Bool) (nanZero nanOne nanMinusOne relationFalse : R)
    (isnanX : X → Jl Bool) (isnanY : Y → Jl Bool)
    (decomposeX : X → Jl (NX × E × DX)) (decomposeY : Y → Jl (NY × E × DY))
    (negativeDX : DX → Jl Bool) (negativeDY : DY → Jl Bool)
    (negNX : NX → Jl NX) (negDX : DX → Jl DX)
    (negNY : NY → Jl NY) (negDY : DY → Jl DY)
    (widemulXY : NX → DY → Jl C) (widemulYX : NY → DX → Jl C)
    (sign : C → Jl C) (digits : C → JInt .i64 → Jl E)
    (promotePair : C → C → Jl (C × C))
    (different : C → C → Bool) (zero : C → Bool) (add : E → E → E)
    (same : E → E → Bool) (greater : E → E → Bool) (subtract : E → E → E)
    (shift : C → E → C) (positive : C → Bool)
    (relC : C → C → R) (relE : E → E → R) (relNumerators : NX → NY → R)
    (x : X) (y : Y) (xn xn' : NX) (xd xd' : DX) (yn yn' : NY) (yd yd' : DY)
    (xp yp : E)
    (hnx : isnanX x = .ok false) (hny : isnanY y = .ok false)
    (hdx : decomposeX x = .ok (xn, xp, xd))
    (hdy : decomposeY y = .ok (yn, yp, yd))
    (hxn : (do
      if ← negativeDX xd then
        let n ← negNX xn
        let d ← negDX xd
        pure (n, d)
      else pure (xn, xd)) = (.ok (xn', xd') : Jl (NX × DX)))
    (hyn : (do
      if ← negativeDY yd then
        let n ← negNY yn
        let d ← negDY yd
        pure (n, d)
      else pure (yn, yd)) = (.ok (yn', yd') : Jl (NY × DY))) :
    rationalFloatRelationSource mode nanZero nanOne nanMinusOne relationFalse
      isnanX isnanY decomposeX decomposeY negativeDX negativeDY negNX negDX negNY negDY
      widemulXY widemulYX sign sign
      (fun a b => .ok (different a b)) (fun a => .ok (zero a))
      (fun a b => .ok (relC a b)) (fun a b => .ok (relNumerators a b))
      digits digits (fun a b => .ok (add a b)) (fun a b => .ok (add a b))
      (fun a b => .ok (same a b)) (fun a b => promotePair a b)
      (fun a b => .ok (greater a b))
      (fun a b => .ok (subtract a b)) (fun a b => .ok (subtract a b))
      (fun a b => .ok (shift a b)) (fun a b => .ok (shift a b))
      (fun a b => .ok (relC a b)) (fun a => .ok (positive a))
      (fun a b => .ok (relE a b)) (fun a b => .ok (relE a b)) x y =
    (do
      let a ← widemulXY xn' yd'
      let b ← widemulYX yn' xd'
      rationalCoreProgram sign (fun c => digits c (JInt.lit .i64 2)) promotePair
        different zero add same greater subtract shift positive
        relC relE (.ok (relNumerators xn' yn')) a b xp yp) := by
  let body (nn : NX) (dd : DX) (ny : NY) (dy : DY) : Jl R := do
    let a ← widemulXY nn dy
    let b ← widemulYX ny dd
    rationalCoreProgram sign (fun c => digits c (JInt.lit .i64 2)) promotePair
      different zero add same greater subtract shift positive
      relC relE (.ok (relNumerators nn ny)) a b xp yp
  have hf : rationalFloatRelationSource mode nanZero nanOne nanMinusOne relationFalse
      isnanX isnanY decomposeX decomposeY negativeDX negativeDY negNX negDX negNY negDY
      widemulXY widemulYX sign sign
      (fun a b => .ok (different a b)) (fun a => .ok (zero a))
      (fun a b => .ok (relC a b)) (fun a b => .ok (relNumerators a b))
      digits digits (fun a b => .ok (add a b)) (fun a b => .ok (add a b))
      (fun a b => .ok (same a b)) (fun a b => promotePair a b)
      (fun a b => .ok (greater a b))
      (fun a b => .ok (subtract a b)) (fun a b => .ok (subtract a b))
      (fun a b => .ok (shift a b)) (fun a b => .ok (shift a b))
      (fun a b => .ok (relC a b)) (fun a => .ok (positive a))
      (fun a b => .ok (relE a b)) (fun a b => .ok (relE a b)) x y =
      rationalNormalizeApply negativeDX negNX negDX xn xd (fun nn dd =>
        rationalNormalizeApply negativeDY negNY negDY yn yd (body nn dd)) := by
    simp only [rationalFloatRelationSource, hnx, hny, hdx, hdy,
      rationalExceptOkBind, rationalExceptPure, Bool.false_eq_true, ite_false,
      rationalNormalizeApply, body, rationalCoreProgram]
  rw [hf]
  rw [rationalNormalizeApplyFrom negativeDX negNX negDX xn xn' xd xd' _ hxn]
  rw [rationalNormalizeApplyFrom negativeDY negNY negDY yn yn' yd yd' _ hyn]

end JuliaLean.Derived.Topic3.Group3


namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean JuliaLean.base.rational JuliaLean.base.float

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Positive rational denominators bypass the denominator-negation branch. -/
theorem rationalPositiveDenominatorTest {t : IntTy} (q : Rat t) (hd : 0 < q.den.val) :
    JuliaLean.base.int.lt q.den (JInt.lit .i64 0) = false := by
  rw [JuliaLean.Proofs.base.int.lt_eq]
  change decide (q.den.val < 0) = false
  simp only [show ¬ q.den.val < 0 by omega, decide_false]

theorem rationalPositiveNormalization {t : IntTy} (q : Rat t) (hd : 0 < q.den.val) :
    (do
      if ← (Except.ok (JuliaLean.base.int.lt q.den (JInt.lit .i64 0)) : Jl Bool) then
        let n ← (jintOps t).neg q.num
        let d ← (jintOps t).neg q.den
        pure (n, d)
      else pure (q.num, q.den)) = (.ok (q.num, q.den) : Jl (JInt t × JInt t)) := by
  simp only [rationalPositiveDenominatorTest q hd, rationalExceptOkBind, rationalExceptPure,
    Bool.false_eq_true, ite_false]

theorem rationalFloatNormalization (x : FV .f64) :
    (do
      if ← (Except.ok (JuliaLean.base.int.lt (decompose x).2.2 (JInt.lit .i64 0)) : Jl Bool) then
        let n ← (jintOps .i64).neg (decompose x).1
        let d ← (jintOps .i64).neg (decompose x).2.2
        pure (n, d)
      else pure ((decompose x).1, (decompose x).2.2)) =
        (.ok ((rationalFloatNormalizedPair x).1, (rationalFloatNormalizedPair x).2) :
          Jl (JInt .i64 × JInt .i64)) := by
  cases hs : JuliaLean.base.int.lt (decompose x).2.2 (JInt.lit .i64 0) <;>
    simp only [rationalExceptOkBind, rationalExceptPure, hs, Bool.false_eq_true,
      ite_true, ite_false, jintOps, IntTy.signed, rationalFloatNormalizedPair]

/-- The public cmpRatFloatSource program reduces to its shared exact comparison core. -/
theorem rationalCmpForwardReduction {t : IntTy} (ht : ¬ rationalFloatUsesBigInt t)
    (q : Rat t) (x : FV .f64)
    (hd : 0 < q.den.val) (hn : isnan_IEEEFloat x = false) :
    cmpRatFloatSource q x = rationalForwardCore (@cmpBitIntegers) q x := by
  have h := rationalRelationPrefix true (JInt.lit .i64 0) (JInt.lit .i64 1) (JInt.lit .i64 (-1)) (JInt.lit .i64 0)
      (fun _ : Rat t => .ok false) (fun y => .ok (isnan_IEEEFloat y))
      (fun a => .ok (decomposeSource a)) (fun y => .ok (decompose y))
      (fun d => .ok (JuliaLean.base.int.lt d (JInt.lit .i64 0)))
      (fun d => .ok (JuliaLean.base.int.lt d (JInt.lit .i64 0)))
      (jintOps t).neg (jintOps t).neg (jintOps .i64).neg (jintOps .i64).neg
      widemulBitIntI64 widemulI64BitInt
      signBitInteger ndigits0zBitInteger promoteSamePair
      (fun a b => !JuliaLean.base.int.eq a b)
      (fun a => JuliaLean.base.int.eq a (JInt.lit .i64 0))
      JuliaLean.base.int.add JuliaLean.base.int.eq
      (fun a b => JuliaLean.base.int.lt b a) JuliaLean.base.int.sub
      JuliaLean.base.int.shl_Int (fun a => JuliaLean.base.int.lt (JInt.lit .i64 0) a)
      cmpBitIntegers cmpBitIntegers cmpBitIntegers
      q x q.num q.num q.den q.den
      (decompose x).1 (rationalFloatNormalizedPair x).1
      (decompose x).2.2 (rationalFloatNormalizedPair x).2
      (JInt.lit .i64 0) (decompose x).2.1
      rfl (congrArg Except.ok hn) rfl rfl
      (rationalPositiveNormalization q hd) (rationalFloatNormalization x)
  simpa only [cmpRatFloatSource, if_neg ht, cmpRationalAbstractFloatSource,
    rationalForwardCore, rationalNativeCore] using h

/-- The public cmpFloatRatSource program reduces to its shared exact comparison core. -/
theorem rationalCmpReverseReduction {t : IntTy} (ht : ¬ rationalFloatUsesBigInt t)
    (q : Rat t) (x : FV .f64)
    (hd : 0 < q.den.val) (hn : isnan_IEEEFloat x = false) :
    cmpFloatRatSource x q = rationalReverseCore (@cmpBitIntegers) x q := by
  have h := rationalRelationPrefix true (JInt.lit .i64 0) (JInt.lit .i64 1) (JInt.lit .i64 (-1)) (JInt.lit .i64 0)
      (fun y => .ok (isnan_IEEEFloat y)) (fun _ : Rat t => .ok false)
      (fun y => .ok (decompose y)) (fun a => .ok (decomposeSource a))
      (fun d => .ok (JuliaLean.base.int.lt d (JInt.lit .i64 0)))
      (fun d => .ok (JuliaLean.base.int.lt d (JInt.lit .i64 0)))
      (jintOps .i64).neg (jintOps .i64).neg (jintOps t).neg (jintOps t).neg
      widemulI64BitInt widemulBitIntI64
      signBitInteger ndigits0zBitInteger promoteSamePair
      (fun a b => !JuliaLean.base.int.eq a b)
      (fun a => JuliaLean.base.int.eq a (JInt.lit .i64 0))
      JuliaLean.base.int.add JuliaLean.base.int.eq
      (fun a b => JuliaLean.base.int.lt b a) JuliaLean.base.int.sub
      JuliaLean.base.int.shl_Int (fun a => JuliaLean.base.int.lt (JInt.lit .i64 0) a)
      cmpBitIntegers cmpBitIntegers cmpBitIntegers
      x q (decompose x).1 (rationalFloatNormalizedPair x).1
      (decompose x).2.2 (rationalFloatNormalizedPair x).2
      q.num q.num q.den q.den
      (decompose x).2.1 (JInt.lit .i64 0)
      (congrArg Except.ok hn) rfl rfl rfl
      (rationalFloatNormalization x) (rationalPositiveNormalization q hd)
  simpa only [cmpFloatRatSource, if_neg ht, cmpAbstractFloatRationalSource,
    rationalReverseCore, rationalNativeCore] using h

/-- The public ltRatFloatSource program reduces to its shared exact comparison core. -/
theorem rationalLtForwardReduction {t : IntTy} (ht : ¬ rationalFloatUsesBigInt t)
    (q : Rat t) (x : FV .f64)
    (hd : 0 < q.den.val) (hn : isnan_IEEEFloat x = false) :
    ltRatFloatSource q x = rationalForwardCore (@JuliaLean.base.int.lt) q x := by
  have h := rationalRelationPrefix false (false) (false) (false) (false)
      (fun _ : Rat t => .ok false) (fun y => .ok (isnan_IEEEFloat y))
      (fun a => .ok (decomposeSource a)) (fun y => .ok (decompose y))
      (fun d => .ok (JuliaLean.base.int.lt d (JInt.lit .i64 0)))
      (fun d => .ok (JuliaLean.base.int.lt d (JInt.lit .i64 0)))
      (jintOps t).neg (jintOps t).neg (jintOps .i64).neg (jintOps .i64).neg
      widemulBitIntI64 widemulI64BitInt
      signBitInteger ndigits0zBitInteger promoteSamePair
      (fun a b => !JuliaLean.base.int.eq a b)
      (fun a => JuliaLean.base.int.eq a (JInt.lit .i64 0))
      JuliaLean.base.int.add JuliaLean.base.int.eq
      (fun a b => JuliaLean.base.int.lt b a) JuliaLean.base.int.sub
      JuliaLean.base.int.shl_Int (fun a => JuliaLean.base.int.lt (JInt.lit .i64 0) a)
      JuliaLean.base.int.lt JuliaLean.base.int.lt JuliaLean.base.int.lt
      q x q.num q.num q.den q.den
      (decompose x).1 (rationalFloatNormalizedPair x).1
      (decompose x).2.2 (rationalFloatNormalizedPair x).2
      (JInt.lit .i64 0) (decompose x).2.1
      rfl (congrArg Except.ok hn) rfl rfl
      (rationalPositiveNormalization q hd) (rationalFloatNormalization x)
  simpa only [ltRatFloatSource, if_neg ht, ltRationalAbstractFloatSource,
    rationalForwardCore, rationalNativeCore] using h

/-- The public ltFloatRatSource program reduces to its shared exact comparison core. -/
theorem rationalLtReverseReduction {t : IntTy} (ht : ¬ rationalFloatUsesBigInt t)
    (q : Rat t) (x : FV .f64)
    (hd : 0 < q.den.val) (hn : isnan_IEEEFloat x = false) :
    ltFloatRatSource x q = rationalReverseCore (@JuliaLean.base.int.lt) x q := by
  have h := rationalRelationPrefix false (false) (false) (false) (false)
      (fun y => .ok (isnan_IEEEFloat y)) (fun _ : Rat t => .ok false)
      (fun y => .ok (decompose y)) (fun a => .ok (decomposeSource a))
      (fun d => .ok (JuliaLean.base.int.lt d (JInt.lit .i64 0)))
      (fun d => .ok (JuliaLean.base.int.lt d (JInt.lit .i64 0)))
      (jintOps .i64).neg (jintOps .i64).neg (jintOps t).neg (jintOps t).neg
      widemulI64BitInt widemulBitIntI64
      signBitInteger ndigits0zBitInteger promoteSamePair
      (fun a b => !JuliaLean.base.int.eq a b)
      (fun a => JuliaLean.base.int.eq a (JInt.lit .i64 0))
      JuliaLean.base.int.add JuliaLean.base.int.eq
      (fun a b => JuliaLean.base.int.lt b a) JuliaLean.base.int.sub
      JuliaLean.base.int.shl_Int (fun a => JuliaLean.base.int.lt (JInt.lit .i64 0) a)
      JuliaLean.base.int.lt JuliaLean.base.int.lt JuliaLean.base.int.lt
      x q (decompose x).1 (rationalFloatNormalizedPair x).1
      (decompose x).2.2 (rationalFloatNormalizedPair x).2
      q.num q.num q.den q.den
      (decompose x).2.1 (JInt.lit .i64 0)
      (congrArg Except.ok hn) rfl rfl rfl
      (rationalFloatNormalization x) (rationalPositiveNormalization q hd)
  simpa only [ltFloatRatSource, if_neg ht, ltAbstractFloatRationalSource,
    rationalReverseCore, rationalNativeCore] using h

/-- The public leRatFloatSource program reduces to its shared exact comparison core. -/
theorem rationalLeForwardReduction {t : IntTy} (ht : ¬ rationalFloatUsesBigInt t)
    (q : Rat t) (x : FV .f64)
    (hd : 0 < q.den.val) (hn : isnan_IEEEFloat x = false) :
    leRatFloatSource q x = rationalForwardCore (@JuliaLean.base.int.le) q x := by
  have h := rationalRelationPrefix false (false) (false) (false) (false)
      (fun _ : Rat t => .ok false) (fun y => .ok (isnan_IEEEFloat y))
      (fun a => .ok (decomposeSource a)) (fun y => .ok (decompose y))
      (fun d => .ok (JuliaLean.base.int.lt d (JInt.lit .i64 0)))
      (fun d => .ok (JuliaLean.base.int.lt d (JInt.lit .i64 0)))
      (jintOps t).neg (jintOps t).neg (jintOps .i64).neg (jintOps .i64).neg
      widemulBitIntI64 widemulI64BitInt
      signBitInteger ndigits0zBitInteger promoteSamePair
      (fun a b => !JuliaLean.base.int.eq a b)
      (fun a => JuliaLean.base.int.eq a (JInt.lit .i64 0))
      JuliaLean.base.int.add JuliaLean.base.int.eq
      (fun a b => JuliaLean.base.int.lt b a) JuliaLean.base.int.sub
      JuliaLean.base.int.shl_Int (fun a => JuliaLean.base.int.lt (JInt.lit .i64 0) a)
      JuliaLean.base.int.le JuliaLean.base.int.le JuliaLean.base.int.le
      q x q.num q.num q.den q.den
      (decompose x).1 (rationalFloatNormalizedPair x).1
      (decompose x).2.2 (rationalFloatNormalizedPair x).2
      (JInt.lit .i64 0) (decompose x).2.1
      rfl (congrArg Except.ok hn) rfl rfl
      (rationalPositiveNormalization q hd) (rationalFloatNormalization x)
  simpa only [leRatFloatSource, if_neg ht, leRationalAbstractFloatSource,
    rationalForwardCore, rationalNativeCore] using h

/-- The public leFloatRatSource program reduces to its shared exact comparison core. -/
theorem rationalLeReverseReduction {t : IntTy} (ht : ¬ rationalFloatUsesBigInt t)
    (q : Rat t) (x : FV .f64)
    (hd : 0 < q.den.val) (hn : isnan_IEEEFloat x = false) :
    leFloatRatSource x q = rationalReverseCore (@JuliaLean.base.int.le) x q := by
  have h := rationalRelationPrefix false (false) (false) (false) (false)
      (fun y => .ok (isnan_IEEEFloat y)) (fun _ : Rat t => .ok false)
      (fun y => .ok (decompose y)) (fun a => .ok (decomposeSource a))
      (fun d => .ok (JuliaLean.base.int.lt d (JInt.lit .i64 0)))
      (fun d => .ok (JuliaLean.base.int.lt d (JInt.lit .i64 0)))
      (jintOps .i64).neg (jintOps .i64).neg (jintOps t).neg (jintOps t).neg
      widemulI64BitInt widemulBitIntI64
      signBitInteger ndigits0zBitInteger promoteSamePair
      (fun a b => !JuliaLean.base.int.eq a b)
      (fun a => JuliaLean.base.int.eq a (JInt.lit .i64 0))
      JuliaLean.base.int.add JuliaLean.base.int.eq
      (fun a b => JuliaLean.base.int.lt b a) JuliaLean.base.int.sub
      JuliaLean.base.int.shl_Int (fun a => JuliaLean.base.int.lt (JInt.lit .i64 0) a)
      JuliaLean.base.int.le JuliaLean.base.int.le JuliaLean.base.int.le
      x q (decompose x).1 (rationalFloatNormalizedPair x).1
      (decompose x).2.2 (rationalFloatNormalizedPair x).2
      q.num q.num q.den q.den
      (decompose x).2.1 (JInt.lit .i64 0)
      (congrArg Except.ok hn) rfl rfl rfl
      (rationalFloatNormalization x) (rationalPositiveNormalization q hd)
  simpa only [leFloatRatSource, if_neg ht, leAbstractFloatRationalSource,
    rationalReverseCore, rationalNativeCore] using h

end JuliaLean.Derived.Topic3.Group3


namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean JuliaLean.base.rational JuliaLean.base.float

set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

theorem rationalLtNaN {t : IntTy} (q : Rat t) (x : FV .f64)
    (hx : isnan_IEEEFloat x = true) :
    ltRatFloatSource q x = .ok (false) := by
  unfold ltRatFloatSource
  split
  · simp [hx]
  · change (if isnan_IEEEFloat x then (Except.ok false : Jl Bool) else _) = _
    exact if_pos hx

theorem rationalLtReverseNaN {t : IntTy} (q : Rat t) (x : FV .f64)
    (hx : isnan_IEEEFloat x = true) :
    ltFloatRatSource x q = .ok (false) := by
  unfold ltFloatRatSource
  split
  · simp [hx]
  · change (if isnan_IEEEFloat x then (Except.ok false : Jl Bool) else _) = _
    exact if_pos hx

theorem rationalLeNaN {t : IntTy} (q : Rat t) (x : FV .f64)
    (hx : isnan_IEEEFloat x = true) :
    leRatFloatSource q x = .ok (false) := by
  unfold leRatFloatSource
  split
  · simp [hx]
  · change (if isnan_IEEEFloat x then (Except.ok false : Jl Bool) else _) = _
    exact if_pos hx

theorem rationalLeReverseNaN {t : IntTy} (q : Rat t) (x : FV .f64)
    (hx : isnan_IEEEFloat x = true) :
    leFloatRatSource x q = .ok (false) := by
  unfold leFloatRatSource
  split
  · simp [hx]
  · change (if isnan_IEEEFloat x then (Except.ok false : Jl Bool) else _) = _
    exact if_pos hx

theorem rationalCmpNaN {t : IntTy} (q : Rat t) (x : FV .f64)
    (hx : isnan_IEEEFloat x = true) :
    cmpRatFloatSource q x = .ok (JInt.lit .i64 (-1)) := by
  unfold cmpRatFloatSource
  split
  · simp [hx]
  · change (if isnan_IEEEFloat x then (Except.ok (JInt.lit .i64 (-1)) : Jl (JInt .i64)) else _) = _
    exact if_pos hx

theorem rationalCmpReverseNaN {t : IntTy} (q : Rat t) (x : FV .f64)
    (hx : isnan_IEEEFloat x = true) :
    cmpFloatRatSource x q = .ok (JInt.lit .i64 1) := by
  unfold cmpFloatRatSource
  split
  · simp [hx]
  · change (if isnan_IEEEFloat x then (Except.ok (JInt.lit .i64 1) : Jl (JInt .i64)) else _) = _
    exact if_pos hx

/-- NaN exits before decomposition, widening, or any integer arithmetic. -/
theorem rationalFloatNaNResults {t : IntTy} (q : Rat t) (x : FV .f64)
    (hx : isnan_IEEEFloat x = true) :
    ltRatFloatSource q x = .ok false ∧ ltFloatRatSource x q = .ok false ∧
    leRatFloatSource q x = .ok false ∧ leFloatRatSource x q = .ok false ∧
    cmpRatFloatSource q x = .ok (JInt.lit .i64 (-1)) ∧
    cmpFloatRatSource x q = .ok (JInt.lit .i64 1) :=
  ⟨rationalLtNaN q x hx, rationalLtReverseNaN q x hx,
    rationalLeNaN q x hx, rationalLeReverseNaN q x hx,
    rationalCmpNaN q x hx, rationalCmpReverseNaN q x hx⟩

/-- The bounded model has no widening operation for signed 128-bit integers. -/
theorem rationalWide128Unavailable (x : JInt .i128) (y : JInt .i64) :
    widemulBitIntI64 x y = .error (.methodError "widen") := by
  rfl

theorem rationalWide128ReverseUnavailable (x : JInt .i64) (y : JInt .i128) :
    widemulI64BitInt x y = .error (.methodError "widen") := by
  rfl

/-- Zero products still take the numerator comparison branch. -/
theorem rationalZero128ComparisonModel :
    cmpRatFloatSource
      (⟨JInt.lit .i128 0, JInt.lit .i128 1⟩ : Rat .i128)
      (zero_float .f64) = .ok (JInt.lit .i64 0) := by
  rfl

end JuliaLean.Derived.Topic3.Group3


namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean JuliaLean.base.rational JuliaLean.base.float
open JuliaLean.Proofs.base.int

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem rationalCmpRatFloatFiniteSupported {t : IntTy}
    (ht : t ≠ .i128 ∧ t ≠ .u128) (q : Rat t) (x : FV .f64)
    (hq : 0 < q.den.val) (hn : isnan_IEEEFloat x = false) (hi : isinf_IEEEFloat x = false) :
    cmpRatFloatSource q x =
      .ok (JInt.lit .i64 (intCmp (rationalFiniteLeft q x) (rationalFiniteRight q x))) := by
  have hc := rationalForwardCoreCorrect ht (JInt.lit .i64) (@cmpBitIntegers)
    (fun a b => rationalCmpInteger a b) q x hq (rationalFloatFinite x hn hi)
  exact (rationalCmpForwardReduction (fun hw => hw.elim ht.1 ht.2) q x hq hn).trans hc

theorem rationalCmpFloatRatFiniteSupported {t : IntTy}
    (ht : t ≠ .i128 ∧ t ≠ .u128) (q : Rat t) (x : FV .f64)
    (hq : 0 < q.den.val) (hn : isnan_IEEEFloat x = false) (hi : isinf_IEEEFloat x = false) :
    cmpFloatRatSource x q =
      .ok (JInt.lit .i64 (intCmp (rationalFiniteRight q x) (rationalFiniteLeft q x))) := by
  have hc := rationalReverseCoreCorrect ht (JInt.lit .i64) (@cmpBitIntegers)
    (fun a b => rationalCmpInteger a b) x q hq (rationalFloatFinite x hn hi)
  exact (rationalCmpReverseReduction (fun hw => hw.elim ht.1 ht.2) q x hq hn).trans hc

theorem rationalLtRatFloatFiniteSupported {t : IntTy}
    (ht : t ≠ .i128 ∧ t ≠ .u128) (q : Rat t) (x : FV .f64)
    (hq : 0 < q.den.val) (hn : isnan_IEEEFloat x = false) (hi : isinf_IEEEFloat x = false) :
    ltRatFloatSource q x = .ok (decide (rationalFiniteLeft q x < rationalFiniteRight q x)) := by
  have hrel {s u : IntTy} (a : JInt s) (b : JInt u) :
      JuliaLean.base.int.lt a b = decide (intCmp a.val b.val < 0) := by
    exact rationalNativeLtRelation a b
  have hc := rationalForwardCoreCorrect ht (fun c => decide (c < 0)) (@JuliaLean.base.int.lt)
    hrel q x hq (rationalFloatFinite x hn hi)
  exact (rationalLtForwardReduction (fun hw => hw.elim ht.1 ht.2) q x hq hn).trans (hc.trans
    (congrArg Except.ok (rationalDecideCmpLt (rationalFiniteLeft q x) (rationalFiniteRight q x))))

theorem rationalLtFloatRatFiniteSupported {t : IntTy}
    (ht : t ≠ .i128 ∧ t ≠ .u128) (q : Rat t) (x : FV .f64)
    (hq : 0 < q.den.val) (hn : isnan_IEEEFloat x = false) (hi : isinf_IEEEFloat x = false) :
    ltFloatRatSource x q = .ok (decide (rationalFiniteRight q x < rationalFiniteLeft q x)) := by
  have hrel {s u : IntTy} (a : JInt s) (b : JInt u) :
      JuliaLean.base.int.lt a b = decide (intCmp a.val b.val < 0) := by
    exact rationalNativeLtRelation a b
  have hc := rationalReverseCoreCorrect ht (fun c => decide (c < 0)) (@JuliaLean.base.int.lt)
    hrel x q hq (rationalFloatFinite x hn hi)
  exact (rationalLtReverseReduction (fun hw => hw.elim ht.1 ht.2) q x hq hn).trans (hc.trans
    (congrArg Except.ok (rationalDecideCmpLt (rationalFiniteRight q x) (rationalFiniteLeft q x))))

theorem rationalLeRatFloatFiniteSupported {t : IntTy}
    (ht : t ≠ .i128 ∧ t ≠ .u128) (q : Rat t) (x : FV .f64)
    (hq : 0 < q.den.val) (hn : isnan_IEEEFloat x = false) (hi : isinf_IEEEFloat x = false) :
    leRatFloatSource q x = .ok (decide (rationalFiniteLeft q x ≤ rationalFiniteRight q x)) := by
  have hrel {s u : IntTy} (a : JInt s) (b : JInt u) :
      JuliaLean.base.int.le a b = decide (intCmp a.val b.val ≤ 0) := by
    exact rationalNativeLeRelation a b
  have hc := rationalForwardCoreCorrect ht (fun c => decide (c ≤ 0)) (@JuliaLean.base.int.le)
    hrel q x hq (rationalFloatFinite x hn hi)
  exact (rationalLeForwardReduction (fun hw => hw.elim ht.1 ht.2) q x hq hn).trans (hc.trans
    (congrArg Except.ok (rationalDecideCmpLe (rationalFiniteLeft q x) (rationalFiniteRight q x))))

theorem rationalLeFloatRatFiniteSupported {t : IntTy}
    (ht : t ≠ .i128 ∧ t ≠ .u128) (q : Rat t) (x : FV .f64)
    (hq : 0 < q.den.val) (hn : isnan_IEEEFloat x = false) (hi : isinf_IEEEFloat x = false) :
    leFloatRatSource x q = .ok (decide (rationalFiniteRight q x ≤ rationalFiniteLeft q x)) := by
  have hrel {s u : IntTy} (a : JInt s) (b : JInt u) :
      JuliaLean.base.int.le a b = decide (intCmp a.val b.val ≤ 0) := by
    exact rationalNativeLeRelation a b
  have hc := rationalReverseCoreCorrect ht (fun c => decide (c ≤ 0)) (@JuliaLean.base.int.le)
    hrel x q hq (rationalFloatFinite x hn hi)
  exact (rationalLeReverseReduction (fun hw => hw.elim ht.1 ht.2) q x hq hn).trans (hc.trans
    (congrArg Except.ok (rationalDecideCmpLe (rationalFiniteRight q x) (rationalFiniteLeft q x))))

/-- All six finite comparison conclusions hold for every supported native component width. -/
theorem rationalFloatFiniteComparisonsSupported {t : IntTy}
    (ht : t ≠ .i128 ∧ t ≠ .u128) (q : Rat t) (x : FV .f64)
    (hq : 0 < q.den.val) (hn : isnan_IEEEFloat x = false) (hi : isinf_IEEEFloat x = false) :
    let lhs := rationalFiniteLeft q x
    let rhs := rationalFiniteRight q x
    cmpRatFloatSource q x = .ok (JInt.lit .i64 (intCmp lhs rhs)) ∧
    cmpFloatRatSource x q = .ok (JInt.lit .i64 (intCmp rhs lhs)) ∧
    ltRatFloatSource q x = .ok (decide (lhs < rhs)) ∧
    ltFloatRatSource x q = .ok (decide (rhs < lhs)) ∧
    leRatFloatSource q x = .ok (decide (lhs ≤ rhs)) ∧
    leFloatRatSource x q = .ok (decide (rhs ≤ lhs)) :=
  ⟨rationalCmpRatFloatFiniteSupported ht q x hq hn hi,
    rationalCmpFloatRatFiniteSupported ht q x hq hn hi,
    rationalLtRatFloatFiniteSupported ht q x hq hn hi,
    rationalLtFloatRatFiniteSupported ht q x hq hn hi,
    rationalLeRatFloatFiniteSupported ht q x hq hn hi,
    rationalLeFloatRatFiniteSupported ht q x hq hn hi⟩

/-- The complete comparison behavior restricted to widths with an implemented widening step. -/
theorem rationalFloatComparisonsSupported {t : IntTy}
    (ht : t ≠ .i128 ∧ t ≠ .u128) (q : Rat t) (x : FV .f64) (hq : 0 < q.den.val) :
    (isnan_IEEEFloat x = true →
      ltRatFloatSource q x = .ok false ∧ ltFloatRatSource x q = .ok false ∧
      leRatFloatSource q x = .ok false ∧ leFloatRatSource x q = .ok false ∧
      cmpRatFloatSource q x = .ok (JInt.lit .i64 (-1)) ∧
      cmpFloatRatSource x q = .ok (JInt.lit .i64 1)) ∧
    (isnan_IEEEFloat x = false → isinf_IEEEFloat x = false →
      let lhs := rationalFiniteLeft q x
      let rhs := rationalFiniteRight q x
      cmpRatFloatSource q x = .ok (JInt.lit .i64 (intCmp lhs rhs)) ∧
      cmpFloatRatSource x q = .ok (JInt.lit .i64 (intCmp rhs lhs)) ∧
      ltRatFloatSource q x = .ok (decide (lhs < rhs)) ∧
      ltFloatRatSource x q = .ok (decide (rhs < lhs)) ∧
      leRatFloatSource q x = .ok (decide (lhs ≤ rhs)) ∧
      leFloatRatSource x q = .ok (decide (rhs ≤ lhs))) :=
  ⟨rationalFloatNaNResults q x, rationalFloatFiniteComparisonsSupported ht q x hq⟩

end JuliaLean.Derived.Topic3.Group3


namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean JuliaLean.base.rational JuliaLean.base.float JuliaLean.base.int
open JuliaLean.Proofs.base.int

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- An infinite floating value cannot simultaneously take the NaN exit. -/
theorem rationalInfiniteNotNaN (x : FV .f64) (hi : isinf_IEEEFloat x = true) :
    isnan_IEEEFloat x = false := by
  rw [JuliaLean.Proofs.base.float.isinf_IEEEFloat_eq] at hi
  rw [JuliaLean.Proofs.base.float.isnan_IEEEFloat_eq]
  unfold JuliaLean.Promotion.Fl.isinf at hi
  unfold JuliaLean.Promotion.Fl.isnan
  simp only [Bool.and_eq_true, beq_iff_eq] at hi
  simp only [hi.1, hi.2, beq_self_eq_true, bne_self_eq_false, Bool.and_false]

/-- Infinity decomposition is the signed unit numerator with zero exponent and denominator. -/
theorem rationalInfiniteDecompose (x : FV .f64) (hi : isinf_IEEEFloat x = true) :
    (decompose x).1.val = (if x.signbit then -1 else 1) ∧
    (decompose x).2.1.val = 0 ∧ (decompose x).2.2.val = 0 := by
  rw [JuliaLean.Proofs.base.float.isinf_IEEEFloat_eq] at hi
  exact (JuliaLean.Proofs.base.float.decompose_spec .f64 x).2.1 hi

/-- Zero denominator leaves the infinity numerator unchanged during normalization. -/
theorem rationalInfiniteNormalizedPair (x : FV .f64) (hi : isinf_IEEEFloat x = true) :
    (rationalFloatNormalizedPair x).1.val = (if x.signbit then -1 else 1) ∧
    (rationalFloatNormalizedPair x).2.val = 0 := by
  have hd := rationalInfiniteDecompose x hi
  have h0 : (JInt.lit .i64 0).val = 0 := rfl
  simp only [rationalFloatNormalizedPair, lt_eq, h0, hd.2.2, Int.lt_irrefl,
    decide_false, Bool.false_eq_true, ite_false]
  exact ⟨hd.1, trivial⟩

theorem rationalInfinityCmpSign (d : Int) (hd : 0 < d) (negative : Bool) :
    intCmp 0 ((if negative then -1 else 1) * d) = (if negative then 1 else -1) := by
  cases negative <;> simp only [Bool.false_eq_true, ite_true, ite_false, Int.one_mul, Int.neg_one_mul]
  · simp only [intCmp, hd, ite_true]
  · simp only [intCmp, show ¬ 0 < -d by omega, show -d < 0 by omega, ite_false, ite_true]

theorem rationalInfinityCmpSignReverse (d : Int) (hd : 0 < d) (negative : Bool) :
    intCmp ((if negative then -1 else 1) * d) 0 = (if negative then -1 else 1) := by
  rw [rationalIntCmpSwap, rationalInfinityCmpSign d hd negative]
  cases negative <;> rfl

/-- The supported forward core orders every finite rational below positive infinity and above negative infinity. -/
theorem rationalForwardCoreInfinite {t : IntTy} {R : Type}
    (ht : t ≠ .i128 ∧ t ≠ .u128) (f : Int → R)
    (rel : {s u : IntTy} → JInt s → JInt u → R)
    (hrel : ∀ {s u} (a : JInt s) (b : JInt u), rel a b = f (intCmp a.val b.val))
    (q : Rat t) (x : FV .f64) (hq : 0 < q.den.val) (hi : isinf_IEEEFloat x = true) :
    rationalForwardCore rel q x = .ok (f (if x.signbit then 1 else -1)) := by
  obtain ⟨a, unusedA, hra, hav, _, _⟩ :=
    rationalWideExactValues ht q.num (rationalFloatNormalizedPair x).2
  obtain ⟨unusedB, b, _, _, hrb, hbv⟩ :=
    rationalWideExactValues ht q.den (rationalFloatNormalizedPair x).1
  have hn := rationalInfiniteNormalizedPair x hi
  have hp := (rationalInfiniteDecompose x hi).2.1
  rw [hn.2, Int.mul_zero] at hav
  have hda : rationalBinaryDigits a.val ≤ 127 := by rw [hav]; decide
  have hdb : rationalBinaryDigits b.val ≤ 127 := by
    rw [hbv, Int.mul_comm]
    exact rationalProductDigits ht q.den (rationalFloatNormalizedPair x).1
  have hbn : b.val ≠ 0 := by
    rw [hbv, hn.1]
    cases hs : x.signbit <;> simp only [hs, Bool.false_eq_true, ite_true, ite_false,
      Int.one_mul, Int.neg_one_mul] <;> omega
  have hzero : a.val = 0 → b.val = 0 →
      (.ok (rel q.num (rationalFloatNormalizedPair x).1) : Jl R) = .ok (f 0) := by
    intro _ hbz
    exact False.elim (hbn hbz)
  have hc := rationalNativeCoreCorrect f (@rel .i128 .i128) (@rel .i64 .i64)
    (.ok (rel q.num (rationalFloatNormalizedPair x).1))
    (fun a b => hrel a b) (fun a b => hrel a b) a b (JInt.lit .i64 0) (decompose x).2.1
    (by decide) (by rw [hp]; decide) hda hdb hzero
  have hex : rationalForwardCore rel q x =
      rationalNativeCore (@rel .i128 .i128) (@rel .i64 .i64)
        (.ok (rel q.num (rationalFloatNormalizedPair x).1))
        a b (JInt.lit .i64 0) (decompose x).2.1 := by
    simp only [rationalForwardCore, hra, hrb, bind, Except.bind]
  exact hex.trans (hc.trans (by
    have h0 : (JInt.lit .i64 0).val = 0 := rfl
    simp only [h0, hp, hav, hbv, hn.1, Int.sub_self, Int.toNat_zero, Nat.pow_zero,
      Int.natCast_one, Int.mul_one, rationalInfinityCmpSign q.den.val hq x.signbit]))

/-- The reversed supported core has the opposite exact infinity comparison. -/
theorem rationalReverseCoreInfinite {t : IntTy} {R : Type}
    (ht : t ≠ .i128 ∧ t ≠ .u128) (f : Int → R)
    (rel : {s u : IntTy} → JInt s → JInt u → R)
    (hrel : ∀ {s u} (a : JInt s) (b : JInt u), rel a b = f (intCmp a.val b.val))
    (x : FV .f64) (q : Rat t) (hq : 0 < q.den.val) (hi : isinf_IEEEFloat x = true) :
    rationalReverseCore rel x q = .ok (f (if x.signbit then -1 else 1)) := by
  obtain ⟨unusedA, a, _, _, hra, hav⟩ :=
    rationalWideExactValues ht q.den (rationalFloatNormalizedPair x).1
  obtain ⟨b, unusedB, hrb, hbv, _, _⟩ :=
    rationalWideExactValues ht q.num (rationalFloatNormalizedPair x).2
  have hn := rationalInfiniteNormalizedPair x hi
  have hp := (rationalInfiniteDecompose x hi).2.1
  rw [hn.2, Int.mul_zero] at hbv
  have hda : rationalBinaryDigits a.val ≤ 127 := by
    rw [hav, Int.mul_comm]
    exact rationalProductDigits ht q.den (rationalFloatNormalizedPair x).1
  have hdb : rationalBinaryDigits b.val ≤ 127 := by rw [hbv]; decide
  have han : a.val ≠ 0 := by
    rw [hav, hn.1]
    cases hs : x.signbit <;> simp only [hs, Bool.false_eq_true, ite_true, ite_false,
      Int.one_mul, Int.neg_one_mul] <;> omega
  have hzero : a.val = 0 → b.val = 0 →
      (.ok (rel (rationalFloatNormalizedPair x).1 q.num) : Jl R) = .ok (f 0) := by
    intro haz _
    exact False.elim (han haz)
  have hc := rationalNativeCoreCorrect f (@rel .i128 .i128) (@rel .i64 .i64)
    (.ok (rel (rationalFloatNormalizedPair x).1 q.num))
    (fun a b => hrel a b) (fun a b => hrel a b) a b (decompose x).2.1 (JInt.lit .i64 0)
    (by rw [hp]; decide) (by decide) hda hdb hzero
  have hex : rationalReverseCore rel x q =
      rationalNativeCore (@rel .i128 .i128) (@rel .i64 .i64)
        (.ok (rel (rationalFloatNormalizedPair x).1 q.num))
        a b (decompose x).2.1 (JInt.lit .i64 0) := by
    simp only [rationalReverseCore, hra, hrb, bind, Except.bind]
  exact hex.trans (hc.trans (by
    have h0 : (JInt.lit .i64 0).val = 0 := rfl
    simp only [h0, hp, hav, hbv, hn.1, Int.sub_self, Int.toNat_zero, Nat.pow_zero,
      Int.natCast_one, Int.mul_one, rationalInfinityCmpSignReverse q.den.val hq x.signbit]))

end JuliaLean.Derived.Topic3.Group3


namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean JuliaLean.base.rational JuliaLean.base.float
open JuliaLean.Proofs.base.int

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- All supported public comparisons have the expected strict order against either infinity. -/
theorem rationalFloatInfiniteComparisonsSupported {t : IntTy}
    (ht : t ≠ .i128 ∧ t ≠ .u128) (q : Rat t) (x : FV .f64)
    (hq : 0 < q.den.val) (hi : isinf_IEEEFloat x = true) :
    cmpRatFloatSource q x = .ok (JInt.lit .i64 (if x.signbit then 1 else -1)) ∧
    cmpFloatRatSource x q = .ok (JInt.lit .i64 (if x.signbit then -1 else 1)) ∧
    ltRatFloatSource q x = .ok (!x.signbit) ∧
    ltFloatRatSource x q = .ok x.signbit ∧
    leRatFloatSource q x = .ok (!x.signbit) ∧
    leFloatRatSource x q = .ok x.signbit := by
  have hn := rationalInfiniteNotNaN x hi
  have hnarrow : ¬ rationalFloatUsesBigInt t := fun hw => hw.elim ht.1 ht.2
  have hl {s u : IntTy} (a : JInt s) (b : JInt u) :
      JuliaLean.base.int.lt a b = decide (intCmp a.val b.val < 0) := by
    exact rationalNativeLtRelation a b
  have hle {s u : IntTy} (a : JInt s) (b : JInt u) :
      JuliaLean.base.int.le a b = decide (intCmp a.val b.val ≤ 0) := by
    exact rationalNativeLeRelation a b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (rationalCmpForwardReduction hnarrow q x hq hn).trans
      (rationalForwardCoreInfinite ht (JInt.lit .i64) (@cmpBitIntegers)
        (fun a b => rationalCmpInteger a b) q x hq hi)
  · exact (rationalCmpReverseReduction hnarrow q x hq hn).trans
      (rationalReverseCoreInfinite ht (JInt.lit .i64) (@cmpBitIntegers)
        (fun a b => rationalCmpInteger a b) x q hq hi)
  · have hc := (rationalLtForwardReduction hnarrow q x hq hn).trans
      (rationalForwardCoreInfinite ht (fun c => decide (c < 0)) (@JuliaLean.base.int.lt) hl q x hq hi)
    exact hc.trans (by cases x.signbit <;> rfl)
  · have hc := (rationalLtReverseReduction hnarrow q x hq hn).trans
      (rationalReverseCoreInfinite ht (fun c => decide (c < 0)) (@JuliaLean.base.int.lt) hl x q hq hi)
    exact hc.trans (by cases x.signbit <;> rfl)
  · have hc := (rationalLeForwardReduction hnarrow q x hq hn).trans
      (rationalForwardCoreInfinite ht (fun c => decide (c ≤ 0)) (@JuliaLean.base.int.le) hle q x hq hi)
    exact hc.trans (by cases x.signbit <;> rfl)
  · have hc := (rationalLeReverseReduction hnarrow q x hq hn).trans
      (rationalReverseCoreInfinite ht (fun c => decide (c ≤ 0)) (@JuliaLean.base.int.le) hle x q hq hi)
    exact hc.trans (by cases x.signbit <;> rfl)

end JuliaLean.Derived.Topic3.Group3


namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean JuliaLean.base.rational JuliaLean.base.float

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Unsupported widening fails before multiplying either operand. -/
theorem rationalWideUnavailable {t : IntTy} (hw : JuliaLean.base.int.widenType t = none)
    (a : JInt t) (b : JInt .i64) :
    widemulBitIntI64 a b = .error (.methodError "widen") ∧
    widemulI64BitInt b a = .error (.methodError "widen") := by
  simp only [widemulBitIntI64, widemulI64BitInt, hw]
  exact ⟨trivial, trivial⟩

/-- The only component types without a wider native representation are the two 128-bit types. -/
theorem rationalWidenUnavailableIff (t : IntTy) :
    JuliaLean.base.int.widenType t = none ↔ t = .i128 ∨ t = .u128 := by
  cases t <;> decide

/-- Every forward comparison core at an unsupported width returns the same model error. -/
theorem rationalForwardCoreUnavailable {t : IntTy} {R : Type}
    (hw : JuliaLean.base.int.widenType t = none)
    (rel : {s u : IntTy} → JInt s → JInt u → R) (q : Rat t) (x : FV .f64) :
    rationalForwardCore rel q x = .error (.methodError "widen") := by
  have h := (rationalWideUnavailable hw q.num (rationalFloatNormalizedPair x).2).1
  simp only [rationalForwardCore, h, bind, Except.bind]

/-- The reverse core fails on the same unsupported type before any sign or bit-count step. -/
theorem rationalReverseCoreUnavailable {t : IntTy} {R : Type}
    (hw : JuliaLean.base.int.widenType t = none)
    (rel : {s u : IntTy} → JInt s → JInt u → R) (x : FV .f64) (q : Rat t) :
    rationalReverseCore rel x q = .error (.methodError "widen") := by
  have h := (rationalWideUnavailable hw q.den (rationalFloatNormalizedPair x).1).2
  simp only [rationalReverseCore, h, bind, Except.bind]

end JuliaLean.Derived.Topic3.Group3


namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean JuliaLean.base.rational JuliaLean.base.float

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Every finite supported comparison agrees directly with the exact rational fraction of the Float64 value. -/
theorem rationalFloatExactFractionComparisons {t : IntTy}
    (ht : t ≠ .i128 ∧ t ≠ .u128) (q : Rat t) (x : FV .f64)
    (hq : 0 < q.den.val) (hn : isnan_IEEEFloat x = false) (hi : isinf_IEEEFloat x = false) :
    let lhs := q.num.val * (x.toRat.2 : Int)
    let rhs := x.toRat.1 * q.den.val
    cmpRatFloatSource q x = .ok (JInt.lit .i64 (intCmp lhs rhs)) ∧
    cmpFloatRatSource x q = .ok (JInt.lit .i64 (intCmp rhs lhs)) ∧
    ltRatFloatSource q x = .ok (decide (lhs < rhs)) ∧
    ltFloatRatSource x q = .ok (decide (rhs < lhs)) ∧
    leRatFloatSource q x = .ok (decide (lhs ≤ rhs)) ∧
    leFloatRatSource x q = .ok (decide (rhs ≤ lhs)) := by
  have hv := rationalFiniteValueProducts q x (rationalFloatFinite x hn hi)
  have hc := rationalFloatFiniteComparisonsSupported ht q x hq hn hi
  simpa only [hv.1, hv.2] using hc

/-- All six public comparison calls succeed for all Float64 bit patterns at supported widths. -/
theorem rationalComparisonResultsExist {t : IntTy}
    (ht : t ≠ .i128 ∧ t ≠ .u128) (q : Rat t) (x : FV .f64) (hq : 0 < q.den.val) :
    ∃ cf cr : JInt .i64, ∃ lf lr ef er : Bool,
      cmpRatFloatSource q x = .ok cf ∧ cmpFloatRatSource x q = .ok cr ∧
      ltRatFloatSource q x = .ok lf ∧ ltFloatRatSource x q = .ok lr ∧
      leRatFloatSource q x = .ok ef ∧ leFloatRatSource x q = .ok er := by
  cases hn : isnan_IEEEFloat x with
  | true =>
    obtain ⟨hlf, hlr, hef, her, hcf, hcr⟩ := rationalFloatNaNResults q x hn
    exact ⟨_, _, _, _, _, _, hcf, hcr, hlf, hlr, hef, her⟩
  | false =>
    cases hi : isinf_IEEEFloat x with
    | true =>
      obtain ⟨hcf, hcr, hlf, hlr, hef, her⟩ := rationalFloatInfiniteComparisonsSupported ht q x hq hi
      exact ⟨_, _, _, _, _, _, hcf, hcr, hlf, hlr, hef, her⟩
    | false =>
      obtain ⟨hcf, hcr, hlf, hlr, hef, her⟩ := rationalFloatFiniteComparisonsSupported ht q x hq hn hi
      exact ⟨_, _, _, _, _, _, hcf, hcr, hlf, hlr, hef, her⟩

end JuliaLean.Derived.Topic3.Group3

namespace JuliaLean.Derived.Topic3.Group3

/-- The signed-zero counterexample is already established in the installed proof module. -/
theorem PromotionCmpRationalSignedZero_refuted :
    ¬ JuliaLean.Proofs.base.rational.Layer22.cmpRationalFloatIsless :=
  JuliaLean.Proofs.base.rational.cmpRationalFloatIsless_refuted

end JuliaLean.Derived.Topic3.Group3

namespace JuliaLean.Derived.Topic3.Group3

open JuliaLean JuliaLean.base.rational JuliaLean.base.float

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- All six public comparisons succeed, including the arbitrary-precision widths. -/
theorem rationalComparisonSuccess {t : IntTy} (q : Rat t) (x : FV .f64)
    (hq : 0 < q.den.val) :
    (∃ cf cr : JInt .i64, ∃ lf lr ef er : Bool,
      cmpRatFloatSource q x = .ok cf ∧ cmpFloatRatSource x q = .ok cr ∧
      ltRatFloatSource q x = .ok lf ∧ ltFloatRatSource x q = .ok lr ∧
      leRatFloatSource q x = .ok ef ∧ leFloatRatSource x q = .ok er) := by
  by_cases ht : rationalFloatUsesBigInt t
  · simp only [cmpRatFloatSource, cmpFloatRatSource, ltRatFloatSource, ltFloatRatSource,
      leRatFloatSource, leFloatRatSource, if_pos ht]
    exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact rationalComparisonResultsExist
      ⟨fun h => ht (Or.inl h), fun h => ht (Or.inr h)⟩ q x hq

/-- In particular, no exception other than a widening error can occur. -/
theorem rationalComparisonOnlyError {t : IntTy} (q : Rat t) (x : FV .f64)
    (hq : 0 < q.den.val) :
    (∀ e, cmpRatFloatSource q x = .error e → e = .methodError "widen") ∧
    (∀ e, cmpFloatRatSource x q = .error e → e = .methodError "widen") ∧
    (∀ e, ltRatFloatSource q x = .error e → e = .methodError "widen") ∧
    (∀ e, ltFloatRatSource x q = .error e → e = .methodError "widen") ∧
    (∀ e, leRatFloatSource q x = .error e → e = .methodError "widen") ∧
    (∀ e, leFloatRatSource x q = .error e → e = .methodError "widen") := by
  obtain ⟨cf, cr, lf, lr, ef, er, hcf, hcr, hlf, hlr, hef, her⟩ :=
    rationalComparisonSuccess q x hq
  simp only [hcf, hcr, hlf, hlr, hef, her]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e h <;> cases h

end JuliaLean.Derived.Topic3.Group3
end JuliaLean.Proofs.base.rational
