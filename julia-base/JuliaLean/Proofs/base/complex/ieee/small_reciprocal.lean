import JuliaLean.Proofs.base.complex.ieee.rounding_modes
import JuliaLean.Proofs.base.complex.ieee.float_representation

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

section

set_option linter.unusedSimpArgs false

-- SmallReciprocalPart
namespace JuliaLean.Derived.Topic10.Group1
open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.base.complex
open JuliaLean.Proofs.base.complex
open JuliaLean.base.complex.Models1Group19
open JuliaLean.Proofs.base.complex.Models1Group19
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

/-- The two widened implementations use the corresponding exact rational rounder. -/
def floatCheckWideRound : (k : SmallFloatKind) → Int → Nat → Bool → WideValue k
  | .f16, n, d, s => Fl.roundRat n d s
  | .f32, n, d, s => Fl.ofF64 (F64.roundRat n d s)

theorem floatCheckOfF64RoundRatBounded (n : Int) (d lo hi : Nat) (s : Bool)
    (hb : floatCheckRatBounds lo hi n d) (hlo : lo + 2 ≤ 1023) :
    Fl.ofF64 (F64.roundRat n d s) = (Fl.roundRat n d s : Fl double) := by
  have hd : d ≠ 0 := by have := hb.1; omega
  by_cases hn : n = 0
  · have hdb : (d == 0) = false := beq_eq_false_iff_ne.mpr hd
    have hgen : (Fl.roundRat n d s : Fl double) = Fl.zero s := by
      simp only [Fl.roundRat, hdb, hn, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    have hf64 : F64.roundRat n d s = F64.zero s := by
      rw [f64_roundRat_eq]
      simp only [hdb, hn, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rw [hgen, hf64, ← floatCheckFlToF64Zero, floatCheckFlOfToF64]
  · have ha : n.natAbs ≠ 0 := by omega
    have he := floatCheckFloorLogBounds n.natAbs d lo hi ha hd (hb.2.2 hn) hb.2.1
    rw [← floatCheckFlToF64RoundRat n d s (by omega), floatCheckFlOfToF64]

theorem floatCheckWideRoundBounded (k : SmallFloatKind) (n : Int) (d lo hi : Nat) (s : Bool)
    (hb : floatCheckRatBounds lo hi n d)
    (flo : lo + 2 ≤ (wideFormat k).bias)
    (fhi : hi + (wideFormat k).bias + 1 < (wideFormat k).emax) :
    floatCheckFlBounds (wideFormat k) (lo + 1) (hi + 2) (floatCheckWideRound k n d s) ∧
      ((floatCheckWideRound k n d s).iszero = true ↔ n = 0) := by
  cases k with
  | f16 => exact floatCheckFlRoundRatBounded single n d lo hi s hb flo fhi
  | f32 =>
    change floatCheckFlBounds double (lo + 1) (hi + 2) (Fl.ofF64 (F64.roundRat n d s)) ∧
      ((Fl.ofF64 (F64.roundRat n d s)).iszero = true ↔ n = 0)
    rw [floatCheckOfF64RoundRatBounded n d lo hi s hb flo]
    exact floatCheckFlRoundRatBounded double n d lo hi s hb flo fhi

theorem floatCheckWideRoundNotNan (k : SmallFloatKind) (n : Int) (d : Nat) (s : Bool)
    (hd : d ≠ 0) : (floatCheckWideRound k n d s).isnan = false := by
  cases k with
  | f16 => exact floatCheckFlRoundRatNotNan single (by decide) n d s hd
  | f32 =>
    change (Fl.ofF64 (F64.roundRat n d s)).isnan = false
    rw [(floatCheckFlOfF64Classes _).2.1]
    exact (floatCheckRoundRatClass n d s hd).1

theorem floatCheckF64FiniteClasses (x : F64) (hf : F64.isfinite x = true) :
    F64.isnan x = false ∧ F64.isinf x = false := by
  rw [isfinite_iff_not_nan_not_inf] at hf
  cases hn : F64.isnan x <;> cases hi : F64.isinf x <;>
    simp only [hn, hi, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_eq_true] at hf ⊢
  exact ⟨True.intro, True.intro⟩

/-- Finite widened multiplication executes exactly the rounded rational product. -/
theorem floatCheckWideMultiplyFinite (k : SmallFloatKind) (x y : WideValue k)
    (hx : x.isfinite = true) (hy : y.isfinite = true) :
    wideMultiply k x y = floatCheckWideRound k (x.toRat.1 * y.toRat.1)
      (x.toRat.2 * y.toRat.2) (x.signbit != y.signbit) := by
  cases k with
  | f16 =>
    change Fl single at x y
    obtain ⟨hxn, hxi⟩ := floatCheckFlFiniteClasses single x hx
    obtain ⟨hyn, hyi⟩ := floatCheckFlFiniteClasses single y hy
    change multiplyFloatAt (f := single) x y = Fl.roundRat (x.toRat.1 * y.toRat.1)
      (x.toRat.2 * y.toRat.2) (x.signbit != y.signbit)
    simp only [multiplyFloatAt, hxn, hyn, hxi, hyi, Bool.false_eq_true,
      Bool.false_and, Bool.false_or, ↓reduceIte, floatCheckWideRound]
  | f32 =>
    change Fl double at x y
    have hxf := (floatCheckFlToF64Classes x).1.trans hx
    have hyf := (floatCheckFlToF64Classes y).1.trans hy
    obtain ⟨hxn, hxi⟩ := floatCheckF64FiniteClasses (Fl.toF64 x) hxf
    obtain ⟨hyn, hyi⟩ := floatCheckF64FiniteClasses (Fl.toF64 y) hyf
    change Fl.ofF64 (F64.mul (Fl.toF64 x) (Fl.toF64 y)) =
      Fl.ofF64 (F64.roundRat (x.toRat.1 * y.toRat.1) (x.toRat.2 * y.toRat.2) (x.signbit != y.signbit))
    simp only [F64.mul, hxn, hyn, hxi, hyi, Bool.false_eq_true,
      Bool.false_and, Bool.and_false, Bool.false_or, ↓reduceIte, floatCheckWideRound,
      floatCheckFlToF64Rat, (floatCheckFlToF64Classes x).2.2.2.1,
      (floatCheckFlToF64Classes y).2.2.2.1]

theorem floatCheckWideMultiplyBounds (k : SmallFloatKind) (x y : WideValue k)
    (lo hi lo' hi' : Nat) (hx : floatCheckFlBounds (wideFormat k) lo hi x)
    (hy : floatCheckFlBounds (wideFormat k) lo' hi' y)
    (flo : lo + lo' + 2 ≤ (wideFormat k).bias)
    (fhi : hi + hi' + (wideFormat k).bias + 1 < (wideFormat k).emax) :
    floatCheckFlBounds (wideFormat k) (lo + lo' + 1) (hi + hi' + 2) (wideMultiply k x y) ∧
      ((wideMultiply k x y).iszero = true ↔ x.iszero = true ∨ y.iszero = true) := by
  rw [floatCheckWideMultiplyFinite k x y hx.1 hy.1]
  have hb := floatCheckRatBoundsMul hx.2 hy.2
  obtain ⟨hb', hz⟩ := floatCheckWideRoundBounded k _ _ _ _ _ hb flo fhi
  refine ⟨hb', ?_⟩
  rw [hz, Int.mul_eq_zero]
  rw [floatCheckFlRatZeroIff (wideFormat k) x hx.1, floatCheckFlRatZeroIff (wideFormat k) y hy.1]

theorem floatCheckWideMultiplyNotNan (k : SmallFloatKind) (x y : WideValue k)
    (hx : x.isfinite = true) (hy : y.isfinite = true) :
    (wideMultiply k x y).isnan = false := by
  rw [floatCheckWideMultiplyFinite k x y hx hy]
  exact floatCheckWideRoundNotNan k _ _ _ (Nat.ne_of_gt (Nat.mul_pos
    (floatCheckFlRatDenPos (wideFormat k) x hx) (floatCheckFlRatDenPos (wideFormat k) y hy)))

/-- Source-format ranges leave ample room for exact widening and later squared magnitudes. -/
def floatCheckSmallLo : SmallFloatKind → Nat
  | .f16 => 26 | .f32 => 151

def floatCheckSmallHi : SmallFloatKind → Nat
  | .f16 => 33 | .f32 => 257

theorem floatCheckWidenBounds (k : SmallFloatKind) (x : SmallValue k) (hx : x.isfinite = true) :
    floatCheckFlBounds (wideFormat k) (floatCheckSmallLo k) (floatCheckSmallHi k)
      (Fl.convert x) ∧
      ((Fl.convert x : WideValue k).iszero = true ↔ x.iszero = true) := by
  have hne : ((wideFormat k) == (smallFormat k)) = false := by cases k <;> decide
  obtain ⟨hxn, hxi⟩ := floatCheckFlFiniteClasses (smallFormat k) x hx
  unfold Fl.convert
  simp only [hne, hxn, hxi, Bool.false_eq_true, ↓reduceIte]
  have hb := (floatCheckFlInputBounds (smallFormat k) x hx).2
  have hlo : (smallFormat k).bias + (smallFormat k).sb + 2 ≤ (wideFormat k).bias := by cases k <;> decide
  have hhi : (smallFormat k).emax + (wideFormat k).bias + 1 < (wideFormat k).emax := by cases k <;> decide
  have h := floatCheckFlRoundRatBounded (wideFormat k) x.toRat.1 x.toRat.2
    ((smallFormat k).bias + (smallFormat k).sb) (smallFormat k).emax x.signbit hb hlo hhi
  have hlo' : (smallFormat k).bias + (smallFormat k).sb + 1 = floatCheckSmallLo k := by cases k <;> decide
  have hhi' : (smallFormat k).emax + 2 = floatCheckSmallHi k := by cases k <;> decide
  rw [hlo', hhi'] at h
  exact ⟨h.1, h.2.trans (floatCheckFlRatZeroIff (smallFormat k) x hx)⟩


theorem floatCheckSquareNonnegative (n : Int) : 0 ≤ n * n := by
  by_cases hn : 0 ≤ n
  · exact Int.mul_nonneg hn hn
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem floatCheckWideRoundPositiveSign (k : SmallFloatKind) (n : Int) (d : Nat)
    (hn : 0 ≤ n) (hd : d ≠ 0) : (floatCheckWideRound k n d false).signbit = false := by
  have hs : decide (n < 0) = false := decide_eq_false_iff_not.mpr (by omega)
  cases k with
  | f16 =>
    change (Fl.roundRat n d false : Fl single).signbit = false
    by_cases hz : n = 0
    · have hdb : (d == 0) = false := beq_eq_false_iff_ne.mpr hd
      simp only [Fl.roundRat, hdb, hz, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      exact (floatCheckFlZeroClass single false).1
    · rw [(floatCheckFlRoundRatNonzeroClass single (by decide) n d false hz hd).1, hs]
  | f32 =>
    change (Fl.ofF64 (F64.roundRat n d false)).signbit = false
    rw [(floatCheckFlOfF64Classes _).2.2.2.1, (floatCheckRoundRatClass n d false hd).2]
    split <;> first | rfl | exact hs

theorem floatCheckFlPositiveRat (f : Fmt) (x : Fl f) (hf : x.isfinite = true)
    (hs : x.signbit = false) : 0 ≤ x.toRat.1 := by
  by_cases hn : x.toRat.1 = 0
  · omega
  · have h := floatCheckFlRatSign f x hf hn
    rw [hs] at h
    exact Int.not_lt.mp (decide_eq_false_iff_not.mp h)

theorem floatCheckWideSquareSign (k : SmallFloatKind) (x : WideValue k) (hx : x.isfinite = true) :
    (wideMultiply k x x).signbit = false := by
  rw [floatCheckWideMultiplyFinite k x x hx hx, bne_self_eq_false]
  exact floatCheckWideRoundPositiveSign k _ _ (floatCheckSquareNonnegative _)
    (Nat.ne_of_gt (Nat.mul_pos (floatCheckFlRatDenPos (wideFormat k) x hx)
      (floatCheckFlRatDenPos (wideFormat k) x hx)))

/-- The fused call on finite operands uses a single exact-rational rounding. -/
theorem floatCheckWideMuladdFinite (k : SmallFloatKind) (x y z : WideValue k)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : z.isfinite = true) :
    wideMuladd k x y z = floatCheckWideRound k
      (x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) + z.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int))
      (x.toRat.2 * y.toRat.2 * z.toRat.2) ((x.signbit != y.signbit) && z.signbit) := by
  cases k with
  | f16 =>
    change Fl single at x y z
    obtain ⟨hxn, hxi⟩ := floatCheckFlFiniteClasses single x hx
    obtain ⟨hyn, hyi⟩ := floatCheckFlFiniteClasses single y hy
    obtain ⟨hzn, hzi⟩ := floatCheckFlFiniteClasses single z hz
    change muladdFloat32 x y z = Fl.roundRat
      (x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) + z.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int))
      (x.toRat.2 * y.toRat.2 * z.toRat.2) ((x.signbit != y.signbit) && z.signbit)
    simp only [muladdFloat32, hxn, hyn, hzn, hxi, hyi, hzi, Bool.false_eq_true,
      Bool.false_and, Bool.false_or, ↓reduceIte]
  | f32 =>
    change Fl double at x y z
    have hxf := (floatCheckFlToF64Classes x).1.trans hx
    have hyf := (floatCheckFlToF64Classes y).1.trans hy
    have hzf := (floatCheckFlToF64Classes z).1.trans hz
    obtain ⟨hxn, hxi⟩ := floatCheckF64FiniteClasses (Fl.toF64 x) hxf
    obtain ⟨hyn, hyi⟩ := floatCheckF64FiniteClasses (Fl.toF64 y) hyf
    obtain ⟨hzn, hzi⟩ := floatCheckF64FiniteClasses (Fl.toF64 z) hzf
    change Fl.ofF64 (F64.muladd (Fl.toF64 x) (Fl.toF64 y) (Fl.toF64 z)) = Fl.ofF64 (F64.roundRat
      (x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) + z.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int))
      (x.toRat.2 * y.toRat.2 * z.toRat.2) ((x.signbit != y.signbit) && z.signbit))
    simp only [F64.muladd, F64.fma, hxn, hyn, hzn, hxi, hyi, hzi, Bool.false_eq_true,
      Bool.false_and, Bool.and_false, Bool.false_or, ↓reduceIte, floatCheckFlToF64Rat,
      (floatCheckFlToF64Classes x).2.2.2.1, (floatCheckFlToF64Classes y).2.2.2.1,
      (floatCheckFlToF64Classes z).2.2.2.1]

theorem floatCheckPositiveSumZero (n m : Int) (d e : Nat) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hd : 0 < d) (he : 0 < e) : n * (e : Int) + m * (d : Int) = 0 ↔ n = 0 ∧ m = 0 := by
  constructor
  · intro h
    have h1 := Int.mul_nonneg hn (Int.natCast_nonneg e)
    have h2 := Int.mul_nonneg hm (Int.natCast_nonneg d)
    have h1z : n * (e : Int) = 0 := by omega
    have h2z : m * (d : Int) = 0 := by omega
    exact ⟨(Int.mul_eq_zero.mp h1z).resolve_right (by omega),
      (Int.mul_eq_zero.mp h2z).resolve_right (by omega)⟩
  · rintro ⟨rfl, rfl⟩
    simp only [Int.zero_mul, Int.zero_add]

/-- The widened sum of squares remains positive and finite throughout the small domains. -/
theorem floatCheckWideSquaredSumBounds (k : SmallFloatKind) (x y : WideValue k)
    (lo hi : Nat) (hx : floatCheckFlBounds (wideFormat k) lo hi x)
    (hy : floatCheckFlBounds (wideFormat k) lo hi y)
    (flo : lo + lo + 3 ≤ (wideFormat k).bias)
    (fhi : hi + hi + 3 + (wideFormat k).bias + 1 < (wideFormat k).emax) :
    let r := wideMuladd k x x (wideMultiply k y y)
    floatCheckFlBounds (wideFormat k) (lo + lo + 2) (hi + hi + 5) r ∧
      r.signbit = false ∧ (r.iszero = true ↔ x.iszero = true ∧ y.iszero = true) := by
  have flo0 : lo + lo + 2 ≤ (wideFormat k).bias := by omega
  have fhi0 : hi + hi + (wideFormat k).bias + 1 < (wideFormat k).emax := by omega
  obtain ⟨hy2, hy2z⟩ := floatCheckWideMultiplyBounds k y y lo hi lo hi hy hy flo0 fhi0
  have hy2s := floatCheckWideSquareSign k y hy.1
  have hy2n := floatCheckFlPositiveRat (wideFormat k) (wideMultiply k y y) hy2.1 hy2s
  have hx2 := floatCheckRatBoundsMul hx.2 hx.2
  have hx2' : floatCheckRatBounds (lo + lo + 1) (hi + hi + 2)
      (x.toRat.1 * x.toRat.1) (x.toRat.2 * x.toRat.2) :=
    floatCheckRatBoundsWeaken hx2 (by omega) (by omega)
  have hsum := floatCheckRatBoundsAdd hx2' hy2.2 (floatCheckSquareNonnegative _) hy2n
  have hbound := floatCheckWideRoundBounded k _ _ _ _ false hsum flo fhi
  dsimp only
  rw [floatCheckWideMuladdFinite k x x (wideMultiply k y y) hx.1 hx.1 hy2.1,
    bne_self_eq_false, Bool.false_and]
  have hsumn : 0 ≤ x.toRat.1 * x.toRat.1 * ((wideMultiply k y y).toRat.2 : Int) +
      (wideMultiply k y y).toRat.1 * ((x.toRat.2 * x.toRat.2 : Nat) : Int) :=
    Int.add_nonneg (Int.mul_nonneg (floatCheckSquareNonnegative _) (Int.natCast_nonneg _))
      (Int.mul_nonneg hy2n (Int.natCast_nonneg _))
  refine ⟨?_, floatCheckWideRoundPositiveSign k _ _ hsumn (Nat.ne_of_gt hsum.1), ?_⟩
  · simpa only [Nat.add_assoc] using hbound.1
  · rw [hbound.2, floatCheckPositiveSumZero _ _ _ _ (floatCheckSquareNonnegative _) hy2n hx2.1 hy2.2.1]
    rw [Int.mul_eq_zero, or_self, floatCheckFlRatZeroIff (wideFormat k) x hx.1,
      floatCheckFlRatZeroIff (wideFormat k) (wideMultiply k y y) hy2.1, hy2z, or_self]


/-- A reciprocal reverses the two rational magnitude bounds. -/
theorem floatCheckRatBoundsInverse (n : Int) (d c lo hi : Nat)
    (hb : floatCheckRatBounds lo hi n d) (hn : n ≠ 0) (hc : 0 < c) :
    floatCheckRatBounds hi lo ((c : Int) * (d : Int)) (c * n.natAbs) := by
  have ha : 0 < n.natAbs := by omega
  refine ⟨Nat.mul_pos hc ha, ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    have h := Nat.mul_le_mul_left c (hb.2.2 hn)
    simpa only [Nat.mul_assoc] using h
  · intro _
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    have h := Nat.mul_le_mul_left c hb.2.1
    simpa only [Nat.mul_assoc] using h

/-- The scalar reciprocal reduces to a quotient with the encoded unit significand. -/
theorem floatCheckWideInversePositive (k : SmallFloatKind) (x : WideValue k)
    (hf : x.isfinite = true) (hp : 0 < x.toRat.1) :
    wideInverse k x = floatCheckWideRound k
      ((2 ^ (wideFormat k).sb : Nat) * (x.toRat.2 : Int))
      (2 ^ (wideFormat k).sb * x.toRat.1.natAbs) (false != x.signbit) := by
  have hn : x.toRat.1 ≠ 0 := by omega
  have hz : x.iszero = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact hn ((floatCheckFlRatZeroIff (wideFormat k) x hf).mpr h)
  have hnegative : ¬ x.toRat.1 < 0 := by omega
  cases k with
  | f16 =>
    change Fl single at x
    change x.iszero = false at hz
    change ¬ x.toRat.1 < 0 at hnegative
    change divideFloatAt (Fl.ofInt 1 : Fl single) x =
      Fl.roundRat ((2 ^ 23 : Nat) * (x.toRat.2 : Int)) (2 ^ 23 * x.toRat.1.natAbs) (false != x.signbit)
    obtain ⟨hxn, hxi⟩ := floatCheckFlFiniteClasses single x hf
    have honeN : (Fl.ofInt 1 : Fl single).isnan = false := by decide
    have honeI : (Fl.ofInt 1 : Fl single).isinf = false := by decide
    have honeZ : (Fl.ofInt 1 : Fl single).iszero = false := by decide
    have honeS : (Fl.ofInt 1 : Fl single).signbit = false := by decide
    have honeR : (Fl.ofInt 1 : Fl single).toRat = (((2 ^ 23 : Nat) : Int), 2 ^ 23) := by decide
    unfold divideFloatAt
    simp only [honeN, honeI, honeZ, honeS, honeR, hxn, hxi, hz, hnegative,
      Bool.false_eq_true, Bool.false_and, Bool.false_or, ↓reduceIte]
  | f32 =>
    change Fl double at x
    change x.iszero = false at hz
    change ¬ x.toRat.1 < 0 at hnegative
    change Fl.ofF64 (F64.div F64.one (Fl.toF64 x)) =
      Fl.ofF64 (F64.roundRat ((2 ^ 52 : Nat) * (x.toRat.2 : Int))
        (2 ^ 52 * x.toRat.1.natAbs) (false != x.signbit))
    have hxf := (floatCheckFlToF64Classes x).1.trans hf
    obtain ⟨hxn, hxi⟩ := floatCheckF64FiniteClasses (Fl.toF64 x) hxf
    have honeN : F64.isnan F64.one = false := by decide
    have honeI : F64.isinf F64.one = false := by decide
    have honeZ : F64.iszero F64.one = false := by decide
    have honeS : F64.signbit F64.one = false := by decide
    have honeR : F64.toRat F64.one = (((2 ^ 52 : Nat) : Int), 2 ^ 52) := by decide
    unfold F64.div
    simp only [honeN, honeI, honeZ, honeS, honeR, hxn, hxi, (floatCheckFlToF64Classes x).2.2.1,
      hz, floatCheckFlToF64Rat, hnegative, (floatCheckFlToF64Classes x).2.2.2.1,
      Bool.false_eq_true, Bool.false_and, Bool.false_or, ↓reduceIte]

theorem floatCheckWideInverseFinite (k : SmallFloatKind) (x : WideValue k) (lo hi : Nat)
    (hb : floatCheckFlBounds (wideFormat k) lo hi x) (hp : 0 < x.toRat.1)
    (flo : hi + 2 ≤ (wideFormat k).bias)
    (fhi : lo + (wideFormat k).bias + 1 < (wideFormat k).emax) :
    (wideInverse k x).isfinite = true := by
  rw [floatCheckWideInversePositive k x hb.1 hp]
  have hrat := floatCheckRatBoundsInverse x.toRat.1 x.toRat.2 (2 ^ (wideFormat k).sb) lo hi hb.2
    (by omega) (Nat.two_pow_pos _)
  exact (floatCheckWideRoundBounded k _ _ _ _ _ hrat flo fhi).1.1

/-- Sign toggling preserves the exponent and finite classification in every format. -/
theorem floatCheckFlNegMagnitude (f : Fmt) (x : Fl f) : (Fl.neg x).magnitude = x.magnitude := by
  have hx : x.toBits < 2 * 2 ^ (f.eb + f.sb) := by
    have h := x.bits.isLt
    change x.toBits < 2 ^ f.width at h
    rw [floatCheckFlWidth] at h
    exact h
  unfold Fl.neg
  by_cases hs : x.signbit = true
  · have hbits : 2 ^ (f.eb + f.sb) ≤ x.toBits := by simpa only [Fl.signbit, decide_eq_true_iff] using hs
    simp only [hs, ↓reduceIte]
    unfold Fl.magnitude
    rw [floatCheckFlOfBits, floatCheckFlWidth,
      Nat.mod_eq_of_lt (show x.toBits - 2 ^ (f.eb + f.sb) < 2 * 2 ^ (f.eb + f.sb) by omega)]
    calc
      (x.toBits - 2 ^ (f.eb + f.sb)) % 2 ^ (f.eb + f.sb) =
          (2 ^ (f.eb + f.sb) + (x.toBits - 2 ^ (f.eb + f.sb))) % 2 ^ (f.eb + f.sb) :=
        (Nat.add_mod_left _ _).symm
      _ = x.toBits % 2 ^ (f.eb + f.sb) := congrArg (fun j : Nat => j % 2 ^ (f.eb + f.sb)) (by omega)
  · have hsf : x.signbit = false := Bool.eq_false_iff.mpr hs
    have hbits : x.toBits < 2 ^ (f.eb + f.sb) := by
      have h : ¬ x.toBits ≥ 2 ^ (f.eb + f.sb) := by simpa only [Fl.signbit, decide_eq_false_iff_not] using hsf
      omega
    simp only [hsf, Bool.false_eq_true, ↓reduceIte]
    unfold Fl.magnitude
    rw [floatCheckFlOfBits, floatCheckFlWidth,
      Nat.mod_eq_of_lt (show x.toBits + 2 ^ (f.eb + f.sb) < 2 * 2 ^ (f.eb + f.sb) by omega),
      Nat.add_mod_right]

theorem floatCheckFlNegFinite (f : Fmt) (x : Fl f) : (Fl.neg x).isfinite = x.isfinite := by
  simp only [Fl.isfinite, floatCheckFlExpMagnitude, floatCheckFlNegMagnitude]


theorem floatCheckFlInfIsInf (f : Fmt) (s : Bool) : (Fl.inf s : Fl f).isinf = true := by
  have hpack : (Fl.inf s : Fl f) = floatCheckFlPack s f.emax 0 := by
    simp only [Fl.inf, floatCheckFlPack, Nat.add_zero]
  have hem : f.emax < 2 ^ f.eb := by unfold Fmt.emax; have := Nat.two_pow_pos f.eb; omega
  obtain ⟨_, he, hp⟩ := floatCheckFlPackParts (f := f) s f.emax 0 hem (Nat.two_pow_pos _)
  rw [hpack]
  simp only [Fl.isinf, he, hp, beq_self_eq_true, Bool.true_and]

theorem floatCheckFlInfiniteNotNan (f : Fmt) (x : Fl f) (hi : x.isinf = true) : x.isnan = false := by
  have hp : x.frac = 0 := by
    have h := (Bool.and_eq_true_iff.mp hi).2
    exact beq_iff_eq.mp h
  simp only [Fl.isnan, hp, bne_self_eq_false, Bool.and_false]

theorem floatCheckFlConvertInfinite (f g : Fmt) (x : Fl g) (hi : x.isinf = true) :
    (Fl.convert x : Fl f).isinf = true := by
  by_cases he : f = g
  · subst f
    simp only [Fl.convert, beq_self_eq_true, ↓reduceIte, floatCheckFlOfBitsRoundtrip, hi]
  · have hne : (f == g) = false := beq_eq_false_iff_ne.mpr he
    have hn := floatCheckFlInfiniteNotNan g x hi
    simp only [Fl.convert, hne, hn, hi, Bool.false_eq_true, ↓reduceIte]
    exact floatCheckFlInfIsInf f x.signbit

/-- Finite nonzero small inputs cannot form NaN in widened reciprocal arithmetic. -/
theorem floatCheckSmallInverseFinite (k : SmallFloatKind) (z : Complex (SmallValue k))
    (hzr : z.re.isfinite = true) (hzi : z.im.isfinite = true)
    (hz : z.re.iszero = false ∨ z.im.iszero = false) :
    (inverseSmall k z).re.isnan = false ∧ (inverseSmall k z).im.isnan = false := by
  let c : WideValue k := Fl.convert z.re
  let d : WideValue k := Fl.convert z.im
  obtain ⟨hc, hcz⟩ := floatCheckWidenBounds k z.re hzr
  obtain ⟨hd, hdz⟩ := floatCheckWidenBounds k z.im hzi
  change floatCheckFlBounds (wideFormat k) (floatCheckSmallLo k) (floatCheckSmallHi k) c at hc
  change floatCheckFlBounds (wideFormat k) (floatCheckSmallLo k) (floatCheckSmallHi k) d at hd
  change c.iszero = true ↔ z.re.iszero = true at hcz
  change d.iszero = true ↔ z.im.iszero = true at hdz
  have hs := floatCheckWideSquaredSumBounds k c d (floatCheckSmallLo k) (floatCheckSmallHi k) hc hd
    (by cases k <;> decide) (by cases k <;> decide)
  let rho := wideMuladd k c c (wideMultiply k d d)
  change floatCheckFlBounds (wideFormat k) (floatCheckSmallLo k + floatCheckSmallLo k + 2)
      (floatCheckSmallHi k + floatCheckSmallHi k + 5) rho ∧
    rho.signbit = false ∧ (rho.iszero = true ↔ c.iszero = true ∧ d.iszero = true) at hs
  have hnum : 0 < rho.toRat.1 := by
    have hge := floatCheckFlPositiveRat (wideFormat k) rho hs.1.1 hs.2.1
    have hn : rho.toRat.1 ≠ 0 := by
      intro hh
      have hzrho := (floatCheckFlRatZeroIff (wideFormat k) rho hs.1.1).mp hh
      obtain ⟨hcz0, hdz0⟩ := hs.2.2.mp hzrho
      have hzr0 := hcz.mp hcz0
      have hzi0 := hdz.mp hdz0
      rcases hz with hz | hz
      · rw [hz] at hzr0
        contradiction
      · rw [hz] at hzi0
        contradiction
    omega
  have hmag := floatCheckWideInverseFinite k rho
    (floatCheckSmallLo k + floatCheckSmallLo k + 2)
    (floatCheckSmallHi k + floatCheckSmallHi k + 5) hs.1 hnum
    (by cases k <;> decide) (by cases k <;> decide)
  have hnc := floatCheckWideMultiplyNotNan k c (wideInverse k rho) hc.1 hmag
  have hnd := floatCheckWideMultiplyNotNan k (Fl.neg d) (wideInverse k rho)
    ((floatCheckFlNegFinite (wideFormat k) d).trans hd.1) hmag
  have hcre := floatCheckFlConvertNotNan (smallFormat k) (wideFormat k)
    (by cases k <;> decide) (wideMultiply k c (wideInverse k rho)) hnc
  have hcim := floatCheckFlConvertNotNan (smallFormat k) (wideFormat k)
    (by cases k <;> decide) (wideMultiply k (Fl.neg d) (wideInverse k rho)) hnd
  have hci := (floatCheckFlFiniteClasses (wideFormat k) c hc.1).2
  have hdi := (floatCheckFlFiniteClasses (wideFormat k) d hd.1).2
  unfold inverseSmall widenSmallComplex reimComplex
  change (if c.isinf || d.isinf then ⟨Fl.zero c.signbit, Fl.zero (!d.signbit)⟩ else
    narrowSmallComplex k ⟨wideMultiply k c (wideInverse k rho),
      wideMultiply k (Fl.neg d) (wideInverse k rho)⟩).re.isnan = false ∧
    (if c.isinf || d.isinf then ⟨Fl.zero c.signbit, Fl.zero (!d.signbit)⟩ else
    narrowSmallComplex k ⟨wideMultiply k c (wideInverse k rho),
      wideMultiply k (Fl.neg d) (wideInverse k rho)⟩).im.isnan = false
  simp only [hci, hdi, Bool.false_or, Bool.false_eq_true, ↓reduceIte, narrowSmallComplex]
  exact ⟨hcre, hcim⟩

/-- Infinite components return the documented conjugate-signed zeros, including mixed NaNs. -/
theorem floatCheckSmallInverseInfinity (k : SmallFloatKind) (z : Complex (SmallValue k))
    (hi : z.re.isinf = true ∨ z.im.isinf = true) :
    (inverseSmall k z).re.iszero = true ∧ (inverseSmall k z).im.iszero = true ∧
      (inverseSmall k z).re.signbit = z.re.signbit ∧
      (inverseSmall k z).im.signbit = !z.im.signbit := by
  let c : WideValue k := Fl.convert z.re
  let d : WideValue k := Fl.convert z.im
  have hinf : (c.isinf || d.isinf) = true := by
    rcases hi with hi | hi
    · have hc := floatCheckFlConvertInfinite (wideFormat k) (smallFormat k) z.re hi
      change c.isinf = true at hc
      simp only [hc, Bool.true_or]
    · have hd := floatCheckFlConvertInfinite (wideFormat k) (smallFormat k) z.im hi
      change d.isinf = true at hd
      simp only [hd, Bool.or_true]
  have hcs : c.signbit = z.re.signbit := floatCheckFlConvertSign (wideFormat k) (smallFormat k)
    (by cases k <;> decide) (by cases k <;> decide) z.re
  have hds : d.signbit = z.im.signbit := floatCheckFlConvertSign (wideFormat k) (smallFormat k)
    (by cases k <;> decide) (by cases k <;> decide) z.im
  unfold inverseSmall widenSmallComplex reimComplex
  change (if c.isinf || d.isinf then (⟨Fl.zero c.signbit, Fl.zero (!d.signbit)⟩ : Complex (SmallValue k)) else _).re.iszero = true ∧
    (if c.isinf || d.isinf then (⟨Fl.zero c.signbit, Fl.zero (!d.signbit)⟩ : Complex (SmallValue k)) else _).im.iszero = true ∧
    (if c.isinf || d.isinf then (⟨Fl.zero c.signbit, Fl.zero (!d.signbit)⟩ : Complex (SmallValue k)) else _).re.signbit = z.re.signbit ∧
    (if c.isinf || d.isinf then (⟨Fl.zero c.signbit, Fl.zero (!d.signbit)⟩ : Complex (SmallValue k)) else _).im.signbit = !z.im.signbit
  simp only [hinf, ↓reduceIte]
  exact ⟨(floatCheckFlZeroBasics (smallFormat k) (by cases k <;> decide) c.signbit).2.1,
    (floatCheckFlZeroBasics (smallFormat k) (by cases k <;> decide) (!d.signbit)).2.1,
    (floatCheckFlZeroClass (smallFormat k) c.signbit).1.trans hcs,
    (floatCheckFlZeroClass (smallFormat k) (!d.signbit)).1.trans (congrArg Bool.not hds)⟩

theorem Models1G19SmallReciprocalSanity_proven :
    JuliaLean.Proofs.base.complex.Models1Group19.SmallReciprocalSanity := by
  intro k z
  exact ⟨fun h => floatCheckSmallInverseFinite k z h.1 h.2.1 h.2.2,
    floatCheckSmallInverseInfinity k z⟩

end JuliaLean.Derived.Topic10.Group1

end
