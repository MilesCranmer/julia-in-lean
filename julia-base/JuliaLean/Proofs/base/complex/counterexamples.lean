import JuliaLean.Proofs.base.complex.foundations
import JuliaLean.Reasonable
import JuliaLean.Proofs.base.complex.ieee.integer_inverse

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.Registry JuliaLean.base.complex

/-! ## 1-6: Refuted properties (preserved from `JuliaLean.Complex`) -/

/-- `49.0`. -/
def f49 : F64 := F64.ofBits 0x4048800000000000
/-- `2.0^1000`. -/
def f2p1000 : F64 := F64.ofBits 0x7e70000000000000
/-- `2.0^-40`. -/
def f2m40 : F64 := F64.ofBits 0x3d70000000000000
/-- `2.0^30`. -/
def f2p30 : F64 := F64.ofBits 0x41d0000000000000
/-- `2.0^600`. -/
def f2p600 : F64 := F64.ofBits 0x6570000000000000
/-- `2.0^-600`. -/
def f2m600 : F64 := F64.ofBits 0x1a70000000000000
/-- `2.0^1023`. -/
def f2p1023 : F64 := F64.ofBits 0x7fe0000000000000
/-- `2.0^-1023`. -/
def f2m1023 : F64 := F64.ofBits 0x0008000000000000
/-- `2.0^-1000`. -/
def f2m1000 : F64 := F64.ofBits 0x0170000000000000
/-- `3.0`. -/
def f3 : F64 := F64.ofInt 3
/-- `4.0`. -/
def f4 : F64 := F64.ofInt 4

/-- For finite `z` and finite nonzero real `x`, `z / complex(x, 0.0)` equals the componentwise quotient `z / x`. -/
def DivRealDivisor : Prop := ∀ z : ComplexF64, ∀ x : F64,
  isfinite_Complex F64.isfinite z = true → F64.isfinite x = true → F64.iszero x = false →
  isequal_Complex F64.isequal (div_ComplexF64 z ⟨x, Fl64.pzero⟩) (div_Complex_Real F64.div z x) = true

theorem divRealDivisor_refuted : ¬ DivRealDivisor := by
  intro h
  have hh := h ⟨f49, Fl64.pzero⟩ f49 (by decide) (by decide) (by decide)
  revert hh
  decide

/-- For finite `z` and finite nonzero `w`, `real(z / w)` is not NaN when the exact real part of `z / w` is at most `floatmax(Float64)` in magnitude. -/
def DivNoSpuriousNaN : Prop := ∀ z w : ComplexF64,
  isfinite_Complex F64.isfinite z = true → isfinite_Complex F64.isfinite w = true →
  iszero_Complex F64.iszero w = false →
  (exactDivRe z w).1.natAbs ≤ (F64.toRat F64.floatmax).1.natAbs * (exactDivRe z w).2.natAbs →
  F64.isnan (real_Complex (div_ComplexF64 z w)) = false

theorem divNoSpuriousNaN_refuted : ¬ DivNoSpuriousNaN := by
  intro h
  have hh := h ⟨F64.one, f2p1000⟩ ⟨f2m40, Fl64.pzero⟩ (by decide) (by decide) (by decide) (by decide)
  revert hh
  decide

/-- The sum of the absolute numerator terms, on the same scale as `exactDivRe`. -/
private def exactDivReErrorScale (z w : ComplexF64) : Nat :=
  let (na, da) := ratOf z.re
  let (nb, db) := ratOf z.im
  let (nc, dc) := ratOf w.re
  let (nd, dd) := ratOf w.im
  (na * nc * db * dd * dc * dd).natAbs + (nb * nd * da * dc * dc * dd).natAbs

/-- For a normal-range exact real part, the computed real part is finite and
its absolute error is at most `2^-20 * (|ac|+|bd|)/(c²+d²)`. -/
def DivComponentAccurate : Prop := ∀ z w : ComplexF64,
  isfinite_Complex F64.isfinite z = true → isfinite_Complex F64.isfinite w = true →
  iszero_Complex F64.iszero w = false →
  let q := exactDivRe z w
  q.2.natAbs ≤ q.1.natAbs * 2^1022 →
  q.1.natAbs ≤ (F64.toRat F64.floatmax).1.natAbs * q.2.natAbs →
  let p := ratOf (real_Complex (div_ComplexF64 z w))
  F64.isfinite (real_Complex (div_ComplexF64 z w)) = true ∧
    (p.1 * q.2 - q.1 * p.2).natAbs * 2^20 ≤ exactDivReErrorScale z w * p.2.natAbs

theorem divComponentAccurate_refuted : ¬ DivComponentAccurate := by
  intro h
  have hh := h ⟨f2p1000, Fl64.pzero⟩ ⟨F64.ofBits 3, Fl64.two⟩ (by decide) (by decide) (by decide)
    (by decide) (by decide)
  revert hh
  decide

/-- `Complex{Int}` division by a nonzero divisor never returns a NaN component. -/
def IntDivNoNaN : Prop := ∀ a b : Complex (JInt .i64),
  ¬ (b.re.val = 0 ∧ b.im.val = 0) → isnan_Complex F64.isnan (div_Complex_JInt a b) = false

theorem intDivNoNaN_refuted : ¬ IntDivNoNaN := by
  intro h
  have hh := h ⟨JInt.lit .i64 1, JInt.lit .i64 0⟩ ⟨JInt.typemin .i64, JInt.lit .i64 0⟩ (by decide)
  revert hh
  decide

/-- `z^n` for `z::ComplexF64` and `n::Int` returns normally for every `z` and `n`. -/
def PowIntTotal : Prop := ∀ z : ComplexF64, ∀ n : JInt .i64, jlOk (pow_ComplexF64_Int z n) = true

theorem powIntTotal_refuted : ¬ PowIntTotal := by
  intro h
  have hh := h ⟨Fl64.two, Fl64.pzero⟩ (JInt.typemin .i64)
  revert hh
  decide

open JuliaLean.Reasonable

def DivNoSpuriousNaNReasonable : Prop := ∀ z w : ComplexF64,
  ReasonableF64 z.re → ReasonableF64 z.im → ReasonableF64 w.re → ReasonableF64 w.im →
  isfinite_Complex F64.isfinite z = true → isfinite_Complex F64.isfinite w = true →
  iszero_Complex F64.iszero w = false →
  (exactDivRe z w).1.natAbs ≤ (F64.toRat F64.floatmax).1.natAbs * (exactDivRe z w).2.natAbs →
  F64.isnan (real_Complex (div_ComplexF64 z w)) = false

theorem DivNoSpuriousNaNReasonable_weaken : DivNoSpuriousNaN → DivNoSpuriousNaNReasonable :=
  fun h z w _ _ _ _ => h z w

def IntDivNoNaNReasonable : Prop := ∀ a b : Complex (JInt .i64),
  ReasonableJInt a.re → ReasonableJInt a.im → ReasonableJInt b.re → ReasonableJInt b.im →
  ¬ (b.re.val = 0 ∧ b.im.val = 0) → isnan_Complex F64.isnan (div_Complex_JInt a b) = false

theorem IntDivNoNaNReasonable_weaken : IntDivNoNaN → IntDivNoNaNReasonable :=
  fun h a b _ _ _ _ => h a b

open JuliaLean.Derived.Topic10.Group1 in
private theorem signedDivideBounds {lo hi lo' hi' : Nat} {x y : F64}
    (hx : intInvBounds lo hi x) (hy : intInvBounds lo' hi' y) (hyz : F64.iszero y = false)
    (hl : lo+hi' ≤ 1021) (hh : hi+lo' ≤ 1022) :
    intInvBounds (lo+hi'+1) (hi+lo'+2) (F64.div x y) := by
  have hn := toRat_fst_ne_zero y hy.1 hyz
  have hb := intInvRatDivisionBounds hx.2 hy.2 hn
  rw [Reciprocal.div_raw x y hx.1 hy.1 hyz]
  split
  · apply (intInvRoundBounded _ _ _ _ _ ?_ hl hh).1
    exact ⟨hb.1, by simpa only [Int.natAbs_neg] using hb.2.1,
      fun h => by simpa only [Int.natAbs_neg] using hb.2.2 (by omega)⟩
  · exact (intInvRoundBounded _ _ _ _ _ hb hl hh).1

open JuliaLean.Derived.Topic10.Group1 Scalar.ProofsBits Scalar.ProofMisc in
private theorem mulFiniteSign (x y : F64) (hx : F64.isfinite x = true) (hy : F64.isfinite y = true) :
    F64.signbit (F64.mul x y) = (F64.signbit x != F64.signbit y) := by
  rw [mul_fin x y (finite_not_nan x hx) (finite_not_nan y hy)
    (finite_not_inf x hx) (finite_not_inf y hy)]
  rw [(floatCheckRoundRatClass _ _ _
    (Nat.ne_of_gt (Nat.mul_pos (toRat_den_pos x hx) (toRat_den_pos y hy)))).2]
  split
  · rfl
  · rename_i hprod
    rw [Int.mul_eq_zero, not_or] at hprod
    rw [← intInvRatSign x hx hprod.1, ← intInvRatSign y hy hprod.2]
    by_cases hxn : (F64.toRat x).1 < 0 <;> by_cases hyn : (F64.toRat y).1 < 0
    · simpa [hxn, hyn] using
        (Int.not_lt.mpr (Int.mul_nonneg_of_nonpos_of_nonpos (by omega : (F64.toRat x).1 ≤ 0)
          (by omega : (F64.toRat y).1 ≤ 0)))
    · simpa [hxn, hyn] using Int.mul_neg_of_neg_of_pos hxn (by omega : 0 < (F64.toRat y).1)
    · simpa [hxn, hyn] using Int.mul_neg_of_pos_of_neg (by omega : 0 < (F64.toRat x).1) hyn
    · simpa [hxn, hyn] using
        (Int.not_lt.mpr (Int.mul_nonneg (by omega : 0 ≤ (F64.toRat x).1)
          (by omega : 0 ≤ (F64.toRat y).1)))

open JuliaLean.Derived.Topic10.Group1 Scalar.ProofsBits in
private theorem addSameSignNonzero (x y : F64) (hx : F64.isfinite x = true)
    (hy : F64.isfinite y = true) (hx0 : F64.iszero x = false)
    (hs : F64.signbit x = F64.signbit y) : F64.iszero (F64.add x y) = false := by
  rw [floatUpperAddForm x y hx hy]
  apply Reciprocal.round_nonzero
  · exact Nat.mul_pos (toRat_den_pos x hx) (toRat_den_pos y hy)
  · let X := (F64.toRat x).1 * ((F64.toRat y).2 : Int)
    let Y := (F64.toRat y).1 * ((F64.toRat x).2 : Int)
    have hsum : X.natAbs ≤ (X + Y).natAbs := by
      have hxs := Reciprocal.rational_sign_weak x hx
      have hys := Reciprocal.rational_sign_weak y hy
      cases h : F64.signbit x
      · have hX : 0 ≤ X := Int.mul_nonneg (hxs.2 h) (Int.natCast_nonneg _)
        have hY : 0 ≤ Y := Int.mul_nonneg (hys.2 (hs.symm.trans h)) (Int.natCast_nonneg _)
        rcases Int.natAbs_eq X with h1 | h1 <;>
          rcases Int.natAbs_eq (X+Y) with h2 | h2 <;> omega
      · have hX : X ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (hxs.1 h) (Int.natCast_nonneg _)
        have hY : Y ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (hys.1 (hs.symm.trans h)) (Int.natCast_nonneg _)
        rcases Int.natAbs_eq X with h1 | h1 <;>
          rcases Int.natAbs_eq (X+Y) with h2 | h2 <;> omega
    change _ ≤ (X+Y).natAbs * _
    have hb := Nat.mul_le_mul_right (F64.toRat y).2 (Reciprocal.rational_minimum x hx hx0)
    apply Nat.le_trans _ (Nat.mul_le_mul_right (2^1074) hsum)
    simpa only [X, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hb

open JuliaLean.Derived.Topic10.Group1 Scalar.ProofMisc in
private theorem integerDivideBranch (a b c d : JInt .i64) (hc : c.val ≠ 0) :
    let r := F64.div (F64.ofJInt d) (F64.ofJInt c)
    let den := F64.add (F64.ofJInt c) (F64.mul r (F64.ofJInt d))
    F64.isnan (F64.div (F64.add (F64.ofJInt a) (F64.mul (F64.ofJInt b) r)) den) = false ∧
    F64.isnan (F64.div (F64.add (F64.mul (F64.ofJInt b) r) (F64.ofJInt a)) den) = false ∧
    F64.isnan (F64.div (F64.sub (F64.ofJInt a) (F64.mul (F64.ofJInt b) r)) den) = false ∧
    F64.isnan (F64.div (F64.sub (F64.mul (F64.ofJInt b) r) (F64.ofJInt a)) den) = false := by
  dsimp only
  let A := F64.ofJInt a
  let B := F64.ofJInt b
  let C := F64.ofJInt c
  let D := F64.ofJInt d
  let r := F64.div D C
  let p := F64.mul B r
  let q := F64.mul r D
  let den := F64.add C q
  have hC := intInvIntegerBounds c
  have hD := intInvIntegerBounds d
  have hA := intInvIntegerBounds a
  have hB := intInvIntegerBounds b
  have hc0 : F64.iszero C = false := by
    have hb : floatCheckRatBounds 0 128 c.val 1 := by
      refine ⟨by decide, ?_, ?_⟩
      · simpa only [Nat.one_mul] using Nat.le_of_lt (intInvInputBound c)
      · intro hn
        simp only [Nat.pow_zero, Nat.mul_one]
        omega
    have hz := (intInvRoundBounded c.val 1 0 128 false hb (by decide) (by decide)).2
    exact Bool.eq_false_iff.mpr (fun h => hc (hz.mp (by simpa only [C, intNearestOfJInt_eq, F64.ofInt] using h)))
  have hr : intInvBounds 132 133 r := signedDivideBounds hD hC hc0 (by decide) (by decide)
  have hp : intInvBounds 134 265 p := (intInvMulBounded hB hr (by decide) (by decide)).1
  have hq : intInvBounds 134 265 q := (intInvMulBounded hr hD (by decide) (by decide)).1
  have hs : F64.signbit C = F64.signbit q := by
    dsimp only [q, r]
    rw [mulFiniteSign _ _ hr.1 hD.1, Reciprocal.div_sign _ _ hD.1 hC.1 hc0]
    cases F64.signbit C <;> cases F64.signbit D <;> rfl
  have sumFinite {x y : F64} {lx ly bx by' : Nat}
      (hx : intInvBounds lx bx x) (hy : intInvBounds ly by' y)
      (hbx : bx ≤ 265) (hby : by' ≤ 265) : F64.isfinite (F64.add x y) = true := by
    have bound (z : F64) {l b : Nat} (hz : intInvBounds l b z) (hb : b ≤ 265) :
        (F64.toRat z).1.natAbs ≤ (F64.toRat z).2 * 2^265 :=
      Nat.le_trans hz.2.2.1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb))
    apply floatUpperFiniteOfBits
    exact Nat.lt_trans (floatUpperAddBound x y 265 hx.1 hy.1 (bound x hx hbx)
      (bound y hy hby) (by decide)) (by decide)
  have denf : F64.isfinite den = true := sumFinite hC hq (by decide) (by decide)
  have den0 : F64.iszero den = false := addSameSignNonzero C q hC.1 hq.1 hc0 hs
  have divOk {x : F64} (hx : F64.isfinite x = true) : F64.isnan (F64.div x den) = false :=
    Reciprocal.div_not_nan x den hx (finite_not_nan den denf) den0
  exact ⟨divOk (sumFinite hA hp (by decide) (by decide)),
    divOk (sumFinite hp hA (by decide) (by decide)),
    divOk (show F64.isfinite (F64.sub A p) = true from by
      simpa only [F64.sub, finite_not_nan A hA.1, finite_not_nan p hp.1,
        Bool.false_eq_true, ↓reduceIte] using sumFinite hA (intInvNegBounds hp) (by decide) (by decide)),
    divOk (show F64.isfinite (F64.sub p A) = true from by
      simpa only [F64.sub, finite_not_nan A hA.1, finite_not_nan p hp.1,
        Bool.false_eq_true, ↓reduceIte] using sumFinite hp (intInvNegBounds hA) (by decide) (by decide))⟩

private theorem reasonableAbsInt64 (x : JInt .i64) (hx : ReasonableJInt x) :
    (iabs x).val = (x.val.natAbs : Int) := by
  have hbound : x.val.natAbs ≤ 2147483648 := hx
  by_cases hn : x.val < 0
  · have hb : IntTy.i64.min ≤ -x.val ∧ -x.val ≤ IntTy.i64.max := by
      simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]
      omega
    simp only [iabs, IntTy.signed, hn, decide_true, Bool.and_self, ↓reduceIte,
      jint_neg_val, wrapInt_of_inRange _ _ hb]
    rcases Int.natAbs_eq x.val with h | h <;> omega
  · simp only [iabs, IntTy.signed, hn, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rcases Int.natAbs_eq x.val with h | h <;> omega

theorem intDivNoNaNReasonable_proven : IntDivNoNaNReasonable := by
  intro a b _ _ hbr hbi hb
  simp only [div_Complex_JInt, div_Complex_same, real_Complex, imag_Complex,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, isnan_Complex]
  simp only [decide_eq_true_eq, reasonableAbsInt64 _ hbr, reasonableAbsInt64 _ hbi, Int.ofNat_le]
  by_cases ho : b.re.val.natAbs ≤ b.im.val.natAbs
  · simp only [ho, ↓reduceIte]
    have hr := integerDivideBranch a.im a.re b.im b.re (by omega)
    have hi := integerDivideBranch a.re a.im b.im b.re (by omega)
    rw [hr.2.1, hi.2.2.2]
    rfl
  · simp only [ho, ↓reduceIte]
    have hr := integerDivideBranch a.re a.im b.re b.im (by omega)
    have hi := integerDivideBranch a.im a.re b.re b.im (by omega)
    rw [hr.1, hi.2.2.1]
    rfl

section

open JuliaLean.Derived.Topic10.Group1
open Scalar.ProofsBits Scalar.ProofMisc Scalar.ProofRound Scalar.RoundMono

private def magnitudeBound (b : Nat) (x : F64) : Prop :=
  F64.isfinite x = true ∧ (F64.toRat x).1.natAbs ≤ (F64.toRat x).2 * 2^b

private theorem magnitudeBoundRound (n : Int) (d b : Nat) (s : Bool) (hd : 0 < d) (hb : b ≤ 1022)
    (h : n.natAbs ≤ d*2^b) : magnitudeBound b (F64.roundRat n d s) := by
  have hlog := floatUpperLogBound n.natAbs d b (by omega) h
  change fl2 n.natAbs d ≤ (b : Int) at hlog
  by_cases hn : n = 0
  · rw [roundRat_eq]
    simp only [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hd), hn, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨(intInvZeroBounds 0 b s).1, (intInvZeroBounds 0 b s).2.2.1⟩
  by_cases htiny : fl2 n.natAbs d < -1075
  · rw [roundRat_eq]
    simp only [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hd), beq_eq_false_iff_ne.mpr hn, htiny,
      Bool.false_eq_true, show ¬ fl2 n.natAbs d ≥ 1024 by omega, ↓reduceIte]
    exact ⟨(intInvZeroBounds 0 b _).1, (intInvZeroBounds 0 b _).2.2.1⟩
  let K := gridScale n.natAbs d
  obtain ⟨hf, hkey⟩ := round_grid n d s hn hd (by omega) (by omega)
  have hK : K ≤ b + 1074 := by unfold K gridScale; omega
  have hpow : (2^(b+1074-K) : Nat)*2^K = 2^(b+1074) := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hK]
  have hq : rq (n.natAbs*2^1074) (d*2^K) ≤ 2^(b+1074-K) := by
    have he : rq (2^(b+1074-K)) 1 = 2^(b+1074-K) := by
      rw [rq_exact _ _ (by decide) (Nat.mod_one _), Nat.div_one]
    rw [← he]
    apply rq_rational_monotone _ _ _ _ (Nat.mul_pos hd (Nat.two_pow_pos _)) (by decide)
    have hh := Nat.mul_le_mul_right (2^1074) h
    rw [Nat.mul_assoc d, ← Nat.pow_add, ← hpow] at hh
    simpa only [Nat.mul_one, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hh
  have hkey' : magKey64 (F64.roundRat n d s) ≤ 2^(b+1074) := by
    rw [hkey]
    change rq (n.natAbs*2^1074) (d*2^K) * 2^K ≤ _
    rw [← hpow]
    exact Nat.mul_le_mul_right _ hq
  refine ⟨hf, ?_⟩
  have hrat := congrArg Int.natAbs (key64_rat (F64.roundRat n d s) hf)
  simp only [Int.natAbs_mul, Int.natAbs_natCast, key64_abs] at hrat
  apply Nat.le_of_mul_le_mul_right (c := 2^1074) _ (Nat.two_pow_pos _)
  rw [hrat, Nat.mul_assoc, ← Nat.pow_add]
  simpa only [Nat.mul_comm] using Nat.mul_le_mul_right (F64.toRat (F64.roundRat n d s)).2 hkey'

private theorem reasonableFiniteBounds (x : F64) (hx : F64.isfinite x = true) (h : ReasonableF64 x) :
    intInvBounds 510 511 x := by
  refine ⟨hx, toRat_den_pos x hx, ?_⟩
  rcases h with hh | hz | he
  · simp only [hx, Bool.true_eq_false] at hh
  · rw [(intInvRatZero x hx).mpr hz]
    exact ⟨by simp only [Int.natAbs_zero, Nat.zero_le], fun h => False.elim (h rfl)⟩
  · let f := Fl.ofF64 x
    have hf : f.isfinite = true := (floatCheckFlOfF64Classes x).1.trans hx
    have hEf : f.expField = F64.exponentField x := by
      simp only [f, Fl.expField, Fl.ofF64, floatCheckFlOfBits, F64.exponentField, double]
      change F64.toBits x % 2^64 / 2^52 % 2048 = _
      rw [Nat.mod_eq_of_lt (tb_lt x)]
    have hfield : 513 ≤ F64.exponentField x ∧ F64.exponentField x ≤ 1533 := by
      unfold ReasonableExp at he
      rcases Int.natAbs_eq ((F64.exponentField x : Int) - 1023) with hh | hh <;> omega
    obtain ⟨_, hl, hu⟩ := floatCheckFlNormalRatBounds double f hf (by omega) 510 511
      (by change -(510 : Int) ≤ (f.expField : Int) - 1023; omega)
      (by change (f.expField : Int) - 1023 + 1 ≤ 511; omega)
    change f.toRat.2 ≤ _ at hl
    change f.toRat.1.natAbs ≤ _ at hu
    have hr : f.toRat = F64.toRat x := floatCheckFlOfF64Rat x
    rw [hr] at hl hu
    exact ⟨hu, fun _ => hl⟩

private theorem magnitudeBoundMul {a b : Nat} {x y : F64}
    (hx : magnitudeBound a x) (hy : magnitudeBound b y) (hab : a+b ≤ 1022) :
    magnitudeBound (a+b) (F64.mul x y) := by
  rw [mul_fin x y (finite_not_nan x hx.1) (finite_not_nan y hy.1)
    (finite_not_inf x hx.1) (finite_not_inf y hy.1)]
  apply magnitudeBoundRound _ _ _ _ (Nat.mul_pos (toRat_den_pos x hx.1) (toRat_den_pos y hy.1)) hab
  rw [Int.natAbs_mul, Nat.pow_add]
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul hx.2 hy.2

theorem reasonableMulFinite (x y : F64) (hx : F64.isfinite x = true) (hy : F64.isfinite y = true)
    (hrx : ReasonableF64 x) (hry : ReasonableF64 y) : F64.isfinite (F64.mul x y) = true := by
  have bx := reasonableFiniteBounds x hx hrx
  have by' := reasonableFiniteBounds y hy hry
  exact (magnitudeBoundMul (a := 511) (b := 511) ⟨hx, bx.2.2.1⟩ ⟨hy, by'.2.2.1⟩ (by decide)).1

private theorem magnitudeBoundAdd {b : Nat} {x y : F64}
    (hx : magnitudeBound b x) (hy : magnitudeBound b y) (hb : b+1 ≤ 1022) :
    magnitudeBound (b+1) (F64.add x y) := by
  rw [floatUpperAddForm x y hx.1 hy.1]
  apply magnitudeBoundRound _ _ _ _ (Nat.mul_pos (toRat_den_pos x hx.1) (toRat_den_pos y hy.1)) hb
  have h := Int.natAbs_add_le ((F64.toRat x).1 * ((F64.toRat y).2 : Int))
    ((F64.toRat y).1 * ((F64.toRat x).2 : Int))
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
  have hx' : (F64.toRat x).1.natAbs * (F64.toRat y).2 ≤ (F64.toRat x).2 * (F64.toRat y).2 * 2^b := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul_right (F64.toRat y).2 hx.2
  have hy' : (F64.toRat y).1.natAbs * (F64.toRat x).2 ≤ (F64.toRat x).2 * (F64.toRat y).2 * 2^b := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul_right (F64.toRat x).2 hy.2
  rw [Nat.pow_succ, ← Nat.mul_assoc]
  omega

private theorem magnitudeBoundDiv {b : Nat} {x y : F64}
    (hx : F64.isfinite x = true) (hy : F64.isfinite y = true) (hyz : F64.iszero y = false) (hb : b ≤ 1022)
    (h : (F64.toRat x).1.natAbs*(F64.toRat y).2 ≤
      ((F64.toRat x).2*(F64.toRat y).1.natAbs)*2^b) : magnitudeBound b (F64.div x y) := by
  rw [Reciprocal.div_raw x y hx hy hyz]
  apply magnitudeBoundRound _ _ _ _ (Nat.mul_pos (toRat_den_pos x hx) (by
    have := toRat_fst_ne_zero y hy hyz; omega)) hb
  split <;> simpa only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] using h

private theorem magnitudeBoundWeaken {a b : Nat} {x : F64}
    (h : magnitudeBound a x) (hab : a ≤ b) : magnitudeBound b x :=
  ⟨h.1, Nat.le_trans h.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hab))⟩

private theorem divisionBoundsByLower {lo hi : Nat} {x y : F64}
    (hx : magnitudeBound hi x) (hy : F64.isfinite y = true) (hyz : F64.iszero y = false)
    (hl : (F64.toRat y).2 ≤ (F64.toRat y).1.natAbs * 2^lo) (ht : hi+lo ≤ 1022) :
    magnitudeBound (hi+lo) (F64.div x y) := by
  apply magnitudeBoundDiv hx.1 hy hyz ht
  rw [Nat.pow_add]
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul hx.2 hl

private theorem sumRatLower {lo : Nat} (x y : F64) (hx : F64.isfinite x = true)
    (hy : F64.isfinite y = true) (hs : F64.signbit x = F64.signbit y)
    (hl : (F64.toRat x).2 ≤ (F64.toRat x).1.natAbs * 2^lo) :
    (F64.toRat x).2 * (F64.toRat y).2 ≤
      ((F64.toRat x).1 * ((F64.toRat y).2 : Int) +
        (F64.toRat y).1 * ((F64.toRat x).2 : Int)).natAbs * 2^lo := by
  let X := (F64.toRat x).1 * ((F64.toRat y).2 : Int)
  let Y := (F64.toRat y).1 * ((F64.toRat x).2 : Int)
  have hsum : X.natAbs ≤ (X + Y).natAbs := by
    have hxs := Reciprocal.rational_sign_weak x hx
    have hys := Reciprocal.rational_sign_weak y hy
    cases h : F64.signbit x
    · have hX : 0 ≤ X := Int.mul_nonneg (hxs.2 h) (Int.natCast_nonneg _)
      have hY : 0 ≤ Y := Int.mul_nonneg (hys.2 (hs.symm.trans h)) (Int.natCast_nonneg _)
      rcases Int.natAbs_eq X with h1 | h1 <;> rcases Int.natAbs_eq (X+Y) with h2 | h2 <;> omega
    · have hX : X ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (hxs.1 h) (Int.natCast_nonneg _)
      have hY : Y ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (hys.1 (hs.symm.trans h)) (Int.natCast_nonneg _)
      rcases Int.natAbs_eq X with h1 | h1 <;> rcases Int.natAbs_eq (X+Y) with h2 | h2 <;> omega
  change _ ≤ (X+Y).natAbs * _
  apply Nat.le_trans _ (Nat.mul_le_mul_right (2^lo) hsum)
  simpa only [X, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    using Nat.mul_le_mul_right (F64.toRat y).2 hl

private theorem roundSharpLower (n : Int) (d lo hi : Nat) (s : Bool)
    (hd : 0 < d) (hl : lo ≤ 1022) (hh : hi ≤ 1022)
    (hlo : d ≤ n.natAbs*2^lo) (hhi : n.natAbs ≤ d*2^hi) :
    F64.iszero (F64.roundRat n d s) = false ∧
      (F64.toRat (F64.roundRat n d s)).2 ≤ (F64.toRat (F64.roundRat n d s)).1.natAbs*2^lo := by
  have hn : n ≠ 0 := by
    intro hz
    simp only [hz, Int.natAbs_zero, Nat.zero_mul] at hlo
    omega
  have hqlo := Reciprocal.log_lower n.natAbs d lo (by omega) (by omega) hlo
  have hqhi := floatUpperLogBound n.natAbs d hi (by omega) hhi
  change -(lo : Int) ≤ Fl.floorLog2Rat n.natAbs d at hqlo
  change Fl.floorLog2Rat n.natAbs d ≤ (hi : Int) at hqhi
  let x : Fl double := Fl.roundRat n d s
  obtain ⟨hf, hz, helo, hehi⟩ := floatCheckFlRoundRatNormal double n d s hn (by omega)
    (by change 1 ≤ Fl.floorLog2Rat n.natAbs d + 1023; omega)
    (by change Fl.floorLog2Rat n.natAbs d + 1023 + 1 < 2047; omega)
  change Fl.floorLog2Rat n.natAbs d + 1023 ≤ (x.expField : Int) at helo
  change (x.expField : Int) ≤ Fl.floorLog2Rat n.natAbs d + 1023 + 1 at hehi
  have hr := (floatCheckFlNormalRatBounds double x hf (by omega) lo (hi+2)
    (by change -(lo : Int) ≤ (x.expField : Int) - 1023; omega)
    (by change (x.expField : Int) - 1023 + 1 ≤ ((hi+2 : Nat) : Int); omega)).2.1
  rw [← floatCheckFlToF64RoundRat n d s (by omega), floatCheckFlToF64Rat,
    (floatCheckFlToF64Classes x).2.2.1]
  exact ⟨hz, hr⟩

private theorem orderedCDivFinite (a b c d : F64) (ha : intInvBounds 510 511 a) (hb : intInvBounds 510 511 b)
    (hc : intInvBounds 510 511 c) (hd : intInvBounds 510 511 d) (hc0 : F64.iszero c = false)
    (horder : F64.toBits d % 2^63 ≤ F64.toBits c % 2^63) :
    magnitudeBound 1022 (robust_cdiv1 a b c d).1 := by
  let r := F64.div d c
  let q := F64.mul d r
  let den := F64.add c q
  let t := F64.div F64.one den
  have ha' : magnitudeBound 511 a := ⟨ha.1, ha.2.2.1⟩
  have hb' : magnitudeBound 511 b := ⟨hb.1, hb.2.2.1⟩
  have hc' : magnitudeBound 511 c := ⟨hc.1, hc.2.2.1⟩
  have hd' : magnitudeBound 511 d := ⟨hd.1, hd.2.2.1⟩
  have hr : magnitudeBound 0 r := magnitudeBoundDiv hd.1 hc.1 hc0 (by decide)
    (by simpa only [Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.mul_comm] using
      Reciprocal.magnitude_rat_order d c hd.1 hc.1 horder)
  have hq : magnitudeBound 511 q := magnitudeBoundMul hd' hr (by decide)
  have hden : magnitudeBound 512 den := magnitudeBoundAdd hc' hq (by decide)
  have hcl := hc.2.2.2 (toRat_fst_ne_zero c hc.1 hc0)
  have hs : F64.signbit c = F64.signbit q := by
    dsimp only [q, r]
    rw [mulFiniteSign _ _ hd.1 hr.1, Reciprocal.div_sign _ _ hd.1 hc.1 hc0]
    cases F64.signbit c <;> cases F64.signbit d <;> rfl
  have hdenl : F64.iszero den = false ∧ (F64.toRat den).2 ≤ (F64.toRat den).1.natAbs * 2^510 := by
    dsimp only [den]
    rw [floatUpperAddForm c q hc.1 hq.1]
    have hlo := sumRatLower c q hc.1 hq.1 hs hcl
    apply roundSharpLower _ _ 510 512 _ (Nat.mul_pos hc.2.1 (toRat_den_pos q hq.1))
      (by decide) (by decide) hlo
    have hu := Int.natAbs_add_le ((F64.toRat c).1 * ((F64.toRat q).2 : Int))
      ((F64.toRat q).1 * ((F64.toRat c).2 : Int))
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hu
    have hc' := Nat.mul_le_mul_right (F64.toRat q).2 hc'.2
    have hq' := Nat.mul_le_mul_right (F64.toRat c).2 hq.2
    rw [show 2^512 = (2:Nat)^511*2 by decide, ← Nat.mul_assoc]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at hu hc' hq' ⊢
    omega
  have ht : magnitudeBound 510 t := by
    have h1 : magnitudeBound 0 F64.one := ⟨by decide, by decide⟩
    simpa only [Nat.zero_add] using divisionBoundsByLower h1 hden.1 hdenl.1 hdenl.2 (by decide)
  have hbr : magnitudeBound 511 (F64.mul b r) := magnitudeBoundMul hb' hr (by decide)
  change magnitudeBound 1022 (robust_cdiv2 a b c d r t)
  unfold robust_cdiv2
  simp only [Scale.eq_pzero]
  cases hr0 : F64.iszero r
  · simp only [hr0, Bool.not_false, ↓reduceIte]
    cases hb0 : F64.iszero (F64.mul b r)
    · simp only [hb0, Bool.not_false, ↓reduceIte]
      exact magnitudeBoundMul (magnitudeBoundAdd ha' hbr (by decide)) ht (by decide)
    · simp only [hb0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hat : magnitudeBound 1021 (F64.mul a t) := magnitudeBoundMul ha' ht (by decide)
      have hbt : magnitudeBound 1021 (F64.mul b t) := magnitudeBoundMul hb' ht (by decide)
      exact magnitudeBoundAdd hat (magnitudeBoundMul hbt hr (by decide)) (by decide)
  · simp only [hr0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hd0 : F64.iszero d = true := by
      cases hz : F64.iszero d
      · have hz' := toRat_fst_ne_zero d hd.1 hz
        have hdlo := (intInvRatDivisionBounds hd.2 hc.2 (toRat_fst_ne_zero c hc.1 hc0)).2.2
          (Int.mul_ne_zero hz' (by have := hc.2.1; omega))
        have hn : F64.iszero r = false := by
          dsimp only [r]
          rw [Reciprocal.div_raw d c hd.1 hc.1 hc0]
          apply Reciprocal.round_nonzero
          · exact Nat.mul_pos hd.2.1 (by have := toRat_fst_ne_zero c hc.1 hc0; omega)
          · have hp := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat)) (by decide : 510+511 ≤ 1074)
            have hdlo' := Nat.le_trans hdlo (Nat.mul_le_mul_left _ hp)
            split <;> simpa only [Int.natAbs_neg] using hdlo'
        rw [hn] at hr0
        contradiction
      · rfl
    have hbc := divisionBoundsByLower hb' hc.1 hc0 hcl (by decide)
    have hdMul : magnitudeBound 511 (F64.mul d (F64.div b c)) := by
      rw [Scale.zero_value d hd0, zero_mul_f64 _ _ hbc.1]
      exact ⟨(intInvZeroBounds 0 511 _).1, (intInvZeroBounds 0 511 _).2.2.1⟩
    exact magnitudeBoundMul (magnitudeBoundAdd ha' hdMul (by decide)) ht (by decide)

private theorem cdivFinite (a b c d : F64) (ha : intInvBounds 510 511 a) (hb : intInvBounds 510 511 b)
    (hc : intInvBounds 510 511 c) (hd : intInvBounds 510 511 d)
    (hn : (F64.iszero c && F64.iszero d) = false) :
    magnitudeBound 1022 (cdiv a b c d).1 := by
  unfold cdiv
  by_cases h : F64.le (F64.abs d) (F64.abs c) = true
  · rw [if_pos h]
    have ho := (Reciprocal.abs_le_bits d c hd.1 hc.1).mp h
    have hcz : F64.iszero c = false := by
      apply Bool.eq_false_iff.mpr
      intro hz
      have hdz := (iszero_iff d).mpr (by have := (iszero_iff c).mp hz; omega)
      rw [hz, hdz] at hn
      contradiction
    exact orderedCDivFinite a b c d ha hb hc hd hcz ho
  · rw [if_neg h]
    have ho : F64.toBits c % 2^63 ≤ F64.toBits d % 2^63 := by
      have := mt (Reciprocal.abs_le_bits d c hd.1 hc.1).mpr h
      omega
    have hdz : F64.iszero d = false := by
      apply Bool.eq_false_iff.mpr
      intro hz
      have hcz := (iszero_iff c).mpr (by have := (iszero_iff d).mp hz; omega)
      rw [hcz, hz] at hn
      contradiction
    exact orderedCDivFinite b a d c hb ha hd hc hdz ho

private abbrev divisionHalfOv := F64.mul Fl64.half F64.floatmax
private abbrev divisionTwoUnEps := F64.div (F64.mul F64.floatmin Fl64.two) Fl64.eps
private abbrev divisionBoost := F64.div Fl64.two (F64.mul Fl64.eps Fl64.eps)

private theorem componentScalingBounds (x : F64) (hx : F64.isfinite x = true) (h : ReasonableF64 x) :
    F64.le divisionHalfOv (F64.abs x) = false ∧
      F64.le (F64.abs x) divisionTwoUnEps = F64.iszero x := by
  have he : F64.iszero x = true ∨ 513 ≤ F64.exponentField x ∧ F64.exponentField x ≤ 1533 := by
    rcases h with hf | hz | hb
    · simp only [hx, Bool.true_eq_false] at hf
    · exact Or.inl hz
    · right
      unfold ReasonableExp at hb
      rcases Int.natAbs_eq ((F64.exponentField x : Int) - 1023) with h | h <;> omega
  have hhi : F64.toBits divisionHalfOv % 2^63 = 0x7fdfffffffffffff := by decide
  have hlo : F64.toBits divisionTwoUnEps % 2^63 = 0x0360000000000000 := by decide
  have hH : F64.le divisionHalfOv (F64.abs x) = true ↔
      0x7fdfffffffffffff ≤ F64.toBits x % 2^63 := by
    rw [← show F64.abs divisionHalfOv = divisionHalfOv by decide]
    exact (Reciprocal.abs_le_bits divisionHalfOv x (by decide) hx).trans (by rw [hhi])
  have hL : F64.le (F64.abs x) divisionTwoUnEps = true ↔
      F64.toBits x % 2^63 ≤ 0x0360000000000000 := by
    rw [← show F64.abs divisionTwoUnEps = divisionTwoUnEps by decide]
    exact (Reciprocal.abs_le_bits x divisionTwoUnEps hx (by decide)).trans (by rw [hlo])
  have hbits (he : 513 ≤ F64.exponentField x ∧ F64.exponentField x ≤ 1533) :
      513*2^52 ≤ F64.toBits x % 2^63 ∧ F64.toBits x % 2^63 < 1534*2^52 := by
    simp only [F64.exponentField] at he
    omega
  refine ⟨Bool.eq_false_iff.mpr (fun hh => ?_), Bool.eq_iff_iff.mpr ?_⟩
  · have := hH.mp hh
    rcases he with hz | he
    · have := (iszero_iff x).mp hz
      omega
    · have := (hbits he).2
      omega
  · rw [hL, iszero_iff]
    constructor
    · intro h
      rcases he with hz | he
      · exact (iszero_iff x).mp hz
      · have := (hbits he).1
        omega
    · intro h
      omega

private theorem pairScalingBounds (x y : F64) (hxf : F64.isfinite x = true) (hyf : F64.isfinite y = true)
    (hx : ReasonableF64 x) (hy : ReasonableF64 y) :
    let m := if F64.le (F64.abs y) (F64.abs x) then F64.abs x else F64.abs y
    F64.le divisionHalfOv m = false ∧ F64.le m divisionTwoUnEps = (F64.iszero x && F64.iszero y) := by
  have hx' := componentScalingBounds x hxf hx
  have hy' := componentScalingBounds y hyf hy
  have ho := Reciprocal.abs_le_bits y x hyf hxf
  dsimp only
  by_cases h : F64.le (F64.abs y) (F64.abs x) = true
  · rw [if_pos h, hx'.2]
    refine ⟨hx'.1, ?_⟩
    cases hz : F64.iszero x
    · rfl
    · have hzy := (iszero_iff y).mpr (by have := (iszero_iff x).mp hz; have := ho.mp h; omega)
      simp only [hzy, Bool.and_self]
  · rw [if_neg h, hy'.2]
    refine ⟨hy'.1, ?_⟩
    cases hz : F64.iszero y
    · exact (Bool.and_false _).symm
    · have hzx := (iszero_iff x).mpr (by have := (iszero_iff y).mp hz; have := mt ho.mpr h; omega)
      simp only [hzx, Bool.and_self]

private theorem reasonableCDivFinite (z w : ComplexF64)
    (ha : ReasonableF64 z.re) (hb : ReasonableF64 z.im) (hc : ReasonableF64 w.re) (hd : ReasonableF64 w.im)
    (hz : isfinite_Complex F64.isfinite z = true) (hw : isfinite_Complex F64.isfinite w = true)
    (hw0 : iszero_Complex F64.iszero w = false) :
    F64.isfinite (div_ComplexF64 z w).re = true := by
  have ⟨haf, hbf⟩ := Bool.and_eq_true_iff.mp
    (show (F64.isfinite z.re && F64.isfinite z.im) = true from hz)
  have ⟨hcf, hdf⟩ := Bool.and_eq_true_iff.mp
    (show (F64.isfinite w.re && F64.isfinite w.im) = true from hw)
  have hA := reasonableFiniteBounds _ haf ha
  have hB := reasonableFiniteBounds _ hbf hb
  have hC := reasonableFiniteBounds _ hcf hc
  have hD := reasonableFiniteBounds _ hdf hd
  have hs := pairScalingBounds z.re z.im haf hbf ha hb
  have hd' := pairScalingBounds w.re w.im hcf hdf hc hd
  dsimp only [divisionHalfOv, divisionTwoUnEps] at hs hd'
  change (F64.iszero w.re && F64.iszero w.im) = false at hw0
  have hcdiv := cdivFinite z.re z.im w.re w.im hA hB hC hD hw0
  let ab := if F64.le (F64.abs z.im) (F64.abs z.re) then F64.abs z.re else F64.abs z.im
  let cd := if F64.le (F64.abs w.im) (F64.abs w.re) then F64.abs w.re else F64.abs w.im
  have hinf : ¬ (F64.isinf w.re || F64.isinf w.im) = true := by
    simp only [finite_not_inf _ hcf, finite_not_inf _ hdf, Bool.or_self, Bool.false_eq_true, not_false_eq_true]
  have hdiv : (div_ComplexF64 z w).re =
      (if F64.le divisionHalfOv ab || F64.le ab divisionTwoUnEps ||
          F64.le divisionHalfOv cd || F64.le cd divisionTwoUnEps then
        scaling_cdiv z.re z.im w.re w.im ab cd else cdiv z.re z.im w.re w.im).1 := by
    simp only [div_ComplexF64, reim, real_Complex, imag_Complex, hinf, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hs' : F64.le divisionHalfOv ab = false ∧
      F64.le ab divisionTwoUnEps = (F64.iszero z.re && F64.iszero z.im) := hs
  have hd'' : F64.le divisionHalfOv cd = false ∧ F64.le cd divisionTwoUnEps = false :=
    ⟨hd'.1, hd'.2.trans hw0⟩
  rw [hdiv, hs'.1, hs'.2, hd''.1, hd''.2]
  simp only [Bool.false_or, Bool.or_false]
  by_cases hzz : (F64.iszero z.re && F64.iszero z.im) = true
  · rw [if_pos hzz]
    have hscale : scaleargs_cdiv z.re z.im w.re w.im ab cd =
        (F64.mul z.re divisionBoost, F64.mul z.im divisionBoost, w.re, w.im,
          F64.div F64.one divisionBoost) := by
      unfold scaleargs_cdiv
      have hlow : F64.le ab divisionTwoUnEps = true := hs'.2.trans hzz
      have hhigh : F64.le divisionHalfOv ab = false := hs'.1
      change (let p := if F64.le divisionHalfOv ab then
          (F64.mul z.re Fl64.half, F64.mul z.im Fl64.half, F64.mul F64.one Fl64.two)
        else if F64.le ab divisionTwoUnEps then
          (F64.mul z.re divisionBoost, F64.mul z.im divisionBoost, F64.div F64.one divisionBoost)
        else (z.re, z.im, F64.one)
        let q := if F64.le divisionHalfOv cd then
          (F64.mul w.re Fl64.half, F64.mul w.im Fl64.half, F64.mul p.2.2 Fl64.half)
        else if F64.le cd divisionTwoUnEps then
          (F64.mul w.re divisionBoost, F64.mul w.im divisionBoost, F64.mul p.2.2 divisionBoost)
        else (w.re, w.im, p.2.2)
        (p.1, p.2.1, q.1, q.2.1, q.2.2)) = _
      simp only [hhigh, hlow, hd''.1, hd''.2, Bool.false_eq_true, ↓reduceIte]
    unfold scaling_cdiv
    rw [hscale]
    have hbF : F64.isfinite divisionBoost = true := by decide
    have hsB : magnitudeBound 0 (F64.div F64.one divisionBoost) := ⟨by decide, by decide⟩
    have ⟨hr, hi⟩ := Bool.and_eq_true_iff.mp hzz
    have hbr : intInvBounds 510 511 (F64.mul z.re divisionBoost) := by
      rw [Scale.zero_value z.re hr, zero_mul_f64 _ _ hbF]
      exact intInvZeroBounds _ _ _
    have hbi : intInvBounds 510 511 (F64.mul z.im divisionBoost) := by
      rw [Scale.zero_value z.im hi, zero_mul_f64 _ _ hbF]
      exact intInvZeroBounds _ _ _
    have hscaled := cdivFinite _ _ _ _ hbr hbi hC hD hw0
    exact (magnitudeBoundMul hscaled hsB (by decide)).1
  · rw [if_neg hzz]
    exact hcdiv.1

theorem divNoSpuriousNaNReasonable_proven : DivNoSpuriousNaNReasonable := by
  intro z w ha hb hc hd hz hw hw0 _
  exact finite_not_nan _ (reasonableCDivFinite z w ha hb hc hd hz hw hw0)

private theorem divisionDenominatorRoundoff (c d idealR r q v eps eta : Rat)
    (hEps : 0 ≤ eps) (hSmall : 4 * eps ≤ 1) (hEta : eta ≤ c.abs * eps)
    (hOrder : d.abs ≤ c.abs) (hR : r.abs ≤ 1) (hIdealR : idealR.abs ≤ 1)
    (hRatio : (r - idealR).abs ≤ 2 * idealR.abs * eps)
    (hProduct : (q - d * r).abs ≤ (d * r).abs * eps + eta)
    (hSum : (v - (c + q)).abs ≤ (c + q).abs * eps + eta) :
    (v - (c + d * idealR)).abs ≤ 8 * c.abs * eps := by
  have hProductMag : (d * r).abs ≤ c.abs := by
    rw [rat_abs_mul]
    exact Rat.le_trans
      (by simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left hR Rat.abs_nonneg) hOrder
  have hProductErr : (q - d * r).abs ≤ 2 * (c.abs * eps) := by
    have h := Rat.mul_le_mul_of_nonneg_right hProductMag hEps
    grind
  have hQ : q.abs ≤ 2 * c.abs := by
    have h := rat_abs_add_le (q - d * r) (d * r)
    have he : q - d * r + d * r = q := by grind
    rw [he] at h
    have hs := Rat.mul_le_mul_of_nonneg_left hSmall (Rat.abs_nonneg (x := c))
    have hm : c.abs * (4 * eps) = 4 * (c.abs * eps) := by grind
    rw [hm, Rat.mul_one] at hs
    have hc := Rat.abs_nonneg (x := c)
    grind
  have hSumErr : (v - (c + q)).abs ≤ 4 * (c.abs * eps) := by
    have hCq := rat_abs_add_le c q
    have hCe : (c + q).abs ≤ 3 * c.abs := by grind
    have h := Rat.mul_le_mul_of_nonneg_right hCe hEps
    grind
  have hDiff : (d * r - d * idealR).abs ≤ 2 * (c.abs * eps) := by
    have h := Rat.mul_le_mul_of_nonneg_right hIdealR hEps
    have h' : (r - idealR).abs ≤ 2 * eps := by grind
    have h1 := Rat.mul_le_mul_of_nonneg_left h' (Rat.abs_nonneg (x := d))
    have h2 := Rat.mul_le_mul_of_nonneg_right hOrder (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) hEps)
    have he : d * r - d * idealR = d * (r - idealR) := by grind
    rw [he, rat_abs_mul]
    grind
  have hq := rat_abs_triangle q (d * r) (d * idealR)
  have h := rat_abs_triangle v (c + q) (c + d * idealR)
  have he : c + q - (c + d * idealR) = q - d * idealR := by grind
  rw [he] at h
  grind

open scoped Rat

private theorem fractionMagnitudeLE (n : Int) (d m : Nat) (hd : 0 < d)
    (h : n.natAbs ≤ d * m) : (n /. (d : Int)).abs ≤ (m : Rat) := by
  have hm : (m : Int) /. 1 = (m : Rat) := by
    rw [← Rat.intCast_natCast]
    exact (Rat.mk_eq_divInt (num := (m : Int)) (den := 1) (nz := by decide)
      (c := Nat.coprime_one_right _)).symm
  rw [← hm, abs_divInt_of_pos _ _ (by omega), divInt_le_divInt_of_pos (by omega) (by decide),
    Int.mul_one, Int.mul_comm (m : Int), ← Int.natCast_mul]
  exact Int.ofNat_le.mpr h

private theorem fractionMagnitudeLower (n : Int) (d v : Nat) (hd : 0 < d) (hv : 0 < v)
    (h : d ≤ n.natAbs * v) : 1 /. (v : Int) ≤ (n /. (d : Int)).abs := by
  rw [abs_divInt_of_pos _ _ (by omega), divInt_le_divInt_of_pos (by omega) (by omega),
    Int.one_mul, ← Int.natCast_mul]
  exact Int.ofNat_le.mpr h

private theorem divisionOrderedRatio (c d : F64)
    (hc : intInvBounds 510 511 c) (hd : intInvBounds 510 511 d)
    (hc0 : F64.iszero c = false) (hd0 : F64.iszero d = false)
    (horder : F64.toBits d % 2^63 ≤ F64.toBits c % 2^63) :
    let ideal := exactValue64 d / exactValue64 c
    let r := F64.div d c
    r.isfinite = true ∧ ideal.abs ≤ 1 ∧ (exactValue64 r).abs ≤ 1 ∧
      (exactValue64 r - ideal).abs ≤ 2 * ideal.abs * unitError64 := by
  let ideal := exactValue64 d / exactValue64 c
  let r := F64.div d c
  let den := (F64.toRat d).2 * (F64.toRat c).1.natAbs
  let num := (F64.toRat d).1 * ((F64.toRat c).2 : Int)
  have hc' := toRat_fst_ne_zero c hc.1 hc0
  have hd' := toRat_fst_ne_zero d hd.1 hd0
  have hdp : 0 < den := Nat.mul_pos hd.2.1 (by omega)
  have hnum : num ≠ 0 := Int.mul_ne_zero hd' (by have := hc.2.1; omega)
  have hupper := Reciprocal.magnitude_rat_order d c hd.1 hc.1 horder
  have hI : ideal.abs ≤ 1 := by
    unfold ideal
    rw [Reciprocal.exactValue64_div_form]
    change (((if (F64.toRat c).1 < 0 then -num else num) /. (den : Int))).abs ≤ (1 : Nat)
    apply fractionMagnitudeLE _ _ 1 hdp
    split <;> simpa only [num, den, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast,
      Nat.mul_one, Nat.one_mul, Nat.mul_comm] using hupper
  have hR := magnitudeBoundDiv hd.1 hc.1 hc0 (b := 0) (by decide)
    (by simpa only [Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.mul_comm] using hupper)
  have hF : (exactValue64 r).abs ≤ 1 := by
    exact fractionMagnitudeLE _ _ 1 (toRat_den_pos _ hR.1)
      (by simpa only [Nat.pow_zero] using hR.2)
  have hround := Reciprocal.divWithinRoundoff64 d c hd.1 hc.1 hc0 0 (by decide) hI
  have hLower : 1 /. ((2^1022 : Nat) : Int) ≤ ideal.abs := by
    unfold ideal
    rw [Reciprocal.exactValue64_div_form]
    have hlo : den ≤ num.natAbs * 2^1021 :=
      (intInvRatDivisionBounds hd.2 hc.2 hc').2.2 hnum
    apply fractionMagnitudeLower _ _ _ hdp (Nat.two_pow_pos _)
    have hw := Nat.le_trans hlo
      (Nat.mul_le_mul_left num.natAbs (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat))
        (by decide : 1021 ≤ 1022)))
    split <;> simpa only [Int.natAbs_neg] using hw
  have hsmall : underflowError64 ≤ ideal.abs * unitError64 := by
    have hp : (1 /. ((2^1022 : Nat) : Int)) * unitError64 = underflowError64 := by
      unfold unitError64 underflowError64
      rw [Rat.divInt_mul_divInt, Int.one_mul, ← Int.natCast_mul, ← Nat.pow_add]
    rw [← hp]
    exact Rat.mul_le_mul_of_nonneg_right hLower (by decide)
  refine ⟨hR.1, hI, hF, ?_⟩
  exact Rat.le_trans hround.2 (by
    have h (a b : Rat) : a*b+a*b = 2*a*b := by grind
    rw [← h]
    exact Rat.add_le_add_left.mpr hsmall)

private theorem divisionOrderedDenominator (c d : F64)
    (hc : intInvBounds 510 511 c) (hd : intInvBounds 510 511 d)
    (hc0 : F64.iszero c = false) (hd0 : F64.iszero d = false)
    (horder : F64.toBits d % 2^63 ≤ F64.toBits c % 2^63) :
    let r := F64.div d c
    let v := F64.add c (F64.mul d r)
    let C := exactValue64 c
    let D := exactValue64 d
    v.isfinite = true ∧ (exactValue64 v - (C + D * (D / C))).abs ≤
      8 * C.abs * unitError64 := by
  let C := exactValue64 c
  let D := exactValue64 d
  let r := F64.div d c
  let q := F64.mul d r
  obtain ⟨hrf, hI, hR, hRatio⟩ := divisionOrderedRatio c d hc hd hc0 hd0 horder
  have hmag := Reciprocal.magnitude_rat_order d c hd.1 hc.1 horder
  have hord : D.abs ≤ C.abs := by
    unfold C D exactValue64
    rw [abs_divInt_of_pos _ _ (by have := hd.2.1; omega),
      abs_divInt_of_pos _ _ (by have := hc.2.1; omega),
      divInt_le_divInt_of_pos (by have := hd.2.1; omega) (by have := hc.2.1; omega)]
    have hh := Int.ofNat_le.mpr hmag
    simpa only [Int.natCast_mul, Int.mul_comm] using hh
  have hcUpper : C.abs ≤ ((2^511 : Nat) : Rat) := fractionMagnitudeLE _ _ _ hc.2.1 hc.2.2.1
  have hprodUpper : (D * exactValue64 r).abs ≤ ((2^511 : Nat) : Rat) := by
    rw [rat_abs_mul]
    exact Rat.le_trans (by simpa only [Rat.mul_one] using
      Rat.mul_le_mul_of_nonneg_left hR (Rat.abs_nonneg (x := D))) (Rat.le_trans hord hcUpper)
  have hq := mulWithinRoundoff64 d r hd.1 hrf 511 (by decide) hprodUpper
  have hRB := magnitudeBoundDiv hd.1 hc.1 hc0 (b := 0) (by decide)
    (by simpa only [Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.mul_comm] using hmag)
  have hQB := magnitudeBoundMul ⟨hd.1, hd.2.2.1⟩ hRB (by decide)
  have hqUpper : (exactValue64 q).abs ≤ ((2^511 : Nat) : Rat) :=
    fractionMagnitudeLE _ _ _ (toRat_den_pos _ hQB.1) hQB.2
  have hsumUpper : (C + exactValue64 q).abs ≤ ((2^512 : Nat) : Rat) := by
    have ha : ∀ (a b m : Rat), a ≤ m → b ≤ m → a + b ≤ m + m := by
      intro a b m ha hb
      grind
    have hpow : (((2^511 : Nat) : Rat) + ((2^511 : Nat) : Rat)) = ((2^512 : Nat) : Rat) := by
      rw [← Rat.natCast_add]
    rw [← hpow]
    exact Rat.le_trans (rat_abs_add_le C (exactValue64 q)) (ha _ _ _ hcUpper hqUpper)
  have hv := addWithinRoundoff64 c q hc.1 hq.1 512 (by decide) hsumUpper
  have hCLower : 1 /. ((2^1022 : Nat) : Int) ≤ C.abs := by
    apply fractionMagnitudeLower _ _ _ hc.2.1 (Nat.two_pow_pos _)
    exact Nat.le_trans (hc.2.2.2 (toRat_fst_ne_zero _ hc.1 hc0))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by decide : 510 ≤ 1022)))
  have hEta : underflowError64 ≤ C.abs * unitError64 := by
    have hp : (1 /. ((2^1022 : Nat) : Int)) * unitError64 = underflowError64 := by
      unfold unitError64 underflowError64
      rw [Rat.divInt_mul_divInt, Int.one_mul, ← Int.natCast_mul, ← Nat.pow_add]
    rw [← hp]
    exact Rat.mul_le_mul_of_nonneg_right hCLower (by decide)
  have hEps : 4 * unitError64 ≤ 1 := by
    change (4 /. 1) * (1 /. ((2^52 : Nat) : Int)) ≤ (1 /. 1)
    rw [Rat.divInt_mul_divInt, divInt_le_divInt_of_pos (by decide) (by decide)]
    decide
  exact ⟨hv.1, divisionDenominatorRoundoff C D (D / C) (exactValue64 r) (exactValue64 q)
    (exactValue64 (F64.add c q)) unitError64 underflowError64 (by decide) hEps
    hEta hord hR hI hRatio hq.2 hv.2⟩

end

def DivComponentAccurateReasonable : Prop := ∀ z w : ComplexF64,
  ReasonableF64 z.re → ReasonableF64 z.im → ReasonableF64 w.re → ReasonableF64 w.im →
  isfinite_Complex F64.isfinite z = true → isfinite_Complex F64.isfinite w = true →
  iszero_Complex F64.iszero w = false →
  let q := exactDivRe z w
  q.2.natAbs ≤ q.1.natAbs * 2^1022 →
  q.1.natAbs ≤ (F64.toRat F64.floatmax).1.natAbs * q.2.natAbs →
  let p := ratOf (real_Complex (div_ComplexF64 z w))
  F64.isfinite (real_Complex (div_ComplexF64 z w)) = true ∧
    (p.1 * q.2 - q.1 * p.2).natAbs * 2^20 ≤ exactDivReErrorScale z w * p.2.natAbs

theorem DivComponentAccurateReasonable_weaken : DivComponentAccurate → DivComponentAccurateReasonable :=
  fun h z w _ _ _ _ => h z w

def PowIntTotalReasonable : Prop := ∀ z : ComplexF64, ∀ n : JInt .i64,
  ReasonableF64 z.re → ReasonableF64 z.im → ReasonableJInt n →
  jlOk (pow_ComplexF64_Int z n) = true

theorem PowIntTotalReasonable_weaken : PowIntTotal → PowIntTotalReasonable :=
  fun h z n _ _ _ => h z n

private theorem powerBySquaring_nonnegative {A : Type} (ops : MulOps A) (z : A) (n : JInt .i64)
    (hn : 0 ≤ n.val) : jlOk (power_by_squaring ops z n) = true := by
  unfold power_by_squaring
  by_cases h1 : n.val = 1 <;> by_cases h0 : n.val = 0 <;> by_cases h2 : n.val = 2 <;>
    simp [h1, h0, h2, Int.not_lt.mpr hn, jlOk]

private theorem inverseF64_returns (z : ComplexF64) : ∃ w, inv_ComplexF64 z = .ok w := by
  have hlo : jlOk (F64.sqrt (F64.div F64.floatmin Fl64.two)) = true := by decide
  have hhi : jlOk (F64.sqrt (F64.div F64.floatmax Fl64.two)) = true := by decide
  unfold inv_ComplexF64
  cases h1 : F64.sqrt (F64.div F64.floatmin Fl64.two) with
  | error e => simp [h1, jlOk] at hlo
  | ok lo =>
    cases h2 : F64.sqrt (F64.div F64.floatmax Fl64.two) with
    | error e => simp [h2, jlOk] at hhi
    | ok hi =>
      simp only [bind, pure, Except.bind, Except.pure]
      have closed : ∀ (guard : Prop) [Decidable guard] (a b : ComplexF64),
          ∃ w, (if guard then Except.ok a else Except.ok b : Jl ComplexF64) = .ok w := by
        intro guard _ a b
        by_cases h : guard
        · exact ⟨a, by rw [if_pos h]⟩
        · exact ⟨b, by rw [if_neg h]⟩
      have tail : ∀ (g h : Prop) [Decidable g] [Decidable h] (a b c : ComplexF64),
          ∃ w, (if g then Except.ok a else if h then Except.ok b else Except.ok c : Jl ComplexF64) = .ok w := by
        intro g h _ _ a b c
        by_cases hg : g
        · exact ⟨a, by rw [if_pos hg]⟩
        · rw [if_neg hg]
          exact closed h b c
      dsimp only [reim]
      exact tail _ _ _ _ _

theorem powIntTotalReasonable_proven : PowIntTotalReasonable := by
  intro z n _ _ hn
  by_cases hs : 0 ≤ n.val
  · simpa only [pow_ComplexF64_Int, pow_ComplexFloat_Integer, hs, ↓reduceIte] using
      powerBySquaring_nonnegative ops_ComplexF64 z n hs
  · have hin : IntTy.i64.min ≤ -n.val ∧ -n.val ≤ IntTy.i64.max := by
      have habs : n.val.natAbs ≤ 2147483648 := hn
      simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]
      omega
    have hneg : 0 ≤ (-n).val := by
      rw [jint_neg_val, wrapInt_of_inRange _ _ hin]
      omega
    obtain ⟨w, hw⟩ := inverseF64_returns z
    simpa only [pow_ComplexF64_Int, pow_ComplexFloat_Integer, hs, ↓reduceIte, hw, bind, Except.bind] using
      powerBySquaring_nonnegative ops_ComplexF64 w (-n) hneg

/-- When every product, difference and sum in `z*w + x` is exact, `muladd(z, w, x) == z*w + x`. -/
def MuladdExact : Prop := ∀ z w x : ComplexF64,
  exactMul z.re w.re = true → exactMul z.im w.im = true →
  exactMul z.re w.im = true → exactMul z.im w.re = true →
  exactAdd (F64.mul z.re w.re) (F64.mul z.im w.im) (-1) = true →
  exactAdd (F64.mul z.re w.im) (F64.mul z.im w.re) 1 = true →
  exactAdd (real_Complex (mul_Complex F64.mul F64.sub F64.add z w)) x.re 1 = true →
  exactAdd (imag_Complex (mul_Complex F64.mul F64.sub F64.add z w)) x.im 1 = true →
  eq_Complex F64.eq
    (muladd_Complex_Complex_Complex F64.muladd F64.neg z w x)
    (add_Complex F64.add (mul_Complex F64.mul F64.sub F64.add z w) x) = true

theorem muladdExact_refuted : ¬ MuladdExact := by
  intro h
  have hh := h ⟨f2p30, f2p30⟩ ⟨f2p30, f2p30⟩ ⟨F64.one, Fl64.pzero⟩ (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  revert hh
  decide


private theorem numerical_f49_reasonable : ReasonableF64 f49 := by
  right
  right
  decide

private theorem numerical_f2p30_reasonable : ReasonableF64 f2p30 := by
  right
  right
  decide

private theorem numerical_one_reasonable : ReasonableF64 F64.one := by
  right
  right
  decide

private theorem numerical_pzero_reasonable : ReasonableF64 Fl64.pzero := by
  right
  left
  decide

def DivRealDivisorReasonable : Prop := ∀ z : ComplexF64, ∀ x : F64,
  ReasonableF64 z.re → ReasonableF64 z.im → ReasonableF64 x →
  isfinite_Complex F64.isfinite z = true → F64.isfinite x = true →
  F64.iszero x = false →
  isequal_Complex F64.isequal (div_ComplexF64 z ⟨x, Fl64.pzero⟩)
    (div_Complex_Real F64.div z x) = true

theorem DivRealDivisorReasonable_weaken :
    DivRealDivisor → DivRealDivisorReasonable := by
  intro h z x _ _ _ hz hx hx0
  apply h z x hz hx hx0

theorem DivRealDivisorReasonable_refuted : ¬ DivRealDivisorReasonable := by
  intro h
  have hh := h ⟨f49, Fl64.pzero⟩ f49
    numerical_f49_reasonable numerical_pzero_reasonable numerical_f49_reasonable
    (by decide) (by decide) (by decide)
  revert hh
  decide

def MuladdExactReasonable : Prop := ∀ z w x : ComplexF64,
  ReasonableF64 z.re → ReasonableF64 z.im →
  ReasonableF64 w.re → ReasonableF64 w.im →
  ReasonableF64 x.re → ReasonableF64 x.im →
  exactMul z.re w.re = true → exactMul z.im w.im = true →
  exactMul z.re w.im = true → exactMul z.im w.re = true →
  exactAdd (F64.mul z.re w.re) (F64.mul z.im w.im) (-1) = true →
  exactAdd (F64.mul z.re w.im) (F64.mul z.im w.re) 1 = true →
  exactAdd (real_Complex (mul_Complex F64.mul F64.sub F64.add z w)) x.re 1 = true →
  exactAdd (imag_Complex (mul_Complex F64.mul F64.sub F64.add z w)) x.im 1 = true →
  eq_Complex F64.eq
    (muladd_Complex_Complex_Complex F64.muladd F64.neg z w x)
    (add_Complex F64.add (mul_Complex F64.mul F64.sub F64.add z w) x) = true

theorem MuladdExactReasonable_weaken : MuladdExact → MuladdExactReasonable := by
  intro h z w x _ _ _ _ _ _ hrr hii hri hir hr hi hxr hxi
  apply h z w x hrr hii hri hir hr hi hxr hxi

theorem MuladdExactReasonable_refuted : ¬ MuladdExactReasonable := by
  intro h
  have hh := h ⟨f2p30, f2p30⟩ ⟨f2p30, f2p30⟩ ⟨F64.one, Fl64.pzero⟩
    numerical_f2p30_reasonable numerical_f2p30_reasonable
    numerical_f2p30_reasonable numerical_f2p30_reasonable
    numerical_one_reasonable numerical_pzero_reasonable
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  revert hh
  decide

end JuliaLean.Proofs.base.complex
