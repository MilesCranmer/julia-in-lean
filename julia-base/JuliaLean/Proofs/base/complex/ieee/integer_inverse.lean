import JuliaLean.Proofs.base.complex.ieee.scaled_squares

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

section

set_option linter.unusedSimpArgs false

-- IntegerInversePart
namespace JuliaLean.Derived.Topic10.Group1

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.base.complex
open JuliaLean.base.complex.Models1Group19
open JuliaLean.Proofs.base.complex JuliaLean.Proofs.base.complex.Models1Group19
open Scalar.ProofsBits Scalar.ProofMisc Scalar.IntSource

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false

theorem intInvInputBound {t : IntTy} (x : JInt t) : x.val.natAbs < 2^128 := by
  have hl := x.property.1
  have hu := x.property.2
  cases t <;> simp only [IntTy.min, IntTy.max, IntTy.bits, IntTy.signed,
    Bool.false_eq_true, ↓reduceIte] at hl hu <;>
    rcases Int.natAbs_eq x.val with h | h <;> omega

theorem intInvAbsOfSignFalse (x : F64) (hs : F64.signbit x = false) : F64.abs x = x := by
  apply f64_ext
  rw [tb_abs, Nat.mod_eq_of_lt ((signbit_f x).mp hs)]

theorem intInvOfIntAbs (n : Int) (hn : n.natAbs < 2^128) :
    F64.abs (F64.ofInt n) = F64.roundRat (n.natAbs : Int) 1 false := by
  have habs := intInvAbsOfSignFalse _ (roundRat_nat64_finite_sign n.natAbs hn).2
  rcases Int.natAbs_eq n with h | h
  · exact (congrArg (fun v : Int => F64.abs (F64.roundRat v 1 false)) h).trans habs
  · exact (congrArg (fun v : Int => F64.abs (F64.roundRat v 1 false)) h).trans
      ((abs_roundRat_neg _ _ false false).trans habs)

theorem intInvPackedBits (q : Nat) (k : Int) (hqlo : 2^52 ≤ q) (hqhi : q ≤ 2^53)
    (hklo : -52 ≤ k) (hkhi : k ≤ 75) :
    1023*2^52 ≤ F64.toBits (pk false q k) ∧
      F64.toBits (pk false q k) < 1152*2^52 := by
  by_cases hq : q < 2^53
  · rw [pk_norm false q k hqlo hq (by omega) (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, tb_ofBits]
    have hElo : 1023 ≤ (k+1075).toNat := by omega
    have hEhi : (k+1075).toNat ≤ 1150 := by omega
    omega
  · have heq : q = 2^53 := by omega
    subst q
    have hpk : pk false (2^53) k = F64.ofBits ((k+1076).toNat*2^52) := by
      unfold pk
      simp only [show (2^53 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
        Nat.le_refl, show 2^53/2 = 2^52 by decide,
        show ¬ (k+1+1075 ≥ 2047) by omega, Nat.lt_irrefl, Nat.sub_self, Nat.add_zero,
        Nat.zero_add]
      congr 2
      omega
    rw [hpk, tb_ofBits]
    have hElo : 1024 ≤ (k+1076).toNat := by omega
    have hEhi : (k+1076).toNat ≤ 1151 := by omega
    omega

theorem intInvNatBits (n : Nat) (hn0 : n ≠ 0) (hn : n < 2^128) :
    1023*2^52 ≤ F64.toBits (F64.roundRat (n : Int) 1 false) ∧
      F64.toBits (F64.roundRat (n : Int) 1 false) < 1152*2^52 := by
  have hlog : n.log2 ≤ 127 := by have := (Nat.log2_lt hn0).mpr hn; omega
  rw [roundRat_nat64_normal n (by omega) (by omega)]
  have hq := rounded_nat_significand_bounds n (by omega)
  exact intInvPackedBits _ _ hq.1 hq.2 (by omega) (by omega)

theorem intInvIntegerAbsBits {t : IntTy} (x : JInt t) :
    F64.toBits (F64.abs (F64.ofJInt x)) < 1152*2^52 ∧
      (x.val ≠ 0 → 1023*2^52 ≤ F64.toBits (F64.abs (F64.ofJInt x))) ∧
      (F64.iszero (F64.ofJInt x) = true ↔ x.val = 0) := by
  rw [intNearestOfJInt_eq, intInvOfIntAbs _ (intInvInputBound x)]
  by_cases hz : x.val = 0
  · simp only [hz, Int.natAbs_zero]
    exact ⟨by decide, fun h => False.elim (h rfl), by decide⟩
  · have hh := intInvNatBits x.val.natAbs (by omega) (intInvInputBound x)
    refine ⟨hh.2, fun _ => hh.1, ?_⟩
    rw [iszero_iff, ← tb_abs, intInvOfIntAbs _ (intInvInputBound x)]
    constructor
    · intro h
      omega
    · intro h
      exact False.elim (hz h)

theorem intInvAbsCompare (x y : F64) (hx : F64.toBits x < 1152*2^52)
    (hy : F64.toBits y < 1152*2^52) :
    (F64.lt x y = true ↔ F64.toBits x < F64.toBits y) ∧
      (F64.le x y = true ↔ F64.toBits x ≤ F64.toBits y) := by
  have hnx : F64.isnan x = false := by rw [isnan_f]; omega
  have hny : F64.isnan y = false := by rw [isnan_f]; omega
  have hsx : F64.signbit x = false := (signbit_f x).mpr (by omega)
  have hsy : F64.signbit y = false := (signbit_f y).mpr (by omega)
  constructor
  · rw [lt_iff]
    omega
  · unfold F64.le
    simp only [Bool.or_eq_true, lt_iff, eq_iff]
    omega

theorem intInvRangeBits (x : F64) (hxlo : 1023*2^52 ≤ F64.toBits x)
    (hxhi : F64.toBits x < 1152*2^52) :
    F64.le floatCheckLo x = true ∧ F64.le x floatCheckHi = true := by
  have hx : F64.toBits x < 2^64 := tb_lt x
  unfold F64.le
  simp only [Bool.or_eq_true, lt_iff, eq_iff]
  change (_ ∨ _) ∧ (_ ∨ _)
  have hl : F64.toBits floatCheckLo = 0x1ff6a09e667f3bcd := by decide
  have hh : F64.toBits floatCheckHi = 0x5fe6a09e667f3bcc := by decide
  rw [hl, hh]
  constructor <;> left <;> omega

theorem intInvSelectedRange {t : IntTy} (z : Complex (JInt t))
    (hn : z.re.val ≠ 0 ∨ z.im.val ≠ 0) :
    let c := F64.ofJInt z.re
    let d := F64.ofJInt z.im
    let cd := if F64.lt (F64.abs d) (F64.abs c) then F64.abs c else F64.abs d
    F64.le floatCheckLo cd = true ∧ F64.le cd floatCheckHi = true := by
  dsimp only
  have hc := intInvIntegerAbsBits z.re
  have hd := intInvIntegerAbsBits z.im
  by_cases hlt : F64.lt (F64.abs (F64.ofJInt z.im)) (F64.abs (F64.ofJInt z.re)) = true
  · simp only [hlt, ↓reduceIte]
    apply intInvRangeBits _ ?_ hc.1
    have hh := (intInvAbsCompare _ _ hd.1 hc.1).1.mp hlt
    rcases hn with hn | hn
    · exact hc.2.1 hn
    · have := hd.2.1 hn
      omega
  · simp only [hlt, ↓reduceIte]
    apply intInvRangeBits _ ?_ hd.1
    have hh : F64.toBits (F64.abs (F64.ofJInt z.re)) ≤ F64.toBits (F64.abs (F64.ofJInt z.im)) := by
      have ht := mt (intInvAbsCompare _ _ hd.1 hc.1).1.mpr hlt
      omega
    rcases hn with hn | hn
    · have := hc.2.1 hn
      omega
    · exact hd.2.1 hn
def intInvBounds (lo hi : Nat) (x : F64) : Prop :=
  F64.isfinite x = true ∧ floatCheckRatBounds lo hi (F64.toRat x).1 (F64.toRat x).2

theorem intInvZeroBounds (lo hi : Nat) (s : Bool) : intInvBounds lo hi (F64.zero s) := by
  refine ⟨by cases s <;> decide, ?_⟩
  rw [Scalar.ProofsBits.toRat_zero]
  refine ⟨Nat.two_pow_pos _, ?_, ?_⟩
  · exact Nat.zero_le _
  · intro h
    exact False.elim (h rfl)

theorem intInvRoundBounded (n : Int) (d lo hi : Nat) (s : Bool)
    (hb : floatCheckRatBounds lo hi n d) (hl : lo ≤ 1021) (hh : hi ≤ 1022) :
    intInvBounds (lo+1) (hi+2) (F64.roundRat n d s) ∧
      (F64.iszero (F64.roundRat n d s) = true ↔ n = 0) := by
  by_cases hz : n = 0
  · have hd : (d == 0) = false := beq_eq_false_iff_ne.mpr (by have := hb.1; omega)
    have hr : F64.roundRat n d s = F64.zero s := by
      rw [roundRat_eq]
      simp only [hd, hz, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    rw [hr]
    refine ⟨intInvZeroBounds _ _ s, ?_⟩
    have hs : F64.iszero (F64.zero s) = true := by cases s <;> decide
    simp only [hs, hz]
  · have hfloor := floatCheckFloorLogBounds n.natAbs d lo hi (by omega)
      (by have := hb.1; omega) (hb.2.2 hz) hb.2.1
    have hr := floatCheckFlRoundRatBounded double n d lo hi s hb
      (by change lo+2 ≤ 1023; omega) (by change hi+1023+1 < 2047; omega)
    rw [← floatCheckFlToF64RoundRat n d s (by omega)]
    unfold intInvBounds
    rw [(floatCheckFlToF64Classes (Fl.roundRat n d s : Fl double)).1,
      floatCheckFlToF64Rat,
      (floatCheckFlToF64Classes (Fl.roundRat n d s : Fl double)).2.2.1]
    exact hr

theorem intInvRatZero (x : F64) (hx : F64.isfinite x = true) :
    (F64.toRat x).1 = 0 ↔ F64.iszero x = true := by
  have h := floatCheckFlRatZeroIff double (Fl.ofF64 x)
    ((floatCheckFlOfF64Classes x).1.trans hx)
  rw [floatCheckFlOfF64Rat, (floatCheckFlOfF64Classes x).2.2.1] at h
  exact h

theorem intInvRatSign (x : F64) (hx : F64.isfinite x = true) (hn : (F64.toRat x).1 ≠ 0) :
    decide ((F64.toRat x).1 < 0) = F64.signbit x := by
  have h := floatCheckFlRatSign double (Fl.ofF64 x)
    ((floatCheckFlOfF64Classes x).1.trans hx)
    (by rw [floatCheckFlOfF64Rat]; exact hn)
  rw [floatCheckFlOfF64Rat, (floatCheckFlOfF64Classes x).2.2.2.1] at h
  exact h

theorem intInvIntegerBounds {t : IntTy} (x : JInt t) : intInvBounds 1 130 (F64.ofJInt x) := by
  rw [intNearestOfJInt_eq]
  apply (intInvRoundBounded x.val 1 0 128 false ?_ (by decide) (by decide)).1
  refine ⟨by decide, ?_, ?_⟩
  · simp only [Nat.one_mul]
    exact Nat.le_of_lt (intInvInputBound x)
  · intro hz
    simp only [Nat.pow_zero, Nat.mul_one]
    omega

theorem intInvIntegerSign {t : IntTy} (x : JInt t) :
    F64.signbit (F64.ofJInt x) = decide (x.val < 0) := by
  rw [intNearestOfJInt_eq]
  have h := (floatCheckRoundRatClass x.val 1 false (by decide)).2
  by_cases hz : x.val = 0
  · rw [hz]
    rfl
  · simpa only [hz, ↓reduceIte, F64.ofInt] using h

theorem intInvAbsFields (x : F64) :
    F64.isfinite (F64.abs x) = F64.isfinite x ∧
      F64.exponentField (F64.abs x) = F64.exponentField x ∧
      F64.fraction (F64.abs x) = F64.fraction x ∧
      F64.signbit (F64.abs x) = false := by
  have ht := tb_lt x
  have he : F64.exponentField (F64.abs x) = F64.exponentField x := by
    simp only [F64.exponentField, tb_abs]
    omega
  have hf : F64.fraction (F64.abs x) = F64.fraction x := by
    simp only [F64.fraction, tb_abs]
    omega
  refine ⟨by simp only [F64.isfinite, he], he, hf, ?_⟩
  rw [signbit_f, tb_abs]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem intInvAbsRat (x : F64) :
    (F64.toRat (F64.abs x)).1.natAbs = (F64.toRat x).1.natAbs ∧
      (F64.toRat (F64.abs x)).2 = (F64.toRat x).2 := by
  obtain ⟨hfin, he, hf, hs⟩ := intInvAbsFields x
  unfold F64.toRat
  rw [hfin, he, hf, hs]
  cases h : F64.isfinite x
  · simp only [h, Bool.not_false, ↓reduceIte, and_self]
  · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    generalize F64.fraction x + (if F64.exponentField x == 0 then 0 else 2^52) = m
    generalize (if F64.exponentField x == 0 then (-1074 : Int) else (F64.exponentField x : Int)-1075) = p
    cases F64.signbit x <;> by_cases hp : p ≥ 0 <;>
      simp only [hp, Bool.false_eq_true, ↓reduceIte, Int.natAbs_mul,
        Int.natAbs_neg, Int.natAbs_natCast, and_self]

theorem intInvAbsBounds {lo hi : Nat} {x : F64} (hx : intInvBounds lo hi x) :
    intInvBounds lo hi (F64.abs x) := by
  refine ⟨(intInvAbsFields x).1.trans hx.1, ?_⟩
  have hr := intInvAbsRat x
  refine ⟨?_, ?_, ?_⟩
  · rw [hr.2]
    exact hx.2.1
  · rw [hr.1, hr.2]
    exact hx.2.2.1
  · intro hn
    rw [hr.1, hr.2]
    apply hx.2.2.2
    intro hz
    have h : (F64.toRat (F64.abs x)).1.natAbs = 0 := by rw [hr.1, hz]; rfl
    exact hn (Int.natAbs_eq_zero.mp h)

theorem intInvNegBounds {lo hi : Nat} {x : F64} (hx : intInvBounds lo hi x) :
    intInvBounds lo hi (F64.neg x) := by
  refine ⟨(JuliaLean.Proofs.base.complex.isfinite_neg x).trans hx.1, ?_⟩
  rw [JuliaLean.Proofs.base.complex.toRat_neg]
  refine ⟨hx.2.1, ?_, ?_⟩
  · simpa only [Int.natAbs_neg] using hx.2.2.1
  · intro hn
    rw [Int.natAbs_neg]
    exact hx.2.2.2 (by omega)

theorem intInvMulBounded {lo hi lo' hi' : Nat} {x y : F64}
    (hx : intInvBounds lo hi x) (hy : intInvBounds lo' hi' y)
    (hl : lo+lo' ≤ 1021) (hh : hi+hi' ≤ 1022) :
    intInvBounds (lo+lo'+1) (hi+hi'+2) (F64.mul x y) ∧
      (F64.iszero (F64.mul x y) = true ↔ F64.iszero x = true ∨ F64.iszero y = true) := by
  rw [mul_fin x y (finite_not_nan x hx.1) (finite_not_nan y hy.1)
    (finite_not_inf x hx.1) (finite_not_inf y hy.1)]
  have h := intInvRoundBounded _ _ (lo+lo') (hi+hi') (F64.signbit x != F64.signbit y)
    (floatCheckRatBoundsMul hx.2 hy.2) hl hh
  refine ⟨h.1, ?_⟩
  rw [h.2, Int.mul_eq_zero, intInvRatZero x hx.1, intInvRatZero y hy.1]
theorem intInvRatDivisionBounds {lo hi lo' hi' : Nat} {n m : Int} {d e : Nat}
    (hn : floatCheckRatBounds lo hi n d) (hm : floatCheckRatBounds lo' hi' m e) (hm0 : m ≠ 0) :
    floatCheckRatBounds (lo+hi') (hi+lo') (n*(e : Int)) (d*m.natAbs) := by
  have hmabs : 0 < m.natAbs := by omega
  refine ⟨Nat.mul_pos hn.1 hmabs, ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.pow_add]
    calc
      n.natAbs * e ≤ (d*2^hi)*e := Nat.mul_le_mul_right _ hn.2.1
      _ ≤ (d*2^hi)*(m.natAbs*2^lo') := Nat.mul_le_mul_left _ (hm.2.2 hm0)
      _ = d*m.natAbs*(2^hi*2^lo') := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  · intro hn0
    have hn0' : n ≠ 0 := by intro h; apply hn0; rw [h, Int.zero_mul]
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.pow_add]
    calc
      d*m.natAbs ≤ (n.natAbs*2^lo)*m.natAbs := Nat.mul_le_mul_right _ (hn.2.2 hn0')
      _ ≤ (n.natAbs*2^lo)*(e*2^hi') := Nat.mul_le_mul_left _ hm.2.1
      _ = n.natAbs*e*(2^lo*2^hi') := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem intInvDivPositive {lo hi lo' hi' : Nat} {x y : F64}
    (hx : intInvBounds lo hi x) (hy : intInvBounds lo' hi' y)
    (hys : F64.signbit y = false) (hyz : F64.iszero y = false)
    (hl : lo+hi' ≤ 1021) (hh : hi+lo' ≤ 1022) :
    intInvBounds (lo+hi'+1) (hi+lo'+2) (F64.div x y) ∧
      (F64.iszero (F64.div x y) = true ↔ F64.iszero x = true) ∧
      F64.signbit (F64.div x y) = F64.signbit x := by
  have hnz : (F64.toRat y).1 ≠ 0 := by
    intro h
    have hz := (intInvRatZero y hy.1).mp h
    rw [hyz] at hz
    contradiction
  have hnpos : 0 < (F64.toRat y).1 := by
    have h := floatCheckPositiveNumerator y hys
    omega
  have he : 0 < ((F64.toRat y).2 : Int) := by have := hy.2.1; omega
  have hnumz : (F64.toRat x).1 * ((F64.toRat y).2 : Int) = 0 ↔ (F64.toRat x).1 = 0 := by
    rw [Int.mul_eq_zero]
    omega
  have hnums : decide ((F64.toRat x).1 * ((F64.toRat y).2 : Int) < 0) =
      decide ((F64.toRat x).1 < 0) := by
    apply decide_eq_decide.mpr
    constructor
    · intro h
      by_cases hn : (F64.toRat x).1 < 0
      · exact hn
      · have hp := Int.mul_nonneg (show 0 ≤ (F64.toRat x).1 by omega) (show 0 ≤ ((F64.toRat y).2 : Int) by omega)
        omega
    · intro h
      exact Int.mul_neg_of_neg_of_pos h he
  have hdiv : F64.div x y = F64.roundRat
      ((F64.toRat x).1*((F64.toRat y).2 : Int))
      ((F64.toRat x).2*(F64.toRat y).1.natAbs) (F64.signbit x) := by
    unfold F64.div
    simp only [finite_not_nan x hx.1, finite_not_nan y hy.1,
      finite_not_inf x hx.1, finite_not_inf y hy.1, hyz, hys,
      Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, show ¬ ((F64.toRat y).1 < 0) by omega,
      Bool.bne_false]
  rw [hdiv]
  have hr := intInvRoundBounded _ _ (lo+hi') (hi+lo') (F64.signbit x)
    (intInvRatDivisionBounds hx.2 hy.2 hnz) hl hh
  refine ⟨hr.1, ?_, ?_⟩
  · rw [hr.2, hnumz, intInvRatZero x hx.1]
  · have hd : (F64.toRat x).2*(F64.toRat y).1.natAbs ≠ 0 := by
      have := Nat.mul_pos hx.2.1 (show 0 < (F64.toRat y).1.natAbs by omega)
      omega
    rw [(floatCheckRoundRatClass _ _ _ hd).2]
    split
    · rfl
    · rename_i h
      rw [hnums]
      exact intInvRatSign x hx.1 (by intro h0; apply h; rw [h0, Int.zero_mul])

theorem intInvDenominator (c d : F64) (hc : intInvBounds 1 130 c)
    (hd : intInvBounds 1 130 d) (hcn : F64.iszero c = false) :
    let den := F64.muladd c c (F64.mul d d)
    intInvBounds 4 265 den ∧ F64.iszero den = false ∧ F64.signbit den = false := by
  let z := F64.mul d d
  have hz : intInvBounds 3 262 z := (intInvMulBounded hd hd (by decide) (by decide)).1
  have hzs : F64.signbit z = false := (floatCheckSquareClass d).2 (finite_not_nan d hd.1)
  have hzn : 0 ≤ (F64.toRat z).1 := floatCheckPositiveNumerator z hzs
  have hcnz : (F64.toRat c).1 ≠ 0 := by
    intro h
    have hz := (intInvRatZero c hc.1).mp h
    rw [hcn] at hz
    contradiction
  have hsqn : 0 ≤ (F64.toRat c).1*(F64.toRat c).1 := by
    by_cases hs : 0 ≤ (F64.toRat c).1
    · exact Int.mul_nonneg hs hs
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hsqp : 0 < (F64.toRat c).1*(F64.toRat c).1 := by
    have hsqne : (F64.toRat c).1*(F64.toRat c).1 ≠ 0 := Int.mul_ne_zero hcnz hcnz
    omega
  have he : 0 < ((F64.toRat z).2 : Int) := by have := hz.2.1; omega
  have hnumpos : 0 < (F64.toRat c).1*(F64.toRat c).1*((F64.toRat z).2 : Int) +
      (F64.toRat z).1*(((F64.toRat c).2*(F64.toRat c).2 : Nat) : Int) := by
    have h1 := Int.mul_pos hsqp he
    have h2 := Int.mul_nonneg hzn (Int.natCast_nonneg ((F64.toRat c).2*(F64.toRat c).2))
    omega
  have hbcc : floatCheckRatBounds 3 262 ((F64.toRat c).1*(F64.toRat c).1)
      ((F64.toRat c).2*(F64.toRat c).2) :=
    floatCheckRatBoundsWeaken (floatCheckRatBoundsMul hc.2 hc.2) (by decide) (by decide)
  have hbn := floatCheckRatBoundsAdd hbcc hz.2 hsqn hzn
  have hden : F64.muladd c c z = F64.roundRat
      ((F64.toRat c).1*(F64.toRat c).1*((F64.toRat z).2 : Int) +
        (F64.toRat z).1*(((F64.toRat c).2*(F64.toRat c).2 : Nat) : Int))
      ((F64.toRat c).2*(F64.toRat c).2*(F64.toRat z).2) false := by
    unfold F64.muladd F64.fma
    simp only [finite_not_nan c hc.1, finite_not_nan z hz.1,
      finite_not_inf c hc.1, finite_not_inf z hz.1, Bool.false_and, Bool.and_false,
      Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
  change intInvBounds 4 265 (F64.muladd c c z) ∧
    F64.iszero (F64.muladd c c z) = false ∧ F64.signbit (F64.muladd c c z) = false
  rw [hden]
  have hr := intInvRoundBounded _ _ 3 263 false hbn (by decide) (by decide)
  refine ⟨hr.1, ?_, ?_⟩
  · apply Bool.eq_false_iff.mpr
    intro hz
    have := hr.2.mp hz
    omega
  · rw [(floatCheckRoundRatClass _ _ false (by have := hbn.1; omega)).2]
    simp only [show ¬ ((F64.toRat c).1*(F64.toRat c).1*((F64.toRat z).2 : Int) +
        (F64.toRat z).1*(((F64.toRat c).2*(F64.toRat c).2 : Nat) : Int) = 0) by omega,
      ↓reduceIte]
    apply decide_eq_false_iff_not.mpr
    omega
theorem intInvIntegerResult {t : IntTy} (z : Complex (JInt t))
    (hn : z.re.val ≠ 0 ∨ z.im.val ≠ 0) :
    ∃ w : ComplexF64, inverseInt z = .ok w ∧
      intInvBounds 267 136 w.re ∧ intInvBounds 267 136 w.im ∧
      (F64.iszero w.re = true ↔ z.re.val = 0) ∧
      (F64.iszero w.im = true ↔ z.im.val = 0) ∧
      F64.signbit w.re = decide (z.re.val < 0) ∧
      F64.signbit w.im = decide (0 ≤ z.im.val) := by
  let c := F64.ofJInt z.re
  let d := F64.ofJInt z.im
  let cd := if F64.lt (F64.abs d) (F64.abs c) then F64.abs c else F64.abs d
  let dc := if F64.lt (F64.abs d) (F64.abs c) then F64.abs d else F64.abs c
  let den := F64.muladd cd cd (F64.mul dc dc)
  have hc : intInvBounds 1 130 c := intInvIntegerBounds z.re
  have hd : intInvBounds 1 130 d := intInvIntegerBounds z.im
  have habsc := intInvAbsBounds hc
  have habsd := intInvAbsBounds hd
  have hcd : intInvBounds 1 130 cd := by dsimp only [cd]; split <;> assumption
  have hdc : intInvBounds 1 130 dc := by dsimp only [dc]; split <;> assumption
  have hcdhi : F64.toBits cd < 1152*2^52 := by
    dsimp only [cd]
    split
    · exact (intInvIntegerAbsBits z.re).1
    · exact (intInvIntegerAbsBits z.im).1
  have hrange : F64.le floatCheckLo cd = true ∧ F64.le cd floatCheckHi = true :=
    intInvSelectedRange z hn
  have hcdn : F64.iszero cd = false := by
    rw [iszero_f, Nat.mod_eq_of_lt (show F64.toBits cd < 2^63 by omega)]
    have hle := (intInvAbsCompare floatCheckLo cd (by decide) hcdhi).2.mp hrange.1
    have hlo : 0 < F64.toBits floatCheckLo := by decide
    omega
  obtain ⟨hden, hdenz, hdens⟩ := intInvDenominator cd dc hcd hdc hcdn
  have hre := intInvDivPositive hc hden hdens hdenz (by decide) (by decide)
  have him := intInvDivPositive (intInvNegBounds hd) hden hdens hdenz (by decide) (by decide)
  have hfast : inverseInt z = .ok ⟨F64.div c den, F64.div (F64.neg d) den⟩ := by
    unfold inverseInt inv_Complex_Integer float_Complex
    rw [floatCheckInverseBridge]
    have h := (invProperties_proven floatCheckLo floatCheckHi floatCheckSqrtLo floatCheckSqrtHi
      (by decide) (by decide) (by decide)).2.2.1 c d
      (finite_not_nan c hc.1) (finite_not_nan d hd.1)
    have hr : (F64.le floatCheckLo cd && F64.le cd floatCheckHi) = true := by
      rw [hrange.1, hrange.2]
      rfl
    exact (h hr).1
  refine ⟨⟨F64.div c den, F64.div (F64.neg d) den⟩, hfast, hre.1, him.1, ?_, ?_, ?_, ?_⟩
  · exact hre.2.1.trans (intInvIntegerAbsBits z.re).2.2
  · rw [him.2.1, JuliaLean.Proofs.base.complex.iszero_neg]
    exact (intInvIntegerAbsBits z.im).2.2
  · exact hre.2.2.trans (intInvIntegerSign z.re)
  · rw [him.2.2, Scalar.ProofsBits.signbit_neg, intInvIntegerSign z.im]
    by_cases h : z.im.val < 0
    · simp only [h, decide_true, Bool.not_true, show ¬ 0 ≤ z.im.val by omega, decide_false]
    · simp only [h, decide_false, Bool.not_false, show 0 ≤ z.im.val by omega, decide_true]

theorem Models1G19IntegerInverseFinite_proven : JuliaLean.Proofs.base.complex.Models1Group19.IntegerInverseFinite := by
  intro t z
  obtain ⟨w, hw⟩ := floatCheckInverseTotal (float_Complex F64.ofJInt z)
  change inverseInt z = .ok w at hw
  rw [hw]
  intro hn
  obtain ⟨v, hv, hvr, hvi, _, _, hsr, hsi⟩ := intInvIntegerResult z hn
  rw [hw] at hv
  cases Except.ok.inj hv
  exact ⟨hvr.1, hvi.1, hsr, hsi⟩
theorem intInvConvertSuccess {s : IntTy} (t : IntTy) (z : Complex (JInt s))
    (hr : FitsInt t z.re.val) (hi : FitsInt t z.im.val) :
    convertComplexInt t z = .ok ⟨⟨z.re.val, hr⟩, ⟨z.im.val, hi⟩⟩ := by
  dsimp only [FitsInt] at hr hi
  unfold convertComplexInt Complex_T_Complex constructTypedComplex
  simp only [real_Complex, imag_Complex, JInt.convert, hr, hi, and_self, ↓reduceDIte,
    bind, Except.bind, pure, Except.pure]

theorem intInvConvertFailure {s : IntTy} (t : IntTy) (z : Complex (JInt s))
    (h : ¬ (FitsInt t z.re.val ∧ FitsInt t z.im.val)) :
    convertComplexInt t z = .error (.inexactError t.name) := by
  unfold convertComplexInt Complex_T_Complex constructTypedComplex
  by_cases hr : FitsInt t z.re.val
  · have hi : ¬ FitsInt t z.im.val := fun hh => h ⟨hr, hh⟩
    dsimp only [FitsInt] at hr hi
    simp only [real_Complex, imag_Complex, JInt.convert, hr, hi, and_self, ↓reduceDIte,
      bind, Except.bind]
  · dsimp only [FitsInt] at hr
    simp only [real_Complex, imag_Complex, JInt.convert, hr, and_self, ↓reduceDIte,
      bind, Except.bind]

theorem Models1G19RealComplexIntegerDivision_proven :
    JuliaLean.Proofs.base.complex.Models1Group19.RealComplexIntegerDivision := by
  intro t s a z
  let r := IntTy.promote t s
  by_cases hfit : FitsInt r z.re.val ∧ FitsInt r z.im.val
  · let v : Complex (JInt r) := ⟨⟨z.re.val, hfit.1⟩, ⟨z.im.val, hfit.2⟩⟩
    have hconv : convertComplexInt r z = .ok v := intInvConvertSuccess r z hfit.1 hfit.2
    dsimp only [r] at hconv
    obtain ⟨w, hw⟩ := floatCheckInverseTotal (float_Complex F64.ofJInt v)
    change inverseInt v = .ok w at hw
    simp only [divideRealIntByComplexInt, hconv, bind, Except.bind, hw, pure, Except.pure]
    refine ⟨hfit.1, hfit.2, ?_⟩
    intro hn
    obtain ⟨q, hq, hqr, hqi, hqrz, hqiz, _, _⟩ := intInvIntegerResult v hn
    rw [hw] at hq
    cases Except.ok.inj hq
    have ha := intInvIntegerBounds a
    have hr := intInvMulBounded ha hqr (by decide) (by decide)
    have hi := intInvMulBounded ha hqi (by decide) (by decide)
    dsimp only [mul_Real_Complex, real_Complex, imag_Complex]
    refine ⟨hr.1.1, hi.1.1, ?_, ?_⟩
    · change F64.toBits (F64.mul (F64.ofJInt a) w.re) % 2^63 = 0 ↔ _
      rw [← iszero_iff, hr.2, (intInvIntegerAbsBits a).2.2, hqrz]
    · change F64.toBits (F64.mul (F64.ofJInt a) w.im) % 2^63 = 0 ↔ _
      rw [← iszero_iff, hi.2, (intInvIntegerAbsBits a).2.2, hqiz]
  · have hconv := intInvConvertFailure r z hfit
    dsimp only [r] at hconv
    simp only [divideRealIntByComplexInt, hconv, bind, Except.bind]
    exact hfit

end JuliaLean.Derived.Topic10.Group1

end
