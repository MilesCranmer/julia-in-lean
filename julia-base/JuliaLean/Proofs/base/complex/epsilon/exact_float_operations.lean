import JuliaLean.Proofs.base.complex.ieee.small_float_exactness

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

section

set_option linter.unusedSimpArgs false

-- EpsilonExactOpsPart
namespace JuliaLean.Derived.Topic10.Group1.EpsilonExact

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.base.complex
open JuliaLean.Proofs.base.complex
open Scalar.ProofsBits

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false

def power (p : Int) : F64 :=
  if p < -1022 then F64.ofBits (2^(p+1074).toNat)
  else F64.ofBits ((p+1023).toNat*2^52)

theorem power_bits (p : Int) (hlo : -1074 ≤ p) (hhi : p ≤ 1023) :
    F64.toBits (power p) = (if p < -1022 then 2^(p+1074).toNat else (p+1023).toNat*2^52) ∧
    0 < F64.toBits (power p) ∧ F64.toBits (power p) < 2047*2^52 := by
  unfold power
  by_cases h : p < -1022
  · have hp : (p+1074).toNat < 52 := by omega
    have hu : 2^(p+1074).toNat < 2^52 := Nat.pow_lt_pow_right (by decide) hp
    have hpos := Nat.two_pow_pos (p+1074).toNat
    simp only [h, ↓reduceIte, tb_ofBits, Nat.mod_eq_of_lt (show 2^(p+1074).toNat < 2^64 by omega)]
    exact ⟨True.intro, hpos, by omega⟩
  · have hp : 1 ≤ (p+1023).toNat ∧ (p+1023).toNat ≤ 2046 := by omega
    simp only [h, ↓reduceIte, tb_ofBits,
      Nat.mod_eq_of_lt (show (p+1023).toNat*2^52 < 2^64 by omega)]
    exact ⟨True.intro, by omega, by omega⟩

theorem power_fields (p : Int) (hlo : -1074 ≤ p) (hhi : p ≤ 1023) :
    F64.exponentField (power p) = (if p < -1022 then 0 else (p+1023).toNat) ∧
    F64.fraction (power p) = (if p < -1022 then 2^(p+1074).toNat else 0) := by
  have hb := (power_bits p hlo hhi).1
  unfold F64.exponentField F64.fraction
  rw [hb]
  by_cases h : p < -1022
  · have hp : (p+1074).toNat < 52 := by omega
    have hu : 2^(p+1074).toNat < 2^52 := Nat.pow_lt_pow_right (by decide) hp
    simp only [h, ↓reduceIte, Nat.div_eq_of_lt hu, Nat.zero_mod, Nat.mod_eq_of_lt hu]
    exact ⟨True.intro, True.intro⟩
  · have hp : (p+1023).toNat < 2048 := by omega
    simp only [h, ↓reduceIte, Nat.mul_div_cancel _ (Nat.two_pow_pos _),
      Nat.mod_eq_of_lt hp, Nat.mul_mod_left]
    exact ⟨True.intro, True.intro⟩

theorem power_classes (p : Int) (hlo : -1074 ≤ p) (hhi : p ≤ 1023) :
    F64.isfinite (power p) = true ∧ F64.signbit (power p) = false ∧
    F64.iszero (power p) = false ∧ F64.isnan (power p) = false ∧ F64.isinf (power p) = false := by
  have hb := (power_bits p hlo hhi).2
  have he := (power_fields p hlo hhi).1
  have hs : F64.signbit (power p) = false := (signbit_f _).mpr (by omega)
  have hz : F64.iszero (power p) = false := (iszero_f _).mpr (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hf : F64.isfinite (power p) = true := by
    rw [F64.isfinite, he, bne_iff_ne]
    split <;> omega
  obtain ⟨hn, hi⟩ := floatCheckF64FiniteClasses _ hf
  exact ⟨hf, hs, hz, hn, hi⟩

theorem power_abs (p : Int) (hlo : -1074 ≤ p) (hhi : p ≤ 1023) : F64.abs (power p) = power p := by
  apply f64_ext
  rw [tb_abs, Nat.mod_eq_of_lt ((signbit_f _).mp (power_classes p hlo hhi).2.1)]

theorem power_rat (p : Int) (hlo : -1074 ≤ p) (hhi : p ≤ 1023) :
    ∃ i j : Nat, F64.toRat (power p) = (((2^i : Nat) : Int), 2^j) ∧ (i : Int)-j = p := by
  obtain ⟨hf, hs, _⟩ := power_classes p hlo hhi
  obtain ⟨he, hm⟩ := power_fields p hlo hhi
  unfold F64.toRat
  simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, he, hm, hs]
  by_cases h : p < -1022
  · simp only [h, ↓reduceIte, beq_self_eq_true, Nat.add_zero,
      show ¬ ((-1074 : Int) ≥ 0) by omega]
    refine ⟨(p+1074).toNat, 1074, rfl, by omega⟩
  · simp only [h, ↓reduceIte, beq_eq_false_iff_ne.mpr (show (p+1023).toNat ≠ 0 by omega), Nat.zero_add, Bool.false_eq_true]

    by_cases hbig : p ≥ 52
    · have hp : ((p+1023).toNat : Int)-1075 ≥ 0 := by omega
      simp only [hp, ↓reduceIte]
      refine ⟨52+(((p+1023).toNat : Int)-1075).toNat, 0, ?_, by omega⟩
      rw [Nat.pow_add, Int.natCast_mul]
    · have hp : ¬ (((p+1023).toNat : Int)-1075 ≥ 0) := by omega
      simp only [hp, ↓reduceIte]
      exact ⟨52, (-(((p+1023).toNat : Int)-1075)).toNat, rfl, by omega⟩

theorem round_power (i j : Nat) (p : Int) (he : (i : Int)-j = p)
    (hlo : -1074 ≤ p) (hhi : p ≤ 1023) (s : Bool) :
    F64.roundRat ((2^i : Nat) : Int) (2^j) s = power p := by
  have hfloor : Fl.floorLog2Rat (((2^i : Nat) : Int)).natAbs (2^j) = p := by
    rw [Int.natAbs_natCast, SmallExact.floorLog2Rat_pow _ _ (Nat.ne_of_gt (Nat.two_pow_pos _)),
      Nat.log2_two_pow, he]
  rw [← floatCheckFlToF64RoundRat _ _ _ (by rw [hfloor]; omega)]
  unfold power
  by_cases hsub : p < -1022
  · rw [ite_eq_left hsub]
    have heq : ((2^i : Nat) : Int) * ((2^1074 : Nat) : Int) =
        ((2^(p+1074).toNat : Nat) : Int) * ((2^j : Nat) : Int) := by
      rw [← Int.natCast_mul, ← Int.natCast_mul, ← Nat.pow_add, ← Nat.pow_add]
      congr 2
      omega
    rw [floatCheckFlRoundRatDyadicEq double _ _ j 1074 s heq]
    have hr := SmallExact.roundRat_subnormal_signed SmallExact.good_double false
      (2^(p+1074).toNat) 0 1074 s (Nat.two_pow_pos _)
      (by change 2^(p+1074).toNat < 2^52; exact Nat.pow_lt_pow_right (by decide) (by omega)) (by decide)
    simp only [SmallExact.signed, Bool.false_eq_true, ↓reduceIte, Nat.pow_zero, Nat.mul_one] at hr
    rw [hr]
    change Fl.toF64 (Fl.ofBits (0+(0*2^52+2^(p+1074).toNat)) : Fl double) = _
    rw [floatCheckFlToF64OfBits]
    simp only [Nat.zero_mul, Nat.zero_add]
  · rw [ite_eq_right hsub]
    have hr := SmallExact.roundRat_normal_signed SmallExact.good_double false 1 i j s
      (by decide) (by decide) (by change j+1 ≤ 0+i+1023; omega)
      (by change 0+i+1023 < j+2047; omega)
    simp only [SmallExact.signed, Bool.false_eq_true, ↓reduceIte, Nat.one_mul, show Nat.log2 1 = 0 from rfl,
      Nat.zero_add] at hr
    rw [hr]
    change Fl.toF64 (Fl.ofBits (0+((i+1023-j)*2^52+(2^(52-0)-2^52))) : Fl double) = _
    rw [floatCheckFlToF64OfBits]
    simp only [Nat.sub_zero, Nat.sub_self, Nat.add_zero, Nat.zero_add]
    have hE : i+1023-j = (p+1023).toNat := by omega
    rw [hE]

theorem power_mul (p q : Int) (hp0 : -1074 ≤ p) (hp1 : p ≤ 1023)
    (hq0 : -1074 ≤ q) (hq1 : q ≤ 1023) (hr0 : -1074 ≤ p+q) (hr1 : p+q ≤ 1023) :
    F64.mul (power p) (power q) = power (p+q) := by
  obtain ⟨hf, hs, hz, hn, hi⟩ := power_classes p hp0 hp1
  obtain ⟨gf, gs, gz, gn, gi⟩ := power_classes q hq0 hq1
  obtain ⟨i, j, hrat, hp⟩ := power_rat p hp0 hp1
  obtain ⟨a, b, grat, hq⟩ := power_rat q hq0 hq1
  rw [mul_fin _ _ hn gn hi gi, hs, gs, hrat, grat]
  simp only [Prod.fst, Prod.snd, bne_self_eq_false]
  rw [← Int.natCast_mul, ← Nat.pow_add, ← Nat.pow_add]
  exact round_power (i+a) (j+b) (p+q) (by omega) hr0 hr1 false

theorem power_div (p q : Int) (hp0 : -1074 ≤ p) (hp1 : p ≤ 1023)
    (hq0 : -1074 ≤ q) (hq1 : q ≤ 1023) (hr0 : -1074 ≤ p-q) (hr1 : p-q ≤ 1023) :
    F64.div (power p) (power q) = power (p-q) := by
  obtain ⟨hf, hs, hz, hn, hi⟩ := power_classes p hp0 hp1
  obtain ⟨gf, gs, gz, gn, gi⟩ := power_classes q hq0 hq1
  obtain ⟨i, j, hrat, hp⟩ := power_rat p hp0 hp1
  obtain ⟨a, b, grat, hq⟩ := power_rat q hq0 hq1
  simp only [F64.div, hn, gn, hi, gi, hz, gz, Bool.false_eq_true, Bool.false_and,
    Bool.false_or, ↓reduceIte, hs, gs, bne_self_eq_false, hrat, grat, Prod.fst, Prod.snd]
  rw [Int.natAbs_natCast, ← Int.natCast_mul, ← Nat.pow_add, ← Nat.pow_add]
  exact round_power (i+b) (j+a) (p-q) (by omega) hr0 hr1 false

theorem floorLog_dyadic_eq (n m i j : Nat) (hn : n ≠ 0) (hm : m ≠ 0)
    (he : n*2^j = m*2^i) :
    Fl.floorLog2Rat n (2^i) = Fl.floorLog2Rat m (2^j) := by
  rw [← floatCheckFloorLogScale n (2^i) j hn (Nat.ne_of_gt (Nat.two_pow_pos _)), he,
    Nat.mul_comm (2^i) (2^j),
    floatCheckFloorLogScale m (2^j) i hm (Nat.ne_of_gt (Nat.two_pow_pos _))]

theorem round_positive_cross_normal (n j c i l : Nat) (s : Bool)
    (hc0 : 0 < c) (hc1 : c < 2^53)
    (hlo : l+1 ≤ c.log2+i+1023) (hhi : c.log2+i+1023 < l+2047)
    (he : n*2^l = c*2^i*2^j) :
    F64.roundRat (n : Int) (2^j) s =
      F64.ofBits ((c.log2+i+1023-l)*2^52+(c*2^(52-c.log2)-2^52)) := by
  have hcp : 0 < c*2^i := Nat.mul_pos hc0 (Nat.two_pow_pos _)
  have hn : n ≠ 0 := by
    intro hz
    rw [hz, Nat.zero_mul] at he
    have hp := Nat.mul_pos hcp (Nat.two_pow_pos j)
    omega
  have hfloor : Fl.floorLog2Rat (n : Int).natAbs (2^j) = ((c.log2+i : Nat) : Int)-l := by
    rw [Int.natAbs_natCast, floorLog_dyadic_eq n (c*2^i) j l hn (by omega) he,
      SmallExact.floorLog2Rat_pow _ _ (by omega), SmallExact.log2_mul_pow c i (by omega)]
  rw [← floatCheckFlToF64RoundRat _ _ _ (by rw [hfloor]; omega)]
  have he' : (n : Int)*((2^l : Nat) : Int) = ((c*2^i : Nat) : Int)*((2^j : Nat) : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_mul, he]
  rw [floatCheckFlRoundRatDyadicEq double _ _ j l s he']
  have hr := SmallExact.roundRat_normal_signed SmallExact.good_double false c i l s
    (by omega) hc1 hlo hhi
  simp only [SmallExact.signed, Bool.false_eq_true, ↓reduceIte] at hr
  rw [hr]
  change Fl.toF64 (Fl.ofBits (0+((c.log2+i+1023-l)*2^52+(c*2^(52-c.log2)-2^52))) : Fl double) = _
  rw [floatCheckFlToF64OfBits, Nat.zero_add]

theorem sum_significand (d : Nat) (hd : d ≤ 26) :
    (2^(2*d)+1).log2 = (if d = 0 then 1 else 2*d) ∧
    0 < 2^(2*d)+1 ∧ 2^(2*d)+1 < 2^53 := by
  by_cases hz : d = 0
  · subst d
    decide
  · have he : 1 ≤ 2*d := by omega
    have hpow := Nat.pow_le_pow_right (n := 2) (by decide) he
    have hbig : 2^(2*d)+1 < 2^(2*d+1) := by rw [Nat.pow_succ]; omega
    have hlog := (Nat.log2_lt (by omega : 2^(2*d)+1 ≠ 0)).mpr hbig
    have hlog2 := (Nat.le_log2 (by omega : 2^(2*d)+1 ≠ 0)).mpr (show 2^(2*d) ≤ 2^(2*d)+1 by omega)
    have hu : 2^(2*d+1) ≤ 2^53 := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [hz, ↓reduceIte]
    exact ⟨by omega, by omega, by omega⟩

theorem power_square_sum (p : Int) (d : Nat) (hp0 : -511 ≤ p) (hp1 : p ≤ 511) (hd : d ≤ 26) :
    F64.muladd (power p) (power p) (F64.mul (power (p-d)) (power (p-d))) =
      if d = 0 then F64.ofBits ((2*p+1024).toNat*2^52)
      else F64.ofBits ((2*p+1023).toNat*2^52+2^(52-2*d)) := by
  have hp0' : -1074 ≤ p := by omega
  have hp1' : p ≤ 1023 := by omega
  have hq0 : -1074 ≤ p-d := by omega
  have hq1 : p-d ≤ 1023 := by omega
  have hq20 : -1074 ≤ (p-d)+(p-d) := by omega
  have hq21 : (p-d)+(p-d) ≤ 1023 := by omega
  rw [power_mul (p-d) (p-d) hq0 hq1 hq0 hq1 hq20 hq21]
  obtain ⟨hf, hs, hz, hn, hi⟩ := power_classes p hp0' hp1'
  obtain ⟨gf, gs, gz, gn, gi⟩ := power_classes ((p-d)+(p-d)) hq20 hq21
  obtain ⟨a, b, hrx, hpx⟩ := power_rat p hp0' hp1'
  obtain ⟨c, e, hry, hqy⟩ := power_rat ((p-d)+(p-d)) hq20 hq21
  simp only [F64.muladd, F64.fma, hn, gn, hi, gi, hz, gz, hs, gs,
    Bool.false_eq_true, Bool.false_and, Bool.false_or, bne_self_eq_false, ↓reduceIte,
    hrx, hry, Prod.fst, Prod.snd]
  rw [← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_add,
    show 2^b*2^b*2^e = 2^(b+b+e) by rw [Nat.pow_add, Nat.pow_add]]
  let L := (2*p-2*(d : Int)+2148).toNat
  have hL : (L : Int) = 2*p-2*(d : Int)+2148 := by dsimp only [L]; omega
  have heq : (2^a*2^a*2^e+2^c*(2^b*2^b))*2^2148 =
      (2^(2*d)+1)*2^L*2^(b+b+e) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_mul]
    congr 1
    · simp only [Nat.mul_assoc, ← Nat.pow_add]
      apply congrArg (fun v : Nat => 2^v)
      omega
    · simp only [Nat.mul_assoc, ← Nat.pow_add]
      apply congrArg (fun v : Nat => 2^v)
      omega
  obtain ⟨hlog, hpos, hbound⟩ := sum_significand d hd
  have hr := round_positive_cross_normal (2^a*2^a*2^e+2^c*(2^b*2^b)) (b+b+e)
    (2^(2*d)+1) L 2148 false hpos hbound (by rw [hlog]; split <;> omega)
    (by rw [hlog]; split <;> omega) heq
  rw [hr, hlog]
  by_cases hd0 : d = 0
  · subst d
    simp only [↓reduceIte]
    have hE : 1+L+1023-2148 = (2*p+1024).toNat := by omega
    have hm : (2^(2*0)+1)*2^(52-1)-2^52 = 0 := by decide
    rw [hE, hm, Nat.add_zero]
  · simp only [hd0, ↓reduceIte]
    have hE : 2*d+L+1023-2148 = (2*p+1023).toNat := by omega
    have hm : (2^(2*d)+1)*2^(52-2*d)-2^52 = 2^(52-2*d) := by
      rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add,
        show 2*d+(52-2*d) = 52 by omega]
      exact Nat.add_sub_cancel_left _ _
    rw [hE, hm]

end JuliaLean.Derived.Topic10.Group1.EpsilonExact

end
