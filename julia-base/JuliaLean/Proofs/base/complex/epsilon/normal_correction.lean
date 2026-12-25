import JuliaLean.Proofs.base.complex.epsilon.subnormal_correction

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

section

set_option linter.unusedSimpArgs false

-- EpsilonCorrectionPart
namespace JuliaLean.Derived.Topic10.Group1.EpsilonExact

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.base.complex
open JuliaLean.Proofs.base.complex
open Scalar.ProofsBits

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false

theorem mul_pow_lt_cross (n d a b c e : Nat) (hh : a+e = c+b) :
    n*2^a < d*2^b ↔ n*2^c < d*2^e := by
  have h1 : n*2^a*2^e = n*2^c*2^b := by rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, hh]
  have h2 : d*2^b*2^e = d*2^e*2^b := by rw [Nat.mul_right_comm d]
  calc
    n*2^a < d*2^b ↔ n*2^a*2^e < d*2^b*2^e := (Nat.mul_lt_mul_right (Nat.two_pow_pos e)).symm
    _ ↔ n*2^c*2^b < d*2^e*2^b := by rw [h1, h2]
    _ ↔ n*2^c < d*2^e := Nat.mul_lt_mul_right (Nat.two_pow_pos b)

theorem floorLog_uniform (n d : Nat) :
    Fl.floorLog2Rat n d =
      let e : Int := (n.log2 : Int)-d.log2
      if n*2^(-e).toNat < d*2^e.toNat then e-1 else e := by
  unfold Fl.floorLog2Rat
  dsimp only
  generalize (n.log2 : Int)-d.log2 = e
  by_cases he : e ≥ 0
  · have hne : (-e).toNat = 0 := by omega
    simp only [he, ↓reduceIte, hne, Nat.pow_zero, Nat.mul_one]
  · have hne : e.toNat = 0 := by omega
    simp only [he, ↓reduceIte, hne, Nat.pow_zero, Nat.mul_one]

theorem floorLog_shift (n d i j : Nat) (hn : n ≠ 0) (hd : d ≠ 0) :
    Fl.floorLog2Rat (n*2^i) (d*2^j) = Fl.floorLog2Rat n d + (i : Int)-j := by
  rw [floorLog_uniform, floorLog_uniform, SmallExact.log2_mul_pow n i hn,
    SmallExact.log2_mul_pow d j hd]
  dsimp only
  let e : Int := (n.log2 : Int)-d.log2
  have he : ((n.log2+i : Nat) : Int)-((d.log2+j : Nat) : Int) = e+(i : Int)-j := by dsimp only [e]; omega
  rw [he]
  change (if n*2^i*2^(-(e+(i : Int)-j)).toNat < d*2^j*2^(e+(i : Int)-j).toNat
    then e+(i : Int)-j-1 else e+(i : Int)-j) =
    (if n*2^(-e).toNat < d*2^e.toNat then e-1 else e)+(i : Int)-j
  have hb : n*2^i*2^(-(e+(i : Int)-j)).toNat < d*2^j*2^(e+(i : Int)-j).toNat ↔
      n*2^(-e).toNat < d*2^e.toNat := by
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
    apply mul_pow_lt_cross
    omega
  simp only [hb]
  split <;> omega

theorem rq_equal_fraction (n d m e : Nat) (hd : 0 < d) (he : 0 < e) (hcross : n*e = m*d) :
    Fl.roundQuotient n d = Fl.roundQuotient m e := by
  rw [← floatCheckRoundQuotientScale n d e he, hcross, Nat.mul_comm d e,
    floatCheckRoundQuotientScale m e d hd]

theorem rq_pow_cross (n d a b c e : Nat) (hd : d ≠ 0) (hh : a+e = c+b) :
    Fl.roundQuotient (n*2^a) (d*2^b) = Fl.roundQuotient (n*2^c) (d*2^e) := by
  apply rq_equal_fraction _ _ _ _
    (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) (Nat.mul_pos (by omega) (Nat.two_pow_pos _))
  calc n*2^a*(d*2^e) = n*d*(2^a*2^e) := by ac_rfl
    _ = n*d*(2^c*2^b) := by rw [← Nat.pow_add, ← Nat.pow_add, hh]
    _ = n*2^c*(d*2^b) := by ac_rfl

theorem normal_round_shift (n : Int) (d i j : Nat) (s : Bool) (hn : n ≠ 0) (hd : d ≠ 0)
    (hlo : -1022 ≤ Fl.floorLog2Rat n.natAbs d+(i : Int)-j)
    (hhi : Fl.floorLog2Rat n.natAbs d+(i : Int)-j < 1024) :
    F64.roundRat (n*((2^i : Nat) : Int)) (d*2^j) s =
      f64Pack (decide (n<0))
        (Fl.roundQuotient (n.natAbs*2^(-(Fl.floorLog2Rat n.natAbs d-52)).toNat)
          (d*2^(Fl.floorLog2Rat n.natAbs d-52).toNat))
        (Fl.floorLog2Rat n.natAbs d+(i : Int)-j-52) := by
  have ha : n.natAbs ≠ 0 := by omega
  have hdp : d*2^j ≠ 0 := Nat.mul_ne_zero hd (Nat.ne_of_gt (Nat.two_pow_pos j))
  have hnp : n*((2^i : Nat) : Int) ≠ 0 := Int.mul_ne_zero hn (by have := Nat.two_pow_pos i; omega)
  have hneg : n*((2^i : Nat) : Int) < 0 ↔ n < 0 := by
    have h := Int.mul_lt_mul_right (b := n) (c := 0) (show (0 : Int) < ((2^i : Nat) : Int) by have := Nat.two_pow_pos i; omega)
    simpa only [Int.zero_mul] using h
  have hfloor : f64Fl2 (n.natAbs*2^i) (d*2^j) = Fl.floorLog2Rat n.natAbs d+(i : Int)-j := by
    exact floorLog_shift n.natAbs d i j ha hd
  rw [f64_roundRat_eq]
  simp only [beq_eq_false_iff_ne.mpr hdp, beq_eq_false_iff_ne.mpr hnp,
    Bool.false_eq_true, ↓reduceIte, hfloor, hneg, Int.natAbs_mul, Int.natAbs_natCast]
  rw [ite_eq_right (show ¬ Fl.floorLog2Rat n.natAbs d+(i : Int)-j ≥ 1024 by omega),
    ite_eq_right (show ¬ Fl.floorLog2Rat n.natAbs d+(i : Int)-j < -1075 by omega)]
  have hk : max (Fl.floorLog2Rat n.natAbs d+(i : Int)-j-52) (-1074) =
      Fl.floorLog2Rat n.natAbs d+(i : Int)-j-52 := by omega
  rw [hk]
  apply congrArg (fun q => f64Pack (decide (n<0)) q (Fl.floorLog2Rat n.natAbs d+(i : Int)-j-52))
  let k := Fl.floorLog2Rat n.natAbs d+(i : Int)-j-52
  let k0 := Fl.floorLog2Rat n.natAbs d-52
  change f64Rq (if k ≥ 0 then (n.natAbs*2^i, d*2^j*2^k.toNat) else
    (n.natAbs*2^i*2^(-k).toNat, d*2^j)).1
    (if k ≥ 0 then (n.natAbs*2^i, d*2^j*2^k.toNat) else
    (n.natAbs*2^i*2^(-k).toNat, d*2^j)).2 =
    Fl.roundQuotient (n.natAbs*2^(-k0).toNat) (d*2^k0.toNat)
  by_cases hge : k ≥ 0
  · simp only [hge, ↓reduceIte]
    rw [Nat.mul_assoc, ← Nat.pow_add]
    apply rq_pow_cross _ _ _ _ _ _ hd
    dsimp only [k, k0] at hge ⊢
    omega
  · simp only [hge, ↓reduceIte]
    rw [Nat.mul_assoc, ← Nat.pow_add]
    apply rq_pow_cross _ _ _ _ _ _ hd
    dsimp only [k, k0] at hge ⊢
    omega

open Scalar.ProofRound

theorem round_dyadic_eq (n m : Int) (i j : Nat) (s : Bool)
    (h : n*((2^j : Nat) : Int) = m*((2^i : Nat) : Int)) :
    F64.roundRat n (2^i) s = F64.roundRat m (2^j) s := by
  rw [← Epsilon.round_scale n (2^i) j s (Nat.ne_of_gt (Nat.two_pow_pos _)), h,
    Nat.mul_comm (2^i) (2^j), Epsilon.round_scale m (2^j) i s (Nat.ne_of_gt (Nat.two_pow_pos _))]

theorem round_exact_key (n : Int) (k : Nat) (s : Bool) (hn : n.natAbs < 2^53)
    (htop : n.natAbs.log2+k ≤ 2097) :
    F64.isfinite (F64.roundRat (n*((2^k : Nat) : Int)) (2^1074) s) = true ∧
    key64 (F64.roundRat (n*((2^k : Nat) : Int)) (2^1074) s) = n*((2^k : Nat) : Int) := by
  by_cases hn0 : n = 0
  · subst n
    simp only [Int.zero_mul, f64_roundRat_eq, show (2^1074 == 0) = false by decide,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    cases s <;> decide
  have hnpos : 0 < n.natAbs := by omega
  have hsig := SmallExact.sig_bounds (f := double) n.natAbs (by omega) hn
  change n.natAbs.log2 ≤ 52 ∧ 2^52 ≤ n.natAbs*2^(52-n.natAbs.log2) ∧ n.natAbs*2^(52-n.natAbs.log2) < 2^53 at hsig
  have hsgn : n*((2^k : Nat) : Int) = SmallExact.signed (decide (n<0)) (n.natAbs*2^k) := by
    conv => lhs; rw [SmallExact.signed_abs n]
    exact SmallExact.signed_mul _ _ _
  have hfloor : Fl.floorLog2Rat (n*((2^k : Nat) : Int)).natAbs (2^1074) =
      ((n.natAbs.log2+k : Nat) : Int)-1074 := by
    rw [Int.natAbs_mul, Int.natAbs_natCast,
      SmallExact.floorLog2Rat_pow _ _ (Nat.mul_ne_zero (by omega) (Nat.ne_of_gt (Nat.two_pow_pos _))),
      SmallExact.log2_mul_pow _ _ (by omega)]
    rfl
  rw [← floatCheckFlToF64RoundRat _ _ _ (by rw [hfloor]; omega), hsgn]
  by_cases hnormal : 52 ≤ n.natAbs.log2+k
  · have hr := SmallExact.roundRat_normal_signed SmallExact.good_double (decide (n<0)) n.natAbs k 1074 s
      (by omega) hn (by change 1075 ≤ n.natAbs.log2+k+1023; omega)
      (by change n.natAbs.log2+k+1023 < 1074+2047; omega)
    rw [hr]
    change F64.isfinite (Fl.toF64 (Fl.ofBits
      ((if decide (n<0) then 2^63 else 0)+((n.natAbs.log2+k+1023-1074)*2^52+
      (n.natAbs*2^(52-n.natAbs.log2)-2^52))) : Fl double)) = true ∧
      key64 (Fl.toF64 (Fl.ofBits ((if decide (n<0) then 2^63 else 0)+
        ((n.natAbs.log2+k+1023-1074)*2^52+(n.natAbs*2^(52-n.natAbs.log2)-2^52))) : Fl double)) =
        SmallExact.signed (decide (n<0)) (n.natAbs*2^k)
    rw [floatCheckFlToF64OfBits]
    have he0 : 1 ≤ n.natAbs.log2+k+1023-1074 := by omega
    have he1 : n.natAbs.log2+k+1023-1074 ≤ 2046 := by omega
    have hk := key64_norm (decide (n<0)) (n.natAbs.log2+k+1023-1074)
      (n.natAbs*2^(52-n.natAbs.log2)) he0 he1 hsig.2.1 hsig.2.2
    dsimp only at hk
    rw [Nat.add_assoc] at hk
    refine ⟨hk.1, ?_⟩
    rw [hk.2]
    have heq : n.natAbs*2^(52-n.natAbs.log2)*2^(n.natAbs.log2+k+1023-1074-1) = n.natAbs*2^k := by
      rw [Nat.mul_assoc, ← Nat.pow_add]
      congr 2
      omega
    rw [heq]
    rfl
  · have hm : n.natAbs*2^k < 2^52 := by
      have hu : n.natAbs*2^k < 2^(n.natAbs.log2+k+1) := by
        rw [show n.natAbs.log2+k+1 = (n.natAbs.log2+1)+k by omega, Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos _)
      exact Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega))
    have hr := SmallExact.roundRat_subnormal_signed SmallExact.good_double (decide (n<0))
      (n.natAbs*2^k) 0 1074 s (Nat.mul_pos hnpos (Nat.two_pow_pos _)) hm (by decide)
    simp only [Nat.pow_zero, Nat.mul_one] at hr
    rw [hr]
    change F64.isfinite (Fl.toF64 (Fl.ofBits ((if decide (n<0) then 2^63 else 0)+
      (0*2^52+n.natAbs*2^k)) : Fl double)) = true ∧
      key64 (Fl.toF64 (Fl.ofBits ((if decide (n<0) then 2^63 else 0)+(0*2^52+n.natAbs*2^k)) : Fl double)) =
        SmallExact.signed (decide (n<0)) (n.natAbs*2^k)
    rw [floatCheckFlToF64OfBits]
    simp only [Nat.zero_mul, Nat.zero_add]
    have hk := key64_sub (decide (n<0)) (n.natAbs*2^k) hm
    exact hk

theorem key_neg (x : F64) : key64 (F64.neg x) = -key64 x := by
  have hfields := Scalar.ProofMisc.neg_fields x
  unfold key64 magKey64
  rw [hfields.1, hfields.2, Scalar.ProofsBits.signbit_neg]
  cases F64.signbit x <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false,
    Bool.not_true, Int.neg_neg]

theorem add_key_round (x y : F64) (hx : F64.isfinite x = true) (hy : F64.isfinite y = true) :
    F64.add x y = F64.roundRat (key64 x+key64 y) (2^1074) (F64.signbit x && F64.signbit y) := by
  obtain ⟨u, _, hdx⟩ := Scalar.ProofMisc.finite_den_pow x hx
  obtain ⟨v, _, hdy⟩ := Scalar.ProofMisc.finite_den_pow y hy
  have hcross :
      ((F64.toRat x).1*((F64.toRat y).2 : Int) +
        (F64.toRat y).1*((F64.toRat x).2 : Int)) * ((2^1074 : Nat) : Int) =
      (key64 x+key64 y) * (((F64.toRat x).2*(F64.toRat y).2 : Nat) : Int) := by
    rw [Int.add_mul]
    rw [Int.mul_right_comm (F64.toRat x).1, Int.mul_right_comm (F64.toRat y).1,
      key64_rat x hx, key64_rat y hy, Int.natCast_mul, Int.add_mul]
    ac_rfl
  rw [hdx, hdy, ← Nat.pow_add] at hcross
  rw [Scalar.ProofRound.add_finite x y hx hy, hdx, hdy, ← Nat.pow_add]
  exact round_dyadic_eq _ _ _ _ _ hcross

theorem sub_key_round (x y : F64) (hx : F64.isfinite x = true) (hy : F64.isfinite y = true) :
    F64.sub x y = F64.roundRat (key64 x-key64 y) (2^1074) (F64.signbit x && !F64.signbit y) := by
  obtain ⟨hxn, _⟩ := floatCheckF64FiniteClasses x hx
  obtain ⟨hyn, _⟩ := floatCheckF64FiniteClasses y hy
  simp only [F64.sub, hxn, hyn, Bool.false_eq_true, ↓reduceIte]
  rw [add_key_round x (F64.neg y) hx (by rw [Scalar.ProofMisc.neg_isfinite]; exact hy), key_neg, Scalar.ProofsBits.signbit_neg]
  rfl

theorem mul_key_round (x y : F64) (hx : F64.isfinite x = true) (hy : F64.isfinite y = true) :
    F64.mul x y = F64.roundRat (key64 x*key64 y) (2^2148) (F64.signbit x != F64.signbit y) := by
  obtain ⟨u, _, hdx⟩ := Scalar.ProofMisc.finite_den_pow x hx
  obtain ⟨v, _, hdy⟩ := Scalar.ProofMisc.finite_den_pow y hy
  have hcross : ((F64.toRat x).1*(F64.toRat y).1)*((2^2148 : Nat) : Int) =
      (key64 x*key64 y)*(((F64.toRat x).2*(F64.toRat y).2 : Nat) : Int) := by
    have hp : ((2^2148 : Nat) : Int) = ((2^1074 : Nat) : Int)*((2^1074 : Nat) : Int) := by
      rw [← Int.natCast_mul, ← Nat.pow_add]
    rw [hp, Int.natCast_mul]
    calc
      _ = ((F64.toRat x).1*((2^1074 : Nat) : Int))*((F64.toRat y).1*((2^1074 : Nat) : Int)) := by ac_rfl
      _ = _ := by rw [key64_rat x hx, key64_rat y hy]; ac_rfl
  rw [hdx, hdy, ← Nat.pow_add] at hcross
  obtain ⟨hxn, hxi⟩ := floatCheckF64FiniteClasses x hx
  obtain ⟨hyn, hyi⟩ := floatCheckF64FiniteClasses y hy
  rw [mul_fin x y hxn hyn hxi hyi, hdx, hdy, ← Nat.pow_add]
  exact round_dyadic_eq _ _ _ _ _ hcross

theorem fma_key_round (x y z : F64) (hx : F64.isfinite x = true) (hy : F64.isfinite y = true)
    (hz : F64.isfinite z = true) :
    F64.fma x y z = F64.roundRat (key64 x*key64 y+key64 z*((2^1074 : Nat) : Int))
      (2^2148) ((F64.signbit x != F64.signbit y) && F64.signbit z) := by
  obtain ⟨u, _, hdx⟩ := Scalar.ProofMisc.finite_den_pow x hx
  obtain ⟨v, _, hdy⟩ := Scalar.ProofMisc.finite_den_pow y hy
  obtain ⟨w, _, hdz⟩ := Scalar.ProofMisc.finite_den_pow z hz
  have hcross :
      ((F64.toRat x).1*(F64.toRat y).1*((F64.toRat z).2 : Int)+
        (F64.toRat z).1*(((F64.toRat x).2*(F64.toRat y).2 : Nat) : Int))*((2^2148 : Nat) : Int) =
      (key64 x*key64 y+key64 z*((2^1074 : Nat) : Int))*
        (((F64.toRat x).2*(F64.toRat y).2*(F64.toRat z).2 : Nat) : Int) := by
    have hp : ((2^2148 : Nat) : Int) = ((2^1074 : Nat) : Int)*((2^1074 : Nat) : Int) := by
      rw [← Int.natCast_mul, ← Nat.pow_add]
    rw [hp, Int.add_mul, Int.add_mul]
    simp only [Int.natCast_mul]
    congr 1
    · calc _ = ((F64.toRat x).1*((2^1074 : Nat) : Int))*
          ((F64.toRat y).1*((2^1074 : Nat) : Int))*((F64.toRat z).2 : Int) := by ac_rfl
        _ = _ := by rw [key64_rat x hx, key64_rat y hy]; ac_rfl
    · calc _ = ((F64.toRat z).1*((2^1074 : Nat) : Int))*
          (((F64.toRat x).2 : Int)*((F64.toRat y).2 : Int)*((2^1074 : Nat) : Int)) := by ac_rfl
        _ = _ := by rw [key64_rat z hz]; ac_rfl
  rw [hdx, hdy, hdz, ← Nat.pow_add, ← Nat.pow_add] at hcross
  obtain ⟨hxn, hxi⟩ := floatCheckF64FiniteClasses x hx
  obtain ⟨hyn, hyi⟩ := floatCheckF64FiniteClasses y hy
  obtain ⟨hzn, hzi⟩ := floatCheckF64FiniteClasses z hz
  simp only [F64.fma, hxn, hyn, hzn, hxi, hyi, hzi, Bool.false_eq_true,
    Bool.false_and, Bool.and_false, Bool.false_or, ↓reduceIte]
  rw [hdx, hdy, hdz, ← Nat.pow_add, ← Nat.pow_add]
  exact round_dyadic_eq _ _ _ _ _ hcross

end JuliaLean.Derived.Topic10.Group1.EpsilonExact

-- EpsilonCorrectionFinishPart
namespace JuliaLean.Derived.Topic10.Group1.EpsilonExact

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.base.complex
open JuliaLean.Proofs.base.complex
open Scalar.ProofsBits Scalar.ProofRound

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false

theorem round_exact_key_le (n : Int) (k : Nat) (s : Bool) (hn : n.natAbs ≤ 2^53)
    (htop : n.natAbs.log2+k ≤ 2097) :
    F64.isfinite (F64.roundRat (n*((2^k : Nat) : Int)) (2^1074) s) = true ∧
    key64 (F64.roundRat (n*((2^k : Nat) : Int)) (2^1074) s) = n*((2^k : Nat) : Int) := by
  by_cases hlt : n.natAbs < 2^53
  · exact round_exact_key n k s hlt htop
  have he : n.natAbs = 2^53 := by omega
  have hlog : n.natAbs.log2 = 53 := by rw [he, Nat.log2_two_pow]
  rcases Int.natAbs_eq n with hp | hp
  · have hnval : n = ((2^53 : Nat) : Int) := by rw [he] at hp; exact hp
    have heq : n*((2^k : Nat) : Int) = ((2^52 : Nat) : Int)*((2^(k+1) : Nat) : Int) := by
      rw [hnval, ← Int.natCast_mul, ← Int.natCast_mul, ← Nat.pow_add, ← Nat.pow_add]
      congr 2
      omega
    rw [heq]
    exact round_exact_key ((2^52 : Nat) : Int) (k+1) s (by decide)
      (by simp only [Int.natAbs_natCast, Nat.log2_two_pow]; omega)
  · have hnval : n = -((2^53 : Nat) : Int) := by rw [he] at hp; exact hp
    have heq : n*((2^k : Nat) : Int) = -((2^52 : Nat) : Int)*((2^(k+1) : Nat) : Int) := by
      rw [hnval, Int.neg_mul, Int.neg_mul, ← Int.natCast_mul, ← Int.natCast_mul, ← Nat.pow_add, ← Nat.pow_add]
      congr 3
      omega
    rw [heq]
    exact round_exact_key (-((2^52 : Nat) : Int)) (k+1) s (by decide)
      (by simp only [Int.natAbs_neg, Int.natAbs_natCast, Nat.log2_two_pow]; omega)

theorem pack_key (s : Bool) (Q : Nat) (k : Int) (hQ0 : 2^52 ≤ Q) (hQ1 : Q < 2^53)
    (hk0 : -1074 ≤ k) (hk1 : k ≤ 971) :
    F64.isfinite (pk s Q k) = true ∧
    key64 (pk s Q k) = SmallExact.signed s (Q*2^(k+1074).toNat) ∧
    F64.signbit (pk s Q k) = s := by
  rw [pk_norm s Q k hQ0 hQ1 hk0 hk1]
  have hE0 : 1 ≤ (k+1075).toNat := by omega
  have hE1 : (k+1075).toNat ≤ 2046 := by omega
  have hkey := key64_norm s (k+1075).toNat Q hE0 hE1 hQ0 hQ1
  have hf := Scalar.ProofMisc.norm_fields s (k+1075).toNat Q hE0 hE1 hQ0 hQ1
  dsimp only at hkey
  rw [Nat.add_assoc] at hkey hf
  have he : (k+1075).toNat-1 = (k+1074).toNat := by omega
  rw [he] at hkey
  exact ⟨hkey.1, hkey.2, hf.2.2.1⟩

theorem pack_positive_rat (Q : Nat) (k : Int) (hQ0 : 2^52 ≤ Q) (hQ1 : Q < 2^53)
    (hk0 : -1074 ≤ k) (hk1 : k ≤ 971) :
    ∃ i j : Nat, F64.toRat (pk false Q k) = (((Q*2^i : Nat) : Int),2^j) ∧ (i : Int)-j = k := by
  rw [pk_norm false Q k hQ0 hQ1 hk0 hk1]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  let E := (k+1075).toNat
  let x := F64.ofBits (E*2^52+(Q-2^52))
  have hf := Scalar.ProofMisc.norm_fields false E Q (by dsimp only [E]; omega)
    (by dsimp only [E]; omega) hQ0 hQ1
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hf
  change F64.toBits x/2^52%2048 = E ∧ F64.toBits x%2^52 = Q-2^52 ∧
    F64.signbit x = false ∧ F64.isfinite x = true at hf
  change ∃ i j : Nat, F64.toRat x = (((Q*2^i : Nat) : Int),2^j) ∧ (i : Int)-j = k
  have hM : Q-2^52+2^52 = Q := Nat.sub_add_cancel hQ0
  by_cases hsmall : E ≤ 1074
  · rw [toRat_norm x (by rw [hf.1]; dsimp only [E]; omega) (by rw [hf.1]; exact hsmall),
      hf.1, hf.2.1, hf.2.2.1, hM]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨0,1075-E, by simp only [Nat.pow_zero, Nat.mul_one], by dsimp only [E] at *; omega⟩
  · rw [toRat_big x (by rw [hf.1]; omega) (by rw [hf.1]; dsimp only [E]; omega),
      hf.1, hf.2.1, hf.2.2.1, hM]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨E-1075,0, by rw [Int.natCast_mul], by dsimp only [E] at *; omega⟩

theorem power_key (p : Int) (hp0 : -1022 ≤ p) (hp1 : p ≤ 1023) :
    key64 (power p) = ((2^(p+1074).toNat : Nat) : Int) := by
  have heq : power p = pk false (2^52) (p-52) := by
    rw [pk_norm false _ _ (by decide) (by decide) (by omega) (by omega)]
    simp only [power, show ¬p < -1022 by omega, ↓reduceIte, Bool.false_eq_true,
      Nat.sub_self, Nat.add_zero, Nat.zero_add]
    congr 2
    omega
  rw [heq, (pack_key false _ _ (by decide) (by decide) (by omega) (by omega)).2.1]
  simp only [SmallExact.signed, Bool.false_eq_true, ↓reduceIte]
  rw [← Nat.pow_add]
  congr 2
  omega

structure CorrectionCertificate (d Q : Nat) where
  C : Nat
  R : Nat
  A : Nat
  V : Int
  W : Int
  K : Int
  E : Int
  D : Nat
  T : Int
  cb : 52 ≤ C ∧ C ≤ 53
  squareLog : Fl.floorLog2Rat (Q*Q) 1 = (C : Int)+52
  squareRound : Fl.roundQuotient (Q*Q) (2^C) = R
  rb : 2^52 ≤ R ∧ R < 2^53
  aeq : ((R*2^C : Nat) : Int) = ((2^104 : Nat) : Int)+(A : Int)*((2^52 : Nat) : Int)
  ab : A < 2^53
  veq : V = (A : Int)*((2^52 : Nat) : Int)-((2^(104-2*d) : Nat) : Int)
  vb : V.natAbs ≤ 2^53
  weq : W = ((Q*Q : Nat) : Int)-((R*2^C : Nat) : Int)
  wb : W.natAbs ≤ 2^53
  keq : K = V+W
  kb : K.natAbs < 2^53
  kne : K ≠ 0
  eb : -51 ≤ E ∧ E ≤ 0
  deltaLog : Fl.floorLog2Rat K.natAbs Q = E
  deltaRound : Fl.roundQuotient (K.natAbs*2^(52-E).toNat) Q = D
  db : 2^52 ≤ D ∧ D < 2^53
  teq : T = (Q : Int)*((2^(53-E).toNat : Nat) : Int)-SmallExact.signed (decide (K<0)) D
  tpos : 0 < T
  finalLog : Fl.floorLog2Rat T.natAbs 1 = 105-E
  finalRound : Fl.roundQuotient T.natAbs (2^(53-E).toNat) = Q


theorem correction_certificate (d : Nat) (hd : d ≤ 26) : Nonempty (CorrectionCertificate d (EpsilonSqrt.coefficient d)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22 ∨ d = 23 ∨ d = 24 ∨ d = 25 ∨ d = 26 := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst d
  · rw [floatCheckEpsilonCoefficient0]
    refine ⟨⟨53, 4503599627370497, 4503599627370498, 9007199254740992, -3461332408065495, 5545866846675497, -1, 7843040109683797, 114734634956362014553563009489835, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient1]
    refine ⟨⟨52, 5629499534213121, 1125899906842625, 4503599627370496, -2039980750754240, 2463618876616256, -2, 8814110846024984, 181411386485038807343208157348584, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient2]
    refine ⟨⟨52, 4785074604081152, 281474976710656, 0, 374493214668337, 374493214668337, -4, 5812988537052847, 669012137103182937064940646326609, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient3]
    refine ⟨⟨52, 4573968371548159, 70368744177663, -4503599627370496, 1841963195361536, -2661636432008960, -1, 5282165894675186, 81761006990602797652469317630706, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient4]
    refine ⟨⟨52, 4521191813414913, 17592186044417, 4503599627370496, -1551405480136448, 2952194147234048, -1, 5892889961658067, 81287940298625896558893742590253, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient5]
    refine ⟨⟨52, 4507997673881600, 4398046511104, 0, -984921984179200, -984921984179200, -3, 7875531337526058, 324676971316706972382173367790378, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient6]
    refine ⟨⟨52, 4504699138998271, 1099511627775, -4503599627370496, 1124525601185793, -3379074026184703, -1, 6757323234150387, 81139541330531830649893173659635, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient7]
    refine ⟨⟨52, 4503874505277440, 274877906944, 0, 21989964124160, 21989964124160, -8, 5629259027054064, 10384910624884156604276180784775696, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient8]
    refine ⟨⟨52, 4503668346847232, 68719476736, 0, 85899083777, 85899083777, -16, 5629439405359096, 2658476273902064735312882719931072520, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient9]
    refine ⟨⟨52, 4503616807239680, 17179869184, 0, -140737421246464, -140737421246464, -6, 9007177779961856, 2596153381022848598310655895855104, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient10]
    refine ⟨⟨52, 4503603922337792, 4294967296, 0, -2199022993408, -2199022993408, -12, 9007193886035456, 166153578701258108920389191384174080, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient11]
    refine ⟨⟨52, 4503600701112320, 1073741824, 0, -34359737344, -34359737344, -18, 9007197912563936, 10633825233929851653605139262535106784, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient12]
    refine ⟨⟨52, 4503599895805952, 268435456, 0, -536870908, -536870908, -24, 9007198919196686, 680564754124286228346973742352413229070, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient13]
    refine ⟨⟨52, 4503599694479360, 67108864, 0, 1125899906842624, 1125899906842624, -3, 9007199187632128, 324518556076278357005215182356480, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient14]
    refine ⟨⟨52, 4503599644147712, 16777216, 0, 70368744177664, 70368744177664, -7, 9007199237963776, 5192296868206234176440330488905728, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient15]
    refine ⟨⟨52, 4503599631564800, 4194304, 0, 4398046511104, 4398046511104, -11, 9007199250546688, 83076749775242868275148875607572480, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient16]
    refine ⟨⟨52, 4503599628419072, 1048576, 0, 274877906944, 274877906944, -15, 9007199253692416, 1329227995939658377805472395389042688, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient17]
    refine ⟨⟨52, 4503599627632640, 262144, 0, 17179869184, 17179869184, -19, 9007199254478848, 21267647933177623986094595902680596480, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient18]
    refine ⟨⟨52, 4503599627436032, 65536, 0, 1073741824, 1073741824, -23, 9007199254675456, 340282366923414343541936360782311784448, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient19]
    refine ⟨⟨52, 4503599627386880, 16384, 0, 67108864, 67108864, -27, 9007199254724608, 5444517870744918935728267753908229652480, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient20]
    refine ⟨⟨52, 4503599627374592, 4096, 0, 4194304, 4194304, -31, 9007199254736896, 87112285931799860727881022664130179371008, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient21]
    refine ⟨⟨52, 4503599627371520, 1024, 0, 262144, 262144, -35, 9007199254739968, 1393796574908322402671010911708510427284480, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient22]
    refine ⟨⟨52, 4503599627370752, 256, 0, 16384, 16384, -39, 9007199254740736, 22300745198531256966835832378341910602842368, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient23]
    refine ⟨⟨52, 4503599627370560, 64, 0, 1024, 1024, -43, 9007199254740928, 356811923176492505565771948812169578247356480, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient24]
    refine ⟨⟨52, 4503599627370512, 16, 0, 64, 64, -47, 9007199254740976, 5708990770823849665437945703624185319901888528, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient25]
    refine ⟨⟨52, 4503599627370500, 4, 0, 4, 4, -51, 9007199254740988, 91343852333181472952549509348099529423743614980, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide
  · rw [floatCheckEpsilonCoefficient26]
    refine ⟨⟨52, 4503599627370496, 0, -4503599627370496, 0, -4503599627370496, 0, 4503599627370496, 40564819207303345351494129942528, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide

end JuliaLean.Derived.Topic10.Group1.EpsilonExact

-- EpsilonCorrectionSquarePart
namespace JuliaLean.Derived.Topic10.Group1.EpsilonExact

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.base.complex
open JuliaLean.Proofs.base.complex
open Scalar.ProofsBits Scalar.ProofRound

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 5000

theorem correction_hsquare (p : Int) (d Q : Nat) (hp0 : -485 ≤ p) (hp1 : p ≤ 511)
    (hQ0 : 2^52 ≤ Q) (hQ1 : Q < 2^53) (cert : CorrectionCertificate d Q) :
    let h := pk false Q (p-52)
    F64.isfinite (F64.mul h h) = true ∧
      key64 (F64.mul h h) = (cert.R : Int)*((2^(cert.C+(2*p+970).toNat) : Nat) : Int) := by
  dsimp only
  have hh := pack_key false Q (p-52) hQ0 hQ1 (by omega) (by omega)
  simp only [SmallExact.signed, Bool.false_eq_true, ↓reduceIte] at hh
  rw [mul_key_round _ _ hh.1 hh.1, hh.2.1, hh.2.2, bne_self_eq_false]
  have hprod : ((Q*2^(p-52+1074).toNat : Nat) : Int)*((Q*2^(p-52+1074).toNat : Nat) : Int) =
      ((Q*Q : Nat) : Int)*((2^((p-52+1074).toNat+(p-52+1074).toNat) : Nat) : Int) := by
    simp only [Int.natCast_mul, Nat.pow_add, Int.natCast_mul]
    ac_rfl
  rw [hprod]
  have hQQ : 0 < Q*Q := Nat.mul_pos (by omega) (by omega)
  have hfloor : Fl.floorLog2Rat (((Q*Q : Nat) : Int)).natAbs 1 = (cert.C : Int)+52 := by
    rw [Int.natAbs_natCast]
    exact cert.squareLog
  have hr := normal_round_shift (((Q*Q : Nat) : Int)) 1
    ((p-52+1074).toNat+(p-52+1074).toNat) 2148 false (by omega) (by decide)
    (by rw [hfloor]; have hh := cert.cb; omega)
    (by rw [hfloor]; have hh := cert.cb; omega)
  simp only [Nat.one_mul] at hr
  rw [hr]
  have hnegative : decide (((Q*Q : Nat) : Int)<0) = false := by simp only [decide_eq_false_iff_not]; omega
  have he0 : (-((cert.C : Int)+52-52)).toNat = 0 := by omega
  have heC : ((cert.C : Int)+52-52).toNat = cert.C := by omega
  simp only [hnegative, Int.natAbs_natCast, cert.squareLog, he0, heC, Nat.pow_zero,
    Nat.mul_one, Nat.one_mul, cert.squareRound]
  change F64.isfinite (pk false cert.R ((cert.C : Int)+52+
      ((p-52+1074).toNat+(p-52+1074).toNat : Nat)-2148-52)) = true ∧
    key64 (pk false cert.R ((cert.C : Int)+52+
      ((p-52+1074).toNat+(p-52+1074).toNat : Nat)-2148-52)) = _
  let k : Int := (cert.C : Int)+52+
    ((p-52+1074).toNat+(p-52+1074).toNat : Nat)-2148-52
  have hk : k = 2*p+(cert.C : Int)-104 := by dsimp only [k]; omega
  have hpkey := pack_key false cert.R k cert.rb.1 cert.rb.2
    (by rw [hk]; have hcb := cert.cb; omega) (by rw [hk]; have hcb := cert.cb; omega)
  change F64.isfinite (pk false cert.R k) = true ∧ key64 (pk false cert.R k) = _
  refine ⟨hpkey.1, ?_⟩
  rw [hpkey.2.1]
  simp only [SmallExact.signed, Bool.false_eq_true, ↓reduceIte, Int.natCast_mul]
  have he : (k+1074).toNat = cert.C+(2*p+970).toNat := by rw [hk]; omega
  rw [he]

theorem correction_asquare (p : Int) (hp0 : -485 ≤ p) (hp1 : p ≤ 511) :
    F64.isfinite (F64.mul (power p) (power p)) = true ∧
      key64 (F64.mul (power p) (power p)) = ((2^(2*p+1074).toNat : Nat) : Int) := by
  rw [power_mul p p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have he : p+p = 2*p := by omega
  rw [he]
  exact ⟨(power_classes (2*p) (by omega) (by omega)).1,
    power_key (2*p) (by omega) (by omega)⟩

theorem correction_square_difference (p : Int) (d Q : Nat) (hp0 : -485 ≤ p) (hp1 : p ≤ 511)
    (hQ0 : 2^52 ≤ Q) (hQ1 : Q < 2^53) (cert : CorrectionCertificate d Q) :
    let h := pk false Q (p-52)
    let hh := F64.mul h h
    let aa := F64.mul (power p) (power p)
    F64.isfinite (F64.sub hh aa) = true ∧
      key64 (F64.sub hh aa) = (cert.A : Int)*((2^(2*p+1022).toNat : Nat) : Int) := by
  dsimp only
  have hh := correction_hsquare p d Q hp0 hp1 hQ0 hQ1 cert
  have ha := correction_asquare p hp0 hp1
  rw [sub_key_round _ _ hh.1 ha.1, hh.2, ha.2]
  have he1 : (2*p+1074).toNat = 104+(2*p+970).toNat := by omega
  have he2 : (2*p+1022).toNat = 52+(2*p+970).toNat := by omega
  have hdiff : (cert.R : Int)*((2^(cert.C+(2*p+970).toNat) : Nat) : Int)-
      ((2^(2*p+1074).toNat : Nat) : Int) =
      (cert.A : Int)*((2^(2*p+1022).toNat : Nat) : Int) := by
    rw [he1, he2, Nat.pow_add, Nat.pow_add, Nat.pow_add,
      Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, ← Int.mul_assoc,
      ← Int.natCast_mul, cert.aeq, Int.add_mul]
    simp only [Int.mul_assoc]
    omega
  rw [hdiff]
  have hlog : cert.A.log2 ≤ 52 := by
    by_cases hz : cert.A = 0
    · simp only [hz, Nat.log2_zero]; omega
    · have hh := (Nat.log2_lt hz).mpr cert.ab
      omega
  exact round_exact_key (cert.A : Int) (2*p+1022).toNat _
    (by rw [Int.natAbs_natCast]; exact cert.ab)
    (by rw [Int.natAbs_natCast]; omega)

end JuliaLean.Derived.Topic10.Group1.EpsilonExact

-- EpsilonCorrectionResidualPart
namespace JuliaLean.Derived.Topic10.Group1.EpsilonExact

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.base.complex
open JuliaLean.Proofs.base.complex
open Scalar.ProofsBits Scalar.ProofRound

set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false

abbrev ipow (k : Nat) : Int := ((2^k : Nat) : Int)

theorem ipow_mul (a b c : Nat) (h : a+b = c) : ipow a*ipow b = ipow c := by
  unfold ipow
  rw [← Int.natCast_mul, ← Nat.pow_add, h]

theorem ipow_product (a b c e : Nat) (h : a+b = c+e) : ipow a*ipow b = ipow c*ipow e := by
  rw [ipow_mul a b (a+b) rfl, ipow_mul c e (c+e) rfl, h]

theorem round_key_scaled (n : Int) (k : Nat) (s : Bool) :
    F64.roundRat (n*ipow (k+1074)) (2^2148) s = F64.roundRat (n*ipow k) (2^1074) s := by
  have hp := ipow_mul k 1074 (k+1074) rfl
  rw [← hp, ← Int.mul_assoc]
  have hd : (2^2148 : Nat) = 2^1074*2^1074 := by rw [← Nat.pow_add]
  rw [hd]
  exact Epsilon.round_scale _ _ _ _ (by have := Nat.two_pow_pos 1074; omega)

def residual (a b h : F64) : F64 :=
  let HH := F64.mul h h
  let AA := F64.mul a a
  F64.sub (F64.add (F64.fma (F64.neg b) b (F64.sub HH AA))
    (F64.fma h h (F64.neg HH))) (F64.fma a a (F64.neg AA))

theorem residual_key (p : Int) (d Q : Nat) (hp0 : -485 ≤ p) (hp1 : p ≤ 511) (hd : d ≤ 26)
    (hQ0 : 2^52 ≤ Q) (hQ1 : Q < 2^53) (cert : CorrectionCertificate d Q)
    (hHH : F64.isfinite (F64.mul (pk false Q (p-52)) (pk false Q (p-52))) = true)
    (kHH : key64 (F64.mul (pk false Q (p-52)) (pk false Q (p-52))) =
      (cert.R : Int)*ipow (cert.C+(2*p+970).toNat))
    (hAA : F64.isfinite (F64.mul (power p) (power p)) = true)
    (kAA : key64 (F64.mul (power p) (power p)) = ipow (2*p+1074).toNat)
    (hDiff : F64.isfinite (F64.sub (F64.mul (pk false Q (p-52)) (pk false Q (p-52)))
      (F64.mul (power p) (power p))) = true)
    (kDiff : key64 (F64.sub (F64.mul (pk false Q (p-52)) (pk false Q (p-52)))
      (F64.mul (power p) (power p))) = (cert.A : Int)*ipow (2*p+1022).toNat) :
    F64.isfinite (residual (power p) (power (p-d)) (pk false Q (p-52))) = true ∧
      key64 (residual (power p) (power (p-d)) (pk false Q (p-52))) = cert.K*ipow (2*p+970).toNat := by
  let a := power p
  let b := power (p-d)
  let h := pk false Q (p-52)
  let HH := F64.mul h h
  let AA := F64.mul a a
  let diff := F64.sub HH AA
  let U := (2*p+970).toNat
  have hU : (U : Int) = 2*p+970 := by dsimp only [U]; omega
  have hf := pack_key false Q (p-52) hQ0 hQ1 (by omega) (by omega)
  have hfin : F64.isfinite h = true := hf.1
  have hkey : key64 h = (Q : Int)*ipow (p+1022).toNat := by
    have he : p-52+1074 = p+1022 := by omega
    simpa only [SmallExact.signed, Bool.false_eq_true, ↓reduceIte, he, Int.natCast_mul] using hf.2.1
  have afin := (power_classes p (by omega) (by omega)).1
  have bfin := (power_classes (p-d) (by omega) (by omega)).1
  have akey : key64 a = ipow (p+1074).toNat := power_key p (by omega) (by omega)
  have bkey : key64 b = ipow (p-d+1074).toNat := power_key (p-d) (by omega) (by omega)
  have neg_fin (x : F64) (hx : F64.isfinite x = true) : F64.isfinite (F64.neg x) = true := by
    rw [Scalar.ProofMisc.neg_isfinite, hx]
  have exact_residual (n : Int) (hn : n.natAbs ≤ 2^53) (s : Bool) :
      F64.isfinite (F64.roundRat (n*ipow (U+1074)) (2^2148) s) = true ∧
      key64 (F64.roundRat (n*ipow (U+1074)) (2^2148) s) = n*ipow U := by
    rw [round_key_scaled]
    apply round_exact_key_le n U s hn
    by_cases hz : n = 0
    · subst n
      simp only [Int.natAbs_zero, Nat.log2_zero, Nat.zero_add]
      omega
    · have hlo : n.natAbs.log2 ≤ 53 := by
        have hn' : n.natAbs < 2^54 := by omega
        have hh := (Nat.log2_lt (by omega : n.natAbs ≠ 0)).mpr hn'
        omega
      omega
  have hv : F64.isfinite (F64.fma (F64.neg b) b diff) = true ∧
      key64 (F64.fma (F64.neg b) b diff) = cert.V*ipow U := by
    rw [fma_key_round _ _ _ (neg_fin b bfin) bfin hDiff, key_neg, bkey, kDiff]
    have hpowb : ipow (p-d+1074).toNat*ipow (p-d+1074).toNat =
        ipow (104-2*d)*ipow (U+1074) := ipow_product _ _ _ _ (by omega)
    have hpowd : ipow (2*p+1022).toNat*ipow 1074 = ipow 52*ipow (U+1074) :=
      ipow_product _ _ _ _ (by omega)
    have heq : -ipow (p-d+1074).toNat*ipow (p-d+1074).toNat+
        ((cert.A : Int)*ipow (2*p+1022).toNat)*ipow 1074 = cert.V*ipow (U+1074) := by
      rw [Int.neg_mul, hpowb, Int.mul_assoc (cert.A : Int), hpowd, ← Int.mul_assoc]
      rw [cert.veq]
      change -(ipow (104-2*d)*ipow (U+1074))+
        ((cert.A : Int)*ipow 52)*ipow (U+1074) =
        ((cert.A : Int)*ipow 52-ipow (104-2*d))*ipow (U+1074)
      rw [Int.sub_mul]
      omega
    change _ ∧ key64 (F64.roundRat (-ipow (p-d+1074).toNat*ipow (p-d+1074).toNat+
      ((cert.A : Int)*ipow (2*p+1022).toNat)*ipow 1074) (2^2148) _) = _
    rw [heq]
    exact exact_residual cert.V cert.vb _
  have hw : F64.isfinite (F64.fma h h (F64.neg HH)) = true ∧
      key64 (F64.fma h h (F64.neg HH)) = cert.W*ipow U := by
    rw [fma_key_round h h _ hfin hfin (neg_fin HH hHH), key_neg, hkey, kHH]
    have hpowh : ipow (p+1022).toNat*ipow (p+1022).toNat = ipow (U+1074) :=
      ipow_mul _ _ _ (by omega)
    have hpowsq : ipow (cert.C+U)*ipow 1074 = ipow cert.C*ipow (U+1074) :=
      ipow_product _ _ _ _ (by omega)
    have heq : ((Q : Int)*ipow (p+1022).toNat)*((Q : Int)*ipow (p+1022).toNat)+
        (-((cert.R : Int)*ipow (cert.C+U)))*ipow 1074 = cert.W*ipow (U+1074) := by
      calc _ = (Q : Int)*(Q : Int)*(ipow (p+1022).toNat*ipow (p+1022).toNat)-
          (cert.R : Int)*(ipow (cert.C+U)*ipow 1074) := by
            rw [Int.neg_mul, Int.sub_eq_add_neg]
            ac_rfl
        _ = _ := by
          rw [hpowh, hpowsq, cert.weq, Int.natCast_mul, Int.natCast_mul, Int.sub_mul]
          simp only [ipow, Int.mul_assoc]
    change _ ∧ key64 (F64.roundRat (((Q : Int)*ipow (p+1022).toNat)*((Q : Int)*ipow (p+1022).toNat)+
      (-((cert.R : Int)*ipow (cert.C+U)))*ipow 1074) (2^2148) _) = _
    rw [heq]
    exact exact_residual cert.W cert.wb _
  have hz : F64.isfinite (F64.fma a a (F64.neg AA)) = true ∧
      key64 (F64.fma a a (F64.neg AA)) = 0 := by
    rw [fma_key_round a a _ afin afin (neg_fin AA hAA), key_neg, akey, kAA]
    have hpowa : ipow (p+1074).toNat*ipow (p+1074).toNat =
        ipow (2*p+1074).toNat*ipow 1074 := ipow_product _ _ _ _ (by omega)
    change _ ∧ key64 (F64.roundRat (ipow (p+1074).toNat*ipow (p+1074).toNat+
      (-ipow (2*p+1074).toNat)*ipow 1074) (2^2148) _) = 0
    rw [hpowa, Int.neg_mul]
    have hcancel : ipow (2*p+1074).toNat*ipow 1074 + -(ipow (2*p+1074).toNat*ipow 1074) = 0 := by omega
    rw [hcancel]
    have he := exact_residual 0 (by decide) ((F64.signbit a != F64.signbit a) && F64.signbit (F64.neg AA))
    simpa only [Int.zero_mul] using he
  have hk : F64.isfinite (F64.add (F64.fma (F64.neg b) b diff) (F64.fma h h (F64.neg HH))) = true ∧
      key64 (F64.add (F64.fma (F64.neg b) b diff) (F64.fma h h (F64.neg HH))) = cert.K*ipow U := by
    rw [add_key_round _ _ hv.1 hw.1, hv.2, hw.2, ← Int.add_mul, ← cert.keq]
    apply round_exact_key cert.K U _ cert.kb
    have hl : cert.K.natAbs.log2 ≤ 52 := by
      have hh := (Nat.log2_lt (by have := cert.kne; omega : cert.K.natAbs ≠ 0)).mpr cert.kb
      omega
    omega
  change F64.isfinite (F64.sub _ _) = true ∧ key64 (F64.sub _ _) = cert.K*ipow U
  rw [sub_key_round _ _ hk.1 hz.1, hk.2, hz.2, Int.sub_zero]
  apply round_exact_key cert.K U _ cert.kb
  have hl : cert.K.natAbs.log2 ≤ 52 := by
    have hh := (Nat.log2_lt (by have := cert.kne; omega : cert.K.natAbs ≠ 0)).mpr cert.kb
    omega
  omega

end JuliaLean.Derived.Topic10.Group1.EpsilonExact

-- EpsilonCorrectionTailPart
namespace JuliaLean.Derived.Topic10.Group1.EpsilonExact
open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.base.complex
open JuliaLean.Proofs.base.complex
open JuliaLean.Derived.Topic10.Group1
open Scalar.ProofsBits Scalar.ProofRound
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false

theorem quotient_one (n : Nat) : Fl.roundQuotient n 1 = n := by
  simp only [Fl.roundQuotient, Nat.div_one, Nat.mod_one]
  rfl

theorem two_mul_pack (p : Int) (Q : Nat) (hp0 : -485 ≤ p) (hp1 : p ≤ 511)
    (hQ0 : 2^52 ≤ Q) (hQ1 : Q < 2^53) :
    F64.mul Fl64.two (pk false Q (p-52)) = pk false Q (p-51) := by
  have hf := pack_key false Q (p-52) hQ0 hQ1 (by omega) (by omega)
  obtain ⟨i,j,hr,he⟩ := pack_positive_rat Q (p-52) hQ0 hQ1 (by omega) (by omega)
  rw [mul_fin _ _ (by decide) (Scalar.ProofMisc.finite_not_nan _ hf.1) (by decide)
    (Scalar.ProofMisc.finite_not_inf _ hf.1), hr, hf.2.2]
  have hr2 : F64.toRat Fl64.two = (((2^52 : Nat) : Int),2^51) := by decide
  rw [hr2]
  change F64.roundRat (((2^52 : Nat) : Int)*((Q*2^i : Nat) : Int))
    (2^51*2^j) false = _
  have hn : ((2^52 : Nat) : Int)*((Q*2^i : Nat) : Int) = (Q : Int)*((2^(i+52) : Nat) : Int) := by
    rw [Nat.pow_add, Int.natCast_mul, Int.natCast_mul]
    ac_rfl
  rw [hn, ← Nat.pow_add]
  have hlog : Fl.floorLog2Rat (Q : Int).natAbs 1 = 52 := by
    rw [Int.natAbs_natCast, SmallExact.floorLog2Rat_pow Q 0 (by omega)]
    simp only [Int.natCast_zero, Int.sub_zero]
    rw [EpsilonBounds.log_mantissa Q hQ0 hQ1]
    rfl
  have hs := normal_round_shift (Q : Int) 1 (i+52) (51+j) false
    (by omega) (by decide) (by rw [hlog]; omega) (by rw [hlog]; omega)
  rw [Nat.one_mul] at hs
  rw [hs, hlog]
  have hneg : decide ((Q : Int)<0) = false := decide_eq_false (by omega)
  have hk : (52 : Int)+(i+52 : Nat)-(51+j : Nat)-52 = p-51 := by omega
  change f64Pack (decide ((Q : Int)<0))
    (Fl.roundQuotient (Q*2^(-(52-52 : Int)).toNat) (1*2^(52-52 : Int).toNat))
      ((52 : Int)+(i+52 : Nat)-(51+j : Nat)-52) = _
  rw [hneg, hk]
  simp only [Int.sub_self, Int.neg_zero, Int.toNat_zero, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
  change pk false (Fl.roundQuotient Q 1) (p-51) = _
  rw [quotient_one]

theorem pack_nonzero_positive (Q : Nat) (k : Int) (hQ0 : 2^52 ≤ Q) (hQ1 : Q < 2^53)
    (hk0 : -1074 ≤ k) (hk1 : k ≤ 971) : F64.iszero (pk false Q k) = false := by
  rw [pk_norm false Q k hQ0 hQ1 hk0 hk1]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  rw [iszero_f, tb_ofBits]
  have he0 : 1 ≤ (k+1075).toNat := by omega
  have he1 : (k+1075).toNat ≤ 2046 := by omega
  omega

theorem div_pack_key (x : F64) (Q : Nat) (k : Int) (hx : F64.isfinite x = true)
    (hQ0 : 2^52 ≤ Q) (hQ1 : Q < 2^53) (hk0 : -1074 ≤ k) (hk1 : k ≤ 971) :
    ∃ i j : Nat, (i : Int)-(j : Int) = k ∧
      F64.div x (pk false Q k) =
        F64.roundRat (key64 x*((2^j : Nat) : Int)) (Q*2^(i+1074)) (F64.signbit x) := by
  obtain ⟨i,j,hr,he⟩ := pack_positive_rat Q k hQ0 hQ1 hk0 hk1
  have hy := pack_key false Q k hQ0 hQ1 hk0 hk1
  have hyz := pack_nonzero_positive Q k hQ0 hQ1 hk0 hk1
  obtain ⟨v,_,hv⟩ := Scalar.ProofMisc.finite_den_pow x hx
  have hkx := key64_rat x hx
  rw [hv] at hkx
  refine ⟨i,j,he,?_⟩
  have hxn := Scalar.ProofMisc.finite_not_nan x hx
  have hxi := Scalar.ProofMisc.finite_not_inf x hx
  have hyn := Scalar.ProofMisc.finite_not_nan _ hy.1
  have hyi := Scalar.ProofMisc.finite_not_inf _ hy.1
  unfold F64.div
  simp only [hxn,hxi,hyn,hyi,hyz,hy.2.2,Bool.false_eq_true,Bool.false_and,
    Bool.and_false,Bool.false_or,Bool.or_false,↓reduceIte,hr,hv,Prod.fst,Prod.snd,
    Int.natAbs_natCast]
  have hs : (F64.signbit x != false) = F64.signbit x := by cases F64.signbit x <;> rfl
  rw [hs, ite_f (show ¬ (((Q*2^i : Nat) : Int) < 0) from Int.not_lt.mpr (Int.natCast_nonneg _))]
  have hn : ((F64.toRat x).1*((2^j : Nat) : Int))*((2^1074 : Nat) : Int) =
      (key64 x*((2^j : Nat) : Int))*((2^v : Nat) : Int) := by
    rw [Int.mul_right_comm (F64.toRat x).1, hkx]
    ac_rfl
  have hd : (2^v*(Q*2^i))*2^1074 = (Q*2^(i+1074))*2^v := by
    rw [Nat.pow_add]
    ac_rfl
  rw [← Epsilon.round_scale ((F64.toRat x).1*((2^j : Nat) : Int))
    (2^v*(Q*2^i)) 1074 (F64.signbit x)
      (by have := Nat.mul_pos (Nat.two_pow_pos v) (Nat.mul_pos (show 0 < Q by omega) (Nat.two_pow_pos i)); omega),
    hn,hd,Epsilon.round_scale _ _ v (F64.signbit x)
      (by have := Nat.mul_pos (show 0 < Q by omega) (Nat.two_pow_pos (i+1074)); omega)]

theorem correction_delta (p : Int) (d Q : Nat) (c : CorrectionCertificate d Q)
    (hp0 : -485 ≤ p) (hp1 : p ≤ 511) (hQ0 : 2^52 ≤ Q) (hQ1 : Q < 2^53)
    (x : F64) (hx : F64.isfinite x = true)
    (hkx : key64 x = c.K*((2^(2*p+970).toNat : Nat) : Int)) :
    F64.div x (F64.mul Fl64.two (pk false Q (p-52))) =
      pk (decide (c.K<0)) c.D (p+c.E-105) := by
  rw [two_mul_pack p Q hp0 hp1 hQ0 hQ1]
  obtain ⟨i,j,he,hr⟩ := div_pack_key x Q (p-51) hx hQ0 hQ1 (by omega) (by omega)
  rw [hr,hkx,Int.mul_assoc,← Int.natCast_mul,← Nat.pow_add]
  have hU : (((2*p+970).toNat : Nat) : Int) = 2*p+970 := by omega
  have hb := c.eb
  have hs := normal_round_shift c.K Q ((2*p+970).toNat+j) (i+1074) (F64.signbit x)
    c.kne (by omega) (by rw [c.deltaLog]; omega) (by rw [c.deltaLog]; omega)
  rw [hs,c.deltaLog]
  have he0 : (c.E-52).toNat = 0 := by omega
  have he1 : (-(c.E-52)).toNat = (52-c.E).toNat := by omega
  have hek : c.E+((2*p+970).toNat+j : Nat)-(i+1074 : Nat)-52 = p+c.E-105 := by omega
  rw [he0,he1,hek,Nat.pow_zero,Nat.mul_one,c.deltaRound]
  rfl

theorem correction_quotient_tail (p : Int) (d Q : Nat) (c : CorrectionCertificate d Q)
    (hp0 : -485 ≤ p) (hp1 : p ≤ 511) (hQ0 : 2^52 ≤ Q) (hQ1 : Q < 2^53)
    (x : F64) (hx : F64.isfinite x = true)
    (hkx : key64 x = c.K*((2^(2*p+970).toNat : Nat) : Int)) :
    F64.sub (pk false Q (p-52)) (F64.div x (F64.mul Fl64.two (pk false Q (p-52)))) =
      pk false Q (p-52) := by
  rw [correction_delta p d Q c hp0 hp1 hQ0 hQ1 x hx hkx]
  have hH := pack_key false Q (p-52) hQ0 hQ1 (by omega) (by omega)
  have hE := c.eb
  have hD := pack_key (decide (c.K<0)) c.D (p+c.E-105) c.db.1 c.db.2 (by omega) (by omega)
  let Z := (p+c.E+969).toNat
  have hZ : (Z : Int) = p+c.E+969 := by dsimp only [Z]; omega
  have hHex : (p-52+1074).toNat = (p+1022).toNat := by omega
  have hDex : (p+c.E-105+1074).toNat = Z := by dsimp only [Z]; omega
  have hHkey : key64 (pk false Q (p-52)) = (Q : Int)*((2^(p+1022).toNat : Nat) : Int) := by
    rw [hH.2.1,hHex]
    simp only [SmallExact.signed,Bool.false_eq_true,↓reduceIte,Int.natCast_mul]
  have hDkey : key64 (pk (decide (c.K<0)) c.D (p+c.E-105)) =
      SmallExact.signed (decide (c.K<0)) c.D*((2^Z : Nat) : Int) := by
    rw [hD.2.1,hDex]
    exact (SmallExact.signed_mul _ _ _).symm
  have hpow : (p+1022).toNat = (53-c.E).toNat+Z := by omega
  have hnum : key64 (pk false Q (p-52)) -
      key64 (pk (decide (c.K<0)) c.D (p+c.E-105)) = c.T*((2^Z : Nat) : Int) := by
    rw [hHkey,hDkey,c.teq,Int.sub_mul,hpow,Nat.pow_add,Int.natCast_mul,Int.mul_assoc]
  rw [sub_key_round _ _ hH.1 hD.1,hH.2.2,Bool.false_and,hnum]
  have hs := normal_round_shift c.T 1 Z 1074 false (by have := c.tpos; omega) (by decide)
    (by rw [c.finalLog]; omega) (by rw [c.finalLog]; omega)
  rw [Nat.one_mul] at hs
  rw [hs,c.finalLog]
  have hsT : decide (c.T<0) = false := decide_eq_false (by have := c.tpos; omega)
  have he0 : (-(105-c.E-52)).toNat = 0 := by omega
  have he1 : (105-c.E-52).toNat = (53-c.E).toNat := by omega
  have hek : 105-c.E+(Z : Int)-((1074 : Nat) : Int)-52 = p-52 := by omega
  rw [hsT,he0,he1,hek,Nat.pow_zero,Nat.mul_one,Nat.one_mul,c.finalRound]
  rfl

end JuliaLean.Derived.Topic10.Group1.EpsilonExact

-- EpsilonCorrectionMainPart
namespace JuliaLean.Derived.Topic10.Group1.EpsilonExact

open JuliaLean JuliaLean.Float JuliaLean.base.complex
open JuliaLean.Proofs.base.complex
open Scalar.ProofsBits Scalar.ProofRound

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 10000

theorem correction_high (p : Int) (d : Nat) (hp0 : -485 ≤ p) (hp1 : p ≤ 511) (hd : d ≤ 26) :
    Epsilon.correction (power p) (power (p-d)) (pk false (EpsilonSqrt.coefficient d) (p-52)) =
      pk false (EpsilonSqrt.coefficient d) (p-52) := by
  obtain ⟨cert⟩ := correction_certificate d hd
  have hQ := EpsilonSqrt.coefficient_bounds d hd
  have hh := correction_hsquare p d (EpsilonSqrt.coefficient d) hp0 hp1 hQ.1 hQ.2.1 cert
  have ha := correction_asquare p hp0 hp1
  have hdiff := correction_square_difference p d (EpsilonSqrt.coefficient d) hp0 hp1 hQ.1 hQ.2.1 cert
  have hr := residual_key p d (EpsilonSqrt.coefficient d) hp0 hp1 hd hQ.1 hQ.2.1 cert
    hh.1 hh.2 ha.1 ha.2 hdiff.1 hdiff.2
  exact correction_quotient_tail p d (EpsilonSqrt.coefficient d) cert hp0 hp1 hQ.1 hQ.2.1
    (residual (power p) (power (p-d)) (pk false (EpsilonSqrt.coefficient d) (p-52))) hr.1 hr.2

end JuliaLean.Derived.Topic10.Group1.EpsilonExact

-- EpsilonFinalPart
namespace JuliaLean.Derived.Topic10.Group1.Epsilon

open JuliaLean JuliaLean.Float JuliaLean.base.complex
open JuliaLean.Proofs.base.complex
open Scalar.ProofsBits Scalar.ProofRound EpsilonExact EpsilonSqrt

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 5000

theorem high_property : HighCorrectionProperty := by
  intro a d ha0 ha1 hd
  have hQ := coefficient_bounds d hd
  have hh := correction_high a d ha0 ha1 hd
  have he : pk false (coefficient d) (a-52) =
      F64.ofBits ((a+1023).toNat*2^52+(coefficient d-2^52)) := by
    rw [pk_norm false _ _ hQ.1 hQ.2.1 (by omega) (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    have heq : a-52+1075 = a+1023 := by omega
    rw [heq]
  rw [he] at hh
  exact hh

end JuliaLean.Derived.Topic10.Group1.Epsilon

namespace JuliaLean.Derived.Topic10.Group1

theorem Models1G19ComplexEpsilon_proven :
    JuliaLean.Proofs.base.complex.Models1Group19.ComplexEpsilon :=
  Epsilon.complex_epsilon_of_high Epsilon.high_property

end JuliaLean.Derived.Topic10.Group1

end
