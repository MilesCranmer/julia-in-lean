import JuliaLean.Proofs.base.complex.ieee.float_bounds
import JuliaLean.Proofs.base.complex.ieee.integers_to_float
import JuliaLean.Proofs.base.complex.ieee.binary64_reciprocal

namespace JuliaLean.Proofs.base.complex.Models1Group19

open JuliaLean JuliaLean.Float JuliaLean.base.complex
open JuliaLean.Derived.Topic10.Group1
open Scalar.ProofsBits Scalar.ProofRound Scalar.RoundMono Scalar.IntegerNearest

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 5000

private abbrev unitDen : Nat := 2^1074

private theorem distanceScale (n : Int) (d : Nat) (x : F64) (hx : x.isfinite = true) :
    (RationalDistance64 n d x).1 * (unitDen : Int) =
      ((key64 x * (d : Int) - n * (unitDen : Int)).natAbs : Int) * (x.toRat.2 : Int) := by
  have he : (x.toRat.1 * (d : Int) - n * (x.toRat.2 : Int)) * (unitDen : Int) =
      (key64 x * (d : Int) - n * (unitDen : Int)) * (x.toRat.2 : Int) := by
    rw [Int.sub_mul, Int.sub_mul, Int.mul_right_comm x.toRat.1, key64_rat x hx]
    ac_rfl
  simpa only [RationalDistance64, Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
    using congrArg (fun z : Int => (z.natAbs : Int)) he

private theorem distanceOrder (n : Int) (d : Nat) (x y : F64)
    (hx : x.isfinite = true) (hy : y.isfinite = true) :
    (RationalDistance64 n d x).1 * (RationalDistance64 n d y).2 ≤
      (RationalDistance64 n d y).1 * (RationalDistance64 n d x).2 ↔
    (key64 x * (d : Int) - n * (unitDen : Int)).natAbs ≤
      (key64 y * (d : Int) - n * (unitDen : Int)).natAbs := by
  have hp : (0 : Int) < (x.toRat.2 : Int) * (y.toRat.2 : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr (toRat_den_pos x hx)) (Int.natCast_pos.mpr (toRat_den_pos y hy))
  have hD : (0 : Int) < (unitDen : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  change (RationalDistance64 n d x).1 * (y.toRat.2 : Int) ≤
    (RationalDistance64 n d y).1 * (x.toRat.2 : Int) ↔ _
  rw [← int_le_cancel_positive hD, Int.mul_right_comm (RationalDistance64 n d x).1,
    Int.mul_right_comm (RationalDistance64 n d y).1, distanceScale n d x hx, distanceScale n d y hy,
    Int.mul_assoc, Int.mul_assoc, Int.mul_comm (y.toRat.2 : Int), int_le_cancel_positive hp]
  exact Int.ofNat_le

private theorem gridNearest (a d g b : Nat) (hd : 0 < d) (hg : 0 < g)
    (hb : (b*g)*d ≤ a) (u : Int)
    (hu : ((b*g : Nat) : Int) ≤ u → ∃ v : Int, u = v*(g : Int)) :
    (((rq a (d*g)*g : Nat) : Int)*(d : Int)-(a : Int)).natAbs ≤
      (u*(d : Int)-(a : Int)).natAbs ∧
    ((((rq a (d*g)*g : Nat) : Int)*(d : Int)-(a : Int)).natAbs =
      (u*(d : Int)-(a : Int)).natAbs →
      u ≠ ((rq a (d*g)*g : Nat) : Int) → rq a (d*g) % 2 = 0) := by
  have hh := grid_nearest a (d*g) b (Nat.mul_pos hd hg)
    (by simpa only [Nat.mul_assoc, Nat.mul_comm d g] using hb) (u*(d : Int))
    (by
      intro h
      have hbd : ((b*g : Nat) : Int)*(d : Int) ≤ u*(d : Int) := by
        simpa only [Int.natCast_mul, Int.mul_assoc, Int.mul_comm (d : Int) (g : Int)] using h
      obtain ⟨v, hv⟩ := hu ((int_le_cancel_positive (Int.natCast_pos.mpr hd)).mp hbd)
      exact ⟨v, by rw [hv, Int.natCast_mul]; ac_rfl⟩)
  rw [show (rq a (d*g) : Int)*((d*g : Nat) : Int) =
      ((rq a (d*g)*g : Nat) : Int)*(d : Int) by simp only [Int.natCast_mul]; ac_rfl] at hh
  refine ⟨hh.1, fun he hne => hh.2 he ?_⟩
  intro heq
  apply hne
  apply Int.le_antisymm <;> apply (int_le_cancel_positive (Int.natCast_pos.mpr hd)).mp
  · exact Int.le_of_eq heq
  · exact Int.le_of_eq heq.symm

private theorem roundGridValue (n : Int) (d : Nat) (s : Bool) (hn : n ≠ 0) (hd : 0 < d)
    (hlo : -1075 ≤ fl2 n.natAbs d) (hhi : fl2 n.natAbs d < 1024) :
    F64.roundRat n d s =
      pk (decide (n < 0)) (rq (n.natAbs*unitDen) (d*2^gridScale n.natAbs d))
        ((gridScale n.natAbs d : Int)-1074) := by
  let K := gridScale n.natAbs d
  rw [roundRat_eq, ite_f (by simp only [beq_iff_eq]; omega),
    ite_f (by simp only [beq_iff_eq]; exact hn), ite_f (by omega), ite_f (by omega), scale_relation]
  apply congrArg (fun q => pk (decide (n < 0)) q ((K : Int)-1074))
  change rq
    (if 0 ≤ (K : Int)-1074 then (n.natAbs,d*2^((K : Int)-1074).toNat)
      else (n.natAbs*2^(-((K : Int)-1074)).toNat,d)).1
    (if 0 ≤ (K : Int)-1074 then (n.natAbs,d*2^((K : Int)-1074).toNat)
      else (n.natAbs*2^(-((K : Int)-1074)).toNat,d)).2 =
      rq (n.natAbs*unitDen) (d*2^K)
  by_cases hk : 1074 ≤ K
  · have hki : (0 : Int) ≤ (K : Int)-1074 := by omega
    simp only [hki, ↓reduceIte, Prod.fst, Prod.snd,
      show ((K : Int)-1074).toNat = K-1074 by omega]
    have hp : 2^K = (unitDen : Nat)*2^(K-1074) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hp]
    exact rq_cross_eq _ _ _ _ (Nat.mul_pos hd (Nat.two_pow_pos _))
      (Nat.mul_pos hd (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))) (by ac_rfl)
  · have hki : ¬ (0 : Int) ≤ (K : Int)-1074 := by omega
    simp only [hki, ↓reduceIte, Prod.fst, Prod.snd,
      show (-((K : Int)-1074)).toNat = 1074-K by omega]
    have hp : 2^(1074-K)*2^K = unitDen := by
      rw [← Nat.pow_add]
      congr 1
      omega
    refine rq_cross_eq _ _ _ _ hd (Nat.mul_pos hd (Nat.two_pow_pos _)) ?_
    calc
      _ = (n.natAbs*d)*(2^(1074-K)*2^K) := by ac_rfl
      _ = _ := by rw [hp]; ac_rfl

private theorem overflowExponent (a d : Nat) (ha : 0 < a) (hd : 0 < d) :
    fl2 a d ≥ 1024 ↔ d*2^1024 ≤ a := by
  let e := fl2 a d
  have h := floatCheckFloorLog2NormalizedNat a d (by omega) (by omega)
  change (if 0 ≤ e then d*2^e.toNat ≤ a ∧ a < 2*(d*2^e.toNat)
    else d ≤ a*2^(-e).toNat ∧ a*2^(-e).toNat < 2*d) at h
  change e ≥ 1024 ↔ _
  by_cases he : 0 ≤ e
  · rw [if_pos he] at h
    constructor
    · intro hge
      exact Nat.le_trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide) (by omega))) h.1
    · intro hab
      by_cases he' : 1024 ≤ e
      · exact he'
      · have hup := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat))
          (show e.toNat+1 ≤ 1024 by omega))
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2] at hup
        omega
  · rw [if_neg he] at h
    have hlo := Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat))
      (show 1 ≤ (-e).toNat by omega))
    have hpow := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat))
      (show 0 ≤ 1024 by decide))
    simp only [Nat.pow_one] at hlo
    simp only [Nat.pow_zero, Nat.mul_one] at hpow
    omega

private theorem overflowGrid (a d : Nat) (hd : 0 < d) :
    2^53 ≤ rq (a*unitDen) (d*2^2045) ↔ (2^1024-2^970)*d ≤ a := by
  rw [show (2^53 : Nat) = (2^53-1)+1 by decide, Nat.succ_le_iff,
    rq_gt_iff _ _ _ (Nat.mul_pos hd (Nat.two_pow_pos _))]
  have hfactor : (2*((2^53 : Nat)-1)+1) * (d*2^2045) =
      (2^1024-2^970)*d*(2*unitDen) := by
    have h : (2*((2^53 : Nat)-1)+1)*2^2045 = (2^1024-2^970)*(2*unitDen) := by decide
    calc
      _ = ((2*((2^53 : Nat)-1)+1)*2^2045)*d := by ac_rfl
      _ = _ := by rw [h]; ac_rfl
  rw [hfactor, show ((2^53 : Nat)-1)%2 = 1 by decide,
    show 2*(a*unitDen) = a*(2*unitDen) by ac_rfl]
  simp only [and_true]
  have hp : 0 < 2*unitDen := by decide
  rw [(eq_comm : a*(2*unitDen) = _ ↔ _), ← Nat.le_iff_lt_or_eq]
  exact Nat.mul_le_mul_right_iff hp

private theorem infSpec (s : Bool) : Infinite64 (F64.inf s) ∧ (F64.inf s).signbit = s := by
  unfold Infinite64
  cases s <;> decide

private theorem zeroSpec (s : Bool) : NumericalZero64 (F64.zero s) ∧ (F64.zero s).signbit = s := by
  unfold NumericalZero64
  cases s <;> decide

private theorem zeroKey (s : Bool) : (F64.zero s).isfinite = true ∧ key64 (F64.zero s) = 0 := by
  cases s <;> decide

private theorem finiteNearest (n : Int) (d : Nat) (x : F64)
    (hx : x.isfinite = true)
    (hkey : ∀ y : F64, y.isfinite = true →
      let ex := (key64 x * (d : Int) - n*(unitDen : Int)).natAbs
      let ey := (key64 y * (d : Int) - n*(unitDen : Int)).natAbs
      ex ≤ ey ∧ (ex = ey → key64 y ≠ key64 x → x.toBits % 2 = 0)) :
    ∀ y : F64, y.isfinite = true →
      (RationalDistance64 n d x).1 * (RationalDistance64 n d y).2 ≤
        (RationalDistance64 n d y).1 * (RationalDistance64 n d x).2 ∧
      ((RationalDistance64 n d x).1 * (RationalDistance64 n d y).2 =
        (RationalDistance64 n d y).1 * (RationalDistance64 n d x).2 →
        F64.eq x y = false → x.toBits % 2 = 0) := by
  intro y hy
  obtain ⟨hmin, htie⟩ := hkey y hy
  refine ⟨(distanceOrder n d x y hx hy).mpr hmin, ?_⟩
  intro he hne
  apply htie (Nat.le_antisymm hmin ((distanceOrder n d y x hy hx).mp (Int.le_of_eq he.symm)))
  intro h
  rw [key64_equal x y hx hy h.symm] at hne
  contradiction

private theorem finiteGridNearest (n : Int) (d K q : Nat) (x : F64)
    (hd : 0 < d) (hnorm : 0 < K → (2^52*2^K)*d ≤ n.natAbs*unitDen)
    (hq : q = rq (n.natAbs*unitDen) (d*2^K))
    (hk : key64 x = if n < 0 then -((q*2^K : Nat) : Int) else ((q*2^K : Nat) : Int))
    (hp : q % 2 = 0 → x.toBits % 2 = 0) (y : F64) :
    let ex := (key64 x * (d : Int) - n*(unitDen : Int)).natAbs
    let ey := (key64 y * (d : Int) - n*(unitDen : Int)).natAbs
    ex ≤ ey ∧ (ex = ey → key64 y ≠ key64 x → x.toBits % 2 = 0) := by
  dsimp only
  let b := if K = 0 then 0 else 2^52
  let u := if n < 0 then -key64 y else key64 y
  have hb : (b*2^K)*d ≤ n.natAbs*unitDen := by
    by_cases h : K = 0
    · simp [b, h]
    · simpa only [b, h, ↓reduceIte] using hnorm (by omega)
  have hu : ((b*2^K : Nat) : Int) ≤ u → ∃ v : Int, u = v*(2^K : Nat) := by
    intro huv
    by_cases h : K = 0
    · exact ⟨u, by simp [h]⟩
    · have h' : (((2^52*2^K : Nat)) : Int) ≤
          (if decide (n < 0) then -key64 y else key64 y) := by
        simpa only [b, h, u, ↓reduceIte, decide_eq_true_eq] using huv
      simpa only [u, decide_eq_true_eq] using key64_grid y K (decide (n < 0)) h'
  have h := gridNearest (n.natAbs*unitDen) d (2^K) b hd (Nat.two_pow_pos _) hb u hu
  rw [← hq] at h
  rw [hk]
  by_cases hneg : n < 0
  · have hn : -(n.natAbs : Int) = n := by omega
    have hnD : n*(unitDen : Int) = -((n.natAbs*unitDen : Nat) : Int) := by
      rw [Int.natCast_mul, ← Int.neg_mul, hn]
    have hy : key64 y*(d : Int) - n*(unitDen : Int) =
        -(u*(d : Int)-((n.natAbs*unitDen : Nat) : Int)) := by
      rw [hnD]
      simp only [u, hneg, ↓reduceIte, Int.neg_mul]; omega
    rw [if_pos hneg, hy, hnD, Int.neg_mul,
      show -(((q*2^K : Nat) : Int)*(d : Int)) - -((n.natAbs*unitDen : Nat) : Int) =
        -(((q*2^K : Nat) : Int)*(d : Int) - ((n.natAbs*unitDen : Nat) : Int)) by omega]
    simp only [Int.natAbs_neg]
    exact ⟨h.1, fun he hne => hp (h.2 he (by simp only [u, hneg, ↓reduceIte]; omega))⟩
  · have hn := Int.natAbs_of_nonneg (show 0 ≤ n by omega)
    simp only [u, hneg, ↓reduceIte, Int.natCast_mul, hn] at h
    simp only [hneg, ↓reduceIte, Int.natCast_mul]
    exact ⟨h.1, fun he hne => hp (h.2 he hne)⟩

private theorem rationalNearest (n : Int) (d : Nat) (s : Bool) (hd : 0 < d) :
    NearestRational64 n d s (F64.roundRat n d s) := by
  let x := F64.roundRat n d s
  have hsign := (floatCheckRoundRatClass n d s (Nat.ne_of_gt hd)).2
  have finite (hx : x.isfinite = true)
      (hk : ∀ y : F64, y.isfinite = true →
        let ex := (key64 x * (d : Int) - n*(unitDen : Int)).natAbs
        let ey := (key64 y * (d : Int) - n*(unitDen : Int)).natAbs
        ex ≤ ey ∧ (ex = ey → key64 y ≠ key64 x → x.toBits % 2 = 0)) :=
    And.intro hx (And.intro hsign (finiteNearest n d x hx hk))
  change NearestRational64 n d s x
  unfold NearestRational64
  refine ⟨hd, ?_⟩
  by_cases hn : n = 0
  · subst n
    have hx : x = F64.zero s := by simp [x, F64.roundRat, Nat.ne_of_gt hd]
    rw [if_neg (by simpa only [Int.natAbs_zero] using
      Nat.not_le.mpr (Nat.mul_pos (by decide : 0 < (2^1024-2^970 : Nat)) hd))]
    apply finite (hx ▸ (zeroKey s).1)
    intro y _
    rw [hx, (zeroKey s).2]
    simp only [Int.zero_mul, Int.sub_zero, Int.natAbs_zero, Nat.zero_le, true_and]
    intro _ _
    cases s <;> decide
  let a := n.natAbs
  let e := fl2 a d
  have ha : 0 < a := Int.natAbs_pos.mpr hn
  by_cases he : 1024 ≤ e
  · have htop := (overflowExponent a d ha hd).mp he
    have hc : (2^1024-2^970)*d ≤ a := Nat.le_trans
      (by rw [Nat.mul_comm d]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)) htop
    rw [if_pos hc]
    rw [show x = F64.inf (decide (n < 0)) by
      have he' : fl2 n.natAbs d ≥ 1024 := he
      simp only [x, roundRat_eq, Nat.ne_of_gt hd, hn, beq_iff_eq, he', ↓reduceIte]]
    exact infSpec _
  have he' : ¬ fl2 n.natAbs d ≥ 1024 := he
  by_cases htiny : e < -1075
  · have h := floatCheckFloorLog2NormalizedNat a d (by omega) (by omega)
    change (if 0 ≤ e then _ else _) at h
    rw [if_neg (by omega)] at h
    have hsmall : 2*(a*unitDen) ≤ d := by
      have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1076 ≤ (-e).toNat by omega)
      have hb := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a hp) h.2
      have hpow : (2^1076 : Nat) = unitDen*4 := by decide
      rw [hpow, ← Nat.mul_assoc] at hb
      omega
    have hcut : ¬ (2^1024-2^970)*d ≤ a := by
      have h1 := Nat.le_mul_of_pos_left d (by decide : 0 < (2^1024-2^970 : Nat))
      have h2 := Nat.le_mul_of_pos_right a (by decide : 0 < unitDen)
      omega
    rw [if_neg hcut]
    have hx : x = F64.zero (decide (n < 0)) := by
      have ht' : fl2 n.natAbs d < -1075 := htiny
      simp only [x, roundRat_eq, Nat.ne_of_gt hd, hn, beq_iff_eq, he', ht', ↓reduceIte]
    apply finite (by rw [hx]; exact (zeroKey _).1)
    intro y _
    have hq : 0 = rq (a*unitDen) (d*2^0) := by
      have hgt := rq_gt_iff (a*unitDen) d 0 hd
      simp only [Nat.mul_zero, Nat.zero_add, Nat.one_mul, Nat.zero_mod, Nat.zero_ne_one,
        and_false, or_false] at hgt
      rw [Nat.pow_zero, Nat.mul_one]
      omega
    apply finiteGridNearest n d 0 0 x hd (by omega) hq
    · rw [hx, (zeroKey _).2]; simp
    · intro _; rw [hx]; cases decide (n < 0) <;> decide
  have ht' : ¬ fl2 n.natAbs d < -1075 := htiny
  let K := gridScale a d
  let q := rq (a*unitDen) (d*2^K)
  have hx : x = pk (decide (n < 0)) q ((K : Int)-1074) :=
    roundGridValue n d s hn hd (by omega) (by omega)
  have hK : K ≤ 2045 := by dsimp only [K, gridScale]; change ¬ 1024 ≤ fl2 a d at he; omega
  have hb := grid_bounds a d ha hd
  have hqhi : q ≤ 2^53 := rq_upper_bound _ _ _ (Nat.mul_pos hd (Nat.two_pow_pos _))
    (by simpa only [K, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hb.1)
  have hqlo (hk0 : 0 < K) : 2^52 ≤ q := rq_lower_bound _ _ _ (Nat.mul_pos hd (Nat.two_pow_pos _))
    (by simpa only [K, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hb.2 hk0)
  have hover : (2^1024-2^970)*d ≤ a ↔ K = 2045 ∧ q = 2^53 := by
    constructor
    · intro hcut
      have hK' : K = 2045 := by
        by_cases hne : K = 2045
        · exact hne
        · have hle : K ≤ 2044 := by omega
          have hup : (2^53*2^K)*d ≤ (2^53*2^2044)*d :=
            Nat.mul_le_mul_right d (Nat.mul_le_mul_left (2^53)
              (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hle))
          have hlo := Nat.mul_le_mul_right unitDen hcut
          have hc : (2^53 : Nat)*2^2044 ≤ (2^1024-2^970)*unitDen := by decide
          have hcap := Nat.mul_le_mul_right d hc
          have ha' : a*unitDen < (2^53*2^K)*d := hb.1
          rw [Nat.mul_right_comm] at hlo
          omega
      have hqtop := (overflowGrid a d hd).mpr hcut
      change 2^53 ≤ rq (a*unitDen) (d*2^2045) at hqtop
      have hqtop' : 2^53 ≤ q := by simpa only [q, hK'] using hqtop
      exact ⟨hK', by omega⟩
    · rintro ⟨hK', hq'⟩
      apply (overflowGrid a d hd).mp
      simpa only [q, hK'] using Nat.le_of_eq hq'.symm
  by_cases hc : (2^1024-2^970)*d ≤ a
  · obtain ⟨hk, hq⟩ := hover.mp hc
    rw [if_pos hc, hx, hk, hq]
    have hp (sg : Bool) : pk sg (2^53) ((2045 : Nat) - (1074 : Int)) = F64.inf sg := by
      cases sg <;> decide
    rw [hp]
    exact infSpec _
  rw [if_neg hc]
  have hpacked : x.isfinite = true ∧
      key64 x = if n < 0 then -((q*2^K : Nat) : Int) else ((q*2^K : Nat) : Int) := by
    rw [hx]
    have heq : (if n < 0 then -((q*2^K : Nat) : Int) else ((q*2^K : Nat) : Int)) =
        if decide (n < 0) then -((q*2^K : Nat) : Int) else ((q*2^K : Nat) : Int) := by
      by_cases hn' : n < 0 <;> simp [hn']
    rw [heq]
    by_cases htop : K = 2045
    · have hq' : q < 2^53 := by
        by_cases h : q < 2^53
        · exact h
        · exact False.elim (hc (hover.mpr ⟨htop, by omega⟩))
      have hq'' := hqlo (by omega)
      rw [pk_norm _ _ _ hq'' hq' (by omega) (by omega),
        show ((K : Int)-1074+1075).toNat = K+1 by omega, ← Nat.add_assoc]
      simpa only [Nat.add_sub_cancel] using
        key64_norm (decide (n < 0)) (K+1) q (by omega) (by omega) hq'' hq'
    · exact pk_grid_key _ _ _ hqhi (by omega) hqlo
  apply finite hpacked.1
  intro y _
  exact finiteGridNearest n d K q x hd hb.2 rfl hpacked.2
    (fun h => by rw [hx]; exact pk_integer_even _ _ _ hqhi h) y

private theorem scalarQuotient64 (a b : F64) : ScalarQuotient64 a b (F64.div a b) := by
  have nan (x : F64) (h : F64.isnan x = true) :
      F64.isnan (f64QuietNaN x) = true := floatCheckQuietNan x h
  have invalid : f64InvalidNaN.isnan = true := by decide
  have inf (x : F64) : Infinite64 x ↔ F64.isinf x = true := (isinf_iff x).symm
  have hz (x : F64) : NumericalZero64 x ↔ F64.iszero x = true := (iszero_iff x).symm
  unfold ScalarQuotient64
  simp only [floatCheckNaNSpec, inf, hz]
  rw [f64_div_eq]
  by_cases hna₀ : a.isnan = true
  · simpa [hna₀] using nan a hna₀
  by_cases hnb₀ : b.isnan = true
  · simpa [hna₀, hnb₀] using nan b hnb₀
  have hna := Bool.eq_false_iff.mpr hna₀
  have hnb := Bool.eq_false_iff.mpr hnb₀
  have hi (s : Bool) : (F64.inf s).isinf = true ∧ (F64.inf s).signbit = s :=
    ⟨(inf _).mp (infSpec s).1, (infSpec s).2⟩
  have hzero (s : Bool) : (F64.zero s).iszero = true ∧ (F64.zero s).signbit = s :=
    ⟨(hz _).mp (zeroSpec s).1, (zeroSpec s).2⟩
  cases hia : a.isinf <;> cases hib : b.isinf <;> cases hza : a.iszero <;> cases hzb : b.iszero <;>
    simp only [hna, hnb, hia, hib, hza, hzb, Bool.false_and, Bool.and_false,
      Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true,
      Bool.false_eq_true, ↓reduceIte, false_or, or_false, true_or, or_true, false_and,
      and_false, true_and, and_true, not_true_eq_false, not_false_eq_true, false_implies,
      true_implies, hi, hzero, invalid]
  all_goals first
    | solve | exact invalid
    | solve | cases hza.symm.trans (floatCheckInfNonzero a hia)
    | solve | cases hzb.symm.trans (floatCheckInfNonzero b hib)
    | skip
  all_goals
    have hfa := Reciprocal.finite_of_classes a hna hia
    have hfb := Reciprocal.finite_of_classes b hnb hib
    have hbn : 0 < (b.toRat.1).natAbs := by
      apply Int.natAbs_pos.mpr
      intro h
      have hzero := (Reciprocal.rational_zero_iff b hfb).mp h
      rw [hzb] at hzero
      cases hzero
    exact rationalNearest _ _ _ (Nat.mul_pos (toRat_den_pos a hfa) hbn)

theorem ComplexScalarDivision_proven : ComplexScalarDivision := by
  constructor
  · intro z x
    exact ⟨scalarQuotient64 z.re x, scalarQuotient64 z.im x⟩
  · intro t s z x
    have h := rootIntegerNearestCore_proven
    exact ⟨⟨F64.ofJInt z.re, F64.ofJInt x, h t z.re, h s x, scalarQuotient64 _ _⟩,
      ⟨F64.ofJInt z.im, F64.ofJInt x, h t z.im, h s x, scalarQuotient64 _ _⟩⟩

theorem ComplexScalarDivisionReasonable_proven : ComplexScalarDivisionReasonable :=
  ComplexScalarDivisionReasonable_weaken ComplexScalarDivision_proven

end JuliaLean.Proofs.base.complex.Models1Group19
