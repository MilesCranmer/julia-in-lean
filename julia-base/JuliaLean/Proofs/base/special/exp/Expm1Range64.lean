import JuliaLean.Proofs.base.special.exp.Expm1Scale64

namespace JuliaLean.Proofs.base.special.exp.Expm1Range64

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov JuliaLean.base.special.exp
open JuliaLean.Proofs.RemainingGaps Binary64Rounding
open Expm1Intervals Expm1Range Expm1Scale64 Float64Reduction
open scoped Rat

set_option maxRecDepth 4096
set_option maxHeartbeats 100000
set_option exponentiation.threshold 4096

private def reconstruction (k : Int) (u l p : F64) : F64 :=
  if k ≥ 106 then FP.mul (FP.mul (scale (k-1)) (FP.add u (FP.muladd u p l))) (FP.ofInt .f64 2)
  else if k ≥ 53 then FP.mul (scale k) (FP.add u (FP.muladd u p (FP.sub l (scale (-k)))))
  else if k ≤ -2 then FP.sub (FP.mul (scale k) (FP.add u (FP.muladd u p l))) (FP.ofInt .f64 1)
  else FP.mul (scale k) (FP.add (FP.sub u (scale (-k))) (FP.fma u p l))

private theorem reconstruction_range (k : Int) (u l p : F64) (hkL : -1022 ≤ k) (hkU : k ≤ 1024)
    (hu : Box64 4503599627370496 8982844293129177 u) (hl : Box64 0 1 l)
    (hp : Box64 (-6305039478320) 6305039478320 p) :
    (reconstruction k u l p).isnan = false ∧ FP.le (FP.ofInt .f64 (-1)) (reconstruction k u l p) = true := by
  have huv := box64_value hu
  have hlv := box64_value hl
  have hpv := box64_value hp
  have hp' := mul_bound (value u) (value p) 2 (1 /. 500)
    (by interval) (by interval) (by interval) (by interval)
  let c := FP.fma u p l
  obtain ⟨hcf, hcL, hcU⟩ := fma64_near u p l hu.1 hp.1 hl.1 (by interval) (by interval)
  change -eps64 ≤ value c - (value u*value p+value l) at hcL
  change value c - (value u*value p+value l) ≤ eps64 at hcU
  let y := FP.add u c
  obtain ⟨hyf, hyL, hyU⟩ := add64_near u c hu.1 hcf (by interval) (by interval)
  change -eps64 ≤ value y - (value u+value c) at hyL
  change value y - (value u+value c) ≤ eps64 at hyU
  have hypos : 0 < value y := by interval
  unfold reconstruction
  split
  · rename_i h
    have ht := scale_finite (k-1) (by omega) (by omega)
    have hm := mul_class (scale (k-1)) y ht.1 hyf ht.2 hypos
    have h' := double_class _ hm.1 hm.2
    exact ⟨h'.1, nonnegative_at_least_neg_one .f64 _ h'.1 h'.2⟩
  rename_i htop
  have ht := scale_finite k hkL (by omega)
  split
  · rename_i h
    let z := scale (-k)
    have hz := scale_finite (-k) (by omega) (by omega)
    have hzU := scale_le (-k) (-1) (by omega) (by omega) (by decide)
    rw [show value (scale (-1)) = 1 /. 2 by decide] at hzU
    let w := FP.sub l z
    obtain ⟨hwf, hwL, hwU⟩ := sub64_near l z hl.1 hz.1 (by interval) (by interval)
    let a := FP.fma u p w
    obtain ⟨haf, haL, haU⟩ := fma64_near u p w hu.1 hp.1 hwf (by interval) (by interval)
    let b := FP.add u a
    obtain ⟨hbf, hbL, hbU⟩ := add64_near u a hu.1 haf (by interval) (by interval)
    have hm := mul_class (scale k) b ht.1 hbf ht.2 (by change 0 < value (FP.add u a); interval)
    exact ⟨hm.1, nonnegative_at_least_neg_one .f64 _ hm.1 hm.2⟩
  rename_i hmid
  split
  · rename_i h
    have htU := scale_le k (-2) hkL h (by decide)
    rw [show value (scale (-2)) = 1 /. 4 by decide] at htU
    have hb := mul_bound (value (scale k)) (value y) (1 /. 4) 3
      (by interval) htU (by interval) (by interval)
    have hfy := (mul64_near (scale k) y ht.1 hyf (by interval) (by interval)).1
    have hm := mul_class (scale k) y ht.1 hyf ht.2 hypos
    exact sub_one_range _ hfy (by
      have hn := (finite_numerator_sign _ hfy).1 hm.2
      change (0 : Int) /. 1 ≤ value (FP.mul (scale k) y)
      apply (div_le (show (0 : Int) < 1 by decide)
        (Int.natCast_pos.mpr (finite_denominator_positive _ hfy))).mpr
      omega)
  rename_i hlow
  let z := scale (-k)
  have hz := scale_finite (-k) (by omega) (by omega)
  have hzU := scale_le (-k) 1 (by omega) (by omega) (by decide)
  rw [show value (scale 1) = 2 by decide] at hzU
  let w := FP.sub u z
  obtain ⟨hwf, hwL, hwU⟩ := sub64_near u z hu.1 hz.1 (by interval) (by interval)
  let a := FP.add w c
  obtain ⟨haf, haL, haU⟩ := add64_near w c hwf hcf (by interval) (by interval)
  by_cases hk : 1 ≤ k
  · have hz' := scale_le (-k) (-1) (by omega) (by omega) (by decide)
    rw [show value (scale (-1)) = 1 /. 2 by decide] at hz'
    have hm := mul_class (scale k) a ht.1 haf ht.2 (by interval)
    exact ⟨hm.1, nonnegative_at_least_neg_one .f64 _ hm.1 hm.2⟩
  have hk' : k = -1 ∨ k = 0 := by omega
  have hv : (-1 : Rat) ≤ value (scale k)*value a := by
    rcases hk' with he | he
    · have hhalf : value (scale k) = 1 /. 2 := he ▸ (by decide : value (scale (-1)) = 1 /. 2)
      rw [hhalf]
      interval
    · have hone : value (scale k) = 1 := he ▸ (by decide : value (scale 0) = 1)
      have hz1 : value z = 1 := by dsimp only [z]; rw [he]; decide
      rw [hone]
      interval
  exact mul_range _ _ ht.1 haf hv

private theorem lower_cutoffs (x : F64) (hn : x.isnan = false)
    (hlo : FP.lt x expm1Limits.min64 = false) :
    FP.lt x (minExp64 .e) = false ∧ FP.lt x (FP.neg (subnormExp64 .e)) = false := by
  let l := expm1Limits.min64
  change FP.lt x l = false at hlo
  have hc : l.signbit = true ∧ l.iszero = false ∧ l.isnan = false := by decide
  have lower (t : F64) (ht : t.signbit = true) (hz : t.iszero = false)
      (hnt : t.isnan = false) (hb : l.toBits ≤ t.toBits) : FP.lt x t = false := by
    cases hs : x.signbit
    · simp [FP.lt, Fl.lt, hn, hs, ht, hz, hnt]
    · have h : x.toBits ≤ l.toBits := by simpa [FP.lt, Fl.lt, hn, hs, hc.1, hc.2.1, hc.2.2] using hlo
      simp [FP.lt, Fl.lt, hn, hs, ht, hz, hnt, Nat.not_lt_of_ge (Nat.le_trans h hb)]
  exact ⟨lower _ (by decide) (by decide) (by decide) (by decide),
    lower _ (by decide) (by decide) (by decide) (by decide)⟩

private theorem exponent_bounds (j : Int) (hl : -261632 ≤ j) (hu : j ≤ 262144) :
    -1022 ≤ j.fdiv 256 ∧ j.fdiv 256 ≤ 1024 := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide : (0 : Int) ≤ 256)]
  omega

private theorem reconstruction_words (k : Int) (u l p : F64) :
    let f := fun bits : Int => (Fl.ofBits (JInt.wrap .u64 bits).val.toNat : F64)
    (if k ≥ 106 then FP.mul (FP.mul (f ((1022+k)*2^52)) (FP.add u (FP.muladd u p l))) (FP.ofInt .f64 2)
      else if k ≥ 53 then FP.mul (f ((1023+k)*2^52)) (FP.add u (FP.muladd u p (FP.sub l (f ((1023-k)*2^52)))))
      else if k ≤ -2 then FP.sub (FP.mul (f ((1023+k)*2^52)) (FP.add u (FP.muladd u p l))) (FP.ofInt .f64 1)
      else FP.mul (f ((1023+k)*2^52)) (FP.add (FP.sub u (f ((1023-k)*2^52))) (FP.fma u p l))) =
      reconstruction k u l p := by
  dsimp only [reconstruction, scale]
  rw [show 1022+k = 1023+(k-1) by omega, show 1023-k = 1023+(-k) by omega]

theorem table_range (x : F64) (hn : x.isnan = false)
    (hlo : FP.lt x expm1Limits.min64 = false) (hhi : FP.lt expm1Limits.max64 x = false) :
    let v := expm164With.expm1Table64 x
    v.isnan = false ∧ FP.le (FP.ofInt .f64 (-1)) v = true := by
  let y := FP.muladd x (logBo256Inv .e) magicRoundConst64
  let n := JInt.wrap .i32 (JuliaLean.base.float.reinterpret_Unsigned_Float64 y).val
  let q := FP.sub y magicRoundConst64
  let r := FP.muladd q (logBo256L .e) (FP.muladd q (logBo256U .e) x)
  let k := n.val.fdiv 256
  let p := expm1bKernel .e r
  have hcut := lower_cutoffs x hn hlo
  obtain ⟨_, _, _, _, _, hjU, hjL, _, _⟩ := reduce_index_with .e true x hn hhi hcut.1
  have hjL := hjL hcut.2
  change -261632 ≤ n.val at hjL
  change n.val ≤ 262144 at hjU
  have hk : -1022 ≤ k ∧ k ≤ 1024 := exponent_bounds n.val hjL hjU
  have hp := (kernel_box .e r (reduce_residual_with .e true x hn hhi hcut.1)).1
  have h := table_boxes n
  let v := reconstruction k (tableUnpack n).1 (tableUnpack n).2 p
  have he : expm164With.expm1Table64 x = v :=
    reconstruction_words k (tableUnpack n).1 (tableUnpack n).2 p
  change (expm164With.expm1Table64 x).isnan = false ∧
    FP.le (FP.ofInt .f64 (-1)) (expm164With.expm1Table64 x) = true
  rw [he]
  exact reconstruction_range k (tableUnpack n).1 (tableUnpack n).2 p hk.1 hk.2 h.1 h.2 hp

end JuliaLean.Proofs.base.special.exp.Expm1Range64
