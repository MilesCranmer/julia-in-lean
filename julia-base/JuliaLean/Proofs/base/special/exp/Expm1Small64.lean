import JuliaLean.Proofs.base.special.exp.Expm1Intervals

namespace JuliaLean.Proofs.base.special.exp.Expm1Small64

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov
open Float64Reduction

set_option maxRecDepth 4096
set_option exponentiation.threshold 4096

private def coeffs : List (FV .f64) :=
  [FP.lit .f64 0x3fc5555555555549, FP.lit .f64 0x3fa55555555554b6,
    FP.lit .f64 0x3f8111111111a9f3, FP.lit .f64 0x3f56c16c16ce14c6,
    FP.lit .f64 0x3f2a01a01159dd2d, FP.lit .f64 0x3efa019f635825c4,
    FP.lit .f64 0x3ec71e14bfe3db59, FP.lit .f64 0x3e928295484734ee,
    FP.lit .f64 0x3e5a2836aa646b96]

theorem polynomial64 (x : FV .f64) (hx : Box64 (-1351079888211149) 1351079888211149 x) :
    Box64 0 810449036620401 (JuliaLean.MathCov.Exp.horner x coeffs) := by
  have step := fma_box64 1351079888211149
  have h₁ := step 109710763 1242191137 1242191138 0 1275104368 x
    (FP.lit .f64 0x3e5a2836aa646b96) (FP.lit .f64 0x3e928295484734ee)
    (by decide) hx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₂ := step 1275104368 12411115516 12411115517 0 12793646829 x _
    (FP.lit .f64 0x3ec71e14bfe3db59)
    (by decide) hx h₁ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₃ := step 12793646829 111696372568 111696372569 0 115534466619 x _
    (FP.lit .f64 0x3efa019f635825c4)
    (by decide) hx h₂ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₄ := step 115534466619 893571336910 893571336911 0 928231676898 x _
    (FP.lit .f64 0x3f2a01a01159dd2d)
    (by decide) hx h₃ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₅ := step 928231676898 6254999483269 6254999483270 0 6533468986341 x _
    (FP.lit .f64 0x3f56c16c16ce14c6)
    (by decide) hx h₄ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₆ := step 6533468986341 37529996895059 37529996895060 0 39490037590964 x _
    (FP.lit .f64 0x3f8111111111a9f3)
    (by decide) hx h₅ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₇ := step 39490037590964 187649984473765 187649984473766 0 199496995751057 x _
    (FP.lit .f64 0x3fa55555555554b6)
    (by decide) hx h₆ (by decide) (by decide) (by decide) (by decide) (by decide)
  exact step 199496995751057 750599937895081 750599937895082 0 810449036620401 x _
    (FP.lit .f64 0x3fc5555555555549)
    (by decide) hx h₇ (by decide) (by decide) (by decide) (by decide) (by decide)

open JuliaLean.C in
private theorem unsigned_roundtrip (b : BitVec IntTy.u64.bits) : fromJInt (toJInt .u64 b) = b := by
  apply BitVec.eq_of_toNat_eq
  have hb := b.isLt
  have h : wrapInt .u64 (b.toNat : Int) = (b.toNat : Int) := by
    apply wrapInt_of_inRange
    change 0 ≤ (b.toNat : Int) ∧ (b.toNat : Int) ≤ 18446744073709551615
    change b.toNat < 18446744073709551616 at hb
    omega
  change ((BitVec.ofInt 64 (wrapInt .u64 (b.toNat : Int))).toNat) = b.toNat
  change b.toNat < 2^64 at hb
  rw [h, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]

open JuliaLean.C JuliaLean.base.twiceprecision in
private theorem truncate_word (x : FV .f64) :
    truncbitsF64 x (JInt.wrap .i64 27) = Fl.ofBits (0xfffffffff8000000 &&& x.toBits) := by
  let mask := JuliaLean.base.int.shl_Int (JuliaLean.base.int.typemax .u64) (JInt.wrap .i64 27)
  have hmask : (fromJInt mask).toNat = 0xfffffffff8000000 := by decide
  let w := BitVec.ofNat IntTy.u64.bits x.toBits
  have hx : w.toNat = x.toBits := Nat.mod_eq_of_lt x.bits.isLt
  change Fl.ofBits (fromJInt (toJInt .u64 (fromJInt mask &&& fromJInt (toJInt .u64 w)))).toNat = _
  simp only [unsigned_roundtrip, BitVec.toNat_and, hmask, hx]

open JuliaLean.Proofs.RemainingGaps JuliaLean.base.twiceprecision in
theorem truncate_magnitude (x : FV .f64) (hx : x.isfinite = true) :
    let y := truncbitsF64 x (JInt.wrap .i64 27)
    y.isfinite = true ∧ y.toRat.1.natAbs*x.toRat.2 ≤ x.toRat.1.natAbs*y.toRat.2 := by
  let y := truncbitsF64 x (JInt.wrap .i64 27)
  have hb : 0xfffffffff8000000 &&& x.toBits < 2^64 :=
    Nat.lt_of_le_of_lt Nat.and_le_right x.bits.isLt
  have hm : y.magnitude ≤ x.magnitude := by
    change (truncbitsF64 x (JInt.wrap .i64 27)).magnitude ≤ x.magnitude
    rw [truncate_word]
    change ((0xfffffffff8000000 &&& x.toBits) % 2^64) % 2^63 ≤ x.toBits % 2^63
    rw [Nat.mod_eq_of_lt hb, Nat.and_mod_two_pow]
    exact Nat.and_le_right
  have hg : x.magnitude < 2047*2^52 := by
    have he : x.expField ≠ FTy.f64.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hx
    change x.expField ≠ 2047 at he
    have hE : x.expField < 2048 := Nat.mod_lt _ (by decide)
    have hc : x.frac < 2^52 := Nat.mod_lt _ (by decide)
    rw [NaNEncoding.magnitude_parts]
    change x.frac + 4503599627370496*x.expField < 9218868437227405312
    omega
  have hy : y.isfinite = true := by
    have h := Nat.lt_of_le_of_lt hm hg
    rw [NaNEncoding.magnitude_parts] at h
    change y.frac + 4503599627370496*y.expField < 9218868437227405312 at h
    change (y.expField != 2047) = true
    simp [show y.expField ≠ 2047 by omega]
  exact ⟨hy, RoundBound.magnitude_rat_le .f64 y x hy hx hm⟩

open Expm1Intervals Expm1Arithmetic in
open scoped Rat in
private theorem split_bounds (x : FV .f64) (M : Rat) (hx : x.isfinite = true)
    (hL : -M ≤ value x) (hU : value x ≤ M) (hM : M ≤ 3 /. 2) :
    let p := JuliaLean.base.floatfuncs.splitbits_Float64
      (fun y n => JuliaLean.base.twiceprecision.truncbitsF64 y (JInt.wrap .i64 n)) x
    p.1.isfinite = true ∧ -M ≤ value p.1 ∧ value p.1 ≤ M ∧
      Near p.2 (value x - value p.1) eps64 := by
  let t := JuliaLean.base.twiceprecision.truncbitsF64 x (JInt.wrap .i64 27)
  have ht := truncate_magnitude x hx
  have hv := magnitude_value_le t x ht.1 hx ht.2
  have hxt : (value x).abs ≤ M := by
    by_cases hs : 0 ≤ value x
    · simpa only [Rat.abs_of_nonneg hs] using hU
    · rw [Rat.abs_of_nonpos (by interval : value x ≤ 0)]
      interval
  have htb := Rat.le_trans hv hxt
  have htb' : -M ≤ value t ∧ value t ≤ M := by
    by_cases hs : 0 ≤ value t
    · rw [Rat.abs_of_nonneg hs] at htb
      exact ⟨by interval, htb⟩
    · rw [Rat.abs_of_nonpos (by interval : value t ≤ 0)] at htb
      exact ⟨by interval, by interval⟩
  have window (v w m : Rat) (hvL : -m ≤ v) (hvU : v ≤ m)
      (hwL : -m ≤ w) (hwU : w ≤ m) (hm : m ≤ 3 /. 2) :
      -4 < v-w ∧ v-w < 4 := ⟨by interval, by interval⟩
  have h := window (value x) (value t) M hL hU htb'.1 htb'.2 hM
  have hl := sub64_near x t hx ht.1 h.1 h.2
  change t.isfinite = true ∧ -M ≤ value t ∧ value t ≤ M ∧
    Near (JuliaLean.base.float.sub_float (T := .f64) x t) (value x - value t) eps64
  rw [source_sub64 x t hx ht.1]
  exact ⟨ht.1, htb'.1, htb'.2, hl⟩

open Expm1Intervals Expm1Arithmetic
open scoped Rat

private def Symmetric (x : FV .f64) (m : Rat) : Prop :=
  x.isfinite = true ∧ -m ≤ value x ∧ value x ≤ m

private theorem mul_checked (x y : FV .f64) (a b c : Rat)
    (hx : Symmetric x a) (hy : Symmetric y b)
    (hcap : a*b < 4) (hout : a*b + eps64 ≤ c) :
    Symmetric (FP.mul x y) c ∧ Near (FP.mul x y) (value x*value y) eps64 := by
  have hr := mul_bound (value x) (value y) a b hx.2.1 hx.2.2 hy.2.1 hy.2.2
  have hn := mul64_near x y hx.1 hy.1 (by interval) (by interval)
  obtain ⟨hf, hL, hU⟩ := hn
  exact ⟨⟨hf, by interval, by interval⟩, hf, hL, hU⟩

private theorem sub_checked (x y : FV .f64) (a b c : Rat)
    (hx : Symmetric x a) (hy : Symmetric y b)
    (hcap : a+b < 4) (hout : a+b+eps64 ≤ c) :
    Symmetric (FP.sub x y) c ∧ Near (FP.sub x y) (value x-value y) eps64 := by
  obtain ⟨hxf, hxL, hxU⟩ := hx
  obtain ⟨hyf, hyL, hyU⟩ := hy
  have hn := sub64_near x y hxf hyf (by interval) (by interval)
  obtain ⟨hf, hL, hU⟩ := hn
  exact ⟨⟨hf, by interval, by interval⟩, hf, hL, hU⟩

private def twoMul (fused : Bool) (x y : FV .f64) : FV .f64 × FV .f64 :=
  JuliaLean.base.floatfuncs.twoMulFloat64Source fused
    (fun w n => JuliaLean.base.twiceprecision.truncbitsF64 w (JInt.wrap .i64 n))
    JuliaLean.base.float.add_IEEEFloat JuliaLean.base.float.sub_IEEEFloat
    JuliaLean.base.float.mul_IEEEFloat JuliaLean.base.float.neg_IEEEFloat x y

private theorem split_certificate (x : FV .f64) (a b : Rat)
    (hx : Symmetric x a) (ha : a ≤ 3 /. 2) (hb : a+a+eps64 ≤ b) :
    let p := JuliaLean.base.floatfuncs.splitbits_Float64
      (fun w n => JuliaLean.base.twiceprecision.truncbitsF64 w (JInt.wrap .i64 n)) x
    Symmetric p.1 a ∧ Symmetric p.2 b ∧ Near p.2 (value x - value p.1) eps64 := by
  obtain ⟨hf, hL, hU⟩ := hx
  obtain ⟨hg, htL, htU, ⟨hl, lL, lU⟩⟩ := split_bounds x a hf hL hU ha
  have window (v w z a b : Rat) (vL : -a ≤ v) (vU : v ≤ a)
      (wL : -a ≤ w) (wU : w ≤ a) (zL : -eps64 ≤ z-(v-w))
      (zU : z-(v-w) ≤ eps64) (hb : a+a+eps64 ≤ b) :
      -b ≤ z ∧ z ≤ b := ⟨by interval, by interval⟩
  have h := window _ _ _ a b hL hU htL htU lL lU hb
  exact ⟨⟨hg, htL, htU⟩, ⟨hl, h.1, h.2⟩, hl, lL, lU⟩

private theorem twoMul_fused_bounds (x y : FV .f64)
    (hx : Symmetric x (3 /. 5)) (hy : Symmetric y (31 /. 100)) :
    let p := twoMul true x y
    Near p.1 (value x * value y) eps64 ∧ Symmetric p.2 (1 /. 1024) := by
  let p := FP.mul x y
  obtain ⟨hp, hpErr⟩ := mul_checked x y _ _ (187 /. 1000) hx hy (by decide +kernel) (by decide +kernel)
  have hε : eps64 ≤ 1 /. 65536 := by decide
  have hneg := neg_value .f64 p hp.1
  have ha := hpErr.2
  have hq : Near (FP.fma x y (FP.neg p)) (value x * value y + value (FP.neg p)) eps64 :=
    fma64_near x y _ hx.1 hy.1 hneg.1 (by rw [hneg.2]; interval) (by rw [hneg.2]; interval)
  have hmodel : twoMul true x y = (p, FP.fma x y (FP.neg p)) := by
    let m : FV .f64 := JuliaLean.base.float.mul_float (T := .f64) x y
    change (m, JuliaLean.C.jlFmaFloat (f := double) x y
      (JuliaLean.base.float.neg_IEEEFloat (T := .f64) m)) = _
    have hm : m = p := source_mul64 x y hx.1 hy.1
    rw [hm, source_neg64, source_fma64 x y (FP.neg p) hx.1 hy.1 hneg.1]
    rfl
  dsimp only
  rw [hmodel]
  rw [hneg.2, ← Rat.sub_eq_add_neg] at hq
  obtain ⟨hf, hL, hU⟩ := hq
  exact ⟨hpErr, hf, by interval, by interval⟩

set_option maxHeartbeats 600000 in
private theorem twoMul_bounds (fused : Bool) (x y : FV .f64)
    (hx : Symmetric x (3 /. 5)) (hy : Symmetric y (31 /. 100)) :
    let p := twoMul fused x y
    Near p.1 (value x * value y) eps64 ∧ Symmetric p.2 (1 /. 1024) := by
  let p := FP.mul x y
  obtain ⟨hp, hpErr⟩ := mul_checked x y _ _ (187 /. 1000) hx hy (by decide +kernel) (by decide +kernel)
  have hε : eps64 ≤ 1 /. 65536 := by decide
  cases fused
  · let split : FV .f64 → FV .f64 × FV .f64 := JuliaLean.base.floatfuncs.splitbits_Float64
      (fun w n => JuliaLean.base.twiceprecision.truncbitsF64 w (JInt.wrap .i64 n))
    let X := split x
    let Y := split y
    let L := split Y.2
    obtain ⟨hXh, hXl, hX⟩ := split_certificate x _ (1201 /. 1000) hx (by decide +kernel) (by decide +kernel)
    obtain ⟨hYh, hYl, hY⟩ := split_certificate y _ (621 /. 1000) hy (by decide +kernel) (by decide +kernel)
    obtain ⟨hLh, hLl, hL⟩ := split_certificate Y.2 _ (1243 /. 1000) hYl (by decide +kernel) (by decide +kernel)
    let a := FP.mul X.1 Y.1
    let b := FP.mul X.2 Y.1
    let c := FP.mul X.1 Y.2
    let d := FP.mul X.2 L.1
    let e := FP.mul L.2 X.2
    let u := FP.sub p a
    let v := FP.sub u b
    let w := FP.sub v c
    let t := FP.sub d w
    let r := FP.add t e
    obtain ⟨ha, heA⟩ := mul_checked X.1 Y.1 _ _ (187 /. 1000) hXh hYh (by decide +kernel) (by decide +kernel)
    obtain ⟨hb, heB⟩ := mul_checked X.2 Y.1 _ _ (373 /. 1000) hXl hYh (by decide +kernel) (by decide +kernel)
    obtain ⟨hc, heC⟩ := mul_checked X.1 Y.2 _ _ (373 /. 1000) hXh hYl (by decide +kernel) (by decide +kernel)
    obtain ⟨hd, heD⟩ := mul_checked X.2 L.1 _ _ (747 /. 1000) hXl hLh (by decide +kernel) (by decide +kernel)
    obtain ⟨he, heE⟩ := mul_checked L.2 X.2 _ _ (1494 /. 1000) hLl hXl (by decide +kernel) (by decide +kernel)
    obtain ⟨hu, heU⟩ := sub_checked p a _ _ (375 /. 1000) hp ha (by decide +kernel) (by decide +kernel)
    obtain ⟨hv, heV⟩ := sub_checked u b _ _ (749 /. 1000) hu hb (by decide +kernel) (by decide +kernel)
    obtain ⟨hw, heW⟩ := sub_checked v c _ _ (1123 /. 1000) hv hc (by decide +kernel) (by decide +kernel)
    obtain ⟨ht, heT⟩ := sub_checked d w _ _ (1871 /. 1000) hd hw (by decide +kernel) (by decide +kernel)
    have htB := ht.2
    have heB' := he.2
    have hr : Near r (value t + value e) eps64 :=
      add64_near t e ht.1 he.1 (by interval) (by interval)
    let ex := value X.2 - (value x - value X.1)
    let ey := value Y.2 - (value y - value Y.1)
    let el := value L.2 - (value Y.2 - value L.1)
    have hxErr := mul_bound ex (value Y.1 + value Y.2) eps64 1
      hX.2.1 hX.2.2 (by have := hYh.2; have := hYl.2; interval)
      (by have := hYh.2; have := hYl.2; interval)
    have hyErr := mul_bound (value x) ey (3 /. 5) eps64 hx.2.1 hx.2.2 hY.2.1 hY.2.2
    have hlErr := mul_bound (value X.2) el (1201 /. 1000) eps64
      hXl.2.1 hXl.2.2 hL.2.1 hL.2.2
    have heq : value X.2*value L.1 -
        (value x*value y - value X.1*value Y.1 - value X.2*value Y.1 - value X.1*value Y.2) +
        value L.2*value X.2 =
      ex*(value Y.1 + value Y.2) + value x*ey + value X.2*el := by
      dsimp only [ex, ey, el]
      grind
    have hround : -(11*eps64) ≤ value r -
        (value X.2*value L.1 -
          (value x*value y - value X.1*value Y.1 - value X.2*value Y.1 - value X.1*value Y.2) +
          value L.2*value X.2) ∧
        value r -
        (value X.2*value L.1 -
          (value x*value y - value X.1*value Y.1 - value X.2*value Y.1 - value X.1*value Y.2) +
          value L.2*value X.2) ≤ 11*eps64 := by
      have := hpErr.2
      have := heA.2
      have := heB.2
      have := heC.2
      have := heD.2
      have := heE.2
      have := heU.2
      have := heV.2
      have := heW.2
      have := heT.2
      have := hr.2
      exact ⟨by interval, by interval⟩
    rw [heq] at hround
    have hmodel : twoMul false x y = (p, r) := by
      unfold twoMul JuliaLean.base.floatfuncs.twoMulFloat64Source
      simp only [Bool.false_eq_true, ite_false]
      change (JuliaLean.base.float.mul_float (T := .f64) x y,
        JuliaLean.base.float.add_IEEEFloat
          (JuliaLean.base.float.sub_IEEEFloat (JuliaLean.base.float.mul_float (T := .f64) X.2 L.1)
            (JuliaLean.base.float.sub_IEEEFloat
              (JuliaLean.base.float.sub_IEEEFloat
                (JuliaLean.base.float.sub_IEEEFloat (JuliaLean.base.float.mul_float (T := .f64) x y)
                  (JuliaLean.base.float.mul_float (T := .f64) X.1 Y.1))
                (JuliaLean.base.float.mul_float (T := .f64) X.2 Y.1))
              (JuliaLean.base.float.mul_float (T := .f64) X.1 Y.2)))
          (JuliaLean.base.float.mul_float (T := .f64) L.2 X.2)) = _
      simp only [source_mul64 x y hx.1 hy.1, source_mul64 X.2 L.1 hXl.1 hLh.1,
        source_mul64 X.1 Y.1 hXh.1 hYh.1, source_mul64 X.2 Y.1 hXl.1 hYh.1,
        source_mul64 X.1 Y.2 hXh.1 hYl.1, source_mul64 L.2 X.2 hLl.1 hXl.1]
      change (p, JuliaLean.base.float.add_IEEEFloat
        (JuliaLean.base.float.sub_float (T := .f64) d
          (JuliaLean.base.float.sub_float (T := .f64)
            (JuliaLean.base.float.sub_float (T := .f64)
              (JuliaLean.base.float.sub_float (T := .f64) p a) b) c)) e) = _
      rw [source_sub64 p a hp.1 ha.1]
      change (p, JuliaLean.base.float.add_IEEEFloat
        (JuliaLean.base.float.sub_float (T := .f64) d
          (JuliaLean.base.float.sub_float (T := .f64)
            (JuliaLean.base.float.sub_float (T := .f64) u b) c)) e) = _
      rw [source_sub64 u b hu.1 hb.1]
      change (p, JuliaLean.base.float.add_IEEEFloat
        (JuliaLean.base.float.sub_float (T := .f64) d
          (JuliaLean.base.float.sub_float (T := .f64) v c)) e) = _
      rw [source_sub64 v c hv.1 hc.1]
      change (p, JuliaLean.base.float.add_IEEEFloat (JuliaLean.base.float.sub_float (T := .f64) d w) e) = _
      rw [source_sub64 d w hd.1 hw.1]
      change (p, JuliaLean.base.float.add_IEEEFloat (T := .f64) t e) = _
      rw [source_add64 t e ht.1 he.1]
      rfl
    rw [hmodel]
    exact ⟨hpErr, hr.1, by interval, by interval⟩
  · exact twoMul_fused_bounds x y hx hy

private def step (fused : Bool) (p x y lo : FV .f64) : FV .f64 × FV .f64 :=
  let (q, e) := twoMul fused y x
  let h := FP.add p q
  (h, FP.fma lo x (FP.add (FP.sub q (FP.sub h p)) e))

private theorem step_bounds (fused : Bool) (p x y lo : FV .f64)
    (hp : p.isfinite = true) (hpL : 1 /. 2 ≤ value p) (hpU : value p ≤ 1)
    (hx : Symmetric x (31 /. 100)) (hy : Symmetric y (3 /. 5))
    (hlo : Symmetric lo (1 /. 128)) :
    let out := step fused p x y lo
    out.1.isfinite = true ∧
      value p + value y*value x - 2 /. 65536 ≤ value out.1 ∧
      value out.1 ≤ value p + value y*value x + 2 /. 65536 ∧
      Symmetric out.2 (1 /. 128) := by
  let q := (twoMul fused y x).1
  let e := (twoMul fused y x).2
  let h := FP.add p q
  let b := FP.sub h p
  let c := FP.sub q b
  let d := FP.add c e
  have hε : eps64 ≤ 1 /. 65536 := by decide
  obtain ⟨⟨hq, hqL, hqU⟩, he, heL, heU⟩ := twoMul_bounds fused y x hy hx
  have hprodForHi := mul_bound (value y) (value x) (3 /. 5) (31 /. 100)
    hy.2.1 hy.2.2 hx.2.1 hx.2.2
  obtain ⟨hh, hhL, hhU⟩ := add64_near p q hp hq (by interval) (by interval)
  obtain ⟨hb, hbL, hbU⟩ := sub64_near h p hh hp (by interval) (by interval)
  obtain ⟨hc, hcL, hcU⟩ := sub64_near q b hq hb (by interval) (by interval)
  obtain ⟨hd, hdL, hdU⟩ := add64_near c e hc he (by interval) (by interval)
  have hprod := mul_bound (value lo) (value x) (1 /. 128) (31 /. 100)
    hlo.2.1 hlo.2.2 hx.2.1 hx.2.2
  obtain ⟨hf, hfL, hfU⟩ := fma64_near lo x d hlo.1 hx.1 hd (by interval) (by interval)
  change h.isfinite = true ∧
    value p + value y*value x - 2 /. 65536 ≤ value h ∧
    value h ≤ value p + value y*value x + 2 /. 65536 ∧ Symmetric (FP.fma lo x d) (1 /. 128)
  exact ⟨hh, by interval, by interval, hf, by interval, by interval⟩

open JuliaLean.base.special.exp JuliaLean.Proofs.RemainingGaps in
private theorem small_properties (haveFma : FTy → Bool) (x : FV .f64)
    (hxL : FP.le (Fl.ofBits 0xbfd269621134db92) x = true)
    (hxU : FP.le x (Fl.ofBits 0x3fcc8ff7c79a9a22) = true) :
    (expm1Small64With haveFma x).isfinite = true ∧
      (expm1Small64With haveFma x).signbit = x.signbit ∧
      (-1 : Rat) ≤ value (expm1Small64With haveFma x) := by
  by_cases hz : x.iszero = true
  · rw [DivisionZero.iszero_encoding x hz]
    change (expm1Small64With (fun _ => haveFma .f64) (FP.zero .f64 x.signbit)).isfinite = true ∧
      (expm1Small64With (fun _ => haveFma .f64) (FP.zero .f64 x.signbit)).signbit =
        (FP.zero .f64 x.signbit).signbit ∧
      (-1 : Rat) ≤ value (expm1Small64With (fun _ => haveFma .f64) (FP.zero .f64 x.signbit))
    cases x.signbit <;> cases (haveFma .f64) <;> decide +kernel
  let p := JuliaLean.MathCov.Exp.horner x coeffs
  let half64 := FP.lit .f64 0x3fe0000000000000
  let one64 := FP.ofInt .f64 1
  let zero64 := FP.zero .f64
  let a := step (haveFma .f64) half64 x p zero64
  let b := step (haveFma .f64) one64 x a.1 a.2
  have hx := Expm1Bounds.input64 x hxL hxU
  have hp := polynomial64 x hx
  have hxv := box64_value hx
  have hpv := box64_value hp
  have hxs : Symmetric x (31 /. 100) := ⟨hx.1, by interval, by interval⟩
  have hps : Symmetric p (3 /. 5) := ⟨hp.1, by interval, by interval⟩
  have hzero : Symmetric zero64 (1 /. 128) := by unfold Symmetric; decide +kernel
  have ha := step_bounds (haveFma .f64) half64 x p zero64 (by decide) (by decide)
    (by decide) hxs hps hzero
  change a.1.isfinite = true ∧ _ at ha
  have hv : value half64 = 1 /. 2 := by decide
  rw [hv] at ha
  obtain ⟨haF, haL, haU, haLo⟩ := ha
  have haP := mul_bound (value p) (value x) (1 /. 4) (31 /. 100)
    (by interval) (by interval) hxs.2.1 hxs.2.2
  have haS : Symmetric a.1 (3 /. 5) := ⟨haF, by interval, by interval⟩
  have hb := step_bounds (haveFma .f64) one64 x a.1 a.2 (by decide) (by decide)
    (by decide) hxs haS haLo
  change b.1.isfinite = true ∧ _ at hb
  have hv : value one64 = 1 := by decide
  rw [hv] at hb
  obtain ⟨hhi, hhiL, hhiU, hlo, hloL, hloU⟩ := hb
  have hbP := mul_bound (value a.1) (value x) (3 /. 5) (31 /. 100)
    haS.2.1 haS.2.2 hxs.2.1 hxs.2.2
  have hn := finite_nonzero_numerator x hx.1 (Bool.eq_false_iff.mpr hz)
  change (FP.fma x b.1 (FP.mul x b.2)).isfinite = true ∧
    (FP.fma x b.1 (FP.mul x b.2)).signbit = x.signbit ∧
    (-1 : Rat) ≤ value (FP.fma x b.1 (FP.mul x b.2))
  have hs := finish64_value x b.1 b.2 hx.1 hhi hlo hn
    (by interval) (by interval) (by interval) (by interval) (by interval) (by interval)
  have hprod := mul_bound (value x) (value b.2) (31 /. 100) (1 /. 128)
    hxs.2.1 hxs.2.2 hloL hloU
  obtain ⟨hf, hl, hu⟩ := mul64_near x b.2 hx.1 hlo (by interval) (by interval)
  have hmain := mul_bound (value x) (value b.1) (31 /. 100) (2 : Rat)
    hxs.2.1 hxs.2.2 (by interval) (by interval)
  obtain ⟨_, hL, _⟩ := fma64_near x b.1 (FP.mul x b.2) hx.1 hhi hf
    (by interval) (by interval)
  exact ⟨hs.1, hs.2, by interval⟩

open JuliaLean.base.special.exp in
theorem small_sign (haveFma : FTy → Bool) (x : FV .f64)
    (hxL : FP.le (Fl.ofBits 0xbfd269621134db92) x = true)
    (hxU : FP.le x (Fl.ofBits 0x3fcc8ff7c79a9a22) = true) :
    (expm1Small64With haveFma x).isfinite = true ∧
      (expm1Small64With haveFma x).signbit = x.signbit :=
  let h := small_properties haveFma x hxL hxU
  ⟨h.1, h.2.1⟩

open JuliaLean.base.special.exp in
theorem small_range (haveFma : FTy → Bool) (x : FV .f64)
    (hxL : FP.le (Fl.ofBits 0xbfd269621134db92) x = true)
    (hxU : FP.le x (Fl.ofBits 0x3fcc8ff7c79a9a22) = true) :
    (expm1Small64With haveFma x).isnan = false ∧
      FP.le (FP.ofInt .f64 (-1)) (expm1Small64With haveFma x) = true :=
  let h := small_properties haveFma x hxL hxU
  ⟨JuliaLean.Proofs.RemainingGaps.UnitValue.finite_not_nan _ h.1,
    finite_at_least_neg_one .f64 _ h.1 h.2.2⟩

end JuliaLean.Proofs.base.special.exp.Expm1Small64
