import JuliaLean.Proofs.base.intfuncs.GcdxNative
import JuliaLean.Proofs.base.intfuncs.NativeBitFacts

namespace JuliaLean.Proofs.base.intfuncs.Models2Group16

open JuliaLean JuliaLean.base.intfuncs
open JuliaLean.base.intfuncs.Models2Group16

theorem batch_power_mul {t : IntTy} (x y : JInt t) :
    JuliaLean.base.int.mulSame x y = JuliaLean.base.int.mul x y := by
  cases t <;> rfl

theorem batch_power_sub_one (z : Int) (hz : -1 ≤ z ∧ z ≤ 129) :
    JuliaLean.base.int.sub (JuliaLean.base.int.lit .i64 z)
      (JuliaLean.base.int.lit .i64 1) = JuliaLean.base.int.lit .i64 (z - 1) := by
  apply Subtype.ext
  change (JuliaLean.base.int.sub_int _ _).val = _
  rw [JuliaLean.Proofs.base.int.sub_int_val, batch_power_lit z (by omega),
    batch_power_lit 1 (by omega)]
  rfl

theorem batch_power_add_one (z : Int) (hz : 0 ≤ z ∧ z ≤ 128) :
    JuliaLean.base.int.add (JuliaLean.base.int.lit .i64 z)
      (JuliaLean.base.int.lit .i64 1) = JuliaLean.base.int.lit .i64 (z + 1) := by
  apply Subtype.ext
  change (JuliaLean.base.int.add_int _ _).val = _
  rw [JuliaLean.Proofs.base.int.add_int_val, batch_power_lit z (by omega),
    batch_power_lit 1 (by omega)]
  rfl

theorem batch_power_count_lt {e : IntTy} (p : JInt e) (hp : 0 < p.val) :
    (bitsOps e).trailingZeros p < 128 := by
  have h := (opusBinGcd.cttz_spec p (by omega)).1
  have hb := opusBinGcd.bits_le_128 e
  change (JuliaLean.base.int.cttz_int p).val.toNat < 128
  omega

theorem batch_power_one {W : Type} (t e : IntTy) (x : JInt t) :
    (powerBitsOps (World := W) t e).one x = pure (JuliaLean.base.int.lit t 1) := by
  funext world
  simp [powerBitsOps, JuliaLean.base.number.oneValue, batch_gcdx_one]

theorem batch_power_isone {W : Type} (t e : IntTy) (x : JInt t) :
    (powerBitsOps (World := W) t e).isone x = pure (decide (x.val = 1)) := by
  funext world
  simp [powerBitsOps, JuliaLean.base.number.isone,
    JuliaLean.base.number.oneValue, batch_gcdx_one,
    JuliaLean.Proofs.base.int.eq_eq,
    show (JuliaLean.base.int.lit t 1).val = 1 by cases t <;> rfl, Functor.map, Except.map]

private theorem batch_power_rem_signed {e : IntTy} (p : JInt e) (he : e.signed = true) :
    powerNativeRem p (JuliaLean.base.int.lit .i64 2) =
      .ok (JuliaLean.base.int.lit (e.promote .i64) (p.val.tmod 2)) := by
  have hs : e.signed = IntTy.i64.signed := he
  have hx := JuliaLean.Proofs.base.int.widen_promote_left hs p
  have hy := JuliaLean.Proofs.base.int.widen_promote_right hs (JuliaLean.base.int.lit .i64 2)
  unfold powerNativeRem JuliaLean.base.int.promoteSameSign
  dsimp only
  rw [JuliaLean.Proofs.base.int.remSame_eq]
  simp only [JuliaLean.Proofs.base.int.widenTo_val, hx, hy,
    show (JuliaLean.base.int.lit .i64 2).val = 2 from rfl,
    show ¬ (2 : Int) = 0 by decide, ↓reduceIte]
  rw [show wrapInt (e.promote .i64) 2 = 2 from hy]
  rfl

private theorem batch_power_even_signed {e : IntTy} (p : JInt e) (he : e.signed = true) :
    powerNativeEven p = .ok (decide (p.val % 2 = 0)) := by
  have habs := Int.natAbs_tmod p.val 2
  have hmod : -1 ≤ p.val.tmod 2 ∧ p.val.tmod 2 ≤ 1 := by
    have hlt : p.val.natAbs % 2 < 2 := Nat.mod_lt _ (by decide)
    have htwo : (2 : Int).natAbs = 2 := rfl
    rw [htwo] at habs
    omega
  have hdiv := Int.tdiv_mul_add_tmod p.val 2
  have hparity : (p.val.tmod 2 = 0) ↔ p.val % 2 = 0 := by omega
  have hfit : (e.promote .i64).min ≤ p.val.tmod 2 ∧
      p.val.tmod 2 ≤ (e.promote .i64).max := by
    have hb : (e.promote .i64).min ≤ -1 ∧ 1 ≤ (e.promote .i64).max := by
      cases e <;> simp_all [IntTy.promote, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]
    omega
  have hr : (JuliaLean.base.int.lit (e.promote .i64) (p.val.tmod 2)).val = p.val.tmod 2 :=
    wrapInt_of_inRange _ _ hfit
  have hz : (JuliaLean.base.int.zero
      (JuliaLean.base.int.lit (e.promote .i64) (p.val.tmod 2))).val = 0 := by
    cases e <;> rfl
  unfold powerNativeEven
  simp only [he, ↓reduceIte]
  rw [batch_power_rem_signed p he]
  simp [JuliaLean.base.int.iseven_Real, JuliaLean.base.number.isintegerInteger,
    JuliaLean.Proofs.base.int.eq_eq, hr, hz, hparity, Functor.map, Except.map]

theorem batch_power_throw {W : Type} (t e : IntTy) (x : JInt t) (p : JInt e) :
    (powerBitsOps (World := W) t e).throwDomain x p = throw (.jl (.domainError "")) := by
  funext world
  rfl

theorem batch_power_negative_bridge {W : Type} (w : W)
    (t e : IntTy) (x : JInt t) (p : JInt e) (hp : p.val < 0) :
    JuliaLean.base.intfuncs.Models2Group16.powerBySquaring
      (powerBitsOps (World := W) t e) x p .baseStar w =
    JuliaLean.base.io.liftJl (powerBits x p) w := by
  have he : e.signed = true := by
    cases hs : e.signed
    · have := JuliaLean.Proofs.base.int.nonneg_of_unsigned hs p
      omega
    · rfl
  have h1 : (JuliaLean.base.int.lit .i64 1).val = 1 := rfl
  have h0 : (JuliaLean.base.int.lit .i64 0).val = 0 := rfl
  have h2 : (JuliaLean.base.int.lit .i64 2).val = 2 := rfl
  have hp1 : p.val ≠ 1 := by omega
  have hp0 : p.val ≠ 0 := by omega
  have hp2 : p.val ≠ 2 := by omega
  unfold JuliaLean.base.intfuncs.Models2Group16.powerBySquaring
  simp only [batch_power_isone, batch_power_one, batch_power_throw]
  by_cases hx : x.val = 1 <;> by_cases hn : (JuliaLean.base.int.neg x).val = 1 <;>
    simp [powerBitsOps, batch_power_mul, JuliaLean.base.promotion.promoteTypeSame,
      JuliaLean.base.number.convertSame, JuliaLean.base.number.copy,
      JuliaLean.Proofs.base.int.eq_eq, JuliaLean.Proofs.base.int.lt_eq,
      h0, h1, h2, hp0, hp1, hp2, hp, hx, hn, batch_power_even_signed p he,
      powerBits, JuliaLean.base.intfuncs.powerBySquaring, bitsOps, bitOps,
      throwPowerDomain_Integer, Pure.pure, Except.pure, Bind.bind, Except.bind] <;> split <;> simp_all [io_pure]

end JuliaLean.Proofs.base.intfuncs.Models2Group16
