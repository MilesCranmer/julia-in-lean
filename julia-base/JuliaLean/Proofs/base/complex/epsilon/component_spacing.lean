import JuliaLean.Proofs.base.complex.ieee.float_bounds
import JuliaLean.Proofs.base.complex.ieee.small_float_exactness

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

section

set_option linter.unusedSimpArgs false

-- EpsilonSpecialPart
namespace JuliaLean.Derived.Topic10.Group1
open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.base.complex
open JuliaLean.Proofs.base.complex
open JuliaLean.base.complex.Models1Group19
open JuliaLean.Proofs.base.complex.Models1Group19
open Scalar.ProofsBits
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

/-- The closed type-level epsilon evaluation has the required binary64 bits. -/
theorem floatCheckEpsilonType : epsilonTypeF64 = .ok (F64.ofBits 0x3cb6a09e667f3bcd) := by decide

theorem floatCheckAbsClasses (x : F64) : F64.isnan (F64.abs x) = F64.isnan x ∧
    F64.isfinite (F64.abs x) = F64.isfinite x := by
  have ht := x.isLt
  have he : F64.exponentField (F64.abs x) = F64.exponentField x := by
    simp only [F64.exponentField, tb_abs]
    omega
  have hp : F64.fraction (F64.abs x) = F64.fraction x := by
    simp only [F64.fraction, tb_abs]
    omega
  simp only [F64.isnan, F64.isfinite, he, hp]
  exact ⟨True.intro, True.intro⟩

theorem floatCheckNaNNotInf (x : F64) (hn : F64.isnan x = true) : F64.isinf x = false := by
  have ht := x.isLt
  simp only [F64.isnan, F64.exponentField, F64.fraction, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne] at hn
  simp only [F64.isinf, tb_abs, beq_eq_false_iff_ne]
  omega

theorem floatCheckSubNan (x y : F64) (h : F64.isnan x = true ∨ F64.isnan y = true) :
    F64.isnan (F64.sub x y) = true := by
  unfold F64.sub
  by_cases hx : F64.isnan x = true
  · simp only [hx, ↓reduceIte]
    exact floatCheckQuietNan x hx
  · have hxf : F64.isnan x = false := Bool.eq_false_iff.mpr hx
    have hy := h.resolve_left hx
    simp only [hxf, hy, Bool.false_eq_true, ↓reduceIte]
    exact floatCheckQuietNan y hy

theorem floatCheckMulNan (x y : F64) (h : F64.isnan x = true ∨ F64.isnan y = true) :
    F64.isnan (F64.mul x y) = true := by
  unfold F64.mul
  by_cases hx : F64.isnan x = true
  · simp only [hx, ↓reduceIte]
    exact floatCheckQuietNan x hx
  · have hxf : F64.isnan x = false := Bool.eq_false_iff.mpr hx
    have hy := h.resolve_left hx
    simp only [hxf, hy, Bool.false_eq_true, ↓reduceIte]
    exact floatCheckQuietNan y hy

theorem floatCheckDivNan (x y : F64) (h : F64.isnan x = true ∨ F64.isnan y = true) :
    F64.isnan (F64.div x y) = true := by
  unfold F64.div
  by_cases hx : F64.isnan x = true
  · simp only [hx, ↓reduceIte]
    exact floatCheckQuietNan x hx
  · have hxf : F64.isnan x = false := Bool.eq_false_iff.mpr hx
    have hy := h.resolve_left hx
    simp only [hxf, hy, Bool.false_eq_true, ↓reduceIte]
    exact floatCheckQuietNan y hy

theorem floatCheckFmaNan (x y z : F64)
    (h : F64.isnan x = true ∨ F64.isnan y = true ∨ F64.isnan z = true) :
    F64.isnan (F64.muladd x y z) = true := by
  unfold F64.muladd F64.fma
  by_cases hx : F64.isnan x = true
  · simp only [hx, ↓reduceIte]
    exact floatCheckQuietNan x hx
  · have hxf : F64.isnan x = false := Bool.eq_false_iff.mpr hx
    simp only [hxf, Bool.false_eq_true, ↓reduceIte]
    by_cases hy : F64.isnan y = true
    · simp only [hy, ↓reduceIte]
      exact floatCheckQuietNan y hy
    · have hyf : F64.isnan y = false := Bool.eq_false_iff.mpr hy
      have hz := (h.resolve_left hx).resolve_left hy
      simp only [hyf, hz, Bool.false_eq_true, ↓reduceIte]
      exact floatCheckQuietNan z hz

theorem floatCheckNanComparison (x y : F64) (h : F64.isnan x = true ∨ F64.isnan y = true) :
    F64.lt x y = false ∧ F64.le x y = false := by
  have hor : (F64.isnan x || F64.isnan y) = true := by simpa only [Bool.or_eq_true] using h
  have hlt : F64.lt x y = false := by
    unfold F64.lt
    simp only [hor, Bool.true_or, ↓reduceIte]
  have heq : F64.eq x y = false := by
    unfold F64.eq
    rcases h with h | h <;> simp only [h, Bool.not_true, Bool.false_and, Bool.and_false]
  exact ⟨hlt, by simp only [F64.le, hlt, heq, Bool.false_or]⟩

theorem floatCheckSqrtNan (x : F64) (hx : F64.isnan x = true) :
    F64.sqrt x = .ok (f64QuietNaN x) := by
  have hlt := (floatCheckNanComparison x (F64.zero false) (Or.inl hx)).1
  unfold F64.sqrt
  simp only [hlt, hx, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Toggling the least bit keeps sign and exponent fixed and changes the fraction by one step. -/
theorem floatCheckEpsilonNeighbor (x : F64) :
    let y := F64.ofBits (Nat.xor (F64.toBits x) 1)
    F64.exponentField y = F64.exponentField x ∧ F64.signbit y = F64.signbit x ∧
      F64.fraction y = Nat.xor (F64.fraction x) 1 ∧
      F64.fraction x ≤ F64.fraction y + 1 ∧ F64.fraction y ≤ F64.fraction x + 1 := by
  have ht := x.isLt
  have hxor : Nat.xor (F64.toBits x) 1 < 2 ^ 64 := Nat.xor_lt_two_pow ht (by decide)
  have hb : F64.toBits (F64.ofBits (Nat.xor (F64.toBits x) 1)) = Nat.xor (F64.toBits x) 1 := by
    rw [tb_ofBits, Nat.mod_eq_of_lt hxor]
  have he : Nat.xor (F64.toBits x) 1 / 2 ^ 52 = F64.toBits x / 2 ^ 52 := by
    change (F64.toBits x ^^^ 1) / 2 ^ 52 = F64.toBits x / 2 ^ 52
    rw [Nat.xor_div_two_pow]
    exact Nat.xor_zero _
  have hs : Nat.xor (F64.toBits x) 1 / 2 ^ 63 = F64.toBits x / 2 ^ 63 := by
    change (F64.toBits x ^^^ 1) / 2 ^ 63 = F64.toBits x / 2 ^ 63
    rw [Nat.xor_div_two_pow]
    exact Nat.xor_zero _
  have hhalf : Nat.xor (F64.toBits x) 1 / 2 = F64.toBits x / 2 := by
    change (F64.toBits x ^^^ 1) / 2 = F64.toBits x / 2
    rw [Nat.xor_div_two]
    exact Nat.xor_zero _
  have h1 := Nat.div_add_mod (Nat.xor (F64.toBits x) 1) 2
  have h2 := Nat.div_add_mod (F64.toBits x) 2
  have h1r := Nat.mod_lt (Nat.xor (F64.toBits x) 1) (by decide : 0 < 2)
  have h2r := Nat.mod_lt (F64.toBits x) (by decide : 0 < 2)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [F64.exponentField, hb, he]
  · simp only [F64.signbit, hb]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff]
    omega
  · simp only [F64.fraction, hb]
    change (F64.toBits x ^^^ 1) % 2 ^ 52 = (F64.toBits x % 2 ^ 52) ^^^ 1
    rw [Nat.xor_mod_two_pow]
  · simp only [F64.fraction, hb]
    omega
  · simp only [F64.fraction, hb]
    omega

theorem floatCheckEpsilonNonfinite (x : F64) (hx : F64.isfinite x = false) :
    F64.isnan (F64.eps x) = true := by
  let y := F64.ofBits (Nat.xor (F64.toBits x) 1)
  obtain ⟨he, _, hp, _, _⟩ := floatCheckEpsilonNeighbor x
  change F64.exponentField y = F64.exponentField x at he
  change F64.fraction y = Nat.xor (F64.fraction x) 1 at hp
  have hnan : F64.isnan x = true ∨ F64.isnan y = true := by
    by_cases hn : F64.isnan x = true
    · exact Or.inl hn
    · have hnf : F64.isnan x = false := Bool.eq_false_iff.mpr hn
      have hemax : F64.exponentField x = 2047 := by simpa only [F64.isfinite, bne_eq_false_iff_eq] using hx
      have hfrac : F64.fraction x = 0 := by
        simp only [F64.isnan, hemax, beq_self_eq_true, Bool.true_and, bne_eq_false_iff_eq] at hnf
        exact hnf
      apply Or.inr
      simp only [F64.isnan, he, hemax, hp, hfrac, Nat.zero_xor]
      rfl
  unfold F64.eps
  change F64.isnan (F64.abs (F64.sub x y)) = true
  rw [(floatCheckAbsClasses _).1]
  exact floatCheckSubNan x y hnan

end JuliaLean.Derived.Topic10.Group1

-- EpsilonFinitePart
namespace JuliaLean.Derived.Topic10.Group1
open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.base.complex
open JuliaLean.Proofs.base.complex
open JuliaLean.base.complex.Models1Group19
open JuliaLean.Proofs.base.complex.Models1Group19
open Scalar.ProofsBits
set_option maxRecDepth 100000
set_option maxHeartbeats 200000
set_option exponentiation.threshold 5000

def floatCheckEpsilonBits (k : Nat) : Nat :=
  if k < 52 then 2 ^ k else (k - 51) * 2 ^ 52

theorem floatCheckEpsilonBitsBound (k : Nat) (hk : k ≤ 2045) :
    0 < floatCheckEpsilonBits k ∧ floatCheckEpsilonBits k < 2047 * 2 ^ 52 := by
  unfold floatCheckEpsilonBits
  split
  · rename_i h
    have hp := Nat.two_pow_pos k
    have hu := Nat.pow_lt_pow_right (by decide : 1 < 2) h
    omega
  · omega

theorem floatCheckAbsSignedBits (s : Bool) (m : Nat) (hm : m < 2 ^ 63) :
    F64.abs (F64.ofBits ((if s then 2 ^ 63 else 0) + m)) = F64.ofBits m := by
  apply BitVec.eq_of_toNat_eq
  change F64.toBits (F64.abs _) = F64.toBits _
  rw [tb_abs, tb_ofBits, tb_ofBits]
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] <;> omega

theorem floatCheckRoundPower (i j k : Nat) (s zs : Bool)
    (hij : i + 1074 = j + k) (hk : k ≤ 2045) :
    F64.abs (F64.roundRat (SmallExact.signed s (2 ^ i)) (2 ^ j) zs) =
      F64.ofBits (floatCheckEpsilonBits k) := by
  have hlog : Fl.floorLog2Rat (SmallExact.signed s (2 ^ i)).natAbs (2 ^ j) = (i : Int) - j := by
    rw [SmallExact.signed_natAbs, SmallExact.floorLog2Rat_pow _ _ (Nat.ne_of_gt (Nat.two_pow_pos _)), Nat.log2_two_pow]
  rw [← floatCheckFlToF64RoundRat _ _ _ (by rw [hlog]; omega)]
  have heq : SmallExact.signed s (2 ^ i) * ((2 ^ 1074 : Nat) : Int) =
      SmallExact.signed s (2 ^ k) * ((2 ^ j : Nat) : Int) := by
    rw [SmallExact.signed_mul, SmallExact.signed_mul, ← Nat.pow_add, ← Nat.pow_add]
    rw [hij, Nat.add_comm j k]
  rw [floatCheckFlRoundRatDyadicEq double _ _ j 1074 zs heq]
  by_cases hsub : k < 52
  · have hp : 2 ^ k < 2 ^ 52 := by
      exact Nat.pow_lt_pow_right (by decide) hsub
    have hr := SmallExact.roundRat_subnormal_signed SmallExact.good_double s (2 ^ k) 0 1074 zs
      (Nat.two_pow_pos _) hp (by decide)
    simp only [Nat.pow_zero, Nat.mul_one] at hr
    rw [hr]
    change F64.abs (Fl.toF64 (Fl.ofBits ((if s then 2^63 else 0) + (0 * 2^52 + 2^k)) : Fl double)) = _
    rw [floatCheckFlToF64OfBits]
    simp only [Nat.zero_mul, Nat.zero_add, floatCheckEpsilonBits, hsub, ↓reduceIte]
    exact floatCheckAbsSignedBits s (2^k) (by omega)
  · have hr := SmallExact.roundRat_normal_signed SmallExact.good_double s 1 k 1074 zs
      (by decide) (by decide) (by change 1075 ≤ 0+k+1023; omega)
      (by change 0+k+1023 < 1074+2047; omega)
    simp only [Nat.one_mul, (show Nat.log2 1 = 0 from rfl), Nat.zero_add, Nat.sub_zero, Nat.sub_self] at hr
    rw [hr]
    change F64.abs (Fl.toF64 (Fl.ofBits ((if s then 2^63 else 0) +
      ((k+1023-1074) * 2^52 + 0)) : Fl double)) = _
    rw [floatCheckFlToF64OfBits]
    simp only [Nat.sub_zero, Nat.one_mul, Nat.sub_self, Nat.add_zero]
    have he : k+1023-1074 = k-51 := by omega
    rw [he]
    have hb := floatCheckEpsilonBitsBound k hk
    simp only [floatCheckEpsilonBits, hsub, ↓reduceIte] at hb ⊢
    exact floatCheckAbsSignedBits s _ (by omega)

theorem floatCheckXorOneDifference (a : Nat) :
    ((a ^^^ 1 : Nat) : Int) - (a : Int) = if a % 2 = 0 then 1 else -1 := by
  have hd : (a ^^^ 1) / 2 = a / 2 := by rw [Nat.xor_div_two]; exact Nat.xor_zero _
  have hm : ((a ^^^ 1) % 2 = 1) ↔ a % 2 = 0 := by
    rw [Nat.xor_mod_two_eq_one]
    simp only [Nat.one_mod, Nat.reduceEqDiff, iff_true]
    have ha := Nat.mod_two_eq_zero_or_one a
    omega
  have h0 := Nat.mod_two_eq_zero_or_one a
  have h1 := Nat.mod_two_eq_zero_or_one (a ^^^ 1)
  have hv0 := Nat.mod_add_div a 2
  have hv1 := Nat.mod_add_div (a ^^^ 1) 2
  by_cases h : a % 2 = 0
  · simp only [h, ↓reduceIte]
    have hh := hm.mpr h
    omega
  · simp only [h, ↓reduceIte]
    have hh : (a ^^^ 1) % 2 = 0 := by omega
    omega

theorem floatCheckSignedDifference (a b p q : Int) (s e : Bool)
    (h : a - b = if e then -1 else 1) :
    (if s then -((a+p)*q) else (a+p)*q) - (if s then -((b+p)*q) else (b+p)*q) =
      if s ^^ e then -q else q := by
  have hd : (a+p)*q - (b+p)*q = (a-b)*q := by rw [← Int.sub_mul]; congr 1; omega
  cases s <;> cases e <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor, Bool.true_xor,
    Bool.not_false, Bool.not_true] at h ⊢
  all_goals rw [h] at hd
  all_goals simp only [Int.neg_one_mul, Int.one_mul] at hd
  all_goals omega


theorem floatCheckSignedFactorDifference (a b p q : Nat) (s e : Bool)
    (h : (a : Int) - b = if e then -1 else 1) :
    SmallExact.signed s (a+p) * (q : Int) - SmallExact.signed s (b+p) * (q : Int) =
      SmallExact.signed (s ^^ e) q := by
  have hd := floatCheckSignedDifference (a : Int) b p q s e h
  cases s <;> simpa only [SmallExact.signed, Bool.false_eq_true, ↓reduceIte,
    Int.natCast_add, Int.neg_mul] using hd

theorem floatCheckEpsilonFiniteBits (x : F64) (hx : F64.isfinite x = true) :
    F64.eps x = F64.ofBits (floatCheckEpsilonBits (F64.exponentField x - 1)) := by
  let y := F64.ofBits (Nat.xor (F64.toBits x) 1)
  obtain ⟨he, hs, hp, _, _⟩ := floatCheckEpsilonNeighbor x
  change F64.exponentField y = F64.exponentField x at he
  change F64.signbit y = F64.signbit x at hs
  change F64.fraction y = Nat.xor (F64.fraction x) 1 at hp
  have hy : F64.isfinite y = true := by simpa only [F64.isfinite, he] using hx
  have hxb : F64.exponentField x ≤ 2046 := by
    have hm : F64.exponentField x < 2048 := Nat.mod_lt _ (by decide)
    have hn : F64.exponentField x ≠ 2047 := bne_iff_ne.mp hx
    omega
  let e := decide (F64.fraction x % 2 = 0)
  let sg := F64.signbit x ^^ e
  have hd : (F64.fraction x : Int) - F64.fraction y = if e then -1 else 1 := by
    rw [hp]
    change (F64.fraction x : Int) - ((F64.fraction x ^^^ 1 : Nat) : Int) = _
    have h := floatCheckXorOneDifference (F64.fraction x)
    dsimp only [e]
    by_cases hh : F64.fraction x % 2 = 0 <;>
      simp only [hh, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true] at h ⊢ <;> omega
  have hek : F64.exponentField x - 1 ≤ 2045 := by omega
  change F64.abs (F64.sub x y) = _
  rw [Scalar.ProofMisc.sub_finite x y hx hy]
  by_cases hz : F64.exponentField x = 0
  · have hzy : F64.exponentField y = 0 := he.trans hz
    rw [toRat_subn x hz, toRat_subn y hzy]
    simp only [Prod.fst, Prod.snd, hs]
    have hd' := floatCheckSignedFactorDifference (F64.fraction x) (F64.fraction y) 0 (2^1074)
      (F64.signbit x) e hd
    simp only [Nat.add_zero] at hd'
    change SmallExact.signed (F64.signbit x) (F64.fraction x) * ((2^1074 : Nat) : Int) -
      SmallExact.signed (F64.signbit x) (F64.fraction y) * ((2^1074 : Nat) : Int) =
      SmallExact.signed sg (2^1074) at hd'
    change F64.abs (F64.roundRat
      (SmallExact.signed (F64.signbit x) (F64.fraction x) * ((2^1074 : Nat) : Int) -
       SmallExact.signed (F64.signbit x) (F64.fraction y) * ((2^1074 : Nat) : Int))
      (2^1074*2^1074) (F64.signbit x && !F64.signbit x)) = _
    rw [hd', ← Nat.pow_add]
    apply floatCheckRoundPower 1074 (1074+1074) (F64.exponentField x-1) sg _ _ hek
    omega
  · by_cases hn : F64.exponentField x ≤ 1074
    · have hx1 : 1 ≤ F64.exponentField x := by omega
      have hy1 : 1 ≤ F64.exponentField y := by omega
      have hy2 : F64.exponentField y ≤ 1074 := by omega
      rw [toRat_norm x hx1 hn, toRat_norm y hy1 hy2]
      change F64.abs (F64.roundRat
        (SmallExact.signed (F64.signbit x) (F64.fraction x+2^52) * ((2^(1075-F64.exponentField y) : Nat) : Int) -
         SmallExact.signed (F64.signbit y) (F64.fraction y+2^52) * ((2^(1075-F64.exponentField x) : Nat) : Int))
        (2^(1075-F64.exponentField x)*2^(1075-F64.exponentField y)) _ ) = _
      rw [he, hs, floatCheckSignedFactorDifference _ _ (2^52) _ _ e hd, ← Nat.pow_add]
      apply floatCheckRoundPower (1075-F64.exponentField x)
        ((1075-F64.exponentField x)+(1075-F64.exponentField x))
        (F64.exponentField x-1) sg _ _ hek
      omega
    · have hx1 : 1075 ≤ F64.exponentField x := by omega
      have hy1 : 1075 ≤ F64.exponentField y := by omega
      have hy2 : F64.exponentField y ≤ 2046 := by omega
      rw [toRat_big x hx1 hxb, toRat_big y hy1 hy2]
      simp only [Prod.fst, Prod.snd, Int.natCast_one, Int.mul_one, Nat.one_mul]
      change F64.abs (F64.roundRat
        (SmallExact.signed (F64.signbit x) (F64.fraction x+2^52) * ((2^(F64.exponentField x-1075) : Nat) : Int) -
         SmallExact.signed (F64.signbit y) (F64.fraction y+2^52) * ((2^(F64.exponentField y-1075) : Nat) : Int))
        1 _ ) = _
      rw [he, hs, floatCheckSignedFactorDifference _ _ (2^52) _ _ e hd]
      change F64.abs (F64.roundRat (SmallExact.signed sg (2^(F64.exponentField x-1075))) (2^0) _) = _
      apply floatCheckRoundPower (F64.exponentField x-1075) 0 (F64.exponentField x-1) sg _ _ hek
      omega


theorem floatCheckAbsPositive (x : F64) (hs : F64.signbit x = false) : F64.abs x = x := by
  apply BitVec.eq_of_toNat_eq
  change F64.toBits (F64.abs x) = F64.toBits x
  rw [tb_abs, Nat.mod_eq_of_lt ((signbit_f x).mp hs)]

theorem floatCheckEpsilonPowerProperties (k : Nat) (hk : k ≤ 2045) :
    let x := F64.ofBits (floatCheckEpsilonBits k)
    F64.isfinite x = true ∧ F64.signbit x = false ∧
      (F64.toRat x).1 * ((2^1074 : Nat) : Int) =
        ((2^k : Nat) : Int) * ((F64.toRat x).2 : Int) := by
  let x := F64.ofBits (floatCheckEpsilonBits k)
  have hb := floatCheckEpsilonBitsBound k hk
  have ht : F64.toBits x = floatCheckEpsilonBits k := by
    exact (tb_ofBits _).trans (Nat.mod_eq_of_lt (by omega))
  have hfin : F64.isfinite x = true := by
    simp only [F64.isfinite, F64.exponentField, ht, bne_iff_ne]
    omega
  have hsign : F64.signbit x = false := by
    simp only [F64.signbit, ht, decide_eq_false_iff_not]
    omega
  refine ⟨hfin, hsign, ?_⟩
  change (F64.toRat x).1 * ((2^1074 : Nat) : Int) = ((2^k : Nat) : Int) * ((F64.toRat x).2 : Int)
  by_cases hsub : k < 52
  · have hpow : 2^k < 2^52 := Nat.pow_lt_pow_right (by decide) hsub
    have hx0 : F64.exponentField x = 0 := by
      simp only [F64.exponentField, ht, floatCheckEpsilonBits, hsub, ↓reduceIte,
        Nat.div_eq_of_lt hpow, Nat.zero_mod]
    rw [toRat_subn x hx0]
    simp only [hsign, Bool.false_eq_true, ↓reduceIte, ht, floatCheckEpsilonBits,
      hsub, Nat.mod_eq_of_lt hpow]
  · let n : Int := ((2^k : Nat) : Int)
    let z : Fl double := Fl.roundRat n (2^1074) false
    have hn : n.natAbs = 1*2^k := by simp only [n, Int.natAbs_natCast, Nat.one_mul]
    have hr := SmallExact.roundRat_normal_value SmallExact.good_double n 1 k 1074 false hn
      (by decide) (by decide) (by change 1075 ≤ 0+k+1023; omega)
      (by change 0+k+1023 < 1074+2047; omega)
    change z.isfinite = true ∧ z.toRat.1 * ((2^1074 : Nat) : Int) = n * (z.toRat.2 : Int) at hr
    have hz64 : Fl.toF64 z = F64.roundRat n (2^1074) false := by
      apply floatCheckFlToF64RoundRat
      simp only [n, Int.natAbs_natCast]
      rw [SmallExact.floorLog2Rat_pow _ _ (Nat.ne_of_gt (Nat.two_pow_pos _)), Nat.log2_two_pow]
      omega
    have hs64 : F64.signbit (F64.roundRat n (2^1074) false) = false := by
      have hh := (floatCheckRoundRatClass n (2^1074) false (Nat.ne_of_gt (Nat.two_pow_pos _))).2
      have hp := Nat.two_pow_pos k
      have hn0 : n ≠ 0 := by dsimp only [n]; omega
      have hnn : ¬n < 0 := by dsimp only [n]; omega
      simpa only [if_neg hn0, decide_eq_false_iff_not.mpr hnn] using hh
    have heq : Fl.toF64 z = x := by
      rw [hz64, ← floatCheckAbsPositive _ hs64]
      exact floatCheckRoundPower k 1074 k false false (by omega) hk
    rw [← heq, floatCheckFlToF64Rat]
    exact hr.2

theorem floatCheckSpacingPower (x : F64) :
    (Spacing64 x).1 * ((2^1074 : Nat) : Int) =
      ((2^(F64.exponentField x-1) : Nat) : Int) * (Spacing64 x).2 := by
  let p : Int := if F64.exponentField x = 0 then -1074 else (F64.exponentField x : Int)-1075
  have hs : Spacing64 x = if p ≥ 0 then (((2^p.toNat : Nat) : Int), (1 : Int))
    else (1, ((2^(-p).toNat : Nat) : Int)) := rfl
  rw [hs]
  by_cases hz : F64.exponentField x = 0
  · simp only [p, hz, ↓reduceIte, Nat.zero_sub, Nat.pow_zero, Int.natCast_one,
      (show ¬(-1074 : Int) ≥ 0 by decide), Int.one_mul]
    rfl
  · simp only [p, hz, ↓reduceIte]
    by_cases hbig : (F64.exponentField x : Int)-1075 ≥ 0
    · simp only [hbig, ↓reduceIte, Int.mul_one]
      have he : ((F64.exponentField x : Int)-1075).toNat = F64.exponentField x-1075 := by omega
      rw [he, ← Int.natCast_mul, ← Nat.pow_add,
        show F64.exponentField x-1075+1074 = F64.exponentField x-1 by omega]
    · simp only [hbig, ↓reduceIte, Int.one_mul]
      have he : (-((F64.exponentField x : Int)-1075)).toNat = 1075-F64.exponentField x := by omega
      rw [he, ← Int.natCast_mul, ← Nat.pow_add,
        show F64.exponentField x-1+(1075-F64.exponentField x) = 1074 by omega]

theorem floatCheckEpsilonFiniteSpacing (x : F64) (hx : F64.isfinite x = true) :
    F64.isfinite (F64.eps x) = true ∧ F64.signbit (F64.eps x) = false ∧
      (F64.toRat (F64.eps x)).1 * (Spacing64 x).2 =
        (Spacing64 x).1 * ((F64.toRat (F64.eps x)).2 : Int) := by
  have hE : F64.exponentField x ≤ 2046 := by
    have hm : F64.exponentField x < 2048 := Nat.mod_lt _ (by decide)
    have hn : F64.exponentField x ≠ 2047 := bne_iff_ne.mp hx
    omega
  have he := floatCheckEpsilonPowerProperties (F64.exponentField x-1) (by omega)
  rw [← floatCheckEpsilonFiniteBits x hx] at he
  refine ⟨he.1, he.2.1, ?_⟩
  have hp : ((2^1074 : Nat) : Int) ≠ 0 := by decide
  apply Int.eq_of_mul_eq_mul_right hp
  calc
    ((F64.toRat (F64.eps x)).1 * (Spacing64 x).2) * ((2^1074 : Nat) : Int) =
      (((2^(F64.exponentField x-1) : Nat) : Int) * ((F64.toRat (F64.eps x)).2 : Int)) * (Spacing64 x).2 := by
        rw [Int.mul_right_comm, he.2.2]
    _ = ((Spacing64 x).1 * ((2^1074 : Nat) : Int)) * ((F64.toRat (F64.eps x)).2 : Int) := by
        rw [floatCheckSpacingPower x, Int.mul_right_comm]
    _ = ((Spacing64 x).1 * ((F64.toRat (F64.eps x)).2 : Int)) * ((2^1074 : Nat) : Int) := by
        rw [Int.mul_right_comm]

end JuliaLean.Derived.Topic10.Group1

-- EpsilonHypotPart
namespace JuliaLean.Derived.Topic10.Group1
open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.base.complex
open JuliaLean.Proofs.base.complex
open JuliaLean.base.complex.Models1Group19
open JuliaLean.Proofs.base.complex.Models1Group19
open Scalar.ProofsBits
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 5000

def floatCheckHypotFastRoot : F64 := F64.ofBits 0x3e46a09e667f3bcd
def floatCheckHypotMinRoot : F64 := F64.ofBits 0x2000000000000000

theorem floatCheckHypotFastRootSource :
    F64.sqrt (F64.div Fl64.eps Fl64.two) = .ok floatCheckHypotFastRoot := by decide

theorem floatCheckHypotMinRootSource : F64.sqrt F64.floatmin = .ok floatCheckHypotMinRoot := by decide

def floatCheckHypotTail (ax ay scale : F64) : Jl F64 := do
  let h ← F64.sqrt (F64.muladd ax ax (F64.mul ay ay))
  let hsquared := F64.mul h h
  let axsquared := F64.mul ax ax
  let corr := F64.sub
    (F64.add (F64.fma (F64.neg ay) ay (F64.sub hsquared axsquared)) (F64.fma h h (F64.neg hsquared)))
    (F64.fma ax ax (F64.neg axsquared))
  let h := F64.sub h (F64.div corr (F64.mul Fl64.two h))
  return F64.mul (F64.mul h scale) F64.one

theorem floatCheckHypotTailNan (ax ay scale : F64)
    (hn : F64.isnan ax = true ∨ F64.isnan ay = true) :
    ∃ r, floatCheckHypotTail ax ay scale = .ok r ∧ F64.isnan r = true := by
  have hsum : F64.isnan (F64.muladd ax ax (F64.mul ay ay)) = true := by
    rcases hn with hn | hn
    · exact floatCheckFmaNan _ _ _ (Or.inl hn)
    · exact floatCheckFmaNan _ _ _ (Or.inr (Or.inr (floatCheckMulNan _ _ (Or.inl hn))))
  unfold floatCheckHypotTail
  rw [floatCheckSqrtNan _ hsum]
  dsimp only [Bind.bind, Pure.pure, Except.bind, Except.pure]
  refine ⟨_, rfl, ?_⟩
  apply floatCheckMulNan
  left
  apply floatCheckMulNan
  left
  apply floatCheckSubNan
  left
  exact floatCheckQuietNan _ hsum

theorem floatCheckHypotNan (x y : F64)
    (hxi : F64.isinf (F64.div (F64.abs x) F64.one) = false)
    (hyi : F64.isinf (F64.div (F64.abs y) F64.one) = false)
    (hn : F64.isnan x = true ∨ F64.isnan y = true) :
    ∃ r, Fl64.hypot x y = .ok r ∧ F64.isnan r = true := by
  let ax := F64.div (F64.abs x) F64.one
  let ay := F64.div (F64.abs y) F64.one
  let scale := F64.mul Fl64.eps floatCheckHypotMinRoot
  have hnan : F64.isnan ax = true ∨ F64.isnan ay = true := by
    rcases hn with hn | hn
    · left
      exact floatCheckDivNan _ _ (Or.inl (by rw [(floatCheckAbsClasses _).1]; exact hn))
    · right
      exact floatCheckDivNan _ _ (Or.inl (by rw [(floatCheckAbsClasses _).1]; exact hn))
  have horder := (floatCheckNanComparison ax ay hnan).1
  have hsmall : F64.le ay (F64.mul ax floatCheckHypotFastRoot) = false := by
    rcases hnan with hnan | hnan
    · exact (floatCheckNanComparison _ _ (Or.inr (floatCheckMulNan _ _ (Or.inl hnan)))).2
    · exact (floatCheckNanComparison _ _ (Or.inl hnan)).2
  have heval : Fl64.hypot x y =
      if F64.lt floatCheckHi ax then floatCheckHypotTail (F64.mul ax scale) (F64.mul ay scale) (F64.div F64.one scale)
      else if F64.lt ay floatCheckHypotMinRoot then floatCheckHypotTail (F64.div ax scale) (F64.div ay scale) scale
      else floatCheckHypotTail ax ay F64.one := by
    unfold Fl64.hypot
    dsimp only
    rw [hxi, hyi, horder]
    simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    change (do
      let r ← F64.sqrt (F64.div Fl64.eps Fl64.two)
      if F64.le ay (F64.mul ax r) then return F64.abs x
      let sfm ← F64.sqrt F64.floatmin
      let shm ← F64.sqrt (F64.div F64.floatmax Fl64.two)
      let sc := F64.mul Fl64.eps sfm
      let (ax', ay', sc') := if F64.lt shm ax then (F64.mul ax sc, F64.mul ay sc, F64.div F64.one sc)
        else if F64.lt ay sfm then (F64.div ax sc, F64.div ay sc, sc) else (ax, ay, F64.one)
      floatCheckHypotTail ax' ay' sc') = _
    rw [floatCheckHypotFastRootSource, floatCheckHypotMinRootSource, floatCheckSqrtHi]
    simp only [Bind.bind, Pure.pure, Except.bind, Except.pure, hsmall, Bool.false_eq_true, ↓reduceIte]
    split
    · simp only [Prod.fst, Prod.snd, scale]
    · split <;> simp only [Prod.fst, Prod.snd, scale]
  rw [heval]
  split
  · apply floatCheckHypotTailNan
    rcases hnan with hn | hn
    · exact Or.inl (floatCheckMulNan _ _ (Or.inl hn))
    · exact Or.inr (floatCheckMulNan _ _ (Or.inl hn))
  · split
    · apply floatCheckHypotTailNan
      rcases hnan with hn | hn
      · exact Or.inl (floatCheckDivNan _ _ (Or.inl hn))
      · exact Or.inr (floatCheckDivNan _ _ (Or.inl hn))
    · exact floatCheckHypotTailNan ax ay F64.one hnan

end JuliaLean.Derived.Topic10.Group1

-- EpsilonNonfinitePart
namespace JuliaLean.Derived.Topic10.Group1
open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.base.complex
open JuliaLean.Proofs.base.complex
open JuliaLean.base.complex.Models1Group19
open JuliaLean.Proofs.base.complex.Models1Group19
open Scalar.ProofsBits
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 5000

theorem floatCheckF64DivideOne (x : F64) (hx : F64.isfinite x = true) : F64.div x F64.one = x := by
  have hx' : (Fl.ofF64 x).isfinite = true := (floatCheckFlOfF64Classes x).1.trans hx
  have hr := SmallExact.wideRound_scaled_toRat .f32 (Fl.ofF64 x) hx' 52 (Fl.ofF64 x).signbit
  change Fl.ofF64 (F64.roundRat ((Fl.ofF64 x).toRat.1 * ((2^52 : Nat) : Int))
    ((Fl.ofF64 x).toRat.2 * 2^52) (Fl.ofF64 x).signbit) =
      (Fl.roundRat (Fl.ofF64 x).toRat.1 (Fl.ofF64 x).toRat.2 (Fl.ofF64 x).signbit : Fl double) at hr
  rw [SmallExact.roundRat_toRat SmallExact.good_double _ hx'] at hr
  have hr64 := congrArg Fl.toF64 hr
  simp only [floatCheckWideRound, floatCheckFlToOfF64, floatCheckFlOfF64Rat,
    (floatCheckFlOfF64Classes x).2.2.2.1] at hr64
  obtain ⟨hxn, hxi⟩ := floatCheckF64FiniteClasses x hx
  have h1n : F64.isnan F64.one = false := rfl
  have h1i : F64.isinf F64.one = false := rfl
  have h1z : F64.iszero F64.one = false := rfl
  simp only [F64.div, hxn, hxi, h1n, h1i, h1z, Bool.false_eq_true,
    Bool.false_and, Bool.and_false, Bool.false_or, ↓reduceIte]
  change F64.roundRat ((F64.toRat x).1 * ((2^52 : Nat) : Int))
    ((F64.toRat x).2 * 2^52) (F64.signbit x != false) = x
  have hs : (F64.signbit x != false) = F64.signbit x := by cases F64.signbit x <;> rfl
  rw [hs]
  exact hr64

theorem floatCheckEpsilonDivNotInf (x : F64) :
    F64.isinf (F64.div (F64.abs (F64.eps x)) F64.one) = false := by
  cases hx : F64.isfinite x with
  | false =>
    have hn := floatCheckEpsilonNonfinite x hx
    apply floatCheckNaNNotInf
    apply floatCheckDivNan
    left
    rw [(floatCheckAbsClasses _).1]
    exact hn
  | true =>
    have he := (floatCheckEpsilonFiniteSpacing x hx).1
    have ha := (floatCheckAbsClasses (F64.eps x)).2.trans he
    rw [floatCheckF64DivideOne _ ha]
    exact (floatCheckF64FiniteClasses _ ha).2

theorem floatCheckEpsilonComplexNonfinite (z : ComplexF64)
    (hz : F64.isfinite z.re = false ∨ F64.isfinite z.im = false) :
    ∃ r, epsilonComplexF64 z = .ok r ∧ NaN64 r := by
  have hn : F64.isnan (F64.eps z.re) = true ∨ F64.isnan (F64.eps z.im) = true := by
    rcases hz with hz | hz
    · exact Or.inl (floatCheckEpsilonNonfinite _ hz)
    · exact Or.inr (floatCheckEpsilonNonfinite _ hz)
  obtain ⟨r, hr, hn⟩ := floatCheckHypotNan (F64.eps z.re) (F64.eps z.im)
    (floatCheckEpsilonDivNotInf z.re) (floatCheckEpsilonDivNotInf z.im) hn
  refine ⟨r, ?_, (floatCheckNaNSpec r).mpr hn⟩
  exact hr

end JuliaLean.Derived.Topic10.Group1

-- EpsilonPowerFormPart
namespace JuliaLean.Derived.Topic10.Group1
open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.base.complex
open JuliaLean.Proofs.base.complex
open JuliaLean.base.complex.Models1Group19
open JuliaLean.Proofs.base.complex.Models1Group19
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 5000

theorem floatCheckEpsilonPowerForm (x : F64) (hx : F64.isfinite x = true) :
    let p : Int := ((F64.exponentField x-1 : Nat) : Int)-1074;
    -1074 ≤ p ∧ p ≤ 971 ∧ F64.eps x =
      (if p < -1022 then F64.ofBits (2^(p+1074).toNat)
      else F64.ofBits ((p+1023).toNat*2^52)) := by
  let k := F64.exponentField x-1
  let p : Int := (k : Int)-1074
  have hE : F64.exponentField x ≤ 2046 := by
    have hm : F64.exponentField x < 2048 := Nat.mod_lt _ (by decide)
    have hn : F64.exponentField x ≠ 2047 := bne_iff_ne.mp hx
    omega
  change -1074 ≤ p ∧ p ≤ 971 ∧ F64.eps x = _
  refine ⟨by dsimp only [p]; omega, by dsimp only [p, k]; omega, ?_⟩
  rw [floatCheckEpsilonFiniteBits x hx]
  change F64.ofBits (floatCheckEpsilonBits k) =
    (if p < -1022 then F64.ofBits (2^(p+1074).toNat) else F64.ofBits ((p+1023).toNat*2^52))
  unfold floatCheckEpsilonBits
  by_cases hk : k < 52
  · have hp : p < -1022 := by dsimp only [p]; omega
    have he : (p+1074).toNat = k := by dsimp only [p]; omega
    simp only [hk, hp, ↓reduceIte, he]
  · have hp : ¬ p < -1022 := by dsimp only [p]; omega
    have he : (p+1023).toNat = k-51 := by dsimp only [p]; omega
    simp only [hk, hp, ↓reduceIte, he]

end JuliaLean.Derived.Topic10.Group1

end
