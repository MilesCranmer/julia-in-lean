import JuliaLean.Proofs.base.intfuncs
import JuliaLean.Proofs.base.math
import JuliaLean.Proofs.RemainingGaps.Arithmetic.Binary64
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RatError
import JuliaLean.Proofs.Search.roundints.SandwichPart2
import JuliaLean.Proofs.Search.roundints.Grid
import JuliaLean.Reasonable

/-!
Metamorphic contracts for the concrete native integer square-root model.
The supplied `IsqrtNativeFloor` remains the primary exactness obligation. These
properties add order and exact-square relations without repeating that statement.
-/

namespace JuliaLean.Proofs.Search.roundints

open JuliaLean JuliaLean.Registry
open JuliaLean.base.intfuncs.Models2Group16

/-- The documented floor-square-root function is monotone on nonnegative
inputs. Source: base/intfuncs.jl:1284-1302. -/
def IsqrtMonotone : Prop :=
  ∀ (W : Type) (t : IntTy) (x y r s : JInt t) (world : W),
    0 ≤ x.val → x.val ≤ y.val →
    isqrtNative x world = some (.ok (r, world)) →
    isqrtNative y world = some (.ok (s, world)) → r.val ≤ s.val

/-- A representable nonnegative perfect square is recovered exactly; the
square relation is in mathematical integers, so overflowing x*x is excluded.
Source: base/intfuncs.jl:1284-1302. -/
def IsqrtPerfectSquare : Prop :=
  ∀ (W : Type) (t : IntTy) (root square : JInt t) (world : W),
    0 ≤ root.val → square.val = root.val * root.val →
    isqrtNative square world = some (.ok (root, world))

theorem squareInterval_order (x y r s : Int)
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrx : r*r ≤ x) (hys : y < (s+1)*(s+1)) (hxy : x ≤ y) : r ≤ s := by
  by_cases h : r ≤ s
  · exact h
  · have hsr : s+1 ≤ r := by omega
    have hsq := Int.mul_self_le_mul_self (by omega : 0 ≤ s+1) hsr
    omega

/-- The estimate's squared error and the remainder above `k²` together
determine whether one integer Newton step can overshoot `k + 1`. -/
theorem newtonStep_floor_or_succ (n s k : Int)
    (hn : 0 ≤ n) (hs : 0 < s) (hk : k * k ≤ n)
    (hclose : (s - k) * (s - k) + (n - k * k) < 4 * s) :
    (s + n.tdiv s) / 2 = k ∨ (s + n.tdiv s) / 2 = k + 1 := by
  have hsq : 0 ≤ (s - k) * (s - k) := by
    by_cases h : 0 ≤ s - k
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hexpand : (s - k) * (s - k) = s * s - (2 * k) * s + k * k := by
    grind
  have hlo : (2 * k - s) * s ≤ n := by
    rw [Int.sub_mul]
    omega
  have hhi : n < (2 * (k + 2) - s) * s := by
    rw [Int.sub_mul, show 2 * (k + 2) = 2 * k + 4 by omega, Int.add_mul]
    omega
  have hdivLo := (Int.le_ediv_iff_mul_le hs).mpr hlo
  have hdivHi := (Int.ediv_lt_iff_lt_mul hs).mpr hhi
  rw [Int.tdiv_eq_ediv_of_nonneg hn]
  omega

/-- A seed within `k / 2^48 + 2` of the floor root `k` suffices for one step. -/
theorem newtonStep_wide_close_seed (n s k : Int)
    (hk0 : 65535 ≤ k) (hcap : k ≤ 18446744073709551616)
    (hl : k * k ≤ n) (hu : n < (k + 1) * (k + 1))
    (hclose : (281474976710656 : Int) * ((s - k).natAbs : Int) ≤ k + 562949953421312) :
    (s + n.tdiv s) / 2 = k ∨ (s + n.tdiv s) / 2 = k + 1 := by
  let d : Int := (s - k).natAbs
  change (281474976710656 : Int) * d ≤ k + 562949953421312 at hclose
  have hd0 : 0 ≤ d := Int.natCast_nonneg _
  have hneg : -(s - k) ≤ d := by
    simpa only [d, Int.natAbs_neg] using (Int.le_natAbs (a := -(s - k)))
  have hsq : (s - k) * (s - k) = d * d := by
    by_cases hp : 0 ≤ s - k
    · dsimp only [d]
      rw [Int.ofNat_natAbs_of_nonneg hp]
    · dsimp only [d]
      rw [Int.ofNat_natAbs_of_nonpos (by omega), Int.neg_mul_neg]
  have hmargin : d * d + 4 * d < 2 * k := by
    by_cases hsmall : k < 17179869184
    · have h : d ≤ 2 := by omega
      have sq := Int.mul_self_le_mul_self hd0 h
      omega
    · have h : d ≤ 65538 := by omega
      have sq := Int.mul_self_le_mul_self hd0 h
      omega
  have hn : 0 ≤ n := Int.le_trans (Int.mul_nonneg (by omega) (by omega)) hl
  have hs : 0 < s := by
    have := Int.mul_nonneg hd0 hd0
    omega
  have htop : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by grind
  rw [htop] at hu
  apply newtonStep_floor_or_succ n s k hn hs hl
  rw [hsq]
  omega

private theorem newtonStep_before_succ (n s k : Int) (hn : 0 ≤ n) (hs : 0 < s)
    (hgap : (s - (k + 1)) * (s - (k + 1)) < (k + 1) * (k + 1) - n) :
    (s + n.tdiv s) / 2 ≤ k := by
  have hpoly : (s - (k + 1)) * (s - (k + 1)) =
      s * s - (2 * (k + 1)) * s + (k + 1) * (k + 1) := by grind
  have hdiv := (Int.ediv_lt_iff_lt_mul hs).mpr
    (show n < (2 * (k + 1) - s) * s by rw [Int.sub_mul]; omega)
  rw [Int.tdiv_eq_ediv_of_nonneg hn]
  omega

private theorem newtonStep_overshoot_error (n s k : Int) (hn : 0 ≤ n) (hs : 0 < s)
    (hm : (s + n.tdiv s) / 2 = k + 1) :
    (k + 1) * (k + 1) - n ≤ (s - (k + 1)) * (s - (k + 1)) := by
  by_cases h : (k + 1) * (k + 1) - n ≤ (s - (k + 1)) * (s - (k + 1))
  · exact h
  · have hle := newtonStep_before_succ n s k hn hs (by omega)
    omega

private theorem seedGap_sq_bound (s k b : Int) (hb : 0 ≤ b)
    (h : ((s - k).natAbs : Int) ≤ b) :
    (s - (k + 1)) * (s - (k + 1)) ≤ (b + 1) * (b + 1) := by
  have hp := Int.le_natAbs (a := s - k)
  have hm := Int.le_natAbs (a := -(s - k))
  rw [Int.natAbs_neg, Int.neg_sub] at hm
  by_cases hn : 0 ≤ s - (k + 1)
  · exact Int.mul_self_le_mul_self hn (by omega)
  · have h' := Int.mul_self_le_mul_self (by omega : 0 ≤ -(s - (k + 1)))
      (by omega : -(s - (k + 1)) ≤ b + 1)
    simpa only [Int.neg_mul_neg] using h'

private theorem roundQuotient_at_upper_edge (n d q : Nat) (hd : 0 < d)
    (hlo : 2 * (q * d) < 2 * n + d) (hhi : n < q * d) :
    JuliaLean.Promotion.Fl.roundQuotient n d = q := by
  have h := JuliaLean.Proofs.RemainingGaps.RationalRounding.roundQuotient_adjacent n d
  have hp : 0 < q := by
    by_cases hz : q = 0
    · simp [hz] at hhi
    · omega
  have hq : (q - 1) * d + d = q * d := by
    conv => lhs; rhs; rw [← Nat.one_mul d]
    rw [← Nat.add_mul, Nat.sub_add_cancel hp]
  have hl := (Nat.le_div_iff_mul_le hd).mpr (show (q - 1) * d ≤ n by omega)
  have hu := (Nat.div_lt_iff_lt_mul hd).mpr hhi
  have he : n / d = q - 1 := by omega
  rcases h with h | h
  · have hb := (JuliaLean.Proofs.RemainingGaps.RationalRounding.roundQuotient_half_error n d hd).1
    rw [h, he, Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hb
    omega
  · omega

private theorem positive_seed_input (n D y : Int) (hD : 0 < D) (hn : 2 ≤ n)
    (h : 9007199254740992 * ((y - n * D).natAbs : Int) ≤ n * D) :
    D ≤ y := by
  have hb := Int.mul_le_mul_of_nonneg_right hn (Int.le_of_lt hD)
  have hd : y < D → n * D - y > D := by omega
  by_cases hy : D ≤ y
  · exact hy
  · have he : n * D - y ≤ ((y - n * D).natAbs : Int) := by
      have hh := Int.le_natAbs (a := -(y - n * D))
      rw [Int.natAbs_neg, Int.neg_sub] at hh
      exact hh
    have hprod := Int.mul_le_mul_of_nonneg_left he (show (0 : Int) ≤ 9007199254740992 by decide)
    omega

private theorem scaled_gap_of_squares (C lo hi b : Int)
    (hC : 0 ≤ C) (h : lo ≤ hi) (hb : 0 < b) (hb' : b ≤ hi + lo)
    (hsq : C * (hi * hi - lo * lo) ≤ b * b) :
    C * (hi - lo) ≤ b := by
  apply (Int.mul_le_mul_right hb).mp
  calc
    (C * (hi - lo)) * b ≤ (C * (hi - lo)) * (hi + lo) :=
      Int.mul_le_mul_of_nonneg_left hb' (Int.mul_nonneg hC (by omega))
    _ = C * (hi * hi - lo * lo) := by grind
    _ ≤ b * b := hsq

private theorem scaled_trunc_window (C D k r : Int) (hC : 1 ≤ C) (hD : 0 < D)
    (hl : C * (k * D - r) ≤ k * D)
    (hu : C * (r - (k + 1) * D) ≤ (k + 1) * D) :
    C * ((r / D - k).natAbs : Int) ≤ k + 2 * C := by
  let s := r / D
  have hsL : s * D ≤ r := (Int.le_ediv_iff_mul_le hD).mp (Int.le_refl s)
  have hsU : r < (s + 1) * D := (Int.ediv_lt_iff_lt_mul hD).mp (by show s < s + 1; omega)
  change C * ((s - k).natAbs : Int) ≤ k + 2 * C
  by_cases h : 0 ≤ s - k
  · rw [Int.ofNat_natAbs_of_nonneg h]
    have hs := Int.mul_le_mul_of_nonneg_left
      (show s * D - (k + 1) * D ≤ r - (k + 1) * D by omega) (by omega : 0 ≤ C)
    have hh := Int.le_trans hs hu
    rw [← Int.sub_mul, ← Int.mul_assoc] at hh
    have hh' := (Int.mul_le_mul_right hD).mp hh
    rw [show s - (k + 1) = s - k - 1 by omega, Int.mul_sub, Int.mul_one] at hh'
    omega
  · rw [Int.ofNat_natAbs_of_nonpos (by omega), Int.neg_sub]
    rw [Int.add_mul, Int.one_mul] at hsU
    have hs := Int.mul_le_mul_of_nonneg_left
      (show k * D - s * D ≤ k * D - r + D by omega) (by omega : 0 ≤ C)
    rw [← Int.sub_mul, ← Int.mul_assoc, Int.mul_add] at hs
    have h' : (C * (k - s)) * D ≤ k * D + C * D := by omega
    rw [← Int.add_mul] at h'
    have h'' := (Int.mul_le_mul_right hD).mp h'
    omega

private theorem square_seed_window (D k r : Int) (hD : 0 < D) (hk : 0 < k) (hr : 0 ≤ r)
    (hlo : 9007199254740991 * ((k * D) * (k * D)) ≤ 9007199254740996 * (r * r))
    (hhi : 9007199254740988 * (r * r) ≤ 9007199254740993 * (((k + 1) * D) * ((k + 1) * D))) :
    (281474976710656 : Int) * (((r / D) - k).natAbs : Int) ≤ k + 562949953421312 := by
  let b := k * D
  let a := (k + 1) * D
  have hab : a = b + D := by
    dsimp only [a, b]
    rw [Int.add_mul, Int.one_mul]
  let s := r / D
  let C : Int := 281474976710656
  have hC : 0 ≤ C := by decide
  have hb : 0 < b := Int.mul_pos hk hD
  have hloS : C * (b - r) ≤ b := by
    by_cases h : r ≤ b
    · have hrs := Int.mul_self_le_mul_self hr h
      have hdiff : 0 ≤ b * b - r * r := by omega
      have hcoef := Int.mul_le_mul_of_nonneg_right
        (show 5 * C ≤ (9007199254740991 : Int) by decide) hdiff
      change 9007199254740991 * (b * b) ≤ 9007199254740996 * (r * r) at hlo
      apply scaled_gap_of_squares C r b b hC h hb (by omega)
      simp only [Int.mul_sub, Int.mul_assoc] at hcoef ⊢
      dsimp only [C] at hcoef ⊢
      omega
    · have hm := Int.mul_nonpos_of_nonneg_of_nonpos hC (show b - r ≤ 0 by omega)
      omega
  have ha : 0 < a := by omega
  have hhiS : C * (r - a) ≤ a := by
    by_cases h : a ≤ r
    · have hrs := Int.mul_self_le_mul_self (Int.le_of_lt ha) h
      have hdiff : 0 ≤ r * r - a * a := by omega
      have hcoef := Int.mul_le_mul_of_nonneg_right
        (show 5 * C ≤ (9007199254740988 : Int) by decide) hdiff
      change 9007199254740988 * (r * r) ≤ 9007199254740993 * (a * a) at hhi
      apply scaled_gap_of_squares C a r a hC h ha (by omega)
      simp only [Int.mul_sub, Int.mul_assoc] at hcoef ⊢
      dsimp only [C] at hcoef ⊢
      omega
    · have hm := Int.mul_nonpos_of_nonneg_of_nonpos hC (show r - a ≤ 0 by omega)
      omega
  exact scaled_trunc_window C D k r (by decide) hD hloS hhiS

private theorem scaled_abs_bounds (P v w M : Int) (hP : 0 ≤ P)
    (h : P * ((v - w).natAbs : Int) ≤ M) :
    P * w - M ≤ P * v ∧ P * v ≤ P * w + M := by
  have hhi := Int.le_natAbs (a := v - w)
  have hlo : -(v - w) ≤ ((v - w).natAbs : Int) := by
    simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -(v - w)))
  have ha := Int.le_trans (Int.mul_le_mul_of_nonneg_left hhi hP) h
  have hb := Int.le_trans (Int.mul_le_mul_of_nonneg_left hlo hP) h
  simp only [Int.mul_sub, Int.mul_neg] at ha hb
  exact ⟨by omega, by omega⟩

private theorem rounded_square_seed_window (n k D y r : Int)
    (hD : 0 < D) (hk : 0 < k) (hr : 0 ≤ r)
    (hl : k * k ≤ n) (hu : n < (k + 1) * (k + 1))
    (hinput : 9007199254740992 * ((y - n * D).natAbs : Int) ≤ n * D)
    (hroot : 4503599627370496 * ((r * r - y * D).natAbs : Int) ≤ 2 * (r * r)) :
    (281474976710656 : Int) * (((r / D) - k).natAbs : Int) ≤ k + 562949953421312 := by
  let N := n * (D * D)
  let Y := y * D
  let R := r * r
  have hi := scaled_abs_bounds 9007199254740992 y (n * D) (n * D) (by decide) hinput
  have hd := Int.le_of_lt hD
  have hil := Int.mul_le_mul_of_nonneg_right hi.1 hd
  have hih := Int.mul_le_mul_of_nonneg_right hi.2 hd
  simp only [Int.sub_mul, Int.add_mul, Int.mul_assoc] at hil hih
  change 9007199254740992 * N - N ≤ 9007199254740992 * Y at hil
  change 9007199254740992 * Y ≤ 9007199254740992 * N + N at hih
  have hroot' : 9007199254740992 * ((R - Y).natAbs : Int) ≤ 4 * R := by
    have hh := Int.mul_le_mul_of_nonneg_left hroot (show (0 : Int) ≤ 2 by decide)
    simpa only [R, Y, ← Int.mul_assoc, show (2 : Int) * 4503599627370496 = 9007199254740992 by decide,
      show (2 : Int) * 2 = 4 by decide] using hh
  obtain ⟨hsl, hsh⟩ := scaled_abs_bounds 9007199254740992 R Y (4 * R) (by decide) hroot'
  have hl' : (k * D) * (k * D) ≤ N := by
    calc
      _ = (k * k) * (D * D) := by ac_rfl
      _ ≤ N := Int.mul_le_mul_of_nonneg_right hl (Int.mul_nonneg hd hd)
  have hu' : N ≤ ((k + 1) * D) * ((k + 1) * D) := by
    calc
      N ≤ ((k + 1) * (k + 1)) * (D * D) :=
        Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hu) (Int.mul_nonneg hd hd)
      _ = _ := by ac_rfl
  apply square_seed_window D k r hD hk hr
  · have h := Int.mul_le_mul_of_nonneg_left hl' (show (0 : Int) ≤ 9007199254740991 by decide)
    exact Int.le_trans h (by omega : 9007199254740991 * N ≤ 9007199254740996 * R)
  · have h := Int.mul_le_mul_of_nonneg_left hu' (show (0 : Int) ≤ 9007199254740993 by decide)
    exact Int.le_trans (by omega : 9007199254740988 * R ≤ 9007199254740993 * N) h

/-- For an exact integer input with floor root below 65536, binary64 square-root
rounding cannot reach the next integer. Compare with the representable number
one unit of 2⁻¹⁸ below that integer. -/
theorem smallIntegerSqrtKeyBracket
    (x : JuliaLean.base.float.FV .f64) (n k : Int)
    (hx : x.isfinite = true) (hs : x.signbit = false)
    (hk : 0 ≤ k) (hcap : k + 1 ≤ 65536)
    (hl : k ^ 2 ≤ n) (hu : n < (k + 1) ^ 2)
    (hkey : x.key = n * (JuliaLean.base.float.FTy.f64.fmt.den : Int)) :
    let D : Int := JuliaLean.base.float.FTy.f64.fmt.den
    k * D ≤ (JuliaLean.C.jlSqrtLlvm x).key ∧
      (JuliaLean.C.jlSqrtLlvm x).key < (k + 1) * D := by
  let D : Int := JuliaLean.base.float.FTy.f64.fmt.den
  have hD : 0 < D := Int.natCast_pos.mpr JuliaLean.base.float.FTy.f64.fmt.den_pos
  have hD0 : 0 ≤ D := Int.le_of_lt hD
  have sq (z : Int) : z ^ 2 = z * z := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  change x.key = n * D at hkey
  let lo : JuliaLean.base.float.FV .f64 := JuliaLean.Promotion.Fl.ofInt k
  have good := JuliaLean.Proofs.base.float.good_fty .f64
  have hkfit : k.natAbs < 2 ^ (JuliaLean.base.float.FTy.f64.fmt.sb + 1) := by
    change k.natAbs < 9007199254740992
    omega
  obtain ⟨hlo, hloKey⟩ := JuliaLean.Promotion.Fl.ofInt_key good k hkfit
  change lo.key = k * D at hloKey
  have hlowSquare : lo.key ^ 2 ≤ x.key * D := by
    rw [hloKey, hkey, Int.mul_pow, sq D]
    simpa only [Int.mul_assoc] using
      Int.mul_le_mul_of_nonneg_right hl (Int.mul_nonneg hD0 hD0)
  have hlow := JuliaLean.Derived.Topic4.Group9.root_sqrt_lower_bound x lo hx hs hlo
    (by rw [hloKey]; exact Int.mul_nonneg hk hD0) hlowSquare
  let c : Int := (k + 1) * 262144 - 1
  have hc : 0 < c := by dsimp [c]; omega
  have hcfit : c.natAbs < 2 ^ (JuliaLean.base.float.FTy.f64.fmt.sb + 1) := by
    change c.natAbs < 9007199254740992
    dsimp [c] at hc ⊢
    omega
  have hlog : c.natAbs.log2 < 53 := (Nat.log2_lt (by omega)).mpr hcfit
  let hi : JuliaLean.base.float.FV .f64 := JuliaLean.Promotion.Fl.roundRat c (2 ^ 18) false
  obtain ⟨hhi, hhiKey⟩ := JuliaLean.Promotion.Fl.roundRat_key good c c.natAbs 0 18 false
    (by simp) (by omega) hcfit (by change 19 ≤ c.natAbs.log2 + 0 + 1023; omega)
    (by change c.natAbs.log2 + 0 + 1023 < 18 + 2047; omega)
  change hi.key * 262144 = c * D at hhiKey
  have hhiNonneg : 0 ≤ hi.key :=
    (Int.mul_le_mul_right (by decide : (0 : Int) < 262144)).mp
      (by rw [Int.zero_mul, hhiKey]; exact Int.mul_nonneg (Int.le_of_lt hc) hD0)
  have hscaled : n * 262144 ^ 2 ≤ c ^ 2 := by
    have hbase := Int.mul_le_mul_of_nonneg_right
      (show n ≤ (k + 1) ^ 2 - 1 by omega) (by decide : (0 : Int) ≤ 262144 ^ 2)
    have hdiff : c ^ 2 - ((k + 1) ^ 2 - 1) * 262144 ^ 2 =
        262144 ^ 2 - 2 * 262144 * (k + 1) + 1 := by
      dsimp [c]
      simp only [sq]
      grind
    omega
  have hhighSquare : x.key * D ≤ hi.key ^ 2 := by
    apply (Int.mul_le_mul_right (by decide : (0 : Int) < 262144 ^ 2)).mp
    calc
      x.key * D * 262144 ^ 2 = (n * 262144 ^ 2) * D ^ 2 := by
        rw [hkey, sq D]
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ ≤ c ^ 2 * D ^ 2 := by
        apply Int.mul_le_mul_of_nonneg_right hscaled
        rw [sq]
        exact Int.mul_nonneg hD0 hD0
      _ = hi.key ^ 2 * 262144 ^ 2 := by rw [← Int.mul_pow, ← hhiKey, Int.mul_pow]
  have hhigh := JuliaLean.Derived.Topic4.Group9.root_sqrt_upper_bound x hi hx hs hhi
    hhiNonneg hhighSquare
  have hstrict : hi.key < (k + 1) * D := by
    apply (Int.mul_lt_mul_right (by decide : (0 : Int) < 262144)).mp
    rw [hhiKey, Int.mul_right_comm (k + 1) D]
    exact Int.mul_lt_mul_of_pos_right (by dsimp [c]; omega) hD
  rw [hloKey] at hlow
  exact ⟨hlow, Int.lt_of_le_of_lt hhigh hstrict⟩

private theorem truncVal_of_key_bracket
    (x : JuliaLean.base.float.FV .f64) (k : Int) (hx : x.isfinite = true) (hk : 0 ≤ k)
    (hl : k * (JuliaLean.base.float.FTy.f64.fmt.den : Int) ≤ x.key)
    (hu : x.key < (k + 1) * (JuliaLean.base.float.FTy.f64.fmt.den : Int)) :
    x.truncVal = k := by
  let D : Int := JuliaLean.base.float.FTy.f64.fmt.den
  let d : Int := x.toRat.2
  obtain ⟨hd, hrat⟩ := JuliaLean.Promotion.Fl.toRat_key
    (JuliaLean.Proofs.base.float.good_fty .f64) x hx
  have hd' : 0 < d := Int.natCast_pos.mpr hd
  have hD : 0 < D := Int.natCast_pos.mpr JuliaLean.base.float.FTy.f64.fmt.den_pos
  change x.toRat.1 * D = x.key * d at hrat
  have hlo : k * d ≤ x.toRat.1 := by
    apply (Int.mul_le_mul_right hD).mp
    rw [Int.mul_right_comm k d D, hrat]
    exact Int.mul_le_mul_of_nonneg_right hl (Int.le_of_lt hd')
  have hhi : x.toRat.1 < (k + 1) * d := by
    apply (Int.mul_lt_mul_right hD).mp
    rw [Int.mul_right_comm (k + 1) d D, hrat]
    exact Int.mul_lt_mul_of_pos_right hu hd'
  have hn : 0 ≤ x.toRat.1 := Int.le_trans (Int.mul_nonneg hk (Int.le_of_lt hd')) hlo
  change x.toRat.1.tdiv d = k
  rw [Int.tdiv_eq_ediv_of_nonneg hn]
  exact Int.le_antisymm
    (by have h := (Int.ediv_lt_iff_lt_mul hd').mpr hhi; omega)
    ((Int.le_ediv_iff_mul_le hd').mpr hlo)

/-- Furthest full-domain lemma: the outstanding supplied concrete floor
characterization suffices for monotonicity; no new callee assumptions are added. -/
theorem IsqrtMonotone_of_floor
    (hfloor : JuliaLean.Proofs.base.intfuncs.Models2Group16.IsqrtNativeFloor) :
    IsqrtMonotone := by
  intro W t x y r s world hx hxy hxr hys
  have hfx := hfloor W t x world
  have hfy := hfloor W t y world
  rw [if_neg (by omega : ¬ x.val < 0)] at hfx
  rw [if_neg (by omega : ¬ y.val < 0)] at hfy
  obtain ⟨r', hr', hnr, hrl, hru⟩ := hfx
  obtain ⟨s', hs', hns, hsl, hsu⟩ := hfy
  rw [hxr] at hr'
  rw [hys] at hs'
  cases hr'
  cases hs'
  exact squareInterval_order x.val y.val r.val s.val hnr hns hrl hsu hxy

/-- Furthest full-domain lemma for exact recovery of perfect squares. -/
theorem IsqrtPerfectSquare_of_floor
    (hfloor : JuliaLean.Proofs.base.intfuncs.Models2Group16.IsqrtNativeFloor) :
    IsqrtPerfectSquare := by
  intro W t root square world hroot hsquare
  have hs0 : 0 ≤ square.val := by
    rw [hsquare]
    exact Int.mul_nonneg hroot hroot
  have hfs := hfloor W t square world
  rw [if_neg (by omega : ¬ square.val < 0)] at hfs
  obtain ⟨r, hr, hr0, hrl, hru⟩ := hfs
  have hstrict : root.val*root.val < (root.val+1)*(root.val+1) :=
    Int.mul_self_lt_mul_self hroot (by omega)
  have hle : r.val ≤ root.val :=
    squareInterval_order square.val square.val r.val root.val hr0 hroot
      hrl (by simpa only [hsquare] using hstrict) (by omega)
  have hge : root.val ≤ r.val :=
    squareInterval_order square.val square.val root.val r.val hroot hr0
      (by omega) hru (by omega)
  have he : r = root := Subtype.ext (by omega)
  simpa only [he] using hr

local elab "runtimeSqrtFloor" : term => do
  let env ← Lean.getEnv
  let some (name, _) := env.constants.toList.find? (fun (name, _) =>
    Lean.privateToUserName name == `JuliaLean.Float.F64.sqrtFloor)
    | Lean.throwError "The installed Float64 square-root search was not found"
  return Lean.mkConst name

private theorem sqrtFloor_eq_sqrtFloorRatio (n d : Nat) :
    runtimeSqrtFloor n d = JuliaLean.C.sqrtFloorRatio n d := by
  funext fuel low high
  induction fuel generalizing low high with
  | zero => rfl
  | succ fuel ih =>
    let mid := (low + high) / 2
    change
      (if high ≤ low + 1 then low else if mid * mid * d ≤ n then
        runtimeSqrtFloor n d fuel mid high else runtimeSqrtFloor n d fuel low mid) =
      (if high ≤ low + 1 then low else if mid * mid * d ≤ n then
        JuliaLean.C.sqrtFloorRatio n d fuel mid high else JuliaLean.C.sqrtFloorRatio n d fuel low mid)
    rw [ih mid high, ih low mid]

open JuliaLean.Promotion (Fl) in
open Rounding.SandwichPart2 in
open JuliaLean.Proofs.RemainingGaps.Binary64Rounding (ofF64_packRounded) in
set_option maxRecDepth 32768 in
private theorem isqrtSqrtFloat64_nonnegative (x : JuliaLean.base.float.FV .f64)
    (hf : x.isfinite = true) (hs : x.signbit = false) :
    isqrtSqrtFloat64 x = .ok (JuliaLean.C.jlSqrtLlvm x) := by
  change Fl JuliaLean.Promotion.double at x
  have hn := Fl.isnan_of_finite hf
  have hi := Fl.isinf_of_finite hf
  change @Fl.isnan JuliaLean.Promotion.double x = false at hn
  change @Fl.isinf JuliaLean.Promotion.double x = false at hi
  change @Fl.signbit JuliaLean.Promotion.double x = false at hs
  have hback : Fl.ofF64 (Fl.toF64 x) = x := sw_ofF64_toF64 x
  have hrat : Float.F64.toRat (Fl.toF64 x) = x.toRat := sw_toF64_toRat x
  have hXf : Float.F64.isfinite (Fl.toF64 x) = true := (sw_toF64_isfinite x).trans hf
  have hXs : Float.F64.signbit (Fl.toF64 x) = false := by
    exact (sw_ofF64_signbit _).symm.trans ((congrArg Fl.signbit hback).trans hs)
  have hXn : Float.F64.isnan (Fl.toF64 x) = false := by
    exact (sw_ofF64_isnan _).symm.trans ((congrArg Fl.isnan hback).trans hn)
  have hXi := JuliaLean.FloatFuncs.ProofMisc.finite_not_inf _ hXf
  have hXz : Float.F64.iszero (Fl.toF64 x) = x.iszero := by
    exact (sw_ofF64_iszero _).symm.trans (congrArg Fl.iszero hback)
  have hXlt : Float.F64.lt (Fl.toF64 x) (Float.F64.zero false) = false := by
    simp [Float.F64.lt, hXn, hXs, show Float.F64.isnan (Float.F64.zero false) = false by decide,
      show Float.F64.signbit (Float.F64.zero false) = false by decide,
      show Float.F64.toBits (Float.F64.zero false) = 0 by decide]
  have hlog (n d : Nat) : Float.F64.floorLog2Rat n d = Fl.floorLog2Rat n d := rfl
  unfold isqrtSqrtFloat64
  change ((Float.F64.sqrt (Fl.toF64 x)) >>= fun y => Except.ok (Fl.ofF64 y)) = _
  unfold JuliaLean.C.jlSqrtLlvm JuliaLean.C.unaryFloat
  rw [JuliaLean.Proofs.base.float.finishFloat_eq]
  have hprep : (if (JuliaLean.Promotion.double == JuliaLean.Promotion.half) && x.isnan
      then JuliaLean.C.quietFloat x else x) = x := by
    have hd : (JuliaLean.Promotion.double == JuliaLean.Promotion.half) = false := by decide
    rw [hd]
    rfl
  rw (config := {transparency := .default}) [hprep]
  change ((Float.F64.sqrt (Fl.toF64 x)) >>= fun y => Except.ok (Fl.ofF64 y)) =
    Except.ok (@JuliaLean.C.sqrtFloat JuliaLean.Promotion.double x)
  unfold Float.F64.sqrt JuliaLean.C.sqrtFloat
  by_cases hz : x.iszero = true
  · simp only [hXlt, hXn, hXi, hXz, hn, hz, Bool.false_or, Bool.false_eq_true,
      ite_true, ite_false, Bind.bind, Except.bind, hback]
  · simp only [hXlt, hXn, hXi, hXz, hn, hi, hs, hz, Bool.false_or, Bool.false_eq_true,
      ite_false, hrat, hlog, Bind.bind, Except.bind, ofF64_packRounded, Nat.pow_two, Int.neg_mul]
    rw [sqrtFloor_eq_sqrtFloorRatio]
    rfl

open JuliaLean.Promotion (Fl) in
open JuliaLean.Proofs.RemainingGaps in
/-- Converting the input to binary64 incurs at most `2⁻⁵³` relative error. -/
private theorem sqrtInput_roundRat_relative_error_of_ne_zero (n : Int) (hn : n ≠ 0)
    (hb : n.natAbs < 2 ^ 128) :
    let y : JuliaLean.base.float.FV .f64 := Fl.roundRat n 1 false
    y.isfinite = true ∧
      2 ^ 53 * (y.toRat.1 - n * y.toRat.2).natAbs ≤ n.natAbs * y.toRat.2 := by
  let y : JuliaLean.base.float.FV .f64 := Fl.roundRat n 1 false
  let e := n.natAbs.log2
  let k := RationalError.roundingScale JuliaLean.Promotion.FTy.f64.fmt n 1
  have hn0 : n.natAbs ≠ 0 := by omega
  have hlog : Fl.floorLog2Rat n.natAbs 1 = (e : Int) := by
    simpa only [Nat.pow_zero, Int.natCast_zero, Int.sub_zero] using
      Fl.floorLog2Rat_pow n.natAbs 0 hn0
  have he : e < 128 := (Nat.log2_lt hn0).mpr hb
  have hk : k = (e : Int) - 52 := by
    unfold k RationalError.roundingScale
    rw [hlog]
    change max ((e : Int) - 52) (-1074) = (e : Int) - 52
    omega
  have hf : y.isfinite = true := by
    apply RationalRounding.roundRat_finite_of_exponent .f64 n 1 false (by decide)
    rw [hlog]
    change (e : Int) + 1 < 1024
    omega
  refine ⟨hf, ?_⟩
  let a := (y.toRat.1 - n * y.toRat.2).natAbs
  have ha : 2 * a * 2 ^ (-k).toNat ≤ y.toRat.2 * 2 ^ k.toNat := by
    have h := RationalError.roundRat_half_spacing_abs .f64 n 1 false (by decide) hf
    dsimp only at h
    simp only [Nat.one_mul, Int.natCast_one, Int.mul_one] at h
    exact h
  have hpow : 2 ^ 52 * 2 ^ k.toNat ≤ n.natAbs * 2 ^ (-k).toNat := by
    rw [← Nat.pow_add, show 52 + k.toNat = e + (-k).toNat by omega, Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le hn0)
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ (-k).toNat) _ (Nat.two_pow_pos _)
  change (2 ^ 53 * a) * 2 ^ (-k).toNat ≤ (n.natAbs * y.toRat.2) * 2 ^ (-k).toNat
  calc
    _ = 2 ^ 52 * (2 * a * 2 ^ (-k).toNat) := by
      rw [show (53 : Nat) = 52 + 1 by decide, Nat.pow_add, Nat.pow_one]
      ac_rfl
    _ ≤ 2 ^ 52 * (y.toRat.2 * 2 ^ k.toNat) := Nat.mul_le_mul_left _ ha
    _ = y.toRat.2 * (2 ^ 52 * 2 ^ k.toNat) := by ac_rfl
    _ ≤ y.toRat.2 * (n.natAbs * 2 ^ (-k).toNat) := Nat.mul_le_mul_left _ hpow
    _ = _ := by ac_rfl

open JuliaLean.Promotion (Fl) in
theorem sqrtInput_roundRat_relative_error (n : Int) (hn : 0 < n) (hb : n.natAbs < 2 ^ 128) :
    let y : JuliaLean.base.float.FV .f64 := Fl.roundRat n 1 false
    y.isfinite = true ∧
      2 ^ 53 * (y.toRat.1 - n * y.toRat.2).natAbs ≤ n.natAbs * y.toRat.2 :=
  sqrtInput_roundRat_relative_error_of_ne_zero n (by omega) hb

private theorem relative_error_in_keys (v key n : Int) (d D : Nat) (hd : 0 < d)
    (hkey : v * (D : Int) = key * (d : Int))
    (he : 2 ^ 53 * (v - n * d).natAbs ≤ n.natAbs * d) :
    2 ^ 53 * (key - n * D).natAbs ≤ n.natAbs * D := by
  have hdEq : (v - n * d) * (D : Int) = (key - n * D) * (d : Int) := by
    rw [Int.sub_mul, Int.sub_mul, hkey, Int.mul_right_comm n]
  have hNat := congrArg Int.natAbs hdEq
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hNat
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    _ = 2 ^ 53 * ((key - n * D).natAbs * d) := Nat.mul_assoc _ _ _
    _ = (2 ^ 53 * (v - n * d).natAbs) * D := by rw [← hNat, Nat.mul_assoc]
    _ ≤ (n.natAbs * d) * D := Nat.mul_le_mul_right _ he
    _ = _ := Nat.mul_right_comm _ _ _

open JuliaLean.Promotion (Fl) in
open JuliaLean.Proofs.base.float in
theorem sqrtInput_native_relative_error {t : IntTy} (x : JInt t) (hx : 0 < x.val) :
    let y := JuliaLean.base.float.floatOfInt .f64 x
    let D := JuliaLean.base.float.FTy.f64.fmt.den
    y.isfinite = true ∧ 2 ^ 53 * (y.key - x.val * D).natAbs ≤ x.val.natAbs * D := by
  let y : JuliaLean.base.float.FV .f64 := Fl.roundRat x.val 1 false
  let D := JuliaLean.base.float.FTy.f64.fmt.den
  have hcap : t.max < (2 : Int) ^ 128 := by cases t <;> decide
  have habs : x.val.natAbs < 2 ^ 128 := by
    apply Int.ofNat_lt.mp
    rw [Int.natCast_pow, Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hx)]
    exact Int.lt_of_le_of_lt x.property.2 hcap
  obtain ⟨hf, he⟩ := sqrtInput_roundRat_relative_error x.val hx habs
  obtain ⟨hd, hkey⟩ := Fl.toRat_key (good_fty .f64) y hf
  dsimp only
  rw [floatOfInt_roundRat]
  exact ⟨hf, relative_error_in_keys y.toRat.1 y.key x.val y.toRat.2 D hd hkey he⟩

open JuliaLean.Promotion (Fl) in
open JuliaLean.Promotion.Fl in
open JuliaLean.Proofs.base.float in
private theorem sqrtNeighbor_relative_gap {T : JuliaLean.base.float.FTy}
    (x : JuliaLean.base.float.FV T) (hf : x.isfinite = true) (hs : x.signbit = false)
    (hm : 2 ^ T.fmt.sb ≤ x.magnitude) :
    let P : Int := ((2 ^ T.fmt.sb : Nat) : Int)
    (0 ≤ x.key - (JuliaLean.base.float.prevfloat x).key ∧
      P * (x.key - (JuliaLean.base.float.prevfloat x).key) ≤ x.key) ∧
    (0 ≤ (JuliaLean.base.float.nextfloat x).key - x.key ∧
      P * ((JuliaLean.base.float.nextfloat x).key - x.key) ≤ x.key) := by
  have hm0 := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hm
  have hI : x.magnitude + 1 ≤ NextProofs.infMag T := (TruncProofs.isfinite_iff_mag x).mp hf
  have hN := Nat.lt_of_le_of_lt hI (NextProofs.infMag_lt_signMask T)
  have hP : x.magnitude - 1 < NextProofs.signMask T := by omega
  have hE := EpsilonNeighborProofs.finite_neighbors x hf hm0
  have hk : x.key = (magKey T.fmt x.magnitude : Int) := by simp [Fl.key, hs]
  have hprev := hE.2
  have hnext := hE.1
  simp only [hs, Bool.false_eq_true, ite_false] at hprev hnext
  rw [hprev, hnext, EpsilonNeighborProofs.encode_key T false _ hP,
    EpsilonNeighborProofs.encode_key T false _ hN, hk]
  simp only [Bool.false_eq_true, ite_false]
  have hpg := EpsilonNeighborProofs.magKey_next T.fmt (x.magnitude - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ x.magnitude)] at hpg
  rw [hpg, EpsilonNeighborProofs.magKey_next]
  have hexp := Nat.div_pos hm (Nat.two_pow_pos T.fmt.sb)
  have hbound : 2 ^ T.fmt.sb * 2 ^ (x.magnitude / 2 ^ T.fmt.sb - 1) ≤
      magKey T.fmt x.magnitude := by
    unfold magKey
    rw [if_neg (Nat.ne_of_gt hexp)]
    exact Nat.mul_le_mul_right _ (by omega)
  have hprev_le : (x.magnitude - 1) / 2 ^ T.fmt.sb ≤ x.magnitude / 2 ^ T.fmt.sb :=
    Nat.div_le_div_right (Nat.sub_le _ _)
  refine ⟨⟨Int.natCast_nonneg _, ?_⟩, ⟨Int.natCast_nonneg _, ?_⟩⟩
  · rw [← Int.natCast_mul]
    apply Int.ofNat_le.mpr
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) hbound
  · rw [← Int.natCast_mul]
    exact Int.ofNat_le.mpr hbound

open JuliaLean.Proofs.base.math.ArchiveSectionBLayer7 in
open JuliaLean.Derived.Topic4.Group9 in
private theorem sqrtCell_relative_error {T : JuliaLean.base.float.FTy}
    (x r : JuliaLean.base.float.FV T) (hx : x.isfinite = true) (hr : r.isfinite = true)
    (hs : r.signbit = false) (hm : 2 ^ T.fmt.sb ≤ r.magnitude)
    (hc : MathNearestSqrtCell x r) :
    let P : Int := ((2 ^ T.fmt.sb : Nat) : Int)
    let Q : Int := x.key * T.fmt.den
    P * ((r.key * r.key - Q).natAbs : Int) ≤ 2 * (r.key * r.key) := by
  let R := r.key
  let P : Int := ((2 ^ T.fmt.sb : Nat) : Int)
  let Q : Int := x.key * T.fmt.den
  let G := R / P
  have hP : 0 < P := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hR : 0 ≤ R := by
    simp only [R, JuliaLean.Promotion.Fl.key, hs, Bool.false_eq_true, ite_false]
    exact Int.natCast_nonneg _
  have hG : 0 ≤ G := Int.ediv_nonneg hR (Int.le_of_lt hP)
  have hGR : G ≤ R := Int.ediv_le_self _ hR
  have hPG : G * P ≤ R := (Int.le_ediv_iff_mul_le hP).mp (Int.le_refl G)
  obtain ⟨⟨hlo0, hlo⟩, ⟨hhi0, hhi⟩⟩ := sqrtNeighbor_relative_gap r hr hs hm
  let b := (JuliaLean.base.float.prevfloat r).key
  let a := (JuliaLean.base.float.nextfloat r).key
  change 0 ≤ R - b at hlo0
  change P * (R - b) ≤ R at hlo
  change 0 ≤ a - R at hhi0
  change P * (a - R) ≤ R at hhi
  have hl : R - b ≤ G := (Int.le_ediv_iff_mul_le hP).mpr
    (by rw [Int.mul_comm]; exact hlo)
  have hh : a - R ≤ G := (Int.le_ediv_iff_mul_le hP).mpr
    (by rw [Int.mul_comm]; exact hhi)
  have hGcap : G * (4 * R + G) ≤ 4 * (2 * R * G) := by
    calc
      _ ≤ G * (8 * R) := Int.mul_le_mul_of_nonneg_left (by omega) hG
      _ = _ := by rw [show (8 : Int) = 4 * 2 by decide]; ac_rfl
  have hcell := generic_sqrt_cell_key_interval x r hx hr hc
  have herror := generic_sqrt_cell_error_algebra R b a Q R G (2 * R * G)
    hR (by omega) (Int.le_refl _) hG ⟨hlo0, hl⟩ ⟨hhi0, hh⟩
    (by simpa only [Q, Int.mul_assoc] using hcell.1)
    (by simpa only [Q, Int.mul_assoc] using hcell.2) hGcap
  calc
    P * ((R * R - Q).natAbs : Int) ≤ P * (2 * R * G) :=
      Int.mul_le_mul_of_nonneg_left herror (Int.le_of_lt hP)
    _ = (2 * R) * (G * P) := by ac_rfl
    _ ≤ (2 * R) * R := Int.mul_le_mul_of_nonneg_left hPG (by omega)
    _ = 2 * (R * R) := Int.mul_assoc _ _ _

open JuliaLean.Promotion (Fl) in
open JuliaLean.Proofs.base.float in
open JuliaLean.Derived.Topic4.Group9 in
theorem sqrt64_normal_relative_error (x : JuliaLean.base.float.FV .f64)
    (hf : x.isfinite = true) (hs : x.signbit = false)
    (hlo : (JuliaLean.base.float.FTy.f64.fmt.den : Int) ≤ x.key) :
    let r := JuliaLean.C.jlSqrtLlvm x
    r.isfinite = true ∧ r.signbit = false ∧
      4503599627370496 * ((r.key * r.key -
        x.key * JuliaLean.base.float.FTy.f64.fmt.den).natAbs : Int) ≤ 2 * (r.key * r.key) := by
  let D : Int := JuliaLean.base.float.FTy.f64.fmt.den
  let one : JuliaLean.base.float.FV .f64 := Fl.ofInt 1
  let r := JuliaLean.C.jlSqrtLlvm x
  have hD : 0 < D := Int.natCast_pos.mpr JuliaLean.base.float.FTy.f64.fmt.den_pos
  have h0 : x.iszero = false := by
    apply Bool.eq_false_iff.mpr
    intro hz
    have he := FloatRoundDirections.finite_zero_key x hz
    omega
  have ho : one.isfinite = true ∧ one.signbit = false ∧
      4503599627370496 ≤ one.magnitude := by decide
  have hok : one.key = D := by
    have hk := (Fl.ofInt_key (good_fty .f64) 1 (by decide)).2
    rw [Int.one_mul] at hk
    exact hk
  have hb : one.key ^ 2 ≤ x.key * D := by
    rw [hok]
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    exact Int.mul_le_mul_of_nonneg_right hlo (Int.le_of_lt hD)
  have hlow := root_sqrt_lower_bound x one hf hs ho.1 (by rw [hok]; omega) hb
  obtain ⟨hr, hrs, _⟩ := early_sqrt_finite_positive x hf h0 hs
  have hm : 2 ^ JuliaLean.base.float.FTy.f64.fmt.sb ≤ r.magnitude := by
    change 4503599627370496 ≤ r.magnitude
    apply Classical.byContradiction
    intro h
    have hlt : r.magnitude < one.magnitude := by omega
    have hk := magKey_strictMono JuliaLean.base.float.FTy.f64.fmt hlt
    change one.key ≤ r.key at hlow
    simp only [Fl.key, ho.2.1, hrs, Bool.false_eq_true, ite_false] at hlow
    omega
  exact ⟨hr, hrs, sqrtCell_relative_error x r hf hr hrs hm (early_sqrt_complete_cell x hf h0 hs)⟩

open JuliaLean.Promotion (Fl) in
open JuliaLean.Proofs.base.float in
open JuliaLean.Proofs.base.float.FloatRoundDirections in
private theorem roundRat_unsigned_top (n : Int) (b : Nat) (hb : b = 64 ∨ b = 128)
    (hl : (2 : Int) ^ b - 4295360521 ≤ n ∨
      (b = 64 ∧ (2 : Int) ^ b - 9 ≤ n))
    (hu : n < (2 : Int) ^ b)
    (h64 : b = 64 → (2 : Int) ^ b - 9 ≤ n) :
    let y : JuliaLean.base.float.FV .f64 := Fl.roundRat n 1 false
    y.key = ((2 ^ b : Nat) : Int) * JuliaLean.base.float.FTy.f64.fmt.den := by
  let m := n.natAbs
  let d := 2 ^ (b - 53)
  have hn : 0 < n := by
    rcases hb with rfl | rfl <;> rcases hl with h | ⟨_, h⟩ <;> omega
  have hm : (m : Int) = n := Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hn)
  have hhN : m < 2 ^ b := by
    apply Int.ofNat_lt.mp
    rw [Int.natCast_pow, hm]
    exact hu
  have hlN : 2 ^ (b - 1) ≤ m := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_pow, hm]
    rcases hb with rfl | rfl <;> rcases hl with h | ⟨_, h⟩ <;> omega
  have he : m.log2 = b - 1 := by
    have h₁ := (Nat.le_log2 (by omega : m ≠ 0)).mpr hlN
    have h₂ := (Nat.log2_lt (by omega : m ≠ 0)).mpr hhN
    omega
  have hk := roundRat_integer_key .f64 n false (by omega)
    (by change m.log2 + 1023 < 2047; rw [he]; rcases hb with rfl | rfl <;> decide)
    (by change 52 ≤ m.log2; rw [he]; rcases hb with rfl | rfl <;> decide)
  have hd : 0 < d := Nat.two_pow_pos _
  have hp : 9007199254740992 * d = 2 ^ b := by
    rcases hb with rfl | rfl <;> decide
  have hnear : 2 * (9007199254740992 * d) < 2 * m + d := by
    rw [hp]
    apply Int.ofNat_lt.mp
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, hm]
    rcases hb with rfl | rfl
    · have h := h64 rfl
      change (2 : Int) * 18446744073709551616 < 2 * n + 2048
      omega
    · change (2 : Int) * 340282366920938463463374607431768211456 <
        2 * n + 37778931862957161709568
      rcases hl with h | ⟨h, _⟩
      · omega
      · contradiction
  have hq := roundQuotient_at_upper_edge m d 9007199254740992 hd hnear (hp.symm ▸ hhN)
  have hexp : m.log2 - JuliaLean.base.float.FTy.f64.fmt.sb = b - 53 := by
    change m.log2 - 52 = b - 53
    rw [he]
    omega
  rw [if_neg (by omega : ¬ n < 0), show n.natAbs = m from rfl, hexp] at hk
  change (Fl.roundRat n 1 false : JuliaLean.base.float.FV .f64).key =
    ((Fl.roundQuotient m d * d * JuliaLean.base.float.FTy.f64.fmt.den : Nat) : Int) at hk
  rw [hq, hp, Int.natCast_mul] at hk
  exact hk

open JuliaLean.Promotion (Fl) in
open JuliaLean.Proofs.base.float in
open JuliaLean.Derived.Topic4.Group9 in
set_option maxRecDepth 32768 in
private theorem sqrt_unsigned_top_key (y : JuliaLean.base.float.FV .f64)
    (b : Nat) (hb : b = 32 ∨ b = 64)
    (hf : y.isfinite = true) (hs : y.signbit = false)
    (hk : y.key = ((2 ^ (b + b) : Nat) : Int) * JuliaLean.base.float.FTy.f64.fmt.den) :
    (JuliaLean.C.jlSqrtLlvm y).key =
      ((2 ^ b : Nat) : Int) * JuliaLean.base.float.FTy.f64.fmt.den := by
  let z : JuliaLean.base.float.FV .f64 := Fl.roundRat ((2 ^ b : Nat) : Int) 1 false
  let D : Int := JuliaLean.base.float.FTy.f64.fmt.den
  have hz : z.isfinite = true ∧ z.key = ((2 ^ b : Nat) : Int) * D := by
    have h := Fl.roundRat_key (good_fty .f64) ((2 ^ b : Nat) : Int) 1 b 0 false
      (by simp only [Int.natAbs_natCast, Nat.one_mul]) (by decide) (by decide)
      (by rcases hb with rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl <;> decide)
    simp only [Nat.pow_zero, Int.natCast_one, Int.mul_one] at h
    exact h
  have h0 : 0 ≤ z.key := by
    rw [hz.2]
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hsq : z.key ^ 2 = y.key * D := by
    rw [hz.2, hk, Nat.pow_add, Int.natCast_mul]
    change ((((2 ^ b : Nat) : Int) * D) ^ 2) = (((2 ^ b : Nat) : Int) * (2 ^ b : Nat) * D) * D
    have hmul (B d : Int) : (B * d) ^ 2 = B * B * d * d := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      ac_rfl
    exact hmul _ _
  exact (Int.le_antisymm (root_sqrt_upper_bound y z hf hs hz.1 h0 (Int.le_of_eq hsq.symm))
    (root_sqrt_lower_bound y z hf hs hz.1 h0 (Int.le_of_eq hsq))).trans hz.2

open JuliaLean.Promotion (Fl) in
open JuliaLean.Proofs.base.float in
open JuliaLean.Proofs.base.float.FloatRoundDirections in
set_option maxHeartbeats 500000 in
private theorem intOfTrunc_nonnegative {t : IntTy} (r : JuliaLean.base.float.FV .f64)
    (hf : r.isfinite = true) (hn : 0 ≤ r.key) (hz : r.iszero = false)
    (hrange : t.min ≤ r.key / (JuliaLean.base.float.FTy.f64.fmt.den : Int) ∧
      r.key / (JuliaLean.base.float.FTy.f64.fmt.den : Int) ≤ t.max) :
    JuliaLean.base.float.intOfFloat t (JuliaLean.base.float.trunc_llvm r) =
      .ok (JInt.wrap t (r.key / (JuliaLean.base.float.FTy.f64.fmt.den : Int))) := by
  let D : Int := JuliaLean.base.float.FTy.f64.fmt.den
  let s := r.key / D
  have hD : 0 < D := Int.natCast_pos.mpr JuliaLean.base.float.FTy.f64.fmt.den_pos
  obtain ⟨hd, hv⟩ := Fl.toRat_key (good_fty .f64) r hf
  have hd' : (0 : Int) < r.toRat.2 := Int.natCast_pos.mpr hd
  change r.toRat.1 * D = r.key * (r.toRat.2 : Int) at hv
  have hp := Int.mul_nonneg hn (Int.le_of_lt hd')
  rw [← hv] at hp
  have hnum : 0 ≤ r.toRat.1 := by
    apply (Int.mul_le_mul_right hD).mp
    simpa only [Int.zero_mul] using hp
  have hs : r.toRat.1 / (r.toRat.2 : Int) = s := by
    have hb := scaled_floor_bounds r.toRat.1 r.key r.toRat.2 D hd' hD hv
    apply Int.le_antisymm
    · exact (Int.le_ediv_iff_mul_le hD).mpr hb.1
    · have hh := (Int.ediv_lt_iff_lt_mul hD).mpr hb.2
      omega
  have ht : r.truncVal = s := by
    unfold Fl.truncVal
    rw [Int.tdiv_eq_ediv_of_nonneg hnum, hs]
  have he := (roundToZeroLLVMCase r).2.1 hf hz
  change JuliaLean.base.float.trunc_llvm r = Fl.roundRat r.truncVal 1 r.signbit at he
  rw [he, ht, TruncProofs.intOfFloat_eq]
  obtain ⟨m, i, j, hrat, _, hsize, hbounds⟩ := Fl.toRat_cases (good_fty .f64) r hf
  have hy := floor_roundRat_key (good_fty .f64) m i j r.signbit r.signbit false hsize hbounds
  have heq : r.toRat.1 / (r.toRat.2 : Int) =
      (if r.signbit then -((m * 2 ^ i : Nat) : Int) else ((m * 2 ^ i : Nat) : Int)) /
        ((2 ^ j : Nat) : Int) := by rw [hrat]
  rw [hs] at heq
  let y : JuliaLean.base.float.FV .f64 := Fl.roundRat s 1 r.signbit
  have hres : y.isfinite = true ∧ y.key = s * D := by
    dsimp only [y]
    have hk : (Fl.roundRat s 1 r.signbit : JuliaLean.base.float.FV .f64).key = s * D := by
      conv => lhs; rw [heq]
      exact hy.2.trans (congrArg (· * D) heq.symm)
    exact ⟨by rw [heq]; exact hy.1, hk⟩
  have hyr := integral_rat y hres.1 s hres.2
  have hden := (Fl.toRat_key (good_fty .f64) y hres.1).1
  have hzi : y.isinteger = true := by simp [Fl.isinteger, hres.1, hyr, Int.mul_emod_right]
  have hyt : y.truncVal = s := by
    rw [Fl.truncVal, hyr, Int.mul_tdiv_cancel _ (Int.ne_of_gt (Int.natCast_pos.mpr hden))]
  change (if y.isinteger && decide (t.min ≤ y.truncVal ∧ y.truncVal ≤ t.max)
    then Except.ok (JInt.wrap t y.truncVal) else Except.error (JlError.inexactError t.name)) =
      Except.ok (JInt.wrap t s)
  change t.min ≤ s ∧ s ≤ t.max at hrange
  simp [hzi, hyt, hrange]

open JuliaLean.Promotion (Fl) in
open JuliaLean.Proofs.base.float in
open JuliaLean.Proofs.RemainingGaps.RationalRounding (roundRat_class) in
open JuliaLean.Derived.Topic4.Group9 (early_sqrt_zero early_sqrt_zero_repr early_sqrt_finite_positive) in
private theorem isqrtTruncatedSmall {t : IntTy} (x : JInt t)
    (hx : 0 ≤ x.val) (hsmall : x.val < 4294967296) :
    (do
      let root ← isqrtSqrtBits x
      JuliaLean.base.float.intOfFloat t (JuliaLean.base.float.trunc_llvm root)) =
      .ok (JInt.wrap t (x.val.toNat.sqrt : Int)) := by
  let k : Int := x.val.toNat.sqrt
  let f : JuliaLean.base.float.FV .f64 := Fl.roundRat x.val 1 false
  let r := JuliaLean.C.jlSqrtLlvm f
  have hrange : x.val.natAbs < 2 ^ (JuliaLean.base.float.FTy.f64.fmt.sb + 1) := by
    change x.val.natAbs < 9007199254740992
    omega
  obtain ⟨hf, hfkey⟩ := FloatRoundDirections.roundRat_smallKey (good_fty .f64) x.val false hrange
  have hfs : f.signbit = false := by
    have hc := (roundRat_class .f64 x.val 1 false (by decide)).2
    change f.signbit = (if x.val = 0 then false else decide (x.val < 0)) at hc
    simpa only [Int.not_lt.mpr hx, decide_false, ite_self] using hc
  have hk0 : 0 ≤ k := Int.natCast_nonneg _
  have hkl : k * k ≤ x.val := by
    have h := Int.ofNat_le.mpr (Nat.sqrt_le x.val.toNat)
    simpa only [Int.natCast_mul, Int.toNat_of_nonneg hx] using h
  have hku : x.val < (k + 1) * (k + 1) := by
    have h := Int.ofNat_lt.mpr (Nat.lt_succ_sqrt x.val.toNat)
    simpa only [Nat.succ_eq_add_one, Int.natCast_mul, Int.natCast_add,
      Int.natCast_one, Int.toNat_of_nonneg hx] using h
  have hkcap : k + 1 ≤ 65536 := by
    apply Classical.byContradiction
    intro h
    have hb : (65536 : Int) ≤ k := by omega
    have := Int.mul_self_le_mul_self (by decide : (0 : Int) ≤ 65536) hb
    omega
  have hkx : k ≤ x.val := by
    by_cases h : k = 0
    · omega
    · exact Int.le_trans (by
        simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left
          (show (1 : Int) ≤ k by omega) hk0) hkl
  have hkrange : t.min ≤ k ∧ k ≤ t.max :=
    ⟨Int.le_trans (by cases t <;> decide) hk0, Int.le_trans hkx x.property.2⟩
  have hrfinite : r.isfinite = true := by
    cases hz : f.iszero
    · exact (early_sqrt_finite_positive f hf hz hfs).1
    · rw [show r = f from early_sqrt_zero f hz]
      exact hf
  have hrt : r.truncVal = k := by
    obtain ⟨hl, hu⟩ := smallIntegerSqrtKeyBracket f x.val k hf hfs hk0 hkcap
      (by simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul] using hkl)
      (by simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul] using hku) hfkey
    exact truncVal_of_key_bracket r k hrfinite hk0 hl hu
  have hsqrt : isqrtSqrtBits x = .ok r := by
    change isqrtSqrtFloat64 (JuliaLean.base.float.floatOfInt .f64 x) = .ok r
    rw [floatOfInt_roundRat]
    exact isqrtSqrtFloat64_nonnegative f hf hfs
  rw [hsqrt]
  change JuliaLean.base.float.intOfFloat t (JuliaLean.base.float.trunc_llvm r) = _
  have htrunc : JuliaLean.base.float.trunc_llvm r = Fl.roundRat k 1 r.signbit := by
    cases hz : r.iszero
    · simpa only [hrt, JuliaLean.base.float.round_ToZero_llvm] using
        (FloatRoundDirections.roundToZeroLLVMCase r).2.1 hrfinite hz
    · have hzero := early_sqrt_zero_repr r hz
      have hkzero : k = 0 := by
        have hzkey := FloatRoundDirections.finite_zero_key r hz
        have hztrunc := truncVal_of_key_bracket r 0 hrfinite (by decide)
          (by rw [hzkey, Int.zero_mul]; exact Int.le_refl _)
          (by rw [hzkey, Int.zero_add, Int.one_mul]; exact
            Int.natCast_pos.mpr JuliaLean.base.float.FTy.f64.fmt.den_pos)
        exact hrt.symm.trans hztrunc
      have hfix := (FloatRoundDirections.roundToZeroLLVMCase r).1
        (Fl.isnan_of_finite hrfinite) (by simp [hz])
      change JuliaLean.base.float.trunc_llvm r = r at hfix
      rw [hfix, hkzero]
      exact hzero
  rw [htrunc, TruncProofs.intOfFloat_eq]
  have hkfit : k.natAbs < 2 ^ (JuliaLean.base.float.FTy.f64.fmt.sb + 1) := by
    change k.natAbs < 9007199254740992
    omega
  let y : JuliaLean.base.float.FV .f64 := Fl.roundRat k 1 r.signbit
  obtain ⟨hy, hykey⟩ := FloatRoundDirections.roundRat_smallKey (good_fty .f64) k r.signbit hkfit
  obtain ⟨hd, hrat⟩ := Fl.toRat_key (good_fty .f64) y hy
  have hD : (0 : Int) < JuliaLean.base.float.FTy.f64.fmt.den :=
    Int.natCast_pos.mpr JuliaLean.base.float.FTy.f64.fmt.den_pos
  have hm : y.toRat.1 = k * (y.toRat.2 : Int) := by
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hD)
    rw [hrat, hykey, Int.mul_right_comm]
  have hyint : y.isinteger = true := by
    change y.isfinite = true at hy
    simp [Fl.isinteger, hy, hm, Int.mul_emod_right]
  have hyt : y.truncVal = k := by
    rw [Fl.truncVal, hm, Int.mul_tdiv_cancel _ (by omega : (y.toRat.2 : Int) ≠ 0)]
  change (if y.isinteger && decide (t.min ≤ y.truncVal ∧ y.truncVal ≤ t.max)
    then Except.ok (JInt.wrap t y.truncVal) else Except.error (JlError.inexactError t.name)) =
      Except.ok (JInt.wrap t k)
  simp [hyint, hyt, hkrange]

private theorem isqrtNative_lift {W : Type} {t : IntTy} (x : JInt t) :
    (isqrtNative x : JuliaLean.base.io.M W (JInt t)) =
      JuliaLean.base.io.liftJl (JuliaLean.base.intfuncs.isqrtBits isqrtSqrtBits x) := by
  by_cases hw : t.bits = 64 ∨ t.bits = 128
  · simp [isqrtNative, JuliaLean.base.intfuncs.isqrtBits, hw, isqrtWideNative]
  · simp only [isqrtNative, JuliaLean.base.intfuncs.isqrtBits, hw, ↓reduceDIte, ↓reduceIte]
    funext world
    cases hs : isqrtSqrtBits x <;>
      simp [isqrtInteger, isqrtIntegerBitsOps, JuliaLean.base.intfuncs.isqrt_Integer, hs,
        JuliaLean.Proofs.base.intfuncs.Models2Group16.io_bind,
        JuliaLean.Proofs.base.intfuncs.Models2Group16.io_pure,
        JuliaLean.Proofs.base.intfuncs.Models2Group16.io_liftJl, Bind.bind, Except.bind,
        Pure.pure, Except.pure]

private theorem nativeNewtonStep {t : IntTy} (x s r : JInt t)
    (hx : 0 < x.val) (hs : 0 < s.val) (hr : 0 ≤ r.val)
    (hl : r.val * r.val ≤ x.val)
    (hu : x.val < (r.val + 1) * (r.val + 1))
    (hsum : s.val + x.val.tdiv s.val ≤ t.max)
    (hm : let m := (s.val + x.val.tdiv s.val) / 2; m = r.val ∨ m = r.val + 1)
    (hm2 : let m := (s.val + x.val.tdiv s.val) / 2; m * m ≤ t.max) :
    (do
      let q ← JuliaLean.base.int.divSame x s
      let m := JuliaLean.base.int.shr_Int (JuliaLean.base.int.add s q) (JuliaLean.base.int.lit .i64 1)
      pure (if (JuliaLean.base.int.mul m m).val > x.val
        then JuliaLean.base.int.sub m (JuliaLean.base.int.lit t 1) else m)) = Except.ok r := by
  let q := x.val.tdiv s.val
  let m := (s.val + q) / 2
  change m = r.val ∨ m = r.val + 1 at hm
  change m * m ≤ t.max at hm2
  change s.val + q ≤ t.max at hsum
  have hmin : t.min ≤ 0 := by cases t <;> decide
  have hq : 0 ≤ q ∧ q ≤ x.val := by
    dsimp only [q]
    rw [Int.tdiv_eq_ediv_of_nonneg (Int.le_of_lt hx)]
    exact ⟨Int.ediv_nonneg (Int.le_of_lt hx) (Int.le_of_lt hs),
      Int.ediv_le_self _ (Int.le_of_lt hx)⟩
  have hm0 : 0 ≤ m := by omega
  let count := JuliaLean.base.int.lit .i64 1
  let qlit := JuliaLean.base.int.lit t q
  let sum := JuliaLean.base.int.add s qlit
  let result := JuliaLean.base.int.shr_Int sum count
  have hdiv : JuliaLean.base.int.divSame x s = .ok qlit := by
    rw [JuliaLean.Proofs.base.int.divSame_eq]
    exact if_neg (by
      rintro (h | ⟨_, _, h⟩) <;> omega)
  have hqval : qlit.val = q :=
    wrapInt_of_inRange t q ⟨Int.le_trans hmin hq.1, Int.le_trans hq.2 x.property.2⟩
  have hsum : sum.val = s.val + q := by
    dsimp only [sum]
    rw [JuliaLean.base.int.add, JuliaLean.Proofs.base.int.add_int_val, hqval]
    exact wrapInt_of_inRange t _ ⟨by omega, by omega⟩
  have hresult : result.val = m := by
    have h := (JuliaLean.Proofs.base.int.shiftIntCount_proven t sum count).1
    have hc : count.val = 1 := by decide
    rw [hc, if_pos (by decide : (0 : Int) ≤ 1), hsum] at h
    exact h
  have hproduct : (JuliaLean.base.int.mul result result).val = m * m := by
    rw [JuliaLean.base.int.mul, JuliaLean.Proofs.base.int.mul_int_val, hresult]
    exact wrapInt_of_inRange t _ ⟨Int.le_trans hmin (Int.mul_nonneg hm0 hm0), hm2⟩
  rw [hdiv]
  change Except.ok (if (JuliaLean.base.int.mul result result).val > x.val
    then JuliaLean.base.int.sub result (JuliaLean.base.int.lit t 1) else result) = .ok r
  rw [hproduct]
  rcases hm with hm | hm
  · rw [hm, if_neg (Int.not_lt.mpr hl)]
    exact congrArg Except.ok (Subtype.ext (hresult.trans hm))
  · rw [hm, if_pos hu]
    apply congrArg Except.ok
    apply Subtype.ext
    rw [JuliaLean.base.int.sub, JuliaLean.Proofs.base.int.sub_int_val, hresult, hm]
    have hOne : (JuliaLean.base.int.lit t 1).val = 1 := by cases t <;> decide
    rw [hOne, Int.add_sub_cancel]
    exact wrapInt_of_inRange t _ r.property

private theorem smallNewtonStep {t : IntTy} (x s : JInt t)
    (hmax : (8589934592 : Int) ≤ t.max)
    (hx : 0 < x.val) (hsmall : x.val < 4294967296)
    (hs : 0 < s.val) (hcap : s.val + 1 ≤ 65536)
    (hl : s.val * s.val ≤ x.val)
    (hu : x.val < (s.val + 1) * (s.val + 1)) :
    (do
      let q ← JuliaLean.base.int.divSame x s
      let m := JuliaLean.base.int.shr_Int (JuliaLean.base.int.add s q) (JuliaLean.base.int.lit .i64 1)
      pure (if (JuliaLean.base.int.mul m m).val > x.val
        then JuliaLean.base.int.sub m (JuliaLean.base.int.lit t 1) else m)) = Except.ok s := by
  let q := x.val.tdiv s.val
  let m := (s.val + q) / 2
  have hq : q ≤ x.val := by
    dsimp only [q]
    rw [Int.tdiv_eq_ediv_of_nonneg (Int.le_of_lt hx)]
    exact Int.ediv_le_self _ (Int.le_of_lt hx)
  have hm : m = s.val ∨ m = s.val + 1 := by
    have hsq : (s.val + 1) * (s.val + 1) = s.val * s.val + 2 * s.val + 1 := by grind
    rw [hsq] at hu
    exact newtonStep_floor_or_succ x.val s.val s.val (Int.le_of_lt hx) hs hl (by
      rw [Int.sub_self, Int.zero_mul, Int.zero_add]
      omega)
  have hm0 : 0 ≤ m := by omega
  have hmcap : m ≤ 65536 := by omega
  have hm2 : m * m ≤ t.max :=
    Int.le_trans (Int.mul_self_le_mul_self hm0 hmcap) (by omega)
  exact nativeNewtonStep x s s hx hs (Int.le_of_lt hs) hl hu (by omega) hm hm2

/-- The remaining numerical obligation is for the installed floating estimate. -/
theorem isqrtNativeFloor_of_sqrtLaw
    (h : JuliaLean.Proofs.base.intfuncs.SqrtLaw @isqrtSqrtBits) :
    JuliaLean.Proofs.base.intfuncs.Models2Group16.IsqrtNativeFloor := by
  intro W t x world
  rw [isqrtNative_lift]
  have hs := JuliaLean.Proofs.base.intfuncs.isqrtFloor_proven.1 @isqrtSqrtBits h t x
  by_cases hn : x.val < 0
  · rw [if_pos hn] at hs ⊢
    cases he : JuliaLean.base.intfuncs.isqrtBits isqrtSqrtBits x with
    | ok r => simp [he, JuliaLean.Proofs.base.intfuncs.domainError] at hs
    | error e =>
      cases e <;> simp_all [JuliaLean.Proofs.base.intfuncs.domainError,
        JuliaLean.Proofs.base.intfuncs.Models2Group16.io_liftJl]
  · rw [if_neg hn] at hs ⊢
    obtain ⟨r, hr, hpos, hlo, hhi⟩ := hs
    refine ⟨r, ?_, hpos, hlo, hhi⟩
    rw [hr]
    rfl

set_option maxRecDepth 32768 in
private theorem isqrtNative_small {W : Type} {t : IntTy} (x : JInt t) (world : W)
    (hx : 0 ≤ x.val) (hsmall : x.val < 4294967296) :
    ∃ r, isqrtNative x world = some (.ok (r, world)) ∧ 0 ≤ r.val ∧
      r.val * r.val ≤ x.val ∧ x.val < (r.val + 1) * (r.val + 1) := by
  let k : Int := x.val.toNat.sqrt
  let r := JInt.wrap t k
  have hk : 0 ≤ k := Int.natCast_nonneg _
  have hlo : k * k ≤ x.val := by
    have h := Int.ofNat_le.mpr (Nat.sqrt_le x.val.toNat)
    simpa only [Int.natCast_mul, Int.toNat_of_nonneg hx] using h
  have hhi : x.val < (k + 1) * (k + 1) := by
    have h := Int.ofNat_lt.mpr (Nat.lt_succ_sqrt x.val.toNat)
    simpa only [Nat.succ_eq_add_one, Int.natCast_add, Int.natCast_one,
      Int.natCast_mul, Int.toNat_of_nonneg hx] using h
  have hkx : k ≤ x.val := by
    by_cases h : k = 0
    · omega
    · exact Int.le_trans (by
        simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left
          (show (1 : Int) ≤ k by omega) hk) hlo
  have hval : r.val = k := wrapInt_of_inRange t k
    ⟨Int.le_trans (by cases t <;> decide) hk, Int.le_trans hkx x.property.2⟩
  have hstart := isqrtTruncatedSmall x hx hsmall
  refine ⟨r, ?_, by rwa [hval], by rwa [hval], by rwa [hval]⟩
  rw [isqrtNative_lift]
  have hrun : JuliaLean.base.intfuncs.isqrtBits isqrtSqrtBits x = .ok r := by
    by_cases hw : t.bits = 64 ∨ t.bits = 128
    · rw [JuliaLean.base.intfuncs.isqrtBits, if_pos hw]
      unfold JuliaLean.base.intfuncs.isqrt_Wide
      by_cases hz : x.val = 0
      · rw [if_pos hz]
        exact congrArg Except.ok (Subtype.ext (by rw [hval]; omega))
      · rw [if_neg hz]
        have hwide : (8589934592 : Int) ≤ t.max := by
          cases t <;> first | decide | (exfalso; revert hw; decide)
        have hkcap : k + 1 ≤ 65536 := by
          apply Classical.byContradiction
          intro h
          have hle : (65536 : Int) ≤ k := by omega
          have := Int.mul_self_le_mul_self (by decide : (0 : Int) ≤ 65536) hle
          omega
        have hs : 0 < r.val := by
          rw [hval]
          by_cases h : k = 0
          · rw [h] at hhi
            omega
          · omega
        have hcap' : r.val + 1 ≤ 65536 := (congrArg (· + 1) hval).symm ▸ hkcap
        have hlo' : r.val * r.val ≤ x.val := by rw [hval]; exact hlo
        have hhi' : x.val < (r.val + 1) * (r.val + 1) := by rw [hval]; exact hhi
        have hpos : 0 < x.val := by omega
        have hstep := smallNewtonStep x r hwide hpos hsmall hs hcap' hlo' hhi'
        cases hr : isqrtSqrtBits x with
        | error e => simp [hr, Bind.bind, Except.bind] at hstart
        | ok root =>
          simp only [hr, Bind.bind, Except.bind] at hstart
          simp only [hr, Bind.bind, Except.bind, Pure.pure, Except.pure, hstart]
          exact hstep
    · rw [JuliaLean.base.intfuncs.isqrtBits, if_neg hw]
      unfold JuliaLean.base.intfuncs.isqrt_Integer
      cases hr : isqrtSqrtBits x <;>
        simpa [hr, Bind.bind, Except.bind, Pure.pure, Except.pure] using hstart
  rw [hrun]
  rfl

private theorem newton_boundary_product (n s k cap M : Int)
    (hn : 0 ≤ n) (hs : 0 < s) (hk : 0 ≤ k)
    (hl : k * k ≤ n) (hnMax : n ≤ M)
    (hc : 0 ≤ cap) (hcMax : cap * cap ≤ M)
    (hcNext : M < (cap + 1) * (cap + 1))
    (hm : let m := (s + n.tdiv s) / 2; m = k ∨ m = k + 1)
    (hboundary : k = cap →
      (cap + 1) * (cap + 1) - n ≤ (s - (cap + 1)) * (s - (cap + 1)) → False) :
    let m := (s + n.tdiv s) / 2; m * m ≤ M := by
  let m := (s + n.tdiv s) / 2
  have hkcap : k ≤ cap := by
    by_cases h : k ≤ cap
    · exact h
    · have hh := Int.mul_self_le_mul_self (show 0 ≤ cap + 1 by omega)
        (show cap + 1 ≤ k by omega)
      omega
  change m * m ≤ M
  change m = k ∨ m = k + 1 at hm
  rcases hm with h | h
  · rw [h]
    exact Int.le_trans hl hnMax
  · rw [h]
    by_cases he : k = cap
    · have hp := newtonStep_overshoot_error n s k hn hs h
      rw [he] at hp
      exact False.elim (hboundary he hp)
    · exact Int.le_trans (Int.mul_self_le_mul_self (by omega) (by omega)) hcMax

private theorem newton_wide_product {t : IntTy} (n s k : Int)
    (hw : t.bits = 64 ∨ t.bits = 128) (hn : 0 ≤ n) (hs : 0 < s) (hk : 0 ≤ k)
    (hl : k * k ≤ n) (hmax : n ≤ t.max)
    (hclose : (281474976710656 : Int) * ((s - k).natAbs : Int) ≤ k + 562949953421312)
    (hm : let m := (s + n.tdiv s) / 2; m = k ∨ m = k + 1)
    (hu64 : t = .u64 → 18446744073709551616 - 9 ≤ n → s = 4294967296)
    (hu128 : t = .u128 → 340282366920938463463374607431768211456 - 4295360521 ≤ n →
      s = 18446744073709551616) :
    let m := (s + n.tdiv s) / 2; m * m ≤ t.max := by
  cases t <;> try (exfalso; revert hw; decide)
  · apply newton_boundary_product n s k 3037000499 _ hn hs hk hl hmax
      (by decide) (by decide) (by decide) hm
    intro he hg
    have hd : ((s - k).natAbs : Int) ≤ 2 := by omega
    have hb := seedGap_sq_bound s k 2 (by decide) hd
    rw [he] at hb
    change n ≤ 9223372036854775807 at hmax
    omega
  · apply newton_boundary_product n s k 13043817825332782212 _ hn hs hk hl hmax
      (by decide) (by decide) (by decide) hm
    intro he hg
    have hd : ((s - k).natAbs : Int) ≤ 65538 := by omega
    have hb := seedGap_sq_bound s k 65538 (by decide) hd
    rw [he] at hb
    change n ≤ 170141183460469231731687303715884105727 at hmax
    omega
  · apply newton_boundary_product n s k 4294967295 _ hn hs hk hl hmax
      (by decide) (by decide) (by decide) hm
    intro he hg
    have hd : ((s - k).natAbs : Int) ≤ 2 := by omega
    have hb := seedGap_sq_bound s k 2 (by decide) hd
    rw [he] at hb
    change n ≤ 18446744073709551615 at hmax
    have ht := hu64 rfl (by omega)
    rw [ht] at hg
    omega
  · apply newton_boundary_product n s k 18446744073709551615 _ hn hs hk hl hmax
      (by decide) (by decide) (by decide) hm
    intro he hg
    have hd : ((s - k).natAbs : Int) ≤ 65538 := by omega
    have hb := seedGap_sq_bound s k 65538 (by decide) hd
    rw [he] at hb
    change n ≤ 340282366920938463463374607431768211455 at hmax
    have ht := hu128 rfl (by omega)
    rw [ht] at hg
    omega

private theorem newton_close_seed_bounds (n s k : Int) (hk : 65535 ≤ k)
    (hcap : k ≤ 18446744073709551616) (hl : k * k ≤ n)
    (hu : n < (k + 1) * (k + 1))
    (hclose : (281474976710656 : Int) * ((s - k).natAbs : Int) ≤ k + 562949953421312) :
    0 < s ∧ s ≤ 2 * k ∧ s + n.tdiv s ≤ n := by
  let d : Int := (s - k).natAbs
  change (281474976710656 : Int) * d ≤ k + 562949953421312 at hclose
  have hp : s - k ≤ d := Int.le_natAbs
  have hm := Int.le_natAbs (a := -(s - k))
  rw [Int.natAbs_neg, Int.neg_sub] at hm
  have hn : 2 * (k + 1) + 1 ≤ n := by
    have h := Int.mul_le_mul_of_nonneg_right (show (3 : Int) ≤ k by omega)
      (show 0 ≤ k by omega)
    omega
  have h := newtonStep_wide_close_seed n s k hk hcap hl hu hclose
  exact ⟨by omega, by omega, by omega⟩

open JuliaLean.Promotion (Fl) in
open JuliaLean.Proofs.base.float in
open JuliaLean.Proofs.RemainingGaps.RationalRounding (roundRat_class) in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 400000 in
private theorem isqrtNative_wide_floor {W : Type} {t : IntTy}
    (root x : JInt t) (world : W)
    (hw : t.bits = 64 ∨ t.bits = 128) (hk : 65536 ≤ root.val)
    (hl : root.val * root.val ≤ x.val) (hu : x.val < (root.val + 1) * (root.val + 1)) :
    isqrtNative x world = some (.ok (root, world)) := by
  let k := root.val
  let n := x.val
  let D : Int := JuliaLean.base.float.FTy.f64.fmt.den
  let y := JuliaLean.base.float.floatOfInt .f64 x
  let r := JuliaLean.C.jlSqrtLlvm y
  let s := r.key / D
  change k * k ≤ n at hl
  change n < (k + 1) * (k + 1) at hu
  change 65536 ≤ k at hk
  have hmax : n < 340282366920938463463374607431768211456 := by
    have h : t.max < (340282366920938463463374607431768211456 : Int) := by cases t <;> decide
    exact Int.lt_of_le_of_lt x.property.2 h
  have hcap : k ≤ 18446744073709551616 := by
    by_cases he : k ≤ 18446744073709551616
    · exact he
    · have hh := Int.mul_self_le_mul_self
        (show (0 : Int) ≤ 18446744073709551616 by decide)
        (show (18446744073709551616 : Int) ≤ k by omega)
      omega
  have hn : 2 ≤ n := by
    have hh := Int.mul_self_le_mul_self (show (0 : Int) ≤ 65536 by decide) hk
    omega
  have hD : 0 < D := Int.natCast_pos.mpr JuliaLean.base.float.FTy.f64.fmt.den_pos
  have hmin : t.min ≤ 0 := by cases t <;> decide
  obtain ⟨hy, hinput⟩ := sqrtInput_native_relative_error x (by omega)
  have hinput' : 9007199254740992 * ((y.key - n * D).natAbs : Int) ≤ n * D := by
    have hh := Int.ofNat_le.mpr hinput
    rw [Int.natCast_mul, Int.natCast_mul, Int.ofNat_natAbs_of_nonneg (show 0 ≤ n by omega)] at hh
    exact hh
  have hnormal := positive_seed_input n D y.key hD hn hinput'
  have hsign : y.signbit = false := by
    dsimp only [y]
    rw [floatOfInt_roundRat]
    have c := (roundRat_class .f64 x.val 1 false (by decide)).2
    change (Fl.roundRat x.val 1 false : JuliaLean.base.float.FV .f64).signbit =
      (if x.val = 0 then false else decide (x.val < 0)) at c
    simpa only [show ¬ x.val < 0 by omega, decide_false, ite_self] using c
  obtain ⟨hr, hrs, hroot⟩ := sqrt64_normal_relative_error y hy hsign hnormal
  have hr0 : 0 ≤ r.key := by
    change r.signbit = false at hrs
    simp only [Fl.key, hrs, Bool.false_eq_true, ite_false]
    exact Int.natCast_nonneg _
  have hwindow := rounded_square_seed_window n k D y.key r.key hD (by omega) hr0 hl hu hinput' hroot
  have hnStep := newtonStep_wide_close_seed n s k (by omega) hcap hl hu hwindow
  obtain ⟨hs, hsmax, hsum⟩ := newton_close_seed_bounds n s k (by omega) hcap hl hu hwindow
  have htwice : 2 * k ≤ n := Int.le_trans (Int.mul_le_mul_of_nonneg_right
    (by omega : (2 : Int) ≤ k) (by omega : 0 ≤ k)) hl
  have hrange : t.min ≤ s ∧ s ≤ t.max := ⟨by omega, Int.le_trans hsmax (Int.le_trans htwice x.property.2)⟩
  have hrz : r.iszero = false := by
    apply Bool.eq_false_iff.mpr
    intro hz
    have h := FloatRoundDirections.finite_zero_key r hz
    have hz' : s = 0 := by dsimp only [s]; rw [h, Int.zero_ediv]
    omega
  let seed := JInt.wrap t s
  have hseed : seed.val = s := wrapInt_of_inRange t s hrange
  have hconvert := intOfTrunc_nonnegative (t := t) r hr hr0 hrz hrange
  have hsqrt : isqrtSqrtBits x = .ok r := by
    change isqrtSqrtFloat64 y = .ok r
    exact isqrtSqrtFloat64_nonnegative y hy hsign
  have htop64 (ht : t = .u64) (hnTop : 18446744073709551616 - 9 ≤ n) :
      s = 4294967296 := by
    have hbound : n ≤ t.max := x.property.2
    have hmax64 : t.max = 18446744073709551615 := congrArg IntTy.max ht
    have hnMax : n < 18446744073709551616 :=
      Int.lt_of_le_of_lt (hmax64 ▸ hbound) (by decide)
    have hyTop : y.key = ((2 ^ (32 + 32) : Nat) : Int) * JuliaLean.base.float.FTy.f64.fmt.den := by
      dsimp only [y]
      rw [floatOfInt_roundRat]
      exact roundRat_unsigned_top n 64 (.inl rfl) (.inr ⟨rfl, hnTop⟩) hnMax (fun _ => hnTop)
    have hrTop := sqrt_unsigned_top_key y 32 (.inl rfl) hy hsign hyTop
    have hrKey : r.key = 4294967296 * D := hrTop
    exact (congrArg (· / D) hrKey).trans (Int.mul_ediv_cancel _ (Int.ne_of_gt hD))
  have htop128 (ht : t = .u128)
      (hnTop : 340282366920938463463374607431768211456 - 4295360521 ≤ n) :
      s = 18446744073709551616 := by
    have hyTop : y.key = ((2 ^ (64 + 64) : Nat) : Int) * JuliaLean.base.float.FTy.f64.fmt.den := by
      dsimp only [y]
      rw [floatOfInt_roundRat]
      exact roundRat_unsigned_top n 128 (.inr rfl) (.inl hnTop) hmax (by intro h; contradiction)
    have hrTop := sqrt_unsigned_top_key y 64 (.inr rfl) hy hsign hyTop
    have hrKey : r.key = 18446744073709551616 * D := hrTop
    exact (congrArg (· / D) hrKey).trans (Int.mul_ediv_cancel _ (Int.ne_of_gt hD))
  have hprod := newton_wide_product n s k hw (by omega) hs (by omega)
    hl x.property.2 hwindow hnStep htop64 htop128
  have hstep := nativeNewtonStep x seed root (by omega) (by rw [hseed]; exact hs)
    (by omega) hl hu (by rw [hseed]; exact Int.le_trans hsum x.property.2)
    (by dsimp only; rw [hseed]; exact hnStep)
    (by dsimp only; rw [hseed]; exact hprod)
  rw [isqrtNative_lift, JuliaLean.base.intfuncs.isqrtBits, if_pos hw]
  unfold JuliaLean.base.intfuncs.isqrt_Wide
  rw [if_neg (show x.val ≠ 0 by omega), hsqrt]
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hconvert] at hstep ⊢
  change JuliaLean.base.io.liftJl _ world = _
  rw [hstep]
  rfl

private theorem isqrtNative_nonnegative {W : Type} {t : IntTy} (x : JInt t) (world : W)
    (hx : 0 ≤ x.val) :
    ∃ r, isqrtNative x world = some (.ok (r, world)) ∧ 0 ≤ r.val ∧
      r.val * r.val ≤ x.val ∧ x.val < (r.val + 1) * (r.val + 1) := by
  by_cases hsmall : x.val < 4294967296
  · exact isqrtNative_small x world hx hsmall
  · let k : Int := x.val.toNat.sqrt
    have hk : 0 ≤ k := Int.natCast_nonneg _
    have hl : k * k ≤ x.val := by
      have h := Int.ofNat_le.mpr (Nat.sqrt_le x.val.toNat)
      simpa only [Int.natCast_mul, Int.toNat_of_nonneg hx] using h
    have hu : x.val < (k + 1) * (k + 1) := by
      have h := Int.ofNat_lt.mpr (Nat.lt_succ_sqrt x.val.toNat)
      simpa only [Nat.succ_eq_add_one, Int.natCast_add, Int.natCast_one,
        Int.natCast_mul, Int.toNat_of_nonneg hx] using h
    have hlarge : 65536 ≤ k := by
      by_cases h : k < 65536
      · have hb := Int.mul_self_le_mul_self (by omega : 0 ≤ k + 1)
          (by omega : k + 1 ≤ 65536)
        omega
      · omega
    have hkk := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ k by omega) hk
    rw [Int.one_mul] at hkk
    have hkx : k ≤ x.val := Int.le_trans hkk hl
    let r := JInt.wrap t k
    have hval : r.val = k := wrapInt_of_inRange t k
      ⟨Int.le_trans (by cases t <;> decide) hk, Int.le_trans hkx x.property.2⟩
    have hw : t.bits = 64 ∨ t.bits = 128 := by
      have hm := x.property.2
      cases t <;> first | decide | (exfalso; simp only [IntTy.max, IntTy.signed, IntTy.bits] at hm; omega)
    have hs := isqrtNative_wide_floor r x world hw (by rwa [hval])
      (by rwa [hval]) (by rwa [hval])
    exact ⟨r, hs, by rwa [hval], by rwa [hval], by rwa [hval]⟩

open JuliaLean.Promotion (Fl) in
open JuliaLean.Proofs.base.float (floatOfInt_roundRat) in
open JuliaLean.Proofs.RemainingGaps.RationalRounding (roundRat_negative_sign) in
open Rounding.SandwichPart2 in
theorem isqrtNativeFloor_proven :
    JuliaLean.Proofs.base.intfuncs.Models2Group16.IsqrtNativeFloor := by
  intro W t x world
  by_cases hx : x.val < 0
  · rw [if_pos hx]
    let f : JuliaLean.base.float.FV .f64 := Fl.roundRat x.val 1 false
    obtain ⟨hn, hs⟩ := roundRat_negative_sign .f64 x.val 1 false hx (by decide)
    change f.isnan = false at hn
    change f.signbit = true at hs
    have habs : x.val.natAbs < 2 ^ 128 := by
      have h := x.property
      cases t <;> simp only [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at h <;> omega
    obtain ⟨hf, herr⟩ := sqrtInput_roundRat_relative_error_of_ne_zero x.val (by omega) habs
    change f.isfinite = true at hf
    change 2 ^ 53 * (f.toRat.1 - x.val * f.toRat.2).natAbs ≤ x.val.natAbs * f.toRat.2 at herr
    have hz : f.iszero = false := by
      by_cases h : f.iszero = true
      · exfalso
        obtain ⟨hd, hk⟩ := Fl.toRat_key (sw_good .f64) f hf
        erw [JuliaLean.Proofs.base.float.FloatRoundDirections.finite_zero_key f h, Int.zero_mul] at hk
        have hk0 := Int.eq_of_mul_eq_mul_right
          (Int.ne_of_gt (Int.natCast_pos.mpr JuliaLean.Promotion.FTy.f64.fmt.den_pos))
          (hk.trans (Int.zero_mul _).symm)
        let d := f.toRat.2
        have he : (f.toRat.1 - x.val * (d : Int)).natAbs = x.val.natAbs * d := by
          calc
            _ = (0 - x.val * (d : Int)).natAbs :=
              congrArg (fun z : Int => (z - x.val * (d : Int)).natAbs) hk0
            _ = _ := by simp only [Int.zero_sub, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
        have hm : 9007199254740992 * (x.val.natAbs * d) ≤ x.val.natAbs * d :=
          calc
            _ = 9007199254740992 * (f.toRat.1 - x.val * (d : Int)).natAbs :=
              congrArg (9007199254740992 * ·) he.symm
            _ ≤ _ := herr
        have hp : 0 < x.val.natAbs * d := Nat.mul_pos (by omega) hd
        omega
      · exact Bool.eq_false_iff.mpr h
    let F := Fl.toF64 f
    have hback : Fl.ofF64 F = f := sw_ofF64_toF64 f
    have hFn := (sw_ofF64_isnan F).symm.trans ((congrArg Fl.isnan hback).trans hn)
    have hFs := (sw_ofF64_signbit F).symm.trans ((congrArg Fl.signbit hback).trans hs)
    have hFz := (sw_ofF64_iszero F).symm.trans ((congrArg Fl.iszero hback).trans hz)
    have hlt : Float.F64.lt F (Float.F64.zero false) = true := by
      simp only [Float.F64.lt, hFn, hFs, hFz,
        show Float.F64.isnan (Float.F64.zero false) = false by decide,
        show Float.F64.signbit (Float.F64.zero false) = false by decide] <;> rfl
    have hcall : isqrtSqrtBits x = .error (.domainError "sqrt") := by
      change isqrtSqrtFloat64 (JuliaLean.base.float.floatOfInt .f64 x) = _
      rw [floatOfInt_roundRat]
      change (Float.F64.sqrt F >>= _) = _
      rw [Float.F64.sqrt, if_pos (show Float.F64.lt F (Float.F64.zero false) = true from hlt)]
      rfl
    refine ⟨"sqrt", ?_⟩
    rw [isqrtNative_lift]
    by_cases hw : t.bits = 64 ∨ t.bits = 128
    · rw [JuliaLean.base.intfuncs.isqrtBits, if_pos hw]
      unfold JuliaLean.base.intfuncs.isqrt_Wide
      rw [if_neg (show x.val ≠ 0 by omega), hcall]
      rfl
    · rw [JuliaLean.base.intfuncs.isqrtBits, if_neg hw]
      unfold JuliaLean.base.intfuncs.isqrt_Integer
      rw [hcall]
      rfl
  · rw [if_neg hx]
    exact isqrtNative_nonnegative x world (by omega)

theorem IsqrtMonotone_proven : IsqrtMonotone := by
  intro W t x y r s world hx0 hxy hxr hys
  obtain ⟨r', hr, hr0, hrl, _⟩ := isqrtNative_nonnegative x world hx0
  obtain ⟨s', hs, hs0, _, hsu⟩ := isqrtNative_nonnegative y world (Int.le_trans hx0 hxy)
  rw [hxr] at hr
  rw [hys] at hs
  cases hr
  cases hs
  exact squareInterval_order x.val y.val r.val s.val hr0 hs0 hrl hsu hxy

def IsqrtMonotoneReasonable : Prop :=
  ∀ (W : Type) (t : IntTy) (x y r s : JInt t) (world : W),
    Reasonable.ReasonableJInt x → Reasonable.ReasonableJInt y →
    0 ≤ x.val → x.val ≤ y.val →
    isqrtNative x world = some (.ok (r, world)) →
    isqrtNative y world = some (.ok (s, world)) → r.val ≤ s.val

theorem IsqrtMonotoneReasonable_weaken : IsqrtMonotone → IsqrtMonotoneReasonable := by
  intro h W t x y r s world _ _
  exact h W t x y r s world

def IsqrtPerfectSquareReasonable : Prop :=
  ∀ (W : Type) (t : IntTy) (root square : JInt t) (world : W),
    Reasonable.ReasonableJInt square →
    0 ≤ root.val → square.val = root.val * root.val →
    isqrtNative square world = some (.ok (root, world))

theorem IsqrtPerfectSquareReasonable_weaken :
    IsqrtPerfectSquare → IsqrtPerfectSquareReasonable := by
  intro h W t root square world _
  exact h W t root square world

theorem IsqrtMonotoneReasonable_proven : IsqrtMonotoneReasonable := by
  intro W t x y r s world hx hy hx0 hxy hxr hys
  change x.val.natAbs ≤ 2 ^ 31 at hx
  change y.val.natAbs ≤ 2 ^ 31 at hy
  obtain ⟨r', hr, hr0, hrl, _⟩ := isqrtNative_small x world hx0 (by omega)
  obtain ⟨s', hs, hs0, _, hsu⟩ := isqrtNative_small y world (by omega) (by omega)
  rw [hxr] at hr
  rw [hys] at hs
  cases hr
  cases hs
  exact squareInterval_order x.val y.val r.val s.val hr0 hs0 hrl hsu hxy

theorem IsqrtPerfectSquare_proven : IsqrtPerfectSquare := by
  intro W t root square world hroot hsquare
  have hs0 : 0 ≤ square.val := hsquare ▸ Int.mul_nonneg hroot hroot
  obtain ⟨r, hr, hr0, hrl, hru⟩ := isqrtNative_nonnegative square world hs0
  have hstrict : root.val * root.val < (root.val + 1) * (root.val + 1) :=
    Int.mul_self_lt_mul_self hroot (by omega)
  have hle := squareInterval_order square.val square.val r.val root.val hr0 hroot
    hrl (by simpa only [hsquare] using hstrict) (Int.le_refl _)
  have hge := squareInterval_order square.val square.val root.val r.val hroot hr0
    (by rw [hsquare]; exact Int.le_refl _) hru (Int.le_refl _)
  rw [Subtype.ext (Int.le_antisymm hle hge)] at hr
  exact hr

theorem IsqrtPerfectSquareReasonable_proven : IsqrtPerfectSquareReasonable :=
  IsqrtPerfectSquareReasonable_weaken IsqrtPerfectSquare_proven

def squareRootEntries : List Entry := [
  { id := "roundints-isqrt-monotone", juliaFile := "base/intfuncs.jl",
    juliaFns := ["isqrt"], statement := "Successful concrete native isqrt calls are monotone on nonnegative inputs at every width.",
    source := "base/intfuncs.jl:1284-1302 floor-square-root contract", status := .proven,
    prop := ``IsqrtMonotone, thm := some ``IsqrtMonotone_proven,
    rprop := some ``IsqrtMonotoneReasonable,
    rweaken := some ``IsqrtMonotoneReasonable_weaken,
    rstatus := .proven, rthm := some ``IsqrtMonotoneReasonable_proven,
    notes := "The native integer Newton step returns the floor square root, including at the unsigned upper endpoints." },
  { id := "roundints-isqrt-perfect-square", juliaFile := "base/intfuncs.jl",
    juliaFns := ["isqrt"], statement := "Every representable mathematical square of a nonnegative native integer is recovered exactly with unchanged world.",
    source := "base/intfuncs.jl:1284-1302 floor-square-root contract", status := .proven,
    prop := ``IsqrtPerfectSquare, thm := some ``IsqrtPerfectSquare_proven,
    rprop := some ``IsqrtPerfectSquareReasonable,
    rweaken := some ``IsqrtPerfectSquareReasonable_weaken,
    rstatus := .proven, rthm := some ``IsqrtPerfectSquareReasonable_proven,
    notes := "The relative error of the binary64 seed is small enough that the native integer Newton step returns the exact root of a representable square." }
]

end JuliaLean.Proofs.Search.roundints
