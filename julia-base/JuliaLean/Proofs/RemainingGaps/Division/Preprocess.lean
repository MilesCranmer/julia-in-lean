import JuliaLean.Proofs.RemainingGaps.Division.BinaryZeros
import JuliaLean.Proofs.RemainingGaps.Division.Remainder

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.base.float

namespace RemainderLoop

/-- The source's leading/trailing-zero preprocessing establishes precisely the
safe-shift conditions needed by its modular remainder loop. -/
theorem source_divisor_preprocessing {t : IntTy} (ht : t.signed = false)
    (m : JInt t) (hm : 0 < m.val.toNat)
    (hlead : 0 < t.bits - m.val.toNat.log2 - 1) :
    let tz := JuliaLean.base.int.cttz_int m
    let sides := JuliaLean.base.int.add (JuliaLean.base.int.ctlz_int m) tz
    let d := JuliaLean.base.int.shr_BitUnsigned_BitUnsigned m tz
    0 < d.val.toNat ∧ 0 < sides.val.toNat ∧ sides.val.toNat < t.bits ∧
      (d.val.toNat - 1) * 2 ^ sides.val.toNat < 2 ^ t.bits ∧
      m.val.toNat = d.val.toNat * 2 ^ tz.val.toNat := by
  have hp := stripped_divisor_bounds t.bits m.val.toNat hm (unsigned_bounds ht m).2 hlead
  have htz := unsigned_cttz_toNat ht m hm
  have hlz := unsigned_ctlz_toNat ht m hm
  have htzwidth : (JuliaLean.base.int.cttz_int m).val.toNat < t.bits := by
    rw [htz]
    exact (firstOne_properties t.bits m.val.toNat hm (unsigned_bounds ht m).2).1
  have hsfit : (JuliaLean.base.int.ctlz_int m).val.toNat +
      (JuliaLean.base.int.cttz_int m).val.toNat < 2 ^ t.bits := by
    rw [hlz, htz]
    exact Nat.lt_trans hp.2.2.1 Nat.lt_two_pow_self
  have hs := unsigned_add_toNat ht (JuliaLean.base.int.ctlz_int m)
    (JuliaLean.base.int.cttz_int m) hsfit
  have hd := unsigned_shr_toNat ht ht m (JuliaLean.base.int.cttz_int m) htzwidth
  simpa only [hs, hd, hlz, htz] using hp

/-- The source spells `min(x,y)` using unsigned comparison and `ifelse`. -/
theorem source_min_toNat {t : IntTy} (ht : t.signed = false) (x y : JInt t) :
    (JuliaLean.base.int.ifelse (JuliaLean.base.int.lt_BitUnsigned y x) y x).val.toNat =
      min x.val.toNat y.val.toNat := by
  by_cases h : y.val.toNat < x.val.toNat
  · simp only [JuliaLean.base.int.ifelse, unsigned_lt ht, h, decide_true, ite_true,
      Nat.min_eq_right (Nat.le_of_lt h)]
  · simp only [JuliaLean.base.int.ifelse, unsigned_lt ht, h, decide_false,
      Bool.false_eq_true, ite_false, Nat.min_eq_left (by omega : x.val.toNat ≤ y.val.toNat)]

/-- If exponent bits remain after the source's right shift, all trailing zeros
were removed from the divisor. -/
theorem source_min_eq_right_of_remaining {t : IntTy} (ht : t.signed = false)
    (e tz : JInt t)
    (hremaining : 0 < (JuliaLean.base.int.sub e
      (JuliaLean.base.int.ifelse (JuliaLean.base.int.lt_BitUnsigned tz e) tz e)).val.toNat) :
    JuliaLean.base.int.ifelse (JuliaLean.base.int.lt_BitUnsigned tz e) tz e = tz := by
  have hm := source_min_toNat ht e tz
  have hs := unsigned_sub_toNat ht e
    (JuliaLean.base.int.ifelse (JuliaLean.base.int.lt_BitUnsigned tz e) tz e)
    (by rw [hm]; exact Nat.min_le_left _ _)
  have hlt : tz.val.toNat < e.val.toNat := by rw [hs, hm] at hremaining; omega
  simp only [JuliaLean.base.int.ifelse, unsigned_lt ht, hlt, decide_true, ite_true]

/-- The source preprocessing remains safe with its actual truncated right-shift
choice whenever the subsequent remainder loop has a positive exponent to process. -/
theorem source_truncated_preprocessing {t : IntTy} (ht : t.signed = false)
    (e m : JInt t) (hm : 0 < m.val.toNat)
    (hlead : 0 < t.bits - m.val.toNat.log2 - 1)
    (hremaining : 0 < (JuliaLean.base.int.sub e
      (JuliaLean.base.int.ifelse
        (JuliaLean.base.int.lt_BitUnsigned (JuliaLean.base.int.cttz_int m) e)
        (JuliaLean.base.int.cttz_int m) e)).val.toNat) :
    let tz := JuliaLean.base.int.cttz_int m
    let sides := JuliaLean.base.int.add (JuliaLean.base.int.ctlz_int m) tz
    let shift := JuliaLean.base.int.ifelse (JuliaLean.base.int.lt_BitUnsigned tz e) tz e
    let d := JuliaLean.base.int.shr_BitUnsigned_BitUnsigned m shift
    0 < d.val.toNat ∧ 0 < sides.val.toNat ∧ sides.val.toNat < t.bits ∧
      (d.val.toNat - 1) * 2 ^ sides.val.toNat < 2 ^ t.bits ∧
      m.val.toNat = d.val.toNat * 2 ^ shift.val.toNat := by
  dsimp only
  rw [source_min_eq_right_of_remaining ht e (JuliaLean.base.int.cttz_int m) hremaining]
  exact source_divisor_preprocessing ht m hm hlead

end RemainderLoop
end JuliaLean.Proofs.RemainingGaps
