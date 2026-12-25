import JuliaLean.Proofs.base.intfuncs

namespace JuliaLean.Proofs.base.intfuncs.holdRestated

open JuliaLean JuliaLean.base.intfuncs
open JuliaLean.Derived.Topic4.Group12

theorem decimalPowMonotone {j k : Nat} (h : j ≤ k) : (10 : Int) ^ j ≤ 10 ^ k := by
  exact_mod_cast Nat.pow_le_pow_right (show 0 < (10 : Nat) by decide) h

open FormatWork HexFormatWork in
theorem append_decimal_pair (r : Nat) (hr : r < 100) :
    ∃ v, decimalPair r = .ok v ∧ v % 256 = asciiDigit false (r / 10) ∧
      v / 256 % 256 = asciiDigit false (r % 10) := by
  have h : ∀ j : Fin 100,
      decimalPair j.val = .ok (48 + j.val / 10 + 256 * (48 + j.val % 10)) ∧
      (48 + j.val / 10 + 256 * (48 + j.val % 10)) % 256 = asciiDigit false (j.val / 10) ∧
      (48 + j.val / 10 + 256 * (48 + j.val % 10)) / 256 % 256 = asciiDigit false (j.val % 10) := by decide
  exact ⟨_, h ⟨r, hr⟩⟩

theorem unsignedDivrem_eq {t : IntTy} (x : JInt t) (d : Nat)
    (hd : 0 < d) (hu : t.signed = false) :
    ∃ q : JInt t, unsignedDivrem x d = .ok (q, (x.val % (d : Int)).toNat) ∧
      q.val = x.val / (d : Int) := by
  have hx := JuliaLean.Proofs.base.int.nonneg_of_unsigned hu x
  have hl : t.min = 0 := by simp [IntTy.min, hu]
  have hdiv : 0 ≤ x.val / (d : Int) := Int.ediv_nonneg hx (by omega)
  have hle : x.val / (d : Int) ≤ x.val := Int.ediv_le_self _ hx
  have hfit : fits t (x.val / (d : Int)) := by exact ⟨by omega, Int.le_trans hle x.property.2⟩
  refine ⟨JuliaLean.base.int.lit t (x.val / (d : Int)), ?_,
    JuliaLean.Proofs.base.int.lit_of_fits hfit⟩
  simp [unsignedDivrem, show d ≠ 0 by omega, Int.tdiv_eq_ediv_of_nonneg hx,
    Int.tmod_eq_emod_of_nonneg hx, Pure.pure, Except.pure]

open FormatWork HexFormatWork in
theorem written_decimal_pair (k : Nat) (n : Int)
    (r : Nat) (hr : r = (n % 100).toNat) :
    writtenDigits 10 false (k + 2) n =
      writtenDigits 10 false k (n / 100) ++
        [asciiDigit false (r / 10), asciiDigit false (r % 10)] := by
  have hlo : 0 ≤ n % 100 := Int.emod_nonneg _ (by decide)
  have hhi : n % 100 < 100 := Int.emod_lt_of_pos _ (by decide)
  have hh : (n / 10 % 10).toNat = r / 10 := by omega
  have hl : (n % 10).toNat = r % 10 := by omega
  simp only [writtenDigits, hh, hl, List.append_assoc, List.singleton_append]
  rw [Int.ediv_ediv_of_nonneg (by decide : (0 : Int) ≤ 10)]
  rfl

open FormatWork in
theorem written_decimal_split (a b : Nat) (n : Int) :
    writtenDigits 10 false (a + b) n =
      writtenDigits 10 false a (n / (10 : Int) ^ b) ++ writtenDigits 10 false b n := by
  induction b generalizing n with
  | zero => simp only [Nat.add_zero, Int.pow_zero, Int.ediv_one, writtenDigits, List.append_nil]
  | succ b ih =>
    rw [Nat.add_succ, writtenDigits, ih, writtenDigits, List.append_assoc,
      Int.ediv_ediv_of_nonneg (by decide : (0 : Int) ≤ 10), Int.pow_succ,
      Int.mul_comm (10 : Int) ((10 : Int) ^ b)]

open FormatWork in
theorem written_decimal_mod (k : Nat) (n : Int) :
    writtenDigits 10 false k (n % (10 : Int) ^ k) = writtenDigits 10 false k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have hp : 0 < (10 : Int) ^ k := Int.pow_pos (by decide)
    have hpow : (10 : Int) ^ (k + 1) = 10 * 10 ^ k := by rw [Int.pow_succ, Int.mul_comm]
    have hm : (n % (10 * 10 ^ k)) % 10 = n % 10 := by
      exact Int.emod_emod_of_dvd _ (Int.dvd_mul_right _ _)
    have hq : (n % (10 * 10 ^ k)) / 10 = (n / 10) % (10 ^ k) := by
      have h := Int.mul_ediv_add_emod n (10 * 10 ^ k)
      rw [Int.mul_assoc] at h
      have hdiv : n / 10 = (10 ^ k) * (n / (10 * 10 ^ k)) + (n % (10 * 10 ^ k)) / 10 := by
        calc
          n / 10 = (n % (10 * 10 ^ k) + ((10 ^ k) * (n / (10 * 10 ^ k))) * 10) / 10 :=
            congrArg (· / (10 : Int)) (by
              have he : 10 * (10 ^ k * (n / (10 * 10 ^ k))) =
                  10 ^ k * (10 * (n / (10 * 10 ^ k))) := by ac_rfl
              omega)
          _ = _ := by rw [Int.add_mul_ediv_right _ _ (by decide : (10 : Int) ≠ 0), Int.add_comm]
      have hpos : 0 < (10 : Int) * 10 ^ k := Int.mul_pos (by decide) hp
      have hr := Int.emod_lt_of_pos n hpos
      have hr0 := Int.emod_nonneg n (Int.ne_of_gt hpos)
      have hlo : 0 ≤ (n % (10 * 10 ^ k)) / 10 := by omega
      have hhi : (n % (10 * 10 ^ k)) / 10 < (10 : Int) ^ k := by
        exact (Int.ediv_lt_iff_lt_mul (by decide : (0 : Int) < 10)).mpr
          (by simpa only [Int.mul_comm (10 ^ k) 10] using hr)
      rw [hdiv, Int.add_comm, Int.mul_comm (10 ^ k), Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt hlo hhi]
    simp only [writtenDigits, hpow, hq, hm, ih]

end JuliaLean.Proofs.base.intfuncs.holdRestated
