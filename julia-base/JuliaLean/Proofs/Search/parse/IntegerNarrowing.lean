import JuliaLean.Proofs.Search.parse.IntegerArithmetic
import JuliaLean.base.parsers.ints

/-!
The final magnitude check and conversion of the supplied integer parser.
These arithmetic lemmas complement the checked-loop invariant; they make no
assumption that a safe-prefix implementation computes the correct magnitude.
Source invariant: `IntParse.parseint`, supplied
`JuliaLean/base/parsers/ints.lean:823-836` (`base/parsers/ints.jl:155-157`).
-/

namespace JuliaLean.Proofs.Search.parse.IntegerNarrowing

open JuliaLean JuliaLean.ParsePrint IntegerArithmetic

theorem accumulator_unsigned (t : IntTy) : (IntParse.uTy t).signed = false := by
  cases t <;> decide

theorem target_modulus_divides_accumulator (t : IntTy) :
    (2 ^ t.bits : Int) ∣ (2 ^ (IntParse.uTy t).bits : Int) := by
  cases t <;> decide

/-- Converting an already wrapped unsigned accumulator to its target type
agrees with converting the original mathematical integer directly. -/
theorem wrap_after_accumulator (t : IntTy) (x : Int) :
    wrapInt t (wrapInt (IntParse.uTy t) x) = wrapInt t x := by
  have hu := accumulator_unsigned t
  have hd := target_modulus_divides_accumulator t
  simp only [wrapInt, hu, Bool.false_eq_true, ite_false]
  by_cases ht : t.signed = true
  · simp only [ht, ite_true]
    congr 1
    calc
      (x % (2 ^ (IntParse.uTy t).bits) + 2 ^ (t.bits - 1)) % (2 ^ t.bits) =
          ((x % (2 ^ (IntParse.uTy t).bits)) % (2 ^ t.bits) +
            (2 ^ (t.bits - 1)) % (2 ^ t.bits)) % (2 ^ t.bits) := Int.add_emod ..
      _ = (x % (2 ^ t.bits) + (2 ^ (t.bits - 1)) % (2 ^ t.bits)) %
          (2 ^ t.bits) := by rw [Int.emod_emod_of_dvd x hd]
      _ = (x + 2 ^ (t.bits - 1)) % (2 ^ t.bits) := (Int.add_emod ..).symm
  · simp only [ht, ite_false]
    exact Int.emod_emod_of_dvd x hd

/-- A legal negative sign grants precisely the extra magnitude needed by
`typemin` of a signed type; no unsigned parser is assigned a negative sign. -/
theorem final_magnitude_threshold (t : IntTy) (neg : Bool)
    (hsign : neg = true → t.signed = true) :
    (JInt.rem (IntParse.uTy t) (JInt.typemax t) + ofBool (IntParse.uTy t) neg).val =
      t.max + (if neg then 1 else 0) := by
  cases t <;> cases neg <;> simp [IntTy.signed] at hsign <;> decide

/-- The magnitude of every representable signed or unsigned target value
fits the parser's chosen unsigned accumulator. -/
theorem representable_magnitude_fits_accumulator (t : IntTy) (neg : Bool)
    (hsign : neg = true → t.signed = true) (magnitude : Int) (hn : 0 ≤ magnitude)
    (hrange : t.min ≤ (if neg then -magnitude else magnitude) ∧
      (if neg then -magnitude else magnitude) ≤ t.max) :
    (IntParse.uTy t).min ≤ magnitude ∧ magnitude ≤ (IntParse.uTy t).max := by
  constructor
  · simpa [IntTy.min, accumulator_unsigned] using hn
  · cases t <;> cases neg <;>
      simp [IntParse.uTy, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]
        at hsign hrange ⊢ <;> omega

/-- The actual final magnitude comparison is equivalent to mathematical
representability of the signed value, for all ten target types. -/
theorem final_magnitude_bound (t : IntTy) (neg : Bool)
    (hsign : neg = true → t.signed = true) (n : JInt (IntParse.uTy t)) :
    (n.val ≤ (JInt.rem (IntParse.uTy t) (JInt.typemax t) +
      ofBool (IntParse.uTy t) neg).val) ↔
      (t.min ≤ (if neg then -n.val else n.val) ∧
        (if neg then -n.val else n.val) ≤ t.max) := by
  have hn : 0 ≤ n.val := by
    have h := n.property.1
    have hz : (IntParse.uTy t).min = 0 := by
      simp [IntTy.min, accumulator_unsigned]
    omega
  rw [final_magnitude_threshold t neg hsign]
  cases t <;> cases neg <;>
    simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hsign ⊢ <;> omega

/-- After a successful magnitude check, both the unsigned negation and the
target-width conversion preserve the exact mathematical signed value. -/
theorem final_narrowing_exact (t : IntTy) (neg : Bool)
    (hsign : neg = true → t.signed = true) (n : JInt (IntParse.uTy t))
    (hbound : n.val ≤ (JInt.rem (IntParse.uTy t) (JInt.typemax t) +
      ofBool (IntParse.uTy t) neg).val) :
    (JInt.rem t (if neg then -n else n)).val =
      (if neg then -n.val else n.val) := by
  have hrange := (final_magnitude_bound t neg hsign n).mp hbound
  cases neg with
  | false =>
    change wrapInt t n.val = n.val
    exact wrapInt_of_inRange t n.val hrange
  | true =>
    change wrapInt t (wrapInt (IntParse.uTy t) (-n.val)) = -n.val
    rw [wrap_after_accumulator]
    exact wrapInt_of_inRange t (-n.val) hrange

end JuliaLean.Proofs.Search.parse.IntegerNarrowing
