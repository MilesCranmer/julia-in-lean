import JuliaLean.base.parsers.ints
import JuliaLean.base.intfuncs
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.Search.parse

open JuliaLean
namespace Digits

/-!
Scalar obligations shared by the integer parser and the actual supplied
integer formatter. These are about every legal base and every digit, rather
than selected printed values. No parser or formatter is replaced here.

Sources: base/parsers/ints.jl:64-69; base/intfuncs.jl:1044-1066.
The full string round-trip is a separate obligation.
-/

/-- Every digit emitted by the supplied base-36/base-62 alphabet decodes to
its original mathematical value. This is the scalar part of the documented
integer string/parse round-trip, including the case change above base 36. -/
def DigitAlphabetRoundTrip : Prop :=
  ∀ (base digit : Nat), 2 ≤ base → base ≤ 62 → digit < base →
    (JuliaLean.ParsePrint.IntParse.digitvalue
      (JuliaLean.ParsePrint.IntParse.byte
        (JuliaLean.ParsePrint.IntPrint.digitChar (decide (36 < base)) digit))
      (base : Int)).val = (digit : Int)

/-- A byte outside the ASCII digit and letter classes cannot be accepted as
a digit in any supported radix. This includes underscores and every ASCII
whitespace byte, independently of the target integer width. -/
def NonDigitByteRejected : Prop :=
  ∀ (c : JuliaLean.ParsePrint.IntParse.Byte) (base : Int),
    2 ≤ base → base ≤ 62 →
    ¬ (48 ≤ c.val ∧ c.val ≤ 57) →
    ¬ (65 ≤ c.val ∧ c.val ≤ 90) →
    ¬ (97 ≤ c.val ∧ c.val ≤ 122) →
    base ≤ (JuliaLean.ParsePrint.IntParse.digitvalue c base).val

theorem NonDigitByteRejected_proven : NonDigitByteRejected := by
  intro c base hlo hhi hn hu hl
  simp [JuliaLean.ParsePrint.IntParse.digitvalue, hn, hu, hl,
    JuliaLean.ParsePrint.IntParse.byte, JInt.lit, JInt.wrap,
    wrapInt, IntTy.signed, IntTy.bits] <;> omega

private theorem wrap_byte_exact (x : Int) (h : 0 ≤ x ∧ x ≤ 255) :
    wrapInt .u8 x = x := by
  apply wrapInt_of_inRange
  simpa [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] using h

theorem byte_value (n : Nat) (h : n < 256) :
    (JuliaLean.ParsePrint.IntParse.byte n).val = (n : Int) := by
  apply wrap_byte_exact
  omega

theorem decimal_digit_value (c : JuliaLean.ParsePrint.IntParse.Byte) (base : Int)
    (h : 48 ≤ c.val ∧ c.val ≤ 57) :
    (JuliaLean.ParsePrint.IntParse.digitvalue c base).val = c.val - 48 := by
  rw [JuliaLean.ParsePrint.IntParse.digitvalue, ite_eq_left h]
  change wrapInt .u8 (c.val - 48) = c.val - 48
  apply wrap_byte_exact
  omega

theorem upper_digit_value (c : JuliaLean.ParsePrint.IntParse.Byte) (base : Int)
    (h : 65 ≤ c.val ∧ c.val ≤ 90) :
    (JuliaLean.ParsePrint.IntParse.digitvalue c base).val = c.val - 65 + 10 := by
  rw [JuliaLean.ParsePrint.IntParse.digitvalue, ite_eq_right (by omega), ite_eq_left h]
  change wrapInt .u8 (wrapInt .u8 (c.val - 65) + 10) = c.val - 65 + 10
  rw [wrap_byte_exact (c.val - 65) (by omega)]
  apply wrap_byte_exact
  omega

theorem lower_digit_value_small (c : JuliaLean.ParsePrint.IntParse.Byte) (base : Int)
    (h : 97 ≤ c.val ∧ c.val ≤ 122) (hb : base ≤ 36) :
    (JuliaLean.ParsePrint.IntParse.digitvalue c base).val = c.val - 97 + 10 := by
  rw [JuliaLean.ParsePrint.IntParse.digitvalue, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left h, ite_eq_left hb]
  change wrapInt .u8 (wrapInt .u8 (c.val - 97) + 10) = c.val - 97 + 10
  rw [wrap_byte_exact (c.val - 97) (by omega)]
  apply wrap_byte_exact
  omega

theorem lower_digit_value_large (c : JuliaLean.ParsePrint.IntParse.Byte) (base : Int)
    (h : 97 ≤ c.val ∧ c.val ≤ 122) (hb : 36 < base) :
    (JuliaLean.ParsePrint.IntParse.digitvalue c base).val = c.val - 97 + 36 := by
  rw [JuliaLean.ParsePrint.IntParse.digitvalue, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left h, ite_eq_right (by omega)]
  change wrapInt .u8 (wrapInt .u8 (c.val - 97) + 36) = c.val - 97 + 36
  rw [wrap_byte_exact (c.val - 97) (by omega)]
  apply wrap_byte_exact
  omega

theorem DigitAlphabetRoundTrip_proven : DigitAlphabetRoundTrip := by
  intro base digit hlo hhi hd
  by_cases hsmall : digit < 10
  · simp only [JuliaLean.ParsePrint.IntPrint.digitChar, hsmall, ite_true]
    have hv := byte_value (48 + digit) (by omega)
    rw [decimal_digit_value _ _ (by rw [hv]; omega), hv]
    omega
  · by_cases hbase : 36 < base
    · by_cases hupper : digit < 36
      · simp only [JuliaLean.ParsePrint.IntPrint.digitChar, hsmall, hbase, hupper,
          decide_true, ite_true, ite_false]
        have hv := byte_value (65 + (digit - 10)) (by omega)
        rw [upper_digit_value _ _ (by rw [hv]; omega), hv]
        omega
      · simp only [JuliaLean.ParsePrint.IntPrint.digitChar, hsmall, hbase, hupper,
          decide_true, ite_true, ite_false]
        have hv := byte_value (97 + (digit - 36)) (by omega)
        rw [lower_digit_value_large _ _ (by rw [hv]; omega) (by omega), hv]
        omega
    · simp only [JuliaLean.ParsePrint.IntPrint.digitChar, hsmall, hbase,
        decide_false, Bool.false_eq_true, ite_false]
      have hv := byte_value (97 + (digit - 10)) (by omega)
      rw [lower_digit_value_small _ _ (by rw [hv]; omega) (by omega), hv]
      omega

def entries : List JuliaLean.Registry.Entry := [
  { id := "parse-digit-alphabet-roundtrip"
    juliaFile := "base/parsers/ints.jl"
    juliaFns := ["Parsers.digitvalue", "string(::Integer; base)"]
    statement := "Every digit emitted by the integer alphabet decodes exactly in each base 2 through 62."
    source := "base/parsers/ints.jl:64-69; base/intfuncs.jl:1044-1066; round-trip invariant"
    status := .proven
    prop := ``DigitAlphabetRoundTrip
    thm := some ``DigitAlphabetRoundTrip_proven },
  { id := "parse-nondigit-byte-rejected"
    juliaFile := "base/parsers/ints.jl"
    juliaFns := ["Parsers.digitvalue"]
    statement := "Bytes outside ASCII digits and letters never denote a digit in a supported base."
    source := "base/parsers/ints.jl:64-69; integer grammar invariant"
    status := .proven
    prop := ``NonDigitByteRejected
    thm := some ``NonDigitByteRejected_proven }
]

end Digits
end JuliaLean.Proofs.Search.parse
