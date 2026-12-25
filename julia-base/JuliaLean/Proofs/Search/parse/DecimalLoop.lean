import JuliaLean.Proofs.Search.parse.SafePrefix
import JuliaLean.Proofs.Search.parse.Digits

namespace JuliaLean.Proofs.Search.parse.DecimalLoop

open JuliaLean JuliaLean.ParsePrint IntegerCheckedLoop

/-!
The scalar decimal tail of the supplied parser uses byte subtraction instead
of the general digit decoder. These theorems connect that actual tail loop
to the already proved positional loop, for arbitrary spans and lengths.
The eight-byte decimal decoding path remains a separate obligation.
Sources: base/parsers/ints.jl:101-116, mirrored by IntParse.dec1Loop and
IntParse.decTPLoop.
-/

theorem dec1Loop_eq_safeLoop {u : IntTy} (s : IntParse.Bytes) (k : Int)
    (fuel : Nat) :
    ∀ (i : Int) (n : JInt u),
      (∀ p, i ≤ p → p ≤ k →
        48 ≤ (IntParse.cu s p).val ∧ (IntParse.cu s p).val ≤ 57) →
      IntParse.dec1Loop s k fuel (n, i) =
        IntParse.safeLoop s k 10 fuel (n, i) := by
  induction fuel with
  | zero => intro i n h; rfl
  | succ fuel ih =>
    intro i n h
    by_cases hi : i ≤ k
    · have hc := h i (Int.le_refl _) hi
      have hdigit : IntParse.digitvalue (IntParse.cu s i) 10 =
          IntParse.cu s i - IntParse.byte 48 := by
        simp [IntParse.digitvalue, hc]
      have hvalue := Digits.decimal_digit_value (IntParse.cu s i) 10 hc
      rw [hdigit] at hvalue
      have hbad : ¬ (IntParse.cu s i - IntParse.byte 48).val > 9 := by omega
      have hbad' : ¬ (IntParse.cu s i - IntParse.byte 48).val ≥ 10 := by omega
      simp only [IntParse.dec1Loop, IntParse.safeLoop, hi, ite_true,
        hdigit, hbad, hbad', ite_false]
      apply ih
      intro p hp hk
      exact h p (by omega) hk
    · simp [IntParse.dec1Loop, IntParse.safeLoop, hi]

/-- The actual scalar decimal loop has an exact unbounded-integer meaning
for every fitting digit span and every unsigned initial accumulator. -/
theorem dec1LoopExact {u : IntTy} (hu : u = .u64 ∨ u = .u128)
    (s : IntParse.Bytes) (digits : List Int) (i k : Int) (fuel : Nat) (n : JInt u)
    (hspan : k + 1 = i + (digits.length : Int)) (hfuel : digits.length ≤ fuel)
    (hdigits : ∀ d ∈ digits, 0 ≤ d ∧ d < 10)
    (hread : DigitsAt s 10 i digits)
    (hascii : ∀ p, i ≤ p → p ≤ k →
      48 ≤ (IntParse.cu s p).val ∧ (IntParse.cu s p).val ≤ 57)
    (hfit : digits.foldl (fun value digit => value * 10 + digit) n.val ≤ u.max) :
    IntParse.dec1Loop s k fuel (n, i) =
      some (JInt.wrap u (digits.foldl (fun value digit => value * 10 + digit) n.val), k + 1) := by
  rw [dec1Loop_eq_safeLoop s k fuel i n hascii]
  exact SafePrefix.safeLoopExact hu s 10 (by decide) (by decide)
    digits i k fuel n hspan hfuel hdigits hread hfit

/-- The magnitude and index produced by the 128-bit parser's decimal-tail
helper agree with the scalar decimal loop, for every input and initial state.
Its additional power-of-ten accumulator is deliberately projected out. -/
theorem decTPLoop_project (s : IntParse.Bytes) (k : Int) :
    ∀ (fuel : Nat) (n power : JInt .u64) (i : Int),
      (IntParse.decTPLoop s k fuel (n, power, i)).map
          (fun (value, _, next) => (value, next)) =
        IntParse.dec1Loop s k fuel (n, i) := by
  intro fuel
  induction fuel with
  | zero => intro n power i; rfl
  | succ fuel ih =>
    intro n power i
    by_cases hi : i ≤ k
    · simp only [IntParse.decTPLoop, IntParse.dec1Loop, hi, ite_true]
      by_cases hd : (IntParse.cu s i - IntParse.byte 48).val > 9
      · simp [hd]
      · simp only [hd, ite_false]
        exact ih _ _ _
    · simp [IntParse.decTPLoop, IntParse.dec1Loop, hi]

/-- The same arbitrary-length numerical invariant holds for the magnitude
field of the decimal-tail helper used by the 128-bit parser. -/
theorem decTPLoop_magnitudeExact
    (s : IntParse.Bytes) (digits : List Int) (i k : Int) (fuel : Nat)
    (n power : JInt .u64)
    (hspan : k + 1 = i + (digits.length : Int)) (hfuel : digits.length ≤ fuel)
    (hdigits : ∀ d ∈ digits, 0 ≤ d ∧ d < 10)
    (hread : DigitsAt s 10 i digits)
    (hascii : ∀ p, i ≤ p → p ≤ k →
      48 ≤ (IntParse.cu s p).val ∧ (IntParse.cu s p).val ≤ 57)
    (hfit : digits.foldl (fun value digit => value * 10 + digit) n.val ≤ IntTy.u64.max) :
    (IntParse.decTPLoop s k fuel (n, power, i)).map
        (fun (value, _, next) => (value, next)) =
      some (JInt.wrap .u64
        (digits.foldl (fun value digit => value * 10 + digit) n.val), k + 1) := by
  rw [decTPLoop_project]
  exact dec1LoopExact (Or.inl rfl) s digits i k fuel n
    hspan hfuel hdigits hread hascii hfit

end JuliaLean.Proofs.Search.parse.DecimalLoop
