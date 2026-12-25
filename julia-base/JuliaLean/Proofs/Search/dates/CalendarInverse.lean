import JuliaLean.Proofs.Search.dates.CalendarMath
import JuliaLean.stdlib.Dates.src.accessors

/-!
Independent arithmetic supporting the constructor/accessor inverse. The
month offsets and shifted-year specification describe the Gregorian calendar;
they do not alter or replace the supplied Int64 implementation.
-/
namespace JuliaLean.Proofs.Search.dates.CalendarInverse
open JuliaLean JuliaLean.Dates CalendarMath

def monthOffset (m : Int) : Int :=
  if m = 1 then 306 else if m = 2 then 337 else if m = 3 then 0
  else if m = 4 then 31 else if m = 5 then 61 else if m = 6 then 92
  else if m = 7 then 122 else if m = 8 then 153 else if m = 9 then 184
  else if m = 10 then 214 else if m = 11 then 245 else 275

def shiftedYear (y m : Int) : Int := if m < 3 then y - 1 else y

theorem month_cases (m : Int) (hm : 1 ≤ m ∧ m ≤ 12) :
    m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
    m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega

theorem shifted_day_valid (y m d : Int) (hm : 1 ≤ m ∧ m ≤ 12)
    (hd : 1 ≤ d ∧ d ≤ specMonthDays y m) :
    MarchDayValid (shiftedYear y m) (monthOffset m + d) := by
  have hc := month_cases m hm
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst m <;> by_cases hl : GregorianLeap y <;>
    simp_all [specMonthDays, monthOffset, shiftedYear, MarchDayValid] <;>
    (first | omega | (split <;> omega))

theorem shifted_month_inverse (y m d : Int) (hm : 1 ≤ m ∧ m ≤ 12)
    (hd : 1 ≤ d ∧ d ≤ specMonthDays y m) :
    let c := monthOffset m + d
    let k := (5*c+456)/153
    (if k > 12 then shiftedYear y m + 1 else shiftedYear y m) = y ∧
    (if k > 12 then k - 12 else k) = m ∧ c - (153*k-457)/5 = d := by
  have hc := month_cases m hm
  have hb := specMonthDays_bounds y m
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst m <;>
    simp [monthOffset, shiftedYear, specMonthDays] at * <;>
    split <;> simp_all <;> omega

end JuliaLean.Proofs.Search.dates.CalendarInverse
