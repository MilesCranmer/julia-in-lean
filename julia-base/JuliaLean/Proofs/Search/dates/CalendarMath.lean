import JuliaLean.Proofs.Search.dates.Helpers

/-!
Independent mathematical lemmas for the Gregorian conversion. The shifted
year begins on March 1; `c` is its one-based day number. These lemmas use
unbounded integers and do not replace the supplied wrapping model.
-/

namespace JuliaLean.Proofs.Search.dates.CalendarMath
open JuliaLean JuliaLean.Dates

def marchDays (z c : Int) : Int := 365*z + z/4 - z/100 + z/400 + c

def MarchDayValid (z c : Int) : Prop :=
  1 ≤ c ∧ c ≤ 365 + if GregorianLeap (z+1) then 1 else 0

theorem century_extraction (z c : Int) (hc : MarchDayValid z c) :
    (100*marchDays z c - 25) / 3652425 = z/100 := by
  have hdiv : z / 100 / 4 = z / 400 := by omega
  have hmod : z % 100 % 4 = z % 4 :=
    Int.emod_emod_of_dvd z (by decide : (4 : Int) ∣ 100)
  have hr : z % 4 ≤ z % 100 := by omega
  have hlin : 100*marchDays z c - 25 - 3652425*(z/100) =
      36525*(z%100) - 25*(z%4) - 25*((z/100)%4) + 100*c - 25 := by
    unfold marchDays
    omega
  have hb : 0 ≤ 100*marchDays z c - 25 - 3652425*(z/100) ∧
      100*marchDays z c - 25 - 3652425*(z/100) < 3652425 := by
    rw [hlin]
    by_cases hl : GregorianLeap (z+1)
    · have hcl : 1 ≤ c ∧ c ≤ 366 := by simpa [MarchDayValid, hl] using hc
      have hl' : (z+1)%4 = 0 ∧ ((z+1)%100 ≠ 0 ∨ (z+1)%400 = 0) := by
        simpa [GregorianLeap, Int.dvd_iff_emod_eq_zero] using hl
      by_cases hr99 : z%100 = 99
      · have hc100 : (z+1)%100 = 0 := by omega
        have hc400 : (z+1)%400 = 0 := by omega
        have hs : (z/100)%4 = 3 := by omega
        omega
      · omega
    · have hcl : 1 ≤ c ∧ c ≤ 365 := by simpa [MarchDayValid, hl] using hc
      omega
  omega

theorem shifted_year_extraction (z c : Int) (hc : MarchDayValid z c) :
    let n := marchDays z c
    let a := (100*n-25)/3652425
    let b := a-a/4
    (100*b + (100*n-25))/36525 = z := by
  have ha := century_extraction z c hc
  simp only [ha]
  have hdiv : z / 100 / 4 = z / 400 := by omega
  simp only [hdiv, MarchDayValid, marchDays, GregorianLeap,
    Int.dvd_iff_emod_eq_zero] at *
  split at hc <;> omega

theorem shifted_day_extraction (z c : Int) (hc : MarchDayValid z c) :
    let n := marchDays z c
    let a := (100*n-25)/3652425
    let b := a-a/4
    let y := (100*b + (100*n-25))/36525
    b+n-365*y-y/4 = c := by
  have ha := century_extraction z c hc
  have hy : (100*((100*marchDays z c-25)/3652425 -
      (100*marchDays z c-25)/3652425/4)+(100*marchDays z c-25))/36525 = z :=
    shifted_year_extraction z c hc
  dsimp only
  rw [hy, ha]
  unfold marchDays
  omega

end JuliaLean.Proofs.Search.dates.CalendarMath
