import JuliaLean.Core
import JuliaLean.Registry.Types
import JuliaLean.stdlib.Dates.src.Dates
import JuliaLean.Proofs.stdlib.Dates.src.Dates.Props
import JuliaLean.Proofs.stdlib.Dates.src.Dates.Refutations
import JuliaLean.Proofs.stdlib.Dates.src.Dates.Proofs
import JuliaLean.Proofs.stdlib.Dates.src.Dates.Validation
import JuliaLean.Proofs.Search.dates.Arithmetic
import JuliaLean.Proofs.Search.dates.Periods
import JuliaLean.Proofs.Search.dates.Rounding
import JuliaLean.Reasonable
import JuliaLean.Proofs.Search.dates.CalendarConstruct
import JuliaLean.Proofs.Search.dates.Constructors
import JuliaLean.Proofs.Search.dates.Formatting
import JuliaLean.Proofs.Search.dates.Ranges

namespace JuliaLean.Dates
open JuliaLean.Registry
open JuliaLean.Reasonable

def TimeAdditionClockReasonable : Prop := ∀ t n : I,
  ReasonableJInt t → ReasonableJInt n →
  0 ≤ t.val → t.val < 86400000000000 →
  (addNanosecond t n).val = (t.val+n.val) % 86400000000000

theorem TimeAdditionClockReasonable_weaken : TimeAdditionClock → TimeAdditionClockReasonable :=
  fun h t n _ _ => h t n

theorem TimeAdditionClockReasonable_proven : TimeAdditionClockReasonable := by
  intro t n ht hn hlo hhi
  have hnb := JuliaLean.Proofs.Search.dates.reasonable_int64_bounds n hn
  exact JuliaLean.Proofs.Search.dates.Arithmetic.timeAdditionModuloDayWhenRepresentable t n (by omega)

def CanonicalizeMonthsReasonable : Prop := ∀ p : CalendarPeriod,
  ReasonableJInt p.years → ReasonableJInt p.months →
  calendarMonths (canonicalCalendar p) = calendarMonths p

theorem CanonicalizeMonthsReasonable_weaken : CanonicalizeMonths → CanonicalizeMonthsReasonable :=
  fun h p _ _ => h p

theorem CanonicalizeMonthsReasonable_proven : CanonicalizeMonthsReasonable :=
  JuliaLean.Proofs.Search.dates.Periods.CalendarCanonicalDurationPreservedReasonable_proven

def RoundingBracketsReasonable : Prop := ∀ d p f c : I,
  ReasonableJInt d → ReasonableJInt p → 0 < p.val →
  floorDay d p = .ok f → ceilDay d p = .ok c →
  f ≤ d ∧ d ≤ c ∧ (f.val-dateEpoch.val) % p.val = 0

theorem RoundingBracketsReasonable_weaken : RoundingBrackets → RoundingBracketsReasonable :=
  fun h d p f c _ _ => h d p f c

theorem RoundingBracketsReasonable_proven : RoundingBracketsReasonable := by
  open JuliaLean.Proofs.Search.dates.Rounding in
  intro d p f c hd hpr hp hf hc
  obtain ⟨f', c', hf', hc', hfd, hdc, hfa, _⟩ :=
    day_floor_ceil_spec d p (dayRoundingSafe_reasonable d p hd hpr hp)
  rw [hf] at hf'
  rw [hc] at hc'
  cases hf'
  cases hc'
  have he : dateEpoch.val = -365 := by decide
  rw [he]
  exact ⟨hfd, hdc, by simpa only [Int.sub_neg] using hfa⟩

def WeekISOReasonable : Prop := ∀ d n : I,
  ReasonableJInt d → week d = .ok n → isoWeek d = .ok n.val

theorem WeekISOReasonable_weaken : WeekISO → WeekISOReasonable :=
  fun h d n _ => h d n

theorem WeekISOReasonable_refuted : ¬ WeekISOReasonable := by
  intro h
  exact (by decide +kernel : isoWeek (i 0) ≠ .ok (i 1).val)
    (h (i 0) (i 1) (by decide) (by decide +kernel))

def DateTimePartsReasonable : Prop := ∀ (c : Civil) (t : Clock) (dt : I),
  ReasonableJInt c.y → ReasonableJInt c.m → ReasonableJInt c.d →
  ReasonableJInt t.h → ReasonableJInt t.mi → ReasonableJInt t.s →
  ReasonableJInt t.ms → ReasonableJInt t.us → ReasonableJInt t.ns →
  validDateTime c t = .ok () → t.h.val < 24 → datetime c t = .ok dt →
  yearmonthday (qfld dt 86400000) = c

theorem DateTimePartsReasonable_weaken : DateTimeParts → DateTimePartsReasonable :=
  fun h c t dt _ _ _ _ _ _ _ _ _ => h c t dt

theorem DateTimePartsReasonable_refuted : ¬ DateTimePartsReasonable := by
  intro h
  have bad := h ⟨i 300000000, i 1, i 1⟩ midnight (i (-8979658505245551616))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (by decide +kernel :
    yearmonthday (qfld (i (-8979658505245551616)) 86400000) ≠
      (⟨i 300000000, i 1, i 1⟩ : Civil)) bad

def MonthRangeBoundReasonable : Prop := ∀ (a b step : I) (fuel : Nat) (r : DateRange) (length : I),
  ReasonableJInt a → ReasonableJInt b → ReasonableJInt step → ReasonableInt (fuel : Int) →
  0 < step.val → a ≤ b → calendarRange a step b false fuel = some (.ok r) →
  rangeLength r fuel = some (.ok length) →
  r.stop ≤ b ∧ rangeElement r (length-i 1) = .ok r.stop

theorem MonthRangeBoundReasonable_weaken : MonthRangeBound → MonthRangeBoundReasonable :=
  fun h a b step fuel r length _ _ _ _ => h a b step fuel r length

theorem MonthRangeBoundReasonable_refuted : ¬ MonthRangeBoundReasonable := by
  intro h
  have bad := (h (i 737090) (i 737147) (i 1) 20 badRange (i 3)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).1
  exact (by decide +kernel : ¬ badRange.stop ≤ i 737147) bad

private def reasonableFormatToken : Token → Prop
  | .year n .. | .month n .. | .day n .. | .monthName _ n _ => ReasonableInt (n : Int)
  | .delim bytes => ReasonableInt (bytes.length : Int) ∧
      ∀ b ∈ bytes, ReasonableInt (b : Int)

def FormatRoundtripReasonable : Prop := ∀ (d : I) (tokens : List Token) (text : Bytes),
  ReasonableJInt d → ReasonableInt (tokens.length : Int) →
  (∀ token ∈ tokens, reasonableFormatToken token) →
  containsFields tokens = true → formatDate d tokens = .ok text →
  parseDate text tokens = .ok d

theorem FormatRoundtripReasonable_weaken : FormatRoundtrip → FormatRoundtripReasonable :=
  fun h d tokens text _ _ _ => h d tokens text

theorem FormatRoundtripReasonable_refuted : ¬ FormatRoundtripReasonable := by
  intro h
  have htokens : ∀ token ∈ isoFormat, reasonableFormatToken token := by
    intro token hm
    simp only [isoFormat, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [reasonableFormatToken, ReasonableInt]
  have bad := h (i (-730)) isoFormat (bytes "0001-01-01") (by decide) (by decide)
    htokens (by decide +kernel) (by decide +kernel)
  exact (by decide +kernel : parseDate (bytes "0001-01-01") isoFormat ≠ .ok (i (-730))) bad

open JuliaLean JuliaLean.Reasonable

/-- Input restriction only; both reconstructed outputs remain unrestricted. -/
def DayNumberRoundtripReasonable : Prop := ∀ d : I,
  ReasonableJInt d →
  date (yearmonthday d) = .ok d ∧
  (stringDate d >>= fun s => parseDate s minimumFormat) = .ok d

theorem DayNumberRoundtripReasonable_weaken :
    DayNumberRoundtrip → DayNumberRoundtripReasonable := by
  intro h d _
  apply h d

open JuliaLean.Proofs.Search.dates
open CalendarMath CalendarInverse CalendarBridge

set_option maxHeartbeats 2000000 in
private theorem marchDays_decompose (n : Int) :
    ∃ z c, marchDays z c = n ∧ MarchDayValid z c ∧
      (-(2 ^ 31) ≤ n ∧ n ≤ 2 ^ 31 + 306 → -6000000 ≤ z ∧ z ≤ 6000000) := by
  obtain ⟨a, ha'⟩ : ∃ a : Int, a = (100 * n - 25) / 3652425 := ⟨_, rfl⟩
  let b := a - a / 4
  obtain ⟨z, hz'⟩ : ∃ z : Int, z = (100 * b + 100 * n - 25) / 36525 := ⟨_, rfl⟩
  obtain ⟨c, hc'⟩ : ∃ c : Int, c = b + n - 365 * z - z / 4 := ⟨_, rfl⟩
  have ha : z / 100 = a := by
    dsimp [b] at hz'
    omega
  have hb : z / 100 - z / 400 = b := by
    have h : z / 400 = (z / 100) / 4 := by omega
    simp [h, ha, b]
  have hc : marchDays z c = n := by
    unfold marchDays
    rw [hc']
    omega
  have hrem : 0 ≤ 100 * c - 25 - 25 * (z % 4) ∧
      100 * c - 25 - 25 * (z % 4) < 36525 := by
    rw [hc']
    have hz : 0 ≤ 100 * b + 100 * n - 25 - 36525 * z ∧
      100 * b + 100 * n - 25 - 36525 * z < 36525 := by
      rw [hz']
      omega
    omega
  refine ⟨z, c, hc, ⟨by omega, ?_⟩, ?_⟩
  · by_cases hl : GregorianLeap (z + 1)
    · simp only [hl, ↓reduceIte]
      omega
    · simp only [hl, ↓reduceIte]
      apply Classical.byContradiction
      intro hlarge
      have hmod (z c : Int) (hc : 366 ≤ c)
          (hr : 100 * c - 25 - 25 * (z % 4) < 36525) : (z + 1) % 4 = 0 := by omega
      have h4 := hmod z c (by omega) hrem.2
      have he : (z + 1) % 100 = 0 ∧ (z + 1) % 400 ≠ 0 := by
        unfold GregorianLeap at hl
        simp only [Int.dvd_iff_emod_eq_zero] at hl
        omega
      have hcentury := Int.emod_nonneg (100 * n - 25) (by decide : (3652425 : Int) ≠ 0)
      dsimp only [b] at *
      unfold marchDays at hc
      omega
  · intro hn
    dsimp only [b] at hz'
    omega

private theorem marchCalendar_bounds (z c : Int)
    (hz : -6000000 ≤ z ∧ z ≤ 6000000) (hc : MarchDayValid z c) :
    let k := (5 * c + 456) / 153
    let y := if k > 12 then z + 1 else z
    let m := if k > 12 then k - 12 else k
    let d := c - (153 * k - 457) / 5
    1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ specMonthDays y m ∧
      shiftedYear y m = z ∧ monthOffset m + d = c := by
  dsimp only
  have hc' : 1 ≤ c ∧ c ≤ 366 := by
    unfold MarchDayValid at hc
    split at hc <;> omega
  have hk : 3 ≤ (5 * c + 456) / 153 ∧ (5 * c + 456) / 153 ≤ 14 := by omega
  have hks : (5 * c + 456) / 153 = 3 ∨ (5 * c + 456) / 153 = 4 ∨
      (5 * c + 456) / 153 = 5 ∨ (5 * c + 456) / 153 = 6 ∨
      (5 * c + 456) / 153 = 7 ∨ (5 * c + 456) / 153 = 8 ∨
      (5 * c + 456) / 153 = 9 ∨ (5 * c + 456) / 153 = 10 ∨
      (5 * c + 456) / 153 = 11 ∨ (5 * c + 456) / 153 = 12 ∨
      (5 * c + 456) / 153 = 13 ∨ (5 * c + 456) / 153 = 14 := by omega
  unfold MarchDayValid at hc
  by_cases hl : GregorianLeap (z + 1) <;>
    simp only [hl, ↓reduceIte] at hc <;>
    rcases hks with h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h] <;> simp [specMonthDays, shiftedYear, monthOffset, hl] <;> omega

theorem reasonableDayNumber_reconstructs (d : I) (hd : ReasonableJInt d) :
    date (yearmonthday d) = .ok d ∧
      -252522163911150 ≤ (yearmonthday d).y.val ∧
      (yearmonthday d).y.val ≤ 252522163911149 := by
  have hb := reasonable_int64_bounds d hd
  obtain ⟨z, c, hn, hc, hz⟩ := marchDays_decompose (d.val + 306)
  have hz := hz (by omega)
  have hm := marchCalendar_bounds z c hz hc
  let k := (5 * c + 456) / 153
  let y := if k > 12 then z + 1 else z
  let m := if k > 12 then k - 12 else k
  let day := c - (153 * k - 457) / 5
  have hfields : yearmonthday d = ⟨i y, i m, i day⟩ := by
    have hd' : i (marchDays z c - 306) = d := by
      rw [hn, Int.add_sub_cancel, int64_lit_self]
    rw [← hd']
    rw [model_march_inverse _ _ (by omega) hc (by omega)]
    dsimp only [y, m, day, k]
    split <;> rfl
  change 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ day ∧ day ≤ specMonthDays y m ∧
    shiftedYear y m = z ∧ monthOffset m + day = c at hm
  have hy : -6000001 ≤ y ∧ y ≤ 6000001 := by dsimp only [y]; split <;> omega
  have hday : day ≤ 31 := by
    have := specMonthDays_bounds y m
    omega
  have hyv := int64_lit_val y (by omega)
  have hmv := int64_lit_val m (by omega)
  have hdv := int64_lit_val day (by omega)
  let civil : Civil := ⟨i y, i m, i day⟩
  have hv : ValidCivil civil := by
    change 1 ≤ (i m).val ∧ (i m).val ≤ 12 ∧
      1 ≤ (i day).val ∧ (i day).val ≤ specMonthDays (i y).val (i m).val
    simpa only [hyv, hmv, hdv] using
      And.intro hm.1 (And.intro hm.2.1 (And.intro hm.2.2.1 hm.2.2.2.1))
  have hyc : -252522163911150 ≤ civil.y.val ∧ civil.y.val ≤ 252522163911149 := by
    change -252522163911150 ≤ (i y).val ∧ (i y).val ≤ 252522163911149
    rw [hyv]
    omega
  have hmc : 1 ≤ civil.m.val ∧ civil.m.val ≤ 12 := by
    change 1 ≤ (i m).val ∧ (i m).val ≤ 12
    rw [hmv]
    omega
  rw [hfields]
  refine ⟨?_, hyc⟩
  change date civil = .ok d
  have hvalid := (DateValidation_proven civil).mpr hv
  unfold date
  rw [hvalid]
  change totaldays civil = .ok d
  rw [CalendarConstruct.totaldays_formula civil hyc hmc]
  change (Except.ok (i (marchDays (shiftedYear (i y).val (i m).val)
    (monthOffset (i m).val + (i day).val) - 306)) : Jl I) = .ok d
  rw [hyv, hmv, hdv, hm.2.2.2.2.1, hm.2.2.2.2.2, hn,
    Int.add_sub_cancel, int64_lit_self]

theorem DayNumberRoundtripReasonable_of_supportedString
    (h : Formatting.SupportedStringRoundTrip) : DayNumberRoundtripReasonable := by
  intro d hd
  obtain ⟨hdate, hlo, hhi⟩ := reasonableDayNumber_reconstructs d hd
  exact ⟨hdate, h (yearmonthday d) d hlo hhi hdate⟩

theorem DayNumberRoundtripReasonable_proven : DayNumberRoundtripReasonable :=
  DayNumberRoundtripReasonable_of_supportedString Formatting.SupportedStringRoundTrip_proven

/-- The range and cached length are outputs, so they receive no added bound. -/
def RangeLastIterationReasonable : Prop :=
  ∀ (a b step : I) (fuel : Nat) (r : DateRange) (length : I),
    ReasonableJInt a → ReasonableJInt b → ReasonableJInt step →
    ReasonableInt (fuel : Int) →
    calendarRange a step b false fuel = some (.ok r) →
    rangeLength r fuel = some (.ok length) → 0 < length.val →
    rangeElement r (length-i 1) = .ok r.stop

theorem RangeLastIterationReasonable_weaken :
    RangeLastIteration → RangeLastIterationReasonable := by
  intro h a b step fuel r length _ _ _ _
  apply h a b step fuel r length

theorem RangeLastIterationReasonable_proven : RangeLastIterationReasonable := by
  intro a b step fuel r length ha hb hstep _ hcr hlen hpos
  obtain ⟨_, _, _, h⟩ := JuliaLean.Proofs.Search.dates.Ranges.calendarRange_last_element_reasonable
    a step b false fuel r length ha hstep hb hcr hlen hpos
  exact h

/-- Proleptic Gregorian dates, constructors, calendar arithmetic, ranges,
rounding, adjusters and date-format round-trips at master bbfa0ce4150. -/
def entries : List Entry := [
  { id := "dates-daynumber-roundtrip", juliaFile := "stdlib/Dates/src/accessors.jl"
    juliaFns := ["yearmonthday", "totaldays", "Date", "print(::IO, ::Date)"]
    statement := "Every stored Date reconstructs from yearmonthday and from its ordinary printed form."
    source := "accessors.jl:234-245 (calendar parts); io.jl:846-850 (parsable output)"
    status := .refuted, prop := ``DayNumberRoundtrip, thm := some ``dayNumberRoundtrip_refuted
    rprop := some ``DayNumberRoundtripReasonable, rweaken := some ``DayNumberRoundtripReasonable_weaken,
    rstatus := .proven, rthm := some ``DayNumberRoundtripReasonable_proven
    issue := "duplicate PR #63714 (open); related #50981"
    notes := "Date(252527349277666,1,1) stores 92233720368547560 days; its fields rebuild 92229932536088893. Outside the advertised typemax(Date), but publicly constructible without error. Both Julia versions agree." },
  { id := "dates-dayofweek-mod7", juliaFile := "stdlib/Dates/src/query.jl"
    juliaFns := ["dayofweek", "mod1"]
    statement := "dayofweek is the nonzero residue of the Rata Die day modulo 7, always in 1 through 7, including negative days."
    source := "query.jl:85-86, 109-121; base/operators.jl:914"
    status := .proven, prop := ``WeekdayAgreement, thm := some ``weekdayAgreement_proven },
  { id := "dates-week-negative", juliaFile := "stdlib/Dates/src/accessors.jl"
    juliaFns := ["week(::Date)", "week(days)"]
    statement := "week agrees with the ISO rule that the Thursday in a date's week determines its week-year."
    source := "accessors.jl:182-189 (ISO week definition)"
    status := .refuted, prop := ``WeekISO, thm := some ``weekISO_refuted
    rprop := some ``WeekISOReasonable, rweaken := some ``WeekISOReasonable_weaken,
    rstatus := .refuted, rthm := some ``WeekISOReasonable_refuted
    issue := "duplicate PR #62425 (open); queries: Dates week negative year; week negative; week in:title,body"
    notes := "0000-12-31 is a Sunday in ISO week 52, but week returns 1. abs(days-1) reflects all nonpositive days." },
  { id := "dates-month-lengths", juliaFile := "stdlib/Dates/src/types.jl"
    juliaFns := ["daysinmonth"]
    statement := "Every successful daysinmonth call returns a count between 28 and 31."
    source := "types.jl:339-341; Gregorian month lengths"
    status := .proven, prop := ``MonthLengths, thm := some ``monthLengths_proven },
  { id := "dates-leap-cycle", juliaFile := "stdlib/Dates/src/types.jl"
    juliaFns := ["isleapyear"]
    statement := "Years with the same residue modulo 400 have the same leap-year status, including BCE years and year zero."
    source := "types.jl:336-337 (Gregorian leap-year rule)"
    status := .proven, prop := ``LeapCycle, thm := some ``leapCycle_proven },
  { id := "dates-dayofyear-bounds", juliaFile := "stdlib/Dates/src/query.jl"
    juliaFns := ["dayofyear", "validargs(::Type{Date})"]
    statement := "A valid date has dayofyear between 1 and the length of its leap or common year."
    source := "query.jl:103-107; types.jl:412-415"
    status := .proven, prop := ``DayOfYearBounds, thm := some ``dayOfYearBounds_proven },
  { id := "dates-constructor-overflow", juliaFile := "stdlib/Dates/src/types.jl"
    juliaFns := ["DateTime", "validargs(::Type{DateTime})"]
    statement := "A successful DateTime parts constructor retains the supplied calendar date, apart from 24:00 normalization."
    source := "types.jl:369-380 (construct by parts)"
    status := .refuted, prop := ``DateTimeParts, thm := some ``dateTimeParts_refuted
    rprop := some ``DateTimePartsReasonable, rweaken := some ``DateTimePartsReasonable_weaken,
    rstatus := .refuted, rthm := some ``DateTimePartsReasonable_refuted
    issue := "duplicate #50981 (open); related #50930 and PR #63714"
    notes := "DateTime(300000000,1,1) passes validargs and returns -284554050-09-30T09:34:08.384. DateTime's type docstring warns about fixed-point overflow." },
  { id := "dates-calendar-clamp", juliaFile := "stdlib/Dates/src/arithmetic.jl"
    juliaFns := ["+(::Date,::Month)", "+(::Date,::Year)", "-(::Date,::Month)"]
    statement := "Month and Year field arithmetic clamps a positive day to the target month end; days 1 through 28 remain unchanged."
    source := "Dates/docs/src/index.md:408-436 (slot-based arithmetic); arithmetic.jl:25-74"
    status := .proven, prop := ``CalendarClamp, thm := some ``calendarClamp_proven
    notes := "This is the field-transform invariant; complete Date reconstruction also needs the calendar accessors to remain valid. The separately checked documentedMonthNoninverse theorem gives Jan 31 + Month(1) - Month(1) = Jan 28 in 2014." },
  { id := "dates-fixed-period-cancellation", juliaFile := "stdlib/Dates/src/arithmetic.jl"
    juliaFns := ["+(::Date,::Day)", "-(::Date,::Day)", "+(::DateTime,::Millisecond)", "-(::DateTime,::Millisecond)"]
    statement := "Adding and subtracting the same Day or Millisecond restores the stored count, even across Int64 overflow."
    source := "arithmetic.jl:81-84; types.jl:788 (ArithmeticWraps)"
    status := .proven, prop := ``FixedPeriodCancellation, thm := some ``fixedPeriodCancellation_proven },
  { id := "dates-range-month-stop", juliaFile := "stdlib/Dates/src/ranges.jl"
    juliaFns := ["len", "Base.steprange_last", "length", "iterate", "in"]
    statement := "A positive Month range ends no later than its requested stop and its stored last equals the final indexed element."
    source := "range endpoint invariant; ranges.jl:19-31, 40-72"
    status := .refuted, prop := ``MonthRangeBound, thm := some ``monthRangeBound_refuted
    rprop := some ``MonthRangeBoundReasonable, rweaken := some ``MonthRangeBoundReasonable_weaken,
    rstatus := .refuted, rthm := some ``MonthRangeBoundReasonable_refuted
    issue := "none found for exact case (queries: Dates range Month last; StepRange Month; Month range); related PR #63714"
    notes := "Jan 31:Month(1):Mar 29 in 2019 has length 3 and last Mar 31. The correction loop repeatedly clamps; iteration indexes from the original start. Membership includes the overshooting date." },
  { id := "dates-range-last-iteration", juliaFile := "stdlib/Dates/src/ranges.jl"
    juliaFns := ["Base.steprange_last", "length", "iterate", "getindex", "in"]
    statement := "A nonempty Month range's stored last equals its final indexed and iterated element."
    source := "range invariant last(r)==r[end]; ranges.jl:66-72"
    status := .refuted, prop := ``RangeLastIteration, thm := some ``rangeLastIteration_refuted
    rprop := some ``RangeLastIterationReasonable, rweaken := some ``RangeLastIterationReasonable_weaken,
    rstatus := .proven, rthm := some ``RangeLastIterationReasonable_proven,
    issue := "related PR #63714 and #50981; exact case not found (queries: Dates last length; Month range); final additional PR search rate-limited"
    notes := "A one-day range from raw day -92233720368548560 reports length 124448796357. Stored last is -92229932536089924, indexed last is -92226144703631306, and last(r) is not in r. Outside advertised typemin(Date), but constructible through public Day arithmetic." },
  { id := "dates-range-iteration-count", juliaFile := "stdlib/Dates/src/ranges.jl"
    juliaFns := ["length(::StepRange{<:TimeType})", "iterate"]
    statement := "A successful complete Date-range traversal yields exactly its cached nonnegative length."
    source := "ranges.jl:71-72 (cached-length iterator)"
    status := .proven, prop := ``RangeIterationCount, thm := some ``rangeIterationCount_proven
    notes := "This remains true for the month-end overshoot: iteration itself uses length to decide when to stop. It does not establish that all yielded dates respect the requested bound." },
  { id := "dates-time-add-overflow", juliaFile := "stdlib/Dates/src/arithmetic.jl"
    juliaFns := ["+(::Time,::Nanosecond)", "Time(::Nanosecond)"]
    statement := "Time addition equals the exact nanosecond sum modulo one 24-hour day."
    source := "types.jl:184-191 (24-hour clock and day modulus); clock arithmetic invariant"
    status := .refuted, prop := ``TimeAdditionClock, thm := some ``timeAdditionClock_refuted
    rprop := some ``TimeAdditionClockReasonable, rweaken := some ``TimeAdditionClockReasonable_weaken,
    rstatus := .proven, rthm := some ``TimeAdditionClockReasonable_proven
    issue := "none found (queries: Time typemax; Time overflow nanosecond); related #50930"
    notes := "Time(1)+Nanosecond(typemax(Int64)) gives 4363145224191 ns; exact modulo-day addition gives 2836854775807 ns." },
  { id := "dates-canonicalize-overflow", juliaFile := "stdlib/Dates/src/periods.jl"
    juliaFns := ["canonicalize(::CompoundPeriod)"]
    statement := "Canonicalizing Year/Month CompoundPeriods preserves their exact number of calendar months."
    source := "periods.jl:208-215 (representation reduction into coarser periods)"
    status := .refuted, prop := ``CanonicalizeMonths, thm := some ``canonicalizeMonths_refuted
    rprop := some ``CanonicalizeMonthsReasonable, rweaken := some ``CanonicalizeMonthsReasonable_weaken,
    rstatus := .proven, rthm := some ``CanonicalizeMonthsReasonable_proven
    issue := "none found (issue and PR queries: canonicalize overflow)"
    notes := "Year(typemax(Int64))+Month(12) canonicalizes to Year(typemin(Int64)); the coarser carry wraps." },
  { id := "dates-rounding-overflow", juliaFile := "stdlib/Dates/src/rounding.jl"
    juliaFns := ["floor(::Date,::Day)", "ceil", "epochdays2date"]
    statement := "For positive Day precision, floor and ceil bracket the input and floor is aligned to the 0000-01-01 epoch."
    source := "rounding.jl:3-5, 187-193, 216-221"
    status := .refuted, prop := ``RoundingBrackets, thm := some ``roundingBrackets_refuted
    rprop := some ``RoundingBracketsReasonable, rweaken := some ``RoundingBracketsReasonable_weaken,
    rstatus := .proven, rthm := some ``RoundingBracketsReasonable_proven
    issue := "none found (queries: Dates rounding overflow; rounding); related #50930"
    notes := "floor(Date(-1),Day(typemax(Int64))) has a huge positive day count, after the input. Its exact lower bound is outside Int64." },
  { id := "dates-round-ties-up", juliaFile := "stdlib/Dates/src/rounding.jl"
    juliaFns := ["round(::Date,::Day)", "ceil", "floorceil"]
    statement := "round chooses its computed floor or ceil and sends equal stored-distance ties to ceil."
    source := "rounding.jl:289-315 (RoundNearestTiesUp)"
    status := .proven, prop := ``RoundTiesUp, thm := some ``roundTiesUp_proven
    notes := "Distances are wrapping Day values, matching the source. Bracketing and mathematically nearest bounds are a separate refuted property." },
  { id := "dates-firstdayofweek", juliaFile := "stdlib/Dates/src/adjusters.jl"
    juliaFns := ["firstdayofweek"]
    statement := "With six days of lower-bound headroom, firstdayofweek is Monday, no later than its input and at most six days earlier."
    source := "adjusters.jl:40-55 (Monday of the week)"
    status := .proven, prop := ``FirstMonday, thm := some ``firstMonday_proven },
  { id := "dates-adjuster-first-match", juliaFile := "stdlib/Dates/src/adjusters.jl"
    juliaFns := ["adjust", "tonext(::Function,...)", "toprev(::Function,...)"]
    statement := "A successful pure-predicate, Day-stepped Date adjuster returns the first matching candidate among its limit tested candidates."
    source := "adjusters.jl:201-207, 435-457 (search, same and step)"
    status := .proven, prop := ``AdjustFirstMatch, thm := some ``adjustFirstMatch_proven
    notes := "tonext/toprev select the initial candidate according to same, then call this loop. DateFunction's discarded type-check call is harmless for pure predicates; effectful predicates are outside the property." },
  { id := "dates-time-normalized", juliaFile := "stdlib/Dates/src/types.jl"
    juliaFns := ["Time(::Nanosecond)", "Time", "validargs(::Type{Time})"]
    statement := "The Time inner constructor returns a nanosecond count in the half-open interval from midnight to one day."
    source := "types.jl:184-191 (24-hour Time), 430-451 (validated parts)"
    status := .proven, prop := ``TimeNormalized, thm := some ``timeNormalized_proven
    notes := "The model also mirrors master's expanded ns field and combined subsecond validation. Release 1.13.2 instead requires ns<1000; both branches were differentially checked." },
  { id := "dates-format-year-loss", juliaFile := "stdlib/Dates/src/io.jl"
    juliaFns := ["format", "parse(Date,...)", "ISODateFormat"]
    statement := "Every date format containing year, month and day can format and parse a Date without loss."
    source := "io.jl:551-562 (ISODateFormat), 782-807 (fixed-width y versus minimum-width Y)"
    status := .refuted, prop := ``FormatRoundtrip, thm := some ``formatRoundtrip_refuted
    rprop := some ``FormatRoundtripReasonable, rweaken := some ``FormatRoundtripReasonable_weaken,
    rstatus := .refuted, rthm := some ``FormatRoundtripReasonable_refuted
    issue := "none found for sign loss (queries: Dates format negative year; format BCE); related #42790 and PR #54535"
    notes := "P3 documentation concern: yyyy-mm-dd drops the sign of year -1. Fixed-width y truncation is explicitly documented, so merely including all fields is insufficient; YYYY preserves the year. Numeric adjacent fields, two-digit years and English month names are modelled." }
]

end JuliaLean.Dates
