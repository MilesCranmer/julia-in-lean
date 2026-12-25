import JuliaLean.Proofs.Search.dates.Helpers
import JuliaLean.Proofs.Search.dates.CalendarConstruct
import JuliaLean.stdlib.Dates.src.accessors
import JuliaLean.Registry.Types

/-!
Construction contracts for the supplied Dates models. Specifications use
mathematical integers and the Gregorian divisibility rule, independently of
the implementation's table lookup and wrapping arithmetic.

Sources: stdlib/Dates/src/types.jl:150-191, 350-355, 368-451;
stdlib/Dates/src/accessors.jl:131-168, 170-180, 237-251.
-/

namespace JuliaLean.Proofs.Search.dates
open JuliaLean JuliaLean.Dates

def ValidCivil (c : Civil) : Prop :=
  1 ≤ c.m.val ∧ c.m.val ≤ 12 ∧ 1 ≤ c.d.val ∧
    c.d.val ≤ specMonthDays c.y.val c.m.val

instance (c : Civil) : Decidable (ValidCivil c) :=
  inferInstanceAs (Decidable (1 ≤ c.m.val ∧ c.m.val ≤ 12 ∧ 1 ≤ c.d.val ∧
    c.d.val ≤ specMonthDays c.y.val c.m.val))

theorem month_table_correct (y m : I) (hm : 1 ≤ m.val ∧ m.val ≤ 12) :
    daysinmonth y m = .ok (i (specMonthDays y.val m.val)) := by
  have hm_cases : m.val = 1 ∨ m.val = 2 ∨ m.val = 3 ∨ m.val = 4 ∨
      m.val = 5 ∨ m.val = 6 ∨ m.val = 7 ∨ m.val = 8 ∨ m.val = 9 ∨
      m.val = 10 ∨ m.val = 11 ∨ m.val = 12 := by omega
  have hl : isleapyear y = decide (GregorianLeap y.val) := by
    by_cases h : GregorianLeap y.val
    · have := (leap_matches_divisibility y).mpr h
      simp [h, this]
    · have : isleapyear y = false := by
        cases h' : isleapyear y
        · rfl
        · exact False.elim (h ((leap_matches_divisibility y).mp h'))
      simp [h, this]
  rcases hm_cases with h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp [daysinmonth, h, specMonthDays, hl] <;>
    split <;> rfl

def DateValidation : Prop := ∀ c : Civil, validDate c = .ok () ↔ ValidCivil c

theorem DateValidation_proven : DateValidation := by
  intro c
  by_cases hm : 1 ≤ c.m.val ∧ c.m.val ≤ 12
  · have htab := month_table_correct c.y c.m hm
    have hb := specMonthDays_bounds c.y.val c.m.val
    have hv : (i (specMonthDays c.y.val c.m.val)).val = specMonthDays c.y.val c.m.val :=
      int64_lit_val _ (by omega)
    have hadd : (i (specMonthDays c.y.val c.m.val) + i 1).val =
        specMonthDays c.y.val c.m.val + 1 := by
      rw [int64_add_val]
      · rw [hv]; rfl
      · change -9223372036854775808 ≤ (i (specMonthDays c.y.val c.m.val)).val + 1 ∧
          (i (specMonthDays c.y.val c.m.val)).val + 1 ≤ 9223372036854775807
        rw [hv]; omega
    have haddLiteral : (i (specMonthDays c.y.val c.m.val + 1)).val =
        specMonthDays c.y.val c.m.val + 1 := int64_lit_val _ (by omega)
    simp only [validDate]
    have hmg : 0 < c.m.val ∧ c.m.val < 13 := by omega
    simp [hmg, htab, hadd, haddLiteral, ValidCivil, hm.1, hm.2]
    omega
  · have hmg : ¬ (0 < c.m.val ∧ c.m.val < 13) := by omega
    simp [validDate, hmg, ValidCivil]
    omega

def DateAcceptsExactlyValid : Prop :=
  ∀ c : Civil, (∃ d, date c = .ok d) ↔ ValidCivil c

theorem DateAcceptsExactlyValid_proven : DateAcceptsExactlyValid := by
  intro c
  constructor
  · rintro ⟨d, hd⟩
    have hv : validDate c = .ok () := by
      cases h : validDate c with
      | error e => simp [date, h] at hd
      | ok u => cases u; rfl
    exact (DateValidation_proven c).mp hv
  · intro hc
    have hv := (DateValidation_proven c).mpr hc
    have hm : ¬ (c.m.val < 1 ∨ c.m.val > 12) := by
      have := hc.1; have := hc.2.1; omega
    simp [date, hv, totaldays, hm]

def DateInvalidFieldRejected : Prop :=
  ∀ c : Civil, (c.m.val < 1 ∨ 12 < c.m.val ∨ c.d.val < 1 ∨ 31 < c.d.val) →
    ∃ e, date c = .error e

theorem DateInvalidFieldRejected_proven : DateInvalidFieldRejected := by
  intro c hc
  have hv : ¬ ValidCivil c := by
    have hb := specMonthDays_bounds c.y.val c.m.val
    intro hv
    rcases hv with ⟨hm1, hm2, hd1, hd2⟩
    omega
  cases h : date c with
  | error e => exact ⟨e, rfl⟩
  | ok d => exact False.elim (hv ((DateAcceptsExactlyValid_proven c).mp ⟨d, h⟩))

def DateAcceptedRoundTrip : Prop :=
  ∀ (c : Civil) (d : I), date c = .ok d → yearmonthday d = c

set_option maxRecDepth 100000 in
theorem DateAcceptedRoundTrip_refuted : ¬ DateAcceptedRoundTrip := by
  intro h
  let c : Civil := ⟨i 9223372036854775807, i 1, i 1⟩
  have hc : date c = .ok (i (-6986704317917493405)) := by decide
  have hn : yearmonthday (i (-6986704317917493405)) ≠ c := by decide
  exact hn (h c _ hc)

/-- The advertised Date extrema are a natural full-domain repair of the
unchecked-constructor contract; no restriction to a particular test corpus. -/
def DateSupportedRoundTrip : Prop :=
  ∀ (c : Civil) (d : I),
    -252522163911150 ≤ c.y.val → c.y.val ≤ 252522163911149 →
    date c = .ok d → yearmonthday d = c

/-- Mirrored accessor, stdlib/Dates/src/accessors.jl:132,168.
```
days(dt::DateTime) = fld(value(dt), 86400000)
yearmonthday(dt::TimeType) = yearmonthday(days(dt))
```
-/
def datetimeCivil (dt : I) : Civil := yearmonthday (qfld dt 86400000)

def midnight : Clock := ⟨i 0, i 0, i 0, i 0, i 0, i 0, .twentyfour⟩

def DateTimeMidnightRoundTrip : Prop :=
  ∀ (c : Civil) (dt : I), datetime c midnight = .ok dt → datetimeCivil dt = c

set_option maxRecDepth 100000 in
theorem DateTimeMidnightRoundTrip_refuted : ¬ DateTimeMidnightRoundTrip := by
  intro h
  let c : Civil := ⟨i 9223372036854775807, i 1, i 1⟩
  have hc : datetime c midnight = .ok (i (-63110016000)) := by decide
  have hn : datetimeCivil (i (-63110016000)) ≠ c := by decide
  exact hn (h c _ hc)

def DateTimeSupportedMidnightRoundTrip : Prop :=
  ∀ (c : Civil) (dt : I),
    -146138511 ≤ c.y.val → c.y.val ≤ 146138512 →
    datetime c midnight = .ok dt → datetimeCivil dt = c

def DateTimeAcceptedCivilValid : Prop :=
  ∀ (c : Civil) (t : Clock) (dt : I), datetime c t = .ok dt → ValidCivil c

theorem DateTimeAcceptedCivilValid_proven : DateTimeAcceptedCivilValid := by
  intro c t dt hd
  have hv : validDate c = .ok () := by
    cases h : validDate c with
    | error e => simp [datetime, validDateTime, h] at hd
    | ok u => cases u; rfl
  exact (DateValidation_proven c).mp hv

def DateTime24HourOnlyMidnight : Prop :=
  ∀ (c : Civil) (t : Clock), validDateTime c t = .ok () →
    t.ampm = .twentyfour → t.h.val = 24 →
    t.mi.val = 0 ∧ t.s.val = 0 ∧ t.ms.val = 0

theorem DateTime24HourOnlyMidnight_proven : DateTime24HourOnlyMidnight := by
  intro c t hv ha hh
  by_cases hn : t.mi.val = 0 ∧ t.s.val = 0 ∧ t.ms.val = 0
  · exact hn
  · simp [validDateTime, ha, hh, hn] at hv
    cases h : validDate c <;> simp [h] at hv

def TimeNeverAccepts24Hour : Prop :=
  ∀ (t : Clock) (release : Bool), t.ampm = .twentyfour → t.h.val = 24 →
    validTime t release = .error (.argumentError "hour")

theorem TimeNeverAccepts24Hour_proven : TimeNeverAccepts24Hour := by
  intro t release ha hh
  simp [validTime, ha, hh]

def TimeOfNsWithinDay : Prop :=
  ∀ n : I, 0 ≤ (timeOfNs n).val ∧ (timeOfNs n).val < 86400000000000

theorem TimeOfNsWithinDay_proven : TimeOfNsWithinDay := by
  intro n
  exact qmod_bounds_of_pos n 86400000000000 (by decide) (by decide)

def TimeConstructorWithinDay : Prop :=
  ∀ (t : Clock) (release : Bool) (n : I), time t release = .ok n →
    0 ≤ n.val ∧ n.val < 86400000000000

theorem TimeConstructorWithinDay_proven : TimeConstructorWithinDay := by
  intro t release n ht
  unfold time at ht
  cases hv : validTime t release with
  | error e => simp [hv] at ht
  | ok u =>
    cases u
    simp [hv] at ht
    subst n
    exact TimeOfNsWithinDay_proven _

def TimeNormalizationIdempotent : Prop :=
  ∀ n : I, timeOfNs (timeOfNs n) = timeOfNs n

theorem TimeNormalizationIdempotent_proven : TimeNormalizationIdempotent := by
  intro n
  apply Subtype.ext
  simp only [timeOfNs, qmod_val_of_pos _ _ (by decide : (0 : Int) < 86400000000000)
    (by decide : (86400000000000 : Int) ≤ 9223372036854775807)]
  exact Int.emod_emod _ _

def AdjustedHourBounded : Prop :=
  ∀ (h : I) (a : AMPM),
    (if a = .twentyfour then 0 ≤ h.val ∧ h.val < 24
      else 1 ≤ h.val ∧ h.val ≤ 12) →
    0 ≤ (adjusthour h a).val ∧ (adjusthour h a).val < 24

theorem AdjustedHourBounded_proven : AdjustedHourBounded := by
  intro h a hh
  cases a
  · change 1 ≤ h.val ∧ h.val ≤ 12 at hh
    by_cases he : h.val = 12
    · simp [adjusthour, he]
    · simp [adjusthour, he]
      omega
  · change 1 ≤ h.val ∧ h.val ≤ 12 at hh
    by_cases he : h.val < 12
    · have hb : (h + i 12).val = h.val + 12 := by
        apply int64_add_val
        change -9223372036854775808 ≤ h.val + 12 ∧ h.val + 12 ≤ 9223372036854775807
        omega
      simp [adjusthour, he, hb]
      omega
    · simp [adjusthour, he]
      omega
  · simpa [adjusthour] using hh

def TimeFullFractionAccepted : Prop :=
  ∀ ns : I, 0 ≤ ns.val → ns.val < 1000000000 →
    validTime ⟨i 0, i 0, i 0, i 0, i 0, ns, .twentyfour⟩ false = .ok ()

theorem TimeFullFractionAccepted_proven : TimeFullFractionAccepted := by
  intro ns hlo hhi
  have hn : -1 < ns.val := by omega
  have hz : i 1000000 * i 0 + i 1000 * i 0 = i 0 := by decide
  simp [validTime, hz, hn, hhi]

/-- Admissibility uses exact subsecond arithmetic, rather than the model's
wrapping sum. The release parameter selects the documented pre-1.14 rule. -/
def ValidTimeFields (t : Clock) (release : Bool) : Prop :=
  (if t.ampm = .twentyfour then 0 ≤ t.h.val ∧ t.h.val < 24
   else 1 ≤ t.h.val ∧ t.h.val ≤ 12) ∧
  (0 ≤ t.mi.val ∧ t.mi.val < 60) ∧ (0 ≤ t.s.val ∧ t.s.val < 60) ∧
  (0 ≤ t.ms.val ∧ t.ms.val < 1000) ∧ (0 ≤ t.us.val ∧ t.us.val < 1000) ∧
  (0 ≤ t.ns.val ∧ t.ns.val < (if release then 1000 else 1000000000)) ∧
  (release = true ∨ 1000000*t.ms.val + 1000*t.us.val + t.ns.val < 1000000000)

def TimeValidation : Prop :=
  ∀ (t : Clock) (release : Bool), validTime t release = .ok () ↔ ValidTimeFields t release

theorem subsecond_sum_exact (t : Clock)
    (hms : 0 ≤ t.ms.val ∧ t.ms.val < 1000)
    (hus : 0 ≤ t.us.val ∧ t.us.val < 1000)
    (hns : 0 ≤ t.ns.val ∧ t.ns.val < 1000000000) :
    (i 1000000*t.ms + i 1000*t.us + t.ns).val =
      1000000*t.ms.val + 1000*t.us.val + t.ns.val := by
  have hm : (i 1000000*t.ms).val = 1000000*t.ms.val := by
    apply int64_mul_val
    change -9223372036854775808 ≤ 1000000*t.ms.val ∧
      1000000*t.ms.val ≤ 9223372036854775807
    omega
  have hu : (i 1000*t.us).val = 1000*t.us.val := by
    apply int64_mul_val
    change -9223372036854775808 ≤ 1000*t.us.val ∧
      1000*t.us.val ≤ 9223372036854775807
    omega
  have hmu : (i 1000000*t.ms + i 1000*t.us).val =
      1000000*t.ms.val + 1000*t.us.val := by
    rw [int64_add_val, hm, hu]
    rw [hm, hu]; omega
  rw [int64_add_val, hmu]
  rw [hmu]; omega

@[simp] theorem validation_bind_ite {α β : Type} (p : Prop) [Decidable p]
    (x y : Jl α) (f : α → Jl β) :
    ((if p then x else y) >>= f) = (if p then x >>= f else y >>= f) := by
  by_cases hp : p <;> simp [hp]

@[simp] theorem validation_map_ite {α β : Type} (p : Prop) [Decidable p]
    (x y : Jl α) (f : α → β) :
    f <$> (if p then x else y) = (if p then f <$> x else f <$> y) := by
  by_cases hp : p <;> simp [hp]

@[simp] theorem validation_error_ite {α : Type} (p : Prop) [Decidable p]
    (e : JlError) (rest : Jl α) (v : α) :
    (if p then Except.error e else rest) = .ok v ↔ ¬ p ∧ rest = .ok v := by
  by_cases hp : p <;> simp [hp]

theorem TimeValidation_proven : TimeValidation := by
  intro t release
  cases release with
  | false =>
    by_cases hms : 0 ≤ t.ms.val ∧ t.ms.val < 1000
    · by_cases hus : 0 ≤ t.us.val ∧ t.us.val < 1000
      · by_cases hns : 0 ≤ t.ns.val ∧ t.ns.val < 1000000000
        · have hsum := subsecond_sum_exact t hms hus hns
          cases ha : t.ampm <;>
            simp [validTime, ValidTimeFields, ha, hsum] <;> omega
        · cases ha : t.ampm <;>
            simp [validTime, ValidTimeFields, ha] <;> omega
      · cases ha : t.ampm <;>
          simp [validTime, ValidTimeFields, ha] <;> omega
    · cases ha : t.ampm <;>
        simp [validTime, ValidTimeFields, ha] <;> omega
  | true =>
    cases ha : t.ampm <;>
      simp [validTime, ValidTimeFields, ha] <;> omega

def ValidDateTimeFields (c : Civil) (t : Clock) : Prop :=
  ValidCivil c ∧
  (if t.ampm = .twentyfour then
    (0 ≤ t.h.val ∧ t.h.val < 24) ∨
      (t.h.val = 24 ∧ t.mi.val = 0 ∧ t.s.val = 0 ∧ t.ms.val = 0)
   else 1 ≤ t.h.val ∧ t.h.val ≤ 12) ∧
  (0 ≤ t.mi.val ∧ t.mi.val < 60) ∧
  (0 ≤ t.s.val ∧ t.s.val < 60) ∧
  (0 ≤ t.ms.val ∧ t.ms.val < 1000)

instance (c : Civil) (t : Clock) : Decidable (ValidDateTimeFields c t) := by
  unfold ValidDateTimeFields
  infer_instance

def DateTimeValidation : Prop :=
  ∀ (c : Civil) (t : Clock), validDateTime c t = .ok () ↔ ValidDateTimeFields c t

theorem DateTimeValidation_proven : DateTimeValidation := by
  intro c t
  cases hv : validDate c with
  | error e =>
    have hc : ¬ ValidCivil c := by
      intro hc
      have h := (DateValidation_proven c).mpr hc
      simp [hv] at h
    simp [validDateTime, hv, ValidDateTimeFields, hc]
  | ok u =>
    cases u
    have hc := (DateValidation_proven c).mp hv
    cases ha : t.ampm <;>
      simp [validDateTime, hv, ValidDateTimeFields, hc, ha] <;> omega

def civilHour (t : Clock) : Int :=
  if t.ampm = .twentyfour then t.h.val
  else if t.ampm = .am then t.h.val % 12 else t.h.val % 12 + 12

def TimeConstructionExact : Prop :=
  ∀ (t : Clock) (release : Bool) (n : I), time t release = .ok n →
    n.val = t.ns.val + 1000*t.us.val + 1000000*t.ms.val + 1000000000*t.s.val +
      60000000000*t.mi.val + 3600000000000*civilHour t

theorem adjusted_hour_spec (t : Clock)
    (hh : if t.ampm = .twentyfour then 0 ≤ t.h.val ∧ t.h.val < 24
      else 1 ≤ t.h.val ∧ t.h.val ≤ 12) :
    (adjusthour t.h t.ampm).val = civilHour t := by
  cases ha : t.ampm
  · simp [ha] at hh
    by_cases he : t.h.val = 12
    · simp [adjusthour, civilHour, ha, he]
    · have hr : t.h.val % 12 = t.h.val := Int.emod_eq_of_lt (by omega) (by omega)
      simp [adjusthour, civilHour, ha, he, hr]
  · simp [ha] at hh
    by_cases he : t.h.val < 12
    · have hr : t.h.val % 12 = t.h.val := Int.emod_eq_of_lt (by omega) he
      have hs : (t.h + i 12).val = t.h.val + 12 := by
        apply int64_add_val
        change -9223372036854775808 ≤ t.h.val + 12 ∧ t.h.val + 12 ≤ 9223372036854775807
        omega
      simp [adjusthour, civilHour, ha, he, hr, hs]
    · have ht : t.h.val = 12 := by omega
      simp [adjusthour, civilHour, ha, he, ht]
  · simp [adjusthour, civilHour, ha]

theorem clock_sum_exact (t : Clock) (h : I)
    (hh : 0 ≤ h.val ∧ h.val < 24)
    (hmi : 0 ≤ t.mi.val ∧ t.mi.val < 60)
    (hs : 0 ≤ t.s.val ∧ t.s.val < 60)
    (hms : 0 ≤ t.ms.val ∧ t.ms.val < 1000)
    (hus : 0 ≤ t.us.val ∧ t.us.val < 1000)
    (hns : 0 ≤ t.ns.val ∧ t.ns.val < 1000000000) :
    (t.ns + i 1000*t.us + i 1000000*t.ms + i 1000000000*t.s +
      i 60000000000*t.mi + i 3600000000000*h).val =
    t.ns.val + 1000*t.us.val + 1000000*t.ms.val + 1000000000*t.s.val +
      60000000000*t.mi.val + 3600000000000*h.val := by
  change wrapInt .i64
    (wrapInt .i64
      (wrapInt .i64
        (wrapInt .i64
          (wrapInt .i64 (t.ns.val + wrapInt .i64 (1000*t.us.val)) +
            wrapInt .i64 (1000000*t.ms.val)) +
          wrapInt .i64 (1000000000*t.s.val)) +
        wrapInt .i64 (60000000000*t.mi.val)) +
      wrapInt .i64 (3600000000000*h.val)) = _
  simp [wrapInt, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]
  omega

theorem TimeConstructionExact_proven : TimeConstructionExact := by
  intro t release n hn
  have hv : validTime t release = .ok () := by
    cases h : validTime t release with
    | error e => simp [time, h] at hn
    | ok u => cases u; rfl
  have hf := (TimeValidation_proven t release).mp hv
  rcases hf with ⟨hh, hmi, hs, hms, hus, hns, hsub⟩
  have hn9 : 0 ≤ t.ns.val ∧ t.ns.val < 1000000000 := by
    cases release <;> simp_all <;> omega
  have hsub9 : 1000000*t.ms.val + 1000*t.us.val + t.ns.val < 1000000000 := by
    cases release <;> simp_all <;> omega
  have hhour := AdjustedHourBounded_proven t.h t.ampm hh
  have hclock := clock_sum_exact t (adjusthour t.h t.ampm) hhour hmi hs hms hus hn9
  have hnorm :
      0 ≤ (t.ns + i 1000*t.us + i 1000000*t.ms + i 1000000000*t.s +
        i 60000000000*t.mi + i 3600000000000*adjusthour t.h t.ampm).val ∧
      (t.ns + i 1000*t.us + i 1000000*t.ms + i 1000000000*t.s +
        i 60000000000*t.mi + i 3600000000000*adjusthour t.h t.ampm).val < 86400000000000 := by
    rw [hclock]; omega
  have heq : n = timeOfNs (t.ns + i 1000*t.us + i 1000000*t.ms + i 1000000000*t.s +
      i 60000000000*t.mi + i 3600000000000*adjusthour t.h t.ampm) := by
    simpa [time, hv] using hn.symm
  rw [heq]
  change (qmod _ 86400000000000).val = _
  rw [qmod_val_of_pos _ _ (by decide) (by decide), Int.emod_eq_of_lt hnorm.1 hnorm.2,
    hclock, adjusted_hour_spec t hh]

def DateTime24EqualsFollowingMidnight : Prop :=
  ∀ (c : Civil) (d : I), datetime c midnight = .ok d →
    datetime c ⟨i 24, i 0, i 0, i 0, i 0, i 0, .twentyfour⟩ = .ok (d + i 86400000)

theorem DateTime24EqualsFollowingMidnight_proven : DateTime24EqualsFollowingMidnight := by
  intro c d hd
  cases hv : validDate c with
  | error e => simp [datetime, validDateTime, hv] at hd
  | ok u =>
    cases u
    cases ht : totaldays c with
    | error e => simp [datetime, validDateTime, midnight, hv, ht] at hd
    | ok r =>
      simp [datetime, validDateTime, midnight, adjusthour, hv, ht] at hd ⊢
      subst d
      apply Subtype.ext
      have h60 : i 60 * i 0 = i 0 := by decide
      have h3600 : i 3600 * i 0 = i 0 := by decide
      have h24 : i 3600 * i 24 = i 86400 := by decide
      rw [h60, h3600, h24]
      simp only [int64_zero_add]
      change wrapInt .i64 (1000 * wrapInt .i64 (86400 + wrapInt .i64 (86400*r.val))) =
        wrapInt .i64 (wrapInt .i64 (1000 * wrapInt .i64 (86400*r.val)) + 86400000)
      simp [wrapInt, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]
      omega

theorem DateSupportedRoundTrip_proven : DateSupportedRoundTrip := by
  intro c d hylo hyhi hd
  have hc := (DateAcceptsExactlyValid_proven c).mp ⟨d, hd⟩
  have hv := (DateValidation_proven c).mpr hc
  have ht := CalendarConstruct.totaldays_formula c ⟨hylo,hyhi⟩ ⟨hc.1,hc.2.1⟩
  have he : i (CalendarMath.marchDays (CalendarInverse.shiftedYear c.y.val c.m.val)
      (CalendarInverse.monthOffset c.m.val+c.d.val)-306) = d := by
    simpa [date, hv, ht] using hd
  rw [← he]
  exact CalendarConstruct.civil_formula_inverse c ⟨hylo,hyhi⟩
    ⟨hc.1,hc.2.1⟩ ⟨hc.2.2.1,hc.2.2.2⟩

theorem DateTimeSupportedMidnightRoundTrip_proven : DateTimeSupportedMidnightRoundTrip := by
  intro c dt hylo hyhi hdt
  have hc := DateTimeAcceptedCivilValid_proven c midnight dt hdt
  have hv := (DateValidation_proven c).mpr hc
  have hyDate : -252522163911150 ≤ c.y.val ∧ c.y.val ≤ 252522163911149 := by omega
  have ht := CalendarConstruct.totaldays_formula c hyDate ⟨hc.1,hc.2.1⟩
  let n := CalendarMath.marchDays (CalendarInverse.shiftedYear c.y.val c.m.val)
    (CalendarInverse.monthOffset c.m.val+c.d.val)-306
  have hmonthOffset : 0 ≤ CalendarInverse.monthOffset c.m.val ∧
      CalendarInverse.monthOffset c.m.val ≤ 337 := by
    have hm := CalendarInverse.month_cases c.m.val ⟨hc.1,hc.2.1⟩
    rcases hm with h | h | h | h | h | h | h | h | h | h | h | h <;>
      simp [CalendarInverse.monthOffset, h]
  have hdayBounds := specMonthDays_bounds c.y.val c.m.val
  have hdBounds : 1 ≤ c.d.val ∧ c.d.val ≤ 31 := by
    have := hc.2.2.1
    have := hc.2.2.2
    omega
  have hzBounds : -146138512 ≤ CalendarInverse.shiftedYear c.y.val c.m.val ∧
      CalendarInverse.shiftedYear c.y.val c.m.val ≤ 146138512 := by
    unfold CalendarInverse.shiftedYear
    split <;> omega
  have hnBounds : -60000000000 ≤ n ∧ n ≤ 60000000000 := by
    dsimp [n, CalendarMath.marchDays]
    omega
  have h86400 : i 86400 * i n = i (86400*n) := by
    apply Subtype.ext
    change wrapInt .i64 (86400*(i n).val) = wrapInt .i64 (86400*n)
    rw [int64_lit_val n (by omega)]
  have h1000 : i 1000 * i (86400*n) = i (86400000*n) := by
    apply Subtype.ext
    change wrapInt .i64 (1000*(i (86400*n)).val) = wrapInt .i64 (86400000*n)
    rw [int64_lit_val (86400*n) (by omega)]
    congr 1
    omega
  have h60 : i 60 * i 0 = i 0 := by decide
  have h3600 : i 3600 * i 0 = i 0 := by decide
  have he : i (86400000*n) = dt := by
    simpa [datetime, validDateTime, midnight, hv, ht, adjusthour,
      h60, h3600, h86400, h1000, n] using hdt
  have hfloor : qfld (i (86400000*n)) 86400000 = i n := by
    rw [CalendarBridge.literal_fld _ _ (by omega)]
    congr 1
    omega
  rw [← he]
  unfold datetimeCivil
  rw [hfloor]
  exact CalendarConstruct.civil_formula_inverse c hyDate
    ⟨hc.1,hc.2.1⟩ ⟨hc.2.2.1,hc.2.2.2⟩

def DateAcceptedRoundTripReasonable : Prop :=
  ∀ (c : Civil) (d : I),
    JuliaLean.Reasonable.ReasonableJInt c.y →
    JuliaLean.Reasonable.ReasonableJInt c.m →
    JuliaLean.Reasonable.ReasonableJInt c.d →
    date c = .ok d → yearmonthday d = c

theorem DateAcceptedRoundTripReasonable_weaken :
    DateAcceptedRoundTrip → DateAcceptedRoundTripReasonable :=
  fun h c d _ _ _ => h c d

theorem DateAcceptedRoundTripReasonable_proven : DateAcceptedRoundTripReasonable := by
  intro c d hy hm hd h
  have hb := reasonable_int64_bounds c.y hy
  exact DateSupportedRoundTrip_proven c d (by omega) (by omega) h

def DateTimeMidnightRoundTripReasonable : Prop :=
  ∀ (c : Civil) (dt : I),
    JuliaLean.Reasonable.ReasonableJInt c.y →
    JuliaLean.Reasonable.ReasonableJInt c.m →
    JuliaLean.Reasonable.ReasonableJInt c.d →
    datetime c midnight = .ok dt → datetimeCivil dt = c

theorem DateTimeMidnightRoundTripReasonable_weaken :
    DateTimeMidnightRoundTrip → DateTimeMidnightRoundTripReasonable :=
  fun h c dt _ _ _ => h c dt

theorem DateTimeMidnightRoundTripReasonable_refuted : ¬ DateTimeMidnightRoundTripReasonable := by
  intro h
  let c : Civil := ⟨i 300000000, i 1, i 1⟩
  let dt := i (-8979658505245551616)
  have hc : datetime c midnight = .ok dt := by decide +kernel
  have hn : datetimeCivil dt ≠ c := by decide +kernel
  exact hn (h c dt (by decide +kernel) (by decide +kernel) (by decide +kernel) hc)

def entries : List Registry.Entry := [
  { id := "dates-datetime-validation", juliaFile := "stdlib/Dates/src/types.jl",
    juliaFns := ["validargs(DateTime, ...)"],
    statement := "DateTime validation agrees exactly with Gregorian civil validity, clock bounds, and the exceptional 24:00 midnight rule.",
    source := "types.jl:383-396", status := .proven,
    prop := ``DateTimeValidation, thm := some ``DateTimeValidation_proven },
  { id := "dates-constructor-validation", juliaFile := "stdlib/Dates/src/types.jl",
    juliaFns := ["validargs(Date, ...)"],
    statement := "Date validation agrees with the independent Gregorian calendar specification.",
    source := "types.jl:350-355,412-415; ISOCalendar proleptic Gregorian contract",
    status := .proven, prop := ``DateValidation, thm := some ``DateValidation_proven },
  { id := "dates-constructor-acceptance", juliaFile := "stdlib/Dates/src/types.jl",
    juliaFns := ["Date"], statement := "Construction succeeds exactly for valid civil fields.",
    source := "types.jl:401-415", status := .proven,
    prop := ``DateAcceptsExactlyValid, thm := some ``DateAcceptsExactlyValid_proven },
  { id := "dates-constructor-invalid-field", juliaFile := "stdlib/Dates/src/types.jl",
    juliaFns := ["Date"], statement := "Months outside 1..12 and days outside 1..31 are rejected.",
    source := "types.jl:412-415", status := .proven,
    prop := ``DateInvalidFieldRejected, thm := some ``DateInvalidFieldRejected_proven },
  { id := "dates-constructor-roundtrip", juliaFile := "stdlib/Dates/src/types.jl",
    juliaFns := ["Date", "yearmonthday"],
    statement := "Every successfully constructed date yields its input civil fields.",
    source := "types.jl:401-409; accessors.jl:237-251 accessor consistency invariant",
    status := .refuted, refutationEvidence := .runtime,
    prop := ``DateAcceptedRoundTrip, thm := some ``DateAcceptedRoundTrip_refuted,
    rprop := some ``DateAcceptedRoundTripReasonable, rweaken := some ``DateAcceptedRoundTripReasonable_weaken,
    rstatus := .proven, rthm := some ``DateAcceptedRoundTripReasonable_proven,
    issue := "not searched", notes := "Int64 maximum year is accepted but accessors overflow; outside advertised Date extrema." },
  { id := "dates-constructor-supported-roundtrip", juliaFile := "stdlib/Dates/src/types.jl",
    juliaFns := ["Date", "yearmonthday"], statement := "Date construction/accessors round-trip within advertised year extrema.",
    source := "types.jl:738-739; accessors.jl:237-251", status := .proven,
    prop := ``DateSupportedRoundTrip, thm := some ``DateSupportedRoundTrip_proven },
  { id := "dates-datetime-midnight-roundtrip", juliaFile := "stdlib/Dates/src/types.jl",
    juliaFns := ["DateTime", "yearmonthday"], statement := "Every successfully constructed midnight DateTime retains the input civil fields.",
    source := "types.jl:368-380; accessors.jl:132,168,237-251",
    status := .refuted, refutationEvidence := .runtime,
    prop := ``DateTimeMidnightRoundTrip, thm := some ``DateTimeMidnightRoundTrip_refuted,
    rprop := some ``DateTimeMidnightRoundTripReasonable, rweaken := some ``DateTimeMidnightRoundTripReasonable_weaken,
    rstatus := .refuted, rthm := some ``DateTimeMidnightRoundTripReasonable_refuted,
    issue := "duplicate of JuliaLang/julia#50981; see bugs/dates-constructor-overflow.yaml",
    notes := "Int64 maximum year wraps. The reasonable tier also fails at year 300000000; fixed-point overflow is explicitly documented in types.jl:150-170." },
  { id := "dates-datetime-supported-roundtrip", juliaFile := "stdlib/Dates/src/types.jl",
    juliaFns := ["DateTime", "yearmonthday"], statement := "Midnight DateTime construction/accessors round-trip within advertised year extrema.",
    source := "types.jl:736-737; accessors.jl:132,168", status := .proven,
    prop := ``DateTimeSupportedMidnightRoundTrip,
    thm := some ``DateTimeSupportedMidnightRoundTrip_proven },
  { id := "dates-datetime-civil-valid", juliaFile := "stdlib/Dates/src/types.jl",
    juliaFns := ["DateTime"], statement := "Successful DateTime construction requires a valid Gregorian civil input.",
    source := "types.jl:374-396", status := .proven,
    prop := ``DateTimeAcceptedCivilValid, thm := some ``DateTimeAcceptedCivilValid_proven },
  { id := "dates-datetime-24-midnight", juliaFile := "stdlib/Dates/src/types.jl",
    juliaFns := ["DateTime"], statement := "A successful 24-hour-clock hour-24 input has zero minute, second, and millisecond.",
    source := "types.jl:387-389", status := .proven,
    prop := ``DateTime24HourOnlyMidnight, thm := some ``DateTime24HourOnlyMidnight_proven },
  { id := "dates-time-24-rejected", juliaFile := "stdlib/Dates/src/types.jl",
    juliaFns := ["Time"], statement := "Time rejects hour 24 in 24-hour clock mode.",
    source := "types.jl:437-439", status := .proven,
    prop := ``TimeNeverAccepts24Hour, thm := some ``TimeNeverAccepts24Hour_proven },
  { id := "dates-time-within-day", juliaFile := "stdlib/Dates/src/types.jl",
    juliaFns := ["Time(::Nanosecond)"], statement := "Every Int64 nanosecond input normalizes to a time within one day.",
    source := "types.jl:183-191", status := .proven,
    prop := ``TimeOfNsWithinDay, thm := some ``TimeOfNsWithinDay_proven },
  { id := "dates-time-constructor-within-day", juliaFile := "stdlib/Dates/src/types.jl",
    juliaFns := ["Time"], statement := "Every successful Time constructor has a nanosecond count within one day.",
    source := "types.jl:183-191,420-451", status := .proven,
    prop := ``TimeConstructorWithinDay, thm := some ``TimeConstructorWithinDay_proven },
  { id := "dates-time-normalization-idempotent", juliaFile := "stdlib/Dates/src/types.jl",
    juliaFns := ["Time(::Nanosecond)"], statement := "Normalizing a time twice has the same result as normalizing once.",
    source := "types.jl:183-191; representation invariant", status := .proven,
    prop := ``TimeNormalizationIdempotent, thm := some ``TimeNormalizationIdempotent_proven },
  { id := "dates-time-adjusted-hour-bounded", juliaFile := "stdlib/Dates/src/types.jl",
    juliaFns := ["Time", "DateTime", "adjusthour"], statement := "Valid 12-hour and 24-hour input hours normalize to 0..23.",
    source := "types.jl:358-364", status := .proven,
    prop := ``AdjustedHourBounded, thm := some ``AdjustedHourBounded_proven },
  { id := "dates-time-full-fraction", juliaFile := "stdlib/Dates/src/types.jl",
    juliaFns := ["Time"], statement := "The current Time constructor accepts a nanosecond-only fraction throughout 0..999999999.",
    source := "types.jl:420-451 (Julia 1.14 compatibility note)", status := .proven,
    prop := ``TimeFullFractionAccepted, thm := some ``TimeFullFractionAccepted_proven },
  { id := "dates-time-validation", juliaFile := "stdlib/Dates/src/types.jl",
    juliaFns := ["Time", "validargs(Time, ...)"], statement := "Time validation agrees with exact bounds on every clock field and the combined subsecond.",
    source := "types.jl:420-451", status := .proven, prop := ``TimeValidation,
    thm := some ``TimeValidation_proven },
  { id := "dates-time-construction-exact", juliaFile := "stdlib/Dates/src/types.jl",
    juliaFns := ["Time"], statement := "A successful field constructor has exactly the specified nanosecond count, including AM/PM conversion.",
    source := "types.jl:183-191,420-451", status := .proven, prop := ``TimeConstructionExact,
    thm := some ``TimeConstructionExact_proven },
  { id := "dates-datetime-24-next-midnight", juliaFile := "stdlib/Dates/src/types.jl",
    juliaFns := ["DateTime"], statement := "DateTime hour 24 with zero smaller fields equals midnight plus one day.",
    source := "types.jl:374-389", status := .proven, prop := ``DateTime24EqualsFollowingMidnight,
    thm := some ``DateTime24EqualsFollowingMidnight_proven }
]

end JuliaLean.Proofs.Search.dates
