import JuliaLean.Proofs.Search.dates.Rounding
import JuliaLean.Proofs.Search.dates.RoundingFixedModel
import JuliaLean.Proofs.Search.dates.Constructors

/-! Missing fixed-unit rounding methods, specialized directly from the pinned
source. Conversions are checked before rounding, as in the current source. -/

namespace JuliaLean.Proofs.Search.dates.RoundingFixed
open JuliaLean JuliaLean.Dates JuliaLean.Registry
open JuliaLean.Reasonable

theorem roundTime_floor_ceil (d : I) (u : TimeUnit) (p : I) :
    roundTime d u p = (do
      let f ← floorTime d u p
      let c ← ceilTime d u p
      pure (if d - f < c - d then f else c)) := by
  unfold roundTime ceilTime
  cases hf : floorTime d u p with
  | error e => simp
  | ok f =>
    by_cases hd : d = f
    · simp [hd]
    · cases hq : toNanoseconds u p <;> simp [hd, hq]

def FixedPrecisionRejected : Prop :=
  ∀ (d p : I) (u : TimeUnit), p.val < 1 →
    floorTime d u p = .error (.domainError "precision") ∧
    ceilTime d u p = .error (.domainError "precision") ∧
    roundTime d u p = .error (.domainError "precision") ∧
    floorDateTime d u p = .error (.domainError "precision") ∧
    ceilDateTime d u p = .error (.domainError "precision") ∧
    roundDateTime d u p = .error (.domainError "precision") ∧
    floorWeek d p = .error (.domainError "precision")

theorem fixedPrecisionRejected : FixedPrecisionRejected := by
  intro d p u hp
  simp [floorTime, ceilTime, roundTime, floorDateTime, ceilDateTime,
    roundDateTime, floorWeek, hp]

def TimeResultWithinDay : Prop :=
  ∀ (d p out : I) (u : TimeUnit),
    (floorTime d u p = .ok out ∨ ceilTime d u p = .ok out ∨
      roundTime d u p = .ok out) → 0 ≤ out.val ∧ out.val < 86400000000000

/-- Linear order floor bound for a normalized clock input. -/
def TimeFloorBound : Prop :=
  ∀ (d p out : I) (u : TimeUnit),
    0 ≤ d.val → d.val < 86400000000000 → 0 < p.val →
    floorTime d u p = .ok out → out ≤ d

/-- Linear order ceiling bound. Time's documented 24-hour normalization makes
    this full-domain extension of the generic ceiling contract fail at midnight. -/
def TimeCeilBound : Prop :=
  ∀ (d p out : I) (u : TimeUnit),
    0 ≤ d.val → d.val < 86400000000000 → 0 < p.val →
    ceilTime d u p = .ok out → d ≤ out

theorem scaleUpChecked_positive (p q : I) (factor : Int)
    (hp : 0 < p.val) (hf : 0 < factor) (hfmax : factor ≤ 9223372036854775807)
    (h : scaleUpChecked p factor = .ok q) : q.val = p.val * factor ∧ 0 < q.val := by
  unfold scaleUpChecked at h
  dsimp only at h
  split at h
  next hg =>
    have he : p * i factor = q := by simpa using h
    have hmulpos : 0 < p.val * factor := Int.mul_pos hp hf
    have hmulmax : p.val * factor ≤ 9223372036854775807 := by
      apply (Int.le_ediv_iff_mul_le hf).mp
      simpa [Int.tdiv_eq_ediv_of_nonneg (show (0 : Int) ≤ 9223372036854775807 by decide)] using hg.2
    have hfv : (i factor).val = factor := int64_lit_val factor (by omega)
    have hqv : q.val = p.val * factor := by
      rw [← he, int64_mul_val p (i factor) (by rw [hfv]; omega), hfv]
    exact ⟨hqv, by omega⟩
  next hg => simp at h

theorem toNanoseconds_positive (p q : I) (u : TimeUnit)
    (hp : 0 < p.val) (hq : toNanoseconds u p = .ok q) : 0 < q.val := by
  cases u with
  | hour => exact (scaleUpChecked_positive p q 3600000000000 hp (by decide) (by decide) hq).2
  | minute => exact (scaleUpChecked_positive p q 60000000000 hp (by decide) (by decide) hq).2
  | second => exact (scaleUpChecked_positive p q 1000000000 hp (by decide) (by decide) hq).2
  | millisecond => exact (scaleUpChecked_positive p q 1000000 hp (by decide) (by decide) hq).2
  | microsecond => exact (scaleUpChecked_positive p q 1000 hp (by decide) (by decide) hq).2
  | nanosecond =>
    have he : p = q := by simpa [toNanoseconds] using hq
    simpa [← he] using hp

theorem timeFloorBound : TimeFloorBound := by
  intro d p out u hdlo hdhi hp h
  have hp' : ¬ p.val < 1 := by omega
  cases hq : toNanoseconds u p with
  | error e => simp [floorTime, hp', hq] at h
  | ok q =>
    have hqp := toNanoseconds_positive p q u hp hq
    have hqb := int64_bounds q
    let rem := qmod d q.val
    have hr := qmod_bounds_of_pos d q.val hqp hqb.2
    have hrlo : 0 ≤ rem.val := hr.1
    have hrhi : rem.val < q.val := hr.2
    have hrle : rem.val ≤ d.val := by
      by_cases hdq : d.val < q.val
      · dsimp [rem]
        rw [qmod_val_of_pos d q.val hqp hqb.2, Int.emod_eq_of_lt hdlo hdq]
        exact Int.le_refl _
      · omega
    have hs : (d - rem).val = d.val - rem.val := int64_sub_val d rem (by omega)
    have ht : (timeOfNs (d - rem)).val = d.val - rem.val := by
      unfold timeOfNs
      rw [qmod_val_of_pos (d - rem) 86400000000000 (by decide) (by decide), hs,
        Int.emod_eq_of_lt (by omega) (by omega)]
    have he : timeOfNs (d - rem) = out := by simpa [floorTime, hp', hq] using h
    change out.val ≤ d.val
    rw [← he, ht]
    omega

set_option maxRecDepth 100000 in
theorem timeCeilBound_refuted : ¬ TimeCeilBound := by
  intro h
  have hb := h (i 82800000000000) (i 24) (i 0) .hour
    (by decide) (by decide) (by decide) (by decide)
  exact (by decide : ¬ i 82800000000000 ≤ i 0) hb

def TimeCeilBoundReasonable : Prop :=
  ∀ (d p out : I) (u : TimeUnit), ReasonableJInt d → ReasonableJInt p →
    0 ≤ d.val → d.val < 86400000000000 → 0 < p.val →
    ceilTime d u p = .ok out → d ≤ out

theorem TimeCeilBoundReasonable_weaken : TimeCeilBound → TimeCeilBoundReasonable :=
  fun h d p out u _ _ => h d p out u

theorem TimeCeilBoundReasonable_refuted : ¬ TimeCeilBoundReasonable := by
  intro h
  have he : ceilTime (i 1) .hour (i 24) = .ok (i 0) := by decide +kernel
  exact (by decide +kernel : ¬ i 1 ≤ i 0)
    (h (i 1) (i 24) (i 0) .hour (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) he)

theorem timeOfNs_bounds (d : I) :
    0 ≤ (timeOfNs d).val ∧ (timeOfNs d).val < 86400000000000 :=
  qmod_bounds_of_pos d 86400000000000 (by decide) (by decide)

theorem floorTime_bounds (d p out : I) (u : TimeUnit)
    (h : floorTime d u p = .ok out) : 0 ≤ out.val ∧ out.val < 86400000000000 := by
  unfold floorTime at h
  split at h
  · simp at h
  · cases hq : toNanoseconds u p with
    | error e => simp [hq] at h
    | ok q =>
      have he : timeOfNs (d - qmod d q.val) = out := by simpa [hq] using h
      rw [← he]
      exact timeOfNs_bounds _

theorem ceilTime_bounds (d p out : I) (u : TimeUnit)
    (h : ceilTime d u p = .ok out) : 0 ≤ out.val ∧ out.val < 86400000000000 := by
  unfold ceilTime at h
  cases hf : floorTime d u p with
  | error e => simp [hf] at h
  | ok f =>
    simp only [hf, jl_bind_ok] at h
    split at h
    next hd =>
      have he : f = out := by simpa using h
      subst out
      exact floorTime_bounds d p f u hf
    next hd =>
      cases hq : toNanoseconds u p with
      | error e => simp [hq] at h
      | ok q =>
        have he : timeOfNs (f + q) = out := by simpa [hq] using h
        rw [← he]
        exact timeOfNs_bounds _

theorem timeResultWithinDay : TimeResultWithinDay := by
  intro d p out u h
  rcases h with h | h | h
  · exact floorTime_bounds d p out u h
  · exact ceilTime_bounds d p out u h
  · rw [roundTime_floor_ceil] at h
    cases hf : floorTime d u p with
    | error e => simp [hf] at h
    | ok f =>
      cases hc : ceilTime d u p with
      | error e => simp [hf, hc] at h
      | ok c =>
        simp only [hf, hc, jl_bind_ok, jl_pure, Except.ok.injEq] at h
        split at h
        · subst out; exact floorTime_bounds d p f u hf
        · subst out; exact ceilTime_bounds d p c u hc

def FixedDateTimeFloorBound : Prop :=
  ∀ (d p out : I) (u : TimeUnit), 0 < p.val →
    floorDateTime d u p = .ok out → out ≤ d

set_option maxRecDepth 100000 in
theorem fixedDateTimeFloorBound_refuted : ¬ FixedDateTimeFloorBound := by
  intro h
  have hb := h (i (-9223372036854775808)) (i 3) (i 9223372036854775807)
    .millisecond (by decide) (by decide)
  exact (by decide : ¬ i 9223372036854775807 ≤ i (-9223372036854775808)) hb

def FixedDateTimeCeilBound : Prop :=
  ∀ (d p out : I) (u : TimeUnit), 0 < p.val →
    ceilDateTime d u p = .ok out → d ≤ out

set_option maxRecDepth 100000 in
theorem fixedDateTimeCeilBound_refuted : ¬ FixedDateTimeCeilBound := by
  intro h
  have hb := h (i 9223372036854775807) (i 2) (i (-9223372036854775808))
    .millisecond (by decide) (by decide)
  exact (by decide : ¬ i 9223372036854775807 ≤ i (-9223372036854775808)) hb

def FixedDateTimeFloorBoundReasonable : Prop :=
  ∀ (d p out : I) (u : TimeUnit), ReasonableJInt d → ReasonableJInt p →
    0 < p.val → floorDateTime d u p = .ok out → out ≤ d

theorem FixedDateTimeFloorBoundReasonable_weaken :
    FixedDateTimeFloorBound → FixedDateTimeFloorBoundReasonable :=
  fun h d p out u _ _ => h d p out u

def FixedDateTimeCeilBoundReasonable : Prop :=
  ∀ (d p out : I) (u : TimeUnit), ReasonableJInt d → ReasonableJInt p →
    0 < p.val → ceilDateTime d u p = .ok out → d ≤ out

theorem FixedDateTimeCeilBoundReasonable_weaken :
    FixedDateTimeCeilBound → FixedDateTimeCeilBoundReasonable :=
  fun h d p out u _ _ => h d p out u

private theorem scaleDown_positive_small (p q : I) (k : Int)
    (hk : 0 < k) (hm : k ≤ 1000000) (hp : 0 < p.val) (hpm : p.val ≤ 2147483648)
    (h : scaleDownExact p k = .ok q) : 0 < q.val ∧ q.val ≤ 2147483648 := by
  have hd : p.val.tdiv k = p.val / k := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hr : p.val.tmod k = p.val % k := Int.tmod_eq_emod_of_nonneg (by omega)
  have hb : 0 ≤ p.val / k ∧ p.val / k ≤ p.val :=
    ⟨Int.ediv_nonneg (by omega) (by omega), Int.ediv_le_self k (by omega)⟩
  have hrv : (qrem p k).val = p.val % k := by
    change (i (p.val.tmod k)).val = _
    rw [hr, int64_lit_val _ (by
      have := Int.emod_lt_of_pos p.val hk
      have := Int.emod_nonneg p.val (by omega : k ≠ 0)
      omega)]
  simp only [scaleDownExact] at h
  rw [hrv] at h
  split at h
  · rename_i he
    have hqe : qdiv p k = q := Except.ok.inj h
    have hqv : q.val = p.val / k := by
      rw [← hqe]
      change (i (p.val.tdiv k)).val = _
      rw [hd, int64_lit_val _ (by omega)]
    have hsum := Int.emod_add_mul_ediv p.val k
    rw [he, Int.zero_add] at hsum
    rw [hqv]
    constructor
    · by_cases hz : p.val / k = 0
      · simp [hz] at hsum
        omega
      · omega
    · omega
  · cases h

private theorem milliseconds_reasonable (u : TimeUnit) (p q : I)
    (hp : 0 < p.val) (hpr : ReasonableJInt p)
    (h : toMilliseconds u p = .ok q) : 0 < q.val ∧ q.val ≤ 7730941132800000 := by
  have hpb := reasonable_int64_bounds p hpr
  cases u with
  | hour =>
    obtain ⟨he, hlo⟩ := scaleUpChecked_positive p q 3600000 hp (by decide) (by decide) h
    exact ⟨hlo, by omega⟩
  | minute =>
    obtain ⟨he, hlo⟩ := scaleUpChecked_positive p q 60000 hp (by decide) (by decide) h
    exact ⟨hlo, by omega⟩
  | second =>
    obtain ⟨he, hlo⟩ := scaleUpChecked_positive p q 1000 hp (by decide) (by decide) h
    exact ⟨hlo, by omega⟩
  | millisecond =>
    have he : p = q := Except.ok.inj h
    subst q
    exact ⟨hp, by omega⟩
  | microsecond =>
    obtain ⟨hlo, hhi⟩ := scaleDown_positive_small p q 1000 (by decide) (by decide) hp hpb.2 h
    exact ⟨hlo, by omega⟩
  | nanosecond =>
    obtain ⟨hlo, hhi⟩ := scaleDown_positive_small p q 1000000 (by decide) (by decide) hp hpb.2 h
    exact ⟨hlo, by omega⟩

private theorem floorDateTime_reasonable_gap (d p f q : I) (u : TimeUnit)
    (hd : ReasonableJInt d) (hpr : ReasonableJInt p) (hp : 0 < p.val)
    (hq : toMilliseconds u p = .ok q) (hf : floorDateTime d u p = .ok f) :
    0 ≤ d.val - f.val ∧ d.val - f.val < q.val ∧ q.val ≤ 7730941132800000 := by
  obtain ⟨hqp, hqm⟩ := milliseconds_reasonable u p q hp hpr hq
  have hdb := reasonable_int64_bounds d hd
  have he : dateTimeEpoch.val = -31536000000 := by decide
  let z := d - dateTimeEpoch
  let r := qmod z q.val
  have hz : z.val = d.val - dateTimeEpoch.val := int64_sub_val _ _ (by rw [he]; omega)
  have hr := qmod_bounds_of_pos z q.val hqp (int64_bounds q).2
  have hsub : (z - r).val = z.val - r.val := int64_sub_val _ _ (by
    change 0 ≤ r.val ∧ r.val < q.val at hr
    omega)
  have hfe : dateTimeEpoch + (z - r) = f := by
    simpa [floorDateTime, show ¬ p.val < 1 by omega, hq, z, r] using hf
  have hfv : f.val = d.val - r.val := by
    rw [← hfe, int64_add_val _ _ (by
      rw [hsub]
      change 0 ≤ r.val ∧ r.val < q.val at hr
      omega), hsub, hz]
    omega
  change 0 ≤ r.val ∧ r.val < q.val at hr
  exact ⟨by omega, by omega, hqm⟩

theorem FixedDateTimeFloorBoundReasonable_proven : FixedDateTimeFloorBoundReasonable := by
  intro d p f u hd hpr hp hf
  cases hq : toMilliseconds u p with
  | error e => simp [floorDateTime, show ¬ p.val < 1 by omega, hq] at hf
  | ok q =>
    have h := (floorDateTime_reasonable_gap d p f q u hd hpr hp hq hf).1
    change f.val ≤ d.val
    omega

theorem FixedDateTimeCeilBoundReasonable_proven : FixedDateTimeCeilBoundReasonable := by
  intro d p out u hd hpr hp hout
  unfold ceilDateTime at hout
  cases hf : floorDateTime d u p with
  | error e => simp [hf] at hout
  | ok f =>
    simp only [hf, jl_bind_ok] at hout
    by_cases he : d = f
    · have h : f = out := by simpa only [if_pos he, jl_pure, Except.ok.injEq] using hout
      subst out
      rw [he]
      exact Int.le_refl _
    · cases hq : toMilliseconds u p with
      | error e => simp [hf, he, hq] at hout
      | ok q =>
        have h : f + q = out := by simpa [hf, he, hq] using hout
        obtain ⟨hlo, hhi, hqm⟩ := floorDateTime_reasonable_gap d p f q u hd hpr hp hq hf
        have hdb := reasonable_int64_bounds d hd
        change d.val ≤ out.val
        rw [← h, int64_add_val _ _ (by omega)]
        omega

def WeekFloorSpecification : Prop :=
  ∀ d p out : I,
    -9223372036854775808 + 7 * p.val ≤ d.val →
    d.val + 363 ≤ 9223372036854775807 →
    floorWeek d p = .ok out →
    out.val ≤ d.val ∧ d.val - out.val < 7 * p.val ∧
    (out.val + 363) % (7 * p.val) = 0

theorem scaleUpSeven_exact (p q : I) (h : scaleUpChecked p 7 = .ok q) :
    q.val = 7 * p.val := by
  unfold scaleUpChecked at h
  dsimp only at h
  split at h
  next hg =>
    have he : p * i 7 = q := by simpa using h
    rw [← he, int64_mul_val]
    · have hs : (i 7).val = 7 := by decide
      rw [hs]
      omega
    · have hs : (i 7).val = 7 := by decide
      have hlow : (-9223372036854775808 : Int).tdiv 7 = -1317624576693539401 := by decide
      have hhigh : (9223372036854775807 : Int).tdiv 7 = 1317624576693539401 := by decide
      rw [hlow, hhigh] at hg
      rw [hs]
      omega
  next hg => simp at h

theorem weekFloorSpecification : WeekFloorSpecification := by
  intro d p out hlo hepoch h
  unfold floorWeek at h
  split at h
  next hp => simp at h
  next hp =>
    cases hq : scaleUpChecked p 7 with
    | error e => simp [hq] at h
    | ok q =>
      have hqv := scaleUpSeven_exact p q hq
      have hqb := int64_bounds q
      have hdb := int64_bounds d
      have hqpos : 0 < q.val := by omega
      let z := d - i (-363)
      let rem := qmod z q.val
      have he : (i (-363)).val = -363 := by decide
      have hz : z.val = d.val + 363 := by
        dsimp [z]
        rw [int64_sub_val d (i (-363)) (by rw [he]; omega), he]
        omega
      have hr := qmod_bounds_of_pos z q.val hqpos hqb.2
      have hrv : rem.val = (d.val + 363) % q.val := by
        dsimp [rem]
        rw [qmod_val_of_pos z q.val hqpos hqb.2, hz]
      have hsub : (z - rem).val = z.val - rem.val :=
        int64_sub_val z rem (by dsimp [rem] at *; omega)
      have hout : i (-363) + (z - rem) = out := by simpa [hq] using h
      have hov : out.val = d.val - rem.val := by
        rw [← hout, int64_add_val (i (-363)) (z - rem)
          (by rw [he, hsub]; dsimp [rem] at *; omega), he, hsub, hz]
        omega
      refine ⟨?_, ?_, ?_⟩
      · dsimp [rem] at *; omega
      · dsimp [rem] at *; omega
      · have heq : out.val + 363 = (d.val + 363) - (d.val + 363) % q.val := by
          rw [hov, hrv]
          omega
        rw [heq, ← hqv]
        simp

/-- Calendar resolutions obey the same documented floor bound as fixed ones. -/
def CalendarFloorBound : Prop :=
  ∀ d p f : I, 0 < p.val →
    (floorYear d p = .ok f ∨ floorMonth d p = .ok f ∨
      floorQuarter d p = .ok f ∨ floorWeek d p = .ok f) → f ≤ d

set_option maxRecDepth 100000 in
theorem calendarFloorBound_refuted : ¬ CalendarFloorBound := by
  intro h
  have hb := h (i (-730)) (i 9223372036854775807) (i 6986704317917492676)
    (by decide) (.inl (by decide))
  exact (by decide : ¬ i 6986704317917492676 ≤ i (-730)) hb

def CalendarFloorBoundReasonable : Prop :=
  ∀ d p f : I, ReasonableJInt d → ReasonableJInt p → 0 < p.val →
    (floorYear d p = .ok f ∨ floorMonth d p = .ok f ∨
      floorQuarter d p = .ok f ∨ floorWeek d p = .ok f) → f ≤ d

theorem CalendarFloorBoundReasonable_weaken :
    CalendarFloorBound → CalendarFloorBoundReasonable :=
  fun h d p f _ _ => h d p f

private theorem calFloor_marchDays_decompose (n : Int)
    (hn : -2000000000500 ≤ n ∧ n ≤ 2000000000500) :
    ∃ z c, CalendarMath.marchDays z c = n ∧ CalendarMath.MarchDayValid z c ∧
      -6000000000 ≤ z ∧ z ≤ 6000000000 := by
  obtain ⟨a, ha'⟩ : ∃ a : Int, a = (100 * n - 25) / 3652425 := ⟨_, rfl⟩
  let b := a - a / 4
  obtain ⟨z, hz'⟩ : ∃ z : Int, z = (100 * b + 100 * n - 25) / 36525 := ⟨_, rfl⟩
  obtain ⟨c, hc'⟩ : ∃ c : Int, c = b + n - 365 * z - z / 4 := ⟨_, rfl⟩
  have ha : z / 100 = a := by dsimp [b] at hz'; omega
  have hb : z / 100 - z / 400 = b := by
    have h : z / 400 = (z / 100) / 4 := by omega
    simp [h, ha, b]
  have hc : CalendarMath.marchDays z c = n := by
    unfold CalendarMath.marchDays; rw [hc']; omega
  have hrem : 0 ≤ 100 * c - 25 - 25 * (z % 4) ∧
      100 * c - 25 - 25 * (z % 4) < 36525 := by
    rw [hc']
    have hz : 0 ≤ 100 * b + 100 * n - 25 - 36525 * z ∧
      100 * b + 100 * n - 25 - 36525 * z < 36525 := by rw [hz']; omega
    omega
  refine ⟨z, c, hc, ⟨by omega, ?_⟩, ?_, ?_⟩
  · by_cases hl : GregorianLeap (z + 1)
    · simp only [hl, ↓reduceIte]; omega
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
      unfold CalendarMath.marchDays at hc
      clear hn
      omega
  · dsimp only [b] at hz'; omega
  · dsimp only [b] at hz'; omega

private theorem calFloor_marchCalendar_bounds (z c : Int) (hc : CalendarMath.MarchDayValid z c) :
    let k := (5 * c + 456) / 153
    let y := if k > 12 then z + 1 else z
    let m := if k > 12 then k - 12 else k
    let d := c - (153 * k - 457) / 5
    1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ specMonthDays y m ∧
      CalendarInverse.shiftedYear y m = z ∧ CalendarInverse.monthOffset m + d = c := by
  dsimp only
  have hc' : 1 ≤ c ∧ c ≤ 366 := by
    unfold CalendarMath.MarchDayValid at hc; split at hc <;> omega
  have hks : (5 * c + 456) / 153 = 3 ∨ (5 * c + 456) / 153 = 4 ∨
      (5 * c + 456) / 153 = 5 ∨ (5 * c + 456) / 153 = 6 ∨
      (5 * c + 456) / 153 = 7 ∨ (5 * c + 456) / 153 = 8 ∨
      (5 * c + 456) / 153 = 9 ∨ (5 * c + 456) / 153 = 10 ∨
      (5 * c + 456) / 153 = 11 ∨ (5 * c + 456) / 153 = 12 ∨
      (5 * c + 456) / 153 = 13 ∨ (5 * c + 456) / 153 = 14 := by omega
  unfold CalendarMath.MarchDayValid at hc
  by_cases hl : GregorianLeap (z + 1) <;>
    simp only [hl, ↓reduceIte] at hc <;>
    rcases hks with h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h] <;>
    simp [specMonthDays, CalendarInverse.shiftedYear, CalendarInverse.monthOffset, hl] <;>
    omega

private theorem calFloor_safeDay_spec (d : I)
    (hd : -2147483648 ≤ d.val ∧ d.val ≤ 2147483648) :
    let c := yearmonthday d
    ValidCivil c ∧ -6000000001 ≤ c.y.val ∧ c.y.val ≤ 6000000001 ∧
      d.val = CalendarMath.marchDays (CalendarInverse.shiftedYear c.y.val c.m.val)
        (CalendarInverse.monthOffset c.m.val + c.d.val) - 306 := by
  obtain ⟨z, c, hn, hc, hzlo, hzhi⟩ := calFloor_marchDays_decompose (d.val + 306) (by omega)
  have hm := calFloor_marchCalendar_bounds z c hc
  let k := (5 * c + 456) / 153
  let y := if k > 12 then z + 1 else z
  let m := if k > 12 then k - 12 else k
  let day := c - (153 * k - 457) / 5
  have hfields : yearmonthday d = ⟨i y, i m, i day⟩ := by
    have hd' : i (CalendarMath.marchDays z c - 306) = d := by
      rw [hn, Int.add_sub_cancel, int64_lit_self]
    rw [← hd', CalendarBridge.model_march_inverse z c (by omega) hc (by omega)]
    dsimp only [y, m, day, k]
    split <;> rfl
  change 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ day ∧ day ≤ specMonthDays y m ∧
    CalendarInverse.shiftedYear y m = z ∧ CalendarInverse.monthOffset m + day = c at hm
  have hy : -6000000001 ≤ y ∧ y ≤ 6000000001 := by dsimp only [y]; split <;> omega
  have hday : day ≤ 31 := by have := specMonthDays_bounds y m; omega
  have hyv := int64_lit_val y (by omega)
  have hmv := int64_lit_val m (by omega)
  have hdv := int64_lit_val day (by omega)
  dsimp only
  rw [hfields]
  refine ⟨?_, by rw [hyv]; omega, by rw [hyv]; omega, ?_⟩
  · change 1 ≤ (i m).val ∧ (i m).val ≤ 12 ∧ 1 ≤ (i day).val ∧
      (i day).val ≤ specMonthDays (i y).val (i m).val
    rw [hyv, hmv, hdv]; exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
  · change d.val = CalendarMath.marchDays (CalendarInverse.shiftedYear (i y).val (i m).val)
      (CalendarInverse.monthOffset (i m).val + (i day).val) - 306
    rw [hyv, hmv, hdv, hm.2.2.2.2.1, hm.2.2.2.2.2, hn]; omega

private theorem calFloor_linear_drift (y m d : Int) (hm : 1 ≤ m ∧ m ≤ 12) :
    -589362 ≤ 1600 * (CalendarMath.marchDays (CalendarInverse.shiftedYear y m)
        (CalendarInverse.monthOffset m + d) - 306) -
        (48699 * (12 * y + (m - 1)) + 1600 * d) ∧
    1600 * (CalendarMath.marchDays (CalendarInverse.shiftedYear y m)
        (CalendarInverse.monthOffset m + d) - 306) -
        (48699 * (12 * y + (m - 1)) + 1600 * d) ≤ -582335 := by
  have hc := CalendarInverse.month_cases m hm
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [CalendarMath.marchDays, CalendarInverse.shiftedYear, CalendarInverse.monthOffset,
      show ¬ (12 < 3) by decide, show ¬ (11 < 3) by decide, show ¬ (10 < 3) by decide,
      show ¬ (9 < 3) by decide, show ¬ (8 < 3) by decide, show ¬ (7 < 3) by decide,
      show ¬ (6 < 3) by decide, show ¬ (5 < 3) by decide, show ¬ (4 < 3) by decide,
      show ¬ (3 < 3) by decide, show (2 < 3) by decide, show (1 < 3) by decide, ↓reduceIte] <;>
    omega

private theorem calFloor_month_first_le (y1 m1 y2 m2 d2 : Int)
    (hm1 : 1 ≤ m1 ∧ m1 ≤ 12) (hm2 : 1 ≤ m2 ∧ m2 ≤ 12) (hd2 : 1 ≤ d2)
    (hle : 12 * y1 + (m1 - 1) ≤ 12 * y2 + (m2 - 1)) :
    CalendarMath.marchDays (CalendarInverse.shiftedYear y1 m1)
      (CalendarInverse.monthOffset m1 + 1) - 306 ≤
    CalendarMath.marchDays (CalendarInverse.shiftedYear y2 m2)
      (CalendarInverse.monthOffset m2 + d2) - 306 := by
  by_cases heq : 12 * y1 + (m1 - 1) = 12 * y2 + (m2 - 1)
  · have hy : y1 = y2 := by omega
    have hm : m1 = m2 := by omega
    subst hy hm
    unfold CalendarMath.marchDays
    omega
  · have h1 := calFloor_linear_drift y1 m1 1 hm1
    have h2 := calFloor_linear_drift y2 m2 d2 hm2
    omega

private theorem calFloor_date_first_val (y m : Int) (f : I)
    (hy : -100000000000 ≤ y ∧ y ≤ 100000000000)
    (hm : 1 ≤ m ∧ m ≤ 12)
    (hf : date ⟨i y, i m, i 1⟩ = .ok f) :
    f.val = CalendarMath.marchDays (CalendarInverse.shiftedYear y m)
      (CalendarInverse.monthOffset m + 1) - 306 := by
  have hyv : (i y).val = y := int64_lit_val y (by omega)
  have hmv : (i m).val = m := int64_lit_val m (by omega)
  have h1v : (i 1).val = 1 := by decide
  have hvalid : ValidCivil ⟨i y, i m, i 1⟩ := by
    dsimp only [ValidCivil]
    rw [hyv, hmv, h1v]
    have := specMonthDays_bounds y m
    omega
  have hv := (DateValidation_proven ⟨i y, i m, i 1⟩).mpr hvalid
  have ht := CalendarConstruct.totaldays_formula ⟨i y, i m, i 1⟩
    (by dsimp only; rw [hyv]; omega) (by dsimp only; rw [hmv]; omega)
  have he : i (CalendarMath.marchDays (CalendarInverse.shiftedYear (i y).val (i m).val)
      (CalendarInverse.monthOffset (i m).val + (i 1).val) - 306) = f := by
    simpa [date, hv, ht] using hf
  rw [← he, hyv, hmv, h1v]
  have hdrift := calFloor_linear_drift y m 1 hm
  exact int64_lit_val _ (by omega)

/-- Independent epoch grid specification, restricted only by the advertised
    representable input and target civil years. The precision itself is any
    positive signed Int64 count. -/
def CalendarFloorGrid : Prop :=
  ∀ (c : Civil) (d p : I),
    -252522163911150 ≤ c.y.val → c.y.val ≤ 252522163911149 →
    date c = .ok d → 0 < p.val →
    let targetYear := c.y.val - c.y.val % p.val
    let months := 12 * c.y.val + c.m.val - 1
    let targetMonths := months - months % p.val
    (-252522163911150 ≤ targetYear ∧ targetYear ≤ 252522163911149 →
      floorYear d p = date ⟨i targetYear, i 1, i 1⟩) ∧
    (-252522163911150 ≤ targetMonths / 12 ∧ targetMonths / 12 ≤ 252522163911149 →
      floorMonth d p = date ⟨i (targetMonths / 12), i (targetMonths % 12 + 1), i 1⟩)

/-- Year flooring after successful civil decoding and representable subtraction. -/
theorem calendarYearFloor (c : Civil) (d p : I)
    (hc : yearmonthday d = c) (hp : 0 < p.val)
    (ht : -9223372036854775808 ≤ c.y.val - c.y.val % p.val ∧
      c.y.val - c.y.val % p.val ≤ 9223372036854775807) :
    floorYear d p = date ⟨i (c.y.val - c.y.val % p.val), i 1, i 1⟩ := by
  have hb := int64_bounds p
  have hr := qmod_val_of_pos c.y p.val hp hb.2
  have hs : c.y - qmod c.y p.val = i (c.y.val - c.y.val % p.val) := by
    apply Subtype.ext
    rw [int64_sub_val c.y (qmod c.y p.val) (by rw [hr]; exact ht),
      int64_lit_val _ ht, hr]
  have hp' : ¬ p.val < 1 := by omega
  simp [floorYear, hp', hc, hs]

private theorem calendarMonthFloor (c : Civil) (d p : I)
    (hc : yearmonthday d = c) (hp : 0 < p.val)
    (hy : -252522163911150 ≤ c.y.val ∧ c.y.val ≤ 252522163911149)
    (hm : 1 ≤ c.m.val ∧ c.m.val ≤ 12) (target : Int)
    (htargetEq : target = 12 * c.y.val + c.m.val - 1 -
      (12 * c.y.val + c.m.val - 1) % p.val)
    (ht : -252522163911150 ≤ target / 12 ∧ target / 12 ≤ 252522163911149) :
    floorMonth d p = date ⟨i (target / 12), i (target % 12 + 1), i 1⟩ := by
  let k := c.y * i 12
  let m := k + c.m - i 1
  let t := 12 * c.y.val + c.m.val - 1
  change target = t - t % p.val at htargetEq
  have h1 : (i 1).val = 1 := by decide
  have h12 : (i 12).val = 12 := by decide
  have hk : k.val = 12 * c.y.val := by
    change (c.y * i 12).val = _
    rw [int64_mul_val _ _ (by rw [h12, Int.mul_comm]; omega), h12, Int.mul_comm]
  have hkm := int64_add_val k c.m (by rw [hk]; omega)
  have hmv : m.val = t := by
    change (k + c.m - i 1).val = _
    rw [int64_sub_val _ _ (by rw [hkm, hk, h1]; omega), hkm, hk, h1]
  let offset := m - qmod m p.val
  have htarget : -9223372036854775808 ≤ target ∧ target ≤ 9223372036854775807 := by omega
  have hr := qmod_val_of_pos m p.val hp (int64_bounds p).2
  have hoff : offset.val = target := by
    change (m - qmod m p.val).val = _
    rw [int64_sub_val _ _ (by rw [hr, hmv, ← htargetEq]; exact htarget), hr, hmv, ← htargetEq]
  let month := qmod offset 12 + i 1
  have hmrem : (qmod offset 12).val = target % 12 := by
    rw [qmod_val_of_pos _ _ (by decide) (by decide), hoff]
  have hmonth : month.val = target % 12 + 1 := by
    change (qmod offset 12 + i 1).val = _
    rw [int64_add_val _ _ (by rw [hmrem, h1]; omega), hmrem, h1]
  have hme : month = i (target % 12 + 1) := by
    apply Subtype.ext
    rw [hmonth, int64_lit_val _ (by omega)]
  have hdiv : (qdiv offset 12).val = target.tdiv 12 := by
    have htdiv : -9223372036854775808 ≤ target.tdiv 12 ∧ target.tdiv 12 ≤ 9223372036854775807 := by
      by_cases hn : 0 ≤ target
      · rw [Int.tdiv_eq_ediv_of_nonneg hn]
        omega
      · have h := Int.tdiv_eq_ediv_of_nonneg (show 0 ≤ -target by omega) (b := 12)
        rw [Int.neg_tdiv] at h
        omega
    change (i (offset.val.tdiv 12)).val = _
    rw [hoff, int64_lit_val _ htdiv]
  let bump := i (if offset.val < 0 ∧ month.val ≠ 1 then 1 else 0)
  have hbump : bump.val = (if target < 0 ∧ target % 12 ≠ 0 then 1 else 0) := by
    change (i (if offset.val < 0 ∧ month.val ≠ 1 then 1 else 0)).val = _
    rw [hoff, hmonth]
    by_cases hn : target % 12 = 0
    · simp [hn]
    · have hne : target % 12 + 1 ≠ 1 := by omega
      by_cases hh : target < 0 <;> simp [hh, hne, hn]
  have hquot : (qdiv offset 12).val - bump.val = target / 12 := by
    rw [hdiv, hbump]
    by_cases hn : 0 ≤ target
    · rw [Int.tdiv_eq_ediv_of_nonneg hn, if_neg (by omega)]
      omega
    · have h := Int.tdiv_eq_ediv_of_nonneg (show 0 ≤ -target by omega) (b := 12)
      rw [Int.neg_tdiv] at h
      split <;> omega
  have hye : qdiv offset 12 - bump = i (target / 12) := by
    apply Subtype.ext
    rw [int64_sub_val _ _ (by rw [hquot]; omega), hquot, int64_lit_val _ (by omega)]
  unfold floorMonth
  rw [if_neg (show ¬ p.val < 1 by omega)]
  simp only [hc]
  change date ⟨qdiv offset 12 - bump, month, i 1⟩ = _
  rw [hye, hme]

theorem calendarFloorGrid_proven : CalendarFloorGrid := by
  intro c d p hylo hyhi hd hp
  have hc := JuliaLean.Proofs.Search.dates.DateSupportedRoundTrip_proven c d hylo hyhi hd
  have hvalid := (JuliaLean.Proofs.Search.dates.DateAcceptsExactlyValid_proven c).mp ⟨d, hd⟩
  dsimp only
  exact ⟨fun ht => calendarYearFloor c d p hc hp (by omega),
    fun ht => calendarMonthFloor c d p hc hp ⟨hylo, hyhi⟩ ⟨hvalid.1, hvalid.2.1⟩ _ rfl ht⟩

private theorem calFloor_month_le (d q f : I)
    (hd : -2147483648 ≤ d.val ∧ d.val ≤ 2147483648)
    (hq : 0 < q.val ∧ q.val ≤ 7000000000)
    (hf : floorMonth d q = .ok f) : f ≤ d := by
  have hspec := calFloor_safeDay_spec d hd
  let c := yearmonthday d
  change ValidCivil c ∧ -6000000001 ≤ c.y.val ∧ c.y.val ≤ 6000000001 ∧
    d.val = CalendarMath.marchDays (CalendarInverse.shiftedYear c.y.val c.m.val)
      (CalendarInverse.monthOffset c.m.val + c.d.val) - 306 at hspec
  rcases hspec with ⟨hc, hylo, hyhi, hdval⟩
  have hcm1 : 1 ≤ c.m.val := hc.1
  have hcm2 : c.m.val ≤ 12 := hc.2.1
  have hcd1 : 1 ≤ c.d.val := hc.2.2.1
  let months := 12 * c.y.val + c.m.val - 1
  let target := months - months % q.val
  have hmod0 : 0 ≤ months % q.val := Int.emod_nonneg months (by omega)
  have hmod1 : months % q.val < q.val := Int.emod_lt_of_pos months hq.1
  have hfm := calendarMonthFloor c d q rfl hq.1 ⟨by omega, by omega⟩ ⟨hcm1, hcm2⟩
    target rfl (by omega)
  rw [hfm] at hf
  have hfv := calFloor_date_first_val (target / 12) (target % 12 + 1) f
    (by omega) (by omega) hf
  change f.val ≤ d.val
  rw [hfv, hdval]
  exact calFloor_month_first_le (target / 12) (target % 12 + 1) c.y.val c.m.val c.d.val
    (by omega) ⟨hcm1, hcm2⟩ hcd1 (by omega)

theorem CalendarFloorBoundReasonable_proven : CalendarFloorBoundReasonable := by
  intro d p f hd hpr hp h
  have hdb := reasonable_int64_bounds d hd
  have hpb := reasonable_int64_bounds p hpr
  rcases h with hy | hm | hqtr | hw
  · have hspec := calFloor_safeDay_spec d hdb
    let c := yearmonthday d
    change ValidCivil c ∧ -6000000001 ≤ c.y.val ∧ c.y.val ≤ 6000000001 ∧
      d.val = CalendarMath.marchDays (CalendarInverse.shiftedYear c.y.val c.m.val)
        (CalendarInverse.monthOffset c.m.val + c.d.val) - 306 at hspec
    rcases hspec with ⟨hc, hylo, hyhi, hdval⟩
    have hcm1 : 1 ≤ c.m.val := hc.1
    have hcm2 : c.m.val ≤ 12 := hc.2.1
    have hcd1 : 1 ≤ c.d.val := hc.2.2.1
    have hmod0 : 0 ≤ c.y.val % p.val := Int.emod_nonneg c.y.val (by omega)
    have hmod1 : c.y.val % p.val < p.val := Int.emod_lt_of_pos c.y.val hp
    have hfy := calendarYearFloor c d p rfl hp (by omega)
    rw [hfy] at hy
    have hfv := calFloor_date_first_val (c.y.val - c.y.val % p.val) 1 f
      (by omega) (by omega) hy
    change f.val ≤ d.val
    rw [hfv, hdval]
    exact calFloor_month_first_le (c.y.val - c.y.val % p.val) 1 c.y.val c.m.val c.d.val
      (by omega) ⟨hcm1, hcm2⟩ hcd1 (by omega)
  · exact calFloor_month_le d p f hdb ⟨hp, by omega⟩ hm
  · unfold floorQuarter at hqtr
    cases hq : scaleUpChecked p 3 with
    | error e => simp [hq] at hqtr
    | ok q =>
      simp only [hq, jl_bind_ok] at hqtr
      obtain ⟨hqv, hqpos⟩ := scaleUpChecked_positive p q 3 hp (by decide) (by decide) hq
      exact calFloor_month_le d q f hdb ⟨hqpos, by omega⟩ hqtr
  · exact (weekFloorSpecification d p f (by omega) (by omega) hw).1

def entries : List Entry := [
  { id := "dates-rounding-fixed-invalid-precision", juliaFile := "stdlib/Dates/src/rounding.jl"
    juliaFns := ["floor(Time,TimePeriod)", "ceil(Time,TimePeriod)", "round(Time,TimePeriod)",
      "floor(DateTime,TimePeriod)", "ceil(DateTime,TimePeriod)", "round(DateTime,TimePeriod)", "floor(Date,Week)"]
    statement := "Nonpositive fixed-unit precision is rejected before unit conversion for Time, DateTime, and Date/Week."
    source := "rounding.jl:66-91,233-236,312-315"
    status := .proven, prop := ``FixedPrecisionRejected, thm := some ``fixedPrecisionRejected },
  { id := "dates-rounding-time-within-day", juliaFile := "stdlib/Dates/src/rounding.jl"
    juliaFns := ["floor(Time,TimePeriod)", "ceil(Time,TimePeriod)", "round(Time,TimePeriod)"]
    statement := "Every successful Time rounding result lies in the normalized interval [00:00,24:00)."
    source := "Time constructor invariant types.jl:191; rounding.jl:87-91,233-236,312-315"
    status := .proven, prop := ``TimeResultWithinDay, thm := some ``timeResultWithinDay },
  { id := "dates-rounding-time-floor-bound", juliaFile := "stdlib/Dates/src/rounding.jl"
    juliaFns := ["floor(Time,TimePeriod)"]
    statement := "Successful Time flooring at positive fixed resolution is a lower bound in the clock's linear order."
    source := "floor TimeType contract and Time specialization, rounding.jl:87-91,194-216"
    status := .proven, prop := ``TimeFloorBound, thm := some ``timeFloorBound
    notes := "General normalized-input domain; checked unit conversion guarantees positive nanosecond precision." },
  { id := "dates-rounding-time-ceil-bound", juliaFile := "stdlib/Dates/src/rounding.jl"
    juliaFns := ["ceil(Time,TimePeriod)"]
    statement := "Successful Time ceiling at positive fixed resolution is an upper bound in the clock's linear order."
    source := "general TimeType ceil order invariant, rounding.jl:219-236; Time's 24-hour domain types.jl:183-191"
    status := .refuted, refutationEvidence := .runtime
    prop := ``TimeCeilBound, thm := some ``timeCeilBound_refuted
    rprop := some ``TimeCeilBoundReasonable, rweaken := some ``TimeCeilBoundReasonable_weaken,
    rstatus := .refuted, rthm := some ``TimeCeilBoundReasonable_refuted,
    issue := "not searched"
    notes := "Ceiling Time(23) and Time(Nanosecond(1)) to Hour(24) both gives Time(0), as required by documented 24-hour normalization." },
  { id := "dates-rounding-datetime-floor-bound", juliaFile := "stdlib/Dates/src/rounding.jl"
    juliaFns := ["floor(DateTime,TimePeriod)"]
    statement := "Successful floor of DateTime at positive fixed precision is a lower bound."
    source := "floor docstring rounding.jl:194-216"
    status := .refuted, refutationEvidence := .runtime
    prop := ``FixedDateTimeFloorBound, thm := some ``fixedDateTimeFloorBound_refuted
    rprop := some ``FixedDateTimeFloorBoundReasonable,
    rweaken := some ``FixedDateTimeFloorBoundReasonable_weaken,
    rstatus := .proven, rthm := some ``FixedDateTimeFloorBoundReasonable_proven,
    issue := "not searched"
    notes := "Stored typemin(Int64) milliseconds at Millisecond(3) yields stored typemax(Int64); both Julia 1.13.2 and 1.15.0-DEV.604 reproduce." },
  { id := "dates-rounding-datetime-ceil-bound", juliaFile := "stdlib/Dates/src/rounding.jl"
    juliaFns := ["ceil(DateTime,TimePeriod)"]
    statement := "Successful ceil of DateTime at positive fixed precision is an upper bound."
    source := "ceil docstring rounding.jl:219-236"
    status := .refuted, refutationEvidence := .runtime
    prop := ``FixedDateTimeCeilBound, thm := some ``fixedDateTimeCeilBound_refuted
    rprop := some ``FixedDateTimeCeilBoundReasonable,
    rweaken := some ``FixedDateTimeCeilBoundReasonable_weaken,
    rstatus := .proven, rthm := some ``FixedDateTimeCeilBoundReasonable_proven,
    issue := "not searched"
    notes := "Stored typemax(Int64) milliseconds at Millisecond(2) yields stored typemin(Int64); both Julia 1.13.2 and 1.15.0-DEV.604 reproduce." },
  { id := "dates-rounding-week-grid", juliaFile := "stdlib/Dates/src/rounding.jl"
    juliaFns := ["floor(Date,Week)"]
    statement := "Without overflow, week flooring gives the preceding Monday-epoch grid point."
    source := "rounding.jl:7-8,66-70"
    status := .proven, prop := ``WeekFloorSpecification, thm := some ``weekFloorSpecification },
  { id := "dates-rounding-calendar-floor-bound", juliaFile := "stdlib/Dates/src/rounding.jl"
    juliaFns := ["floor(Date,Year)", "floor(Date,Month)", "floor(Date,Quarter)", "floor(Date,Week)"]
    statement := "Successful flooring at any positive calendar resolution is a lower bound."
    source := "floor docstring rounding.jl:194-216"
    status := .refuted, refutationEvidence := .runtime
    prop := ``CalendarFloorBound, thm := some ``calendarFloorBound_refuted
    rprop := some ``CalendarFloorBoundReasonable,
    rweaken := some ``CalendarFloorBoundReasonable_weaken,
    rstatus := .proven, rthm := some ``CalendarFloorBoundReasonable_proven,
    issue := "not searched"
    notes := "Date(-1,1,1), Year(typemax(Int64)): stored floor 6986704317917492676 exceeds input -730. Both Julia versions reproduce. The requested target year is outside advertised Date extrema." },
  { id := "dates-rounding-calendar-grid", juliaFile := "stdlib/Dates/src/rounding.jl"
    juliaFns := ["floor(Date,Year)", "floor(Date,Month)"]
    statement := "When both input and target civil years are supported, calendar floors follow the year-zero year/month grid at every positive Int64 precision."
    source := "rounding epoch and floor contract rounding.jl:3-4,45-58,194-216"
    status := .proven, prop := ``CalendarFloorGrid, thm := some ``calendarFloorGrid_proven }
]

end JuliaLean.Proofs.Search.dates.RoundingFixed
