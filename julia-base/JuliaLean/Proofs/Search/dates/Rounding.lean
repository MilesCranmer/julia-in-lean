import JuliaLean.stdlib.Dates.src.rounding
import JuliaLean.Registry.Types
import JuliaLean.Proofs.Search.dates.Helpers

namespace JuliaLean.Proofs.Search.dates.Rounding
open JuliaLean JuliaLean.Dates JuliaLean.Registry
open JuliaLean.Reasonable

def InvalidPrecisionRejected : Prop :=
  ∀ d p : I, p.val < 1 →
    floorDay d p = .error (.domainError "precision") ∧
    ceilDay d p = .error (.domainError "precision") ∧
    roundDay d p = .error (.domainError "precision") ∧
    floorMonth d p = .error (.domainError "precision") ∧
    floorYear d p = .error (.domainError "precision")

theorem invalidPrecisionRejected : InvalidPrecisionRejected := by
  intro d p hp
  simp [floorDay, ceilDay, roundDay, floorMonth, floorYear, hp]

/-- Rounding a Date to its native day resolution preserves the Date. -/
def UnitDayIdentity : Prop :=
  ∀ d : I, floorDay d (i 1) = .ok d ∧
    ceilDay d (i 1) = .ok d ∧ roundDay d (i 1) = .ok d

theorem qmod_one (d : I) : qmod d 1 = i 0 := by
  apply Subtype.ext
  rw [qmod_val_of_pos d 1 (by decide) (by decide)]
  simp [i, JInt.lit, JInt.wrap, wrapInt, IntTy.signed, IntTy.bits]

theorem floorDay_one (d : I) : floorDay d (i 1) = .ok d := by
  have hp : ¬ (i 1).val < 1 := by decide
  have hval : (i 1).val = 1 := by decide
  simp only [floorDay, hval, show ¬ (1 : Int) < 1 from by decide,
    ite_false, qmod_one, int64_sub_zero]
  have hc : dateEpoch + (d - dateEpoch) = d := by
    have hcomm : dateEpoch + (d - dateEpoch) = (d - dateEpoch) + dateEpoch := by
      apply Subtype.ext
      change wrapInt .i64 (dateEpoch.val + (d - dateEpoch).val) =
        wrapInt .i64 ((d - dateEpoch).val + dateEpoch.val)
      rw [Int.add_comm]
    rw [hcomm, int64_sub_add_cancel]
  rw [hc]

theorem unitDayIdentity : UnitDayIdentity := by
  intro d
  have hf := floorDay_one d
  simp [hf, ceilDay, roundDay]

/-- floor is a lower bound whenever it returns a value. -/
def FloorBound : Prop :=
  ∀ d p f : I, 0 < p.val → floorDay d p = .ok f → f ≤ d

/-- ceil is an upper bound whenever it returns a value. -/
def CeilBound : Prop :=
  ∀ d p c : I, 0 < p.val → ceilDay d p = .ok c → d ≤ c

set_option maxRecDepth 100000 in
theorem floorBound_refuted : ¬ FloorBound := by
  intro h
  have hb := h (i (-9223372036854775808)) (i 2) (i 9223372036854775807)
    (by decide) (by decide)
  exact (by decide : ¬ i 9223372036854775807 ≤ i (-9223372036854775808)) hb

set_option maxRecDepth 100000 in
theorem ceilBound_refuted : ¬ CeilBound := by
  intro h
  have hb := h (i 9223372036854775807) (i 7) (i (-9223372036854775808))
    (by decide) (by decide)
  exact (by decide : ¬ i 9223372036854775807 ≤ i (-9223372036854775808)) hb

/-- The default tie rule selects the later of two equidistant representable
    bounds. Distances are mathematical integers, with the stated no-overflow
    condition on the two Julia Date subtractions. -/
def TiesUp : Prop :=
  ∀ d p f c : I,
    floorDay d p = .ok f → ceilDay d p = .ok c →
    f.val ≤ d.val → d.val ≤ c.val →
    d.val - f.val ≤ 9223372036854775807 →
    c.val - d.val ≤ 9223372036854775807 →
    d.val - f.val = c.val - d.val → roundDay d p = .ok c

theorem tiesUp : TiesUp := by
  intro d p f c hf hc hfd hdc hdfmax hcdmax htie
  have hdv : (d - f).val = d.val - f.val := int64_sub_val d f (by omega)
  have hcv : (c - d).val = c.val - d.val := int64_sub_val c d (by omega)
  have hn : ¬ d - f < c - d := by
    change ¬ (d - f).val < (c - d).val
    rw [hdv, hcv, htie]
    omega
  have hc' : (if d = f then f else f + p) = c := by
    simpa [ceilDay, hf] using hc
  simp [roundDay, hf, hc', hn]

/-- A sufficient representability envelope for the rounding epoch and both
    neighboring grid points. No restrictions are imposed on civil years. -/
def DayRoundingSafe (d p : I) : Prop :=
  0 < p.val ∧
  -9223372036854775808 + p.val ≤ d.val ∧
  d.val ≤ 9223372036854775807 - p.val ∧
  d.val + 365 ≤ 9223372036854775807

def DayGridSpecification : Prop :=
  ∀ d p : I, DayRoundingSafe d p →
    ∃ f c r : I,
      floorDay d p = .ok f ∧ ceilDay d p = .ok c ∧ roundDay d p = .ok r ∧
      f.val ≤ d.val ∧ d.val ≤ c.val ∧
      (f.val + 365) % p.val = 0 ∧ (c.val + 365) % p.val = 0 ∧
      d.val - f.val < p.val ∧ c.val - d.val < p.val ∧
      ((d.val - r.val).natAbs ≤ (d.val - f.val).natAbs ∧
       (d.val - r.val).natAbs ≤ (d.val - c.val).natAbs)

theorem day_floor_ceil_spec (d p : I) (safe : DayRoundingSafe d p) :
    ∃ f c : I, floorDay d p = .ok f ∧ ceilDay d p = .ok c ∧
      f.val ≤ d.val ∧ d.val ≤ c.val ∧
      (f.val + 365) % p.val = 0 ∧ (c.val + 365) % p.val = 0 ∧
      d.val - f.val < p.val ∧ c.val - d.val < p.val := by
  rcases safe with ⟨hp, hlo, hhi, hepoch⟩
  have hdb := int64_bounds d
  have hpb := int64_bounds p
  have he : dateEpoch.val = -365 := by decide
  let z := d - dateEpoch
  let rem := qmod z p.val
  let f := dateEpoch + (z - rem)
  have hz : z.val = d.val + 365 := by
    dsimp [z]
    rw [int64_sub_val d dateEpoch (by rw [he]; omega), he]
    omega
  have hr := qmod_bounds_of_pos z p.val hp hpb.2
  have hrv : rem.val = (d.val + 365) % p.val := by
    dsimp [rem]
    rw [qmod_val_of_pos z p.val hp hpb.2, hz]
  have hsub : (z - rem).val = z.val - rem.val :=
    int64_sub_val z rem (by dsimp [rem] at *; omega)
  have hfv : f.val = d.val - rem.val := by
    dsimp [f]
    rw [int64_add_val dateEpoch (z - rem) (by rw [he, hsub]; dsimp [rem] at *; omega)]
    rw [he, hsub, hz]
    omega
  have hf : floorDay d p = .ok f := by
    simp only [floorDay, show ¬ p.val < 1 by omega, ite_false]
    rfl
  have hflo : f.val ≤ d.val := by dsimp [rem] at *; omega
  have hgap : d.val - f.val < p.val := by dsimp [rem] at *; omega
  have halign : (f.val + 365) % p.val = 0 := by
    have heq : f.val + 365 = (d.val + 365) - (d.val + 365) % p.val := by
      rw [hfv, hrv]
      omega
    rw [heq]
    simp
  by_cases heq : d = f
  · refine ⟨f, f, hf, ?_, hflo, ?_, halign, halign, hgap, ?_⟩
    · unfold ceilDay
      rw [hf]
      simp [heq]
    · simp [heq]
    · rw [heq]
      omega
  · let c := f + p
    have hcv : c.val = f.val + p.val := by
      dsimp [c]
      exact int64_add_val f p (by dsimp [rem] at *; omega)
    have hneq : d.val ≠ f.val := by
      intro hval
      exact heq (Subtype.ext hval)
    have hclo : d.val ≤ c.val := by dsimp [rem] at *; omega
    have hcgap : c.val - d.val < p.val := by dsimp [rem] at *; omega
    have hcalign : (c.val + 365) % p.val = 0 := by
      have heq' : c.val + 365 = (f.val + 365) + p.val := by rw [hcv]; omega
      rw [heq']
      simpa using halign
    refine ⟨f, c, hf, ?_, hflo, hclo, halign, hcalign, hgap, hcgap⟩
    simp [ceilDay, hf, heq, c]

theorem dayGridSpecification : DayGridSpecification := by
  intro d p safe
  obtain ⟨f, c, hf, hc, hfd, hdc, hfa, hca, hdf, hcd⟩ := day_floor_ceil_spec d p safe
  have hpmax := (int64_bounds p).2
  have hdfv : (d - f).val = d.val - f.val := int64_sub_val d f (by omega)
  have hcdv : (c - d).val = c.val - d.val := int64_sub_val c d (by omega)
  have hc' : (if d = f then f else f + p) = c := by
    simpa [ceilDay, hf] using hc
  have habsf := Int.natAbs_of_nonneg (show 0 ≤ d.val - f.val by omega)
  have habsc := Int.ofNat_natAbs_of_nonpos (show d.val - c.val ≤ 0 by omega)
  by_cases hnear : d - f < c - d
  · have hr : roundDay d p = .ok f := by simp [roundDay, hf, hc', hnear]
    refine ⟨f, c, f, hf, hc, hr, hfd, hdc, hfa, hca, hdf, hcd, ?_⟩
    change (d - f).val < (c - d).val at hnear
    rw [hdfv, hcdv] at hnear
    omega
  · have hr : roundDay d p = .ok c := by simp [roundDay, hf, hc', hnear]
    refine ⟨f, c, c, hf, hc, hr, hfd, hdc, hfa, hca, hdf, hcd, ?_⟩
    change ¬ (d - f).val < (c - d).val at hnear
    rw [hdfv, hcdv] at hnear
    omega

def FloorIdempotence : Prop :=
  ∀ d p f : I, floorDay d p = .ok f → floorDay f p = .ok f

set_option maxRecDepth 100000 in
theorem floorIdempotence_refuted : ¬ FloorIdempotence := by
  intro h
  have hf := h (i (-9223372036854775808)) (i 1000) (i 9223372036854775251)
    (by decide)
  exact (by decide : floorDay (i 9223372036854775251) (i 1000) ≠
    .ok (i 9223372036854775251)) hf

def FloorBoundReasonable : Prop :=
  ∀ d p f : I, ReasonableJInt d → ReasonableJInt p →
    0 < p.val → floorDay d p = .ok f → f ≤ d

theorem FloorBoundReasonable_weaken : FloorBound → FloorBoundReasonable :=
  fun h d p f _ _ => h d p f

def CeilBoundReasonable : Prop :=
  ∀ d p c : I, ReasonableJInt d → ReasonableJInt p →
    0 < p.val → ceilDay d p = .ok c → d ≤ c

theorem CeilBoundReasonable_weaken : CeilBound → CeilBoundReasonable :=
  fun h d p c _ _ => h d p c

theorem dayRoundingSafe_reasonable (d p : I)
    (hd : ReasonableJInt d) (hrp : ReasonableJInt p) (hp : 0 < p.val) :
    DayRoundingSafe d p := by
  obtain ⟨hdl, hdh⟩ := reasonable_int64_bounds d hd
  obtain ⟨hpl, hph⟩ := reasonable_int64_bounds p hrp
  exact ⟨hp, by omega, by omega, by omega⟩

theorem FloorBoundReasonable_proven : FloorBoundReasonable := by
  intro d p f hd hpr hp hf
  obtain ⟨f', _, hf', _, hfd, _⟩ :=
    day_floor_ceil_spec d p (dayRoundingSafe_reasonable d p hd hpr hp)
  rw [hf] at hf'
  cases hf'
  exact hfd

theorem CeilBoundReasonable_proven : CeilBoundReasonable := by
  intro d p c hd hpr hp hc
  obtain ⟨_, c', _, hc', _, hdc, _⟩ :=
    day_floor_ceil_spec d p (dayRoundingSafe_reasonable d p hd hpr hp)
  rw [hc] at hc'
  cases hc'
  exact hdc

def FloorIdempotenceReasonable : Prop :=
  ∀ d p f : I, ReasonableJInt d → ReasonableJInt p →
    floorDay d p = .ok f → floorDay f p = .ok f

theorem FloorIdempotenceReasonable_weaken : FloorIdempotence → FloorIdempotenceReasonable :=
  fun h d p f _ _ => h d p f

theorem FloorIdempotenceReasonable_proven : FloorIdempotenceReasonable := by
  intro d p f hd hpr hf
  have hp : 0 < p.val := by
    by_cases hh : 0 < p.val
    · exact hh
    · simp [floorDay, show p.val < 1 by omega] at hf
  obtain ⟨f', _, hf', _, hfd, _, hfa, _, hgap, _⟩ :=
    day_floor_ceil_spec d p (dayRoundingSafe_reasonable d p hd hpr hp)
  rw [hf] at hf'
  cases hf'
  have he : dateEpoch.val = -365 := by decide
  have hdb := reasonable_int64_bounds d hd
  have hpb := reasonable_int64_bounds p hpr
  have hz : (f - dateEpoch).val = f.val + 365 := by
    rw [int64_sub_val _ _ (by rw [he]; omega), he]
    omega
  have hr : qmod (f - dateEpoch) p.val = i 0 := by
    apply Subtype.ext
    rw [qmod_val_of_pos _ _ hp (int64_bounds p).2, hz, hfa]
    rfl
  have hcomm : dateEpoch + (f - dateEpoch) = (f - dateEpoch) + dateEpoch := by
    apply Subtype.ext
    change wrapInt .i64 (dateEpoch.val + (f - dateEpoch).val) =
      wrapInt .i64 ((f - dateEpoch).val + dateEpoch.val)
    rw [Int.add_comm]
  simp [floorDay, show ¬ p.val < 1 by omega, hr, hcomm, int64_sub_add_cancel]

structure RoundingFailure where
  day : Int
  precision : Int
  floor : Int
  ceil : Int
  rounded : Int
  deriving Repr

/-- Signed extrema, their neighbors, epoch/year-zero values, and powers and
    common day periods. Together with the calendar grid this tests both ordinary
    Gregorian dates and every sign at Int64 period boundaries. -/
def roundingBoundaryGrid : List RoundingFailure := Id.run do
  let mut out := []
  let ds := [-9223372036854775808, -9223372036854775807,
    -9223372036854775443, -731, -730, -366, -365, -364, -1, 0, 1,
    738551, 9223372036854775442, 9223372036854775806, 9223372036854775807]
  let ps := [-9223372036854775808, -1, 0, 1, 2, 3, 7, 14, 28, 30,
    31, 365, 366, 1000, 146097, 9223372036854775807]
  for day in ds do
    for precision in ps do
      match floorDay (i day) (i precision), ceilDay (i day) (i precision),
          roundDay (i day) (i precision) with
      | .ok f, .ok c, .ok r =>
          if day < f.val ∨ c.val < day then
            out := ⟨day, precision, f.val, c.val, r.val⟩ :: out
      | _, _, _ => pure ()
  return out.reverse

def entries : List Entry := [
  { id := "dates-rounding-invalid-precision", juliaFile := "stdlib/Dates/src/rounding.jl"
    juliaFns := ["floor(Date,Day)", "ceil(Date,Day)", "round(Date,Day)", "floor(Date,Month)", "floor(Date,Year)"]
    statement := "Nonpositive precisions produce DomainError for every represented Date."
    source := "precision validation invariant; rounding.jl:45-76,233-236,312-315"
    status := .proven, prop := ``InvalidPrecisionRejected, thm := some ``invalidPrecisionRejected },
  { id := "dates-rounding-unit-day", juliaFile := "stdlib/Dates/src/rounding.jl"
    juliaFns := ["floor(Date,Day(1))", "ceil(Date,Day(1))", "round(Date,Day(1))"]
    statement := "Rounding any stored Date to one day preserves its value."
    source := "native resolution exactness invariant; rounding.jl:73-76,233-236,312-315"
    status := .proven, prop := ``UnitDayIdentity, thm := some ``unitDayIdentity },
  { id := "dates-rounding-floor-bound", juliaFile := "stdlib/Dates/src/rounding.jl"
    juliaFns := ["floor(Date,Day)"]
    statement := "Successful floor at a positive day resolution is a lower bound."
    source := "floor docstring, rounding.jl:73-76"
    status := .refuted, refutationEvidence := .runtime
    prop := ``FloorBound, thm := some ``floorBound_refuted, issue := "not searched"
    rprop := some ``FloorBoundReasonable, rweaken := some ``FloorBoundReasonable_weaken,
    rstatus := .proven, rthm := some ``FloorBoundReasonable_proven,
    notes := "Stored typemin(Int64), Day(2): floor returns typemax(Int64), due to wrapping Date arithmetic." },
  { id := "dates-rounding-ceil-bound", juliaFile := "stdlib/Dates/src/rounding.jl"
    juliaFns := ["ceil(Date,Day)"]
    statement := "Successful ceil at a positive day resolution is an upper bound."
    source := "ceil docstring, rounding.jl:233-236"
    status := .refuted, refutationEvidence := .runtime
    prop := ``CeilBound, thm := some ``ceilBound_refuted, issue := "not searched"
    rprop := some ``CeilBoundReasonable, rweaken := some ``CeilBoundReasonable_weaken,
    rstatus := .proven, rthm := some ``CeilBoundReasonable_proven,
    notes := "Stored typemax(Int64), Day(7): ceil returns typemin(Int64), due to wrapping Date arithmetic." },
  { id := "dates-rounding-ties-up", juliaFile := "stdlib/Dates/src/rounding.jl"
    juliaFns := ["round(Date,Day)"]
    statement := "At equidistant neighboring bounds, the default rule chooses the later bound when differences are representable."
    source := "RoundNearestTiesUp docstring, rounding.jl:289-315"
    status := .proven, prop := ``TiesUp, thm := some ``tiesUp },
  { id := "dates-rounding-day-grid", juliaFile := "stdlib/Dates/src/rounding.jl"
    juliaFns := ["floor(Date,Day)", "ceil(Date,Day)", "round(Date,Day)"]
    statement := "Within a stated no-overflow envelope, floor/ceil are neighboring epoch-aligned bounds and round selects a nearest bound."
    source := "rounding epoch and nearest rounding documentation; rounding.jl:3-4,13-19,73-76,289-315"
    status := .proven, prop := ``DayGridSpecification, thm := some ``dayGridSpecification },
  { id := "dates-rounding-floor-idempotent", juliaFile := "stdlib/Dates/src/rounding.jl"
    juliaFns := ["floor(Date,Day)"]
    statement := "Flooring an already floored Date at the same precision is idempotent."
    source := "rounding idempotence invariant"
    status := .refuted, refutationEvidence := .runtime
    prop := ``FloorIdempotence, thm := some ``floorIdempotence_refuted
    rprop := some ``FloorIdempotenceReasonable, rweaken := some ``FloorIdempotenceReasonable_weaken,
    rstatus := .proven, rthm := some ``FloorIdempotenceReasonable_proven,
    issue := "not searched"
    notes := "Stored typemin(Int64), Day(1000): first floor 9223372036854775251; second floor 9223372036854774635. Both Julia runtimes reproduce." }
]

end JuliaLean.Proofs.Search.dates.Rounding
