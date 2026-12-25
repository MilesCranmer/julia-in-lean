import JuliaLean.base.floatfuncs
import JuliaLean.Registry.Types
import JuliaLean.Proofs.Search.roundints.IdempotentPart2
import JuliaLean.Proofs.Search.roundints.SandwichPart2
import JuliaLean.Proofs.Search.roundints.TiesUpGrid

/-!
Additional rounding contracts over the supplied concrete IEEE model.  The
existing `RoundModesExact`, `RoundKeywordConflict`, `RoundNonfinitePassthrough`,
`SigdigitsIdempotent`, `RoundDigitsNonzero`, `FloorSigdigitsNonzero` and
`CeilDigitsAbove` are deliberately not restated here.  No supplied definition
is replaced.  Powers and logarithms remain the explicit callee parameters of
the supplied keyword model; the safety theorems below require no correctness
assumption about those callees.
-/

namespace JuliaLean.Proofs.Search.roundints.Rounding

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.MathCov.FP
open JuliaLean.FloatFuncs (Mode)
open JuliaLean.MathCov.FloatFuncs

/-- Rounding to an integer in any of the seven modes is stable on repetition,
including the sign of a zero result.  This is an invariant of the documented
integer-valued result, independently of its exact value. -/
def IntegerRoundIdempotent : Prop :=
  ∀ (T : FTy) (x : FV T) (mode : Mode), x.isfinite = true →
    (roundM (roundM x mode) mode).toBits = (roundM x mode).toBits

/-- All seven integer-rounding modes select a value between floor and ceil. -/
def IntegerRoundSandwich : Prop :=
  ∀ (T : FTy) (x : FV T) (mode : Mode), x.isfinite = true →
    le (roundM x .Down) (roundM x mode) = true ∧
    le (roundM x mode) (roundM x .Up) = true

/-- Each integer-rounding mode is monotone on finite IEEE values. -/
def IntegerRoundMonotone : Prop :=
  ∀ (T : FTy) (x y : FV T) (mode : Mode),
    x.isfinite = true → y.isfinite = true → le x y = true →
    le (roundM x mode) (roundM y mode) = true

open SandwichPart2 in
/-- Exact integer values imply the two order contracts in every format. -/
theorem integerRound_order_of_exact
    (h : ∀ (T : FTy) (x : FV T) (mode : Mode), x.isfinite = true →
      (roundM x mode).isfinite = true ∧
      (roundM x mode).toRat.1 =
        JuliaLean.FloatFuncs.exactRound x.toRat.1 x.toRat.2 mode *
          ((roundM x mode).toRat.2 : Int)) :
    IntegerRoundSandwich ∧ IntegerRoundMonotone := by
  constructor
  · intro T x mode hx
    obtain ⟨hd, hu⟩ := sw_exactRound_sandwich x.toRat.1 x.toRat.2 mode
    exact ⟨sw_le_of_integral _ _ (h T x .Down hx).1 (h T x mode hx).1 _ _
        (h T x .Down hx).2 (h T x mode hx).2 hd,
      sw_le_of_integral _ _ (h T x mode hx).1 (h T x .Up hx).1 _ _
        (h T x mode hx).2 (h T x .Up hx).2 hu⟩
  · intro T x y mode hx hy hxy
    obtain ⟨hdx, _⟩ := Fl.toRat_key (sw_good T) x hx
    obtain ⟨hdy, _⟩ := Fl.toRat_key (sw_good T) y hy
    have hvalues := sw_exactRound_cross_mono _ _ _ _ hdx hdy
      (sw_rat_le_of_le x y hx hy hxy) mode
    exact sw_le_of_integral _ _ (h T x mode hx).1 (h T y mode hy).1 _ _
      (h T x mode hx).2 (h T y mode hy).2 hvalues

open SandwichPart2 in
theorem integerRound_order_of_narrow_integral_tiesUp_fixed
    (fixed : ∀ (T : FTy) (x : FV T) (z : Int), T ≠ .f64 → x.isfinite = true →
      x.toRat.1 = z * (x.toRat.2 : Int) → roundM x .NearestTiesUp = x) :
    IntegerRoundSandwich ∧ IntegerRoundMonotone := by
  apply integerRound_order_of_exact
  intro T x mode hx
  by_cases ht : T = .f64
  · subst T
    exact sw_roundM_exact x mode hx
  · by_cases hm : mode = .NearestTiesUp
    · subst mode
      exact TiesUpGrid.roundM_exact_narrow_tiesUp_of_integral_fixed fixed T x ht hx
    · exact roundM_exact_except_tiesUp T x mode hx hm

set_option maxRecDepth 32768 in
theorem integerRound_signedZero_fixed (T : FTy) (negative : Bool) (mode : Mode) :
    roundM (zero T negative) mode = zero T negative := by
  cases T <;> cases negative <;> cases mode <;> decide +kernel

theorem integerRoundIdempotent_signedZero (T : FTy) (negative : Bool) (mode : Mode) :
    (roundM (roundM (zero T negative) mode) mode).toBits =
      (roundM (zero T negative) mode).toBits := by
  simp only [integerRound_signedZero_fixed]

theorem signedZeros_le (T : FTy) (first second : Bool) :
    le (zero T first) (zero T second) = true := by
  cases T <;> cases first <;> cases second <;> decide

theorem integerRoundSandwich_signedZero (T : FTy) (negative : Bool) (mode : Mode) :
    le (roundM (zero T negative) .Down) (roundM (zero T negative) mode) = true ∧
    le (roundM (zero T negative) mode) (roundM (zero T negative) .Up) = true := by
  simp only [integerRound_signedZero_fixed, signedZeros_le, and_self]

theorem integerRoundMonotone_signedZeros (T : FTy) (first second : Bool) (mode : Mode) :
    le (roundM (zero T first) mode) (roundM (zero T second) mode) = true := by
  simp only [integerRound_signedZero_fixed, signedZeros_le]

/-- The split inverse-step branch cannot turn a finite input nonfinite,
including when the scale itself is zero or nonfinite.
Source invariant: `base/floatfuncs.jl:92-98`. -/
def SplitInverseStepFinite : Prop :=
  ∀ (T : FTy) (x scale : FV T) (mode : Mode), x.isfinite = true →
    (roundInvstepsqrt x scale mode).isfinite = true

theorem splitInverseStepFinite_proven : SplitInverseStepFinite := by
  intro T x scale mode hx
  dsimp only [roundInvstepsqrt]
  cases h : (div (div (roundM (mul (mul x scale) scale) mode) scale) scale).isfinite <;>
    simp [h, hx]

/-- Successful nonnegative-digit rounding of a finite value stays finite,
for all integer bases, modes and possible power-callee outcomes. -/
def NonnegativeDigitsFinite : Prop :=
  ∀ (T : FTy) (powI : FV T → Int → FV T)
    (powF : FV T → FV T → Jl (FV T)) (x y : FV T) (mode : Mode)
    (digits base : Int), x.isfinite = true → 0 ≤ digits →
    roundDigits powI powF x mode digits base = .ok y → y.isfinite = true

theorem inverseStepFiniteApplied {T : FTy} (x scale : FV T) (mode : Mode)
    (hx : x.isfinite = true) : (roundInvstep x scale mode).isfinite = true := by
  dsimp only [roundInvstep]
  cases h : (div (roundM (mul x scale) mode) scale).isfinite <;> simp [h, hx]

theorem nonnegativeDigitsFinite_proven : NonnegativeDigitsFinite := by
  intro T powI powF x y mode digits base hx hd h
  simp only [roundDigits, show digits ≥ 0 from hd, ↓reduceIte] at h
  split at h
  · cases h
    exact inverseStepFiniteApplied x _ mode hx
  · cases hp : powF (ofInt T base) (conv (div (ofInt .f64 digits) (ofInt .f64 2))) with
    | error e =>
      rw [hp] at h
      change Except.error e = Except.ok y at h
      cases h
    | ok scale =>
      simp [hp] at h
      cases h
      exact splitInverseStepFinite_proven T x scale mode hx

theorem finiteNotNaN {T : FTy} (x : FV T) (h : x.isfinite = true) :
    x.isnan = false := by
  simp_all [Fl.isfinite, Fl.isnan]

theorem zeroNotNaN (T : FTy) (s : Bool) : (zero T s).isnan = false := by
  cases T <;> cases s <;> decide

theorem infNotNaN (T : FTy) (s : Bool) : (inf T s).isnan = false := by
  cases T <;> cases s <;> decide

theorem stepNotNaNApplied {T : FTy} (x scale : FV T) (mode : Mode)
    (hx : x.isfinite = true) : (roundStep x scale mode).isnan = false := by
  dsimp only [roundStep]
  cases h : (mul (roundM (div x scale) mode) scale).isfinite
  · simp only [h, Bool.not_false, ↓reduceIte]
    split
    · split <;> first | exact infNotNaN _ _ | exact zeroNotNaN _ _
    · split
      · split <;> first | exact infNotNaN _ _ | exact zeroNotNaN _ _
      · exact finiteNotNaN x hx
  · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact finiteNotNaN _ h

theorem digitsNotNaNApplied {T : FTy} (powI : FV T → Int → FV T)
    (powF : FV T → FV T → Jl (FV T)) (x y : FV T) (mode : Mode)
    (digits base : Int) (hx : x.isfinite = true)
    (h : roundDigits powI powF x mode digits base = .ok y) : y.isnan = false := by
  by_cases hd : 0 ≤ digits
  · exact finiteNotNaN y (nonnegativeDigitsFinite_proven T powI powF x y mode digits base hx hd h)
  · simp [roundDigits, hd] at h
    cases h
    exact stepNotNaNApplied x _ mode hx

/-- Whether requested by `digits` or `sigdigits`, successful keyword rounding
does not introduce a NaN for a finite input.  The full domain includes arbitrary
integer bases and all seven modes.  A keyword is required because the supplied
dispatcher delegates its keyword-free arm to a different method.
Source invariants: `base/floatfuncs.jl:56-79,82-148`. -/
def KeywordFiniteInputNotNaN : Prop :=
  ∀ (T : FTy) (powI : FV T → Int → FV T)
    (powF : FV T → FV T → Jl (FV T)) (log10T lb : FV T → Jl (FV T))
    (x y : FV T) (mode : Mode) (digits sigdigits base : Option Int),
    x.isfinite = true → (digits ≠ none ∨ sigdigits ≠ none) →
    roundKw powI powF log10T x mode digits sigdigits base lb = .ok y →
    y.isnan = false

theorem keywordFiniteInputNotNaN_proven : KeywordFiniteInputNotNaN := by
  intro T powI powF log10T lb x y mode digits sigdigits base hx hk h
  cases digits with
  | some d =>
    cases sigdigits with
    | some s => simp [roundKw] at h
    | none =>
      simp only [roundKw, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      exact digitsNotNaNApplied powI powF x y mode d (base.getD 10) hx h
  | none =>
    cases sigdigits with
    | none => simp at hk
    | some s =>
      simp only [roundKw, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        roundSigdigits] at h
      cases hh : hidigit log10T x (base.getD 10) lb with
      | error e =>
        rw [hh] at h
        change Except.error e = Except.ok y at h
        cases h
      | ok high =>
        simp [hh] at h
        exact digitsNotNaNApplied powI powF x y mode (s - high) (base.getD 10) hx h

/-- Stronger directed-order candidate for positive finite scale rounding.
Nonbinary scaling may violate this exact-order strengthening, so any witness
must be checked in Julia and labelled with the documented accuracy caveat. -/
def InverseStepDirectedOrder : Prop :=
  ∀ (T : FTy) (x scale : FV T), x.isfinite = true →
    scale.isfinite = true → lt (zero T) scale = true →
    le (roundInvstep x scale .Down) x = true ∧
    le x (roundInvstep x scale .Up) = true ∧
    le (abs (roundInvstep x scale .ToZero)) (abs x) = true ∧
    le (abs x) (abs (roundInvstep x scale .FromZero)) = true

/-- `0.3 * 3` in Float64, equivalently the predecessor of the literal `0.9`. -/
def directedInput : FV .f64 := Fl.ofBits 0x3feccccccccccccc
def directedScale : FV .f64 := ofInt .f64 10

set_option maxRecDepth 32768 in
theorem directed_order_values :
    (roundInvstep directedInput directedScale .Down).toBits = 0x3feccccccccccccd ∧
    le (roundInvstep directedInput directedScale .Down) directedInput = false := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem inverseStepDirectedOrder_refuted : ¬ InverseStepDirectedOrder := by
  intro h
  have hc := h .f64 directedInput directedScale
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hf := hc.1
  rw [directed_order_values.2] at hf
  contradiction

/-- The meaning of `RoundFromZero` is independent of the precision keywords:
it agrees with upward rounding for nonnegative inputs and downward rounding
for negative inputs.  Power and logarithm callees are shared between both
sides, so this is a cross-mode contract, not a power-accuracy assumption.
`base/floatfuncs.jl:160-162` gives the mode's source definition. -/
def FromZeroKeywordConsistent : Prop :=
  ∀ (T : FTy) (powI : FV T → Int → FV T)
    (powF : FV T → FV T → Jl (FV T)) (log10T lb : FV T → Jl (FV T))
    (x : FV T) (digits sigdigits base : Option Int),
    x.isfinite = true → (digits ≠ none ∨ sigdigits ≠ none) →
    roundKw powI powF log10T x .FromZero digits sigdigits base lb =
      roundKw powI powF log10T x (if x.signbit then .Down else .Up)
        digits sigdigits base lb

/-- Callee fixture for one witness: the only requested integer power is
`Float64(2)^1024`, whose IEEE result is positive infinity.  It is not offered
as a general Julia power model; the other callbacks are not called. -/
def overflowPowerFixture (_ : FV .f64) (_ : Int) : FV .f64 := inf .f64
def unusedPowerFixture (_ _ : FV .f64) : Jl (FV .f64) := .ok (zero .f64)
def unusedLogFixture (_ : FV .f64) : Jl (FV .f64) := .ok (zero .f64)
def coarseOne : FV .f64 := ofInt .f64 1

set_option maxRecDepth 32768 in
theorem fromZero_coarse_values :
    roundKw overflowPowerFixture unusedPowerFixture unusedLogFixture coarseOne
      .FromZero (some (-1024)) none (some 2) unusedLogFixture = .ok (zero .f64) ∧
    roundKw overflowPowerFixture unusedPowerFixture unusedLogFixture coarseOne
      .Up (some (-1024)) none (some 2) unusedLogFixture = .ok (inf .f64) := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem fromZeroKeywordConsistent_refuted : ¬ FromZeroKeywordConsistent := by
  intro h
  have hc := h .f64 overflowPowerFixture unusedPowerFixture unusedLogFixture
    unusedLogFixture coarseOne (some (-1024)) none (some 2)
    (by decide +kernel) (by simp)
  have hs : coarseOne.signbit = false := by decide +kernel
  simp only [hs, Bool.false_eq_true, ↓reduceIte] at hc
  rw [fromZero_coarse_values.1, fromZero_coarse_values.2] at hc
  have hne : (zero .f64 : FV .f64) ≠ inf .f64 := by decide +kernel
  exact hne (Except.ok.inj hc)

/-- All keyword-rounding modes should remain between the corresponding floor
and ceil.  This is a cross-mode relation, not an assertion that decimal scaling
is exact.  The witness uses base two. -/
def KeywordRoundSandwich : Prop :=
  ∀ (T : FTy) (powI : FV T → Int → FV T)
    (powF : FV T → FV T → Jl (FV T)) (log10T lb : FV T → Jl (FV T))
    (x lower y upper : FV T) (mode : Mode) (digits sigdigits base : Option Int),
    x.isfinite = true → 1 < base.getD 10 →
    roundKw powI powF log10T x .Down digits sigdigits base lb = .ok lower →
    roundKw powI powF log10T x mode digits sigdigits base lb = .ok y →
    roundKw powI powF log10T x .Up digits sigdigits base lb = .ok upper →
    le lower y = true ∧ le y upper = true

/-- The only power requested by this witness is `Float16(2)^15=32768`.
The significant-digit dispatcher computes `hidigit(floatmax(Float16),2)=16`.
Neither logarithm callback nor the floating-exponent power callback is called. -/
def halfCoarsePowerFixture (_ : FV .f16) (_ : Int) : FV .f16 := ofInt .f16 32768
def halfUnusedPowerFixture (_ _ : FV .f16) : Jl (FV .f16) := .ok (zero .f16)
def halfUnusedLogFixture (_ : FV .f16) : Jl (FV .f16) := .ok (zero .f16)
def halfLargest : FV .f16 := Fl.ofBits 0x7bff

set_option maxRecDepth 32768 in
theorem keyword_sandwich_values :
    roundKw halfCoarsePowerFixture halfUnusedPowerFixture halfUnusedLogFixture halfLargest
      .Down none (some 1) (some 2) halfUnusedLogFixture = .ok (ofInt .f16 32768) ∧
    roundKw halfCoarsePowerFixture halfUnusedPowerFixture halfUnusedLogFixture halfLargest
      .Nearest none (some 1) (some 2) halfUnusedLogFixture = .ok (zero .f16) ∧
    roundKw halfCoarsePowerFixture halfUnusedPowerFixture halfUnusedLogFixture halfLargest
      .Up none (some 1) (some 2) halfUnusedLogFixture = .ok (inf .f16) := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem keywordRoundSandwich_refuted : ¬ KeywordRoundSandwich := by
  intro h
  have hc := h .f16 halfCoarsePowerFixture halfUnusedPowerFixture halfUnusedLogFixture
    halfUnusedLogFixture halfLargest (ofInt .f16 32768) (zero .f16) (inf .f16)
    .Nearest none (some 1) (some 2) (by decide +kernel) (by decide)
    keyword_sandwich_values.1 keyword_sandwich_values.2.1 keyword_sandwich_values.2.2
  have hbad : le (ofInt .f16 32768) (zero .f16) = false := by decide +kernel
  rw [hbad] at hc
  contradiction

private def roundintsReasonableInt (x : Int) : Prop := x.natAbs ≤ 2 ^ 31

private def roundintsReasonableFl {f : Fmt} (x : Fl f) : Prop :=
  x.isfinite = false ∨ x.iszero = true ∨
    2 * ((x.expField : Int) - f.bias).natAbs + 2 ≤ f.bias

private def roundintsReasonableOption (o : Option Int) : Prop :=
  ∀ n, o = some n → roundintsReasonableInt n

private theorem roundintsReasonableOption_none : roundintsReasonableOption none := by
  intro n hn
  cases hn

private theorem roundintsReasonableOption_some {n : Int}
    (hn : roundintsReasonableInt n) : roundintsReasonableOption (some n) := by
  intro m hm
  have hnm : n = m := Option.some.inj hm
  cases hnm
  exact hn

private theorem roundints_directedInput_reasonable :
    roundintsReasonableFl directedInput := by
  apply Or.inr
  apply Or.inr
  change 2 * ((1022 : Int) - 1023).natAbs + 2 ≤ 1023
  decide

private theorem roundints_directedScale_reasonable :
    roundintsReasonableFl directedScale := by
  apply Or.inr
  apply Or.inr
  change 2 * ((1026 : Int) - 1023).natAbs + 2 ≤ 1023
  decide

private theorem roundints_coarseOne_reasonable :
    roundintsReasonableFl coarseOne := by
  apply Or.inr
  apply Or.inr
  change 2 * ((1023 : Int) - 1023).natAbs + 2 ≤ 1023
  decide

private theorem roundints_directedInput_finite : directedInput.isfinite = true := by
  rfl

private theorem roundints_directedScale_finite : directedScale.isfinite = true := by
  rfl

private theorem roundints_directedScale_positive :
    lt (zero .f64) directedScale = true := by
  rfl

private theorem roundints_coarseOne_finite : coarseOne.isfinite = true := by
  rfl

private theorem roundints_coarseOne_signbit : coarseOne.signbit = false := by
  rfl

private theorem roundints_zero_ne_inf : (zero .f64 : FV .f64) ≠ inf .f64 := by
  intro h
  have hf := congrArg (fun z : FV .f64 => z.isfinite) h
  change true = false at hf
  cases hf

/-- An independent source-fidelity requirement for the two power callees on the
positive bases and nonnegative exponents used by `_round_digits`. This makes no
assertion about rounding modes, returned digit counts, or the desired sandwich.
See base/floatfuncs.jl:116-130 and base/special/pow.jl:7-30,34-56,58-89. -/
private def roundintsNonnegativePowerCallees {T : FTy}
    (powI : FV T → Int → FV T) (powF : FV T → FV T → Jl (FV T)) : Prop :=
  (∀ (base exponent : Int),
    1 < base → 0 ≤ exponent →
    (powI (ofInt T base) exponent).signbit = false ∧
    (powI (ofInt T base) exponent).isnan = false) ∧
  (∀ (base : Int) (exponent result : FV T),
    1 < base → le (zero T) exponent = true →
    powF (ofInt T base) exponent = .ok result →
    result.signbit = false ∧ result.isnan = false)

/-- The finite-input statement with the supplied float restriction. -/
def IntegerRoundIdempotentReasonable : Prop :=
  ∀ (T : FTy) (x : FV T) (mode : Mode),
    roundintsReasonableFl x → x.isfinite = true →
    (roundM (roundM x mode) mode).toBits = (roundM x mode).toBits

theorem IntegerRoundIdempotentReasonable_weaken :
    IntegerRoundIdempotent → IntegerRoundIdempotentReasonable := by
  intro h T x mode _ hx
  apply h T x mode hx

theorem integerRoundIdempotent_proven : IntegerRoundIdempotent := by
  intro T x mode hx
  exact congrArg Fl.toBits (IntegerStructure.integer_round_idempotent_finite T x
    (fun S s => integerRound_signedZero_fixed S s .NearestTiesUp) mode hx)

theorem IntegerRoundIdempotentReasonable_proven : IntegerRoundIdempotentReasonable :=
  IntegerRoundIdempotentReasonable_weaken integerRoundIdempotent_proven

/-- The sandwich statement with the supplied float restriction. -/
def IntegerRoundSandwichReasonable : Prop :=
  ∀ (T : FTy) (x : FV T) (mode : Mode),
    roundintsReasonableFl x → x.isfinite = true →
    le (roundM x .Down) (roundM x mode) = true ∧
    le (roundM x mode) (roundM x .Up) = true

theorem IntegerRoundSandwichReasonable_weaken :
    IntegerRoundSandwich → IntegerRoundSandwichReasonable := by
  intro h T x mode _ hx
  apply h T x mode hx

/-- Both independent float inputs receive the supplied restriction. -/
def IntegerRoundMonotoneReasonable : Prop :=
  ∀ (T : FTy) (x y : FV T) (mode : Mode),
    roundintsReasonableFl x → roundintsReasonableFl y →
    x.isfinite = true → y.isfinite = true → le x y = true →
    le (roundM x mode) (roundM y mode) = true

theorem IntegerRoundMonotoneReasonable_weaken :
    IntegerRoundMonotone → IntegerRoundMonotoneReasonable := by
  intro h T x y mode _ _ hx hy hxy
  apply h T x y mode hx hy hxy

private theorem integerRound_order : IntegerRoundSandwich ∧ IntegerRoundMonotone :=
  integerRound_order_of_narrow_integral_tiesUp_fixed fun T x z _ hx hv =>
    IntegerStructure.roundTiesUp_integral_fixed T x z
      (fun S s => integerRound_signedZero_fixed S s .NearestTiesUp) hx hv

theorem integerRoundSandwich_proven : IntegerRoundSandwich := integerRound_order.1

theorem integerRoundMonotone_proven : IntegerRoundMonotone := integerRound_order.2

theorem integerRoundSandwichReasonable_proven : IntegerRoundSandwichReasonable :=
  IntegerRoundSandwichReasonable_weaken integerRoundSandwich_proven

theorem integerRoundMonotoneReasonable_proven : IntegerRoundMonotoneReasonable :=
  IntegerRoundMonotoneReasonable_weaken integerRoundMonotone_proven

/-- Both the rounded input and its inverse step are restricted. -/
def InverseStepDirectedOrderReasonable : Prop :=
  ∀ (T : FTy) (x scale : FV T),
    roundintsReasonableFl x → roundintsReasonableFl scale →
    x.isfinite = true → scale.isfinite = true → lt (zero T) scale = true →
    le (roundInvstep x scale .Down) x = true ∧
    le x (roundInvstep x scale .Up) = true ∧
    le (abs (roundInvstep x scale .ToZero)) (abs x) = true ∧
    le (abs x) (abs (roundInvstep x scale .FromZero)) = true

theorem InverseStepDirectedOrderReasonable_weaken :
    InverseStepDirectedOrder → InverseStepDirectedOrderReasonable := by
  intro h T x scale _ _ hx hs hpos
  apply h T x scale hx hs hpos

theorem InverseStepDirectedOrderReasonable_refuted :
    ¬ InverseStepDirectedOrderReasonable := by
  intro h
  have hc := h .f64 directedInput directedScale
    roundints_directedInput_reasonable roundints_directedScale_reasonable
    roundints_directedInput_finite roundints_directedScale_finite
    roundints_directedScale_positive
  have hf := hc.1
  rw [directed_order_values.2] at hf
  cases hf

/-- The input and every present integer keyword receive the supplied bound.
Power and logarithm results are outputs and remain unrestricted. -/
def FromZeroKeywordConsistentReasonable : Prop :=
  ∀ (T : FTy) (powI : FV T → Int → FV T)
    (powF : FV T → FV T → Jl (FV T)) (log10T lb : FV T → Jl (FV T))
    (x : FV T) (digits sigdigits base : Option Int),
    roundintsReasonableFl x → roundintsReasonableOption digits →
    roundintsReasonableOption sigdigits → roundintsReasonableOption base →
    x.isfinite = true → (digits ≠ none ∨ sigdigits ≠ none) →
    roundKw powI powF log10T x .FromZero digits sigdigits base lb =
      roundKw powI powF log10T x (if x.signbit then .Down else .Up)
        digits sigdigits base lb

theorem FromZeroKeywordConsistentReasonable_weaken :
    FromZeroKeywordConsistent → FromZeroKeywordConsistentReasonable := by
  intro h T powI powF log10T lb x digits sigdigits base _ _ _ _ hx hk
  apply h T powI powF log10T lb x digits sigdigits base hx hk

theorem FromZeroKeywordConsistentReasonable_refuted :
    ¬ FromZeroKeywordConsistentReasonable := by
  intro h
  have hd : roundintsReasonableOption (some (-1024)) := by
    apply roundintsReasonableOption_some
    change (1024 : Nat) ≤ 2 ^ 31
    decide
  have hb : roundintsReasonableOption (some 2) := by
    apply roundintsReasonableOption_some
    change (2 : Nat) ≤ 2 ^ 31
    decide
  have hc := h .f64 overflowPowerFixture unusedPowerFixture unusedLogFixture
    unusedLogFixture coarseOne (some (-1024)) none (some 2)
    roundints_coarseOne_reasonable hd roundintsReasonableOption_none hb
    roundints_coarseOne_finite (by simp)
  simp only [roundints_coarseOne_signbit, Bool.false_eq_true, ↓reduceIte] at hc
  rw [fromZero_coarse_values.1, fromZero_coarse_values.2] at hc
  exact roundints_zero_ne_inf (Except.ok.inj hc)

/-- Only `x` is an arithmetic input here. `lower`, `y` and `upper` are
returned values, so they deliberately receive no range restrictions. -/
def KeywordRoundSandwichReasonable : Prop :=
  ∀ (T : FTy) (powI : FV T → Int → FV T)
    (powF : FV T → FV T → Jl (FV T)) (log10T lb : FV T → Jl (FV T))
    (x lower y upper : FV T) (mode : Mode) (digits sigdigits base : Option Int),
    roundintsReasonableFl x → roundintsReasonableOption digits →
    roundintsReasonableOption sigdigits → roundintsReasonableOption base →
    x.isfinite = true → 1 < base.getD 10 →
    roundKw powI powF log10T x .Down digits sigdigits base lb = .ok lower →
    roundKw powI powF log10T x mode digits sigdigits base lb = .ok y →
    roundKw powI powF log10T x .Up digits sigdigits base lb = .ok upper →
    le lower y = true ∧ le y upper = true

theorem KeywordRoundSandwichReasonable_weaken :
    KeywordRoundSandwich → KeywordRoundSandwichReasonable := by
  intro h T powI powF log10T lb x lower y upper mode digits sigdigits base
    _ _ _ _ hx hb hlo hy hhi
  apply h T powI powF log10T lb x lower y upper mode digits sigdigits base
    hx hb hlo hy hhi

private def negativeStepFixture (_ : FV .f16) (_ : Int) : FV .f16 := ofInt .f16 (-2)

set_option maxRecDepth 32768 in
/-- The quantified power callback can return a negative step for a positive
base. Julia's installed power method cannot produce this witness. -/
theorem keywordRoundSandwichReasonable_model_refuted :
    ¬ KeywordRoundSandwichReasonable := by
  intro h
  have hx : roundintsReasonableFl (ofInt .f16 1) := by
    apply Or.inr
    apply Or.inr
    change 2 * ((15 : Int) - 15).natAbs + 2 ≤ 15
    decide
  have hd : roundintsReasonableOption (some (-1)) := by
    apply roundintsReasonableOption_some
    change (1 : Nat) ≤ 2 ^ 31
    decide
  have hb : roundintsReasonableOption (some 2) := by
    apply roundintsReasonableOption_some
    change (2 : Nat) ≤ 2 ^ 31
    decide
  have hc := h .f16 negativeStepFixture halfUnusedPowerFixture halfUnusedLogFixture
    halfUnusedLogFixture (ofInt .f16 1) (ofInt .f16 2) (zero .f16) (zero .f16)
    .ToZero (some (-1)) none (some 2)
    hx hd roundintsReasonableOption_none hb (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hbad : le (ofInt .f16 2) (zero .f16) = false := by decide +kernel
  have hlo := hc.1
  rw [hbad] at hlo
  cases hlo

/-- Proposed corrected statement for the reasonable tier. The numeric tier and
output range policy are unchanged. The new premise specifies an independent
property of the installed power callees; it is stated without a proof. -/
def KeywordRoundSandwichReasonableCorrected : Prop :=
  ∀ (T : FTy) (powI : FV T → Int → FV T)
    (powF : FV T → FV T → Jl (FV T)) (log10T lb : FV T → Jl (FV T))
    (x lower y upper : FV T) (mode : Mode) (digits sigdigits base : Option Int),
    roundintsNonnegativePowerCallees powI powF →
    roundintsReasonableFl x → roundintsReasonableOption digits →
    roundintsReasonableOption sigdigits → roundintsReasonableOption base →
    x.isfinite = true → 1 < base.getD 10 →
    roundKw powI powF log10T x .Down digits sigdigits base lb = .ok lower →
    roundKw powI powF log10T x mode digits sigdigits base lb = .ok y →
    roundKw powI powF log10T x .Up digits sigdigits base lb = .ok upper →
    le lower y = true ∧ le y upper = true

def entries : List JuliaLean.Registry.Entry := [
  { id := "roundints.round.integer_idempotent"
    juliaFile := "base/floatfuncs.jl", juliaFns := ["round", "trunc", "floor", "ceil"]
    statement := "Every integer-rounding mode is bitwise idempotent on every finite IEEE value."
    source := "base/rounding.jl:51-110,337, integer-result invariant"
    status := .proven, prop := ``IntegerRoundIdempotent, thm := some ``integerRoundIdempotent_proven
    rprop := some ``IntegerRoundIdempotentReasonable
    rweaken := some ``IntegerRoundIdempotentReasonable_weaken
    rstatus := .proven, rthm := some ``IntegerRoundIdempotentReasonable_proven },
  { id := "roundints.round.integer_sandwich"
    juliaFile := "base/floatfuncs.jl", juliaFns := ["round", "trunc", "floor", "ceil"]
    statement := "Every integer-rounding mode produces a value between floor and ceil of the input."
    source := "base/rounding.jl:51-110, definitions of the seven rounding modes"
    status := .proven, prop := ``IntegerRoundSandwich, thm := some ``integerRoundSandwich_proven
    rprop := some ``IntegerRoundSandwichReasonable
    rweaken := some ``IntegerRoundSandwichReasonable_weaken
    rstatus := .proven, rthm := some ``integerRoundSandwichReasonable_proven },
  { id := "roundints.round.integer_monotone"
    juliaFile := "base/floatfuncs.jl", juliaFns := ["round", "trunc", "floor", "ceil"]
    statement := "Every integer-rounding mode is monotone on all finite IEEE inputs."
    source := "base/rounding.jl:51-110, order invariant of rounding modes"
    status := .proven, prop := ``IntegerRoundMonotone, thm := some ``integerRoundMonotone_proven
    rprop := some ``IntegerRoundMonotoneReasonable
    rweaken := some ``IntegerRoundMonotoneReasonable_weaken
    rstatus := .proven, rthm := some ``integerRoundMonotoneReasonable_proven },
  { id := "roundints.round.split_inverse_step_finite"
    juliaFile := "base/floatfuncs.jl", juliaFns := ["_round_invstepsqrt", "round"]
    statement := "Split inverse-step rounding preserves finiteness for finite inputs, all scales and all modes."
    source := "base/floatfuncs.jl:92-98, finite fallback invariant"
    status := .proven, prop := ``SplitInverseStepFinite
    thm := some ``splitInverseStepFinite_proven },
  { id := "roundints.round.nonnegative_digits_finite"
    juliaFile := "base/floatfuncs.jl", juliaFns := ["round", "trunc", "floor", "ceil"]
    statement := "Successful nonnegative-digit rounding of a finite input is finite for all modes and integer bases."
    source := "base/floatfuncs.jl:116-130, inverse-step overflow fallback invariant"
    status := .proven, prop := ``NonnegativeDigitsFinite
    thm := some ``nonnegativeDigitsFinite_proven
    notes := "Universal in both power callees; errors may propagate but successful results are finite." },
  { id := "roundints.round.keyword_finite_input_not_nan"
    juliaFile := "base/floatfuncs.jl", juliaFns := ["round", "trunc", "floor", "ceil"]
    statement := "Successful digits or sigdigits rounding of a finite input never produces NaN, for every base and rounding mode."
    source := "base/floatfuncs.jl:56-148, source safety invariant"
    status := .proven, prop := ``KeywordFiniteInputNotNaN
    thm := some ``keywordFiniteInputNotNaN_proven
    notes := "Includes negative digits and sigdigits and arbitrary power/logarithm callbacks." },
  { id := "roundints-round-directed-order"
    juliaFile := "base/floatfuncs.jl", juliaFns := ["floor", "ceil", "trunc", "round"]
    statement := "Positive finite inverse-step rounding respects all four directed order bounds."
    source := "base/rounding.jl: rounding direction; strengthened through possibly inexact scaling"
    status := .refuted, prop := ``InverseStepDirectedOrder
    thm := some ``inverseStepDirectedOrder_refuted
    rprop := some ``InverseStepDirectedOrderReasonable
    rweaken := some ``InverseStepDirectedOrderReasonable_weaken
    rstatus := .refuted
    rthm := some ``InverseStepDirectedOrderReasonable_refuted
    notes := "For x=0.3*3, floor(x; digits=1)=0.9>x. Julia confirms the exact model output. This is an exact-order strengthening covered by the documentation's nonbinary-rounding caveat; it is not an unqualified Julia bug claim." },
  { id := "roundints-round-fromzero-coarse"
    juliaFile := "base/floatfuncs.jl", juliaFns := ["round", "RoundFromZero"]
    statement := "Keyword rounding away from zero agrees with the corresponding signed directed rounding mode."
    source := "base/floatfuncs.jl:160-162 and rounding-mode semantics, applied to digits/sigdigits"
    status := .refuted, prop := ``FromZeroKeywordConsistent
    thm := some ``fromZeroKeywordConsistent_refuted
    rprop := some ``FromZeroKeywordConsistentReasonable
    rweaken := some ``FromZeroKeywordConsistentReasonable_weaken
    rstatus := .refuted
    rthm := some ``FromZeroKeywordConsistentReasonable_refuted
    notes := "round(1.0, RoundFromZero; digits=-1024, base=2) returns +0.0, while RoundUp returns +Inf. The sole power callback is 2.0^1024=Inf; all other callbacks are unused. Julia confirmation: repro/roundints-round-fromzero-coarse.jl." },
  { id := "roundints-round-keyword-sandwich"
    juliaFile := "base/floatfuncs.jl", juliaFns := ["round", "floor", "ceil"]
    statement := "Every successful keyword-rounding mode lies between the corresponding floor and ceil results."
    source := "base/rounding.jl:51-110,330-353, cross-mode direction consistency"
    status := .refuted, prop := ``KeywordRoundSandwich, thm := some ``keywordRoundSandwich_refuted
    rprop := some ``KeywordRoundSandwichReasonable
    rweaken := some ``KeywordRoundSandwichReasonable_weaken
    issue := "none found (queries: Float16 floatmax round sigdigits overflow; JuliaLang/julia#46596 concerns decimal scale accuracy)"
    notes := "For Float16 floatmax, sigdigits=1 and base=2, floor returns 32768, round returns 0 and ceil returns Inf; see repro/roundints-round-keyword-sandwich.jl. The reasonable-tier model also admits negative power results for a positive base, which Julia cannot return." }
]

end JuliaLean.Proofs.Search.roundints.Rounding
