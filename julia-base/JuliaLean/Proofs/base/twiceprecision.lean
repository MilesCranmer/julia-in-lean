import JuliaLean.base.twiceprecision
import JuliaLean.Registry.Types
import JuliaLean.Reasonable
import JuliaLean.Proofs.base.float
import JuliaLean.Proofs.base.math
import JuliaLean.Proofs.RemainingGaps.Arithmetic.DivisionArguments
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RoundTrip
import JuliaLean.Proofs.RemainingGaps.Arithmetic.Nearest
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RemainderSigned
import JuliaLean.Proofs.base.twiceprecision.gaps.round64

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option linter.unusedSimpArgs false

namespace JuliaLean.Proofs.base.twiceprecision

open JuliaLean JuliaLean.Promotion JuliaLean.Registry JuliaLean.base.twiceprecision JuliaLean.base.range

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun hc => Except.ok.inj hc |> h)
  | .error a, .error b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun hc => Except.error.inj hc |> h)
  | .ok _, .error _ => isFalse (by intro h; cases h)
  | .error _, .ok _ => isFalse (by intro h; cases h)

def floatFraction (x : F64) : Int × Int :=
  let (n, d) := x.toRat
  (n, Int.ofNat d)

def fractionAdd (x y : Int × Int) : Int × Int :=
  (x.1 * y.2 + y.1 * x.2, x.2 * y.2)

def fractionMul (x y : Int × Int) : Int × Int := (x.1 * y.1, x.2 * y.2)

def fractionEq (x y : Int × Int) : Prop := x.1 * y.2 = y.1 * x.2

instance (x y : Int × Int) : Decidable (fractionEq x y) := by
  unfold fractionEq; infer_instance

def exactFloatSum (hi lo x y : F64) : Prop :=
  fractionEq (fractionAdd (floatFraction hi) (floatFraction lo))
    (fractionAdd (floatFraction x) (floatFraction y))

def exactTpFraction (x : TwicePrecision F64) : Int × Int :=
  fractionAdd (floatFraction x.hi) (floatFraction x.lo)

def decF64 (n : Int) (d : Nat := 1) : F64 :=
  Fl.roundRat n d false

def isOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

def exactSplit (i : JInt .i64) (p : JlX (F64 × F64)) : Prop :=
  match p with
  | .ok (hi, lo) =>
    let (nh, dh) := hi.toRat
    let (nl, dl) := lo.toRat
    0 < dh ∧ 0 < dl ∧ nh * (dl : Int) + nl * (dh : Int) = i.val * (dh * dl : Nat)
  | .error _ => False

instance (i : JInt .i64) (p : JlX (F64 × F64)) : Decidable (exactSplit i p) := by
  unfold exactSplit; split <;> infer_instance

-- 1. SplitprecExact
def SplitprecExact : Prop :=
  ∀ i : JInt .i64, exactSplit i (splitprecF64 i) ∧
    ∃ tp, tpFromIntegerF64 i = .ok tp ∧ exactSplit i (.ok (tp.hi, tp.lo))

theorem splitprecExact_refuted : ¬ SplitprecExact := by
  intro h
  exact absurd (h (JuliaLean.base.int.typemax .i64)).1 (by decide +kernel)

-- 2. LinspaceFloatSucceeds
def LinspaceFloatSucceeds : Prop :=
  ∀ (a b : F64) (len : JInt .i64),
    JuliaLean.base.float.isfinite_IEEEFloat a = true →
    JuliaLean.base.float.isfinite_IEEEFloat b = true →
    2 ≤ len.val →
    isOk (rangeStartStopLengthF64 a b len) = true ∧
    isOk (linspaceFloatF64 a b len) = true

theorem linspaceFloatSucceeds_refuted : ¬ LinspaceFloatSucceeds := by
  intro h
  exact absurd (h (decF64 (10^15)) (decF64 (10^15 + 1)) (JuliaLean.base.int.lit .i64 10000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).1 (by decide +kernel)

-- 3. LinspaceFloatEndpoints
def LinspaceFloatEndpoints : Prop :=
  ∀ (a b : F64) (len : JInt .i64) (r : SRLF64),
    JuliaLean.base.float.isfinite_IEEEFloat a = true →
    JuliaLean.base.float.isfinite_IEEEFloat b = true →
    2 ≤ len.val →
    (rangeStartStopLengthF64 a b len = .ok r ∨ linspaceFloatF64 a b len = .ok r) →
    ∃ fst lst, srlFirstF64 r = .ok fst ∧ srlLastF64 r = .ok lst ∧
      JuliaLean.base.float.eq_IEEEFloat fst a = true ∧
      JuliaLean.base.float.eq_IEEEFloat lst b = true

theorem linspaceFloatEndpoints_refuted : ¬ LinspaceFloatEndpoints := by
  intro h
  have hbad : (match linspaceFloatF64 (JuliaLean.base.float.one_float .f64)
      (decF64 1 (10^14)) (JuliaLean.base.int.lit .i64 24) with
    | .ok r => match srlLastF64 r with
      | .ok lst => !JuliaLean.base.float.eq_IEEEFloat lst (decF64 1 (10^14))
      | .error _ => false
    | .error _ => false) = true := by decide +kernel
  revert hbad
  cases hr : linspaceFloatF64 (JuliaLean.base.float.one_float .f64)
      (decF64 1 (10^14)) (JuliaLean.base.int.lit .i64 24) with
  | error _ => simp
  | ok r =>
    intro hbad
    obtain ⟨fst, lst, _, hlst, _, heq⟩ := h (JuliaLean.base.float.one_float .f64)
      (decF64 1 (10^14)) (JuliaLean.base.int.lit .i64 24) r
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr hr)
    simp [hlst, heq] at hbad

-- 4. ColonFirst
def ColonFirst : Prop :=
  ∀ (a s b : F64) (r : SRLF64),
    JuliaLean.base.float.isfinite_IEEEFloat a = true →
    JuliaLean.base.float.isfinite_IEEEFloat b = true →
    JuliaLean.base.float.isnan_IEEEFloat s = false →
    JuliaLean.base.float.iszero_float s = false →
    colonF64 a s b = .ok r →
    1 ≤ r.len.val →
    ∃ fst, srlFirstF64 r = .ok fst ∧ JuliaLean.base.float.eq_IEEEFloat fst a = true

theorem colonFirst_refuted : ¬ ColonFirst := by
  intro h
  have hbad : (match colonF64 (JuliaLean.base.float.zero_float .f64)
      (JuliaLean.base.float.inf_float .f64) (JuliaLean.base.float.one_float .f64) with
    | .ok r => decide (1 ≤ r.len.val) && (match srlFirstF64 r with
      | .ok fst => !JuliaLean.base.float.eq_IEEEFloat fst (JuliaLean.base.float.zero_float .f64)
      | .error _ => true)
    | .error _ => false) = true := by decide +kernel
  revert hbad
  cases hr : colonF64 (JuliaLean.base.float.zero_float .f64)
      (JuliaLean.base.float.inf_float .f64) (JuliaLean.base.float.one_float .f64) with
  | error _ => simp
  | ok r =>
    intro hbad
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad
    obtain ⟨fst, hfst, heq⟩ := h (JuliaLean.base.float.zero_float .f64)
      (JuliaLean.base.float.inf_float .f64) (JuliaLean.base.float.one_float .f64) r
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr hbad.1
    have h2 := hbad.2
    simp [hfst, heq] at h2

-- 5. ColonEmpty
def ColonEmpty : Prop :=
  ∀ (a s b : F64) (r : SRLF64),
    JuliaLean.base.float.isfinite_IEEEFloat a = true →
    JuliaLean.base.float.isfinite_IEEEFloat s = true →
    JuliaLean.base.float.isfinite_IEEEFloat b = true →
    JuliaLean.base.float.lt_IEEEFloat (JuliaLean.base.float.zero_float .f64) s = true →
    JuliaLean.base.float.lt_IEEEFloat b a = true →
    colonF64 a s b = .ok r →
    r.len.val = 0

theorem colonEmpty_refuted : ¬ ColonEmpty := by
  intro h
  have hbad : (match colonF64 (decF64 1 (10^300)) (decF64 (10^30) 1)
      (JuliaLean.base.float.zero_float .f64) with
    | .ok r => decide (r.len.val ≠ 0)
    | .error _ => false) = true := by decide +kernel
  revert hbad
  cases hr : colonF64 (decF64 1 (10^300)) (decF64 (10^30) 1)
      (JuliaLean.base.float.zero_float .f64) with
  | error _ => simp
  | ok r =>
    intro hbad
    simp only [decide_eq_true_eq] at hbad
    exact hbad (h _ _ _ r (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hr)

def ColonEmptyReasonable : Prop :=
  ∀ (a s b : F64) (r : SRLF64),
    Reasonable.ReasonableFl a → Reasonable.ReasonableFl s → Reasonable.ReasonableFl b →
    JuliaLean.base.float.isfinite_IEEEFloat a = true →
    JuliaLean.base.float.isfinite_IEEEFloat s = true →
    JuliaLean.base.float.isfinite_IEEEFloat b = true →
    JuliaLean.base.float.lt_IEEEFloat (JuliaLean.base.float.zero_float .f64) s = true →
    JuliaLean.base.float.lt_IEEEFloat b a = true →
    colonF64 a s b = .ok r →
    r.len.val = 0

theorem colonEmptyReasonable_weaken : ColonEmpty → ColonEmptyReasonable :=
  fun h a s b r _ _ _ => h a s b r

theorem colonEmptyReasonable_refuted : ¬ ColonEmptyReasonable := by
  intro h
  let a := decF64 1 16100003
  let s := decF64 12000001 14000009
  let b := decF64 1 16777213
  have hbad : (match colonF64 a s b with
    | .ok r => decide (r.len.val ≠ 0)
    | .error _ => false) = true := by decide +kernel
  revert hbad
  cases hr : colonF64 a s b with
  | error _ => simp
  | ok r =>
    intro hbad
    simp only [decide_eq_true_eq] at hbad
    exact hbad (h a s b r (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hr)

-- 6. ColonDecimal
def ColonDecimal : Prop :=
  ∀ (a s b : Int) (places : Nat),
    places ≤ 3 → 0 < s → a ≤ b → -(10^9) ≤ a → b ≤ 10^9 → s ≤ 10^9 →
    let scale := 10 ^ places
    let start := decF64 a scale
    let step := decF64 s scale
    let stop := decF64 b scale
    ∀ r, colonF64 start step stop = .ok r →
      r.len.val = (b - a) / s + 1 ∧
      ∀ k : Nat, (k : Int) < r.len.val →
        srlGetF64 r (JuliaLean.base.int.lit .i64 (k + 1)) = .ok (decF64 (a + k * s) scale)

def decimalThresholdRange : SRLF64 :=
  ⟨⟨Fl.ofBits 0, Fl.ofBits 0⟩, ⟨Fl.ofBits 0x3fb999999999999a, Fl.ofBits 0⟩,
    JuliaLean.base.int.lit .i64 167772171, JuliaLean.base.int.lit .i64 1⟩

theorem colonDecimal_refuted : ¬ ColonDecimal := by
  intro h
  have hc : colonF64 (decF64 0 (10^1)) (decF64 1 (10^1)) (decF64 167772170 (10^1)) =
      .ok decimalThresholdRange := by decide +kernel
  have hh := (h 0 1 167772170 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) decimalThresholdRange hc).2 3 (by decide +kernel)
  revert hh
  decide +kernel

-- 7. ColonStopBound
def ColonStopBound : Prop :=
  ∀ (a s b : F64) (r : SRLF64),
    JuliaLean.base.float.isfinite_IEEEFloat a = true →
    JuliaLean.base.float.isfinite_IEEEFloat s = true →
    JuliaLean.base.float.isfinite_IEEEFloat b = true →
    JuliaLean.base.float.lt_IEEEFloat (JuliaLean.base.float.zero_float .f64) s = true →
    colonF64 a s b = .ok r →
    1 ≤ r.len.val →
    ∃ lst, srlLastF64 r = .ok lst ∧ JuliaLean.base.float.le_IEEEFloat lst b = true

theorem colonStopBound_refuted : ¬ ColonStopBound := by
  intro h
  have hbad : (match colonF64 (decF64 1131 10000) (decF64 252 10000) (decF64 (10^15) 1) with
    | .ok r => decide (1 ≤ r.len.val) && (match srlLastF64 r with
      | .ok lst => !JuliaLean.base.float.le_IEEEFloat lst (decF64 (10^15) 1)
      | .error _ => true)
    | .error _ => false) = true := by decide +kernel
  revert hbad
  cases hr : colonF64 (decF64 1131 10000) (decF64 252 10000) (decF64 (10^15) 1) with
  | error _ => simp
  | ok r =>
    intro hbad
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad
    obtain ⟨lst, hlst, hle⟩ := h _ _ _ r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hr hbad.1
    have h2 := hbad.2
    rw [hlst] at h2
    dsimp only at h2
    rw [hle] at h2
    cases h2

-- 8. StartStepNoNaN
def StartStepNoNaN : Prop :=
  ∀ (a s : F64) (len i : JInt .i64) (r : SRLF64),
    JuliaLean.base.float.isfinite_IEEEFloat a = true →
    JuliaLean.base.float.isfinite_IEEEFloat s = true →
    rangeStartStepLengthF64 a s len = .ok r →
    1 ≤ i.val → i.val ≤ r.len.val →
    ∃ x, unsafeGetindexF64 r i = .ok x ∧ JuliaLean.base.float.isnan_IEEEFloat x = false

theorem startStepNoNaN_refuted : ¬ StartStepNoNaN := by
  intro h
  have hbad : (match rangeStartStepLengthF64 (JuliaLean.base.float.one_float .f64)
      (decF64 (10^308) 1) (JuliaLean.base.int.lit .i64 3) with
    | .ok r => decide (r.len.val = 3) && (match unsafeGetindexF64 r (JuliaLean.base.int.lit .i64 3) with
      | .ok x => JuliaLean.base.float.isnan_IEEEFloat x
      | .error _ => true)
    | .error _ => false) = true := by decide +kernel
  revert hbad
  cases hr : rangeStartStepLengthF64 (JuliaLean.base.float.one_float .f64)
      (decF64 (10^308) 1) (JuliaLean.base.int.lit .i64 3) with
  | error _ => simp
  | ok r =>
    intro hbad
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad
    obtain ⟨x, hx, hnan⟩ := h _ _ (JuliaLean.base.int.lit .i64 3)
      (JuliaLean.base.int.lit .i64 3) r (by decide +kernel) (by decide +kernel) hr
      (by decide) (by rw [hbad.1]; decide)
    have h2 := hbad.2
    simp [hx, hnan] at h2

-- 9. ColonFirstIdentical
def ColonFirstIdentical : Prop :=
  ∀ (a s b : F64) (r : SRLF64),
    JuliaLean.base.float.isfinite_IEEEFloat a = true →
    JuliaLean.base.float.isfinite_IEEEFloat s = true →
    JuliaLean.base.float.isfinite_IEEEFloat b = true →
    JuliaLean.base.float.iszero_float s = false →
    colonF64 a s b = .ok r →
    1 ≤ r.len.val →
    ∃ fst, srlFirstF64 r = .ok fst ∧ JuliaLean.base.float.isequal_IEEEFloat fst a = true

theorem colonFirstIdentical_refuted : ¬ ColonFirstIdentical := by
  intro h
  have hbad : (match colonF64 (Fl.zero true) (JuliaLean.base.float.one_float .f64) (decF64 2 1) with
    | .ok r => decide (1 ≤ r.len.val) && (match srlFirstF64 r with
      | .ok fst => !JuliaLean.base.float.isequal_IEEEFloat fst (Fl.zero true)
      | .error _ => true)
    | .error _ => false) = true := by decide +kernel
  revert hbad
  cases hr : colonF64 (Fl.zero true) (JuliaLean.base.float.one_float .f64) (decF64 2 1) with
  | error _ => simp
  | ok r =>
    intro hbad
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad
    obtain ⟨fst, hfst, heq⟩ := h _ _ _ r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hr hbad.1
    have h2 := hbad.2
    simp [hfst, heq] at h2

-- 10. ColonNonfinite
def ColonNonfinite : Prop :=
  ∀ (a s b : F64),
    JuliaLean.base.float.isfinite_IEEEFloat s = true →
    JuliaLean.base.float.iszero_float s = false →
    (JuliaLean.base.float.isfinite_IEEEFloat a = false ∨
     JuliaLean.base.float.isfinite_IEEEFloat b = false) →
    ∃ msg, colonF64 a s b = .error (.jl (.argumentError msg))

theorem colonNonfinite_refuted : ¬ ColonNonfinite := by
  intro h
  obtain ⟨msg, hmsg⟩ := h (JuliaLean.base.float.zero_float .f64)
    (JuliaLean.base.float.one_float .f64) (JuliaLean.base.float.inf_float .f64)
    (by decide +kernel) (by decide +kernel) (Or.inr (by decide +kernel))
  have hc : colonF64 (JuliaLean.base.float.zero_float .f64)
    (JuliaLean.base.float.one_float .f64) (JuliaLean.base.float.inf_float .f64) =
    .error (.jl (.inexactError "Int64")) := by decide +kernel
  rw [hc] at hmsg
  cases hmsg

-- 11. SrlSumMatches
def intRangeElemVal {t : IntTy} (r : StepRangeLen (JInt t) (JInt t) (JInt t) (JInt .i64))
    (k : Nat) : Int :=
  r.ref.val + ((k : Int) + 1 - r.offset.val) * r.step.val

def intRangeElemsFit {t : IntTy} (r : StepRangeLen (JInt t) (JInt t) (JInt t) (JInt .i64)) : Prop :=
  ∀ k : Nat, k < r.len.val.toNat →
    t.min ≤ intRangeElemVal r k ∧ intRangeElemVal r k ≤ t.max

def intRangeElemSum {t : IntTy} (r : StepRangeLen (JInt t) (JInt t) (JInt t) (JInt .i64)) : Int :=
  ((List.range r.len.val.toNat).map (intRangeElemVal r)).sum

def SrlSumMatches : Prop :=
  ∀ (t : IntTy) (r : StepRangeLen (JInt t) (JInt t) (JInt t) (JInt .i64)),
    0 ≤ r.len.val → 1 ≤ r.offset.val → r.offset.val ≤ max 1 r.len.val →
    intRangeElemsFit r →
    -(2^62) ≤ intRangeElemSum r → intRangeElemSum r ≤ 2^62 →
    ∃ out, sumStepRangeLenInt t r = .ok out ∧ out.val = intRangeElemSum r

def sumCounterexample : StepRangeLen (JInt .i8) (JInt .i8) (JInt .i8) (JInt .i64) :=
  ⟨JuliaLean.base.int.lit .i8 1, JuliaLean.base.int.lit .i8 1,
   JuliaLean.base.int.lit .i64 100, JuliaLean.base.int.lit .i64 1⟩

theorem srlSumMatches_refuted : ¬ SrlSumMatches := by
  intro h
  have hs : intRangeElemSum sumCounterexample = 5050 := by decide +kernel
  have hlen : sumCounterexample.len.val.toNat = 100 := by decide
  have href : sumCounterexample.ref.val = 1 := by decide
  have hoff : sumCounterexample.offset.val = 1 := by decide
  have hstp : sumCounterexample.step.val = 1 := by decide
  have hmin : IntTy.i8.min = -128 := by decide
  have hmax : IntTy.i8.max = 127 := by decide
  have hfit : intRangeElemsFit sumCounterexample := by
    intro k hk
    rw [hlen] at hk
    unfold intRangeElemVal
    rw [href, hoff, hstp, hmin, hmax]
    omega
  obtain ⟨out, hout, _⟩ := h .i8 sumCounterexample (by decide) (by decide) (by decide) hfit
    (by rw [hs]; decide) (by rw [hs]; decide)
  have hbad : isOk (sumStepRangeLenInt .i8 sumCounterexample) = false := by decide +kernel
  rw [hout] at hbad
  cases hbad

-- 12. LinspaceIntSucceeds
def LinspaceIntSucceeds : Prop :=
  ∀ (a b len : JInt .i64),
    a.val ≠ b.val → 2 ≤ len.val →
    isOk (linspaceIntegerTypeF64 a b len) = true

theorem linspaceIntSucceeds_refuted : ¬ LinspaceIntSucceeds := by
  intro h
  exact absurd (h (JuliaLean.base.int.lit .i64 (IntTy.i64.max - 10))
    (JuliaLean.base.int.typemax .i64) (JuliaLean.base.int.lit .i64 3)
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)

-- 13. LinspaceIntPositive
def LinspaceIntPositive : Prop :=
  ∀ (a b : JInt .i128) (len : JInt .i64) (r : SRLF64),
    0 < a.val → a.val ≤ b.val → 2 ≤ len.val →
    linspaceRational128F64 a b (JuliaLean.base.int.lit .i128 1) len = .ok r →
    ∃ fst, srlFirstF64 r = .ok fst ∧
      JuliaLean.base.float.lt_IEEEFloat fst (JuliaLean.base.float.zero_float .f64) = false

def bigA128 : JInt .i128 := ⟨2 ^ 126, by decide⟩
def bigB128 : JInt .i128 := ⟨2 ^ 126 + 2 ^ 80, by decide⟩

theorem linspaceIntPositive_refuted : ¬ LinspaceIntPositive := by
  intro h
  have hbad : (match linspaceRational128F64 bigA128 bigB128
      (JuliaLean.base.int.lit .i128 1) (JuliaLean.base.int.lit .i64 4) with
    | .ok r => match srlFirstF64 r with
      | .ok fst => JuliaLean.base.float.lt_IEEEFloat fst (JuliaLean.base.float.zero_float .f64)
      | .error _ => false
    | .error _ => false) = true := by decide +kernel
  revert hbad
  cases hr : linspaceRational128F64 bigA128 bigB128
      (JuliaLean.base.int.lit .i128 1) (JuliaLean.base.int.lit .i64 4) with
  | error _ => simp
  | ok r =>
    intro hbad
    obtain ⟨fst, hfst, hlt⟩ := h bigA128 bigB128 (JuliaLean.base.int.lit .i64 4) r
      (by decide) (by decide) (by decide) hr
    simp [hfst, hlt] at hbad

def fractionSub (x y : Int × Int) : Int × Int :=
  (x.1 * y.2 - y.1 * x.2, x.2 * y.2)

private def fractionAbsLe (x y : Int × Int) : Prop :=
  x.1.natAbs * y.2.natAbs ≤ y.1.natAbs * x.2.natAbs

private instance (x y : Int × Int) : Decidable (fractionAbsLe x y) :=
  inferInstanceAs (Decidable (_ ≤ _))

private def divisionApproximation (x y : F64) : Prop :=
  let p := div12IEEE f64Arithmetic JuliaLean.base.int.ifelse x y
  let q := JuliaLean.base.float.div_IEEEFloat x y
  if q.isfinite then
    let (xn, xd) := floatFraction x
    let (yn, yd) := floatFraction y
    let exactQuotient := (xn * yd, xd * yn)
    p.1.isfinite = true ∧ p.2.isfinite = true ∧
      fractionAbsLe (fractionSub (fractionAdd (floatFraction p.1) (floatFraction p.2)) exactQuotient)
        (fractionSub (floatFraction q) exactQuotient)
  else
    JuliaLean.base.float.eq_IEEEFloat (JuliaLean.base.float.add_IEEEFloat p.1 p.2) q = true

private instance (x y : F64) : Decidable (divisionApproximation x y) := by
  unfold divisionApproximation
  split <;> infer_instance

def Div12Rounded : Prop :=
  ∀ x y : F64,
    JuliaLean.base.float.isfinite_IEEEFloat x = true →
    JuliaLean.base.float.isfinite_IEEEFloat y = true →
    JuliaLean.base.float.iszero_float y = false →
    divisionApproximation x y

private theorem div12Subnormal_inaccurate :
    ¬ divisionApproximation (Fl.ofBits 0x0030000000000000)
      (JuliaLean.base.float.floatOfInt .f64 (JuliaLean.base.int.lit .i64 6)) := by
  decide +kernel

private theorem div12Overflow_nan :
    ¬ divisionApproximation (decF64 (2^600)) (decF64 5 (2^600)) := by
  decide +kernel

theorem div12Rounded_refuted : ¬ Div12Rounded := by
  intro h
  exact div12Subnormal_inaccurate (h _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel))

def Div12RoundedReasonable : Prop :=
  ∀ x y : F64,
    Reasonable.ReasonableFl x → Reasonable.ReasonableFl y →
    JuliaLean.base.float.isfinite_IEEEFloat x = true →
    JuliaLean.base.float.isfinite_IEEEFloat y = true →
    JuliaLean.base.float.iszero_float y = false →
    divisionApproximation x y

theorem div12RoundedReasonable_weaken : Div12Rounded → Div12RoundedReasonable :=
  fun h x y _ _ => h x y

private theorem correctedErrorAbsLe (e c : Int)
    (hdir : (0 ≤ e ∧ c ≤ 0) ∨ (e ≤ 0 ∧ 0 ≤ c))
    (hsize : c.natAbs ≤ 2 * e.natAbs) : (e + c).natAbs ≤ e.natAbs := by
  rcases hdir with ⟨he, hc⟩ | ⟨he, hc⟩
  · have he' := Int.ofNat_natAbs_of_nonneg he
    have hc' := Int.ofNat_natAbs_of_nonpos hc
    omega
  · have he' := Int.ofNat_natAbs_of_nonpos he
    have hc' := Int.ofNat_natAbs_of_nonneg hc
    omega

/-- If scaling preserves the ordinary quotient as the high part, a low part
pointing toward the exact quotient can move by up to twice the original error.
In particular, a low part rounded to zero preserves the original accuracy. -/
theorem div12Approximation_of_correction (x y : F64) :
    let p := div12IEEE f64Arithmetic JuliaLean.base.int.ifelse x y
    let q := JuliaLean.base.float.div_IEEEFloat x y
    let exact := ((floatFraction x).1 * (floatFraction y).2,
      (floatFraction x).2 * (floatFraction y).1)
    let residual := fractionSub (floatFraction q) exact
    let low := floatFraction p.2
    let e := residual.1 * low.2
    let c := low.1 * residual.2
    q.isfinite = true → p.1 = q → p.2.isfinite = true →
      ((0 ≤ e ∧ c ≤ 0) ∨ (e ≤ 0 ∧ 0 ≤ c)) → c.natAbs ≤ 2 * e.natAbs →
        divisionApproximation x y := by
  dsimp only
  intro hq hhi hlo hdir hsize
  let p := div12IEEE f64Arithmetic JuliaLean.base.int.ifelse x y
  let q := JuliaLean.base.float.div_IEEEFloat x y
  let f := floatFraction q
  let l := floatFraction p.2
  let t := ((floatFraction x).1 * (floatFraction y).2,
    (floatFraction x).2 * (floatFraction y).1)
  change p.1 = q at hhi
  change p.2.isfinite = true at hlo
  unfold divisionApproximation
  change (if q.isfinite then _ else _)
  rw [if_pos hq]
  change p.1.isfinite = true ∧ p.2.isfinite = true ∧
    fractionAbsLe (fractionSub (fractionAdd (floatFraction p.1) l) t) (fractionSub f t)
  rw [hhi]
  refine ⟨hq, hlo, ?_⟩
  change fractionAbsLe (fractionSub (fractionAdd f l) t) (fractionSub f t)
  let r := fractionSub f t
  have hn : (fractionSub (fractionAdd f l) t).1 = r.1 * l.2 + l.1 * r.2 := by
    change (f.1 * l.2 + l.1 * f.2) * t.2 - t.1 * (f.2 * l.2) =
      (f.1 * t.2 - t.1 * f.2) * l.2 + l.1 * (f.2 * t.2)
    have h₁ : (f.1 * l.2) * t.2 = (f.1 * t.2) * l.2 := by ac_rfl
    have h₂ : t.1 * (f.2 * l.2) = (t.1 * f.2) * l.2 := by ac_rfl
    have h₃ : (l.1 * f.2) * t.2 = l.1 * (f.2 * t.2) := by ac_rfl
    rw [Int.add_mul, Int.sub_mul, h₁, h₂, h₃]
    omega
  have hd : (fractionSub (fractionAdd f l) t).2 = r.2 * l.2 := by
    change (f.2 * l.2) * t.2 = (f.2 * t.2) * l.2
    ac_rfl
  unfold fractionAbsLe
  rw [hn, hd]
  have hh := Nat.mul_le_mul_right r.2.natAbs (correctedErrorAbsLe _ _ hdir hsize)
  simpa only [Int.natAbs_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hh

open JuliaLean.Proofs.RemainingGaps in
private theorem reasonableLog2RatParts (x : F64) (hx : Reasonable.ReasonableFl x)
    (hf : x.isfinite = true) (hz : x.iszero = false) :
    -510 ≤ (x.toRat.1.natAbs.log2 : Int) - x.toRat.2.log2 ∧
    (x.toRat.1.natAbs.log2 : Int) - x.toRat.2.log2 ≤ 510 := by
  have ho : x.isfinite = false ∨ x.iszero = true ∨
      Reasonable.ReasonableExp x.expField 1023 := hx
  have h := (ho.resolve_left (by simp [hf])).resolve_left (by simp [hz])
  change 2 * ((x.expField : Int) - 1023).natAbs + 2 ≤ 1023 at h
  have hexp : x.expField ≠ 0 := by omega
  let m := RoundTrip.decodedSignificand x
  let k := RoundTrip.decodedScale x
  have hm : m.log2 = 52 := by
    have hlo : 2^52 ≤ m := by
      simp only [m, RoundTrip.decodedSignificand, hexp, ite_false]
      exact Nat.le_add_left _ _
    have hhi : m < 2^53 := (RoundTrip.decodedSignificand_bounds x).1
    exact (Nat.log2_eq_iff (by omega)).mpr ⟨hlo, hhi⟩
  have hk : k = (x.expField : Int) - 1023 - 52 := by
    simp only [k, RoundTrip.decodedScale, hexp, ite_false]
    rfl
  have hparts := RoundTrip.dyadicPair_parts x.signbit m k
  change (DecodedPacking.dyadicPair x.signbit (RoundTrip.decodedSignificand x)
      (RoundTrip.decodedScale x)).1.natAbs = m * 2 ^ k.toNat ∧
    (DecodedPacking.dyadicPair x.signbit (RoundTrip.decodedSignificand x)
      (RoundTrip.decodedScale x)).2 = 2 ^ (-k).toNat at hparts
  rw [← RoundTrip.toRat_dyadic x hf] at hparts
  rw [hparts.1, hparts.2, Fl.log2_mul_pow m _ (by intro h; simp [h] at hm),
    Nat.log2_two_pow, hm]
  have hh := Int.toNat_sub_toNat_neg k
  omega

open JuliaLean.Proofs.RemainingGaps in
/-- Reasonable nonzero finite inputs give an exact quotient between the
binary64 underflow and overflow regions, before the correction is computed. -/
theorem div12ReasonableQuotientExponent (x y : F64)
    (hx : Reasonable.ReasonableFl x) (hy : Reasonable.ReasonableFl y)
    (hxf : x.isfinite = true) (hyf : y.isfinite = true)
    (hxz : x.iszero = false) (hyz : y.iszero = false) :
    let e := Fl.floorLog2Rat (DivisionArguments.normalizedNumerator (T := .f64) x y).natAbs
      (DivisionArguments.normalizedDenominator (T := .f64) x y)
    (-1021 ≤ e ∧ e ≤ 1020) := by
  dsimp only
  have hx' := reasonableLog2RatParts x hx hxf hxz
  have hy' := reasonableLog2RatParts y hy hyf hyz
  have hnum : (DivisionArguments.normalizedNumerator (T := .f64) x y).natAbs =
      x.toRat.1.natAbs * y.toRat.2 := by
    unfold DivisionArguments.normalizedNumerator
    split <;> simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
  have hdx := (RoundTrip.dyadicPair_parts x.signbit
    (RoundTrip.decodedSignificand x) (RoundTrip.decodedScale x)).2
  have hdy := (RoundTrip.dyadicPair_parts y.signbit
    (RoundTrip.decodedSignificand y) (RoundTrip.decodedScale y)).2
  rw [← RoundTrip.toRat_dyadic x hxf] at hdx
  rw [← RoundTrip.toRat_dyadic y hyf] at hdy
  have hn : x.toRat.1.natAbs ≠ 0 := by
    have hn := finite_nonzero_numerator x hxf hxz
    omega
  have hd : y.toRat.1.natAbs ≠ 0 := by
    have hd := finite_nonzero_numerator y hyf hyz
    omega
  rw [hnum, DivisionArguments.normalizedDenominator, Nat.mul_comm x.toRat.2, hdx, hdy]
  rw [hdx, Nat.log2_two_pow] at hx'
  rw [hdy, Nat.log2_two_pow] at hy'
  have hnlog := Fl.log2_mul_pow x.toRat.1.natAbs
    (-RoundTrip.decodedScale y).toNat hn
  have hdlog := Fl.log2_mul_pow y.toRat.1.natAbs
    (-RoundTrip.decodedScale x).toNat hd
  simp only [Fl.floorLog2Rat, hnlog, hdlog]
  split <;> omega

open JuliaLean.Proofs.RemainingGaps in
theorem div12ReasonableQuotientFinite (x y : F64)
    (hx : Reasonable.ReasonableFl x) (hy : Reasonable.ReasonableFl y)
    (hxf : x.isfinite = true) (hyf : y.isfinite = true) (hyz : y.iszero = false) :
    (JuliaLean.base.float.div_IEEEFloat x y).isfinite = true := by
  cases hxz : x.iszero
  · rw [DivisionArguments.div_eq_roundRat .f64 x y hxf hyf hyz]
    apply RationalRounding.roundRat_finite_of_exponent .f64
    · exact DivisionArguments.denominator_positive .f64 x y hxf hyf hyz
    · have h := (div12ReasonableQuotientExponent x y hx hy hxf hyf hxz hyz).2
      change _ + 1 < (1024 : Int)
      omega
  · rw [DivisionZero.iszero_encoding x hxz, DivisionZero.divide_zero .f64 _ y hyf hyz]
    exact DivisionZero.zero_finite .f64 _

open JuliaLean.Proofs.RemainingGaps in
/-- A normalized division residual fits in 52 bits before the binary scale
is restored by the fused multiply-add. -/
theorem div12NormalizedResidualBits (a b : Nat) (hb : 0 < b) (hwidth : b < 2^53) :
    (((Fl.roundQuotient a b * b : Nat) : Int) - (a : Int)).natAbs < 2^52 := by
  obtain ⟨hl, hu⟩ := RationalRounding.roundQuotient_half_error a b hb
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at hl hu
  omega

/-- The scaled numerator of a normalized quotient cannot hit a midpoint:
that would force its divisor to contain at least 53 factors of two. -/
theorem div12MantissaNoTie (a b p : Nat)
    (hb : 0 < b) (hwidth : b < 2^53) (hp : 52 ≤ p) :
    2 * ((a * 2^p) % b) ≠ b := by
  intro h
  let q := (a * 2^p) / b
  have he : b * q + (a * 2^p) % b = a * 2^p := Nat.div_add_mod _ _
  have hh : b * (2*q + 1) = 2^(p+1) * a := by
    have h₁ := congrArg (2 * ·) he
    rw [Nat.pow_succ]
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at h₁ ⊢
    omega
  have hc : Nat.Coprime 2 (2*q + 1) := by
    change Nat.gcd 2 (2*q + 1) = 1
    rw [show Nat.gcd 2 (2*q + 1) = Nat.gcd ((2*q + 1) % 2) 2 from Nat.gcd_succ 1 _,
      show (2*q + 1) % 2 = 1 by omega, Nat.gcd_one_left]
  have hd : 2^(p+1) ∣ b := (hc.pow_left (p+1)).dvd_of_dvd_mul_right
    ⟨a, hh⟩
  have hb' := Nat.le_of_dvd hb hd
  have hp' : 2^53 ≤ 2^(p+1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

open JuliaLean.Proofs.RemainingGaps in
theorem div12MantissaStrictResidual (a b p : Nat)
    (hb : 0 < b) (hwidth : b < 2^53) (hp : 52 ≤ p) :
    2 * (((Fl.roundQuotient (a * 2^p) b * b : Nat) : Int) -
      ((a * 2^p : Nat) : Int)).natAbs < b := by
  let n := a * 2^p
  let r := n % b
  let q := n / b
  change 2 * (((Fl.roundQuotient n b * b : Nat) : Int) - (n : Int)).natAbs < b
  have hr : b*q + r = n := Nat.div_add_mod n b
  have hne : 2*r ≠ b := div12MantissaNoTie a b p hb hwidth hp
  have ⟨hl, hu⟩ := RationalRounding.roundQuotient_half_error n b hb
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at hl hu
  rcases RationalRounding.roundQuotient_adjacent n b with h | h
  · change Fl.roundQuotient n b = q at h
    rw [h, Nat.mul_comm q b]
    rw [h, Nat.mul_comm q b] at hl
    omega
  · change Fl.roundQuotient n b = q + 1 at h
    rw [h, Nat.add_mul, Nat.one_mul, Nat.mul_comm q b]
    rw [h, Nat.add_mul, Nat.one_mul, Nat.mul_comm q b] at hu
    have hrem : r < b := Nat.mod_lt n hb
    omega

open JuliaLean.Proofs.RemainingGaps in
private theorem div12MantissaBounds (a b : Nat)
    (ha : 2^52 ≤ a ∧ a < 2^53) (hb : 2^52 ≤ b ∧ b < 2^53) :
    let p : Nat := if a < b then 53 else 52
    let c := Fl.roundQuotient (a * 2^p) b
    2^52 ≤ c ∧ c < 2^53 := by
  let p : Nat := if a < b then 53 else 52
  let c := Fl.roundQuotient (a * 2^p) b
  change 2^52 ≤ c ∧ c < 2^53
  have hb0 : 0 < b := by omega
  constructor
  · apply RationalScale.roundQuotient_ge_of_le _ _ _ hb0
    by_cases hab : a < b
    · have h₁ := Nat.mul_le_mul_right (2^52) (Nat.le_of_lt hb.2)
      have h₂ := Nat.mul_le_mul_right (2^53) ha.1
      rw [show p = 53 from if_pos hab]
      exact Nat.le_trans h₁ (by simpa only [Nat.mul_comm (2^53) (2^52)] using h₂)
    · simpa only [p, hab, ite_false] using Nat.mul_le_mul_right (2^52) (by omega : b ≤ a)
  · have h : c ≤ 2^53 - 1 := by
      apply RationalFinite.roundQuotient_le_of_le _ _ _ hb0
      by_cases hab : a < b
      · dsimp only [p]
        rw [if_pos hab]
        have h₁ := Nat.mul_le_mul_right (2^53) (show a ≤ b - 1 by omega)
        rw [Nat.sub_mul, Nat.one_mul] at h₁
        rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm b (2^53)]
        omega
      · simp only [p, hab, ite_false]
        have h := Nat.mul_le_mul (show a ≤ 2^53 - 1 by omega) hb.1
        rwa [Nat.mul_comm (2^53 - 1) b] at h
    omega

open JuliaLean.Proofs.RemainingGaps in
private theorem div12MantissaRound (a b : Nat) (s : Bool)
    (ha : 2^52 ≤ a ∧ a < 2^53) (hb : 2^52 ≤ b ∧ b < 2^53) :
    let p : Nat := if a < b then 53 else 52
    let c := Fl.roundQuotient (a * 2^p) b
    let r : F64 := Fl.roundRat (DecodedPacking.signedMantissa s a) b s
    r.isfinite = true ∧ r.signbit = s ∧
      r.toRat = (DecodedPacking.signedMantissa s c, 2^p) := by
  let p : Nat := if a < b then 53 else 52
  let c := Fl.roundQuotient (a * 2^p) b
  let v := DecodedPacking.signedMantissa s a
  let r : F64 := Fl.roundRat v b s
  have hb0 : 0 < b := by omega
  have hal : a.log2 = 52 := (Nat.log2_eq_iff (by omega)).mpr ha
  have hbl : b.log2 = 52 := (Nat.log2_eq_iff (by omega)).mpr hb
  have hv : v.natAbs = a := by cases s <;> simp [v, DecodedPacking.signedMantissa]
  have hv0 : v ≠ 0 := by omega
  have hs : decide (v < 0) = s := by
    cases s <;> simp [v, DecodedPacking.signedMantissa] <;> omega
  have he : Fl.floorLog2Rat a b = if a < b then -1 else 0 := by
    simp [Fl.floorLog2Rat, hal, hbl]
  obtain ⟨hlo, hhi⟩ := div12MantissaBounds a b ha hb
  have hr : r = Fl.packRounded s c (-(p : Int)) := by
    by_cases hab : a < b <;>
      simp [r, Fl.roundRat, hv, hv0, hs, he, hab, p, c, double, Fmt.emax, Fmt.bias,
        Nat.ne_of_gt hb0, show min (53 : Int) 1074 = 53 by decide,
        show min (52 : Int) 1074 = 52 by decide]
  change r.isfinite = true ∧ r.signbit = s ∧ r.toRat = _
  have hp : p = 52 ∨ p = 53 := by unfold p; split <;> simp
  have hk : 1 - (double.bias : Int) - double.sb ≤ -(p : Int) := by
    change -1074 ≤ -(p : Int)
    omega
  have hkhi : -(p : Int) + 1 + double.bias + double.sb < double.emax := by
    change -(p : Int) + 1 + 1023 + 52 < 2047
    omega
  rw [hr]
  refine ⟨FloatPacking.packRounded_finite .f64 s c _ (by exact Nat.le_of_lt hhi) hk hkhi,
    (FloatPacking.packRounded_class .f64 s c _ (by exact Nat.le_of_lt hhi) hk).2, ?_⟩
  change (Fl.packRounded s c (-(p : Int)) : F64).toRat =
    (DecodedPacking.signedMantissa s c, 2^p)
  calc
    _ = DecodedPacking.dyadicPair s c (-(p : Int)) :=
      DecodedPacking.packRounded_toRat_no_carry (f := double) s c _
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < (2^52 : Nat)) hlo)) hhi hk
        (by change -(p : Int) + 1023 + 52 < 2047; omega) (Or.inl hlo)
    _ = _ := by
      have hneg : ¬ -(p : Int) ≥ 0 := by omega
      simp only [DecodedPacking.dyadicPair, hneg, ite_false, Int.neg_neg, Int.toNat_natCast]

private theorem div12ScaledMantissaExponent (a b i j : Nat)
    (ha : a.log2 = 52) (hb : b.log2 = 52) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    Fl.floorLog2Rat (a * 2^i) (b * 2^j) =
      ((i : Int) - j) - (if a < b then 1 else 0) := by
  unfold Fl.floorLog2Rat
  rw [Fl.log2_mul_pow a i ha0, Fl.log2_mul_pow b j hb0, ha, hb]
  have e : ((52 + i : Nat) : Int) - ((52 + j : Nat) : Int) = (i : Int) - j := by omega
  rw [e]
  by_cases hij : j ≤ i
  · have hz : 0 ≤ (i : Int) - j := by omega
    have hi : j + ((i : Int) - j).toNat = i := by omega
    simp only [hz, ite_true]
    rw [Nat.mul_assoc, ← Nat.pow_add, hi]
    simp only [Nat.mul_lt_mul_right (Nat.two_pow_pos i)]
    split <;> simp_all
  · have hz : ¬ 0 ≤ (i : Int) - j := by omega
    have hj : i + (-((i : Int) - j)).toNat = j := by omega
    simp only [hz, ite_false]
    rw [Nat.mul_assoc, ← Nat.pow_add, hj]
    simp only [Nat.mul_lt_mul_right (Nat.two_pow_pos j)]
    split <;> simp_all

open JuliaLean.Proofs.RemainingGaps in
set_option maxRecDepth 4096 in
/-- A power of two applied to a quotient in the normal exponent range
changes only the scale at which its rounded significand is packed. -/
theorem div12ScaledMantissaRound (a b i j : Nat) (s z : Bool)
    (ha : 2^52 ≤ a ∧ a < 2^53) (hb : 2^52 ≤ b ∧ b < 2^53)
    (hlo : -1021 ≤ (i : Int) - j) (hhi : (i : Int) - j ≤ 1021) :
    let p : Nat := if a < b then 53 else 52
    let c := Fl.roundQuotient (a * 2^p) b
    (Fl.roundRat (DecodedPacking.signedMantissa s (a * 2^i)) (b * 2^j) z : F64) =
      Fl.packRounded s c ((i : Int) - j - p) := by
  let n := DecodedPacking.signedMantissa s (a * 2^i)
  let d := b * 2^j
  let p : Nat := if a < b then 53 else 52
  let k := (i : Int) - j - p
  change (Fl.roundRat n d z : F64) = Fl.packRounded s (Fl.roundQuotient (a * 2^p) b) k
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hnd : a * 2^i ≠ 0 := Nat.mul_ne_zero ha0 (Nat.ne_of_gt (Nat.two_pow_pos _))
  have hn : n.natAbs = a * 2^i := by
    exact JuliaLean.Derived.Topic4.Group9.ldexp_signed_pow_abs s a i
  have hs : decide (n < 0) = s :=
    JuliaLean.Derived.Topic4.Group9.ldexp_signed_pow_sign s a i ha0
  have hn0 : n ≠ 0 := by omega
  have hd0 : d ≠ 0 := Nat.mul_ne_zero hb0 (Nat.ne_of_gt (Nat.two_pow_pos _))
  have hal := (Nat.log2_eq_iff ha0).mpr ha
  have hbl := (Nat.log2_eq_iff hb0).mpr hb
  have he := div12ScaledMantissaExponent a b i j hal hbl ha0 hb0
  have hk : max (Fl.floorLog2Rat (a * 2^i) d - 52) (-1074) = k := by
    change max (Fl.floorLog2Rat (a * 2^i) (b * 2^j) - 52) (-1074) = _
    rw [he]
    by_cases h : a < b <;> simp only [p, k, h, ite_true, ite_false, Int.max_def] <;>
      split <;> omega
  have he' : -1075 ≤ Fl.floorLog2Rat (a * 2^i) d ∧
      Fl.floorLog2Rat (a * 2^i) d < 1024 := by
    change -1075 ≤ Fl.floorLog2Rat (a * 2^i) (b * 2^j) ∧ _ < 1024
    rw [he]
    split <;> omega
  have hsb : JuliaLean.base.float.FTy.f64.fmt.sb = 52 := rfl
  have hbias : JuliaLean.base.float.FTy.f64.fmt.bias = 1023 := rfl
  have hmax : JuliaLean.base.float.FTy.f64.fmt.emax = 2047 := rfl
  simp only [Fl.roundRat, beq_iff_eq, hn0, hd0, ite_false, hn, hs, hsb, hbias, hmax]
  let payload (k : Int) :=
    let scaled := if 0 ≤ k then (a * 2^i, d * 2^k.toNat) else (a * 2^i * 2^(-k).toNat, d)
    Fl.roundQuotient scaled.1 scaled.2
  let k₀ := max (Fl.floorLog2Rat (a * 2^i) d - 52) (-1074)
  change (if Fl.floorLog2Rat (a * 2^i) d ≥ 1024 then Fl.inf s
    else if Fl.floorLog2Rat (a * 2^i) d < -1076 then Fl.zero s
    else Fl.packRounded s (payload k₀) k₀) = _
  rw [if_neg (by omega : ¬ Fl.floorLog2Rat (a * 2^i) d ≥ 1024),
    if_neg (by omega : ¬ Fl.floorLog2Rat (a * 2^i) d < -1076), show k₀ = k from hk]
  apply congrArg (fun q => (Fl.packRounded s q k : F64))
  unfold payload
  by_cases hk0 : 0 ≤ k
  · have hi : i = p + (j + k.toNat) := by dsimp only [k] at hk0 ⊢; omega
    simp only [hk0, ite_true, d]
    have hnum : a * 2^i = (a * 2^p) * 2^(j + k.toNat) := by
      rw [Nat.mul_assoc, ← Nat.pow_add, ← hi]
    rw [hnum, Nat.mul_assoc b, ← Nat.pow_add]
    exact RoundTrip.roundQuotient_common_factor _ _ _ (Nat.two_pow_pos _)
  · have hj : i + (-k).toNat = p + j := by dsimp only [k] at hk0 ⊢; omega
    simp only [hk0, ite_false, d]
    rw [Nat.mul_assoc a, ← Nat.pow_add, hj, Nat.pow_add, ← Nat.mul_assoc]
    exact RoundTrip.roundQuotient_common_factor _ _ _ (Nat.two_pow_pos _)

open JuliaLean.Proofs.RemainingGaps in
open JuliaLean.Proofs.base.math in
private theorem div12FrexpMantissa (x : F64)
    (hf : x.isfinite = true) (hz : x.iszero = false) :
    let m := (JuliaLean.base.math.frexp (T := .f64) x).1
    m.isfinite = true ∧ m.iszero = false ∧ m.signbit = x.signbit ∧
      m.toRat = (DecodedPacking.signedMantissa x.signbit (mfNormSig (T := .f64) x), 2^53) := by
  have hmag : x.magnitude ≠ 0 := by
    intro he
    simp [Fl.iszero, he] at hz
  obtain ⟨hlo, hhi, _, _, _⟩ := mfNormSigFacts (T := .f64) x hf hmag
  change 2^52 ≤ mfNormSig (T := .f64) x at hlo
  change mfNormSig (T := .f64) x < 2^53 at hhi
  have hr : mfNormSig (T := .f64) x - 2^52 < 2^52 := by omega
  have ha : mfNormSig (T := .f64) x - 2^52 + 2^52 = mfNormSig (T := .f64) x := by omega
  rw [mfFrexpChar (T := .f64) x hf hmag]
  let m := JuliaLean.Proofs.base.float.NextProofs.encode .f64 x.signbit
    (1022 * 2^52 + (mfNormSig (T := .f64) x - 2^52))
  obtain ⟨hs, he, hfrac, hb, hm, _⟩ :=
    mfEncodeParts .f64 x.signbit 1022 (mfNormSig (T := .f64) x - 2^52) (by decide) hr
  change m.signbit = x.signbit at hs
  change m.isfinite = true ∧ m.iszero = false ∧ m.signbit = x.signbit ∧ _
  refine ⟨hm, ?_, hs, ?_⟩
  · change m.magnitude = 1022 * 2^52 + (mfNormSig (T := .f64) x - 2^52) at hb
    have h : m.magnitude ≠ 0 := by omega
    exact beq_eq_false_iff_ne.mpr h
  · change m.expField = 1022 at he
    change m.frac = _ at hfrac
    change m.toRat = _
    rw [RoundTrip.toRat_dyadic m hm]
    have scale : RoundTrip.decodedScale m = -53 := by
      rw [RoundTrip.decodedScale, he]
      decide
    have sig : RoundTrip.decodedSignificand m = mfNormSig (T := .f64) x := by
      rw [RoundTrip.decodedSignificand, he, hfrac]
      exact ha
    rw [scale, sig, hs]
    rfl

open JuliaLean.Proofs.RemainingGaps in
open JuliaLean.Proofs.base.math in
private theorem div12ReasonableFrexpScale (x : F64)
    (hr : Reasonable.ReasonableFl x) (hf : x.isfinite = true) (hz : x.iszero = false) :
    let k := RoundTrip.decodedScale x
    (-562 ≤ k ∧ k ≤ 458 ∧
    (JuliaLean.base.math.frexp (T := .f64) x).2 = k + 53 ∧
      x.toRat = DecodedPacking.dyadicPair x.signbit (mfNormSig (T := .f64) x) k) := by
  have ho : x.isfinite = false ∨ x.iszero = true ∨
      Reasonable.ReasonableExp x.expField 1023 := hr
  have h := (ho.resolve_left (by simp [hf])).resolve_left (by simp [hz])
  change 2 * ((x.expField : Int) - 1023).natAbs + 2 ≤ 1023 at h
  have hexp : x.expField ≠ 0 := by omega
  have hm : x.magnitude ≠ 0 := by
    intro h
    simp [Fl.iszero, h] at hz
  have he := (mfNormSigFacts (T := .f64) x hf hm).2.2.2.1 hexp
  have hsig : RoundTrip.decodedSignificand x = mfNormSig (T := .f64) x := by
    rw [he.2, RoundTrip.decodedSignificand, if_neg hexp]
  have hk : RoundTrip.decodedScale x = (x.expField : Int) - 1075 := by
    simp only [RoundTrip.decodedScale, hexp, ite_false]
    change (x.expField : Int) - 1023 - 52 = _
    omega
  dsimp only
  refine ⟨by rw [hk]; omega, by rw [hk]; omega, ?_, ?_⟩
  · rw [mfFrexpChar (T := .f64) x hf hm, hk, he.1]
    change ((52 + x.expField - 1 : Nat) : Int) - 1023 - 52 + 2 = _
    omega
  · rw [RoundTrip.toRat_dyadic x hf, hsig]

open JuliaLean.Proofs.RemainingGaps in
open JuliaLean.Proofs.base.math in
theorem div12FrexpQuotient (x y : F64)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hxz : x.iszero = false) (hyz : y.iszero = false) :
    let xs := (JuliaLean.base.math.frexp (T := .f64) x).1
    let ys := (JuliaLean.base.math.frexp (T := .f64) y).1
    JuliaLean.base.float.div_IEEEFloat xs ys = Fl.roundRat
      (DecodedPacking.signedMantissa (x.signbit != y.signbit) (mfNormSig (T := .f64) x))
      (mfNormSig (T := .f64) y) (x.signbit != y.signbit) := by
  let xs := (JuliaLean.base.math.frexp (T := .f64) x).1
  let ys := (JuliaLean.base.math.frexp (T := .f64) y).1
  let a := mfNormSig (T := .f64) x
  let b := mfNormSig (T := .f64) y
  have hm := div12FrexpMantissa x hx hxz
  have hn := div12FrexpMantissa y hy hyz
  have hb : 0 < b := by
    have hmag : y.magnitude ≠ 0 := by
      intro h
      simp [Fl.iszero, h] at hyz
    have h := (mfNormSigFacts (T := .f64) y hy hmag).1
    change 2^52 ≤ b at h
    omega
  change JuliaLean.base.float.div_IEEEFloat xs ys = _
  rw [DivisionArguments.div_eq_roundRat .f64 xs ys hm.1 hn.1 hn.2.1]
  change (Fl.roundRat _ _ (xs.signbit != ys.signbit) : F64) = _
  rw [hm.2.2.1, hn.2.2.1]
  have hnum : DivisionArguments.normalizedNumerator (T := .f64) xs ys =
      DecodedPacking.signedMantissa (x.signbit != y.signbit) a * (2^53 : Nat) := by
    unfold DivisionArguments.normalizedNumerator
    rw [hm.2.2.2, hn.2.2.2]
    have hb' : 0 < mfNormSig (T := .f64) y := hb
    have hnonneg : ¬ (mfNormSig (T := .f64) y : Int) < 0 :=
      Int.not_lt_of_ge (Int.natCast_nonneg _)
    cases sx : x.signbit <;> cases sy : y.signbit <;>
      simp [DecodedPacking.signedMantissa, sx, sy, a, hb', hnonneg, Int.neg_mul]
  have hden : DivisionArguments.normalizedDenominator (T := .f64) xs ys = b * 2^53 := by
    unfold DivisionArguments.normalizedDenominator
    rw [hm.2.2.2, hn.2.2.2]
    cases sy : y.signbit <;> simp [DecodedPacking.signedMantissa, b, Nat.mul_comm]
  rw [hnum, hden]
  exact RoundTrip.roundRat_common_factor _ _ _ _ hb (by decide)

open JuliaLean.Proofs.RemainingGaps in
open JuliaLean.Proofs.base.math in
private theorem div12ReasonableArguments (x y : F64)
    (hx : Reasonable.ReasonableFl x) (hy : Reasonable.ReasonableFl y)
    (hxf : x.isfinite = true) (hyf : y.isfinite = true)
    (hxz : x.iszero = false) (hyz : y.iszero = false) :
    let a := mfNormSig (T := .f64) x
    let b := mfNormSig (T := .f64) y
    let e := (JuliaLean.base.math.frexp (T := .f64) x).2 -
      (JuliaLean.base.math.frexp (T := .f64) y).2
    ∃ i j : Nat, (e = (i : Int) - j ∧ -1020 ≤ e ∧ e ≤ 1020 ∧
      (2^52 ≤ a ∧ a < 2^53) ∧ (2^52 ≤ b ∧ b < 2^53) ∧
      DivisionArguments.normalizedNumerator (T := .f64) x y =
        DecodedPacking.signedMantissa (x.signbit != y.signbit) (a * 2^i) ∧
      DivisionArguments.normalizedDenominator (T := .f64) x y = b * 2^j) := by
  let a := mfNormSig (T := .f64) x
  let b := mfNormSig (T := .f64) y
  let kx := RoundTrip.decodedScale x
  let ky := RoundTrip.decodedScale y
  let i := kx.toNat + (-ky).toNat
  let j := ky.toNat + (-kx).toNat
  have hx' := div12ReasonableFrexpScale x hx hxf hxz
  have hy' := div12ReasonableFrexpScale y hy hyf hyz
  have ha : 2^52 ≤ a ∧ a < 2^53 := by
    have h : x.magnitude ≠ 0 := by intro he; simp [Fl.iszero, he] at hxz
    have hh := mfNormSigFacts (T := .f64) x hxf h
    exact ⟨hh.1, hh.2.1⟩
  have hb : 2^52 ≤ b ∧ b < 2^53 := by
    have h : y.magnitude ≠ 0 := by intro he; simp [Fl.iszero, he] at hyz
    have hh := mfNormSigFacts (T := .f64) y hyf h
    exact ⟨hh.1, hh.2.1⟩
  have hsc : (i : Int) - j = kx - ky := by
    have hx := Int.toNat_sub_toNat_neg kx
    have hy := Int.toNat_sub_toNat_neg ky
    simp only [i, j, Int.natCast_add]
    omega
  have he : (JuliaLean.base.math.frexp (T := .f64) x).2 -
      (JuliaLean.base.math.frexp (T := .f64) y).2 = (i : Int) - j := by
    rw [hx'.2.2.1, hy'.2.2.1, hsc]
    omega
  have hparts (v : F64) (n : Nat) (k : Int)
      (hv : v.toRat = DecodedPacking.dyadicPair v.signbit n k) :
      v.toRat.1 = DecodedPacking.signedMantissa v.signbit n * (2 ^ k.toNat : Nat) ∧
      v.toRat.2 = 2 ^ (-k).toNat := by
    rw [hv]
    by_cases hk : 0 ≤ k
    · have hz : (-k).toNat = 0 := by omega
      simp only [DecodedPacking.dyadicPair, hk, ite_true, hz, Nat.pow_zero, and_self]
    · have hz : k.toNat = 0 := by omega
      simp only [DecodedPacking.dyadicPair, hk, ite_false, hz, Nat.pow_zero, Int.natCast_one,
        Int.mul_one, and_self]
  have hX := hparts x a kx hx'.2.2.2
  have hY := hparts y b ky hy'.2.2.2
  have hn : DivisionArguments.normalizedNumerator (T := .f64) x y =
      DecodedPacking.signedMantissa (x.signbit != y.signbit) (a * 2^i) := by
    unfold DivisionArguments.normalizedNumerator
    rw [hX.1, hY.1, hY.2]
    have hpos : 0 < (b : Int) * ((2 ^ ky.toNat : Nat) : Int) :=
      Int.mul_pos (by omega) (Int.natCast_pos.mpr (Nat.two_pow_pos _))
    cases sx : x.signbit <;> cases sy : y.signbit <;>
      simp only [DecodedPacking.signedMantissa, sx, sy, Bool.false_eq_true, Nat.pow_add, i,
        Bool.bne_false, Bool.bne_true, Bool.not_false, Bool.not_true, ite_true, ite_false,
        Int.neg_mul, Int.neg_neg, Int.natCast_mul, Int.mul_assoc,
        Int.not_lt_of_ge (Int.le_of_lt hpos), Int.neg_lt_zero_iff.mpr hpos]
  have hd : DivisionArguments.normalizedDenominator (T := .f64) x y = b * 2^j := by
    unfold DivisionArguments.normalizedDenominator
    rw [hX.2, hY.1, Int.natAbs_mul, Int.natAbs_natCast]
    cases sy : y.signbit <;> simp only [DecodedPacking.signedMantissa, sy, ite_true, ite_false,
      Bool.false_eq_true, Int.natAbs_neg, Int.natAbs_natCast, j, Nat.pow_add] <;> ac_rfl
  refine ⟨i, j, he, ?_, ?_, ha, hb, hn, hd⟩
  · rw [he, hsc]; have := hx'.1; have := hy'.2.1; omega
  · rw [he, hsc]; have := hy'.1; have := hx'.2.1; omega

open JuliaLean.Proofs.RemainingGaps in
open JuliaLean.Proofs.base.math in
theorem div12ReasonableQuotientPacked (x y : F64)
    (hx : Reasonable.ReasonableFl x) (hy : Reasonable.ReasonableFl y)
    (hxf : x.isfinite = true) (hyf : y.isfinite = true)
    (hxz : x.iszero = false) (hyz : y.iszero = false) :
    let a := mfNormSig (T := .f64) x
    let b := mfNormSig (T := .f64) y
    let p : Nat := if a < b then 53 else 52
    let c := Fl.roundQuotient (a * 2^p) b
    let e := (JuliaLean.base.math.frexp (T := .f64) x).2 -
      (JuliaLean.base.math.frexp (T := .f64) y).2
    JuliaLean.base.float.div_IEEEFloat x y =
      Fl.packRounded (x.signbit != y.signbit) c (e - p) := by
  obtain ⟨i, j, he, hlo, hhi, ha, hb, hn, hd⟩ :=
    div12ReasonableArguments x y hx hy hxf hyf hxz hyz
  dsimp only
  rw [DivisionArguments.div_eq_roundRat .f64 x y hxf hyf hyz, hn, hd, he]
  exact div12ScaledMantissaRound _ _ i j _ _ ha hb (by omega) (by omega)

open JuliaLean.Proofs.RemainingGaps in
open JuliaLean.Derived.Topic4.Group9 (ldexp_round_normal ldexp_signed_pow) in
set_option maxRecDepth 8192 in
private theorem div12LdexpMantissa (r : F64) (c p : Nat) (e : Int) (s : Bool)
    (hf : r.isfinite = true) (hs : r.signbit = s)
    (hr : r.toRat = (DecodedPacking.signedMantissa s c, 2^p))
    (hc : 2^52 ≤ c ∧ c < 2^53) (hp : p = 52 ∨ p = 53)
    (he₁ : -1020 ≤ e) (he₂ : e ≤ 1020) :
    ldexpFl r e = Fl.packRounded s c (e - p) := by
  have hc0 : 0 < c := by omega
  have hrz : r.iszero = false := by
    cases hz : r.iszero
    · rfl
    · have hn := DivisionZero.numerator_of_iszero .f64 r hz
      rw [hr] at hn
      cases s <;> simp [DecodedPacking.signedMantissa] at hn <;> omega
  let k := e - (p : Int) + 1075
  have hk₁ : 0 < k := by dsimp only [k]; omega
  have hk₂ : k < 2047 := by dsimp only [k]; omega
  have hpack : (Fl.packRounded s c (e - (p : Int)) : F64) =
      JuliaLean.Proofs.base.float.NextProofs.encode .f64 s (k.toNat * 2^52 + (c - 2^52)) := by
    have hh : ¬ c ≥ 2^(double.sb+1) := by change ¬ c ≥ 2^53; omega
    have h0 : c ≠ 0 := by omega
    have h52 : ¬ c < 2^double.sb := by change ¬ c < 2^52; omega
    have hk : e - p + (double.bias : Int) + double.sb = k := by
      change e - p + 1023 + 52 = k
      dsimp only [k]
      omega
    have hs' : JuliaLean.base.float.FTy.f64.fmt.sb = 52 := rfl
    have he' : JuliaLean.base.float.FTy.f64.fmt.eb = 11 := rfl
    have hcarry : ¬ c ≥ 2^(52+1) := hh
    have hsub : ¬ c < 2^52 := h52
    have hb : e - p + (JuliaLean.base.float.FTy.f64.fmt.bias : Int) + (52 : Nat) = k := hk
    have hm : ¬ k ≥ (JuliaLean.base.float.FTy.f64.fmt.emax : Int) := by
      change ¬ k ≥ 2047
      omega
    simp only [Fl.packRounded, beq_iff_eq, h0, ite_false, hcarry, hsub, hb, hm,
      JuliaLean.Proofs.base.float.NextProofs.encode, JuliaLean.Proofs.base.float.NextProofs.signMask,
      hs', he']
  rw [hpack]
  unfold ldexpFl
  simp only [hf, hrz, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false, hr, hs,
    show ¬ e > 2100 by omega, show ¬ e < -2100 by omega]
  by_cases he : e ≥ 0
  · rw [if_pos he]
    have hk : k = (52 : Int) + e.toNat - p + 1023 := by dsimp only [k]; omega
    have hh := ldexp_round_normal .f64 s c e.toNat p k hc.1 hc.2 hk hk₁ hk₂
    change (Fl.roundRat (DecodedPacking.signedMantissa s (c * 2^e.toNat)) (2^p) s : F64) = _ at hh
    simpa only [RationalError.signedMantissa_mul,
      show JuliaLean.base.float.FTy.f64.fmt.sb = 52 from rfl] using hh
  · rw [if_neg he, ← Nat.pow_add]
    have hk : k = (52 : Int) + (0 : Nat) - (p + (-e).toNat : Nat) + 1023 := by
      dsimp only [k]
      omega
    have hh := ldexp_round_normal .f64 s c 0 (p + (-e).toNat) k hc.1 hc.2 hk hk₁ hk₂
    change (Fl.roundRat (DecodedPacking.signedMantissa s (c * 2^0)) (2^(p + (-e).toNat)) s : F64) = _ at hh
    simpa only [Nat.pow_zero, Nat.mul_one,
      show JuliaLean.base.float.FTy.f64.fmt.sb = 52 from rfl] using hh

open JuliaLean.Proofs.RemainingGaps in
open JuliaLean.Proofs.base.math in
theorem div12ReasonableRescaleQuotient (x y : F64)
    (hx : Reasonable.ReasonableFl x) (hy : Reasonable.ReasonableFl y)
    (hxf : x.isfinite = true) (hyf : y.isfinite = true)
    (hxz : x.iszero = false) (hyz : y.iszero = false) :
    let fx := JuliaLean.base.math.frexp (T := .f64) x
    let fy := JuliaLean.base.math.frexp (T := .f64) y
    ldexpFl (JuliaLean.base.float.div_IEEEFloat fx.1 fy.1) (fx.2 - fy.2) =
      JuliaLean.base.float.div_IEEEFloat x y := by
  let fx := JuliaLean.base.math.frexp (T := .f64) x
  let fy := JuliaLean.base.math.frexp (T := .f64) y
  let a := mfNormSig (T := .f64) x
  let b := mfNormSig (T := .f64) y
  let p : Nat := if a < b then 53 else 52
  let c := Fl.roundQuotient (a * 2^p) b
  let s := x.signbit != y.signbit
  let r := JuliaLean.base.float.div_IEEEFloat fx.1 fy.1
  have hbnd (v : F64) (hf : v.isfinite = true) (hz : v.iszero = false) :
      2^52 ≤ mfNormSig (T := .f64) v ∧ mfNormSig (T := .f64) v < 2^53 := by
    have h : v.magnitude ≠ 0 := by intro h; simp [Fl.iszero, h] at hz
    have h := mfNormSigFacts (T := .f64) v hf h
    exact ⟨h.1, h.2.1⟩
  have ha := hbnd x hxf hxz
  have hb := hbnd y hyf hyz
  have hr : r = Fl.roundRat (DecodedPacking.signedMantissa s a) b s :=
    div12FrexpQuotient x y hxf hyf hxz hyz
  have hm := div12MantissaRound a b s ha hb
  change (Fl.roundRat (DecodedPacking.signedMantissa s a) b s : F64).isfinite = true ∧
    (Fl.roundRat (DecodedPacking.signedMantissa s a) b s : F64).signbit = s ∧
    (Fl.roundRat (DecodedPacking.signedMantissa s a) b s : F64).toRat =
      (DecodedPacking.signedMantissa s c, 2^p) at hm
  rw [← hr] at hm
  have hxk := div12ReasonableFrexpScale x hx hxf hxz
  have hyk := div12ReasonableFrexpScale y hy hyf hyz
  have he : -1020 ≤ fx.2 - fy.2 ∧ fx.2 - fy.2 ≤ 1020 := by
    change -1020 ≤ _ ∧ _ ≤ 1020
    dsimp only [fx, fy]
    rw [hxk.2.2.1, hyk.2.2.1]
    have ⟨hxl, hxh, _, _⟩ := hxk
    have ⟨hyl, hyh, _, _⟩ := hyk
    omega
  have hp : p = 52 ∨ p = 53 := by unfold p; split <;> simp
  change ldexpFl r (fx.2 - fy.2) = _
  rw [div12LdexpMantissa r c p (fx.2 - fy.2) s hm.1 hm.2.1 hm.2.2
    (div12MantissaBounds a b ha hb) hp he.1 he.2]
  exact (div12ReasonableQuotientPacked x y hx hy hxf hyf hxz hyz).symm

open JuliaLean.Proofs.RemainingGaps in
private theorem div12RoundDyadicCell (n : Int) (j p c : Nat) (z : Bool)
    (hp : p = 52 ∨ p = 53) (hj : p ≤ j)
    (hlo : 2^52 * 2^(j-p) ≤ n.natAbs) (hhi : n.natAbs < 2^53 * 2^(j-p))
    (hleft : 2 * ((c : Int) * (2^(j-p) : Nat) - n.natAbs) < (2^(j-p) : Nat))
    (hright : 2 * ((n.natAbs : Int) - (c : Int) * (2^(j-p) : Nat)) < (2^(j-p) : Nat)) :
    (Fl.roundRat n (2^j) z : F64) =
      Fl.packRounded (decide (n < 0)) c (-(p : Int)) := by
  have hn : n.natAbs ≠ 0 := by
    have hpos := Nat.mul_pos (by decide : 0 < (2^52 : Nat)) (Nat.two_pow_pos (j-p))
    omega
  have hn0 : n ≠ 0 := by omega
  have hlog : n.natAbs.log2 = 52 + (j-p) := by
    apply (Nat.log2_eq_iff hn).mpr
    rw [Nat.pow_add, show 52 + (j-p) + 1 = 53 + (j-p) by omega, Nat.pow_add]
    exact ⟨hlo, hhi⟩
  have he : Fl.floorLog2Rat n.natAbs (2^j) = 52 - (p : Int) := by
    rw [Fl.floorLog2Rat_pow _ _ hn, hlog]
    omega
  have hk : max (52 - (p : Int) - 52) (-1074) = -(p : Int) := by
    rw [Int.max_def]
    split <;> omega
  let d : Nat := 2^(j-p)
  let q := Fl.roundQuotient n.natAbs d
  have hd : 0 < d := Nat.two_pow_pos _
  have hh := RationalRounding.roundQuotient_half_error n.natAbs d hd
  change 2 * n.natAbs ≤ (2*q+1)*d ∧ 2*q*d ≤ 2*n.natAbs+d at hh
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hh
  have hq : q = c := Int.ofNat_inj.mp
    (NearestInteger.integer_unique_of_half_error (n.natAbs : Int) (d : Int) q c
      (Int.natCast_pos.mpr hd) (by omega) (by omega) hleft hright)
  have hscaled : Fl.roundQuotient (n.natAbs * 2^p) (2^j) = c := by
    rw [show 2^j = (2^(j-p) : Nat) * 2^p by rw [← Nat.pow_add, Nat.sub_add_cancel hj]]
    exact (RoundTrip.roundQuotient_common_factor _ _ _ (Nat.two_pow_pos p)).trans hq
  have hsb : JuliaLean.base.float.FTy.f64.fmt.sb = 52 := rfl
  have hbias : JuliaLean.base.float.FTy.f64.fmt.bias = 1023 := rfl
  have hmax : JuliaLean.base.float.FTy.f64.fmt.emax = 2047 := rfl
  simp only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt (Nat.two_pow_pos j), hn0, ite_false,
    he, hsb, hbias, hmax]
  let payload (k : Int) :=
    let scaled := if 0 ≤ k then (n.natAbs, 2^j * 2^k.toNat) else (n.natAbs * 2^(-k).toNat, 2^j)
    Fl.roundQuotient scaled.1 scaled.2
  let k₀ := max (52 - (p : Int) - 52) (-1074)
  change (if 52 - (p : Int) ≥ 1024 then Fl.inf _
    else if 52 - (p : Int) < -1076 then Fl.zero _
    else Fl.packRounded _ (payload k₀) k₀) = _
  rw [if_neg (by omega : ¬ 52 - (p : Int) ≥ 1024),
    if_neg (by omega : ¬ 52 - (p : Int) < -1076), show k₀ = -(p : Int) from hk]
  simp only [payload, show ¬ 0 ≤ -(p : Int) by omega, ite_false, Int.neg_neg, Int.toNat_natCast, hscaled]

open JuliaLean.Proofs.RemainingGaps in
open JuliaLean.Proofs.base.math in
private theorem div12AddCorrection (r u : F64) (c p : Nat) (s : Bool)
    (hr : r.isfinite = true) (hu : u.isfinite = true)
    (hs : r.signbit = s)
    (hrat : r.toRat = (DecodedPacking.signedMantissa s c, 2^p))
    (hc : 2^52 ≤ c ∧ c < 2^53) (hp : p = 52 ∨ p = 53)
    (hu' : 2*u.toRat.1.natAbs*2^p < u.toRat.2)
    (hside : c = 2^52 → 0 ≤ if s then -u.toRat.1 else u.toRat.1) :
    JuliaLean.base.float.add_IEEEFloat r u = r := by
  obtain ⟨j, hj⟩ := mfToRatPow2 u hu
  let d := 2^j
  let m := if s then -u.toRat.1 else u.toRat.1
  let N := DecodedPacking.signedMantissa s c * (d : Int) + u.toRat.1 * (2^p : Nat)
  let M := (c : Int) * d + m * (2^p : Nat)
  have hd : 0 < d := Nat.two_pow_pos j
  have hmA : m.natAbs = u.toRat.1.natAbs := by
    cases s <;> simp only [m, ite_true, ite_false, Bool.false_eq_true, Int.natAbs_neg]
  have hU : 2*(m * (2^p : Nat)).natAbs < d := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, hmA, ← Nat.mul_assoc]
    change 2*u.toRat.1.natAbs*2^p < 2^j
    simpa only [hj] using hu'
  have hbase : ((2^52 : Nat) : Int)*d ≤ M := by
    by_cases he : c = 2^52
    · have hnonneg : 0 ≤ m := hside he
      have hn := Int.mul_nonneg hnonneg (Int.natCast_nonneg (2^p))
      dsimp only [M]
      rw [he]
      omega
    · have h₁ := Nat.mul_le_mul_right d (show 2^52 + 1 ≤ c by omega)
      rw [Nat.add_mul, Nat.one_mul] at h₁
      dsimp only [M]
      omega
  have htop : M < ((2^53 : Nat) : Int)*d := by
    have h₁ := Nat.mul_le_mul_right d (show c + 1 ≤ 2^53 by omega)
    rw [Nat.add_mul, Nat.one_mul] at h₁
    dsimp only [M]
    omega
  have hPos : 0 < M := by
    have hh := Nat.mul_pos (by decide : 0 < (2^52 : Nat)) hd
    omega
  have hN : N = if s then -M else M := by
    cases s <;> simp only [N, M, m, DecodedPacking.signedMantissa, Bool.false_eq_true,
      ite_true, ite_false, Int.neg_mul, Int.neg_add, Int.neg_neg]
  have hA : (N.natAbs : Int) = M := by
    rw [hN]
    cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false, Int.natAbs_neg,
      Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hPos)]
  have hsign : decide (N < 0) = s := by
    rw [hN]
    cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false,
      decide_eq_true (Int.neg_lt_zero_iff.mpr hPos), decide_eq_false (Int.not_lt_of_ge (Int.le_of_lt hPos))]
  have hround : (Fl.roundRat N (2^(p+j)) (r.signbit && u.signbit) : F64) =
      Fl.packRounded s c (-(p : Int)) := by
    rw [← hsign]
    apply div12RoundDyadicCell _ _ _ _ _ hp (by omega)
    · have hh : p + j - p = j := by omega
      rw [hh]
      apply Int.ofNat_le.mp
      simpa only [Int.natCast_mul, hA] using hbase
    · have hh : p + j - p = j := by omega
      rw [hh]
      apply Int.ofNat_lt.mp
      simpa only [Int.natCast_mul, hA] using htop
    · rw [show p + j - p = j by omega, hA]
      change 2 * ((c : Int) * d - ((c : Int) * d + m * (2^p : Nat))) < (d : Int)
      omega
    · rw [show p + j - p = j by omega, hA]
      change 2 * (((c : Int) * d + m * (2^p : Nat)) - (c : Int) * d) < (d : Int)
      omega
  have hR : r = Fl.packRounded s c (-(p : Int)) := by
    have hself := RoundTrip.roundRat_toRat .f64 r hr
    have hf := congrArg (fun v : Int × Nat => (Fl.roundRat v.1 v.2 r.signbit : F64)) hrat
    have hself' : (Fl.roundRat (DecodedPacking.signedMantissa s c) (2^p) s : F64) = r :=
      (congrArg (Fl.roundRat (DecodedPacking.signedMantissa s c) (2^p) : Bool → F64)
        hs.symm).trans (hf.symm.trans hself)
    let n := DecodedPacking.signedMantissa s c
    have hn : n.natAbs = c := by
      cases s <;> simp only [n, DecodedPacking.signedMantissa, Bool.false_eq_true,
        ite_true, ite_false, Int.natAbs_neg, Int.natAbs_natCast]
    have hsg : decide (n < 0) = s := by
      cases s <;> simp [n, DecodedPacking.signedMantissa] <;> omega
    have hcell := div12RoundDyadicCell n p p c s hp (Nat.le_refl _)
      (by simpa only [Nat.sub_self, Nat.pow_zero, Nat.mul_one, hn] using hc.1)
      (by simpa only [Nat.sub_self, Nat.pow_zero, Nat.mul_one, hn] using hc.2)
      (by simp only [Nat.sub_self, Nat.pow_zero, Int.natCast_one, Int.mul_one, hn,
        Int.sub_self, Int.mul_zero]; decide)
      (by simp only [Nat.sub_self, Nat.pow_zero, Int.natCast_one, Int.mul_one, hn,
        Int.sub_self, Int.mul_zero]; decide)
    exact hself'.symm.trans (by simpa only [hsg] using hcell)
  change JuliaLean.base.float.add_float r u = r
  rw [mfAddRat r u hr hu, hrat, hj, ← Nat.pow_add]
  simp only [Int.one_mul]
  change (Fl.roundRat N (2^(p+j)) (r.signbit && u.signbit) : F64) = r
  exact hround.trans hR.symm

open JuliaLean.Proofs.RemainingGaps in
private theorem div12SmallDyadic (n : Int) (j : Nat) (s : Bool)
    (hj : j ≤ 106) (hv : n.natAbs < 2^52) :
    let w : F64 := Fl.roundRat n (2^j) s
    w.isfinite = true ∧ w.toRat.1 * ((2^j : Nat) : Int) = n * w.toRat.2 := by
  let D := double.den
  have hD : (D : Int) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr double.den_pos)
  by_cases hn : n = 0
  · subst n
    have hzero : (Fl.roundRat 0 (2^j) s : F64) = Fl.zero s := by
      simp only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt (Nat.two_pow_pos j), ite_false, ite_true]
    dsimp only
    rw [hzero, DecodedPacking.zero_numerator, Int.zero_mul, Int.zero_mul]
    exact ⟨DivisionZero.zero_finite .f64 s, rfl⟩
  · have hnz : n.natAbs ≠ 0 := by omega
    have hl := (Nat.log2_lt hnz).mpr hv
    have h := Fl.roundRat_key good_double n n.natAbs 0 j s
      (by rw [Nat.pow_zero, Nat.mul_one]) (by omega)
      (by change n.natAbs < 2^53; omega)
      (by change j + 1 ≤ n.natAbs.log2 + 0 + 1023; omega)
      (by change n.natAbs.log2 + 0 + 1023 < j + 2047; omega)
    let w : F64 := Fl.roundRat n (2^j) s
    have he : w.key * ((2^j : Nat) : Int) = n * (D : Int) := h.2
    have hr : w.toRat.1 * (D : Int) = w.key * w.toRat.2 :=
      (Fl.toRat_key good_double w h.1).2
    refine ⟨h.1, Int.eq_of_mul_eq_mul_right hD ?_⟩
    change (w.toRat.1 * ((2^j : Nat) : Int)) * (D : Int) = (n * w.toRat.2) * (D : Int)
    rw [Int.mul_right_comm w.toRat.1, hr, Int.mul_right_comm w.key, he, Int.mul_right_comm n]

open JuliaLean.Proofs.RemainingGaps in
open JuliaLean.Proofs.base.math in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/-- The fused residual after frexp normalization is a small, exactly
representable dyadic. -/
theorem div12FrexpResidual (x y : F64) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hxz : x.iszero = false) (hyz : y.iszero = false) :
    let xs := (JuliaLean.base.math.frexp (T := .f64) x).1
    let ys := (JuliaLean.base.math.frexp (T := .f64) y).1
    let a := mfNormSig (T := .f64) x
    let b := mfNormSig (T := .f64) y
    let p : Nat := if a < b then 53 else 52
    let c := Fl.roundQuotient (a * 2^p) b
    let v := DecodedPacking.signedMantissa x.signbit (c * b) -
      DecodedPacking.signedMantissa x.signbit (a * 2^p)
    let r := JuliaLean.base.float.div_IEEEFloat xs ys
    let t := JuliaLean.C.jlFmaFloat r ys (JuliaLean.base.float.neg_IEEEFloat xs)
    t.isfinite = true ∧ t.toRat.1 * ((2^(p+53) : Nat) : Int) = v * t.toRat.2 := by
  dsimp only
  let xs := (JuliaLean.base.math.frexp (T := .f64) x).1
  let ys := (JuliaLean.base.math.frexp (T := .f64) y).1
  let a := mfNormSig (T := .f64) x
  let b := mfNormSig (T := .f64) y
  let p : Nat := if a < b then 53 else 52
  let c := Fl.roundQuotient (a * 2^p) b
  let s := x.signbit != y.signbit
  let v := DecodedPacking.signedMantissa x.signbit (c * b) -
    DecodedPacking.signedMantissa x.signbit (a * 2^p)
  let r := JuliaLean.base.float.div_IEEEFloat xs ys
  let z := JuliaLean.base.float.neg_IEEEFloat xs
  let j := p + 53
  let t := JuliaLean.C.jlFmaFloat r ys z
  change t.isfinite = true ∧ t.toRat.1 * ((2^j : Nat) : Int) = v * t.toRat.2
  have hm := div12FrexpMantissa x hx hxz
  have hn := div12FrexpMantissa y hy hyz
  have bounds (u : F64) (hf : u.isfinite = true) (hz : u.iszero = false) :
      2^52 ≤ mfNormSig (T := .f64) u ∧ mfNormSig (T := .f64) u < 2^53 := by
    have hmag : u.magnitude ≠ 0 := by
      intro h
      simp [Fl.iszero, h] at hz
    have h := mfNormSigFacts (T := .f64) u hf hmag
    exact ⟨h.1, h.2.1⟩
  have ha := bounds x hx hxz
  have hb := bounds y hy hyz
  change 2^52 ≤ a ∧ a < 2^53 at ha
  change 2^52 ≤ b ∧ b < 2^53 at hb
  have hq : r = Fl.roundRat (DecodedPacking.signedMantissa s a) b s :=
    div12FrexpQuotient x y hx hy hxz hyz
  obtain ⟨hrf, _, hrr⟩ := div12MantissaRound a b s ha hb
  rw [← hq] at hrf hrr
  have hzEq : z = xs.neg := DivisionZero.neg_source .f64 xs hm.1
  have hzr := JuliaLean.Proofs.base.float.EpsilonProofs.neg_finite_rat xs hm.1
  rw [← hzEq] at hzr
  have hsprod : DecodedPacking.signedMantissa s c *
      DecodedPacking.signedMantissa y.signbit b =
      DecodedPacking.signedMantissa x.signbit (c * b) := by
    unfold s
    cases x.signbit <;> cases y.signbit <;>
      simp [DecodedPacking.signedMantissa, Int.natCast_mul, Int.neg_mul, Int.mul_neg]
  have hform : t = Fl.roundRat v (2^j) ((r.signbit != ys.signbit) && z.signbit) := by
    let zs := (r.signbit != ys.signbit) && z.signbit
    change JuliaLean.C.jlFmaFloat r ys z = Fl.roundRat v (2^j) zs
    rw [JuliaLean.Derived.Topic4.Group9.generic_fma64_rational r ys z hrf hn.1 hzr.1,
      hrr, hn.2.2.2, hzr.2, hm.2.2.2]
    dsimp only
    have hn' : DecodedPacking.signedMantissa x.signbit a * ((2^p : Nat) : Int) =
        DecodedPacking.signedMantissa x.signbit (a * 2^p) := by
      exact (RationalError.signedMantissa_mul x.signbit a (2^p)).symm
    rw [hsprod]
    have hnegative : -DecodedPacking.signedMantissa x.signbit a * (2^p : Nat) *
        (2^53 : Nat) = -(DecodedPacking.signedMantissa x.signbit (a * 2^p)) *
          (2^53 : Nat) := by rw [Int.neg_mul, hn']
    have hclear : -DecodedPacking.signedMantissa x.signbit a * ((2^p * 2^53 : Nat) : Int) =
        -(DecodedPacking.signedMantissa x.signbit (a * 2^p)) * (2^53 : Nat) := by
      simpa only [Int.natCast_mul, Int.mul_assoc] using hnegative
    rw [hclear]
    simp only [Int.neg_mul, ← Int.sub_eq_add_neg, ← Int.sub_mul]
    have hd : 2^p * 2^53 = 2^j := (Nat.pow_add 2 p 53).symm
    change (Fl.roundRat (v * ((2^53 : Nat) : Int)) ((2^p * 2^53) * 2^53) zs : F64) = _
    rw [hd]
    exact RoundTrip.roundRat_common_factor v (2^j) (2^53) zs (Nat.two_pow_pos _) (by decide)
  rw [hform]
  have hp : p = 52 ∨ p = 53 := by unfold p; split <;> simp
  have hv : v.natAbs < 2^52 := by
    have hh := div12NormalizedResidualBits (a * 2^p) b (by omega) hb.2
    cases sx : x.signbit
    · simpa [v, DecodedPacking.signedMantissa, sx, Int.natCast_mul] using hh
    · have he : v = -(((c * b : Nat) : Int) - ((a * 2^p : Nat) : Int)) := by
        simp only [v, DecodedPacking.signedMantissa, sx, ite_true]
        omega
      rw [he, Int.natAbs_neg]
      exact hh
  exact div12SmallDyadic v j _ (by dsimp only [j]; omega) hv

open JuliaLean.Proofs.RemainingGaps in
open JuliaLean.Proofs.base.math in
theorem div12FrexpCorrection (x y : F64) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hxz : x.iszero = false) (hyz : y.iszero = false) :
    let xs := (JuliaLean.base.math.frexp (T := .f64) x).1
    let ys := (JuliaLean.base.math.frexp (T := .f64) y).1
    let a := mfNormSig (T := .f64) x
    let b := mfNormSig (T := .f64) y
    let p : Nat := if a < b then 53 else 52
    let c := Fl.roundQuotient (a * 2^p) b
    let v := DecodedPacking.signedMantissa x.signbit (c * b) -
      DecodedPacking.signedMantissa x.signbit (a * 2^p)
    let r := JuliaLean.base.float.div_IEEEFloat xs ys
    let t := JuliaLean.C.jlFmaFloat r ys (JuliaLean.base.float.neg_IEEEFloat xs)
    let u := JuliaLean.base.float.neg_IEEEFloat t
    JuliaLean.base.float.div_IEEEFloat u ys =
      Fl.roundRat (if y.signbit then v else -v) (b * 2^p) (u.signbit != ys.signbit) := by
  let xs := (JuliaLean.base.math.frexp (T := .f64) x).1
  let ys := (JuliaLean.base.math.frexp (T := .f64) y).1
  let a := mfNormSig (T := .f64) x
  let b := mfNormSig (T := .f64) y
  let p : Nat := if a < b then 53 else 52
  let c := Fl.roundQuotient (a * 2^p) b
  let v := DecodedPacking.signedMantissa x.signbit (c * b) -
    DecodedPacking.signedMantissa x.signbit (a * 2^p)
  let r := JuliaLean.base.float.div_IEEEFloat xs ys
  let t := JuliaLean.C.jlFmaFloat r ys (JuliaLean.base.float.neg_IEEEFloat xs)
  let u := JuliaLean.base.float.neg_IEEEFloat t
  let w := if y.signbit then v else -v
  have ht : t.isfinite = true ∧ t.toRat.1 * ((2^(p+53) : Nat) : Int) = v * t.toRat.2 :=
    div12FrexpResidual x y hx hy hxz hyz
  have hY : ys.isfinite = true ∧ ys.iszero = false ∧ ys.signbit = y.signbit ∧
      ys.toRat = (DecodedPacking.signedMantissa y.signbit b, 2^53) :=
    div12FrexpMantissa y hy hyz
  have hb : 0 < b := by
    have hm : y.magnitude ≠ 0 := by intro h; simp [Fl.iszero, h] at hyz
    have h := (mfNormSigFacts (T := .f64) y hy hm).1
    change 2^52 ≤ b at h
    omega
  have hu : u.isfinite = true ∧ u.toRat = (-t.toRat.1, t.toRat.2) := by
    have hn := JuliaLean.Proofs.base.float.EpsilonProofs.neg_finite_rat t ht.1
    rwa [← DivisionZero.neg_source .f64 t ht.1] at hn
  change JuliaLean.base.float.div_IEEEFloat u ys =
    (Fl.roundRat w (b * 2^p) (u.signbit != ys.signbit) : F64)
  rw [DivisionArguments.div_eq_roundRat .f64 u ys hu.1 hY.1 hY.2.1]
  let N := DivisionArguments.normalizedNumerator (T := .f64) u ys
  let D := DivisionArguments.normalizedDenominator (T := .f64) u ys
  let E := b * 2^p
  let z := (u.signbit != ys.signbit)
  change (Fl.roundRat N D z : F64) = Fl.roundRat w E z
  have hD : D = t.toRat.2 * b := by
    unfold D DivisionArguments.normalizedDenominator
    rw [hu.2, hY.2.2.2]
    cases h : y.signbit <;> simp [DecodedPacking.signedMantissa, h]
  have hN : N = (if y.signbit then t.toRat.1 else -t.toRat.1) * (2^53 : Nat) := by
    unfold N DivisionArguments.normalizedNumerator
    rw [hu.2, hY.2.2.2]
    cases h : y.signbit <;>
      simp only [DecodedPacking.signedMantissa, h, Bool.false_eq_true, ite_false, ite_true, Int.neg_mul,
        Int.not_lt_of_ge (Int.natCast_nonneg b), Int.neg_lt_zero_iff.mpr (Int.natCast_pos.mpr hb),
        Int.neg_neg]
  have he : N * (E : Int) = w * (D : Int) := by
    rw [hN, hD]
    simp only [E, Int.natCast_mul]
    have hp : (2^53 : Nat) * 2^p = 2^(p+53) := by rw [← Nat.pow_add, Nat.add_comm]
    have hs : (if y.signbit then t.toRat.1 else -t.toRat.1) * ((2^(p+53) : Nat) : Int) =
        w * t.toRat.2 := by
      cases h : y.signbit <;> simp only [w, h, Bool.false_eq_true, ite_false, ite_true, Int.neg_mul, ht.2]
    let m := if y.signbit then t.toRat.1 else -t.toRat.1
    calc
      _ = (m * (((2^53 : Nat) * 2^p : Nat) : Int)) * (b : Int) := by
        rw [Int.natCast_mul]
        dsimp only [m]
        ac_rfl
      _ = _ := by rw [hp, hs, Int.mul_assoc]
  have hdp : 0 < D := DivisionArguments.denominator_positive .f64 u ys hu.1 hY.1 hY.2.1
  have hep : 0 < E := Nat.mul_pos hb (Nat.two_pow_pos _)
  rw [← RoundTrip.roundRat_common_factor N D E z hdp hep, he, Nat.mul_comm D E]
  exact RoundTrip.roundRat_common_factor w E D z hep hdp

open JuliaLean.Proofs.RemainingGaps in
private theorem div12CorrectionStrict (n : Int) (b p : Nat) (z : Bool)
    (hb : 0 < b) (hb' : b < 2^53) (hp : p = 52 ∨ p = 53)
    (hn : 2*n.natAbs < b) :
    let t : F64 := Fl.roundRat n (b*2^p) z
    t.isfinite = true ∧ 2*t.toRat.1.natAbs*2^p < t.toRat.2 := by
  let d := b*2^p
  let t : F64 := Fl.roundRat n d z
  let k := RationalError.roundingScale JuliaLean.base.float.FTy.f64.fmt n d
  have hd : 0 < d := Nat.mul_pos hb (Nat.two_pow_pos p)
  by_cases hz : n = 0
  · have ht : t = Fl.zero z := by
      simp only [t, Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hd, ite_false, hz, ite_true]
    change t.isfinite = true ∧ 2*t.toRat.1.natAbs*2^p < t.toRat.2
    rw [ht, DecodedPacking.zero_numerator, Int.natAbs_zero, Nat.mul_zero, Nat.zero_mul]
    exact ⟨DivisionZero.zero_finite .f64 z, finite_denominator_positive _ (DivisionZero.zero_finite .f64 z)⟩
  have hne : 0 < n.natAbs := by omega
  have he : Fl.floorLog2Rat n.natAbs d < -(p : Int) - 1 := by
    apply Classical.byContradiction
    intro h
    let j : Int := -(p : Int) - 1
    have hu := RationalScale.scaled_numerator_ge n.natAbs d 0 j hne hd (by dsimp [j]; omega)
    have h₁ : j.toNat = 0 := by dsimp [j]; omega
    have h₂ : (-j).toNat = p+1 := by dsimp [j]; omega
    simp only [h₁, h₂, Nat.pow_zero, Nat.mul_one, Nat.pow_succ, ← Nat.mul_assoc] at hu
    have hu' : b * 2^p ≤ (2*n.natAbs)*2^p := by
      simpa only [d, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hu
    have := Nat.le_of_mul_le_mul_right hu' (Nat.two_pow_pos p)
    omega
  have hf : t.isfinite = true :=
    RationalRounding.roundRat_finite_of_exponent .f64 n d z hd (by change _ + 1 < (1024 : Int); omega)
  have hk : k ≤ -(p : Int) - 54 := by
    change max (Fl.floorLog2Rat n.natAbs d - 52) (-1074) ≤ _
    rw [Int.max_def]
    split <;> omega
  have hk0 : k.toNat = 0 := by omega
  have hpow : (2^p : Nat)*2^54 ≤ 2^(-k).toNat := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let E := (t.toRat.1 * (d : Int) - n * t.toRat.2).natAbs
  have ha : 2*E*2^(-k).toNat ≤ d*t.toRat.2 := by
    have h := RationalError.roundRat_half_spacing_abs .f64 n d z hd hf
    change 2*E*2^(-k).toNat ≤ d*t.toRat.2*2^k.toNat at h
    simpa only [hk0, Nat.pow_zero, Nat.mul_one] using h
  have hmult : (2*E*2^54)*2^p ≤ (b*t.toRat.2)*2^p := by
    simpa only [d, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.le_trans (Nat.mul_le_mul_left (2*E) hpow) ha
  have hsmall : 2*E < t.toRat.2 := by
    have h := Nat.le_of_mul_le_mul_right hmult (Nat.two_pow_pos p)
    have hden := finite_denominator_positive t hf
    have hstrict := Nat.mul_lt_mul_of_pos_right (show b < 2^54 by omega) hden
    have hh : (2*E)*2^54 < t.toRat.2*2^54 := by
      exact Nat.lt_of_le_of_lt h (by simpa only [Nat.mul_comm] using hstrict)
    exact Nat.lt_of_mul_lt_mul_right hh
  have htri := Int.natAbs_add_le (t.toRat.1 * (d : Int) - n * t.toRat.2) (n * t.toRat.2)
  rw [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at htri
  have hmargin := Nat.mul_le_mul_right t.toRat.2 (show 2*n.natAbs + 1 ≤ b by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hmargin
  have hfin : (2*t.toRat.1.natAbs*2^p)*b < t.toRat.2*b := by
    have H : 2*(t.toRat.1.natAbs*d) < b*t.toRat.2 := by
      change t.toRat.1.natAbs*d ≤ E + n.natAbs*t.toRat.2 at htri
      omega
    simpa only [d, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using H
  exact ⟨hf, Nat.lt_of_mul_lt_mul_right hfin⟩

open JuliaLean.Proofs.RemainingGaps in
private theorem div12SubnormalSize (a b u d : Nat) (hb : 0 < b) (hb' : b < 2^53)
    (hd : 0 < d) (he : 2^53 * (u*b - a*d) ≤ a*d) :
    Fl.roundQuotient u d * b ≤ 2*a := by
  let Δ := u*b - a*d
  have hΔ : u*b ≤ a*d + Δ := by dsimp only [Δ]; omega
  have hε : 2^53 * Δ ≤ a*d := he
  have h4 : 4*Δ ≤ a*d := by omega
  by_cases hsmall : 2*a < b
  · have hlt := Nat.mul_lt_mul_of_pos_right hsmall hd
    have hB := Nat.mul_lt_mul_of_pos_right hb' hd
    have h2 : 2*Δ < d := by
      rw [Nat.mul_assoc] at hlt
      omega
    have hh : (2*u)*b < d*b := by
      have hgap := Nat.mul_le_mul_right d (show 2*a + 1 ≤ b by omega)
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm b d] at hgap ⊢
      omega
    have hz := Nat.lt_of_mul_lt_mul_right hh
    have hzero := JuliaLean.Derived.Topic4.Group9.ldexp_roundQuotient_small u d hz
    simp only [hzero, Nat.zero_mul, Nat.zero_le]
  · by_cases hmiddle : 4*a < 3*b
    · have hmid := Nat.mul_lt_mul_of_pos_right hmiddle hd
      have hle : u*b ≤ d*b := by
        simp only [Nat.mul_assoc] at hmid
        rw [Nat.mul_comm d b]
        omega
      have hq := RationalFinite.roundQuotient_le_of_le u d 1 hd (by
        rw [Nat.mul_one]
        exact Nat.le_of_mul_le_mul_right hle hb)
      calc
        Fl.roundQuotient u d * b ≤ 1*b := Nat.mul_le_mul_right b hq
        _ ≤ _ := by omega
    · have hlarge := Nat.mul_le_mul_right d (show 3*b ≤ 4*a by omega)
      have hround := (RationalRounding.roundQuotient_half_error u d hd).2
      have hscaled := Nat.mul_le_mul_right b hround
      have hbound : (Fl.roundQuotient u d*b)*d ≤ (2*a)*d := by
        simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm d b] at hlarge hscaled ⊢
        omega
      exact Nat.le_of_mul_le_mul_right hbound hd

open JuliaLean.Proofs.RemainingGaps in
private theorem div12RoundMinimumScale (n : Int) (d : Nat) (z : Bool)
    (hn : n ≠ 0) (hd : 0 < d)
    (he : Fl.floorLog2Rat n.natAbs d < -1022) :
    let r : F64 := Fl.roundRat n d z
    r.toRat.1.natAbs * 2^1074 ≤ Fl.roundQuotient (n.natAbs * 2^1074) d * r.toRat.2 := by
  let n₁ := n.natAbs * 2^1074
  let q := Fl.roundQuotient n₁ d
  let r : F64 := Fl.roundRat n d z
  change r.toRat.1.natAbs * 2^1074 ≤ q * r.toRat.2
  by_cases hu : Fl.floorLog2Rat n.natAbs d < -1076
  · have hr : r = Fl.zero (decide (n < 0)) := by
      have hb : JuliaLean.base.float.FTy.f64.fmt.bias = 1023 := rfl
      have hs : JuliaLean.base.float.FTy.f64.fmt.sb = 52 := rfl
      have hm : JuliaLean.base.float.FTy.f64.fmt.emax = 2047 := rfl
      dsimp only [r]
      simp only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hd, hn, ite_false, hb, hs, hm]
      change (if Fl.floorLog2Rat n.natAbs d ≥ 1024 then Fl.inf _
        else if Fl.floorLog2Rat n.natAbs d < -1076 then Fl.zero _
        else _) = _
      rw [if_neg (by omega : ¬ Fl.floorLog2Rat n.natAbs d ≥ 1024), if_pos hu]
    rw [hr, DecodedPacking.zero_numerator, Int.natAbs_zero, Nat.zero_mul]
    exact Nat.zero_le _
  have hp : r = Fl.packRounded (decide (n < 0)) q (-1074) := by
    have hb : JuliaLean.base.float.FTy.f64.fmt.bias = 1023 := rfl
    have hs : JuliaLean.base.float.FTy.f64.fmt.sb = 52 := rfl
    have hm : JuliaLean.base.float.FTy.f64.fmt.emax = 2047 := rfl
    dsimp only [r]
    simp only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hd, hn, ite_false, hb, hs, hm]
    let k := max (Fl.floorLog2Rat n.natAbs d - 52) (-1074)
    let payload (k : Int) :=
      let scaled := if 0 ≤ k then (n.natAbs, d*2^k.toNat) else (n.natAbs*2^(-k).toNat, d)
      Fl.roundQuotient scaled.1 scaled.2
    change (if Fl.floorLog2Rat n.natAbs d ≥ 1024 then Fl.inf _
      else if Fl.floorLog2Rat n.natAbs d < -1076 then Fl.zero _
      else Fl.packRounded _ (payload k) k) = _
    have hk : k = -1074 := by
      dsimp only [k]
      rw [Int.max_def, if_pos (by omega)]
    rw [if_neg (by omega : ¬ Fl.floorLog2Rat n.natAbs d ≥ 1024), if_neg hu, hk]
    rfl
  have hq : q ≤ 2^52 := by
    have hN := RationalScale.scaled_numerator_lt n.natAbs d 51 (-1074) hd (by omega)
    simp only [show (-(1074 : Int)).toNat = 0 from rfl,
      show (-(-(1074 : Int))).toNat = 1074 from rfl,
      Nat.pow_zero, Nat.mul_one] at hN
    exact RationalScale.roundQuotient_le_of_lt n₁ d _ hd hN
  rw [hp]
  by_cases hq0 : q = 0
  · rw [hq0]
    change (Fl.zero (decide (n < 0)) : F64).toRat.1.natAbs * 2^1074 ≤ _
    rw [DecodedPacking.zero_numerator, Int.natAbs_zero, Nat.zero_mul]
    exact Nat.zero_le _
  have hrat := DecodedPacking.packRounded_toRat_no_carry (f := double) (decide (n < 0)) q (-1074)
    hq0 (by change q < 2^53; omega) (by decide) (by decide) (Or.inr (by decide))
  change (Fl.packRounded (decide (n < 0)) q (-1074) : F64).toRat = _ at hrat
  rw [hrat]
  have h := RoundTrip.dyadicPair_parts (decide (n < 0)) q (-1074)
  rw [h.1, h.2]
  simp only [show (-(1074 : Int)).toNat = 0 from rfl,
    show (-(-(1074 : Int))).toNat = 1074 from rfl,
    Nat.pow_zero, Nat.mul_one, Nat.le_refl]

open JuliaLean.Proofs.RemainingGaps in
private theorem div12ScaledLowRound (n : Int) (d A b : Nat) (z : Bool)
    (hn : n ≠ 0) (hd : 0 < d) (hb : 0 < b) (hb' : b < 2^53)
    (hf : (Fl.roundRat n d z : F64).isfinite = true)
    (he : 2^53 * (n.natAbs * 2^1074 * b - A*d) ≤ A*d) :
    let r := (Fl.roundRat n d z : F64).toRat
    r.1.natAbs * 2^1074 * b ≤ 2*A*r.2 := by
  let U := n.natAbs * 2^1074
  let r := (Fl.roundRat n d z : F64).toRat
  change r.1.natAbs * 2^1074 * b ≤ 2*A*r.2
  by_cases hsub : Fl.floorLog2Rat n.natAbs d < -1022
  · have hr := div12RoundMinimumScale n d z hn hd hsub
    have hq := div12SubnormalSize A b U d hb hb' hd he
    have h₁ := Nat.mul_le_mul_right b hr
    have h₂ := Nat.mul_le_mul_right r.2 hq
    exact Nat.le_trans h₁ (by simpa only [Nat.mul_right_comm] using h₂)
  · have hr := round64_magnitudeError n d z hn hd (by omega) hf
    change 2^53 * (r.1.natAbs*d - n.natAbs*r.2) ≤ n.natAbs*r.2 at hr
    have h₁ : 4*(U*b) ≤ 5*(A*d) := by change 2^53*(U*b - A*d) ≤ A*d at he; omega
    have h₂ : 4*(r.1.natAbs*d) ≤ 5*(n.natAbs*r.2) := by omega
    have h₂' : 4*(r.1.natAbs*2^1074*b)*d ≤ 5*(U*b)*r.2 := by
      calc
        _ = (4*(r.1.natAbs*d))*(2^1074*b) := by ac_rfl
        _ ≤ (5*(n.natAbs*r.2))*(2^1074*b) := Nat.mul_le_mul_right _ h₂
        _ = _ := by dsimp only [U]; ac_rfl
    have h₃ : 16*(r.1.natAbs*2^1074*b)*d ≤ 25*(A*r.2)*d := by
      have ha := Nat.mul_le_mul_left 4 h₂'
      have hb := Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right r.2 h₁)
      have ha' : 16*(r.1.natAbs*2^1074*b)*d ≤ 20*(U*b)*r.2 := by
        simpa only [← Nat.mul_assoc, show (4 : Nat)*4=16 by decide,
          show (4 : Nat)*5=20 by decide] using ha
      have hb' : 20*(U*b)*r.2 ≤ 25*(A*r.2)*d := by
        have h : 20*(U*b)*r.2 ≤ 25*(A*d)*r.2 := by
          simpa only [← Nat.mul_assoc, show (5 : Nat)*4=20 by decide,
            show (5 : Nat)*5=25 by decide] using hb
        exact Nat.le_trans h (Nat.le_of_eq (by ac_rfl))
      exact Nat.le_trans ha' hb'
    have h := Nat.le_of_mul_le_mul_right h₃ hd
    rw [Nat.mul_assoc 2 A r.2]
    omega

open JuliaLean.Proofs.RemainingGaps in
private theorem div12RescaledLow (n : Int) (b p : Nat) (z : Bool) (e : Int)
    (hb : 0 < b) (hb' : b < 2^53) (hp : p = 52 ∨ p = 53) (hn : 2*n.natAbs < b)
    (hel : -1020 ≤ e) (heh : e ≤ 1020) :
    let u : F64 := Fl.roundRat n (b*2^p) z
    let l := ldexpFl u e
    l.isfinite = true ∧
    (0 ≤ n → 0 ≤ l.toRat.1) ∧ (n ≤ 0 → l.toRat.1 ≤ 0) ∧
    l.toRat.1.natAbs * 2^1074 * b ≤ 2*(n.natAbs * 2^(e+1074-p).toNat)*l.toRat.2 := by
  let d := b*2^p
  let u : F64 := Fl.roundRat n d z
  let l := ldexpFl u e
  let A := n.natAbs * 2^(e+1074-p).toNat
  change l.isfinite = true ∧ (0 ≤ n → 0 ≤ l.toRat.1) ∧ (n ≤ 0 → l.toRat.1 ≤ 0) ∧
    l.toRat.1.natAbs * 2^1074 * b ≤ 2*A*l.toRat.2
  obtain ⟨hu, huB⟩ := div12CorrectionStrict n b p z hb hb' hp hn
  change u.isfinite = true at hu
  change 2*u.toRat.1.natAbs*2^p < u.toRat.2 at huB
  by_cases huz : u.iszero = true
  · have hl : l = u := by
      simp only [l, ldexpFl, huz, Bool.or_true, ite_true]
    rw [hl, DivisionZero.numerator_of_iszero .f64 u huz]
    exact ⟨hu, fun _ => Int.le_refl _, fun _ => Int.le_refl _, by simp⟩
  have hn0 : n ≠ 0 := by
    intro h
    have huZ : u = Fl.zero z := by
      simp only [u, h, Fl.roundRat, beq_iff_eq,
        Nat.ne_of_gt (Nat.mul_pos hb (Nat.two_pow_pos p) : 0 < d), ite_false, ite_true, d]
    exact huz (huZ.symm ▸ DivisionZero.zero_iszero .f64 z)
  have hd : 0 < d := Nat.mul_pos hb (Nat.two_pow_pos p)
  have hD : d < 2^106 := by
    have hP : 2^p ≤ (2^53 : Nat) := Nat.pow_le_pow_right (by decide) (by omega)
    have h := Nat.mul_lt_mul_of_pos_right hb' (Nat.two_pow_pos p)
    exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left _ hP)
  have hNormal : -1022 ≤ Fl.floorLog2Rat n.natAbs d := by
    have hlog := (Nat.log2_lt (Nat.ne_of_gt hd)).mpr hD
    unfold Fl.floorLog2Rat
    dsimp only
    split <;> omega
  have hE := round64_magnitudeError n d z hn0 hd hNormal hu
  change 2^53*(u.toRat.1.natAbs*d - n.natAbs*u.toRat.2) ≤ n.natAbs*u.toRat.2 at hE
  let N := u.toRat.1 * ((2^e.toNat : Nat) : Int)
  let D := u.toRat.2 * 2^(-e).toNat
  let P := 2^(e.toNat+1074)
  have hU : 0 < u.toRat.2 := finite_denominator_positive u hu
  have hDP : 0 < D := Nat.mul_pos hU (Nat.two_pow_pos _)
  have hnum : N.natAbs = u.toRat.1.natAbs * 2^e.toNat := by
    simp only [N, Int.natAbs_mul, Int.natAbs_natCast]
  have hN0 : N ≠ 0 := Int.mul_ne_zero (finite_nonzero_numerator u hu (Bool.eq_false_iff.mpr huz))
    (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos _)))
  have hsize : N.natAbs < D*2^1021 := by
    have h₁ : u.toRat.1.natAbs < u.toRat.2 := by
      have h₀ := Nat.mul_le_mul_left (2*u.toRat.1.natAbs)
        (show 1 ≤ (2^p : Nat) from Nat.two_pow_pos _)
      rw [Nat.mul_one] at h₀
      omega
    have h₂ : (2^e.toNat : Nat) ≤ 2^1021 := Nat.pow_le_pow_right (by decide) (by omega)
    have h₃ := Nat.mul_lt_mul_of_pos_right h₁ (Nat.two_pow_pos e.toNat)
    have h₄ := Nat.mul_le_mul_left u.toRat.2 h₂
    have h₅ : u.toRat.2 ≤ D := by
      exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    rw [hnum]
    exact Nat.lt_of_lt_of_le h₃ (Nat.le_trans h₄ (Nat.mul_le_mul_right _ h₅))
  have hf : (Fl.roundRat N D u.signbit : F64).isfinite = true := by
    apply RationalRounding.roundRat_finite_of_exponent .f64 N D u.signbit hDP
    have he := RationalFinite.floorLog2Rat_lt_of_lt_pow N.natAbs D 1021 (by omega) hDP hsize
    change _ + 1 < (1024 : Int)
    omega
  have hpower : 2^(e+1074-p).toNat * 2^(-e).toNat * 2^p = P := by
    dsimp only [P]
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  have hL : (N.natAbs * 2^1074 * b) * 2^p = (u.toRat.1.natAbs*d)*P := by
    rw [hnum]
    simp only [P, d, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hR : (A*D)*2^p = (n.natAbs*u.toRat.2)*P := by
    calc
      _ = (n.natAbs*u.toRat.2) * (2^(e+1074-p).toNat * 2^(-e).toNat * 2^p) := by
        dsimp only [A, D]
        ac_rfl
      _ = _ := by rw [hpower]
  have hrel : 2^53*(N.natAbs*2^1074*b - A*D) ≤ A*D := by
    apply Nat.le_of_mul_le_mul_right (c := 2^p) _ (Nat.two_pow_pos _)
    rw [Nat.mul_assoc, Nat.sub_mul, hL, hR, ← Nat.sub_mul, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right P hE
  have hl : l = Fl.roundRat N D u.signbit := by
    unfold l ldexpFl
    simp only [hu, huz, Bool.eq_false_iff.mpr huz, Bool.not_true, Bool.false_or,
      Bool.false_eq_true, ite_false, show ¬ e > 2100 by omega, show ¬ e < -2100 by omega]
    by_cases he : 0 ≤ e
    · have he' : (-e).toNat = 0 := by omega
      simp only [he, ite_true, N, D, he', Nat.pow_zero, Nat.mul_one]
    · have he' : e.toNat = 0 := by omega
      simp only [he, ite_false, N, D, he', Nat.pow_zero, Int.natCast_one, Int.mul_one]
  have hfin : l.isfinite = true := (congrArg (fun a : F64 => a.isfinite) hl).trans hf
  refine ⟨hfin, ?_, ?_, ?_⟩
  · intro h
    have hs := (RationalRounding.roundRat_positive_sign .f64 n d z (by omega) hd).2
    change u.signbit = false at hs
    have hN : 0 < N := by
      have huN := (finite_numerator_sign u hu).1 hs
      have hu0 := finite_nonzero_numerator u hu (Bool.eq_false_iff.mpr huz)
      have hpos : 0 < u.toRat.1 := by omega
      exact Int.mul_pos hpos (Int.natCast_pos.mpr (Nat.two_pow_pos _))
    have hs' := (RationalRounding.roundRat_positive_sign .f64 N D u.signbit hN hDP).2
    exact (finite_numerator_sign l hfin).1 ((congrArg (fun a : F64 => a.signbit) hl).trans hs')
  · intro h
    have hs := (RationalRounding.roundRat_negative_sign .f64 n d z (by omega) hd).2
    change u.signbit = true at hs
    have hN : N < 0 := by
      have huN := (finite_numerator_sign u hu).2 hs
      have hu0 := finite_nonzero_numerator u hu (Bool.eq_false_iff.mpr huz)
      have hneg : u.toRat.1 < 0 := by omega
      exact Int.mul_neg_of_neg_of_pos hneg (Int.natCast_pos.mpr (Nat.two_pow_pos _))
    have hs' := (RationalRounding.roundRat_negative_sign .f64 N D u.signbit hN hDP).2
    exact (finite_numerator_sign l hfin).2 ((congrArg (fun a : F64 => a.signbit) hl).trans hs')
  · exact hl.symm ▸ div12ScaledLowRound N D A b u.signbit hN0 hDP hb hb' hf hrel

open JuliaLean.Proofs.RemainingGaps in
open JuliaLean.Proofs.base.math in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem div12FrexpAddCorrection (x y : F64)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hxz : x.iszero = false) (hyz : y.iszero = false) :
    let xs := (JuliaLean.base.math.frexp (T := .f64) x).1
    let ys := (JuliaLean.base.math.frexp (T := .f64) y).1
    let r := JuliaLean.base.float.div_IEEEFloat xs ys
    let t := JuliaLean.C.jlFmaFloat r ys (JuliaLean.base.float.neg_IEEEFloat xs)
    let u := JuliaLean.base.float.div_IEEEFloat (JuliaLean.base.float.neg_IEEEFloat t) ys
    JuliaLean.base.float.add_IEEEFloat r u = r := by
  let xs := (JuliaLean.base.math.frexp (T := .f64) x).1
  let ys := (JuliaLean.base.math.frexp (T := .f64) y).1
  let a := mfNormSig (T := .f64) x
  let b := mfNormSig (T := .f64) y
  let p : Nat := if a < b then 53 else 52
  let c := Fl.roundQuotient (a * 2^p) b
  let q : Int := (a * 2^p : Nat) - (c*b : Nat)
  let s := x.signbit != y.signbit
  let r := JuliaLean.base.float.div_IEEEFloat xs ys
  let t := JuliaLean.C.jlFmaFloat r ys (JuliaLean.base.float.neg_IEEEFloat xs)
  let m := JuliaLean.base.float.neg_IEEEFloat t
  let u := JuliaLean.base.float.div_IEEEFloat m ys
  let w := if s then -q else q
  have hbnd (v : F64) (hf : v.isfinite = true) (hz : v.iszero = false) :
      2^52 ≤ mfNormSig (T := .f64) v ∧ mfNormSig (T := .f64) v < 2^53 := by
    have hm : v.magnitude ≠ 0 := by intro h; simp [Fl.iszero, h] at hz
    have hh := mfNormSigFacts (T := .f64) v hf hm
    exact ⟨hh.1, hh.2.1⟩
  have ha := hbnd x hx hxz
  have hb := hbnd y hy hyz
  have hb₀ : 0 < b := Nat.lt_of_lt_of_le (by decide : 0 < (2^52 : Nat)) hb.1
  have hp : p = 52 ∨ p = 53 := by unfold p; split <;> simp
  have hc := div12MantissaBounds a b ha hb
  have hq : 2*q.natAbs < b := by
    have h := div12MantissaStrictResidual a b p hb₀ hb.2 (by omega)
    have he : -q = ((c*b : Nat) : Int) - ((a*2^p : Nat) : Int) := by dsimp only [q]; omega
    rw [← he, Int.natAbs_neg] at h
    exact h
  have hr := div12MantissaRound a b s ha hb
  have hrEq : r = Fl.roundRat (DecodedPacking.signedMantissa s a) b s :=
    div12FrexpQuotient x y hx hy hxz hyz
  change (Fl.roundRat (DecodedPacking.signedMantissa s a) b s : F64).isfinite = true ∧
    (Fl.roundRat (DecodedPacking.signedMantissa s a) b s : F64).signbit = s ∧
    (Fl.roundRat (DecodedPacking.signedMantissa s a) b s : F64).toRat =
      (DecodedPacking.signedMantissa s c, 2^p) at hr
  rw [← hrEq] at hr
  let v := DecodedPacking.signedMantissa x.signbit (c * b) -
    DecodedPacking.signedMantissa x.signbit (a * 2^p)
  have huEq : u = Fl.roundRat (if y.signbit then v else -v) (b*2^p) (m.signbit != ys.signbit) :=
    div12FrexpCorrection x y hx hy hxz hyz
  have hsign : (if y.signbit then v else -v) = w := by
    cases sx : x.signbit <;> cases sy : y.signbit <;>
      simp only [s, v, w, q, sx, sy, DecodedPacking.signedMantissa, Bool.false_eq_true,
        Bool.bne_false, Bool.bne_true, Bool.not_true, Bool.not_false, ite_true, ite_false] <;> omega
  rw [hsign] at huEq
  have hw : w.natAbs = q.natAbs := by
    unfold w
    split
    · exact Int.natAbs_neg q
    · rfl
  have hu := div12CorrectionStrict w b p (m.signbit != ys.signbit) hb₀ hb.2 hp (hw.symm ▸ hq)
  change (Fl.roundRat w (b*2^p) (m.signbit != ys.signbit) : F64).isfinite = true ∧
    2*(Fl.roundRat w (b*2^p) (m.signbit != ys.signbit) : F64).toRat.1.natAbs*2^p <
      (Fl.roundRat w (b*2^p) (m.signbit != ys.signbit) : F64).toRat.2 at hu
  rw [← huEq] at hu
  change JuliaLean.base.float.add_IEEEFloat r u = r
  apply div12AddCorrection r u c p s hr.1 hu.1 hr.2.1 hr.2.2 hc hp hu.2
  intro hc₀
  have hmin : b * 2^52 ≤ a * 2^p := by
    by_cases hab : a < b
    · have h₁ := Nat.mul_le_mul_right (2^52) (Nat.le_of_lt hb.2)
      have h₂ := Nat.mul_le_mul_right (2^53) ha.1
      rw [show p = 53 from if_pos hab]
      exact Nat.le_trans h₁ (by simpa only [Nat.mul_comm (2^53) (2^52)] using h₂)
    · simpa only [p, hab, ite_false] using Nat.mul_le_mul_right (2^52) (by omega : b ≤ a)
  have hq₀ : 0 ≤ q := by
    dsimp only [q]
    rw [hc₀, Nat.mul_comm (2^52) b]
    omega
  have hd : 0 < b*2^p := Nat.mul_pos hb₀ (Nat.two_pow_pos _)
  by_cases hqz : q = 0
  · have hw₀ : w = 0 := by simp [w, hqz]
    have uh : u = Fl.zero (m.signbit != ys.signbit) := by
      rw [huEq, hw₀]
      simp only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hd, ite_false, ite_true]
    rw [uh, DecodedPacking.zero_numerator]
    cases s <;> decide
  · cases hs' : s
    · have hw₀ : 0 < w := by simp only [w, hs', Bool.false_eq_true, ite_false]; omega
      have hh := (RationalRounding.roundRat_positive_sign .f64 w _ (m.signbit != ys.signbit) hw₀ hd).2
      have hh' : u.signbit = false :=
        (congrArg (fun v : F64 => v.signbit) huEq).trans hh
      exact (finite_numerator_sign u hu.1).1 hh'
    · have hw₀ : w < 0 := by simp only [w, hs', ite_true]; omega
      have hh := (RationalRounding.roundRat_negative_sign .f64 w _ (m.signbit != ys.signbit) hw₀ hd).2
      have hh' : u.signbit = true :=
        (congrArg (fun v : F64 => v.signbit) huEq).trans hh
      have hn := (finite_numerator_sign u hu.1).2 hh'
      simp only [ite_true]
      omega

open JuliaLean.Proofs.RemainingGaps in
open JuliaLean.Proofs.base.float in
private theorem div12NonzeroPair (x y : F64)
    (hxf : x.isfinite = true) (hyf : y.isfinite = true)
    (hxz : x.iszero = false) (hyz : y.iszero = false) :
    let fx := JuliaLean.base.math.frexp (T := .f64) x
    let fy := JuliaLean.base.math.frexp (T := .f64) y
    let r := JuliaLean.base.float.div_IEEEFloat fx.1 fy.1
    let t := JuliaLean.C.jlFmaFloat r fy.1 (JuliaLean.base.float.neg_IEEEFloat fx.1)
    let u := JuliaLean.base.float.div_IEEEFloat (JuliaLean.base.float.neg_IEEEFloat t) fy.1
    let e := fx.2 - fy.2
    div12IEEE f64Arithmetic JuliaLean.base.int.ifelse x y =
      (ldexpFl r e, ldexpFl (JuliaLean.base.float.add_IEEEFloat (Fl.zero false) u) e) := by
  let fx := JuliaLean.base.math.frexp (T := .f64) x
  let fy := JuliaLean.base.math.frexp (T := .f64) y
  let r := JuliaLean.base.float.div_IEEEFloat fx.1 fy.1
  let t := JuliaLean.C.jlFmaFloat r fy.1 (JuliaLean.base.float.neg_IEEEFloat fx.1)
  let u := JuliaLean.base.float.div_IEEEFloat (JuliaLean.base.float.neg_IEEEFloat t) fy.1
  let a := JuliaLean.Proofs.base.math.mfNormSig (T := .f64) x
  let b := JuliaLean.Proofs.base.math.mfNormSig (T := .f64) y
  let s := x.signbit != y.signbit
  have bounds (v : F64) (hf : v.isfinite = true) (hz : v.iszero = false) :
      2^52 ≤ JuliaLean.Proofs.base.math.mfNormSig (T := .f64) v ∧
      JuliaLean.Proofs.base.math.mfNormSig (T := .f64) v < 2^53 := by
    have h : v.magnitude ≠ 0 := by intro h; simp [Fl.iszero, h] at hz
    have h := JuliaLean.Proofs.base.math.mfNormSigFacts (T := .f64) v hf h
    exact ⟨h.1, h.2.1⟩
  have ha := bounds x hxf hxz
  have hb := bounds y hyf hyz
  have hr : r = Fl.roundRat (DecodedPacking.signedMantissa s a) b s :=
    div12FrexpQuotient x y hxf hyf hxz hyz
  let p : Nat := if a < b then 53 else 52
  let c := Fl.roundQuotient (a * 2^p) b
  have hc := (div12MantissaBounds a b ha hb).1
  have hrF : r.isfinite = true := (congrArg (fun v : F64 => v.isfinite) hr).trans
    (div12MantissaRound a b s ha hb).1
  have hrV : r.toRat.1 = DecodedPacking.signedMantissa s c :=
    (congrArg (fun v : F64 => v.toRat.1) hr).trans
      (congrArg Prod.fst (div12MantissaRound a b s ha hb).2.2)
  have hrZ : r.iszero = false := by
    cases hz : r.iszero
    · rfl
    · have hn := DivisionZero.numerator_of_iszero .f64 r hz
      rw [hrV] at hn
      have hh : 2^52 ≤ c := hc
      cases s <;> simp only [DecodedPacking.signedMantissa, Bool.false_eq_true,
        ite_false, ite_true, Int.neg_eq_zero] at hn <;> omega
  have hchoose : (f64Arithmetic.iszero r || !f64Arithmetic.isfinite r) = false := by
    change (JuliaLean.base.float.iszero_float r || !JuliaLean.base.float.isfinite_IEEEFloat r) = false
    simp only [iszero_float_eq, isfinite_IEEEFloat_eq, hrZ, hrF, Bool.not_true, Bool.false_or]
  have hadd : JuliaLean.base.float.add_IEEEFloat r u = r :=
    div12FrexpAddCorrection x y hxf hyf hxz hyz
  let a₁ := JuliaLean.base.float.add_IEEEFloat r u
  let a₂ := JuliaLean.base.float.add_IEEEFloat (JuliaLean.base.float.sub_IEEEFloat r a₁) u
  let e := fx.2 - fy.2
  have hsub : JuliaLean.base.float.sub_IEEEFloat r r = Fl.zero false := by
    change JuliaLean.base.float.sub_float r r = _
    rw [RemainderSigned.subtract_self_zero .f64 r hrF, RemainderSigned.neg_signbit]
    cases r.signbit <;> rfl
  change JuliaLean.base.int.ifelse (f64Arithmetic.iszero r || !f64Arithmetic.isfinite r)
    (r, r) (ldexpFl a₁ e, ldexpFl a₂ e) = _
  rw [hchoose]
  simp only [JuliaLean.base.int.ifelse, Bool.false_eq_true, ite_false, a₁, a₂, hadd, hsub]
  rfl

theorem div12ReasonableHigh (x y : F64)
    (hx : Reasonable.ReasonableFl x) (hy : Reasonable.ReasonableFl y)
    (hxf : x.isfinite = true) (hyf : y.isfinite = true)
    (hxz : x.iszero = false) (hyz : y.iszero = false) :
    (div12IEEE f64Arithmetic JuliaLean.base.int.ifelse x y).1 =
      JuliaLean.base.float.div_IEEEFloat x y := by
  rw [div12NonzeroPair x y hxf hyf hxz hyz]
  exact div12ReasonableRescaleQuotient x y hx hy hxf hyf hxz hyz

open JuliaLean.Proofs.RemainingGaps in
open JuliaLean.Proofs.base.math in
private theorem div12LowZeroAdd (u : F64) (e : Int) (hf : u.isfinite = true) :
    let v := JuliaLean.base.float.add_IEEEFloat (Fl.zero false) u
    (ldexpFl v e).isfinite = (ldexpFl u e).isfinite ∧
    (ldexpFl v e).toRat = (ldexpFl u e).toRat := by
  cases h : u.iszero
  · have hn := finite_nonzero_numerator u hf h
    let o : F64 := Fl.zero false
    have ho : o.isfinite = true := DivisionZero.zero_finite .f64 false
    have hd := finite_denominator_positive u hf
    have hb := finite_denominator_positive o ho
    have hv : JuliaLean.base.float.add_IEEEFloat o u = u := by
      change JuliaLean.base.float.add_float o u = u
      rw [mfAddRat o u ho hf]
      have hzero : o.toRat.1 = 0 := DecodedPacking.zero_numerator false
      rw [hzero, Int.zero_mul, Int.zero_add, Int.one_mul, Nat.mul_comm o.toRat.2]
      rw [RoundTrip.roundRat_common_factor _ _ _ _ hd hb,
        JuliaLean.Proofs.base.float.roundRat_zeroSign_irrel _ _ _ u.signbit hn]
      exact RoundTrip.roundRat_toRat .f64 u hf
    change (ldexpFl (JuliaLean.base.float.add_IEEEFloat o u) e).isfinite = _ ∧ _
    rw [hv]
    exact ⟨rfl, rfl⟩
  · have he := DivisionZero.iszero_encoding u h
    rw [he]
    generalize u.signbit = s
    have hz (s : Bool) : ldexpFl (Fl.zero s : F64) e = Fl.zero s := by
      unfold ldexpFl
      rw [DivisionZero.zero_iszero .f64 s]
      simp only [Bool.or_true, ite_true]
    cases s <;>
      simp only [show JuliaLean.base.float.add_IEEEFloat (Fl.zero false) (Fl.zero false) =
        (Fl.zero false : F64) by decide +kernel,
        show JuliaLean.base.float.add_IEEEFloat (Fl.zero false) (Fl.zero true) =
          (Fl.zero false : F64) by decide +kernel, hz] <;> decide +kernel

open JuliaLean.Proofs.RemainingGaps in
theorem div12Approximation_zero (s : Bool) (y : F64)
    (hy : y.isfinite = true) (hyz : y.iszero = false) :
    divisionApproximation (Fl.zero s) y := by
  let x : F64 := Fl.zero s
  let q : F64 := Fl.zero (s != y.signbit)
  have hq : JuliaLean.base.float.div_IEEEFloat x y = q :=
    DivisionZero.divide_zero .f64 s y hy hyz
  have hz : JuliaLean.base.math.frexp (T := .f64) x = (x, 0) := by
    cases s <;> decide +kernel
  let m := (JuliaLean.base.math.frexp (T := .f64) y).1
  have hm := div12FrexpMantissa y hy hyz
  have hr : JuliaLean.base.float.div_IEEEFloat x m = q := by
    rw [DivisionZero.divide_zero .f64 s m hm.1 hm.2.1, hm.2.2.1]
  have hr' : f64Arithmetic.div (f64Arithmetic.frexp x).1 (f64Arithmetic.frexp y).1 = q := by
    change JuliaLean.base.float.div_IEEEFloat (JuliaLean.base.math.frexp (T := .f64) x).1 m = q
    rw [hz]
    exact hr
  have hz' : f64Arithmetic.iszero q = true := DivisionZero.source_iszero_zero .f64 _
  have hp : div12IEEE f64Arithmetic JuliaLean.base.int.ifelse x y = (q, q) := by
    unfold div12IEEE
    dsimp only
    simp only [hr', hz', Bool.true_or, JuliaLean.base.int.ifelse, ite_true]
  have hfin : q.isfinite = true := DivisionZero.zero_finite .f64 _
  change divisionApproximation x y
  unfold divisionApproximation
  dsimp only
  rw [hp, hq, if_pos hfin]
  refine ⟨hfin, hfin, ?_⟩
  have hx₀ : (floatFraction x).1 = 0 := DecodedPacking.zero_numerator _
  have hq₀ : (floatFraction q).1 = 0 := DecodedPacking.zero_numerator _
  change fractionAbsLe
    (fractionSub (fractionAdd (floatFraction q) (floatFraction q))
      ((floatFraction x).1 * (floatFraction y).2, (floatFraction x).2 * (floatFraction y).1))
    (fractionSub (floatFraction q)
      ((floatFraction x).1 * (floatFraction y).2, (floatFraction x).2 * (floatFraction y).1))
  simp [fractionAbsLe, fractionSub, fractionAdd, hx₀, hq₀]

private theorem div12Approximation_of_scaledLow (x y : F64) (w : Int) (M : Nat)
    (hM : 0 < M) :
    let p := div12IEEE f64Arithmetic JuliaLean.base.int.ifelse x y
    let q := JuliaLean.base.float.div_IEEEFloat x y
    let exact := ((floatFraction x).1 * (floatFraction y).2,
      (floatFraction x).2 * (floatFraction y).1)
    let r := fractionSub (floatFraction q) exact
    let l := floatFraction p.2
    q.isfinite = true → p.1 = q → p.2.isfinite = true →
    0 < l.2 →
    r.1 * (M : Int) = -w * r.2 →
    (0 ≤ w → 0 ≤ l.1) → (w ≤ 0 → l.1 ≤ 0) →
    l.1.natAbs * M ≤ 2*w.natAbs*l.2.natAbs →
    divisionApproximation x y := by
  dsimp only
  intro hq hh hf hden he hpos hneg hsize
  let p := div12IEEE f64Arithmetic JuliaLean.base.int.ifelse x y
  let q := JuliaLean.base.float.div_IEEEFloat x y
  let exact := ((floatFraction x).1 * (floatFraction y).2,
    (floatFraction x).2 * (floatFraction y).1)
  let r := fractionSub (floatFraction q) exact
  let l := floatFraction p.2
  change 0 < l.2 at hden
  change r.1 * (M : Int) = -w * r.2 at he
  change (0 ≤ w → 0 ≤ l.1) at hpos
  change (w ≤ 0 → l.1 ≤ 0) at hneg
  change l.1.natAbs * M ≤ 2*w.natAbs*l.2.natAbs at hsize
  apply div12Approximation_of_correction x y hq hh hf
  · change (0 ≤ r.1 * l.2 ∧ l.1 * r.2 ≤ 0) ∨ (r.1 * l.2 ≤ 0 ∧ 0 ≤ l.1 * r.2)
    have hM' : 0 < (M : Int) := Int.natCast_pos.mpr hM
    have h₁ (h : -w * r.2 ≤ 0) : r.1 ≤ 0 := by
      apply (Int.mul_le_mul_right hM').mp
      rwa [he, Int.zero_mul]
    have h₂ (h : 0 ≤ -w * r.2) : 0 ≤ r.1 := by
      apply (Int.mul_le_mul_right hM').mp
      rwa [he, Int.zero_mul]
    by_cases hw : 0 ≤ w <;> by_cases hr : 0 ≤ r.2
    · exact Or.inr ⟨Int.mul_nonpos_of_nonpos_of_nonneg
        (h₁ (Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hr)) (by omega),
        Int.mul_nonneg (hpos hw) hr⟩
    · exact Or.inl ⟨Int.mul_nonneg
        (h₂ (Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega))) (by omega),
        Int.mul_nonpos_of_nonneg_of_nonpos (hpos hw) (by omega)⟩
    · exact Or.inl ⟨Int.mul_nonneg (h₂ (Int.mul_nonneg (by omega) hr)) (by omega),
        Int.mul_nonpos_of_nonpos_of_nonneg (hneg (by omega)) hr⟩
    · exact Or.inr ⟨Int.mul_nonpos_of_nonpos_of_nonneg
        (h₁ (Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega))) (by omega),
        Int.mul_nonneg_of_nonpos_of_nonpos (hneg (by omega)) (by omega)⟩
  · change (l.1 * r.2).natAbs ≤ 2*(r.1 * l.2).natAbs
    have he' := congrArg Int.natAbs he
    simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg] at he'
    rw [Int.natAbs_mul, Int.natAbs_mul]
    apply Nat.le_of_mul_le_mul_right (c := M) _ hM
    calc
      _ = (l.1.natAbs * M) * r.2.natAbs := by ac_rfl
      _ ≤ (2*w.natAbs*l.2.natAbs) * r.2.natAbs := Nat.mul_le_mul_right _ hsize
      _ = (2*l.2.natAbs) * (w.natAbs*r.2.natAbs) := by ac_rfl
      _ = _ := by rw [← he']; ac_rfl

open JuliaLean.Proofs.RemainingGaps in
open JuliaLean.Proofs.base.math in
private theorem div12ResidualIdentity (x y : F64)
    (hx : Reasonable.ReasonableFl x) (hy : Reasonable.ReasonableFl y)
    (hxf : x.isfinite = true) (hyf : y.isfinite = true)
    (hxz : x.iszero = false) (hyz : y.iszero = false) :
    let a := mfNormSig (T := .f64) x
    let b := mfNormSig (T := .f64) y
    let p : Nat := if a < b then 53 else 52
    let c := Fl.roundQuotient (a * 2^p) b
    let s := x.signbit != y.signbit
    let e := (JuliaLean.base.math.frexp (T := .f64) x).2 - (JuliaLean.base.math.frexp (T := .f64) y).2
    let v := DecodedPacking.signedMantissa s (a * 2^p) - DecodedPacking.signedMantissa s (c*b)
    let w := v * (2^(e+1074-p).toNat : Nat)
    let r := fractionSub (floatFraction (JuliaLean.base.float.div_IEEEFloat x y))
      ((floatFraction x).1 * (floatFraction y).2, (floatFraction x).2 * (floatFraction y).1)
    r.1 * ((2^1074*b : Nat) : Int) = -w * r.2 := by
  let a := mfNormSig (T := .f64) x
  let b := mfNormSig (T := .f64) y
  let p : Nat := if a < b then 53 else 52
  let c := Fl.roundQuotient (a * 2^p) b
  let s := x.signbit != y.signbit
  let e := (JuliaLean.base.math.frexp (T := .f64) x).2 - (JuliaLean.base.math.frexp (T := .f64) y).2
  let q := JuliaLean.base.float.div_IEEEFloat x y
  let K := 2^(e+1074-p).toNat
  let μ : Nat := 2^1074
  let v := DecodedPacking.signedMantissa s (a * 2^p) - DecodedPacking.signedMantissa s (c*b)
  let w := v*(K : Int)
  let N := DivisionArguments.normalizedNumerator (T := .f64) x y
  let D := DivisionArguments.normalizedDenominator (T := .f64) x y
  obtain ⟨i, j, he, hlo, hhi, ha, hb, hN, hD⟩ :=
    div12ReasonableArguments x y hx hy hxf hyf hxz hyz
  change e = (i : Int) - j at he
  change -1020 ≤ e at hlo
  change e ≤ 1020 at hhi
  change N = DecodedPacking.signedMantissa s (a * 2^i) at hN
  change D = b*2^j at hD
  have hp : p = 52 ∨ p = 53 := by unfold p; split <;> simp
  have hc := div12MantissaBounds a b ha hb
  have hc0 : c ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < (2^52 : Nat)) hc.1)
  have hq : q = Fl.packRounded s c (e-p) := div12ReasonableQuotientPacked x y hx hy hxf hyf hxz hyz
  have hrat : q.toRat = DecodedPacking.dyadicPair s c (e-p) := by
    rw [hq]
    exact DecodedPacking.packRounded_toRat_no_carry (f := double) s c _ hc0 hc.2
      (by change -1074 ≤ e - p; omega)
      (by change e - p + 1023 + 52 < 2047; omega) (Or.inl hc.1)
  let H := 2^(-(e-p)).toNat
  let J := 2^(e-p).toNat
  have hpow : H*K = J*μ := by
    dsimp only [H, K, J, μ]
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  have hval : q.toRat.1*(H : Int) = DecodedPacking.signedMantissa s c*(J : Int)*q.toRat.2 := by
    rw [hrat]
    exact DecodedPacking.dyadicPair_value s c (e-p)
  have hqμ : q.toRat.1*(μ : Int) = DecodedPacking.signedMantissa s c*(K : Int)*q.toRat.2 := by
    apply Int.eq_of_mul_eq_mul_right (a := (H : Int))
      (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos _)))
    calc
      _ = (q.toRat.1*(H : Int))*(μ : Int) := by ac_rfl
      _ = (DecodedPacking.signedMantissa s c*q.toRat.2)*((J*μ : Nat) : Int) := by
        rw [hval, Int.natCast_mul]
        ac_rfl
      _ = _ := by rw [← hpow, Int.natCast_mul]; ac_rfl
  have hscale : (2^i : Nat)*μ = (2^p)*K*(2^j) := by
    dsimp only [μ, K]
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  have hNμ : N*(μ : Int) =
      DecodedPacking.signedMantissa s (a*2^p)*(K : Int)*(2^j : Nat) := by
    rw [hN, RationalError.signedMantissa_mul s a (2^i), Int.mul_assoc, ← Int.natCast_mul,
      hscale, Int.natCast_mul, Int.natCast_mul, RationalError.signedMantissa_mul s a (2^p)]
    ac_rfl
  let R := q.toRat.1*(D : Int) - N*q.toRat.2
  have hR : R*((μ*b : Nat) : Int) = -w*(q.toRat.2 * (D : Int)) := by
    have h := calc
      R*(μ : Int) =
          (q.toRat.1*(μ : Int))*(D : Int) - (N*(μ : Int))*q.toRat.2 := by
        dsimp only [R]
        rw [Int.sub_mul, Int.mul_right_comm q.toRat.1, Int.mul_right_comm N]
      _ = (DecodedPacking.signedMantissa s (c*b) -
          DecodedPacking.signedMantissa s (a*2^p)) * (K : Int) * q.toRat.2 * (2^j : Nat) := by
        rw [hqμ, hNμ, hD, Int.natCast_mul, RationalError.signedMantissa_mul s c b,
          Int.sub_mul, Int.sub_mul, Int.sub_mul]
        congr 1 <;> ac_rfl
      _ = -w*q.toRat.2*(2^j : Nat) := by
        dsimp only [w, v]
        simp only [Int.neg_mul_eq_neg_mul, Int.neg_sub]
    rw [Int.natCast_mul, ← Int.mul_assoc, h, hD, Int.natCast_mul]
    ac_rfl
  let n := x.toRat.1*(y.toRat.2 : Int)
  let d := (x.toRat.2 : Int)*y.toRat.1
  change (q.toRat.1*d - n*q.toRat.2)*((μ*b : Nat) : Int) = -w*(q.toRat.2*d)
  by_cases hs : y.toRat.1 < 0
  · have hn : n = -N := by
      simp only [N, DivisionArguments.normalizedNumerator, n, if_pos hs, Int.neg_neg]
    have hd : d = -(D : Int) := by
      simp only [D, DivisionArguments.normalizedDenominator, d, Int.natCast_mul,
        Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hs), Int.mul_neg, Int.neg_neg]
    rw [hn, hd]
    have ht : q.toRat.1 * -(D : Int) - -N * q.toRat.2 = -R := by
      dsimp only [R]
      simp only [Int.mul_neg, Int.neg_mul, Int.neg_sub]
      omega
    rw [ht, Int.neg_mul, hR, Int.mul_neg, Int.mul_neg]
  · have hn : n = N := by
      simp only [N, DivisionArguments.normalizedNumerator, n, if_neg hs]
    have hd : d = (D : Int) := by
      simp only [D, DivisionArguments.normalizedDenominator, d, Int.natCast_mul,
        Int.ofNat_natAbs_of_nonneg (by omega : 0 ≤ y.toRat.1)]
    rw [hn, hd]
    exact hR

open JuliaLean.Proofs.RemainingGaps in
open JuliaLean.Proofs.base.math in
open JuliaLean.Proofs.base.float in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem div12RoundedReasonable_proven : Div12RoundedReasonable := by
  intro x y hx hy hxf hyf hyz
  rw [isfinite_IEEEFloat_eq] at hxf hyf
  rw [iszero_float_eq] at hyz
  cases hxz : x.iszero
  case true =>
    rw [DivisionZero.iszero_encoding x hxz]
    exact div12Approximation_zero _ y hyf hyz
  case false =>
    let fx := JuliaLean.base.math.frexp (T := .f64) x
    let fy := JuliaLean.base.math.frexp (T := .f64) y
    let e := fx.2 - fy.2
    let a := mfNormSig (T := .f64) x
    let b := mfNormSig (T := .f64) y
    let p : Nat := if a < b then 53 else 52
    let c := Fl.roundQuotient (a * 2^p) b
    let s := x.signbit != y.signbit
    let v := DecodedPacking.signedMantissa s (a * 2^p) - DecodedPacking.signedMantissa s (c*b)
    let P := 2^(e+1074-p).toNat
    let w := v*(P : Int)
    let r := JuliaLean.base.float.div_IEEEFloat fx.1 fy.1
    let t := JuliaLean.C.jlFmaFloat r fy.1 (JuliaLean.base.float.neg_IEEEFloat fx.1)
    let m := JuliaLean.base.float.neg_IEEEFloat t
    let u := JuliaLean.base.float.div_IEEEFloat m fy.1
    let z := m.signbit != fy.1.signbit
    let l := ldexpFl u e
    have ⟨_, _, _, hElo, hEhi, ha, hb, _, _⟩ := div12ReasonableArguments x y hx hy hxf hyf hxz hyz
    have hB : 0 < b := Nat.lt_of_lt_of_le (by decide : 0 < (2^52 : Nat)) hb.1
    have hp : p = 52 ∨ p = 53 := by unfold p; split <;> simp
    have hv : 2*v.natAbs < b := by
      have hh := div12MantissaStrictResidual a b p hB hb.2 (by omega)
      cases hs : s
      · have hv : v = -(((c*b : Nat) : Int) - ((a*2^p : Nat) : Int)) := by
          simp only [v, hs, DecodedPacking.signedMantissa, Bool.false_eq_true, ite_false, Int.neg_sub]
        rwa [hv, Int.natAbs_neg]
      · have hv : v = (((c*b : Nat) : Int) - ((a*2^p : Nat) : Int)) := by
          simp only [v, hs, DecodedPacking.signedMantissa, ite_true]
          omega
        rwa [hv]
    let V := DecodedPacking.signedMantissa x.signbit (c*b) -
      DecodedPacking.signedMantissa x.signbit (a*2^p)
    have hU : u = Fl.roundRat (if y.signbit then V else -V) (b*2^p) z :=
      div12FrexpCorrection x y hxf hyf hxz hyz
    have hsign : (if y.signbit then V else -V) = v := by
      cases sx : x.signbit <;> cases sy : y.signbit <;>
        simp only [s, v, V, sx, sy, DecodedPacking.signedMantissa, Bool.false_eq_true,
          Bool.bne_false, Bool.bne_true, Bool.not_true, Bool.not_false, ite_true, ite_false] <;> omega
    rw [hsign] at hU
    have hu : u.isfinite = true :=
      (congrArg (fun t : F64 => t.isfinite) hU).trans (div12CorrectionStrict v b p z hB hb.2 hp hv).1
    have hL := div12RescaledLow v b p z e hB hb.2 hp hv hElo hEhi
    dsimp only at hL
    have hh : ldexpFl (Fl.roundRat v (b*2^p) z : F64) e = l := congrArg (fun t : F64 => ldexpFl t e) hU.symm
    rw [hh] at hL
    change l.isfinite = true ∧
      (0 ≤ v → 0 ≤ l.toRat.1) ∧ (v ≤ 0 → l.toRat.1 ≤ 0) ∧
      l.toRat.1.natAbs * 2^1074 * b ≤ 2*(v.natAbs * P)*l.toRat.2
      at hL
    let L := (div12IEEE f64Arithmetic JuliaLean.base.int.ifelse x y).2
    have hEq := div12LowZeroAdd u e hu
    change (ldexpFl (JuliaLean.base.float.add_IEEEFloat (Fl.zero false) u) e).isfinite =
      l.isfinite ∧ (ldexpFl (JuliaLean.base.float.add_IEEEFloat (Fl.zero false) u) e).toRat =
      l.toRat at hEq
    have hpair : L = ldexpFl (JuliaLean.base.float.add_IEEEFloat (Fl.zero false) u) e := by
      dsimp only [L]
      rw [div12NonzeroPair x y hxf hyf hxz hyz]
    rw [← hpair] at hEq
    have hf := hEq.1.trans hL.1
    have hP : 0 < (P : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
    have hM : 0 < (2^1074 : Nat)*b := Nat.mul_pos (Nat.two_pow_pos _) hB
    apply div12Approximation_of_scaledLow x y w _ hM
      (div12ReasonableQuotientFinite x y hx hy hxf hyf hyz)
      (div12ReasonableHigh x y hx hy hxf hyf hxz hyz) hf
      (Int.natCast_pos.mpr (finite_denominator_positive L hf))
      (div12ResidualIdentity x y hx hy hxf hyf hxz hyz)
    · change 0 ≤ w → 0 ≤ L.toRat.1
      rw [hEq.2]
      exact fun h => hL.2.1 ((Int.mul_nonneg_iff_of_pos_right hP).1 h)
    · change w ≤ 0 → L.toRat.1 ≤ 0
      rw [hEq.2]
      intro h
      apply hL.2.2.1
      apply (Int.mul_le_mul_right hP).mp
      rwa [Int.zero_mul]
    · change L.toRat.1.natAbs * (2^1074*b) ≤
        2*w.natAbs*(L.toRat.2 : Int).natAbs
      rw [hEq.2, Int.natAbs_natCast]
      simpa only [w, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_assoc] using hL.2.2.2

-- 15. SrlTwiceSumMatches
def SrlTwiceSumMatches : Prop :=
  ∀ (r : SRLF64) (refInt stepInt : Int),
    fractionEq (exactTpFraction r.ref) (refInt, 1) →
    fractionEq (exactTpFraction r.step) (stepInt, 1) →
    0 ≤ r.len.val → 1 ≤ r.offset.val → r.offset.val ≤ r.len.val →
    let expected := r.len.val * refInt +
      (r.len.val * (r.len.val + 1) / 2 - r.len.val * r.offset.val) * stepInt;
    -(2^53) ≤ expected → expected ≤ 2^53 →
    let out := sumStepRangeLenTwiceF64 r;
    JuliaLean.base.float.eq_IEEEFloat out (decF64 expected 1) = true

def srlTwiceSumCounterexample : SRLF64 :=
  ⟨⟨JuliaLean.base.float.floatOfInt .f64 (JuliaLean.base.int.lit .i64 (-51540000771)),
    JuliaLean.base.float.zero_float .f64⟩,
   ⟨JuliaLean.base.float.floatOfInt .f64 (JuliaLean.base.int.lit .i64 3),
    JuliaLean.base.float.zero_float .f64⟩,
   JuliaLean.base.int.lit .i64 34360000515,
   JuliaLean.base.int.lit .i64 1⟩

theorem srlTwiceSumMatches_refuted : ¬ SrlTwiceSumMatches := by
  intro h
  exact absurd (h srlTwiceSumCounterexample (-51540000771) 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

def SrlTwiceSumMatchesReasonable : Prop :=
  ∀ (r : SRLF64) (refInt stepInt : Int),
    Reasonable.ReasonableInt refInt → Reasonable.ReasonableInt stepInt →
    Reasonable.ReasonableFl r.ref.hi → Reasonable.ReasonableFl r.ref.lo →
    Reasonable.ReasonableFl r.step.hi → Reasonable.ReasonableFl r.step.lo →
    Reasonable.ReasonableJInt r.len → Reasonable.ReasonableJInt r.offset →
    fractionEq (exactTpFraction r.ref) (refInt, 1) →
    fractionEq (exactTpFraction r.step) (stepInt, 1) →
    0 ≤ r.len.val → 1 ≤ r.offset.val → r.offset.val ≤ r.len.val →
    let expected := r.len.val * refInt +
      (r.len.val * (r.len.val + 1) / 2 - r.len.val * r.offset.val) * stepInt;
    -(2^53) ≤ expected → expected ≤ 2^53 →
    let out := sumStepRangeLenTwiceF64 r;
    JuliaLean.base.float.eq_IEEEFloat out (decF64 expected 1) = true

theorem srlTwiceSumMatchesReasonable_weaken : SrlTwiceSumMatches → SrlTwiceSumMatchesReasonable :=
  fun h r a s _ _ _ _ _ _ _ _ => h r a s

/-! ## Group 1: Range lengths, constructors, slicing, and conversions (21 proven entries) -/

theorem srlNewF64_fields (ref step : TwicePrecision F64) (len offset : JInt .i64) (r : SRLF64)
    (h : srlNewF64 ref step len offset = .ok r) :
    r = ⟨ref, step, len, offset⟩ ∧ r.len = len ∧ r.offset = offset := by
  unfold srlNewF64 at h
  split at h
  · cases h
  · split at h
    · cases h; exact ⟨rfl, rfl, rfl⟩
    · cases h

theorem srlMakeTpF64_fields (ref step : TwicePrecision F64) (len offset : JInt .i64) (r : SRLF64)
    (h : srlMakeTpF64 ref step len offset = .ok r) :
    r = ⟨ref, step, len, offset⟩ ∧ r.len = len ∧ r.offset = offset :=
  srlNewF64_fields ref step len offset r h

theorem steprangelenHpF64_len_gen {I L R : Type} (ratio : I × I → JlX (TwicePrecision F64))
    (ratioBits : I × I → L → JlX (TwicePrecision F64))
    (make : TwicePrecision F64 → TwicePrecision F64 → L → L → JlX R)
    (length offsetOf : R → L)
    (hmake : ∀ a b n o r, make a b n o = .ok r → length r = n ∧ offsetOf r = o)
    (ref step : I × I) (nb len offset : L) (r : R)
    (h : steprangelenHpF64 ratio ratioBits make ref step nb len offset = .ok r) :
    length r = len ∧ offsetOf r = offset := by
  unfold steprangelenHpF64 at h
  simp only [Bind.bind, Except.bind] at h
  split at h; · cases h
  split at h; · cases h
  exact hmake _ _ _ _ r h

theorem hpRatioF64_len {t : IntTy} (ref step : JInt t × JInt t) (nb len offset : JInt .i64) (r : SRLF64)
    (h : hpRatioF64 ref step nb len offset = .ok r) : r.len = len ∧ r.offset = offset :=
  steprangelenHpF64_len_gen tpRatioF64 tpIntegerRatioBitsF64 srlMakeTpF64
    (fun x => x.len) (fun x => x.offset)
    (fun a b n o res hm => ⟨(srlMakeTpF64_fields a b n o res hm).2.1, (srlMakeTpF64_fields a b n o res hm).2.2⟩)
    ref step nb len offset r h

theorem hpFloat64_len (ref step : F64 ⊕ (F64 × F64)) (nb len offset : JInt .i64) (r : SRLF64)
    (h : hpFloat64 ref step nb len offset = .ok r) : r.len = len ∧ r.offset = offset := by
  have := srlMakeTpF64_fields _ _ _ _ r h
  exact ⟨this.2.1, this.2.2⟩

def HpBuildersLengthLaw {F I L N R : Type} (ops : FloatRangeOps F I L N R)
    (length : R → L) : Prop :=
  (∀ a b nb n o r, ops.hpRatio a b nb n o = .ok r → length r = n) ∧
  (∀ a b nb n o r, ops.hpFloat a b nb n o = .ok r → length r = n)

theorem f64RangeOps_law : HpBuildersLengthLaw f64RangeOps (fun r => r.len) :=
  ⟨fun a b nb n o r h => (hpRatioF64_len a b nb n o r h).1,
   fun a b nb n o r h => (hpFloat64_len (.inl a) (.inl b) nb n o r h).1⟩

theorem floatrange_len_gen {F I LI L N R : Type} (ops : FloatRangeOps F I L N R) (type : Type)
    (lenPlusZero : LI → L) (round : F → JlX L) (clamp : L → L → L → L)
    (floatInt : I → F) (offsetToInt : L → I) (one : L) (length : R → L)
    (hlaw : HpBuildersLengthLaw ops length)
    (start step : I) (len : LI) (den : I) (r : R)
    (h : floatrange ops type lenPlusZero round clamp floatInt offsetToInt one start step len den = .ok r) :
    length r = lenPlusZero len := by
  unfold floatrange at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h
  · exact hlaw.1 _ _ _ _ _ r h
  · split at h
    · cases h
    · exact hlaw.1 _ _ _ _ _ r h

theorem floatrangeF64_len (a s len den : JInt .i64) (r : SRLF64)
    (h : floatrangeF64 a s len den = .ok r) : r.len = len :=
  floatrange_len_gen f64RangeOps F64 id roundIntF64 clampI64
    (JuliaLean.base.float.floatOfInt .f64) id (JuliaLean.base.int.lit .i64 1)
    (fun x => x.len) f64RangeOps_law a s len den r h

theorem linspace1_len_gen {T I R : Type} (lenOps : IntegerOps I) (ops : Arithmetic T)
    (showT : T → String) (showLen : I → String) (isSmallFloat : Type → Bool)
    (toF64 : T → F64) (makeSmall : F64 → F64 → I → I → JlX R)
    (makeTwice : TwicePrecision T → TwicePrecision T → I → I → JlX R)
    (formatError : String → T → T → I → String) (length offsetOf : R → I)
    (hsmall : ∀ a b n o out, makeSmall a b n o = .ok out → length out = n ∧ offsetOf out = o)
    (htwice : ∀ a b n o out, makeTwice a b n o = .ok out → length out = n ∧ offsetOf out = o)
    (a b : T) (len : I) (r : R)
    (h : linspace1 lenOps ops showT showLen isSmallFloat toF64 makeSmall makeTwice formatError a b len = .ok r) :
    length r = len ∧ offsetOf r = lenOps.one := by
  unfold linspace1 at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h
  · split at h; · cases h
    split at h
    · exact hsmall _ _ _ _ r h
    · exact htwice _ _ _ _ r h
  · cases h

theorem linspace1F64_fields (a b : F64) (len : JInt .i64) (r : SRLF64)
    (h : linspace1F64 a b len = .ok r) : r.len = len ∧ r.offset = JuliaLean.base.int.lit .i64 1 :=
  linspace1_len_gen (jintOps .i64) f64Arithmetic (fun _ => "") (fun _ => "") (fun _ => false) id
    (fun _ _ _ _ => .error (.jl (.argumentError "unreachable"))) srlMakeTpF64
    (fun msg _ _ _ => msg) (fun x => x.len) (fun x => x.offset)
    (by intro _ _ _ _ _ hm; cases hm)
    (fun a b n o out hm => ⟨(srlMakeTpF64_fields a b n o out hm).2.1, (srlMakeTpF64_fields a b n o out hm).2.2⟩)
    a b len r h

theorem linspace1F64_len (a b : F64) (len : JInt .i64) (r : SRLF64)
    (h : linspace1F64 a b len = .ok r) : r.len = len :=
  (linspace1F64_fields a b len r h).1

theorem linspaceRational_len_gen {F I L W N R : Type} (ops : FloatRangeOps F I L N R)
    (lenPlusZero : L → L) (ls1 : F → F → L → JlX R)
    (toF64Int : I → F64) (toF64Len : L → F64) (roundInt : F64 → JlX L) (clamp : L → L → L → L)
    (widenLen : L → W) (widenInt : I → W) (wide : BasicArithmetic W) (one : L)
    (hpRatioWide : W × W → W × W → N → L → L → JlX R) (length : R → L)
    (hls1 : ∀ a b n r, ls1 a b n = .ok r → length r = n)
    (hhp : ∀ a b nb n o r, hpRatioWide a b nb n o = .ok r → length r = n)
    (startN stopN den : I) (len : L) (r : R)
    (h : linspaceRational ops lenPlusZero ls1 toF64Int toF64Len roundInt clamp
      widenLen widenInt wide one hpRatioWide startN stopN den len = .ok r) :
    length r = lenPlusZero len := by
  unfold linspaceRational at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h; · exact hls1 _ _ _ r h
  split at h; · exact hhp _ _ _ _ _ r h
  split at h; · cases h
  exact hhp _ _ _ _ _ r h

theorem linspaceRationalF64_len (a b den len : JInt .i64) (r : SRLF64)
    (h : linspaceRationalF64 a b den len = .ok r) : r.len = len :=
  linspaceRational_len_gen f64RangeOps id linspace1F64
    (JuliaLean.base.float.floatOfInt .f64) (JuliaLean.base.float.floatOfInt .f64)
    roundIntF64 clampI64 (JuliaLean.base.int.widenTo .i128) (JuliaLean.base.int.widenTo .i128)
    (jintArith .i128) (JuliaLean.base.int.lit .i64 1) (hpRatioF64 (t := .i128))
    (fun x => x.len) linspace1F64_len (fun a b nb n o res hm => (hpRatioF64_len a b nb n o res hm).1)
    a b den len r h

theorem linspaceIntegerTypeF64_len (a b len : JInt .i64) (r : SRLF64)
    (h : linspaceIntegerTypeF64 a b len = .ok r) : r.len = len :=
  linspaceRationalF64_len a b (JuliaLean.base.int.lit .i64 1) len r h

theorem linspaceFloat_len_gen {F I N R : Type} (ops : FloatRangeOps F I I N R)
    (lenPlusZero : I → I) (roundInt : F → JlX I) (float : I → F)
    (one : I) (isfinite : F → Bool) (prevfloat : F → F) (floatmax : F)
    (maxF minF : F → F → F) (clampF : F → F → F → F)
    (truncbits : F → N → F) (add12 : F → F → F × F)
    (hp : F × F → F × F → N → I → I → JlX R)
    (errorMessage : F → F → String) (length : R → I)
    (hhp : ∀ ref step nb n o r, hp ref step nb n o = .ok r → length r = n)
    (start stop : F) (len : I) (r : R)
    (h : linspaceFloat ops lenPlusZero roundInt float one isfinite prevfloat floatmax
      maxF minF clampF truncbits add12 hp errorMessage start stop len = .ok r) :
    length r = lenPlusZero len := by
  unfold linspaceFloat at h
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i imin0 _
      generalize (if (ops.integer.lt ops.integer.one imin0 && ops.integer.lt imin0 (lenPlusZero len)) = true then _ else _) = p at h
      rcases p with ⟨imin, ref, step⟩
      dsimp only at h
      split at h
      · exact hhp _ _ _ _ _ r h
      · exact hhp _ _ _ _ _ r h

theorem linspaceFloatF64_len (a b : F64) (len : JInt .i64) (r : SRLF64)
    (h : linspaceFloatF64 a b len = .ok r) : r.len = len :=
  linspaceFloat_len_gen f64RangeOps id roundIntF64 (JuliaLean.base.float.floatOfInt .f64)
    (JuliaLean.base.int.lit .i64 1) JuliaLean.base.float.isfinite_IEEEFloat
    JuliaLean.base.float.prevfloat (JuliaLean.base.float.floatmax_float .f64)
    fmaxF64 fminF64 fclampF64 truncbitsF64
    (add12Same f64Arithmetic JuliaLean.base.int.ifelse)
    (fun ref step nb l o => hpFloat64 (.inr ref) (.inr step) nb l o)
    (fun _ _ => "start and stop must be finite") (fun x => x.len)
    (fun ref step nb n o res hm => (hpFloat64_len (.inr ref) (.inr step) nb n o res hm).1)
    a b len r h

theorem rangeStartStopLength_len_gen {F I N R : Type} (ops : FloatRangeOps F I I N R)
    (lenPlusZero : I → I) (ls1 lsFloat : F → F → I → JlX R)
    (lsRatio : I → I → I → I → JlX R) (roundInt : F → JlX I)
    (length : R → I) (hlaw : HpBuildersLengthLaw ops length)
    (hls1 : ∀ a b n r, ls1 a b n = .ok r → length r = n)
    (hlsFloat : ∀ a b n r, lsFloat a b n = .ok r → length r = n)
    (hlsRatio : ∀ a b n d r, lsRatio a b n d = .ok r → length r = n)
    (start stop : F) (len one : I) (r : R)
    (h : rangeStartStopLength ops lenPlusZero ls1 lsFloat lsRatio roundInt start stop len one = .ok r) :
    length r = lenPlusZero len := by
  unfold rangeStartStopLength at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h; · exact hls1 _ _ _ r h
  split at h; · exact hlaw.2 _ _ _ _ _ r h
  split at h; · cases h
  split at h; · cases h
  split at h
  · split at h; · cases h
    split at h
    · split at h; · cases h
      split at h; · cases h
      split at h
      · exact hlsRatio _ _ _ _ r h
      · exact hlsFloat _ _ _ r h
    · exact hlsFloat _ _ _ r h
  · exact hlsFloat _ _ _ r h

theorem rangeStartStopLengthF64_len (a b : F64) (len : JInt .i64) (r : SRLF64)
    (h : rangeStartStopLengthF64 a b len = .ok r) : r.len = len :=
  rangeStartStopLength_len_gen f64RangeOps id linspace1F64 linspaceFloatF64
    (fun s e l d => linspaceRationalF64 s e d l) roundIntF64
    (fun x => x.len) f64RangeOps_law linspace1F64_len linspaceFloatF64_len
    (fun s e l d res hm => linspaceRationalF64_len s e d l res hm)
    a b len (JuliaLean.base.int.lit .i64 1) r h

theorem rangeStartStepLength_len_gen {F I L N R : Type} (ops : FloatRangeOps F I L N R)
    (type : Type) (lenPlusZero : L → L) (round : F → JlX L)
    (clampInt : L → L → L → L) (floatInt : I → F) (offsetToInt : L → I)
    (one : L) (length : R → L) (hlaw : HpBuildersLengthLaw ops length)
    (hIdem : ∀ x, lenPlusZero (lenPlusZero x) = lenPlusZero x)
    (a st : F) (len : L) (r : R)
    (h : rangeStartStepLength ops type lenPlusZero round clampInt floatInt offsetToInt one a st len = .ok r) :
    length r = lenPlusZero len := by
  unfold rangeStartStepLength at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | exact hlaw.2 _ _ _ _ _ r h
    | simpa only [hIdem] using
        (floatrange_len_gen ops type lenPlusZero round clampInt floatInt offsetToInt
          one length hlaw _ _ _ _ r h)
    | cases h

theorem rangeStartStepLengthF64_len (a s : F64) (len : JInt .i64) (r : SRLF64)
    (h : rangeStartStepLengthF64 a s len = .ok r) : r.len = len :=
  rangeStartStepLength_len_gen f64RangeOps F64 id roundIntF64 clampI64
    (JuliaLean.base.float.floatOfInt .f64) id (JuliaLean.base.int.lit .i64 1)
    (fun x => x.len) f64RangeOps_law (fun _ => rfl) a s len r h

theorem rangeStartStepLengthSameF64_len (a s : F64) (len : JInt .i64) (r : SRLF64)
    (h : rangeStartStepLengthSameF64 a s len = .ok r) : r.len = len :=
  rangeStartStepLengthF64_len a s len r h

theorem srlReverseF64_len (r out : SRLF64) (h : srlReverseF64 r = .ok out) : out.len = r.len :=
  (srlMakeTpF64_fields _ _ _ _ out h).2.1

theorem rangeStepStopLengthF64_len (s b : F64) (len : JInt .i64) (r : SRLF64)
    (h : rangeStepStopLengthF64 s b len = .ok r) : r.len = len := by
  unfold rangeStepStopLengthF64 rangeStepStopLength at h
  simp only [Bind.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i q hq
    rw [srlReverseF64_len q r h]
    exact rangeStartStepLengthF64_len b (JuliaLean.base.float.neg_IEEEFloat s) len q hq

def FloatrangeLength : Prop :=
  (∀ a s len den r, floatrangeF64 a s len den = .ok r → r.len = len) ∧
  (∀ {F I L N R : Type} (ops : FloatRangeOps F I L N R) (type : Type)
    (lenPlusZero : L → L) (round : F → JlX L) (clamp : L → L → L → L)
    (floatInt : I → F) (offsetToInt : L → I) (one : L) (length : R → L),
    HpBuildersLengthLaw ops length →
    ∀ start step len den r,
      floatrange ops type lenPlusZero round clamp floatInt offsetToInt one
        start step len den = .ok r → length r = lenPlusZero len)

theorem floatrangeLength_proven : FloatrangeLength :=
  ⟨floatrangeF64_len, fun ops type lenPlusZero round clamp floatInt offsetToInt one length hlaw start step len den r h =>
    floatrange_len_gen ops type lenPlusZero round clamp floatInt offsetToInt one length hlaw start step len den r h⟩

def HpRatioLength : Prop :=
  (∀ {t : IntTy} (ref step : JInt t × JInt t) (nb len offset : JInt .i64) r,
    hpRatioF64 ref step nb len offset = .ok r → r.len = len ∧ r.offset = offset) ∧
  (∀ {I L R : Type} (ratio : I × I → JlX (TwicePrecision F64))
    (ratioBits : I × I → L → JlX (TwicePrecision F64))
    (make : TwicePrecision F64 → TwicePrecision F64 → L → L → JlX R)
    (length : R → L),
    (∀ a b n o r, make a b n o = .ok r → length r = n) →
    ∀ ref step nb len offset r,
      steprangelenHpF64 ratio ratioBits make ref step nb len offset = .ok r →
      length r = len)

theorem hpRatioLength_proven : HpRatioLength := by
  refine ⟨fun ref step nb len offset r h => hpRatioF64_len ref step nb len offset r h, ?_⟩
  intro I L R ratio ratioBits make length hmake ref step nb len offset r h
  unfold steprangelenHpF64 at h
  dsimp only [Bind.bind, Except.bind] at h
  split at h; · cases h
  split at h; · cases h
  exact hmake _ _ _ _ r h

def HpFloatLength : Prop :=
  (∀ (ref step : F64 ⊕ (F64 × F64)) (nb len offset : JInt .i64) r,
    hpFloat64 ref step nb len offset = .ok r → r.len = len ∧ r.offset = offset) ∧
  (∀ (ref step : TwicePrecision F64) (len offset : JInt .i64) r,
    srlMakeTpF64 ref step len offset = .ok r → r = ⟨ref, step, len, offset⟩) ∧
  (∀ (ref step : TwicePrecision F64) (len offset : JInt .i64),
    JuliaLean.base.int.ltSame len (JuliaLean.base.int.lit .i64 0) = true →
    srlMakeTpF64 ref step len offset = .error (.jl (.argumentError "length cannot be negative"))) ∧
  (∀ {I L : Type} (asParts : F64 ⊕ (F64 × F64) → TwicePrecision F64)
    (truncate : TwicePrecision F64 → I → TwicePrecision F64)
    (make : TwicePrecision F64 → TwicePrecision F64 → L → L → JlX
      (StepRangeLen F64 (TwicePrecision F64) (TwicePrecision F64) L))
    (length : StepRangeLen F64 (TwicePrecision F64) (TwicePrecision F64) L → L),
    (∀ a b n o r, make a b n o = .ok r → length r = n) →
    ∀ ref step nb len offset r,
      steprangelenHpFloat64 asParts truncate make ref step nb len offset = .ok r →
      length r = len)

theorem hpFloatLength_proven : HpFloatLength := by
  refine ⟨hpFloat64_len, fun ref step len offset r h => (srlMakeTpF64_fields ref step len offset r h).1, ?_, ?_⟩
  · intro ref step len offset hlt
    simp [srlMakeTpF64, stepRangeLenFromTwicePrecision, srlNewF64, hlt]
  · intro I L asParts truncate make length hmake ref step nb len offset r h
    exact hmake _ _ _ _ r h

def HpTupleLength : Prop :=
  ∀ {T I L R : Type} (div : I → I → T) (make : T → T → L → L → JlX R)
    (refOf stepOf : R → T) (length : R → L) (offsetOf : R → L),
    (∀ a b n o r, make a b n o = .ok r →
      refOf r = a ∧ stepOf r = b ∧ length r = n ∧ offsetOf r = o) →
    ∀ ref step nb len offset r,
      steprangelenHpRatioIEEE div make ref step nb len offset = .ok r →
      refOf r = div ref.1 ref.2 ∧ stepOf r = div step.1 step.2 ∧
      length r = len ∧ offsetOf r = offset

theorem hpTupleLength_proven : HpTupleLength := by
  intro T I L R div make refOf stepOf length offsetOf hmake ref step nb len offset r h
  exact hmake _ _ _ _ r h

def HpFloatIEEELength : Prop :=
  (∀ (x : F64), asF64Scalar id x = x) ∧
  (∀ (a b : F64), asF64Pair id (a, b) = JuliaLean.base.float.add_IEEEFloat a b) ∧
  (∀ {F I L R : Type} (convert : F → F64)
    (make : F64 → F64 → L → L → JlX R) (refOf stepOf : R → F64) (length : R → L) (offsetOf : R → L),
    (∀ a b n o result, make a b n o = .ok result →
      refOf result = a ∧ stepOf result = b ∧ length result = n ∧ offsetOf result = o) →
    let asF64 : F ⊕ (F × F) → F64 := fun v => match v with
      | .inl x => asF64Scalar convert x
      | .inr p => asF64Pair convert p;
    ∀ (ref step : F ⊕ (F × F)) (nb : I) (len offset : L) (out : R),
      steprangelenHpFloatIEEE asF64 make ref step nb len offset = .ok out →
      refOf out = asF64 ref ∧ stepOf out = asF64 step ∧ length out = len ∧ offsetOf out = offset)

theorem hpFloatIEEELength_proven : HpFloatIEEELength := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro F I L R convert make refOf stepOf length offsetOf hmake asF64 ref step nb len offset out h
  exact hmake _ _ _ _ out h

def RsslPromoteLength : Prop :=
  (∀ (a : JInt .i64) (s : F64) (len : JInt .i64) r,
    rangeStartStepLengthIntFloatF64 a s len = .ok r → r.len = len) ∧
  (∀ (a : F64) (s : JInt .i64) (len : JInt .i64) r,
    rangeStartStepLengthFloatIntF64 a s len = .ok r → r.len = len) ∧
  (∀ (a s : F64) (len : JInt .i64) r,
    rangeStartStepLengthSameF64 a s len = .ok r → r.len = len)

theorem rsslPromoteLength_proven : RsslPromoteLength :=
  ⟨fun _ _ len r h => rangeStartStepLengthF64_len _ _ len r h,
   fun _ _ len r h => rangeStartStepLengthF64_len _ _ len r h,
   rangeStartStepLengthSameF64_len⟩

def RstslPromoteLength : Prop :=
  (∀ (s : JInt .i64) (b : F64) (len : JInt .i64) r,
    rangeStepStopLengthIntFloatF64 s b len = .ok r → r.len = len) ∧
  (∀ (s : F64) (b : JInt .i64) (len : JInt .i64) r,
    rangeStepStopLengthFloatIntF64 s b len = .ok r → r.len = len)

theorem rstslPromoteLength_proven : RstslPromoteLength :=
  ⟨fun _ _ len r h => rangeStepStopLengthF64_len _ _ len r h,
   fun _ _ len r h => rangeStepStopLengthF64_len _ _ len r h⟩

def LinspaceIntLength : Prop :=
  (∀ (a b len : JInt .i64) r,
    linspaceIntegerTypeF64 a b len = .ok r → r.len = len) ∧
  (∀ {A B I R : Type} (one : A → I) (linspaceRational : A → B → I → I → JlX R)
    (length : R → I),
    (∀ a b n d r, linspaceRational a b n d = .ok r → length r = n) →
    ∀ (a : A) (b : B) (len : I) (r : R),
      linspaceIntegerType one linspaceRational a b len = .ok r → length r = len)

theorem linspaceIntLength_proven : LinspaceIntLength :=
  ⟨linspaceIntegerTypeF64_len, fun _ _ _ hlaw a b len r h => hlaw a b len _ r h⟩

def LinspaceFloatMethod : Prop :=
  (∀ (a b : F64) (len : JInt .i64) r,
    linspaceFloatF64 a b len = .ok r → r.len = len) ∧
  (∀ (a b : F64) (len : JInt .i64),
    (JuliaLean.base.float.isfinite_IEEEFloat a = false ∨
     JuliaLean.base.float.isfinite_IEEEFloat b = false) →
    linspaceFloatF64 a b len = .error (.jl (.argumentError "start and stop must be finite")))

theorem linspaceFloatMethod_proven : LinspaceFloatMethod := by
  refine ⟨linspaceFloatF64_len, ?_⟩
  intro a b len h
  unfold linspaceFloatF64 linspaceFloat
  rcases h with ha | hb
  · simp [ha, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [hb, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

def Linspace1Method : Prop :=
  (∀ (a b : F64) (len : JInt .i64) r,
    linspace1F64 a b len = .ok r → r.len = len ∧ r.offset = JuliaLean.base.int.lit .i64 1) ∧
  (∀ (a b : F64) (len : JInt .i64),
    JuliaLean.base.int.ltSame len (JuliaLean.base.int.lit .i64 0) = true →
    linspace1F64 a b len = .error (.jl (.argumentError "negative length"))) ∧
  (∀ (a b : F64),
    JuliaLean.base.float.eq_IEEEFloat a b = false →
    linspace1F64 a b (JuliaLean.base.int.lit .i64 1) =
      .error (.jl (.argumentError "endpoints differ")))

theorem linspace1Method_proven : Linspace1Method := by
  refine ⟨linspace1F64_fields, ?_, ?_⟩
  · intro a b len hlt
    unfold linspace1F64 linspace1
    simp [jintOps, hlt, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · intro a b heq
    have hlt : JuliaLean.base.int.ltSame (JuliaLean.base.int.lit .i64 1) (JuliaLean.base.int.lit .i64 0) = false := by decide
    have hle : JuliaLean.base.int.leSame (JuliaLean.base.int.lit .i64 1) (JuliaLean.base.int.lit .i64 1) = true := by decide
    have he1 : JuliaLean.base.int.eqSame (JuliaLean.base.int.lit .i64 1) (JuliaLean.base.int.lit .i64 1) = true := by decide
    unfold linspace1F64 linspace1
    simp [jintOps, f64Arithmetic, fvArithmetic, hlt, hle, he1, heq, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

def RangeConstructorsLength : Prop :=
  (∀ (a b : F64) (len : JInt .i64) r,
    rangeStartStopLengthF64 a b len = .ok r → r.len = len) ∧
  (∀ (a s : F64) (len : JInt .i64) r,
    rangeStartStepLengthF64 a s len = .ok r → r.len = len) ∧
  (∀ (a s : F64) (len : JInt .i64) r,
    rangeStartStepLengthSameF64 a s len = .ok r → r.len = len) ∧
  (∀ (s b : F64) (len : JInt .i64) r,
    rangeStepStopLengthF64 s b len = .ok r → r.len = len) ∧
  FloatrangeLength ∧ LinspaceFloatMethod

theorem rangeConstructorsLength_proven : RangeConstructorsLength :=
  ⟨rangeStartStopLengthF64_len, rangeStartStepLengthF64_len,
   rangeStartStepLengthSameF64_len, rangeStepStopLengthF64_len,
   floatrangeLength_proven, linspaceFloatMethod_proven⟩

def ScalarMulLength : Prop :=
  (∀ (x : F64) (r out : SRLF64),
    scalarMulRangeF64 x r = .ok out → out.len = r.len ∧ out.offset = r.offset) ∧
  (∀ (r : SRLF64) (x : F64) (out : SRLF64),
    scalarMulRangeRightF64 r x = .ok out → out.len = r.len ∧ out.offset = r.offset)

theorem scalarMulLength_proven : ScalarMulLength := by
  refine ⟨?_, ?_⟩
  · intro x r out h
    have := srlMakeTpF64_fields _ _ _ _ out h
    exact ⟨this.2.1, this.2.2⟩
  · intro r x out h
    have := srlMakeTpF64_fields _ _ _ _ out h
    exact ⟨this.2.1, this.2.2⟩

def ScalarDivLength : Prop :=
  ∀ (r : SRLF64) (x : F64) (out : SRLF64),
    scalarDivRangeF64 r x = .ok out → out.len = r.len ∧ out.offset = r.offset

theorem scalarDivLength_proven : ScalarDivLength := by
  intro r x out h
  have := srlMakeTpF64_fields _ _ _ _ out h
  exact ⟨this.2.1, this.2.2⟩

def HiprecBool : Prop :=
  ∀ (r : SRLF64) (b : Bool),
    getindexHiprecF64 (fun _ : Bool => true) (fun b => if b then "true" else "false")
      (fun _ i => .ok (JuliaLean.base.int.lit .i64 (if i then 1 else 0))) r b =
      .error (.jl (.argumentError ("invalid index: " ++ (if b then "true" else "false") ++
        " of type Bool")))

theorem hiprecBool_proven : HiprecBool := by
  intro r b
  unfold getindexHiprecF64 getindexHiprec
  simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem addStepRangeLen_len_gen {T I : Type} (ops : BasicArithmetic I)
    (len1 len2 : StepRangeLen T (TwicePrecision T) (TwicePrecision T) I → I)
    (addTp : TwicePrecision T → TwicePrecision T → TwicePrecision T)
    (getindexHiprec : StepRangeLen T (TwicePrecision T) (TwicePrecision T) I → I → JlX (TwicePrecision T))
    (roundHalf : I → I → JlX I) (twiceprecision : TwicePrecision T → Nat → TwicePrecision T)
    (nbitslen : Type → I → I → Nat)
    (make : TwicePrecision T → TwicePrecision T → I → I → JlX (StepRangeLen T (TwicePrecision T) (TwicePrecision T) I))
    (hmake : ∀ ref st n o out, make ref st n o = .ok out → out.len = n)
    (r1 r2 out : StepRangeLen T (TwicePrecision T) (TwicePrecision T) I)
    (h : addStepRangeLen ops len1 len2 addTp getindexHiprec roundHalf twiceprecision nbitslen make r1 r2 = .ok out) :
    out.len = len1 r1 := by
  unfold addStepRangeLen at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h
  · exact hmake _ _ _ _ out h
  · split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    exact hmake _ _ _ _ out h

def AddSrlLength : Prop :=
  (∀ (r1 r2 : SRLF64),
    JuliaLean.base.int.eqSame r1.len r2.len = false →
    addStepRangeLenF64 r1 r2 = .error (.dimensionMismatch "argument dimensions must match")) ∧
  (∀ (r1 r2 out : SRLF64),
    addStepRangeLenF64 r1 r2 = .ok out → out.len = r1.len)

theorem addSrlLength_proven : AddSrlLength := by
  refine ⟨?_, ?_⟩
  · intro r1 r2 hne
    unfold addStepRangeLenF64 addStepRangeLen
    simp [jintArith, length_StepRangeLen, hne, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · intro r1 r2 out h
    exact addStepRangeLen_len_gen (T := F64) (I := JInt .i64)
      (jintArith .i64) length_StepRangeLen length_StepRangeLen
      (addTpSame (f64Arithmetic : BasicArithmetic F64))
      (getindexHiprecF64 (fun _ : JInt .i64 => false) (fun _ => "") (fun _ i => .ok i))
      roundHalfI64 (fun x nb => twiceprecisionTPF64 x (JuliaLean.base.int.lit .i64 nb))
      (fun _ l o => (nbitslenF64 l o).val.toNat) srlMakeTpF64
      (fun ref st n o res hm => (srlMakeTpF64_fields ref st n o res hm).2.1)
      r1 r2 out h

def TpSliceLength : Prop :=
  ∀ {T Ref Step LR U L I N Out : Type}
    (checkbounds : StepRangeLen T Ref Step LR → U → JlX Unit)
    (length : U → L) (stepHp : U → I)
    (stepHpRange : StepRangeLen T Ref Step LR → Step)
    (stepRange : StepRangeLen T Ref Step LR → Step)
    (firstBool : U → Bool) (firstIndex : U → I)
    (firstRange : StepRangeLen T Ref Step LR → T) (lastRange : StepRangeLen T Ref Step LR → T)
    (ops : Arithmetic L) (indexOps : Arithmetic I) (toLen : I → L) (toIndex : L → I)
    (offsetToLen : LR → L) (round : L → L) (clamp : L → L → L → L)
    (oneUnit zeroLen : L) (stepEqualsOne : I → Bool) (lenBelowTwo : L → Bool)
    (mulStep : Step → I → Step) (twiceprecision : Step → N → Step)
    (nbitslen : Type → L → L → N) (addRef : Ref → Step → Ref)
    (scaleStep : L → Step → Step) (makeT : T → Step → L → L → JlX Out)
    (makeRef : Ref → Step → L → L → JlX Out)
    (range : StepRangeLen T Ref Step LR) (slice : U) (out : Out)
    (lengthOut : Out → L),
    (∀ x st n o result, makeT x st n o = .ok result → lengthOut result = n) →
    (∀ x st n o result, makeRef x st n o = .ok result → lengthOut result = n) →
    ((getindexStepRangeLen checkbounds length stepHp stepHpRange stepRange false
        firstBool firstIndex firstRange lastRange ops indexOps toLen toIndex offsetToLen round clamp
        oneUnit zeroLen stepEqualsOne lenBelowTwo mulStep twiceprecision nbitslen addRef scaleStep
        makeT makeRef range slice = .ok out → lengthOut out = length slice) ∧
     (getindexStepRangeLen checkbounds length stepHp stepHpRange stepRange true
        firstBool firstIndex firstRange lastRange ops indexOps toLen toIndex offsetToLen round clamp
        oneUnit zeroLen stepEqualsOne lenBelowTwo mulStep twiceprecision nbitslen addRef scaleStep
        makeT makeRef range slice = .ok out →
        lengthOut out =
          if ops.eq (length slice) zeroLen then zeroLen
          else if ops.eq (length slice) oneUnit then
            (if firstBool slice then oneUnit else zeroLen)
          else oneUnit))

theorem tpSliceLength_proven : TpSliceLength := by
  intro T Ref Step LR U L I N Out checkbounds length stepHp stepHpRange stepRange
    firstBool firstIndex firstRange lastRange ops indexOps toLen toIndex offsetToLen round clamp
    oneUnit zeroLen stepEqualsOne lenBelowTwo mulStep twiceprecision nbitslen addRef scaleStep
    makeT makeRef range slice out lengthOut hmakeT hmakeRef
  refine ⟨?_, ?_⟩
  · intro h
    unfold getindexStepRangeLen at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · split at h <;> exact hmakeRef _ _ _ _ out h
  · intro h
    unfold getindexStepRangeLen at h
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, ↓reduceIte] at h
    split at h
    · cases h
    · by_cases h0 : ops.eq (length slice) zeroLen = true
      · simp only [h0, ↓reduceIte] at h ⊢
        exact hmakeT _ _ _ _ out h
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h1 : ops.eq (length slice) oneUnit = true
        · simp only [h1, ↓reduceIte] at h ⊢
          by_cases hf : firstBool slice = true
          · simp only [hf, ↓reduceIte] at h ⊢
            exact hmakeT _ _ _ _ out h
          · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h ⊢
            exact hmakeT _ _ _ _ out h
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact hmakeT _ _ _ _ out h

def CountedSRLConversion : Prop :=
  ∀ {T U V R S L I : Type}
    (convertR : U → JlX R) (convertS : V → JlX S) (convertL : I → JlX L)
    (length : StepRangeLen T U V I → I)
    (make : R → S → L → L → JlX (StepRangeLen T R S L))
    (r : StepRangeLen T U V I) (out : StepRangeLen T R S L),
    (∀ ref st n o result, make ref st n o = .ok result →
      result.ref = ref ∧ result.step = st ∧ result.len = n ∧ result.offset = o) →
    convertSRLIntegerCounted convertR convertS convertL length make r = .ok out →
    ∃ ref st n o, convertR r.ref = .ok ref ∧ convertS r.step = .ok st ∧
      convertL (length r) = .ok n ∧ convertL r.offset = .ok o ∧
      out.ref = ref ∧ out.step = st ∧ out.len = n ∧ out.offset = o

theorem countedSRLConversion_proven : CountedSRLConversion := by
  intro T U V R S L I convertR convertS convertL length make r out hmake h
  unfold convertSRLIntegerCounted at h
  simp only [Bind.bind, Except.bind] at h
  split at h; · cases h
  rename_i ref href
  split at h; · cases h
  rename_i st hst
  split at h; · cases h
  rename_i n hn
  split at h; · cases h
  rename_i o ho
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hmake ref st n o out h
  exact ⟨ref, st, n, o, href, hst, hn, ho, hr1, hr2, hr3, hr4⟩

def IntegerRangeSRLConversion : Prop :=
  ∀ {T R S L Q I : Type}
    (first : Q → I) (step : Q → I) (length : Q → I)
    (convertR : I → JlX R) (convertS : I → JlX S) (convertL : I → JlX L)
    (one : L) (make : R → S → L → L → JlX (StepRangeLen T R S L))
    (r : Q) (out : StepRangeLen T R S L),
    (∀ ref st n o result, make ref st n o = .ok result →
      result.ref = ref ∧ result.step = st ∧ result.len = n ∧ result.offset = o) →
    convertSRLIntegerRange first step length convertR convertS convertL one make r = .ok out →
    ∃ ref st n, convertR (first r) = .ok ref ∧ convertS (step r) = .ok st ∧
      convertL (length r) = .ok n ∧ out.ref = ref ∧ out.step = st ∧ out.len = n ∧ out.offset = one

theorem integerRangeSRLConversion_proven : IntegerRangeSRLConversion := by
  intro T R S L Q I first step length convertR convertS convertL one make r out hmake h
  unfold convertSRLIntegerRange at h
  simp only [Bind.bind, Except.bind] at h
  split at h; · cases h
  rename_i ref href
  split at h; · cases h
  rename_i st hst
  split at h; · cases h
  rename_i n hn
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hmake ref st n one out h
  exact ⟨ref, st, n, href, hst, hn, hr1, hr2, hr3, hr4⟩

def FloatSRLConversionLength : Prop :=
  ∀ {F I L N T R S Q : Type}
    (ops : FloatRangeOps F I L N (StepRangeLen T R S L)) (type : Type)
    (lenPlusZero : L → L) (round : F → JlX L) (clampInt : L → L → L → L)
    (float : I → F) (offsetToInt : L → I) (one : L)
    (first step : Q → F) (length : Q → L) (exact : F → I → I → Bool)
    (fallback : Q → JlX (StepRangeLen T R S L))
    (r : Q) (out : StepRangeLen T R S L),
    (∀ startN stepN n den result,
      floatrange ops type lenPlusZero round clampInt float offsetToInt one
        startN stepN n den = .ok result → result.len = lenPlusZero n) →
    (∀ range result, fallback range = .ok result →
      result.len = lenPlusZero (length range)) →
    convertSRLFloatRange ops type lenPlusZero round clampInt float offsetToInt one
      first step length exact fallback r = .ok out → out.len = lenPlusZero (length r)

theorem floatSRLConversionLength_proven : FloatSRLConversionLength := by
  intro F I L N T R S Q ops type lenPlusZero round clampInt float offsetToInt one
    first step length exact fallback r out hfr hfb h
  unfold convertSRLFloatRange at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | exact hfr _ _ _ _ out h
    | exact hfb r out h
    | cases h

def FallbackSRLConversion : Prop :=
  ∀ {T R S L U V W I : Type} (convertR : V → JlX R) (convertS : W → JlX S)
    (convertL : I → JlX L) (length : StepRangeLen U V W I → I)
    (make : R → S → L → L → JlX (StepRangeLen T R S L))
    (r : StepRangeLen U V W I) (out : StepRangeLen T R S L),
    (∀ a b n o result, make a b n o = .ok result →
      result.ref = a ∧ result.step = b ∧ result.len = n ∧ result.offset = o) →
    convertSRLFallback convertR convertS convertL length make r = .ok out →
    ∃ ref st n o, convertR r.ref = .ok ref ∧ convertS r.step = .ok st ∧
      convertL (length r) = .ok n ∧ convertL r.offset = .ok o ∧
      out.ref = ref ∧ out.step = st ∧ out.len = n ∧ out.offset = o

theorem fallbackSRLConversion_proven : FallbackSRLConversion := by
  intro T R S L U V W I convertR convertS convertL length make r out hmake h
  unfold convertSRLFallback at h
  simp only [Bind.bind, Except.bind] at h
  split at h; · cases h
  rename_i ref href
  split at h; · cases h
  rename_i st hst
  split at h; · cases h
  rename_i n hn
  split at h; · cases h
  rename_i o ho
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hmake ref st n o out h
  exact ⟨ref, st, n, o, href, hst, hn, ho, hr1, hr2, hr3, hr4⟩

def FallbackRangeConversion : Prop :=
  ∀ {T R S L Q I : Type} (first : Q → I) (step : Q → I) (length : Q → I)
    (convertR : I → JlX R) (convertS : I → JlX S) (convertL : I → JlX L)
    (one : L) (make : R → S → L → L → JlX (StepRangeLen T R S L)) (r : Q)
    (out : StepRangeLen T R S L),
    (∀ a b n o result, make a b n o = .ok result →
      result.ref = a ∧ result.step = b ∧ result.len = n ∧ result.offset = o) →
    convertRangeFallback first step length convertR convertS convertL one make r = .ok out →
    ∃ ref st n, convertR (first r) = .ok ref ∧ convertS (step r) = .ok st ∧
      convertL (length r) = .ok n ∧ out.ref = ref ∧ out.step = st ∧ out.len = n ∧ out.offset = one

theorem fallbackRangeConversion_proven : FallbackRangeConversion := by
  intro T R S L Q I first step length convertR convertS convertL one make r out hmake h
  unfold convertRangeFallback at h
  simp only [Bind.bind, Except.bind] at h
  split at h; · cases h
  rename_i ref href
  split at h; · cases h
  rename_i st hst
  split at h; · cases h
  rename_i n hn
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hmake ref st n one out h
  exact ⟨ref, st, n, href, hst, hn, hr1, hr2, hr3, hr4⟩

def TwiceConversionsComplete : Prop :=
  (∀ {T R S L : Type} (r : StepRangeLen T R S L), stepRangeIdentity r = r) ∧
  (∀ {T R S L R' S' L' : Type} (conv : StepRangeLen T R' S' L' → JlX (StepRangeLen T R S L))
    (r : StepRangeLen T R' S' L'), stepRangeConvert conv r = conv r) ∧
  (∀ {T R S L : Type} (conv : StepRangeLen T R S L → JlX (StepRangeLen F64 (TwicePrecision F64) (TwicePrecision F64) Int))
    (r : StepRangeLen T R S L), stepRangeFloat64Convert conv r = conv r) ∧
  (∀ {T U R S L : Type} (conv : StepRangeLen U R S L → JlX (StepRangeLen T F64 F64 Int))
    (r : StepRangeLen U R S L), stepRangeIEEEConvert conv r = conv r) ∧
  (∀ {Q : Type} (r : Q) (conv : Q → JlX (StepRangeLen F64 (TwicePrecision F64) (TwicePrecision F64) Int)),
    stepRangeFloat64AbstractConvert r conv = conv r) ∧
  (∀ {T Q : Type} (r : Q) (conv : Q → JlX (StepRangeLen T F64 F64 Int)),
    stepRangeIEEEAbstractConvert (R := Unit) r conv = conv r) ∧
  CountedSRLConversion ∧ IntegerRangeSRLConversion ∧ FloatSRLConversionLength ∧
  FallbackSRLConversion ∧ FallbackRangeConversion

theorem twiceConversionsComplete_proven : TwiceConversionsComplete :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
   countedSRLConversion_proven, integerRangeSRLConversion_proven, floatSRLConversionLength_proven,
   fallbackSRLConversion_proven, fallbackRangeConversion_proven⟩

/-! ## Group 2: Dekker arithmetic, TwicePrecision operations, nbitslen, sumpair, rat, lcm_unchecked (20 proven entries) -/

theorem wrapInt_congr (t : IntTy) {a b : Int}
    (h : a % ((2 ^ t.bits : Nat) : Int) = b % ((2 ^ t.bits : Nat) : Int)) :
    wrapInt t a = wrapInt t b := by
  cases t <;> simp only [wrapInt, IntTy.signed, IntTy.bits] at h ⊢ <;> simp at h ⊢ <;> omega

theorem wrapInt_emod_self (t : IntTy) (z : Int) :
    wrapInt t z % ((2 ^ t.bits : Nat) : Int) = z % ((2 ^ t.bits : Nat) : Int) := by
  cases t <;> simp only [wrapInt, IntTy.signed, IntTy.bits] <;> simp <;> omega

theorem wrapInt_val {t : IntTy} (x : JInt t) : wrapInt t x.val = x.val :=
  wrapInt_of_inRange t x.val x.property

theorem jint_eq {t : IntTy} {x y : JInt t} (h : x.val = y.val) : x = y := Subtype.ext h

theorem two_pow_pos_int (n : Nat) : (0 : Int) < ((2 ^ n : Nat) : Int) := by
  have := Nat.pow_pos (n := n) (by decide : 0 < 2); omega

theorem toJInt_ofInt_val (t : IntTy) (z : Int) :
    (JuliaLean.C.toJInt t (BitVec.ofInt t.bits z)).val = wrapInt t z := by
  unfold JuliaLean.C.toJInt JInt.wrap
  apply wrapInt_congr
  split
  · rw [BitVec.toInt_ofInt]
    exact Int.bmod_emod
  · rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by
      have := two_pow_pos_int t.bits; omega)), Int.emod_emod]

theorem neg_int_val {t : IntTy} (x : JInt t) :
    (JuliaLean.base.int.neg x).val = wrapInt t (-x.val) := by
  simp only [JuliaLean.base.int.neg, JuliaLean.base.int.neg_int, JuliaLean.C.jlNegInt, JuliaLean.C.fromJInt]
  rw [← BitVec.ofInt_neg, toJInt_ofInt_val]

theorem add_int_val {t : IntTy} (x y : JInt t) :
    (JuliaLean.base.int.add x y).val = wrapInt t (x.val + y.val) := by
  simp only [JuliaLean.base.int.add, JuliaLean.base.int.add_int, JuliaLean.C.jlAddInt, JuliaLean.C.fromJInt]
  rw [← BitVec.ofInt_add, toJInt_ofInt_val]

theorem sub_int_val {t : IntTy} (x y : JInt t) :
    (JuliaLean.base.int.sub x y).val = wrapInt t (x.val - y.val) := by
  simp only [JuliaLean.base.int.sub, JuliaLean.base.int.sub_int, JuliaLean.C.jlSubInt, JuliaLean.C.fromJInt]
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, toJInt_ofInt_val, Int.sub_eq_add_neg]

theorem mul_int_val {t : IntTy} (x y : JInt t) :
    (JuliaLean.base.int.mul x y).val = wrapInt t (x.val * y.val) := by
  simp only [JuliaLean.base.int.mul, JuliaLean.base.int.mul_int, JuliaLean.C.jlMulInt, JuliaLean.C.fromJInt]
  rw [← BitVec.ofInt_mul, toJInt_ofInt_val]

theorem mulSame_val {t : IntTy} (x y : JInt t) :
    (JuliaLean.base.int.mulSame x y).val = wrapInt t (x.val * y.val) := by
  cases t <;> exact mul_int_val x y

theorem neg_neg_jint {t : IntTy} (x : JInt t) :
    JuliaLean.base.int.neg (JuliaLean.base.int.neg x) = x := by
  apply jint_eq
  rw [neg_int_val, neg_int_val, ← wrapInt_val x]
  apply wrapInt_congr
  cases t <;> simp only [wrapInt, IntTy.signed, IntTy.bits] <;> simp <;> omega

theorem canonicalize2_jint_lo {t : IntTy} (x y : JInt t) :
    JuliaLean.base.int.add (JuliaLean.base.int.sub x (JuliaLean.base.int.add x y)) y =
      JuliaLean.base.int.lit t 0 := by
  apply jint_eq
  rw [add_int_val, sub_int_val, add_int_val]
  show wrapInt t (wrapInt t (x.val - wrapInt t (x.val + y.val)) + y.val) = wrapInt t 0
  apply wrapInt_congr
  cases t <;> simp only [wrapInt, IntTy.signed, IntTy.bits] <;> simp <;> omega

theorem add_zero_jint {t : IntTy} (x : JInt t) :
    JuliaLean.base.int.add x (JuliaLean.base.int.lit t 0) = x := by
  apply jint_eq
  rw [add_int_val, ← wrapInt_val x]
  apply wrapInt_congr
  cases t <;> simp only [JuliaLean.base.int.lit, JInt.wrap, wrapInt, IntTy.signed, IntTy.bits] <;> simp <;> omega

theorem add_comm_jint {t : IntTy} (x y : JInt t) :
    JuliaLean.base.int.add x y = JuliaLean.base.int.add y x := by
  apply jint_eq
  rw [add_int_val, add_int_val, Int.add_comm]

theorem add_neg_self_jint {t : IntTy} (x : JInt t) :
    JuliaLean.base.int.add x (JuliaLean.base.int.neg x) = JuliaLean.base.int.lit t 0 := by
  apply jint_eq
  rw [add_int_val, neg_int_val]
  show wrapInt t (x.val + wrapInt t (-x.val)) = wrapInt t 0
  apply wrapInt_congr
  cases t <;> simp only [wrapInt, IntTy.signed, IntTy.bits] <;> simp <;> omega

theorem sub_eq_add_neg_jint {t : IntTy} (x y : JInt t) :
    JuliaLean.base.int.sub x y = JuliaLean.base.int.add x (JuliaLean.base.int.neg y) := by
  apply jint_eq
  rw [sub_int_val, add_int_val, neg_int_val]
  apply wrapInt_congr
  cases t <;> simp only [wrapInt, IntTy.signed, IntTy.bits] <;> simp <;> omega

theorem sub_self_jint {t : IntTy} (x : JInt t) :
    JuliaLean.base.int.sub x x = JuliaLean.base.int.lit t 0 := by
  rw [sub_eq_add_neg_jint, add_neg_self_jint]

theorem ltSame_irrefl {t : IntTy} (x : JInt t) :
    JuliaLean.base.int.ltSame x x = false := by
  unfold JuliaLean.base.int.ltSame
  split <;> simp [JuliaLean.base.int.lt_BitSigned, JuliaLean.base.int.lt_BitUnsigned,
    JuliaLean.base.int.slt_int, JuliaLean.base.int.ult_int,
    JuliaLean.C.jlSltInt, JuliaLean.C.jlUltInt]

theorem fmt_width_pow (f : Fmt) : 2 ^ f.width = 2 * 2 ^ (f.eb + f.sb) := by
  rw [Fmt.width, show 1 + f.eb + f.sb = f.eb + f.sb + 1 by omega, Nat.pow_succ, Nat.mul_comm]

theorem fl_ofBits_toBits {f : Fmt} (x : Fl f) : Fl.ofBits x.toBits = x := by
  obtain ⟨⟨v, hv⟩⟩ := x
  simp only [Fl.ofBits, Fl.toBits, Nat.mod_eq_of_lt hv]

theorem fl_ext_toBits {f : Fmt} {x y : Fl f} (h : x.toBits = y.toBits) : x = y := by
  rw [← fl_ofBits_toBits x, ← fl_ofBits_toBits y, h]

theorem fl_bits_split {f : Fmt} (x : Fl f) :
    x.toBits = (if x.signbit then 2 ^ (f.eb + f.sb) else 0) + x.magnitude ∧
    x.magnitude < 2 ^ (f.eb + f.sb) := by
  have h : x.toBits < 2 * 2 ^ (f.eb + f.sb) := by
    have h1 := x.bits.isLt
    have h2 := fmt_width_pow f
    have h3 : x.toBits = x.bits.val := rfl
    omega
  have hW := Nat.two_pow_pos (f.eb + f.sb)
  refine ⟨?_, Nat.mod_lt _ hW⟩
  unfold Fl.signbit Fl.magnitude
  by_cases hs : x.toBits ≥ 2 ^ (f.eb + f.sb)
  · rw [Nat.mod_eq_sub_mod hs, Nat.mod_eq_of_lt (by omega)]
    simp only [hs, decide_true, ↓reduceIte]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp [hs]

theorem fl_neg_toBits {f : Fmt} (x : Fl f) :
    (Fl.neg x).toBits =
      if x.toBits ≥ 2 ^ (f.eb + f.sb) then x.toBits - 2 ^ (f.eb + f.sb)
      else x.toBits + 2 ^ (f.eb + f.sb) := by
  obtain ⟨⟨v, hv⟩⟩ := x
  have hw := fmt_width_pow f
  unfold Fl.neg Fl.signbit Fl.toBits Fl.ofBits
  dsimp only
  by_cases hs : v ≥ 2 ^ (f.eb + f.sb)
  · simp only [hs, decide_true, ↓reduceIte]
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact Nat.mod_eq_of_lt (by omega)

theorem fl_neg_neg {f : Fmt} (x : Fl f) : Fl.neg (Fl.neg x) = x := by
  have hx : x.toBits < 2 * 2 ^ (f.eb + f.sb) := fmt_width_pow f ▸ x.bits.isLt
  apply fl_ext_toBits
  rw [fl_neg_toBits, fl_neg_toBits]
  split <;> split <;> omega

theorem f64_neg_neg (x : F64) :
    JuliaLean.base.float.neg_IEEEFloat (JuliaLean.base.float.neg_IEEEFloat x) = x := by
  have h1 : (JuliaLean.base.float.FTy.f64.fmt == half) = false := rfl
  have h2 : (JuliaLean.base.float.FTy.f64.fmt == JuliaLean.C.bfloat) = false := rfl
  have hneg : ∀ y : F64, JuliaLean.base.float.neg_IEEEFloat y = Fl.neg y := by
    intro y
    unfold JuliaLean.base.float.neg_IEEEFloat JuliaLean.base.float.neg_float
      JuliaLean.C.jlNegFloat JuliaLean.C.unaryFloat JuliaLean.C.finishFloat
    simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [hneg (JuliaLean.base.float.neg_IEEEFloat x), hneg x]
  exact fl_neg_neg x

theorem lt_irrefl_fv {T : JuliaLean.base.float.FTy} (x : JuliaLean.base.float.FV T) :
    JuliaLean.base.float.lt_IEEEFloat x x = false := by
  unfold JuliaLean.base.float.lt_IEEEFloat JuliaLean.base.float.lt_float
    JuliaLean.C.jlLtFloat Fl.lt
  simp [bne_self_eq_false, Nat.lt_irrefl]

-- 1. TruncbitsIdentity (rangescov-truncbits-identity)
theorem fromJInt_reinterpret_Unsigned {T : JuliaLean.base.float.FTy} (x : JuliaLean.base.float.FV T) :
    JuliaLean.C.fromJInt (JuliaLean.base.float.reinterpret_Unsigned x) =
      BitVec.ofNat T.uintTy.bits x.toBits := by
  have hbits : T.uintTy.bits = T.fmt.width := by cases T <;> rfl
  have hx : x.toBits < 2 ^ T.uintTy.bits := hbits ▸ x.bits.isLt
  have hval : (JuliaLean.base.float.reinterpret_Unsigned x).val = (x.toBits : Int) := by
    cases T <;>
      simp only [JuliaLean.base.float.reinterpret_Unsigned,
        JuliaLean.base.float.reinterpret_Unsigned_Float64,
        JuliaLean.base.float.reinterpret_Unsigned_Float32,
        JuliaLean.base.float.reinterpret_Unsigned_Float16,
        JuliaLean.base.float.reinterpret_Int_Float,
        JuliaLean.base.float.bitcast_from_float,
        JuliaLean.base.int.bitcastFloat, JuliaLean.C.jlBitcast,
        JuliaLean.C.toJInt, JInt.wrap, wrapInt, IntTy.signed, IntTy.bits,
        JuliaLean.base.float.FTy.uintTy, Bool.false_eq_true, ↓reduceIte,
        BitVec.toNat_ofNat] at hx ⊢ <;>
      omega
  apply BitVec.eq_of_toNat_eq
  simp only [JuliaLean.C.fromJInt, hval, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

def TruncbitsIdentity : Prop :=
  (∀ (T : JuliaLean.base.float.FTy) (x : JuliaLean.base.float.FV T),
    truncbitsIEEE (bitOpsIEEE T) x (JuliaLean.base.int.lit .i64 0) = x) ∧
  (∀ (T : JuliaLean.base.float.FTy) (x : JuliaLean.base.float.FV T),
    truncmaskIEEE (bitOpsIEEE T) x (JuliaLean.base.int.typemax T.uintTy) = x) ∧
  (∀ (T : JuliaLean.base.float.FTy) (x : JuliaLean.base.float.FV T),
    truncmaskIEEE (bitOpsIEEE T) x (JuliaLean.base.int.lit T.uintTy 0) =
      JuliaLean.base.float.zero_float T) ∧
  (∀ {α M N : Type} (x : α) (m : M) (nb : N),
    truncmaskGeneric x m = x ∧ truncbitsGeneric x nb = x)

theorem truncmask_typemax (T : JuliaLean.base.float.FTy) (x : JuliaLean.base.float.FV T) :
    truncmaskIEEE (bitOpsIEEE T) x (JuliaLean.base.int.typemax T.uintTy) = x := by
  have htm : JuliaLean.C.fromJInt (JuliaLean.base.int.typemax T.uintTy) =
      BitVec.allOnes T.uintTy.bits := by cases T <;> decide +kernel
  have hbits : T.uintTy.bits = T.fmt.width := by cases T <;> rfl
  have hx : x.toBits < 2 ^ T.uintTy.bits := hbits ▸ x.bits.isLt
  unfold truncmaskIEEE bitOpsIEEE
  dsimp only
  have hband : JuliaLean.base.int.band (JuliaLean.base.int.typemax T.uintTy)
      (JuliaLean.base.float.reinterpret_Unsigned x) =
      JuliaLean.base.float.reinterpret_Unsigned x := by
    unfold JuliaLean.base.int.band JuliaLean.base.int.and_int JuliaLean.C.jlAndInt
    rw [htm, BitVec.allOnes_and]
    apply jint_eq
    rw [JuliaLean.C.fromJInt, toJInt_ofInt_val, wrapInt_val]
  rw [hband]
  unfold JuliaLean.base.float.reinterpret_Float_Int JuliaLean.base.float.bitcast_to_float JuliaLean.C.jlBitcast
  rw [fromJInt_reinterpret_Unsigned, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, fl_ofBits_toBits]

theorem truncbitsIdentity_proven : TruncbitsIdentity := by
  refine ⟨?_, truncmask_typemax, ?_, fun _ _ _ => ⟨rfl, rfl⟩⟩
  · intro T x
    have hshl : JuliaLean.base.int.shl_Int (JuliaLean.base.int.typemax T.uintTy)
        (JuliaLean.base.int.lit .i64 0) = JuliaLean.base.int.typemax T.uintTy := by
      cases T <;> decide +kernel
    unfold truncbitsIEEE
    show truncmaskIEEE (bitOpsIEEE T) x
      (JuliaLean.base.int.shl_Int (JuliaLean.base.int.typemax T.uintTy) (JuliaLean.base.int.lit .i64 0)) = x
    rw [hshl]
    exact truncmask_typemax T x
  · intro T x
    have hz : JuliaLean.C.fromJInt (JuliaLean.base.int.lit T.uintTy 0) = 0#T.uintTy.bits := by
      cases T <;> decide +kernel
    unfold truncmaskIEEE bitOpsIEEE
    dsimp only
    have hband : JuliaLean.base.int.band (JuliaLean.base.int.lit T.uintTy 0)
        (JuliaLean.base.float.reinterpret_Unsigned x) =
        JuliaLean.base.int.lit T.uintTy 0 := by
      unfold JuliaLean.base.int.band JuliaLean.base.int.and_int JuliaLean.C.jlAndInt
      rw [hz, BitVec.zero_and]
      cases T <;> decide +kernel
    rw [hband]
    cases T <;> decide +kernel

-- 2. Mul12IntExact (rangescov-mul12-int)
def intArithmetic : BasicArithmetic Int := {
  add := (· + ·), sub := (· - ·), mul := (· * ·),
  neg := (- ·), abs := fun a => if a < 0 then -a else a,
  lt := fun a b => decide (a < b), le := fun a b => decide (a ≤ b),
  gt := fun a b => decide (a > b), eq := fun a b => decide (a = b),
  zero := 0, one := 1, iszero := fun a => decide (a = 0),
  isfinite := fun _ => true
}

def intOps : IntegerOps Int := {
  add := (· + ·), sub := (· - ·), mul := (· * ·),
  div := fun a b => if b = 0 then .error (.jl .divideError) else .ok (a.tdiv b),
  rem := fun a b => if b = 0 then .error (.jl .divideError) else .ok (a.tmod b),
  neg := (- ·),
  abs := fun a => if a < 0 then -a else a, max := max,
  lt := fun a b => decide (a < b), le := fun a b => decide (a ≤ b),
  eq := fun a b => decide (a = b), isEven := fun a => decide (a.tmod 2 = 0),
  shiftRightOne := fun a => Int.fdiv a 2,
  gcd := fun a b => .ok (Int.ofNat (Nat.gcd a.natAbs b.natAbs)), zero := 0, one := 1
}

def Mul12IntExact : Prop :=
  (∀ x y : Int,
    let p := mul12Generic intArithmetic x y
    p.1 + p.2 = x * y ∧ p.2 = 0) ∧
  (∀ (t : IntTy) (x y : JInt t),
    let p := mul12Generic (jintArith t) x y
    p.1 = JuliaLean.base.int.mulSame x y ∧ p.2 = JuliaLean.base.int.lit t 0) ∧
  (∀ (s t : IntTy) (x : JInt s) (y : JInt t),
    let p := mul12Mixed JuliaLean.base.int.promoteSameSign
      (mul12Generic (jintArith (s.promote t))) x y
    p.1 = JuliaLean.base.int.mulSame (JuliaLean.base.int.widenTo (s.promote t) x)
      (JuliaLean.base.int.widenTo (s.promote t) y) ∧
    p.2 = JuliaLean.base.int.lit (s.promote t) 0)

theorem mul12IntExact_proven : Mul12IntExact := by
  refine ⟨fun x y => by simp [mul12Generic, intArithmetic],
    fun t x y => ⟨rfl, rfl⟩,
    fun s t x y => ⟨rfl, rfl⟩⟩

-- 3. TpNegInvolution (rangescov-tp-neg-involution)
def TpNegInvolution : Prop :=
  (∀ (x : TwicePrecision F64), negTp f64Arithmetic (negTp f64Arithmetic x) = x) ∧
  (∀ (t : IntTy) (x : TwicePrecision (JInt t)),
    negTp (jintArith t) (negTp (jintArith t) x) = x) ∧
  (∀ {T : Type} (ops : Arithmetic T) (x : TwicePrecision T),
    (∀ v, ops.neg (ops.neg v) = v) → negTp ops (negTp ops x) = x)

theorem tpNegInvolution_proven : TpNegInvolution := by
  refine ⟨?_, ?_, ?_⟩
  · intro x; cases x; simp [negTp, f64Arithmetic, fvArithmetic, f64_neg_neg]
  · intro t x; cases x; simp [negTp, jintArith, neg_neg_jint]
  · intro T ops x h; cases x; simp [negTp, h]

-- 4. TpLtIrrefl (rangescov-tp-lt-irrefl)
def TpLtIrrefl : Prop :=
  (∀ (T : JuliaLean.base.float.FTy) (x : TwicePrecision (JuliaLean.base.float.FV T)),
    tpLt (fvArithmetic T) x x = false) ∧
  (∀ (t : IntTy) (x : TwicePrecision (JInt t)),
    tpLt (jintArith t) x x = false) ∧
  (∀ {T : Type} (ops : Arithmetic T) (x : TwicePrecision T),
    (∀ v, ops.lt v v = false) → tpLt ops x x = false)

theorem tpLtIrrefl_proven : TpLtIrrefl := by
  refine ⟨?_, ?_, ?_⟩
  · intro T x; simp [tpLt, fvArithmetic, lt_irrefl_fv]
  · intro t x; simp [tpLt, jintArith, ltSame_irrefl]
  · intro T ops x h; simp [tpLt, h]

-- 5. IsbetweenSymmetric (rangescov-isbetween-symmetric)
def IsbetweenSymmetric : Prop :=
  ∀ {T : Type} (ops : Arithmetic T) (a x b : T),
    isbetween ops a x b = isbetween ops b x a

theorem isbetweenSymmetric_proven : IsbetweenSymmetric := by
  intro T ops a x b
  unfold isbetween
  cases (ops.le a x && ops.le x b) <;> cases (ops.le b x && ops.le x a) <;> rfl

-- 6. SumpairProduct (rangescov-sumpair-product)
def SumpairProduct : Prop :=
  ∀ n : Int, 0 ≤ n → n < 2^62 →
    let p := sumpair intOps n
    2 * p.1 * p.2 = n * (n + 1)

theorem sumpairProduct_proven : SumpairProduct := by
  intro n h0 _
  obtain ⟨k, rfl⟩ : ∃ k : Nat, n = Int.ofNat k := ⟨n.toNat, (Int.toNat_of_nonneg h0).symm⟩
  unfold sumpair intOps
  dsimp only
  have htmod : (Int.ofNat k).tmod 2 = Int.ofNat (k % 2) := rfl
  have hfdiv1 : Int.fdiv (Int.ofNat k) 2 = Int.ofNat (k / 2) := by cases k <;> rfl
  have hcond : decide ((Int.ofNat k).tmod 2 = 0) = decide (k % 2 = 0) := by
    rw [htmod]
    cases k % 2 <;> rfl
  simp only [hfdiv1, hcond]
  by_cases he : k % 2 = 0
  · simp only [he, decide_true, ↓reduceIte]
    change Int.ofNat (2 * (k + 1) * (k / 2)) = Int.ofNat (k * (k + 1))
    congr 1
    have h2 : 2 * (k / 2) = k := by omega
    calc 2 * (k + 1) * (k / 2) = (2 * (k / 2)) * (k + 1) := by ac_rfl
      _ = k * (k + 1) := by rw [h2]
  · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
    change Int.ofNat (2 * k * ((k + 1) / 2)) = Int.ofNat (k * (k + 1))
    congr 1
    have h2 : 2 * ((k + 1) / 2) = k + 1 := by omega
    calc 2 * k * ((k + 1) / 2) = k * (2 * ((k + 1) / 2)) := by ac_rfl
      _ = k * (k + 1) := by rw [h2]
-- 7. Canonicalize2ExactSum (twiceprecision-canonicalize2-exact-sum)
def exactFloatAdd (x y : F64) : Prop :=
  fractionEq (floatFraction (JuliaLean.base.float.add_IEEEFloat x y))
    (fractionAdd (floatFraction x) (floatFraction y))

def exactFloatSub (x y : F64) : Prop :=
  fractionEq (floatFraction (JuliaLean.base.float.sub_IEEEFloat x y))
    (fractionSub (floatFraction x) (floatFraction y))

theorem toRat_den_pos {f : Fmt} (x : Fl f) (h : x.isfinite = true) : 0 < x.toRat.2 := by
  unfold Fl.toRat
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rcases Decidable.em ((if x.expField == 0 then 1 - (f.bias : Int) - f.sb else (x.expField : Int) - f.bias - f.sb) ≥ 0) with hp | hp
  · simp only [hp, ↓reduceIte]; decide
  · simp only [hp, ↓reduceIte]; exact Nat.two_pow_pos _

theorem floatFraction_den_pos (x : F64) (h : x.isfinite = true) : 0 < (floatFraction x).2 := by
  have hd : 0 < x.toRat.2 := toRat_den_pos x h
  change 0 < (x.toRat.2 : Int)
  omega

def Canonicalize2ExactSum : Prop :=
  (∀ big little : Int,
    let p := canonicalize2 (· + ·) (· - ·) big little
    p.1 + p.2 = big + little ∧ p.2 = 0) ∧
  (∀ (t : IntTy) (big little : JInt t),
    let p := canonicalize2 JuliaLean.base.int.add JuliaLean.base.int.sub big little
    p.1 = JuliaLean.base.int.add big little ∧ p.2 = JuliaLean.base.int.lit t 0 ∧
    JuliaLean.base.int.add p.1 p.2 = JuliaLean.base.int.add big little) ∧
  (∀ x y : F64,
    (JuliaLean.base.float.sub_IEEEFloat x (JuliaLean.base.float.add_IEEEFloat x y)).isfinite = true →
    exactFloatSub x (JuliaLean.base.float.add_IEEEFloat x y) →
    exactFloatAdd (JuliaLean.base.float.sub_IEEEFloat x (JuliaLean.base.float.add_IEEEFloat x y)) y →
    let p := canonicalize2 JuliaLean.base.float.add_IEEEFloat JuliaLean.base.float.sub_IEEEFloat x y
    exactFloatSum p.1 p.2 x y)

theorem fraction_cancel_lemma (nhi dhi nb db ns ds na da nlo dlo : Int)
    (hdd : 0 < ds)
    (hsub : ns * (dhi * db) = (nhi * db - nb * dhi) * ds)
    (hadd : na * (ds * dlo) = (ns * dlo + nlo * ds) * da) :
    (nb * da + na * db) * (dhi * dlo) = (nhi * dlo + nlo * dhi) * (db * da) := by
  let A := nb * da * dhi * dlo * ds
  let B := nhi * dlo * db * da * ds
  let C := nlo * dhi * db * da * ds
  have h1 : (na * db) * (dhi * dlo) * ds = (na * (ds * dlo)) * (dhi * db) := by ac_rfl
  have h2 : ((ns * dlo + nlo * ds) * da) * (dhi * db) = (ns * (dhi * db)) * (dlo * da) + C := by
    dsimp only [C]; simp only [Int.add_mul]; ac_rfl
  have h3 : ((nhi * db - nb * dhi) * ds) * (dlo * da) = B - A := by
    dsimp only [A, B]; simp only [Int.sub_mul]; ac_rfl
  have h4 : (nb * da + na * db) * (dhi * dlo) * ds = A + (na * db) * (dhi * dlo) * ds := by
    dsimp only [A]; simp only [Int.add_mul]; ac_rfl
  have h5 : ((nhi * dlo + nlo * dhi) * (db * da)) * ds = B + C := by
    dsimp only [B, C]; simp only [Int.add_mul]; ac_rfl
  rw [h1, hadd, h2, hsub, h3] at h4
  have hmul : ((nb * da + na * db) * (dhi * dlo)) * ds =
      ((nhi * dlo + nlo * dhi) * (db * da)) * ds := by omega
  exact Int.eq_of_mul_eq_mul_right (by omega) hmul

theorem canonicalize2ExactSum_proven : Canonicalize2ExactSum := by
  refine ⟨?_, ?_, ?_⟩
  · intro big little
    dsimp only [canonicalize2]
    omega
  · intro t big little
    dsimp only [canonicalize2]
    rw [canonicalize2_jint_lo, add_zero_jint]
    exact ⟨rfl, rfl, rfl⟩
  · intro x y hfin hsub hadd
    unfold exactFloatSub fractionSub fractionEq at hsub
    unfold exactFloatAdd fractionAdd fractionEq at hadd
    unfold canonicalize2 exactFloatSum fractionAdd fractionEq
    dsimp only at hsub hadd ⊢
    have hdd := floatFraction_den_pos _ hfin
    exact fraction_cancel_lemma _ _ _ _ _ _ _ _ _ _ hdd hsub hadd

-- 8. Add12ExactSum (twiceprecision-add12-exact-sum)
def Add12ExactSum : Prop :=
  (∀ x y : Int,
    let p := add12Same intArithmetic JuliaLean.base.int.ifelse x y
    p.1 + p.2 = x + y ∧ p.2 = 0) ∧
  (∀ (t : IntTy) (x y : JInt t),
    let p := add12Same (jintArith t) JuliaLean.base.int.ifelse x y
    JuliaLean.base.int.add p.1 p.2 = JuliaLean.base.int.add x y ∧ p.2 = JuliaLean.base.int.lit t 0) ∧
  (∀ (s t : IntTy) (x : JInt s) (y : JInt t),
    let p := add12Mixed JuliaLean.base.int.promoteSameSign (jintArith (s.promote t))
      JuliaLean.base.int.ifelse x y
    JuliaLean.base.int.add p.1 p.2 =
      JuliaLean.base.int.add (JuliaLean.base.int.widenTo (s.promote t) x)
        (JuliaLean.base.int.widenTo (s.promote t) y) ∧
    p.2 = JuliaLean.base.int.lit (s.promote t) 0) ∧
  (∀ (T : JuliaLean.base.float.FTy) (x y : JuliaLean.base.float.FV T),
    JuliaLean.base.float.abs_IEEEFloat x ≠ JuliaLean.base.float.abs_IEEEFloat y →
    (JuliaLean.base.float.abs_IEEEFloat x).isnan = false →
    (JuliaLean.base.float.abs_IEEEFloat y).isnan = false →
    add12Same (fvArithmetic T) JuliaLean.base.int.ifelse x y =
      add12Same (fvArithmetic T) JuliaLean.base.int.ifelse y x)

theorem lt_trichotomy_pos_mag {f : Fmt} (a b : Fl f)
    (hne : a ≠ b) (hna : a.isnan = false) (hnb : b.isnan = false)
    (hsa : a.signbit = false) (hsb : b.signbit = false) :
    Fl.lt a b = !Fl.lt b a := by
  have heq : a.toBits ≠ b.toBits := fun h => hne (fl_ext_toBits h)
  unfold Fl.lt
  simp only [hna, hnb, hsa, hsb, Bool.false_or, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [Bool.and_comm b.iszero a.iszero]
  by_cases hz : (a.iszero && b.iszero) = true
  · simp only [Fl.iszero, Bool.and_eq_true, beq_iff_eq] at hz
    have ha := (fl_bits_split a).1
    have hb := (fl_bits_split b).1
    simp only [hsa, hsb, Bool.false_eq_true, ↓reduceIte, hz.1, hz.2] at ha hb
    omega
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : a.toBits < b.toBits
    · have hgt : ¬ (b.toBits < a.toBits) := by omega
      simp [hlt, hgt]
    · have hgt : b.toBits < a.toBits := by omega
      simp [hlt, hgt]

theorem ofBits_magnitude_signbit {f : Fmt} (y : Fl f) :
    (Fl.ofBits (f := f) y.magnitude).signbit = false := by
  have hw : 0 < 2 ^ (f.eb + f.sb) := Nat.two_pow_pos _
  have hpow := fmt_width_pow f
  have hlt : y.magnitude < 2 ^ (f.eb + f.sb) := Nat.mod_lt _ hw
  have htb : (Fl.ofBits (f := f) y.magnitude).toBits = y.magnitude := by
    unfold Fl.toBits Fl.ofBits
    exact Nat.mod_eq_of_lt (by omega)
  unfold Fl.signbit
  rw [htb]
  exact decide_eq_false (by omega)

theorem abs_signbit_false {T : JuliaLean.base.float.FTy} (x : JuliaLean.base.float.FV T) :
    (JuliaLean.base.float.abs_IEEEFloat x).signbit = false := by
  have h1 : (T.fmt == JuliaLean.C.bfloat) = false := by cases T <;> rfl
  unfold JuliaLean.base.float.abs_IEEEFloat JuliaLean.base.float.abs_float
    JuliaLean.C.jlAbsFloat JuliaLean.C.unaryFloat JuliaLean.C.finishFloat
  rw [h1, Bool.false_and]
  dsimp only [Bool.false_eq_true, ↓reduceIte]
  exact ofBits_magnitude_signbit _

theorem add12Same_jint (t : IntTy) (x y : JInt t) :
    let p := add12Same (jintArith t) JuliaLean.base.int.ifelse x y
    JuliaLean.base.int.add p.1 p.2 = JuliaLean.base.int.add x y ∧
    p.2 = JuliaLean.base.int.lit t 0 := by
  unfold add12Same JuliaLean.base.int.ifelse
  rcases Decidable.em ((jintArith t).gt ((jintArith t).abs y) ((jintArith t).abs x) = true) with h | h
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    dsimp only [jintArith, canonicalize2]
    rw [canonicalize2_jint_lo, add_zero_jint, add_comm_jint y x]
    exact ⟨rfl, rfl⟩
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    dsimp only [jintArith, canonicalize2]
    rw [canonicalize2_jint_lo, add_zero_jint]
    exact ⟨rfl, rfl⟩

theorem add12Same_int_eq (x y : Int) :
    add12Same intArithmetic JuliaLean.base.int.ifelse x y = (x + y, 0) := by
  unfold add12Same JuliaLean.base.int.ifelse
  rcases Decidable.em (intArithmetic.gt (intArithmetic.abs y) (intArithmetic.abs x) = true) with h | h <;>
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    dsimp only [intArithmetic, canonicalize2]
    ext <;> dsimp only <;> omega
theorem add12ExactSum_proven : Add12ExactSum := by
  refine ⟨?_, add12Same_jint, ?_, ?_⟩
  · intro x y
    dsimp only
    rw [add12Same_int_eq]
    exact ⟨by omega, rfl⟩
  · intro s t x y
    exact add12Same_jint (s.promote t)
      (JuliaLean.base.int.widenTo (s.promote t) x)
      (JuliaLean.base.int.widenTo (s.promote t) y)
  · intro T x y hne hna hnb
    unfold add12Same JuliaLean.base.int.ifelse fvArithmetic
    dsimp only
    have htri := lt_trichotomy_pos_mag (JuliaLean.base.float.abs_IEEEFloat x)
      (JuliaLean.base.float.abs_IEEEFloat y) hne hna hnb (abs_signbit_false x) (abs_signbit_false y)
    show (let p := if Fl.lt (JuliaLean.base.float.abs_IEEEFloat x) (JuliaLean.base.float.abs_IEEEFloat y) = true then (y, x) else (x, y);
      canonicalize2 JuliaLean.base.float.add_IEEEFloat JuliaLean.base.float.sub_IEEEFloat p.1 p.2) =
      (let p := if Fl.lt (JuliaLean.base.float.abs_IEEEFloat y) (JuliaLean.base.float.abs_IEEEFloat x) = true then (x, y) else (y, x);
      canonicalize2 JuliaLean.base.float.add_IEEEFloat JuliaLean.base.float.sub_IEEEFloat p.1 p.2)
    rw [htri]
    cases Fl.lt (JuliaLean.base.float.abs_IEEEFloat y) (JuliaLean.base.float.abs_IEEEFloat x) <;> rfl

-- 9. Mul12ProductExact (twiceprecision-mul12-exact-product)
def Mul12ProductExact : Prop :=
  (∀ (T : JuliaLean.base.float.FTy) (x y : JuliaLean.base.float.FV T),
    (mul12IEEE (fvArithmetic T) JuliaLean.base.int.ifelse x y).1 =
      JuliaLean.base.float.mul_IEEEFloat x y ∧
    (JuliaLean.base.float.isfinite_IEEEFloat (JuliaLean.base.float.mul_IEEEFloat x y) = false →
      mul12IEEE (fvArithmetic T) JuliaLean.base.int.ifelse x y =
        (JuliaLean.base.float.mul_IEEEFloat x y, JuliaLean.base.float.mul_IEEEFloat x y))) ∧
  (∀ x y : F64,
    let h := JuliaLean.base.float.mul_IEEEFloat x y
    let l := JuliaLean.C.jlFmaFloat x y (JuliaLean.base.float.neg_IEEEFloat h)
    JuliaLean.base.float.isfinite_IEEEFloat h = true →
    fractionEq (fractionAdd (floatFraction h) (floatFraction l))
      (fractionMul (floatFraction x) (floatFraction y)) →
    let p := mul12IEEE f64Arithmetic JuliaLean.base.int.ifelse x y
    fractionEq (fractionAdd (floatFraction p.1) (floatFraction p.2))
      (fractionMul (floatFraction x) (floatFraction y)))

theorem mul12ProductExact_proven : Mul12ProductExact := by
  refine ⟨?_, ?_⟩
  · intro T x y
    refine ⟨?_, ?_⟩
    · unfold mul12IEEE fvArithmetic JuliaLean.base.int.ifelse
      dsimp only
      split <;> rfl
    · intro hnf
      unfold mul12IEEE fvArithmetic JuliaLean.base.int.ifelse
      simp [hnf]
  · intro x y h l hfin hprod
    unfold mul12IEEE f64Arithmetic fvArithmetic JuliaLean.base.int.ifelse
    simp [h, l, hfin, hprod]

-- 10. TpFromSamePreservesValue (twiceprecision-value-constructor)
def TpFromSamePreservesValue : Prop :=
  (∀ x : F64,
    let p := tpFromSame f64Arithmetic x
    p.hi = x ∧ p.lo = JuliaLean.base.float.zero_float .f64 ∧
    fractionEq (exactTpFraction p) (floatFraction x) ∧
    tpOuter (fun _ => F64) (tpFromSame f64Arithmetic) x = p) ∧
  (∀ (t : IntTy) (x : JInt t),
    let p := tpFromSame (jintArith t) x
    JuliaLean.base.int.add p.hi p.lo = x ∧ p.lo = JuliaLean.base.int.lit t 0)

theorem toRat_zero_f64 : (JuliaLean.base.float.zero_float .f64).toRat.1 = 0 := by decide +kernel

theorem exactTpFraction_zero_lo (x : F64) :
    fractionEq (exactTpFraction ⟨x, JuliaLean.base.float.zero_float .f64⟩) (floatFraction x) := by
  unfold exactTpFraction fractionAdd fractionEq floatFraction
  dsimp only
  rw [toRat_zero_f64, Int.zero_mul, Int.add_zero, Int.mul_assoc,
    Int.mul_comm (Int.ofNat (JuliaLean.base.float.zero_float .f64).toRat.2)]
theorem tpFromSamePreservesValue_proven : TpFromSamePreservesValue := by
  refine ⟨?_, ?_⟩
  · intro x
    refine ⟨rfl, rfl, exactTpFraction_zero_lo x, rfl⟩
  · intro t x
    exact ⟨add_zero_jint x, rfl⟩

-- 11. TpFromValueExact (twiceprecision-constructor-value)
def TpFromValueExact : Prop :=
  (∀ (x : Int) (approx : Int → Int) (out : TwicePrecision Int),
    tpFromValue (fun n => .ok (approx n)) (fun n hi => n - hi) (fun d => .ok d) x = .ok out →
    out.hi + out.lo = x) ∧
  (∀ (s t : IntTy) (x : JInt s) (out : TwicePrecision (JInt t)),
    tpFromValue (fun i => .ok (JuliaLean.base.int.widenTo t i))
      (fun i hi => JuliaLean.base.int.sub (JuliaLean.base.int.widenTo t i) hi)
      (fun d => .ok d) x = .ok out →
    JuliaLean.base.int.add out.hi out.lo = JuliaLean.base.int.widenTo t x ∧
    out.lo = JuliaLean.base.int.lit t 0)

theorem tpFromValueExact_proven : TpFromValueExact := by
  refine ⟨?_, ?_⟩
  · intro x approx out h
    unfold tpFromValue at h
    cases h
    dsimp only
    omega
  · intro s t x out h
    unfold tpFromValue at h
    cases h
    dsimp only
    rw [sub_self_jint, add_zero_jint]
    exact ⟨rfl, rfl⟩

-- 12. TpRatioValue (twiceprecision-ratio-value)
def TpRatioValue : Prop :=
  ∀ {T I : Type} (div : I → I → T) (construct : T → JlX (TwicePrecision T)) (n d : I),
    tpRatioSmall div construct (n, d) = construct (div n d)

theorem tpRatioValue_proven : TpRatioValue := fun _ _ _ _ => rfl

-- 13. TwiceprecisionTruncPreservesValue (twiceprecision-truncation-preserves-value)
theorem sub_self_zero_f64 (x : F64) (hfin : x.isfinite = true) :
    JuliaLean.base.float.sub_IEEEFloat x x = JuliaLean.base.float.zero_float .f64 := by
  have hnan_x := Fl.isnan_of_finite hfin
  have hinf_x := Fl.isinf_of_finite hfin
  have hneg_fields : (Fl.neg x).expField = x.expField ∧ (Fl.neg x).frac = x.frac ∧
      (Fl.neg x).signbit = !x.signbit := by
    have hx : x.toBits < 2 ^ 64 := x.bits.isLt
    have hnb := fl_neg_toBits x
    change (Fl.neg x).toBits = if x.toBits ≥ 2 ^ 63 then x.toBits - 2 ^ 63 else x.toBits + 2 ^ 63 at hnb
    refine ⟨?_, ?_, ?_⟩
    · change (Fl.neg x).toBits / 2 ^ 52 % 2 ^ 11 = x.toBits / 2 ^ 52 % 2 ^ 11
      rw [hnb]; split <;> omega
    · change (Fl.neg x).toBits % 2 ^ 52 = x.toBits % 2 ^ 52
      rw [hnb]; split <;> omega
    · change decide ((Fl.neg x).toBits ≥ 2 ^ 63) = !decide (x.toBits ≥ 2 ^ 63)
      rw [hnb]
      by_cases hs : x.toBits ≥ 2 ^ 63
      · have h2 : ¬ (x.toBits - 2 ^ 63 ≥ 2 ^ 63) := by omega
        simp [hs, h2]
      · have h2 : x.toBits + 2 ^ 63 ≥ 2 ^ 63 := by omega
        simp [hs, h2]
  have hnan_nx : (Fl.neg x).isnan = false := by
    unfold Fl.isnan; rw [hneg_fields.1, hneg_fields.2.1]; exact hnan_x
  have hinf_nx : (Fl.neg x).isinf = false := by
    unfold Fl.isinf; rw [hneg_fields.1, hneg_fields.2.1]; exact hinf_x
  have hfin_nx : (Fl.neg x).isfinite = true := by
    unfold Fl.isfinite; rw [hneg_fields.1]; exact hfin
  have hrat_nx : (Fl.neg x).toRat = (-x.toRat.1, x.toRat.2) := by
    unfold Fl.toRat
    simp only [hfin, hfin_nx, hneg_fields.1, hneg_fields.2.1, hneg_fields.2.2,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases x.signbit <;> simp <;> repeat' (split <;> simp [Int.neg_mul])
  have hsub : JuliaLean.base.float.sub_IEEEFloat x x =
      JuliaLean.C.floatAdd x (Fl.neg x) := by
    have hbf : (JuliaLean.base.float.FTy.f64.fmt == JuliaLean.C.bfloat) = false := rfl
    unfold JuliaLean.base.float.sub_IEEEFloat JuliaLean.base.float.sub_float
      JuliaLean.C.jlSubFloat JuliaLean.C.finishFloat JuliaLean.C.floatSub
    simp only [hbf, hnan_x, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [hsub]
  unfold JuliaLean.C.floatAdd
  simp only [hnan_x, hnan_nx, hinf_x, hinf_nx, Bool.false_eq_true, ↓reduceIte]
  rw [hrat_nx, hneg_fields.2.2]
  have hsum0 : x.toRat.1 * (x.toRat.2 : Int) + -x.toRat.1 * (x.toRat.2 : Int) = 0 := by
    rw [Int.neg_mul, Int.add_right_neg]
  have hdpos : 0 < x.toRat.2 * x.toRat.2 := Nat.mul_pos (toRat_den_pos x hfin) (toRat_den_pos x hfin)
  have hd0 : (x.toRat.2 * x.toRat.2 == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; omega
  have hsb : (x.signbit && !x.signbit) = false := by cases x.signbit <;> rfl
  rw [hsum0, hsb]
  unfold Fl.roundRat
  simp [hd0, JuliaLean.base.float.zero_float]

def TwiceprecisionTruncPreservesValue : Prop :=
  (∀ x : F64, x.isfinite = true →
    let p := twiceprecisionIEEE bitOps64 f64Arithmetic x (JuliaLean.base.int.lit .i64 0)
    p = ⟨x, JuliaLean.base.float.zero_float .f64⟩ ∧
    fractionEq (exactTpFraction p) (floatFraction x)) ∧
  (∀ x : TwicePrecision F64, x.hi.isfinite = true →
    x.lo = JuliaLean.base.float.zero_float .f64 →
    twiceprecisionTPF64 x (JuliaLean.base.int.lit .i64 0) = x) ∧
  (∀ (x : TwicePrecision F64) (nb : JInt .i64),
    (truncbitsF64 x.hi nb).isfinite = true →
    (JuliaLean.base.float.sub_IEEEFloat x.hi (truncbitsF64 x.hi nb)).isfinite = true →
    exactFloatSub x.hi (truncbitsF64 x.hi nb) →
    exactFloatAdd (JuliaLean.base.float.sub_IEEEFloat x.hi (truncbitsF64 x.hi nb)) x.lo →
    fractionEq (exactTpFraction (twiceprecisionTPF64 x nb)) (exactTpFraction x)) ∧
  (∀ {t : IntTy} (nd : JInt t × JInt t) (nb : JInt .i64),
    tpRatioBitsF64 nd nb = tpIntegerRatioBitsF64 nd nb)

theorem twiceprecisionTruncPreservesValue_proven : TwiceprecisionTruncPreservesValue := by
  refine ⟨?_, ?_, ?_, fun _ _ => rfl⟩
  · intro x hfin
    have htb := truncbitsIdentity_proven.1 .f64 x
    unfold twiceprecisionIEEE f64Arithmetic fvArithmetic
    dsimp only
    rw [htb, sub_self_zero_f64 x hfin]
    exact ⟨rfl, exactTpFraction_zero_lo x⟩
  · intro x hfin hlo
    cases x with | mk hi lo =>
    dsimp only at hfin hlo
    subst hlo
    have htb := truncbitsIdentity_proven.1 .f64 hi
    have hadd0 : JuliaLean.base.float.add_IEEEFloat
        (JuliaLean.base.float.zero_float .f64) (JuliaLean.base.float.zero_float .f64) =
        JuliaLean.base.float.zero_float .f64 := by decide +kernel
    unfold twiceprecisionTPF64 twiceprecisionTP f64Arithmetic fvArithmetic
    dsimp only
    rw [htb, sub_self_zero_f64 hi hfin, hadd0]
  · intro x nb hfin_hi hfin_sub hsub hadd
    unfold truncbitsF64 at hfin_sub hsub hadd
    unfold exactFloatSub fractionSub fractionEq at hsub
    unfold exactFloatAdd fractionAdd fractionEq at hadd
    unfold twiceprecisionTPF64 twiceprecisionTP exactTpFraction f64Arithmetic fvArithmetic fractionAdd fractionEq
    dsimp only at hsub hadd ⊢
    have hdd := floatFraction_den_pos _ hfin_sub
    exact fraction_cancel_lemma _ _ _ _ _ _ _ _ _ _ hdd hsub hadd

-- 14. NbitslenCoversOffsets (twiceprecision-nbitslen-offset-capacity)
def tpNbitslenGeneric (len offset : Int) : Nat :=
  nbitslenGeneric (I := Int) (N := Nat)
    (fun a b => decide (a < b)) (fun a b => a - b) (fun a b => max a b)
    (fun a => if a ≤ 0 then 0 else a.toNat.log2 + 1) (fun a b => a + b) 2 1 1 0
    len offset

def tpNbitslen (len offset : Int) : Nat :=
  nbitslenIEEE tpNbitslenGeneric 53 2 cldNat Nat.min len offset

def NbitslenCoversOffsets : Prop :=
  (∀ r : SRLF64, nbitslenRangeF64 r = nbitslenF64 r.len r.offset) ∧
  (∀ len offset : Int, tpNbitslen len offset ≤ 27) ∧
  (∀ len offset : Int, len < 2 → tpNbitslen len offset = 0) ∧
  (∀ len offset : Nat, 2 ≤ len → 1 ≤ offset → offset ≤ len →
    2 ^ (tpNbitslenGeneric (len : Int) (offset : Int) - 1) ≥
      max (offset - 1) (len - offset)) ∧
  (∀ len offset : Nat, 2 ≤ len → 1 ≤ offset → offset ≤ len → len ≤ 2^26 →
    2 ^ (tpNbitslen (len : Int) (offset : Int) - 1) ≥
      max (offset - 1) (len - offset))

theorem tpNbitslenGeneric_eq (len offset : Int) :
    tpNbitslenGeneric len offset =
      if len < 2 then 0
      else
        let m := max (offset - 1) (len - offset) - 1
        (if m ≤ 0 then 0 else m.toNat.log2 + 1) + 1 := by
  unfold tpNbitslenGeneric nbitslenGeneric
  by_cases h : len < 2 <;> simp [h]

theorem nbitslenGeneric_covers (len offset : Nat) (hlen : 2 ≤ len) (hoff1 : 1 ≤ offset) (hoff2 : offset ≤ len) :
    2 ^ (tpNbitslenGeneric (len : Int) (offset : Int) - 1) ≥
      max (offset - 1) (len - offset) := by
  rw [tpNbitslenGeneric_eq]
  have hlt2 : ¬ ((len : Int) < 2) := by omega
  simp only [hlt2, ↓reduceIte]
  have hmax_eq : max ((offset : Int) - 1) ((len : Int) - (offset : Int)) =
      (max (offset - 1) (len - offset) : Nat) := by omega
  rw [hmax_eq]
  generalize hm : max (offset - 1) (len - offset) = m
  have hm1 : 1 ≤ m := by omega
  by_cases hm_eq1 : m = 1
  · subst hm_eq1; decide
  · have hnot_le : ¬ ((m : Int) - 1 ≤ 0) := by omega
    simp only [hnot_le, ↓reduceIte]
    have htoNat : ((m : Int) - 1).toNat = m - 1 := by omega
    rw [htoNat]
    rw [Nat.add_sub_cancel]
    have hpow : m - 1 < 2 ^ ((m - 1).log2 + 1) := Nat.lt_log2_self
    omega

theorem nbitslenCoversOffsets_proven : NbitslenCoversOffsets := by
  refine ⟨fun _ => rfl, ?_, ?_, nbitslenGeneric_covers, ?_⟩
  · intro len offset
    unfold tpNbitslen nbitslenIEEE
    have hcld : cldNat 53 2 = 27 := by decide
    rw [hcld]
    exact Nat.min_le_left 27 _
  · intro len offset hlt
    unfold tpNbitslen nbitslenIEEE
    rw [tpNbitslenGeneric_eq]
    simp [hlt]
  · intro len offset hlen hoff1 hoff2 hbound
    have hgen := nbitslenGeneric_covers len offset hlen hoff1 hoff2
    have hle27 : tpNbitslenGeneric (len : Int) (offset : Int) ≤ 27 := by
      rw [tpNbitslenGeneric_eq]
      have hlt2 : ¬ ((len : Int) < 2) := by omega
      simp only [hlt2, ↓reduceIte]
      have hmax_eq : max ((offset : Int) - 1) ((len : Int) - (offset : Int)) =
          (max (offset - 1) (len - offset) : Nat) := by omega
      rw [hmax_eq]
      generalize hm : max (offset - 1) (len - offset) = m
      have hm_lt : m < 2 ^ 26 := by omega
      split
      · omega
      · rename_i hnot_le
        have htoNat : ((m : Int) - 1).toNat = m - 1 := by omega
        rw [htoNat]
        have hm1_pos : 0 < m - 1 := by omega
        have hlog : (m - 1).log2 < 26 := by
          by_cases h26 : 26 ≤ (m - 1).log2
          · have hpow1 : 2 ^ 26 ≤ 2 ^ (m - 1).log2 := Nat.pow_le_pow_right (by decide) h26
            have hpow2 : 2 ^ (m - 1).log2 ≤ m - 1 := Nat.log2_self_le (by omega)
            omega
          · omega
        omega
    have heq : tpNbitslen (len : Int) (offset : Int) =
        tpNbitslenGeneric (len : Int) (offset : Int) := by
      unfold tpNbitslen nbitslenIEEE
      have hcld : cldNat 53 2 = 27 := by decide
      rw [hcld]
      exact Nat.min_eq_right hle27
    rw [heq]
    exact hgen
-- 15. TpNumberConversions (twiceprecision-number-conversions)
def TpPairConversions : Prop :=
  (∀ x : TwicePrecision F64, tpConvertIdentity x = x) ∧
  (∀ x : TwicePrecision F64, tpIdentity x = x) ∧
  (∀ x : TwicePrecision F64, floatTpAbstractFloat x = x) ∧
  (∀ x : TwicePrecision F64, floatTp (fun v => v) x = x) ∧
  (∀ (convert : F64 → JlX F64) x out,
    (∀ a, convert a = .ok a) → tpConvertParts convert x = .ok out →
    out.hi = x.hi ∧ out.lo = x.lo) ∧
  (∀ (x : TwicePrecision F64) (out : F64),
    convertTpToNumber (tpToNumber pure (fun a b => pure (JuliaLean.base.float.add_IEEEFloat a b))) x = .ok out →
    out = JuliaLean.base.float.add_IEEEFloat x.hi x.lo) ∧
  (∀ (v : F64) (out : TwicePrecision F64),
    convertNumberToTp (fun a => .ok (tpFromSame f64Arithmetic a)) v = .ok out →
    out = tpFromSame f64Arithmetic v) ∧
  (∀ (T R S : Type) (prom : Type → Type → Type),
    eltypeTwicePrecision T = T ∧
    promoteRuleTwicePrecision (R := R) (S := S) prom = TwicePrecision (prom R S) ∧
    promoteRuleTwicePrecisionNumber (R := R) (S := S) prom = TwicePrecision (prom R S))

def TpToNumberValue : Prop :=
  ∀ (x : TwicePrecision F64) (out : F64),
    tpToNumber (fun a => .ok a) (fun a b => .ok (JuliaLean.base.float.add_IEEEFloat a b)) x = .ok out →
    out = JuliaLean.base.float.add_IEEEFloat x.hi x.lo

def TpBigExact : Prop :=
  ∀ x : TwicePrecision F64,
    fractionEq (bigTp floatFraction fractionAdd x) (exactTpFraction x)

def TpNumberConversions : Prop := TpPairConversions ∧ TpToNumberValue ∧ TpBigExact

theorem fractionEq_refl (p : Int × Int) : fractionEq p p := rfl

theorem tpNumberConversions_proven : TpNumberConversions := by
  refine ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun x => by cases x; rfl, ?_, ?_, ?_,
    fun _ _ _ _ => ⟨rfl, rfl, rfl⟩⟩, ?_, ?_⟩
  · intro convert x out hconv h
    unfold tpConvertParts at h
    rw [hconv x.hi, hconv x.lo] at h
    have h' := Except.ok.inj h
    subst h'
    exact ⟨rfl, rfl⟩
  · intro x out h
    exact (Except.ok.inj h).symm
  · intro v out h
    exact (Except.ok.inj h).symm
  · intro x out h
    exact (Except.ok.inj h).symm
  · intro x
    exact fractionEq_refl (exactTpFraction x)

-- 16. TpZeroValue (twiceprecision-zero-representation)
def TpZeroValue : Prop :=
  fractionEq (exactTpFraction (zeroTpType f64Arithmetic)) (0, 1) ∧
  (∀ x : TwicePrecision F64,
    zeroTpValue (fun _ => zeroTpType f64Arithmetic) x = zeroTpType f64Arithmetic ∧
    fractionEq (exactTpFraction (zeroTpValue (fun _ => zeroTpType f64Arithmetic) x)) (0, 1)) ∧
  (∀ (t : IntTy) (x : TwicePrecision (JInt t)),
    zeroTpValue (fun _ => zeroTpType (jintArith t)) x =
      ⟨JuliaLean.base.int.lit t 0, JuliaLean.base.int.lit t 0⟩)

theorem tpZeroValue_proven : TpZeroValue := by
  have hz : fractionEq (exactTpFraction (zeroTpType f64Arithmetic)) (0, 1) := by decide +kernel
  refine ⟨hz, fun _ => ⟨rfl, hz⟩, fun _ _ => rfl⟩

-- 17. TpNumericOperations (twiceprecision-arithmetic-values)
def TpIntRingLaws : Prop :=
  ∀ (x y : TwicePrecision Int) (v : Int),
    let addOut := addTpSame intArithmetic x y
    let subOut := subTpSame intArithmetic x y
    let addNumOut := addTpNumber intArithmetic JuliaLean.base.int.ifelse x v
    let addNumLeft := addNumberTp intArithmetic JuliaLean.base.int.ifelse v x
    let subNumOut := subTpNumber intArithmetic JuliaLean.base.int.ifelse x v
    let subNumLeft := subNumberTp intArithmetic JuliaLean.base.int.ifelse v x
    let mulOut := mulTpSame intArithmetic (mul12Generic intArithmetic) JuliaLean.base.int.ifelse x y
    addOut.hi + addOut.lo = (x.hi + x.lo) + (y.hi + y.lo) ∧
    addOut.lo = 0 ∧
    subOut = addTpSame intArithmetic x (negTp intArithmetic y) ∧
    subOut.hi + subOut.lo = (x.hi + x.lo) - (y.hi + y.lo) ∧
    addNumLeft = addNumOut ∧
    addNumOut.hi + addNumOut.lo = (x.hi + x.lo) + v ∧
    subNumOut.hi + subNumOut.lo = (x.hi + x.lo) - v ∧
    subNumLeft.hi + subNumLeft.lo = v - (x.hi + x.lo) ∧
    ((x.hi = 0 → x.lo = 0) → (y.hi = 0 → y.lo = 0) →
      mulOut.hi + mulOut.lo = x.hi * y.hi + x.hi * y.lo + x.lo * y.hi) ∧
    mulOut.lo = 0 ∧
    ((x.hi = 0 → x.lo = 0) → y.lo = 0 →
      mulOut.hi + mulOut.lo = (x.hi + x.lo) * (y.hi + y.lo))

def TpPromotedLaws : Prop :=
  ∀ (s t : IntTy) (x : TwicePrecision (JInt s)) (y : TwicePrecision (JInt t)),
    let p := s.promote t
    let prom : TwicePrecision (JInt s) → TwicePrecision (JInt t) →
        TwicePrecision (JInt p) × TwicePrecision (JInt p) :=
      fun a b => (⟨JuliaLean.base.int.widenTo p a.hi, JuliaLean.base.int.widenTo p a.lo⟩,
                  ⟨JuliaLean.base.int.widenTo p b.hi, JuliaLean.base.int.widenTo p b.lo⟩)
    addTpPromoted prom (jintArith p) x y =
      addTpSame (jintArith p) (prom x y).1 (prom x y).2 ∧
    mulTpPromoted prom (jintArith p) (mul12Generic (jintArith p)) JuliaLean.base.int.ifelse x y =
      mulTpSame (jintArith p) (mul12Generic (jintArith p)) JuliaLean.base.int.ifelse
        (prom x y).1 (prom x y).2

def TpFloatArithmeticLaws : Prop :=
  (∀ (x y : TwicePrecision F64),
    subTpSame f64Arithmetic x y = addTpSame f64Arithmetic x (negTp f64Arithmetic y)) ∧
  (∀ (x : TwicePrecision F64) (v : F64),
    addNumberTp f64Arithmetic JuliaLean.base.int.ifelse v x =
      addTpNumber f64Arithmetic JuliaLean.base.int.ifelse x v ∧
    subTpNumber f64Arithmetic JuliaLean.base.int.ifelse x v =
      addTpNumber f64Arithmetic JuliaLean.base.int.ifelse x
        (JuliaLean.base.float.neg_IEEEFloat v) ∧
    subNumberTp f64Arithmetic JuliaLean.base.int.ifelse v x =
      addNumberTp f64Arithmetic JuliaLean.base.int.ifelse v (negTp f64Arithmetic x)) ∧
  (∀ (x : TwicePrecision F64) (v : F64),
    let construct := fun _ (b : F64) => .ok (tpFromSame f64Arithmetic b)
    let multiply := fun a b => .ok (mulTpF64 a b)
    mulNumberTp (fun b a => mulTpNumber f64Arithmetic JuliaLean.base.float.mul_IEEEFloat
      construct multiply a b JuliaLean.base.float.iszero_float JuliaLean.base.float.mul_IEEEFloat) v x =
    mulTpNumber f64Arithmetic JuliaLean.base.float.mul_IEEEFloat
      construct multiply x v JuliaLean.base.float.iszero_float JuliaLean.base.float.mul_IEEEFloat ∧
    (JuliaLean.base.float.iszero_float v = true →
      mulTpNumber f64Arithmetic JuliaLean.base.float.mul_IEEEFloat
        construct multiply x v JuliaLean.base.float.iszero_float JuliaLean.base.float.mul_IEEEFloat =
        .ok ⟨JuliaLean.base.float.mul_IEEEFloat x.hi v, JuliaLean.base.float.mul_IEEEFloat x.lo v⟩)) ∧
  (∀ (x : TwicePrecision F64),
    mulTpIntegerF64 x (JuliaLean.base.int.lit .i64 0) =
      ⟨JuliaLean.base.float.mul_IEEEFloat x.hi (JuliaLean.base.float.zero_float .f64),
       JuliaLean.base.float.mul_IEEEFloat x.lo (JuliaLean.base.float.zero_float .f64)⟩) ∧
  (∀ (x : TwicePrecision F64) (v : F64),
    let construct := fun _ (b : F64) => .ok (tpFromSame f64Arithmetic b)
    let divide := fun a b => .ok (divTpF64 a b)
    divTpNumber JuliaLean.base.float.div_IEEEFloat construct divide x v =
      .ok (divTpF64 x (tpFromSame f64Arithmetic v)))

def TpNumericOperations : Prop :=
  TpIntRingLaws ∧ TpPromotedLaws ∧ TpFloatArithmeticLaws


theorem tpNumericOperations_proven : TpNumericOperations := by
  refine ⟨?_, fun _ _ _ _ => ⟨rfl, rfl⟩, ?_⟩
  · intro x y v
    dsimp only
    refine ⟨?_, ?_, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold addTpSame canonicalize2
      rcases Decidable.em (intArithmetic.gt (intArithmetic.abs x.hi) (intArithmetic.abs y.hi) = true) with h | h <;>
      · simp only [h, ↓reduceIte, intArithmetic]
        omega
    · unfold addTpSame canonicalize2
      rcases Decidable.em (intArithmetic.gt (intArithmetic.abs x.hi) (intArithmetic.abs y.hi) = true) with h | h <;>
      · simp only [h, ↓reduceIte, intArithmetic]
        omega
    · unfold subTpSame addTpSame negTp canonicalize2
      rcases Decidable.em (intArithmetic.gt (intArithmetic.abs x.hi) (intArithmetic.abs (intArithmetic.neg y.hi)) = true) with h | h <;>
      · simp only [h, ↓reduceIte, intArithmetic]
        omega
    · unfold addTpNumber
      rw [add12Same_int_eq]
      dsimp only [canonicalize2, intArithmetic]
      omega
    · unfold subTpNumber addTpNumber
      rw [add12Same_int_eq]
      dsimp only [canonicalize2, intArithmetic]
      omega
    · unfold subNumberTp addNumberTp addTpNumber negTp
      rw [add12Same_int_eq]
      dsimp only [canonicalize2, intArithmetic]
      omega
    · intro hnx hny
      unfold mulTpSame mul12Generic canonicalize2 intArithmetic JuliaLean.base.int.ifelse
      dsimp only
      by_cases hz : (decide (x.hi * y.hi = 0) || !true) = true
      · simp only [Bool.not_true, Bool.or_false, decide_eq_true_eq] at hz
        rcases Int.mul_eq_zero.mp hz with hx0 | hy0
        · simp [hx0, hnx hx0]
        · simp [hy0, hny hy0]
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]
        omega
    · unfold mulTpSame mul12Generic canonicalize2 intArithmetic JuliaLean.base.int.ifelse
      dsimp only
      by_cases hz : (decide (x.hi * y.hi = 0) || !true) = true
      · simp only [Bool.not_true, Bool.or_false, decide_eq_true_eq] at hz
        simp [hz]
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]
        omega
    · intro hnx hylo
      unfold mulTpSame mul12Generic canonicalize2 intArithmetic JuliaLean.base.int.ifelse
      dsimp only
      by_cases hz : (decide (x.hi * y.hi = 0) || !true) = true
      · simp only [Bool.not_true, Bool.or_false, decide_eq_true_eq] at hz
        rcases Int.mul_eq_zero.mp hz with hx0 | hy0
        · simp [hx0, hnx hx0, hylo]
        · simp [hy0, hylo]
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, hylo, Int.mul_zero, Int.zero_add,
          Int.add_zero]
        grind
  · refine ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, ?_, ?_, fun _ _ => rfl⟩
    · intro x v
      refine ⟨rfl, ?_⟩
      intro hz
      unfold mulTpNumber
      simp [hz, Pure.pure, Except.pure]
    · intro x
      have heq0 : JuliaLean.base.int.eqSame (JuliaLean.base.int.lit .i64 0)
          (JuliaLean.base.int.lit .i64 0) = true := by decide +kernel
      have hf0 : JuliaLean.base.float.floatOfInt .f64 (JuliaLean.base.int.lit .i64 0) =
          JuliaLean.base.float.zero_float .f64 := by decide +kernel
      unfold mulTpIntegerF64 mulTpInteger
      simp [heq0, hf0]
-- 18. RsslStepReportsInput (twiceprecision-step-range-value)
def RsslStepReportsInput : Prop :=
  (∀ (r : SRLF64),
    stepTpFloat (tpToNumber pure (fun a b => pure (JuliaLean.base.float.add_IEEEFloat a b))) r =
      .ok (JuliaLean.base.float.add_IEEEFloat r.step.hi r.step.lo) ∧
    stepTpGeneric (tpToNumber pure (fun a b => pure (JuliaLean.base.float.add_IEEEFloat a b))) r =
      .ok (JuliaLean.base.float.add_IEEEFloat r.step.hi r.step.lo)) ∧
  (∀ (t : IntTy) (r : StepRangeLen (JInt t) (TwicePrecision (JInt t)) (TwicePrecision (JInt t)) (JInt .i64)),
    stepTpGeneric (tpToNumber pure (fun a b => pure (JuliaLean.base.int.add a b))) r =
      .ok (JuliaLean.base.int.add r.step.hi r.step.lo)) ∧
  (∀ (ref : TwicePrecision F64) (s : F64) (len offset : JInt .i64) (r : SRLF64),
    srlMakeTpF64 ref (tpFromSame f64Arithmetic s) len offset = .ok r →
    stepTpFloat (tpToNumber pure (fun a b => pure (JuliaLean.base.float.add_IEEEFloat a b))) r =
      .ok (JuliaLean.base.float.add_IEEEFloat s (JuliaLean.base.float.zero_float .f64)))

theorem rsslStepReportsInput_proven : RsslStepReportsInput := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, ?_⟩
  intro ref s len offset r h
  have hr := (srlMakeTpF64_fields ref (tpFromSame f64Arithmetic s) len offset r h).1
  subst hr
  rfl

-- 19. RatDenominatorPositive (twiceprecision-rat-terminates)
theorem ratLoop_bound_gen {F I : Type} (fuel : Nat) (ops : RatOps F I) (x y : F)
    (a b c d : I) (n outD : I)
    (hba : ops.integer.le (ops.integer.max (ops.integer.abs a) (ops.integer.abs b))
      (ops.convertBound ops.bound) = true)
    (h : ratLoop fuel ops x y a b c d = .ok (n, outD)) :
    ops.integer.le (ops.integer.max (ops.integer.abs n) (ops.integer.abs outD))
      (ops.convertBound ops.bound) = true := by
  induction fuel generalizing y a b c d with
  | zero =>
    unfold JuliaLean.base.twiceprecision.ratLoop at h
    cases h
  | succ k ih =>
    unfold JuliaLean.base.twiceprecision.ratLoop at h
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    split at h
    · cases h; exact hba
    · split at h
      · cases h
      · rename_i f _
        by_cases hle' : ops.integer.le
            (ops.integer.max
              (ops.integer.abs (ops.integer.add (ops.integer.mul f a) c))
              (ops.integer.abs (ops.integer.add (ops.integer.mul f b) d)))
            (ops.convertBound ops.bound) = true
        · simp only [hle', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · cases h; exact hle'
          · exact ih _ _ _ _ _ hle' h
        · have hfalse : ops.integer.le
              (ops.integer.max
                (ops.integer.abs (ops.integer.add (ops.integer.mul f a) c))
                (ops.integer.abs (ops.integer.add (ops.integer.mul f b) d)))
              (ops.convertBound ops.bound) = false := Bool.eq_false_iff.mpr hle'
          simp only [hfalse, Bool.not_false, ↓reduceIte] at h
          cases h
          exact hba

def RatDenominatorPositive : Prop :=
  (∀ {F I : Type} (ops : RatOps F I) (fuel : Nat) (x : F) (n d : I),
    ops.integer.le
      (ops.integer.max (ops.integer.abs ops.integer.one) (ops.integer.abs ops.integer.zero))
      (ops.convertBound ops.bound) = true →
    rat ops x fuel = .ok (n, d) →
    ops.integer.le (ops.integer.max (ops.integer.abs n) (ops.integer.abs d))
      (ops.convertBound ops.bound) = true) ∧
  (∀ (x : F64) (fuel : Nat) (n d : JInt .i64),
    ratF64 x fuel = .ok (n, d) →
    JuliaLean.base.int.leSame
      (JuliaLean.base.int.jmax (JuliaLean.base.int.abs n) (JuliaLean.base.int.abs d))
      (JuliaLean.base.int.lit .i64 16777216) = true) ∧
  (ratF64 (JuliaLean.base.float.zero_float .f64) 100 =
    .ok (JuliaLean.base.int.lit .i64 0, JuliaLean.base.int.lit .i64 1)) ∧
  (∀ (α : Type),
    narrowAbstract α = .f64 ∧ narrowF64 = .f32 ∧ narrowF32 = .f16 ∧ narrowF16 = .f16)

theorem ratDenominatorPositive_proven : RatDenominatorPositive := by
  refine ⟨?_, ?_, by decide +kernel, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  · intro F I ops fuel x n d hinit h
    exact ratLoop_bound_gen fuel ops x x ops.integer.one ops.integer.zero
      ops.integer.zero ops.integer.one n d hinit h
  · intro x fuel n d h
    have hinit : f64RatOps.integer.le
        (f64RatOps.integer.max (f64RatOps.integer.abs f64RatOps.integer.one)
          (f64RatOps.integer.abs f64RatOps.integer.zero))
        (f64RatOps.convertBound f64RatOps.bound) = true := by decide +kernel
    exact ratLoop_bound_gen fuel f64RatOps x x f64RatOps.integer.one f64RatOps.integer.zero
      f64RatOps.integer.zero f64RatOps.integer.one n d hinit h

theorem ratLoop_zero_fuel_cannot_succeed {F I : Type} (ops : RatOps F I)
    (x y : F) (a b c d : I) (out : I × I) :
    ratLoop 0 ops x y a b c d ≠ .ok out := by
  intro h
  cases h

theorem ratF64_zero_fuel :
    ratF64 (decF64 1) 0 = .error (.errorException "fuel") := rfl

theorem ratF64_one_positive_fuel :
    ratF64 (decF64 1) 1 =
      .ok (JuliaLean.base.int.lit .i64 1, JuliaLean.base.int.lit .i64 1) := by
  decide +kernel
-- 20. LcmUncheckedMultiple (twiceprecision-lcm-unchecked-multiple)
def LcmUncheckedMultiple : Prop :=
  ∀ a b : Int, Int.gcd a b ≠ 0 →
    lcmUnchecked intOps (fun x y => if y = 0 then
      .error (.jl (.divideError)) else .ok (x.tdiv y)) a b =
      .ok (a * b.tdiv (Int.gcd a b))

theorem lcmUncheckedMultiple_proven : LcmUncheckedMultiple := by
  intro a b hne
  unfold lcmUnchecked intOps
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Int.gcd]
  have hne' : (Int.ofNat (Nat.gcd a.natAbs b.natAbs) : Int) ≠ 0 := by
    simpa [Int.gcd] using hne
  simp only [hne', ↓reduceIte]
  rfl


open JuliaLean JuliaLean.Promotion JuliaLean.base.twiceprecision JuliaLean.base.range
open JuliaLean.Reasonable (ReasonableInt ReasonableJInt ReasonableFl)

private def reasonableSmallIntSumRange :
    StepRangeLen (JInt .i8) (JInt .i8) (JInt .i8) (JInt .i64) :=
  ⟨JuliaLean.base.int.lit .i8 1, JuliaLean.base.int.lit .i8 1,
   JuliaLean.base.int.lit .i64 16, JuliaLean.base.int.lit .i64 1⟩

private theorem reasonableSmallIntSumRange_values (k : Nat) :
    intRangeElemVal reasonableSmallIntSumRange k = (k : Int) + 1 := by
  have href : reasonableSmallIntSumRange.ref.val = 1 := by decide
  have hoff : reasonableSmallIntSumRange.offset.val = 1 := by decide
  have hstep : reasonableSmallIntSumRange.step.val = 1 := by decide
  unfold intRangeElemVal
  rw [href, hoff, hstep]
  omega

private theorem reasonableSmallIntSumRange_length :
    reasonableSmallIntSumRange.len.val.toNat = 16 := by decide

private theorem reasonableSmallIntSumRange_fits :
    intRangeElemsFit reasonableSmallIntSumRange := by
  intro k hk
  rw [reasonableSmallIntSumRange_length] at hk
  rw [reasonableSmallIntSumRange_values]
  change -128 ≤ (k : Int) + 1 ∧ (k : Int) + 1 ≤ 127
  omega

private theorem reasonableSmallIntSumRange_elements :
    ∀ k : Nat, k < reasonableSmallIntSumRange.len.val.toNat →
      ReasonableInt (intRangeElemVal reasonableSmallIntSumRange k) := by
  intro k hk
  rw [reasonableSmallIntSumRange_length] at hk
  rw [reasonableSmallIntSumRange_values]
  have hv : (k : Int) + 1 = ((k + 1 : Nat) : Int) := by omega
  rw [hv]
  change k + 1 ≤ 2147483648
  omega

private theorem reasonableSmallIntSumRange_sum :
    intRangeElemSum reasonableSmallIntSumRange = 136 := by decide

private theorem reasonableSmallIntSumRange_failure :
    isOk (sumStepRangeLenInt .i8 reasonableSmallIntSumRange) = false := by decide

private def reasonableFiniteSumRange : SRLF64 :=
  ⟨⟨Fl.ofBits 0, Fl.ofBits 0⟩,
   ⟨Fl.ofBits 0x4340000000000000, Fl.ofBits 0xc33fffffffffffff⟩,
   JuliaLean.base.int.lit .i64 3, JuliaLean.base.int.lit .i64 1⟩

private theorem reasonableFiniteSumRange_constructed :
    srlNewF64 reasonableFiniteSumRange.ref reasonableFiniteSumRange.step
      (JuliaLean.base.int.lit .i64 3) (JuliaLean.base.int.lit .i64 1) =
        .ok reasonableFiniteSumRange := by decide

private theorem reasonableFiniteSumRange_fraction :
    fractionEq (exactTpFraction reasonableFiniteSumRange.ref) (0, 1) := by decide

private theorem reasonableFiniteSumRange_step :
    fractionEq (exactTpFraction reasonableFiniteSumRange.step) (1, 1) := by decide

private theorem reasonableFiniteSumRange_elements :
    srlGetF64 reasonableFiniteSumRange (JuliaLean.base.int.lit .i64 1) =
        .ok (Fl.ofBits 0) ∧
      srlGetF64 reasonableFiniteSumRange (JuliaLean.base.int.lit .i64 2) =
        .ok (Fl.ofBits 0x3ff0000000000000) ∧
      srlGetF64 reasonableFiniteSumRange (JuliaLean.base.int.lit .i64 3) =
        .ok (Fl.ofBits 0x4000000000000000) := by decide

private theorem reasonableFiniteSumRange_value :
    sumStepRangeLenTwiceF64 reasonableFiniteSumRange = Fl.ofBits 0x4010000000000000 := by
  decide

private theorem reasonableFiniteSumRange_failure :
    JuliaLean.base.float.eq_IEEEFloat (sumStepRangeLenTwiceF64 reasonableFiniteSumRange)
      (decF64 3 1) = false := by
  rw [reasonableFiniteSumRange_value]
  decide

-- Every check below is a fixed-size scalar computation. No range is traversed.
-- The high step is a power of two, and the reference is a central element.
private def reasonableCenteredSumRange : SRLF64 :=
  ⟨⟨Fl.ofBits 0xc190000004000000, Fl.ofBits 0⟩,
   ⟨Fl.ofBits 0x41a0000000000000, Fl.ofBits 0x4000000000000000⟩,
   JuliaLean.base.int.lit .i64 268435458,
   JuliaLean.base.int.lit .i64 134217729⟩

private theorem reasonableCenteredSumRange_constructed :
    srlNewF64 reasonableCenteredSumRange.ref reasonableCenteredSumRange.step
      (JuliaLean.base.int.lit .i64 268435458)
      (JuliaLean.base.int.lit .i64 134217729) = .ok reasonableCenteredSumRange := by
  decide

private theorem reasonableCenteredSumRange_step_constructor :
    twiceprecisionIEEE bitOps64 f64Arithmetic (decF64 134217730 1)
      (JuliaLean.base.int.lit .i64 27) = reasonableCenteredSumRange.step := by
  decide

private theorem reasonableCenteredSumRange_central_values :
    srlGetF64 reasonableCenteredSumRange (JuliaLean.base.int.lit .i64 134217729) =
      .ok (Fl.ofBits 0xc190000004000000) ∧
    srlGetF64 reasonableCenteredSumRange (JuliaLean.base.int.lit .i64 134217730) =
      .ok (Fl.ofBits 0x4190000004000000) := by
  decide

private theorem reasonableCenteredSumRange_fraction :
    fractionEq (exactTpFraction reasonableCenteredSumRange.ref) (-67108865, 1) := by
  decide

private theorem reasonableCenteredSumRange_step :
    fractionEq (exactTpFraction reasonableCenteredSumRange.step) (134217730, 1) := by
  decide

private theorem reasonableCenteredSumRange_positive :
    tpProd2F64 reasonableCenteredSumRange.step
      (JuliaLean.base.int.lit .i64 134217729)
      (JuliaLean.base.int.lit .i64 67108865) =
        ⟨Fl.ofBits 0x44f000000a000002, Fl.ofBits 0⟩ := by
  decide

private theorem reasonableCenteredSumRange_negative :
    tpProd2F64 reasonableCenteredSumRange.step
      (JuliaLean.base.int.lit .i64 134217729)
      (JuliaLean.base.int.lit .i64 67108864) =
        ⟨Fl.ofBits 0x44f0000006000000, Fl.ofBits 0x41a0000000000000⟩ := by
  decide

private theorem reasonableCenteredSumRange_reference :
    mulTpIntegerF64 reasonableCenteredSumRange.ref reasonableCenteredSumRange.len =
      ⟨Fl.ofBits 0xc350000006000000, Fl.ofBits 0xc000000000000000⟩ := by
  decide

private theorem reasonableCenteredSumRange_value :
    sumStepRangeLenTwiceF64 reasonableCenteredSumRange = Fl.ofBits 0xc000000000000000 := by
  unfold sumStepRangeLenTwiceF64 sumStepRangeLenTwice
  simp only [length_StepRangeLen]
  change
    (let tp := tpProd2F64 reasonableCenteredSumRange.step
       (JuliaLean.base.int.lit .i64 134217729) (JuliaLean.base.int.lit .i64 67108865)
     let tn := tpProd2F64 reasonableCenteredSumRange.step
       (JuliaLean.base.int.lit .i64 134217729) (JuliaLean.base.int.lit .i64 67108864)
     let (sHi, sLo) := add12Same f64Arithmetic JuliaLean.base.int.ifelse tp.hi
       (f64Arithmetic.neg tn.hi)
     let sLo := f64Arithmetic.add sLo (f64Arithmetic.sub tp.lo tn.lo)
     let ref := mulTpIntegerF64 reasonableCenteredSumRange.ref reasonableCenteredSumRange.len
     let (smHi, smLo) := add12Same f64Arithmetic JuliaLean.base.int.ifelse sHi ref.hi
     (add12Same f64Arithmetic JuliaLean.base.int.ifelse smHi
       (f64Arithmetic.add (f64Arithmetic.add smLo sLo) ref.lo)).1) =
      Fl.ofBits 0xc000000000000000
  rw [reasonableCenteredSumRange_positive, reasonableCenteredSumRange_negative,
    reasonableCenteredSumRange_reference]
  decide

private theorem reasonableCenteredSumRange_failure :
    JuliaLean.base.float.eq_IEEEFloat (sumStepRangeLenTwiceF64 reasonableCenteredSumRange)
      (decF64 0 1) = false := by
  rw [reasonableCenteredSumRange_value]
  decide



open JuliaLean JuliaLean.Promotion JuliaLean.base.twiceprecision JuliaLean.base.range
open JuliaLean.Reasonable (ReasonableInt ReasonableJInt ReasonableFl)

def SplitprecExactReasonable : Prop :=
  ∀ i : JInt .i64, ReasonableJInt i →
    exactSplit i (splitprecF64 i) ∧
    ∃ tp, tpFromIntegerF64 i = .ok tp ∧ exactSplit i (.ok (tp.hi, tp.lo))

theorem SplitprecExactReasonable_weaken : SplitprecExact → SplitprecExactReasonable := by
  intro h i _
  apply h i

def LinspaceFloatSucceedsReasonable : Prop :=
  ∀ (a b : F64) (len : JInt .i64),
    ReasonableFl a → ReasonableFl b → ReasonableJInt len →
    JuliaLean.base.float.isfinite_IEEEFloat a = true →
    JuliaLean.base.float.isfinite_IEEEFloat b = true →
    2 ≤ len.val →
    isOk (rangeStartStopLengthF64 a b len) = true ∧
    isOk (linspaceFloatF64 a b len) = true

theorem LinspaceFloatSucceedsReasonable_weaken :
    LinspaceFloatSucceeds → LinspaceFloatSucceedsReasonable := by
  intro h a b len _ _ _
  apply h a b len

def LinspaceFloatEndpointsReasonable : Prop :=
  ∀ (a b : F64) (len : JInt .i64) (r : SRLF64),
    ReasonableFl a → ReasonableFl b → ReasonableJInt len →
    JuliaLean.base.float.isfinite_IEEEFloat a = true →
    JuliaLean.base.float.isfinite_IEEEFloat b = true →
    2 ≤ len.val →
    (rangeStartStopLengthF64 a b len = .ok r ∨ linspaceFloatF64 a b len = .ok r) →
    ∃ fst lst, srlFirstF64 r = .ok fst ∧ srlLastF64 r = .ok lst ∧
      JuliaLean.base.float.eq_IEEEFloat fst a = true ∧
      JuliaLean.base.float.eq_IEEEFloat lst b = true

theorem LinspaceFloatEndpointsReasonable_weaken :
    LinspaceFloatEndpoints → LinspaceFloatEndpointsReasonable := by
  intro h a b len r _ _ _
  apply h a b len r

def ColonFirstReasonable : Prop :=
  ∀ (a s b : F64) (r : SRLF64),
    ReasonableFl a → ReasonableFl s → ReasonableFl b →
    JuliaLean.base.float.isfinite_IEEEFloat a = true →
    JuliaLean.base.float.isfinite_IEEEFloat b = true →
    JuliaLean.base.float.isnan_IEEEFloat s = false →
    JuliaLean.base.float.iszero_float s = false →
    colonF64 a s b = .ok r →
    1 ≤ r.len.val →
    ∃ fst, srlFirstF64 r = .ok fst ∧ JuliaLean.base.float.eq_IEEEFloat fst a = true

theorem ColonFirstReasonable_weaken : ColonFirst → ColonFirstReasonable := by
  intro h a s b r _ _ _
  apply h a s b r

def ColonDecimalReasonable : Prop :=
  ∀ (a s b : Int) (places : Nat),
    ReasonableInt a → ReasonableInt s → ReasonableInt b →
    ReasonableInt (places : Int) →
    places ≤ 3 → 0 < s → a ≤ b → -(10^9) ≤ a → b ≤ 10^9 → s ≤ 10^9 →
    let scale := 10 ^ places
    let start := decF64 a scale
    let step := decF64 s scale
    let stop := decF64 b scale
    ∀ r, colonF64 start step stop = .ok r →
      r.len.val = (b - a) / s + 1 ∧
      ∀ k : Nat, ReasonableInt (k : Int) → (k : Int) < r.len.val →
        srlGetF64 r (JuliaLean.base.int.lit .i64 (k + 1)) = .ok (decF64 (a + k * s) scale)

theorem ColonDecimalReasonable_weaken : ColonDecimal → ColonDecimalReasonable := by
  intro h a s b places _ _ _ _ hp hs hab ha hb hsb
  dsimp only
  intro r hr
  apply And.intro
  · apply (h a s b places hp hs hab ha hb hsb r hr).1
  · intro k _ hk
    apply (h a s b places hp hs hab ha hb hsb r hr).2 k hk

def ColonStopBoundReasonable : Prop :=
  ∀ (a s b : F64) (r : SRLF64),
    ReasonableFl a → ReasonableFl s → ReasonableFl b →
    JuliaLean.base.float.isfinite_IEEEFloat a = true →
    JuliaLean.base.float.isfinite_IEEEFloat s = true →
    JuliaLean.base.float.isfinite_IEEEFloat b = true →
    JuliaLean.base.float.lt_IEEEFloat (JuliaLean.base.float.zero_float .f64) s = true →
    colonF64 a s b = .ok r →
    1 ≤ r.len.val →
    ∃ lst, srlLastF64 r = .ok lst ∧ JuliaLean.base.float.le_IEEEFloat lst b = true

theorem ColonStopBoundReasonable_weaken : ColonStopBound → ColonStopBoundReasonable := by
  intro h a s b r _ _ _
  apply h a s b r

def StartStepNoNaNReasonable : Prop :=
  ∀ (a s : F64) (len i : JInt .i64) (r : SRLF64),
    ReasonableFl a → ReasonableFl s → ReasonableJInt len → ReasonableJInt i →
    JuliaLean.base.float.isfinite_IEEEFloat a = true →
    JuliaLean.base.float.isfinite_IEEEFloat s = true →
    rangeStartStepLengthF64 a s len = .ok r →
    1 ≤ i.val → i.val ≤ r.len.val →
    ∃ x, unsafeGetindexF64 r i = .ok x ∧ JuliaLean.base.float.isnan_IEEEFloat x = false

theorem StartStepNoNaNReasonable_weaken : StartStepNoNaN → StartStepNoNaNReasonable := by
  intro h a s len i r _ _ _ _
  apply h a s len i r

def ColonFirstIdenticalReasonable : Prop :=
  ∀ (a s b : F64) (r : SRLF64),
    ReasonableFl a → ReasonableFl s → ReasonableFl b →
    JuliaLean.base.float.isfinite_IEEEFloat a = true →
    JuliaLean.base.float.isfinite_IEEEFloat s = true →
    JuliaLean.base.float.isfinite_IEEEFloat b = true →
    JuliaLean.base.float.iszero_float s = false →
    colonF64 a s b = .ok r →
    1 ≤ r.len.val →
    ∃ fst, srlFirstF64 r = .ok fst ∧ JuliaLean.base.float.isequal_IEEEFloat fst a = true

theorem ColonFirstIdenticalReasonable_weaken :
    ColonFirstIdentical → ColonFirstIdenticalReasonable := by
  intro h a s b r _ _ _
  apply h a s b r

def ColonNonfiniteReasonable : Prop :=
  ∀ (a s b : F64),
    ReasonableFl a → ReasonableFl s → ReasonableFl b →
    JuliaLean.base.float.isfinite_IEEEFloat s = true →
    JuliaLean.base.float.iszero_float s = false →
    (JuliaLean.base.float.isfinite_IEEEFloat a = false ∨
     JuliaLean.base.float.isfinite_IEEEFloat b = false) →
    ∃ msg, colonF64 a s b = .error (.jl (.argumentError msg))

theorem ColonNonfiniteReasonable_weaken : ColonNonfinite → ColonNonfiniteReasonable := by
  intro h a s b _ _ _
  apply h a s b

def SrlSumMatchesReasonable : Prop :=
  ∀ (t : IntTy) (r : StepRangeLen (JInt t) (JInt t) (JInt t) (JInt .i64)),
    ReasonableJInt r.ref → ReasonableJInt r.step →
    ReasonableJInt r.len → ReasonableJInt r.offset →
    (∀ k : Nat, k < r.len.val.toNat → ReasonableInt (intRangeElemVal r k)) →
    0 ≤ r.len.val → 1 ≤ r.offset.val → r.offset.val ≤ max 1 r.len.val →
    intRangeElemsFit r →
    -(2^62) ≤ intRangeElemSum r → intRangeElemSum r ≤ 2^62 →
    ∃ out, sumStepRangeLenInt t r = .ok out ∧ out.val = intRangeElemSum r

theorem SrlSumMatchesReasonable_weaken : SrlSumMatches → SrlSumMatchesReasonable := by
  intro h t r _ _ _ _ _
  apply h t r

def LinspaceIntSucceedsReasonable : Prop :=
  ∀ (a b len : JInt .i64),
    ReasonableJInt a → ReasonableJInt b → ReasonableJInt len →
    a.val ≠ b.val → 2 ≤ len.val →
    isOk (linspaceIntegerTypeF64 a b len) = true

theorem LinspaceIntSucceedsReasonable_weaken :
    LinspaceIntSucceeds → LinspaceIntSucceedsReasonable := by
  intro h a b len _ _ _
  apply h a b len

def LinspaceIntPositiveReasonable : Prop :=
  ∀ (a b : JInt .i128) (len : JInt .i64) (r : SRLF64),
    ReasonableJInt a → ReasonableJInt b → ReasonableJInt len →
    0 < a.val → a.val ≤ b.val → 2 ≤ len.val →
    linspaceRational128F64 a b (JuliaLean.base.int.lit .i128 1) len = .ok r →
    ∃ fst, srlFirstF64 r = .ok fst ∧
      JuliaLean.base.float.lt_IEEEFloat fst (JuliaLean.base.float.zero_float .f64) = false

theorem LinspaceIntPositiveReasonable_weaken :
    LinspaceIntPositive → LinspaceIntPositiveReasonable := by
  intro h a b len r _ _ _
  apply h a b len r

theorem LinspaceFloatSucceedsReasonable_refuted : ¬ LinspaceFloatSucceedsReasonable := by
  intro h
  exact absurd (h (decF64 (10^15)) (decF64 (10^15 + 1))
    (JuliaLean.base.int.lit .i64 10000)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).1 (by decide)

theorem LinspaceFloatEndpointsReasonable_refuted : ¬ LinspaceFloatEndpointsReasonable := by
  intro h
  have hbad : (match linspaceFloatF64 (JuliaLean.base.float.one_float .f64)
      (decF64 1 (10^14)) (JuliaLean.base.int.lit .i64 24) with
    | .ok r => match srlLastF64 r with
      | .ok lst => !JuliaLean.base.float.eq_IEEEFloat lst (decF64 1 (10^14))
      | .error _ => false
    | .error _ => false) = true := by decide
  revert hbad
  cases hr : linspaceFloatF64 (JuliaLean.base.float.one_float .f64)
      (decF64 1 (10^14)) (JuliaLean.base.int.lit .i64 24) with
  | error _ => simp
  | ok r =>
    intro hbad
    obtain ⟨fst, lst, _, hlst, _, heq⟩ := h (JuliaLean.base.float.one_float .f64)
      (decF64 1 (10^14)) (JuliaLean.base.int.lit .i64 24) r
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr hr)
    simp [hlst, heq] at hbad

theorem ColonFirstReasonable_refuted : ¬ ColonFirstReasonable := by
  intro h
  have hbad : (match colonF64 (JuliaLean.base.float.zero_float .f64)
      (JuliaLean.base.float.inf_float .f64) (JuliaLean.base.float.one_float .f64) with
    | .ok r => decide (1 ≤ r.len.val) && (match srlFirstF64 r with
      | .ok fst => !JuliaLean.base.float.eq_IEEEFloat fst (JuliaLean.base.float.zero_float .f64)
      | .error _ => true)
    | .error _ => false) = true := by decide
  revert hbad
  cases hr : colonF64 (JuliaLean.base.float.zero_float .f64)
      (JuliaLean.base.float.inf_float .f64) (JuliaLean.base.float.one_float .f64) with
  | error _ => simp
  | ok r =>
    intro hbad
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad
    obtain ⟨fst, hfst, heq⟩ := h (JuliaLean.base.float.zero_float .f64)
      (JuliaLean.base.float.inf_float .f64) (JuliaLean.base.float.one_float .f64) r
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hr hbad.1
    have h2 := hbad.2
    simp [hfst, heq] at h2

theorem ColonDecimalReasonable_refuted : ¬ ColonDecimalReasonable := by
  intro h
  have hc : colonF64 (decF64 0 (10^1)) (decF64 1 (10^1)) (decF64 167772170 (10^1)) =
      .ok decimalThresholdRange := by decide
  have hh := (h 0 1 167772170 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    decimalThresholdRange hc).2 3 (by decide) (by decide)
  revert hh
  decide

theorem ColonStopBoundReasonable_refuted : ¬ ColonStopBoundReasonable := by
  intro h
  have hbad : (match colonF64 (decF64 1131 10000) (decF64 252 10000) (decF64 (10^15) 1) with
    | .ok r => decide (1 ≤ r.len.val) && (match srlLastF64 r with
      | .ok lst => !JuliaLean.base.float.le_IEEEFloat lst (decF64 (10^15) 1)
      | .error _ => true)
    | .error _ => false) = true := by decide
  revert hbad
  cases hr : colonF64 (decF64 1131 10000) (decF64 252 10000) (decF64 (10^15) 1) with
  | error _ => simp
  | ok r =>
    intro hbad
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad
    obtain ⟨lst, hlst, hle⟩ := h (decF64 1131 10000) (decF64 252 10000) (decF64 (10^15) 1) r
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hr hbad.1
    have h2 := hbad.2
    rw [hlst] at h2
    dsimp only at h2
    rw [hle] at h2
    cases h2

theorem ColonFirstIdenticalReasonable_refuted : ¬ ColonFirstIdenticalReasonable := by
  intro h
  have hbad : (match colonF64 (Fl.zero true) (JuliaLean.base.float.one_float .f64) (decF64 2 1) with
    | .ok r => decide (1 ≤ r.len.val) && (match srlFirstF64 r with
      | .ok fst => !JuliaLean.base.float.isequal_IEEEFloat fst (Fl.zero true)
      | .error _ => true)
    | .error _ => false) = true := by decide
  revert hbad
  cases hr : colonF64 (Fl.zero true) (JuliaLean.base.float.one_float .f64) (decF64 2 1) with
  | error _ => simp
  | ok r =>
    intro hbad
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad
    obtain ⟨fst, hfst, heq⟩ := h (Fl.zero true) (JuliaLean.base.float.one_float .f64) (decF64 2 1) r
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hr hbad.1
    have h2 := hbad.2
    simp [hfst, heq] at h2

theorem ColonNonfiniteReasonable_refuted : ¬ ColonNonfiniteReasonable := by
  intro h
  obtain ⟨msg, hmsg⟩ := h (JuliaLean.base.float.zero_float .f64)
    (JuliaLean.base.float.one_float .f64) (JuliaLean.base.float.inf_float .f64)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (Or.inr (by decide))
  have hc : colonF64 (JuliaLean.base.float.zero_float .f64)
    (JuliaLean.base.float.one_float .f64) (JuliaLean.base.float.inf_float .f64) =
    .error (.jl (.inexactError "Int64")) := by decide
  rw [hc] at hmsg
  cases hmsg

theorem SrlSumMatchesReasonable_refuted : ¬ SrlSumMatchesReasonable := by
  intro h
  obtain ⟨out, hout, _⟩ := h .i8 reasonableSmallIntSumRange
    (by decide) (by decide) (by decide) (by decide)
    reasonableSmallIntSumRange_elements
    (by decide) (by decide) (by decide) reasonableSmallIntSumRange_fits
    (by rw [reasonableSmallIntSumRange_sum]; decide)
    (by rw [reasonableSmallIntSumRange_sum]; decide)
  have hbad := reasonableSmallIntSumRange_failure
  rw [hout] at hbad
  cases hbad

theorem SrlTwiceSumMatchesReasonable_refuted : ¬ SrlTwiceSumMatchesReasonable := by
  intro h
  have claimed := h reasonableCenteredSumRange (-67108865) 134217730
    (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    reasonableCenteredSumRange_fraction reasonableCenteredSumRange_step
    (by decide) (by decide) (by decide)
    (by decide) (by decide)
  change JuliaLean.base.float.eq_IEEEFloat
    (sumStepRangeLenTwiceF64 reasonableCenteredSumRange) (decF64 0 1) = true at claimed
  rw [reasonableCenteredSumRange_failure] at claimed
  cases claimed

section ReasonableProven

open JuliaLean.Proofs.RemainingGaps

private def f64AbsLe (x : F64) (B : Nat) : Prop :=
  x.isfinite = true ∧ x.toRat.1.natAbs ≤ B * x.toRat.2

private theorem f64AbsLe_mono {x : F64} {B₁ B₂ : Nat} (hle : B₁ ≤ B₂) (h : f64AbsLe x B₁) :
    f64AbsLe x B₂ :=
  ⟨h.1, Nat.le_trans h.2 (Nat.mul_le_mul_right _ hle)⟩

private theorem f64AbsLe_zero (s : Bool) : f64AbsLe (Fl.zero s : F64) 0 := by
  refine ⟨DivisionZero.zero_finite .f64 s, ?_⟩
  rw [DivisionZero.zero_rat_numerator .f64 s]
  simp

private theorem f64AbsLe_zero_float : f64AbsLe (JuliaLean.base.float.zero_float .f64) 0 :=
  f64AbsLe_zero false

private theorem f64AbsLe_one_float : f64AbsLe (JuliaLean.base.float.one_float .f64) 1 := by
  refine ⟨by decide, by decide⟩

private theorem f64AbsLe_reasonable (x : F64) (hr : ReasonableFl x) (hf : x.isfinite = true) :
    f64AbsLe x (2 ^ 511) := by
  refine ⟨hf, ?_⟩
  cases hz : x.iszero with
  | true =>
    rw [DivisionZero.numerator_of_iszero .f64 x hz]
    simp
  | false =>
    have hlog := (reasonableLog2RatParts x hr hf hz).2
    have hparts := RoundTrip.dyadicPair_parts x.signbit
      (RoundTrip.decodedSignificand x) (RoundTrip.decodedScale x)
    change (DecodedPacking.dyadicPair x.signbit (RoundTrip.decodedSignificand x)
        (RoundTrip.decodedScale x)).1.natAbs =
        RoundTrip.decodedSignificand x * 2 ^ (RoundTrip.decodedScale x).toNat ∧
      (DecodedPacking.dyadicPair x.signbit (RoundTrip.decodedSignificand x)
        (RoundTrip.decodedScale x)).2 = 2 ^ (-(RoundTrip.decodedScale x)).toNat at hparts
    rw [← RoundTrip.toRat_dyadic x hf] at hparts
    have ho : x.isfinite = false ∨ x.iszero = true ∨ Reasonable.ReasonableExp x.expField 1023 := hr
    have hexp := (ho.resolve_left (by simp [hf])).resolve_left (by simp [hz])
    change 2 * ((x.expField : Int) - 1023).natAbs + 2 ≤ 1023 at hexp
    have he0 : x.expField ≠ 0 := by omega
    have hsc : RoundTrip.decodedScale x = (x.expField : Int) - 1023 - 52 := by
      simp [RoundTrip.decodedScale, he0]
    have hms : RoundTrip.decodedSignificand x < 2 ^ 53 := (RoundTrip.decodedSignificand_bounds x).1
    have hkt : (RoundTrip.decodedScale x).toNat ≤ 458 := by omega
    have hpow : 2 ^ (RoundTrip.decodedScale x).toNat ≤ 2 ^ 458 :=
      Nat.pow_le_pow_right (by decide) hkt
    rw [hparts.1, hparts.2]
    have hden : 1 ≤ 2 ^ (-(RoundTrip.decodedScale x)).toNat := Nat.two_pow_pos _
    have hprod : RoundTrip.decodedSignificand x * 2 ^ (RoundTrip.decodedScale x).toNat ≤ 2 ^ 511 := by
      have h1 : RoundTrip.decodedSignificand x * 2 ^ (RoundTrip.decodedScale x).toNat ≤ 2 ^ 53 * 2 ^ 458 :=
        Nat.mul_le_mul (Nat.le_of_lt hms) hpow
      simpa [← Nat.pow_add] using h1
    exact Nat.le_trans hprod (Nat.le_mul_of_pos_right _ hden)

private theorem ltSame_i64 (x y : JInt .i64) :
    JuliaLean.base.int.ltSame x y = decide (x.val < y.val) := by
  change JuliaLean.base.int.slt_int x y = decide (x.val < y.val)
  exact JuliaLean.Proofs.base.float.slt_int_eq (t := .i64) rfl x y

private theorem leSame_i64 (x y : JInt .i64) :
    JuliaLean.base.int.leSame x y = decide (x.val ≤ y.val) := by
  change JuliaLean.base.int.sle_int x y = decide (x.val ≤ y.val)
  exact JuliaLean.Proofs.base.float.sle_int_eq (t := .i64) rfl x y

private theorem lt_BitSigned_i64 (x y : JInt .i64) :
    JuliaLean.base.int.lt_BitSigned x y = decide (x.val < y.val) :=
  ltSame_i64 x y

private theorem le_BitSigned_i64 (x y : JInt .i64) :
    JuliaLean.base.int.le_BitSigned x y = decide (x.val ≤ y.val) :=
  leSame_i64 x y

private theorem eqSame_eq {t : IntTy} (x y : JInt t) :
    JuliaLean.base.int.eqSame x y = decide (x.val = y.val) := by
  unfold JuliaLean.base.int.eqSame JuliaLean.base.int.eq_int JuliaLean.C.jlEqInt
  by_cases h : x.val = y.val
  · simp [show x = y from Subtype.ext h, h]
  · have hne : JuliaLean.C.fromJInt x ≠ JuliaLean.C.fromJInt y := by
      intro hb; apply h
      have h1 := congrArg (fun b => (JuliaLean.C.toJInt t b).val) hb
      simp only [JuliaLean.C.fromJInt] at h1
      rw [toJInt_ofInt_val, toJInt_ofInt_val, wrapInt_of_inRange t x.val x.property,
        wrapInt_of_inRange t y.val y.property] at h1
      exact h1
    simp [h, hne]

private theorem abs_i64_val (x : JInt .i64) (hx : x.val.natAbs ≤ 2 ^ 49) :
    (JuliaLean.base.int.abs x).val = (x.val.natAbs : Int) := by
  have hxprop := x.property
  simp only [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, ↓reduceIte] at hxprop
  unfold JuliaLean.base.int.abs JuliaLean.base.int.abs_Signed
    JuliaLean.base.int.Generic.abs_Signed JuliaLean.base.int.flipsign_same
    JuliaLean.base.int.flipsign_int JuliaLean.C.jlFlipsignInt
  simp only [IntTy.signed, ↓reduceIte]
  have hxi : (JuliaLean.C.fromJInt x).toInt = x.val := by
    simp only [JuliaLean.C.fromJInt, IntTy.bits, BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [hxi]
  by_cases hneg : x.val < 0
  · simp only [hneg, ↓reduceIte]
    have hbv : -(JuliaLean.C.fromJInt x) = BitVec.ofInt IntTy.i64.bits (-x.val) := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_neg, hxi, show IntTy.i64.bits = 64 from rfl, BitVec.toInt_ofInt]
    rw [hbv, toJInt_ofInt_val .i64,
      wrapInt_of_inRange .i64 (-x.val) (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)]
    omega
  · simp only [hneg, ↓reduceIte]
    rw [show JuliaLean.C.fromJInt x = BitVec.ofInt IntTy.i64.bits x.val from rfl,
      toJInt_ofInt_val .i64, wrapInt_of_inRange .i64 x.val x.property]
    omega

private theorem abs_IEEEFloat_eq (x : F64) :
    JuliaLean.base.float.abs_IEEEFloat x = Fl.ofBits (x.toBits % 2 ^ 63) := by
  have h1 : (JuliaLean.base.float.FTy.f64.fmt == JuliaLean.C.bfloat) = false := rfl
  unfold JuliaLean.base.float.abs_IEEEFloat JuliaLean.base.float.abs_float
    JuliaLean.C.jlAbsFloat JuliaLean.C.unaryFloat JuliaLean.C.finishFloat
  rw [h1, Bool.false_and]
  rfl

private theorem abs_IEEEFloat_magnitude (x : F64) :
    (JuliaLean.base.float.abs_IEEEFloat x).magnitude = x.magnitude := by
  rw [abs_IEEEFloat_eq]
  unfold Fl.magnitude Fl.toBits Fl.ofBits
  have hlt : x.bits.val < 2 ^ 64 := x.bits.isLt
  change (x.bits.val % 2 ^ 63 % 2 ^ 64) % 2 ^ 63 = x.bits.val % 2 ^ 63
  omega

private theorem abs_IEEEFloat_isfinite (x : F64) (hf : x.isfinite = true) :
    (JuliaLean.base.float.abs_IEEEFloat x).isfinite = true := by
  rw [abs_IEEEFloat_eq]
  unfold Fl.isfinite Fl.expField Fl.toBits at hf ⊢
  unfold Fl.ofBits
  have hlt : x.bits.val < 2 ^ 64 := x.bits.isLt
  change ((x.bits.val % 2 ^ 63 % 2 ^ 64) / 2 ^ 52 % 2 ^ 11 != 2047) = true
  change (x.bits.val / 2 ^ 52 % 2 ^ 11 != 2047) = true at hf
  have hdiv : (x.bits.val % 2 ^ 63 % 2 ^ 64) / 2 ^ 52 % 2 ^ 11 = x.bits.val / 2 ^ 52 % 2 ^ 11 := by omega
  rw [hdiv]
  exact hf

private theorem neg_signbit_f64 (x : F64) : x.neg.signbit = !x.signbit := by
  have hlt : x.bits.val < 2 ^ 64 := x.bits.isLt
  by_cases hs : x.bits.val ≥ 2 ^ 63
  · have hsb : x.signbit = true := by
      unfold Fl.signbit Fl.toBits; change decide (x.bits.val ≥ 2 ^ 63) = true; exact decide_eq_true hs
    rw [hsb, Bool.not_true]
    unfold Fl.neg Fl.signbit Fl.ofBits Fl.toBits
    change decide ((if decide (x.bits.val ≥ 2 ^ 63) then
      ({ bits := ⟨(x.bits.val - 2 ^ 63) % 2 ^ 64, Nat.mod_lt _ (by decide)⟩ } : F64) else
      ({ bits := ⟨(x.bits.val + 2 ^ 63) % 2 ^ 64, Nat.mod_lt _ (by decide)⟩ } : F64)).bits.val ≥ 2 ^ 63) = false
    simp only [hs, decide_true, ↓reduceIte]
    exact decide_eq_false (by omega)
  · have hsb : x.signbit = false := by
      unfold Fl.signbit Fl.toBits; change decide (x.bits.val ≥ 2 ^ 63) = false; exact decide_eq_false hs
    rw [hsb, Bool.not_false]
    unfold Fl.neg Fl.signbit Fl.ofBits Fl.toBits
    change decide ((if decide (x.bits.val ≥ 2 ^ 63) then
      ({ bits := ⟨(x.bits.val - 2 ^ 63) % 2 ^ 64, Nat.mod_lt _ (by decide)⟩ } : F64) else
      ({ bits := ⟨(x.bits.val + 2 ^ 63) % 2 ^ 64, Nat.mod_lt _ (by decide)⟩ } : F64)).bits.val ≥ 2 ^ 63) = true
    simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact decide_eq_true (by omega)

private theorem neg_toRat_f64 (x : F64) (hx : x.isfinite = true) :
    x.neg.isfinite = true ∧ x.neg.toRat = (-x.toRat.1, x.toRat.2) ∧ x.neg.signbit = !x.signbit := by
  have hnf : x.neg.isfinite = true := by rw [DivisionZero.neg_finite .f64 x, hx]
  have hsb : x.neg.signbit = !x.signbit := neg_signbit_f64 x
  have hfields := DivisionZero.neg_fields .f64 x
  have hsig : RoundTrip.decodedSignificand x.neg = RoundTrip.decodedSignificand x := by
    unfold RoundTrip.decodedSignificand; rw [hfields.1, hfields.2.1]
  have hsc : RoundTrip.decodedScale x.neg = RoundTrip.decodedScale x := by
    unfold RoundTrip.decodedScale; rw [hfields.1]
  have hrat : x.neg.toRat = (-x.toRat.1, x.toRat.2) := by
    rw [RoundTrip.toRat_dyadic x.neg hnf, RoundTrip.toRat_dyadic x hx, hsb, hsig, hsc]
    unfold DecodedPacking.dyadicPair DecodedPacking.signedMantissa
    cases x.signbit <;> split <;> simp [Int.neg_mul]
  exact ⟨hnf, hrat, hsb⟩

private theorem sub_IEEEFloat_eq_add_neg (x y : F64) (hx : x.isfinite = true) (hy : y.isfinite = true) :
    JuliaLean.base.float.sub_IEEEFloat x y =
      JuliaLean.base.float.add_IEEEFloat x (JuliaLean.base.float.neg_IEEEFloat y) := by
  rw [DivisionZero.neg_source .f64 y hy]
  simp only [JuliaLean.base.float.sub_IEEEFloat, JuliaLean.base.float.sub_float,
    JuliaLean.C.jlSubFloat, JuliaLean.C.floatSub, DivisionZero.finish_ieee,
    JuliaLean.base.float.add_IEEEFloat, JuliaLean.base.float.add_float,
    JuliaLean.C.jlAddFloat, DivisionZero.finite_not_nan x hx, DivisionZero.finite_not_nan y hy,
    Bool.false_eq_true, ↓reduceIte]

private theorem signedMantissa_natAbs_eq (s : Bool) (a : Nat) :
    (DecodedPacking.signedMantissa s a).natAbs = a := by
  cases s <;> simp [DecodedPacking.signedMantissa]

private theorem finite_toRat_sign (x : F64) (hf : x.isfinite = true) :
    (x.signbit = false → 0 ≤ x.toRat.1) ∧ (x.signbit = true → x.toRat.1 ≤ 0) := by
  rw [RoundTrip.toRat_dyadic x hf]
  unfold DecodedPacking.dyadicPair DecodedPacking.signedMantissa
  have hmul : 0 ≤ (RoundTrip.decodedSignificand x : Int) * ((2 ^ (RoundTrip.decodedScale x).toNat : Nat) : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hneg : -(RoundTrip.decodedSignificand x : Int) * ((2 ^ (RoundTrip.decodedScale x).toNat : Nat) : Int) ≤ 0 :=
    Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)
  constructor <;> intro hs <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] <;> split <;> omega

private theorem roundRat_f64AbsLe_mul_pow2 (n : Int) (d : Nat) (s : Bool) (c p : Nat)
    (hd : 0 < d) (hc : 1 ≤ c ∧ c ≤ 3) (hp : p ≤ 1020)
    (h : n.natAbs ≤ d * (c * 2 ^ p)) :
    f64AbsLe (Fl.roundRat n d s : F64) (c * 2 ^ p) := by
  have hd0 : d ≠ 0 := by omega
  by_cases hn : n = 0
  · subst n
    simpa only [Fl.roundRat, beq_iff_eq, hd0, ite_false, ite_true] using
      f64AbsLe_mono (Nat.zero_le _) (f64AbsLe_zero s)
  · have hna : 0 < n.natAbs := Int.natAbs_pos.mpr hn
    have hlt : n.natAbs < d * 2 ^ (p + 2) := by
      have h4 : c * 2 ^ p < 2 ^ (p + 2) := by
        calc c * 2 ^ p ≤ 3 * 2 ^ p := Nat.mul_le_mul_right _ hc.2
          _ < 4 * 2 ^ p := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos p)
          _ = 2 ^ (p + 2) := by rw [Nat.pow_succ, Nat.pow_succ]; omega
      exact Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_left h4 hd)
    have he_lt : Fl.floorLog2Rat n.natAbs d < (p : Int) + 2 := by
      have := RationalFinite.floorLog2Rat_lt_of_lt_pow n.natAbs d (p + 2) hna hd hlt
      omega
    have hfin : (Fl.roundRat n d s : F64).isfinite = true :=
      RationalRounding.roundRat_finite_of_exponent .f64 n d s hd
        (by change Fl.floorLog2Rat n.natAbs d + 1 < (1024 : Int); omega)
    refine ⟨hfin, ?_⟩
    let e := Fl.floorLog2Rat n.natAbs d
    have hover : ¬ e ≥ (JuliaLean.base.float.FTy.f64.fmt.emax : Int) - JuliaLean.base.float.FTy.f64.fmt.bias := by
      change ¬ e ≥ (2047 : Int) - 1023; omega
    by_cases hunder : e < -((JuliaLean.base.float.FTy.f64.fmt.bias : Int) + JuliaLean.base.float.FTy.f64.fmt.sb) - 1
    · have hrr : (Fl.roundRat n d s : F64) = Fl.zero (decide (n < 0)) := by
        simp only [Fl.roundRat, beq_iff_eq, hd0, hn, ite_false]
        rw [if_neg hover, if_pos hunder]
      rw [hrr, DivisionZero.zero_rat_numerator .f64 _]
      simp
    · let k := max (e - (double.sb : Int)) (1 - (double.bias : Int) - double.sb)
      let q := RationalError.roundedPayload n.natAbs d k
      have hrr : (Fl.roundRat n d s : F64) = Fl.packRounded (decide (n < 0)) q k := by
        simp only [Fl.roundRat, beq_iff_eq, hd0, hn, ite_false]
        rw [if_neg hover, if_neg hunder]
        rfl
      rw [hrr] at hfin ⊢
      have hklo : 1 - (double.bias : Int) - double.sb ≤ k := Int.le_max_right _ _
      have hkle : k ≤ (p : Int) := by
        change max (e - 52) (-1074) ≤ (p : Int)
        omega
      have hqbd : q ≤ 2 ^ (double.sb + 1) :=
        RationalScale.scaled_roundQuotient_bound n.natAbs d double.sb k hd
          (by have := Int.le_max_left (e - (double.sb : Int)) (1 - (double.bias : Int) - double.sb); omega)
      have hnorm : 2 ^ double.sb ≤ q ∨ k = 1 - (double.bias : Int) - double.sb :=
        RationalError.roundedPayload_normalized n.natAbs d double.sb
          (1 - (double.bias : Int) - double.sb) hna hd
      have hv := DecodedPacking.packRounded_value_of_finite (f := double)
        (decide (n < 0)) q k hqbd hklo hnorm hfin
      dsimp only at hv
      have hvabs := congrArg Int.natAbs hv
      simp only [Int.natAbs_mul, Int.natAbs_natCast, signedMantissa_natAbs_eq] at hvabs
      by_cases hk0 : 0 ≤ k
      · have hkn : k.toNat ≤ p := by omega
        have hkneg : (-k).toNat = 0 := by omega
        have hqeq : q = Fl.roundQuotient n.natAbs (d * 2 ^ k.toNat) := by
          simp only [q, RationalError.roundedPayload, hk0, ite_true]
        have hpow_split : c * 2 ^ p = 2 ^ k.toNat * (c * 2 ^ (p - k.toNat)) := by
          have : 2 ^ p = 2 ^ k.toNat * 2 ^ (p - k.toNat) := by
            rw [← Nat.pow_add, Nat.add_sub_of_le hkn]
          rw [this]; ac_rfl
        have hqle : q ≤ c * 2 ^ (p - k.toNat) := by
          rw [hqeq]
          apply RationalFinite.roundQuotient_le_of_le _ _ _ (Nat.mul_pos hd (Nat.two_pow_pos _))
          rw [hpow_split] at h
          simpa only [Nat.mul_assoc] using h
        have hqmul : q * 2 ^ k.toNat ≤ c * 2 ^ p := by
          rw [hpow_split, Nat.mul_comm (2 ^ k.toNat)]
          exact Nat.mul_le_mul_right _ hqle
        rw [hkneg, Nat.pow_zero, Nat.mul_one] at hvabs
        change (Fl.packRounded (f := double) (decide (n < 0)) q k).toRat.1.natAbs ≤
          c * 2 ^ p * (Fl.packRounded (f := double) (decide (n < 0)) q k).toRat.2
        rw [hvabs]
        exact Nat.mul_le_mul_right _ hqmul
      · have hkpos : k.toNat = 0 := by omega
        have hqeq : q = Fl.roundQuotient (n.natAbs * 2 ^ (-k).toNat) d := by
          simp only [q, RationalError.roundedPayload, hk0, ite_false]
        have hqle : q ≤ c * 2 ^ p * 2 ^ (-k).toNat := by
          rw [hqeq]
          apply RationalFinite.roundQuotient_le_of_le _ _ _ hd
          have hm := Nat.mul_le_mul_right (2 ^ (-k).toNat) h
          simpa only [Nat.mul_assoc] using hm
        rw [hkpos, Nat.pow_zero, Nat.mul_one] at hvabs
        apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (-k).toNat)
        change (Fl.packRounded (f := double) (decide (n < 0)) q k).toRat.1.natAbs * 2 ^ (-k).toNat ≤
          c * 2 ^ p * (Fl.packRounded (f := double) (decide (n < 0)) q k).toRat.2 * 2 ^ (-k).toNat
        rw [hvabs]
        have hm := Nat.mul_le_mul_right (Fl.packRounded (f := double) (decide (n < 0)) q k).toRat.2 hqle
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hm

private theorem roundRat_f64AbsLe_pow2 (n : Int) (d : Nat) (s : Bool) (p : Nat)
    (hd : 0 < d) (hp : p ≤ 1020) (h : n.natAbs ≤ d * 2 ^ p) :
    f64AbsLe (Fl.roundRat n d s : F64) (2 ^ p) := by
  simpa only [Nat.one_mul] using
    roundRat_f64AbsLe_mul_pow2 n d s 1 p hd ⟨by decide, by decide⟩ hp (by simpa only [Nat.one_mul] using h)

private theorem neg_f64AbsLe {x : F64} {B : Nat} (hx : f64AbsLe x B) :
    f64AbsLe (JuliaLean.base.float.neg_IEEEFloat x) B := by
  rw [DivisionZero.neg_source .f64 x hx.1]
  have hnr := neg_toRat_f64 x hx.1
  refine ⟨hnr.1, ?_⟩
  rw [hnr.2.1, Int.natAbs_neg]
  exact hx.2

private theorem add_f64AbsLe_mul_pow2 {x y : F64} {c₁ c₂ p : Nat}
    (hc : 1 ≤ c₁ + c₂ ∧ c₁ + c₂ ≤ 3) (hp : p ≤ 1020)
    (hx : f64AbsLe x (c₁ * 2 ^ p)) (hy : f64AbsLe y (c₂ * 2 ^ p)) :
    f64AbsLe (JuliaLean.base.float.add_IEEEFloat x y) ((c₁ + c₂) * 2 ^ p) := by
  have heq : JuliaLean.base.float.add_IEEEFloat x y =
      Fl.roundRat (x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int))
        (x.toRat.2 * y.toRat.2) (x.signbit && y.signbit) := by
    simp only [JuliaLean.base.float.add_IEEEFloat, JuliaLean.base.float.add_float,
      JuliaLean.C.jlAddFloat, DivisionZero.finish_ieee, JuliaLean.C.floatAdd,
      DivisionZero.finite_not_nan x hx.1, DivisionZero.finite_not_nan y hy.1,
      DivisionZero.finite_not_inf x hx.1, DivisionZero.finite_not_inf y hy.1,
      Bool.false_eq_true, ↓reduceIte]
  rw [heq]
  have hdx := toRat_den_pos x hx.1
  have hdy := toRat_den_pos y hy.1
  apply roundRat_f64AbsLe_mul_pow2 _ _ _ (c₁ + c₂) p (Nat.mul_pos hdx hdy) hc hp
  have ht := Int.natAbs_add_le (x.toRat.1 * (y.toRat.2 : Int)) (y.toRat.1 * (x.toRat.2 : Int))
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at ht
  have h1 : x.toRat.1.natAbs * y.toRat.2 ≤ c₁ * 2 ^ p * x.toRat.2 * y.toRat.2 :=
    Nat.mul_le_mul_right _ hx.2
  have h2 : y.toRat.1.natAbs * x.toRat.2 ≤ c₂ * 2 ^ p * y.toRat.2 * x.toRat.2 :=
    Nat.mul_le_mul_right _ hy.2
  have hsum : x.toRat.1.natAbs * y.toRat.2 + y.toRat.1.natAbs * x.toRat.2 ≤
      x.toRat.2 * y.toRat.2 * ((c₁ + c₂) * 2 ^ p) := by
    have hr : x.toRat.2 * y.toRat.2 * ((c₁ + c₂) * 2 ^ p) =
        c₁ * 2 ^ p * x.toRat.2 * y.toRat.2 + c₂ * 2 ^ p * y.toRat.2 * x.toRat.2 := by
      rw [Nat.add_mul, Nat.mul_add]
      have ha : x.toRat.2 * y.toRat.2 * (c₁ * 2 ^ p) = c₁ * 2 ^ p * x.toRat.2 * y.toRat.2 := by ac_rfl
      have hb : x.toRat.2 * y.toRat.2 * (c₂ * 2 ^ p) = c₂ * 2 ^ p * y.toRat.2 * x.toRat.2 := by ac_rfl
      rw [ha, hb]
    omega
  exact Nat.le_trans ht hsum

private theorem add_f64AbsLe_pow2 {x y : F64} {p : Nat} (hp : p ≤ 1019)
    (hx : f64AbsLe x (2 ^ p)) (hy : f64AbsLe y (2 ^ p)) :
    f64AbsLe (JuliaLean.base.float.add_IEEEFloat x y) (2 ^ (p + 1)) := by
  have h := add_f64AbsLe_mul_pow2 (c₁ := 1) (c₂ := 1) (p := p) ⟨by decide, by decide⟩ (by omega)
    (by simpa only [Nat.one_mul] using hx) (by simpa only [Nat.one_mul] using hy)
  simpa only [Nat.pow_succ, Nat.mul_comm] using h

private theorem sub_f64AbsLe_pow2 {x y : F64} {p : Nat} (hp : p ≤ 1019)
    (hx : f64AbsLe x (2 ^ p)) (hy : f64AbsLe y (2 ^ p)) :
    f64AbsLe (JuliaLean.base.float.sub_IEEEFloat x y) (2 ^ (p + 1)) := by
  rw [sub_IEEEFloat_eq_add_neg x y hx.1 hy.1]
  exact add_f64AbsLe_pow2 hp hx (neg_f64AbsLe hy)

private theorem mul_f64AbsLe_pow2 {x y : F64} {p q : Nat} (hpq : p + q ≤ 1020)
    (hx : f64AbsLe x (2 ^ p)) (hy : f64AbsLe y (2 ^ q)) :
    f64AbsLe (JuliaLean.base.float.mul_IEEEFloat x y) (2 ^ (p + q)) := by
  have heq : JuliaLean.base.float.mul_IEEEFloat x y =
      Fl.roundRat (x.toRat.1 * y.toRat.1) (x.toRat.2 * y.toRat.2) (x.signbit != y.signbit) := by
    simp only [JuliaLean.base.float.mul_IEEEFloat, JuliaLean.base.float.mul_float,
      JuliaLean.C.jlMulFloat, DivisionZero.finish_ieee, JuliaLean.C.floatMul,
      DivisionZero.finite_not_nan x hx.1, DivisionZero.finite_not_nan y hy.1,
      DivisionZero.finite_not_inf x hx.1, DivisionZero.finite_not_inf y hy.1,
      Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rw [heq]
  apply roundRat_f64AbsLe_pow2 _ _ _ (p + q)
    (Nat.mul_pos (toRat_den_pos x hx.1) (toRat_den_pos y hy.1)) hpq
  rw [Int.natAbs_mul]
  have hm := Nat.mul_le_mul hx.2 hy.2
  rw [Nat.pow_add]
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hm

private theorem div_f64AbsLe_pow2 {x y : F64} {p : Nat} (hp : p ≤ 1020)
    (hx : f64AbsLe x (2 ^ p)) (hy : y.isfinite = true) (hy1 : y.toRat.2 ≤ y.toRat.1.natAbs) :
    f64AbsLe (JuliaLean.base.float.div_IEEEFloat x y) (2 ^ p) := by
  have hdy : 0 < y.toRat.2 := toRat_den_pos y hy
  have hyz : y.iszero = false := by
    cases hz : y.iszero with
    | false => rfl
    | true =>
      have := DivisionZero.numerator_of_iszero .f64 y hz
      omega
  rw [DivisionArguments.div_eq_roundRat .f64 x y hx.1 hy hyz]
  apply roundRat_f64AbsLe_pow2 _ _ _ p (DivisionArguments.denominator_positive .f64 x y hx.1 hy hyz) hp
  have hnum : (DivisionArguments.normalizedNumerator (T := .f64) x y).natAbs =
      x.toRat.1.natAbs * y.toRat.2 := by
    unfold DivisionArguments.normalizedNumerator
    split <;> simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
  rw [hnum, DivisionArguments.normalizedDenominator]
  have h1 := Nat.mul_le_mul hx.2 hy1
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h1

private theorem fma_f64AbsLe_pow2 {x y z : F64} {p q : Nat} (hpq : p + q ≤ 1019)
    (hx : f64AbsLe x (2 ^ p)) (hy : f64AbsLe y (2 ^ q)) (hz : f64AbsLe z (2 ^ (p + q))) :
    f64AbsLe (JuliaLean.C.jlFmaFloat x y z) (2 ^ (p + q + 1)) := by
  have heq : JuliaLean.C.jlFmaFloat x y z =
      Fl.roundRat (x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int) +
          z.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int))
        (x.toRat.2 * y.toRat.2 * z.toRat.2) ((x.signbit != y.signbit) && z.signbit) := by
    have hns : (JuliaLean.base.float.FTy.f64.fmt == single) = false := rfl
    simp only [JuliaLean.C.jlFmaFloat, DivisionZero.finish_ieee, hns,
      Bool.false_eq_true, ↓reduceIte, JuliaLean.C.floatFma,
      DivisionZero.finite_not_nan x hx.1, DivisionZero.finite_not_nan y hy.1,
      DivisionZero.finite_not_nan z hz.1,
      DivisionZero.finite_not_inf x hx.1, DivisionZero.finite_not_inf y hy.1,
      DivisionZero.finite_not_inf z hz.1, Bool.false_and, Bool.false_or]
  rw [heq]
  have hd : 0 < x.toRat.2 * y.toRat.2 * z.toRat.2 :=
    Nat.mul_pos (Nat.mul_pos (toRat_den_pos x hx.1) (toRat_den_pos y hy.1)) (toRat_den_pos z hz.1)
  apply roundRat_f64AbsLe_pow2 _ _ _ (p + q + 1) hd (by omega)
  have ht := Int.natAbs_add_le (x.toRat.1 * y.toRat.1 * (z.toRat.2 : Int))
    (z.toRat.1 * ((x.toRat.2 * y.toRat.2 : Nat) : Int))
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at ht
  have h1 : x.toRat.1.natAbs * y.toRat.1.natAbs * z.toRat.2 ≤
      x.toRat.2 * y.toRat.2 * z.toRat.2 * 2 ^ (p + q) := by
    have hm := Nat.mul_le_mul_right z.toRat.2 (Nat.mul_le_mul hx.2 hy.2)
    rw [Nat.pow_add]
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hm
  have h2 : z.toRat.1.natAbs * (x.toRat.2 * y.toRat.2) ≤
      x.toRat.2 * y.toRat.2 * z.toRat.2 * 2 ^ (p + q) := by
    have hm := Nat.mul_le_mul_right (x.toRat.2 * y.toRat.2) hz.2
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hm
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
  omega

private theorem canonicalize2_f64AbsLe {x y : F64} {p : Nat} (hp : p ≤ 1017)
    (hx : f64AbsLe x (2 ^ p)) (hy : f64AbsLe y (2 ^ p)) :
    let r := canonicalize2 JuliaLean.base.float.add_IEEEFloat JuliaLean.base.float.sub_IEEEFloat x y
    f64AbsLe r.1 (2 ^ (p + 1)) ∧ f64AbsLe r.2 (2 ^ (p + 3)) := by
  dsimp only [canonicalize2]
  have hh := add_f64AbsLe_pow2 (by omega) hx hy
  have hd := sub_f64AbsLe_pow2 (by omega) (f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by omega)) hx) hh
  have hl := add_f64AbsLe_pow2 (by omega) hd (f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by omega)) hy)
  exact ⟨hh, hl⟩

private theorem add12_f64AbsLe {x y : F64} {p : Nat} (hp : p ≤ 1017)
    (hx : f64AbsLe x (2 ^ p)) (hy : f64AbsLe y (2 ^ p)) :
    let r := add12Same f64Arithmetic JuliaLean.base.int.ifelse x y
    f64AbsLe r.1 (2 ^ (p + 1)) ∧ f64AbsLe r.2 (2 ^ (p + 3)) := by
  unfold add12Same JuliaLean.base.int.ifelse
  dsimp only [f64Arithmetic, fvArithmetic]
  split
  · exact canonicalize2_f64AbsLe hp hy hx
  · exact canonicalize2_f64AbsLe hp hx hy

private theorem mul12_f64AbsLe {x y : F64} {p q : Nat} (hpq : p + q ≤ 1019)
    (hx : f64AbsLe x (2 ^ p)) (hy : f64AbsLe y (2 ^ q)) :
    let r := mul12IEEE f64Arithmetic JuliaLean.base.int.ifelse x y
    f64AbsLe r.1 (2 ^ (p + q)) ∧ f64AbsLe r.2 (2 ^ (p + q + 1)) := by
  unfold mul12IEEE JuliaLean.base.int.ifelse
  dsimp only [f64Arithmetic, fvArithmetic]
  have hh := mul_f64AbsLe_pow2 (by omega) hx hy
  have hf : JuliaLean.base.float.isfinite_IEEEFloat (JuliaLean.base.float.mul_IEEEFloat x y) = true := by
    rw [JuliaLean.Proofs.base.float.isfinite_IEEEFloat_eq]; exact hh.1
  simp only [hf, Bool.not_true, ↓reduceIte]
  exact ⟨hh, fma_f64AbsLe_pow2 hpq hx hy (neg_f64AbsLe hh)⟩

private theorem nat_land_le_right (a b : Nat) : a &&& b ≤ b := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · subst hb; simp
    · have h1 : a &&& b = 2 * ((a / 2) &&& (b / 2)) + (a &&& b) % 2 := by
        have hdiv : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
          simpa only [Nat.shiftRight_eq_div_pow, Nat.pow_one] using
            (Nat.shiftRight_and_distrib (a := a) (b := b) (i := 1))
        have := Nat.div_add_mod (a &&& b) 2
        omega
      have hmod : (a &&& b) % 2 ≤ b % 2 := by
        have htb := Nat.testBit_and a b 0
        simp only [Nat.testBit_zero] at htb
        rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1 <;>
          rcases Nat.mod_two_eq_zero_or_one (a &&& b) with hc0 | hc1 <;>
          simp_all
      have hrec := ih (b / 2) (Nat.div_lt_self (by omega) (by decide)) (a / 2)
      have h2 := Nat.div_add_mod b 2
      omega

private theorem f64AbsLe_of_magnitude_le {x y : F64} {B : Nat}
    (hx : f64AbsLe x B) (hmag : y.magnitude ≤ x.magnitude) : f64AbsLe y B := by
  have hxexp : x.expField = x.magnitude / 2 ^ 52 := by
    unfold Fl.expField Fl.magnitude
    have hlt : x.toBits < 2 ^ 64 := x.bits.isLt
    change x.toBits / 2 ^ 52 % 2 ^ 11 = (x.toBits % 2 ^ 63) / 2 ^ 52
    omega
  have hyexp : y.expField = y.magnitude / 2 ^ 52 := by
    unfold Fl.expField Fl.magnitude
    have hlt : y.toBits < 2 ^ 64 := y.bits.isLt
    change y.toBits / 2 ^ 52 % 2 ^ 11 = (y.toBits % 2 ^ 63) / 2 ^ 52
    omega
  have hxe : x.expField < 2047 := by
    have hfin := hx.1
    unfold Fl.isfinite at hfin
    simp only [bne_iff_ne, ne_eq] at hfin
    change x.expField ≠ 2047 at hfin
    have hlt : x.expField < 2 ^ 11 := by unfold Fl.expField; exact Nat.mod_lt _ (by decide)
    omega
  have hye : y.expField ≤ x.expField := by
    rw [hyexp, hxexp]; exact Nat.div_le_div_right hmag
  have hyf : y.isfinite = true := by
    unfold Fl.isfinite; simp only [bne_iff_ne, ne_eq]; change y.expField ≠ 2047; omega
  refine ⟨hyf, ?_⟩
  have hxdy := RoundTrip.dyadicPair_parts x.signbit (RoundTrip.decodedSignificand x) (RoundTrip.decodedScale x)
  have hydy := RoundTrip.dyadicPair_parts y.signbit (RoundTrip.decodedSignificand y) (RoundTrip.decodedScale y)
  change (DecodedPacking.dyadicPair x.signbit _ _).1.natAbs = _ ∧
    (DecodedPacking.dyadicPair x.signbit _ _).2 = _ at hxdy
  change (DecodedPacking.dyadicPair y.signbit _ _).1.natAbs = _ ∧
    (DecodedPacking.dyadicPair y.signbit _ _).2 = _ at hydy
  rw [← RoundTrip.toRat_dyadic x hx.1] at hxdy
  rw [← RoundTrip.toRat_dyadic y hyf] at hydy
  have hrat_le : y.toRat.1.natAbs * x.toRat.2 ≤ x.toRat.1.natAbs * y.toRat.2 := by
    rw [hxdy.1, hxdy.2, hydy.1, hydy.2]
    by_cases heeq : y.expField = x.expField
    · have hfrac : y.frac ≤ x.frac := by
        have h1 : x.magnitude = x.expField * 2 ^ 52 + x.frac := by
          rw [hxexp]; unfold Fl.frac Fl.magnitude
          change x.toBits % 2 ^ 63 = (x.toBits % 2 ^ 63) / 2 ^ 52 * 2 ^ 52 + x.toBits % 2 ^ 52
          omega
        have h2 : y.magnitude = y.expField * 2 ^ 52 + y.frac := by
          rw [hyexp]; unfold Fl.frac Fl.magnitude
          change y.toBits % 2 ^ 63 = (y.toBits % 2 ^ 63) / 2 ^ 52 * 2 ^ 52 + y.toBits % 2 ^ 52
          omega
        omega
      have hsc : RoundTrip.decodedScale y = RoundTrip.decodedScale x := by
        unfold RoundTrip.decodedScale; rw [heeq]
      have hsig : RoundTrip.decodedSignificand y ≤ RoundTrip.decodedSignificand x := by
        unfold RoundTrip.decodedSignificand; rw [heeq]; split <;> omega
      rw [hsc]
      have hm := Nat.mul_le_mul_right (2 ^ (RoundTrip.decodedScale x).toNat * 2 ^ (-(RoundTrip.decodedScale x)).toNat) hsig
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hm
    · have hylt : y.expField < x.expField := by omega
      have hxe0 : x.expField ≠ 0 := by omega
      have hxm : 2 ^ 52 ≤ RoundTrip.decodedSignificand x := by
        simp only [RoundTrip.decodedSignificand, hxe0, ite_false]; exact Nat.le_add_left _ _
      have hym : RoundTrip.decodedSignificand y < 2 ^ 53 := (RoundTrip.decodedSignificand_bounds y).1
      have hscx : RoundTrip.decodedScale x = (x.expField : Int) - 1075 := by
        simp only [RoundTrip.decodedScale, hxe0, ite_false]
        change (x.expField : Int) - 1023 - 52 = (x.expField : Int) - 1075
        omega
      by_cases hsub1 : y.expField = 0 ∧ x.expField = 1
      · have hsc : RoundTrip.decodedScale y = RoundTrip.decodedScale x := by
          rw [hscx]; unfold RoundTrip.decodedScale; rw [if_pos hsub1.1, hsub1.2]
          change (1 : Int) - 1023 - 52 = (1 : Int) - 1075; omega
        have hsig : RoundTrip.decodedSignificand y ≤ RoundTrip.decodedSignificand x := by
          have hyf_lt : y.frac < 2 ^ 52 := by unfold Fl.frac; exact Nat.mod_lt _ (by decide)
          have hsy : RoundTrip.decodedSignificand y = y.frac := by
            unfold RoundTrip.decodedSignificand; rw [if_pos hsub1.1]; simp
          omega
        rw [hsc]
        have hm := Nat.mul_le_mul_right (2 ^ (RoundTrip.decodedScale x).toNat * 2 ^ (-(RoundTrip.decodedScale x)).toNat) hsig
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hm
      · have hscy_le : RoundTrip.decodedScale y + 1 ≤ RoundTrip.decodedScale x := by
          rw [hscx]; unfold RoundTrip.decodedScale
          by_cases hye0 : y.expField = 0
          · rw [if_pos hye0]; change (1 : Int) - 1023 - 52 + 1 ≤ (x.expField : Int) - 1075; omega
          · rw [if_neg hye0]; change ((y.expField : Int) - 1023 - 52) + 1 ≤ (x.expField : Int) - 1075; omega
        let sx := RoundTrip.decodedScale x
        let sy := RoundTrip.decodedScale y
        have hdiff : (sy.toNat + (-sx).toNat) + 1 ≤ sx.toNat + (-sy).toNat := by omega
        have hpow : 2 ^ (sy.toNat + (-sx).toNat) * 2 ≤ 2 ^ (sx.toNat + (-sy).toNat) := by
          rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) hdiff
        have hsig : RoundTrip.decodedSignificand y ≤ 2 * RoundTrip.decodedSignificand x := by
          have : 2 ^ 53 = 2 * 2 ^ 52 := by decide
          omega
        calc RoundTrip.decodedSignificand y * 2 ^ sy.toNat * 2 ^ (-sx).toNat
            = RoundTrip.decodedSignificand y * 2 ^ (sy.toNat + (-sx).toNat) := by
              rw [Nat.mul_assoc, ← Nat.pow_add]
          _ ≤ (2 * RoundTrip.decodedSignificand x) * 2 ^ (sy.toNat + (-sx).toNat) :=
              Nat.mul_le_mul_right _ hsig
          _ = RoundTrip.decodedSignificand x * (2 ^ (sy.toNat + (-sx).toNat) * 2) := by ac_rfl
          _ ≤ RoundTrip.decodedSignificand x * 2 ^ (sx.toNat + (-sy).toNat) :=
              Nat.mul_le_mul_left _ hpow
          _ = RoundTrip.decodedSignificand x * 2 ^ sx.toNat * 2 ^ (-sy).toNat := by
              rw [Nat.pow_add, Nat.mul_assoc]
  have hdx := toRat_den_pos x hx.1
  apply Nat.le_of_mul_le_mul_right _ hdx
  calc y.toRat.1.natAbs * x.toRat.2
      ≤ x.toRat.1.natAbs * y.toRat.2 := hrat_le
    _ ≤ (B * x.toRat.2) * y.toRat.2 := Nat.mul_le_mul_right _ hx.2
    _ = B * y.toRat.2 * x.toRat.2 := by ac_rfl

private theorem fromJInt_band_u64 (a b : JInt .u64) :
    (JuliaLean.C.fromJInt (JuliaLean.base.int.band a b)).toNat =
      (JuliaLean.C.fromJInt a).toNat &&& (JuliaLean.C.fromJInt b).toNat := by
  unfold JuliaLean.base.int.band JuliaLean.base.int.and_int
  let v : BitVec IntTy.u64.bits := JuliaLean.C.jlAndInt (JuliaLean.C.fromJInt a) (JuliaLean.C.fromJInt b)
  have hv_lt : v.toNat < 2 ^ 64 := v.isLt
  have hbv : v = BitVec.ofInt IntTy.u64.bits (v.toNat : Int) := by
    apply BitVec.eq_of_toNat_eq
    simp [IntTy.bits, BitVec.toNat_ofInt]; omega
  have hval : (JuliaLean.C.toJInt .u64 v).val = (v.toNat : Int) := by
    conv => lhs; rw [hbv]
    rw [toJInt_ofInt_val .u64]
    exact wrapInt_of_inRange .u64 (v.toNat : Int) (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)
  change (BitVec.ofInt 64 (JuliaLean.C.toJInt .u64 v).val).toNat = _
  rw [hval, BitVec.toNat_ofInt]
  have h1 : (((v.toNat : Int) % ((2 ^ 64 : Nat) : Int)).toNat) = v.toNat := by omega
  rw [h1]
  exact BitVec.toNat_and _ _

private theorem truncbitsF64_bits_eq (x : F64) (nb : JInt .i64) :
    (truncbitsF64 x nb).toBits =
      (JuliaLean.base.int.shl_Int (JuliaLean.base.int.typemax .u64) nb).val.toNat &&& x.toBits := by
  let mask : JInt .u64 := JuliaLean.base.int.shl_Int (JuliaLean.base.int.typemax .u64) nb
  let u : JInt .u64 := JuliaLean.base.float.reinterpret_Unsigned x
  have hxlt : x.toBits < 2 ^ 64 := x.bits.isLt
  have hmlt : 0 ≤ mask.val ∧ mask.val < 2 ^ 64 := by
    have := mask.property; simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at this; omega
  have h1 : (JuliaLean.C.fromJInt mask).toNat = mask.val.toNat := by
    simp only [JuliaLean.C.fromJInt, IntTy.bits, BitVec.toNat_ofInt]
    omega
  have h2 : (JuliaLean.C.fromJInt u).toNat = x.toBits := by
    change (JuliaLean.C.fromJInt (JuliaLean.base.float.reinterpret_Unsigned x)).toNat = x.toBits
    rw [fromJInt_reinterpret_Unsigned]
    change x.toBits % 2 ^ 64 = x.toBits
    exact Nat.mod_eq_of_lt hxlt
  unfold truncbitsF64 truncbitsIEEE truncmaskIEEE bitOps64 bitOpsIEEE
  dsimp only [JuliaLean.base.float.reinterpret_Float_Int, JuliaLean.base.float.bitcast_to_float,
    JuliaLean.C.jlBitcast]
  change (BitVec.toNat (JuliaLean.C.fromJInt (JuliaLean.base.int.band mask u))) % 2 ^ 64 = _
  rw [fromJInt_band_u64 mask u, h1, h2]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (nat_land_le_right _ _) hxlt)

private theorem truncbitsF64_f64AbsLe (x : F64) (nb : JInt .i64) {B : Nat}
    (hx : f64AbsLe x B) : f64AbsLe (truncbitsF64 x nb) B := by
  apply f64AbsLe_of_magnitude_le hx
  unfold Fl.magnitude
  rw [truncbitsF64_bits_eq x nb]
  have hmod : ((JuliaLean.base.int.shl_Int (JuliaLean.base.int.typemax .u64) nb).val.toNat &&& x.toBits) % 2 ^ 63 =
      ((JuliaLean.base.int.shl_Int (JuliaLean.base.int.typemax .u64) nb).val.toNat % 2 ^ 63) &&& (x.toBits % 2 ^ 63) := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_and]
    cases decide (i < 63) <;> simp
  change ((JuliaLean.base.int.shl_Int (JuliaLean.base.int.typemax .u64) nb).val.toNat &&& x.toBits) % 2 ^ 63 ≤
    x.toBits % 2 ^ 63
  rw [hmod]
  exact nat_land_le_right _ _

private theorem truncbitsF64_27_bits (x : F64) :
    (truncbitsF64 x (JuliaLean.base.int.lit .i64 27)).toBits = (x.toBits / 2 ^ 27) * 2 ^ 27 := by
  have hmask : (JuliaLean.base.int.shl_Int (JuliaLean.base.int.typemax .u64)
      (JuliaLean.base.int.lit .i64 27)).val.toNat = 2 ^ 64 - 2 ^ 27 := by decide
  have hxlt : x.toBits < 2 ^ 64 := x.bits.isLt
  rw [truncbitsF64_bits_eq, hmask]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi1 : i < 27
  · have hL : (2 ^ 64 - 2 ^ 27).testBit i = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ 64 - 2 ^ 27 = 2 ^ i * (2 * (2 ^ (63 - i) - 2 ^ (26 - i))) := by
        have h64 : 2 ^ 64 = 2 ^ i * (2 * 2 ^ (63 - i)) := by
          rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
        have h27 : 2 ^ 27 = 2 ^ i * (2 * 2 ^ (26 - i)) := by
          rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
        rw [h64, h27, Nat.mul_sub, Nat.mul_sub]
      rw [hpow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
      simp
    have hR : ((x.toBits / 2 ^ 27) * 2 ^ 27).testBit i = false := by
      let q := x.toBits / 2 ^ 27
      change (q * 2 ^ 27).testBit i = false
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have h27 : 2 ^ 27 = 2 ^ i * (2 * 2 ^ (26 - i)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      rw [h27, show q * (2 ^ i * (2 * 2 ^ (26 - i))) =
        2 ^ i * (2 * (q * 2 ^ (26 - i))) by ac_rfl,
        Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
      simp
    rw [hL, hR, Bool.false_and]
  · by_cases hi2 : i < 64
    · have hL : (2 ^ 64 - 2 ^ 27).testBit i = true := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hdiv : (2 ^ 64 - 2 ^ 27) / 2 ^ i = 2 ^ (64 - i) - 1 := by
          have h64 : 2 ^ 64 = 2 ^ i * 2 ^ (64 - i) := by rw [← Nat.pow_add]; congr 1; omega
          have h27 : 2 ^ 27 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          have hpos : 0 < 2 ^ (64 - i) := Nat.two_pow_pos _
          have hsub : 2 ^ 64 - 2 ^ 27 = 2 ^ i * (2 ^ (64 - i) - 1) + (2 ^ i - 2 ^ 27) := by
            have hle64 : 2 ^ i ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
            rw [Nat.mul_sub, Nat.mul_one, ← h64]; omega
          rw [hsub, Nat.mul_add_div (Nat.two_pow_pos i),
            Nat.div_eq_of_lt (by omega : 2 ^ i - 2 ^ 27 < 2 ^ i), Nat.add_zero]
        rw [hdiv]
        have h2 : 2 ^ (64 - i) = 2 * 2 ^ (63 - i) := by rw [← Nat.pow_succ']; congr 1; omega
        have hpos : 0 < 2 ^ (63 - i) := Nat.two_pow_pos _
        have hand1 : (2 ^ (64 - i) - 1) &&& 1 = 1 := by
          rw [Nat.and_one_is_mod, h2]; omega
        rw [Nat.and_comm 1, hand1]; decide
      have hR : ((x.toBits / 2 ^ 27) * 2 ^ 27).testBit i = x.toBits.testBit i := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ i = 2 ^ 27 * 2 ^ (i - 27) := by rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, Nat.mul_comm (x.toBits / 2 ^ 27), Nat.mul_div_mul_left _ _ (Nat.two_pow_pos 27),
          Nat.div_div_eq_div_mul]
      rw [hL, hR, Bool.true_and]
    · have hlt2 : (x.toBits / 2 ^ 27) * 2 ^ 27 < 2 ^ i := by
        have hle : (x.toBits / 2 ^ 27) * 2 ^ 27 ≤ x.toBits := Nat.div_mul_le_self _ _
        have hp : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hx2 : x.toBits < 2 ^ i := Nat.lt_of_lt_of_le hxlt (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow hx2, Nat.testBit_lt_two_pow hlt2, Bool.and_false]

private theorem truncbitsF64_27_fields (x : F64) :
    let y := truncbitsF64 x (JuliaLean.base.int.lit .i64 27)
    y.signbit = x.signbit ∧ y.expField = x.expField ∧ y.frac = (x.frac / 2 ^ 27) * 2 ^ 27 := by
  dsimp only
  let y := truncbitsF64 x (JuliaLean.base.int.lit .i64 27)
  have hb : y.toBits = (x.toBits / 2 ^ 27) * 2 ^ 27 := truncbitsF64_27_bits x
  have hxlt : x.toBits < 2 ^ 64 := x.bits.isLt
  have hdm := Nat.div_add_mod x.toBits (2 ^ 27)
  have hml := Nat.mod_lt x.toBits (by decide : 0 < 2 ^ 27)
  refine ⟨?_, ?_, ?_⟩
  · unfold Fl.signbit; change decide (y.toBits ≥ 2 ^ 63) = decide (x.toBits ≥ 2 ^ 63)
    rw [hb]; congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
  · unfold Fl.expField; change y.toBits / 2 ^ 52 % 2 ^ 11 = x.toBits / 2 ^ 52 % 2 ^ 11
    rw [hb]; omega
  · unfold Fl.frac; change y.toBits % 2 ^ 52 = (x.toBits % 2 ^ 52 / 2 ^ 27) * 2 ^ 27
    rw [hb]; omega

private theorem truncbitsF64_27_isinteger (x : F64) (hi : x.isinteger = true) :
    let y := truncbitsF64 x (JuliaLean.base.int.lit .i64 27)
    y.isinteger = true ∧ y.truncVal.natAbs ≤ x.truncVal.natAbs := by
  dsimp only
  let y := truncbitsF64 x (JuliaLean.base.int.lit .i64 27)
  have hf : y.signbit = x.signbit ∧ y.expField = x.expField ∧ y.frac = (x.frac / 2 ^ 27) * 2 ^ 27 :=
    truncbitsF64_27_fields x
  have hxfin : x.isfinite = true := by
    unfold Fl.isinteger at hi; revert hi; cases x.isfinite <;> simp
  have hxmod : x.toRat.1 % (x.toRat.2 : Int) = 0 := by
    unfold Fl.isinteger at hi; simp [hxfin] at hi; exact hi
  have hyfin : y.isfinite = true := by unfold Fl.isfinite; rw [hf.2.1]; exact hxfin
  have hfracle : y.frac ≤ x.frac := by rw [hf.2.2]; exact Nat.div_mul_le_self _ _
  have hrmod : y.toRat.1 % (y.toRat.2 : Int) = 0 ∧ y.truncVal.natAbs ≤ x.truncVal.natAbs := by
    unfold Fl.truncVal Fl.toRat at hxmod ⊢
    simp only [hxfin, hyfin, hf.1, hf.2.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hxmod ⊢
    by_cases he0 : x.expField = 0
    · simp only [he0, beq_self_eq_true, ↓reduceIte, Nat.add_zero] at hxmod ⊢
      have hneg : ¬ (1 - (JuliaLean.base.float.FTy.f64.fmt.bias : Int) - JuliaLean.base.float.FTy.f64.fmt.sb ≥ 0) := by decide
      simp only [hneg, ↓reduceIte] at hxmod ⊢
      have hfx : x.frac < 2 ^ 52 := by unfold Fl.frac; exact Nat.mod_lt _ (by decide)
      have hx0 : x.frac = 0 := by
        have hden : (2 ^ (-(1 - (JuliaLean.base.float.FTy.f64.fmt.bias : Int) - JuliaLean.base.float.FTy.f64.fmt.sb)).toNat : Nat) = 2 ^ 1074 := by decide
        rw [hden] at hxmod
        cases hsb : x.signbit <;> rw [hsb] at hxmod <;> simp only [↓reduceIte, Bool.false_eq_true] at hxmod <;> omega
      have hy0 : y.frac = 0 := by omega
      rw [hx0, hy0]; cases x.signbit <;> simp
    · simp only [he0, beq_iff_eq, ↓reduceIte] at hxmod ⊢
      by_cases hp : (x.expField : Int) - JuliaLean.base.float.FTy.f64.fmt.bias - JuliaLean.base.float.FTy.f64.fmt.sb ≥ 0
      · simp only [hp, ↓reduceIte] at hxmod ⊢
        refine ⟨by omega, ?_⟩
        cases x.signbit <;> simp only [↓reduceIte, Bool.false_eq_true, Int.natCast_one, Int.tdiv_one,
          Int.neg_mul, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] <;>
          exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hfracle _)
      · simp only [hp, ↓reduceIte] at hxmod ⊢
        let d := (-((x.expField : Int) - JuliaLean.base.float.FTy.f64.fmt.bias - JuliaLean.base.float.FTy.f64.fmt.sb)).toNat
        have hdiv_x : 2 ^ d ∣ (x.frac + 2 ^ 52) := by
          apply Int.natCast_dvd_natCast.mp
          have hxm : (if x.signbit = true then -((x.frac + 2 ^ 52 : Nat) : Int)
            else ((x.frac + 2 ^ 52 : Nat) : Int)) % ((2 ^ d : Nat) : Int) = 0 := hxmod
          cases hsb : x.signbit <;> rw [hsb] at hxm <;> simp only [↓reduceIte, Bool.false_eq_true] at hxm
          · exact Int.dvd_of_emod_eq_zero hxm
          · exact Int.dvd_neg.mp (Int.dvd_of_emod_eq_zero hxm)
        have hfx : x.frac < 2 ^ 52 := by unfold Fl.frac; exact Nat.mod_lt _ (by decide)
        have hdle : d ≤ 52 := by
          have h1 := Nat.le_of_dvd (by omega) hdiv_x
          exact Classical.byContradiction fun hgt => by
            have : 2 ^ 53 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
            omega
        have hdiv_52 : 2 ^ d ∣ 2 ^ 52 := Nat.pow_dvd_pow 2 hdle
        have hdiv_fx : 2 ^ d ∣ x.frac := (Nat.dvd_add_left hdiv_52).mp hdiv_x
        have hdiv_fy : 2 ^ d ∣ y.frac := by
          rw [hf.2.2]
          by_cases hd27 : d ≤ 27
          · exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hd27) (Nat.dvd_mul_left _ _)
          · obtain ⟨k, hk⟩ := hdiv_fx
            have hpow : 2 ^ d = 2 ^ (d - 27) * 2 ^ 27 := by rw [← Nat.pow_add]; congr 1; omega
            rw [hk, hpow, show 2 ^ (d - 27) * 2 ^ 27 * k = (2 ^ (d - 27) * k) * 2 ^ 27 by ac_rfl,
              Nat.mul_div_cancel _ (Nat.two_pow_pos 27),
              show 2 ^ (d - 27) * k * 2 ^ 27 = (2 ^ (d - 27) * 2 ^ 27) * k by ac_rfl]
            exact Nat.dvd_mul_right _ _
        have hdiv_y : 2 ^ d ∣ (y.frac + 2 ^ 52) := Nat.dvd_add hdiv_fy hdiv_52
        refine ⟨?_, ?_⟩
        · obtain ⟨k, hk⟩ := hdiv_y
          change (if x.signbit = true then -((y.frac + 2 ^ 52 : Nat) : Int)
            else ((y.frac + 2 ^ 52 : Nat) : Int)) % ((2 ^ d : Nat) : Int) = 0
          cases x.signbit <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
            (rw [hk]; simp [Int.natCast_mul, Int.neg_mul])
        · change ((if x.signbit = true then -((y.frac + 2 ^ 52 : Nat) : Int)
            else ((y.frac + 2 ^ 52 : Nat) : Int)).tdiv ((2 ^ d : Nat) : Int)).natAbs ≤
            ((if x.signbit = true then -((x.frac + 2 ^ 52 : Nat) : Int)
            else ((x.frac + 2 ^ 52 : Nat) : Int)).tdiv ((2 ^ d : Nat) : Int)).natAbs
          cases x.signbit <;> simp only [↓reduceIte, Bool.false_eq_true,
            Int.neg_tdiv, Int.natAbs_neg, Int.natAbs_tdiv, Int.natAbs_natCast] <;>
            exact Nat.div_le_div_right (Nat.add_le_add_right hfracle _)
  exact ⟨by unfold Fl.isinteger; simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨hyfin, hrmod.1⟩, hrmod.2⟩

private theorem isinteger_toRat_eq (x : F64) (hi : x.isinteger = true) :
    x.isfinite = true ∧ x.toRat.1 = x.truncVal * (x.toRat.2 : Int) := by
  have hf : x.isfinite = true := by
    unfold Fl.isinteger at hi; revert hi; cases x.isfinite <;> simp
  have hm : x.toRat.1 % (x.toRat.2 : Int) = 0 := by
    unfold Fl.isinteger at hi; simp [hf] at hi; exact hi
  refine ⟨hf, ?_⟩
  unfold Fl.truncVal
  have hd : 0 < x.toRat.2 := toRat_den_pos x hf
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hm
  rw [hk, Int.mul_comm, Int.mul_tdiv_cancel _ (by omega)]

private theorem roundRat_int_isinteger (n : Int) (z : Bool) (hn : n.natAbs ≤ 2 ^ 100) :
    let r : F64 := Fl.roundRat n 1 z
    r.isinteger = true ∧ r.truncVal.natAbs ≤ 2 ^ 100 := by
  dsimp only
  let r : F64 := Fl.roundRat n 1 z
  have hbd : f64AbsLe r (2 ^ 100) :=
    roundRat_f64AbsLe_pow2 n 1 z 100 (by decide) (by decide) (by simpa using hn)
  have htr : r.truncVal.natAbs ≤ 2 ^ 100 := by
    unfold Fl.truncVal
    have hden := toRat_den_pos r hbd.1
    have h1 : r.toRat.1.natAbs / r.toRat.2 ≤ 2 ^ 100 := by
      have := Nat.div_le_div_right (c := r.toRat.2) hbd.2
      rwa [Nat.mul_div_cancel _ hden] at this
    have h2 : (r.toRat.1.tdiv (r.toRat.2 : Int)).natAbs = r.toRat.1.natAbs / r.toRat.2 := by
      rw [Int.natAbs_tdiv, Int.natAbs_natCast]; rfl
    omega
  refine ⟨?_, htr⟩
  by_cases hsmall : n.natAbs ≤ 2 ^ 53
  · have hex := IntegerRounding.roundRat_integer_base .f64 n z (by change n.natAbs ≤ 2 ^ 53; exact hsmall)
    unfold Fl.isinteger
    rw [show r.isfinite = true from hbd.1]
    simp only [Bool.true_and, beq_iff_eq]
    rw [show r.toRat.1 = n * (r.toRat.2 : Int) from hex.2, Int.mul_emod_left]
  · have hnz : n ≠ 0 := by omega
    have he : Fl.floorLog2Rat n.natAbs 1 = (n.natAbs.log2 : Int) := by
      simpa using JuliaLean.Promotion.Fl.floorLog2Rat_pow n.natAbs 0 (by omega)
    have hlog : 53 ≤ n.natAbs.log2 := by
      exact (Nat.le_log2 (by omega : n.natAbs ≠ 0)).mpr (show 2 ^ 53 ≤ n.natAbs by omega)
    have hover : ¬ Fl.floorLog2Rat n.natAbs 1 ≥ (JuliaLean.base.float.FTy.f64.fmt.emax : Int) - JuliaLean.base.float.FTy.f64.fmt.bias := by
      have hlt : n.natAbs < 2 ^ 101 := by rw [Nat.pow_succ]; omega
      have : n.natAbs.log2 < 101 := (Nat.log2_lt (by omega)).mpr hlt
      change ¬ Fl.floorLog2Rat n.natAbs 1 ≥ (2047 : Int) - 1023
      rw [he]; omega
    have hunder : ¬ Fl.floorLog2Rat n.natAbs 1 < -((JuliaLean.base.float.FTy.f64.fmt.bias : Int) + JuliaLean.base.float.FTy.f64.fmt.sb) - 1 := by
      change ¬ Fl.floorLog2Rat n.natAbs 1 < -(1023 + 52) - 1
      rw [he]; omega
    let k := max (Fl.floorLog2Rat n.natAbs 1 - (double.sb : Int)) (1 - (double.bias : Int) - double.sb)
    let q := RationalError.roundedPayload n.natAbs 1 k
    have hrr : r = Fl.packRounded (decide (n < 0)) q k := by
      simp only [r, Fl.roundRat, beq_iff_eq, show (1 : Nat) ≠ 0 by decide, hnz, ite_false]
      rw [if_neg hover, if_neg hunder]
      rfl
    have hkpos : 1 ≤ k := by change 1 ≤ max (Fl.floorLog2Rat n.natAbs 1 - 52) (-1074); rw [he]; omega
    have hqbd : q ≤ 2 ^ (double.sb + 1) :=
      RationalScale.scaled_roundQuotient_bound n.natAbs 1 double.sb k (by decide)
        (by have := Int.le_max_left (Fl.floorLog2Rat n.natAbs 1 - (double.sb : Int)) (1 - (double.bias : Int) - double.sb); omega)
    have hnorm : 2 ^ double.sb ≤ q ∨ k = 1 - (double.bias : Int) - double.sb :=
      RationalError.roundedPayload_normalized n.natAbs 1 double.sb
        (1 - (double.bias : Int) - double.sb) (by omega) (by decide)
    have hv := DecodedPacking.packRounded_value_of_finite (f := double)
      (decide (n < 0)) q k hqbd (Int.le_max_right _ _) hnorm (hrr ▸ hbd.1)
    dsimp only at hv
    have hkn : (-k).toNat = 0 := by omega
    rw [hkn, Nat.pow_zero, Int.natCast_one, Int.mul_one] at hv
    unfold Fl.isinteger
    rw [show r.isfinite = true from hbd.1]
    simp only [Bool.true_and, beq_iff_eq]
    rw [show (Fl.roundRat n 1 z : F64) = Fl.packRounded (f := double) (decide (n < 0)) q k from hrr]
    change (Fl.packRounded (f := double) (decide (n < 0)) q k).toRat.1 %
      ((Fl.packRounded (f := double) (decide (n < 0)) q k).toRat.2 : Int) = 0
    rw [hv, Int.mul_emod_left]

private theorem add_exact_int_f64 {x y : F64} {a b : Int}
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hxv : x.toRat.1 = a * (x.toRat.2 : Int)) (hyv : y.toRat.1 = b * (y.toRat.2 : Int))
    (hsum : (a + b).natAbs ≤ 2 ^ 53) :
    let r := JuliaLean.base.float.add_IEEEFloat x y
    r.isfinite = true ∧ r.toRat.1 = (a + b) * (r.toRat.2 : Int) := by
  dsimp only
  have heq : JuliaLean.base.float.add_IEEEFloat x y =
      Fl.roundRat ((a + b) * ((x.toRat.2 * y.toRat.2 : Nat) : Int))
        (x.toRat.2 * y.toRat.2) (x.signbit && y.signbit) := by
    have hnum : x.toRat.1 * (y.toRat.2 : Int) + y.toRat.1 * (x.toRat.2 : Int) =
        (a + b) * ((x.toRat.2 * y.toRat.2 : Nat) : Int) := by
      rw [hxv, hyv, Int.natCast_mul, Int.add_mul]
      have h1 : a * (x.toRat.2 : Int) * (y.toRat.2 : Int) = a * ((x.toRat.2 : Int) * (y.toRat.2 : Int)) := by ac_rfl
      have h2 : b * (y.toRat.2 : Int) * (x.toRat.2 : Int) = b * ((x.toRat.2 : Int) * (y.toRat.2 : Int)) := by ac_rfl
      omega
    simp only [JuliaLean.base.float.add_IEEEFloat, JuliaLean.base.float.add_float,
      JuliaLean.C.jlAddFloat, DivisionZero.finish_ieee, JuliaLean.C.floatAdd,
      DivisionZero.finite_not_nan x hx, DivisionZero.finite_not_nan y hy,
      DivisionZero.finite_not_inf x hx, DivisionZero.finite_not_inf y hy,
      Bool.false_eq_true, ↓reduceIte, hnum]
  rw [heq]
  exact IntegerRounding.roundRat_integer_exact_base .f64 (a + b) (x.toRat.2 * y.toRat.2) _
    (Nat.mul_pos (toRat_den_pos x hx) (toRat_den_pos y hy)) (by change (a + b).natAbs ≤ 2 ^ 53; exact hsum)

private theorem sub_exact_int_f64 {x y : F64} {a b : Int}
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hxv : x.toRat.1 = a * (x.toRat.2 : Int)) (hyv : y.toRat.1 = b * (y.toRat.2 : Int))
    (hdiff : (a - b).natAbs ≤ 2 ^ 53) :
    let r := JuliaLean.base.float.sub_IEEEFloat x y
    r.isfinite = true ∧ r.toRat.1 = (a - b) * (r.toRat.2 : Int) := by
  dsimp only
  rw [sub_IEEEFloat_eq_add_neg x y hx hy, DivisionZero.neg_source .f64 y hy]
  have hny := neg_toRat_f64 y hy
  have hnyv : y.neg.toRat.1 = (-b) * (y.neg.toRat.2 : Int) := by
    rw [hny.2.1, hyv, Int.neg_mul]
  simpa only [Int.sub_eq_add_neg] using add_exact_int_f64 hx hny.1 hxv hnyv
    (by simpa only [← Int.sub_eq_add_neg] using hdiff)

theorem SplitprecExactReasonable_proven : SplitprecExactReasonable := by
  intro i hi
  change i.val.natAbs ≤ 2 ^ 31 at hi
  let f : F64 := JuliaLean.base.float.floatOfInt .f64 i
  have hf_rr : f = Fl.roundRat i.val 1 false := JuliaLean.Proofs.base.float.floatOfInt_roundRat .f64 i
  have hf_ex := IntegerRounding.roundRat_integer_base .f64 i.val false (by change i.val.natAbs ≤ 2 ^ 53; omega)
  rw [← hf_rr] at hf_ex
  have hf_int : f.isinteger = true := by
    unfold Fl.isinteger; simp only [hf_ex.1, Bool.true_and, beq_iff_eq]
    rw [hf_ex.2, Int.mul_emod_left]
  have hf_tr : f.truncVal = i.val := by
    unfold Fl.truncVal
    rw [hf_ex.2, Int.mul_tdiv_cancel _ (by have := toRat_den_pos f hf_ex.1; omega)]
  let h : F64 := truncbitsF64 f (JuliaLean.base.int.lit .i64 27)
  have hh_int := truncbitsF64_27_isinteger f hf_int
  have hh_tr : h.truncVal.natAbs ≤ 2 ^ 31 := by
    have hh2 : h.truncVal.natAbs ≤ f.truncVal.natAbs := hh_int.2
    rw [hf_tr] at hh2; omega
  have hh_rat := isinteger_toRat_eq h hh_int.1
  have hh_isint : h.isinteger = true := hh_int.1
  have hiof : JuliaLean.base.float.intOfFloat .i64 h = .ok (JInt.wrap .i64 h.truncVal) := by
    rw [JuliaLean.Proofs.base.float.TruncProofs.intOfFloat_eq .f64 .i64 h]
    have hmin : IntTy.i64.min ≤ h.truncVal := by
      simp [IntTy.min, IntTy.signed, IntTy.bits]; omega
    have hmax : h.truncVal ≤ IntTy.i64.max := by
      simp [IntTy.max, IntTy.signed, IntTy.bits]; omega
    simp [hh_isint, hmin, hmax]
  let ihi : JInt .i64 := JInt.wrap .i64 h.truncVal
  have hihi_val : ihi.val = h.truncVal := by
    exact wrapInt_of_inRange .i64 h.truncVal (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)
  let diff := JuliaLean.base.int.sub i ihi
  have hdiff_val : diff.val = i.val - h.truncVal := by
    rw [sub_int_val, hihi_val]
    exact wrapInt_of_inRange .i64 _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)
  let lo : F64 := JuliaLean.base.float.floatOfInt .f64 diff
  have hlo_rr : lo = Fl.roundRat diff.val 1 false := JuliaLean.Proofs.base.float.floatOfInt_roundRat .f64 diff
  have hlo_ex := IntegerRounding.roundRat_integer_base .f64 diff.val false
    (by change diff.val.natAbs ≤ 2 ^ 53; rw [hdiff_val]; omega)
  rw [← hlo_rr, hdiff_val] at hlo_ex
  have hprec : ((cldNat (JuliaLean.base.float.precision_Type_default .f64).val.toNat 2 : Nat) : Int) = 27 := by decide
  have hiof' : JuliaLean.base.float.intOfFloat .i64
      (truncbitsIEEE bitOps64 (JuliaLean.base.float.floatOfInt .f64 i)
        (JuliaLean.base.int.lit .i64 27)) = .ok ihi := hiof
  have hsp : splitprecF64 i = .ok (h, lo) := by
    unfold splitprecF64 splitprec JuliaLean.base.twiceprecision.liftJl
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [hprec, hiof']; rfl
  constructor
  · rw [hsp]
    change 0 < h.toRat.2 ∧ 0 < lo.toRat.2 ∧
      h.toRat.1 * (lo.toRat.2 : Int) + lo.toRat.1 * (h.toRat.2 : Int) = i.val * ((h.toRat.2 * lo.toRat.2 : Nat) : Int)
    refine ⟨toRat_den_pos h hh_rat.1, toRat_den_pos lo hlo_ex.1, ?_⟩
    rw [hh_rat.2, hlo_ex.2, Int.natCast_mul]
    have h1 : h.truncVal * (h.toRat.2 : Int) * (lo.toRat.2 : Int) =
        h.truncVal * ((h.toRat.2 : Int) * (lo.toRat.2 : Int)) := by ac_rfl
    have h2 : (i.val - h.truncVal) * (lo.toRat.2 : Int) * (h.toRat.2 : Int) =
        (i.val - h.truncVal) * ((h.toRat.2 : Int) * (lo.toRat.2 : Int)) := by ac_rfl
    rw [h1, h2, ← Int.add_mul]
    congr 1; omega
  · let ch := JuliaLean.base.float.add_IEEEFloat h lo
    let cd := JuliaLean.base.float.sub_IEEEFloat h ch
    let cl := JuliaLean.base.float.add_IEEEFloat cd lo
    have hch := add_exact_int_f64 hh_rat.1 hlo_ex.1 hh_rat.2 hlo_ex.2 (by omega)
    have hch_val : ch.toRat.1 = i.val * (ch.toRat.2 : Int) := by
      simpa only [show h.truncVal + (i.val - h.truncVal) = i.val by omega] using hch.2
    have hcd := sub_exact_int_f64 hh_rat.1 hch.1 hh_rat.2 hch_val (by omega)
    have hcl := add_exact_int_f64 hcd.1 hlo_ex.1 hcd.2 hlo_ex.2 (by omega)
    have hcl_val : cl.toRat.1 = 0 := by
      simpa only [show h.truncVal - i.val + (i.val - h.truncVal) = 0 by omega, Int.zero_mul] using hcl.2
    refine ⟨⟨ch, cl⟩, ?_, ?_⟩
    · unfold tpFromIntegerF64 tpFromInteger splitprec JuliaLean.base.twiceprecision.liftJl
      dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, f64Arithmetic, fvArithmetic]
      rw [hprec, hiof']; rfl
    · change 0 < ch.toRat.2 ∧ 0 < cl.toRat.2 ∧
        ch.toRat.1 * (cl.toRat.2 : Int) + cl.toRat.1 * (ch.toRat.2 : Int) = i.val * ((ch.toRat.2 * cl.toRat.2 : Nat) : Int)
      refine ⟨toRat_den_pos ch hch.1, toRat_den_pos cl hcl.1, ?_⟩
      rw [hch_val, hcl_val, Int.zero_mul, Int.add_zero, Int.natCast_mul]
      ac_rfl

private theorem tpFromIntegerF64_f64AbsLe {t : IntTy} (i : JInt t) {p : Nat} (hp : p ≤ 1010)
    (hi : i.val.natAbs ≤ 2 ^ p) (tp : TwicePrecision F64)
    (htp : tpFromIntegerF64 i = .ok tp) (hs : t.signed = true := by decide) :
    f64AbsLe tp.hi (2 ^ (p + 2)) ∧ f64AbsLe tp.lo (2 ^ (p + 4)) := by
  unfold tpFromIntegerF64 tpFromInteger splitprec JuliaLean.base.twiceprecision.liftJl at htp
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at htp
  have hprec : ((cldNat (JuliaLean.base.float.precision_Type_default .f64).val.toNat 2 : Nat) : Int) = 27 := by decide
  rw [hprec] at htp
  cases hio : JuliaLean.base.float.intOfFloat t
      (truncbitsIEEE bitOps64 (JuliaLean.base.float.floatOfInt .f64 i)
        (JuliaLean.base.int.lit .i64 27)) with
  | error e => simp [hio] at htp
  | ok ihi =>
    simp [hio] at htp
    have hf : f64AbsLe (JuliaLean.base.float.floatOfInt .f64 i) (2 ^ p) := by
      rw [JuliaLean.Proofs.base.float.floatOfInt_roundRat .f64 i]
      exact roundRat_f64AbsLe_pow2 i.val 1 false p (by decide) (by omega) (by simpa using hi)
    let y : F64 := truncbitsF64 (JuliaLean.base.float.floatOfInt .f64 i) (JuliaLean.base.int.lit .i64 27)
    have hhi : f64AbsLe y (2 ^ p) := truncbitsF64_f64AbsLe _ _ hf
    have hio' : JuliaLean.base.float.intOfFloat t y = .ok ihi := hio
    rw [JuliaLean.Proofs.base.float.TruncProofs.intOfFloat_eq .f64 t _] at hio'
    split at hio'
    · rename_i hcond
      have hihi_eq := Except.ok.inj hio'
      have htr : y.truncVal.natAbs ≤ 2 ^ p := by
        unfold Fl.truncVal
        have hden := toRat_den_pos y hhi.1
        have h1 : y.toRat.1.natAbs / y.toRat.2 ≤ 2 ^ p := by
          have := Nat.div_le_div_right (c := y.toRat.2) hhi.2
          rwa [Nat.mul_div_cancel _ hden] at this
        rw [Int.natAbs_tdiv, Int.natAbs_natCast]; exact h1
      have hrem : (JuliaLean.base.int.sub i ihi).val.natAbs ≤ 2 ^ (p + 1) := by
        have hsubv : (JuliaLean.base.int.sub i ihi).val = wrapInt t (i.val - ihi.val) :=
          sub_int_val i ihi
        have htr_in : t.min ≤ y.truncVal ∧ y.truncVal ≤ t.max := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.2
        have hiv : ihi.val = y.truncVal := by
          rw [← hihi_eq]; exact wrapInt_of_inRange t _ htr_in
        by_cases hwrap : t.min ≤ i.val - ihi.val ∧ i.val - ihi.val ≤ t.max
        · rw [hsubv, wrapInt_of_inRange t _ hwrap, hiv, Nat.pow_succ]; omega
        · have h1 := (JuliaLean.base.int.sub i ihi).property
          have htb : (JuliaLean.base.int.sub i ihi).val.natAbs ≤ (i.val - ihi.val).natAbs := by
            simp only [IntTy.min, IntTy.max, hs, ite_true] at h1 hwrap; omega
          rw [hiv] at htb; rw [Nat.pow_succ]; omega
      have hlo : f64AbsLe (JuliaLean.base.float.floatOfInt .f64 (JuliaLean.base.int.sub i ihi)) (2 ^ (p + 1)) := by
        rw [JuliaLean.Proofs.base.float.floatOfInt_roundRat .f64 _]
        exact roundRat_f64AbsLe_pow2 _ 1 false (p + 1) (by decide) (by omega) (by simpa using hrem)
      have hhi' : f64AbsLe y (2 ^ (p + 1)) :=
        f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by omega)) hhi
      subst htp
      exact canonicalize2_f64AbsLe (p := p + 1) (by omega) hhi' hlo
    · cases hio'

private theorem tpFromIntegerF64_i128_ok (i : JInt .i128) (hi : i.val.natAbs ≤ 2 ^ 100) :
    ∃ tp, tpFromIntegerF64 i = .ok tp := by
  let f : F64 := JuliaLean.base.float.floatOfInt .f64 i
  have hf_rr : f = Fl.roundRat i.val 1 false := JuliaLean.Proofs.base.float.floatOfInt_roundRat .f64 i
  have hf_int := roundRat_int_isinteger i.val false hi
  rw [← hf_rr] at hf_int
  let h : F64 := truncbitsF64 f (JuliaLean.base.int.lit .i64 27)
  have hh_int := truncbitsF64_27_isinteger f hf_int.1
  have htr : h.truncVal.natAbs ≤ 2 ^ 100 := Nat.le_trans hh_int.2 hf_int.2
  have hh_isint : h.isinteger = true := hh_int.1
  have hiof : JuliaLean.base.float.intOfFloat .i128 h = .ok (JInt.wrap .i128 h.truncVal) := by
    rw [JuliaLean.Proofs.base.float.TruncProofs.intOfFloat_eq .f64 .i128 h]
    have hmin : IntTy.i128.min ≤ h.truncVal := by
      simp [IntTy.min, IntTy.signed, IntTy.bits]; omega
    have hmax : h.truncVal ≤ IntTy.i128.max := by
      simp [IntTy.max, IntTy.signed, IntTy.bits]; omega
    simp [hh_isint, hmin, hmax]
  unfold tpFromIntegerF64 tpFromInteger splitprec JuliaLean.base.twiceprecision.liftJl
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, f64Arithmetic, fvArithmetic]
  have hprec : ((cldNat (JuliaLean.base.float.precision_Type_default .f64).val.toNat 2 : Nat) : Int) = 27 := by decide
  rw [hprec]
  have hiof' : JuliaLean.base.float.intOfFloat .i128
      (truncbitsIEEE bitOps64 (JuliaLean.base.float.floatOfInt .f64 i)
        (JuliaLean.base.int.lit .i64 27)) = .ok (JInt.wrap .i128 h.truncVal) := hiof
  rw [hiof']
  exact ⟨_, rfl⟩

private theorem divTpNumberF64_f64AbsLe {t : IntTy} (x : TwicePrecision F64) (d : JInt t)
    {p : Nat} (hp : p ≤ 400) (hx1 : f64AbsLe x.hi (2 ^ p)) (hx2 : f64AbsLe x.lo (2 ^ p))
    (hd1 : 1 ≤ d.val.natAbs) (hd2 : d.val.natAbs ≤ 2 ^ 53)
    (r : TwicePrecision F64) (hr : divTpNumberF64 x d = .ok r) :
    f64AbsLe r.hi (2 ^ (p + 60)) ∧ f64AbsLe r.lo (2 ^ (p + 60)) := by
  unfold divTpNumberF64 divTpNumber divTpF64 divTpSame tpFromSame at hr
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, f64Arithmetic, fvArithmetic,
    JuliaLean.base.int.ifelse] at hr
  have hr_eq := Except.ok.inj hr
  subst hr_eq
  let y : F64 := JuliaLean.base.float.floatOfInt .f64 d
  have hy_rr : y = Fl.roundRat d.val 1 false := JuliaLean.Proofs.base.float.floatOfInt_roundRat .f64 d
  have hy_ex := IntegerRounding.roundRat_integer_base .f64 d.val false (by change d.val.natAbs ≤ 2 ^ 53; exact hd2)
  rw [← hy_rr] at hy_ex
  have hy_ge1 : y.toRat.2 ≤ y.toRat.1.natAbs := by
    rw [hy_ex.2, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left _ hd1
  have hy_bd : f64AbsLe y (2 ^ 53) := by
    refine ⟨hy_ex.1, ?_⟩
    rw [hy_ex.2, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_right _ hd2
  let hi := JuliaLean.base.float.div_IEEEFloat x.hi y
  have hhi : f64AbsLe hi (2 ^ p) := div_f64AbsLe_pow2 (by omega) hx1 hy_ex.1 hy_ge1
  have hmul := mul12_f64AbsLe (p := p) (q := 53) (by omega) hhi hy_bd
  have hs1 := sub_f64AbsLe_pow2 (p := p + 53) (by omega)
    (f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by omega)) hx1) hmul.1
  have hs2 := sub_f64AbsLe_pow2 (p := p + 54) (by omega) hs1 hmul.2
  have ha1 := add_f64AbsLe_pow2 (p := p + 55) (by omega) hs2
    (f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by omega)) hx2)
  have hm0 := mul_f64AbsLe_pow2 (p := p) (q := 0) (by omega) hhi
    (f64AbsLe_mono (by decide : 0 ≤ 2 ^ 0) f64AbsLe_zero_float)
  have hs3 := sub_f64AbsLe_pow2 (p := p + 56) (by omega) ha1
    (f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by omega)) hm0)
  have hlo := div_f64AbsLe_pow2 (p := p + 57) (by omega) hs3 hy_ex.1 hy_ge1
  have hcan := canonicalize2_f64AbsLe (p := p + 57) (by omega)
    (f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by omega)) hhi) hlo
  split
  · exact ⟨f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by omega)) hhi,
      f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by omega)) hhi⟩
  · exact ⟨f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by omega)) hcan.1, hcan.2⟩

private theorem tpRatioF64_f64AbsLe {t : IntTy} (n d : JInt t) {p : Nat} (hp : p ≤ 300)
    (hn : n.val.natAbs ≤ 2 ^ p) (hd1 : 1 ≤ d.val.natAbs) (hd2 : d.val.natAbs ≤ 2 ^ 53)
    (r : TwicePrecision F64) (hr : tpRatioF64 (n, d) = .ok r) (hs : t.signed = true := by decide) :
    f64AbsLe r.hi (2 ^ (p + 64)) ∧ f64AbsLe r.lo (2 ^ (p + 64)) := by
  unfold tpRatioF64 tpRatio at hr
  dsimp only [Bind.bind, Except.bind] at hr
  cases htp : tpFromIntegerF64 n with
  | error e => simp [htp] at hr
  | ok tp =>
    simp [htp] at hr
    have hbd := tpFromIntegerF64_f64AbsLe n (by omega) hn tp htp hs
    exact divTpNumberF64_f64AbsLe tp d (p := p + 4) (by omega)
      (f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by omega)) hbd.1) hbd.2 hd1 hd2 r hr

private theorem twiceprecisionTPF64_f64AbsLe (x : TwicePrecision F64) (nb : JInt .i64)
    {p : Nat} (hp : p ≤ 1015) (hx1 : f64AbsLe x.hi (2 ^ p)) (hx2 : f64AbsLe x.lo (2 ^ p)) :
    let r := twiceprecisionTPF64 x nb
    f64AbsLe r.hi (2 ^ p) ∧ f64AbsLe r.lo (2 ^ (p + 2)) := by
  unfold twiceprecisionTPF64 twiceprecisionTP
  dsimp only [f64Arithmetic, fvArithmetic]
  have htr : f64AbsLe (truncbitsF64 x.hi nb) (2 ^ p) := truncbitsF64_f64AbsLe x.hi nb hx1
  have hsub := sub_f64AbsLe_pow2 (by omega) hx1 htr
  have hadd := add_f64AbsLe_pow2 (by omega) hsub
    (f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by omega)) hx2)
  exact ⟨htr, hadd⟩

private theorem list_range_find?_props (w : Nat) (p : Nat → Bool) :
    ∀ k, (List.range w).find? p = some k → k < w ∧ p k = true ∧ ∀ j < k, p j = false := by
  intro k hk
  have hiff := List.find?_eq_some_iff_append.mp hk
  obtain ⟨hpk, xs, ys, hr, hprev⟩ := hiff
  have hmem : k ∈ List.range w := by rw [hr]; simp
  have hkw : k < w := List.mem_range.mp hmem
  refine ⟨hkw, hpk, ?_⟩
  intro j hjk
  have hxs_len : xs.length = k := by
    have hget := congrArg (fun l => l[xs.length]?) hr
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hget
    have hlt : xs.length < w := by
      have hlen := congrArg List.length hr
      simp at hlen; omega
    rw [List.getElem?_range hlt] at hget
    exact Option.some.inj hget
  have hjxs : j ∈ xs := by
    have hget := congrArg (fun l => l[j]?) hr
    rw [List.getElem?_range (Nat.lt_trans hjk hkw),
      List.getElem?_append_left (by omega)] at hget
    exact List.mem_of_getElem? hget.symm
  exact Bool.eq_false_iff.mpr (by simpa using hprev j hjxs)

private theorem cttz_i64_props (x : JInt .i64) (hx : x.val ≠ 0) :
    let a := (JuliaLean.C.fromJInt x).toNat
    let z := (JuliaLean.base.int.cttz_int x).val.toNat
    z < 64 ∧ a / 2 ^ z % 2 = 1 ∧ 2 ^ z ∣ a := by
  dsimp only
  let a := (JuliaLean.C.fromJInt x).toNat
  have ha_lt : a < 2 ^ 64 := (JuliaLean.C.fromJInt x).isLt
  have ha_ne : a ≠ 0 := by
    intro h0
    have hxprop := x.property
    simp only [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, ↓reduceIte] at hxprop
    have ha_def : a = (x.val % (2 ^ 64 : Int)).toNat := by
      simp only [a, JuliaLean.C.fromJInt, IntTy.bits, BitVec.toNat_ofInt]; rfl
    omega
  have hex : ∃ i ∈ List.range 64, (a / 2 ^ i % 2 == 1) = true := by
    exact Classical.byContradiction fun hall => by
      have ha0 : a = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.zero_testBit]
        by_cases hi : i < 64
        · have hni : (a / 2 ^ i % 2 == 1) ≠ true := fun hp => hall ⟨i, List.mem_range.mpr hi, hp⟩
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, bne_iff_ne, ne_eq,
            beq_iff_eq] at hni ⊢
          rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ i) with h | h <;> simp_all
        · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha_lt (Nat.pow_le_pow_right (by decide) (by omega)))
      exact ha_ne ha0
  cases hfind : (List.range 64).find? (fun i => a / 2 ^ i % 2 == 1) with
  | none =>
    obtain ⟨i, hi, hp⟩ := hex
    exact absurd (List.find?_eq_none.mp hfind i hi) (by simp [hp])
  | some k =>
    obtain ⟨hk, hpk, hprev⟩ := list_range_find?_props 64 _ k hfind
    have hz_eq : (JuliaLean.base.int.cttz_int x).val.toNat = k := by
      unfold JuliaLean.base.int.cttz_int JuliaLean.C.jlCttzInt
      change (JuliaLean.C.toJInt .i64 (BitVec.ofNat IntTy.i64.bits (((List.range 64).find?
        (fun i => a / 2 ^ i % 2 == 1)).getD 64))).val.toNat = k
      rw [hfind, Option.getD_some]
      have hbv : BitVec.ofNat IntTy.i64.bits k = BitVec.ofInt IntTy.i64.bits (k : Int) := by
        apply BitVec.eq_of_toNat_eq
        simp [IntTy.bits, BitVec.toNat_ofInt, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
      rw [hbv, toJInt_ofInt_val .i64, wrapInt_of_inRange .i64 _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)]
      omega
    rw [hz_eq]
    refine ⟨hk, by simpa only [beq_iff_eq] using hpk, ?_⟩
    apply Nat.dvd_of_mod_eq_zero
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit, Nat.testBit_mod_two_pow]
    by_cases hjk : j < k
    · simp only [hjk, decide_true, Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow,
        bne_eq_false_iff_eq]
      rw [Nat.and_comm, Nat.and_one_is_mod]
      have hj0 := hprev j hjk
      simp only [beq_eq_false_iff_ne, ne_eq] at hj0
      change a / 2 ^ j % 2 = 0
      rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ j) with h | h
      · exact h
      · exact absurd h hj0
    · simp [hjk]

private theorem cttz_i64_dvd_natAbs (x : JInt .i64) (hx : x.val ≠ 0) :
    let z := (JuliaLean.base.int.cttz_int x).val.toNat
    z < 64 ∧ 2 ^ z ∣ x.val.natAbs := by
  dsimp only
  obtain ⟨hz, _, hdvd⟩ := cttz_i64_props x hx
  refine ⟨hz, ?_⟩
  have h2z : 2 ^ (JuliaLean.base.int.cttz_int x).val.toNat ∣ 2 ^ 64 :=
    Nat.pow_dvd_pow 2 (by omega)
  have hxprop := x.property
  simp only [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, ↓reduceIte] at hxprop
  have ha_def : (JuliaLean.C.fromJInt x).toNat = (x.val % (2 ^ 64 : Int)).toNat := by
    simp only [JuliaLean.C.fromJInt, IntTy.bits, BitVec.toNat_ofInt]; rfl
  rw [ha_def] at hdvd
  by_cases hpos : 0 ≤ x.val
  · have hmod : (x.val % (2 ^ 64 : Int)).toNat = x.val.natAbs := by omega
    rwa [hmod] at hdvd
  · have hmod : (x.val % (2 ^ 64 : Int)).toNat = 2 ^ 64 - x.val.natAbs := by omega
    rw [hmod] at hdvd
    have hsub := Nat.dvd_sub h2z hdvd
    have hle : x.val.natAbs ≤ 2 ^ 64 := by omega
    rwa [Nat.sub_sub_self hle] at hsub

private theorem shr_i64_val (x : JInt .i64) (k : Nat) (hk : k < 64) :
    (JuliaLean.base.int.shr_Int x (JuliaLean.base.int.lit .i64 k)).val =
      x.val / (2 ^ k : Nat) := by
  have hk_lit : (JuliaLean.base.int.lit .i64 k).val = (k : Int) :=
    wrapInt_of_inRange .i64 _ (by change -9223372036854775808 ≤ (k : Int) ∧ (k : Int) ≤ 9223372036854775807; omega)
  have hsh := (JuliaLean.Proofs.base.int.shiftIntCount_proven .i64 x (JuliaLean.base.int.lit .i64 k)).1
  simp only [hk_lit, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at hsh
  have hpow : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by
    rw [Int.natCast_pow]; rfl
  rw [hpow]
  exact hsh

private theorem shl_i64_val (x : JInt .i64) (k : Nat) (hk : k < 64)
    (h0 : 0 ≤ x.val) (hbd : x.val * (2 ^ k : Nat) < 2 ^ 63) :
    (JuliaLean.base.int.shl_int x (JuliaLean.base.int.lit .i64 k)).val =
      x.val * (2 ^ k : Nat) := by
  have hk_lit : (JuliaLean.base.int.lit .i64 k).val = (k : Int) :=
    wrapInt_of_inRange .i64 _ (by change -9223372036854775808 ≤ (k : Int) ∧ (k : Int) ≤ 9223372036854775807; omega)
  have hpat : JuliaLean.Proofs.base.int.pattern (JuliaLean.base.int.lit .i64 k) = k := by
    unfold JuliaLean.Proofs.base.int.pattern
    rw [hk_lit, Int.emod_eq_of_lt (Int.natCast_nonneg k) (by change (k : Int) < 18446744073709551616; omega), Int.toNat_natCast]
  have hpow : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := by
    rw [Int.natCast_pow]; rfl
  rw [JuliaLean.Proofs.base.int.shl_int_val, hpat, hpow]
  have hnn : 0 ≤ x.val * ((2 ^ k : Nat) : Int) := Int.mul_nonneg h0 (Int.natCast_nonneg _)
  exact wrapInt_of_inRange .i64 _ (by
    change -9223372036854775808 ≤ x.val * ((2 ^ k : Nat) : Int) ∧
      x.val * ((2 ^ k : Nat) : Int) ≤ 9223372036854775807
    omega)

private theorem jmax_i64_val (x y : JInt .i64) :
    (JuliaLean.base.int.jmax x y).val = max x.val y.val := by
  unfold JuliaLean.base.int.jmax JuliaLean.base.int.ifelse
  simp only [↓reduceIte, JuliaLean.Proofs.base.int.remT_val, JuliaLean.Proofs.base.int.lt_eq]
  change wrapInt .i64 (if decide (y.val < x.val) = true then x else JuliaLean.base.int.remT .i64 y).val =
    max x.val y.val
  by_cases hlt : y.val < x.val
  · simp only [hlt, decide_true, ↓reduceIte, JuliaLean.Proofs.base.int.wrapInt_val]
    omega
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
      JuliaLean.Proofs.base.int.remT_val, JuliaLean.Proofs.base.int.wrapInt_val]
    omega

private theorem minBits_i64_val (x y : JInt .i64) :
    (JuliaLean.base.intfuncs.minBits x y).val = min x.val y.val := by
  unfold JuliaLean.base.intfuncs.minBits JuliaLean.base.operators.min JuliaLean.base.int.ifelse
  rw [ltSame_i64]
  by_cases hlt : y.val < x.val
  · simp only [hlt, decide_true, ↓reduceIte]; omega
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private theorem sub_i64_val_of_30 (x y : JInt .i64)
    (hx1 : 0 < x.val) (hx2 : x.val ≤ 2 ^ 30) (hy1 : 0 < y.val) (hy2 : y.val ≤ 2 ^ 30) :
    (JuliaLean.base.int.sub x y).val = x.val - y.val := by
  rw [sub_int_val]
  exact wrapInt_of_inRange .i64 _ (by
    change -9223372036854775808 ≤ x.val - y.val ∧ x.val - y.val ≤ 9223372036854775807
    omega)

private theorem binaryGcdLoop_zero_i64 (n : Nat) (a b : JInt .i64) (za : Nat) (ha : a.val = 0) :
    JuliaLean.base.intfuncs.binaryGcdLoop (n + 1) a b za = b := by
  conv =>
    lhs
    unfold JuliaLean.base.intfuncs.binaryGcdLoop
    simp only [ha, ↓reduceIte]

private theorem binaryGcdLoop_succ_i64 (n : Nat) (a b : JInt .i64) (za : Nat) (ha : a.val ≠ 0) :
    JuliaLean.base.intfuncs.binaryGcdLoop (n + 1) a b za =
      JuliaLean.base.intfuncs.binaryGcdLoop n
        (JuliaLean.base.int.abs (JuliaLean.base.int.sub (JuliaLean.base.int.shr_Int a (JuliaLean.base.int.lit .i64 za)) b))
        (JuliaLean.base.intfuncs.minBits (JuliaLean.base.int.shr_Int a (JuliaLean.base.int.lit .i64 za)) b)
        (JuliaLean.base.int.cttz_int (JuliaLean.base.int.sub (JuliaLean.base.int.shr_Int a (JuliaLean.base.int.lit .i64 za)) b)).val.toNat := by
  have hs : IntTy.i64.signed = true := rfl
  conv =>
    lhs
    unfold JuliaLean.base.intfuncs.binaryGcdLoop
    simp only [ha, hs, ↓reduceIte, JuliaLean.base.intfuncs.absdiff_Signed]

private theorem div_pow2_pos_of_dvd (av : Int) (za : Nat)
    (h0 : 0 ≤ av) (hne : av ≠ 0) (hdvd : 2 ^ za ∣ av.natAbs) :
    0 < av / (2 ^ za : Nat) := by
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 0 < k := by
    cases k with
    | zero => simp at hk; omega
    | succ _ => exact Nat.succ_pos _
  have haeq : av = ((2 ^ za * k : Nat) : Int) := by
    have : av = (av.natAbs : Int) := by omega
    rw [this, hk]
  have hp0 : ((2 ^ za : Nat) : Int) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos za))
  rw [haeq, Int.natCast_mul, Int.mul_ediv_cancel_left _ hp0]
  exact Int.natCast_pos.mpr hkpos

private theorem binaryGcdLoop_i64_bounds :
    ∀ (n : Nat) (a b : JInt .i64) (za : Nat) (B : Nat),
      0 ≤ a.val → a.val ≤ 2 ^ 30 →
      (a.val ≠ 0 → za < 64 ∧ 2 ^ za ∣ a.val.natAbs) →
      0 < b.val → b.val ≤ B → B ≤ 2 ^ 30 →
      0 < (JuliaLean.base.intfuncs.binaryGcdLoop n a b za).val ∧
      (JuliaLean.base.intfuncs.binaryGcdLoop n a b za).val ≤ B := by
  intro n
  induction n with
  | zero =>
    intro a b za B _ _ _ hb1 hb2 _
    exact ⟨hb1, hb2⟩
  | succ n ih =>
    intro a b za B ha0 haB hza hb1 hb2 hB
    by_cases ha : a.val = 0
    · rw [binaryGcdLoop_zero_i64 n a b za ha]
      exact ⟨hb1, hb2⟩
    · rw [binaryGcdLoop_succ_i64 n a b za ha]
      obtain ⟨hza_lt, hza_dvd⟩ := hza ha
      have hstep : ∀ (a' d absd mb : JInt .i64) (za' : Nat),
          a'.val = a.val / (2 ^ za : Nat) →
          d.val = a'.val - b.val →
          absd.val = (d.val.natAbs : Int) →
          mb.val = min a'.val b.val →
          (d.val ≠ 0 → za' < 64 ∧ 2 ^ za' ∣ d.val.natAbs) →
          0 < (JuliaLean.base.intfuncs.binaryGcdLoop n absd mb za').val ∧
          (JuliaLean.base.intfuncs.binaryGcdLoop n absd mb za').val ≤ B := by
        intro a' d absd mb za' ha'_val0 hd_val0 habsd_val0 hmb_val0 hcttz
        have ha'_pos : 0 < a'.val := by
          rw [ha'_val0]
          exact div_pow2_pos_of_dvd a.val za ha0 ha hza_dvd
        have ha'_le : a'.val ≤ 2 ^ 30 := by
          rw [ha'_val0]
          have : a.val / (2 ^ za : Nat) ≤ a.val := Int.ediv_le_self ((2 ^ za : Nat) : Int) ha0
          omega
        exact ih absd mb za' B
          (by rw [habsd_val0]; exact Int.natCast_nonneg _)
          (by rw [habsd_val0, hd_val0]; omega)
          (by intro hne
              have hdne : d.val ≠ 0 := by rw [habsd_val0] at hne; omega
              have hc := hcttz hdne
              exact ⟨hc.1, by rw [habsd_val0, Int.natAbs_natCast]; exact hc.2⟩)
          (by rw [hmb_val0]; omega)
          (by rw [hmb_val0]; omega)
          hB
      have ha'_val : (JuliaLean.base.int.shr_Int a (JuliaLean.base.int.lit .i64 za)).val =
          a.val / (2 ^ za : Nat) := shr_i64_val a za hza_lt
      have ha'_pos : 0 < (JuliaLean.base.int.shr_Int a (JuliaLean.base.int.lit .i64 za)).val := by
        rw [ha'_val]; exact div_pow2_pos_of_dvd a.val za ha0 ha hza_dvd
      have ha'_le : (JuliaLean.base.int.shr_Int a (JuliaLean.base.int.lit .i64 za)).val ≤ 2 ^ 30 := by
        rw [ha'_val]
        have : a.val / (2 ^ za : Nat) ≤ a.val := Int.ediv_le_self ((2 ^ za : Nat) : Int) ha0
        omega
      have hb_le30 : b.val ≤ 2 ^ 30 := by omega
      have hd_val : (JuliaLean.base.int.sub (JuliaLean.base.int.shr_Int a (JuliaLean.base.int.lit .i64 za)) b).val =
          (JuliaLean.base.int.shr_Int a (JuliaLean.base.int.lit .i64 za)).val - b.val :=
        sub_i64_val_of_30 _ b ha'_pos ha'_le hb1 hb_le30
      have hd_abs_le : (JuliaLean.base.int.sub (JuliaLean.base.int.shr_Int a (JuliaLean.base.int.lit .i64 za)) b).val.natAbs ≤ 2 ^ 49 := by
        have haux : ∀ x y : Int, 0 < x → x ≤ 2 ^ 30 → 0 < y → y ≤ 2 ^ 30 → (x - y).natAbs ≤ 2 ^ 49 := by
          intro x y _ _ _ _; omega
        rw [hd_val]
        exact haux _ _ ha'_pos ha'_le hb1 hb_le30
      exact hstep _ _ _ _ _
        ha'_val
        hd_val
        (abs_i64_val _ hd_abs_le)
        (minBits_i64_val _ b)
        (cttz_i64_dvd_natAbs _)

private theorem gcd_BitInteger_i64_bounds (a b : JInt .i64)
    (ha1 : 0 < a.val.natAbs) (ha2 : a.val.natAbs ≤ 2 ^ 24)
    (hb1 : 0 < b.val.natAbs) (hb2 : b.val.natAbs ≤ 2 ^ 24) :
    ∃ g, JuliaLean.base.intfuncs.gcd_BitInteger a b = .ok g ∧
      0 < g.val ∧ g.val ≤ b.val.natAbs := by
  have ha0 : a.val ≠ 0 := by omega
  have hb0 : b.val ≠ 0 := by omega
  have hnotmin : ¬ (IntTy.i64.signed = true ∧ a.val = IntTy.i64.min) := by
    change ¬ (true = true ∧ a.val = -9223372036854775808); omega
  unfold JuliaLean.base.intfuncs.gcd_BitInteger
  simp only [ha0, hb0, hnotmin, ↓reduceDIte]
  refine ⟨_, rfl, ?_⟩
  unfold JuliaLean.base.intfuncs.binaryGcd
  dsimp only
  have hza_lt : (JuliaLean.base.int.cttz_int a).val.toNat < 64 := (cttz_i64_dvd_natAbs a ha0).1
  have hza_dvd : 2 ^ (JuliaLean.base.int.cttz_int a).val.toNat ∣ a.val.natAbs := (cttz_i64_dvd_natAbs a ha0).2
  have hzb_lt : (JuliaLean.base.int.cttz_int b).val.toNat < 64 := (cttz_i64_dvd_natAbs b hb0).1
  have hzb_dvd : 2 ^ (JuliaLean.base.int.cttz_int b).val.toNat ∣ b.val.natAbs := (cttz_i64_dvd_natAbs b hb0).2
  have hdiv_abs : ∀ (zb : Nat), 2 ^ zb ∣ b.val.natAbs →
      (b.val / (2 ^ zb : Nat)).natAbs = b.val.natAbs / 2 ^ zb ∧ 0 < b.val.natAbs / 2 ^ zb := by
    intro zb hzd
    obtain ⟨m, hm⟩ := hzd
    have hmpos : 0 < m := by
      cases m with
      | zero => simp at hm; omega
      | succ _ => exact Nat.succ_pos _
    have hpos_div : 0 < b.val.natAbs / 2 ^ zb := by
      rw [hm, Nat.mul_div_cancel_left _ (Nat.two_pow_pos zb)]; exact hmpos
    refine ⟨?_, hpos_div⟩
    have hp0 : ((2 ^ zb : Nat) : Int) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos zb))
    by_cases hbn : 0 ≤ b.val
    · have hbeq : b.val = ((2 ^ zb * m : Nat) : Int) := by
        have : b.val = (b.val.natAbs : Int) := by omega
        rw [this, hm]
      rw [hbeq, Int.natCast_mul, Int.mul_ediv_cancel_left _ hp0, Int.natAbs_natCast,
        ← Int.natCast_mul, Int.natAbs_natCast, Nat.mul_div_cancel_left _ (Nat.two_pow_pos zb)]
    · have hbeq : b.val = -((2 ^ zb * m : Nat) : Int) := by
        have : b.val = -(b.val.natAbs : Int) := by omega
        rw [this, hm]
      rw [hbeq, Int.natCast_mul, Int.mul_comm ((2 ^ zb : Nat) : Int) (m : Int),
        ← Int.neg_mul, Int.mul_ediv_cancel _ hp0, Int.natAbs_neg, Int.natAbs_natCast,
        Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast,
        Nat.mul_div_cancel _ (Nat.two_pow_pos zb)]
  have haux : ∀ (za zb : Nat) (bout : JInt .i64),
      za < 64 → zb < 64 →
      0 < bout.val → bout.val ≤ ((b.val.natAbs / 2 ^ zb : Nat) : Int) →
      0 < (JuliaLean.base.int.remT .i64 (JuliaLean.base.int.shl_int bout (JuliaLean.base.int.lit .i64 ((min za zb : Nat) : Int)))).val ∧
      (JuliaLean.base.int.remT .i64 (JuliaLean.base.int.shl_int bout (JuliaLean.base.int.lit .i64 ((min za zb : Nat) : Int)))).val ≤ b.val.natAbs := by
    intro za zb bout _ hzb' hloop1 hloop2
    have hk_le_zb : min za zb ≤ zb := Nat.min_le_right za zb
    have hmul_le : bout.val * ((2 ^ (min za zb) : Nat) : Int) ≤ (b.val.natAbs : Int) := by
      have hpow : (2 ^ (min za zb) : Nat) ≤ 2 ^ zb := Nat.pow_le_pow_right (by decide) hk_le_zb
      have hbt : bout.val.toNat ≤ b.val.natAbs / 2 ^ zb :=
        Int.ofNat_le.mp (by rw [Int.toNat_of_nonneg (Int.le_of_lt hloop1)]; exact hloop2)
      have h1 : bout.val.toNat * 2 ^ (min za zb) ≤ (b.val.natAbs / 2 ^ zb) * 2 ^ zb :=
        Nat.mul_le_mul hbt hpow
      have h2 : (b.val.natAbs / 2 ^ zb) * 2 ^ zb ≤ b.val.natAbs := Nat.div_mul_le_self _ _
      have h3 : ((bout.val.toNat * 2 ^ (min za zb) : Nat) : Int) ≤ (b.val.natAbs : Int) :=
        Int.ofNat_le.mpr (Nat.le_trans h1 h2)
      rw [Int.natCast_mul, Int.toNat_of_nonneg (Int.le_of_lt hloop1)] at h3
      exact h3
    have hshl := shl_i64_val bout (min za zb) (Nat.lt_of_le_of_lt hk_le_zb hzb')
      (Int.le_of_lt hloop1) (Int.lt_of_le_of_lt hmul_le (by omega))
    have hrem : (JuliaLean.base.int.remT .i64
        (JuliaLean.base.int.shl_int bout (JuliaLean.base.int.lit .i64 ((min za zb : Nat) : Int)))).val =
        (JuliaLean.base.int.shl_int bout (JuliaLean.base.int.lit .i64 ((min za zb : Nat) : Int))).val := by
      rw [JuliaLean.Proofs.base.int.remT_val, JuliaLean.Proofs.base.int.wrapInt_val]
    rw [hrem, hshl]
    exact ⟨Int.mul_pos hloop1 (Int.natCast_pos.mpr (Nat.two_pow_pos (min za zb))), hmul_le⟩
  have ha'_val : (JuliaLean.base.int.abs a).val = (a.val.natAbs : Int) := abs_i64_val a (by omega)
  have hb_shr : (JuliaLean.base.int.shr_Int b (JuliaLean.base.int.lit .i64 (JuliaLean.base.int.cttz_int b).val.toNat)).val =
      b.val / (2 ^ (JuliaLean.base.int.cttz_int b).val.toNat : Nat) := shr_i64_val b _ hzb_lt
  have hda := hdiv_abs _ hzb_dvd
  have hb'_val : (JuliaLean.base.int.abs (JuliaLean.base.int.shr_Int b (JuliaLean.base.int.lit .i64 (JuliaLean.base.int.cttz_int b).val.toNat))).val =
      ((b.val.natAbs / 2 ^ (JuliaLean.base.int.cttz_int b).val.toNat : Nat) : Int) := by
    have hle : (JuliaLean.base.int.shr_Int b (JuliaLean.base.int.lit .i64 (JuliaLean.base.int.cttz_int b).val.toNat)).val.natAbs ≤ 2 ^ 49 := by
      rw [hb_shr, hda.1]; exact Nat.le_trans (Nat.div_le_self _ _) (by omega)
    rw [abs_i64_val _ hle, hb_shr, hda.1]
  have hloop0 := binaryGcdLoop_i64_bounds (a.val.natAbs + b.val.natAbs + 1)
    (JuliaLean.base.int.abs a)
    (JuliaLean.base.int.abs (JuliaLean.base.int.shr_Int b (JuliaLean.base.int.lit .i64 (JuliaLean.base.int.cttz_int b).val.toNat)))
    (JuliaLean.base.int.cttz_int a).val.toNat
    (b.val.natAbs / 2 ^ (JuliaLean.base.int.cttz_int b).val.toNat)
    (by rw [ha'_val]; exact Int.natCast_nonneg _)
    (by rw [ha'_val]; omega)
    (by intro _; exact ⟨hza_lt, by rw [ha'_val, Int.natAbs_natCast]; exact hza_dvd⟩)
    (by rw [hb'_val]; exact Int.natCast_pos.mpr hda.2)
    (by rw [hb'_val]; exact Int.le_refl _)
    (Nat.le_trans (Nat.div_le_self _ _) (by omega))
  exact haux _ _ _ hza_lt hzb_lt hloop0.1 hloop0.2

private theorem lcmUncheckedI64_nonzero (a b den : JInt .i64)
    (ha1 : 0 < a.val.natAbs) (ha2 : a.val.natAbs ≤ 2 ^ 24)
    (hb1 : 0 < b.val.natAbs) (hb2 : b.val.natAbs ≤ 2 ^ 24)
    (h : lcmUncheckedI64 a b = .ok den) :
    1 ≤ den.val.natAbs ∧ den.val.natAbs ≤ 2 ^ 48 := by
  unfold lcmUncheckedI64 lcmUnchecked JuliaLean.base.twiceprecision.liftJl at h
  dsimp only [jintOps, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  obtain ⟨g, hg, hg1, hg2⟩ := gcd_BitInteger_i64_bounds a b ha1 ha2 hb1 hb2
  rw [hg] at h
  unfold JuliaLean.base.twiceprecision.liftJl at h
  dsimp only at h
  cases hdiv : JuliaLean.base.int.divSame b g with
  | error e => simp [hdiv] at h
  | ok q =>
    simp [hdiv] at h
    have hden_eq : JuliaLean.base.int.mulSame a q = den := h
    have hqv : q.val = b.val.tdiv g.val := by
      have hcond : ¬ (g.val = 0 ∨ (IntTy.i64.signed = true ∧ b.val = IntTy.i64.min ∧ g.val = -1)) := by
        change ¬ (g.val = 0 ∨ (true = true ∧ b.val = -9223372036854775808 ∧ g.val = -1))
        omega
      simp only [JuliaLean.Proofs.base.int.divSame_eq, hcond, ↓reduceIte] at hdiv
      have hq_ok := Except.ok.inj hdiv
      rw [← hq_ok, JuliaLean.Proofs.base.int.lit_val]
      have htdiv_abs : (b.val.tdiv g.val).natAbs ≤ 2 ^ 24 := by
        rw [Int.natAbs_tdiv]; exact Nat.le_trans (Nat.div_le_self _ _) hb2
      exact wrapInt_of_inRange .i64 _ (by
        change -9223372036854775808 ≤ b.val.tdiv g.val ∧ b.val.tdiv g.val ≤ 9223372036854775807
        omega)
    have hq_abs : 1 ≤ q.val.natAbs ∧ q.val.natAbs ≤ 2 ^ 24 := by
      rw [hqv, Int.natAbs_tdiv]
      refine ⟨?_, Nat.le_trans (Nat.div_le_self _ _) hb2⟩
      have : g.val.natAbs ≤ b.val.natAbs := by omega
      have hgp : 0 < g.val.natAbs := by omega
      exact (Nat.le_div_iff_mul_le hgp).mpr (by simpa using this)
    have hmulv : (JuliaLean.base.int.mulSame a q).val = a.val * q.val := by
      rw [mulSame_val]
      have hab : (a.val * q.val).natAbs ≤ 2 ^ 48 := by
        rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul ha2 hq_abs.2) (by decide)
      exact wrapInt_of_inRange .i64 _ (by
        change -9223372036854775808 ≤ a.val * q.val ∧ a.val * q.val ≤ 9223372036854775807
        omega)
    rw [← hden_eq, hmulv, Int.natAbs_mul]
    exact ⟨Nat.mul_pos ha1 hq_abs.1, Nat.le_trans (Nat.mul_le_mul ha2 hq_abs.2) (by decide)⟩

private theorem unsafeGetindexF64_f64AbsLe (r : SRLF64) (i : JInt .i64)
    (href1 : f64AbsLe r.ref.hi (2 ^ 600)) (href2 : f64AbsLe r.ref.lo (2 ^ 600))
    (hst1 : f64AbsLe r.step.hi (2 ^ 600)) (hst2 : f64AbsLe r.step.lo (2 ^ 600))
    (hu : (i.val - r.offset.val).natAbs ≤ 2 ^ 31) :
    ∃ x, unsafeGetindexF64 r i = .ok x ∧ JuliaLean.base.float.isnan_IEEEFloat x = false := by
  unfold unsafeGetindexF64 unsafeGetindex
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  refine ⟨_, rfl, ?_⟩
  let u := JuliaLean.base.int.sub i r.offset
  have hu_val : u.val = i.val - r.offset.val := by
    rw [sub_int_val]
    exact wrapInt_of_inRange .i64 _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)
  have hfu : f64AbsLe (JuliaLean.base.float.floatOfInt .f64 u) (2 ^ 31) := by
    rw [JuliaLean.Proofs.base.float.floatOfInt_roundRat .f64 u]
    exact roundRat_f64AbsLe_pow2 u.val 1 false 31 (by decide) (by decide) (by rw [hu_val]; simpa using hu)
  have hshi := mul_f64AbsLe_pow2 (p := 31) (q := 600) (by decide) hfu hst1
  have hslo := mul_f64AbsLe_pow2 (p := 31) (q := 600) (by decide) hfu hst2
  have hadd12 := add12_f64AbsLe (p := 631) (by decide)
    (f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by decide)) href1) hshi
  have h1 := add_f64AbsLe_pow2 (p := 631) (by decide) hslo
    (f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by decide)) href2)
  have h2 := add_f64AbsLe_pow2 (p := 634) (by decide) hadd12.2
    (f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by decide)) h1)
  have h3 := add_f64AbsLe_pow2 (p := 635) (by decide)
    (f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by decide)) hadd12.1) h2
  rw [JuliaLean.Proofs.base.float.isnan_IEEEFloat_eq]
  exact DivisionZero.finite_not_nan _ h3.1

private theorem clampI64_bounds (x lo hi : JInt .i64) (hle : lo.val ≤ hi.val) :
    lo.val ≤ (clampI64 x lo hi).val ∧ (clampI64 x lo hi).val ≤ hi.val := by
  unfold clampI64
  rw [ltSame_i64, ltSame_i64]
  by_cases h1 : hi.val < x.val
  · simp [h1]; omega
  · by_cases h2 : x.val < lo.val
    · simp [h1, h2]; omega
    · simp [h1, h2]; omega

private theorem ratF64_natAbs_le (x : F64) (fuel : Nat) (n d : JInt .i64)
    (h : ratF64 x fuel = .ok (n, d)) :
    n.val.natAbs ≤ 2 ^ 24 ∧ d.val.natAbs ≤ 2 ^ 24 := by
  have haux : ∀ (k : Nat) (y : F64) (a b c d0 : JInt .i64),
      a.val.natAbs ≤ 2 ^ 24 → b.val.natAbs ≤ 2 ^ 24 →
      c.val.natAbs ≤ 2 ^ 24 → d0.val.natAbs ≤ 2 ^ 24 →
      ratLoop k f64RatOps x y a b c d0 = .ok (n, d) →
      n.val.natAbs ≤ 2 ^ 24 ∧ d.val.natAbs ≤ 2 ^ 24 := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _ _ _ _ hr; cases hr
    | succ k ih =>
      intro y a b c d0 ha hb hc hd hr
      unfold JuliaLean.base.twiceprecision.ratLoop at hr
      dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, f64RatOps, f64Arithmetic,
        fvArithmetic, jintOps] at hr
      by_cases hle : JuliaLean.base.float.le_IEEEFloat (JuliaLean.base.float.abs_IEEEFloat y)
          (JuliaLean.base.float.floatOfInt .f64 (JuliaLean.base.int.lit .i64 16777216)) = true
      · simp only [hle, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr
        cases htr : JuliaLean.base.twiceprecision.liftJl (JuliaLean.base.float.round_ToZero .i64 y) with
        | error e => simp [htr] at hr
        | ok f =>
          simp [htr] at hr
          have hf_bd : f.val.natAbs ≤ 2 ^ 24 := by
            let bound : F64 := JuliaLean.base.float.floatOfInt .f64 (JuliaLean.base.int.lit .i64 16777216)
            have hbound_abs : f64AbsLe bound (2 ^ 24) := by unfold f64AbsLe; decide
            have hbound_sign : bound.signbit = false := by decide
            have hbound_nan : bound.isnan = false := by decide
            have hbound_inf : bound.isinf = false := by decide
            have habs_sign : (JuliaLean.base.float.abs_IEEEFloat y).signbit = false := abs_signbit_false y
            have habs_mag : (JuliaLean.base.float.abs_IEEEFloat y).magnitude = y.magnitude :=
              abs_IEEEFloat_magnitude y
            have hymag : y.magnitude ≤ bound.magnitude := by
              have hbound_bits : bound.toBits = bound.magnitude := by decide
              have habs_bits : (JuliaLean.base.float.abs_IEEEFloat y).toBits = y.magnitude := by
                rw [abs_IEEEFloat_eq]
                unfold Fl.magnitude Fl.toBits Fl.ofBits
                have hlt : y.bits.val < 2 ^ 64 := y.bits.isLt
                change y.bits.val % 2 ^ 63 % 2 ^ 64 = y.bits.val % 2 ^ 63
                omega
              have hbound_z : bound.iszero = false := by decide
              rw [JuliaLean.Proofs.base.float.le_IEEEFloat_eq] at hle
              change Fl.le (JuliaLean.base.float.abs_IEEEFloat y) bound = true at hle
              unfold Fl.le Fl.lt Fl.eq at hle
              cases hyn : (JuliaLean.base.float.abs_IEEEFloat y).isnan with
              | true => simp [hyn] at hle
              | false =>
                simp only [hyn, hbound_nan, hbound_sign, habs_sign, hbound_z, habs_bits, hbound_bits,
                  Bool.or_false, Bool.and_false, Bool.false_eq_true, Bool.not_false,
                  Bool.true_and, bne_self_eq_false, ↓reduceIte, Bool.or_eq_true,
                  decide_eq_true_eq, beq_iff_eq] at hle
                omega
            have hybd : f64AbsLe y (2 ^ 24) := f64AbsLe_of_magnitude_le hbound_abs hymag
            unfold JuliaLean.base.twiceprecision.liftJl at htr
            cases hrt : JuliaLean.base.float.round_ToZero .i64 y with
            | error e => simp [hrt] at htr
            | ok f' =>
              simp [hrt] at htr
              subst htr
              rw [JuliaLean.Proofs.base.float.TruncProofs.round_ToZero_eq .f64 .i64 y] at hrt
              split at hrt
              · rename_i hcond
                have hf_eq := Except.ok.inj hrt
                have hin : IntTy.i64.min ≤ y.truncVal ∧ y.truncVal ≤ IntTy.i64.max := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.2
                rw [← hf_eq]
                change (wrapInt .i64 y.truncVal).natAbs ≤ 2 ^ 24
                rw [wrapInt_of_inRange .i64 _ hin]
                unfold Fl.truncVal
                have hden := toRat_den_pos y hybd.1
                have h1 : y.toRat.1.natAbs / y.toRat.2 ≤ 2 ^ 24 := by
                  have := Nat.div_le_div_right (c := y.toRat.2) hybd.2
                  rwa [Nat.mul_div_cancel _ hden] at this
                rw [Int.natAbs_tdiv, Int.natAbs_natCast]; exact h1
              · cases hrt
          let a' := JuliaLean.base.int.add (JuliaLean.base.int.mulSame f a) c
          let b' := JuliaLean.base.int.add (JuliaLean.base.int.mulSame f b) d0
          have ha'_val : a'.val = f.val * a.val + c.val := by
            have hmul : (JuliaLean.base.int.mulSame f a).val = f.val * a.val := by
              rw [mulSame_val]
              have : (f.val * a.val).natAbs ≤ 2 ^ 48 := by
                rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul hf_bd ha) (by decide)
              exact wrapInt_of_inRange .i64 _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)
            rw [add_int_val, hmul]
            have : (f.val * a.val).natAbs ≤ 2 ^ 48 := by
              rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul hf_bd ha) (by decide)
            exact wrapInt_of_inRange .i64 _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)
          have hb'_val : b'.val = f.val * b.val + d0.val := by
            have hmul : (JuliaLean.base.int.mulSame f b).val = f.val * b.val := by
              rw [mulSame_val]
              have : (f.val * b.val).natAbs ≤ 2 ^ 48 := by
                rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul hf_bd hb) (by decide)
              exact wrapInt_of_inRange .i64 _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)
            rw [add_int_val, hmul]
            have : (f.val * b.val).natAbs ≤ 2 ^ 48 := by
              rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul hf_bd hb) (by decide)
            exact wrapInt_of_inRange .i64 _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)
          have ha'_small : a'.val.natAbs ≤ 2 ^ 49 := by
            have : (f.val * a.val).natAbs ≤ 2 ^ 48 := by
              rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul hf_bd ha) (by decide)
            rw [ha'_val]; omega
          have hb'_small : b'.val.natAbs ≤ 2 ^ 49 := by
            have : (f.val * b.val).natAbs ≤ 2 ^ 48 := by
              rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul hf_bd hb) (by decide)
            rw [hb'_val]; omega
          split at hr
          · have heq := Except.ok.inj hr
            cases heq; exact ⟨ha, hb⟩
          · rename_i hchk_not
            have hchk : JuliaLean.base.int.leSame
                (JuliaLean.base.int.remT .i64 (JuliaLean.base.int.jmax (JuliaLean.base.int.abs a')
                  (JuliaLean.base.int.abs b')))
                (JuliaLean.base.int.lit .i64 16777216) = true := by
              cases hbv : JuliaLean.base.int.leSame
                  (JuliaLean.base.int.remT .i64 (JuliaLean.base.int.jmax (JuliaLean.base.int.abs a')
                    (JuliaLean.base.int.abs b')))
                  (JuliaLean.base.int.lit .i64 16777216) with
              | true => rfl
              | false => exact absurd (by simp [a', b', hbv]) hchk_not
            rw [leSame_i64] at hchk
            change decide ((JuliaLean.base.int.jmax (JuliaLean.base.int.abs a') (JuliaLean.base.int.abs b')).val ≤
              (JuliaLean.base.int.lit .i64 16777216).val) = true at hchk
            have hlit : (JuliaLean.base.int.lit .i64 16777216).val = 2 ^ 24 := by decide
            rw [hlit] at hchk
            have hjmax : (JuliaLean.base.int.jmax (JuliaLean.base.int.abs a') (JuliaLean.base.int.abs b')).val =
                max (JuliaLean.base.int.abs a').val (JuliaLean.base.int.abs b').val :=
              jmax_i64_val (JuliaLean.base.int.abs a') (JuliaLean.base.int.abs b')
            rw [hjmax, abs_i64_val a' ha'_small, abs_i64_val b' hb'_small] at hchk
            have ha'_24 : a'.val.natAbs ≤ 2 ^ 24 := by simp at hchk; omega
            have hb'_24 : b'.val.natAbs ≤ 2 ^ 24 := by simp at hchk; omega
            by_cases heq_rat : JuliaLean.base.float.eq_IEEEFloat
                (JuliaLean.base.float.div_IEEEFloat (JuliaLean.base.float.floatOfInt .f64 a')
                  (JuliaLean.base.float.floatOfInt .f64 b')) x = true
            · dsimp only [a', b'] at heq_rat
              simp only [heq_rat, ↓reduceIte] at hr
              have heq := Except.ok.inj hr
              cases heq; exact ⟨ha'_24, hb'_24⟩
            · dsimp only [a', b'] at heq_rat
              simp only [heq_rat, ↓reduceIte] at hr
              exact ih _ a' b' a b ha'_24 hb'_24 ha hb hr
      · have hle_f : JuliaLean.base.float.le_IEEEFloat (JuliaLean.base.float.abs_IEEEFloat y)
            (JuliaLean.base.float.floatOfInt .f64 (JuliaLean.base.int.lit .i64 16777216)) = false :=
          Bool.eq_false_iff.mpr hle
        simp only [hle_f, Bool.not_false, ↓reduceIte] at hr
        have heq := Except.ok.inj hr
        cases heq; exact ⟨ha, hb⟩
  exact haux fuel x (JuliaLean.base.int.lit .i64 1) (JuliaLean.base.int.lit .i64 0)
    (JuliaLean.base.int.lit .i64 0) (JuliaLean.base.int.lit .i64 1)
    (by decide) (by decide) (by decide) (by decide) h

theorem StartStepNoNaNReasonable_proven : StartStepNoNaNReasonable := by
  intro a s len i r ha hs hlen hi haf hsf hr hi1 hilen
  rw [JuliaLean.Proofs.base.float.isfinite_IEEEFloat_eq] at haf hsf
  have hlen_bd : len.val.natAbs ≤ 2 ^ 31 := hlen
  have hi_bd : i.val.natAbs ≤ 2 ^ 31 := hi
  unfold rangeStartStepLengthF64 rangeStartStepLength at hr
  dsimp only [f64RangeOps, Bind.bind, Except.bind, Pure.pure, Except.pure, id] at hr
  cases hratA : ratF64 a 100 with
  | error e => simp [hratA] at hr
  | ok pA =>
    rcases pA with ⟨startN, startD⟩
    simp [hratA] at hr
    cases hratS : ratF64 s 100 with
    | error e => simp [hratS] at hr
    | ok pS =>
      rcases pS with ⟨stepN, stepD⟩
      simp [hratS] at hr
      have hfallback : hpFloat64 (.inl a) (.inl s) (JuliaLean.base.int.lit .i64 0) len
          (JuliaLean.base.int.lit .i64 1) = .ok r →
          ∃ x, unsafeGetindexF64 r i = .ok x ∧ JuliaLean.base.float.isnan_IEEEFloat x = false := by
        intro hfb
        unfold hpFloat64 steprangelenHpFloat64 asPartsF64 srlMakeTpF64
          stepRangeLenFromTwicePrecision srlNewF64 at hfb
        dsimp only [tpFromSame, f64Arithmetic, fvArithmetic] at hfb
        split at hfb
        · cases hfb
        · split at hfb
          · have hr_eq := Except.ok.inj hfb
            subst hr_eq
            dsimp only at hilen
            have ha_bd := f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by decide : 511 ≤ 600))
              (f64AbsLe_reasonable a ha haf)
            have hs_bd := f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by decide : 511 ≤ 600))
              (f64AbsLe_reasonable s hs hsf)
            have h0_bd := f64AbsLe_mono (Nat.zero_le (2 ^ 600)) f64AbsLe_zero_float
            have hst_eq : twiceprecisionTPF64 ⟨s, JuliaLean.base.float.zero_float .f64⟩
                (JuliaLean.base.int.lit .i64 0) = ⟨s, JuliaLean.base.float.zero_float .f64⟩ :=
              twiceprecisionTruncPreservesValue_proven.2.1 ⟨s, JuliaLean.base.float.zero_float .f64⟩ hsf rfl
            rw [hst_eq]
            apply unsafeGetindexF64_f64AbsLe _ i ha_bd h0_bd hs_bd h0_bd
            change (i.val - (1 : Int)).natAbs ≤ 2 ^ 31
            omega
          · cases hfb
      split at hr
      · rename_i hrat_cond
        cases hlcm : lcmUncheckedI64 startD stepD with
        | error e => simp [hlcm] at hr
        | ok den =>
          simp [hlcm] at hr
          dsimp only [f64Arithmetic, fvArithmetic, jintOps, Bind.bind, Except.bind, Pure.pure, Except.pure] at hr
          by_cases helig1 :
              JuliaLean.base.float.le_IEEEFloat
                (JuliaLean.base.float.abs_IEEEFloat (JuliaLean.base.float.mul_IEEEFloat (JuliaLean.base.float.floatOfInt .f64 den) a))
                (JuliaLean.base.float.floatOfInt .f64 (JuliaLean.base.int.lit .i64 9007199254740992)) = true ∧
              JuliaLean.base.float.le_IEEEFloat
                (JuliaLean.base.float.abs_IEEEFloat (JuliaLean.base.float.mul_IEEEFloat (JuliaLean.base.float.floatOfInt .f64 den) s))
                (JuliaLean.base.float.floatOfInt .f64 (JuliaLean.base.int.lit .i64 9007199254740992)) = true
          · simp only [helig1, ↓reduceIte] at hr
            cases hrem1 : JuliaLean.base.twiceprecision.liftJl (JuliaLean.base.int.remSame den startD) with
            | error e => simp [hrem1] at hr
            | ok r1 =>
              simp [hrem1] at hr
              by_cases hr1z : JuliaLean.base.int.eqSame r1 (JuliaLean.base.int.lit .i64 0) = false
              · simp only [hr1z, ↓reduceIte] at hr; exact hfallback hr
              · simp only [hr1z, ↓reduceIte] at hr
                cases hrem2 : JuliaLean.base.twiceprecision.liftJl (JuliaLean.base.int.remSame den stepD) with
                | error e => simp [hrem2] at hr
                | ok r2 =>
                  simp [hrem2] at hr
                  by_cases hr2z : JuliaLean.base.int.eqSame r2 (JuliaLean.base.int.lit .i64 0) = true
                  · simp only [hr2z, ↓reduceIte] at hr
                    cases hd1 : JuliaLean.base.twiceprecision.liftJl (JuliaLean.base.int.divSame den startD) with
                    | error e => simp [hd1] at hr
                    | ok q1 =>
                      simp [hd1] at hr
                      cases hd2 : JuliaLean.base.twiceprecision.liftJl (JuliaLean.base.int.divSame den stepD) with
                      | error e => simp [hd2] at hr
                      | ok q2 =>
                        simp [hd2] at hr
                        have hrat_sd : startD.val ≠ 0 ∧ stepD.val ≠ 0 := by
                          simp only [Bool.and_eq_true, Bool.not_eq_true', jintOps, eqSame_eq] at hrat_cond
                          have h1 : startD.val ≠ 0 := by
                            have := hrat_cond.1.1.1
                            change decide (startD.val = 0) = false at this
                            simp at this; exact this
                          have h2 : stepD.val ≠ 0 := by
                            have := hrat_cond.1.1.2
                            change decide (stepD.val = 0) = false at this
                            simp at this; exact this
                          exact ⟨h1, h2⟩
                        have hsdA := (ratF64_natAbs_le a 100 startN startD hratA).2
                        have hsdS := (ratF64_natAbs_le s 100 stepN stepD hratS).2
                        have hden_bd := lcmUncheckedI64_nonzero startD stepD den
                          (by omega) hsdA (by omega) hsdS hlcm
                        have hhp : ∀ (refN stpN : JInt .i64) (nb offset : JInt .i64),
                            hpRatioF64 (refN, den) (stpN, den) nb len offset = .ok r →
                            1 ≤ offset.val → offset.val ≤ max 1 len.val →
                            ∃ x, unsafeGetindexF64 r i = .ok x ∧ JuliaLean.base.float.isnan_IEEEFloat x = false := by
                          intro refN stpN nb offset hhp_ok hoff1 hoff2
                          unfold hpRatioF64 steprangelenHpF64 tpIntegerRatioBitsF64 tpIntegerRatioBits
                            srlMakeTpF64 stepRangeLenFromTwicePrecision srlNewF64 at hhp_ok
                          dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hhp_ok
                          cases hr1 : tpRatioF64 (refN, den) with
                          | error e => simp [hr1] at hhp_ok
                          | ok refTp =>
                            simp [hr1] at hhp_ok
                            cases hr2 : tpRatioF64 (stpN, den) with
                            | error e => simp [hr2] at hhp_ok
                            | ok stpTp =>
                              simp [hr2] at hhp_ok
                              split at hhp_ok
                              · cases hhp_ok
                              · split at hhp_ok
                                · have hr_eq := Except.ok.inj hhp_ok
                                  subst hr_eq
                                  dsimp only at hilen
                                  have hrefN_bd : refN.val.natAbs ≤ 2 ^ 63 := by
                                    have := refN.property; simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at this; omega
                                  have hstpN_bd : stpN.val.natAbs ≤ 2 ^ 63 := by
                                    have := stpN.property; simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at this; omega
                                  have href_bd := tpRatioF64_f64AbsLe refN den (p := 63) (by decide) hrefN_bd hden_bd.1
                                    (Nat.le_trans hden_bd.2 (by decide)) refTp hr1
                                  have hstp_bd := tpRatioF64_f64AbsLe stpN den (p := 63) (by decide) hstpN_bd hden_bd.1
                                    (Nat.le_trans hden_bd.2 (by decide)) stpTp hr2
                                  have hstp_tr := twiceprecisionTPF64_f64AbsLe stpTp nb (p := 127) (by decide)
                                    hstp_bd.1 hstp_bd.2
                                  apply unsafeGetindexF64_f64AbsLe _ i
                                    (f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by decide)) href_bd.1)
                                    (f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by decide)) href_bd.2)
                                    (f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by decide)) hstp_tr.1)
                                    (f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by decide)) hstp_tr.2)
                                  change (i.val - offset.val).natAbs ≤ 2 ^ 31
                                  omega
                                · cases hhp_ok
                        unfold floatrange at hr
                        dsimp only [f64RangeOps, Bind.bind, Except.bind, Pure.pure, Except.pure, id] at hr
                        split at hr
                        · exact hhp _ _ _ _ hr (by decide) (by change (1 : Int) ≤ max 1 len.val; omega)
                        · rename_i hcond_not
                          split at hr
                          · cases hr
                          · rename_i imin0 _
                            have hlen2 : 2 ≤ len.val := by
                              have hlt_false : JuliaLean.base.int.ltSame len
                                  (JuliaLean.base.int.add (JuliaLean.base.int.lit .i64 1) (JuliaLean.base.int.lit .i64 1)) = false := by
                                cases h : JuliaLean.base.int.ltSame len
                                    (JuliaLean.base.int.add (JuliaLean.base.int.lit .i64 1) (JuliaLean.base.int.lit .i64 1))
                                · rfl
                                · exact absurd (by simp [h]) hcond_not
                              rw [ltSame_i64] at hlt_false
                              have h2 : (JuliaLean.base.int.add (JuliaLean.base.int.lit .i64 1) (JuliaLean.base.int.lit .i64 1)).val = 2 := by decide
                              rw [h2] at hlt_false
                              simp at hlt_false; omega
                            have hcl := clampI64_bounds imin0 (JuliaLean.base.int.lit .i64 1) len
                              (by change (1 : Int) ≤ len.val; omega)
                            exact hhp _ _ _ _ hr hcl.1 (by omega)
                  · simp only [hr2z, ↓reduceIte] at hr; exact hfallback hr
          · simp only [helig1, ↓reduceIte] at hr; exact hfallback hr
      · exact hfallback hr

private theorem round_Nearest_llvm_f64AbsLe_i64 (x : F64)
    (hx : f64AbsLe x (3 * 2 ^ 61)) :
    let r := JuliaLean.base.float.round_Nearest_llvm x
    r.isinteger = true ∧ r.truncVal.natAbs ≤ 3 * 2 ^ 61 := by
  dsimp only
  cases hz : x.iszero with
  | true =>
    have hx0 := DivisionZero.iszero_encoding x hz
    have hr : JuliaLean.base.float.round_Nearest_llvm x = Fl.zero x.signbit :=
      (congrArg JuliaLean.base.float.round_Nearest_llvm hx0).trans (DivisionZero.round_zero .f64 x.signbit)
    rw [hr]
    cases x.signbit <;> decide
  | false =>
    have hnan := DivisionZero.finite_not_nan x hx.1
    have hr_eq : JuliaLean.base.float.round_Nearest_llvm x =
        Fl.roundRat (NearestInteger.nearestInt x.toRat.1 x.toRat.2) 1 x.signbit := by
      simp only [JuliaLean.base.float.round_Nearest_llvm, JuliaLean.base.float.rint_llvm,
        JuliaLean.C.jlRintLlvm, JuliaLean.C.unaryFloat, hnan, Bool.and_false,
        Bool.false_eq_true, ite_false, DivisionZero.finish_ieee, JuliaLean.C.roundFloat,
        hx.1, Bool.not_true, hz, Bool.false_or]
      rfl
    have hden := toRat_den_pos x hx.1
    have hni_abs : (NearestInteger.nearestInt x.toRat.1 x.toRat.2).natAbs ≤ 3 * 2 ^ 61 := by
      unfold NearestInteger.nearestInt
      have hq : Fl.roundQuotient x.toRat.1.natAbs x.toRat.2 ≤ 3 * 2 ^ 61 :=
        RationalFinite.roundQuotient_le_of_le x.toRat.1.natAbs x.toRat.2 (3 * 2 ^ 61) hden
          (by simpa only [Nat.mul_comm] using hx.2)
      split <;> simp [hq]
    rw [hr_eq]
    have hbd := roundRat_f64AbsLe_mul_pow2 (NearestInteger.nearestInt x.toRat.1 x.toRat.2) 1
      x.signbit 3 61 (by decide) ⟨by decide, by decide⟩ (by decide) (by simpa using hni_abs)
    have hint := roundRat_int_isinteger (NearestInteger.nearestInt x.toRat.1 x.toRat.2) x.signbit
      (Nat.le_trans hni_abs (by decide))
    refine ⟨hint.1, ?_⟩
    unfold Fl.truncVal
    have hdenr := toRat_den_pos _ hbd.1
    have h1 : (Fl.roundRat (NearestInteger.nearestInt x.toRat.1 x.toRat.2) 1 x.signbit : F64).toRat.1.natAbs /
        (Fl.roundRat (NearestInteger.nearestInt x.toRat.1 x.toRat.2) 1 x.signbit : F64).toRat.2 ≤ 3 * 2 ^ 61 := by
      have := Nat.div_le_div_right (c := (Fl.roundRat (NearestInteger.nearestInt x.toRat.1 x.toRat.2) 1 x.signbit : F64).toRat.2) hbd.2
      rwa [Nat.mul_div_cancel _ hdenr] at this
    rw [Int.natAbs_tdiv, Int.natAbs_natCast]; exact h1

private theorem roundIntF64_ok_of_f64AbsLe (x : F64) (hx : f64AbsLe x (3 * 2 ^ 61)) :
    ∃ m : JInt .i64, roundIntF64 x = .ok m ∧
      m.val = (JuliaLean.base.float.round_Nearest_llvm x).truncVal := by
  have hr := round_Nearest_llvm_f64AbsLe_i64 x hx
  unfold roundIntF64 JuliaLean.base.twiceprecision.liftJl
  rw [JuliaLean.Proofs.base.float.TruncProofs.intOfFloat_eq .f64 .i64 _]
  have hmin : IntTy.i64.min ≤ (JuliaLean.base.float.round_Nearest_llvm x).truncVal := by
    simp [IntTy.min, IntTy.signed, IntTy.bits]; omega
  have hmax : (JuliaLean.base.float.round_Nearest_llvm x).truncVal ≤ IntTy.i64.max := by
    simp [IntTy.max, IntTy.signed, IntTy.bits]; omega
  simp only [hr.1, hmin, hmax, and_self, decide_true, Bool.and_self, ↓reduceIte]
  exact ⟨_, rfl, wrapInt_of_inRange .i64 _ ⟨hmin, hmax⟩⟩

theorem LinspaceIntSucceedsReasonable_proven : LinspaceIntSucceedsReasonable := by
  intro a b len ha hb hlen hne hle2
  have ha_bd : a.val.natAbs ≤ 2 ^ 31 := ha
  have hb_bd : b.val.natAbs ≤ 2 ^ 31 := hb
  have hlen_bd : len.val.natAbs ≤ 2 ^ 31 := hlen
  unfold linspaceIntegerTypeF64 linspaceIntegerType linspaceRationalF64 linspaceRational
  dsimp only [f64RangeOps, jintOps, jintArith, Bind.bind, Except.bind, Pure.pure, Except.pure, id]
  have hlen_nlt : JuliaLean.base.int.ltSame len
      (JuliaLean.base.int.add (JuliaLean.base.int.lit .i64 1) (JuliaLean.base.int.lit .i64 1)) = false := by
    rw [ltSame_i64]
    have h2 : (JuliaLean.base.int.add (JuliaLean.base.int.lit .i64 1) (JuliaLean.base.int.lit .i64 1)).val = 2 := by decide
    rw [h2]; simp; omega
  have hab_neq : JuliaLean.base.int.eqSame a b = false := by
    rw [eqSame_eq]; simp [hne]
  simp only [hlen_nlt, hab_neq, Bool.false_eq_true, ↓reduceIte]
  let fa := JuliaLean.base.float.floatOfInt .f64 a
  let fb := JuliaLean.base.float.floatOfInt .f64 b
  have hfa_ex := IntegerRounding.roundRat_integer_base .f64 a.val false (by change a.val.natAbs ≤ 2 ^ 53; omega)
  rw [← JuliaLean.Proofs.base.float.floatOfInt_roundRat .f64 a] at hfa_ex
  have hfb_ex := IntegerRounding.roundRat_integer_base .f64 b.val false (by change b.val.natAbs ≤ 2 ^ 53; omega)
  rw [← JuliaLean.Proofs.base.float.floatOfInt_roundRat .f64 b] at hfb_ex
  have hdiff := sub_exact_int_f64 hfb_ex.1 hfa_ex.1 hfb_ex.2 hfa_ex.2 (by omega)
  have hdiff_ge1 : (JuliaLean.base.float.sub_IEEEFloat fb fa).toRat.2 ≤
      (JuliaLean.base.float.sub_IEEEFloat fb fa).toRat.1.natAbs := by
    rw [hdiff.2, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hfa_bd : f64AbsLe fa (2 ^ 31) := by
    refine ⟨hfa_ex.1, ?_⟩; rw [hfa_ex.2, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_right _ ha_bd
  have htmin := div_f64AbsLe_pow2 (p := 31) (by decide) (neg_f64AbsLe hfa_bd) hdiff.1 hdiff_ge1
  let len1 := JuliaLean.base.int.sub len (JuliaLean.base.int.lit .i64 1)
  have hlen1_val : len1.val = len.val - 1 := by
    rw [sub_int_val]
    exact wrapInt_of_inRange .i64 _ (by change -9223372036854775808 ≤ len.val - 1 ∧ len.val - 1 ≤ 9223372036854775807; omega)
  have hflen1 : f64AbsLe (JuliaLean.base.float.floatOfInt .f64 len1) (2 ^ 31) := by
    rw [JuliaLean.Proofs.base.float.floatOfInt_roundRat .f64 len1]
    exact roundRat_f64AbsLe_pow2 len1.val 1 false 31 (by decide) (by decide) (by rw [hlen1_val]; omega)
  have hprod := mul_f64AbsLe_pow2 (p := 31) (q := 31) (by decide) htmin hflen1
  have hprod' := f64AbsLe_mono (show 2 ^ (31 + 31) ≤ 2 * 2 ^ 61 by decide) hprod
  have hone' : f64AbsLe (JuliaLean.base.float.one_float .f64) (1 * 2 ^ 61) :=
    f64AbsLe_mono (by decide) f64AbsLe_one_float
  have harg := add_f64AbsLe_mul_pow2 (c₁ := 2) (c₂ := 1) (p := 61) ⟨by decide, by decide⟩ (by decide) hprod' hone'
  obtain ⟨imin0, himin0, _⟩ := roundIntF64_ok_of_f64AbsLe _ harg
  rw [himin0]
  dsimp only
  let imin := clampI64 imin0 (JuliaLean.base.int.lit .i64 1) len
  have himin_bd := clampI64_bounds imin0 (JuliaLean.base.int.lit .i64 1) len
    (by change (1 : Int) ≤ len.val; omega)
  have h1v : (JuliaLean.base.int.lit .i64 1).val = 1 := by decide
  have himin_lo : 1 ≤ imin.val := by
    have h := himin_bd.1; change (JuliaLean.base.int.lit .i64 1).val ≤ imin.val at h; rw [h1v] at h; exact h
  have himin_hi : imin.val ≤ len.val := himin_bd.2
  have hwiden_i64 : ∀ x : JInt .i64, (JuliaLean.base.int.widenTo .i128 x).val = x.val := fun x => by
    unfold JuliaLean.base.int.widenTo JuliaLean.base.int.lit
    have := x.property; simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at this
    exact wrapInt_of_inRange .i128 _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)
  have href_bd : (JuliaLean.base.int.add
      (JuliaLean.base.int.mulSame (JuliaLean.base.int.widenTo .i128 (JuliaLean.base.int.sub len imin))
        (JuliaLean.base.int.widenTo .i128 a))
      (JuliaLean.base.int.mulSame (JuliaLean.base.int.widenTo .i128 (JuliaLean.base.int.sub imin (JuliaLean.base.int.lit .i64 1)))
        (JuliaLean.base.int.widenTo .i128 b))).val.natAbs ≤ 2 ^ 100 := by
    have h1 : (JuliaLean.base.int.sub len imin).val = len.val - imin.val := by
      rw [sub_int_val]
      exact wrapInt_of_inRange .i64 _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)
    have h2 : (JuliaLean.base.int.sub imin (JuliaLean.base.int.lit .i64 1)).val = imin.val - 1 := by
      rw [sub_int_val, h1v]
      exact wrapInt_of_inRange .i64 _ (by change -9223372036854775808 ≤ imin.val - 1 ∧ imin.val - 1 ≤ 9223372036854775807; omega)
    have hsum1 : ((len.val - imin.val) * a.val).natAbs ≤ 2 ^ 62 := by
      rw [Int.natAbs_mul]
      exact Nat.le_trans (Nat.mul_le_mul (show (len.val - imin.val).natAbs ≤ 2 ^ 31 by omega) ha_bd) (by decide)
    have hsum2 : ((imin.val - 1) * b.val).natAbs ≤ 2 ^ 62 := by
      rw [Int.natAbs_mul]
      exact Nat.le_trans (Nat.mul_le_mul (show (imin.val - 1).natAbs ≤ 2 ^ 31 by omega) hb_bd) (by decide)
    have hm1 : (JuliaLean.base.int.mulSame (JuliaLean.base.int.widenTo .i128 (JuliaLean.base.int.sub len imin))
        (JuliaLean.base.int.widenTo .i128 a)).val = (len.val - imin.val) * a.val := by
      rw [mulSame_val, hwiden_i64, hwiden_i64, h1]
      exact wrapInt_of_inRange .i128 _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)
    have hm2 : (JuliaLean.base.int.mulSame (JuliaLean.base.int.widenTo .i128 (JuliaLean.base.int.sub imin (JuliaLean.base.int.lit .i64 1)))
        (JuliaLean.base.int.widenTo .i128 b)).val = (imin.val - 1) * b.val := by
      rw [mulSame_val, hwiden_i64, hwiden_i64, h2]
      exact wrapInt_of_inRange .i128 _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)
    rw [add_int_val, hm1, hm2]
    rw [wrapInt_of_inRange .i128 _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)]
    omega
  have hstp_bd : (JuliaLean.base.int.sub (JuliaLean.base.int.widenTo .i128 b)
      (JuliaLean.base.int.widenTo .i128 a)).val.natAbs ≤ 2 ^ 100 := by
    rw [sub_int_val, hwiden_i64, hwiden_i64,
      wrapInt_of_inRange .i128 _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)]
    omega
  obtain ⟨tp1, htp1⟩ := tpFromIntegerF64_i128_ok _ href_bd
  obtain ⟨tp2, htp2⟩ := tpFromIntegerF64_i128_ok _ hstp_bd
  unfold hpRatioF64 steprangelenHpF64 tpIntegerRatioBitsF64 tpIntegerRatioBits tpRatioF64 tpRatio
    divTpNumberF64 divTpNumber srlMakeTpF64 stepRangeLenFromTwicePrecision srlNewF64
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, IntTy.promote]
  rw [htp1, htp2]
  dsimp only
  have hlen_nneg : JuliaLean.base.int.ltSame len (JuliaLean.base.int.lit .i64 0) = false := by
    rw [ltSame_i64]
    change decide (len.val < 0) = false; simp; omega
  have himin_ok : (JuliaLean.base.int.leSame (JuliaLean.base.int.lit .i64 1) imin &&
      JuliaLean.base.int.leSame imin (JuliaLean.base.int.jmax (JuliaLean.base.int.lit .i64 1) len)) = true := by
    rw [Bool.and_eq_true, leSame_i64]
    refine ⟨by simp; exact himin_bd.1, ?_⟩
    have hjmax : (JuliaLean.base.int.jmax (JuliaLean.base.int.lit .i64 1) len).val = len.val := by
      rw [JuliaLean.Proofs.base.int.jmax_val, h1v]; omega
    exact (show ∀ y : JInt .i64, y.val = len.val → JuliaLean.base.int.leSame imin y = true from by
      intro y hy; rw [leSame_i64, hy]; simp; exact himin_bd.2) _ hjmax
  rw [hlen_nneg, himin_ok]
  rfl

private theorem roundRat_toRat_nonneg (n : Int) (d : Nat) (s : Bool)
    (hn : 0 ≤ n) (hd : 0 < d) (hf : (Fl.roundRat n d s : F64).isfinite = true) :
    0 ≤ (Fl.roundRat n d s : F64).toRat.1 := by
  by_cases hn0 : n = 0
  · subst n
    have : (Fl.roundRat 0 d s : F64) = Fl.zero s := by
      simp [Fl.roundRat, show d ≠ 0 by omega]
    rw [this, DivisionZero.zero_rat_numerator .f64 s]
    exact Int.le_refl 0
  · have hpos := RationalRounding.roundRat_positive_sign .f64 n d s (by omega) hd
    exact (finite_toRat_sign _ hf).1 hpos.2

private theorem roundRat_toRat_nonpos (n : Int) (d : Nat) (s : Bool)
    (hn : n ≤ 0) (hd : 0 < d) (hf : (Fl.roundRat n d s : F64).isfinite = true) :
    (Fl.roundRat n d s : F64).toRat.1 ≤ 0 := by
  by_cases hn0 : n = 0
  · subst n
    have : (Fl.roundRat 0 d s : F64) = Fl.zero s := by
      simp [Fl.roundRat, show d ≠ 0 by omega]
    rw [this, DivisionZero.zero_rat_numerator .f64 s]
    exact Int.le_refl 0
  · have hneg := RationalRounding.roundRat_negative_sign .f64 n d s (by omega) hd
    exact (finite_toRat_sign _ hf).2 hneg.2

private theorem lt_zero_false_of_nonneg (x : F64) (hf : x.isfinite = true) (hn : 0 ≤ x.toRat.1) :
    JuliaLean.base.float.lt_IEEEFloat x (JuliaLean.base.float.zero_float .f64) = false := by
  rw [JuliaLean.Proofs.base.float.lt_IEEEFloat_eq]
  unfold Fl.lt
  have hnanx := DivisionZero.finite_not_nan x hf
  have hnanz : (JuliaLean.base.float.zero_float .f64).isnan = false := by decide
  have hzz : (JuliaLean.base.float.zero_float .f64).iszero = true := by decide
  have hsz : (JuliaLean.base.float.zero_float .f64).signbit = false := by decide
  have hbz : (JuliaLean.base.float.zero_float .f64).toBits = 0 := by decide
  simp only [hnanx, hnanz, hzz, hsz, hbz, Bool.or_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
  cases hxz : x.iszero with
  | true => simp
  | false =>
    have hsb : x.signbit = false := by
      cases hs : x.signbit with
      | false => rfl
      | true =>
        have hnz := finite_nonzero_numerator x hf hxz
        have hnp := (finite_toRat_sign x hf).2 hs
        omega
    simp [hsb]

private theorem roundRat_le_one_of_le (n : Int) (d : Nat) (s : Bool)
    (hd : 0 < d) (hle : n ≤ (d : Int)) (hf : (Fl.roundRat n d s : F64).isfinite = true) :
    (Fl.roundRat n d s : F64).toRat.1 ≤ ((Fl.roundRat n d s : F64).toRat.2 : Int) := by
  by_cases hn0 : n ≤ 0
  · have hnp := roundRat_toRat_nonpos n d s hn0 hd hf
    have hdpos := toRat_den_pos _ hf
    omega
  · have hbd := (roundRat_f64AbsLe_pow2 n d s 0 hd (by decide) (by omega)).2
    have hpos := roundRat_toRat_nonneg n d s (by omega) hd hf
    simp only [Nat.pow_zero, Nat.one_mul] at hbd
    omega

private theorem add_zero_right_toRat (x y : F64) (hx : x.isfinite = true)
    (hy : y.isfinite = true) (hy0 : y.toRat.1 = 0) :
    let r := JuliaLean.base.float.add_IEEEFloat x y
    r.isfinite = true ∧ r.toRat.1 * (x.toRat.2 : Int) = x.toRat.1 * (r.toRat.2 : Int) := by
  dsimp only
  have heq : JuliaLean.base.float.add_IEEEFloat x y =
      Fl.roundRat (x.toRat.1 * (y.toRat.2 : Int)) (x.toRat.2 * y.toRat.2) (x.signbit && y.signbit) := by
    simp only [JuliaLean.base.float.add_IEEEFloat, JuliaLean.base.float.add_float,
      JuliaLean.C.jlAddFloat, DivisionZero.finish_ieee, JuliaLean.C.floatAdd,
      DivisionZero.finite_not_nan x hx, DivisionZero.finite_not_nan y hy,
      DivisionZero.finite_not_inf x hx, DivisionZero.finite_not_inf y hy,
      Bool.false_eq_true, ↓reduceIte, hy0, Int.zero_mul, Int.add_zero]
  rw [heq]
  have hdy := toRat_den_pos y hy
  by_cases hxz : x.toRat.1 = 0
  · rw [hxz, Int.zero_mul]
    have hne : x.toRat.2 * y.toRat.2 ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (toRat_den_pos x hx) hdy)
    have hr : (Fl.roundRat 0 (x.toRat.2 * y.toRat.2) (x.signbit && y.signbit) : F64) =
        Fl.zero (x.signbit && y.signbit) := by
      simp [Fl.roundRat, hne]
    rw [hr]
    exact ⟨DivisionZero.zero_finite .f64 _, by rw [DivisionZero.zero_rat_numerator .f64 _]; simp⟩
  · have hzero_irrel : (Fl.roundRat (x.toRat.1 * (y.toRat.2 : Int)) (x.toRat.2 * y.toRat.2)
        (x.signbit && y.signbit) : F64) =
        Fl.roundRat (x.toRat.1 * (y.toRat.2 : Int)) (x.toRat.2 * y.toRat.2) x.signbit := by
      have hnz : x.toRat.1 * (y.toRat.2 : Int) ≠ 0 := Int.mul_ne_zero hxz (by omega)
      simp [Fl.roundRat, hnz]
    have hcf : (Fl.roundRat (x.toRat.1 * (y.toRat.2 : Int)) (x.toRat.2 * y.toRat.2) x.signbit : F64) = x :=
      RoundTrip.roundRat_toRat_common_factor .f64 x y.toRat.2 hx hdy
    rw [hzero_irrel, hcf]
    exact ⟨hx, rfl⟩

private theorem add_zero_left_toRat (x y : F64) (hx : x.isfinite = true)
    (hy : y.isfinite = true) (hx0 : x.toRat.1 = 0) :
    let r := JuliaLean.base.float.add_IEEEFloat x y
    r.isfinite = true ∧ r.toRat.1 * (y.toRat.2 : Int) = y.toRat.1 * (r.toRat.2 : Int) := by
  dsimp only
  have heq : JuliaLean.base.float.add_IEEEFloat x y =
      JuliaLean.base.float.add_IEEEFloat y x := by
    simp only [JuliaLean.base.float.add_IEEEFloat, JuliaLean.base.float.add_float,
      JuliaLean.C.jlAddFloat, DivisionZero.finish_ieee, JuliaLean.C.floatAdd,
      DivisionZero.finite_not_nan x hx, DivisionZero.finite_not_nan y hy,
      DivisionZero.finite_not_inf x hx, DivisionZero.finite_not_inf y hy,
      Bool.false_eq_true, ↓reduceIte, Int.add_comm, Nat.mul_comm, Bool.and_comm]
  rw [heq]
  exact add_zero_right_toRat y x hy hx hx0

private theorem mul_zero_left_toRat (y : F64) (hy : y.isfinite = true) :
    let r := JuliaLean.base.float.mul_IEEEFloat (JuliaLean.base.float.zero_float .f64) y
    r.isfinite = true ∧ r.toRat.1 = 0 := by
  dsimp only
  have hzfin : (JuliaLean.base.float.zero_float .f64).isfinite = true := by decide
  have hzsb : (JuliaLean.base.float.zero_float .f64).signbit = false := by decide
  have heq : JuliaLean.base.float.mul_IEEEFloat (JuliaLean.base.float.zero_float .f64) y =
      Fl.zero (false != y.signbit) := by
    simp only [JuliaLean.base.float.mul_IEEEFloat, JuliaLean.base.float.mul_float,
      JuliaLean.C.jlMulFloat, DivisionZero.finish_ieee, JuliaLean.C.floatMul,
      DivisionZero.finite_not_nan _ hzfin, DivisionZero.finite_not_nan y hy,
      DivisionZero.finite_not_inf _ hzfin, DivisionZero.finite_not_inf y hy,
      Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, toRat_zero_f64, Int.zero_mul,
      hzsb]
    have hd : (JuliaLean.base.float.zero_float .f64).toRat.2 * y.toRat.2 ≠ 0 :=
      Nat.ne_of_gt (Nat.mul_pos (toRat_den_pos _ hzfin) (toRat_den_pos y hy))
    simp [Fl.roundRat, hd]
  rw [heq]
  exact ⟨DivisionZero.zero_finite .f64 _, DivisionZero.zero_rat_numerator .f64 _⟩

private theorem floorLog2Rat_nonneg_local (n d : Nat) (hd : 0 < d) (hge : d ≤ n) :
    0 ≤ Fl.floorLog2Rat n d := by
  have hl : d.log2 ≤ n.log2 := by
    by_cases hd0 : d = 0
    · omega
    · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le hd0) hge)
  have he : (n.log2 : Int) - d.log2 ≥ 0 := by omega
  simp only [Fl.floorLog2Rat, he, ite_true]
  split
  · rename_i hb
    have hnz : (n.log2 : Int) - d.log2 ≠ 0 := by
      intro hz
      simp only [hz, Int.toNat_zero, Nat.pow_zero, Nat.mul_one] at hb
      omega
    omega
  · omega

private theorem round64_rel_err_of_pos (n : Int) (d : Nat) (s : Bool)
    (hn : 0 < n) (hd : 0 < d) (hge : d ≤ n.natAbs) (hle : n.natAbs ≤ d * 2 ^ 100) :
    let r : F64 := Fl.roundRat n d s
    r.isfinite = true ∧
    2 ^ 53 * (r.toRat.1 * (d : Int) - n * (r.toRat.2 : Int)).natAbs ≤ n.natAbs * r.toRat.2 := by
  dsimp only
  have hf := (roundRat_f64AbsLe_pow2 n d s 100 hd (by decide) hle).1
  have he : 0 ≤ Fl.floorLog2Rat n.natAbs d := floorLog2Rat_nonneg_local n.natAbs d hd hge
  exact ⟨hf, round64_relativeError n d s (by omega) hd (by omega) hf⟩

private theorem tpFromIntegerF64_exact_i128 (x : JInt .i128)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 2 ^ 62)
    (tp : TwicePrecision F64) (htp : tpFromIntegerF64 x = .ok tp) :
    tp.hi.isfinite = true ∧ tp.lo.isfinite = true ∧
    2 ^ 53 * (tp.hi.toRat.1 - x.val * (tp.hi.toRat.2 : Int)).natAbs ≤ x.val.natAbs * tp.hi.toRat.2 ∧
    2 ^ 53 * tp.lo.toRat.1.natAbs ≤ x.val.natAbs * tp.lo.toRat.2 := by
  unfold tpFromIntegerF64 tpFromInteger splitprec JuliaLean.base.twiceprecision.liftJl at htp
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, f64Arithmetic, fvArithmetic] at htp
  have hprec : ((cldNat (JuliaLean.base.float.precision_Type_default .f64).val.toNat 2 : Nat) : Int) = 27 := by decide
  rw [hprec] at htp
  let f : F64 := JuliaLean.base.float.floatOfInt .f64 x
  have hf_rr : f = Fl.roundRat x.val 1 false := JuliaLean.Proofs.base.float.floatOfInt_roundRat .f64 x
  have hf_int := roundRat_int_isinteger x.val false (by omega)
  rw [← hf_rr] at hf_int
  have hf_rel := round64_rel_err_of_pos x.val 1 false (by omega) (by decide) (by omega) (by omega)
  rw [← hf_rr] at hf_rel
  have hff : f.isfinite = true := hf_rel.1
  let hi : F64 := truncbitsF64 f (JuliaLean.base.int.lit .i64 27)
  have hhi_int := truncbitsF64_27_isinteger f hf_int.1
  have hhi_rat := isinteger_toRat_eq hi hhi_int.1
  have hhf : hi.isfinite = true := hhi_rat.1
  -- Show `|f - hi| ≤ f / 2^24`, so `|x - hi.truncVal| ≤ 2^39 ≤ 2^53`
  have hf_abs : f64AbsLe f (2 ^ 62) := by
    rw [hf_rr]; exact roundRat_f64AbsLe_pow2 x.val 1 false 62 (by decide) (by decide) (by omega)
  have hhi_abs : f64AbsLe hi (2 ^ 62) := truncbitsF64_f64AbsLe f _ hf_abs
  have hf_trunc_err : 2 ^ 53 * (f.truncVal - x.val).natAbs ≤ x.val.natAbs := by
    have hfr := isinteger_toRat_eq f hf_int.1
    have h1 := hf_rel.2
    rw [hfr.2, Int.natCast_one, Int.mul_one, ← Int.sub_mul, Int.natAbs_mul, Int.natAbs_natCast] at h1
    have hd := toRat_den_pos f hff
    exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_assoc] using h1) hd
  have hhi_trunc_err : (f.truncVal - hi.truncVal).natAbs ≤ 2 ^ 38 := by
    have hfd : hi.signbit = f.signbit ∧ hi.expField = f.expField ∧ hi.frac = (f.frac / 2 ^ 27) * 2 ^ 27 :=
      truncbitsF64_27_fields f
    have hfr := isinteger_toRat_eq f hf_int.1
    have hden_f := toRat_den_pos f hff
    have hden_h := toRat_den_pos hi hhf
    have hdiff_frac : f.frac - hi.frac < 2 ^ 27 := by
      rw [hfd.2.2]
      have := Nat.div_add_mod f.frac (2 ^ 27)
      have := Nat.mod_lt f.frac (Nat.two_pow_pos 27)
      omega
    have hfe : f.expField ≤ 1023 + 62 := by
      -- Since f ≤ 2^62, f.expField ≤ 1085
      exact Classical.byContradiction fun hgt => by
        have hge : 1086 ≤ f.expField := by omega
        have hdy := RoundTrip.dyadicPair_parts f.signbit (RoundTrip.decodedSignificand f) (RoundTrip.decodedScale f)
        change (DecodedPacking.dyadicPair f.signbit _ _).1.natAbs = _ ∧
          (DecodedPacking.dyadicPair f.signbit _ _).2 = _ at hdy
        rw [← RoundTrip.toRat_dyadic f hff] at hdy
        have hsc : RoundTrip.decodedScale f = (f.expField : Int) - 1075 := by
          simp only [RoundTrip.decodedScale, show f.expField ≠ 0 by omega, ite_false]
          change (f.expField : Int) - 1023 - 52 = (f.expField : Int) - 1075; omega
        have hsig : 2 ^ 52 ≤ RoundTrip.decodedSignificand f := by
          simp only [RoundTrip.decodedSignificand, show f.expField ≠ 0 by omega, ite_false]
          exact Nat.le_add_left _ _
        have hk : 11 ≤ (RoundTrip.decodedScale f).toNat := by omega
        have hnk : (-(RoundTrip.decodedScale f)).toNat = 0 := by omega
        have hpow : 2 ^ 11 ≤ 2 ^ (RoundTrip.decodedScale f).toNat := Nat.pow_le_pow_right (by decide) hk
        have hbig : 2 ^ 63 ≤ f.toRat.1.natAbs := by
          rw [hdy.1]; exact Nat.le_trans (by decide : 2 ^ 63 ≤ 2 ^ 52 * 2 ^ 11) (Nat.mul_le_mul hsig hpow)
        have hden1 : f.toRat.2 = 1 := by rw [hdy.2, hnk]
        have hle := hf_abs.2; rw [hden1, Nat.mul_one] at hle; omega
    have hraw : (f.truncVal - hi.truncVal).natAbs * f.toRat.2 = (f.toRat.1 - hi.toRat.1).natAbs := by
      have hdeq : hi.toRat.2 = f.toRat.2 := by
        unfold Fl.toRat; simp only [hff, hhf, hfd.2.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases he0 : f.expField = 0
        · simp only [he0, beq_self_eq_true, ↓reduceIte]
          by_cases hp0 : 1 - (JuliaLean.base.float.FTy.f64.fmt.bias : Int) - JuliaLean.base.float.FTy.f64.fmt.sb ≥ 0 <;>
            simp only [hp0, ↓reduceIte]
        · simp only [he0, beq_iff_eq, ↓reduceIte]
          by_cases hp : (f.expField : Int) - JuliaLean.base.float.FTy.f64.fmt.bias - JuliaLean.base.float.FTy.f64.fmt.sb ≥ 0 <;>
            simp only [hp, ↓reduceIte]
      rw [hfr.2, hhi_rat.2, hdeq, ← Int.sub_mul, Int.natAbs_mul, Int.natAbs_natCast]
    have hnum_diff : (f.toRat.1 - hi.toRat.1).natAbs ≤ 2 ^ 37 * f.toRat.2 := by
      have hfrac_le : hi.frac ≤ f.frac := by rw [hfd.2.2]; exact Nat.div_mul_le_self _ _
      have hsubp : ∀ (a b c : Nat), b ≤ a → (((a + c : Nat) : Int) - ((b + c : Nat) : Int)).natAbs = a - b :=
        fun a b c h => by omega
      have hsubn : ∀ (a b c : Nat), b ≤ a → (-((a + c : Nat) : Int) - -((b + c : Nat) : Int)).natAbs = a - b :=
        fun a b c h => by omega
      have hsub0p : ((f.frac : Int) - (hi.frac : Int)).natAbs = f.frac - hi.frac := by
        simpa using hsubp f.frac hi.frac 0 hfrac_le
      have hsub0n : (-(f.frac : Int) - -(hi.frac : Int)).natAbs = f.frac - hi.frac := by
        simpa using hsubn f.frac hi.frac 0 hfrac_le
      have hsub1p := hsubp f.frac hi.frac (2 ^ JuliaLean.base.float.FTy.f64.fmt.sb) hfrac_le
      have hsub1n := hsubn f.frac hi.frac (2 ^ JuliaLean.base.float.FTy.f64.fmt.sb) hfrac_le
      unfold Fl.toRat
      simp only [hff, hhf, hfd.1, hfd.2.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases he0 : f.expField = 0
      · simp only [he0, beq_self_eq_true, ↓reduceIte, Nat.add_zero]
        have hneg : ¬ (1 - (JuliaLean.base.float.FTy.f64.fmt.bias : Int) - JuliaLean.base.float.FTy.f64.fmt.sb ≥ 0) := by decide
        simp only [hneg, ↓reduceIte]
        have hden_ge : 1 ≤ 2 ^ (-(1 - (JuliaLean.base.float.FTy.f64.fmt.bias : Int) - JuliaLean.base.float.FTy.f64.fmt.sb)).toNat :=
          Nat.two_pow_pos _
        have h37 : 2 ^ 27 ≤ 2 ^ 37 * 2 ^ (-(1 - (JuliaLean.base.float.FTy.f64.fmt.bias : Int) - JuliaLean.base.float.FTy.f64.fmt.sb)).toNat :=
          Nat.le_trans (by decide) (Nat.le_mul_of_pos_right _ hden_ge)
        cases hsb : f.signbit <;> simp only [hsb, ↓reduceIte, Bool.false_eq_true]
        · rw [hsub0p]; exact Nat.le_trans (Nat.le_of_lt hdiff_frac) h37
        · rw [hsub0n]; exact Nat.le_trans (Nat.le_of_lt hdiff_frac) h37
      · simp only [he0, beq_iff_eq, ↓reduceIte]
        by_cases hp : (f.expField : Int) - JuliaLean.base.float.FTy.f64.fmt.bias - JuliaLean.base.float.FTy.f64.fmt.sb ≥ 0
        · simp only [hp, ↓reduceIte, Nat.mul_one]
          have hkt : ((f.expField : Int) - JuliaLean.base.float.FTy.f64.fmt.bias - JuliaLean.base.float.FTy.f64.fmt.sb).toNat ≤ 10 := by
            change ((f.expField : Int) - 1023 - 52).toNat ≤ 10; omega
          have hpow : 2 ^ ((f.expField : Int) - JuliaLean.base.float.FTy.f64.fmt.bias - JuliaLean.base.float.FTy.f64.fmt.sb).toNat ≤ 2 ^ 10 :=
            Nat.pow_le_pow_right (by decide) hkt
          cases hsb : f.signbit <;> simp only [hsb, ↓reduceIte, Bool.false_eq_true]
          · rw [← Int.sub_mul, Int.natAbs_mul, Int.natAbs_natCast, hsub1p]
            exact Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt hdiff_frac) hpow) (by decide)
          · rw [← Int.sub_mul, Int.natAbs_mul, Int.natAbs_natCast, hsub1n]
            exact Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt hdiff_frac) hpow) (by decide)
        · simp only [hp, ↓reduceIte]
          have hdpos : 1 ≤ 2 ^ (-((f.expField : Int) - JuliaLean.base.float.FTy.f64.fmt.bias - JuliaLean.base.float.FTy.f64.fmt.sb)).toNat := Nat.two_pow_pos _
          have h37 : (2 ^ 27 : Nat) ≤ 2 ^ 37 * 2 ^ (-((f.expField : Int) - JuliaLean.base.float.FTy.f64.fmt.bias - JuliaLean.base.float.FTy.f64.fmt.sb)).toNat :=
            Nat.le_trans (by decide) (Nat.le_mul_of_pos_right _ hdpos)
          cases hsb : f.signbit <;> simp only [hsb, ↓reduceIte, Bool.false_eq_true]
          · rw [hsub1p]; exact Nat.le_trans (Nat.le_of_lt hdiff_frac) h37
          · rw [hsub1n]; exact Nat.le_trans (Nat.le_of_lt hdiff_frac) h37
    have : (f.truncVal - hi.truncVal).natAbs ≤ 2 ^ 37 :=
      Nat.le_of_mul_le_mul_right (by rw [hraw]; exact hnum_diff) hden_f
    omega
  have hx_hi_err : (x.val - hi.truncVal).natAbs ≤ 2 ^ 40 := by
    have : (f.truncVal - x.val).natAbs ≤ 2 ^ 10 := by omega
    omega
  have hhi_isint : hi.isinteger = true := hhi_int.1
  have hiof : JuliaLean.base.float.intOfFloat .i128 hi = .ok (JInt.wrap .i128 hi.truncVal) := by
    rw [JuliaLean.Proofs.base.float.TruncProofs.intOfFloat_eq .f64 .i128 hi]
    have htr_le : hi.truncVal.natAbs ≤ 2 ^ 63 := by
      have : f.truncVal.natAbs ≤ 2 ^ 63 := by omega
      omega
    have hmin : IntTy.i128.min ≤ hi.truncVal := by simp [IntTy.min, IntTy.signed, IntTy.bits]; omega
    have hmax : hi.truncVal ≤ IntTy.i128.max := by simp [IntTy.max, IntTy.signed, IntTy.bits]; omega
    simp [hhi_isint, hmin, hmax]
  have hiof' : JuliaLean.base.float.intOfFloat .i128
      (truncbitsIEEE bitOps64 (JuliaLean.base.float.floatOfInt .f64 x)
        (JuliaLean.base.int.lit .i64 27)) = .ok (JInt.wrap .i128 hi.truncVal) := hiof
  rw [hiof'] at htp
  dsimp only at htp
  have htp_eq := Except.ok.inj htp
  subst htp_eq
  let ihi := JInt.wrap .i128 hi.truncVal
  have hihi_val : ihi.val = hi.truncVal := by
    have : hi.truncVal.natAbs ≤ 2 ^ 63 := by omega
    exact wrapInt_of_inRange .i128 _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)
  let diff := JuliaLean.base.int.sub x ihi
  have hdiff_val : diff.val = x.val - hi.truncVal := by
    rw [sub_int_val, hihi_val]
    exact wrapInt_of_inRange .i128 _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)
  let lo : F64 := JuliaLean.base.float.floatOfInt .f64 diff
  have hlo_ex := IntegerRounding.roundRat_integer_base .f64 diff.val false
    (by change diff.val.natAbs ≤ 2 ^ 53; rw [hdiff_val]; omega)
  rw [← JuliaLean.Proofs.base.float.floatOfInt_roundRat .f64 diff, hdiff_val] at hlo_ex
  let h := JuliaLean.base.float.add_IEEEFloat hi lo
  have hh_eq : h = Fl.roundRat (x.val * ((hi.toRat.2 * lo.toRat.2 : Nat) : Int))
      (hi.toRat.2 * lo.toRat.2) (hi.signbit && lo.signbit) := by
    have hsum : hi.toRat.1 * (lo.toRat.2 : Int) + lo.toRat.1 * (hi.toRat.2 : Int) =
        x.val * ((hi.toRat.2 * lo.toRat.2 : Nat) : Int) := by
      rw [hhi_rat.2, hlo_ex.2, Int.natCast_mul]
      have h1 : hi.truncVal * (hi.toRat.2 : Int) * (lo.toRat.2 : Int) =
          hi.truncVal * ((hi.toRat.2 : Int) * (lo.toRat.2 : Int)) := by ac_rfl
      have h2 : (x.val - hi.truncVal) * (lo.toRat.2 : Int) * (hi.toRat.2 : Int) =
          (x.val - hi.truncVal) * ((hi.toRat.2 : Int) * (lo.toRat.2 : Int)) := by ac_rfl
      rw [h1, h2, ← Int.add_mul]; congr 1; omega
    simp only [h, JuliaLean.base.float.add_IEEEFloat, JuliaLean.base.float.add_float,
      JuliaLean.C.jlAddFloat, DivisionZero.finish_ieee, JuliaLean.C.floatAdd,
      DivisionZero.finite_not_nan hi hhi_rat.1, DivisionZero.finite_not_nan lo hlo_ex.1,
      DivisionZero.finite_not_inf hi hhi_rat.1, DivisionZero.finite_not_inf lo hlo_ex.1,
      Bool.false_eq_true, ↓reduceIte, hsum]
  have hdhl := Nat.mul_pos (toRat_den_pos hi hhi_rat.1) (toRat_den_pos lo hlo_ex.1)
  have hh_rr_simp : h = Fl.roundRat x.val 1 (hi.signbit && lo.signbit) := by
    rw [hh_eq]
    change (Fl.roundRat (x.val * ((hi.toRat.2 * lo.toRat.2 : Nat) : Int))
        (hi.toRat.2 * lo.toRat.2) (hi.signbit && lo.signbit) : Fl double) =
      Fl.roundRat x.val 1 (hi.signbit && lo.signbit)
    simpa only [Nat.one_mul] using RoundTrip.roundRat_common_factor (f := double) x.val 1 (hi.toRat.2 * lo.toRat.2)
      (hi.signbit && lo.signbit) (by decide) hdhl
  have hh_rel := round64_rel_err_of_pos x.val 1 (hi.signbit && lo.signbit) (by omega) (by decide) (by omega) (by omega)
  rw [← hh_rr_simp] at hh_rel
  have hh_int := roundRat_int_isinteger x.val (hi.signbit && lo.signbit) (by omega)
  rw [← hh_rr_simp] at hh_int
  have hh_rat := isinteger_toRat_eq h hh_int.1
  have hh_err_int : 2 ^ 53 * (h.truncVal - x.val).natAbs ≤ x.val.natAbs := by
    have h1 := hh_rel.2
    rw [hh_rat.2, Int.natCast_one, Int.mul_one, ← Int.sub_mul, Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_assoc] using h1) (toRat_den_pos h hh_rel.1)
  have hsub := sub_exact_int_f64 hhi_rat.1 hh_rat.1 hhi_rat.2 hh_rat.2 (by omega)
  have hcl := add_exact_int_f64 hsub.1 hlo_ex.1 hsub.2 hlo_ex.2 (by omega)
  have hcl_val : (JuliaLean.base.float.add_IEEEFloat (JuliaLean.base.float.sub_IEEEFloat hi h) lo).toRat.1 =
      (x.val - h.truncVal) * ((JuliaLean.base.float.add_IEEEFloat (JuliaLean.base.float.sub_IEEEFloat hi h) lo).toRat.2 : Int) := by
    simpa only [show hi.truncVal - h.truncVal + (x.val - hi.truncVal) = x.val - h.truncVal by omega] using hcl.2
  dsimp only [canonicalize2]
  change h.isfinite = true ∧
    (JuliaLean.base.float.add_IEEEFloat (JuliaLean.base.float.sub_IEEEFloat hi h) lo).isfinite = true ∧
    2 ^ 53 * (h.toRat.1 - x.val * (h.toRat.2 : Int)).natAbs ≤ x.val.natAbs * h.toRat.2 ∧
    2 ^ 53 * (JuliaLean.base.float.add_IEEEFloat (JuliaLean.base.float.sub_IEEEFloat hi h) lo).toRat.1.natAbs ≤
      x.val.natAbs * (JuliaLean.base.float.add_IEEEFloat (JuliaLean.base.float.sub_IEEEFloat hi h) lo).toRat.2
  refine ⟨hh_rel.1, hcl.1, ?_, ?_⟩
  · simpa only [Int.natCast_one, Int.mul_one] using hh_rel.2
  · rw [hcl_val, Int.natAbs_mul, Int.natAbs_natCast]
    have hsw : (x.val - h.truncVal).natAbs = (h.truncVal - x.val).natAbs := by omega
    rw [hsw]
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right _ hh_err_int

private theorem floorLog2Rat_ge_neg_one (n d : Nat) (hd : 0 < d) (hge : d ≤ 2 * n) :
    -1 ≤ Fl.floorLog2Rat n d := by
  have hn0 : n ≠ 0 := by omega
  have hlog : d.log2 ≤ n.log2 + 1 := by
    have hlt : d < 2 ^ (n.log2 + 2) := by
      have h1 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
      rw [Nat.pow_succ]; omega
    have := (Nat.log2_lt (by omega : d ≠ 0)).mpr hlt
    omega
  unfold Fl.floorLog2Rat
  dsimp only
  by_cases he : (n.log2 : Int) - (d.log2 : Int) ≥ 0
  · simp only [he, ↓reduceIte]; split <;> omega
  · simp only [he, ↓reduceIte]
    have heq : (n.log2 : Int) - (d.log2 : Int) = -1 := by omega
    rw [heq]
    have hnb : ¬ n * 2 ^ (-(-1 : Int)).toNat < d := by
      change ¬ n * 2 ^ 1 < d; omega
    simp only [hnb, ↓reduceIte]; omega

private theorem divTpNumberF64_positive_dominant (x : TwicePrecision F64) (d : JInt .i128) (m : Int)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 2 ^ 62)
    (hd1 : 1 ≤ d.val) (hd2 : d.val ≤ m) (hd3 : d.val ≤ 2 ^ 31)
    (hx1 : x.hi.isfinite = true) (hx2 : x.lo.isfinite = true)
    (hxhi : 2 ^ 53 * (x.hi.toRat.1 - m * (x.hi.toRat.2 : Int)).natAbs ≤ m.natAbs * x.hi.toRat.2)
    (hxlo : 2 ^ 53 * x.lo.toRat.1.natAbs ≤ m.natAbs * x.lo.toRat.2)
    (r : TwicePrecision F64) (hr : divTpNumberF64 x d = .ok r) :
    f64AbsLe r.hi (2 ^ 200) ∧ f64AbsLe r.lo (2 ^ 200) ∧
    0 < r.hi.toRat.1 ∧
    2 * r.lo.toRat.1.natAbs * r.hi.toRat.2 < r.hi.toRat.1.natAbs * r.lo.toRat.2 := by
  unfold divTpNumberF64 divTpNumber divTpF64 divTpSame tpFromSame at hr
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, f64Arithmetic, fvArithmetic,
    JuliaLean.base.int.ifelse] at hr
  have hr_eq := Except.ok.inj hr
  subst hr_eq
  let y : F64 := JuliaLean.base.float.floatOfInt .f64 d
  have hy_ex := IntegerRounding.roundRat_integer_base .f64 d.val false (by change d.val.natAbs ≤ 2 ^ 53; omega)
  rw [← JuliaLean.Proofs.base.float.floatOfInt_roundRat .f64 d] at hy_ex
  have hdx := toRat_den_pos x.hi hx1
  have hdl := toRat_den_pos x.lo hx2
  have hdy := toRat_den_pos y hy_ex.1
  have hm_abs : (m.natAbs : Int) = m := Int.ofNat_natAbs_of_nonneg (by omega)
  have hmd_eq : ((m.natAbs * x.hi.toRat.2 : Nat) : Int) = m * (x.hi.toRat.2 : Int) := by
    rw [Int.natCast_mul, hm_abs]
  have hy_pos : 0 < y.toRat.1 := by
    rw [hy_ex.2]; exact Int.mul_pos (by omega) (Int.natCast_pos.mpr hdy)
  have hy_nz : y.iszero = false := by
    cases hz : y.iszero with
    | false => rfl
    | true => have := DivisionZero.numerator_of_iszero .f64 y hz; omega
  have hxh_lo : 15 * m * (x.hi.toRat.2 : Int) ≤ 16 * x.hi.toRat.1 := by
    have h1 : 16 * (x.hi.toRat.1 - m * (x.hi.toRat.2 : Int)).natAbs ≤ m.natAbs * x.hi.toRat.2 :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 16 ≤ 2 ^ 53)) hxhi
    have h2 : (16 : Int) * ((x.hi.toRat.1 - m * (x.hi.toRat.2 : Int)).natAbs : Int) ≤ m * (x.hi.toRat.2 : Int) := by
      have h1i := Int.ofNat_le.mpr h1
      rw [Int.natCast_mul, hmd_eq] at h1i
      exact h1i
    rw [Int.mul_assoc]; omega
  have hxh_hi : 16 * x.hi.toRat.1 ≤ 17 * m * (x.hi.toRat.2 : Int) := by
    have h1 : 16 * (x.hi.toRat.1 - m * (x.hi.toRat.2 : Int)).natAbs ≤ m.natAbs * x.hi.toRat.2 :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 16 ≤ 2 ^ 53)) hxhi
    have h2 : (16 : Int) * ((x.hi.toRat.1 - m * (x.hi.toRat.2 : Int)).natAbs : Int) ≤ m * (x.hi.toRat.2 : Int) := by
      have h1i := Int.ofNat_le.mpr h1
      rw [Int.natCast_mul, hmd_eq] at h1i
      exact h1i
    rw [Int.mul_assoc]; omega
  have hxh_pos : 0 < x.hi.toRat.1 := by
    have : (0 : Int) < 15 * m * (x.hi.toRat.2 : Int) :=
      Int.mul_pos (Int.mul_pos (by decide) (by omega)) (Int.natCast_pos.mpr hdx)
    omega
  have hxl_small : 1024 * x.lo.toRat.1.natAbs ≤ m.natAbs * x.lo.toRat.2 :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 1024 ≤ 2 ^ 53)) hxlo
  have hxhi_bd : f64AbsLe x.hi (2 ^ 64) := by
    refine ⟨hx1, ?_⟩
    have h1 : x.hi.toRat.1.natAbs ≤ 2 * m.natAbs * x.hi.toRat.2 := by
      have h1i : (x.hi.toRat.1.natAbs : Int) ≤ 2 * (m * (x.hi.toRat.2 : Int)) := by
        rw [Int.mul_assoc] at hxh_hi; omega
      rw [← hmd_eq] at h1i
      have h2i : ((x.hi.toRat.1.natAbs : Nat) : Int) ≤ ((2 * (m.natAbs * x.hi.toRat.2) : Nat) : Int) := by
        simpa only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl] using h1i
      have h2n := Int.ofNat_le.mp h2i
      simpa only [Nat.mul_assoc] using h2n
    have h2 : 2 * m.natAbs ≤ 2 ^ 64 := by omega
    exact Nat.le_trans h1 (Nat.mul_le_mul_right _ h2)
  have hxlo_bd : f64AbsLe x.lo (2 ^ 64) := by
    refine ⟨hx2, ?_⟩
    have : x.lo.toRat.1.natAbs ≤ m.natAbs * x.lo.toRat.2 := by omega
    exact Nat.le_trans this (Nat.mul_le_mul_right _ (by omega))
  let hi := JuliaLean.base.float.div_IEEEFloat x.hi y
  have hhi_eq := DivisionArguments.div_eq_roundRat .f64 x.hi y hx1 hy_ex.1 hy_nz
  have hnum_hi : DivisionArguments.normalizedNumerator (T := .f64) x.hi y = x.hi.toRat.1 * (y.toRat.2 : Int) := by
    unfold DivisionArguments.normalizedNumerator; rw [if_neg (by omega)]
  have hden_hi : DivisionArguments.normalizedDenominator (T := .f64) x.hi y = x.hi.toRat.2 * (d.val.natAbs * y.toRat.2) := by
    unfold DivisionArguments.normalizedDenominator; rw [hy_ex.2, Int.natAbs_mul, Int.natAbs_natCast]
  have hhi_d_pos : 0 < x.hi.toRat.2 * d.val.natAbs := Nat.mul_pos hdx (by omega)
  have hhi_rr : hi = Fl.roundRat x.hi.toRat.1 (x.hi.toRat.2 * d.val.natAbs) (x.hi.signbit != y.signbit) := by
    rw [show hi = JuliaLean.base.float.div_IEEEFloat x.hi y from rfl, hhi_eq, hnum_hi, hden_hi]
    rw [show x.hi.toRat.2 * (d.val.natAbs * y.toRat.2) = (x.hi.toRat.2 * d.val.natAbs) * y.toRat.2 by ac_rfl]
    exact RoundTrip.roundRat_common_factor (f := double) x.hi.toRat.1 (x.hi.toRat.2 * d.val.natAbs) y.toRat.2 _ hhi_d_pos hdy
  have hhi_ge_half : x.hi.toRat.2 * d.val.natAbs ≤ 2 * x.hi.toRat.1.natAbs := by
    have hdm : ((x.hi.toRat.2 * d.val.natAbs : Nat) : Int) = d.val * (x.hi.toRat.2 : Int) := by
      rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg (by omega)]; ac_rfl
    have : d.val * (x.hi.toRat.2 : Int) ≤ m * (x.hi.toRat.2 : Int) := Int.mul_le_mul_of_nonneg_right hd2 (by omega)
    rw [Int.mul_assoc] at hxh_lo
    omega
  have hhi_le_pow : x.hi.toRat.1.natAbs ≤ (x.hi.toRat.2 * d.val.natAbs) * 2 ^ 64 := by
    have h1 : x.hi.toRat.1.natAbs ≤ x.hi.toRat.2 * 2 ^ 64 := by
      simpa only [Nat.mul_comm] using hxhi_bd.2
    exact Nat.le_trans h1 (by
      rw [Nat.mul_right_comm]; exact Nat.le_mul_of_pos_right _ (by omega : 0 < d.val.natAbs))
  have hhi_bd : f64AbsLe hi (2 ^ 64) := by
    rw [hhi_rr]; exact roundRat_f64AbsLe_pow2 _ _ _ 64 hhi_d_pos (by decide) hhi_le_pow
  have hhi_fin : hi.isfinite = true := hhi_bd.1
  have hdh := toRat_den_pos hi hhi_fin
  have hhi_err : 2 ^ 53 * (hi.toRat.1 * ((x.hi.toRat.2 * d.val.natAbs : Nat) : Int) -
      x.hi.toRat.1 * (hi.toRat.2 : Int)).natAbs ≤ x.hi.toRat.1.natAbs * hi.toRat.2 := by
    have he : -1 ≤ Fl.floorLog2Rat x.hi.toRat.1.natAbs (x.hi.toRat.2 * d.val.natAbs) :=
      floorLog2Rat_ge_neg_one x.hi.toRat.1.natAbs (x.hi.toRat.2 * d.val.natAbs) hhi_d_pos hhi_ge_half
    have hrr := round64_relativeError x.hi.toRat.1 (x.hi.toRat.2 * d.val.natAbs)
      (x.hi.signbit != y.signbit) (by omega) hhi_d_pos (by omega) (hhi_rr ▸ hhi_fin)
    simpa only [← hhi_rr] using hrr
  have hhi_pos : 0 < hi.toRat.1 := by
    have h1 : 16 * (hi.toRat.1 * ((x.hi.toRat.2 * d.val.natAbs : Nat) : Int) -
        x.hi.toRat.1 * (hi.toRat.2 : Int)).natAbs ≤ x.hi.toRat.1.natAbs * hi.toRat.2 :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 16 ≤ 2 ^ 53)) hhi_err
    have hpos_rhs : 0 < x.hi.toRat.1 * (hi.toRat.2 : Int) := Int.mul_pos hxh_pos (Int.natCast_pos.mpr hdh)
    have hpos_lhs : 0 < hi.toRat.1 * ((x.hi.toRat.2 * d.val.natAbs : Nat) : Int) := by
      have hxabs : ((x.hi.toRat.1.natAbs * hi.toRat.2 : Nat) : Int) = x.hi.toRat.1 * (hi.toRat.2 : Int) := by
        rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg (by omega)]
      have h1i : (16 : Int) * ((hi.toRat.1 * ((x.hi.toRat.2 * d.val.natAbs : Nat) : Int) -
          x.hi.toRat.1 * (hi.toRat.2 : Int)).natAbs : Int) ≤ x.hi.toRat.1 * (hi.toRat.2 : Int) := by
        have h1' := Int.ofNat_le.mpr h1
        rw [Int.natCast_mul, hxabs] at h1'
        exact h1'
      omega
    exact Classical.byContradiction fun hle0 => by
      have : hi.toRat.1 * ((x.hi.toRat.2 * d.val.natAbs : Nat) : Int) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)
      omega
  have hhi_nz : hi.iszero = false := by
    cases hz : hi.iszero with
    | false => rfl
    | true => have := DivisionZero.numerator_of_iszero .f64 hi hz; omega
  have hif_false : (JuliaLean.base.float.iszero_float (JuliaLean.base.float.div_IEEEFloat x.hi (JuliaLean.base.float.floatOfInt .f64 d)) ||
      !JuliaLean.base.float.isfinite_IEEEFloat (JuliaLean.base.float.div_IEEEFloat x.hi (JuliaLean.base.float.floatOfInt .f64 d))) = false := by
    change (JuliaLean.base.float.iszero_float hi || !JuliaLean.base.float.isfinite_IEEEFloat hi) = false
    rw [JuliaLean.Proofs.base.float.iszero_float_eq, JuliaLean.Proofs.base.float.isfinite_IEEEFloat_eq]
    simp [hhi_nz, hhi_fin]
  simp only [hif_false, Bool.false_eq_true, ↓reduceIte]
  have hy_bd : f64AbsLe y (2 ^ 31) := by
    refine ⟨hy_ex.1, ?_⟩; rw [hy_ex.2, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_right _ (by omega)
  let uh := JuliaLean.base.float.mul_IEEEFloat hi y
  let ul := JuliaLean.C.jlFmaFloat hi y (JuliaLean.base.float.neg_IEEEFloat uh)
  have hm12 := mul12_f64AbsLe (p := 64) (q := 31) (by decide) hhi_bd hy_bd
  have huh_bd : f64AbsLe uh (2 ^ 95) := mul_f64AbsLe_pow2 (p := 64) (q := 31) (by decide) hhi_bd hy_bd
  have huh_fin : uh.isfinite = true := huh_bd.1
  have hmul12_eq : mul12IEEE f64Arithmetic JuliaLean.base.int.ifelse hi y = (uh, ul) := by
    unfold mul12IEEE JuliaLean.base.int.ifelse; dsimp only [f64Arithmetic, fvArithmetic]
    have hf : JuliaLean.base.float.isfinite_IEEEFloat uh = true := by
      rw [JuliaLean.Proofs.base.float.isfinite_IEEEFloat_eq]; exact huh_fin
    simp [hf, uh, ul]
  have hul_bd : f64AbsLe ul (2 ^ 96) := by
    have h2 := hm12.2; rw [hmul12_eq] at h2; exact h2
  have hul_fin : ul.isfinite = true := hul_bd.1
  have hmul12_eq' : mul12IEEE f64Arithmetic JuliaLean.base.int.ifelse hi y = (uh, ul) := hmul12_eq
  dsimp only [f64Arithmetic, fvArithmetic, hi, y] at hmul12_eq'
  rw [hmul12_eq']
  have hrr_err : ∀ (n : Int) (dn : Nat) (s : Bool), 0 < dn →
      (Fl.roundRat n dn s : F64).isfinite = true →
      2 ^ 53 * ((Fl.roundRat n dn s : F64).toRat.1 * (dn : Int) - n * ((Fl.roundRat n dn s : F64).toRat.2 : Int)).natAbs ≤
        (n.natAbs + dn) * (Fl.roundRat n dn s : F64).toRat.2 := by
    intro n dn s hdn hfn
    by_cases hn0 : n = 0
    · subst n
      have : (Fl.roundRat 0 dn s : F64) = Fl.zero s := by simp [Fl.roundRat, show dn ≠ 0 by omega]
      rw [this, DivisionZero.zero_rat_numerator .f64 s]; simp
    · by_cases he : -1022 ≤ Fl.floorLog2Rat n.natAbs dn
      · exact Nat.le_trans (round64_relativeError n dn s hn0 hdn he hfn)
          (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      · have hhs := RationalError.roundRat_half_spacing_abs .f64 n dn s hdn hfn
        dsimp only at hhs
        have hk : RationalError.roundingScale FTy.f64.fmt n dn = -1074 := by
          unfold RationalError.roundingScale; change max (Fl.floorLog2Rat n.natAbs dn - 52) (-1074) = -1074; omega
        rw [hk] at hhs
        have h1 : (-(-1074 : Int)).toNat = 1074 := rfl
        have h2 : (-1074 : Int).toNat = 0 := rfl
        rw [h1, h2, Nat.pow_zero, Nat.mul_one] at hhs
        change 2 * ((Fl.roundRat n dn s : F64).toRat.1 * (dn : Int) -
            n * ((Fl.roundRat n dn s : F64).toRat.2 : Int)).natAbs * 2 ^ 1074 ≤
            dn * (Fl.roundRat n dn s : F64).toRat.2 at hhs
        have hpow : 2 ^ 53 ≤ 2 * 2 ^ 1074 := by decide
        have h3 : 2 ^ 53 * ((Fl.roundRat n dn s : F64).toRat.1 * (dn : Int) -
            n * ((Fl.roundRat n dn s : F64).toRat.2 : Int)).natAbs ≤
            dn * (Fl.roundRat n dn s : F64).toRat.2 :=
          Nat.le_trans (by
            have := Nat.mul_le_mul_right ((Fl.roundRat n dn s : F64).toRat.1 * (dn : Int) -
              n * ((Fl.roundRat n dn s : F64).toRat.2 : Int)).natAbs hpow
            simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this)
            (by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hhs)
        exact Nat.le_trans h3 (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  have hd_eq_x : ((x.hi.toRat.2 * d.val.natAbs : Nat) : Int) = d.val * (x.hi.toRat.2 : Int) := by
    rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg (by omega)]; ac_rfl
  have hhi_err_16 : (16 : Int) * ((hi.toRat.1 * d.val * (x.hi.toRat.2 : Int) -
      x.hi.toRat.1 * (hi.toRat.2 : Int)).natAbs : Int) ≤ x.hi.toRat.1 * (hi.toRat.2 : Int) := by
    have h1 : 16 * (hi.toRat.1 * ((x.hi.toRat.2 * d.val.natAbs : Nat) : Int) -
        x.hi.toRat.1 * (hi.toRat.2 : Int)).natAbs ≤ x.hi.toRat.1.natAbs * hi.toRat.2 :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 16 ≤ 2 ^ 53)) hhi_err
    rw [hd_eq_x, ← Int.mul_assoc] at h1
    have h1' := Int.ofNat_le.mpr h1
    simp only [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hxh_pos)] at h1'
    exact h1'
  have hhi_d_le : hi.toRat.1 * d.val ≤ 2 * m * (hi.toRat.2 : Int) := by
    have h2 : 16 * (hi.toRat.1 * d.val * (x.hi.toRat.2 : Int)) ≤ 17 * (x.hi.toRat.1 * (hi.toRat.2 : Int)) := by omega
    have h3 : 16 * 16 * (hi.toRat.1 * d.val) * (x.hi.toRat.2 : Int) ≤
        17 * 17 * m * (hi.toRat.2 : Int) * (x.hi.toRat.2 : Int) := by
      have ha : 16 * (16 * (hi.toRat.1 * d.val * (x.hi.toRat.2 : Int))) ≤
          16 * (17 * (x.hi.toRat.1 * (hi.toRat.2 : Int))) := Int.mul_le_mul_of_nonneg_left h2 (by decide)
      have hb : 17 * ((16 * x.hi.toRat.1) * (hi.toRat.2 : Int)) ≤
          17 * ((17 * m * (x.hi.toRat.2 : Int)) * (hi.toRat.2 : Int)) :=
        Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right hxh_hi (by omega)) (by decide)
      grind
    have h4 := Int.le_of_mul_le_mul_right h3 (Int.natCast_pos.mpr hdx)
    have : 289 * m * (hi.toRat.2 : Int) ≤ 512 * m * (hi.toRat.2 : Int) :=
      Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right (by decide) (by omega)) (by omega)
    grind
  have hhi_d_ge : 7 * m * (hi.toRat.2 : Int) ≤ 8 * (hi.toRat.1 * d.val) := by
    have h2 : 15 * (x.hi.toRat.1 * (hi.toRat.2 : Int)) ≤ 16 * (hi.toRat.1 * d.val * (x.hi.toRat.2 : Int)) := by omega
    have h3 : 15 * 15 * m * (hi.toRat.2 : Int) * (x.hi.toRat.2 : Int) ≤
        16 * 16 * (hi.toRat.1 * d.val) * (x.hi.toRat.2 : Int) := by
      have ha : 15 * ((15 * m * (x.hi.toRat.2 : Int)) * (hi.toRat.2 : Int)) ≤
          15 * ((16 * x.hi.toRat.1) * (hi.toRat.2 : Int)) :=
        Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right hxh_lo (by omega)) (by decide)
      have hb : 16 * (15 * (x.hi.toRat.1 * (hi.toRat.2 : Int))) ≤
          16 * (16 * (hi.toRat.1 * d.val * (x.hi.toRat.2 : Int))) := Int.mul_le_mul_of_nonneg_left h2 (by decide)
      grind
    have h4 := Int.le_of_mul_le_mul_right h3 (Int.natCast_pos.mpr hdx)
    have : 224 * m * (hi.toRat.2 : Int) ≤ 225 * m * (hi.toRat.2 : Int) :=
      Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right (by decide) (by omega)) (by omega)
    grind
  have hhi_y_exact : uh = Fl.roundRat (hi.toRat.1 * y.toRat.1) (hi.toRat.2 * y.toRat.2) (hi.signbit != y.signbit) := by
    simp only [uh, JuliaLean.base.float.mul_IEEEFloat, JuliaLean.base.float.mul_float,
      JuliaLean.C.jlMulFloat, DivisionZero.finish_ieee, JuliaLean.C.floatMul,
      DivisionZero.finite_not_nan hi hhi_fin, DivisionZero.finite_not_nan y hy_ex.1,
      DivisionZero.finite_not_inf hi hhi_fin, DivisionZero.finite_not_inf y hy_ex.1,
      Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have huh_err : 2 ^ 53 * (uh.toRat.1 * (hi.toRat.2 : Int) - hi.toRat.1 * d.val * (uh.toRat.2 : Int)).natAbs ≤
      (hi.toRat.1.natAbs * d.val.natAbs + hi.toRat.2) * uh.toRat.2 := by
    have h1 := hrr_err (hi.toRat.1 * y.toRat.1) (hi.toRat.2 * y.toRat.2) (hi.signbit != y.signbit)
      (Nat.mul_pos hdh hdy) (hhi_y_exact ▸ huh_fin)
    rw [← hhi_y_exact, hy_ex.2] at h1
    have hL : (uh.toRat.1 * ((hi.toRat.2 * y.toRat.2 : Nat) : Int) -
        hi.toRat.1 * (d.val * (y.toRat.2 : Int)) * (uh.toRat.2 : Int)).natAbs =
        (uh.toRat.1 * (hi.toRat.2 : Int) - hi.toRat.1 * d.val * (uh.toRat.2 : Int)).natAbs * y.toRat.2 := by
      have : uh.toRat.1 * ((hi.toRat.2 * y.toRat.2 : Nat) : Int) -
          hi.toRat.1 * (d.val * (y.toRat.2 : Int)) * (uh.toRat.2 : Int) =
          (uh.toRat.1 * (hi.toRat.2 : Int) - hi.toRat.1 * d.val * (uh.toRat.2 : Int)) * (y.toRat.2 : Int) := by
        rw [Int.natCast_mul]; grind
      rw [this, Int.natAbs_mul, Int.natAbs_natCast]
    have hR : ((hi.toRat.1 * (d.val * (y.toRat.2 : Int))).natAbs + hi.toRat.2 * y.toRat.2) * uh.toRat.2 =
        (hi.toRat.1.natAbs * d.val.natAbs + hi.toRat.2) * uh.toRat.2 * y.toRat.2 := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, ← Nat.mul_assoc, ← Nat.add_mul]; ac_rfl
    rw [hL, hR] at h1
    exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_assoc] using h1) hdy
  have hduh := toRat_den_pos uh huh_fin
  have hdul := toRat_den_pos ul hul_fin
  have huh_hi_err : 1024 * (uh.toRat.1 * (hi.toRat.2 : Int) - hi.toRat.1 * d.val * (uh.toRat.2 : Int)).natAbs ≤
      3 * m.natAbs * hi.toRat.2 * uh.toRat.2 := by
    have h1 : 1024 * (uh.toRat.1 * (hi.toRat.2 : Int) - hi.toRat.1 * d.val * (uh.toRat.2 : Int)).natAbs ≤
        (hi.toRat.1.natAbs * d.val.natAbs + hi.toRat.2) * uh.toRat.2 :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 1024 ≤ 2 ^ 53)) huh_err
    have h2 : hi.toRat.1.natAbs * d.val.natAbs + hi.toRat.2 ≤ 3 * m.natAbs * hi.toRat.2 := by
      have hhd_nat : hi.toRat.1.natAbs * d.val.natAbs ≤ 2 * m.natAbs * hi.toRat.2 := by
        apply Int.ofNat_le.mp
        simp only [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hhi_pos),
          Int.ofNat_natAbs_of_nonneg (by omega : 0 ≤ d.val),
          Int.ofNat_natAbs_of_nonneg (by omega : 0 ≤ m)]
        exact hhi_d_le
      have h2_b : hi.toRat.2 ≤ m.natAbs * hi.toRat.2 := Nat.le_mul_of_pos_left _ (by omega)
      have h3m : 2 * m.natAbs * hi.toRat.2 + m.natAbs * hi.toRat.2 = 3 * m.natAbs * hi.toRat.2 := by
        rw [show (3 : Nat) = 2 + 1 from rfl, Nat.add_mul, Nat.one_mul, Nat.add_mul]
      rw [← h3m]
      exact Nat.add_le_add hhd_nat h2_b
    exact Nat.le_trans h1 (Nat.mul_le_mul_right _ h2)
  have hx_uh_err : 256 * (x.hi.toRat.1 * (uh.toRat.2 : Int) - uh.toRat.1 * (x.hi.toRat.2 : Int)).natAbs ≤
      m.natAbs * x.hi.toRat.2 * uh.toRat.2 := by
    have htri : (x.hi.toRat.1 * (uh.toRat.2 : Int) - uh.toRat.1 * (x.hi.toRat.2 : Int)).natAbs * hi.toRat.2 ≤
        (hi.toRat.1 * (d.val * (x.hi.toRat.2 : Int)) - x.hi.toRat.1 * (hi.toRat.2 : Int)).natAbs * uh.toRat.2 +
        (uh.toRat.1 * (hi.toRat.2 : Int) - hi.toRat.1 * d.val * (uh.toRat.2 : Int)).natAbs * x.hi.toRat.2 := by
      have hid : (x.hi.toRat.1 * (uh.toRat.2 : Int) - uh.toRat.1 * (x.hi.toRat.2 : Int)) * (hi.toRat.2 : Int) =
          -(hi.toRat.1 * (d.val * (x.hi.toRat.2 : Int)) - x.hi.toRat.1 * (hi.toRat.2 : Int)) * (uh.toRat.2 : Int) -
          (uh.toRat.1 * (hi.toRat.2 : Int) - hi.toRat.1 * d.val * (uh.toRat.2 : Int)) * (x.hi.toRat.2 : Int) := by grind
      have h1 := congrArg Int.natAbs hid
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
      rw [h1]
      have h2 := Int.natAbs_sub_le
        (-(hi.toRat.1 * (d.val * (x.hi.toRat.2 : Int)) - x.hi.toRat.1 * (hi.toRat.2 : Int)) * (uh.toRat.2 : Int))
        ((uh.toRat.1 * (hi.toRat.2 : Int) - hi.toRat.1 * d.val * (uh.toRat.2 : Int)) * (x.hi.toRat.2 : Int))
      simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at h2
      exact h2
    have hA : 2048 * (hi.toRat.1 * (d.val * (x.hi.toRat.2 : Int)) -
        x.hi.toRat.1 * (hi.toRat.2 : Int)).natAbs ≤ 2 * m.natAbs * x.hi.toRat.2 * hi.toRat.2 := by
      have h1 : 2048 * (hi.toRat.1 * ((x.hi.toRat.2 * d.val.natAbs : Nat) : Int) -
          x.hi.toRat.1 * (hi.toRat.2 : Int)).natAbs ≤ x.hi.toRat.1.natAbs * hi.toRat.2 :=
        Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 2048 ≤ 2 ^ 53)) hhi_err
      rw [hd_eq_x] at h1
      have h2 : x.hi.toRat.1.natAbs ≤ 2 * m.natAbs * x.hi.toRat.2 := by
        apply Int.ofNat_le.mp
        simp only [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hxh_pos),
          Int.ofNat_natAbs_of_nonneg (by omega : 0 ≤ m)]
        have h17_32 : (17 : Int) * m * (x.hi.toRat.2 : Int) ≤ 32 * m * (x.hi.toRat.2 : Int) :=
          Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right (by decide) (by omega)) (Int.natCast_nonneg _)
        have h32 : (16 : Int) * x.hi.toRat.1 ≤ 16 * (2 * m * (x.hi.toRat.2 : Int)) := by
          have h32eq : (32 : Int) * m * (x.hi.toRat.2 : Int) = 16 * (2 * m * (x.hi.toRat.2 : Int)) := by
            rw [show (32 : Int) = 16 * 2 from rfl]; ac_rfl
          rw [← h32eq]
          exact Int.le_trans hxh_hi h17_32
        exact Int.le_of_mul_le_mul_left h32 (by decide)
      exact Nat.le_trans h1 (Nat.mul_le_mul_right _ h2)
    apply Nat.le_of_mul_le_mul_right _ hdh
    have hstep1 := Nat.mul_le_mul_left 1024 htri
    have hstep2 : 1024 * ((hi.toRat.1 * (d.val * (x.hi.toRat.2 : Int)) - x.hi.toRat.1 * (hi.toRat.2 : Int)).natAbs * uh.toRat.2) ≤
        m.natAbs * x.hi.toRat.2 * hi.toRat.2 * uh.toRat.2 := by
      have := Nat.mul_le_mul_right uh.toRat.2 hA; grind
    have hstep3 : 1024 * ((uh.toRat.1 * (hi.toRat.2 : Int) - hi.toRat.1 * d.val * (uh.toRat.2 : Int)).natAbs * x.hi.toRat.2) ≤
        3 * m.natAbs * hi.toRat.2 * uh.toRat.2 * x.hi.toRat.2 := by
      have := Nat.mul_le_mul_right x.hi.toRat.2 huh_hi_err; grind
    grind
  have hrr_m_bd : ∀ (n : Int) (dn : Nat) (s : Bool) (K : Nat),
      0 < dn → K ≤ 32 →
      256 * n.natAbs ≤ K * m.natAbs * dn →
      (Fl.roundRat n dn s : F64).isfinite = true →
      256 * (Fl.roundRat n dn s : F64).toRat.1.natAbs ≤ (K + 1) * m.natAbs * (Fl.roundRat n dn s : F64).toRat.2 := by
    intro n dn s K hdn hK hnb hfn
    let w : F64 := Fl.roundRat n dn s
    have herr := hrr_err n dn s hdn hfn
    have hsmall : 256 * (w.toRat.1 * (dn : Int) - n * (w.toRat.2 : Int)).natAbs ≤
        m.natAbs * dn * w.toRat.2 := by
      have h1 : n.natAbs + dn ≤ 2 ^ 45 * (m.natAbs * dn) := by
        have hmpos : 1 ≤ m.natAbs := by omega
        have hdnle : dn ≤ 1 * (m.natAbs * dn) := by rw [Nat.one_mul]; exact Nat.le_mul_of_pos_left _ hmpos
        have hnle : n.natAbs ≤ 32 * (m.natAbs * dn) := by
          have h1' : n.natAbs ≤ 256 * n.natAbs := Nat.le_mul_of_pos_left _ (by decide)
          have h2' : K * m.natAbs * dn ≤ 32 * (m.natAbs * dn) := by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hK
          exact Nat.le_trans h1' (Nat.le_trans hnb h2')
        have h33 : 32 * (m.natAbs * dn) + 1 * (m.natAbs * dn) ≤ 2 ^ 45 * (m.natAbs * dn) := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
        exact Nat.le_trans (Nat.add_le_add hnle hdnle) h33
      have h2 : 2 ^ 53 * (w.toRat.1 * (dn : Int) - n * (w.toRat.2 : Int)).natAbs ≤
          2 ^ 45 * (m.natAbs * dn) * w.toRat.2 :=
        Nat.le_trans herr (Nat.mul_le_mul_right _ h1)
      have h256 : 2 ^ 45 * 256 = 2 ^ 53 := by decide
      have h3 : 2 ^ 45 * (256 * (w.toRat.1 * (dn : Int) - n * (w.toRat.2 : Int)).natAbs) ≤
          2 ^ 45 * (m.natAbs * dn * w.toRat.2) := by grind
      exact Nat.le_of_mul_le_mul_left h3 (Nat.two_pow_pos 45)
    have htri := Int.natAbs_add_le (w.toRat.1 * (dn : Int) - n * (w.toRat.2 : Int)) (n * (w.toRat.2 : Int))
    rw [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at htri
    apply Nat.le_of_mul_le_mul_right _ hdn
    have hmul := Nat.mul_le_mul_left 256 htri
    have hn2 := Nat.mul_le_mul_right w.toRat.2 hnb
    grind
  have hadd_m : ∀ (u v : F64) (K₁ K₂ : Nat),
      u.isfinite = true → v.isfinite = true → K₁ + K₂ ≤ 32 →
      256 * u.toRat.1.natAbs ≤ K₁ * m.natAbs * u.toRat.2 →
      256 * v.toRat.1.natAbs ≤ K₂ * m.natAbs * v.toRat.2 →
      (JuliaLean.base.float.add_IEEEFloat u v).isfinite = true →
      256 * (JuliaLean.base.float.add_IEEEFloat u v).toRat.1.natAbs ≤
        (K₁ + K₂ + 1) * m.natAbs * (JuliaLean.base.float.add_IEEEFloat u v).toRat.2 := by
    intro u v K₁ K₂ hu hv hK huB hvB huvf
    have hdu := toRat_den_pos u hu; have hdv := toRat_den_pos v hv
    have heq : JuliaLean.base.float.add_IEEEFloat u v =
        Fl.roundRat (u.toRat.1 * (v.toRat.2 : Int) + v.toRat.1 * (u.toRat.2 : Int))
          (u.toRat.2 * v.toRat.2) (u.signbit && v.signbit) := by
      simp only [JuliaLean.base.float.add_IEEEFloat, JuliaLean.base.float.add_float,
        JuliaLean.C.jlAddFloat, DivisionZero.finish_ieee, JuliaLean.C.floatAdd,
        DivisionZero.finite_not_nan u hu, DivisionZero.finite_not_nan v hv,
        DivisionZero.finite_not_inf u hu, DivisionZero.finite_not_inf v hv,
        Bool.false_eq_true, ↓reduceIte]
    rw [heq] at huvf ⊢
    apply hrr_m_bd _ _ _ (K₁ + K₂) (Nat.mul_pos hdu hdv) hK _ huvf
    have ht := Int.natAbs_add_le (u.toRat.1 * (v.toRat.2 : Int)) (v.toRat.1 * (u.toRat.2 : Int))
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at ht
    have h1 := Nat.mul_le_mul_right v.toRat.2 huB
    have h2 := Nat.mul_le_mul_right u.toRat.2 hvB
    grind
  have hsub_m : ∀ (u v : F64) (K₁ K₂ : Nat),
      u.isfinite = true → v.isfinite = true → K₁ + K₂ ≤ 32 →
      256 * u.toRat.1.natAbs ≤ K₁ * m.natAbs * u.toRat.2 →
      256 * v.toRat.1.natAbs ≤ K₂ * m.natAbs * v.toRat.2 →
      (JuliaLean.base.float.sub_IEEEFloat u v).isfinite = true →
      256 * (JuliaLean.base.float.sub_IEEEFloat u v).toRat.1.natAbs ≤
        (K₁ + K₂ + 1) * m.natAbs * (JuliaLean.base.float.sub_IEEEFloat u v).toRat.2 := by
    intro u v K₁ K₂ hu hv hK huB hvB huvf
    rw [sub_IEEEFloat_eq_add_neg u v hu hv, DivisionZero.neg_source .f64 v hv] at huvf ⊢
    have hnv := neg_toRat_f64 v hv
    apply hadd_m u v.neg K₁ K₂ hu hnv.1 hK huB _ huvf
    rw [hnv.2.1, Int.natAbs_neg]; exact hvB
  let s1 := JuliaLean.base.float.sub_IEEEFloat x.hi uh
  have hs1_bd := sub_f64AbsLe_pow2 (p := 95) (by decide)
    (f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by decide)) hxhi_bd) huh_bd
  have hs1_m : 256 * s1.toRat.1.natAbs ≤ 2 * m.natAbs * s1.toRat.2 := by
    have hnu := neg_toRat_f64 uh huh_fin
    have hsub : s1 = Fl.roundRat (x.hi.toRat.1 * (uh.toRat.2 : Int) - uh.toRat.1 * (x.hi.toRat.2 : Int))
        (x.hi.toRat.2 * uh.toRat.2) (x.hi.signbit && !uh.signbit) := by
      simp only [s1, sub_IEEEFloat_eq_add_neg x.hi uh hx1 huh_fin, DivisionZero.neg_source .f64 uh huh_fin,
        JuliaLean.base.float.add_IEEEFloat, JuliaLean.base.float.add_float,
        JuliaLean.C.jlAddFloat, DivisionZero.finish_ieee, JuliaLean.C.floatAdd,
        DivisionZero.finite_not_nan x.hi hx1, DivisionZero.finite_not_inf x.hi hx1,
        DivisionZero.finite_not_nan uh.neg hnu.1, DivisionZero.finite_not_inf uh.neg hnu.1,
        hnu.2.1, hnu.2.2, Bool.false_eq_true, ↓reduceIte, Int.neg_mul, ← Int.sub_eq_add_neg]
    rw [hsub]
    exact hrr_m_bd _ _ _ 1 (Nat.mul_pos hdx hduh) (by decide) (by simpa only [Nat.one_mul, Nat.mul_assoc] using hx_uh_err)
      (hsub ▸ hs1_bd.1)
  have hul_m : 256 * ul.toRat.1.natAbs ≤ 2 * m.natAbs * ul.toRat.2 := by
    have hnu := neg_toRat_f64 uh huh_fin
    have hfma : ul = Fl.roundRat (hi.toRat.1 * d.val * (uh.toRat.2 : Int) - uh.toRat.1 * (hi.toRat.2 : Int))
        (hi.toRat.2 * uh.toRat.2) ((hi.signbit != y.signbit) && !uh.signbit) := by
      have hns : (JuliaLean.base.float.FTy.f64.fmt == single) = false := rfl
      have h1 : ul = Fl.roundRat (hi.toRat.1 * y.toRat.1 * (uh.toRat.2 : Int) +
          (-uh.toRat.1) * ((hi.toRat.2 * y.toRat.2 : Nat) : Int))
          (hi.toRat.2 * y.toRat.2 * uh.toRat.2)
          ((hi.signbit != y.signbit) && !uh.signbit) := by
        simp only [ul, DivisionZero.neg_source .f64 uh huh_fin,
          JuliaLean.C.jlFmaFloat, DivisionZero.finish_ieee, hns,
          Bool.false_eq_true, ↓reduceIte, JuliaLean.C.floatFma,
          DivisionZero.finite_not_nan hi hhi_fin, DivisionZero.finite_not_nan y hy_ex.1,
          DivisionZero.finite_not_nan uh.neg hnu.1,
          DivisionZero.finite_not_inf hi hhi_fin, DivisionZero.finite_not_inf y hy_ex.1,
          DivisionZero.finite_not_inf uh.neg hnu.1, hnu.2.1, hnu.2.2, Bool.false_and, Bool.false_or]
      rw [h1, hy_ex.2]
      have hnum_eq : hi.toRat.1 * (d.val * (y.toRat.2 : Int)) * (uh.toRat.2 : Int) +
          -uh.toRat.1 * ((hi.toRat.2 * y.toRat.2 : Nat) : Int) =
          (hi.toRat.1 * d.val * (uh.toRat.2 : Int) - uh.toRat.1 * (hi.toRat.2 : Int)) * (y.toRat.2 : Int) := by
        rw [Int.natCast_mul]; grind
      rw [hnum_eq, show hi.toRat.2 * y.toRat.2 * uh.toRat.2 = (hi.toRat.2 * uh.toRat.2) * y.toRat.2 by ac_rfl]
      exact RoundTrip.roundRat_common_factor (f := double) _ (hi.toRat.2 * uh.toRat.2) y.toRat.2 _
        (Nat.mul_pos hdh hduh) hdy
    rw [hfma]
    apply hrr_m_bd _ _ _ 1 (Nat.mul_pos hdh hduh) (by decide) _ (hfma ▸ hul_fin)
    have hsw : (hi.toRat.1 * d.val * (uh.toRat.2 : Int) - uh.toRat.1 * (hi.toRat.2 : Int)).natAbs =
        (uh.toRat.1 * (hi.toRat.2 : Int) - hi.toRat.1 * d.val * (uh.toRat.2 : Int)).natAbs := by omega
    rw [hsw]; grind
  let s2 := JuliaLean.base.float.sub_IEEEFloat s1 ul
  have hs2_bd := sub_f64AbsLe_pow2 (p := 96) (by decide) hs1_bd hul_bd
  have hs2_m := hsub_m s1 ul 2 2 hs1_bd.1 hul_fin (by decide) hs1_m hul_m hs2_bd.1
  let a1 := JuliaLean.base.float.add_IEEEFloat s2 x.lo
  have ha1_bd := add_f64AbsLe_pow2 (p := 97) (by decide) hs2_bd
    (f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by decide)) hxlo_bd)
  have ha1_m := hadd_m s2 x.lo 5 1 hs2_bd.1 hx2 (by decide) hs2_m
    (by rw [Nat.one_mul]; exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 256 ≤ 2 ^ 53)) hxlo) ha1_bd.1
  let m0 := JuliaLean.base.float.mul_IEEEFloat hi (JuliaLean.base.float.zero_float .f64)
  have hm0_bd := mul_f64AbsLe_pow2 (p := 64) (q := 0) (by decide) hhi_bd
    (f64AbsLe_mono (by decide : 0 ≤ 2 ^ 0) f64AbsLe_zero_float)
  have hm0_z : m0.toRat.1 = 0 := by
    have hzfin : (JuliaLean.base.float.zero_float .f64).isfinite = true := by decide
    have heq : m0 = Fl.zero (hi.signbit != false) := by
      simp only [m0, JuliaLean.base.float.mul_IEEEFloat, JuliaLean.base.float.mul_float,
        JuliaLean.C.jlMulFloat, DivisionZero.finish_ieee, JuliaLean.C.floatMul,
        DivisionZero.finite_not_nan hi hhi_fin, DivisionZero.finite_not_nan _ hzfin,
        DivisionZero.finite_not_inf hi hhi_fin, DivisionZero.finite_not_inf _ hzfin,
        Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, toRat_zero_f64, Int.mul_zero]
      have hd0 : hi.toRat.2 * (Fl.zero false : F64).toRat.2 ≠ 0 :=
        Nat.ne_of_gt (Nat.mul_pos hdh (toRat_den_pos _ hzfin))
      have hsb0 : (Fl.zero false : F64).signbit = false := by decide
      change Fl.roundRat 0 (hi.toRat.2 * (Fl.zero false : F64).toRat.2) (hi.signbit != (Fl.zero false : F64).signbit) = _
      rw [hsb0]; simp [Fl.roundRat, hd0]
    rw [heq, DivisionZero.zero_rat_numerator .f64 _]
  let num := JuliaLean.base.float.sub_IEEEFloat a1 m0
  have hnum_bd := sub_f64AbsLe_pow2 (p := 98) (by decide) ha1_bd
    (f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by decide)) hm0_bd)
  have hnum_m := hsub_m a1 m0 7 0 ha1_bd.1 hm0_bd.1 (by decide) ha1_m (by rw [hm0_z]; simp) hnum_bd.1
  let lo := JuliaLean.base.float.div_IEEEFloat num y
  have hy_ge1 : y.toRat.2 ≤ y.toRat.1.natAbs := by
    rw [hy_ex.2, Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hlo_bd := div_f64AbsLe_pow2 (p := 99) (by decide) hnum_bd hy_ex.1 hy_ge1
  have hlo_fin : lo.isfinite = true := hlo_bd.1
  have hdlo := toRat_den_pos lo hlo_fin
  have hdnum := toRat_den_pos num hnum_bd.1
  have hlo_rr : lo = Fl.roundRat num.toRat.1 (num.toRat.2 * d.val.natAbs) (num.signbit != y.signbit) := by
    have heq := DivisionArguments.div_eq_roundRat .f64 num y hnum_bd.1 hy_ex.1 hy_nz
    have hn : DivisionArguments.normalizedNumerator (T := .f64) num y = num.toRat.1 * (y.toRat.2 : Int) := by
      unfold DivisionArguments.normalizedNumerator; rw [if_neg (by omega)]
    have hd : DivisionArguments.normalizedDenominator (T := .f64) num y = num.toRat.2 * (d.val.natAbs * y.toRat.2) := by
      unfold DivisionArguments.normalizedDenominator; rw [hy_ex.2, Int.natAbs_mul, Int.natAbs_natCast]
    rw [show lo = JuliaLean.base.float.div_IEEEFloat num y from rfl, heq, hn, hd,
      show num.toRat.2 * (d.val.natAbs * y.toRat.2) = (num.toRat.2 * d.val.natAbs) * y.toRat.2 by ac_rfl]
    exact RoundTrip.roundRat_common_factor (f := double) num.toRat.1 (num.toRat.2 * d.val.natAbs) y.toRat.2 _
      (Nat.mul_pos hdnum (by omega)) hdy
  have hlo_md : 256 * lo.toRat.1.natAbs * d.val.natAbs ≤ 9 * m.natAbs * lo.toRat.2 := by
    have herr := hrr_err num.toRat.1 (num.toRat.2 * d.val.natAbs) (num.signbit != y.signbit)
      (Nat.mul_pos hdnum (by omega)) (hlo_rr ▸ hlo_fin)
    rw [← hlo_rr] at herr
    have htri := Int.natAbs_add_le
      (lo.toRat.1 * ((num.toRat.2 * d.val.natAbs : Nat) : Int) - num.toRat.1 * (lo.toRat.2 : Int))
      (num.toRat.1 * (lo.toRat.2 : Int))
    rw [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at htri
    have hsmall : 256 * (lo.toRat.1 * ((num.toRat.2 * d.val.natAbs : Nat) : Int) -
        num.toRat.1 * (lo.toRat.2 : Int)).natAbs ≤ m.natAbs * num.toRat.2 * lo.toRat.2 := by
      have h1 : num.toRat.1.natAbs + num.toRat.2 * d.val.natAbs ≤ 2 ^ 45 * (m.natAbs * num.toRat.2) := by
        have hd_le_m : d.val.natAbs ≤ m.natAbs := by omega
        have : num.toRat.2 * d.val.natAbs ≤ m.natAbs * num.toRat.2 := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hd_le_m
        grind
      have h2 := Nat.le_trans herr (Nat.mul_le_mul_right lo.toRat.2 h1)
      have h256 : 2 ^ 45 * 256 = 2 ^ 53 := by decide
      have h3 : 2 ^ 45 * (256 * (lo.toRat.1 * ((num.toRat.2 * d.val.natAbs : Nat) : Int) -
          num.toRat.1 * (lo.toRat.2 : Int)).natAbs) ≤ 2 ^ 45 * (m.natAbs * num.toRat.2 * lo.toRat.2) := by grind
      exact Nat.le_of_mul_le_mul_left h3 (Nat.two_pow_pos 45)
    apply Nat.le_of_mul_le_mul_right _ hdnum
    have hmul := Nat.mul_le_mul_left 256 htri
    have hnum_lo := Nat.mul_le_mul_right lo.toRat.2 hnum_m
    grind
  have hlo_vs_hi : 8 * lo.toRat.1.natAbs * hi.toRat.2 ≤ hi.toRat.1.natAbs * lo.toRat.2 := by
    have hm_vs_hi : 7 * m.natAbs * hi.toRat.2 ≤ 8 * hi.toRat.1.natAbs * d.val.natAbs := by
      apply Int.ofNat_le.mp
      simp only [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg (by omega : 0 ≤ m),
        Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hhi_pos),
        Int.ofNat_natAbs_of_nonneg (by omega : 0 ≤ d.val)]
      change (7 : Int) * m * (hi.toRat.2 : Int) ≤ 8 * hi.toRat.1 * d.val
      rw [Int.mul_assoc 8]
      exact hhi_d_ge
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < d.val.natAbs)
    have h1 := Nat.mul_le_mul_right hi.toRat.2 hlo_md
    have h2 := Nat.mul_le_mul_right lo.toRat.2 hm_vs_hi
    grind
  have hcan_bd := canonicalize2_f64AbsLe (p := 99) (by decide)
    (f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by decide)) hhi_bd) hlo_bd
  dsimp only [canonicalize2] at hcan_bd ⊢
  let ch := JuliaLean.base.float.add_IEEEFloat hi lo
  let cd := JuliaLean.base.float.sub_IEEEFloat hi ch
  let cl := JuliaLean.base.float.add_IEEEFloat cd lo
  have hch_fin : ch.isfinite = true := hcan_bd.1.1
  have hcl_fin : cl.isfinite = true := hcan_bd.2.1
  have hcd_bd := sub_f64AbsLe_pow2 (p := 100) (by decide)
    (f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by decide)) hhi_bd) hcan_bd.1
  have hdch := toRat_den_pos ch hch_fin
  have hdcd := toRat_den_pos cd hcd_bd.1
  have hdcl := toRat_den_pos cl hcl_fin
  have hhi_ge_half2 : hi.toRat.2 ≤ 2 * hi.toRat.1.natAbs := by
    have : 7 * d.val * (hi.toRat.2 : Int) ≤ 7 * m * (hi.toRat.2 : Int) :=
      Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hd2 (by decide)) (by omega)
    have h1 : 7 * (hi.toRat.2 : Int) * d.val ≤ 8 * hi.toRat.1 * d.val := by grind
    have h2 := Int.le_of_mul_le_mul_right h1 (by omega : 0 < d.val)
    omega
  have hch_err : 256 * (ch.toRat.1 * ((hi.toRat.2 * lo.toRat.2 : Nat) : Int) -
      (hi.toRat.1 * (lo.toRat.2 : Int) + lo.toRat.1 * (hi.toRat.2 : Int)) * (ch.toRat.2 : Int)).natAbs ≤
      hi.toRat.1.natAbs * lo.toRat.2 * ch.toRat.2 := by
    have hadd : ch = Fl.roundRat (hi.toRat.1 * (lo.toRat.2 : Int) + lo.toRat.1 * (hi.toRat.2 : Int))
        (hi.toRat.2 * lo.toRat.2) (hi.signbit && lo.signbit) := by
      simp only [ch, JuliaLean.base.float.add_IEEEFloat, JuliaLean.base.float.add_float,
        JuliaLean.C.jlAddFloat, DivisionZero.finish_ieee, JuliaLean.C.floatAdd,
        DivisionZero.finite_not_nan hi hhi_fin, DivisionZero.finite_not_nan lo hlo_fin,
        DivisionZero.finite_not_inf hi hhi_fin, DivisionZero.finite_not_inf lo hlo_fin,
        Bool.false_eq_true, ↓reduceIte]
    have herr := hrr_err _ (hi.toRat.2 * lo.toRat.2) (hi.signbit && lo.signbit) (Nat.mul_pos hdh hdlo) (hadd ▸ hch_fin)
    rw [← hadd] at herr
    have hbound_n : (hi.toRat.1 * (lo.toRat.2 : Int) + lo.toRat.1 * (hi.toRat.2 : Int)).natAbs +
        hi.toRat.2 * lo.toRat.2 ≤ 4 * (hi.toRat.1.natAbs * lo.toRat.2) := by
      have ht := Int.natAbs_add_le (hi.toRat.1 * (lo.toRat.2 : Int)) (lo.toRat.1 * (hi.toRat.2 : Int))
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at ht
      have h2 := Nat.mul_le_mul_right lo.toRat.2 hhi_ge_half2
      grind
    have h1 := Nat.le_trans herr (Nat.mul_le_mul_right ch.toRat.2 hbound_n)
    have hpow : 4 * 256 ≤ 2 ^ 53 := by decide
    have h2 : 4 * (256 * (ch.toRat.1 * ((hi.toRat.2 * lo.toRat.2 : Nat) : Int) -
        (hi.toRat.1 * (lo.toRat.2 : Int) + lo.toRat.1 * (hi.toRat.2 : Int)) * (ch.toRat.2 : Int)).natAbs) ≤
        4 * (hi.toRat.1.natAbs * lo.toRat.2 * ch.toRat.2) := by
      have hstep := Nat.mul_le_mul_right (ch.toRat.1 * ((hi.toRat.2 * lo.toRat.2 : Nat) : Int) -
        (hi.toRat.1 * (lo.toRat.2 : Int) + lo.toRat.1 * (hi.toRat.2 : Int)) * (ch.toRat.2 : Int)).natAbs hpow
      rw [Nat.mul_assoc] at hstep
      exact Nat.le_trans hstep (by simpa only [Nat.mul_assoc] using h1)
    exact Nat.le_of_mul_le_mul_left h2 (by decide)
  have hch_ge : 3 * hi.toRat.1 * (ch.toRat.2 : Int) ≤ 4 * ch.toRat.1 * (hi.toRat.2 : Int) := by
    apply Int.le_of_mul_le_mul_right _ (Int.natCast_pos.mpr hdlo)
    have hlo_int : 8 * lo.toRat.1 * (hi.toRat.2 : Int) ≥ -(hi.toRat.1 * (lo.toRat.2 : Int)) := by
      have hnat := Int.ofNat_le.mpr hlo_vs_hi
      simp only [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hhi_pos)] at hnat
      change (8 : Int) * (lo.toRat.1.natAbs : Int) * (hi.toRat.2 : Int) ≤ hi.toRat.1 * (lo.toRat.2 : Int) at hnat
      have hneg : -(8 * lo.toRat.1 * (hi.toRat.2 : Int)) ≤ 8 * (lo.toRat.1.natAbs : Int) * (hi.toRat.2 : Int) := by
        have h1 : -lo.toRat.1 ≤ (lo.toRat.1.natAbs : Int) := by omega
        have h2 := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 8)
        have h3 := Int.mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg hi.toRat.2)
        rw [Int.mul_neg, Int.neg_mul] at h3; exact h3
      omega
    have h1 := Int.mul_le_mul_of_nonneg_right hlo_int (Int.natCast_nonneg ch.toRat.2)
    grind
  have hch_pos : 0 < ch.toRat.1 := by
    have hpos_l : 0 < 3 * hi.toRat.1 * (ch.toRat.2 : Int) :=
      Int.mul_pos (Int.mul_pos (by decide) hhi_pos) (Int.natCast_pos.mpr hdch)
    have : 0 < 4 * ch.toRat.1 * (hi.toRat.2 : Int) := by omega
    exact Classical.byContradiction fun hle0 => by
      have : 4 * ch.toRat.1 * (hi.toRat.2 : Int) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (Int.mul_nonpos_of_nonneg_of_nonpos (by decide) (by omega))
          (Int.natCast_nonneg _)
      omega
  have hcd_err : 256 * (cd.toRat.1 * (lo.toRat.2 : Int) + lo.toRat.1 * (cd.toRat.2 : Int)).natAbs * hi.toRat.2 ≤
      2 * hi.toRat.1.natAbs * lo.toRat.2 * cd.toRat.2 := by
    have hnc := neg_toRat_f64 ch hch_fin
    have hsub : cd = Fl.roundRat (hi.toRat.1 * (ch.toRat.2 : Int) - ch.toRat.1 * (hi.toRat.2 : Int))
        (hi.toRat.2 * ch.toRat.2) (hi.signbit && !ch.signbit) := by
      simp only [cd, sub_IEEEFloat_eq_add_neg hi ch hhi_fin hch_fin, DivisionZero.neg_source .f64 ch hch_fin,
        JuliaLean.base.float.add_IEEEFloat, JuliaLean.base.float.add_float,
        JuliaLean.C.jlAddFloat, DivisionZero.finish_ieee, JuliaLean.C.floatAdd,
        DivisionZero.finite_not_nan hi hhi_fin, DivisionZero.finite_not_inf hi hhi_fin,
        DivisionZero.finite_not_nan ch.neg hnc.1, DivisionZero.finite_not_inf ch.neg hnc.1,
        hnc.2.1, hnc.2.2, Bool.false_eq_true, ↓reduceIte, Int.neg_mul, ← Int.sub_eq_add_neg]
    have hcd_fin : cd.isfinite = true := hcd_bd.1
    have herr := hrr_err _ (hi.toRat.2 * ch.toRat.2) (hi.signbit && !ch.signbit) (Nat.mul_pos hdh hdch) (hsub ▸ hcd_fin)
    rw [← hsub] at herr
    have hhi_ch_bd : (hi.toRat.1 * (ch.toRat.2 : Int) - ch.toRat.1 * (hi.toRat.2 : Int)).natAbs +
        hi.toRat.2 * ch.toRat.2 ≤ 4 * (hi.toRat.1.natAbs * ch.toRat.2) := by
      have h1 : (hi.toRat.1 * (ch.toRat.2 : Int) - ch.toRat.1 * (hi.toRat.2 : Int)).natAbs * lo.toRat.2 ≤
          hi.toRat.1.natAbs * ch.toRat.2 * lo.toRat.2 := by
        have hid : (hi.toRat.1 * (ch.toRat.2 : Int) - ch.toRat.1 * (hi.toRat.2 : Int)) * (lo.toRat.2 : Int) =
            -(ch.toRat.1 * ((hi.toRat.2 * lo.toRat.2 : Nat) : Int) -
              (hi.toRat.1 * (lo.toRat.2 : Int) + lo.toRat.1 * (hi.toRat.2 : Int)) * (ch.toRat.2 : Int)) -
            lo.toRat.1 * (hi.toRat.2 : Int) * (ch.toRat.2 : Int) := by rw [Int.natCast_mul]; grind
        have ha := congrArg Int.natAbs hid
        rw [Int.natAbs_mul, Int.natAbs_natCast] at ha
        rw [ha]
        have hb := Int.natAbs_sub_le
          (-(ch.toRat.1 * ((hi.toRat.2 * lo.toRat.2 : Nat) : Int) -
            (hi.toRat.1 * (lo.toRat.2 : Int) + lo.toRat.1 * (hi.toRat.2 : Int)) * (ch.toRat.2 : Int)))
          (lo.toRat.1 * (hi.toRat.2 : Int) * (ch.toRat.2 : Int))
        simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] at hb
        have hlo_ch := Nat.mul_le_mul_right ch.toRat.2 hlo_vs_hi
        grind
      have h2 := Nat.le_of_mul_le_mul_right h1 hdlo
      have h3 := Nat.mul_le_mul_right ch.toRat.2 hhi_ge_half2
      grind
    have hcd_round_err : 256 * (cd.toRat.1 * ((hi.toRat.2 * ch.toRat.2 : Nat) : Int) -
        (hi.toRat.1 * (ch.toRat.2 : Int) - ch.toRat.1 * (hi.toRat.2 : Int)) * (cd.toRat.2 : Int)).natAbs ≤
        hi.toRat.1.natAbs * ch.toRat.2 * cd.toRat.2 := by
      have h1 := Nat.le_trans herr (Nat.mul_le_mul_right cd.toRat.2 hhi_ch_bd)
      have hpow : 4 * 256 ≤ 2 ^ 53 := by decide
      have h2 : 4 * (256 * (cd.toRat.1 * ((hi.toRat.2 * ch.toRat.2 : Nat) : Int) -
          (hi.toRat.1 * (ch.toRat.2 : Int) - ch.toRat.1 * (hi.toRat.2 : Int)) * (cd.toRat.2 : Int)).natAbs) ≤
          4 * (hi.toRat.1.natAbs * ch.toRat.2 * cd.toRat.2) := by
        have hstep := Nat.mul_le_mul_right (cd.toRat.1 * ((hi.toRat.2 * ch.toRat.2 : Nat) : Int) -
          (hi.toRat.1 * (ch.toRat.2 : Int) - ch.toRat.1 * (hi.toRat.2 : Int)) * (cd.toRat.2 : Int)).natAbs hpow
        rw [Nat.mul_assoc] at hstep
        exact Nat.le_trans hstep (by simpa only [Nat.mul_assoc] using h1)
      exact Nat.le_of_mul_le_mul_left h2 (by decide)
    apply Nat.le_of_mul_le_mul_right _ hdch
    have hid : (cd.toRat.1 * (lo.toRat.2 : Int) + lo.toRat.1 * (cd.toRat.2 : Int)) * (hi.toRat.2 : Int) * (ch.toRat.2 : Int) =
        (cd.toRat.1 * ((hi.toRat.2 * ch.toRat.2 : Nat) : Int) -
          (hi.toRat.1 * (ch.toRat.2 : Int) - ch.toRat.1 * (hi.toRat.2 : Int)) * (cd.toRat.2 : Int)) * (lo.toRat.2 : Int) -
        (ch.toRat.1 * ((hi.toRat.2 * lo.toRat.2 : Nat) : Int) -
          (hi.toRat.1 * (lo.toRat.2 : Int) + lo.toRat.1 * (hi.toRat.2 : Int)) * (ch.toRat.2 : Int)) * (cd.toRat.2 : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul]; grind
    have ha := congrArg Int.natAbs hid
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha
    have hb := Int.natAbs_sub_le
      ((cd.toRat.1 * ((hi.toRat.2 * ch.toRat.2 : Nat) : Int) -
        (hi.toRat.1 * (ch.toRat.2 : Int) - ch.toRat.1 * (hi.toRat.2 : Int)) * (cd.toRat.2 : Int)) * (lo.toRat.2 : Int))
      ((ch.toRat.1 * ((hi.toRat.2 * lo.toRat.2 : Nat) : Int) -
        (hi.toRat.1 * (lo.toRat.2 : Int) + lo.toRat.1 * (hi.toRat.2 : Int)) * (ch.toRat.2 : Int)) * (cd.toRat.2 : Int))
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hb
    rw [← ha] at hb
    have hmul := Nat.mul_le_mul_left 256 hb
    have h1 := Nat.mul_le_mul_right lo.toRat.2 hcd_round_err
    have h2 := Nat.mul_le_mul_right cd.toRat.2 hch_err
    grind
  have hcl_err : 256 * cl.toRat.1.natAbs * hi.toRat.2 ≤ 3 * hi.toRat.1.natAbs * cl.toRat.2 := by
    have hadd : cl = Fl.roundRat (cd.toRat.1 * (lo.toRat.2 : Int) + lo.toRat.1 * (cd.toRat.2 : Int))
        (cd.toRat.2 * lo.toRat.2) (cd.signbit && lo.signbit) := by
      simp only [cl, JuliaLean.base.float.add_IEEEFloat, JuliaLean.base.float.add_float,
        JuliaLean.C.jlAddFloat, DivisionZero.finish_ieee, JuliaLean.C.floatAdd,
        DivisionZero.finite_not_nan cd hcd_bd.1, DivisionZero.finite_not_nan lo hlo_fin,
        DivisionZero.finite_not_inf cd hcd_bd.1, DivisionZero.finite_not_inf lo hlo_fin,
        Bool.false_eq_true, ↓reduceIte]
    have herr := hrr_err _ (cd.toRat.2 * lo.toRat.2) (cd.signbit && lo.signbit) (Nat.mul_pos hdcd hdlo) (hadd ▸ hcl_fin)
    rw [← hadd] at herr
    have htri := Int.natAbs_add_le
      (cl.toRat.1 * ((cd.toRat.2 * lo.toRat.2 : Nat) : Int) -
        (cd.toRat.1 * (lo.toRat.2 : Int) + lo.toRat.1 * (cd.toRat.2 : Int)) * (cl.toRat.2 : Int))
      ((cd.toRat.1 * (lo.toRat.2 : Int) + lo.toRat.1 * (cd.toRat.2 : Int)) * (cl.toRat.2 : Int))
    rw [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at htri
    have hbd_n : ((cd.toRat.1 * (lo.toRat.2 : Int) + lo.toRat.1 * (cd.toRat.2 : Int)).natAbs +
        cd.toRat.2 * lo.toRat.2) * hi.toRat.2 ≤ 4 * (hi.toRat.1.natAbs * lo.toRat.2 * cd.toRat.2) := by
      have h1 := Nat.mul_le_mul_right (cd.toRat.2 * lo.toRat.2) hhi_ge_half2
      grind
    have hround : 256 * (cl.toRat.1 * ((cd.toRat.2 * lo.toRat.2 : Nat) : Int) -
        (cd.toRat.1 * (lo.toRat.2 : Int) + lo.toRat.1 * (cd.toRat.2 : Int)) * (cl.toRat.2 : Int)).natAbs * hi.toRat.2 ≤
        hi.toRat.1.natAbs * lo.toRat.2 * cd.toRat.2 * cl.toRat.2 := by
      have h1 : 2 ^ 53 * (cl.toRat.1 * ((cd.toRat.2 * lo.toRat.2 : Nat) : Int) -
          (cd.toRat.1 * (lo.toRat.2 : Int) + lo.toRat.1 * (cd.toRat.2 : Int)) * (cl.toRat.2 : Int)).natAbs * hi.toRat.2 ≤
          4 * (hi.toRat.1.natAbs * lo.toRat.2 * cd.toRat.2) * cl.toRat.2 := by
        have ha := Nat.mul_le_mul_right hi.toRat.2 herr
        have hb := Nat.mul_le_mul_right cl.toRat.2 hbd_n
        have heq : ((cd.toRat.1 * (lo.toRat.2 : Int) + lo.toRat.1 * (cd.toRat.2 : Int)).natAbs + cd.toRat.2 * lo.toRat.2) *
            cl.toRat.2 * hi.toRat.2 =
            ((cd.toRat.1 * (lo.toRat.2 : Int) + lo.toRat.1 * (cd.toRat.2 : Int)).natAbs + cd.toRat.2 * lo.toRat.2) *
            hi.toRat.2 * cl.toRat.2 := by ac_rfl
        rw [heq] at ha
        exact Nat.le_trans ha hb
      have hpow : 4 * 256 ≤ 2 ^ 53 := by decide
      have h2 : 4 * (256 * (cl.toRat.1 * ((cd.toRat.2 * lo.toRat.2 : Nat) : Int) -
          (cd.toRat.1 * (lo.toRat.2 : Int) + lo.toRat.1 * (cd.toRat.2 : Int)) * (cl.toRat.2 : Int)).natAbs * hi.toRat.2) ≤
          4 * (hi.toRat.1.natAbs * lo.toRat.2 * cd.toRat.2 * cl.toRat.2) := by
        have hstep := Nat.mul_le_mul_right ((cl.toRat.1 * ((cd.toRat.2 * lo.toRat.2 : Nat) : Int) -
          (cd.toRat.1 * (lo.toRat.2 : Int) + lo.toRat.1 * (cd.toRat.2 : Int)) * (cl.toRat.2 : Int)).natAbs * hi.toRat.2) hpow
        rw [Nat.mul_assoc, ← Nat.mul_assoc 256] at hstep
        rw [Nat.mul_assoc (2 ^ 53)] at h1
        exact Nat.le_trans hstep (by simpa only [Nat.mul_assoc] using h1)
      exact Nat.le_of_mul_le_mul_left h2 (by decide)
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hdcd hdlo)
    have hmul := Nat.mul_le_mul_right hi.toRat.2 (Nat.mul_le_mul_left 256 htri)
    have hcd_cl := Nat.mul_le_mul_right cl.toRat.2 hcd_err
    grind
  refine ⟨f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by decide)) hcan_bd.1,
    f64AbsLe_mono (Nat.pow_le_pow_right (by decide) (by decide)) hcan_bd.2,
    hch_pos, ?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a := hi.toRat.2)
  have h1 := Nat.mul_le_mul_right ch.toRat.2 hcl_err
  have h2 : 3 * hi.toRat.1.natAbs * ch.toRat.2 ≤ 4 * ch.toRat.1.natAbs * hi.toRat.2 := by
    apply Int.ofNat_le.mp
    simp only [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hhi_pos),
      Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hch_pos)]
    exact hch_ge
  have h3 := Nat.mul_le_mul_right cl.toRat.2 h2
  have hpos : 0 < ch.toRat.1.natAbs * cl.toRat.2 * hi.toRat.2 :=
    Nat.mul_pos (Nat.mul_pos (by omega) hdcl) hdh
  grind

private theorem srlFirstF64_nonneg_of_offset_one (r : SRLF64)
    (hoff : r.offset = JuliaLean.base.int.lit .i64 1)
    (href1 : f64AbsLe r.ref.hi (2 ^ 200)) (href2 : f64AbsLe r.ref.lo (2 ^ 200))
    (hpos : 0 < r.ref.hi.toRat.1)
    (hdom : 2 * r.ref.lo.toRat.1.natAbs * r.ref.hi.toRat.2 < r.ref.hi.toRat.1.natAbs * r.ref.lo.toRat.2)
    (hst1 : r.step.hi.isfinite = true) (hst2 : r.step.lo.isfinite = true) :
    ∃ fst, srlFirstF64 r = .ok fst ∧
      JuliaLean.base.float.lt_IEEEFloat fst (JuliaLean.base.float.zero_float .f64) = false := by
  unfold srlFirstF64 unsafeGetindexF64 unsafeGetindex
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  refine ⟨_, rfl, ?_⟩
  rw [hoff]
  have hu0 : JuliaLean.base.int.sub (JuliaLean.base.int.lit .i64 1) (JuliaLean.base.int.lit .i64 1) =
      JuliaLean.base.int.lit .i64 0 := by decide
  have hf0 : JuliaLean.base.float.floatOfInt .f64 (JuliaLean.base.int.lit .i64 0) =
      JuliaLean.base.float.zero_float .f64 := by decide
  rw [hu0, hf0]
  have hshi := mul_zero_left_toRat r.step.hi hst1
  have hslo := mul_zero_left_toRat r.step.lo hst2
  let shi := JuliaLean.base.float.mul_IEEEFloat (JuliaLean.base.float.zero_float .f64) r.step.hi
  let slo := JuliaLean.base.float.mul_IEEEFloat (JuliaLean.base.float.zero_float .f64) r.step.lo
  have hgt_false : JuliaLean.base.float.lt_IEEEFloat
      (JuliaLean.base.float.abs_IEEEFloat r.ref.hi) (JuliaLean.base.float.abs_IEEEFloat shi) = false := by
    rw [JuliaLean.Proofs.base.float.lt_IEEEFloat_eq]
    unfold Fl.lt
    have h1 : (JuliaLean.base.float.abs_IEEEFloat r.ref.hi).isnan = false :=
      DivisionZero.finite_not_nan _ (abs_IEEEFloat_isfinite r.ref.hi href1.1)
    have h2 : (JuliaLean.base.float.abs_IEEEFloat shi).isnan = false :=
      DivisionZero.finite_not_nan _ (abs_IEEEFloat_isfinite shi hshi.1)
    have hs1 : (JuliaLean.base.float.abs_IEEEFloat r.ref.hi).signbit = false := abs_signbit_false r.ref.hi
    have hs2 : (JuliaLean.base.float.abs_IEEEFloat shi).signbit = false := abs_signbit_false shi
    have hbits2 : (JuliaLean.base.float.abs_IEEEFloat shi).toBits = 0 := by
      have hshiz : shi.iszero = true := by
        cases hz : shi.iszero with
        | true => rfl
        | false => exact absurd hshi.2 (finite_nonzero_numerator shi hshi.1 hz)
      have hsm : shi.magnitude = 0 := by unfold Fl.iszero at hshiz; simpa using hshiz
      rw [abs_IEEEFloat_eq]
      unfold Fl.magnitude Fl.toBits at hsm
      unfold Fl.toBits Fl.ofBits
      have hlt : shi.bits.val < 2 ^ 64 := shi.bits.isLt
      change shi.bits.val % 2 ^ 63 % 2 ^ 64 = 0
      change shi.bits.val % 2 ^ 63 = 0 at hsm
      omega
    simp [h1, h2, hs1, hs2, hbits2]
  have hadd12 : add12Same f64Arithmetic JuliaLean.base.int.ifelse r.ref.hi shi =
      canonicalize2 JuliaLean.base.float.add_IEEEFloat JuliaLean.base.float.sub_IEEEFloat r.ref.hi shi := by
    unfold add12Same JuliaLean.base.int.ifelse; dsimp only [f64Arithmetic, fvArithmetic]
    rw [hgt_false]; rfl
  rw [hadd12]
  dsimp only [canonicalize2]
  have hxhi_eq : JuliaLean.base.float.add_IEEEFloat r.ref.hi shi = r.ref.hi := by
    have hshi0 : shi.toRat.1 = 0 := hshi.2
    have heq : JuliaLean.base.float.add_IEEEFloat r.ref.hi shi =
        Fl.roundRat (r.ref.hi.toRat.1 * (shi.toRat.2 : Int)) (r.ref.hi.toRat.2 * shi.toRat.2)
          (r.ref.hi.signbit && shi.signbit) := by
      simp only [JuliaLean.base.float.add_IEEEFloat, JuliaLean.base.float.add_float,
        JuliaLean.C.jlAddFloat, DivisionZero.finish_ieee, JuliaLean.C.floatAdd,
        DivisionZero.finite_not_nan r.ref.hi href1.1, DivisionZero.finite_not_nan shi hshi.1,
        DivisionZero.finite_not_inf r.ref.hi href1.1, DivisionZero.finite_not_inf shi hshi.1,
        Bool.false_eq_true, ↓reduceIte, hshi0, Int.zero_mul, Int.add_zero]
    rw [heq]
    have hnz : r.ref.hi.toRat.1 * (shi.toRat.2 : Int) ≠ 0 :=
      Int.mul_ne_zero (by omega) (by have := toRat_den_pos shi hshi.1; omega)
    have hirrel : (Fl.roundRat (r.ref.hi.toRat.1 * (shi.toRat.2 : Int)) (r.ref.hi.toRat.2 * shi.toRat.2)
        (r.ref.hi.signbit && shi.signbit) : F64) =
        Fl.roundRat (r.ref.hi.toRat.1 * (shi.toRat.2 : Int)) (r.ref.hi.toRat.2 * shi.toRat.2) r.ref.hi.signbit := by
      simp [Fl.roundRat, hnz]
    rw [hirrel]
    exact RoundTrip.roundRat_toRat_common_factor .f64 r.ref.hi shi.toRat.2 href1.1 (toRat_den_pos shi hshi.1)
  rw [hxhi_eq, sub_self_zero_f64 r.ref.hi href1.1]
  have hxlo_z := add_zero_left_toRat (JuliaLean.base.float.zero_float .f64) shi (by decide) hshi.1 toRat_zero_f64
  have hxlo_z0 : (JuliaLean.base.float.add_IEEEFloat (JuliaLean.base.float.zero_float .f64) shi).toRat.1 = 0 := by
    have h1 := hxlo_z.2; rw [hshi.2, Int.zero_mul] at h1
    have h2 := toRat_den_pos shi hshi.1
    exact (Int.mul_eq_zero.mp h1).resolve_right (by omega)
  have hs1 := add_zero_left_toRat slo r.ref.lo hslo.1 href2.1 hslo.2
  have hs2 := add_zero_left_toRat _ _ hxlo_z.1 hs1.1 hxlo_z0
  let s2 := JuliaLean.base.float.add_IEEEFloat
    (JuliaLean.base.float.add_IEEEFloat (JuliaLean.base.float.zero_float .f64) shi)
    (JuliaLean.base.float.add_IEEEFloat slo r.ref.lo)
  have hs2_rat : s2.toRat.1 * (r.ref.lo.toRat.2 : Int) = r.ref.lo.toRat.1 * (s2.toRat.2 : Int) := by
    have h1 := hs1.2; have h2 := hs2.2
    have hd1 := toRat_den_pos _ hs1.1
    apply Int.eq_of_mul_eq_mul_right (a := ((JuliaLean.base.float.add_IEEEFloat slo r.ref.lo).toRat.2 : Int)) (by omega)
    calc s2.toRat.1 * (r.ref.lo.toRat.2 : Int) * ((JuliaLean.base.float.add_IEEEFloat slo r.ref.lo).toRat.2 : Int)
        = (s2.toRat.1 * ((JuliaLean.base.float.add_IEEEFloat slo r.ref.lo).toRat.2 : Int)) * (r.ref.lo.toRat.2 : Int) := by ac_rfl
      _ = ((JuliaLean.base.float.add_IEEEFloat slo r.ref.lo).toRat.1 * (s2.toRat.2 : Int)) * (r.ref.lo.toRat.2 : Int) := by rw [h2]
      _ = ((JuliaLean.base.float.add_IEEEFloat slo r.ref.lo).toRat.1 * (r.ref.lo.toRat.2 : Int)) * (s2.toRat.2 : Int) := by ac_rfl
      _ = (r.ref.lo.toRat.1 * ((JuliaLean.base.float.add_IEEEFloat slo r.ref.lo).toRat.2 : Int)) * (s2.toRat.2 : Int) := by rw [h1]
      _ = r.ref.lo.toRat.1 * (s2.toRat.2 : Int) * ((JuliaLean.base.float.add_IEEEFloat slo r.ref.lo).toRat.2 : Int) := by ac_rfl
  have hs2_bd : f64AbsLe s2 (2 ^ 200) := by
    refine ⟨hs2.1, ?_⟩
    have hrl := toRat_den_pos r.ref.lo href2.1
    apply Nat.le_of_mul_le_mul_right _ hrl
    have habs := congrArg Int.natAbs hs2_rat
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
    rw [habs]
    have := Nat.mul_le_mul_right s2.toRat.2 href2.2; grind
  have hfst_bd := add_f64AbsLe_pow2 (p := 200) (by decide) href1 hs2_bd
  have hfst_eq : JuliaLean.base.float.add_IEEEFloat r.ref.hi s2 =
      Fl.roundRat (r.ref.hi.toRat.1 * (s2.toRat.2 : Int) + s2.toRat.1 * (r.ref.hi.toRat.2 : Int))
        (r.ref.hi.toRat.2 * s2.toRat.2) (r.ref.hi.signbit && s2.signbit) := by
    simp only [JuliaLean.base.float.add_IEEEFloat, JuliaLean.base.float.add_float,
      JuliaLean.C.jlAddFloat, DivisionZero.finish_ieee, JuliaLean.C.floatAdd,
      DivisionZero.finite_not_nan r.ref.hi href1.1, DivisionZero.finite_not_nan s2 hs2.1,
      DivisionZero.finite_not_inf r.ref.hi href1.1, DivisionZero.finite_not_inf s2 hs2.1,
      Bool.false_eq_true, ↓reduceIte]
  have hnum_nonneg : 0 ≤ r.ref.hi.toRat.1 * (s2.toRat.2 : Int) + s2.toRat.1 * (r.ref.hi.toRat.2 : Int) := by
    have hrl := toRat_den_pos r.ref.lo href2.1
    have hmul : (r.ref.hi.toRat.1 * (s2.toRat.2 : Int) + s2.toRat.1 * (r.ref.hi.toRat.2 : Int)) * (r.ref.lo.toRat.2 : Int) =
        (r.ref.hi.toRat.1 * (r.ref.lo.toRat.2 : Int) + r.ref.lo.toRat.1 * (r.ref.hi.toRat.2 : Int)) * (s2.toRat.2 : Int) := by
      have h1 : s2.toRat.1 * (r.ref.hi.toRat.2 : Int) * (r.ref.lo.toRat.2 : Int) =
          (s2.toRat.1 * (r.ref.lo.toRat.2 : Int)) * (r.ref.hi.toRat.2 : Int) := by ac_rfl
      rw [Int.add_mul, h1, hs2_rat]; grind
    have hpos_sum : 0 ≤ r.ref.hi.toRat.1 * (r.ref.lo.toRat.2 : Int) + r.ref.lo.toRat.1 * (r.ref.hi.toRat.2 : Int) := by
      have hhi_abs : ((r.ref.hi.toRat.1.natAbs * r.ref.lo.toRat.2 : Nat) : Int) =
          r.ref.hi.toRat.1 * (r.ref.lo.toRat.2 : Int) := by
        rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg (by omega)]
      have hlo_abs : ((r.ref.lo.toRat.1.natAbs * r.ref.hi.toRat.2 : Nat) : Int) =
          (r.ref.lo.toRat.1.natAbs : Int) * (r.ref.hi.toRat.2 : Int) := by
        rw [Int.natCast_mul]
      have hdom_i : (2 : Int) * ((r.ref.lo.toRat.1.natAbs : Int) * (r.ref.hi.toRat.2 : Int)) <
          r.ref.hi.toRat.1 * (r.ref.lo.toRat.2 : Int) := by
        rw [← hhi_abs, ← hlo_abs]
        have hdm := Int.ofNat_lt.mpr hdom
        simpa only [Int.natCast_mul, Int.mul_assoc, show ((2 : Nat) : Int) = 2 from rfl] using hdm
      have hneg_lo : -((r.ref.lo.toRat.1.natAbs : Int) * (r.ref.hi.toRat.2 : Int)) ≤
          r.ref.lo.toRat.1 * (r.ref.hi.toRat.2 : Int) := by
        rw [← Int.neg_mul]
        exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
      omega
    have hprod_nonneg : 0 ≤ (r.ref.hi.toRat.1 * (s2.toRat.2 : Int) + s2.toRat.1 * (r.ref.hi.toRat.2 : Int)) * (r.ref.lo.toRat.2 : Int) := by
      rw [hmul]; exact Int.mul_nonneg hpos_sum (Int.natCast_nonneg _)
    exact Classical.byContradiction fun hlt => by
      have : (r.ref.hi.toRat.1 * (s2.toRat.2 : Int) + s2.toRat.1 * (r.ref.hi.toRat.2 : Int)) * (r.ref.lo.toRat.2 : Int) < 0 :=
        Int.mul_neg_of_neg_of_pos (by omega) (Int.natCast_pos.mpr hrl)
      omega
  apply lt_zero_false_of_nonneg _ hfst_bd.1
  rw [hfst_eq]
  exact roundRat_toRat_nonneg _ _ _ hnum_nonneg
    (Nat.mul_pos (toRat_den_pos _ href1.1) (toRat_den_pos _ hs2.1)) (hfst_eq ▸ hfst_bd.1)

theorem LinspaceIntPositiveReasonable_proven : LinspaceIntPositiveReasonable := by
  intro a b len r ha hb hlen ha0 hab hlen2 hr
  have ha_bd : a.val.natAbs ≤ 2 ^ 31 := ha
  have hb_bd : b.val.natAbs ≤ 2 ^ 31 := hb
  have hlen_bd : len.val.natAbs ≤ 2 ^ 31 := hlen
  unfold linspaceRational128F64 linspaceRational at hr
  dsimp only [f64RangeOps128, jintOps, jintArith, Bind.bind, Except.bind, Pure.pure, Except.pure, id] at hr
  have hlen_nlt : JuliaLean.base.int.ltSame len
      (JuliaLean.base.int.add (JuliaLean.base.int.lit .i64 1) (JuliaLean.base.int.lit .i64 1)) = false := by
    rw [ltSame_i64]
    have h2 : (JuliaLean.base.int.add (JuliaLean.base.int.lit .i64 1) (JuliaLean.base.int.lit .i64 1)).val = 2 := by decide
    rw [h2]; simp; omega
  simp only [hlen_nlt, Bool.false_eq_true, ↓reduceIte] at hr
  have hhp_pos : ∀ (refN refD stpN : JInt .i128) (nb : JInt .i64),
      1 ≤ refN.val → refN.val ≤ 2 ^ 62 →
      1 ≤ refD.val → refD.val ≤ refN.val → refD.val ≤ 2 ^ 31 →
      stpN.val.natAbs ≤ 2 ^ 40 →
      hpRatioF64 (refN, refD) (stpN, refD) nb len (JuliaLean.base.int.lit .i64 1) = .ok r →
      ∃ fst, srlFirstF64 r = .ok fst ∧
        JuliaLean.base.float.lt_IEEEFloat fst (JuliaLean.base.float.zero_float .f64) = false := by
    intro refN refD stpN nb h1 h2 hd1 hd2 hd3 hstp hok
    unfold hpRatioF64 steprangelenHpF64 tpIntegerRatioBitsF64 tpIntegerRatioBits
      srlMakeTpF64 stepRangeLenFromTwicePrecision srlNewF64 at hok
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hok
    cases hr1 : tpRatioF64 (refN, refD) with
    | error e => simp [hr1] at hok
    | ok refTp =>
      simp [hr1] at hok
      cases hr2 : tpRatioF64 (stpN, refD) with
      | error e => simp [hr2] at hok
      | ok stpTp =>
        simp [hr2] at hok
        split at hok
        · cases hok
        · split at hok
          · have hr_eq := Except.ok.inj hok
            subst hr_eq
            unfold tpRatioF64 tpRatio at hr1
            dsimp only [Bind.bind, Except.bind] at hr1
            cases htp : tpFromIntegerF64 refN with
            | error e => simp [htp] at hr1
            | ok tp0 =>
              simp [htp] at hr1
              have htp_ex := tpFromIntegerF64_exact_i128 refN h1 h2 tp0 htp
              have hdom := divTpNumberF64_positive_dominant tp0 refD refN.val h1 h2 hd1 hd2 hd3
                htp_ex.1 htp_ex.2.1 htp_ex.2.2.1 htp_ex.2.2.2 refTp hr1
              have hstp_bd := tpRatioF64_f64AbsLe stpN refD (p := 40) (by decide) hstp
                (by omega) (by omega) stpTp hr2
              have hstp_tr := twiceprecisionTPF64_f64AbsLe stpTp nb (p := 104) (by decide)
                hstp_bd.1 hstp_bd.2
              exact srlFirstF64_nonneg_of_offset_one _ rfl hdom.1 hdom.2.1 hdom.2.2.1 hdom.2.2.2
                hstp_tr.1.1 hstp_tr.2.1
          · cases hok
  by_cases heq : a = b
  · subst heq
    have haa : JuliaLean.base.int.eqSame a a = true := by rw [eqSame_eq]; simp
    simp only [haa, ↓reduceIte] at hr
    exact hhp_pos a (JuliaLean.base.int.lit .i128 1) (JuliaLean.base.int.lit .i128 0)
      (JuliaLean.base.int.lit .i64 0) (by omega) (by omega) (by decide)
      (by change (1 : Int) ≤ a.val; omega) (by decide) (by decide) hr
  · have hneq : JuliaLean.base.int.eqSame a b = false := by
      rw [eqSame_eq]; simp [show a.val ≠ b.val from fun h => heq (Subtype.ext h)]
    simp only [hneq, Bool.false_eq_true, ↓reduceIte] at hr
    have haltb : a.val < b.val := by
      have : a.val ≠ b.val := fun h => heq (Subtype.ext h)
      omega
    let fa := JuliaLean.base.float.floatOfInt .f64 a
    let fb := JuliaLean.base.float.floatOfInt .f64 b
    have hfa_ex := IntegerRounding.roundRat_integer_base .f64 a.val false (by change a.val.natAbs ≤ 2 ^ 53; omega)
    rw [← JuliaLean.Proofs.base.float.floatOfInt_roundRat .f64 a] at hfa_ex
    have hfb_ex := IntegerRounding.roundRat_integer_base .f64 b.val false (by change b.val.natAbs ≤ 2 ^ 53; omega)
    rw [← JuliaLean.Proofs.base.float.floatOfInt_roundRat .f64 b] at hfb_ex
    have hdiff := sub_exact_int_f64 hfb_ex.1 hfa_ex.1 hfb_ex.2 hfa_ex.2 (by omega)
    have hdiff_pos : 0 < (JuliaLean.base.float.sub_IEEEFloat fb fa).toRat.1 := by
      rw [hdiff.2]; exact Int.mul_pos (by omega) (Int.natCast_pos.mpr (toRat_den_pos _ hdiff.1))
    have hdiff_ge1 : (JuliaLean.base.float.sub_IEEEFloat fb fa).toRat.2 ≤
        (JuliaLean.base.float.sub_IEEEFloat fb fa).toRat.1.natAbs := by
      rw [hdiff.2, Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hdiff_nz : (JuliaLean.base.float.sub_IEEEFloat fb fa).iszero = false := by
      cases hz : (JuliaLean.base.float.sub_IEEEFloat fb fa).iszero with
      | false => rfl
      | true => have := DivisionZero.numerator_of_iszero .f64 _ hz; omega
    have hfa_bd : f64AbsLe fa (2 ^ 31) := by
      refine ⟨hfa_ex.1, ?_⟩; rw [hfa_ex.2, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_right _ ha_bd
    have hnfa_bd := neg_f64AbsLe hfa_bd
    have hnfa_rat : (JuliaLean.base.float.neg_IEEEFloat fa).toRat = (-fa.toRat.1, fa.toRat.2) := by
      rw [DivisionZero.neg_source .f64 fa hfa_ex.1]
      exact (neg_toRat_f64 fa hfa_ex.1).2.1
    have htmin_bd := div_f64AbsLe_pow2 (p := 31) (by decide) hnfa_bd hdiff.1 hdiff_ge1
    have htmin_np : (JuliaLean.base.float.div_IEEEFloat (JuliaLean.base.float.neg_IEEEFloat fa)
        (JuliaLean.base.float.sub_IEEEFloat fb fa)).toRat.1 ≤ 0 := by
      have heq := DivisionArguments.div_eq_roundRat .f64 (JuliaLean.base.float.neg_IEEEFloat fa)
        (JuliaLean.base.float.sub_IEEEFloat fb fa) hnfa_bd.1 hdiff.1 hdiff_nz
      rw [heq]
      apply roundRat_toRat_nonpos _ _ _ _
        (DivisionArguments.denominator_positive .f64 _ _ hnfa_bd.1 hdiff.1 hdiff_nz) (heq ▸ htmin_bd.1)
      unfold DivisionArguments.normalizedNumerator
      rw [ite_eq_right (fun _ => by omega), hnfa_rat, hfa_ex.2]
      have : 0 ≤ a.val * (fa.toRat.2 : Int) * ((JuliaLean.base.float.sub_IEEEFloat fb fa).toRat.2 : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
      dsimp only [fa] at this ⊢
      rw [Int.neg_mul]; omega
    let len1 := JuliaLean.base.int.sub len (JuliaLean.base.int.lit .i64 1)
    have hlen1_val : len1.val = len.val - 1 := by
      rw [sub_int_val]
      exact wrapInt_of_inRange .i64 _ (by change -9223372036854775808 ≤ len.val - 1 ∧ len.val - 1 ≤ 9223372036854775807; omega)
    have hflen1_ex := IntegerRounding.roundRat_integer_base .f64 len1.val false
      (by change len1.val.natAbs ≤ 2 ^ 53; rw [hlen1_val]; omega)
    rw [← JuliaLean.Proofs.base.float.floatOfInt_roundRat .f64 len1, hlen1_val] at hflen1_ex
    have hflen1_bd : f64AbsLe (JuliaLean.base.float.floatOfInt .f64 len1) (2 ^ 31) := by
      refine ⟨hflen1_ex.1, ?_⟩; rw [hflen1_ex.2, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_right _ (by omega)
    have hprod_bd := mul_f64AbsLe_pow2 (p := 31) (q := 31) (by decide) htmin_bd hflen1_bd
    have hprod_np : (JuliaLean.base.float.mul_IEEEFloat
        (JuliaLean.base.float.div_IEEEFloat (JuliaLean.base.float.neg_IEEEFloat fa)
          (JuliaLean.base.float.sub_IEEEFloat fb fa))
        (JuliaLean.base.float.floatOfInt .f64 len1)).toRat.1 ≤ 0 := by
      let tm := JuliaLean.base.float.div_IEEEFloat (JuliaLean.base.float.neg_IEEEFloat fa)
        (JuliaLean.base.float.sub_IEEEFloat fb fa)
      let fl1 := JuliaLean.base.float.floatOfInt .f64 len1
      have heq : JuliaLean.base.float.mul_IEEEFloat tm fl1 =
          Fl.roundRat (tm.toRat.1 * fl1.toRat.1) (tm.toRat.2 * fl1.toRat.2) (tm.signbit != fl1.signbit) := by
        simp only [JuliaLean.base.float.mul_IEEEFloat, JuliaLean.base.float.mul_float,
          JuliaLean.C.jlMulFloat, DivisionZero.finish_ieee, JuliaLean.C.floatMul,
          DivisionZero.finite_not_nan tm htmin_bd.1, DivisionZero.finite_not_nan fl1 hflen1_ex.1,
          DivisionZero.finite_not_inf tm htmin_bd.1, DivisionZero.finite_not_inf fl1 hflen1_ex.1,
          Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      have hprod_fin : (JuliaLean.base.float.mul_IEEEFloat tm fl1).isfinite = true := hprod_bd.1
      change (JuliaLean.base.float.mul_IEEEFloat tm fl1).toRat.1 ≤ 0
      rw [heq]
      apply roundRat_toRat_nonpos _ _ _ _
        (Nat.mul_pos (toRat_den_pos tm htmin_bd.1) (toRat_den_pos fl1 hflen1_ex.1)) (heq ▸ hprod_fin)
      change tm.toRat.1 * fl1.toRat.1 ≤ 0
      have hfl1_eq : fl1.toRat.1 = (len.val - 1) * (fl1.toRat.2 : Int) := hflen1_ex.2
      rw [hfl1_eq]
      exact Int.mul_nonpos_of_nonpos_of_nonneg htmin_np (Int.mul_nonneg (by omega) (Int.natCast_nonneg _))
    let pr := JuliaLean.base.float.mul_IEEEFloat
      (JuliaLean.base.float.div_IEEEFloat (JuliaLean.base.float.neg_IEEEFloat fa)
        (JuliaLean.base.float.sub_IEEEFloat fb fa))
      (JuliaLean.base.float.floatOfInt .f64 len1)
    have hprod' : f64AbsLe pr (2 * 2 ^ 61) := by
      simpa only [show (2 ^ (31 + 31) : Nat) = 2 * 2 ^ 61 by decide] using hprod_bd
    have hone' : f64AbsLe (JuliaLean.base.float.one_float .f64) (1 * 2 ^ 61) :=
      f64AbsLe_mono (by decide) f64AbsLe_one_float
    have harg_bd := add_f64AbsLe_mul_pow2 (c₁ := 2) (c₂ := 1) (p := 61) ⟨by decide, by decide⟩ (by decide) hprod' hone'
    let arg := JuliaLean.base.float.add_IEEEFloat pr (JuliaLean.base.float.one_float .f64)
    have harg_le1 : arg.toRat.1 ≤ (arg.toRat.2 : Int) := by
      let o := JuliaLean.base.float.one_float .f64
      have hone_fin : o.isfinite = true := by decide
      have hone_eq : o.toRat.1 = (o.toRat.2 : Int) := by decide
      have hone_pos : 0 < o.toRat.2 := by decide
      have hone_sb : o.signbit = false := by decide
      have heq : arg =
          Fl.roundRat (pr.toRat.1 * (o.toRat.2 : Int) + o.toRat.1 * (pr.toRat.2 : Int))
            (pr.toRat.2 * o.toRat.2) (pr.signbit && false) := by
        change JuliaLean.base.float.add_IEEEFloat pr o = _
        simp only [JuliaLean.base.float.add_IEEEFloat, JuliaLean.base.float.add_float,
          JuliaLean.C.jlAddFloat, DivisionZero.finish_ieee, JuliaLean.C.floatAdd,
          DivisionZero.finite_not_nan pr hprod_bd.1, DivisionZero.finite_not_nan o hone_fin,
          DivisionZero.finite_not_inf pr hprod_bd.1, DivisionZero.finite_not_inf o hone_fin,
          Bool.false_eq_true, ↓reduceIte, hone_sb]
      have harg_fin : arg.isfinite = true := harg_bd.1
      rw [heq]
      apply roundRat_le_one_of_le _ _ _ (Nat.mul_pos (toRat_den_pos pr hprod_bd.1) hone_pos) _ (heq ▸ harg_fin)
      rw [hone_eq, Int.natCast_mul]
      have hpr_np : pr.toRat.1 ≤ 0 := hprod_np
      have hmul_np : pr.toRat.1 * (o.toRat.2 : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hpr_np (Int.natCast_nonneg _)
      rw [Int.mul_comm (o.toRat.2 : Int) (pr.toRat.2 : Int)]
      omega
    obtain ⟨imin0, himin0, himin0_val⟩ := roundIntF64_ok_of_f64AbsLe arg harg_bd
    rw [himin0] at hr
    dsimp only at hr
    have himin0_le1 : imin0.val ≤ 1 := by
      rw [himin0_val]
      change (JuliaLean.base.float.round_Nearest_llvm arg).truncVal ≤ 1
      cases hz : arg.iszero with
      | true =>
        have hrz : JuliaLean.base.float.round_Nearest_llvm arg = Fl.zero arg.signbit :=
          (congrArg JuliaLean.base.float.round_Nearest_llvm (DivisionZero.iszero_encoding arg hz)).trans
            (DivisionZero.round_zero .f64 arg.signbit)
        rw [hrz]
        cases arg.signbit <;> decide
      | false =>
        let rv : F64 := Fl.roundRat (NearestInteger.nearestInt arg.toRat.1 arg.toRat.2) 1 arg.signbit
        have harg_fin : arg.isfinite = true := harg_bd.1
        have hr_eq : JuliaLean.base.float.round_Nearest_llvm arg = rv := by
          simp only [rv, NearestInteger.nearestInt, JuliaLean.base.float.round_Nearest_llvm,
            JuliaLean.base.float.rint_llvm, JuliaLean.C.jlRintLlvm, JuliaLean.C.unaryFloat,
            DivisionZero.finite_not_nan arg harg_fin, Bool.and_false, Bool.false_eq_true, ite_false,
            DivisionZero.finish_ieee, JuliaLean.C.roundFloat, harg_fin, Bool.not_true, hz, Bool.false_or,
            show (3 == 0) = false from rfl, show (3 == 1) = false from rfl, show (3 == 2) = false from rfl]
        have hni_le1 : NearestInteger.nearestInt arg.toRat.1 arg.toRat.2 ≤ 1 := by
          unfold NearestInteger.nearestInt
          by_cases hneg : arg.toRat.1 < 0
          · simp only [hneg, ↓reduceIte]; omega
          · simp only [hneg, ↓reduceIte]
            have hq := RationalFinite.roundQuotient_le_of_le arg.toRat.1.natAbs arg.toRat.2 1
              (toRat_den_pos arg harg_bd.1) (by omega)
            omega
        have hni_bd : (NearestInteger.nearestInt arg.toRat.1 arg.toRat.2).natAbs ≤ 3 * 2 ^ 61 := by
          unfold NearestInteger.nearestInt
          have hq := RationalFinite.roundQuotient_le_of_le arg.toRat.1.natAbs arg.toRat.2 (3 * 2 ^ 61)
            (toRat_den_pos arg harg_bd.1) (by simpa only [Nat.mul_comm] using harg_bd.2)
          split <;> simp [hq]
        rw [hr_eq]
        have hrf : rv.isfinite = true := (roundRat_f64AbsLe_mul_pow2 (NearestInteger.nearestInt arg.toRat.1 arg.toRat.2) 1
          arg.signbit 3 61 (by decide) ⟨by decide, by decide⟩ (by decide) (by simpa using hni_bd)).1
        have hle1 : rv.toRat.1 ≤ (rv.toRat.2 : Int) :=
          roundRat_le_one_of_le _ 1 arg.signbit (by decide) (by simpa using hni_le1) hrf
        unfold Fl.truncVal
        have hd := toRat_den_pos rv hrf
        by_cases hn : rv.toRat.1 < 0
        · have hnn : 0 ≤ (-rv.toRat.1).tdiv (rv.toRat.2 : Int) :=
            Int.tdiv_nonneg (by omega) (Int.natCast_nonneg _)
          rw [Int.neg_tdiv] at hnn
          omega
        · have h1 : rv.toRat.1.natAbs / rv.toRat.2 ≤ 1 := by
            have := Nat.div_le_div_right (c := rv.toRat.2) (by omega : rv.toRat.1.natAbs ≤ 1 * rv.toRat.2)
            rwa [Nat.mul_div_cancel _ hd] at this
          have h2 : rv.toRat.1.tdiv (rv.toRat.2 : Int) ≥ 0 :=
            Int.tdiv_nonneg (by omega) (Int.natCast_nonneg _)
          have h3 : (rv.toRat.1.tdiv (rv.toRat.2 : Int)).natAbs = rv.toRat.1.natAbs / rv.toRat.2 := by
            rw [Int.natAbs_tdiv, Int.natAbs_natCast]; rfl
          omega
    have himin_eq : clampI64 imin0 (JuliaLean.base.int.lit .i64 1) len = JuliaLean.base.int.lit .i64 1 := by
      unfold clampI64
      rw [ltSame_i64, ltSame_i64]
      have h1 : decide (len.val < imin0.val) = false := by simp; omega
      rw [h1, if_neg (by decide)]
      by_cases hlt1 : imin0.val < (JuliaLean.base.int.lit .i64 1).val
      · simp [hlt1]
      · simp only [hlt1, decide_false, Bool.false_eq_true, ↓reduceIte]
        apply Subtype.ext
        change imin0.val = 1
        have : (JuliaLean.base.int.lit .i64 1).val = 1 := rfl
        omega
    rw [himin_eq] at hr
    have hwrap128 : ∀ z : Int, z.natAbs ≤ 2 ^ 64 → wrapInt .i128 z = z := fun z hz =>
      wrapInt_of_inRange .i128 z (by
        change -170141183460469231731687303715884105728 ≤ z ∧ z ≤ 170141183460469231731687303715884105727
        omega)
    have hmul_bd : ((len.val - 1) * a.val).natAbs ≤ 2 ^ 62 := by
      rw [Int.natAbs_mul]
      exact Nat.le_trans (Nat.mul_le_mul (show (len.val - 1).natAbs ≤ 2 ^ 31 by omega) ha_bd) (by decide : 2 ^ 31 * 2 ^ 31 ≤ 2 ^ 62)
    have hwiden : ∀ x : JInt .i64, (JuliaLean.base.int.widenTo .i128 x).val = x.val := fun x => by
      unfold JuliaLean.base.int.widenTo JuliaLean.base.int.lit
      have hx := x.property
      change -9223372036854775808 ≤ x.val ∧ x.val ≤ 9223372036854775807 at hx
      exact hwrap128 x.val (by omega)
    have hzero1 : JuliaLean.base.int.sub (JuliaLean.base.int.lit .i64 1) (JuliaLean.base.int.lit .i64 1) =
        JuliaLean.base.int.lit .i64 0 := by decide
    have hrefD_val : (JuliaLean.base.int.mulSame (JuliaLean.base.int.widenTo .i128 len1)
        (JuliaLean.base.int.lit .i128 1)).val = len.val - 1 := by
      rw [mulSame_val, hwiden, hlen1_val]
      change wrapInt .i128 ((len.val - 1) * 1) = len.val - 1
      rw [Int.mul_one]
      exact hwrap128 _ (by omega)
    have hrefN_val : (JuliaLean.base.int.add
        (JuliaLean.base.int.mulSame (JuliaLean.base.int.widenTo .i128 len1) a)
        (JuliaLean.base.int.mulSame (JuliaLean.base.int.widenTo .i128
          (JuliaLean.base.int.sub (JuliaLean.base.int.lit .i64 1) (JuliaLean.base.int.lit .i64 1))) b)).val =
        (len.val - 1) * a.val := by
      have hm1 : (JuliaLean.base.int.mulSame (JuliaLean.base.int.widenTo .i128 len1) a).val =
          (len.val - 1) * a.val := by
        rw [mulSame_val, hwiden, hlen1_val]
        exact hwrap128 _ (by omega)
      have hm2 : (JuliaLean.base.int.mulSame (JuliaLean.base.int.widenTo .i128
          (JuliaLean.base.int.sub (JuliaLean.base.int.lit .i64 1) (JuliaLean.base.int.lit .i64 1))) b).val = 0 := by
        rw [hzero1, mulSame_val, hwiden]
        change wrapInt .i128 (0 * b.val) = 0
        rw [Int.zero_mul]; rfl
      rw [add_int_val, hm1, hm2, Int.add_zero]
      exact hwrap128 _ (by omega)
    have hstpN_bd : (JuliaLean.base.int.sub b a).val.natAbs ≤ 2 ^ 40 := by
      rw [sub_int_val, hwrap128 _ (by omega)]
      omega
    have hrefN_pos : 1 ≤ (len.val - 1) * a.val := by
      have := Int.mul_le_mul (show (1 : Int) ≤ len.val - 1 by omega) (show (1 : Int) ≤ a.val by omega)
        (by decide) (by omega)
      simpa using this
    have hrefN_le : (len.val - 1) * a.val ≤ 2 ^ 62 := by omega
    have hrefD_le_N : len.val - 1 ≤ (len.val - 1) * a.val := by
      have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ a.val by omega) (show (0 : Int) ≤ len.val - 1 by omega)
      simpa using this
    exact hhp_pos _ _ _ _ (by rw [hrefN_val]; exact hrefN_pos) (by rw [hrefN_val]; exact hrefN_le)
      (by rw [hrefD_val]; omega) (by rw [hrefD_val, hrefN_val]; exact hrefD_le_N)
      (by rw [hrefD_val]; omega) hstpN_bd hr

end ReasonableProven



def entries : List Entry := [
  { id := "floatranges-range-length", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["range(::Float64, ::Float64; length)", "range(::Float64; step, length)", "range(; stop, step, length)", "LinRange(::Float64, ::Float64, ::Int)"],
    statement := "Whenever range(a, b; length=n), range(a; step=s, length=n), range(; stop=b, step=s, length=n) or LinRange(a, b, n) returns, its length is n.",
    source := "range docstring, base/range.jl:80 (a range is uniquely determined by any three of start, step, stop and length)", status := .proven, prop := ``RangeConstructorsLength, thm := some ``rangeConstructorsLength_proven },

  { id := "floatranges-linspace-imin-overflow", juliaFile := "base/twiceprecision.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.LinspaceFloatSucceedsReasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.LinspaceFloatSucceedsReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.LinspaceFloatSucceedsReasonable_refuted,
    juliaFns := ["range(::Float64, ::Float64; length)", "_linspace(::Float64, ::Float64, ::Int)"],
    statement := "range(a, b; length=n) returns a range for finite a, b and n >= 2.",
    source := "range docstring, base/range.jl:73-80", status := .refuted, prop := ``LinspaceFloatSucceeds, thm := some ``linspaceFloatSucceeds_refuted, issue := "repro/floatranges-linspace-imin-overflow.jl" },

  { id := "floatranges-linspace-tiny-endpoint", juliaFile := "base/twiceprecision.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.LinspaceFloatEndpointsReasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.LinspaceFloatEndpointsReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.LinspaceFloatEndpointsReasonable_refuted,
    juliaFns := ["range(::Float64, ::Float64; length)", "_linspace(::Float64, ::Float64, ::Int)"],
    statement := "first(range(a, b; length=n)) == a and last(range(a, b; length=n)) == b for finite a, b and n >= 2.",
    source := "range docstring, base/range.jl:80; LinRange docstring example contrasting range, base/range.jl:569-587", status := .refuted, prop := ``LinspaceFloatEndpoints, thm := some ``linspaceFloatEndpoints_refuted, issue := "repro/floatranges-linspace-tiny-endpoint.jl" },

  { id := "floatranges-colon-infinite-step", juliaFile := "base/twiceprecision.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.ColonFirstReasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.ColonFirstReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.ColonFirstReasonable_refuted,
    juliaFns := ["(:)(::Float64, ::Float64, ::Float64)"],
    statement := "A nonempty a:s:b with finite endpoints and a nonzero, non-NaN step starts at a.",
    source := "(:) docstring, base/range.jl:42-56", status := .refuted, prop := ``ColonFirst, thm := some ``colonFirst_refuted, issue := "repro/floatranges-colon-infinite-step.jl" },

  { id := "floatranges-colon-underflow-nonempty", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["(:)(::Float64, ::Float64, ::Float64)"],
    statement := "a:s:b is empty when b < a and s > 0 (finite inputs).",
    source := "(:) docstring, base/range.jl:54-55", status := .refuted, prop := ``ColonEmpty, thm := some ``colonEmpty_refuted,
    rprop := some ``ColonEmptyReasonable, rweaken := some ``colonEmptyReasonable_weaken,
    rstatus := .refuted, rthm := some ``colonEmptyReasonable_refuted,
    issue := "repro/floatranges-colon-underflow-nonempty.jl" },

  { id := "floatranges-colon-decimal-threshold", juliaFile := "base/twiceprecision.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.ColonDecimalReasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.ColonDecimalReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.ColonDecimalReasonable_refuted,
    juliaFns := ["(:)(::Float64, ::Float64, ::Float64)", "rat(::Float64)"],
    statement := "Short decimal inputs give the decimal elements (an + k*sn)/10^j rounded once, and floor((bn-an)/sn)+1 of them.",
    source := "base/twiceprecision.jl:5-7; range docstring, base/range.jl:138", status := .refuted, prop := ``ColonDecimal, thm := some ``colonDecimal_refuted, issue := "repro/floatranges-colon-decimal-threshold.jl" },

  { id := "floatranges-colon-overshoot-stop", juliaFile := "base/twiceprecision.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.ColonStopBoundReasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.ColonStopBoundReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.ColonStopBoundReasonable_refuted,
    juliaFns := ["(:)(::Float64, ::Float64, ::Float64)"],
    statement := "No element of a:s:b exceeds b when s > 0 (finite inputs).",
    source := "(:) docstring, base/range.jl:42-56", status := .refuted, prop := ``ColonStopBound, thm := some ``colonStopBound_refuted, issue := "repro/floatranges-colon-overshoot-stop.jl" },

  { id := "floatranges-start-step-overflow-nan", juliaFile := "base/twiceprecision.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.StartStepNoNaNReasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.StartStepNoNaNReasonable_weaken,
    rstatus := .proven,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.StartStepNoNaNReasonable_proven,
    juliaFns := ["range(::Float64; step, length)", "unsafe_getindex(::StepRangeLen{Float64,TwicePrecision})"],
    statement := "No element of range(a; step=s, length=n) is NaN for finite a and s.",
    source := "invariant (a + k*s overflows to Inf, never NaN)", status := .refuted, prop := ``StartStepNoNaN, thm := some ``startStepNoNaN_refuted, issue := "repro/floatranges-start-step-overflow-nan.jl" },

  { id := "floatranges-colon-signed-zero", juliaFile := "base/twiceprecision.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.ColonFirstIdenticalReasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.ColonFirstIdenticalReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.ColonFirstIdenticalReasonable_refuted,
    juliaFns := ["(:)(::Float64, ::Float64, ::Float64)", "range(::Float64; step, length)"],
    statement := "first(a:s:b) is identical (isequal) to a for nonempty ranges with finite inputs.",
    source := "(:) docstring, base/range.jl:42-56", status := .refuted, prop := ``ColonFirstIdentical, thm := some ``colonFirstIdentical_refuted, issue := "repro/floatranges-colon-signed-zero.jl" },

  { id := "floatranges-splitprec-typemax", juliaFile := "base/twiceprecision.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.SplitprecExactReasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.SplitprecExactReasonable_weaken,
    rstatus := .proven,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.SplitprecExactReasonable_proven,
    juliaFns := ["splitprec(::Type{Float64}, ::Int)", "TwicePrecision{Float64}(::Integer)", "StepRangeLen{Float64}(::AbstractRange{<:Integer})"],
    statement := "splitprec(Float64, i) returns hi, lo with hi + lo == i exactly for every Int64 i.",
    source := "splitprec docstring, base/twiceprecision.jl:18-20", status := .refuted, prop := ``SplitprecExact, thm := some ``splitprecExact_refuted, issue := "repro/floatranges-splitprec-typemax.jl" },

  { id := "floatranges-colon-nonfinite-error", juliaFile := "base/twiceprecision.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.ColonNonfiniteReasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.ColonNonfiniteReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.ColonNonfiniteReasonable_refuted,
    juliaFns := ["(:)(::Float64, ::Float64, ::Float64)"],
    statement := "a:s:b with an infinite or NaN endpoint throws ArgumentError, as range(a, b; length) does.",
    source := "base/twiceprecision.jl:672 (start and stop must be finite)", status := .refuted, prop := ``ColonNonfinite, thm := some ``colonNonfinite_refuted, issue := "repro/floatranges-colon-nonfinite-error.jl" },

  { id := "rangescov-twice-conversions", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["StepRangeLen{T,R,S,L}(::StepRangeLen{T,R,S,L})", "StepRangeLen{T,R,S,L}(::StepRangeLen)", "StepRangeLen{Float64}(::StepRangeLen)", "StepRangeLen{T}(::StepRangeLen) where T<:IEEEFloat", "StepRangeLen{Float64}(::AbstractRange)", "StepRangeLen{T}(::AbstractRange) where T<:IEEEFloat", "_convertSRL(::Type, ::StepRangeLen{<:Integer})", "_convertSRL(::Type, ::AbstractRange{<:Integer})", "_convertSRL(::Type, ::AbstractRange{U})", "__convertSRL(::Type, ::StepRangeLen{U})", "__convertSRL(::Type, ::AbstractRange{U})"],
    statement := "TwicePrecision StepRangeLen conversions keep length and offset; the fallbacks store TwicePrecision copies of ref/step (or first/step); the identity method returns its argument; the IEEE StepRangeLen{T} conversion stores Float64 ref/step.",
    source := "base/twiceprecision.jl:541-589", status := .proven, prop := ``TwiceConversionsComplete, thm := some ``twiceConversionsComplete_proven },



  { id := "rangescov-tp-neg-involution", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["-(::TwicePrecision)"],
    statement := "-(-x) == x for every TwicePrecision{Float64} x.",
    source := "invariant of negation; base/twiceprecision.jl:279", status := .proven, prop := ``TpNegInvolution, thm := some ``tpNegInvolution_proven },

  { id := "rangescov-tp-lt-irrefl", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["<(::TwicePrecision{T}, ::TwicePrecision{T})"],
    statement := "x < x is false for every TwicePrecision{Float64} x.",
    source := "invariant of a strict order; base/twiceprecision.jl:787-788", status := .proven, prop := ``TpLtIrrefl, thm := some ``tpLtIrrefl_proven },



  { id := "rangescov-steprangelen-sum-small-int", juliaFile := "base/twiceprecision.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.SrlSumMatchesReasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.SrlSumMatchesReasonable_weaken,
    rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.SrlSumMatchesReasonable_refuted,
    juliaFns := ["sum(::StepRangeLen)"],
    statement := "sum(r) of an integer StepRangeLen equals sum(collect(r)) when all elements are representable and the sum fits in Int.",
    source := "sum docstring (small integers are summed in Int); base/twiceprecision.jl:591-605", status := .refuted, prop := ``SrlSumMatches, thm := some ``srlSumMatches_refuted, issue := "repro/rangescov-steprangelen-sum-small-int.jl" },

  { id := "rangescov-linspace-int-imin-inexact", juliaFile := "base/twiceprecision.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.LinspaceIntSucceedsReasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.LinspaceIntSucceedsReasonable_weaken,
    rstatus := .proven,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.LinspaceIntSucceedsReasonable_proven,
    juliaFns := ["_linspace(::Type{T}, ::Integer, ::Integer, ::Integer)", "_linspace(::Type{T}, ::Integer, ::Integer, ::Integer, ::Integer)"],
    statement := "range(a, b; length=n) succeeds for distinct Int endpoints and n >= 2.",
    source := "range docstring", status := .refuted, prop := ``LinspaceIntSucceeds, thm := some ``linspaceIntSucceeds_refuted, issue := "repro/rangescov-linspace-int-imin-inexact.jl" },


  { id := "rangescov-linspace-int128-overflow", juliaFile := "base/twiceprecision.jl",
    rprop := some ``JuliaLean.Proofs.base.twiceprecision.LinspaceIntPositiveReasonable,
    rweaken := some ``JuliaLean.Proofs.base.twiceprecision.LinspaceIntPositiveReasonable_weaken,
    rstatus := .proven,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.LinspaceIntPositiveReasonable_proven,
    juliaFns := ["_linspace(::Type{T}, ::Integer, ::Integer, ::Integer, ::Integer)"],
    statement := "For Int128 endpoints 0 < a <= b, the first element of range(a, b; length=n) is not negative.",
    source := "range docstring (elements lie between start and stop)", status := .refuted, prop := ``LinspaceIntPositive, thm := some ``linspaceIntPositive_refuted, issue := "repro/rangescov-linspace-int128-overflow.jl" },








  { id := "rangescov-scalar-mul-length", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["*(::Real, ::StepRangeLen{<:Real,<:TwicePrecision})", "*(::StepRangeLen{<:Real,<:TwicePrecision}, ::Real)"],
    statement := "x*r and r*x keep the length and offset of a Float64 StepRangeLen.",
    source := "* on arrays is elementwise (same length); base/twiceprecision.jl:535-537", status := .proven, prop := ``ScalarMulLength, thm := some ``scalarMulLength_proven },

  { id := "rangescov-scalar-div-length", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["/(::StepRangeLen{<:Real,<:TwicePrecision}, ::Real)"],
    statement := "r/x keeps the length and offset of a Float64 StepRangeLen.",
    source := "/ on arrays by a scalar is elementwise (same length); base/twiceprecision.jl:538-539", status := .proven, prop := ``ScalarDivLength, thm := some ``scalarDivLength_proven },


  { id := "rangescov-add-srl-length", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["+(::StepRangeLen{T,R}, ::StepRangeLen{T,R}) where R<:TwicePrecision"],
    statement := "r1 + r2 of Float64 StepRangeLens throws DimensionMismatch for different lengths and otherwise has the common length.",
    source := "+ on arrays (base/arraymath.jl); base/twiceprecision.jl:627-642", status := .proven, prop := ``AddSrlLength, thm := some ``addSrlLength_proven },








  { id := "twiceprecision-div12-rounded", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["div12(x::T, y::T) where {T<:AbstractFloat}"],
    statement := "For finite binary64 operands and a nonzero divisor, the exact sum of the two parts of div12 is at least as accurate as plain division when its quotient is finite. If ordinary division overflows, adding the two parts gives the same signed infinity.",
    source := "base/twiceprecision.jl:121-126,146-154", status := .refuted, prop := ``Div12Rounded, thm := some ``div12Rounded_refuted,
    rprop := some ``Div12RoundedReasonable, rweaken := some ``div12RoundedReasonable_weaken,
    rstatus := .proven, rthm := some ``div12RoundedReasonable_proven,
    issue := "repro/twiceprecision-div12-rounded.jl" },






  { id := "twiceprecision-number-conversions", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["convert(::Type{T}, x::TwicePrecision) where {T<:Number}", "convert(::Type{TwicePrecision{T}}, x::TwicePrecision) where {T}", "convert(::Type{TwicePrecision{T}}, x::Number) where {T}", "float(x::TwicePrecision)", "big(x::TwicePrecision)"],
    statement := "Float conversion rounds the sum of the parts, component conversion converts both parts, and BigFloat conversion preserves their exact rational sum.",
    source := "base/twiceprecision.jl:265-277 (conversion and float methods)", status := .proven, prop := ``TpNumberConversions, thm := some ``tpNumberConversions_proven },

  { id := "twiceprecision-zero-representation", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["zero(x::TwicePrecision)", "zero(::Type{TwicePrecision{T}}) where {T}"],
    statement := "The zero of a twice-precision type represents exactly zero.",
    source := "base/twiceprecision.jl:281-285 (zero constructors)", status := .proven, prop := ``TpZeroValue, thm := some ``tpZeroValue_proven },

  { id := "twiceprecision-arithmetic-values", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["+(x::TwicePrecision, y::Number)", "+(x::TwicePrecision{T}, y::TwicePrecision{T})", "-(x::TwicePrecision, y::Number)", "-(x::TwicePrecision, y::TwicePrecision)", "*(x::TwicePrecision, v::Number)", "*(x::TwicePrecision{<:IEEEFloat}, v::Integer)", "*(x::TwicePrecision{T}, y::TwicePrecision{T})", "/(x::TwicePrecision, v::Number)", "/(x::TwicePrecision, y::TwicePrecision)"],
    statement := "Integer TwicePrecision addition preserves the sum of the parts and produces a zero low part; subtraction follows addition with negation. Integer multiplication produces a zero low part and preserves the high product plus cross terms under the stated zero-part hypotheses, and preserves the full product when the right low part is zero. Promoted integer arithmetic follows promotion, and Float64 scalar arithmetic follows its constructor and dispatch adapters, including multiplication by zero.",
    source := "base/twiceprecision.jl:289-335 (twice-precision arithmetic)", status := .proven, prop := ``TpNumericOperations, thm := some ``tpNumericOperations_proven,
    notes := "The previous registry wording claimed Float64 numerical accuracy without a corresponding source promise or formal proposition. This entry records the integer ring and dispatch identities actually stated by TpNumericOperations. The unsupported Int.tdiv specialization of Julia / has been removed." },

  { id := "twiceprecision-step-range-value", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["step(r::StepRangeLen{T,TwicePrecision{T},TwicePrecision{T}})"],
    statement := "A successful Float64 start-step-length construction reports the requested step through the StepRangeLen step method.",
    source := "base/twiceprecision.jl:438-439,450-466", status := .proven, prop := ``RsslStepReportsInput, thm := some ``rsslStepReportsInput_proven },

  { id := "twiceprecision-slice-length", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["getindex(r::StepRangeLen{T,<:TwicePrecision,<:TwicePrecision}, s::OrdinalRange{S})"],
    statement := "A successful ordinal-range slice of a twice-precision StepRangeLen has the same length as the slice indices.",
    source := "base/twiceprecision.jl:497-533 (range slicing)", status := .proven, prop := ``TpSliceLength, thm := some ``tpSliceLength_proven },





  { id := "twiceprecision-srl-twice-sum-values", juliaFile := "base/twiceprecision.jl",
    juliaFns := ["sum(r::StepRangeLen{<:Any,<:TwicePrecision,<:TwicePrecision})"],
    statement := "For a finite integer-valued Float64 StepRangeLen whose exact sum fits in the exactly representable Float64 range, the optimized sum equals that exact integer sum.",
    source := "base/twiceprecision.jl:606-622 (twice-precision range sum)", status := .refuted, prop := ``SrlTwiceSumMatches, thm := some ``srlTwiceSumMatches_refuted,
    rprop := some ``SrlTwiceSumMatchesReasonable, rweaken := some ``srlTwiceSumMatchesReasonable_weaken, rstatus := .refuted,
    rthm := some ``JuliaLean.Proofs.base.twiceprecision.SrlTwiceSumMatchesReasonable_refuted,
    issue := "repro/twiceprecision-srl-twice-sum-values.jl",
    notes := "A centered TwicePrecision range with reasonable fields and a truncated step has exact affine sum 0; optimized sum returns -2.0 on pinned nightly. The three-element witness with raw overlapping parts returns 4.0 instead of 3.0 on both versions." },
]

/-!
## Nothing to promise

* `truncmask@31`: The generic truncmask fallback is an internal identity path with no independent documented guarantee.
* `truncbits@36`: The generic truncbits fallback is an internal identity path with no independent documented guarantee.
* `mul12@119`: The generic mixed-type mul12 fallback only selects promoted arithmetic; the numeric product contract is covered for supported concrete cases.
* `div12@155`: The generic div12 fallback only packages the underlying quotient and zero residual.
* `div12@156`: The generic mixed-type div12 fallback only selects promoted arithmetic.
* `TwicePrecision@214`: This generic outer constructor is a dispatch adapter; the value-preserving constructor contract is stated separately.
* `eltype@258`: eltype is type metadata, not an independent value-level behavior.
* `promote_rule@260`: promote_rule only chooses the promoted element type; this task does not model Julia type dispatch.
* `promote_rule@262`: promote_rule only chooses the promoted element type; this task does not model Julia type dispatch.
* `asF64@357`: asF64 is an internal scalar-conversion adapter used by the high-precision range builder.
* `asF64@358`: asF64 is an internal pair-conversion adapter used by the high-precision range builder.
* `StepRangeLen@375`: The StepRangeLen constructor delegates validation and field construction to the range model.
* `narrow@777`: narrow is a type-level precision-selection helper with no independent value-level contract.
* `narrow@778`: narrow is a type-level precision-selection helper with no independent value-level contract.
* `narrow@779`: narrow is a type-level precision-selection helper with no independent value-level contract.
* `narrow@780`: narrow is a type-level precision-selection helper with no independent value-level contract.
* `_tp_prod@782`: _tp_prod is an internal variadic helper for LogRange arithmetic; pair multiplication is covered separately.
* `_tp_prod@786`: _tp_prod is the empty-product base case for an internal LogRange helper.
* `_exp_allowing_twice64@794`: _exp_allowing_twice64 is an internal LogRange adapter, not a public numeric contract.
* `_exp_allowing_twice64@795`: _exp_allowing_twice64 is an internal LogRange adapter, not a public numeric contract.
* `_log_twice64_unchecked@798`: _log_twice64_unchecked is an internal LogRange helper without an independent documented result contract.
-/

/-! ## Method-to-property coverage -/

def methodProperties : List (String × List String) := [
  ("splitprec@22", ["floatranges-splitprec-typemax"]),
  ("truncmask@28", ["rangescov-truncbits-identity"]),
  ("truncmask@31", ["rangescov-truncbits-identity"]),
  ("truncbits@33", ["rangescov-truncbits-identity"]),
  ("truncbits@36", ["rangescov-truncbits-identity"]),
  ("canonicalize2@48", ["twiceprecision-canonicalize2-exact-sum"]),
  ("add12@83", ["twiceprecision-add12-exact-sum"]),
  ("add12@87", ["twiceprecision-add12-exact-sum"]),
  ("mul12@114", ["twiceprecision-mul12-exact-product"]),
  ("mul12@118", ["rangescov-mul12-int"]),
  ("mul12@119", ["rangescov-mul12-int"]),
  ("div12@146", ["twiceprecision-div12-rounded"]),
  ("div12@155", []),
  ("div12@156", []),
  ("TwicePrecision{T}@201", ["twiceprecision-value-constructor"]),
  ("TwicePrecision{T}@203", ["twiceprecision-number-conversions"]),
  ("TwicePrecision{T}@205", ["twiceprecision-constructor-value"]),
  ("TwicePrecision{T}@211", ["floatranges-splitprec-typemax"]),
  ("TwicePrecision@214", ["twiceprecision-value-constructor"]),
  ("TwicePrecision{T}@217", ["twiceprecision-ratio-value"]),
  ("TwicePrecision{T}@222", ["twiceprecision-ratio-value"]),
  ("TwicePrecision{T}@227", ["twiceprecision-truncation-preserves-value"]),
  ("TwicePrecision{T}@235", ["twiceprecision-truncation-preserves-value"]),
  ("twiceprecision@241", ["twiceprecision-truncation-preserves-value"]),
  ("twiceprecision@246", ["twiceprecision-truncation-preserves-value"]),
  ("nbitslen@251", ["twiceprecision-nbitslen-offset-capacity"]),
  ("nbitslen@252", ["twiceprecision-nbitslen-offset-capacity"]),
  ("nbitslen@256", ["twiceprecision-nbitslen-offset-capacity"]),
  ("eltype@258", ["twiceprecision-number-conversions"]),
  ("promote_rule@260", ["twiceprecision-number-conversions"]),
  ("promote_rule@262", ["twiceprecision-number-conversions"]),
  ("(::Type{T})@265", ["twiceprecision-number-conversions"]),
  ("convert@267", ["twiceprecision-number-conversions"]),
  ("convert@268", ["twiceprecision-number-conversions"]),
  ("convert@271", ["twiceprecision-number-conversions"]),
  ("convert@272", ["twiceprecision-number-conversions"]),
  ("float@274", ["twiceprecision-number-conversions"]),
  ("float@275", ["twiceprecision-number-conversions"]),
  ("big@277", ["twiceprecision-number-conversions"]),
  ("-@279", ["rangescov-tp-neg-involution"]),
  ("zero@281", ["twiceprecision-zero-representation"]),
  ("zero@282", ["twiceprecision-zero-representation"]),
  ("+@289", ["twiceprecision-arithmetic-values"]),
  ("+@293", ["twiceprecision-arithmetic-values"]),
  ("+@295", ["twiceprecision-arithmetic-values"]),
  ("+@300", ["twiceprecision-arithmetic-values"]),
  ("-@302", ["twiceprecision-arithmetic-values"]),
  ("-@303", ["twiceprecision-arithmetic-values"]),
  ("-@304", ["twiceprecision-arithmetic-values"]),
  ("*@306", ["twiceprecision-arithmetic-values"]),
  ("*@310", ["twiceprecision-arithmetic-values"]),
  ("*@316", ["twiceprecision-arithmetic-values"]),
  ("*@318", ["twiceprecision-arithmetic-values"]),
  ("*@323", ["twiceprecision-arithmetic-values"]),
  ("/@325", ["twiceprecision-arithmetic-values"]),
  ("/@329", ["twiceprecision-arithmetic-values"]),
  ("steprangelen_hp@342", ["rangescov-hp-ratio-length"]),
  ("steprangelen_hp@349", ["twiceprecision-hp-ratio-generic-length"]),
  ("asF64@357", ["twiceprecision-hp-float-generic-length"]),
  ("asF64@358", ["twiceprecision-hp-float-generic-length"]),
  ("steprangelen_hp@360", ["rangescov-hp-float-length"]),
  ("steprangelen_hp@367", ["twiceprecision-hp-float-generic-length"]),
  ("StepRangeLen@375", ["rangescov-hp-float-length"]),
  ("floatrange@380", ["rangescov-floatrange-length"]),
  (":@394", ["floatranges-colon-decimal-threshold", "floatranges-colon-infinite-step", "floatranges-colon-nonfinite-error", "floatranges-colon-overshoot-stop", "floatranges-colon-signed-zero", "floatranges-colon-underflow-nonempty"]),
  ("step@438", ["twiceprecision-step-range-value"]),
  ("step@439", ["twiceprecision-step-range-value"]),
  ("range_start_step_length@441", ["rangescov-rssl-promote-length"]),
  ("range_start_step_length@444", ["rangescov-rssl-promote-length"]),
  ("range_start_step_length@447", ["floatranges-range-length"]),
  ("range_start_step_length@450", ["floatranges-range-length"]),
  ("range_step_stop_length@468", ["rangescov-rstsl-promote-length"]),
  ("range_step_stop_length@471", ["rangescov-rstsl-promote-length"]),
  ("range_step_stop_length@474", ["floatranges-range-length"]),
  ("unsafe_getindex@480", ["floatranges-start-step-overflow-nan"]),
  ("_getindex_hiprec@488", ["rangescov-hiprec-bool"]),
  ("getindex@497", ["twiceprecision-slice-length"]),
  ("*@535", ["rangescov-scalar-mul-length"]),
  ("*@537", ["rangescov-scalar-mul-length"]),
  ("/@538", ["rangescov-scalar-div-length"]),
  ("StepRangeLen{T,R,S,L}@541", ["rangescov-twice-conversions"]),
  ("StepRangeLen{T,R,S,L}@543", ["rangescov-twice-conversions"]),
  ("StepRangeLen{Float64}@546", ["rangescov-twice-conversions"]),
  ("StepRangeLen{T}@548", ["rangescov-twice-conversions"]),
  ("StepRangeLen{Float64}@551", ["rangescov-twice-conversions"]),
  ("StepRangeLen{T}@553", ["rangescov-twice-conversions"]),
  ("_convertSRL@556", ["rangescov-twice-conversions", "rangescov-t556-convert-srl-int"]),
  ("_convertSRL@560", ["rangescov-twice-conversions"]),
  ("_convertSRL@564", ["rangescov-twice-conversions", "rangescov-t564-convert-srl-float"]),
  ("__convertSRL@584", ["rangescov-twice-conversions", "rangescov-t584-convert-srl-fallback"]),
  ("__convertSRL@587", ["rangescov-twice-conversions", "rangescov-t587-convert-range-fallback"]),
  ("sum@591", ["rangescov-steprangelen-sum-small-int"]),
  ("sum@606", ["twiceprecision-srl-twice-sum-values"]),
  ("sumpair@625", ["rangescov-sumpair-product"]),
  ("+@627", ["rangescov-add-srl-length"]),
  ("range_start_stop_length@647", ["floatranges-range-length"]),
  ("_linspace@670", ["rangescov-linspace-float-method", "floatranges-linspace-imin-overflow", "floatranges-linspace-tiny-endpoint", "floatranges-range-length"]),
  ("_linspace@717", ["rangescov-linspace-int-imin-inexact", "rangescov-linspace-int-length"]),
  ("_linspace@718", ["rangescov-linspace-int-imin-inexact", "rangescov-linspace-int-length", "rangescov-linspace-int128-overflow"]),
  ("_linspace1@737", ["rangescov-linspace1-method"]),
  ("rat@757", ["twiceprecision-rat-terminates", "floatranges-colon-decimal-threshold"]),
  ("lcm_unchecked@775", ["twiceprecision-lcm-unchecked-multiple"]),
  ("narrow@777", ["twiceprecision-rat-terminates"]),
  ("narrow@778", ["twiceprecision-rat-terminates"]),
  ("narrow@779", ["twiceprecision-rat-terminates"]),
  ("narrow@780", ["twiceprecision-rat-terminates"]),
  ("_tp_prod@782", ["twiceprecision-srl-twice-sum-values"]),
  ("_tp_prod@786", ["twiceprecision-srl-twice-sum-values"]),
  ("<@787", ["rangescov-tp-lt-irrefl"]),
  ("isbetween@790", ["rangescov-isbetween-symmetric"]),
  ("_exp_allowing_twice64@794", []),
  ("_exp_allowing_twice64@795", []),
  ("_log_twice64_unchecked@798", []),
]

end JuliaLean.Proofs.base.twiceprecision
