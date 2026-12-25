import JuliaLean.Proofs.base.rational.ReasonableTiers

namespace JuliaLean.Proofs.base.rational.Layer3

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational JuliaLean.Reasonable

private theorem packetSmallFloatWitness :
    let q : Rat .i16 := ⟨⟨10244, by decide⟩, ⟨10239, by decide⟩⟩
    float16OfRationalSmallSource (t := .i16) rfl q ≠
      Fl.roundRat (f := JuliaLean.base.float.FTy.f16.fmt)
        q.num.val q.den.val.toNat false := by
  decide


end JuliaLean.Proofs.base.rational.Layer3


namespace JuliaLean.Proofs.base.rational.Layer4

open JuliaLean JuliaLean.base.rational JuliaLean.Reasonable

private def packetReasonableFloat {F : Type} : FloatParameters F → F → Prop
  | .ieee _ _, x => ReasonableFl x


end JuliaLean.Proofs.base.rational.Layer4


namespace JuliaLean.Proofs.base.rational.Layer3

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational JuliaLean.Reasonable

def normalize_before_convertReasonable : Prop :=
  ∀ {T N D : Type} (i : IntegerParameters T)
    (ni : IntegerParameters N) (di : IntegerParameters D) (n : N) (d : D),
    ReasonableInt (val ni n) → ReasonableInt (val di d) →
    ∀ (q : Rational T) (hq : Represents i q (val ni n) (val di d))
      (hd : val di d ≠ 0),
      ctor i ni di n d (inexactErrorCore "Rational") = .ok q

theorem normalize_before_convertReasonable_weaken :
    normalize_before_convert → normalize_before_convertReasonable := by
  intro h T N D i ni di n d _ _ q hq hd
  apply h i ni di n d q hq hd

theorem normalize_before_convertReasonable_refuted :
    ¬ normalize_before_convertReasonable := by
  intro h
  let n : JInt .i16 := ⟨128, by decide⟩
  let d : JInt .i16 := ⟨-1, by decide⟩
  let q : Rat .i8 := ⟨⟨-128, by decide⟩, ⟨1, by decide⟩⟩
  have hq : Represents (.bits .i8) q (val (.bits .i16) n) (val (.bits .i16) d) := by
    unfold Represents Canonical rn rd val IntegerParameters.ops q
    decide
  have claimed := h (.bits .i8) (.bits .i16) (.bits .i16) n d
    (by decide) (by decide) q hq (by decide)
  have actual : ctor (.bits .i8) (.bits .i16) (.bits .i16) n d
      (inexactErrorCore "Rational") = .error (.inexactError "Int8") := by
    decide
  rw [actual] at claimed
  cases claimed

def small_float_conversionReasonable : Prop :=
  ∀ (t : IntTy) (q : Rat t),
    ReasonableJInt q.num → ReasonableJInt q.den →
    ∀ (hn : Normalized q) (hd : q.den.val > 0),
      (∀ h : isSmallFloat16RatComponent t = true,
        float16OfRationalSmallSource h q =
          Fl.roundRat (f := JuliaLean.base.float.FTy.f16.fmt)
            q.num.val q.den.val.toNat false) ∧
      (∀ h : is128RatComponent t = true,
        float16OfRational128Source h q =
          Fl.roundRat (f := JuliaLean.base.float.FTy.f16.fmt)
            q.num.val q.den.val.toNat false ∧
        float32OfRational128Source h q =
          Fl.roundRat (f := JuliaLean.base.float.FTy.f32.fmt)
            q.num.val q.den.val.toNat false)

theorem small_float_conversionReasonable_weaken :
    small_float_conversion → small_float_conversionReasonable := by
  intro h t q _ _ hn hd
  apply h t q hn hd

theorem small_float_conversionReasonable_refuted :
    ¬ small_float_conversionReasonable := by
  intro h
  let q : Rat .i16 := ⟨⟨10244, by decide⟩, ⟨10239, by decide⟩⟩
  have claimed := (h .i16 q (by decide) (by decide)
    (by unfold Normalized q; decide) (by decide)).1 rfl
  exact packetSmallFloatWitness claimed


end JuliaLean.Proofs.base.rational.Layer3


namespace JuliaLean.Proofs.base.rational.Layer4

open JuliaLean JuliaLean.base.rational JuliaLean.Reasonable

def infinity_subReasonable : Prop :=
  ∀ {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p)
    (x : Rational T) (y : Rational U),
    ReasonableInt (rn i x) → ReasonableInt (rd i x) →
    ReasonableInt (rn j y) → ReasonableInt (rd j y) →
    ∀ (hx : Canonical i x) (hy : Canonical j y) (hi : rd i x = 0)
      (hp : rn i x > 0) (hf : rd j y > 0) (hfit : Converts i j p x y),
      ExactResult p (sub m x y) 1 0

theorem infinity_subReasonable_weaken : infinity_sub → infinity_subReasonable := by
  intro h T U P i j p m x y _ _ _ _ hx hy hi hp hf hfit
  apply h i j p m x y hx hy hi hp hf hfit

theorem infinity_subReasonable_refuted : ¬ infinity_subReasonable := by
  intro h
  have claimed := h (.bits .u8) (.bits .u8) (.bits .u8)
    (.same (.bits .u8)) unsignedInf unsignedOne
    (by decide) (by decide) (by decide) (by decide)
    (by unfold Canonical rn rd val IntegerParameters.ops; decide)
    (by unfold Canonical rn rd val IntegerParameters.ops; decide)
    (by decide) (by decide) (by decide)
    (by unfold Converts IntegerParameters.fits; decide)
  have actual : sub (PromotionParameters.same (.bits .u8)) unsignedInf unsignedOne =
      .error (.overflowError "cannot negate unsigned number") := by
    decide
  obtain ⟨out, hout, _⟩ := claimed
  rw [actual] at hout
  cases hout

def from_float_exactReasonable : Prop :=
  ∀ {T F : Type} (i : IntegerParameters T) (f : FloatParameters F)
    (showF : F → String) (x : F),
    packetReasonableFloat f x →
    ∃ result, exactFromFloat i f showF x = some result ∧
      match result with
      | .ok q => Canonical i q ∧
          (f.isinf x = true → rd i q = 0 ∧
            intSign (rn i q) = (if f.negative x then -1 else 1)) ∧
          (f.isinf x = false → f.isnan x = false ∧
            Represents i q (f.ratio x).1 (f.ratio x).2)
      | .error e => (∃ s, e = .inexactError s) ∨ (∃ s, e = .overflowError s)

theorem from_float_exactReasonable_weaken :
    from_float_exact → from_float_exactReasonable := by
  intro h T F i f showF x _
  apply h i f showF x


end JuliaLean.Proofs.base.rational.Layer4


namespace JuliaLean.Statements.rational.Layer14

open JuliaLean JuliaLean.base.rational JuliaLean.Reasonable
open JuliaLean.Proofs.base.rational.Layer4

def gcdx_bezoutReasonable : Prop :=
  ∀ {T : Type} (i : IntegerParameters T) (x y : Rational T),
    ReasonableInt (rn i x) → ReasonableInt (rd i x) →
    ReasonableInt (rn i y) → ReasonableInt (rd i y) →
    ∀ (hx : Canonical i x) (hy : Canonical i y),
      let gn : Int := Nat.gcd (rn i x).natAbs (rn i y).natAbs
      let ld : Int := Nat.lcm (rd i x).natAbs (rd i y).natAbs
      let run := JuliaLean.Proofs.base.rational.Layer4.rgcdx i x y
      ((rd i x = 0) ≠ (rd i y = 0) → HasError run) ∧
      (rd i x = 0 → rd i y = 0 →
        ∃ q a b, run = .ok (q, a, b) ∧ Represents i q gn ld ∧
          rn i q = 1 ∧ rd i q = 0 ∧ val i a = 1 ∧ val i b = 1) ∧
      (rn i x = 0 → rn i y = 0 → rd i x > 0 → rd i y > 0 →
        ∃ q a b, run = .ok (q, a, b) ∧ Represents i q 0 1 ∧
          rn i q = 0 ∧ rd i q = 1 ∧ val i a = 0 ∧ val i b = 0) ∧
      (rd i x > 0 → rd i y > 0 → gn ≠ 0 → FitsPair i gn ld →
        i.fits ((rn i x).tdiv gn * ld.tdiv (rd i x)) →
        i.fits ((rn i y).tdiv gn * ld.tdiv (rd i y)) →
        ∃ q a b, run = .ok (q, a, b)) ∧
      (rd i x > 0 → rd i y > 0 → gn ≠ 0 → FitsPair i gn ld →
        ∀ q a b, run = .ok (q, a, b) →
          Represents i q gn ld ∧
          BezoutIdentity i
            (rn i q * rd i x * rd i y)
            ((val i a * rn i x * rd i y + val i b * rn i y * rd i x) * rd i q))

theorem gcdx_bezoutReasonable_weaken : gcdx_bezout → gcdx_bezoutReasonable := by
  intro h T i x y _ _ _ _ hx hy
  apply h i x y hx hy

theorem gcdx_bezoutReasonable_refuted : ¬ gcdx_bezoutReasonable := by
  intro h
  let i : IntegerParameters (JInt .i8) := .bits .i8
  let x : Rational (JInt .i8) := ⟨JInt.lit .i8 100, JInt.lit .i8 1⟩
  let y : Rational (JInt .i8) := ⟨JInt.lit .i8 7, JInt.lit .i8 3⟩
  let q : Rational (JInt .i8) := ⟨JInt.lit .i8 1, JInt.lit .i8 3⟩
  let a : JInt .i8 := JInt.lit .i8 (-3)
  let b : JInt .i8 := JInt.lit .i8 19
  have hx : Canonical i x := by
    change 0 ≤ (1 : Int) ∧ Nat.gcd (100 : Int).natAbs (1 : Int).natAbs = 1
    decide
  have hy : Canonical i y := by
    change 0 ≤ (3 : Int) ∧ Nat.gcd (7 : Int).natAbs (3 : Int).natAbs = 1
    decide
  have hrun : JuliaLean.Proofs.base.rational.Layer4.rgcdx i x y = .ok (q, a, b) := by
    decide
  have hfinal := (h i x y (by decide) (by decide) (by decide) (by decide) hx hy).2.2.2.2
  have hbad := hfinal
    (by change 0 < (1 : Int); omega)
    (by change 0 < (3 : Int); omega)
    (by
      simp [rn, val, IntegerParameters.ops, jintOps, JInt.lit, JInt.wrap, wrapInt,
        IntTy.signed, IntTy.bits, i, x, y]
      all_goals decide)
    (by
      simp [FitsPair, IntegerParameters.fits, rn, rd, val, IntegerParameters.ops,
        jintOps, JInt.lit, JInt.wrap, wrapInt, IntTy.min, IntTy.max,
        IntTy.signed, IntTy.bits, i, x, y]
      all_goals decide)
    q a b hrun
  obtain ⟨_, hbez⟩ := hbad
  have hbez' : (3 : Int) = -2301 := by
    simpa [BezoutIdentity, rn, rd, val, IntegerParameters.ops, jintOps,
      JInt.lit, JInt.wrap, wrapInt, IntTy.signed, IntTy.bits,
      IntTy.min, IntTy.max, i, x, y, q, a, b] using hbez
  omega


end JuliaLean.Statements.rational.Layer14


namespace JuliaLean.Proofs.base.rational.MethodContracts

open JuliaLean JuliaLean.base.rational

def defaultRoundingReasonable : Prop :=
  Models1Group20.RoundNativeDefaultCorrectReasonable ∧
  ∀ (E S T Target R : Type) (typeOf : Rational T → Target)
    (round : Target → Rational T → Rounding → EStateM E S R)
    (x : Rational T) (mode : Rounding) (initial after : S) (error : E),
    round (typeOf x) x mode initial = .error error after →
    roundRatDefaultSource typeOf round x mode initial = .error error after

theorem defaultRoundingReasonable_weaken : defaultRounding → defaultRoundingReasonable := by
  intro h
  apply And.intro
  · apply Models1Group20.RoundNativeDefaultCorrectReasonable_weaken
    apply h.1
  · apply h.2

theorem defaultRoundingReasonable_refuted : ¬ defaultRoundingReasonable := by
  intro h
  exact Models1Group20.RoundNativeDefaultCorrectReasonable_refuted h.1


end JuliaLean.Proofs.base.rational.MethodContracts


namespace JuliaLean.Proofs.base.rational.Layer4

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational JuliaLean.Reasonable

attribute [local instance] JuliaLean.Proofs.base.rational.instDecidableEqExceptTJlErrorOption

theorem from_float_exactReasonable_refuted : ¬ from_float_exactReasonable := by
  intro h
  let f := FloatParameters.ieee .f32 dummyIEEEPair
  let x : JuliaLean.base.float.FV .f32 := Fl.ofInt (2^31)
  let q : Rat .i32 := ⟨JInt.lit .i32 2147483647, JInt.lit .i32 1⟩
  have actual : exactFromFloat (.bits .i32) f reprStr x = some (.ok q) := by
    dsimp only [exactFromFloat, rationalOfFloatSource, FloatParameters.zero]
    rw [approx_two31_i32]
    decide +kernel
  obtain ⟨result, hresult, hcontract⟩ := h (.bits .i32) f reprStr x (by
    change ReasonableFl x
    decide +kernel)
  rw [actual] at hresult
  injection hresult with houtcome
  subst result
  have hrep := (hcontract.2.2 (by decide)).2
  unfold Represents at hrep
  have hcross := hrep.2.1
  revert hcross
  decide +kernel

end JuliaLean.Proofs.base.rational.Layer4


namespace JuliaLean.Statements.rational.Layer11

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational JuliaLean.Reasonable
open JuliaLean.Proofs.base.rational.Layer4

def mixed_gcd_lcmReasonable : Prop :=
  ∀ {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p) (x : Rational T) (y : Rational U)
    (hxn : ReasonableInt (rn i x)) (hxd : ReasonableInt (rd i x))
    (hyn : ReasonableInt (rn j y)) (hyd : ReasonableInt (rd j y))
    (hx : Canonical i x) (hy : Canonical j y),
    GcdLcmOutcome i j p x y
      (gcdRationalSource (fun q => i.ops.iszero q.den) (fun q => j.ops.iszero q.den)
        (mixedGcd m) (mixedLcm m) x y)
      (lcmRationalSource (fun q => i.ops.iszero q.den) (fun q => j.ops.iszero q.den)
        (mixedLcm m) (mixedGcd m) x y)

theorem mixed_gcd_lcmReasonable_weaken :
    mixed_gcd_lcm → mixed_gcd_lcmReasonable := by
  intro h T U P i j p m x y _ _ _ _ hx hy
  apply h i j p m x y hx hy

theorem mixed_gcd_lcmReasonable_refuted : ¬ mixed_gcd_lcmReasonable := by
  intro h
  let i : IntegerParameters (JInt .i8) := .bits .i8
  let j : IntegerParameters (JInt .u8) := .bits .u8
  let p : IntegerParameters (JInt .u8) := .bits .u8
  let m : PromotionParameters i j p := .bits .i8 .u8
  let x : Rat .i8 := ⟨⟨-128, by decide⟩, ⟨1, by decide⟩⟩
  let y : Rat .u8 := ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩
  let run := gcdRationalSource
    (fun q => i.ops.iszero q.den) (fun q => j.ops.iszero q.den)
    (mixedGcd m) (mixedLcm m) x y
  have claimed := h i j p m x y
    (by decide) (by decide) (by decide) (by decide)
    (by unfold Canonical rn rd val IntegerParameters.ops; decide)
    (by unfold Canonical rn rd val IntegerParameters.ops; decide)
  have hs : (rd i x = 0) = (rd j y = 0) := rfl
  have exactResult := (claimed.2 hs).1 (by
    unfold FitsPair IntegerParameters.fits
    decide)
  have actual : run.isOk = false := by decide
  obtain ⟨out, hout, _⟩ := exactResult
  change run = .ok out at hout
  rw [hout] at actual
  cases actual


def manual_float_identityReasonable : Prop :=
  ∀ (s t : IntTy) (a : JInt s) (b : JInt t) (ha : ReasonableJInt a) (hb : ReasonableJInt b)
    (hab : a.val ≠ 0 ∨ b.val > 0)
    (q : Rat (s.promote t)),
    let p := IntegerParameters.bits (s.promote t)
    exactDivideIntsSource
        (rationalPromoteSource (jintPromoteOps s t).promote (rational p)) a b = .ok q →
      JuliaLean.base.float.isequal_IEEEFloat (abstractFloat p q)
        (JuliaLean.base.int.fdiv_BitInteger
          JuliaLean.base.float.float_BitInteger
          JuliaLean.base.float.float_BitInteger
          JuliaLean.base.float.div_IEEEFloat a b) = true

theorem manual_float_identityReasonable_weaken :
    manual_float_identity → manual_float_identityReasonable := by
  intro h ss t a b _ _ hab q
  exact h ss t a b hab q

end JuliaLean.Statements.rational.Layer11
