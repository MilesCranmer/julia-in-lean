import JuliaLean.Proofs.base.rational.ExactArithmeticContracts

namespace JuliaLean.Proofs.base.rational.Layer11

open JuliaLean.Proofs.base.rational.Layer4
open JuliaLean.base.rational

theorem mixed_gcd_lcm_refuted :
    ¬ JuliaLean.Statements.rational.Layer11.mixed_gcd_lcm := by
  intro h
  let i : IntegerParameters (JInt .i8) := .bits .i8
  let j : IntegerParameters (JInt .u8) := .bits .u8
  let p : IntegerParameters (JInt .u8) := .bits .u8
  let m : PromotionParameters i j p := .bits .i8 .u8
  let x : Rat .i8 := ⟨JInt.lit .i8 (-128), JInt.lit .i8 1⟩
  let y : Rat .u8 := ⟨JInt.lit .u8 2, JInt.lit .u8 1⟩
  have hx : Canonical i x := by
    change 0 ≤ (1 : Int) ∧ Nat.gcd (Int.natAbs (-128)) (Int.natAbs 1) = 1
    decide
  have hy : Canonical j y := by
    change 0 ≤ (1 : Int) ∧ Nat.gcd (Int.natAbs 2) (Int.natAbs 1) = 1
    decide
  have hfinite : (rd i x = 0) = (rd j y = 0) := by
    change ((1 : Int) = 0) = ((1 : Int) = 0)
    rfl
  have hgn : (Nat.gcd (rn i x).natAbs (rn j y).natAbs : Int) = 2 := by
    decide
  have hld : (Nat.lcm (rd i x).natAbs (rd j y).natAbs : Int) = 1 := by
    decide
  have hfit : FitsPair p
      (Nat.gcd (rn i x).natAbs (rn j y).natAbs : Int)
      (Nat.lcm (rd i x).natAbs (rd j y).natAbs : Int) := by
    rw [hgn, hld]
    unfold FitsPair IntegerParameters.fits
    decide
  let gRun := JuliaLean.base.rational.gcdRationalSource
    (fun q => i.ops.iszero q.den) (fun q => j.ops.iszero q.den)
    (mixedGcd m) (mixedLcm m) x y
  have hsuccess : ExactResult p gRun 2 1 := by
    have hresult := ((h i j p m x y hx hy).2 hfinite).1 hfit
    simpa [JuliaLean.Statements.rational.Layer11.GcdLcmOutcome, rn, rd,
      val, gRun, i, j, p, x, y, IntegerParameters.ops, jintOps,
      JInt.lit, JInt.wrap, wrapInt, IntTy.signed, IntTy.bits,
      IntTy.promote] using hresult
  have hbad :
      (JuliaLean.base.intfuncs.gcdMixedBits
        (JInt.lit .i8 (-128)) (JInt.lit .u8 2)).isOk = false := by
    decide
  cases hcall : JuliaLean.base.intfuncs.gcdMixedBits
      (JInt.lit .i8 (-128)) (JInt.lit .u8 2) with
  | error e =>
    have hmixed : mixedGcd m x.num y.num = .error e := by
      simpa [Layer4.mixedGcd, m, i, j, p, x, y,
        IntTy.promote, IntTy.bits, IntTy.signed] using hcall
    have hfiniteBool : (i.ops.iszero x.den != j.ops.iszero y.den) = false := by
      decide
    have hrun : gRun = .error e := by
      change JuliaLean.base.rational.gcdRationalSource
        (fun q => i.ops.iszero q.den) (fun q => j.ops.iszero q.den)
        (mixedGcd m) (mixedLcm m) x y = .error e
      simp [JuliaLean.base.rational.gcdRationalSource, hfiniteBool, hmixed]
    obtain ⟨q, hq, _⟩ := hsuccess
    rw [hrun] at hq
    cases hq
  | ok g =>
    rw [hcall] at hbad
    cases hbad

theorem manual_float_identity_refuted :
    ¬ JuliaLean.Statements.rational.Layer11.manual_float_identity := by
  intro h
  let a : JInt .i64 := JInt.lit .i64 9007199254740993
  let b : JInt .i64 := JInt.lit .i64 9007199254740996
  let q : Rat .i64 :=
    ⟨JInt.lit .i64 3002399751580331, JInt.lit .i64 3002399751580332⟩
  have hsuccess :
      exactDivideIntsSource
        (rationalPromoteSource (jintPromoteOps .i64 .i64).promote
          (rational (IntegerParameters.bits .i64))) a b = .ok q := by
    decide +kernel
  have hresult := h .i64 .i64 a b (by decide) q hsuccess
  have hneq :
      JuliaLean.base.float.isequal_IEEEFloat
        (abstractFloat (IntegerParameters.bits (IntTy.promote .i64 .i64)) q)
        (JuliaLean.base.int.fdiv_BitInteger
          JuliaLean.base.float.float_BitInteger
          JuliaLean.base.float.float_BitInteger
          JuliaLean.base.float.div_IEEEFloat a b) = false := by
    decide +kernel
  rw [hneq] at hresult
  cases hresult

end JuliaLean.Proofs.base.rational.Layer11
namespace JuliaLean.Statements.rational.Layer12

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
open JuliaLean.Proofs.base.rational.Layer4
set_option maxRecDepth 4096

def HasError {T : Type} (run : Jl T) : Prop :=
  ∃ e, run = .error e

end JuliaLean.Statements.rational.Layer12

namespace JuliaLean.Statements.rational.Layer12.Fma

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
open JuliaLean.Proofs.base.rational.Layer5

def ConstructorOutcomeAny {T : Type} (i : IntegerParameters T)
    (run : Jl (Rational T)) (n d : Int) : Prop :=
  let g := Nat.gcd n.natAbs d.natAbs
  let a := if i.ops.isUnsignedOrBool then ((reduced n d).1.natAbs : Int) else (reduced n d).1
  let b := if i.ops.isUnsignedOrBool then ((reduced n d).2.natAbs : Int) else (reduced n d).2
  let negativeUnsigned := i.ops.isUnsignedOrBool = true ∧ n ≠ 0 ∧ ((n < 0) ≠ (d < 0))
  let converted := FitsPair i a b
  let normalized := b < 0 → FitsPair i (-a) (-b)
  (g = 0 → JuliaLean.Statements.rational.Layer12.HasError run) ∧
  (g ≠ 0 → negativeUnsigned → JuliaLean.Statements.rational.Layer12.HasError run) ∧
  (g ≠ 0 → ¬ negativeUnsigned → ¬ converted →
    JuliaLean.Statements.rational.Layer12.HasError run) ∧
  (g ≠ 0 → ¬ negativeUnsigned → converted →
    (normalized → ExactResult i run n d) ∧
    (¬ normalized → JuliaLean.Statements.rational.Layer12.HasError run))

def AddOutcomeAny {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (x : Rational T) (y : Rational U)
    (run : Jl (Rational P)) : Prop :=
  let g : Int := Nat.gcd (rd i x).natAbs (rd j y).natAbs
  let a := rn i x * (rd j y).tdiv g
  let b := rn j y * (rd i x).tdiv g
  let d := rd i x * (rd j y).tdiv g
  let cv := Converts i j p x y
  (¬ cv → JuliaLean.Statements.rational.Layer12.HasError run) ∧
  (cv → g = 0 →
    (rn i x = rn j y → ExactResult p run (rn i x) 0) ∧
    (rn i x ≠ rn j y → JuliaLean.Statements.rational.Layer12.HasError run)) ∧
  (cv → g ≠ 0 →
    ((p.fits a ∧ p.fits b ∧ p.fits (a+b) ∧ p.fits d) →
      ConstructorOutcomeAny p run (a+b) d) ∧
    (¬ (p.fits a ∧ p.fits b ∧ p.fits (a+b) ∧ p.fits d) →
      JuliaLean.Statements.rational.Layer12.HasError run))

def fma_exact : Prop :=
  ∀ {T U P V W : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (v : IntegerParameters V) (w : IntegerParameters W)
    (mp : PromotionParameters i j p) (ma : PromotionParameters p v w)
    (x : Rational T) (y : Rational U) (z : Rational V)
    (hx : Canonical i x) (hy : Canonical j y) (hz : Canonical v z),
    let cv := Converts i j p x y
    let g1 : Int := Nat.gcd (rn i x).natAbs (rd j y).natAbs
    let g2 : Int := Nat.gcd (rd i x).natAbs (rn j y).natAbs
    let n := (rn i x).tdiv g1 * (rn j y).tdiv g2
    let d := (rd i x).tdiv g2 * (rd j y).tdiv g1
    let mulRun := mulRatRatSource mp.prom (dg p p) x y
    let addRun := fmaRatSource (mulRatRatSource mp.prom (dg p p)) (add ma) x y z
    (¬ cv → JuliaLean.Statements.rational.Layer12.HasError addRun) ∧
    (cv → (g1 = 0 ∨ g2 = 0 →
        JuliaLean.Statements.rational.Layer12.HasError addRun) ∧
      (g1 ≠ 0 → g2 ≠ 0 →
        (FitsPair p n d →
          ∃ product, mulRun = .ok product ∧
            Represents p product (rn i x*rn j y) (rd i x*rd j y) ∧
            AddOutcomeAny p v w product z (add ma product z)) ∧
        (¬ FitsPair p n d → JuliaLean.Statements.rational.Layer12.HasError addRun))) ∧
    (rd i x > 0 → rd j y > 0 → rd v z > 0 →
      ∀ q, addRun = .ok q →
        Represents w q
          (rn i x*rn j y*rd v z + rn v z*rd i x*rd j y)
          (rd i x*rd j y*rd v z))

end JuliaLean.Statements.rational.Layer12.Fma

namespace JuliaLean.Statements.rational.Layer12

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
open JuliaLean.Proofs.base.rational.Layer4

def rational_fma_value : Prop := JuliaLean.Statements.rational.Layer12.Fma.fma_exact

def bool_rounding_integer_target : Prop :=
  ∀ (t : IntTy) (x : Rational Bool) (mode : Rounding)
    (hvalid : x.num = true ∨ x.den = true),
    let run := roundBoolRationalSource (JInt t) true
      (JuliaLean.Proofs.base.rational.Layer5.boolInteger t) x mode
    (x.den = false → HasError run) ∧
    (x.den = true → ∃ out, run = .ok out ∧
      out.val = (if x.num then 1 else 0) ∧
      out.val * (if x.den then 1 else 0) = (if x.num then 1 else 0))

def boolEqInt (b : Bool) (n : JInt .i64) : Bool :=
  JuliaLean.base.int.eq (JuliaLean.base.int.ofBool .i64 b) n

def bool_rounding_bool_target : Prop :=
  ∀ (x : Rational Bool) (mode : Rounding)
    (hvalid : x.num = true ∨ x.den = true),
    let eqLit := fun (q : Rational Bool) (n : Int) =>
      eqRatIntSource
        (fun b => boolEqInt b (JInt.lit .i64 1))
        boolEqInt q (JInt.lit .i64 n)
    let run := roundBoolRationalSource Bool true
      (fun q => boolOfRatSource (fun q => eqLit q 0) (fun q => eqLit q 1)
        q inexactErrorCore) x mode
    (x.den = false → HasError run) ∧
    (x.den = true → run = .ok x.num)

def prop_rational_bool_rounding : Prop :=
  bool_rounding_integer_target ∧ bool_rounding_bool_target ∧
    JuliaLean.Proofs.base.rational.Layer10.bool_rounding_noninteger

end JuliaLean.Statements.rational.Layer12
namespace JuliaLean.Proofs.base.rational




namespace Layer12

theorem prop_rational_bool_rounding_layer12_proven :
    JuliaLean.Statements.rational.Layer12.prop_rational_bool_rounding := by
  refine ⟨?_, ?_, Layer10.prop_rational_bool_rounding_proven.2.2⟩
  · intro t x mode hvalid
    have h := Layer5.bool_rounding_proven t x mode hvalid
    refine ⟨?_, h.2⟩
    intro hden
    exact ⟨.divideError, h.1 hden⟩
  · intro x mode hvalid
    have hbool : Layer10.boolEqInt =
        JuliaLean.Statements.rational.Layer12.boolEqInt := by
      funext b n
      rfl
    have h := Layer10.prop_rational_bool_rounding_proven.2.1 x mode hvalid
    refine ⟨?_, ?_⟩
    · intro hden
      exact ⟨.divideError, by simpa [hbool] using h.1 hden⟩
    · intro hden
      simpa [hbool] using h.2 hden

end Layer12

namespace Accepted

set_option maxRecDepth 10000

def prop_rational_integer_rationalize_range : Prop :=
  Layer3.integer_construction ∧
  Layer3.rationalize_integer


def prop_rational_mixed_rounded_quotient : Prop :=
  Layer5.mixed_rounded_rationals ∧
  Layer5.mixed_rounded_scalars
theorem prop_rational_mixed_rounded_quotient_proven :
    prop_rational_mixed_rounded_quotient :=
  ⟨Layer5.mixed_rounded_rationals_proven, Layer5.mixed_rounded_scalars_proven⟩


theorem prop_rational_integer_rationalize_range_proven : prop_rational_integer_rationalize_range :=
  ⟨Layer3.integer_construction_proven, Layer3.rationalize_integer_proven⟩

end Accepted


end JuliaLean.Proofs.base.rational
