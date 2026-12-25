import JuliaLean.Proofs.base.rational.ScalarArithmeticContracts
import JuliaLean.Reasonable

namespace JuliaLean.Statements.rational.Layer11

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
open JuliaLean.Proofs.base.rational.Layer4
set_option maxRecDepth 4096

/-- A failed call is an error, without prescribing its exception type. -/
def HasError {T : Type} (run : Jl T) : Prop :=
  ∃ e, run = .error e

/-- Checked arithmetic has an exact reduced result precisely on its declared safe range;
conversion and range failures need only be errors. -/
def FiniteOutcome {T : Type} (i : IntegerParameters T) (run : Jl (Rational T))
    (n d : Int) (converted safe : Prop) : Prop :=
  (¬ converted → HasError run) ∧
  (converted → safe → ExactResult i run n d) ∧
  (converted → ¬ safe → HasError run)

/-- The source-ordered conversions and checked operations of rational-plus/minus-rational. -/
private abbrev addSubAt {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p) (x : Rational T)
    (y : Rational U) : Prop :=
    let cv := Converts i j p x y
    (rd i x > 0 → rd j y > 0 →
      FiniteOutcome p (add m x y)
        (rn i x*rd j y+rn j y*rd i x) (rd i x*rd j y)
        cv (AddSafe i j p x y false) ∧
      FiniteOutcome p (sub m x y)
        (rn i x*rd j y-rn j y*rd i x) (rd i x*rd j y)
        cv (AddSafe i j p x y true)) ∧
    (cv → rd i x = 0 → rd j y = 0 → rn i x = rn j y →
      ExactResult p (add m x y) (rn i x) 0) ∧
    (cv → rd i x = 0 → rd j y = 0 → rn i x ≠ rn j y →
      HasError (add m x y)) ∧
    (¬ cv → HasError (add m x y) ∧ HasError (sub m x y))

def add_sub_exact : Prop :=
  ∀ {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p) (x : Rational T) (y : Rational U),
    Canonical i x → Canonical j y → addSubAt i j p m x y

/-- Infinite operands retain their documented extended-rational values; every other failure
is stated only as an error. -/
private abbrev extendedAddSubAt {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p) (x : Rational T)
    (y : Rational U) : Prop :=
    let cv := Converts i j p x y
    let addRun := add m x y
    let subRun := sub m x y
    (¬ cv → HasError addRun ∧ HasError subRun) ∧
    (cv →
      (rd i x = 0 → rd j y > 0 →
        ExactResult p addRun (rn i x) 0 ∧
        (j.fits (-rn j y) → ExactResult p subRun (rn i x) 0) ∧
        (¬ j.fits (-rn j y) → HasError subRun)) ∧
      (rd i x > 0 → rd j y = 0 →
        (p.fits (rn j y*rd i x) → ExactResult p addRun (rn j y) 0) ∧
        (¬ p.fits (rn j y*rd i x) → HasError addRun) ∧
        (p.fits (-rn j y*rd i x) → ExactResult p subRun (-rn j y) 0) ∧
        (¬ p.fits (-rn j y*rd i x) → HasError subRun)) ∧
      (rd i x = 0 → rd j y = 0 →
        (j.fits (-rn j y) →
          (rn i x = -rn j y → ExactResult p subRun (rn i x) 0) ∧
          (rn i x ≠ -rn j y → HasError subRun)) ∧
        (¬ j.fits (-rn j y) → HasError subRun)))

def extended_add_sub : Prop :=
  ∀ {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p) (x : Rational T) (y : Rational U),
    Canonical i x → Canonical j y → extendedAddSubAt i j p m x y

/-- Finite rational products and quotients succeed on fitting reduced intermediates. -/
private abbrev finiteProductsAndQuotientsAt {T U P : Type} (i : IntegerParameters T)
    (j : IntegerParameters U) (p : IntegerParameters P) (m : PromotionParameters i j p)
    (x : Rational T) (y : Rational U) : Prop :=
    let cv := Converts i j p x y
    let g1 : Int := Nat.gcd (rn i x).natAbs (rd j y).natAbs
    let g2 : Int := Nat.gcd (rd i x).natAbs (rn j y).natAbs
    let mn := (rn i x).tdiv g1*(rn j y).tdiv g2
    let md := (rd i x).tdiv g2*(rd j y).tdiv g1
    let gn : Int := Nat.gcd (rn i x).natAbs (rn j y).natAbs
    let gd : Int := Nat.gcd (rd i x).natAbs (rd j y).natAbs
    let dn := (rn i x).tdiv gn*(rd j y).tdiv gd
    let dd := (rd i x).tdiv gd*(rn j y).tdiv gn
    let mulRun := mulRatRatSource m.prom (dg p p) x y
    let divRun := divRatRatSource m.prom (dg p p) x y
    (¬ cv → HasError mulRun ∧ HasError divRun) ∧
    (cv → rd i x > 0 → rd j y > 0 →
      ((g1 = 0 ∨ g2 = 0) → HasError mulRun) ∧
      (g1 ≠ 0 → g2 ≠ 0 →
        (FitsPair p mn md → ExactResult p mulRun (rn i x*rn j y) (rd i x*rd j y)) ∧
        (¬ FitsPair p mn md → HasError mulRun)) ∧
      (gn = 0 → HasError divRun) ∧
      (gn ≠ 0 →
        (FitsPair p dn dd → (dd < 0 → FitsPair p (-dn) (-dd)) →
          ExactResult p divRun (rn i x*rd j y) (rd i x*rn j y)) ∧
        (¬ (FitsPair p dn dd ∧ (dd < 0 → FitsPair p (-dn) (-dd))) → HasError divRun)))

def finite_products_and_quotients : Prop :=
  ∀ {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p) (x : Rational T) (y : Rational U),
    Canonical i x → Canonical j y → finiteProductsAndQuotientsAt i j p m x y

/-- Mixed rational/integer arithmetic uses the actual promoted source operations. -/
def ScalarOutcome {P : Type} (p : IntegerParameters P) (run : Jl (Rational P))
    (num den k prod result : Int) : Prop :=
  (¬ (p.fits den ∧ p.fits k) → HasError run) ∧
  (p.fits den → p.fits k → ¬ p.fits prod → HasError run) ∧
  (p.fits den → p.fits k → p.fits prod → ¬ p.fits num → HasError run) ∧
  (p.fits den → p.fits k → p.fits prod → p.fits num → ¬ p.fits result → HasError run) ∧
  (p.fits den → p.fits k → p.fits prod → p.fits num → p.fits result →
    ExactResult p run result den)

abbrev scalarAdd {T U P : Type} {i : IntegerParameters T} {j : IntegerParameters U}
    {p : IntegerParameters P} (m : PromotionParameters i j p) :=
  rationalIntegerOpSource m.prom (fun a b => do p.ops.checkedAdd (← m.prom.convertXP a) b)

abbrev scalarSub {T U P : Type} {i : IntegerParameters T} {j : IntegerParameters U}
    {p : IntegerParameters P} (m : PromotionParameters i j p) :=
  rationalIntegerOpSource m.prom (fun a b => do p.ops.checkedSub (← m.prom.convertXP a) b)

private abbrev scalarArithmeticAt {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p) (x : Rational T) (k : U) : Prop :=
    let cv := p.fits (rn i x) ∧ p.fits (rd i x) ∧ p.fits (val j k)
    let prod := rd i x * val j k
    let ga : Int := Nat.gcd (rd i x).natAbs (val j k).natAbs
    let gn : Int := Nat.gcd (rn i x).natAbs (val j k).natAbs
    let mn := rn i x * (val j k).tdiv ga
    let md := (rd i x).tdiv ga
    let dn := (rn i x).tdiv gn
    let dd := rd i x * (val j k).tdiv gn
    (ScalarOutcome p (scalarAdd m x k) (rn i x) (rd i x) (val j k) prod
      (rn i x + prod) ∧
     ScalarOutcome p (scalarSub m x k) (rn i x) (rd i x) (val j k) prod
      (rn i x - prod)) ∧
    (¬ cv → HasError (mulRatIntSource m.prom (dg p p) x k) ∧
      HasError (divRatIntSource m.prom (dg p p) x k)) ∧
    (cv → ga = 0 → HasError (mulRatIntSource m.prom (dg p p) x k)) ∧
    (cv → ga ≠ 0 → FiniteOutcome p (mulRatIntSource m.prom (dg p p) x k)
      (rn i x*val j k) (rd i x) True (FitsPair p mn md)) ∧
    (cv → gn = 0 → HasError (divRatIntSource m.prom (dg p p) x k)) ∧
    (cv → gn ≠ 0 →
      ((p.fits dd ∧ (dd < 0 → FitsPair p (-dn) (-dd)) ∧
          (rd i x = 0 ∧ val j k < 0 → p.fits (-dn))) →
        ExactResult p (divRatIntSource m.prom (dg p p) x k)
          (if decide (rd i x = 0 ∧ val j k < 0) then -rn i x else rn i x)
          (rd i x*val j k)) ∧
      (¬ (p.fits dd ∧ (dd < 0 → FitsPair p (-dn) (-dd)) ∧
          (rd i x = 0 ∧ val j k < 0 → p.fits (-dn))) →
        HasError (divRatIntSource m.prom (dg p p) x k)))

def scalar_arithmetic : Prop :=
  ∀ {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p) (x : Rational T) (k : U),
    Canonical i x → scalarArithmeticAt i j p m x k

/-- Multiplication is exact on success, including infinite values and mixed integer types. -/
def multiplicationAt {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p) (x : Rational T)
    (y : Rational U) : Prop :=
    let cv := Converts i j p x y
    let g1 : Int := Nat.gcd (rn i x).natAbs (rd j y).natAbs
    let g2 : Int := Nat.gcd (rd i x).natAbs (rn j y).natAbs
    let n := (rn i x).tdiv g1 * (rn j y).tdiv g2
    let d := (rd i x).tdiv g2 * (rd j y).tdiv g1
    let run := mulRatRatSource m.prom (dg p p) x y
    (¬ cv → HasError run) ∧
    (cv → (g1 = 0 ∨ g2 = 0 → HasError run) ∧
      (g1 ≠ 0 → g2 ≠ 0 →
        (FitsPair p n d → ExactResult p run (rn i x*rn j y) (rd i x*rd j y)) ∧
        (¬ FitsPair p n d → HasError run)))

def multiplication_exact : Prop :=
  ∀ {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p) (x : Rational T) (y : Rational U),
    Canonical i x → Canonical j y → multiplicationAt i j p m x y

/-- Integer-left addition, subtraction, multiplication and quotient preserve their exact
mathematical ratios on success and return no specified error type on failed conversion. -/
private abbrev integerLeftAt (t s : IntTy) (x : Rat t) (k : JInt s) : Prop :=
    let p := IntegerParameters.bits (t.promote s)
    let prom := JuliaLean.Proofs.base.rational.Layer6.nativePromotion t s
    let addL := integerRationalOpSource prom
      (fun a b => JuliaLean.Proofs.base.rational.Layer6.castInteger
        (JuliaLean.Proofs.base.rational.Layer6.promote_absorption_proven t s).2.2.1
        (JuliaLean.base.checked.checkedAddMixedBits a b)) k x
    let subL := integerRationalOpSource prom
      (fun a b => JuliaLean.Proofs.base.rational.Layer6.castInteger
        (JuliaLean.Proofs.base.rational.Layer6.promote_absorption_proven t s).2.2.1
        (JuliaLean.base.checked.checkedSubMixedBits a b)) k x
    let mulL := mulIntRatSource prom promoteIntegerPairYX (dg p p) k x
    let prod := x.den.val * k.val
    let g : Int := Nat.gcd k.val.natAbs x.den.val.natAbs
    (ScalarOutcome p addL x.num.val x.den.val k.val prod (prod + x.num.val) ∧
      ScalarOutcome p subL x.num.val x.den.val k.val prod (prod - x.num.val)) ∧
    (¬ (p.fits k.val ∧ p.fits x.den.val) → HasError mulL) ∧
    (p.fits k.val → p.fits x.den.val →
      (g = 0 → HasError mulL) ∧
      (g ≠ 0 →
        (¬ p.fits x.num.val → HasError mulL) ∧
        (p.fits x.num.val →
          (p.fits (k.val.tdiv g * x.num.val) →
            ExactResult p mulL (k.val * x.num.val) x.den.val) ∧
          (¬ p.fits (k.val.tdiv g * x.num.val) → HasError mulL))))

def integer_left : Prop :=
  ∀ (t s : IntTy) (x : Rat t) (k : JInt s), Normalized x → integerLeftAt t s x k

/-- Integer-left exact division follows promotion, cancellation, checked multiplication and
sign normalization in Julia's source order. -/
private abbrev integerLeftQuotientAt (s t : IntTy) (k : JInt s) (y : Rat t) : Prop :=
    let p := IntegerParameters.bits (s.promote t)
    let run := divIntRatSource (JuliaLean.Proofs.base.rational.Layer6.nativePromotion s t)
      (dg p p) k y
    let cv := p.fits k.val ∧ p.fits y.num.val ∧ p.fits y.den.val
    let g : Int := Nat.gcd k.val.natAbs y.num.val.natAbs
    let dn := k.val.tdiv g * y.den.val
    let dd := y.num.val.tdiv g
    let safe := p.fits dn ∧ (dd < 0 → FitsPair p (-dn) (-dd))
    (¬ cv → HasError run) ∧
    (cv → g = 0 → HasError run) ∧
    (cv → g ≠ 0 →
      (safe → ExactResult p run (k.val * y.den.val) y.num.val) ∧
      (¬ safe → HasError run))

def integer_left_quotient : Prop :=
  ∀ (s t : IntTy) (k : JInt s) (y : Rat t), Normalized y → integerLeftQuotientAt s t k y

def prop_rational_arithmetic_exact : Prop :=
  add_sub_exact ∧ scalar_arithmetic ∧ extended_add_sub ∧
    finite_products_and_quotients ∧ multiplication_exact ∧ integer_left ∧ integer_left_quotient

open JuliaLean.Reasonable in
private abbrev reasonableRatInput {T : Type} (i : IntegerParameters T) (x : Rational T) : Prop :=
  ReasonableInt (rn i x) ∧ ReasonableInt (rd i x)

open JuliaLean.Reasonable in
def RationalArithmeticExactReasonable : Prop :=
  (∀ {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p) (x : Rational T) (y : Rational U),
    Canonical i x → Canonical j y → reasonableRatInput i x → reasonableRatInput j y →
    addSubAt i j p m x y ∧ extendedAddSubAt i j p m x y ∧
      finiteProductsAndQuotientsAt i j p m x y ∧ multiplicationAt i j p m x y) ∧
  (∀ {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p) (x : Rational T) (k : U),
    Canonical i x → reasonableRatInput i x → ReasonableInt (val j k) →
    scalarArithmeticAt i j p m x k) ∧
  (∀ (t s : IntTy) (x : Rat t) (k : JInt s), Normalized x →
    ReasonableJInt x.num → ReasonableJInt x.den → ReasonableJInt k → integerLeftAt t s x k) ∧
  (∀ (s t : IntTy) (k : JInt s) (y : Rat t), Normalized y →
    ReasonableJInt k → ReasonableJInt y.num → ReasonableJInt y.den → integerLeftQuotientAt s t k y)

theorem RationalArithmeticExactReasonable_weaken :
    prop_rational_arithmetic_exact → RationalArithmeticExactReasonable := by
  rintro ⟨addSub, scalar, extended, finite, mul, left, quotient⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T U P i j p m x y hx hy _ _
    exact ⟨addSub i j p m x y hx hy, extended i j p m x y hx hy,
      finite i j p m x y hx hy, mul i j p m x y hx hy⟩
  · intro T U P i j p m x k hx _ _
    exact scalar i j p m x k hx
  · intro t s x k hx _ _ _
    exact left t s x k hx
  · intro s t k y hy _ _ _
    exact quotient s t k y hy


def mixed_arithmetic : Prop := scalar_arithmetic ∧ integer_left

/-- Rational gcd and lcm use the mixed native integer gcd/lcm dispatch on their components. -/
def GcdLcmOutcome {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (x : Rational T) (y : Rational U)
    (gRun lRun : Jl (Rational P)) : Prop :=
  let gn : Int := Nat.gcd (rn i x).natAbs (rn j y).natAbs
  let gd : Int := Nat.gcd (rd i x).natAbs (rd j y).natAbs
  let ln : Int := Nat.lcm (rn i x).natAbs (rn j y).natAbs
  let ld : Int := Nat.lcm (rd i x).natAbs (rd j y).natAbs
  ((rd i x = 0) ≠ (rd j y = 0) → HasError gRun ∧ HasError lRun) ∧
  ((rd i x = 0) = (rd j y = 0) →
    (FitsPair p gn ld → ExactResult p gRun gn ld) ∧
    (FitsPair p ln gd → ExactResult p lRun ln gd) ∧
    (¬ p.fits gn ∨ ¬ p.fits ld → HasError gRun) ∧
    (¬ p.fits ln ∨ ¬ p.fits gd → HasError lRun))

def mixed_gcd_lcm : Prop :=
  ∀ {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p) (x : Rational T) (y : Rational U)
    (hx : Canonical i x) (hy : Canonical j y),
    GcdLcmOutcome i j p x y
      (gcdRationalSource (fun q => i.ops.iszero q.den) (fun q => j.ops.iszero q.den)
        (mixedGcd m) (mixedLcm m) x y)
      (lcmRationalSource (fun q => i.ops.iszero q.den) (fun q => j.ops.iszero q.den)
        (mixedLcm m) (mixedGcd m) x y)


end JuliaLean.Statements.rational.Layer11

namespace JuliaLean.Statements.rational.Layer11

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
open JuliaLean.Proofs.base.rational.Layer4

/-- Successful Float64 rationalization returns a canonical value, canonical zero/infinity,
and an IEEE-equal Float64 round trip. -/
def float_roundtrip : Prop :=
  ∀ {T : Type} (i : IntegerParameters T)
    (o : JuliaLean.base.math.IEEEOps .f32 × JuliaLean.base.math.IEEEOps .f64)
    (showF : JuliaLean.base.float.FV .f64 → String) (x : JuliaLean.base.float.FV .f64)
    (q : Rational T),
    let f := FloatParameters.ieee .f64 o
    exactFromFloat i f showF x = some (.ok q) →
      Canonical i q ∧
      (rn i q = 0 → rd i q = 1) ∧
      (rd i q = 0 → (rn i q).natAbs = 1) ∧
      f.eq x (toFloat i f q) = true

/-- The manual's Float64 identity applies to any two native integer types, apart from
`a == 0 && b <= 0`. -/
def manual_float_identity : Prop :=
  ∀ (s t : IntTy) (a : JInt s) (b : JInt t) (hab : a.val ≠ 0 ∨ b.val > 0)
    (q : Rat (s.promote t)),
    let p := IntegerParameters.bits (s.promote t)
    exactDivideIntsSource
        (rationalPromoteSource (jintPromoteOps s t).promote (rational p)) a b = .ok q →
      JuliaLean.base.float.isequal_IEEEFloat (abstractFloat p q)
        (JuliaLean.base.int.fdiv_BitInteger
          JuliaLean.base.float.float_BitInteger
          JuliaLean.base.float.float_BitInteger
          JuliaLean.base.float.div_IEEEFloat a b) = true

/-- Every finite half-integer rational with the same exact Float64 value hashes identically. -/
def hash_value : Prop :=
  ∀ (t : IntTy) (ht : t ≠ .i128 ∧ t ≠ .u128)
    (o : JuliaLean.base.math.IEEEOps .f64) (q : Rat t) (seed : JInt .u64)
    (hq : Normalized q) (hhalf : q.den.val = 2)
    (x : JuliaLean.base.float.FV .f64)
    (hx : JuliaLean.base.float.isfinite_IEEEFloat x = true)
    (hval : (Fl.toRat x).1 * q.den.val = q.num.val * (Fl.toRat x).2),
    hashRat ht o q seed = JuliaLean.base.hashing.hashFloat64Canonical x seed

end JuliaLean.Statements.rational.Layer11

namespace JuliaLean.Statements.rational.Layer11

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
open JuliaLean.Proofs.base.rational.Layer4
open JuliaLean.Proofs.base.rational.Layer5

/-- All IEEE formats reject finite comparisons with non-dyadic rational denominators and agree
with exact float/integer equality when the denominator is one. -/
def float_equality : Prop :=
  ∀ (t : IntTy) (f : JuliaLean.base.float.FTy)
    (o : JuliaLean.base.math.IEEEOps .f32 × JuliaLean.base.math.IEEEOps .f64)
    (q : Rat t) (x : JuliaLean.base.float.FV f) (hq : Normalized q)
    (hx : JuliaLean.base.float.isfinite_IEEEFloat x = true),
    let fp := JuliaLean.Proofs.base.rational.Layer5.FloatParameters.ieee f o
    let subOne := fun n : JInt t => JuliaLean.base.int.binop JuliaLean.base.int.sub n (JInt.lit .i64 1)
    let div := JuliaLean.base.int.fdiv_BitInteger JuliaLean.base.float.float_BitInteger
      JuliaLean.base.float.float_BitInteger JuliaLean.base.float.div_IEEEFloat
    let eqFF := fun a : JuliaLean.base.float.FV f =>
      fun b : JuliaLean.base.float.FV .f64 =>
        JuliaLean.base.float.eq_IEEEFloat (JuliaLean.base.float.convertFloat .f64 a) b
    let left := eqFloatRatSource JuliaLean.base.float.isfinite_IEEEFloat
      JuliaLean.base.int.count_ones (fun n => JuliaLean.base.int.eq n (JInt.lit .i64 1))
      subOne JuliaLean.base.int.top_set_bit (fun a e => fp.ldexp a e.val)
      JuliaLean.base.float.eq_FI div eqFF x q
    let right := eqRatFloatSource JuliaLean.base.float.isfinite_IEEEFloat
      JuliaLean.base.int.count_ones (fun n => JuliaLean.base.int.eq n (JInt.lit .i64 1))
      subOne JuliaLean.base.int.top_set_bit (fun a e => fp.ldexp a e.val)
      JuliaLean.base.float.eq_FI div eqFF q x
    (q.den.val > 0 → (¬ ∃ k : Nat, q.den.val = 2^k) → left = false ∧ right = false) ∧
    (q.den.val = 1 →
      left = JuliaLean.base.float.eq_FI x q.num ∧
      right = JuliaLean.base.float.eq_FI x q.num)

/-- Four independent native input types implement the exact in-range barycentric value. -/
abbrev lerpiNative := JuliaLean.Proofs.base.rational.Layer10.lerpiNative

def mixed_interpolation : Prop :=
  JuliaLean.Proofs.base.rational.Layer10.mixed_interpolation

end JuliaLean.Statements.rational.Layer11
namespace JuliaLean.Statements.rational.Layer17

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
open JuliaLean.Proofs.base.rational.Layer4
set_option maxRecDepth 4096

def HasError {T : Type} (run : Jl T) : Prop :=
  ∃ e, run = .error e

def ScalarOutcome {P : Type} (p : IntegerParameters P) (run : Jl (Rational P))
    (num den k prod result : Int) : Prop :=
  (¬ (p.fits den ∧ p.fits k) → HasError run) ∧
  (p.fits den → p.fits k → ¬ p.fits prod → HasError run) ∧
  (p.fits den → p.fits k → p.fits prod → ¬ p.fits num → HasError run) ∧
  (p.fits den → p.fits k → p.fits prod → p.fits num → ¬ p.fits result → HasError run) ∧
  (p.fits den → p.fits k → p.fits prod → p.fits num → p.fits result →
    ExactResult p run result den)

def integer_left : Prop :=
  ∀ (t s : IntTy) (x : Rat t) (k : JInt s) (hx : Normalized x),
    let p := IntegerParameters.bits (t.promote s)
    let prom := JuliaLean.Proofs.base.rational.Layer6.nativePromotion t s
    let addL := integerRationalOpSource prom
      (fun a b => JuliaLean.Proofs.base.rational.Layer6.castInteger
        (JuliaLean.Proofs.base.rational.Layer6.promote_absorption_proven t s).2.2.1
        (JuliaLean.base.checked.checkedAddMixedBits a b)) k x
    let subL := integerRationalOpSource prom
      (fun a b => JuliaLean.Proofs.base.rational.Layer6.castInteger
        (JuliaLean.Proofs.base.rational.Layer6.promote_absorption_proven t s).2.2.1
        (JuliaLean.base.checked.checkedSubMixedBits a b)) k x
    let mulL := mulIntRatSource prom promoteIntegerPairYX (dg p p) k x
    let prod := x.den.val * k.val
    let g : Int := Nat.gcd k.val.natAbs x.den.val.natAbs
    (ScalarOutcome p addL x.num.val x.den.val k.val prod (prod + x.num.val) ∧
      ScalarOutcome p subL x.num.val x.den.val k.val prod (prod - x.num.val)) ∧
    (¬ (p.fits k.val ∧ p.fits x.den.val) → HasError mulL) ∧
    (p.fits k.val → p.fits x.den.val →
      (g = 0 → HasError mulL) ∧
      (g ≠ 0 →
        (¬ p.fits x.num.val → HasError mulL) ∧
        (p.fits x.num.val →
          (p.fits (k.val.tdiv g * x.num.val) →
            ExactResult p mulL (k.val * x.num.val) x.den.val) ∧
          (¬ p.fits (k.val.tdiv g * x.num.val) → HasError mulL))))

def mixed_left_value : Prop := integer_left

end JuliaLean.Statements.rational.Layer17
namespace JuliaLean.Statements.rational.Layer21

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
open JuliaLean.Proofs.base.rational.Layer4
set_option maxRecDepth 4096

def HasError {T : Type} (run : Jl T) : Prop :=
  ∃ e, run = .error e

def FiniteOutcome {T : Type} (i : IntegerParameters T) (run : Jl (Rational T))
    (n d : Int) (converted safe : Prop) : Prop :=
  (¬ converted → HasError run) ∧
  (converted → safe → ExactResult i run n d) ∧
  (converted → ¬ safe → HasError run)

def ScalarOutcome {P : Type} (p : IntegerParameters P) (run : Jl (Rational P))
    (num den k prod result : Int) : Prop :=
  (¬ (p.fits den ∧ p.fits k) → HasError run) ∧
  (p.fits den → p.fits k → ¬ p.fits prod → HasError run) ∧
  (p.fits den → p.fits k → p.fits prod → ¬ p.fits num → HasError run) ∧
  (p.fits den → p.fits k → p.fits prod → p.fits num → ¬ p.fits result → HasError run) ∧
  (p.fits den → p.fits k → p.fits prod → p.fits num → p.fits result →
    ExactResult p run result den)

def scalarAddNative {t s : IntTy} (x : Rat t) (k : JInt s) : Jl (Rat (t.promote s)) :=
  JuliaLean.base.rational.rationalIntegerOpSource
    (JuliaLean.Proofs.base.rational.Layer6.nativePromotion t s)
    (fun a b => JuliaLean.Proofs.base.rational.Layer6.castInteger
      (JuliaLean.Proofs.base.rational.Layer6.promote_absorption_proven t s).1
      (JuliaLean.base.checked.checkedAddMixedBits a b)) x k

def scalarSubNative {t s : IntTy} (x : Rat t) (k : JInt s) : Jl (Rat (t.promote s)) :=
  JuliaLean.base.rational.rationalIntegerOpSource
    (JuliaLean.Proofs.base.rational.Layer6.nativePromotion t s)
    (fun a b => JuliaLean.Proofs.base.rational.Layer6.castInteger
      (JuliaLean.Proofs.base.rational.Layer6.promote_absorption_proven t s).1
      (JuliaLean.base.checked.checkedSubMixedBits a b)) x k

def publicPlusRI {t s : IntTy} (x : Rat t) (k : JInt s) : Jl (Rat (t.promote s)) :=
  scalarAddNative x k

def publicMinusRI {t s : IntTy} (x : Rat t) (k : JInt s) : Jl (Rat (t.promote s)) :=
  scalarSubNative x k

def publicTimesRI {t s : IntTy} (x : Rat t) (k : JInt s) : Jl (Rat (t.promote s)) :=
  let p := IntegerParameters.bits (t.promote s)
  JuliaLean.base.rational.mulRatIntSource
    (JuliaLean.Proofs.base.rational.Layer6.nativePromotion t s) (dg p p) x k

def publicExactDivideRI {t s : IntTy} (x : Rat t) (k : JInt s) : Jl (Rat (t.promote s)) :=
  let p := IntegerParameters.bits (t.promote s)
  JuliaLean.base.rational.divRatIntSource
    (JuliaLean.Proofs.base.rational.Layer6.nativePromotion t s) (dg p p) x k

def publicDivideRI {t s : IntTy} (x : Rat t) (k : JInt s) : Jl (Rat (t.promote s)) :=
  publicExactDivideRI x k

def publicPlusIR {t s : IntTy} (k : JInt s) (x : Rat t) : Jl (Rat (t.promote s)) :=
  JuliaLean.base.rational.integerRationalOpSource
    (JuliaLean.Proofs.base.rational.Layer6.nativePromotion t s)
    (fun a b => JuliaLean.Proofs.base.rational.Layer6.castInteger
      (JuliaLean.Proofs.base.rational.Layer6.promote_absorption_proven t s).2.2.1
      (JuliaLean.base.checked.checkedAddMixedBits a b)) k x

def publicMinusIR {t s : IntTy} (k : JInt s) (x : Rat t) : Jl (Rat (t.promote s)) :=
  JuliaLean.base.rational.integerRationalOpSource
    (JuliaLean.Proofs.base.rational.Layer6.nativePromotion t s)
    (fun a b => JuliaLean.Proofs.base.rational.Layer6.castInteger
      (JuliaLean.Proofs.base.rational.Layer6.promote_absorption_proven t s).2.2.1
      (JuliaLean.base.checked.checkedSubMixedBits a b)) k x

def publicTimesIR {t s : IntTy} (k : JInt s) (x : Rat t) : Jl (Rat (t.promote s)) :=
  let p := IntegerParameters.bits (t.promote s)
  JuliaLean.base.rational.mulIntRatSource
    (JuliaLean.Proofs.base.rational.Layer6.nativePromotion t s)
    JuliaLean.base.rational.promoteIntegerPairYX (dg p p) k x

def publicExactDivideIR {s t : IntTy} (k : JInt s) (y : Rat t) : Jl (Rat (s.promote t)) :=
  let p := IntegerParameters.bits (s.promote t)
  JuliaLean.base.rational.divIntRatSource
    (JuliaLean.Proofs.base.rational.Layer6.nativePromotion s t) (dg p p) k y

def publicDivideIR {s t : IntTy} (k : JInt s) (y : Rat t) : Jl (Rat (s.promote t)) :=
  publicExactDivideIR k y

def public_scalar_arithmetic : Prop :=
  ∀ (t s : IntTy) (x : Rat t) (k : JInt s) (hx : Canonical (IntegerParameters.bits t) x),
    let i := IntegerParameters.bits t
    let j := IntegerParameters.bits s
    let p := IntegerParameters.bits (t.promote s)
    let cv := p.fits (rn i x) ∧ p.fits (rd i x) ∧ p.fits (val j k)
    let prod := rd i x * val j k
    let ga : Int := Nat.gcd (rd i x).natAbs (val j k).natAbs
    let gn : Int := Nat.gcd (rn i x).natAbs (val j k).natAbs
    let mn := rn i x * (val j k).tdiv ga
    let md := (rd i x).tdiv ga
    let dn := (rn i x).tdiv gn
    let dd := rd i x * (val j k).tdiv gn
    let divNum := if decide (rd i x = 0 ∧ val j k < 0) then -rn i x else rn i x
    let addRun := publicPlusRI x k
    let subRun := publicMinusRI x k
    let mulRun := publicTimesRI x k
    let divRun := publicExactDivideRI x k
    let slashRun := publicDivideRI x k
    (ScalarOutcome p addRun (rn i x) (rd i x) (val j k) prod (rn i x + prod) ∧
      ScalarOutcome p subRun (rn i x) (rd i x) (val j k) prod (rn i x - prod)) ∧
    (¬ cv → HasError mulRun ∧ HasError divRun ∧ HasError slashRun) ∧
    (cv → ga = 0 → HasError mulRun) ∧
    (cv → ga ≠ 0 → FiniteOutcome p mulRun
      (rn i x * val j k) (rd i x) True (FitsPair p mn md)) ∧
    (cv → gn = 0 → HasError divRun ∧ HasError slashRun) ∧
    (cv → gn ≠ 0 →
      ((p.fits dd ∧ (dd < 0 → FitsPair p (-dn) (-dd)) ∧
          (rd i x = 0 ∧ val j k < 0 → p.fits (-dn))) →
        ExactResult p divRun divNum (rd i x * val j k) ∧
        ExactResult p slashRun divNum (rd i x * val j k)) ∧
      (¬ (p.fits dd ∧ (dd < 0 → FitsPair p (-dn) (-dd)) ∧
          (rd i x = 0 ∧ val j k < 0 → p.fits (-dn))) →
        HasError divRun ∧ HasError slashRun))

def public_integer_left : Prop :=
  ∀ (t s : IntTy) (x : Rat t) (k : JInt s) (hx : Normalized x),
    let p := IntegerParameters.bits (t.promote s)
    let addRun := publicPlusIR k x
    let subRun := publicMinusIR k x
    let mulRun := publicTimesIR k x
    let prod := x.den.val * k.val
    let g : Int := Nat.gcd k.val.natAbs x.den.val.natAbs
    (ScalarOutcome p addRun x.num.val x.den.val k.val prod (prod + x.num.val) ∧
      ScalarOutcome p subRun x.num.val x.den.val k.val prod (prod - x.num.val)) ∧
    (¬ (p.fits k.val ∧ p.fits x.den.val) → HasError mulRun) ∧
    (p.fits k.val → p.fits x.den.val →
      (g = 0 → HasError mulRun) ∧
      (g ≠ 0 →
        (¬ p.fits x.num.val → HasError mulRun) ∧
        (p.fits x.num.val →
          (p.fits (k.val.tdiv g * x.num.val) →
            ExactResult p mulRun (k.val * x.num.val) x.den.val) ∧
          (¬ p.fits (k.val.tdiv g * x.num.val) → HasError mulRun))))

def public_integer_left_quotient : Prop :=
  ∀ (s t : IntTy) (k : JInt s) (y : Rat t) (hy : Normalized y),
    let p := IntegerParameters.bits (s.promote t)
    let run := publicExactDivideIR k y
    let slashRun := publicDivideIR k y
    let cv := p.fits k.val ∧ p.fits y.num.val ∧ p.fits y.den.val
    let g : Int := Nat.gcd k.val.natAbs y.num.val.natAbs
    let dn := k.val.tdiv g * y.den.val
    let dd := y.num.val.tdiv g
    let safe := p.fits dn ∧ (dd < 0 → FitsPair p (-dn) (-dd))
    (¬ cv → HasError run ∧ HasError slashRun) ∧
    (cv → g = 0 → HasError run ∧ HasError slashRun) ∧
    (cv → g ≠ 0 →
      (safe → ExactResult p run (k.val * y.den.val) y.num.val ∧
        ExactResult p slashRun (k.val * y.den.val) y.num.val) ∧
      (¬ safe → HasError run ∧ HasError slashRun))

def mixed_arithmetic : Prop :=
  public_scalar_arithmetic ∧ public_integer_left ∧ public_integer_left_quotient

end JuliaLean.Statements.rational.Layer21
