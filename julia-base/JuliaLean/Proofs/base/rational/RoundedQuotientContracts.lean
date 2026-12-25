import JuliaLean.Proofs.base.rational.ComplexAndPromotionContracts

namespace JuliaLean.Proofs.base.rational.Models1Group20

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20

/-!
Independent native rounded-division specifications.

The arithmetic specification uses unbounded integers only to describe exact
values. It never supplies an operation or correctness law to the model. The
rounding relation is given by bounding inequalities and distance/tie rules,
not by the source's divrem implementation. Input preconditions are precisely
`Normalized`, the existing rational representation invariant.

The contracts include every input of every represented native type. A failed
checked intermediate is part of the conclusion, never a precondition. Native
mixed unsigned/signed integer quotients may wrap after a sign conversion, so
successful results outside their mathematical representable range are checked
modulo the actual result width. The final operand facts also determine whether
division must fail: only a zero divisor or signed typemin divided by -1 raises
DivideError. Every other final division must succeed, including quotients which
wrap into an unsigned result type.
-/

/-- Mathematical membership in a native integer's representable range. -/
abbrev RoundedFits (t : IntTy) (z : Int) : Prop := t.min ≤ z ∧ z ≤ t.max

/-- The mathematical rounded integer, characterized independently of Julia's
integer division algorithm. The direction/tie rules are documented at
base/rounding.jl:48-110; `div` promises no intermediate rounding at
base/div.jl:5-13. A negative denominator is oriented positively only in this
mathematical specification. -/
def RoundedValue (a b : Int) (mode : Rounding) (q : Int) : Prop :=
  let n := if b < 0 then -a else a
  let d : Int := Int.ofNat b.natAbs
  let twiceDistance : Int := 2 * Int.ofNat (q * d - n).natAbs
  b ≠ 0 ∧
    match mode with
    | .toZero =>
        if n < 0 then (q - 1) * d < n ∧ n ≤ q * d
        else q * d ≤ n ∧ n < (q + 1) * d
    | .down => q * d ≤ n ∧ n < (q + 1) * d
    | .up => (q - 1) * d < n ∧ n ≤ q * d
    | .fromZero =>
        if n < 0 then q * d ≤ n ∧ n < (q + 1) * d
        else (q - 1) * d < n ∧ n ≤ q * d
    | .nearest =>
        twiceDistance ≤ d ∧ (twiceDistance = d → q % 2 = 0)
    | .nearestAway =>
        twiceDistance ≤ d ∧ (twiceDistance = d → n.natAbs ≤ (q * d).natAbs)
    | .nearestUp =>
        twiceDistance ≤ d ∧ (twiceDistance = d → n ≤ q * d)

/-- The exception class, with message text deliberately unspecified. -/
def RoundedInexact {t : IntTy} (run : Jl (JInt t)) : Prop :=
  ∃ message, run = .error (.inexactError message)

/-- The exception class promised by checked native arithmetic. -/
def RoundedOverflow {t : IntTy} (run : Jl (JInt t)) : Prop :=
  ∃ message, run = .error (.overflowError message)

/-- After the rational method's checked products, the remaining integer
operation rejects a zero divisor, returns every representable mathematical
rounded quotient, and preserves the rounded quotient modulo its native result
width on every successful return. Any final arithmetic failure is DivideError.
The specification covers unrepresentable quotients as well as fitting ones;
no hypothesis assumes that the model has succeeded. -/
def RoundedOutcome {t : IntTy} (run : Jl (JInt t))
    (a b : Int) (mode : Rounding) : Prop :=
  (b = 0 → run = .error .divideError) ∧
  (b ≠ 0 →
    (∀ q : Int, RoundedValue a b mode q → RoundedFits t q →
      ∃ out, run = .ok out ∧ out.val = q) ∧
    (∀ out, run = .ok out →
      ∃ q : Int, RoundedValue a b mode q ∧ out.val = wrapInt t q) ∧
    (∀ e, run = .error e → e = .divideError))

/-- The unique nonzero-divisor overflow of native signed integer division.
The two final operands are both signed and have been widened to the actual
signed result type. Its minimum divided by -1 is one above its maximum.
This is a mathematical boundary condition, not a call to any division model.
Julia source: base/int.jl:353-355,1085-1086;
src/runtime_intrinsics.c:1803 (pinned source citation in the existing intrinsic model). -/
def RoundedSignedQuotientOverflow (left right result : IntTy) (a b : Int) : Prop :=
  left.signed = true ∧ right.signed = true ∧ a = result.min ∧ b = -1

/-- Complete final native division outcome after the rational method's checked
products. The final operands are mathematically derived in the family contracts
below and must fit their actual input types. Zero divisor and the unique signed
overflow require DivideError for every rounding mode. Every other input requires
a successful result equal to the mathematical rounded quotient modulo the actual
result width; this includes unsigned results for negative mixed-sign quotients.

The condition uses no division-model call and does not repeat the source's
rounding algorithm. The expected quotient remains the independent inequality
and tie relation RoundedValue. Native signed/unsigned cases use unsigned
magnitude division and wrapping sign conversion, so their nonzero-divisor
quotients do not introduce a signed-overflow exception.
Julia source: base/int.jl:275-276,353-358,1085-1089;
base/div.jl:326-373,391-417,448-474. -/
def RoundedNativeFinalOutcome {result : IntTy} (left right : IntTy)
    (run : Jl (JInt result)) (a b : Int) (mode : Rounding) : Prop :=
  let signedOverflow := RoundedSignedQuotientOverflow left right result a b
  RoundedFits left a ∧ RoundedFits right b ∧
  ((b = 0 ∨ signedOverflow) → run = .error .divideError) ∧
  (b ≠ 0 → ¬signedOverflow →
    ∃ (q : Int) (out : JInt result),
      RoundedValue a b mode q ∧ run = .ok out ∧ out.val = wrapInt result q)

/-- Full outcome contract for the source at base/rational.jl:586-589.
The expected rounded value uses the original exact ratio x.num/(x.den*y),
not the reduced model arguments. Mathematical gcd values identify the source's
checked intermediate representability, error order and exact final operands.
The final conjunction requires signed typemin / -1 failure and success in all
remaining nonzero-divisor cases. -/
def RoundedRatIntegerOutcome {t s : IntTy} (x : Rat t) (y : JInt s)
    (r : Rounding)
    (run : Jl (JInt (JuliaLean.base.div.divMixedResultTy t (t.promote s)))) : Prop :=
  let g : Int := Int.ofNat (Nat.gcd x.num.val.natAbs y.val.natAbs)
  let reducedX := x.num.val.tdiv g
  let reducedY := y.val.tdiv g
  let p := t.promote s
  let converts := RoundedFits p x.den.val ∧ RoundedFits p reducedY
  let productFits := RoundedFits p (x.den.val * reducedY)
  (g = 0 → run = .error .divideError) ∧
  (g ≠ 0 →
    (¬ converts → RoundedInexact run) ∧
    (converts →
      (¬ productFits → RoundedOverflow run) ∧
      (productFits →
        RoundedOutcome run x.num.val (x.den.val * y.val) r ∧
        RoundedNativeFinalOutcome t p run reducedX (x.den.val * reducedY) r)))

/-- Full outcome contract for base/rational.jl:590-593, with the original
exact value (x*y.den)/y.num and native source-ordered checked-product failures.
Its exact final operands determine both signed quotient overflow and mandatory
successful wrapping in the remaining nonzero-divisor cases. -/
def RoundedIntegerRatOutcome {t s : IntTy} (x : JInt t) (y : Rat s)
    (r : Rounding)
    (run : Jl (JInt (JuliaLean.base.div.divMixedResultTy (t.promote s) s))) : Prop :=
  let g : Int := Int.ofNat (Nat.gcd x.val.natAbs y.num.val.natAbs)
  let reducedX := x.val.tdiv g
  let reducedY := y.num.val.tdiv g
  let p := t.promote s
  let converts := RoundedFits p reducedX ∧ RoundedFits p y.den.val
  let productFits := RoundedFits p (reducedX * y.den.val)
  (g = 0 → run = .error .divideError) ∧
  (g ≠ 0 →
    (¬ converts → RoundedInexact run) ∧
    (converts →
      (¬ productFits → RoundedOverflow run) ∧
      (productFits →
        RoundedOutcome run (x.val * y.den.val) y.num.val r ∧
        RoundedNativeFinalOutcome p s run (reducedX * y.den.val) reducedY r)))

/-- Full outcome contract for base/rational.jl:594-598. The expected quotient
is the original exact cross-product ratio. Both-zero gcd inputs, promotion
failures, checked numerator overflow, checked denominator overflow, and the
final integer division have distinct, ordered conclusions. The final division
uses two operands of the common checked-product type, so its nonzero-divisor
failure is exactly signed typemin / -1; all other final cases must succeed. -/
def RoundedRatRatOutcome {t s : IntTy} (x : Rat t) (y : Rat s)
    (r : Rounding) (run : Jl (JInt (t.promote s))) : Prop :=
  let gn : Int := Int.ofNat (Nat.gcd x.num.val.natAbs y.num.val.natAbs)
  let gd : Int := Int.ofNat (Nat.gcd x.den.val.natAbs y.den.val.natAbs)
  let xn := x.num.val.tdiv gn
  let yn := y.num.val.tdiv gn
  let xd := x.den.val.tdiv gd
  let yd := y.den.val.tdiv gd
  let p := t.promote s
  let numeratorConverts := RoundedFits p xn ∧ RoundedFits p yd
  let denominatorConverts := RoundedFits p xd ∧ RoundedFits p yn
  let numeratorFits := RoundedFits p (xn * yd)
  let denominatorFits := RoundedFits p (xd * yn)
  ((gn = 0 ∨ gd = 0) → run = .error .divideError) ∧
  (gn ≠ 0 → gd ≠ 0 →
    (¬ numeratorConverts → RoundedInexact run) ∧
    (numeratorConverts →
      (¬ numeratorFits → RoundedOverflow run) ∧
      (numeratorFits →
        (¬ denominatorConverts → RoundedInexact run) ∧
        (denominatorConverts →
          (¬ denominatorFits → RoundedOverflow run) ∧
          (denominatorFits →
            RoundedOutcome run (x.num.val * y.den.val) (x.den.val * y.num.val) r ∧
            RoundedNativeFinalOutcome p p run (xn * yd) (xd * yn) r)))))

/-- Every native Rational/Integer pair and every documented rounding mode,
including zero divisors, infinities, mixed signedness, and checked failures.
Sources: base/rational.jl:586-589, base/div.jl:5-13,
base/rounding.jl:48-110, doc/src/manual/complex-and-rational-numbers.md:177-248. -/
def RoundedRatIntegerCorrect : Prop :=
  ∀ (t s : IntTy) (x : Rat t) (y : JInt s) (r : Rounding),
    Normalized x → RoundedRatIntegerOutcome x y r (roundedRatInteger x y r)

/-- The corresponding complete native Integer/Rational contract.
Sources: base/rational.jl:590-593 and base/div.jl:5-13. -/
def RoundedIntegerRatCorrect : Prop :=
  ∀ (t s : IntTy) (x : JInt t) (y : Rat s) (r : Rounding),
    Normalized y → RoundedIntegerRatOutcome x y r (roundedIntegerRat x y r)

/-- Both rational operands range over all native component types and all
normalized finite and infinite values. Sources: base/rational.jl:594-598,
base/div.jl:5-13 and base/rational.jl:3-7 (checked overflow). -/
def RoundedRatRatCorrect : Prop :=
  ∀ (t s : IntTy) (x : Rat t) (y : Rat s) (r : Rounding),
    Normalized x → Normalized y →
      RoundedRatRatOutcome x y r (roundedRatRat x y r)

/-- The compatibility overload satisfies the independent mathematical
rounded-division and error contract, not an equality to the generic body.
Sources: base/rational.jl:602-603 and base/div.jl:5-13. -/
def RoundedSameRatCorrect : Prop :=
  ∀ (t : IntTy) (x y : Rat t) (r : Rounding),
    Normalized x → Normalized y →
      RoundedRatRatOutcome x y r (roundedSameRat x y r)

/-- All three generated native argument combinations satisfy the independent
toZero quotient/error contract. Sources: base/rational.jl:604-610 and
base/div.jl:5-13; generator method at base/rational.jl:606. -/
def DefaultDivCorrect : Prop :=
  (∀ (t s : IntTy) (x : Rat t) (y : JInt s), Normalized x →
    RoundedRatIntegerOutcome x y .toZero (defaultDivRatInteger x y)) ∧
  (∀ (t s : IntTy) (x : JInt t) (y : Rat s), Normalized y →
    RoundedIntegerRatOutcome x y .toZero (defaultDivIntegerRat x y)) ∧
  (∀ (t s : IntTy) (x : Rat t) (y : Rat s), Normalized x → Normalized y →
    RoundedRatRatOutcome x y .toZero (defaultDivRatRat x y))

/-- All three generated native argument combinations satisfy the independent
down quotient/error contract. Sources: base/rational.jl:604-610 and
base/div.jl:5-13; generator method at base/rational.jl:607. -/
def DefaultFldCorrect : Prop :=
  (∀ (t s : IntTy) (x : Rat t) (y : JInt s), Normalized x →
    RoundedRatIntegerOutcome x y .down (defaultFldRatInteger x y)) ∧
  (∀ (t s : IntTy) (x : JInt t) (y : Rat s), Normalized y →
    RoundedIntegerRatOutcome x y .down (defaultFldIntegerRat x y)) ∧
  (∀ (t s : IntTy) (x : Rat t) (y : Rat s), Normalized x → Normalized y →
    RoundedRatRatOutcome x y .down (defaultFldRatRat x y))

/-- All three generated native argument combinations satisfy the independent
up quotient/error contract. Sources: base/rational.jl:604-610 and
base/div.jl:5-13; generator method at base/rational.jl:608. -/
def DefaultCldCorrect : Prop :=
  (∀ (t s : IntTy) (x : Rat t) (y : JInt s), Normalized x →
    RoundedRatIntegerOutcome x y .up (defaultCldRatInteger x y)) ∧
  (∀ (t s : IntTy) (x : JInt t) (y : Rat s), Normalized y →
    RoundedIntegerRatOutcome x y .up (defaultCldIntegerRat x y)) ∧
  (∀ (t s : IntTy) (x : Rat t) (y : Rat s), Normalized x → Normalized y →
    RoundedRatRatOutcome x y .up (defaultCldRatRat x y))

end JuliaLean.Proofs.base.rational.Models1Group20

namespace JuliaLean.Derived.Topic10.Group2
open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.int

set_option maxRecDepth 4096 in
theorem g20MixedTruncConverted {t u : IntTy} (hu : u.signed = false)
    (x : JInt t) (y : JInt u) :
    (do let q ← JuliaLean.base.div.divBitIntegerMixedMode x y .ToZero
        JInt.convert t.name t q.val) = divideByUnsigned x (.ok y) := by
  cases t <;> cases u <;> try contradiction
  all_goals rfl

theorem g20MixedTruncUnsigned_spec {t u : IntTy} (hu : u.signed = false)
    (x : JInt t) (y : JInt u) :
    (y.val = 0 → JuliaLean.base.div.divBitIntegerMixedMode x y .ToZero = .error .divideError) ∧
    (y.val ≠ 0 → ∃ q,
      JuliaLean.base.div.divBitIntegerMixedMode x y .ToZero = .ok q ∧
      q.val = x.val.tdiv y.val ∧ t.min ≤ q.val ∧ q.val ≤ t.max) := by
  have hc := g20MixedTruncConverted hu x y
  have hd := divideByUnsigned_ok_spec hu x y
  constructor
  · intro hy
    have hconv := hc.trans (hd.1 hy)
    cases hraw : JuliaLean.base.div.divBitIntegerMixedMode x y .ToZero with
    | error e =>
        simpa only [hraw, Bind.bind, Except.bind, Except.error.injEq] using hconv
    | ok q =>
        simp only [hraw, Bind.bind, Except.bind] at hconv
        unfold JInt.convert at hconv
        split at hconv <;> simp only [Except.error.injEq, reduceCtorEq] at hconv
  · intro hy
    obtain ⟨q, hq, hqval⟩ := hd.2 hy
    have hconv := hc.trans hq
    cases hraw : JuliaLean.base.div.divBitIntegerMixedMode x y .ToZero with
    | error e =>
        simp only [hraw, Bind.bind, Except.bind] at hconv
        contradiction
    | ok z =>
        simp only [hraw, Bind.bind, Except.bind] at hconv
        obtain ⟨hfit, hz⟩ := (convert_eq_ok_iff z.val q).mp hconv
        exact ⟨z, rfl, hz.symm.trans hqval, hfit⟩

theorem g20DivgcdMixed_eq_dgBits {t s : IntTy} (x : JInt t) (y : JInt s) :
    divgcdMixed x y = dgBits x y := by
  unfold divgcdMixed
  dsimp only [JuliaLean.base.int.promoteSameSign]
  let gNat := Nat.gcd x.val.natAbs y.val.natAbs
  let g : Int := gNat
  let u := t.toUnsigned.promote s.toUnsigned
  have htu : t.toUnsigned.signed = false := toUnsigned_signed t
  have hsu : s.toUnsigned.signed = false := toUnsigned_signed s
  have hu : u.signed = false := promote_unsigned htu hsu
  generalize hax_eq : JuliaLean.base.int.widenTo u (JuliaLean.base.float.uabs x) = ax
  generalize hby_eq : JuliaLean.base.int.widenTo u (JuliaLean.base.float.uabs y) = by_
  have hax_val : ax.val = (x.val.natAbs : Int) := by
    rw [← hax_eq, widenTo_val, widen_promote_left (htu.trans hsu.symm), uabs_val]
  have hby_val : by_.val = (y.val.natAbs : Int) := by
    rw [← hby_eq, widenTo_val, widen_promote_right (htu.trans hsu.symm), uabs_val]
  have hax_abs : ax.val.natAbs = x.val.natAbs := by omega
  have hby_abs : by_.val.natAbs = y.val.natAbs := by omega
  have hgcd_eq : Nat.gcd ax.val.natAbs by_.val.natAbs = gNat := by
    rw [hax_abs, hby_abs]
  have hg_fit : u.min ≤ g ∧ g ≤ u.max := by
    refine ⟨Int.le_trans (min_le_zero u) (Int.natCast_nonneg _), ?_⟩
    by_cases hx0 : x.val.natAbs = 0
    · have hg_eq : gNat = y.val.natAbs := by dsimp [gNat]; rw [hx0, Nat.gcd_zero_left]
      have hy_prop := by_.property.2
      dsimp [g]
      omega
    · have hdvd : gNat ≤ x.val.natAbs := Nat.gcd_le_left y.val.natAbs (Nat.pos_of_ne_zero hx0)
      have hx_prop := ax.property.2
      dsimp [g]
      omega
  obtain ⟨gJ, hgJ_ok, hgJ_val⟩ :=
    (gcd_BitInteger_exact ax by_).1 (by rw [hgcd_eq]; exact hg_fit)
  rw [hgcd_eq] at hgJ_val
  have hdiv_x := g20MixedTruncUnsigned_spec hu x gJ
  have hdiv_y := g20MixedTruncUnsigned_spec hu y gJ
  rw [hgJ_ok]
  dsimp only [Bind.bind, Except.bind]
  by_cases hg0 : g = 0
  · have hgJ0 : gJ.val = 0 := hgJ_val.trans hg0
    rw [hdiv_x.1 hgJ0, (dgBits_spec x y).1 hg0]
  · have hgJ_nz : gJ.val ≠ 0 := by rw [hgJ_val]; exact hg0
    obtain ⟨qx, hqx_ok, hqx_val, _⟩ := hdiv_x.2 hgJ_nz
    obtain ⟨qy, hqy_ok, hqy_val, _⟩ := hdiv_y.2 hgJ_nz
    rw [hgJ_val] at hqx_val hqy_val
    obtain ⟨a, b, hab, ha, hb, _⟩ := (dgBits_spec x y).2 hg0
    have hcx : JuliaLean.base.int.convert t qx = .ok a := by
      unfold JuliaLean.base.int.convert
      rw [hqx_val, ← ha]
      exact convert_of_fits a.property
    have hcy : JuliaLean.base.int.convert s qy = .ok b := by
      unfold JuliaLean.base.int.convert
      rw [hqy_val, ← hb]
      exact convert_of_fits b.property
    rw [hqx_ok, hqy_ok]
    dsimp only [Bind.bind, Except.bind]
    rw [hcx, hcy, hab]
    rfl



end JuliaLean.Derived.Topic10.Group2

namespace JuliaLean.Derived.Topic10.Group2

open JuliaLean JuliaLean.base.rational
open JuliaLean.Proofs.base.rational
open JuliaLean.Proofs.base.rational.Models1Group20

theorem g2RoundedFloorUnique (n d p q : Int) (hd : 0 < d)
    (hp : p * d ≤ n ∧ n < (p + 1) * d)
    (hq : q * d ≤ n ∧ n < (q + 1) * d) : p = q := by
  by_cases hlt : p < q
  · have hm := Int.mul_le_mul_of_nonneg_right (show p + 1 ≤ q by omega) (show 0 ≤ d by omega)
    omega
  · by_cases hgt : q < p
    · have hm := Int.mul_le_mul_of_nonneg_right (show q + 1 ≤ p by omega) (show 0 ≤ d by omega)
      omega
    · omega

theorem g2RoundedCeilUnique (n d p q : Int) (hd : 0 < d)
    (hp : (p - 1) * d < n ∧ n ≤ p * d)
    (hq : (q - 1) * d < n ∧ n ≤ q * d) : p = q := by
  by_cases hlt : p < q
  · have hm := Int.mul_le_mul_of_nonneg_right (show p ≤ q - 1 by omega) (show 0 ≤ d by omega)
    omega
  · by_cases hgt : q < p
    · have hm := Int.mul_le_mul_of_nonneg_right (show q ≤ p - 1 by omega) (show 0 ≤ d by omega)
      omega
    · omega

theorem g2RoundedAbsBounds (x : Int) :
    -Int.ofNat x.natAbs ≤ x ∧ x ≤ Int.ofNat x.natAbs := by
  by_cases hx : 0 ≤ x
  · have ha := Int.natAbs_of_nonneg hx
    change Int.ofNat x.natAbs = x at ha
    omega
  · have ha := Int.ofNat_natAbs_of_nonpos (show x ≤ 0 by omega)
    change Int.ofNat x.natAbs = -x at ha
    omega

theorem g2RoundedNearestAdjacent (n d p q : Int) (hd : 0 < d)
    (hp : 2 * Int.ofNat (p * d - n).natAbs ≤ d)
    (hq : 2 * Int.ofNat (q * d - n).natAbs ≤ d) (hlt : p < q) :
    q = p + 1 ∧
      2 * Int.ofNat (p * d - n).natAbs = d ∧
      2 * Int.ofNat (q * d - n).natAbs = d ∧
      2 * (p * d) + d = 2 * n := by
  have hpabs := g2RoundedAbsBounds (p * d - n)
  have hqabs := g2RoundedAbsBounds (q * d - n)
  have hm := Int.mul_le_mul_of_nonneg_right (show p + 1 ≤ q by omega) (show 0 ≤ d by omega)
  simp only [Int.add_mul, Int.one_mul] at hm
  have heq : q * d = (p + 1) * d := by
    rw [Int.add_mul, Int.one_mul]
    omega
  have hdp : 2 * Int.ofNat (p * d - n).natAbs = d := by omega
  have hdq : 2 * Int.ofNat (q * d - n).natAbs = d := by omega
  have hmid : 2 * (p * d) + d = 2 * n := by omega
  have hqp := Int.eq_of_mul_eq_mul_right (show d ≠ 0 by omega) heq
  exact ⟨hqp, hdp, hdq, hmid⟩


theorem g2RoundedNearestEvenUnique (n d p q : Int) (hd : 0 < d)
    (hp : 2 * Int.ofNat (p * d - n).natAbs ≤ d ∧
      (2 * Int.ofNat (p * d - n).natAbs = d → p % 2 = 0))
    (hq : 2 * Int.ofNat (q * d - n).natAbs ≤ d ∧
      (2 * Int.ofNat (q * d - n).natAbs = d → q % 2 = 0)) : p = q := by
  by_cases hpq : p < q
  · obtain ⟨hqp, hdp, hdq, _⟩ := g2RoundedNearestAdjacent n d p q hd hp.1 hq.1 hpq
    have hpe := hp.2 hdp
    have hqe := hq.2 hdq
    omega
  · by_cases hqp : q < p
    · obtain ⟨hpq', hdq, hdp, _⟩ := g2RoundedNearestAdjacent n d q p hd hq.1 hp.1 hqp
      have hpe := hp.2 hdp
      have hqe := hq.2 hdq
      omega
    · omega

theorem g2RoundedNearestUpImpossible (n d p q : Int) (hd : 0 < d)
    (hp : 2 * Int.ofNat (p * d - n).natAbs ≤ d ∧
      (2 * Int.ofNat (p * d - n).natAbs = d → n ≤ p * d))
    (hq : 2 * Int.ofNat (q * d - n).natAbs ≤ d) (hlt : p < q) : False := by
  obtain ⟨_, hdp, _, hmid⟩ := g2RoundedNearestAdjacent n d p q hd hp.1 hq hlt
  have hchoice := hp.2 hdp
  omega

theorem g2RoundedNearestUpUnique (n d p q : Int) (hd : 0 < d)
    (hp : 2 * Int.ofNat (p * d - n).natAbs ≤ d ∧
      (2 * Int.ofNat (p * d - n).natAbs = d → n ≤ p * d))
    (hq : 2 * Int.ofNat (q * d - n).natAbs ≤ d ∧
      (2 * Int.ofNat (q * d - n).natAbs = d → n ≤ q * d)) : p = q := by
  by_cases hpq : p < q
  · exact False.elim (g2RoundedNearestUpImpossible n d p q hd hp hq.1 hpq)
  · by_cases hqp : q < p
    · exact False.elim (g2RoundedNearestUpImpossible n d q p hd hq hp.1 hqp)
    · omega

theorem g2RoundedNearestAwayImpossible (n d p q : Int) (hd : 0 < d)
    (hp : 2 * Int.ofNat (p * d - n).natAbs ≤ d ∧
      (2 * Int.ofNat (p * d - n).natAbs = d → n.natAbs ≤ (p * d).natAbs))
    (hq : 2 * Int.ofNat (q * d - n).natAbs ≤ d ∧
      (2 * Int.ofNat (q * d - n).natAbs = d → n.natAbs ≤ (q * d).natAbs))
    (hlt : p < q) : False := by
  obtain ⟨hqp, hdp, hdq, hmid⟩ := g2RoundedNearestAdjacent n d p q hd hp.1 hq.1 hlt
  have hgap : q * d = p * d + d := by rw [hqp, Int.add_mul, Int.one_mul]
  by_cases hn : 0 ≤ n
  · have hpnonneg : 0 ≤ p * d := by
      by_cases hp0 : 0 ≤ p
      · exact Int.mul_nonneg hp0 (by omega)
      · have hm := Int.mul_le_mul_of_nonneg_right (show p ≤ -1 by omega) (show 0 ≤ d by omega)
        simp only [Int.neg_mul, Int.one_mul] at hm
        omega
    have hchoice : Int.ofNat n.natAbs ≤ Int.ofNat (p * d).natAbs := Int.ofNat_le.mpr (hp.2 hdp)
    have hnabs := Int.natAbs_of_nonneg hn
    have hpabs := Int.natAbs_of_nonneg hpnonneg
    change Int.ofNat n.natAbs = n at hnabs
    change Int.ofNat (p * d).natAbs = p * d at hpabs
    omega
  · have hqnonpos : q * d ≤ 0 := by
      by_cases hq0 : q ≤ 0
      · exact Int.mul_nonpos_of_nonpos_of_nonneg hq0 (by omega)
      · have hm := Int.mul_le_mul_of_nonneg_right (show 1 ≤ q by omega) (show 0 ≤ d by omega)
        simp only [Int.one_mul] at hm
        omega
    have hchoice : Int.ofNat n.natAbs ≤ Int.ofNat (q * d).natAbs := Int.ofNat_le.mpr (hq.2 hdq)
    have hnabs := Int.ofNat_natAbs_of_nonpos (show n ≤ 0 by omega)
    have hqabs := Int.ofNat_natAbs_of_nonpos hqnonpos
    change Int.ofNat n.natAbs = -n at hnabs
    change Int.ofNat (q * d).natAbs = -(q * d) at hqabs
    omega

theorem g2RoundedNearestAwayUnique (n d p q : Int) (hd : 0 < d)
    (hp : 2 * Int.ofNat (p * d - n).natAbs ≤ d ∧
      (2 * Int.ofNat (p * d - n).natAbs = d → n.natAbs ≤ (p * d).natAbs))
    (hq : 2 * Int.ofNat (q * d - n).natAbs ≤ d ∧
      (2 * Int.ofNat (q * d - n).natAbs = d → n.natAbs ≤ (q * d).natAbs)) : p = q := by
  by_cases hpq : p < q
  · exact False.elim (g2RoundedNearestAwayImpossible n d p q hd hp hq hpq)
  · by_cases hqp : q < p
    · exact False.elim (g2RoundedNearestAwayImpossible n d q p hd hq hp hqp)
    · omega

theorem g2RoundedValueUniquePos (n d p q : Int) (mode : Rounding) (hd : 0 < d)
    (hp : RoundedValue n d mode p) (hq : RoundedValue n d mode q) : p = q := by
  have hdn : ¬ d < 0 := by omega
  have hdabs : Int.ofNat d.natAbs = d := Int.natAbs_of_nonneg (by omega)
  unfold RoundedValue at hp hq
  simp only [ite_eq_right hdn, hdabs] at hp hq
  cases mode with
  | toZero =>
      by_cases hn : n < 0
      · simp only [ite_eq_left hn] at hp hq
        exact g2RoundedCeilUnique n d p q hd hp.2 hq.2
      · simp only [ite_eq_right hn] at hp hq
        exact g2RoundedFloorUnique n d p q hd hp.2 hq.2
  | down => exact g2RoundedFloorUnique n d p q hd hp.2 hq.2
  | up => exact g2RoundedCeilUnique n d p q hd hp.2 hq.2
  | fromZero =>
      by_cases hn : n < 0
      · simp only [ite_eq_left hn] at hp hq
        exact g2RoundedFloorUnique n d p q hd hp.2 hq.2
      · simp only [ite_eq_right hn] at hp hq
        exact g2RoundedCeilUnique n d p q hd hp.2 hq.2
  | nearest => exact g2RoundedNearestEvenUnique n d p q hd hp.2 hq.2
  | nearestAway => exact g2RoundedNearestAwayUnique n d p q hd hp.2 hq.2
  | nearestUp => exact g2RoundedNearestUpUnique n d p q hd hp.2 hq.2


theorem g2RoundedFloorBounds (n d : Int) (hd : 0 < d) :
    n.fdiv d * d ≤ n ∧ n < (n.fdiv d + 1) * d := by
  rw [Int.fdiv_eq_ediv_of_nonneg n (show 0 ≤ d by omega)]
  exact ⟨Int.ediv_mul_le n (by omega), Int.lt_ediv_add_one_mul_self n hd⟩

theorem g2RoundedCeilBounds (n d : Int) (hd : 0 < d) :
    (-((-n).fdiv d) - 1) * d < n ∧ n ≤ -((-n).fdiv d) * d := by
  have hf := g2RoundedFloorBounds (-n) d hd
  simp only [Int.add_mul, Int.one_mul] at hf
  simp only [Int.sub_mul, Int.neg_mul, Int.one_mul]
  omega

theorem g2RoundedPositiveSign (n d : Int) (hd : 0 < d) :
    ((n < 0) ≠ (d < 0)) ↔ n < 0 := by
  constructor
  · intro h
    by_cases hn : n < 0
    · exact hn
    · have heq : (n < 0) = (d < 0) := propext
        ⟨fun h => False.elim (hn h), fun h => False.elim (by omega)⟩
      exact False.elim (h heq)
  · intro hn heq
    have hdneg : d < 0 := Eq.mp heq hn
    omega

theorem g2RoundedCandidateFacts (n d : Int) (hd : 0 < d) :
    let q := n.tdiv d
    let r := n.tmod d
    let away := q + (if n < 0 then -1 else 1)
    Int.ofNat (q * d - n).natAbs = Int.ofNat r.natAbs ∧
    Int.ofNat (away * d - n).natAbs = d - Int.ofNat r.natAbs ∧
    n.natAbs ≤ (away * d).natAbs ∧
    (n < 0 → n ≤ q * d) ∧ (¬ n < 0 → n ≤ away * d) := by
  intro q r away
  have hqr : q * d + r = n := Int.tdiv_mul_add_tmod n d
  have hdiff : q * d - n = -r := by omega
  have hdist : Int.ofNat (q * d - n).natAbs = Int.ofNat r.natAbs := by
    rw [hdiff, Int.natAbs_neg]
  by_cases hn : n < 0
  · have hrn : r ≤ 0 := by
      have hr := Int.tmod_nonneg d (show 0 ≤ -n by omega)
      rw [Int.neg_tmod] at hr
      change 0 ≤ -r at hr
      omega
    have hrl : -d < r := Int.lt_tmod_of_pos n hd
    have har : Int.ofNat r.natAbs = -r := Int.ofNat_natAbs_of_nonpos hrn
    have haprod : away * d = q * d - d := by
      dsimp only [away]
      rw [ite_eq_left hn, Int.add_mul, Int.neg_mul, Int.one_mul]
      omega
    have haprodneg : away * d ≤ 0 := by omega
    have han : Int.ofNat n.natAbs = -n := Int.ofNat_natAbs_of_nonpos (by omega)
    have haa : Int.ofNat (away * d).natAbs = -(away * d) :=
      Int.ofNat_natAbs_of_nonpos haprodneg
    have hadist : Int.ofNat (away * d - n).natAbs = -(away * d - n) :=
      Int.ofNat_natAbs_of_nonpos (by omega)
    refine ⟨hdist, by omega, ?_, ?_, ?_⟩
    · apply Int.ofNat_le.mp
      change Int.ofNat n.natAbs ≤ Int.ofNat (away * d).natAbs
      omega
    · intro _
      omega
    · intro hnonneg
      exact False.elim (hnonneg hn)
  · have hrn : 0 ≤ r := Int.tmod_nonneg d (by omega)
    have hrl : r < d := Int.tmod_lt_of_pos n hd
    have har : Int.ofNat r.natAbs = r := Int.natAbs_of_nonneg hrn
    have haprod : away * d = q * d + d := by
      dsimp only [away]
      rw [ite_eq_right hn, Int.add_mul, Int.one_mul]
    have haprodpos : 0 ≤ away * d := by omega
    have han : Int.ofNat n.natAbs = n := Int.natAbs_of_nonneg (by omega)
    have haa : Int.ofNat (away * d).natAbs = away * d :=
      Int.natAbs_of_nonneg haprodpos
    have hadist : Int.ofNat (away * d - n).natAbs = away * d - n :=
      Int.natAbs_of_nonneg (by omega)
    refine ⟨hdist, by omega, ?_, ?_, ?_⟩
    · apply Int.ofNat_le.mp
      change Int.ofNat n.natAbs ≤ Int.ofNat (away * d).natAbs
      omega
    · intro hneg
      exact False.elim (hn hneg)
    · intro _
      omega

theorem g2RoundedNearestSelect (n d q away tie : Int) (r b : Nat)
    (hb : Int.ofNat b = d)
    (hq : Int.ofNat (q * d - n).natAbs = Int.ofNat r)
    (ha : Int.ofNat (away * d - n).natAbs = d - Int.ofNat r)
    (P : Int → Prop)
    (htie : 2 * r = b →
      2 * Int.ofNat (tie * d - n).natAbs ≤ d ∧
        (2 * Int.ofNat (tie * d - n).natAbs = d → P tie)) :
    let out := if 2 * r < b then q else if 2 * r > b then away else tie
    2 * Int.ofNat (out * d - n).natAbs ≤ d ∧
      (2 * Int.ofNat (out * d - n).natAbs = d → P out) := by
  dsimp only
  simp only [Int.ofNat_eq_natCast] at hb hq ha htie ⊢
  by_cases hlt : 2 * r < b
  · rw [ite_eq_left hlt, hq]
    exact ⟨by omega, fun heq => False.elim (by omega)⟩
  · rw [ite_eq_right hlt]
    by_cases hgt : 2 * r > b
    · rw [ite_eq_left hgt, ha]
      exact ⟨by omega, fun heq => False.elim (by omega)⟩
    · rw [ite_eq_right hgt]
      exact htie (by omega)

theorem g2RoundedValueExistsPos (n d : Int) (mode : Rounding) (hd : 0 < d) :
    RoundedValue n d mode (ComparisonAndRoundingLemmas.rounded n d mode) := by
  let q := n.tdiv d
  let r := n.tmod d
  let away := q + (if n < 0 then -1 else 1)
  have hqr : q * d + r = n := Int.tdiv_mul_add_tmod n d
  have hrl : -d < r := Int.lt_tmod_of_pos n hd
  have hru : r < d := Int.tmod_lt_of_pos n hd
  have hrpos : 0 ≤ n → 0 ≤ r := fun hn => Int.tmod_nonneg d hn
  have hrneg : n < 0 → r ≤ 0 := by
    intro hn
    have hr := Int.tmod_nonneg d (show 0 ≤ -n by omega)
    rw [Int.neg_tmod] at hr
    change 0 ≤ -r at hr
    omega
  have hf := g2RoundedCandidateFacts n d hd
  change Int.ofNat (q * d - n).natAbs = Int.ofNat r.natAbs ∧
    Int.ofNat (away * d - n).natAbs = d - Int.ofNat r.natAbs ∧
    n.natAbs ≤ (away * d).natAbs ∧
    (n < 0 → n ≤ q * d) ∧ (¬ n < 0 → n ≤ away * d) at hf
  have hdne : d ≠ 0 := by omega
  have hdn : ¬ d < 0 := by omega
  have hdabs : Int.ofNat d.natAbs = d := Int.natAbs_of_nonneg (by omega)
  have hstep := g2RoundedPositiveSign n d hd
  unfold RoundedValue
  simp only [ite_eq_right hdn, hdabs]
  refine ⟨hdne, ?_⟩
  simp only [Int.ofNat_eq_natCast] at hf hdabs ⊢
  cases mode with
  | down => exact g2RoundedFloorBounds n d hd
  | up => exact g2RoundedCeilBounds n d hd
  | toZero =>
      change if n < 0 then (q - 1) * d < n ∧ n ≤ q * d
        else q * d ≤ n ∧ n < (q + 1) * d
      by_cases hn : n < 0
      · rw [ite_eq_left hn]
        have hr := hrneg hn
        simp only [Int.sub_mul, Int.one_mul]
        omega
      · rw [ite_eq_right hn]
        have hr := hrpos (by omega)
        simp only [Int.add_mul, Int.one_mul]
        omega
  | fromZero =>
      simp only [ComparisonAndRoundingLemmas.rounded, hstep]
      change if n < 0 then
          (if r = 0 then q else away) * d ≤ n ∧ n < ((if r = 0 then q else away) + 1) * d
        else ((if r = 0 then q else away) - 1) * d < n ∧ n ≤ (if r = 0 then q else away) * d
      by_cases hn : n < 0
      · rw [ite_eq_left hn]
        have hr := hrneg hn
        by_cases hz : r = 0
        · rw [ite_eq_left hz]
          simp only [Int.add_mul, Int.one_mul]
          omega
        · rw [ite_eq_right hz]
          have ha : away = q - 1 := by dsimp only [away]; rw [ite_eq_left hn]; omega
          rw [ha]
          simp only [Int.sub_mul, Int.add_mul, Int.one_mul]
          omega
      · rw [ite_eq_right hn]
        have hr := hrpos (by omega)
        by_cases hz : r = 0
        · rw [ite_eq_left hz]
          simp only [Int.sub_mul, Int.one_mul]
          omega
        · rw [ite_eq_right hz]
          have ha : away = q + 1 := by dsimp only [away]; rw [ite_eq_right hn]
          rw [ha]
          simp only [Int.sub_mul, Int.add_mul, Int.one_mul]
          omega
  | nearest =>
      simp only [ComparisonAndRoundingLemmas.rounded, hstep, reduceCtorEq, ite_false]
      change let out := if 2 * r.natAbs < d.natAbs then q
        else if 2 * r.natAbs > d.natAbs then away else if q % 2 = 0 then q else away
        ; 2 * Int.ofNat (out * d - n).natAbs ≤ d ∧
          (2 * Int.ofNat (out * d - n).natAbs = d → out % 2 = 0)
      apply g2RoundedNearestSelect n d q away (if q % 2 = 0 then q else away)
        r.natAbs d.natAbs hdabs hf.1 hf.2.1 (fun out => out % 2 = 0)
      intro ht
      by_cases heven : q % 2 = 0
      · simp only [ite_eq_left heven, Int.ofNat_eq_natCast, hf.1]
        exact ⟨by omega, fun _ => heven⟩
      · simp only [ite_eq_right heven, Int.ofNat_eq_natCast, hf.2.1]
        refine ⟨by omega, fun _ => ?_⟩
        dsimp only [away]
        by_cases hn : n < 0
        · rw [ite_eq_left hn]
          omega
        · rw [ite_eq_right hn]
          omega
  | nearestAway =>
      simp only [ComparisonAndRoundingLemmas.rounded, hstep, ite_true]
      change let out := if 2 * r.natAbs < d.natAbs then q
        else if 2 * r.natAbs > d.natAbs then away else away
        ; 2 * Int.ofNat (out * d - n).natAbs ≤ d ∧
          (2 * Int.ofNat (out * d - n).natAbs = d → n.natAbs ≤ (out * d).natAbs)
      apply g2RoundedNearestSelect n d q away away
        r.natAbs d.natAbs hdabs hf.1 hf.2.1 (fun out => n.natAbs ≤ (out * d).natAbs)
      intro ht
      simp only [Int.ofNat_eq_natCast, hf.2.1]
      exact ⟨by omega, fun _ => hf.2.2.1⟩
  | nearestUp =>
      simp only [ComparisonAndRoundingLemmas.rounded, hstep, reduceCtorEq, ite_false, ite_true]
      change let out := if 2 * r.natAbs < d.natAbs then q
        else if 2 * r.natAbs > d.natAbs then away
        else if (if n < 0 then (-1 : Int) else 1) < 0 then q else away
        ; 2 * Int.ofNat (out * d - n).natAbs ≤ d ∧
          (2 * Int.ofNat (out * d - n).natAbs = d → n ≤ out * d)
      apply g2RoundedNearestSelect n d q away
        (if (if n < 0 then (-1 : Int) else 1) < 0 then q else away)
        r.natAbs d.natAbs hdabs hf.1 hf.2.1 (fun out => n ≤ out * d)
      intro ht
      by_cases hn : n < 0
      · rw [ite_eq_left hn]
        change 2 * Int.ofNat (q * d - n).natAbs ≤ d ∧
          (2 * Int.ofNat (q * d - n).natAbs = d → n ≤ q * d)
        simp only [Int.ofNat_eq_natCast, hf.1]
        exact ⟨by omega, fun _ => hf.2.2.2.1 hn⟩
      · rw [ite_eq_right hn]
        change 2 * Int.ofNat (away * d - n).natAbs ≤ d ∧
          (2 * Int.ofNat (away * d - n).natAbs = d → n ≤ away * d)
        simp only [Int.ofNat_eq_natCast, hf.2.1]
        exact ⟨by omega, fun _ => hf.2.2.2.2 hn⟩


theorem g2RoundedValueNegDenominator (a b q : Int) (mode : Rounding) (hb : b < 0) :
    RoundedValue a b mode q ↔ RoundedValue (-a) (-b) mode q := by
  have hnb : ¬ -b < 0 := by omega
  unfold RoundedValue
  simp only [ite_eq_left hb, ite_eq_right hnb, Int.natAbs_neg]
  constructor
  · intro h
    exact ⟨by omega, h.2⟩
  · intro h
    exact ⟨by omega, h.2⟩

theorem g2RoundedFormulaNegBoth (a b : Int) (mode : Rounding) (hb : b ≠ 0) :
    ComparisonAndRoundingLemmas.rounded (-a) (-b) mode =
      ComparisonAndRoundingLemmas.rounded a b mode := by
  by_cases ha : a = 0
  · have habs : 0 < b.natAbs := Int.natAbs_pos.mpr hb
    cases mode <;> simp only [ComparisonAndRoundingLemmas.rounded, ha,
      Int.neg_zero, Int.zero_tdiv, Int.zero_tmod, Int.zero_fdiv,
      Int.natAbs_zero, Int.natAbs_neg, Nat.mul_zero, habs, ite_true]
  · have hna : (-a < 0) ↔ ¬ a < 0 := by omega
    have hnb : (-b < 0) ↔ ¬ b < 0 := by omega
    have hs : ((-a < 0) ≠ (-b < 0)) ↔ ((a < 0) ≠ (b < 0)) := by
      simp only [ne_eq, eq_iff_iff, hna, hnb, Decidable.not_iff_not]
    have hq : (-a).tdiv (-b) = a.tdiv b := Int.neg_tdiv_neg a b
    have hr : (-a).tmod (-b) = -(a.tmod b) := by
      rw [Int.tmod_neg, Int.neg_tmod]
    have hf : (-a).fdiv (-b) = a.fdiv b := Int.neg_fdiv_neg a b
    have hc : (-(-a)).fdiv (-b) = (-a).fdiv b := Int.neg_fdiv_neg (-a) b
    cases mode <;> simp only [ComparisonAndRoundingLemmas.rounded, hq, hr,
      Int.natAbs_neg, hf, hc, hs, Int.neg_eq_zero]

theorem g2RoundedValue_unique (a b p q : Int) (mode : Rounding)
    (hp : RoundedValue a b mode p) (hq : RoundedValue a b mode q) : p = q := by
  have hb : b ≠ 0 := hp.1
  by_cases hbn : b < 0
  · exact g2RoundedValueUniquePos (-a) (-b) p q mode (by omega)
      ((g2RoundedValueNegDenominator a b p mode hbn).mp hp)
      ((g2RoundedValueNegDenominator a b q mode hbn).mp hq)
  · exact g2RoundedValueUniquePos a b p q mode (by omega) hp hq

theorem g2RoundedValue_exists (a b : Int) (mode : Rounding) (hb : b ≠ 0) :
    RoundedValue a b mode (ComparisonAndRoundingLemmas.rounded a b mode) := by
  by_cases hbn : b < 0
  · have hp := g2RoundedValueExistsPos (-a) (-b) mode (by omega)
    rw [g2RoundedFormulaNegBoth a b mode hb] at hp
    exact (g2RoundedValueNegDenominator a b
      (ComparisonAndRoundingLemmas.rounded a b mode) mode hbn).mpr hp
  · exact g2RoundedValueExistsPos a b mode (by omega)

theorem g2RoundedValue_iff (a b q : Int) (mode : Rounding) (hb : b ≠ 0) :
    RoundedValue a b mode q ↔ q = ComparisonAndRoundingLemmas.rounded a b mode := by
  constructor
  · intro hq
    exact g2RoundedValue_unique a b q (ComparisonAndRoundingLemmas.rounded a b mode)
      mode hq (g2RoundedValue_exists a b mode hb)
  · intro hq
    rw [hq]
    exact g2RoundedValue_exists a b mode hb


end JuliaLean.Derived.Topic10.Group2

namespace JuliaLean.Derived.Topic10.Group2
open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational
open JuliaLean.Proofs.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.ComparisonAndRoundingLemmas

theorem g2IntScaledLT {c : Int} (hc : 0 < c) (a b : Int) :
    a * c < b * c ↔ a < b := by
  constructor
  · intro h
    exact Int.lt_of_mul_lt_mul_right h (Int.le_of_lt hc)
  · intro h
    exact Int.mul_lt_mul_of_pos_right h hc

theorem g2IntScaledNeg {c : Int} (hc : 0 < c) (a : Int) :
    a * c < 0 ↔ a < 0 := by
  simpa only [Int.zero_mul] using g2IntScaledLT hc a 0

theorem g2IntScaledLE {c : Int} (hc : 0 < c) (a b : Int) :
    a * c ≤ b * c ↔ a ≤ b := by
  constructor
  · intro h
    exact Int.le_of_mul_le_mul_right h hc
  · intro h
    exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hc)

theorem g2IntScaledEq {c : Int} (hc : 0 < c) (a b : Int) :
    a * c = b * c ↔ a = b := by
  constructor
  · intro h
    have hab := (g2IntScaledLE hc a b).mp (Int.le_of_eq h)
    have hba := (g2IntScaledLE hc b a).mp (Int.le_of_eq h.symm)
    omega
  · intro h
    rw [h]

def g2RoundingCondition (n d : Int) (mode : Rounding) (q : Int) : Prop :=
  let twiceDistance : Int := 2 * Int.ofNat (q * d - n).natAbs
  match mode with
  | .toZero =>
      if n < 0 then (q - 1) * d < n ∧ n ≤ q * d
      else q * d ≤ n ∧ n < (q + 1) * d
  | .down => q * d ≤ n ∧ n < (q + 1) * d
  | .up => (q - 1) * d < n ∧ n ≤ q * d
  | .fromZero =>
      if n < 0 then q * d ≤ n ∧ n < (q + 1) * d
      else (q - 1) * d < n ∧ n ≤ q * d
  | .nearest =>
      twiceDistance ≤ d ∧ (twiceDistance = d → q % 2 = 0)
  | .nearestAway =>
      twiceDistance ≤ d ∧ (twiceDistance = d → n.natAbs ≤ (q * d).natAbs)
  | .nearestUp =>
      twiceDistance ≤ d ∧ (twiceDistance = d → n ≤ q * d)

theorem g2RoundingCondition_scale (n d c q : Int) (mode : Rounding) (hc : 0 < c) :
    g2RoundingCondition (n*c) (d*c) mode q ↔ g2RoundingCondition n d mode q := by
  have hcabs : 0 < c.natAbs := Int.natAbs_pos.mpr (by omega)
  have hprod (k : Int) : k * (d*c) = (k*d)*c := (Int.mul_assoc k d c).symm
  have hdist : 2 * Int.ofNat (q*d*c - n*c).natAbs =
      (2 * Int.ofNat (q*d - n).natAbs) * c := by
    rw [← Int.sub_mul, Int.natAbs_mul]
    change 2 * (Int.ofNat (q*d - n).natAbs * Int.ofNat c.natAbs) = _
    rw [show Int.ofNat c.natAbs = c from Int.natAbs_of_nonneg (Int.le_of_lt hc),
      Int.mul_assoc]
  cases mode <;>
    simp only [g2RoundingCondition, hdist, hprod, g2IntScaledNeg hc,
      g2IntScaledLT hc, g2IntScaledLE hc, g2IntScaledEq hc,
      Int.natAbs_mul, Nat.mul_le_mul_right_iff hcabs]

theorem g2RoundedValue_scale (a b c q : Int) (mode : Rounding) (hc : 0 < c) :
    RoundedValue (a*c) (b*c) mode q ↔ RoundedValue a b mode q := by
  have hd : Int.ofNat (b*c).natAbs = (Int.ofNat b.natAbs) * c := by
    rw [Int.natAbs_mul]
    change Int.ofNat b.natAbs * Int.ofNat c.natAbs = _
    rw [show Int.ofNat c.natAbs = c from Int.natAbs_of_nonneg (Int.le_of_lt hc)]
  have hn : (if b*c < 0 then -(a*c) else a*c) =
      (if b < 0 then -a else a)*c := by
    by_cases h : b < 0 <;>
      simp only [g2IntScaledNeg hc, h, ite_true, ite_false, Int.neg_mul]
  have hz : b*c ≠ 0 ↔ b ≠ 0 := by
    constructor
    · intro h hzero
      apply h
      rw [hzero, Int.zero_mul]
    · intro h hzero
      apply h
      exact (g2IntScaledEq hc b 0).mp (by simpa only [Int.zero_mul] using hzero)
  change ((b*c ≠ 0) ∧
    g2RoundingCondition (if b*c < 0 then -(a*c) else a*c)
      (Int.ofNat (b*c).natAbs) mode q) ↔
      (b ≠ 0 ∧ g2RoundingCondition (if b < 0 then -a else a)
        (Int.ofNat b.natAbs) mode q)
  rw [hz, hn, hd, g2RoundingCondition_scale _ _ _ _ _ hc]

theorem g2RoundedOutcomeScale {t : IntTy} (run : Jl (JInt t))
    (a b c : Int) (hc : 0 < c) (mode : Rounding)
    (h : RoundedOutcome run a b mode) :
    RoundedOutcome run (a*c) (b*c) mode := by
  have hz : b*c = 0 ↔ b = 0 := by
    simp only [Int.mul_eq_zero, Int.ne_of_gt hc, or_false]
  constructor
  · intro hzero
    exact h.1 (hz.mp hzero)
  · intro hnonzero
    have hb : b ≠ 0 := fun hzero => hnonzero (hz.mpr hzero)
    have hs := h.2 hb
    refine ⟨?_, ?_, hs.2.2⟩
    · intro q hq hfit
      exact hs.1 q ((g2RoundedValue_scale a b c q mode hc).mp hq) hfit
    · intro out hout
      obtain ⟨q, hq, hval⟩ := hs.2.1 out hout
      exact ⟨q, (g2RoundedValue_scale a b c q mode hc).mpr hq, hval⟩


theorem g2OutcomesOfQuotient {t : IntTy} (x y : JInt t) (mode : Rounding)
    (run : Jl (JInt t))
    (hs : Layer5.QuotientOutcome (.bits t) run x.val y.val mode)
    (hrel : ∀ q, y.val ≠ 0 →
      (RoundedValue x.val y.val mode q ↔ q = rounded x.val y.val mode)) :
    RoundedOutcome run x.val y.val mode ∧
    RoundedNativeFinalOutcome t t run x.val y.val mode := by
  constructor
  · refine ⟨hs.1, ?_⟩
    intro hy
    refine ⟨?_, ?_, ?_⟩
    · intro q hq hf
      have hqeq := (hrel q hy).mp hq
      have hfit : t.min ≤ rounded x.val y.val mode ∧
          rounded x.val y.val mode ≤ t.max := by
        rw [← hqeq]
        exact hf
      obtain ⟨out, hout, hval⟩ := hs.2.1 hy hfit
      exact ⟨out, hout, hval.trans hqeq.symm⟩
    · intro out hout
      by_cases hf : t.min ≤ rounded x.val y.val mode ∧
          rounded x.val y.val mode ≤ t.max
      · obtain ⟨expected, hexpected, hval⟩ := hs.2.1 hy hf
        have heq : out = expected := Except.ok.inj (hout.symm.trans hexpected)
        rw [heq]
        exact ⟨rounded x.val y.val mode, (hrel _ hy).mpr rfl,
          hval.trans (wrapInt_of_inRange t _ hf).symm⟩
      · rw [hs.2.2 hy hf] at hout
        cases hout
    · intro e he
      by_cases hf : t.min ≤ rounded x.val y.val mode ∧
          rounded x.val y.val mode ≤ t.max
      · obtain ⟨out, hout, _⟩ := hs.2.1 hy hf
        rw [hout] at he
        cases he
      · exact Except.error.inj (he.symm.trans (hs.2.2 hy hf))
  · change RoundedFits t x.val ∧ RoundedFits t y.val ∧
      ((y.val = 0 ∨ RoundedSignedQuotientOverflow t t t x.val y.val) →
        run = .error .divideError) ∧
      (y.val ≠ 0 → ¬ RoundedSignedQuotientOverflow t t t x.val y.val →
        ∃ (q : Int) (out : JInt t), RoundedValue x.val y.val mode q ∧
          run = .ok out ∧
          out.val = wrapInt t q)
    refine ⟨x.property, y.property, ?_, ?_⟩
    · intro hbad
      rcases hbad with hzero | hover
      · exact hs.1 hzero
      · rcases hover with ⟨ht, _, hx, hy⟩
        have hny : y.val ≠ 0 := by omega
        have hnotfit : ¬ (t.min ≤ rounded x.val y.val mode ∧
            rounded x.val y.val mode ≤ t.max) := by
          intro hf
          exact (rounded_fits_iff x y hny mode).mp hf ⟨ht, hx, hy⟩
        exact hs.2.2 hny hnotfit
    · intro hy hover
      have hfit : t.min ≤ rounded x.val y.val mode ∧
          rounded x.val y.val mode ≤ t.max := by
        apply (rounded_fits_iff x y hy mode).mpr
        intro hbad
        exact hover ⟨hbad.1, hbad.1, hbad.2.1, hbad.2.2⟩
      obtain ⟨out, hout, hval⟩ := hs.2.1 hy hfit
      exact ⟨rounded x.val y.val mode, out, (hrel _ hy).mpr rfl, hout,
        hval.trans (wrapInt_of_inRange t _ hfit).symm⟩


theorem g2SameTypeOutcomes {t : IntTy} (x y : JInt t) (mode : Rounding)
    (hrel : ∀ q, y.val ≠ 0 →
      (RoundedValue x.val y.val mode q ↔ q = rounded x.val y.val mode)) :
    RoundedOutcome
      (JuliaLean.base.div.divBitIntegerMode x y (sourceRoundingMode mode))
      x.val y.val mode ∧
    RoundedNativeFinalOutcome t t
      (JuliaLean.base.div.divBitIntegerMode x y (sourceRoundingMode mode))
      x.val y.val mode := by
  exact g2OutcomesOfQuotient x y mode _
    (Layer5.quotientOutcome_of_divBitIntegerMode t x y mode) hrel


theorem g2RoundedRatRat_of_specs
    (hGcd : ∀ {t s : IntTy} (x : JInt t) (y : JInt s),
      divgcdMixed x y = DivGcdCtorLemmas.dgBits x y)
    (hRel : ∀ (a b q : Int) (mode : Rounding), b ≠ 0 →
      (RoundedValue a b mode q ↔ q = rounded a b mode)) :
    RoundedRatRatCorrect := by
  intro t s x y mode hx hy
  unfold RoundedRatRatOutcome
  intro gn gd xn yn xd yd p cn cd fn fd
  let oldRun : Jl (JInt p) := divRationalRationalRoundedSource
    (Layer5.dg (.bits t) (.bits s)) (Layer5.dg (.bits t) (.bits s))
    JuliaLean.base.checked.checkedMulMixedBits
    JuliaLean.base.checked.checkedMulMixedBits
    (fun a b r => JuliaLean.base.div.divBitIntegerMode a b (Layer5.sourceMode r))
    x y mode
  have hrun : roundedRatRat x y mode = oldRun := by
    have hdg : @divgcdMixed t s = Layer5.dg (.bits t) (.bits s) := by
      funext a b
      exact hGcd a b
    unfold roundedRatRat oldRun
    rw [hdg]
    rfl
  have old :
      ((gn = 0 ∨ gd = 0) → oldRun = .error .divideError) ∧
      (gn ≠ 0 → gd ≠ 0 → ¬ cn → Layer5.IsInexact oldRun) ∧
      (gn ≠ 0 → gd ≠ 0 → cn → ¬ fn → Layer5.IsOverflow oldRun) ∧
      (gn ≠ 0 → gd ≠ 0 → cn → fn → ¬ cd → Layer5.IsInexact oldRun) ∧
      (gn ≠ 0 → gd ≠ 0 → cn → fn → cd → ¬ fd → Layer5.IsOverflow oldRun) ∧
      (gn ≠ 0 → gd ≠ 0 → cn → cd → fn ∧ fd →
        Layer5.QuotientOutcome (.bits p) oldRun (xn*yd) (xd*yn) mode) := by
    exact Layer5.mixed_rounded_rationals_proven t s x y mode hx hy
  rw [← hrun] at old
  refine ⟨old.1, ?_⟩
  intro hgn hgd
  refine ⟨old.2.1 hgn hgd, ?_⟩
  intro hcn
  refine ⟨old.2.2.1 hgn hgd hcn, ?_⟩
  intro hfn
  refine ⟨old.2.2.2.1 hgn hgd hcn hfn, ?_⟩
  intro hcd
  refine ⟨old.2.2.2.2.1 hgn hgd hcn hfn hcd, ?_⟩
  intro hfd
  let a : JInt p := ⟨xn*yd, hfn⟩
  let b : JInt p := ⟨xd*yn, hfd⟩
  have hout := old.2.2.2.2.2 hgn hgd hcn hcd ⟨hfn, hfd⟩
  have outcomes := g2OutcomesOfQuotient a b mode (roundedRatRat x y mode) hout
    (fun q hb => hRel _ _ q mode hb)
  refine ⟨?_, outcomes.2⟩
  have hgnpos : 0 < gn :=
    Int.lt_iff_le_and_ne.mpr ⟨Int.natCast_nonneg _, Ne.symm hgn⟩
  have hgdpos : 0 < gd :=
    Int.lt_iff_le_and_ne.mpr ⟨Int.natCast_nonneg _, Ne.symm hgd⟩
  have hxn : xn * gn = x.num.val :=
    DivGcdCtorLemmas.tdiv_mul_cancel_of_dvd x.num.val _
      (Nat.gcd_dvd_left x.num.val.natAbs y.num.val.natAbs)
  have hyn : yn * gn = y.num.val :=
    DivGcdCtorLemmas.tdiv_mul_cancel_of_dvd y.num.val _
      (Nat.gcd_dvd_right x.num.val.natAbs y.num.val.natAbs)
  have hxd : xd * gd = x.den.val :=
    DivGcdCtorLemmas.tdiv_mul_cancel_of_dvd x.den.val _
      (Nat.gcd_dvd_left x.den.val.natAbs y.den.val.natAbs)
  have hyd : yd * gd = y.den.val :=
    DivGcdCtorLemmas.tdiv_mul_cancel_of_dvd y.den.val _
      (Nat.gcd_dvd_right x.den.val.natAbs y.den.val.natAbs)
  have hnum : (xn*yd) * (gn*gd) = x.num.val*y.den.val := by
    calc
      (xn*yd) * (gn*gd) = (xn*gn) * (yd*gd) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = x.num.val*y.den.val := by rw [hxn, hyd]
  have hden : (xd*yn) * (gn*gd) = x.den.val*y.num.val := by
    calc
      (xd*yn) * (gn*gd) = (xd*gd) * (yn*gn) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = x.den.val*y.num.val := by rw [hxd, hyn]
  have hscaled := g2RoundedOutcomeScale (roundedRatRat x y mode)
    (xn*yd) (xd*yn) (gn*gd) (Int.mul_pos hgnpos hgdpos) mode outcomes.1
  rw [hnum, hden] at hscaled
  exact hscaled


theorem g2RoundedSame_of_RatRat (h : RoundedRatRatCorrect) :
    RoundedSameRatCorrect := by
  intro t x y mode hx hy
  exact h t t x y mode hx hy

theorem g2DefaultDiv_of_rounded
    (hri : RoundedRatIntegerCorrect) (hir : RoundedIntegerRatCorrect)
    (hrr : RoundedRatRatCorrect) : DefaultDivCorrect := by
  exact ⟨fun t s x y hx => hri t s x y .toZero hx,
    fun t s x y hy => hir t s x y .toZero hy,
    fun t s x y hx hy => hrr t s x y .toZero hx hy⟩

theorem g2DefaultFld_of_rounded
    (hri : RoundedRatIntegerCorrect) (hir : RoundedIntegerRatCorrect)
    (hrr : RoundedRatRatCorrect) : DefaultFldCorrect := by
  exact ⟨fun t s x y hx => hri t s x y .down hx,
    fun t s x y hy => hir t s x y .down hy,
    fun t s x y hx hy => hrr t s x y .down hx hy⟩

theorem g2DefaultCld_of_rounded
    (hri : RoundedRatIntegerCorrect) (hir : RoundedIntegerRatCorrect)
    (hrr : RoundedRatRatCorrect) : DefaultCldCorrect := by
  exact ⟨fun t s x y hx => hri t s x y .up hx,
    fun t s x y hy => hir t s x y .up hy,
    fun t s x y hx hy => hrr t s x y .up hx hy⟩


end JuliaLean.Derived.Topic10.Group2
