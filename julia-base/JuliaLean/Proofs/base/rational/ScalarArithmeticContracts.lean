import JuliaLean.Proofs.base.rational.PowerBySquaring

namespace JuliaLean.Proofs.base.rational

open JuliaLean JuliaLean.Promotion
open JuliaLean.base.rational
attribute [local instance] instDecidableEqExceptTJlErrorOption

namespace Layer9

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
set_option maxRecDepth 4096

open JuliaLean.Proofs.base.rational.Layer4 in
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

open JuliaLean.Proofs.base.rational.Layer4 in
def hash_value : Prop :=
  ∀ (t : IntTy) (ht : t ≠ .i128 ∧ t ≠ .u128)
    (o : JuliaLean.base.math.IEEEOps .f64) (q : Rat t) (seed : JInt .u64)
    (hq : Normalized q) (hhalf : q.den.val = 2)
    (x : JuliaLean.base.float.FV .f64)
    (hx : JuliaLean.base.float.isfinite_IEEEFloat x = true)
    (hval : (Fl.toRat x).1 * q.den.val = q.num.val * (Fl.toRat x).2),
    hashRat ht o q seed = JuliaLean.base.hashing.hashFloat64Canonical x seed

open JuliaLean.Proofs.base.rational.Layer5 in
def float_equality : Prop :=
  ∀ (t : IntTy) (f : JuliaLean.base.float.FTy)
    (o : JuliaLean.base.math.IEEEOps .f32 × JuliaLean.base.math.IEEEOps .f64)
    (eqFF : JuliaLean.base.float.FV f → JuliaLean.base.float.FV .f64 → Bool)
    (q : Rat t) (x : JuliaLean.base.float.FV f) (hq : Normalized q)
    (hx : JuliaLean.base.float.isfinite_IEEEFloat x = true),
    let fp := FloatParameters.ieee f o
    let subOne := fun n : JInt t => JuliaLean.base.int.binop JuliaLean.base.int.sub n (JInt.lit .i64 1)
    let div := JuliaLean.base.int.fdiv_BitInteger JuliaLean.base.float.float_BitInteger
      JuliaLean.base.float.float_BitInteger JuliaLean.base.float.div_IEEEFloat
    let left := eqFloatRatSource JuliaLean.base.float.isfinite_IEEEFloat
      JuliaLean.base.int.count_ones (fun n => JuliaLean.base.int.eq n (JInt.lit .i64 1))
      subOne JuliaLean.base.int.top_set_bit (fun x e => fp.ldexp x e.val)
      JuliaLean.base.float.eq_FI div eqFF x q
    let right := eqRatFloatSource JuliaLean.base.float.isfinite_IEEEFloat
      JuliaLean.base.int.count_ones (fun n => JuliaLean.base.int.eq n (JInt.lit .i64 1))
      subOne JuliaLean.base.int.top_set_bit (fun x e => fp.ldexp x e.val)
      JuliaLean.base.float.eq_FI div eqFF q x
    (q.den.val > 0 → (¬ ∃ k : Nat, q.den.val = 2^k) → left = false ∧ right = false) ∧
    (q.den.val = 1 →
      left = decide ((Fl.toRat x).1 = q.num.val * (Fl.toRat x).2) ∧
      right = decide ((Fl.toRat x).1 = q.num.val * (Fl.toRat x).2))

end Layer9

namespace Layer10

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
set_option maxRecDepth 4096

def boolEqInt (b : Bool) (n : JInt .i64) : Bool :=
  JuliaLean.base.int.eq (JuliaLean.base.int.ofBool .i64 b) n

def bool_rounding_bool_target : Prop :=
  ∀ (x : Rational Bool) (mode : Rounding) (hvalid : x.num = true ∨ x.den = true),
    let eqLit := fun (q : Rational Bool) (n : Int) =>
      eqRatIntSource (fun b => boolEqInt b (JInt.lit .i64 1)) boolEqInt q (JInt.lit .i64 n)
    let run := roundBoolRationalSource Bool true
      (fun q => boolOfRatSource (fun q => eqLit q 0) (fun q => eqLit q 1) q inexactErrorCore) x mode
    (x.den = false → run = .error .divideError) ∧
    (x.den = true → run = .ok x.num)

def bool_rounding_noninteger : Prop :=
  ∀ (t : IntTy) (f : JuliaLean.base.float.FTy)
    (x : Rational Bool) (mode : Rounding) (hvalid : x.num = true ∨ x.den = true),
    let ir := roundBoolRationalSource (Rat t) false
      (convertRatSource (JInt t) (fun b => .ok (JuliaLean.base.int.ofBool t b))) x mode
    let fr := roundBoolRationalSource (JuliaLean.base.float.FV f) false
      (fun q => .ok (floatConvertRatSource (JuliaLean.base.float.FV f)
        (JuliaLean.base.float.float_Bool f)
        JuliaLean.base.float.div_IEEEFloat (JuliaLean.base.float.convertFloat f) q)) x mode
    (∃ q, ir = .ok q ∧ Normalized q ∧ q.num.val = (if x.num then 1 else 0) ∧
      q.den.val = (if x.den then 1 else 0)) ∧
    (x.den = true → ∃ out, fr = .ok out ∧
      JuliaLean.base.float.isfinite_IEEEFloat out = true ∧
      (Fl.toRat out).1 = (if x.num then 1 else 0) * ((Fl.toRat out).2 : Int)) ∧
    (x.den = false → ∃ out, fr = .ok out ∧ JuliaLean.base.float.isinf_IEEEFloat out = true ∧
      JuliaLean.base.float.signbit_float out = false)

def prop_rational_bool_rounding : Prop :=
  Layer5.bool_rounding ∧ bool_rounding_bool_target ∧ bool_rounding_noninteger

open JuliaLean.Proofs.base.rational.Layer4 in
def manual_float_identity : Prop :=
  ∀ (s t : IntTy) (a : JInt s) (b : JInt t) (hab : a.val ≠ 0 ∨ b.val > 0)
    (q : Rat (s.promote t)),
    let p := IntegerParameters.bits (s.promote t)
    exactDivideIntsSource (rationalPromoteSource (jintPromoteOps s t).promote (rational p)) a b
        = .ok q →
      JuliaLean.base.float.isequal_IEEEFloat (abstractFloat p q)
        (JuliaLean.base.int.fdiv_BitInteger
          JuliaLean.base.float.float_BitInteger
          JuliaLean.base.float.float_BitInteger
          JuliaLean.base.float.div_IEEEFloat a b) = true

abbrev lerpiNative (tj td ta tb : IntTy) (j : JInt tj) (d : JInt td) (a : Rat ta) (b : Rat tb) :=
  let u := td.promote tj
  let p1 := ta.promote u
  let p2 := p1.promote td
  let p3 := tb.promote tj
  let p4 := p3.promote td
  lerpiSource (fun d j => JuliaLean.base.int.binop JuliaLean.base.int.sub d j)
    (mulIntRatSource (Layer6.nativePromotion ta u) promoteIntegerPairYX
      (Layer5.dg (.bits p1) (.bits p1)))
    (divRatIntSource (Layer6.nativePromotion p1 td) (Layer5.dg (.bits p2) (.bits p2)))
    (mulIntRatSource (Layer6.nativePromotion tb tj) promoteIntegerPairYX
      (Layer5.dg (.bits p3) (.bits p3)))
    (divRatIntSource (Layer6.nativePromotion p3 td) (Layer5.dg (.bits p4) (.bits p4)))
    (Layer5.add (Layer5.PromotionParameters.bits p2 p4)) j d a b

open JuliaLean.Proofs.base.rational.Layer5 in
def mixed_interpolation : Prop :=
  ∀ (tj td ta tb : IntTy) (j : JInt tj) (d : JInt td) (a : Rat ta) (b : Rat tb)
    (ha : Normalized a) (hb : Normalized b) (hd : 0 < d.val)
    (hj : 0 ≤ j.val ∧ j.val ≤ d.val)
    (q : Rat (IntTy.promote ((ta.promote (td.promote tj)).promote td) ((tb.promote tj).promote td))),
    let finite := a.den.val > 0 ∧ b.den.val > 0
    let n : Int :=
      if finite then (d.val-j.val)*a.num.val*b.den.val+j.val*b.num.val*a.den.val
      else (if a.den.val = 0 ∧ j.val < d.val then intSign a.num.val else 0) +
        (if b.den.val = 0 ∧ 0 < j.val then intSign b.num.val else 0)
    let den : Int := if finite then d.val*a.den.val*b.den.val else 0
    lerpiNative tj td ta tb j d a b = .ok q →
      Represents (.bits (IntTy.promote ((ta.promote (td.promote tj)).promote td)
        ((tb.promote tj).promote td))) q n den

open JuliaLean.Proofs.base.rational.Layer4 in
def ScalarOutcome {P : Type} (p : IntegerParameters P) (run : Jl (Rational P))
    (num den k prod result : Int) : Prop :=
  (¬ (p.fits den ∧ p.fits k) → IsInexact run) ∧
  (p.fits den → p.fits k → ¬ p.fits prod → IsOverflow run) ∧
  (p.fits den → p.fits k → p.fits prod → ¬ p.fits num → IsInexact run) ∧
  (p.fits den → p.fits k → p.fits prod → p.fits num → ¬ p.fits result → IsOverflow run) ∧
  (p.fits den → p.fits k → p.fits prod → p.fits num → p.fits result →
    ExactResult p run result den)

open JuliaLean.Proofs.base.rational.Layer4 in
def scalar_arithmetic : Prop :=
  ∀ {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p) (x : Rational T) (k : U)
    (hx : Canonical i x),
    let cv := p.fits (rn i x) ∧ p.fits (rd i x) ∧ p.fits (val j k)
    let prod := rd i x * val j k
    let ga : Int := Nat.gcd (rd i x).natAbs (val j k).natAbs
    let gn : Int := Nat.gcd (rn i x).natAbs (val j k).natAbs
    let mn := rn i x * (val j k).tdiv ga
    let md := (rd i x).tdiv ga
    let dn := (rn i x).tdiv gn
    let dd := rd i x * (val j k).tdiv gn
    ScalarOutcome p (scalarAdd m x k) (rn i x) (rd i x) (val j k) prod (rn i x + prod) ∧
    ScalarOutcome p (scalarSub m x k) (rn i x) (rd i x) (val j k) prod (rn i x - prod) ∧
    (cv → ga = 0 → mulRatIntSource m.prom (dg p p) x k = .error .divideError) ∧
    (cv → ga ≠ 0 → FiniteArithmetic p (mulRatIntSource m.prom (dg p p) x k)
      (rn i x*val j k) (rd i x) True (FitsPair p mn md)) ∧
    (cv → gn = 0 → divRatIntSource m.prom (dg p p) x k = .error .divideError) ∧
    (cv → gn ≠ 0 →
      ((p.fits dd ∧ (dd < 0 → FitsPair p (-dn) (-dd)) ∧
          (rd i x = 0 ∧ val j k < 0 → p.fits (-dn))) →
        ExactResult p (divRatIntSource m.prom (dg p p) x k) (rn i x) (rd i x*val j k)))

open JuliaLean.Proofs.base.rational.Layer4 in
def integer_left : Prop :=
  ∀ (t s : IntTy) (x : Rat t) (k : JInt s) (hx : Normalized x),
    let p := IntegerParameters.bits (t.promote s)
    let prom := Layer6.nativePromotion t s
    let addL := integerRationalOpSource prom
      (fun a b => Layer6.castInteger (Layer6.promote_absorption_proven t s).2.2.1
        (JuliaLean.base.checked.checkedAddMixedBits a b)) k x
    let subL := integerRationalOpSource prom
      (fun a b => Layer6.castInteger (Layer6.promote_absorption_proven t s).2.2.1
        (JuliaLean.base.checked.checkedSubMixedBits a b)) k x
    let mulL := mulIntRatSource prom promoteIntegerPairYX (dg p p) k x
    let prod := x.den.val * k.val
    let g : Int := Nat.gcd k.val.natAbs x.den.val.natAbs
    ScalarOutcome p addL x.num.val x.den.val k.val prod (prod + x.num.val) ∧
    ScalarOutcome p subL x.num.val x.den.val k.val prod (prod - x.num.val) ∧
    (¬ (p.fits k.val ∧ p.fits x.den.val) → IsInexact mulL) ∧
    (p.fits k.val → p.fits x.den.val →
      (g = 0 → mulL = .error .divideError) ∧
      (g ≠ 0 → ¬ p.fits x.num.val → IsInexact mulL) ∧
      (g ≠ 0 → p.fits x.num.val → ¬ p.fits (k.val.tdiv g * x.num.val) → IsOverflow mulL) ∧
      (g ≠ 0 → p.fits x.num.val → p.fits (k.val.tdiv g * x.num.val) →
        ExactResult p mulL (k.val * x.num.val) x.den.val))

open JuliaLean.Proofs.base.rational.Layer4 in
def integer_left_quotient : Prop :=
  ∀ (s t : IntTy) (k : JInt s) (y : Rat t) (hy : Normalized y),
    let p := IntegerParameters.bits (s.promote t)
    let run := divIntRatSource (Layer6.nativePromotion s t) (dg p p) k y
    let g : Int := Nat.gcd k.val.natAbs y.num.val.natAbs
    let dn := k.val.tdiv g * y.den.val
    let dd := y.num.val.tdiv g
    (¬ (p.fits k.val ∧ p.fits y.num.val) → IsInexact run) ∧
    (p.fits k.val → p.fits y.num.val →
      (g = 0 → run = .error .divideError) ∧
      (g ≠ 0 → ¬ p.fits y.den.val → IsInexact run) ∧
      (g ≠ 0 → p.fits y.den.val → ¬ p.fits dn → IsOverflow run) ∧
      (g ≠ 0 → p.fits y.den.val → p.fits dn → dd < 0 → ¬ FitsPair p (-dn) (-dd) →
        IsOverflow run) ∧
      (g ≠ 0 → p.fits y.den.val → p.fits dn → (dd < 0 → FitsPair p (-dn) (-dd)) →
        ExactResult p run (k.val * y.den.val) y.num.val))

def prop_rational_arithmetic_exact : Prop :=
  Layer4.add_sub_exact ∧
  scalar_arithmetic ∧
  Layer4.extended_add_sub ∧
  Layer4.finite_products_and_quotients ∧
  integer_left ∧
  integer_left_quotient

set_option maxHeartbeats 2000000 in
theorem prop_rational_bool_rounding_proven : prop_rational_bool_rounding := by
  refine ⟨Layer5.bool_rounding_proven, ?_, ?_⟩
  · intro x mode hvalid
    rcases x with ⟨num, den⟩
    cases num <;> cases den <;> cases mode <;>
      simp_all [bool_rounding_bool_target, boolEqInt, roundBoolRationalSource,
        boolOfRatSource, eqRatIntSource, eqRatIntMethod, Bind.bind, Pure.pure] <;> decide +kernel
  · intro t f x mode hvalid
    rcases x with ⟨num, den⟩
    cases t <;> cases f <;> cases num <;> cases den <;>
      simp_all [bool_rounding_noninteger, roundBoolRationalSource, boolOfRatSource,
        intOfRatSource, convertRatSource, floatConvertRatSource, Bind.bind,
        Except.bind, Pure.pure, Except.pure, Normalized, JuliaLean.base.int.ofBool,
        JInt.lit, JInt.wrap, wrapInt, IntTy.min, IntTy.max, IntTy.bits, IntTy.signed,
        JuliaLean.base.float.isfinite_IEEEFloat, JuliaLean.base.float.isinf_IEEEFloat,
        JuliaLean.base.float.signbit_float, JuliaLean.base.float.convertFloat,
        JuliaLean.base.float.div_IEEEFloat, JuliaLean.base.float.float_Bool,
        JuliaLean.Promotion.Fl.toRat] <;> decide +kernel
end Layer10
end JuliaLean.Proofs.base.rational
