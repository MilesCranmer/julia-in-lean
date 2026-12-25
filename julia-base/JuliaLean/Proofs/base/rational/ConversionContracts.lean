import JuliaLean.Proofs.base.rational.BinaryRead

namespace JuliaLean.Proofs.base.rational

open JuliaLean JuliaLean.Promotion
open JuliaLean.base.rational
attribute [local instance] instDecidableEqExceptTJlErrorOption


namespace Layer5
open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
set_option maxRecDepth 4096
open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
set_option maxRecDepth 4096
def sourceMode : Rounding → JuliaLean.base.float.RoundingMode
  | .toZero => .ToZero | .down => .Down | .up => .Up | .fromZero => .FromZero
  | .nearest => .Nearest | .nearestAway => .NearestTiesAway | .nearestUp => .NearestTiesUp
def rounded (a b : Int) (mode : Rounding) : Int :=
  let q := a.tdiv b
  let r := a.tmod b
  let step := if (a < 0) ≠ (b < 0) then -1 else 1
  let away := q + step
  match mode with
  | .toZero => q
  | .down => a.fdiv b
  | .up => -((-a).fdiv b)
  | .fromZero => if r = 0 then q else away
  | .nearest | .nearestAway | .nearestUp =>
    if 2 * r.natAbs < b.natAbs then q
    else if 2 * r.natAbs > b.natAbs then away
    else if mode = .nearestAway then away
    else if mode = .nearestUp then if step < 0 then q else away
    else if q % 2 = 0 then q else away
def IsOverflow {T : Type} (run : Jl T) : Prop :=
  ∃ message, run = .error (.overflowError message)
def IsInexact {T : Type} (run : Jl T) : Prop :=
  ∃ message, run = .error (.inexactError message)
def IsArgument {T : Type} (run : Jl T) : Prop :=
  ∃ message, run = .error (.argumentError message)
inductive IntegerParameters : Type → Type where
  | bits (t : IntTy) : IntegerParameters (JInt t)
namespace IntegerParameters
def ops {T : Type} : IntegerParameters T → RatIntOps T
  | .bits t => { jintOps t with
      divToZero := JuliaLean.base.div.divBitIntegerToZero
      fld := JuliaLean.base.div.divBitIntegerDown
      cld := JuliaLean.base.div.divBitIntegerUp
      divRound := fun a b r => JuliaLean.base.div.divBitIntegerMode a b (sourceMode r)
      rem := JuliaLean.base.int.remSame
      mod := if t.signed then JuliaLean.base.int.mod_BitSigned JuliaLean.base.div.fldBitInteger else JuliaLean.base.int.mod_Unsigned }
def fits {T : Type} : IntegerParameters T → Int → Prop
  | .bits t => fun n => t.min ≤ n ∧ n ≤ t.max
def wrap {T : Type} : IntegerParameters T → Int → Int
  | .bits t => wrapInt t
end IntegerParameters
abbrev unsignedDivide : JuliaLean.base.int.BinOpJl := fun x y =>
  let (a,b) := JuliaLean.base.int.promoteSameSign x y
  JuliaLean.base.int.divSame a b
def divideByUnsigned {t u : IntTy} (x : JInt t) (g : Jl (JInt u)) : Jl (JInt t) := do
  let g ← g
  if t.signed then
    let q ← JuliaLean.base.int.div_BitSigned_Unsigned unsignedDivide x g
    JInt.convert (t.name) t q.val
  else
    let q ← unsignedDivide x g
    JInt.convert (t.name) t q.val
abbrev val {T : Type} (i : IntegerParameters T) := i.ops.toInt
abbrev rn {T : Type} (i : IntegerParameters T) (q : Rational T) := val i q.num
abbrev rd {T : Type} (i : IntegerParameters T) (q : Rational T) := val i q.den
def Canonical {T : Type} (i : IntegerParameters T) (q : Rational T) : Prop :=
  0 ≤ rd i q ∧ Nat.gcd (rn i q).natAbs (rd i q).natAbs = 1
def Represents {T : Type} (i : IntegerParameters T) (q : Rational T) (n d : Int) : Prop :=
  Canonical i q ∧ rn i q * d = n * rd i q ∧
  (d ≠ 0 → rd i q > 0) ∧ (d = 0 → rd i q = 0 ∧ intSign (rn i q) = intSign n)
def dg {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U) : T → U → Jl (T × U) :=
  match i,j with
  | .bits t,.bits s => divgcdSource JuliaLean.base.float.uabs JuliaLean.base.float.uabs
      (fun a b => let (a,b) := JuliaLean.base.int.promoteSameSign a b
                  JuliaLean.base.intfuncs.gcd_BitInteger a b)
      divideByUnsigned divideByUnsigned
def rational {T : Type} (i : IntegerParameters T) : T → T → Jl (Rational T) :=
  match i with
  | .bits t => rationalSameSource (jintOps t) JuliaLean.base.float.uabs
      (dg (.bits t.toUnsigned) (.bits t.toUnsigned)) (fun x => JInt.convert (t.name) t x.val)
      (dg (.bits t) (.bits t)) Prod.mk
abbrev convertRat {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U) :=
  convertRatSource T (fun x => i.ops.fromInt (val j x))
def neg {T : Type} : (i : IntegerParameters T) → Rational T → Jl (Rational T)
  | .bits t, q => if h : t.signed = true then negBitSignedSource h q
      else negUnsignedSource (JInt.lit t 0) (fun a b => !(JuliaLean.base.int.eq a b)) q
def integerEq {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U) : T → U → Bool :=
  match i,j with | .bits _,.bits _ => JuliaLean.base.int.eq
abbrev eqR {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U) :=
  eqRatSource (integerEq i j) (integerEq i j)
inductive PromotionParameters : {T U P : Type} → IntegerParameters T → IntegerParameters U → IntegerParameters P → Type 1 where
  | same {T : Type} (i : IntegerParameters T) : PromotionParameters i i i
  | bits (t s : IntTy) : PromotionParameters (.bits t) (.bits s) (.bits (t.promote s))
def PromotionParameters.prom {T U P : Type} {i : IntegerParameters T} {j : IntegerParameters U}
    {p : IntegerParameters P} : PromotionParameters i j p → RatPromoteOps T U P
  | .same i => samePromoteOps i.ops
  | .bits t s => { jintPromoteOps t s with
      opsX := IntegerParameters.ops (.bits t)
      opsY := IntegerParameters.ops (.bits s)
      opsP := IntegerParameters.ops (.bits (t.promote s)) }
abbrev promoteR {T U P : Type} {i : IntegerParameters T} {j : IntegerParameters U}
    {p : IntegerParameters P} (_m : PromotionParameters i j p)
    (x : Rational T) (y : Rational U) : Jl (Rational P × Rational P) := do
  let xp ← convertRat p i x
  let yp ← convertRat p j y
  pure (xp,yp)
abbrev add {T U P : Type} {i : IntegerParameters T} {j : IntegerParameters U}
    {p : IntegerParameters P} (m : PromotionParameters i j p) :=
  addRatSource m.prom (promoteR m) (fun x => decide (rd i x = 0)) (eqR i j)
    (dg p p) (rational p)
abbrev sub {T U P : Type} {i : IntegerParameters T} {j : IntegerParameters U}
    {p : IntegerParameters P} (m : PromotionParameters i j p) :=
  subRatSource m.prom (promoteR m) (fun x => decide (rd i x = 0)) (neg j) (eqR i j)
    (dg p p) (rational p)
def Converts {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (x : Rational T) (y : Rational U) : Prop :=
  p.fits (rn i x) ∧ p.fits (rd i x) ∧ p.fits (rn j y) ∧ p.fits (rd j y)
def ExactResult {T : Type} (i : IntegerParameters T) (run : Jl (Rational T))
    (n d : Int) : Prop := ∃ q, run = .ok q ∧ Represents i q n d
def FitsPair {T : Type} (i : IntegerParameters T) (n d : Int) : Prop :=
  i.fits n ∧ i.fits d
def reduced (n d : Int) : Int × Int :=
  let g : Int := Nat.gcd n.natAbs d.natAbs
  (n.tdiv g, d.tdiv g)
def ConstructorContract {T : Type} (i : IntegerParameters T)
    (run : Jl (Rational T)) (n d : Int) : Prop :=
  let g := Nat.gcd n.natAbs d.natAbs
  let a := if i.ops.isUnsignedOrBool then ((reduced n d).1.natAbs : Int) else (reduced n d).1
  let b := if i.ops.isUnsignedOrBool then ((reduced n d).2.natAbs : Int) else (reduced n d).2
  let negativeUnsigned := i.ops.isUnsignedOrBool = true ∧ n ≠ 0 ∧ ((n < 0) ≠ (d < 0))
  let converted := FitsPair i a b
  let normalized := b < 0 → FitsPair i (-a) (-b)
  (g = 0 → IsArgument run) ∧
  (g ≠ 0 → negativeUnsigned → IsInexact run) ∧
  (g ≠ 0 → ¬ negativeUnsigned → ¬ converted → IsInexact run) ∧
  (g ≠ 0 → ¬ negativeUnsigned → converted →
    (normalized → ExactResult i run n d) ∧ (¬ normalized → IsOverflow run))
def Components {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (x : Rational T) (y : Rational U) : Prop := rn i x = rn j y ∧ rd i x = rd j y
inductive FloatParameters : Type → Type where
  | ieee (f : JuliaLean.base.float.FTy) (o : JuliaLean.base.math.IEEEOps .f32 × JuliaLean.base.math.IEEEOps .f64) :
      FloatParameters (JuliaLean.base.float.FV f)
namespace FloatParameters
def ratio {F : Type} : FloatParameters F → F → Int × Nat | .ieee _ _,x => Fl.toRat x
def isnan {F : Type} : FloatParameters F → F → Bool | .ieee _ _,x => JuliaLean.base.float.isnan_IEEEFloat x
def isinf {F : Type} : FloatParameters F → F → Bool | .ieee _ _,x => JuliaLean.base.float.isinf_IEEEFloat x
def negative {F : Type} : FloatParameters F → F → Bool | .ieee f _,x => JuliaLean.base.float.lt_IEEEFloat x (JuliaLean.base.float.zero_float f)
def zero {F : Type} : FloatParameters F → F → F | .ieee f _,_ => JuliaLean.base.float.zero_float f
def one {F : Type} : FloatParameters F → F → F | .ieee f _,_ => JuliaLean.base.float.one_float f
def abs {F : Type} : FloatParameters F → F → F | .ieee _ _,x => JuliaLean.base.float.abs_IEEEFloat x
def trunc {F : Type} : FloatParameters F → F → F | .ieee _ _,x => JuliaLean.base.float.trunc_llvm x
def sub {F : Type} : FloatParameters F → F → F → F | .ieee _ _,x,y => JuliaLean.base.float.sub_IEEEFloat x y
def add {F : Type} : FloatParameters F → F → F → F | .ieee _ _,x,y => JuliaLean.base.float.add_IEEEFloat x y
def mul {F : Type} : FloatParameters F → F → F → F | .ieee _ _,x,y => JuliaLean.base.float.mul_IEEEFloat x y
def div {F : Type} : FloatParameters F → F → F → F | .ieee _ _,x,y => JuliaLean.base.float.div_IEEEFloat x y
def truncDiv {F : Type} : FloatParameters F → F → F → F
  | .ieee _ _,x,y => JuliaLean.base.div.div_AbstractFloat JuliaLean.base.float.div_IEEEFloat
      (fun a b _ => JuliaLean.base.float.rem_IEEEFloat a b) JuliaLean.base.float.sub_IEEEFloat
      JuliaLean.base.float.round_Nearest_llvm x y .ToZero
def cld {F : Type} : FloatParameters F → F → F → F
  | .ieee _ _,x,y => JuliaLean.base.div.div_AbstractFloat JuliaLean.base.float.div_IEEEFloat
      (fun a b _ => JuliaLean.base.float.mod_AbstractFloat a (JuliaLean.base.float.neg_IEEEFloat b))
      JuliaLean.base.float.sub_IEEEFloat JuliaLean.base.float.round_Nearest_llvm x y .Up
def divrem {F : Type} : FloatParameters F → F → F → F × F
  | .ieee ft o,x,y => (truncDiv (.ieee ft o) x y, JuliaLean.base.float.rem_IEEEFloat x y)
def gt {F : Type} : FloatParameters F → F → F → Bool | .ieee _ _,x,y => JuliaLean.base.float.lt_IEEEFloat y x
def eq {F : Type} : FloatParameters F → F → F → Bool | .ieee _ _,x,y => JuliaLean.base.float.eq_IEEEFloat x y
def ofInt {F : Type} : FloatParameters F → Int → F | .ieee ft _,n => JuliaLean.base.float.floatOfInt ft (JInt.wrap .i64 n)
def decompose {F : Type} : FloatParameters F → F → Int × Int × Int
  | .ieee _ _,x => let (n,e,d) := JuliaLean.base.float.decompose x; (n.val,e.val,d.val)
def ldexp {F : Type} : FloatParameters F → F → Int → F
  | .ieee .f16 o,x,e => JuliaLean.base.math.ldexp16
      {o.1 with flipsign := JuliaLean.base.floatfuncs.flipsign_Float32} x e
  | .ieee .f32 o,x,e => JuliaLean.base.math.ldexp
      {o.1 with flipsign := JuliaLean.base.floatfuncs.flipsign_Float32} x e
  | .ieee .f64 o,x,e => JuliaLean.base.math.ldexp
      {o.2 with flipsign := JuliaLean.base.floatfuncs.flipsign_Float64} x e
end FloatParameters
def floatToInteger {T F : Type} (i : IntegerParameters T) (f : FloatParameters F) : F → Jl T :=
  match i,f with | .bits t,.ieee _ _ => JuliaLean.base.float.intOfFloat t
def convertNativeFloat {F G : Type} (f : FloatParameters F) (g : FloatParameters G) : F → G :=
  match f,g with | .ieee _ _,.ieee gt _ => JuliaLean.base.float.convertFloat gt
def FloatParameters.signbit {F : Type} : FloatParameters F → F → Bool
  | .ieee _ _,x => JuliaLean.base.float.signbit_float x
def greaterHalf {T F : Type} (i : IntegerParameters T) (f : FloatParameters F) : T → F → Bool :=
  match i,f with
  | .bits _,.ieee ft _ => fun n a => JuliaLean.base.float.lt_FI
      (JuliaLean.base.float.div_IEEEFloat a (JuliaLean.base.float.floatOfInt ft (JInt.lit .i64 2))) n
def epsilonHalf {F : Type} : FloatParameters F → F → F
  | .ieee ft _,x => JuliaLean.base.float.div_IEEEFloat (JuliaLean.base.float.eps_IEEEFloat x)
      (JuliaLean.base.float.floatOfInt ft (JInt.lit .i64 2))
abbrev approx {T F Tol : Type} (i : IntegerParameters T) (f : FloatParameters F)
    (tf : FloatParameters Tol) (showTol : Tol → String) (x : F) (tol : Tol) :=
  rationalizeAbstractFloatSource T i.ops tf.negative f.negative f.isnan f.isinf
    f.abs f.trunc f.zero f.one (fun _ t => convertNativeFloat tf f t)
    f.gt f.sub f.add f.mul f.cld f.divrem (floatToInteger i f)
    (fun a => !(f.gt a (f.ofInt 2))) (greaterHalf i f)
    (exactDivideIntsSource (rational i)) x tol showTol
def abstractFloat {T : Type} : IntegerParameters T → Rational T → JuliaLean.base.float.FV .f64
  | .bits _,q => abstractFloatRatSource JuliaLean.base.float.float_BitInteger
      JuliaLean.base.float.div_IEEEFloat q
abbrev C := JuliaLean.base.complex.Complex
abbrev cre {T : Type} := @JuliaLean.base.complex.real_Complex T
def compareExtended (n d m e : Int) : Int :=
  if d = 0 then
    if e = 0 then intCmp (intSign n) (intSign m) else intSign n
  else if e = 0 then -intSign m
  else intCmp (n*e) (m*d)
def conversion_and_unary : Prop :=
  ∀ {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (x : Rational U),
    let run := convertRat i j x
    (FitsPair i (rn j x) (rd j x) → ∃ y, run = .ok y ∧ Components i j y x) ∧
    (¬ FitsPair i (rn j x) (rd j x) → IsInexact run) ∧
    (FitsPair i (rn j x) (rd j x) → i.fits (-rn j x) →
      ∃ y z, run = .ok y ∧ neg i y = .ok z ∧ rn i z = -rn j x ∧ rd i z = rd j x) ∧
    (FitsPair i (rn j x) (rd j x) → ¬ i.fits (-rn j x) →
      ∃ y, run = .ok y ∧ IsOverflow (neg i y)) ∧
    (FitsPair i (rn j x) (rd j x) → ∃ y,
      unsafeRationalTypeSource T (fun n => i.ops.fromInt (val j n))
        (fun n => i.ops.fromInt (val j n)) x.num x.den = .ok y ∧ Components i j y x)
abbrev wrapAdd {T U P : Type} {i : IntegerParameters T} {j : IntegerParameters U}
    {p : IntegerParameters P} (m : PromotionParameters i j p) :=
  addWrapRatSource m.prom (promoteR m) (fun q => i.ops.iszero q.den)
    (eqR i j) (dg p p) (rational p)
abbrev wrapSub {T U P : Type} {i : IntegerParameters T} {j : IntegerParameters U}
    {p : IntegerParameters P} (m : PromotionParameters i j p) :=
  subWrapRatSource m.prom (promoteR m) (fun q => i.ops.iszero q.den)
    (neg j) (eqR i j) (dg p p) (rational p)
def wrapping : Prop :=
  ∀ {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p) (x : Rational T) (y : Rational U)
    (hx : Canonical i x) (hy : Canonical j y),
    let cv := Converts i j p x y
    let g : Int := Nat.gcd (rd i x).natAbs (rd j y).natAbs
    let a := p.wrap (rn i x * (rd j y).tdiv g)
    let b := p.wrap (rn j y * (rd i x).tdiv g)
    let d := p.wrap (rd i x * (rd j y).tdiv g)
    (¬ cv → IsInexact (wrapAdd m x y) ∧ IsInexact (wrapSub m x y)) ∧
    (cv → g ≠ 0 → ConstructorContract p (wrapAdd m x y) (p.wrap (a+b)) d) ∧
    (cv → g ≠ 0 → (rd i x = 0 → j.fits (-rn j y)) →
      ConstructorContract p (wrapSub m x y) (p.wrap (a-b)) d) ∧
    (cv → g = 0 →
      (rn i x = rn j y → ExactResult p (wrapAdd m x y) (rn i x) 0) ∧
      (rn i x ≠ rn j y → wrapAdd m x y = .error .divideError)) ∧
    (cv → rd i x = 0 → ¬ j.fits (-rn j y) → IsOverflow (wrapSub m x y)) ∧
    (cv → g = 0 → j.fits (-rn j y) →
      (rn i x = -rn j y → ExactResult p (wrapSub m x y) (rn i x) 0) ∧
      (rn i x ≠ -rn j y → wrapSub m x y = .error .divideError)) ∧
    rn i (negWrapRatSource i.ops.negWrap x) = i.wrap (-rn i x) ∧
    rd i (negWrapRatSource i.ops.negWrap x) = rd i x ∧
    (i.fits (-rn i x) → Represents i (negWrapRatSource i.ops.negWrap x) (-rn i x) (rd i x))
def AddOutcome {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (x : Rational T) (y : Rational U) (run : Jl (Rational P)) : Prop :=
  let g : Int := Nat.gcd (rd i x).natAbs (rd j y).natAbs
  let a := rn i x * (rd j y).tdiv g
  let b := rn j y * (rd i x).tdiv g
  let d := rd i x * (rd j y).tdiv g
  (¬ Converts i j p x y → IsInexact run) ∧
  (Converts i j p x y → g = 0 →
    (rn i x = rn j y → ExactResult p run (rn i x) 0) ∧
    (rn i x ≠ rn j y → run = .error .divideError)) ∧
  (Converts i j p x y → g ≠ 0 →
    ((p.fits a ∧ p.fits b ∧ p.fits (a+b) ∧ p.fits d) → ConstructorContract p run (a+b) d) ∧
    (¬ (p.fits a ∧ p.fits b ∧ p.fits (a+b) ∧ p.fits d) → IsOverflow run))
def fma_exact : Prop :=
  ∀ {T U P V W : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (v : IntegerParameters V) (w : IntegerParameters W)
    (mp : PromotionParameters i j p) (ma : PromotionParameters p v w)
    (x : Rational T) (y : Rational U) (z : Rational V)
    (hx : Canonical i x) (hy : Canonical j y) (hz : Canonical v z),
    let g1 : Int := Nat.gcd (rn i x).natAbs (rd j y).natAbs
    let g2 : Int := Nat.gcd (rd i x).natAbs (rn j y).natAbs
    let n := (rn i x).tdiv g1 * (rn j y).tdiv g2
    let d := (rd i x).tdiv g2 * (rd j y).tdiv g1
    let run := fmaRatSource (mulRatRatSource mp.prom (dg p p)) (add ma) x y z
    (¬ Converts i j p x y → IsInexact run) ∧
    (Converts i j p x y → (g1 = 0 ∨ g2 = 0) → run = .error .divideError) ∧
    (Converts i j p x y → g1 ≠ 0 → g2 ≠ 0 → ¬ FitsPair p n d → IsOverflow run) ∧
    (Converts i j p x y → g1 ≠ 0 → g2 ≠ 0 → FitsPair p n d →
      ∃ product, Represents p product (rn i x*rn j y) (rd i x*rd j y) ∧
        AddOutcome p v w product z run)
def QuotientOutcome {Q : Type} (q : IntegerParameters Q) (run : Jl Q)
    (n d : Int) (mode : Rounding) : Prop :=
  (d = 0 → run = .error .divideError) ∧
  (d ≠ 0 → q.fits (rounded n d mode) → ∃ out, run = .ok out ∧ val q out = rounded n d mode) ∧
  (d ≠ 0 → ¬ q.fits (rounded n d mode) → run = .error .divideError)
def rounded_quotients : Prop :=
  ∀ {T : Type} (i : IntegerParameters T)
    (x y : Rational T) (k : T) (mode : Rounding)
    (hx : Canonical i x) (hy : Canonical i y),
    let gn : Int := Nat.gcd (rn i x).natAbs (rn i y).natAbs
    let gd : Int := Nat.gcd (rd i x).natAbs (rd i y).natAbs
    let n := (rn i x).tdiv gn * (rd i y).tdiv gd
    let d := (rd i x).tdiv gd * (rn i y).tdiv gn
    let gk : Int := Nat.gcd (rn i x).natAbs (val i k).natAbs
    let nk := (rn i x).tdiv gk
    let dk := rd i x*(val i k).tdiv gk
    let gr : Int := Nat.gcd (val i k).natAbs (rn i x).natAbs
    let nr := (val i k).tdiv gr*rd i x
    let dr := (rn i x).tdiv gr
    let rr := divRationalRationalRoundedSource (dg i i) (dg i i)
      i.ops.checkedMul i.ops.checkedMul i.ops.divRound x y mode
    let ri := divRationalIntegerRoundedSource (dg i i) i.ops.checkedMul i.ops.divRound x k mode
    let ir := divIntegerRationalRoundedSource (dg i i) i.ops.checkedMul i.ops.divRound k x mode
    ((gn = 0 ∨ gd = 0) → rr = .error .divideError) ∧
    (gn ≠ 0 → gd ≠ 0 → ¬ FitsPair i n d → IsOverflow rr) ∧
    (gn ≠ 0 → gd ≠ 0 → FitsPair i n d → QuotientOutcome i rr n d mode) ∧
    (gk = 0 → ri = .error .divideError) ∧
    (gk ≠ 0 → ¬ i.fits dk → IsOverflow ri) ∧
    (gk ≠ 0 → i.fits dk → QuotientOutcome i ri nk dk mode) ∧
    (gr = 0 → ir = .error .divideError) ∧
    (gr ≠ 0 → ¬ i.fits nr → IsOverflow ir) ∧
    (gr ≠ 0 → i.fits nr → QuotientOutcome i ir nr dr mode)
def mixed_rounded_rationals : Prop :=
  ∀ (t s : IntTy) (x : Rat t) (y : Rat s) (mode : Rounding)
    (hx : Normalized x) (hy : Normalized y),
    let p := IntegerParameters.bits (t.promote s)
    let gn : Int := Nat.gcd x.num.val.natAbs y.num.val.natAbs
    let gd : Int := Nat.gcd x.den.val.natAbs y.den.val.natAbs
    let xn := x.num.val.tdiv gn
    let yn := y.num.val.tdiv gn
    let xd := x.den.val.tdiv gd
    let yd := y.den.val.tdiv gd
    let n := xn*yd
    let d := xd*yn
    let cn := p.fits xn ∧ p.fits yd
    let cd := p.fits xd ∧ p.fits yn
    let run := divRationalRationalRoundedSource (dg (.bits t) (.bits s)) (dg (.bits t) (.bits s))
      (JuliaLean.base.checked.checkedMulMixedBits) (JuliaLean.base.checked.checkedMulMixedBits)
      (fun a b r => JuliaLean.base.div.divBitIntegerMode a b (sourceMode r)) x y mode
    ((gn = 0 ∨ gd = 0) → run = .error .divideError) ∧
    (gn ≠ 0 → gd ≠ 0 → ¬ cn → IsInexact run) ∧
    (gn ≠ 0 → gd ≠ 0 → cn → ¬ p.fits n → IsOverflow run) ∧
    (gn ≠ 0 → gd ≠ 0 → cn → p.fits n → ¬ cd → IsInexact run) ∧
    (gn ≠ 0 → gd ≠ 0 → cn → p.fits n → cd → ¬ p.fits d → IsOverflow run) ∧
    (gn ≠ 0 → gd ≠ 0 → cn → cd → FitsPair p n d → QuotientOutcome p run n d mode)
def integerRound (t s : IntTy) (copySign : Rat s → JInt s → Rat s)
    (convertInf : Rat s → Jl (JInt t)) (x : Rat s) (mode : Rounding) : Jl (JInt t) :=
  roundRatTypedSource (JInt t) (jintOps s).iszero true (JInt.lit s 1) (JInt.lit s 0)
    (fun q y => .ok (copySign q y)) convertInf
    (fun a b r => JuliaLean.base.div.divBitIntegerMode a b (sourceMode r))
    (JuliaLean.base.int.convert t) x mode
def typed_integer_rounding : Prop :=
  ∀ (t s : IntTy) (x : Rat s) (hx : Normalized x) (mode : Rounding),
    ∀ copySign convertInf,
    let run := integerRound t s copySign convertInf x mode
    let answer := rounded x.num.val x.den.val mode
    (x.den.val = 0 → run = .error .divideError) ∧
    (x.den.val > 0 → (s.min ≤ answer ∧ answer ≤ s.max) →
      ((t.min ≤ answer ∧ answer ≤ t.max) → ∃ out, run = .ok out ∧ out.val = answer) ∧
      (¬ (t.min ≤ answer ∧ answer ≤ t.max) → IsInexact run)) ∧
    (x.den.val > 0 → ¬ (s.min ≤ answer ∧ answer ≤ s.max) → run = .error .divideError)
def documented_infinite_truncation : Prop :=
  ∀ (t s : IntTy) (x : Rat s)
    (hx : Normalized x) (hinf : x.den.val = 0),
    ∀ copySign convertInf, IsInexact (integerRound t s copySign convertInf x .toZero)
abbrev boolInteger (t : IntTy) (x : Rational Bool) : Jl (JInt t) :=
  intOfRatSource (JInt t) t.name
    (isIntegerRatSource (fun b => JuliaLean.base.int.eq
      (JuliaLean.base.int.ofBool .i64 b) (JInt.lit .i64 1)))
    (fun b => .ok (JuliaLean.base.int.ofBool t b)) x inexactErrorCore
def bool_rounding : Prop :=
  ∀ (t : IntTy) (x : Rational Bool) (mode : Rounding)
    (hvalid : x.num = true ∨ x.den = true),
    let run := roundBoolRationalSource (JInt t) true (boolInteger t) x mode
    (x.den = false → run = .error .divideError) ∧
    (x.den = true → ∃ out, run = .ok out ∧
      out.val = (if x.num then 1 else 0) ∧
      out.val * (if x.den then 1 else 0) = (if x.num then 1 else 0))
def typed_integer_construction : Prop :=
  ∀ (t s : IntTy) (n : JInt s),
    let run := rationalIntAsSource (JInt t) (JuliaLean.base.int.convert t)
      (fun _ => JInt.lit s 1) n
    ((t.min ≤ n.val ∧ n.val ≤ t.max) → ∃ q, run = .ok q ∧
      Normalized q ∧ q.num.val = n.val ∧ q.den.val = 1) ∧
    (¬ (t.min ≤ n.val ∧ n.val ≤ t.max) → IsInexact run)
def native_divgcd_value : Prop :=
  ∀ (t s : IntTy) (x : JInt t) (y : JInt s),
    let g : Int := Nat.gcd x.val.natAbs y.val.natAbs
    (g = 0 → dg (.bits t) (.bits s) x y = .error .divideError) ∧
    (g ≠ 0 → ∃ a b, dg (.bits t) (.bits s) x y = .ok (a,b) ∧
      a.val = x.val.tdiv g ∧ b.val = y.val.tdiv g ∧
      Nat.gcd a.val.natAbs b.val.natAbs = 1 ∧ a.val*y.val = x.val*b.val)
def native_bool_value : Prop :=
  ∀ (t : IntTy) (x : Rat t) (hx : Normalized x),
    let run := boolOfRatSource
      (fun q => eqRatIntSource (fun n => JuliaLean.base.int.eq n (JInt.lit .i64 1))
        JuliaLean.base.int.eq q (JInt.lit .i64 0))
      (fun q => eqRatIntSource (fun n => JuliaLean.base.int.eq n (JInt.lit .i64 1))
        JuliaLean.base.int.eq q (JInt.lit .i64 1)) x inexactErrorCore
    (run = .ok false ↔ x.num.val = 0) ∧
    (run = .ok true ↔ x.den.val > 0 ∧ x.num.val = x.den.val) ∧
    (x.num.val ≠ 0 → (x.den.val = 0 ∨ x.num.val ≠ x.den.val) → IsInexact run)
def native_integer_value : Prop :=
  ∀ (t s : IntTy) (x : Rat s) (hx : Normalized x),
    let run := intOfRatSource (JInt t) t.name
      (isIntegerRatSource (fun n => JuliaLean.base.int.eq n (JInt.lit .i64 1)))
      (JuliaLean.base.int.convert t) x inexactErrorCore
    (x.den.val > 0 → x.den.val ∣ x.num.val →
      (t.min ≤ x.num.val.tdiv x.den.val ∧ x.num.val.tdiv x.den.val ≤ t.max) →
      ∃ out, run = .ok out ∧ out.val*x.den.val = x.num.val) ∧
    ((x.den.val = 0 ∨ ¬ x.den.val ∣ x.num.val ∨
      ¬ (t.min ≤ x.num.val.tdiv x.den.val ∧ x.num.val.tdiv x.den.val ≤ t.max)) → IsInexact run)
def native_integer_rationalize : Prop :=
  ∀ (t s : IntTy) (x : JInt s),
    let run := rationalizeIntegerTypedSource (JInt t) (IntegerParameters.ops (.bits t))
      (fun n => JuliaLean.base.int.lt n (JInt.lit .i64 0))
      (fun n => JuliaLean.base.int.lt n (JInt.typemin t))
      (fun n => JuliaLean.base.int.lt (JInt.typemax t) n)
      (JuliaLean.base.int.convert t) (fun _ => JInt.lit s 1) x ()
    (t.signed = false → x.val < 0 → IsOverflow run) ∧
    (t.signed = true → x.val < t.min → ∃ q, run = .ok q ∧ Normalized q ∧ q.num.val = -1 ∧ q.den.val = 0) ∧
    (t.max < x.val → ∃ q, run = .ok q ∧ Normalized q ∧ q.num.val = 1 ∧ q.den.val = 0) ∧
    ((t.min ≤ x.val ∧ x.val ≤ t.max) → ∃ q, run = .ok q ∧
      Normalized q ∧ q.num.val = x.val ∧ q.den.val = 1)
def extended_exact_division : Prop :=
  ∀ (t s : IntTy) (x : Rat t) (y : Rat s)
    (hx : Normalized x) (hy : Normalized y),
    let p := IntegerParameters.bits (t.promote s)
    let run := divRatRatSource (PromotionParameters.prom (.bits t s)) (dg p p) x y
    let gn : Int := Nat.gcd x.num.val.natAbs y.num.val.natAbs
    let gd : Int := Nat.gcd x.den.val.natAbs y.den.val.natAbs
    let a := x.num.val.tdiv gn
    let b := y.num.val.tdiv gn
    let c := x.den.val.tdiv gd
    let e := y.den.val.tdiv gd
    let flip := c = 0 ∧ b < 0
    let n := (if flip then -a else a)*e
    let d := c*b
    let safe := (flip → p.fits (-a)) ∧ FitsPair p n d ∧ (d < 0 → FitsPair p (-n) (-d))
    (¬ Converts (.bits t) (.bits s) p x y → IsInexact run) ∧
    (Converts (.bits t) (.bits s) p x y →
      ((gn = 0 ∨ gd = 0) → run = .error .divideError) ∧
      (gn ≠ 0 → gd ≠ 0 →
        (safe → ExactResult p run n d) ∧ (¬ safe → IsOverflow run)))
inductive Widening : IntTy → IntTy → Type → Type where
  | same (t s wt ws : IntTy) (hs : t.signed = s.signed)
      (ht : JuliaLean.base.int.widenType t = some wt)
      (hu : JuliaLean.base.int.widenType s = some ws) : Widening t s (JInt (wt.promote ws))
  | signedUnsigned (t s wt ws : IntTy) (hs : t.signed = true) (hu : s.signed = false)
      (ht : JuliaLean.base.int.widenType t = some wt)
      (hw : JuliaLean.base.int.widenType s = some ws) : Widening t s (JInt (wt.promote ws.toSigned))
  | unsignedSigned (t s wt ws : IntTy) (hs : t.signed = false) (hu : s.signed = true)
      (ht : JuliaLean.base.int.widenType t = some wt)
      (hw : JuliaLean.base.int.widenType s = some ws) : Widening t s (JInt (wt.toSigned.promote ws))
namespace Widening
def product {t s : IntTy} {W : Type} : Widening t s W → JInt t → JInt s → W
  | .same _ _ wt ws _ _ _,a,b => JuliaLean.base.int.okOf
      (JuliaLean.base.number.widemul
        (fun x => .ok (JuliaLean.base.int.widenTo wt x))
        (fun x => .ok (JuliaLean.base.int.widenTo ws x))
        (fun x y => .ok (JuliaLean.base.int.binop JuliaLean.base.int.mulSame x y)) a b)
      (by intro e h; cases h)
  | .signedUnsigned _ _ wt ws _ _ _ _,a,b =>
      JuliaLean.base.int.widemul_Signed_Unsigned
        (JuliaLean.base.int.widenTo wt) (JuliaLean.base.int.widenTo ws) a b
  | .unsignedSigned _ _ wt ws _ _ _ _,a,b =>
      JuliaLean.base.int.widemul_Unsigned_Signed
        (JuliaLean.base.int.widenTo wt) (JuliaLean.base.int.widenTo ws) a b
def less {t s : IntTy} {W : Type} : Widening t s W → W → W → Bool
  | .same .. => JuliaLean.base.int.lt
  | .signedUnsigned .. => JuliaLean.base.int.lt
  | .unsignedSigned .. => JuliaLean.base.int.lt
def le {t s : IntTy} {W : Type} : Widening t s W → W → W → Bool
  | .same .. => JuliaLean.base.int.le
  | .signedUnsigned .. => JuliaLean.base.int.le
  | .unsignedSigned .. => JuliaLean.base.int.le
def lessLeft {t s : IntTy} {W : Type} : Widening t s W → JInt t → W → Bool
  | .same .. => JuliaLean.base.int.lt
  | .signedUnsigned .. => JuliaLean.base.int.lt
  | .unsignedSigned .. => JuliaLean.base.int.lt
def lessRight {t s : IntTy} {W : Type} : Widening t s W → W → JInt s → Bool
  | .same .. => JuliaLean.base.int.lt
  | .signedUnsigned .. => JuliaLean.base.int.lt
  | .unsignedSigned .. => JuliaLean.base.int.lt
def leLeft {t s : IntTy} {W : Type} : Widening t s W → JInt t → W → Bool
  | .same .. => JuliaLean.base.int.le
  | .signedUnsigned .. => JuliaLean.base.int.le
  | .unsignedSigned .. => JuliaLean.base.int.le
def leRight {t s : IntTy} {W : Type} : Widening t s W → W → JInt s → Bool
  | .same .. => JuliaLean.base.int.le
  | .signedUnsigned .. => JuliaLean.base.int.le
  | .unsignedSigned .. => JuliaLean.base.int.le
end Widening
def native_rational_equality : Prop :=
  ∀ (t s : IntTy) (x : Rat t) (y : Rat s)
    (hx : Normalized x) (hy : Normalized y),
    eqRatSource JuliaLean.base.int.eq JuliaLean.base.int.eq x y =
      decide (compareExtended x.num.val x.den.val y.num.val y.den.val = 0)
def native_rational_order : Prop :=
  ∀ (t s : IntTy) {W : Type} (wide : Widening t s W)
    (x : Rat t) (y : Rat s) (hx : Normalized x) (hy : Normalized y),
    let c := compareExtended x.num.val x.den.val y.num.val y.den.val
    ltRatSource JuliaLean.base.int.eq JuliaLean.base.int.lt wide.product wide.product wide.less x y = decide (c < 0) ∧
    leRatSource JuliaLean.base.int.eq JuliaLean.base.int.le wide.product wide.product wide.le x y = decide (c ≤ 0)
def native_integer_equality : Prop :=
  ∀ (t s : IntTy) (x : Rat t) (n : JInt s) (hx : Normalized x),
    eqRatIntSource (fun d => JuliaLean.base.int.eq d (JInt.lit .i64 1))
      JuliaLean.base.int.eq x n = decide (x.den.val > 0 ∧ x.num.val = n.val*x.den.val)
def native_integer_order : Prop :=
  ∀ (t s : IntTy) {W V : Type}
    (wide : Widening t s W) (reverse : Widening s t V)
    (x : Rat t) (n : JInt s) (hx : Normalized x),
    let c := compareExtended x.num.val x.den.val n.val 1
    ltRatIntSource wide.product wide.lessLeft x n = decide (c < 0) ∧
    leRatIntSource wide.product wide.leLeft x n = decide (c ≤ 0) ∧
    ltIntRatSource reverse.product reverse.lessRight n x = decide (0 < c) ∧
    leIntRatSource reverse.product reverse.leRight n x = decide (0 ≤ c)
def complex_equality : Prop :=
  ∀ (t : IntTy) (z : C (Rat t)) (x : Rat t)
    (hr : Normalized z.re) (hi : Normalized z.im) (hx : Normalized x),
    let expected := z.im.num.val = 0 ∧
      compareExtended z.re.num.val z.re.den.val x.num.val x.den.val = 0
    eqComplexRatSource
      (JuliaLean.base.complex.isreal_Complex (isZeroRationalSource (jintOps t).iszero))
      cre (eqRatSource JuliaLean.base.int.eq JuliaLean.base.int.eq) z x = decide expected ∧
    eqRatComplexSource
      (JuliaLean.base.complex.isreal_Complex (isZeroRationalSource (jintOps t).iszero))
      cre (eqRatSource JuliaLean.base.int.eq JuliaLean.base.int.eq) x z = decide expected
abbrev toleranceRun (t s : IntTy) {W : Type} (wide : Widening s .i64 W)
    (o : JuliaLean.base.math.IEEEOps .f32 × JuliaLean.base.math.IEEEOps .f64)
    (showTol : JuliaLean.base.float.FV .f64 → String) (x : Rat s)
    (tol : JuliaLean.base.float.FV .f64) :=
  let f := FloatParameters.ieee .f64 o
  rationalizeRatToleranceGeneric (m := ExceptT JlError Option) (!t.signed) true
    (fun q => ltRatIntSource wide.product wide.lessLeft q (JInt.lit .i64 0))
    (fun n => JuliaLean.base.int.le (JInt.typemin t) n && JuliaLean.base.int.le n (JInt.typemax t))
    (fun d => JuliaLean.base.int.le d (JInt.typemax t))
    (fun q => some (convertRat (.bits t) (.bits s) q))
    (abstractFloat (.bits s)) JuliaLean.base.float.isfinite_IEEEFloat
    (epsilonHalf f) (fun a b => JuliaLean.base.float.le_IEEEFloat b a)
    (approx (.bits t) f f showTol) x tol inexactErrorCore
def rational_input_tolerance : Prop :=
  ∀ (t s : IntTy) {W : Type} (wide : Widening s .i64 W)
    (o : JuliaLean.base.math.IEEEOps .f32 × JuliaLean.base.math.IEEEOps .f64)
    (showTol : JuliaLean.base.float.FV .f64 → String)
    (x : Rat s) (tol : JuliaLean.base.float.FV .f64) (hx : Normalized x),
    let i := IntegerParameters.bits t
    let f := FloatParameters.ieee .f64 o
    let run := toleranceRun t s wide o showTol x tol
    (t.signed = false → x.num.val < 0 → run = some (.error (.overflowError "cannot negate unsigned number"))) ∧
    ((t.signed = false → 0 ≤ x.num.val) →
      (FitsPair i x.num.val x.den.val → ∃ q, run = some (.ok q) ∧
        Normalized q ∧ q.num.val = x.num.val ∧ q.den.val = x.den.val) ∧
      (¬ FitsPair i x.num.val x.den.val →
        ((f.isnan tol = false ∧ f.isinf tol = false ∧
          JuliaLean.base.float.le_IEEEFloat (epsilonHalf f (abstractFloat (.bits s) x)) tol = true ∧
          JuliaLean.base.float.isfinite_IEEEFloat (abstractFloat (.bits s) x) = true) →
          ∃ q, run = some (.ok q) ∧ Canonical i q ∧ rd i q > 0 ∧
            (rn i q*x.den.val-x.num.val*rd i q).natAbs*(f.ratio tol).2 ≤
              (f.ratio tol).1.toNat*(rd i q).toNat*x.den.val.toNat) ∧
        ((JuliaLean.base.float.isfinite_IEEEFloat (abstractFloat (.bits s) x) = false ∨
          JuliaLean.base.float.le_IEEEFloat (epsilonHalf f (abstractFloat (.bits s) x)) tol = false) →
          ∃ message, run = some (.error (.inexactError message)))))
abbrev FourTypes (t s : IntTy) : JuliaLean.base.promotion.JlPartial JuliaLean.base.promotion.PType :=
  JuliaLean.base.promotion.promoteTypeofRest
    (fun x : Sigma JInt => JuliaLean.base.promotion.primitivePType (.int x.1))
    JuliaLean.base.promotion.primitivePromoteTypeValue
    (⟨t,JInt.lit t 0⟩ : Sigma JInt) ⟨t,JInt.lit t 0⟩
    [⟨s,JInt.lit s 0⟩,⟨s,JInt.lit s 0⟩]
def four_type_termination : Prop :=
  ∀ (t s : IntTy),
    ∃ R, FourTypes t s = some (.ok R) ∧
      R = JuliaLean.base.promotion.primitivePType (.int (t.promote s))
def sameSignMode {t s : IntTy} (a : JInt t) (b : JInt s) (r : Rounding) :
    Jl (JInt (t.promote s)) :=
  let (a,b) := JuliaLean.base.int.promoteSameSign a b
  JuliaLean.base.div.divBitIntegerMode a b (sourceMode r)
def mixed_rounded_scalars : Prop :=
  ∀ (t s : IntTy) (signedness : t.signed = s.signed)
    (x : Rat t) (k : JInt s) (mode : Rounding) (hx : Normalized x),
    let p := IntegerParameters.bits (t.promote s)
    let qr := IntegerParameters.bits (t.promote (t.promote s))
    let ql := IntegerParameters.bits ((s.promote t).promote t)
    let g : Int := Nat.gcd x.num.val.natAbs k.val.natAbs
    let n := x.num.val.tdiv g
    let y := k.val.tdiv g
    let d := x.den.val*y
    let a := y*x.den.val
    let ri := divRationalIntegerRoundedSource (dg (.bits t) (.bits s))
      JuliaLean.base.checked.checkedMulMixedBits sameSignMode x k mode
    let ir := divIntegerRationalRoundedSource (dg (.bits s) (.bits t))
      JuliaLean.base.checked.checkedMulMixedBits sameSignMode k x mode
    (g = 0 → ri = .error .divideError ∧ ir = .error .divideError) ∧
    (g ≠ 0 → (p.fits x.den.val ∧ p.fits y) →
      (p.fits d → QuotientOutcome qr ri n d mode) ∧
      (¬ p.fits d → IsOverflow ri)) ∧
    (g ≠ 0 →
      (IntegerParameters.fits (.bits (s.promote t)) y ∧
        IntegerParameters.fits (.bits (s.promote t)) x.den.val) →
      (IntegerParameters.fits (.bits (s.promote t)) a → QuotientOutcome ql ir a n mode) ∧
      (¬ IntegerParameters.fits (.bits (s.promote t)) a → IsOverflow ir))
def homogeneous_interpolation_infinite : Prop :=
  ∀ (t : IntTy) (j d : JInt t) (a b : Rat t)
    (ha : Normalized a) (hb : Normalized b) (hd : 0 < d.val)
    (hj : 0 ≤ j.val ∧ j.val ≤ d.val),
    let i := IntegerParameters.bits t
    let m := PromotionParameters.same i
    let run := lerpiSource JuliaLean.base.int.sub
      (mulIntRatSource m.prom m.prom.promote (dg i i)) (divRatIntSource m.prom (dg i i))
      (mulIntRatSource m.prom m.prom.promote (dg i i)) (divRatIntSource m.prom (dg i i)) (add m) j d a b
    (a.den.val = 0 → j.val = d.val → run = .error .divideError) ∧
    (a.den.val = 0 → b.den.val = 0 →
      (j.val = 0 → run = .error .divideError) ∧
      (0 < j.val → j.val < d.val →
        (a.num.val = b.num.val → ExactResult i run a.num.val 0) ∧
        (a.num.val ≠ b.num.val → run = .error .divideError))) ∧
    (a.den.val = 0 → b.den.val > 0 → j.val < d.val →
      i.fits (j.val*b.num.val) → i.fits (d.val*b.den.val) →
      ExactResult i run a.num.val 0) ∧
    (a.den.val > 0 → b.den.val = 0 →
      i.fits ((d.val-j.val)*a.num.val) → i.fits (d.val*a.den.val) →
      (j.val = 0 → run = .error .divideError) ∧
      (0 < j.val → ExactResult i run b.num.val 0))

end Layer5
end JuliaLean.Proofs.base.rational
