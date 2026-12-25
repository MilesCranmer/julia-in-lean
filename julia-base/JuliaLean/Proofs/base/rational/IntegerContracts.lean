import JuliaLean.Proofs.base.rational.RoundedDivision

namespace JuliaLean.Proofs.base.rational

open JuliaLean JuliaLean.Promotion
open JuliaLean.base.rational
attribute [local instance] instDecidableEqExceptTJlErrorOption

namespace Layer3
open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
set_option maxRecDepth 4096
open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
set_option maxRecDepth 4096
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
inductive IntegerParameters : Type → Type where
  | bits (t : IntTy) : IntegerParameters (JInt t)
namespace IntegerParameters
def ops {T : Type} : IntegerParameters T → RatIntOps T
  | .bits t => jintOps t
def fits {T : Type} : IntegerParameters T → Int → Prop
  | .bits t => fun n => t.min ≤ n ∧ n ≤ t.max
def wrap {T : Type} : IntegerParameters T → Int → Int
  | .bits t => wrapInt t
def alg {T : Type} : IntegerParameters T → JuliaLean.base.intfuncs.IntegerOps T
  | .bits t => JuliaLean.base.intfuncs.bitOps t
      (fun x y => do pure (← JuliaLean.base.int.divSame x y, ← JuliaLean.base.int.remSame x y))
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
def IntegerParameters.divNat {T : Type} : IntegerParameters T → T → Nat → Jl T
  | .bits t, x, g => divideByUnsigned x (JInt.convert (t.toUnsigned.name) t.toUnsigned g)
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
def ctor {T N D : Type} (i : IntegerParameters T) (ni : IntegerParameters N)
    (di : IntegerParameters D) : N → D → (Type → (N × D) → JlError) → Jl (Rational T) :=
  match i,ni,di with
  | .bits t,.bits n,.bits d => constructSource (JInt t) (jintOps t)
      (jintOps n).iszero (jintOps d).iszero (jintOps n).signbit (jintOps d).signbit
      JuliaLean.base.float.uabs JuliaLean.base.float.uabs
      (dg (.bits n.toUnsigned) (.bits d.toUnsigned))
      (fun x => JInt.convert (t.name) t x.val) (fun x => JInt.convert (t.name) t x.val)
      (dg (.bits n) (.bits d))
      (fun x => JInt.convert (t.name) t x.val) (fun x => JInt.convert (t.name) t x.val) Prod.mk
def rational {T : Type} (i : IntegerParameters T) : T → T → Jl (Rational T) :=
  match i with
  | .bits t => rationalSameSource (jintOps t) JuliaLean.base.float.uabs
      (dg (.bits t.toUnsigned) (.bits t.toUnsigned)) (fun x => JInt.convert (t.name) t x.val)
      (dg (.bits t) (.bits t)) Prod.mk
abbrev intRat {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U) :=
  rationalIntAsSource T (fun x => i.ops.fromInt (val j x)) (fun _ => j.ops.one)
abbrev neg {T : Type} (i : IntegerParameters T) :=
  negRatSource i.ops.checkedNeg
inductive WideInteger where
  | bits (t : IntTy) (x : JInt t)
  | big (x : Int)
def WideInteger.value : WideInteger → Int | .bits _ x => x.val | .big x => x
def widenInteger {t : IntTy} (x : JInt t) : WideInteger :=
  match JuliaLean.base.int.widenType t with
  | some w => .bits w (JuliaLean.base.int.widenTo w x)
  | none => .big x.val
def signedWide : WideInteger → WideInteger
  | .bits _ x => .bits _ (JuliaLean.base.int.signed x)
  | .big x => .big x
def multiplyWide : WideInteger → WideInteger → WideInteger
  | .bits _ x,.bits _ y => .bits _ (JuliaLean.base.int.binop JuliaLean.base.int.mulSame x y)
  | x,y => .big (bigIntOps.mulWrap x.value y.value)
def widenMultiply {t s : IntTy} (x : JInt t) (y : JInt s) : WideInteger :=
  if t.signed && !s.signed then
    JuliaLean.base.int.Generic.widemul_Signed_Unsigned widenInteger widenInteger signedWide multiplyWide x y
  else if !t.signed && s.signed then
    JuliaLean.base.int.Generic.widemul_Unsigned_Signed widenInteger widenInteger signedWide multiplyWide x y
  else
    JuliaLean.base.int.okOf
      (JuliaLean.base.number.widemul (fun a => .ok (widenInteger a))
        (fun b => .ok (widenInteger b)) (fun a b => .ok (multiplyWide a b)) x y)
      (fun _ h => nomatch h)
def wide {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U) : T → U → WideInteger :=
  match i,j with | .bits _,.bits _ => widenMultiply
def lessWide : WideInteger → WideInteger → Bool
  | .bits _ x,.bits _ y => JuliaLean.base.int.lt x y
  | x,y => bigIntOps.lt x.value y.value
def leWide : WideInteger → WideInteger → Bool
  | .bits _ x,.bits _ y => JuliaLean.base.int.le x y
  | x,y => bigIntOps.le x.value y.value
def componentWide {T : Type} (i : IntegerParameters T) : T → WideInteger :=
  match i with | .bits t => fun x => .bits t x
def integerLess {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U) : T → U → Bool :=
  match i,j with | .bits _,.bits _ => JuliaLean.base.int.lt
def integerLe {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U) : T → U → Bool :=
  match i,j with | .bits _,.bits _ => JuliaLean.base.int.le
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
  | .bits t s => jintPromoteOps t s
abbrev convertRat {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U) :=
  convertRatSource T (fun x => i.ops.fromInt (val j x))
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
def divgcd_spec : Prop :=
  ∀ {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (x : T) (y : U) (h : val i x ≠ 0 ∨ val j y ≠ 0),
    ∃ a b, dg i j x y = .ok (a,b) ∧
      Nat.gcd (val i a).natAbs (val j b).natAbs = 1 ∧
      val i a * val j y = val i x * val j b ∧
      intSign (val i a) = intSign (val i x) ∧ intSign (val j b) = intSign (val j y)
def normalize_before_convert : Prop :=
  ∀ {T N D : Type} (i : IntegerParameters T)
    (ni : IntegerParameters N) (di : IntegerParameters D) (n : N) (d : D)
    (q : Rational T) (hq : Represents i q (val ni n) (val di d))
    (hd : val di d ≠ 0),
    ctor i ni di n d (inexactErrorCore "Rational") = .ok q
def checked_den_spec : Prop :=
  ∀ {T : Type} (i : IntegerParameters T) (n d : T),
    (0 ≤ val i d → ∃ q, checkedDenTypeSource T i.ops n d = .ok q ∧
      rn i q = val i n ∧ rd i q = val i d) ∧
    (val i d < 0 → i.fits (-val i d) → i.fits (-val i n) →
      ∃ q, checkedDenTypeSource T i.ops n d = .ok q ∧
        rd i q > 0 ∧ rn i q = -val i n ∧ rd i q = -val i d) ∧
    (val i d < 0 → (¬ i.fits (-val i d) ∨ ¬ i.fits (-val i n)) →
      IsOverflow (checkedDenTypeSource T i.ops n d))
def integer_construction : Prop :=
  ∀ {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (n : U) (h : i.fits (val j n)),
    ∃ q, intRat i j n = .ok q ∧ Represents i q (val j n) 1
def exact_division : Prop :=
  ∀ (t s : IntTy) (x : Rat t) (y : Rat s)
    (hx : Normalized x) (hy : Normalized y),
    let p := t.promote s
    let run := divRatRatSource (jintPromoteOps t s) (dg (.bits p) (.bits p)) x y
    let convertFits := p.min ≤ x.num.val ∧ x.num.val ≤ p.max ∧
      p.min ≤ y.num.val ∧ y.num.val ≤ p.max
    let gn : Int := Nat.gcd x.num.val.natAbs y.num.val.natAbs
    let gd : Int := Nat.gcd x.den.val.natAbs y.den.val.natAbs
    let a := x.num.val.tdiv gn
    let b := y.num.val.tdiv gn
    let c := x.den.val.tdiv gd
    let e := y.den.val.tdiv gd
    let flip := c = 0 ∧ b < 0
    let an := if flip then -a else a
    let n := an * e
    let d := c * b
    let fits := fun n : Int => p.min ≤ n ∧ n ≤ p.max
    let safe := (flip → fits (-a)) ∧ fits n ∧ fits d ∧ (d < 0 → fits (-n) ∧ fits (-d))
    (¬ convertFits → IsInexact run) ∧
    (convertFits → (gn = 0 ∨ gd = 0) → run = .error .divideError) ∧
    (convertFits → gn ≠ 0 → gd ≠ 0 →
      (safe → ∃ q, run = .ok q ∧ Normalized q ∧
        q.num.val * d = n * q.den.val ∧
        (d ≠ 0 → q.den.val > 0) ∧
        (d = 0 → q.den.val = 0 ∧ intSign q.num.val = intSign n)) ∧
      (¬ safe → IsOverflow run)) ∧
    (convertFits → x.den.val > 0 → y.den.val = 0 →
      run = .ok (unsafeRationalSameSource (JInt.lit p 0) (JInt.lit p 1)))
def inverse_spec : Prop :=
  ∀ {T : Type} (i : IntegerParameters T) (x : Rational T)
    (hx : Canonical i x),
    (rn i x = 0 → ∃ q, invRatSource i.ops x = .ok q ∧ rn i q = 1 ∧ rd i q = 0) ∧
    (rn i x ≠ 0 → i.fits (if rn i x < 0 then -rd i x else rd i x) →
      i.fits (rn i x).natAbs → ∃ q, invRatSource i.ops x = .ok q ∧
        Represents i q (rd i x) (rn i x)) ∧
    (rn i x < 0 → (¬ i.fits (-rn i x) ∨ ¬ i.fits (-rd i x)) →
      IsOverflow (invRatSource i.ops x))
def signed_negation_involution : Prop :=
  ∀ (t : IntTy) (hs : t.signed = true) (x : Rat t)
    (hx : Normalized x),
    (x.num.val = t.min → IsOverflow (negBitSignedSource hs x)) ∧
    (x.num.val ≠ t.min → (do let y ← negBitSignedSource hs x; negBitSignedSource hs y) = .ok x)
def bool_conversion : Prop :=
  ∀ {T : Type} (i : IntegerParameters T) (x : Rational T)
    (hx : Canonical i x),
    let run := boolOfRatSource
      (fun q => eqRatIntSource i.ops.isone i.ops.eq q i.ops.zero)
      (fun q => eqRatIntSource i.ops.isone i.ops.eq q i.ops.one)
      x inexactErrorCore
    (rn i x = 0 → run = .ok false) ∧
    (rn i x = rd i x → run = .ok true) ∧
    (rn i x ≠ 0 → rn i x ≠ rd i x → IsInexact run)
def integer_conversion : Prop :=
  ∀ {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (x : Rational U) (hx : Canonical j x),
    let run := intOfRatSource T i.ops.typeName (isIntegerRatSource j.ops.isone)
      (fun n => i.ops.fromInt (val j n)) x inexactErrorCore
    (rd j x = 1 → i.fits (rn j x) → ∃ n, run = .ok n ∧ val i n = rn j x) ∧
    (rd j x ≠ 1 ∨ ¬ i.fits (rn j x) → IsInexact run)
def compareExtended (n d m e : Int) : Int :=
  if d = 0 then
    if e = 0 then intCmp (intSign n) (intSign m) else intSign n
  else if e = 0 then -intSign m
  else intCmp (n*e) (m*d)
def rational_comparisons : Prop :=
  ∀ {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (x : Rational T) (y : Rational U) (hx : Canonical i x) (hy : Canonical j y),
    let cmp := compareExtended (rn i x) (rd i x) (rn j y) (rd j y)
    let less := ltRatSource (integerEq i j)
      (integerLess i j)
      (wide i j) (wide i j) lessWide
    let le := leRatSource (integerEq i j)
      (integerLe i j)
      (wide i j) (wide i j) leWide
    eqR i j x y = decide (cmp = 0) ∧
    less x y = decide (cmp < 0) ∧ le x y = decide (cmp ≤ 0) ∧
    (rd i x = 0 → rd j y = 0 →
      eqR i j x y = decide (intSign (rn i x) = intSign (rn j y))) ∧
    (rd i x > 0 → rd j y = 0 →
      less x y = decide (rn j y > 0) ∧ le x y = decide (rn j y > 0)) ∧
    (rd i x = 0 → rd j y > 0 →
      less x y = decide (rn i x < 0) ∧ le x y = decide (rn i x < 0))
def integer_comparisons : Prop :=
  ∀ {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (x : Rational T) (y : U) (hx : Canonical i x) (hd : rd i x > 0),
    eqRatIntSource i.ops.isone (integerEq i j) x y =
      decide (rn i x % rd i x = 0 ∧ rounded (rn i x) (rd i x) .down = val j y) ∧
    ltRatIntSource (wide i j) (fun a b => lessWide (componentWide i a) b) x y =
      decide (rounded (rn i x) (rd i x) .down < val j y) ∧
    ltIntRatSource (wide j i) (fun a b => lessWide a (componentWide i b)) y x =
      decide (val j y < rounded (rn i x) (rd i x) .up) ∧
    leRatIntSource (wide i j) (fun a b => leWide (componentWide i a) b) x y =
      decide (rounded (rn i x) (rd i x) .up ≤ val j y) ∧
    leIntRatSource (wide j i) (fun a b => leWide a (componentWide i b)) y x =
      decide (val j y ≤ rounded (rn i x) (rd i x) .down)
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
def roundFormat {F : Type} : FloatParameters F → Int → Nat → F
  | .ieee _ _,n,d => Fl.roundRat n d false
end FloatParameters
def FloatParameters.signbit {F : Type} : FloatParameters F → F → Bool
  | .ieee _ _,x => JuliaLean.base.float.signbit_float x
def small_float_conversion : Prop :=
  ∀ (t : IntTy) (q : Rat t)
    (hn : Normalized q) (hd : q.den.val > 0),
    (∀ h : isSmallFloat16RatComponent t = true,
      float16OfRationalSmallSource h q =
        Fl.roundRat (f := JuliaLean.base.float.FTy.f16.fmt) q.num.val q.den.val.toNat false) ∧
    (∀ h : is128RatComponent t = true,
      float16OfRational128Source h q =
        Fl.roundRat (f := JuliaLean.base.float.FTy.f16.fmt) q.num.val q.den.val.toNat false ∧
      float32OfRational128Source h q =
        Fl.roundRat (f := JuliaLean.base.float.FTy.f32.fmt) q.num.val q.den.val.toNat false)
def rationalize_integer : Prop :=
  ∀ {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (x : U)
    (hmin : i.ops.hasTypeMax = true → val i i.ops.typemin ≤ val i i.ops.typemax)
    (hminus : i.ops.isUnsignedOrBool = false → val i i.ops.minusOne = -1),
    let run := rationalizeIntegerTypedSource T i.ops (fun n => decide (val j n < 0))
      (fun n => decide (val j n < val i i.ops.typemin))
      (fun n => decide (val i i.ops.typemax < val j n))
      (fun n => i.ops.fromInt (val j n)) (fun _ => j.ops.one) x ()
    (i.ops.isUnsignedOrBool = true → val j x < 0 → IsOverflow run) ∧
    (i.ops.isUnsignedOrBool = false → i.ops.hasTypeMax = true →
      val j x < val i i.ops.typemin → ∃ q, run = .ok q ∧ rn i q = -1 ∧ rd i q = 0) ∧
    (i.ops.hasTypeMax = true → val i i.ops.typemax < val j x →
      ∃ q, run = .ok q ∧ rn i q = 1 ∧ rd i q = 0) ∧
    (i.fits (val j x) → (i.ops.hasTypeMax = false ∨
      val i i.ops.typemin ≤ val j x ∧ val j x ≤ val i i.ops.typemax) →
      ∃ q, run = .ok q ∧ Represents i q (val j x) 1)
open JuliaLean.Proofs.base.int
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas
open JuliaLean.Proofs.base.rational.ComparisonAndRoundingLemmas

/-- 1. Registry id: `rational-divgcd-coprime`. -/
theorem divgcd_spec_aux {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (x : T) (y : U) (h : val i x ≠ 0 ∨ val j y ≠ 0) :
    ∃ a b, dg i j x y = .ok (a,b) ∧
      Nat.gcd (val i a).natAbs (val j b).natAbs = 1 ∧
      val i a * val j y = val i x * val j b ∧
      intSign (val i a) = intSign (val i x) ∧ intSign (val j b) = intSign (val j y) := by
  cases i with | bits t =>
  cases j with | bits s =>
  have hgnz : (Nat.gcd x.val.natAbs y.val.natAbs : Int) ≠ 0 := by
    intro hg0
    have hgNat0 : Nat.gcd x.val.natAbs y.val.natAbs = 0 := by omega
    have ⟨hx0, hy0⟩ := Nat.gcd_eq_zero_iff.mp hgNat0
    rcases h with hx | hy
    · exact hx (Int.natAbs_eq_zero.mp hx0)
    · exact hy (Int.natAbs_eq_zero.mp hy0)
  obtain ⟨a, b, hok, _, _, _, _, hcop, _, _, hcross, hsx, hsy⟩ := (dgBits_spec x y).2 hgnz
  exact ⟨a, b, hok, hcop, hcross, hsx, hsy⟩


/-- 3. Registry id: `rational-checked-den-positive`. -/
theorem checked_den_spec_aux {T : Type} (i : IntegerParameters T) (n d : T) :
    (0 ≤ val i d → ∃ q, checkedDenTypeSource T i.ops n d = .ok q ∧
      rn i q = val i n ∧ rd i q = val i d) ∧
    (val i d < 0 → i.fits (-val i d) → i.fits (-val i n) →
      ∃ q, checkedDenTypeSource T i.ops n d = .ok q ∧
        rd i q > 0 ∧ rn i q = -val i n ∧ rd i q = -val i d) ∧
    (val i d < 0 → (¬ i.fits (-val i d) ∨ ¬ i.fits (-val i n)) →
      IsOverflow (checkedDenTypeSource T i.ops n d)) := by
  cases i with | bits t =>
  have hspec := checkedDenBits_spec (jintOps t) rfl rfl n d
  refine ⟨fun hd0 => ⟨⟨n, d⟩, hspec.1 hd0, rfl, rfl⟩,
    fun hdn hfd hfn => hspec.2.1 hdn hfd hfn,
    fun hdn hnot => hspec.2.2 hdn hnot⟩

/-- 4a. Registry id: `rational-integer-rationalize-range` (`integer_construction`). -/
theorem integer_construction_aux {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (n : U) (h : i.fits (val j n)) :
    ∃ q, intRat i j n = .ok q ∧ Represents i q (val j n) 1 := by
  cases i with | bits t =>
  cases j with | bits s =>
  change t.min ≤ n.val ∧ n.val ≤ t.max at h
  have hone_val : (JInt.lit s 1).val = 1 := by cases s <;> decide
  have hone_fit : t.min ≤ 1 ∧ 1 ≤ t.max := ⟨Int.le_trans (min_le_zero t) (by decide), one_le_max t⟩
  unfold intRat rationalIntAsSource
  simp only [IntegerParameters.ops, jintOps, val, hone_val, convert_of_fits h, convert_of_fits hone_fit,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  refine ⟨⟨⟨n.val, h⟩, ⟨1, hone_fit⟩⟩, rfl, ?_⟩
  unfold Represents Canonical
  dsimp only [rn, rd, val, IntegerParameters.ops, jintOps]
  exact ⟨⟨by decide, Nat.gcd_one_right _⟩, by omega, fun _ => by decide, fun h0 => absurd h0 (by decide)⟩

/-- 4b. Registry id: `rational-integer-rationalize-range` (`rationalize_integer`). -/
theorem rationalize_integer_aux {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (x : U)
    (hmin : i.ops.hasTypeMax = true → val i i.ops.typemin ≤ val i i.ops.typemax)
    (hminus : i.ops.isUnsignedOrBool = false → val i i.ops.minusOne = -1) :
    let run := rationalizeIntegerTypedSource T i.ops (fun n => decide (val j n < 0))
      (fun n => decide (val j n < val i i.ops.typemin))
      (fun n => decide (val i i.ops.typemax < val j n))
      (fun n => i.ops.fromInt (val j n)) (fun _ => j.ops.one) x ()
    (i.ops.isUnsignedOrBool = true → val j x < 0 → IsOverflow run) ∧
    (i.ops.isUnsignedOrBool = false → i.ops.hasTypeMax = true →
      val j x < val i i.ops.typemin → ∃ q, run = .ok q ∧ rn i q = -1 ∧ rd i q = 0) ∧
    (i.ops.hasTypeMax = true → val i i.ops.typemax < val j x →
      ∃ q, run = .ok q ∧ rn i q = 1 ∧ rd i q = 0) ∧
    (i.fits (val j x) → (i.ops.hasTypeMax = false ∨
      val i i.ops.typemin ≤ val j x ∧ val j x ≤ val i i.ops.typemax) →
      ∃ q, run = .ok q ∧ Represents i q (val j x) 1) := by
  cases i with | bits t =>
  cases j with | bits s =>
  intro run
  have hmin_val : (JInt.typemin t).val = t.min := by cases t <;> decide
  have hmax_val : (JInt.typemax t).val = t.max := by cases t <;> decide
  have hzero_val : (JInt.lit t 0).val = 0 := by cases t <;> decide
  have hone_val : (JInt.lit t 1).val = 1 := by cases t <;> decide
  have hone_s : (JInt.lit s 1).val = 1 := by cases s <;> decide
  refine ⟨fun hu hx_neg => ?_, fun hs _ hx_lt_min => ?_, fun _ hx_gt_max => ?_, fun hfit _ => ?_⟩
  · unfold run rationalizeIntegerTypedSource throwNegateUnsignedSource
    have hlt0 : decide (val (.bits s) x < 0) = true := decide_eq_true hx_neg
    simp only [hu, hlt0, Bool.and_self, ↓reduceIte]
    exact ⟨"cannot negate unsigned number", rfl⟩
  · unfold run rationalizeIntegerTypedSource
    have hlt_min : decide (val (.bits s) x < val (.bits t) (IntegerParameters.ops (.bits t)).typemin) = true :=
      decide_eq_true hx_lt_min
    have hhas : (IntegerParameters.ops (.bits t)).hasTypeMax = true := rfl
    simp only [hs, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hhas, hlt_min]
    exact ⟨_, rfl, hminus hs, hzero_val⟩
  · unfold run rationalizeIntegerTypedSource
    have hmin_le_max : val (.bits t) (IntegerParameters.ops (.bits t)).typemin ≤
        val (.bits t) (IntegerParameters.ops (.bits t)).typemax := hmin rfl
    have hnot_neg : ¬ (val (.bits s) x < 0) := by
      have : 0 ≤ val (.bits t) (IntegerParameters.ops (.bits t)).typemax := by
        change 0 ≤ (JInt.typemax t).val; rw [hmax_val]; exact zero_le_max t
      omega
    have hnot_lt_min : decide (val (.bits s) x < val (.bits t) (IntegerParameters.ops (.bits t)).typemin) = false :=
      decide_eq_false (by omega)
    have hgt_max : decide (val (.bits t) (IntegerParameters.ops (.bits t)).typemax < val (.bits s) x) = true :=
      decide_eq_true hx_gt_max
    have hlt0 : decide (val (.bits s) x < 0) = false := decide_eq_false hnot_neg
    have hhas : (IntegerParameters.ops (.bits t)).hasTypeMax = true := rfl
    simp only [hlt0, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hhas, hnot_lt_min, hgt_max]
    exact ⟨_, rfl, hone_val, hzero_val⟩
  · unfold run rationalizeIntegerTypedSource
    have hnot_lt_min : decide (val (.bits s) x < val (.bits t) (IntegerParameters.ops (.bits t)).typemin) = false := by
      apply decide_eq_false
      change ¬ (x.val < (JInt.typemin t).val)
      rw [hmin_val]; exact Int.not_lt.mpr hfit.1
    have hnot_gt_max : decide (val (.bits t) (IntegerParameters.ops (.bits t)).typemax < val (.bits s) x) = false := by
      apply decide_eq_false
      change ¬ ((JInt.typemax t).val < x.val)
      rw [hmax_val]; exact Int.not_lt.mpr hfit.2
    have hnot_u_neg : ((IntegerParameters.ops (.bits t)).isUnsignedOrBool && decide (val (.bits s) x < 0)) = false := by
      by_cases hu : t.signed = false
      · have hmin0 := min_eq_zero_of_unsigned hu
        have hfit' : t.min ≤ x.val ∧ x.val ≤ t.max := hfit
        have hnn : ¬ (x.val < 0) := by omega
        have hdec : decide (val (.bits s) x < 0) = false := decide_eq_false hnn
        rw [hdec, Bool.and_false]
      · have hs : t.signed = true := Decidable.byContradiction fun h => hu (Bool.eq_false_iff.mpr h)
        simp [IntegerParameters.ops, jintOps, hs]
    have hhas : (IntegerParameters.ops (.bits t)).hasTypeMax = true := rfl
    simp only [hnot_u_neg, Bool.false_eq_true, ↓reduceIte, hhas, hnot_lt_min, hnot_gt_max]
    exact integer_construction_aux (.bits t) (.bits s) x hfit

/-- 5. Registry id: `rational-exact-division`. -/
private theorem coprime_mul_cross {a b c e : Nat}
    (hab : Nat.gcd a b = 1) (hce : Nat.gcd c e = 1)
    (hac : Nat.gcd a c = 1) (heb : Nat.gcd e b = 1) :
    Nat.gcd (a * e) (c * b) = 1 := by
  have ha_cb : Nat.Coprime a (c * b) := Nat.Coprime.mul_right hac hab
  have he_cb : Nat.Coprime e (c * b) := Nat.Coprime.mul_right (Nat.Coprime.symm hce) heb
  exact Nat.Coprime.mul_left ha_cb he_cb

theorem exact_division_aux (t s : IntTy) (x : Rat t) (y : Rat s)
    (hx : Normalized x) (hy : Normalized y) :
    let p := t.promote s
    let run := divRatRatSource (jintPromoteOps t s) (dg (.bits p) (.bits p)) x y
    let convertFits := p.min ≤ x.num.val ∧ x.num.val ≤ p.max ∧
      p.min ≤ y.num.val ∧ y.num.val ≤ p.max
    let gn : Int := Nat.gcd x.num.val.natAbs y.num.val.natAbs
    let gd : Int := Nat.gcd x.den.val.natAbs y.den.val.natAbs
    let a := x.num.val.tdiv gn
    let b := y.num.val.tdiv gn
    let c := x.den.val.tdiv gd
    let e := y.den.val.tdiv gd
    let flip := c = 0 ∧ b < 0
    let an := if flip then -a else a
    let n := an * e
    let d := c * b
    let fits := fun n : Int => p.min ≤ n ∧ n ≤ p.max
    let safe := (flip → fits (-a)) ∧ fits n ∧ fits d ∧ (d < 0 → fits (-n) ∧ fits (-d))
    (¬ convertFits → IsInexact run) ∧
    (convertFits → (gn = 0 ∨ gd = 0) → run = .error .divideError) ∧
    (convertFits → gn ≠ 0 → gd ≠ 0 →
      (safe → ∃ q, run = .ok q ∧ Normalized q ∧
        q.num.val * d = n * q.den.val ∧
        (d ≠ 0 → q.den.val > 0) ∧
        (d = 0 → q.den.val = 0 ∧ intSign q.num.val = intSign n)) ∧
      (¬ safe → IsOverflow run)) ∧
    (convertFits → x.den.val > 0 → y.den.val = 0 →
      run = .ok (unsafeRationalSameSource (JInt.lit p 0) (JInt.lit p 1))) := by
  intro p run convertFits gn gd a b c e flip an n d fits safe
  have hxd_fit : fits x.den.val :=
    ⟨Int.le_trans (min_le_zero p) hx.1, Int.le_trans x.den.property.2 (max_le_promote_left t s)⟩
  have hyd_fit : fits y.den.val :=
    ⟨Int.le_trans (min_le_zero p) hy.1, Int.le_trans y.den.property.2 (max_le_promote_right t s)⟩
  have hprom_num : (jintPromoteOps t s).promote x.num y.num = (do
      let xp ← JInt.convert (p.name) p x.num.val
      let yp ← JInt.convert (p.name) p y.num.val
      pure (xp, yp)) := rfl
  have hprom_den : (jintPromoteOps t s).promote x.den y.den = (do
      let xp ← JInt.convert (p.name) p x.den.val
      let yp ← JInt.convert (p.name) p y.den.val
      pure (xp, yp)) := rfl
  have hdg_eq : dg (.bits p) (.bits p) = dgBits := rfl
  have hpart3 : convertFits → gn ≠ 0 → gd ≠ 0 →
      (safe → ∃ q, run = .ok q ∧ Normalized q ∧
        q.num.val * d = n * q.den.val ∧
        (d ≠ 0 → q.den.val > 0) ∧
        (d = 0 → q.den.val = 0 ∧ intSign q.num.val = intSign n)) ∧
      (¬ safe → IsOverflow run) := by
    intro ⟨hxn1, hxn2, hyn1, hyn2⟩ hgn hgd
    have hxn_fit : fits x.num.val := ⟨hxn1, hxn2⟩
    have hyn_fit : fits y.num.val := ⟨hyn1, hyn2⟩
    let xnumP : JInt p := ⟨x.num.val, hxn_fit⟩
    let ynumP : JInt p := ⟨y.num.val, hyn_fit⟩
    let xdenP : JInt p := ⟨x.den.val, hxd_fit⟩
    let ydenP : JInt p := ⟨y.den.val, hyd_fit⟩
    obtain ⟨xn, yn, hokN, hxn_v, hyn_v, hxn_abs, hyn_abs, hcopN, hmul_xn, hmul_yn, _, hsign_xn, _⟩ :=
      (dgBits_spec xnumP ynumP).2 hgn
    obtain ⟨xd, yd, hokD, hxd_v, hyd_v, hxd_abs, hyd_abs, hcopD, hmul_xd, hmul_yd, _, _, _⟩ :=
      (dgBits_spec xdenP ydenP).2 hgd
    have hxn_a : xn.val = a := hxn_v
    have hyn_b : yn.val = b := hyn_v
    have hxd_c : xd.val = c := hxd_v
    have hyd_e : yd.val = e := hyd_v
    have hc_nn : 0 ≤ c := by
      have h1 := tdiv_between x.den.val gd (Decidable.byContradiction fun h => hgd (by dsimp [gd]; omega))
      exact (h1.1 hx.1).1
    have he_nn : 0 ≤ e := by
      have h1 := tdiv_between y.den.val gd (Decidable.byContradiction fun h => hgd (by dsimp [gd]; omega))
      exact (h1.1 hy.1).1
    have hflip_bool : ((jintOps p).iszero xd && (jintOps p).signbit yn) = decide flip := by
      simp only [jintOps, hxd_c, hyn_b, flip, Bool.and_eq_decide, beq_iff_eq, decide_eq_true_eq]
    unfold run divRatRatSource
    rw [hprom_num, hprom_den, hdg_eq, convert_of_fits hxn_fit, convert_of_fits hyn_fit,
        convert_of_fits hxd_fit, convert_of_fits hyd_fit]
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [hokN, hokD]
    dsimp only
    have hjoin :
        (if ((jintPromoteOps t s).opsP.iszero xd && (jintPromoteOps t s).opsP.signbit yn) = true then
          Except.bind ((jintPromoteOps t s).opsP.checkedNeg xn) fun v =>
            Except.bind ((jintPromoteOps t s).opsP.checkedMul v yd) fun v_1 =>
              Except.bind ((jintPromoteOps t s).opsP.checkedMul xd yn) fun v_2 =>
                checkedDenSameSource (jintPromoteOps t s).opsP v_1 v_2
        else
          Except.bind ((jintPromoteOps t s).opsP.checkedMul xn yd) fun v_1 =>
            Except.bind ((jintPromoteOps t s).opsP.checkedMul xd yn) fun v_2 =>
              checkedDenSameSource (jintPromoteOps t s).opsP v_1 v_2) =
        Except.bind (if decide flip then (jintOps p).checkedNeg xn else Except.ok xn) (fun v =>
          Except.bind (JuliaLean.base.checked.checkedMulBits v yd) fun v_1 =>
            Except.bind (JuliaLean.base.checked.checkedMulBits xd yn) fun v_2 =>
              checkedDenSameSource (jintOps p) v_1 v_2) := by
      by_cases hf : flip
      · have htrue : ((jintPromoteOps t s).opsP.iszero xd && (jintPromoteOps t s).opsP.signbit yn) = true := by
          dsimp only [jintPromoteOps]; rw [hflip_bool, decide_eq_true hf]
        rw [htrue, if_pos rfl, decide_eq_true hf, if_pos rfl]; rfl
      · have hfalse : ((jintPromoteOps t s).opsP.iszero xd && (jintPromoteOps t s).opsP.signbit yn) = false := by
          dsimp only [jintPromoteOps]; rw [hflip_bool, decide_eq_false hf]
        rw [hfalse, if_neg Bool.false_ne_true, decide_eq_false hf, if_neg Bool.false_ne_true]; rfl
    dsimp only [Except.bind] at hjoin
    rw [hjoin]
    have hneg_xn := JuliaLean.Proofs.base.checked.negExact p xn
    unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at hneg_xn
    rw [hxn_a] at hneg_xn
    have hstep1 : (if flip → fits (-a) then
        ∃ xn' : JInt p, (if decide flip then (jintOps p).checkedNeg xn else .ok xn) = .ok xn' ∧ xn'.val = an
      else IsOverflow (if decide flip then (jintOps p).checkedNeg xn else .ok xn)) := by
      by_cases hf : flip
      · by_cases hfa : fits (-a)
        · have himp : flip → fits (-a) := fun _ => hfa
          rw [if_pos himp, decide_eq_true hf, if_pos rfl]
          have hfa' : p.min ≤ -a ∧ -a ≤ p.max := hfa
          rw [if_pos hfa'] at hneg_xn
          obtain ⟨z, hz_ok, hz_val⟩ := hneg_xn
          exact ⟨z, hz_ok, by dsimp [an]; rw [if_pos hf]; exact hz_val⟩
        · have himp : ¬ (flip → fits (-a)) := fun h => hfa (h hf)
          rw [if_neg himp, decide_eq_true hf, if_pos rfl]
          have hfa' : ¬ (p.min ≤ -a ∧ -a ≤ p.max) := hfa
          rw [if_neg hfa'] at hneg_xn
          cases hcall : (jintOps p).checkedNeg xn with
          | ok _ =>
            change JuliaLean.base.checked.checkedNegBits xn = _ at hcall
            rw [hcall] at hneg_xn; contradiction
          | error err =>
            change JuliaLean.base.checked.checkedNegBits xn = _ at hcall
            rw [hcall] at hneg_xn
            cases err <;> first | contradiction | exact ⟨_, rfl⟩
      · have himp : flip → fits (-a) := fun h => absurd h hf
        rw [if_pos himp, decide_eq_false hf, if_neg Bool.false_ne_true]
        exact ⟨xn, rfl, by dsimp [an]; rw [if_neg hf]; exact hxn_a⟩
    by_cases hfa : flip → fits (-a)
    · rw [if_pos hfa] at hstep1
      obtain ⟨xn', hxn'_ok, hxn'_val⟩ := hstep1
      rw [hxn'_ok]
      dsimp only
      have hmul_n := JuliaLean.Proofs.base.checked.mulExact p xn' yd
      have hmul_d := JuliaLean.Proofs.base.checked.mulExact p xd yn
      unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at hmul_n hmul_d
      rw [hxn'_val, hyd_e] at hmul_n
      rw [hxd_c, hyn_b] at hmul_d
      by_cases hfn : fits n
      · have hfn' : p.min ≤ an * e ∧ an * e ≤ p.max := hfn
        rw [if_pos hfn'] at hmul_n
        obtain ⟨numP, hnumP_ok, hnumP_val⟩ := hmul_n
        rw [hnumP_ok]
        dsimp only
        by_cases hfd : fits d
        · have hfd' : p.min ≤ c * b ∧ c * b ≤ p.max := hfd
          rw [if_pos hfd'] at hmul_d
          obtain ⟨denP, hdenP_ok, hdenP_val⟩ := hmul_d
          rw [hdenP_ok]
          dsimp only [checkedDenSameSource]
          have hcd := checkedDenBits_spec (jintOps p) rfl rfl numP denP
          rw [hnumP_val, hdenP_val] at hcd
          have hcop_nd : Nat.gcd n.natAbs d.natAbs = 1 := by
            have han_abs : an.natAbs = a.natAbs := by
              dsimp [an]; split <;> simp [Int.natAbs_neg]
            have hn_abs : n.natAbs = a.natAbs * e.natAbs := by
              dsimp [n]; rw [Int.natAbs_mul, han_abs]
            have hd_abs : d.natAbs = c.natAbs * b.natAbs := by
              dsimp [d]; rw [Int.natAbs_mul]
            rw [hn_abs, hd_abs, ← hxn_a, ← hyn_b, ← hxd_c, ← hyd_e]
            have hac : Nat.gcd xn.val.natAbs xd.val.natAbs = 1 :=
              (Nat.Coprime.coprime_dvd_left (by rw [hxn_abs]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) hx.2).coprime_dvd_right
                (by rw [hxd_abs]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
            have heb : Nat.gcd yd.val.natAbs yn.val.natAbs = 1 :=
              (Nat.Coprime.coprime_dvd_left (by rw [hyd_abs]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)) (Nat.Coprime.symm hy.2)).coprime_dvd_right
                (by rw [hyn_abs]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
            exact coprime_mul_cross hcopN hcopD hac heb
          by_cases hd_lt : d < 0
          · refine ⟨fun hsafe => ?_, fun hnot_safe => ?_⟩
            · obtain ⟨hfn_neg, hfd_neg⟩ := hsafe.2.2.2 hd_lt
              obtain ⟨q, hq_ok, hq_den_pos, hq_num, hq_den⟩ := hcd.2.1 hd_lt hfd_neg hfn_neg
              refine ⟨q, hq_ok, ⟨by omega, ?_⟩, ?_, fun _ => hq_den_pos, fun hd0 => absurd hd0 (by omega)⟩
              · rw [hq_num, hq_den, Int.natAbs_neg, Int.natAbs_neg]; exact hcop_nd
              · rw [hq_num, hq_den, Int.neg_mul, Int.mul_neg]
            · apply hcd.2.2 hd_lt
              by_cases h1 : fits (-d)
              · exact Or.inr (fun h2 => hnot_safe ⟨hfa, hfn, hfd, fun _ => ⟨h2, h1⟩⟩)
              · exact Or.inl h1
          · have hd_nn : 0 ≤ d := by omega
            have hsafe_all : safe := ⟨hfa, hfn, hfd, fun hlt => absurd hlt hd_lt⟩
            refine ⟨fun _ => ?_, fun hnot => absurd hsafe_all hnot⟩
            refine ⟨⟨numP, denP⟩, hcd.1 hd_nn, ⟨by rw [hdenP_val]; exact hd_nn, ?_⟩,
              by rw [hnumP_val, hdenP_val],
              fun hd_nz => by rw [hdenP_val]; omega,
              fun hd0 => ⟨by rw [hdenP_val]; exact hd0, by rw [hnumP_val]⟩⟩
            rw [hnumP_val, hdenP_val]; exact hcop_nd
        · have hfd' : ¬ (p.min ≤ c * b ∧ c * b ≤ p.max) := hfd
          rw [if_neg hfd'] at hmul_d
          have hnot_safe : ¬ safe := fun hs => hfd hs.2.2.1
          refine ⟨fun hs => absurd hs hnot_safe, fun _ => ?_⟩
          cases hcall : JuliaLean.base.checked.checkedMulBits xd yn with
          | ok _ => rw [hcall] at hmul_d; contradiction
          | error err =>
            rw [hcall] at hmul_d
            cases err <;> first | contradiction | exact ⟨_, rfl⟩
      · have hfn' : ¬ (p.min ≤ an * e ∧ an * e ≤ p.max) := hfn
        rw [if_neg hfn'] at hmul_n
        have hnot_safe : ¬ safe := fun hs => hfn hs.2.1
        refine ⟨fun hs => absurd hs hnot_safe, fun _ => ?_⟩
        cases hcall : JuliaLean.base.checked.checkedMulBits xn' yd with
        | ok _ => rw [hcall] at hmul_n; contradiction
        | error err =>
          rw [hcall] at hmul_n
          cases err <;> first | contradiction | exact ⟨_, rfl⟩
    · rw [if_neg hfa] at hstep1
      have hnot_safe : ¬ safe := fun hs => hfa hs.1
      obtain ⟨msg, herr_neg⟩ := hstep1
      rw [herr_neg]
      exact ⟨fun hs => absurd hs hnot_safe, fun _ => ⟨msg, rfl⟩⟩
  refine ⟨fun hnot_cv => ?_, fun hcv hzero => ?_, hpart3, fun hcv hxd_pos hyd0 => ?_⟩
  · unfold run divRatRatSource
    rw [hprom_num]
    dsimp only [Bind.bind, Except.bind]
    by_cases hxn : fits x.num.val
    · have hyn : ¬ fits y.num.val := fun hyf => hnot_cv ⟨hxn.1, hxn.2, hyf.1, hyf.2⟩
      rw [convert_of_fits hxn, convert_of_not_fits hyn]
      exact ⟨p.name, rfl⟩
    · rw [convert_of_not_fits hxn]
      exact ⟨p.name, rfl⟩
  · rcases hcv with ⟨hxn1, hxn2, hyn1, hyn2⟩
    have hxn_fit : fits x.num.val := ⟨hxn1, hxn2⟩
    have hyn_fit : fits y.num.val := ⟨hyn1, hyn2⟩
    unfold run divRatRatSource
    rw [hprom_num, hprom_den, hdg_eq, convert_of_fits hxn_fit, convert_of_fits hyn_fit,
        convert_of_fits hxd_fit, convert_of_fits hyd_fit]
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    let xnumP : JInt p := ⟨x.num.val, hxn_fit⟩
    let ynumP : JInt p := ⟨y.num.val, hyn_fit⟩
    let xdenP : JInt p := ⟨x.den.val, hxd_fit⟩
    let ydenP : JInt p := ⟨y.den.val, hyd_fit⟩
    have hdgN := dgBits_spec xnumP ynumP
    have hdgD := dgBits_spec xdenP ydenP
    rcases hzero with hgn0 | hgd0
    · rw [hdgN.1 hgn0]
    · by_cases hgn0 : gn = 0
      · rw [hdgN.1 hgn0]
      · obtain ⟨xn, yn, hokN, _, _, _, _, _, _, _, _, _, _⟩ := hdgN.2 hgn0
        rw [hokN]; dsimp only
        rw [hdgD.1 hgd0]
  · have hyn_ext := (normalized_extremes_full hy).2 hyd0
    have hgn1 : gn = 1 := by
      dsimp [gn]; rw [hyn_ext.1, Nat.gcd_one_right]; rfl
    have hgd_eq : gd = x.den.val := by
      dsimp [gd]; rw [hyd0, Int.natAbs_zero, Nat.gcd_zero_right]
      exact Int.natAbs_of_nonneg (Int.le_of_lt hxd_pos)
    have hc1 : c = 1 := by
      dsimp [c]; rw [hgd_eq, Int.tdiv_eq_ediv_of_nonneg (Int.le_of_lt hxd_pos)]; exact Int.ediv_self (Int.ne_of_gt hxd_pos)
    have he0 : e = 0 := by
      dsimp [e]; rw [hyd0, Int.zero_tdiv]
    have hb_eq : b = y.num.val := by
      dsimp [b]; rw [hgn1, Int.tdiv_one]
    have hn0 : n = 0 := by dsimp [n]; rw [he0, Int.mul_zero]
    have hd_eq : d = y.num.val := by dsimp [d]; rw [hc1, hb_eq, Int.one_mul]
    have hflip_false : ¬ flip := fun ⟨hc0, _⟩ => absurd (hc0.symm.trans hc1) (by decide)
    have hfit0 : fits 0 := ⟨min_le_zero p, zero_le_max p⟩
    have hfit1 : fits 1 := ⟨Int.le_trans (min_le_zero p) (by decide), one_le_max p⟩
    have hsafe : safe := by
      refine ⟨fun hf => absurd hf hflip_false, by rw [hn0]; exact hfit0,
        by rw [hd_eq]; exact ⟨hcv.2.2.1, hcv.2.2.2⟩, fun hd_lt => ?_⟩
      have hy_neg1 : y.num.val = -1 := by
        rcases hyn_ext.2 with h1 | h1
        · omega
        · exact h1
      rw [hn0, hd_eq, hy_neg1, Int.neg_zero, Int.neg_neg]
      exact ⟨hfit0, hfit1⟩
    obtain ⟨q, hq_ok, hq_norm, hq_cross, hq_den_pos, _⟩ :=
      (hpart3 hcv (by rw [hgn1]; decide) (by rw [hgd_eq]; exact Int.ne_of_gt hxd_pos)).1 hsafe
    rw [hq_ok]
    congr 1
    have hd_nz : d ≠ 0 := by rw [hd_eq]; rcases hyn_ext.2 with h1 | h1 <;> omega
    have hqd_pos : 0 < q.den.val := hq_den_pos hd_nz
    have hqn0 : q.num.val = 0 := by
      rw [hn0, Int.zero_mul] at hq_cross
      exact (Int.mul_eq_zero.mp hq_cross).resolve_right hd_nz
    have hqd1 : q.den.val = 1 := (normalized_extremes_full hq_norm).1 hqn0
    ext
    · rw [hqn0]; exact (lit_of_fits hfit0).symm
    · rw [hqd1]; exact (lit_of_fits hfit1).symm

/-- 6. Registry id: `rational-inverse-zero-infinity`. -/
theorem inverse_spec_aux {T : Type} (i : IntegerParameters T) (x : Rational T)
    (hx : Canonical i x) :
    (rn i x = 0 → ∃ q, invRatSource i.ops x = .ok q ∧ rn i q = 1 ∧ rd i q = 0) ∧
    (rn i x ≠ 0 → i.fits (if rn i x < 0 then -rd i x else rd i x) →
      i.fits (rn i x).natAbs → ∃ q, invRatSource i.ops x = .ok q ∧
        Represents i q (rd i x) (rn i x)) ∧
    (rn i x < 0 → (¬ i.fits (-rn i x) ∨ ¬ i.fits (-rd i x)) →
      IsOverflow (invRatSource i.ops x)) := by
  cases i with | bits t =>
  unfold invRatSource checkedDenSameSource
  have hcd := checkedDenBits_spec (jintOps t) rfl rfl x.den x.num
  have hnorm : Normalized x := hx
  refine ⟨fun hn0 => ?_, fun hnz hfit_d hfit_n => ?_, fun hn_lt hnot => ?_⟩
  · change x.num.val = 0 at hn0
    have hd1 : x.den.val = 1 := (normalized_extremes_full hnorm).1 hn0
    have hok := hcd.1 (by omega)
    exact ⟨⟨x.den, x.num⟩, hok, hd1, hn0⟩
  · by_cases hn_lt : x.num.val < 0
    · change (IntegerParameters.bits t).fits (if x.num.val < 0 then -x.den.val else x.den.val) at hfit_d
      rw [if_pos hn_lt] at hfit_d
      have hfit_neg_n : t.min ≤ -x.num.val ∧ -x.num.val ≤ t.max := by
        have habs : (x.num.val.natAbs : Int) = -x.num.val := Int.ofNat_natAbs_of_nonpos (by omega)
        rw [← habs]; exact hfit_n
      obtain ⟨q, hq_ok, hq_den_pos, hq_num, hq_den⟩ := hcd.2.1 hn_lt hfit_neg_n hfit_d
      refine ⟨q, hq_ok, ⟨⟨Int.le_of_lt hq_den_pos, ?_⟩,
        by change q.num.val * x.num.val = x.den.val * q.den.val; rw [hq_num, hq_den, Int.neg_mul, Int.mul_neg],
        fun _ => hq_den_pos, fun h => absurd h hnz⟩⟩
      change Nat.gcd q.num.val.natAbs q.den.val.natAbs = 1
      rw [hq_num, hq_den, Int.natAbs_neg, Int.natAbs_neg, Nat.gcd_comm]
      exact hx.2
    · change x.num.val ≠ 0 at hnz
      have hn_pos : 0 < x.num.val := by omega
      have hok := hcd.1 (Int.le_of_lt hn_pos)
      refine ⟨⟨x.den, x.num⟩, hok, ⟨⟨Int.le_of_lt hn_pos, ?_⟩,
        rfl,
        fun _ => hn_pos, fun h => absurd h hnz⟩⟩
      change Nat.gcd x.den.val.natAbs x.num.val.natAbs = 1
      rw [Nat.gcd_comm]; exact hx.2
  · exact hcd.2.2 hn_lt hnot

/-- 7. Registry id: `rational-numerator-typemin-overflow`. -/
theorem signed_negation_involution_aux (t : IntTy) (hs : t.signed = true) (x : Rat t)
    (_hx : Normalized x) :
    (x.num.val = t.min → IsOverflow (negBitSignedSource hs x)) ∧
    (x.num.val ≠ t.min → (do let y ← negBitSignedSource hs x; negBitSignedSource hs y) = .ok x) := by
  have hmin_val : (JInt.typemin t).val = t.min := by cases t <;> decide
  refine ⟨fun hmin => ?_, fun hne => ?_⟩
  · unfold negBitSignedSource
    have heq : (x.num == JInt.typemin t) = true := by
      rw [beq_iff_eq]; exact Subtype.ext (hmin.trans hmin_val.symm)
    simp [heq, throwNumeratorTypeminSource, IsOverflow]
  · unfold negBitSignedSource
    have hne1 : (x.num == JInt.typemin t) = false := by
      rw [beq_eq_false_iff_ne]
      intro h; apply hne; rw [h, hmin_val]
    have hneg_fits : t.min ≤ -x.num.val ∧ -x.num.val ≤ t.max := by
      have hx_prop := x.num.property
      have hmin_eq := max_lt_neg_min_of_signed hs
      omega
    have hneg_val : (-x.num).val = -x.num.val := by
      change wrapInt t (-x.num.val) = -x.num.val
      exact wrapInt_of_inRange t _ hneg_fits
    have hne2 : ((-x.num) == JInt.typemin t) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      have hv : (-x.num).val = t.min := by rw [h, hmin_val]
      have hx_prop := x.num.property
      have hmin_eq := max_lt_neg_min_of_signed hs
      omega
    have hneg_neg : -(-x.num) = x.num := by
      apply Subtype.ext
      change wrapInt t (-(-x.num).val) = x.num.val
      rw [hneg_val, Int.neg_neg, wrapInt_val]
    simp [hne1, hne2, hneg_neg, Bind.bind, Except.bind, Pure.pure, Except.pure]
/-- 8. Registry id: `rational-bool-conversion`. -/
theorem bool_conversion_aux {T : Type} (i : IntegerParameters T) (x : Rational T)
    (hx : Canonical i x) :
    let run := boolOfRatSource
      (fun q => eqRatIntSource i.ops.isone i.ops.eq q i.ops.zero)
      (fun q => eqRatIntSource i.ops.isone i.ops.eq q i.ops.one)
      x inexactErrorCore
    (rn i x = 0 → run = .ok false) ∧
    (rn i x = rd i x → run = .ok true) ∧
    (rn i x ≠ 0 → rn i x ≠ rd i x → IsInexact run) := by
  cases i with | bits t =>
  intro run
  have hnorm : Normalized x := hx
  have h0_val : (JInt.lit t 0).val = 0 := by cases t <;> decide
  have h1_val : (JInt.lit t 1).val = 1 := by cases t <;> decide
  have heq0 : eqRatIntSource (jintOps t).isone (jintOps t).eq x (jintOps t).zero =
      decide (x.num.val = 0) := by
    unfold eqRatIntSource eqRatIntMethod bwand jintOps Bind.bind Id.instMonad
    dsimp only
    rw [h0_val]
    by_cases hn0 : x.num.val = 0
    · have hd1 : x.den.val = 1 := (normalized_extremes_full hnorm).1 hn0
      simp [hn0, hd1]
    · simp [hn0]
  have heq1 : eqRatIntSource (jintOps t).isone (jintOps t).eq x (jintOps t).one =
      decide (x.num.val = x.den.val) := by
    unfold eqRatIntSource eqRatIntMethod bwand jintOps Bind.bind Id.instMonad
    dsimp only
    rw [h1_val]
    by_cases hnd : x.num.val = x.den.val
    · have hd1 : x.den.val = 1 := by
        have hg := hnorm.2
        rw [hnd, Nat.gcd_self] at hg
        have := hnorm.1
        omega
      simp [hnd, hd1]
    · by_cases hd1 : x.den.val = 1
      · have hn1 : x.num.val ≠ 1 := by omega
        simp [hd1, hn1, hnd]
      · simp [hd1, hnd]
  unfold run boolOfRatSource
  simp only [IntegerParameters.ops, heq0, heq1]
  dsimp only [rn, rd, val, IntegerParameters.ops, jintOps]
  refine ⟨fun hn0 => by simp [hn0], fun hnd => ?_, fun hn0 hnd => ⟨"Bool", by simp [hn0, hnd]⟩⟩
  have hn0 : x.num.val ≠ 0 := by
    intro h0
    have hd1 := (normalized_extremes_full hnorm).1 h0
    omega
  rw [decide_eq_false hn0, if_neg Bool.false_ne_true, decide_eq_true hnd, if_pos rfl]

/-- 9. Registry id: `rational-integer-conversion`. -/
theorem integer_conversion_aux {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (x : Rational U) (_hx : Canonical j x) :
    let run := intOfRatSource T i.ops.typeName (isIntegerRatSource j.ops.isone)
      (fun n => i.ops.fromInt (val j n)) x inexactErrorCore
    (rd j x = 1 → i.fits (rn j x) → ∃ n, run = .ok n ∧ val i n = rn j x) ∧
    (rd j x ≠ 1 ∨ ¬ i.fits (rn j x) → IsInexact run) := by
  cases i with | bits t =>
  cases j with | bits s =>
  intro run
  have hrun_eq : run = (if x.den.val == 1 then JInt.convert (t.name) t x.num.val else .error (.inexactError t.name)) := rfl
  rw [hrun_eq]
  refine ⟨fun hd1 hfit => ?_, fun hbad => ?_⟩
  · change t.min ≤ x.num.val ∧ x.num.val ≤ t.max at hfit
    have hd1' : (x.den.val == 1) = true := beq_iff_eq.mpr hd1
    rw [hd1', if_pos rfl, convert_of_fits hfit]
    exact ⟨⟨x.num.val, hfit⟩, rfl, rfl⟩
  · by_cases hd1 : x.den.val = 1
    · have hnot_fit : ¬ (t.min ≤ x.num.val ∧ x.num.val ≤ t.max) :=
        hbad.resolve_left (fun h => h hd1)
      have hd1' : (x.den.val == 1) = true := beq_iff_eq.mpr hd1
      rw [hd1', if_pos rfl, convert_of_not_fits hnot_fit]
      exact ⟨t.name, rfl⟩
    · have hd1' : (x.den.val == 1) = false := beq_eq_false_iff_ne.mpr hd1
      rw [hd1', if_neg Bool.false_ne_true]
      exact ⟨t.name, rfl⟩
/-- 10. Registry id: `rational-rational-comparisons`. -/
private theorem widenMultiply_value {t s : IntTy} (x : JInt t) (y : JInt s) :
    (widenMultiply x y).value = x.val * y.val := by
  unfold widenMultiply
  by_cases hts : t.signed && !s.signed
  · simp only [hts, ↓reduceIte, JuliaLean.base.int.Generic.widemul_Signed_Unsigned]
    obtain ⟨hs, hu⟩ : t.signed = true ∧ s.signed = false := by
      cases h1 : t.signed <;> cases h2 : s.signed <;> simp_all
    cases ht : JuliaLean.base.int.widenType t with
    | none =>
      cases hw : JuliaLean.base.int.widenType s <;>
        simp [widenInteger, ht, hw, signedWide, multiplyWide, WideInteger.value, bigIntOps]
      · rw [signed_val, widenTo_val]
        have hy := y.property
        cases s <;>
          simp only [JuliaLean.base.int.widenType, JuliaLean.base.int.widen_UInt8,
            JuliaLean.base.int.widen_UInt16, JuliaLean.base.int.widen_UInt32,
            JuliaLean.base.int.widen_UInt64, Option.some.injEq, reduceCtorEq] at hw
        all_goals (try contradiction)
        all_goals (subst hw; rw [wrapInt_of_inRange _ y.val (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hy ⊢; omega), wrapInt_of_inRange _ y.val (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, IntTy.toSigned] at hy ⊢; omega)])
    | some wt =>
      cases hw : JuliaLean.base.int.widenType s with
      | none =>
        simp [widenInteger, ht, hw, signedWide, multiplyWide, WideInteger.value, bigIntOps]
        rw [widenTo_val]
        have hx := x.property
        cases t <;>
          simp only [JuliaLean.base.int.widenType, JuliaLean.base.int.widen_Int8,
            JuliaLean.base.int.widen_Int16, JuliaLean.base.int.widen_Int32,
            JuliaLean.base.int.widen_Int64, Option.some.injEq, reduceCtorEq] at ht
        all_goals (try contradiction)
        all_goals (subst ht; rw [wrapInt_of_inRange _ x.val (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hx ⊢; omega)])
      | some ws =>
        simp only [widenInteger, ht, hw, signedWide, multiplyWide, WideInteger.value]
        exact widening_product_val (.signedUnsigned t s wt ws hs hu ht hw) x y
  · simp only [hts, Bool.false_eq_true, ↓reduceIte]
    by_cases hus : !t.signed && s.signed
    · simp only [hus, ↓reduceIte, JuliaLean.base.int.Generic.widemul_Unsigned_Signed]
      obtain ⟨hu, hs⟩ : t.signed = false ∧ s.signed = true := by
        cases h1 : t.signed <;> cases h2 : s.signed <;> simp_all
      cases ht : JuliaLean.base.int.widenType t with
      | none =>
        cases hw : JuliaLean.base.int.widenType s <;>
          simp [widenInteger, ht, hw, signedWide, multiplyWide, WideInteger.value, bigIntOps]
        · rw [widenTo_val]
          have hy := y.property
          cases s <;>
            simp only [JuliaLean.base.int.widenType, JuliaLean.base.int.widen_Int8,
              JuliaLean.base.int.widen_Int16, JuliaLean.base.int.widen_Int32,
              JuliaLean.base.int.widen_Int64, Option.some.injEq, reduceCtorEq] at hw
          all_goals (try contradiction)
          all_goals (subst hw; rw [wrapInt_of_inRange _ y.val (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hy ⊢; omega)])
      | some wt =>
        cases hw : JuliaLean.base.int.widenType s with
        | none =>
          simp [widenInteger, ht, hw, signedWide, multiplyWide, WideInteger.value, bigIntOps]
          rw [signed_val, widenTo_val]
          have hx := x.property
          cases t <;>
            simp only [JuliaLean.base.int.widenType, JuliaLean.base.int.widen_UInt8,
              JuliaLean.base.int.widen_UInt16, JuliaLean.base.int.widen_UInt32,
              JuliaLean.base.int.widen_UInt64, Option.some.injEq, reduceCtorEq] at ht
          all_goals (try contradiction)
          all_goals (subst ht; rw [wrapInt_of_inRange _ x.val (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hx ⊢; omega), wrapInt_of_inRange _ x.val (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, IntTy.toSigned] at hx ⊢; omega)])
        | some ws =>
          simp only [widenInteger, ht, hw, signedWide, multiplyWide, WideInteger.value]
          exact widening_product_val (.unsignedSigned t s wt ws hu hs ht hw) x y
    · simp only [hus, Bool.false_eq_true, ↓reduceIte]
      have hsame : t.signed = s.signed := by
        cases h1 : t.signed <;> cases h2 : s.signed <;> simp_all
      cases ht : JuliaLean.base.int.widenType t with
      | none =>
        cases hw : JuliaLean.base.int.widenType s <;>
          simp [JuliaLean.base.number.widemul, widenInteger, ht, hw, multiplyWide,
            WideInteger.value, bigIntOps, okOf_eq rfl, Bind.bind, Except.bind, Pure.pure, Except.pure]
        · rw [widenTo_val]
          have hy := y.property
          cases s <;>
            simp only [JuliaLean.base.int.widenType, JuliaLean.base.int.widen_Int8,
              JuliaLean.base.int.widen_Int16, JuliaLean.base.int.widen_Int32,
              JuliaLean.base.int.widen_Int64, JuliaLean.base.int.widen_UInt8,
              JuliaLean.base.int.widen_UInt16, JuliaLean.base.int.widen_UInt32,
              JuliaLean.base.int.widen_UInt64, Option.some.injEq, reduceCtorEq] at hw
          all_goals (try contradiction)
          all_goals (subst hw; rw [wrapInt_of_inRange _ y.val (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hy ⊢; omega)])
      | some wt =>
        cases hw : JuliaLean.base.int.widenType s with
        | none =>
          simp [JuliaLean.base.number.widemul, widenInteger, ht, hw, multiplyWide,
            WideInteger.value, bigIntOps, okOf_eq rfl, Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [widenTo_val]
          have hx := x.property
          cases t <;>
            simp only [JuliaLean.base.int.widenType, JuliaLean.base.int.widen_Int8,
              JuliaLean.base.int.widen_Int16, JuliaLean.base.int.widen_Int32,
              JuliaLean.base.int.widen_Int64, JuliaLean.base.int.widen_UInt8,
              JuliaLean.base.int.widen_UInt16, JuliaLean.base.int.widen_UInt32,
              JuliaLean.base.int.widen_UInt64, Option.some.injEq, reduceCtorEq] at ht
          all_goals (try contradiction)
          all_goals (subst ht; rw [wrapInt_of_inRange _ x.val (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hx ⊢; omega)])
        | some ws =>
          have h := widening_product_val (.same t s wt ws hsame ht hw) x y
          simpa [Widening.product, Widening.val, JuliaLean.base.number.widemul,
            widenInteger, ht, hw, multiplyWide, WideInteger.value, okOf_eq rfl,
            Bind.bind, Except.bind, Pure.pure, Except.pure] using h

private theorem lessWide_eq (a b : WideInteger) :
    lessWide a b = decide (a.value < b.value) := by
  cases a <;> cases b <;> simp [lessWide, WideInteger.value, bigIntOps, lt_eq] <;> congr

private theorem leWide_eq (a b : WideInteger) :
    leWide a b = decide (a.value ≤ b.value) := by
  cases a <;> cases b <;> simp [leWide, WideInteger.value, bigIntOps, le_eq] <;> congr
theorem rational_comparisons_aux {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (x : Rational T) (y : Rational U) (hx : Canonical i x) (hy : Canonical j y) :
    let cmp := compareExtended (rn i x) (rd i x) (rn j y) (rd j y)
    let less := ltRatSource (integerEq i j)
      (integerLess i j)
      (wide i j) (wide i j) lessWide
    let le := leRatSource (integerEq i j)
      (integerLe i j)
      (wide i j) (wide i j) leWide
    eqR i j x y = decide (cmp = 0) ∧
    less x y = decide (cmp < 0) ∧ le x y = decide (cmp ≤ 0) ∧
    (rd i x = 0 → rd j y = 0 →
      eqR i j x y = decide (intSign (rn i x) = intSign (rn j y))) ∧
    (rd i x > 0 → rd j y = 0 →
      less x y = decide (rn j y > 0) ∧ le x y = decide (rn j y > 0)) ∧
    (rd i x = 0 → rd j y > 0 →
      less x y = decide (rn i x < 0) ∧ le x y = decide (rn i x < 0)) := by
  cases i with | bits t =>
  cases j with | bits s =>
  intro cmp less le
  have heq := eqRat_normalized_iff x y hx hy
  have ⟨hlt, hle⟩ := lt_le_Rat_normalized_iff
    widenMultiply widenMultiply WideInteger.value WideInteger.value lessWide leWide
    widenMultiply_value widenMultiply_value lessWide_eq leWide_eq x y hx hy
  have hcmp_eq : JuliaLean.Proofs.base.rational.ComparisonAndRoundingLemmas.compareExtended
      x.num.val x.den.val y.num.val y.den.val = cmp := rfl
  rw [hcmp_eq] at heq hlt hle
  refine ⟨heq, hlt, hle, fun hdx hdy => ?_, fun hdx hdy => ?_, fun hdx hdy => ?_⟩
  · change x.den.val = 0 at hdx
    change y.den.val = 0 at hdy
    dsimp only [eqR, integerEq]
    rw [heq]
    unfold cmp compareExtended intCmp rn rd val IntegerParameters.ops jintOps
    dsimp only
    simp only [hdx, hdy, ↓reduceIte]
    by_cases h1 : intSign x.num.val < intSign y.num.val
    · simp [h1, show intSign x.num.val ≠ intSign y.num.val by omega]
    · by_cases h2 : intSign y.num.val < intSign x.num.val
      · simp [h1, h2, show intSign x.num.val ≠ intSign y.num.val by omega]
      · have : intSign x.num.val = intSign y.num.val := by omega
        simp [this]
  · change x.den.val > 0 at hdx
    change y.den.val = 0 at hdy
    dsimp only [less, le, integerEq, integerLess, integerLe, wide]
    rw [hlt, hle]
    have hyn := (normalized_extremes_full hy).2 hdy
    unfold cmp compareExtended intSign rn rd val IntegerParameters.ops jintOps
    dsimp only
    simp only [show x.den.val ≠ 0 by omega, hdy, ↓reduceIte]
    rcases hyn.2 with h1 | h1 <;> simp [h1]
  · change x.den.val = 0 at hdx
    change y.den.val > 0 at hdy
    dsimp only [less, le, integerEq, integerLess, integerLe, wide]
    rw [hlt, hle]
    have hxn := (normalized_extremes_full hx).2 hdx
    unfold cmp compareExtended intSign rn rd val IntegerParameters.ops jintOps
    dsimp only
    simp only [hdx, show y.den.val ≠ 0 by omega, ↓reduceIte]
    rcases hxn.2 with h1 | h1 <;> simp [h1]

/-- 11. Registry id: `rational-integer-comparison-exact`. -/
theorem integer_comparisons_aux {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (x : Rational T) (y : U) (hx : Canonical i x) (hd : rd i x > 0) :
    eqRatIntSource i.ops.isone (integerEq i j) x y =
      decide (rn i x % rd i x = 0 ∧ rounded (rn i x) (rd i x) .down = val j y) ∧
    ltRatIntSource (wide i j) (fun a b => lessWide (componentWide i a) b) x y =
      decide (rounded (rn i x) (rd i x) .down < val j y) ∧
    ltIntRatSource (wide j i) (fun a b => lessWide a (componentWide i b)) y x =
      decide (val j y < rounded (rn i x) (rd i x) .up) ∧
    leRatIntSource (wide i j) (fun a b => leWide (componentWide i a) b) x y =
      decide (rounded (rn i x) (rd i x) .up ≤ val j y) ∧
    leIntRatSource (wide j i) (fun a b => leWide a (componentWide i b)) y x =
      decide (val j y ≤ rounded (rn i x) (rd i x) .down) := by
  cases i with | bits t =>
  cases j with | bits s =>
  change x.den.val > 0 at hd
  have hbeq1 : bwand (x.den.val == 1) (decide (x.num.val = y.val)) =
      decide (x.den.val = 1 ∧ x.num.val = y.val) := by
    unfold bwand
    by_cases h1 : x.den.val = 1 <;> by_cases h2 : x.num.val = y.val <;> simp [h1, h2]
  have hdiv_f := Int.ediv_mul_add_emod x.num.val x.den.val
  have hmod_nn := Int.emod_nonneg x.num.val (by omega : x.den.val ≠ 0)
  have hmod_lt := Int.emod_lt_of_pos x.num.val hd
  have hdiv_c := Int.ediv_mul_add_emod (-x.num.val) x.den.val
  have hmod_c_nn := Int.emod_nonneg (-x.num.val) (by omega : x.den.val ≠ 0)
  have hmod_c_lt := Int.emod_lt_of_pos (-x.num.val) hd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold eqRatIntSource eqRatIntMethod Bind.bind Id.instMonad
    dsimp only [IntegerParameters.ops, jintOps, integerEq]
    rw [eq_eq x.num y, hbeq1]
    apply decide_eq_decide.mpr
    dsimp only [rn, rd, val, IntegerParameters.ops, jintOps, rounded]
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega : 0 ≤ x.den.val)]
    constructor
    · rintro ⟨hd1, hny⟩
      rw [hd1, hny, Int.emod_one, Int.ediv_one]
      exact ⟨rfl, rfl⟩
    · rintro ⟨hrem0, hquot⟩
      have hdvd_int : x.den.val ∣ x.num.val := Int.dvd_of_emod_eq_zero hrem0
      have hdvd_nat : x.den.val.natAbs ∣ x.num.val.natAbs := Int.natAbs_dvd_natAbs.mpr hdvd_int
      have hd_dvd_gcd : x.den.val.natAbs ∣ Nat.gcd x.num.val.natAbs x.den.val.natAbs :=
        Nat.dvd_gcd hdvd_nat (Nat.dvd_refl _)
      have hcop : Nat.gcd x.num.val.natAbs x.den.val.natAbs = 1 := hx.2
      rw [hcop] at hd_dvd_gcd
      have hd_abs1 : x.den.val.natAbs = 1 := Nat.eq_one_of_dvd_one hd_dvd_gcd
      have hd1 : x.den.val = 1 := by omega
      rw [hd1, Int.ediv_one] at hquot
      exact ⟨hd1, hquot⟩
  · unfold ltRatIntSource ltRatIntMethod Bind.bind Id.instMonad; dsimp only
    rw [lessWide_eq]
    apply decide_eq_decide.mpr
    dsimp only [wide, componentWide, rn, rd, val, IntegerParameters.ops, jintOps, rounded]
    rw [widenMultiply_value, WideInteger.value, Int.fdiv_eq_ediv_of_nonneg _ (by omega : 0 ≤ x.den.val)]
    constructor
    · intro hlt
      refine Decidable.byContradiction fun hge => ?_
      have hmul : y.val * x.den.val ≤ (x.num.val / x.den.val) * x.den.val :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [Int.mul_comm x.den.val y.val] at hlt
      omega
    · intro hlt
      have hmul : (x.num.val / x.den.val + 1) * x.den.val ≤ y.val * x.den.val :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [Int.add_mul, Int.one_mul, Int.mul_comm y.val x.den.val] at hmul
      omega
  · unfold ltIntRatSource ltIntRatMethod Bind.bind Id.instMonad; dsimp only
    rw [lessWide_eq]
    apply decide_eq_decide.mpr
    dsimp only [wide, componentWide, rn, rd, val, IntegerParameters.ops, jintOps, rounded]
    rw [widenMultiply_value, WideInteger.value, Int.fdiv_eq_ediv_of_nonneg _ (by omega : 0 ≤ x.den.val)]
    constructor
    · intro hlt
      refine Decidable.byContradiction fun hge => ?_
      have hmul : (-((-x.num.val) / x.den.val)) * x.den.val ≤ y.val * x.den.val :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [Int.neg_mul] at hmul
      omega
    · intro hlt
      have hmul : (y.val + 1) * x.den.val ≤ (-((-x.num.val) / x.den.val)) * x.den.val :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [Int.add_mul, Int.one_mul, Int.neg_mul] at hmul
      omega
  · unfold leRatIntSource leRatIntMethod Bind.bind Id.instMonad; dsimp only
    rw [leWide_eq]
    apply decide_eq_decide.mpr
    dsimp only [wide, componentWide, rn, rd, val, IntegerParameters.ops, jintOps, rounded]
    rw [widenMultiply_value, WideInteger.value, Int.fdiv_eq_ediv_of_nonneg _ (by omega : 0 ≤ x.den.val)]
    constructor
    · intro hle
      refine Decidable.byContradiction fun hgt => ?_
      have hmul : (y.val + 1) * x.den.val ≤ (-((-x.num.val) / x.den.val)) * x.den.val :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [Int.add_mul, Int.one_mul, Int.neg_mul] at hmul
      rw [Int.mul_comm x.den.val y.val] at hle
      omega
    · intro hle
      have hmul : (-((-x.num.val) / x.den.val)) * x.den.val ≤ y.val * x.den.val :=
        Int.mul_le_mul_of_nonneg_right hle (by omega)
      rw [Int.neg_mul, Int.mul_comm y.val x.den.val] at hmul
      omega
  · unfold leIntRatSource leIntRatMethod Bind.bind Id.instMonad; dsimp only
    rw [leWide_eq]
    apply decide_eq_decide.mpr
    dsimp only [wide, componentWide, rn, rd, val, IntegerParameters.ops, jintOps, rounded]
    rw [widenMultiply_value, WideInteger.value, Int.fdiv_eq_ediv_of_nonneg _ (by omega : 0 ≤ x.den.val)]
    constructor
    · intro hle
      refine Decidable.byContradiction fun hgt => ?_
      have hmul : (x.num.val / x.den.val + 1) * x.den.val ≤ y.val * x.den.val :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [Int.add_mul, Int.one_mul] at hmul
      omega
    · intro hle
      have hmul : y.val * x.den.val ≤ (x.num.val / x.den.val) * x.den.val :=
        Int.mul_le_mul_of_nonneg_right hle (by omega)
      omega

theorem divgcd_spec_proven : divgcd_spec := @divgcd_spec_aux
theorem checked_den_spec_proven : checked_den_spec := @checked_den_spec_aux
theorem integer_construction_proven : integer_construction := @integer_construction_aux
theorem rationalize_integer_proven : rationalize_integer := @rationalize_integer_aux
theorem exact_division_proven : exact_division := @exact_division_aux
theorem inverse_spec_proven : inverse_spec := @inverse_spec_aux
theorem signed_negation_involution_proven : signed_negation_involution := @signed_negation_involution_aux
theorem bool_conversion_proven : bool_conversion := @bool_conversion_aux
theorem integer_conversion_proven : integer_conversion := @integer_conversion_aux
theorem rational_comparisons_proven : rational_comparisons := @rational_comparisons_aux
theorem integer_comparisons_proven : integer_comparisons := @integer_comparisons_aux

theorem small_float_conversion_refuted : ¬ small_float_conversion := by
  intro h
  let q : Rat .i32 := ⟨JInt.lit .i32 16801791, JInt.lit .i32 16777216⟩
  have hbad := (h .i32 q (by unfold Normalized q; decide) (by decide)).1 rfl
  revert hbad
  decide +kernel

end Layer3

end JuliaLean.Proofs.base.rational
