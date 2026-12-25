import JuliaLean.Proofs.base.rational.WrappingArithmetic

namespace JuliaLean.Proofs.base.rational

open JuliaLean JuliaLean.Promotion
open JuliaLean.base.rational
attribute [local instance] instDecidableEqExceptTJlErrorOption


namespace Layer6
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
def promote_absorption : Prop :=
  ∀ (t s : IntTy),
    t.promote (t.promote s) = t.promote s ∧
    s.promote (t.promote s) = t.promote s ∧
    (t.promote s).promote t = t.promote s ∧
    (t.promote s).promote s = t.promote s
theorem promote_absorption_proven (t s : IntTy) :
    t.promote (t.promote s) = t.promote s ∧
    s.promote (t.promote s) = t.promote s ∧
    (t.promote s).promote t = t.promote s ∧
    (t.promote s).promote s = t.promote s := by
  cases t <;> cases s <;> decide
def nativeOps (t : IntTy) : RatIntOps (JInt t) :=
  { IntegerParameters.ops (.bits t) with
    checkedMul := JuliaLean.base.checked.checkedMulBits
    checkedAdd := JuliaLean.base.checked.checkedAddBits
    checkedSub := JuliaLean.base.checked.checkedSubBits
    checkedNeg := JuliaLean.base.checked.checkedNegBits
    checkedAbs := JuliaLean.base.checked.checkedAbsBits }
def castInteger {t p : IntTy} (h : t = p) (run : Jl (JInt t)) : Jl (JInt p) :=
  run.map (fun x => h ▸ x)
def nativePromotion (t s : IntTy) : RatPromoteOps (JInt t) (JInt s) (JInt (t.promote s)) :=
  { jintPromoteOps t s with
    opsX := nativeOps t
    opsY := nativeOps s
    opsP := nativeOps (t.promote s)
    checkedMulXP := fun x y => castInteger (promote_absorption_proven t s).1
      (JuliaLean.base.checked.checkedMulMixedBits x y)
    checkedMulYP := fun x y => castInteger (promote_absorption_proven t s).2.1
      (JuliaLean.base.checked.checkedMulMixedBits x y)
    checkedMulPX := fun x y => castInteger (promote_absorption_proven t s).2.2.1
      (JuliaLean.base.checked.checkedMulMixedBits x y)
    checkedMulPY := fun x y => castInteger (promote_absorption_proven t s).2.2.2
      (JuliaLean.base.checked.checkedMulMixedBits x y)
    checkedMulXY := JuliaLean.base.checked.checkedMulMixedBits }
def MixedRemainderOutcome (t s : IntTy) (x : Rat t) (y : Rat s)
    (run : Jl (Rat (t.promote s))) (floorMode : Bool) : Prop :=
  let p := IntegerParameters.bits (t.promote s)
  let g : Int := Nat.gcd x.den.val.natAbs y.den.val.natAbs
  let a := x.num.val*y.den.val.tdiv g
  let b := y.num.val*x.den.val.tdiv g
  let d := x.den.val*y.den.val.tdiv g
  let r := if floorMode then a.fmod b else a.tmod b
  (g = 0 → run = .error .divideError) ∧
  (g ≠ 0 →
    (¬ p.fits x.num.val → IsInexact run) ∧
    (p.fits x.num.val → ¬ p.fits a → IsOverflow run) ∧
    (p.fits x.num.val → p.fits a → ¬ p.fits y.num.val → IsInexact run) ∧
    (p.fits x.num.val → p.fits a → p.fits y.num.val → ¬ p.fits b → IsOverflow run) ∧
    (p.fits x.num.val → p.fits a → p.fits y.num.val → p.fits b →
      (b = 0 → run = .error .divideError) ∧
      (b ≠ 0 → ¬ p.fits d → IsOverflow run) ∧
      (b ≠ 0 → p.fits d → ConstructorContract p run r d)))
def mixed_remainders : Prop :=
  ∀ (t s : IntTy) (x : Rat t) (y : Rat s)
    (hx : Normalized x) (hy : Normalized y),
    let p := IntegerParameters.bits (t.promote s)
    MixedRemainderOutcome t s x y
      (remRatSource (nativePromotion t s) (dg p p) (rational p) x y) false ∧
    MixedRemainderOutcome t s x y
      (modRatSource (nativePromotion t s) (dg p p) (rational p) x y) true
def TargetInteger (f : JuliaLean.base.float.FTy) (x : JuliaLean.base.float.FV f) : Prop :=
  x.isinf = true ∨ (x.isfinite = true ∧ ((Fl.toRat x).2 : Int) ∣ (Fl.toRat x).1)
def targetPair {f : JuliaLean.base.float.FTy} (x : JuliaLean.base.float.FV f) : Int × Int :=
  if x.isinf then (if x.signbit then -1 else 1,0)
  else ((Fl.toRat x).1,(Fl.toRat x).2)
def nearestCoordinate {f : JuliaLean.base.float.FTy} (x : JuliaLean.base.float.FV f) : Int :=
  if x.isinf then (if x.signbit then -1 else 1)*(2 : Int)^(f.fmt.bias+1)
  else (Fl.toRat x).1.tdiv (Fl.toRat x).2
def evenTarget {f : JuliaLean.base.float.FTy} (x : JuliaLean.base.float.FV f) : Prop :=
  if (nearestCoordinate x).natAbs < 2^(f.fmt.sb+1) then nearestCoordinate x % 2 = 0
  else x.toBits % 2 = 0
def compareExtended (n d m e : Int) : Int :=
  if d = 0 then if e = 0 then intCmp (intSign n) (intSign m) else intSign n
  else if e = 0 then -intSign m else intCmp (n*e) (m*d)
def TargetRounding (f : JuliaLean.base.float.FTy) (out : JuliaLean.base.float.FV f)
    (n d : Int) (mode : Rounding) : Prop :=
  let order := fun z : JuliaLean.base.float.FV f =>
    compareExtended (targetPair z).1 (targetPair z).2 n d
  let down := order out ≤ 0 ∧ ∀ z, TargetInteger f z → order z ≤ 0 →
    compareExtended (targetPair z).1 (targetPair z).2 (targetPair out).1 (targetPair out).2 ≤ 0
  let up := 0 ≤ order out ∧ ∀ z, TargetInteger f z → 0 ≤ order z →
    compareExtended (targetPair out).1 (targetPair out).2 (targetPair z).1 (targetPair z).2 ≤ 0
  let distance := fun z : JuliaLean.base.float.FV f => (nearestCoordinate z*d-n).natAbs
  TargetInteger f out ∧ match mode with
  | .down => down
  | .up => up
  | .toZero => if n < 0 then up else down
  | .fromZero => if n < 0 then down else up
  | .nearest | .nearestAway | .nearestUp =>
    (∀ z, TargetInteger f z → distance out ≤ distance z) ∧
    (∀ z, TargetInteger f z → distance out = distance z →
      nearestCoordinate out ≠ nearestCoordinate z →
      match mode with
      | .nearest => evenTarget out
      | .nearestAway => (nearestCoordinate z).natAbs ≤ (nearestCoordinate out).natAbs
      | .nearestUp => nearestCoordinate z ≤ nearestCoordinate out
      | _ => True)
def finite_noninteger_rounding : Prop :=
  ∀ (t s : IntTy) (f : JuliaLean.base.float.FTy)
    (x : Rat s) (hx : Normalized x) (hd : 0 < x.den.val) (mode : Rounding),
    ∀ (copySign : Rat s → JInt s → Jl (Rat s)) rationalInf floatInf,
    let answer := rounded x.num.val x.den.val mode
    let rr := roundRatTypedSource (Rat t) (jintOps s).iszero false
      (JInt.lit s 1) (JInt.lit s 0) copySign rationalInf
      (fun a b r => JuliaLean.base.div.divBitIntegerMode a b (sourceMode r))
      (rationalIntAsSource (JInt t) (JuliaLean.base.int.convert t) (fun _ => JInt.lit s 1)) x mode
    let fr := roundRatTypedSource (JuliaLean.base.float.FV f) (jintOps s).iszero false
      (JInt.lit s 1) (JInt.lit s 0) copySign floatInf
      (fun a b r => JuliaLean.base.div.divBitIntegerMode a b (sourceMode r))
      (fun n => .ok (JuliaLean.base.float.floatOfInt f n)) x mode
    ((t.min ≤ answer ∧ answer ≤ t.max) → ExactResult (.bits t) rr answer 1) ∧
    (¬ (t.min ≤ answer ∧ answer ≤ t.max) → IsInexact rr) ∧
    (∃ out, fr = .ok out ∧ TargetRounding f out x.num.val x.den.val mode)
def reinterpretUnsigned (t : IntTy) (x : JInt t) : JInt t :=
  JuliaLean.base.essentials.reinterpret (fun _ : Unit => true) (fun _ : JInt t => true)
    (fun _ n => JuliaLean.base.int.bitcast t n rfl)
    (fun _ n => JuliaLean.base.int.bitcast t n rfl) () x
def rationalGetByte (bytes : List UInt8) (idx : JuliaLean.base.iobuffer.I) :
    JuliaLean.base.iobuffer.M JuliaLean.base.iobuffer.Byte := do
  let b ← JuliaLean.base.iobuffer.lift (JuliaLean.base.iobuffer.getChecked bytes idx)
  pure (JuliaLean.base.int.lit .u8 b.toNat)

def readUnsignedWord : (t : IntTy) → (JInt t → JInt t) → JuliaLean.base.iobuffer.M (JInt t)
  | .u8, _ => do
    let byte ← JuliaLean.base.iobuffer.source_read_uint8 JuliaLean.base.iobuffer.bufferAccess rationalGetByte ()
    pure byte
  | .i8, _ => do
    let byte ← JuliaLean.base.iobuffer.source_read_uint8 JuliaLean.base.iobuffer.bufferAccess rationalGetByte ()
    pure (JInt.lit .i8 byte.val)
  | .u16, ltoh => JuliaLean.base.iobuffer.source_read_multibyte JuliaLean.base.iobuffer.bufferAccess rationalGetByte
      (fun | .u16, w => pure (ltoh w) | _, w => pure w)
      (fun k w => pure (JuliaLean.base.iobuffer.bitcastWord k w)) () .u16
  | .u32, ltoh => JuliaLean.base.iobuffer.source_read_multibyte JuliaLean.base.iobuffer.bufferAccess rationalGetByte
      (fun | .u32, w => pure (ltoh w) | _, w => pure w)
      (fun k w => pure (JuliaLean.base.iobuffer.bitcastWord k w)) () .u32
  | .u64, ltoh => JuliaLean.base.iobuffer.source_read_multibyte JuliaLean.base.iobuffer.bufferAccess rationalGetByte
      (fun | .u64, w => pure (ltoh w) | _, w => pure w)
      (fun k w => pure (JuliaLean.base.iobuffer.bitcastWord k w)) () .u64
  | .u128, ltoh => JuliaLean.base.iobuffer.source_read_multibyte JuliaLean.base.iobuffer.bufferAccess rationalGetByte
      (fun | .u128, w => pure (ltoh w) | _, w => pure w)
      (fun k w => pure (JuliaLean.base.iobuffer.bitcastWord k w)) () .u128
  | .i16, ltoh => JuliaLean.base.iobuffer.source_read_multibyte JuliaLean.base.iobuffer.bufferAccess rationalGetByte
      (fun _ w => pure w)
      (fun | .i16, w => pure (ltoh (JuliaLean.base.iobuffer.bitcastWord .i16 w))
           | k, w => pure (JuliaLean.base.iobuffer.bitcastWord k w)) () .i16
  | .i32, ltoh => JuliaLean.base.iobuffer.source_read_multibyte JuliaLean.base.iobuffer.bufferAccess rationalGetByte
      (fun _ w => pure w)
      (fun | .i32, w => pure (ltoh (JuliaLean.base.iobuffer.bitcastWord .i32 w))
           | k, w => pure (JuliaLean.base.iobuffer.bitcastWord k w)) () .i32
  | .i64, ltoh => JuliaLean.base.iobuffer.source_read_multibyte JuliaLean.base.iobuffer.bufferAccess rationalGetByte
      (fun _ w => pure w)
      (fun | .i64, w => pure (ltoh (JuliaLean.base.iobuffer.bitcastWord .i64 w))
           | k, w => pure (JuliaLean.base.iobuffer.bitcastWord k w)) () .i64
  | .i128, ltoh => JuliaLean.base.iobuffer.source_read_multibyte JuliaLean.base.iobuffer.bufferAccess rationalGetByte
      (fun _ w => pure w)
      (fun | .i128, w => pure (ltoh (JuliaLean.base.iobuffer.bitcastWord .i128 w))
           | k, w => pure (JuliaLean.base.iobuffer.bitcastWord k w)) () .i128
def readUnsignedRational (t : IntTy) (ltoh : JInt t → JInt t) : JuliaLean.base.iobuffer.M (Rat t) :=
  readRationalSource (fun (_ : Unit) (_ : Unit) => readUnsignedWord t ltoh)
    (fun n d => JuliaLean.base.iobuffer.lift
      ((exactDivideIntsSource (rational (.bits t)) n d).mapError JuliaLean.base.iobuffer.IOErr.jl)) () ()
def wordAt (bytes : List UInt8) (start count : Nat) : Int :=
  ((List.range count).foldl (fun n j => n+(bytes.getD (start+j) 0).toNat*256^j) 0 : Nat)
def binary_unsigned_read : Prop :=
  ∀ (t : IntTy) (hu : t.signed = false)
    (ltoh : JInt t → JInt t) (hlittle : ∀ x, ltoh x = x)
    (io : JuliaLean.base.iobuffer.BufferState) (hr : io.readable = true)
    (hp : 1 ≤ io.ptr.val) (hdata : io.size.val ≤ io.data.length)
    (hs : io.ptr.val+2*JuliaLean.base.int.sizeofT t ≤ io.size.val+1)
    (hwrap : io.ptr.val+2*JuliaLean.base.int.sizeofT t ≤ IntTy.i64.max),
    let count := JuliaLean.base.int.sizeofT t
    let n := wordAt io.data (io.ptr.val-1).toNat count
    let d := wordAt io.data (io.ptr.val-1+count).toNat count
    let run := readUnsignedRational t ltoh io
    (n ≠ 0 ∨ d ≠ 0 → ∃ q out, run = .ok q out ∧ Normalized q ∧
      q.num.val*d = n*q.den.val ∧ (d ≠ 0 → 0 < q.den.val) ∧
      out.ptr.val = io.ptr.val+2*count ∧ out.data = io.data) ∧
    (n = 0 → d = 0 → ∃ out message, run = .error (.jl (.argumentError message)) out ∧
      out.ptr.val = io.ptr.val+2*count)
abbrev oneRatRun (t : IntTy) (x : Rat t) : Jl (Rat t) :=
  JuliaLean.base.number.oneValue (fun _ : Rat t => ())
    (fun _ => JuliaLean.base.number.oneType
      (fun (_ : Unit) n => rationalIntAsSource (JInt t) (JuliaLean.base.int.convert t)
        (fun _ => JInt.lit .i64 1) (JInt.lit .i64 n)) ()) x
def one_rat_returns : Prop :=
  ∀ (t : IntTy) (x : Rat t),
    ∀ e, oneRatRun t x ≠ .error e
theorem one_rat_returns_proven (t : IntTy) (x : Rat t) :
    ∀ e, oneRatRun t x ≠ .error e := by
  intro e
  have hconvert (t : IntTy) :
      JuliaLean.base.int.convert t (JInt.lit .i64 1) = .ok (JInt.lit t 1) := by
    cases t <;>
      simp [JuliaLean.base.int.convert, JInt.convert, JInt.lit, JInt.wrap, wrapInt,
        IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] <;> omega
  simp [oneRatRun, JuliaLean.base.number.oneValue, JuliaLean.base.number.oneType,
    JuliaLean.base.rational.rationalIntAsSource, hconvert, Bind.bind, Except.bind,
    Functor.map, Except.map, Pure.pure, Except.pure]
def oneRat (t : IntTy) (x : Rat t) : Rat t :=
  JuliaLean.base.int.okOf (oneRatRun t x) (one_rat_returns_proven t x)
def nonnegativePowerRun (t s : IntTy) (negDead : Rat t → Jl (Rat t))
    (convertOther : Rat t → Jl (Rat t)) (throwDead : Rat t → JInt s → Jl (Rat t))
    (x : Rat t) (n : JInt s) : Jl (Rat t) :=
  let mul := mulRatRatSource (samePromoteOps (nativeOps t)) (dg (.bits t) (.bits t))
  powRationalIntegerGeneric
    (fun k => JuliaLean.base.int.le (JInt.lit .i64 0) k)
    JuliaLean.base.int.neg (invRatSource (nativeOps t))
    (fun q k => JuliaLean.base.intfuncs.powerBySquaring (JuliaLean.base.intfuncs.bitsOps s)
      mul true (fun q => .ok (JuliaLean.base.number.convertSame q)) convertOther
      (fun q => .ok (JuliaLean.base.number.convertSame q)) JuliaLean.base.number.copy
      (oneRat t) negDead (isOneRationalSource (nativeOps t).isone) mul true q k throwDead) x n
def nonnegative_integer_power : Prop :=
  ∀ (t s : IntTy) (x : Rat t) (n : JInt s)
    (hx : Normalized x) (hn : 0 ≤ n.val)
    (hsafe : ∀ k : Nat, k ≤ max 2 n.val.toNat →
      IntegerParameters.fits (.bits t) (x.num.val^k) ∧
      IntegerParameters.fits (.bits t) (x.den.val^k)),
    ∀ negDead convertOther throwDead,
    ExactResult (.bits t) (nonnegativePowerRun t s negDead convertOther throwDead x n)
      (x.num.val^n.val.toNat) (x.den.val^n.val.toNat)
def roundDownCounterexample : Rat .i64 :=
  ⟨JInt.lit .i64 2051, JInt.lit .i64 1⟩

theorem finite_noninteger_rounding_refuted : ¬ finite_noninteger_rounding := by
  intro h
  have hx : Normalized roundDownCounterexample := by
    unfold Normalized roundDownCounterexample
    decide
  have hd : 0 < roundDownCounterexample.den.val := by decide
  have hzero : (jintOps .i64).iszero (JInt.lit .i64 1) = false := by decide
  have hdiv : JuliaLean.base.div.divBitIntegerMode
      (⟨2051, by decide⟩ : JInt .i64) (⟨1, by decide⟩ : JInt .i64) .Down =
        .ok (⟨2051, by decide⟩ : JInt .i64) := by
    decide
  let badCopy : Rat .i64 → JInt .i64 → Jl (Rat .i64) := fun _ _ => .error .divideError
  let badRatInf : Rat .i64 → Jl (Rat .i8) := fun _ => .error .divideError
  let badFloatInf : Rat .i64 → Jl (JuliaLean.base.float.FV .f16) := fun _ => .error .divideError
  have hresult := h .i8 .i64 .f16 roundDownCounterexample hx hd .down
    badCopy badRatInf badFloatInf
  rcases hresult.2.2 with ⟨out, hrun, hround⟩
  have hout : out = JuliaLean.base.float.floatOfInt .f16 (JInt.lit .i64 2051) := by
    simp [roundRatTypedSource, roundDownCounterexample, badCopy, badFloatInf,
      numeratorRationalSource, denominatorRationalSource, sourceMode, hzero,
      jintOps, JInt.lit, JInt.wrap, wrapInt, IntTy.signed, IntTy.bits,
      hdiv, Bind.bind, Except.bind] at hrun
    simpa [JInt.lit, JInt.wrap, wrapInt, IntTy.signed, IntTy.bits] using hrun.symm
  have hvalue : Fl.toRat (JuliaLean.base.float.floatOfInt .f16 (JInt.lit .i64 2051)) =
      ((2052 : Int), 1) := by decide
  have hnotinf : Fl.isinf (JuliaLean.base.float.floatOfInt .f16 (JInt.lit .i64 2051)) = false := by
    decide
  have hpair : targetPair (JuliaLean.base.float.floatOfInt .f16 (JInt.lit .i64 2051)) =
      ((2052 : Int), 1) := by
    simp [targetPair, hvalue, hnotinf]
  have hn : roundDownCounterexample.num.val = 2051 := by decide
  have hden : roundDownCounterexample.den.val = 1 := by decide
  have horder : compareExtended (targetPair out).1 (targetPair out).2
      roundDownCounterexample.num.val roundDownCounterexample.den.val ≤ 0 := hround.2.1
  rw [hout, hpair, hn, hden] at horder
  have hcmp : compareExtended 2052 1 2051 1 = 1 := by decide
  rw [hcmp] at horder
  exact (by decide : ¬ (1 : Int) ≤ 0) horder

private theorem checkedMulMixedBits_spec6 {t s : IntTy} (a : JInt t) (b : JInt s) :
    let pp := Layer4.IntegerParameters.bits (t.promote s)
    (¬ (pp.fits a.val ∧ pp.fits b.val) →
      IsInexact (JuliaLean.base.checked.checkedMulMixedBits a b)) ∧
    ((pp.fits a.val ∧ pp.fits b.val) →
      (pp.fits (a.val * b.val) →
        ∃ out, JuliaLean.base.checked.checkedMulMixedBits a b = .ok out ∧
          out.val = a.val * b.val) ∧
      (¬ pp.fits (a.val * b.val) →
        IsOverflow (JuliaLean.base.checked.checkedMulMixedBits a b))) := by
  intro pp
  let i4 : Layer4.IntegerParameters (JInt t) := .bits t
  let j4 : Layer4.IntegerParameters (JInt s) := .bits s
  let m4 : Layer4.PromotionParameters i4 j4 pp := .bits t s
  have hs := Layer4.prom_checkedMulXY_spec m4 a b
  have heq : m4.prom.checkedMulXY a b = JuliaLean.base.checked.checkedMulMixedBits a b := rfl
  constructor

  · intro hnot
    have hnot4 : ¬ Layer4.FitsPair pp a.val b.val := by
      change ¬ (pp.fits a.val ∧ pp.fits b.val)
      exact hnot
    rcases hs.1 hnot4 with ⟨msg, herr⟩
    exact ⟨msg, by simpa [heq] using herr⟩
  · intro hf
    have hf4 : Layer4.FitsPair pp a.val b.val := by
      change pp.fits a.val ∧ pp.fits b.val
      exact hf
    obtain ⟨hfit, hov⟩ := hs.2 hf4
    refine ⟨?_, ?_⟩
    · intro hfitProd
      obtain ⟨out, hout, houtVal⟩ := hfit hfitProd
      have houtVal' : out.val = a.val * b.val := by
        change out.val = a.val * b.val at houtVal
        exact houtVal
      exact ⟨out, by simpa [heq] using hout, houtVal'⟩
    · intro hnotProd
      rcases hov hnotProd with ⟨msg, herr⟩
      exact ⟨msg, by simpa [heq] using herr⟩

private theorem castInteger_val6 {t s : IntTy} (h : t = s) (x : JInt t) :
    (h ▸ x).val = x.val := by
  cases h
  rfl
private theorem mixed_remainder_outcome_aux
    (t s : IntTy) (x : Rat t) (y : Rat s)
    (hx : Normalized x) (hy : Normalized y) (floorMode : Bool) :
    MixedRemainderOutcome t s x y
      (if floorMode then
        modRatSource (nativePromotion t s)
          (dg (IntegerParameters.bits (t.promote s)) (IntegerParameters.bits (t.promote s)))
          (rational (IntegerParameters.bits (t.promote s))) x y
      else
        remRatSource (nativePromotion t s)
          (dg (IntegerParameters.bits (t.promote s)) (IntegerParameters.bits (t.promote s)))
          (rational (IntegerParameters.bits (t.promote s))) x y)
      floorMode := by
  let q := t.promote s
  let p : IntegerParameters (JInt q) := .bits q
  let g : Int := Nat.gcd x.den.val.natAbs y.den.val.natAbs
  let a := x.num.val * y.den.val.tdiv g
  let b := y.num.val * x.den.val.tdiv g
  let d := x.den.val * y.den.val.tdiv g
  let r := if floorMode then a.fmod b else a.tmod b
  let run := if floorMode then
      modRatSource (nativePromotion t s) (dg p p) (rational p) x y
    else remRatSource (nativePromotion t s) (dg p p) (rational p) x y
  change (g = 0 → run = .error .divideError) ∧
    (g ≠ 0 →
      (¬ p.fits x.num.val → IsInexact run) ∧
      (p.fits x.num.val → ¬ p.fits a → IsOverflow run) ∧
      (p.fits x.num.val → p.fits a → ¬ p.fits y.num.val → IsInexact run) ∧
      (p.fits x.num.val → p.fits a → p.fits y.num.val → ¬ p.fits b → IsOverflow run) ∧
      (p.fits x.num.val → p.fits a → p.fits y.num.val → p.fits b →
        (b = 0 → run = .error .divideError) ∧
        (b ≠ 0 → ¬ p.fits d → IsOverflow run) ∧
        (b ≠ 0 → p.fits d → ConstructorContract p run r d)))
  have hdenX : q.min ≤ x.den.val ∧ x.den.val ≤ q.max :=
    ⟨Int.le_trans (CoreLemmas.min_le_zero q) hx.1,
      Int.le_trans x.den.property.2 (CoreLemmas.max_le_promote_left t s)⟩
  have hdenY : q.min ≤ y.den.val ∧ y.den.val ≤ q.max :=
    ⟨Int.le_trans (CoreLemmas.min_le_zero q) hy.1,
      Int.le_trans y.den.property.2 (CoreLemmas.max_le_promote_right t s)⟩
  have hdenXFit : p.fits x.den.val := by
    change q.min ≤ x.den.val ∧ x.den.val ≤ q.max
    exact hdenX
  have hdenYFit : p.fits y.den.val := by
    change q.min ≤ y.den.val ∧ y.den.val ≤ q.max
    exact hdenY
  let xdenP : JInt q := ⟨x.den.val, hdenX⟩
  let ydenP : JInt q := ⟨y.den.val, hdenY⟩
  have hpromDen :
      (nativePromotion t s).promote x.den y.den =
        (do
          let xp ← JInt.convert (q.name) q x.den.val
          let yp ← JInt.convert (q.name) q y.den.val
          pure (xp, yp)) := rfl
  have hpromDenOk :
      (nativePromotion t s).promote x.den y.den = .ok (xdenP, ydenP) := by
    rw [hpromDen, CoreLemmas.convert_of_fits hdenX, CoreLemmas.convert_of_fits hdenY]
    rfl
  have hdgEq : dg p p = DivGcdCtorLemmas.dgBits := rfl
  have hAbsX : t.promote q = q := (promote_absorption_proven t s).1
  have hAbsY : s.promote q = q := (promote_absorption_proven t s).2.1
  have hFitsX (z : Int) :
      (Layer4.IntegerParameters.bits (t.promote q)).fits z ↔ p.fits z := by
    simp [p, Layer4.IntegerParameters.fits, IntegerParameters.fits, hAbsX]
  have hFitsY (z : Int) :
      (Layer4.IntegerParameters.bits (s.promote q)).fits z ↔ p.fits z := by
    simp [p, Layer4.IntegerParameters.fits, IntegerParameters.fits, hAbsY]
  have hmulXP (u : JInt t) (v : JInt q) :
      (nativePromotion t s).checkedMulXP u v =
        castInteger hAbsX (JuliaLean.base.checked.checkedMulMixedBits u v) := rfl
  have hmulYP (u : JInt s) (v : JInt q) :
      (nativePromotion t s).checkedMulYP u v =
        castInteger hAbsY (JuliaLean.base.checked.checkedMulMixedBits u v) := rfl
  refine ⟨?_, ?_⟩
  · intro hg0
    have hdg0 : DivGcdCtorLemmas.dgBits xdenP ydenP = .error .divideError := by
      apply (DivGcdCtorLemmas.dgBits_spec xdenP ydenP).1
      simpa [g, xdenP, ydenP] using hg0
    cases floorMode <;>
      simp [run, remRatSource, modRatSource, hpromDenOk, hdgEq, hdg0,
        Bind.bind, Except.bind]
  · intro hg
    have hg4 : (Nat.gcd xdenP.val.natAbs ydenP.val.natAbs : Int) ≠ 0 := by
      simpa [g, xdenP, ydenP] using hg
    obtain ⟨xd, yd, hdgOk, hxdVal, hydVal, _, _, _, _, _, _, _, _⟩ :=
      (DivGcdCtorLemmas.dgBits_spec xdenP ydenP).2 (by simpa [xdenP, ydenP] using hg4)
    have hxdVal' : xd.val = x.den.val.tdiv g := by
      simpa [g, xdenP, ydenP] using hxdVal
    have hydVal' : yd.val = y.den.val.tdiv g := by
      simpa [g, xdenP, ydenP] using hydVal
    have haVal : x.num.val * yd.val = a := by
      simp [a, hydVal']
    have hbVal : y.num.val * xd.val = b := by
      simp [b, hxdVal']
    have hdVal : x.den.val * yd.val = d := by
      simp [d, hydVal']
    have hrunExpand :
        run = (do
          let aa ← (nativePromotion t s).checkedMulXP x.num yd
          let bb ← (nativePromotion t s).checkedMulYP y.num xd
          let nn ← if floorMode then (nativePromotion t s).opsP.mod aa bb
                   else (nativePromotion t s).opsP.rem aa bb
          let dd ← (nativePromotion t s).checkedMulXP x.den yd
          rational p nn dd) := by
      cases floorMode <;>
        simp [run, remRatSource, modRatSource, hpromDenOk, hdgEq, hdgOk,
          Bind.bind, Except.bind]
    have hmixX := checkedMulMixedBits_spec6 x.num yd
    have hmixY := checkedMulMixedBits_spec6 y.num xd
    have hmixD := checkedMulMixedBits_spec6 x.den yd
    have hpairX (hfit : p.fits x.num.val) :
        (Layer4.IntegerParameters.bits (t.promote q)).fits x.num.val ∧
          (Layer4.IntegerParameters.bits (t.promote q)).fits yd.val :=
      ⟨(hFitsX x.num.val).2 hfit, (hFitsX yd.val).2 yd.property⟩
    have hpairY (hfit : p.fits y.num.val) :
        (Layer4.IntegerParameters.bits (s.promote q)).fits y.num.val ∧
          (Layer4.IntegerParameters.bits (s.promote q)).fits xd.val :=
      ⟨(hFitsY y.num.val).2 hfit, (hFitsY xd.val).2 xd.property⟩
    have hpairD :
        (Layer4.IntegerParameters.bits (t.promote q)).fits x.den.val ∧
          (Layer4.IntegerParameters.bits (t.promote q)).fits yd.val :=
      ⟨(hFitsX x.den.val).2 hdenXFit, (hFitsX yd.val).2 yd.property⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hnotX
      have hnotPair :
          ¬ ((Layer4.IntegerParameters.bits (t.promote q)).fits x.num.val ∧
            (Layer4.IntegerParameters.bits (t.promote q)).fits yd.val) := by
        intro h
        exact hnotX ((hFitsX x.num.val).mp h.1)
      rcases hmixX.1 hnotPair with ⟨msg, herr⟩
      have hfirst : (nativePromotion t s).checkedMulXP x.num yd =
          .error (.inexactError msg) := by
        rw [hmulXP]
        simp [castInteger, herr, Except.map]
      refine ⟨msg, ?_⟩
      rw [hrunExpand]
      cases floorMode <;> simp [hfirst, Bind.bind, Except.bind]
    · intro hfitX hnotA
      have hnotProd :
          ¬ (Layer4.IntegerParameters.bits (t.promote q)).fits
            (x.num.val * yd.val) := by
        intro h
        apply hnotA
        simpa [haVal] using (hFitsX _).mp h
      rcases (hmixX.2 (hpairX hfitX)).2 hnotProd with ⟨msg, herr⟩
      have hfirst : (nativePromotion t s).checkedMulXP x.num yd =
          .error (.overflowError msg) := by
        rw [hmulXP]
        simp [castInteger, herr, Except.map]
      refine ⟨msg, ?_⟩
      rw [hrunExpand]
      cases floorMode <;> simp [hfirst, Bind.bind, Except.bind]
    · intro hfitX hfitA hnotY
      have hfitProd :
          (Layer4.IntegerParameters.bits (t.promote q)).fits
            (x.num.val * yd.val) := by
        apply (hFitsX _).2
        simpa [haVal] using hfitA
      obtain ⟨outA, hmulA, hvalA⟩ :=
        (hmixX.2 (hpairX hfitX)).1 hfitProd
      let aJ : JInt q := hAbsX ▸ outA
      have hfirst : (nativePromotion t s).checkedMulXP x.num yd = .ok aJ := by
        rw [hmulXP]
        simp [castInteger, aJ, hmulA, Except.map]
      have haJVal : aJ.val = a := by
        calc
          aJ.val = outA.val := castInteger_val6 hAbsX outA
          _ = x.num.val * yd.val := hvalA
          _ = a := haVal
      have hnotPair :
          ¬ ((Layer4.IntegerParameters.bits (s.promote q)).fits y.num.val ∧
            (Layer4.IntegerParameters.bits (s.promote q)).fits xd.val) := by
        intro h
        exact hnotY ((hFitsY y.num.val).mp h.1)
      rcases hmixY.1 hnotPair with ⟨msg, herr⟩
      have hsecond : (nativePromotion t s).checkedMulYP y.num xd =
          .error (.inexactError msg) := by
        rw [hmulYP]
        simp [castInteger, herr, Except.map]
      refine ⟨msg, ?_⟩
      rw [hrunExpand, hfirst]
      cases floorMode <;> simp [hsecond, Bind.bind, Except.bind]
    · intro hfitX hfitA hfitY hnotB
      have hfitProdA :
          (Layer4.IntegerParameters.bits (t.promote q)).fits
            (x.num.val * yd.val) := by
        apply (hFitsX _).2
        simpa [haVal] using hfitA
      obtain ⟨outA, hmulA, hvalA⟩ :=
        (hmixX.2 (hpairX hfitX)).1 hfitProdA
      let aJ : JInt q := hAbsX ▸ outA
      have hfirst : (nativePromotion t s).checkedMulXP x.num yd = .ok aJ := by
        rw [hmulXP]
        simp [castInteger, aJ, hmulA, Except.map]
      have haJVal : aJ.val = a := by
        calc
          aJ.val = outA.val := castInteger_val6 hAbsX outA
          _ = x.num.val * yd.val := hvalA
          _ = a := haVal
      have hnotProdB :
          ¬ (Layer4.IntegerParameters.bits (s.promote q)).fits
            (y.num.val * xd.val) := by
        intro h
        apply hnotB
        simpa [hbVal] using (hFitsY _).mp h
      rcases (hmixY.2 (hpairY hfitY)).2 hnotProdB with ⟨msg, herr⟩
      have hsecond : (nativePromotion t s).checkedMulYP y.num xd =
          .error (.overflowError msg) := by
        rw [hmulYP]
        simp [castInteger, herr, Except.map]
      refine ⟨msg, ?_⟩
      rw [hrunExpand, hfirst]
      cases floorMode <;> simp [hsecond, Bind.bind, Except.bind]
    · intro hfitX hfitA hfitY hfitB
      have hfitProdA :
          (Layer4.IntegerParameters.bits (t.promote q)).fits
            (x.num.val * yd.val) := by
        apply (hFitsX _).2
        simpa [haVal] using hfitA
      obtain ⟨outA, hmulA, hvalA⟩ :=
        (hmixX.2 (hpairX hfitX)).1 hfitProdA
      let aJ : JInt q := hAbsX ▸ outA
      have hfirst : (nativePromotion t s).checkedMulXP x.num yd = .ok aJ := by
        rw [hmulXP]
        simp [castInteger, aJ, hmulA, Except.map]
      have haJVal : aJ.val = a := by
        calc
          aJ.val = outA.val := castInteger_val6 hAbsX outA
          _ = x.num.val * yd.val := hvalA
          _ = a := haVal
      have hfitProdB :
          (Layer4.IntegerParameters.bits (s.promote q)).fits
            (y.num.val * xd.val) := by
        apply (hFitsY _).2
        simpa [hbVal] using hfitB
      obtain ⟨outB, hmulB, hvalB⟩ :=
        (hmixY.2 (hpairY hfitY)).1 hfitProdB
      let bJ : JInt q := hAbsY ▸ outB
      have hsecond : (nativePromotion t s).checkedMulYP y.num xd = .ok bJ := by
        rw [hmulYP]
        simp [castInteger, bJ, hmulB, Except.map]
      have hbJVal : bJ.val = b := by
        calc
          bJ.val = outB.val := castInteger_val6 hAbsY outB
          _ = y.num.val * xd.val := hvalB
          _ = b := hbVal
      have hremOp :
          (nativePromotion t s).opsP.rem aJ bJ =
          if bJ.val = 0 then .error .divideError
          else .ok (JuliaLean.base.int.lit q (aJ.val.tmod bJ.val)) := by
        simpa [nativePromotion, nativeOps, IntegerParameters.ops,
          Layer4.IntegerParameters.ops, q] using (Layer4.ops_rem_mod_spec aJ bJ false)
      have hmodOp :
          (nativePromotion t s).opsP.mod aJ bJ =
          if bJ.val = 0 then .error .divideError
          else .ok (JuliaLean.base.int.lit q (aJ.val.fmod bJ.val)) := by
        simpa [nativePromotion, nativeOps, IntegerParameters.ops,
          Layer4.IntegerParameters.ops, q] using (Layer4.ops_rem_mod_spec aJ bJ true)
      have hbZero : bJ.val = 0 ↔ b = 0 := by rw [hbJVal]
      refine ⟨?_, ?_, ?_⟩
      · intro hb0
        have hbJ0 : bJ.val = 0 := hbZero.mpr hb0
        rw [hrunExpand, hfirst, hsecond]
        cases floorMode <;>
          simp [hremOp, hmodOp, hbJ0, Bind.bind, Except.bind]
      · intro hb0 hnotD
        have hnotDProd :
            ¬ (Layer4.IntegerParameters.bits (t.promote q)).fits
              (x.den.val * yd.val) := by
          intro h
          apply hnotD
          simpa [hdVal] using (hFitsX _).mp h
        rcases (hmixD.2 hpairD).2 hnotDProd with ⟨msg, herr⟩
        have hthird : (nativePromotion t s).checkedMulXP x.den yd =
            .error (.overflowError msg) := by
          rw [hmulXP]
          simp [castInteger, herr, Except.map]
        have hbJnz : bJ.val ≠ 0 := by
          intro hz
          exact hb0 (hbZero.mp hz)
        have hremOk :
            (nativePromotion t s).opsP.rem aJ bJ =
              .ok (JuliaLean.base.int.lit q (aJ.val.tmod bJ.val)) := by
          rw [hremOp]
          simp [hbJnz]
        have hmodOk :
            (nativePromotion t s).opsP.mod aJ bJ =
              .ok (JuliaLean.base.int.lit q (aJ.val.fmod bJ.val)) := by
          rw [hmodOp]
          simp [hbJnz]
        refine ⟨msg, ?_⟩
        rw [hrunExpand, hfirst, hsecond]
        cases floorMode <;>
          simp [hremOk, hmodOk, hthird, Bind.bind, Except.bind]
      · intro hb0 hfitD
        have hfitDProd :
            (Layer4.IntegerParameters.bits (t.promote q)).fits
              (x.den.val * yd.val) := by
          apply (hFitsX _).2
          simpa [hdVal] using hfitD
        obtain ⟨outD, hmulD, hvalD⟩ :=
          (hmixD.2 hpairD).1 hfitDProd
        let dJ : JInt q := hAbsX ▸ outD
        have hthird : (nativePromotion t s).checkedMulXP x.den yd = .ok dJ := by
          rw [hmulXP]
          simp [castInteger, dJ, hmulD, Except.map]
        have hdJVal : dJ.val = d := by
          calc
            dJ.val = outD.val := castInteger_val6 hAbsX outD
            _ = x.den.val * yd.val := hvalD
            _ = d := hdVal
        have hbJnz : bJ.val ≠ 0 := by
          intro hz
          exact hb0 (hbZero.mp hz)
        have hrFit : q.min ≤ r ∧ r ≤ q.max := by
          cases floorMode
          · have hr : r = aJ.val.tmod bJ.val := by simp [r, haJVal, hbJVal]
            rw [hr]
            exact JuliaLean.Proofs.base.int.tmod_fits aJ bJ
          · have hr : r = aJ.val.fmod bJ.val := by simp [r, haJVal, hbJVal]
            rw [hr]
            exact JuliaLean.Proofs.base.int.fmod_fits aJ bJ hbJnz
        let rJ : JInt q := JInt.lit q r
        have hrJVal : rJ.val = r := by
          change wrapInt q r = r
          exact wrapInt_of_inRange q r hrFit
        have hrunCtor : run = rational p rJ dJ := by
          rw [hrunExpand, hfirst, hsecond]
          cases floorMode
          · simp only [Bool.false_eq_true, if_false, Bind.bind, Except.bind]
            rw [hremOp]
            simp only [if_neg hbJnz, Except.bind]
            have hremEq : JuliaLean.base.int.lit q (aJ.val.tmod bJ.val) = rJ := by
              apply Subtype.ext
              rw [JuliaLean.Proofs.base.int.lit_of_fits
                (JuliaLean.Proofs.base.int.tmod_fits aJ bJ), hrJVal]
              simp [r, haJVal, hbJVal]
            rw [hremEq, hthird]
          · simp only [if_true, Bind.bind, Except.bind]
            rw [hmodOp]
            simp only [if_neg hbJnz, Except.bind]
            have hmodEq : JuliaLean.base.int.lit q (aJ.val.fmod bJ.val) = rJ := by
              apply Subtype.ext
              rw [JuliaLean.Proofs.base.int.lit_of_fits
                (JuliaLean.Proofs.base.int.fmod_fits aJ bJ hbJnz), hrJVal]
              simp [r, haJVal, hbJVal]
            rw [hmodEq, hthird]
        have hctor4 := Layer4.native_constructor_aux q rJ dJ
        have hctor : ConstructorContract p (rational p rJ dJ) r d := by
          rw [← hrJVal, ← hdJVal]
          change Layer4.ConstructorContract (.bits q)
            (Layer4.rational (.bits q) rJ dJ) rJ.val dJ.val
          exact Layer4.native_constructor_aux q rJ dJ
        rw [← hrunCtor] at hctor
        exact hctor

theorem mixed_remainders_aux : mixed_remainders := by
  unfold mixed_remainders
  intro t s x y hx hy
  exact ⟨by simpa using mixed_remainder_outcome_aux t s x y hx hy false,
    by simpa using mixed_remainder_outcome_aux t s x y hx hy true⟩

theorem mixed_remainders_proven : mixed_remainders := @mixed_remainders_aux

end Layer6
end JuliaLean.Proofs.base.rational
