import JuliaLean.base.twiceprecision
import JuliaLean.Registry.Types
import JuliaLean.Proofs.base.int

/-!
Independent mathematical specifications used in this folder.
These rational pairs describe mathematical values, not Julia machine arithmetic.
The implementation calls remain the supplied source models. A denominator of
zero is excluded whenever a property uses a pair as a finite rational.
-/

namespace JuliaLean.Proofs.base.twiceprecision.gaps

namespace Spec

open JuliaLean JuliaLean.base.range JuliaLean.base.float
open JuliaLean.Promotion (Fl)

abbrev Q := Int × Nat

def add (a b : Q) : Q :=
  (a.1 * (b.2 : Int) + b.1 * (a.2 : Int), a.2 * b.2)

def neg (a : Q) : Q := (-a.1, a.2)

def mulInt (a : Q) (k : Int) : Q := (a.1 * k, a.2)

abbrev eqQ (a b : Q) : Prop :=
  a.2 > 0 ∧ b.2 > 0 ∧ a.1 * (b.2 : Int) = b.1 * (a.2 : Int)

def round (T : FTy) (q : Q) : FV T := Fl.roundRat q.1 q.2 false

abbrev numEq {T : FTy} (x y : FV T) : Prop := eq_IEEEFloat x y = true

def sameResult {T : FTy} (actual : JlX (FV T)) (expected : FV T) : Prop :=
  ∃ value, actual = .ok value ∧ numEq value expected

theorem sameResult_ok {T : FTy} (x y : FV T) :
    sameResult (.ok x) y ↔ numEq x y := by
  simp [sameResult]

abbrev finite {T : FTy} (x : FV T) : Prop := x.isfinite = true

def small : FTy → Prop
  | .f16 => True
  | .f32 => True
  | .f64 => False

def literal (T : FTy) (n : Int) (d : Nat := 1) : FV T :=
  Fl.roundRat n d false

def i64 (n : Int) : JInt .i64 := JuliaLean.base.int.lit .i64 n

abbrev validIndex (len i : JInt .i64) : Prop := 1 ≤ i.val ∧ i.val ≤ len.val

abbrev validShape (len offset : JInt .i64) : Prop :=
  0 ≤ len.val ∧ 1 ≤ offset.val ∧ offset.val ≤ max 1 len.val

theorem fromI64_value (x : JInt .i64) :
    (JuliaLean.C.fromJInt x).toInt = x.val := by
  apply BitVec.toInt_ofInt_eq_self (by decide)
  · exact x.property.1
  · have h := x.property.2
    change x.val ≤ 9223372036854775807 at h
    change x.val < 9223372036854775808
    omega

theorem leI64 (a b : JInt .i64) :
    JuliaLean.base.int.leSame a b = decide (a.val ≤ b.val) := by
  change decide ((JuliaLean.C.fromJInt a).toInt ≤
    (JuliaLean.C.fromJInt b).toInt) = decide (a.val ≤ b.val)
  rw [fromI64_value, fromI64_value]

theorem ltI64 (a b : JInt .i64) :
    JuliaLean.base.int.ltSame a b = decide (a.val < b.val) := by
  change decide ((JuliaLean.C.fromJInt a).toInt <
    (JuliaLean.C.fromJInt b).toInt) = decide (a.val < b.val)
  rw [fromI64_value, fromI64_value]

theorem i64_one : (i64 1).val = 1 := by decide

theorem i64_zero : (i64 0).val = 0 := by decide


/-- At a valid reversed index, the relative machine offsets are exact negatives. -/
theorem reverseOffsetDifference (n offset i j : JInt .i64)
    (hoffset : 1 ≤ offset.val ∧ offset.val ≤ max 1 n.val)
    (hi : validIndex n i) (hj : j.val = n.val - i.val + 1) :
    let reversedOffset := JuliaLean.base.int.add (JuliaLean.base.int.sub n offset) (i64 1)
    (JuliaLean.base.int.sub j reversedOffset).val = -(JuliaLean.base.int.sub i offset).val := by
  have hnmax := n.property.2
  change n.val ≤ 9223372036854775807 at hnmax
  rcases hi with ⟨hi, hin⟩
  have hn : 1 ≤ n.val := by omega
  rw [Int.max_eq_right hn] at hoffset
  have exactWrap (z : Int) (h : -9223372036854775808 ≤ z ∧ z ≤ 9223372036854775807) :
      wrapInt .i64 z = z := wrapInt_of_inRange .i64 z h
  have hsub (a b : JInt .i64) :
      (JuliaLean.base.int.sub a b).val = wrapInt .i64 (a.val - b.val) :=
    JuliaLean.Proofs.base.int.sub_int_val a b
  have hoff : (JuliaLean.base.int.sub n offset).val = n.val - offset.val := by
    rw [hsub]
    apply exactWrap
    omega
  have hrev : (JuliaLean.base.int.add (JuliaLean.base.int.sub n offset) (i64 1)).val =
      n.val - offset.val + 1 := by
    change (JuliaLean.base.int.add_int (JuliaLean.base.int.sub n offset) (i64 1)).val = _
    rw [JuliaLean.Proofs.base.int.add_int_val, hoff, i64_one]
    apply exactWrap
    omega
  dsimp only
  rw [hsub, hrev, hsub,
    exactWrap (j.val - (n.val - offset.val + 1)) (by omega),
    exactWrap (i.val - offset.val) (by omega)]
  omega

/-- The exact affine value of the stored four Float64 fields. -/
def storedExact (r : JuliaLean.base.twiceprecision.SRLF64) (i : JInt .i64) : Q :=
  add (add r.ref.hi.toRat r.ref.lo.toRat)
    (mulInt (add r.step.hi.toRat r.step.lo.toRat) (i.val - r.offset.val))

/-- The independent rational specification in the comment introducing
`floatrange`, base/twiceprecision.jl:379-392. -/
def rationalGrid (start step : Int) (den : Nat) (i : Int) : Q :=
  (start + (i - 1) * step, den)

/-- Exact interpolation between finite endpoint values, prior to any rounding. -/
def interpolate (a b : Q) (j d : Nat) : Q :=
  let q := add (mulInt a ((d : Int) - j)) (mulInt b j)
  (q.1, q.2 * d)

end Spec
end JuliaLean.Proofs.base.twiceprecision.gaps
