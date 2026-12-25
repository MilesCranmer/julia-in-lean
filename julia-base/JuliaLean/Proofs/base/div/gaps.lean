import JuliaLean.base.div
import JuliaLean.base.float
import JuliaLean.Runtime.Float
import JuliaLean.Registry.Types
import JuliaLean.Reasonable
import JuliaLean.Proofs.base.float
import JuliaLean.Proofs.base.div
import JuliaLean.Proofs.base.complex.ieee.small_float_exactness

/-!
# Property gaps of `base/div.jl`: floating-point directed division

The registered division properties cover BitInteger division and the generic
dispatch order; none of them states what `div`, `fld` and `cld` must return for
`AbstractFloat` arguments. This file instantiates the source-mirrored
`div_AbstractFloat` (base/div.jl:480 at master) with the runtime IEEE intrinsics
of all three Julia float formats and states the directed-rounding
promise from the `div`/`fld`/`cld` docstrings: whenever the mathematical
quotient `x/y` lies strictly inside the exactly-representable integer range
(`eps(x/y) ≤ 1`, `base/div.jl:49-53,163-167,196-200`), directed division returns
the truncation, floor, or ceiling of the exact rational quotient.
-/

namespace JuliaLean.Proofs.base.div.gaps

open JuliaLean
open JuliaLean.Promotion (Fl)
open JuliaLean.base.float

/-! ## Instantiation of the float division methods

`rem(x::AbstractFloat, y::AbstractFloat, r)` for the three directed modes
(`base/div.jl:127-129`): `RoundToZero` is `rem` (IEEE remainder),
`RoundDown` is `mod`, `RoundUp` is `mod(x, -y)`. -/

def remFloatDirected {T : FTy} (x y : FV T) : RoundingMode → FV T
  | .ToZero => rem_IEEEFloat x y
  | .Down => mod_AbstractFloat x y
  | .Up => mod_AbstractFloat x (neg_IEEEFloat y)
  | _ => rem_IEEEFloat x y

/-- `div(x::T, y::T, r::RoundingMode) where {T<:AbstractFloat}` at master
`f755f49`, `base/div.jl:480`: `round(x / y - rem(x, y, r) / y)`, instantiated for
every Julia float format with the runtime IEEE intrinsics. -/
def divFloatDirected {T : FTy} (x y : FV T) (r : RoundingMode) : FV T :=
  JuliaLean.base.div.div_AbstractFloat div_IEEEFloat remFloatDirected sub_IEEEFloat
    round_Nearest_llvm x y r

/-! ## The exact rational quotient -/

/-- The mathematical quotient `x/y` as an exact rational with positive
denominator; `x`, `y` finite (their `toRat` decompositions), `y` nonzero. -/
def quotParts {T : FTy} (x y : FV T) : Int × Int :=
  let n := x.toRat.1 * (y.toRat.2 : Int)
  let d := (x.toRat.2 : Int) * y.toRat.1
  if d < 0 then (-n, -d) else (n, d)

/-- Ceiling division on exact rationals with positive denominator. -/
def ratCeil (n d : Int) : Int := -((-n).fdiv d)

/-- The docstring precondition `eps(x/y) ≤ 1`: the exact quotient lies strictly
below `maxintfloat(T) = 2^(significand bits)`, `base/float.jl` `MAXINTFLOAT`
and `base/div.jl:49-53`. -/
def quotInIntRange {T : FTy} (x y : FV T) : Prop :=
  0 < (quotParts x y).2 ∧
    ((quotParts x y).1.natAbs : Int) < (2 ^ (T.fmt.sb + 1) : Int) * (quotParts x y).2

/-- `div(x, y, r)` for the three directed modes returns the directed rounding of
the exact rational quotient whenever `eps(x/y) ≤ 1`. -/
def DivFloatDirectedExactFor
    (divide : (T : FTy) → FV T → FV T → RoundingMode → FV T) : Prop :=
  ∀ (T : FTy) (x y : FV T) (r : RoundingMode),
    r = .ToZero ∨ r = .Down ∨ r = .Up →
    x.isfinite → y.isfinite → (y.iszero = false) →
    quotInIntRange x y →
    let result := divide T x y r
    let exact := match r with
      | .ToZero => (quotParts x y).1.tdiv (quotParts x y).2
      | .Down => (quotParts x y).1.fdiv (quotParts x y).2
      | _ => ratCeil (quotParts x y).1 (quotParts x y).2
    result.isfinite = true ∧ result.toRat.1 = exact * (result.toRat.2 : Int)

def DivFloatDirectedExact : Prop :=
  DivFloatDirectedExactFor (fun _ => divFloatDirected)


open JuliaLean.Reasonable

/-- Both operands satisfy the requested float tier; output values remain unrestricted. -/
def DivFloatDirectedExactReasonable : Prop :=
  ∀ (T : FTy) (x y : FV T) (r : RoundingMode),
    ReasonableFl x → ReasonableFl y →
    r = .ToZero ∨ r = .Down ∨ r = .Up →
    x.isfinite → y.isfinite → (y.iszero = false) →
    quotInIntRange x y →
    let result := divFloatDirected x y r
    let exact := match r with
      | .ToZero => (quotParts x y).1.tdiv (quotParts x y).2
      | .Down => (quotParts x y).1.fdiv (quotParts x y).2
      | _ => ratCeil (quotParts x y).1 (quotParts x y).2
    result.isfinite = true ∧ result.toRat.1 = exact * (result.toRat.2 : Int)

theorem DivFloatDirectedExactReasonable_weaken :
    DivFloatDirectedExact → DivFloatDirectedExactReasonable := by
  intro h T x y r _ _
  apply h T x y r

/-- Rounding a complementary remainder on a grid with `2*m` steps per unit
cannot create a tie at one half if its divisor has fewer than `2*m` units. -/
theorem roundQuotient_midpoint {n d m : Nat} (hd : 0 < d) (hm : d < 2*m) :
    let q := Fl.roundQuotient (n*(2*m)) d
    (2*n < d → q < m) ∧ (d < 2*n → m < q) := by
  dsimp only
  let a := n*(2*m)
  let q := a / d
  let r := a % d
  have hr : r < d := Nat.mod_lt _ hd
  have ha : a = q*d+r := (Nat.div_add_mod' a d).symm
  have ha2 : 2*a = 2*(q*d)+2*r := by rw [ha, Nat.mul_add]
  have he : 2*a = (2*n)*(2*m) := by simp only [a, Nat.mul_assoc]
  have hlow (h : 2*n < d) : 2*a + d < (2*m)*d := by
    have hb := Nat.mul_le_mul_right (2*m) (show 2*n+1 ≤ d by omega)
    rw [Nat.add_mul, Nat.one_mul, ← he, Nat.mul_comm d] at hb
    omega
  have hhigh (h : d < 2*n) : (2*m)*d + d < 2*a := by
    have hb := Nat.mul_le_mul_right (2*m) (show d+1 ≤ 2*n by omega)
    rw [Nat.add_mul, Nat.one_mul, ← he, Nat.mul_comm d] at hb
    omega
  change (2*n < d → (if (2*r > d || (2*r == d && q % 2 == 1)) then q+1 else q) < m) ∧
    (d < 2*n → m < (if (2*r > d || (2*r == d && q % 2 == 1)) then q+1 else q))
  constructor
  · intro h
    have hb := hlow h
    split
    · rename_i hstep
      have hs : d ≤ 2*r := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hstep
        omega
      have hc : (2*(q+1))*d = 2*(q*d)+2*d := by
        simp only [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_assoc]
      have hlt : (2*(q+1))*d < (2*m)*d := by omega
      have := Nat.lt_of_mul_lt_mul_right hlt
      omega
    · have hlt : (2*q)*d < (2*m)*d := by
        rw [Nat.mul_assoc]
        omega
      have := Nat.lt_of_mul_lt_mul_right hlt
      omega
  · intro h
    have hb := hhigh h
    split
    · have hc : (2*(q+1))*d = 2*(q*d)+2*d := by
        simp only [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_assoc]
      have hlt : (2*m)*d < (2*(q+1))*d := by omega
      have := Nat.lt_of_mul_lt_mul_right hlt
      omega
    · rename_i hstep
      have hs : 2*r ≤ d := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hstep
        omega
      have hlt : (2*m)*d < (2*q)*d := by
        rw [Nat.mul_assoc 2 q d]
        omega
      have := Nat.lt_of_mul_lt_mul_right hlt
      omega

private theorem odd_dvd_mul_two_pow {a : Nat} (ha : a % 2 = 1) {n : Nat} (s : Nat)
    (h : a ∣ n * 2^s) : a ∣ n := by
  induction s with
  | zero => simpa using h
  | succ s ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at h
    obtain ⟨k, hk⟩ := h
    have he := congrArg (· % 2) hk
    rw [Nat.mul_mod (n * 2^s), Nat.mod_self, Nat.mul_zero, Nat.zero_mod,
      Nat.mul_mod a, ha, Nat.one_mul, Nat.mod_mod] at he
    have hhalf : k = 2*(k/2) := by omega
    apply ih
    refine ⟨k/2, Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) ?_⟩
    calc
      (n * 2^s)*2 = a*k := hk
      _ = a*(2*(k/2)) := congrArg (a * ·) hhalf
      _ = (a*(k/2))*2 := by ac_rfl

private theorem no_odd_dyadic_quotient {a b s p u : Nat}
    (hb : 0 < b) (ha : a < 2^p) (hu : 2^p ≤ u) (ho : u % 2 = 1) :
    ¬ a * 2^s = u*b := by
  intro h
  have hd : u ∣ a := odd_dvd_mul_two_pow ho s ⟨b, h⟩
  have hz : 0 < a := by
    by_cases he : a = 0
    · rw [he, Nat.zero_mul] at h
      have hp : 0 < u*b := Nat.mul_pos (by omega) hb
      exact False.elim (Nat.ne_of_gt hp h.symm)
    · omega
  have hle := Nat.le_of_dvd hz hd
  omega

/-- Near `maxintfloat`, an exact quotient of two `p`-bit significands cannot
be halfway between integers. Its reduced odd numerator exceeds the
dividend's entire significand. -/
theorem no_half_quotient_in_top_binade {a b s p q : Nat}
    (hb : 0 < b) (ha : a < 2^p) (hq : 2^p ≤ 2*q) :
    ¬ a * 2^(s+1) = (2*q+1)*b :=
  no_odd_dyadic_quotient hb ha (by omega) (by omega)

private theorem roundQuotient_nonTie (q r d : Nat)
    (hd : 0 < d) (hr : r < d) (ht : 2*r ≠ d) :
    Fl.roundQuotient (q*d+r) d = if d < 2*r then q+1 else q := by
  unfold Fl.roundQuotient
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr, Nat.add_comm (q*d) r,
    Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hr]
  simp [ht]

private theorem roundQuotient_reflect (n d z : Nat) (hd : 0 < d) (hn : n ≤ z*d)
    (he : z % 2 = 0 ∨ 2*(n%d) ≠ d) :
    Fl.roundQuotient n d + Fl.roundQuotient (z*d-n) d = z := by
  let q := n/d
  let r := n%d
  have hr : r < d := Nat.mod_lt n hd
  have hrep : q*d+r = n := Nat.div_add_mod' n d
  have hq : q ≤ z := Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm d z] using hn)
  by_cases hr0 : r = 0
  · have hz : z*d-n = (z-q)*d := by rw [← hrep, hr0, Nat.add_zero, Nat.sub_mul]
    rw [hz, Fl.roundQuotient_exact _ _ hd, ← hrep, hr0, Nat.add_zero, Fl.roundQuotient_exact _ _ hd]
    omega
  have hq' : q+1 ≤ z := by
    by_cases h : q = z
    · rw [h] at hrep
      omega
    · omega
  let q' := z-q-1
  have hQ : q*d+d+q'*d = z*d := by
    have h : q+1+q' = z := by dsimp only [q']; omega
    rw [← h, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have hz : z*d-n = q'*d+(d-r) := by omega
  have hstep' : Fl.roundQuotient n d = Fl.roundQuotient (q*d+r) d :=
    congrArg (fun t => Fl.roundQuotient t d) hrep.symm
  rw [hz, hstep']
  by_cases ht : 2*r = d
  · have hz2 : z%2 = 0 := he.resolve_right (fun h => h ht)
    have hc : 2*(d-r) = d := by omega
    have hr' : d-r < d := by omega
    have hstep (u t : Nat) (hl : t < d) (hh : 2*t = d) :
        Fl.roundQuotient (u*d+t) d = if u%2 = 1 then u+1 else u := by
      unfold Fl.roundQuotient
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hl, Nat.add_comm (u*d) t,
        Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hl]
      simp [hh]
    rw [hstep q r hr ht, hstep q' (d-r) hr' hc]
    dsimp only [q'] at *
    split <;> split <;> omega
  · rw [roundQuotient_nonTie _ _ _ hd hr ht,
      roundQuotient_nonTie _ _ _ hd (by omega : d-r < d) (by omega : 2*(d-r) ≠ d)]
    dsimp only [q'] at *
    split <;> split <;> omega

/-- With half-unit spacing the quarter and three-quarter cutoffs determine
which of the three quotient-grid points is selected. -/
theorem roundQuotient_half_grid {q r d : Nat}
    (hd : 0 < d) (hr : r < d) (h₁ : 4*r ≠ d) (h₃ : 4*r ≠ 3*d) :
    Fl.roundQuotient (2*(q*d+r)) d =
      if 4*r < d then 2*q else if 3*d < 4*r then 2*q+2 else 2*q+1 := by
  have he : 2*(q*d+r) = (2*q)*d+2*r := by
    rw [Nat.mul_add, Nat.mul_assoc]
  rw [he]
  by_cases ht : 2*r < d
  · rw [roundQuotient_nonTie _ _ _ hd ht (by omega)]
    by_cases hu : 4*r < d
    · rw [ite_eq_left hu, ite_eq_right (by omega : ¬ d < 2*(2*r))]
    · rw [ite_eq_right hu, ite_eq_right (by omega : ¬ 3*d < 4*r),
        ite_eq_left (by omega : d < 2*(2*r))]
  · have he' : (2*q)*d+2*r = (2*q+1)*d+(2*r-d) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [he', roundQuotient_nonTie _ _ _ hd (by omega) (by omega),
      ite_eq_right (by omega : ¬ 4*r < d)]
    by_cases hu : 3*d < 4*r
    · rw [ite_eq_left hu, ite_eq_left (by omega : d < 2*(2*r-d))]
    · rw [ite_eq_right hu, ite_eq_right (by omega : ¬ d < 2*(2*r-d))]

/-- A remainder correction that preserves the side of the quarter cutoffs
leaves the penultimate-binade subtraction within a quarter of the integer. -/
theorem quotient_cancel_half_grid {q r d : Nat} {v D : Int}
    (hd : 0 < d) (hr : r < d) (h₁ : 4*r ≠ d) (h₃ : 4*r ≠ 3*d)
    (hv : 0 ≤ v ∧ v ≤ D)
    (ha : 4*r < d → 4*v ≤ D) (hb : d < 4*r → D ≤ 4*v)
    (hc : 4*r < 3*d → 4*v ≤ 3*D) (he : 3*d < 4*r → 3*D ≤ 4*v) :
    let c := Fl.roundQuotient (2*(q*d+r)) d;
    -D ≤ (2*(c : Int)-4*(q : Int))*D-4*v ∧
      (2*(c : Int)-4*(q : Int))*D-4*v ≤ D := by
  dsimp only
  rw [roundQuotient_half_grid hd hr h₁ h₃]
  by_cases hl : 4*r < d
  · rw [ite_eq_left hl]
    have h := ha hl
    have hq : 2*((2*q : Nat) : Int)-4*(q : Int) = 0 := by omega
    rw [hq, Int.zero_mul]
    omega
  · rw [ite_eq_right hl]
    by_cases hu : 3*d < 4*r
    · rw [ite_eq_left hu]
      have h := he hu
      have hq : 2*((2*q+2 : Nat) : Int)-4*(q : Int) = 4 := by omega
      rw [hq]
      omega
    · rw [ite_eq_right hu]
      have hlo := hb (by omega)
      have hhi := hc (by omega)
      have hq : 2*((2*q+1 : Nat) : Int)-4*(q : Int) = 2 := by omega
      rw [hq]
      omega

/-- With unit spacing, the rounded quotient and the rounded remainder cancel
to the exact integer part. The remainder's grid must be fine enough to keep
it on the correct side of one half, including when the integer part is odd. -/
theorem roundQuotient_cancel_on_unit_grid {q r d m : Nat}
    (hq : 0 < q) (hd : 0 < d) (hr : r < d) (hm : d < 2*m) (ht : 2*r ≠ d) :
    Fl.roundQuotient
      (Fl.roundQuotient (q*d+r) d * (2*m) - Fl.roundQuotient (r*(2*m)) d) (2*m) = q := by
  let e := Fl.roundQuotient (r*(2*m)) d
  change Fl.roundQuotient (Fl.roundQuotient (q*d+r) d * (2*m) - e) (2*m) = q
  have hgrid : 0 < 2*m := by omega
  have hfloor : r*(2*m)/d < 2*m := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    simpa only [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hr hgrid
  have he : e ≤ 2*m := by
    simp only [e, Fl.roundQuotient]
    split <;> omega
  have hmid := roundQuotient_midpoint (n := r) hd hm
  rw [roundQuotient_nonTie q r d hd hr ht]
  by_cases hh : d < 2*r
  · have hme : m < e := hmid.2 hh
    have hdif : (q+1)*(2*m)-e = q*(2*m)+(2*m-e) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [ite_eq_left hh, hdif, roundQuotient_nonTie _ _ _ hgrid (by omega) (by omega),
      ite_eq_right (by omega : ¬ 2*m < 2*(2*m-e))]
  · have hem : e < m := hmid.1 (by omega)
    rw [ite_eq_right hh]
    by_cases hz : e = 0
    · rw [hz, Nat.sub_zero, ← Nat.add_zero (q*(2*m)),
        roundQuotient_nonTie _ _ _ hgrid hgrid (by omega)]
      simp [show ¬ 2*m < 2*0 by omega]
    · have hdif : q*(2*m)-e = (q-1)*(2*m)+(2*m-e) := by
        rw [Nat.sub_mul, Nat.one_mul]
        have hle : 2*m ≤ q*(2*m) := by
          simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2*m) (show 1 ≤ q by omega)
        omega
      rw [hdif, roundQuotient_nonTie _ _ _ hgrid (by omega) (by omega),
        ite_eq_left (by omega : 2*m < 2*(2*m-e))]
      omega

/-- Adding the rounded complementary remainder gives the ceiling counterpart
of unit-grid truncation when the exact quotient is not integral. -/
theorem roundQuotient_complement_on_unit_grid {q r d m : Nat}
    (hd : 0 < d) (hr : 0 < r) (hrd : r < d) (hm : d < 2*m) (ht : 2*r ≠ d) :
    Fl.roundQuotient
      (Fl.roundQuotient (q*d+r) d * (2*m) + Fl.roundQuotient ((d-r)*(2*m)) d) (2*m) = q+1 := by
  let e := Fl.roundQuotient ((d-r)*(2*m)) d
  change Fl.roundQuotient (Fl.roundQuotient (q*d+r) d * (2*m) + e) (2*m) = q+1
  have hgrid : 0 < 2*m := by omega
  have he : e ≤ 2*m := by
    have hp : (d-r)*(2*m)/d < 2*m := by
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      simpa only [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right (show d-r < d by omega) hgrid
    unfold e Fl.roundQuotient
    dsimp only
    split <;> omega
  have hmid := roundQuotient_midpoint (n := d-r) hd hm
  rw [roundQuotient_nonTie q r d hd hrd ht]
  by_cases hh : d < 2*r
  · have heL : e < m := hmid.1 (by omega)
    rw [ite_eq_left hh, roundQuotient_nonTie (q+1) e _ hgrid (by omega) (by omega),
      ite_eq_right (by omega : ¬ 2*m < 2*e)]
  · have heL : m < e := hmid.2 (by omega)
    rw [ite_eq_right hh]
    by_cases heq : e = 2*m
    · rw [heq, ← Nat.add_one_mul, ← Nat.add_zero ((q+1)*(2*m)),
        roundQuotient_nonTie _ _ _ hgrid hgrid (by omega)]
      simp [show ¬ 2*m < 2*0 by omega]
    · rw [roundQuotient_nonTie q e _ hgrid (by omega) (by omega),
        ite_eq_left (by omega : 2*m < 2*e)]

/-- In the top integer binade the exact quotient cannot land at a midpoint,
so fractional correction on the finer grid returns the truncating integer. -/
theorem quotient_cancel_top_binade (a b s p : Nat) (hb : 0 < b) (ha : a < 2^p)
    (hbp : b < 2^p) (h : 2^p ≤ 2*((a*2^s)/b)) :
    let n := a*2^s
    let m := 2^(p-1)
    Fl.roundQuotient
      (Fl.roundQuotient n b * (2*m) - Fl.roundQuotient ((n%b)*(2*m)) b) (2*m) = n/b := by
  let n := a*2^s
  let q := n/b
  let r := n%b
  let m := 2^(p-1)
  have hq : 0 < q := by
    change 2^p ≤ 2*q at h
    have hp := Nat.two_pow_pos p
    omega
  have he : q*b+r = n := Nat.div_add_mod' _ _
  have ht : 2*r ≠ b := by
    intro hr
    apply no_half_quotient_in_top_binade hb ha h
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    change n*2 = (2*q+1)*b
    calc
      n*2 = (q*b+r)*2 := congrArg (· * 2) he.symm
      _ = 2*(q*b)+2*r := by rw [Nat.add_mul, Nat.mul_comm (q*b), Nat.mul_comm r]
      _ = (2*q+1)*b := by rw [hr, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have hp : 0 < p := by
    cases p with
    | zero => simp at hbp; omega
    | succ => omega
  have hm : b < 2*m := by
    have hpow : 2^p = 2*m := by
      dsimp only [m]
      rw [show p = (p-1)+1 by omega, Nat.pow_succ, Nat.mul_comm]
      congr 2
    rwa [← hpow]
  have hc := roundQuotient_cancel_on_unit_grid hq hb (Nat.mod_lt n hb) hm ht
  change Fl.roundQuotient
    (Fl.roundQuotient n b * (2*m) - Fl.roundQuotient (r*(2*m)) b) (2*m) = q
  change Fl.roundQuotient
    (Fl.roundQuotient (q*b+r) b * (2*m) - Fl.roundQuotient (r*(2*m)) b) (2*m) = q at hc
  rw [he] at hc
  exact hc

private theorem quotient_half_error (n d : Nat) (hd : 0 < d) :
    2 * n ≤ (2 * Fl.roundQuotient n d + 1) * d ∧
    2 * Fl.roundQuotient n d * d ≤ 2 * n + d := by
  have hr := Nat.mod_lt n hd
  have hn := Nat.div_add_mod' n d
  unfold Fl.roundQuotient
  dsimp only
  split
  · rename_i h
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    omega
  · rename_i h
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    omega

private theorem roundQuotient_mono_same_denominator {n m d : Nat} (h : n ≤ m) :
    Fl.roundQuotient n d ≤ Fl.roundQuotient m d := by
  have hdiv := Nat.div_le_div_right (c := d) h
  have hn := JuliaLean.Proofs.base.float.roundQuotient_floor_bounds n d
  have hm := JuliaLean.Proofs.base.float.roundQuotient_floor_bounds m d
  by_cases hlt : n/d < m/d
  · omega
  have he : n/d = m/d := by omega
  have hnrep := Nat.mod_add_div n d
  have hmrep := Nat.mod_add_div m d
  rw [he] at hnrep
  have hrem : n%d ≤ m%d := by omega
  simp only [Fl.roundQuotient, he]
  split <;> split
  all_goals simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at *
  all_goals omega

/-- Integer rounding on a common grid preserves the order of exact ratios
even when their denominators differ. -/
theorem roundQuotient_mono_cross {n m d e : Nat}
    (hd : 0 < d) (he : 0 < e) (h : n*e ≤ m*d) :
    Fl.roundQuotient n d ≤ Fl.roundQuotient m e := by
  have hm := roundQuotient_mono_same_denominator (d := d*e) h
  have hs : Fl.roundQuotient (n*e) (d*e) = Fl.roundQuotient n d := by
    exact JuliaLean.Proofs.base.float.roundQuotient_scale n d e he
  have ht : Fl.roundQuotient (m*d) (d*e) = Fl.roundQuotient m e := by
    rw [Nat.mul_comm d e]
    exact JuliaLean.Proofs.base.float.roundQuotient_scale m e d hd
  rwa [hs, ht] at hm

/-- A ratio in an even grid point's closed Voronoi interval rounds to
that point, including either midpoint. -/
theorem roundQuotient_of_even_center {n d q : Nat} (hd : 0 < d)
    (hq : q % 2 = 0)
    (hl : (2*q)*d ≤ 2*n+d) (hu : 2*n ≤ (2*q)*d+d) :
    Fl.roundQuotient n d = q := by
  have hmod := Nat.mod_lt n hd
  have hrep := Nat.div_add_mod' n d
  let a := n/d
  let r := n%d
  change r < d at hmod
  change a*d+r = n at hrep
  rw [Nat.mul_assoc] at hl hu
  have hcases : a = q ∨ a+1 = q := by
    have hlo : a ≤ q := by
      apply Classical.byContradiction
      intro h
      have hh := Nat.mul_le_mul_right d (show 2*q+2 ≤ 2*a by omega)
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc] at hh
      omega
    have hhi : q ≤ a+1 := by
      apply Classical.byContradiction
      intro h
      have hh := Nat.mul_le_mul_right d (show 2*a+4 ≤ 2*q by omega)
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc] at hh
      omega
    omega
  have hnormal :
      Fl.roundQuotient n d = if 2*r > d || (2*r == d && a % 2 == 1) then a+1 else a := rfl
  rw [hnormal]
  rcases hcases with h | h
  · rw [h]
    have hr : 2*r ≤ d := by rw [h] at hrep; omega
    simp [hq, show ¬ d < 2*r by omega]
  · have hr : d ≤ 2*r := by
      rw [← h, Nat.add_mul, Nat.one_mul] at hl
      omega
    have ha : a % 2 = 1 := by omega
    by_cases he : 2*r = d
    · simp [he, ha, h]
    · simp [show d < 2*r by omega, h]

/-- Rounding an exact value within a quarter of an integer on a binary
grid of unit spacing or finer leaves it strictly within a half unit. -/
theorem roundQuotient_quarter_center {n d z j : Nat} (hd : 0 < d)
    (hl : 4*(z*d) ≤ 4*n+d) (hu : 4*n ≤ 4*(z*d)+d) :
    let P := 2^j
    let q := Fl.roundQuotient (n*P) d
    2*(z*P) < 2*q+P ∧ 2*q < 2*(z*P)+P := by
  let P := 2^j
  let q := Fl.roundQuotient (n*P) d
  change 2*(z*P) < 2*q+P ∧ 2*q < 2*(z*P)+P
  have hp := Nat.two_pow_pos j
  have h := quotient_half_error (n*P) d hd
  change 2*(n*P) ≤ (2*q+1)*d ∧ 2*q*d ≤ 2*(n*P)+d at h
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h
  have hL : 4*((z*P)*d) ≤ 4*(n*P)+P*d := by
    simpa only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm d P] using Nat.mul_le_mul_right P hl
  have hU : 4*(n*P) ≤ 4*((z*P)*d)+P*d := by
    simpa only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm d P] using Nat.mul_le_mul_right P hu
  by_cases hzero : j = 0
  · have hP : P = 1 := by simp [P, hzero]
    rw [hP, Nat.mul_one] at h hL hU ⊢
    have hq : q = z := by
      by_cases hgt : q < z
      · have hb := Nat.mul_le_mul_right d (show q+1 ≤ z by omega)
        rw [Nat.add_mul, Nat.one_mul] at hb
        omega
      · by_cases hlt : z < q
        · have hb := Nat.mul_le_mul_right d (show z+1 ≤ q by omega)
          rw [Nat.add_mul, Nat.one_mul] at hb
          omega
        · omega
    omega
  · by_cases hone : j = 1
    · have hP : P = 2 := by simp [P, hone]
      have he : q = z*P := by
        apply roundQuotient_of_even_center hd
        · rw [hP, Nat.mul_comm z 2]; omega
        · rw [Nat.mul_assoc, hP, Nat.mul_comm z 2, Nat.mul_assoc, Nat.mul_comm n 2]
          omega
        · rw [Nat.mul_assoc, hP, Nat.mul_comm z 2, Nat.mul_assoc, Nat.mul_comm n 2]
          omega
      omega
    · have hb : 4 ≤ P := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 2 ≤ j by omega)
      have hpd := Nat.mul_le_mul_right d hb
      have hlow : (2*(z*P))*d < (2*q+P)*d := by
        simp only [Nat.add_mul, Nat.mul_assoc 2]
        omega
      have hhigh : (2*q)*d < (2*(z*P)+P)*d := by
        simp only [Nat.add_mul, Nat.mul_assoc 2]
        omega
      exact ⟨(Nat.mul_lt_mul_right hd).mp hlow, (Nat.mul_lt_mul_right hd).mp hhigh⟩

private theorem roundQuotient_fraction_threshold {a b j c : Nat} (hb : 0 < b) (hj : 2 ≤ j) :
    (4*a ≤ c*b → 4*Fl.roundQuotient (a*2^j) b ≤ c*2^j) ∧
    (c*b ≤ 4*a → c*2^j ≤ 4*Fl.roundQuotient (a*2^j) b) := by
  let m := 2^(j-2)
  have hp : (2^j : Nat) = 4*m := by
    calc
      2^j = 2^(2+(j-2)) := congrArg (2^·) (by omega)
      _ = 4*m := by rw [Nat.pow_add]
  have he : Fl.roundQuotient ((c*m)*4) 4 = c*m :=
    JuliaLean.Promotion.Fl.roundQuotient_exact _ _ (by decide)
  have hd : c*2^j = 4*(c*m) := by rw [hp]; ac_rfl
  constructor
  · intro h
    rw [hd]
    apply Nat.mul_le_mul_left
    rw [← he]
    apply roundQuotient_mono_cross hb (by decide)
    calc
      (a*2^j)*4 = (4*a)*2^j := by ac_rfl
      _ ≤ (c*b)*2^j := Nat.mul_le_mul_right _ h
      _ = (c*m*4)*b := by rw [hp]; ac_rfl
  · intro h
    rw [hd]
    apply Nat.mul_le_mul_left
    rw [← he]
    apply roundQuotient_mono_cross (by decide) hb
    calc
      (c*m*4)*b = (c*b)*2^j := by rw [hp]; ac_rfl
      _ ≤ (4*a)*2^j := Nat.mul_le_mul_right _ h
      _ = (a*2^j)*4 := by ac_rfl

/-- If both grids have at least four steps per unit, their combined
rounding error in the subtraction is at most one quarter. -/
private theorem quotient_cancel_fine_grids (z a b P R : Nat)
    (hb : 0 < b) (hP : 4 ≤ P) (hR : 4 ≤ R) :
    let q := Fl.roundQuotient ((z*b+a)*P) b
    let v := Fl.roundQuotient (a*R) b
    let err : Int := (q : Int)*R-v*P-(z : Int)*(P*R : Nat);
    -(↑(P*R) : Int) ≤ 4*err ∧ 4*err ≤ (↑(P*R) : Int) := by
  let q := Fl.roundQuotient ((z*b+a)*P) b
  let v := Fl.roundQuotient (a*R) b
  let B : Int := b
  let K : Int := (P*R : Nat)
  let X : Int := ((z*b+a)*P : Nat)
  let Y : Int := (a*R : Nat)
  let err : Int := (q : Int)*R-v*P-(z : Int)*K
  have hb' : 0 < B := Int.natCast_pos.mpr hb
  have hq := quotient_half_error ((z*b+a)*P) b hb
  have hv := quotient_half_error (a*R) b hb
  have hqL : 2*X ≤ (2*(q : Int)+1)*B := by
    simpa only [X, Int.natCast_mul, Int.natCast_add, Int.natCast_one,
      show ((2 : Nat) : Int) = 2 from rfl] using (Int.ofNat_le.mpr hq.1)
  have hqU : 2*(q : Int)*B ≤ 2*X+B := by
    simpa only [X, Int.natCast_mul, Int.natCast_add,
      show ((2 : Nat) : Int) = 2 from rfl] using (Int.ofNat_le.mpr hq.2)
  have hvL : 2*Y ≤ (2*(v : Int)+1)*B := by
    simpa only [Y, Int.natCast_mul, Int.natCast_add, Int.natCast_one,
      show ((2 : Nat) : Int) = 2 from rfl] using (Int.ofNat_le.mpr hv.1)
  have hvU : 2*(v : Int)*B ≤ 2*Y+B := by
    simpa only [Y, Int.natCast_mul, Int.natCast_add,
      show ((2 : Nat) : Int) = 2 from rfl] using (Int.ofNat_le.mpr hv.2)
  have hLq := Int.mul_le_mul_of_nonneg_right hqL (Int.natCast_nonneg R)
  have hUq := Int.mul_le_mul_of_nonneg_right hqU (Int.natCast_nonneg R)
  have hLv := Int.mul_le_mul_of_nonneg_right hvL (Int.natCast_nonneg P)
  have hUv := Int.mul_le_mul_of_nonneg_right hvU (Int.natCast_nonneg P)
  have hex : X*(R : Int) = Y*(P : Int)+(z : Int)*K*B := by
    dsimp only [X, Y, K, B]
    simp only [Int.natCast_mul, Int.natCast_add, Int.add_mul]
    rw [Int.add_comm]
    congr 1 <;> ac_rfl
  have hK1n : 4*P ≤ P*R := by
    simpa only [Nat.mul_comm P 4] using Nat.mul_le_mul_left P hR
  have hK1 : (4 : Int)*P ≤ K := by
    simpa only [K, Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl]
      using (Int.ofNat_le.mpr hK1n)
  have hK2 : (4 : Int)*R ≤ K := by
    simpa only [K, Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl]
      using (Int.ofNat_le.mpr (Nat.mul_le_mul_right R hP))
  have hKP := Int.mul_le_mul_of_nonneg_right hK1 (Int.le_of_lt hb')
  have hKR := Int.mul_le_mul_of_nonneg_right hK2 (Int.le_of_lt hb')
  have heq : err*B = ((q : Int)*R)*B-((v : Int)*P)*B-((z : Int)*K)*B := by
    simp only [err, Int.sub_mul]
  let Q : Int := (q : Int)*R*B
  let V : Int := (v : Int)*P*B
  have hQL : 2*(X*(R : Int)) ≤ 2*Q+B*R := by
    simpa only [Q, Int.add_mul, Int.one_mul, Int.mul_assoc, Int.mul_comm B (R : Int)] using hLq
  have hQU : 2*Q ≤ 2*(X*(R : Int))+B*R := by
    simpa only [Q, Int.add_mul, Int.mul_assoc, Int.mul_comm B (R : Int)] using hUq
  have hVL : 2*(Y*(P : Int)) ≤ 2*V+B*P := by
    simpa only [V, Int.add_mul, Int.one_mul, Int.mul_assoc, Int.mul_comm B (P : Int)] using hLv
  have hVU : 2*V ≤ 2*(Y*(P : Int))+B*P := by
    simpa only [V, Int.add_mul, Int.mul_assoc, Int.mul_comm B (P : Int)] using hUv
  rw [hex] at hQL hQU
  rw [Int.mul_assoc 4, Int.mul_comm (P : Int) B] at hKP
  rw [Int.mul_assoc 4, Int.mul_comm (R : Int) B] at hKR
  change err*B = Q-V-(z : Int)*K*B at heq
  change -K ≤ 4*err ∧ 4*err ≤ K
  constructor <;> apply (Int.mul_le_mul_right hb').mp
  · rw [Int.neg_mul, Int.mul_assoc 4, heq]
    omega
  · rw [Int.mul_assoc 4, heq]
    omega

private theorem quotient_complement_reflection (z a b P : Nat)
    (hb : 0 < b) (ha : a < b) (hP : P % 2 = 0) :
    Fl.roundQuotient ((z*b+a)*P) b + Fl.roundQuotient ((z*b+(b-a))*P) b = (2*z+1)*P := by
  let Z := (2*z+1)*P
  have hrep : ((z*b+a)*P)+((z*b+(b-a))*P) = Z*b := by
    rw [← Nat.add_mul]
    have h : z*b+a+(z*b+(b-a)) = (2*z+1)*b := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.two_mul]
      omega
    rw [h]
    dsimp only [Z]
    ac_rfl
  have hp : Z%2 = 0 := by simp only [Z, Nat.mul_mod, hP, Nat.mul_zero, Nat.zero_mod]
  have h := roundQuotient_reflect ((z*b+a)*P) b Z hb (by omega) (Or.inl hp)
  rw [show Z*b-(z*b+a)*P = (z*b+(b-a))*P by omega] at h
  exact h

private theorem quotient_complement_fine (z a b P R : Nat)
    (hb : 0 < b) (ha : a < b) (hP : 4 ≤ P) (hPe : P%2 = 0) (hR : 4 ≤ R) :
    let q := Fl.roundQuotient ((z*b+a)*P) b
    let c := Fl.roundQuotient ((b-a)*R) b
    let K : Int := (P*R : Nat)
    let err := (q : Int)*R+c*P-((z : Int)+1)*K;
    -K ≤ 4*err ∧ 4*err ≤ K := by
  let q := Fl.roundQuotient ((z*b+a)*P) b
  let v := Fl.roundQuotient ((z*b+(b-a))*P) b
  let c := Fl.roundQuotient ((b-a)*R) b
  let K : Int := (P*R : Nat)
  have h := quotient_cancel_fine_grids z (b-a) b P R hb hP hR
  change -K ≤ 4*((v : Int)*R-c*P-(z : Int)*K) ∧ 4*((v : Int)*R-c*P-(z : Int)*K) ≤ K at h
  have hv : (q : Int)+(v : Int) = (2*(z : Int)+1)*P := by
    have ht := quotient_complement_reflection z a b P hb ha hPe
    simpa only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, show ((2 : Nat) : Int) = 2 from rfl]
      using congrArg (fun t : Nat => (t : Int)) ht
  have hp := congrArg (fun t : Int => t*(R : Int)) hv
  have hp' : (q : Int)*R+(v : Int)*R = (2*(z : Int)+1)*K := by
    simpa only [Int.add_mul, Int.mul_assoc, K, Int.natCast_mul] using hp
  have hK : ((z : Int)+1)*K = (z : Int)*K+K := by rw [Int.add_mul, Int.one_mul]
  have hf : (2*(z : Int)+1)*K = 2*((z : Int)*K)+K := by
    rw [Int.add_mul, Int.one_mul, Int.mul_assoc]
  rw [hf] at hp'
  change -K ≤ 4*((q : Int)*R+c*P-((z : Int)+1)*K) ∧
    4*((q : Int)*R+c*P-((z : Int)+1)*K) ≤ K
  rw [hK]
  omega

private theorem quotient_complement_half (z a b k : Nat)
    (hb : 0 < b) (ha : a < b) (hk : 2 ≤ k)
    (h₁ : 4*a ≠ b) (h₃ : 4*a ≠ 3*b) :
    let R := 2^k
    let q := Fl.roundQuotient (2*(z*b+a)) b
    let c := Fl.roundQuotient ((b-a)*R) b
    let err := (2*(q : Int)-4*((z : Int)+1))*(R : Int)+4*c;
    -(R : Int) ≤ err ∧ err ≤ (R : Int) := by
  let R := 2^k
  let c := Fl.roundQuotient ((b-a)*R) b
  have hcut (t : Nat) :
      (4*(b-a) ≤ t*b → 4*(c : Int) ≤ (t : Int)*R) ∧
      (t*b ≤ 4*(b-a) → (t : Int)*R ≤ 4*(c : Int)) := by
    have h := roundQuotient_fraction_threshold (a := b-a) (b := b) (c := t) hb hk
    exact ⟨fun ht => by exact_mod_cast h.1 ht, fun ht => by exact_mod_cast h.2 ht⟩
  have hcb : 4*(c : Int) ≤ 4*(R : Int) := (hcut 4).1 (by omega)
  have hcz := Int.natCast_nonneg c
  dsimp only
  change -(R : Int) ≤
    (2*(Fl.roundQuotient (2*(z*b+a)) b : Int)-4*((z : Int)+1))*R+4*c ∧
    (2*(Fl.roundQuotient (2*(z*b+a)) b : Int)-4*((z : Int)+1))*R+4*c ≤ (R : Int)
  rw [roundQuotient_half_grid hb ha h₁ h₃]
  by_cases hl : 4*a < b
  · rw [ite_eq_left hl, show 2*((2*z : Nat) : Int)-4*((z : Int)+1) = -4 by omega]
    have h := (hcut 3).2 (by omega)
    change (3 : Int)*R ≤ 4*(c : Int) at h
    rw [Int.neg_mul]
    omega
  rw [ite_eq_right hl]
  by_cases hh : 3*b < 4*a
  · rw [ite_eq_left hh, show 2*((2*z+2 : Nat) : Int)-4*((z : Int)+1) = 0 by omega,
      Int.zero_mul, Int.zero_add]
    have h := (hcut 1).1 (by omega)
    simpa only [Int.natCast_one, Int.one_mul] using
      (show -(R : Int) ≤ 4*(c : Int) ∧ 4*(c : Int) ≤ (1 : Int)*R from
        ⟨by have := Int.natCast_nonneg R; omega, h⟩)
  rw [ite_eq_right hh, show 2*((2*z+1 : Nat) : Int)-4*((z : Int)+1) = -2 by omega]
  have hl' := (hcut 1).2 (by omega)
  have hh' := (hcut 3).1 (by omega)
  simp only [Int.natCast_one, Int.one_mul] at hl'
  change 4*(c : Int) ≤ (3 : Int)*R at hh'
  rw [Int.neg_mul]
  omega

private theorem quotient_complement_unit_bound (z a b k : Nat)
    (hb : 0 < b) (ha : 0 < a) (hab : a < b) (hb' : b < 2^k) (hk : 0 < k)
    (ht : 2*a ≠ b) :
    let R := 2^k
    let q := Fl.roundQuotient (z*b+a) b
    let c := Fl.roundQuotient ((b-a)*R) b
    let W := q*R+c
    2*((z+1)*R) < 2*W+R ∧ 2*W < 2*((z+1)*R)+R := by
  let R := 2^k
  let c := Fl.roundQuotient ((b-a)*R) b
  let m := 2^(k-1)
  have hp : R = 2*m := by
    calc
      2^k = 2^((k-1).succ) := congrArg (2^·) (by omega)
      _ = 2*m := by rw [Nat.pow_succ, Nat.mul_comm]
  have hc : c ≤ R := by
    have h := (roundQuotient_fraction_threshold (a := b-a) (b := b) (c := 4)
      hb (show 2 ≤ k by
        by_cases h : k = 1
        · rw [h] at hb'
          simp only [Nat.pow_one] at hb'
          omega
        · omega)).1 (by omega)
    change 4*c ≤ 4*R at h
    omega
  have hs : b < 2*m := by rw [← hp]; exact hb'
  have hd := roundQuotient_midpoint (n := b-a) hb hs
  change 2*((z+1)*R) < 2*(Fl.roundQuotient (z*b+a) b*R+c)+R ∧
    2*(Fl.roundQuotient (z*b+a) b*R+c) < 2*((z+1)*R)+R
  rw [roundQuotient_nonTie z a b hb hab ht]
  by_cases h : b < 2*a
  · have hlow := hd.1 (by omega)
    rw [← hp] at hlow
    rw [ite_eq_left h]
    omega
  · have hhigh := hd.2 (by omega)
    rw [← hp] at hhigh
    rw [ite_eq_right h, Nat.add_mul, Nat.one_mul]
    omega

/-- Rounded quotient and remainder values on two nested grids cancel to
within half a quotient-grid step of the integral part. -/
theorem quotient_cancel_nested_grid (q r d p : Nat) (hd : 0 < d) :
    let c := 2 * Fl.roundQuotient ((q*d+r)*p) d
    let f := q*(2*p) + Fl.roundQuotient (r*(2*p)) d
    c ≤ f+1 ∧ f ≤ c+1 := by
  let c := 2 * Fl.roundQuotient ((q*d+r)*p) d
  let e := Fl.roundQuotient (r*(2*p)) d
  let f := q*(2*p)+e
  have hc := quotient_half_error ((q*d+r)*p) d hd
  have he := quotient_half_error (r*(2*p)) d hd
  have h₁ : 2*((q*d+r)*p) ≤ c*d+d := by
    simpa only [c, Nat.add_mul, Nat.one_mul] using hc.1
  have h₂ : c*d ≤ 2*((q*d+r)*p)+d := hc.2
  have h₃ : 2*(r*(2*p)) ≤ 2*(e*d)+d := by
    simpa only [e, Nat.add_mul, Nat.mul_assoc, Nat.one_mul] using he.1
  have h₄ : 2*(e*d) ≤ 2*(r*(2*p))+d := by
    simpa only [e, Nat.mul_assoc] using he.2
  have hq : 2*((q*d+r)*p) = q*(2*p)*d+r*(2*p) := by
    rw [Nat.add_mul, Nat.mul_add]
    congr 1 <;> ac_rfl
  have hf : f*d = q*(2*p)*d+e*d := Nat.add_mul _ _ _
  change c ≤ f+1 ∧ f ≤ c+1
  constructor
  · by_cases h : c ≤ f+1
    · exact h
    · have hm := Nat.mul_le_mul_right d (show f+2 ≤ c by omega)
      rw [Nat.add_mul] at hm
      omega
  · by_cases h : f ≤ c+1
    · exact h
    · have hm := Nat.mul_le_mul_right d (show c+2 ≤ f by omega)
      rw [Nat.add_mul] at hm
      omega

private theorem quotient_even_center (n a : Nat) (hl : 2*a ≤ n+1)
    (hu : n ≤ 2*a+1) (ha : a % 2 = 0) :
    Fl.roundQuotient n 2 = a := by
  by_cases h : n < 2*a
  · have hq : n / 2 = a-1 := by omega
    have hr : n % 2 = 1 := by omega
    have hp : (a-1) % 2 = 1 := by omega
    simp [Fl.roundQuotient, hq, hr, hp]
    omega
  · have hq : n / 2 = a := by omega
    have hr : n % 2 ≤ 1 := by omega
    simp [Fl.roundQuotient, hq, ha, show ¬ 2 < 2*(n%2) by omega]

/-- When the integral part is an even grid point, rounding the difference
on the coarser grid returns the integral part, including either midpoint. -/
theorem quotient_cancel_even_grid (q r d p : Nat) (hd : 0 < d) (hp : p % 2 = 0) :
    let c := 2 * Fl.roundQuotient ((q*d+r)*p) d
    let e := Fl.roundQuotient (r*(2*p)) d
    Fl.roundQuotient (c-e) 2 = q*p := by
  let c := 2 * Fl.roundQuotient ((q*d+r)*p) d
  let e := Fl.roundQuotient (r*(2*p)) d
  have h := quotient_cancel_nested_grid q r d p hd
  change c ≤ q*(2*p)+e+1 ∧ q*(2*p)+e ≤ c+1 at h
  rw [show q*(2*p) = 2*(q*p) by ac_rfl] at h
  apply quotient_even_center (c-e) (q*p) (by omega) (by omega)
  simp [Nat.mul_mod, hp]

open JuliaLean.Proofs.base.float in
/-- The source remainder divided by the original divisor is exactly the
fractional part of the rational truncating quotient. -/
theorem truncating_remainder_ratio (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : y.iszero = false) :
    let r := remFloatDirected x y .ToZero
    let q := quotParts x y
    let f := quotParts r y
    r.isfinite = true ∧ f.1*q.2 = (q.1.tmod q.2)*f.2 := by
  let r := rem_IEEEFloat x y
  have h := RemainderProofs.finiteRemainderExact_proven T x y hx hy hz
  unfold RemainderProofs.RemainderRelation at h
  let a := x.toRat.1
  let b := y.toRat.1
  let c := r.toRat.1
  let X : Int := x.toRat.2
  let Y : Int := y.toRat.2
  let R : Int := r.toRat.2
  let n := a*Y
  let d := X*b
  let m := c*Y
  let e := R*b
  have hr : r.isfinite = true := h.1
  have hrem := h.2.2.2.2.2
  change c*(X*Y) = (n-b*X*n.tdiv (b*X))*R at hrem
  have hc := congrArg (· * b) hrem
  have he : m*d = n.tmod d*e := by
    rw [Int.tmod_def]
    calc
      _ = (c*(X*Y))*b := by dsimp only [m, d]; ac_rfl
      _ = (n-b*X*n.tdiv (b*X))*R*b := hc
      _ = _ := by
        rw [show b*X = d by exact Int.mul_comm b X]
        rw [Int.mul_assoc, show R*b = e from rfl]
  have hX : 0 < X := Int.natCast_pos.mpr (Fl.toRat_key (good_fty T) x hx).1
  have hR : 0 < R := Int.natCast_pos.mpr (Fl.toRat_key (good_fty T) r hr).1
  change r.isfinite = true ∧
    (if e < 0 then (-m,-e) else (m,e)).1 * (if d < 0 then (-n,-d) else (n,d)).2 =
      ((if d < 0 then (-n,-d) else (n,d)).1.tmod (if d < 0 then (-n,-d) else (n,d)).2) *
        (if e < 0 then (-m,-e) else (m,e)).2
  refine ⟨hr, ?_⟩
  by_cases hb : b < 0
  · have hd : d < 0 := Int.mul_neg_of_pos_of_neg hX hb
    have he' : e < 0 := Int.mul_neg_of_pos_of_neg hR hb
    simp only [hd, he', ite_true, Int.neg_tmod, Int.tmod_neg, Int.neg_mul_neg]
    exact he
  · have hd : ¬ d < 0 := Int.not_lt.mpr (Int.mul_nonneg (Int.le_of_lt hX) (Int.not_lt.mp hb))
    have he' : ¬ e < 0 := Int.not_lt.mpr (Int.mul_nonneg (Int.le_of_lt hR) (Int.not_lt.mp hb))
    simpa only [hd, he', ite_false] using he

open JuliaLean.Proofs.base.float JuliaLean.C in
theorem divide_rounds_quotParts (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : y.iszero = false) :
    div_IEEEFloat x y = Fl.roundRat (quotParts x y).1 (quotParts x y).2.toNat
      (x.signbit != y.signbit) := by
  let b := y.toRat.1
  let X : Int := x.toRat.2
  let n := x.toRat.1 * (y.toRat.2 : Int)
  let d := X*b
  let p : Int × Int := if d < 0 then (-n,-d) else (n,d)
  have hX : 0 < X := Int.natCast_pos.mpr (Fl.toRat_key (good_fty T) x hx).1
  simp only [div_IEEEFloat, div_float, jlDivFloat, finishFloat_eq, floatDiv,
    Fl.isnan_of_finite hx, Fl.isnan_of_finite hy, Fl.isinf_of_finite hx, Fl.isinf_of_finite hy,
    hz, Bool.and_false, Bool.false_or, Bool.false_eq_true, ite_false]
  change (Fl.roundRat (if b < 0 then -n else n) (x.toRat.2*b.natAbs)
    (x.signbit != y.signbit) : FV T) = Fl.roundRat p.1 p.2.toNat (x.signbit != y.signbit)
  by_cases hb : b < 0
  · have hd : d < 0 := Int.mul_neg_of_pos_of_neg hX hb
    have he : ((x.toRat.2*b.natAbs : Nat) : Int) = -(X*b) := by
      rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hb), Int.mul_neg]
    have hden : x.toRat.2*b.natAbs = (-d).toNat := congrArg Int.toNat he
    simp only [p, hb, hd, ite_true, hden]
  · have hd : ¬ d < 0 := Int.not_lt.mpr (Int.mul_nonneg (Int.le_of_lt hX) (Int.not_lt.mp hb))
    have he : ((x.toRat.2*b.natAbs : Nat) : Int) = X*b := by
      rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonneg (Int.not_lt.mp hb)]
    have hden : x.toRat.2*b.natAbs = d.toNat := congrArg Int.toNat he
    simp only [p, hb, hd, ite_false, hden]

/-- The integer exponent of a ratio in a nonnegative binade follows from
its two exact power-of-two comparisons. -/
private theorem floorLog2Rat_of_binade {n d k : Nat} (hd : 0 < d)
    (hl : d*2^k ≤ n) (hh : n < d*2^(k+1)) :
    Fl.floorLog2Rat n d = (k : Int) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (Nat.mul_pos hd (Nat.two_pow_pos k)) hl
  have hbase := Nat.mul_le_mul_right (2^k) (Nat.log2_self_le (Nat.ne_of_gt hd))
  rw [← Nat.pow_add] at hbase
  have he := (Nat.le_log2 (Nat.ne_of_gt hn)).2 (Nat.le_trans hbase hl)
  have hbig := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := d)) (Nat.two_pow_pos (k+1))
  rw [← Nat.pow_add] at hbig
  have hlt := (Nat.log2_lt (Nat.ne_of_gt hn)).2 (Nat.lt_trans hh hbig)
  have hpow : (n.log2 : Int)-d.log2 = k ∨ (n.log2 : Int)-d.log2 = (k : Int)+1 := by omega
  rcases hpow with h | h
  · unfold Fl.floorLog2Rat
    simp only [h, Int.natCast_nonneg, ite_true, Int.toNat_natCast,
      Nat.not_lt.mpr hl, ite_false]
  · have hk : (0 : Int) ≤ (k : Int)+1 := by omega
    have hk' : ((k : Int)+1).toNat = k+1 := by omega
    unfold Fl.floorLog2Rat
    simp only [h, hk, ite_true, hk', hh, Int.add_sub_cancel]

open JuliaLean.Proofs.base.float in
private theorem floorLog2Rat_of_negative_binade {n d k : Nat} (hk : 0 < k)
    (hd : 0 < d) (hl : d ≤ n*2^k) (hh : n*2^k < 2*d) :
    Fl.floorLog2Rat n d = -(k : Int) := by
  have hn : n ≠ 0 := by
    intro he
    rw [he, Nat.zero_mul] at hl
    omega
  have hN := Nat.mul_ne_zero hn (Nat.ne_of_gt (Nat.two_pow_pos k))
  have hlo := (Nat.le_log2 hN).mpr (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt hd)) hl)
  have hhi := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n := d)) (by decide : 0 < 2)
  rw [show 2*2^(d.log2+1) = 2^(d.log2+2) by
    exact (Nat.mul_comm _ _).trans (Nat.pow_succ 2 (d.log2+1)).symm] at hhi
  have hu := (Nat.log2_lt hN).mpr (Nat.lt_trans hh hhi)
  rw [Fl.log2_mul_pow n k hn] at hlo hu
  have hcases : (n.log2 : Int)-d.log2 = -(k : Int) ∨
      (n.log2 : Int)-d.log2 = 1-(k : Int) := by omega
  unfold Fl.floorLog2Rat
  rcases hcases with h | h
  · simp only [h, show ¬ (0 : Int) ≤ -(k : Int) by omega, ite_false, Int.neg_neg,
      Int.toNat_natCast, Nat.not_lt.mpr hl]
  · have hhalf : n*2^(k-1) < d := by
      have hpow : n*2^k = (n*2^(k-1))*2 := by
        conv => lhs; rw [show k = k-1+1 by omega, Nat.pow_succ, ← Nat.mul_assoc]
      rw [hpow] at hh
      omega
    by_cases h1 : k = 1
    · subst k
      simp only [Int.natCast_one, Int.sub_self] at h
      simp only [h, Int.le_refl, ite_true, Int.toNat_zero, Nat.pow_zero, Nat.mul_one]
      simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at hhalf
      rw [ite_eq_left hhalf]
      rfl
    · have hk' : (-(1-(k : Int))).toNat = k-1 := by omega
      simp only [h, show ¬ (0 : Int) ≤ 1-(k : Int) by omega, ite_false, hk', hhalf, ite_true]
      omega

private theorem roundRat_grid_of_exponent (T : FTy) (n : Int) (d : Nat) (s : Bool)
    (hd : 0 < d) (hn : n ≠ 0) (j : Nat) (hj : j < T.fmt.bias+T.fmt.sb)
    (hE : Fl.floorLog2Rat n.natAbs d = (T.fmt.sb : Int)-j) :
    (Fl.roundRat n d s : FV T) =
      Fl.packRounded (decide (n < 0)) (Fl.roundQuotient (n.natAbs*2^j) d) (-(j : Int)) := by
  have hSB : (T.fmt.sb : Int) < (T.fmt.emax : Int)-T.fmt.bias := by cases T <;> decide
  unfold Fl.roundRat
  simp only [beq_iff_eq, Nat.ne_of_gt hd, hn, ite_false, hE,
    show ¬ (T.fmt.sb : Int)-j ≥ (T.fmt.emax : Int)-T.fmt.bias by omega,
    show ¬ (T.fmt.sb : Int)-j < -((T.fmt.bias : Int)+T.fmt.sb)-1 by omega,
    show (T.fmt.sb : Int)-j-T.fmt.sb = -(j : Int) by omega]
  rw [Int.max_eq_left (show 1-(T.fmt.bias : Int)-T.fmt.sb ≤ -(j : Int) by omega)]
  by_cases h0 : j = 0
  · simp [h0]
  · simp only [show ¬ (0 : Int) ≤ -(j : Int) by omega, ite_false, Int.neg_neg,
      Int.toNat_natCast]

private theorem normal_grid_payload (T : FTy) {a d : Nat} (hd : 0 < d)
    (hl : d*2^T.fmt.sb ≤ a) (hh : a < d*2^(T.fmt.sb+1)) :
    2^T.fmt.sb ≤ Fl.roundQuotient a d ∧ Fl.roundQuotient a d ≤ 2^(T.fmt.sb+1) := by
  have hL := (Nat.le_div_iff_mul_le hd).mpr (Nat.mul_comm d (2^T.fmt.sb) ▸ hl)
  have hU := (Nat.div_lt_iff_lt_mul hd).mpr (Nat.mul_comm d (2^(T.fmt.sb+1)) ▸ hh)
  have hR := JuliaLean.Proofs.base.float.roundQuotient_floor_bounds a d
  omega

/-- A rational of magnitude at least one and below `maxintfloat` rounds
on the grid of its exact magnitude binade. -/
theorem roundRat_normal_grid (T : FTy) (n : Int) (d : Nat) (s : Bool)
    (hd : 0 < d) (e : Nat) (he : e ≤ T.fmt.sb)
    (hl : d*2^e ≤ n.natAbs) (hh : n.natAbs < d*2^(e+1)) :
    let j := T.fmt.sb-e
    let q := Fl.roundQuotient (n.natAbs*2^j) d
    (Fl.roundRat n d s : FV T) = Fl.packRounded (decide (n < 0)) q (-(j : Int)) ∧
      2^T.fmt.sb ≤ q ∧ q ≤ 2^(T.fmt.sb+1) := by
  let j := T.fmt.sb-e
  let q := Fl.roundQuotient (n.natAbs*2^j) d
  have hn : n ≠ 0 := by
    have h := Nat.mul_pos hd (Nat.two_pow_pos e)
    omega
  have hE := floorLog2Rat_of_binade hd hl hh
  have hB : 0 < T.fmt.bias := by cases T <;> decide
  refine ⟨roundRat_grid_of_exponent T n d s hd hn j (by dsimp only [j]; omega)
    (by rw [hE]; dsimp only [j]; omega), ?_⟩
  · have heq : e+j = T.fmt.sb := by dsimp only [j]; omega
    have heq' : e+1+j = T.fmt.sb+1 := by omega
    have hlo := Nat.mul_le_mul_right (2^j) hl
    have hhi := Nat.mul_lt_mul_of_pos_right hh (Nat.two_pow_pos j)
    simp only [Nat.mul_assoc, ← Nat.pow_add, heq] at hlo
    simp only [Nat.mul_assoc, ← Nat.pow_add, heq'] at hhi
    exact normal_grid_payload T hd hlo hhi

private theorem roundRat_negative_grid (T : FTy) (n : Int) (d : Nat) (s : Bool)
    (hd : 0 < d) (k : Nat) (hk : 0 < k) (hB : k < T.fmt.bias)
    (hl : d ≤ n.natAbs*2^k) (hh : n.natAbs*2^k < 2*d) :
    let j := T.fmt.sb+k
    let q := Fl.roundQuotient (n.natAbs*2^j) d
    (Fl.roundRat n d s : FV T) = Fl.packRounded (decide (n < 0)) q (-(j : Int)) ∧
      2^T.fmt.sb ≤ q ∧ q ≤ 2^(T.fmt.sb+1) := by
  let j := T.fmt.sb+k
  have hE := floorLog2Rat_of_negative_binade hk hd hl hh
  have hn : n ≠ 0 := by intro hn; simp [hn] at hl; omega
  refine ⟨roundRat_grid_of_exponent T n d s hd hn j (by dsimp only [j]; omega)
    (by rw [hE]; dsimp only [j]; omega), ?_⟩
  have hlo := Nat.mul_le_mul_right (2^T.fmt.sb) hl
  have hhi := Nat.mul_lt_mul_of_pos_right hh (Nat.two_pow_pos T.fmt.sb)
  apply normal_grid_payload T hd
  · simpa only [Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm k T.fmt.sb, j] using hlo
  · calc
      n.natAbs*2^j = (n.natAbs*2^k)*2^T.fmt.sb := by
        rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm k]
      _ < (2*d)*2^T.fmt.sb := hhi
      _ = d*2^(T.fmt.sb+1) := by rw [Nat.pow_succ]; ac_rfl

theorem division_rounds_normal_grid (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : y.iszero = false)
    (hd : 0 < (quotParts x y).2) (e : Nat) (he : e ≤ T.fmt.sb)
    (hl : (quotParts x y).2.toNat*2^e ≤ (quotParts x y).1.natAbs)
    (hh : (quotParts x y).1.natAbs < (quotParts x y).2.toNat*2^(e+1)) :
    let n := (quotParts x y).1
    let d := (quotParts x y).2.toNat
    let j := T.fmt.sb-e
    let q := Fl.roundQuotient (n.natAbs*2^j) d
    div_IEEEFloat x y = Fl.packRounded (decide (n < 0)) q (-(j : Int)) ∧
      2^T.fmt.sb ≤ q ∧ q ≤ 2^(T.fmt.sb+1) := by
  rw [divide_rounds_quotParts T x y hx hy hz]
  exact roundRat_normal_grid T _ _ _ (by omega) e he hl hh

open JuliaLean.Promotion (Fl.key Fmt.den Fmt.den_pos) in
open JuliaLean.Proofs.base.float in
/-- A normal rounded significand decodes to
its exact grid value, including when rounding carries into the next binade. -/
theorem pack_normal_grid_value (T : FTy) (s : Bool) (q j : Nat)
    (hj : j < T.fmt.bias+T.fmt.sb) (hq : 2^T.fmt.sb ≤ q ∧ q ≤ 2^(T.fmt.sb+1)) :
    let r : FV T := Fl.packRounded s q (-(j : Int))
    r.isfinite = true ∧ r.toRat.1*(2^j : Nat) =
      (if s then -(q : Int) else (q : Int))*(r.toRat.2 : Int) := by
  let f := T.fmt
  let B := f.bias+f.sb-j
  let r : FV T := Fl.packRounded s q (-(j : Int))
  have hB : 1 ≤ B := by
    dsimp only [B, f]
    omega
  have hcap : f.bias+f.sb+1 < f.emax := by cases T <;> decide
  have hmax := (good_fty T).emax_succ
  change f.emax+1 = 2^f.eb at hmax
  have hBcap : B+1 < f.emax := by dsimp only [B]; omega
  have hBI : -(j : Int)+f.bias+f.sb = (B : Int) := by dsimp only [B, f]; omega
  change 2^f.sb ≤ q ∧ q ≤ 2^(f.sb+1) at hq
  have heq : ∃ u v : Nat, r = Fl.pack s (B+u) v ∧ B+u < f.emax ∧ v < 2^f.sb ∧
      (v+2^f.sb)*2^u = q := by
    by_cases hc : q < 2^(f.sb+1)
    · refine ⟨0, q-2^f.sb, ?_, by omega, ?_, ?_⟩
      · unfold r
        change (Fl.packRounded s q (-(j : Int)) : Fl f) = _
        rw [Fl.packRounded_normal (f := f) s q _ hq.1 hc (by omega), hBI,
          Int.toNat_natCast, Nat.add_zero]
      · rw [Nat.pow_succ] at hc
        omega
      · simp only [Nat.pow_zero, Nat.mul_one]
        omega
    · have hqeq : q = 2^(f.sb+1) := by omega
      have hdiv : q/2 = 2^f.sb := by rw [hqeq, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
      have hq0 : q ≠ 0 := by have := Nat.two_pow_pos f.sb; omega
      refine ⟨1, 0, ?_, hBcap, Nat.two_pow_pos _, ?_⟩
      · have hE : -(j : Int)+1+f.bias+f.sb = (B+1 : Nat) := by omega
        change (Fl.packRounded s q (-(j : Int)) : Fl f) = Fl.pack s (B+1) 0
        unfold Fl.packRounded
        simp only [beq_iff_eq, hq0, ite_false, show 2^(f.sb+1) ≤ q by omega,
          ite_true, hdiv, hE, Int.toNat_natCast, show ¬ ((B+1 : Nat) : Int) ≥ f.emax by omega,
          Nat.lt_irrefl, Nat.sub_self, Nat.add_zero, Fl.pack, Bool.false_and]
      · rw [hqeq, Nat.pow_succ, Nat.zero_add]
        rfl
  obtain ⟨u, v, hpack, hBu, hv, hqv⟩ := heq
  have hp := Fl.pack_parts (f := f) s (B+u) v (by omega) hv
  have hf : r.isfinite = true := by
    change Fl.isfinite r = true
    rw [hpack]
    change ((Fl.pack s (B+u) v : Fl f).expField != f.emax) = true
    simp only [hp.2.1, bne_iff_ne]
    omega
  have hkey := Fl.pack_key (f := f) s (B+u) v (by omega) hv
  have hpow : B+u-1+j = u+(f.bias+f.sb-1) := by dsimp only [B]; omega
  have hK : (v+2^f.sb)*2^(B+u-1)*2^j = q*f.den := by
    rw [Nat.mul_assoc, ← Nat.pow_add, hpow, Nat.pow_add, ← Nat.mul_assoc, hqv]
    rfl
  have hk : r.key*(2^j : Nat) = (if s then -(q : Int) else (q : Int))*(f.den : Int) := by
    rw [hpack, hkey, ite_eq_right (by omega : B+u ≠ 0)]
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, Int.neg_mul, ← Int.natCast_mul, hK]
  refine ⟨hf, ?_⟩
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr (Fmt.den_pos f)))
  rw [Int.mul_assoc, Int.mul_comm (2^j : Nat) (f.den : Int), ← Int.mul_assoc,
    (Fl.toRat_key (good_fty T) r hf).2]
  change (r.key*(r.toRat.2 : Int))*(2^j : Nat) = _
  rw [Int.mul_right_comm, hk]
  ac_rfl

private theorem roundRat_negative_grid_value (T : FTy) (n : Int) (d : Nat) (s : Bool)
    (hd : 0 < d) (k : Nat) (hk : 0 < k) (hB : k < T.fmt.bias)
    (hl : d ≤ n.natAbs*2^k) (hh : n.natAbs*2^k < 2*d) :
    let j := T.fmt.sb+k
    let q := Fl.roundQuotient (n.natAbs*2^j) d
    let r : FV T := Fl.roundRat n d s
    r.isfinite = true ∧ r.toRat.1*(2^j : Nat) =
      (if n < 0 then -(q : Int) else (q : Int))*(r.toRat.2 : Int) := by
  obtain ⟨hpack, hq⟩ := roundRat_negative_grid T n d s hd k hk hB hl hh
  dsimp only at hpack hq ⊢
  rw [hpack]
  simpa only [decide_eq_true_eq] using
    pack_normal_grid_value T (decide (n < 0)) _ (T.fmt.sb+k) (by omega) hq

private theorem choose_fractional_binade {a d k : Nat} (h : d ≤ a*2^k)
    (ha : a < d) :
    ∃ j : Nat, 0 < j ∧ j ≤ k ∧ d ≤ a*2^j ∧ a*2^j < 2*d := by
  induction k with
  | zero => simp only [Nat.pow_zero, Nat.mul_one] at h; omega
  | succ k ih =>
    by_cases hp : d ≤ a*2^k
    · obtain ⟨j, hj, hjk, hl, hh⟩ := ih hp
      exact ⟨j, hj, by omega, hl, hh⟩
    · refine ⟨k+1, by omega, by omega, h, ?_⟩
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm 2 d]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by decide)

/-- A nonzero fractional residue over a format-width denominator always
rounds on a normal grid, even in Float16. -/
theorem roundRat_residue_grid (T : FTy) (n : Int) (d b a : Nat) (s : Bool)
    (hd : 0 < d) (hb : 0 < b) (hB : b < 2^(T.fmt.sb+1))
    (ha : 0 < a) (hab : a < b) (hc : n.natAbs*b = a*d) :
    ∃ k : Nat, 0 < k ∧ k ≤ T.fmt.sb+1 ∧
      let j := T.fmt.sb+k
      let q := Fl.roundQuotient (a*2^j) b
      let r : FV T := Fl.roundRat n d s
      r.isfinite = true ∧ r.toRat.1*(2^j : Nat) =
        (if n < 0 then -(q : Int) else (q : Int))*(r.toRat.2 : Int) := by
  have hb' : b ≤ a*2^(T.fmt.sb+1) := Nat.le_trans (by omega)
    (Nat.le_mul_of_pos_left _ ha)
  obtain ⟨k, hk, hkB, hL, hU⟩ := choose_fractional_binade hb' hab
  have hbias : T.fmt.sb+1 < T.fmt.bias := by cases T <;> decide
  have hkn : (n.natAbs*2^k)*b = (a*2^k)*d := calc
    _ = (n.natAbs*b)*2^k := by ac_rfl
    _ = _ := by rw [hc]; ac_rfl
  have hln : d ≤ n.natAbs*2^k := by
    apply Nat.le_of_mul_le_mul_right _ hb
    rw [hkn, Nat.mul_comm d b]
    exact Nat.mul_le_mul_right d hL
  have hun : n.natAbs*2^k < 2*d := by
    apply (Nat.mul_lt_mul_right hb).mp
    rw [hkn]
    simpa only [Nat.mul_assoc, Nat.mul_comm d b] using Nat.mul_lt_mul_of_pos_right hU hd
  have hv := roundRat_negative_grid_value T n d s hd k hk (by omega) hln hun
  let j := T.fmt.sb+k
  have hq : Fl.roundQuotient (n.natAbs*2^j) d = Fl.roundQuotient (a*2^j) b := by
    have he : (n.natAbs*2^j)*b = (a*2^j)*d := calc
      _ = (n.natAbs*b)*2^j := by ac_rfl
      _ = _ := by rw [hc]; ac_rfl
    exact Nat.le_antisymm (roundQuotient_mono_cross hd hb (Nat.le_of_eq he))
      (roundQuotient_mono_cross hb hd (Nat.le_of_eq he.symm))
  refine ⟨k, hk, hkB, ?_⟩
  dsimp only at hv ⊢
  change Fl.roundQuotient (n.natAbs*2^j) d = Fl.roundQuotient (a*2^j) b at hq
  rwa [hq] at hv

/-- Rounding a reduced residue preserves weak order at quarter-grid
thresholds and strict order at one half. -/
theorem roundRat_residue_threshold (T : FTy) (n : Int) (d b a : Nat) (s : Bool)
    (hd : 0 < d) (hb : 0 < b) (hB : b < 2^(T.fmt.sb+1))
    (ha : 0 < a) (hab : a < b) (hc : n.natAbs*b = a*d) :
    let r : FV T := Fl.roundRat n d s
    let N := r.toRat.1.natAbs
    let D := r.toRat.2
    r.isfinite = true ∧ N ≤ D ∧ (2*a < b → 2*N < D) ∧ (b < 2*a → D < 2*N) ∧
      (∀ c : Nat, (4*a ≤ c*b → 4*N ≤ c*D) ∧ (c*b ≤ 4*a → c*D ≤ 4*N)) ∧
      r.toRat.1 = if n < 0 then -(N : Int) else (N : Int) := by
  let r : FV T := Fl.roundRat n d s
  let N := r.toRat.1.natAbs
  let D := r.toRat.2
  obtain ⟨k, hk, _, hf, hv⟩ := roundRat_residue_grid T n d b a s hd hb hB ha hab hc
  let j := T.fmt.sb+k
  let P := 2^j
  let q := Fl.roundQuotient (a*P) b
  have hv' := congrArg Int.natAbs hv
  have hv'' : N*P = q*D := by
    by_cases hn : n < 0 <;>
      simpa only [hn, ite_true, ite_false, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
        using hv'
  have hsb : 1 ≤ T.fmt.sb := by cases T <;> decide
  have hj : 2 ≤ j := by dsimp only [j]; omega
  have hp : 0 < P := Nat.two_pow_pos _
  have hm : b < P := Nat.lt_of_lt_of_le hB
    (Nat.pow_le_pow_right (by decide) (show T.fmt.sb+1 ≤ j by dsimp only [j]; omega))
  have hD := (JuliaLean.Promotion.Fl.toRat_key (JuliaLean.Proofs.base.float.good_fty T) r hf).1
  have hq : 4*q ≤ 4*P :=
    (roundQuotient_fraction_threshold (a := a) (c := 4) hb hj).1 (by omega)
  have hP : P = 2*2^(j-1) := by
    dsimp only [P]
    rw [show j = j-1+1 by omega, Nat.pow_succ, Nat.mul_comm]
    congr 2
  have hh := roundQuotient_midpoint (n := a) (d := b) (m := 2^(j-1)) hb (hP ▸ hm)
  change r.isfinite = true ∧ N ≤ D ∧ (2*a < b → 2*N < D) ∧ (b < 2*a → D < 2*N) ∧ _
  refine ⟨hf, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hp
    rw [hv'', Nat.mul_comm D P]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro h
    apply (Nat.mul_lt_mul_right hp).mp
    rw [Nat.mul_assoc, hv'', Nat.mul_comm D P, ← Nat.mul_assoc 2 q D]
    apply Nat.mul_lt_mul_of_pos_right _ hD
    have hh' := hh.1 h
    rw [← hP] at hh'
    change q < 2^(j-1) at hh'
    omega
  · intro h
    apply (Nat.mul_lt_mul_right hp).mp
    rw [Nat.mul_assoc, hv'', Nat.mul_comm D P, ← Nat.mul_assoc 2 q D]
    apply Nat.mul_lt_mul_of_pos_right _ hD
    have hh' := hh.2 h
    rw [← hP] at hh'
    change 2^(j-1) < q at hh'
    omega
  · intro c
    have ht := roundQuotient_fraction_threshold (a := a) (c := c) hb hj
    constructor
    · intro h
      apply Nat.le_of_mul_le_mul_right _ hp
      rw [Nat.mul_assoc, Nat.mul_assoc, hv'', Nat.mul_comm D P, ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (ht.1 h)
    · intro h
      apply Nat.le_of_mul_le_mul_right _ hp
      rw [Nat.mul_assoc, Nat.mul_assoc, hv'', Nat.mul_comm D P, ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (ht.2 h)
  · have hp' := Int.natCast_pos.mpr hp
    change r.toRat.1*(P : Int) = (if n < 0 then -(q : Int) else (q : Int))*D at hv
    by_cases hn : n < 0
    · have hs : r.toRat.1 ≤ 0 := by
        apply (Int.mul_le_mul_right hp').mp
        rw [hv, ite_eq_left hn, Int.zero_mul]
        exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)
      rw [ite_eq_left hn]
      change r.toRat.1 = -(N : Int)
      simp only [N, Int.ofNat_natAbs_of_nonpos hs, Int.neg_neg]
    · have hs : 0 ≤ r.toRat.1 := by
        apply (Int.mul_le_mul_right hp').mp
        rw [hv, ite_eq_right hn, Int.zero_mul]
        exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      rw [ite_eq_right hn]
      change r.toRat.1 = (N : Int)
      exact (Int.ofNat_natAbs_of_nonneg hs).symm

/-- Decoded value of the first division throughout the normal quotient binades. -/
theorem division_normal_grid_value (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : y.iszero = false)
    (hd : 0 < (quotParts x y).2) (e : Nat) (he : e ≤ T.fmt.sb)
    (hl : (quotParts x y).2.toNat*2^e ≤ (quotParts x y).1.natAbs)
    (hh : (quotParts x y).1.natAbs < (quotParts x y).2.toNat*2^(e+1)) :
    let r := div_IEEEFloat x y
    let n := (quotParts x y).1
    let j := T.fmt.sb-e
    let q := Fl.roundQuotient (n.natAbs*2^j) (quotParts x y).2.toNat
    r.isfinite = true ∧ r.toRat.1*(2^j : Nat) =
      (if n < 0 then -(q : Int) else (q : Int))*(r.toRat.2 : Int) := by
  obtain ⟨hpack, hlo, hhi⟩ := division_rounds_normal_grid T x y hx hy hz hd e he hl hh
  dsimp only at hpack hlo hhi ⊢
  rw [hpack]
  have hb : 0 < T.fmt.bias := by cases T <;> decide
  simpa only [decide_eq_true_eq] using
    pack_normal_grid_value T (decide ((quotParts x y).1 < 0)) _ (T.fmt.sb-e)
      (by omega) ⟨hlo, hhi⟩

open JuliaLean.Proofs.base.float in
/-- The first floating division in the top integer binade rounds directly
to integer units, including a carry into the next binade. -/
theorem division_top_integer (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : y.iszero = false)
    (hr : quotInIntRange x y)
    (hl : 2^T.fmt.sb ≤ (quotParts x y).1.natAbs/(quotParts x y).2.toNat) :
    let r := div_IEEEFloat x y
    let n := (quotParts x y).1
    let q := Fl.roundQuotient n.natAbs (quotParts x y).2.toNat
    let j : Int := if n < 0 then -(q : Int) else (q : Int)
    r.isfinite = true ∧ r.toRat.1 = j*(r.toRat.2 : Int) := by
  let n := (quotParts x y).1
  let d := (quotParts x y).2.toNat
  have hd : 0 < d := by have h := hr.1; omega
  have hv : n.natAbs < d * 2^(T.fmt.sb+1) := by
    have h := hr.2
    have hD : (d : Int) = (quotParts x y).2 := by have h := hr.1; omega
    apply Int.ofNat_lt.mp
    simpa only [Int.natCast_mul, Int.natCast_pow, hD, Int.mul_comm,
      show ((2 : Nat) : Int) = 2 from rfl] using h
  have hlo : d*2^T.fmt.sb ≤ n.natAbs := by
    simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp hl
  simpa only [Nat.sub_self, Nat.pow_zero, Int.natCast_one, Int.mul_one, Nat.mul_one] using
    division_normal_grid_value T x y hx hy hz hr.1 T.fmt.sb (Nat.le_refl _) hlo hv

open JuliaLean.Promotion (Fmt.den Fmt.den_pos Fl.key) in
open JuliaLean.Proofs.base.float in
/-- For a quotient of magnitude at least one, the exact magnitude is a
ratio of two format-width significands with a nonnegative dividend shift. -/
theorem quotient_significands (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (hd : 0 < (quotParts x y).2)
    (hge : (quotParts x y).2.toNat ≤ (quotParts x y).1.natAbs) :
    ∃ a b s : Nat, a < 2^(T.fmt.sb+1) ∧ 0 < b ∧ b < 2^(T.fmt.sb+1) ∧
      (quotParts x y).1.natAbs*b = (a*2^s)*(quotParts x y).2.toNat := by
  let p := quotParts x y
  let X := x.key.natAbs
  let Y := y.key.natAbs
  let a := x.frac + if x.expField = 0 then 0 else 2^T.fmt.sb
  let b := y.frac + if y.expField = 0 then 0 else 2^T.fmt.sb
  let D := T.fmt.den
  have hX := congrArg Int.natAbs (Fl.toRat_key (good_fty T) x hx).2
  have hY := congrArg Int.natAbs (Fl.toRat_key (good_fty T) y hy).2
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hX hY
  change x.toRat.1.natAbs*D = X*x.toRat.2 at hX
  change y.toRat.1.natAbs*D = Y*y.toRat.2 at hY
  have hp : p.1.natAbs = x.toRat.1.natAbs*y.toRat.2 ∧ p.2.natAbs = x.toRat.2*y.toRat.1.natAbs := by
    dsimp only [p, quotParts]
    split <;> simp [Int.natAbs_mul]
  have hpn : p.2.natAbs = p.2.toNat := by change 0 < p.2 at hd; omega
  have he : p.1.natAbs*Y = p.2.toNat*X := by
    apply Nat.eq_of_mul_eq_mul_right (Fmt.den_pos T.fmt)
    change (p.1.natAbs*Y)*D = (p.2.toNat*X)*D
    rw [← hpn, hp.1, hp.2]
    calc
      _ = (x.toRat.1.natAbs*D)*(Y*y.toRat.2) := by ac_rfl
      _ = (X*x.toRat.2)*(y.toRat.1.natAbs*D) := by rw [hX, hY]
      _ = _ := by ac_rfl
  have hdy : 0 < p.2.toNat := by change 0 < p.2 at hd; omega
  have hxy : Y ≤ X := by
    apply Nat.le_of_mul_le_mul_right _ hdy
    rw [Nat.mul_comm Y, Nat.mul_comm X, ← he]
    exact Nat.mul_le_mul_right Y hge
  have hm : y.magnitude ≤ x.magnitude := by
    by_cases h : y.magnitude ≤ x.magnitude
    · exact h
    · change y.key.natAbs ≤ x.key.natAbs at hxy
      rw [RemainderProofs.key_natAbs, RemainderProofs.key_natAbs] at hxy
      have ht := magKey_strictMono T.fmt (by omega : x.magnitude < y.magnitude)
      omega
  have hE : y.expField ≤ x.expField := by
    rw [Fl.expField_eq, Fl.expField_eq]
    exact Nat.div_le_div_right hm
  have hparts (v : FV T) :
      v.key.natAbs = (v.frac + if v.expField = 0 then 0 else 2^T.fmt.sb) * 2^(v.expField-1) := by
    rw [RemainderProofs.key_natAbs, magKey, Fl.expField_eq, Fl.frac_eq]
  have ha : a < 2^(T.fmt.sb+1) := by
    have hc := Nat.mod_lt x.magnitude (Nat.two_pow_pos T.fmt.sb)
    dsimp only [a]
    rw [Fl.frac_eq]
    rw [Nat.pow_succ]
    split <;> omega
  have hb : b < 2^(T.fmt.sb+1) := by
    have hc := Nat.mod_lt y.magnitude (Nat.two_pow_pos T.fmt.sb)
    dsimp only [b]
    rw [Fl.frac_eq]
    rw [Nat.pow_succ]
    split <;> omega
  have hb0 : 0 < b := by
    by_cases he : y.expField = 0
    · have hr := Nat.div_add_mod y.magnitude (2^T.fmt.sb)
      have hq : y.magnitude / 2^T.fmt.sb = 0 := (Fl.expField_eq y).symm.trans he
      rw [hq, Nat.mul_zero, Nat.zero_add] at hr
      rw [← Fl.frac_eq] at hr
      have hy0 : y.magnitude ≠ 0 := beq_eq_false_iff_ne.mp hyz
      simp only [b, he, ite_true, Nat.add_zero, hr]
      omega
    · simp only [b, he, ite_false]
      have h := Nat.two_pow_pos T.fmt.sb
      omega
  let s := (x.expField-1)-(y.expField-1)
  refine ⟨a, b, s, ha, hb0, hb, ?_⟩
  change p.1.natAbs*b = (a*2^s)*p.2.toNat
  apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (y.expField-1))
  have hx' : X = a*2^(x.expField-1) := hparts x
  have hy' : Y = b*2^(y.expField-1) := hparts y
  have hpw : s+(y.expField-1) = x.expField-1 := by dsimp only [s]; omega
  calc
    _ = p.1.natAbs*Y := by rw [hy', Nat.mul_assoc]
    _ = p.2.toNat*X := he
    _ = (a*2^s*p.2.toNat)*2^(y.expField-1) := by
      rw [hx', ← hpw, Nat.pow_add]
      ac_rfl

private theorem residue_cross {n d a b : Nat} (h : n*b = a*d) :
    (n%d)*b = (a%b)*d := by
  have hn := Nat.mul_mod_mul_right b n d
  have ha := Nat.mul_mod_mul_right d a b
  rw [h, Nat.mul_comm d b] at hn
  exact hn.symm.trans ha

/-- The actual truncating remainder divided by the original divisor uses the
same small denominator as the exact quotient reduced to significands. -/
theorem truncating_remainder_significands (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (hd : 0 < (quotParts x y).2)
    (hge : (quotParts x y).2.toNat ≤ (quotParts x y).1.natAbs) :
    let p := quotParts x y
    let r := remFloatDirected x y .ToZero
    let f := quotParts r y
    r.isfinite = true ∧ ∃ a b s : Nat, a < 2^(T.fmt.sb+1) ∧
      0 < b ∧ b < 2^(T.fmt.sb+1) ∧ p.1.natAbs*b = (a*2^s)*p.2.toNat ∧
      f.1.natAbs*b = ((a*2^s)%b)*f.2.natAbs := by
  let p := quotParts x y
  let r := remFloatDirected x y .ToZero
  let f := quotParts r y
  obtain ⟨a, b, s, ha, hb0, hb, h⟩ := quotient_significands T x y hx hy hyz hd hge
  have hr := truncating_remainder_ratio T x y hx hy hyz
  change r.isfinite = true ∧ f.1*p.2 = p.1.tmod p.2*f.2 at hr
  change 0 < p.2 at hd
  have hD : p.2.natAbs = p.2.toNat := by omega
  have hf := congrArg Int.natAbs hr.2
  simp only [Int.natAbs_mul, Int.natAbs_tmod, hD] at hf
  have hc := residue_cross h
  change p.1.natAbs%p.2.toNat*b = ((a*2^s)%b)*p.2.toNat at hc
  have hd0 : 0 < p.2.toNat := by omega
  refine ⟨hr.1, a, b, s, ha, hb0, hb, h, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right hd0
  calc
    (f.1.natAbs*b)*p.2.toNat = (f.1.natAbs*p.2.toNat)*b := by ac_rfl
    _ = (p.1.natAbs%p.2.toNat*f.2.natAbs)*b := by rw [hf]
    _ = (p.1.natAbs%p.2.toNat*b)*f.2.natAbs := by ac_rfl
    _ = _ := by rw [hc, Nat.mul_right_comm]

open JuliaLean.Promotion (Fl.key Fmt.den) in
open JuliaLean.Proofs.base.float in
private theorem quotParts_den_positive (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : y.iszero = false) :
    0 < (quotParts x y).2 := by
  have hX := Int.natCast_pos.mpr (Fl.toRat_key (good_fty T) x hx).1
  have hm : y.magnitude ≠ 0 := beq_eq_false_iff_ne.mp hz
  have hY := (Fl.toRat_key (good_fty T) y hy).2
  have hk : y.key ≠ 0 := by
    intro h
    have h' := congrArg Int.natAbs h
    rw [RemainderProofs.key_natAbs] at h'
    rcases magKey_cases T.fmt y.magnitude with h | h <;> omega
  have hyN : y.toRat.1 ≠ 0 := by
    intro h
    rw [h, Int.zero_mul] at hY
    exact hk ((Int.mul_eq_zero.mp hY.symm).resolve_right (by
      have h := Int.natCast_pos.mpr (Fl.toRat_key (good_fty T) y hy).1
      omega))
  have hp := Int.mul_ne_zero (Int.ne_of_gt hX) hyN
  unfold quotParts
  dsimp only
  split <;> omega

/-- The actual truncating correction is at most one in magnitude and
preserves the half- and quarter-unit comparisons of its exact residue. -/
theorem truncating_correction_threshold (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (hge : (quotParts x y).2.toNat ≤ (quotParts x y).1.natAbs)
    (hnz : (quotParts x y).1.natAbs % (quotParts x y).2.toNat ≠ 0) :
    let c := div_IEEEFloat (remFloatDirected x y .ToZero) y
    let b := (quotParts x y).2.toNat
    let a := (quotParts x y).1.natAbs % b
    let N := c.toRat.1.natAbs
    let D := c.toRat.2
    c.isfinite = true ∧ N ≤ D ∧ (2*a < b → 2*N < D) ∧ (b < 2*a → D < 2*N) ∧
      (∀ k : Nat, (4*a ≤ k*b → 4*N ≤ k*D) ∧ (k*b ≤ 4*a → k*D ≤ 4*N)) ∧
      c.toRat.1 = if (quotParts x y).1 < 0 then -(N : Int) else (N : Int) := by
  let p := quotParts x y
  let r := remFloatDirected x y .ToZero
  let f := quotParts r y
  let b := p.2.toNat
  let a := p.1.natAbs%b
  have hd := quotParts_den_positive T x y hx hy hyz
  obtain ⟨hr, m, B, s, _, hB0, hB, h, hf⟩ :=
    truncating_remainder_significands T x y hx hy hyz hd hge
  change p.1.natAbs*B = (m*2^s)*b at h
  let A := (m*2^s)%B
  have he : a*B = A*b := residue_cross h
  have hb : 0 < b := by dsimp only [b, p]; omega
  have hA : A ≠ 0 := by
    intro hA
    rw [hA, Nat.zero_mul] at he
    exact hnz ((Nat.mul_eq_zero.mp he).resolve_right (Nat.ne_of_gt hB0))
  have hd' : 0 < f.2 := quotParts_den_positive T r y hr hy hyz
  have hF : f.2.natAbs = f.2.toNat := by omega
  change f.1.natAbs*B = A*f.2.natAbs at hf
  rw [hF] at hf
  have hf' : 0 < f.2.toNat := by omega
  have hv := roundRat_residue_threshold T f.1 f.2.toNat B A
    (r.signbit != y.signbit) hf' hB0 hB (Nat.pos_of_ne_zero hA) (Nat.mod_lt _ hB0) hf
  let c := div_IEEEFloat r y
  have hcs : c = Fl.roundRat f.1 f.2.toNat (r.signbit != y.signbit) :=
    divide_rounds_quotParts T r y hr hy hyz
  change c.isfinite = true ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  dsimp only at hv
  rw [← hcs] at hv
  have mulA (k : Nat) : (k*a)*B = (k*A)*b := by rw [Nat.mul_assoc, he, ← Nat.mul_assoc]
  have mulB (k : Nat) : (k*b)*B = (k*B)*b := by ac_rfl
  refine ⟨hv.1, hv.2.1, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hv.2.2.1
    apply (Nat.mul_lt_mul_right hb).mp
    rw [← mulA, Nat.mul_comm B b]
    exact Nat.mul_lt_mul_of_pos_right h hB0
  · intro h
    apply hv.2.2.2.1
    apply (Nat.mul_lt_mul_right hb).mp
    rw [← mulA, Nat.mul_comm B b]
    exact Nat.mul_lt_mul_of_pos_right h hB0
  · intro k
    constructor
    · intro h
      apply (hv.2.2.2.2.1 k).1
      apply Nat.le_of_mul_le_mul_right _ hb
      rw [← mulA, ← mulB]
      exact Nat.mul_le_mul_right _ h
    · intro h
      apply (hv.2.2.2.2.1 k).2
      apply Nat.le_of_mul_le_mul_right _ hb
      rw [← mulA, ← mulB]
      exact Nat.mul_le_mul_right _ h
  · have hrat := (truncating_remainder_ratio T x y hx hy hyz).2
    change f.1*p.2 = p.1.tmod p.2*f.2 at hrat
    have hdP : 0 < p.2 := hd
    have hN : p.1.tmod p.2 ≠ 0 := by
      intro hh
      have hh' := congrArg Int.natAbs hh
      have hpb : p.2.natAbs = b := by dsimp only [b]; omega
      rw [Int.natAbs_tmod, hpb, Int.natAbs_zero] at hh'
      exact hnz hh'
    have hsign : f.1 < 0 ↔ p.1 < 0 := by
      constructor
      · intro hnegative
        by_cases hp : p.1 < 0
        · exact hp
        · have hh := Int.tmod_nonneg p.2 (Int.not_lt.mp hp)
          have hright := Int.mul_nonneg hh (Int.le_of_lt hd')
          have hleft := Int.mul_neg_of_neg_of_pos hnegative hdP
          omega
      · intro hp
        have hneg := Int.tmod_nonneg p.2 (show 0 ≤ -p.1 by omega)
        rw [Int.neg_tmod] at hneg
        have hright := Int.mul_neg_of_neg_of_pos (show p.1.tmod p.2 < 0 by omega) hd'
        apply (Int.mul_lt_mul_right hdP).mp
        rw [hrat, Int.zero_mul]
        exact hright
    simpa only [hsign] using hv.2.2.2.2.2

/-- Exact top-binade division never ties at a rounding midpoint whose
numerator is odd and exceeds the source significand width. -/
theorem quotient_excludes_dyadic_midpoint (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (hd : 0 < (quotParts x y).2)
    (hge : (quotParts x y).2.toNat ≤ (quotParts x y).1.natAbs)
    (u j : Nat) (hu : 2^(T.fmt.sb+1) ≤ u) (ho : u % 2 = 1) :
    (quotParts x y).1.natAbs*2^j ≠ u*(quotParts x y).2.toNat := by
  obtain ⟨a, b, s, ha, hb, _, h⟩ := quotient_significands T x y hx hy hyz hd hge
  let d := (quotParts x y).2.toNat
  let n := (quotParts x y).1.natAbs
  change n*b = a*2^s*d at h
  change n*2^j ≠ u*d
  have hp : 0 < d := by dsimp only [d]; omega
  intro he
  apply no_odd_dyadic_quotient hb ha hu ho (s := s+j)
  apply Nat.eq_of_mul_eq_mul_right hp
  change a*2^(s+j)*d = u*b*d
  calc
    _ = (a*2^s*d)*2^j := by rw [Nat.pow_add, Nat.mul_assoc]; ac_rfl
    _ = (n*b)*2^j := by rw [← h]
    _ = (n*2^j)*b := by ac_rfl
    _ = _ := by rw [he]; ac_rfl

open JuliaLean.Proofs.base.float in
/-- A smaller dividend is its own truncating remainder, so both source
divisions produce the same value and cancel exactly. -/
theorem truncating_division_of_smaller_magnitude (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hz : y.iszero = false)
    (h : x.magnitude < y.magnitude) (hq : (div_IEEEFloat x y).isfinite = true) :
    divFloatDirected x y .ToZero = Fl.zero false := by
  let q := div_IEEEFloat x y
  have hzy : iszero_float y = false := (iszero_float_eq y).trans hz
  have hr : rem_IEEEFloat x y = x := by
    cases hzx : iszero_float x
    · exact ((rem_IEEEFloat_small_and_diag x y).1 hx hy hzx hzy).1 h
    · exact (rem_IEEEFloat_small_and_diag x y).2.1 hx hzx (Fl.isnan_of_finite hy) hzy
  have hsub : sub_IEEEFloat q q = Fl.zero false := by
    have hd := (Fl.toRat_key (good_fty T) q hq).1
    rw [EpsilonProofs.sub_finite_rational q q hq hq, Int.sub_self, Bool.and_not_self]
    simp only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt (Nat.mul_pos hd hd), ite_false, ite_true]
  change round_Nearest_llvm (sub_IEEEFloat q (div_IEEEFloat (rem_IEEEFloat x y) y)) = _
  rw [hr, hsub]
  cases T <;> decide

open JuliaLean.Promotion (Fl.key Fmt.den Fmt.den_pos) in
open JuliaLean.Proofs.base.float FloatRoundDirections in
private theorem division_final_round_of_index (T : FTy) (x : FV T) (z : Int)
    (hf : x.isfinite = true) (hz : z.natAbs ≤ 2^(T.fmt.sb+1))
    (he : (if x.toRat.1 < 0 then -(Fl.roundQuotient x.toRat.1.natAbs x.toRat.2 : Int)
      else (Fl.roundQuotient x.toRat.1.natAbs x.toRat.2 : Int)) = z) :
    let r := round_Nearest_llvm x
    r.isfinite = true ∧ r.toRat.1 = z*(r.toRat.2 : Int) := by
  let a := x.toRat.1
  let d := x.toRat.2
  let q := Fl.roundQuotient a.natAbs d
  let j := if a < 0 then -(q : Int) else (q : Int)
  have hd := (Fl.toRat_key (good_fty T) x hf).1
  change j = z at he
  by_cases hxz : x.iszero = false
  · have hr := (roundNearestLLVMCase x).2.1 hf hxz
    change round_Nearest_llvm x = Fl.roundRat j 1 x.signbit at hr
    rw [he] at hr
    change (round_Nearest_llvm x).isfinite = true ∧ _
    rw [hr]
    let r : FV T := Fl.roundRat z 1 x.signbit
    have hk : r.isfinite = true ∧ r.key = z*(T.fmt.den : Int) := by
      by_cases ht : z.natAbs < 2^(T.fmt.sb+1)
      · exact roundRat_smallKey (good_fty T) _ _ ht
      · have hm : z.natAbs = 1*2^(T.fmt.sb+1) := by omega
        have h := Fl.roundRat_key (good_fty T) z 1 (T.fmt.sb+1) 0 x.signbit hm
          (by decide) (by have := Nat.two_pow_pos (T.fmt.sb+1); rw [Nat.pow_succ]; omega)
          (by have h := (good_fty T).bias_pos; omega)
          (by cases T <;> decide)
        simpa only [Nat.pow_zero, Int.natCast_one, Int.mul_one] using h
    refine ⟨hk.1, ?_⟩
    change r.toRat.1 = z*(r.toRat.2 : Int)
    have hp := Int.natCast_pos.mpr (Fmt.den_pos T.fmt)
    apply Int.eq_of_mul_eq_mul_right (show (T.fmt.den : Int) ≠ 0 by omega)
    rw [(Fl.toRat_key (good_fty T) r hk.1).2, hk.2, Int.mul_right_comm]
  · have hz' : x.iszero = true := by
      cases h : x.iszero with
      | false => exact False.elim (hxz h)
      | true => rfl
    have hxkey : x.key = 0 := by
      have hm : x.magnitude = 0 := of_decide_eq_true hz'
      simp only [Fl.key, hm, magKey_zero]
      split <;> rfl
    have ha : a = 0 := by
      have hk := (Fl.toRat_key (good_fty T) x hf).2
      rw [hxkey, Int.zero_mul] at hk
      have hp := Int.natCast_pos.mpr (Fmt.den_pos T.fmt)
      exact (Int.mul_eq_zero.mp hk).resolve_right (by omega)
    have hq : q = 0 := by simp [q, ha, Fl.roundQuotient, Nat.ne_of_gt hd]
    have hz0 : z = 0 := by simpa [j, ha, hq] using he.symm
    change (round_Nearest_llvm x).isfinite = true ∧ _
    rw [(roundNearestLLVMCase x).1 (Fl.isnan_of_finite hf) (by simp [hz'])]
    exact ⟨hf, by simp [hz0, show x.toRat.1 = 0 from ha]⟩

open JuliaLean.Proofs.base.float in
theorem division_final_round (T : FTy) (x : FV T) (z : Int)
    (hf : x.isfinite = true) (hz : z.natAbs ≤ 2^(T.fmt.sb+1))
    (hl : 2*(z*(x.toRat.2 : Int)-x.toRat.1) < x.toRat.2)
    (hu : 2*(x.toRat.1-z*(x.toRat.2 : Int)) < x.toRat.2) :
    let r := round_Nearest_llvm x
    r.isfinite = true ∧ r.toRat.1 = z*(r.toRat.2 : Int) := by
  apply division_final_round_of_index T x z hf hz
  let a := x.toRat.1
  let d := x.toRat.2
  let q := Fl.roundQuotient a.natAbs d
  let j := if a < 0 then -(q : Int) else (q : Int)
  have hd := (Fl.toRat_key (good_fty T) x hf).1
  change j = z
  have hh := quotient_half_error a.natAbs d hd
  have h₁ : 2 * (a.natAbs : Int) ≤ (2 * (q : Int) + 1) * (d : Int) := by
    exact_mod_cast hh.1
  have h₂ : 2 * (q : Int) * (d : Int) ≤ 2 * (a.natAbs : Int) + d := by
    exact_mod_cast hh.2
  rw [Int.add_mul, Int.one_mul, Int.mul_assoc] at h₁
  rw [Int.mul_assoc] at h₂
  have hj : 2*(j*(d : Int)-a) ≤ d ∧ 2*(a-j*(d : Int)) ≤ d := by
    by_cases hs : a < 0
    · simp only [j, hs, ite_true, Int.neg_mul]
      rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hs)] at h₁ h₂
      omega
    · simp only [j, hs, ite_false]
      rw [Int.ofNat_natAbs_of_nonneg (Int.not_lt.mp hs)] at h₁ h₂
      omega
  change 2*(z*(d : Int)-a) < d at hl
  change 2*(a-z*(d : Int)) < d at hu
  have hp : j*(d : Int) < (z+1)*(d : Int) := by rw [Int.add_mul, Int.one_mul]; omega
  have hm : z*(d : Int) < (j+1)*(d : Int) := by rw [Int.add_mul, Int.one_mul]; omega
  have hpos := Int.natCast_pos.mpr hd
  have hL := (Int.mul_lt_mul_right hpos).mp hp
  have hU := (Int.mul_lt_mul_right hpos).mp hm
  omega

open JuliaLean.Proofs.base.float in
private theorem division_final_round_even (T : FTy) (x : FV T) (z : Nat)
    (hf : x.isfinite = true) (hz : z ≤ 2^(T.fmt.sb+1)) (heven : z%2 = 0)
    (hl : 2*(z*x.toRat.2) ≤ 2*x.toRat.1.natAbs+x.toRat.2)
    (hu : 2*x.toRat.1.natAbs ≤ 2*(z*x.toRat.2)+x.toRat.2) :
    let r := round_Nearest_llvm x
    r.isfinite = true ∧ r.toRat.1 =
      (if x.toRat.1 < 0 then -(z : Int) else (z : Int))*(r.toRat.2 : Int) := by
  apply division_final_round_of_index T x _ hf
  · split <;> simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hz
  · rw [roundQuotient_of_even_center (Fl.toRat_key (good_fty T) x hf).1 heven
      (by simpa only [Nat.mul_assoc] using hl)
      (by simpa only [Nat.mul_assoc] using hu)]

private theorem roundQuotient_of_strict_center {n d z : Nat} (hd : 0 < d)
    (hl : 2*(z*d) < 2*n+d) (hu : 2*n < 2*(z*d)+d) :
    Fl.roundQuotient n d = z := by
  let q := Fl.roundQuotient n d
  have h := quotient_half_error n d hd
  change 2*n ≤ (2*q+1)*d ∧ 2*q*d ≤ 2*n+d at h
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h
  by_cases h0 : z < q
  · have hh := Nat.mul_le_mul_right d (show z+1 ≤ q by omega)
    rw [Nat.add_mul, Nat.one_mul] at hh
    omega
  · by_cases h1 : q < z
    · have hh := Nat.mul_le_mul_right d (show q+1 ≤ z by omega)
      rw [Nat.add_mul, Nat.one_mul] at hh
      omega
    · omega

open JuliaLean.Proofs.base.float in
private theorem division_round_top_boundary (T : FTy) (n : Int) (d : Nat) (s : Bool)
    (hd : 0 < d)
    (hl : (2^(T.fmt.sb+1)-1)*d < 2*n.natAbs)
    (hh : n.natAbs < 2^T.fmt.sb*d) :
    let x : FV T := Fl.roundRat n d s
    let r := round_Nearest_llvm x
    let z : Nat := 2^T.fmt.sb
    r.isfinite = true ∧ r.toRat.1 =
      (if n < 0 then -(z : Int) else (z : Int))*(r.toRat.2 : Int) := by
  let M := 2^T.fmt.sb
  let e := T.fmt.sb-1
  let A := n.natAbs
  let q := Fl.roundQuotient (2*A) d
  have hs : 0 < T.fmt.sb := by cases T <;> decide
  have hE : T.fmt.sb = e+1 := by dsimp only [e]; omega
  have hp : M = 2*2^e := by dsimp only [M]; rw [hE, Nat.pow_succ, Nat.mul_comm]
  have hm : 0 < 2^e := Nat.two_pow_pos _
  have hc : (2^(T.fmt.sb+1) : Nat) = 2*M := by rw [Nat.pow_succ, Nat.mul_comm]
  change (2^(T.fmt.sb+1)-1)*d < 2*A at hl
  rw [hc] at hl
  change A < M*d at hh
  have hld : d*2^e ≤ A := by
    have h := Nat.mul_le_mul_right d (show 2*2^e ≤ 2*M-1 by omega)
    rw [Nat.mul_assoc, Nat.mul_comm (2^e) d] at h
    omega
  have hhd : A < d*2^(e+1) := by rw [← hE, Nat.mul_comm]; exact hh
  obtain ⟨hpack, hq⟩ := roundRat_normal_grid T n d s hd e (by omega) hld hhd
  have hj : T.fmt.sb-e = 1 := by omega
  simp only [hj, Nat.pow_one, Nat.mul_comm n.natAbs 2, Int.natCast_one] at hpack hq
  change (Fl.roundRat n d s : FV T) = Fl.packRounded (decide (n < 0)) q (-1) at hpack
  rw [hc] at hq
  change M ≤ q ∧ q ≤ 2*M at hq
  have hlo : 2*M-1 ≤ q := by
    have h := (Nat.le_div_iff_mul_le hd).mpr (Nat.le_of_lt hl)
    exact Nat.le_trans h (roundQuotient_floor_bounds (2*A) d).1
  have hB : 1 < T.fmt.bias+T.fmt.sb := by cases T <;> decide
  let x : FV T := Fl.roundRat n d s
  have hv := pack_normal_grid_value T (decide (n < 0)) q 1 hB
    ⟨hq.1, hc.symm ▸ hq.2⟩
  simp only [Nat.pow_one, Int.natCast_one, decide_eq_true_eq] at hv
  rw [← hpack] at hv
  change x.isfinite = true ∧ x.toRat.1*2 =
    (if n < 0 then -(q : Int) else (q : Int))*(x.toRat.2 : Int) at hv
  let D := x.toRat.2
  have hD := (Fl.toRat_key (good_fty T) x hv.1).1
  have hpos : 0 < (D : Int) := Int.natCast_pos.mpr hD
  have hqpos : 0 < (q : Int) := Int.natCast_pos.mpr (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hq.1)
  have hsx : x.toRat.1 < 0 ↔ n < 0 := by
    by_cases hn : n < 0
    · have h := Int.mul_neg_of_neg_of_pos (show -(q : Int) < 0 by omega) hpos
      have he := hv.2
      rw [ite_eq_left hn] at he
      change x.toRat.1*2 = -(q : Int)*D at he
      omega
    · have h := Int.mul_pos hqpos hpos
      have he := hv.2
      rw [ite_eq_right hn] at he
      change x.toRat.1*2 = (q : Int)*D at he
      omega
  have hval : 2*x.toRat.1.natAbs = q*D := by
    have h := congrArg Int.natAbs hv.2
    by_cases hn : n < 0 <;>
      simpa only [hn, ite_true, ite_false, Int.natAbs_mul, Int.natAbs_neg,
        Int.natAbs_natCast, show (2 : Int).natAbs = 2 from rfl, Nat.mul_comm 2] using h
  have hEven : M%2 = 0 := by rw [hp, Nat.mul_mod_right]
  have hM : M ≤ 2^(T.fmt.sb+1) := by rw [hc]; omega
  have h := division_final_round_even T x M hv.1 hM hEven (by
    change 2*(M*D) ≤ 2*x.toRat.1.natAbs+D
    rw [hval, ← Nat.mul_assoc]
    have hm := Nat.mul_le_mul_right D (show 2*M ≤ q+1 by omega)
    rwa [Nat.add_mul, Nat.one_mul] at hm) (by
    change 2*x.toRat.1.natAbs ≤ 2*(M*D)+D
    rw [hval, ← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right D hq.2) (Nat.le_add_right _ _))
  exact by simpa only [hsx] using h

open JuliaLean.Proofs.base.float in
/-- Unit-grid quotients use the strict half-unit correction bound. At the
lower boundary the finer grid can produce a tie, which selects the even endpoint. -/
theorem truncating_division_top (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (hr : quotInIntRange x y)
    (hl : 2^T.fmt.sb ≤ (quotParts x y).1.natAbs/(quotParts x y).2.toNat)
    (hnz : (quotParts x y).1.natAbs % (quotParts x y).2.toNat ≠ 0) :
    let r := divFloatDirected x y .ToZero
    r.isfinite = true ∧ r.toRat.1 = (quotParts x y).1.tdiv (quotParts x y).2 * (r.toRat.2 : Int) := by
  let n := (quotParts x y).1
  let d := (quotParts x y).2.toNat
  let z := n.natAbs/d
  let a := n.natAbs%d
  let M := 2^T.fmt.sb
  have hd : (0 : Int) < (quotParts x y).2 := hr.1
  have hd0 : 0 < d := by dsimp only [d]; omega
  have hdc : (d : Int) = (quotParts x y).2 := by dsimp only [d]; omega
  have hcap : n.natAbs < d*(2*M) := by
    have h := hr.2
    apply Int.ofNat_lt.mp
    simpa only [M, Nat.pow_succ, Int.pow_succ, Int.natCast_mul, Int.natCast_pow, hdc,
      show ((2 : Nat) : Int) = 2 from rfl, Int.mul_comm, Int.mul_left_comm] using h
  change M ≤ z at hl
  have hz : z < 2*M := (Nat.div_lt_iff_lt_mul hd0).mpr (by rw [Nat.mul_comm]; exact hcap)
  have hM : 0 < M := Nat.two_pow_pos _
  have hge : d ≤ n.natAbs := by
    have h := (Nat.le_div_iff_mul_le hd0).mp (show 1 ≤ n.natAbs/d by change 1 ≤ z; omega)
    rwa [Nat.one_mul] at h
  have hrep : z*d+a = n.natAbs := Nat.div_add_mod' _ _
  have ht : 2*a ≠ d := by
    have hmid := quotient_excludes_dyadic_midpoint T x y hx hy hyz hd hge (2*z+1) 1
      (by rw [Nat.pow_succ]; change M*2 ≤ 2*z+1; omega) (by omega)
    intro he
    apply hmid
    change n.natAbs*2 = (2*z+1)*d
    rw [← hrep, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm 2 z]
    rw [Nat.mul_comm d 2, ← Nat.mul_assoc, Nat.mul_comm a 2, he]
  let u := div_IEEEFloat x y
  let v := div_IEEEFloat (remFloatDirected x y .ToZero) y
  let q := Fl.roundQuotient n.natAbs d
  let D := v.toRat.2
  let V := v.toRat.1.natAbs
  let U := u.toRat.2
  obtain ⟨hu, hU⟩ := division_top_integer T x y hx hy hyz hr hl
  obtain ⟨hv, hvB, hvL, hvU, _, hV⟩ := truncating_correction_threshold T x y hx hy hyz hge hnz
  change u.toRat.1 = (if n < 0 then -(q : Int) else (q : Int))*(U : Int) at hU
  change v.toRat.1 = (if n < 0 then -(V : Int) else (V : Int)) at hV
  change V ≤ D at hvB
  change 2*a < d → 2*V < D at hvL
  change d < 2*a → D < 2*V at hvU
  have hq : q = if d < 2*a then z+1 else z := by
    change Fl.roundQuotient n.natAbs d = _
    rw [← hrep]
    exact roundQuotient_nonTie z a d hd0 (Nat.mod_lt _ hd0) ht
  have hdD : 0 < D := (Fl.toRat_key (good_fty T) v hv).1
  have hdU : 0 < U := (Fl.toRat_key (good_fty T) u hu).1
  let W := q*D-V
  have hvq : V ≤ q*D := by
    have h1 : 1 ≤ q := by rw [hq]; split <;> omega
    exact Nat.le_trans hvB (Nat.le_mul_of_pos_left _ (by omega))
  have hW : 2*(z*D) < 2*W+D ∧ 2*W < 2*(z*D)+D := by
    have hW' : W+V = q*D := Nat.sub_add_cancel hvq
    by_cases h : d < 2*a
    · have hV' : D < 2*V := hvU h
      rw [hq, ite_eq_left h, Nat.add_mul, Nat.one_mul] at hW'
      omega
    · have hV' : 2*V < D := hvL (by omega)
      rw [hq, ite_eq_right h] at hW'
      omega
  let N := u.toRat.1*(D : Int)-v.toRat.1*(U : Int)
  let E := U*D
  have hNE : N = if n < 0 then -((W*U : Nat) : Int) else ((W*U : Nat) : Int) := by
    have he : (W : Int) = (q : Int)*D-V := by rw [Int.natCast_sub hvq, Int.natCast_mul]
    simp only [N, hU, hV, Int.natCast_mul, he, Int.sub_mul, Int.neg_mul]
    by_cases hs : n < 0 <;> simp only [hs, ite_true, ite_false, Int.neg_sub, Int.neg_mul]
    all_goals rw [Int.mul_right_comm (q : Int) U D]
    all_goals omega
  have hNA : N.natAbs = W*U := by rw [hNE]; split <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]
  have hEd : 0 < E := Nat.mul_pos hdU hdD
  let Z : Int := if n < 0 then -(z : Int) else (z : Int)
  have hZd : Z = n.tdiv (quotParts x y).2 := by
    rw [← hdc]
    by_cases hneg : n < 0
    · have he : n = -(n.natAbs : Int) := by omega
      rw [he, Int.neg_tdiv, ← Int.ofNat_tdiv]
      simp only [Z, hneg, ite_true, z]
    · have he : n = (n.natAbs : Int) := by omega
      rw [he, ← Int.ofNat_tdiv]
      simp only [Z, hneg, ite_false, z]
  have hWpos : 0 < W := by
    have h := Nat.mul_le_mul_right D (show 1 ≤ z by omega)
    rw [Nat.one_mul] at h
    omega
  have hsz : N < 0 ↔ n < 0 := by
    have he := Int.natCast_pos.mpr (Nat.mul_pos hWpos hdU)
    rw [hNE]
    split <;> omega
  have hsub := EpsilonProofs.sub_finite_rational u v hu hv
  change sub_IEEEFloat u v = Fl.roundRat N E (u.signbit && !v.signbit) at hsub
  by_cases hnWL : ¬ D*M ≤ W
  · have heq : z = M := by
      by_cases h : z = M
      · exact h
      · have hm := Nat.mul_le_mul_right D (show M+1 ≤ z by omega)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm M D] at hm
        omega
    have hLo : (2^(T.fmt.sb+1)-1)*E < 2*N.natAbs := by
      rw [hNA, Nat.pow_succ, show 2^T.fmt.sb*2 = 2*M by exact Nat.mul_comm _ _]
      change (2*M-1)*(U*D) < 2*(W*U)
      rw [← Nat.mul_assoc, Nat.mul_right_comm (2*M-1) U D, ← Nat.mul_assoc]
      apply Nat.mul_lt_mul_of_pos_right _ hdU
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm M D, ← heq]
      rw [Nat.mul_comm D z]
      omega
    have hHi : N.natAbs < 2^T.fmt.sb*E := by
      rw [hNA, show 2^T.fmt.sb*E = (D*M)*U by change M*(U*D) = _; ac_rfl]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hdU
    have h := division_round_top_boundary T N E (u.signbit && !v.signbit) hEd hLo hHi
    dsimp only at h
    rw [← hsub] at h
    simp only [hsz] at h
    let result := round_Nearest_llvm (sub_IEEEFloat u v)
    change result.isfinite = true ∧ result.toRat.1 = n.tdiv (quotParts x y).2 * (result.toRat.2 : Int)
    rw [← hZd]
    simpa only [Z, heq, M] using h
  have hWL : D*M ≤ W := by omega
  have hWH : W < D*(2*M) := by
    have h := Nat.mul_le_mul_right D (show z+1 ≤ 2*M by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2*M) D] at h
    omega
  have hNL : E*2^T.fmt.sb ≤ N.natAbs := by
    rw [hNA, show E*2^T.fmt.sb = (D*M)*U by change U*D*M = _; ac_rfl]
    exact Nat.mul_le_mul_right U hWL
  have hNH : N.natAbs < E*2^(T.fmt.sb+1) := by
    rw [hNA, Nat.pow_succ, show E*(M*2) = (D*(2*M))*U by change U*D*(M*2) = _; ac_rfl]
    exact Nat.mul_lt_mul_of_pos_right hWH hdU
  have hQ : Fl.roundQuotient N.natAbs E = z := by
    rw [hNA]
    change Fl.roundQuotient (W*U) (U*D) = z
    rw [Nat.mul_comm U D, roundQuotient_scale W D U hdU]
    exact roundQuotient_of_strict_center hdD hW.1 hW.2
  let w := sub_IEEEFloat u v
  have hpack : w = Fl.packRounded (decide (N < 0)) z 0 := by
    have h := (roundRat_normal_grid T N E (u.signbit && !v.signbit) hEd T.fmt.sb
      (Nat.le_refl _) hNL hNH).1
    simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one, Int.natCast_zero, Int.neg_zero, hQ] at h
    rw [show w = Fl.roundRat N E (u.signbit && !v.signbit) from EpsilonProofs.sub_finite_rational u v hu hv]
    exact h
  have hb : 0 < T.fmt.bias := by cases T <;> decide
  have hw := pack_normal_grid_value T (decide (N < 0)) z 0 (by omega)
    ⟨hl, by rw [Nat.pow_succ]; change z ≤ M*2; omega⟩
  simp only [Nat.pow_zero, Int.natCast_one, Int.mul_one, Int.natCast_zero, Int.neg_zero,
    decide_eq_true_eq] at hw
  rw [← hpack] at hw
  simp only [hsz] at hw
  change (round_Nearest_llvm w).isfinite = true ∧ _
  rw [← hZd]
  apply division_final_round T w Z hw.1
  · simp only [Z]; split <;> simpa only [Int.natAbs_neg, Int.natAbs_natCast, Nat.pow_succ, Nat.mul_comm] using Nat.le_of_lt hz
  all_goals rw [show w.toRat.1 = Z*(w.toRat.2 : Int) from hw.2, Int.sub_self, Int.mul_zero]
  all_goals exact Int.natCast_pos.mpr (Fl.toRat_key (good_fty T) w hw.1).1

private theorem division_round_quarter_grid (T : FTy) (n : Int) (d : Nat) (s : Bool)
    (hd : 0 < d) (j : Nat) (hj : j < T.fmt.bias+T.fmt.sb)
    (hgrid : let q := Fl.roundQuotient (n.natAbs*2^j) d
      (Fl.roundRat n d s : FV T) = Fl.packRounded (decide (n < 0)) q (-(j : Int)) ∧
        2^T.fmt.sb ≤ q ∧ q ≤ 2^(T.fmt.sb+1))
    (z : Nat) (hz : z ≤ 2^(T.fmt.sb+1))
    (hL : 4*(z*d) ≤ 4*n.natAbs+d) (hU : 4*n.natAbs ≤ 4*(z*d)+d) :
    let r := round_Nearest_llvm (Fl.roundRat n d s : FV T)
    r.isfinite = true ∧ r.toRat.1 = (if n < 0 then -(z : Int) else (z : Int))*(r.toRat.2 : Int) := by
  let P : Nat := 2^j
  let q := Fl.roundQuotient (n.natAbs*P) d
  let r : FV T := Fl.roundRat n d s
  let Z : Int := if n < 0 then -(z : Int) else (z : Int)
  obtain ⟨hpack, hq⟩ := hgrid
  change r = Fl.packRounded (decide (n < 0)) q (-(j : Int)) at hpack
  change 2^T.fmt.sb ≤ q ∧ q ≤ 2^(T.fmt.sb+1) at hq
  have hv := pack_normal_grid_value T (decide (n < 0)) q j hj hq
  simp only [decide_eq_true_eq] at hv
  rw [← hpack] at hv
  have hp : (0 : Int) < P := Int.natCast_pos.mpr (Nat.two_pow_pos j)
  have hD := (JuliaLean.Promotion.Fl.toRat_key (JuliaLean.Proofs.base.float.good_fty T) r hv.1).1
  let D : Int := r.toRat.2
  have hD' : 0 < D := Int.natCast_pos.mpr hD
  have hg := roundQuotient_quarter_center (j := j) hd hL hU
  change 2*(z*P) < 2*q+P ∧ 2*q < 2*(z*P)+P at hg
  have hlo : 2*((z : Int)*P) < 2*(q : Int)+P := by exact_mod_cast hg.1
  have hhi : 2*(q : Int) < 2*((z : Int)*P)+P := by exact_mod_cast hg.2
  have hl' := Int.mul_lt_mul_of_pos_right hlo hD'
  have hu' := Int.mul_lt_mul_of_pos_right hhi hD'
  have hval : r.toRat.1*(P : Int) = (if n < 0 then -(q : Int) else (q : Int))*D := hv.2
  have hZ : (Z*D)*(P : Int) = Z*((P : Int)*D) := by ac_rfl
  change (round_Nearest_llvm r).isfinite = true ∧ _
  apply division_final_round T r Z hv.1
  · dsimp only [Z]
    split <;> simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hz
  · apply (Int.mul_lt_mul_right hp).mp
    change (2*(Z*D-r.toRat.1))*(P : Int) < D*(P : Int)
    rw [Int.mul_assoc 2, Int.sub_mul, hZ, hval, Int.mul_comm D]
    simp only [Int.add_mul, Int.mul_assoc] at hl' hu'
    by_cases hn : n < 0 <;> simp only [Z, hn, ite_true, ite_false, Int.neg_mul] <;> omega
  · apply (Int.mul_lt_mul_right hp).mp
    change (2*(r.toRat.1-Z*D))*(P : Int) < D*(P : Int)
    rw [Int.mul_assoc 2, Int.sub_mul, hZ, hval, Int.mul_comm D]
    simp only [Int.add_mul, Int.mul_assoc] at hl' hu'
    by_cases hn : n < 0 <;> simp only [Z, hn, ite_true, ite_false, Int.neg_mul] <;> omega

private theorem quotient_normal_binade (T : FTy) {a d : Nat} (hd : 0 < d)
    (hL : d ≤ a) (hU : a < d*2^(T.fmt.sb+1)) :
    ∃ e : Nat, e ≤ T.fmt.sb ∧ d*2^e ≤ a ∧ a < d*2^(e+1) := by
  let t := a/d
  let e := t.log2
  have ht : 0 < t := (Nat.le_div_iff_mul_le hd).mpr (by simpa only [Nat.one_mul] using hL)
  have hu : t < 2^(T.fmt.sb+1) := (Nat.div_lt_iff_lt_mul hd).mpr
    (by simpa only [Nat.mul_comm (2^(T.fmt.sb+1)) d] using hU)
  have he := (Nat.log2_lt (Nat.ne_of_gt ht)).mpr hu
  have hlow := (Nat.le_div_iff_mul_le hd).mp (Nat.log2_self_le (Nat.ne_of_gt ht))
  have hhigh := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_log2_self (n := t))
  exact ⟨e, by change e < T.fmt.sb+1 at he; omega,
    by simpa only [Nat.mul_comm d (2^e)] using hlow,
    by simpa only [Nat.mul_comm d (2^(e+1))] using hhigh⟩

/-- Both source roundings recover a nonzero integer when their exact input
differs by at most a quarter and stays inside the consecutive integer range. -/
theorem division_round_quarter_center (T : FTy) (n : Int) (d : Nat) (s : Bool)
    (hd : 0 < d) (hcap : n.natAbs < d*2^(T.fmt.sb+1))
    (z : Nat) (hz : 1 ≤ z) (hZ : z ≤ 2^(T.fmt.sb+1))
    (hL : 4*(z*d) ≤ 4*n.natAbs+d) (hU : 4*n.natAbs ≤ 4*(z*d)+d) :
    let r := round_Nearest_llvm (Fl.roundRat n d s : FV T)
    r.isfinite = true ∧ r.toRat.1 = (if n < 0 then -(z : Int) else (z : Int))*(r.toRat.2 : Int) := by
  have hb : 1 < T.fmt.bias := by cases T <;> decide
  by_cases he : d ≤ n.natAbs
  · obtain ⟨e, he', hl, hu⟩ := quotient_normal_binade T hd he hcap
    exact division_round_quarter_grid T n d s hd (T.fmt.sb-e) (by omega)
      (roundRat_normal_grid T n d s hd e he' hl hu) z hZ hL hU
  · have hzd := Nat.mul_le_mul_right d hz
    rw [Nat.one_mul] at hzd
    have h := roundRat_negative_grid T n d s hd 1 (by decide) hb
      (by rw [Nat.pow_one]; omega) (by rw [Nat.pow_one]; omega)
    exact division_round_quarter_grid T n d s hd (T.fmt.sb+1) (by omega) h z hZ hL hU

open JuliaLean.Proofs.base.float in
theorem truncating_division_normal (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (e : Nat) (he : e < T.fmt.sb)
    (hl : (quotParts x y).2.toNat*2^e ≤ (quotParts x y).1.natAbs)
    (hh : (quotParts x y).1.natAbs < (quotParts x y).2.toNat*2^(e+1))
    (hnz : (quotParts x y).1.natAbs % (quotParts x y).2.toNat ≠ 0) :
    let r := divFloatDirected x y .ToZero
    r.isfinite = true ∧ r.toRat.1 = (quotParts x y).1.tdiv (quotParts x y).2 * (r.toRat.2 : Int) := by
  let n := (quotParts x y).1
  let d := (quotParts x y).2.toNat
  let rem := remFloatDirected x y .ToZero
  let f := quotParts rem y
  let z := n.natAbs/d
  let P := 2^(T.fmt.sb-e)
  let u := div_IEEEFloat x y
  let v := div_IEEEFloat rem y
  have hd := quotParts_den_positive T x y hx hy hyz
  have hd0 : 0 < d := by dsimp only [d]; omega
  have hd' : (d : Int) = (quotParts x y).2 := by dsimp only [d]; omega
  have hge : d ≤ n.natAbs :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos e)) hl
  have hz : 1 ≤ z := (Nat.le_div_iff_mul_le hd0).mpr (by simpa only [Nat.one_mul] using hge)
  have hz' : z < 2^T.fmt.sb := by
    apply (Nat.div_lt_iff_lt_mul hd0).mpr
    rw [Nat.mul_comm (2^T.fmt.sb) d]
    exact Nat.lt_of_lt_of_le hh (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨hr, m, b, s, _, hb, hb', hm, hf⟩ :=
    truncating_remainder_significands T x y hx hy hyz hd hge
  let A := m*2^s
  let a := A%b
  change n.natAbs*b = A*d at hm
  have hmod := residue_cross hm
  have ha : 0 < a := by
    apply Nat.pos_of_ne_zero
    intro h
    change n.natAbs%d*b = a*d at hmod
    rw [h, Nat.zero_mul] at hmod
    exact hnz ((Nat.mul_eq_zero.mp hmod).resolve_right (Nat.ne_of_gt hb))
  have hAd : A/b = z := by
    change A/b = n.natAbs/d
    rw [← Nat.mul_div_mul_right A b hd0, ← Nat.mul_div_mul_right n.natAbs d hb,
      ← hm, Nat.mul_comm b d]
  have hA : A = z*b+a := by
    have h := Nat.div_add_mod' A b
    rw [hAd] at h
    exact h.symm
  have hfd := quotParts_den_positive T rem y hr hy hyz
  have hfden : f.2.natAbs = f.2.toNat := by change 0 < f.2 at hfd; omega
  have hfd' : 0 < f.2.toNat := by change 0 < f.2 at hfd; omega
  change f.1.natAbs*b = a*f.2.natAbs at hf
  rw [hfden] at hf
  obtain ⟨k, hk, _, hv, hV⟩ :=
    roundRat_residue_grid T f.1 f.2.toNat b a (rem.signbit != y.signbit) hfd' hb hb' ha
      (Nat.mod_lt A hb) hf
  let R := 2^(T.fmt.sb+k)
  let q := Fl.roundQuotient ((z*b+a)*P) b
  let c := Fl.roundQuotient (a*R) b
  have hvc := divide_rounds_quotParts T rem y hr hy hyz
  change v = Fl.roundRat f.1 f.2.toNat (rem.signbit != y.signbit) at hvc
  rw [← hvc] at hv hV
  obtain ⟨hu, hU⟩ := division_normal_grid_value T x y hx hy hyz hd e (by omega) hl hh
  have hq : Fl.roundQuotient (n.natAbs*P) d = q := by
    have h : (n.natAbs*P)*b = ((z*b+a)*P)*d := calc
      _ = (n.natAbs*b)*P := by ac_rfl
      _ = _ := by rw [hm, hA]; ac_rfl
    exact Nat.le_antisymm (roundQuotient_mono_cross hd0 hb (Nat.le_of_eq h))
      (roundQuotient_mono_cross hb hd0 (Nat.le_of_eq h.symm))
  let U := u.toRat.2
  let D := v.toRat.2
  change u.toRat.1*(P : Int) =
    (if n < 0 then -(Fl.roundQuotient (n.natAbs*P) d : Int)
      else (Fl.roundQuotient (n.natAbs*P) d : Int))*(U : Int) at hU
  rw [hq] at hU
  have hC : v.toRat.1.natAbs*R = c*D := by
    have h := congrArg Int.natAbs hV
    by_cases hs : f.1 < 0 <;> simpa only [hs, ite_true, ite_false, Int.natAbs_mul,
      Int.natAbs_neg, Int.natAbs_natCast] using h
  have hV' := (truncating_correction_threshold T x y hx hy hyz hge hnz).2.2.2.2.2
  change v.toRat.1 = (if n < 0 then -(v.toRat.1.natAbs : Int) else (v.toRat.1.natAbs : Int)) at hV'
  have hVR : v.toRat.1*(R : Int) = (if n < 0 then -(c : Int) else (c : Int))*(D : Int) := by
    have h : (v.toRat.1.natAbs : Int)*R = (c : Int)*D := by
      exact_mod_cast hC
    rw [hV']
    by_cases hs : n < 0 <;> simp only [hs, ite_true, ite_false, Int.neg_mul, h]
  have hsb : 1 ≤ T.fmt.sb := by cases T <;> decide
  have hR : 4 ≤ R :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 2 ≤ T.fmt.sb+k by omega)
  let N := u.toRat.1*(D : Int)-v.toRat.1*(U : Int)
  let E := U*D
  let K := P*R
  let W : Int := (q : Int)*R-(c : Int)*P
  have hE : 0 < E := Nat.mul_pos (Fl.toRat_key (good_fty T) u hu).1
    (Fl.toRat_key (good_fty T) v hv).1
  have hK : 0 < K := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hW : -(K : Int) ≤ 4*(W-(z : Int)*K) ∧ 4*(W-(z : Int)*K) ≤ (K : Int) := by
    by_cases hfine : e+2 ≤ T.fmt.sb
    · exact quotient_cancel_fine_grids z a b P R hb
        (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 2 ≤ T.fmt.sb-e by omega)) hR
    have he' : e+1 = T.fmt.sb := by omega
    have hP : P = 2 := by rw [show P = 2^(T.fmt.sb-e) from rfl, show T.fmt.sb-e = 1 by omega]
    have hzlo : 2^e ≤ z := (Nat.le_div_iff_mul_le hd0).mpr (by simpa only [Nat.mul_comm] using hl)
    have hz4 : 2^(T.fmt.sb+1) ≤ 4*z := by
      rw [← he', show e+1+1 = e+2 by omega, Nat.pow_add]
      simpa only [Nat.mul_comm] using Nat.mul_le_mul_left 4 hzlo
    have hnot (t : Nat) (ht : t % 2 = 1) : 4*a ≠ t*b := by
      intro h
      apply quotient_excludes_dyadic_midpoint T x y hx hy hyz hd hge (4*z+t) 2 (by omega) (by omega)
      change n.natAbs*4 = (4*z+t)*d
      apply Nat.eq_of_mul_eq_mul_right hb
      calc
        _ = (n.natAbs*b)*4 := by ac_rfl
        _ = (4*z+t)*d*b := by
          rw [hm, hA, Nat.add_mul, Nat.add_mul]
          have heq : a*d*4 = t*d*b := by
            rw [show a*d*4 = (4*a)*d by ac_rfl, h]; ac_rfl
          rw [heq]
          simp only [Nat.add_mul]
          congr 1 <;> ac_rfl
    have hcb : c ≤ R := by
      rw [← show Fl.roundQuotient R 1 = R by simp [Fl.roundQuotient, Nat.mod_one]]
      apply roundQuotient_mono_cross hb (by decide)
      rw [Nat.mul_one, Nat.mul_comm R b]
      exact Nat.mul_le_mul_right R (Nat.le_of_lt (Nat.mod_lt A hb))
    have hcut (t : Nat) :
        (4*a < t*b → 4*(c : Int) ≤ (t : Int)*R) ∧
        (t*b < 4*a → (t : Int)*R ≤ 4*(c : Int)) := by
      have h := roundQuotient_fraction_threshold (a := a) (b := b) (c := t)
        (j := T.fmt.sb+k) hb (by omega)
      exact ⟨fun ht => by exact_mod_cast h.1 (Nat.le_of_lt ht),
        fun ht => by exact_mod_cast h.2 (Nat.le_of_lt ht)⟩
    have h1 := hcut 1
    have h3 := hcut 3
    have hcanc := quotient_cancel_half_grid (q := z) (v := (c : Int)) (D := (R : Int))
      hb (Nat.mod_lt A hb) (by simpa using hnot 1 (by decide)) (hnot 3 (by decide))
      ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr hcb⟩
      (by simpa only [Nat.one_mul, Int.natCast_one, Int.one_mul] using h1.1)
      (by simpa only [Nat.one_mul, Int.natCast_one, Int.one_mul] using h1.2)
      (by exact h3.1) (by exact h3.2)
    have hq2 : q = Fl.roundQuotient (2*(z*b+a)) b := by
      simp only [q, hP, Nat.mul_comm (z*b+a) 2]
    change -(R : Int) ≤ (2*(Fl.roundQuotient (2*(z*b+a)) b : Int)-4*(z : Int))*R-4*c ∧
      (2*(Fl.roundQuotient (2*(z*b+a)) b : Int)-4*(z : Int))*R-4*c ≤ (R : Int) at hcanc
    rw [← hq2] at hcanc
    have hK' : (K : Int) = 2*(R : Int) := by simp only [K, hP, Int.natCast_mul]; rfl
    have hW' : W = (q : Int)*R-2*(c : Int) := by
      simp only [W, hP, show ((2 : Nat) : Int) = 2 from rfl, Int.mul_comm (c : Int) 2]
    rw [hK', hW']
    simp only [Int.sub_mul, ← Int.mul_assoc] at hcanc ⊢
    have hzR : (z : Int)*2*R = 2*((z : Int)*R) := by ac_rfl
    have hzR' : (4 : Int)*z*R = 4*((z : Int)*R) := Int.mul_assoc ..
    have hqR : (2 : Int)*q*R = 2*((q : Int)*R) := Int.mul_assoc ..
    rw [hzR]
    rw [hzR', hqR] at hcanc
    omega
  have hZK : (K : Int) ≤ (z : Int)*K := by
    have h := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ z by omega) (Int.natCast_nonneg K)
    rwa [Int.one_mul] at h
  have hWpos : 0 < W := by omega
  have hNE : N*(K : Int) = (if n < 0 then -W else W)*(E : Int) := by
    calc
      _ = (u.toRat.1*(P : Int))*(D*R : Nat) - (v.toRat.1*(R : Int))*(U*P : Nat) := by
        simp only [N, K, Int.sub_mul, Int.natCast_mul]
        congr 1 <;> ac_rfl
      _ = _ := by
        rw [hU, hVR]
        have hq' : (q : Int)*U*(D*R) = (q : Int)*R*(U*D) := by ac_rfl
        have hc' : (c : Int)*D*(U*P) = (c : Int)*P*(U*D) := by ac_rfl
        by_cases hn : n < 0 <;>
          simp only [W, E, hn, ite_true, ite_false, Int.natCast_mul, Int.neg_sub, Int.sub_mul,
            Int.neg_mul, hq', hc']
        omega
  have hsign : N < 0 ↔ n < 0 := by
    have hp := Int.natCast_pos.mpr hK
    have hEp := Int.natCast_pos.mpr hE
    have hsign := (Int.mul_lt_mul_right (a := (K : Int)) (b := N) (c := 0) hp).symm
    rw [hNE, Int.zero_mul] at hsign
    by_cases hn : n < 0
    · have h := Int.mul_neg_of_neg_of_pos (show -W < 0 by omega) hEp
      simpa only [hn, iff_true] using hsign.mpr (by simpa only [hn, ite_true] using h)
    · have h := Int.mul_pos hWpos hEp
      simp only [hn, ite_false, iff_false] at hsign ⊢
      omega
  let w := W.toNat
  have hw : (w : Int) = W := by dsimp only [w]; omega
  have hcross : N.natAbs*K = w*E := by
    have h := congrArg Int.natAbs hNE
    by_cases hn : n < 0 <;>
      simpa only [hn, ite_true, ite_false, Int.natAbs_mul, Int.natAbs_neg,
        Int.natAbs_natCast, ← hw] using h
  have hLo : 4*(z*K) ≤ 4*w+K := by exact_mod_cast (show 4*((z : Int)*K) ≤ 4*(w : Int)+K by rw [hw]; omega)
  have hHi : 4*w ≤ 4*(z*K)+K := by exact_mod_cast (show 4*(w : Int) ≤ 4*((z : Int)*K)+K by rw [hw]; omega)
  have hL : 4*(z*E) ≤ 4*N.natAbs+E := by
    apply Nat.le_of_mul_le_mul_right _ hK
    rw [Nat.add_mul, Nat.mul_assoc 4 N.natAbs K, hcross]
    have h : 4*(z*E)*K = (4*(z*K))*E := by ac_rfl
    rw [h, Nat.mul_comm E K]
    simpa only [Nat.add_mul, Nat.mul_assoc] using Nat.mul_le_mul_right E hLo
  have hH : 4*N.natAbs ≤ 4*(z*E)+E := by
    apply Nat.le_of_mul_le_mul_right _ hK
    rw [Nat.add_mul, Nat.mul_assoc 4 N.natAbs K, hcross]
    have h : 4*(z*E)*K = (4*(z*K))*E := by ac_rfl
    rw [h, Nat.mul_comm E K]
    simpa only [Nat.add_mul, Nat.mul_assoc] using Nat.mul_le_mul_right E hHi
  have hbnd : 2^T.fmt.sb ≤ 2^(T.fmt.sb+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hcap : N.natAbs < E*2^(T.fmt.sb+1) := by
    have h := Nat.mul_le_mul_right E (show z+1 ≤ 2^T.fmt.sb by omega)
    rw [Nat.add_mul, Nat.one_mul] at h
    exact Nat.lt_of_lt_of_le (show N.natAbs < 2^T.fmt.sb*E by omega)
      (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hbnd)
  have hres := division_round_quarter_center T N E (u.signbit && !v.signbit)
    hE hcap z hz (by omega) hL hH
  have hsub := EpsilonProofs.sub_finite_rational u v hu hv
  change sub_IEEEFloat u v = Fl.roundRat N E (u.signbit && !v.signbit) at hsub
  dsimp only at hres
  rw [← hsub] at hres
  have ht : n.tdiv (quotParts x y).2 = if n < 0 then -(z : Int) else (z : Int) := by
    rw [← hd']
    by_cases hn : n < 0
    · rw [ite_eq_left hn, show n = -(n.natAbs : Int) by omega, Int.neg_tdiv, ← Int.ofNat_tdiv]
    · rw [ite_eq_right hn, show n = (n.natAbs : Int) by omega, ← Int.ofNat_tdiv]
  let r := round_Nearest_llvm (sub_IEEEFloat u v)
  change r.isfinite = true ∧ r.toRat.1 = n.tdiv (quotParts x y).2 * (r.toRat.2 : Int)
  rw [ht]
  simpa only [hsign] using hres

open JuliaLean.Proofs.base.float in
private theorem roundRat_small_finite (T : FTy) (n : Int) (d : Nat) (s : Bool)
    (h : n.natAbs < d) : (Fl.roundRat n d s : FV T).isfinite = true := by
  have hd : 0 < d := by omega
  have hb : 1 < T.fmt.bias := by cases T <;> decide
  by_cases hn : n = 0
  · subst n
    simpa only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hd, ite_false, ite_true] using
      (show (Fl.zero s : FV T).isfinite = true by cases T <;> cases s <;> decide)
  have hN : 0 < n.natAbs := by omega
  have hdN : d ≤ n.natAbs*2^(d.log2+1) := by
    have ha := Nat.mul_le_mul_right (2^(d.log2+1)) (show 1 ≤ n.natAbs by omega)
    simp only [Nat.one_mul] at ha
    exact Nat.le_trans (Nat.le_of_lt (Nat.lt_log2_self (n := d))) ha
  obtain ⟨k, hk, _, hl, hh⟩ := choose_fractional_binade hdN h
  by_cases hB : k < T.fmt.bias
  · obtain ⟨hpack, hq⟩ := roundRat_negative_grid T n d s hd k hk hB hl hh
    rw [hpack]
    exact (pack_normal_grid_value T (decide (n < 0)) _ (T.fmt.sb+k) (by omega) hq).1
  let f := T.fmt
  let j := f.bias+f.sb-1
  let q := Fl.roundQuotient (n.natAbs*2^j) d
  have hB' : f.bias ≤ k := by change T.fmt.bias ≤ k; omega
  have hj : 1-(f.bias : Int)-f.sb = -(j : Int) := by dsimp only [j, f]; omega
  have hE := floorLog2Rat_of_negative_binade hk hd hl hh
  have hmax : -(k : Int)-(f.sb : Int) ≤ -(j : Int) := by dsimp only [j]; omega
  have hover : ¬ -(k : Int) ≥ (T.fmt.emax : Int)-T.fmt.bias := by
    have ha := (good_fty T).emax_eq
    change T.fmt.emax = 2*T.fmt.bias+1 at ha
    omega
  by_cases hund : -(k : Int) < -((T.fmt.bias : Int)+T.fmt.sb)-1
  · rw [show (Fl.roundRat n d s : FV T) = Fl.zero (decide (n < 0)) by
      simp only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hd, hn, hE, hover, hund, ite_false, ite_true]]
    generalize decide (n < 0) = sign
    cases T <;> cases sign <;> decide
  have hk' : j ≤ k-1+f.sb := by dsimp only [j]; omega
  have hscaled : n.natAbs*2^j < d*2^f.sb := by
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk'))
    have heq : (k-1).succ = k := by omega
    have hlt : n.natAbs*2^(k-1) < d := by
      refine Nat.lt_of_mul_lt_mul_right (show (n.natAbs*2^(k-1))*2 < d*2 from ?_)
      rw [Nat.mul_assoc, ← Nat.pow_succ, heq, Nat.mul_comm d 2]
      exact hh
    rw [Nat.pow_add, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
  have hq : q ≤ 2^f.sb := by
    have hlt := (Nat.div_lt_iff_lt_mul hd).mpr
      (by rwa [Nat.mul_comm (2^f.sb) d] : n.natAbs*2^j < 2^f.sb*d)
    have hbound := (roundQuotient_floor_bounds (n.natAbs*2^j) d).2.1
    change Fl.roundQuotient (n.natAbs*2^j) d ≤ _
    omega
  have hround : (Fl.roundRat n d s : FV T) = Fl.packRounded (decide (n < 0)) q (-(j : Int)) := by
    unfold Fl.roundRat
    change 1-(T.fmt.bias : Int)-T.fmt.sb = -(j : Int) at hj
    have hm : -(k : Int)-(T.fmt.sb : Int) ≤ -(j : Int) := hmax
    simp only [beq_iff_eq, Nat.ne_of_gt hd, hn, hE, hover, hund, ite_false, hj, Int.max_eq_right hm]
    change Fl.packRounded _ _ _ = _
    by_cases h0 : j = 0
    · simp [q, h0]
    · simp only [show ¬ (0 : Int) ≤ -(j : Int) by omega, ite_false, Int.neg_neg, Int.toNat_natCast, q]
  rw [hround]
  by_cases hq' : q = 2^f.sb
  · change q = 2^T.fmt.sb at hq'
    change q ≤ 2^T.fmt.sb at hq
    exact (pack_normal_grid_value T (decide (n < 0)) q j (by dsimp only [j, f]; omega)
      ⟨by omega, Nat.le_trans hq (Nat.pow_le_pow_right (by decide) (by omega))⟩).1
  have hq'' : q < 2^f.sb := by omega
  let sign := decide (n < 0)
  have hpack : (Fl.packRounded sign q (-(j : Int)) : FV T) = Fl.pack sign 0 q := by
    by_cases hqz : q = 0
    · rw [hqz]
      cases sign <;> simp [Fl.packRounded, Fl.zero, Fl.pack]
    · have hex : -(j : Int)+(f.bias : Int)+f.sb = 1 := by dsimp only [j, f]; omega
      have hc : ¬ 2^(f.sb+1) ≤ q := by rw [Nat.pow_succ]; omega
      have hem : (1 : Int) < f.emax := by cases T <;> decide
      change (Fl.packRounded sign q (-(j : Int)) : Fl f) = Fl.pack sign 0 q
      unfold Fl.packRounded
      simp only [beq_iff_eq, hqz, hc, ite_false, hex, show ¬ (1 : Int) ≥ f.emax by omega,
        hq'', ite_true, Fl.pack, Nat.zero_mul, Nat.zero_add, Bool.false_and]
  rw [hpack]
  have hr := Fl.pack_parts (f := f) sign 0 q (Nat.two_pow_pos _) hq''
  have hem : 0 < f.emax := by cases T <;> decide
  simpa only [Fl.isfinite, hr.2.1, bne_iff_ne] using (show 0 ≠ f.emax by omega)

open JuliaLean.Promotion (Fl.key Fmt.den Fmt.den_pos) in
open JuliaLean.Proofs.base.float in
private theorem quotient_magnitude_lt (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hd : 0 < (quotParts x y).2) (h : (quotParts x y).1.natAbs < (quotParts x y).2.toNat) :
    x.magnitude < y.magnitude := by
  let p := quotParts x y
  let X := x.key.natAbs
  let Y := y.key.natAbs
  let D := T.fmt.den
  have hX := congrArg Int.natAbs (Fl.toRat_key (good_fty T) x hx).2
  have hY := congrArg Int.natAbs (Fl.toRat_key (good_fty T) y hy).2
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hX hY
  change x.toRat.1.natAbs*D = X*x.toRat.2 at hX
  change y.toRat.1.natAbs*D = Y*y.toRat.2 at hY
  have hp : p.1.natAbs = x.toRat.1.natAbs*y.toRat.2 ∧ p.2.natAbs = x.toRat.2*y.toRat.1.natAbs := by
    dsimp only [p, quotParts]
    split <;> simp [Int.natAbs_mul]
  have hp' : p.2.natAbs = p.2.toNat := by change 0 < p.2 at hd; omega
  have he : p.1.natAbs*Y = p.2.toNat*X := by
    apply Nat.eq_of_mul_eq_mul_right (Fmt.den_pos T.fmt)
    change (p.1.natAbs*Y)*D = (p.2.toNat*X)*D
    rw [← hp', hp.1, hp.2]
    calc
      _ = (x.toRat.1.natAbs*D)*(Y*y.toRat.2) := by ac_rfl
      _ = (X*x.toRat.2)*(y.toRat.1.natAbs*D) := by rw [hX, hY]
      _ = _ := by ac_rfl
  have hYpos : 0 < Y := by
    by_cases hz : Y = 0
    · rw [hz, Nat.mul_zero] at he
      have hd' : 0 < p.2.toNat := by change 0 < p.2 at hd; omega
      have hy' : y.toRat.1.natAbs = 0 := by
        rw [hz, Nat.zero_mul] at hY
        exact (Nat.mul_eq_zero.mp hY).resolve_right (Nat.ne_of_gt (Fmt.den_pos T.fmt))
      rw [← hp', hp.2, hy', Nat.mul_zero] at hd'
      omega
    · omega
  have ht := Nat.mul_lt_mul_of_pos_right h hYpos
  change p.1.natAbs*Y < p.2.toNat*Y at ht
  rw [he] at ht
  have hxy : X < Y := Nat.lt_of_mul_lt_mul_left ht
  change x.key.natAbs < y.key.natAbs at hxy
  rw [RemainderProofs.key_natAbs, RemainderProofs.key_natAbs] at hxy
  by_cases h' : x.magnitude < y.magnitude
  · exact h'
  · have hh := magKey_mono T.fmt (show y.magnitude ≤ x.magnitude by omega)
    omega

theorem truncating_division_small (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (h : (quotParts x y).1.natAbs < (quotParts x y).2.toNat) :
    divFloatDirected x y .ToZero = Fl.zero false := by
  apply truncating_division_of_smaller_magnitude T x y hx hy hyz
    (quotient_magnitude_lt T x y hx hy (quotParts_den_positive T x y hx hy hyz) h)
  rw [divide_rounds_quotParts T x y hx hy hyz]
  exact roundRat_small_finite T _ _ _ h

open JuliaLean.Proofs.base.float in
private theorem roundRat_exact_integer (T : FTy) (z : Int) (d : Nat) (s : Bool)
    (hd : 0 < d) (hz : z ≠ 0) (hcap : z.natAbs < 2^(T.fmt.sb+1)) :
    let r : FV T := Fl.roundRat (z*(d : Int)) d s
    r.isfinite = true ∧ r.toRat.1 = z*(r.toRat.2 : Int) := by
  let e := z.natAbs.log2
  let j := T.fmt.sb-e
  let P := 2^j
  have ha : 0 < z.natAbs := by omega
  have he : e ≤ T.fmt.sb := by
    have ht := (Nat.log2_lt (Nat.ne_of_gt ha)).mpr hcap
    change e < T.fmt.sb+1 at ht
    omega
  have hL : 2^e ≤ z.natAbs := Nat.log2_self_le (Nat.ne_of_gt ha)
  have hH : z.natAbs < 2^(e+1) := Nat.lt_log2_self
  have hN : (z*(d : Int)).natAbs = d*z.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm]
  obtain ⟨hpack, hq⟩ := roundRat_normal_grid T (z*(d : Int)) d s hd e he
    (by rw [hN]; exact Nat.mul_le_mul_left d hL)
    (by rw [hN]; exact Nat.mul_lt_mul_of_pos_left hH hd)
  have hq' : Fl.roundQuotient ((z*(d : Int)).natAbs*P) d = z.natAbs*P := by
    rw [hN, show d*z.natAbs*P = (z.natAbs*P)*d by ac_rfl, Fl.roundQuotient_exact _ _ hd]
  change 2^T.fmt.sb ≤ Fl.roundQuotient ((z*(d : Int)).natAbs*P) d ∧
    Fl.roundQuotient ((z*(d : Int)).natAbs*P) d ≤ 2^(T.fmt.sb+1) at hq
  change (Fl.roundRat (z*(d : Int)) d s : FV T) =
    Fl.packRounded (decide (z*(d : Int) < 0)) (Fl.roundQuotient ((z*(d : Int)).natAbs*P) d)
      (-(j : Int)) at hpack
  rw [hq'] at hq hpack
  have hdp := Int.natCast_pos.mpr hd
  have hs : z*(d : Int) < 0 ↔ z < 0 := by
    have h := Int.mul_lt_mul_right (a := (d : Int)) (b := z) (c := 0) hdp
    simpa only [Int.zero_mul] using h
  rw [show decide (z*(d : Int) < 0) = decide (z < 0) by simp [hs]] at hpack
  have hb : 0 < T.fmt.bias := by cases T <;> decide
  have hval := pack_normal_grid_value T (decide (z < 0)) (z.natAbs*P) j (by dsimp only [j]; omega) hq
  simp only [decide_eq_true_eq] at hval
  rw [← hpack] at hval
  let r : FV T := Fl.roundRat (z*(d : Int)) d s
  change r.isfinite = true ∧ r.toRat.1 = z*(r.toRat.2 : Int)
  refine ⟨hval.1, ?_⟩
  have heq : (if z < 0 then -((z.natAbs*P : Nat) : Int) else ((z.natAbs*P : Nat) : Int)) = z*P := by
    rw [Int.natCast_mul]
    by_cases hs' : z < 0
    · rw [ite_eq_left hs', ← Int.neg_mul, show -(z.natAbs : Int) = z by omega]
    · rw [ite_eq_right hs', show (z.natAbs : Int) = z by omega]
  rw [heq, Int.mul_right_comm z] at hval
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos _))) hval.2

open JuliaLean.Proofs.base.float in
private theorem division_sub_zero_integral (T : FTy) (u v : FV T)
    (hu : u.isfinite = true) (hv : v.isfinite = true)
    (z : Int) (hz : z ≠ 0) (hcap : z.natAbs < 2^(T.fmt.sb+1))
    (hU : u.toRat.1 = z*(u.toRat.2 : Int)) (hV : v.toRat.1 = 0) :
    let r := round_Nearest_llvm (sub_IEEEFloat u v)
    r.isfinite = true ∧ r.toRat.1 = z*(r.toRat.2 : Int) := by
  have hsub := EpsilonProofs.sub_finite_rational u v hu hv
  let D := u.toRat.2*v.toRat.2
  have hD : 0 < D := Nat.mul_pos (Fl.toRat_key (good_fty T) u hu).1
    (Fl.toRat_key (good_fty T) v hv).1
  rw [hU, hV, Int.zero_mul, Int.sub_zero, Int.mul_assoc, ← Int.natCast_mul] at hsub
  have hw := roundRat_exact_integer T z D (u.signbit && !v.signbit) hD hz hcap
  dsimp only at hw
  change sub_IEEEFloat u v = Fl.roundRat (z*(D : Int)) D (u.signbit && !v.signbit) at hsub
  rw [← hsub] at hw
  apply division_final_round T (sub_IEEEFloat u v) z hw.1 (Nat.le_of_lt hcap)
  all_goals rw [hw.2, Int.sub_self, Int.mul_zero]
  all_goals exact Int.natCast_pos.mpr (Fl.toRat_key (good_fty T) _ hw.1).1

open JuliaLean.Proofs.base.float in
private theorem truncating_division_integral (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (z : Int) (hz : z ≠ 0) (hcap : z.natAbs < 2^(T.fmt.sb+1))
    (he : (quotParts x y).1 = z*(quotParts x y).2) :
    let r := divFloatDirected x y .ToZero
    r.isfinite = true ∧ r.toRat.1 = z*(r.toRat.2 : Int) := by
  let d := (quotParts x y).2.toNat
  have hd := quotParts_den_positive T x y hx hy hyz
  have hd' : 0 < d := by dsimp only [d]; omega
  have hdc : (d : Int) = (quotParts x y).2 := by dsimp only [d]; omega
  let u := div_IEEEFloat x y
  have hu := roundRat_exact_integer T z d (x.signbit != y.signbit) hd' hz hcap
  have hu' := divide_rounds_quotParts T x y hx hy hyz
  rw [he, ← hdc] at hu'
  change u = Fl.roundRat (z*(d : Int)) d (x.signbit != y.signbit) at hu'
  dsimp only at hu
  rw [← hu'] at hu
  let r := remFloatDirected x y .ToZero
  let f := quotParts r y
  obtain ⟨hr, hf⟩ := truncating_remainder_ratio T x y hx hy hyz
  change f.1*(quotParts x y).2 = ((quotParts x y).1.tmod (quotParts x y).2)*f.2 at hf
  have hzmod : (quotParts x y).1.tmod (quotParts x y).2 = 0 := by rw [he]; simp
  rw [hzmod, Int.zero_mul] at hf
  have hf0 := (Int.mul_eq_zero.mp hf).resolve_right (Int.ne_of_gt hd)
  let v := div_IEEEFloat r y
  have hv' := divide_rounds_quotParts T r y hr hy hyz
  have hfd := quotParts_den_positive T r y hr hy hyz
  have hfd' : 0 < f.2.toNat := by change 0 < f.2 at hfd; omega
  change v = Fl.roundRat f.1 f.2.toNat (r.signbit != y.signbit) at hv'
  have hv : v.isfinite = true := by
    rw [hv']
    apply roundRat_small_finite
    simpa only [hf0, Int.natAbs_zero] using hfd'
  have hv0 : v.toRat.1 = 0 := by
    rw [hv', hf0]
    simp only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hfd', ite_false, ite_true]
    generalize (r.signbit != y.signbit) = b
    cases T <;> cases b <;> decide
  exact division_sub_zero_integral T u v hu.1 hv z hz hcap hu.2 hv0

theorem truncating_division_exact (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (hr : quotInIntRange x y) :
    let r := divFloatDirected x y .ToZero
    r.isfinite = true ∧ r.toRat.1 = (quotParts x y).1.tdiv (quotParts x y).2 * (r.toRat.2 : Int) := by
  let n := (quotParts x y).1
  let d := (quotParts x y).2.toNat
  let z := n.tdiv (quotParts x y).2
  have hd : 0 < (quotParts x y).2 := hr.1
  have hd' : 0 < d := by dsimp only [d]; omega
  have hdc : (d : Int) = (quotParts x y).2 := by dsimp only [d]; omega
  have hcap : n.natAbs < d*2^(T.fmt.sb+1) := by
    apply Int.ofNat_lt.mp
    simpa only [Int.natCast_mul, Int.natCast_pow, hdc, Int.mul_comm,
      show ((2 : Nat) : Int) = 2 from rfl] using hr.2
  have hz : z.natAbs = n.natAbs/d := by
    simp only [z, Int.natAbs_tdiv]
    congr 1
    omega
  by_cases hsmall : n.natAbs < d
  · have h := truncating_division_small T x y hx hy hyz hsmall
    have hz0 : z = 0 := by rw [Nat.div_eq_of_lt hsmall] at hz; omega
    dsimp only
    rw [h]
    change (Fl.zero false : FV T).isfinite = true ∧ (Fl.zero false : FV T).toRat.1 = z * _
    rw [hz0, Int.zero_mul]
    cases T <;> decide
  have hz0 : z ≠ 0 := by
    have h := (Nat.le_div_iff_mul_le hd').mpr (show 1*d ≤ n.natAbs by omega)
    omega
  have hzcap : z.natAbs < 2^(T.fmt.sb+1) := by
    rw [hz]
    apply (Nat.div_lt_iff_lt_mul hd').mpr
    simpa only [Nat.mul_comm] using hcap
  by_cases hmod : n.natAbs%d = 0
  · have h := Int.tmod_def n (quotParts x y).2
    have hr0 : n.tmod (quotParts x y).2 = 0 := by
      have he : (n.tmod (quotParts x y).2).natAbs = 0 := by
        rw [← hdc, Int.natAbs_tmod, Int.natAbs_natCast, hmod]
      omega
    rw [hr0] at h
    have he : n = z*(quotParts x y).2 := by
      change n = n.tdiv (quotParts x y).2 * (quotParts x y).2
      rw [Int.mul_comm]
      omega
    exact truncating_division_integral T x y hx hy hyz z hz0 hzcap he
  obtain ⟨e, he, hl, hh⟩ := quotient_normal_binade T hd' (Nat.le_of_not_gt hsmall) hcap
  by_cases htop : e = T.fmt.sb
  · subst e
    exact truncating_division_top T x y hx hy hyz hr
      ((Nat.le_div_iff_mul_le hd').mpr (by simpa only [Nat.mul_comm] using hl)) hmod
  exact truncating_division_normal T x y hx hy hyz e (by omega) hl hh hmod

open JuliaLean.Proofs.base.float in
private theorem division_zero_encoding (T : FTy) (x : FV T) (hx : x.iszero = true) :
    x = Fl.zero x.signbit := by
  have hm : x.magnitude = 0 := of_decide_eq_true hx
  have hb := (Fl.bits_split x).1
  have h : (Fl.zero x.signbit : FV T).toBits =
      (if x.signbit then 2^(T.fmt.eb+T.fmt.sb) else 0) := by
    cases hs : x.signbit <;> cases T <;> decide
  have he : x.toBits = (Fl.zero x.signbit : FV T).toBits := by
    rw [h]
    simpa only [hm, Nat.add_zero] using hb
  calc
    x = Fl.ofBits x.toBits := (Fl.ofBits_toBits x).symm
    _ = Fl.zero x.signbit := by rw [he, Fl.ofBits_toBits]

open JuliaLean.Proofs.base.float in
private theorem division_zero_lt (T : FTy) (x : FV T)
    (hx : x.isfinite = true) (hz : x.iszero = false) :
    lt_float (zero_float T) x = !x.signbit := by
  have h0n : (Fl.zero false : FV T).isnan = false := by cases T <;> decide
  have h0z : (Fl.zero false : FV T).iszero = true := by cases T <;> decide
  have h0b : (Fl.zero false : FV T).toBits = 0 := by cases T <;> decide
  have h0s : (Fl.zero false : FV T).signbit = false := by cases T <;> decide
  have hm : 0 < x.magnitude := by
    have h := beq_eq_false_iff_ne.mp hz
    omega
  have hb := (Fl.bits_split x).1
  have hpos : 0 < x.toBits := by cases x.signbit <;> omega
  change Fl.lt (Fl.zero false) x = _
  simp only [Fl.lt, h0n, h0z, h0b, h0s, Fl.isnan_of_finite hx, hz]
  cases hs : x.signbit <;> simp [hpos]

open JuliaLean.Proofs.base.float JuliaLean.C in
private theorem division_mod_branches (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false) :
    let r := rem_IEEEFloat x y
    mod_AbstractFloat x y =
      if r.iszero then Fl.zero y.signbit
      else if r.signbit != y.signbit then add_float r y else r := by
  let r := rem_IEEEFloat x y
  have hr := (RemainderProofs.rem_IEEEFloat_tmod x y hx hy hyz).1
  have hi : isinf_callee y = false := by
    change isinf_IEEEFloat y = false
    rw [isinf_IEEEFloat_eq, Fl.isinf_of_finite hy]
  unfold mod_AbstractFloat mod_generic
  simp only [hi, Bool.false_and, Bool.false_eq_true, ite_false]
  change (if iszero_float r then copysign_float r y
    else if xor (lt_float (zero_float T) r) (lt_float (zero_float T) y) then add_float r y else r) = _
  rw [iszero_float_eq]
  cases hz : r.iszero
  · simp only [Bool.false_eq_true, ite_false]
    rw [division_zero_lt T r hr hz, division_zero_lt T y hy hyz]
    have hh : xor (!r.signbit) (!y.signbit) = (r.signbit != y.signbit) := by
      cases r.signbit <;> cases y.signbit <;> rfl
    rw [hh]
  · simp only [ite_true]
    have h := division_zero_encoding T r hz
    calc
      copysign_float r y = copysign_float (Fl.zero r.signbit) y := congrArg (fun a => copysign_float a y) h
      _ = Fl.zero y.signbit := by
        have hm : (Fl.zero r.signbit : FV T).magnitude = 0 := by
          generalize r.signbit = b
          cases T <;> cases b <;> decide
        unfold copysign_float jlCopysignFloat
        rw [hm, Nat.zero_add, finishFloat_eq]
        rfl

open JuliaLean.Proofs.base.float in
private theorem division_mod_same_sign (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (hs : x.signbit = y.signbit) :
    mod_AbstractFloat x y = rem_IEEEFloat x y := by
  let r := rem_IEEEFloat x y
  have hrs : r.signbit = y.signbit := (RemainderProofs.rem_IEEEFloat_tmod x y hx hy hyz).2.1.trans hs
  rw [division_mod_branches T x y hx hy hyz]
  change (if r.iszero then Fl.zero y.signbit else if r.signbit != y.signbit then add_float r y else r) = r
  cases hr : r.iszero
  · simp only [Bool.false_eq_true, ite_false, hrs, bne_self_eq_false]
  · simp only [ite_true]
    rw [← hrs]
    exact (division_zero_encoding T r hr).symm

open JuliaLean.Promotion (Fl.key) in
open JuliaLean.Proofs.base.float in
private theorem division_key_sign_injective (T : FTy) (x y : FV T)
    (hk : x.key = y.key) (hs : x.signbit = y.signbit) : x = y := by
  have h := congrArg Int.natAbs hk
  rw [RemainderProofs.key_natAbs, RemainderProofs.key_natAbs] at h
  have hm : x.magnitude = y.magnitude := by
    by_cases hxy : x.magnitude < y.magnitude
    · have h' := magKey_strictMono T.fmt hxy
      omega
    by_cases hyx : y.magnitude < x.magnitude
    · have h' := magKey_strictMono T.fmt hyx
      omega
    omega
  have hb : x.toBits = y.toBits := by
    rw [(Fl.bits_split x).1, (Fl.bits_split y).1, hm, hs]
  calc
    x = Fl.ofBits x.toBits := (Fl.ofBits_toBits x).symm
    _ = y := by rw [hb, Fl.ofBits_toBits]

open JuliaLean.Proofs.base.float JuliaLean.C in
private theorem division_neg_eq (T : FTy) (y : FV T) (hy : y.isfinite = true) :
    neg_IEEEFloat y = Fl.neg y := by
  unfold neg_IEEEFloat neg_float jlNegFloat unaryFloat
  rw [finishFloat_eq]
  simp only [Fl.isnan_of_finite hy, Bool.and_false, Bool.false_eq_true, ite_false]

open JuliaLean.Promotion (Fl.key) in
open JuliaLean.Proofs.base.float in
private theorem division_remainder_neg_divisor (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false) :
    rem_IEEEFloat x (neg_IEEEFloat y) = rem_IEEEFloat x y := by
  rw [division_neg_eq T y hy]
  have hy' := (EpsilonProofs.neg_finite_rat y hy).1
  obtain ⟨hm, hs⟩ := fl_neg_parts y
  have hz' : (Fl.neg y).iszero = false := by simpa only [Fl.iszero, hm] using hyz
  have hk : (Fl.neg y).key = -y.key := by
    unfold Fl.key
    rw [hm, hs]
    cases y.signbit <;> simp
  have hp := RemainderProofs.rem_IEEEFloat_tmod x y hx hy hyz
  have hp' := RemainderProofs.rem_IEEEFloat_tmod x (Fl.neg y) hx hy' hz'
  apply division_key_sign_injective
  · rw [hp.2.2, hp'.2.2, hk, Int.tmod_neg]
  · exact hp'.2.1.trans hp.2.1.symm

theorem division_down_eq_toZero_same_sign (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (hs : x.signbit = y.signbit) :
    divFloatDirected x y .Down = divFloatDirected x y .ToZero := by
  unfold divFloatDirected JuliaLean.base.div.div_AbstractFloat
  simp only [remFloatDirected, division_mod_same_sign T x y hx hy hyz hs]

open JuliaLean.Proofs.base.float in
theorem division_up_eq_toZero_opposite_sign (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (hs : x.signbit ≠ y.signbit) :
    divFloatDirected x y .Up = divFloatDirected x y .ToZero := by
  have hy' : (neg_IEEEFloat y).isfinite = true := by
    rw [division_neg_eq T y hy]
    exact (EpsilonProofs.neg_finite_rat y hy).1
  have hz' : (neg_IEEEFloat y).iszero = false := by
    simpa only [division_neg_eq T y hy, Fl.iszero, (fl_neg_parts y).1] using hyz
  have hs' : x.signbit = (neg_IEEEFloat y).signbit := by
    rw [division_neg_eq T y hy, (fl_neg_parts y).2]
    cases h₁ : x.signbit <;> cases h₂ : y.signbit <;> simp_all
  unfold divFloatDirected JuliaLean.base.div.div_AbstractFloat
  simp only [remFloatDirected, division_mod_same_sign T x (neg_IEEEFloat y) hx hy' hz' hs',
    division_remainder_neg_divisor T x y hx hy hyz]

open JuliaLean.Promotion (Fl.key Fmt.den) in
open JuliaLean.Proofs.base.float in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed signed_natAbs roundRat_subnormal_signed) in
private theorem division_round_units_exact (T : FTy) (s z : Bool) (c i : Nat)
    (hc : 0 < c) (hc' : c < 2^(T.fmt.sb+1))
    (hi : c.log2+i+1 < T.fmt.emax+T.fmt.sb) :
    let n := signed s (c*2^i)
    let r : FV T := Fl.roundRat n T.fmt.den z
    r.isfinite = true ∧ r.key = n := by
  let f := T.fmt
  let n := signed s (c*2^i)
  let j := f.bias+f.sb-1
  have hf := good_fty T
  have hb := hf.bias_pos
  have hs := hf.sb_pos
  have hE := hf.emax_succ
  have hd : T.fmt.den = 2^j := rfl
  have hn : n.natAbs = c*2^i := signed_natAbs _ _
  change c.log2+i+1 < f.emax+f.sb at hi
  change 1 ≤ f.bias at hb
  change 1 ≤ f.sb at hs
  change f.emax+1 = 2^f.eb at hE
  change (Fl.roundRat n T.fmt.den z : FV T).isfinite = true ∧
    (Fl.roundRat n T.fmt.den z : FV T).key = n
  rw [hd]
  by_cases h : f.sb ≤ c.log2+i
  · have hl : j+1 ≤ c.log2+i+f.bias := by dsimp only [j]; omega
    have hu : c.log2+i+f.bias < j+f.emax := by dsimp only [j]; omega
    have hw := Fl.roundRat_key hf n c i j z hn hc hc' hl hu
    refine ⟨hw.1, Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.two_pow_pos j))) ?_⟩
    exact hw.2
  let m := c*2^i
  have hm : 0 < m := Nat.mul_pos hc (Nat.two_pow_pos i)
  have hm' : m < 2^f.sb := by
    apply (Nat.log2_lt (Nat.ne_of_gt hm)).mp
    change (c*2^i).log2 < f.sb
    rw [Fl.log2_mul_pow c i (Nat.ne_of_gt hc)]
    omega
  have hf' : JuliaLean.Derived.Topic10.Group1.SmallExact.Good f :=
    ⟨hf.emax_eq, hf.emax_succ, hf.bias_pos, hf.sb_pos, hf.sb_le⟩
  have hh := roundRat_subnormal_signed hf' s m 0 j z hm hm' (by simp only [j, Nat.zero_add])
  simp only [Nat.pow_zero, Nat.mul_one] at hh
  change (Fl.roundRat n (2^j) z : FV T) = Fl.pack s 0 m at hh
  rw [hh]
  have hp := Fl.pack_parts (f := f) s 0 m (Nat.two_pow_pos _) hm'
  have hK := Fl.pack_key (f := f) s 0 m (Nat.two_pow_pos _) hm'
  refine ⟨?_, ?_⟩
  · have he := hf.emax_eq
    change f.emax = 2*f.bias+1 at he
    simpa only [Fl.isfinite, hp.2.1, bne_iff_ne] using (show 0 ≠ f.emax by omega)
  · simpa only [signed, n, m, ite_true, Nat.zero_sub, Nat.pow_zero, Nat.add_zero, Nat.mul_one] using hK

open JuliaLean.Promotion (Fl.key Fmt.den) in
open JuliaLean.Proofs.base.float JuliaLean.C in
private theorem division_add_key (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) :
    add_float x y = Fl.roundRat (x.key+y.key) T.fmt.den (x.signbit && y.signbit) := by
  obtain ⟨a, i, j, hr, _, _, _⟩ := Fl.toRat_cases (good_fty T) x hx
  obtain ⟨b, k, l, ht, _, _, _⟩ := Fl.toRat_cases (good_fty T) y hy
  have hX : x.toRat.2 = 2^j := congrArg Prod.snd hr
  have hY : y.toRat.2 = 2^l := congrArg Prod.snd ht
  have hkX := (Fl.toRat_key (good_fty T) x hx).2
  have hkY := (Fl.toRat_key (good_fty T) y hy).2
  simp only [add_float, jlAddFloat, floatAdd, Fl.isnan_of_finite hx, Fl.isnan_of_finite hy,
    Fl.isinf_of_finite hx, Fl.isinf_of_finite hy, Bool.false_eq_true, ite_false, finishFloat_eq]
  rw [hX, hY, ← Nat.pow_add]
  apply JuliaLean.Derived.Topic10.Group1.floatCheckFlRoundRatDyadicEq
  change (x.toRat.1*((2^l : Nat) : Int)+y.toRat.1*((2^j : Nat) : Int))*(T.fmt.den : Int) =
    (x.key+y.key)*((2^(j+l) : Nat) : Int)
  rw [hX] at hkX
  rw [hY] at hkY
  simp only [Int.add_mul, Nat.pow_add, Int.natCast_mul]
  have h₁ : x.toRat.1*((2^l : Nat) : Int)*(T.fmt.den : Int) =
      x.key*((2^j : Nat) : Int)*((2^l : Nat) : Int) := by
    rw [Int.mul_right_comm, hkX]
  have h₂ : y.toRat.1*((2^j : Nat) : Int)*(T.fmt.den : Int) =
      y.key*((2^l : Nat) : Int)*((2^j : Nat) : Int) := by
    rw [Int.mul_right_comm, hkY]
  rw [h₁, h₂]
  congr 1 <;> ac_rfl

open JuliaLean.Promotion (Fl.key) in
open JuliaLean.Proofs.base.float in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed signed_mul signed_natAbs) in
private theorem division_mod_complement_exact (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (hxy : y.magnitude ≤ x.magnitude) (hs : x.signbit ≠ y.signbit)
    (hnz : (rem_IEEEFloat x y).iszero = false) :
    let r := rem_IEEEFloat x y
    let m := mod_AbstractFloat x y
    m.isfinite = true ∧ m.signbit = y.signbit ∧ m.key = r.key+y.key := by
  let r := rem_IEEEFloat x y
  let m := mod_AbstractFloat x y
  let coefficient (v : FV T) := v.frac + if v.expField = 0 then 0 else 2^T.fmt.sb
  let b := coefficient y
  let i := y.expField-1
  let p := 2^i
  let a := (coefficient x * 2^(x.expField-1-i)) % b
  have hparts (v : FV T) : v.key.natAbs = coefficient v * 2^(v.expField-1) := by
    dsimp only [coefficient]
    rw [RemainderProofs.key_natAbs, magKey, Fl.expField_eq, Fl.frac_eq]
  have hY : y.key.natAbs = b*p := hparts y
  have hb : 0 < b := by
    have hm : 0 < y.magnitude := Nat.pos_of_ne_zero (beq_eq_false_iff_ne.mp hyz)
    have hk := magKey_strictMono T.fmt hm
    rw [magKey_zero, ← RemainderProofs.key_natAbs, hY] at hk
    exact Nat.pos_of_ne_zero (fun h => by rw [h, Nat.zero_mul] at hk; exact Nat.lt_irrefl 0 hk)
  have hb' : b < 2^(T.fmt.sb+1) := by
    have hr := Nat.mod_lt y.magnitude (Nat.two_pow_pos T.fmt.sb)
    change y.magnitude % 2^T.fmt.sb < _ at hr
    rw [← Fl.frac_eq] at hr
    dsimp only [b, coefficient]
    rw [Nat.pow_succ]
    split <;> omega
  have he : y.expField ≤ x.expField := by
    rw [Fl.expField_eq, Fl.expField_eq]
    exact Nat.div_le_div_right hxy
  have hX : x.key.natAbs = (coefficient x * 2^(x.expField-1-i))*p := by
    rw [hparts, Nat.mul_assoc, ← Nat.pow_add, show x.expField-1-i+i = x.expField-1 by
      dsimp only [i]; omega]
  obtain ⟨hr, hrs, hkey⟩ := RemainderProofs.rem_IEEEFloat_tmod x y hx hy hyz
  change r.isfinite = true at hr
  change r.signbit = x.signbit at hrs
  change r.key = x.key.tmod y.key at hkey
  have hR : r.key.natAbs = a*p := by
    rw [hkey, Int.natAbs_tmod, hX, hY, Nat.mul_mod_mul_right]
  have ha : a < b := Nat.mod_lt _ hb
  let c := b-a
  have hc : 0 < c := by dsimp only [c]; omega
  have hc' : c < 2^(T.fmt.sb+1) := by dsimp only [c]; omega
  have hlog := (Nat.log2_lt (Nat.ne_of_gt hc)).mpr hc'
  have hemax : y.expField < T.fmt.emax := by
    have ht := (Fl.bits_split y).2
    have hd : y.expField < 2^T.fmt.eb := by
      rw [Fl.expField_eq]
      apply Nat.div_lt_of_lt_mul
      simpa only [← Nat.pow_add, Nat.add_comm T.fmt.sb T.fmt.eb] using ht
    have ht := (good_fty T).emax_succ
    have hy' : y.expField ≠ T.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hy
    omega
  have hi : c.log2+i+1 < T.fmt.emax+T.fmt.sb := by
    have hem : 1 < T.fmt.emax := by cases T <;> decide
    dsimp only [i]
    omega
  have hsign : r.signbit ≠ y.signbit := hrs ▸ hs
  have hsum : r.key+y.key = signed y.signbit (c*p) := by
    have h (v : FV T) : v.key = signed v.signbit v.key.natAbs := by
      unfold Fl.key
      cases v.signbit <;> simp [signed]
    have hC : (c : Int) = (b : Int)-(a : Int) := by dsimp only [c]; omega
    have hS : signed r.signbit a + signed y.signbit b = signed y.signbit c := by
      cases h₁ : r.signbit <;> cases h₂ : y.signbit
      · exact False.elim (hsign (h₁.trans h₂.symm))
      · simp only [h₁, h₂, signed, Bool.false_eq_true, ite_false, ite_true, hC]
        omega
      · simp only [h₁, h₂, signed, Bool.false_eq_true, ite_false, ite_true, hC]
        omega
      · exact False.elim (hsign (h₁.trans h₂.symm))
    rw [h r, h y, hR, hY]
    simp only [← signed_mul, ← Int.add_mul, hS]
  have hbranch : m = add_float r y := by
    change mod_AbstractFloat x y = _
    rw [division_mod_branches T x y hx hy hyz]
    change (if r.iszero then Fl.zero y.signbit else if r.signbit != y.signbit then add_float r y else r) = _
    simp only [show r.iszero = false from hnz, Bool.false_eq_true, ite_false,
      bne_iff_ne, ite_eq_left hsign]
  have hround := division_round_units_exact T y.signbit (r.signbit && y.signbit) c i hc hc' hi
  change m.isfinite = true ∧ m.signbit = y.signbit ∧ m.key = r.key+y.key
  have hvalue : m.isfinite = true ∧ m.key = signed y.signbit (c*p) := by
    rw [hbranch, division_add_key T r y hr hy, hsum]
    exact hround
  refine ⟨hvalue.1, ?_, hvalue.2.trans hsum.symm⟩
  have hpos : 0 < c*p := Nat.mul_pos hc (Nat.two_pow_pos _)
  have hm : m.key.natAbs = c*p := by rw [hvalue.2, signed_natAbs]
  by_cases h : m.signbit = y.signbit
  · exact h
  have hn : m.key = signed m.signbit (c*p) := by
    rw [← hm]
    unfold Fl.key
    cases m.signbit <;> simp [signed]
  have he := hvalue.2.symm.trans hn
  cases h₁ : m.signbit <;> cases h₂ : y.signbit <;>
    simp only [h₁, h₂, signed, Bool.false_eq_true, ite_false, ite_true] at h he ⊢ <;> omega

open JuliaLean.Promotion (Fl.key Fmt.den Fmt.den_pos) in
open JuliaLean.Proofs.base.float in
private theorem division_quotient_key_cross (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) :
    (quotParts x y).1*y.key = (quotParts x y).2*x.key := by
  have hX := (Fl.toRat_key (good_fty T) x hx).2
  have hY := (Fl.toRat_key (good_fty T) y hy).2
  let X := (x.toRat.2 : Int)
  let Y := (y.toRat.2 : Int)
  let D := (T.fmt.den : Int)
  have hp : D ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr (Fmt.den_pos T.fmt))
  change x.toRat.1*D = x.key*X at hX
  change y.toRat.1*D = y.key*Y at hY
  have he : (x.toRat.1*Y)*y.key = (X*y.toRat.1)*x.key := by
    apply Int.eq_of_mul_eq_mul_right hp
    calc
      _ = (x.toRat.1*D)*(Y*y.key) := by ac_rfl
      _ = (x.key*X)*(y.key*Y) := by rw [hX, Int.mul_comm Y]
      _ = (y.key*Y)*(x.key*X) := by ac_rfl
      _ = (X*y.toRat.1)*x.key*D := by rw [← hY]; ac_rfl
  unfold quotParts
  dsimp only
  split
  · simp only [Prod.fst, Prod.snd, Int.neg_mul]
    exact congrArg (fun z : Int => -z) he
  · exact he

open JuliaLean.Promotion (Fl.key) in
open JuliaLean.Proofs.base.float in
private theorem division_quotient_key_abs (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false) :
    (quotParts x y).1.natAbs*y.key.natAbs = (quotParts x y).2.toNat*x.key.natAbs := by
  have hd := quotParts_den_positive T x y hx hy hyz
  have h := congrArg Int.natAbs (division_quotient_key_cross T x y hx hy)
  simpa only [Int.natAbs_mul, show (quotParts x y).2.natAbs = (quotParts x y).2.toNat by omega] using h

open JuliaLean.Promotion (Fl.key) in
open JuliaLean.Proofs.base.float in
private theorem division_key_pos (T : FTy) (y : FV T) (hyz : y.iszero = false) : 0 < y.key.natAbs := by
  rw [RemainderProofs.key_natAbs]
  have hm : 0 < y.magnitude := Nat.pos_of_ne_zero (beq_eq_false_iff_ne.mp hyz)
  simpa only [magKey_zero] using magKey_strictMono T.fmt hm

open JuliaLean.Promotion (Fl.key) in
open JuliaLean.Proofs.base.float in
private theorem division_quotient_ge_magnitude (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (hge : (quotParts x y).2.toNat ≤ (quotParts x y).1.natAbs) :
    y.magnitude ≤ x.magnitude := by
  have hd := quotParts_den_positive T x y hx hy hyz
  have hd' : 0 < (quotParts x y).2.toNat := by omega
  have h := Nat.mul_le_mul_right y.key.natAbs hge
  rw [division_quotient_key_abs T x y hx hy hyz] at h
  have he := Nat.le_of_mul_le_mul_left h hd'
  rw [RemainderProofs.key_natAbs, RemainderProofs.key_natAbs] at he
  by_cases hh : x.magnitude < y.magnitude
  · have ht := magKey_strictMono T.fmt hh
    omega
  · omega

open JuliaLean.Promotion (Fl.key) in
open JuliaLean.Proofs.base.float in
private theorem division_mod_complement_ratio (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (hs : x.signbit ≠ y.signbit)
    (hge : (quotParts x y).2.toNat ≤ (quotParts x y).1.natAbs)
    (hnz : (quotParts x y).1.natAbs % (quotParts x y).2.toNat ≠ 0) :
    let m := mod_AbstractFloat x y
    let d := (quotParts x y).2.toNat
    let a := (quotParts x y).1.natAbs % d
    m.isfinite = true ∧ m.signbit = y.signbit ∧
      (quotParts m y).1.natAbs*d = (d-a)*(quotParts m y).2.toNat := by
  let r := rem_IEEEFloat x y
  let m := mod_AbstractFloat x y
  let d := (quotParts x y).2.toNat
  let a := (quotParts x y).1.natAbs % d
  let Y := y.key.natAbs
  let R := r.key.natAbs
  have hY := division_key_pos T y hyz
  have hd := quotParts_den_positive T x y hx hy hyz
  have hd' : 0 < d := by dsimp only [d]; omega
  have hA := division_quotient_key_abs T x y hx hy hyz
  change (quotParts x y).1.natAbs*Y = d*x.key.natAbs at hA
  rw [Nat.mul_comm d] at hA
  obtain ⟨hr, hrs, hR⟩ := RemainderProofs.rem_IEEEFloat_tmod x y hx hy hyz
  change r.key = x.key.tmod y.key at hR
  have hR' : R = x.key.natAbs%Y := by rw [show R = r.key.natAbs from rfl, hR, Int.natAbs_tmod]
  have hcross : a*Y = R*d := by rw [hR']; exact residue_cross hA
  have hrz : r.iszero = false := by
    by_cases hz : r.iszero = true
    · have he : R = 0 := by
        change r.key.natAbs = 0
        rw [RemainderProofs.key_natAbs, show r.magnitude = 0 from of_decide_eq_true hz, magKey_zero]
      rw [he, Nat.zero_mul] at hcross
      exact False.elim (hnz ((Nat.mul_eq_zero.mp hcross).resolve_right (Nat.ne_of_gt hY)))
    · exact Bool.eq_false_iff.mpr hz
  obtain ⟨hm, hms, hk⟩ := division_mod_complement_exact T x y hx hy hyz
    (division_quotient_ge_magnitude T x y hx hy hyz hge) hs hrz
  change m.key = r.key+y.key at hk
  have hrlt : R < Y := hR' ▸ Nat.mod_lt _ hY
  have hrs' : r.signbit ≠ y.signbit := hrs ▸ hs
  have habs : m.key.natAbs = Y-R := by
    rw [hk]
    have h (v : FV T) : v.key = if v.signbit then -(v.key.natAbs : Int) else (v.key.natAbs : Int) := by
      unfold Fl.key
      cases v.signbit <;> simp
    rw [h r, h y]
    change ( (if r.signbit then -(R : Int) else (R : Int)) +
      (if y.signbit then -(Y : Int) else (Y : Int))).natAbs = Y-R
    cases h₁ : r.signbit <;> cases h₂ : y.signbit <;>
      simp only [h₁, h₂, Bool.false_eq_true, ite_true, ite_false] <;>
      first | exact False.elim (hrs' (h₁.trans h₂.symm)) | omega
  have hc := division_quotient_key_abs T m y hm hy hyz
  change (quotParts m y).1.natAbs*Y = (quotParts m y).2.toNat*m.key.natAbs at hc
  rw [habs] at hc
  change m.isfinite = true ∧ m.signbit = y.signbit ∧
    (quotParts m y).1.natAbs*d = (d-a)*(quotParts m y).2.toNat
  change 0 < Y at hY
  refine ⟨hm, hms, Nat.eq_of_mul_eq_mul_right hY ?_⟩
  have hsub : (Y-R)*d = (d-a)*Y := by
    rw [Nat.sub_mul, Nat.sub_mul, hcross, Nat.mul_comm Y d]
  calc
    _ = ((quotParts m y).1.natAbs*Y)*d := by ac_rfl
    _ = (quotParts m y).2.toNat*((Y-R)*d) := by rw [hc, Nat.mul_assoc]
    _ = _ := by rw [hsub]; ac_rfl

open JuliaLean.Proofs.base.float in
private theorem division_quotient_sign (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hd : 0 < (quotParts x y).2) :
    (x.signbit = y.signbit → 0 ≤ (quotParts x y).1) ∧
    (x.signbit ≠ y.signbit → (quotParts x y).1 ≤ 0) := by
  obtain ⟨a, i, j, hx', _, _, _⟩ := Fl.toRat_cases (good_fty T) x hx
  obtain ⟨b, k, l, hy', _, _, _⟩ := Fl.toRat_cases (good_fty T) y hy
  have ha := Int.natCast_nonneg (a*2^i)
  have hb := Int.natCast_nonneg (b*2^k)
  have hj := Int.natCast_pos.mpr (Nat.two_pow_pos j)
  have hl := Int.natCast_pos.mpr (Nat.two_pow_pos l)
  unfold quotParts at hd ⊢
  rw [hx', hy'] at hd ⊢
  dsimp only at hd ⊢
  cases sx : x.signbit <;> cases sy : y.signbit <;>
    simp only [sx, sy, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true,
      ne_eq, not_false_eq_true, not_true_eq_false, true_implies, false_implies, and_true,
      Int.mul_neg, Int.neg_mul, Int.neg_neg] at hd ⊢
  all_goals
    have hbn : 0 ≤ ((2^j : Nat) : Int)*((b*2^k : Nat) : Int) :=
      Int.mul_nonneg (Int.le_of_lt hj) hb
    have han : 0 ≤ ((a*2^i : Nat) : Int)*((2^l : Nat) : Int) :=
      Int.mul_nonneg ha (Int.le_of_lt hl)
    split at hd <;> split <;>
      simp only [Prod.fst, Prod.snd] at * <;>
      (try simp only [Bool.false_eq_true, Bool.true_eq_false, not_true_eq_false, not_false_eq_true,
        true_implies, false_implies, true_and, and_true]) <;> omega

theorem division_floor_same_sign (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (hr : quotInIntRange x y) (hs : x.signbit = y.signbit) :
    let r := divFloatDirected x y .Down
    r.isfinite = true ∧ r.toRat.1 = (quotParts x y).1.fdiv (quotParts x y).2 * (r.toRat.2 : Int) := by
  have hn := (division_quotient_sign T x y hx hy hr.1).1 hs
  have he' : (quotParts x y).1.fdiv (quotParts x y).2 = (quotParts x y).1.tdiv (quotParts x y).2 := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt hr.1), Int.tdiv_eq_ediv_of_nonneg hn]
  dsimp only
  rw [he', division_down_eq_toZero_same_sign T x y hx hy hyz hs]
  exact truncating_division_exact T x y hx hy hyz hr

theorem division_ceiling_opposite_sign (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (hr : quotInIntRange x y) (hs : x.signbit ≠ y.signbit) :
    let r := divFloatDirected x y .Up
    r.isfinite = true ∧ r.toRat.1 = ratCeil (quotParts x y).1 (quotParts x y).2 * (r.toRat.2 : Int) := by
  have hn := (division_quotient_sign T x y hx hy hr.1).2 hs
  have hnn : 0 ≤ -(quotParts x y).1 := by omega
  have he' : ratCeil (quotParts x y).1 (quotParts x y).2 = (quotParts x y).1.tdiv (quotParts x y).2 := by
    unfold ratCeil
    rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt hr.1), ← Int.tdiv_eq_ediv_of_nonneg hnn,
      Int.neg_tdiv, Int.neg_neg]
  dsimp only
  rw [he', division_up_eq_toZero_opposite_sign T x y hx hy hyz hs]
  exact truncating_division_exact T x y hx hy hyz hr

open JuliaLean.Proofs.base.float in
private theorem division_quotParts_neg_divisor (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false) :
    quotParts x (neg_IEEEFloat y) = (-(quotParts x y).1, (quotParts x y).2) := by
  have hd := quotParts_den_positive T x y hx hy hyz
  let n := x.toRat.1*(y.toRat.2 : Int)
  let d := (x.toRat.2 : Int)*y.toRat.1
  have hd0 : d ≠ 0 := by
    intro h
    change 0 < (if d < 0 then (-n, -d) else (n, d)).2 at hd
    simp [h] at hd
  rw [division_neg_eq T y hy]
  have hrat := (EpsilonProofs.neg_finite_rat y hy).2
  unfold quotParts
  rw [hrat]
  change (if (x.toRat.2 : Int)*(-y.toRat.1) < 0 then (-n, -((x.toRat.2 : Int)*(-y.toRat.1)))
    else (n, (x.toRat.2 : Int)*(-y.toRat.1))) =
      (-(if d < 0 then (-n, -d) else (n, d)).1, (if d < 0 then (-n, -d) else (n, d)).2)
  rw [Int.mul_neg]
  change (if -d < 0 then (-n, -(-d)) else (n, -d)) =
    (-(if d < 0 then (-n, -d) else (n, d)).1, (if d < 0 then (-n, -d) else (n, d)).2)
  by_cases h : d < 0
  · simp only [h, ite_true, ite_eq_right (show ¬ -d < 0 by omega), Int.neg_neg]
  · simp only [h, ite_false, ite_eq_left (show -d < 0 by omega), Int.neg_neg]

open JuliaLean.Proofs.base.float in
private theorem division_complement_grid_value (T : FTy) (x y w : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (hw : w = y ∨ w = neg_IEEEFloat y) (hs : x.signbit ≠ w.signbit)
    (hge : (quotParts x y).2.toNat ≤ (quotParts x y).1.natAbs)
    (hnz : (quotParts x y).1.natAbs % (quotParts x y).2.toNat ≠ 0) :
    let n := (quotParts x y).1
    let d := (quotParts x y).2.toNat
    let v := div_IEEEFloat (mod_AbstractFloat x w) y
    ∃ A b k : Nat, 0 < b ∧ b < 2^(T.fmt.sb+1) ∧ n.natAbs*b = A*d ∧
      0 < A%b ∧ 0 < k ∧ k ≤ T.fmt.sb+1 ∧
      let R := 2^(T.fmt.sb+k)
      let c := Fl.roundQuotient ((b-A%b)*R) b
      v.isfinite = true ∧
        v.toRat.1*(R : Int) = (if n < 0 then (c : Int) else -(c : Int))*(v.toRat.2 : Int) := by
  let n := (quotParts x y).1
  let d := (quotParts x y).2.toNat
  let m := mod_AbstractFloat x w
  let f := quotParts m y
  have hd := quotParts_den_positive T x y hx hy hyz
  have hd0 : 0 < d := by dsimp only [d]; omega
  have hyp : w.isfinite = true ∧ w.iszero = false := by
    rcases hw with h | h
    · simpa only [h] using And.intro hy hyz
    · rw [h, division_neg_eq T y hy]
      exact ⟨(EpsilonProofs.neg_finite_rat y hy).1, by simpa only [Fl.iszero, (fl_neg_parts y).1] using hyz⟩
  have hfabs (u : FV T) (hu : u.isfinite = true) :
      (quotParts u w).1.natAbs = (quotParts u y).1.natAbs ∧
        (quotParts u w).2 = (quotParts u y).2 := by
    rcases hw with h | h
    · simp only [h, and_self]
    · rw [h, division_quotParts_neg_divisor T u y hu hy hyz]
      exact ⟨Int.natAbs_neg _, rfl⟩
  have hxa := hfabs x hx
  obtain ⟨hm, hms, hc⟩ := division_mod_complement_ratio T x w hx hyp.1 hyp.2 hs
    (by simpa only [hxa.1, hxa.2] using hge) (by simpa only [hxa.1, hxa.2] using hnz)
  change m.isfinite = true at hm
  change m.signbit = w.signbit at hms
  have hma := hfabs m hm
  change (quotParts m w).1.natAbs*(quotParts x w).2.toNat =
    ((quotParts x w).2.toNat-(quotParts x w).1.natAbs%(quotParts x w).2.toNat)*
      (quotParts m w).2.toNat at hc
  rw [hxa.1, hxa.2, hma.1, hma.2] at hc
  change f.1.natAbs*d = (d-n.natAbs%d)*f.2.toNat at hc
  obtain ⟨a, b, s, _, hb, hb', hA⟩ := quotient_significands T x y hx hy hyz hd hge
  let A := a*2^s
  change n.natAbs*b = A*d at hA
  have hmod := residue_cross hA
  have hA0 : 0 < A%b := by
    by_cases h : A%b = 0
    · rw [h, Nat.zero_mul] at hmod
      exact False.elim (hnz ((Nat.mul_eq_zero.mp hmod).resolve_right (Nat.ne_of_gt hb)))
    · omega
  have hfrac : f.1.natAbs*b = (b-A%b)*f.2.toNat := by
    apply Nat.eq_of_mul_eq_mul_right hd0
    calc
      _ = (f.1.natAbs*d)*b := by ac_rfl
      _ = ((d-n.natAbs%d)*b)*f.2.toNat := by rw [hc]; ac_rfl
      _ = _ := by rw [Nat.sub_mul, hmod, Nat.mul_comm d b, ← Nat.sub_mul]; ac_rfl
  have hdf := quotParts_den_positive T m y hm hy hyz
  have hdf' : 0 < f.2.toNat := by change 0 < f.2 at hdf; omega
  have hfrac0 : 0 < b-A%b := by have := Nat.mod_lt A hb; omega
  have hfn : f.1 ≠ 0 := by
    intro hh
    have hh' := Nat.mul_pos hfrac0 hdf'
    rw [hh, Int.natAbs_zero, Nat.zero_mul] at hfrac
    omega
  have hsgn : f.1 < 0 ↔ ¬ n < 0 := by
    have hN := division_quotient_sign T x y hx hy hd
    have hF := division_quotient_sign T m y hm hy hdf
    change (x.signbit = y.signbit → 0 ≤ n) ∧ (x.signbit ≠ y.signbit → n ≤ 0) at hN
    change (m.signbit = y.signbit → 0 ≤ f.1) ∧ (m.signbit ≠ y.signbit → f.1 ≤ 0) at hF
    have hn : n ≠ 0 := by omega
    have hs' : w.signbit = !x.signbit := by
      cases h₁ : w.signbit <;> cases h₂ : x.signbit <;> simp_all
    by_cases he : x.signbit = y.signbit
    · have hN' := hN.1 he
      have hne : m.signbit ≠ y.signbit := by rw [hms, hs', he]; cases y.signbit <;> decide
      have hF' := hF.2 hne
      omega
    · have hN' := hN.2 he
      have he' : m.signbit = y.signbit := by
        rw [hms, hs']
        cases h₁ : x.signbit <;> cases h₂ : y.signbit <;> simp_all
      have hF' := hF.1 he'
      omega
  have hv := divide_rounds_quotParts T m y hm hy hyz
  obtain ⟨k, hk, hk', hcF, hcV⟩ := roundRat_residue_grid T f.1 f.2.toNat b (b-A%b)
    (m.signbit != y.signbit) hdf' hb hb' hfrac0 (by omega) hfrac
  change div_IEEEFloat m y = Fl.roundRat f.1 f.2.toNat (m.signbit != y.signbit) at hv
  rw [← hv] at hcF hcV
  refine ⟨A, b, k, hb, hb', hA, hA0, hk, hk', hcF, ?_⟩
  change (div_IEEEFloat m y).toRat.1*(2^(T.fmt.sb+k) : Nat) =
    (if n < 0 then (Fl.roundQuotient ((b-A%b)*2^(T.fmt.sb+k)) b : Int)
      else -(Fl.roundQuotient ((b-A%b)*2^(T.fmt.sb+k)) b : Int))*((div_IEEEFloat m y).toRat.2 : Int)
  by_cases hn : n < 0 <;> simpa only [hsgn, hn, not_true_eq_false, not_false_eq_true, ite_false, ite_true] using hcV

open JuliaLean.Proofs.base.float in
private theorem division_complement_sub_cross (T : FTy) (u v : FV T)
    (s : Bool) (q c P R : Nat)
    (hu : u.toRat.1*(P : Int) = (if s then -(q : Int) else (q : Int))*(u.toRat.2 : Int))
    (hv : v.toRat.1*(R : Int) = (if s then (c : Int) else -(c : Int))*(v.toRat.2 : Int)) :
    let N := u.toRat.1*(v.toRat.2 : Int)-v.toRat.1*(u.toRat.2 : Int)
    let E := u.toRat.2*v.toRat.2
    let W := q*R+c*P
    N*((P*R : Nat) : Int) = (if s then -(W : Int) else (W : Int))*(E : Int) := by
  let U := u.toRat.2
  let D := v.toRat.2
  let N := u.toRat.1*(D : Int)-v.toRat.1*(U : Int)
  let W := q*R+c*P
  change u.toRat.1*(P : Int) = (if s then -(q : Int) else (q : Int))*(U : Int) at hu
  change v.toRat.1*(R : Int) = (if s then (c : Int) else -(c : Int))*(D : Int) at hv
  have hq : (q : Int)*U*(D*R) = (q : Int)*R*(U*D) := by ac_rfl
  have hc : (c : Int)*D*(U*P) = (c : Int)*P*(U*D) := by ac_rfl
  change N*((P*R : Nat) : Int) = (if s then -(W : Int) else (W : Int))*((U*D : Nat) : Int)
  calc
    _ = (u.toRat.1*(P : Int))*(D*R : Nat) - (v.toRat.1*(R : Int))*(U*P : Nat) := by
      simp only [N, Int.sub_mul, Int.natCast_mul]
      congr 1 <;> ac_rfl
    _ = _ := by
      rw [hu, hv]
      cases s <;> simp only [W, Bool.false_eq_true, ite_false, ite_true, Int.natCast_add,
        Int.natCast_mul, Int.add_mul, Int.neg_mul, Int.sub_eq_add_neg, Int.neg_neg, hq, hc]
      omega

open JuliaLean.Proofs.base.float in
private theorem division_finish_complement_quarter (T : FTy) (u v : FV T)
    (hu : u.isfinite = true) (hv : v.isfinite = true) (s : Bool) (z W K : Nat)
    (hK : 0 < K) (hz : 1 ≤ z) (hz' : z < 2^(T.fmt.sb+1))
    (hL : 4*(z*K) ≤ 4*W+K) (hH : 4*W ≤ 4*(z*K)+K)
    (he : let N := u.toRat.1*(v.toRat.2 : Int)-v.toRat.1*(u.toRat.2 : Int)
      N*(K : Int) = (if s then -(W : Int) else (W : Int)) *((u.toRat.2*v.toRat.2 : Nat) : Int)) :
    let r := round_Nearest_llvm (sub_IEEEFloat u v)
    r.isfinite = true ∧ r.toRat.1 = (if s then -(z : Int) else (z : Int))*(r.toRat.2 : Int) := by
  let N := u.toRat.1*(v.toRat.2 : Int)-v.toRat.1*(u.toRat.2 : Int)
  let E := u.toRat.2*v.toRat.2
  have hE : 0 < E := Nat.mul_pos (Fl.toRat_key (good_fty T) u hu).1 (Fl.toRat_key (good_fty T) v hv).1
  change N*(K : Int) = (if s then -(W : Int) else (W : Int))*(E : Int) at he
  have hW : 0 < W := by
    have h := Nat.mul_le_mul_right K hz
    rw [Nat.one_mul] at h
    omega
  have hsign : (N < 0) ↔ s = true := by
    have hp := Int.natCast_pos.mpr hK
    have hEp := Int.natCast_pos.mpr hE
    have h' := (Int.mul_lt_mul_right (a := (K : Int)) (b := N) (c := 0) hp).symm
    rw [he, Int.zero_mul] at h'
    have hw := Int.natCast_pos.mpr hW
    cases s
    · have ht := Int.mul_pos hw hEp
      simp only [Bool.false_eq_true, ite_false, iff_false] at h' ⊢
      omega
    · have ht := Int.mul_neg_of_neg_of_pos (show -(W : Int) < 0 by omega) hEp
      simpa only [ite_true, iff_true] using h'.mpr (by simpa only [ite_true] using ht)
  have hcross : N.natAbs*K = W*E := by
    have h := congrArg Int.natAbs he
    cases s <;> simpa only [Bool.false_eq_true, ite_true, ite_false, Int.natAbs_mul,
      Int.natAbs_natCast, Int.natAbs_neg] using h
  have hZ : 4*(z*E)*K = (4*(z*K))*E := by ac_rfl
  have hlo : 4*(z*E) ≤ 4*N.natAbs+E := by
    apply Nat.le_of_mul_le_mul_right _ hK
    rw [Nat.add_mul, Nat.mul_assoc 4 N.natAbs K, hcross, hZ, Nat.mul_comm E K]
    simpa only [Nat.add_mul, Nat.mul_assoc] using Nat.mul_le_mul_right E hL
  have hhi : 4*N.natAbs ≤ 4*(z*E)+E := by
    apply Nat.le_of_mul_le_mul_right _ hK
    rw [Nat.add_mul, Nat.mul_assoc 4 N.natAbs K, hcross, hZ, Nat.mul_comm E K]
    simpa only [Nat.add_mul, Nat.mul_assoc] using Nat.mul_le_mul_right E hH
  have hcap : N.natAbs < E*2^(T.fmt.sb+1) := by
    have h := Nat.mul_le_mul_right E (show z+1 ≤ 2^(T.fmt.sb+1) by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (T.fmt.sb+1)) E] at h
    omega
  have hres := division_round_quarter_center T N E (u.signbit && !v.signbit)
    hE hcap z hz (Nat.le_of_lt hz') hlo hhi
  have hsub := EpsilonProofs.sub_finite_rational u v hu hv
  change sub_IEEEFloat u v = Fl.roundRat N E (u.signbit && !v.signbit) at hsub
  dsimp only at hres
  rw [← hsub] at hres
  simpa only [hsign] using hres

open JuliaLean.Proofs.base.float in
private theorem division_complement_normal (T : FTy) (x y w : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (hw : w = y ∨ w = neg_IEEEFloat y) (hs : x.signbit ≠ w.signbit)
    (e : Nat) (he : e < T.fmt.sb)
    (hl : (quotParts x y).2.toNat*2^e ≤ (quotParts x y).1.natAbs)
    (hh : (quotParts x y).1.natAbs < (quotParts x y).2.toNat*2^(e+1))
    (hnz : (quotParts x y).1.natAbs % (quotParts x y).2.toNat ≠ 0) :
    let z := (quotParts x y).1.natAbs/(quotParts x y).2.toNat+1
    let r := round_Nearest_llvm (sub_IEEEFloat (div_IEEEFloat x y) (div_IEEEFloat (mod_AbstractFloat x w) y))
    r.isfinite = true ∧ r.toRat.1 = (if (quotParts x y).1 < 0 then -(z : Int) else (z : Int))*(r.toRat.2 : Int) := by
  let n := (quotParts x y).1
  let d := (quotParts x y).2.toNat
  let z := n.natAbs/d
  let P := 2^(T.fmt.sb-e)
  let u := div_IEEEFloat x y
  let v := div_IEEEFloat (mod_AbstractFloat x w) y
  have hd := quotParts_den_positive T x y hx hy hyz
  have hd0 : 0 < d := by dsimp only [d]; omega
  have hge : d ≤ n.natAbs :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos e)) hl
  have hz : z < 2^T.fmt.sb := by
    apply (Nat.div_lt_iff_lt_mul hd0).mpr
    rw [Nat.mul_comm (2^T.fmt.sb) d]
    exact Nat.lt_of_lt_of_le hh (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨A, b, k, hb, hb', hA, ha, hk, _, hv, hV⟩ :=
    division_complement_grid_value T x y w hx hy hyz hw hs hge hnz
  let a := A%b
  let R := 2^(T.fmt.sb+k)
  let q := Fl.roundQuotient ((z*b+a)*P) b
  let c := Fl.roundQuotient ((b-a)*R) b
  let K := P*R
  let W := q*R+c*P
  have hmod : a < b := Nat.mod_lt A hb
  change n.natAbs*b = A*d at hA
  have hAd : A/b = z := by
    change A/b = n.natAbs/d
    rw [← Nat.mul_div_mul_right A b hd0, ← Nat.mul_div_mul_right n.natAbs d hb,
      ← hA, Nat.mul_comm b d]
  have hrep : A = z*b+a := by
    have h := Nat.div_add_mod' A b
    rw [hAd] at h
    exact h.symm
  have hq : Fl.roundQuotient (n.natAbs*P) d = q := by
    have h : (n.natAbs*P)*b = ((z*b+a)*P)*d := calc
      _ = (n.natAbs*b)*P := by ac_rfl
      _ = _ := by rw [hA, hrep]; ac_rfl
    exact Nat.le_antisymm (roundQuotient_mono_cross hd0 hb (Nat.le_of_eq h))
      (roundQuotient_mono_cross hb hd0 (Nat.le_of_eq h.symm))
  obtain ⟨hu, hU⟩ := division_normal_grid_value T x y hx hy hyz hd e (by omega) hl hh
  change u.toRat.1*(P : Int) =
    (if n < 0 then -(Fl.roundQuotient (n.natAbs*P) d : Int)
      else (Fl.roundQuotient (n.natAbs*P) d : Int))*(u.toRat.2 : Int) at hU
  rw [hq] at hU
  change v.toRat.1*(R : Int) = (if n < 0 then (c : Int) else -(c : Int))*(v.toRat.2 : Int) at hV
  have hNp : 0 < P := Nat.two_pow_pos _
  have hRp : 0 < R := Nat.two_pow_pos _
  have hsb : 1 ≤ T.fmt.sb := by cases T <;> decide
  have hR : 4 ≤ R := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 2 ≤ T.fmt.sb+k by omega)
  have hW : -(K : Int) ≤ 4*((W : Int)-((z : Int)+1)*K) ∧ 4*((W : Int)-((z : Int)+1)*K) ≤ (K : Int) := by
    simp only [W, Int.natCast_add, Int.natCast_mul]
    by_cases hfine : e+2 ≤ T.fmt.sb
    · have hP : 4 ≤ P :=
        Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 2 ≤ T.fmt.sb-e by omega)
      have hPe : P%2 = 0 := by
        dsimp only [P]
        rw [show T.fmt.sb-e = (T.fmt.sb-e-1).succ by omega, Nat.pow_succ, Nat.mul_mod_left]
      exact quotient_complement_fine z a b P R hb hmod hP hPe hR
    have he' : e+1 = T.fmt.sb := by omega
    have hP : P = 2 := by rw [show P = 2^(T.fmt.sb-e) from rfl, show T.fmt.sb-e = 1 by omega]
    have hzlo : 2^e ≤ z := (Nat.le_div_iff_mul_le hd0).mpr (by simpa only [Nat.mul_comm] using hl)
    have hz4 : 2^(T.fmt.sb+1) ≤ 4*z := by
      rw [← he', show e+1+1 = e+2 by omega, Nat.pow_add]
      simpa only [Nat.mul_comm] using Nat.mul_le_mul_left 4 hzlo
    have ht (t : Nat) (ht : t%2 = 1) : 4*a ≠ t*b := by
      intro h
      apply quotient_excludes_dyadic_midpoint T x y hx hy hyz hd hge (4*z+t) 2 (by omega) (by omega)
      change n.natAbs*4 = (4*z+t)*d
      apply Nat.eq_of_mul_eq_mul_right hb
      calc
        _ = (n.natAbs*b)*4 := by ac_rfl
        _ = (4*z+t)*d*b := by
          rw [hA, hrep, Nat.add_mul, Nat.add_mul]
          have hx' : a*d*4 = t*d*b := by rw [show a*d*4 = (4*a)*d by ac_rfl, h]; ac_rfl
          rw [hx']
          simp only [Nat.add_mul]
          congr 1 <;> ac_rfl
    have hcanc := quotient_complement_half z a b (T.fmt.sb+k) hb hmod (by omega)
      (by simpa only [Nat.one_mul] using ht 1 (by decide)) (ht 3 (by decide))
    have hq2 : q = Fl.roundQuotient (2*(z*b+a)) b := by simp only [q, hP, Nat.mul_comm (z*b+a) 2]
    change -(R : Int) ≤ (2*(Fl.roundQuotient (2*(z*b+a)) b : Int)-4*((z : Int)+1))*R+4*c ∧
      (2*(Fl.roundQuotient (2*(z*b+a)) b : Int)-4*((z : Int)+1))*R+4*c ≤ (R : Int) at hcanc
    rw [← hq2] at hcanc
    have hK' : (K : Int) = 2*(R : Int) := by simp only [K, hP, Int.natCast_mul]; rfl
    rw [hP, hK']
    simp only [show ((2 : Nat) : Int) = 2 from rfl, Int.sub_mul, Int.mul_assoc] at hcanc ⊢
    rw [← Int.mul_assoc ((z : Int)+1), Int.mul_comm ((z : Int)+1) 2, Int.mul_assoc]
    rw [Int.mul_comm (c : Int) 2]
    omega
  have hL : 4*((z+1)*K) ≤ 4*W+K := by
    exact_mod_cast (show 4*(((z : Int)+1)*K) ≤ 4*(W : Int)+K by omega)
  have hH : 4*W ≤ 4*((z+1)*K)+K := by
    exact_mod_cast (show 4*(W : Int) ≤ 4*(((z : Int)+1)*K)+K by omega)
  have hzcap : z+1 < 2^(T.fmt.sb+1) := by
    rw [Nat.pow_succ]
    have h := Nat.two_pow_pos T.fmt.sb
    omega
  have hc := division_complement_sub_cross T u v (decide (n < 0)) q c P R
    (by simpa only [decide_eq_true_eq] using hU) (by simpa only [decide_eq_true_eq] using hV)
  have hf := division_finish_complement_quarter T u v hu hv (decide (n < 0)) (z+1) W K
    (Nat.mul_pos hNp hRp) (Nat.succ_pos z) hzcap hL hH hc
  simpa only [decide_eq_true_eq] using hf

open JuliaLean.Proofs.base.float in
private theorem division_round_unit_center (T : FTy) (n : Int) (d : Nat) (s : Bool) (z : Nat)
    (hd : 0 < d) (hz : 2^T.fmt.sb < z) (hz' : z ≤ 2^(T.fmt.sb+1))
    (hl : 2*(z*d) < 2*n.natAbs+d) (hh : 2*n.natAbs < 2*(z*d)+d) :
    let r := round_Nearest_llvm (Fl.roundRat n d s : FV T)
    r.isfinite = true ∧ r.toRat.1 = (if n < 0 then -(z : Int) else (z : Int))*(r.toRat.2 : Int) := by
  let M := 2^T.fmt.sb
  let B := 2^(T.fmt.sb+1)
  let x : FV T := Fl.roundRat n d s
  have hM : 0 < M := Nat.two_pow_pos _
  have hB : B = 2*M := by simp only [B, M, Nat.pow_succ, Nat.mul_comm]
  have hL : d*M ≤ n.natAbs := by
    have h := Nat.mul_le_mul_right d (show M+1 ≤ z by exact hz)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm M d] at h
    omega
  have hp : x = Fl.packRounded (decide (n < 0)) z 0 := by
    by_cases hb : n.natAbs < d*B
    · have hq := roundQuotient_of_strict_center hd hl hh
      have h := (roundRat_normal_grid T n d s hd T.fmt.sb (Nat.le_refl _) hL hb).1
      simpa only [Nat.sub_self, Nat.pow_zero, Nat.mul_one, Int.natCast_zero, Int.neg_zero, hq] using h
    have hzB : z = B := by
      by_cases h : z < B
      · have h' := Nat.mul_le_mul_right d (show z+1 ≤ B by omega)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm B d] at h'
        omega
      · exact Nat.le_antisymm hz' (by omega)
    have hBD : 0 < d*B := Nat.mul_pos hd (Nat.two_pow_pos _)
    have hH : n.natAbs < d*2^(T.fmt.sb+1+1) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      change n.natAbs < d*B*2
      have h0 := Nat.mul_le_mul_left d (show 1 ≤ B by omega)
      rw [Nat.mul_one] at h0
      rw [hzB, Nat.mul_comm B d] at hh
      omega
    have he := floorLog2Rat_of_binade hd (Nat.le_of_not_gt hb) hH
    have hn : n ≠ 0 := by omega
    have hq : Fl.roundQuotient n.natAbs (d*2) = M := by
      apply roundQuotient_of_strict_center (Nat.mul_pos hd (by decide))
      all_goals
        rw [show M*(d*2) = B*d by rw [hB]; ac_rfl]
        rw [hzB] at hl hh
        omega
    have hmeta : T.fmt.sb+1 < T.fmt.emax-T.fmt.bias ∧ 0 < T.fmt.bias := by cases T <;> decide
    have hX : x = Fl.packRounded (decide (n < 0)) M 1 := by
      change (Fl.roundRat n d s : FV T) = _
      unfold Fl.roundRat
      have hhi : ¬ ((T.fmt.sb+1 : Nat) : Int) ≥ (T.fmt.emax : Int)-T.fmt.bias := by omega
      have hlo : ¬ ((T.fmt.sb+1 : Nat) : Int) < -((T.fmt.bias : Int)+T.fmt.sb)-1 := by omega
      simp only [beq_iff_eq, Nat.ne_of_gt hd, hn, he, hhi, hlo, ite_false]
      rw [show ((T.fmt.sb+1 : Nat) : Int)-T.fmt.sb = 1 by omega,
        Int.max_eq_left (show 1-(T.fmt.bias : Int)-T.fmt.sb ≤ 1 by omega)]
      simp only [show (0 : Int) ≤ 1 by decide, ite_true, Prod.fst, Prod.snd, Int.toNat_one, Nat.pow_one, hq]
    have hN : ((1 : Int)+T.fmt.bias+T.fmt.sb) < T.fmt.emax := by omega
    have hML : M < 2^(T.fmt.sb+1) := by rw [← show B = 2^(T.fmt.sb+1) from rfl, hB]; omega
    rw [hX, Fl.packRounded_normal _ M 1 (Nat.le_refl _) hML hN, hzB]
    have hc := packRounded_carry_pack (f := T.fmt) (decide (n < 0)) 0 (by omega)
    simp only [Int.natCast_zero, Nat.zero_add] at hc
    rw [show B = 2^(T.fmt.sb+1) from rfl, hc]
    simp only [M, Nat.sub_self, show (1+(T.fmt.bias : Int)+T.fmt.sb).toNat =
      T.fmt.bias+T.fmt.sb+1 by omega]
  have hb : 0 < T.fmt.bias := by cases T <;> decide
  have hx := pack_normal_grid_value T (decide (n < 0)) z 0 (by omega) ⟨Nat.le_of_lt hz, hz'⟩
  simp only [Nat.pow_zero, Int.natCast_one, Int.mul_one, Int.natCast_zero, Int.neg_zero, decide_eq_true_eq] at hx
  rw [← hp] at hx
  let Z := if n < 0 then -(z : Int) else (z : Int)
  change (round_Nearest_llvm x).isfinite = true ∧ (round_Nearest_llvm x).toRat.1 = Z*_
  apply division_final_round T x Z hx.1
  · dsimp only [Z]
    split <;> simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hz'
  all_goals rw [show x.toRat.1 = Z*(x.toRat.2 : Int) from hx.2, Int.sub_self, Int.mul_zero]
  all_goals exact Int.natCast_pos.mpr (Fl.toRat_key (good_fty T) x hx.1).1

open JuliaLean.Proofs.base.float in
private theorem division_complement_top (T : FTy) (x y w : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (hw : w = y ∨ w = neg_IEEEFloat y) (hs : x.signbit ≠ w.signbit)
    (hr : quotInIntRange x y)
    (hl : 2^T.fmt.sb ≤ (quotParts x y).1.natAbs/(quotParts x y).2.toNat)
    (hnz : (quotParts x y).1.natAbs % (quotParts x y).2.toNat ≠ 0) :
    let z := (quotParts x y).1.natAbs/(quotParts x y).2.toNat+1
    let r := round_Nearest_llvm (sub_IEEEFloat (div_IEEEFloat x y) (div_IEEEFloat (mod_AbstractFloat x w) y))
    r.isfinite = true ∧ r.toRat.1 = (if (quotParts x y).1 < 0 then -(z : Int) else (z : Int))*(r.toRat.2 : Int) := by
  let n := (quotParts x y).1
  let d := (quotParts x y).2.toNat
  let z := n.natAbs/d
  let u := div_IEEEFloat x y
  let v := div_IEEEFloat (mod_AbstractFloat x w) y
  have hd : 0 < (quotParts x y).2 := hr.1
  have hd' : 0 < d := by dsimp only [d]; omega
  have hdc : (d : Int) = (quotParts x y).2 := by dsimp only [d]; omega
  have hge : d ≤ n.natAbs := by
    have h := (Nat.le_div_iff_mul_le hd').mp (show 1 ≤ z from Nat.le_trans (Nat.two_pow_pos _) hl)
    rwa [Nat.one_mul] at h
  have hz : z < 2^(T.fmt.sb+1) := by
    apply (Nat.div_lt_iff_lt_mul hd').mpr
    apply Int.ofNat_lt.mp
    simpa only [Int.natCast_mul, Int.natCast_pow, hdc, show ((2 : Nat) : Int) = 2 from rfl] using hr.2
  obtain ⟨A, b, k, hb, hb', hA, ha, hk, _, hv, hV⟩ :=
    division_complement_grid_value T x y w hx hy hyz hw hs hge hnz
  let a := A%b
  let R := 2^(T.fmt.sb+k)
  let q := Fl.roundQuotient (z*b+a) b
  let c := Fl.roundQuotient ((b-a)*R) b
  let W := q*R+c
  change n.natAbs*b = A*d at hA
  have hAd : A/b = z := by
    change A/b = n.natAbs/d
    rw [← Nat.mul_div_mul_right A b hd', ← Nat.mul_div_mul_right n.natAbs d hb,
      ← hA, Nat.mul_comm b d]
  have hrep : A = z*b+a := by
    have h := Nat.div_add_mod' A b
    rw [hAd] at h
    exact h.symm
  have ht : 2*a ≠ b := by
    intro h
    apply quotient_excludes_dyadic_midpoint T x y hx hy hyz hd hge (2*z+1) 1
      (by rw [Nat.pow_succ]; have h := hl; change 2^T.fmt.sb ≤ z at h; omega) (by omega)
    change n.natAbs*2 = (2*z+1)*d
    apply Nat.eq_of_mul_eq_mul_right hb
    calc
      _ = (n.natAbs*b)*2 := by ac_rfl
      _ = (2*z+1)*d*b := by
        rw [hA, hrep]
        have h' : a*d*2 = d*b := by rw [show a*d*2 = (2*a)*d by ac_rfl, h, Nat.mul_comm]
        simp only [Nat.add_mul, Nat.one_mul, h']
        congr 1 <;> ac_rfl
  have hq : Fl.roundQuotient n.natAbs d = q := by
    change Fl.roundQuotient n.natAbs d = Fl.roundQuotient (z*b+a) b
    rw [← hrep]
    exact Nat.le_antisymm (roundQuotient_mono_cross hd' hb (Nat.le_of_eq hA))
      (roundQuotient_mono_cross hb hd' (Nat.le_of_eq hA.symm))
  obtain ⟨hu, hU⟩ := division_top_integer T x y hx hy hyz hr hl
  change u.toRat.1 = (if n < 0 then -(Fl.roundQuotient n.natAbs d : Int)
    else (Fl.roundQuotient n.natAbs d : Int))*(u.toRat.2 : Int) at hU
  rw [hq] at hU
  change v.toRat.1*(R : Int) = (if n < 0 then (c : Int) else -(c : Int))*(v.toRat.2 : Int) at hV
  have hR : 0 < R := Nat.two_pow_pos _
  have hR' : b < R := Nat.lt_of_lt_of_le hb' (Nat.pow_le_pow_right (by decide) (by omega))
  have hW := quotient_complement_unit_bound z a b (T.fmt.sb+k) hb ha (Nat.mod_lt A hb)
    hR' (by omega) ht
  change 2*((z+1)*R) < 2*W+R ∧ 2*W < 2*((z+1)*R)+R at hW
  let E := u.toRat.2*v.toRat.2
  let N := u.toRat.1*(v.toRat.2 : Int)-v.toRat.1*(u.toRat.2 : Int)
  have hE : 0 < E := Nat.mul_pos (Fl.toRat_key (good_fty T) u hu).1 (Fl.toRat_key (good_fty T) v hv).1
  have hc := division_complement_sub_cross T u v (decide (n < 0)) q c 1 R
    (by simpa only [Int.natCast_one, Int.mul_one, decide_eq_true_eq] using hU)
    (by simpa only [decide_eq_true_eq] using hV)
  have hval : N*(R : Int) = (if n < 0 then -(W : Int) else (W : Int))*(E : Int) := by
    simpa only [Nat.one_mul, Nat.mul_one, decide_eq_true_eq] using hc
  have hWp : 0 < W := by
    have hh := Nat.mul_le_mul_right R (show 1 ≤ z+1 from Nat.succ_pos z)
    rw [Nat.one_mul] at hh
    omega
  have hsgn : N < 0 ↔ n < 0 := by
    have hh := (Int.mul_lt_mul_right (b := N) (c := 0) (Int.natCast_pos.mpr hR)).symm
    rw [hval, Int.zero_mul] at hh
    have hWp' := Int.natCast_pos.mpr hWp
    have hEp := Int.natCast_pos.mpr hE
    by_cases hn : n < 0
    · have ht' := Int.mul_neg_of_neg_of_pos (show -(W : Int) < 0 by omega) hEp
      simpa only [hn, iff_true] using hh.mpr (by simpa only [hn, ite_true] using ht')
    · have ht' := Int.mul_pos hWp' hEp
      simp only [hn, ite_false, iff_false] at hh ⊢
      omega
  have hcross : N.natAbs*R = W*E := by
    have h := congrArg Int.natAbs hval
    by_cases hn : n < 0 <;> simpa only [hn, ite_true, ite_false, Int.natAbs_mul,
      Int.natAbs_natCast, Int.natAbs_neg] using h
  have hZ : 2*((z+1)*E)*R = (2*((z+1)*R))*E := by ac_rfl
  have hlo : 2*((z+1)*E) < 2*N.natAbs+E := by
    apply (Nat.mul_lt_mul_right hR).mp
    rw [Nat.add_mul (2*N.natAbs) E R, Nat.mul_assoc 2 N.natAbs R, hcross, hZ, Nat.mul_comm E R]
    simpa only [Nat.add_mul, Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right hW.1 hE
  have hhi : 2*N.natAbs < 2*((z+1)*E)+E := by
    apply (Nat.mul_lt_mul_right hR).mp
    rw [Nat.add_mul (2*((z+1)*E)) E R, Nat.mul_assoc 2 N.natAbs R, hcross, hZ, Nat.mul_comm E R]
    simpa only [Nat.add_mul, Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right hW.2 hE
  have hres := division_round_unit_center T N E (u.signbit && !v.signbit) (z+1) hE
    (Nat.lt_succ_of_le hl) (Nat.succ_le_of_lt hz) hlo hhi
  have hsub := EpsilonProofs.sub_finite_rational u v hu hv
  change sub_IEEEFloat u v = Fl.roundRat N E (u.signbit && !v.signbit) at hsub
  dsimp only at hres
  rw [← hsub] at hres
  simpa only [hsgn] using hres

open JuliaLean.Promotion (Fl.key) in
open JuliaLean.Proofs.base.float in
private theorem division_mod_integral_zero (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (z : Int) (h : (quotParts x y).1 = z*(quotParts x y).2) :
    mod_AbstractFloat x y = Fl.zero y.signbit := by
  let r := rem_IEEEFloat x y
  have hd := quotParts_den_positive T x y hx hy hyz
  have hc := division_quotient_key_cross T x y hx hy
  rw [h] at hc
  have hk : x.key = z*y.key := by
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hd)
    rw [← hc]
    ac_rfl
  have hr := RemainderProofs.rem_IEEEFloat_tmod x y hx hy hyz
  have h0 : r.key = 0 := by
    change (rem_IEEEFloat x y).key = 0
    rw [hr.2.2, hk, Int.mul_comm z]
    simp
  have hzero : r.iszero = true := by
    have ha := congrArg Int.natAbs h0
    rw [RemainderProofs.key_natAbs, Int.natAbs_zero] at ha
    rcases magKey_cases T.fmt r.magnitude with h | h
    · exact beq_iff_eq.mpr h.1
    · omega
  rw [division_mod_branches T x y hx hy hyz]
  exact ite_eq_left hzero

private theorem division_float_zero_value (T : FTy) (x : FV T)
    (hx : x.isfinite = true) (h : x.toRat.1 = 0) :
    let r := round_Nearest_llvm x
    r.isfinite = true ∧ r.toRat.1 = 0 := by
  have hr := division_final_round T x 0 hx (Nat.zero_le _)
    (by simp only [Int.zero_mul, Int.zero_sub, h, Int.neg_zero]; exact
      Int.natCast_pos.mpr (Fl.toRat_key (JuliaLean.Proofs.base.float.good_fty T) x hx).1)
    (by simp only [Int.zero_mul, Int.sub_zero, h]; exact
      Int.natCast_pos.mpr (Fl.toRat_key (JuliaLean.Proofs.base.float.good_fty T) x hx).1)
  simpa only [Int.zero_mul] using hr

open JuliaLean.Proofs.base.float in
private theorem division_from_zero_remainder (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (s : Bool) (z : Int) (hcap : z.natAbs < 2^(T.fmt.sb+1))
    (he : (quotParts x y).1 = z*(quotParts x y).2) :
    let r := round_Nearest_llvm
      (sub_IEEEFloat (div_IEEEFloat x y) (div_IEEEFloat (Fl.zero s) y))
    r.isfinite = true ∧ r.toRat.1 = z*(r.toRat.2 : Int) := by
  have hs : (Fl.zero s : FV T).isfinite = true := by cases T <;> cases s <;> decide
  have hs0 : (Fl.zero s : FV T).toRat.1 = 0 := by cases T <;> cases s <;> decide
  let u := div_IEEEFloat x y
  let v := div_IEEEFloat (Fl.zero s) y
  have hd := quotParts_den_positive T x y hx hy hyz
  have hd' : 0 < (quotParts x y).2.toNat := by omega
  have hdc : ((quotParts x y).2.toNat : Int) = (quotParts x y).2 := by omega
  have hdf := quotParts_den_positive T (Fl.zero s) y hs hy hyz
  have hdf' : (quotParts (Fl.zero s) y).2.toNat ≠ 0 := by omega
  have h0 : (quotParts (Fl.zero s) y).1 = 0 := by
    simp only [quotParts, hs0, Int.zero_mul, Int.neg_zero]
    split <;> rfl
  have hv' : v = Fl.zero ((Fl.zero s : FV T).signbit != y.signbit) := by
    change div_IEEEFloat (Fl.zero s) y = _
    rw [divide_rounds_quotParts T _ y hs hy hyz, h0]
    simp only [Fl.roundRat, beq_iff_eq, hdf', ite_false, ite_true]
  have hv : v.isfinite = true := by
    rw [hv']
    generalize ((Fl.zero s : FV T).signbit != y.signbit) = b
    cases T <;> cases b <;> decide
  have hv0 : v.toRat.1 = 0 := by
    rw [hv']
    generalize ((Fl.zero s : FV T).signbit != y.signbit) = b
    cases T <;> cases b <;> decide
  have hu' := divide_rounds_quotParts T x y hx hy hyz
  by_cases hz : z = 0
  · have hN : (quotParts x y).1 = 0 := by rw [he, hz, Int.zero_mul]
    rw [hN] at hu'
    let b := x.signbit != y.signbit
    have hu0 : u = Fl.zero b := by
      change u = Fl.roundRat 0 (quotParts x y).2.toNat b at hu'
      simpa only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hd', ite_false, ite_true] using hu'
    have hu : u.isfinite = true := by
      rw [hu0]
      generalize b = s'
      cases T <;> cases s' <;> decide
    have hU : u.toRat.1 = 0 := by
      rw [hu0]
      generalize b = s'
      cases T <;> cases s' <;> decide
    let p := sub_IEEEFloat u v
    have hp : p = Fl.zero (u.signbit && !v.signbit) := by
      rw [show p = sub_IEEEFloat u v from rfl, EpsilonProofs.sub_finite_rational u v hu hv,
        hU, hv0]
      simp only [Int.zero_mul, Int.sub_zero]
      have hD := Nat.mul_pos (Fl.toRat_key (good_fty T) u hu).1 (Fl.toRat_key (good_fty T) v hv).1
      simp only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hD, ite_false, ite_true]
    have hf (sg : Bool) : (Fl.zero sg : FV T).isfinite = true := by cases T <;> cases sg <;> decide
    have hn (sg : Bool) : (Fl.zero sg : FV T).toRat.1 = 0 := by cases T <;> cases sg <;> decide
    have h := division_float_zero_value T p (hp ▸ hf _) (hp ▸ hn _)
    simpa only [hz, Int.zero_mul] using h
  rw [he, ← hdc] at hu'
  change u = Fl.roundRat (z*((quotParts x y).2.toNat : Int)) (quotParts x y).2.toNat
    (x.signbit != y.signbit) at hu'
  have hu := roundRat_exact_integer T z (quotParts x y).2.toNat (x.signbit != y.signbit) hd' hz hcap
  dsimp only at hu
  rw [← hu'] at hu
  exact division_sub_zero_integral T u v hu.1 hv z hz hcap hu.2 hv0

open JuliaLean.Promotion (Fl.key) in
open JuliaLean.Proofs.base.float in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed signed_mul) in
private theorem division_pack_key_grid (T : FTy) (s : Bool) (q i : Nat)
    (hq : q ≤ 2^(T.fmt.sb+1)) (hn : 2^T.fmt.sb ≤ q ∨ i = 0)
    (hi : i+1 < T.fmt.emax) (hc : q = 2^(T.fmt.sb+1) → i+2 < T.fmt.emax) :
    let f := T.fmt
    let j := f.bias+f.sb-1
    let r : FV T := Fl.packRounded s q ((i : Int)-j)
    r.isfinite = true ∧ r.key = signed s (q*2^i) := by
  let f := T.fmt
  let j := f.bias+f.sb-1
  let k := (i : Int)-j
  let r : FV T := Fl.packRounded s q k
  let M := 2^f.sb
  have hf := good_fty T
  have hb : 1 ≤ f.bias := hf.bias_pos
  have hm : 0 < M := Nat.two_pow_pos _
  have he : k+(f.bias : Int)+f.sb = (i+1 : Nat) := by dsimp only [k, j]; omega
  have hemax : f.emax+1 = 2^f.eb := hf.emax_succ
  change i+1 < f.emax at hi
  change 2^f.sb ≤ q ∨ i = 0 at hn
  change r.isfinite = true ∧ r.key = signed s (q*2^i)
  by_cases h0 : q = 0
  · subst q
    change (Fl.packRounded s 0 k : FV T).isfinite = true ∧
      (Fl.packRounded s 0 k : FV T).key = signed s (0*2^i)
    simpa only [Fl.packRounded, beq_self_eq_true, ite_true, Nat.zero_mul, signed,
      Int.natCast_zero, Int.neg_zero, ite_self] using Fl.zero_spec hf s
  have hpacked : ∃ e m : Nat, r = Fl.pack s e m ∧ e < f.emax ∧ m < M ∧
      (m+(if e = 0 then 0 else M))*2^(e-1) = q*2^i := by
    by_cases hqlo : M ≤ q
    · by_cases hqhi : q < 2^(f.sb+1)
      · refine ⟨i+1, q-M, ?_, hi, ?_, ?_⟩
        · change (Fl.packRounded s q k : Fl f) = _
          rw [Fl.packRounded_normal s q k hqlo hqhi (by rw [he]; omega), he, Int.toNat_natCast]
        · rw [Nat.pow_succ] at hqhi
          change q < M*2 at hqhi
          omega
        · simp only [Nat.add_one_ne_zero, ite_false, Nat.sub_add_cancel hqlo, Nat.add_sub_cancel]
      have hqeq : q = 2^(f.sb+1) := by change q ≤ 2^(f.sb+1) at hq; omega
      have hdiv : q/2 = M := by rw [hqeq, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
      have hiex : i+2 < f.emax := hc hqeq
      refine ⟨i+2, 0, ?_, hiex, hm, ?_⟩
      · have he' : k+1+(f.bias : Int)+f.sb = (i+2 : Nat) := by omega
        change (Fl.packRounded s q k : Fl f) = Fl.pack s (i+2) 0
        unfold Fl.packRounded
        simp only [beq_iff_eq, h0, ite_false, show 2^(f.sb+1) ≤ q by omega, ite_true,
          hdiv, he', Int.toNat_natCast, show ¬ ((i+2 : Nat) : Int) ≥ f.emax by omega,
          M, Nat.lt_irrefl, Nat.sub_self, Nat.add_zero, Fl.pack]
      · rw [hqeq, Nat.pow_succ]
        change (0+(if i+2 = 0 then 0 else M))*2^(i+2-1) = M*2*2^i
        simp only [show i+2 ≠ 0 by omega, ite_false, Nat.zero_add, show i+2-1 = i+1 by omega, Nat.pow_succ]
        ac_rfl
    have hq' : q < M := by omega
    have hk := hn.resolve_left hqlo
    refine ⟨0, q, ?_, by omega, hq', ?_⟩
    · change (Fl.packRounded s q k : Fl f) = Fl.pack s 0 q
      have hqhi : ¬2^(f.sb+1) ≤ q := by rw [Nat.pow_succ]; change ¬M*2 ≤ q; omega
      have h1 : k+(f.bias : Int)+f.sb = 1 := by rw [he, hk]; rfl
      unfold Fl.packRounded
      have hlow : q < 2^f.sb := hq'
      simp only [beq_iff_eq, h0, hqhi, ite_false, h1, show ¬ (1 : Int) ≥ f.emax by omega,
        hlow, ite_true, Fl.pack, Nat.zero_mul, Nat.zero_add]
    · simp only [hk, ite_true, Nat.add_zero, Nat.zero_sub, Nat.pow_zero, Nat.mul_one]
  obtain ⟨e, m, hr, he', hm', hv⟩ := hpacked
  rw [hr]
  have hparts := Fl.pack_parts (f := f) s e m (by omega) hm'
  have hkey := Fl.pack_key (f := f) s e m (by omega) hm'
  refine ⟨?_, ?_⟩
  · simpa only [Fl.isfinite, hparts.2.1, bne_iff_ne] using (Nat.ne_of_lt he')
  · change (Fl.pack s e m : Fl f).key = signed s ((m+(if e = 0 then 0 else M))*2^(e-1)) at hkey
    rw [hv] at hkey
    exact hkey

open JuliaLean.Proofs.base.float in
private theorem division_floor_log_shift (a d j : Nat) (ha : a ≠ 0) :
    Fl.floorLog2Rat (a*2^j) d = Fl.floorLog2Rat a d+(j : Int) := by
  let e := (a.log2 : Int)-d.log2
  unfold Fl.floorLog2Rat
  rw [Fl.log2_mul_pow a j ha, show (((a.log2+j : Nat) : Int)-d.log2) = e+j by dsimp only [e]; omega]
  change (if (if 0 ≤ e+(j : Int) then a*2^j < d*2^(e+(j : Int)).toNat
    else a*2^j*2^(-(e+(j : Int))).toNat < d) then e+j-1 else e+j) =
    (if (if 0 ≤ e then a < d*2^e.toNat else a*2^(-e).toNat < d)
      then e-1 else e)+(j : Int)
  have he :
    (if 0 ≤ e+(j : Int) then a*2^j < d*2^(e+(j : Int)).toNat
      else a*2^j*2^(-(e+(j : Int))).toNat < d) ↔
    (if 0 ≤ e then a < d*2^e.toNat else a*2^(-e).toNat < d) := by
    by_cases h : 0 ≤ e
    · simp only [h, show 0 ≤ e+(j : Int) by omega, ite_true]
      rw [show (e+(j : Int)).toNat = e.toNat+j by omega, Nat.pow_add, ← Nat.mul_assoc,
        Nat.mul_lt_mul_right (Nat.two_pow_pos j)]
    · simp only [h, ite_false]
      by_cases hh : 0 ≤ e+(j : Int)
      · rw [ite_eq_left hh]
        have hj : j = (-e).toNat+(e+(j : Int)).toNat := by omega
        have hx : a*2^j = (a*2^(-e).toNat)*2^(e+(j : Int)).toNat := by
          rw [Nat.mul_assoc, ← Nat.pow_add, ← hj]
        rw [hx, Nat.mul_lt_mul_right (Nat.two_pow_pos _)]
      · rw [ite_eq_right hh, Nat.mul_assoc, ← Nat.pow_add, show j+(-(e+(j : Int))).toNat = (-e).toNat by omega]
  simp only [he]
  split <;> omega

private theorem division_ratio_binade (a d : Nat) (ha : 0 < a) (hd : 0 < d) :
    (∃ e : Nat, Fl.floorLog2Rat a d = (e : Int) ∧ d*2^e ≤ a ∧ a < d*2^(e+1)) ∨
      (∃ k : Nat, 0 < k ∧ Fl.floorLog2Rat a d = -(k : Int) ∧ d ≤ a*2^k ∧ a*2^k < 2*d) := by
  by_cases h : d ≤ a
  · left
    let e := (a/d).log2
    have ht : 0 < a/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa only [Nat.one_mul] using h)
    have hl := (Nat.le_div_iff_mul_le hd).mp (Nat.log2_self_le (Nat.ne_of_gt ht))
    have hh := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_log2_self (n := a/d))
    have hlo : d*2^e ≤ a := by simpa only [Nat.mul_comm] using hl
    have hhi : a < d*2^(e+1) := by simpa only [Nat.mul_comm] using hh
    exact ⟨e, floorLog2Rat_of_binade hd hlo hhi, hlo, hhi⟩
  right
  have hh : d ≤ a*2^(d.log2+1) := by
    have h' := Nat.mul_le_mul_right (2^(d.log2+1)) ha
    rw [Nat.one_mul] at h'
    exact Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) h'
  obtain ⟨k, hk, _, hl, hh⟩ := choose_fractional_binade hh (by omega : a < d)
  exact ⟨k, hk, floorLog2Rat_of_negative_binade hk hd hl hh, hl, hh⟩

open JuliaLean.Promotion (Fl.key Fmt.den) in
open JuliaLean.Proofs.base.float in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed) in
private theorem division_round_on_key_grid (T : FTy) (n : Int) (d : Nat) (s : Bool) (b h : Nat)
    (hd : 0 < d) (hb : b < 2^(T.fmt.sb+1)) (hh : h+1 < T.fmt.emax)
    (hcap : n.natAbs*T.fmt.den ≤ (b*2^h)*d) :
    let r := (Fl.roundRat n d s : FV T)
    ∃ i : Nat, i ≤ h ∧ r.isfinite = true ∧
      r.key = signed (decide (n < 0)) (Fl.roundQuotient (n.natAbs*T.fmt.den) (d*2^i)*2^i) ∧
      r.key.natAbs ≤ b*2^h := by
  let f := T.fmt
  let j := f.bias+f.sb-1
  let a := n.natAbs*f.den
  let E := Fl.floorLog2Rat a d
  let i := (E-(f.sb : Int)).toNat
  let q := Fl.roundQuotient a (d*2^i)
  let r : FV T := Fl.roundRat n d s
  let Y := b*2^h
  have hf := good_fty T
  have hbias : 1 ≤ f.bias := hf.bias_pos
  have hsb : 1 ≤ f.sb := hf.sb_pos
  have hD : f.den = 2^j := rfl
  have hdp : 0 < f.den := by rw [hD]; exact Nat.two_pow_pos _
  change n.natAbs*f.den ≤ Y*d at hcap
  change b < 2^(f.sb+1) at hb
  change h+1 < f.emax at hh
  by_cases hn : n = 0
  · subst n
    have h := Fl.zero_spec hf s
    refine ⟨0, Nat.zero_le _, ?_, ?_, ?_⟩
    · simpa only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hd, ite_false, ite_true] using h.1
    · simpa [Fl.roundRat, Fl.roundQuotient, Nat.ne_of_gt hd, signed] using h.2
    · simpa only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hd, ite_true, ite_false, h.2,
        Int.natAbs_zero] using (Nat.zero_le Y)
  have ha : 0 < a := Nat.mul_pos (Int.natAbs_pos.mpr hn) hdp
  have hA : a < d*2^(f.sb+h+1) := by
    apply Nat.lt_of_le_of_lt hcap
    calc
      Y*d < (2^(f.sb+1)*2^h)*d := Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)) hd
      _ = _ := by rw [← Nat.pow_add, show f.sb+1+h = f.sb+h+1 by omega]; ac_rfl
  have hE : E ≤ (f.sb+h : Nat) ∧ a < d*2^(f.sb+1+i) ∧
      (i = 0 ∨ d*2^(f.sb+i) ≤ a) ∧ (E < -2 → 2*a ≤ d) := by
    rcases division_ratio_binade a d ha hd with ⟨e, hE, hlo, hhi⟩ | ⟨k, hk, hE, hlo, hhi⟩
    · change E = (e : Int) at hE
      have hhiE : e ≤ f.sb+h := by
        by_cases hle : e ≤ f.sb+h
        · exact hle
        · have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show f.sb+h+1 ≤ e by omega)
          have hB := Nat.mul_le_mul_left d hp
          omega
      have hI : i = e-f.sb := by dsimp only [i]; omega
      refine ⟨by omega, ?_, ?_, by omega⟩
      · exact Nat.lt_of_lt_of_le hhi (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
      · by_cases h0 : i = 0
        · exact Or.inl h0
        · exact Or.inr (by rwa [show f.sb+i = e by omega])
    · change E = -(k : Int) at hE
      have hI : i = 0 := by dsimp only [i]; omega
      have hsmall : a < d := by
        have hh := Nat.mul_le_mul_left a
          (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ k by omega))
        rw [Nat.pow_one, Nat.mul_comm a 2] at hh
        omega
      refine ⟨by omega, Nat.lt_of_lt_of_le hsmall
        (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)), Or.inl hI, ?_⟩
      intro he
      have hh := Nat.mul_le_mul_left a
        (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 2 ≤ k by omega))
      change a*4 ≤ a*2^k at hh
      rw [Nat.mul_comm a 4] at hh
      omega
  have hi : i ≤ h := by dsimp only [i]; omega
  have hG : 0 < 2^i := Nat.two_pow_pos _
  have hDG : 0 < d*2^i := Nat.mul_pos hd hG
  have hupper : a < (d*2^i)*2^(f.sb+1) := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm i]
    exact hE.2.1
  have hQ : q ≤ 2^(f.sb+1) := by
    have h' := (Nat.div_lt_iff_lt_mul hDG).mpr (by simpa only [Nat.mul_comm] using hupper)
    have hq := (roundQuotient_floor_bounds a (d*2^i)).2.1
    change a/(d*2^i) < 2^(f.sb+1) at h'
    change q ≤ a/(d*2^i)+1 at hq
    omega
  have hnorm : 2^f.sb ≤ q ∨ i = 0 := by
    rcases hE.2.2.1 with h0 | hbound
    · exact Or.inr h0
    · left
      have h' : (2^f.sb)*(d*2^i) ≤ a := by
        rw [Nat.pow_add] at hbound
        rwa [← Nat.mul_assoc, Nat.mul_comm (2^f.sb) d, Nat.mul_assoc]
      exact Nat.le_trans ((Nat.le_div_iff_mul_le hDG).mpr h')
        (roundQuotient_floor_bounds a (d*2^i)).1
  let B := b*2^(h-i)
  have hY : Y = B*2^i := by dsimp only [Y, B]; rw [Nat.mul_assoc, ← Nat.pow_add, show h-i+i = h by omega]
  have hqy : q ≤ B := by
    have he : a ≤ B*(d*2^i) := by
      rw [hY] at hcap
      exact Nat.le_trans hcap (Nat.le_of_eq (by ac_rfl))
    have h := roundQuotient_mono_same_denominator (d := d*2^i) he
    rw [Fl.roundQuotient_exact _ _ hDG] at h
    exact h
  have hcarry : q = 2^(f.sb+1) → i+2 < f.emax := by
    intro hqeq
    have hlt : i < h := by
      by_cases h' : i = h
      · have hh' : B = b := by simp only [B, h', Nat.sub_self, Nat.pow_zero, Nat.mul_one]
        omega
      · omega
    omega
  have hlog : E = Fl.floorLog2Rat n.natAbs d+(j : Int) := by
    dsimp only [E, a]
    rw [hD, division_floor_log_shift _ _ _ (by omega)]
  have hov : ¬ Fl.floorLog2Rat n.natAbs d ≥ (f.emax : Int)-f.bias := by omega
  have hpack := division_pack_key_grid T (decide (n < 0)) q i hQ hnorm
    (show i+1 < f.emax by omega) hcarry
  have hpack' : r = Fl.packRounded (decide (n < 0)) q ((i : Int)-j) := by
    change (Fl.roundRat n d s : FV T) = _
    have hmax : max (Fl.floorLog2Rat n.natAbs d-(f.sb : Int)) (1-(f.bias : Int)-f.sb) =
        (i : Int)-j := by
      dsimp only [i]
      omega
    have hund : (Fl.floorLog2Rat n.natAbs d < -((f.bias : Int)+f.sb)-1) ↔ E < -2 := by omega
    change ¬ Fl.floorLog2Rat n.natAbs d ≥ (T.fmt.emax : Int)-T.fmt.bias at hov
    change max (Fl.floorLog2Rat n.natAbs d-(T.fmt.sb : Int)) (1-(T.fmt.bias : Int)-T.fmt.sb) =
      (i : Int)-j at hmax
    change (Fl.floorLog2Rat n.natAbs d < -((T.fmt.bias : Int)+T.fmt.sb)-1) ↔ E < -2 at hund
    unfold Fl.roundRat
    simp only [beq_iff_eq, Nat.ne_of_gt hd, hn, ite_false, hov, hmax, hund]
    by_cases hE' : E < -2
    · have hi' : i = 0 := by dsimp only [i]; omega
      have hq0 : q = 0 := by
        dsimp only [q]
        rw [hi', Nat.pow_zero, Nat.mul_one]
        exact roundQuotient_of_even_center hd (by decide) (by simp) (by simpa using hE.2.2.2 hE')
      simp only [hE', ite_true, hq0, Fl.packRounded, beq_self_eq_true]
    simp only [hE', ite_false]
    by_cases hJ : j ≤ i
    · have hK : 0 ≤ (i : Int)-j := by omega
      have hN : ((i : Int)-j).toNat = i-j := by omega
      simp only [hK, ite_true, Prod.fst, Prod.snd, hN, q, a, hD]
      have hpow : d*2^(i-j)*2^j = d*2^i := by rw [Nat.mul_assoc, ← Nat.pow_add, show i-j+j = i by omega]
      rw [← hpow, roundQuotient_scale _ _ _ (Nat.two_pow_pos j)]
    · have hK : ¬ 0 ≤ (i : Int)-j := by omega
      have hN : (-((i : Int)-j)).toNat = j-i := by omega
      simp only [hK, ite_false, Prod.fst, Prod.snd, hN, q, a, hD]
      have hpow : n.natAbs*2^(j-i)*2^i = n.natAbs*2^j := by
        rw [Nat.mul_assoc, ← Nat.pow_add, show j-i+i = j by omega]
      rw [← hpow, roundQuotient_scale _ _ _ (Nat.two_pow_pos i)]
  change (Fl.packRounded (decide (n < 0)) q ((i : Int)-j) : FV T).isfinite = true ∧
    (Fl.packRounded (decide (n < 0)) q ((i : Int)-j) : FV T).key = signed (decide (n < 0)) (q*2^i) at hpack
  rw [← hpack'] at hpack
  refine ⟨i, hi, hpack.1, hpack.2, ?_⟩
  change r.key.natAbs ≤ Y
  rw [hpack.2, JuliaLean.Derived.Topic10.Group1.SmallExact.signed_natAbs, hY]
  exact Nat.mul_le_mul_right _ hqy

open JuliaLean.Promotion (Fl.key Fmt.den Fmt.den_pos) in
open JuliaLean.Proofs.base.float in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed signed_natAbs) in
private theorem division_round_key_close (T : FTy) (n : Int) (d : Nat) (s : Bool) (b h : Nat)
    (hd : 0 < d) (hb : b < 2^(T.fmt.sb+1)) (hh : h+1 < T.fmt.emax)
    (hcap : n.natAbs*T.fmt.den ≤ (b*2^h)*d)
    (hprec : 8 ≤ b ∨ (d = T.fmt.den ∧ h = 0)) :
    let r := (Fl.roundRat n d s : FV T)
    let Y := b*2^h
    let A := n.natAbs*T.fmt.den
    let U := r.key.natAbs
    r.isfinite = true ∧ r.key = signed (decide (n < 0)) U ∧ U ≤ Y ∧
      16*A ≤ 16*(U*d)+Y*d ∧ 16*(U*d) ≤ 16*A+Y*d := by
  let r : FV T := Fl.roundRat n d s
  let Y := b*2^h
  let A := n.natAbs*T.fmt.den
  let U := r.key.natAbs
  obtain ⟨i, hi, hf, hkey, hbnd⟩ := division_round_on_key_grid T n d s b h hd hb hh hcap
  let P := 2^i
  let q := Fl.roundQuotient A (d*P)
  change r.key = signed (decide (n < 0)) (q*P) at hkey
  have hU : U = q*P := by
    change r.key.natAbs = q*P
    rw [hkey, signed_natAbs]
  change r.isfinite = true ∧ r.key = signed (decide (n < 0)) U ∧ U ≤ Y ∧ _
  refine ⟨hf, by rw [hU]; exact hkey, hbnd, ?_⟩
  change 16*A ≤ 16*(U*d)+Y*d ∧ 16*(U*d) ≤ 16*A+Y*d
  rcases hprec with h8 | ⟨hd', hh'⟩
  · have hPg : 8*P ≤ Y := by
      exact Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) hi))
        (Nat.mul_le_mul_right _ h8)
    have hk := Nat.mul_le_mul_right d hPg
    rw [Nat.mul_assoc, Nat.mul_comm P d] at hk
    have h := quotient_half_error A (d*P) (Nat.mul_pos hd (Nat.two_pow_pos i))
    change 2*A ≤ (2*q+1)*(d*P) ∧ 2*q*(d*P) ≤ 2*A+d*P at h
    have hq : q*(d*P) = U*d := by rw [hU]; ac_rfl
    simp only [Nat.add_mul, Nat.mul_assoc 2, Nat.one_mul, hq] at h
    omega
  have hi0 : i = 0 := by omega
  have hP : P = 1 := by simp only [P, hi0, Nat.pow_zero]
  have hq : q = n.natAbs := by
    change Fl.roundQuotient (n.natAbs*T.fmt.den) (d*P) = n.natAbs
    rw [hP, Nat.mul_one, hd', Fl.roundQuotient_exact _ _ (Fmt.den_pos T.fmt)]
  have hEq : A = U*d := by simp only [A, hU, hq, hP, Nat.mul_one, hd']
  omega

open JuliaLean.Promotion (Fl.key Fmt.den Fmt.den_pos) in
open JuliaLean.Proofs.base.float in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed) in
private theorem division_small_ratio_key (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (hxy : x.key.natAbs ≤ y.key.natAbs) :
    let u := div_IEEEFloat x y
    let U := u.key.natAbs
    let X := x.key.natAbs
    let Y := y.key.natAbs
    let D := T.fmt.den
    u.isfinite = true ∧ u.key = signed (x.signbit != y.signbit) U ∧
      16*(X*D) ≤ 16*(U*Y)+Y*D ∧ 16*(U*Y) ≤ 16*(X*D)+Y*D := by
  let u := div_IEEEFloat x y
  let U := u.key.natAbs
  let X := x.key.natAbs
  let Y := y.key.natAbs
  let D := T.fmt.den
  let n := (quotParts x y).1
  let d := (quotParts x y).2.toNat
  have hd := quotParts_den_positive T x y hx hy hyz
  have hd' : 0 < d := by dsimp only [d]; omega
  have hY : 0 < Y := division_key_pos T y hyz
  have hcross : n.natAbs*Y = d*X := division_quotient_key_abs T x y hx hy hyz
  have hnd : n.natAbs ≤ d := by
    apply Nat.le_of_mul_le_mul_right _ hY
    rw [hcross]
    exact Nat.mul_le_mul_left _ hxy
  have hb : (2^T.fmt.sb : Nat) < 2^(T.fmt.sb+1) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have hB : T.fmt.bias-1+1 < T.fmt.emax := by cases T <;> decide
  have h8 : 8 ≤ (2^T.fmt.sb : Nat) := by cases T <;> decide
  have hD : D = 2^T.fmt.sb*2^(T.fmt.bias-1) := by
    have h := (good_fty T).bias_pos
    change 2^(T.fmt.bias+T.fmt.sb-1) = _
    rw [← Nat.pow_add]
    congr 1
    omega
  have hcap : n.natAbs*D ≤ (2^T.fmt.sb*2^(T.fmt.bias-1))*d := by
    rw [← hD, Nat.mul_comm D d]
    exact Nat.mul_le_mul_right _ hnd
  obtain ⟨hf, hk, _, hL, hH⟩ := division_round_key_close T n d (x.signbit != y.signbit)
    (2^T.fmt.sb) (T.fmt.bias-1) hd' hb hB hcap (Or.inl h8)
  have hsrc : u = Fl.roundRat n d (x.signbit != y.signbit) := divide_rounds_quotParts T x y hx hy hyz
  rw [← hsrc] at hf hk hL hH
  rw [← hD] at hL hH
  change u.key = signed (decide (n < 0)) U at hk
  change 16*(n.natAbs*D) ≤ 16*(U*d)+D*d at hL
  change 16*(U*d) ≤ 16*(n.natAbs*D)+D*d at hH
  refine ⟨hf, ?_, ?_, ?_⟩
  · have hs := division_quotient_sign T x y hx hy hd
    by_cases he : x.signbit = y.signbit
    · have hn := hs.1 he
      change 0 ≤ n at hn
      simp only [he, bne_self_eq_false, decide_eq_false (show ¬n < 0 by omega)] at hk ⊢
      exact hk
    · have hn := hs.2 he
      change n ≤ 0 at hn
      have hne : (x.signbit != y.signbit) = true := bne_iff_ne.mpr he
      by_cases hn0 : n = 0
      · have hzero : u.key = 0 := by
          rw [hsrc, hn0]
          simpa only [Fl.roundRat, beq_iff_eq, Nat.ne_of_gt hd', ite_false, ite_true] using
            (Fl.zero_spec (good_fty T) (x.signbit != y.signbit)).2
        change u.key = signed (x.signbit != y.signbit) u.key.natAbs
        rw [hzero]
        simp [signed]
      · simpa only [hne, decide_eq_true (show n < 0 by omega)] using hk
  · apply Nat.le_of_mul_le_mul_right _ hd'
    have hp := Nat.mul_le_mul_right Y hL
    have hX : 16*(n.natAbs*D)*Y = 16*(X*D)*d := by
      calc
        _ = 16*((n.natAbs*Y)*D) := by ac_rfl
        _ = _ := by rw [hcross]; ac_rfl
    rw [Nat.add_mul, hX] at hp
    have h₁ : 16*(U*d)*Y = 16*(U*Y)*d := by ac_rfl
    have h₂ : D*d*Y = (Y*D)*d := by ac_rfl
    rw [h₁, h₂] at hp
    simpa only [Nat.add_mul] using hp
  · apply Nat.le_of_mul_le_mul_right _ hd'
    have hp := Nat.mul_le_mul_right Y hH
    have hX : 16*(n.natAbs*D)*Y = 16*(X*D)*d := by
      calc
        _ = 16*((n.natAbs*Y)*D) := by ac_rfl
        _ = _ := by rw [hcross]; ac_rfl
    rw [Nat.add_mul, hX] at hp
    have h₁ : 16*(U*d)*Y = 16*(U*Y)*d := by ac_rfl
    have h₂ : D*d*Y = (Y*D)*d := by ac_rfl
    rw [h₁, h₂] at hp
    simpa only [Nat.add_mul] using hp

open JuliaLean.Promotion (Fl.key Fmt.den Fmt.den_pos) in
open JuliaLean.Proofs.base.float in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed signed_natAbs signed_negative) in
private theorem division_small_modulus_key (T : FTy) (x y : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (hxz : x.iszero = false) (hs : x.signbit ≠ y.signbit) (hxy : x.key.natAbs < y.key.natAbs) :
    let r := mod_AbstractFloat x y
    let Y := y.key.natAbs
    let C := Y-x.key.natAbs
    let V := r.key.natAbs
    r.isfinite = true ∧ r.key = signed y.signbit V ∧ V ≤ Y ∧
      16*C ≤ 16*V+Y ∧ 16*V ≤ 16*C+Y := by
  let r := mod_AbstractFloat x y
  let Y := y.key.natAbs
  let X := x.key.natAbs
  let C := Y-X
  let V := r.key.natAbs
  let D := T.fmt.den
  let b := y.frac+if y.expField = 0 then 0 else 2^T.fmt.sb
  let h := y.expField-1
  have hmag : x.magnitude < y.magnitude := by
    rw [RemainderProofs.key_natAbs, RemainderProofs.key_natAbs] at hxy
    by_cases ht : x.magnitude < y.magnitude
    · exact ht
    · have hm := magKey_mono T.fmt (show y.magnitude ≤ x.magnitude by omega)
      omega
  have hrem : rem_IEEEFloat x y = x :=
    ((rem_IEEEFloat_small_and_diag x y).1 hx hy ((iszero_float_eq x).trans hxz)
      ((iszero_float_eq y).trans hyz)).1 hmag
  have hbranch : r = add_float x y := by
    change mod_AbstractFloat x y = _
    rw [division_mod_branches T x y hx hy hyz, hrem]
    simp only [hxz, Bool.false_eq_true, ite_false, bne_iff_ne, ite_eq_left hs]
  have hsum : x.key+y.key = signed y.signbit C := by
    have hv (t : FV T) : t.key = signed t.signbit t.key.natAbs := by
      unfold Fl.key
      cases t.signbit <;> simp [signed]
    rw [hv x, hv y]
    change signed x.signbit X+signed y.signbit Y = signed y.signbit C
    have hC : (C : Int) = (Y : Int)-(X : Int) := by dsimp only [C]; omega
    cases h₁ : x.signbit <;> cases h₂ : y.signbit <;>
      simp only [h₁, h₂, signed, Bool.false_eq_true, ite_true, ite_false, hC] <;>
      first | exact False.elim (hs (h₁.trans h₂.symm)) | omega
  have hY : Y = b*2^h := by
    change y.key.natAbs = (y.frac+if y.expField = 0 then 0 else 2^T.fmt.sb)*2^(y.expField-1)
    rw [RemainderProofs.key_natAbs, magKey, Fl.expField_eq, Fl.frac_eq]
  have hb : b < 2^(T.fmt.sb+1) := by
    have h' := Nat.mod_lt y.magnitude (Nat.two_pow_pos T.fmt.sb)
    rw [← Fl.frac_eq] at h'
    dsimp only [b]
    rw [Nat.pow_succ]
    split <;> omega
  have hh : h+1 < T.fmt.emax := by
    have ht := (Fl.bits_split y).2
    have hbits : y.expField < 2^T.fmt.eb := by
      rw [Fl.expField_eq]
      apply Nat.div_lt_of_lt_mul
      simpa only [← Nat.pow_add, Nat.add_comm T.fmt.sb T.fmt.eb] using ht
    have hmeta := (good_fty T).emax_succ
    have hy' : y.expField ≠ T.fmt.emax := by simpa only [Fl.isfinite, bne_iff_ne] using hy
    have hem : 1 < T.fmt.emax := by cases T <;> decide
    dsimp only [h]
    omega
  have hC : 0 < C := by dsimp only [C]; omega
  have hcap : (signed y.signbit C).natAbs*D ≤ (b*2^h)*D := by
    rw [signed_natAbs, ← hY]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hprec : 8 ≤ b ∨ (D = T.fmt.den ∧ h = 0) := by
    by_cases he : y.expField = 0
    · exact Or.inr ⟨rfl, by simp only [h, he, Nat.zero_sub]⟩
    · left
      have h8 : 8 ≤ (2^T.fmt.sb : Nat) := by cases T <;> decide
      simpa only [b, he, ite_false] using (Nat.le_trans h8 (Nat.le_add_left _ y.frac))
  have hsrc : r = Fl.roundRat (signed y.signbit C) D (x.signbit && y.signbit) := by
    rw [hbranch, division_add_key T x y hx hy, hsum]
  obtain ⟨hf, hk, hV, hL, hH⟩ := division_round_key_close T _ D (x.signbit && y.signbit) b h
    (Fmt.den_pos T.fmt) hb hh hcap hprec
  rw [← hsrc] at hf hk hV hL hH
  rw [signed_negative _ _ hC] at hk
  rw [← hY] at hV hL hH
  rw [signed_natAbs] at hL hH
  refine ⟨hf, hk, hV, ?_, ?_⟩
  · exact Nat.le_of_mul_le_mul_right
      (by simpa only [Nat.add_mul, Nat.mul_assoc] using hL : (16*C)*D ≤ (16*V+Y)*D)
      (Fmt.den_pos T.fmt)
  · exact Nat.le_of_mul_le_mul_right
      (by simpa only [Nat.add_mul, Nat.mul_assoc] using hH : (16*V)*D ≤ (16*C+Y)*D)
      (Fmt.den_pos T.fmt)

open JuliaLean.Promotion (Fl.key Fmt.den Fmt.den_pos) in
open JuliaLean.Proofs.base.float in
open JuliaLean.Derived.Topic10.Group1.SmallExact (signed signed_negative) in
private theorem division_complement_small (T : FTy) (x y w : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (hw : w = y ∨ w = neg_IEEEFloat y) (hs : x.signbit ≠ w.signbit)
    (hn : (quotParts x y).1 ≠ 0)
    (hsmall : (quotParts x y).1.natAbs < (quotParts x y).2.toNat) :
    let r := round_Nearest_llvm (sub_IEEEFloat (div_IEEEFloat x y) (div_IEEEFloat (mod_AbstractFloat x w) y))
    r.isfinite = true ∧ r.toRat.1 =
      (if (quotParts x y).1 < 0 then (-1 : Int) else 1)*(r.toRat.2 : Int) := by
  let D := T.fmt.den
  let X := x.key.natAbs
  let Y := y.key.natAbs
  let u := div_IEEEFloat x y
  let m := mod_AbstractFloat x w
  let v := div_IEEEFloat m y
  let U := u.key.natAbs
  let M := m.key.natAbs
  let V := v.key.natAbs
  let C := Y-X
  let s := x.signbit != y.signbit
  have hY : 0 < Y := division_key_pos T y hyz
  have hD : 0 < D := Fmt.den_pos T.fmt
  have hyw : w.isfinite = true ∧ w.iszero = false ∧ w.key.natAbs = Y := by
    rcases hw with he | he
    · exact ⟨he ▸ hy, he ▸ hyz, by simp only [he, Y]⟩
    · rw [he, division_neg_eq T y hy]
      obtain ⟨hm, _⟩ := fl_neg_parts y
      refine ⟨(EpsilonProofs.neg_finite_rat y hy).1, ?_, ?_⟩
      · simpa only [Fl.iszero, hm] using hyz
      · rw [RemainderProofs.key_natAbs, hm]
        exact (RemainderProofs.key_natAbs y).symm
  have hxy : X < Y := by
    have h := Nat.mul_lt_mul_of_pos_right hsmall hY
    rw [division_quotient_key_abs T x y hx hy hyz] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have hxz : x.iszero = false := by
    by_cases he : x.iszero = true
    · have h := division_quotient_key_abs T x y hx hy hyz
      rw [RemainderProofs.key_natAbs x, show x.magnitude = 0 from of_decide_eq_true he, magKey_zero,
        Nat.mul_zero] at h
      have hn0 : (quotParts x y).1.natAbs = 0 :=
        (Nat.mul_eq_zero.mp h).resolve_right (Nat.ne_of_gt hY)
      exact False.elim (hn (by omega))
    · exact Bool.eq_false_iff.mpr he
  obtain ⟨hu, hU, hUL, hUH⟩ := division_small_ratio_key T x y hx hy hyz (Nat.le_of_lt hxy)
  obtain ⟨hm, hM, hMY, hML, hMH⟩ := division_small_modulus_key T x w hx hyw.1 hyw.2.1 hxz hs
    (by rw [hyw.2.2]; exact hxy)
  rw [hyw.2.2] at hMY hML hMH
  change 16*C ≤ 16*M+Y at hML
  change 16*M ≤ 16*C+Y at hMH
  obtain ⟨hv, hV, hVL, hVH⟩ := division_small_ratio_key T m y hm hy hyz hMY
  change u.key = signed s U at hU
  change m.key = signed w.signbit M at hM
  have hs' : w.signbit = !x.signbit := by
    cases h₁ : w.signbit <;> cases h₂ : x.signbit <;> simp [h₁, h₂] at hs ⊢
  have hVV : v.key = signed (!s) V := by
    change v.key = signed (m.signbit != y.signbit) V at hV
    by_cases hM0 : M = 0
    · have hzero : m.key = 0 := by rw [hM, hM0]; simp [signed]
      have hc := division_quotient_key_cross T m y hm hy
      rw [hzero, Int.mul_zero] at hc
      have hyn : y.key ≠ 0 := by omega
      have hzero' := (Int.mul_eq_zero.mp hc).resolve_right hyn
      have hf := quotParts_den_positive T m y hm hy hyz
      have hfd : (quotParts m y).2.toNat ≠ 0 := by omega
      have h := divide_rounds_quotParts T m y hm hy hyz
      change v = Fl.roundRat (quotParts m y).1 (quotParts m y).2.toNat (m.signbit != y.signbit) at h
      rw [hzero'] at h
      have h' : v = Fl.zero (m.signbit != y.signbit) := by
        simpa only [Fl.roundRat, beq_iff_eq, hfd, ite_false, ite_true] using h
      change v.key = signed (!s) v.key.natAbs
      rw [h', (Fl.zero_spec (good_fty T) _).2]
      simp [signed]
    · have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
      have hk : m.key = signed m.signbit M := by
        change m.key = signed m.signbit m.key.natAbs
        unfold Fl.key
        cases m.signbit <;> simp [signed]
      have hsign : m.signbit = w.signbit := (signed_negative _ _ hMpos).symm.trans
        ((congrArg (fun z : Int => decide (z < 0)) (hk.symm.trans hM)).trans (signed_negative _ _ hMpos))
      rw [hsign, hs'] at hV
      have he : ((!x.signbit) != y.signbit) = !s := by
        change ((!x.signbit) != y.signbit) = !(x.signbit != y.signbit)
        cases x.signbit <;> cases y.signbit <;> rfl
      rwa [he] at hV
  let W := U+V
  have hL : 16*D ≤ 16*W+3*D := by
    apply Nat.le_of_mul_le_mul_right _ hY
    have h := Nat.mul_le_mul_right D hML
    have hC : (X+C)*D = Y*D := by
      have he : X+C = Y := by dsimp only [C]; omega
      rw [he]
    rw [Nat.add_mul] at hC
    change 16*(X*D) ≤ 16*(U*Y)+Y*D at hUL
    change 16*(M*D) ≤ 16*(V*Y)+Y*D at hVL
    change 16*C*D ≤ (16*M+Y)*D at h
    simp only [Nat.add_mul, Nat.mul_assoc] at h
    change 16*D*Y ≤ (16*(U+V)+3*D)*Y
    rw [Nat.add_mul _ _ Y, Nat.mul_assoc 16 (U+V), Nat.add_mul U V,
      Nat.mul_add, Nat.mul_assoc 3 D, Nat.mul_assoc 16 D, Nat.mul_comm D Y]
    omega
  have hH : 16*W ≤ 16*D+3*D := by
    apply Nat.le_of_mul_le_mul_right _ hY
    have h := Nat.mul_le_mul_right D hMH
    have hC : (X+C)*D = Y*D := by
      have he : X+C = Y := by dsimp only [C]; omega
      rw [he]
    rw [Nat.add_mul] at hC
    change 16*(U*Y) ≤ 16*(X*D)+Y*D at hUH
    change 16*(V*Y) ≤ 16*(M*D)+Y*D at hVH
    change 16*M*D ≤ (16*C+Y)*D at h
    simp only [Nat.add_mul, Nat.mul_assoc] at h
    change 16*(U+V)*Y ≤ (16*D+3*D)*Y
    rw [Nat.add_mul _ _ Y, Nat.mul_assoc 16 (U+V), Nat.add_mul U V,
      Nat.mul_add, Nat.mul_assoc 16 D, Nat.mul_assoc 3 D, Nat.mul_comm D Y]
    omega
  let E := u.toRat.2*v.toRat.2
  let N := u.toRat.1*(v.toRat.2 : Int)-v.toRat.1*(u.toRat.2 : Int)
  have hcross : N*(D : Int) = (if s then -(W : Int) else (W : Int))*(E : Int) := by
    have hu' := (Fl.toRat_key (good_fty T) u hu).2
    have hv' := (Fl.toRat_key (good_fty T) v hv).2
    change u.toRat.1*(D : Int) = u.key*(u.toRat.2 : Int) at hu'
    change v.toRat.1*(D : Int) = v.key*(v.toRat.2 : Int) at hv'
    calc
      _ = (u.toRat.1*(D : Int))*(v.toRat.2 : Int)-(v.toRat.1*(D : Int))*(u.toRat.2 : Int) := by
        rw [show N = _ from rfl, Int.sub_mul, Int.mul_right_comm u.toRat.1, Int.mul_right_comm v.toRat.1]
      _ = (u.key-v.key)*(E : Int) := by
        rw [hu', hv']
        simp only [E, Int.natCast_mul, Int.sub_mul]
        congr 1 <;> ac_rfl
      _ = _ := by
        rw [hU, hVV]
        cases s <;> simp only [signed, W, Bool.false_eq_true, Bool.not_false, Bool.not_true,
          ite_true, ite_false, Int.natCast_add] <;> congr 1 <;> omega
  have hres := division_finish_complement_quarter T u v hu hv s 1 W D hD (by decide)
    (by cases T <;> decide) (by simp only [Nat.one_mul]; omega) (by simp only [Nat.one_mul]; omega) hcross
  have hsign : (quotParts x y).1 < 0 ↔ s = true := by
    have h := division_quotient_sign T x y hx hy (quotParts_den_positive T x y hx hy hyz)
    change (quotParts x y).1 < 0 ↔ (x.signbit != y.signbit) = true
    rw [bne_iff_ne]
    exact ⟨fun hn' he => (Int.not_lt.mpr (h.1 he)) hn',
      fun he => by have hle := h.2 he; omega⟩
  simpa only [hsign, Int.natCast_one] using hres

open JuliaLean.Proofs.base.float in
private theorem division_complement (T : FTy) (x y w : FV T)
    (hx : x.isfinite = true) (hy : y.isfinite = true) (hyz : y.iszero = false)
    (hw : w = y ∨ w = neg_IEEEFloat y) (hs : x.signbit ≠ w.signbit)
    (hr : quotInIntRange x y) :
    let n := (quotParts x y).1
    let d := (quotParts x y).2
    let z := n.tdiv d
    let exact := if n.tmod d = 0 then z else if n < 0 then z-1 else z+1
    let r := round_Nearest_llvm (sub_IEEEFloat (div_IEEEFloat x y) (div_IEEEFloat (mod_AbstractFloat x w) y))
    r.isfinite = true ∧ r.toRat.1 = exact*(r.toRat.2 : Int) := by
  let n := (quotParts x y).1
  let d := (quotParts x y).2
  let D := d.toNat
  let z := n.tdiv d
  let r := round_Nearest_llvm (sub_IEEEFloat (div_IEEEFloat x y) (div_IEEEFloat (mod_AbstractFloat x w) y))
  have hd : 0 < d := hr.1
  have hD : 0 < D := by dsimp only [D]; omega
  have hdc : (D : Int) = d := by dsimp only [D]; omega
  have hcap : n.natAbs < D*2^(T.fmt.sb+1) := by
    apply Int.ofNat_lt.mp
    simpa only [Int.natCast_mul, Int.natCast_pow, hdc, Int.mul_comm,
      show ((2 : Nat) : Int) = 2 from rfl] using hr.2
  have hz : z = if n < 0 then -((n.natAbs/D : Nat) : Int) else ((n.natAbs/D : Nat) : Int) := by
    by_cases hn : n < 0
    · have hn' : n = -(n.natAbs : Int) := by omega
      conv => lhs; rw [show z = n.tdiv d from rfl, ← hdc, hn', Int.neg_tdiv, ← Int.ofNat_tdiv]
      simp only [hn, ite_true]
    · have hn' : n = (n.natAbs : Int) := by omega
      conv => lhs; rw [show z = n.tdiv d from rfl, ← hdc, hn', ← Int.ofNat_tdiv]
      simp only [hn, ite_false]
  have hmod : (n.tmod d).natAbs = n.natAbs % D := by
    rw [← hdc, Int.natAbs_tmod, Int.natAbs_natCast]
  change r.isfinite = true ∧ r.toRat.1 =
    (if n.tmod d = 0 then z else if n < 0 then z-1 else z+1)*(r.toRat.2 : Int)
  by_cases hm : n.tmod d = 0
  · rw [if_pos hm]
    have he : n = z*d := by
      have h := Int.tmod_def n d
      rw [hm] at h
      change n = n.tdiv d*d
      rw [Int.mul_comm]
      omega
    have hzcap : z.natAbs < 2^(T.fmt.sb+1) := by
      have hz' : z.natAbs = n.natAbs/D := by
        simp only [z, ← hdc, Int.natAbs_tdiv, Int.natAbs_natCast]
        rfl
      rw [hz']
      exact (Nat.div_lt_iff_lt_mul hD).mpr (by simpa only [Nat.mul_comm] using hcap)
    rcases hw with hw | hw
    · subst w
      have h := division_mod_integral_zero T x y hx hy hyz z he
      dsimp only [r]
      rw [h]
      exact division_from_zero_remainder T x y hx hy hyz y.signbit z hzcap he
    · have hy' : (neg_IEEEFloat y).isfinite = true := by
        rw [division_neg_eq T y hy]
        exact (EpsilonProofs.neg_finite_rat y hy).1
      have hz' : (neg_IEEEFloat y).iszero = false := by
        simpa only [division_neg_eq T y hy, Fl.iszero, (fl_neg_parts y).1] using hyz
      have h : (quotParts x (neg_IEEEFloat y)).1 = (-z)*(quotParts x (neg_IEEEFloat y)).2 := by
        rw [division_quotParts_neg_divisor T x y hx hy hyz]
        change -n = (-z)*d
        rw [he, Int.neg_mul]
      dsimp only [r]
      rw [hw, division_mod_integral_zero T x _ hx hy' hz' (-z) h]
      exact division_from_zero_remainder T x y hx hy hyz (neg_IEEEFloat y).signbit z hzcap he
  rw [if_neg hm, hz]
  let q : Int := ((n.natAbs/D : Nat) : Int)
  have htarget : (if n < 0 then (if n < 0 then -q else q)-1
      else (if n < 0 then -q else q)+1) =
      (if n < 0 then -((n.natAbs/D+1 : Nat) : Int) else ((n.natAbs/D+1 : Nat) : Int)) := by
    by_cases hn : n < 0 <;> simp only [q, hn, ite_true, ite_false, Int.natCast_add, Int.natCast_one] <;> omega
  rw [htarget]
  have hmod' : n.natAbs % D ≠ 0 := by omega
  by_cases hsmall : n.natAbs < D
  · have hn : n ≠ 0 := by intro he; simp [he] at hmod'
    simpa only [Nat.div_eq_of_lt hsmall, Nat.zero_add, Int.natCast_one, n, D, d, r] using
      division_complement_small T x y w hx hy hyz hw hs hn hsmall
  obtain ⟨e, he, hl, hh⟩ := quotient_normal_binade T hD (Nat.le_of_not_gt hsmall) hcap
  by_cases htop : e = T.fmt.sb
  · subst e
    exact division_complement_top T x y w hx hy hyz hw hs hr
      ((Nat.le_div_iff_mul_le hD).mpr (by simpa only [Nat.mul_comm] using hl)) hmod'
  exact division_complement_normal T x y w hx hy hyz hw hs e (by omega) hl hh hmod'

theorem DivFloatDirectedExact_proven : DivFloatDirectedExact := by
  intro T x y r hm hx hy hyz hr
  rcases hm with rfl | rfl | rfl
  · exact truncating_division_exact T x y hx hy hyz hr
  · by_cases hs : x.signbit = y.signbit
    · exact division_floor_same_sign T x y hx hy hyz hr hs
    let n := (quotParts x y).1
    let d := (quotParts x y).2
    have hn : n ≤ 0 := (division_quotient_sign T x y hx hy hr.1).2 hs
    have he : n.fdiv d =
        (if n.tmod d = 0 then n.tdiv d else if n < 0 then n.tdiv d-1 else n.tdiv d+1) := by
      rw [(JuliaLean.Proofs.base.div.fdiv_fmod_tdiv n d (Int.ne_of_gt hr.1)).1]
      have hd := hr.1
      change 0 < d at hd
      by_cases h : n.tmod d = 0
      · simp [h]
      · have hn' : n < 0 := by
          by_cases hn0 : n = 0
          · simp [hn0] at h
          · omega
        simp [h, hn', hd]
    change (divFloatDirected x y .Down).isfinite = true ∧
      (divFloatDirected x y .Down).toRat.1 = n.fdiv d*((divFloatDirected x y .Down).toRat.2 : Int)
    rw [he]
    exact division_complement T x y y hx hy hyz (Or.inl rfl) hs hr
  · by_cases hs : x.signbit = y.signbit
    · let n := (quotParts x y).1
      let d := (quotParts x y).2
      have hn : 0 ≤ n := (division_quotient_sign T x y hx hy hr.1).1 hs
      have he : ratCeil n d =
          (if n.tmod d = 0 then n.tdiv d else if n < 0 then n.tdiv d-1 else n.tdiv d+1) := by
        unfold ratCeil
        rw [(JuliaLean.Proofs.base.div.fdiv_fmod_tdiv (-n) d (Int.ne_of_gt hr.1)).1,
          Int.neg_tdiv, Int.neg_tmod]
        have hd := hr.1
        change 0 < d at hd
        by_cases h : n.tmod d = 0
        · simp [h]
        · have hn' : 0 < n := by
            by_cases hn0 : n = 0
            · simp [hn0] at h
            · omega
          simp [h, hn', hd, Int.not_lt.mpr hn] <;> omega
      have hs' : x.signbit ≠ (neg_IEEEFloat y).signbit := by
        rw [division_neg_eq T y hy, (JuliaLean.Proofs.base.float.fl_neg_parts y).2, hs]
        cases y.signbit <;> decide
      change (divFloatDirected x y .Up).isfinite = true ∧
        (divFloatDirected x y .Up).toRat.1 = ratCeil n d*((divFloatDirected x y .Up).toRat.2 : Int)
      rw [he]
      exact division_complement T x y (neg_IEEEFloat y) hx hy hyz (Or.inr rfl) hs' hr
    · exact division_ceiling_opposite_sign T x y hx hy hyz hr hs

theorem DivFloatDirectedExactReasonable_proven : DivFloatDirectedExactReasonable :=
  DivFloatDirectedExactReasonable_weaken DivFloatDirectedExact_proven

open JuliaLean.Registry

/-- Entries of this gap file. -/
def entries : List JuliaLean.Registry.Entry := [
  { id := "div-float-directed-exact-quotient", juliaFile := "base/div.jl"
    juliaFns := ["div(::T,::T,::RoundingMode) where T<:AbstractFloat", "fld", "cld"]
    statement := "For Float16, Float32 and Float64 arguments with finite nonzero y whose exact rational quotient lies strictly inside maxintfloat(T), div with RoundToZero/Down/Up returns the truncation/floor/ceiling of the exact quotient, as instantiated from div_AbstractFloat with the runtime IEEE intrinsics."
    source := "base/div.jl:49-53,163-167,196-200 (docstring: accurate results guaranteed when eps(x/y) <= 1, i.e. abs(a) < maxintfloat(a))"
    status := .proven
    rprop := some ``JuliaLean.Proofs.base.div.gaps.DivFloatDirectedExactReasonable,
    rweaken := some ``JuliaLean.Proofs.base.div.gaps.DivFloatDirectedExactReasonable_weaken,
    prop := ``DivFloatDirectedExact, thm := some ``DivFloatDirectedExact_proven,
    rstatus := .proven, rthm := some ``DivFloatDirectedExactReasonable_proven,
    notes := "The mathematical value specification permits either sign of zero." }
]

end JuliaLean.Proofs.base.div.gaps
