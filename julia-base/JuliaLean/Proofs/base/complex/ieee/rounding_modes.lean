import JuliaLean.Proofs.base.complex.ieee.binary64_bits

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

section

set_option linter.unusedSimpArgs false

-- RoundPart
namespace JuliaLean.Derived.Topic10.Group1.Scalar

open JuliaLean JuliaLean.Float
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false

inductive Mode where
  | Nearest | NearestTiesAway | NearestTiesUp | ToZero | FromZero | Up | Down
  deriving Repr, DecidableEq, Inhabited

/-- The four `F64.round` intrinsic modes. -/
def Mode.llvm : Mode → Option Rounding
  | .Nearest => some .RoundNearest
  | .NearestTiesAway => some .RoundNearestTiesAway
  | .ToZero => some .RoundToZero
  | .Up => some .RoundUp
  | .Down => some .RoundDown
  | _ => none

/-- `round(x::IEEEFloat, r)` for every mode: `base/float.jl:458-461` (ToZero, Down, Up,
Nearest), `base/floatfuncs.jl:151-154` (NearestTiesAway, via `F64.round`),
`base/floatfuncs.jl:156-158` (NearestTiesUp) and `base/floatfuncs.jl:160-162` (FromZero). -/
def roundF (x : F64) : Mode → F64
  | .Nearest => F64.round x .RoundNearest
  | .NearestTiesAway => F64.round x .RoundNearestTiesAway
  | .ToZero => F64.round x .RoundToZero
  | .Up => F64.round x .RoundUp
  | .Down => F64.round x .RoundDown
  | .FromZero => if F64.signbit x then F64.round x .RoundDown else F64.round x .RoundUp
  | .NearestTiesUp =>
    -- copysign(floor((x + (T(0.25) - eps(T(0.5)))) + (T(0.25) + eps(T(0.5)))), x)
    let quarter := F64.ofBits 0x3fd0000000000000
    let e := F64.eps (F64.ofBits 0x3fe0000000000000)
    copysign (F64.floor (F64.add (F64.add x (F64.sub quarter e)) (F64.add quarter e))) x

/-- The exact integer `round(n/d, r)` of a rational with positive denominator. -/
def exactRound (n : Int) (d : Nat) (r : Mode) : Int :=
  let f := n / (d : Int)
  let rem := n % (d : Int)
  if rem = 0 then f
  else
    let twice := 2 * rem
    match r with
    | .Down => f
    | .Up => f + 1
    | .ToZero => if n < 0 then f + 1 else f
    | .FromZero => if n < 0 then f else f + 1
    | .Nearest => if twice < d then f else if twice > d then f + 1 else if f % 2 = 0 then f else f + 1
    | .NearestTiesAway => if twice < d then f else if twice > d then f + 1 else if n < 0 then f else f + 1
    | .NearestTiesUp => if twice < d then f else f + 1

namespace KeyOrder
open JuliaLean.Promotion
def magKey (f : Fmt) (M : Nat) : Nat :=
  (M % 2 ^ f.sb + if M / 2 ^ f.sb = 0 then 0 else 2 ^ f.sb) * 2 ^ (M / 2 ^ f.sb - 1)

theorem magKey_zero (f : Fmt) : magKey f 0 = 0 := by simp [magKey]

theorem magKey_lt (f : Fmt) (M : Nat) : magKey f M < 2 ^ f.sb * 2 ^ (M / 2 ^ f.sb) := by
  have hr := Nat.mod_lt M (Nat.two_pow_pos f.sb)
  unfold magKey
  generalize M / 2 ^ f.sb = e
  generalize M % 2 ^ f.sb = r at hr
  generalize 2 ^ f.sb = P at *
  cases e with
  | zero => simpa using hr
  | succ e =>
    have hq := Nat.two_pow_pos e
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.pow_succ]
    have h1 : (r + P) * 2 ^ e < (P + P) * 2 ^ e := (Nat.mul_lt_mul_right hq).2 (by omega)
    have h2 : (P + P) * 2 ^ e = P * (2 ^ e * 2) := by
      rw [← Nat.two_mul, Nat.mul_comm 2 P, Nat.mul_assoc, Nat.mul_comm 2]
    omega

theorem magKey_ge (f : Fmt) (M : Nat) (h : M / 2 ^ f.sb ≠ 0) :
    2 ^ f.sb * 2 ^ (M / 2 ^ f.sb - 1) ≤ magKey f M := by
  unfold magKey
  rw [ite_eq_right_iff.mpr fun h0 => absurd h0 h]
  exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem magKey_strictMono (f : Fmt) {a b : Nat} (h : a < b) : magKey f a < magKey f b := by
  have hab : a / 2 ^ f.sb ≤ b / 2 ^ f.sb := Nat.div_le_div_right (Nat.le_of_lt h)
  rcases Nat.lt_or_eq_of_le hab with hlt | heq
  · have h1 := magKey_lt f a
    have h2 := magKey_ge f b (Nat.pos_iff_ne_zero.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt))
    have h3 : 2 ^ (a / 2 ^ f.sb) ≤ 2 ^ (b / 2 ^ f.sb - 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_sub_one_of_lt hlt)
    have h4 := Nat.mul_le_mul_left (2 ^ f.sb) h3
    exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h4 h2)
  · have ha := Nat.div_add_mod a (2 ^ f.sb)
    have hb := Nat.div_add_mod b (2 ^ f.sb)
    rw [heq] at ha
    have hr : a % 2 ^ f.sb < b % 2 ^ f.sb := by omega
    unfold magKey
    rw [heq]
    exact (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).2 (by omega)

theorem magKey_cases (f : Fmt) (a : Nat) :
    (a = 0 ∧ magKey f a = 0) ∨ (0 < a ∧ 0 < magKey f a) := by
  rcases Nat.eq_zero_or_pos a with h | h
  · exact Or.inl ⟨h, h ▸ magKey_zero f⟩
  · exact Or.inr ⟨h, magKey_zero f ▸ magKey_strictMono f h⟩

end KeyOrder

theorem roundSigBounds (a : Nat) (h0 : 0 < a) (ha : a < 2^53) :
    a.log2 ≤ 52 ∧ 2^52 ≤ a*2^(52-a.log2) ∧ a*2^(52-a.log2) < 2^53 := by
  have hne : a ≠ 0 := by omega
  have hL : a.log2 ≤ 52 := by have := (Nat.log2_lt hne).mpr ha; omega
  refine ⟨hL, ?_, ?_⟩
  · calc
      2^52 = 2^a.log2*2^(52-a.log2) := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.log2_self_le hne)
  · calc
      a*2^(52-a.log2) < 2^(a.log2+1)*2^(52-a.log2) :=
        Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos _)
      _ = 2^53 := by rw [← Nat.pow_add]; congr 1; omega

namespace ProofRound

theorem finite_not_nan {x : F64} (h : F64.isfinite x = true) :
    F64.isnan x = false := by
  simp_all [F64.isfinite, F64.isnan]

theorem finite_not_inf {x : F64} (h : F64.isfinite x = true) :
    F64.isinf x = false := by
  have ht := tb_lt x
  have he : F64.toBits x / 2^52 % 2048 ≠ 2047 := by
    simpa [F64.isfinite, F64.exponentField] using h
  rw [Bool.eq_false_iff, ne_eq, isinf_iff]
  omega

theorem fields (x : F64) :
    (if F64.signbit x then 2^63 else 0) +
      (F64.toBits x / 2^52 % 2048) * 2^52 + F64.toBits x % 2^52 = F64.toBits x := by
  have ht := tb_lt x
  cases hs : F64.signbit x
  · rw [signbit_f] at hs
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · rw [signbit_iff] at hs
    simp only [↓reduceIte]
    omega

theorem roundRat_toRat (x : F64) (h : F64.isfinite x = true) :
    F64.roundRat (F64.toRat x).1 (F64.toRat x).2 (F64.signbit x) = x := by
  have ht := tb_lt x
  have he : F64.toBits x / 2^52 % 2048 ≤ 2046 := by
    have : F64.toBits x / 2^52 % 2048 ≠ 2047 := by
      simpa [F64.isfinite, F64.exponentField] using h
    omega
  by_cases he0 : F64.toBits x / 2^52 % 2048 = 0
  · rw [toRat_subn x he0]
    simp only []
    by_cases hf0 : F64.toBits x % 2^52 = 0
    · have hx : x = F64.zero (F64.signbit x) := by
        apply f64_ext
        unfold F64.zero
        rw [tb_ofBits]
        have hf := fields x
        rw [he0, hf0] at hf
        cases hs : F64.signbit x <;> simp_all <;> omega
      rw [hf0]
      simp only [Int.natCast_zero, Int.neg_zero, ite_self]
      change F64.zero (F64.signbit x) = x
      exact hx.symm
    · have hr := roundRat_sub (F64.toBits x % 2^52) 0 1074
        (F64.signbit x) (F64.signbit x) (by omega) (by omega) (by decide)
      simp only [Nat.pow_zero, Nat.mul_one] at hr
      rw [hr]
      apply f64_ext
      rw [tb_ofBits]
      have hf := fields x
      rw [he0] at hf
      omega
  · by_cases he1 : F64.toBits x / 2^52 % 2048 ≤ 1074
    · rw [toRat_norm x (by omega) he1]
      simp only []
      have hr := roundRat_norm (F64.toBits x % 2^52 + 2^52) 0
        (1075 - F64.toBits x / 2^52 % 2048) (F64.signbit x) (F64.signbit x)
        (by omega) (by omega) (by omega) (by omega)
      simp only [Nat.pow_zero, Nat.mul_one] at hr
      rw [hr]
      apply f64_ext
      rw [tb_ofBits]
      have hf := fields x
      have hx : 0 + 1075 - (1075 - F64.toBits x / 2^52 % 2048) =
          F64.toBits x / 2^52 % 2048 := by omega
      rw [hx]
      omega
    · rw [toRat_big x (by omega) he]
      simp only []
      have hn : (if F64.signbit x then -((F64.toBits x % 2^52 + 2^52 : Nat) : Int)
          else ((F64.toBits x % 2^52 + 2^52 : Nat) : Int)) *
            ((2^(F64.toBits x / 2^52 % 2048 - 1075) : Nat) : Int) =
          if F64.signbit x then
            -(((F64.toBits x % 2^52 + 2^52) * 2^(F64.toBits x / 2^52 % 2048 - 1075) : Nat) : Int)
          else (((F64.toBits x % 2^52 + 2^52) * 2^(F64.toBits x / 2^52 % 2048 - 1075) : Nat) : Int) := by
        split <;> simp [Int.natCast_mul, Int.neg_mul]
      rw [hn]
      have hr := roundRat_norm (F64.toBits x % 2^52 + 2^52)
        (F64.toBits x / 2^52 % 2048 - 1075) 0 (F64.signbit x) (F64.signbit x)
        (by omega) (by omega) (by omega) (by omega)
      simp only [Nat.pow_zero] at hr
      rw [hr]
      apply f64_ext
      rw [tb_ofBits]
      have hf := fields x
      have hx : F64.toBits x / 2^52 % 2048 - 1075 + 1075 - 0 =
          F64.toBits x / 2^52 % 2048 := by omega
      rw [hx]
      omega

def magnitude (a d : Nat) (s : Bool) (m : Mode) : Nat :=
  a / d + if (match m with
    | .Nearest => decide (2 * (a % d) > d) || (2 * (a % d) == d && a / d % 2 == 1)
    | .NearestTiesAway => decide (2 * (a % d) ≥ d)
    | .NearestTiesUp => if s then decide (2 * (a % d) > d) else decide (2 * (a % d) ≥ d)
    | .ToZero => false
    | .FromZero => a % d != 0
    | .Up => !s && a % d != 0
    | .Down => s && a % d != 0) then 1 else 0

theorem exactRound_signed (a d : Nat) (s : Bool) (m : Mode) (hd : 0 < d) :
    exactRound (if s then -(a : Int) else (a : Int)) d m =
      if s then -(magnitude a d s m : Int) else (magnitude a d s m : Int) := by
  have hr := Nat.mod_lt a hd
  have hsign : (d : Int).sign = 1 := Int.sign_eq_one_of_pos (by omega)
  have ha0 : a = 0 → a % d = 0 := by intro h; simp [h]
  cases s <;> cases m <;>
    simp only [exactRound, magnitude, Int.neg_ediv, Int.neg_emod,
      Int.dvd_iff_emod_eq_zero, ← Int.natCast_ediv, ← Int.natCast_emod,
      Int.natAbs_natCast, hsign, Bool.false_eq_true,
      Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      bne_iff_ne, Int.natCast_add, ↓reduceIte]
  all_goals repeat' (first | omega | split)

def intrinsic (x : F64) (m : Mode) : F64 :=
  let k := magnitude (F64.toRat x).1.natAbs (F64.toRat x).2 (F64.signbit x) m
  if k == 0 then F64.zero (F64.signbit x)
  else F64.ofInt (if F64.signbit x then -(k : Int) else (k : Int))

theorem roundF_intrinsic (x : F64) (m : Mode)
    (hm : m ≠ .NearestTiesAway ∧ m ≠ .NearestTiesUp)
    (h : F64.isfinite x = true) : roundF x m = intrinsic x m := by
  have hn := finite_not_nan h
  have hi := finite_not_inf h
  cases m with
  | Nearest =>
    change (if F64.isnan x then _ else if F64.isinf x then _ else _) = _
    rw [hn, hi]
    rfl
  | NearestTiesAway => exact False.elim (hm.1 rfl)
  | NearestTiesUp => exact False.elim (hm.2 rfl)
  | ToZero =>
    change (if F64.isnan x then _ else if F64.isinf x then _ else _) = _
    rw [hn, hi]
    rfl
  | FromZero =>
    cases hs : F64.signbit x
    · simp only [roundF, hs, Bool.false_eq_true, ↓reduceIte]
      change (if F64.isnan x then _ else if F64.isinf x then _ else _) = _
      rw [hn, hi]
      simp [intrinsic, magnitude, hs]
    · simp only [roundF, hs, ↓reduceIte]
      change (if F64.isnan x then _ else if F64.isinf x then _ else _) = _
      rw [hn, hi]
      simp [intrinsic, magnitude, hs]
  | Up =>
    change (if F64.isnan x then _ else if F64.isinf x then _ else _) = _
    rw [hn, hi]
    rfl
  | Down =>
    change (if F64.isnan x then _ else if F64.isinf x then _ else _) = _
    rw [hn, hi]
    rfl

theorem toRat_signed (x : F64) (h : F64.isfinite x = true) :
    (F64.toRat x).1 =
      if F64.signbit x then -((F64.toRat x).1.natAbs : Int)
      else ((F64.toRat x).1.natAbs : Int) := by
  have he : F64.toBits x / 2^52 % 2048 ≤ 2046 := by
    have : F64.toBits x / 2^52 % 2048 ≠ 2047 := by
      simpa [F64.isfinite, F64.exponentField] using h
    omega
  by_cases h0 : F64.toBits x / 2^52 % 2048 = 0
  · rw [toRat_subn x h0]
    cases hs : F64.signbit x <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
  · by_cases h1 : F64.toBits x / 2^52 % 2048 ≤ 1074
    · rw [toRat_norm x (by omega) h1]
      cases hs : F64.signbit x <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
    · rw [toRat_big x (by omega) he]
      cases hs : F64.signbit x <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_mul,
          Int.natAbs_neg, Int.natAbs_natCast, Int.natCast_mul, Int.neg_mul]

theorem magnitude_one (a : Nat) (s : Bool) (m : Mode) :
    magnitude a 1 s m = a := by
  cases s <;> cases m <;> simp [magnitude, Nat.mod_one]

theorem intrinsic_den_one (x : F64) (m : Mode) (h : F64.isfinite x = true)
    (hd : (F64.toRat x).2 = 1) : intrinsic x m = x := by
  have hs := toRat_signed x h
  have hr := roundRat_toRat x h
  unfold intrinsic
  rw [hd, magnitude_one]
  dsimp only
  by_cases hz : (F64.toRat x).1.natAbs = 0
  · have hn : (F64.toRat x).1 = 0 := Int.natAbs_eq_zero.mp hz
    rw [hz]
    simp only [BEq.rfl, ↓reduceIte]
    rw [hn, hd] at hr
    exact hr
  · have hzb : ((F64.toRat x).1.natAbs == 0) = false := by
      simpa only [beq_eq_false_iff_ne] using hz
    rw [hzb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hs]
    unfold F64.ofInt
    rw [hd] at hr
    have hn : (F64.toRat x).1 ≠ 0 := by omega
    simpa only [roundRat_eq, beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true,
      ↓reduceIte] using hr

theorem magnitude_le (a d : Nat) (s : Bool) (m : Mode) :
    magnitude a d s m ≤ a / d + 1 := by
  unfold magnitude
  have bit_le (b : Bool) : (if b then 1 else 0 : Nat) ≤ 1 := by cases b <;> decide
  exact Nat.add_le_add_left (bit_le _) _

theorem numerator_lt (x : F64) (h : F64.isfinite x = true)
    (hd : (F64.toRat x).2 ≠ 1) : (F64.toRat x).1.natAbs < 2^53 := by
  have he : F64.toBits x / 2^52 % 2048 ≤ 2046 := by
    have : F64.toBits x / 2^52 % 2048 ≠ 2047 := by
      simpa [F64.isfinite, F64.exponentField] using h
    omega
  by_cases h0 : F64.toBits x / 2^52 % 2048 = 0
  · rw [toRat_subn x h0]
    cases hs : F64.signbit x <;> simp <;> omega
  · by_cases h1 : F64.toBits x / 2^52 % 2048 ≤ 1074
    · rw [toRat_norm x (by omega) h1]
      cases hs : F64.signbit x <;> simp <;> omega
    · rw [toRat_big x (by omega) he] at hd
      exact False.elim (hd rfl)

theorem finite_zero (s : Bool) : F64.isfinite (F64.zero s) = true := by
  cases s <;> decide

theorem signbit_zero (s : Bool) : F64.signbit (F64.zero s) = s := by
  cases s <;> decide

theorem small_integer_exact (n : Int) (hn : n.natAbs ≤ 2^53) (h0 : n ≠ 0) :
    F64.isfinite (F64.ofInt n) = true ∧
      F64.signbit (F64.ofInt n) = decide (n < 0) ∧
      (F64.toRat (F64.ofInt n)).1 = n * ((F64.toRat (F64.ofInt n)).2 : Int) := by
  have hs : (if decide (n < 0) then -(n.natAbs : Int) else (n.natAbs : Int)) = n := by
    split <;> simp_all <;> omega
  have ha : (n.natAbs != 0) = true := by
    simp only [bne_iff_ne]
    omega
  have hh := ProofMisc.ofInt_small n.natAbs (decide (n < 0)) hn
  dsimp only at hh
  rw [hs] at hh
  exact ⟨hh.1, by simpa only [ha, Bool.and_true] using hh.2.1, hh.2.2⟩

theorem intrinsic_exact
    (x : F64) (m : Mode) (h : F64.isfinite x = true) :
    F64.isfinite (intrinsic x m) = true ∧
      F64.signbit (intrinsic x m) = F64.signbit x ∧
      (F64.toRat (intrinsic x m)).1 =
        exactRound (F64.toRat x).1 (F64.toRat x).2 m *
          ((F64.toRat (intrinsic x m)).2 : Int) := by
  by_cases hd : (F64.toRat x).2 = 1
  · rw [intrinsic_den_one x m h hd]
    exact ⟨h, rfl, by simp [hd, exactRound]⟩
  · have hn := numerator_lt x h hd
    have hp := toRat_den_pos x h
    have hm := magnitude_le (F64.toRat x).1.natAbs (F64.toRat x).2 (F64.signbit x) m
    have hdiv := Nat.div_le_self (F64.toRat x).1.natAbs (F64.toRat x).2
    have hk : magnitude (F64.toRat x).1.natAbs (F64.toRat x).2 (F64.signbit x) m ≤ 2^53 := by
      omega
    have hv : exactRound (F64.toRat x).1 (F64.toRat x).2 m =
        if F64.signbit x then
          -(magnitude (F64.toRat x).1.natAbs (F64.toRat x).2 (F64.signbit x) m : Int)
        else (magnitude (F64.toRat x).1.natAbs (F64.toRat x).2 (F64.signbit x) m : Int) := by
      calc
        _ = exactRound
            (if F64.signbit x then -((F64.toRat x).1.natAbs : Int)
              else ((F64.toRat x).1.natAbs : Int)) (F64.toRat x).2 m :=
          congrArg (fun n => exactRound n (F64.toRat x).2 m) (toRat_signed x h)
        _ = _ := exactRound_signed _ _ _ _ hp
    unfold intrinsic
    dsimp only
    by_cases hz : magnitude (F64.toRat x).1.natAbs (F64.toRat x).2 (F64.signbit x) m = 0
    · rw [hz]
      simp only [BEq.rfl, ↓reduceIte]
      rw [hz] at hv
      simp only [Int.natCast_zero, Int.neg_zero, ite_self] at hv
      exact ⟨finite_zero _, signbit_zero _, by simp [toRat_zero, hv]⟩
    · have hzb : (magnitude (F64.toRat x).1.natAbs (F64.toRat x).2
          (F64.signbit x) m == 0) = false := by
        simpa only [beq_eq_false_iff_ne] using hz
      rw [hzb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have habs : (if F64.signbit x then
          -(magnitude (F64.toRat x).1.natAbs (F64.toRat x).2 (F64.signbit x) m : Int)
        else (magnitude (F64.toRat x).1.natAbs (F64.toRat x).2 (F64.signbit x) m : Int)).natAbs ≤ 2^53 := by
        cases hs : F64.signbit x <;> simpa [hs] using hk
      have hne : (if F64.signbit x then
          -(magnitude (F64.toRat x).1.natAbs (F64.toRat x).2 (F64.signbit x) m : Int)
        else (magnitude (F64.toRat x).1.natAbs (F64.toRat x).2 (F64.signbit x) m : Int)) ≠ 0 := by
        cases hs : F64.signbit x <;> simp_all
      obtain ⟨hfin, hsign, hrat⟩ := small_integer_exact _ habs hne
      refine ⟨hfin, ?_, ?_⟩
      · rw [hsign]
        cases hs : F64.signbit x <;> simp_all <;> omega
      · rw [hv]
        exact hrat

theorem exactRound_toZero (n : Int) (d : Nat) (hd : 0 < d) :
    exactRound n d .ToZero = n.tdiv (d : Int) := by
  have hs : (d : Int).sign = 1 := Int.sign_eq_one_of_pos (by omega)
  simp only [exactRound, Int.tdiv_eq_ediv, Int.dvd_iff_emod_eq_zero, hs]
  split <;> simp_all <;> omega

theorem roundF_exact (x : F64) (m : Mode)
    (hm : m ≠ .NearestTiesAway ∧ m ≠ .NearestTiesUp) (h : F64.isfinite x = true) :
    F64.isfinite (roundF x m) = true ∧
      F64.signbit (roundF x m) = F64.signbit x ∧
      (F64.toRat (roundF x m)).1 =
        exactRound (F64.toRat x).1 (F64.toRat x).2 m *
          ((F64.toRat (roundF x m)).2 : Int) := by
  rw [roundF_intrinsic x m hm h]
  exact intrinsic_exact x m h

theorem trunc_exact (x : F64) (h : F64.isfinite x = true) :
    F64.isfinite (F64.trunc x) = true ∧
      F64.signbit (F64.trunc x) = F64.signbit x ∧
      (F64.toRat (F64.trunc x)).1 =
        (F64.toRat x).1.tdiv ((F64.toRat x).2 : Int) *
          ((F64.toRat (F64.trunc x)).2 : Int) := by
  simpa only [roundF, F64.trunc, exactRound_toZero _ _ (toRat_den_pos x h)]
    using roundF_exact x .ToZero (by decide) h

theorem roundF_den_one (x : F64) (m : Mode)
    (hm : m ≠ .NearestTiesAway ∧ m ≠ .NearestTiesUp)
    (h : F64.isfinite x = true) (hd : (F64.toRat x).2 = 1) :
    roundF x m = x := by
  rw [roundF_intrinsic x m hm h]
  exact intrinsic_den_one x m h hd

theorem eq_self_finite (x : F64) (h : F64.isfinite x = true) :
    F64.eq x x = true := by
  simp [F64.eq, finite_not_nan h]

theorem tiesAway_den_one (x : F64) (h : F64.isfinite x = true)
    (hd : (F64.toRat x).2 = 1) : roundF x .NearestTiesAway = x := by
  have ht := roundF_den_one x .ToZero (by decide) h hd
  change (let y := roundF x .ToZero; if F64.eq x y then y else _) = x
  rw [ht]
  simp only [eq_self_finite x h, ↓reduceIte]

theorem natAbs_mod_zero (n : Int) (d : Nat) (h : n % (d : Int) = 0) :
    n.natAbs % d = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  have hdvd : (d : Int) ∣ n := Int.dvd_iff_emod_eq_zero.mpr h
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdvd

theorem trunc_zero (s : Bool) : F64.trunc (F64.zero s) = F64.zero s := by
  cases s <;> decide

theorem trunc_integral (x : F64) (h : F64.isfinite x = true)
    (hint : (F64.toRat x).1 % ((F64.toRat x).2 : Int) = 0) :
    F64.trunc x = x := by
  have hrem := natAbs_mod_zero _ _ hint
  by_cases hbig : 1075 ≤ F64.toBits x / 2^52 % 2048
  · exact ProofMisc.trunc_big x h hbig
  by_cases hsub : F64.toBits x / 2^52 % 2048 = 0
  · have hr := toRat_subn x hsub
    have habs : (F64.toRat x).1.natAbs = F64.toBits x % 2^52 := by
      rw [hr]
      cases hs : F64.signbit x <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
    rw [habs, show (F64.toRat x).2 = 2^1074 by rw [hr]] at hrem
    have hlt : F64.toBits x % 2^52 < 2^1074 := by omega
    rw [Nat.mod_eq_of_lt hlt] at hrem
    have hx : x = F64.zero (F64.signbit x) := by
      apply f64_ext
      unfold F64.zero
      rw [tb_ofBits]
      have hf := fields x
      rw [hsub, hrem] at hf
      cases hs : F64.signbit x <;> simp_all <;> omega
    calc
      F64.trunc x = F64.trunc (F64.zero (F64.signbit x)) := congrArg F64.trunc hx
      _ = F64.zero (F64.signbit x) := trunc_zero _
      _ = x := hx.symm
  · let M := F64.toBits x % 2^52 + 2^52
    let i := 1075 - F64.toBits x / 2^52 % 2048
    let q := M / 2^i
    have hM1 : 2^52 ≤ M := by dsimp only [M]; omega
    have hM2 : M < 2^53 := by dsimp only [M]; omega
    have hi : 1 ≤ i := by dsimp only [i]; omega
    have hr := toRat_norm x (by omega) (by omega)
    have habs : (F64.toRat x).1.natAbs = M := by
      rw [hr]
      cases hs : F64.signbit x <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast, M]
    have hden : (F64.toRat x).2 = 2^i := by rw [hr]
    rw [habs, hden] at hrem
    have hmul : q * 2^i = M := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hrem)
    have hq0 : 0 < q := by
      by_cases hq : q = 0
      · rw [hq, Nat.zero_mul] at hmul
        omega
      · exact Nat.pos_iff_ne_zero.mpr hq
    have hd2 : 2 ≤ 2^i := by
      have hip : i = (i - 1) + 1 := by omega
      rw [hip, Nat.pow_succ]
      have hp := Nat.two_pow_pos (i - 1)
      omega
    have hq2 : q < 2^52 := by
      have hqm := Nat.mul_le_mul_left q hd2
      rw [hmul] at hqm
      omega
    have hlogM : M.log2 = 52 := by
      have ha := (Nat.log2_lt (by omega : M ≠ 0)).mpr hM2
      have hb : ¬ M.log2 < 52 := fun hl =>
        absurd hM1 (Nat.not_le.mpr ((Nat.log2_lt (by omega : M ≠ 0)).mp hl))
      omega
    have hlog := log2_mul_pow i hq0
    rw [hmul, hlogM] at hlog
    have hE : q.log2 + 1023 = F64.toBits x / 2^52 % 2048 := by
      dsimp only [i] at hlog
      omega
    have hscale : q * 2^(52 - q.log2) = M := by
      rw [show 52 - q.log2 = i by omega]
      exact hmul
    rw [ProofMisc.trunc_formula, finite_not_nan h, finite_not_inf h]
    simp only [Bool.false_eq_true, ↓reduceIte, habs, hden]
    change (if q == 0 then _ else _) = x
    rw [ite_f (by simp only [beq_iff_eq]; omega)]
    rw [ProofMisc.small_ofInt_bits q (F64.signbit x) hq0 hq2, hE, hscale]
    apply f64_ext
    rw [tb_ofBits]
    rw [show M - 2^52 = F64.toBits x % 2^52 by dsimp only [M]; omega,
      fields x, Nat.mod_eq_of_lt (tb_lt x)]

theorem tiesAway_integral (x : F64) (h : F64.isfinite x = true)
    (hint : (F64.toRat x).1 % ((F64.toRat x).2 : Int) = 0) :
    roundF x .NearestTiesAway = x := by
  change (let y := F64.trunc x; if F64.eq x y then y else _) = x
  rw [trunc_integral x h hint]
  simp only [eq_self_finite x h, ↓reduceIte]

theorem signed_natAbs (a : Nat) (s : Bool) :
    (if s then -(a : Int) else (a : Int)).natAbs = a := by
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]

theorem signed_negative (a : Nat) (s : Bool) (ha : 0 < a) :
    decide ((if s then -(a : Int) else (a : Int)) < 0) = s := by
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte,
    decide_eq_false_iff_not, decide_eq_true_eq] <;> omega

theorem dyadic_normal_bits (a i j : Nat) (s zs : Bool)
    (h0 : 0 < a) (ha : a < 2^53) (hi : i ≤ a.log2 + 1022) :
    F64.roundRat (if s then -((a * 2^j : Nat) : Int) else ((a * 2^j : Nat) : Int))
      (2^(i+j)) zs =
      F64.ofBits ((if s then 2^63 else 0) +
        (a.log2 + 1023 - i) * 2^52 + (a * 2^(52-a.log2) - 2^52)) := by
  have hL : a.log2 ≤ 52 := by
    have hh := (Nat.log2_lt (by omega : a ≠ 0)).mpr ha
    omega
  obtain ⟨_, hM1, hM2⟩ := roundSigBounds a h0 ha
  have hp := Nat.mul_pos h0 (Nat.two_pow_pos j)
  have hn : ¬((if s then -((a*2^j : Nat) : Int) else ((a*2^j : Nat) : Int)) == 0) = true := by
    simp only [beq_iff_eq]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hd : ¬(2^(i+j) == 0) = true := by
    simp only [beq_iff_eq]
    exact Nat.ne_of_gt (Nat.two_pow_pos _)
  rw [roundRat_eq, ite_f hd, ite_f hn, signed_natAbs, signed_negative _ _ hp,
    fl2_pow a j (i+j) h0, ite_f (by omega), ite_f (by omega)]
  have hk : max (((a.log2+j : Nat) : Int)-(i+j : Nat)-52) (-1074) =
      (a.log2 : Int)-(i : Int)-52 := by omega
  rw [hk]
  have hq : (if (a.log2 : Int)-(i : Int)-52 ≥ 0 then
      rq (a*2^j) (2^(i+j)*2^((a.log2 : Int)-(i : Int)-52).toNat)
      else rq (a*2^j*2^(-((a.log2 : Int)-(i : Int)-52)).toNat) (2^(i+j))) =
      a*2^(52-a.log2) := by
    by_cases hg : (a.log2 : Int)-(i : Int)-52 ≥ 0
    · have he : a.log2 = 52 := by omega
      have hz : i = 0 := by omega
      rw [ite_t hg, he, hz]
      simp only [Nat.zero_add, Int.cast_ofNat_Int, Int.sub_zero, Int.sub_self,
        Int.toNat_zero, Nat.pow_zero, Nat.mul_one, Nat.sub_self]
      rw [rq_exact _ _ (Nat.two_pow_pos _) (Nat.mul_mod_left _ _),
        Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    · rw [ite_f hg]
      have ht : (-((a.log2 : Int)-(i : Int)-52)).toNat = i+52-a.log2 := by omega
      rw [ht]
      have hn : a*2^j*2^(i+52-a.log2) = a*2^(52-a.log2)*2^(i+j) := by
        rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
        congr 2
        omega
      rw [hn, rq_exact _ _ (Nat.two_pow_pos _) (Nat.mul_mod_left _ _),
        Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hq' : rq (if (a.log2 : Int)-(i : Int)-52 ≥ 0 then
      (a*2^j, 2^(i+j)*2^((a.log2 : Int)-(i : Int)-52).toNat)
      else (a*2^j*2^(-((a.log2 : Int)-(i : Int)-52)).toNat, 2^(i+j))).1
      (if (a.log2 : Int)-(i : Int)-52 ≥ 0 then
      (a*2^j, 2^(i+j)*2^((a.log2 : Int)-(i : Int)-52).toNat)
      else (a*2^j*2^(-((a.log2 : Int)-(i : Int)-52)).toNat, 2^(i+j))).2 =
      a*2^(52-a.log2) := by
    split <;> simpa only [* , ↓reduceIte] using hq
  rw [hq', pk_norm s _ _ hM1 hM2 (by omega) (by omega)]
  have he : ((a.log2 : Int)-(i : Int)-52+1075).toNat = a.log2+1023-i := by omega
  rw [he]
  simp only [Nat.add_assoc]


theorem dyadic_sub_bits (a i j : Nat) (s zs : Bool)
    (h0 : 0 < a) (ha : a < 2^53) (hi : i ≤ 1074) (he : a.log2 + 1022 < i) :
    F64.roundRat (if s then -((a * 2^j : Nat) : Int) else ((a * 2^j : Nat) : Int))
      (2^(i+j)) zs =
      F64.ofBits ((if s then 2^63 else 0) + a * 2^(1074-i)) := by
  have hp := Nat.mul_pos h0 (Nat.two_pow_pos j)
  have habs := signed_natAbs (a * 2^j) s
  have hs := signed_negative (a * 2^j) s hp
  have hn : ¬((if s then -((a * 2^j : Nat) : Int) else ((a * 2^j : Nat) : Int)) == 0) = true := by
    simp only [beq_iff_eq]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hd : ¬(2^(i+j) == 0) = true := by
    simp only [beq_iff_eq]
    exact Nat.ne_of_gt (Nat.two_pow_pos _)
  have hL : a.log2 ≤ 52 := by have := (Nat.log2_lt (by omega : a ≠ 0)).mpr ha; omega
  rw [roundRat_eq, ite_f hd, ite_f hn, habs, hs, fl2_pow a j (i+j) h0,
    ite_f (by omega), ite_f (by omega)]
  have hK : max (((a.log2 + j : Nat) : Int) - (i+j : Nat) - 52) (-1074) = -1074 := by omega
  rw [hK, ite_f (by decide : ¬((-1074 : Int) ≥ 0))]
  change pk s (rq (a * 2^j * 2^1074) (2^(i+j))) (-1074) = _
  have hnum : a * 2^j * 2^1074 = (a * 2^(1074-i)) * 2^(i+j) := by
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
    congr 2
    omega
  have hQ0 := Nat.mul_pos h0 (Nat.two_pow_pos (1074-i))
  have hQ : a * 2^(1074-i) < 2^52 := by
    calc
      a * 2^(1074-i) < 2^(a.log2+1) * 2^(1074-i) :=
        Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos _)
      _ = 2^(a.log2+1+(1074-i)) := (Nat.pow_add _ _ _).symm
      _ ≤ 2^52 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [hnum, rq_exact _ _ (Nat.two_pow_pos _) (Nat.mul_mod_left _ _),
    Nat.mul_div_cancel _ (Nat.two_pow_pos _), pk_sub s _ hQ0 hQ]

theorem dyadic_value (a i j : Nat) (s zs : Bool)
    (h0 : 0 < a) (ha : a < 2^53) (hi : i ≤ 1074) :
    let y := F64.roundRat
      (if s then -((a * 2^j : Nat) : Int) else ((a * 2^j : Nat) : Int))
      (2^(i+j)) zs
    ∃ k : Nat, i ≤ k ∧ k ≤ 1074 ∧ F64.isfinite y = true ∧ F64.signbit y = s ∧
      F64.toRat y =
        (if s then -((a * 2^(k-i) : Nat) : Int) else ((a * 2^(k-i) : Nat) : Int), 2^k) := by
  dsimp only
  obtain ⟨hL, hM1, hM2⟩ :=
    roundSigBounds a h0 ha
  change a.log2 ≤ 52 at hL
  change 2^52 ≤ a * 2^(52-a.log2) at hM1
  change a * 2^(52-a.log2) < 2^53 at hM2
  by_cases hn : i ≤ a.log2 + 1022
  · rw [dyadic_normal_bits a i j s zs h0 ha hn]
    let E := a.log2 + 1023 - i
    let M := a * 2^(52-a.log2)
    let k := i + 52 - a.log2
    have hE1 : 1 ≤ E := by dsimp only [E]; omega
    have hE2 : E ≤ 1075 := by dsimp only [E]; omega
    have hEk : E + k = 1075 := by dsimp only [E, k]; omega
    have hk1 : i ≤ k := by dsimp only [k]; omega
    have hk2 : k ≤ 1074 := by dsimp only [k]; omega
    have hM : M - 2^52 + 2^52 = a * 2^(k-i) := by
      rw [Nat.sub_add_cancel hM1]
      congr 2
      dsimp only [k]
      omega
    obtain ⟨hE, hF, hS, hfin⟩ := ProofMisc.norm_fields s E M hE1 (by omega) hM1 hM2
    refine ⟨k, hk1, hk2, hfin, hS, ?_⟩
    by_cases hk0 : k = 0
    · have he : E = 1075 := by omega
      rw [toRat_big _ (by rw [hE]; omega) (by rw [hE]; omega)]
      rw [hS, hE, hF, hM, he]
      simp only [Nat.sub_self, Nat.pow_zero, Int.natCast_one, Int.mul_one, hk0]
    · rw [toRat_norm _ (by rw [hE]; omega) (by rw [hE]; omega)]
      rw [hS, hE, hF, hM, show 1075 - E = k by omega]
  · rw [dyadic_sub_bits a i j s zs h0 ha hi (by omega)]
    let Q := a * 2^(1074-i)
    have hQ0 : 0 < Q := Nat.mul_pos h0 (Nat.two_pow_pos _)
    have hQ : Q < 2^52 := by
      calc
        Q < 2^(a.log2+1) * 2^(1074-i) :=
          Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos _)
        _ = 2^(a.log2+1+(1074-i)) := (Nat.pow_add _ _ _).symm
        _ ≤ 2^52 := Nat.pow_le_pow_right (by decide) (by omega)
    have hE : F64.toBits (F64.ofBits ((if s then 2^63 else 0) + Q)) / 2^52 % 2048 = 0 := by
      rw [tb_ofBits]
      cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    have hF : F64.toBits (F64.ofBits ((if s then 2^63 else 0) + Q)) % 2^52 = Q := by
      rw [tb_ofBits]
      cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    have hS : F64.signbit (F64.ofBits ((if s then 2^63 else 0) + Q)) = s := by
      simp only [F64.signbit, tb_ofBits]
      cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
        decide_eq_false_iff_not] <;> omega
    have hfin : F64.isfinite (F64.ofBits ((if s then 2^63 else 0) + Q)) = true := by
      simp only [F64.isfinite, F64.exponentField, hE]
      decide
    refine ⟨1074, hi, Nat.le_refl _, hfin, hS, ?_⟩
    rw [toRat_subn _ hE, hF, hS]

theorem scaled_quotient (a i k : Nat) (hik : i ≤ k) :
    a * 2^(k-i) / 2^k = a / 2^i := by
  have hp : 2^k = 2^i * 2^(k-i) := by rw [← Nat.pow_add]; congr 1; omega
  rw [hp]
  exact Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)

theorem away_quotient (a i : Nat) (s : Bool) (hi : 0 < i) :
    (a - a / 2^i * 2^(i-1)) / 2^(i-1) = magnitude a (2^i) s .NearestTiesAway := by
  let H := 2^(i-1)
  let q := a / 2^i
  let r := a % 2^i
  have hp : 2^i = 2 * H := by
    dsimp only [H]
    calc
      2^i = 2^((i-1)+1) := congrArg (fun n : Nat => 2^n) (by omega)
      _ = 2 * 2^(i-1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hHp : 0 < H := Nat.two_pow_pos _
  have hr : r < 2 * H := by
    have ht := Nat.mod_lt a (Nat.two_pow_pos i)
    change r < 2^i at ht
    rwa [hp] at ht
  have hmul : 2^i * q = 2 * (q * H) := by
    rw [hp, Nat.mul_assoc, Nat.mul_comm H q]
  have hsum : a = 2 * (q * H) + r := by
    have ht := Nat.div_add_mod a (2^i)
    change 2^i * q + r = a at ht
    rw [hmul] at ht
    exact ht.symm
  change (a - q * H) / H = q + if decide (2*r ≥ 2^i) then 1 else 0
  by_cases hc : r < H
  · have hinc : decide (2*r ≥ 2^i) = false := by
      simp only [decide_eq_false_iff_not]
      rw [hp]
      omega
    rw [hinc]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
  · have hinc : decide (2*r ≥ 2^i) = true := by
      simp only [decide_eq_true_eq]
      rw [hp]
      omega
    rw [hinc]
    simp only [↓reduceIte]
    apply Nat.div_eq_of_lt_le
    · rw [Nat.add_mul, Nat.one_mul]
      omega
    · rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega

theorem double_small_value (x : F64) (a i : Nat) (h : F64.isfinite x = true)
    (hr : F64.toRat x = (if F64.signbit x then -(a : Int) else (a : Int), 2^i))
    (h0 : 0 < a) (ha : a < 2^53) (hi0 : 0 < i) (hi : i ≤ 1074) :
    ∃ k : Nat, i-1 ≤ k ∧ k ≤ 1074 ∧
      F64.isfinite (F64.mul (F64.ofInt 2) x) = true ∧
      F64.signbit (F64.mul (F64.ofInt 2) x) = F64.signbit x ∧
      F64.toRat (F64.mul (F64.ofInt 2) x) =
        (if F64.signbit x then -((a * 2^(k-(i-1)) : Nat) : Int)
          else ((a * 2^(k-(i-1)) : Nat) : Int), 2^k) := by
  have htwo : F64.toRat (F64.ofInt 2) = ((2^52 : Int), 2^51) := by decide
  have hnum : (2^52 : Int) * (if F64.signbit x then -(a : Int) else (a : Int)) =
      if F64.signbit x then -((a * 2^52 : Nat) : Int) else ((a * 2^52 : Nat) : Int) := by
    cases hs : F64.signbit x <;> simp [Int.natCast_mul, Int.mul_comm, Int.neg_mul]
  have hden : 2^51 * 2^i = 2^((i-1)+52) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [mul_fin _ _ (by decide) (finite_not_nan h) (by decide) (finite_not_inf h),
    htwo, hr]
  rw [hnum, hden]
  exact dyadic_value a (i-1) 52 _ _ h0 ha (by omega)

theorem dyadic_sub_value (x y : F64) (a q i u v : Nat) (s : Bool)
    (hx : F64.isfinite x = true) (hy : F64.isfinite y = true)
    (hrx : F64.toRat x =
      (if s then -((a * 2^(u-i) : Nat) : Int) else ((a * 2^(u-i) : Nat) : Int), 2^u))
    (hry : F64.toRat y =
      (if s then -((q * 2^v : Nat) : Int) else ((q * 2^v : Nat) : Int), 2^v))
    (hu : i ≤ u) (hi : i ≤ 1074) (ha : a < 2^53) (hq : q * 2^i < a) :
    ∃ k : Nat, i ≤ k ∧ k ≤ 1074 ∧ F64.isfinite (F64.sub x y) = true ∧
      F64.signbit (F64.sub x y) = s ∧ F64.toRat (F64.sub x y) =
        (if s then -(((a - q * 2^i) * 2^(k-i) : Nat) : Int)
          else (((a - q * 2^i) * 2^(k-i) : Nat) : Int), 2^k) := by
  let j := u + v - i
  have hji : i+j = u+v := by dsimp only [j]; omega
  have h1 : a * 2^(u-i) * 2^v = a * 2^j := by
    rw [Nat.mul_assoc, ← Nat.pow_add]
    congr 2
    dsimp only [j]
    omega
  have h2 : q * 2^v * 2^u = (q * 2^i) * 2^j := by
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
    congr 2
    omega
  have hdiff : (((a - q * 2^i) * 2^j : Nat) : Int) =
      ((a * 2^j : Nat) : Int) - (((q * 2^i) * 2^j : Nat) : Int) := by
    rw [Nat.sub_mul, Int.natCast_sub (Nat.mul_le_mul_right _ (Nat.le_of_lt hq))]
  have hnum :
      (if s then -((a * 2^(u-i) : Nat) : Int) else ((a * 2^(u-i) : Nat) : Int)) * (2^v : Nat) -
        (if s then -((q * 2^v : Nat) : Int) else ((q * 2^v : Nat) : Int)) * (2^u : Nat) =
      if s then -(((a - q * 2^i) * 2^j : Nat) : Int)
        else (((a - q * 2^i) * 2^j : Nat) : Int) := by
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.neg_mul,
      ← Int.natCast_mul, h1, h2, hdiff] <;> omega
  rw [ProofMisc.sub_finite x y hx hy, hrx, hry]
  rw [hnum, ← Nat.pow_add, ← hji]
  exact dyadic_value (a - q * 2^i) i j s _ (by omega) (by omega) hi

theorem signed_tdiv (a d : Nat) (s : Bool) :
    (if s then -(a : Int) else (a : Int)).tdiv (d : Int) =
      if s then -((a / d : Nat) : Int) else ((a / d : Nat) : Int) := by
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.neg_tdiv,
    Int.natCast_tdiv_eq_ediv, ← Int.natCast_ediv]

theorem eq_of_eq_sign (x y : F64) (heq : F64.eq x y = true)
    (hs : F64.signbit x = F64.signbit y) : x = y := by
  have hx := tb_lt x
  have hy := tb_lt y
  rw [eq_iff] at heq
  apply f64_ext
  rcases heq.2.2 with hb | ⟨hx0, hy0⟩
  · exact hb
  · cases hxs : F64.signbit x
    · have hys : F64.signbit y = false := hs.symm.trans hxs
      rw [signbit_f] at hxs hys
      omega
    · have hys : F64.signbit y = true := hs.symm.trans hxs
      rw [signbit_iff] at hxs hys
      omega

theorem integral_of_trunc_eq (x : F64) (h : F64.isfinite x = true)
    (heq : F64.eq x (F64.trunc x) = true) :
    (F64.toRat x).1 % ((F64.toRat x).2 : Int) = 0 := by
  have ht := trunc_exact x h
  have he := eq_of_eq_sign x (F64.trunc x) heq ht.2.1.symm
  have hrat := ht.2.2
  rw [← he] at hrat
  apply Int.dvd_iff_emod_eq_zero.mp
  exact ⟨_, hrat.trans (Int.mul_comm _ _)⟩

theorem tiesAway_exact (x : F64) (h : F64.isfinite x = true) :
    F64.isfinite (roundF x .NearestTiesAway) = true ∧
      F64.signbit (roundF x .NearestTiesAway) = F64.signbit x ∧
      (F64.toRat (roundF x .NearestTiesAway)).1 =
        exactRound (F64.toRat x).1 (F64.toRat x).2 .NearestTiesAway *
          ((F64.toRat (roundF x .NearestTiesAway)).2 : Int) := by
  by_cases hint : (F64.toRat x).1 % ((F64.toRat x).2 : Int) = 0
  · rw [tiesAway_integral x h hint]
    refine ⟨h, rfl, ?_⟩
    simp only [exactRound, hint, ↓reduceIte]
    exact (Int.ediv_mul_cancel_of_emod_eq_zero hint).symm
  · have hxy : ¬ F64.eq x (F64.trunc x) = true := fun he =>
      hint (integral_of_trunc_eq x h he)
    have hd1 : (F64.toRat x).2 ≠ 1 := by
      intro hd
      apply hint
      rw [hd]
      exact Int.emod_one _
    let a := (F64.toRat x).1.natAbs
    have ha : a < 2^53 := numerator_lt x h hd1
    have ha0 : 0 < a := by
      apply Nat.pos_iff_ne_zero.mpr
      intro hz
      have hn : (F64.toRat x).1 = 0 := Int.natAbs_eq_zero.mp hz
      apply hint
      rw [hn, Int.zero_emod]
    obtain ⟨i, hi, hden⟩ := ProofMisc.finite_den_pow x h
    have hi0 : 0 < i := by
      by_cases hz : i = 0
      · rw [hz, Nat.pow_zero] at hden
        exact False.elim (hd1 hden)
      · exact Nat.pos_iff_ne_zero.mpr hz
    have hr : F64.toRat x = (if F64.signbit x then -(a : Int) else (a : Int), 2^i) :=
      Prod.ext (toRat_signed x h) hden
    let q := a / 2^i
    have hp : 2^i = 2 * 2^(i-1) := by
      calc
        2^i = 2^((i-1)+1) := congrArg (fun n : Nat => 2^n) (by omega)
        _ = 2 * 2^(i-1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hqmul : q * 2^i = 2 * (q * 2^(i-1)) := by
      rw [hp, ← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
    have hq : q * 2^(i-1) < a := by
      have hdiv := Nat.div_mul_le_self a (2^i)
      change q * 2^i ≤ a at hdiv
      rw [hqmul] at hdiv
      omega
    obtain ⟨u, hu, hu1, h2fin, h2s, h2r⟩ :=
      double_small_value x a i h hr ha0 ha hi0 hi
    have hyt := trunc_exact x h
    obtain ⟨v, hv, hvden⟩ := ProofMisc.finite_den_pow (F64.trunc x) hyt.1
    have hyr : F64.toRat (F64.trunc x) =
        (if F64.signbit x then -((q * 2^v : Nat) : Int)
          else ((q * 2^v : Nat) : Int), 2^v) := by
      apply Prod.ext
      · have hh := (ProofMisc.trunc_small_value x a i h hr ha).2
        rw [hvden] at hh
        rw [hh]
        cases hs : F64.signbit x <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Int.neg_mul, q]
      · exact hvden
    obtain ⟨k, hk, hk1, hzfin, hzs, hzr⟩ :=
      dyadic_sub_value (F64.mul (F64.ofInt 2) x) (F64.trunc x) a q (i-1) u v
        (F64.signbit x) h2fin hyt.1 h2r hyr hu (by omega) ha hq
    let z := F64.sub (F64.mul (F64.ofInt 2) x) (F64.trunc x)
    have hz := trunc_exact z hzfin
    have hv : (F64.toRat z).1.tdiv ((F64.toRat z).2 : Int) =
        if F64.signbit x then -(magnitude a (2^i) (F64.signbit x) .NearestTiesAway : Int)
        else (magnitude a (2^i) (F64.signbit x) .NearestTiesAway : Int) := by
      rw [hzr]
      rw [signed_tdiv, scaled_quotient _ (i-1) k hk,
        away_quotient a i (F64.signbit x) hi0]
    have hex : exactRound (F64.toRat x).1 (F64.toRat x).2 .NearestTiesAway =
        if F64.signbit x then -(magnitude a (2^i) (F64.signbit x) .NearestTiesAway : Int)
        else (magnitude a (2^i) (F64.signbit x) .NearestTiesAway : Int) := by
      rw [hr]
      exact exactRound_signed a (2^i) _ _ (Nat.two_pow_pos _)
    have hform : roundF x .NearestTiesAway = F64.trunc z := by
      change (if F64.eq x (F64.trunc x) then _ else _) = _
      rw [ite_f hxy]
      rfl
    rw [hform]
    refine ⟨hz.1, hz.2.1.trans hzs, ?_⟩
    calc
      _ = (F64.toRat z).1.tdiv ((F64.toRat z).2 : Int) *
          ((F64.toRat (F64.trunc z)).2 : Int) := hz.2.2
      _ = _ := by rw [hv, hex]

theorem roundF_exact_except_tiesUp (x : F64) (m : Mode)
    (hm : m ≠ .NearestTiesUp) (h : F64.isfinite x = true) :
    F64.isfinite (roundF x m) = true ∧
      F64.signbit (roundF x m) = F64.signbit x ∧
      (F64.toRat (roundF x m)).1 =
        exactRound (F64.toRat x).1 (F64.toRat x).2 m *
          ((F64.toRat (roundF x m)).2 : Int) := by
  by_cases ha : m = .NearestTiesAway
  · subst m
    exact tiesAway_exact x h
  · exact roundF_exact x m ⟨ha, hm⟩ h


end ProofRound

end JuliaLean.Derived.Topic10.Group1.Scalar

end
