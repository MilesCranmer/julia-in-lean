import JuliaLean.Proofs.base.complex.ieee.specifications
import JuliaLean.Proofs.base.complex.ieee.ties_up_quantization

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

section

set_option linter.unusedSimpArgs false

-- RoundingTargetPart
namespace JuliaLean.Derived.Topic10.Group1.Scalar
open JuliaLean JuliaLean.Float
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false

theorem or_split {i a b c d : Nat} (hb : b < 2^i) (hd : d < 2^i) :
    (2^i*a + b) ||| (2^i*c + d) = 2^i*(a ||| c) + (b ||| d) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul_add _ hd,
    Nat.testBit_two_pow_mul_add _ (Nat.or_lt_two_pow hb hd)]
  split <;> simp [Nat.testBit_or]

namespace ProofRoundInt

def quiet (x : F64) : F64 :=
  if F64.fraction x < 2^51 then F64.ofBits (F64.toBits x + 2^51) else x

theorem quiet_nan (x : F64) (hx : F64.isnan x = true) : F64.isnan (quiet x) = true := by
  have ht := tb_lt x
  have hn := (isnan_iff x).mp hx
  unfold quiet
  split
  · rw [isnan_iff, tb_ofBits]
    simp only [F64.fraction] at *
    omega
  · exact hx

theorem nan_add_left (x y : F64) (hx : F64.isnan x = true) :
    F64.isnan (F64.add x y) = true := by
  change F64.isnan (if F64.isnan x then quiet x else _) = true
  simp only [hx, ↓reduceIte]
  exact quiet_nan x hx

theorem nan_sub_left (x y : F64) (hx : F64.isnan x = true) :
    F64.isnan (F64.sub x y) = true := by
  change F64.isnan (if F64.isnan x then quiet x else _) = true
  simp only [hx, ↓reduceIte]
  exact quiet_nan x hx

theorem nan_mul_right (x y : F64) (hy : F64.isnan y = true) :
    F64.isnan (F64.mul x y) = true := by
  change F64.isnan (if F64.isnan x then quiet x else if F64.isnan y then quiet y else _) = true
  cases hx : F64.isnan x
  · simp only [hy, Bool.false_eq_true, ↓reduceIte]
    exact quiet_nan y hy
  · simp only [↓reduceIte]
    exact quiet_nan x hx

theorem quiet_or_nan (x : F64) (hx : F64.isnan x = true) :
    F64.isnan (F64.ofBits (Nat.lor (F64.toBits x) 0x0008000000000000)) = true := by
  have ht := tb_lt x
  have hn := (isnan_iff x).mp hx
  have hf : F64.toBits x % 2^52 < 2^52 := Nat.mod_lt _ (by decide)
  have hb : 0x0008000000000000 < 2^52 := by decide
  have hf' : Nat.lor (F64.toBits x % 2^52) 0x0008000000000000 < 2^52 :=
    Nat.or_lt_two_pow hf hb
  have hne : Nat.lor (F64.toBits x % 2^52) 0x0008000000000000 ≠ 0 := by
    simp
  have hor : Nat.lor (F64.toBits x) 0x0008000000000000 =
      2^52 * (F64.toBits x / 2^52) + Nat.lor (F64.toBits x % 2^52) 0x0008000000000000 := by
    change (F64.toBits x ||| 0x0008000000000000) =
      2^52 * (F64.toBits x / 2^52) + (F64.toBits x % 2^52 ||| 0x0008000000000000)
    have h := or_split (a := F64.toBits x / 2^52) (c := 0) hf hb
    simpa only [Nat.mul_zero, Nat.zero_add, Nat.or_zero,
      Nat.div_add_mod] using h
  rw [isnan_iff, tb_ofBits, hor]
  omega

theorem round_simple_nan (x : F64) (m : Rounding) (hm : m ≠ .RoundNearestTiesAway)
    (hx : F64.isnan x = true) : F64.isnan (F64.round x m) = true := by
  cases m <;> first
  | exact False.elim (hm rfl)
  | (change F64.isnan
      (if F64.isnan x then F64.ofBits (Nat.lor (F64.toBits x) 0x0008000000000000) else _) = true
     simp only [hx, ↓reduceIte]
     exact quiet_or_nan x hx)

theorem trunc_nan (x : F64) (hx : F64.isnan x = true) :
    F64.isnan (F64.trunc x) = true :=
  round_simple_nan x .RoundToZero (by decide) hx

theorem copysign_nan (x y : F64) (hx : F64.isnan x = true) :
    F64.isnan (copysign x y) = true := by
  have ht := tb_lt x
  have ht' := tb_lt (copysign x y)
  have hn := (isnan_iff x).mp hx
  have ha := congrArg F64.toBits (copysignFloatSpec_proven x y).2
  simp only [tb_abs] at ha
  rw [isnan_iff]
  omega

theorem roundF_nan (x : F64) (m : Mode) (hx : F64.isnan x = true) :
    F64.isnan (roundF x m) = true := by
  cases m with
  | Nearest => exact round_simple_nan x .RoundNearest (by decide) hx
  | ToZero => exact round_simple_nan x .RoundToZero (by decide) hx
  | Up => exact round_simple_nan x .RoundUp (by decide) hx
  | Down => exact round_simple_nan x .RoundDown (by decide) hx
  | FromZero =>
    simp only [roundF]
    split
    · exact round_simple_nan x .RoundDown (by decide) hx
    · exact round_simple_nan x .RoundUp (by decide) hx
  | NearestTiesAway =>
    change F64.isnan (if F64.eq x (F64.trunc x) then F64.trunc x
      else F64.trunc (F64.sub (F64.mul (F64.ofInt 2) x) (F64.trunc x))) = true
    have heq : F64.eq x (F64.trunc x) = false := by simp [F64.eq, hx]
    simp only [heq, Bool.false_eq_true, ↓reduceIte]
    apply trunc_nan
    exact nan_sub_left _ _ (nan_mul_right _ x hx)
  | NearestTiesUp =>
    simp only [roundF]
    apply copysign_nan
    apply round_simple_nan _ .RoundDown (by decide)
    apply nan_add_left
    exact nan_add_left x _ hx

theorem roundF_inf (s : Bool) (m : Mode) : roundF (F64.inf s) m = F64.inf s := by
  cases s <;> cases m <;> decide

end ProofRoundInt
end JuliaLean.Derived.Topic10.Group1.Scalar

namespace JuliaLean.Derived.Topic10.Group1
open JuliaLean JuliaLean.Float JuliaLean.base.complex
open JuliaLean.base.complex.Models1Group19
open JuliaLean.Proofs.base.complex.Models1Group19

theorem rootNearIntegralBound (n d k : Int) (hd : 0 < d)
    (hl : -d ≤ 2*(k*d-n)) (hu : 2*(k*d-n) ≤ d) :
    NearestIntegral n d k := by
  intro j
  unfold IntegralDistance
  rcases Int.lt_trichotomy j k with h | h | h
  · have hm := Int.mul_le_mul_of_nonneg_right (show j+1 ≤ k by omega) (Int.le_of_lt hd)
    rw [Int.add_mul, Int.one_mul] at hm
    omega
  · subst j
    exact Int.le_refl _
  · have hm := Int.mul_le_mul_of_nonneg_right (show k+1 ≤ j by omega) (Int.le_of_lt hd)
    rw [Int.add_mul, Int.one_mul] at hm
    omega

theorem rootNearIntegralTie (n d k j : Int) (hd : 0 < d)
    (hl : -d ≤ 2*(k*d-n)) (hu : 2*(k*d-n) ≤ d)
    (hj : j ≠ k) (he : IntegralDistance n d k = IntegralDistance n d j) :
    (2*(k*d-n) = d ∧ j = k-1) ∨ (2*(k*d-n) = -d ∧ j = k+1) := by
  unfold IntegralDistance at he
  rcases Int.lt_trichotomy j k with h | h | h
  · have hm := Int.mul_le_mul_of_nonneg_right (show j+1 ≤ k by omega) (Int.le_of_lt hd)
    rw [Int.add_mul, Int.one_mul] at hm
    have hdelta : 2*(k*d-n) = d := by omega
    left
    refine ⟨hdelta, ?_⟩
    have hprod : (j+1)*d = k*d := by rw [Int.add_mul, Int.one_mul]; omega
    have hjk : j+1=k := (Int.mul_eq_mul_right_iff (by omega : d ≠ 0)).mp hprod
    omega
  · exact False.elim (hj h)
  · have hm := Int.mul_le_mul_of_nonneg_right (show k+1 ≤ j by omega) (Int.le_of_lt hd)
    rw [Int.add_mul, Int.one_mul] at hm
    have hdelta : 2*(k*d-n) = -d := by omega
    right
    refine ⟨hdelta, ?_⟩
    have hprod : (k+1)*d = j*d := by rw [Int.add_mul, Int.one_mul]; omega
    have hjk : k+1=j := (Int.mul_eq_mul_right_iff (by omega : d ≠ 0)).mp hprod
    omega

def rootRoundingMode : StandardRounding → Scalar.Mode
  | .primitive .RoundNearest => .Nearest
  | .primitive .RoundNearestTiesAway => .NearestTiesAway
  | .primitive .RoundToZero => .ToZero
  | .primitive .RoundDown => .Down
  | .primitive .RoundUp => .Up
  | .fromZero => .FromZero
  | .nearestTiesUp => .NearestTiesUp

theorem rootNearestEvenRule (n d k : Int) (hd : 0 < d)
    (hl : -d ≤ 2*(k*d-n)) (hu : 2*(k*d-n) ≤ d)
    (ht : 2*(k*d-n) = d ∨ 2*(k*d-n) = -d → k % 2 = 0) :
    IntegralRoundingRule (.primitive .RoundNearest) n d k := by
  refine ⟨rootNearIntegralBound n d k hd hl hu, ?_⟩
  intro j hj he
  rcases rootNearIntegralTie n d k j hd hl hu hj he with ⟨he, _⟩ | ⟨he, _⟩
  · exact ht (Or.inl he)
  · exact ht (Or.inr he)

theorem rootNearestAwayRule (n d k : Int) (hd : 0 < d)
    (hl : -d ≤ 2*(k*d-n)) (hu : 2*(k*d-n) ≤ d)
    (hp : 2*(k*d-n) = d → 0 < k)
    (hn : 2*(k*d-n) = -d → k < 0) :
    IntegralRoundingRule (.primitive .RoundNearestTiesAway) n d k := by
  refine ⟨rootNearIntegralBound n d k hd hl hu, ?_⟩
  intro j he
  by_cases hj : j = k
  · subst j
    exact Nat.le_refl _
  · rcases rootNearIntegralTie n d k j hd hl hu hj he with ⟨he, hj⟩ | ⟨he, hj⟩
    · have hs := hp he
      omega
    · have hs := hn he
      omega

theorem rootNearestUpRule (n d k : Int) (hd : 0 < d)
    (hl : -d < 2*(k*d-n)) (hu : 2*(k*d-n) ≤ d) :
    IntegralRoundingRule .nearestTiesUp n d k := by
  refine ⟨rootNearIntegralBound n d k hd (by omega) hu, ?_⟩
  intro j he
  by_cases hj : j = k
  · omega
  · have ht := rootNearIntegralTie n d k j hd (by omega) hu hj he
    omega

theorem rootExactRoundRule (m : StandardRounding) (n : Int) (d : Nat) (hd : 0 < d) :
    IntegralRoundingRule m n d (Scalar.exactRound n d (rootRoundingMode m)) := by
  have hdi : (0 : Int) < (d : Int) := Int.natCast_pos.mpr hd
  have hr0 := Int.emod_nonneg n (by omega : (d : Int) ≠ 0)
  have hr1 := Int.emod_lt_of_pos n hdi
  have hn := Int.emod_add_ediv_mul n (d : Int)
  have hqneg : n < 0 → n/(d : Int) < 0 := by
    intro hnneg
    by_cases hq : n/(d : Int) < 0
    · exact hq
    · have hmul := Int.mul_nonneg (show 0 ≤ n/(d : Int) by omega) (Int.le_of_lt hdi)
      omega
  have hqpos : 0 ≤ n → 0 ≤ n/(d : Int) := by
    intro hnpos
    exact Int.ediv_nonneg hnpos (Int.le_of_lt hdi)
  cases m with
  | primitive p =>
    cases p with
    | RoundDown =>
      simp only [rootRoundingMode, Scalar.exactRound, IntegralRoundingRule]
      split <;> simp only [Int.add_mul, Int.one_mul] <;> omega
    | RoundUp =>
      simp only [rootRoundingMode, Scalar.exactRound, IntegralRoundingRule]
      split <;> simp only [Int.add_mul, Int.sub_mul, Int.one_mul] <;> omega
    | RoundToZero =>
      simp only [rootRoundingMode, Scalar.exactRound, IntegralRoundingRule]
      split <;> split <;> simp only [Int.add_mul, Int.sub_mul, Int.one_mul] <;> omega
    | RoundNearest =>
      simp only [rootRoundingMode, Scalar.exactRound]
      split
      · apply rootNearestEvenRule _ _ _ hdi <;> omega
      · split
        · apply rootNearestEvenRule _ _ _ hdi <;> omega
        · split
          · apply rootNearestEvenRule _ _ _ hdi <;>
              simp only [Int.add_mul, Int.one_mul] <;> omega
          · split
            · apply rootNearestEvenRule _ _ _ hdi <;> omega
            · apply rootNearestEvenRule _ _ _ hdi <;>
                simp only [Int.add_mul, Int.one_mul] <;> omega
    | RoundNearestTiesAway =>
      simp only [rootRoundingMode, Scalar.exactRound]
      split
      · apply rootNearestAwayRule _ _ _ hdi <;> omega
      · split
        · apply rootNearestAwayRule _ _ _ hdi <;> omega
        · split
          · apply rootNearestAwayRule _ _ _ hdi <;>
              simp only [Int.add_mul, Int.one_mul] <;> omega
          · split
            · have hq := hqneg (by assumption)
              apply rootNearestAwayRule _ _ _ hdi <;> omega
            · have hq := hqpos (by omega)
              apply rootNearestAwayRule _ _ _ hdi <;>
                simp only [Int.add_mul, Int.one_mul] <;> omega
  | fromZero =>
    simp only [rootRoundingMode, Scalar.exactRound, IntegralRoundingRule]
    split <;> split <;> simp only [Int.add_mul, Int.sub_mul, Int.one_mul] <;> omega
  | nearestTiesUp =>
    simp only [rootRoundingMode, Scalar.exactRound]
    split
    · apply rootNearestUpRule _ _ _ hdi <;> omega
    · split
      · apply rootNearestUpRule _ _ _ hdi <;> omega
      · apply rootNearestUpRule _ _ _ hdi <;>
          simp only [Int.add_mul, Int.one_mul] <;> omega

theorem rootRoundScalarBridge (x : F64) (m : StandardRounding) :
    roundScalarF64 x m = Scalar.roundF x (rootRoundingMode m) := by
  cases m with
  | primitive p => cases p <;> rfl
  | fromZero => rfl
  | nearestTiesUp =>
    exact (Scalar.ProofsBits.copysign_eq_Fl64 _ _).symm

theorem rootRoundingObservation (x : F64) (m : StandardRounding) :
    IntegralFloatObservation m x (roundScalarF64 x m) := by
  rw [rootRoundScalarBridge]
  refine ⟨?_, ?_, ?_⟩
  · intro hx
    exact (Scalar.ProofsBits.isnan_iff _).mp
      (Scalar.ProofRoundInt.roundF_nan x _ ((Scalar.ProofsBits.isnan_iff _).mpr hx))
  · intro hx
    have hi : F64.isinf x = true := (Scalar.ProofsBits.isinf_iff _).mpr hx
    obtain ⟨s, rfl⟩ := Scalar.ProofsBits.inf_of_isinf x hi
    exact Scalar.ProofRoundInt.roundF_inf s _
  · intro hx
    obtain ⟨hf, hs, hr⟩ := Scalar.roundModesExact_proven x (rootRoundingMode m) hx
    refine ⟨hf, hs, Scalar.exactRound (F64.toRat x).1 (F64.toRat x).2
      (rootRoundingMode m), hr, ?_⟩
    exact rootExactRoundRule m _ _ (Scalar.ProofsBits.toRat_den_pos x hx)

theorem Models1G19ComplexRoundingModes_proven :
    JuliaLean.Proofs.base.complex.Models1Group19.ComplexRoundingModes := by
  intro z rr ri
  exact ⟨rootRoundingObservation z.re rr, rootRoundingObservation z.im ri,
    rootRoundingObservation z.re (.primitive .RoundNearest),
    rootRoundingObservation z.im (.primitive .RoundNearest),
    rootRoundingObservation z.re rr, rootRoundingObservation z.im rr⟩

end JuliaLean.Derived.Topic10.Group1

end
