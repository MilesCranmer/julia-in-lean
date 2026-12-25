import JuliaLean.Proofs.base.complex.ieee.rounding_modes

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

section

set_option linter.unusedSimpArgs false

namespace JuliaLean.Derived.Topic10.Group1.Scalar

open JuliaLean JuliaLean.Float
open JuliaLean.Derived.Topic10.Group1.Scalar.ProofsBits

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false

namespace ProofRound

theorem tiesUp_boundary_value :
    F64.toRat (F64.ofBits 0xc330000000000000) = (-(2^52 : Int), 1) := by decide

theorem tiesUp_boundary_add :
    F64.add
      (F64.add (F64.ofBits 0xc330000000000000)
        (F64.sub (F64.ofBits 0x3fd0000000000000) (F64.eps (F64.ofBits 0x3fe0000000000000))))
      (F64.add (F64.ofBits 0x3fd0000000000000) (F64.eps (F64.ofBits 0x3fe0000000000000))) =
      F64.ofBits 0xc32fffffffffffff := by decide

theorem tiesUp_boundary_round :
    roundF (F64.ofBits 0xc330000000000000) .NearestTiesUp =
      F64.ofBits 0xc330000000000000 := by decide

theorem exactRound_tiesUp_floor (n : Int) (d : Nat) (hd : 0 < d) :
    exactRound n d .NearestTiesUp = (2*n + (d : Int)) / (2*(d : Int)) := by
  have hrem0 := Int.emod_nonneg n (by omega : (d : Int) ≠ 0)
  have hrem1 := Int.emod_lt_of_pos n (by omega : (0 : Int) < d)
  have hdiv := Int.mul_ediv_add_emod n (d : Int)
  rw [Int.mul_comm (d : Int) (n / (d : Int))] at hdiv
  have hscale : (n / (d : Int)) * (2*(d : Int)) =
      2 * ((n / (d : Int)) * (d : Int)) := by
    rw [← Int.mul_assoc, Int.mul_comm (n / (d : Int)) 2, Int.mul_assoc]
  by_cases hr : n % (d : Int) = 0
  · simp only [exactRound, hr, ↓reduceIte]
    symm
    apply (Int.ediv_eq_iff_of_pos (by omega : (0 : Int) < 2*(d : Int))).mpr
    simp only [hscale]
    omega
  · simp only [exactRound, hr, ↓reduceIte]
    split
    all_goals
      symm
      apply (Int.ediv_eq_iff_of_pos (by omega : (0 : Int) < 2*(d : Int))).mpr
      simp only [Int.add_mul, Int.one_mul, hscale]
      omega

theorem copysign_fields (x y : F64) :
    F64.exponentField (copysign x y) = F64.exponentField x ∧
      F64.fraction (copysign x y) = F64.fraction x := by
  have hx := tb_lt x
  have hy := tb_lt y
  simp only [copysign, F64.exponentField, F64.fraction, tb_ofBits]
  cases hs : F64.signbit y <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> omega

theorem copysign_finite (x y : F64) :
    F64.isfinite (copysign x y) = F64.isfinite x := by
  simp only [F64.isfinite, (copysign_fields x y).1]

theorem toRat_copysign (x y : F64) :
    F64.toRat (copysign x y) =
      (if F64.signbit y then -((F64.toRat x).1.natAbs : Int)
        else ((F64.toRat x).1.natAbs : Int), (F64.toRat x).2) := by
  simp only [F64.toRat, copysign_finite, (copysign_fields x y).1,
    (copysign_fields x y).2, (copysignFloatSpec_proven x y).1]
  cases hf : F64.isfinite x <;> cases hx : F64.signbit x <;> cases hy : F64.signbit y <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, Int.natAbs_zero, Int.natCast_zero, Int.neg_zero]
  all_goals repeat' split
  all_goals simp_all only [Int.natAbs_neg, Int.natAbs_natCast,
    Int.natAbs_mul, Int.natCast_mul, Int.neg_mul]

theorem tiesUp_c1 :
    F64.sub (F64.ofBits 0x3fd0000000000000) (F64.eps (F64.ofBits 0x3fe0000000000000)) =
      F64.ofBits 0x3fcffffffffffffc := by decide

theorem tiesUp_c2 :
    F64.add (F64.ofBits 0x3fd0000000000000) (F64.eps (F64.ofBits 0x3fe0000000000000)) =
      F64.ofBits 0x3fd0000000000002 := by decide

def tiesUpSum (x : F64) : F64 :=
  F64.add (F64.add x (F64.ofBits 0x3fcffffffffffffc)) (F64.ofBits 0x3fd0000000000002)

theorem roundF_tiesUp_form (x : F64) :
    roundF x .NearestTiesUp = copysign (F64.floor (tiesUpSum x)) x := by
  simp only [roundF, tiesUp_c1, tiesUp_c2, tiesUpSum]

theorem tiesUp_exact_of_sum_floor (x : F64) (hx : F64.isfinite x = true)
    (hb : F64.isfinite (tiesUpSum x) = true)
    (hfloor : (F64.toRat (tiesUpSum x)).1 / ((F64.toRat (tiesUpSum x)).2 : Int) =
      exactRound (F64.toRat x).1 (F64.toRat x).2 .NearestTiesUp) :
    F64.isfinite (roundF x .NearestTiesUp) = true ∧
      F64.signbit (roundF x .NearestTiesUp) = F64.signbit x ∧
      (F64.toRat (roundF x .NearestTiesUp)).1 =
        exactRound (F64.toRat x).1 (F64.toRat x).2 .NearestTiesUp *
          ((F64.toRat (roundF x .NearestTiesUp)).2 : Int) := by
  have hy := roundF_exact (tiesUpSum x) .Down (by decide) hb
  have hdown : exactRound (F64.toRat (tiesUpSum x)).1
      (F64.toRat (tiesUpSum x)).2 .Down =
        (F64.toRat (tiesUpSum x)).1 / ((F64.toRat (tiesUpSum x)).2 : Int) := by
    simp only [exactRound]
    split <;> rfl
  have hyr : (F64.toRat (F64.floor (tiesUpSum x))).1 =
      exactRound (F64.toRat x).1 (F64.toRat x).2 .NearestTiesUp *
        ((F64.toRat (F64.floor (tiesUpSum x))).2 : Int) := by
    simpa only [roundF, F64.floor, hdown, hfloor] using hy.2.2
  have hm : exactRound (F64.toRat x).1 (F64.toRat x).2 .NearestTiesUp =
      if F64.signbit x then
        -(magnitude (F64.toRat x).1.natAbs (F64.toRat x).2 (F64.signbit x) .NearestTiesUp : Int)
      else (magnitude (F64.toRat x).1.natAbs (F64.toRat x).2 (F64.signbit x) .NearestTiesUp : Int) := by
    calc
      _ = exactRound
          (if F64.signbit x then -((F64.toRat x).1.natAbs : Int)
            else ((F64.toRat x).1.natAbs : Int)) (F64.toRat x).2 .NearestTiesUp :=
        congrArg (fun n => exactRound n (F64.toRat x).2 .NearestTiesUp) (toRat_signed x hx)
      _ = _ := exactRound_signed _ _ _ _ (toRat_den_pos x hx)
  rw [roundF_tiesUp_form]
  refine ⟨?_, (copysignFloatSpec_proven _ _).1, ?_⟩
  · rw [copysign_finite]
    exact hy.1
  · rw [toRat_copysign]
    rw [hyr, hm]
    cases hs : F64.signbit x <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_mul, Int.natAbs_neg,
        Int.natAbs_natCast, Int.natCast_mul, Int.neg_mul]

theorem rq_near_upper (q d r : Nat) (hd : 0 < d) (hr : 2*r < d) :
    rq (q*d+r) d = q := by
  have hr0 : r < d := by omega
  have hq : (q*d+r) / d = q :=
    Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
  have hm : (q*d+r) % d = r := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr0]
  simp [rq, hq, hm, show ¬(2*r > d) by omega, show 2*r ≠ d by omega]

theorem rq_near_lower (q d r : Nat) (hq : 0 < q) (hd : 0 < d) (hr : 2*r < d) :
    rq (q*d-r) d = q := by
  by_cases hr0 : r = 0
  · rw [hr0, Nat.sub_zero, rq_exact _ _ hd (Nat.mul_mod_left _ _),
      Nat.mul_div_cancel _ hd]
  · have hr1 : r < d := by omega
    have hqd : d ≤ q*d := by
      have hh := Nat.mul_le_mul_right d (by omega : 1 ≤ q)
      simpa only [Nat.one_mul] using hh
    have hn : q*d-r = (q-1)*d + (d-r) := by
      rw [Nat.sub_mul, Nat.one_mul]
      omega
    have hdiv : ((q-1)*d + (d-r)) / d = q-1 :=
      Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have hmod : ((q-1)*d + (d-r)) % d = d-r := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hn]
    have hinc : d < 2*(d-r) := by omega
    simp [rq, hdiv, hmod, hinc]
    omega

theorem add_finite (x y : F64) (hx : F64.isfinite x = true)
    (hy : F64.isfinite y = true) :
    F64.add x y = F64.roundRat
      ((F64.toRat x).1 * ((F64.toRat y).2 : Int) +
        (F64.toRat y).1 * ((F64.toRat x).2 : Int))
      ((F64.toRat x).2 * (F64.toRat y).2) (F64.signbit x && F64.signbit y) := by
  simp only [F64.add, finite_not_nan hx, finite_not_nan hy,
    finite_not_inf hx, finite_not_inf hy, Bool.false_eq_true, ↓reduceIte]

theorem roundRat_quarter_grid (n : Int) (d : Nat) (zs : Bool)
    (hn : n ≠ 0) (hd : 3 ≤ d) (hlog : n.natAbs.log2 = d-3) :
    F64.roundRat n (2^d) zs =
      pk (decide (n < 0)) (rq (n.natAbs*2^55) (2^d)) (-55) := by
  have hp : 0 < n.natAbs := by omega
  have hfl : fl2 n.natAbs (2^d) = -3 := by
    calc
      _ = fl2 (n.natAbs*2^0) (2^d) := by rw [Nat.pow_zero, Nat.mul_one]
      _ = (((n.natAbs.log2+0 : Nat) : Int)-(d : Int)) := fl2_pow n.natAbs 0 d hp
      _ = _ := by rw [hlog]; omega
  have hd0 : ¬(2^d == 0) = true := by
    simp only [beq_iff_eq]
    exact Nat.ne_of_gt (Nat.two_pow_pos _)
  have hn0 : ¬(n == 0) = true := by simpa only [beq_iff_eq] using hn
  rw [roundRat_eq, ite_f hd0, ite_f hn0, hfl,
    ite_f (by decide : ¬((-3 : Int) ≥ 1024)),
    ite_f (by decide : ¬((-3 : Int) < -1075)),
    show max ((-3 : Int)-52) (-1074) = -55 by decide,
    ite_f (by decide : ¬((-55 : Int) ≥ 0))]
  rfl

theorem quarter_add_grid (a i : Nat) (s zs : Bool)
    (ha : a < 2^53) (hi : 106 ≤ i) :
    F64.roundRat
      ((if s then -(a : Int) else (a : Int)) * ((2^55 : Nat) : Int) +
        ((2^53-4 : Nat) : Int) * ((2^i : Nat) : Int)) (2^(i+55)) zs =
      pk false (if s then
        rq ((2^53-4)*2^(i+55)-a*2^110) (2^(i+55))
      else rq ((2^53-4)*2^(i+55)+a*2^110) (2^(i+55))) (-55) := by
  let M := 2^53-4
  have hMdef : M = 2^53-4 := rfl
  rw [← hMdef]
  clear_value M
  let P := 2^(i-55)
  let N := if s then M*P-a else M*P+a
  have hP : 2^51 ≤ P := Nat.pow_le_pow_right (by decide) (by omega)
  have haP : a < 4*P := by omega
  have hML : 2^52*P+4*P ≤ M*P := by
    have hh := Nat.mul_le_mul_right P (by omega : 2^52+4 ≤ M)
    simpa only [Nat.add_mul] using hh
  have hMU : M*P+4*P = 2^53*P := by rw [← Nat.add_mul, show M+4 = 2^53 by omega]
  have hMP : a ≤ M*P := by omega
  have hlow : 2^(i-3) ≤ N := by
    have hp : 2^(i-3) = 2^52 * P := by
      dsimp only [P]
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hp]
    dsimp only [N]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hupp : N < 2^((i-3)+1) := by
    have hp : 2^((i-3)+1) = 2^53 * P := by
      dsimp only [P]
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hp]
    dsimp only [N]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hN0 : 0 < N := by have := Nat.two_pow_pos (i-3); omega
  have hlog : N.log2 = i-3 := by
    have hne : N ≠ 0 := by omega
    have h1 := (Nat.log2_lt hne).mpr hupp
    have h2 : ¬ N.log2 < i-3 := fun hh =>
      absurd hlow (Nat.not_le.mpr ((Nat.log2_lt hne).mp hh))
    omega
  have hpi : 2^i = P * 2^55 := by
    dsimp only [P]
    rw [← Nat.pow_add]
    congr 1
    omega
  have hnum :
      (if s then -(a : Int) else (a : Int)) * ((2^55 : Nat) : Int) +
        (M : Int) * ((2^i : Nat) : Int) = ((N * 2^55 : Nat) : Int) := by
    rw [hpi]
    cases s <;>
      simp only [N, Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Int.natCast_add,
        Int.natCast_sub hMP, Int.add_mul, Int.neg_mul,
        Int.mul_assoc, Int.sub_eq_add_neg, Int.add_comm]
  let D := 2^(i+55)
  let R := a * 2^110
  have hPD : P * 2^110 = D := by
    dsimp only [P, D]
    rw [← Nat.pow_add]
    congr 1
    omega
  have hscaled : N * 2^55 * 2^55 = if s then M*D-R else M*D+R := by
    rw [Nat.mul_assoc, show (2^55 : Nat) * 2^55 = 2^110 by decide]
    cases s <;>
      simp only [N, Bool.false_eq_true, ↓reduceIte, Nat.add_mul, Nat.sub_mul,
        Nat.mul_assoc, hPD, R]
  have hn : ((N*2^55 : Nat) : Int) ≠ 0 := by
    have hh := Nat.mul_pos hN0 (Nat.two_pow_pos 55)
    omega
  have hs : decide (((N*2^55 : Nat) : Int) < 0) = false := by
    simp only [decide_eq_false_iff_not]
    omega
  have hlogI : (((N*2^55 : Nat) : Int).natAbs).log2 = (i+55)-3 := by
    rw [Int.natAbs_natCast, log2_mul_pow 55 hN0, hlog]
    omega
  have hq : rq (((N*2^55 : Nat) : Int).natAbs*2^55) (2^(i+55)) =
      if s then rq (M*2^(i+55)-a*2^110) (2^(i+55))
        else rq (M*2^(i+55)+a*2^110) (2^(i+55)) := by
    rw [Int.natAbs_natCast, hscaled]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, D, R]
  calc
    _ = F64.roundRat ((N*2^55 : Nat) : Int) (2^(i+55)) zs := by rw [hnum]
    _ = pk (decide (((N*2^55 : Nat) : Int) < 0))
        (rq (((N*2^55 : Nat) : Int).natAbs*2^55) (2^(i+55))) (-55) :=
      roundRat_quarter_grid _ _ zs hn (by omega) hlogI
    _ = _ := by rw [hs, hq]

theorem roundRat_tiny_add_c1 (a i : Nat) (s zs : Bool)
    (ha : a < 2^53) (hi : 109 ≤ i) :
    F64.roundRat
      ((if s then -(a : Int) else (a : Int)) * ((2^55 : Nat) : Int) +
        ((2^53-4 : Nat) : Int) * ((2^i : Nat) : Int)) (2^(i+55)) zs =
      F64.ofBits 0x3fcffffffffffffc := by
  let M := 2^53-4
  let D := 2^(i+55)
  let R := a*2^110
  have hR : 2*R < D := by
    have hh := Nat.mul_lt_mul_of_pos_right (by omega : 2*a < 2^54) (Nat.two_pow_pos 110)
    rw [Nat.mul_assoc, ← Nat.pow_add] at hh
    have hd : 2^164 ≤ 2^(i+55) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [R, D]
    omega
  rw [quarter_add_grid a i s zs ha (by omega)]
  change pk false (if s then rq (M*D-R) D else rq (M*D+R) D) (-55) = _
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [rq_near_upper M D R (Nat.two_pow_pos _) hR]
    decide
  · simp only [↓reduceIte]
    rw [rq_near_lower M D R (by decide) (Nat.two_pow_pos _) hR]
    decide

theorem tiny_add_c1 (x : F64) (a i : Nat) (hx : F64.isfinite x = true)
    (hr : F64.toRat x = (if F64.signbit x then -(a : Int) else (a : Int), 2^i))
    (ha : a < 2^53) (hi : 109 ≤ i) :
    F64.add x (F64.ofBits 0x3fcffffffffffffc) = F64.ofBits 0x3fcffffffffffffc := by
  have hc : F64.toRat (F64.ofBits 0x3fcffffffffffffc) =
      (((2^53-4 : Nat) : Int), 2^55) := by decide
  rw [add_finite x _ hx (by decide), hr, hc, ← Nat.pow_add]
  exact roundRat_tiny_add_c1 a i _ _ ha hi

theorem tiesUp_tiny_value (x : F64) (a i : Nat) (hx : F64.isfinite x = true)
    (hr : F64.toRat x = (if F64.signbit x then -(a : Int) else (a : Int), 2^i))
    (ha : a < 2^53) (hi : 109 ≤ i) :
    F64.isfinite (roundF x .NearestTiesUp) = true ∧
      F64.signbit (roundF x .NearestTiesUp) = F64.signbit x ∧
      (F64.toRat (roundF x .NearestTiesUp)).1 =
        exactRound (F64.toRat x).1 (F64.toRat x).2 .NearestTiesUp *
          ((F64.toRat (roundF x .NearestTiesUp)).2 : Int) := by
  have hs : tiesUpSum x = F64.ofBits 0x3fe0000000000000 := by
    unfold tiesUpSum
    rw [tiny_add_c1 x a i hx hr ha hi]
    decide
  have hpow : 2^54 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
  have hhalf : 2*a < 2^i := by omega
  have he : exactRound (F64.toRat x).1 (F64.toRat x).2 .NearestTiesUp = 0 := by
    rw [hr, exactRound_tiesUp_floor _ _ (Nat.two_pow_pos _)]
    cases hsign : F64.signbit x <;> simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals
      apply (Int.ediv_eq_iff_of_pos (by have := Nat.two_pow_pos i; omega)).mpr
      simp only [Int.zero_mul]
      omega
  apply tiesUp_exact_of_sum_floor x hx
  · rw [hs]
    decide
  · rw [hs, he]
    decide

theorem tiesUp_tiny_exact (x : F64) (hx : F64.isfinite x = true)
    (he : F64.toBits x / 2^52 % 2048 ≤ 966) :
    F64.isfinite (roundF x .NearestTiesUp) = true ∧
      F64.signbit (roundF x .NearestTiesUp) = F64.signbit x ∧
      (F64.toRat (roundF x .NearestTiesUp)).1 =
        exactRound (F64.toRat x).1 (F64.toRat x).2 .NearestTiesUp *
          ((F64.toRat (roundF x .NearestTiesUp)).2 : Int) := by
  by_cases h0 : F64.toBits x / 2^52 % 2048 = 0
  · exact tiesUp_tiny_value x (F64.toBits x % 2^52) 1074 hx
      (toRat_subn x h0) (by omega) (by decide)
  · exact tiesUp_tiny_value x (F64.toBits x % 2^52 + 2^52)
      (1075 - F64.toBits x / 2^52 % 2048) hx
      (toRat_norm x (by omega) (by omega)) (by omega) (by omega)

theorem log2_of_interval (N L : Nat) (hlo : 2^L ≤ N) (hhi : N < 2^(L+1)) :
    N.log2 = L := by
  have hn : N ≠ 0 := by have := Nat.two_pow_pos L; omega
  have h1 := (Nat.log2_lt hn).mpr hhi
  have h2 : ¬ N.log2 < L := fun hh =>
    absurd hlo (Nat.not_le.mpr ((Nat.log2_lt hn).mp hh))
  omega

theorem roundRat_integral_grid (n : Int) (d e : Nat) (zs : Bool)
    (hn : n ≠ 0) (hlog : n.natAbs.log2 = e+d) (he0 : 52 ≤ e) (he1 : e ≤ 1023) :
    F64.roundRat n (2^d) zs =
      pk (decide (n < 0)) (rq n.natAbs (2^(d+(e-52)))) ((e-52 : Nat) : Int) := by
  have hpos : 0 < n.natAbs := by omega
  have hfl : fl2 n.natAbs (2^d) = (e : Int) := by
    calc
      _ = fl2 (n.natAbs * 2^0) (2^d) := by rw [Nat.pow_zero, Nat.mul_one]
      _ = (((n.natAbs.log2+0 : Nat) : Int) - (d : Int)) :=
        fl2_pow n.natAbs 0 d hpos
      _ = _ := by rw [hlog]; omega
  have hd0 : ¬(2^d == 0) = true := by
    simp only [beq_iff_eq]
    exact Nat.ne_of_gt (Nat.two_pow_pos _)
  have hn0 : ¬(n == 0) = true := by simpa only [beq_iff_eq] using hn
  rw [roundRat_eq, ite_f hd0, ite_f hn0, hfl,
    ite_f (by omega), ite_f (by omega)]
  have hk : max ((e : Int)-52) (-1074) = ((e-52 : Nat) : Int) := by omega
  rw [hk, ite_t (Int.natCast_nonneg _)]
  change pk (decide (n < 0)) (rq n.natAbs (2^d * 2^(e-52))) ((e-52 : Nat) : Int) = _
  rw [← Nat.pow_add]

theorem pk_large_norm (s : Bool) (M j : Nat) (hM0 : 2^52 ≤ M)
    (hM1 : M < 2^53) (hj : j ≤ 971) :
    pk s M (j : Int) =
      F64.ofBits ((if s then 2^63 else 0) + (j+1075)*2^52 + (M-2^52)) := by
  rw [pk_norm s M (j : Int) hM0 hM1 (by omega) (by omega)]
  rw [show ((j : Int)+1075).toNat = j+1075 by omega]
  simp only [Nat.add_assoc]

theorem pk_large_carry (s : Bool) (j : Nat) (hj0 : 1 ≤ j) (hj1 : j ≤ 971) :
    pk s (2^53) ((j : Int)-1) =
      F64.ofBits ((if s then 2^63 else 0) + (j+1075)*2^52) := by
  unfold pk
  rw [ite_f (by decide : ¬((2^53 : Nat) == 0) = true)]
  simp only [show (2^53 : Nat) ≥ 2^53 by decide, ↓reduceIte,
    show (2^53 : Nat) / 2 = 2^52 by decide]
  have he : (j : Int)-1+1+1075 = j+1075 := by omega
  rw [he, ite_f (by omega : ¬((j : Int)+1075 ≥ 2047)),
    ite_f (by decide : ¬((2^52 : Nat) < 2^52))]
  simp only [Nat.sub_self, Nat.add_zero]
  rw [show ((j : Int)+1075).toNat = j+1075 by omega]

theorem roundRat_large_add_pos (M j d A : Nat) (zs : Bool)
    (hM0 : 2^52 ≤ M) (hM1 : M < 2^53) (hj : j ≤ 971)
    (hA : 2*A < 2^d) :
    F64.roundRat (((M * 2^(j+d) + A : Nat) : Int)) (2^d) zs =
      F64.ofBits ((j+1075)*2^52 + (M-2^52)) := by
  let D := 2^(j+d)
  let N := M*D+A
  have hD0 : 0 < D := Nat.two_pow_pos _
  have hD1 : 2^d ≤ D := Nat.pow_le_pow_right (by decide) (by omega)
  have hA1 : 2*A < D := by omega
  have hp0 : 2^(52+j+d) = 2^52 * D := by
    dsimp only [D]
    rw [← Nat.pow_add]
    congr 1
    omega
  have hp1 : 2^(52+j+d+1) = 2^53 * D := by
    dsimp only [D]
    rw [← Nat.pow_add]
    congr 1
    omega
  have hlow : 2^(52+j+d) ≤ N := by
    rw [hp0]
    have hh := Nat.mul_le_mul_right D hM0
    dsimp only [N]
    omega
  have hupp : N < 2^(52+j+d+1) := by
    rw [hp1]
    have hh := Nat.mul_le_mul_right D (by omega : M+1 ≤ 2^53)
    rw [Nat.add_mul, Nat.one_mul] at hh
    dsimp only [N]
    omega
  have hlog : N.log2 = 52+j+d := log2_of_interval N _ hlow hupp
  have hN0 : N ≠ 0 := by have := Nat.two_pow_pos (52+j+d); omega
  have hs : decide ((N : Int) < 0) = false := by
    simp only [decide_eq_false_iff_not]
    omega
  have hlogI : ((N : Int).natAbs).log2 = (52+j)+d := by
    simpa only [Int.natAbs_natCast] using hlog
  rw [roundRat_integral_grid (N : Int) d (52+j) zs (by omega) hlogI (by omega) (by omega)]
  rw [Int.natAbs_natCast, hs, show 52+j-52 = j by omega,
    show d+j = j+d by omega]
  rw [rq_near_upper M D A hD0 hA1, pk_large_norm false M j hM0 hM1 hj]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

theorem roundRat_negative_grid (N e d Q : Nat) (zs : Bool) (hN : 0 < N)
    (he0 : 52 ≤ e) (he1 : e ≤ 1023) (hlog : N.log2 = e+d)
    (hq : rq N (2^(d+(e-52))) = Q) :
    F64.roundRat (-(N : Int)) (2^d) zs = pk true Q ((e-52 : Nat) : Int) := by
  have hn : -(N : Int) ≠ 0 := by omega
  have hlogI : (-(N : Int)).natAbs.log2 = e+d := by
    simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hlog
  have hs : decide (-(N : Int) < 0) = true := by
    simp only [decide_eq_true_eq]
    omega
  calc
    _ = pk (decide (-(N : Int) < 0))
        (rq (-(N : Int)).natAbs (2^(d+(e-52)))) ((e-52 : Nat) : Int) :=
      roundRat_integral_grid (-(N : Int)) d e zs hn hlogI he0 he1
    _ = _ := by rw [hs, Int.natAbs_neg, Int.natAbs_natCast, hq]

theorem negative_boundary_pack (N j d : Nat) (zs : Bool)
    (hj0 : 1 ≤ j) (hj1 : j ≤ 971) (hN0 : 0 < N)
    (hlog : N.log2 = (51+j)+d) (hq : rq N (2^(d+(51+j-52))) = 2^53) :
    F64.roundRat (-(N : Int)) (2^d) zs =
      F64.ofBits (2^63+(j+1075)*2^52) := by
  calc
    _ = pk true (2^53) ((51+j-52 : Nat) : Int) :=
      roundRat_negative_grid N (51+j) d (2^53) zs hN0 (by omega) (by omega) hlog hq
    _ = _ := by
      rw [show ((51+j-52 : Nat) : Int) = (j : Int)-1 by omega]
      exact pk_large_carry true j hj0 hj1

theorem neg_large_boundary (M j d A D N : Nat) (zs : Bool) (hMb : M = 2^52)
    (hj0 : 1 ≤ j) (hj1 : j ≤ 971) (hA0 : 0 < A) (hA1 : 2*A < 2^d)
    (hDdef : D = 2^(j+d)) (hNdef : N = M*D-A) (hN0 : 0 < N) :
    F64.roundRat (-(N : Int)) (2^d) zs =
      F64.ofBits (2^63+(j+1075)*2^52+(M-2^52)) := by
  have hD1 : 2^d ≤ D := by
    rw [hDdef]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp0 : 2^(51+j+d) = 2^51 * D := by
    rw [hDdef, ← Nat.pow_add]
    congr 1
    omega
  have hp1 : 2^(51+j+d+1) = 2^52 * D := by
    rw [hDdef, ← Nat.pow_add]
    congr 1
    omega
  have hlow : 2^(51+j+d) ≤ N := by
    rw [hp0]
    have hh := Nat.mul_le_mul_right D (by omega : 2^51+1 ≤ M)
    rw [Nat.add_mul, Nat.one_mul] at hh
    rw [hNdef]
    omega
  have hupp : N < 2^(51+j+d+1) := by
    rw [hp1]
    have hh := Nat.mul_le_mul_right D (by omega : M ≤ 2^52)
    rw [hNdef]
    omega
  have hlog : N.log2 = (51+j)+d := log2_of_interval N _ hlow hupp
  have hDH : D = 2 * 2^(d+(j-1)) := by
    rw [hDdef]
    calc
      2^(j+d) = 2^(d+(j-1)+1) := congrArg (fun n : Nat => 2^n) (by omega)
      _ = 2 * 2^(d+(j-1)) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hN : N = 2^53 * 2^(d+(j-1)) - A := by
    rw [hNdef, hDH, ← Nat.mul_assoc, show M * 2 = 2^53 by omega]
  have hAH : 2*A < 2^(d+(j-1)) := by
    have hh : 2^d ≤ 2^(d+(j-1)) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hq : rq N (2^(d+(51+j-52))) = 2^53 := by
    rw [show 51+j-52 = j-1 by omega, hN]
    exact rq_near_lower _ _ A (by decide) (Nat.two_pow_pos _) hAH
  rw [show M-2^52 = 0 by omega, Nat.add_zero]
  exact negative_boundary_pack N j d zs hj0 hj1 hN0 hlog hq

theorem neg_large_interior (M j d A D N : Nat) (zs : Bool)
    (hM0 : 2^52 < M) (hM1 : M < 2^53) (hj1 : j ≤ 971)
    (hDdef : D = 2^(j+d)) (hNdef : N = M*D-A)
    (hA2 : 2*A < D) (hD0 : 0 < D) (hN0 : 0 < N) :
    F64.roundRat (-(N : Int)) (2^d) zs =
      F64.ofBits (2^63+(j+1075)*2^52+(M-2^52)) := by
  have hp0 : 2^(52+j+d) = 2^52 * D := by
    rw [hDdef, ← Nat.pow_add]
    congr 1
    omega
  have hp1 : 2^(52+j+d+1) = 2^53 * D := by
    rw [hDdef, ← Nat.pow_add]
    congr 1
    omega
  have hlow : 2^(52+j+d) ≤ N := by
    rw [hp0]
    have hh := Nat.mul_le_mul_right D (by omega : 2^52 ≤ M-1)
    rw [Nat.sub_mul, Nat.one_mul] at hh
    rw [hNdef]
    omega
  have hupp : N < 2^(52+j+d+1) := by
    rw [hp1]
    have hh := Nat.mul_lt_mul_of_pos_right hM1 hD0
    rw [hNdef]
    omega
  have hlog : N.log2 = (52+j)+d := log2_of_interval N _ hlow hupp
  have hq : rq N (2^(d+(52+j-52))) = M := by
    rw [show 52+j-52 = j by omega, show d+j = j+d by omega, hNdef, ← hDdef]
    exact rq_near_lower M D A (by omega) hD0 hA2
  calc
    _ = pk true M ((52+j-52 : Nat) : Int) :=
      roundRat_negative_grid N (52+j) d M zs hN0 (by omega) (by omega) hlog hq
    _ = _ := by
      rw [show 52+j-52 = j by omega]
      exact pk_large_norm true M j (by omega) hM1 hj1

theorem roundRat_large_add_neg (M j d A : Nat) (zs : Bool)
    (hM0 : 2^52 ≤ M) (hM1 : M < 2^53) (hj0 : 1 ≤ j) (hj1 : j ≤ 971)
    (hA0 : 0 < A) (hA1 : 2*A < 2^d) :
    F64.roundRat (-((M * 2^(j+d) : Nat) : Int) + (A : Int)) (2^d) zs =
      F64.ofBits (2^63 + (j+1075)*2^52 + (M-2^52)) := by
  let D := 2^(j+d)
  let N := M*D-A
  have hD0 : 0 < D := Nat.two_pow_pos _
  have hD1 : 2^d ≤ D := Nat.pow_le_pow_right (by decide) (by omega)
  have hA2 : 2*A < D := by omega
  have hMD : D ≤ M*D := by
    have hh := Nat.mul_le_mul_right D (by omega : 1 ≤ M)
    simpa only [Nat.one_mul] using hh
  have hMA : A ≤ M*D := by omega
  have hN0 : 0 < N := Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by omega : A < D) hMD)
  have hn : -((M * 2^(j+d) : Nat) : Int) + (A : Int) = -(N : Int) := by
    change -((M*D : Nat) : Int) + (A : Int) = -((M*D-A : Nat) : Int)
    rw [Int.natCast_sub hMA, Int.neg_sub, Int.sub_eq_add_neg, Int.add_comm]
  rw [hn]
  have hDdef : D = 2^(j+d) := rfl
  have hNdef : N = M*D-A := rfl
  clear_value N D
  by_cases hMb : M = 2^52
  · exact neg_large_boundary M j d A D N zs hMb hj0 hj1 hA0 hA1 hDdef hNdef hN0
  · exact neg_large_interior M j d A D N zs (by omega) hM1 hj1 hDdef hNdef hA2 hD0 hN0

theorem add_large_small (x c : F64) (A d : Nat)
    (hx : F64.isfinite x = true) (hc : F64.isfinite c = true)
    (hrc : F64.toRat c = ((A : Int), 2^d))
    (he : 1076 ≤ F64.toBits x / 2^52 % 2048)
    (hA0 : 0 < A) (hA1 : 2*A < 2^d) : F64.add x c = x := by
  have he1 : F64.toBits x / 2^52 % 2048 ≤ 2046 := by
    have hh : F64.toBits x / 2^52 % 2048 ≠ 2047 := by
      simpa [F64.isfinite, F64.exponentField] using hx
    omega
  let M := F64.toBits x % 2^52 + 2^52
  let j := F64.toBits x / 2^52 % 2048 - 1075
  have hM0 : 2^52 ≤ M := by dsimp only [M]; omega
  have hM1 : M < 2^53 := by dsimp only [M]; omega
  have hj0 : 1 ≤ j := by dsimp only [j]; omega
  have hj1 : j ≤ 971 := by dsimp only [j]; omega
  have hrx : F64.toRat x =
      ((if F64.signbit x then -(M : Int) else (M : Int)) * ((2^j : Nat) : Int), 1) :=
    toRat_big x (by omega) he1
  have hprod : (M : Int) * ((2^j : Nat) : Int) * ((2^d : Nat) : Int) =
      ((M * 2^(j+d) : Nat) : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_mul, Nat.mul_assoc, ← Nat.pow_add]
  have hnum :
      (if F64.signbit x then -(M : Int) else (M : Int)) *
          ((2^j : Nat) : Int) * ((2^d : Nat) : Int) + (A : Int) =
      if F64.signbit x then -((M * 2^(j+d) : Nat) : Int) + (A : Int)
        else ((M * 2^(j+d) : Nat) : Int) + (A : Int) := by
    cases hs : F64.signbit x <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Int.neg_mul, hprod]
  rw [add_finite x c hx hc, hrx, hrc]
  simp only [Int.natCast_one, Int.mul_one, Nat.one_mul]
  rw [hnum]
  cases hs : F64.signbit x <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals first
    | (rw [← Int.natCast_add]; rw [roundRat_large_add_pos M j d A _ hM0 hM1 hj1 hA1])
    | rw [roundRat_large_add_neg M j d A _ hM0 hM1 hj0 hj1 hA0 hA1]
  all_goals
    rw [show M-2^52 = F64.toBits x % 2^52 by dsimp only [M]; omega,
      show j+1075 = F64.toBits x / 2^52 % 2048 by dsimp only [j]; omega]
    apply f64_ext
    rw [tb_ofBits]
    have hf := fields x
    rw [hs] at hf
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hf
    rw [hf, Nat.mod_eq_of_lt (tb_lt x)]

theorem tiesUp_large_exact (x : F64) (hx : F64.isfinite x = true)
    (he : 1076 ≤ F64.toBits x / 2^52 % 2048) :
    F64.isfinite (roundF x .NearestTiesUp) = true ∧
      F64.signbit (roundF x .NearestTiesUp) = F64.signbit x ∧
      (F64.toRat (roundF x .NearestTiesUp)).1 =
        exactRound (F64.toRat x).1 (F64.toRat x).2 .NearestTiesUp *
          ((F64.toRat (roundF x .NearestTiesUp)).2 : Int) := by
  have hc1 : F64.toRat (F64.ofBits 0x3fcffffffffffffc) =
      (((2^53-4 : Nat) : Int), 2^55) := by decide
  have hc2 : F64.toRat (F64.ofBits 0x3fd0000000000002) =
      (((2^52+2 : Nat) : Int), 2^54) := by decide
  have hb : tiesUpSum x = x := by
    unfold tiesUpSum
    rw [add_large_small x _ (2^53-4) 55 hx (by decide) hc1 he (by decide) (by decide),
      add_large_small x _ (2^52+2) 54 hx (by decide) hc2 he (by decide) (by decide)]
  have hd : (F64.toRat x).2 = 1 := by
    rw [toRat_big x (by omega) (by
      have hh : F64.toBits x / 2^52 % 2048 ≠ 2047 := by
        simpa [F64.isfinite, F64.exponentField] using hx
      omega)]
  apply tiesUp_exact_of_sum_floor x hx
  · rwa [hb]
  · rw [hb]
    simp [hd, exactRound]

theorem add_unit_binade_small (x c : F64) (A d : Nat)
    (hx : F64.isfinite x = true) (hc : F64.isfinite c = true)
    (hrc : F64.toRat c = ((A : Int), 2^d))
    (he : F64.toBits x / 2^52 % 2048 = 1075)
    (hsafe : F64.signbit x = false ∨ F64.toBits x % 2^52 ≠ 0)
    (hA0 : 0 < A) (hA1 : 2*A < 2^d) : F64.add x c = x := by
  let M := F64.toBits x % 2^52 + 2^52
  have hM0 : 2^52 ≤ M := by dsimp only [M]; omega
  have hM1 : M < 2^53 := by dsimp only [M]; omega
  have hfrac : M-2^52 = F64.toBits x % 2^52 := by dsimp only [M]; omega
  have hrx : F64.toRat x = (if F64.signbit x then -(M : Int) else (M : Int), 1) := by
    rw [toRat_big x (by omega) (by omega), he]
    simp only [Nat.sub_self, Nat.pow_zero, Int.natCast_one, Int.mul_one]
    rfl
  have hreconstruct (s : Bool) (hs : F64.signbit x = s) :
      F64.ofBits ((if s then 2^63 else 0)+1075*2^52+(M-2^52)) = x := by
    rw [← hs]
    apply f64_ext
    rw [tb_ofBits, hfrac, ← he, fields x, Nat.mod_eq_of_lt (tb_lt x)]
  rw [add_finite x c hx hc, hrx, hrc]
  simp only [Int.natCast_one, Int.mul_one, Nat.one_mul]
  cases hs : F64.signbit x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Int.natCast_mul, ← Int.natCast_add]
    have hh := roundRat_large_add_pos M 0 d A (false && F64.signbit c) hM0 hM1 (by decide) hA1
    simp only [Nat.zero_add] at hh
    rw [hh]
    simpa only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using hreconstruct false hs
  · simp only [↓reduceIte]
    have hMstrict : 2^52 < M := by
      rcases hsafe with hh | hh
      · rw [hs] at hh
        cases hh
      · dsimp only [M]
        omega
    let D := 2^d
    let N := M*D-A
    have hD0 : 0 < D := Nat.two_pow_pos _
    have hMD : D ≤ M*D := by
      have hh := Nat.mul_le_mul_right D (by omega : 1 ≤ M)
      simpa only [Nat.one_mul] using hh
    have hMA : A ≤ M*D := by omega
    have hN0 : 0 < N := Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by omega : A < D) hMD)
    have hn : -(M : Int) * ((2^d : Nat) : Int) + (A : Int) = -(N : Int) := by
      rw [Int.neg_mul, ← Int.natCast_mul]
      change -((M*D : Nat) : Int)+(A : Int) = -((M*D-A : Nat) : Int)
      rw [Int.natCast_sub hMA, Int.neg_sub, Int.sub_eq_add_neg, Int.add_comm]
    rw [hn]
    have hh := neg_large_interior M 0 d A D N (true && F64.signbit c)
      hMstrict hM1 (by decide) (by simp only [Nat.zero_add]; rfl) rfl hA1 hD0 hN0
    simp only [Nat.zero_add] at hh
    rw [hh]
    simpa only [↓reduceIte] using hreconstruct true hs

theorem tiesUp_unit_exact (x : F64) (hx : F64.isfinite x = true)
    (he : F64.toBits x / 2^52 % 2048 = 1075) :
    F64.isfinite (roundF x .NearestTiesUp) = true ∧
      F64.signbit (roundF x .NearestTiesUp) = F64.signbit x ∧
      (F64.toRat (roundF x .NearestTiesUp)).1 =
        exactRound (F64.toRat x).1 (F64.toRat x).2 .NearestTiesUp *
          ((F64.toRat (roundF x .NearestTiesUp)).2 : Int) := by
  by_cases hs : F64.signbit x = false ∨ F64.toBits x % 2^52 ≠ 0
  · have hc1 : F64.toRat (F64.ofBits 0x3fcffffffffffffc) =
        (((2^53-4 : Nat) : Int), 2^55) := by decide
    have hc2 : F64.toRat (F64.ofBits 0x3fd0000000000002) =
        (((2^52+2 : Nat) : Int), 2^54) := by decide
    have hb : tiesUpSum x = x := by
      unfold tiesUpSum
      rw [add_unit_binade_small x _ (2^53-4) 55 hx (by decide) hc1 he hs (by decide) (by decide),
        add_unit_binade_small x _ (2^52+2) 54 hx (by decide) hc2 he hs (by decide) (by decide)]
    have hd : (F64.toRat x).2 = 1 := by rw [toRat_big x (by omega) (by omega)]
    apply tiesUp_exact_of_sum_floor x hx
    · rwa [hb]
    · rw [hb]
      simp [hd, exactRound]
  · have hsign : F64.signbit x = true := by
      cases hh : F64.signbit x
      · exact False.elim (hs (Or.inl hh))
      · rfl
    have hfrac : F64.toBits x % 2^52 = 0 := by
      by_cases hh : F64.toBits x % 2^52 = 0
      · exact hh
      · exact False.elim (hs (Or.inr hh))
    have hbits : x = F64.ofBits 0xc330000000000000 := by
      apply f64_ext
      rw [tb_ofBits]
      have hf := fields x
      rw [he, hfrac, hsign] at hf
      simp only [↓reduceIte] at hf
      omega
    subst x
    decide

theorem tiesUp_high_exact (x : F64) (hx : F64.isfinite x = true)
    (he : 1075 ≤ F64.toBits x / 2^52 % 2048) :
    F64.isfinite (roundF x .NearestTiesUp) = true ∧
      F64.signbit (roundF x .NearestTiesUp) = F64.signbit x ∧
      (F64.toRat (roundF x .NearestTiesUp)).1 =
        exactRound (F64.toRat x).1 (F64.toRat x).2 .NearestTiesUp *
          ((F64.toRat (roundF x .NearestTiesUp)).2 : Int) := by
  by_cases hh : F64.toBits x / 2^52 % 2048 = 1075
  · exact tiesUp_unit_exact x hx hh
  · exact tiesUp_large_exact x hx (by omega)

theorem log2_center_upper (M d r : Nat) (hM0 : 2^52 ≤ M) (hM1 : M < 2^53)
    (hr : r < 2^d) : (M*2^d+r).log2 = 52+d := by
  apply log2_of_interval
  · rw [Nat.pow_add]
    have hh := Nat.mul_le_mul_right (2^d) hM0
    omega
  · rw [show 52+d+1 = 53+d by omega, Nat.pow_add]
    have hh := Nat.mul_le_mul_right (2^d) (by omega : M+1 ≤ 2^53)
    rw [Nat.add_mul, Nat.one_mul] at hh
    omega

theorem log2_center_lower (M d r : Nat) (hM0 : 2^52 < M) (hM1 : M < 2^53)
    (hr : r < 2^d) : (M*2^d-r).log2 = 52+d := by
  apply log2_of_interval
  · rw [Nat.pow_add]
    have hh := Nat.mul_le_mul_right (2^d) (by omega : 2^52 ≤ M-1)
    rw [Nat.sub_mul, Nat.one_mul] at hh
    omega
  · rw [show 52+d+1 = 53+d by omega, Nat.pow_add]
    have hh := Nat.mul_lt_mul_of_pos_right hM1 (Nat.two_pow_pos d)
    omega

theorem roundRat_half_grid (n : Int) (d : Nat) (zs : Bool)
    (hn : n ≠ 0) (hlog : n.natAbs.log2 = 51+d) :
    F64.roundRat n (2^d) zs =
      pk (decide (n < 0)) (rq (n.natAbs*2) (2^d)) (-1) := by
  have hp : 0 < n.natAbs := by omega
  have hfl : fl2 n.natAbs (2^d) = 51 := by
    calc
      _ = fl2 (n.natAbs*2^0) (2^d) := by rw [Nat.pow_zero, Nat.mul_one]
      _ = (((n.natAbs.log2+0 : Nat) : Int)-(d : Int)) := fl2_pow n.natAbs 0 d hp
      _ = _ := by rw [hlog]; omega
  have hd0 : ¬(2^d == 0) = true := by
    simp only [beq_iff_eq]
    exact Nat.ne_of_gt (Nat.two_pow_pos _)
  have hn0 : ¬(n == 0) = true := by simpa only [beq_iff_eq] using hn
  rw [roundRat_eq, ite_f hd0, ite_f hn0, hfl,
    ite_f (by decide : ¬((51 : Int) ≥ 1024)),
    ite_f (by decide : ¬((51 : Int) < -1075)),
    show max ((51 : Int)-52) (-1074) = -1 by decide,
    ite_f (by decide : ¬((-1 : Int) ≥ 0))]
  rfl

theorem roundRat_half_add_grid (M d A : Nat) (s zs : Bool)
    (hM0 : 2^52 ≤ M) (hM1 : M < 2^53)
    (hs : s = true → 2^52 < M) (hA : 2*A < 2^d) :
    F64.roundRat ((if s then -(M : Int) else (M : Int)) * ((2^d : Nat) : Int) + (2*A : Nat))
      (2^(d+1)) zs =
      pk s (if s then rq (M*2^(d+1)-4*A) (2^(d+1))
        else rq (M*2^(d+1)+4*A) (2^(d+1))) (-1) := by
  let N := if s then M*2^d-2*A else M*2^d+2*A
  have hMD : 2^d ≤ M*2^d := by
    have hh := Nat.mul_le_mul_right (2^d) (by omega : 1 ≤ M)
    simpa only [Nat.one_mul] using hh
  have hMA : 2*A ≤ M*2^d := by omega
  have hlog : N.log2 = 52+d := by
    cases hh : s
    · simpa only [N, hh, Bool.false_eq_true, ↓reduceIte] using
        log2_center_upper M d (2*A) hM0 hM1 hA
    · simpa only [N, hh, ↓reduceIte] using
        log2_center_lower M d (2*A) (hs hh) hM1 hA
  have hN0 : 0 < N := by
    cases hh : s
    · dsimp only [N]
      rw [hh]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have := Nat.two_pow_pos d
      omega
    · dsimp only [N]
      rw [hh]
      simp only [↓reduceIte]
      exact Nat.sub_pos_of_lt (by omega)
  have hnum :
      (if s then -(M : Int) else (M : Int)) * ((2^d : Nat) : Int) + ((2*A : Nat) : Int) =
        if s then -(N : Int) else (N : Int) := by
    cases hh : s <;>
      simp only [N, hh, Bool.false_eq_true, ↓reduceIte, Int.neg_mul,
        Int.natCast_add, Int.natCast_sub hMA, Int.natCast_mul,
        Int.neg_add, Int.neg_neg, Int.sub_eq_add_neg, Int.add_comm]
  have hn : (if s then -(N : Int) else (N : Int)) ≠ 0 := by
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hsign := signed_negative N s hN0
  have hlogI : (if s then -(N : Int) else (N : Int)).natAbs.log2 = 51+(d+1) := by
    rw [signed_natAbs, hlog]
    omega
  rw [hnum, roundRat_half_grid _ (d+1) zs hn hlogI, signed_natAbs, hsign]
  have hN2 : N*2 = if s then M*2^(d+1)-4*A else M*2^(d+1)+4*A := by
    cases hh : s <;>
      simp only [N, hh, Bool.false_eq_true, ↓reduceIte, Nat.sub_mul, Nat.add_mul,
        Nat.mul_assoc, ← Nat.pow_succ, show 2*(A*2) = 4*A by omega]
  rw [hN2]
  cases s <;> rfl

theorem rq_above_upper (q d r : Nat) (hr : r < d) (hh : d < 2*r) :
    rq (q*d+r) d = q+1 := by
  have hdiv : (q*d+r)/d = q :=
    Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
  have hmod : (q*d+r)%d = r := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
  simp [rq, hdiv, hmod, hh]

theorem rq_above_lower (q d r : Nat) (hq : 0 < q) (hd : 0 < d)
    (hr : r < d) (hh : d < 2*r) : rq (q*d-r) d = q-1 := by
  have hqd : d ≤ q*d := by
    have ht := Nat.mul_le_mul_right d (by omega : 1 ≤ q)
    simpa only [Nat.one_mul] using ht
  have he : q*d-r = (q-1)*d+(d-r) := by rw [Nat.sub_mul, Nat.one_mul]; omega
  rw [he]
  exact rq_near_upper _ d (d-r) hd (by omega)

theorem pk_half_floor (Q : Nat) (s : Bool) (hQ0 : 2^52 ≤ Q) (hQ1 : Q ≤ 2^53) :
    F64.isfinite (pk s Q (-1)) = true ∧
      (F64.toRat (pk s Q (-1))).1 / ((F64.toRat (pk s Q (-1))).2 : Int) =
        (if s then -(Q : Int) else (Q : Int)) / 2 := by
  by_cases ht : Q = 2^53
  · subst Q
    cases s <;> decide
  · rw [pk_norm s Q (-1) hQ0 (by omega) (by decide) (by decide)]
    rw [show ((-1 : Int)+1075).toNat = 1074 by decide]
    simp only [← Nat.add_assoc]
    obtain ⟨hE, hF, hS, hfin⟩ := ProofMisc.norm_fields s 1074 Q (by decide) (by decide) hQ0 (by omega)
    refine ⟨hfin, ?_⟩
    rw [toRat_norm _ (by rw [hE]; decide) (by rw [hE]; decide)]
    rw [hS, hF, hE, Nat.sub_add_cancel hQ0]
    rfl

theorem add_half_binade_grid (x c : F64) (A d : Nat)
    (hx : F64.isfinite x = true) (hc : F64.isfinite c = true)
    (hrc : F64.toRat c = ((A : Int), 2^d))
    (he : F64.toBits x / 2^52 % 2048 = 1074)
    (hsafe : F64.signbit x = false ∨ F64.toBits x % 2^52 ≠ 0)
    (hA : 2*A < 2^d) :
    F64.add x c = pk (F64.signbit x)
      (if F64.signbit x then
        rq ((F64.toBits x % 2^52+2^52)*2^(d+1)-4*A) (2^(d+1))
      else rq ((F64.toBits x % 2^52+2^52)*2^(d+1)+4*A) (2^(d+1))) (-1) := by
  let M := F64.toBits x % 2^52+2^52
  have hrx : F64.toRat x = (if F64.signbit x then -(M : Int) else (M : Int), 2) := by
    have hh := toRat_norm x (by omega) (by omega)
    simpa only [he, Nat.reduceSub, Nat.pow_one] using hh
  have hs : F64.signbit x = true → 2^52 < M := by
    intro ht
    rcases hsafe with hh | hh
    · rw [ht] at hh
      cases hh
    · dsimp only [M]
      omega
  have hnum : (A : Int) * ((2 : Nat) : Int) = ((2*A : Nat) : Int) := by
    rw [Int.natCast_mul]
    omega
  have hden : (2 : Nat)*2^d = 2^(d+1) := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [add_finite x c hx hc, hrx, hrc, hnum, hden]
  exact roundRat_half_add_grid M d A _ _ (by dsimp only [M]; omega)
    (by dsimp only [M]; omega) hs hA

theorem half_add_c1 (x : F64) (hx : F64.isfinite x = true)
    (he : F64.toBits x / 2^52 % 2048 = 1074)
    (hsafe : F64.signbit x = false ∨ F64.toBits x % 2^52 ≠ 0) :
    F64.add x (F64.ofBits 0x3fcffffffffffffc) = x := by
  let M := F64.toBits x % 2^52+2^52
  have hM0 : 2^52 ≤ M := by dsimp only [M]; omega
  have hM1 : M < 2^53 := by dsimp only [M]; omega
  have hc : F64.toRat (F64.ofBits 0x3fcffffffffffffc) =
      (((2^53-4 : Nat) : Int), 2^55) := by decide
  rw [add_half_binade_grid x _ (2^53-4) 55 hx (by decide) hc he hsafe (by decide)]
  have hq :
      (if F64.signbit x then rq (M*2^56-4*(2^53-4)) (2^56)
        else rq (M*2^56+4*(2^53-4)) (2^56)) = M := by
    cases hs : F64.signbit x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact rq_near_upper M (2^56) (4*(2^53-4)) (by decide) (by decide)
    · simp only [↓reduceIte]
      exact rq_near_lower M (2^56) (4*(2^53-4)) (by omega) (by decide) (by decide)
  rw [hq, pk_norm _ M (-1) hM0 hM1 (by decide) (by decide),
    show ((-1 : Int)+1075).toNat = 1074 by decide]
  simp only [← Nat.add_assoc]
  apply f64_ext
  rw [tb_ofBits, show M-2^52 = F64.toBits x % 2^52 by dsimp only [M]; omega,
    ← he, fields x, Nat.mod_eq_of_lt (tb_lt x)]

theorem half_add_c2 (x : F64) (hx : F64.isfinite x = true)
    (he : F64.toBits x / 2^52 % 2048 = 1074)
    (hsafe : F64.signbit x = false ∨ F64.toBits x % 2^52 ≠ 0) :
    F64.add x (F64.ofBits 0x3fd0000000000002) =
      pk (F64.signbit x)
        (if F64.signbit x then F64.toBits x % 2^52+2^52-1
          else F64.toBits x % 2^52+2^52+1) (-1) := by
  let M := F64.toBits x % 2^52+2^52
  have hc : F64.toRat (F64.ofBits 0x3fd0000000000002) =
      (((2^52+2 : Nat) : Int), 2^54) := by decide
  rw [add_half_binade_grid x _ (2^52+2) 54 hx (by decide) hc he hsafe (by decide)]
  have hq :
      (if F64.signbit x then rq (M*2^55-4*(2^52+2)) (2^55)
        else rq (M*2^55+4*(2^52+2)) (2^55)) =
        if F64.signbit x then M-1 else M+1 := by
    cases hs : F64.signbit x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact rq_above_upper M (2^55) (4*(2^52+2)) (by decide) (by decide)
    · simp only [↓reduceIte]
      exact rq_above_lower M (2^55) (4*(2^52+2)) (by dsimp only [M]; omega)
        (by decide) (by decide) (by decide)
  rw [hq]

theorem exactRound_half_tiesUp (n : Int) :
    exactRound n 2 .NearestTiesUp = (n+1)/2 := by
  rw [exactRound_tiesUp_floor n 2 (by decide)]
  omega

theorem tiesUp_half_exact (x : F64) (hx : F64.isfinite x = true)
    (he : F64.toBits x / 2^52 % 2048 = 1074) :
    F64.isfinite (roundF x .NearestTiesUp) = true ∧
      F64.signbit (roundF x .NearestTiesUp) = F64.signbit x ∧
      (F64.toRat (roundF x .NearestTiesUp)).1 =
        exactRound (F64.toRat x).1 (F64.toRat x).2 .NearestTiesUp *
          ((F64.toRat (roundF x .NearestTiesUp)).2 : Int) := by
  by_cases hsafe : F64.signbit x = false ∨ F64.toBits x % 2^52 ≠ 0
  · let M := F64.toBits x % 2^52+2^52
    let Q := if F64.signbit x then M-1 else M+1
    have hM0 : 2^52 ≤ M := by dsimp only [M]; omega
    have hM1 : M < 2^53 := by dsimp only [M]; omega
    have hMstrict : F64.signbit x = true → 2^52 < M := by
      intro hs
      rcases hsafe with hh | hh
      · rw [hs] at hh
        cases hh
      · dsimp only [M]
        omega
    have hQ0 : 2^52 ≤ Q := by
      cases hs : F64.signbit x
      · simp only [Q, hs, Bool.false_eq_true, ↓reduceIte]
        omega
      · have hh := hMstrict hs
        simp only [Q, hs, ↓reduceIte]
        omega
    have hQ1 : Q ≤ 2^53 := by
      cases hs : F64.signbit x <;>
        simp only [Q, hs, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hsum : tiesUpSum x = pk (F64.signbit x) Q (-1) := by
      unfold tiesUpSum
      rw [half_add_c1 x hx he hsafe]
      exact half_add_c2 x hx he hsafe
    have hpk := pk_half_floor Q (F64.signbit x) hQ0 hQ1
    have hrx : F64.toRat x = (if F64.signbit x then -(M : Int) else (M : Int), 2) := by
      have hh := toRat_norm x (by omega) (by omega)
      simpa only [he, Nat.reduceSub, Nat.pow_one] using hh
    apply tiesUp_exact_of_sum_floor x hx
    · rw [hsum]
      exact hpk.1
    · rw [hsum, hpk.2, hrx, exactRound_half_tiesUp]
      cases hs : F64.signbit x <;>
        simp only [Q, hs, Bool.false_eq_true, ↓reduceIte, Int.natCast_add,
          Int.natCast_sub (by omega : 1 ≤ M), Int.natCast_one] <;> omega
  · have hsign : F64.signbit x = true := by
      cases hh : F64.signbit x
      · exact False.elim (hsafe (Or.inl hh))
      · rfl
    have hfrac : F64.toBits x % 2^52 = 0 := by
      by_cases hh : F64.toBits x % 2^52 = 0
      · exact hh
      · exact False.elim (hsafe (Or.inr hh))
    have hbits : x = F64.ofBits 0xc320000000000000 := by
      apply f64_ext
      rw [tb_ofBits]
      have hf := fields x
      rw [he, hfrac, hsign] at hf
      simp only [↓reduceIte] at hf
      omega
    subst x
    decide

theorem tiesUp_top_exact (x : F64) (hx : F64.isfinite x = true)
    (he : 1074 ≤ F64.toBits x / 2^52 % 2048) :
    F64.isfinite (roundF x .NearestTiesUp) = true ∧
      F64.signbit (roundF x .NearestTiesUp) = F64.signbit x ∧
      (F64.toRat (roundF x .NearestTiesUp)).1 =
        exactRound (F64.toRat x).1 (F64.toRat x).2 .NearestTiesUp *
          ((F64.toRat (roundF x .NearestTiesUp)).2 : Int) := by
  by_cases hh : F64.toBits x / 2^52 % 2048 = 1074
  · exact tiesUp_half_exact x hx hh
  · exact tiesUp_high_exact x hx (by omega)

theorem rq_upper_range4 (q d r : Nat) (hd : 0 < d) (hr : r < 4*d) :
    q ≤ rq (q*d+r) d ∧ rq (q*d+r) d ≤ q+4 := by
  have hlo : q ≤ (q*d+r)/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hhi : (q*d+r)/d < q+4 := (Nat.div_lt_iff_lt_mul hd).mpr (by
    rw [Nat.add_mul]
    omega)
  unfold rq
  dsimp only
  split <;> omega

theorem rq_lower_range4 (q d r : Nat) (hq : 4 ≤ q) (hd : 0 < d) (hr : r < 4*d) :
    q-4 ≤ rq (q*d-r) d ∧ rq (q*d-r) d ≤ q := by
  by_cases hz : r = 0
  · rw [hz, Nat.sub_zero, rq_exact _ _ hd (Nat.mul_mod_left _ _),
      Nat.mul_div_cancel _ hd]
    omega
  · have hqd : 4*d ≤ q*d := Nat.mul_le_mul_right d hq
    have hlo : q-4 ≤ (q*d-r)/d := (Nat.le_div_iff_mul_le hd).mpr (by
      rw [Nat.sub_mul]
      omega)
    have hhi : (q*d-r)/d < q := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
    unfold rq
    dsimp only
    split <;> omega

theorem quarter_neighbor_sum (Q : Nat) (hlo : 2^53-8 ≤ Q) (hhi : Q ≤ 2^53) :
    let y := F64.add (pk false Q (-55)) (F64.ofBits 0x3fd0000000000002)
    F64.isfinite y = true ∧ (F64.toRat y).1 / ((F64.toRat y).2 : Int) = 0 := by
  have hc : Q = 2^53-8 ∨ Q = 2^53-7 ∨ Q = 2^53-6 ∨ Q = 2^53-5 ∨
      Q = 2^53-4 ∨ Q = 2^53-3 ∨ Q = 2^53-2 ∨ Q = 2^53-1 ∨ Q = 2^53 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem tiesUp_neighbor_value (x : F64) (a i : Nat) (hx : F64.isfinite x = true)
    (hr : F64.toRat x = (if F64.signbit x then -(a : Int) else (a : Int), 2^i))
    (ha : a < 2^53) (hi : 106 ≤ i) :
    F64.isfinite (roundF x .NearestTiesUp) = true ∧
      F64.signbit (roundF x .NearestTiesUp) = F64.signbit x ∧
      (F64.toRat (roundF x .NearestTiesUp)).1 =
        exactRound (F64.toRat x).1 (F64.toRat x).2 .NearestTiesUp *
          ((F64.toRat (roundF x .NearestTiesUp)).2 : Int) := by
  let M := 2^53-4
  have hMdef : M = 2^53-4 := rfl
  let D := 2^(i+55)
  let R := a*2^110
  let Q := if F64.signbit x then rq (M*D-R) D else rq (M*D+R) D
  have hD0 : 0 < D := Nat.two_pow_pos _
  have hR0 : R < 2^163 := by
    have hh := Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos 110)
    rw [← Nat.pow_add] at hh
    exact hh
  have hD1 : 2^161 ≤ D := Nat.pow_le_pow_right (by decide) (by omega)
  have hR4 : R < 4*D := by
    have hh := Nat.mul_le_mul_left 4 hD1
    rw [show (4 : Nat)*2^161 = 2^163 by decide] at hh
    omega
  have hQ : 2^53-8 ≤ Q ∧ Q ≤ 2^53 := by
    cases hs : F64.signbit x <;> simp only [Q, hs, Bool.false_eq_true, ↓reduceIte]
    · have hh := rq_upper_range4 M D R hD0 hR4
      omega
    · have hh := rq_lower_range4 M D R (by decide) hD0 hR4
      omega
  have hc : F64.toRat (F64.ofBits 0x3fcffffffffffffc) =
      (((2^53-4 : Nat) : Int), 2^55) := by decide
  have hfirst : F64.add x (F64.ofBits 0x3fcffffffffffffc) = pk false Q (-55) := by
    rw [add_finite x _ hx (by decide), hr, hc, ← Nat.pow_add]
    exact quarter_add_grid a i _ _ ha hi
  have hsum : tiesUpSum x =
      F64.add (pk false Q (-55)) (F64.ofBits 0x3fd0000000000002) := by
    unfold tiesUpSum
    rw [hfirst]
  have hys := quarter_neighbor_sum Q hQ.1 hQ.2
  have hpow : 2^54 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
  have hhalf : 2*a < 2^i := by omega
  have hround : exactRound (F64.toRat x).1 (F64.toRat x).2 .NearestTiesUp = 0 := by
    rw [hr, exactRound_tiesUp_floor _ _ (Nat.two_pow_pos _)]
    cases hs : F64.signbit x <;> simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals
      apply (Int.ediv_eq_iff_of_pos (by have := Nat.two_pow_pos i; omega)).mpr
      simp only [Int.zero_mul]
      omega
  apply tiesUp_exact_of_sum_floor x hx
  · rw [hsum]
    exact hys.1
  · rw [hsum, hys.2, hround]

theorem tiesUp_low_exact (x : F64) (hx : F64.isfinite x = true)
    (he : F64.toBits x / 2^52 % 2048 ≤ 969) :
    F64.isfinite (roundF x .NearestTiesUp) = true ∧
      F64.signbit (roundF x .NearestTiesUp) = F64.signbit x ∧
      (F64.toRat (roundF x .NearestTiesUp)).1 =
        exactRound (F64.toRat x).1 (F64.toRat x).2 .NearestTiesUp *
          ((F64.toRat (roundF x .NearestTiesUp)).2 : Int) := by
  by_cases h0 : F64.toBits x / 2^52 % 2048 = 0
  · exact tiesUp_neighbor_value x (F64.toBits x % 2^52) 1074 hx
      (toRat_subn x h0) (by omega) (by decide)
  · exact tiesUp_neighbor_value x (F64.toBits x % 2^52+2^52)
      (1075-F64.toBits x / 2^52 % 2048) hx
      (toRat_norm x (by omega) (by omega)) (by omega) (by omega)


end ProofRound

end JuliaLean.Derived.Topic10.Group1.Scalar

end
