import JuliaLean.Spec.Pi

/-!
# Exact `Spec.Pi` consistency, constant brackets, and 967-row Payne-Hanek CF certificate

Pure integer/Machin arithmetic layer for `rem2pi` high-precision accuracy:
1. `piBounds_consistent`: every `Spec.Pi.piBounds d1` lower bound lies strictly
   below every `Spec.Pi.piBounds d2` upper bound, giving exact mutual exclusion
   of `rationalBelowPi` and `piBelowRational` without quantifying over depths.
2. Fixed-depth `depth = 300` (`bits = 1232`) literal enclosure `(piCertLo, piCertHi)`
   together with exact brackets for `Pio2CW`, Payne-Hanek's `π/2` constant,
   `pi1o2..pi4o2`, `INV_2PI`, and the `|q| ∈ {1, 2, 3}` midpoint margins.
3. 967-row continued-fraction table (`e ∈ [57, 1023]`) and sound Boolean verifier
   certifying that every `M ∈ [2^52, 2^53)` with `dist(M * θ_e, ℤ) ≤ 2 × 10⁻¹⁶`
   has both `+M * 2^(e - 52) mod 2π` and `-M * 2^(e - 52) mod 2π` strictly separated
   by `≥ 2⁻⁶⁸` from every IEEE-754 binary64 midpoint.
-/

namespace JuliaLean.Proofs.base.special.rem2pi.PiCert

open JuliaLean.Spec.Pi

set_option maxRecDepth 200000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

/-! ## Section 1: Global consistency of `Spec.Pi.piBounds` across all depths -/

private def atanTerm (q scale k : Nat) : Int :=
  (scale / ((2 * k + 1) * q ^ (2 * k + 1)) : Nat)

private def atanPrefix (q scale terms : Nat) : Int × Int :=
  (List.range terms).foldl (fun b k =>
    let t := atanTerm q scale k
    if k % 2 = 0 then (b.1 + t, b.2 + t + 1)
    else (b.1 - t - 1, b.2 - t)) (0, 0)

private theorem atanPrefix_succ (q scale k : Nat) :
    atanPrefix q scale (k + 1) =
      let b := atanPrefix q scale k
      let t := atanTerm q scale k
      if k % 2 = 0 then (b.1 + t, b.2 + t + 1)
      else (b.1 - t - 1, b.2 - t) := by
  unfold atanPrefix
  rw [List.range_succ, List.foldl_append]
  rfl

private theorem atanBounds_prefix (q bits n : Nat) :
    atanBounds q bits n =
      let b := atanPrefix q (2 ^ bits) n
      let t := atanTerm q (2 ^ bits) n
      if n % 2 = 0 then (b.1, b.2 + (t + 1))
      else (b.1 - (t + 1), b.2) := by
  let step (k : Nat) (b : Int × Int) :=
    let t := atanTerm q (2 ^ bits) k
    if k % 2 = 0 then (b.1 + t, b.2 + t + 1) else (b.1 - t - 1, b.2 - t)
  have hstep (k : Nat) (b : Int × Int) :
      (if k % 2 = 0 then pure (.yield (b.1 + atanTerm q (2 ^ bits) k,
        b.2 + atanTerm q (2 ^ bits) k + 1)) else pure
        (.yield (b.1 - atanTerm q (2 ^ bits) k - 1, b.2 - atanTerm q (2 ^ bits) k))) =
      (pure (ForInStep.yield (step k b)) : Id (ForInStep (Int × Int))) := by
    by_cases h : k % 2 = 0 <;> simp only [step, h, ite_true, ite_false]
  simp only [atanTerm] at hstep
  unfold atanBounds
  by_cases h : n % 2 = 0 <;>
    simp only [hstep, List.forIn_pure_yield_eq_foldl, pure_bind, h, ite_true,
      ite_false, Id.run_pure] <;> rfl

private def exactDenom (q k : Nat) : Nat := (2 * k + 1) * q ^ (2 * k + 1)

private theorem exactDenom_pos (q k : Nat) (hq : 0 < q) : 0 < exactDenom q k :=
  Nat.mul_pos (by omega) (Nat.pow_pos hq)

private theorem exactDenom_mono (q k : Nat) (hq : 0 < q) :
    exactDenom q k ≤ exactDenom q (k + 1) :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hq (by omega))

private def exactScale (q N : Nat) : Nat :=
  (List.range (N + 1)).foldl (fun acc k => acc * exactDenom q k) 1

private theorem exactScale_succ (q N : Nat) :
    exactScale q (N + 1) = exactScale q N * exactDenom q (N + 1) := by
  unfold exactScale
  rw [List.range_succ, List.foldl_append]
  rfl

private theorem exactScale_pos (q N : Nat) (hq : 0 < q) : 0 < exactScale q N := by
  induction N with
  | zero =>
    unfold exactScale
    simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil, Nat.one_mul]
    exact exactDenom_pos q 0 hq
  | succ N ih =>
    rw [exactScale_succ]
    exact Nat.mul_pos ih (exactDenom_pos q (N + 1) hq)

private theorem exactScale_dvd (q N k : Nat) (hk : k ≤ N) :
    exactDenom q k ∣ exactScale q N := by
  induction N with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    unfold exactScale
    simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil, Nat.one_mul]
    exact Nat.dvd_refl _
  | succ N ih =>
    rw [exactScale_succ]
    by_cases h : k = N + 1
    · subst h; exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

private def altTerm (q MS k : Nat) : Int := (MS / exactDenom q k : Nat)

private def altSum (q MS n : Nat) : Int :=
  (List.range n).foldl (fun acc k =>
    let t := altTerm q MS k
    if k % 2 = 0 then acc + t else acc - t) 0

private theorem altSum_succ (q MS n : Nat) :
    altSum q MS (n + 1) =
      if n % 2 = 0 then altSum q MS n + altTerm q MS n
      else altSum q MS n - altTerm q MS n := by
  unfold altSum
  rw [List.range_succ, List.foldl_append]
  rfl

private theorem altTerm_pos (q MS k : Nat) (hMS : 0 < MS) (hdvd : exactDenom q k ∣ MS) :
    0 < altTerm q MS k := by
  obtain ⟨c, hc⟩ := hdvd
  have hc_pos : 0 < c := by
    by_cases h : c = 0
    · rw [h, Nat.mul_zero] at hc; omega
    · omega
  unfold altTerm
  rw [hc, Nat.mul_div_cancel_left c (by
    by_cases h : exactDenom q k = 0
    · rw [h, Nat.zero_mul] at hc; omega
    · omega)]
  exact Int.natCast_pos.mpr hc_pos

private theorem altTerm_antitone (q MS k : Nat) (hq : 0 < q) :
    altTerm q MS (k + 1) ≤ altTerm q MS k :=
  Int.ofNat_le.mpr (Nat.div_le_div_left (exactDenom_mono q k hq) (exactDenom_pos q k hq))

private theorem mul_atanTerm_bounds (q M S k : Nat) (hq : 0 < q) (hM : 0 < M)
    (hdvd : exactDenom q k ∣ M) :
    (M : Int) * atanTerm q S k ≤ altTerm q (M * S) k ∧
    altTerm q (M * S) k < (M : Int) * (atanTerm q S k + 1) := by
  let d := exactDenom q k
  have hd : 0 < d := exactDenom_pos q k hq
  constructor
  · change (M : Int) * ((S / d : Nat) : Int) ≤ ((M * S / d : Nat) : Int)
    rw [← Int.natCast_mul]
    exact Int.ofNat_le.mpr (Nat.mul_div_le_mul_div_assoc M S d)
  · have hlt : S < (S / d + 1) * d := by
      have := Nat.div_add_mod S d
      have := Nat.mod_lt S hd
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (S / d) d]; omega
    have hltM : M * S < (M * (S / d + 1)) * d := by
      rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hlt hM
    obtain ⟨c, hc⟩ := hdvd
    have heq : (M * S / d) * d = M * S := by
      rw [hc, Nat.mul_assoc, Nat.mul_div_cancel_left _ hd]
      dsimp [d]; ac_rfl
    have hnat : M * S / d < M * (S / d + 1) :=
      Nat.lt_of_mul_lt_mul_right (by rw [heq]; exact hltM)
    change ((M * S / d : Nat) : Int) < (M : Int) * (((S / d : Nat) : Int) + 1)
    rw [← Int.natCast_one, ← Int.natCast_add, ← Int.natCast_mul]
    exact Int.ofNat_lt.mpr hnat

private theorem atanPrefix_mul_bounds (q M S N n : Nat) (hq : 0 < q) (hM : 0 < M)
    (hdvd : ∀ k ≤ N, exactDenom q k ∣ M) (hn : n ≤ N) :
    (M : Int) * (atanPrefix q S n).1 ≤ altSum q (M * S) n ∧
    altSum q (M * S) n ≤ (M : Int) * (atanPrefix q S n).2 := by
  induction n with
  | zero => simp [atanPrefix, altSum]
  | succ n ih =>
    obtain ⟨hL, hU⟩ := ih (by omega)
    obtain ⟨htL, htU⟩ := mul_atanTerm_bounds q M S n hq hM (hdvd n (by omega))
    rw [atanPrefix_succ, altSum_succ]
    by_cases he : n % 2 = 0
    · simp only [he, ite_true, Int.mul_add, Int.mul_one] at *
      constructor <;> omega
    · simp only [he, ite_false, Int.mul_sub, Int.mul_add, Int.mul_one] at *
      constructor <;> omega

private def loExact (q MS n : Nat) : Int :=
  if n % 2 = 0 then altSum q MS n else altSum q MS n - altTerm q MS n

private def hiExact (q MS n : Nat) : Int :=
  if n % 2 = 0 then altSum q MS n + altTerm q MS n else altSum q MS n

private theorem atanBounds_mul_bounds (q M b N n : Nat) (hq : 0 < q) (hM : 0 < M)
    (hdvd : ∀ k ≤ N, exactDenom q k ∣ M) (hn : n ≤ N) :
    (M : Int) * (atanBounds q b n).1 ≤ loExact q (M * 2 ^ b) n ∧
    hiExact q (M * 2 ^ b) n ≤ (M : Int) * (atanBounds q b n).2 := by
  obtain ⟨hL, hU⟩ := atanPrefix_mul_bounds q M (2 ^ b) N n hq hM hdvd hn
  obtain ⟨htL, htU⟩ := mul_atanTerm_bounds q M (2 ^ b) n hq hM (hdvd n hn)
  rw [atanBounds_prefix, loExact, hiExact]
  by_cases he : n % 2 = 0
  · simp only [he, ite_true, Int.mul_add] at *
    constructor <;> omega
  · simp only [he, ite_false, Int.mul_sub, Int.mul_add] at *
    constructor <;> omega

private theorem loExact_step (q MS n : Nat) (hq : 0 < q) :
    loExact q MS n ≤ loExact q MS (n + 1) := by
  have hant := altTerm_antitone q MS n hq
  unfold loExact
  rw [altSum_succ]
  by_cases he : n % 2 = 0
  · have hodd : ¬ (n + 1) % 2 = 0 := by omega
    simp only [he, hodd, ite_true, ite_false]; omega
  · have hev : (n + 1) % 2 = 0 := by omega
    simp only [he, hev, ite_true, ite_false]; omega

private theorem hiExact_step (q MS n : Nat) (hq : 0 < q) :
    hiExact q MS (n + 1) ≤ hiExact q MS n := by
  have hant := altTerm_antitone q MS n hq
  unfold hiExact
  rw [altSum_succ]
  by_cases he : n % 2 = 0
  · have hodd : ¬ (n + 1) % 2 = 0 := by omega
    simp only [he, hodd, ite_true, ite_false]; omega
  · have hev : (n + 1) % 2 = 0 := by omega
    simp only [he, hev, ite_true, ite_false]; omega

private theorem loExact_le (q MS n N : Nat) (hq : 0 < q) (h : n ≤ N) :
    loExact q MS n ≤ loExact q MS N := by
  induction N with
  | zero => have hn0 : n = 0 := (by omega); subst hn0; exact Int.le_refl _
  | succ N ih =>
    by_cases heq : n = N + 1
    · subst heq; exact Int.le_refl _
    · exact Int.le_trans (ih (by omega)) (loExact_step q MS N hq)

private theorem hiExact_le (q MS m N : Nat) (hq : 0 < q) (h : m ≤ N) :
    hiExact q MS N ≤ hiExact q MS m := by
  induction N with
  | zero => have hm0 : m = 0 := (by omega); subst hm0; exact Int.le_refl _
  | succ N ih =>
    by_cases heq : m = N + 1
    · subst heq; exact Int.le_refl _
    · exact Int.le_trans (hiExact_step q MS N hq) (ih (by omega))

private theorem loExact_lt_hiExact_self (q MS N : Nat) (hMS : 0 < MS) (hdvd : exactDenom q N ∣ MS) :
    loExact q MS N < hiExact q MS N := by
  have hpos := altTerm_pos q MS N hMS hdvd
  unfold loExact hiExact
  by_cases he : N % 2 = 0 <;> simp only [he, ite_true, ite_false] <;> omega

theorem atanBounds_consistent (q : Nat) (hq : 0 < q) (b1 n1 b2 n2 : Nat) :
    (atanBounds q b1 n1).1 * ((2 ^ b2 : Nat) : Int) <
    (atanBounds q b2 n2).2 * ((2 ^ b1 : Nat) : Int) := by
  let N := max n1 n2
  let E := exactScale q N
  have hE_pos : 0 < E := exactScale_pos q N hq
  let M1 := E * 2 ^ b2
  let M2 := E * 2 ^ b1
  have hM1_pos : 0 < M1 := Nat.mul_pos hE_pos (Nat.two_pow_pos b2)
  have hM2_pos : 0 < M2 := Nat.mul_pos hE_pos (Nat.two_pow_pos b1)
  have hdvd1 : ∀ k ≤ N, exactDenom q k ∣ M1 := fun k hk =>
    Nat.dvd_trans (exactScale_dvd q N k hk) (Nat.dvd_mul_right _ _)
  have hdvd2 : ∀ k ≤ N, exactDenom q k ∣ M2 := fun k hk =>
    Nat.dvd_trans (exactScale_dvd q N k hk) (Nat.dvd_mul_right _ _)
  have hMS_eq : M1 * 2 ^ b1 = M2 * 2 ^ b2 := by dsimp [M1, M2]; ac_rfl
  have h1 := (atanBounds_mul_bounds q M1 b1 N n1 hq hM1_pos hdvd1 (Nat.le_max_left _ _)).1
  have h2 := (atanBounds_mul_bounds q M2 b2 N n2 hq hM2_pos hdvd2 (Nat.le_max_right _ _)).2
  rw [hMS_eq] at h1
  have hlo := loExact_le q (M2 * 2 ^ b2) n1 N hq (Nat.le_max_left _ _)
  have hhi := hiExact_le q (M2 * 2 ^ b2) n2 N hq (Nat.le_max_right _ _)
  have hmid := loExact_lt_hiExact_self q (M2 * 2 ^ b2) N
    (Nat.mul_pos hM2_pos (Nat.two_pow_pos b2)) (Nat.dvd_trans (hdvd2 N (Nat.le_refl _)) (Nat.dvd_mul_right _ _))
  have hlt : (M1 : Int) * (atanBounds q b1 n1).1 < (M2 : Int) * (atanBounds q b2 n2).2 :=
    Int.lt_of_le_of_lt (Int.le_trans h1 hlo) (Int.lt_of_lt_of_le hmid (Int.le_trans hhi h2))
  have hL : (M1 : Int) * (atanBounds q b1 n1).1 =
      (E : Int) * ((atanBounds q b1 n1).1 * ((2 ^ b2 : Nat) : Int)) := by
    dsimp [M1]; ac_rfl
  have hR : (M2 : Int) * (atanBounds q b2 n2).2 =
      (E : Int) * ((atanBounds q b2 n2).2 * ((2 ^ b1 : Nat) : Int)) := by
    dsimp [M2]; ac_rfl
  rw [hL, hR] at hlt
  exact (Int.mul_lt_mul_left (Int.natCast_pos.mpr hE_pos)).mp hlt

theorem piBounds_consistent (d1 d2 : Nat) :
    (piBounds d1).1 * ((piBounds d2).2.2 : Int) <
    (piBounds d2).2.1 * ((piBounds d1).2.2 : Int) := by
  unfold piBounds
  dsimp only
  have h5 := atanBounds_consistent 5 (by decide) (4 * d1 + 32) (d1 + 1) (4 * d2 + 32) (d2 + 1)
  have h239 := atanBounds_consistent 239 (by decide) (4 * d2 + 32) (d2 + 1) (4 * d1 + 32) (d1 + 1)
  simp only [Int.sub_mul]
  have s1 : 16 * (atanBounds 5 (4 * d1 + 32) (d1 + 1)).1 * ((2 ^ (4 * d2 + 32) : Nat) : Int) =
      16 * ((atanBounds 5 (4 * d1 + 32) (d1 + 1)).1 * ((2 ^ (4 * d2 + 32) : Nat) : Int)) := by ac_rfl
  have s2 : 16 * (atanBounds 5 (4 * d2 + 32) (d2 + 1)).2 * ((2 ^ (4 * d1 + 32) : Nat) : Int) =
      16 * ((atanBounds 5 (4 * d2 + 32) (d2 + 1)).2 * ((2 ^ (4 * d1 + 32) : Nat) : Int)) := by ac_rfl
  have s3 : 4 * (atanBounds 239 (4 * d1 + 32) (d1 + 1)).2 * ((2 ^ (4 * d2 + 32) : Nat) : Int) =
      4 * ((atanBounds 239 (4 * d1 + 32) (d1 + 1)).2 * ((2 ^ (4 * d2 + 32) : Nat) : Int)) := by ac_rfl
  have s4 : 4 * (atanBounds 239 (4 * d2 + 32) (d2 + 1)).1 * ((2 ^ (4 * d1 + 32) : Nat) : Int) =
      4 * ((atanBounds 239 (4 * d2 + 32) (d2 + 1)).1 * ((2 ^ (4 * d1 + 32) : Nat) : Int)) := by ac_rfl
  rw [s1, s2, s3, s4]
  omega

theorem rationalBelowPi_not_piBelowRational {n : Int} {d : Nat}
    (h : rationalBelowPi n d) : ¬ piBelowRational n d := by
  rintro ⟨hd, d2, h2⟩
  obtain ⟨_, d1, h1⟩ := h
  have hc := piBounds_consistent d1 d2
  have hden1 : (0 : Int) < ((piBounds d1).2.2 : Int) := by
    unfold piBounds; dsimp only; exact Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hden2 : (0 : Int) < ((piBounds d2).2.2 : Int) := by
    unfold piBounds; dsimp only; exact Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hdI : (0 : Int) < (d : Int) := Int.natCast_pos.mpr hd
  generalize (piBounds d1).1 = lo1 at hc h1
  generalize (piBounds d1).2.2 = den1 at hc h1 hden1
  generalize (piBounds d2).2.1 = hi2 at hc h2
  generalize (piBounds d2).2.2 = den2 at hc h2 hden2
  have a1 := Int.mul_lt_mul_of_pos_right h1 hden2
  have a2 := Int.mul_lt_mul_of_pos_right h2 hden1
  have a3 := Int.mul_lt_mul_of_pos_right hc hdI
  have eq1 : n * (den1 : Int) * (den2 : Int) = n * (den2 : Int) * (den1 : Int) := by ac_rfl
  have eq2 : lo1 * (d : Int) * (den2 : Int) = lo1 * (den2 : Int) * (d : Int) := by ac_rfl
  have eq3 : hi2 * (d : Int) * (den1 : Int) = hi2 * (den1 : Int) * (d : Int) := by ac_rfl
  rw [eq1, eq2] at a1; rw [eq3] at a2
  omega

theorem piBelowRational_not_rationalBelowPi {n : Int} {d : Nat}
    (h : piBelowRational n d) : ¬ rationalBelowPi n d :=
  fun hr => rationalBelowPi_not_piBelowRational hr h

/-! ## Section 2: Fixed `depth = 300` (`bits = 1232`) literal enclosure & constant certificates -/

abbrev piCertDepth : Nat := 300
abbrev piCertBits : Nat := 1232

def piCertLo : Int :=
  232329592519550729372404897283689990378567541410133615751001278907540377479716300906421842432672392168160697829282726873339058764882683184765749629236933744299449495816029059796525466416771530896183237242636464174098230130194776666509438182253491514550376315633761590386215335118104418489759597180117458892815032896542469520146305078975348672648945604357245817716005039940

def piCertHi : Int :=
  232329592519550729372404897283689990378567541410133615751001278907540377479716300906421842432672392168160697829282726873339058764882683184765749629236933744299449495816029059796525466416771530896183237242636464174098230130194776666509438182253491514550376315633761590386215335118104418489759597180117458892815032896542469520146305078975348672648945604357245817716005045980

theorem piCert_eq : piBounds piCertDepth = (piCertLo, piCertHi, 2 ^ piCertBits) := by
  decide +kernel

def twoPiLo : Int := 2 * piCertLo
def twoPiHi : Int := 2 * piCertHi

theorem rationalBelowPi_of_piCert {n : Int} {d : Nat} (hd : 0 < d)
    (h : n * ((2 ^ piCertBits : Nat) : Int) < piCertLo * (d : Int)) :
    rationalBelowPi n d :=
  ⟨hd, piCertDepth, by rw [piCert_eq]; exact h⟩

theorem piBelowRational_of_piCert {n : Int} {d : Nat} (hd : 0 < d)
    (h : piCertHi * (d : Int) < n * ((2 ^ piCertBits : Nat) : Int)) :
    piBelowRational n d :=
  ⟨hd, piCertDepth, by rw [piCert_eq]; exact h⟩

theorem not_rationalBelowPi_of_piCert {n : Int} {d : Nat} (hd : 0 < d)
    (h : piCertHi * (d : Int) < n * ((2 ^ piCertBits : Nat) : Int)) :
    ¬ rationalBelowPi n d :=
  piBelowRational_not_rationalBelowPi (piBelowRational_of_piCert hd h)

theorem not_piBelowRational_of_piCert {n : Int} {d : Nat} (hd : 0 < d)
    (h : n * ((2 ^ piCertBits : Nat) : Int) < piCertLo * (d : Int)) :
    ¬ piBelowRational n d :=
  rationalBelowPi_not_piBelowRational (rationalBelowPi_of_piCert hd h)

/-- `Pio2CW_num / 2^156` approximates `π/2` to `< 2^(-156)` against `(piCertLo, piCertHi)`. -/
theorem pio2CW_piCert :
    let pio2CW : Int := 143482587720256841293275162491978472764192344513
    piCertHi < 2 * pio2CW * ((2 ^ (piCertBits - 156) : Nat) : Int) + 2 * ((2 ^ (piCertBits - 156) : Nat) : Int) ∧
    2 * pio2CW * ((2 ^ (piCertBits - 156) : Nat) : Int) < piCertLo + 2 * ((2 ^ (piCertBits - 156) : Nat) : Int) := by
  decide +kernel

/-- Payne-Hanek `π/2` multiplier `949488118409084645196998 / 2^207` approximates `(π/2) / 2^128` to `< 2^(-206)`. -/
theorem pio2PH_piCert :
    let c : Int := 949488118409084645196998
    piCertHi < 2 * c * ((2 ^ (piCertBits - 79) : Nat) : Int) + ((2 ^ (piCertBits - 77) : Nat) : Int) ∧
    2 * c * ((2 ^ (piCertBits - 79) : Nat) : Int) < piCertLo + ((2 ^ (piCertBits - 77) : Nat) : Int) := by
  decide +kernel

/-- `pi1o2`, `pi2o2`, `pi3o2`, `pi4o2` double-double constants approximate `k * (π/2)` to `< 2^(-105)`. -/
theorem piMultiples_piCert :
    let p1 : Int := 7074237752028440 * ((2 ^ 54 : Nat) : Int) + 4967757600021511
    let p3 : Int := 5305678314021330 * ((2 ^ 55 : Nat) : Int) + 7451636400032266
    piCertHi < 2 * p1 * ((2 ^ (piCertBits - 106) : Nat) : Int) + ((2 ^ (piCertBits - 104) : Nat) : Int) ∧
    2 * p1 * ((2 ^ (piCertBits - 106) : Nat) : Int) < piCertLo + ((2 ^ (piCertBits - 104) : Nat) : Int) ∧
    3 * piCertHi < 2 * p3 * ((2 ^ (piCertBits - 105) : Nat) : Int) + ((2 ^ (piCertBits - 104) : Nat) : Int) ∧
    2 * p3 * ((2 ^ (piCertBits - 105) : Nat) : Int) < 3 * piCertLo + ((2 ^ (piCertBits - 104) : Nat) : Int) := by
  decide +kernel

/-- Exact 1216-bit integer formed by the 19 `INV_2PI` words. -/
def inv2piNat : Nat :=
  179595255349906183074933898846318654654869277528733484992656216775313459674602321605207657339024684122198042553322901936271220119680461151382163293645421730575121550673626471355472740095241065683196206579285460510743303284007586519802489532445132456529507280756031173349975831140234198176009117936378390856337467857220296280707824293642441676734137022136783548111594

theorem inv2pi_piCert :
    (inv2piNat : Int) * twoPiLo < ((2 ^ (1216 + piCertBits) : Nat) : Int) ∧
    ((2 ^ (1216 + piCertBits) : Nat) : Int) < ((inv2piNat + 1 : Nat) : Int) * twoPiHi := by
  decide +kernel

/-- For `q ∈ {-3, -2, -1, 1, 2, 3}`, `2*q*π` stays strictly separated by `> 2^(-55)` from
every odd multiple of `2^(-51)` (every Float64 midpoint in `[4, 8)`). -/
def checkSmallQMid (q : Int) : Bool :=
  let aLo := if q ≥ 0 then q * twoPiLo else q * twoPiHi
  let aHi := if q ≥ 0 then q * twoPiHi else q * twoPiLo
  let unit : Int := ((2 ^ (piCertBits - 50) : Nat) : Int)
  let half : Int := ((2 ^ (piCertBits - 51) : Nat) : Int)
  let margin : Int := ((2 ^ (piCertBits - 55) : Nat) : Int)
  let k := aLo / unit
  decide (aHi / unit = k) &&
    (decide (aHi + margin ≤ k * unit + half) || decide (k * unit + half + margin ≤ aLo))

theorem smallQMid_ok :
    checkSmallQMid (-3) = true ∧ checkSmallQMid (-2) = true ∧ checkSmallQMid (-1) = true ∧
    checkSmallQMid 1 = true ∧ checkSmallQMid 2 = true ∧ checkSmallQMid 3 = true := by
  decide +kernel

theorem smallQMid_sound (q : Int) (hok : checkSmallQMid q = true) :
    let aLo := if q ≥ 0 then q * twoPiLo else q * twoPiHi
    let aHi := if q ≥ 0 then q * twoPiHi else q * twoPiLo
    let unit : Int := ((2 ^ (piCertBits - 50) : Nat) : Int)
    let half : Int := ((2 ^ (piCertBits - 51) : Nat) : Int)
    let margin : Int := ((2 ^ (piCertBits - 55) : Nat) : Int)
    ∀ m : Int, aHi + margin ≤ m * unit + half ∨ m * unit + half + margin ≤ aLo := by
  unfold checkSmallQMid at hok
  dsimp only at hok ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨hk_eq, hsep⟩
  let aLo := if q ≥ 0 then q * twoPiLo else q * twoPiHi
  let aHi := if q ≥ 0 then q * twoPiHi else q * twoPiLo
  let unit : Int := ((2 ^ (piCertBits - 50) : Nat) : Int)
  let half : Int := ((2 ^ (piCertBits - 51) : Nat) : Int)
  let margin : Int := ((2 ^ (piCertBits - 55) : Nat) : Int)
  let k := aLo / unit
  change aHi / unit = k at hk_eq
  change aHi + margin ≤ k * unit + half ∨ k * unit + half + margin ≤ aLo at hsep
  change ∀ m : Int, aHi + margin ≤ m * unit + half ∨ m * unit + half + margin ≤ aLo
  have hunit_pos : 0 < unit := by decide
  have hremLo : k * unit + aLo % unit = aLo := by
    rw [Int.mul_comm]; exact Int.mul_ediv_add_emod aLo unit
  have hmodLo_nn : 0 ≤ aLo % unit := Int.emod_nonneg aLo (Int.ne_of_gt hunit_pos)
  have hremHi : k * unit + aHi % unit = aHi := by
    rw [← hk_eq, Int.mul_comm]; exact Int.mul_ediv_add_emod aHi unit
  have hmodHi_lt : aHi % unit < unit := Int.emod_lt_of_pos aHi hunit_pos
  have haLo_ge : k * unit ≤ aLo := by omega
  have haHi_lt : aHi < (k + 1) * unit := by
    rw [Int.add_mul, Int.one_mul]; omega
  intro m
  by_cases hm : m = k
  · subst hm; exact hsep
  · by_cases hlt : m < k
    · right
      have h1 : (m + 1) * unit ≤ k * unit := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hunit_pos)
      rw [Int.add_mul, Int.one_mul] at h1
      have hmh : half + margin ≤ unit := by decide
      omega
    · left
      have h1 : (k + 1) * unit ≤ m * unit := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hunit_pos)
      have hmh : margin ≤ half := by decide
      omega

/-! ## Section 3: Parameterized CF Diophantine verifier + 967-row Payne-Hanek & 1022-row `2π`-separation certificates -/

def pi4hNum : Nat := 884279719003555
def cfShiftBits : Nat := 128
def cfScale : Nat := 2 ^ cfShiftBits
def cfInvTol : Nat := 5000000000000000
def near2piInvTol : Nat := 2 ^ 62
def cfMMin : Nat := 2 ^ 52
def cfMMax : Nat := 2 ^ 53

def twoPiLoNat : Nat := 464659185039101458744809794567379980757135082820267231502002557815080754959432601812843684865344784336321395658565453746678117529765366369531499258473867488598898991632058119593050932833543061792366474485272928348196460260389553333018876364506983029100752631267523180772430670236208836979519194360234917785630065793084939040292610157950697345297891208714491635432010079880
def twoPiHiNat : Nat := 464659185039101458744809794567379980757135082820267231502002557815080754959432601812843684865344784336321395658565453746678117529765366369531499258473867488598898991632058119593050932833543061792366474485272928348196460260389553333018876364506983029100752631267523180772430670236208836979519194360234917785630065793084939040292610157950697345297891208714491635432010091960
def epsLoNat : Nat := 18113213468408336967990443429771846800429661592921310514886024972096423610964865841333557372008742828213058661525219858321795394339211147203567800588593857783421877707190194414945911101134054492872275432504297797837521670176349024260344060646104163827920882415151912134802033123508470648155519188769493230915295693348588233210078025733832942956523128938120
def epsHiNat : Nat := 18113213468408336967990443429771846800429661592921310514886024972096423610964865841333557372008742828213058661525219858321795394339211147203567800588593857783421877707190194414945911101134054492872275432504297797837521670176349024260344060646104163827920882415151912134802033123508470648155519188769493230915295693348588233210078025733832942956523128950200
def dLoNat : Nat := 410888693578797505354164503534328294769831854112939250196924819769990483050867529614381087143096298030734185954959701943786223140739333016999680203375664391525344702951748791300663439853886628522376707987529677534845445296129779468083130275400858631986804684134209187723587240931102405022255764359437108609415691950188576921576495946537428493465579938397155017854648334805414749553973400
def dHiNat : Nat := 410888693578797505354164503534328294769831854112939250196924819769990483050867529614381087143096298030734185954959701943786223140739333016999680203375664391525344702951748791300663439853886628522376707987529677534845445296129779468083130275400858631986804684134209187723587240931102405022255764359437108609415691950188576921576495946537428493465579938397155017854648345487513755116917800

theorem eps_d_pos :
    0 < twoPiLo ∧ 0 < twoPiHi ∧
    (twoPiLoNat : Int) = twoPiLo ∧ (twoPiHiNat : Int) = twoPiHi ∧
    0 < twoPiLoNat ∧ 0 < twoPiHiNat ∧
    (epsLoNat : Int) = twoPiLo - (pi4hNum : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) ∧
    (epsHiNat : Int) = twoPiHi - (pi4hNum : Int) * ((2 ^ (piCertBits - 47) : Nat) : Int) ∧
    (dLoNat : Int) = twoPiLo * (pi4hNum : Int) ∧
    (dHiNat : Int) = twoPiHi * (pi4hNum : Int) ∧
    0 < dLoNat ∧ 0 < dHiNat := by
  decide +kernel

def thetaLo (e : Nat) : Nat := (epsLoNat * 2 ^ (e - 5 + cfShiftBits)) / dLoNat
def thetaHi (e : Nat) : Nat := (epsHiNat * 2 ^ (e - 5 + cfShiftBits) + dHiNat - 1) / dHiNat

def gammaLo (e : Nat) : Nat := (2 ^ (piCertBits + e - 52 + cfShiftBits)) / twoPiHiNat
def gammaHi (e : Nat) : Nat := (2 ^ (piCertBits + e - 52 + cfShiftBits) + twoPiLoNat - 1) / twoPiLoNat

def allIntRange (lo : Int) : Nat → (Int → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p lo && allIntRange (lo + 1) n p

theorem allIntRange_sound (lo : Int) (n : Nat) (p : Int → Bool)
    (h : allIntRange lo n p = true) :
    ∀ x : Int, lo ≤ x → x < lo + (n : Int) → p x = true := by
  induction n generalizing lo with
  | zero => intro x h1 h2; omega
  | succ n ih =>
    simp only [allIntRange, Bool.and_eq_true] at h
    intro x h1 h2
    by_cases heq : x = lo
    · subst heq; exact h.1
    · exact ih (lo + 1) h.2 x (by omega) (by omega)

/-- Certify that `[aLo, aHi] / 2^1232` lies in a single Float64 binade `[2^er, 2^(er+1))`
with `er ≥ -10`, inside a single ULP cell `[q * ulp, (q+1) * ulp)`, at distance
`≥ 2^(-68)` from the cell midpoint `(q + 1/2) * ulp`. -/
def checkMidpointHalf (aLo aHi : Nat) : Bool :=
  if aLo = 0 then false
  else
    let b := Nat.log2 aLo
    if b < 1222 then false
    else if aHi < aLo then false
    else if 2 ^ (b + 1) ≤ aHi then false
    else
      let half := 2 ^ (b - 53)
      let ulp := 2 ^ (b - 52)
      let margin := 2 ^ (piCertBits - 68)
      let q := aLo / ulp
      if (q + 1) * ulp ≤ aHi then false
      else
        let mid := q * ulp + half
        decide (aHi + margin ≤ mid) || decide (mid + margin ≤ aLo)

/-- Certify both `+M * 2^(e - 52) mod 2π` and `-M * 2^(e - 52) mod 2π` against `(twoPiLo, twoPiHi)`. -/
def checkMidpointPair (e M : Nat) : Bool :=
  let tLo := twoPiLoNat
  let tHi := twoPiHiNat
  let xS := M * 2 ^ (piCertBits + e - 52)
  let qLo := xS / tHi
  let qHi := xS / tLo
  if qLo != qHi then false
  else if xS < qLo * tHi then false
  else if xS < qLo * tLo then false
  else
    let rLo := xS - qLo * tHi
    let rHi := xS - qLo * tLo
    if tLo ≤ rHi then false
    else
      checkMidpointHalf rLo rHi && checkMidpointHalf (tLo - rHi) (tHi - rLo)

private def checkRowU (fLoN fHiN invTol : Nat) (checkCand : Nat → Bool)
    (q1 q2 : Nat) (v u : Int) : Bool :=
  let mInt : Int := u * (q1 : Int) + v * (q2 : Int)
  if mInt < (cfMMin : Int) || (cfMMax : Int) ≤ mInt then true
  else
    let M := mInt.toNat
    let remLo := (M * fLoN) % cfScale
    let dEst := min remLo (cfScale - remLo)
    let wInt := M * (fHiN - fLoN)
    if cfScale + wInt * invTol < dEst * invTol then true
    else checkCand M

private def checkRowV (fLoN fHiN invTol : Nat) (checkCand : Nat → Bool)
    (q1 q2 : Nat) (e1Lo e1Hi e2Lo e2Hi : Int) (v : Int) : Bool :=
  let S : Int := (cfScale : Int)
  let invT : Int := (invTol : Int)
  let uLoM : Int := ((cfMMin : Int) - v * (q2 : Int) + (q1 : Int) - 1) / (q1 : Int)
  let uHiM : Int := ((cfMMax : Int) - 1 - v * (q2 : Int)) / (q1 : Int)
  let uPair :=
    if 0 < e1Lo then
      let dHiU := e1Hi * invT
      let dLoU := e1Lo * invT
      ((-S - v * e2Hi * invT + dHiU - 1) / dHiU, (S - v * e2Lo * invT) / dLoU)
    else
      let d1 := (-e1Hi) * invT
      let d2 := (-e1Lo) * invT
      ((-S + v * e2Lo * invT + d2 - 1) / d2, (S + v * e2Hi * invT) / d1)
  let uLo := max uLoM uPair.1
  let uHi := min uHiM uPair.2
  if uHi < uLo then true
  else
    allIntRange uLo (uHi - uLo + 1).toNat (checkRowU fLoN fHiN invTol checkCand q1 q2 v)

/-- Generic unimodular continued-fraction Diophantine row checker for `[nLo, nHi] / 2^128`. -/
def checkRowGen (nLo nHi invTol : Nat) (checkCand : Nat → Bool) (p1 q1 p2 q2 : Nat) : Bool :=
  let kInt := nLo / cfScale
  if nHi < nLo then false
  else if nHi / cfScale != kInt then false
  else if q1 = 0 then false
  else if invTol = 0 then false
  else
    let det : Int := (p1 : Int) * (q2 : Int) - (p2 : Int) * (q1 : Int)
    if det != 1 && det != -1 then false
    else
      let fLoN := nLo - kInt * cfScale
      let fHiN := nHi - kInt * cfScale
      let fLo : Int := (fLoN : Int)
      let fHi : Int := (fHiN : Int)
      let S : Int := (cfScale : Int)
      let e1Lo : Int := (q1 : Int) * fLo - (p1 : Int) * S
      let e1Hi : Int := (q1 : Int) * fHi - (p1 : Int) * S
      let e2Lo : Int := (q2 : Int) * fLo - (p2 : Int) * S
      let e2Hi : Int := (q2 : Int) * fHi - (p2 : Int) * S
      if !((0 < e1Lo && 0 < e1Hi) || (e1Lo < 0 && e1Hi < 0)) then false
      else
        let e1Max : Nat := max e1Lo.natAbs e1Hi.natAbs
        let vMax : Nat := (cfMMax * e1Max) / cfScale + q1 / invTol + 2
        allIntRange (-(vMax : Int)) (2 * vMax + 1)
          (checkRowV fLoN fHiN invTol checkCand q1 q2 e1Lo e1Hi e2Lo e2Hi)

def checkRowsGen (f : Nat → Nat → Nat → Nat → Nat → Bool) (e : Nat) :
    List (Nat × Nat × Nat × Nat) → Bool
  | [] => true
  | (p1, q1, p2, q2) :: rest => f e p1 q1 p2 q2 && checkRowsGen f (e + 1) rest

theorem checkRowsGen_sound (f : Nat → Nat → Nat → Nat → Nat → Bool) (e0 : Nat)
    (rows : List (Nat × Nat × Nat × Nat)) (hok : checkRowsGen f e0 rows = true) :
    ∀ i : Nat, i < rows.length → ∃ p1 q1 p2 q2, f (e0 + i) p1 q1 p2 q2 = true := by
  induction rows generalizing e0 with
  | nil => intro i hi; simp at hi
  | cons r rest ih =>
    rcases r with ⟨p1, q1, p2, q2⟩
    simp only [checkRowsGen, Bool.and_eq_true] at hok
    intro i hi
    cases i with
    | zero => exact ⟨p1, q1, p2, q2, hok.1⟩
    | succ j =>
      have hj : j < rest.length := by simp at hi; omega
      have h := ih (e0 + 1) hok.2 j hj
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using h

private theorem int_le_ediv_of_mul_le {u d rhs : Int} (hd : 0 < d) (h : u * d ≤ rhs) :
    u ≤ rhs / d := by
  have hrem := Int.mul_ediv_add_emod rhs d
  have hmod_lt : rhs % d < d := Int.emod_lt_of_pos rhs hd
  have hmod_nn : 0 ≤ rhs % d := Int.emod_nonneg rhs (Int.ne_of_gt hd)
  by_cases hle : u ≤ rhs / d
  · exact hle
  · exfalso
    have h1 : (rhs / d + 1) * d ≤ u * d := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hd)
    rw [Int.add_mul, Int.one_mul, Int.mul_comm (rhs / d) d] at h1
    omega

private theorem int_ediv_le_of_le_mul {u d lhs : Int} (hd : 0 < d) (h : lhs ≤ u * d) :
    (lhs + d - 1) / d ≤ u := by
  have hrem := Int.mul_ediv_add_emod (lhs + d - 1) d
  have hmod_lt : (lhs + d - 1) % d < d := Int.emod_lt_of_pos (lhs + d - 1) hd
  have hmod_nn : 0 ≤ (lhs + d - 1) % d := Int.emod_nonneg (lhs + d - 1) (Int.ne_of_gt hd)
  by_cases hle : (lhs + d - 1) / d ≤ u
  · exact hle
  · exfalso
    have h1 : (u + 1) * d ≤ ((lhs + d - 1) / d) * d := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hd)
    rw [Int.add_mul, Int.one_mul, Int.mul_comm ((lhs + d - 1) / d) d] at h1
    omega

/-- Unpacking `checkMidpointHalf aLo aHi = true` into explicit binade & midpoint separation. -/
theorem checkMidpointHalf_sound (aLo aHi : Nat) (h : checkMidpointHalf aLo aHi = true) :
    ∃ b q : Nat,
      1222 ≤ b ∧
      2 ^ b ≤ aLo ∧ aLo ≤ aHi ∧ aHi < 2 ^ (b + 1) ∧
      q * 2 ^ (b - 52) ≤ aLo ∧ aHi < (q + 1) * 2 ^ (b - 52) ∧
      (aHi + 2 ^ (piCertBits - 68) ≤ q * 2 ^ (b - 52) + 2 ^ (b - 53) ∨
        q * 2 ^ (b - 52) + 2 ^ (b - 53) + 2 ^ (piCertBits - 68) ≤ aLo) := by
  unfold checkMidpointHalf at h
  by_cases hz : aLo = 0
  · simp [hz] at h
  simp only [hz, ite_false] at h
  let b := Nat.log2 aLo
  change (if b < 1222 then false else _) = true at h
  by_cases hb : b < 1222
  · simp only [hb, ite_true] at h; exact absurd h (by decide)
  simp only [hb, ite_false] at h
  by_cases hle : aHi < aLo
  · simp only [hle, ite_true] at h; exact absurd h (by decide)
  simp only [hle, ite_false] at h
  change (if 2 ^ (b + 1) ≤ aHi then false else _) = true at h
  by_cases hhi : 2 ^ (b + 1) ≤ aHi
  · simp only [hhi, ite_true] at h; exact absurd h (by decide)
  simp only [hhi, ite_false] at h
  let ulp := 2 ^ (b - 52)
  let q := aLo / ulp
  change (if (q + 1) * ulp ≤ aHi then false else decide (aHi + 2 ^ (piCertBits - 68) ≤ q * ulp + 2 ^ (b - 53)) || decide (q * ulp + 2 ^ (b - 53) + 2 ^ (piCertBits - 68) ≤ aLo)) = true at h
  by_cases hq : (q + 1) * ulp ≤ aHi
  · simp only [hq, ite_true] at h; exact absurd h (by decide)
  simp only [hq, ite_false, Bool.or_eq_true, decide_eq_true_eq] at h
  have hlog_lo : 2 ^ b ≤ aLo := Nat.log2_self_le hz
  have hq_lo : q * ulp ≤ aLo := by
    dsimp only [q]
    have := Nat.div_add_mod aLo ulp
    rw [Nat.mul_comm] at this; omega
  exact ⟨b, q, Nat.le_of_not_lt hb, hlog_lo, Nat.le_of_not_lt hle, Nat.lt_of_not_ge hhi, hq_lo, Nat.lt_of_not_ge hq, h⟩

/-- Unpacking `checkMidpointPair e M = true` into both `+M` and `-M` midpoint certificates. -/
theorem checkMidpointPair_sound (e M : Nat) (h : checkMidpointPair e M = true) :
    let tLo := twoPiLoNat
    let tHi := twoPiHiNat
    let xS := M * 2 ^ (piCertBits + e - 52)
    ∃ qPos : Nat,
      qPos * tHi < xS ∧ xS - qPos * tLo < tLo ∧
      qPos * tLo ≤ xS ∧
      checkMidpointHalf (xS - qPos * tHi) (xS - qPos * tLo) = true ∧
      checkMidpointHalf (tLo - (xS - qPos * tLo)) (tHi - (xS - qPos * tHi)) = true := by
  unfold checkMidpointPair at h
  dsimp only at h ⊢
  let tLo := twoPiLoNat
  let tHi := twoPiHiNat
  let xS := M * 2 ^ (piCertBits + e - 52)
  let qLo := xS / tHi
  let qHi := xS / tLo
  change (if (qLo != qHi) = true then false
    else if xS < qLo * tHi then false
    else if xS < qLo * tLo then false
    else if tLo ≤ xS - qLo * tLo then false
    else checkMidpointHalf (xS - qLo * tHi) (xS - qLo * tLo) &&
      checkMidpointHalf (tLo - (xS - qLo * tLo)) (tHi - (xS - qLo * tHi))) = true at h
  by_cases hq : qLo ≠ qHi
  · simp only [bne_iff_ne.mpr hq, ite_true] at h; exact absurd h (by decide)
  simp only [bne_eq_false_iff_eq.mpr (Classical.not_not.mp hq), Bool.false_eq_true, ite_false] at h
  by_cases h1 : xS < qLo * tHi
  · simp only [h1, ite_true] at h; exact absurd h (by decide)
  simp only [h1, ite_false] at h
  by_cases h2 : xS < qLo * tLo
  · simp only [h2, ite_true] at h; exact absurd h (by decide)
  simp only [h2, ite_false] at h
  by_cases h3 : tLo ≤ xS - qLo * tLo
  · simp only [h3, ite_true] at h; exact absurd h (by decide)
  simp only [h3, ite_false, Bool.and_eq_true] at h
  have hpos : xS - qLo * tHi ≠ 0 := by
    intro hz
    unfold checkMidpointHalf at h
    simp [hz] at h
  have hlt_hi : qLo * tHi < xS := by
    have hle1 : qLo * tHi ≤ xS := Nat.le_of_not_lt h1
    omega
  exact ⟨qLo, hlt_hi, Nat.lt_of_not_ge h3, Nat.le_of_not_lt h2, h.1, h.2⟩

private theorem int_neg_le_natAbs (a : Int) : -a ≤ (a.natAbs : Int) := by
  cases a <;> omega

private theorem int_le_natAbs (a : Int) : a ≤ (a.natAbs : Int) := by
  cases a <;> omega

private theorem int_max_le_of (a b c : Int) (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by omega

private theorem int_le_min_of (a b c : Int) (ha : c ≤ a) (hb : c ≤ b) : c ≤ min a b := by omega

private theorem int_lt_add_toNat_succ (a b u : Int) (_h1 : a ≤ u) (h2 : u ≤ b) :
    u < a + ((b - a + 1).toNat : Int) := by omega

private theorem int_in_symm_range (v : Int) (vMax : Nat) (h : v.natAbs ≤ vMax) :
    -(vMax : Int) ≤ v ∧ v < -(vMax : Int) + ((2 * vMax + 1 : Nat) : Int) := by omega

private theorem int_shift_lo (m kInt f s inv K : Int) :
    m * f * inv - (K - m * kInt) * s * inv = m * (kInt * s + f) * inv - K * (s * inv) := by
  simp only [Int.mul_add, Int.add_mul, Int.sub_mul]
  have a1 : m * (kInt * s) * inv = m * kInt * s * inv := by ac_rfl
  have a2 : K * (s * inv) = K * s * inv := by ac_rfl
  rw [a1, a2]; omega

private theorem int_shift_hi (m kInt f s inv K : Int) :
    (K - m * kInt) * s * inv - m * f * inv = K * (s * inv) - m * (kInt * s + f) * inv := by
  simp only [Int.mul_add, Int.add_mul, Int.sub_mul]
  have a1 : m * (kInt * s) * inv = m * kInt * s * inv := by ac_rfl
  have a2 : K * (s * inv) = K * s * inv := by ac_rfl
  rw [a1, a2]; omega

private theorem unimodular_inv (p1 q1 p2 q2 M K' det : Int)
    (hdet : det = p1 * q2 - p2 * q1) (hsq : det * det = 1) :
    (-det * (M * p2 - K' * q2)) * q1 + (det * (M * p1 - K' * q1)) * q2 = M ∧
    (-det * (M * p2 - K' * q2)) * p1 + (det * (M * p1 - K' * q1)) * p2 = K' := by
  constructor
  · have h1 : (-det * (M * p2 - K' * q2)) * q1 + (det * (M * p1 - K' * q1)) * q2 = det * det * M := by
      rw [hdet]
      simp only [Int.neg_mul, Int.mul_sub, Int.sub_mul]
      have a1 : p1 * q2 * (M * p2) * q1 = p1 * q2 * p2 * q1 * M := by ac_rfl
      have a2 : p1 * q2 * (K' * q2) * q1 = p1 * q2 * (q2 * q1) * K' := by ac_rfl
      have a3 : p2 * q1 * (M * p2) * q1 = p2 * q1 * (p2 * q1) * M := by ac_rfl
      have a4 : p2 * q1 * (K' * q2) * q1 = p2 * q1 * (q2 * q1) * K' := by ac_rfl
      have b1 : p1 * q2 * (M * p1) * q2 = p1 * q2 * (p1 * q2) * M := by ac_rfl
      have b2 : p1 * q2 * (K' * q1) * q2 = p1 * q2 * (q2 * q1) * K' := by ac_rfl
      have b3 : p2 * q1 * (M * p1) * q2 = p1 * q2 * p2 * q1 * M := by ac_rfl
      have b4 : p2 * q1 * (K' * q1) * q2 = p2 * q1 * (q2 * q1) * K' := by ac_rfl
      have c2 : p1 * q2 * (p2 * q1) * M = p1 * q2 * p2 * q1 * M := by ac_rfl
      have c3 : p2 * q1 * (p1 * q2) * M = p1 * q2 * p2 * q1 * M := by ac_rfl
      rw [a1, a2, a3, a4, b1, b2, b3, b4, c2, c3]; omega
    rw [h1, hsq, Int.one_mul]
  · have h1 : (-det * (M * p2 - K' * q2)) * p1 + (det * (M * p1 - K' * q1)) * p2 = det * det * K' := by
      rw [hdet]
      simp only [Int.neg_mul, Int.mul_sub, Int.sub_mul]
      have a1 : p1 * q2 * (M * p2) * p1 = p1 * q2 * (p2 * p1) * M := by ac_rfl
      have a2 : p1 * q2 * (K' * q2) * p1 = p1 * q2 * (p1 * q2) * K' := by ac_rfl
      have a3 : p2 * q1 * (M * p2) * p1 = p2 * q1 * (p2 * p1) * M := by ac_rfl
      have a4 : p2 * q1 * (K' * q2) * p1 = p1 * q2 * p2 * q1 * K' := by ac_rfl
      have b1 : p1 * q2 * (M * p1) * p2 = p1 * q2 * (p2 * p1) * M := by ac_rfl
      have b2 : p1 * q2 * (K' * q1) * p2 = p1 * q2 * p2 * q1 * K' := by ac_rfl
      have b3 : p2 * q1 * (M * p1) * p2 = p2 * q1 * (p2 * p1) * M := by ac_rfl
      have b4 : p2 * q1 * (K' * q1) * p2 = p2 * q1 * (p2 * q1) * K' := by ac_rfl
      have c2 : p1 * q2 * (p2 * q1) * K' = p1 * q2 * p2 * q1 * K' := by ac_rfl
      have c3 : p2 * q1 * (p1 * q2) * K' = p1 * q2 * p2 * q1 * K' := by ac_rfl
      rw [a1, a2, a3, a4, b1, b2, b3, b4, c2, c3]; omega
    rw [h1, hsq, Int.one_mul]

private theorem cf_v_bound (M p1 q1 fLoN fHiN invTol : Nat) (K' e1Lo e1Hi : Int)
    (hInvN_pos : 0 < invTol) (hMU : M < cfMMax)
    (he1Lo : e1Lo = (q1 : Int) * (fLoN : Int) - (p1 : Int) * (cfScale : Int))
    (he1Hi : e1Hi = (q1 : Int) * (fHiN : Int) - (p1 : Int) * (cfScale : Int))
    (hLo' : (M : Int) * (fLoN : Int) * (invTol : Int) - K' * (cfScale : Int) * (invTol : Int) ≤ (cfScale : Int))
    (hHi' : K' * (cfScale : Int) * (invTol : Int) - (M : Int) * (fHiN : Int) * (invTol : Int) ≤ (cfScale : Int)) :
    ((M : Int) * (p1 : Int) - K' * (q1 : Int)).natAbs ≤
      (cfMMax * max e1Lo.natAbs e1Hi.natAbs) / cfScale + q1 / invTol + 2 := by
  have hS_pos : 0 < cfScale := by decide
  let S : Int := (cfScale : Int)
  let invT : Int := (invTol : Int)
  have hInv_pos : (0 : Int) < invT := Int.natCast_pos.mpr hInvN_pos
  have hq1_nn : (0 : Int) ≤ (q1 : Int) := Int.natCast_nonneg q1
  have h1 := Int.mul_le_mul_of_nonneg_left hLo' hq1_nn
  have h2 := Int.mul_le_mul_of_nonneg_left hHi' hq1_nn
  have hIdLo : ((M : Int) * (p1 : Int) - K' * (q1 : Int)) * S * invT =
      -(M : Int) * e1Lo * invT + (q1 : Int) * ((M : Int) * (fLoN : Int) * invT - K' * S * invT) := by
    rw [he1Lo]; simp only [Int.mul_sub, Int.sub_mul, Int.neg_mul]
    have a1 : (M : Int) * (p1 : Int) * S * invT = (M : Int) * ((p1 : Int) * S) * invT := by ac_rfl
    have a2 : K' * (q1 : Int) * S * invT = (q1 : Int) * (K' * S * invT) := by ac_rfl
    have a3 : (M : Int) * ((q1 : Int) * (fLoN : Int)) * invT = (q1 : Int) * ((M : Int) * (fLoN : Int) * invT) := by ac_rfl
    rw [a1, a2, a3]
    exact (fun (x y z : Int) => (by omega : x - y = -z - -x + (z - y)))
      ((M : Int) * ((p1 : Int) * S) * invT) ((q1 : Int) * (K' * S * invT)) ((q1 : Int) * ((M : Int) * (fLoN : Int) * invT))
  have hIdHi : (K' * (q1 : Int) - (M : Int) * (p1 : Int)) * S * invT =
      (M : Int) * e1Hi * invT + (q1 : Int) * (K' * S * invT - (M : Int) * (fHiN : Int) * invT) := by
    rw [he1Hi]; simp only [Int.mul_sub, Int.sub_mul]
    have a1 : (M : Int) * (p1 : Int) * S * invT = (M : Int) * ((p1 : Int) * S) * invT := by ac_rfl
    have a2 : K' * (q1 : Int) * S * invT = (q1 : Int) * (K' * S * invT) := by ac_rfl
    have a3 : (M : Int) * ((q1 : Int) * (fHiN : Int)) * invT = (q1 : Int) * ((M : Int) * (fHiN : Int) * invT) := by ac_rfl
    rw [a1, a2, a3]
    exact (fun x y z => (by omega : y - x = (z - x) + (y - z)))
      ((M : Int) * ((p1 : Int) * S) * invT) ((q1 : Int) * (K' * S * invT)) ((q1 : Int) * ((M : Int) * (fHiN : Int) * invT))
  let e1Max : Nat := max e1Lo.natAbs e1Hi.natAbs
  have he1Lo_le : -e1Lo ≤ (e1Max : Int) :=
    Int.le_trans (int_neg_le_natAbs e1Lo) (Int.ofNat_le.mpr (Nat.le_max_left _ _))
  have he1Hi_le : e1Hi ≤ (e1Max : Int) :=
    Int.le_trans (int_le_natAbs e1Hi) (Int.ofNat_le.mpr (Nat.le_max_right _ _))
  have hM_inv_nn : (0 : Int) ≤ (M : Int) * invT := Int.mul_nonneg (Int.natCast_nonneg M) (Int.le_of_lt hInv_pos)
  have hU1 : ((M : Int) * (p1 : Int) - K' * (q1 : Int)) * (S * invT) ≤
      ((M : Int) * (e1Max : Int)) * invT + (q1 : Int) * S := by
    have hm := Int.mul_le_mul_of_nonneg_right he1Lo_le hM_inv_nn
    have a1 : -(M : Int) * e1Lo * invT = (-e1Lo) * ((M : Int) * invT) := by
      rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
    have a2 : (e1Max : Int) * ((M : Int) * invT) = (M : Int) * (e1Max : Int) * invT := by ac_rfl
    rw [← a1, a2] at hm
    have a3 : ((M : Int) * (p1 : Int) - K' * (q1 : Int)) * (S * invT) =
        ((M : Int) * (p1 : Int) - K' * (q1 : Int)) * S * invT := by ac_rfl
    rw [a3, hIdLo]
    exact Int.add_le_add hm h1
  have hU2 : (K' * (q1 : Int) - (M : Int) * (p1 : Int)) * (S * invT) ≤
      ((M : Int) * (e1Max : Int)) * invT + (q1 : Int) * S := by
    have hm := Int.mul_le_mul_of_nonneg_right he1Hi_le hM_inv_nn
    have a1 : (M : Int) * e1Hi * invT = e1Hi * ((M : Int) * invT) := by ac_rfl
    have a2 : (e1Max : Int) * ((M : Int) * invT) = (M : Int) * (e1Max : Int) * invT := by ac_rfl
    rw [← a1, a2] at hm
    have a3 : (K' * (q1 : Int) - (M : Int) * (p1 : Int)) * (S * invT) =
        (K' * (q1 : Int) - (M : Int) * (p1 : Int)) * S * invT := by ac_rfl
    rw [a3, hIdHi]
    exact Int.add_le_add hm h2
  have hAbs : (((M : Int) * (p1 : Int) - K' * (q1 : Int)).natAbs : Int) * (S * invT) ≤
      ((M : Int) * (e1Max : Int)) * invT + (q1 : Int) * S := by
    by_cases hnn : 0 ≤ (M : Int) * (p1 : Int) - K' * (q1 : Int)
    · rw [Int.natAbs_of_nonneg hnn]; exact hU1
    · have heq : (((M : Int) * (p1 : Int) - K' * (q1 : Int)).natAbs : Int) =
          K' * (q1 : Int) - (M : Int) * (p1 : Int) := by omega
      rw [heq]; exact hU2
  have hAbsN : ((M : Int) * (p1 : Int) - K' * (q1 : Int)).natAbs * (cfScale * invTol) ≤
      M * e1Max * invTol + q1 * cfScale := by
    apply Int.ofNat_le.mp
    simpa only [Int.natCast_add, Int.natCast_mul] using hAbs
  have hM_le : M * e1Max ≤ cfMMax * e1Max := Nat.mul_le_mul_right e1Max (Nat.le_of_lt hMU)
  have hdiv1 : cfMMax * e1Max < ((cfMMax * e1Max) / cfScale + 1) * cfScale := by
    have hd := Nat.div_add_mod (cfMMax * e1Max) cfScale
    have hm := Nat.mod_lt (cfMMax * e1Max) hS_pos
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((cfMMax * e1Max) / cfScale) cfScale]
    exact (fun a b c d (h1 : a + b = c) (h2 : b < d) => (by omega : c < a + d))
      (cfScale * ((cfMMax * e1Max) / cfScale)) ((cfMMax * e1Max) % cfScale) (cfMMax * e1Max) cfScale hd hm
  have hdiv2 : q1 < (q1 / invTol + 1) * invTol := by
    have hd := Nat.div_add_mod q1 invTol
    have hm := Nat.mod_lt q1 hInvN_pos
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (q1 / invTol) invTol]
    exact (fun a b c d (h1 : a + b = c) (h2 : b < d) => (by omega : c < a + d))
      (invTol * (q1 / invTol)) (q1 % invTol) q1 invTol hd hm
  have hB1 : M * e1Max * invTol < ((cfMMax * e1Max) / cfScale + 1) * (cfScale * invTol) := by
    have := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt hM_le hdiv1) hInvN_pos
    simpa only [Nat.mul_assoc] using this
  have hB2 : q1 * cfScale < (q1 / invTol + 1) * (cfScale * invTol) := by
    have := Nat.mul_lt_mul_of_pos_right hdiv2 hS_pos
    have a1 : (q1 / invTol + 1) * invTol * cfScale = (q1 / invTol + 1) * (cfScale * invTol) := by ac_rfl
    rw [a1] at this; exact this
  have hadd : ((cfMMax * e1Max) / cfScale + 1) * (cfScale * invTol) +
      (q1 / invTol + 1) * (cfScale * invTol) =
      ((cfMMax * e1Max) / cfScale + q1 / invTol + 2) * (cfScale * invTol) := by
    rw [← Nat.add_mul]; congr 1
    exact (fun a b : Nat => (by omega : a + 1 + (b + 1) = a + b + 2)) ((cfMMax * e1Max) / cfScale) (q1 / invTol)
  have htot : ((M : Int) * (p1 : Int) - K' * (q1 : Int)).natAbs * (cfScale * invTol) <
      ((cfMMax * e1Max) / cfScale + q1 / invTol + 2) * (cfScale * invTol) :=
    Nat.lt_of_le_of_lt hAbsN (hadd ▸ Nat.add_lt_add hB1 hB2)
  exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right htot)

private theorem checkRowU_sound (fLoN fHiN invTol : Nat) (checkCand : Nat → Bool)
    (q1 q2 M : Nat) (K' u v : Int)
    (hok : checkRowU fLoN fHiN invTol checkCand q1 q2 v u = true)
    (hInvN_pos : 0 < invTol) (hf_le : fLoN ≤ fHiN)
    (hML : cfMMin ≤ M) (hMU : M < cfMMax)
    (hM_uv : u * (q1 : Int) + v * (q2 : Int) = (M : Int))
    (hLo' : (M : Int) * (fLoN : Int) * (invTol : Int) - K' * (cfScale : Int) * (invTol : Int) ≤ (cfScale : Int))
    (hHi' : K' * (cfScale : Int) * (invTol : Int) - (M : Int) * (fHiN : Int) * (invTol : Int) ≤ (cfScale : Int)) :
    checkCand M = true := by
  unfold checkRowU at hok
  dsimp only at hok
  rw [hM_uv] at hok
  have hM_cond : (decide ((M : Int) < (cfMMin : Int)) || decide ((cfMMax : Int) ≤ (M : Int))) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨Int.not_lt.mpr (Int.ofNat_le.mpr hML), Int.not_le.mpr (Int.ofNat_lt.mpr hMU)⟩
  simp only [hM_cond, Bool.false_eq_true, ite_false, Int.toNat_natCast] at hok
  have hS_pos : 0 < cfScale := by decide
  have hInv_pos : (0 : Int) < (invTol : Int) := Int.natCast_pos.mpr hInvN_pos
  let remLo := (M * fLoN) % cfScale
  let dEst := min remLo (cfScale - remLo)
  let wInt := M * (fHiN - fLoN)
  have hd_filter : ¬ cfScale + wInt * invTol < dEst * invTol := by
    let Q : Nat := (M * fLoN) / cfScale
    have hdiv : M * fLoN = Q * cfScale + remLo := by
      have := Nat.div_add_mod (M * fLoN) cfScale; rw [Nat.mul_comm] at this; exact this.symm
    have hrem_lt : remLo < cfScale := Nat.mod_lt _ hS_pos
    have hMfHi : M * fHiN = M * fLoN + wInt := by
      dsimp only [wInt]; rw [← Nat.mul_add, Nat.add_sub_cancel' hf_le]
    have hMfLoI : (M : Int) * (fLoN : Int) = (Q : Int) * (cfScale : Int) + (remLo : Int) := by
      have := congrArg (fun x : Nat => (x : Int)) hdiv
      simpa only [Int.natCast_add, Int.natCast_mul] using this
    have hMfHiI : (M : Int) * (fHiN : Int) = (Q : Int) * (cfScale : Int) + (remLo : Int) + (wInt : Int) := by
      have := congrArg (fun x : Nat => (x : Int)) (hMfHi.trans (by rw [hdiv]))
      simpa only [Int.natCast_add, Int.natCast_mul] using this
    have hI : (dEst : Int) * (invTol : Int) ≤ (cfScale : Int) + (wInt : Int) * (invTol : Int) := by
      by_cases hKQ : K' ≤ (Q : Int)
      · have hstep : (remLo : Int) ≤ (M : Int) * (fLoN : Int) - K' * (cfScale : Int) := by
          rw [hMfLoI]
          have : (0 : Int) ≤ ((Q : Int) - K') * (cfScale : Int) :=
            Int.mul_nonneg (by omega) (Int.natCast_nonneg cfScale)
          rw [Int.sub_mul] at this
          exact (fun a b c (h : 0 ≤ a - b) => (by omega : c ≤ a + c - b))
            ((Q : Int) * (cfScale : Int)) (K' * (cfScale : Int)) (remLo : Int) this
        have hd_le : (dEst : Int) ≤ (remLo : Int) :=
          Int.ofNat_le.mpr ((fun a b : Nat => (by omega : min a b ≤ a)) remLo (cfScale - remLo))
        have hm := Int.mul_le_mul_of_nonneg_right (Int.le_trans hd_le hstep) (Int.le_of_lt hInv_pos)
        rw [Int.sub_mul] at hm
        have hw_nn : (0 : Int) ≤ (wInt : Int) * (invTol : Int) :=
          Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_of_lt hInv_pos)
        exact (fun a b c (h1 : a ≤ b) (h2 : 0 ≤ c) => (by omega : a ≤ b + c))
          ((dEst : Int) * (invTol : Int)) (cfScale : Int) ((wInt : Int) * (invTol : Int)) (Int.le_trans hm hLo') hw_nn
      · have hstep : (cfScale : Int) - (remLo : Int) - (wInt : Int) ≤ K' * (cfScale : Int) - (M : Int) * (fHiN : Int) := by
          rw [hMfHiI]
          have : (cfScale : Int) ≤ (K' - (Q : Int)) * (cfScale : Int) := by
            have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ K' - (Q : Int)) (Int.natCast_nonneg cfScale)
            simpa only [Int.one_mul] using this
          rw [Int.sub_mul] at this
          exact (fun s a b r w (h : s ≤ a - b) => (by omega : s - r - w ≤ a - (b + r + w)))
            (cfScale : Int) (K' * (cfScale : Int)) ((Q : Int) * (cfScale : Int)) (remLo : Int) (wInt : Int) this
        have hd_le : (dEst : Int) ≤ (cfScale : Int) - (remLo : Int) := by
          have h1 : dEst ≤ cfScale - remLo :=
            (fun a b : Nat => (by omega : min a b ≤ b)) remLo (cfScale - remLo)
          have h2 := Int.ofNat_le.mpr h1
          rw [Int.ofNat_sub (Nat.le_of_lt hrem_lt)] at h2
          exact h2
        have hsub : (dEst : Int) - (wInt : Int) ≤ K' * (cfScale : Int) - (M : Int) * (fHiN : Int) :=
          Int.le_trans ((fun a b c (h : a ≤ b) => (by omega : a - c ≤ b - c))
            (dEst : Int) ((cfScale : Int) - (remLo : Int)) (wInt : Int) hd_le) hstep
        have hm := Int.mul_le_mul_of_nonneg_right hsub (Int.le_of_lt hInv_pos)
        rw [Int.sub_mul, Int.sub_mul] at hm
        exact (fun a b c (h : a - b ≤ c) => (by omega : a ≤ c + b))
          ((dEst : Int) * (invTol : Int)) ((wInt : Int) * (invTol : Int)) (cfScale : Int) (Int.le_trans hm hHi')
    have hN : dEst * invTol ≤ cfScale + wInt * invTol := by
      apply Int.ofNat_le.mp
      simpa only [Int.natCast_add, Int.natCast_mul] using hI
    exact Nat.not_lt.mpr hN
  change (if cfScale + wInt * invTol < dEst * invTol then true else checkCand M) = true at hok
  simp only [hd_filter, ite_false] at hok
  exact hok

private theorem checkRowV_sound (fLoN fHiN invTol : Nat) (checkCand : Nat → Bool)
    (p1 q1 p2 q2 M : Nat) (K' u v e1Lo e1Hi e2Lo e2Hi : Int)
    (hok : checkRowV fLoN fHiN invTol checkCand q1 q2 e1Lo e1Hi e2Lo e2Hi v = true)
    (hq1 : 0 < q1) (hInvN_pos : 0 < invTol) (hf_le : fLoN ≤ fHiN)
    (hML : cfMMin ≤ M) (hMU : M < cfMMax)
    (hM_uv : u * (q1 : Int) + v * (q2 : Int) = (M : Int))
    (hK_uv : u * (p1 : Int) + v * (p2 : Int) = K')
    (he1Lo : e1Lo = (q1 : Int) * (fLoN : Int) - (p1 : Int) * (cfScale : Int))
    (he1Hi : e1Hi = (q1 : Int) * (fHiN : Int) - (p1 : Int) * (cfScale : Int))
    (he2Lo : e2Lo = (q2 : Int) * (fLoN : Int) - (p2 : Int) * (cfScale : Int))
    (he2Hi : e2Hi = (q2 : Int) * (fHiN : Int) - (p2 : Int) * (cfScale : Int))
    (hsign_ok : (0 < e1Lo ∧ 0 < e1Hi) ∨ (e1Lo < 0 ∧ e1Hi < 0))
    (hLo' : (M : Int) * (fLoN : Int) * (invTol : Int) - K' * (cfScale : Int) * (invTol : Int) ≤ (cfScale : Int))
    (hHi' : K' * (cfScale : Int) * (invTol : Int) - (M : Int) * (fHiN : Int) * (invTol : Int) ≤ (cfScale : Int)) :
    checkCand M = true := by
  let S : Int := (cfScale : Int)
  let invT : Int := (invTol : Int)
  have hInv_pos : (0 : Int) < invT := Int.natCast_pos.mpr hInvN_pos
  have hq1_pos : (0 : Int) < (q1 : Int) := Int.natCast_pos.mpr hq1
  have hMLI : (cfMMin : Int) ≤ (M : Int) := Int.ofNat_le.mpr hML
  have hMUI : (M : Int) ≤ (cfMMax : Int) - 1 :=
    (fun (a b : Int) (h : a < b) => (by omega : a ≤ b - 1)) (M : Int) (cfMMax : Int) (Int.ofNat_lt.mpr hMU)
  have huLoM : ((cfMMin : Int) - v * (q2 : Int) + (q1 : Int) - 1) / (q1 : Int) ≤ u :=
    int_ediv_le_of_le_mul hq1_pos
      ((fun a b c d (h1 : a + b = c) (h2 : d ≤ c) => (by omega : d - b ≤ a))
        (u * (q1 : Int)) (v * (q2 : Int)) (M : Int) (cfMMin : Int) hM_uv hMLI)
  have huHiM : u ≤ ((cfMMax : Int) - 1 - v * (q2 : Int)) / (q1 : Int) :=
    int_le_ediv_of_mul_le hq1_pos
      ((fun a b c d (h1 : a + b = c) (h2 : c ≤ d) => (by omega : a ≤ d - b))
        (u * (q1 : Int)) (v * (q2 : Int)) (M : Int) ((cfMMax : Int) - 1) hM_uv hMUI)
  have hEqLo : (M : Int) * (fLoN : Int) - K' * S = u * e1Lo + v * e2Lo := by
    rw [← hM_uv, ← hK_uv, he1Lo, he2Lo]; simp only [Int.add_mul, Int.mul_sub]
    have a1 : u * (q1 : Int) * (fLoN : Int) = u * ((q1 : Int) * (fLoN : Int)) := by ac_rfl
    have a2 : v * (q2 : Int) * (fLoN : Int) = v * ((q2 : Int) * (fLoN : Int)) := by ac_rfl
    have a3 : u * (p1 : Int) * S = u * ((p1 : Int) * S) := by ac_rfl
    have a4 : v * (p2 : Int) * S = v * ((p2 : Int) * S) := by ac_rfl
    rw [a1, a2, a3, a4]
    exact (fun x1 x2 y1 y2 => (by omega : x1 + x2 - (y1 + y2) = (x1 - y1) + (x2 - y2)))
      (u * ((q1 : Int) * (fLoN : Int))) (v * ((q2 : Int) * (fLoN : Int))) (u * ((p1 : Int) * S)) (v * ((p2 : Int) * S))
  have hEqHi : (M : Int) * (fHiN : Int) - K' * S = u * e1Hi + v * e2Hi := by
    rw [← hM_uv, ← hK_uv, he1Hi, he2Hi]; simp only [Int.add_mul, Int.mul_sub]
    have a1 : u * (q1 : Int) * (fHiN : Int) = u * ((q1 : Int) * (fHiN : Int)) := by ac_rfl
    have a2 : v * (q2 : Int) * (fHiN : Int) = v * ((q2 : Int) * (fHiN : Int)) := by ac_rfl
    have a3 : u * (p1 : Int) * S = u * ((p1 : Int) * S) := by ac_rfl
    have a4 : v * (p2 : Int) * S = v * ((p2 : Int) * S) := by ac_rfl
    rw [a1, a2, a3, a4]
    exact (fun x1 x2 y1 y2 => (by omega : x1 + x2 - (y1 + y2) = (x1 - y1) + (x2 - y2)))
      (u * ((q1 : Int) * (fHiN : Int))) (v * ((q2 : Int) * (fHiN : Int))) (u * ((p1 : Int) * S)) (v * ((p2 : Int) * S))
  have hU_lo_ineq : (u * e1Lo + v * e2Lo) * invT ≤ S := by
    rw [← hEqLo, Int.sub_mul]; exact hLo'
  have hU_hi_ineq : -(u * e1Hi + v * e2Hi) * invT ≤ S := by
    rw [← hEqHi, Int.neg_sub, Int.sub_mul]; exact hHi'
  have hu_t : (if 0 < e1Lo then
      ((-S - v * e2Hi * invT + e1Hi * invT - 1) / (e1Hi * invT) ≤ u ∧
       u ≤ (S - v * e2Lo * invT) / (e1Lo * invT))
    else
      ((-S + v * e2Lo * invT + (-e1Lo) * invT - 1) / ((-e1Lo) * invT) ≤ u ∧
       u ≤ (S + v * e2Hi * invT) / ((-e1Hi) * invT))) := by
    rcases hsign_ok with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, ite_true]
      constructor
      · apply int_ediv_le_of_le_mul (Int.mul_pos h2 hInv_pos)
        rw [Int.neg_mul, Int.add_mul] at hU_hi_ineq
        have a1 : u * (e1Hi * invT) = u * e1Hi * invT := by ac_rfl
        rw [a1]
        exact (fun a b s (h : -(a + b) ≤ s) => (by omega : -s - b ≤ a))
          (u * e1Hi * invT) (v * e2Hi * invT) S hU_hi_ineq
      · apply int_le_ediv_of_mul_le (Int.mul_pos h1 hInv_pos)
        rw [Int.add_mul] at hU_lo_ineq
        have a1 : u * (e1Lo * invT) = u * e1Lo * invT := by ac_rfl
        rw [a1]
        exact (fun a b s (h : a + b ≤ s) => (by omega : a ≤ s - b))
          (u * e1Lo * invT) (v * e2Lo * invT) S hU_lo_ineq
    · have hnot : ¬ 0 < e1Lo := by omega
      simp only [hnot, ite_false]
      constructor
      · apply int_ediv_le_of_le_mul (Int.mul_pos (by omega : 0 < -e1Lo) hInv_pos)
        rw [Int.add_mul] at hU_lo_ineq
        have a1 : u * ((-e1Lo) * invT) = -(u * e1Lo * invT) := by
          rw [Int.neg_mul, Int.mul_neg]; congr 1; ac_rfl
        rw [a1]
        exact (fun a b s (h : a + b ≤ s) => (by omega : -s + b ≤ -a))
          (u * e1Lo * invT) (v * e2Lo * invT) S hU_lo_ineq
      · apply int_le_ediv_of_mul_le (Int.mul_pos (by omega : 0 < -e1Hi) hInv_pos)
        rw [Int.neg_mul, Int.add_mul] at hU_hi_ineq
        have a1 : u * ((-e1Hi) * invT) = -(u * e1Hi * invT) := by
          rw [Int.neg_mul, Int.mul_neg]; congr 1; ac_rfl
        rw [a1]
        exact (fun a b s (h : -(a + b) ≤ s) => (by omega : -a ≤ s + b))
          (u * e1Hi * invT) (v * e2Hi * invT) S hU_hi_ineq
  let uLoM : Int := ((cfMMin : Int) - v * (q2 : Int) + (q1 : Int) - 1) / (q1 : Int)
  let uHiM : Int := ((cfMMax : Int) - 1 - v * (q2 : Int)) / (q1 : Int)
  let uPair :=
    if 0 < e1Lo then
      ((-S - v * e2Hi * invT + e1Hi * invT - 1) / (e1Hi * invT), (S - v * e2Lo * invT) / (e1Lo * invT))
    else
      ((-S + v * e2Lo * invT + (-e1Lo) * invT - 1) / ((-e1Lo) * invT), (S + v * e2Hi * invT) / ((-e1Hi) * invT))
  have huPair_lo : uPair.1 ≤ u := by
    dsimp only [uPair]
    by_cases hpos : 0 < e1Lo
    · simp only [hpos, ite_true] at hu_t ⊢; exact hu_t.1
    · simp only [hpos, ite_false] at hu_t ⊢; exact hu_t.1
  have huPair_hi : u ≤ uPair.2 := by
    dsimp only [uPair]
    by_cases hpos : 0 < e1Lo
    · simp only [hpos, ite_true] at hu_t ⊢; exact hu_t.2
    · simp only [hpos, ite_false] at hu_t ⊢; exact hu_t.2
  let uLo := max uLoM uPair.1
  let uHi := min uHiM uPair.2
  have hu_lo : uLo ≤ u := int_max_le_of uLoM uPair.1 u huLoM huPair_lo
  have hu_hi : u ≤ uHi := int_le_min_of uHiM uPair.2 u huHiM huPair_hi
  have hnot_empty : ¬ uHi < uLo := Int.not_lt.mpr (Int.le_trans hu_lo hu_hi)
  unfold checkRowV at hok
  change (if uHi < uLo then true else allIntRange uLo (uHi - uLo + 1).toNat (checkRowU fLoN fHiN invTol checkCand q1 q2 v)) = true at hok
  simp only [hnot_empty, ite_false] at hok
  have hu_in := allIntRange_sound uLo (uHi - uLo + 1).toNat _ hok u hu_lo
    (int_lt_add_toNat_succ uLo uHi u hu_lo hu_hi)
  exact checkRowU_sound fLoN fHiN invTol checkCand q1 q2 M K' u v hu_in
    hInvN_pos hf_le hML hMU hM_uv hLo' hHi'

/-- Core soundness of `checkRowGen`. -/
theorem checkRowGen_sound (nLo nHi invTol : Nat) (checkCand : Nat → Bool)
    (p1 q1 p2 q2 M : Nat) (K : Int)
    (hok : checkRowGen nLo nHi invTol checkCand p1 q1 p2 q2 = true)
    (hML : cfMMin ≤ M) (hMU : M < cfMMax)
    (hLo : (M : Int) * (nLo : Int) * (invTol : Int) - K * ((cfScale * invTol : Nat) : Int) ≤ (cfScale : Int))
    (hHi : K * ((cfScale * invTol : Nat) : Int) - (M : Int) * (nHi : Int) * (invTol : Int) ≤ (cfScale : Int)) :
    checkCand M = true := by
  unfold checkRowGen at hok
  let kInt := nLo / cfScale
  by_cases hord : nHi < nLo
  · simp only [hord, ite_true] at hok; exact absurd hok (by decide)
  simp only [hord, ite_false] at hok
  change (if (nHi / cfScale != kInt) = true then false else _) = true at hok
  by_cases hk : nHi / cfScale ≠ kInt
  · rw [bne_iff_ne.mpr hk] at hok; simp only [ite_true] at hok; exact absurd hok (by decide)
  have hk_eq : nHi / cfScale = kInt := Classical.not_not.mp hk
  rw [bne_eq_false_iff_eq.mpr hk_eq] at hok
  simp only [Bool.false_eq_true, ite_false] at hok
  by_cases hq1 : q1 = 0
  · simp only [hq1, ite_true] at hok; exact absurd hok (by decide)
  simp only [hq1, ite_false] at hok
  by_cases hinv0 : invTol = 0
  · simp only [hinv0, ite_true] at hok; exact absurd hok (by decide)
  simp only [hinv0, ite_false] at hok
  let det : Int := (p1 : Int) * (q2 : Int) - (p2 : Int) * (q1 : Int)
  change (if (det != 1 && det != -1) = true then false else _) = true at hok
  by_cases hdet : det ≠ 1 ∧ det ≠ -1
  · have hcond : (det != 1 && det != -1) = true := by simp [bne_iff_ne, hdet.1, hdet.2]
    rw [hcond] at hok; simp only [ite_true] at hok; exact absurd hok (by decide)
  have hdet_cases : det = 1 ∨ det = -1 := by omega
  have hdet_cond : (det != 1 && det != -1) = false := by rcases hdet_cases with h | h <;> simp [h]
  rw [hdet_cond] at hok
  simp only [Bool.false_eq_true, ite_false] at hok
  let fLoN := nLo - kInt * cfScale
  let fHiN := nHi - kInt * cfScale
  let fLo : Int := (fLoN : Int)
  let fHi : Int := (fHiN : Int)
  let S : Int := (cfScale : Int)
  let e1Lo : Int := (q1 : Int) * fLo - (p1 : Int) * S
  let e1Hi : Int := (q1 : Int) * fHi - (p1 : Int) * S
  let e2Lo : Int := (q2 : Int) * fLo - (p2 : Int) * S
  let e2Hi : Int := (q2 : Int) * fHi - (p2 : Int) * S
  change (if (!((decide (0 < e1Lo) && decide (0 < e1Hi)) || (decide (e1Lo < 0) && decide (e1Hi < 0)))) = true then false else _) = true at hok
  by_cases hsign : (!((decide (0 < e1Lo) && decide (0 < e1Hi)) || (decide (e1Lo < 0) && decide (e1Hi < 0)))) = true
  · rw [hsign] at hok; simp only [ite_true] at hok; exact absurd hok (by decide)
  have hsign_ok : (0 < e1Lo ∧ 0 < e1Hi) ∨ (e1Lo < 0 ∧ e1Hi < 0) := by
    have htr : ((decide (0 < e1Lo) && decide (0 < e1Hi)) || (decide (e1Lo < 0) && decide (e1Hi < 0))) = true := by
      cases hb : ((decide (0 < e1Lo) && decide (0 < e1Hi)) || (decide (e1Lo < 0) && decide (e1Hi < 0)))
      · exfalso; apply hsign; simp [hb]
      · rfl
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htr
    exact htr
  have hsign_f : (!((decide (0 < e1Lo) && decide (0 < e1Hi)) || (decide (e1Lo < 0) && decide (e1Hi < 0)))) = false := by
    rcases hsign_ok with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
  rw [hsign_f] at hok
  simp only [Bool.false_eq_true, ite_false] at hok
  have hInvN_pos : 0 < invTol := Nat.pos_of_ne_zero hinv0
  have hkLo_le : kInt * cfScale ≤ nLo := by
    have h1 := Nat.div_add_mod nLo cfScale; rw [Nat.mul_comm] at h1
    exact (fun a b c (h : a + b = c) => (by omega : a ≤ c)) (kInt * cfScale) (nLo % cfScale) nLo h1
  have hkHi_le : kInt * cfScale ≤ nHi := by
    have h1 := Nat.div_add_mod nHi cfScale; rw [hk_eq, Nat.mul_comm] at h1
    exact (fun a b c (h : a + b = c) => (by omega : a ≤ c)) (kInt * cfScale) (nHi % cfScale) nHi h1
  have hnLo_eq : (nLo : Int) = (kInt : Int) * S + fLo := by
    have hI := congrArg (fun x : Nat => (x : Int)) (Nat.add_sub_of_le hkLo_le).symm
    simpa only [Int.natCast_add, Int.natCast_mul] using hI
  have hnHi_eq : (nHi : Int) = (kInt : Int) * S + fHi := by
    have hI := congrArg (fun x : Nat => (x : Int)) (Nat.add_sub_of_le hkHi_le).symm
    simpa only [Int.natCast_add, Int.natCast_mul] using hI
  let K' : Int := K - (M : Int) * (kInt : Int)
  have hLo' : (M : Int) * (fLoN : Int) * (invTol : Int) - K' * (cfScale : Int) * (invTol : Int) ≤ (cfScale : Int) := by
    rw [show (M : Int) * (fLoN : Int) * (invTol : Int) - K' * (cfScale : Int) * (invTol : Int) =
      (M : Int) * (nLo : Int) * (invTol : Int) - K * ((cfScale * invTol : Nat) : Int) by
      rw [hnLo_eq, Int.natCast_mul]; exact int_shift_lo (M : Int) (kInt : Int) fLo S (invTol : Int) K]
    exact hLo
  have hHi' : K' * (cfScale : Int) * (invTol : Int) - (M : Int) * (fHiN : Int) * (invTol : Int) ≤ (cfScale : Int) := by
    rw [show K' * (cfScale : Int) * (invTol : Int) - (M : Int) * (fHiN : Int) * (invTol : Int) =
      K * ((cfScale * invTol : Nat) : Int) - (M : Int) * (nHi : Int) * (invTol : Int) by
      rw [hnHi_eq, Int.natCast_mul]; exact int_shift_hi (M : Int) (kInt : Int) fHi S (invTol : Int) K]
    exact hHi
  let u : Int := -det * ((M : Int) * (p2 : Int) - K' * (q2 : Int))
  let v : Int := det * ((M : Int) * (p1 : Int) - K' * (q1 : Int))
  have hdet_sq : det * det = 1 := by rcases hdet_cases with h | h <;> simp [h]
  have huv := unimodular_inv (p1 : Int) (q1 : Int) (p2 : Int) (q2 : Int) (M : Int) K' det rfl hdet_sq
  let e1Max : Nat := max e1Lo.natAbs e1Hi.natAbs
  let vMax : Nat := (cfMMax * e1Max) / cfScale + q1 / invTol + 2
  have hv_bound := cf_v_bound M p1 q1 fLoN fHiN invTol K' e1Lo e1Hi hInvN_pos hMU rfl rfl hLo' hHi'
  have hv_abs : v.natAbs ≤ vMax := by
    have hv_nat : v.natAbs = ((M : Int) * (p1 : Int) - K' * (q1 : Int)).natAbs := by
      dsimp only [v]; rw [Int.natAbs_mul]; rcases hdet_cases with h | h <;> simp [h]
    rw [hv_nat]; exact hv_bound
  have hv_rng := int_in_symm_range v vMax hv_abs
  have hv_in := allIntRange_sound (-(vMax : Int)) (2 * vMax + 1) _ hok v hv_rng.1 hv_rng.2
  have hf_le : fLoN ≤ fHiN := Nat.sub_le_sub_right (Nat.le_of_not_lt hord) (kInt * cfScale)
  exact checkRowV_sound fLoN fHiN invTol checkCand p1 q1 p2 q2 M K' u v e1Lo e1Hi e2Lo e2Hi
    hv_in (Nat.pos_of_ne_zero hq1) hInvN_pos hf_le hML hMU huv.1 huv.2 rfl rfl rfl rfl hsign_ok hLo' hHi'

/-- 967 continued-fraction convergent pairs `(p1, q1, p2, q2)` for `θ_e`, `e = 57 .. 1023`. -/
def cfTable : List (Nat × Nat × Nat × Nat) := [
(0, 1, 1, 5036964743610648),
  (1, 2518482371805324, 6, 15110894230831945),
  (1, 1259241185902662, 13, 16370135416734607),
  (1, 629620592951331, 27, 16999756009685938),
  (2, 629620592951331, 27, 8499878004842969),
  (25, 3935128705945819, 29, 4564749298897150),
  (29, 2282374649448575, 108, 8499878004842969),
  (79, 3108751677697197, 137, 5391126327145772),
  (137, 2695563163572886, 432, 8499878004842969),
  (137, 1347781581786443, 864, 8499878004842969),
  (727, 3576048211528263, 1001, 4923829793314706),
  (1001, 2461914896657353, 20473, 50352431248017970),
  (2002, 2461914896657353, 20473, 25176215624008985),
  (4004, 2461914896657353, 18471, 11357150363675816),
  (8008, 2461914896657353, 18471, 5678575181837908),
  (18471, 2839287590918954, 108371, 16658352851252123),
  (18471, 1419643795459477, 216742, 16658352851252123),
  (36942, 1419643795459477, 198271, 7619354527896323),
  (161329, 3099855366218423, 235213, 4519499161677900),
  (235213, 2259749580838950, 11612882, 111567835246488023),
  (235213, 1129874790419475, 23460977, 112697710036907498),
  (470426, 1129874790419475, 23460977, 56348855018453749),
  (940852, 1129874790419475, 22990551, 27609490114017137),
  (1881704, 1129874790419475, 22049699, 13239807661798831),
  (3763408, 1129874790419475, 20167995, 6054966435689678),
  (20167995, 3027483217844839, 47862806, 7184841226109153),
  (27694811, 2078679004132157, 68030801, 5106162221976996),
  (68030801, 2553081110988498, 259482025, 9737922337097651),
  (68030801, 1276540555494249, 518964050, 9737922337097651),
  (450933249, 4230690890801701, 586994851, 5507231446295950),
  (586994851, 2753615723147975, 55492387641, 260316953143563376),
  (1173989702, 2753615723147975, 55492387641, 130158476571781688),
  (2347979404, 2753615723147975, 55492387641, 65079238285890844),
  (4695958808, 2753615723147975, 55492387641, 32539619142945422),
  (9391917616, 2753615723147975, 55492387641, 16269809571472711),
  (18783835232, 2753615723147975, 46100470025, 6758096924162368),
  (46100470025, 3379048462081184, 175869080539, 12890761109391527),
  (46100470025, 1689524231040592, 397838631103, 14580285340432119),
  (46100470025, 844762115520296, 841777732231, 15425047455952415),
  (46100470025, 422381057760148, 1683555464462, 15425047455952415),
  (46100470025, 211190528880074, 3413211398949, 15636237984832489),
  (46100470025, 105595264440037, 6826422797898, 15636237984832489),
  (92200940050, 105595264440037, 6780322327873, 7765321360196226),
  (6780322327873, 3882660680098113, 13745046535846, 7870916624636263),
  (6964724207973, 1994127972269075, 20525368863719, 5876788652367188),
  (20525368863719, 2938394326183594, 362860719099169, 51946831517390173),
  (20525368863719, 1469197163091797, 746246807062057, 53416028680481970),
  (41050737727438, 1469197163091797, 746246807062057, 26708014340240985),
  (82101475454876, 1469197163091797, 705196069334619, 12619408588574594),
  (164202950909752, 1469197163091797, 705196069334619, 6309704294287297),
  (869399020244371, 3889450728689547, 1410392138669238, 6309704294287297),
  (540993118424867, 1210126782798875, 2279791158913609, 5099577511488422),
  (2279791158913609, 2549788755744211, 30719271302726651, 34357380607473618),
  (2009793562083007, 2549788755744211, 13540580998989842, 17178690303736809),
  (1469798368421803, 2549788755744211, 4216336662910536, 7314450773996299),
  (364207285362689, 2382331009126044, 754015266462084, 4932119764870255),
  (364207285362689, 1191165504563022, 1508030532924168, 4932119764870255),
  (364207285362689, 595582752281511, 3016061065848336, 4932119764870255),
  (616417092635142, 2763851258575883, 2332836552096701, 10459822282022021),
  (1716419459461559, 3847985511723069, 2949253644731843, 6611836770298952),
  (2949253644731843, 3305918385149476, 289510442457911889, 324522068871222241),
  (1296294452157105, 1652959192574738, 255795110496758642, 326175028063796979),
  (469814855869736, 826479596287369, 185885007785590041, 327001507660084348),
  (113150115452103, 826479596287369, 22384253955547867, 163500753830042174),
  (226300230904206, 826479596287369, 22384253955547867, 81750376915021087),
  (452600461808412, 826479596287369, 22157953724643661, 40461948659366859),
  (78721327329455, 826479596287369, 1887618731295504, 19817734531539745),
  (157442654658910, 826479596287369, 1808897403966049, 9495627467626188),
  (314885309317820, 826479596287369, 1808897403966049, 4747813733813094),
  (1808897403966049, 2373906866906547, 7865360234499836, 10322107063913557),
  (2082362732030282, 3974100098503505, 3326250673055833, 6348006965410052),
  (152247190350807, 3174003482705026, 799614126960287, 16670114029323609),
  (152247190350807, 1587001741352513, 1751475444271381, 18257115770676122),
  (304494380701614, 1587001741352513, 1751475444271381, 9128557885338061),
  (1446981063569767, 3770778071992774, 2055969824972995, 5357779813345287),
  (1446981063569767, 1885389035996387, 4111939649945990, 5357779813345287),
  (1937336288844920, 3621584424670837, 12552780930771293, 23465701936699472),
  (253088153019003, 3621584424670837, 819929962421557, 11732850968349736),
  (506176306038006, 3621584424670837, 819929962421557, 5866425484174868),
  (819929962421557, 2933212742087434, 60867239868849673, 217746114597053519),
  (819929962421557, 1466606371043717, 121734479737699346, 217746114597053519),
  (173253553799397, 1466606371043717, 12774795662272888, 108139754113004901),
  (346507107598794, 1466606371043717, 12601542108473491, 53336573870980592),
  (693014215197588, 1466606371043717, 12601542108473491, 26668286935490296),
  (1386028430395176, 1466606371043717, 12601542108473491, 13334143467745148),
  (1305450489746635, 1466606371043717, 5934470374600917, 6667071733872574),
  (2600934507664630, 3333535866936287, 47961115746412893, 61470251975896883),
  (1868333148392973, 3333535866936287, 16291823184267965, 29068358054480298),
  (403130429849659, 3333535866936287, 1757644157027816, 14534179027240149),
  (806260859699318, 3333535866936287, 1354513727178157, 5600321580151931),
  (2160774586877475, 4466928723544109, 9191351214988739, 19001107750784258),
  (4321549173754950, 4466928723544109, 9191351214988739, 9500553875392129),
  (2352989465309779, 2516812575924010, 6529159089275570, 6983741299468119),
  (1094583177347774, 1258406287962005, 6074576879083021, 6983741299468119),
  (3048086262715733, 4121073793715062, 535532422171235465, 724050581405888907),
  (987549365858202, 2060536896857531, 347014262936582023, 724050581405888907),
  (1975098731716404, 2060536896857531, 346026713570723821, 360995022254515688),
  (1889660566575277, 2060536896857531, 165529202443465977, 180497511127257844),
  (1718784236293023, 2060536896857531, 75280446879837055, 90248755563628922),
  (1377031575728515, 2060536896857531, 30156069098022594, 45124377781814461),
  (693526254599499, 2060536896857531, 7247117079815614, 21531920442478465),
  (1387052509198998, 2060536896857531, 6553590825216115, 9735691772810467),
  (1328960878040649, 3837577437976468, 2042528999581114, 5898114334833999),
  (1328960878040649, 1918788718988234, 4085057999162228, 5898114334833999),
  (369566518546532, 959394359494117, 2272001663490457, 5898114334833999),
  (2641568182036989, 3428754347164058, 7185571509017903, 9326868681998057),
  (927191008454960, 1714377173582029, 5971465344492709, 11041245855580086),
  (140004843327891, 1714377173582029, 450842416702666, 5520622927790043),
  (590847260030557, 3617500050686036, 1492532093435889, 9138122978476079),
  (590847260030557, 1808750025343018, 3575911446902335, 10946873003819097),
  (590847260030557, 904375012671509, 7151822893804670, 10946873003819097),
  (277319507389605, 904375012671509, 1539726638200319, 5021248995573794),
  (1539726638200319, 2510624497786897, 3634092291179848, 5925624008245303),
  (955694676364067, 4218124253016100, 1342560574114393, 5925624008245303),
  (955694676364067, 2109062126508050, 2685121148228786, 5925624008245303),
  (955694676364067, 1054531063254025, 5370242296457572, 5925624008245303),
  (2835859437071975, 3490077535749664, 4814860584669841, 5925624008245303),
  (1090820669197143, 1745038767874832, 4794917830291522, 7670662776120135),
  (218301285259727, 872519383937416, 2137474169722636, 8543182160057551),
  (218301285259727, 436259691968708, 4274948339445272, 8543182160057551),
  (171439275373, 218129845984354, 6885958108366, 8761312006041905),
  (171439275373, 109064922992177, 13771916216732, 8761312006041905),
  (13943355492105, 4435188464517041, 682881540562399, 217215169838342832),
  (27886710984210, 4435188464517041, 682881540562399, 108607584919171416),
  (55773421968420, 4435188464517041, 682881540562399, 54303792459585708),
  (111546843936840, 4435188464517041, 682881540562399, 27151896229792854),
  (223093687873680, 4435188464517041, 682881540562399, 13575948114896427),
  (446187375747360, 4435188464517041, 459787852688719, 4570379825189693),
  (905975228436079, 4502784144853367, 2731526162249596, 13575948114896427),
  (1811950456872158, 4502784144853367, 1825550933813517, 4536581985021530),
  (1825550933813517, 2268290992510765, 9100553715184867, 11307657122385662),
  (1382810875116269, 2268290992510765, 3446725153992036, 5653828561192831),
  (868476252256507, 3961059776851798, 1239621746791241, 5653828561192831),
  (868476252256507, 1980529888425899, 3347719745838989, 7634358449618730),
  (3347719745838989, 3817179224809365, 15127831487868970, 17249246787663359),
  (2878260266868613, 3817179224809365, 5064077960602984, 6716033781426997),
  (736390415425555, 1449427278308816, 2675731724353416, 5266606503118181),
  (11676776271147, 724713639154408, 84856945588651, 5266606503118181),
  (11676776271147, 362356819577204, 169713891177302, 5266606503118181),
  (11676776271147, 181178409788602, 351104558625751, 5447784912906783),
  (11676776271147, 90589204894301, 702209117251502, 5447784912906783),
  (713885893522649, 2769187058900542, 1404418234503004, 5447784912906783),
  (713885893522649, 1384593529450271, 2808836469006008, 5447784912906783),
  (106533141350130, 3416189221178527, 1874418286707313, 60106812451763215),
  (213066282700260, 3416189221178527, 1767885145357183, 28345311615292344),
  (426132565400520, 3416189221178527, 1767885145357183, 14172655807646172),
  (852265130801040, 3416189221178527, 1767885145357183, 7086327903823086),
  (1767885145357183, 3543163951911543, 19383381715173910, 38847828740293957),
  (3535770290714366, 3543163951911543, 17615496569816727, 17652332394191207),
  (3528376629517189, 3543163951911543, 7025142057962529, 7054584221139832),
  (3497849947392613, 3527292110569916, 10509289201908061, 10597748173051375),
  (1734203892107655, 1763646055284958, 10420830230764747, 10597748173051375),
  (852380864465176, 881823027642479, 10243912288478119, 10597748173051375),
  (822938701287873, 881823027642479, 4533568851308495, 4857962572704448),
  (2104587564956271, 2428981286352224, 4973229504845809, 5739785600346927),
  (890096921780159, 1214490643176112, 4206673409344691, 5739785600346927),
  (282851600192103, 607245321588056, 2956412818534558, 6347030921934983),
  (282851600192103, 303622660794028, 5912825637069116, 6347030921934983),
  (131040269795089, 151811330397014, 5609660621998338, 6498842252331997),
  (55134604596582, 75905665198507, 4775613596261261, 6574747917530504),
  (1488239637496009, 3287373958765252, 3010842818986675, 6650653582729011),
  (1488239637496009, 1643686979382626, 7509925275469359, 8294340562111637),
  (666396147804696, 821843489691313, 6725509988827081, 8294340562111637),
  (2322865304812223, 3736248536210162, 2833814110730302, 4558092025901475),
  (454741036707142, 1868124268105081, 1109536195559129, 4558092025901475),
  (1564277232266271, 3213108147003278, 2219072391118258, 4558092025901475),
  (1564277232266271, 1606554073501639, 4438144782236516, 4558092025901475),
  (2920098964801230, 3082323049701557, 13078494432975247, 13805061175006146),
  (2757874879900903, 3082323049701557, 6175963845472174, 6902530587503073),
  (1507985196670513, 1910103768900758, 3941411906770762, 4992426818602315),
  (552933312220134, 955051884450379, 3443330307159343, 5947478703052694),
  (469590955632996, 2973739351526347, 5316315251952845, 33666184751240196),
  (939181911265992, 2973739351526347, 5316315251952845, 16833092375620098),
  (1878363822531984, 2973739351526347, 5316315251952845, 8416546187810049),
  (716548011279010, 2721403418141851, 1499536304816631, 5695142769668198),
  (1499536304816631, 2847571384834099, 4432168632191282, 8416546187810049),
  (148144925886676, 2784487401487975, 299646150685839, 5632058786322074),
  (299646150685839, 2816029393161037, 895582153145030, 8416546187810049),
  (595936002459191, 2800258397324506, 1195228303830869, 5616287790485543),
  (595936002459191, 1400129198662253, 2986392610120929, 7016416989147796),
  (2986392610120929, 3508208494573898, 7164657225160240, 8416546187810049),
  (1232288362833980, 1754104247286949, 7145056625344411, 10170650435096998),
  (710472478381011, 1754104247286949, 2059731407795912, 5085325217548499),
  (2770203886176923, 3419714732417724, 6889666701768747, 8505039949966223),
  (1060346519968061, 1709857366208862, 5274293453571271, 8505039949966223),
  (205417836863630, 854928683104431, 2043546957176319, 8505039949966223),
  (1838129120312689, 3825055633430896, 2248964794039949, 4679984316535327),
  (1838129120312689, 1912527816715448, 4497929588079898, 4679984316535327),
  (881865211954965, 956263908357724, 5197740071579434, 5636248224893051),
  (403733257776103, 478131954178862, 5162965176041920, 6114380179071913),
  (164667280686672, 239065977089431, 4376217453698599, 6353446156161344),
  (1199494375617927, 3176723078080672, 2489257335519767, 6592512133250775),
  (1199494375617927, 1588361539040336, 6178009046657461, 8180873672291111),
  (405313606097759, 794180769520168, 4175144421023811, 8180873672291111),
  (8223221337675, 397090384760084, 177638391094186, 8577964057051195),
  (8223221337675, 198545192380042, 363500003526047, 8776509249431237),
  (8223221337675, 99272596190021, 735223228389769, 8875781845621258),
  (735223228389769, 4437890922810629, 2222116127844657, 13412945364621908),
  (1470446456779538, 4437890922810629, 2222116127844657, 6706472682310954),
  (2222116127844657, 3353236341155477, 25162054192005646, 37970254334365399),
  (1090995914533837, 3353236341155477, 5631429067556028, 17308508996604961),
  (2181991829067674, 3353236341155477, 4540433153022191, 6977636327724742),
  (1051614989159820, 3488818163862371, 3113977295299511, 10330872668880219),
  (2062362306139691, 3421027252508924, 4165592284459331, 6909845416371295),
  (351848679885229, 1710513626254462, 1421339152547367, 6909845416371295),
  (351848679885229, 855256813127231, 2842678305094734, 6909845416371295),
  (3194526984979963, 3882551114749263, 56797788369868876, 69030663252359503),
  (2506502855210663, 3882551114749263, 21029205316083793, 32574056068805120),
  (1130454595672063, 3882551114749263, 4742177281681233, 16287028034402560),
  (2260909191344126, 3882551114749263, 4742177281681233, 8143514017201280),
  (670420273080593, 4071757008600640, 6673049725664326, 40528364192155023),
  (670420273080593, 2035878504300320, 13346099451328652, 40528364192155023),
  (670420273080593, 1017939252150160, 27362619175737897, 41546303444305183),
  (161450647005513, 508969626075080, 13178934907170611, 41546303444305183),
  (161450647005513, 254484813037540, 26519320461346735, 41800788257342723),
  (34208240486743, 127242406518770, 11272060905837490, 41928030663861493),
  (34208240486743, 63621203259385, 22578330052161723, 41991651867120878),
  (4795277714101, 63621203259385, 1582504118601284, 20995825933560439),
  (9590555428202, 63621203259385, 1577708840887183, 10466102365150527),
  (19181110856404, 63621203259385, 1568118285458981, 5201240580945571),
  (1587299396315385, 2632430892102478, 15834631741441042, 26260687717765395),
  (271083950264146, 1316215446051239, 5679659715380835, 27576903163816634),
  (542167900528292, 1316215446051239, 5679659715380835, 13788451581908317),
  (1084335801056584, 1316215446051239, 5137491814852543, 6236118067928539),
  (2445660858919238, 3776166756989889, 13821508997453499, 21340785095888095),
  (1115154960848587, 3776166756989889, 2593538969085158, 8782309169449103),
  (1478384008236571, 2503071206229607, 3708693929933745, 6279237963219496),
  (569074948323997, 3139618981609748, 30045594123091379, 165763258249936503),
  (569074948323997, 1569809490804874, 60091188246182758, 165763258249936503),
  (569074948323997, 784904745402437, 120751451440689513, 166548162995338940),
  (353245151245557, 784904745402437, 37477369943020043, 83274081497669470),
  (706490302491114, 784904745402437, 37477369943020043, 41637040748834735),
  (628075859579791, 784904745402437, 16344811638812780, 20426068001716149),
  (471246973757145, 784904745402437, 5896154151076133, 9820581628156856),
  (157589202111853, 784904745402437, 985863336997705, 4910290814078428),
  (985863336997705, 2455145407039214, 5244495089212231, 13060631780598507),
  (985863336997705, 1227572703519607, 10488990178424462, 13060631780598507),
  (744153970475803, 1227572703519607, 3586597302887307, 5916529538539450),
  (628332533617582, 2958264769269725, 1517400304667163, 7144102242059057),
  (889067771049581, 2092918736394666, 2145732838284745, 5051183505664391),
  (889067771049581, 1046459368197333, 4291465676569490, 5051183505664391),
  (2131712010688209, 3048821436930862, 14190307900915634, 20295290690318701),
  (607301292222778, 1524410718465431, 8692626403735345, 21819701408784132),
  (1214602584445556, 1524410718465431, 8692626403735345, 10909850704392066),
  (904794450425681, 1524410718465431, 3237701051539312, 5454925352196033),
  (652827466634261, 3489668035330732, 1020476750882591, 5454925352196033),
  (652827466634261, 1744834017665366, 2040953501765182, 5454925352196033),
  (652827466634261, 872417008832683, 4081907003530364, 5454925352196033),
  (1571063289650267, 3163671180514358, 15277394972066831, 30764294796310897),
  (1571063289650267, 1581835590257179, 32125853233783929, 32346130386568076),
  (1560290989043355, 1581835590257179, 15952788040499891, 16173065193284038),
  (1538746387829531, 1581835590257179, 7866255443857872, 8086532596642019),
  (3075160552835921, 3252348503192420, 4570817738237804, 4834184093449599),
  (1448986301239711, 1626174251596210, 5756437684265720, 6460358345045809),
  (635899175441606, 813087125798105, 5688416198927237, 7273445470843914),
  (2051693463505280, 3636722735421957, 8665485079106227, 15359978067485933),
  (466664191588603, 3636722735421957, 752163949568959, 5861627666031988),
  (752163949568959, 2930813833015994, 3189820231884083, 12429164234469939),
  (752163949568959, 1465406916507997, 6379640463768166, 12429164234469939),
  (38920982629921, 1465406916507997, 145597855218236, 5481878658980971),
  (184518837848157, 3473642787744484, 660233386132786, 12429164234469939),
  (184518837848157, 1736821393872242, 1320466772265572, 12429164234469939),
  (184518837848157, 868410696936121, 2640933544531144, 12429164234469939),
  (369037675696314, 868410696936121, 2456414706682987, 5780376768766909),
  (2825452382379301, 3324393732851515, 41643710384296887, 48997495295836604),
  (2326511031907087, 3324393732851515, 17144962736378585, 24498747647918302),
  (1328628330962659, 3324393732851515, 4895588912419434, 12249373823959151),
  (3566960581456775, 4462490045553818, 6224217243382093, 7786883778405333),
  (1335715558679866, 2231245022776909, 5997266267038719, 10018128801182242),
  (440186094582823, 2231245022776909, 988201866447598, 5009064400591121),
  (1428387961030421, 3620154711684015, 1976403732895196, 5009064400591121),
  (3404791693925617, 4314609556137568, 7357599159716009, 9323673956728689),
  (1247486915856833, 2157304778068784, 6639011278560162, 11480978734797473),
  (168834526822441, 1078652389034392, 1797043822322851, 11480978734797473),
  (168834526822441, 539326194517196, 3762922171468143, 12020304929314669),
  (168834526822441, 269663097258598, 7525844342936286, 12020304929314669),
  (34002978193142, 134831548629299, 3065386734751045, 12155136477943968),
  (68005956386284, 134831548629299, 3065386734751045, 6077568238971984),
  (26602615265053, 3038784119485992, 107590825203481, 12289968026573267),
  (26602615265053, 1519392059742996, 241784265672015, 13809360086316263),
  (26602615265053, 759696029871498, 483568531344030, 13809360086316263),
  (26602615265053, 379848014935749, 967137062688060, 13809360086316263),
  (53205230530106, 379848014935749, 940534447423007, 6714756035690257),
  (993739677953113, 3547302025313003, 17780903742095822, 63471588440698305),
  (1987479355906226, 3547302025313003, 16787164064142709, 29962143207692651),
  (427656686499449, 3547302025313003, 1592264117046659, 13207420591189824),
  (855313372998898, 3547302025313003, 1592264117046659, 6603710295594912),
  (1592264117046659, 3301855147797456, 9671947331231091, 20056577764300283),
  (1592264117046659, 1650927573898728, 19343894662462182, 20056577764300283),
  (766800330097295, 825463786949364, 18631211560624081, 20056577764300283),
  (354068436622613, 412731893474682, 17205845356947879, 20056577764300283),
  (147702489885272, 206365946737341, 14355112949595475, 20056577764300283),
  (89039033033203, 206365946737341, 4282304550928732, 9925105908781471),
  (178078066066406, 206365946737341, 4193265517895529, 4859369981022065),
  (1838475620082232, 2532867963879703, 21911917255591313, 30188049619819095),
  (1144083276284761, 2532867963879703, 6245850807539385, 13827590827969696),
  (2288166552569522, 2532867963879703, 6245850807539385, 6913795413984848),
  (2788953100546961, 3456897706992424, 15988230643994146, 19817356498841823),
  (1060504247050749, 1728448853496212, 13219609036197218, 21545805352338035),
  (196279820302643, 864224426748106, 4893412720056401, 21545805352338035),
  (196279820302643, 432112213374053, 9786825440112802, 21545805352338035),
  (392559640605286, 432112213374053, 9590545619810159, 10556846569481991),
  (353007067836519, 432112213374053, 4135618801150904, 5062367178053969),
  (1741386173273412, 2747239695714011, 22364118330255371, 35282003830908090),
  (735532650832813, 2747239695714011, 4723116414801326, 17641001915454045),
  (1471065301665626, 2747239695714011, 3987583763968513, 7446881109870017),
  (166697755224884, 2349820707078003, 361588662842125, 5097060402792014),
  (361588662842125, 2548530201396007, 2864516150344643, 20189532116850052),
  (723177325684250, 2548530201396007, 2864516150344643, 10094766058425026),
  (1446354651368500, 2548530201396007, 2864516150344643, 5047383029212513),
  (512914186408883, 3797956615304260, 681649271476773, 5047383029212513),
  (512914186408883, 1898978307652130, 1363298542953546, 5047383029212513),
  (512914186408883, 949489153826065, 2726597085907092, 5047383029212513),
  (241075180796686, 2998436091519289, 646886323398357, 8045819120731802),
  (646886323398357, 4022909560365901, 11479217859365441, 71387898617739606),
  (1293772646796714, 4022909560365901, 11479217859365441, 35693949308869803),
  (2587545293593428, 4022909560365901, 10185445212568727, 15835519874251951),
  (1152181026820955, 4022909560365901, 1691594762032274, 5906305156943025),
  (539413735211319, 941697798288562, 2843775788853229, 4964607358654463),
  (68564836067038, 470848899144281, 722944219051995, 4964607358654463),
  (791509055119033, 2717728128899372, 1445888438103990, 4964607358654463),
  (791509055119033, 1358864064449686, 3683285931327013, 6323471423104149),
  (112077022894190, 679432032224843, 1043100439549877, 6323471423104149),
  (1155177462444067, 3501451727664496, 51758831764194635, 156885895712677477),
  (1155177462444067, 1750725863832248, 104672840990833337, 158636621576509725),
  (279814530527943, 875362931916124, 50709060405156949, 158636621576509725),
  (279814530527943, 437681465958062, 101697935340841841, 159074303042467787),
  (60973797548912, 218840732979031, 44321567639215895, 159074303042467787),
  (121947595097824, 218840732979031, 44260593841666983, 79427731154744378),
  (25054457216617, 218840732979031, 4546728264294794, 39713865577372189),
  (50108914433234, 218840732979031, 4521673807078177, 19747512422196579),
  (100217828866468, 218840732979031, 4471564892644943, 9764335844608774),
  (200435657732936, 218840732979031, 4471564892644943, 4882167922304387),
  (2121496222736170, 2550504327641709, 6182458085721669, 7432672249946096),
  (2466121960748621, 3716336124973048, 9090854000076494, 13699512702560853),
  (607953898262097, 1858168062486524, 5090149195854232, 15557680765047377),
  (607953898262097, 929084031243262, 10180298391708464, 15557680765047377),
  (143411882640466, 464542015621631, 4946327901010017, 16022222780669008),
  (286823765280932, 464542015621631, 4946327901010017, 8011111390334504),
  (940772205842765, 4005555695167252, 6694510955839588, 28503431881792395),
  (940772205842765, 2002777847583626, 14329794117521941, 30506209729376021),
  (940772205842765, 1001388923791813, 29600360440886647, 31507598653167834),
  (880155487893717, 1001388923791813, 13846561114302730, 15753799326583917),
  (758922051995621, 1001388923791813, 5590200425012961, 7376205201396052),
  (1902097824314935, 3688102600698026, 6222748653144234, 12065696725885891),
  (58046523965922, 1844051300349013, 379800580402577, 12065696725885891),
  (116093047931844, 1844051300349013, 321754056436655, 5110822712768439),
  (437847104368499, 3477437006558726, 1519202321610308, 12065696725885891),
  (437847104368499, 1738718503279363, 3038404643220616, 12065696725885891),
  (875694208736998, 1738718503279363, 2600557538852117, 5163489111303264),
  (18812983200485, 2581744555651632, 50295880595603, 6902207614582627),
  (18812983200485, 1290872277825816, 119404744391691, 8193079892408443),
  (18812983200485, 645436138912908, 238809488783382, 8193079892408443),
  (18812983200485, 322718069456454, 477618977566764, 8193079892408443),
  (18812983200485, 161359034728227, 974050938334013, 8354438927136670),
  (974050938334013, 4177219463568335, 1985727843068996, 8515797961864897),
  (1011676904734983, 2169289249148281, 2959778781403009, 6346508712716616),
  (2959778781403009, 3173254356358308, 34580920404903065, 37075087169089669),
  (1373151603223855, 1586627178179154, 33459905243940316, 38661714347268823),
  (579838014134278, 793313589089577, 28837934154746087, 39455027936358400),
  (366362439178979, 793313589089577, 9110420186566887, 19727513968179200),
  (732724878357958, 793313589089577, 9110420186566887, 9863756984089600),
  (672136167626339, 793313589089577, 4178541694522087, 4931878492044800),
  (1712602448499687, 2465939246022400, 41653417510155589, 59975855493627177),
  (479632825488487, 1232969623011200, 23330979526684001, 59975855493627177),
  (479632825488487, 616484811505600, 47141591878856489, 60592340305132777),
  (171390419735687, 308242405752800, 33690843452580201, 60592340305132777),
  (17269216859287, 154121202876400, 6806615816886912, 60746461508009177),
  (17269216859287, 77060601438200, 13613231633773824, 60746461508009177),
  (17269216859287, 38530300719100, 27243732484406935, 60784991808728277),
  (17269216859287, 19265150359550, 54504734185673157, 60804256959087827),
  (7636641679512, 9632575179775, 48212848053937999, 60813889534267602),
  (5640708179249, 9632575179775, 17805903286804198, 30406944767133801),
  (1648841178723, 9632575179775, 2601606482647936, 15198656095977013),
  (3297682357446, 9632575179775, 2599957641469213, 7594511760398619),
  (2603255323826659, 3802072167789197, 26025957873551698, 38011089102712195),
  (1404438479864121, 3802072167789197, 6318194082263540, 17104508467461499),
  (2808876959728242, 3802072167789197, 4913755602399419, 6651218149836151),
  (680305651647700, 1424572991023477, 2495987403314987, 5226645158812674),
  (2495987403314987, 2613322579406337, 228495465004959217, 239236927717000144),
  (2378652227223637, 2613322579406337, 108877001146459145, 119618463858500072),
  (2143981875040937, 2613322579406337, 49067769217209109, 59809231929250036),
  (1674641170675537, 2613322579406337, 19163153252584091, 29904615964625018),
  (735959761944737, 2613322579406337, 4210845270271582, 14952307982312509),
  (1471919523889474, 2613322579406337, 3474885508326845, 6169492701453086),
  (390139157600302, 3084746350726543, 1500933941173517, 11867561631585966),
  (780278315200604, 3084746350726543, 1500933941173517, 5933780815792983),
  (720655625972913, 1424517232533220, 2281212256374121, 4509263583259763),
  (8397009706303, 712258616266610, 53160929488479, 4509263583259763),
  (8397009706303, 356129308133305, 114718868683261, 4865392891393068),
  (114718868683261, 2432696445696534, 360950625462389, 7654218645222907),
  (114718868683261, 1216348222848267, 721901250924778, 7654218645222907),
  (836620119608039, 4435283434035587, 7300143339105829, 38701202683472016),
  (1673240239216078, 4435283434035587, 7300143339105829, 19350601341736008),
  (3346480478432156, 4435283434035587, 7300143339105829, 9675300670868004),
  (2257677522828725, 4435283434035587, 2462493003671827, 4837650335434002),
  (43667835954826, 2418825167717001, 1171767510492513, 64905912626960612),
  (87335671909652, 2418825167717001, 1171767510492513, 32452956313480306),
  (174671343819304, 2418825167717001, 1171767510492513, 16226478156740153),
  (349342687638608, 2418825167717001, 997096166673209, 6903826494511576),
  (997096166673209, 3451913247255788, 3689973875296843, 12774564909484365),
  (997096166673209, 1725956623627894, 8377043917266895, 14500521533112259),
  (134117854859262, 862978311813947, 2387684156280793, 15363499844926206),
  (268235709718524, 862978311813947, 2387684156280793, 7681749922463103),
  (2655919865999317, 4272364117138525, 4775368312561586, 7681749922463103),
  (414755543899980, 1704692902662289, 1454231158760089, 5977057019800814),
  (1454231158760089, 2988528509900407, 41547983533082452, 85383491179873685),
  (2908462317520178, 2988528509900407, 40093752374322363, 41197481334986639),
  (2828396125139949, 2988528509900407, 18080813644259069, 19104476412543116),
  (2668263740379491, 2988528509900407, 8528575437987511, 9552238206271558),
  (2347998970858575, 2988528509900407, 3752456334851732, 4776119103135779),
  (2218131499192214, 3882323806518093, 2728793566567685, 4776119103135779),
  (617703610932963, 4329221454826936, 2534578862798480, 17763783467616587),
  (617703610932963, 2164610727413468, 5686861336529923, 19928394195030055),
  (617703610932963, 1082305363706734, 11373722673059846, 19928394195030055),
  (76550929079596, 541152681853367, 2895602080169233, 20469546876883422),
  (153101858159192, 541152681853367, 2895602080169233, 10234773438441711),
  (306203716318384, 541152681853367, 2742500222010041, 4846810378294172),
  (319095032862955, 2423405189147086, 709444816509311, 5387963060147539),
  (319095032862955, 1211702594573543, 1737984665881577, 6599665654721082),
  (1737984665881577, 3299832827360541, 4114159397489064, 7811368249294625),
  (120407020640445, 2255767710967042, 296543525043058, 5555600538327583),
  (120407020640445, 1127883855483521, 593087050086116, 5555600538327583),
  (713494070726561, 3341742196905552, 1186174100172232, 5555600538327583),
  (713494070726561, 1670871098452776, 3085842271071025, 7226471636780359),
  (713494070726561, 835435549226388, 6171684542142050, 7226471636780359),
  (295776296113367, 417717774613194, 5116897447503741, 7226471636780359),
  (86917408806770, 208858887306597, 3007323258227123, 7226471636780359),
  (3094240667033893, 3717665262043478, 6014646516454246, 7226471636780359),
  (1235408036012154, 1858832631021739, 6038229432140287, 9085304267802098),
  (611983441002569, 1858832631021739, 1495577298239238, 4542652133901049),
  (2107560739241807, 3200742382461394, 2991154596478476, 4542652133901049),
  (507189548011110, 1600371191230697, 1946846607067013, 6143023325131746),
  (1946846607067013, 3071511662565873, 51632390879764558, 81459674417943395),
  (822181551568153, 3071511662565873, 10491462895008784, 39194081377688761),
  (1644363103136306, 3071511662565873, 9669281343440631, 18061284857561444),
  (217214543706739, 3071511662565873, 638638914659909, 9030642428780722),
  (434429087413478, 3071511662565873, 638638914659909, 4515321214390361),
  (1073068002073387, 3793416438478117, 1277277829319818, 4515321214390361),
  (2350345831393205, 4154368826434239, 9605593152819251, 16978427693693078),
  (546322836352171, 4154368826434239, 1116379305972712, 8489213846846539),
  (570056469620541, 2167422510206150, 1662702142324883, 6321791336640389),
  (570056469620541, 1083711255103075, 3895460754270307, 7405502591743464),
  (192709458398575, 3702751295871732, 634530059333732, 12191965142718271),
  (192709458398575, 1851375647935866, 1269060118667464, 12191965142718271),
  (192709458398575, 925687823967933, 2538120237334928, 12191965142718271),
  (385418916797150, 925687823967933, 2345410778936353, 5633138659375169),
  (2730829695733503, 3279413241671551, 12883310645073215, 15471378384389822),
  (2182246149795455, 3279413241671551, 5147621452878304, 7735689192194911),
  (737237327821169, 2228137975261680, 1822316385740528, 5507551216933231),
  (737237327821169, 1114068987630840, 4381870099302225, 6621620204564071),
  (180202834005749, 557034493815420, 2142119994040379, 6621620204564071),
  (180202834005749, 278517246907710, 4284239988080758, 6621620204564071),
  (40944210551894, 139258623453855, 1946859771597445, 6621620204564071),
  (1987803982149339, 3380439414008963, 3893719543194890, 6621620204564071),
  (285325165767997, 1620590395277554, 880493716057712, 5001029809286517),
  (285325165767997, 810295197638777, 1760987432115424, 5001029809286517),
  (2046312597883421, 2905662503462647, 62865040202850057, 89265242409703280),
  (1186962692304195, 2905662503462647, 18232418997998417, 44632621204851640),
  (2373925384608390, 2905662503462647, 18232418997998417, 22316310602425820),
  (1842188265754133, 2905662503462647, 7074263696785507, 11158155301212910),
  (778714028045619, 2905662503462647, 1495186046179052, 5579077650606455),
  (2273900074224671, 4242370077034551, 2990372092358104, 5579077650606455),
  (48118231347481, 668353786785952, 353548302762272, 4910723863820503),
  (48118231347481, 334176893392976, 755214836872025, 5244900757213479),
  (48118231347481, 167088446696488, 1558547905091531, 5411989203909967),
  (48118231347481, 83544223348244, 3117095810183062, 5411989203909967),
  (6346119673359, 41772111674122, 828548536129516, 5453761315584089),
  (6346119673359, 20886055837061, 1663443191932391, 5474647371421150),
  (1663443191932391, 2737323685710575, 5003021815143891, 8232857112968786),
  (886593258659498, 4116428556484393, 3249342474132701, 15086609355163754),
  (1773186517318996, 4116428556484393, 3249342474132701, 7543304677581877),
  (1476155956813705, 1713438060548742, 5022528991451697, 5829866617033135),
  (619436926539334, 856719030274371, 4834628292409593, 6686585647307506),
  (1491335468755840, 3343292823653753, 10821503104095177, 24259768795850642),
  (2982670937511680, 3343292823653753, 10821503104095177, 12129884397925321),
  (3445536379447713, 4393295787135784, 6067585430817320, 7736588610789537),
  (1248888485879821, 2196647893567892, 4398582250845103, 7736588610789537),
  (150564539095875, 1098323946783946, 1211140429996544, 8834912557573483),
  (150564539095875, 549161973391973, 2572845399088963, 9384074530965456),
  (301129078191750, 549161973391973, 2572845399088963, 4692037265482728),
  (226826766347599, 2346018632741364, 1640883547424720, 16971292402581521),
  (226826766347599, 1173009316370682, 3281767094849440, 16971292402581521),
  (226826766347599, 586504658185341, 6563534189698880, 16971292402581521),
  (453653532695198, 586504658185341, 6336707423351281, 8192393872198090),
  (2240510487252236, 4096196936099045, 4801823381709527, 8778898530383431),
  (219962097315098, 2341350797142193, 604786135720525, 6437547733241238),
  (604786135720525, 3218773866620619, 1649496466071246, 8778898530383431),
  (1044710330350721, 2780062331881406, 2254282601791771, 5998836198502025),
  (1044710330350721, 1390031165940703, 4508565203583542, 5998836198502025),
  (1858841851712899, 3694433682221364, 30900921984358544, 61415341431822485),
  (11625010602217, 1847216841110682, 398127547496820, 63262558272933167),
  (11625010602217, 923608420555341, 796255094993640, 63262558272933167),
  (23250021204434, 923608420555341, 784630084391423, 31169474926188913),
  (46500042408868, 923608420555341, 761380063186989, 15122933252816786),
  (93000084817736, 923608420555341, 761380063186989, 7561466626408393),
  (854380148004725, 4242537523481867, 2377140274378703, 11804004149890260),
  (1708760296009450, 4242537523481867, 2377140274378703, 5902002074945130),
  (2377140274378703, 2951001037472565, 43828905256456851, 54409555160515472),
  (1803279511284841, 2951001037472565, 16624127676199115, 27204777580257736),
  (655557985097117, 2951001037472565, 3021738886070247, 13602388790128868),
  (1311115970194234, 2951001037472565, 3021738886070247, 6801194395064434),
  (3021738886070247, 3400597197532217, 123491787383198348, 138974888938761245),
  (2642880574608277, 3400597197532217, 52682902626513587, 67787145870614514),
  (1885163951684337, 3400597197532217, 18789329691206330, 33893572935307257),
  (369730705836457, 3400597197532217, 1657677870634473, 15246487868887520),
  (739461411672914, 3400597197532217, 1657677870634473, 7623243934443760),
  (1657677870634473, 3811621967221880, 9767312176518193, 22458707033641617),
  (1657677870634473, 1905810983610940, 21192302223670859, 24364518017252557),
  (704772378829003, 952905491805470, 18724858808918164, 25317423509058027),
  (228319632926268, 476452745902735, 12132294108778301, 25317423509058027),
  (456639265852536, 476452745902735, 11903974475852033, 12420485381577646),
  (436825785802337, 476452745902735, 5693731785063210, 6210242690788823),
  (2787209852519768, 3343347718345779, 7964430731857365, 9553590409134602),
  (2231071986693757, 3343347718345779, 3187635527290064, 4776795204567301),
  (1358636052527281, 4060071461456540, 2957111902540108, 8836866666023841),
  (1358636052527281, 2030035730728270, 7272859857607497, 10866902396752111),
  (343618187163146, 1015017865364135, 3678817318462883, 10866902396752111),
  (687236374326292, 1015017865364135, 3335199131299737, 4925942265693988),
  (872227998452743, 2462971132846994, 2103910880193935, 5940960131058123),
  (872227998452743, 1231485566423497, 5080049758840613, 7172445697481620),
  (1493826910099803, 3586222848740810, 7982104980981004, 19162599810127547),
  (1493826910099803, 1793111424370405, 17458036872061811, 20955711234497952),
  (1194542395829201, 1793111424370405, 6980181254812835, 10477855617248976),
  (595973367287997, 1793111424370405, 1741253446188347, 5238927808624488),
  (1741253446188347, 2619463904312244, 29052001873589546, 43704533893366309),
  (431521494032225, 1309731952156122, 14830991347845008, 45014265845522431),
  (431521494032225, 654865976078061, 30093504189722241, 45669131821600492),
  (208177011986389, 654865976078061, 7258938278921995, 22834565910800246),
  (416354023972778, 654865976078061, 7258938278921995, 11417282955400123),
  (177842071867495, 654865976078061, 1461375765288186, 5381208489661031),
  (1639217837155681, 3018037232869546, 6201187204887734, 11417282955400123),
  (130199220720908, 1509018616434773, 1115290675096253, 12926301571834896),
  (260398441441816, 1509018616434773, 1115290675096253, 6463150785917448),
  (1115290675096253, 3231575392958724, 7212540933461150, 20898470974187117),
  (1115290675096253, 1615787696479362, 15540372542018553, 22514258670666479),
  (307396826856572, 807893848239681, 8566486413370627, 22514258670666479),
  (614793653713144, 807893848239681, 8259089586514055, 10853182411213399),
  (421693459186607, 807893848239681, 2621651651314052, 5022644281486859),
  (128076045637389, 2915269064863270, 1373343431877746, 31260065865256289),
  (128076045637389, 1457634532431635, 2874762909392881, 32717700397687924),
  (256152091274778, 1457634532431635, 2874762909392881, 16358850198843962),
  (512304182549556, 1457634532431635, 2874762909392881, 8179425099421981),
  (2362458726843325, 3360895283495173, 3387067091942437, 4818529815926808),
  (977802183979033, 2409264907963404, 3319626538149543, 8179425099421981),
  (977802183979033, 1204632453981702, 7617055260278119, 9384057553403683),
  (375485956988182, 602316226990851, 5850052967152555, 9384057553403683),
  (1083696346957957, 4390870663206416, 1232352033943470, 4993186890197267),
  (1083696346957957, 2195435331603208, 2464704067886940, 4993186890197267),
  (1083696346957957, 1097717665801604, 4929408135773880, 4993186890197267),
  (534837514057155, 548858832900802, 5400466895407648, 5542045723098069),
  (260408097606754, 274429416450401, 5258888067717227, 5542045723098069),
  (2611058595549746, 2908237569774235, 4975730412336385, 5542045723098069),
  (3361647361449979, 4225141646436152, 4409415101574701, 5542045723098069),
  (1249076538231903, 2112570823218076, 3276784480051333, 5542045723098069),
  (192791126622865, 1056285411609038, 1204314363627462, 6598331134707107),
  (192791126622865, 528142705804519, 2408628727254924, 6598331134707107),
  (2601419853877789, 3563236920255813, 4817257454509848, 6598331134707107),
  (698290493406412, 1517547107225647, 2337893280906177, 5080784027481460),
  (2337893280906177, 2540392013740730, 8410260829531355, 9138723148447837),
  (1067697274035812, 1270196006870365, 7681798510614873, 9138723148447837),
  (2679837665790325, 3934263570788736, 3545036206991584, 5204459577659101),
  (712705880395957, 1967131785394368, 1885612836324067, 5204459577659101),
  (712705880395957, 983565892697184, 4483931553044091, 6188025470356285),
  (220922934047365, 491782946348592, 2779837635731897, 6188025470356285),
  (220922934047365, 245891473174296, 5559675271463794, 6188025470356285),
  (97977197460217, 122945736587148, 4931325072571303, 6188025470356285),
  (36504329166643, 61472868293574, 3674624674786321, 6188025470356285),
  (5767895019856, 30736434146787, 1166991774236213, 6218761904503072),
  (1166991774236213, 3109380952251536, 2345519338512138, 6249498338649859),
  (1166991774236213, 1554690476125768, 4691038677024276, 6249498338649859),
  (389646536173329, 777345238062884, 3522225551572022, 7026843576712743),
  (973917141887, 388672619031442, 18581443573188, 7415516195744185),
  (973917141887, 194336309515721, 38136804288263, 7609852505259906),
  (38136804288263, 3804926252629953, 154495051436826, 15414041320035533),
  (76273608576526, 3804926252629953, 116358247148563, 5804557533702790),
  (116358247148563, 2902278766851395, 385263711450178, 9609483786332743),
  (268905464301615, 3353602509740674, 501621958598741, 6255881276592069),
  (268905464301615, 1676801254870337, 1272149381499097, 7932682531462406),
  (1272149381499097, 3966341265731203, 9442856599096909, 29441190114988758),
  (2544298762998194, 3966341265731203, 9442856599096909, 14720595057494379),
  (1122256260265185, 3966341265731203, 1521430940217127, 5377126895881588),
  (1521430940217127, 2688563447940794, 6808805341181751, 12032031609553585),
  (177149216246730, 1344281723970397, 1762728289056647, 13376313333523982),
  (354298432493460, 1344281723970397, 1762728289056647, 6688156666761991),
  (2117026721550107, 4016219195366194, 3525456578113294, 6688156666761991),
  (108917123867010, 2008109597683097, 471673613331607, 8696266264445088),
  (471673613331607, 4348133132222544, 1161181474397234, 10704375862128185),
  (471673613331607, 2174066566111272, 2794036562126075, 12878442428239457),
  (471673613331607, 1087033283055636, 6059746737583757, 13965475711295093),
  (471673613331607, 543516641527818, 12591167088499121, 14508992352822911),
  (199915292567698, 271758320763909, 10873257116743029, 14780750673586820),
  (128072264371487, 271758320763909, 3482881779949619, 7390375336793410),
  (3482881779949619, 3695187668396705, 80362425467584211, 85261074693888124),
  (3270575891502533, 3695187668396705, 37731888120640149, 42630537346944062),
  (2845964114608361, 3695187668396705, 16416619447168118, 21315268673472031),
  (1996740560820017, 3695187668396705, 4760614830022094, 8810040502537663),
  (206447852131598, 2557426417070479, 504741305374927, 6252614085467184),
  (504741305374927, 3126307042733592, 3441343536512758, 21315268673472031),
  (504741305374927, 1563153521366796, 7387428378400443, 22878422194838827),
  (504741305374927, 781576760683398, 14774856756800886, 22878422194838827),
  (113952925033228, 390788380341699, 6671291318762945, 22878422194838827),
  (227905850066456, 390788380341699, 6557338393729717, 11243816907248564),
  (65023319791213, 390788380341699, 935429940105435, 5621908453624282),
  (935429940105435, 2810954226812141, 5742626280215036, 17256513741214545),
  (1870859880210870, 2810954226812141, 4807196340109601, 7222779757201202),
  (1195806461509000, 3611389878600601, 3322378456627599, 10033733984013343),
  (2126571995118599, 3211172052706371, 4518184918136599, 6822561931306972),
  (1106903952483113, 3411280965653486, 3255779842497053, 10033733984013343),
  (1106903952483113, 1705640482826743, 6511559684994106, 10033733984013343),
  (1240608981917693, 4164046750593300, 1748776404057176, 5869687233420043),
  (1240608981917693, 2082023375296650, 3497552808114352, 5869687233420043),
  (199597294269368, 1041011687648325, 1325015677078029, 6910698921068368),
  (1325015677078029, 3455349460534184, 10999320005162968, 28683807371921797),
  (1325015677078029, 1727674730267092, 21998640010325936, 28683807371921797),
  (461178311944483, 863837365133546, 15313472648730075, 28683807371921797),
  (29259629377710, 431918682566773, 1943137925538353, 28683807371921797),
  (58519258755420, 431918682566773, 1913878296160643, 14125944344677512),
  (117038517510840, 431918682566773, 1913878296160643, 7062972172338756),
  (1913878296160643, 3531486086169378, 13631225108146181, 25152321285752419),
  (148135253075954, 1765743043084689, 2110128930539943, 25152321285752419),
  (296270506151908, 1765743043084689, 1961993677463989, 11693289121333865),
  (592541012303816, 1765743043084689, 1665723171312081, 4963773039124588),
  (1665723171312081, 2481886519562294, 4516528367231794, 6729516082209277),
  (424779911530934, 1240943259781147, 2728320563785245, 7970459341990424),
  (2728320563785245, 3985229670995212, 22676124333343828, 33122780627742843),
  (735705728287639, 1992614835497606, 12229468038944813, 33122780627742843),
  (735705728287639, 996307417748803, 25194641806177265, 34119088045491646),
  (475104038826475, 996307417748803, 8135097783431442, 17059544022745823),
  (950208077652950, 996307417748803, 7659993744604967, 8031618302498510),
  (3644184593355712, 4015809151249255, 8192477924268521, 9027925720247313),
  (2042235046413780, 2506058284499029, 5314795081875949, 6521867435748284),
  (2053861364001807, 3260933717874142, 38547916360361057, 61202865206233585),
  (423394505064736, 1630466858937071, 16316362019553265, 62833332065170656),
  (846789010129472, 1630466858937071, 16316362019553265, 31416666032585328),
  (63111161321873, 1630466858937071, 608029003260601, 15708333016292664),
  (126222322643746, 1630466858937071, 608029003260601, 7854166508146332),
  (608029003260601, 3927083254073166, 19101343746366123, 123370047735205217),
  (608029003260601, 1963541627036583, 38202687492732246, 123370047735205217),
  (1216058006521202, 1963541627036583, 37594658489471645, 60703253054084317),
  (468574386005821, 1963541627036583, 7008744769426576, 29369855713523867),
  (937148772011642, 1963541627036583, 6540170383420755, 13703157043243642),
  (1874297544023284, 1963541627036583, 6540170383420755, 6851578521621821),
  (4006907853114837, 4407560074329202, 10235670098334526, 11259138595951023),
  (1803127815950236, 2203780037164601, 11015329416668265, 13462918633115624),
  (1402475594735871, 2203780037164601, 4283870100110453, 6731459316557812),
  (918140441831547, 3365729658278906, 7028154245127970, 25763887645116943),
  (918140441831547, 1682864829139453, 14974448932087487, 27446752474256396),
  (153416054523641, 1682864829139453, 1251072694959289, 13723376237128198),
  (306832109047282, 1682864829139453, 1251072694959289, 6861688118564099),
  (1557904804006571, 4272276473851776, 2502145389918578, 6861688118564099),
  (1557904804006571, 2136138236925888, 5004290779837156, 6861688118564099),
  (489835685543627, 1068069118462944, 3636729126653840, 7929757237027043),
  (489835685543627, 534034559231472, 7273458253307680, 7929757237027043),
  (222818405927891, 267017279615736, 6839977675516208, 8196774516642779),
  (89309766120023, 133508639807868, 5572490600509660, 8330283156450647),
  (22555446216089, 66754319903934, 2814698044568673, 8330283156450647),
  (22555446216089, 33377159951967, 5629396089137346, 8330283156450647),
  (1470121377152128, 4181830158201307, 2928509021824045, 8330283156450647),
  (1458387644671917, 2074226499124670, 4398630398976173, 6256056657325977),
  (421274395109582, 1037113249562335, 2962478535735951, 7293169906888312),
  (2962478535735951, 3646584953444156, 9729984397427017, 11976868109894803),
  (1139186059013873, 1823292476722078, 8622286743973104, 13800160586616881),
  (227539820652834, 911646238361039, 3671952721982161, 14711806824977920),
  (455079641305668, 911646238361039, 3671952721982161, 7355903412488960),
  (3671952721982161, 3677951706244480, 22941875614504302, 22979356475827919),
  (1832976868859921, 1838975853122240, 22904394753180685, 22979356475827919),
  (913488942298801, 919487926561120, 22829433030533451, 22979356475827919),
  (453744979018241, 459743963280560, 22679509585238983, 22979356475827919),
  (223872997377961, 229871981640280, 22379662694650047, 22979356475827919),
  (108937006557821, 114935990820140, 21779968913472175, 22979356475827919),
  (51469011147751, 57467995410070, 20580581351116431, 22979356475827919),
  (22735013442716, 28733997705035, 18181806226404943, 22979356475827919),
  (16736029180397, 28733997705035, 6683759973900785, 11475311239061442),
  (4738060655759, 28733997705035, 946104354370064, 5737655619530721),
  (950842415025823, 2883194808617878, 1892208708740128, 5737655619530721),
  (950842415025823, 1441597404308939, 4735259832506079, 7179253023839660),
  (1145633320586249, 3589626511919830, 2751354066915205, 8620850428148599),
  (1145633320586249, 1794813255959915, 5502708133830410, 8620850428148599),
  (944056227149819, 3413018586094342, 1440509612362402, 5207831842054257),
  (944056227149819, 1706509293047171, 3825075451874623, 6914341135101428),
  (367904884323909, 3457170567550714, 9747130153674101, 91592944049365735),
  (367904884323909, 1728585283775357, 19494260307348202, 91592944049365735),
  (735809768647818, 1728585283775357, 19126355423024293, 44932179382795189),
  (1471619537295636, 1728585283775357, 18390545654376475, 21601797049509916),
  (1214653790815915, 1728585283775357, 7589647129621517, 10800898524754958),
  (700722297856473, 1728585283775357, 2189197867244038, 5400449262377479),
  (2889920165100511, 3564517273076418, 4378395734488076, 5400449262377479),
  (1107661528562302, 1782258636538209, 4464003735160975, 7182707898915688),
  (872649785703131, 3591353949457844, 7414262706211443, 30513090232200961),
  (872649785703131, 1795676974728922, 14828525412422886, 30513090232200961),
  (872649785703131, 897838487364461, 30529700610548903, 31410928719565422),
  (847461084041801, 897838487364461, 14824236250766192, 15705464359782711),
  (797083680719141, 897838487364461, 6572962230515266, 7403812936209125),
  (3219220199447614, 4150825711786793, 12180551923716635, 15705464359782711),
  (2287614687108435, 4150825711786793, 3184012400271062, 5777319323997959),
  (83150907057044, 813246806105583, 507554569487121, 4964072517892376),
  (507554569487121, 2482036258946188, 7779620356420903, 38043790690298403),
  (507554569487121, 1241018129473094, 15559240712841806, 38043790690298403),
  (507554569487121, 620509064736547, 31626035995170733, 38664299755034950),
  (394600074237695, 620509064736547, 12293886117653258, 19332149877517475),
  (168691083738843, 620509064736547, 2543465637025099, 9355820406390464),
  (337382167477686, 620509064736547, 2543465637025099, 4677910203195232),
  (204510535427483, 2338955101597616, 1076807947356240, 12315284572724627),
  (204510535427483, 1169477550798808, 2358126430139963, 13484762123523435),
  (204510535427483, 584738775399404, 4716252860279926, 13484762123523435),
  (204510535427483, 292369387699702, 9637016255987335, 13777131511223137),
  (58325841577632, 146184693849851, 5496901000751533, 13777131511223137),
  (116651683155264, 146184693849851, 5438575159173901, 6815473408686643),
  (2074397791060918, 3480829051268247, 8210472491782995, 13777131511223137),
  (667966530853589, 3480829051268247, 987923470744632, 5148151229977445),
  (1655890001598221, 4314490140622846, 5287626944685706, 13777131511223137),
  (1655890001598221, 2157245070311423, 12231143890969633, 15934376581534560),
  (1154534932885019, 2157245070311423, 4263955600202353, 7967188290767280),
  (280361454818713, 3983594145383640, 1273270614733467, 18091621651845983),
  (280361454818713, 1991797072691820, 2546541229466934, 18091621651845983),
  (280361454818713, 995898536345910, 5093082458933868, 18091621651845983),
  (280361454818713, 497949268172955, 10186164917867736, 18091621651845983),
  (62773641464471, 497949268172955, 1108967271212509, 8796836191836514),
  (1108967271212509, 4398418095918257, 3452449096566469, 13693203555927726),
  (2217934542425018, 4398418095918257, 3452449096566469, 6846601777963863),
  (10422713118648, 1224091841022803, 47873702050427, 5622509936941060),
  (47873702050427, 2811254968470530, 260213936489431, 15280366683375453),
  (47873702050427, 1405627484235265, 520427872978862, 15280366683375453),
  (95747404100854, 1405627484235265, 472554170928435, 6937369599570094),
  (472554170928435, 3468684799785047, 1609157320987013, 11811681883590406),
  (945108341856870, 3468684799785047, 1609157320987013, 5905840941795203),
  (664048979130143, 1218578071005078, 2554265662843883, 4687262870790125),
  (54759943627604, 609289035502539, 421268454897641, 4687262870790125),
  (476028398525245, 2648275953146332, 9887076481774937, 55004505980570433),
  (476028398525245, 1324137976573166, 20250181362075119, 56328643957143599),
  (476028398525245, 662068988286583, 40976391122675483, 56990712945430182),
  (289987808763907, 662068988286583, 12481034649960392, 28495356472715091),
  (579975617527814, 662068988286583, 12191046841196485, 13916643742214254),
  (497882246769045, 662068988286583, 5232724970089358, 6958321871107127),
  (1920411787161548, 3810195429696855, 3507128069071589, 6958321871107127),
  (12653061204905, 1574063220705136, 43281205831146, 5384258650401991),
  (12653061204905, 787031610352568, 86562411662292, 5384258650401991),
  (12653061204905, 393515805176284, 173124823324584, 5384258650401991),
  (12653061204905, 196757902588142, 346249646649168, 5384258650401991),
  (12653061204905, 98378951294071, 705152354503241, 5482637601696062),
  (705152354503241, 2741318800848031, 1435610831416292, 5581016552990133),
  (2140763185919533, 4161167676919082, 2871221662832584, 5581016552990133),
  (60179347459992, 2080583838459541, 161426772675035, 5581016552990133),
  (221606120135027, 3830800195724837, 322853545350070, 5581016552990133),
  (101247425215043, 875108178632648, 544459665485097, 4705908374357485),
  (101247425215043, 437554089316324, 1088919330970194, 4705908374357485),
  (101247425215043, 218777044658162, 2279086087155431, 4924685419015647),
  (101247425215043, 109388522329081, 4558172174310862, 4924685419015647),
  (2142382628853541, 2517036970672364, 6334041558459618, 7441722389688011),
  (883864143517359, 1258518485336182, 5226360727231225, 7441722389688011),
  (254604900849268, 629259242668091, 3010999064774439, 7441722389688011),
  (3265603965623707, 4035490816178051, 19084413992043706, 23583685654400215),
  (2495717115069363, 4035490816178051, 6044712607308917, 9774097419111082),
  (955943413960675, 4035490816178051, 1157663897753376, 4887048709555541),
  (2113607311714051, 4461269762866796, 4428935107220803, 9348318472422337),
  (2113607311714051, 2230634881433398, 10971477526155657, 11578953353855735),
  (998289870997352, 1115317440716699, 10364001698455579, 11578953353855735),
  (881262301278005, 1115317440716699, 4133893870888709, 5231817956569518),
  (1517984892603950, 2615908978284759, 5201161839651161, 8963044375570976),
  (719639651865673, 4481522187785488, 1859340110654487, 11578953353855735),
  (719639651865673, 2240761093892744, 3718680221308974, 11578953353855735),
  (719639651865673, 1120380546946372, 8157000094483621, 12699333900802107),
  (159449378392487, 560190273473186, 3614666288165135, 12699333900802107),
  (159449378392487, 280095136736593, 7229332576330270, 12699333900802107),
  (38803620048381, 280095136736593, 860263815905026, 6209619382032757),
  (899067435953407, 3244857259384675, 248964072518996977, 898545365712818382),
  (1798134871906814, 3244857259384675, 248964072518996977, 449272682856409191),
  (351412484428953, 3244857259384675, 24152024848577905, 223013912798512258),
  (702824968857906, 3244857259384675, 24152024848577905, 111506956399256129),
  (1405649937715812, 3244857259384675, 23449199879719999, 54131049569935727),
  (2811299875431624, 3244857259384675, 22043549942004187, 25443096155275526),
  (2377742491478573, 3244857259384675, 9322001864366424, 12721548077637763),
  (1510627723572471, 3244857259384675, 2205913963761307, 4738345409126544),
  (2205913963761307, 2369172704563272, 7433083374667556, 7983202668511219),
  (1021327611479671, 1184586352281636, 7904291692303564, 9167789020792855),
  (429034435338853, 592293176140818, 7069828799153126, 9760082196933673),
  (132887847268444, 296146588070409, 4379575401372579, 9760082196933673),
  (265775694536888, 296146588070409, 4246687554104135, 4731967804431632),
  (1880703651888319, 2365983902215816, 3996812104780005, 5028114392502041),
  (697711700780411, 1182991951107908, 2965509817057969, 5028114392502041),
  (106215725226457, 591495975553954, 1009120966840354, 5619610368055995),
  (106215725226457, 295747987776977, 2124457658907165, 5915358355832972),
  (2124457658907165, 2957679177916486, 10834719744988739, 15084143877359407),
  (645618069948922, 1478839588958243, 6585295612618071, 15084143877359407),
  (1291236139897844, 1478839588958243, 5939677542669149, 6802652144200582),
  (2538351470568858, 3401326072100291, 8718687102544019, 11682817805259116),
  (1675376869037425, 3401326072100291, 2877278199914461, 5841408902629558),
  (2877278199914461, 2920704451314779, 78159986935850836, 79339641806284545),
  (2833851948514143, 2920704451314779, 37073240058451492, 38209468677484883),
  (2746999445713507, 2920704451314779, 16595005996852297, 17644382113085052),
  (2573294440112235, 2920704451314779, 7772814940309771, 8822191056542526),
  (3361719412038508, 4411095528271263, 19034481489102231, 24976182092671094),
  (2312343295805753, 4411095528271263, 6546390442766684, 12488091046335547),
  (195549387928789, 4038497759032142, 409140451269032, 8449593287303405),
  (195549387928789, 2019248879516071, 1013830290466853, 10468842166819476),
  (391098775857578, 2019248879516071, 1013830290466853, 5234421083409738),
  (1013830290466853, 2617210541704869, 4837518713582568, 12488091046335547),
  (2027660580933706, 2617210541704869, 3823688423115715, 4935440252315339),
  (2075023607039317, 3776325397010104, 446766988500329929, 813069075212477595),
  (186860908534265, 1888162698505052, 80651762696716528, 814957237910982647),
  (186860908534265, 944081349252526, 161303525393433056, 814957237910982647),
  (186860908534265, 472040674626263, 322793911695400377, 815429278585608910),
  (373721817068530, 472040674626263, 322793911695400377, 407714639292804455),
  (275402959510797, 472040674626263, 118798890569242751, 203621299309089096),
  (78765244395331, 472040674626263, 16988240914698203, 101810649654544548),
  (157530488790662, 472040674626263, 16988240914698203, 50905324827272274),
  (315060977581324, 472040674626263, 16988240914698203, 25452662413636137),
  (158081280536385, 472040674626263, 4182869067611942, 12490310869504937),
  (316162561072770, 472040674626263, 4024787787075557, 6009135097439337),
  (1100362462115527, 3240587886032800, 8642615249404939, 25452662413636137),
  (1100362462115527, 1620293943016400, 18385592960925405, 27072956356652537),
  (290215490607327, 810146971508200, 9698229565198273, 27072956356652537),
  (290215490607327, 405073485754100, 19686674621003873, 27478029842406637),
  (87678747730277, 202536742877050, 11982998147331386, 27680566585283687),
  (87678747730277, 101268371438525, 23965996294662772, 27680566585283687),
  (74089124022029, 101268371438525, 10088668440009914, 13789649106922581),
  (46909876605533, 101268371438525, 3170388948245857, 6844190367742028),
  (3170388948245857, 3422095183871014, 6434597649702780, 6945458739180553),
  (1459341356310350, 1711047591935507, 5923736560225007, 6945458739180553),
  (3054824750977327, 4328253165558030, 7956839132246788, 11273711904738583),
  (890698168198312, 2164126582779015, 4639966359754993, 11273711904738583),
  (1781396336396624, 2164126582779015, 3749268191556681, 4554792660979784),
  (1471871861066789, 2277396330489892, 4342409812147811, 6718919243758799),
  (333173695821843, 1138698165244946, 1965900380536823, 6718919243758799),
  (333173695821843, 569349082622473, 4264974456895489, 7288268326381272),
  (620840293704853, 3644134163190636, 2580359483840625, 15145885735385017),
  (620840293704853, 1822067081595318, 5781559261386103, 16967952816980335),
  (620840293704853, 911033540797659, 11563118522772206, 16967952816980335),
  (330647046612047, 911033540797659, 2913818590976015, 8028459638091338),
  (2913818590976015, 4014229819045669, 9402749866152139, 12953722997934666),
  (1813407362906361, 4014229819045669, 2925888367184806, 6476861498967333),
  (1112481004278445, 1231315839960832, 4739295730091167, 5245545659006501),
  (496823084298029, 615657919980416, 4233045801175833, 5245545659006501),
  (188994124307821, 307828959990208, 3409540067652986, 5553374618996709),
  (35079644312717, 153914479995104, 1300785160621980, 5707289098991813),
  (35079644312717, 76957239997552, 2601570321243960, 5707289098991813),
  (35079644312717, 38478619998776, 5238220286800637, 5745767718990589),
  (15840334313329, 19239309999388, 4746513188924014, 5765007028989977),
  (6220679313635, 9619654999694, 3734240028171686, 5774626683989671),
  (1410851813788, 4809827499847, 1695264224167489, 5779436511489518),
  (1695264224167489, 2889718255744759, 3393350151962554, 5784246338989365),
  (751632078762981, 4336982297367062, 1002453964935743, 5784246338989365),
  (751632078762981, 2168491148683531, 2004907929871486, 5784246338989365),
  (2756540008634467, 3976368743836448, 4009815859742972, 5784246338989365),
  (768355636716243, 1988184371918224, 2235385380496579, 5784246338989365),
  (768355636716243, 994092185959112, 5239126397709401, 6778338524948477),
  (271309543736687, 497046092979556, 3699914270470325, 6778338524948477),
  (22786497246909, 248523046489778, 621490015992173, 6778338524948477),
  (22786497246909, 124261523244889, 1265766529231255, 6902600048193366),
  (1265766529231255, 3451300024096683, 2577106052956328, 7026861571438255),
  (1311339523725073, 1787780773670786, 3842872582187583, 5239080797767469),
  (417449136889680, 893890386835393, 2446664366607697, 5239080797767469),
  (2864113503497377, 3066485592301431, 7757442236712771, 8305566390068900),
  (3604659041678321, 4152783195034450, 53126967998189817, 61205450322783731),
  (1528267444161096, 2076391597517225, 45048485673595903, 61205450322783731),
  (980143290804967, 2076391597517225, 13955688866801554, 29564529362633253),
  (1960286581609934, 2076391597517225, 12975545575996587, 13744068882558014),
  (1844181565702643, 2076391597517225, 6103511134717580, 6872034441279007),
  (3473479681022107, 4474213019398116, 8808467509178260, 11346247460677123),
  (1236373171323049, 2237106509699058, 6270687557679397, 11346247460677123),
  (117819916473520, 1118553254849529, 1312947571155191, 12464800715526652),
  (235639832947040, 1118553254849529, 1312947571155191, 6232400357763326),
  (1312947571155191, 3116200178881663, 7036017521670035, 16699554149257844),
  (2625895142310382, 3116200178881663, 7036017521670035, 8349777074628922),
  (2861128984355574, 4174888537314461, 150914297292228949, 220210404119233635),
  (1547369431396687, 4174888537314461, 40035410516913788, 108017757790959587),
  (3094738862793374, 4174888537314461, 38488041085517101, 51921434626822563),
  (2014589188272287, 4174888537314461, 11520029177969676, 23873273044754051),
  (4029178376544574, 4174888537314461, 9505439989697389, 9849192253719795),
  (2639109754950148, 2837151858202667, 6522577970724835, 7012040395517128),
  (3016557772966271, 3506020197758564, 228682900624167954, 265788666690094967),
  (1263547674086989, 1753010098879282, 191577134558240941, 265788666690094967),
  (387042624647348, 876505049439641, 117752645051034263, 266665171739534608),
  (774085249294696, 876505049439641, 117752645051034263, 133332585869767304),
  (671665449149751, 876505049439641, 51086352116150611, 66666292934883652),
  (466825848859861, 876505049439641, 17753205648708785, 33333146467441826),
  (57146648280081, 876505049439641, 1086632414987872, 16666573233720913),
  (114293296560162, 876505049439641, 1029485766707791, 7895034092140636),
  (1029485766707791, 3947517046070318, 3317043893243697, 12719056187650595),
  (1029485766707791, 1973758523035159, 7663573553195185, 14692814710685754),
  (85213010380423, 1973758523035159, 317166197852308, 7346407355342877),
  (231953187471885, 2686324416153859, 402379208232731, 4660082939189018),
  (402379208232731, 2330041469594509, 1671043999641963, 9676448824937386),
  (804758416465462, 2330041469594509, 1671043999641963, 4838224412468693),
  (2475802416107425, 3584132941031601, 5817890415391351, 8422357353500294),
  (1606711738641204, 4211178676750147, 19041301016236493, 49907098385283218),
  (3213423477282408, 4211178676750147, 19041301016236493, 24953549192641609),
  (2215668277814669, 4211178676750147, 5456692281008354, 10371185257945731),
  (161020712595893, 3080003290597792, 381178591475084, 7291181967347939),
  (161020712595893, 1540001645298896, 762357182950168, 7291181967347939),
  (161020712595893, 770000822649448, 1524714365900336, 7291181967347939),
  (161020712595893, 385000411324724, 3210449444396565, 7676182378672663),
  (161020712595893, 192500205662362, 6420898888793130, 7676182378672663),
  (64770609764712, 96250102831181, 5230386008678309, 7772432481503844),
  (1344169767926387, 3886216240751922, 12130819028035726, 35072196269598479),
  (1344169767926387, 1943108120375961, 25605807823997839, 37015304389974440),
  (745231415476813, 1943108120375961, 7098155629010619, 18507652194987220),
  (1490462830953626, 1943108120375961, 7098155629010619, 9253826097493610),
  (1037817541531291, 1943108120375961, 2471242580263814, 4626913048746805),
  (224049537233722, 3285010584561383, 315572111780823, 4626913048746805),
  (539621649014545, 3955961816654094, 631144223561646, 4626913048746805),
  (539621649014545, 1977980908327047, 1801910096137837, 6604893957073852),
  (1801910096137837, 3302446978536926, 13692613970993949, 25095109758085529),
  (150686606869374, 1651223489268463, 2440804790771743, 26746333247353992),
  (301373213738748, 1651223489268463, 2440804790771743, 13373166623676996),
  (602746427477496, 1651223489268463, 2440804790771743, 6686583311838498),
  (2440804790771743, 3343291655919249, 64666417415020310, 88576806543168937),
  (1538317925624237, 3343291655919249, 19608855180623723, 42616757443624844),
  (3076635851248474, 3343291655919249, 19608855180623723, 21308378721812422),
  (2809980046577699, 3343291655919249, 8954665819717512, 10654189360906211),
  (2489236920646332, 3655448852493481, 4765905357882481, 6998740508412730),
  (1266535103676116, 3499370254206365, 3856095196151415, 10654189360906211),
  (2589560092475299, 3577409553349923, 5122630299827531, 7076779807556288),
  (1584240396049387, 3538389903778144, 58634364889378607, 130959446089363107),
  (1584240396049387, 1769194951889072, 118852970174806601, 132728641041252179),
  (699642920104851, 884597475944536, 105676942228465874, 133613238517196715),
  (257344182132583, 442298737972268, 77997990121867616, 134055537255168983),
  (36194813146449, 221149368986134, 21976637801712698, 134276686624155117),
  (36194813146449, 110574684493067, 43989470416571845, 134387261308648184),
  (72389626292898, 110574684493067, 43989470416571845, 67193630654324092),
  (34204568092729, 110574684493067, 10392655089409799, 33596815327162046),
  (68409136185458, 110574684493067, 10392655089409799, 16798407663581023),
  (26243587877849, 110574684493067, 1980329463680363, 8343916489543978),
  (1980329463680363, 4171958244771989, 5993475566796787, 12626449418809034),
  (3960658927360726, 4171958244771989, 5993475566796787, 6313224709404517),
  (962183407119797, 1070633232316264, 4711543017069260, 5242591477088253),
  (426866790961665, 535316616158132, 4180494557050267, 5242591477088253),
  (159208482882599, 267658308079066, 3277606119894880, 5510249785167319),
  (25379328843066, 133829154039533, 1070341783465507, 5644078939206852),
  (1070341783465507, 2822039469603426, 86748443118392199, 228719026191917039),
  (1070341783465507, 1411019734801713, 174567228020249905, 230130045926718752),
  (729663832129301, 1411019734801713, 59502205056890529, 115065022963359376),
  (48307929456889, 1411019734801713, 1969693575210841, 57532511481679688),
  (96615858913778, 1411019734801713, 1969693575210841, 28766255740839844),
  (193231717827556, 1411019734801713, 1969693575210841, 14383127870419922),
  (386463435655112, 1411019734801713, 1969693575210841, 7191563935209961),
  (2356157010865953, 4301291835005837, 3939387150421682, 7191563935209961),
  (138094089453667, 1445136050102062, 549116276179736, 5746427885107899),
  (138094089453667, 722568025051031, 1236326641813139, 6468995910158930),
  (1236326641813139, 3234497955079465, 2748841462533612, 7191563935209961),
  (1512514820720473, 1978532990065248, 3985168104346751, 5213030945144713),
  (523248325687849, 989266495032624, 3280553589236638, 6202297440177337),
  (28615078171537, 494633247516312, 358809738295939, 6202297440177337),
  (28615078171537, 247316623758156, 717619476591878, 6202297440177337),
  (28615078171537, 123658311879078, 1463854031355293, 6325955752056415),
  (28615078171537, 61829155939539, 2927708062710586, 6325955752056415),
  (2956323140882123, 3193892453997977, 5855416125421172, 6325955752056415),
  (1333061335509830, 1566031649029219, 4051815163276099, 4759924103027196),
  (1671853111762501, 2379962051513598, 12803062804327948, 18225766009624405),
  (481872086005702, 1189981025756799, 7862231685037193, 19415747035381204),
  (963744172011404, 1189981025756799, 7862231685037193, 9707873517690602),
  (737507318266009, 1189981025756799, 3008294926191892, 4853936758845301),
  (723843352156851, 3021958892301050, 1162653093538483, 4853936758845301),
  (723843352156851, 1510979446150525, 2325306187076966, 4853936758845301),
  (3049149539233817, 3182458102497913, 4650612374153932, 4853936758845301),
  (3681564482716142, 4018197430671607, 89123271091933829, 97272477664292262),
  (3344931534760677, 4018197430671607, 40487032259787698, 48636238832146131),
  (2671665638849747, 4018197430671607, 14833080024289759, 22309020700737262),
  (1325133847027887, 4018197430671607, 3678569673921128, 11154510350368631),
  (2353435826893241, 3568156459848512, 5003703520949015, 7586353890520119),
  (569357596968985, 1784078229924256, 2990410748346896, 9370432120444375),
  (569357596968985, 892039114962128, 5980821496693792, 9370432120444375),
  (123338039487921, 446019557481064, 2591210872943209, 9370432120444375),
  (123338039487921, 223009778740532, 5305759785374339, 9593441899184907),
  (11833150117655, 111504889370266, 1018077671563771, 9593441899184907),
  (11833150117655, 55752444685133, 2036155343127542, 9593441899184907)
]

theorem cfTable_length : cfTable.length = 967 := rfl

theorem cfTable_ok :
    checkRowsGen (fun e => checkRowGen (thetaLo e) (thetaHi e) cfInvTol (checkMidpointPair e)) 57 cfTable = true := by
  decide +kernel

/-- Master Payne-Hanek certificate theorem over all `e ∈ [57, 1023]` and `M ∈ [2^52, 2^53)`. -/
theorem paynehanek_cf_sound (e M : Nat) (K : Int)
    (heL : 57 ≤ e) (heU : e ≤ 1023)
    (hML : cfMMin ≤ M) (hMU : M < cfMMax)
    (hLo : (M : Int) * (thetaLo e : Int) * (cfInvTol : Int) - K * ((cfScale * cfInvTol : Nat) : Int) ≤ (cfScale : Int))
    (hHi : K * ((cfScale * cfInvTol : Nat) : Int) - (M : Int) * (thetaHi e : Int) * (cfInvTol : Int) ≤ (cfScale : Int)) :
    checkMidpointPair e M = true := by
  have hi : e - 57 < cfTable.length := by rw [cfTable_length]; omega
  obtain ⟨p1, q1, p2, q2, hrow⟩ := checkRowsGen_sound _ 57 cfTable cfTable_ok (e - 57) hi
  rw [show 57 + (e - 57) = e by omega] at hrow
  exact checkRowGen_sound (thetaLo e) (thetaHi e) cfInvTol (checkMidpointPair e) p1 q1 p2 q2 M K hrow hML hMU hLo hHi

/-- 1022 continued-fraction convergent pairs `(p1, q1, p2, q2)` for `γ_e = 2^(e-52)/(2π)`, `e = 2 .. 1023`. -/
def near2piTable : List (Nat × Nat × Nat × Nat) := [
(0, 1, 1, 7074237752028440),
  (1, 3537118876014220, 7, 24759832132099541),
  (1, 1768559438007110, 14, 24759832132099541),
  (1, 884279719003555, 29, 25644111851103096),
  (2, 884279719003555, 29, 12822055925551548),
  (4, 884279719003555, 29, 6411027962775774),
  (29, 3205513981387887, 22947, 2536445838996822172),
  (58, 3205513981387887, 22947, 1268222919498411086),
  (116, 3205513981387887, 22947, 634111459749205543),
  (232, 3205513981387887, 22831, 315452972883908828),
  (464, 3205513981387887, 22831, 157726486441954414),
  (928, 3205513981387887, 22831, 78863243220977207),
  (1856, 3205513981387887, 21903, 37828864619794660),
  (3712, 3205513981387887, 21903, 18914432309897330),
  (7424, 3205513981387887, 21903, 9457216154948665),
  (14479, 3125851086780389, 29327, 6331365068168276),
  (29327, 3165682534084138, 87612, 9457216154948665),
  (29327, 1582841267042069, 204551, 11040057421990734),
  (58654, 1582841267042069, 204551, 5520028710995367),
  (263205, 3551434989018718, 409102, 5520028710995367),
  (263205, 1775717494509359, 818204, 5520028710995367),
  (1081409, 3647873102752363, 9206271, 31055140430261908),
  (2162818, 3647873102752363, 9206271, 15527570215130954),
  (4325636, 3647873102752363, 9206271, 7763785107565477),
  (4880635, 2057956002406557, 13531907, 5705829105158920),
  (13531907, 2852914552579460, 36825084, 7763785107565477),
  (13531907, 1426457276289730, 73650168, 7763785107565477),
  (13531907, 713228638144865, 147300336, 7763785107565477),
  (160832243, 4238506872855171, 294600672, 7763785107565477),
  (133768429, 1762639117355153, 455432915, 6001145990210324),
  (455432915, 3000572995105162, 1633835603, 10764358102670639),
  (455432915, 1500286497552581, 3723104121, 12264644600223220),
  (910865830, 1500286497552581, 3723104121, 6132322300111610),
  (3723104121, 3066161150055805, 20437252265, 16831092247831606),
  (7446208242, 3066161150055805, 20437252265, 8415546123915803),
  (12991044023, 2674692486929999, 27883460507, 5740853636985804),
  (27883460507, 2870426818492902, 165399390581, 17026826579394509),
  (27883460507, 1435213409246451, 330798781162, 17026826579394509),
  (55766921014, 1435213409246451, 302915320655, 7795806585074029),
  (247148399641, 3180296587913789, 358682241669, 4615509997160240),
  (358682241669, 2307754998580120, 15917633191049, 102413761526858949),
  (358682241669, 1153877499290060, 32193948623767, 103567639026149009),
  (358682241669, 576938749645030, 64746579489203, 104144577775794039),
  (358682241669, 288469374822515, 129851841220075, 104433047150616554),
  (717364483338, 288469374822515, 129851841220075, 52216523575308277),
  (1434728966676, 288469374822515, 129134476736737, 25964027100242881),
  (2869457933352, 288469374822515, 127699747770061, 12837778862710183),
  (5738915866704, 288469374822515, 124830289836709, 6274654743943834),
  (124830289836709, 3137327371971917, 261138411406826, 6563124118766349),
  (136308121570117, 1712898373397216, 385968701243535, 4850225745369133),
  (136308121570117, 856449186698608, 908245524057187, 5706674932067741),
  (136308121570117, 428224593349304, 1816491048114374, 5706674932067741),
  (136308121570117, 214112296674652, 3769290217798865, 5920787228742393),
  (29251973232791, 107056148337326, 1647045180088128, 6027843377079719),
  (29251973232791, 53528074168663, 3294090360176256, 6027843377079719),
  (282656607784856, 3040685725624191, 1125650558842505, 12109214828328101),
  (565313215569712, 3040685725624191, 842993951057649, 4534264551351955),
  (1408307166627361, 3787475138488073, 5910909401997381, 15896689966816174),
  (2816614333254722, 3787475138488073, 5910909401997381, 7948344983408087),
  (1013860146282652, 2080434922460007, 2859613674304023, 5867910060948080),
  (2859613674304023, 2933955030474040, 13466174989781396, 13816255044356167),
  (1392636159067003, 1466977515237020, 13116094935206625, 13816255044356167),
  (659147401448493, 733488757618510, 13075082227505576, 14549743801974677),
  (292403022639238, 366744378809255, 11892823675675713, 14916488180783932),
  (218061666469221, 366744378809255, 4434579585283747, 7458244090391966),
  (705457540087764, 3729122045195983, 5007581734743535, 26470598695181136),
  (1410915080175528, 3729122045195983, 5007581734743535, 13235299347590568),
  (2821830160351056, 3729122045195983, 5007581734743535, 6617649673795284),
  (1698756897845893, 3308824836897642, 156501415979482392, 304832182202881405),
  (44344479397072, 1654412418448821, 8170649756083379, 304832182202881405),
  (88688958794144, 1654412418448821, 8126305276686307, 151588884892216292),
  (177377917588288, 1654412418448821, 8126305276686307, 75794442446108146),
  (354755835176576, 1654412418448821, 8126305276686307, 37897221223054073),
  (709511670353152, 1654412418448821, 7771549441509731, 18121404402302626),
  (1419023340706304, 1654412418448821, 7771549441509731, 9060702201151313),
  (2649381209452181, 3703144891351246, 3833015472415968, 5357557309800067),
  (797808763776558, 1851572445675623, 3106282398808427, 7209129755475690),
  (3106282398808427, 3604564877737845, 110315501485848061, 128011343166500198),
  (2607999919879009, 3604564877737845, 46309829902597962, 64005671583250099),
  (1611434962020173, 3604564877737845, 13501276629962826, 30200553352756127),
  (3222869924040346, 3604564877737845, 11889841667942653, 13297994237509141),
  (2841174970342847, 3604564877737845, 3820257064016659, 4846714679885648),
  (1396899724073835, 2423357339942824, 4871584511095519, 8451279557623493),
  (185221054102423, 1211678669971412, 1291889464567545, 8451279557623493),
  (185221054102423, 605839334985706, 2583778929135090, 8451279557623493),
  (185221054102423, 302919667492853, 5352778912372603, 8754199225116346),
  (975679299814430, 4377099612558173, 21532467036629453, 96599111143772659),
  (1951358599628860, 4377099612558173, 20556787736815023, 46111005765607243),
  (3902717199257720, 4377099612558173, 18605429137186163, 20866953076524535),
  (3428334785957267, 4377099612558173, 6457785205945262, 8244926731983181),
  (1095536860275491, 1933913559712504, 3575106819631852, 6311013172270677),
  (128580080419239, 966956779856252, 839200466993027, 6311013172270677),
  (128580080419239, 483478389928126, 1678400933986054, 6311013172270677),
  (128580080419239, 241739194964063, 3356801867972108, 6311013172270677),
  (209005764773977, 3276376183617370, 402590563673539, 6311013172270677),
  (209005764773977, 1638188091808685, 805181127347078, 6311013172270677),
  (1014186892121055, 3974600632039681, 8709670499541541, 34133217596548444),
  (2028373784242110, 3974600632039681, 8709670499541541, 17066608798274222),
  (82146936444539, 3974600632039681, 176366100404430, 8533304399137111),
  (94219163959891, 2279351883548715, 258513036848969, 6253952515588396),
  (258513036848969, 3126976257794198, 705464401617720, 8533304399137111),
  (258513036848969, 1563488128897099, 1669441840084409, 10096792528034210),
  (517026073697938, 1563488128897099, 1669441840084409, 5048396264017105),
  (2186467913782347, 3305942196457102, 5525351593951165, 8354338460474207),
  (533496815553796, 1652971098228551, 3229861542981919, 10007309558702758),
  (1066993631107592, 1652971098228551, 3229861542981919, 5003654779351379),
  (968542235299546, 3328312938789965, 1456068306612459, 5003654779351379),
  (2424610541912005, 4165983859070672, 17459799864696948, 29999557933775411),
  (341618612376669, 2082991929535336, 4920041795618485, 29999557933775411),
  (341618612376669, 1041495964767668, 9840083591236970, 29999557933775411),
  (341618612376669, 520747982383834, 19680167182473940, 29999557933775411),
  (81244621184752, 260373991191917, 9360776431172469, 29999557933775411),
  (162489242369504, 260373991191917, 9279531809987717, 14869591971291747),
  (64604493547091, 260373991191917, 1812433577568298, 7304608990049915),
  (1877038071115389, 3782491490620916, 22395247866290486, 45129523896259075),
  (1877038071115389, 1891245745310458, 46667533803696361, 47020769641569533),
  (931415198460160, 945622872655229, 47245713164283349, 47966392514224762),
  (917207524265091, 945622872655229, 23262516907170968, 23983196257112381),
  (888792175874953, 945622872655229, 10826522690677301, 11518786692228576),
  (831961479094677, 945622872655229, 5067129344563013, 5759393346114288),
  (2187432671505869, 2879696673057144, 11655463443063470, 15344106237940949),
  (747584334977297, 1439848336528572, 8714404983163288, 16783954574469521),
  (27660166713011, 719924168264286, 644855391857055, 16783954574469521),
  (27660166713011, 359962084132143, 1317370950427121, 17143916658601664),
  (55320333426022, 359962084132143, 1317370950427121, 8571958329300832),
  (1317370950427121, 4285979164650416, 6697495418987649, 21789857907384223),
  (1317370950427121, 2142989582325208, 13394990837975298, 21789857907384223),
  (245876159264517, 1071494791162604, 5245999927830890, 22861352698546827),
  (245876159264517, 535747395581302, 10737876014926297, 23397100094128129),
  (245876159264517, 267873697790651, 21721628189117111, 23664973791918780),
  (223878620738383, 267873697790651, 9889141293157721, 11832486895959390),
  (179883543686115, 267873697790651, 3972897845178026, 5916243447979695),
  (1060722815978968, 3092058572885173, 2029552242376357, 5916243447979695),
  (968829426397389, 1412092437547261, 3090275058355325, 4504151010432434),
  (838199553139108, 2252075505216217, 2201965521525733, 5916243447979695),
  (3040165074664841, 4084159476597956, 4403931043051466, 5916243447979695),
  (998085336365863, 2042079738298978, 2891618638123237, 5916243447979695),
  (998085336365863, 1021039869149489, 5783237276246474, 5916243447979695),
  (3312680954047745, 3468641658564592, 8962912058560998, 9384885106544287),
  (1578360124765449, 1734320829282296, 10119299135343158, 11119205935826583),
  (711199710124301, 867160414641148, 9830592044984034, 11986366350467731),
  (277619502803727, 433580207320574, 7674817739500337, 11986366350467731),
  (60829399143440, 216790103660287, 3363269128532943, 11986366350467731),
  (121658798286880, 216790103660287, 3302439729389503, 5884788123403722),
  (360045667687642, 2942394061701861, 746618828288757, 6101578227064009),
  (386573160601115, 1579592082681074, 1106664495976399, 4521986144382935),
  (386573160601115, 789796041340537, 2599902152553913, 5311782185723472),
  (2599902152553913, 2655891092861736, 5972950626310056, 6101578227064009),
  (1271956606123045, 1327945546430868, 7116279631679148, 7429523773494877),
  (607983832907611, 663972773215434, 6803035489863419, 7429523773494877),
  (275997446299894, 331986386607717, 6176547206231961, 7429523773494877),
  (2571789572480558, 3880755080051297, 56359362088580205, 85044625374520817),
  (1262824064909819, 3880755080051297, 13205637368864887, 40581935147234760),
  (2525648129819638, 3880755080051297, 13205637368864887, 20290967573617380),
  (1170541179587979, 3880755080051297, 3060153582056197, 10145483786808690),
  (2341082359175958, 3880755080051297, 3060153582056197, 5072741893404345),
  (924487454504334, 4476748486727821, 1047565270708049, 5072741893404345),
  (123077816203715, 297996703338262, 1972052725212383, 4774745190066083),
  (123077816203715, 148998351669131, 4067183266628481, 4923743541735214),
  (1605311495760874, 2461871770867607, 20966206725629661, 32153331372948022),
  (748751220654141, 2461871770867607, 4889541039155650, 16076665686474011),
  (1497502441308282, 2461871770867607, 4140789818501509, 6807396957803202),
  (737091339599908, 3403698478901601, 2007315790948773, 9269268728670809),
  (1270224451348865, 2932785124884604, 2744407130548681, 6336483603786205),
  (1270224451348865, 1466392562442302, 5488814261097362, 6336483603786205),
  (537028170127714, 733196281221151, 4641144918408519, 6336483603786205),
  (1643333146032555, 3534839942503678, 2945806233030833, 6336483603786205),
  (1643333146032555, 1767419971251839, 7534945612094221, 8103903575038044),
  (3482993824575199, 4051951787519022, 11968227794538868, 13923275333808905),
  (1457017930815688, 2025975893759511, 10013180255268831, 13923275333808905),
  (888059967871865, 2025975893759511, 2607512604428446, 5948649720024697),
  (3495572572300311, 3987312806892104, 12206170353457514, 13923275333808905),
  (1501916168854259, 1993656403446052, 11990981541960382, 15916931737254957),
  (505087967131233, 996828201723026, 8065031346665807, 15916931737254957),
  (6673866269720, 498414100861513, 219804822346377, 16415345838116470),
  (13347732539440, 498414100861513, 219804822346377, 8207672919058235),
  (233152554885817, 4353043509959874, 439609644692754, 8207672919058235),
  (233152554885817, 2176521754979937, 879219289385508, 8207672919058235),
  (646066734499691, 3015575582039149, 1112371844271325, 5192097337019086),
  (1112371844271325, 2596048668509543, 15752967444526607, 36764208272663208),
  (2224743688542650, 2596048668509543, 15752967444526607, 18382104136331604),
  (1853438708575757, 2596048668509543, 6561915376360805, 9191052068165802),
  (1110828748641971, 2596048668509543, 1966389342277904, 4595526034082901),
  (3077218090919875, 3595787351296222, 3932778684555808, 4595526034082901),
  (1279324415271764, 1797893675648111, 3270031335028715, 4595526034082901),
  (1352645895434973, 3196709854865506, 1944536635974529, 4595526034082901),
  (1352645895434973, 1598354927432753, 3889073271949058, 4595526034082901),
  (2144778686626204, 3096940480757827, 5327399196441419, 7692466514840728),
  (1481165939021055, 3846233257420364, 5636114709557746, 14635640253018919),
  (1481165939021055, 1923116628710182, 11272229419115492, 14635640253018919),
  (519607624665964, 961558314355091, 7908818585212065, 14635640253018919),
  (77656934976837, 961558314355091, 552169991214187, 6837040969331914),
  (552169991214187, 3418520484665957, 1811823843596235, 11217119768352962),
  (1104339982428374, 3418520484665957, 1811823843596235, 5608559884176481),
  (707483861167861, 1095019699755262, 2916163826024609, 4513540184421219),
  (159974011290230, 547509849877631, 1318787467627999, 4513540184421219),
  (1478761478918229, 2530525017149425, 10031382329847143, 17166165270168344),
  (426997940687033, 2530525017149425, 1448299694762971, 8583082635084172),
  (1448299694762971, 4291541317542086, 157270362915774934, 466016987311694713),
  (1448299694762971, 2145770658771043, 315989025526312839, 468162757970465756),
  (750828730754899, 2145770658771043, 81907646541079961, 234081378985232878),
  (1501657461509798, 2145770658771043, 81907646541079961, 117040689492616439),
  (857544264248553, 2145770658771043, 22958529662647465, 57447459416922698),
  (1715088528497106, 2145770658771043, 22958529662647465, 28723729708461349),
  (1284406398223169, 2145770658771043, 7954461609305206, 13288979524845153),
  (423042137675295, 2145770658771043, 1098450778044982, 5571604433037055),
  (1521492915720277, 3858687545904049, 15890337797572457, 40299792346173496),
  (3042985831440554, 3858687545904049, 15890337797572457, 20149896173086748),
  (2227284116977059, 3858687545904049, 5815389711029083, 10074948086543374),
  (595880688050069, 3858687545904049, 777915667757396, 5037474043271687),
  (1373796355807465, 4448080794587868, 1555831335514792, 5037474043271687),
  (1373796355807465, 2224040397293934, 3111662671029584, 5037474043271687),
  (261776157160498, 1112020198646967, 1185851298787481, 5037474043271687),
  (1447627455947979, 3074747120959327, 3819330053522941, 8112221164231014),
  (3819330053522941, 4056110582115507, 10533915018941840, 11186968285190341),
  (3149156113881482, 3565428851537417, 6731705638811857, 7621539433652924),
  (2920935921985395, 3810769716826462, 8574755220196337, 11186968285190341),
  (1015551063572164, 1905384858413231, 5962542155202333, 11186968285190341),
  (125717268731097, 1905384858413231, 306199378241614, 4640791713388555),
  (431916646972711, 3273088285900893, 11410314930801003, 86467998860910880),
  (863833293945422, 3273088285900893, 11410314930801003, 43233999430455440),
  (1727666587890844, 3273088285900893, 11410314930801003, 21616999715227720),
  (182244889880795, 3273088285900893, 601815073187143, 10808499857613860),
  (364489779761590, 3273088285900893, 601815073187143, 5404249928806930),
  (601815073187143, 2702124964403465, 29616103072506044, 132975086577267213),
  (1203630146374286, 2702124964403465, 29014287999318901, 65136480806431874),
  (2407260292748572, 2702124964403465, 29014287999318901, 32568240403215937),
  (2112395621093679, 2702124964403465, 11673969987164093, 14933057719406236),
  (1522666277783893, 2702124964403465, 4207441127460975, 7466528859703118),
  (474176697609416, 3733264429851559, 2714091079211401, 21368447113661260),
  (948353395218832, 3733264429851559, 2714091079211401, 10684223556830630),
  (1896706790437664, 3733264429851559, 2714091079211401, 5342111778415315),
  (12960614491859, 804423674281878, 73109765515628, 4537688104133437),
  (12960614491859, 402211837140939, 159180145523115, 4939899941274376),
  (159180145523115, 2469949970637188, 503461665553063, 7812061749052503),
  (159180145523115, 1234974985318594, 1006923331106126, 7812061749052503),
  (159180145523115, 617487492659297, 2173026807735367, 8429549241711800),
  (2173026807735367, 4214774620855900, 4664413906516964, 9047036734371097),
  (65639497307417, 2107387310427950, 347430575970248, 11154424044799047),
  (65639497307417, 1053693655213975, 694861151940496, 11154424044799047),
  (131278994614834, 1053693655213975, 629221654633079, 5050365194792536),
  (629221654633079, 2525182597396268, 1521001298495826, 6104058850006511),
  (629221654633079, 1262591298698134, 3042002596991652, 6104058850006511),
  (629221654633079, 631295649349067, 6713226848616383, 6735354499355578),
  (3345549598938594, 3367677249677789, 7318246857794279, 7366650148704645),
  (1973210809342257, 1999486449513428, 5296632757541656, 5367163699191217),
  (973467584585543, 999743224756714, 5226101815892095, 5367163699191217),
  (473595972207186, 499871612378357, 5558635904800159, 5867035311569574),
  (2625118249015372, 2933517655784787, 5697556830066759, 6366906923947931),
  (1355743946969815, 1716694634081572, 3672462789215772, 4650212289866359),
  (497396629929029, 858347317040786, 3192109918494214, 5508559606907145),
  (68222971408636, 429173658520393, 943883201489919, 5937733265427538),
  (943883201489919, 2968866632713769, 3911978748776948, 12304640189375469),
  (1887766402979838, 2968866632713769, 2968095547287029, 4667886778330850),
  (634152158121604, 2333943389165425, 2074970489489115, 7636753411044619),
  (1440818331367511, 2651405010939597, 2709122647610719, 4985348400105022),
  (216448447558208, 2492674200052511, 663128546911841, 7636753411044619),
  (446680099353633, 2572039605496054, 879576994470049, 5064713805548565),
  (446680099353633, 1286019802748027, 2205834088293731, 6350733608296592),
  (2205834088293731, 3175366804148296, 9716696551882190, 13987487019341211),
  (618150686219583, 1587683402074148, 5445906084423169, 13987487019341211),
  (618150686219583, 793841701037074, 10891812168846338, 13987487019341211),
  (221229835701046, 396920850518537, 8017367154052511, 14384407869859748),
  (45538820883555, 396920850518537, 825163219122637, 7192203934929874),
  (825163219122637, 3596101967464937, 3391730518257658, 14781328720378285),
  (1650326438245274, 3596101967464937, 2566567299135021, 5592613376456674),
  (2566567299135021, 2796306688228337, 8433787474760590, 9188715343921611),
  (2671015847778932, 3196204327846637, 5007843757820637, 5992511016074974),
  (2011588249783150, 2996255508037487, 18238533365976427, 27166248392146533),
  (1026920991528813, 2996255508037487, 4141948674138754, 12084996442054523),
  (2053841983057626, 2996255508037487, 3115027682609941, 4544370467008518),
  (842842449105682, 2272185233504259, 2797113356289129, 7540625975046005),
  (1954270907183447, 2634220370770873, 3639955805394811, 4906405604275132),
  (1186753003257245, 2453202802137566, 8394839463139491, 17353437183596269),
  (1186753003257245, 1226601401068783, 17976431929536227, 18580038584665052),
  (1146904605445707, 1226601401068783, 8686412637203701, 9290019292332526),
  (1067207809822631, 1226601401068783, 4041402991037438, 4645009646166263),
  (2172805277242546, 2935805523617523, 3437796335908613, 4645009646166263),
  (1820194028259266, 3790407584891893, 2230583025650963, 4645009646166263),
  (4050777053910229, 4217708615529078, 4461166051301926, 4645009646166263),
  (1941922746145690, 2108854307764539, 4277322456437589, 4645009646166263),
  (2842313225617878, 3376931976965401, 26648141071651939, 31660465461889471),
  (2307694474270355, 3376931976965401, 9664061103572026, 14141766742462035),
  (1238456971575309, 3376931976965401, 1973949246553354, 5382417382748317),
  (3212406218128663, 4379674679856859, 45709179328779327, 62318188220887484),
  (2045137756400467, 4379674679856859, 14550085218335585, 31159094110443742),
  (4090275512800934, 4379674679856859, 14550085218335585, 15579547055221871),
  (3800876345745009, 4379674679856859, 4859873517852145, 5599936187682506),
  (2059905424010892, 2799968093841253, 9401794283665835, 12779578961380618),
  (1319842754180531, 2799968093841253, 3012004802975526, 6389789480690309),
  (1692162048794995, 1794910693424528, 4331847557156057, 4594878787265781),
  (794706702082731, 897455346712264, 4068816327046333, 4594878787265781),
  (345979028726599, 448727673356132, 3888732895553484, 5043606460621913),
  (121615192048533, 224363836678066, 2855474522533588, 5267970297299979),
  (9433273709500, 112181918339033, 442978747767197, 5267970297299979),
  (452412021476697, 2690076107819506, 1338369517011091, 7958046405119485),
  (452412021476697, 1345038053909753, 2676739034022182, 7958046405119485),
  (2224327012545485, 3306504175604866, 3129151055498879, 4651542229514619),
  (571074924743052, 1653252087802433, 2177834806226191, 6304794317317052),
  (2177834806226191, 3152397158658526, 5497819461938486, 7958046405119485),
  (601636226896928, 1576198579329263, 3037592518757487, 7958046405119485),
  (2435956291860559, 3190923912895111, 3639228745654415, 4767122492224374),
  (1255667499542228, 2383561246112187, 11726328667163831, 22259413881792607),
  (127773752972269, 2383561246112187, 532734849781393, 9937926317840210),
  (255547505944538, 2383561246112187, 532734849781393, 4968963158920105),
  (788282355725931, 3676262202516146, 1853752055288717, 8645225361436251),
  (788282355725931, 1838131101258073, 4495786466303365, 10483356462694324),
  (1576564711451862, 1838131101258073, 4495786466303365, 5241678231347162),
  (1874947350629784, 2620839115673581, 8814787724164787, 12321487563952397),
  (1129055585585987, 2620839115673581, 2089516149395595, 4850324224139408),
  (2089516149395595, 2425162112069704, 8526659619358759, 9896325451882693),
  (876935093360743, 1212581056034852, 8033928880195568, 11108906507917545),
  (270644565343317, 606290528017426, 4958951252473591, 11108906507917545),
  (270644565343317, 303145264008713, 10188547070290499, 11412051771926258),
  (238143866677921, 303145264008713, 4482521184327370, 5706025885963129),
  (1716079476019370, 3004585574985921, 3259016482691611, 5706025885963129),
  (619790228236456, 4355305730474525, 812007079420093, 5706025885963129),
  (192216851183637, 675360077744302, 1431797307656549, 5030665808218827),
  (192216851183637, 337680038872151, 3055811466496735, 5368345847090978),
  (371638542951246, 2684172923545489, 2276584921202599, 16442717580145085),
  (743277085902492, 2684172923545489, 1904946378251353, 6879272328299798),
  (1904946378251353, 3439636164149899, 7201393306559043, 13003081415995186),
  (370256592352807, 3439636164149899, 699852598561450, 6501540707997593),
  (329596006208643, 1530952271923847, 1070109190914257, 4970588436073746),
  (1070109190914257, 2485294218036873, 4939628776074314, 11472129144071339),
  (3869519585160057, 4493417463017233, 6009737966988571, 6978711681054106),
  (2520382126461518, 3489355840527053, 10806768086687435, 14961484984598392),
  (1551408412395983, 3489355840527053, 3326025594388239, 7480742492299196),
  (3326025594388239, 3740371246149598, 69623328712556746, 78296780763519013),
  (1455839971313440, 1870185623074799, 60949876661594479, 78296780763519013),
  (1041494319552081, 1870185623074799, 21280739120058932, 38213297570222107),
  (212803016029363, 1870185623074799, 2067688826933197, 18171555973573654),
  (425606032058726, 1870185623074799, 2067688826933197, 9085777986786827),
  (1642082794874471, 3607796181856014, 2493294858991923, 5477981804930813),
  (1642082794874471, 1803898090928007, 4986589717983846, 5477981804930813),
  (2987732564928907, 3640939947929410, 37360255845254856, 45528321232154323),
  (1167262590964202, 1820469973964705, 29192190458355389, 45528321232154323),
  (514055207963699, 1820469973964705, 6171002238296378, 21853925629094809),
  (1028110415927398, 1820469973964705, 5656947030332679, 10016727827565052),
  (235750857890091, 1820469973964705, 648583116550153, 5008363913782526),
  (648583116550153, 2504181956891263, 3714417298530947, 14341379758421020),
  (1297166233100306, 2504181956891263, 3714417298530947, 7170689879210510),
  (129072358925692, 3585344939605255, 2800670046748881, 77796425688601618),
  (258144717851384, 3585344939605255, 2800670046748881, 38898212844300809),
  (516289435702768, 3585344939605255, 2542525328897497, 17656433952347777),
  (1032578871405536, 3585344939605255, 2026235893194729, 7035544506371261),
  (993657021789193, 1725099783383003, 3058814764600265, 5310444722988258),
  (403592403106136, 2655222361494129, 11159209144061055, 73416103543724486),
  (807184806212272, 2655222361494129, 11159209144061055, 36708051771862243),
  (1614369612424544, 2655222361494129, 10352024337848783, 17026414705184057),
  (573516863354959, 2655222361494129, 1552058553579275, 7185596171844964),
  (1552058553579275, 3592798085922482, 4251150833868468, 9840818533339093),
  (1552058553579275, 1796399042961241, 8502301667736936, 9840818533339093),
  (2928033368968735, 4022209745188926, 4235751433166044, 5818608788150167),
  (916928496374272, 2011104872594463, 2652894078181921, 5818608788150167),
  (3569822574556193, 3914856830372315, 8875610730920035, 9733465618522482),
  (3224788318740071, 3914856830372315, 4008877921658794, 4866732809261241),
  (2842871420582087, 4390794819816778, 5993894454638434, 9257527629078019),
  (647474010673698, 2195397409908389, 2730261280198849, 9257527629078019),
  (2082787269525151, 3531065109584815, 3377735290872547, 5726462519493204),
  (514504031125945, 2863231259746602, 4750541678473047, 26436915187557631),
  (514504031125945, 1431615629873301, 10015587388072039, 27868530817430932),
  (1029008062251890, 1431615629873301, 10015587388072039, 13934265408715466),
  (626400494630479, 1431615629873301, 3048454683714306, 6967132704357733),
  (3674855178344785, 4199374167115517, 6096909367428612, 6967132704357733),
  (1038174920462719, 1383879268621108, 4188511110036772, 5583253435736625),
  (346235286152165, 691939634310554, 2793768784336919, 5583253435736625),
  (265468996888, 345969817155277, 4549601934101, 5929223252891902),
  (4549601934101, 2964611626445951, 14179743796079, 9239804696493130),
  (9099203868202, 2964611626445951, 14179743796079, 4619902348246565),
  (23278947664281, 3792256987346258, 51638435256439, 8412159335592823),
  (23278947664281, 1896128493673129, 103276870512878, 8412159335592823),
  (79997922848597, 3258015420959847, 126555818177159, 5154143914632976),
  (126555818177159, 2577071957316488, 919330754760148, 18720447164858775),
  (126555818177159, 1288535978658244, 1838661509520296, 18720447164858775),
  (126555818177159, 644267989329122, 3677323019040592, 18720447164858775),
  (126555818177159, 322133994664561, 7481201856258343, 19042581159523336),
  (253111636354318, 322133994664561, 7481201856258343, 9521290579761668),
  (184089278044075, 322133994664561, 2720556566377509, 4760645289880834),
  (340233921437092, 2380322644940417, 2767915932920325, 19364715154187897),
  (680467842874184, 2380322644940417, 2427682011483233, 8492196254623740),
  (2427682011483233, 4246098127311870, 6216299708714834, 10872518899564157),
  (304632947827298, 2123049063655935, 1560080517865511, 10872518899564157),
  (1255447570038213, 4374734917954111, 1864713465692809, 6497783981610046),
  (1864713465692809, 3248891990805023, 13699175934233280, 23868086862784249),
  (480534940580595, 3248891990805023, 1524865032550858, 10309597435989613),
  (1044330091970263, 3530352722592295, 2005399973131453, 6779244713397318),
  (2005399973131453, 3389622356698659, 22142659915255056, 37426576289578885),
  (621177589564247, 3389622356698659, 3118782975683490, 17018476966440113),
  (1242355179128494, 3389622356698659, 2497605386119243, 6814427304870727),
  (1255250206990749, 1712402474086034, 3739960565247737, 5102024830784693),
  (399048969947732, 856201237043017, 2377896299710781, 5102024830784693),
  (2776945269658513, 2979113033913855, 4755792599421562, 5102024830784693),
  (3492168936730801, 4040568932349274, 11393898241520033, 13183162695483241),
  (1471884470556164, 2020284466174637, 11076518258112989, 15203447161657878),
  (923484474937691, 2020284466174637, 3474794677284050, 7601723580828939),
  (2551310202346359, 2790719557327151, 4398279152221741, 4811004023501788),
  (1992777140470847, 2405502011750894, 10283009409248955, 12412727604330727),
  (790026134595400, 1202751005875447, 8153291214167183, 12412727604330727),
  (377301263315353, 1202751005875447, 1758276780344143, 5604988299227640),
  (1758276780344143, 2802494149613820, 4271156087318992, 6807739305103087),
  (357029705537233, 1401247074806910, 1734572869534897, 6807739305103087),
  (357029705537233, 700623537403455, 3826175444607027, 7508362842506542),
  (71994023353756, 3754181421253271, 229417943732279, 11963167801163268),
  (143988046707512, 3754181421253271, 229417943732279, 5981583900581634),
  (229417943732279, 2990791950290817, 1664483755808698, 21698933122998173),
  (458835887464558, 2990791950290817, 1435065812076419, 9354070586353678),
  (917671774929116, 2990791950290817, 1435065812076419, 4677035293176839),
  (2352737587005535, 3833913621733828, 2870131624152838, 4677035293176839),
  (435780776138621, 1916956810866914, 1499008731267458, 6593992104043753),
  (435780776138621, 958478405433457, 3433798238673537, 7552470509477210),
  (3433798238673537, 3776235254738605, 7739158029624316, 8510948914910667),
  (1938002960864748, 2367356830086031, 5029364183473217, 6143592084824636),
  (1957568141060899, 3071796042412318, 11296489796947960, 17726337042147621),
  (421670119854740, 1535898021206159, 4866642551748299, 17726337042147621),
  (843340239709480, 1535898021206159, 4444972431893559, 8095219510470731),
  (321971447551793, 3279660744632286, 472753905764594, 4815558765838445),
  (321971447551793, 1639830372316143, 945507811529188, 4815558765838445),
  (1267479259080981, 3227694569077294, 3158494882139357, 8043253334915739),
  (1267479259080981, 1613847284538647, 6316989764278714, 8043253334915739),
  (1834807480009187, 3214703025188546, 2755918713632502, 4828550309727193),
  (227455967414914, 1607351512594273, 683287117537811, 4828550309727193),
  (910743084952725, 3217950911160733, 25956637528799197, 91713224911066984),
  (1821486169905450, 3217950911160733, 25956637528799197, 45856612455533492),
  (425021428650167, 3217950911160733, 3028331301032451, 22928306227766746),
  (850042857300334, 3217950911160733, 3028331301032451, 11464153113883373),
  (2178288443732117, 4123101101361320, 3878374158332785, 7341052012522053),
  (116737893051457, 2061550550680660, 532434197194974, 9402602563202713),
  (116737893051457, 1030775275340330, 1181606287441405, 10433377838543043),
  (116737893051457, 515387637670165, 2363212574882810, 10433377838543043),
  (233475786102914, 515387637670165, 2246474681831353, 4958995100436439),
  (2479950467934267, 2737191369053302, 31772404510939643, 35068100160022761),
  (1111354783407616, 1368595684526651, 29588063645264141, 36436695844549412),
  (854113882288581, 1368595684526651, 11369715722989435, 18218347922274706),
  (339632080050511, 1368595684526651, 2260541761852082, 9109173961137353),
  (1920909681801571, 3870289138305351, 2600173841902593, 5238884822832002),
  (2600173841902593, 2619442411416001, 9042167047408328, 9109173961137353),
  (3197127430645059, 3244865774860676, 5778032703034244, 5864308186276677),
  (1574694543214721, 1622432887430338, 5691757219791811, 5864308186276677),
  (763478099499552, 811216443715169, 6282684352806497, 6675524629991846),
  (2944922037810574, 3337762314995923, 6605583830905083, 7486741073707015),
  (1586172413738963, 2074489379355546, 4138254174364188, 5412251694351469),
  (548927724061190, 1037244689677773, 2864256654376907, 5412251694351469),
  (188436186423476, 3224748192014621, 1258442546519725, 21535992654424574),
  (376872372846952, 3224748192014621, 1258442546519725, 10767996327212287),
  (881570173672773, 3771624067598833, 1635314919366677, 6996372259613454),
  (1635314919366677, 3498186129806727, 8304400024812254, 17764368586825741),
  (3270629838733354, 3498186129806727, 6669085105445577, 7133091228509507),
  (1581002717360833, 1817452549351390, 4624076265020814, 5315638679158117),
  (672276442685138, 908726274675695, 3932513850883511, 5315638679158117),
  (1492607816651743, 3112182476916906, 4041996839260648, 8427821156075023),
  (1492607816651743, 1556091238458453, 9576601495173039, 9983912394533476),
  (1429124394845033, 1556091238458453, 4584645297906301, 4991956197266738),
  (2088667199272932, 2495978098633369, 22188829543960933, 26515872224792143),
  (1681356299912495, 2495978098633369, 8090215281608614, 12009947063079387),
  (866734501191621, 2495978098633369, 1651874499473110, 4756984482223009),
  (2518609000664731, 3626481290428189, 20934012003599337, 30142353515220332),
  (1410736710901273, 3626481290428189, 5862835245989171, 15071176757610166),
  (2821473421802546, 3626481290428189, 5862835245989171, 7535588378805083),
  (1086808279998178, 1954553544188447, 3103273833175081, 5581034834616636),
  (312756415866763, 2790517417308318, 844575847541435, 7535588378805083),
  (312756415866763, 1395258708654159, 2001908110949633, 8930847087459242),
  (2001908110949633, 4465423543729621, 4629329053632792, 10326105796113401),
  (2627420942683159, 2930341126191890, 6631237164582425, 7395764669921511),
  (1162250379587214, 1465170563095945, 7028960038830553, 8860935233017456),
  (2598492422321825, 4430467616508728, 8654807463043958, 14756573412622129),
  (383258614067461, 2215233808254364, 2936300127533248, 16971807220876493),
  (383258614067461, 1107616904127182, 6255858869133957, 18079424125003675),
  (383258614067461, 553808452063591, 12894976352335375, 18633232577067266),
  (212708776071331, 553808452063591, 3578360063801742, 9316616288533633),
  (3365651287730411, 4381403918235021, 3791068839873073, 4935212370298612),
  (1323462654723767, 2467606185149306, 6320286621397102, 11784222473682939),
  (89659562149114, 1233803092574653, 946010331260379, 13018025566257592),
  (179319124298228, 1233803092574653, 946010331260379, 6509012783128796),
  (946010331260379, 3254506391564398, 6034700236158730, 20760841441961041),
  (946010331260379, 1627253195782199, 12069400472317460, 20760841441961041),
  (264767466738559, 1627253195782199, 1556596017967660, 9566794123089421),
  (1291828551229101, 3969770463653611, 1821363484706219, 5597023659435810),
  (1821363484706219, 2798511829717905, 13511838010695516, 20760841441961041),
  (844215139694533, 2798511829717905, 2709309719867729, 8981164806121568),
  (2709309719867729, 4490582403060784, 9816359438992253, 16270259038900257),
  (464018518337337, 2245291201530392, 3826478357421586, 18515550240430649),
  (464018518337337, 1122645600765196, 8116975233180509, 19638195841195845),
  (464018518337337, 561322800382598, 16697968984698355, 20199518641578443),
  (183357118146038, 280661400191299, 13379776445964305, 20480180041769742),
  (86052836100777, 280661400191299, 3139686425079434, 10240090020884871),
  (172105672201554, 280661400191299, 3053633588978657, 4979714310346786),
  (563776433805264, 2489857155173393, 1191102811822337, 5260375710538085),
  (1754879245627601, 3875116432855739, 83106650922514320, 183515731621902079),
  (3509758491255202, 3875116432855739, 81351771676886719, 89820307594523170),
  (3144400549654665, 3875116432855739, 36441617879625134, 44910153797261585),
  (2413684666453591, 3875116432855739, 12779698647767546, 20517518682202923),
  (952252900051443, 3875116432855739, 2044812856640363, 8321201124673592),
  (2044812856640363, 4160600562336796, 5994131513383612, 12196317557529331),
  (2044812856640363, 2080300281168398, 11988263026767224, 12196317557529331),
  (1004662716056164, 1040150140584199, 12784871212061281, 13236467698113530),
  (969175291528129, 1040150140584199, 6166637363004516, 6618233849056765),
  (3306620659712163, 3829191994820482, 5715040876952267, 6618233849056765),
  (1392024662301922, 1914595997410241, 6203872567149691, 8532829846467006),
  (1937457643916188, 4266414923233503, 8619283902858355, 18980255690344253),
  (3874915287832376, 4266414923233503, 6681826258942167, 7356920383555375),
  (1261658240948855, 1545252730160936, 4745073893380104, 5811667653394439),
  (489031875868387, 772626365080468, 3678480133365769, 5811667653394439),
  (102718693328153, 386313182540234, 1545292613337099, 5811667653394439),
  (102718693328153, 193156591270117, 3193303920002351, 6004824244664556),
  (190891797670073, 3002412122332278, 394064390726335, 6197980835934673),
  (190891797670073, 1501206061166139, 979020579122743, 7699186897100812),
  (979020579122743, 3849593448550406, 5276886490953861, 20749173303918169),
  (979020579122743, 1924796724275203, 10553772981907722, 20749173303918169),
  (33244433970283, 1924796724275203, 162564112963496, 9412188289821483),
  (129319678993213, 3743695782773140, 195808546933779, 5668492507048343),
  (129319678993213, 1871847891386570, 391617093867558, 5668492507048343),
  (129319678993213, 935923945693285, 912553866728329, 6604416452741628),
  (912553866728329, 3302208226370814, 9384178025269716, 33958006209401425),
  (912553866728329, 1651104113185407, 18768356050539432, 33958006209401425),
  (174003620271251, 1651104113185407, 1702351135703094, 16153451048108009),
  (348007240542502, 1651104113185407, 1528347515431843, 7251173467461301),
  (1876354755974345, 4451138790323354, 19943887834632791, 47311422580371487),
  (1876354755974345, 2225569395161677, 39887775669265582, 47311422580371487),
  (1527140116787013, 2225569395161677, 15468494320686332, 22542926592604905),
  (828710838412349, 2225569395161677, 3782675605177705, 10158678598721614),
  (1657421676824698, 2225569395161677, 3782675605177705, 5079339299360807),
  (1787642934741161, 3652454347261242, 4273654845735764, 8731793646622049),
  (1787642934741161, 1826227173630621, 8547309691471528, 8731793646622049),
  (3306883520234653, 3452783236495714, 5055942216086354, 5279010410126335),
  (1580491901986796, 1726391618247857, 4832874022046373, 5279010410126335),
  (2910664909846073, 3502701014187096, 18940062183196776, 22792515481061815),
  (1159314402752525, 1751350507093548, 16246923288084262, 24543865988155363),
  (283639149205751, 875675253546774, 7949980588013161, 24543865988155363),
  (283639149205751, 437837626773387, 15899961176026322, 24543865988155363),
  (129440671638115, 437837626773387, 3563307846129583, 12053014180690988),
  (258881343276230, 437837626773387, 3563307846129583, 6026507090345494),
  (550054300956836, 3013253545172747, 2280142263606417, 12490851807464375),
  (1100108601913672, 3013253545172747, 1730087962649581, 4738799131145814),
  (1730087962649581, 2369399565572907, 5660393129126506, 7752052676318561),
  (1238978611104098, 2691326555372827, 2329754970830353, 5060726120945734),
  (2329754970830353, 2530363060472867, 70040851376288433, 76071855309085970),
  (2129146881187839, 2530363060472867, 32004923721745448, 38035927654542985),
  (1727930701902811, 2530363060472867, 12122994543522550, 17752782297035059),
  (925498343332755, 2530363060472867, 2783854223338643, 7611209618281096),
  (2783854223338643, 3805604809140548, 7418705133342796, 10141572678753963),
  (881051818768369, 1902802404570274, 4695837587931629, 10141572678753963),
  (881051818768369, 951401202285137, 10272726994631627, 11092973881039100),
  (810702435251601, 951401202285137, 4726240054112077, 5546486940519550),
  (1952996583852302, 2773243470259775, 22152966090593387, 31457079375142662),
  (1132749697444829, 2773243470259775, 6424426403022056, 15728539687571331),
  (2265499394889658, 2773243470259775, 5291676705577227, 6477648108655778),
  (2052852651249338, 3238824054327889, 7916313273267555, 12489715633243442),
  (866881248170787, 3238824054327889, 1671455456645834, 6244857816621721),
  (804574208475047, 1503016881146916, 2538336704816621, 4741840935474805),
  (53065767901589, 751508440573458, 334832474158437, 4741840935474805),
  (53065767901589, 375754220286729, 722730716218463, 5117595155761534),
  (722730716218463, 2558797577880767, 2997054400677030, 10610944531809797),
  (2274323684458567, 4026073476964515, 3719785116895493, 6584871054845282),
  (427349589472852, 3292435527422641, 1804622660371175, 13903380059232438),
  (854699178945704, 3292435527422641, 1804622660371175, 6951690029616219),
  (949923481425471, 1829627251096789, 2659321839316879, 5122062778519430),
  (98290450057164, 2561031389259715, 266800611868481, 6951690029616219),
  (168510161811317, 2195329320178252, 365091061925645, 4756360709437967),
  (168510161811317, 1097664660089126, 898692285662607, 5854025369527093),
  (168510161811317, 548832330044563, 1965894733136531, 6402857699571656),
  (1965894733136531, 3201428849785828, 31791336053807130, 51771693926617811),
  (365180308243617, 1600714424892914, 12176158489240066, 53372408351510725),
  (365180308243617, 800357212446457, 24352316978480132, 53372408351510725),
  (730360616487234, 800357212446457, 23987136670236515, 26286025569532134),
  (660364020528011, 800357212446457, 10844123885470448, 13143012784766067),
  (520370828609565, 800357212446457, 4012432078782632, 6171327786159805),
  (1046960408089066, 3485842499303131, 6041378003761723, 20114697783372329),
  (2093920816178132, 3485842499303131, 4994417595672657, 8314427642034599),
  (486204208128791, 2414292571365734, 1188203341181924, 5900135070668865),
  (486204208128791, 1207146285682867, 2376406682363848, 5900135070668865),
  (2862610890492639, 3553640678175866, 4752813364727696, 5900135070668865),
  (1085790551404706, 1776820339087933, 4691282210191233, 7676955409756798),
  (852804505312834, 3838477704878399, 6364392300911317, 28646164273236726),
  (1705609010625668, 3838477704878399, 6364392300911317, 14323082136618363),
  (3411218021251336, 3838477704878399, 4658783290285649, 5242302215869982),
  (2037632182350658, 2621151107934991, 7059222702325589, 9080779920748381),
  (1791776113568236, 3229814406406695, 3245889370334561, 5850965514341686),
  (320406613163718, 2925482757170843, 68920753037765429, 629283124440967097),
  (640813226327436, 2925482757170843, 68600346424601711, 313178820841898127),
  (1281626452654872, 2925482757170843, 67959533198274275, 155126669042363642),
  (2563252905309744, 2925482757170843, 67959533198274275, 77563334521181821),
  (2201023053448645, 2925482757170843, 28077354410959042, 37318925882005489),
  (1476563349726447, 2925482757170843, 8679609795093074, 17196721562417323),
  (27643942282051, 2925482757170843, 67427042743387, 7135619402623240),
  (67427042743387, 3567809701311620, 190141970050876, 10061102159794083),
  (67427042743387, 1783904850655810, 380283940101752, 10061102159794083),
  (67427042743387, 891952425327905, 760567880203504, 10061102159794083),
  (134854085486774, 891952425327905, 693140837460117, 4584574867233089),
  (827994922946891, 2738263646280497, 6354251212601580, 21014156744916071),
  (1655989845893782, 2738263646280497, 5526256289654689, 9137946549317787),
  (670424992242262, 3199841451518645, 1244141037749329, 5938105097799142),
  (1244141037749329, 2969052548899571, 37420940079215065, 89302365369606204),
  (2488282075498658, 2969052548899571, 37420940079215065, 44651182684803102),
  (2007511602097745, 2969052548899571, 15095348736813514, 22325591342401551),
  (1045970655295919, 2969052548899571, 3409567737964779, 9678269396750990),
  (2091941310591838, 2969052548899571, 3409567737964779, 4839134698375495),
  (1597415424919084, 3904093623637533, 1980000777554063, 4839134698375495),
  (3577416202473147, 4371614161006514, 25424498769947008, 31068819664414579),
  (1391609121969890, 2185807080503257, 19780177875479437, 31068819664414579),
  (597411163436523, 2185807080503257, 3947062461553886, 14441506291955661),
  (1194822326873046, 2185807080503257, 3349651298117363, 6127849605726202),
  (285726495254262, 3063924802863101, 775290563751359, 8313656686229459),
  (489564068497097, 2624865941683179, 1061017059005621, 5688790744546280),
  (1061017059005621, 2844395372273140, 4162179314011057, 11158052058502599),
  (1061017059005621, 1422197686136570, 8324358628022114, 11158052058502599),
  (349918215937336, 711098843068285, 5490665197541629, 11158052058502599),
  (699836431874672, 711098843068285, 5140746981604293, 5223476607717157),
  (2873295688086244, 2967287725392721, 45284156988698845, 46765504763215251),
  (2779303650779767, 2967287725392721, 20511752781701336, 21899108518911265),
  (2591319576166813, 2967287725392721, 8266538734162297, 9465910396759272),
  (2215351426940905, 2967287725392721, 3533583535782661, 4732955198379636),
  (1167105936592843, 2366477599189818, 6131838874860461, 12433198122151993),
  (1167105936592843, 1183238799594909, 13430783686313765, 13616436921746902),
  (1150973073590777, 1183238799594909, 6622565225440314, 6808218460873451),
  (3777809668796911, 3995728630234180, 6436911990007177, 6808218460873451),
  (1779945353679821, 1997864315117090, 6065605519140903, 6808218460873451),
  (781013196121276, 998932157558545, 5322992577408355, 6808218460873451),
  (2200430464313633, 3903575309215998, 3837766693943259, 6808218460873451),
  (248642809705634, 1951787654607999, 867314927013067, 6808218460873451),
  (1115957736718701, 4380003057740725, 3966545327463536, 15568224576354901),
  (2231915473437402, 4380003057740725, 2850587590744835, 5594110759307088),
  (53532211091291, 2797055379653544, 190892311316661, 9974113817047813),
  (53532211091291, 1398527689826772, 381784622633322, 9974113817047813),
  (53532211091291, 699263844913386, 763569245266644, 9974113817047813),
  (53532211091291, 349631922456693, 1527138490533288, 9974113817047813),
  (107064422182582, 349631922456693, 1473606279441997, 4812240947295560),
  (1473606279441997, 2406120473647780, 4634947682691155, 7567993343400033),
  (270546042618107, 1203060236823890, 1972448064600384, 8771053580223923),
  (270546042618107, 601530118411945, 4215442171818875, 9372583698635868),
  (541092085236214, 601530118411945, 4215442171818875, 4686291849317934),
  (1872296247159908, 2343145924658967, 9842135287860023, 12317259741706780),
  (1401446569660849, 2343145924658967, 3683505417006633, 6158629870853390),
  (604190481579938, 3079314935426695, 3480699622562421, 17739720601792442),
  (1208380963159876, 3079314935426695, 3480699622562421, 8869860300896221),
  (2272318659402545, 2895272682734763, 4689080585722297, 5974587618161458),
  (1701786776641568, 2987293809080729, 6754724965995031, 11857154109976950),
  (416279744202407, 2987293809080729, 826147911006556, 5928577054988475),
  (1242427655208963, 4457935432034602, 2894723477222075, 10386512487023077),
  (1242427655208963, 2228967716017301, 7031874609653113, 12615480203040378),
  (255887594400625, 2228967716017301, 724134508132924, 6307740101520189),
  (980022102533549, 4268353908768745, 1448269016265848, 6307740101520189),
  (468246913732299, 1019693096375722, 2428291118799397, 5288047005144467),
  (468246913732299, 509846548187861, 4856582237598794, 5288047005144467),
  (2425882374664929, 2898946776666164, 11702764594047908, 13984887335142959),
  (976408986331847, 1449473388333082, 10397050839284704, 15434360723476041),
  (251672292165306, 724736694166541, 5359740955093367, 15434360723476041),
  (503344584330612, 724736694166541, 5108068662928061, 7354812014654750),
  (1430662655600686, 3677406007327375, 3143277785696055, 8079548708821291),
  (1712615130095369, 2201071350746958, 4573940441296741, 5878477358074333),
  (612079454721890, 1100535675373479, 3269403524519149, 5878477358074333),
  (391976462517133, 3489506516723906, 1052306153481098, 9367983874798239),
  (391976462517133, 1744753258361953, 2104612306962196, 9367983874798239),
  (1712635844445063, 3811615308218143, 2496588769479329, 5556368566580096),
  (2496588769479329, 2778184283290048, 8418449227848784, 9367983874798239),
  (1107496627834305, 1389092141645024, 8576411208733634, 10757076016443263),
  (412950557011793, 694546070822512, 6395746401024005, 10757076016443263),
  (65677521600537, 347273035411256, 2100094307205284, 11104349051854519),
  (65677521600537, 173636517705628, 4265866136011105, 11277985569560147),
  (65677521600537, 86818258852814, 8531732272022210, 11277985569560147),
  (22268392174130, 43409129426407, 5807747366658403, 11321394698986554),
  (1127654921853, 43409129426407, 147050017165126, 5660697349493277),
  (148177672086979, 2852053239459842, 294100034330252, 5660697349493277),
  (148177672086979, 1426026619729921, 588200068660504, 5660697349493277),
  (736377740747483, 3543361984611599, 1176400137321008, 5660697349493277),
  (440022396573525, 1058667682440839, 1912777878068491, 4602029667052438),
  (1912777878068491, 2301014833526219, 16182267817694978, 19466786350650591),
  (1524540922610763, 2301014833526219, 5686604181064301, 8582885758562186),
  (1395161301783208, 4291442879281093, 4933550917044931, 15175343471369498),
  (2790322603566416, 4291442879281093, 4933550917044931, 7587671735684749),
  (495113885276687, 1648114428201828, 1784316213128426, 5939557307482921),
  (495113885276687, 824057214100914, 4063746311533539, 6763614521583835),
  (83085278226230, 412028607050457, 1446963379709473, 7175643128634292),
  (1446963379709473, 3587821564317146, 8847950834709298, 21938957992953333),
  (1446963379709473, 1793910782158573, 17695901669418596, 21938957992953333),
  (1100015977260373, 1793910782158573, 6176414684311743, 10072523605397380),
  (406121172362173, 1793910782158573, 1140152881613053, 5036261802698690),
  (1140152881613053, 2518130901349345, 5372853871176558, 11866434387555953),
  (2280305763226106, 2518130901349345, 4232700989563505, 4674151743103304),
  (1895625118011853, 2337075871551652, 5833730861126573, 7192282644452649),
  (727087182236027, 1168537935775826, 4475179077800497, 7192282644452649),
  (142818214348114, 584268967887913, 1900893725496459, 7776551612340562),
  (1900893725496459, 3888275806170281, 4087423879689146, 8360820580228475),
  (2186530154192687, 2236272387029097, 5988317605185605, 6124548193199378),
  (2926043508585916, 3062274096599689, 7988874938528109, 8360820580228475),
  (2413558188127800, 2649273241814393, 5203371108699943, 5711547338414082),
  (2347597439492902, 2855773669207041, 9220635452919913, 11216594249435516),
  (1839421209778763, 2855773669207041, 3612338328202155, 5608297124717758),
  (808189765843276, 2804148562358879, 4864017579566865, 16876516481001436),
  (1616379531686552, 2804148562358879, 4864017579566865, 8438258240500718),
  (644888459316506, 4219129120250359, 29448591170256995, 192664958973625034),
  (1289776918633012, 4219129120250359, 29448591170256995, 96332479486812517),
  (2579553837266024, 4219129120250359, 28158814251623983, 46056675183281079),
  (939978554281689, 4219129120250359, 4660487382842599, 20918773031515360),
  (1879957108563378, 4219129120250359, 4660487382842599, 10459386515757680),
  (3759914217126756, 4219129120250359, 4660487382842599, 5229693257878840),
  (2045640753903179, 2614846628939420, 21711466099131764, 27752748780705139),
  (738217439433469, 1307423314469710, 16408400856991858, 29060172095174849),
  (84505782198614, 653711657234855, 3756629618808867, 29060172095174849),
  (169011564397228, 653711657234855, 3672123836610253, 14203230218969997),
  (338023128794456, 653711657234855, 3503112272213025, 6774759280867571),
  (126899931956268, 3714235469051213, 1881164378989963, 55059820378533340),
  (253799863912536, 3714235469051213, 1881164378989963, 27529910189266670),
  (507599727825072, 3714235469051213, 1881164378989963, 13764955094633335),
  (1015199455650144, 3714235469051213, 1373564651164891, 5025359812791061),
  (2388764106815035, 4369797640921137, 7524657515959852, 13764955094633335),
  (407730572708933, 4369797640921137, 438314682288718, 4697578726856099),
  (30584109579785, 163890542967481, 846045254997651, 4533688183888618),
  (846045254997651, 2266844091944309, 34749023674063261, 93104498312684150),
  (1692090509995302, 2266844091944309, 34749023674063261, 46552249156342075),
  (1117336928046295, 2266844091944309, 10914230631869076, 22142702532198883),
  (2234673856092590, 2266844091944309, 9796893703822781, 9937929220127287),
  (3726677283638702, 3835542564091489, 5929180903879573, 6102386656035798),
  (2877987575861674, 3051193328017899, 43909638065249351, 46552249156342075),
  (2704781823705449, 3051193328017899, 19281122575225589, 21750527914162088),
  (2358370319392999, 3051193328017899, 8405858618144545, 10875263957081044),
  (1665547310768099, 3051193328017899, 2968226639604023, 5437631978540522),
  (249410650333762, 2718815989270261, 3023418447189681, 32958169209990770),
  (498821300667524, 2718815989270261, 3023418447189681, 16479084604995385),
  (997642601335048, 2718815989270261, 2524597146522157, 6880134307862562),
  (2524597146522157, 3440067153931281, 9569076642236567, 13039017451064104),
  (1609127139113033, 3440067153931281, 3049567916704515, 6519508725532052),
  (3049567916704515, 3259754362766026, 24565229695157671, 26258347693293463),
  (1419690735321502, 1629877181383013, 24291802432343381, 27888224874676476),
  (1209504289259991, 1629877181383013, 10347689995005143, 13944112437338238),
  (789131397136969, 1629877181383013, 3375633776336024, 6972056218669119),
  (4164765173472993, 4300966700026066, 6751267552672048, 6972056218669119),
  (2014281823459960, 2150483350013033, 6530478886674977, 6972056218669119),
  (2105410628886974, 2410786434328043, 3983490925793861, 4561269784341076),
  (1702856033623323, 2280634892170538, 6908602924315874, 9252691110839657),
  (562538587538054, 1140317446085269, 5127053325330145, 10393008556924926),
  (1125077175076108, 1140317446085269, 5127053325330145, 5196504278462463),
  (3083719638132387, 3168410862273866, 5057602372197827, 5196504278462463),
  (1499514206995454, 1584205431136933, 6418214672928645, 6780709709599396),
  (3027859818128947, 3390354854799698, 28665561346014498, 32097399124334215),
  (1332682390729098, 1695177427399849, 26566405958423879, 33792576551734064),
  (970187354058347, 1695177427399849, 9670117682556847, 16896288275867032),
  (245197280716845, 1695177427399849, 1221973544623331, 8448144137933516),
  (1221973544623331, 4224072068966758, 16376050641536993, 56608114323967703),
  (1221973544623331, 2112036034483379, 33974074827697317, 58720150358451082),
  (331911054763283, 2112036034483379, 4613999648471776, 29360075179225541),
  (663822109526566, 2112036034483379, 4282088593708493, 13624019572371081),
  (1327644219053132, 2112036034483379, 3618266484181927, 5755991768943851),
  (1011896801521444, 3934013901713615, 10587612413112999, 41162116884366386),
  (2023793603042888, 3934013901713615, 10587612413112999, 20581058442183193),
  (113573304372161, 3934013901713615, 240296539835322, 8323522270234789),
  (126723235463161, 2194754184260587, 353869844207483, 6128768085974202),
  (353869844207483, 3064384042987101, 2376665536171220, 20581058442183193),
  (707739688414966, 3064384042987101, 2022795691963737, 8758337199598046),
  (2022795691963737, 4379168599799023, 5461070760757406, 11822721242585147),
  (3438275068793669, 3721776321393062, 7483866452721143, 8100944921192085),
  (1577386908097138, 1860888160696531, 8444174892347339, 9961833081888616),
  (1293885655497745, 1860888160696531, 3463258351403031, 4980916540944308),
  (972800080930877, 2490458270472154, 4618083474022467, 11822721242585147),
  (972800080930877, 1245229135236077, 9236166948044934, 11822721242585147),
  (700371026625677, 1245229135236077, 2974620813439522, 5288746053674535),
  (408004245609893, 3266987594455306, 3924529538083653, 31424646809316983),
  (408004245609893, 1633493797227653, 8257063321777199, 33058140606544636),
  (816008491219786, 1633493797227653, 8257063321777199, 16529070303272318),
  (1632016982439572, 1633493797227653, 8257063321777199, 8264535151636159),
  (3309525662133374, 3315520677204253, 4940065829784865, 4949014474431906),
  (2465558592568912, 2474507237215953, 8234647832200319, 8264535151636159),
  (2874075282421304, 2895013957210103, 5330685230343175, 5369521194426056),
  (2645924633130147, 2684760597213028, 10790910507022946, 10949295748849187),
  (1303544334523633, 1342380298606514, 10632525265196705, 10949295748849187),
  (632354185220376, 671190149303257, 10948108966764599, 11620485898152444),
  (593518221137495, 671190149303257, 5137866017688377, 5810242949076222),
  (2232744543150266, 2905121474538111, 13912313551873329, 18101918996531923),
  (1560367611762421, 2905121474538111, 4081170247726157, 7598398760996906),
  (281970867227704, 3799199380498453, 1061526350669843, 14302719616033470),
  (563941734455408, 3799199380498453, 1061526350669843, 7151359808016735),
  (497584616214435, 1676080213759141, 1625468085125251, 5475279594257594),
  (1625468085125251, 2737639797128797, 4246105402679372, 7151359808016735),
  (413777312110152, 2206860005443969, 927073685231857, 4944499802572766),
  (927073685231857, 2472249901286383, 5462923050379589, 14568109511875884),
  (1854147370463714, 2472249901286383, 5462923050379589, 7284054755937942),
  (1820895672410618, 3642027377968971, 21265897236157843, 42534551058945064),
  (3641791344821236, 3642027377968971, 21265897236157843, 21267275529472532),
  (3641555311673501, 3642027377968971, 10632259471421577, 10633637764736266),
  (3641083245378031, 3642027377968971, 5315440589053444, 5316818882368133),
  (4477100704262923, 4479423130168552, 5314062295738755, 5316818882368133),
  (2237389139178647, 2239711565084276, 5311305709109377, 5316818882368133),
  (1117533356636509, 1119855782542138, 5305792535850621, 5316818882368133),
  (557605465365440, 559927891271069, 5852371654698549, 5876746773639202),
  (2913998267878948, 2938373386819601, 9297277843096655, 9375048051729872),
  (2889623148938295, 2938373386819601, 4609753817231719, 4687524025864936),
  (2265991804299251, 2343762012932468, 16436823736852495, 17000945464414409),
  (1094110797833017, 1171881006466234, 15872702009290581, 17000945464414409),
  (508170294599900, 585940503233117, 15252628848766653, 17586885967647526),
  (430400085966683, 585940503233117, 6459185864942890, 8793442983823763),
  (1925034538680884, 4103751240295323, 2199894207381133, 4689691743528440),
  (2199894207381133, 2344845871764220, 10449751699505167, 11138288855587983),
  (1027471271499023, 1172422935882110, 10788685814921374, 12310711791470093),
  (441259803557968, 586211467941055, 9707919641930623, 12896923259411148),
  (296308139174881, 586211467941055, 3259458012225049, 6448461629705574),
  (35227197372262, 3224230814852787, 1979127863255379, 181143137099697127),
  (70454394744524, 3224230814852787, 1943900665883117, 88959453142422170),
  (140908789489048, 3224230814852787, 1943900665883117, 44479726571211085),
  (281817578978096, 3224230814852787, 1802991876394069, 20627747878179149),
  (563635157956192, 3224230814852787, 1521174297415973, 8701758531663181),
  (957539139459781, 2738763858405197, 2084809455372165, 5962994673257984),
  (2084809455372165, 2981497336628992, 54035314663223687, 77276197274129997),
  (594060787057669, 1490748668314496, 30794432052317377, 77276197274129997),
  (594060787057669, 745374334157248, 62182924891692423, 78021571608287245),
  (221373619979045, 372687167078624, 46344278175097601, 78021571608287245),
  (35030036439733, 186343583539312, 14666984741907957, 78021571608287245),
  (35030036439733, 93171791769656, 29333969483815914, 78021571608287245),
  (35030036439733, 46585895884828, 58667938967631828, 78021571608287245),
  (11737088497319, 23292947942414, 39326043415473730, 78044864556229659),
  (90614526112, 11646473971207, 607312889243913, 78056511030200866),
  (181229052224, 11646473971207, 607312889243913, 39028255515100433),
  (362458104448, 11646473971207, 607131660191689, 19508304520564613),
  (724916208896, 11646473971207, 606769202087241, 9748329023296703),
  (1449832417792, 11646473971207, 606044285878345, 4868341274662748),
  (606044285878345, 2434170637331374, 1214988236592274, 4879987748633955),
  (606044285878345, 1217085318665687, 2429976473184548, 4879987748633955),
  (3036020759062893, 3048536533649821, 10931994464494882, 10977060815933597),
  (3931711564290101, 3964262141141888, 6955216548766066, 7012798674791709),
  (1949580493719157, 1982131070570944, 8847214916459580, 8994929745362653),
  (958514958433685, 991065535285472, 9658015045990192, 9985995280648125),
  (462982190790949, 495532767642736, 9330034811332259, 9985995280648125),
  (215215806969581, 247766383821368, 8674074342016393, 9985995280648125),
  (91332615058897, 123883191910684, 7453486018443558, 10109878472558809),
  (29391019103555, 61941595955342, 4797093564328307, 10109878472558809),
  (29391019103555, 30970797977671, 9623578147760169, 10140849270536480),
  (27811240229439, 30970797977671, 4553153512491929, 5070424635268240),
  (2017941194857809, 2535212317634120, 12132298851628061, 15242244703782391),
  (750335036040749, 1267606158817060, 9772688035514480, 16509850862599451),
  (116531956632219, 633803079408530, 3152057165061728, 17143653942007981),
  (116531956632219, 316901539704265, 6304114330123456, 17143653942007981),
  (233063913264438, 316901539704265, 6187582373491237, 8413376201151858),
  (1980894272915308, 4206688100575929, 6091909105570535, 12936965841432052),
  (3961788545830616, 4206688100575929, 6091909105570535, 6468482920716026),
  (2857667645212522, 3234241460358013, 15147559571935391, 17143653942007981),
  (2481093830067031, 3234241460358013, 5335185685897885, 6954706240824984),
  (1857832565485393, 3477353120412492, 5443611330746835, 10188947701182997),
  (119156005279147, 1738676560206246, 817430965589820, 11927624261389243),
  (119156005279147, 869338280103123, 1754017936458787, 12796962541492366),
  (238312010558294, 869338280103123, 1754017936458787, 6398481270746183),
  (1992329947017081, 3633909775424653, 3508035872917574, 6398481270746183),
  (133420178239728, 1382285747660765, 484170296849237, 5016195523085418),
  (484170296849237, 2508097761542709, 2203521543876404, 11414676793831601),
  (1719351247027167, 4453289516144446, 2687691840725641, 6961387277687155),
  (1719351247027167, 2226644758072223, 7094734928478449, 9188032035759378),
  (1212057735982111, 2226644758072223, 2500718910598760, 4594016017879689),
  (302446258604915, 3410330387975956, 407421803317831, 4594016017879689),
  (302446258604915, 1705165193987978, 814843606635662, 4594016017879689),
  (302446258604915, 852582596993989, 1629687213271324, 4594016017879689),
  (1932133471876239, 2723299307436839, 7123641370295126, 10040614632753367),
  (1532850235760623, 3658657662658264, 2673817872076262, 6381956970095103),
  (1532850235760623, 1829328831329132, 5347635744152524, 6381956970095103),
  (618185820096057, 914664415664566, 4313314518209945, 6381956970095103),
  (160853612263774, 457332207832283, 2244672066324787, 6381956970095103),
  (2405525678588561, 3419644588963693, 4489344132649574, 6381956970095103),
  (602662263495308, 1481156190565705, 1994069031708737, 4900800779529398),
  (1994069031708737, 2450400389764699, 5193462590408090, 6381956970095103),
  (2771352942186926, 4416178679929901, 4004968210721077, 6381956970095103),
  (250726123451550, 982889145082601, 1377253327895501, 5399067825012502),
  (1377253327895501, 2699533912506251, 4633212230589603, 9081490882601354),
  (54972743284751, 2699533912506251, 92466789288926, 4540745441300677),
  (147439532573677, 3620139676903464, 184933578577852, 4540745441300677),
  (147439532573677, 1810069838451732, 517306689729381, 6350815279752409),
  (147439532573677, 905034919225866, 1182052912032439, 7255850198978275),
  (147439532573677, 452517459612933, 2511545356638555, 7708367658591208),
  (2511545356638555, 3854183829295604, 5317969778424464, 8160885118204141),
  (584453441990753, 1927091914647802, 2475054438644787, 8160885118204141),
  (584453441990753, 963545957323901, 5534562319280327, 9124431075528042),
  (205360926657605, 963545957323901, 972346781516306, 4562215537764021),
  (1177707708173911, 2762880747543961, 1944693563032612, 4562215537764021),
  (3122401271206523, 3662548142653991, 3889387126065224, 4562215537764021),
  (2899406557062741, 4112381840209006, 9015371828491909, 12786979218182033),
  (843215636958238, 2056190920104503, 5243764438801785, 12786979218182033),
  (1686431273916476, 2056190920104503, 4400548801843547, 5365394149038765),
  (2376187541188389, 3710792534571634, 65216579525546443, 101846000047901249),
  (520791273902572, 1855396267285817, 28587159003191637, 101846000047901249),
  (1041582547805144, 1855396267285817, 28066367729289065, 49995301890307716),
  (227768828324471, 1855396267285817, 3068716784135207, 24997650945153858),
  (455537656648942, 1855396267285817, 3068716784135207, 12498825472576929),
  (911075313297884, 1855396267285817, 2613179127486265, 5321714602645556),
  (2613179127486265, 2660857301322778, 9661688009054563, 9837968171254151),
  (1282750476824876, 1330428650661389, 9485407846854975, 9837968171254151),
  (3948887609733718, 4253769760296381, 5183959912722081, 5584198410957770),
  (2391860707243196, 2792099205478885, 13211448288143839, 15422166582211921),
  (1991622209007507, 2792099205478885, 4504553892534125, 6315033688366518),
  (1347037048350866, 3157516844183259, 3885219309237861, 9107132893845403),
  (2538182260886995, 2974808024831072, 5232256357588727, 6132324869014331),
  (1050778248471459, 1487404012415536, 5382966094634582, 7619728881429867),
  (307076242263691, 743702006207768, 3453279550102988, 8363430887637635),
  (307076242263691, 371851003103884, 7213635342469667, 8735281890741519),
  (121150740711749, 185925501551942, 5691988794197815, 8735281890741519),
  (28187989935778, 92962750775971, 2648695697654111, 8735281890741519),
  (2676883687589889, 4414122320758745, 24035577208437445, 39634138136052734),
  (939645054421033, 4414122320758745, 4218508140411078, 19817069068026367),
  (1879290108842066, 4414122320758745, 3278863085990045, 7701473373633811),
  (1399572977147979, 1643675526437533, 5158153194832111, 6057797847196278),
  (2129254271233972, 3028898923598139, 18189504597730201, 25874866915222645),
  (1229609618869805, 3028898923598139, 4637266330683976, 11422983995812253),
  (3407656711814171, 4197042536107057, 5866875949553781, 7225941459705196),
  (2253905219701183, 3612970729852598, 49950280501246128, 80069427863011615),
  (447419854774884, 1806485364926299, 19831133139480641, 80069427863011615),
  (894839709549768, 1806485364926299, 19383713284705757, 39131471249042658),
  (1789679419099536, 1806485364926299, 19383713284705757, 19565735624521329),
  (1772873473272773, 1806485364926299, 8714408735808706, 8879625129797515),
  (3404965380100325, 3536569882435608, 5144226961719572, 5343055247361907),
  (1636680438882521, 1768284941217804, 4945398676077237, 5343055247361907),
  (752537968273619, 884142470608902, 4547742104792567, 5343055247361907),
  (310466732969168, 442071235304451, 4062895695192395, 5785126482666358),
  (1170332453859216, 2892563241333179, 3689859592211533, 9119760959303988),
  (2340664907718432, 2892563241333179, 3689859592211533, 4559880479651994),
  (1409919352385536, 2279940239825997, 65235137431452805, 105489874033503044),
  (539898464945075, 2279940239825997, 12490200414701283, 52744937016751522),
  (1079796929890150, 2279940239825997, 12490200414701283, 26372468508375761),
  (2159593859780300, 2279940239825997, 11410403484811133, 12046264134274882),
  (2039247479734603, 2279940239825997, 5387271417673692, 6023132067137441),
  (3274982743926576, 4151536153481719, 4751410768209943, 6023132067137441),
  (540630067455506, 935797956827861, 2939059401826939, 5087334110309580),
  (395392346672149, 2543667055154790, 12007232578247621, 77245809611471561),
  (395392346672149, 1271833527577395, 24014465156495242, 77245809611471561),
  (790784693344298, 1271833527577395, 23619072809823093, 37986988041947083),
  (309735859111201, 1271833527577395, 4470710859293951, 18357577257184844),
  (619471718222402, 1271833527577395, 4470710859293951, 9178788628592422),
  (1238943436444804, 1271833527577395, 4470710859293951, 4589394314296211),
  (2779040374801952, 2930613920936803, 4352027404291691, 4589394314296211),
  (3371063661477136, 3760004117616507, 10856787817241443, 12109402549529225),
  (3311024939807948, 4174699215956359, 6293148145145713, 7934703333572866),
  (2325796478359280, 3967351666786433, 39660094317408017, 67652325884539287),
  (684241289932127, 3967351666786433, 5491810730172310, 31842487108876427),
  (1368482579864254, 3967351666786433, 4807569440240183, 13937567721044997),
  (2736965159728508, 3967351666786433, 3439086860375929, 4985108027129282),
  (946532846811288, 2492554013564641, 3399644346293159, 8952459693915715),
  (2453111499481871, 3229952840175537, 4346177193104447, 5722506853740178),
  (1484923766234358, 2861253426870089, 4646117691256921, 8952459693915715),
  (115590791499750, 3045603133522813, 224184897098377, 5906856560392902),
  (224184897098377, 2953428280196451, 2024660759786516, 26673029375094421),
  (448369794196754, 2953428280196451, 1800475862688139, 11859800547448985),
  (1352106068491385, 4453186133626267, 2248845656884893, 7406614413822718),
  (2248845656884893, 3703307206911359, 27441514362716593, 45189565409651216),
  (794384106858427, 3703307206911359, 4846731657890985, 22594782704825608),
  (1588768213716854, 3703307206911359, 4846731657890985, 11297391352412804),
  (3177536427433708, 3703307206911359, 4846731657890985, 5648695676206402),
  (2022383819787784, 2824347838103201, 178599157969493265, 249421569121889846),
  (1220419801472367, 2824347838103201, 53888373408548342, 124710784560944923),
  (2440839602944734, 2824347838103201, 52667953607075975, 60943218361420861),
  (2057331367786267, 2824347838103201, 21167678742472411, 29059435261658830),
  (1290314897469333, 2824347838103201, 6637961111642996, 14529717630829415),
  (2580629794938666, 2824347838103201, 5347646214173663, 5852684896363107),
  (3589759641879175, 4338516367233154, 19201646099500919, 23206750365295723),
  (1420501458262598, 2169258183616577, 16617043291968713, 25376008548912300),
  (671744732908619, 2169258183616577, 3929039017512563, 12688004274456150),
  (1343489465817238, 2169258183616577, 3929039017512563, 6344002137228075),
  (1015898322907475, 4256630160422326, 1514075897797051, 6344002137228075),
  (1015898322907475, 2128315080211163, 4044050118501577, 8472317217439238),
  (4044050118501577, 4236158608719619, 155705701148874876, 163102342211556685),
  (3851941628283535, 4236158608719619, 72228559228954766, 79433091801418533),
  (3467724647847451, 4236158608719619, 30778151004321774, 37598466596349457),
  (2699290686975283, 4236158608719619, 10629272362659404, 16681153993814919),
  (1162422765230947, 4236158608719619, 1707483983136471, 6222497692547650),
  (1707483983136471, 3111248846273825, 5739813496734836, 10458656301267269),
  (358625786101643, 3673703727496722, 662344906100760, 6784952573770547),
  (358625786101643, 1836851863748361, 1683315598303163, 8621804437518908),
  (1683315598303163, 4310902218759454, 5767198367112775, 14769558520026723),
  (1683315598303163, 2155451109379727, 13217712332528713, 16925009629406450),
  (1211180087226599, 2155451109379727, 4755207517825488, 8462504814703225),
  (390500577937140, 3153526852661749, 657409643010611, 5308977962041476),
  (657409643010611, 2654488981020738, 2095820441895502, 8462504814703225),
  (657409643010611, 1327244490510369, 4191640883791004, 8462504814703225),
  (3534231240780393, 3567630162096428, 4849050526801615, 4894874652606797),
  (1750416159732179, 1783815081048214, 4803226400996433, 4894874652606797),
  (858508619208072, 891907540524107, 4711578149386069, 4894874652606797),
  (2676695672028689, 2893391096565452, 4528281646165341, 4894874652606797),
  (1230000123745963, 1446695548282726, 5391688763469848, 6341570200889523),
  (506652349604600, 723347774141363, 4441807326050173, 6341570200889523),
  (1416000688139330, 3532458987515443, 2542044451210823, 6341570200889523),
  (1126043763071493, 1404555606687040, 3958045139350153, 4937014594202483),
  (423765959727973, 702277803343520, 2979075684497823, 4937014594202483),
  (72627058056213, 351138901671760, 1093763832849376, 5288153495874243),
  (72627058056213, 175569450835880, 2260154723754965, 5463722946710123),
  (72627058056213, 87784725417940, 4592936505566143, 5551507672128063),
  (28734695347243, 43892362708970, 3634365339004223, 5551507672128063),
  (6788513992758, 21946181354485, 1724011519873141, 5573453853482548),
  (1724011519873141, 2786726926741274, 15529680706843785, 25102488522025951),
  (330648056502504, 1393363463370637, 5956872891661619, 25102488522025951),
  (661296113005008, 1393363463370637, 5626224835159115, 11854562529327657),
  (1322592226010016, 1393363463370637, 4964928722154107, 5230599532978510),
  (2349628955664852, 2615299766489255, 5951078899979099, 6623962996349147),
  (1597118329384301, 2004331614929946, 3681076474224750, 4619631381419201),
  (594952521919328, 1002165807464973, 3337474088949627, 5621797188884174),
  (526575494507540, 2810898594442087, 8086371653986783, 43165644724096278),
  (1053150989015080, 2810898594442087, 8086371653986783, 21582822362048139),
  (2106301978030160, 2810898594442087, 7033220664971703, 9385961883803026),
  (1401705361618233, 2810898594442087, 2340239723070190, 4692980941901513),
  (3741945084688423, 3751939768171800, 8422424530828803, 8444920710073313),
  (1865975200602523, 1875969884085900, 8399928351584293, 8444920710073313),
  (927990258559573, 937984942042950, 8354935993095273, 8444920710073313),
  (458997787538098, 468992471021475, 8264951276117233, 8444920710073313),
  (4266992473107937, 4456956590547394, 8084981842161153, 8444920710073313),
  (2038514177834240, 2228478295273697, 7725042974248993, 8444920710073313),
  (2578307589014945, 3108221207399808, 4426857649409728, 5336699502673505),
  (1024196985315041, 1554110603699904, 3517015796145951, 5336699502673505),
  (247141683465089, 777055301849952, 1944473773083486, 6113754804523457),
  (247141683465089, 388527650924976, 4136089229632061, 6502282455448433),
  (52877858002601, 194263825462488, 1822773861818290, 6696546280910921),
  (52877858002601, 97131912731244, 3645547723636580, 6696546280910921),
  (4311901636979, 48565956365622, 594549166362239, 6696546280910921),
  (4311901636979, 24282978182811, 1193410234361457, 6720829259093732),
  (1193410234361457, 3360414629546866, 7169085209442700, 20186770755464007),
  (1193410234361457, 1680207314773433, 15531580653246857, 21866978070237440),
  (706613153949481, 1680207314773433, 4598091618128137, 10933489035118720),
  (1413226307898962, 1680207314773433, 4598091618128137, 5466744517559360),
  (1864719359348457, 2733372258779680, 40305351847342088, 59081024749146713),
  (498033229958617, 1366686129389840, 22027712175496080, 60447710878536553),
  (498033229958617, 683343064694920, 44553457580950777, 61131053943231473),
  (156361697611157, 341671532347460, 27975861218670081, 61131053943231473),
  (156361697611157, 170835766173730, 55951722437340162, 61131053943231473),
  (70943814524292, 85417883086865, 50843334745973143, 61216471826318338),
  (56469745961719, 85417883086865, 20235098832813974, 30608235913159169),
  (27521608836573, 85417883086865, 4917220071816103, 15261409015036152),
  (55043217673146, 85417883086865, 4917220071816103, 7630704507518076),
  (1101867818057065, 3815352253759038, 6635875460601817, 22977531405641093),
  (1101867818057065, 1907676126879519, 14373618739260699, 24885207532520612),
  (296059509234611, 1907676126879519, 1931014973000393, 12442603766260306),
  (592119018469222, 1907676126879519, 1931014973000393, 6221301883130153)
]

theorem near2piTable_length : near2piTable.length = 1022 := rfl

theorem near2piTable_ok :
    checkRowsGen (fun e => checkRowGen (gammaLo e) (gammaHi e) near2piInvTol (fun _ => false)) 2 near2piTable = true := by
  decide +kernel

/-- No IEEE-754 binary64 with `e ∈ [2, 1023]` (`|x| ≥ 4`) lies within `2^(-60)` of an integer multiple of `2π`. -/
theorem no_near_twoPi_multiple (e M : Nat) (K : Int)
    (heL : 2 ≤ e) (heU : e ≤ 1023)
    (hML : cfMMin ≤ M) (hMU : M < cfMMax)
    (hLo : (M : Int) * (gammaLo e : Int) * (near2piInvTol : Int) - K * ((cfScale * near2piInvTol : Nat) : Int) ≤ (cfScale : Int))
    (hHi : K * ((cfScale * near2piInvTol : Nat) : Int) - (M : Int) * (gammaHi e : Int) * (near2piInvTol : Int) ≤ (cfScale : Int)) :
    False := by
  have hi : e - 2 < near2piTable.length := by rw [near2piTable_length]; omega
  obtain ⟨p1, q1, p2, q2, hrow⟩ := checkRowsGen_sound _ 2 near2piTable near2piTable_ok (e - 2) hi
  rw [show 2 + (e - 2) = e by omega] at hrow
  have hf := checkRowGen_sound (gammaLo e) (gammaHi e) near2piInvTol (fun _ => false) p1 q1 p2 q2 M K hrow hML hMU hLo hHi
  exact Bool.false_ne_true hf

end JuliaLean.Proofs.base.special.rem2pi.PiCert
