import JuliaLean.Proofs.base.rational.NativeContracts

namespace JuliaLean.Proofs.base.rational

open JuliaLean JuliaLean.Promotion
open JuliaLean.base.rational
attribute [local instance] instDecidableEqExceptTJlErrorOption

namespace Layer4

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
set_option maxRecDepth 4096
open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
open JuliaLean.Proofs.base.float JuliaLean.base.float
set_option maxRecDepth 4096
open JuliaLean.Proofs.base.int

open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas
open JuliaLean.Proofs.base.rational.ComparisonAndRoundingLemmas

/-- 2. `constructor_outcomes` (`rational-constructor-normalized-positive`). -/
theorem constructor_outcomes_aux {T N D : Type} (i : IntegerParameters T)
    (ni : IntegerParameters N) (di : IntegerParameters D) (n : N) (d : D) :
    ConstructorContract i (ctor i ni di n d (inexactErrorCore "Rational")) (val ni n) (val di d) := by
  cases i with | bits t =>
  cases ni with | bits nt =>
  cases di with | bits dt =>
  have hspec := ctorBits_spec t nt dt n d
  unfold ConstructorContract FitsPair ExactResult Represents Canonical reduced ctor
  dsimp only [rn, rd, val, IntegerParameters.fits, IntegerParameters.ops, jintOps]
  refine ⟨fun hg0 => ⟨_, hspec.1 (by exact_mod_cast hg0)⟩,
    fun hg0 hnegU => ⟨_, hspec.2.1 (by exact_mod_cast hg0) hnegU⟩,
    fun hg0 hnot_negU hnot_cv => ⟨_, hspec.2.2.1 (by exact_mod_cast hg0) hnot_negU hnot_cv⟩,
    fun hg0 hnot_negU hcv => ?_⟩
  have h4 := hspec.2.2.2 (by exact_mod_cast hg0) hnot_negU hcv
  refine ⟨fun hnorm => ?_, fun hnot_norm => h4.2 hnot_norm⟩
  obtain ⟨q, hq_ok, hq_norm, _, _, hcross, hd_pos, hd0⟩ := h4.1 hnorm
  exact ⟨q, hq_ok, hq_norm, hcross, hd_pos, hd0⟩

/-- 7. `native_constructor` (`rational-bit-constructor-total`). -/
theorem native_constructor_aux (t : IntTy) (n d : JInt t) :
    ConstructorContract (.bits t) (rational (.bits t) n d) n.val d.val := by
  change ConstructorContract (.bits t) (rationalBits t n d) (val (.bits t) n) (val (.bits t) d)
  rw [rationalBits_eq_ctorBits]
  exact constructor_outcomes_aux (.bits t) (.bits t) (.bits t) n d

/-- 1. `constructor_nonfinite` (`rational-zero-over-zero-rejected`). -/
theorem constructor_nonfinite_aux (t : IntTy) (n d : JInt t) :
    (n.val = 0 → d.val = 0 → IsArgument (rational (.bits t) n d)) ∧
    (n.val ≠ 0 → d.val = 0 → ∃ q, rational (.bits t) n d = .ok q ∧
      q.den.val = 0 ∧ q.num.val = (if n.val < 0 then -1 else 1) ∧ Normalized q) := by
  have hc := native_constructor_aux t n d
  unfold ConstructorContract FitsPair ExactResult Represents Canonical reduced at hc
  dsimp only [rn, rd, val, IntegerParameters.fits, IntegerParameters.ops, jintOps] at hc
  refine ⟨fun hn0 hd0 => ?_, fun hnz hd0 => ?_⟩
  · have hg0 : Nat.gcd n.val.natAbs d.val.natAbs = 0 := by
      rw [hn0, hd0, Int.natAbs_zero, Nat.gcd_zero_left]
    exact hc.1 hg0
  · have hg_eq : (Nat.gcd n.val.natAbs d.val.natAbs : Int) = (n.val.natAbs : Int) := by
      rw [hd0, Int.natAbs_zero, Nat.gcd_zero_right]
    have hg_nz : Nat.gcd n.val.natAbs d.val.natAbs ≠ 0 := by
      rw [hd0, Int.natAbs_zero, Nat.gcd_zero_right]
      exact Int.natAbs_ne_zero.mpr hnz
    have htself : n.val.tdiv n.val = 1 := by
      by_cases h : 0 ≤ n.val
      · rw [Int.tdiv_eq_ediv_of_nonneg h]; exact Int.ediv_self hnz
      · have h1 : 0 ≤ -n.val := by omega
        rw [← Int.neg_neg n.val, Int.tdiv_neg, Int.neg_tdiv, Int.neg_neg, Int.tdiv_eq_ediv_of_nonneg h1]
        exact Int.ediv_self (Int.neg_ne_zero.mpr hnz)
    have hr1 : n.val.tdiv (Nat.gcd n.val.natAbs d.val.natAbs : Int) =
        if n.val < 0 then -1 else 1 := by
      rw [hg_eq]
      by_cases hlt : n.val < 0
      · have habs : (n.val.natAbs : Int) = -n.val := Int.ofNat_natAbs_of_nonpos (by omega)
        rw [if_pos hlt, habs, Int.tdiv_neg, htself]
      · have habs : (n.val.natAbs : Int) = n.val := Int.natAbs_of_nonneg (by omega)
        rw [if_neg hlt, habs, htself]
    have hr2 : d.val.tdiv (Nat.gcd n.val.natAbs d.val.natAbs : Int) = 0 := by
      rw [hd0, Int.zero_tdiv]
    have hnot_negU : ¬ ((!t.signed) = true ∧ n.val ≠ 0 ∧ ((n.val < 0) ≠ (d.val < 0))) := by
      rintro ⟨hu, _, hne⟩
      have hu' : t.signed = false := by cases h : t.signed <;> simp_all
      have hn_nn := nonneg_of_unsigned hu' n
      simp [hd0, show ¬ n.val < 0 by omega] at hne
    have hfit0 : t.min ≤ 0 ∧ 0 ≤ t.max := ⟨min_le_zero t, zero_le_max t⟩
    have hfit1 : t.min ≤ 1 ∧ 1 ≤ t.max := ⟨Int.le_trans (min_le_zero t) (by decide), one_le_max t⟩
    have hconv : (t.min ≤ (if !t.signed then ((n.val.tdiv (Nat.gcd n.val.natAbs d.val.natAbs : Int)).natAbs : Int)
        else n.val.tdiv (Nat.gcd n.val.natAbs d.val.natAbs : Int)) ∧
        (if !t.signed then ((n.val.tdiv (Nat.gcd n.val.natAbs d.val.natAbs : Int)).natAbs : Int)
        else n.val.tdiv (Nat.gcd n.val.natAbs d.val.natAbs : Int)) ≤ t.max) ∧
        (t.min ≤ (if !t.signed then ((d.val.tdiv (Nat.gcd n.val.natAbs d.val.natAbs : Int)).natAbs : Int)
        else d.val.tdiv (Nat.gcd n.val.natAbs d.val.natAbs : Int)) ∧
        (if !t.signed then ((d.val.tdiv (Nat.gcd n.val.natAbs d.val.natAbs : Int)).natAbs : Int)
        else d.val.tdiv (Nat.gcd n.val.natAbs d.val.natAbs : Int)) ≤ t.max) := by
      rw [hr1, hr2]
      refine ⟨?_, by split <;> exact hfit0⟩
      by_cases hu : (!t.signed) = true
      · rw [if_pos hu]
        by_cases hlt : n.val < 0 <;> simp [hlt, hfit1]
      · have hs : t.signed = true := by cases h : t.signed <;> simp_all
        rw [if_neg hu]
        by_cases hlt : n.val < 0
        · rw [if_pos hlt]
          exact ⟨neg_one_ge_min_of_signed hs, Int.le_trans (by decide) (zero_le_max t)⟩
        · rw [if_neg hlt]; exact hfit1
    obtain ⟨q, hq_ok, hq_norm, _, _, hq_inf⟩ :=
      (hc.2.2.2 hg_nz hnot_negU hconv).1 (fun hlt => by rw [hr2] at hlt; by_cases hu : (!t.signed) = true <;> simp [hu] at hlt)
    obtain ⟨hqd0, hq_sign⟩ := hq_inf hd0
    have hqn_abs := (normalized_extremes_full hq_norm).2 hqd0
    have hqn_val : q.num.val = if n.val < 0 then -1 else 1 := by
      unfold intSign at hq_sign
      by_cases hlt : n.val < 0
      · have hgt : ¬ (n.val > 0) := by omega
        rcases hqn_abs.2 with h1 | h1 <;> simp [h1, hlt, hgt] at hq_sign ⊢
      · have hgt : n.val > 0 := by omega
        rcases hqn_abs.2 with h1 | h1 <;> simp [h1, hlt, hgt] at hq_sign ⊢
    exact ⟨q, hq_ok, hqd0, hqn_val, hq_norm⟩

/-- 3. `components_reconstruct` (`rational-components-roundtrip`). -/
theorem components_reconstruct_aux {T : Type} (i : IntegerParameters T) (x : Rational T)
    (hx : Canonical i x) :
    exactDivideIntsSource (rational i) (numeratorRationalSource x) (denominatorRationalSource x) = .ok x ∧
    let (n,e,d) := decomposeSource x
    n = x.num ∧ d = x.den ∧ e.val = 0 ∧
    ConstructorContract i (rational i n d) (rn i x) (rd i x) := by
  cases i with | bits t =>
  have hnorm : Normalized x := hx
  have hc := native_constructor_aux t x.num x.den
  have hok : rational (.bits t) x.num x.den = .ok x := by
    have hspec := ctorBits_spec t t t x.num x.den
    rw [← rationalBits_eq_ctorBits] at hspec
    have hg1 : Nat.gcd x.num.val.natAbs x.den.val.natAbs = 1 := hnorm.2
    have hg_nz : (Nat.gcd x.num.val.natAbs x.den.val.natAbs : Int) ≠ 0 := by rw [hg1]; decide
    have hr1 : x.num.val.tdiv (Nat.gcd x.num.val.natAbs x.den.val.natAbs : Int) = x.num.val := by
      rw [hg1]; exact Int.tdiv_one _
    have hr2 : x.den.val.tdiv (Nat.gcd x.num.val.natAbs x.den.val.natAbs : Int) = x.den.val := by
      rw [hg1]; exact Int.tdiv_one _
    have hnot_negU : ¬ ((!t.signed) = true ∧ x.num.val ≠ 0 ∧ ((x.num.val < 0) ≠ (x.den.val < 0))) := by
      rintro ⟨hu, _, hne⟩
      have hu' : t.signed = false := by cases h : t.signed <;> simp_all
      have hn_nn := nonneg_of_unsigned hu' x.num
      have hd_nn := nonneg_of_unsigned hu' x.den
      exact hne (propext ⟨fun h => absurd h (Int.not_lt.mpr hn_nn), fun h => absurd h (Int.not_lt.mpr hd_nn)⟩)
    have ha_eq : (if !t.signed then ((x.num.val.tdiv (Nat.gcd x.num.val.natAbs x.den.val.natAbs : Int)).natAbs : Int)
        else x.num.val.tdiv (Nat.gcd x.num.val.natAbs x.den.val.natAbs : Int)) = x.num.val := by
      rw [hr1]
      by_cases hu : (!t.signed) = true
      · have hu' : t.signed = false := by cases h : t.signed <;> simp_all
        rw [if_pos hu, Int.natAbs_of_nonneg (nonneg_of_unsigned hu' x.num)]
      · rw [if_neg hu]
    have hb_eq : (if !t.signed then ((x.den.val.tdiv (Nat.gcd x.num.val.natAbs x.den.val.natAbs : Int)).natAbs : Int)
        else x.den.val.tdiv (Nat.gcd x.num.val.natAbs x.den.val.natAbs : Int)) = x.den.val := by
      rw [hr2]
      by_cases hu : (!t.signed) = true
      · rw [if_pos hu, Int.natAbs_of_nonneg hnorm.1]
      · rw [if_neg hu]
    have hconv : (t.min ≤ (if !t.signed then ((x.num.val.tdiv (Nat.gcd x.num.val.natAbs x.den.val.natAbs : Int)).natAbs : Int)
        else x.num.val.tdiv (Nat.gcd x.num.val.natAbs x.den.val.natAbs : Int)) ∧
        (if !t.signed then ((x.num.val.tdiv (Nat.gcd x.num.val.natAbs x.den.val.natAbs : Int)).natAbs : Int)
        else x.num.val.tdiv (Nat.gcd x.num.val.natAbs x.den.val.natAbs : Int)) ≤ t.max) ∧
        (t.min ≤ (if !t.signed then ((x.den.val.tdiv (Nat.gcd x.num.val.natAbs x.den.val.natAbs : Int)).natAbs : Int)
        else x.den.val.tdiv (Nat.gcd x.num.val.natAbs x.den.val.natAbs : Int)) ∧
        (if !t.signed then ((x.den.val.tdiv (Nat.gcd x.num.val.natAbs x.den.val.natAbs : Int)).natAbs : Int)
        else x.den.val.tdiv (Nat.gcd x.num.val.natAbs x.den.val.natAbs : Int)) ≤ t.max) := by
      rw [ha_eq, hb_eq]; exact ⟨x.num.property, x.den.property⟩
    obtain ⟨q, hq_ok, _, hq_num, hq_den, _, _, _⟩ :=
      (hspec.2.2.2 hg_nz hnot_negU hconv).1 (fun hlt => by rw [hb_eq] at hlt; exact absurd hlt (Int.not_lt.mpr hnorm.1))
    rw [hb_eq, if_neg (Int.not_lt.mpr hnorm.1), ha_eq] at hq_num
    rw [hb_eq, if_neg (Int.not_lt.mpr hnorm.1)] at hq_den
    change rationalBits t x.num x.den = .ok x; rw [hq_ok]
    congr 1
    ext
    · exact hq_num
    · exact hq_den
  exact ⟨hok, rfl, rfl, rfl, hc⟩

/-- 4. `integer_generic` (`rational-from-integer-generic`). -/
theorem integer_generic_aux {T : Type} (i : IntegerParameters T) (n : T) :
    let q := rationalFromIntegerGeneric unsafeRationalSameSource (fun _ => i.ops.one) n
    Canonical i q ∧ Represents i q (val i n) 1 := by
  cases i with | bits t =>
  unfold rationalFromIntegerGeneric Canonical Represents
  dsimp only [unsafeRationalSameSource_pair, rn, rd, val, IntegerParameters.ops, jintOps]
  have hone : (JInt.lit t 1).val = 1 := by cases t <;> decide
  have hcanon : 0 ≤ (JInt.lit t 1).val ∧ Nat.gcd n.val.natAbs (JInt.lit t 1).val.natAbs = 1 := by
    rw [hone]; exact ⟨by decide, Nat.gcd_one_right _⟩
  exact ⟨hcanon, hcanon, by rw [hone], fun _ => by rw [hone]; decide,
    fun h => absurd h (by decide)⟩

/-- 5. `unsafe_values` (`rational-unsafe-value-preservation`). -/
theorem unsafe_values_aux {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U) (n d : U) :
    let run := unsafeRationalTypeSource T (fun n => i.ops.fromInt (val j n))
      (fun n => i.ops.fromInt (val j n)) n d
    (FitsPair i (val j n) (val j d) → ∃ q, run = .ok q ∧ rn i q = val j n ∧ rd i q = val j d) ∧
    (¬ FitsPair i (val j n) (val j d) → IsInexact run) := by
  cases i with | bits t =>
  cases j with | bits s =>
  unfold unsafeRationalTypeSource FitsPair
  dsimp only [rn, rd, val, IntegerParameters.fits, IntegerParameters.ops, jintOps,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  refine ⟨fun ⟨hfn, hfd⟩ => ?_, fun hnot => ?_⟩
  · rw [convert_of_fits hfn, convert_of_fits hfd]
    exact ⟨⟨⟨n.val, hfn⟩, ⟨d.val, hfd⟩⟩, rfl, rfl, rfl⟩
  · by_cases hfn : t.min ≤ n.val ∧ n.val ≤ t.max
    · have hfd : ¬ (t.min ≤ d.val ∧ d.val ≤ t.max) := fun h => hnot ⟨hfn, h⟩
      rw [convert_of_fits hfn, convert_of_not_fits hfd]
      exact ⟨t.name, rfl⟩
    · rw [convert_of_not_fits hfn]
      exact ⟨t.name, rfl⟩

/-- 6. `promoted_components` (`rational-promotion-and-zero-error`). -/
theorem promoted_components_aux {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p) (n : T) (d : U) :
    (FitsPair p (val i n) (val j d) → ∃ q, unsafeRationalPromoteSource m.prom.promote n d = .ok q ∧
      rn p q = val i n ∧ rd p q = val j d) ∧
    (¬ FitsPair p (val i n) (val j d) → IsInexact (unsafeRationalPromoteSource m.prom.promote n d)) ∧
    (val i n = 0 → val j d = 0 → ctor p i j n d (inexactErrorCore "Rational") =
      .error (.argumentError ("invalid rational: zero(" ++ p.ops.typeName ++ ")//zero(" ++ p.ops.typeName ++ ")"))) := by
  cases m with
  | same i =>
    cases i with | bits t =>
    have hfit : FitsPair (.bits t) (val (.bits t) n) (val (.bits t) d) :=
      ⟨n.property, d.property⟩
    refine ⟨fun _ => ⟨⟨n, d⟩, rfl, rfl, rfl⟩,
      fun hnot => absurd hfit hnot,
      fun hn0 hd0 => ctorBits_zero_zero t t t n d hn0 hd0 _⟩
  | bits t s =>
    have hprom_eq : unsafeRationalPromoteSource (PromotionParameters.prom (.bits t s)).promote n d = (do
        let (n', d') ← (do
          let xp ← JInt.convert ((t.promote s).name) (t.promote s) n.val
          let yp ← JInt.convert ((t.promote s).name) (t.promote s) d.val
          pure (xp, yp))
        pure (unsafeRationalSameSource n' d')) := rfl
    rw [hprom_eq]
    unfold FitsPair
    dsimp only [rn, rd, val, IntegerParameters.fits, IntegerParameters.ops, jintOps,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    refine ⟨fun ⟨hfn, hfd⟩ => ?_, fun hnot => ?_,
      fun hn0 hd0 => ctorBits_zero_zero (t.promote s) t s n d hn0 hd0 _⟩
    · rw [convert_of_fits hfn, convert_of_fits hfd]
      exact ⟨⟨⟨n.val, hfn⟩, ⟨d.val, hfd⟩⟩, rfl, rfl, rfl⟩
    · by_cases hfn : (t.promote s).min ≤ n.val ∧ n.val ≤ (t.promote s).max
      · have hfd : ¬ ((t.promote s).min ≤ d.val ∧ d.val ≤ (t.promote s).max) := fun h => hnot ⟨hfn, h⟩
        rw [convert_of_fits hfn, convert_of_not_fits hfd]
        exact ⟨(t.promote s).name, rfl⟩
      · rw [convert_of_not_fits hfn]
        exact ⟨(t.promote s).name, rfl⟩


/-- 11. `unary_spec` (`rational-unary-predicates-exact`). -/
theorem unary_spec_aux {T : Type} (i : IntegerParameters T) (x : Rational T) (hx : Canonical i x) :
    (i.fits (-rn i x) → ∃ q, neg i x = .ok q ∧ rn i q = -rn i x ∧ rd i q = rd i x) ∧
    (¬ i.fits (-rn i x) → IsOverflow (neg i x)) ∧
    (i.fits (rn i x).natAbs → ExactResult i (absRatSource i.ops.checkedAbs x) (rn i x).natAbs (rd i x)) ∧
    (¬ i.fits (rn i x).natAbs → IsOverflow (absRatSource i.ops.checkedAbs x)) ∧
    Represents i (unaryPlusRatSource i.ops.uplus x) (rn i x) (rd i x) ∧
    signbitRatSource i.ops.signbit x = decide (rn i x < 0) ∧
    isIntegerRatSource i.ops.isone x = decide (rd i x > 0 ∧ rd i x ∣ rn i x) ∧
    isZeroRationalSource i.ops.iszero x = decide (rn i x = 0) ∧
    isOneRationalSource i.ops.isone x = decide (rn i x = rd i x) := by
  cases i with | bits t =>
  have hnorm : Normalized x := hx
  have hneg_parts : (IntegerParameters.fits (.bits t) (-rn (.bits t) x) →
      ∃ q, neg (.bits t) x = .ok q ∧ rn (.bits t) q = -rn (.bits t) x ∧ rd (.bits t) q = rd (.bits t) x) ∧
      (¬ IntegerParameters.fits (.bits t) (-rn (.bits t) x) → IsOverflow (neg (.bits t) x)) := by
    unfold neg
    dsimp only [rn, rd, val, IntegerParameters.fits, IntegerParameters.ops, jintOps]
    by_cases hs : t.signed = true
    · simp only [hs, ↓reduceDIte]
      have hmin_val : (JInt.typemin t).val = t.min := by cases t <;> decide
      have hmin_eq := max_lt_neg_min_of_signed hs
      have hx_prop := x.num.property
      by_cases hxmin : x.num.val = t.min
      · have hnot_fit : ¬ (t.min ≤ -x.num.val ∧ -x.num.val ≤ t.max) := by omega
        have heq : (x.num == JInt.typemin t) = true := by
          rw [beq_iff_eq]; exact Subtype.ext (hxmin.trans hmin_val.symm)
        refine ⟨fun hf => absurd hf hnot_fit, fun _ => ?_⟩
        unfold negBitSignedSource
        simp [heq, throwNumeratorTypeminSource, IsOverflow]
      · have hfit : t.min ≤ -x.num.val ∧ -x.num.val ≤ t.max := by omega
        have heq : (x.num == JInt.typemin t) = false := by
          rw [beq_eq_false_iff_ne]; intro h; apply hxmin; rw [h, hmin_val]
        refine ⟨fun _ => ?_, fun hn => absurd hfit hn⟩
        unfold negBitSignedSource
        simp only [heq, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure, unsafeRationalSameSource_pair]
        refine ⟨⟨-x.num, x.den⟩, rfl, ?_, rfl⟩
        change wrapInt t (-x.num.val) = -x.num.val
        exact wrapInt_of_inRange t _ hfit
    · simp only [hs, ↓reduceDIte]
      have hu : t.signed = false := Bool.eq_false_iff.mpr hs
      have hmin0 := min_eq_zero_of_unsigned hu
      have hx0 := nonneg_of_unsigned hu x.num
      have h0_val : (JInt.lit t 0).val = 0 := by cases t <;> decide
      simp only [negUnsignedSource, eq_eq x.num (JInt.lit t 0), h0_val]
      by_cases hnz : x.num.val = 0
      · have hfit : t.min ≤ -x.num.val ∧ -x.num.val ≤ t.max := by
          rw [hnz, Int.neg_zero]; exact ⟨min_le_zero t, zero_le_max t⟩
        rw [hnz] at hfit
        simp only [hnz, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure]
        exact ⟨fun _ => ⟨x, rfl, by omega, rfl⟩, fun hn => absurd hfit hn⟩
      · have hnot_fit : ¬ (t.min ≤ -x.num.val ∧ -x.num.val ≤ t.max) := by omega
        simp only [hnz, decide_false, Bool.not_false, ↓reduceIte, throwNegateUnsignedSource]
        exact ⟨fun hf => absurd hf hnot_fit, fun _ => ⟨_, rfl⟩⟩
  have habs_parts : (IntegerParameters.fits (.bits t) (rn (.bits t) x).natAbs →
      ExactResult (.bits t) (absRatSource (IntegerParameters.ops (.bits t)).checkedAbs x) (rn (.bits t) x).natAbs (rd (.bits t) x)) ∧
      (¬ IntegerParameters.fits (.bits t) (rn (.bits t) x).natAbs →
      IsOverflow (absRatSource (IntegerParameters.ops (.bits t)).checkedAbs x)) := by
    unfold absRatSource
    dsimp only [rn, rd, val, IntegerParameters.fits, IntegerParameters.ops, jintOps,
      JuliaLean.base.rational.checkedAbs]
    have habs := JuliaLean.Proofs.base.checked.absExact t x.num
    unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at habs
    have habs_eq : (if x.num.val < 0 then -x.num.val else x.num.val) = (x.num.val.natAbs : Int) := by omega
    rw [habs_eq] at habs
    by_cases hfit : t.min ≤ (x.num.val.natAbs : Int) ∧ (x.num.val.natAbs : Int) ≤ t.max
    · simp only [if_pos hfit] at habs
      obtain ⟨n', hn'_ok, hn'_val⟩ := habs
      simp only [hn'_ok, Bind.bind, Except.bind, Pure.pure, Except.pure, unsafeRationalSameSource_pair]
      refine ⟨fun _ => ⟨⟨n', x.den⟩, rfl, ?_⟩, fun hn => absurd hfit hn⟩
      unfold Represents Canonical
      dsimp only [rn, rd, val, IntegerParameters.ops, jintOps]
      have hcop : Nat.gcd n'.val.natAbs x.den.val.natAbs = 1 := by
        have : n'.val.natAbs = x.num.val.natAbs := by omega
        rw [this]; exact hnorm.2
      refine ⟨⟨hnorm.1, hcop⟩, by rw [hn'_val], fun hd_nz => by have := hnorm.1; omega, fun hd0 => ⟨hd0, ?_⟩⟩
      have hxn := (normalized_extremes_full hnorm).2 hd0
      rw [hn'_val, hxn.1]
    · simp only [if_neg hfit] at habs
      refine ⟨fun hf => absurd hf hfit, fun _ => ?_⟩
      cases hcall : JuliaLean.base.checked.checkedAbsBits x.num with
      | ok _ => rw [hcall] at habs; contradiction
      | error err =>
        rw [hcall] at habs
        cases err <;> first | contradiction | exact ⟨_, rfl⟩
  refine ⟨hneg_parts.1, hneg_parts.2, habs_parts.1, habs_parts.2, ?_, rfl, ?_, ?_, ?_⟩
  · unfold unaryPlusRatSource Represents Canonical
    dsimp only [rn, rd, val, IntegerParameters.ops, jintOps, unsafeRationalSameSource_pair]
    exact ⟨hnorm, rfl, fun hd_nz => by have := hnorm.1; omega, fun hd0 => ⟨hd0, rfl⟩⟩
  · unfold isIntegerRatSource
    dsimp only [IntegerParameters.ops, jintOps]
    rw [show (x.den.val == 1) = decide (x.den.val = 1) from rfl]
    apply decide_eq_decide.mpr
    dsimp only [rn, rd, val, IntegerParameters.ops, jintOps]
    constructor
    · intro hd1
      rw [hd1]
      exact ⟨by decide, Int.one_dvd _⟩
    · rintro ⟨hd_pos, hdvd⟩
      have hdvd_nat : x.den.val.natAbs ∣ x.num.val.natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
      have hd_gcd : x.den.val.natAbs ∣ Nat.gcd x.num.val.natAbs x.den.val.natAbs :=
        Nat.dvd_gcd hdvd_nat (Nat.dvd_refl _)
      rw [hnorm.2] at hd_gcd
      have : x.den.val.natAbs = 1 := Nat.eq_one_of_dvd_one hd_gcd
      omega
  · unfold isZeroRationalSource numeratorRationalSource
    dsimp only [IntegerParameters.ops, jintOps]
    rw [show (x.num.val == 0) = decide (x.num.val = 0) from rfl]
    apply decide_eq_decide.mpr
    dsimp only [rn, val, IntegerParameters.ops, jintOps]
    exact Iff.rfl
  · unfold isOneRationalSource isOneRationalMethod numeratorRationalSource denominatorRationalSource bwand Bind.bind Id.instMonad
    dsimp only [rn, rd, val, IntegerParameters.ops, jintOps]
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

/-- 12. `unsigned_negation` (`rational-unsigned-negation-overflow`). -/
theorem unsigned_negation_aux (t : IntTy) (hu : t.signed = false) (x : Rat t) (hx : Normalized x) :
    (x.num.val ≠ 0 → IsOverflow (neg (.bits t) x)) ∧
    (x.num.val = 0 → (do let y ← neg (.bits t) x; neg (.bits t) y) = .ok x ∧ x.den.val = 1) := by
  have h0_val : (JInt.lit t 0).val = 0 := by cases t <;> decide
  unfold neg
  simp only [hu, Bool.false_eq_true, ↓reduceDIte, negUnsignedSource, eq_eq x.num (JInt.lit t 0), h0_val]
  refine ⟨fun hnz => ?_, fun hz => ?_⟩
  · exact ⟨"cannot negate unsigned number", by simp [hnz, throwNegateUnsignedSource]⟩
  · have hd1 : x.den.val = 1 := (normalized_extremes_full hx).1 hz
    simp [hz, hd1, Bind.bind, Except.bind, Pure.pure, Except.pure, eq_eq, h0_val]



end Layer4
end JuliaLean.Proofs.base.rational
