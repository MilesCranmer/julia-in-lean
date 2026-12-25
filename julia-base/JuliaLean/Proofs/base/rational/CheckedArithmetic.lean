import JuliaLean.Proofs.base.rational.NativeConstructors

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

/-! ## Helper Lemmas for Arithmetic, Remainders, GCD/LCM, Power-of-Two, Extrema, Complex, and I/O -/

theorem den_fits_of_canonical {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p)
    (x : Rational T) (y : Rational U) (hx : Canonical i x) (hy : Canonical j y) :
    p.fits (rd i x) ∧ p.fits (rd j y) := by
  cases m with
  | same i =>
    cases i with | bits t =>
    exact ⟨x.den.property, y.den.property⟩
  | bits t s =>
    exact ⟨⟨Int.le_trans (min_le_zero (t.promote s)) hx.1,
            Int.le_trans x.den.property.2 (max_le_promote_left t s)⟩,
           ⟨Int.le_trans (min_le_zero (t.promote s)) hy.1,
            Int.le_trans y.den.property.2 (max_le_promote_right t s)⟩⟩

theorem promoteR_spec {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p)
    (x : Rational T) (y : Rational U) :
    (Converts i j p x y → ∃ xp yp, promoteR m x y = .ok (xp, yp) ∧
      rn p xp = rn i x ∧ rd p xp = rd i x ∧ rn p yp = rn j y ∧ rd p yp = rd j y) ∧
    (¬ Converts i j p x y → IsInexact (promoteR m x y)) := by
  cases i with | bits t =>
  cases j with | bits s =>
  cases p with | bits pt =>
  unfold promoteR convertRat convertRatSource Converts
  dsimp only [rn, rd, val, IntegerParameters.fits, IntegerParameters.ops, jintOps,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ => ?_, fun hnot => ?_⟩
  · rw [convert_of_fits h1, convert_of_fits h2, convert_of_fits h3, convert_of_fits h4]
    exact ⟨⟨⟨x.num.val, h1⟩, ⟨x.den.val, h2⟩⟩, ⟨⟨y.num.val, h3⟩, ⟨y.den.val, h4⟩⟩,
      rfl, rfl, rfl, rfl, rfl⟩
  · by_cases h1 : pt.min ≤ x.num.val ∧ x.num.val ≤ pt.max
    · by_cases h2 : pt.min ≤ x.den.val ∧ x.den.val ≤ pt.max
      · by_cases h3 : pt.min ≤ y.num.val ∧ y.num.val ≤ pt.max
        · have h4 : ¬ (pt.min ≤ y.den.val ∧ y.den.val ≤ pt.max) := fun h => hnot ⟨h1, h2, h3, h⟩
          rw [convert_of_fits h1, convert_of_fits h2, convert_of_fits h3, convert_of_not_fits h4]
          exact ⟨pt.name, rfl⟩
        · rw [convert_of_fits h1, convert_of_fits h2, convert_of_not_fits h3]
          exact ⟨pt.name, rfl⟩
      · rw [convert_of_fits h1, convert_of_not_fits h2]
        exact ⟨pt.name, rfl⟩
    · rw [convert_of_not_fits h1]
      exact ⟨pt.name, rfl⟩

theorem rational_pos_den_exact {T : Type} (p : IntegerParameters T) (n d : T)
    (hd : val p d > 0) :
    ExactResult p (rational p n d) (val p n) (val p d) := by
  cases p with | bits t =>
  change d.val > 0 at hd
  have hc := native_constructor_aux t n d
  unfold ConstructorContract FitsPair reduced at hc
  dsimp only [rn, rd, val, IntegerParameters.fits, IntegerParameters.ops, jintOps] at hc
  have hg_pos : 0 < Nat.gcd n.val.natAbs d.val.natAbs :=
    Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr (by omega))
  have hg_nz : Nat.gcd n.val.natAbs d.val.natAbs ≠ 0 := Nat.ne_of_gt hg_pos
  let g : Int := Nat.gcd n.val.natAbs d.val.natAbs
  have hg_int_pos : 0 < g := Int.natCast_pos.mpr hg_pos
  have hr1_fit : t.min ≤ n.val.tdiv g ∧ n.val.tdiv g ≤ t.max :=
    fits_between n (tdiv_between n.val g hg_int_pos)
  have hr2_fit : t.min ≤ d.val.tdiv g ∧ d.val.tdiv g ≤ t.max :=
    fits_between d (tdiv_between d.val g hg_int_pos)
  have hr2_pos : 0 < d.val.tdiv g := by
    have hdvd : Nat.gcd n.val.natAbs d.val.natAbs ∣ d.val.natAbs := Nat.gcd_dvd_right _ _
    have hpos_nat : 0 < d.val.natAbs / Nat.gcd n.val.natAbs d.val.natAbs :=
      Nat.div_gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr (by omega))
    have hnn : 0 ≤ d.val := by omega
    rw [Int.tdiv_eq_ediv_of_nonneg hnn]
    have hd_eq : d.val = (d.val.natAbs : Int) := (Int.natAbs_of_nonneg hnn).symm
    have hg_eq : g = (Nat.gcd n.val.natAbs d.val.natAbs : Int) := rfl
    rw [hd_eq, hg_eq, ← Int.natCast_ediv]
    exact Int.natCast_pos.mpr hpos_nat
  have hnot_negU : ¬ ((!t.signed) = true ∧ n.val ≠ 0 ∧ ((n.val < 0) ≠ (d.val < 0))) := by
    rintro ⟨hu, _, hne⟩
    have hu' : t.signed = false := by cases h : t.signed <;> simp_all
    have hn_nn := nonneg_of_unsigned hu' n
    have hd_nn : 0 ≤ d.val := by omega
    exact hne (propext ⟨fun h => absurd h (Int.not_lt.mpr hn_nn), fun h => absurd h (Int.not_lt.mpr hd_nn)⟩)
  have hconv : (t.min ≤ (if !t.signed then ((n.val.tdiv g).natAbs : Int) else n.val.tdiv g) ∧
      (if !t.signed then ((n.val.tdiv g).natAbs : Int) else n.val.tdiv g) ≤ t.max) ∧
      (t.min ≤ (if !t.signed then ((d.val.tdiv g).natAbs : Int) else d.val.tdiv g) ∧
      (if !t.signed then ((d.val.tdiv g).natAbs : Int) else d.val.tdiv g) ≤ t.max) := by
    by_cases hu : (!t.signed) = true
    · have hu' : t.signed = false := by cases h : t.signed <;> simp_all
      have hn_nn : 0 ≤ n.val.tdiv g := (tdiv_between n.val g hg_int_pos).1 (nonneg_of_unsigned hu' n) |>.1
      rw [if_pos hu, if_pos hu, Int.natAbs_of_nonneg hn_nn, Int.natAbs_of_nonneg (by omega)]
      exact ⟨hr1_fit, hr2_fit⟩
    · rw [if_neg hu, if_neg hu]
      exact ⟨hr1_fit, hr2_fit⟩
  exact (hc.2.2.2 hg_nz hnot_negU hconv).1 (fun hlt => by
    dsimp only [g] at hr2_pos; by_cases hu : (!t.signed) = true <;> simp [hu] at hlt <;> omega)

theorem represents_scale_pos {T : Type} {p : IntegerParameters T} {q : Rational T}
    {n d g : Int} (hg : 0 < g) (hrep : Represents p q n d) :
    Represents p q (n * g) (d * g) := by
  rcases hrep with ⟨hcan, hcross, hd_pos, hd0⟩
  refine ⟨hcan, ?_, fun hdg_nz => hd_pos fun hd_z => hdg_nz (by rw [hd_z, Int.zero_mul]),
    fun hdg0 => ?_⟩
  · calc rn p q * (d * g) = (rn p q * d) * g := by rw [← Int.mul_assoc]
      _ = (n * rd p q) * g := by rw [hcross]
      _ = (n * g) * rd p q := by rw [Int.mul_right_comm n (rd p q) g]
  · have hd_z : d = 0 := (Int.mul_eq_zero.mp hdg0).resolve_right (by omega)
    obtain ⟨hqd0, hsign⟩ := hd0 hd_z
    refine ⟨hqd0, ?_⟩
    rw [hsign]
    unfold intSign
    by_cases hn_lt : n < 0
    · have hng_lt : n * g < 0 := Int.mul_neg_of_neg_of_pos hn_lt hg
      simp [hn_lt, hng_lt]
    · by_cases hn_gt : n > 0
      · have hng_gt : n * g > 0 := Int.mul_pos hn_gt hg
        simp [hn_lt, hn_gt, hng_gt, show ¬ n * g < 0 by omega]
      · have hn0 : n = 0 := by omega
        simp [hn0]

theorem prom_promote_spec {T U P : Type} {i : IntegerParameters T} {j : IntegerParameters U}
    {p : IntegerParameters P} (m : PromotionParameters i j p) (a : T) (b : U) :
    (FitsPair p (val i a) (val j b) →
      ∃ pa pb, m.prom.promote a b = .ok (pa, pb) ∧ val p pa = val i a ∧ val p pb = val j b) ∧
    (¬ FitsPair p (val i a) (val j b) → IsInexact (m.prom.promote a b)) := by
  cases m with
  | same i =>
    cases i with | bits t =>
    have hf : FitsPair (.bits t) (val (.bits t) a) (val (.bits t) b) := ⟨a.property, b.property⟩
    exact ⟨fun _ => ⟨a, b, rfl, rfl, rfl⟩, fun hn => absurd hf hn⟩
  | bits t s =>
    have hprom_eq : (PromotionParameters.prom (.bits t s)).promote a b = (do
        let xp ← JInt.convert ((t.promote s).name) (t.promote s) a.val
        let yp ← JInt.convert ((t.promote s).name) (t.promote s) b.val
        pure (xp, yp)) := rfl
    rw [hprom_eq]
    unfold FitsPair
    dsimp only [val, IntegerParameters.fits, IntegerParameters.ops, jintOps,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    refine ⟨fun ⟨hfa, hfb⟩ => ?_, fun hnot => ?_⟩
    · rw [convert_of_fits hfa, convert_of_fits hfb]
      exact ⟨⟨a.val, hfa⟩, ⟨b.val, hfb⟩, rfl, rfl, rfl⟩
    · by_cases hfa : (t.promote s).min ≤ a.val ∧ a.val ≤ (t.promote s).max
      · have hfb : ¬ ((t.promote s).min ≤ b.val ∧ b.val ≤ (t.promote s).max) := fun h => hnot ⟨hfa, h⟩
        rw [convert_of_fits hfa, convert_of_not_fits hfb]
        exact ⟨(t.promote s).name, rfl⟩
      · rw [convert_of_not_fits hfa]
        exact ⟨(t.promote s).name, rfl⟩

theorem prom_checkedMulXP_spec {T U P : Type} {i : IntegerParameters T} {j : IntegerParameters U}
    {p : IntegerParameters P} (m : PromotionParameters i j p) (a : T) (v : P)
    (ha : p.fits (val i a)) :
    (p.fits (val i a * val p v) →
      ∃ r, m.prom.checkedMulXP a v = .ok r ∧ val p r = val i a * val p v) ∧
    (¬ p.fits (val i a * val p v) → IsOverflow (m.prom.checkedMulXP a v)) := by
  cases m with
  | same i =>
    cases i with | bits t =>
    have hmul := JuliaLean.Proofs.base.checked.mulExact t a v
    unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at hmul
    by_cases hf : t.min ≤ a.val * v.val ∧ a.val * v.val ≤ t.max
    · simp only [if_pos hf] at hmul
      exact ⟨fun _ => hmul, fun hn => absurd hf hn⟩
    · simp only [if_neg hf] at hmul
      refine ⟨fun h => absurd h hf, fun _ => ?_⟩
      unfold PromotionParameters.prom samePromoteOps
      dsimp only [IntegerParameters.ops, jintOps, JuliaLean.base.rational.checkedMul]
      cases hcall : JuliaLean.base.checked.checkedMulBits a v with
      | ok _ => rw [hcall] at hmul; contradiction
      | error err =>
        rw [hcall] at hmul; cases err <;> first | contradiction | exact ⟨_, rfl⟩
  | bits t s =>
    let pt := t.promote s
    have hmul := JuliaLean.Proofs.base.checked.mulExact pt ⟨a.val, ha⟩ v
    unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at hmul
    unfold PromotionParameters.prom jintPromoteOps JuliaLean.base.rational.checkedMul
    dsimp only [val, IntegerParameters.fits, IntegerParameters.ops, jintOps]
    change (t.promote s).min ≤ a.val ∧ a.val ≤ (t.promote s).max at ha
    rw [convert_of_fits ha]
    dsimp only [Bind.bind, Except.bind]
    by_cases hf : pt.min ≤ a.val * v.val ∧ a.val * v.val ≤ pt.max
    · simp only [if_pos hf] at hmul
      exact ⟨fun _ => hmul, fun hn => absurd hf hn⟩
    · simp only [if_neg hf] at hmul
      refine ⟨fun h => absurd h hf, fun _ => ?_⟩
      cases hcall : JuliaLean.base.checked.checkedMulBits ⟨a.val, ha⟩ v with
      | ok _ => rw [hcall] at hmul; contradiction
      | error err =>
        rw [hcall] at hmul; cases err <;> first | contradiction | exact ⟨_, rfl⟩

theorem prom_checkedMulYP_spec {T U P : Type} {i : IntegerParameters T} {j : IntegerParameters U}
    {p : IntegerParameters P} (m : PromotionParameters i j p) (b : U) (v : P)
    (hb : p.fits (val j b)) :
    (p.fits (val j b * val p v) →
      ∃ r, m.prom.checkedMulYP b v = .ok r ∧ val p r = val j b * val p v) ∧
    (¬ p.fits (val j b * val p v) → IsOverflow (m.prom.checkedMulYP b v)) := by
  cases m with
  | same i =>
    cases i with | bits t =>
    have hmul := JuliaLean.Proofs.base.checked.mulExact t b v
    unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at hmul
    by_cases hf : t.min ≤ b.val * v.val ∧ b.val * v.val ≤ t.max
    · simp only [if_pos hf] at hmul
      exact ⟨fun _ => hmul, fun hn => absurd hf hn⟩
    · simp only [if_neg hf] at hmul
      refine ⟨fun h => absurd h hf, fun _ => ?_⟩
      unfold PromotionParameters.prom samePromoteOps
      dsimp only [IntegerParameters.ops, jintOps, JuliaLean.base.rational.checkedMul]
      cases hcall : JuliaLean.base.checked.checkedMulBits b v with
      | ok _ => rw [hcall] at hmul; contradiction
      | error err =>
        rw [hcall] at hmul; cases err <;> first | contradiction | exact ⟨_, rfl⟩
  | bits t s =>
    let pt := t.promote s
    have hw : (JInt.wrap pt b.val) = ⟨b.val, hb⟩ :=
      Subtype.ext (wrapInt_of_inRange pt b.val hb)
    have hmul := JuliaLean.Proofs.base.checked.mulExact pt ⟨b.val, hb⟩ v
    unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at hmul
    unfold PromotionParameters.prom jintPromoteOps JuliaLean.base.rational.checkedMul
    dsimp only [val, IntegerParameters.fits, IntegerParameters.ops, jintOps]
    rw [hw]
    by_cases hf : pt.min ≤ b.val * v.val ∧ b.val * v.val ≤ pt.max
    · simp only [if_pos hf] at hmul
      exact ⟨fun _ => hmul, fun hn => absurd hf hn⟩
    · simp only [if_neg hf] at hmul
      refine ⟨fun h => absurd h hf, fun _ => ?_⟩
      cases hcall : JuliaLean.base.checked.checkedMulBits ⟨b.val, hb⟩ v with
      | ok _ => rw [hcall] at hmul; contradiction
      | error err =>
        rw [hcall] at hmul; cases err <;> first | contradiction | exact ⟨_, rfl⟩

theorem prom_checkedMulPY_spec {T U P : Type} {i : IntegerParameters T} {j : IntegerParameters U}
    {p : IntegerParameters P} (m : PromotionParameters i j p) (v : P) (b : U)
    (hb : p.fits (val j b)) :
    (p.fits (val p v * val j b) →
      ∃ r, m.prom.checkedMulPY v b = .ok r ∧ val p r = val p v * val j b) ∧
    (¬ p.fits (val p v * val j b) → IsOverflow (m.prom.checkedMulPY v b)) := by
  cases m with
  | same i =>
    cases i with | bits t =>
    have hmul := JuliaLean.Proofs.base.checked.mulExact t v b
    unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at hmul
    by_cases hf : t.min ≤ v.val * b.val ∧ v.val * b.val ≤ t.max
    · simp only [if_pos hf] at hmul
      exact ⟨fun _ => hmul, fun hn => absurd hf hn⟩
    · simp only [if_neg hf] at hmul
      refine ⟨fun h => absurd h hf, fun _ => ?_⟩
      unfold PromotionParameters.prom samePromoteOps
      dsimp only [IntegerParameters.ops, jintOps, JuliaLean.base.rational.checkedMul]
      cases hcall : JuliaLean.base.checked.checkedMulBits v b with
      | ok _ => rw [hcall] at hmul; contradiction
      | error err =>
        rw [hcall] at hmul; cases err <;> first | contradiction | exact ⟨_, rfl⟩
  | bits t s =>
    let pt := t.promote s
    have hw : (JInt.wrap pt b.val) = ⟨b.val, hb⟩ :=
      Subtype.ext (wrapInt_of_inRange pt b.val hb)
    have hmul := JuliaLean.Proofs.base.checked.mulExact pt v ⟨b.val, hb⟩
    unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at hmul
    unfold PromotionParameters.prom jintPromoteOps JuliaLean.base.rational.checkedMul
    dsimp only [val, IntegerParameters.fits, IntegerParameters.ops, jintOps]
    rw [hw]
    by_cases hf : pt.min ≤ v.val * b.val ∧ v.val * b.val ≤ pt.max
    · simp only [if_pos hf] at hmul
      exact ⟨fun _ => hmul, fun hn => absurd hf hn⟩
    · simp only [if_neg hf] at hmul
      refine ⟨fun h => absurd h hf, fun _ => ?_⟩
      cases hcall : JuliaLean.base.checked.checkedMulBits v ⟨b.val, hb⟩ with
      | ok _ => rw [hcall] at hmul; contradiction
      | error err =>
        rw [hcall] at hmul; cases err <;> first | contradiction | exact ⟨_, rfl⟩

theorem prom_checkedMulXY_spec {T U P : Type} {i : IntegerParameters T} {j : IntegerParameters U}
    {p : IntegerParameters P} (m : PromotionParameters i j p) (a : T) (b : U) :
    (¬ FitsPair p (val i a) (val j b) → IsInexact (m.prom.checkedMulXY a b)) ∧
    (FitsPair p (val i a) (val j b) →
      (p.fits (val i a * val j b) →
        ∃ r, m.prom.checkedMulXY a b = .ok r ∧ val p r = val i a * val j b) ∧
      (¬ p.fits (val i a * val j b) → IsOverflow (m.prom.checkedMulXY a b))) := by
  cases m with
  | same i =>
    cases i with | bits t =>
    have hfp : FitsPair (.bits t) (val (.bits t) a) (val (.bits t) b) := ⟨a.property, b.property⟩
    have hmul := JuliaLean.Proofs.base.checked.mulExact t a b
    unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at hmul
    refine ⟨fun hn => absurd hfp hn, fun _ => ?_⟩
    by_cases hf : t.min ≤ a.val * b.val ∧ a.val * b.val ≤ t.max
    · simp only [if_pos hf] at hmul
      exact ⟨fun _ => hmul, fun hn => absurd hf hn⟩
    · simp only [if_neg hf] at hmul
      refine ⟨fun h => absurd h hf, fun _ => ?_⟩
      unfold PromotionParameters.prom samePromoteOps
      dsimp only [IntegerParameters.ops, jintOps, JuliaLean.base.rational.checkedMul]
      cases hcall : JuliaLean.base.checked.checkedMulBits a b with
      | ok _ => rw [hcall] at hmul; contradiction
      | error err =>
        rw [hcall] at hmul; cases err <;> first | contradiction | exact ⟨_, rfl⟩
  | bits t s =>
    let pt := t.promote s
    have hmul_eq : (PromotionParameters.prom (.bits t s)).checkedMulXY a b = (do
        let (xp, yp) ← (do
          let xp ← JInt.convert (pt.name) pt a.val
          let yp ← JInt.convert (pt.name) pt b.val
          pure (xp, yp))
        JuliaLean.base.checked.checkedMulBits xp yp) := rfl
    rw [hmul_eq]
    unfold FitsPair
    dsimp only [val, IntegerParameters.fits, IntegerParameters.ops, jintOps,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    refine ⟨fun hnot => ?_, fun ⟨hfa, hfb⟩ => ?_⟩
    · by_cases hfa : pt.min ≤ a.val ∧ a.val ≤ pt.max
      · have hfb : ¬ (pt.min ≤ b.val ∧ b.val ≤ pt.max) := fun h => hnot ⟨hfa, h⟩
        rw [convert_of_fits hfa, convert_of_not_fits hfb]
        exact ⟨pt.name, rfl⟩
      · rw [convert_of_not_fits hfa]
        exact ⟨pt.name, rfl⟩
    · rw [convert_of_fits hfa, convert_of_fits hfb]
      dsimp only
      have hmul := JuliaLean.Proofs.base.checked.mulExact pt ⟨a.val, hfa⟩ ⟨b.val, hfb⟩
      unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at hmul
      by_cases hf : pt.min ≤ a.val * b.val ∧ a.val * b.val ≤ pt.max
      · simp only [if_pos hf] at hmul
        exact ⟨fun _ => hmul, fun hn => absurd hf hn⟩
      · simp only [if_neg hf] at hmul
        refine ⟨fun h => absurd h hf, fun _ => ?_⟩
        cases hcall : JuliaLean.base.checked.checkedMulBits ⟨a.val, hfa⟩ ⟨b.val, hfb⟩ with
        | ok _ => rw [hcall] at hmul; contradiction
        | error err =>
          rw [hcall] at hmul; cases err <;> first | contradiction | exact ⟨_, rfl⟩

/-! ## 34. `power_of_two` (`rational-power-of-two`) -/

theorem power_of_two_aux (t : IntTy) (q : Rat t) (hq : Normalized q) :
    isPow2RatSource JuliaLean.base.intfuncs.ispow2Bits q = true ↔
      (∃ k : Nat, q.num.val = (2 : Int)^k ∧ q.den.val = 1) ∨
      (∃ k : Nat, q.den.val = (2 : Int)^k ∧ q.num.val = 1) := by
  unfold isPow2RatSource
  have hn := JuliaLean.Proofs.base.intfuncs.isPowerTwoExact_proven.1 t q.num
  have hd := JuliaLean.Proofs.base.intfuncs.isPowerTwoExact_proven.1 t q.den
  have hbwand : bwand (JuliaLean.base.intfuncs.ispow2Bits q.num) (JuliaLean.base.intfuncs.ispow2Bits q.den) = true ↔
      JuliaLean.base.intfuncs.ispow2Bits q.num = true ∧ JuliaLean.base.intfuncs.ispow2Bits q.den = true := by
    unfold bwand
    cases JuliaLean.base.intfuncs.ispow2Bits q.num <;> cases JuliaLean.base.intfuncs.ispow2Bits q.den <;> decide
  rw [hbwand, hn, hd]
  constructor
  · rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
    by_cases h2 : k2 = 0
    · left; refine ⟨k1, hk1, ?_⟩; rw [hk2, h2]; rfl
    · right; refine ⟨k2, hk2, ?_⟩
      have h1 : k1 = 0 := Decidable.byContradiction fun h1 => by
        obtain ⟨m1, rfl⟩ : ∃ m1, k1 = m1 + 1 := ⟨k1 - 1, by omega⟩
        obtain ⟨m2, rfl⟩ : ∃ m2, k2 = m2 + 1 := ⟨k2 - 1, by omega⟩
        have hpow2_abs : ∀ k : Nat, ((2 : Int) ^ k).natAbs = 2 ^ k := fun k => by
          induction k with
          | zero => rfl
          | succ k ih => rw [Int.pow_succ, Nat.pow_succ, Int.natAbs_mul, ih]; rfl
        have hn_abs : q.num.val.natAbs = 2 ^ (m1 + 1) := by rw [hk1, hpow2_abs]
        have hd_abs : q.den.val.natAbs = 2 ^ (m2 + 1) := by rw [hk2, hpow2_abs]
        have hdvd1 : 2 ∣ q.num.val.natAbs := by rw [hn_abs, Nat.pow_succ]; exact ⟨2 ^ m1, Nat.mul_comm _ _⟩
        have hdvd2 : 2 ∣ q.den.val.natAbs := by rw [hd_abs, Nat.pow_succ]; exact ⟨2 ^ m2, Nat.mul_comm _ _⟩
        have hdvd_g : 2 ∣ Nat.gcd q.num.val.natAbs q.den.val.natAbs := Nat.dvd_gcd hdvd1 hdvd2
        rw [hq.2] at hdvd_g
        omega
      rw [hk1, h1]; rfl
  · rintro (⟨k, hk, hd1⟩ | ⟨k, hk, hn1⟩)
    · exact ⟨⟨k, hk⟩, ⟨0, hd1⟩⟩
    · exact ⟨⟨0, hn1⟩, ⟨k, hk⟩⟩

/-! ## 36. `extrema_bounds` (`rational-sign-and-extrema`) -/

theorem extrema_bounds_aux (t : IntTy) (q : Rat t) (hq : Normalized q) :
    let lo := if t.signed then typeminSignedRatSource (JInt t) (JInt.lit t 1) (JInt.lit t 0)
        JuliaLean.base.int.neg else typeminOtherRatSource (JInt t) (JInt.lit t 0) (JInt.lit t 1)
    let hi := typemaxRatSource (JInt t) (JInt.lit t 1) (JInt.lit t 0)
    Normalized lo ∧ Normalized hi ∧
    compareExtended lo.num.val lo.den.val q.num.val q.den.val ≤ 0 ∧
    compareExtended q.num.val q.den.val hi.num.val hi.den.val ≤ 0 := by
  intro lo hi
  have h0 : (JInt.lit t 0).val = 0 := by cases t <;> decide
  have h1 : (JInt.lit t 1).val = 1 := by cases t <;> decide
  have hhi_norm : Normalized hi := by
    unfold hi typemaxRatSource Normalized
    dsimp only [unsafeRationalTypeSource_id]
    rw [h0, h1]; decide
  have hhi_cmp : compareExtended q.num.val q.den.val hi.num.val hi.den.val ≤ 0 := by
    unfold hi typemaxRatSource compareExtended intCmp intSign
    simp only [unsafeRationalTypeSource_id, h0, h1]
    by_cases hqd0 : q.den.val = 0
    · have hqn := (normalized_extremes_full hq).2 hqd0
      rcases hqn.2 with hqn1 | hqn1 <;> simp [hqd0, hqn1]
    · simp [hqd0]
  by_cases hs : t.signed = true
  · have hneg1 : (JuliaLean.base.int.neg (JInt.lit t 1)).val = -1 := by
      cases t <;> simp_all [IntTy.signed] <;> decide
    have hlo_norm : Normalized lo := by
      unfold lo typeminSignedRatSource Normalized
      simp only [hs, ↓reduceIte, unsafeRationalTypeSource_id, h0, hneg1]
      decide
    have hlo_cmp : compareExtended lo.num.val lo.den.val q.num.val q.den.val ≤ 0 := by
      unfold lo typeminSignedRatSource compareExtended intCmp intSign
      simp only [hs, ↓reduceIte, unsafeRationalTypeSource_id, h0, hneg1]
      by_cases hqd0 : q.den.val = 0
      · have hqn := (normalized_extremes_full hq).2 hqd0
        rcases hqn.2 with hqn1 | hqn1 <;> simp [hqd0, hqn1]
      · simp [hqd0]
    exact ⟨hlo_norm, hhi_norm, hlo_cmp, hhi_cmp⟩
  · have hu : t.signed = false := Bool.eq_false_iff.mpr hs
    have hlo_norm : Normalized lo := by
      unfold lo typeminOtherRatSource Normalized
      simp only [hu, Bool.false_eq_true, ↓reduceIte, unsafeRationalTypeSource_id, h0, h1]
      decide
    have hlo_cmp : compareExtended lo.num.val lo.den.val q.num.val q.den.val ≤ 0 := by
      unfold lo typeminOtherRatSource compareExtended intCmp intSign
      simp only [hu, Bool.false_eq_true, ↓reduceIte, unsafeRationalTypeSource_id, h0, h1]
      have hqn_nn : 0 ≤ q.num.val := nonneg_of_unsigned hu q.num
      by_cases hqd0 : q.den.val = 0
      · have hqn := (normalized_extremes_full hq).2 hqd0
        rcases hqn.2 with hqn1 | hqn1
        · simp [hqd0, hqn1]
        · omega
      · have h1_nz : (1 : Int) ≠ 0 := by decide
        rw [if_neg h1_nz, if_neg hqd0]
        by_cases hpos : 0 < q.num.val <;> simp [hpos, show ¬ q.num.val < 0 by omega]
    exact ⟨hlo_norm, hhi_norm, hlo_cmp, hhi_cmp⟩

/-! ## 37. `integer_rational_exact` (`rational-mixed-integer-division`) -/

private theorem prom_opsP_sign_neg {T U P : Type} {i : IntegerParameters T} {j : IntegerParameters U}
    (p : IntegerParameters P) (m : PromotionParameters i j p) :
    m.prom.opsP.signbit = p.ops.signbit ∧ m.prom.opsP.checkedNeg = p.ops.checkedNeg := by
  cases m with
  | same i => cases i <;> exact ⟨rfl, rfl⟩
  | bits _ _ => exact ⟨rfl, rfl⟩

theorem integer_rational_exact_aux {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p) (k : T) (y : Rational U)
    (hy : Canonical j y) :
    let gn : Int := Nat.gcd (val i k).natAbs (rn j y).natAbs
    let a := (val i k).tdiv gn * rd j y
    let b := (rn j y).tdiv gn
    let cv := p.fits (val i k) ∧ p.fits (rn j y) ∧ p.fits (rd j y)
    let safe := p.fits a ∧ (b < 0 → FitsPair p (-a) (-b))
    let run := divIntRatSource m.prom (dg p p) k y
    (¬ cv → IsInexact run) ∧
    (cv → gn = 0 → run = .error .divideError) ∧
    (cv → gn ≠ 0 → safe → ExactResult p run (val i k*rd j y) (rn j y)) ∧
    (cv → gn ≠ 0 → ¬ safe → IsOverflow run) := by
  intro gn a b cv safe run
  have hyd_fit : p.fits (rd j y) := by
    cases m with
    | same i => cases i with | bits t => exact y.den.property
    | bits t s =>
      exact ⟨Int.le_trans (min_le_zero (t.promote s)) hy.1,
             Int.le_trans y.den.property.2 (max_le_promote_right t s)⟩
  have hprom := prom_promote_spec m k y.num
  unfold run divIntRatSource
  refine ⟨fun hnot_cv => ?_, fun hcv hgn0 => ?_, fun hcv hgn_nz hsafe => ?_, fun hcv hgn_nz hnot_safe => ?_⟩
  · have hnot_fp : ¬ FitsPair p (val i k) (rn j y) := fun ⟨h1, h2⟩ => hnot_cv ⟨h1, h2, hyd_fit⟩
    obtain ⟨msg, herr⟩ := hprom.2 hnot_fp
    simp [herr, Bind.bind, Except.bind, IsInexact]
  · obtain ⟨kp, ynp, hok_p, hkp_v, hynp_v⟩ := hprom.1 ⟨hcv.1, hcv.2.1⟩
    simp only [hok_p, Bind.bind, Except.bind]
    cases p with | bits pt =>
    change kp.val = val i k at hkp_v
    change ynp.val = rn j y at hynp_v
    have hg_eq : (Nat.gcd kp.val.natAbs ynp.val.natAbs : Int) = gn := by
      dsimp [gn]; rw [hkp_v, hynp_v]
    have hdg_eq : dg (.bits pt) (.bits pt) = dgBits := rfl
    rw [hdg_eq, (dgBits_spec kp ynp).1 (hg_eq.trans hgn0)]
  · obtain ⟨kp, ynp, hok_p, hkp_v, hynp_v⟩ := hprom.1 ⟨hcv.1, hcv.2.1⟩
    simp only [hok_p, Bind.bind, Except.bind]
    cases p with | bits pt =>
    change kp.val = val i k at hkp_v
    change ynp.val = rn j y at hynp_v
    have hg_eq : (Nat.gcd kp.val.natAbs ynp.val.natAbs : Int) = gn := by
      dsimp [gn]; rw [hkp_v, hynp_v]
    obtain ⟨xn, yn, hok_dg, hxn_v, hyn_v, hxn_abs, hyn_abs, hcop, hmul_xn, hmul_yn, _, hsign_xn, _⟩ :=
      (dgBits_spec kp ynp).2 (by dsimp; rw [hg_eq]; exact hgn_nz)
    rw [hg_eq] at hxn_v hyn_v hmul_xn hmul_yn
    rw [hkp_v] at hxn_v hmul_xn
    rw [hynp_v] at hyn_v hmul_yn
    have hdg_eq : dg (.bits pt) (.bits pt) = dgBits := rfl
    rw [hdg_eq, hok_dg]
    dsimp only [Bind.bind, Except.bind]
    have hmul_py := (prom_checkedMulPY_spec m xn y.den hyd_fit).1 (by
      change (IntegerParameters.bits pt).fits (xn.val * val j y.den)
      rw [hxn_v]; exact hsafe.1)
    obtain ⟨numP, hnumP_ok, hnumP_val⟩ := hmul_py
    rw [hnumP_ok]
    dsimp only [checkedDenSameSource]
    have hops_sign : m.prom.opsP.signbit = (jintOps pt).signbit := (prom_opsP_sign_neg (.bits pt) m).1
    have hops_neg : m.prom.opsP.checkedNeg = (jintOps pt).checkedNeg := (prom_opsP_sign_neg (.bits pt) m).2
    have hcd := checkedDenBits_spec m.prom.opsP hops_sign hops_neg numP yn
    have hnum_a : numP.val = a := by
      change val (.bits pt) numP = a; rw [hnumP_val]; change xn.val * rd j y = a; rw [hxn_v]
    have hyn_b : yn.val = b := hyn_v
    have hcop_ab : Nat.gcd a.natAbs b.natAbs = 1 := by
      dsimp [a, b]
      rw [Int.natAbs_mul, ← hxn_v, ← hyn_v]
      have hcop_yd_yn : Nat.Coprime (rd j y).natAbs yn.val.natAbs :=
        Nat.Coprime.coprime_dvd_right
          (by rw [hyn_abs, show ynp.val.natAbs = (rn j y).natAbs by rw [← hynp_v]]
              exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
          (Nat.Coprime.symm hy.2)
      exact Nat.Coprime.mul_left hcop hcop_yd_yn
    have hcross_ab : a * rn j y = (val i k * rd j y) * b := by
      dsimp [a, b]
      rw [← hxn_v, ← hyn_v]
      calc (xn.val * rd j y) * rn j y = xn.val * rd j y * (yn.val * gn) := by rw [hmul_yn]
        _ = (xn.val * gn) * rd j y * yn.val := by
            rw [← Int.mul_assoc, Int.mul_right_comm (xn.val * rd j y) yn.val gn,
                Int.mul_right_comm xn.val (rd j y) gn]
        _ = (val i k * rd j y) * yn.val := by rw [hmul_xn]
    by_cases hb_lt : b < 0
    · obtain ⟨hfa_neg, hfb_neg⟩ := hsafe.2 hb_lt
      rw [hnum_a, hyn_b] at hcd
      obtain ⟨q, hq_ok, hq_den_pos, hq_num, hq_den⟩ := hcd.2.1 hb_lt hfb_neg hfa_neg
      refine ⟨q, hq_ok, ⟨⟨Int.le_of_lt hq_den_pos, ?_⟩, ?_, fun _ => hq_den_pos, fun h => ?_⟩⟩
      · change Nat.gcd q.num.val.natAbs q.den.val.natAbs = 1
        rw [hq_num, hq_den, Int.natAbs_neg, Int.natAbs_neg]; exact hcop_ab
      · change q.num.val * rn j y = (val i k * rd j y) * q.den.val
        rw [hq_num, hq_den, Int.neg_mul, Int.mul_neg, hcross_ab]
      · have : b = 0 := by dsimp [b]; rw [h, Int.zero_tdiv]
        omega
    · have hb_nn : 0 ≤ yn.val := by rw [hyn_b]; omega
      have hq_ok := hcd.1 hb_nn
      refine ⟨⟨numP, yn⟩, hq_ok, ⟨⟨hb_nn, ?_⟩, ?_, fun hyn_nz => ?_, fun hyn0 => ?_⟩⟩
      · change Nat.gcd numP.val.natAbs yn.val.natAbs = 1
        rw [hnum_a, hyn_b]; exact hcop_ab
      · change numP.val * rn j y = (val i k * rd j y) * yn.val
        rw [hnum_a, hyn_b]; exact hcross_ab
      · change 0 < yn.val
        have : yn.val ≠ 0 := fun h0 => by rw [h0, Int.zero_mul] at hmul_yn; exact hyn_nz hmul_yn.symm
        omega
      · have hb0 : yn.val = 0 := by rw [hyn_b]; dsimp [b]; rw [hyn0, Int.zero_tdiv]
        refine ⟨hb0, ?_⟩
        rw [hxn_v, hkp_v] at hsign_xn
        have hyd_pos : 0 < rd j y := by
          cases j with | bits s =>
          change y.num.val = 0 at hyn0
          change 0 < y.den.val
          have hnorm_y : Normalized y := hy
          have := hnorm_y.1
          have hne0 : y.den.val ≠ 0 := fun hd0 => by
            have hyn_ext := (normalized_extremes_full hnorm_y).2 hd0
            rw [hyn0] at hyn_ext; omega
          omega
        change intSign numP.val = intSign (val i k * rd j y)
        rw [hnum_a]
        dsimp [a]
        unfold intSign at hsign_xn ⊢
        by_cases h1 : (val i k).tdiv gn < 0
        · have hk_lt : val i k < 0 := by split at hsign_xn <;> split at hsign_xn <;> omega
          have hp1 : (val i k).tdiv gn * rd j y < 0 := Int.mul_neg_of_neg_of_pos h1 hyd_pos
          have hp2 : val i k * rd j y < 0 := Int.mul_neg_of_neg_of_pos hk_lt hyd_pos
          simp [hp1, hp2]
        · by_cases h2 : (val i k).tdiv gn > 0
          · have hk_gt : val i k > 0 := by split at hsign_xn <;> split at hsign_xn <;> omega
            have hp1 : (val i k).tdiv gn * rd j y > 0 := Int.mul_pos h2 hyd_pos
            have hp2 : val i k * rd j y > 0 := Int.mul_pos hk_gt hyd_pos
            simp [hp1, hp2, show ¬ (val i k).tdiv gn * rd j y < 0 by omega,
              show ¬ val i k * rd j y < 0 by omega]
          · have hq0 : (val i k).tdiv gn = 0 := by omega
            have hk0 : val i k = 0 := by split at hsign_xn <;> split at hsign_xn <;> omega
            simp [hk0]
  · obtain ⟨kp, ynp, hok_p, hkp_v, hynp_v⟩ := hprom.1 ⟨hcv.1, hcv.2.1⟩
    simp only [hok_p, Bind.bind, Except.bind]
    cases p with | bits pt =>
    change kp.val = val i k at hkp_v
    change ynp.val = rn j y at hynp_v
    have hg_eq : (Nat.gcd kp.val.natAbs ynp.val.natAbs : Int) = gn := by
      dsimp [gn]; rw [hkp_v, hynp_v]
    obtain ⟨xn, yn, hok_dg, hxn_v, hyn_v, _, _, _, _, _, _, _, _⟩ :=
      (dgBits_spec kp ynp).2 (by dsimp; rw [hg_eq]; exact hgn_nz)
    rw [hg_eq, hkp_v] at hxn_v
    rw [hg_eq, hynp_v] at hyn_v
    have hdg_eq : dg (.bits pt) (.bits pt) = dgBits := rfl
    rw [hdg_eq, hok_dg]
    dsimp only [Bind.bind, Except.bind]
    by_cases hfa : (IntegerParameters.bits pt).fits a
    · obtain ⟨numP, hnumP_ok, hnumP_val⟩ := (prom_checkedMulPY_spec m xn y.den hyd_fit).1 (by
        change (IntegerParameters.bits pt).fits (xn.val * val j y.den)
        rw [hxn_v]; exact hfa)
      rw [hnumP_ok]
      dsimp only [checkedDenSameSource]
      have hops_sign : m.prom.opsP.signbit = (jintOps pt).signbit := (prom_opsP_sign_neg (.bits pt) m).1
      have hops_neg : m.prom.opsP.checkedNeg = (jintOps pt).checkedNeg := (prom_opsP_sign_neg (.bits pt) m).2
      have hcd := checkedDenBits_spec m.prom.opsP hops_sign hops_neg numP yn
      have hnum_a : numP.val = a := by
        change val (.bits pt) numP = a; rw [hnumP_val]; change xn.val * rd j y = a; rw [hxn_v]
      rw [hnum_a, hyn_v] at hcd
      have hb_lt : b < 0 := Decidable.byContradiction fun hge =>
        hnot_safe ⟨hfa, fun hlt => absurd hlt hge⟩
      apply hcd.2.2 hb_lt
      by_cases hfb_neg : pt.min ≤ -b ∧ -b ≤ pt.max
      · exact Or.inr fun hfa_neg => hnot_safe ⟨hfa, fun _ => ⟨hfa_neg, hfb_neg⟩⟩
      · exact Or.inl hfb_neg
    · obtain ⟨msg, herr_mul⟩ := (prom_checkedMulPY_spec m xn y.den hyd_fit).2 (by
        change ¬ (IntegerParameters.bits pt).fits (xn.val * val j y.den)
        rw [hxn_v]; exact hfa)
      rw [herr_mul]
      exact ⟨msg, rfl⟩

/-! ## 18 & 19. `gcd_lcm` and `gcd_lcm_infinite` -/

private theorem coprime_gcd_lcm {an ad bn bd : Nat}
    (ha : Nat.gcd an ad = 1) (hb : Nat.gcd bn bd = 1) :
    Nat.gcd (Nat.gcd an bn) (Nat.lcm ad bd) = 1 ∧
    Nat.gcd (Nat.lcm an bn) (Nat.gcd ad bd) = 1 := by
  have hg_ad : Nat.Coprime (Nat.gcd an bn) ad :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left an bn) ha
  have hg_bd : Nat.Coprime (Nat.gcd an bn) bd :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right an bn) hb
  have h1 : Nat.Coprime (Nat.gcd an bn) (Nat.lcm ad bd) :=
    Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul ad bd) (Nat.Coprime.mul_right hg_ad hg_bd)
  have hg_an : Nat.Coprime an (Nat.gcd ad bd) :=
    Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left ad bd) ha
  have hg_bn : Nat.Coprime bn (Nat.gcd ad bd) :=
    Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right ad bd) hb
  have h2 : Nat.Coprime (Nat.lcm an bn) (Nat.gcd ad bd) :=
    Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul an bn) (Nat.Coprime.mul_left hg_an hg_bn)
  exact ⟨h1, h2⟩

theorem gcd_lcm_aux {T : Type} (i : IntegerParameters T) (x y : Rational T)
    (hx : Canonical i x) (hy : Canonical i y) :
    GcdLcmContract i i i x y (rgcd i x y) (rlcm i x y) := by
  cases i with | bits t =>
  have hnorm_x : Normalized x := hx
  have hnorm_y : Normalized y := hy
  unfold GcdLcmContract rgcd rlcm gcdRationalSource lcmRationalSource
    igcd ilcm FitsPair ExactResult Represents Canonical
  have hinf_iff : (((fun q : Rat t => (IntegerParameters.bits t).ops.iszero q.den) x !=
      (fun q : Rat t => (IntegerParameters.bits t).ops.iszero q.den) y) = true) ↔
      ((x.den.val = 0) ≠ (y.den.val = 0)) := by
    dsimp only [IntegerParameters.ops, jintOps]
    by_cases hdx : x.den.val = 0 <;> by_cases hdy : y.den.val = 0
    · simp [hdx, hdy]
    · simp [hdx, hdy, beq_eq_false_iff_ne.mpr hdy]
    · simp [hdx, hdy, beq_eq_false_iff_ne.mpr hdx]
    · simp [hdx, hdy, beq_eq_false_iff_ne.mpr hdx, beq_eq_false_iff_ne.mpr hdy]
  refine ⟨fun hne => ?_, fun heq_inf => ?_⟩
  · rw [if_pos (hinf_iff.mpr hne), if_pos (hinf_iff.mpr hne)]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · have hnot_ne : ¬ ((x.den.val = 0) ≠ (y.den.val = 0)) := fun h => h heq_inf
    rw [if_neg (mt hinf_iff.mp hnot_ne), if_neg (mt hinf_iff.mp hnot_ne)]
    dsimp only [rn, rd, val, IntegerParameters.fits, IntegerParameters.ops, jintOps]
    let gnNat := Nat.gcd x.num.val.natAbs y.num.val.natAbs
    let gdNat := Nat.gcd x.den.val.natAbs y.den.val.natAbs
    let lnNat := Nat.lcm x.num.val.natAbs y.num.val.natAbs
    let ldNat := Nat.lcm x.den.val.natAbs y.den.val.natAbs
    have hgn_spec := gcd_BitInteger_exact x.num y.num
    have hgd_spec := gcd_BitInteger_exact x.den y.den
    have hln_spec := lcmBits_exact x.num y.num
    have hld_spec := lcmBits_exact x.den y.den
    have ⟨hcop1, hcop2⟩ := coprime_gcd_lcm hnorm_x.2 hnorm_y.2
    refine ⟨fun ⟨hf_gn, hf_ld⟩ => ?_, fun ⟨hf_ln, hf_gd⟩ => ?_, fun hnot_g => ?_, fun hnot_l => ?_⟩
    · obtain ⟨n', hn'_ok, hn'_val⟩ := hgn_spec.1 hf_gn
      obtain ⟨d', hd'_ok, hd'_val⟩ := hld_spec.1 hf_ld
      simp only [hn'_ok, hd'_ok, Bind.bind, Except.bind, Pure.pure, Except.pure, unsafeRationalSameSource_pair]
      refine ⟨⟨n', d'⟩, rfl, ⟨⟨by rw [hd'_val]; exact Int.natCast_nonneg _, ?_⟩,
        by rw [hn'_val, hd'_val, Int.mul_comm], fun hld_nz => ?_, fun hld0 => ?_⟩⟩
      · rw [hn'_val, hd'_val, Int.natAbs_natCast, Int.natAbs_natCast]; exact hcop1
      · rw [hd'_val]; omega
      · refine ⟨hd'_val.trans hld0, ?_⟩
        have hld_nat0 : ldNat = 0 := by omega
        have hdx0 : x.den.val = 0 := by
          by_cases hx0 : x.den.val = 0
          · exact hx0
          · have hy0 : y.den.val ≠ 0 := fun hy0 => hx0 (heq_inf.mpr hy0)
            have hpos := Nat.lcm_pos (Int.natAbs_pos.mpr hx0) (Int.natAbs_pos.mpr hy0)
            exact absurd hld_nat0 (Nat.ne_of_gt hpos)
        have hdy0 : y.den.val = 0 := heq_inf.mp hdx0
        have hxn := (normalized_extremes_full hnorm_x).2 hdx0
        have hyn := (normalized_extremes_full hnorm_y).2 hdy0
        have hgn1 : (gnNat : Int) = 1 := by
          dsimp [gnNat]; rw [hxn.1, hyn.1]; rfl
        rw [hn'_val, hgn1]
    · obtain ⟨n', hn'_ok, hn'_val⟩ := hln_spec.1 hf_ln
      obtain ⟨d', hd'_ok, hd'_val⟩ := hgd_spec.1 hf_gd
      simp only [hn'_ok, hd'_ok, Bind.bind, Except.bind, Pure.pure, Except.pure, unsafeRationalSameSource_pair]
      refine ⟨⟨n', d'⟩, rfl, ⟨⟨by rw [hd'_val]; exact Int.natCast_nonneg _, ?_⟩,
        by rw [hn'_val, hd'_val, Int.mul_comm], fun hgd_nz => ?_, fun hgd0 => ?_⟩⟩
      · rw [hn'_val, hd'_val, Int.natAbs_natCast, Int.natAbs_natCast]; exact hcop2
      · rw [hd'_val]; omega
      · refine ⟨hd'_val.trans hgd0, ?_⟩
        have hgd_nat0 : gdNat = 0 := by omega
        have ⟨hdx_abs, hdy_abs⟩ := Nat.gcd_eq_zero_iff.mp hgd_nat0
        have hdx0 : x.den.val = 0 := by omega
        have hdy0 : y.den.val = 0 := by omega
        have hxn := (normalized_extremes_full hnorm_x).2 hdx0
        have hyn := (normalized_extremes_full hnorm_y).2 hdy0
        have hln1 : (lnNat : Int) = 1 := by
          dsimp [lnNat]; rw [hxn.1, hyn.1]; rfl
        rw [hn'_val, hln1]
    · by_cases hf_gn : t.min ≤ (gnNat : Int) ∧ (gnNat : Int) ≤ t.max
      · obtain ⟨n', hn'_ok, _⟩ := hgn_spec.1 hf_gn
        have hnot_ld : ¬ (t.min ≤ (ldNat : Int) ∧ (ldNat : Int) ≤ t.max) :=
          hnot_g.resolve_left (fun h => h hf_gn)
        obtain ⟨msg, hd'_err⟩ := hld_spec.2 hnot_ld
        simp [hn'_ok, hd'_err, Bind.bind, Except.bind, IsOverflow]
      · obtain ⟨msg, hn'_err⟩ := hgn_spec.2 hf_gn
        simp [hn'_err, Bind.bind, Except.bind, IsOverflow]
    · by_cases hf_ln : t.min ≤ (lnNat : Int) ∧ (lnNat : Int) ≤ t.max
      · obtain ⟨n', hn'_ok, _⟩ := hln_spec.1 hf_ln
        have hnot_gd : ¬ (t.min ≤ (gdNat : Int) ∧ (gdNat : Int) ≤ t.max) :=
          hnot_l.resolve_left (fun h => h hf_ln)
        obtain ⟨msg, hd'_err⟩ := hgd_spec.2 hnot_gd
        simp [hn'_ok, hd'_err, Bind.bind, Except.bind, IsOverflow]
      · obtain ⟨msg, hn'_err⟩ := hln_spec.2 hf_ln
        simp [hn'_err, Bind.bind, Except.bind, IsOverflow]

theorem gcd_lcm_infinite_aux {T : Type} (i : IntegerParameters T) (x y : Rational T)
    (hx : Canonical i x) (hy : Canonical i y) :
    GcdLcmContract i i i x y (rgcd i x y) (rlcm i x y) ∧
    ((rd i x = 0) ≠ (rd i y = 0) → IsArgument (rgcd i x y) ∧ IsArgument (rlcm i x y)) := by
  have h := gcd_lcm_aux i x y hx hy
  exact ⟨h, h.1⟩

end Layer4
end JuliaLean.Proofs.base.rational
