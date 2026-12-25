import JuliaLean.Proofs.base.rational.FloatApproximation

namespace JuliaLean.Proofs.base.rational

open JuliaLean JuliaLean.Promotion
open JuliaLean.base.rational
attribute [local instance] instDecidableEqExceptTJlErrorOption

namespace Layer5

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
set_option maxRecDepth 4096
open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
set_option maxRecDepth 4096
open JuliaLean.Proofs.base.int
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas
open JuliaLean.Proofs.base.rational.ComparisonAndRoundingLemmas

theorem documented_infinite_truncation_refuted : ¬ documented_infinite_truncation := by
  intro h
  let x : Rat .i64 := ⟨JInt.lit .i64 1, JInt.lit .i64 0⟩
  have hx : Normalized x := by unfold Normalized x; decide
  obtain ⟨_, h1⟩ := h .i64 .i64 x hx rfl (fun q _ => q) (fun _ => .error .divideError)
  have hfalse : (match integerRound .i64 .i64 (fun q _ => q) (fun _ => .error .divideError) x .toZero with
    | .error (.inexactError _) => true | _ => false) = false := rfl
  rw [h1] at hfalse
  cases hfalse

theorem promoteR_spec {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p)
    (x : Rational T) (y : Rational U) :
    (Converts i j p x y → ∃ xp yp, promoteR m x y = .ok (xp, yp) ∧
      rn p xp = rn i x ∧ rd p xp = rd i x ∧ rn p yp = rn j y ∧ rd p yp = rd j y) ∧
    (¬ Converts i j p x y → IsInexact (promoteR m x y)) := by
  cases i with | bits t =>
  cases j with | bits s =>
  cases p with | bits pt =>
  unfold promoteR convertRat convertRatSource unsafeRationalTypeSource Converts
  dsimp only [rn, rd, val, IntegerParameters.fits, IntegerParameters.ops, jintOps,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ => ?_, fun hnot => ?_⟩
  · rw [convert_of_fits h1, convert_of_fits h2, convert_of_fits h3, convert_of_fits h4]
    exact ⟨⟨⟨x.num.val, h1⟩, ⟨x.den.val, h2⟩⟩, ⟨⟨y.num.val, h3⟩, ⟨y.den.val, h4⟩⟩,
      rfl, rfl, rfl, rfl, rfl⟩
  · by_cases h1 : pt.min ≤ x.num.val ∧ x.num.val ≤ pt.max
    · by_cases h2 : pt.min ≤ x.den.val ∧ x.den.val ≤ pt.max
      · by_cases h3 : pt.min ≤ y.num.val ∧ y.num.val ≤ pt.max
        · have h4 : ¬ (pt.min ≤ y.den.val ∧ y.den.val ≤ pt.max) :=
            fun h4 => hnot ⟨h1, h2, h3, h4⟩
          rw [convert_of_fits h1, convert_of_fits h2, convert_of_fits h3, convert_of_not_fits h4]
          exact ⟨pt.name, rfl⟩
        · rw [convert_of_fits h1, convert_of_fits h2, convert_of_not_fits h3]
          exact ⟨pt.name, rfl⟩
      · rw [convert_of_fits h1, convert_of_not_fits h2]
        exact ⟨pt.name, rfl⟩
    · rw [convert_of_not_fits h1]
      exact ⟨pt.name, rfl⟩

theorem prom_promote_spec {T U P : Type} {i : IntegerParameters T} {j : IntegerParameters U}
    {p : IntegerParameters P} (m : PromotionParameters i j p) (a : T) (b : U) :
    (FitsPair p (val i a) (val j b) →
      ∃ pa pb, m.prom.promote a b = .ok (pa, pb) ∧ val p pa = val i a ∧ val p pb = val j b) ∧
    (¬ FitsPair p (val i a) (val j b) → IsInexact (m.prom.promote a b)) := by
  cases m with
  | same i =>
    cases i with | bits t =>
    have hp_eq : (PromotionParameters.same (.bits t)).prom.promote a b = .ok (a, b) := rfl
    rw [hp_eq]
    refine ⟨fun _ => ⟨a, b, rfl, rfl, rfl⟩, fun hnot => absurd ⟨a.property, b.property⟩ hnot⟩
  | bits t s =>
    let pt := t.promote s
    have hp_eq : (PromotionParameters.bits t s).prom.promote a b = (do
      let xp ← JInt.convert (pt.name) pt a.val
      let yp ← JInt.convert (pt.name) pt b.val
      pure (xp, yp)) := rfl
    rw [hp_eq]
    unfold FitsPair
    dsimp only [val, IntegerParameters.fits, IntegerParameters.ops, jintOps,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    refine ⟨fun ⟨hfa, hfb⟩ => ?_, fun hnot => ?_⟩
    · rw [convert_of_fits hfa, convert_of_fits hfb]
      exact ⟨⟨a.val, hfa⟩, ⟨b.val, hfb⟩, rfl, rfl, rfl⟩
    · by_cases hfa : pt.min ≤ a.val ∧ a.val ≤ pt.max
      · have hfb : ¬ (pt.min ≤ b.val ∧ b.val ≤ pt.max) := fun hfb => hnot ⟨hfa, hfb⟩
        rw [convert_of_fits hfa, convert_of_not_fits hfb]
        exact ⟨pt.name, rfl⟩
      · rw [convert_of_not_fits hfa]
        exact ⟨pt.name, rfl⟩

theorem prom_mulWrapXP_val {T U P : Type} {i : IntegerParameters T} {j : IntegerParameters U}
    {p : IntegerParameters P} (m : PromotionParameters i j p) (a : T) (v : P)
    (ha : p.fits (val i a)) :
    val p (m.prom.mulWrapXP a v) = p.wrap (val i a * val p v) := by
  cases m with
  | same i =>
    cases i with | bits t => rfl
  | bits t s =>
    let pt := t.promote s
    have hw : (JInt.wrap pt a.val).val = a.val := wrapInt_of_inRange pt a.val ha
    change wrapInt pt ((JInt.wrap pt a.val).val * v.val) = wrapInt pt (a.val * v.val)
    rw [hw]

theorem prom_mulWrapYP_val {T U P : Type} {i : IntegerParameters T} {j : IntegerParameters U}
    {p : IntegerParameters P} (m : PromotionParameters i j p) (b : U) (v : P)
    (hb : p.fits (val j b)) :
    val p (m.prom.mulWrapYP b v) = p.wrap (val j b * val p v) := by
  cases m with
  | same i =>
    cases i with | bits t => rfl
  | bits t s =>
    let pt := t.promote s
    have hw : (JInt.wrap pt b.val).val = b.val := wrapInt_of_inRange pt b.val hb
    change wrapInt pt ((JInt.wrap pt b.val).val * v.val) = wrapInt pt (b.val * v.val)
    rw [hw]

private theorem opsP_addWrap_val {T U P : Type} {i : IntegerParameters T} {j : IntegerParameters U}
    {p : IntegerParameters P} (m : PromotionParameters i j p) (u v : P) :
    val p (m.prom.opsP.addWrap u v) = p.wrap (val p u + val p v) := by
  cases m with
  | same i => cases i with | bits t => rfl
  | bits t s => rfl

private theorem opsP_subWrap_val {T U P : Type} {i : IntegerParameters T} {j : IntegerParameters U}
    {p : IntegerParameters P} (m : PromotionParameters i j p) (u v : P) :
    val p (m.prom.opsP.subWrap u v) = p.wrap (val p u - val p v) := by
  cases m with
  | same i => cases i with | bits t => rfl
  | bits t s => rfl

private theorem neg_spec {T : Type} (i : IntegerParameters T) (y : Rational T) :
    (i.fits (-rn i y) → ∃ z, neg i y = .ok z ∧ rn i z = -rn i y ∧ rd i z = rd i y) ∧
    (¬ i.fits (-rn i y) → IsOverflow (neg i y)) := by
  cases i with | bits s =>
  unfold neg
  dsimp only [rn, rd, val, IntegerParameters.fits, IntegerParameters.ops, jintOps]
  by_cases hs : s.signed = true
  · simp only [hs, ↓reduceDIte, negBitSignedSource]
    have hmin_val : (JInt.typemin s).val = s.min := by cases s <;> decide
    have hmin_eq := max_lt_neg_min_of_signed hs
    have hy_prop := y.num.property
    refine ⟨fun hf => ?_, fun hnf => ?_⟩
    · have hne : (y.num == JInt.typemin s) = false := by
        rw [beq_eq_false_iff_ne]; intro h; have : y.num.val = s.min := by rw [h, hmin_val]
        omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure, unsafeRationalSameSource_pair]
      exact ⟨⟨-y.num, y.den⟩, rfl, wrapInt_of_inRange s (-y.num.val) hf, rfl⟩
    · have hxmin : y.num.val = s.min := by omega
      have heq : (y.num == JInt.typemin s) = true := by
        rw [beq_iff_eq]; exact Subtype.ext (hxmin.trans hmin_val.symm)
      simp only [heq, ↓reduceIte, throwNumeratorTypeminSource]; exact ⟨_, rfl⟩
  · simp only [hs, negUnsignedSource, eq_eq y.num (JInt.lit s 0)]
    have hu : s.signed = false := Bool.eq_false_iff.mpr hs
    have hmin0 := min_eq_zero_of_unsigned hu
    have hmax0 := zero_le_max s
    have hy0 := nonneg_of_unsigned hu y.num
    have h0_val : (JInt.lit s 0).val = 0 := by cases s <;> decide
    refine ⟨fun hf => ?_, fun hnf => ?_⟩
    · have hyn0 : y.num.val = 0 := by omega
      simp only [h0_val, hyn0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure]
      exact ⟨y, rfl, by omega, rfl⟩
    · have hyn_nz : y.num.val ≠ 0 := by omega
      simp only [h0_val, decide_eq_false hyn_nz, Bool.not_false, ↓reduceIte]
      exact ⟨"cannot negate unsigned number", rfl⟩

theorem wrapping_aux {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p) (x : Rational T) (y : Rational U)
    (hx : Canonical i x) (hy : Canonical j y) :
    let cv := Converts i j p x y
    let g : Int := Nat.gcd (rd i x).natAbs (rd j y).natAbs
    let a := p.wrap (rn i x * (rd j y).tdiv g)
    let b := p.wrap (rn j y * (rd i x).tdiv g)
    let d := p.wrap (rd i x * (rd j y).tdiv g)
    (¬ cv → IsInexact (wrapAdd m x y) ∧ IsInexact (wrapSub m x y)) ∧
    (cv → g ≠ 0 → ConstructorContract p (wrapAdd m x y) (p.wrap (a+b)) d) ∧
    (cv → g ≠ 0 → (rd i x = 0 → j.fits (-rn j y)) →
      ConstructorContract p (wrapSub m x y) (p.wrap (a-b)) d) ∧
    (cv → g = 0 →
      (rn i x = rn j y → ExactResult p (wrapAdd m x y) (rn i x) 0) ∧
      (rn i x ≠ rn j y → wrapAdd m x y = .error .divideError)) ∧
    (cv → rd i x = 0 → ¬ j.fits (-rn j y) → IsOverflow (wrapSub m x y)) ∧
    (cv → g = 0 → j.fits (-rn j y) →
      (rn i x = -rn j y → ExactResult p (wrapSub m x y) (rn i x) 0) ∧
      (rn i x ≠ -rn j y → wrapSub m x y = .error .divideError)) ∧
    rn i (negWrapRatSource i.ops.negWrap x) = i.wrap (-rn i x) ∧
    rd i (negWrapRatSource i.ops.negWrap x) = rd i x ∧
    (i.fits (-rn i x) → Represents i (negWrapRatSource i.ops.negWrap x) (-rn i x) (rd i x)) := by
  intro cv g a b d
  have hpr := promoteR_spec i j p m x y
  refine ⟨fun hnot_cv => ?_,
    fun hcv hg_nz => ?_,
    fun hcv hg_nz hny_fit => ?_,
    fun hcv hg0 => ?_,
    fun hcv hdx0 hnot_ny => ?_,
    fun hcv hg0 hf_ny => ?_,
    ?_, ?_, ?_⟩
  · obtain ⟨msg, herr⟩ := hpr.2 hnot_cv
    unfold wrapAdd wrapSub addWrapRatSource subWrapRatSource
    simp [herr, Bind.bind, Except.bind, IsInexact]
  · obtain ⟨xp, yp, hpr_ok, _, _, _, _⟩ := hpr.1 hcv
    obtain ⟨xdp, ydp, hp_ok, hxdp_v, hydp_v⟩ :=
      (prom_promote_spec m x.den y.den).1 ⟨hcv.2.1, hcv.2.2.2⟩
    unfold wrapAdd addWrapRatSource
    cases i with | bits t =>
    cases j with | bits s =>
    cases p with | bits pt =>
    have hcond_f : ((IntegerParameters.ops (.bits t)).iszero x.den &&
        eqR (.bits t) (.bits s) x y) = false := by
      unfold IntegerParameters.ops jintOps eqR eqRatSource bwand integerEq
      dsimp only
      rw [eq_eq x.den y.den, eq_eq x.num y.num]
      by_cases hdx0 : x.den.val = 0
      · have hdy_nz : y.den.val ≠ 0 := fun hdy0 => hg_nz (by
          dsimp [g, rd, val, IntegerParameters.ops, jintOps]; rw [hdx0, hdy0]; rfl)
        simp [hdx0, show (0 : Int) ≠ y.den.val by omega]
      · simp [hdx0]
    rw [hpr_ok]; dsimp only [Bind.bind, Except.bind]
    rw [hcond_f, if_neg Bool.false_ne_true, hp_ok]; dsimp only [Bind.bind, Except.bind]
    change xdp.val = rd (.bits t) x at hxdp_v
    change ydp.val = rd (.bits s) y at hydp_v
    have hg_eq : (Nat.gcd xdp.val.natAbs ydp.val.natAbs : Int) = g := by
      dsimp [g]; rw [hxdp_v, hydp_v]
    obtain ⟨xd, yd, hdg_ok, hxd_v, hyd_v, _, _, _, _, _, _, _, _⟩ :=
      (dgBits_spec xdp ydp).2 (by dsimp; rw [hg_eq]; exact hg_nz)
    rw [hg_eq, hxdp_v] at hxd_v
    rw [hg_eq, hydp_v] at hyd_v
    have hdg_eq : dg (.bits pt) (.bits pt) = dgBits := rfl
    rw [hdg_eq, hdg_ok]; dsimp only [Bind.bind, Except.bind]
    let nJ := m.prom.opsP.addWrap (m.prom.mulWrapXP x.num yd) (m.prom.mulWrapYP y.num xd)
    let dJ := m.prom.mulWrapXP x.den yd
    have hma_v : val (.bits pt) (m.prom.mulWrapXP x.num yd) = a := by
      rw [prom_mulWrapXP_val m x.num yd hcv.1]
      dsimp only [a, val, IntegerParameters.ops, jintOps]
      rw [hyd_v]; rfl
    have hmb_v : val (.bits pt) (m.prom.mulWrapYP y.num xd) = b := by
      rw [prom_mulWrapYP_val m y.num xd hcv.2.2.1]
      dsimp only [b, val, IntegerParameters.ops, jintOps]
      rw [hxd_v]; rfl
    have hnJ_v : nJ.val = (IntegerParameters.bits pt).wrap (a + b) := by
      change val (.bits pt) nJ = (IntegerParameters.bits pt).wrap (a + b)
      rw [opsP_addWrap_val m, hma_v, hmb_v]
    have hdJ_v : dJ.val = d := by
      change val (.bits pt) dJ = d
      rw [prom_mulWrapXP_val m x.den yd hcv.2.1]
      dsimp only [d, val, IntegerParameters.ops, jintOps]
      rw [hyd_v]; rfl
    have hnc := Layer4.native_constructor_aux pt nJ dJ
    change ConstructorContract (.bits pt) (rational (.bits pt) nJ dJ) nJ.val dJ.val at hnc
    rw [hnJ_v, hdJ_v] at hnc
    exact hnc
  · obtain ⟨xp, yp, hpr_ok, _, _, _, _⟩ := hpr.1 hcv
    obtain ⟨xdp, ydp, hp_ok, hxdp_v, hydp_v⟩ :=
      (prom_promote_spec m x.den y.den).1 ⟨hcv.2.1, hcv.2.2.2⟩
    unfold wrapSub subWrapRatSource
    cases i with | bits t =>
    cases j with | bits s =>
    cases p with | bits pt =>
    have hdg_eq : dg (.bits pt) (.bits pt) = dgBits := rfl
    change xdp.val = rd (.bits t) x at hxdp_v
    change ydp.val = rd (.bits s) y at hydp_v
    have hg_eq : (Nat.gcd xdp.val.natAbs ydp.val.natAbs : Int) = g := by
      dsimp [g]; rw [hxdp_v, hydp_v]
    obtain ⟨xd, yd, hdg_ok, hxd_v, hyd_v, _, _, _, _, _, _, _, _⟩ :=
      (dgBits_spec xdp ydp).2 (by dsimp; rw [hg_eq]; exact hg_nz)
    rw [hg_eq, hxdp_v] at hxd_v
    rw [hg_eq, hydp_v] at hyd_v
    let nJ := m.prom.opsP.subWrap (m.prom.mulWrapXP x.num yd) (m.prom.mulWrapYP y.num xd)
    let dJ := m.prom.mulWrapXP x.den yd
    have hma_v : val (.bits pt) (m.prom.mulWrapXP x.num yd) = a := by
      rw [prom_mulWrapXP_val m x.num yd hcv.1]
      dsimp only [a, val, IntegerParameters.ops, jintOps]
      rw [hyd_v]; rfl
    have hmb_v : val (.bits pt) (m.prom.mulWrapYP y.num xd) = b := by
      rw [prom_mulWrapYP_val m y.num xd hcv.2.2.1]
      dsimp only [b, val, IntegerParameters.ops, jintOps]
      rw [hxd_v]; rfl
    have hnJ_v : nJ.val = (IntegerParameters.bits pt).wrap (a - b) := by
      change val (.bits pt) nJ = (IntegerParameters.bits pt).wrap (a - b)
      rw [opsP_subWrap_val m, hma_v, hmb_v]
    have hdJ_v : dJ.val = d := by
      change val (.bits pt) dJ = d
      rw [prom_mulWrapXP_val m x.den yd hcv.2.1]
      dsimp only [d, val, IntegerParameters.ops, jintOps]
      rw [hyd_v]; rfl
    have hnc := Layer4.native_constructor_aux pt nJ dJ
    change ConstructorContract (.bits pt) (rational (.bits pt) nJ dJ) nJ.val dJ.val at hnc
    rw [hnJ_v, hdJ_v] at hnc
    by_cases hdx0 : x.den.val = 0
    · have hdy_nz : y.den.val ≠ 0 := fun hdy0 => hg_nz (by
        dsimp [g, rd, val, IntegerParameters.ops, jintOps]; rw [hdx0, hdy0]; rfl)
      obtain ⟨ny, hny_ok, _, hny_d⟩ := (neg_spec (.bits s) y).1 (hny_fit hdx0)
      have heq_d : integerEq (.bits t) (.bits s) x.den ny.den = false := by
        unfold integerEq; dsimp only; rw [eq_eq]; apply decide_eq_false
        change x.den.val ≠ rd (.bits s) ny; rw [hny_d]; exact fun h => hdy_nz (hdx0.symm.trans h).symm
      have hisz : (IntegerParameters.ops (.bits t)).iszero x.den = true := by
        unfold IntegerParameters.ops jintOps; dsimp; rw [beq_iff_eq]; exact hdx0
      simp only [hpr_ok, hisz, hny_ok, eqR, eqRatSource, bwand, heq_d, Bool.false_eq_true, ↓reduceIte,
        hp_ok, hdg_eq, hdg_ok, Bind.bind, Except.bind, Pure.pure, Except.pure]
      exact hnc
    · have hisz : (IntegerParameters.ops (.bits t)).iszero x.den = false := by
        unfold IntegerParameters.ops jintOps; dsimp; rw [beq_eq_false_iff_ne]; exact hdx0
      simp only [hpr_ok, hisz, Bool.false_eq_true, ↓reduceIte,
        hp_ok, hdg_eq, hdg_ok, Bind.bind, Except.bind, Pure.pure, Except.pure]
      exact hnc
  · have hgNat0 : Nat.gcd (rd i x).natAbs (rd j y).natAbs = 0 := by dsimp [g] at hg0; omega
    have ⟨hdx_abs, hdy_abs⟩ := Nat.gcd_eq_zero_iff.mp hgNat0
    have hdx0 : rd i x = 0 := by omega
    have hdy0 : rd j y = 0 := by omega
    obtain ⟨xp, yp, hpr_ok, hxp_n, hxp_d, _, _⟩ := hpr.1 hcv
    obtain ⟨xdp, ydp, hp_ok, hxdp_v, hydp_v⟩ :=
      (prom_promote_spec m x.den y.den).1 ⟨hcv.2.1, hcv.2.2.2⟩
    cases i with | bits t =>
    cases j with | bits s =>
    cases p with | bits pt =>
    have hisz : (IntegerParameters.ops (.bits t)).iszero x.den = true := by
      unfold IntegerParameters.ops jintOps; dsimp; rw [beq_iff_eq]; exact hdx0
    have heq_d : integerEq (.bits t) (.bits s) x.den y.den = true := by
      unfold integerEq; dsimp only; rw [eq_eq]; exact decide_eq_true (hdx0.trans hdy0.symm)
    refine ⟨fun hn_eq => ?_, fun hn_ne => ?_⟩
    · have heq_n : integerEq (.bits t) (.bits s) x.num y.num = true := by
        unfold integerEq; dsimp only; rw [eq_eq]; exact decide_eq_true hn_eq
      unfold wrapAdd addWrapRatSource eqR eqRatSource bwand
      simp only [hpr_ok, hisz, heq_d, heq_n, Bool.and_self, ↓reduceIte,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
      refine ⟨xp, rfl, ⟨⟨by rw [hxp_d, hdx0]; exact Int.le_refl 0, ?_⟩,
        by rw [hxp_d, hdx0, Int.mul_zero, Int.mul_zero],
        fun h0 => absurd rfl h0,
        fun _ => ⟨hxp_d.trans hdx0, by rw [hxp_n]⟩⟩⟩
      rw [hxp_n, hxp_d]; exact hx.2
    · have heq_n : integerEq (.bits t) (.bits s) x.num y.num = false := by
        unfold integerEq; dsimp only; rw [eq_eq]; exact decide_eq_false hn_ne
      unfold wrapAdd addWrapRatSource eqR eqRatSource bwand
      simp only [hpr_ok, hisz, heq_d, heq_n, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        hp_ok, Bind.bind, Except.bind]
      change xdp.val = rd (.bits t) x at hxdp_v
      change ydp.val = rd (.bits s) y at hydp_v
      have hg0' : (Nat.gcd xdp.val.natAbs ydp.val.natAbs : Int) = 0 := by
        rw [hxdp_v, hydp_v, hdx0, hdy0]; rfl
      have hdg_eq : dg (.bits pt) (.bits pt) = dgBits := rfl
      rw [hdg_eq, (dgBits_spec xdp ydp).1 hg0']
  · obtain ⟨xp, yp, hpr_ok, _, _, _, _⟩ := hpr.1 hcv
    obtain ⟨msg, hneg_err⟩ := (neg_spec j y).2 hnot_ny
    have hisz : i.ops.iszero x.den = true := by
      cases i; unfold IntegerParameters.ops jintOps; dsimp; rw [beq_iff_eq]; exact hdx0
    unfold wrapSub subWrapRatSource
    simp [hpr_ok, hisz, hneg_err, Bind.bind, Except.bind, IsOverflow]
  · have hgNat0 : Nat.gcd (rd i x).natAbs (rd j y).natAbs = 0 := by dsimp [g] at hg0; omega
    have ⟨hdx_abs, hdy_abs⟩ := Nat.gcd_eq_zero_iff.mp hgNat0
    have hdx0 : rd i x = 0 := by omega
    have hdy0 : rd j y = 0 := by omega
    obtain ⟨xp, yp, hpr_ok, hxp_n, hxp_d, _, _⟩ := hpr.1 hcv
    obtain ⟨xdp, ydp, hp_ok, hxdp_v, hydp_v⟩ :=
      (prom_promote_spec m x.den y.den).1 ⟨hcv.2.1, hcv.2.2.2⟩
    obtain ⟨ny, hny_ok, hny_n, hny_d⟩ := (neg_spec j y).1 hf_ny
    cases i with | bits t =>
    cases j with | bits s =>
    cases p with | bits pt =>
    have hisz : (IntegerParameters.ops (.bits t)).iszero x.den = true := by
      unfold IntegerParameters.ops jintOps; dsimp; rw [beq_iff_eq]; exact hdx0
    have heq_d : integerEq (.bits t) (.bits s) x.den ny.den = true := by
      unfold integerEq; dsimp only; rw [eq_eq]; exact decide_eq_true (hdx0.trans (hny_d.trans hdy0).symm)
    refine ⟨fun hn_eq => ?_, fun hn_ne => ?_⟩
    · have heq_n : integerEq (.bits t) (.bits s) x.num ny.num = true := by
        unfold integerEq; dsimp only; rw [eq_eq]; exact decide_eq_true (hn_eq.trans hny_n.symm)
      unfold wrapSub subWrapRatSource eqR eqRatSource bwand
      simp only [hpr_ok, hisz, hny_ok, heq_d, heq_n, ↓reduceIte,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
      refine ⟨xp, rfl, ⟨⟨by rw [hxp_d, hdx0]; exact Int.le_refl 0, ?_⟩,
        by rw [hxp_d, hdx0, Int.mul_zero, Int.mul_zero],
        fun h0 => absurd rfl h0,
        fun _ => ⟨hxp_d.trans hdx0, by rw [hxp_n]⟩⟩⟩
      rw [hxp_n, hxp_d]; exact hx.2
    · have heq_n : integerEq (.bits t) (.bits s) x.num ny.num = false := by
        unfold integerEq; dsimp only; rw [eq_eq]; exact decide_eq_false fun h => hn_ne (h.trans hny_n)
      unfold wrapSub subWrapRatSource eqR eqRatSource bwand
      simp only [hpr_ok, hisz, hny_ok, heq_d, heq_n, Bool.false_eq_true, ↓reduceIte,
        hp_ok, Bind.bind, Except.bind, Pure.pure, Except.pure]
      change xdp.val = rd (.bits t) x at hxdp_v
      change ydp.val = rd (.bits s) y at hydp_v
      have hg0' : (Nat.gcd xdp.val.natAbs ydp.val.natAbs : Int) = 0 := by
        rw [hxdp_v, hydp_v, hdx0, hdy0]; rfl
      have hdg_eq : dg (.bits pt) (.bits pt) = dgBits := rfl
      rw [hdg_eq, (dgBits_spec xdp ydp).1 hg0']
  · cases i with | bits t => rfl
  · cases i with | bits t => rfl
  · cases i with | bits t =>
    intro hfit
    unfold negWrapRatSource Represents Canonical
    dsimp only [rn, rd, val, IntegerParameters.ops, jintOps, unsafeRationalSameSource_pair]
    have hnw : (-x.num).val = -x.num.val := wrapInt_of_inRange t (-x.num.val) hfit
    have hxd_nn : 0 ≤ x.den.val := hx.1
    refine ⟨⟨hx.1, by rw [hnw, Int.natAbs_neg]; exact hx.2⟩,
      by rw [hnw], fun hd_nz => by omega,
      fun hd0 => ⟨hd0, by rw [hnw]⟩⟩

theorem wrapping_proven : wrapping := @wrapping_aux

section FourTypeLocalSimp

attribute [local simp]
  JuliaLean.base.promotion.primitivePromoteTypeValue
  JuliaLean.base.promotion.promoteTypeValue
  JuliaLean.base.promotion.primitivePromoteType
  JuliaLean.base.promotion.promoteType
  JuliaLean.base.promotion.promoteTypeDispatch_unfold
  JuliaLean.base.promotion.promoteRuleDispatch
  JuliaLean.base.promotion.promoteResultDispatch
  JuliaLean.base.promotion.primitivePromoteRule
  JuliaLean.base.promotion.primitiveTypeOfPType
  JuliaLean.base.promotion.primitivePType
  JuliaLean.base.promotion.primitiveBoolRuleWitness
  JuliaLean.base.promotion.primitiveIntName
  JuliaLean.base.promotion.primitiveFloatName
  JuliaLean.base.int.promote_rule
  JuliaLean.base.int.promote_rule_Int16
  JuliaLean.base.int.promote_rule_Int32
  JuliaLean.base.int.promote_rule_Int64
  JuliaLean.base.int.promote_rule_Int128
  JuliaLean.base.int.promote_rule_UInt16
  JuliaLean.base.int.promote_rule_UInt32
  JuliaLean.base.int.promote_rule_UInt64
  JuliaLean.base.int.promote_rule_UInt128
  JuliaLean.base.int.promote_rule_UInt8_Int8
  JuliaLean.base.int.promote_rule_UInt16_Int16
  JuliaLean.base.int.promote_rule_UInt32_Int32
  JuliaLean.base.int.promote_rule_UInt64_Int64
  JuliaLean.base.int.promote_rule_UInt128_Int128
  JuliaLean.base.promotion.pEqual
  JuliaLean.base.promotion.pIsType
  JuliaLean.base.promotion.pListEqual
  JuliaLean.base.promotion.pOptionEqual
  JuliaLean.base.promotion.promoteTypePair
  JuliaLean.base.promotion.promoteTypeSame
  JuliaLean.base.promotion.promoteTypeBottomBottom
  JuliaLean.base.promotion.promoteTypeRightBottom
  JuliaLean.base.promotion.promoteTypeLeftBottom
  JuliaLean.base.promotion.promoteRuleDefault
  JuliaLean.base.promotion.promoteResultDefault
  JuliaLean.base.promotion.promoteResultNoRules
  JuliaLean.base.promotion.promoteRuleBottomBoth
  JuliaLean.base.promotion.promoteRuleBottomThenType
  JuliaLean.base.promotion.promoteRuleTypeThenBottom
  JuliaLean.base.promotion.pPromotionNumber
  JuliaLean.base.promotion.pPromotionReal
  JuliaLean.base.promotion.pPromotionInteger
  JuliaLean.base.promotion.pPromotionSigned
  JuliaLean.base.promotion.pPromotionUnsigned
  JuliaLean.base.promotion.pPromotionAbstractFloat
  IntTy.promote IntTy.bits IntTy.signed
  ExceptT.lift Option.map

private theorem primitivePromoteTypeValue_int (t s : IntTy) :
    JuliaLean.base.promotion.primitivePromoteTypeValue
      (JuliaLean.base.promotion.primitivePType (.int t))
      (JuliaLean.base.promotion.primitivePType (.int s)) =
    some (.ok (JuliaLean.base.promotion.primitivePType (.int (t.promote s)))) := by
  cases t <;> cases s <;> (simp; rfl)

end FourTypeLocalSimp

theorem four_type_termination_aux (t s : IntTy) :
    ∃ R, FourTypes t s = some (.ok R) ∧
      R = JuliaLean.base.promotion.primitivePType (.int (t.promote s)) := by
  refine ⟨JuliaLean.base.promotion.primitivePType (.int (t.promote s)), ?_, rfl⟩
  unfold FourTypes JuliaLean.base.promotion.promoteTypeofRest
    JuliaLean.base.promotion.promoteTypeofMany
    JuliaLean.base.promotion.promoteTypeofThree
    JuliaLean.base.promotion.promoteTypeThree
    JuliaLean.base.promotion.promoteTypeofTwo
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, Option.bind, List.foldlM]
  rw [primitivePromoteTypeValue_int t t]
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, Option.bind, List.foldlM]
  rw [primitivePromoteTypeValue_int (t.promote t) s]
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, Option.bind, List.foldlM]
  rw [primitivePromoteTypeValue_int ((t.promote t).promote s) s]
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, Option.bind, List.foldlM, Pure.pure, ExceptT.pure]
  have hp : ((t.promote t).promote s).promote s = t.promote s := by cases t <;> cases s <;> rfl
  rw [hp]

theorem four_type_termination_proven : four_type_termination := @four_type_termination_aux

end Layer5

end JuliaLean.Proofs.base.rational
