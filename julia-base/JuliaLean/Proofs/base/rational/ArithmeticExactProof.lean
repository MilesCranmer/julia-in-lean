import JuliaLean.Proofs.base.rational.IntegerPower

namespace JuliaLean.Proofs.base.rational.Layer11

open JuliaLean JuliaLean.base.rational Layer4
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas
open JuliaLean.Statements.rational.Layer11

private def FiniteDivisionAt {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (x : Rational T) (y : Rational U) (run : Jl (Rational P)) : Prop :=
  let cv := Converts i j p x y
  let gn : Int := Nat.gcd (rn i x).natAbs (rn j y).natAbs
  let gd : Int := Nat.gcd (rd i x).natAbs (rd j y).natAbs
  let dn := (rn i x).tdiv gn * (rd j y).tdiv gd
  let dd := (rd i x).tdiv gd * (rn j y).tdiv gn
  (¬ cv → HasError run) ∧
  (cv → 0 < rd i x → 0 < rd j y →
    (gn = 0 → HasError run) ∧
    (gn ≠ 0 →
      (FitsPair p dn dd → (dd < 0 → FitsPair p (-dn) (-dd)) →
        ExactResult p run (rn i x * rd j y) (rd i x * rn j y)) ∧
      (¬ (FitsPair p dn dd ∧ (dd < 0 → FitsPair p (-dn) (-dd))) → HasError run)))

private theorem finiteDivisionBits (t s : IntTy) (x : Rat t) (y : Rat s)
    (hx : Normalized x) (hy : Normalized y) :
    let p := IntegerParameters.bits (t.promote s)
    FiniteDivisionAt (.bits t) (.bits s) p x y
      (divRatRatSource (jintPromoteOps t s) (dg p p) x y) := by
  intro p
  have h := Layer5.extended_exact_division_aux t s x y hx hy
  unfold FiniteDivisionAt
  intro cv gn gd dn dd
  refine ⟨fun hn => ?_, fun hc hxd hyd => ?_⟩
  · obtain ⟨msg, he⟩ := h.1 hn
    exact ⟨.inexactError msg, he⟩
  · have hg : 0 < gd := Int.natCast_pos.mpr
      (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (by omega)))
    refine ⟨fun hz => ⟨.divideError, (h.2 hc).1 (Or.inl hz)⟩, fun hgn => ?_⟩
    have hdg : gd ≠ 0 := by omega
    have hng : 0 < gn := by dsimp [gn] at *; omega
    have hxd' := tdiv_mul_cancel_of_dvd x.den.val _ (Nat.gcd_dvd_left x.den.val.natAbs y.den.val.natAbs)
    have hxd'' : x.den.val.tdiv gd * gd = x.den.val := hxd'
    have hflip : ¬ (x.den.val.tdiv gd = 0 ∧ y.num.val.tdiv gn < 0) := by
      rintro ⟨hz, _⟩
      rw [hz, Int.zero_mul] at hxd''
      exact (Int.ne_of_gt (show 0 < x.den.val from hxd)) hxd''.symm
    have hv := (h.2 hc).2 hgn hdg
    have hflip' : ¬ (x.den.val.tdiv
        (Nat.gcd x.den.val.natAbs y.den.val.natAbs : Int) = 0 ∧
        y.num.val.tdiv (Nat.gcd x.num.val.natAbs y.num.val.natAbs : Int) < 0) := hflip
    simp only [hflip', if_false] at hv
    constructor
    · intro hfit hsign
      obtain ⟨q, hq, hrep⟩ := hv.1 ⟨False.elim, hfit, hsign⟩
      refine ⟨q, hq, ?_⟩
      have hxn : x.num.val.tdiv gn * gn = x.num.val :=
        tdiv_mul_cancel_of_dvd _ _ (Nat.gcd_dvd_left x.num.val.natAbs y.num.val.natAbs)
      have hyn : y.num.val.tdiv gn * gn = y.num.val :=
        tdiv_mul_cancel_of_dvd _ _ (Nat.gcd_dvd_right x.num.val.natAbs y.num.val.natAbs)
      have hyd' : y.den.val.tdiv gd * gd = y.den.val :=
        tdiv_mul_cancel_of_dvd _ _ (Nat.gcd_dvd_right x.den.val.natAbs y.den.val.natAbs)
      have hnScale : dn * (gn * gd) = x.num.val * y.den.val := calc
        _ = (x.num.val.tdiv gn * gn) * (y.den.val.tdiv gd * gd) := by
          change (x.num.val.tdiv gn * y.den.val.tdiv gd) * (gn * gd) = _
          ac_rfl
        _ = _ := by rw [hxn, hyd']
      have hdScale : dd * (gn * gd) = x.den.val * y.num.val := calc
        _ = (x.den.val.tdiv gd * gd) * (y.num.val.tdiv gn * gn) := by
          change (x.den.val.tdiv gd * y.num.val.tdiv gn) * (gn * gd) = _
          ac_rfl
        _ = _ := by rw [hxd'', hyn]
      have hrep' : Represents p q dn dd := hrep
      have hscaled := represents_scale_pos (Int.mul_pos hng hg) hrep'
      change Represents p q (x.num.val * y.den.val) (x.den.val * y.num.val)
      simpa only [hnScale, hdScale] using hscaled
    · intro hn
      obtain ⟨msg, he⟩ := hv.2 (fun hs => hn hs.2)
      exact ⟨.overflowError msg, he⟩

private abbrev combination {T U P : Type} {i : IntegerParameters T}
    {j : IntegerParameters U} {p : IntegerParameters P} (m : PromotionParameters i j p)
    (subtract : Bool) (x : Rational T) (y : Rational U) : Jl (Rational P) :=
  if subtract then sub m x y else add m x y

private theorem combinationTail {T U P : Type} (i : IntegerParameters T)
    (j : IntegerParameters U) (p : IntegerParameters P) (m : PromotionParameters i j p)
    (x : Rational T) (y : Rational U) (subtract : Bool) (hc : Converts i j p x y)
    (hshortcut : (if subtract then
      if rd i x = 0 then (neg j y).map (eqR i j x) else .ok false
      else .ok (decide (rd i x = 0) && eqR i j x y)) = .ok false)
    (hg : (Nat.gcd (rd i x).natAbs (rd j y).natAbs : Int) ≠ 0) :
    let g : Int := Nat.gcd (rd i x).natAbs (rd j y).natAbs
    let a := rn i x * (rd j y).tdiv g
    let b := rn j y * (rd i x).tdiv g
    let n := if subtract then a - b else a + b
    let d := rd i x * (rd j y).tdiv g
    let run := combination m subtract x y
    (AddSafe i j p x y subtract →
      ∃ ni di, run = rational p ni di ∧ val p ni = n ∧ val p di = d) ∧
    (¬ AddSafe i j p x y subtract → HasError run) := by
  intro g a b n d run
  obtain ⟨xp, yp, hpr, _, _, _, _⟩ := (promoteR_spec i j p m x y).1 hc
  obtain ⟨ap, bp, hp, hav, hbv⟩ := (prom_promote_spec m x.den y.den).1 ⟨hc.2.1, hc.2.2.2⟩
  cases p with | bits pt =>
  change ap.val = rd i x at hav
  change bp.val = rd j y at hbv
  have hg' : (Nat.gcd ap.val.natAbs bp.val.natAbs : Int) = g := by rw [hav, hbv]
  obtain ⟨xd, yd, hdg, hxd, hyd, _, _, _, _, _, _, _⟩ := (dgBits_spec ap bp).2 (hg' ▸ hg)
  rw [hg', hav] at hxd
  rw [hg', hbv] at hyd
  let chop := fun a b : JInt pt => if subtract then m.prom.opsP.checkedSub a b
    else m.prom.opsP.checkedAdd a b
  have hrun : run = (do
    let a ← m.prom.checkedMulXP x.num yd
    let b ← m.prom.checkedMulYP y.num xd
    let n ← chop a b
    let d ← m.prom.checkedMulXP x.den yd
    rational (.bits pt) n d) := by
    cases subtract
    · simp only [Bool.false_eq_true, ite_false] at hshortcut
      have h := Except.ok.inj hshortcut
      simp [run, combination, add, addRatSource, hpr, h, hp, show dg (.bits pt) (.bits pt) = dgBits from rfl,
        hdg, chop]
    · simp only [ite_true] at hshortcut
      by_cases hx : rd i x = 0
      · rw [if_pos hx] at hshortcut
        cases hn : neg j y with
        | error e => simp [hn] at hshortcut
        | ok yn =>
          have h : eqR i j x yn = false := by simpa [hn] using hshortcut
          simp [run, combination, sub, subRatSource, hpr, hx, hn, h, hp,
            show dg (.bits pt) (.bits pt) = dgBits from rfl, hdg, chop]
      · simp [run, combination, sub, subRatSource, hpr, hx, hp,
          show dg (.bits pt) (.bits pt) = dgBits from rfl, hdg, chop]
  have ha := prom_checkedMulXP_spec m x.num yd hc.1
  have hb := prom_checkedMulYP_spec m y.num xd hc.2.2.1
  have hd := prom_checkedMulXP_spec m x.den yd hc.2.1
  change (((IntegerParameters.bits pt).fits (rn i x * yd.val) →
    ∃ v : JInt pt, m.prom.checkedMulXP x.num yd = .ok v ∧ v.val = rn i x * yd.val) ∧
    (¬ (IntegerParameters.bits pt).fits (rn i x * yd.val) → _)) at ha
  change (((IntegerParameters.bits pt).fits (rn j y * xd.val) →
    ∃ v : JInt pt, m.prom.checkedMulYP y.num xd = .ok v ∧ v.val = rn j y * xd.val) ∧
    (¬ (IntegerParameters.bits pt).fits (rn j y * xd.val) → _)) at hb
  change (((IntegerParameters.bits pt).fits (rd i x * yd.val) →
    ∃ v : JInt pt, m.prom.checkedMulXP x.den yd = .ok v ∧ v.val = rd i x * yd.val) ∧
    (¬ (IntegerParameters.bits pt).fits (rd i x * yd.val) → _)) at hd
  rw [hyd] at ha hd
  rw [hxd] at hb
  have hchop (av bv : JInt pt) (ha' : av.val = a) (hb' : bv.val = b) :
      ((IntegerParameters.bits pt).fits n → ∃ nv, chop av bv = .ok nv ∧ nv.val = n) ∧
      (¬ (IntegerParameters.bits pt).fits n → IsOverflow (chop av bv)) := by
    cases subtract
    · have h := opsP_checkedAdd_spec m av bv
      change (((IntegerParameters.bits pt).fits (av.val + bv.val) → _) ∧
        (¬ (IntegerParameters.bits pt).fits (av.val + bv.val) → _)) at h
      simpa only [n, Bool.false_eq_true, ite_false, chop, ← ha', ← hb',
        val, IntegerParameters.ops, jintOps] using h
    · have h := opsP_checkedSub_spec m av bv
      change (((IntegerParameters.bits pt).fits (av.val - bv.val) → _) ∧
        (¬ (IntegerParameters.bits pt).fits (av.val - bv.val) → _)) at h
      simpa only [n, ite_true, chop, ← ha', ← hb',
        val, IntegerParameters.ops, jintOps] using h
  constructor
  · intro h
    have hsafe : (IntegerParameters.bits pt).fits a ∧ (IntegerParameters.bits pt).fits b ∧
        (IntegerParameters.bits pt).fits n ∧ (IntegerParameters.bits pt).fits d := h.2.2.2.2
    obtain ⟨av, hav, hva⟩ := ha.1 hsafe.1
    obtain ⟨bv, hbv, hvb⟩ := hb.1 hsafe.2.1
    obtain ⟨nv, hn, hvn⟩ := (hchop av bv hva hvb).1 hsafe.2.2.1
    obtain ⟨dv, hd, hvd⟩ := hd.1 hsafe.2.2.2
    exact ⟨nv, dv, by simp [hrun, hav, hbv, hn, hd], hvn, hvd⟩
  · intro h
    by_cases hfa : (IntegerParameters.bits pt).fits a
    · obtain ⟨av, hav, hva⟩ := ha.1 hfa
      by_cases hfb : (IntegerParameters.bits pt).fits b
      · obtain ⟨bv, hbv, hvb⟩ := hb.1 hfb
        by_cases hfn : (IntegerParameters.bits pt).fits n
        · obtain ⟨nv, hn, _⟩ := (hchop av bv hva hvb).1 hfn
          obtain ⟨msg, he⟩ := hd.2 (fun hf => h ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hfa, hfb, hfn, hf⟩)
          exact ⟨.overflowError msg, by simp [hrun, hav, hbv, hn, he]⟩
        · obtain ⟨msg, he⟩ := (hchop av bv hva hvb).2 hfn
          exact ⟨.overflowError msg, by simp [hrun, hav, hbv, he]⟩
      · obtain ⟨msg, he⟩ := hb.2 hfb
        exact ⟨.overflowError msg, by simp [hrun, hav, he]⟩
    · obtain ⟨msg, he⟩ := ha.2 hfa
      exact ⟨.overflowError msg, by simp [hrun, he]⟩

private theorem combinationConversionError {T U P : Type} (i : IntegerParameters T)
    (j : IntegerParameters U) (p : IntegerParameters P) (m : PromotionParameters i j p)
    (x : Rational T) (y : Rational U) (hn : ¬ Converts i j p x y) :
    HasError (add m x y) ∧ HasError (sub m x y) := by
  obtain ⟨msg, h⟩ := (promoteR_spec i j p m x y).2 hn
  exact ⟨⟨.inexactError msg, by simp [add, addRatSource, h]⟩,
    ⟨.inexactError msg, by simp [sub, subRatSource, h]⟩⟩

private theorem combinationFinite {T U P : Type} (i : IntegerParameters T)
    (j : IntegerParameters U) (p : IntegerParameters P) (m : PromotionParameters i j p)
    (x : Rational T) (y : Rational U) (s : Bool) (hx : 0 < rd i x) (hy : 0 < rd j y) :
    FiniteOutcome p (combination m s x y)
      (if s then rn i x * rd j y - rn j y * rd i x else rn i x * rd j y + rn j y * rd i x)
      (rd i x * rd j y) (Converts i j p x y) (AddSafe i j p x y s) := by
  let G := Nat.gcd (rd i x).natAbs (rd j y).natAbs
  let g : Int := G
  have hg : 0 < g := Int.natCast_pos.mpr (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (by omega)))
  have hx0 : rd i x ≠ 0 := by omega
  have hshortcut : (if s then
      if rd i x = 0 then (neg j y).map (eqR i j x) else .ok false
      else .ok (decide (rd i x = 0) && eqR i j x y)) = .ok false := by cases s <;> simp [hx0]
  refine ⟨fun hn => ?_, fun hc hs => ?_, fun hc hn => ?_⟩
  · have h := combinationConversionError i j p m x y hn
    cases s
    · exact h.1
    · exact h.2
  · obtain ⟨n, d, hr, hn, hd⟩ :=
      (combinationTail i j p m x y s hc hshortcut (by omega)).1 hs
    have ha : (rd i x).tdiv g * g = rd i x :=
      tdiv_mul_cancel_of_dvd _ _ (Nat.gcd_dvd_left (rd i x).natAbs (rd j y).natAbs)
    have hb : (rd j y).tdiv g * g = rd j y :=
      tdiv_mul_cancel_of_dvd _ _ (Nat.gcd_dvd_right (rd i x).natAbs (rd j y).natAbs)
    have hdpos : 0 < (rd j y).tdiv g := by
      apply Int.lt_of_not_ge
      intro h
      have hh := Int.mul_nonpos_of_nonpos_of_nonneg h (Int.le_of_lt hg)
      rw [hb] at hh
      omega
    have hv : 0 < val p d := by rw [hd]; exact Int.mul_pos hx hdpos
    obtain ⟨q, hq, hrep⟩ := rational_pos_den_exact p n d hv
    refine ⟨q, hr.trans hq, ?_⟩
    have hscaled := represents_scale_pos hg hrep
    rw [hn, hd] at hscaled
    dsimp only [g, G] at ha hb hscaled
    cases s
    · simpa only [Bool.false_eq_true, ite_false, Int.add_mul, Int.mul_assoc, ha, hb] using hscaled
    · simpa only [ite_true, Int.sub_mul, Int.mul_assoc, ha, hb] using hscaled
  · exact (combinationTail i j p m x y s hc hshortcut (by omega)).2 hn

private theorem eqR_iff {T U : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (x : Rational T) (y : Rational U) :
    eqR i j x y = true ↔ rd i x = rd j y ∧ rn i x = rn j y := by
  cases i with | bits t =>
  cases j with | bits s =>
  have hd := JuliaLean.Proofs.base.int.eq_eq x.den y.den
  have hn := JuliaLean.Proofs.base.int.eq_eq x.num y.num
  change bwand (JuliaLean.base.int.eq x.den y.den) (JuliaLean.base.int.eq x.num y.num) = true ↔
    x.den.val = y.den.val ∧ x.num.val = y.num.val
  rw [hd, hn]
  by_cases hd : x.den.val = y.den.val <;> by_cases hn : x.num.val = y.num.val <;> simp [hd, hn, bwand]

private theorem promotedInfinity {T P : Type} (i : IntegerParameters T)
    (p : IntegerParameters P) (x : Rational T) (q : Rational P) (hx : Canonical i x)
    (hn : rn p q = rn i x) (hd : rd p q = rd i x) (hzero : rd i x = 0) :
    Represents p q (rn i x) 0 := by
  have hd0 := hd.trans hzero
  refine ⟨?_, by simp [hd0], fun h => (h rfl).elim, fun _ => ⟨hd0, congrArg intSign hn⟩⟩
  simpa only [Canonical, hn, hd] using hx

private theorem infinityCombination {T U P : Type} (i : IntegerParameters T)
    (j : IntegerParameters U) (p : IntegerParameters P) (m : PromotionParameters i j p)
    (x : Rational T) (y : Rational U) (s : Bool)
    (hc : Converts i j p x y)
    (hshortcut : (if s then
      if rd i x = 0 then (neg j y).map (eqR i j x) else .ok false
      else .ok (decide (rd i x = 0) && eqR i j x y)) = .ok false)
    (hg : (Nat.gcd (rd i x).natAbs (rd j y).natAbs : Int) ≠ 0)
    (target : Int)
    (hd : rd i x * (rd j y).tdiv (Nat.gcd (rd i x).natAbs (rd j y).natAbs : Int) = 0)
    (hn : (if s then
      rn i x * (rd j y).tdiv (Nat.gcd (rd i x).natAbs (rd j y).natAbs : Int) -
        rn j y * (rd i x).tdiv (Nat.gcd (rd i x).natAbs (rd j y).natAbs : Int)
      else
      rn i x * (rd j y).tdiv (Nat.gcd (rd i x).natAbs (rd j y).natAbs : Int) +
        rn j y * (rd i x).tdiv (Nat.gcd (rd i x).natAbs (rd j y).natAbs : Int)) = target)
    (ht : target ≠ 0) (hsafe : AddSafe i j p x y s) :
    ExactResult p (combination m s x y) target 0 := by
  obtain ⟨a, b, hrun, ha, hb⟩ := (combinationTail i j p m x y s hc hshortcut hg).1 hsafe
  have ha' := ha.trans hn
  have hb' := hb.trans hd
  cases p with | bits t =>
  change a.val = target at ha'
  change b.val = 0 at hb'
  have hne : a.val ≠ 0 := fun h => ht (ha'.symm.trans h)
  obtain ⟨q, hq, hqd, hqn, hnorm⟩ := (constructor_nonfinite_aux t a b).2 hne hb'
  refine ⟨q, hrun.trans hq, hnorm, ?_, fun h => (h rfl).elim, ?_⟩
  · change q.num.val * 0 = target * q.den.val
    simp [hqd]
  · intro _
    change q.den.val = 0 ∧ intSign q.num.val = intSign target
    refine ⟨hqd, ?_⟩
    rw [hqn, ha']
    unfold intSign
    by_cases hneg : target < 0
    · simp [hneg]
    · simp [hneg, show 0 < target by omega]

private theorem fitsZero {P : Type} (p : IntegerParameters P) : p.fits 0 := by
  cases p with | bits t =>
  exact ⟨CoreLemmas.min_le_zero t, CoreLemmas.zero_le_max t⟩

private theorem numeratorNonzero {T : Type} (i : IntegerParameters T) (x : Rational T)
    (hx : Canonical i x) (hz : rd i x = 0) : rn i x ≠ 0 := by
  intro hn
  have hg := hx.2
  simp [hn, hz] at hg

private theorem infinityBoth {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p)
    (x : Rational T) (y : Rational U) (hx : Canonical i x)
    (hc : Converts i j p x y)
    (hxd : rd i x = 0) (hyd : rd j y = 0) :
    ((rn i x = rn j y → ExactResult p (add m x y) (rn i x) 0) ∧
     (rn i x ≠ rn j y → HasError (add m x y))) ∧
    ∀ yn, neg j y = .ok yn → rd j yn = 0 →
      (rn i x = rn j yn → ExactResult p (sub m x y) (rn i x) 0) ∧
      (rn i x ≠ rn j yn → HasError (sub m x y)) := by
  obtain ⟨xp, yp, hpr, hxn, hxd', _, _⟩ := (promoteR_spec i j p m x y).1 hc
  have hrep := promotedInfinity i p x xp hx hxn hxd' hxd
  obtain ⟨a, b, hp, ha, hb⟩ :=
    (prom_promote_spec m x.den y.den).1 ⟨hc.2.1, hc.2.2.2⟩
  cases p with | bits t =>
  change a.val = rd i x at ha
  change b.val = rd j y at hb
  have hg : (Nat.gcd a.val.natAbs b.val.natAbs : Int) = 0 := by rw [ha, hb, hxd, hyd]; decide
  have hfail : dg (.bits t) (.bits t) a b = .error .divideError := (dgBits_spec a b).1 hg
  have eqFalse (z : Rational U) (hn : rn i x ≠ rn j z) : eqR i j x z = false :=
    Bool.eq_false_iff.mpr (fun h => hn ((eqR_iff i j x z).mp h).2)
  have eqTrue (z : Rational U) (hz : rd j z = 0) (hn : rn i x = rn j z) : eqR i j x z = true :=
    (eqR_iff i j x z).mpr ⟨hxd.trans hz.symm, hn⟩
  refine ⟨⟨?_, ?_⟩, fun yn hneg hz => ⟨?_, ?_⟩⟩
  · intro hn
    exact ⟨xp, by simp [add, addRatSource, hpr, hxd, eqTrue y hyd hn], hrep⟩
  · intro hn
    exact ⟨.divideError, by simp [add, addRatSource, hpr, hxd, eqFalse y hn, hp, hfail]⟩
  · intro hn
    exact ⟨xp, by simp [sub, subRatSource, hpr, hxd, hneg, eqTrue yn hz hn], hrep⟩
  · intro hn
    exact ⟨.divideError, by simp [sub, subRatSource, hpr, hxd, hneg, eqFalse yn hn, hp, hfail]⟩

theorem rationalAddSubExact_proven : JuliaLean.Statements.rational.Layer11.add_sub_exact := by
  intro T U P i j p m x y hx _
  refine ⟨fun hp hq => ⟨combinationFinite i j p m x y false hp hq,
    combinationFinite i j p m x y true hp hq⟩, ?_, ?_, combinationConversionError i j p m x y⟩
  · intro hc hd he hn
    exact (infinityBoth i j p m x y hx hc hd he).1.1 hn
  · intro hc hd he hn
    exact (infinityBoth i j p m x y hx hc hd he).1.2 hn

private theorem positiveTdivAbs (v : Int) (hv : 0 < v) : v.tdiv (v.natAbs : Int) = 1 := by
  rw [Int.natAbs_of_nonneg (Int.le_of_lt hv), Int.tdiv_eq_ediv_of_nonneg (Int.le_of_lt hv)]
  exact Int.ediv_self (Int.ne_of_gt hv)

private theorem infinityLeft {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p)
    (x : Rational T) (y : Rational U) (hx : Canonical i x)
    (hc : Converts i j p x y) (hxd : rd i x = 0) (hyd : 0 < rd j y)
    (s : Bool) (hshortcut : (if s then
      if rd i x = 0 then (neg j y).map (eqR i j x) else .ok false
      else .ok (decide (rd i x = 0) && eqR i j x y)) = .ok false) :
    ExactResult p (combination m s x y) (rn i x) 0 := by
  have hg : (Nat.gcd (rd i x).natAbs (rd j y).natAbs : Int) = rd j y := by
    simp only [hxd, Int.natAbs_zero, Nat.gcd_zero_left, Int.natAbs_of_nonneg (Int.le_of_lt hyd)]
  have ht : (rd j y).tdiv (Nat.gcd (rd i x).natAbs (rd j y).natAbs : Int) = 1 := by
    simpa [hxd] using positiveTdivAbs (rd j y) hyd
  have hz : (rd i x).tdiv (Nat.gcd (rd i x).natAbs (rd j y).natAbs : Int) = 0 := by simp [hxd]
  have hsafe : AddSafe i j p x y s := by
    refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, ?_, ?_, ?_, ?_⟩
    · simpa only [ht, Int.mul_one] using hc.1
    · simpa only [hz, Int.mul_zero] using fitsZero p
    · cases s <;> simpa [ht, hz] using hc.1
    · simpa only [hxd, Int.zero_mul] using fitsZero p
  apply infinityCombination i j p m x y s hc hshortcut (by omega) (rn i x)
    (by simp [hxd]) _ (numeratorNonzero i x hx hxd) hsafe
  cases s <;> simp [ht, hz]

private theorem infinityRight {T U P : Type} (i : IntegerParameters T) (j : IntegerParameters U)
    (p : IntegerParameters P) (m : PromotionParameters i j p)
    (x : Rational T) (y : Rational U) (hy : Canonical j y)
    (hc : Converts i j p x y) (hxd : 0 < rd i x) (hyd : rd j y = 0) (s : Bool) :
    let n := if s then -(rn j y) else rn j y
    (p.fits (n * rd i x) → ExactResult p (combination m s x y) n 0) ∧
    (¬ p.fits (n * rd i x) → HasError (combination m s x y)) := by
  intro n
  have hg : (Nat.gcd (rd i x).natAbs (rd j y).natAbs : Int) = rd i x := by
    simp only [hyd, Int.natAbs_zero, Nat.gcd_zero_right, Int.natAbs_of_nonneg (Int.le_of_lt hxd)]
  have ht : (rd i x).tdiv (Nat.gcd (rd i x).natAbs (rd j y).natAbs : Int) = 1 := by
    simpa [hyd] using positiveTdivAbs (rd i x) hxd
  have hz : (rd j y).tdiv (Nat.gcd (rd i x).natAbs (rd j y).natAbs : Int) = 0 := by simp [hyd]
  have hs : (if s then
    if rd i x = 0 then (neg j y).map (eqR i j x) else .ok false
    else .ok (decide (rd i x = 0) && eqR i j x y)) = .ok false := by
    cases s <;> simp [show rd i x ≠ 0 by omega]
  have hyAbs : (rn j y).natAbs = 1 := by simpa [hyd] using hy.2
  have hnAbs : n.natAbs = 1 := by cases s <;> simp [n, hyAbs]
  have hnCases : n = 1 ∨ n = -1 := by omega
  have hfit : p.fits n ↔ p.fits (n * rd i x) := by
    rcases hnCases with hh | hh
    · rw [hh, Int.one_mul]
      exact ⟨fun _ => hc.2.1, fun _ => by
        cases p with | bits t =>
        exact ⟨Int.le_trans (CoreLemmas.min_le_zero t) (by decide), CoreLemmas.one_le_max t⟩⟩
    · have hb := hc.2.1
      rw [hh, Int.neg_one_mul]
      cases p with | bits t =>
      change t.min ≤ -1 ∧ -1 ≤ t.max ↔ t.min ≤ -rd i x ∧ -rd i x ≤ t.max
      change t.min ≤ rd i x ∧ rd i x ≤ t.max at hb
      have hmax := CoreLemmas.zero_le_max t
      cases ht : t.signed
      · have hm := CoreLemmas.min_eq_zero_of_unsigned ht
        omega
      · have hm := CoreLemmas.max_lt_neg_min_of_signed ht
        omega
  have hnum : (if s then
      rn i x * (rd j y).tdiv (Nat.gcd (rd i x).natAbs (rd j y).natAbs : Int) -
        rn j y * (rd i x).tdiv (Nat.gcd (rd i x).natAbs (rd j y).natAbs : Int)
      else
      rn i x * (rd j y).tdiv (Nat.gcd (rd i x).natAbs (rd j y).natAbs : Int) +
        rn j y * (rd i x).tdiv (Nat.gcd (rd i x).natAbs (rd j y).natAbs : Int)) = n := by
    cases s <;> simp [n, hz, ht]
  have hsafe : AddSafe i j p x y s ↔ p.fits n := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hh := h.2.2.2.2.2.2.1
      rw [← hnum]
      exact hh
    · refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, ?_, ?_, ?_, ?_⟩
      · simpa only [hz, Int.mul_zero] using fitsZero p
      · simpa only [ht, Int.mul_one] using hc.2.2.1
      · rw [hnum]; exact h
      · simpa only [hz, Int.mul_zero] using fitsZero p
  have hg0 : (Nat.gcd (rd i x).natAbs (rd j y).natAbs : Int) ≠ 0 := by omega
  refine ⟨fun hf => ?_, fun hn => ?_⟩
  · exact infinityCombination i j p m x y s hc hs hg0 n (by simp [hz])
      hnum (by omega) (hsafe.mpr (hfit.mpr hf))
  · exact (combinationTail i j p m x y s hc hs hg0).2
      (fun h => hn (hfit.mp (hsafe.mp h)))

theorem rationalExtendedAddSub_proven : JuliaLean.Statements.rational.Layer11.extended_add_sub := by
  intro T U P i j p m x y hx hy
  have negError (hc : Converts i j p x y) (hd : rd i x = 0)
      (hn : ¬ j.fits (-rn j y)) : HasError (sub m x y) := by
    obtain ⟨msg, he⟩ := (unary_spec_aux j y hy).2.1 hn
    obtain ⟨xp, yp, hp, _, _, _, _⟩ := (promoteR_spec i j p m x y).1 hc
    exact ⟨.overflowError msg, by simp [sub, subRatSource, hp, hd, he]⟩
  refine ⟨combinationConversionError i j p m x y, fun hc => ⟨?_, ?_, ?_⟩⟩
  · intro hd he
    have hne (z : Rational U) (hz : 0 < rd j z) : eqR i j x z = false :=
      Bool.eq_false_iff.mpr (fun h => by
        have heq := (eqR_iff i j x z).mp h |>.1
        omega)
    refine ⟨infinityLeft i j p m x y hx hc hd he false (by simp [hd, hne y he]),
      ?_, negError hc hd⟩
    intro hn
    obtain ⟨yn, hneg, _, hden⟩ := (unary_spec_aux j y hy).1 hn
    have hpos : 0 < rd j yn := hden ▸ he
    exact infinityLeft i j p m x y hx hc hd he true (by simp [hd, hneg, hne yn hpos])
  · intro hd he
    have ha := infinityRight i j p m x y hy hc hd he false
    have hb := infinityRight i j p m x y hy hc hd he true
    exact ⟨ha.1, ha.2, hb.1, hb.2⟩
  · intro hd he
    refine ⟨?_, negError hc hd⟩
    intro hn
    obtain ⟨yn, hneg, hnum, hden⟩ := (unary_spec_aux j y hy).1 hn
    simpa only [hnum] using (infinityBoth i j p m x y hx hc hd he).2 yn hneg (hden.trans he)

private theorem sameWidthConvert {t : IntTy} (x : JInt t) (name : String) :
    JInt.convert name t x.val = .ok x := CoreLemmas.convert_of_fits x.property

private theorem sameWidth (t : IntTy) : t.promote t = t := by cases t <;> rfl

private theorem sameWidthMultiplication (t : IntTy) :
    HEq (jintPromoteOps t t).checkedMulXY (samePromoteOps (jintOps t)).checkedMulXY := by
  cases t <;> apply heq_of_eq <;> funext x y <;>
    change (do
      let ab ← (jintPromoteOps _ _).promote x y
      checkedMul ab.1 ab.2) = checkedMul x y <;>
    change (do
      let ab ← (do
        let a ← JInt.convert _ _ x.val
        let b ← JInt.convert _ _ y.val
        pure (a, b))
      checkedMul ab.1 ab.2) = checkedMul x y <;>
    simp only [sameWidthConvert, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem sameWidthPromote (t : IntTy) :
    HEq (jintPromoteOps t t).promote (samePromoteOps (jintOps t)).promote := by
  cases t <;> apply heq_of_eq <;> funext x y <;>
    change (do
      let a ← JInt.convert _ _ x.val
      let b ← JInt.convert _ _ y.val
      return (a, b)) = .ok (x, y) <;>
    simp only [sameWidthConvert, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem sameWidthMixedMul (t : IntTy) :
    HEq (jintPromoteOps t t).checkedMulXP (samePromoteOps (jintOps t)).checkedMulXP := by
  cases t <;> apply heq_of_eq <;> funext x y <;>
    change (do let a ← JInt.convert _ _ x.val; checkedMul a y) = checkedMul x y <;>
    simp only [sameWidth, sameWidthConvert, Bind.bind, Except.bind]

private theorem sameWidthPromotePX (t : IntTy) :
    HEq (jintPromoteOps t t).promotePX (samePromoteOps (jintOps t)).promotePX := by
  cases t <;> apply heq_of_eq <;> funext x y <;>
    change (do let b ← JInt.convert _ _ y.val; return (x, b)) = .ok (x, y) <;>
    simp only [sameWidth, sameWidthConvert, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem finiteDivision {T U P : Type} (i : IntegerParameters T)
    (j : IntegerParameters U) (p : IntegerParameters P) (m : PromotionParameters i j p)
    (x : Rational T) (y : Rational U) (hx : Canonical i x) (hy : Canonical j y) :
    FiniteDivisionAt i j p x y (divRatRatSource m.prom (dg p p) x y) := by
  cases m with
  | bits t s => exact finiteDivisionBits t s x y hx hy
  | same i =>
    cases i with | bits t =>
    have h := finiteDivisionBits t t x y hx hy
    have hp := sameWidthPromote t
    cases t <;> replace hp := eq_of_heq hp <;>
      simp only [PromotionParameters.prom, divRatRatSource, hp] at h ⊢ <;>
      exact h

theorem rationalFiniteProductsAndQuotients_proven :
    JuliaLean.Statements.rational.Layer11.finite_products_and_quotients := by
  intro T U P i j p m x y hx hy
  have hm := multiplication_exact_proven i j p m x y hx hy
  have hd := finiteDivision i j p m x y hx hy
  refine ⟨fun hn => ⟨hm.1 hn, hd.1 hn⟩, fun hc hxd hyd => ?_⟩
  exact ⟨(hm.2 hc).1, (hm.2 hc).2, (hd.2 hc hxd hyd).1, (hd.2 hc hxd hyd).2⟩

theorem rationalScalarArithmetic_proven :
    JuliaLean.Statements.rational.Layer11.scalar_arithmetic := by
  intro T U P i j p m x k hx
  cases m with
  | bits t s => exact MixedProof.scalar_arithmetic_bits t s x k hx
  | same i =>
    cases i with | bits t =>
    have h := MixedProof.scalar_arithmetic_bits t t x k hx
    have hp := sameWidthPromote t
    have hm := sameWidthMultiplication t
    have hxp := sameWidthMixedMul t
    have hpx := sameWidthPromotePX t
    have hc : HEq (JInt.convert (t.promote t).name (t.promote t) x.num.val)
        (Except.ok x.num : Jl (JInt t)) := by
      cases t <;> exact heq_of_eq (sameWidthConvert x.num _)
    cases t <;> replace hc := eq_of_heq hc <;>
      replace hp := eq_of_heq hp <;> replace hm := eq_of_heq hm <;>
      replace hxp := eq_of_heq hxp <;> replace hpx := eq_of_heq hpx <;>
      simp only [JuliaLean.Statements.rational.Layer11.scalarAdd,
        JuliaLean.Statements.rational.Layer11.scalarSub, PromotionParameters.prom,
        rationalIntegerOpSource, mulRatIntSource, divRatIntSource, hp, hm, hxp, hpx] at h ⊢ <;>
      simp only [jintPromoteOps, samePromoteOps, IntegerParameters.ops] at h ⊢ <;>
      simp only [hc, Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢ <;>
      exact h

theorem rationalArithmeticExact_proven :
    JuliaLean.Statements.rational.Layer11.prop_rational_arithmetic_exact :=
  ⟨rationalAddSubExact_proven, rationalScalarArithmetic_proven, rationalExtendedAddSub_proven,
    rationalFiniteProductsAndQuotients_proven, multiplication_exact_proven,
    JuliaLean.Derived.Topic4.Group19.g19RationalArithmeticIntegerLeft,
    JuliaLean.Derived.Topic4.Group19.g19RationalArithmeticIntegerLeftQuotient⟩

theorem rationalArithmeticExactReasonable_proven :
    JuliaLean.Statements.rational.Layer11.RationalArithmeticExactReasonable :=
  RationalArithmeticExactReasonable_weaken rationalArithmeticExact_proven

end JuliaLean.Proofs.base.rational.Layer11
