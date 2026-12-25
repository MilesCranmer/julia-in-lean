import JuliaLean.Proofs.base.rational.NativeOutcomeProofs

/-!
Complex integer exact division, `//(x::Complex{<:Integer}, y::Complex{<:Integer})`
(base/rational.jl:144-152), for every native component-type pair. The proof
follows the installed integer/complex proof in `NativeOutcomeProofs`, with a
general imaginary numerator component.
-/

namespace JuliaLean.Proofs.base.rational.ComplexIntegerDivisionPart2

open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas
open JuliaLean.Proofs.base.int

private def cid_core {p : IntTy}
    (a b c d : JInt p) : Jl (JuliaLean.base.complex.Complex (Rat p)) := do
  let (cr, dr) ← divgcdMixed c d
  let c2 ← checkedMul c cr
  let d2 ← checkedMul d dr
  let den ← checkedAdd c2 d2
  let ac ← checkedMul a cr
  let bd ← checkedMul b dr
  let re ← checkedAdd ac bd
  let bc ← checkedMul b cr
  let ad ← checkedMul a dr
  let negAD ← checkedNeg ad
  let im ← checkedAdd bc negAD
  let qr ← rationalSameBitsSource re den
  let qi ← rationalSameBitsSource im den
  pure ⟨qr, qi⟩

private theorem cid_convert_self {t : IntTy} (x : JInt t) :
    JuliaLean.base.int.convert t x = .ok x := by
  unfold JuliaLean.base.int.convert
  rw [convert_of_fits x.property]

private theorem cid_mul_outcome {p : IntTy} (a b : JInt p) :
    (∃ z, checkedMul a b = .ok z ∧ z.val = a.val * b.val) ∨
      ∃ message, checkedMul a b = .error (.overflowError message) := by
  have h := JuliaLean.Proofs.base.checked.mulExact p a b
  unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at h
  split at h
  · exact Or.inl h
  · right
    cases hr : checkedMul a b with
    | ok z =>
        change JuliaLean.base.checked.checkedMulBits a b = .ok z at hr
        rw [hr] at h
        simp [JuliaLean.Proofs.base.checked.Overflowed] at h
    | error e =>
        change JuliaLean.base.checked.checkedMulBits a b = .error e at hr
        rw [hr] at h
        cases e <;> simp_all [checkedMul, JuliaLean.Proofs.base.checked.Overflowed]

private theorem cid_neg_outcome {p : IntTy} (a : JInt p) :
    (∃ z, checkedNeg a = .ok z ∧ z.val = -a.val) ∨
      ∃ message, checkedNeg a = .error (.overflowError message) := by
  have h := JuliaLean.Proofs.base.checked.negExact p a
  unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at h
  split at h
  · exact Or.inl h
  · right
    cases hr : checkedNeg a with
    | ok z =>
        change JuliaLean.base.checked.checkedNegBits a = .ok z at hr
        rw [hr] at h
        simp [JuliaLean.Proofs.base.checked.Overflowed] at h
    | error e =>
        change JuliaLean.base.checked.checkedNegBits a = .error e at hr
        rw [hr] at h
        cases e <;> simp_all [checkedNeg, JuliaLean.Proofs.base.checked.Overflowed]

private theorem cid_add_outcome {p : IntTy} (a b : JInt p) :
    (∃ z, checkedAdd a b = .ok z ∧ z.val = a.val + b.val) ∨
      ∃ message, checkedAdd a b = .error (.overflowError message) := by
  have h := JuliaLean.Proofs.base.checked.addExact p a b
  unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at h
  split at h
  · exact Or.inl h
  · right
    generalize he : JuliaLean.base.checked.checkedAddBits a b = result at h
    change ∃ message, JuliaLean.base.checked.checkedAddBits a b = .error (.overflowError message)
    rw [he]
    cases result with
    | ok z => cases h
    | error error => cases error <;> simp_all [JuliaLean.Proofs.base.checked.Overflowed]

private theorem cid_mul_of_fits {p : IntTy} (a b : JInt p)
    (hfit : Fits p (a.val * b.val)) :
    ∃ z, checkedMul a b = .ok z ∧ z.val = a.val * b.val := by
  have h := JuliaLean.Proofs.base.checked.mulExact p a b
  unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at h
  change p.min ≤ a.val * b.val ∧ a.val * b.val ≤ p.max at hfit
  rw [if_pos hfit] at h
  exact h

private theorem cid_neg_of_fits {p : IntTy} (a : JInt p)
    (hfit : Fits p (-a.val)) :
    ∃ z, checkedNeg a = .ok z ∧ z.val = -a.val := by
  have h := JuliaLean.Proofs.base.checked.negExact p a
  unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at h
  change p.min ≤ -a.val ∧ -a.val ≤ p.max at hfit
  rw [if_pos hfit] at h
  exact h

private theorem cid_add_of_fits {p : IntTy} (a b : JInt p)
    (hfit : Fits p (a.val + b.val)) :
    ∃ z, checkedAdd a b = .ok z ∧ z.val = a.val + b.val := by
  have h := JuliaLean.Proofs.base.checked.addExact p a b
  unfold JuliaLean.Proofs.base.checked.ExactOrOverflow at h
  change p.min ≤ a.val + b.val ∧ a.val + b.val ≤ p.max at hfit
  rw [if_pos hfit] at h
  exact h

private theorem cid_square_nonnegative (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using Int.mul_nonneg hneg hneg

private theorem cid_square_positive (x : Int) (hx : x ≠ 0) : 0 < x * x := by
  by_cases hpos : 0 < x
  · exact Int.mul_pos hpos hpos
  · have hneg : 0 < -x := by omega
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using Int.mul_pos hneg hneg

/-- A positive denominator never makes the native same-type constructor fail:
the canonical reduced pair is the gcd quotient, which fits the component type. -/
private theorem cid_positive_constructor {p : IntTy}
    (n d : JInt p) (hd : 0 < d.val) :
    ∃ q, rationalSameBitsSource n d = .ok q ∧
      Normalized q ∧ 0 < q.den.val ∧ q.num.val * d.val = n.val * q.den.val := by
  cases hrun : rationalSameBitsSource n d with
  | ok q =>
      obtain ⟨hnorm, hratio, hpositive⟩ :=
        JuliaLean.Proofs.base.rational.Models2Group10.rational_native_constructor_success
          n d q hrun
      exact ⟨q, rfl, hnorm, hpositive hd, hratio⟩
  | error e =>
      exfalso
      have hnz : ¬ (n.val = 0 ∧ d.val = 0) := fun hz => by
        have hd0 := hz.2
        omega
      have hg : (Nat.gcd n.val.natAbs d.val.natAbs : Int) ≠ 0 := by
        intro hz
        have hzNat : Nat.gcd n.val.natAbs d.val.natAbs = 0 := by omega
        have hdabs := (Nat.gcd_eq_zero_iff.mp hzNat).2
        have hd0 := Int.natAbs_eq_zero.mp hdabs
        omega
      obtain ⟨a, b, _hab, _ha, _hb, _haAbs, _hbAbs, _hcop, haMul, hbMul,
          _hcross, _haSign, _hbSign⟩ := (dgBits_spec n d).2 hg
      let g : Int := Nat.gcd n.val.natAbs d.val.natAbs
      have hg' : g ≠ 0 := hg
      have haDiv : n.val / (Nat.gcd n.val.natAbs d.val.natAbs : Int) = a.val := by
        calc
          n.val / g = (a.val * g) / g :=
            congrArg (fun value : Int => value / g) haMul.symm
          _ = a.val := by simp [hg']
      have hbDiv : d.val / (Nat.gcd n.val.natAbs d.val.natAbs : Int) = b.val := by
        calc
          d.val / g = (b.val * g) / g :=
            congrArg (fun value : Int => value / g) hbMul.symm
          _ = b.val := by simp [hg']
      have hdNeg : ¬ d.val < 0 := by omega
      have hout := JuliaLean.Proofs.base.rational.Models2Group10.RationalSameNative_proven p n d
      change JuliaLean.Proofs.base.rational.Models2Group10.NativeRationalCanonicalOutcome
        p n.val d.val (JuliaLean.base.abstractarray.liftJulia (rationalSameBitsSource n d)) at hout
      rw [hrun] at hout
      unfold JuliaLean.Proofs.base.rational.Models2Group10.NativeRationalCanonicalOutcome at hout
      rw [if_neg hnz] at hout
      simp only [hdNeg, ite_false, haDiv, hbDiv, JuliaLean.base.abstractarray.liftJulia,
        Except.mapError] at hout
      exact hout.1 ⟨a.property, b.property⟩

private theorem cid_safe {p : IntTy}
    (a b c d : JInt p)
    (hne : c.val ≠ 0 ∨ d.val ≠ 0)
    (hfit : ComplexQuotientFits p a.val b.val c.val d.val) :
    ∃ q, cid_core a b c d = .ok q ∧
      RepresentsFinite q.re (a.val * c.val + b.val * d.val) (c.val ^ 2 + d.val ^ 2) ∧
      RepresentsFinite q.im (b.val * c.val - a.val * d.val) (c.val ^ 2 + d.val ^ 2) := by
  have hg : (Nat.gcd c.val.natAbs d.val.natAbs : Int) ≠ 0 := by
    intro hz
    have hzNat : Nat.gcd c.val.natAbs d.val.natAbs = 0 := by omega
    obtain ⟨hc, hd⟩ := Nat.gcd_eq_zero_iff.mp hzNat
    rcases hne with h | h
    · exact h (Int.natAbs_eq_zero.mp hc)
    · exact h (Int.natAbs_eq_zero.mp hd)
  obtain ⟨cr, dr, hpair, hcr, hdr, hcrAbs, hdrAbs, hcop, hcrMul, hdrMul,
      hcross, hcrSign, hdrSign⟩ := (dgBits_spec c d).2 hg
  have hdiv : divgcdMixed c d = .ok (cr, dr) := by
    rw [JuliaLean.Derived.Topic10.Group2.g20DivgcdMixed_eq_dgBits, hpair]
  have hfit' :
      Fits p (c.val * cr.val) ∧ Fits p (d.val * dr.val) ∧
      Fits p (c.val * cr.val + d.val * dr.val) ∧
      Fits p (a.val * cr.val) ∧ Fits p (b.val * dr.val) ∧
      Fits p (a.val * cr.val + b.val * dr.val) ∧
      Fits p (b.val * cr.val) ∧ Fits p (a.val * dr.val) ∧
      Fits p (-(a.val * dr.val)) ∧ Fits p (b.val * cr.val - a.val * dr.val) := by
    simpa only [ComplexQuotientFits, ← hcr, ← hdr] using hfit
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := hfit'
  obtain ⟨c2, hc2, hc2v⟩ := cid_mul_of_fits c cr f1
  obtain ⟨d2, hd2, hd2v⟩ := cid_mul_of_fits d dr f2
  obtain ⟨den, hden, hdenv⟩ := cid_add_of_fits c2 d2
    (by simpa only [hc2v, hd2v] using f3)
  obtain ⟨ac, hac, hacv⟩ := cid_mul_of_fits a cr f4
  obtain ⟨bd, hbd, hbdv⟩ := cid_mul_of_fits b dr f5
  obtain ⟨re, hre, hrev⟩ := cid_add_of_fits ac bd
    (by simpa only [hacv, hbdv] using f6)
  obtain ⟨bc, hbc, hbcv⟩ := cid_mul_of_fits b cr f7
  obtain ⟨ad, had, hadv⟩ := cid_mul_of_fits a dr f8
  obtain ⟨negAD, hneg, hnegv⟩ := cid_neg_of_fits ad
    (by simpa only [hadv] using f9)
  obtain ⟨im, him, himv⟩ := cid_add_of_fits bc negAD
    (by simpa only [hbcv, hnegv, hadv, Int.sub_eq_add_neg] using f10)
  have hdenvalue : den.val = c.val * cr.val + d.val * dr.val := by
    simpa only [hc2v, hd2v] using hdenv
  have hrevalue : re.val = a.val * cr.val + b.val * dr.val := by
    simpa only [hacv, hbdv] using hrev
  have himvalue : im.val = b.val * cr.val + -(a.val * dr.val) := by
    simpa only [hbcv, hnegv, hadv] using himv
  let g : Int := Nat.gcd c.val.natAbs d.val.natAbs
  have hcg : cr.val * g = c.val := hcrMul
  have hdg : dr.val * g = d.val := hdrMul
  have hgpos : 0 < g := by dsimp only [g]; omega
  have hscaled : den.val * g = c.val ^ 2 + d.val ^ 2 := by
    rw [hdenvalue, Int.add_mul]
    dsimp only [g]
    simp only [Int.mul_assoc, hcrMul, hdrMul, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have hnormPositive : 0 < c.val ^ 2 + d.val ^ 2 := by
    have hc := cid_square_nonnegative c.val
    have hd := cid_square_nonnegative d.val
    rcases hne with h | h
    · have hp := cid_square_positive c.val h
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      omega
    · have hp := cid_square_positive d.val h
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      omega
  have hdenPositive : 0 < den.val := by
    by_cases hpos : 0 < den.val
    · exact hpos
    exfalso
    have hm := Int.mul_le_mul_of_nonneg_right (by omega : den.val ≤ 0)
      (by omega : 0 ≤ g)
    rw [Int.zero_mul, hscaled] at hm
    omega
  obtain ⟨qr, hqr, hqrNorm, hqrPositive, hqrValue⟩ :=
    cid_positive_constructor re den hdenPositive
  obtain ⟨qi, hqi, hqiNorm, hqiPositive, hqiValue⟩ :=
    cid_positive_constructor im den hdenPositive
  refine ⟨⟨qr, qi⟩, ?_, ⟨hqrNorm, hqrPositive, ?_⟩,
    ⟨hqiNorm, hqiPositive, ?_⟩⟩
  · simp only [cid_core, hdiv, hc2, hd2, hden,
      hac, hbd, hre, hbc, had, hneg, him, hqr, hqi,
      bind, pure, Except.bind, Except.pure]
  · calc
      qr.num.val * (c.val ^ 2 + d.val ^ 2) = (qr.num.val * den.val) * g := by
        rw [← hscaled, Int.mul_assoc]
      _ = (re.val * qr.den.val) * g := congrArg (fun v : Int => v * g) hqrValue
      _ = (a.val * c.val + b.val * d.val) * qr.den.val := by
        rw [hrevalue, ← hcg, ← hdg]
        first
          | (rw [Int.mul_right_comm, Int.add_mul, Int.mul_assoc, Int.mul_assoc]; done)
          | (simp only [Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]; done)
          | simp [Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  · calc
      qi.num.val * (c.val ^ 2 + d.val ^ 2) = (qi.num.val * den.val) * g := by
        rw [← hscaled, Int.mul_assoc]
      _ = (im.val * qi.den.val) * g := congrArg (fun v : Int => v * g) hqiValue
      _ = (b.val * c.val - a.val * d.val) * qi.den.val := by
        rw [himvalue, ← hcg, ← hdg]
        first
          | (rw [Int.mul_right_comm, Int.add_mul, Int.neg_mul, Int.mul_assoc, Int.mul_assoc,
              Int.sub_eq_add_neg]; done)
          | (simp only [Int.add_mul, Int.sub_eq_add_neg, Int.neg_mul, Int.mul_assoc,
              Int.mul_comm, Int.mul_left_comm]; done)
          | simp [Int.add_mul, Int.sub_eq_add_neg, Int.neg_mul, Int.mul_assoc,
              Int.mul_comm, Int.mul_left_comm]

private theorem cid_unsafe {p : IntTy}
    (a b c d : JInt p) (hne : c.val ≠ 0 ∨ d.val ≠ 0)
    (hfit : ¬ ComplexQuotientFits p a.val b.val c.val d.val) :
    ∃ message, cid_core a b c d = .error (.overflowError message) := by
  classical
  apply Classical.byContradiction
  intro hno
  have hg : (Nat.gcd c.val.natAbs d.val.natAbs : Int) ≠ 0 := by
    intro hz
    have hzNat : Nat.gcd c.val.natAbs d.val.natAbs = 0 := by omega
    obtain ⟨hc, hd⟩ := Nat.gcd_eq_zero_iff.mp hzNat
    rcases hne with h | h
    · exact h (Int.natAbs_eq_zero.mp hc)
    · exact h (Int.natAbs_eq_zero.mp hd)
  obtain ⟨cr, dr, hpair, hcr, hdr, hcrAbs, hdrAbs, hcop, hcrMul, hdrMul,
      hcross, hcrSign, hdrSign⟩ := (dgBits_spec c d).2 hg
  have hdiv : divgcdMixed c d = .ok (cr, dr) := by
    rw [JuliaLean.Derived.Topic10.Group2.g20DivgcdMixed_eq_dgBits, hpair]
  obtain ⟨c2, hc2, hc2v⟩ : ∃ z, checkedMul c cr = .ok z ∧ z.val = c.val * cr.val := by
    rcases cid_mul_outcome c cr with h | ⟨message, he⟩
    · exact h
    · apply False.elim
      apply hno
      exact ⟨message, by
        simp only [cid_core, hdiv, he,
          bind, Except.bind]⟩
  obtain ⟨d2, hd2, hd2v⟩ : ∃ z, checkedMul d dr = .ok z ∧ z.val = d.val * dr.val := by
    rcases cid_mul_outcome d dr with h | ⟨message, he⟩
    · exact h
    · apply False.elim
      apply hno
      exact ⟨message, by
        simp only [cid_core, hdiv, hc2, he,
          bind, Except.bind]⟩
  obtain ⟨den, hden, hdenv⟩ : ∃ z, checkedAdd c2 d2 = .ok z ∧ z.val = c2.val + d2.val := by
    rcases cid_add_outcome c2 d2 with h | ⟨message, he⟩
    · exact h
    · apply False.elim
      apply hno
      exact ⟨message, by
        simp only [cid_core, hdiv, hc2, hd2, he,
          bind, Except.bind]⟩
  obtain ⟨ac, hac, hacv⟩ : ∃ z, checkedMul a cr = .ok z ∧ z.val = a.val * cr.val := by
    rcases cid_mul_outcome a cr with h | ⟨message, he⟩
    · exact h
    · apply False.elim
      apply hno
      exact ⟨message, by
        simp only [cid_core, hdiv, hc2, hd2, hden, he,
          bind, Except.bind]⟩
  obtain ⟨bd, hbd, hbdv⟩ : ∃ z, checkedMul b dr = .ok z ∧ z.val = b.val * dr.val := by
    rcases cid_mul_outcome b dr with h | ⟨message, he⟩
    · exact h
    · apply False.elim
      apply hno
      exact ⟨message, by
        simp only [cid_core, hdiv, hc2, hd2, hden, hac, he,
          bind, Except.bind]⟩
  obtain ⟨re, hre, hrev⟩ : ∃ z, checkedAdd ac bd = .ok z ∧ z.val = ac.val + bd.val := by
    rcases cid_add_outcome ac bd with h | ⟨message, he⟩
    · exact h
    · apply False.elim
      apply hno
      exact ⟨message, by
        simp only [cid_core, hdiv, hc2, hd2, hden, hac, hbd, he,
          bind, Except.bind]⟩
  obtain ⟨bc, hbc, hbcv⟩ : ∃ z, checkedMul b cr = .ok z ∧ z.val = b.val * cr.val := by
    rcases cid_mul_outcome b cr with h | ⟨message, he⟩
    · exact h
    · apply False.elim
      apply hno
      exact ⟨message, by
        simp only [cid_core, hdiv, hc2, hd2, hden, hac, hbd, hre, he,
          bind, Except.bind]⟩
  obtain ⟨ad, had, hadv⟩ : ∃ z, checkedMul a dr = .ok z ∧ z.val = a.val * dr.val := by
    rcases cid_mul_outcome a dr with h | ⟨message, he⟩
    · exact h
    · apply False.elim
      apply hno
      exact ⟨message, by
        simp only [cid_core, hdiv, hc2, hd2, hden, hac, hbd, hre, hbc, he,
          bind, Except.bind]⟩
  obtain ⟨negAD, hnegAD, hnegADv⟩ : ∃ z, checkedNeg ad = .ok z ∧ z.val = -ad.val := by
    rcases cid_neg_outcome ad with h | ⟨message, he⟩
    · exact h
    · apply False.elim
      apply hno
      exact ⟨message, by
        simp only [cid_core, hdiv, hc2, hd2, hden, hac, hbd, hre, hbc, had, he,
          bind, Except.bind]⟩
  obtain ⟨im, him, himv⟩ : ∃ z, checkedAdd bc negAD = .ok z ∧ z.val = bc.val + negAD.val := by
    rcases cid_add_outcome bc negAD with h | ⟨message, he⟩
    · exact h
    · apply False.elim
      apply hno
      exact ⟨message, by
        simp only [cid_core, hdiv, hc2, hd2, hden, hac, hbd, hre, hbc, had, hnegAD, he,
          bind, Except.bind]⟩
  apply hfit
  unfold ComplexQuotientFits
  simp only [← hcr, ← hdr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Fits, hc2v] using c2.property
  · simpa only [Fits, hd2v] using d2.property
  · simpa only [Fits, hdenv, hc2v, hd2v] using den.property
  · simpa only [Fits, hacv] using ac.property
  · simpa only [Fits, hbdv] using bd.property
  · simpa only [Fits, hrev, hacv, hbdv] using re.property
  · simpa only [Fits, hbcv] using bc.property
  · simpa only [Fits, hadv] using ad.property
  · simpa only [Fits, hnegADv, hadv] using negAD.property
  · simpa only [Fits, himv, hbcv, hnegADv, hadv, Int.sub_eq_add_neg] using im.property

private theorem cid_bind_assoc {A B C : Type}
    (run : Jl A) (next : A → Jl B) (finish : B → Jl C) :
    (do let b ← (do let a ← run; next a); finish b) =
      (do let a ← run; let b ← next a; finish b) := by
  cases run <;> rfl

private theorem cid_promote_four {t s : IntTy}
    (x y : JInt t) (z w : JInt s) :
    JuliaLean.base.promotion.promoteFourBitIntegers x y z w =
      (do
        let a ← JuliaLean.base.int.convert (((t.promote t).promote s).promote s) x
        let b ← JuliaLean.base.int.convert (((t.promote t).promote s).promote s) y
        let c ← JuliaLean.base.int.convert (((t.promote t).promote s).promote s) z
        let d ← JuliaLean.base.int.convert (((t.promote t).promote s).promote s) w
        pure (a, b, c, d)) := by
  by_cases hsame : t = s
  · subst s
    cases t <;>
      simp [JuliaLean.base.promotion.promoteFourBitIntegers,
        JuliaLean.base.promotion.promoteSameType, IntTy.promote,
        IntTy.signed, cid_convert_self, bind, pure, Except.bind, Except.pure]
  · let p := ((t.promote t).promote s).promote s
    have hnot : ¬ (t = p ∧ t = p ∧ s = p ∧ s = p) := by
      intro h
      exact hsame (h.1.trans h.2.2.1.symm)
    have hflag : (t == p && t == p && s == p && s == p) = false := by
      by_cases hp : t = p
      · have hs : s ≠ p := fun hs => hsame (hp.trans hs.symm)
        simp [hp, hs]
      · simp [hp]
    unfold JuliaLean.base.promotion.promoteFourBitIntegers
    dsimp only [p] at hnot hflag
    simp only [dif_neg hnot, JuliaLean.base.promotion.promoteManyValues,
      JuliaLean.base.promotion.promoteRestValues, hflag, Bool.false_eq_true, if_false,
      JuliaLean.base.promotion.notSameTypeDifferent, List.mapM_cons, List.mapM_nil,
      bind, pure, Except.bind, Except.pure]
    generalize JuliaLean.base.int.convert (((t.promote t).promote s).promote s) x = cx
    generalize JuliaLean.base.int.convert (((t.promote t).promote s).promote s) y = cy
    generalize JuliaLean.base.int.convert (((t.promote t).promote s).promote s) z = cz
    generalize JuliaLean.base.int.convert (((t.promote t).promote s).promote s) w = cw
    cases cx <;> cases cy <;> cases cz <;> cases cw <;> rfl

private theorem cid_adapter {t s : IntTy}
    (x : JuliaLean.base.complex.Complex (JInt t))
    (y : JuliaLean.base.complex.Complex (JInt s)) :
    complexIntegerQuotient x y =
      (do
        let a ← JuliaLean.base.int.convert (((t.promote t).promote s).promote s) x.re
        let b ← JuliaLean.base.int.convert (((t.promote t).promote s).promote s) x.im
        let c ← JuliaLean.base.int.convert (((t.promote t).promote s).promote s) y.re
        let d ← JuliaLean.base.int.convert (((t.promote t).promote s).promote s) y.im
        cid_core a b c d) := by
  change (do
    let (a, b, c, d) ← JuliaLean.base.promotion.promoteFourBitIntegers x.re x.im y.re y.im
    cid_core a b c d) = _
  rw [cid_promote_four]
  simp only [cid_bind_assoc]
  rfl

private theorem cid_convert_exact {t p : IntTy} (x : JInt t)
    (hfit : Fits p x.val) :
    JuliaLean.base.int.convert p x = .ok ⟨x.val, hfit⟩ := by
  unfold JuliaLean.base.int.convert
  rw [convert_of_fits hfit]

private theorem cid_convert_inexact {t p : IntTy} (x : JInt t)
    (hfit : ¬ Fits p x.val) :
    ∃ message, JuliaLean.base.int.convert p x = .error (.inexactError message) := by
  unfold JuliaLean.base.int.convert
  rw [convert_of_not_fits hfit]
  exact ⟨_, rfl⟩

private theorem cid_at {t s : IntTy}
    (x : JuliaLean.base.complex.Complex (JInt t))
    (y : JuliaLean.base.complex.Complex (JInt s)) :
    let p := ((t.promote t).promote s).promote s
    let converted := Fits p x.re.val ∧ Fits p x.im.val ∧
      Fits p y.re.val ∧ Fits p y.im.val
    let zeroDivisor := y.re.val = 0 ∧ y.im.val = 0
    let safe := ComplexQuotientFits p x.re.val x.im.val y.re.val y.im.val
    let run := complexIntegerQuotient x y
    (¬converted → ∃ msg, run = .error (.inexactError msg)) ∧
    (converted → zeroDivisor → run = .error .divideError) ∧
    (converted → ¬zeroDivisor → safe →
      ∃ q, run = .ok q ∧
        RepresentsFinite q.re (x.re.val * y.re.val + x.im.val * y.im.val)
          (y.re.val ^ 2 + y.im.val ^ 2) ∧
        RepresentsFinite q.im (x.im.val * y.re.val - x.re.val * y.im.val)
          (y.re.val ^ 2 + y.im.val ^ 2)) ∧
    (converted → ¬zeroDivisor → ¬safe → ∃ msg, run = .error (.overflowError msg)) := by
  dsimp only
  let p := ((t.promote t).promote s).promote s
  by_cases hafit : Fits p x.re.val
  · have harun := cid_convert_exact x.re hafit
    by_cases hbfit : Fits p x.im.val
    · have hbrun := cid_convert_exact x.im hbfit
      by_cases hcfit : Fits p y.re.val
      · have hcrun := cid_convert_exact y.re hcfit
        by_cases hdfit : Fits p y.im.val
        · have hdrun := cid_convert_exact y.im hdfit
          let a : JInt p := ⟨x.re.val, hafit⟩
          let b : JInt p := ⟨x.im.val, hbfit⟩
          let c : JInt p := ⟨y.re.val, hcfit⟩
          let d : JInt p := ⟨y.im.val, hdfit⟩
          have hrun : complexIntegerQuotient x y = cid_core a b c d := by
            rw [cid_adapter, harun, hbrun, hcrun, hdrun]
            rfl
          refine ⟨fun h => False.elim (h ⟨hafit, hbfit, hcfit, hdfit⟩), ?_, ?_, ?_⟩
          · intro _ ⟨hc0, hd0⟩
            rw [hrun]
            have hg0 : (Nat.gcd c.val.natAbs d.val.natAbs : Int) = 0 := by
              simp [c, d, hc0, hd0]
            have hdiv : divgcdMixed c d = .error .divideError := by
              rw [JuliaLean.Derived.Topic10.Group2.g20DivgcdMixed_eq_dgBits,
                (dgBits_spec c d).1 hg0]
            simp only [cid_core, hdiv, bind, Except.bind]
          · intro _ hnz hsafe
            have hne : c.val ≠ 0 ∨ d.val ≠ 0 := by
              by_cases hc : y.re.val = 0
              · exact Or.inr (fun hd => hnz ⟨hc, hd⟩)
              · exact Or.inl hc
            have hsafe' : ComplexQuotientFits p a.val b.val c.val d.val := hsafe
            obtain ⟨q, hq, hqr, hqi⟩ := cid_safe a b c d hne hsafe'
            exact ⟨q, hrun.trans hq, hqr, hqi⟩
          · intro _ hnz hunsafe
            have hne : c.val ≠ 0 ∨ d.val ≠ 0 := by
              by_cases hc : y.re.val = 0
              · exact Or.inr (fun hd => hnz ⟨hc, hd⟩)
              · exact Or.inl hc
            have hunsafe' : ¬ ComplexQuotientFits p a.val b.val c.val d.val := hunsafe
            obtain ⟨message, he⟩ := cid_unsafe a b c d hne hunsafe'
            exact ⟨message, hrun.trans he⟩
        · obtain ⟨message, he⟩ := cid_convert_inexact y.im hdfit
          have hrun : complexIntegerQuotient x y = .error (.inexactError message) := by
            rw [cid_adapter, harun, hbrun, hcrun, he]
            rfl
          have hn : ¬ (Fits p x.re.val ∧ Fits p x.im.val ∧
              Fits p y.re.val ∧ Fits p y.im.val) := fun h => hdfit h.2.2.2
          exact ⟨fun _ => ⟨message, hrun⟩, fun h => False.elim (hn h),
            fun h => False.elim (hn h), fun h => False.elim (hn h)⟩
      · obtain ⟨message, he⟩ := cid_convert_inexact y.re hcfit
        have hrun : complexIntegerQuotient x y = .error (.inexactError message) := by
          rw [cid_adapter, harun, hbrun, he]
          rfl
        have hn : ¬ (Fits p x.re.val ∧ Fits p x.im.val ∧
            Fits p y.re.val ∧ Fits p y.im.val) := fun h => hcfit h.2.2.1
        exact ⟨fun _ => ⟨message, hrun⟩, fun h => False.elim (hn h),
          fun h => False.elim (hn h), fun h => False.elim (hn h)⟩
    · obtain ⟨message, he⟩ := cid_convert_inexact x.im hbfit
      have hrun : complexIntegerQuotient x y = .error (.inexactError message) := by
        rw [cid_adapter, harun, he]
        rfl
      have hn : ¬ (Fits p x.re.val ∧ Fits p x.im.val ∧
          Fits p y.re.val ∧ Fits p y.im.val) := fun h => hbfit h.2.1
      exact ⟨fun _ => ⟨message, hrun⟩, fun h => False.elim (hn h),
        fun h => False.elim (hn h), fun h => False.elim (hn h)⟩
  · obtain ⟨message, he⟩ := cid_convert_inexact x.re hafit
    have hrun : complexIntegerQuotient x y = .error (.inexactError message) := by
      rw [cid_adapter, he]
      rfl
    have hn : ¬ (Fits p x.re.val ∧ Fits p x.im.val ∧
        Fits p y.re.val ∧ Fits p y.im.val) := fun h => hafit h.1
    exact ⟨fun _ => ⟨message, hrun⟩, fun h => False.elim (hn h),
      fun h => False.elim (hn h), fun h => False.elim (hn h)⟩

end JuliaLean.Proofs.base.rational.ComplexIntegerDivisionPart2

namespace JuliaLean.Proofs.base.rational.Models1Group20

theorem ComplexIntegerDivisionCorrectReasonable_proven :
    ComplexIntegerDivisionCorrectReasonable := by
  intro t s x y _ _
  exact JuliaLean.Proofs.base.rational.ComplexIntegerDivisionPart2.cid_at x y

theorem ComplexIntegerDivisionCorrect_proven : ComplexIntegerDivisionCorrect := by
  intro t s x y
  exact JuliaLean.Proofs.base.rational.ComplexIntegerDivisionPart2.cid_at x y

end JuliaLean.Proofs.base.rational.Models1Group20
