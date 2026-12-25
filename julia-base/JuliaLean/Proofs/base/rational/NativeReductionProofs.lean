import JuliaLean.Proofs.base.rational.ReasonableTiers

namespace JuliaLean.Proofs.base.rational.Models2Group10

open JuliaLean JuliaLean.base.rational
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas
open JuliaLean.Proofs.base.int
open JuliaLean.base.rational.Models2Group10
open JuliaLean.Proofs.base.rational.Models2Group10
open JuliaLean.base.abstractarray (ArrayError liftJulia)
open JuliaLean.base.abstractarray.Models1Group1 (TypeAssertion assertType)

/-- A conversion into the value's existing native type is exact. -/
private theorem reductionConvertSelf {t : IntTy} (x : JInt t) :
    JuliaLean.base.int.convert t x = .ok x := by
  unfold JuliaLean.base.int.convert
  exact convert_of_fits x.property

/-- Base's runtime membership shortcut agrees with exact element conversion,
including both delayed conversions and their exception priority. -/
private theorem reductionTupleReturnNative {tx ty ax ay : IntTy}
    (qx : JInt ax) (qy : JInt ay) :
    convertReturnTuple (nativeDivgcdOps tx ty).returnOps
      (nativeDivgcdMembership tx ax qx) (nativeDivgcdMembership ty ay qy) =
      liftJulia (do
        let x ← JuliaLean.base.int.convert tx qx
        let y ← JuliaLean.base.int.convert ty qy
        pure (x, y)) := by
  by_cases hx : ax = tx
  · subst ax
    by_cases hy : ay = ty
    · subst ay
      simp [nativeDivgcdOps, nativeDivgcdMembership, convertReturnTuple,
        convertReturnTupleBase, reductionConvertSelf, liftJulia, Except.mapError,
        JuliaLean.base.essentials.convertTupleIdentity, Bind.bind, Except.bind,
        Pure.pure, Except.pure]
    · cases hc : JuliaLean.base.int.convert ty qy <;>
        simp [nativeDivgcdOps, nativeDivgcdMembership, hy, convertReturnTuple,
          convertReturnTupleBase, reductionConvertSelf, liftJulia, Except.mapError, hc,
          assertType, Bind.bind, Except.bind, Pure.pure, Except.pure]
  · by_cases hy : ay = ty
    · subst ay
      cases hc : JuliaLean.base.int.convert tx qx <;>
        simp [nativeDivgcdOps, nativeDivgcdMembership, hx, convertReturnTuple,
          convertReturnTupleBase, reductionConvertSelf, liftJulia, Except.mapError, hc,
          assertType, Bind.bind, Except.bind, Pure.pure, Except.pure]
    · cases hc : JuliaLean.base.int.convert tx qx <;>
        cases hd : JuliaLean.base.int.convert ty qy <;>
        simp [nativeDivgcdOps, nativeDivgcdMembership, hx, hy,
          convertReturnTuple, convertReturnTupleBase, liftJulia, Except.mapError, hc, hd,
          assertType, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Same-sign promotion preserves both original values. -/
private theorem reductionPromoteBits {s t : IntTy} (hs : s.signed = t.signed)
    (x : JInt s) (y : JInt t) :
    JuliaLean.base.intfuncs.promoteBits x y =
      .ok (JuliaLean.base.int.promoteSameSign x y) := by
  let a := JuliaLean.base.int.widenTo (s.promote t) x
  let b := JuliaLean.base.int.widenTo (s.promote t) y
  have ha : a.val = x.val := by
    exact widen_promote_left hs x
  have hb : b.val = y.val := by
    exact widen_promote_right hs y
  have hca : JuliaLean.base.int.convert (s.promote t) x = .ok a := by
    unfold JuliaLean.base.int.convert
    rw [← ha]
    exact convert_of_fits a.property
  have hcb : JuliaLean.base.int.convert (s.promote t) y = .ok b := by
    unfold JuliaLean.base.int.convert
    rw [← hb]
    exact convert_of_fits b.property
  unfold JuliaLean.base.intfuncs.promoteBits
  rw [hca, hcb]
  rfl

/-- The concrete heterogeneous unsigned gcd agrees with the existing
same-sign promotion interface; no arithmetic operation is replaced. -/
private theorem reductionGcdUnsigned {s t : IntTy}
    (hs : s.signed = false) (ht : t.signed = false)
    (x : JInt s) (y : JInt t) :
    JuliaLean.base.intfuncs.gcdMixedBits x y =
      JuliaLean.base.intfuncs.gcd_BitInteger
        (JuliaLean.base.int.promoteSameSign x y).1
        (JuliaLean.base.int.promoteSameSign x y).2 := by
  simp only [JuliaLean.base.intfuncs.gcdMixedBits, hs, ht,
    Bool.not_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  unfold JuliaLean.base.intfuncs.gcd_Real
  rw [reductionPromoteBits (hs.trans ht.symm)]
  rfl

/-- The supplied full native adapter and the earlier numerical interface
have identical outcomes, including zero-pair failure. -/
private theorem reductionNativeBridge {tx ty : IntTy} (x : JInt tx) (y : JInt ty) :
    JuliaLean.base.rational.Models2Group10.divgcd (nativeDivgcdOps tx ty) x y =
      liftJulia (JuliaLean.base.rational.Models1Group20.divgcdMixed x y) := by
  unfold JuliaLean.base.rational.Models2Group10.divgcd
  simp only [nativeDivgcdOps, Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [reductionGcdUnsigned (toUnsigned_signed tx) (toUnsigned_signed ty)]
  unfold JuliaLean.base.rational.Models1Group20.divgcdMixed
  cases hg : JuliaLean.base.intfuncs.gcd_BitInteger
      (JuliaLean.base.int.promoteSameSign
        (JuliaLean.base.float.uabs x) (JuliaLean.base.float.uabs y)).1
      (JuliaLean.base.int.promoteSameSign
        (JuliaLean.base.float.uabs x) (JuliaLean.base.float.uabs y)).2 with
  | error error => simp [hg, liftJulia, Except.mapError, Bind.bind, Except.bind]
  | ok g =>
    cases hx : JuliaLean.base.div.divBitIntegerMixedMode x g .ToZero with
    | error error => simp [hg, hx, liftJulia, Except.mapError, Bind.bind, Except.bind]
    | ok qx =>
      cases hy : JuliaLean.base.div.divBitIntegerMixedMode y g .ToZero with
      | error error => simp [hg, hx, hy, liftJulia, Except.mapError, Bind.bind, Except.bind]
      | ok qy =>
        simpa only [hg, hx, hy, nativeDivgcdOps, liftJulia, Except.mapError, Bind.bind,
          Except.bind, Pure.pure, Except.pure] using
          (reductionTupleReturnNative (tx := tx) (ty := ty) qx qy)

/-- The sign predicate used by the earlier reduction proof has the same
integer sign as the independent contract. -/
private theorem reductionIntSign (z : Int) : intSign z = Int.sign z := by
  cases z with
  | ofNat n => cases n <;> simp [intSign, Int.sign] <;> omega
  | negSucc n => simp [intSign, Int.sign]

/-- Complete-domain proof of the supplied property, covering every ordered
native integer type pair and every pair of values. -/
theorem divgcdNativeReduction_proven : DivgcdNativeReduction := by
  intro tx ty x y
  rw [reductionNativeBridge, JuliaLean.Derived.Topic10.Group2.g20DivgcdMixed_eq_dgBits]
  have h := dgBits_spec x y
  let gNat := Nat.gcd x.val.natAbs y.val.natAbs
  let g : Int := gNat
  by_cases hg : g = 0
  · rw [h.1 hg]
    have habs : x.val.natAbs = 0 ∧ y.val.natAbs = 0 := by
      have hgn : gNat = 0 := by omega
      exact Nat.gcd_eq_zero_iff.mp hgn
    exact ⟨Int.natAbs_eq_zero.mp habs.1, Int.natAbs_eq_zero.mp habs.2, rfl⟩
  · obtain ⟨a, b, hab, _, _, ha, hb, hcop, _, _, hcross, hsx, hsy⟩ := h.2 hg
    rw [hab]
    have hnz : x.val ≠ 0 ∨ y.val ≠ 0 := by
      by_cases hx : x.val = 0
      · right
        intro hy
        apply hg
        simp [g, gNat, hx, hy]
      · exact Or.inl hx
    exact ⟨hnz, hcop, (reductionIntSign a.val).symm.trans
      (hsx.trans (reductionIntSign x.val)),
      (reductionIntSign b.val).symm.trans (hsy.trans (reductionIntSign y.val)),
      hcross, by rw [ha]; exact Nat.div_le_self _ _,
      by rw [hb]; exact Nat.div_le_self _ _⟩

end JuliaLean.Proofs.base.rational.Models2Group10
