import JuliaLean.Proofs.base.rational.RoundedQuotientReduction

namespace JuliaLean.Derived.Topic10.Group2
open JuliaLean JuliaLean.base.rational JuliaLean.base.div
open JuliaLean.Proofs.base.rational
open JuliaLean.Proofs.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas
open JuliaLean.Proofs.base.rational.ComparisonAndRoundingLemmas
open JuliaLean.Proofs.base.int

abbrev g20SUHalfTy (u : IntTy) : IntTy :=
  (u.promote IntTy.i64.toUnsigned).toSigned.toUnsigned

theorem g20SUHalf {s u : IntTy} (hu : u.signed = false) (y : JInt u) :
    (signedUnsignedNearestOps (s := s)).half y =
      .ok (JInt.lit (g20SUHalfTy u) (y.val.tdiv 2)) := by
  change JuliaLean.base.int.div_Unsigned_BitSigned unsignedDivide y (JInt.lit .i64 2) = _
  unfold JuliaLean.base.int.div_Unsigned_BitSigned JuliaLean.base.int.Generic.div_Unsigned_BitSigned
  dsimp only
  have hdiv := unsignedDivide_spec u IntTy.i64.toUnsigned hu (by rfl) y
    (JuliaLean.base.int.unsigned (JuliaLean.base.int.abs (JInt.lit .i64 2)))
  dsimp only at hdiv
  rw [hdiv]
  have htwo : (JuliaLean.base.int.unsigned (JuliaLean.base.int.abs (JInt.lit .i64 2))).val = 2 := by
    decide
  rw [htwo]
  simp only [Int.reduceEq, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
  congr 1
  apply Subtype.ext
  rw [unsigned_val, flip_signed_lit_val (s := .i64) (by rfl)
    (by cases u <;> rfl) (by cases u <;> decide)]
  have hlit : (JInt.lit .i64 2).val = 2 := rfl
  rw [hlit]
  simp only [Int.reduceLT, ↓reduceIte]
  rw [wrapInt_narrow (by cases u <;> decide)]
  change wrapInt (g20SUHalfTy u) (y.val / 2) = wrapInt (g20SUHalfTy u) (y.val.tdiv 2)
  rw [Int.tdiv_eq_ediv_of_nonneg (nonneg_of_unsigned hu y)]

theorem g20SUHalfBounds {u : IntTy} (hu : u.signed = false) (y : JInt u) :
    0 ≤ y.val.tdiv 2 ∧
    y.val.tdiv 2 ≤ (g20SUHalfTy u).toSigned.max := by
  have hy := y.property
  have hy0 := nonneg_of_unsigned hu y
  rw [Int.tdiv_eq_ediv_of_nonneg hy0]
  cases u <;> simp only [IntTy.signed, Bool.true_eq_false] at hu
  all_goals try contradiction
  all_goals
    simp [g20SUHalfTy, IntTy.promote, IntTy.toUnsigned, IntTy.toSigned,
      IntTy.bits, IntTy.min, IntTy.max, IntTy.signed] at hy ⊢
    omega

theorem g20SUHalfLit_val {u : IntTy} (hu : u.signed = false) (y : JInt u) :
    (JInt.lit (g20SUHalfTy u) (y.val.tdiv 2)).val = y.val.tdiv 2 := by
  apply wrapInt_of_inRange
  have hb := g20SUHalfBounds hu y
  have hmin : (g20SUHalfTy u).min = 0 := by cases u <;> rfl
  have hmax : (g20SUHalfTy u).toSigned.max ≤ (g20SUHalfTy u).max := by
    cases u <;> decide
  rw [hmin]
  exact ⟨hb.1, Int.le_trans hb.2 hmax⟩

theorem g20SUSignedHalfLit_val {u : IntTy} (hu : u.signed = false) (y : JInt u) :
    (JuliaLean.base.int.signed (JInt.lit (g20SUHalfTy u) (y.val.tdiv 2))).val =
      y.val.tdiv 2 := by
  rw [signed_val, g20SUHalfLit_val hu y]
  apply wrapInt_of_inRange
  have hb := g20SUHalfBounds hu y
  exact ⟨Int.le_trans (min_le_zero _) hb.1, hb.2⟩

theorem g20SUNegSignedHalfLit_val {u : IntTy} (hu : u.signed = false) (y : JInt u) :
    (JuliaLean.base.int.neg
      (JuliaLean.base.int.signed (JInt.lit (g20SUHalfTy u) (y.val.tdiv 2)))).val =
      -(y.val.tdiv 2) := by
  rw [JuliaLean.base.int.neg, neg_int_val, g20SUSignedHalfLit_val hu y]
  apply wrapInt_of_inRange
  have hb := g20SUHalfBounds hu y
  have hmin : -(g20SUHalfTy u).toSigned.max ≥ (g20SUHalfTy u).toSigned.min := by
    cases u <;> decide
  have hmax := zero_le_max (g20SUHalfTy u).toSigned
  omega

theorem g20SUPositiveThreshold_val {u : IntTy} (hu : u.signed = false)
    (y : JInt u) (b : Bool) :
    (bitAddBool (JInt.lit (g20SUHalfTy u) (y.val.tdiv 2)) b).val =
      y.val.tdiv 2 + (if b then 1 else 0) := by
  have hbool : (JuliaLean.base.int.ofBool (g20SUHalfTy u) b).val =
      (if b then 1 else 0) := by cases u <;> cases b <;> decide
  change wrapInt (g20SUHalfTy u)
    ((JInt.lit (g20SUHalfTy u) (y.val.tdiv 2)).val +
      (JuliaLean.base.int.ofBool (g20SUHalfTy u) b).val) = _
  rw [g20SUHalfLit_val hu y, hbool]
  apply wrapInt_of_inRange
  have hb := g20SUHalfBounds hu y
  have hmin : (g20SUHalfTy u).min = 0 := by cases u <;> rfl
  have hmax : (g20SUHalfTy u).toSigned.max + 1 ≤ (g20SUHalfTy u).max := by
    cases u <;> decide
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem g20SUNegativeThreshold_val {u : IntTy} (hu : u.signed = false)
    (y : JInt u) (b : Bool) :
    (bitSubBool (JuliaLean.base.int.neg
      (JuliaLean.base.int.signed (JInt.lit (g20SUHalfTy u) (y.val.tdiv 2)))) b).val =
      -(y.val.tdiv 2) - (if b then 1 else 0) := by
  have hbool : (JuliaLean.base.int.ofBool (g20SUHalfTy u).toSigned b).val =
      (if b then 1 else 0) := by cases u <;> cases b <;> decide
  change wrapInt (g20SUHalfTy u).toSigned
    ((JuliaLean.base.int.neg
      (JuliaLean.base.int.signed (JInt.lit (g20SUHalfTy u) (y.val.tdiv 2)))).val -
      (JuliaLean.base.int.ofBool (g20SUHalfTy u).toSigned b).val) = _
  rw [g20SUNegSignedHalfLit_val hu y, hbool]
  apply wrapInt_of_inRange
  have hb := g20SUHalfBounds hu y
  have hmin : -(g20SUHalfTy u).toSigned.max - 1 = (g20SUHalfTy u).toSigned.min := by
    cases u <;> decide
  have hmax := zero_le_max (g20SUHalfTy u).toSigned
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem g20SUOdd {s u : IntTy} (hu : u.signed = false) (y : JInt u) :
    (signedUnsignedNearestOps (s := s)).oddY y = .ok (decide (y.val.tmod 2 ≠ 0)) := by
  change (do
    let r ← JuliaLean.base.int.rem_Unsigned_BitSigned (@g20MixedRem) y (JInt.lit .i64 2)
    pure (true && !(JuliaLean.base.int.eq r (JInt.lit .i64 0)))) = _
  have hr := rem_Unsigned_BitSigned_eq (@g20MixedRem) g20UnsignedRem_spec
    hu (by rfl : IntTy.i64.signed = true) y (JInt.lit .i64 2)
  rw [hr]
  have htwo : (JInt.lit .i64 2).val = 2 := rfl
  have hzero : (JInt.lit .i64 0).val = 0 := rfl
  rw [htwo]
  simp only [Int.reduceEq, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Bool.true_and]
  rw [eq_eq, hzero]
  have hrval : (JuliaLean.base.int.lit (u.promote IntTy.i64.toUnsigned)
      (y.val % (2 : Int).natAbs)).val = y.val.tmod 2 := by
    rw [lit_val]
    change wrapInt (u.promote IntTy.i64.toUnsigned) (y.val % 2) = y.val.tmod 2
    rw [Int.tmod_eq_emod_of_nonneg (nonneg_of_unsigned hu y)]
    apply wrapInt_of_inRange
    have hm := Int.emod_nonneg y.val (by decide : (2 : Int) ≠ 0)
    have hm' := Int.emod_lt_of_pos y.val (by decide : (0 : Int) < 2)
    have hmin := min_le_zero (u.promote IntTy.i64.toUnsigned)
    have hmax := one_le_max (u.promote IntTy.i64.toUnsigned)
    omega
  rw [hrval]
  by_cases hz : y.val.tmod 2 = 0 <;> simp only [hz, ne_eq, not_true_eq_false,
    decide_true, decide_false, Bool.not_true, Bool.not_false, not_false_eq_true]

theorem g20SUEven {s u : IntTy}
    (q : JInt (s.toUnsigned.promote u).toSigned) :
    (signedUnsignedNearestOps (s := s) (u := u)).evenQ q =
      .ok (decide (q.val % 2 = 0)) := by
  change (do
    let r ← g20MixedRem q (JInt.lit .i64 2)
    pure (true && JuliaLean.base.int.eq r (JInt.lit .i64 0))) = _
  have hsig : (s.toUnsigned.promote u).toSigned.signed = IntTy.i64.signed := by
    cases s <;> cases u <;> rfl
  rw [g20MixedRemSame hsig]
  have htwo : (JInt.lit .i64 2).val = 2 := rfl
  have hzero : (JInt.lit .i64 0).val = 0 := rfl
  rw [htwo]
  simp only [Int.reduceEq, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Bool.true_and]
  rw [eq_eq, hzero]
  have hrval : (JInt.lit ((s.toUnsigned.promote u).toSigned.promote .i64)
      (q.val.tmod 2)).val = q.val.tmod 2 := by
    apply wrapInt_of_inRange
    have habs : (q.val.tmod 2).natAbs < 2 := by
      rw [Int.natAbs_tmod]
      exact Nat.mod_lt _ (by decide)
    have hmin : ((s.toUnsigned.promote u).toSigned.promote .i64).min ≤ -1 := by
      cases s <;> cases u <;> decide
    have hmax := one_le_max ((s.toUnsigned.promote u).toSigned.promote .i64)
    omega
  rw [hrval]
  congr 1
  apply decide_eq_decide.mpr
  rw [← Int.dvd_iff_tmod_eq_zero, ← Int.dvd_iff_emod_eq_zero]

theorem g20SUNegativeThresholdField_val {u : IntTy} (hu : u.signed = false)
    (y : JInt u) (b : Bool) :
    (@bitSubBool (JuliaLean.base.int.signedType (u.promote IntTy.i64.toUnsigned).toSigned.toUnsigned)
      (@JuliaLean.base.int.neg (JuliaLean.base.int.signedType (u.promote IntTy.i64.toUnsigned).toSigned.toUnsigned)
        (JuliaLean.base.int.signed (JInt.lit (g20SUHalfTy u) (y.val.tdiv 2)))) b).val =
      -(y.val.tdiv 2) - (if b then 1 else 0) := by
  change (bitSubBool (JuliaLean.base.int.neg
    (JuliaLean.base.int.signed (JInt.lit (g20SUHalfTy u) (y.val.tdiv 2)))) b).val = _
  exact g20SUNegativeThreshold_val hu y b

def g20SUTie (mode : NearestMode) (y q : Int) : Bool :=
  if mode = .Nearest then decide (y.tmod 2 ≠ 0) || decide (q % 2 = 0)
  else decide (y.tmod 2 ≠ 0)

theorem g20SUNearestForm {s u : IntTy} (hu : u.signed = false)
    (x : JInt s) (y : JInt u) (mode : NearestMode)
    (q rem : JInt (s.toUnsigned.promote u).toSigned)
    (hqr : JuliaLean.base.int.divrem_BitSigned_Unsigned @sameSignTruncDivrem x y = .ok (q,rem)) :
    (do let pair ← nearestDivremTyped (signedUnsignedNearestOps (s := s)) mode x y
        pure pair.1) =
      .ok (if 0 ≤ x.val then
        if rem.val ≥ y.val.tdiv 2 + boolInt (g20SUTie mode y.val q.val)
        then bitAddBool q true else q
      else
        if rem.val ≤ -(y.val.tdiv 2) -
          boolInt (if mode = .NearestTiesUp then true else g20SUTie mode y.val q.val)
        then bitSubBool q true else q) := by
  have hx : (signedUnsignedNearestOps (s := s) (u := u)).nonnegativeX x =
      .ok (decide (0 ≤ x.val)) := by
    change Except.ok (JuliaLean.base.int.le (JInt.lit .i64 0) x) = _
    rw [le_eq]
    rfl
  have hy : (signedUnsignedNearestOps (s := s) (u := u)).nonnegativeY y = .ok true := by
    change Except.ok (JuliaLean.base.int.le (JInt.lit .i64 0) y) = _
    rw [le_eq]
    exact congrArg Except.ok (decide_eq_true (nonneg_of_unsigned hu y))
  have hqr' : (signedUnsignedNearestOps (s := s) (u := u)).truncDivrem x y = .ok (q,rem) := hqr
  unfold nearestDivremTyped
  rw [hqr']
  simp only [Bind.bind, Except.bind, hx, hy, ↓reduceIte, decide_eq_true_eq]
  by_cases hp : y.val.tdiv 2 + boolInt (g20SUTie mode y.val q.val) ≤ rem.val <;>
    by_cases hn : rem.val ≤ -(y.val.tdiv 2) -
      boolInt (if mode = .NearestTiesUp then true else g20SUTie mode y.val q.val) <;>
    by_cases hx0 : 0 ≤ x.val <;> cases mode <;>
    simp only [g20SUTie, reduceCtorEq, ↓reduceIte, boolInt, decide_eq_true_eq] at hp hn
  all_goals
    simp only [g20SUOdd hu, g20SUEven, g20SUHalf hu,
      Bind.bind, Except.bind, Pure.pure, Except.pure, reduceCtorEq, ↓reduceIte]
    simp only [signedUnsignedNearestOps, Bind.bind, Except.bind, Pure.pure, Except.pure,
      le_eq, g20SUPositiveThreshold_val hu y, decide_eq_true_eq,
      g20SUTie, reduceCtorEq, ↓reduceIte, boolInt, hx0, hp, hn]
  all_goals
    rw [g20SUNegativeThresholdField_val hu y]
    simp only [decide_eq_true_eq, boolInt, hp, hn, ↓reduceIte]

theorem g20SUNearest {s u : IntTy} (hs : s.signed = true) (hu : u.signed = false)
    (x : JInt s) (y : JInt u) (mode : NearestMode) :
    (do let pair ← nearestDivremTyped (signedUnsignedNearestOps (s := s)) mode x y
        pure pair.1) =
      if y.val = 0 then .error .divideError
      else .ok (JInt.wrap (s.toUnsigned.promote u).toSigned
        (rounded x.val y.val (g20NearestRounding mode))) := by
  obtain ⟨q, rem, hqr, hq, hr⟩ := divrem_BitSigned_Unsigned_form
    @sameSignTruncDivrem g20UnsignedTruncDivrem_spec hs hu x y
  by_cases hy : y.val = 0
  · rw [ite_eq_left hy] at hqr
    rw [ite_eq_left hy]
    have hqr' : (signedUnsignedNearestOps (s := s)).truncDivrem x y =
        .error .divideError := hqr
    unfold nearestDivremTyped
    rw [hqr']
    rfl
  · rw [ite_eq_right hy] at hqr
    rw [ite_eq_right hy, g20SUNearestForm hu x y mode q rem hqr]
    apply congrArg Except.ok
    apply jint_eq
    rw [← g20SUNearestRawAnswer_eq_rounded x.val y.val (nonneg_of_unsigned hu y) hy mode]
    have hqval := hq hy
    have hrval := hr hy
    have hqwrap : wrapInt (s.toUnsigned.promote u).toSigned (x.val.tdiv y.val) =
        x.val.tdiv y.val := by rw [← hqval]; exact wrapInt_val q
    by_cases hp : y.val.tdiv 2 + boolInt (g20SUTie mode y.val (x.val.tdiv y.val)) ≤ x.val.tmod y.val <;>
      by_cases hn : x.val.tmod y.val ≤ -(y.val.tdiv 2) -
        boolInt (if mode = .NearestTiesUp then true else g20SUTie mode y.val (x.val.tdiv y.val)) <;>
      by_cases hx : 0 ≤ x.val <;>
      simp only [g20SUTie] at hp hn <;>
      simp only [g20SUNearestRawAnswer, g20SUTie, hqval, hrval,
        hp, hn, hx, ↓reduceIte, g20MixedAddBool_val, g20MixedSubBool_val,
        JInt.wrap, hqwrap]

theorem g20SUToZero {s u : IntTy} (hs : s.signed = true) (hu : u.signed = false)
    (x : JInt s) (y : JInt u) :
    mixedDivSignedUnsigned x y .ToZero =
      if y.val = 0 then .error .divideError
      else .ok (JInt.wrap (s.toUnsigned.promote u).toSigned (x.val.tdiv y.val)) := by
  change JuliaLean.base.int.div_BitSigned_Unsigned unsignedDivide x y = _
  obtain ⟨q, hq, hv⟩ := div_BitSigned_Unsigned_form unsignedDivide unsignedDivide_spec hs hu x y
  rw [hq]
  by_cases hy : y.val = 0
  · simp only [hy, ↓reduceIte]
  · simp only [hy, ↓reduceIte]
    apply congrArg Except.ok
    apply jint_eq
    change q.val = wrapInt _ (x.val.tdiv y.val)
    rw [← hv hy, wrapInt_val]

theorem g20SUDown {s u : IntTy} (hs : s.signed = true) (hu : u.signed = false)
    (x : JInt s) (y : JInt u) :
    mixedDivSignedUnsigned x y .Down =
      if y.val = 0 then .error .divideError
      else .ok (JInt.wrap (s.toUnsigned.promote u).toSigned (x.val.fdiv y.val)) := by
  change (do let (q, rem) ← JuliaLean.base.int.divrem_BitSigned_Unsigned @sameSignTruncDivrem x y
             pure (bitSubBool q (JuliaLean.base.int.signbit x && !bitIsZero rem))) = _
  obtain ⟨q, rem, hqr, hq, hr⟩ := divrem_BitSigned_Unsigned_form
    @sameSignTruncDivrem g20UnsignedTruncDivrem_spec hs hu x y
  rw [hqr]
  by_cases hy : y.val = 0
  · simp only [hy, ↓reduceIte, Bind.bind, Except.bind]
  · simp only [hy, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
    apply congrArg Except.ok
    apply jint_eq
    rw [g20MixedSubBool_val, g20MixedSignbit_eq, hq hy]
    change wrapInt _ (x.val.tdiv y.val - if (decide (x.val < 0) && !decide (rem.val = 0)) then 1 else 0) = _
    rw [hr hy, g2Fdiv_eq_tdiv_sub x.val y.val hy]
    have hyn : ¬ y.val < 0 := by have := nonneg_of_unsigned hu y; omega
    by_cases hx : x.val < 0 <;> by_cases hr0 : x.val.tmod y.val = 0 <;>
      simp only [hx, hyn, hr0, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.true_and, Bool.false_and, JInt.wrap, ne_eq, not_true_eq_false,
        not_false_eq_true, and_true, and_false, ↓reduceIte, Bool.false_eq_true,
        eq_self, true_ne_false, false_ne_true]

theorem g20SUUp {s u : IntTy} (hs : s.signed = true) (hu : u.signed = false)
    (x : JInt s) (y : JInt u) :
    mixedDivSignedUnsigned x y .Up =
      if y.val = 0 then .error .divideError
      else .ok (JInt.wrap (s.toUnsigned.promote u).toSigned (-((-x.val).fdiv y.val))) := by
  change (do let (q, rem) ← JuliaLean.base.int.divrem_BitSigned_Unsigned @sameSignTruncDivrem x y
             pure (bitAddBool q (!JuliaLean.base.int.signbit x && !bitIsZero rem))) = _
  obtain ⟨q, rem, hqr, hq, hr⟩ := divrem_BitSigned_Unsigned_form
    @sameSignTruncDivrem g20UnsignedTruncDivrem_spec hs hu x y
  rw [hqr]
  by_cases hy : y.val = 0
  · simp only [hy, ↓reduceIte, Bind.bind, Except.bind]
  · simp only [hy, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
    apply congrArg Except.ok
    apply jint_eq
    rw [g20MixedAddBool_val, g20MixedSignbit_eq, hq hy]
    change wrapInt _ (x.val.tdiv y.val + if (!decide (x.val < 0) && !decide (rem.val = 0)) then 1 else 0) = _
    rw [hr hy, g2Cdiv_eq_tdiv_add x.val y.val hy]
    have hyn : ¬ y.val < 0 := by have := nonneg_of_unsigned hu y; omega
    by_cases hx : x.val < 0 <;> by_cases hr0 : x.val.tmod y.val = 0 <;>
      simp only [hx, hyn, hr0, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.true_and, Bool.false_and, JInt.wrap, ne_eq, not_true_eq_false,
        not_false_eq_true, and_true, and_false, ↓reduceIte, Bool.false_eq_true,
        eq_self, true_ne_false, false_ne_true]

theorem g20SUFromZero {s u : IntTy} (hs : s.signed = true) (hu : u.signed = false)
    (x : JInt s) (y : JInt u) :
    mixedDivSignedUnsigned x y .FromZero =
      if y.val = 0 then .error .divideError
      else .ok (JInt.wrap (s.toUnsigned.promote u).toSigned (rounded x.val y.val .fromZero)) := by
  change (if JuliaLean.base.int.signbit x = JuliaLean.base.int.signbit y then
    mixedDivSignedUnsigned x y .Up else mixedDivSignedUnsigned x y .Down) = _
  rw [g20MixedSignbit_eq, g20MixedSignbit_eq]
  have hyn : ¬ y.val < 0 := by have := nonneg_of_unsigned hu y; omega
  by_cases hx : x.val < 0
  · simp only [hx, hyn, decide_true, decide_false, Bool.true_eq_false, ↓reduceIte]
    rw [g20SUDown hs hu]
    by_cases hy : y.val = 0
    · simp only [hy, ↓reduceIte]
    · simp only [hy, ↓reduceIte]
      rw [g2RoundedFromZero x.val y.val hy]
      simp only [hx, hyn, true_ne_false, ↓reduceIte]
  · simp only [hx, hyn, decide_false, ↓reduceIte]
    rw [g20SUUp hs hu]
    by_cases hy : y.val = 0
    · simp only [hy, ↓reduceIte]
    · simp only [hy, ↓reduceIte]
      rw [g2RoundedFromZero x.val y.val hy]
      simp only [hx, hyn, ↓reduceIte]

theorem g20SignedUnsignedRoundedFormula_proven : g2SignedUnsignedRoundedFormula := by
  intro s u hs hu x y mode
  cases mode with
  | toZero => exact g20SUToZero hs hu x y
  | down => exact g20SUDown hs hu x y
  | up => exact g20SUUp hs hu x y
  | nearest => exact g20SUNearest hs hu x y .Nearest
  | nearestAway => exact g20SUNearest hs hu x y .NearestTiesAway
  | nearestUp => exact g20SUNearest hs hu x y .NearestTiesUp
  | fromZero => exact g20SUFromZero hs hu x y


end JuliaLean.Derived.Topic10.Group2

namespace JuliaLean.Derived.Topic10.Group2
open JuliaLean JuliaLean.base.rational
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational
open JuliaLean.Proofs.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas
open JuliaLean.Proofs.base.rational.ComparisonAndRoundingLemmas
open JuliaLean.Proofs.base.int

theorem g20USFlip {s p : IntTy} (hs : s.signed = true) (v : Int) (y : JInt s) :
    (JuliaLean.base.int.unsigned
      (JuliaLean.base.int.flipsign (JuliaLean.base.int.signed
        (JuliaLean.base.int.lit p v)) y)).val =
      wrapInt p.toSigned.toUnsigned (if y.val < 0 then -v else v) := by
  have hp : p.toSigned.signed = true := by cases p <;> rfl
  have hbits : p.toSigned.bits ≤ p.bits := by cases p <;> decide
  have hbits' : p.toSigned.toUnsigned.bits ≤ p.toSigned.bits := by cases p <;> decide
  rw [unsigned_val, flip_signed_lit_val hs hp hbits, wrapInt_narrow hbits']

theorem g20UnsignedSignedTdivIdentity (a b : Int) (ha : 0 ≤ a) :
    (if b < 0 then -(a / (b.natAbs : Int)) else a / (b.natAbs : Int)) = a.tdiv b := by
  by_cases hb : b < 0
  · rw [ite_eq_left hb, show (b.natAbs : Int) = -b by omega,
      ← Int.tdiv_eq_ediv_of_nonneg ha, Int.tdiv_neg]
    omega
  · rw [ite_eq_right hb, show (b.natAbs : Int) = b by omega,
      Int.tdiv_eq_ediv_of_nonneg ha]

theorem g20USDiv {u s : IntTy} (hu : u.signed = false) (hs : s.signed = true)
    (x : JInt u) (y : JInt s) :
    JuliaLean.base.int.div_Unsigned_BitSigned DivGcdCtorLemmas.unsignedDivide x y =
      if y.val = 0 then .error .divideError
      else .ok (JuliaLean.base.int.lit (u.promote s.toUnsigned).toSigned.toUnsigned
        (x.val.tdiv y.val)) := by
  unfold JuliaLean.base.int.div_Unsigned_BitSigned JuliaLean.base.int.Generic.div_Unsigned_BitSigned
  rw [unsignedDivide_spec u s.toUnsigned hu (mixedUS_types u s hu hs).1,
    unsigned_abs_val hs]
  by_cases hy : y.val = 0
  · have habs : (y.val.natAbs : Int) = 0 := by omega
    rw [ite_eq_left habs, ite_eq_left hy]
    rfl
  · have habs : (y.val.natAbs : Int) ≠ 0 := by omega
    simp only [hy, habs, ite_false, Bind.bind, Except.bind, Pure.pure, Except.pure]
    congr 1
    apply Subtype.ext
    rw [g20USFlip hs, g20UnsignedSignedTdivIdentity _ _ (nonneg_of_unsigned hu x)]
    rfl

theorem g20USDivrem {u s : IntTy} (hu : u.signed = false) (hs : s.signed = true)
    (x : JInt u) (y : JInt s) :
    JuliaLean.base.int.divrem_Unsigned_BitSigned @JuliaLean.base.div.sameSignTruncDivrem x y =
      if y.val = 0 then .error .divideError
      else .ok (JuliaLean.base.int.lit (u.promote s.toUnsigned).toSigned.toUnsigned
          (x.val.tdiv y.val),
        JuliaLean.base.int.lit (u.promote s.toUnsigned) (x.val.tmod y.val)) := by
  unfold JuliaLean.base.int.divrem_Unsigned_BitSigned
    JuliaLean.base.int.Generic.divrem_Unsigned_BitSigned
  rw [g20UnsignedTruncDivrem_spec u s.toUnsigned hu (mixedUS_types u s hu hs).1,
    unsigned_abs_val hs]
  by_cases hy : y.val = 0
  · have habs : (y.val.natAbs : Int) = 0 := by omega
    rw [ite_eq_left habs, ite_eq_left hy]
    rfl
  · have habs : (y.val.natAbs : Int) ≠ 0 := by omega
    simp only [hy, habs, ite_false, Bind.bind, Except.bind, Pure.pure, Except.pure]
    congr 2
    · apply Subtype.ext
      rw [g20USFlip hs, g20UnsignedSignedTdivIdentity _ _ (nonneg_of_unsigned hu x)]
      rfl
    · rw [emod_natAbs_eq_tmod hu x]

theorem g20USRemValue {u s : IntTy} (hu : u.signed = false) (hs : s.signed = true)
    (x : JInt u) (y : JInt s) :
    (JuliaLean.base.int.lit (u.promote s.toUnsigned) (x.val.tmod y.val)).val =
      x.val.tmod y.val := by
  exact lit_of_fits (fits_of_bounds (mixedUS_types u s hu hs).2
    (fits_between x (tmod_between x.val y.val)))


theorem g20USOpsOdd {u s : IntTy} (hs : s.signed = true) (y : JInt s) :
    (JuliaLean.base.div.unsignedSignedNearestOps (u := u)).oddY y =
      .ok (decide (y.val.tmod 2 ≠ 0)) := by
  obtain ⟨r, hr, hv⟩ := g20SignedParityRem hs y
  change (do
    let r ← g20MixedRem y (JuliaLean.base.int.lit .i64 2)
    pure (!(JuliaLean.base.int.eq r (JuliaLean.base.int.lit .i64 0)))) = _
  rw [hr]
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, eq_eq, hv]
  change Except.ok (!decide (y.val.tmod 2 = 0)) =
    Except.ok (decide (y.val.tmod 2 ≠ 0))
  simp only [decide_not]

theorem g20USOpsEven {u s : IntTy} (q : JInt (u.promote s.toUnsigned).toSigned.toUnsigned) :
    (JuliaLean.base.div.unsignedSignedNearestOps (u := u) (s := s)).evenQ q =
      .ok (decide (q.val % 2 = 0)) := by
  have hu : (u.promote s.toUnsigned).toSigned.toUnsigned.signed = false := by
    cases u <;> cases s <;> rfl
  obtain ⟨r, hr, hv⟩ := g20UnsignedParityRem hu q
  change (do
    let r ← JuliaLean.base.int.rem_Unsigned_BitSigned @g20MixedRem q
      (JuliaLean.base.int.lit .i64 2)
    pure (JuliaLean.base.int.eq r (JuliaLean.base.int.lit .i64 0))) = _
  rw [hr]
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, eq_eq, hv]
  change Except.ok (decide (q.val.tmod 2 = 0)) = Except.ok (decide (q.val % 2 = 0))
  simp only [g20MixedTmodZeroIff]

theorem g20USOpsHalf {u s : IntTy} (hs : s.signed = true) (y : JInt s) :
    (JuliaLean.base.div.unsignedSignedNearestOps (u := u)).half y =
      .ok (JInt.lit (s.promote .i64) (y.val.tdiv 2)) := by
  exact g20SignedHalfCall hs y

theorem g20USPositiveThreshold {s : IntTy} (hs : s.signed = true) (y : JInt s) (b : Bool) :
    (JuliaLean.base.div.bitAddBool (JInt.lit (s.promote .i64) (y.val.tdiv 2)) b).val =
      y.val.tdiv 2 + (if b then 1 else 0) := by
  rw [g20MixedAddBool_val, g20SignedHalfValue hs y]
  apply wrapInt_of_inRange
  have hb := g20SignedHalfRanges hs y
  cases b
  · simpa only [Bool.false_eq_true, ite_false, Int.add_zero] using hb.1
  · exact hb.2.2.1

theorem g20USNegHalfValue {s : IntTy} (hs : s.signed = true) (y : JInt s) :
    (JuliaLean.base.int.neg (JInt.lit (s.promote .i64) (y.val.tdiv 2))).val =
      -(y.val.tdiv 2) := by
  rw [JuliaLean.base.int.neg, neg_int_val, g20SignedHalfValue hs y]
  exact wrapInt_of_inRange _ _ (g20SignedHalfRanges hs y).2.1

theorem g20USNegativeThreshold {s : IntTy} (hs : s.signed = true) (y : JInt s) (b : Bool) :
    (JuliaLean.base.div.bitAddBool
      (JuliaLean.base.int.neg (JInt.lit (s.promote .i64) (y.val.tdiv 2))) b).val =
      -(y.val.tdiv 2) + (if b then 1 else 0) := by
  rw [g20MixedAddBool_val, g20USNegHalfValue hs y]
  apply wrapInt_of_inRange
  have hb := g20SignedHalfRanges hs y
  cases b
  · simpa only [Bool.false_eq_true, ite_false, Int.add_zero] using hb.2.1
  · exact hb.2.2.2


end JuliaLean.Derived.Topic10.Group2

namespace JuliaLean.Derived.Topic10.Group2
open JuliaLean JuliaLean.base.rational JuliaLean.base.div
open JuliaLean.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational
open JuliaLean.Proofs.base.rational.Models1Group20
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas
open JuliaLean.Proofs.base.rational.ComparisonAndRoundingLemmas
open JuliaLean.Proofs.base.int

def g20USTie (mode : NearestMode) (y q : Int) : Bool :=
  if mode = .Nearest then decide (y.tmod 2 ≠ 0) || decide (q % 2 = 0)
  else decide (y.tmod 2 ≠ 0)

theorem g20USNearestForm {u s : IntTy} (hu : u.signed = false) (hs : s.signed = true)
    (x : JInt u) (y : JInt s) (mode : NearestMode)
    (q : JInt (u.promote s.toUnsigned).toSigned.toUnsigned)
    (rem : JInt (u.promote s.toUnsigned))
    (hqr : JuliaLean.base.int.divrem_Unsigned_BitSigned @sameSignTruncDivrem x y = .ok (q,rem)) :
    (do let pair ← nearestDivremTyped (unsignedSignedNearestOps (u := u)) mode x y
        pure pair.1) =
      .ok (if 0 ≤ y.val then
        if rem.val ≥ y.val.tdiv 2 + boolInt (g20USTie mode y.val q.val)
        then bitAddBool q true else q
      else
        if rem.val ≥ -(y.val.tdiv 2) +
          boolInt (if mode = .NearestTiesUp then true else g20USTie mode y.val q.val)
        then bitSubBool q true else q) := by
  have hx : (unsignedSignedNearestOps (s := s) (u := u)).nonnegativeX x = .ok true := by
    change Except.ok (JuliaLean.base.int.le (JInt.lit .i64 0) x) = _
    rw [le_eq]
    exact congrArg Except.ok (decide_eq_true (nonneg_of_unsigned hu x))
  have hy : (unsignedSignedNearestOps (s := s) (u := u)).nonnegativeY y =
      .ok (decide (0 ≤ y.val)) := by
    change Except.ok (JuliaLean.base.int.le (JInt.lit .i64 0) y) = _
    rw [le_eq]
    rfl
  have hqr' : (unsignedSignedNearestOps (s := s) (u := u)).truncDivrem x y = .ok (q,rem) := hqr
  unfold nearestDivremTyped
  rw [hqr']
  simp only [Bind.bind, Except.bind, hx, hy, ↓reduceIte, decide_eq_true_eq]
  by_cases hp : y.val.tdiv 2 + boolInt (g20USTie mode y.val q.val) ≤ rem.val <;>
    by_cases hn : -(y.val.tdiv 2) +
      boolInt (if mode = .NearestTiesUp then true else g20USTie mode y.val q.val) ≤ rem.val <;>
    by_cases hy0 : 0 ≤ y.val <;> cases mode <;>
    simp only [g20USTie, reduceCtorEq, ↓reduceIte, boolInt, decide_eq_true_eq] at hp hn
  all_goals
    simp only [g20USOpsOdd hs, g20USOpsEven, g20USOpsHalf hs,
      Bind.bind, Except.bind, Pure.pure, Except.pure, reduceCtorEq, ↓reduceIte]
    simp only [unsignedSignedNearestOps, Bind.bind, Except.bind, Pure.pure, Except.pure,
      le_eq, g20USPositiveThreshold hs y, g20USNegativeThreshold hs y, decide_eq_true_eq,
      g20USTie, reduceCtorEq, ↓reduceIte, boolInt, hy0, hp, hn]

theorem g20USNearestAddLit (t : IntTy) (n : Int) (b : Bool) :
    bitAddBool (JuliaLean.base.int.lit t n) b = JuliaLean.base.int.lit t (n + boolInt b) := by
  apply Subtype.ext
  rw [g20MixedAddBool_val]
  exact wrapInt_add_left t n (boolInt b)

theorem g20USNearestSubLit (t : IntTy) (n : Int) (b : Bool) :
    bitSubBool (JuliaLean.base.int.lit t n) b = JuliaLean.base.int.lit t (n - boolInt b) := by
  apply Subtype.ext
  rw [g20MixedSubBool_val]
  exact wrapInt_sub_left t n (boolInt b)

theorem g20USNearestRaw {u s : IntTy} (hu : u.signed = false) (hs : s.signed = true)
    (x : JInt u) (y : JInt s) (mode : NearestMode) :
    (do let pair ← nearestDivremTyped (unsignedSignedNearestOps (u := u)) mode x y
        pure pair.1) =
      if y.val = 0 then .error .divideError else
        .ok (JInt.lit (u.promote s.toUnsigned).toSigned.toUnsigned
          (g20USNearestRawAnswer x.val y.val mode)) := by
  have hqr := g20USDivrem hu hs x y
  by_cases hy : y.val = 0
  · rw [ite_eq_left hy] at hqr ⊢
    have hqr' : (unsignedSignedNearestOps (s := s) (u := u)).truncDivrem x y =
        .error .divideError := hqr
    simp only [nearestDivremTyped, hqr', Bind.bind, Except.bind]
  · rw [ite_eq_right hy] at hqr ⊢
    rw [g20USNearestForm hu hs x y mode _ _ hqr, g20USRemValue hu hs x y]
    have hpar : (JuliaLean.base.int.lit (u.promote s.toUnsigned).toSigned.toUnsigned
        (x.val.tdiv y.val)).val % 2 = x.val.tdiv y.val % 2 :=
      g20MixedParityWrap _ _
    simp only [g20USTie, hpar, g20USNearestRawAnswer]
    by_cases hy0 : 0 ≤ y.val
    · simp only [hy0, ite_true]
      by_cases hp : y.val.tdiv 2 + boolInt (if mode = .Nearest then
          decide (y.val.tmod 2 ≠ 0) || decide (x.val.tdiv y.val % 2 = 0)
          else decide (y.val.tmod 2 ≠ 0)) ≤ x.val.tmod y.val
      · rw [ite_eq_left hp, ite_eq_left hp, g20USNearestAddLit]
        rfl
      · rw [ite_eq_right hp, ite_eq_right hp]
        rfl
    · simp only [hy0, ite_false]
      by_cases hn : -(y.val.tdiv 2) + boolInt (if mode = .NearestTiesUp then true
          else if mode = .Nearest then
            decide (y.val.tmod 2 ≠ 0) || decide (x.val.tdiv y.val % 2 = 0)
          else decide (y.val.tmod 2 ≠ 0)) ≤ x.val.tmod y.val
      · rw [ite_eq_left hn, ite_eq_left hn, g20USNearestSubLit]
        rfl
      · rw [ite_eq_right hn, ite_eq_right hn]
        rfl

theorem g20USNearestRounded {u s : IntTy} (hu : u.signed = false) (hs : s.signed = true)
    (x : JInt u) (y : JInt s) (mode : NearestMode) :
    (do let pair ← nearestDivremTyped (unsignedSignedNearestOps (u := u)) mode x y
        pure pair.1) =
      if y.val = 0 then .error .divideError else
        .ok (JInt.wrap (u.promote s.toUnsigned).toSigned.toUnsigned
          (rounded x.val y.val (g20NearestRounding mode))) := by
  rw [g20USNearestRaw hu hs]
  by_cases hy : y.val = 0
  · simp only [hy, ite_true]
  · rw [ite_eq_right hy, ite_eq_right hy,
      g20USNearestRawAnswer_eq_rounded x.val y.val (nonneg_of_unsigned hu x) hy]
    rfl

theorem g20USModeNearest {u s : IntTy} (hu : u.signed = false) (hs : s.signed = true)
    (x : JInt u) (y : JInt s) (mode : NearestMode) :
    mixedDivUnsignedSigned x y (sourceRoundingMode (g20NearestRounding mode)) =
      if y.val = 0 then .error .divideError else
        .ok (JInt.wrap (u.promote s.toUnsigned).toSigned.toUnsigned
          (rounded x.val y.val (g20NearestRounding mode))) := by
  have hh := g20USNearestRounded hu hs x y mode
  cases mode <;>
    simpa only [mixedDivUnsignedSigned, mixedNativeMode, g20NearestRounding,
      sourceRoundingMode, reduceCtorEq, ite_false, ite_true, div_Integer_Nearest] using hh


end JuliaLean.Derived.Topic10.Group2

namespace JuliaLean.Derived.Topic10.Group2
open JuliaLean JuliaLean.base.rational
open JuliaLean.Proofs.base.rational
open JuliaLean.Proofs.base.rational.ComparisonAndRoundingLemmas
open JuliaLean.Proofs.base.int

theorem g20USDirectedToZero {u s : IntTy} (hu : u.signed = false) (hs : s.signed = true)
    (x : JInt u) (y : JInt s) :
    JuliaLean.base.div.mixedDivUnsignedSigned x y (sourceRoundingMode .toZero) =
      if y.val = 0 then .error .divideError
      else .ok (JInt.wrap (u.promote s.toUnsigned).toSigned.toUnsigned
        (rounded x.val y.val .toZero)) := by
  exact g20USDiv hu hs x y

theorem g20USDirectedDown {u s : IntTy} (hu : u.signed = false) (hs : s.signed = true)
    (x : JInt u) (y : JInt s) :
    JuliaLean.base.div.mixedDivUnsignedSigned x y (sourceRoundingMode .down) =
      if y.val = 0 then .error .divideError
      else .ok (JInt.wrap (u.promote s.toUnsigned).toSigned.toUnsigned
        (rounded x.val y.val .down)) := by
  change (do
    let (q, r) ← JuliaLean.base.int.divrem_Unsigned_BitSigned
      @JuliaLean.base.div.sameSignTruncDivrem x y
    pure (JuliaLean.base.div.bitSubBool q
      (JuliaLean.base.int.signbit y && !decide (r.val = 0)))) = _
  rw [g20USDivrem hu hs x y]
  by_cases hy : y.val = 0
  · simp only [hy, ↓reduceIte, Bind.bind, Except.bind]
  · simp only [hy, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
    congr 1
    apply Subtype.ext
    rw [g20MixedSubBool_val, g20MixedSignbit_eq, g20USRemValue hu hs]
    change wrapInt (u.promote s.toUnsigned).toSigned.toUnsigned
      (wrapInt (u.promote s.toUnsigned).toSigned.toUnsigned (x.val.tdiv y.val) -
        if decide (y.val < 0) && !decide (x.val.tmod y.val = 0) then 1 else 0) =
      wrapInt (u.promote s.toUnsigned).toSigned.toUnsigned (x.val.fdiv y.val)
    rw [wrapInt_sub_left, g2Fdiv_eq_tdiv_sub x.val y.val hy]
    have hx : ¬ x.val < 0 := Int.not_lt.mpr (nonneg_of_unsigned hu x)
    by_cases hn : y.val < 0 <;> by_cases hr : x.val.tmod y.val = 0 <;>
      simp only [hx, hn, hr, ne_eq, not_false_eq_true, not_true_eq_false,
        decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.true_and, Bool.false_and, Bool.false_eq_true, true_and, false_and, and_false,
        eq_iff_iff, false_iff, iff_false, iff_self, ↓reduceIte]

theorem g20USDirectedUp {u s : IntTy} (hu : u.signed = false) (hs : s.signed = true)
    (x : JInt u) (y : JInt s) :
    JuliaLean.base.div.mixedDivUnsignedSigned x y (sourceRoundingMode .up) =
      if y.val = 0 then .error .divideError
      else .ok (JInt.wrap (u.promote s.toUnsigned).toSigned.toUnsigned
        (rounded x.val y.val .up)) := by
  change (do
    let (q, r) ← JuliaLean.base.int.divrem_Unsigned_BitSigned
      @JuliaLean.base.div.sameSignTruncDivrem x y
    pure (JuliaLean.base.div.bitAddBool q
      (!JuliaLean.base.int.signbit y && !decide (r.val = 0)))) = _
  rw [g20USDivrem hu hs x y]
  by_cases hy : y.val = 0
  · simp only [hy, ↓reduceIte, Bind.bind, Except.bind]
  · simp only [hy, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
    congr 1
    apply Subtype.ext
    rw [g20MixedAddBool_val, g20MixedSignbit_eq, g20USRemValue hu hs]
    change wrapInt (u.promote s.toUnsigned).toSigned.toUnsigned
      (wrapInt (u.promote s.toUnsigned).toSigned.toUnsigned (x.val.tdiv y.val) +
        if !decide (y.val < 0) && !decide (x.val.tmod y.val = 0) then 1 else 0) =
      wrapInt (u.promote s.toUnsigned).toSigned.toUnsigned (-((-x.val).fdiv y.val))
    rw [wrapInt_add_left, g2Cdiv_eq_tdiv_add x.val y.val hy]
    have hx : ¬ x.val < 0 := Int.not_lt.mpr (nonneg_of_unsigned hu x)
    by_cases hn : y.val < 0 <;> by_cases hr : x.val.tmod y.val = 0 <;>
      simp only [hx, hn, hr, ne_eq, not_false_eq_true, not_true_eq_false,
        decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.true_and, Bool.false_and, Bool.false_eq_true, true_and, false_and, and_false,
        eq_iff_iff, false_iff, iff_false, iff_self, ↓reduceIte]

theorem g20USDirectedFromZero {u s : IntTy} (hu : u.signed = false) (hs : s.signed = true)
    (x : JInt u) (y : JInt s) :
    JuliaLean.base.div.mixedDivUnsignedSigned x y (sourceRoundingMode .fromZero) =
      if y.val = 0 then .error .divideError
      else .ok (JInt.wrap (u.promote s.toUnsigned).toSigned.toUnsigned
        (rounded x.val y.val .fromZero)) := by
  change (if JuliaLean.base.int.signbit x = JuliaLean.base.int.signbit y then
    JuliaLean.base.div.mixedDivUnsignedSigned x y (sourceRoundingMode .up)
    else JuliaLean.base.div.mixedDivUnsignedSigned x y (sourceRoundingMode .down)) = _
  rw [g20USDirectedUp hu hs, g20USDirectedDown hu hs,
    g20MixedSignbit_eq, g20MixedSignbit_eq]
  by_cases hy : y.val = 0
  · simp only [hy, ↓reduceIte, ite_self]
  · rw [g2RoundedFromZero x.val y.val hy]
    simp only [hy, ↓reduceIte]
    by_cases he : (x.val < 0) = (y.val < 0)
    · have hd : decide (x.val < 0) = decide (y.val < 0) := by simp only [he]
      simp only [he, hd, ↓reduceIte, rounded]
    · have hd : ¬ decide (x.val < 0) = decide (y.val < 0) := by
        intro h
        apply he
        exact propext (decide_eq_decide.mp h)
      simp only [he, hd, ↓reduceIte, rounded]


end JuliaLean.Derived.Topic10.Group2

namespace JuliaLean.Derived.Topic10.Group2

theorem Models1G20RoundedRationalRational_proven :
    JuliaLean.Proofs.base.rational.Models1Group20.RoundedRatRatCorrect := by
  exact g2RoundedRatRat_of_specs @g20DivgcdMixed_eq_dgBits g2RoundedValue_iff

theorem Models1G20RoundedSameRational_proven :
    JuliaLean.Proofs.base.rational.Models1Group20.RoundedSameRatCorrect := by
  exact g2RoundedSame_of_RatRat Models1G20RoundedRationalRational_proven


end JuliaLean.Derived.Topic10.Group2

namespace JuliaLean.Derived.Topic10.Group2
open JuliaLean JuliaLean.base.rational
open JuliaLean.Proofs.base.rational.Models1Group20

theorem g20UnsignedSignedRoundedFormula_proven : g2UnsignedSignedRoundedFormula := by
  intro u s hu hs x y mode
  cases mode with
  | toZero => exact g20USDirectedToZero hu hs x y
  | down => exact g20USDirectedDown hu hs x y
  | up => exact g20USDirectedUp hu hs x y
  | nearest => exact g20USModeNearest hu hs x y .Nearest
  | nearestAway => exact g20USModeNearest hu hs x y .NearestTiesAway
  | nearestUp => exact g20USModeNearest hu hs x y .NearestTiesUp
  | fromZero => exact g20USDirectedFromZero hu hs x y

theorem g20NativeRoundedLaw_proven : g20NativeRoundedLaw := by
  exact g2NativeRounded_of_branch_formulas g20SignedUnsignedRoundedFormula_proven
    g20UnsignedSignedRoundedFormula_proven g2RoundedValue_iff

theorem Models1G20RoundedRationalInteger_proven :
    JuliaLean.Proofs.base.rational.Models1Group20.RoundedRatIntegerCorrect := by
  exact g20RoundedRatInteger_of_native g20NativeRoundedLaw_proven g20ScaleRoundedLaw_proven

theorem Models1G20RoundedIntegerRational_proven :
    JuliaLean.Proofs.base.rational.Models1Group20.RoundedIntegerRatCorrect := by
  exact g20RoundedIntegerRat_of_native g20NativeRoundedLaw_proven g20ScaleRoundedLaw_proven

theorem Models1G20DefaultDiv_proven :
    JuliaLean.Proofs.base.rational.Models1Group20.DefaultDivCorrect := by
  exact g2DefaultDiv_of_rounded Models1G20RoundedRationalInteger_proven
    Models1G20RoundedIntegerRational_proven Models1G20RoundedRationalRational_proven

theorem Models1G20DefaultFld_proven :
    JuliaLean.Proofs.base.rational.Models1Group20.DefaultFldCorrect := by
  exact g2DefaultFld_of_rounded Models1G20RoundedRationalInteger_proven
    Models1G20RoundedIntegerRational_proven Models1G20RoundedRationalRational_proven

theorem Models1G20DefaultCld_proven :
    JuliaLean.Proofs.base.rational.Models1Group20.DefaultCldCorrect := by
  exact g2DefaultCld_of_rounded Models1G20RoundedRationalInteger_proven
    Models1G20RoundedIntegerRational_proven Models1G20RoundedRationalRational_proven


end JuliaLean.Derived.Topic10.Group2

namespace JuliaLean.Proofs.base.rational.Models1Group20

open JuliaLean.Registry
open JuliaLean JuliaLean.base.rational JuliaLean.base.rational.Models1Group20

/-- Registry additions for the late rounded-division section; concatenate
this list into the assigned namespace's `entriesModels1Group20`. -/
def roundedDivisionEntries : List JuliaLean.Registry.Entry := [
  { id := "rational-rounded-rational-integer", juliaFile := "base/rational.jl",
    juliaFns := ["div(x::Rational, y::Integer, r::RoundingMode)"],
    statement := "For all represented native integer widths, normalized finite or infinite rational inputs, and all seven rounding modes, zero-gcd, conversion and checked-product errors obey their source order; final division raises DivideError exactly for zero divisor or signed typemin/-1, and every other final division succeeds with the independently specified rounded quotient modulo the actual result width, exactly when representable.",
    source := "base/rational.jl:586-589; base/div.jl:5-13; base/rounding.jl:48-110",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models1Group20.RoundedRatIntegerCorrect, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20RoundedRationalInteger_proven,
    notes := "Native BitInteger domain only; no callee correctness assumptions. BigInt, Bool and custom Integer dispatch are outside these new bindings. Mathematical overflow inputs remain in the property domain." },
  { id := "rational-rounded-integer-rational", juliaFile := "base/rational.jl",
    juliaFns := ["div(x::Integer, y::Rational, r::RoundingMode)"],
    statement := "For all represented native integer widths, normalized finite or infinite rational inputs, and all seven rounding modes, zero-gcd, conversion and checked-product errors obey their source order; final division raises DivideError exactly for zero divisor or signed typemin/-1, and every other final division succeeds with the independently specified rounded quotient modulo the actual result width, exactly when representable.",
    source := "base/rational.jl:590-593; base/div.jl:5-13; base/rounding.jl:48-110",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models1Group20.RoundedIntegerRatCorrect, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20RoundedIntegerRational_proven,
    notes := "Native BitInteger domain only; no callee correctness assumptions. BigInt, Bool and custom Integer dispatch are outside these new bindings. Mathematical overflow inputs remain in the property domain." },
  { id := "rational-rounded-rational-rational", juliaFile := "base/rational.jl",
    juliaFns := ["div(x::Rational, y::Rational, r::RoundingMode)"],
    statement := "For all represented native integer widths, normalized finite or infinite rational inputs, and all seven rounding modes, zero-gcd, conversion and checked-product errors obey their source order; final division raises DivideError exactly for zero divisor or signed typemin/-1, and every other final division succeeds with the independently specified rounded quotient modulo the actual result width, exactly when representable.",
    source := "base/rational.jl:594-598; base/div.jl:5-13; base/rounding.jl:48-110",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models1Group20.RoundedRatRatCorrect, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20RoundedRationalRational_proven,
    notes := "Native BitInteger domain only; no callee correctness assumptions. BigInt, Bool and custom Integer dispatch are outside these new bindings. Mathematical overflow inputs remain in the property domain." },
  { id := "rational-rounded-same-rational", juliaFile := "base/rational.jl",
    juliaFns := ["div(x::T, y::T, r::RoundingMode) where {T<:Rational}"],
    statement := "For all represented native integer widths, normalized finite or infinite rational inputs, and all seven rounding modes, zero-gcd, conversion and checked-product errors obey their source order; final division raises DivideError exactly for zero divisor or signed typemin/-1, and every other final division succeeds with the independently specified rounded quotient modulo the actual result width, exactly when representable.",
    source := "base/rational.jl:602-603; base/div.jl:5-13; base/rounding.jl:48-110",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models1Group20.RoundedSameRatCorrect, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20RoundedSameRational_proven,
    notes := "Native BitInteger domain only; no callee correctness assumptions. BigInt, Bool and custom Integer dispatch are outside these new bindings. Mathematical overflow inputs remain in the property domain." },
  { id := "rational-default-div", juliaFile := "base/rational.jl",
    juliaFns := ["div(x::Rational, y::Integer)", "div(x::Integer, y::Rational)", "div(x::Rational, y::Rational)"],
    statement := "For all represented native integer widths, normalized finite or infinite rational inputs, and rounding toward zero, zero-gcd, conversion and checked-product errors obey their source order; final division raises DivideError exactly for zero divisor or signed typemin/-1, and every other final division succeeds with the independently specified rounded quotient modulo the actual result width, exactly when representable.",
    source := "base/rational.jl:606-606; base/div.jl:5-13; base/rounding.jl:48-110",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models1Group20.DefaultDivCorrect, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20DefaultDiv_proven,
    notes := "Native BitInteger domain only; no callee correctness assumptions. BigInt, Bool and custom Integer dispatch are outside these new bindings. Mathematical overflow inputs remain in the property domain." },
  { id := "rational-default-fld", juliaFile := "base/rational.jl",
    juliaFns := ["fld(x::Rational, y::Integer)", "fld(x::Integer, y::Rational)", "fld(x::Rational, y::Rational)"],
    statement := "For all represented native integer widths, normalized finite or infinite rational inputs, and rounding downward, zero-gcd, conversion and checked-product errors obey their source order; final division raises DivideError exactly for zero divisor or signed typemin/-1, and every other final division succeeds with the independently specified rounded quotient modulo the actual result width, exactly when representable.",
    source := "base/rational.jl:607-607; base/div.jl:5-13; base/rounding.jl:48-110",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models1Group20.DefaultFldCorrect, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20DefaultFld_proven,
    notes := "Native BitInteger domain only; no callee correctness assumptions. BigInt, Bool and custom Integer dispatch are outside these new bindings. Mathematical overflow inputs remain in the property domain." },
  { id := "rational-default-cld", juliaFile := "base/rational.jl",
    juliaFns := ["cld(x::Rational, y::Integer)", "cld(x::Integer, y::Rational)", "cld(x::Rational, y::Rational)"],
    statement := "For all represented native integer widths, normalized finite or infinite rational inputs, and rounding upward, zero-gcd, conversion and checked-product errors obey their source order; final division raises DivideError exactly for zero divisor or signed typemin/-1, and every other final division succeeds with the independently specified rounded quotient modulo the actual result width, exactly when representable.",
    source := "base/rational.jl:608-608; base/div.jl:5-13; base/rounding.jl:48-110",
    status := .proven, prop := ``JuliaLean.Proofs.base.rational.Models1Group20.DefaultCldCorrect, thm := some ``JuliaLean.Derived.Topic10.Group2.Models1G20DefaultCld_proven,
    notes := "Native BitInteger domain only; no callee correctness assumptions. BigInt, Bool and custom Integer dispatch are outside these new bindings. Mathematical overflow inputs remain in the property domain." }
]

end JuliaLean.Proofs.base.rational.Models1Group20
