import JuliaLean.Proofs.base.rational.ConstructorLemmas

namespace JuliaLean.Proofs.base.rational

open JuliaLean JuliaLean.Promotion
open JuliaLean.base.rational
attribute [local instance] instDecidableEqExceptTJlErrorOption

namespace ComparisonAndRoundingLemmas

open JuliaLean JuliaLean.Promotion JuliaLean.base.rational
open JuliaLean.Proofs.base.int
open JuliaLean.Proofs.base.rational.CoreLemmas
open JuliaLean.Proofs.base.rational.DivGcdCtorLemmas

set_option maxRecDepth 4096

/-! ## Canonical Fraction & Extended Order Lemmas -/

def compareExtended (n d m e : Int) : Int :=
  if d = 0 then
    if e = 0 then intCmp (intSign n) (intSign m) else intSign n
  else if e = 0 then -intSign m
  else intCmp (n * e) (m * d)

theorem normalized_extremes_full {t : IntTy} {q : Rat t} (hq : Normalized q) :
    (q.num.val = 0 → q.den.val = 1) ∧
    (q.den.val = 0 → q.num.val.natAbs = 1 ∧ (q.num.val = 1 ∨ q.num.val = -1)) := by
  rcases hq with ⟨hd0, hgcd⟩
  refine ⟨fun hn0 => ?_, fun hd_zero => ?_⟩
  · rw [hn0, Int.natAbs_zero, Nat.gcd_zero_left] at hgcd
    omega
  · rw [hd_zero, Int.natAbs_zero, Nat.gcd_zero_right] at hgcd
    exact ⟨hgcd, by omega⟩

theorem canonical_unique_components {n1 d1 n2 d2 : Int}
    (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hg1 : Nat.gcd n1.natAbs d1.natAbs = 1)
    (hg2 : Nat.gcd n2.natAbs d2.natAbs = 1)
    (hcross : n1 * d2 = n2 * d1) :
    n1 = n2 ∧ d1 = d2 := by
  have habs_eq : n1.natAbs * d2.natAbs = n2.natAbs * d1.natAbs := by
    have := congrArg Int.natAbs hcross
    simpa [Int.natAbs_mul] using this
  have hd1_dvd : d1.natAbs ∣ d2.natAbs := by
    have hdvd_prod : d1.natAbs ∣ d2.natAbs * n1.natAbs := by
      rw [Nat.mul_comm, habs_eq]
      exact ⟨n2.natAbs, (Nat.mul_comm _ _).symm⟩
    exact (Nat.Coprime.symm hg1).dvd_of_dvd_mul_right hdvd_prod
  have hd2_dvd : d2.natAbs ∣ d1.natAbs := by
    have hdvd_prod : d2.natAbs ∣ d1.natAbs * n2.natAbs := by
      rw [Nat.mul_comm, ← habs_eq]
      exact ⟨n1.natAbs, (Nat.mul_comm _ _).symm⟩
    exact (Nat.Coprime.symm hg2).dvd_of_dvd_mul_right hdvd_prod
  have hd_abs : d1.natAbs = d2.natAbs := Nat.dvd_antisymm hd1_dvd hd2_dvd
  have hd_eq : d1 = d2 := by omega
  subst hd_eq
  exact ⟨Int.eq_of_mul_eq_mul_right (by omega) hcross, rfl⟩

theorem eqRat_normalized_iff {t s : IntTy} (x : Rat t) (y : Rat s)
    (hx : Normalized x) (hy : Normalized y) :
    eqRatSource JuliaLean.base.int.eq JuliaLean.base.int.eq x y =
      decide (compareExtended x.num.val x.den.val y.num.val y.den.val = 0) := by
  unfold eqRatSource bwand compareExtended
  rw [eq_eq x.den y.den, eq_eq x.num y.num]
  rcases hx with ⟨hxd0, hxg⟩
  rcases hy with ⟨hyd0, hyg⟩
  by_cases hdx : x.den.val = 0
  · by_cases hdy : y.den.val = 0
    · have hxn := (normalized_extremes_full ⟨hxd0, hxg⟩).2 hdx
      have hyn := (normalized_extremes_full ⟨hyd0, hyg⟩).2 hdy
      simp only [hdx, hdy, ↓reduceIte, decide_true, intCmp, intSign]
      rcases hxn.2 with hxn1 | hxn1 <;> rcases hyn.2 with hyn1 | hyn1 <;>
        simp [hxn1, hyn1]
    · have hxn := (normalized_extremes_full ⟨hxd0, hxg⟩).2 hdx
      have hne_d : x.den.val ≠ y.den.val := by omega
      rw [decide_eq_false hne_d]
      simp only [hdx, hdy, ↓reduceIte, intSign]
      rcases hxn.2 with hxn1 | hxn1 <;> simp [hxn1]
  · by_cases hdy : y.den.val = 0
    · have hyn := (normalized_extremes_full ⟨hyd0, hyg⟩).2 hdy
      have hne_d : x.den.val ≠ y.den.val := by omega
      rw [decide_eq_false hne_d]
      simp only [hdx, hdy, ↓reduceIte, intSign]
      rcases hyn.2 with hyn1 | hyn1 <;> simp [hyn1]
    · simp only [hdx, hdy, ↓reduceIte, intCmp]
      have hxd_pos : 0 < x.den.val := by omega
      have hyd_pos : 0 < y.den.val := by omega
      by_cases hcross : x.num.val * y.den.val = y.num.val * x.den.val
      · have ⟨hn_eq, hd_eq⟩ := canonical_unique_components hxd_pos hyd_pos hxg hyg hcross
        have hlt1 : ¬ (x.num.val * y.den.val < y.num.val * x.den.val) := by omega
        have hlt2 : ¬ (y.num.val * x.den.val < x.num.val * y.den.val) := by omega
        simp [hn_eq, hd_eq, hlt1, hlt2]
      · have hnot_both : ¬ (x.den.val = y.den.val ∧ x.num.val = y.num.val) := by
          rintro ⟨hd_eq, hn_eq⟩
          apply hcross
          rw [hd_eq, hn_eq]
        have hcmp_nz : (if x.num.val * y.den.val < y.num.val * x.den.val then (-1 : Int)
            else if y.num.val * x.den.val < x.num.val * y.den.val then 1 else 0) ≠ 0 := by
          by_cases hlt : x.num.val * y.den.val < y.num.val * x.den.val
          · simp [hlt]
          · have hgt : y.num.val * x.den.val < x.num.val * y.den.val := by omega
            simp [hlt, hgt]
        rw [decide_eq_false hcmp_nz]
        by_cases hd_eq : x.den.val = y.den.val
        · have hn_ne : x.num.val ≠ y.num.val := fun hn_eq => hnot_both ⟨hd_eq, hn_eq⟩
          simp [hd_eq, hn_ne]
        · simp [hd_eq]
theorem lt_le_Rat_normalized_iff {t s : IntTy} {WX WY : Type}
    (wXY : JInt t → JInt s → WX) (wYX : JInt t → JInt s → WY)
    (vX : WX → Int) (vY : WY → Int)
    (ltW : WX → WY → Bool) (leW : WX → WY → Bool)
    (hwXY : ∀ a b, vX (wXY a b) = a.val * b.val)
    (hwYX : ∀ a b, vY (wYX a b) = a.val * b.val)
    (hltW : ∀ u v, ltW u v = decide (vX u < vY v))
    (hleW : ∀ u v, leW u v = decide (vX u ≤ vY v))
    (x : Rat t) (y : Rat s) (hx : Normalized x) (hy : Normalized y) :
    let c := compareExtended x.num.val x.den.val y.num.val y.den.val
    ltRatSource JuliaLean.base.int.eq JuliaLean.base.int.lt wXY wYX ltW x y = decide (c < 0) ∧
    leRatSource JuliaLean.base.int.eq JuliaLean.base.int.le wXY wYX leW x y = decide (c ≤ 0) := by
  intro c
  unfold ltRatSource leRatSource
  rw [eq_eq x.den y.den, lt_eq x.num y.num, le_eq x.num y.num, hltW, hleW, hwXY, hwYX]
  rcases hx with ⟨hxd0, hxg⟩
  rcases hy with ⟨hyd0, hyg⟩
  dsimp only [c, compareExtended, intCmp, intSign]
  by_cases hdx : x.den.val = 0
  · by_cases hdy : y.den.val = 0
    · have hxn := (normalized_extremes_full ⟨hxd0, hxg⟩).2 hdx
      have hyn := (normalized_extremes_full ⟨hyd0, hyg⟩).2 hdy
      simp only [hdx, hdy, ↓reduceIte]
      rcases hxn.2 with hxn1 | hxn1 <;> rcases hyn.2 with hyn1 | hyn1 <;>
        simp [hxn1, hyn1]
    · have hxn := (normalized_extremes_full ⟨hxd0, hxg⟩).2 hdx
      have hyd_pos : 0 < y.den.val := by omega
      have hne_d : x.den.val ≠ y.den.val := by omega
      rw [decide_eq_false hne_d]
      simp only [hdx, hdy, Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
      rcases hxn.2 with hxn1 | hxn1
      · simp [hxn1, show ¬ (1 : Int) < 0 by decide, show (1 : Int) > 0 by decide,
          show ¬ y.den.val < 0 by omega, show ¬ y.den.val ≤ 0 by omega]
      · simp [hxn1, hyd_pos, show -y.den.val ≤ 0 by omega]
  · by_cases hdy : y.den.val = 0
    · have hyn := (normalized_extremes_full ⟨hyd0, hyg⟩).2 hdy
      have hxd_pos : 0 < x.den.val := by omega
      have hne_d : x.den.val ≠ y.den.val := by omega
      rw [decide_eq_false hne_d]
      simp only [hdx, hdy, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
      rcases hyn.2 with hyn1 | hyn1
      · simp [hyn1, hxd_pos, show 0 ≤ x.den.val by omega,
          show ¬ (1 : Int) < 0 by decide, show (1 : Int) > 0 by decide]
      · simp [hyn1, show (-1 : Int) < 0 by decide,
          show ¬ x.den.val < 0 by omega, show ¬ x.den.val ≤ 0 by omega]
    · have hxd_pos : 0 < x.den.val := by omega
      have hyd_pos : 0 < y.den.val := by omega
      simp only [hdx, hdy, ↓reduceIte]
      by_cases hd_eq : x.den.val = y.den.val
      · simp only [hd_eq, ↓reduceIte]
        have hlt_iff : x.num.val < y.num.val ↔ x.num.val * y.den.val < y.num.val * y.den.val :=
          ⟨fun h => Int.mul_lt_mul_of_pos_right h hyd_pos,
           fun h => Decidable.byContradiction fun hge =>
             absurd h (Int.not_lt.mpr (Int.mul_le_mul_of_nonneg_right (by omega) (by omega)))⟩
        by_cases hlt : x.num.val < y.num.val
        · have hlt_m : x.num.val * y.den.val < y.num.val * y.den.val := hlt_iff.mp hlt
          simp [hlt, hlt_m, show x.num.val ≤ y.num.val by omega]
        · have hnot_lt_m : ¬ (x.num.val * y.den.val < y.num.val * y.den.val) :=
            fun hm => hlt (hlt_iff.mpr hm)
          by_cases hgt : y.num.val < x.num.val
          · have hgt_m : y.num.val * y.den.val < x.num.val * y.den.val :=
              Int.mul_lt_mul_of_pos_right hgt hyd_pos
            simp [hlt, hnot_lt_m, hgt_m, show ¬ x.num.val ≤ y.num.val by omega]
          · have heq : x.num.val = y.num.val := by omega
            simp [heq]
      · simp only [hd_eq, ↓reduceIte, Int.mul_comm x.den.val y.num.val]
        by_cases hlt : x.num.val * y.den.val < y.num.val * x.den.val
        · simp [hlt, show x.num.val * y.den.val ≤ y.num.val * x.den.val by omega]
        · by_cases hgt : y.num.val * x.den.val < x.num.val * y.den.val
          · simp [hlt, hgt, show ¬ x.num.val * y.den.val ≤ y.num.val * x.den.val by omega]
          · have heq : x.num.val * y.den.val = y.num.val * x.den.val := by omega
            simp [heq]

/-! ## Widening lemmas for `widenMultiply` and `Widening` -/

inductive Widening : IntTy → IntTy → Type → Type where
  | same (t s wt ws : IntTy) (hs : t.signed = s.signed)
      (ht : JuliaLean.base.int.widenType t = some wt)
      (hu : JuliaLean.base.int.widenType s = some ws) : Widening t s (JInt (wt.promote ws))
  | signedUnsigned (t s wt ws : IntTy) (hs : t.signed = true) (hu : s.signed = false)
      (ht : JuliaLean.base.int.widenType t = some wt)
      (hw : JuliaLean.base.int.widenType s = some ws) : Widening t s (JInt (wt.promote ws.toSigned))
  | unsignedSigned (t s wt ws : IntTy) (hs : t.signed = false) (hu : s.signed = true)
      (ht : JuliaLean.base.int.widenType t = some wt)
      (hw : JuliaLean.base.int.widenType s = some ws) : Widening t s (JInt (wt.toSigned.promote ws))

namespace Widening
def product {t s : IntTy} {W : Type} : Widening t s W → JInt t → JInt s → W
  | .same _ _ wt ws _ _ _, a, b => JuliaLean.base.int.okOf
      (JuliaLean.base.number.widemul
        (fun x => .ok (JuliaLean.base.int.widenTo wt x))
        (fun x => .ok (JuliaLean.base.int.widenTo ws x))
        (fun x y => .ok (JuliaLean.base.int.binop JuliaLean.base.int.mulSame x y)) a b)
      (by intro e h; cases h)
  | .signedUnsigned _ _ wt ws _ _ _ _, a, b =>
      JuliaLean.base.int.widemul_Signed_Unsigned
        (JuliaLean.base.int.widenTo wt) (JuliaLean.base.int.widenTo ws) a b
  | .unsignedSigned _ _ wt ws _ _ _ _, a, b =>
      JuliaLean.base.int.widemul_Unsigned_Signed
        (JuliaLean.base.int.widenTo wt) (JuliaLean.base.int.widenTo ws) a b

def val {t s : IntTy} {W : Type} : Widening t s W → W → Int
  | .same .., w => w.val
  | .signedUnsigned .., w => w.val
  | .unsignedSigned .., w => w.val
end Widening

private theorem widen_same_product_fits {t s wt ws : IntTy}
    (hs : t.signed = s.signed)
    (ht : JuliaLean.base.int.widenType t = some wt)
    (hu : JuliaLean.base.int.widenType s = some ws)
    (a : JInt t) (b : JInt s) :
    let P := wt.promote ws
    (wt.min ≤ a.val ∧ a.val ≤ wt.max) ∧
    (ws.min ≤ b.val ∧ b.val ≤ ws.max) ∧
    (P.min ≤ a.val ∧ a.val ≤ P.max) ∧
    (P.min ≤ b.val ∧ b.val ≤ P.max) ∧
    (P.min ≤ a.val * b.val ∧ a.val * b.val ≤ P.max) := by
  have ha := a.property
  have hb := b.property
  have hK : ∀ {u : IntTy} (x : JInt u), x.val.natAbs ≤ max u.min.natAbs u.max.natAbs := fun {u} x => by
    have := x.property
    cases u <;> simp_all [IntTy.signed, IntTy.min, IntTy.max, IntTy.bits] <;> omega
  have hbound := mul_natAbs_le (hK a) (hK b)
  have hnn : 0 ≤ a.val → 0 ≤ b.val → 0 ≤ a.val * b.val := Int.mul_nonneg
  cases t <;> cases s <;>
    simp only [JuliaLean.base.int.widenType, JuliaLean.base.int.widen_Int8,
      JuliaLean.base.int.widen_Int16, JuliaLean.base.int.widen_Int32,
      JuliaLean.base.int.widen_Int64, JuliaLean.base.int.widen_UInt8,
      JuliaLean.base.int.widen_UInt16, JuliaLean.base.int.widen_UInt32,
      JuliaLean.base.int.widen_UInt64, Option.some.injEq, reduceCtorEq] at ht hu
  all_goals (try contradiction)
  all_goals
    subst ht; subst hu
    try (simp [IntTy.signed] at hs)
    simp only [IntTy.promote, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at ha hb hbound ⊢
    simp at ha hb hbound ⊢
    omega
theorem widening_product_val {t s : IntTy} {W : Type} (w : Widening t s W)
    (a : JInt t) (b : JInt s) :
    w.val (w.product a b) = a.val * b.val := by
  cases w with
  | same wt ws hs ht hu =>
    dsimp only [Widening.product, Widening.val]
    have hok : JuliaLean.base.number.widemul
        (fun x => .ok (JuliaLean.base.int.widenTo wt x))
        (fun x => .ok (JuliaLean.base.int.widenTo ws x))
        (fun x y => .ok (JuliaLean.base.int.binop JuliaLean.base.int.mulSame x y)) a b =
      .ok (JuliaLean.base.int.binop JuliaLean.base.int.mulSame
        (JuliaLean.base.int.widenTo wt a) (JuliaLean.base.int.widenTo ws b)) := rfl
    rw [okOf_eq hok, binop_eq, mulSame_val, remT_val, remT_val, widenTo_val, widenTo_val]
    obtain ⟨hwt_a, hws_b, hP_a, hP_b, hP_prod⟩ := widen_same_product_fits hs ht hu a b
    rw [wrapInt_of_inRange wt a.val hwt_a,
        wrapInt_of_inRange ws b.val hws_b,
        wrapInt_of_inRange (wt.promote ws) a.val hP_a,
        wrapInt_of_inRange (wt.promote ws) b.val hP_b,
        wrapInt_of_inRange (wt.promote ws) (a.val * b.val) hP_prod]
  | signedUnsigned wt ws hs hu ht hw =>
    dsimp only [Widening.product, Widening.val]
    have hwt : ∀ x : JInt t, (JuliaLean.base.int.widenTo wt x).val = x.val := fun x => by
      have hx := x.property
      rw [widenTo_val]
      cases t <;>
        simp only [JuliaLean.base.int.widenType, JuliaLean.base.int.widen_Int8,
          JuliaLean.base.int.widen_Int16, JuliaLean.base.int.widen_Int32,
          JuliaLean.base.int.widen_Int64, Option.some.injEq, reduceCtorEq] at ht
      all_goals (try contradiction)
      all_goals (subst ht; exact wrapInt_of_inRange _ _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hx ⊢; omega))
    have hws : ∀ y : JInt s, (JuliaLean.base.int.widenTo ws y).val = y.val := fun y => by
      have hy := y.property
      rw [widenTo_val]
      cases s <;>
        simp only [JuliaLean.base.int.widenType, JuliaLean.base.int.widen_UInt8,
          JuliaLean.base.int.widen_UInt16, JuliaLean.base.int.widen_UInt32,
          JuliaLean.base.int.widen_UInt64, Option.some.injEq, reduceCtorEq] at hw
      all_goals (try contradiction)
      all_goals (subst hw; exact wrapInt_of_inRange _ _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hy ⊢; omega))
    exact (widemulExact_proven.1 t s wt ws hs hu ht hw
      (JuliaLean.base.int.widenTo wt) (JuliaLean.base.int.widenTo ws) hwt hws a b).1
  | unsignedSigned wt ws hs hu ht hw =>
    dsimp only [Widening.product, Widening.val]
    have hwt : ∀ x : JInt t, (JuliaLean.base.int.widenTo wt x).val = x.val := fun x => by
      have hx := x.property
      rw [widenTo_val]
      cases t <;>
        simp only [JuliaLean.base.int.widenType, JuliaLean.base.int.widen_UInt8,
          JuliaLean.base.int.widen_UInt16, JuliaLean.base.int.widen_UInt32,
          JuliaLean.base.int.widen_UInt64, Option.some.injEq, reduceCtorEq] at ht
      all_goals (try contradiction)
      all_goals (subst ht; exact wrapInt_of_inRange _ _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hx ⊢; omega))
    have hws : ∀ y : JInt s, (JuliaLean.base.int.widenTo ws y).val = y.val := fun y => by
      have hy := y.property
      rw [widenTo_val]
      cases s <;>
        simp only [JuliaLean.base.int.widenType, JuliaLean.base.int.widen_Int8,
          JuliaLean.base.int.widen_Int16, JuliaLean.base.int.widen_Int32,
          JuliaLean.base.int.widen_Int64, Option.some.injEq, reduceCtorEq] at hw
      all_goals (try contradiction)
      all_goals (subst hw; exact wrapInt_of_inRange _ _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hy ⊢; omega))
    have h := (widemulExact_proven.1 s t ws wt hu hs hw ht
      (JuliaLean.base.int.widenTo ws) (JuliaLean.base.int.widenTo wt) hws hwt b a).2
    simpa [JuliaLean.base.int.widemul_Unsigned_Signed] using h

end ComparisonAndRoundingLemmas
end JuliaLean.Proofs.base.rational
