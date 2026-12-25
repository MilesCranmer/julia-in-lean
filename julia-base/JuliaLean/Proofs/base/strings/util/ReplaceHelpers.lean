import JuliaLean.base.strings.util
import JuliaLean.base.float
import JuliaLean.base.reduce
import JuliaLean.base.tuple
import JuliaLean.base.operators
import JuliaLean.base.strings.basic
import JuliaLean.base.strings.string
import JuliaLean.Proofs.base.int
import JuliaLean.Proofs.base.strings.basic

/-!
# Standalone proof helpers for `stringutil-replace-occurrences`

Covers `argmin` first-minimum selection via `reduce.jl`, `String` `nextind` progress and
`nextind(s, lastindex(s)) = ncodeunits(s) + 1`, exact `floor(Int, 1.2 * sizeof(s))` conversion,
and `whileLoop` / `freePatReplacer` / `tuple.getindexInt` utilities.
-/

namespace JuliaLean.Proofs.base.strings.util.ReplaceHelpers

set_option maxHeartbeats 400000
set_option maxRecDepth 1024

open JuliaLean
open JuliaLean.base.strings.basic (Index int)
open JuliaLean.base.strings.util

abbrev Raw := JuliaLean.base.strings.string.JString

theorem int_val_range (x : Int) (hlo : -(2 ^ 63) ≤ x) (hhi : x < 2 ^ 63) :
    (int x).val = x := by
  change wrapInt .i64 x = x
  exact wrapInt_of_inRange .i64 x (by
    simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)

/-! ## `argmin` first-minimum selection via `base/reduce.jl` -/

def isgtIndex : Index → Index → Bool :=
  JuliaLean.base.operators.isgreater JuliaLean.base.operators.isunordered
    JuliaLean.base.operators.isunordered
    (JuliaLean.base.operators.islessReal JuliaLean.base.int.slt_int)
    (JuliaLean.base.operators.islessReal JuliaLean.base.int.slt_int)

theorem isgtIndex_eq (a b : Index) : isgtIndex a b = decide (b.val < a.val) := by
  unfold isgtIndex JuliaLean.base.operators.isgreater JuliaLean.base.operators.isunordered
    JuliaLean.base.operators.islessReal
  simp only [Bool.or_self, Bool.false_eq_true, ite_false]
  exact JuliaLean.Proofs.base.int.slt_int_eq (t := .i64) rfl b a

theorem foldl_findmin_spec (xs : List Index) :
    ∀ (k : Nat) (best : Index × Index) (xBest : Nat),
      xBest < k → k + xs.length < 2 ^ 63 →
      best.2 = int ((xBest + 1 : Nat) : Int) →
      ∀ (full : List Index),
        full.drop k = xs →
        full[xBest]? = some best.1 →
        (∀ (y : Nat) (v : Index), y < k → full[y]? = some v →
          best.1.val < v.val ∨ (best.1.val = v.val ∧ xBest ≤ y)) →
        let res := (((List.range xs.length).map (· + k)).zip xs).foldl
          (fun acc p => JuliaLean.base.reduce.rf_findmin isgtIndex acc (p.2, int ((p.1 + 1 : Nat) : Int)))
          best
        ∃ (x : Nat) (m : Index),
          x < full.length ∧
          full[x]? = some m ∧
          res = (m, int ((x + 1 : Nat) : Int)) ∧
          (∀ (y : Nat) (v : Index), full[y]? = some v →
            m.val < v.val ∨ (m.val = v.val ∧ x ≤ y)) := by
  induction xs with
  | nil =>
    intro k best xBest hxk _ hbestKey full hdrop hget hmin
    have hlen : full.length ≤ k := by
      have h := congrArg List.length hdrop
      simp at h; omega
    have hxLt : xBest < full.length := (List.getElem?_eq_some_iff.mp hget).1
    refine ⟨xBest, best.1, hxLt, hget, ?_, ?_⟩
    · simp only [List.length_nil, List.range_zero, List.map_nil, List.zip_nil_left, List.foldl_nil]
      cases best
      dsimp only at hbestKey
      rw [hbestKey]
    · intro y v hy
      have hylt : y < full.length := (List.getElem?_eq_some_iff.mp hy).1
      exact hmin y v (by omega) hy
  | cons a rest ih =>
    intro k best xBest hxk hklen hbestKey full hdrop hget hmin
    have hfullK : full[k]? = some a := by
      have h0 := congrArg (fun l => l[0]?) hdrop
      simpa [List.getElem?_drop] using h0
    have hdrop' : full.drop (k + 1) = rest := by
      have h := congrArg List.tail hdrop
      simpa [List.tail_drop] using h
    have hzip : ((List.range (a :: rest).length).map (· + k)).zip (a :: rest) =
        (k, a) :: ((List.range rest.length).map (· + (k + 1))).zip rest := by
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
        Nat.zero_add, List.zip_cons_cons]
      have hmapEq : (List.range rest.length).map ((· + k) ∘ Nat.succ) =
          (List.range rest.length).map (· + (k + 1)) := by
        apply List.map_congr_left
        intro d _
        dsimp only [Function.comp_def]; omega
      rw [hmapEq]
    have hstep : JuliaLean.base.reduce.rf_findmin isgtIndex best (a, int ((k + 1 : Nat) : Int)) =
        if a.val < best.1.val then (a, int ((k + 1 : Nat) : Int)) else best := by
      simp only [JuliaLean.base.reduce.rf_findmin, isgtIndex_eq, decide_eq_true_eq]
    rw [hzip, List.foldl_cons]
    dsimp only
    rw [hstep]
    by_cases hlt : a.val < best.1.val
    · simp only [hlt, ite_true]
      exact ih (k + 1) (a, int ((k + 1 : Nat) : Int)) k (by omega) (by simp at hklen; omega) rfl
        full hdrop' hfullK (fun y v hyk hyv => by
          dsimp only
          by_cases hyEq : y = k
          · rw [hyEq] at hyv ⊢
            have hva : v = a := Option.some.inj (hyv.symm.trans hfullK)
            rw [hva]; exact Or.inr ⟨rfl, Nat.le_refl _⟩
          · have hprev := hmin y v (by omega) hyv
            rcases hprev with h1 | ⟨h1, _⟩ <;> exact Or.inl (by omega))
    · simp only [hlt, ite_false]
      exact ih (k + 1) best xBest (by omega) (by simp at hklen; omega) hbestKey
        full hdrop' hget (fun y v hyk hyv => by
          by_cases hyEq : y = k
          · rw [hyEq] at hyv ⊢
            have hva : v = a := Option.some.inj (hyv.symm.trans hfullK)
            rw [hva]
            by_cases heq : best.1.val = a.val
            · exact Or.inr ⟨heq, by omega⟩
            · exact Or.inl (by omega)
          · exact hmin y v (by omega) hyv)

private theorem xfadjoint_gen_values {α β : Type} (f : α → β) (xs : List α)
    (op : JuliaLean.base.reduce.Reducer (Index × Index) β) :
    JuliaLean.base.reduce._xfadjoint op (.generator f (.values xs)) =
      ⟨α, JuliaLean.base.reduce.mappingRFReducer (JuliaLean.base.reduce.mappingRF_constructor f op),
        .values xs⟩ := rfl

theorem argmin_reduce_spec (xs : List Index) (hne : xs ≠ []) (hlt : xs.length < 2 ^ 63) :
    ∃ (x : Nat) (m : Index),
      x < xs.length ∧ xs[x]? = some m ∧
      (∀ (y : Nat) (v : Index), xs[y]? = some v →
        m.val < v.val ∨ (m.val = v.val ∧ x ≤ y)) ∧
      JuliaLean.base.reduce.argmin
        (fun _ => JuliaLean.base.reduce.EltypeStatus.hasEltype)
        (fun _ => JuliaLean.base.reduce.JIterator.values
          (((List.range xs.length).zip xs).map (fun iv => (int (iv.1 + 1), iv.2))))
        id isgtIndex (.values xs) = .ok (int ((x + 1 : Nat) : Int)) := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons a rest =>
    have hfold := foldl_findmin_spec rest 1 (a, int ((1 : Nat) : Int)) 0 (by decide)
      (by simp at hlt; omega) rfl (a :: rest) (by simp) (by simp)
      (fun y v hy hyv => by
        have hy0 : y = 0 := by omega
        rw [hy0] at hyv ⊢
        simp at hyv; rw [← hyv]
        exact Or.inr ⟨rfl, Nat.le_refl _⟩)
    obtain ⟨x, m, hxlt, hget, hres, hmin⟩ := hfold
    refine ⟨x, m, hxlt, hget, hmin, ?_⟩
    let ps : List (Index × Index) :=
      ((List.range (a :: rest).length).zip (a :: rest)).map (fun iv => (int (iv.1 + 1), iv.2))
    have hpsCons : ps = (int ((1 : Nat) : Int), a) ::
        (((List.range rest.length).map (· + 1)).zip rest).map (fun iv => (int ((iv.1 + 1 : Nat) : Int), iv.2)) := by
      simp only [ps, List.length_cons, List.range_succ_eq_map, List.zip_cons_cons, List.map_cons]
      have hhead : (int ((0 : Nat) + 1), a) = (int ((1 : Nat) : Int), a) := rfl
      have hmap : (List.range rest.length).map Nat.succ = (List.range rest.length).map (· + 1) := rfl
      rw [hhead, hmap]
      apply congrArg ((int ((1 : Nat) : Int), a) :: ·)
      apply List.map_congr_left
      intro iv _
      exact congrArg (fun z => (z, iv.2)) (congrArg int (by omega))
    have hstepEq : ∀ (ls : List (Nat × Index)) (acc : Index × Index),
        (ls.map (fun iv => (int ((iv.1 + 1 : Nat) : Int), iv.2))).foldl
          (fun (st : JuliaLean.base.reduce.FoldInit (Index × Index)) (p : Index × Index) => match st with
            | JuliaLean.base.reduce.FoldInit.initial => JuliaLean.base.reduce.FoldInit.value (p.2, p.1)
            | JuliaLean.base.reduce.FoldInit.value best =>
                JuliaLean.base.reduce.FoldInit.value (JuliaLean.base.reduce.rf_findmin isgtIndex best (p.2, p.1)))
          (JuliaLean.base.reduce.FoldInit.value acc) =
        JuliaLean.base.reduce.FoldInit.value (ls.foldl
          (fun best p => JuliaLean.base.reduce.rf_findmin isgtIndex best (p.2, int ((p.1 + 1 : Nat) : Int)))
          acc) := by
      intro ls
      induction ls with
      | nil => intro acc; rfl
      | cons p ls ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons]
        exact ih _
    have hfoldl :
        JuliaLean.base.reduce._foldl_impl
          (JuliaLean.base.reduce._xfadjoint
            (JuliaLean.base.reduce.bottomRFReducer (JuliaLean.base.reduce.findminReducer isgtIndex))
            (JuliaLean.base.reduce.JIterator.generator (fun p : Index × Index => (id p.2, p.1))
              (JuliaLean.base.reduce.JIterator.values ps))).op
          .initial
          (JuliaLean.base.reduce._xfadjoint
            (JuliaLean.base.reduce.bottomRFReducer (JuliaLean.base.reduce.findminReducer isgtIndex))
            (JuliaLean.base.reduce.JIterator.generator (fun p : Index × Index => (id p.2, p.1))
              (JuliaLean.base.reduce.JIterator.values ps))).itr =
        JuliaLean.base.reduce.FoldInit.value (m, int ((x + 1 : Nat) : Int)) := by
      rw [xfadjoint_gen_values, hpsCons]
      unfold JuliaLean.base.reduce._foldl_impl JuliaLean.base.reduce.iteratorValues
      dsimp only
      have hstepFun :
          (JuliaLean.base.reduce.mappingRFReducer
            (JuliaLean.base.reduce.mappingRF_constructor (fun p : Index × Index => (id p.2, p.1))
              (JuliaLean.base.reduce.bottomRFReducer (JuliaLean.base.reduce.findminReducer isgtIndex)))).step =
          (fun (st : JuliaLean.base.reduce.FoldInit (Index × Index)) (q : Index × Index) => match st with
            | JuliaLean.base.reduce.FoldInit.initial => JuliaLean.base.reduce.FoldInit.value (q.2, q.1)
            | JuliaLean.base.reduce.FoldInit.value best =>
                JuliaLean.base.reduce.FoldInit.value (JuliaLean.base.reduce.rf_findmin isgtIndex best (q.2, q.1))) := by
        funext st q
        cases st <;> rfl
      rw [hstepFun]
      dsimp only
      rw [hstepEq, hres]
    dsimp only [ps] at hfoldl
    unfold JuliaLean.base.reduce.argmin JuliaLean.base.reduce.findmin
      JuliaLean.base.reduce._findmin_identity JuliaLean.base.reduce.findmin_f
      JuliaLean.base.reduce._findmin JuliaLean.base.reduce.mapfoldl
      JuliaLean.base.reduce.mapfoldl_impl JuliaLean.base.reduce.foldl_impl
    dsimp only
    rw [hfoldl]
    rfl

/-! ## String `thisind` / `nextind` progress helpers -/

private def parentByte (s : Raw) (k : Int) : UInt8 := s.bytes.getD (k - 1).toNat 0

private theorem stringNcodeunits_val (s : Raw) :
    (JuliaLean.base.strings.string.stringNcodeunits s).val = s.bytes.length := by
  have h := s.small
  change wrapInt .i64 (s.bytes.length : Int) = _
  exact wrapInt_of_inRange .i64 _ (by
    simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)

private theorem stringCodeunitAt_unchecked (s : Raw) (k : Index) :
    JuliaLean.base.strings.string.stringCodeunitAt false s k = .ok (parentByte s k.val) := by
  simp [JuliaLean.base.strings.string.stringCodeunitAt, JuliaLean.base.strings.string.codeunitInt,
    JuliaLean.base.strings.string.pointerAt, JuliaLean.base.strings.string.pointerString,
    JuliaLean.base.strings.string.stringUnsafeConvert,
    JuliaLean.base.strings.string.stringPreserveByte,
    JuliaLean.base.strings.string.stringUnsafeLoad, parentByte, pure, Except.pure]

private def thisindPure (rd : Int → UInt8) (i : Int) : Int :=
  if !((rd i &&& 0xc0 == 0x80) && decide (i - 1 > 0)) then i
  else if JuliaLean.base.strings.string.stringBetweenByte (rd (i - 1)) 0b11000000 0b11110111 then i - 1
  else if !((rd (i - 1) &&& 0xc0 == 0x80) && decide (i - 2 > 0)) then i
  else if JuliaLean.base.strings.string.stringBetweenByte (rd (i - 2)) 0b11100000 0b11110111 then i - 2
  else if !((rd (i - 2) &&& 0xc0 == 0x80) && decide (i - 3 > 0)) then i
  else if JuliaLean.base.strings.string.stringBetweenByte (rd (i - 3)) 0b11110000 0b11110111 then i - 3
  else i

private theorem thisindPure_cases (rd : Int → UInt8) (i : Int) :
    thisindPure rd i = i ∨
    (thisindPure rd i = i - 1 ∧ 1 ≤ i - 1 ∧ (rd i &&& 0xc0 == 0x80) = true ∧
      JuliaLean.base.strings.string.stringBetweenByte (rd (i - 1)) 0b11000000 0b11110111 = true) ∨
    (thisindPure rd i = i - 2 ∧ 1 ≤ i - 2 ∧ (rd i &&& 0xc0 == 0x80) = true ∧
      (rd (i - 1) &&& 0xc0 == 0x80) = true ∧
      JuliaLean.base.strings.string.stringBetweenByte (rd (i - 2)) 0b11100000 0b11110111 = true) ∨
    (thisindPure rd i = i - 3 ∧ 1 ≤ i - 3 ∧ (rd i &&& 0xc0 == 0x80) = true ∧
      (rd (i - 1) &&& 0xc0 == 0x80) = true ∧
      (rd (i - 2) &&& 0xc0 == 0x80) = true ∧
      JuliaLean.base.strings.string.stringBetweenByte (rd (i - 3)) 0b11110000 0b11110111 = true) := by
  generalize hres : thisindPure rd i = res
  unfold thisindPure at hres
  by_cases c1 : (rd i &&& 0xc0 == 0x80) = true ∧ i - 1 > 0
  · have hb1 : (!((rd i &&& 0xc0 == 0x80) && decide (i - 1 > 0))) = false := by
      rw [c1.1, decide_eq_true c1.2]; rfl
    simp only [hb1, Bool.false_eq_true, ite_false] at hres
    by_cases l1 : JuliaLean.base.strings.string.stringBetweenByte (rd (i - 1)) 0b11000000 0b11110111 = true
    · simp only [l1, ite_true] at hres
      exact Or.inr (Or.inl ⟨hres.symm, by omega, c1.1, l1⟩)
    · simp only [l1, ite_false] at hres
      by_cases c2 : (rd (i - 1) &&& 0xc0 == 0x80) = true ∧ i - 2 > 0
      · have hb2 : (!((rd (i - 1) &&& 0xc0 == 0x80) && decide (i - 2 > 0))) = false := by
          rw [c2.1, decide_eq_true c2.2]; rfl
        simp only [hb2, Bool.false_eq_true, ite_false] at hres
        by_cases l2 : JuliaLean.base.strings.string.stringBetweenByte (rd (i - 2)) 0b11100000 0b11110111 = true
        · simp only [l2, ite_true] at hres
          exact Or.inr (Or.inr (Or.inl ⟨hres.symm, by omega, c1.1, c2.1, l2⟩))
        · simp only [l2, ite_false] at hres
          by_cases c3 : (rd (i - 2) &&& 0xc0 == 0x80) = true ∧ i - 3 > 0
          · have hb3 : (!((rd (i - 2) &&& 0xc0 == 0x80) && decide (i - 3 > 0))) = false := by
              rw [c3.1, decide_eq_true c3.2]; rfl
            simp only [hb3, Bool.false_eq_true, ite_false] at hres
            by_cases l3 : JuliaLean.base.strings.string.stringBetweenByte (rd (i - 3)) 0b11110000 0b11110111 = true
            · simp only [l3, ite_true] at hres
              exact Or.inr (Or.inr (Or.inr ⟨hres.symm, by omega, c1.1, c2.1, c3.1, l3⟩))
            · simp only [l3, ite_false] at hres
              exact Or.inl hres.symm
          · have hb3 : (!((rd (i - 2) &&& 0xc0 == 0x80) && decide (i - 3 > 0))) = true := by
              cases hh : (rd (i - 2) &&& 0xc0 == 0x80)
              · rfl
              · have hd : ¬ (i - 3 > 0) := fun h => c3 ⟨hh, h⟩
                rw [decide_eq_false hd]; rfl
            simp only [hb3, ite_true] at hres
            exact Or.inl hres.symm
      · have hb2 : (!((rd (i - 1) &&& 0xc0 == 0x80) && decide (i - 2 > 0))) = true := by
          cases hh : (rd (i - 1) &&& 0xc0 == 0x80)
          · rfl
          · have hd : ¬ (i - 2 > 0) := fun h => c2 ⟨hh, h⟩
            rw [decide_eq_false hd]; rfl
        simp only [hb2, ite_true] at hres
        exact Or.inl hres.symm
  · have hb1 : (!((rd i &&& 0xc0 == 0x80) && decide (i - 1 > 0))) = true := by
      cases hh : (rd i &&& 0xc0 == 0x80)
      · rfl
      · have hd : ¬ (i - 1 > 0) := fun h => c1 ⟨hh, h⟩
        rw [decide_eq_false hd]; rfl
    simp only [hb1, ite_true] at hres
    exact Or.inl hres.symm

private theorem u8_lead_bounds_c0 (b : UInt8)
    (h : JuliaLean.base.strings.string.stringBetweenByte b 0b11000000 0b11110111 = true) :
    ¬ (b < 0x80) ∧ ¬ (0xf8 ≤ b) ∧ b ≥ 0xc0 ∧
    JuliaLean.base.strings.string.stringBetweenByte b 0x80 0xf7 = true ∧ ¬ (b < 0xc0) := by
  simp only [JuliaLean.base.strings.string.stringBetweenByte,
    JuliaLean.base.strings.string.between, Bool.and_eq_true, decide_eq_true_eq,
    UInt8.le_iff_toNat_le] at h ⊢
  change (0xc0 : UInt8).toNat ≤ b.toNat ∧ b.toNat ≤ (0xf7 : UInt8).toNat at h
  have hc0 : (0xc0 : UInt8).toNat = 192 := by decide
  have hf7 : (0xf7 : UInt8).toNat = 247 := by decide
  have h80 : (0x80 : UInt8).toNat = 128 := by decide
  have hf8 : (0xf8 : UInt8).toNat = 248 := by decide
  rw [hc0, hf7] at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [UInt8.lt_iff_toNat_lt, h80]; omega
  · rw [hf8]; omega
  · change (0xc0 : UInt8) ≤ b; rw [UInt8.le_iff_toNat_le, hc0]; omega
  · rw [h80, hf7]; omega
  · rw [UInt8.lt_iff_toNat_lt, hc0]; omega

private theorem u8_lead_bounds_e0 (b : UInt8)
    (h : JuliaLean.base.strings.string.stringBetweenByte b 0b11100000 0b11110111 = true) :
    ¬ (b < 0x80) ∧ ¬ (0xf8 ≤ b) ∧ b ≥ 0xc0 ∧
    JuliaLean.base.strings.string.stringBetweenByte b 0x80 0xf7 = true ∧
    ¬ (b < 0xc0) ∧ ¬ (b < 0xe0) := by
  simp only [JuliaLean.base.strings.string.stringBetweenByte,
    JuliaLean.base.strings.string.between, Bool.and_eq_true, decide_eq_true_eq,
    UInt8.le_iff_toNat_le] at h ⊢
  have he0 : (0xe0 : UInt8).toNat = 224 := by decide
  have hc0 : (0xc0 : UInt8).toNat = 192 := by decide
  have hf7 : (0xf7 : UInt8).toNat = 247 := by decide
  have h80 : (0x80 : UInt8).toNat = 128 := by decide
  have hf8 : (0xf8 : UInt8).toNat = 248 := by decide
  change (0xe0 : UInt8).toNat ≤ b.toNat ∧ b.toNat ≤ (0xf7 : UInt8).toNat at h
  rw [he0, hf7] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [UInt8.lt_iff_toNat_lt, h80]; omega
  · rw [hf8]; omega
  · change (0xc0 : UInt8) ≤ b; rw [UInt8.le_iff_toNat_le, hc0]; omega
  · rw [h80, hf7]; omega
  · rw [UInt8.lt_iff_toNat_lt, hc0]; omega
  · rw [UInt8.lt_iff_toNat_lt, he0]; omega

private theorem u8_lead_bounds_f0 (b : UInt8)
    (h : JuliaLean.base.strings.string.stringBetweenByte b 0b11110000 0b11110111 = true) :
    ¬ (b < 0x80) ∧ ¬ (0xf8 ≤ b) ∧ b ≥ 0xc0 ∧
    JuliaLean.base.strings.string.stringBetweenByte b 0x80 0xf7 = true ∧
    ¬ (b < 0xc0) ∧ ¬ (b < 0xe0) ∧ ¬ (b < 0xf0) := by
  simp only [JuliaLean.base.strings.string.stringBetweenByte,
    JuliaLean.base.strings.string.between, Bool.and_eq_true, decide_eq_true_eq,
    UInt8.le_iff_toNat_le] at h ⊢
  have hf0 : (0xf0 : UInt8).toNat = 240 := by decide
  have he0 : (0xe0 : UInt8).toNat = 224 := by decide
  have hc0 : (0xc0 : UInt8).toNat = 192 := by decide
  have hf7 : (0xf7 : UInt8).toNat = 247 := by decide
  have h80 : (0x80 : UInt8).toNat = 128 := by decide
  have hf8 : (0xf8 : UInt8).toNat = 248 := by decide
  change (0xf0 : UInt8).toNat ≤ b.toNat ∧ b.toNat ≤ (0xf7 : UInt8).toNat at h
  rw [hf0, hf7] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [UInt8.lt_iff_toNat_lt, h80]; omega
  · rw [hf8]; omega
  · change (0xc0 : UInt8) ≤ b; rw [UInt8.le_iff_toNat_le, hc0]; omega
  · rw [h80, hf7]; omega
  · rw [UInt8.lt_iff_toNat_lt, hc0]; omega
  · rw [UInt8.lt_iff_toNat_lt, he0]; omega
  · rw [UInt8.lt_iff_toNat_lt, hf0]; omega

private theorem ixSubVal (i : Index) (m : Int) (h0 : 0 ≤ m) (hm : m ≤ 3) (hi : 1 ≤ i.val) :
    (i - JuliaLean.Strings.ix m).val = i.val - m := by
  have hb := i.property
  change wrapInt .i64 (i.val - wrapInt .i64 m) = i.val - m
  have hmv : wrapInt .i64 m = m :=
    wrapInt_of_inRange .i64 m (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)
  rw [hmv]
  exact wrapInt_of_inRange .i64 _ (by
    simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hb ⊢; omega)

private theorem thisindStr_pure {S : Type} (ncu : S → Index)
    (cu : Bool → S → Index → JuliaLean.base.strings.string.StringResult UInt8) (s : S)
    (rd : Int → UInt8) (i : Index)
    (hcu : ∀ k : Index, 1 ≤ k.val → k.val ≤ (ncu s).val → cu false s k = .ok (rd k.val))
    (hi1 : 1 ≤ i.val) (hin : i.val ≤ (ncu s).val) (hmax : (ncu s).val < 2 ^ 62) :
    ∃ r, JuliaLean.base.strings.string.thisindStr ncu
      JuliaLean.base.strings.string.stringBetweenIndex
      JuliaLean.base.strings.string.stringBetweenByte cu s i = .ok r ∧
      r.val = thisindPure rd i.val := by
  have v1 := ixSubVal i 1 (by decide) (by decide) hi1
  have v2 := ixSubVal i 2 (by decide) (by decide) hi1
  have v3 := ixSubVal i 3 (by decide) (by decide) hi1
  have hn1 : (ncu s + JuliaLean.Strings.ix 1).val = (ncu s).val + 1 := by
    have hb := (ncu s).property
    change wrapInt .i64 ((ncu s).val + wrapInt .i64 1) = _
    have h1 : wrapInt .i64 1 = 1 := by decide
    rw [h1]
    exact wrapInt_of_inRange .i64 _ (by
      simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hb ⊢; omega)
  have hb0 := hcu i hi1 hin
  have hbtw : JuliaLean.base.strings.string.stringBetweenIndex i (JuliaLean.Strings.ix 1) (ncu s) = true := by
    simp [JuliaLean.base.strings.string.stringBetweenIndex, JuliaLean.base.strings.string.between, hin]
    change 1 ≤ i.val
    exact hi1
  have hr1 : 2 ≤ i.val → cu false s (i - JuliaLean.Strings.ix 1) = .ok (rd (i.val - 1)) := by
    intro h; rw [hcu _ (by omega) (by omega), v1]
  have hr2 : 3 ≤ i.val → cu false s (i - JuliaLean.Strings.ix 2) = .ok (rd (i.val - 2)) := by
    intro h; rw [hcu _ (by omega) (by omega), v2]
  have hr3 : 4 ≤ i.val → cu false s (i - JuliaLean.Strings.ix 3) = .ok (rd (i.val - 3)) := by
    intro h; rw [hcu _ (by omega) (by omega), v3]
  have hne0 : (i.val == 0) = false := by simp; omega
  have hneEnd : (i.val == (ncu s + JuliaLean.Strings.ix 1).val) = false := by
    rw [hn1]; simp; omega
  unfold JuliaLean.base.strings.string.thisindStr thisindPure
  simp only [hne0, hneEnd, hbtw, hb0, v1, v2, v3, Bool.false_eq_true, ite_false, Bool.not_true,
    bind, Except.bind, pure, Except.pure]
  by_cases c4 : 4 ≤ i.val
  · simp only [hr1 (by omega), hr2 (by omega), hr3 (by omega)]
    split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
      simp_all
  · by_cases c3 : i.val = 3
    · simp only [hr1 (by omega), hr2 (by omega)]
      split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
        simp_all
    · by_cases c2 : i.val = 2
      · simp only [hr1 (by omega)]
        split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
          simp_all
      · have c1 : i.val = 1 := by omega
        split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
          simp_all

theorem stringNextind_any (s : Raw) (j : Index) (h1 : 1 ≤ j.val)
    (hj : j.val ≤ (s.bytes.length : Int)) :
    ∃ next, JuliaLean.base.strings.string.stringNextind s j = .ok next ∧ j.val + 1 ≤ next.val ∧
      next.val ≤ (s.bytes.length : Int) + 1 := by
  have hsmall := s.small
  have hn := stringNcodeunits_val s
  have hne0 : (j.val == 0) = false := by simp; omega
  have hbtw : JuliaLean.base.strings.string.stringBetweenIndex j (JuliaLean.Strings.ix 1)
      (JuliaLean.base.strings.string.stringNcodeunits s) = true := by
    simp [JuliaLean.base.strings.string.stringBetweenIndex, JuliaLean.base.strings.string.between, hn, hj]
    change 1 ≤ j.val
    exact h1
  have haddVal : ∀ (x : Index), 1 ≤ x.val → x.val ≤ (s.bytes.length : Int) + 4 →
      (x + JuliaLean.Strings.ix 1).val = x.val + 1 := by
    intro x hx1 hx2
    have h1v : (JuliaLean.Strings.ix 1).val = 1 := by decide
    change wrapInt .i64 (x.val + (JuliaLean.Strings.ix 1).val) = x.val + 1
    rw [h1v]
    exact wrapInt_of_inRange .i64 _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)
  have hscan : ∀ (base : Index) (lead : UInt8),
      1 ≤ base.val → base.val ≤ j.val →
      (base.val = j.val ∨
        (base.val = j.val - 1 ∧ (parentByte s j.val &&& 0xc0 == 0x80) = true) ∨
        (base.val = j.val - 2 ∧ (parentByte s j.val &&& 0xc0 == 0x80) = true ∧
          (parentByte s (j.val - 1) &&& 0xc0 == 0x80) = true ∧ ¬ (lead < 0xe0)) ∨
        (base.val = j.val - 3 ∧ (parentByte s j.val &&& 0xc0 == 0x80) = true ∧
          (parentByte s (j.val - 1) &&& 0xc0 == 0x80) = true ∧
          (parentByte s (j.val - 2) &&& 0xc0 == 0x80) = true ∧
          ¬ (lead < 0xe0) ∧ ¬ (lead < 0xf0))) →
      ∃ next,
        (do
          let mut i := base + JuliaLean.Strings.ix 1
          if i.val > (JuliaLean.base.strings.string.stringNcodeunits s).val then return i
          let mut b ← JuliaLean.base.strings.string.stringCodeunitAt false s i
          if (b &&& 0xc0) != 0x80 then return i
          i := i + JuliaLean.Strings.ix 1
          if i.val > (JuliaLean.base.strings.string.stringNcodeunits s).val || lead < 0xe0 then return i
          b ← JuliaLean.base.strings.string.stringCodeunitAt false s i
          if (b &&& 0xc0) != 0x80 then return i
          i := i + JuliaLean.Strings.ix 1
          if i.val > (JuliaLean.base.strings.string.stringNcodeunits s).val || lead < 0xf0 then return i
          b ← JuliaLean.base.strings.string.stringCodeunitAt false s i
          return if (b &&& 0xc0) != 0x80 then i else i + JuliaLean.Strings.ix 1
            : JuliaLean.base.strings.string.StringResult Index) = .ok next ∧
        j.val + 1 ≤ next.val ∧ next.val ≤ (s.bytes.length : Int) + 1 := by
    intro base lead hb1 hbj hrel
    have v1 := haddVal base hb1 (by omega)
    have v2 := haddVal (base + JuliaLean.Strings.ix 1) (by rw [v1]; omega) (by rw [v1]; omega)
    rw [v1] at v2
    have v3 := haddVal (base + JuliaLean.Strings.ix 1 + JuliaLean.Strings.ix 1) (by rw [v2]; omega) (by rw [v2]; omega)
    rw [v2] at v3
    have v4 := haddVal (base + JuliaLean.Strings.ix 1 + JuliaLean.Strings.ix 1 + JuliaLean.Strings.ix 1)
      (by rw [v3]; omega) (by rw [v3]; omega)
    rw [v3] at v4
    simp only [stringCodeunitAt_unchecked, hn, v1, v2, v3, v4, bind, Except.bind, pure, Except.pure]
    by_cases h1gt : base.val + 1 > (s.bytes.length : Int)
    · have hcase1 : base.val = j.val := by
        rcases hrel with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      simp only [h1gt, ite_true]
      exact ⟨_, rfl, by rw [v1]; omega, by rw [v1]; omega⟩
    · simp only [h1gt, ite_false]
      by_cases hb1ne : ((parentByte s (base.val + 1) &&& 0xc0) != 0x80) = true
      · have hcase1 : base.val = j.val := by
          rcases hrel with h | ⟨h, hc0⟩ | ⟨h, _, hc1, _⟩ | ⟨h, _, _, hc2, _, _⟩
          · exact h
          · rw [show base.val + 1 = j.val by omega] at hb1ne; simp [bne, hc0] at hb1ne
          · rw [show base.val + 1 = j.val - 1 by omega] at hb1ne; simp [bne, hc1] at hb1ne
          · rw [show base.val + 1 = j.val - 2 by omega] at hb1ne; simp [bne, hc2] at hb1ne
        simp only [hb1ne, ite_true]
        exact ⟨_, rfl, by rw [v1]; omega, by rw [v1]; omega⟩
      · simp only [hb1ne, ite_false]
        by_cases h2exit : (decide (base.val + 1 + 1 > (s.bytes.length : Int)) || decide (lead < 0xe0)) = true
        · have hge2 : j.val + 1 ≤ base.val + 1 + 1 := by
            rcases hrel with h | ⟨h, _⟩ | ⟨h, _, _, hle⟩ | ⟨h, _, _, _, hle, _⟩
            · omega
            · omega
            · simp only [Bool.or_eq_true, decide_eq_true_eq] at h2exit
              rcases h2exit with h2gt | hlt; omega; exact absurd hlt hle
            · simp only [Bool.or_eq_true, decide_eq_true_eq] at h2exit
              rcases h2exit with h2gt | hlt; omega; exact absurd hlt hle
          simp only [h2exit, ite_true]
          exact ⟨_, rfl, by rw [v2]; omega, by rw [v2]; omega⟩
        · simp only [h2exit, ite_false]
          have h2le : base.val + 1 + 1 ≤ (s.bytes.length : Int) :=
            Classical.byContradiction fun hc =>
              h2exit (by simp only [Bool.or_eq_true, decide_eq_true_eq]; left; omega)
          by_cases hb2ne : ((parentByte s (base.val + 1 + 1) &&& 0xc0) != 0x80) = true
          · have hge2 : j.val + 1 ≤ base.val + 1 + 1 := by
              rcases hrel with h | ⟨h, _⟩ | ⟨h, hc0, _, _⟩ | ⟨h, _, hc1, _, _, _⟩
              · omega
              · omega
              · rw [show base.val + 1 + 1 = j.val by omega] at hb2ne; simp [bne, hc0] at hb2ne
              · rw [show base.val + 1 + 1 = j.val - 1 by omega] at hb2ne; simp [bne, hc1] at hb2ne
            simp only [hb2ne, ite_true]
            exact ⟨_, rfl, by rw [v2]; omega, by rw [v2]; omega⟩
          · simp only [hb2ne, ite_false]
            by_cases h3exit : (decide (base.val + 1 + 1 + 1 > (s.bytes.length : Int)) || decide (lead < 0xf0)) = true
            · have hge3 : j.val + 1 ≤ base.val + 1 + 1 + 1 := by
                rcases hrel with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _, _, _, hlf⟩
                · omega
                · omega
                · omega
                · simp only [Bool.or_eq_true, decide_eq_true_eq] at h3exit
                  rcases h3exit with h3gt | hlt; omega; exact absurd hlt hlf
              simp only [h3exit, ite_true]
              exact ⟨_, rfl, by rw [v3]; omega, by rw [v3]; omega⟩
            · simp only [h3exit, ite_false]
              have h3le : base.val + 1 + 1 + 1 ≤ (s.bytes.length : Int) :=
                Classical.byContradiction fun hc =>
                  h3exit (by simp only [Bool.or_eq_true, decide_eq_true_eq]; left; omega)
              by_cases hb3ne : ((parentByte s (base.val + 1 + 1 + 1) &&& 0xc0) != 0x80) = true
              · have hge3 : j.val + 1 ≤ base.val + 1 + 1 + 1 := by
                  rcases hrel with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, hc0, _, _, _, _⟩
                  · omega
                  · omega
                  · omega
                  · rw [show base.val + 1 + 1 + 1 = j.val by omega] at hb3ne; simp [bne, hc0] at hb3ne
                simp only [hb3ne, ite_true]
                exact ⟨_, rfl, by rw [v3]; omega, by rw [v3]; omega⟩
              · simp only [hb3ne, Bool.false_eq_true, ite_false]
                have hge4 : j.val + 1 ≤ base.val + 1 + 1 + 1 + 1 := by
                  rcases hrel with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
                exact ⟨_, rfl, by rw [v4]; omega, by rw [v4]; omega⟩
  unfold JuliaLean.base.strings.string.stringNextind JuliaLean.base.strings.string.nextindString
    JuliaLean.base.strings.string.nextindStr
  simp only [hne0, hbtw, stringCodeunitAt_unchecked, Bool.false_eq_true, ite_false, Bool.not_true,
    bind, Except.bind, pure, Except.pure]
  by_cases hbt : JuliaLean.base.strings.string.stringBetweenByte (parentByte s j.val) 0x80 0xf7 = true
  · simp only [hbt, Bool.not_true, Bool.false_eq_true, ite_false]
    by_cases hltc0 : parentByte s j.val < 0xc0
    · simp only [hltc0, ite_true]
      obtain ⟨r, hr, hrv⟩ := thisindStr_pure JuliaLean.base.strings.string.stringNcodeunits
        JuliaLean.base.strings.string.stringCodeunitAt s (parentByte s) j
        (fun k _ _ => stringCodeunitAt_unchecked s k) h1 (by rw [hn]; exact hj) (by rw [hn]; omega)
      have hthis : JuliaLean.base.strings.string.thisindString
          JuliaLean.base.strings.string.stringNcodeunits
          JuliaLean.base.strings.string.stringBetweenIndex
          JuliaLean.base.strings.string.stringBetweenByte
          JuliaLean.base.strings.string.stringCodeunitAt s j = .ok r := hr
      simp only [hthis, bind, Except.bind]
      by_cases hge : r.val ≥ j.val
      · simp only [hge, ite_true]
        refine ⟨j + JuliaLean.Strings.ix 1, rfl, ?_, ?_⟩
        · rw [haddVal j h1 (by omega)]; omega
        · rw [haddVal j h1 (by omega)]; omega
      · simp only [hge, ite_false, stringCodeunitAt_unchecked]
        rcases thisindPure_cases (parentByte s) j.val with heq | ⟨hr1, hrpos, hc0, hl1⟩ |
            ⟨hr2, hrpos, hc0, hc1, hl2⟩ | ⟨hr3, hrpos, hc0, hc1, hc2, hl3⟩
        · rw [heq] at hrv; omega
        · rw [hr1] at hrv
          rw [← hrv] at hrpos hl1
          obtain ⟨hnotLt, hnotGe, hgec0, _, _⟩ := u8_lead_bounds_c0 (parentByte s r.val) hl1
          simp only [hnotLt, hnotGe, decide_false, Bool.or_self, Bool.false_eq_true, ite_false,
            hgec0, decide_true, Bool.not_true]
          simpa only [stringCodeunitAt_unchecked, bind, Except.bind, pure, Except.pure] using
            hscan r (parentByte s r.val) hrpos (by omega) (Or.inr (Or.inl ⟨hrv, hc0⟩))
        · rw [hr2] at hrv
          rw [← hrv] at hrpos hl2
          obtain ⟨hnotLt, hnotGe, hgec0, _, _, hnotE0⟩ := u8_lead_bounds_e0 (parentByte s r.val) hl2
          simp only [hnotLt, hnotGe, decide_false, Bool.or_self, Bool.false_eq_true, ite_false,
            hgec0, decide_true, Bool.not_true]
          simpa only [stringCodeunitAt_unchecked, bind, Except.bind, pure, Except.pure] using
            hscan r (parentByte s r.val) hrpos (by omega)
              (Or.inr (Or.inr (Or.inl ⟨hrv, hc0, hc1, hnotE0⟩)))
        · rw [hr3] at hrv
          rw [← hrv] at hrpos hl3
          obtain ⟨hnotLt, hnotGe, hgec0, _, _, hnotE0, hnotF0⟩ := u8_lead_bounds_f0 (parentByte s r.val) hl3
          simp only [hnotLt, hnotGe, decide_false, Bool.or_self, Bool.false_eq_true, ite_false,
            hgec0, decide_true, Bool.not_true]
          simpa only [stringCodeunitAt_unchecked, bind, Except.bind, pure, Except.pure] using
            hscan r (parentByte s r.val) hrpos (by omega)
              (Or.inr (Or.inr (Or.inr ⟨hrv, hc0, hc1, hc2, hnotE0, hnotF0⟩)))
    · simp only [hltc0, ite_false]
      simpa only [stringCodeunitAt_unchecked, bind, Except.bind, pure, Except.pure] using
        hscan j (parentByte s j.val) h1 (Int.le_refl _) (Or.inl rfl)
  · simp only [hbt, Bool.not_false, ite_true]
    refine ⟨j + JuliaLean.Strings.ix 1, rfl, ?_, ?_⟩
    · rw [haddVal j h1 (by omega)]; omega
    · rw [haddVal j h1 (by omega)]; omega

theorem stringNextind_lastindex (s : Raw) :
    ∃ last, JuliaLean.base.strings.string.stringThisind s
      (JuliaLean.base.strings.string.stringNcodeunits s) = .ok last ∧
      JuliaLean.base.strings.string.stringNextind s last = .ok (int ((s.bytes.length : Int) + 1)) := by
  have hsmall := s.small
  have hn := stringNcodeunits_val s
  by_cases h0 : s.bytes.length = 0
  · refine ⟨JuliaLean.Strings.ix 0, ?_, ?_⟩
    · unfold JuliaLean.base.strings.string.stringThisind JuliaLean.base.strings.string.thisindString
        JuliaLean.base.strings.string.thisindStr
      simp [hn, h0]
    · unfold JuliaLean.base.strings.string.stringNextind JuliaLean.base.strings.string.nextindString
        JuliaLean.base.strings.string.nextindStr
      simp only [h0, Int.ofNat_zero, Int.zero_add]
      have hz : (JuliaLean.Strings.ix 0).val = 0 := by decide
      simp only [hz, beq_self_eq_true, ite_true, pure, Except.pure]
      rfl
  · have hpos : 1 ≤ (JuliaLean.base.strings.string.stringNcodeunits s).val := by rw [hn]; omega
    obtain ⟨last, hlast, hlv⟩ := thisindStr_pure JuliaLean.base.strings.string.stringNcodeunits
      JuliaLean.base.strings.string.stringCodeunitAt s (parentByte s)
      (JuliaLean.base.strings.string.stringNcodeunits s)
      (fun k _ _ => stringCodeunitAt_unchecked s k) hpos (Int.le_refl _) (by rw [hn]; omega)
    have hthis : JuliaLean.base.strings.string.stringThisind s
        (JuliaLean.base.strings.string.stringNcodeunits s) = .ok last := hlast
    refine ⟨last, hthis, ?_⟩
    have haddVal : ∀ (x : Index), 1 ≤ x.val → x.val ≤ (s.bytes.length : Int) + 4 →
        (x + JuliaLean.Strings.ix 1).val = x.val + 1 := by
      intro x hx1 hx2
      have h1v : (JuliaLean.Strings.ix 1).val = 1 := by decide
      change wrapInt .i64 (x.val + (JuliaLean.Strings.ix 1).val) = x.val + 1
      rw [h1v]
      exact wrapInt_of_inRange .i64 _ (by simp [IntTy.min, IntTy.max, IntTy.signed, IntTy.bits]; omega)
    have hne : ∀ (r : Index), r.val = (s.bytes.length : Int) + 1 →
        r = int ((s.bytes.length : Int) + 1) := by
      intro r hr
      apply Subtype.ext
      rw [hr, int_val_range _ (by omega) (by omega)]
    rw [hn] at hlv
    rcases thisindPure_cases (parentByte s) (s.bytes.length : Int) with hlEq |
        ⟨hlEq, hl1, hc0, hlead⟩ | ⟨hlEq, hl1, hc0, hc1, hlead⟩ | ⟨hlEq, hl1, hc0, hc1, hc2, hlead⟩
    · rw [hlEq] at hlv
      have hl1 : 1 ≤ last.val := by omega
      obtain ⟨next, hnext, hge, hle⟩ := stringNextind_any s last hl1 (by omega)
      rw [hnext]
      exact congrArg Except.ok (hne next (by omega))
    · rw [hlEq] at hlv
      rw [← hlv] at hl1 hlead
      obtain ⟨_, _, _, hbt, hnotc0⟩ := u8_lead_bounds_c0 (parentByte s last.val) hlead
      have hne0 : (last.val == 0) = false := by simp; omega
      have hbtw : JuliaLean.base.strings.string.stringBetweenIndex last (JuliaLean.Strings.ix 1)
          (JuliaLean.base.strings.string.stringNcodeunits s) = true := by
        simp [JuliaLean.base.strings.string.stringBetweenIndex, JuliaLean.base.strings.string.between, hn]
        change 1 ≤ last.val ∧ last.val ≤ _; omega
      have v1 := haddVal last hl1 (by omega)
      have v2 := haddVal (last + JuliaLean.Strings.ix 1) (by rw [v1]; omega) (by rw [v1]; omega)
      rw [v1] at v2
      have h1le : ¬ (last.val + 1 > (s.bytes.length : Int)) := by omega
      have h2gt : last.val + 1 + 1 > (s.bytes.length : Int) := by omega
      have hne1 : ((parentByte s (last.val + 1) &&& 0xc0) != 0x80) = false := by
        rw [show last.val + 1 = (s.bytes.length : Int) by omega]; simp [bne, hc0]
      unfold JuliaLean.base.strings.string.stringNextind JuliaLean.base.strings.string.nextindString
        JuliaLean.base.strings.string.nextindStr
      simp only [hne0, hbtw, stringCodeunitAt_unchecked, hbt, hnotc0, hn, v1, v2,
        Bool.false_eq_true, ite_false, Bool.not_true, bind, Except.bind, pure, Except.pure,
        h1le, hne1, h2gt, decide_true, Bool.true_or, ite_true]
      exact congrArg Except.ok (hne _ (by rw [v2]; omega))
    · rw [hlEq] at hlv
      rw [← hlv] at hl1 hlead
      obtain ⟨_, _, _, hbt, hnotc0, hnote0⟩ := u8_lead_bounds_e0 (parentByte s last.val) hlead
      have hne0 : (last.val == 0) = false := by simp; omega
      have hbtw : JuliaLean.base.strings.string.stringBetweenIndex last (JuliaLean.Strings.ix 1)
          (JuliaLean.base.strings.string.stringNcodeunits s) = true := by
        simp [JuliaLean.base.strings.string.stringBetweenIndex, JuliaLean.base.strings.string.between, hn]
        change 1 ≤ last.val ∧ last.val ≤ _; omega
      have v1 := haddVal last hl1 (by omega)
      have v2 := haddVal (last + JuliaLean.Strings.ix 1) (by rw [v1]; omega) (by rw [v1]; omega)
      rw [v1] at v2
      have v3 := haddVal (last + JuliaLean.Strings.ix 1 + JuliaLean.Strings.ix 1) (by rw [v2]; omega) (by rw [v2]; omega)
      rw [v2] at v3
      have h1le : ¬ (last.val + 1 > (s.bytes.length : Int)) := by omega
      have h2le : ¬ (last.val + 1 + 1 > (s.bytes.length : Int)) := by omega
      have h3gt : last.val + 1 + 1 + 1 > (s.bytes.length : Int) := by omega
      have hne1 : ((parentByte s (last.val + 1) &&& 0xc0) != 0x80) = false := by
        rw [show last.val + 1 = (s.bytes.length : Int) - 1 by omega]; simp [bne, hc1]
      have hne2 : ((parentByte s (last.val + 1 + 1) &&& 0xc0) != 0x80) = false := by
        rw [show last.val + 1 + 1 = (s.bytes.length : Int) by omega]; simp [bne, hc0]
      unfold JuliaLean.base.strings.string.stringNextind JuliaLean.base.strings.string.nextindString
        JuliaLean.base.strings.string.nextindStr
      simp only [hne0, hbtw, stringCodeunitAt_unchecked, hbt, hnotc0, hnote0, hn, v1, v2, v3,
        Bool.false_eq_true, ite_false, Bool.not_true, bind, Except.bind, pure, Except.pure,
        h1le, h2le, hne1, hne2, h3gt, decide_false, decide_true, Bool.or_self, Bool.true_or, ite_true]
      exact congrArg Except.ok (hne _ (by rw [v3]; omega))
    · rw [hlEq] at hlv
      rw [← hlv] at hl1 hlead
      obtain ⟨_, _, _, hbt, hnotc0, hnote0, hnotf0⟩ := u8_lead_bounds_f0 (parentByte s last.val) hlead
      have hne0 : (last.val == 0) = false := by simp; omega
      have hbtw : JuliaLean.base.strings.string.stringBetweenIndex last (JuliaLean.Strings.ix 1)
          (JuliaLean.base.strings.string.stringNcodeunits s) = true := by
        simp [JuliaLean.base.strings.string.stringBetweenIndex, JuliaLean.base.strings.string.between, hn]
        change 1 ≤ last.val ∧ last.val ≤ _; omega
      have v1 := haddVal last hl1 (by omega)
      have v2 := haddVal (last + JuliaLean.Strings.ix 1) (by rw [v1]; omega) (by rw [v1]; omega)
      rw [v1] at v2
      have v3 := haddVal (last + JuliaLean.Strings.ix 1 + JuliaLean.Strings.ix 1) (by rw [v2]; omega) (by rw [v2]; omega)
      rw [v2] at v3
      have v4 := haddVal (last + JuliaLean.Strings.ix 1 + JuliaLean.Strings.ix 1 + JuliaLean.Strings.ix 1)
        (by rw [v3]; omega) (by rw [v3]; omega)
      rw [v3] at v4
      have h1le : ¬ (last.val + 1 > (s.bytes.length : Int)) := by omega
      have h2le : ¬ (last.val + 1 + 1 > (s.bytes.length : Int)) := by omega
      have h3le : ¬ (last.val + 1 + 1 + 1 > (s.bytes.length : Int)) := by omega
      have hne1 : ((parentByte s (last.val + 1) &&& 0xc0) != 0x80) = false := by
        rw [show last.val + 1 = (s.bytes.length : Int) - 2 by omega]; simp [bne, hc2]
      have hne2 : ((parentByte s (last.val + 1 + 1) &&& 0xc0) != 0x80) = false := by
        rw [show last.val + 1 + 1 = (s.bytes.length : Int) - 1 by omega]; simp [bne, hc1]
      have hne3 : ((parentByte s (last.val + 1 + 1 + 1) &&& 0xc0) != 0x80) = false := by
        rw [show last.val + 1 + 1 + 1 = (s.bytes.length : Int) by omega]; simp [bne, hc0]
      unfold JuliaLean.base.strings.string.stringNextind JuliaLean.base.strings.string.nextindString
        JuliaLean.base.strings.string.nextindStr
      simp only [hne0, hbtw, stringCodeunitAt_unchecked, hbt, hnotc0, hnote0, hnotf0, hn, v1, v2, v3, v4,
        Bool.false_eq_true, ite_false, Bool.not_true, bind, Except.bind, pure, Except.pure,
        h1le, h2le, h3le, hne1, hne2, hne3, decide_false, Bool.or_self]
      exact congrArg Except.ok (hne _ (by rw [v4]; omega))

/-! ## `floor(Int, 1.2 * sizeof(s))` succeeds for every `s : Raw` (`sizeof(s) < 2^62`) -/

private theorem fl_zero_props :
    let z : JuliaLean.Promotion.Fl JuliaLean.Promotion.double := JuliaLean.Promotion.Fl.zero false
    z.signbit = false ∧ z.isfinite = true ∧ z.expField ≤ 1085 ∧
      0 ≤ z.toRat.1 ∧ 0 < z.toRat.2 ∧ z.toRat.1 = 0 ∧ z.isinteger = true := by
  have hrat : (JuliaLean.Promotion.Fl.zero false : JuliaLean.Promotion.Fl JuliaLean.Promotion.double).toRat =
      (0, 2 ^ 1074) := by
    unfold JuliaLean.Promotion.Fl.toRat
    have hfin : (JuliaLean.Promotion.Fl.zero false : JuliaLean.Promotion.Fl JuliaLean.Promotion.double).isfinite = true := by decide
    have hexp : (JuliaLean.Promotion.Fl.zero false : JuliaLean.Promotion.Fl JuliaLean.Promotion.double).expField = 0 := by decide
    have hfrac : (JuliaLean.Promotion.Fl.zero false : JuliaLean.Promotion.Fl JuliaLean.Promotion.double).frac = 0 := by decide
    have hsign : (JuliaLean.Promotion.Fl.zero false : JuliaLean.Promotion.Fl JuliaLean.Promotion.double).signbit = false := by decide
    have hsb : JuliaLean.Promotion.double.sb = 52 := rfl
    have hbias : JuliaLean.Promotion.double.bias = 1023 := rfl
    have hp0 : (1 - ((1023 : Nat) : Int) - ((52 : Nat) : Int)) = -1074 := by decide
    have hnotGe : ¬ ((-1074 : Int) ≥ 0) := by decide
    have htoNat : (-(-1074 : Int)).toNat = 1074 := by decide
    simp only [hfin, Bool.not_true, Bool.false_eq_true, ite_false, hexp, hfrac, hsign,
      hsb, hbias, beq_self_eq_true, ite_true, Nat.add_zero, hp0, hnotGe, htoNat]
    rfl
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · rw [hrat]; decide
  · rw [hrat]; exact Nat.two_pow_pos 1074
  · rw [hrat]
  · unfold JuliaLean.Promotion.Fl.isinteger
    rw [hrat]
    have hfin : (JuliaLean.Promotion.Fl.zero false : JuliaLean.Promotion.Fl JuliaLean.Promotion.double).isfinite = true := by decide
    simp only [hfin, Bool.true_and, Int.zero_emod, beq_self_eq_true]

private theorem floorLog2Rat_spec (a d : Nat) (ha : 0 < a) (hd : 0 < d) :
    let e := JuliaLean.Promotion.Fl.floorLog2Rat a d
    (e ≥ 0 → d * 2 ^ e.toNat ≤ a ∧ a < d * 2 ^ (e.toNat + 1)) ∧
    (e < 0 → d ≤ a * 2 ^ (-e).toNat ∧ a * 2 ^ (-e).toNat < 2 * d) := by
  have haLo : 2 ^ a.log2 ≤ a := Nat.log2_self_le (Nat.ne_of_gt ha)
  have haHi : a < 2 ^ (a.log2 + 1) := (Nat.log2_lt (Nat.ne_of_gt ha)).mp (Nat.lt_succ_self _)
  have hdLo : 2 ^ d.log2 ≤ d := Nat.log2_self_le (Nat.ne_of_gt hd)
  have hdHi : d < 2 ^ (d.log2 + 1) := (Nat.log2_lt (Nat.ne_of_gt hd)).mp (Nat.lt_succ_self _)
  unfold JuliaLean.Promotion.Fl.floorLog2Rat
  dsimp only
  let e0 : Int := (a.log2 : Int) - (d.log2 : Int)
  change (let below := if e0 ≥ 0 then a < d * 2 ^ e0.toNat else a * 2 ^ (-e0).toNat < d
    let e := if below then e0 - 1 else e0
    (e ≥ 0 → d * 2 ^ e.toNat ≤ a ∧ a < d * 2 ^ (e.toNat + 1)) ∧
    (e < 0 → d ≤ a * 2 ^ (-e).toNat ∧ a * 2 ^ (-e).toNat < 2 * d))
  dsimp only
  by_cases he0 : e0 ≥ 0
  · simp only [he0, ite_true]
    have hpow : 2 ^ d.log2 * 2 ^ e0.toNat = 2 ^ a.log2 := by
      rw [← Nat.pow_add]; congr 1; omega
    have haLt2 : a < d * 2 ^ (e0.toNat + 1) := by
      calc a < 2 ^ (a.log2 + 1) := haHi
        _ = 2 ^ a.log2 * 2 := by rw [Nat.pow_succ]
        _ = 2 ^ d.log2 * 2 ^ e0.toNat * 2 := by rw [hpow]
        _ = 2 ^ d.log2 * 2 ^ (e0.toNat + 1) := by rw [Nat.mul_assoc, ← Nat.pow_succ]
        _ ≤ d * 2 ^ (e0.toNat + 1) := Nat.mul_le_mul_right _ hdLo
    by_cases hbel : a < d * 2 ^ e0.toNat
    · simp only [hbel, ite_true]
      constructor
      · intro hge
        have hpos : 0 < e0.toNat := by omega
        have heq : (e0 - 1).toNat + 1 = e0.toNat := by omega
        have h2a : d * 2 ^ (e0 - 1).toNat ≤ a := by
          have hpow' : 2 ^ (d.log2 + 1) * 2 ^ (e0 - 1).toNat = 2 ^ a.log2 := by
            rw [← Nat.pow_add]; congr 1; omega
          calc d * 2 ^ (e0 - 1).toNat ≤ 2 ^ (d.log2 + 1) * 2 ^ (e0 - 1).toNat :=
                Nat.mul_le_mul_right _ (Nat.le_of_lt hdHi)
            _ = 2 ^ a.log2 := hpow'
            _ ≤ a := haLo
        exact ⟨h2a, by rw [heq]; exact hbel⟩
      · intro hlt
        have he0z : e0 = 0 := by omega
        have hne : (-(e0 - 1)).toNat = 1 := by omega
        rw [hne, Nat.pow_one]
        have hbel' : a < d := by simpa [he0z] using hbel
        have hge2 : d ≤ a * 2 := by
          have hlog : a.log2 = d.log2 := by omega
          calc d ≤ 2 ^ (d.log2 + 1) := Nat.le_of_lt hdHi
            _ = 2 ^ a.log2 * 2 := by rw [hlog, Nat.pow_succ]
            _ ≤ a * 2 := Nat.mul_le_mul_right _ haLo
        exact ⟨hge2, by omega⟩
    · simp only [hbel, ite_false]
      exact ⟨fun _ => ⟨Nat.le_of_not_lt hbel, haLt2⟩, fun h => by omega⟩
  · simp only [he0, ite_false]
    have hpow : 2 ^ a.log2 * 2 ^ (-e0).toNat = 2 ^ d.log2 := by
      rw [← Nat.pow_add]; congr 1; omega
    have hlt2d : a * 2 ^ (-e0).toNat < 2 * d := by
      calc a * 2 ^ (-e0).toNat < 2 ^ (a.log2 + 1) * 2 ^ (-e0).toNat :=
            Nat.mul_lt_mul_of_pos_right haHi (Nat.two_pow_pos _)
        _ = 2 * (2 ^ a.log2 * 2 ^ (-e0).toNat) := by
            rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
        _ = 2 * 2 ^ d.log2 := by rw [hpow]
        _ ≤ 2 * d := Nat.mul_le_mul_left 2 hdLo
    by_cases hbel : a * 2 ^ (-e0).toNat < d
    · simp only [hbel, ite_true]
      refine ⟨fun h => by omega, fun _ => ?_⟩
      have hne : (-(e0 - 1)).toNat = (-e0).toNat + 1 := by omega
      rw [hne, Nat.pow_succ, ← Nat.mul_assoc]
      have hgeD : d ≤ a * 2 ^ (-e0).toNat * 2 := by
        calc d ≤ 2 ^ (d.log2 + 1) := Nat.le_of_lt hdHi
          _ = 2 ^ d.log2 * 2 := by rw [Nat.pow_succ]
          _ = 2 ^ a.log2 * 2 ^ (-e0).toNat * 2 := by rw [hpow]
          _ ≤ a * 2 ^ (-e0).toNat * 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ haLo)
      exact ⟨hgeD, by omega⟩
    · simp only [hbel, ite_false]
      exact ⟨fun h => by omega, fun _ => ⟨Nat.le_of_not_lt hbel, hlt2d⟩⟩

private theorem packRounded_double_eq (q : Nat) (k : Int) (hq0 : q ≠ 0) :
    let carry := q ≥ 2 ^ 53
    let m := if carry then q / 2 else q
    let p := if carry then k + 1 else k
    let exponent : Int := p + ((1023 : Nat) : Int) + ((52 : Nat) : Int)
    (JuliaLean.Promotion.Fl.packRounded false q k : JuliaLean.Promotion.Fl JuliaLean.Promotion.double) =
      if exponent ≥ ((2047 : Nat) : Int) then JuliaLean.Promotion.Fl.inf false
      else
        let mag := if m < 2 ^ 52 then m else exponent.toNat * 2 ^ 52 + (m - 2 ^ 52)
        JuliaLean.Promotion.Fl.ofBits mag := by
  unfold JuliaLean.Promotion.Fl.packRounded
  have hq0b : (q == 0) = false := beq_false_of_ne hq0
  have hsb : JuliaLean.Promotion.double.sb = 52 := rfl
  have heb : JuliaLean.Promotion.double.eb = 11 := rfl
  have hbias : JuliaLean.Promotion.double.bias = 1023 := rfl
  have hemax : JuliaLean.Promotion.double.emax = 2047 := rfl
  rw [hsb, heb, hbias, hemax]
  simp only [hq0b, Bool.false_eq_true, ite_false, Nat.zero_add]

private theorem packRounded_exp_arith (p : Int) (hpLo : -1074 ≤ p) (hpHi : p ≤ 10) :
    let e := (p + ((1023 : Nat) : Int) + ((52 : Nat) : Int)).toNat
    1 ≤ e ∧ e ≤ 1085 ∧
    ¬ (p + ((1023 : Nat) : Int) + ((52 : Nat) : Int) ≥ ((2047 : Nat) : Int)) ∧
    ((e : Int) - 1075) = p := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem ofBits_normal_bitsLt (e f : Nat) (he2 : e ≤ 1085) (hf : f < 2 ^ 52) :
    e * 2 ^ 52 + f < 2 ^ 63 := by
  have h2_52_pos : 0 < 2 ^ 52 := Nat.two_pow_pos 52
  have h63 : 2 ^ 11 * 2 ^ 52 = 2 ^ 63 := by
    rw [← Nat.pow_add]
  calc e * 2 ^ 52 + f < e * 2 ^ 52 + 2 ^ 52 := Nat.add_lt_add_left hf _
    _ = (e + 1) * 2 ^ 52 := (Nat.succ_mul e (2 ^ 52)).symm
    _ ≤ 1086 * 2 ^ 52 := Nat.mul_le_mul_right _ (Nat.succ_le_succ he2)
    _ < 2 ^ 11 * 2 ^ 52 := Nat.mul_lt_mul_of_pos_right (by decide) h2_52_pos
    _ = 2 ^ 63 := h63

private theorem ofBits_toBits_of_lt (n : Nat) (hn : n < 2 ^ 64) :
    (JuliaLean.Promotion.Fl.ofBits (f := JuliaLean.Promotion.double) n).toBits = n := by
  have hwid : JuliaLean.Promotion.double.width = 64 := rfl
  simp only [JuliaLean.Promotion.Fl.toBits, JuliaLean.Promotion.Fl.ofBits, hwid]
  exact Nat.mod_eq_of_lt hn

private theorem ofBits_normal_expField (e f : Nat) (he2 : e ≤ 1085) (hf : f < 2 ^ 52) :
    (JuliaLean.Promotion.Fl.ofBits (f := JuliaLean.Promotion.double) (e * 2 ^ 52 + f)).expField = e := by
  have hbitsLt64 : e * 2 ^ 52 + f < 2 ^ 64 :=
    Nat.lt_trans (ofBits_normal_bitsLt e f he2 hf) (Nat.pow_lt_pow_right (by decide) (by decide))
  have htoBits := ofBits_toBits_of_lt (e * 2 ^ 52 + f) hbitsLt64
  have hsb : JuliaLean.Promotion.double.sb = 52 := rfl
  have heb : JuliaLean.Promotion.double.eb = 11 := rfl
  have h2_52_pos : 0 < 2 ^ 52 := Nat.two_pow_pos 52
  have heLt2048 : e < 2 ^ 11 := Nat.lt_of_le_of_lt he2 (by decide)
  unfold JuliaLean.Promotion.Fl.expField
  rw [htoBits, hsb, heb]
  have hdiv : (e * 2 ^ 52 + f) / 2 ^ 52 = e := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ h2_52_pos, Nat.div_eq_of_lt hf, Nat.zero_add]
  rw [hdiv]
  exact Nat.mod_eq_of_lt heLt2048

private theorem ofBits_normal_frac (e f : Nat) (he2 : e ≤ 1085) (hf : f < 2 ^ 52) :
    (JuliaLean.Promotion.Fl.ofBits (f := JuliaLean.Promotion.double) (e * 2 ^ 52 + f)).frac = f := by
  have hbitsLt64 : e * 2 ^ 52 + f < 2 ^ 64 :=
    Nat.lt_trans (ofBits_normal_bitsLt e f he2 hf) (Nat.pow_lt_pow_right (by decide) (by decide))
  have htoBits := ofBits_toBits_of_lt (e * 2 ^ 52 + f) hbitsLt64
  have hsb : JuliaLean.Promotion.double.sb = 52 := rfl
  unfold JuliaLean.Promotion.Fl.frac
  rw [htoBits, hsb, Nat.add_comm, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt hf

private theorem ofBits_normal_signbit (e f : Nat) (he2 : e ≤ 1085) (hf : f < 2 ^ 52) :
    (JuliaLean.Promotion.Fl.ofBits (f := JuliaLean.Promotion.double) (e * 2 ^ 52 + f)).signbit = false := by
  have hbitsLt := ofBits_normal_bitsLt e f he2 hf
  have hbitsLt64 : e * 2 ^ 52 + f < 2 ^ 64 :=
    Nat.lt_trans hbitsLt (Nat.pow_lt_pow_right (by decide) (by decide))
  have htoBits := ofBits_toBits_of_lt (e * 2 ^ 52 + f) hbitsLt64
  have hsb : JuliaLean.Promotion.double.sb = 52 := rfl
  have heb : JuliaLean.Promotion.double.eb = 11 := rfl
  unfold JuliaLean.Promotion.Fl.signbit
  rw [htoBits, heb, hsb]
  simp only [decide_eq_false_iff_not]
  exact Nat.not_le.mpr hbitsLt

private theorem ofBits_normal_isfinite (e f : Nat) (he2 : e ≤ 1085) (hf : f < 2 ^ 52) :
    (JuliaLean.Promotion.Fl.ofBits (f := JuliaLean.Promotion.double) (e * 2 ^ 52 + f)).isfinite = true := by
  have hexpF := ofBits_normal_expField e f he2 hf
  have hemax : JuliaLean.Promotion.double.emax = 2047 := rfl
  unfold JuliaLean.Promotion.Fl.isfinite
  rw [hexpF, hemax]
  exact bne_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_of_le_of_lt he2 (by decide)))

private theorem ofBits_normal_fields (e f : Nat) (_he1 : 1 ≤ e) (he2 : e ≤ 1085) (hf : f < 2 ^ 52) :
    (JuliaLean.Promotion.Fl.ofBits (f := JuliaLean.Promotion.double) (e * 2 ^ 52 + f)).signbit = false ∧
    (JuliaLean.Promotion.Fl.ofBits (f := JuliaLean.Promotion.double) (e * 2 ^ 52 + f)).isfinite = true ∧
    (JuliaLean.Promotion.Fl.ofBits (f := JuliaLean.Promotion.double) (e * 2 ^ 52 + f)).expField = e ∧
    (JuliaLean.Promotion.Fl.ofBits (f := JuliaLean.Promotion.double) (e * 2 ^ 52 + f)).frac = f :=
  ⟨ofBits_normal_signbit e f he2 hf, ofBits_normal_isfinite e f he2 hf,
    ofBits_normal_expField e f he2 hf, ofBits_normal_frac e f he2 hf⟩

private theorem toRat_normal_of_fields (x : JuliaLean.Promotion.Fl JuliaLean.Promotion.double)
    (e f : Nat) (hs : x.signbit = false) (hfin : x.isfinite = true)
    (he : x.expField = e) (hf : x.frac = f) (he0 : e ≠ 0) :
    x.toRat =
      if (e : Int) - 1075 ≥ 0 then ((((f + 2 ^ 52) * 2 ^ ((e : Int) - 1075).toNat : Nat) : Int), 1)
      else (((f + 2 ^ 52 : Nat) : Int), 2 ^ (-((e : Int) - 1075)).toNat) := by
  have hsb : JuliaLean.Promotion.double.sb = 52 := rfl
  have hbias : JuliaLean.Promotion.double.bias = 1023 := rfl
  have he0b : (e == 0) = false := beq_false_of_ne he0
  have hpEq : ((e : Int) - ((1023 : Nat) : Int) - ((52 : Nat) : Int)) = (e : Int) - 1075 := by
    rw [Int.sub_sub]; rfl
  unfold JuliaLean.Promotion.Fl.toRat
  rw [hfin]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  rw [he, hf, hs, hsb, hbias, he0b]
  simp only [Bool.false_eq_true, ite_false]
  rw [hpEq]
  by_cases hp0 : (e : Int) - 1075 ≥ 0
  · simp only [hp0, ite_true, Int.natCast_mul]
  · simp only [hp0, ite_false]

private theorem ofBits_normal_props (e f : Nat) (he1 : 1 ≤ e) (he2 : e ≤ 1085) (hf : f < 2 ^ 52) :
    let x : JuliaLean.Promotion.Fl JuliaLean.Promotion.double :=
      JuliaLean.Promotion.Fl.ofBits (e * 2 ^ 52 + f)
    let p : Int := (e : Int) - 1075
    let m : Nat := f + 2 ^ 52
    x.signbit = false ∧ x.isfinite = true ∧ x.expField = e ∧
      x.toRat = if p ≥ 0 then (((m * 2 ^ p.toNat : Nat) : Int), 1) else ((m : Int), 2 ^ (-p).toNat) := by
  obtain ⟨hsignF, hfinF, hexpF, hfracF⟩ := ofBits_normal_fields e f he1 he2 hf
  exact ⟨hsignF, hfinF, hexpF,
    toRat_normal_of_fields _ e f hsignF hfinF hexpF hfracF (Nat.ne_of_gt he1)⟩

private theorem packRounded_double_carry (q : Nat) (k : Int)
    (hq0 : q ≠ 0) (hqeq : q = 2 ^ 53) (hcar : q ≥ 2 ^ 53) (hkLo : -1074 ≤ k) (hk9 : k ≤ 9) :
    let z : JuliaLean.Promotion.Fl JuliaLean.Promotion.double :=
      JuliaLean.Promotion.Fl.packRounded false q k
    z.signbit = false ∧ z.isfinite = true ∧ z.expField ≤ 1085 ∧
      0 ≤ z.toRat.1 ∧ 0 < z.toRat.2 ∧
      (q ≠ 0 →
        let carry := decide (q ≥ 2 ^ 53)
        let m := if carry then q / 2 else q
        let p := if carry then k + 1 else k
        (p ≥ 0 → z.toRat = (((m * 2 ^ p.toNat : Nat) : Int), 1)) ∧
        (p < 0 → z.toRat = ((m : Int), 2 ^ (-p).toNat))) := by
  have hm : q / 2 = 2 ^ 52 := by omega
  have hnotLt : ¬ (q / 2 < 2 ^ 52) := by omega
  obtain ⟨he1, he2, hnotMax, hpEq⟩ := packRounded_exp_arith (k + 1) (by omega) (by omega)
  let e := (k + 1 + ((1023 : Nat) : Int) + ((52 : Nat) : Int)).toNat
  have hzEq : (JuliaLean.Promotion.Fl.packRounded false q k :
      JuliaLean.Promotion.Fl JuliaLean.Promotion.double) =
      JuliaLean.Promotion.Fl.ofBits (e * 2 ^ 52 + 0) := by
    rw [packRounded_double_eq q k hq0]
    dsimp only
    simp only [hcar, ite_true, hnotMax, ite_false, hnotLt]
    rw [hm, Nat.sub_self]
  rw [hzEq]
  obtain ⟨hsignF, hfinF, hexpF, hrat⟩ := ofBits_normal_props e 0 he1 he2 (by decide)
  rw [Nat.zero_add, hpEq] at hrat
  refine ⟨hsignF, hfinF, by rw [hexpF]; exact he2, ?_, ?_, fun _ => ?_⟩
  · rw [hrat]; split <;> exact Int.natCast_nonneg _
  · rw [hrat]
    split
    · exact Nat.zero_lt_one
    · exact Nat.two_pow_pos _
  · simp only [hcar, decide_true, ite_true, hm]
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · rw [hrat]; simp only [hp, ite_true]
    · have hnot : ¬ (k + 1 ≥ 0) := Int.not_le.mpr hp
      rw [hrat]; simp only [hnot, ite_false]

private theorem packRounded_double_subnormal (q : Nat) (k : Int)
    (hq0 : q ≠ 0) (hcar : ¬ (q ≥ 2 ^ 53)) (hsubQ : q < 2 ^ 52) (hkEq : k = -1074) :
    let z : JuliaLean.Promotion.Fl JuliaLean.Promotion.double :=
      JuliaLean.Promotion.Fl.packRounded false q k
    z.signbit = false ∧ z.isfinite = true ∧ z.expField ≤ 1085 ∧
      0 ≤ z.toRat.1 ∧ 0 < z.toRat.2 ∧
      (q ≠ 0 →
        let carry := decide (q ≥ 2 ^ 53)
        let m := if carry then q / 2 else q
        let p := if carry then k + 1 else k
        (p ≥ 0 → z.toRat = (((m * 2 ^ p.toNat : Nat) : Int), 1)) ∧
        (p < 0 → z.toRat = ((m : Int), 2 ^ (-p).toNat))) := by
  have hsb : JuliaLean.Promotion.double.sb = 52 := rfl
  have heb : JuliaLean.Promotion.double.eb = 11 := rfl
  have hbias : JuliaLean.Promotion.double.bias = 1023 := rfl
  have hemax : JuliaLean.Promotion.double.emax = 2047 := rfl
  have hwid : JuliaLean.Promotion.double.width = 64 := rfl
  have hbitsLt : q < 2 ^ 63 := Nat.lt_trans hsubQ (by decide)
  have hbitsLt64 : q < 2 ^ 64 := Nat.lt_trans hbitsLt (by decide)
  have hzEq : (JuliaLean.Promotion.Fl.packRounded false q k :
      JuliaLean.Promotion.Fl JuliaLean.Promotion.double) =
      JuliaLean.Promotion.Fl.ofBits q := by
    rw [packRounded_double_eq q k hq0]
    dsimp only
    have hnotMax : ¬ (k + ((1023 : Nat) : Int) + ((52 : Nat) : Int) ≥ ((2047 : Nat) : Int)) := by omega
    simp only [hcar, hnotMax, ite_false, hsubQ, ite_true]
  rw [hzEq]
  have htoBits : (JuliaLean.Promotion.Fl.ofBits (f := JuliaLean.Promotion.double) q).toBits = q := by
    simp only [JuliaLean.Promotion.Fl.toBits, JuliaLean.Promotion.Fl.ofBits, hwid]
    exact Nat.mod_eq_of_lt hbitsLt64
  have hexpF : (JuliaLean.Promotion.Fl.ofBits (f := JuliaLean.Promotion.double) q).expField = 0 := by
    unfold JuliaLean.Promotion.Fl.expField
    rw [htoBits, hsb, heb, Nat.div_eq_of_lt hsubQ]
  have hfracF : (JuliaLean.Promotion.Fl.ofBits (f := JuliaLean.Promotion.double) q).frac = q := by
    unfold JuliaLean.Promotion.Fl.frac
    rw [htoBits, hsb]; exact Nat.mod_eq_of_lt hsubQ
  have hsignF : (JuliaLean.Promotion.Fl.ofBits (f := JuliaLean.Promotion.double) q).signbit = false := by
    unfold JuliaLean.Promotion.Fl.signbit
    rw [htoBits, heb, hsb]; simp only [decide_eq_false_iff_not]
    exact Nat.not_le.mpr hbitsLt
  have hfinF : (JuliaLean.Promotion.Fl.ofBits (f := JuliaLean.Promotion.double) q).isfinite = true := by
    unfold JuliaLean.Promotion.Fl.isfinite; rw [hexpF, hemax]; decide
  have hrat : (JuliaLean.Promotion.Fl.ofBits (f := JuliaLean.Promotion.double) q).toRat =
      ((q : Int), 2 ^ (-k).toNat) := by
    unfold JuliaLean.Promotion.Fl.toRat
    have hpSub : (1 - ((1023 : Nat) : Int) - ((52 : Nat) : Int)) = k := by omega
    have hnotGe : ¬ (k ≥ 0) := by omega
    simp only [hfinF, Bool.not_true, Bool.false_eq_true, ite_false, hexpF, hfracF, hsignF,
      hsb, hbias, beq_self_eq_true, ite_true, Nat.add_zero, hpSub, hnotGe]
  refine ⟨hsignF, hfinF, by rw [hexpF]; decide, by rw [hrat]; exact Int.natCast_nonneg q,
    by rw [hrat]; exact Nat.two_pow_pos _, fun _ => ?_⟩
  simp only [hcar, decide_false, Bool.false_eq_true, ite_false]
  exact ⟨fun hp => by omega, fun _ => hrat⟩

private theorem packRounded_double_normal (q : Nat) (k : Int)
    (hq0 : q ≠ 0) (hcar : ¬ (q ≥ 2 ^ 53)) (hsubQ : ¬ (q < 2 ^ 52))
    (hkLo : -1074 ≤ k) (hkHi : k ≤ 10) :
    let z : JuliaLean.Promotion.Fl JuliaLean.Promotion.double :=
      JuliaLean.Promotion.Fl.packRounded false q k
    z.signbit = false ∧ z.isfinite = true ∧ z.expField ≤ 1085 ∧
      0 ≤ z.toRat.1 ∧ 0 < z.toRat.2 ∧
      (q ≠ 0 →
        let carry := decide (q ≥ 2 ^ 53)
        let m := if carry then q / 2 else q
        let p := if carry then k + 1 else k
        (p ≥ 0 → z.toRat = (((m * 2 ^ p.toNat : Nat) : Int), 1)) ∧
        (p < 0 → z.toRat = ((m : Int), 2 ^ (-p).toNat))) := by
  have hfLt : q - 2 ^ 52 < 2 ^ 52 := by omega
  have hmEq : q - 2 ^ 52 + 2 ^ 52 = q := by omega
  obtain ⟨he1, he2, hnotMax, hpEq⟩ := packRounded_exp_arith k hkLo hkHi
  let e := (k + ((1023 : Nat) : Int) + ((52 : Nat) : Int)).toNat
  have hzEq : (JuliaLean.Promotion.Fl.packRounded false q k :
      JuliaLean.Promotion.Fl JuliaLean.Promotion.double) =
      JuliaLean.Promotion.Fl.ofBits (e * 2 ^ 52 + (q - 2 ^ 52)) := by
    rw [packRounded_double_eq q k hq0]
    dsimp only
    simp only [hcar, hnotMax, hsubQ, ite_false]
    rfl
  rw [hzEq]
  obtain ⟨hsignF, hfinF, hexpF, hrat⟩ := ofBits_normal_props e (q - 2 ^ 52) he1 he2 hfLt
  rw [hmEq, hpEq] at hrat
  refine ⟨hsignF, hfinF, by rw [hexpF]; exact he2, ?_, ?_, fun _ => ?_⟩
  · rw [hrat]; split <;> exact Int.natCast_nonneg _
  · rw [hrat]
    split
    · exact Nat.zero_lt_one
    · exact Nat.two_pow_pos _
  · simp only [hcar, decide_false, Bool.false_eq_true, ite_false]
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · rw [hrat]; simp only [hp, ite_true]
    · have hnot : ¬ (k ≥ 0) := Int.not_le.mpr hp
      rw [hrat]; simp only [hnot, ite_false]

private theorem packRounded_double_nonneg (q : Nat) (k : Int)
    (hq : q ≤ 2 ^ 53) (hkLo : -1074 ≤ k) (hkHi : k ≤ 10)
    (hcarry : q = 2 ^ 53 → k ≤ 9) (hsub : q < 2 ^ 52 → k = -1074) :
    let z : JuliaLean.Promotion.Fl JuliaLean.Promotion.double :=
      JuliaLean.Promotion.Fl.packRounded false q k
    z.signbit = false ∧ z.isfinite = true ∧ z.expField ≤ 1085 ∧
      0 ≤ z.toRat.1 ∧ 0 < z.toRat.2 ∧
      (q ≠ 0 →
        let carry := decide (q ≥ 2 ^ 53)
        let m := if carry then q / 2 else q
        let p := if carry then k + 1 else k
        (p ≥ 0 → z.toRat = (((m * 2 ^ p.toNat : Nat) : Int), 1)) ∧
        (p < 0 → z.toRat = ((m : Int), 2 ^ (-p).toNat))) := by
  by_cases hq0 : q = 0
  · subst hq0
    simp only [JuliaLean.Promotion.Fl.packRounded, beq_self_eq_true, ite_true]
    obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := fl_zero_props
    exact ⟨h1, h2, h3, h4, h5, fun h => absurd rfl h⟩
  · by_cases hcar : q ≥ 2 ^ 53
    · have hqeq : q = 2 ^ 53 := by omega
      exact packRounded_double_carry q k hq0 hqeq hcar hkLo (hcarry hqeq)
    · by_cases hsubQ : q < 2 ^ 52
      · exact packRounded_double_subnormal q k hq0 hcar hsubQ (hsub hsubQ)
      · exact packRounded_double_normal q k hq0 hcar hsubQ hkLo hkHi

private theorem roundRat_double_bound (n d B : Nat) (hd : 0 < d) (hB : B = 2 ^ 62 ∨ B = 6 * 2 ^ 60)
    (hn : n ≤ B * d) :
    let x : JuliaLean.Promotion.Fl JuliaLean.Promotion.double :=
      JuliaLean.Promotion.Fl.roundRat (n : Int) d false
    x.signbit = false ∧ x.isfinite = true ∧ x.expField ≤ 1085 ∧
      0 ≤ x.toRat.1 ∧ 0 < x.toRat.2 ∧ x.toRat.1 ≤ (B : Int) * (x.toRat.2 : Int) ∧
      (d = 1 → x.isinteger = true) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hz : (JuliaLean.Promotion.Fl.roundRat 0 d false :
        JuliaLean.Promotion.Fl JuliaLean.Promotion.double) = JuliaLean.Promotion.Fl.zero false := by
      unfold JuliaLean.Promotion.Fl.roundRat
      have hd0 : (d == 0) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
      simp [hd0]
    simp only [Int.natCast_zero, hz]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := fl_zero_props
    refine ⟨h1, h2, h3, h4, h5, ?_, fun _ => h7⟩
    rw [h6]; exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  · have hnPos : 0 < n := Nat.pos_of_ne_zero hn0
    have hd0 : (d == 0) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
    have hnInt0 : ((n : Int) == 0) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
    have hnegF : decide ((n : Int) < 0) = false := by simp only [decide_eq_false_iff_not]; omega
    have habs : (n : Int).natAbs = n := Int.natAbs_natCast n
    have hsb : JuliaLean.Promotion.double.sb = 52 := rfl
    have hbias : JuliaLean.Promotion.double.bias = 1023 := rfl
    have hemax : JuliaLean.Promotion.double.emax = 2047 := rfl
    let e := JuliaLean.Promotion.Fl.floorLog2Rat n d
    obtain ⟨hePos, heNeg⟩ := floorLog2Rat_spec n d hnPos hd
    have heHi : (B = 2 ^ 62 → e ≤ 62 ∧ (e = 62 → n = 2 ^ 62 * d)) ∧
        (B = 6 * 2 ^ 60 → e ≤ 62) := by
      constructor
      · intro hBeq; subst hBeq
        by_cases hge : e ≥ 0
        · obtain ⟨hlo, _⟩ := hePos hge
          have hle62 : e.toNat ≤ 62 :=
            Classical.byContradiction fun hgt => by
              have h1 : 2 ^ 63 ≤ 2 ^ e.toNat := Nat.pow_le_pow_right (by decide) (by omega)
              have h2 : d * 2 ^ 63 ≤ d * 2 ^ e.toNat := Nat.mul_le_mul_left d h1
              have hlt : 2 ^ 62 * d < d * 2 ^ 63 := by
                have h3 : 2 ^ 62 < 2 ^ 63 := by decide
                calc 2 ^ 62 * d < 2 ^ 63 * d := Nat.mul_lt_mul_of_pos_right h3 hd
                  _ = d * 2 ^ 63 := Nat.mul_comm _ _
              exact Nat.not_lt.mpr (Nat.le_trans h2 hlo) (Nat.lt_of_le_of_lt hn hlt)
          refine ⟨by omega, fun heq62 => ?_⟩
          have h62 : e.toNat = 62 := by omega
          rw [h62, Nat.mul_comm] at hlo
          omega
        · exact ⟨by omega, fun h => by omega⟩
      · intro hBeq; subst hBeq
        by_cases hge : e ≥ 0
        · obtain ⟨hlo, _⟩ := hePos hge
          exact Classical.byContradiction fun hgt => by
            have h1 : 2 ^ 63 ≤ 2 ^ e.toNat := Nat.pow_le_pow_right (by decide) (by omega)
            have h2 : d * 2 ^ 63 ≤ d * 2 ^ e.toNat := Nat.mul_le_mul_left d h1
            have hlt : 6 * 2 ^ 60 * d < d * 2 ^ 63 := by
              have h3 : 6 * 2 ^ 60 < 2 ^ 63 := by decide
              calc 6 * 2 ^ 60 * d < 2 ^ 63 * d := Nat.mul_lt_mul_of_pos_right h3 hd
                _ = d * 2 ^ 63 := Nat.mul_comm _ _
            exact Nat.not_lt.mpr (Nat.le_trans h2 hlo) (Nat.lt_of_le_of_lt hn hlt)
        · omega
    have heLe62 : e ≤ 62 := by rcases hB with h | h; exact (heHi.1 h).1; exact heHi.2 h
    have hnotInf : ¬ (e ≥ (2047 : Int) - 1023) := by omega
    by_cases hunder : e < -((1023 : Int) + 52) - 1
    · have hrr : (JuliaLean.Promotion.Fl.roundRat (n : Int) d false :
          JuliaLean.Promotion.Fl JuliaLean.Promotion.double) = JuliaLean.Promotion.Fl.zero false := by
        unfold JuliaLean.Promotion.Fl.roundRat
        rw [hemax, hbias, hsb]
        simp only [hd0, hnInt0, hnegF, habs, Bool.false_eq_true, ite_false]
        have hnotInf' : ¬ (JuliaLean.Promotion.Fl.floorLog2Rat n d ≥ ((2047 : Nat) : Int) - ((1023 : Nat) : Int)) := by
          change ¬ (e ≥ _); omega
        have hunder' : JuliaLean.Promotion.Fl.floorLog2Rat n d < -(((1023 : Nat) : Int) + ((52 : Nat) : Int)) - 1 := by
          change e < _; omega
        simp only [hnotInf', hunder', ite_false, ite_true]
      rw [hrr]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := fl_zero_props
      refine ⟨h1, h2, h3, h4, h5, ?_, fun _ => h7⟩
      rw [h6]; exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    · let k : Int := max (e - 52) (-1074)
      have hkLo : -1074 ≤ k := by
        change -1074 ≤ max (e - 52) (-1074); omega
      have hkHi : k ≤ 10 := by
        change max (e - 52) (-1074) ≤ 10; omega
      let scaled : Nat × Nat := if k ≥ 0 then (n, d * 2 ^ k.toNat) else (n * 2 ^ (-k).toNat, d)
      let q : Nat := JuliaLean.Promotion.Fl.roundQuotient scaled.1 scaled.2
      have hrr : (JuliaLean.Promotion.Fl.roundRat (n : Int) d false :
          JuliaLean.Promotion.Fl JuliaLean.Promotion.double) =
          JuliaLean.Promotion.Fl.packRounded false q k := by
        unfold JuliaLean.Promotion.Fl.roundRat
        rw [hemax, hbias, hsb]
        simp only [hd0, hnInt0, hnegF, habs, Bool.false_eq_true, ite_false]
        have hnotInf' : ¬ (JuliaLean.Promotion.Fl.floorLog2Rat n d ≥ ((2047 : Nat) : Int) - ((1023 : Nat) : Int)) := by
          change ¬ (e ≥ _); omega
        have hunder' : ¬ (JuliaLean.Promotion.Fl.floorLog2Rat n d < -(((1023 : Nat) : Int) + ((52 : Nat) : Int)) - 1) := by
          change ¬ (e < _); omega
        have hkEq : max (JuliaLean.Promotion.Fl.floorLog2Rat n d - ((52 : Nat) : Int))
            (1 - ((1023 : Nat) : Int) - ((52 : Nat) : Int)) = k := by
          change max (e - ((52 : Nat) : Int)) (1 - ((1023 : Nat) : Int) - ((52 : Nat) : Int)) =
            max (e - 52) (-1074)
          omega
        simp only [hnotInf', hunder', ite_false, hkEq]
        rfl
      have hscBound : scaled.1 < 2 ^ 53 * scaled.2 := by
        by_cases hk0 : k ≥ 0
        · have hek : e.toNat + 1 = k.toNat + 53 := by omega
          have hege : e ≥ 0 := by omega
          have hlt := (hePos hege).2
          simp only [scaled, hk0, ite_true]
          calc n < d * 2 ^ (e.toNat + 1) := hlt
            _ = d * 2 ^ (k.toNat + 53) := by rw [hek]
            _ = d * (2 ^ k.toNat * 2 ^ 53) := by rw [Nat.pow_add]
            _ = 2 ^ 53 * (d * 2 ^ k.toNat) := by rw [Nat.mul_comm (2 ^ k.toNat), Nat.mul_left_comm]
        · simp only [scaled, hk0, ite_false]
          by_cases hege : e ≥ 0
          · have hlt := (hePos hege).2
            have hek : e.toNat + 1 + (-k).toNat ≤ 53 := by omega
            calc n * 2 ^ (-k).toNat < d * 2 ^ (e.toNat + 1) * 2 ^ (-k).toNat :=
                  Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
              _ = d * 2 ^ (e.toNat + 1 + (-k).toNat) := by rw [Nat.mul_assoc, ← Nat.pow_add]
              _ ≤ d * 2 ^ 53 := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide) hek)
              _ = 2 ^ 53 * d := Nat.mul_comm _ _
          · have hlt := (heNeg (by omega)).2
            have hpowLe : 2 ^ (-k).toNat ≤ 2 ^ 52 * 2 ^ (-e).toNat := by
              by_cases hsub' : (-e).toNat ≤ (-k).toNat
              · have : (-k).toNat = (-e).toNat + ((-k).toNat - (-e).toNat) := by omega
                have hdiff2 : (-k).toNat - (-e).toNat ≤ 52 := by omega
                calc 2 ^ (-k).toNat = 2 ^ ((-e).toNat + ((-k).toNat - (-e).toNat)) := by rw [← this]
                  _ = 2 ^ (-e).toNat * 2 ^ ((-k).toNat - (-e).toNat) := Nat.pow_add _ _ _
                  _ ≤ 2 ^ (-e).toNat * 2 ^ 52 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hdiff2)
                  _ = 2 ^ 52 * 2 ^ (-e).toNat := Nat.mul_comm _ _
              · calc 2 ^ (-k).toNat ≤ 2 ^ (-e).toNat := Nat.pow_le_pow_right (by decide) (by omega)
                  _ = 1 * 2 ^ (-e).toNat := (Nat.one_mul _).symm
                  _ ≤ 2 ^ 52 * 2 ^ (-e).toNat := Nat.mul_le_mul_right _ (by decide)
            have hmul : n * 2 ^ (-k).toNat ≤ 2 ^ 52 * (n * 2 ^ (-e).toNat) := by
              calc n * 2 ^ (-k).toNat ≤ n * (2 ^ 52 * 2 ^ (-e).toNat) := Nat.mul_le_mul_left n hpowLe
                _ = 2 ^ 52 * (n * 2 ^ (-e).toNat) := Nat.mul_left_comm _ _ _
            have h2 : 2 ^ 52 * (n * 2 ^ (-e).toNat) < 2 ^ 52 * (2 * d) :=
              Nat.mul_lt_mul_of_pos_left hlt (by decide)
            have h3 : 2 ^ 52 * (2 * d) = 2 ^ 53 * d := by
              rw [← Nat.mul_assoc]
            omega
      have hscDenPos : 0 < scaled.2 := by
        by_cases hk0 : k ≥ 0
        · simp only [scaled, hk0, ite_true]; exact Nat.mul_pos hd (Nat.two_pow_pos _)
        · simp only [scaled, hk0, ite_false]; exact hd
      have hqLe : q ≤ 2 ^ 53 := by
        unfold q JuliaLean.Promotion.Fl.roundQuotient
        dsimp only
        have hdiv : scaled.1 / scaled.2 < 2 ^ 53 := (Nat.div_lt_iff_lt_mul hscDenPos).mpr hscBound
        split <;> omega
      have hsubQ : q < 2 ^ 52 → k = -1074 := by
        intro hqlt
        exact Classical.byContradiction fun hne => by
          have hkE : k = e - 52 := by
            change max (e - 52) (-1074) = e - 52
            omega
          have hscGe : 2 ^ 52 * scaled.2 ≤ scaled.1 := by
            by_cases hk0 : k ≥ 0
            · have hege : e ≥ 0 := by omega
              have hlo := (hePos hege).1
              simp only [scaled, hk0, ite_true]
              have hek : e.toNat = k.toNat + 52 := by omega
              rw [hek, Nat.pow_add] at hlo
              calc 2 ^ 52 * (d * 2 ^ k.toNat) = d * (2 ^ k.toNat * 2 ^ 52) := by
                    rw [Nat.mul_comm (2 ^ k.toNat), Nat.mul_left_comm]
                _ ≤ n := hlo
            · simp only [scaled, hk0, ite_false]
              by_cases hege : e ≥ 0
              · have hlo := (hePos hege).1
                have hek : e.toNat + (-k).toNat = 52 := by omega
                calc 2 ^ 52 * d = d * (2 ^ e.toNat * 2 ^ (-k).toNat) := by
                      rw [← Nat.pow_add, hek, Nat.mul_comm]
                  _ = d * 2 ^ e.toNat * 2 ^ (-k).toNat := (Nat.mul_assoc _ _ _).symm
                  _ ≤ n * 2 ^ (-k).toNat := Nat.mul_le_mul_right _ hlo
              · have hlo := (heNeg (by omega)).1
                have hek : (-k).toNat = (-e).toNat + 52 := by omega
                calc 2 ^ 52 * d ≤ 2 ^ 52 * (n * 2 ^ (-e).toNat) := Nat.mul_le_mul_left _ hlo
                  _ = n * (2 ^ (-e).toNat * 2 ^ 52) := by
                      rw [Nat.mul_comm (2 ^ (-e).toNat), Nat.mul_left_comm]
                  _ = n * 2 ^ (-k).toNat := by rw [← Nat.pow_add, ← hek]
          have hdivGe : 2 ^ 52 ≤ scaled.1 / scaled.2 :=
            Classical.byContradiction fun hlt => by
              have hdm := Nat.div_add_mod scaled.1 scaled.2
              have hmod := Nat.mod_lt scaled.1 hscDenPos
              have hmul1 : scaled.2 * (scaled.1 / scaled.2) ≤ scaled.2 * (2 ^ 52 - 1) :=
                Nat.mul_le_mul_left _ (by omega)
              have hmul2 : scaled.2 * (2 ^ 52 - 1) + scaled.2 = scaled.2 * 2 ^ 52 := by
                rw [← Nat.mul_succ]
              rw [Nat.mul_comm] at hscGe
              omega
          unfold q JuliaLean.Promotion.Fl.roundQuotient at hqlt
          dsimp only at hqlt
          split at hqlt <;> omega
      have hqAt10 : k = 10 → q ≤ (if B = 2 ^ 62 then 2 ^ 52 else 3 * 2 ^ 51) := by
        intro hk10
        have hsc10 : scaled = (n, d * 2 ^ 10) := by
          simp only [scaled, show k ≥ 0 by omega, ite_true, show k.toNat = 10 by omega]
        have h0gt : ¬ (0 > scaled.2) := by omega
        have h0eq : (0 == scaled.2) = false := beq_false_of_ne (Nat.ne_of_lt hscDenPos)
        rcases hB with hBeq | hBeq
        · subst hBeq
          have hnEq : n = 2 ^ 62 * d := (heHi.1 rfl).2 (by omega)
          have hdivEq : scaled.1 / scaled.2 = 2 ^ 52 ∧ scaled.1 % scaled.2 = 0 := by
            rw [hsc10, hnEq]
            dsimp only
            have hmul : 2 ^ 62 * d = (d * 2 ^ 10) * 2 ^ 52 := by
              rw [Nat.mul_comm d (2 ^ 10), Nat.mul_assoc, Nat.mul_comm d (2 ^ 52),
                ← Nat.mul_assoc, ← Nat.pow_add]
            rw [hmul, Nat.mul_div_right _ (Nat.mul_pos hd (by decide)), Nat.mul_mod_right]
            exact ⟨rfl, rfl⟩
          unfold q JuliaLean.Promotion.Fl.roundQuotient
          dsimp only
          simp only [hdivEq.1, hdivEq.2, Nat.mul_zero, h0gt, h0eq, decide_false,
            Bool.false_and, Bool.or_self, Bool.false_eq_true, ite_false, ite_true]
          exact Nat.le_refl _
        · subst hBeq
          have hneB : ¬ ((6 * 2 ^ 60 : Nat) = 2 ^ 62) := by decide
          simp only [hneB, ite_false]
          have hmul : 6 * 2 ^ 60 * d = 3 * 2 ^ 51 * (d * 2 ^ 10) := by
            rw [Nat.mul_comm d (2 ^ 10), ← Nat.mul_assoc, Nat.mul_comm (3 * 2 ^ 51), ← Nat.mul_assoc]
          have hdivLe : scaled.1 / scaled.2 ≤ 3 * 2 ^ 51 := by
            rw [hsc10]; dsimp only
            exact Classical.byContradiction fun hgt => by
              have hdm := Nat.div_add_mod n (d * 2 ^ 10)
              have h1 : (d * 2 ^ 10) * (3 * 2 ^ 51 + 1) ≤ (d * 2 ^ 10) * (n / (d * 2 ^ 10)) :=
                Nat.mul_le_mul_left _ (by omega)
              have h2 : (d * 2 ^ 10) * (3 * 2 ^ 51 + 1) = 6 * 2 ^ 60 * d + d * 2 ^ 10 := by
                rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (d * 2 ^ 10), ← hmul]
              have hd10 : 0 < d * 2 ^ 10 := Nat.mul_pos hd (by decide)
              omega
          by_cases hlt : scaled.1 / scaled.2 < 3 * 2 ^ 51
          · unfold q JuliaLean.Promotion.Fl.roundQuotient; dsimp only; split <;> omega
          · have heq : scaled.1 / scaled.2 = 3 * 2 ^ 51 := by omega
            have hrem0 : scaled.1 % scaled.2 = 0 := by
              have hdivmod := Nat.div_add_mod scaled.1 scaled.2
              rw [heq, hsc10] at hdivmod
              dsimp only at hdivmod
              rw [hsc10]; dsimp only
              have hmul' : d * 2 ^ 10 * (3 * 2 ^ 51) = 6 * 2 ^ 60 * d := by
                rw [Nat.mul_comm, ← hmul]
              omega
            unfold q JuliaLean.Promotion.Fl.roundQuotient
            dsimp only
            simp only [heq, hrem0, Nat.mul_zero, h0gt, h0eq, decide_false,
              Bool.false_and, Bool.or_self, Bool.false_eq_true, ite_false]
            exact Nat.le_refl _
      have hcarry : q = 2 ^ 53 → k ≤ 9 := fun hq53 =>
        Classical.byContradiction fun hkgt => by
          have hk10 : k = 10 := by omega
          have hle := hqAt10 hk10
          split at hle <;> omega
      have hpack := packRounded_double_nonneg q k hqLe hkLo hkHi hcarry hsubQ
      rw [hrr]
      obtain ⟨hsig, hfin, hexp, hrat1, hrat2, hratSpec⟩ := hpack
      refine ⟨hsig, hfin, hexp, hrat1, hrat2, ?_, ?_⟩
      · by_cases hq0 : q = 0
        · rw [hq0]
          have hz : (JuliaLean.Promotion.Fl.packRounded false 0 k :
              JuliaLean.Promotion.Fl JuliaLean.Promotion.double) = JuliaLean.Promotion.Fl.zero false := rfl
          rw [hz, fl_zero_props.2.2.2.2.2.1]
          exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        · obtain ⟨hposR, hnegR⟩ := hratSpec hq0
          by_cases hcar : q ≥ 2 ^ 53
          · have hk9 : k ≤ 9 := hcarry (by omega)
            have hqeq : q = 2 ^ 53 := by omega
            have hm : q / 2 = 2 ^ 52 := by omega
            simp only [hcar, decide_true, ite_true, hm] at hposR hnegR
            by_cases hp0 : k + 1 ≥ 0
            · rw [hposR hp0]
              have hpowLe : 2 ^ (k + 1).toNat ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
              have hmulLe : 2 ^ 52 * 2 ^ (k + 1).toNat ≤ 2 ^ 62 := by
                calc 2 ^ 52 * 2 ^ (k + 1).toNat ≤ 2 ^ 52 * 2 ^ 10 := Nat.mul_le_mul_left _ hpowLe
                  _ = 2 ^ 62 := by decide
              rcases hB with rfl | rfl <;> omega
            · rw [hnegR (by omega)]
              have h2pos : (1 : Int) ≤ (2 ^ (-(k + 1)).toNat : Int) := Int.ofNat_le.mpr (Nat.two_pow_pos _)
              rcases hB with rfl | rfl
              · calc ((2 ^ 52 : Nat) : Int) ≤ ((2 ^ 62 : Nat) : Int) * 1 := by decide
                  _ ≤ ((2 ^ 62 : Nat) : Int) * (2 ^ (-(k + 1)).toNat : Int) :=
                      Int.mul_le_mul_of_nonneg_left h2pos (by decide)
              · calc ((2 ^ 52 : Nat) : Int) ≤ ((6 * 2 ^ 60 : Nat) : Int) * 1 := by decide
                  _ ≤ ((6 * 2 ^ 60 : Nat) : Int) * (2 ^ (-(k + 1)).toNat : Int) :=
                      Int.mul_le_mul_of_nonneg_left h2pos (by decide)
          · simp only [hcar, decide_false, Bool.false_eq_true, ite_false] at hposR hnegR
            by_cases hk0 : k ≥ 0
            · rw [hposR hk0]
              by_cases hk10 : k = 10
              · have hle := hqAt10 hk10
                have hkt : k.toNat = 10 := by omega
                rw [hkt]
                rcases hB with rfl | rfl
                · simp only [ite_true] at hle
                  have : q * 2 ^ 10 ≤ 2 ^ 52 * 2 ^ 10 := Nat.mul_le_mul_right _ hle
                  have : 2 ^ 52 * 2 ^ 10 = 2 ^ 62 := by decide
                  omega
                · simp only [show ¬ ((6 * 2 ^ 60 : Nat) = 2 ^ 62) by decide, ite_false] at hle
                  have : q * 2 ^ 10 ≤ 3 * 2 ^ 51 * 2 ^ 10 := Nat.mul_le_mul_right _ hle
                  have : 3 * 2 ^ 51 * 2 ^ 10 = 6 * 2 ^ 60 := by decide
                  omega
              · have hpowLe : 2 ^ k.toNat ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
                have hmulLe : q * 2 ^ k.toNat ≤ 2 ^ 53 * 2 ^ 9 := Nat.mul_le_mul hqLe hpowLe
                have : 2 ^ 53 * 2 ^ 9 = 2 ^ 62 := by decide
                rcases hB with rfl | rfl <;> omega
            · rw [hnegR (by omega)]
              have h2pos : (1 : Int) ≤ (2 ^ (-k).toNat : Int) := Int.ofNat_le.mpr (Nat.two_pow_pos _)
              have hqInt : (q : Int) ≤ (2 ^ 53 : Int) := Int.ofNat_le.mpr hqLe
              rcases hB with rfl | rfl
              · calc (q : Int) ≤ (2 ^ 53 : Int) := hqInt
                  _ ≤ ((2 ^ 62 : Nat) : Int) * 1 := by decide
                  _ ≤ ((2 ^ 62 : Nat) : Int) * (2 ^ (-k).toNat : Int) :=
                      Int.mul_le_mul_of_nonneg_left h2pos (by decide)
              · calc (q : Int) ≤ (2 ^ 53 : Int) := hqInt
                  _ ≤ ((6 * 2 ^ 60 : Nat) : Int) * 1 := by decide
                  _ ≤ ((6 * 2 ^ 60 : Nat) : Int) * (2 ^ (-k).toNat : Int) :=
                      Int.mul_le_mul_of_nonneg_left h2pos (by decide)
      · intro hd1
        subst hd1
        unfold JuliaLean.Promotion.Fl.isinteger
        simp only [hfin, Bool.true_and, beq_iff_eq]
        by_cases hq0 : q = 0
        · rw [hq0]
          have hz : (JuliaLean.Promotion.Fl.packRounded false 0 k :
              JuliaLean.Promotion.Fl JuliaLean.Promotion.double) = JuliaLean.Promotion.Fl.zero false := rfl
          rw [hz, fl_zero_props.2.2.2.2.2.1, Int.zero_emod]
        · obtain ⟨hposR, hnegR⟩ := hratSpec hq0
          have heGe0 : e ≥ 0 :=
            Classical.byContradiction fun hlt => by
              have hlt2 := (heNeg (by omega)).2
              rw [Nat.mul_one] at hlt2
              have h2 : 2 ≤ 2 ^ (-e).toNat := by
                have : 1 ≤ (-e).toNat := by omega
                calc 2 = 2 ^ 1 := rfl
                  _ ≤ 2 ^ (-e).toNat := Nat.pow_le_pow_right (by decide) this
              have hge2 : 2 ≤ n * 2 ^ (-e).toNat := by
                calc 2 = 1 * 2 := rfl
                  _ ≤ n * 2 ^ (-e).toNat := Nat.mul_le_mul hnPos h2
              exact Nat.not_lt.mpr hge2 hlt2
          by_cases he52 : e ≥ 52
          · have hk0 : k ≥ 0 := by change max (e - 52) (-1074) ≥ 0; omega
            by_cases hcar : q ≥ 2 ^ 53
            · simp only [hcar, decide_true, ite_true] at hposR
              rw [hposR (by omega)]; exact Int.emod_one _
            · simp only [hcar, decide_false, Bool.false_eq_true, ite_false] at hposR
              rw [hposR hk0]; exact Int.emod_one _
          · have hkNeg : k < 0 := by change max (e - 52) (-1074) < 0; omega
            have hkEq : k = e - 52 := by change max (e - 52) (-1074) = e - 52; omega
            have hqExact : q = n * 2 ^ (-k).toNat := by
              have hnotKge : ¬ (k ≥ 0) := by omega
              have h0gt1 : ¬ (0 > 1) := by decide
              have h0eq1 : (0 == 1) = false := by decide
              unfold q JuliaLean.Promotion.Fl.roundQuotient
              dsimp only
              simp only [scaled, hnotKge, ite_false, Nat.div_one, Nat.mod_one,
                Nat.mul_zero, h0gt1, h0eq1, decide_false, Bool.false_and, Bool.or_self,
                Bool.false_eq_true]
            have hqLt53 : q < 2 ^ 53 := by
              rw [hqExact]
              have hlt := (hePos heGe0).2
              have hek : e.toNat + 1 + (-k).toNat = 53 := by omega
              calc n * 2 ^ (-k).toNat < 1 * 2 ^ (e.toNat + 1) * 2 ^ (-k).toNat :=
                    Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
                _ = 2 ^ (e.toNat + 1 + (-k).toNat) := by rw [Nat.one_mul, ← Nat.pow_add]
                _ = 2 ^ 53 := by rw [hek]
            have hnotCar : ¬ (q ≥ 2 ^ 53) := by omega
            simp only [hnotCar, decide_false, Bool.false_eq_true, ite_false] at hnegR
            rw [hnegR hkNeg, hqExact, Int.natCast_mul]
            exact Int.mul_emod_left _ _

private theorem fl_eq_zero_of_sign_mag {f : JuliaLean.Promotion.Fmt}
    (x : JuliaLean.Promotion.Fl f) (hs : x.signbit = false) (hm : x.magnitude = 0) :
    x = JuliaLean.Promotion.Fl.zero false := by
  cases x with
  | mk b =>
    cases b with
    | mk val hlt =>
      unfold JuliaLean.Promotion.Fl.signbit JuliaLean.Promotion.Fl.toBits at hs
      unfold JuliaLean.Promotion.Fl.magnitude JuliaLean.Promotion.Fl.toBits at hm
      simp only [decide_eq_false_iff_not] at hs
      have hlt' : val < 2 ^ (f.eb + f.sb) := by omega
      rw [Nat.mod_eq_of_lt hlt'] at hm
      subst hm
      rfl

private theorem fl_isnan_of_isfinite {f : JuliaLean.Promotion.Fmt} (x : JuliaLean.Promotion.Fl f)
    (hfin : x.isfinite = true) : x.isnan = false := by
  unfold JuliaLean.Promotion.Fl.isnan
  unfold JuliaLean.Promotion.Fl.isfinite at hfin
  have hne : x.expField ≠ f.emax := by simpa [bne_iff_ne] using hfin
  rw [beq_false_of_ne hne]; rfl

private theorem fl_isinf_of_isfinite {f : JuliaLean.Promotion.Fmt} (x : JuliaLean.Promotion.Fl f)
    (hfin : x.isfinite = true) : x.isinf = false := by
  unfold JuliaLean.Promotion.Fl.isinf
  unfold JuliaLean.Promotion.Fl.isfinite at hfin
  have hne : x.expField ≠ f.emax := by simpa [bne_iff_ne] using hfin
  rw [beq_false_of_ne hne]; rfl

theorem sizehint_ok (s : Raw) :
    ∃ hint : Index,
      JuliaLean.base.float.intOfFloat .i64
        (JuliaLean.base.float.round_Down_llvm
          (JuliaLean.base.float.mul_float (JuliaLean.Promotion.Fl.ofBits 0x3FF3333333333333)
            (JuliaLean.base.float.floatOfInt .f64
              (JuliaLean.base.strings.string.stringNcodeunits s)))) = .ok hint := by
  have hsmall := s.small
  have hn := stringNcodeunits_val s
  let y : JuliaLean.base.float.FV .f64 :=
    JuliaLean.Promotion.Fl.roundRat (s.bytes.length : Int) 1 false
  have hyEq : JuliaLean.base.float.floatOfInt .f64
      (JuliaLean.base.strings.string.stringNcodeunits s) = y := by
    change JuliaLean.base.float.float_BitSigned64 .f64 (JuliaLean.base.strings.string.stringNcodeunits s) = y
    unfold JuliaLean.base.float.float_BitSigned64 JuliaLean.base.float.sitofp
      JuliaLean.C.jlSitofp JuliaLean.Promotion.Fl.ofInt
    rw [JuliaLean.Proofs.base.int.fromJInt_toInt (JuliaLean.base.strings.string.stringNcodeunits s) rfl, hn]
  obtain ⟨hySign, hyFin, hyExp, hyR1, hyR2, hyBound, _⟩ :=
    roundRat_double_bound s.bytes.length 1 (2 ^ 62) (by decide) (Or.inl rfl) (by omega)
  have hySign' : y.signbit = false := hySign
  have hyFin' : y.isfinite = true := hyFin
  have hyR1' : 0 ≤ y.toRat.1 := hyR1
  have hyR2' : 0 < y.toRat.2 := hyR2
  have hyBound' : y.toRat.1 ≤ (2 ^ 62 : Int) * (y.toRat.2 : Int) := hyBound
  let c : JuliaLean.base.float.FV .f64 :=
    JuliaLean.Promotion.Fl.ofBits 0x3FF3333333333333
  have hcNan : c.isnan = false := by decide
  have hcInf : c.isinf = false := by decide
  have hcSign : c.signbit = false := by decide
  have hcRat : c.toRat = (5404319552844595, 2 ^ 52) := by decide
  have hyNan : y.isnan = false := fl_isnan_of_isfinite y hyFin'
  have hyInf : y.isinf = false := fl_isinf_of_isfinite y hyFin'
  let x : JuliaLean.base.float.FV .f64 :=
    JuliaLean.Promotion.Fl.roundRat ((5404319552844595 * y.toRat.1.toNat : Nat) : Int)
      (2 ^ 52 * y.toRat.2) false
  have hxEq : JuliaLean.base.float.mul_float c
      (JuliaLean.base.float.floatOfInt .f64 (JuliaLean.base.strings.string.stringNcodeunits s)) = x := by
    rw [hyEq]
    unfold JuliaLean.base.float.mul_float JuliaLean.C.jlMulFloat
      JuliaLean.C.finishFloat JuliaLean.C.floatMul
    change (if JuliaLean.Promotion.double == JuliaLean.C.bfloat && _ then _ else _) = _
    have hnotBf : (JuliaLean.Promotion.double == JuliaLean.C.bfloat) = false := by decide
    simp only [hnotBf, Bool.false_and, Bool.false_eq_true, ite_false, hcNan, hyNan, hcInf, hyInf,
      hcSign, hySign', Bool.or_self, bne_self_eq_false, hcRat]
    change JuliaLean.Promotion.Fl.roundRat (5404319552844595 * y.toRat.1) (2 ^ 52 * y.toRat.2) false =
      JuliaLean.Promotion.Fl.roundRat ((5404319552844595 * y.toRat.1.toNat : Nat) : Int) (2 ^ 52 * y.toRat.2) false
    have hnum : (5404319552844595 : Int) * y.toRat.1 = ((5404319552844595 * y.toRat.1.toNat : Nat) : Int) := by
      rw [Int.natCast_mul, Int.toNat_of_nonneg hyR1']; rfl
    exact congrArg (fun a => JuliaLean.Promotion.Fl.roundRat a (2 ^ 52 * y.toRat.2) false) hnum
  have hprodBound : 5404319552844595 * y.toRat.1.toNat ≤ 6 * 2 ^ 60 * (2 ^ 52 * y.toRat.2) := by
    have h1 : y.toRat.1.toNat ≤ 2 ^ 62 * y.toRat.2 := by omega
    have h2 : 5404319552844595 * 2 ^ 62 ≤ 6 * 2 ^ 60 * 2 ^ 52 := by decide
    calc 5404319552844595 * y.toRat.1.toNat
        ≤ 5404319552844595 * (2 ^ 62 * y.toRat.2) := Nat.mul_le_mul_left _ h1
      _ = (5404319552844595 * 2 ^ 62) * y.toRat.2 := (Nat.mul_assoc _ _ _).symm
      _ ≤ (6 * 2 ^ 60 * 2 ^ 52) * y.toRat.2 := Nat.mul_le_mul_right _ h2
      _ = 6 * 2 ^ 60 * (2 ^ 52 * y.toRat.2) := Nat.mul_assoc _ _ _
  obtain ⟨hxSign, hxFin, hxExp, hxR1, hxR2, hxBound, _⟩ :=
    roundRat_double_bound (5404319552844595 * y.toRat.1.toNat) (2 ^ 52 * y.toRat.2) (6 * 2 ^ 60)
      (Nat.mul_pos (by decide) hyR2') (Or.inr rfl) hprodBound
  have hxSign' : x.signbit = false := hxSign
  have hxFin' : x.isfinite = true := hxFin
  have hxR1' : 0 ≤ x.toRat.1 := hxR1
  have hxR2' : 0 < x.toRat.2 := hxR2
  have hxBound' : x.toRat.1 ≤ ((6 * 2 ^ 60 : Nat) : Int) * (x.toRat.2 : Int) := hxBound
  let z : JuliaLean.base.float.FV .f64 :=
    JuliaLean.base.float.round_Down_llvm x
  have hzProps : z.signbit = false ∧ z.isfinite = true ∧ z.expField ≤ 1085 ∧ z.isinteger = true := by
    have hnotBf : (JuliaLean.base.float.FTy.f64.fmt == JuliaLean.C.bfloat) = false := by decide
    have hnotHf : (JuliaLean.base.float.FTy.f64.fmt == JuliaLean.Promotion.half) = false := by decide
    have hxNan : x.isnan = false := fl_isnan_of_isfinite x hxFin'
    have hzEq : z = if x.iszero then x
        else JuliaLean.Promotion.Fl.roundRat (x.toRat.1 / (x.toRat.2 : Int)) 1 false := by
      unfold z JuliaLean.base.float.round_Down_llvm JuliaLean.base.float.floor_llvm
        JuliaLean.C.jlFloorLlvm JuliaLean.C.unaryFloat
        JuliaLean.C.finishFloat JuliaLean.C.roundFloat
      simp only [hnotBf, hnotHf, Bool.false_and, Bool.false_eq_true, ite_false, hxNan, hxFin',
        Bool.not_true, Bool.false_or, hxSign', show ((1 : Nat) == 0) = false by decide,
        beq_self_eq_true, ite_true]
    rw [hzEq]
    by_cases hxz : x.iszero = true
    · simp only [hxz, ite_true]
      have hmag0 : x.magnitude = 0 := by simpa [JuliaLean.Promotion.Fl.iszero] using hxz
      have hxeq0 : x = JuliaLean.Promotion.Fl.zero false := fl_eq_zero_of_sign_mag x hxSign' hmag0
      rw [hxeq0]
      obtain ⟨h1, h2, h3, _, _, _, h7⟩ := fl_zero_props
      exact ⟨h1, h2, h3, h7⟩
    · simp only [hxz, ite_false]
      have hdivNonneg : 0 ≤ x.toRat.1 / (x.toRat.2 : Int) := Int.ediv_nonneg hxR1' (by omega)
      have hdivBound : (x.toRat.1 / (x.toRat.2 : Int)).toNat ≤ 6 * 2 ^ 60 * 1 := by
        have hdm := Int.mul_ediv_add_emod x.toRat.1 (x.toRat.2 : Int)
        have hmod := Int.emod_nonneg x.toRat.1 (by omega : (x.toRat.2 : Int) ≠ 0)
        have h1 : x.toRat.1 / (x.toRat.2 : Int) ≤ 6 * 2 ^ 60 :=
          Classical.byContradiction fun hgt => by
            have hmul : (x.toRat.2 : Int) * (6 * 2 ^ 60 + 1) ≤ (x.toRat.2 : Int) * (x.toRat.1 / (x.toRat.2 : Int)) :=
              Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            have hmul2 : (x.toRat.2 : Int) * (6 * 2 ^ 60 + 1) = (6 * 2 ^ 60 : Int) * (x.toRat.2 : Int) + (x.toRat.2 : Int) := by
              rw [Int.mul_add, Int.mul_one, Int.mul_comm]
            omega
        omega
      have hcast : ((x.toRat.1 / (x.toRat.2 : Int)).toNat : Int) = x.toRat.1 / (x.toRat.2 : Int) :=
        Int.toNat_of_nonneg hdivNonneg
      rw [← hcast]
      obtain ⟨h1, h2, h3, _, _, _, h7⟩ :=
        roundRat_double_bound (x.toRat.1 / (x.toRat.2 : Int)).toNat 1 (6 * 2 ^ 60)
          (by decide) (Or.inr rfl) hdivBound
      exact ⟨h1, h2, h3, h7 rfl⟩
  change ∃ hint, JuliaLean.base.float.intOfFloat .i64
    (JuliaLean.base.float.round_Down_llvm
      (JuliaLean.base.float.mul_float c
        (JuliaLean.base.float.floatOfInt .f64 (JuliaLean.base.strings.string.stringNcodeunits s)))) = .ok hint
  rw [hxEq]
  obtain ⟨hzSign, hzFin, hzExp, hzInt⟩ := hzProps
  have hzNan : z.isnan = false := fl_isnan_of_isfinite z hzFin
  have hzBitsLt : z.toBits < 0x43E0000000000000 := by
    unfold JuliaLean.Promotion.Fl.signbit at hzSign
    unfold JuliaLean.Promotion.Fl.expField at hzExp
    simp only [decide_eq_false_iff_not] at hzSign
    have hlt63 : z.toBits < 2 ^ 63 := by
      change ¬ (z.toBits ≥ 2 ^ (11 + 52)) at hzSign; omega
    have hdivLt : z.toBits / 2 ^ 52 < 2048 := by
      have : z.toBits < 2048 * 2 ^ 52 := Nat.lt_of_lt_of_eq hlt63 (by decide)
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr this
    have hdivLe : z.toBits / 2 ^ 52 ≤ 1085 := by
      change z.toBits / 2 ^ 52 % 2 ^ 11 ≤ 1085 at hzExp
      rwa [Nat.mod_eq_of_lt hdivLt] at hzExp
    have : z.toBits < 1086 * 2 ^ 52 := by
      have hdm := Nat.div_add_mod z.toBits (2 ^ 52)
      have hmod := Nat.mod_lt z.toBits (by decide : 0 < 2 ^ 52)
      have := Nat.mul_le_mul_right (2 ^ 52) hdivLe
      omega
    exact Nat.lt_of_lt_of_eq this (by decide)
  have hloEq : JuliaLean.base.float.floatOfInt .f64 (JuliaLean.base.int.typemin .i64) =
      JuliaLean.Promotion.Fl.ofBits 0xC3E0000000000000 := by decide
  have hhiEq : JuliaLean.base.float.floatOfInt .f64 (JuliaLean.base.int.typemax .i64) =
      JuliaLean.Promotion.Fl.ofBits 0x43E0000000000000 := by decide
  have hleLo : JuliaLean.base.float.le_IEEEFloat
      (JuliaLean.base.float.floatOfInt .f64 (JuliaLean.base.int.typemin .i64)) z = true := by
    rw [hloEq]
    unfold JuliaLean.base.float.le_IEEEFloat JuliaLean.base.float.le_float
      JuliaLean.C.jlLeFloat JuliaLean.Promotion.Fl.le
      JuliaLean.Promotion.Fl.lt
    have h1 : (JuliaLean.Promotion.Fl.ofBits (f := JuliaLean.base.float.FTy.f64.fmt) 0xC3E0000000000000).isnan = false := by decide
    have h2 : (JuliaLean.Promotion.Fl.ofBits (f := JuliaLean.base.float.FTy.f64.fmt) 0xC3E0000000000000).iszero = false := by decide
    have h3 : (JuliaLean.Promotion.Fl.ofBits (f := JuliaLean.base.float.FTy.f64.fmt) 0xC3E0000000000000).signbit = true := by decide
    simp [h1, h2, h3, hzNan, hzSign]
  have hltHi : JuliaLean.base.float.lt_IEEEFloat z
      (JuliaLean.base.float.floatOfInt .f64 (JuliaLean.base.int.typemax .i64)) = true := by
    rw [hhiEq]
    unfold JuliaLean.base.float.lt_IEEEFloat JuliaLean.base.float.lt_float
      JuliaLean.C.jlLtFloat JuliaLean.Promotion.Fl.lt
    have h1 : (JuliaLean.Promotion.Fl.ofBits (f := JuliaLean.base.float.FTy.f64.fmt) 0x43E0000000000000).isnan = false := by decide
    have h2 : (JuliaLean.Promotion.Fl.ofBits (f := JuliaLean.base.float.FTy.f64.fmt) 0x43E0000000000000).iszero = false := by decide
    have h3 : (JuliaLean.Promotion.Fl.ofBits (f := JuliaLean.base.float.FTy.f64.fmt) 0x43E0000000000000).signbit = false := by decide
    have h4 : (JuliaLean.Promotion.Fl.ofBits (f := JuliaLean.base.float.FTy.f64.fmt) 0x43E0000000000000).toBits = 0x43E0000000000000 := by decide
    simp [h1, h2, h3, h4, hzNan, hzSign, hzBitsLt]
  refine ⟨JuliaLean.base.float.unsafe_trunc .i64 z, ?_⟩
  change JuliaLean.base.float.intOfFloat_large .i64 z = _
  unfold JuliaLean.base.float.intOfFloat_large JuliaLean.base.float.isinteger_callee
  simp [hleLo, hltHi, hzInt]

/-! ## `whileLoop`, `freePatReplacer`, and `tuple.getindexInt` utilities -/

theorem whileLoop_eq_inl {S A E : Type} (step : S → Except E (Sum A S))
    {st : S} {a : A} (h : step st = .ok (.inl a)) :
    whileLoop step st = some (.ok a) := by
  rw [whileLoop]; simp [h]

theorem whileLoop_eq_inr {S A E : Type} (step : S → Except E (Sum A S))
    {st st' : S} (h : step st = .ok (.inr st')) :
    whileLoop step st = whileLoop step st' := by
  rw [whileLoop]; simp [h]

theorem whileLoop_eq_err {S A E : Type} (step : S → Except E (Sum A S))
    {st : S} {e : E} (h : step st = .error e) :
    whileLoop step st = some (.error e) := by
  rw [whileLoop]; simp [h]

theorem freePatReplacer_mapM {Q E : Type} (ps : List Q) :
    (ps.mapM (fun pattern => pure (freePatReplacer pattern)) : Except E (List Unit)) =
      .ok (ps.map fun _ => ()) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.mapM_cons, ih]
    rfl

theorem tuple_getindexInt_ok {α : Type} (xs : List α) (x : Nat) (v : α)
    (hx : xs[x]? = some v) (hlt : xs.length < 2 ^ 63) :
    JuliaLean.base.tuple.getindexInt xs (int ((x + 1 : Nat) : Int)) = .ok v := by
  have hxlt : x < xs.length := (List.getElem?_eq_some_iff.mp hx).1
  have hval : (int ((x + 1 : Nat) : Int)).val = (x : Int) + 1 := by
    rw [int_val_range _ (by omega) (by omega)]; omega
  have hcond : 1 ≤ (x : Int) + 1 ∧ (x : Int) + 1 ≤ (xs.length : Int) := by omega
  unfold JuliaLean.base.tuple.getindexInt JuliaLean.base.tuple.getfield
  rw [hval]
  simp only [hcond, ite_true]
  have hsub : ((x : Int) + 1 - 1).toNat = x := by omega
  rw [hsub, hx]

end JuliaLean.Proofs.base.strings.util.ReplaceHelpers
