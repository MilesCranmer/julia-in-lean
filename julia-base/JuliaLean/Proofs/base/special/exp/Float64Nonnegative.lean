import JuliaLean.Proofs.base.special.exp.Float64Reduction

namespace JuliaLean.Proofs.base.special.exp.Float64Nonnegative

open JuliaLean JuliaLean.Promotion JuliaLean.MathCov
open JuliaLean.MathFuncs (ExpBase)
open JuliaLean.base.special.exp
open JuliaLean.Proofs.RemainingGaps
open Float64Reduction

set_option maxRecDepth 4096

private theorem scale_indices (j : Int) (hlo : -275200 ≤ j) (hhi : j ≤ 262144) :
    let k := j.fdiv 256;
    -1075 ≤ k ∧ k ≤ 1024 ∧ (-261632 ≤ j → -1022 ≤ k) ∧ (k = 1024 → j = 262144) := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide : (0 : Int) ≤ 256)]
  omega

theorem exp64_parts (b : ExpBase) (x : F64) (hn : x.isnan = false)
    (hhi : FP.le (maxExp64 b) x = false) (hlo : FP.lt x (minExp64 b) = false) :
    let y := FP.muladd x (logBo256Inv b) magicRoundConst64
    let n := JInt.wrap .i32 (JuliaLean.base.float.reinterpret_Unsigned_Float64 y).val
    let q := FP.sub y magicRoundConst64
    let r := FP.muladd q (logBo256L b) (FP.muladd q (logBo256U b) x)
    let k := n.val.fdiv 256
    let p := expm1bKernel b r
    let u := (tableUnpack n).1
    let l := (tableUnpack n).2
    let f := FP.muladd u p u
    let s := FP.add (FP.muladd u p l) u;
    -1075 ≤ k ∧ k ≤ 1024 ∧
    (FP.lt x (FP.neg (subnormExp64 b)) = false → -1022 ≤ k) ∧
    Box64 4485585228861014 9000859691630592 f ∧
    Box64 4485585228861014 9000859691630592 s ∧
    (k = 1024 → f.toBits < 0x3ff0000000000000 ∧ s.toBits < 0x3ff0000000000000) := by
  dsimp only
  have ht : FP.lt (maxExp64 b) x = false := (Bool.or_eq_false_iff.mp hhi).1
  obtain ⟨_, _, _, _, hjL, hjU, hjN, _, _⟩ := reduce_index b x hn ht hlo
  obtain ⟨hkL, hkU, hkN, hkTop⟩ := scale_indices _ hjL hjU
  have hp := kernel_box b _ (reduce_residual b x hn ht hlo)
  refine ⟨hkL, hkU, fun h => hkN (hjN h), fast_part_box _ _ hp.1, ordinary_part_box _ _ hp.1, ?_⟩
  intro h
  have hcut := lt_of_not_reverse_le x (maxExp64 b) hn (by cases b <;> decide) hhi
  exact top_parts _ (hkTop h) _ (hp.2 (top_residual b x hn ht hlo hcut (hkTop h)))

theorem inside_band (b : ExpBase) (x : F64) (hn : x.isnan = false)
    (hb : FP.le (FP.abs x) (subnormExp64 b) = true) :
    FP.le (maxExp64 b) x = false ∧ FP.lt x (FP.neg (subnormExp64 b)) = false := by
  let y := subnormExp64 b
  let t := FP.neg y
  let m := maxExp64 b
  have hy : y.signbit = false ∧ y.isnan = false ∧ y.iszero = false := by cases b <;> decide
  have ht : t.signbit = true ∧ t.isnan = false ∧ t.iszero = false ∧
      t.toBits = y.toBits + 0x8000000000000000 := by cases b <;> decide
  have hm : m.signbit = false ∧ m.isnan = false ∧ m.iszero = false ∧
      y.toBits < m.toBits ∧ m.toBits < 0x8000000000000000 := by cases b <;> decide
  have ha : (FP.abs x).toBits = x.toBits % 0x8000000000000000 := by
    change (x.toBits % 0x8000000000000000) % 0x10000000000000000 = _
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  have hs : (FP.abs x).signbit = false := by
    change decide (0x8000000000000000 ≤ (FP.abs x).toBits) = false
    rw [ha]
    exact decide_eq_false (Nat.not_le_of_gt (Nat.mod_lt _ (by decide)))
  have hmag : (FP.abs x).toBits ≤ y.toBits := by
    change Fl.le (FP.abs x) y = true at hb
    cases hna : (FP.abs x).isnan <;> simp [Fl.le, Fl.lt, Fl.eq, hs, hy.1, hy.2.1, hy.2.2, hna] at hb
    omega
  rw [ha] at hmag
  have hw : x.toBits < 0x10000000000000000 := x.bits.isLt
  change Fl.le m x = false ∧ Fl.lt x t = false
  cases hx : x.signbit
  · have hxs : x.toBits < 0x8000000000000000 := Nat.lt_of_not_ge (of_decide_eq_false hx)
    have hlt : x.toBits < m.toBits := by omega
    exact ⟨by simp [Fl.le, Fl.lt, Fl.eq, hm.1, hm.2.1, hm.2.2.1, hx, hn,
      Nat.not_lt_of_ge (Nat.le_of_lt hlt), (Nat.ne_of_lt hlt).symm],
      by simp [Fl.lt, hx, hn, ht.1, ht.2.1, ht.2.2.1]⟩
  · have hxs : 0x8000000000000000 ≤ x.toBits := of_decide_eq_true hx
    have hlt : m.toBits < x.toBits := by omega
    have hle : x.toBits ≤ t.toBits := by omega
    exact ⟨by simp [Fl.le, Fl.lt, Fl.eq, hm.1, hm.2.1, hm.2.2.1, hx, hn, Nat.ne_of_lt hlt],
      by simp [Fl.lt, hx, hn, ht.1, ht.2.1, ht.2.2.1, Nat.not_lt_of_ge hle]⟩

theorem expImplFast64_nonnegative (b : ExpBase) (x : F64) (hn : x.isnan = false) :
    (expImplFast64 x b).isnan = false ∧ (expImplFast64 x b).signbit = false := by
  by_cases hhi : FP.le (maxExp64 b) x = true
  · simp only [expImplFast64, hhi, ite_true]
    decide
  by_cases hlo : FP.le x (FP.neg (subnormExp64 b)) = true
  · simp only [expImplFast64, ite_eq_right hhi, hlo, ite_true]
    decide
  have hnlt : FP.lt x (FP.neg (subnormExp64 b)) = false :=
    (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hlo)).1
  obtain ⟨_, hkU, hkN, hf, _, ht⟩ :=
    exp64_parts b x hn (Bool.eq_false_iff.mpr hhi) (fast_min_cut b x hn hnlt)
  simp only [expImplFast64, ite_eq_right hhi, ite_eq_right hlo]
  exact packed_shape _ _ hf (hkN hnlt) hkU (fun h => (ht h).1)

private theorem scale_lower (k : Int) (h : ¬ k ≤ -53) : -1022 ≤ k := by omega

theorem expImpl64_nonnegative (b : ExpBase) (x : F64) (hn : x.isnan = false) :
    (expImpl64 x b).isnan = false ∧ (expImpl64 x b).signbit = false := by
  by_cases hb : FP.le (FP.abs x) (subnormExp64 b) = true
  · obtain ⟨hhi, hnlt⟩ := inside_band b x hn hb
    obtain ⟨_, hkU, hkN, _, hs, ht⟩ := exp64_parts b x hn hhi (fast_min_cut b x hn hnlt)
    simp only [expImpl64, hb, Bool.not_true, Bool.false_eq_true, ite_false]
    exact packed_shape _ _ hs (hkN hnlt) hkU (fun h => (ht h).2)
  have hf : FP.le (FP.abs x) (subnormExp64 b) = false := Bool.eq_false_iff.mpr hb
  by_cases hhi : FP.le (maxExp64 b) x = true
  · simp only [expImpl64, hf, Bool.not_false, ite_true, FP.isnan, hn, Bool.false_eq_true, ite_false, hhi]
    decide
  by_cases hlo : FP.le x (minExp64 b) = true
  · simp only [expImpl64, hf, Bool.not_false, ite_true, FP.isnan, hn, Bool.false_eq_true, ite_false,
      ite_eq_right hhi, hlo]
    decide
  have hmin : FP.lt x (minExp64 b) = false :=
    (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hlo)).1
  obtain ⟨hkL, hkU, _, _, hs, ht⟩ := exp64_parts b x hn (Bool.eq_false_iff.mpr hhi) hmin
  simp only [expImpl64, hf, Bool.not_false, ite_true, FP.isnan, hn, Bool.false_eq_true, ite_false,
    ite_eq_right hhi, ite_eq_right hlo]
  split
  · rename_i h
    exact subnormal_shape _ _ hs hkL h
  · rename_i h
    exact packed_shape _ _ hs (scale_lower _ h) hkU (fun h => (ht h).2)

end JuliaLean.Proofs.base.special.exp.Float64Nonnegative
