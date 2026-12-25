import JuliaLean.Proofs.base.intfuncs

namespace JuliaLean.Proofs.base.intfuncs.holdRestated

open JuliaLean JuliaLean.base.intfuncs
open JuliaLean.Derived.Topic4.Group12 (decimalRepeatFixed decimalRepeatSucc)
open JuliaLean.Derived.Topic4.Group12.PositiveCountWork (pow_mono)

private theorem smallLit_val (v : Int) (h₀ : 0 ≤ v) (h₁ : v ≤ 9223372036854775807) :
    (JuliaLean.base.int.lit .i64 v).val = v :=
  JuliaLean.Proofs.base.int.lit_of_fits ⟨Int.le_trans (by decide) h₀, h₁⟩

private theorem addOne_lit (d : Nat) (hd : (d : Int) ≤ 9223372036854775807) :
    JuliaLean.base.int.add (JuliaLean.base.int.lit .i64 d) (JuliaLean.base.int.lit .i64 1) =
      JuliaLean.base.int.lit .i64 ((d : Int) + 1) := by
  apply Subtype.ext
  change (JuliaLean.base.int.add_int _ _).val = _
  rw [JuliaLean.Proofs.base.int.add_int_val, smallLit_val _ (Int.natCast_nonneg _) hd]
  rfl

private theorem div_bounds {b n : Int} {k : Nat} (hb : 1 < b) (hk : 0 < k)
    (hlo : b ^ k ≤ n) (hhi : n < b ^ (k + 1)) :
    b ^ (k - 1) ≤ n / b ∧ n / b < b ^ ((k - 1) + 1) := by
  have hpos : 0 < b := by omega
  have hs : k - 1 + 1 = k := by omega
  constructor
  · rw [Int.le_ediv_iff_mul_le hpos, ← Int.pow_succ]
    simpa only [Nat.succ_eq_add_one, hs] using hlo
  · rw [hs, Int.ediv_lt_iff_lt_mul hpos, ← Int.pow_succ]
    exact hhi

open JuliaLean.Proofs.base.int (add_int_val mul_int_val lit_val) in
private theorem smallCountFold (base : JInt64) (q : Int) (k d : Nat)
    (hb : 1 < base.val) (hpow : base.val ^ k ≤ 9223372036854775807)
    (hcount : (d : Int) + k + 1 ≤ 9223372036854775807)
    (hl : 0 < k → base.val ^ (k - 1) ≤ q) (hu : q < base.val ^ k)
    (i : Nat) (hi : i ≤ k) (fuel : List Nat) (hf : k - i ≤ fuel.length) :
    let step := fun (s : JInt64 × JInt64) => if s.1.val ≤ q then
      (JuliaLean.base.int.mul s.1 base, JuliaLean.base.int.add s.2 (JuliaLean.base.int.lit .i64 1))
      else s
    fuel.foldl (fun s _ => step s)
      (JuliaLean.base.int.lit .i64 (base.val ^ i), JuliaLean.base.int.lit .i64 (d + i + 1)) =
      (JuliaLean.base.int.lit .i64 (base.val ^ k), JuliaLean.base.int.lit .i64 (d + k + 1)) := by
  let step := fun (s : JInt64 × JInt64) => if s.1.val ≤ q then
    (JuliaLean.base.int.mul s.1 base, JuliaLean.base.int.add s.2 (JuliaLean.base.int.lit .i64 1))
    else s
  change fuel.foldl (fun s _ => step s) _ = _
  have hvalue (j : Nat) (hj : j ≤ k) :
      (JuliaLean.base.int.lit .i64 (base.val ^ j)).val = base.val ^ j :=
    smallLit_val _ (Int.pow_nonneg (by omega)) (Int.le_trans (pow_mono hb hj) hpow)
  induction fuel generalizing i with
  | nil =>
    have he : i = k := by simp only [List.length_nil] at hf; omega
    subst i
    rfl
  | cons _ fuel ih =>
    rw [List.foldl_cons]
    by_cases h : i = k
    · subst i
      have hstep : step (JuliaLean.base.int.lit .i64 (base.val ^ k),
          JuliaLean.base.int.lit .i64 (d + k + 1)) =
          (JuliaLean.base.int.lit .i64 (base.val ^ k), JuliaLean.base.int.lit .i64 (d + k + 1)) := by
        dsimp only [step]
        rw [hvalue k (Nat.le_refl _), if_neg (Int.not_le.mpr hu)]
      rw [hstep]
      exact ih k (Nat.le_refl _) (by omega)
    · have hj : i + 1 ≤ k := by omega
      have hq := Int.le_trans (pow_mono hb (show i ≤ k - 1 by omega)) (hl (by omega))
      have hstep : step (JuliaLean.base.int.lit .i64 (base.val ^ i),
          JuliaLean.base.int.lit .i64 (d + i + 1)) =
          (JuliaLean.base.int.lit .i64 (base.val ^ (i + 1)),
            JuliaLean.base.int.lit .i64 (d + (i + 1 : Nat) + 1)) := by
        dsimp only [step]
        rw [hvalue i hi, if_pos hq]
        apply Prod.ext
        · apply Subtype.ext
          change (JuliaLean.base.int.mul_int _ _).val = _
          rw [mul_int_val, hvalue i hi, Int.pow_succ]
          rfl
        · apply Subtype.ext
          change (JuliaLean.base.int.add_int _ _).val = _
          rw [add_int_val, smallLit_val _ (by omega) (by omega),
            show (JuliaLean.base.int.lit .i64 1).val = 1 from rfl, lit_val,
            Int.natCast_add, Int.natCast_one]
          apply congrArg (wrapInt .i64)
          omega
      rw [hstep]
      exact ih (i + 1) hj (by simp only [List.length_cons] at hf; omega)

private def positiveReduceStep {U : Type} (value : U → Int) (divide : U → JInt64 → Jl U)
    (base : JInt64) (s : U × JInt64) : Jl (U × JInt64) := do
  if value s.1 > IntTy.max .i64 then
    pure (← divide s.1 base, JuliaLean.base.int.add s.2 (JuliaLean.base.int.lit .i64 1))
  else pure s

private theorem positiveReduce {U : Type} (value : U → Int) (divide : U → JInt64 → Jl U)
    (base : JInt64) (hb : 1 < base.val)
    (hdiv : ∀ y, 0 ≤ value y → ∃ q, divide y base = .ok q ∧ value q = value y / base.val)
    (x : U) (k d fuel : Nat) (hn : 0 < value x)
    (hlo : base.val ^ k ≤ value x) (hhi : value x < base.val ^ (k + 1))
    (hf : k ≤ fuel) (hcount : (d : Int) + k + 1 ≤ 9223372036854775807) :
    ∃ z : U, ∃ j e : Nat, 0 < value z ∧ value z ≤ 9223372036854775807 ∧
      base.val ^ j ≤ value z ∧ value z < base.val ^ (j + 1) ∧ e + j = d + k ∧
      repeatM fuel (positiveReduceStep value divide base) (x, JuliaLean.base.int.lit .i64 d) =
        .ok (z, JuliaLean.base.int.lit .i64 e) := by
  by_cases h : value x ≤ 9223372036854775807
  · refine ⟨x, k, d, hn, h, hlo, hhi, rfl, ?_⟩
    apply decimalRepeatFixed
    exact if_neg (Int.not_lt.mpr h)
  · have hbmax : base.val ≤ 9223372036854775807 := base.property.2
    have hk : 0 < k := by
      by_cases he : k = 0
      · subst k
        simp only [Nat.zero_add, Int.pow_one] at hhi
        omega
      · omega
    obtain ⟨q, he, hq⟩ := hdiv x (Int.le_of_lt hn)
    obtain ⟨hql, hqu⟩ := div_bounds hb hk hlo hhi
    rw [← hq] at hql hqu
    have hqpos : 0 < value q := Int.lt_of_lt_of_le (Int.pow_pos (by omega)) hql
    have hd : (d : Int) ≤ 9223372036854775807 := by omega
    have hstep : positiveReduceStep value divide base (x, JuliaLean.base.int.lit .i64 d) =
        .ok (q, JuliaLean.base.int.lit .i64 (d + 1 : Nat)) := by
      simp only [positiveReduceStep, dif_neg, show value x > IntTy.max .i64 from Int.lt_of_not_ge h,
        ite_true, he, Bind.bind, Except.bind, Pure.pure, Except.pure, addOne_lit d hd,
        Int.natCast_add, Int.natCast_one]
    obtain ⟨z, j, e, hz, hmax, hzlo, hzhi, hsum, hrun⟩ :=
      positiveReduce value divide base hb hdiv q (k - 1) (d + 1) (fuel - 1)
        hqpos hql hqu (by omega) (by omega)
    refine ⟨z, j, e, hz, hmax, hzlo, hzhi, by omega, ?_⟩
    rw [show fuel = (fuel - 1) + 1 by omega, decimalRepeatSucc, hstep]
    exact hrun
termination_by k
decreasing_by omega

private theorem floorPower_below {b n : Int} (hn : 0 < n) (limit : Nat)
    (hhi : n < b ^ (limit + 1)) : ∃ k, k ≤ limit ∧ b ^ k ≤ n ∧ n < b ^ (k + 1) := by
  induction limit with
  | zero => exact ⟨0, Nat.le_refl _, by simpa only [Int.pow_zero] using (show 1 ≤ n by omega), hhi⟩
  | succ i ih =>
    by_cases h : n < b ^ (i + 1)
    · obtain ⟨k, hk, hl, hu⟩ := ih h
      exact ⟨k, Nat.le_succ_of_le hk, hl, hu⟩
    · exact ⟨i + 1, Nat.le_refl _, Int.le_of_not_gt h, hhi⟩

private theorem less_pow_of_base {b : Int} (hb : 1 < b) (k : Nat) :
    (k : Int) < b ^ k := by
  have hcast : (b.toNat : Int) = b := Int.toNat_of_nonneg (by omega)
  have hb' : 2 ≤ b.toNat := by omega
  have h := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n := k)) (Nat.pow_le_pow_left hb' k)
  have h' := Int.ofNat_lt.mpr h
  rw [Int.natCast_pow, hcast] at h'
  exact h'

private theorem positiveReduce_finish {U : Type} (value : U → Int) (divide : U → JInt64 → Jl U)
    (base : JInt64) (hb : 1 < base.val)
    (hdiv : ∀ y, 0 ≤ value y → ∃ q, divide y base = .ok q ∧ value q = value y / base.val)
    (x : U) (k : Nat) (hn : 0 < value x)
    (hlo : base.val ^ k ≤ value x) (hhi : value x < base.val ^ (k + 1))
    (hcount : (k : Int) + 1 ≤ 9223372036854775807) :
    (do
      let (y, d) ← repeatM ((value x).natAbs + 1) (positiveReduceStep value divide base)
        (x, JuliaLean.base.int.lit .i64 0)
      let y ← divide y base
      let d := JuliaLean.base.int.add d (JuliaLean.base.int.lit .i64 1)
      let step := fun (s : JInt64 × JInt64) => if s.1.val ≤ value y then
        (JuliaLean.base.int.mul s.1 base, JuliaLean.base.int.add s.2 (JuliaLean.base.int.lit .i64 1))
        else s
      pure ((List.range ((value y).natAbs + 1)).foldl (fun s _ => step s)
        (JuliaLean.base.int.lit .i64 1, d)).2) = .ok (JuliaLean.base.int.lit .i64 ((k : Int) + 1)) := by
  have hpow := less_pow_of_base hb k
  obtain ⟨z, j, d, hz, hzmax, hzl, hzh, hsum, hrun⟩ :=
    positiveReduce value divide base hb hdiv x k 0 ((value x).natAbs + 1) hn hlo hhi
      (by omega) (by simpa only [Int.natCast_zero, Int.zero_add] using hcount)
  obtain ⟨q, hqrun, hq⟩ := hdiv z (Int.le_of_lt hz)
  have hqhi : value q < base.val ^ j := by
    rw [hq, Int.ediv_lt_iff_lt_mul (by omega : 0 < base.val), ← Int.pow_succ]
    exact hzh
  have hqlo : 0 < j → base.val ^ (j - 1) ≤ value q := by
    intro hj
    rw [hq]
    exact (div_bounds hb hj hzl hzh).1
  have hqfuel : j ≤ (value q).natAbs + 1 := by
    by_cases jpos : 0 < j
    · have hp := less_pow_of_base hb (j - 1)
      have hl := hqlo jpos
      omega
    · omega
  have he : (d : Int) + j + 1 = (k : Int) + 1 := by omega
  have hd : (d : Int) ≤ 9223372036854775807 := by omega
  have hf := smallCountFold base (value q) j d hb (Int.le_trans hzl hzmax)
    (he.symm ▸ hcount) hqlo hqhi 0 (Nat.zero_le _) (List.range ((value q).natAbs + 1))
    (by simpa only [Nat.sub_zero, List.length_range] using hqfuel)
  simp only [Int.natCast_zero] at hrun
  simp only [hrun, hqrun, Bind.bind, Except.bind, addOne_lit d hd, Pure.pure, Except.pure]
  simp only [Int.natCast_zero, Int.add_zero, Int.pow_zero] at hf
  rw [hf, he]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
open JuliaLean.Derived.Topic4.Group12.PositiveCountWork (padded_of_bounds) in
theorem positiveGeneric_count {I B U : Type}
    (value : I → Int) (toInt : B → Jl JInt64)
    (abs : I → I) (isBit : Bool) (unsigned lift : I → U) (uvalue : U → Int)
    (top zeros bytes : U → Nat) (decimal : U → Jl JInt64) (divide : U → JInt64 → Jl U)
    (ispow2 : JInt64 → Bool) (trailing : JInt64 → Nat)
    (x : I) (b : B) (base : JInt64) (hconv : toInt b = .ok base)
    (hb : 1 < base.val) (hn : value x ≠ 0)
    (hmag : uvalue (if isBit then unsigned (abs x) else lift (abs x)) = (value x).natAbs)
    (hgeneric : isBit = false ∨
      (base.val ≠ 2 ∧ base.val ≠ 8 ∧ base.val ≠ 16 ∧ base.val ≠ 10 ∧ ispow2 base = false))
    (hdiv : ∀ y, 0 ≤ uvalue y → ∃ q, divide y base = .ok q ∧ uvalue q = uvalue y / base.val)
    (limit : Nat) (hl : (value x).natAbs < (2 : Nat) ^ (limit + 1))
    (hlimit : (limit : Int) + 1 ≤ 9223372036854775807) :
    ∃ count, ndigitsPositive value toInt abs isBit unsigned lift uvalue top zeros bytes decimal
      divide ispow2 trailing x b = .ok count ∧ DigitCount (value x) base.val 0 count.val := by
  let u := if isBit then unsigned (abs x) else lift (abs x)
  have hu : 0 < uvalue u := by
    change 0 < uvalue (if isBit then unsigned (abs x) else lift (abs x))
    rw [hmag]
    exact Int.natCast_pos.mpr (Int.natAbs_pos.mpr hn)
  have hhigh : uvalue u < base.val ^ (limit + 1) := by
    have hb' : 2 ≤ base.val.toNat := by omega
    have he : (base.val.toNat : Int) = base.val := Int.toNat_of_nonneg (by omega)
    have hp := Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_left hb' (limit + 1)))
    rw [Int.natCast_pow, he] at hp
    exact hmag.symm ▸ hp
  obtain ⟨k, hk, hkl, hku⟩ := floorPower_below hu limit hhigh
  have hc : (k : Int) + 1 ≤ 9223372036854775807 := by omega
  have hsuccess := positiveReduce_finish uvalue divide base hb hdiv u k hu hkl hku hc
  let count := JuliaLean.base.int.lit .i64 ((k : Int) + 1)
  refine ⟨count, ?_, ?_⟩
  · unfold ndigitsPositive
    simp only [hn, ite_false, hconv, Bind.bind, Except.bind]
    rcases hgeneric with hbit | ⟨h₂, h₈, h₁₆, h₁₀, hpower⟩
    · simp only [hbit, Bool.false_and, Bool.false_eq_true, ite_false]
      unfold positiveReduceStep at hsuccess
      simpa only [u, hbit, Bool.false_eq_true, ite_false, Bind.bind, Except.bind] using hsuccess
    · simp only [h₂, h₈, h₁₆, h₁₀, hpower, decide_false, Bool.and_false, Bool.false_eq_true, ite_false]
      exact hsuccess
  · have hpos := Int.add_nonneg (Int.natCast_nonneg k) (by decide : (0 : Int) ≤ 1)
    have hval : count.val = (k : Int) + 1 := smallLit_val _ hpos hc
    rw [hval]
    have h' : uvalue u = ((value x).natAbs : Int) := hmag
    have hh : ((value x).natAbs : Int) < base.val ^ (k + 1) := h' ▸ hku
    have hl : base.val ^ k ≤ ((value x).natAbs : Int) := h' ▸ hkl
    have h := padded_of_bounds (value x) base.val 0 (k + 1) hb hn (Nat.succ_pos k)
      hh (by simpa only [Nat.add_sub_cancel] using hl)
    simpa only [Int.natCast_add, Int.natCast_one, Int.max_eq_right hpos] using h

open approvedLayer3.Concrete (bigPositive bigNdigits bigZero) in
open JuliaLean.Derived.Topic4.Group12.PositiveCountWork (zero_count pad_count) in
theorem positiveBig_count (decimal : Int → Jl JInt64) (n base : Int)
    (hrep : BigIntRepresentable n) (hb : 2 ≤ base) (hbmax : base ≤ 62) :
    ∃ count, bigPositive decimal n base = .ok count ∧ DigitCount n base 0 count.val := by
  by_cases hn : n = 0
  · subst n
    refine ⟨JuliaLean.base.int.lit .i64 0, rfl, ?_⟩
    change DigitCount 0 base 0 0
    simpa only [Int.max_self] using zero_count base 0 (by omega)
  · obtain ⟨limbs, hl, hmag⟩ := hrep
    let b := JuliaLean.base.int.lit .i64 base
    have hv : b.val = base := smallLit_val _ (by omega) (by omega)
    have hc : JInt.convert IntTy.i64.name .i64 base = .ok b := by
      unfold JInt.convert
      rw [dif_pos (show IntTy.i64.min ≤ base ∧ base ≤ IntTy.i64.max from
        ⟨by change -9223372036854775808 ≤ base; omega,
        by change base ≤ 9223372036854775807; omega⟩)]
      apply congrArg Except.ok
      apply Subtype.ext
      exact hv.symm
    have hd (y : Int) (hy : 0 ≤ y) :
        ∃ q : Int, bigOps.div y b.val = .ok q ∧ q = y / b.val := by
      refine ⟨y / b.val, ?_, rfl⟩
      simp only [bigOps, hv, show base ≠ 0 by omega, ite_false,
        Int.tdiv_eq_ediv_of_nonneg hy, Pure.pure, Except.pure]
    have hbound : n.natAbs < 2 ^ (64 * limbs + 1) :=
      Nat.lt_of_lt_of_le hmag (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    obtain ⟨count, hcall, hcount⟩ :=
      positiveGeneric_count id (JInt.convert IntTy.i64.name .i64) bigOps.abs false id id id
        (fun n => n.natAbs.log2 + 1) (fun _ => 0) (fun _ => 0) decimal
        (fun n b => bigOps.div n b.val) ispow2Bits
        (fun b => (JuliaLean.base.int.cttz_int b).val.toNat) n base b
        hc (by rw [hv]; omega) hn rfl (Or.inl rfl) hd (64 * limbs) hbound (by omega)
    exact ⟨count, hcall, by rwa [hv] at hcount⟩

open approvedLayer3.Concrete (bigPositive bigNdigits bigZero) in
open JuliaLean.Derived.Topic4.Group12.PositiveCountWork (pad_count) in
theorem paddedPositiveBig_count (decimal : Int → Jl JInt64) (n base pad : Int)
    (hrep : BigIntRepresentable n) (hb : 2 ≤ base) (hbmax : base ≤ 62) :
    ∃ count, bigNdigits decimal n base pad = .ok count ∧ DigitCount n base pad count := by
  obtain ⟨d, hr, hc⟩ := positiveBig_count decimal n base hrep hb hbmax
  refine ⟨max pad d.val, ?_, pad_count (by omega) hc pad⟩
  simp only [bigNdigits, ndigits, bigZero, ndigitsZero, id,
    show ¬ base < -1 by omega, show base > 1 by omega, ite_false, ite_true,
    hr, Bind.bind, Except.bind, Pure.pure, Except.pure]

open JuliaLean.Proofs.base.int (pattern pattern_fromJInt toJInt_ofNat_val) in
private theorem leadingZeroComplement {t : IntTy} (u : JInt t) (hu : t.signed = false)
    (hu0 : u.val ≠ 0) :
    (JuliaLean.base.int.ctlz_int u).val.toNat + topBit u = t.bits := by
  have hp : pattern u = u.val.natAbs := by
    rw [JuliaLean.Proofs.base.int.pattern_of_unsigned hu]
    have h := JuliaLean.Proofs.base.int.nonneg_of_unsigned hu u
    omega
  have hn : pattern u ≠ 0 := by rw [hp]; omega
  have hlog := JuliaLean.Proofs.base.int.log2_lt_bits u hn
  have hz : (JuliaLean.base.int.ctlz_int u).val = (t.bits - (pattern u).log2 - 1 : Nat) := by
    unfold JuliaLean.base.int.ctlz_int JuliaLean.C.jlCtlzInt
    rw [← pattern_fromJInt]
    simp only [beq_iff_eq, hn, ite_false, toJInt_ofNat_val]
    apply wrapInt_of_inRange
    have hm : t.bits ≤ t.max := by cases t <;> decide
    have hlo : t.min ≤ 0 := by cases t <;> decide
    exact ⟨Int.le_trans hlo (Int.natCast_nonneg _), by omega⟩
  rw [hz, Int.toNat_natCast]
  rw [JuliaLean.Derived.Topic4.Group12.PositiveCountWork.topBit_nonzero u hn]
  omega

set_option maxRecDepth 8192 in
private theorem smallBase_dispatch (b : JInt64) (hb : 2 ≤ b.val) (hmax : b.val ≤ 62) :
    (ispow2Bits b = true ↔ b.val = 2 ∨ b.val = 4 ∨ b.val = 8 ∨ b.val = 16 ∨ b.val = 32) ∧
    (b.val = 4 → (JuliaLean.base.int.cttz_int b).val.toNat = 2) ∧
    (b.val = 32 → (JuliaLean.base.int.cttz_int b).val.toNat = 5) := by
  have table : ∀ j : Fin 63, 2 ≤ j.val →
      let b := JuliaLean.base.int.lit .i64 (j.val : Int)
      (ispow2Bits b = true ↔ b.val = 2 ∨ b.val = 4 ∨ b.val = 8 ∨ b.val = 16 ∨ b.val = 32) ∧
      (b.val = 4 → (JuliaLean.base.int.cttz_int b).val.toNat = 2) ∧
      (b.val = 32 → (JuliaLean.base.int.cttz_int b).val.toNat = 5) := by decide
  let j : Fin 63 := ⟨b.val.toNat, by omega⟩
  have he : JuliaLean.base.int.lit .i64 (j.val : Int) = b := by
    apply Subtype.ext
    have hj : (j.val : Int) = b.val := Int.toNat_of_nonneg (by omega)
    rw [hj, JuliaLean.Proofs.base.int.lit_of_fits b.property]
  simpa only [he] using table j (by change 2 ≤ b.val.toNat; omega)

private theorem unsigned_divide {t : IntTy} (y : JInt t) (b : JInt64)
    (hy : 0 ≤ y.val) (hb : 1 < b.val) :
    ∃ q, (if b.val = 0 then .error .divideError else
        pure (JuliaLean.base.int.lit t (y.val.tdiv b.val)) : Jl (JInt t)) = .ok q ∧
      q.val = y.val / b.val := by
  have hlo := Int.ediv_nonneg hy (show 0 ≤ b.val by omega)
  have hhi := Int.ediv_le_self b.val hy
  have hfit : fits t (y.val / b.val) :=
    ⟨Int.le_trans (by cases t <;> decide) hlo, Int.le_trans hhi y.property.2⟩
  refine ⟨JuliaLean.base.int.lit t (y.val / b.val), ?_, JuliaLean.Proofs.base.int.lit_of_fits hfit⟩
  simp only [show b.val ≠ 0 by omega, ite_false, Int.tdiv_eq_ediv_of_nonneg hy, Pure.pure, Except.pure]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
open JuliaLean.Derived.Topic4.Group12.PositiveCountWork
  (convert_i64_exact unsignedAbs_value zero_count padded_of_bounds binary_count_bounds) in
open JuliaLean.Derived.Topic4.Group12.NativeFormatWork (unsigned_topBit topBit_bound) in
theorem positiveNative_count {t b : IntTy} (x : JInt t) (base : JInt b)
    (hb : 2 ≤ base.val) (hbmax : base.val ≤ 62) :
    ∃ count, ndigitsPositiveBits x base = .ok count ∧ DigitCount x.val base.val 0 count.val := by
  by_cases hx : x.val = 0
  · refine ⟨JuliaLean.base.int.lit .i64 0, ?_, ?_⟩
    · simp only [ndigitsPositiveBits, ndigitsPositive, hx, ite_true, Pure.pure, Except.pure]
    · rw [hx]
      change DigitCount 0 base.val 0 0
      simpa only [Int.max_self] using zero_count base.val 0 (by omega)
  let u := JuliaLean.base.int.unsigned (JuliaLean.base.int.abs x)
  let B := JuliaLean.base.int.lit .i64 base.val
  have hbfit : fits .i64 base.val :=
    ⟨by change -9223372036854775808 ≤ base.val; omega,
     by change base.val ≤ 9223372036854775807; omega⟩
  have hB : B.val = base.val := JuliaLean.Proofs.base.int.lit_of_fits hbfit
  have hconv := convert_i64_exact base hbfit
  have hu : u.val = (x.val.natAbs : Int) := unsignedAbs_value x
  have hu0 : u.val ≠ 0 := by rw [hu]; omega
  have hs : t.toUnsigned.signed = false := by cases t <;> decide
  have htop : topBit u = x.val.natAbs.log2 + 1 := by
    rw [unsigned_topBit hs u hu0, hu, Int.natAbs_natCast]
  have hfinish (k : Nat) (hk : 0 < k) (hkbase : base.val = (2 : Int) ^ k)
      (hr : ndigitsPositiveBits x base = .ok
        (JuliaLean.base.int.lit .i64 ((topBit u + k - 1) / k : Nat))) :
      ∃ count, ndigitsPositiveBits x base = .ok count ∧ DigitCount x.val base.val 0 count.val := by
    refine ⟨_, hr, ?_⟩
    let m := (x.val.natAbs.log2 + k) / k
    have he : (topBit u + k - 1) / k = m := by
      rw [htop, show x.val.natAbs.log2 + 1 + k - 1 = x.val.natAbs.log2 + k by omega]
    have h := binary_count_bounds x.val hx k hk
    have hm : m ≤ 128 := by have := topBit_bound u; dsimp only [m]; omega
    rw [he, smallLit_val _ (Int.natCast_nonneg m) (by omega)]
    have hnbase : 1 < base.val := by omega
    have hc := padded_of_bounds x.val base.val 0 m hnbase hx h.1
      (by rw [hkbase]; exact h.2.2.1) (by rw [hkbase]; exact h.2.2.2)
    simpa only [Int.max_eq_right (Int.natCast_nonneg m)] using hc
  have baseIs (n : Int) (h : base.val = n) :
      decide ((JuliaLean.base.int.lit .i64 base.val).val = n) = true := decide_eq_true (hB.trans h)
  have baseNot (n : Int) (h : base.val ≠ n) :
      decide ((JuliaLean.base.int.lit .i64 base.val).val = n) = false :=
    decide_eq_false (fun he => h (hB.symm.trans he))
  have hBdispatch := smallBase_dispatch B (by rw [hB]; exact hb) (by rw [hB]; exact hbmax)
  by_cases h₂ : base.val = 2
  · apply hfinish 1 (by decide) (by simpa only [Int.pow_one] using h₂)
    simp only [ndigitsPositiveBits, ndigitsPositive, hx, ite_false, hconv, Bind.bind,
      Except.bind, ite_true, baseIs _ h₂, Bool.true_and, u, Nat.add_sub_cancel, Nat.div_one,
      Pure.pure, Except.pure]
  by_cases h₈ : base.val = 8
  · apply hfinish 3 (by decide) h₈
    simp only [ndigitsPositiveBits, ndigitsPositive, hx, ite_false, hconv, Bind.bind,
      Except.bind, ite_true, baseNot _ h₂, baseIs _ h₈, Bool.true_and, Bool.false_eq_true, u,
      Pure.pure, Except.pure]
    rw [show topBit (JuliaLean.base.int.unsigned (JuliaLean.base.int.abs x)) + 3 - 1 =
      topBit (JuliaLean.base.int.unsigned (JuliaLean.base.int.abs x)) + 2 by omega,
      Int.natCast_ediv, Int.natCast_add]
    rfl
  by_cases h₁₆ : base.val = 16
  · apply hfinish 4 (by decide) h₁₆
    have hz := leadingZeroComplement u hs hu0
    have hw : t.toUnsigned.bits = t.bits := by cases t <;> decide
    have hwidth : t.bits / 8 * 8 = t.bits := by cases t <;> decide
    have he : 2 * ((t.bits / 8 : Nat) : Int) -
        (((JuliaLean.base.int.ctlz_int u).val.toNat / 4 : Nat) : Int) =
        (((topBit u + 4 - 1) / 4 : Nat) : Int) := by omega
    simp only [ndigitsPositiveBits, ndigitsPositive, hx, ite_false, hconv, Bind.bind,
      Except.bind, ite_true, baseNot _ h₂, baseNot _ h₈, baseIs _ h₁₆, Bool.true_and,
      Bool.false_eq_true, Pure.pure, Except.pure]
    change Except.ok (ε := JlError) (JuliaLean.base.int.lit .i64 _) = Except.ok (JuliaLean.base.int.lit .i64 _)
    rw [he]
  by_cases h₁₀ : base.val = 10
  · obtain ⟨count, hrun, hc⟩ := DefaultDecimalGeneric_proven.1 t x
    have he : B = JuliaLean.base.int.lit .i64 10 := by dsimp only [B]; rw [h₁₀]
    have hlit : (JuliaLean.base.int.lit .i64 10).val = 10 := rfl
    have hconv' := convert_i64_exact (JuliaLean.base.int.lit .i64 10) (by decide)
    have hdecimal : decimalBits u = .ok count := by
      simpa only [ndigitsDecimal_Integer, ndigitsPositiveBits, ndigitsPositive, hx, ite_false,
        hconv', hlit, Bind.bind, Except.bind, Bool.true_and, Bool.false_eq_true, ite_true,
        show decide ((10 : Int) = 2) = false from rfl,
        show decide ((10 : Int) = 8) = false from rfl,
        show decide ((10 : Int) = 16) = false from rfl,
        decide_true, u] using hrun
    refine ⟨count, ?_, by rwa [h₁₀]⟩
    simp only [ndigitsPositiveBits, ndigitsPositive, hx, ite_false, hconv, Bind.bind, Except.bind,
      Bool.true_and, Bool.false_eq_true, ite_true, baseNot _ h₂, baseNot _ h₈, baseNot _ h₁₆, baseIs _ h₁₀]
    exact hdecimal
  by_cases hpow : ispow2Bits B = true
  · have choice := hBdispatch.1.mp hpow
    rw [hB] at choice
    have shift (k : Nat) (hk : 0 < k)
        (htrail : (JuliaLean.base.int.cttz_int B).val.toNat = k) :
        ndigitsPositiveBits x base = .ok
          (JuliaLean.base.int.lit .i64 ((topBit u + k - 1) / k : Nat)) := by
      have hf : (if topBit u % k = 0 then topBit u / k else topBit u / k + 1) =
          (topBit u + k - 1) / k := by
        have h := Nat.div_add_mod' (topBit u) k
        have hr := Nat.mod_lt (topBit u) hk
        by_cases hz : topBit u % k = 0
        · rw [if_pos hz]
          symm
          apply Nat.div_eq_of_lt_le
          · omega
          · rw [Nat.add_mul, Nat.one_mul]
            omega
        · rw [if_neg hz]
          symm
          apply Nat.div_eq_of_lt_le <;> simp only [Nat.add_mul, Nat.one_mul] <;> omega
      have hp : ispow2Bits (JuliaLean.base.int.lit .i64 base.val) = true := hpow
      have ht : (JuliaLean.base.int.cttz_int (JuliaLean.base.int.lit .i64 base.val)).val.toNat = k := htrail
      simp only [ndigitsPositiveBits, ndigitsPositive, hx, ite_false, hconv, Bind.bind,
        Except.bind, ite_true, baseNot _ h₂, baseNot _ h₈, baseNot _ h₁₆, baseNot _ h₁₀,
        Bool.true_and, Bool.false_eq_true, hp, ht, Pure.pure, Except.pure]
      have hc := congrArg (fun n : Nat => (n : Int)) hf
      by_cases hz : topBit u % k = 0 <;>
        simp only [← hc, u, hz, ite_true, ite_false, Int.natCast_add, Int.natCast_one]
    rcases choice with h | h | h | h | h
    · exact (h₂ h).elim
    · exact hfinish 2 (by decide) h (shift 2 (by decide) (hBdispatch.2.1 (hB.trans h)))
    · exact (h₈ h).elim
    · exact (h₁₆ h).elim
    · exact hfinish 5 (by decide) h (shift 5 (by decide) (hBdispatch.2.2 (hB.trans h)))
  · have hn : x.val.natAbs < 2 ^ 129 := by
      have ht := topBit_bound u
      have hp := Nat.lt_log2_self (n := x.val.natAbs)
      exact Nat.lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨count, hrun, hc⟩ :=
      positiveGeneric_count Subtype.val (JuliaLean.base.int.convert .i64) JuliaLean.base.int.abs
        true JuliaLean.base.int.unsigned JuliaLean.base.int.unsigned Subtype.val topBit
        (fun x => (JuliaLean.base.int.ctlz_int x).val.toNat) (fun _ => t.bits / 8) decimalBits
        (fun x b => if b.val = 0 then .error .divideError
          else pure (JuliaLean.base.int.lit t.toUnsigned (x.val.tdiv b.val)))
        ispow2Bits (fun b => (JuliaLean.base.int.cttz_int b).val.toNat) x base B hconv
        (by rw [hB]; omega) hx hu
        (Or.inr ⟨fun h => h₂ (hB.symm.trans h), fun h => h₈ (hB.symm.trans h),
          fun h => h₁₆ (hB.symm.trans h), fun h => h₁₀ (hB.symm.trans h),
          by cases h : ispow2Bits B <;> simp_all⟩)
        (fun y hy => unsigned_divide y B hy (by rw [hB]; omega)) 128 hn (by decide)
    exact ⟨count, hrun, by rwa [hB] at hc⟩

end JuliaLean.Proofs.base.intfuncs.holdRestated
