import JuliaLean.Proofs.base.boot
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RoundTrip
import JuliaLean.Proofs.RemainingGaps.Arithmetic.RemainderSigned
import JuliaLean.Proofs.base.float

namespace JuliaLean.Proofs.base.boot.Models2Group1.FloatConversion

open JuliaLean
open JuliaLean.base.boot
open JuliaLean.base.boot.Models2Group1.FloatConversion
open JuliaLean.Registry
open JuliaLean.Reasonable

/-- `Integer(x::IEEEFloat)` is definitionally the Int64 constructor, so the
constructor invariant transfers without further reasoning. -/
theorem integerIEEE_of_nativeConstructors :
    NativeIEEEConstructorsInvariant → IntegerIEEEInvariant := by
  intro h W L ops encode input world
  exact (h W L ops encode input world).1

/-- `Signed` dispatches each float to the Int64 constructor and each Bool to
the installed zero/one conversion. -/
theorem signedIEEEBool_of_nativeConstructors :
    NativeIEEEConstructorsInvariant → SignedIEEEBoolInvariant := by
  intro h W L ops encode input world
  cases input with
  | float value => exact (h W L ops encode value world).1
  | bool value =>
    show NativeBoolOutcome .i64 value world
      (JuliaLean.base.boot.Models2Group1.FloatConversion.signed ops encode (.bool value) world)
    cases value
    · exact ⟨by decide, rfl⟩
    · exact ⟨by decide, rfl⟩

/-- `Unsigned` dispatches each float to the UInt64 constructor and each Bool to
the installed zero/one conversion. -/
theorem unsignedIEEEBool_of_nativeConstructors :
    NativeIEEEConstructorsInvariant → UnsignedIEEEBoolInvariant := by
  intro h W L ops encode input world
  cases input with
  | float value => exact (h W L ops encode value world).2
  | bool value =>
    show NativeBoolOutcome .u64 value world
      (JuliaLean.base.boot.Models2Group1.FloatConversion.unsigned ops encode (.bool value) world)
    cases value
    · exact ⟨by decide, rfl⟩
    · exact ⟨by decide, rfl⟩

open JuliaLean.Promotion (Fl)
open JuliaLean.Proofs.RemainingGaps in
private theorem truncFloat_of_exact (input : IEEEInput) (z : Int)
    (h : ExactIEEEInteger input z) : truncFloat input.value = input.value := by
  rcases input with ⟨kind, x⟩
  obtain ⟨hd, hn⟩ := h
  have hf : x.isfinite = true := by
    cases he : x.isfinite
    · simp [Fl.toRat, he] at hd
    · rfl
  have hnan := DivisionZero.finite_not_nan x hf
  have ht : x.toRat.1.tdiv (x.toRat.2 : Int) = z := by
    rw [hn, Int.mul_tdiv_cancel z (by omega)]
  have hround : (Fl.roundRat z 1 x.signbit : FV kind) = x := by
    have hm := RoundTrip.roundRat_common_factor (f := kind.fmt)
      z 1 x.toRat.2 x.signbit (by decide) hd
    rw [Nat.one_mul, ← hn] at hm
    have hr : (Fl.roundRat x.toRat.1 x.toRat.2 x.signbit : FV kind) = x := by
      cases kind
      · exact RoundTrip.roundRat_toRat .f16 x hf
      · exact RoundTrip.roundRat_toRat .f32 x hf
      · exact RoundTrip.roundRat_toRat .f64 x hf
    exact hm.symm.trans hr
  have hfinish (y : FV kind) : C.finishFloat y = y := by cases kind <;> rfl
  simp only [truncFloat, C.jlTruncLlvm, C.unaryFloat, hnan, Bool.and_false, Bool.false_eq_true,
    ite_false, C.roundFloat, hf, Bool.not_true, Bool.false_or, hfinish]
  split
  · rfl
  · exact (show (Fl.roundRat (x.toRat.1.tdiv (x.toRat.2 : Int)) 1 x.signbit : FV kind) = x from
      ht.symm ▸ hround)

open JuliaLean.Proofs.RemainingGaps in
theorem isIntegerFloat_of_exact (input : IEEEInput) (z : Int)
    (h : ExactIEEEInteger input z) : isIntegerFloat input.value = true := by
  have hf : input.value.isfinite = true := by
    have hd := h.1
    cases he : input.value.isfinite
    · simp [Fl.toRat, he] at hd
    · rfl
  have hs : C.jlSubFloat input.value input.value =
      Fl.zero (input.value.signbit && input.value.neg.signbit) := by
    rcases input with ⟨kind, x⟩
    cases kind
    · exact RemainderSigned.subtract_self_zero .f16 x hf
    · exact RemainderSigned.subtract_self_zero .f32 x hf
    · exact RemainderSigned.subtract_self_zero .f64 x hf
  have hz (s : Bool) : C.jlEqFloat (Fl.zero s : FV input.kind)
      (fromInt64 input.kind (JInt.lit .i64 0)) = true := by
    cases input.kind <;> cases s <;> decide
  change C.jlEqFloat (C.jlSubFloat input.value (truncFloat input.value))
    (fromInt64 input.kind (JInt.lit .i64 0)) = true
  rw [truncFloat_of_exact input z h, hs]
  exact hz _

open JuliaLean.Proofs.RemainingGaps in
set_option maxRecDepth 4096 in
private theorem subtract_zero_implies_key_eq {T : JuliaLean.base.float.FTy}
    (x y : JuliaLean.base.float.FV T) (hx : x.isfinite = true) (hy : y.isfinite = true)
    (hz : (C.jlSubFloat x y).iszero = true) : x.key = y.key := by
  let n := x.toRat.1 * (y.toRat.2 : Int) - y.toRat.1 * (x.toRat.2 : Int)
  let d := x.toRat.2 * y.toRat.2
  let D := T.fmt.den
  let s := x.signbit && !y.signbit
  let r : JuliaLean.base.float.FV T := Fl.roundRat n d s
  have H := JuliaLean.Proofs.base.float.good_fty T
  obtain ⟨hxd, hxr⟩ := Fl.toRat_key H x hx
  obtain ⟨hyd, hyr⟩ := Fl.toRat_key H y hy
  have hd : 0 < d := Nat.mul_pos hxd hyd
  have hsub : C.jlSubFloat x y = r :=
    JuliaLean.Proofs.base.float.EpsilonProofs.sub_finite_rational x y hx hy
  rw [hsub] at hz
  have hr := DivisionZero.iszero_encoding r hz
  have hrf : r.isfinite = true := hr ▸ DivisionZero.zero_finite T r.signbit
  have hrn : r.toRat.1 = 0 := hr ▸ DecodedPacking.zero_numerator r.signbit
  apply Classical.byContradiction
  intro hne
  have hclear : n * (D : Int) = (x.key - y.key) * (d : Int) := by
    calc
      _ = (x.toRat.1 * (D : Int)) * (y.toRat.2 : Int) -
          (y.toRat.1 * (D : Int)) * (x.toRat.2 : Int) := by
        simp only [n, Int.sub_mul, Int.mul_right_comm]
      _ = _ := by
        dsimp only [D]
        rw [hxr, hyr]
        simp only [d, Int.sub_mul, Int.natCast_mul, Int.mul_assoc,
          Int.mul_comm (y.toRat.2 : Int) (x.toRat.2 : Int)]
  have habs : n.natAbs * D = (x.key - y.key).natAbs * d := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hclear
  have hgap : d ≤ n.natAbs * D := by
    rw [habs]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hn : 0 < n.natAbs := by
    apply Classical.byContradiction
    intro h
    have h0 : n.natAbs = 0 := by omega
    simp [h0] at hgap
    omega
  let k₀ : Int := 1 - (T.fmt.bias : Int) - T.fmt.sb
  have hk₀ : k₀ ≤ 0 := by cases T <;> decide
  have hpow : 2 ^ (-k₀).toNat = D := by
    unfold k₀ D JuliaLean.Promotion.Fmt.den
    congr 1
    have h := H.bias_pos
    omega
  have he : k₀ ≤ Fl.floorLog2Rat n.natAbs d := by
    have hh := RoundTrip.exponent_ge_of_scaled n.natAbs d 0 k₀ hd
    have hk0 : k₀.toNat = 0 := by omega
    simp only [hk0, Nat.pow_zero, Nat.mul_one, hpow, Int.natCast_zero, Int.add_zero] at hh
    exact hh hgap
  let k := RationalError.roundingScale T.fmt n d
  have hk : k ≤ Fl.floorLog2Rat n.natAbs d := by
    change max (Fl.floorLog2Rat n.natAbs d - T.fmt.sb) k₀ ≤ _
    omega
  have hlarge := RationalScale.scaled_numerator_ge n.natAbs d 0 k hn hd (by omega)
  simp only [Nat.pow_zero, Nat.mul_one] at hlarge
  have herr : 2 * (r.toRat.1 * (d : Int) - n * r.toRat.2).natAbs * 2 ^ (-k).toNat ≤
      d * r.toRat.2 * 2 ^ k.toNat := by
    cases T
    · exact RationalError.roundRat_half_spacing_abs .f16 n d s hd hrf
    · exact RationalError.roundRat_half_spacing_abs .f32 n d s hd hrf
    · exact RationalError.roundRat_half_spacing_abs .f64 n d s hd hrf
  rw [hrn, Int.zero_mul, Int.zero_sub, Int.natAbs_neg, Int.natAbs_mul,
    Int.natAbs_natCast, ← Nat.mul_assoc, Nat.mul_right_comm (2 * n.natAbs),
    Nat.mul_right_comm d] at herr
  have hrd := (Fl.toRat_key H r hrf).1
  have herr' := Nat.le_of_mul_le_mul_right herr hrd
  have hd' := Nat.mul_pos hd (Nat.two_pow_pos k.toNat)
  have hh : 2 * (n.natAbs * 2 ^ (-k).toNat) ≤ d * 2 ^ k.toNat := by
    simpa only [Nat.mul_assoc] using herr'
  omega

open JuliaLean.Proofs.base.float JuliaLean.Proofs.base.float.FloatRoundDirections in
private theorem exact_of_isIntegerFloat {T : JuliaLean.base.float.FTy}
    (x : JuliaLean.base.float.FV T)
    (h : C.jlEqFloat (C.jlSubFloat x (C.jlTruncLlvm x)) (Fl.zero false) = true) :
    0 < x.toRat.2 ∧ x.toRat.1 = x.truncVal * (x.toRat.2 : Int) := by
  have hf : x.isfinite = true := by
    cases he : x.isfinite
    · cases hn : x.isnan
      · have htr := (roundToZeroLLVMCase x).1 hn (by simp [he])
        change C.jlTruncLlvm x = x at htr
        rw [htr] at h
        have hfin : JuliaLean.base.float.isfinite_IEEEFloat x = true := by
          change Bool.not (Bool.not (C.jlEqFloat (C.jlSubFloat x x) (C.jlSubFloat x x))) = true
          have hnan : (C.jlSubFloat x x).isnan = false := by
            cases hr : (C.jlSubFloat x x).isnan
            · rfl
            · simp [C.jlEqFloat, Fl.eq, hr] at h
          simp [C.jlEqFloat, Fl.eq, hnan]
        rw [isfinite_IEEEFloat_eq, he] at hfin
        contradiction
      · simp [C.jlSubFloat, C.floatSub, hn, finishFloat_eq,
          C.jlEqFloat, Fl.eq, quietFloat_isnan x hn] at h
    · rfl
  have htr : (C.jlTruncLlvm x).isfinite = true ∧
      (C.jlTruncLlvm x).key = x.truncVal * (T.fmt.den : Int) := by
    change (JuliaLean.base.float.round_ToZero_llvm x).isfinite = true ∧
      (JuliaLean.base.float.round_ToZero_llvm x).key = _
    rw [roundToZero_direction x hf, signbit_float_eq, trunc_direction x hf]
    split
    · exact roundUp_finite_key x hf
    · exact roundDown_finite_key x hf
  have hz : (C.jlSubFloat x (C.jlTruncLlvm x)).iszero = true := by
    apply Classical.byContradiction
    intro hb
    have hbits : (C.jlSubFloat x (C.jlTruncLlvm x)).toBits ≠ 0 := by
      intro he
      simp [Fl.iszero, Fl.magnitude, he] at hb
    simp [C.jlEqFloat, Fl.eq, hb, hbits, show (Fl.zero false : JuliaLean.base.float.FV T).toBits = 0
      by cases T <;> rfl] at h
  have hk := subtract_zero_implies_key_eq x (C.jlTruncLlvm x) hf htr.1 hz
  rw [htr.2] at hk
  obtain ⟨hd, hr⟩ := Fl.toRat_key (good_fty T) x hf
  refine ⟨hd, Int.eq_of_mul_eq_mul_right (by
    exact Int.ne_of_gt (Int.natCast_pos.mpr T.fmt.den_pos)) ?_⟩
  rw [hr, hk, Int.mul_right_comm]

theorem isIntegerIEEE_proven : IsIntegerIEEEInvariant := by
  intro kind x
  refine ⟨fun h => ⟨x.truncVal, ?_⟩, fun ⟨z, hz⟩ => isIntegerFloat_of_exact ⟨kind, x⟩ z hz⟩
  cases kind
  · exact exact_of_isIntegerFloat (T := .f16) x h
  · exact exact_of_isIntegerFloat (T := .f32) x h
  · exact exact_of_isIntegerFloat (T := .f64) x h

private theorem exactIEEEInteger_finite (input : IEEEInput) (z : Int)
    (h : ExactIEEEInteger input z) : input.value.isfinite = true := by
  have hd := h.1
  cases he : input.value.isfinite
  · simp [Fl.toRat, he] at hd
  · rfl

private theorem exactIEEEInteger_trunc (input : IEEEInput) (z : Int)
    (h : ExactIEEEInteger input z) : input.value.truncVal = z := by
  change input.value.toRat.1.tdiv (input.value.toRat.2 : Int) = z
  rw [h.2, Int.mul_tdiv_cancel z (by have := h.1; omega)]

open JuliaLean.Promotion (good_half good_single good_double) in
open JuliaLean.Proofs.base.float.FloatRoundDirections in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 4096 in
private theorem nativeRangeChecks (input : IEEEInput) (z : Int)
    (h : ExactIEEEInteger input z) :
    let x := input.value
    let loI := fromInt64 input.kind (JInt.typemin .i64)
    let hiI := fromInt64 input.kind (JInt.typemax .i64)
    let loU := fromUInt64 input.kind (JInt.typemin .u64)
    let hiU := C.jlAddFloat (fromUInt64 input.kind (JInt.typemax .u64))
      (fromInt64 input.kind (JInt.lit .i64 1))
    ((C.jlLeFloat loI x && C.jlLtFloat x hiI) = true ↔
      IntTy.i64.min ≤ z ∧ z ≤ IntTy.i64.max) ∧
    ((C.jlLeFloat loU x && C.jlLtFloat x hiU) = true ↔
      IntTy.u64.min ≤ z ∧ z ≤ IntTy.u64.max) := by
  dsimp only
  rcases input with ⟨kind, x⟩
  let d : Int := kind.fmt.den
  let loI := fromInt64 kind (JInt.typemin .i64)
  let hiI := fromInt64 kind (JInt.typemax .i64)
  let loU := fromUInt64 kind (JInt.typemin .u64)
  let hiU := C.jlAddFloat (fromUInt64 kind (JInt.typemax .u64))
    (fromInt64 kind (JInt.lit .i64 1))
  let upperI : Int := if kind = .f16 then 65536 else 2 ^ 63
  let upperU : Int := if kind = .f16 then 65536 else 2 ^ 64
  have hd : 0 < d := Int.natCast_pos.mpr kind.fmt.den_pos
  have hg : kind.fmt.Good := by
    cases kind <;> first | exact good_half | exact good_single | exact good_double
  have hf : x.isfinite = true := exactIEEEInteger_finite ⟨kind, x⟩ z h
  have hnan : x.isnan = false := Fl.isnan_of_finite hf
  have hxk : x.key = z * d := by
    obtain ⟨hd', he⟩ := Fl.toRat_key hg x hf
    rw [h.2, Int.mul_right_comm z] at he
    exact Int.eq_of_mul_eq_mul_right (by omega) he.symm
  have hlo : loI.isnan = false ∧ loI.key = -upperI * d := by
    cases kind <;> decide +kernel
  have hhi : hiI.isnan = false ∧ hiI.key = upperI * d := by
    cases kind <;> decide +kernel
  have hulo : loU.isnan = false ∧ loU.key = 0 := by
    cases kind <;> decide +kernel
  have huhi : hiU.isnan = false ∧ hiU.key = upperU * d := by
    cases kind <;> decide +kernel
  have hir : (-upperI ≤ z ∧ z < upperI) ↔ IntTy.i64.min ≤ z ∧ z ≤ IntTy.i64.max := by
    have hh := Fl.finite_key_lt_inf hg x hf
    rw [hxk] at hh
    cases kind
    · change -(65536 * d) < z * d ∧ z * d < 65536 * d at hh
      rw [← Int.neg_mul, Int.mul_lt_mul_right hd, Int.mul_lt_mul_right hd] at hh
      change (-65536 ≤ z ∧ z < 65536) ↔ -9223372036854775808 ≤ z ∧ z ≤ 9223372036854775807
      omega
    all_goals change (-(2^63) ≤ z ∧ z < 2^63) ↔ -9223372036854775808 ≤ z ∧ z ≤ 9223372036854775807
    all_goals omega
  have hur : (0 ≤ z ∧ z < upperU) ↔ IntTy.u64.min ≤ z ∧ z ≤ IntTy.u64.max := by
    have hh := (Fl.finite_key_lt_inf hg x hf).2
    rw [hxk] at hh
    cases kind
    · change z * d < 65536 * d at hh
      rw [Int.mul_lt_mul_right hd] at hh
      change (0 ≤ z ∧ z < 65536) ↔ 0 ≤ z ∧ z ≤ 18446744073709551615
      omega
    all_goals change (0 ≤ z ∧ z < 2^64) ↔ 0 ≤ z ∧ z ≤ 18446744073709551615
    all_goals omega
  change ((_ && _) = true ↔ _) ∧ ((_ && _) = true ↔ _)
  constructor
  · change ((Fl.le loI x && Fl.lt x hiI) = true ↔ _)
    simpa only [le_key loI x hlo.1 hnan, Fl.lt_key hnan hhi.1, hxk, hlo.2, hhi.2,
      Bool.and_eq_true, decide_eq_true_eq, Int.mul_le_mul_right hd, Int.mul_lt_mul_right hd] using hir
  · change ((Fl.le loU x && Fl.lt x hiU) = true ↔ _)
    have hz : (0 ≤ z * d) ↔ 0 ≤ z := by
      calc
        _ ↔ 0 * d ≤ z * d := by rw [Int.zero_mul]
        _ ↔ _ := Int.mul_le_mul_right hd
    simpa only [le_key loU x hulo.1 hnan, Fl.lt_key hnan huhi.1, hxk, hulo.2, huhi.2,
      Bool.and_eq_true, decide_eq_true_eq, hz, Int.mul_lt_mul_right hd] using hur

theorem nativeIEEEConstructors_proven : NativeIEEEConstructorsInvariant := by
  intro W L ops encode input world
  let x := input.value
  let bI := C.jlLeFloat (fromInt64 input.kind (JInt.typemin .i64)) x &&
    C.jlLtFloat x (fromInt64 input.kind (JInt.typemax .i64))
  let bU := C.jlLeFloat (fromUInt64 input.kind (JInt.typemin .u64)) x &&
    C.jlLtFloat x (C.jlAddFloat (fromUInt64 input.kind (JInt.typemax .u64))
      (fromInt64 input.kind (JInt.lit .i64 1)))
  have hins := isIntegerIEEE_proven input.kind x
  have hbI : (bI && isIntegerFloat x) = true ↔ IEEEIntegerRepresentable .i64 input := by
    rw [Bool.and_eq_true, hins]
    exact ⟨fun ⟨hb, z, hz⟩ => ⟨z, hz, (nativeRangeChecks input z hz).1.mp hb⟩,
      fun ⟨z, hz, hr⟩ => ⟨(nativeRangeChecks input z hz).1.mpr hr, z, hz⟩⟩
  have hbU : (bU && isIntegerFloat x) = true ↔ IEEEIntegerRepresentable .u64 input := by
    rw [Bool.and_eq_true, hins]
    exact ⟨fun ⟨hb, z, hz⟩ => ⟨z, hz, (nativeRangeChecks input z hz).2.mp hb⟩,
      fun ⟨z, hz, hr⟩ => ⟨(nativeRangeChecks input z hz).2.mpr hr, z, hz⟩⟩
  constructor
  · unfold int64FromIEEE
    split
    · rename_i hb
      obtain ⟨z, hz, hr⟩ := hbI.mp hb
      have hf : x.isfinite = true := exactIEEEInteger_finite input z hz
      have ht : x.truncVal = z := exactIEEEInteger_trunc input z hz
      have hv : (unsafeTruncInt64 x).val = z := by
        simp only [unsafeTruncInt64, C.jlFptosi, hf, ite_true, ht,
          JuliaLean.Proofs.base.float.toJInt_ofInt_val]
        exact wrapInt_of_inRange .i64 z hr
      change ExactIEEEInteger input (unsafeTruncInt64 x).val ∧ world = world
      exact ⟨hv.symm ▸ hz, rfl⟩
    · rename_i hb
      exact ⟨fun hr => hb (hbI.mpr hr), rfl, rfl⟩
  · unfold uint64FromIEEE
    split
    · rename_i hb
      obtain ⟨z, hz, hr⟩ := hbU.mp hb
      have hf : x.isfinite = true := exactIEEEInteger_finite input z hz
      have ht : x.truncVal = z := exactIEEEInteger_trunc input z hz
      have hnonneg : 0 ≤ z := hr.1
      have hv : (unsafeTruncUInt64 x).val = z := by
        simp only [unsafeTruncUInt64, C.jlFptoui, hf, ite_true, ht,
          Int.ofNat_natAbs_of_nonneg hnonneg, JuliaLean.Proofs.base.float.toJInt_ofInt_val]
        exact wrapInt_of_inRange .u64 z hr
      change ExactIEEEInteger input (unsafeTruncUInt64 x).val ∧ world = world
      exact ⟨hv.symm ▸ hz, rfl⟩
    · rename_i hb
      exact ⟨fun hr => hb (hbU.mpr hr), rfl, rfl⟩

theorem signedIEEEBool_proven : SignedIEEEBoolInvariant :=
  signedIEEEBool_of_nativeConstructors nativeIEEEConstructors_proven

theorem unsignedIEEEBool_proven : UnsignedIEEEBoolInvariant :=
  unsignedIEEEBool_of_nativeConstructors nativeIEEEConstructors_proven

theorem integerIEEE_proven : IntegerIEEEInvariant :=
  integerIEEE_of_nativeConstructors nativeIEEEConstructors_proven

theorem isIntegerIEEEReasonable_proven : IsIntegerIEEEInvariantReasonable :=
  IsIntegerIEEEInvariantReasonable_weaken isIntegerIEEE_proven

theorem nativeIEEEConstructorsReasonable_proven : NativeIEEEConstructorsInvariantReasonable :=
  NativeIEEEConstructorsInvariantReasonable_weaken nativeIEEEConstructors_proven

theorem signedIEEEBoolReasonable_proven : SignedIEEEBoolInvariantReasonable :=
  SignedIEEEBoolInvariantReasonable_weaken signedIEEEBool_proven

theorem unsignedIEEEBoolReasonable_proven : UnsignedIEEEBoolInvariantReasonable :=
  UnsignedIEEEBoolInvariantReasonable_weaken unsignedIEEEBool_proven

theorem integerIEEEReasonable_proven : IntegerIEEEInvariantReasonable :=
  IntegerIEEEInvariantReasonable_weaken integerIEEE_proven


private def patchIeeeEntry (e : Entry) : Entry :=
  match e.id with
  | "boot-ieee-isinteger" =>
    { e with
      status := .proven, thm := some ``isIntegerIEEE_proven,
      rstatus := .proven, rthm := some ``isIntegerIEEEReasonable_proven }
  | "boot-native-ieee-constructors" =>
    { e with
      status := .proven, thm := some ``nativeIEEEConstructors_proven,
      rstatus := .proven, rthm := some ``nativeIEEEConstructorsReasonable_proven }
  | "boot-signed-ieee-bool" =>
    { e with
      status := .proven, thm := some ``signedIEEEBool_proven,
      rstatus := .proven, rthm := some ``signedIEEEBoolReasonable_proven }
  | "boot-unsigned-ieee-bool" =>
    { e with
      status := .proven, thm := some ``unsignedIEEEBool_proven,
      rstatus := .proven, rthm := some ``unsignedIEEEBoolReasonable_proven }
  | "boot-integer-ieee" =>
    { e with
      status := .proven, thm := some ``integerIEEE_proven,
      rstatus := .proven, rthm := some ``integerIEEEReasonable_proven }
  | _ => e

end JuliaLean.Proofs.base.boot.Models2Group1.FloatConversion

namespace JuliaLean.Proofs.base.boot

def entriesModels2Group1WithIeee : List JuliaLean.Registry.Entry :=
  entriesModels2Group1.map JuliaLean.Proofs.base.boot.Models2Group1.FloatConversion.patchIeeeEntry

end JuliaLean.Proofs.base.boot
