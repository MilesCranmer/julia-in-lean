import JuliaLean.Proofs.base.twiceprecision.gaps.ieee
import JuliaLean.Proofs.base.floatfuncsArchiveSectionA
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.twiceprecision.gaps.Operations.Reversal

open JuliaLean JuliaLean.base.range JuliaLean.base.twiceprecision
open JuliaLean.base.float

abbrev I64 := JInt .i64

/-- The concrete reversal of a Float16/Float32 StepRangeLen with Float64
reference and step storage. The source's empty-range reference rule is retained.
Julia source: base/range.jl:712,1446-1452
@ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
isempty(r::StepRangeLen) = length(r) == 0
function _reverse(r::StepRangeLen, ::Colon)
    # If `r` is empty, `length(r) - r.offset + 1 will be nonpositive hence
    # invalid. As `reverse(r)` is also empty, any offset would work so we keep
    # `r.offset`
    offset = isempty(r) ? r.offset : length(r)-r.offset+1
    return typeof(r)(r.ref, negate(r.step), length(r), offset)
end
```
-/
def reverseSmall (T : FTy) (r : IEEE.SmallRange T) : JlX (IEEE.SmallRange T) :=
  let offset := if JuliaLean.base.int.eqSame r.len (Spec.i64 0) then r.offset
    else JuliaLean.base.int.add (JuliaLean.base.int.sub r.len r.offset) (Spec.i64 1)
  IEEE.make T r.ref (neg_IEEEFloat r.step) r.len offset

/-- Reversing a successful small-format range preserves its count, including zero. -/
def SmallReverseLength : Prop :=
  ∀ T, Spec.small T → ∀ (r s : IEEE.SmallRange T),
    reverseSmall T r = .ok s → s.len = r.len

theorem smallReverseLength : SmallReverseLength := by
  intro T _ r s h
  exact IEEE.constructorLength T _ _ _ _ _ h

/-- Reversal should enumerate the same finite values in the opposite order.
The index relation is mathematical integer arithmetic, and equality is numerical. -/
def SmallReverseIndex (T : FTy) : Prop :=
  ∀ (r s : IEEE.SmallRange T), Spec.validShape r.len r.offset →
    reverseSmall T r = .ok s → ∀ (i j : I64) (u v : FV T),
    Spec.validIndex r.len i → j.val = r.len.val - i.val + 1 →
    IEEE.get T r i = .ok u → IEEE.get T s j = .ok v →
    u.isfinite = true → v.isfinite = true → Spec.numEq u v

def ReverseF16 : Prop := SmallReverseIndex .f16
def ReverseF32 : Prop := SmallReverseIndex .f32

open JuliaLean.Reasonable

def ReverseF16Reasonable : Prop :=
  ∀ (r s : IEEE.SmallRange .f16),
    ReasonableFl r.ref → ReasonableFl r.step →
    ReasonableJInt r.len → ReasonableJInt r.offset →
    Spec.validShape r.len r.offset → reverseSmall .f16 r = .ok s →
    ∀ (i j : I64) (u v : FV .f16), ReasonableJInt i → ReasonableJInt j →
      Spec.validIndex r.len i → j.val = r.len.val - i.val + 1 →
      IEEE.get .f16 r i = .ok u → IEEE.get .f16 s j = .ok v →
      u.isfinite = true → v.isfinite = true → Spec.numEq u v

theorem ReverseF16Reasonable_weaken : ReverseF16 → ReverseF16Reasonable := by
  intro h r s _ _ _ _ hr hs i j u v _ _ hi hj hu hv huf hvf
  apply h r s hr hs i j u v hi hj hu hv huf hvf

def ReverseF32Reasonable : Prop :=
  ∀ (r s : IEEE.SmallRange .f32),
    ReasonableFl r.ref → ReasonableFl r.step →
    ReasonableJInt r.len → ReasonableJInt r.offset →
    Spec.validShape r.len r.offset → reverseSmall .f32 r = .ok s →
    ∀ (i j : I64) (u v : FV .f32), ReasonableJInt i → ReasonableJInt j →
      Spec.validIndex r.len i → j.val = r.len.val - i.val + 1 →
      IEEE.get .f32 r i = .ok u → IEEE.get .f32 s j = .ok v →
      u.isfinite = true → v.isfinite = true → Spec.numEq u v

theorem ReverseF32Reasonable_weaken : ReverseF32 → ReverseF32Reasonable := by
  intro h r s _ _ _ _ hr hs i j u v _ _ hi hj hu hv huf hvf
  apply h r s hr hs i j u v hi hj hu hv huf hvf

/-! ## Sign symmetry of the stored Float64 arithmetic -/

section SignSymmetry

open JuliaLean.Promotion (Fl)
open JuliaLean.C (floatAdd floatMul)
open JuliaLean.Derived.Topic4.Group18 (approxSplit approxExt approxFinish approxFiniteNotNan
  approxFiniteNotInf approxNegParts approxNegRat approxDenominator approxRoundMagnitude
  approxRoundSignFlip fmaNaNNotFinite fmaInfParts fmaAddNonfinite fmaMulNonfinite
  fmaFiniteOfCases fmaConvertFloatEq fmaConvertNan fmaNegClasses fmaZeroParts
  fmaRoundExactZero fmaZeroNumerator fmaZeroRepr fmaConvertZero fmaNegZero)

/-- A value is determined by its sign bit and its remaining bits. -/
theorem flEqOfParts {f : JuliaLean.Promotion.Fmt} {x y : Fl f}
    (hm : x.magnitude = y.magnitude) (hs : x.signbit = y.signbit) : x = y := by
  apply approxExt
  have hx := (approxSplit x).1
  have hy := (approxSplit y).1
  rw [hm, hs] at hx
  exact hx.trans hy.symm

/-- The zero-sign argument of rounding is irrelevant for a nonzero numerator. -/
theorem roundRatSignIrrel (T : FTy) (n : Int) (d : Nat) (s t : Bool)
    (hn : n ≠ 0) (hd : d ≠ 0) :
    (Fl.roundRat n d s : FV T) = Fl.roundRat n d t :=
  flEqOfParts
    ((approxRoundMagnitude (f := FTy.fmt T) n d s false hd).trans
      (approxRoundMagnitude (f := FTy.fmt T) n d t false hd).symm)
    ((approxRoundSignFlip T n d s false hn hd).trans
      (approxRoundSignFlip T n d t false hn hd).symm)

/-- Nearest-even rounding of a nonzero rational commutes with negation. -/
theorem roundRatNeg (T : FTy) (n : Int) (d : Nat) (s t : Bool)
    (hn : n ≠ 0) (hd : d ≠ 0) :
    (Fl.roundRat (-n) d t : FV T) = Fl.neg (Fl.roundRat n d s : FV T) := by
  have hN := approxNegParts (T := T) (Fl.roundRat n d s : FV T)
  have hM := approxRoundMagnitude (f := FTy.fmt T) n d s t hd
  have hF := approxRoundSignFlip T n d s t hn hd
  apply flEqOfParts
  · exact hM.symm.trans hN.1.symm
  · exact (((congrArg (fun b : Bool => !b) hF).trans (Bool.not_not _)).symm).trans hN.2.symm

/-- Rounding the same rational with two zero signs gives equal values or two zeros. -/
theorem roundRatZeroSignAgree (T : FTy) (n : Int) (d : Nat) (s t : Bool) (hd : 0 < d) :
    (Fl.roundRat n d s : FV T) = Fl.roundRat n d t ∨
      ((Fl.roundRat n d s : FV T).iszero = true ∧
        (Fl.roundRat n d t : FV T).iszero = true) := by
  by_cases hn : n = 0
  · subst hn
    right
    exact ⟨(congrArg Fl.iszero (fmaRoundExactZero (f := FTy.fmt T) d s hd)).trans
        (fmaZeroParts T s).2.2.2.1,
      (congrArg Fl.iszero (fmaRoundExactZero (f := FTy.fmt T) d t hd)).trans
        (fmaZeroParts T t).2.2.2.1⟩
  · left
    exact roundRatSignIrrel T n d s t hn (by omega)

/-- `Float64(x::Int64)` is the rounded integer value. -/
theorem floatOfIntI64 (x : I64) : floatOfInt .f64 x = (Fl.ofInt x.val : FV .f64) := by
  first
    | (simp only [JuliaLean.base.float.floatOfInt, JuliaLean.base.float.float_BitSigned64,
         JuliaLean.base.float.sitofp, JuliaLean.C.jlSitofp]
       rw [Spec.fromI64_value])
    | (show (Fl.ofInt (JuliaLean.C.fromJInt x).toInt : FV .f64) = Fl.ofInt x.val
       rw [Spec.fromI64_value])

theorem floatOfIntZero (x : I64) (hx : x.val = 0) :
    floatOfInt .f64 x = (Fl.zero false : FV .f64) := by
  have h1 : (Fl.ofInt x.val : FV .f64) = Fl.ofInt 0 :=
    congrArg (fun n : Int => (Fl.ofInt n : FV .f64)) hx
  have h2 : (Fl.ofInt 0 : FV .f64) = Fl.zero false :=
    fmaRoundExactZero (f := FTy.fmt .f64) 1 false (by decide)
  exact (floatOfIntI64 x).trans (h1.trans h2)

/-- Converting the exact negative of a nonzero Int64 negates the converted value. -/
theorem floatOfIntNeg (x y : I64) (hy : y.val = -x.val) (hx : x.val ≠ 0) :
    floatOfInt .f64 y = Fl.neg (floatOfInt .f64 x) := by
  have h1 : (Fl.ofInt y.val : FV .f64) = Fl.ofInt (-x.val) :=
    congrArg (fun n : Int => (Fl.ofInt n : FV .f64)) hy
  have h2 : (Fl.ofInt (-x.val) : FV .f64) = Fl.neg (Fl.ofInt x.val : FV .f64) :=
    roundRatNeg .f64 x.val 1 false false hx (by decide)
  have h3 : Fl.neg (Fl.ofInt x.val : FV .f64) = Fl.neg (floatOfInt .f64 x) :=
    congrArg (fun z : FV .f64 => Fl.neg z) (floatOfIntI64 x).symm
  exact (floatOfIntI64 y).trans (h1.trans (h2.trans h3))

theorem addEq (x y : FV .f64) : add_IEEEFloat x y = floatAdd x y := by
  first
    | exact approxFinish (T := .f64) (floatAdd x y)
    | (unfold JuliaLean.base.float.add_IEEEFloat JuliaLean.base.float.add_float
         JuliaLean.C.jlAddFloat
       exact approxFinish (T := .f64) _)

theorem mulEq (x y : FV .f64) : mul_IEEEFloat x y = floatMul x y := by
  first
    | exact approxFinish (T := .f64) (floatMul x y)
    | (unfold JuliaLean.base.float.mul_IEEEFloat JuliaLean.base.float.mul_float
         JuliaLean.C.jlMulFloat
       exact approxFinish (T := .f64) _)

theorem negEq (x : FV .f64) (hx : x.isfinite = true) : neg_IEEEFloat x = Fl.neg x := by
  simp only [JuliaLean.base.float.neg_IEEEFloat, JuliaLean.base.float.neg_float,
    JuliaLean.C.jlNegFloat, JuliaLean.C.unaryFloat,
    approxFiniteNotNan hx, Bool.and_false, Bool.false_eq_true, ↓reduceIte, approxFinish]

theorem addFiniteParts (x y : FV .f64) (h : (add_IEEEFloat x y).isfinite = true) :
    x.isfinite = true ∧ y.isfinite = true := by
  have h' : (floatAdd x y).isfinite = true :=
    (congrArg (fun z : FV .f64 => z.isfinite) (addEq x y)).symm.trans h
  refine ⟨?_, ?_⟩
  · by_cases hx : x.isfinite = true
    · exact hx
    · have hbad := fmaAddNonfinite .f64 x y (Or.inl (Bool.eq_false_iff.mpr hx))
      exact absurd (hbad.symm.trans h') (by decide)
  · by_cases hy : y.isfinite = true
    · exact hy
    · have hbad := fmaAddNonfinite .f64 x y (Or.inr (Bool.eq_false_iff.mpr hy))
      exact absurd (hbad.symm.trans h') (by decide)

theorem mulFiniteParts (x y : FV .f64) (h : (mul_IEEEFloat x y).isfinite = true) :
    x.isfinite = true ∧ y.isfinite = true := by
  have h' : (floatMul x y).isfinite = true :=
    (congrArg (fun z : FV .f64 => z.isfinite) (mulEq x y)).symm.trans h
  refine ⟨?_, ?_⟩
  · by_cases hx : x.isfinite = true
    · exact hx
    · have hbad := fmaMulNonfinite .f64 x y (Or.inl (Bool.eq_false_iff.mpr hx))
      exact absurd (hbad.symm.trans h') (by decide)
  · by_cases hy : y.isfinite = true
    · exact hy
    · have hbad := fmaMulNonfinite .f64 x y (Or.inr (Bool.eq_false_iff.mpr hy))
      exact absurd (hbad.symm.trans h') (by decide)

/-- A product is unchanged when both non-NaN factors are negated. -/
theorem floatMulNegNeg (x y : FV .f64) (hx : x.isnan = false) (hy : y.isnan = false) :
    floatMul (Fl.neg x) (Fl.neg y) = floatMul x y := by
  have hxc := fmaNegClasses .f64 x
  have hyc := fmaNegClasses .f64 y
  have hxs := (approxNegParts (T := .f64) x).2
  have hys := (approxNegParts (T := .f64) y).2
  have hxr1 : (Fl.neg x).toRat.1 = -x.toRat.1 :=
    congrArg Prod.fst (approxNegRat (T := .f64) x).2
  have hxr2 := congrArg (fun p : Int × Nat => p.2) (approxNegRat (T := .f64) x).2
  have hyr1 : (Fl.neg y).toRat.1 = -y.toRat.1 :=
    congrArg Prod.fst (approxNegRat (T := .f64) y).2
  have hyr2 := congrArg (fun p : Int × Nat => p.2) (approxNegRat (T := .f64) y).2
  have hsign : ∀ a b : Bool, ((!a) != (!b)) = (a != b) := by
    intro a b
    cases a <;> cases b <;> rfl
  first
    | (simp only [floatMul, hxc.1, hxc.2.1, hxc.2.2, hyc.1, hyc.2.1, hyc.2.2, hxs, hys,
         hxr1, hxr2, hyr1, hyr2, hx, hy, hsign, Int.neg_mul_neg, Bool.false_eq_true,
         ↓reduceIte]
       done)
    | (simp only [floatMul, hxc.1, hxc.2.1, hxc.2.2, hyc.1, hyc.2.1, hyc.2.2, hxs, hys,
         hxr1, hxr2, hyr1, hyr2, hx, hy, hsign, Int.neg_mul, Int.mul_neg, Int.neg_neg,
         Bool.false_eq_true, ↓reduceIte]
       done)

/-- A positive zero times a finite value is a zero carrying the product sign. -/
theorem floatMulZeroLeft (y : FV .f64) (hy : y.isfinite = true) :
    floatMul (Fl.zero false : FV .f64) y = Fl.zero (false != y.signbit) := by
  have hz := fmaZeroParts .f64 false
  have hd := Nat.mul_pos (approxDenominator (Fl.zero false : FV .f64) hz.2.2.1)
    (approxDenominator y hy)
  simp only [floatMul, hz.1, hz.2.1, hz.2.2.2.2, approxFiniteNotNan hy, approxFiniteNotInf hy,
    Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or, fmaZeroNumerator,
    Int.zero_mul]
  exact fmaRoundExactZero _ _ hd

theorem floatAddZeroForm (x : FV .f64) (hx : x.isfinite = true) (t : Bool) :
    floatAdd x (Fl.zero t : FV .f64) =
      Fl.roundRat (x.toRat.1 * ((Fl.zero t : FV .f64).toRat.2 : Int))
        (x.toRat.2 * (Fl.zero t : FV .f64).toRat.2) (x.signbit && t) := by
  have hz := fmaZeroParts .f64 t
  simp only [floatAdd, hz.1, hz.2.1, hz.2.2.2.2, approxFiniteNotNan hx, approxFiniteNotInf hx,
    Bool.false_eq_true, ↓reduceIte, fmaZeroNumerator, Int.zero_mul, Int.add_zero] <;> rfl

theorem zeroDenNot (t : Bool) :
    (Fl.zero (!t) : FV .f64).toRat.2 = (Fl.zero t : FV .f64).toRat.2 := by
  have h := congrArg Prod.snd (approxNegRat (T := .f64) (Fl.zero t : FV .f64)).2
  rw [fmaNegZero .f64 t] at h
  exact h

/-- Adding either signed zero to a finite value gives equal sums or two zeros. -/
theorem floatAddZeroSign (x : FV .f64) (hx : x.isfinite = true) (t : Bool) :
    floatAdd x (Fl.zero t : FV .f64) = floatAdd x (Fl.zero (!t) : FV .f64) ∨
      ((floatAdd x (Fl.zero t : FV .f64)).iszero = true ∧
        (floatAdd x (Fl.zero (!t) : FV .f64)).iszero = true) := by
  have hd : 0 < x.toRat.2 * (Fl.zero t : FV .f64).toRat.2 :=
    Nat.mul_pos (approxDenominator x hx)
      (approxDenominator (Fl.zero t : FV .f64) (fmaZeroParts .f64 t).2.2.1)
  have h1 := floatAddZeroForm x hx t
  have h2 := floatAddZeroForm x hx (!t)
  rw [zeroDenNot t] at h2
  rw [h1, h2]
  exact roundRatZeroSignAgree .f64 _ _ _ _ hd

theorem convertZeroIsZero (T : FTy) (w : FV .f64) (hw : w.iszero = true) :
    (Fl.convert w : FV T).iszero = true := by
  have hz := fmaZeroRepr .f64 w hw
  have hc : (Fl.convert (Fl.zero w.signbit : FV .f64) : FV T) = Fl.zero w.signbit :=
    (fmaConvertFloatEq T .f64 (Fl.zero w.signbit)).symm.trans
      (fmaConvertZero T .f64 w.signbit)
  have h1 : (Fl.convert w : FV T) = Fl.zero w.signbit :=
    (congrArg (fun y : FV .f64 => (Fl.convert y : FV T)) hz).trans hc
  exact (congrArg (fun z : FV T => z.iszero) h1).trans (fmaZeroParts T w.signbit).2.2.2.1

/-- A finite narrowed value comes from a finite Float64 value. -/
theorem finiteOfConvert (T : FTy) (hfmt : (FTy.fmt T == FTy.fmt .f64) = false) (w : FV .f64)
    (h : (Fl.convert w : FV T).isfinite = true) : w.isfinite = true := by
  by_cases hn : w.isnan = true
  · have hbad := fmaNaNNotFinite (Fl.convert w : FV T) (fmaConvertNan T .f64 w hn)
    exact absurd (hbad.symm.trans h) (by decide)
  · have hnn : w.isnan = false := Bool.eq_false_iff.mpr hn
    by_cases hi : w.isinf = true
    · have hc : (Fl.convert w : FV T) = Fl.inf w.signbit := by
        simp only [Fl.convert, hfmt, hnn, hi, Bool.false_eq_true, ↓reduceIte]
      have hbad : (Fl.convert w : FV T).isfinite = false :=
        (congrArg (fun z : FV T => z.isfinite) hc).trans (fmaInfParts T w.signbit).2.2.1
      exact absurd (hbad.symm.trans h) (by decide)
    · exact fmaFiniteOfCases w hnn (Bool.eq_false_iff.mpr hi)

theorem numEqOfParts {T : FTy} (u v : FV T) (hu : u.isnan = false) (hv : v.isnan = false)
    (h : u = v ∨ (u.iszero = true ∧ v.iszero = true)) : eq_IEEEFloat u v = true := by
  rcases h with h | ⟨h1, h2⟩
  · rw [← h]
    simp only [JuliaLean.base.float.eq_IEEEFloat, JuliaLean.base.float.eq_float,
      JuliaLean.C.jlEqFloat, Fl.eq, hu, Bool.not_false,
      Bool.true_and, Bool.and_true, beq_self_eq_true, Bool.true_or]
  · simp only [JuliaLean.base.float.eq_IEEEFloat, JuliaLean.base.float.eq_float,
      JuliaLean.C.jlEqFloat, Fl.eq, hu, hv, h1, h2,
      Bool.not_false, Bool.true_and, Bool.and_true, Bool.and_self, Bool.or_true]

/-- The value computed by unchecked indexing, in the stored Float64 arithmetic. -/
theorem indexCoreEq (T : FTy) (q : IEEE.SmallRange T) (k : I64) :
    IEEE.indexCore T q k = .ok ((Fl.convert (add_IEEEFloat q.ref
      (mul_IEEEFloat (floatOfInt .f64 (JuliaLean.base.int.sub k q.offset)) q.step))) : FV T) := by
  first
    | rfl
    | (unfold IEEE.indexCore unsafe_getindex_StepRangeLen oftype
       rfl)

theorem getValue (T : FTy) (q : IEEE.SmallRange T) (k : I64) (x : FV T)
    (h1 : 1 ≤ k.val) (h2 : k.val ≤ q.len.val) (h : IEEE.get T q k = .ok x) :
    (Fl.convert (add_IEEEFloat q.ref
      (mul_IEEEFloat (floatOfInt .f64 (JuliaLean.base.int.sub k q.offset)) q.step)) : FV T) =
      x := by
  have h1' : JuliaLean.base.int.leSame (Spec.i64 1) k = true := by
    first
      | simpa [Spec.leI64, Spec.i64_one] using h1
      | (rw [Spec.leI64, Spec.i64_one]
         exact decide_eq_true h1)
  have h2' : JuliaLean.base.int.leSame k q.len = true := by
    first
      | simpa [Spec.leI64] using h2
      | (rw [Spec.leI64]
         exact decide_eq_true h2)
  have hcore : IEEE.indexCore T q k = .ok x := by
    simpa [IEEE.get, h1', h2'] using h
  exact Except.ok.inj ((indexCoreEq T q k).symm.trans hcore)

theorem makeOk (T : FTy) (ref step : FV .f64) (n off : I64) (s : IEEE.SmallRange T)
    (h : IEEE.make T ref step n off = .ok s) : s = ⟨ref, step, n, off⟩ := by
  unfold IEEE.make at h
  split at h
  · cases h
  · split at h
    · cases h
      rfl
    · cases h

/-- Nonzero relative offset: both factors change sign, so the stored sum is the same. -/
theorem reverseValueNegCase (T : FTy) (ref a st : FV .f64) (u v : FV T)
    (ha : a.isnan = false) (hst : st.isfinite = true)
    (hu : (Fl.convert (add_IEEEFloat ref (mul_IEEEFloat a st)) : FV T) = u)
    (hv : (Fl.convert (add_IEEEFloat ref
      (mul_IEEEFloat (Fl.neg a) (neg_IEEEFloat st))) : FV T) = v)
    (hun : u.isnan = false) (hvn : v.isnan = false) : eq_IEEEFloat u v = true := by
  have hmul : mul_IEEEFloat (Fl.neg a) (neg_IEEEFloat st) = mul_IEEEFloat a st := by
    rw [negEq st hst]
    exact (mulEq _ _).trans
      ((floatMulNegNeg a st ha (approxFiniteNotNan hst)).trans (mulEq _ _).symm)
  rw [hmul] at hv
  exact numEqOfParts u v hun hvn (Or.inl (hu.symm.trans hv))

/-- Zero relative offset: the two products are zeros of opposite sign. -/
theorem reverseValueZeroCase (T : FTy) (ref st : FV .f64) (u v : FV T)
    (href : ref.isfinite = true) (hst : st.isfinite = true)
    (hu : (Fl.convert (add_IEEEFloat ref
      (mul_IEEEFloat (Fl.zero false : FV .f64) st)) : FV T) = u)
    (hv : (Fl.convert (add_IEEEFloat ref
      (mul_IEEEFloat (Fl.zero false : FV .f64) (neg_IEEEFloat st))) : FV T) = v)
    (hun : u.isnan = false) (hvn : v.isnan = false) : eq_IEEEFloat u v = true := by
  have hnst : (Fl.neg st).isfinite = true := (approxNegRat (T := .f64) st).1.trans hst
  have hsign : (false != (Fl.neg st).signbit) = !(false != st.signbit) := by
    rw [(approxNegParts (T := .f64) st).2]
    cases st.signbit <;> rfl
  have hp : mul_IEEEFloat (Fl.zero false : FV .f64) st = Fl.zero (false != st.signbit) :=
    (mulEq _ _).trans (floatMulZeroLeft st hst)
  have hp' : mul_IEEEFloat (Fl.zero false : FV .f64) (neg_IEEEFloat st) =
      Fl.zero (!(false != st.signbit)) := by
    rw [negEq st hst]
    exact ((mulEq _ _).trans (floatMulZeroLeft (Fl.neg st) hnst)).trans
      (congrArg (fun b : Bool => (Fl.zero b : FV .f64)) hsign)
  rw [hp, addEq] at hu
  rw [hp', addEq] at hv
  rcases floatAddZeroSign ref href (false != st.signbit) with h | ⟨h1, h2⟩
  · rw [h] at hu
    exact numEqOfParts u v hun hvn (Or.inl (hu.symm.trans hv))
  · exact numEqOfParts u v hun hvn (Or.inr
      ⟨(congrArg (fun z : FV T => z.iszero) hu).symm.trans (convertZeroIsZero T _ h1),
        (congrArg (fun z : FV T => z.iszero) hv).symm.trans (convertZeroIsZero T _ h2)⟩)

theorem smallReverseIndex (T : FTy) (hfmt : (FTy.fmt T == FTy.fmt .f64) = false) :
    SmallReverseIndex T := by
  intro r s hshape hs i j u v hi hj hu hv huf hvf
  have hi1 : 1 ≤ i.val := hi.1
  have hi2 : i.val ≤ r.len.val := hi.2
  have hj1 : 1 ≤ j.val := by omega
  have hj2 : j.val ≤ r.len.val := by omega
  have hlen : JuliaLean.base.int.eqSame r.len (Spec.i64 0) = false := by
    rw [JuliaLean.Proofs.base.int.eqSame_eq, Spec.i64_zero]
    exact decide_eq_false (by omega)
  have hmake : IEEE.make T r.ref (neg_IEEEFloat r.step) r.len
      (JuliaLean.base.int.add (JuliaLean.base.int.sub r.len r.offset) (Spec.i64 1)) =
      .ok s := by
    have h := hs
    unfold reverseSmall at h
    first
      | (simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
         exact h)
      | (rw [hlen] at h
         exact h)
  have hsEq := makeOk T _ _ _ _ s hmake
  have hsref := congrArg (fun q : IEEE.SmallRange T => q.ref) hsEq
  have hsstep : s.step = neg_IEEEFloat r.step :=
    congrArg (fun q : IEEE.SmallRange T => q.step) hsEq
  have hslen := congrArg (fun q : IEEE.SmallRange T => q.len) hsEq
  have hsoff : s.offset =
      JuliaLean.base.int.add (JuliaLean.base.int.sub r.len r.offset) (Spec.i64 1) :=
    congrArg (fun q : IEEE.SmallRange T => q.offset) hsEq
  have hk : (JuliaLean.base.int.sub j (JuliaLean.base.int.add
      (JuliaLean.base.int.sub r.len r.offset) (Spec.i64 1))).val =
      -(JuliaLean.base.int.sub i r.offset).val :=
    Spec.reverseOffsetDifference r.len r.offset i j hshape.2 hi hj
  have hj2s : j.val ≤ s.len.val := by
    rw [hslen]
    exact hj2
  have hu' := getValue T r i u hi1 hi2 hu
  have hv' := getValue T s j v hj1 hj2s hv
  rw [hsref, hsstep, hsoff] at hv'
  have hun : u.isnan = false := approxFiniteNotNan huf
  have hvn : v.isnan = false := approxFiniteNotNan hvf
  have hsum := finiteOfConvert T hfmt _
    ((congrArg (fun z : FV T => z.isfinite) hu').trans huf)
  have hparts := addFiniteParts _ _ hsum
  have hfactors := mulFiniteParts _ _ hparts.2
  by_cases hk0 : (JuliaLean.base.int.sub i r.offset).val = 0
  · have hk0' : (JuliaLean.base.int.sub j (JuliaLean.base.int.add
        (JuliaLean.base.int.sub r.len r.offset) (Spec.i64 1))).val = 0 := by omega
    rw [floatOfIntZero _ hk0] at hu'
    rw [floatOfIntZero _ hk0'] at hv'
    exact reverseValueZeroCase T r.ref r.step u v hparts.1 hfactors.2 hu' hv' hun hvn
  · rw [floatOfIntNeg _ _ hk hk0] at hv'
    exact reverseValueNegCase T r.ref _ r.step u v (approxFiniteNotNan hfactors.1)
      hfactors.2 hu' hv' hun hvn

end SignSymmetry

theorem reverseF16 : ReverseF16 := smallReverseIndex .f16 (by decide)

theorem reverseF32 : ReverseF32 := smallReverseIndex .f32 (by decide)

theorem reverseF16Reasonable : ReverseF16Reasonable := ReverseF16Reasonable_weaken reverseF16

theorem reverseF32Reasonable : ReverseF32Reasonable := ReverseF32Reasonable_weaken reverseF32


def entries : List JuliaLean.Registry.Entry := [
  { id := "gaps-ops-small-reverse-length", juliaFile := "base/range.jl",
    juliaFns := ["reverse(::StepRangeLen{Float16})", "reverse(::StepRangeLen{Float32})"],
    statement := "Every successful Float16 or Float32 StepRangeLen reversal preserves length, including length zero.",
    source := "base/range.jl:1446-1452; reverse array shape invariant",
    status := .proven, prop := ``SmallReverseLength, thm := some ``smallReverseLength },
  { id := "gaps-ops-reverse-float16", juliaFile := "base/range.jl",
    juliaFns := ["reverse(::StepRangeLen{Float16})", "getindex"],
    statement := "Finite indexed values of a Float16 reversal equal those at corresponding reversed original indices.",
    source := "base/range.jl:1446-1452; reverse array value invariant",
    status := .proven, prop := ``ReverseF16, thm := some ``reverseF16,
    rprop := some ``ReverseF16Reasonable, rweaken := some ``ReverseF16Reasonable_weaken,
    rstatus := .proven, rthm := some ``reverseF16Reasonable,
    notes := "Complementary Int64 offsets are exact negatives (Spec.reverseOffsetDifference). A nonzero offset negates both Float64 factors, so the stored sum is bit-identical; a zero offset changes only the sign of a zero product, which the sum and the narrowing keep numerically equal." },
  { id := "gaps-ops-reverse-float32", juliaFile := "base/range.jl",
    juliaFns := ["reverse(::StepRangeLen{Float32})", "getindex"],
    statement := "Finite indexed values of a Float32 reversal equal those at corresponding reversed original indices.",
    source := "base/range.jl:1446-1452; reverse array value invariant",
    status := .proven, prop := ``ReverseF32, thm := some ``reverseF32,
    rprop := some ``ReverseF32Reasonable, rweaken := some ``ReverseF32Reasonable_weaken,
    rstatus := .proven, rthm := some ``reverseF32Reasonable,
    notes := "Complementary Int64 offsets are exact negatives (Spec.reverseOffsetDifference). A nonzero offset negates both Float64 factors, so the stored sum is bit-identical; a zero offset changes only the sign of a zero product, which the sum and the narrowing keep numerically equal." }
]

end JuliaLean.Proofs.base.twiceprecision.gaps.Operations.Reversal
