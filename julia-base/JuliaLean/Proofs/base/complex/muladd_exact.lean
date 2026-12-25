import JuliaLean.Proofs.base.complex.foundations
import JuliaLean.Reasonable

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

namespace JuliaLean.Proofs.base.complex

open JuliaLean JuliaLean.base.complex JuliaLean.Proofs.base.complex

/-- Mathematical multiplication of exact rational specifications, not a Julia callee. -/
def exactProduct (a b : Int × Nat) : Int × Nat :=
  (a.1 * b.1, a.2 * b.2)

/-- Mathematical addition of exact rational specifications, not a Julia callee. -/
def exactSum (a b : Int × Nat) : Int × Nat :=
  (a.1 * (b.2 : Int) + b.1 * (a.2 : Int), a.2 * b.2)

/-- Mathematical subtraction of exact rational specifications, not a Julia callee. -/
def exactDifference (a b : Int × Nat) : Int × Nat :=
  (a.1 * (b.2 : Int) - b.1 * (a.2 : Int), a.2 * b.2)

/-- An exact rational has a finite binary64 representation. The representation
decoder is specification-only; no assumed law about a Julia operation occurs here. -/
def Binary64Representable (q : Int × Nat) : Prop :=
  0 < q.2 ∧ ∃ v : JuliaLean.base.float.FV .f64,
    JuliaLean.Promotion.Fl.isfinite v = true ∧
    (JuliaLean.Promotion.Fl.toRat v).1 * (q.2 : Int) =
      q.1 * ((JuliaLean.Promotion.Fl.toRat v).2 : Int)

end JuliaLean.Proofs.base.complex

namespace JuliaLean.Proofs.base.complex.ArchiveSectionA

open JuliaLean JuliaLean.base.complex JuliaLean.Proofs.base.complex

/-- For all finite binary64 complex inputs whose four products, product difference/sum and final two sums in z*w+x are exactly representable, complex muladd equals the separate computation numerically.
Julia source: base/complex.jl:292,294-295,304-307; base/float.jl:485,487-489,492 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
Julia documentation: base/math.jl:1245-1265; doc/src/manual/complex-and-rational-numbers.md:20-51 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
This invariant may be false; the muladd documentation permits reassociation. A
source-derived witness is z=w=complex(2.0^30,2.0^30), x=complex(1.0,0.0). Exactness constrains the ordinary z*w+x intermediates only; it does not
assume exactness of the different internal fused evaluation, or its conclusion.
The scalar carrier is the installed base.float.FV .f64 (all binary64 bit patterns),
not the distinct old-area BitVec alias ComplexF64. Every subject operation binds
the installed base.float source definition and its source runtime intrinsic.
-/
def MuladdExactF64 : Prop :=
  ∀ (z w x : Complex (JuliaLean.base.float.FV .f64)),
    JuliaLean.Promotion.Fl.isfinite z.re = true →
    JuliaLean.Promotion.Fl.isfinite z.im = true →
    JuliaLean.Promotion.Fl.isfinite w.re = true →
    JuliaLean.Promotion.Fl.isfinite w.im = true →
    JuliaLean.Promotion.Fl.isfinite x.re = true →
    JuliaLean.Promotion.Fl.isfinite x.im = true →
    let zr := JuliaLean.Promotion.Fl.toRat z.re
    let zi := JuliaLean.Promotion.Fl.toRat z.im
    let wr := JuliaLean.Promotion.Fl.toRat w.re
    let wi := JuliaLean.Promotion.Fl.toRat w.im
    let xr := JuliaLean.Promotion.Fl.toRat x.re
    let xi := JuliaLean.Promotion.Fl.toRat x.im
    let rr := exactProduct zr wr
    let ii := exactProduct zi wi
    let ri := exactProduct zr wi
    let ir := exactProduct zi wr
    let realProduct := exactDifference rr ii
    let imagProduct := exactSum ri ir
    Binary64Representable rr →
    Binary64Representable ii →
    Binary64Representable ri →
    Binary64Representable ir →
    Binary64Representable realProduct →
    Binary64Representable imagProduct →
    Binary64Representable (exactSum realProduct xr) →
    Binary64Representable (exactSum imagProduct xi) →
    let fused := muladd_Complex_Complex_Complex
      (@JuliaLean.base.float.muladd_IEEEFloat .f64)
      (@JuliaLean.base.float.neg_IEEEFloat .f64) z w x
    let product := mul_Complex
      (@JuliaLean.base.float.mul_IEEEFloat .f64)
      (@JuliaLean.base.float.sub_IEEEFloat .f64)
      (@JuliaLean.base.float.add_IEEEFloat .f64) z w
    let separate := add_Complex
      (@JuliaLean.base.float.add_IEEEFloat .f64) product x
    JuliaLean.base.float.eq_IEEEFloat fused.re separate.re = true ∧
      JuliaLean.base.float.eq_IEEEFloat fused.im separate.im = true

end JuliaLean.Proofs.base.complex.ArchiveSectionA


section
namespace JuliaLean.Derived.Topic4.Group10

set_option maxRecDepth 4096
set_option exponentiation.threshold 4096

open JuliaLean JuliaLean.base.complex JuliaLean.Proofs.base.complex

/-- The concrete finite binary64 component 2^30. -/
def cmxTwo30 : JuliaLean.base.float.FV .f64 :=
  JuliaLean.Promotion.Fl.ofBits 0x41d0000000000000

/-- A finite representation of the exact component products 2^60. -/
def cmxTwo60 : JuliaLean.base.float.FV .f64 :=
  JuliaLean.Promotion.Fl.ofBits 0x43b0000000000000

/-- A finite representation of the exact imaginary sum 2^61. -/
def cmxTwo61 : JuliaLean.base.float.FV .f64 :=
  JuliaLean.Promotion.Fl.ofBits 0x43c0000000000000

def cmxZero : JuliaLean.base.float.FV .f64 :=
  JuliaLean.Promotion.Fl.ofBits 0

def cmxOne : JuliaLean.base.float.FV .f64 :=
  JuliaLean.Promotion.Fl.ofBits 0x3ff0000000000000

def cmxZ : Complex (JuliaLean.base.float.FV .f64) := ⟨cmxTwo30, cmxTwo30⟩
def cmxX : Complex (JuliaLean.base.float.FV .f64) := ⟨cmxOne, cmxZero⟩

def cmxProduct : Int × Nat :=
  exactProduct (JuliaLean.Promotion.Fl.toRat cmxTwo30)
    (JuliaLean.Promotion.Fl.toRat cmxTwo30)

def cmxRealProduct : Int × Nat := exactDifference cmxProduct cmxProduct
def cmxImagProduct : Int × Nat := exactSum cmxProduct cmxProduct

theorem cmxProductRepresentable : Binary64Representable cmxProduct := by
  exact ⟨by decide, cmxTwo60, by decide, by decide⟩

theorem cmxRealProductRepresentable : Binary64Representable cmxRealProduct := by
  exact ⟨by decide, cmxZero, by decide, by decide⟩

theorem cmxImagProductRepresentable : Binary64Representable cmxImagProduct := by
  exact ⟨by decide, cmxTwo61, by decide, by decide⟩

theorem cmxRealSumRepresentable :
    Binary64Representable (exactSum cmxRealProduct (JuliaLean.Promotion.Fl.toRat cmxOne)) := by
  exact ⟨by decide, cmxOne, by decide, by decide⟩

theorem cmxImagSumRepresentable :
    Binary64Representable (exactSum cmxImagProduct (JuliaLean.Promotion.Fl.toRat cmxZero)) := by
  exact ⟨by decide, cmxTwo61, by decide, by decide⟩

/-- The installed complex fused evaluation loses the final unit in the real component. -/
theorem cmxComputationsDiffer :
    let fused := muladd_Complex_Complex_Complex
      (@JuliaLean.base.float.muladd_IEEEFloat .f64)
      (@JuliaLean.base.float.neg_IEEEFloat .f64) cmxZ cmxZ cmxX
    let product := mul_Complex
      (@JuliaLean.base.float.mul_IEEEFloat .f64)
      (@JuliaLean.base.float.sub_IEEEFloat .f64)
      (@JuliaLean.base.float.add_IEEEFloat .f64) cmxZ cmxZ
    let separate := add_Complex (@JuliaLean.base.float.add_IEEEFloat .f64) product cmxX
    JuliaLean.base.float.eq_IEEEFloat fused.re separate.re = false := by
  decide

/-- complex-muladd-exact-v2: the public Julia witness uses z=w=(2^30,2^30), x=(1,0).
All eight exactness premises hold; fused and separate real components are 0 and 1. -/
theorem ComplexMuladdExactV2_refuted : ¬ JuliaLean.Proofs.base.complex.ArchiveSectionA.MuladdExactF64 := by
  intro h
  have hresult := h cmxZ cmxZ cmxX
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    cmxProductRepresentable cmxProductRepresentable cmxProductRepresentable cmxProductRepresentable
    cmxRealProductRepresentable cmxImagProductRepresentable
    cmxRealSumRepresentable cmxImagSumRepresentable
  have he := hresult.1
  rw [cmxComputationsDiffer] at he
  cases he

end JuliaLean.Derived.Topic4.Group10
end

namespace JuliaLean.Proofs.base.complex.ArchiveSectionA

open JuliaLean JuliaLean.base.complex JuliaLean.Proofs.base.complex
open JuliaLean.Reasonable JuliaLean.Derived.Topic4.Group10

private theorem numerical_cmx_two30_reasonable : ReasonableFl cmxTwo30 := by
  right
  right
  decide

private theorem numerical_cmx_one_reasonable : ReasonableFl cmxOne := by
  right
  right
  decide

private theorem numerical_cmx_zero_reasonable : ReasonableFl cmxZero := by
  right
  left
  decide

def MuladdExactF64Reasonable : Prop :=
  ∀ (z w x : Complex (JuliaLean.base.float.FV .f64)),
    ReasonableFl z.re → ReasonableFl z.im →
    ReasonableFl w.re → ReasonableFl w.im →
    ReasonableFl x.re → ReasonableFl x.im →
    JuliaLean.Promotion.Fl.isfinite z.re = true →
    JuliaLean.Promotion.Fl.isfinite z.im = true →
    JuliaLean.Promotion.Fl.isfinite w.re = true →
    JuliaLean.Promotion.Fl.isfinite w.im = true →
    JuliaLean.Promotion.Fl.isfinite x.re = true →
    JuliaLean.Promotion.Fl.isfinite x.im = true →
    let zr := JuliaLean.Promotion.Fl.toRat z.re
    let zi := JuliaLean.Promotion.Fl.toRat z.im
    let wr := JuliaLean.Promotion.Fl.toRat w.re
    let wi := JuliaLean.Promotion.Fl.toRat w.im
    let xr := JuliaLean.Promotion.Fl.toRat x.re
    let xi := JuliaLean.Promotion.Fl.toRat x.im
    let rr := exactProduct zr wr
    let ii := exactProduct zi wi
    let ri := exactProduct zr wi
    let ir := exactProduct zi wr
    let realProduct := exactDifference rr ii
    let imagProduct := exactSum ri ir
    Binary64Representable rr →
    Binary64Representable ii →
    Binary64Representable ri →
    Binary64Representable ir →
    Binary64Representable realProduct →
    Binary64Representable imagProduct →
    Binary64Representable (exactSum realProduct xr) →
    Binary64Representable (exactSum imagProduct xi) →
    let fused := muladd_Complex_Complex_Complex
      (@JuliaLean.base.float.muladd_IEEEFloat .f64)
      (@JuliaLean.base.float.neg_IEEEFloat .f64) z w x
    let product := mul_Complex
      (@JuliaLean.base.float.mul_IEEEFloat .f64)
      (@JuliaLean.base.float.sub_IEEEFloat .f64)
      (@JuliaLean.base.float.add_IEEEFloat .f64) z w
    let separate := add_Complex
      (@JuliaLean.base.float.add_IEEEFloat .f64) product x
    JuliaLean.base.float.eq_IEEEFloat fused.re separate.re = true ∧
      JuliaLean.base.float.eq_IEEEFloat fused.im separate.im = true

theorem MuladdExactF64Reasonable_weaken :
    MuladdExactF64 → MuladdExactF64Reasonable := by
  intro h z w x _ _ _ _ _ _
  apply h z w x

theorem MuladdExactF64Reasonable_refuted : ¬ MuladdExactF64Reasonable := by
  intro h
  have hresult := h cmxZ cmxZ cmxX
    numerical_cmx_two30_reasonable numerical_cmx_two30_reasonable
    numerical_cmx_two30_reasonable numerical_cmx_two30_reasonable
    numerical_cmx_one_reasonable numerical_cmx_zero_reasonable
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    cmxProductRepresentable cmxProductRepresentable cmxProductRepresentable cmxProductRepresentable
    cmxRealProductRepresentable cmxImagProductRepresentable
    cmxRealSumRepresentable cmxImagSumRepresentable
  have he := hresult.1
  rw [cmxComputationsDiffer] at he
  cases he

end JuliaLean.Proofs.base.complex.ArchiveSectionA
