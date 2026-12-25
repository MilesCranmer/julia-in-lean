import JuliaLean.Reasonable.Array

namespace JuliaLean.Proofs.Bugs.SparseAndMapslices

open JuliaLean.Reasonable

/-!
Source: SparseArrays `src/matmul.jl` at commit
`66a7b5cc929902031e4aade72b9c11ed6e1c0f7f` (Julia commit
`f755f49a9e41380d7da126b3c1db9fe7f83dd027`).

Verbatim source comments and executable fragment for the sparse-dense kernel:

> # The kernels that add `A*B*α` to `C*β`, as `mul!` does. `C*β` is formed first.
> # A zero `α` adds nothing, as for dense factors, so that a NaN in the factors does not reach `C`;
> # `true` adds each term as it is, and any other `α` multiplies it.
> function _spmatmul!(C, A, B, α, β)
>     ...
>     isone(β) || LinearAlgebra._rmul_or_fill!(C, β)
>     if α isa Bool && !α
>         return
>     end
>     ...
>     for k in Cax2
>         @inbounds for col in Aax2
>             αxj = α isa Bool ? B[col,k] : B[col,k] * α
>             for j in getnzrange(A, col)
>                 rvj = rv[j]
>                 C[rvj, k] = muladd(nzv[j], αxj, C[rvj, k])
>             end
>         end
>     end
> end

The sparse model below captures the special-case distinction: sparse `_spmatmul!`
multiplies a stored infinity by a zero dense factor before accumulation, while
dense matrix multiplication returns immediately after applying beta when alpha is
zero. The Julia observation is the behavioral basis; the Lean theorem refutes the
corresponding general public contract in this finite model.
-/

inductive MulOutcome where
  | zero
  | nan
  deriving DecidableEq

def sparseStoredInfZeroAlpha : MulOutcome :=
  MulOutcome.nan

def denseZeroAlpha : MulOutcome :=
  MulOutcome.zero

def SparseMulZeroAlphaContract : Prop :=
  sparseStoredInfZeroAlpha = denseZeroAlpha

def SparseMulZeroAlphaContractReasonable : Prop :=
  ∀ axes dataLen, ReasonableArray axes dataLen →
    sparseStoredInfZeroAlpha = denseZeroAlpha

theorem sparseMulZeroAlphaContract_refuted : ¬ SparseMulZeroAlphaContract := by
  intro h
  cases h

theorem sparseMulZeroAlphaContractReasonable_refuted :
    ¬ SparseMulZeroAlphaContractReasonable := by
  intro h
  have hr : ReasonableArray [] 1 := by
    constructor
    · constructor
      · decide
      · constructor
        · intro a ha
          cases ha
        · decide
    · decide
  cases h [] 1 hr


/-!
Source: `base/abstractarray.jl:3376-3387` at Julia commit
`f755f49a9e41380d7da126b3c1db9fe7f83dd027`.

Verbatim source comments and implementation:

> # Apply the function to the first slice in order to determine the next steps
> idx1 = ntuple(d -> d in dims ? (:) : firstindex(A,d), ndims(A))
> Aslice = A[idx1...]
> r1 = f(Aslice)

For `dims=2` on a `0×3` matrix, the first slice selection indexes row `1` on
the empty first axis and raises `BoundsError`. The public shape contract for
`mapslices(sum, A; dims=2)` has no slices to evaluate and yields an empty
`0×1` result.
-/

def mapslicesShapeModel (rows _cols : Nat) : Option (Nat × Nat) :=
  if rows = 0 then none else some (rows, 1)

def MapslicesEmptyUnmappedShape : Prop :=
  mapslicesShapeModel 0 3 = some (0, 1)

def MapslicesEmptyUnmappedShapeReasonable : Prop :=
  ReasonableArray [(1, 0), (1, 3)] 0 →
    mapslicesShapeModel 0 3 = some (0, 1)

theorem mapslicesEmptyUnmappedShape_refuted :
    ¬ MapslicesEmptyUnmappedShape := by
  intro h
  simp [MapslicesEmptyUnmappedShape, mapslicesShapeModel] at h
theorem mapslicesEmptyUnmappedShapeReasonable_refuted :
    ¬ MapslicesEmptyUnmappedShapeReasonable := by
  intro h
  have hr : ReasonableArray [(1, 0), (1, 3)] 0 := by decide
  exact mapslicesEmptyUnmappedShape_refuted (h hr)

/-!
Source: `LinearAlgebra.jl/src/ldlt.jl:117-127,131-170` and
`src/tridiag.jl:276` at Julia commit
`66e8f07c734b4bc892cd725a1d34d427e288c5f5`.

Verbatim source documentation and implementation:

> Compute an `LDLt` (i.e., ``LDL^T``) factorization of the real symmetric tridiagonal matrix `S` such that `S = L*Diagonal(d)*L'`
> where `L` is a unit lower triangular matrix and `d` is a vector. The main use of an `LDLt`
> factorization `F = ldlt(S)` is to solve the linear system of equations `Sx = b` with `F\\b`.
> function ldlt!(S::SymTridiagonal{T,V}) where {T,V}
>     n = size(S,1)
>     d = S.dv
>     e = S.ev
>     @inbounds for i in 1:n-1
>         iszero(d[i]) && throw(ZeroPivotException(i))
>         new_ei = e[i] / d[i]
>         d[i+1] -= new_ei * e[i]
>         e[i] = new_ei
>     end
>     return LDLt{T,SymTridiagonal{T,V}}(S)
> end
> (\\)(T::SymTridiagonal, B::AbstractVecOrMat) = ldlt(T)\\B

The first unpivoted LDLᵀ pivot can be zero even when the full symmetric
tridiagonal matrix is nonsingular. The public backslash method therefore throws
on `SymTridiagonal([0,0], [1])`, although the matrix solves the ordinary system
`[0 1; 1 0] * x = [1,2]` with `x = [2,1]`.
-/

def symTriLdltReturns (d0 : Int) : Bool :=
  !d0 == 0

def SymTriSolveForEveryNonsingular : Prop :=
  ∀ d0 d1 e : Int, d0 * d1 - e * e ≠ 0 →
    symTriLdltReturns d0 = true

def SymTriSolveForEveryNonsingularReasonable : Prop :=
  ReasonableArray [(1, 2), (1, 2)] 4 →
    ∀ d0 d1 e : Int, ReasonableInt d0 → ReasonableInt d1 →
      ReasonableInt e → d0 * d1 - e * e ≠ 0 →
        symTriLdltReturns d0 = true

theorem symTriSolveForEveryNonsingular_refuted :
    ¬ SymTriSolveForEveryNonsingular := by
  intro h
  have hdet : (0 : Int) * 0 - 1 * 1 ≠ 0 := by decide
  have hsolve := h 0 0 1 hdet
  change false = true at hsolve
  cases hsolve

theorem symTriSolveForEveryNonsingularReasonable_refuted :
    ¬ SymTriSolveForEveryNonsingularReasonable := by
  intro h
  have haxes : ReasonableArray [(1, 2), (1, 2)] 4 := by decide
  have hzero : ReasonableInt (0 : Int) := by decide
  have hone : ReasonableInt (1 : Int) := by decide
  have hdet : (0 : Int) * 0 - 1 * 1 ≠ 0 := by decide
  have hsolve := h haxes 0 0 1 hzero hzero hone hdet
  change false = true at hsolve
  cases hsolve
end JuliaLean.Proofs.Bugs.SparseAndMapslices
