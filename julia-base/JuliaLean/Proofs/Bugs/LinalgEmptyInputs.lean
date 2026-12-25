import JuliaLean.Core
import JuliaLean.Reasonable
import JuliaLean.Reasonable.Array

/-!
# Refuted contracts: LinearAlgebra, SparseArrays, and Sort

Source-faithful Lean 4 models and formal refutations (full and reasonable-input tiers)
for ordinary 1-based Julia Base / stdlib bugs against pinned Julia master
`f755f49a9e41380d7da126b3c1db9fe7f83dd027`.
-/

namespace JuliaLean.Proofs.Bugs.LinalgEmptyInputs

open JuliaLean JuliaLean.Reasonable

/-!
## 1. `LinearAlgebra.dot(x, H::UpperHessenberg, y)`: `1×1` unconditionally indexes `x[2]` and `H[2,1]`

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `stdlib/LinearAlgebra/src/hessenberg.jl:379-408`:
  ```julia
  function dot(x::AbstractVector, H::UpperHessenberg, y::AbstractVector)
      require_one_based_indexing(x, y)
      m = size(H, 1)
      (length(x) == m == length(y)) || throw(DimensionMismatch())
      if iszero(m)
          return zero(dot(zero(eltype(x)), zero(eltype(H)), zero(eltype(y))))
      end
      x₁ = x[1]
      r = dot(x₁, H[1,1], y[1])
      r += dot(x[2], H[2,1], y[1])
      @inbounds for j in 2:m-1
          yj = y[j]
          if !iszero(yj)
              temp = adjoint(H[1,j]) * x₁
              @simd for i in 2:j+1
                  temp += adjoint(H[i,j]) * x[i]
              end
              r += dot(temp, yj)
          end
      end
      ym = y[m]
      if !iszero(ym)
          temp = adjoint(H[1,m]) * x₁
          @simd for i in 2:m
              temp += adjoint(H[i,m]) * x[i]
          end
          r += dot(temp, ym)
      end
      return r
  end
  ```

After guarding `iszero(m)`, `dot` immediately executes `r += dot(x[2], H[2,1], y[1])`
without checking `m == 1`. For any `1×1` `UpperHessenberg` matrix and 1-element vectors
`x`, `y`, this throws `BoundsError: attempt to access 1-element Vector{...} at index [2]`
(and even if that line were skipped, lines 399-406 would re-add column `m = 1`).
-/
namespace LinearAlgebraUpperHessenbergDot1x1Oob

/-- Outcome of evaluating 3-argument `dot(x, H::UpperHessenberg, y)`. -/
inductive DotOutcome where
  | ok (val : Int)
  | dimensionMismatch
  | boundsError (len : Nat) (idx : Nat)
  deriving DecidableEq, Repr

/-- Helper: 1-based lookup in a list of `Int`, returning `0` if out of bounds (caller guards bounds). -/
def get1 (xs : List Int) (i : Nat) : Int :=
  xs.getD (i - 1) 0

/-- Helper: 1-based `(i, j)` lookup in an `m × m` row-major matrix represented as `List (List Int)`. -/
def matGet1 (M : List (List Int)) (i j : Nat) : Int :=
  (M.getD (i - 1) []).getD (j - 1) 0

/-- Sum of `f k` for `k ∈ [lo, hi]` (inclusive, 1-based). -/
def sumRange (lo hi : Nat) (f : Nat → Int) : Int :=
  if hi < lo then 0
  else (List.range (hi - lo + 1)).foldl (fun acc d => acc + f (lo + d)) 0

/-- Mathematical 3-argument bilinear form `x' * Matrix(UpperHessenberg(H)) * y` over `Int`
(summing only entries `(i, j)` with `1 ≤ i ≤ min(j + 1, m)`). -/
def denseUpperHessenbergDot (x : List Int) (H : List (List Int)) (y : List Int) : Int :=
  let m := H.length
  sumRange 1 m fun j =>
    let iMax := min (j + 1) m
    sumRange 1 iMax fun i => get1 x i * matGet1 H i j * get1 y j

-- Source: stdlib/LinearAlgebra/src/hessenberg.jl:379-408 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- function dot(x::AbstractVector, H::UpperHessenberg, y::AbstractVector)
--     require_one_based_indexing(x, y)
--     m = size(H, 1)
--     (length(x) == m == length(y)) || throw(DimensionMismatch())
--     if iszero(m)
--         return zero(dot(zero(eltype(x)), zero(eltype(H)), zero(eltype(y))))
--     end
--     x₁ = x[1]
--     r = dot(x₁, H[1,1], y[1])
--     r += dot(x[2], H[2,1], y[1])
--     @inbounds for j in 2:m-1 ...
--     ym = y[m] ...
/-- Source-faithful model of `dot(x, H::UpperHessenberg, y)` over real `Int` inputs. -/
def upperHessenbergDotActual (x : List Int) (H : List (List Int)) (y : List Int) : DotOutcome :=
  let m := H.length
  if x.length != m || y.length != m then
    .dimensionMismatch
  else if m == 0 then
    .ok 0
  else
    let x1 := get1 x 1
    let r0 := x1 * matGet1 H 1 1 * get1 y 1
    -- Line 388: `r += dot(x[2], H[2,1], y[1])` executes unconditionally without checking `m == 1`
    if x.length < 2 then
      .boundsError x.length 2
    else
      let r1 := r0 + get1 x 2 * matGet1 H 2 1 * get1 y 1
      let rMid :=
        r1 + sumRange 2 (m - 1) fun j =>
          let yj := get1 y j
          if yj == 0 then 0
          else
            let temp := matGet1 H 1 j * x1 + sumRange 2 (j + 1) (fun i => matGet1 H i j * get1 x i)
            temp * yj
      let ym := get1 y m
      let rFinal :=
        if ym == 0 then rMid
        else
          let temp := matGet1 H 1 m * x1 + sumRange 2 m (fun i => matGet1 H i m * get1 x i)
          rMid + temp * ym
      .ok rFinal

/-- Public contract: for every conforming square `m × m` matrix `H` and vectors `x`, `y` of
length `m`, `dot(x, UpperHessenberg(H), y)` succeeds and agrees with `dot(x, Matrix(UpperHessenberg(H)), y)`. -/
def UpperHessenbergDotMatchesDense : Prop :=
  ∀ (x : List Int) (H : List (List Int)) (y : List Int),
    (∀ row ∈ H, row.length = H.length) →
    x.length = H.length →
    y.length = H.length →
    upperHessenbergDotActual x H y = .ok (denseUpperHessenbergDot x H y)

/-- Reasonable-input tier of `UpperHessenbergDotMatchesDense`: 1-based `ReasonableShape` and
`ReasonableInt` entries. -/
def UpperHessenbergDotMatchesDenseReasonable : Prop :=
  ∀ (x : List Int) (H : List (List Int)) (y : List Int),
    ReasonableShape [Int.ofNat H.length, Int.ofNat H.length] →
    (∀ v ∈ x, ReasonableInt v) →
    (∀ v ∈ y, ReasonableInt v) →
    (∀ row ∈ H, ∀ v ∈ row, ReasonableInt v) →
    (∀ row ∈ H, row.length = H.length) →
    x.length = H.length →
    y.length = H.length →
    upperHessenbergDotActual x H y = .ok (denseUpperHessenbergDot x H y)

theorem upperHessenbergDotMatchesDense_weaken :
    UpperHessenbergDotMatchesDense → UpperHessenbergDotMatchesDenseReasonable :=
  fun h x H y _ _ _ _ hsq hx hy => h x H y hsq hx hy

/-- Sanity check: `0×0` returns `.ok 0`, matching dense `dot`. -/
theorem upperHessenbergDot_0x0_ok :
    upperHessenbergDotActual [] [] [] = .ok 0 ∧
    denseUpperHessenbergDot [] [] [] = 0 := by
  decide

/-- Sanity check: `2×2` succeeds and agrees with dense `dot`. -/
theorem upperHessenbergDot_2x2_ok :
    upperHessenbergDotActual [1, 2] [[3, 4], [5, 6]] [7, 8] =
      .ok (denseUpperHessenbergDot [1, 2] [[3, 4], [5, 6]] [7, 8]) := by
  decide

/-- Sanity check: `3×3` succeeds and agrees with dense `dot` (ignoring sub-subdiagonal `(3,1)`). -/
theorem upperHessenbergDot_3x3_ok :
    upperHessenbergDotActual [1, 2, 3] [[1, 2, 3], [4, 5, 6], [99, 7, 8]] [2, 3, 4] =
      .ok (denseUpperHessenbergDot [1, 2, 3] [[1, 2, 3], [4, 5, 6], [99, 7, 8]] [2, 3, 4]) := by
  decide

/-- Witness: `dot([1], UpperHessenberg([3;;]), [2])` crashes with `BoundsError` at index `[2]`
instead of returning `6`. -/
theorem upperHessenbergDot_1x1_oob :
    upperHessenbergDotActual [1] [[3]] [2] = .boundsError 1 2 ∧
    denseUpperHessenbergDot [1] [[3]] [2] = 6 := by
  decide

theorem upperHessenbergDotMatchesDense_reasonable_refuted :
    ¬ UpperHessenbergDotMatchesDenseReasonable := by
  intro h
  have heq := h [1] [[3]] [2] (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
  have hact : upperHessenbergDotActual [1] [[3]] [2] = .boundsError 1 2 :=
    upperHessenbergDot_1x1_oob.1
  rw [hact] at heq
  cases heq

theorem upperHessenbergDotMatchesDense_refuted :
    ¬ UpperHessenbergDotMatchesDense :=
  fun h => upperHessenbergDotMatchesDense_reasonable_refuted
    (upperHessenbergDotMatchesDense_weaken h)

end LinearAlgebraUpperHessenbergDot1x1Oob

/-!
## 2. `LinearAlgebra.LAPACK`: complex Hermitian `syevr!`, `_syev!`, `_syevd!` pass illegal leading dimension `0` for `0×0` matrices

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `stdlib/LinearAlgebra/src/lapack.jl:5665-5690` (`_syev!` / `ZHEEV` / `CHEEV`):
  ```julia
  n = checksquare(A)
  ...
  ccall((@blasfunc($syev), libblastrampoline), Cvoid, ...,
        jobz, uplo, n, A, stride(A,2), W, work, lwork, rwork, info, 1, 1)
  ```
- `stdlib/LinearAlgebra/src/lapack.jl:5705-5765` (`syevr!` / `ZHEEVR` / `CHEEVR`):
  ```julia
  lda = max(1,stride(A,2))
  ...
  if jobz == 'N'
      ldz = 1
      Z = similar(A, $elty, ldz, 0)
  elseif jobz == 'V'
      ldz = n
      Z = similar(A, $elty, ldz, range == 'I' ? iu - il + 1 : n)
  end
  ```
- `stdlib/LinearAlgebra/src/lapack.jl:5779-5812` (`_syevd!` / `ZHEEVD` / `CHEEVD`):
  ```julia
  n = checksquare(A)
  lda = max(1, stride(A,2))
  ...
  ccall((@blasfunc($syevd), liblapack), Cvoid, ...,
        jobz, uplo, n, A, stride(A,2),
        W, work, lwork, rwork, lrwork, iwork, liwork, info, 1, 1)
  ```

For a `0×0` complex Hermitian matrix (`n = 0`, `stride(A, 2) = 0`), LAPACK's Fortran
argument validation requires `LDA >= max(1, N)` (arg #5 in `ZHEEV`/`ZHEEVD`) and
`LDZ >= max(1, N)` when `JOBZ == 'V'` (arg #15 in `ZHEEVR`). All three wrappers pass `0`,
causing `ArgumentError: invalid argument #15/#5 to LAPACK call` across `eigen`, `eigvecs`,
`svd`, `schur`, `exp`, `log`, `sqrt`, and `cbrt` on `Hermitian(zeros(ComplexF64, 0, 0))`
and `Hermitian(zeros(ComplexF32, 0, 0))`.
-/
namespace LinearAlgebraHermitianComplexEmptyEigenLapack

/-- LAPACK complex Hermitian eigensolver driver. -/
inductive HermDriver where
  | syevr
  | syev
  | syevd
  deriving DecidableEq, Repr

/-- Outcome of calling a complex Hermitian LAPACK eigensolver wrapper. -/
inductive LapackOutcome where
  | ok (n : Nat)
  | invalidArg (argPos : Nat)
  deriving DecidableEq, Repr

-- Source: stdlib/LinearAlgebra/src/lapack.jl:5681, 5719-5728, 5785, 5800 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- _syev!:  ccall(..., jobz, uplo, n, A, stride(A,2), ...)                      -> arg #5 = stride(A,2)
-- syevr!:  lda = max(1, stride(A,2)); if jobz == 'V' ldz = n end               -> arg #15 = ldz = n
-- _syevd!: lda = max(1, stride(A,2)); ccall(..., jobz, uplo, n, A, stride(A,2), ...) -> arg #5 = stride(A,2)
/-- Source-faithful model of leading-dimension validation in complex `LAPACK.syevr!`,
`LAPACK._syev!`, and `LAPACK._syevd!` for a square `n × n` matrix with column stride `stride2`
and eigenvector flag `wantVecs` (`jobz = 'V'` vs `'N'`). -/
def complexHermLapackActual (drv : HermDriver) (wantVecs : Bool) (n stride2 : Nat) : LapackOutcome :=
  let minLd := max 1 n
  match drv with
  | .syevr =>
      let lda := max 1 stride2
      let ldz := if wantVecs then n else 1
      if lda < minLd then .invalidArg 6
      else if wantVecs && ldz < minLd then .invalidArg 15
      else if !wantVecs && ldz < 1 then .invalidArg 15
      else .ok n
  | .syev =>
      let lda := stride2
      if lda < minLd then .invalidArg 5
      else .ok n
  | .syevd =>
      let _ldaUnused := max 1 stride2
      let lda := stride2
      if lda < minLd then .invalidArg 5
      else .ok n

/-- Public contract: for any contiguous column-major `n × n` complex Hermitian matrix
(`stride(A, 2) = n`), all three complex Hermitian LAPACK wrappers (`syevr!`, `_syev!`,
`_syevd!`) pass valid LAPACK leading dimensions and succeed for both `jobz = 'N'` and `'V'`. -/
def ComplexHermitianLapackValid : Prop :=
  ∀ (drv : HermDriver) (wantVecs : Bool) (n : Nat),
    complexHermLapackActual drv wantVecs n n = .ok n

/-- Reasonable-input tier of `ComplexHermitianLapackValid` (`ReasonableShape [n, n]`). -/
def ComplexHermitianLapackValidReasonable : Prop :=
  ∀ (drv : HermDriver) (wantVecs : Bool) (n : Nat),
    ReasonableShape [Int.ofNat n, Int.ofNat n] →
    complexHermLapackActual drv wantVecs n n = .ok n

theorem complexHermitianLapackValid_weaken :
    ComplexHermitianLapackValid → ComplexHermitianLapackValidReasonable :=
  fun h drv wv n _ => h drv wv n

/-- Sanity check: `1×1` and `2×2` succeed for all three drivers. -/
theorem complexHermLapack_nonempty_ok :
    complexHermLapackActual .syevr true 1 1 = .ok 1 ∧
    complexHermLapackActual .syev true 1 1 = .ok 1 ∧
    complexHermLapackActual .syevd true 1 1 = .ok 1 ∧
    complexHermLapackActual .syevr false 0 0 = .ok 0 := by
  decide

/-- Witness 1 (`eigen`/`eigvecs`/`exp`/`log`/`sqrt`/`svd`/`schur` on `Hermitian(zeros(ComplexF64, 0, 0))`):
`syevr!` with `jobz = 'V'` passes `ldz = 0 < 1`, failing LAPACK argument #15. -/
theorem complexHermLapack_syevr_empty_arg15 :
    complexHermLapackActual .syevr true 0 0 = .invalidArg 15 := by
  decide

/-- Witness 2 (`LAPACK.syev!('V', 'U', zeros(ComplexF64, 0, 0))`): passes `lda = 0 < 1`, failing arg #5. -/
theorem complexHermLapack_syev_empty_arg5 :
    complexHermLapackActual .syev true 0 0 = .invalidArg 5 := by
  decide

/-- Witness 3 (`LAPACK.syevd!('V', 'U', zeros(ComplexF64, 0, 0))`): ignores `lda = max(1, stride(A, 2))`
and passes `stride(A, 2) = 0 < 1`, failing arg #5. -/
theorem complexHermLapack_syevd_empty_arg5 :
    complexHermLapackActual .syevd true 0 0 = .invalidArg 5 := by
  decide

theorem complexHermitianLapackValid_reasonable_refuted :
    ¬ ComplexHermitianLapackValidReasonable := by
  intro h
  have heq := h .syevr true 0 (by decide)
  rw [complexHermLapack_syevr_empty_arg15] at heq
  cases heq

theorem complexHermitianLapackValid_refuted :
    ¬ ComplexHermitianLapackValid :=
  fun h => complexHermitianLapackValid_reasonable_refuted
    (complexHermitianLapackValid_weaken h)

end LinearAlgebraHermitianComplexEmptyEigenLapack

/-!
## 3. `LinearAlgebra.LAPACK.trevc!`: `eigen`/`eigvecs` on `0×0` triangular matrices pass `ldt = 0` (`DTREVC3`/`ZTREVC3` arg #6)

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `stdlib/LinearAlgebra/src/lapack.jl:3824-3859` (real `DTREVC3`/`STREVC3`):
  ```julia
  n, mm = checksquare(T), size(VL, 2)
  ldt, ldvl, ldvr = stride(T, 2), stride(VL, 2), stride(VR, 2)
  ...
  ccall((@blasfunc($trevc), libblastrampoline), Cvoid, ...,
      side, howmny, select, n, T, ldt, VL, ldvl, VR, ldvr, mm, m, work, lwork, info, 1, 1)
  ```
- `stdlib/LinearAlgebra/src/lapack.jl:3967-4005` (complex `ZTREVC3`/`CTREVC3`):
  ```julia
  n, mm = checksquare(T), size(VL, 2)
  ldt, ldvl, ldvr = stride(T, 2), stride(VL, 2), stride(VR, 2)
  ...
  ccall((@blasfunc($trevc), libblastrampoline), Cvoid, ...,
      side, howmny, select, n, T, ldt, VL, ldvl, VR, ldvr, mm, m, work, lwork, rwork, lrwork, info, 1, 1)
  ```

Both real and complex `LAPACK.trevc!` omit `max(1, ...)` on `ldt`, `ldvl`, and `ldvr`.
For any `0×0` triangular matrix (`UpperTriangular`, `LowerTriangular`, `UnitUpperTriangular`,
`UnitLowerTriangular` of `Float32`, `Float64`, `ComplexF32`, or `ComplexF64`), `stride(T, 2) = 0`,
violating LAPACK's `LDT >= max(1, N)` requirement and throwing
`ArgumentError: invalid argument #6 to LAPACK call`.
-/
namespace LinearAlgebraTriangularEmptyEigenTrevcLapack

/-- Eigenvector side selector for `LAPACK.trevc!`. -/
inductive TrevcSide where
  | left
  | right
  | both
  deriving DecidableEq, Repr

/-- Outcome of `LAPACK.trevc!` leading-dimension validation. -/
inductive TrevcOutcome where
  | ok (n : Nat)
  | invalidArg (argPos : Nat)
  deriving DecidableEq, Repr

-- Source: stdlib/LinearAlgebra/src/lapack.jl:3833-3834, 3972-3973 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- n, mm = checksquare(T), size(VL, 2)
-- ldt, ldvl, ldvr = stride(T, 2), stride(VL, 2), stride(VR, 2)
/-- Source-faithful model of `LAPACK.trevc!` (both real `DTREVC3`/`STREVC3` and complex
`ZTREVC3`/`CTREVC3`) leading-dimension checks against LAPACK's preconditions:
arg #6 `LDT >= max(1, N)`, arg #8 `LDVL >= (left/both ? max(1, N) : 1)`,
arg #10 `LDVR >= (right/both ? max(1, N) : 1)`. -/
def trevcActual (isComplex : Bool) (side : TrevcSide) (n strideT strideVL strideVR : Nat) : TrevcOutcome :=
  let _ := isComplex
  let ldt := strideT
  let ldvl := strideVL
  let ldvr := strideVR
  let needL := side == .left || side == .both
  let needR := side == .right || side == .both
  if ldt < max 1 n then .invalidArg 6
  else if ldvl < (if needL then max 1 n else 1) then .invalidArg 8
  else if ldvr < (if needR then max 1 n else 1) then .invalidArg 10
  else .ok n

/-- Public contract: for any contiguous column-major `n × n` real or complex triangular matrix
(`stride(T, 2) = stride(VL, 2) = stride(VR, 2) = n`), `LAPACK.trevc!` (backing `eigen` and
`eigvecs` on `AbstractTriangular`) satisfies all LAPACK leading-dimension preconditions. -/
def TrevcTriangularValid : Prop :=
  ∀ (isComplex : Bool) (side : TrevcSide) (n : Nat),
    trevcActual isComplex side n n n n = .ok n

/-- Reasonable-input tier of `TrevcTriangularValid` (`ReasonableShape [n, n]`). -/
def TrevcTriangularValidReasonable : Prop :=
  ∀ (isComplex : Bool) (side : TrevcSide) (n : Nat),
    ReasonableShape [Int.ofNat n, Int.ofNat n] →
    trevcActual isComplex side n n n n = .ok n

theorem trevcTriangularValid_weaken :
    TrevcTriangularValid → TrevcTriangularValidReasonable :=
  fun h ic side n _ => h ic side n

/-- Sanity check: `1×1` and `3×3` triangular matrices pass all LAPACK checks. -/
theorem trevc_nonempty_ok :
    trevcActual false .right 1 1 1 1 = .ok 1 ∧
    trevcActual true .right 3 3 3 3 = .ok 3 := by
  decide

/-- Witness: `0×0` real and complex triangular matrices fail LAPACK arg #6 (`ldt = 0 < 1`). -/
theorem trevc_empty_arg6 :
    trevcActual false .right 0 0 0 0 = .invalidArg 6 ∧
    trevcActual true .right 0 0 0 0 = .invalidArg 6 ∧
    trevcActual false .both 0 0 0 0 = .invalidArg 6 := by
  decide

theorem trevcTriangularValid_reasonable_refuted :
    ¬ TrevcTriangularValidReasonable := by
  intro h
  have heq := h false .right 0 (by decide)
  rw [trevc_empty_arg6.1] at heq
  cases heq

theorem trevcTriangularValid_refuted :
    ¬ TrevcTriangularValid :=
  fun h => trevcTriangularValid_reasonable_refuted
    (trevcTriangularValid_weaken h)

end LinearAlgebraTriangularEmptyEigenTrevcLapack

/-!
## 4. `LinearAlgebra.rank(::SVD)` & `nullspace(::SVD)`: empty SVD indexes `S.S[1]` out of bounds

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `stdlib/LinearAlgebra/src/svd.jl:275-278`:
  ```julia
  function rank(S::SVD; atol::Number=zero(eltype(S.S)), rtol::Real = (min(size(S)...)*eps(real(float(eltype(S))))))
      tol = max(atol, rtol*S.S[1])
      count(>(tol), S.S)
  end
  ```
- `stdlib/LinearAlgebra/src/svd.jl:643-647`:
  ```julia
  function nullspace(F::SVD; atol::Number=zero(real(eltype(F))), rtol::Real = (min(size(F.U, 1), size(F.V, 1))*eps(real(float(oneunit(eltype(F))))))*iszero(atol))
      r = rank(F; atol, rtol)
      indstart = r + 1 # nullspace starts after the numerical rank + 1
      return copy((@view F.Vt[indstart:end,:])')
  end
  ```

Unlike `rank(A::AbstractMatrix)` (`generic.jl:1130`, which returns `0` immediately when
`isempty(A)`), `rank(S::SVD)` unconditionally indexes `S.S[1]`. For any `0×0`, `0×n`, or
`m×0` matrix `A`, `svd(A)` has `length(S.S) == 0`, so both `rank(svd(A))` and
`nullspace(svd(A))` throw `BoundsError: attempt to access 0-element Vector{Float64} at index [1]`.
-/
namespace LinearAlgebraSvdEmptyRankNullspaceOob

/-- Outcome of `rank(F::SVD)` or `size(nullspace(F::SVD), 2)`. -/
inductive SvdRankOutcome where
  | ok (val : Nat)
  | boundsError (len : Nat) (idx : Nat)
  deriving DecidableEq, Repr

/-- Reference numerical rank matching `rank(A::AbstractMatrix)` (`generic.jl:1129-1134`):
returns `0` when `svs` is empty, otherwise counts singular values strictly greater than
`max(atol, rtol * svs[1])`. -/
def svdRankSpec (svs : List Int) (atol rtol : Int) : Nat :=
  match svs with
  | [] => 0
  | s1 :: _ =>
      let tol := max atol (rtol * s1)
      svs.countP (fun s => decide (s > tol))

-- Source: stdlib/LinearAlgebra/src/svd.jl:275-278 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- function rank(S::SVD; atol::Number=zero(eltype(S.S)), rtol::Real = ...)
--     tol = max(atol, rtol*S.S[1])
--     count(>(tol), S.S)
-- end
/-- Source-faithful model of `rank(S::SVD; atol, rtol)`. -/
def svdRankActual (svs : List Int) (atol rtol : Int) : SvdRankOutcome :=
  match svs with
  | [] => .boundsError 0 1
  | s1 :: _ =>
      let tol := max atol (rtol * s1)
      .ok (svs.countP (fun s => decide (s > tol)))

-- Source: stdlib/LinearAlgebra/src/svd.jl:643-647 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- function nullspace(F::SVD; atol=..., rtol=...)
--     r = rank(F; atol, rtol)
--     indstart = r + 1
--     return copy((@view F.Vt[indstart:end,:])')
-- end
/-- Source-faithful model of the column dimension of `nullspace(F::SVD; atol, rtol)` for an
`m × n` matrix whose SVD has singular value vector `svs` (`svs.length = min m n`). -/
def svdNullspaceColsActual (n : Nat) (svs : List Int) (atol rtol : Int) : SvdRankOutcome :=
  match svdRankActual svs atol rtol with
  | .boundsError len idx => .boundsError len idx
  | .ok r => .ok (n - r)

/-- Public contract: for every `m × n` SVD with `svs.length = min m n` and nonnegative
tolerances `atol, rtol`, `rank(F)` returns `svdRankSpec svs atol rtol` and `nullspace(F)`
returns a basis with `n - rank(F)` columns. -/
def SvdRankAndNullspaceValid : Prop :=
  ∀ (m n : Nat) (svs : List Int) (atol rtol : Int),
    svs.length = min m n →
    0 ≤ atol →
    0 ≤ rtol →
    svdRankActual svs atol rtol = .ok (svdRankSpec svs atol rtol) ∧
    svdNullspaceColsActual n svs atol rtol = .ok (n - svdRankSpec svs atol rtol)

/-- Reasonable-input tier of `SvdRankAndNullspaceValid`. -/
def SvdRankAndNullspaceValidReasonable : Prop :=
  ∀ (m n : Nat) (svs : List Int) (atol rtol : Int),
    ReasonableShape [Int.ofNat m, Int.ofNat n] →
    (∀ s ∈ svs, ReasonableInt s) →
    ReasonableInt atol →
    ReasonableInt rtol →
    svs.length = min m n →
    0 ≤ atol →
    0 ≤ rtol →
    svdRankActual svs atol rtol = .ok (svdRankSpec svs atol rtol) ∧
    svdNullspaceColsActual n svs atol rtol = .ok (n - svdRankSpec svs atol rtol)

theorem svdRankAndNullspaceValid_weaken :
    SvdRankAndNullspaceValid → SvdRankAndNullspaceValidReasonable :=
  fun h m n svs atol rtol _ _ _ _ hlen ha hr => h m n svs atol rtol hlen ha hr

/-- Sanity check: nonempty `2×3` SVD computes rank `2` and nullspace dimension `1`. -/
theorem svdRank_2x3_ok :
    svdRankActual [5, 2] 0 0 = .ok 2 ∧
    svdNullspaceColsActual 3 [5, 2] 0 0 = .ok 1 := by
  decide

/-- Witnesses: `0×0`, `0×3`, and `3×0` SVDs crash with `BoundsError` at index `[1]` for both
default (`rtol = 0`) and explicit (`rtol = 1`) tolerances. -/
theorem svdRank_empty_oob :
    svdRankActual [] 0 0 = .boundsError 0 1 ∧
    svdRankActual [] 0 1 = .boundsError 0 1 ∧
    svdNullspaceColsActual 3 [] 0 0 = .boundsError 0 1 ∧
    svdRankSpec [] 0 0 = 0 := by
  decide

theorem svdRankAndNullspaceValid_reasonable_refuted :
    ¬ SvdRankAndNullspaceValidReasonable := by
  intro h
  have ⟨hr, _⟩ := h 0 3 [] 0 0 (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
  rw [svdRank_empty_oob.1] at hr
  cases hr

theorem svdRankAndNullspaceValid_refuted :
    ¬ SvdRankAndNullspaceValid :=
  fun h => svdRankAndNullspaceValid_reasonable_refuted
    (svdRankAndNullspaceValid_weaken h)

end LinearAlgebraSvdEmptyRankNullspaceOob

/-!
## 5. `SparseArrays.norm(::SparseVector, p)`: `missing` entry with `p < 0` crashes with `TypeError`

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `stdlib/SparseArrays/src/sparsevector.jl:1598-1602`:
  ```julia
  function norm(x::SparseVectorOrView, p::Real=2)
      r = norm(nonzeros(x), p)
      # a negative `p` makes an entry that is not stored decide the norm
      return p < 0 && length(x) > nnz(x) && !isnan(r) ? zero(r) : r
  end
  ```
- Compare `stdlib/SparseArrays/src/linalg.jl:862-867` (`SparseMatrixCSC`):
  ```julia
  function norm(A::SparseMatrixCSCOrView, p::Real=2)
      v = nzvalview(A)
      r = norm(v, p)
      # an implicit zero makes a norm with p < 0 zero, but `min` keeps a stored NaN
      return p < 0 && length(v) < length(A) ? min(r, zero(r)) : r
  end
  ```

When `x = sparsevec([1], Union{Float64, Missing}[missing], 3)` and `p < 0` (such as
`p = -Inf`, `-2`, or `-1`), `r = norm(nonzeros(x), p) === missing`. Evaluating `!isnan(r)`
produces `missing` (Julia's three-valued logic), and using `missing` in the `&&`/ternary
boolean condition throws `TypeError: non-boolean (Missing) used in boolean context`.
Both dense `norm(Vector(x), p)` and `norm(SparseMatrixCSC(...), p)` return `missing`.
-/
namespace SparseArraysSparseVectorMissingNormNegInfTypeError

/-- Value domain for `r = norm(nonzeros(x), p)` with `Union{Float64, Missing}` entries. -/
inductive NormVal where
  | finite (mag : Nat)
  | nan
  | missing
  deriving DecidableEq, Repr

/-- Julia three-valued boolean (`Bool` or `Missing`). -/
inductive TriBool where
  | btrue
  | bfalse
  | bmissing
  deriving DecidableEq, Repr

/-- Outcome of `norm(x, p)`. -/
inductive NormOutcome where
  | ok (val : NormVal)
  | typeError
  deriving DecidableEq, Repr

/-- Julia `isnan(r)` on `Union{Float64, Missing}` (`isnan(missing) === missing`). -/
def juliaIsNaN : NormVal → TriBool
  | .finite _ => .bfalse
  | .nan => .btrue
  | .missing => .bmissing

/-- Julia `!b` on `Union{Bool, Missing}` (`!missing === missing`). -/
def juliaNot : TriBool → TriBool
  | .btrue => .bfalse
  | .bfalse => .btrue
  | .bmissing => .bmissing

/-- Julia `zero(r)` on `Union{Float64, Missing}` (`zero(missing) === missing`). -/
def juliaZero : NormVal → NormVal
  | .finite _ => .finite 0
  | .nan => .finite 0
  | .missing => .missing

/-- Julia `min(a, b)` on `Union{Float64, Missing}`: `missing` propagates over all values,
`NaN` propagates over finite numbers. -/
def juliaMin : NormVal → NormVal → NormVal
  | .missing, _ => .missing
  | _, .missing => .missing
  | .nan, _ => .nan
  | _, .nan => .nan
  | .finite a, .finite b => .finite (min a b)

-- Source: stdlib/SparseArrays/src/sparsevector.jl:1598-1602 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- function norm(x::SparseVectorOrView, p::Real=2)
--     r = norm(nonzeros(x), p)
--     return p < 0 && length(x) > nnz(x) && !isnan(r) ? zero(r) : r
-- end
/-- Source-faithful model of `norm(x::SparseVector, p)` when `r = norm(nonzeros(x), p)`. -/
def sparseVecNormActual (len nnz : Nat) (pNeg : Bool) (r : NormVal) : NormOutcome :=
  if pNeg && len > nnz then
    match juliaNot (juliaIsNaN r) with
    | .btrue => .ok (juliaZero r)
    | .bfalse => .ok r
    | .bmissing => .typeError
  else
    .ok r

-- Source: stdlib/SparseArrays/src/linalg.jl:862-867 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- function norm(A::SparseMatrixCSCOrView, p::Real=2)
--     v = nzvalview(A)
--     r = norm(v, p)
--     return p < 0 && length(v) < length(A) ? min(r, zero(r)) : r
-- end
/-- Dense / `SparseMatrixCSC` reference semantics for `norm(x, p)`. -/
def sparseNormDenseSpec (len nnz : Nat) (pNeg : Bool) (r : NormVal) : NormOutcome :=
  if pNeg && nnz < len then
    .ok (juliaMin r (juliaZero r))
  else
    .ok r

/-- Public contract: `norm(x::SparseVector, p)` agrees with dense / `SparseMatrixCSC` `norm`
for all valid sparse vectors (`nnz ≤ len`), norm orders `p`, and stored-nonzero norm values
(including `NaN` and `missing`). -/
def SparseVectorNormMatchesDense : Prop :=
  ∀ (len nnz : Nat) (pNeg : Bool) (r : NormVal),
    nnz ≤ len →
    sparseVecNormActual len nnz pNeg r = sparseNormDenseSpec len nnz pNeg r

/-- Reasonable-input tier of `SparseVectorNormMatchesDense` (`ReasonableShape [len]`). -/
def SparseVectorNormMatchesDenseReasonable : Prop :=
  ∀ (len nnz : Nat) (pNeg : Bool) (r : NormVal),
    ReasonableShape [Int.ofNat len] →
    nnz ≤ len →
    sparseVecNormActual len nnz pNeg r = sparseNormDenseSpec len nnz pNeg r

theorem sparseVectorNormMatchesDense_weaken :
    SparseVectorNormMatchesDense → SparseVectorNormMatchesDenseReasonable :=
  fun h len nnz pNeg r _ hle => h len nnz pNeg r hle

/-- Sanity check: finite and `NaN` nonzero norms match dense `norm` for `p < 0`. -/
theorem sparseVecNorm_finite_nan_ok :
    sparseVecNormActual 3 1 true (.finite 5) = .ok (.finite 0) ∧
    sparseVecNormActual 3 1 true .nan = .ok .nan ∧
    sparseVecNormActual 3 1 false .missing = .ok .missing := by
  decide

/-- Witness: `x = sparsevec([1], Union{Float64, Missing}[missing], 3)` with `p = -Inf` (`p < 0`,
`len = 3 > nnz = 1`) throws `TypeError`, whereas dense `norm(Vector(x), -Inf)` returns `missing`. -/
theorem sparseVecNorm_missing_neginf_typeerror :
    sparseVecNormActual 3 1 true .missing = .typeError ∧
    sparseNormDenseSpec 3 1 true .missing = .ok .missing := by
  decide

theorem sparseVectorNormMatchesDense_reasonable_refuted :
    ¬ SparseVectorNormMatchesDenseReasonable := by
  intro h
  have heq := h 3 1 true .missing (by decide) (by decide)
  rw [sparseVecNorm_missing_neginf_typeerror.1, sparseVecNorm_missing_neginf_typeerror.2] at heq
  cases heq

theorem sparseVectorNormMatchesDense_refuted :
    ¬ SparseVectorNormMatchesDense :=
  fun h => sparseVectorNormMatchesDense_reasonable_refuted
    (sparseVectorNormMatchesDense_weaken h)

end SparseArraysSparseVectorMissingNormNegInfTypeError

/-!
## 6. `Base.sortperm`: `sortperm_int_range` fast path silently drops `dims` and arbitrary unknown keyword arguments

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `base/sort.jl:1966-1994`:
  ```julia
  function sortperm(A::AbstractArray;
                    alg::Algorithm=DEFAULT_UNSTABLE,
                    lt=isless,
                    by=identity,
                    rev::Union{Bool,Nothing}=nothing,
                    order::Ordering=Forward,
                    scratch::Union{Vector{<:Integer}, Nothing}=nothing,
                    dims...) #to optionally specify dims argument
      if rev === true
          _sortperm(A; alg, order=ord(lt, by, true, order), scratch, dims...)
      else
          _sortperm(A; alg, order=ord(lt, by, nothing, order), scratch, dims...)
      end
  end
  function _sortperm(A::AbstractArray; alg, order, scratch, dims...)
      if order === Forward && isa(A,Vector) && eltype(A)<:Integer
          n = length(A)
          if n > 1
              min, max = extrema(A)
              (diff, o1) = sub_with_overflow(max, min)
              (rangelen, o2) = add_with_overflow(diff, oneunit(diff))
              if !(o1 || o2)::Bool && rangelen < div(n,2)
                  return sortperm_int_range(A, rangelen, min)
              end
          end
      end
      ix = copymutable(LinearIndices(A))
      sort!(ix; alg, order = Perm(order, vec(A)), scratch, dims...)
  end
  ```

Because `sortperm` collects trailing kwargs in `dims...` and forwards them to `_sortperm`,
which returns `sortperm_int_range(A, rangelen, min)` BEFORE calling `sort!(ix; ..., dims...)`,
any vector of integers whose value range satisfies `max - min + 1 < div(length(A), 2)`
silently accepts invalid `dims` (such as `dims=99` or `dims=0`) AND completely unknown
keyword arguments (such as `totally_bogus=42`), whereas other vectors throw `MethodError`.
-/
namespace SortSortpermIntRangeIgnoresKwargs

/-- Extra keyword argument passed in `dims...` to `sortperm(A::Vector{Int}; dims...)`. -/
structure ExtraKwarg where
  name : String
  val : Int
  deriving DecidableEq, Repr

/-- Outcome of `sortperm(A::Vector{Int}; extraKwargs...)`. -/
inductive SortpermOutcome where
  | ok (perm : List Nat)
  | kwargRejected (kwName : String)
  deriving DecidableEq, Repr

/-- Compute the stable 1-based sorting permutation of a `List Int` by insertion sort on `(val, idx)`. -/
def insertPair (p : Int × Nat) : List (Int × Nat) → List (Int × Nat)
  | [] => [p]
  | q :: qs =>
      if p.1 < q.1 || (p.1 == q.1 && p.2 < q.2) then p :: q :: qs
      else q :: insertPair p qs

def stableSortPerm (xs : List Int) : List Nat :=
  let indexed := (List.range xs.length).map fun i => (xs.getD i 0, i + 1)
  (indexed.foldl (fun acc p => insertPair p acc) []).map Prod.snd

/-- Minimum and maximum of a nonempty `List Int`. -/
def listMinMax : List Int → Option (Int × Int)
  | [] => none
  | x :: xs =>
      some (xs.foldl (fun (lo, hi) v => (min lo v, max hi v)) (x, x))

-- Source: base/sort.jl:1980-1994 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- function _sortperm(A::AbstractArray; alg, order, scratch, dims...)
--     if order === Forward && isa(A,Vector) && eltype(A)<:Integer
--         n = length(A)
--         if n > 1
--             min, max = extrema(A)
--             ...
--             if !(o1 || o2)::Bool && rangelen < div(n,2)
--                 return sortperm_int_range(A, rangelen, min)
--             end
--         end
--     end
--     ix = copymutable(LinearIndices(A))
--     sort!(ix; alg, order = Perm(order, vec(A)), scratch, dims...)
-- end
/-- Source-faithful model of `sortperm(A::Vector{Int}; extraKwargs...)` for default `Forward`
ordering. On a 1D `Vector`, `sort!(ix::Vector; dims=...)` does NOT accept `dims` or any
unknown keyword argument, so reaching `sort!` rejects any non-empty `extraKwargs`. -/
def sortpermVectorActual (A : List Int) (extraKwargs : List ExtraKwarg) : SortpermOutcome :=
  let n := A.length
  if n > 1 then
    match listMinMax A with
    | some (lo, hi) =>
        let rangelen := hi - lo + 1
        if rangelen < Int.ofNat (n / 2) then
          -- Fast path returns before forwarding `extraKwargs` to `sort!`
          .ok (stableSortPerm A)
        else
          match extraKwargs with
          | [] => .ok (stableSortPerm A)
          | kw :: _ => .kwargRejected kw.name
    | none =>
        match extraKwargs with
        | [] => .ok []
        | kw :: _ => .kwargRejected kw.name
  else
    match extraKwargs with
    | [] => .ok (stableSortPerm A)
    | kw :: _ => .kwargRejected kw.name

/-- Public contract: passing an unknown keyword argument (or an unsupported `dims` keyword on
a 1D `Vector`) to `sortperm(A; kw=...)` must always be rejected regardless of the values in `A`. -/
def SortpermRejectsUnknownKwargs : Prop :=
  ∀ (A : List Int) (kw : ExtraKwarg),
    kw.name ≠ "dims" ∨ kw.val ≠ 1 →
    ∃ rejected, sortpermVectorActual A [kw] = .kwargRejected rejected

/-- Reasonable-input tier of `SortpermRejectsUnknownKwargs`. -/
def SortpermRejectsUnknownKwargsReasonable : Prop :=
  ∀ (A : List Int) (kw : ExtraKwarg),
    ReasonableShape [Int.ofNat A.length] →
    (∀ v ∈ A, ReasonableInt v) →
    ReasonableInt kw.val →
    (kw.name ≠ "dims" ∨ kw.val ≠ 1) →
    ∃ rejected, sortpermVectorActual A [kw] = .kwargRejected rejected

theorem sortpermRejectsUnknownKwargs_weaken :
    SortpermRejectsUnknownKwargs → SortpermRejectsUnknownKwargsReasonable :=
  fun h A kw _ _ _ hbad => h A kw hbad

/-- Sanity check: `[1, 2, 3]` rejects both `dims=99` and `totally_bogus=42`. -/
theorem sortperm_wide_range_rejects_kwargs :
    sortpermVectorActual [1, 2, 3] [{ name := "dims", val := 99 }] = .kwargRejected "dims" ∧
    sortpermVectorActual [1, 2, 3] [{ name := "totally_bogus", val := 42 }] = .kwargRejected "totally_bogus" := by
  decide

/-- Witnesses: `[1, 2, 1, 2, 1, 2]` (`n = 6`, `rangelen = 2 < div(6, 2) = 3`) silently ignores
both `dims=99` and `totally_bogus=42`, returning `[1, 3, 5, 2, 4, 6]`. -/
theorem sortperm_int_range_ignores_kwargs :
    sortpermVectorActual [1, 2, 1, 2, 1, 2] [{ name := "dims", val := 99 }] = .ok [1, 3, 5, 2, 4, 6] ∧
    sortpermVectorActual [1, 2, 1, 2, 1, 2] [{ name := "totally_bogus", val := 42 }] = .ok [1, 3, 5, 2, 4, 6] := by
  decide

theorem sortpermRejectsUnknownKwargs_reasonable_refuted :
    ¬ SortpermRejectsUnknownKwargsReasonable := by
  intro h
  have ⟨rej, hrej⟩ := h [1, 2, 1, 2, 1, 2] { name := "totally_bogus", val := 42 }
    (by decide) (by decide) (by decide) (Or.inl (by decide))
  rw [sortperm_int_range_ignores_kwargs.2] at hrej
  cases hrej

theorem sortpermRejectsUnknownKwargs_refuted :
    ¬ SortpermRejectsUnknownKwargs :=
  fun h => sortpermRejectsUnknownKwargs_reasonable_refuted
    (sortpermRejectsUnknownKwargs_weaken h)

end SortSortpermIntRangeIgnoresKwargs

/-!
## 7. `LinearAlgebra.Givens`: `lmul!` and `rmul!` omit lower-bound (`>= 1`) checks before `@inbounds`, causing heap corruption and `SIGSEGV`

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `stdlib/LinearAlgebra/src/givens.jl:288-298`:
  ```julia
  function givens(f::T, g::T, i1::Integer, i2::Integer) where T
      if i1 == i2
          throw(ArgumentError("Indices must be distinct."))
      end
      c, s, r = givensAlgorithm(f, g)
      if i1 > i2
          s = -conj(s)
          i1, i2 = i2, i1
      end
      Givens(i1, i2, c, s), r
  end
  ```
- `stdlib/LinearAlgebra/src/givens.jl:351-376`:
  ```julia
  @inline function lmul!(G::Givens, A::AbstractVecOrMat)
      require_one_based_indexing(A)
      m, n = size(A, 1), size(A, 2)
      if G.i2 > m
          throw(DimensionMismatch("column indices for rotation are outside the matrix"))
      end
      @inbounds for i = 1:n
          a1, a2 = A[G.i1,i], A[G.i2,i]
          A[G.i1,i] =       G.c *a1 + G.s*a2
          A[G.i2,i] = -conj(G.s)*a1 + G.c*a2
      end
      return A
  end
  @inline function rmul!(A::AbstractMatrix, G::Givens)
      require_one_based_indexing(A)
      m, n = size(A, 1), size(A, 2)
      if G.i2 > n
          throw(DimensionMismatch("column indices for rotation are outside the matrix"))
      end
      @inbounds for i = 1:m
          a1, a2 = A[i,G.i1], A[i,G.i2]
          A[i,G.i1] = a1*G.c - a2*G.s'
          A[i,G.i2] = a1*G.s + a2*G.c
      end
      return A
  end
  ```

Neither `givens(f, g, i1, i2)` (nor the `Givens(i1, i2, c, s)` constructor) requires
`i1 >= 1` or `i2 >= 1`, and `lmul!` / `rmul!` only check `G.i2 > m` / `G.i2 > n` before
entering `@inbounds` loops. For any `i1 <= 0` with `i2 <= m` (such as `givens(1.0, 2.0, 0, 1)`
or `givens(1.0, 2.0, -1000000000, 1)`), `lmul!` and `rmul!` perform `@inbounds` out-of-bounds
reads and writes at negative/zero offsets, silently corrupting live memory outside a `SubArray`
view (`view(X, 2:3, 1:2)` / `view(X2, 1:2, 2:3)`) and crashing with `SIGSEGV` (`signal 11`).
-/
namespace LinearAlgebraGivensNonpositiveIndexOob

/-- Direction of in-place Givens rotation application (`lmul!(G, A)` vs `rmul!(A, G)`). -/
inductive GivensSide where
  | left
  | right
  deriving DecidableEq, Repr

/-- Outcome of `givens(f, g, i1, i2)` followed by `lmul!(G, A)` or `rmul!(A, G)` on an
`m × n` 1-based matrix `A`. -/
inductive GivensOutcome where
  | ok
  | argError
  | dimMismatch
  | oobInbounds (rowOrColIdx : Int) (dimLen : Nat)
  deriving DecidableEq, Repr

-- Source: stdlib/LinearAlgebra/src/givens.jl:288-298, 351-376 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- givens: rejects only `i1 == i2`, swaps if `i1 > i2`, constructs `Givens(i1, i2, c, s)`
-- lmul!:  if G.i2 > m throw(DimensionMismatch) else @inbounds for i = 1:n access A[G.i1, i], A[G.i2, i]
-- rmul!:  if G.i2 > n throw(DimensionMismatch) else @inbounds for i = 1:m access A[i, G.i1], A[i, G.i2]
/-- Source-faithful model of `givens(f, g, i1, i2)` followed by `lmul!(G, A)` or `rmul!(A, G)`
tracking whether every `@inbounds` index lies within `1..dimLen`. -/
def givensApplyActual (side : GivensSide) (i1 i2 : Int) (m n : Nat) : GivensOutcome :=
  if i1 == i2 then
    .argError
  else
    let (gi1, gi2) := if i1 > i2 then (i2, i1) else (i1, i2)
    let (rotDim, loopLen) :=
      match side with
      | .left => (m, n)
      | .right => (n, m)
    if gi2 > Int.ofNat rotDim then
      .dimMismatch
    else if loopLen == 0 then
      .ok
    else if gi1 < 1 || gi1 > Int.ofNat rotDim then
      .oobInbounds gi1 rotDim
    else if gi2 < 1 || gi2 > Int.ofNat rotDim then
      .oobInbounds gi2 rotDim
    else
      .ok

/-- Memory-safety contract for `givens` + `lmul!`/`rmul!`: no call via the public API
(`givens(f, g, i1, i2)` followed by `lmul!(G, A)` or `rmul!(A, G)`) may ever reach an
`@inbounds` out-of-bounds read/write; out-of-range rotation indices must be rejected cleanly
with `ArgumentError` or `DimensionMismatch`. -/
def GivensApplyAlwaysInbounds : Prop :=
  ∀ (side : GivensSide) (i1 i2 : Int) (m n : Nat),
    ∀ idx dimLen, givensApplyActual side i1 i2 m n ≠ .oobInbounds idx dimLen

/-- Reasonable-input tier of `GivensApplyAlwaysInbounds` (`ReasonableInt` indices and
`ReasonableShape [m, n]`). -/
def GivensApplyAlwaysInboundsReasonable : Prop :=
  ∀ (side : GivensSide) (i1 i2 : Int) (m n : Nat),
    ReasonableInt i1 →
    ReasonableInt i2 →
    ReasonableShape [Int.ofNat m, Int.ofNat n] →
    ∀ idx dimLen, givensApplyActual side i1 i2 m n ≠ .oobInbounds idx dimLen

theorem givensApplyAlwaysInbounds_weaken :
    GivensApplyAlwaysInbounds → GivensApplyAlwaysInboundsReasonable :=
  fun h side i1 i2 m n _ _ _ idx dimLen => h side i1 i2 m n idx dimLen

/-- Sanity checks: valid 1-based indices succeed; `i2 > m` throws `DimensionMismatch`;
`i1 == i2` throws `ArgumentError`. -/
theorem givens_valid_and_upper_oob_ok :
    givensApplyActual .left 1 2 3 3 = .ok ∧
    givensApplyActual .left 5 6 2 2 = .dimMismatch ∧
    givensApplyActual .left 1 1 3 3 = .argError := by
  decide

/-- Witnesses: `givens(1.0, 2.0, 0, 1)` on `2×2` (`lmul!` and `rmul!`) and
`givens(1.0, 2.0, -2, 1)` on `3×3` reach `@inbounds` out-of-bounds reads and writes. -/
theorem givens_nonpositive_index_oob :
    givensApplyActual .left 0 1 2 2 = .oobInbounds 0 2 ∧
    givensApplyActual .right 0 1 2 2 = .oobInbounds 0 2 ∧
    givensApplyActual .left (-2) 1 3 3 = .oobInbounds (-2) 3 := by
  decide

theorem givensApplyAlwaysInbounds_reasonable_refuted :
    ¬ GivensApplyAlwaysInboundsReasonable := by
  intro h
  have hne := h .left 0 1 2 2 (by decide) (by decide) (by decide) 0 2
  exact hne givens_nonpositive_index_oob.1

theorem givensApplyAlwaysInbounds_refuted :
    ¬ GivensApplyAlwaysInbounds :=
  fun h => givensApplyAlwaysInbounds_reasonable_refuted
    (givensApplyAlwaysInbounds_weaken h)

end LinearAlgebraGivensNonpositiveIndexOob

/-!
## 8. `LinearAlgebra.ordschur` / `LAPACK.trsen!` / `LAPACK.tgsen!`: unchecked `length(select)` causes Fortran heap buffer over-read

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `stdlib/LinearAlgebra/src/schur.jl:265-288, 376-402`:
  ```julia
  _ordschur!(T::StridedMatrix{Ty}, Z::StridedMatrix{Ty}, select::Union{Vector{Bool},BitVector}) where {Ty<:BlasFloat} =
      LinearAlgebra.LAPACK.trsen!(convert(Vector{BlasInt}, select), T, Z)[1:3]
  ```
- `stdlib/LinearAlgebra/src/lapack.jl:6934-6966` (real `DTRSEN`/`STRSEN`) & `7090-7126` (complex `ZTRSEN`/`CTRSEN`):
  ```julia
  n = checksquare(T)
  ...
  select = convert(Array{BlasInt}, select)
  ccall((@blasfunc($trsen), libblastrampoline), Cvoid, ...,
        job, compq, select, n, T, ldt, Q, ldq, ...)
  ```
- `stdlib/LinearAlgebra/src/lapack.jl:6992-7025` (real `DTGSEN`/`STGSEN`) & `7143-7180` (complex `ZTGSEN`/`CTGSEN`):
  ```julia
  n, nt, nq, nz = checksquare(S, T, Q, Z)
  ...
  select = convert(Array{BlasInt}, select)
  ccall((@blasfunc($tgsen), libblastrampoline), Cvoid, ...,
        0, 1, 1, select, n, S, lds, T, ...)
  ```

Neither `ordschur` / `ordschur!` nor `LAPACK.trsen!` / `LAPACK.tgsen!` checks
`length(select) == n` before passing the raw `Ptr{BlasInt}` pointer for `select` and
matrix dimension `n` to Fortran LAPACK (`DTRSEN`/`ZTRSEN`/`DTGSEN`/`ZTGSEN`), which reads
all `n` elements `SELECT(1..N)`. When `length(select) < n` (for example `ordschur(F, Bool[])`
or `ordschur(F, [true])` on a `3×3` `Schur` or `GeneralizedSchur`), LAPACK reads
`n - length(select)` words past the end of `select`'s heap allocation and reorders the
eigenvalues using unallocated heap memory (e.g., `ordschur(F3, Bool[]).values == [2.0, 3.0, 1.0]`).
-/
namespace LinearAlgebraOrdschurSelectBufferOverread

/-- Variant of `ordschur`: standard Schur (`trsen!`) vs generalized Schur (`tgsen!`). -/
inductive OrdschurKind where
  | schur
  | generalizedSchur
  deriving DecidableEq, Repr

/-- Outcome of `ordschur(F, select)` / `LAPACK.trsen!` / `LAPACK.tgsen!` with respect to
foreign-function memory safety on `select::Vector{BlasInt}`. -/
inductive OrdschurOutcome where
  | ok
  | dimMismatch
  | ffiBufferOverread (selectLen : Nat) (requiredLen : Nat)
  deriving DecidableEq, Repr

-- Source: stdlib/LinearAlgebra/src/lapack.jl:6934-6966, 6992-7025, 7090-7180 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- Neither `trsen!` nor `tgsen!` checks `length(select) == n` before `ccall` passing `(select, n)`.
-- Fortran `DTRSEN`/`ZTRSEN`/`DTGSEN`/`ZTGSEN` reads `SELECT(1:N)`.
/-- Source-faithful model of `ordschur(F, select)` (and underlying `LAPACK.trsen!` /
`LAPACK.tgsen!`) checking whether Fortran reads past the `select` buffer. -/
def ordschurActual (kind : OrdschurKind) (n selectLen : Nat) : OrdschurOutcome :=
  let _ := kind
  -- Neither `schur.jl` nor `lapack.jl` validates `selectLen == n` before calling LAPACK.
  if selectLen < n then
    .ffiBufferOverread selectLen n
  else
    .ok

/-- Public memory-safety and dimension contract: `ordschur(F, select)` must reject any
`select` whose length differs from `size(F, 1)` with `DimensionMismatch`, and must never
pass an undersized `select` buffer to LAPACK (causing a foreign-function heap over-read). -/
def OrdschurSelectBoundsChecked : Prop :=
  ∀ (kind : OrdschurKind) (n selectLen : Nat),
    selectLen ≠ n →
    ordschurActual kind n selectLen = .dimMismatch

/-- Reasonable-input tier of `OrdschurSelectBoundsChecked` (`ReasonableShape`). -/
def OrdschurSelectBoundsCheckedReasonable : Prop :=
  ∀ (kind : OrdschurKind) (n selectLen : Nat),
    ReasonableShape [Int.ofNat n, Int.ofNat n] →
    ReasonableShape [Int.ofNat selectLen] →
    selectLen ≠ n →
    ordschurActual kind n selectLen = .dimMismatch

theorem ordschurSelectBoundsChecked_weaken :
    OrdschurSelectBoundsChecked → OrdschurSelectBoundsCheckedReasonable :=
  fun h k n sl _ _ hne => h k n sl hne

/-- Witnesses: `ordschur(F3, Bool[])` (`selectLen = 0 < 3`) and `ordschur(F3, [true])`
(`selectLen = 1 < 3`) for both `Schur` and `GeneralizedSchur` trigger an FFI heap over-read
in LAPACK `trsen!` / `tgsen!`. -/
theorem ordschur_short_select_overread :
    ordschurActual .schur 3 0 = .ffiBufferOverread 0 3 ∧
    ordschurActual .schur 3 1 = .ffiBufferOverread 1 3 ∧
    ordschurActual .generalizedSchur 3 0 = .ffiBufferOverread 0 3 := by
  decide

theorem ordschurSelectBoundsChecked_reasonable_refuted :
    ¬ OrdschurSelectBoundsCheckedReasonable := by
  intro h
  have heq := h .schur 3 0 (by decide) (by decide) (by decide)
  rw [ordschur_short_select_overread.1] at heq
  cases heq

theorem ordschurSelectBoundsChecked_refuted :
    ¬ OrdschurSelectBoundsChecked :=
  fun h => ordschurSelectBoundsChecked_reasonable_refuted
    (ordschurSelectBoundsChecked_weaken h)

end LinearAlgebraOrdschurSelectBufferOverread

/-!
## 9. `LinearAlgebra.LAPACK.geev!` and `ggev!`: `0×0` matrices pass illegal `ldvl = 0` / `ldvr = 0`

Pinned source (`f755f49a9e41380d7da126b3c1db9fe7f83dd027`):
- `stdlib/LinearAlgebra/src/lapack.jl:1725-1772` (`geev!` for `DGEEV`/`SGEEV`/`ZGEEV`/`CGEEV`):
  ```julia
  # complex (line 1754):
  jobvl, jobvr, n, A, max(1,stride(A,2)), W, VL, n, VR, n, work, lwork, rwork, info, 1, 1
  # real (line 1762):
  jobvl, jobvr, n, A, max(1,stride(A,2)), WR, WI, VL, n, VR, n, work, lwork, info, 1, 1
  ```
- `stdlib/LinearAlgebra/src/lapack.jl:2304-2355` (real `DGGEV`/`SGGEV`) & `2519-2565` (complex `ZGGEV`/`CGGEV`):
  ```julia
  if jobvl == 'V'
      ldvl = n
  elseif jobvl == 'N'
      ldvl = 1
  ...
  if jobvr == 'V'
      ldvr = n
  elseif jobvr == 'N'
      ldvr = 1
  ```

For a `0×0` matrix (`n = 0`), LAPACK requires `LDVL >= 1` and `LDVR >= 1` (even when `N = 0`
or `JOBVL = 'N'`). `LAPACK.geev!` passes `n = 0` unconditionally (failing with arg `#9` for
real `DGEEV`/`SGEEV` and arg `#8` for complex `ZGEEV`/`CGEEV`), and `LAPACK.ggev!` sets
`ldvl = n = 0` when `jobvl == 'V'` (failing with arg `#12` for real `DGGEV`/`SGGEV` and
arg `#11` for complex `ZGGEV`/`CGEEV`).
-/
namespace LinearAlgebraLapackGeevGgevEmptyLdvlError

/-- LAPACK unsymmetric eigensolver driver (`geev!` vs `ggev!`). -/
inductive GeevDriver where
  | geev
  | ggev
  deriving DecidableEq, Repr

/-- Outcome of `LAPACK.geev!` / `LAPACK.ggev!` leading-dimension validation. -/
inductive GeevOutcome where
  | ok (n : Nat)
  | invalidArg (argPos : Nat)
  deriving DecidableEq, Repr

-- Source: stdlib/LinearAlgebra/src/lapack.jl:1754, 1762, 2312-2326, 2527-2541 (f755f49a9e41380d7da126b3c1db9fe7f83dd027)
-- geev!: passes `ldvl = n, ldvr = n` directly to DGEEV/SGEEV (args #9/#11) and ZGEEV/CGEEV (args #8/#10)
-- ggev!: sets `ldvl = (jobvl == 'V' ? n : 1), ldvr = (jobvr == 'V' ? n : 1)` to DGGEV/SGGEV (args #12/#14) and ZGGEV/CGGEV (args #11/#13)
/-- Source-faithful model of `LDVL`/`LDVR` validation in `LAPACK.geev!` and `LAPACK.ggev!`. -/
def geevGgevActual (drv : GeevDriver) (isComplex wantVL wantVR : Bool) (n : Nat) : GeevOutcome :=
  let (ldvl, ldvr) :=
    match drv with
    | .geev => (n, n)
    | .ggev => (if wantVL then n else 1, if wantVR then n else 1)
  let minL := if wantVL then max 1 n else 1
  let minR := if wantVR then max 1 n else 1
  let (posL, posR) :=
    match drv, isComplex with
    | .geev, false => (9, 11)
    | .geev, true  => (8, 10)
    | .ggev, false => (12, 14)
    | .ggev, true  => (11, 13)
  if ldvl < minL then .invalidArg posL
  else if ldvr < minR then .invalidArg posR
  else .ok n

/-- Public contract: `LAPACK.geev!` and `LAPACK.ggev!` must pass valid `LDVL >= max(1, N)`
and `LDVR >= max(1, N)` for every square `n × n` real or complex matrix (including `n = 0`). -/
def LapackGeevGgevValid : Prop :=
  ∀ (drv : GeevDriver) (isComplex wantVL wantVR : Bool) (n : Nat),
    geevGgevActual drv isComplex wantVL wantVR n = .ok n

/-- Reasonable-input tier of `LapackGeevGgevValid` (`ReasonableShape [n, n]`). -/
def LapackGeevGgevValidReasonable : Prop :=
  ∀ (drv : GeevDriver) (isComplex wantVL wantVR : Bool) (n : Nat),
    ReasonableShape [Int.ofNat n, Int.ofNat n] →
    geevGgevActual drv isComplex wantVL wantVR n = .ok n

theorem lapackGeevGgevValid_weaken :
    LapackGeevGgevValid → LapackGeevGgevValidReasonable :=
  fun h drv ic wl wr n _ => h drv ic wl wr n

/-- Sanity checks: `1×1` succeeds for all four variants. -/
theorem geevGgev_nonempty_ok :
    geevGgevActual .geev false true true 1 = .ok 1 ∧
    geevGgevActual .geev true true true 1 = .ok 1 ∧
    geevGgevActual .ggev false true true 1 = .ok 1 ∧
    geevGgevActual .ggev true true true 1 = .ok 1 := by
  decide

/-- Witnesses: `0×0` fails LAPACK arg `#9` (`DGEEV`/`SGEEV`), `#8` (`ZGEEV`/`CGEEV`),
`#12` (`DGGEV`/`SGGEV`), and `#11` (`ZGGEV`/`CGGEV`). -/
theorem geevGgev_empty_invalid_arg :
    geevGgevActual .geev false true true 0 = .invalidArg 9 ∧
    geevGgevActual .geev true true true 0 = .invalidArg 8 ∧
    geevGgevActual .ggev false true true 0 = .invalidArg 12 ∧
    geevGgevActual .ggev true true true 0 = .invalidArg 11 := by
  decide

theorem lapackGeevGgevValid_reasonable_refuted :
    ¬ LapackGeevGgevValidReasonable := by
  intro h
  have heq := h .geev false true true 0 (by decide)
  rw [geevGgev_empty_invalid_arg.1] at heq
  cases heq

theorem lapackGeevGgevValid_refuted :
    ¬ LapackGeevGgevValid :=
  fun h => lapackGeevGgevValid_reasonable_refuted
    (lapackGeevGgevValid_weaken h)

end LinearAlgebraLapackGeevGgevEmptyLdvlError

end JuliaLean.Proofs.Bugs.LinalgEmptyInputs
