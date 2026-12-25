import JuliaLean.Proofs.base.twiceprecision.gaps.common

/-! Owned correction of one intermediate-type boundary in the supplied generic
model: Julia negates the integer numerator before converting it for division.
This matters at the minimum signed integer; all other operations below retain
the supplied dispatch slots and source order. No supplied file is changed. -/

namespace JuliaLean.Proofs.base.twiceprecision.gaps.Dispatch

open JuliaLean JuliaLean.base.range JuliaLean.base.twiceprecision

/--
Julia source: base/twiceprecision.jl:380-392 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function floatrange(::Type{T}, start_n::Integer, step_n::Integer, len::Integer, den::Integer) where T
    len = len + 0 # promote with Int
    if len < 2 || step_n == 0
        return steprangelen_hp(T, (start_n, den), (step_n, den), 0, len, oneunit(len))
    end
    # index of smallest-magnitude value
    L = typeof(len)
    imin = clamp(round(typeof(len), -start_n/step_n+1), oneunit(L), len)
    # Compute smallest-magnitude element to 2x precision
    ref_n = start_n+(imin-1)*step_n  # this shouldn't overflow, so don't check
    nb = nbitslen(T, len, imin)
    steprangelen_hp(T, (ref_n, den), (step_n, den), nb, len, imin)
end
```

-/
def floatrange {F I LI L N R : Type} (ops : FloatRangeOps F I L N R) (type : Type)
    (lenPlusZero : LI → L) (round : F → JlX L) (clamp : L → L → L → L)
    (floatInt : I → F) (offsetToInt : L → I) (one : L)
    (startN stepN : I) (lenInput : LI) (den : I) : JlX R := do
  let len := lenPlusZero lenInput
  if ops.lengthInteger.lt len (ops.lengthInteger.add one one) ||
      ops.integer.eq stepN ops.integer.zero then
    return ← ops.hpRatio (startN, den) (stepN, den) ops.zeroN len one
  let q := ops.float.add
    (ops.float.div (floatInt (ops.integer.neg startN)) (floatInt stepN)) ops.float.one
  let imin0 ← round q
  let imin := clamp imin0 one len
  let refN := ops.integer.add startN
    (ops.integer.mul (offsetToInt (ops.lengthInteger.sub imin one)) stepN)
  ops.hpRatio (refN, den) (stepN, den) (ops.nbitslen type len imin) len imin


/-- Float64/Int64 binding of the quoted source body. -/
def gridF64 (startN stepN len den : JInt .i64) : JlX SRLF64 :=
  floatrange f64RangeOps F64 id roundIntF64 clampI64
    (JuliaLean.base.float.floatOfInt .f64) id (Spec.i64 1) startN stepN len den

end JuliaLean.Proofs.base.twiceprecision.gaps.Dispatch
