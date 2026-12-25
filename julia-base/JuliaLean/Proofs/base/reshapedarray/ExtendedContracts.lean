import JuliaLean.base.reshapedarray
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.base.reshapedarray.ExtendedContracts

open JuliaLean.Reasonable

private def axes {T Ref : Type} {N : Nat} (a : ArrayValue T N Ref) : List (Int × Int) :=
  a.dims.toList.map fun d => (1, d.val)

/-- Dense reshape must preserve the storage reference, install the requested shape, and
return the appropriate error for an invalid or mismatched element count. -/
private def DenseResult {T Ref : Type} {M N : Nat} (a : ArrayValue T M Ref) (len : I64)
    (dims : Vector I64 N) (result : RResult (ArrayValue T N Ref)) : Prop :=
  match JuliaLean.ReinterpretArrays.checkedDims dims.toList with
  | .error _ => result = .error .argumentError
  | .ok count =>
    (count = len → ∃ b, result = .ok b ∧ b.ref = a.ref ∧ b.dims = dims) ∧
    (count ≠ len → result = .error .dimensionMismatch)

private theorem denseResult {T Ref : Type} {M N : Nat} (a : ArrayValue T M Ref) (len : I64)
    (dims : Vector I64 N) : DenseResult a len dims (reshapeCheckedDense len a dims) := by
  unfold DenseResult
  cases h : JuliaLean.ReinterpretArrays.checkedDims dims.toList with
  | error err =>
    simp [reshapeCheckedDense, reshapeArray, h, Bind.bind, Except.bind, Except.mapError]
  | ok count =>
    constructor
    · intro eq
      subst count
      exact ⟨⟨a.ref, dims⟩, by simp [reshapeCheckedDense, reshapeArray, h, Bind.bind, Except.bind, Except.mapError], rfl, rfl⟩
    · intro ne
      simp [reshapeCheckedDense, reshapeArray, h, Bind.bind, Except.bind, Except.mapError,
        ne, throw_dmrsa, throw, throwThe, MonadExceptOf.throw]

def denseProp : Prop :=
  (∀ (T Ref : Type) (M : Nat) (a : ArrayValue T M Ref) len (dims : Vector I64 1),
    DenseResult a len dims (reshapeDenseVector (reshapeCheckedDense len) a dims)) ∧
  (∀ (T Ref : Type) (M N : Nat) (a : ArrayValue T M Ref) len (dims : Vector I64 N),
    DenseResult a len dims (reshapeDenseArray (reshapeCheckedDense len) a dims))

def denseRprop : Prop :=
  (∀ (T Ref : Type) (M : Nat) (a : ArrayValue T M Ref) len (dims : Vector I64 1),
    ReasonableArray (axes a) len.val.toNat →
    DenseResult a len dims (reshapeDenseVector (reshapeCheckedDense len) a dims)) ∧
  (∀ (T Ref : Type) (M N : Nat) (a : ArrayValue T M Ref) len (dims : Vector I64 N),
    ReasonableArray (axes a) len.val.toNat →
    DenseResult a len dims (reshapeDenseArray (reshapeCheckedDense len) a dims))

theorem denseProven : denseProp :=
  ⟨fun _ _ _ a len dims => denseResult a len dims, fun _ _ _ _ a len dims => denseResult a len dims⟩

theorem denseRweaken : denseProp → denseRprop :=
  fun h => ⟨fun _ _ _ _ _ _ _ => h.1 _ _ _ _ _ _, fun _ _ _ _ _ _ _ _ => h.2 _ _ _ _ _ _ _⟩

theorem denseRproven : denseRprop := denseRweaken denseProven

private def dims1 (n : Int) : Vector I64 1 := #v[JuliaLean.JInt.lit .i64 n]

private def vector : ArrayValue Int 1 Nat := ⟨7, dims1 2⟩

private def matrixView : ReshapedArray Int 2 (ArrayValue Int 1 Nat) Unit :=
  ⟨vector, #v[JuliaLean.JInt.lit .i64 1, JuliaLean.JInt.lit .i64 2], []⟩

private def viewAxes {N : Nat} (a : ReshapedArray Int N (ArrayValue Int 1 Nat) Unit) :
    List (Int × Int) := a.dims.toList.map fun d => (1, d.val)

/-- Reshaping a matrix-shaped wrapper around a vector to an incompatible vector
length should reject the requested shape. The input wrapper itself must be well formed. -/
def nestedShapeProp : Prop :=
  ∀ (Ref : Type) (a : ReshapedArray Int 2 (ArrayValue Int 1 Ref) Unit) (dims : Vector I64 1),
    (∀ axis ∈ a.dims.toList, 0 ≤ axis.val) →
    (a.dims.toList.map (·.val)).prod = (a.parent.dims.toList.map (·.val)).prod →
    dims ≠ a.parent.dims → reshapeNestedDenseVector a dims = .error .dimensionMismatch

def nestedShapeRprop : Prop :=
  ∀ (Ref : Type) (a : ReshapedArray Int 2 (ArrayValue Int 1 Ref) Unit) (dims : Vector I64 1),
    (∀ axis ∈ a.dims.toList, 0 ≤ axis.val) →
    (a.dims.toList.map (·.val)).prod = (a.parent.dims.toList.map (·.val)).prod →
    ReasonableArray (a.dims.toList.map fun d => (1, d.val))
      ((a.parent.dims.toList.map (fun d : I64 => d.val)).prod.toNat) →
    ReasonableShape (dims.toList.map (·.val)) →
    dims ≠ a.parent.dims → reshapeNestedDenseVector a dims = .error .dimensionMismatch

theorem nestedShapeRweaken : nestedShapeProp → nestedShapeRprop :=
  fun h ref a dims hn hp _ _ he => h ref a dims hn hp he

private theorem witnessNonnegative : ∀ axis ∈ matrixView.dims.toList, 0 ≤ axis.val := by decide

private theorem witnessProduct : (matrixView.dims.toList.map (·.val)).prod =
    (vector.dims.toList.map (·.val)).prod := by decide

private theorem witnessDifferent : dims1 3 ≠ vector.dims := by
  intro eq
  have h := congrArg (fun ds : Vector I64 1 => ds.toList.map (·.val)) eq
  exact (by decide : ([3] : List Int) ≠ [2]) h

theorem nestedShapeWitness : reshapeNestedDenseVector matrixView (dims1 3) = .ok vector := rfl

theorem nestedShapeRefuted : ¬ nestedShapeProp := by
  intro h
  have err := h Nat matrixView (dims1 3) witnessNonnegative witnessProduct witnessDifferent
  rw [nestedShapeWitness] at err
  contradiction

theorem nestedShapeRrefuted : ¬ nestedShapeRprop := by
  intro h
  have ha : ReasonableArray (viewAxes matrixView) 2 := by decide
  have hd : ReasonableShape ((dims1 3).toList.map (·.val)) := by decide
  have err := h Nat matrixView (dims1 3) witnessNonnegative witnessProduct ha hd witnessDifferent
  rw [nestedShapeWitness] at err
  contradiction

/-- Removing a rank-one wrapper around a dense vector preserves the parent's axes and storage.
Reshaping through this internal dispatch does not allocate or change the parent's rank. -/
def vectorProp : Prop :=
  ∀ (T Ref : Type) (a : ArrayValue T 1 Ref) (dims : Vector I64 1)
    (v : ReshapedArray T 1 (ArrayValue T 1 Ref) Unit), v.parent = a →
    let direct := reshapeVectorArrayIdentity a dims
    direct.ref = a.ref ∧ axes direct = axes a ∧
      reshapeUnwrapDenseVector v dims = .ok direct

def vectorRprop : Prop :=
  ∀ (T Ref : Type) (a : ArrayValue T 1 Ref) (dims : Vector I64 1)
    (v : ReshapedArray T 1 (ArrayValue T 1 Ref) Unit), v.parent = a →
    ReasonableArray (axes a) ((a.dims.toList.map (fun d : I64 => d.val)).prod.toNat) →
    let direct := reshapeVectorArrayIdentity a dims
    direct.ref = a.ref ∧ axes direct = axes a ∧
      reshapeUnwrapDenseVector v dims = .ok direct

theorem vectorProven : vectorProp := by
  intro _ _ a dims v h
  exact ⟨rfl, rfl, congrArg Except.ok h⟩

theorem vectorRweaken : vectorProp → vectorRprop :=
  fun h t ref a dims v hv _ => h t ref a dims v hv

theorem vectorRproven : vectorRprop := vectorRweaken vectorProven

/-- The colon-tuple overload checks for a second omitted dimension before asking for
array length, and does not invoke the final reshape when inference throws. -/
def colonProp : Prop :=
  ∀ (P R : Type) (_axes : P → List (Int × Int)) (_dataLen : P → Nat)
    (promote : I64 → RResult I64) (length : P → RResult I64)
    (reshape : P → List I64 → RResult R) (a : P) (tail : List (ShapeArg I64)),
    (∀ d, promote d = .ok d) →
    reshapeColonNativeTuple promote length reshape a (.colon :: .colon :: tail) =
      .error .dimensionMismatch

def colonRprop : Prop :=
  ∀ (P R : Type) (axes : P → List (Int × Int)) (dataLen : P → Nat)
    (promote : I64 → RResult I64) (length : P → RResult I64)
    (reshape : P → List I64 → RResult R) (a : P) (tail : List (ShapeArg I64)),
    (∀ d, promote d = .ok d) → ReasonableArray (axes a) (dataLen a) →
    reshapeColonNativeTuple promote length reshape a (.colon :: .colon :: tail) =
      .error .dimensionMismatch

private theorem promoteNativeIdentity (promote : I64 → RResult I64)
    (h : ∀ d, promote d = .ok d) (dims : List (ShapeArg I64)) :
    dims.mapM (fun dim => if isShapeColon dim then .ok dim else promoteShapeInt promote dim) =
      .ok dims := by
  induction dims with
  | nil => rfl
  | cons dim tail ih =>
    rw [List.mapM_cons, ih]
    cases dim <;> simp [isShapeColon, promoteShapeInt, h,
      Bind.bind, Except.bind, Except.map, Pure.pure, Except.pure]

theorem colonProven : colonProp := by
  intro _ _ _ _ promote length reshape a tail h
  simp [reshapeColonNativeTuple, reshapeUncolon, promoteNativeIdentity promote h,
    beforeColonNative, afterColonNative, beforeColonDispatch, afterColonDispatch,
    beforeColonHeadColon, afterColonHeadColon, anyColonDispatch, anyColonHeadColon,
    throw1, Bind.bind, Except.bind, Except.mapError]

theorem colonRweaken : colonProp → colonRprop :=
  fun h p r axes len promote length reshape a tail hp _ => h p r axes len promote length reshape a tail hp

theorem colonRproven : colonRprop := colonRweaken colonProven

def entries : List JuliaLean.Registry.Entry := [
  { id := "reshapedarray-dense-routing-shape", juliaFile := "base/reshapedarray.jl"
    juliaFns := ["_reshape(::Array, ::Dims{1})", "_reshape(::Array, ::Dims)"]
    statement := "Dense rank routing preserves storage and installs the requested shape, subject to dimension validation."
    source := "base/reshapedarray.jl:43-51,210-211", status := .proven
    prop := ``denseProp, thm := some ``denseProven
    rprop := some ``denseRprop, rweaken := some ``denseRweaken
    rstatus := .proven, rthm := some ``denseRproven },
  { id := "reshapedarray-vector-routing-storage", juliaFile := "base/reshapedarray.jl"
    juliaFns := ["_reshape(::Vector, ::Dims{1})", "_reshape(::ReshapedArray{<:Any,1}, ::Dims{1})"]
    statement := "The dense-vector route returns the original reference and axes, including after removal of a rank-one wrapper."
    source := "base/reshapedarray.jl:209,232", status := .proven
    prop := ``vectorProp, thm := some ``vectorProven
    rprop := some ``vectorRprop, rweaken := some ``vectorRweaken
    rstatus := .proven, rthm := some ``vectorRproven },
  { id := "reshapedarray-reshape-vector-ignores-length", juliaFile := "base/reshapedarray.jl"
    juliaFns := ["_reshape(::ReshapedArray, ::Dims)", "_reshape(::Vector, ::Dims{1})"]
    statement := "Reshaping a well-formed matrix wrapper around a vector to a mismatched vector length throws DimensionMismatch."
    source := "reshape docstring and base/reshapedarray.jl:43-51,128,209,233", status := .refuted
    prop := ``nestedShapeProp, thm := some ``nestedShapeRefuted
    rprop := some ``nestedShapeRprop, rweaken := some ``nestedShapeRweaken
    rstatus := .refuted, rthm := some ``nestedShapeRrefuted
    issue := "none found"
    notes := "Base.ReshapedArray([1,2], (1,2), ()) reshaped to (3,) returns its two-element vector on Julia 1.13.2 and pinned nightly." },
  { id := "reshapedarray-colon-tuple-rejects-duplicates", juliaFile := "base/reshapedarray.jl"
    juliaFns := ["reshape(::AbstractArray, ::Tuple{Vararg{Union{Integer,Colon}}})"]
    statement := "Two leading omitted dimensions in a native Int shape tuple raise DimensionMismatch even if array length or final reshape would throw."
    source := "base/reshapedarray.jl:136,143-151", status := .proven
    prop := ``colonProp, thm := some ``colonProven
    rprop := some ``colonRprop, rweaken := some ``colonRweaken
    rstatus := .proven, rthm := some ``colonRproven }]

end JuliaLean.base.reshapedarray.ExtendedContracts
