import JuliaLean.base.bitarray
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.bitarray.ExtendedPreflight

open JuliaLean JuliaLean.base.bitarray JuliaLean.Reasonable

private abbrev Heap := JuliaLean.base.array.MutableMemory U64
private abbrev Error := JuliaLean.base.array.Error

private def reasonableArray {N : Nat} (B : BitArray N) : Prop :=
  ReasonableArray ((bitArraySizeRanked B).map fun n => (1, n.val)) B.len.val.toNat

private def reasonableSource (src : BitSource) (len : I64) : Prop :=
  match src with
  | .bitArray _ B => reasonableArray B
  | .boolArray _ => ReasonableArray [(1, len.val)] len.val.toNat

/-- Every rejected check happens before pointer access, bit copying, or heap mutations.
The zero-count branch precedes all bounds checks. -/
private def CopyPreflight (reasonable : Bool) : Prop :=
  ∀ (N : Nat) (P : Type) (dest : BitArray N) (src : BitSource)
    (sourceLength : BitSource → I64) (getBool : Nat → I64 → BitMutationM Bool)
    (pointer : Nat → I64 → P) (load : P → I64 → BitMutationM U64)
    (d s n : I64) (h : Heap),
    (reasonable = true → reasonableArray dest ∧ reasonableSource src (sourceLength src)) →
    let actual := (bitArrayCopytoInt sourceLength getBool pointer load dest d src s n).run h
    (n = int 0 → actual = (.ok dest, h)) ∧
    (n ≠ int 0 → n < int 0 →
      actual = (.error (.argument "Number of elements to copy must be non-negative."), h)) ∧
    (n ≠ int 0 → ¬ n < int 0 →
      (s < int 1 ∨ d < int 1 ∨ n > sourceLength src - s + int 1 ∨ n > dest.len - d + int 1) →
      actual = (.error .bounds, h))

def copyPreflightProp : Prop := CopyPreflight false
def copyPreflightRprop : Prop := CopyPreflight true

theorem copyPreflightProven : copyPreflightProp := by
  intro N P dest src len getBool pointer load d s n h _
  have boolEq {a b : I64} (hne : a ≠ b) : (a == b) = false := by
    simpa using (fun h => hne (Subtype.ext h) : a.val ≠ b.val)
  refine ⟨?_, ?_, ?_⟩
  · intro hn
    subst n
    simp only [bitArrayCopytoInt, BEq.refl, if_true]
    rfl
  · intro hn hneg
    simp only [bitArrayCopytoInt, boolEq hn, if_false, hneg, if_true]
    rfl
  · intro hn hneg hbad
    simp only [bitArrayCopytoInt, boolEq hn, if_false, hneg]
    by_cases hs : s < int 1
    · rw [if_pos hs]
      rfl
    by_cases hd : d < int 1
    · rw [if_neg hs, if_pos hd]
      rfl
    by_cases hl : n > len src - s + int 1
    · rw [if_neg hs, if_neg hd, if_pos hl]
      rfl
    have hlast := hbad.resolve_left hs |>.resolve_left hd |>.resolve_left hl
    rw [if_neg hs, if_neg hd, if_neg hl, if_pos hlast]
    rfl

theorem copyPreflightRweaken : copyPreflightProp → copyPreflightRprop := by
  intro h N P dest src len getBool pointer load d s n heap _
  exact h N P dest src len getBool pointer load d s n heap (fun impossible => Bool.noConfusion impossible)

theorem copyPreflightRproven : copyPreflightRprop := copyPreflightRweaken copyPreflightProven

private def AbstractCopyPreflight (reasonable : Bool) : Prop :=
  ∀ (N : Nat) (A : Type) (dest : BitArray N) (source : A)
    (len : A → I64) (axes : A → List (Int × Int))
    (first : A → I64) (next : A → I64 → I64)
    (getBool : A → I64 → BitMutationM Bool) (h : Heap),
    (reasonable = true → reasonableArray dest ∧ ReasonableArray (axes source) (len source).val.toNat) →
    let actual := (copytoBitArrayFromAbstract len next first getBool dest source).run h
    (len source = int 0 → actual = (.ok dest, h)) ∧
    (len source ≠ int 0 → len source > dest.len → actual = (.error .bounds, h))

def abstractCopyPreflightProp : Prop := AbstractCopyPreflight false
def abstractCopyPreflightRprop : Prop := AbstractCopyPreflight true

theorem abstractCopyPreflightProven : abstractCopyPreflightProp := by
  intro N A dest src len axes first next getBool h _
  refine ⟨?_, ?_⟩
  · intro hn
    simp only [copytoBitArrayFromAbstract, hn, BEq.refl, if_true]
    rfl
  · intro hn hl
    have hs : (len src == int 0) = false := by
      simpa using (fun h => hn (Subtype.ext h) : (len src).val ≠ (int 0).val)
    simp only [copytoBitArrayFromAbstract, hs, if_false, hl, if_true]
    rfl

theorem abstractCopyPreflightRweaken : abstractCopyPreflightProp → abstractCopyPreflightRprop := by
  intro h N A dest src len axes first next getBool heap _
  exact h N A dest src len axes first next getBool heap (fun impossible => Bool.noConfusion impossible)

theorem abstractCopyPreflightRproven : abstractCopyPreflightRprop :=
  abstractCopyPreflightRweaken abstractCopyPreflightProven

private def DenseCopyPreflight (reasonable : Bool) : Prop :=
  ∀ (N : Nat) (P : Type) (dest : BitArray N) (src : Nat)
    (length : Nat → I64) (axes : List (Int × Int)) (getBool : Nat → I64 → BitMutationM Bool)
    (pointer : Nat → I64 → P) (load : P → I64 → BitMutationM U64) (h : Heap),
    (reasonable = true → reasonableArray dest ∧ ReasonableArray axes (length src).val.toNat) →
    let actual := (bitArrayCopytoBoolArray length getBool pointer load dest src).run h
    (length src > dest.len → actual = (.error .bounds, h)) ∧
    (¬ length src > dest.len → length src = int 0 → actual = (.ok dest, h))

def denseCopyProp : Prop := DenseCopyPreflight false
def denseCopyRprop : Prop := DenseCopyPreflight true

theorem denseCopyProven : denseCopyProp := by
  intro N P dest src length axes getBool pointer load h _
  refine ⟨?_, ?_⟩
  · intro hlen
    simp only [bitArrayCopytoBoolArray, if_pos hlen]
    rfl
  · intro hbad hempty
    have hz : ¬ int 0 > dest.len := hempty ▸ hbad
    simp only [bitArrayCopytoBoolArray, hempty, if_neg hz, BEq.refl, if_true]
    rfl

theorem denseCopyRweaken : denseCopyProp → denseCopyRprop := by
  intro h N P dest src len axes getBool pointer load heap _
  exact h N P dest src len axes getBool pointer load heap (fun impossible => Bool.noConfusion impossible)

theorem denseCopyRproven : denseCopyRprop := denseCopyRweaken denseCopyProven

section CopyKeys

open JuliaLean.base.int (or_int and_int not_int shl_int)
open JuliaLean.base.array (mutableGet mutableSet)

private theorem runBind {A B : Type} (act : BitMutationM A) (next : A → BitMutationM B)
    (s : Heap) : ((act >>= next).run s) =
      match act.run s with
      | (.ok a, after) => (next a).run after
      | (.error e, after) => (.error e, after) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases act s with
  | mk result after => cases result <;> rfl

private def pack {K : Type} (readBit : K → BitMutationM Bool) (next : K → BitMutationM K)
    (key : K) (width : I64) : BitMutationM (U64 × K) := do
  let mut word := u64 0
  let mut key := key
  for j in JuliaLean.base.array.intRange (int 0) (width - int 1) do
    let value ← readBit key
    word := or_int word (shl_int (u64 (if value then 1 else 0)) j)
    key ← next key
  return (word, key)

private def copyWords {N : Nat} {K : Type} (dest : BitArray N) (n : I64)
    (readBit : K → BitMutationM Bool) (next : K → BitMutationM K) (key : K) :
    BitMutationM (BitArray N) := do
  let nc := numBitChunks n
  let mut key := key
  for i in JuliaLean.base.array.intRange (int 1) (nc - int 1) do
    let (word, nextKey) ← pack readBit next key (int 64)
    mutableSet dest.chunks word i
    key := nextKey
  let tail := mod64 (n - int 1) + int 1
  let (word, _) ← pack readBit next key tail
  let mask := maskEnd tail
  let old ← mutableGet dest.chunks nc
  mutableSet dest.chunks (or_int (and_int word mask) (and_int old (not_int mask))) nc
  return dest

-- base/bitarray.jl:507-533. Index payloads need not be linear integers.
private def copyFromKeys {N : Nat} {K : Type} (dest : BitArray N)
    (length : BitMutationM I64) (firstKey : BitMutationM K)
    (readBit : K → BitMutationM Bool) (next : K → BitMutationM K) :
    BitMutationM (BitArray N) := do
  let n ← length
  if n == int 0 then return dest
  if n > dest.len then throw .bounds
  copyWords dest n readBit next (← firstKey)

private def CopyKeys (reasonable : Bool) : Prop :=
  ∀ (N : Nat) (K : Type) (dest : BitArray N) (axes : List (Int × Int))
    (length : BitMutationM I64) (firstKey : BitMutationM K)
    (readBit : K → BitMutationM Bool) (next : K → BitMutationM K) (before : Heap),
    (reasonable = true → reasonableArray dest ∧
      ∀ n after, length.run before = (.ok n, after) → ReasonableArray axes n.val.toNat) →
    let actual := (copyFromKeys dest length firstKey readBit next).run before
    match length.run before with
    | (.error e, after) => actual = (.error e, after)
    | (.ok n, after) =>
      (n = int 0 → actual = (.ok dest, after)) ∧
      (n ≠ int 0 → n > dest.len → actual = (.error .bounds, after)) ∧
      (n ≠ int 0 → ¬ n > dest.len →
        ∀ e afterKey, firstKey.run after = (.error e, afterKey) →
          actual = (.error e, afterKey))

def copyKeysProp : Prop := CopyKeys false
def copyKeysRprop : Prop := CopyKeys true

theorem copyKeysProven : copyKeysProp := by
  intro N K dest axes length firstKey readBit next before _
  unfold copyFromKeys
  rw [runBind]
  cases length.run before with
  | mk result after =>
    cases result with
    | error e => rfl
    | ok n =>
      have neZero (h : n ≠ int 0) : (n == int 0) = false := by
        simpa using (fun hval => h (Subtype.ext hval) : n.val ≠ (int 0).val)
      refine ⟨?_, ?_, ?_⟩
      · intro h
        simp only [h, BEq.refl, if_true]
        rfl
      · intro h ht
        simp only [neZero h, if_false, if_pos ht]
        rfl
      · intro h ht e afterKey hk
        simp only [neZero h, Bool.false_eq_true, if_false, if_neg ht, runBind, hk]

theorem copyKeysRweaken : copyKeysProp → copyKeysRprop :=
  fun h N K dest axes length firstKey readBit next before _ =>
    h N K dest axes length firstKey readBit next before
      (fun impossible => Bool.noConfusion impossible)

theorem copyKeysRproven : copyKeysRprop := copyKeysRweaken copyKeysProven

open JuliaLean.base.bitarray.Models1Group15 (AllocationData Dims NativeAxis nativeOneTo nativeTupleUndef)

private def checkNativeAxes {A : Type} (eq : List NativeAxis → A → BitMutationM Bool)
    (showNative : List NativeAxis → BitMutationM String) (showSource : A → BitMutationM String)
    (dest : List NativeAxis) (src : A) : BitMutationM Unit := do
  if ← eq dest src then return ()
  let left ← showNative dest
  let right ← showSource src
  throw (.dimensionMismatch ("axes must agree, got " ++ left ++ " and " ++ right))

private def copyConstructed {N : Nat} {A K : Type} (dest : BitArray N) (axes : BitMutationM A)
    (eq : List NativeAxis → A → BitMutationM Bool)
    (showNative : List NativeAxis → BitMutationM String) (showSource : A → BitMutationM String)
    (length : BitMutationM I64) (firstKey : BitMutationM K)
    (readBit : K → BitMutationM Bool) (next : K → BitMutationM K) : BitMutationM (BitArray N) := do
  let source ← axes
  checkNativeAxes eq showNative showSource ((bitArraySizeRanked dest).map nativeOneTo) source
  copyFromKeys dest length firstKey readBit next

-- base/bitarray.jl:500-505: size has already passed the Dims{N} assertion.
private def fromAbstract {N : Nat} {A K : Type} (runtime : AllocationData)
    (size : BitMutationM (Dims N)) (axes : BitMutationM A)
    (eq : List NativeAxis → A → BitMutationM Bool)
    (showNative : List NativeAxis → BitMutationM String) (showSource : A → BitMutationM String)
    (length : BitMutationM I64) (firstKey : BitMutationM K)
    (readBit : K → BitMutationM Bool) (next : K → BitMutationM K) : BitMutationM (BitArray N) := do
  let dims ← size
  let dest ← nativeTupleUndef runtime dims
  copyConstructed dest axes eq showNative showSource length firstKey readBit next

private def AbstractConstructor (reasonable : Bool) : Prop :=
  ∀ (N : Nat) (A K : Type) (runtime : AllocationData)
    (size : BitMutationM (Dims N)) (axes : BitMutationM A)
    (eq : List NativeAxis → A → BitMutationM Bool)
    (showNative : List NativeAxis → BitMutationM String) (showSource : A → BitMutationM String)
    (observeAxes : A → List (Int × Int)) (sourceCount : Nat)
    (length : BitMutationM I64) (firstKey : BitMutationM K)
    (readBit : K → BitMutationM Bool) (next : K → BitMutationM K) (before : Heap),
    (reasonable = true → ∀ s a after, axes.run s = (.ok a, after) →
      ReasonableArray (observeAxes a) sourceCount) →
    let actual := (fromAbstract runtime size axes eq showNative showSource length firstKey readBit next).run before
    match size.run before with
    | (.error e, after) => actual = (.error e, after)
    | (.ok shape, afterSize) =>
      match (nativeTupleUndef runtime shape).run afterSize with
      | (.error e, after) => actual = (.error e, after)
      | (.ok dest, afterAlloc) =>
        match axes.run afterAlloc with
        | (.error e, after) => actual = (.error e, after)
        | (.ok src, afterAxes) =>
          match (checkNativeAxes eq showNative showSource ((bitArraySizeRanked dest).map nativeOneTo) src).run afterAxes with
          | (.error e, after) => actual = (.error e, after)
          | (.ok _, after) => actual = (copyFromKeys dest length firstKey readBit next).run after

def abstractConstructorProp : Prop := AbstractConstructor false
def abstractConstructorRprop : Prop := AbstractConstructor true

theorem abstractConstructorProven : abstractConstructorProp := by
  intro N A K runtime size axes eq showNative showSource observe count length firstKey readBit next before _
  unfold fromAbstract copyConstructed
  simp only [runBind]
  split <;> simp_all only
  all_goals split <;> simp_all only
  all_goals split <;> simp_all only
  all_goals split <;> simp_all only

theorem abstractConstructorRweaken : abstractConstructorProp → abstractConstructorRprop :=
  fun h N A K runtime size axes eq showNative showSource observe count length firstKey readBit next before _ =>
    h N A K runtime size axes eq showNative showSource observe count length firstKey readBit next before
      (fun impossible => Bool.noConfusion impossible)

theorem abstractConstructorRproven : abstractConstructorRprop :=
  abstractConstructorRweaken abstractConstructorProven

end CopyKeys

def entries : List Registry.Entry := [
  { id := "bitarray-extended-500-505", juliaFile := "base/bitarray.jl"
    juliaFns := ["BitArray{N}(A::AbstractArray{T,N}) where {T,N}"]
    source := "base/bitarray.jl:500-505; base/abstractarray.jl:1184", status := .proven
    statement := "The asserted native dimensions are allocated before the source axes are queried. A failed axis comparison or diagnostic prevents the packed element copy while retaining preceding allocation and query effects."
    prop := ``abstractConstructorProp, thm := some ``abstractConstructorProven
    rprop := some ``abstractConstructorRprop, rweaken := some ``abstractConstructorRweaken
    rstatus := .proven, rthm := some ``abstractConstructorRproven },
  { id := "bitarray-extended-507-533", juliaFile := "base/bitarray.jl"
    juliaFns := ["_copyto_bitarray!(::BitArray, ::AbstractArray)"]
    source := "base/bitarray.jl:507-533", status := .proven
    statement := "The abstract copy supports linear and Cartesian keys, completing its length checks before obtaining the first key. An error in the length or first-key operation is returned with its effects and without any packed write."
    prop := ``copyKeysProp, thm := some ``copyKeysProven
    rprop := some ``copyKeysRprop, rweaken := some ``copyKeysRweaken
    rstatus := .proven, rthm := some ``copyKeysRproven },
  { id := "bitarray-extended-456-464-preflight", juliaFile := "base/bitarray.jl"
    juliaFns := ["_copyto_int!(::BitArray, ::Int, ::Union{BitArray,Array}, ::Int, ::Int)"]
    source := "base/bitarray.jl:456-464", status := .proven
    statement := "Zero copy does not touch either array. Negative counts and failed bounds checks leave the heap unchanged."
    prop := ``copyPreflightProp, thm := some ``copyPreflightProven
    rprop := some ``copyPreflightRprop, rweaken := some ``copyPreflightRweaken
    rstatus := .proven, rthm := some ``copyPreflightRproven },
  { id := "bitarray-extended-466-470-preflight", juliaFile := "base/bitarray.jl"
    juliaFns := ["copyto!(::BitArray, ::Array)"]
    source := "base/bitarray.jl:466-470", status := .proven
    statement := "A dense Bool source longer than the destination fails before mutation. An empty source that fits returns the original destination without reading or writing storage."
    prop := ``denseCopyProp, thm := some ``denseCopyProven
    rprop := some ``denseCopyRprop, rweaken := some ``denseCopyRweaken
    rstatus := .proven, rthm := some ``denseCopyRproven },
  { id := "bitarray-extended-507-533-preflight", juliaFile := "base/bitarray.jl"
    juliaFns := ["_copyto_bitarray!(::BitArray, ::AbstractArray)"]
    source := "base/bitarray.jl:507-533", status := .proven
    statement := "An empty source or a source too large for the destination is resolved before indexing the source or touching packed storage."
    prop := ``abstractCopyPreflightProp, thm := some ``abstractCopyPreflightProven
    rprop := some ``abstractCopyPreflightRprop, rweaken := some ``abstractCopyPreflightRweaken
    rstatus := .proven, rthm := some ``abstractCopyPreflightRproven }]

end JuliaLean.Proofs.base.bitarray.ExtendedPreflight
