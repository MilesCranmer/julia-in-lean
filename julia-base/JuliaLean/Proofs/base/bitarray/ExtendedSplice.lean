import JuliaLean.base.bitarray
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.bitarray.ExtendedSplice

open JuliaLean JuliaLean.Reasonable JuliaLean.base.bitarray
open JuliaLean.base.array (mutableLength mutableGet mutableSet)
open JuliaLean.base.bitarray.Models1Group15 (AllocationData Ref ObjectM ObjectState
  readObject liftBit growRawChunks setObjectLength undefObject)

private structure RangeOps (R : Type) where
  first : R → ObjectM I64
  last : R → ObjectM I64
  length : R → ObjectM I64
  slice : Ref 1 → R → ObjectM (Sum Bool (Ref 1))

private abbrev Packed := Sigma Ref

private def appendPacked (rt : AllocationData) (narrow : Packed → ObjectM (Ref 1))
    (dest : Ref 1) (src : Packed) : ObjectM (Ref 1) := do
  match src with
  | ⟨1, vector⟩ => Models1Group15.append rt dest vector
  | other => Models1Group15.append rt dest (← narrow other)

private def emptyVector (rt : AllocationData) : ObjectM (Ref 1) :=
  undefObject rt ⟨[int 0], rfl⟩

private def replacePacked {R : Type} (rt : AllocationData) (ops : RangeOps R)
    (b : Ref 1) (bins : Packed) (r : R) (n first last : I64) : ObjectM (Sum Bool (Ref 1)) := do
  let removed ← ops.slice b r
  let captured ← readObject b
  let insertLength := (← readObject bins.2).len
  let deleteLength ← ops.length r
  let newLength := (← readObject b).len + insertLength - deleteLength
  let chunks := captured.chunks
  let delta := numBitChunks newLength - (← liftBit (mutableLength chunks))
  if delta > int 0 then liftBit (growRawChunks rt chunks delta)
  liftBit (Models1Group15.copyChunks chunks (first + insertLength) chunks (last + int 1) (n - last))
  let ins ← readObject bins.2
  liftBit (Models1Group15.copyChunks chunks first ins.chunks (int 1) insertLength)
  if delta < int 0 then liftBit (deleteChunkEnd chunks (-delta))
  setObjectLength b newLength
  if newLength > int 0 then
    liftBit (do
      let final ← mutableLength chunks
      let word ← mutableGet chunks final
      mutableSet chunks (JuliaLean.base.int.and_int word (maskEnd newLength)) final)
  return removed

private def spliceNative {R : Type} (rt : AllocationData) (ops : RangeOps R)
    (convert : ObjectM Packed) (narrow : Packed → ObjectM (Ref 1))
    (b : Ref 1) (r : R) : ObjectM (Sum Bool (Ref 1)) := do
  let n := (← readObject b).len
  let first ← ops.first r
  let last ← ops.last r
  if first < int 1 ∨ n + int 1 < first ∨ n < last then throw .bounds
  let bins ← convert
  if first > n then
    let _ ← appendPacked rt narrow b bins
    return .inr (← emptyVector rt)
  replacePacked rt ops b bins r n first last

private theorem runBind {A B : Type} (act : ObjectM A) (next : A → ObjectM B) (s : ObjectState) :
    ((act >>= next).run s) = match act.run s with
      | (.ok a, after) => (next a).run after
      | (.error e, after) => (.error e, after) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases act s with
  | mk result after => cases result <;> rfl

private def input (b : Ref 1) (s : ObjectState) : Prop :=
  ∀ header after, (readObject b).run s = (.ok header, after) →
    ReasonableArray [(1, header.len.val)] header.len.val.toNat

private def Native (reasonable : Bool) : Prop :=
  ∀ (R : Type) (rt : AllocationData) (ops : RangeOps R) (convert : ObjectM Packed)
    (narrow : Packed → ObjectM (Ref 1))
    (b : Ref 1) (r : R) (s : ObjectState), (reasonable = true → input b s) →
    let actual := (spliceNative rt ops convert narrow b r).run s
    match (readObject b).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok old, start) =>
      match (ops.first r).run start with
      | (.error e, after) => actual = (.error e, after)
      | (.ok first, beforeLast) =>
        match (ops.last r).run beforeLast with
        | (.error e, after) => actual = (.error e, after)
        | (.ok last, after) =>
          if first < int 1 ∨ old.len + int 1 < first ∨ old.len < last then
            actual = (.error .bounds, after)
          else match convert.run after with
            | (.error e, final) => actual = (.error e, final)
            | (.ok bins, ready) =>
              if first > old.len then
                actual = (do
                  let _ ← appendPacked rt narrow b bins
                  return .inr (← emptyVector rt) : ObjectM (Sum Bool (Ref 1))).run ready
              else actual = (replacePacked rt ops b bins r old.len first last).run ready

def nativeProp : Prop := Native false
def nativeRprop : Prop := Native true

theorem nativeProven : nativeProp := by
  intro R rt ops convert narrow b r s _
  simp only [spliceNative, runBind]
  split <;> simp_all only
  split <;> simp_all only
  split <;> simp_all only
  split
  · rfl
  · simp only [ite_false, runBind]
    split <;> simp_all only
    split <;> simp only [ite_true, ite_false, runBind] <;> trivial

theorem nativeRweaken : nativeProp → nativeRprop :=
  fun h R rt ops convert narrow b r s _ => h R rt ops convert narrow b r s
    (fun impossible => Bool.noConfusion impossible)

theorem nativeRproven : nativeRprop := nativeRweaken nativeProven

private inductive Argument (R : Type) where
  | range (value : R)
  | integer (boolean : Bool) (convert : ObjectM I64)

private def normalize {R : Type} (warn : ObjectM Unit) : Argument R → ObjectM (Sum R I64)
  | .range r => pure (.inl r)
  | .integer isBool convert => do
    if isBool then warn
    return .inr (← convert)

private def publicSplice {R : Type} (warn : ObjectM Unit)
    (native : Ref 1 → Sum R I64 → ObjectM (Sum Bool (Ref 1)))
    (b : Ref 1) (r : Argument R) : ObjectM (Sum Bool (Ref 1)) := do
  native b (← normalize warn r)

private def Public (reasonable : Bool) : Prop :=
  ∀ (R : Type) (warn : ObjectM Unit)
    (native : Ref 1 → Sum R I64 → ObjectM (Sum Bool (Ref 1)))
    (b : Ref 1) (r : Argument R) (s : ObjectState), (reasonable = true → input b s) →
    let actual := (publicSplice warn native b r).run s
    match r with
    | .range range => actual = (native b (.inl range)).run s
    | .integer isBool convert =>
      let prior := if isBool then warn.run s else (.ok (), s)
      match prior with
      | (.error e, after) => actual = (.error e, after)
      | (.ok (), after) =>
        match convert.run after with
        | (.error e, final) => actual = (.error e, final)
        | (.ok i, final) => actual = (native b (.inr i)).run final

def publicProp : Prop := Public false
def publicRprop : Prop := Public true

theorem publicProven : publicProp := by
  intro R warn native b r s _
  cases r with
  | range range => rfl
  | integer isBool convert =>
    cases isBool <;>
      simp only [publicSplice, normalize, Bool.false_eq_true, ite_false, ite_true,
        bind_assoc, pure_bind, runBind]
    · split <;> simp_all only <;> rfl
    · split <;> simp_all only
      split <;> simp_all only <;> rfl

theorem publicRweaken : publicProp → publicRprop :=
  fun h R warn native b r s _ => h R warn native b r s (fun impossible => Bool.noConfusion impossible)

theorem publicRproven : publicRprop := publicRweaken publicProven

private def dispatch {R : Type} (ranges : RangeOps R) : RangeOps (Sum R I64) where
  first := fun | .inl r => ranges.first r | .inr i => pure i
  last := fun | .inl r => ranges.last r | .inr i => pure i
  length := fun | .inl r => ranges.length r | .inr _ => pure (int 1)
  slice := fun b arg => match arg with
    | .inl r => ranges.slice b r
    | .inr i => do return .inl (← liftBit (Models1Group16.getBit (← readObject b) i))

private def Linked (reasonable : Bool) : Prop :=
  ∀ (R : Type) (rt : AllocationData) (ranges : RangeOps R) (warn : ObjectM Unit)
    (convert : ObjectM Packed) (narrow : Packed → ObjectM (Ref 1))
    (b : Ref 1) (r : Argument R) (s : ObjectState), (reasonable = true → input b s) →
    let native := spliceNative rt (dispatch ranges) convert narrow
    let actual := (publicSplice warn native b r).run s
    match (normalize warn r).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok arg, after) => actual = (native b arg).run after

def linkedProp : Prop := Linked false
def linkedRprop : Prop := Linked true

theorem linkedProven : linkedProp := by
  intro R rt ranges warn convert narrow b r s _
  simp only [publicSplice, runBind]
  split <;> simp_all only

theorem linkedRweaken : linkedProp → linkedRprop :=
  fun h R rt ranges warn convert narrow b r s _ =>
    h R rt ranges warn convert narrow b r s (fun impossible => Bool.noConfusion impossible)

theorem linkedRproven : linkedRprop := linkedRweaken linkedProven

private def packItems {I X : Type} [ForIn ObjectM I X] (rt : AllocationData)
    (convert : X → ObjectM Bool) (items : I) (n : I64) : ObjectM (Ref 1) := do
  let out ← undefObject rt ⟨[n], rfl⟩
  let mut i := int 1
  for item in items do
    let array ← readObject out
    if i < int 1 ∨ array.len < i then throw .bounds
    let bit ← convert item
    let current ← readObject out
    liftBit (unsafeBitSetIndex current.chunks bit i)
    i := i + int 1
  return out

private def spliceIterable {R I X : Type} [ForIn ObjectM I X] (rt : AllocationData)
    (ranges : RangeOps R) (warn : ObjectM Unit) (narrow : Packed → ObjectM (Ref 1))
    (length : I → ObjectM I64) (convert : X → ObjectM Bool)
    (b : Ref 1) (r : Argument R) (items : I) : ObjectM (Sum Bool (Ref 1)) := do
  let n ← length items
  let bins ← packItems rt convert items n
  publicSplice warn (spliceNative rt (dispatch ranges) (pure ⟨1, bins⟩) narrow) b r

private def Iterable (reasonable : Bool) : Prop :=
  ∀ (R I X : Type) (iterator : ForIn ObjectM I X) (rt : AllocationData)
    (ranges : RangeOps R) (warn : ObjectM Unit) (narrow : Packed → ObjectM (Ref 1))
    (length : I → ObjectM I64) (convert : X → ObjectM Bool)
    (b : Ref 1) (r : Argument R) (items : I) (s : ObjectState),
    (reasonable = true → input b s) →
    letI := iterator
    let actual := (spliceIterable rt ranges warn narrow length convert b r items).run s
    match (length items).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok n, after) =>
      match (packItems rt convert items n).run after with
      | (.error e, final) => actual = (.error e, final)
      | (.ok bins, final) =>
        actual = (publicSplice warn
          (spliceNative rt (dispatch ranges) (pure ⟨1, bins⟩) narrow) b r).run final

def iterableProp : Prop := Iterable false
def iterableRprop : Prop := Iterable true

theorem iterableProven : iterableProp := by
  intro R I X iterator rt ranges warn narrow length convert b r items s _
  simp only [spliceIterable, runBind]
  split <;> simp_all only
  split <;> simp_all only

theorem iterableRweaken : iterableProp → iterableRprop :=
  fun h R I X iterator rt ranges warn narrow length convert b r items s _ =>
    h R I X iterator rt ranges warn narrow length convert b r items s
      (fun impossible => Bool.noConfusion impossible)

theorem iterableRproven : iterableRprop := iterableRweaken iterableProven

def entries : List Registry.Entry := [
  { id := "bitarray-extended-1126-1134", juliaFile := "base/bitarray.jl"
    juliaFns := ["splice!(B::BitVector, r::Union{AbstractUnitRange{Int}, Integer}, ins)"]
    source := "base/bitarray.jl:1126-1134"
    statement := "Checks insertion length, allocates and fills the temporary packed vector via checked one-based stores before normalizing the splice index. Earlier failures preserve their effects and prevent the splice call."
    status := .proven, prop := ``iterableProp, thm := some ``iterableProven,
    rprop := some ``iterableRprop, rweaken := some ``iterableRweaken, rstatus := .proven,
    rthm := some ``iterableRproven },
  { id := "bitarray-extended-1082-1085", juliaFile := "base/bitarray.jl"
    juliaFns := ["splice!(B::BitVector, r::Union{AbstractUnitRange{Int}, Integer}, ins::AbstractArray = _default_bit_splice)"]
    source := "base/bitarray.jl:1082-1085"
    statement := "Forwards ranges unchanged. For Integer arguments, Boolean deprecation precedes conversion. Errors retain their effects and prevent native splice."
    status := .proven, prop := ``publicProp, thm := some ``publicProven,
    rprop := some ``publicRprop, rweaken := some ``publicRweaken, rstatus := .proven,
    rthm := some ``publicRproven },
  { id := "bitarray-extended-1082-1085-linked", juliaFile := "base/bitarray.jl"
    juliaFns := ["splice!(B::BitVector, r::Union{AbstractUnitRange{Int}, Integer}, ins::AbstractArray = _default_bit_splice)"]
    source := "base/bitarray.jl:1082-1124"
    statement := "Links public range and Integer dispatch to the packed mutation. Integer endpoints and length use scalar methods, and the removed Integer-index element is read by checked native indexing."
    status := .proven, prop := ``linkedProp, thm := some ``linkedProven,
    rprop := some ``linkedRprop, rweaken := some ``linkedRweaken, rstatus := .proven,
    rthm := some ``linkedRproven },
  { id := "bitarray-extended-1087-1124", juliaFile := "base/bitarray.jl"
    juliaFns := ["_splice_int!(B::BitVector, r, ins)"]
    source := "base/bitarray.jl:1087-1124"
    statement := "Reads both endpoints before checking bounds and converting inserts. Tail insertion appends before allocating an empty result; other splices read the removed selection before copying the retained suffix and inserted bits."
    status := .proven, prop := ``nativeProp, thm := some ``nativeProven,
    rprop := some ``nativeRprop, rweaken := some ``nativeRweaken, rstatus := .proven,
    rthm := some ``nativeRproven }]

end JuliaLean.Proofs.base.bitarray.ExtendedSplice
