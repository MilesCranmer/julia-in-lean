import JuliaLean.base.bitarray
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.bitarray.ExtendedOffsets

open JuliaLean JuliaLean.Reasonable JuliaLean.base.bitarray
open JuliaLean.base.array (intRange mutableGet mutableSet)
open JuliaLean.base.int (and_int or_int not_int shl_int)

private abbrev Heap := JuliaLean.base.array.MutableMemory U64

private inductive Dense where
  | bool (read : I64 → BitMutationM Bool) (loadWord : I64 → I64 → BitMutationM U64)
  | real (check : I64 → BitMutationM Unit) (readUnchecked : I64 → BitMutationM U64)
  | other (convert : I64 → BitMutationM Bool)

private def readWord (read : I64 → BitMutationM U64) (source first last : I64) :
    BitMutationM (U64 × I64) := do
  let mut word := u64 0
  let mut source := source
  for j in intRange first last do
    word := or_int word (shl_int (← read source) j)
    source := source + int 1
  return (word, source)

-- base/multidimensional.jl:1459-1511, including the pass that checks every conversion first.
private def packReal (check : I64 → BitMutationM Unit) (read : I64 → BitMutationM U64)
    (bc : Nat) (dest source count : I64) : BitMutationM Unit := do
  for i in intRange (int 1) count do
    check (i + (source - int 1))
  let (kd0, ld0) := getChunksId dest
  let (kd1, ld1) := getChunksId (dest + count - int 1)
  let low := not_int (shl_int u64Max ld0)
  let high := shl_int u64Max (ld1 + int 1)
  let single := kd1 - kd0 = int 0
  let firstKeep := if single then or_int low high else low
  let lastKeep := if single then firstKeep else high
  let mut chunk := kd0
  let mut i := source
  if ld0 > int 0 then
    let (word, next) ← readWord read i ld0 (if single then ld1 else int 63)
    let old ← mutableGet bc kd0
    mutableSet bc (or_int (and_int old firstKeep) (and_int word (not_int firstKeep))) kd0
    i := next
    chunk := chunk + int 1
  for _ in intRange (int 1) (div64 (count - i + source)) do
    let (word, next) ← readWord read i (int 0) (int 63)
    mutableSet bc word chunk
    i := next
    chunk := chunk + int 1
  if chunk ≤ kd1 then
    if chunk ≠ kd1 then throw (.assertion "bind != kd1")
    let (word, _) ← readWord read i (int 0) ld1
    let old ← mutableGet bc kd1
    mutableSet bc (or_int (and_int old lastKeep) (and_int word (not_int lastKeep))) kd1

private def packDense (mode : Dense) (bc : Nat) (dest source count : I64) : BitMutationM Unit :=
  match mode with
  | .bool read load => copyToBitArrayChunksBool bc dest () source count (fun _ => read)
      (fun _ i => i) load
  | .real check read => packReal check read bc dest source count
  | .other convert => do
    let stop := dest + count - int 1
    let mut d := dest
    let mut s := source
    while d ≤ stop do
      unsafeBitSetIndex bc (← convert s) d
      d := d + int 1
      s := s + int 1

private inductive Source where
  | packed (rank : Nat) (value : BitArray rank)
  | dense (axes : List (Int × Int)) (len : I64) (mode : Dense)

private def length : Source → I64
  | .packed _ b => b.len
  | .dense _ n _ => n

private def reasonableArray {N : Nat} (b : BitArray N) : Prop :=
  ReasonableArray ((bitArraySizeRanked b).map fun i => (1, i.val)) b.len.val.toNat

private def reasonableSource : Source → Prop
  | .packed _ b => reasonableArray b
  | .dense axes n _ => ReasonableArray axes n.val.toNat

private def packFrom (bc : Nat) (source : Source) (d s n : I64) : BitMutationM Unit :=
  match source with
  | .packed _ b => Models1Group15.copyToBitArrayChunks bc d b s n
  | .dense _ _ mode => packDense mode bc d s n

private def unsafeNative {N : Nat} (dest : BitArray N) (src : Source) (d s n : I64) :
    BitMutationM (BitArray N) := do
  packFrom dest.chunks src d s n
  return dest

private def checkedNative {N : Nat} (dest : BitArray N) (src : Source) (d s n : I64) :
    BitMutationM (BitArray N) := do
  if n = int 0 then return dest
  if n < int 0 then throw (.argument "Number of elements to copy must be non-negative.")
  if s < int 1 ∨ d < int 1 ∨ n > length src - s + int 1 ∨ n > dest.len - d + int 1 then
    throw .bounds
  unsafeNative dest src d s n

private def copyDense {N : Nat} (dest : BitArray N) (axes : List (Int × Int)) (n : I64)
    (mode : Dense) : BitMutationM (BitArray N) := do
  if n > dest.len then throw .bounds
  if n = int 0 then return dest
  unsafeNative dest (.dense axes n mode) (int 1) (int 1) n

private structure Offsets where
  dest : BitMutationM I64
  source : BitMutationM I64
  count : BitMutationM I64

private def convertOffsets (o : Offsets) : BitMutationM (I64 × I64 × I64) := do
  return (← o.dest, ← o.source, ← o.count)

private def copyOffsets {N : Nat} (checked : Bool) (dest : BitArray N) (src : Source) (o : Offsets) :
    BitMutationM (BitArray N) := do
  let (d, s, n) ← convertOffsets o
  if checked then checkedNative dest src d s n else unsafeNative dest src d s n

private theorem runBind {A B : Type} (act : BitMutationM A) (next : A → BitMutationM B)
    (h : Heap) : ((act >>= next).run h) = match act.run h with
      | (.ok a, after) => (next a).run after
      | (.error e, after) => (.error e, after) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases act h with
  | mk result after => cases result <;> rfl

private def Checked (reasonable : Bool) : Prop :=
  ∀ (N : Nat) (dest : BitArray N) (src : Source) (d s n : I64) (h : Heap),
    (reasonable = true → reasonableArray dest ∧ reasonableSource src) →
    let actual := (checkedNative dest src d s n).run h
    if n = int 0 then actual = (.ok dest, h)
    else if n < int 0 then actual = (.error (.argument "Number of elements to copy must be non-negative."), h)
    else if s < int 1 ∨ d < int 1 ∨ n > length src - s + int 1 ∨ n > dest.len - d + int 1 then
      actual = (.error .bounds, h)
    else actual = (unsafeNative dest src d s n).run h

def checkedProp : Prop := Checked false
def checkedRprop : Prop := Checked true

theorem checkedProven : checkedProp := by
  intro N dest src d s n h _
  by_cases hz : n = int 0
  · simp only [checkedNative, if_pos hz]
    rfl
  by_cases hn : n < int 0
  · simp only [checkedNative, if_neg hz, if_pos hn]
    rfl
  by_cases hb : s < int 1 ∨ d < int 1 ∨ n > length src - s + int 1 ∨ n > dest.len - d + int 1
  · simp only [checkedNative, if_neg hz, if_neg hn, if_pos hb]
    rfl
  · simp only [checkedNative, if_neg hz, if_neg hn, if_neg hb]

theorem checkedRweaken : checkedProp → checkedRprop :=
  fun h N dest src d s n heap _ => h N dest src d s n heap (fun impossible => Bool.noConfusion impossible)

theorem checkedRproven : checkedRprop := checkedRweaken checkedProven

private def OffsetsContract (checked reasonable : Bool) : Prop :=
  ∀ (N : Nat) (dest : BitArray N) (src : Source) (o : Offsets) (s : Heap),
    (reasonable = true → reasonableArray dest ∧ reasonableSource src) →
    let actual := (copyOffsets checked dest src o).run s
    match o.dest.run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok d, beforeSource) =>
      match o.source.run beforeSource with
      | (.error e, after) => actual = (.error e, after)
      | (.ok offset, beforeCount) =>
        match o.count.run beforeCount with
        | (.error e, after) => actual = (.error e, after)
        | (.ok n, after) =>
          if checked then actual = (checkedNative dest src d offset n).run after
          else match (packFrom dest.chunks src d offset n).run after with
            | (.error e, final) => actual = (.error e, final)
            | (.ok (), final) => actual = (.ok dest, final)

def offsetsProp : Prop := OffsetsContract true false
def offsetsRprop : Prop := OffsetsContract true true
def unsafeProp : Prop := OffsetsContract false false
def unsafeRprop : Prop := OffsetsContract false true

private theorem offsetsProof (checked : Bool) : OffsetsContract checked false := by
  intro N dest src o s _
  rw [show copyOffsets checked dest src o = (do
    let d ← o.dest
    let off ← o.source
    let n ← o.count
    if checked then checkedNative dest src d off n else unsafeNative dest src d off n) by
      simp [copyOffsets, convertOffsets, bind_assoc, pure_bind]]
  simp only [runBind]
  split <;> simp_all only
  split <;> simp_all only
  split <;> simp_all only
  cases checked <;> simp only [Bool.false_eq_true, ite_false, ite_true, unsafeNative, runBind]
  split <;> simp_all only <;> rfl

theorem offsetsProven : offsetsProp := offsetsProof true
theorem unsafeProven : unsafeProp := offsetsProof false

private theorem offsetsWeaken (checked : Bool) : OffsetsContract checked false →
    OffsetsContract checked true :=
  fun h N dest src o s _ => h N dest src o s (fun impossible => Bool.noConfusion impossible)

theorem offsetsRweaken : offsetsProp → offsetsRprop := offsetsWeaken true
theorem unsafeRweaken : unsafeProp → unsafeRprop := offsetsWeaken false
theorem offsetsRproven : offsetsRprop := offsetsRweaken offsetsProven
theorem unsafeRproven : unsafeRprop := unsafeRweaken unsafeProven

private def DenseContract (reasonable : Bool) : Prop :=
  ∀ (N : Nat) (dest : BitArray N) (axes : List (Int × Int)) (n : I64) (mode : Dense) (s : Heap),
    (reasonable = true → reasonableArray dest ∧ ReasonableArray axes n.val.toNat) →
    let actual := (copyDense dest axes n mode).run s
    (n > dest.len → actual = (.error .bounds, s)) ∧
    (¬ n > dest.len → n = int 0 → actual = (.ok dest, s)) ∧
    (¬ n > dest.len → n ≠ int 0 → actual = (unsafeNative dest (.dense axes n mode) (int 1) (int 1) n).run s)

def denseProp : Prop := DenseContract false
def denseRprop : Prop := DenseContract true

theorem denseProven : denseProp := by
  intro N dest axes n mode s _
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp only [copyDense, if_pos h]
    rfl
  · intro h hz
    simp only [copyDense, if_neg h, if_pos hz]
    rfl
  · intro h hn
    simp only [copyDense, if_neg h, if_neg hn]

theorem denseRweaken : denseProp → denseRprop :=
  fun h N dest axes n mode s _ => h N dest axes n mode s (fun impossible => Bool.noConfusion impossible)

theorem denseRproven : denseRprop := denseRweaken denseProven

private def entry (lines fn statement : String) (p h rp rw rh : Lean.Name) : Registry.Entry :=
  { id := "bitarray-extended-" ++ lines, juliaFile := "base/bitarray.jl", juliaFns := [fn],
    source := "base/bitarray.jl:" ++ lines ++ "; base/multidimensional.jl:1438-1511",
    statement, status := .proven, prop := p, thm := some h, rprop := some rp,
    rweaken := some rw, rstatus := .proven, rthm := some rh }

def entries : List Registry.Entry := [
  entry "449-452" "unsafe_copyto!(dest::BitArray, doffs::Integer, src::Union{BitArray,Array}, soffs::Integer, n::Integer)"
    "Converts offsets and count in source order before selecting the packed, dense Bool, dense Real, or generic dense copying path. Returns the original destination on success."
    ``unsafeProp ``unsafeProven ``unsafeRprop ``unsafeRweaken ``unsafeRproven,
  entry "454-455" "copyto!(dest::BitArray, doffs::Integer, src::Union{BitArray,Array}, soffs::Integer, n::Integer)"
    "Converts all three Integer arguments in order before the native bounds and zero-count checks. The first failed conversion retains its effects."
    ``offsetsProp ``offsetsProven ``offsetsRprop ``offsetsRweaken ``offsetsRproven,
  entry "456-464" "_copyto_int!(dest::BitArray, doffs::Int, src::Union{BitArray,Array}, soffs::Int, n::Int)"
    "Zero count returns unchanged before bounds checks. Negative count and invalid bounds reject before packing, and other copies dispatch to the corresponding packing loop."
    ``checkedProp ``checkedProven ``checkedRprop ``checkedRweaken ``checkedRproven,
  entry "466-470" "copyto!(dest::BitArray, src::Array)"
    "Rejects a source longer than its destination, returns unchanged for a fitting empty source, and otherwise packs the full dense source from index one."
    ``denseProp ``denseProven ``denseRprop ``denseRweaken ``denseRproven ]

end JuliaLean.Proofs.base.bitarray.ExtendedOffsets
