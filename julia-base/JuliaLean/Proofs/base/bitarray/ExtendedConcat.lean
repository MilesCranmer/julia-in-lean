import JuliaLean.base.bitarray
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.bitarray.ExtendedConcat

open JuliaLean JuliaLean.Reasonable JuliaLean.base.bitarray

private abbrev Heap := JuliaLean.base.array.MutableMemory U64
private abbrev Error := JuliaLean.base.array.Error

private def VectorInput (b : BitVector) : Prop :=
  ReasonableArray [(1, b.len.val)] b.len.val.toNat

private theorem runBind {α β : Type} (f : BitMutationM α) (g : α → BitMutationM β)
    (s : Heap) : ((f >>= g).run s) =
      (match f.run s with
       | (.ok x, s') => (g x).run s'
       | (.error e, s') => (.error e, s')) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases f s with
  | mk result final => cases result <;> rfl

private theorem runPure {A : Type} (x : A) (s : Heap) :
    (pure x : BitMutationM A).run s = (.ok x, s) := rfl

private def VcatEmpty (reasonable : Bool) : Prop :=
  ∀ (allocate : I64 → BitMutationM BitVector) (s : Heap),
    (reasonable = true → ReasonableAxes [(1, 0)]) →
    (bitArrayVcatVectors [] allocate).run s = (allocate (int 0)).run s

def vcatEmptyProp : Prop := VcatEmpty false
def vcatEmptyRprop : Prop := VcatEmpty true

theorem vcatEmptyProven : vcatEmptyProp := by
  intro allocate s _
  simp only [bitArrayVcatVectors, List.forIn_nil, runBind, runPure]
  cases (allocate (int 0)).run s with
  | mk result state => cases result <;> rfl

theorem vcatEmptyRweaken : vcatEmptyProp → vcatEmptyRprop := by
  intro h allocate s _
  exact h allocate s (fun impossible => Bool.noConfusion impossible)

theorem vcatEmptyRproven : vcatEmptyRprop := vcatEmptyRweaken vcatEmptyProven

private def HcatMismatch (reasonable : Bool) : Prop :=
  ∀ (a b : BitVector) (allocate : I64 → I64 → BitMutationM BitMatrix) (s : Heap),
    (reasonable = true → VectorInput a ∧ VectorInput b) →
    a.len ≠ b.len → (bitArrayHcatVectors [a, b] allocate).run s =
      (.error (.dimensionMismatch "dimensions must match"), s)

def hcatMismatchProp : Prop := HcatMismatch false
def hcatMismatchRprop : Prop := HcatMismatch true

theorem hcatMismatchProven : hcatMismatchProp := by
  intro a b allocate s _ h
  have hne : (b.len != a.len) = true := by
    simpa using Ne.symm h
  have hv : (int 2).val = 2 := by decide
  have second : [a, b].getD ((int 2).val.toNat - 1) a = b := by
    rw [hv]
    rfl
  have range : JuliaLean.base.array.intRange (int 2) (int ([a, b].length : Int)) = [int 2] := by
    change ((List.range (((int 2).val - (int 2).val + 1).toNat)).map
      (fun (k : Nat) => JInt.wrap .i64 ((int 2).val + ↑k))) = [int 2]
    simp only [hv]
    rfl
  simp only [bitArrayHcatVectors, pure_bind, range, List.forIn_cons, List.forIn_nil,
    second, hne, if_true]
  rfl

theorem hcatMismatchRweaken : hcatMismatchProp → hcatMismatchRprop := by
  intro h a b allocate s _
  exact h a b allocate s (fun impossible => Bool.noConfusion impossible)

theorem hcatMismatchRproven : hcatMismatchRprop := hcatMismatchRweaken hcatMismatchProven

private theorem sumVectorLengths (vectors : List BitVector) (n : I64) :
    (forIn vectors n fun b acc => (pure (.yield (acc + b.len)) : BitMutationM (ForInStep I64))) =
      pure (vectors.foldl (fun acc b => acc + b.len) n) := by
  induction vectors generalizing n with
  | nil => rfl
  | cons b rest ih => simp only [List.forIn_cons, List.foldl_cons, pure_bind, ih]

private def writeVectors {N : Nat} (out : BitArray N) (position : I64) :
    List BitVector → BitMutationM (BitArray N)
  | [] => pure out
  | b :: rest => do
    copyChunks out.chunks position b.chunks (int 1) b.len
    writeVectors out (position + b.len) rest

private theorem writeVectors_eq {N : Nat} (out : BitArray N) (position : I64)
    (vectors : List BitVector) :
    (do
      let _ ← forIn vectors position fun b dest => do
        copyChunks out.chunks dest b.chunks (int 1) b.len
        pure (.yield (dest + b.len))
      pure out : BitMutationM (BitArray N)) = writeVectors out position vectors := by
  induction vectors generalizing position with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.forIn_cons, writeVectors, bind_assoc, pure_bind]
    exact congrArg _ (funext fun () => by simpa only [bind_assoc, pure_bind] using ih (position + b.len))

private def VcatVectors (reasonable : Bool) : Prop :=
  ∀ (vectors : List BitVector) (rt : Models1Group15.AllocationData) (s : Heap),
    (reasonable = true → ∀ b ∈ vectors, VectorInput b) →
    let allocate := fun n => Models1Group15.nativeTupleUndef rt (N := 1) ⟨[n], rfl⟩
    let actual := (bitArrayVcatVectors vectors allocate).run s
    match (allocate (vectors.foldl (fun n b => n + b.len) (int 0))).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok out, after) => actual = (writeVectors out (int 1) vectors).run after

def vcatVectorsProp : Prop := VcatVectors false
def vcatVectorsRprop : Prop := VcatVectors true

theorem vcatVectorsProven : vcatVectorsProp := by
  intro vectors rt s _
  let alloc (n : I64) := Models1Group15.nativeTupleUndef rt (N := 1) ⟨[n], rfl⟩
  have model :
      bitArrayVcatVectors vectors alloc =
        (alloc (vectors.foldl (fun n b => n + b.len) (int 0)) >>= fun out =>
          writeVectors out (int 1) vectors) := by
    change (do
      let count ← forIn vectors (int 0) fun (b : BitVector) n => pure (.yield (n + b.len))
      let out ← alloc count
      let _ ← forIn vectors (int 1) fun (b : BitVector) d => do
        copyChunks out.chunks d b.chunks (int 1) b.len
        pure (.yield (d + b.len))
      pure out) = _
    have total := sumVectorLengths vectors (int 0)
    rw [total, pure_bind]
    exact congrArg _ (funext fun out => writeVectors_eq out (int 1) vectors)
  change match (alloc _).run s with
    | (.error e, after) => (bitArrayVcatVectors vectors alloc).run s = (.error e, after)
    | (.ok out, after) => (bitArrayVcatVectors vectors alloc).run s =
        (writeVectors out (int 1) vectors).run after
  rw [model]
  let n := vectors.foldl (fun n b => n + b.len) (int 0)
  have step := runBind (alloc n) (fun out => writeVectors out (int 1) vectors) s
  change (match (alloc n).run s with
    | (.error e, after) => ((alloc n) >>= fun out => writeVectors out (int 1) vectors).run s = (.error e, after)
    | (.ok out, after) => ((alloc n) >>= fun out => writeVectors out (int 1) vectors).run s =
        (writeVectors out (int 1) vectors).run after)
  rw [step]
  cases (alloc n).run s with
  | mk result after => cases result <;> rfl

theorem vcatVectorsRweaken : vcatVectorsProp → vcatVectorsRprop :=
  fun h vectors rt s _ => h vectors rt s (fun impossible => Bool.noConfusion impossible)

theorem vcatVectorsRproven : vcatVectorsRprop := vcatVectorsRweaken vcatVectorsProven

private abbrev Column := Sum BitVector BitMatrix

private def rows : Column → I64
  | .inl b => b.len
  | .inr b => b.dims.getD 0 (int 1)

private def columns : Column → I64
  | .inl _ => int 1
  | .inr b => b.dims.getD 1 (int 1)

private def flattenCol : Column → BitVector
  | .inl b => b
  | .inr b => ⟨b.chunks, b.len, []⟩

private def checkRows (vectorOnly : Bool) (height index : I64) : List Column → Except Error Unit
  | [] => .ok ()
  | a :: rest =>
    if rows a = height then checkRows vectorOnly height (index + int 1) rest
    else .error (.dimensionMismatch (if vectorOnly then
      s!"dimensions must match: {index.val}-th argument has length {(rows a).val}, should have {height.val}"
      else s!"row lengths must match: {index.val}-th element has first dim {(rows a).val}, should have {height.val}"))

private def makeHcat (rt : Models1Group15.AllocationData) (height width : I64)
    (xs : List Column) : BitMutationM (BitArray 2) := do
  let b ← Models1Group15.nativeTupleUndef rt ⟨[height, width], rfl⟩
  writeVectors b (int 1) (xs.map flattenCol)

private def hcatPlan (vectorOnly : Bool) : List Column → Except Error (I64 × I64)
  | [] => .error .bounds
  | a :: rest => do
    let height := rows a
    let width := if vectorOnly then int (rest.length + 1)
      else (a :: rest).foldl (fun n b => n + columns b) (int 0)
    checkRows vectorOnly height (int 2) rest
    pure (height, width)

private def hcat (vectorOnly : Bool) (rt : Models1Group15.AllocationData) (xs : List Column) :
    BitMutationM (BitArray 2) :=
  match hcatPlan vectorOnly xs with
  | .error e => throw e
  | .ok (height, width) => makeHcat rt height width xs

private def colInput : Column → Prop
  | .inl b => VectorInput b
  | .inr b => ReasonableArray (b.dims.map fun d => (1, d.val)) b.len.val.toNat

private def Hcat (vectorOnly reasonable : Bool) : Prop :=
  ∀ (rt : Models1Group15.AllocationData) (xs : List Column) (s : Heap),
    (vectorOnly = true → ∃ vs : List BitVector, xs = vs.map Sum.inl) →
    (reasonable = true → ∀ a ∈ xs, colInput a) →
    let actual := (hcat vectorOnly rt xs).run s
    match hcatPlan vectorOnly xs with
    | .error e => actual = (.error e, s)
    | .ok (height, width) =>
      match (Models1Group15.nativeTupleUndef rt ⟨[height, width], rfl⟩).run s with
      | (.error e, after) => actual = (.error e, after)
      | (.ok b, after) => actual = (writeVectors b (int 1) (xs.map flattenCol)).run after

def hcatVectorsProp : Prop := Hcat true false
def hcatVectorsRprop : Prop := Hcat true true
def hcatMixedProp : Prop := Hcat false false
def hcatMixedRprop : Prop := Hcat false true

private theorem hcatProof (vectorOnly : Bool) : Hcat vectorOnly false := by
  intro rt xs s _ _
  simp only [hcat]
  split <;> simp_all only
  · rfl
  · simp only [makeHcat, runBind]
    split <;> simp_all only

theorem hcatVectorsProven : hcatVectorsProp := hcatProof true
theorem hcatMixedProven : hcatMixedProp := hcatProof false

private theorem hcatWeaken (vectorOnly : Bool) : Hcat vectorOnly false → Hcat vectorOnly true :=
  fun h rt xs s only _ => h rt xs s only (fun impossible => Bool.noConfusion impossible)

theorem hcatVectorsRweaken : hcatVectorsProp → hcatVectorsRprop := hcatWeaken true
theorem hcatMixedRweaken : hcatMixedProp → hcatMixedRprop := hcatWeaken false
theorem hcatVectorsRproven : hcatVectorsRprop := hcatVectorsRweaken hcatVectorsProven
theorem hcatMixedRproven : hcatMixedRprop := hcatMixedRweaken hcatMixedProven

private structure RowBuffers (B : Type) where
  reserve : I64 → BitMutationM B
  push : B → I64 → BitMutationM Unit
  ones : I64 → BitMutationM B
  get : B → I64 → BitMutationM I64
  set : B → I64 → I64 → BitMutationM Unit

private def copyRows {B : Type} (buf : RowBuffers B) (out : BitArray 2) (sizes offsets : B)
    (width : I64) (xs : List BitMatrix) : BitMutationM (BitArray 2) := do
  let mut destination := int 1
  for _ in JuliaLean.base.array.intRange (int 1) width do
    let mut k := int 1
    for a in xs do
      let source ← buf.get offsets k
      let count ← buf.get sizes k
      Models1Group15.copyChunks out.chunks destination a.chunks source count
      let previous ← buf.get offsets k
      let advance ← buf.get sizes k
      buf.set offsets k (previous + advance)
      destination := destination + (← buf.get sizes k)
      k := k + int 1
  return out

private def prepareRows {B : Type} (buf : RowBuffers B) (sizes : B) (xs : List BitMatrix) :
    BitMutationM I64 := do
  let mut total := int 0
  for a in xs do
    let rows := a.dims.getD 0 (int 1)
    total := total + rows
    buf.push sizes rows
  return total

private def checkColumns (width index : I64) : List BitMatrix → Except Error Unit
  | [] => .ok ()
  | a :: rest =>
    let cols := a.dims.getD 1 (int 1)
    if cols = width then checkColumns width (index + int 1) rest
    else .error (.dimensionMismatch s!"column lengths must match: {index.val}-th element has second dim {cols.val}, should have {width.val}")

private def joinRows {B : Type} (rt : Models1Group15.AllocationData) (buf : RowBuffers B)
    (sizes : B) (height : I64) (xs : List BitMatrix) : BitMutationM (BitArray 2) := do
  let first ← match xs with
    | [] => throw .bounds
    | a :: _ => pure a
  let width := first.dims.getD 1 (int 1)
  match checkColumns width (int 2) xs.tail with
  | .error e => throw e
  | .ok () =>
    let out ← Models1Group15.nativeTupleUndef rt ⟨[height, width], rfl⟩
    let offsets ← buf.ones (int xs.length)
    copyRows buf out sizes offsets width xs

private def vcatMatrices {B : Type} (rt : Models1Group15.AllocationData) (buf : RowBuffers B)
    (xs : List BitMatrix) : BitMutationM (BitArray 2) := do
  let sizes ← buf.reserve (int xs.length)
  let height ← prepareRows buf sizes xs
  joinRows rt buf sizes height xs

private def rowsOutcome {B : Type} (rt : Models1Group15.AllocationData) (buf : RowBuffers B)
    (sizes : B) (height : I64) (xs : List BitMatrix) (s : Heap) :
    Except Error (BitArray 2) × Heap :=
  match xs with
  | [] => (.error .bounds, s)
  | first :: rest =>
    let width := first.dims.getD 1 (int 1)
    match checkColumns width (int 2) rest with
    | .error e => (.error e, s)
    | .ok () =>
      match (Models1Group15.nativeTupleUndef rt ⟨[height, width], rfl⟩).run s with
      | (.error e, after) => (.error e, after)
      | (.ok out, after) =>
        match (buf.ones (int (first :: rest).length)).run after with
        | (.error e, final) => (.error e, final)
        | (.ok offsets, ready) => (copyRows buf out sizes offsets width (first :: rest)).run ready

private theorem joinRows_run {B : Type} (rt : Models1Group15.AllocationData) (buf : RowBuffers B)
    (sizes : B) (height : I64) (xs : List BitMatrix) (s : Heap) :
    (joinRows rt buf sizes height xs).run s = rowsOutcome rt buf sizes height xs s := by
  cases xs with
  | nil => rfl
  | cons first rest =>
    simp only [joinRows, rowsOutcome, pure_bind, List.tail_cons]
    split
    · rfl
    · simp only [runBind]
      split <;> simp_all only
      split <;> simp_all only

private def VcatMatrices (reasonable : Bool) : Prop :=
  ∀ (B : Type) (rt : Models1Group15.AllocationData) (buf : RowBuffers B)
    (xs : List BitMatrix) (s : Heap),
    (reasonable = true → ∀ b ∈ xs, colInput (.inr b)) →
    let actual := (vcatMatrices rt buf xs).run s
    match (buf.reserve (int xs.length)).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok sizes, after) =>
      match (prepareRows buf sizes xs).run after with
      | (.error e, final) => actual = (.error e, final)
      | (.ok height, ready) => actual = rowsOutcome rt buf sizes height xs ready

def vcatMatricesProp : Prop := VcatMatrices false
def vcatMatricesRprop : Prop := VcatMatrices true

theorem vcatMatricesProven : vcatMatricesProp := by
  intro B rt buf xs s _
  simp only [vcatMatrices, runBind]
  split <;> simp_all only
  split <;> simp_all only [joinRows_run]

theorem vcatMatricesRweaken : vcatMatricesProp → vcatMatricesRprop :=
  fun h B rt buf xs s _ => h B rt buf xs s (fun impossible => Bool.noConfusion impossible)

theorem vcatMatricesRproven : vcatMatricesRprop := vcatMatricesRweaken vcatMatricesProven

def entries : List Registry.Entry := [
  { id := "bitarray-extended-1898-1921", juliaFile := "base/bitarray.jl"
    juliaFns := ["vcat(::BitMatrix...)"]
    source := "base/bitarray.jl:1898-1921", status := .proven
    statement := "Records native row lengths before checking column counts. After allocation, visits output columns in order and appends each input's corresponding packed slice."
    prop := ``vcatMatricesProp, thm := some ``vcatMatricesProven
    rprop := some ``vcatMatricesRprop, rweaken := some ``vcatMatricesRweaken
    rstatus := .proven, rthm := some ``vcatMatricesRproven },
  { id := "bitarray-extended-1847-1858", juliaFile := "base/bitarray.jl"
    juliaFns := ["hcat(::BitVector...)"]
    source := "base/bitarray.jl:1847-1858", status := .proven
    statement := "Rejects mismatched vector lengths before allocating one column per input. Success copies the packed columns to successive positions."
    prop := ``hcatVectorsProp, thm := some ``hcatVectorsProven
    rprop := some ``hcatVectorsRprop, rweaken := some ``hcatVectorsRweaken
    rstatus := .proven, rthm := some ``hcatVectorsRproven },
  { id := "bitarray-extended-1874-1896", juliaFile := "base/bitarray.jl"
    juliaFns := ["hcat(::Union{BitMatrix,BitVector}...)"]
    source := "base/bitarray.jl:1874-1896", status := .proven
    statement := "Checks the common row count before allocation and sums the widths, with one column per vector. The packed arguments are then copied left to right."
    prop := ``hcatMixedProp, thm := some ``hcatMixedProven
    rprop := some ``hcatMixedRprop, rweaken := some ``hcatMixedRweaken
    rstatus := .proven, rthm := some ``hcatMixedRproven },
  { id := "bitarray-extended-1860-1872", juliaFile := "base/bitarray.jl"
    juliaFns := ["vcat(::BitVector...)"]
    source := "base/bitarray.jl:1860-1872", status := .proven
    statement := "Allocates a vector with the native sum of input lengths, then copies every packed segment in argument order to contiguous positions. Allocation and copy errors retain their effects."
    prop := ``vcatVectorsProp, thm := some ``vcatVectorsProven
    rprop := some ``vcatVectorsRprop, rweaken := some ``vcatVectorsRweaken
    rstatus := .proven, rthm := some ``vcatVectorsRproven },
  { id := "bitarray-extended-1847-1858-mismatch", juliaFile := "base/bitarray.jl"
    juliaFns := ["hcat(::BitVector...)"]
    source := "base/bitarray.jl:1847-1858", status := .proven
    statement := "Two BitVector columns of unequal length reject before allocation or any heap change."
    prop := ``hcatMismatchProp, thm := some ``hcatMismatchProven
    rprop := some ``hcatMismatchRprop, rweaken := some ``hcatMismatchRweaken
    rstatus := .proven, rthm := some ``hcatMismatchRproven },
  { id := "bitarray-extended-1860-1872-empty", juliaFile := "base/bitarray.jl"
    juliaFns := ["vcat(::BitVector...)"]
    source := "base/bitarray.jl:1860-1872", status := .proven
    statement := "The explicitly selected empty BitVector body requests a zero-length result and performs no packed copy after allocation."
    prop := ``vcatEmptyProp, thm := some ``vcatEmptyProven
    rprop := some ``vcatEmptyRprop, rweaken := some ``vcatEmptyRweaken
    rstatus := .proven, rthm := some ``vcatEmptyRproven }]

end JuliaLean.Proofs.base.bitarray.ExtendedConcat
