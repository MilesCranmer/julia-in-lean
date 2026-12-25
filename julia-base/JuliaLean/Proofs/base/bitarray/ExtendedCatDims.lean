import JuliaLean.base.bitarray
import JuliaLean.Reasonable.Array
import JuliaLean.Registry.Types

namespace JuliaLean.Proofs.base.bitarray.ExtendedCatDims

open JuliaLean JuliaLean.Reasonable JuliaLean.base.bitarray
open JuliaLean.base.bitarray.Models1Group15 (AllocationData falsesNative)

private abbrev Packed := Sigma BitArray
private abbrev Operand := Sum Packed Bool
private abbrev Heap := JuliaLean.base.array.MutableMemory U64
private abbrev Error := JuliaLean.base.array.Error

private def operandShape : Operand → List I64
  | .inl a => bitArraySizeRanked a.2
  | .inr _ => [int 1]

private def matchDim (d a b : I64) : Except Error I64 :=
  if a = b then .ok a
  else .error (.dimensionMismatch s!"mismatch in dimension {d.val} (expected {a.val} got {b.val})")

private def merge : I64 → List Bool → List I64 → List I64 → Except Error (List I64)
  | _, dims, [], [] => .ok (dims.map fun _ => int 1)
  | _, [], [], next => .ok next
  | d, [], a :: as, [] => do
    let _ ← matchDim d a (int 1)
    return int 1 :: (← merge (d + int 1) [] as [])
  | d, [], a :: as, b :: bs => do
    let next ← matchDim d a b
    return next :: (← merge (d + int 1) [] as bs)
  | d, cat :: cs, a :: as, [] => do
    let next := a + int (if cat then 1 else 0)
    return next :: (← merge (d + int 1) cs as [])
  | d, _ :: cs, [], b :: bs => do
    return b :: (← merge (d + int 1) cs [] bs)
  | d, cat :: cs, a :: as, b :: bs => do
    let next ← if cat then pure (a + b) else matchDim d a b
    return next :: (← merge (d + int 1) cs as bs)
termination_by _ dims a b => dims.length + a.length + b.length

private def plan (dim : I64) (xs : List Operand) : Except Error (List Bool × List I64) := do
  if dim ≤ int 0 then
    throw (.argument s!"All cat dimensions must be positive integers, but got {dim.val}")
  let cat := (List.range dim.val.toNat).map fun k => k + 1 == dim.val.toNat
  let shape ← match xs with
    | [] => pure (JuliaLean.base.abstractarray.catSizeShapeEmpty cat)
    | _ => xs.foldlM (fun shape x => merge (int 1) cat shape (operandShape x)) []
  return (cat, shape)

private def catNative (rt : AllocationData)
    (fill : (N : Nat) → BitArray N → List I64 → List Bool → List Operand → BitMutationM Unit)
    (dim : I64) (xs : List Operand) : BitMutationM Packed := do
  match plan dim xs with
  | .error e => throw e
  | .ok (cat, shape) =>
    let out ← falsesNative (N := shape.length) rt ⟨shape, rfl⟩
    fill shape.length out shape cat xs
    return ⟨shape.length, out⟩

private theorem runBind {A B : Type} (a : BitMutationM A) (k : A → BitMutationM B)
    (s : Heap) : ((a >>= k).run s) = match a.run s with
      | (.ok x, after) => (k x).run after
      | (.error e, after) => (.error e, after) := by
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind]
  cases a s with
  | mk result after => cases result <;> rfl

private def input : Operand → Prop
  | .inl a => ReasonableArray ((operandShape (.inl a)).map fun d => (1, d.val)) a.2.len.val.toNat
  | .inr _ => True

private def Cat (reasonable : Bool) : Prop :=
  ∀ (rt : AllocationData)
    (fill : (N : Nat) → BitArray N → List I64 → List Bool → List Operand → BitMutationM Unit)
    (dim : I64) (xs : List Operand) (s : Heap),
    (reasonable = true → ∀ x ∈ xs, input x) →
    let actual := (catNative rt fill dim xs).run s
    match plan dim xs with
    | .error e => actual = (.error e, s)
    | .ok (cat, shape) =>
      match (falsesNative (N := shape.length) rt ⟨shape, rfl⟩).run s with
      | (.error e, after) => actual = (.error e, after)
      | (.ok out, ready) =>
        match (fill shape.length out shape cat xs).run ready with
        | (.error e, after) => actual = (.error e, after)
        | (.ok (), after) => actual = (.ok ⟨shape.length, out⟩, after)

def catProp : Prop := Cat false
def catRprop : Prop := Cat true

theorem catProven : catProp := by
  intro rt fill dim xs s _
  simp only [catNative, runBind]
  split
  · rfl
  · rename_i cat shape planOk
    simp only [runBind]
    split <;> simp_all only
    split <;> simp_all only <;> rfl

theorem catRweaken : catProp → catRprop :=
  fun h rt fill dim xs s _ => h rt fill dim xs s (fun impossible => Bool.noConfusion impossible)

theorem catRproven : catRprop := catRweaken catProven

private def CatConvert (reasonable : Bool) : Prop :=
  ∀ (D : Type) (toInt : D → BitMutationM I64) (rt : AllocationData)
    (fill : (N : Nat) → BitArray N → List I64 → List Bool → List Operand → BitMutationM Unit)
    (dim : D) (xs : List Operand) (s : Heap),
    (reasonable = true → ∀ x ∈ xs, input x) →
    let actual := ((toInt dim >>= fun d => catNative rt fill d xs).run s)
    match (toInt dim).run s with
    | (.error e, after) => actual = (.error e, after)
    | (.ok d, after) => actual = (catNative rt fill d xs).run after

def catConvertProp : Prop := CatConvert false
def catConvertRprop : Prop := CatConvert true

theorem catConvertProven : catConvertProp := by
  intro D toInt rt fill dim xs s _
  rw [runBind]
  cases (toInt dim).run s with
  | mk result after => cases result <;> rfl

theorem catConvertRweaken : catConvertProp → catConvertRprop :=
  fun h D toInt rt fill dim xs s _ => h D toInt rt fill dim xs s
    (fun impossible => Bool.noConfusion impossible)

theorem catConvertRproven : catConvertRprop := catConvertRweaken catConvertProven

private def bounds (shape : List I64) (box : List (I64 × I64)) : Bool :=
  (shape.zip box).all fun (axis, first, last) =>
    first > last || (JuliaLean.base.abstractarray.checkindexOneTo axis first &&
      JuliaLean.base.abstractarray.checkindexOneTo axis last)

private def sizes (box : List (I64 × I64)) : List I64 :=
  box.map fun (first, last) => if first > last then int 0 else last - first + int 1

private def product (xs : List I64) : I64 := xs.foldl (· * ·) (int 1)

private def dimsString : List I64 → String
  | [] => "0-dimensional"
  | [n] => s!"{n.val}-element"
  | ns => String.intercalate "×" (ns.map fun n => toString n.val)

private def checkShape (srcLen : I64) (srcShape boxShape : List I64) : BitMutationM Unit :=
  match boxShape with
  | [n] =>
    unless srcLen == n do
      throw (.dimensionMismatch s!"tried to assign {srcLen.val} elements to {n.val} destinations")
  | _ =>
    if (if srcShape.length = 1 then srcLen == product boxShape
      else JuliaLean.AbstractArraySpecs.shapesMatch srcShape boxShape) then pure ()
    else throw (.dimensionMismatch
      s!"tried to assign {dimsString srcShape} array to {dimsString boxShape} destination")

private def positions : List ((I64 × I64) × I64) → List I64
  | [] => [int 0]
  | ((lo, hi), stride) :: rest =>
    (positions rest).flatMap fun offset =>
      (JuliaLean.base.array.intRange lo hi).map (fun i => offset + (i - int 1) * stride)

private def strides (shape : List I64) (stride : I64) : List I64 :=
  match shape with
  | [] => []
  | n :: ns => stride :: strides ns (stride * n)

-- multidimensional.jl:1516-1566 and 1574-1617 visit contiguous first-axis
-- runs, with the remaining axes advancing in column-major order.
private def writeBlock (out : Nat) (shape : List I64) (box : List (I64 × I64))
    (x : Operand) : BitMutationM Unit := do
  unless bounds shape box do throw .bounds
  let ls := sizes box
  let width := ls.headD (int 1)
  let first := (box.headD (int 1, int 1)).1
  let offsets := positions (box.tail.zip (strides shape (int 1)).tail)
  match x with
  | .inl packed =>
    checkShape packed.2.len (operandShape x) ls
    unless (if box.length = 1 then width == int 0 else packed.2.len == int 0) do
      let mut source := int 1
      for offset in offsets do
        Models1Group15.copyToBitArrayChunks out (first + offset) packed.2 source width
        source := source + width
  | .inr bit =>
    unless ls.any (· == int 0) do
      for offset in offsets do
        let _ ← Models1Group15.fillChunks out bit (first + offset) width
        pure ()

private def writeOperand (out : Nat) (shape : List I64) (cat : List Bool)
    (offsets : List I64) (x : Operand) : BitMutationM (List I64) := do
  let sz := operandShape x
  let ds := (shape.zip offsets).zipIdx
  let box := ds.map fun ((width, offset), i) =>
    if cat.getD i false then (offset + int 1, offset + sz.getD i (int 1))
    else (int 1, width)
  writeBlock out shape box x
  return ds.map fun ((_, offset), i) =>
    if cat.getD i false then offset + sz.getD i (int 1) else offset

private def writeOperands (N : Nat) (out : BitArray N) (shape : List I64)
    (cat : List Bool) (xs : List Operand) : BitMutationM Unit := do
  let _ ← xs.foldlM (writeOperand out.chunks shape cat) (List.replicate shape.length (int 0))
  pure ()

private def LinkedCat (reasonable : Bool) : Prop :=
  ∀ (rt : AllocationData) (dim : I64) (xs : List Operand) (s : Heap),
    (reasonable = true → ∀ x ∈ xs, input x) →
    let actual := (catNative rt writeOperands dim xs).run s
    match plan dim xs with
    | .error e => actual = (.error e, s)
    | .ok (cat, shape) =>
      match (falsesNative (N := shape.length) rt ⟨shape, rfl⟩).run s with
      | (.error e, after) => actual = (.error e, after)
      | (.ok out, ready) =>
        match (xs.foldlM (writeOperand out.chunks shape cat)
            (List.replicate shape.length (int 0))).run ready with
        | (.error e, after) => actual = (.error e, after)
        | (.ok _, after) => actual = (.ok ⟨shape.length, out⟩, after)

def linkedCatProp : Prop := LinkedCat false
def linkedCatRprop : Prop := LinkedCat true

theorem linkedCatProven : linkedCatProp := by
  intro rt dim xs s _
  simp only [catNative, writeOperands, bind_assoc, pure_bind, runBind]
  split
  · rfl
  · simp only [runBind]
    split <;> simp_all only
    split <;> simp_all only <;> rfl

theorem linkedCatRweaken : linkedCatProp → linkedCatRprop :=
  fun h rt dim xs s _ => h rt dim xs s (fun impossible => Bool.noConfusion impossible)

theorem linkedCatRproven : linkedCatRprop := linkedCatRweaken linkedCatProven

def entries : List Registry.Entry := [
  { id := "bitarray-extended-1925-1931", juliaFile := "base/bitarray.jl"
    juliaFns := ["_cat(dims::Int, X::Union{BitArray, Bool}...)"]
    source := "base/bitarray.jl:1925-1931; base/abstractarray.jl:1867-1942; base/multidimensional.jl:1516-1617"
    statement := "Allocates the false-filled result at the combined shape, then copies packed operands or fills scalar boxes in argument order. The copy advances through first-axis runs in column-major order and stops at the first failed shape check, read, or write."
    status := .proven, prop := ``linkedCatProp, thm := some ``linkedCatProven
    rstatus := .proven, rprop := some ``linkedCatRprop, rweaken := some ``linkedCatRweaken
    rthm := some ``linkedCatRproven },
  { id := "bitarray-extended-1924", juliaFile := "base/bitarray.jl"
    juliaFns := ["_cat(dims::Integer, X::Union{BitArray, Bool}...)"], source := "base/bitarray.jl:1924"
    statement := "Converts the dimension before selecting the native Int path. A failed conversion retains its effects and prevents shape calculation and padded packed allocation."
    status := .proven, prop := ``catConvertProp, thm := some ``catConvertProven
    rstatus := .proven, rprop := some ``catConvertRprop, rweaken := some ``catConvertRweaken
    rthm := some ``catConvertRproven },
  { id := "bitarray-extended-1925-1931-preparation", juliaFile := "base/bitarray.jl"
    juliaFns := ["_cat(dims::Int, X::Union{BitArray, Bool}...)"], source := "base/bitarray.jl:1925-1931; base/abstractarray.jl:1835-1903"
    statement := "The native dimension and rank tuple determine the result shape. A mismatch prevents allocation; a successful shape allocates a false-filled BitArray before copying or filling each operand."
    status := .proven, prop := ``catProp, thm := some ``catProven
    rstatus := .proven, rprop := some ``catRprop, rweaken := some ``catRweaken
    rthm := some ``catRproven }]

end JuliaLean.Proofs.base.bitarray.ExtendedCatDims
