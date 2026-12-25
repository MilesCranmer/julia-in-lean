import JuliaLean.Proofs.base.permuteddimsarray.permutation
import JuliaLean.base.permuteddimsarray
import JuliaLean.base.array
import JuliaLean.base.multidimensional
import JuliaLean.Registry.Types
import JuliaLean.Reasonable.Array

/-!
# Properties of `base/permuteddimsarray.jl`

The properties describe valid dimension mappings, shared indexed access, shape and stride order,
copy-loop coverage, and the documented pointer rejection.
-/

namespace JuliaLean.Proofs.base.permuteddimsarray

open JuliaLean JuliaLean.base.permuteddimsarray JuliaLean.Registry

/-! ## Independent index and shape specifications -/

def IsIntegerPermutation {N : Nat} {t : IntTy} (perm : TupleN (JInt t) N) : Prop :=
  perm.values.Nodup ∧
    ∀ x, x ∈ perm.values → 1 ≤ x.val ∧ x.val ≤ Int.ofNat N

def InversePermutation {N : Nat} {t : IntTy}
    (perm inverse : TupleN (JInt t) N) : Prop :=
  ∀ d, d < N → ∃ p,
    perm.values[d]? = some p ∧
    inverse.values[(p.val - 1).toNat]? = some (JInt.wrap t (Int.ofNat d + 1))

def ParentCoordinates {T A : Type} {N : Nat}
    (view : PermutedDimsArray T A N)
    (viewIndices parentIndices : TupleN Index N) : Prop :=
  ∀ k, k < N → ∃ p x,
    view.iperm.values[k]? = some p ∧
    viewIndices.values[(p.val - 1).toNat]? = some x ∧
    parentIndices.values[k]? = some x

def PermutedValues {α : Type} {N : Nat}
    (result source : TupleN α N) (perm : TupleN Index N) : Prop :=
  ∀ d, d < N → ∃ p value,
    perm.values[d]? = some p ∧
    source.values[(p.val - 1).toNat]? = some value ∧
    result.values[d]? = some value

def TupleGetSound {N : Nat} (get : TupleN Index N → Index → Result Index) : Prop :=
  ∀ xs i x, get xs i = .ok x →
    ∃ k, i.val = Int.ofNat k + 1 ∧ xs.values[k]? = some x

def AllSound (all : List Index → (Index → Result Bool) → Result Bool) : Prop :=
  ∀ xs predicate, all xs predicate = .ok true →
    ∀ x, x ∈ xs → predicate x = .ok true

def TupleBuilderSound {α : Type}
    (ntuple : (n : Nat) → (Index → Result α) → Result (TupleN α n)) : Prop :=
  ∀ n f result, ntuple n f = .ok result →
    ∀ d, d < n → ∃ value,
      f (int (Int.ofNat d + 1)) = .ok value ∧ result.values[d]? = some value

def TupleReadSound {α : Type} {N : Nat}
    (get : TupleN α N → Index → Result α) : Prop :=
  ∀ xs i value, get xs i = .ok value →
    xs.values[(i.val - 1).toNat]? = some value

def PermutedConstructorInvariant : Prop :=
  ∀ {T A : Type} {N : Nat} {t u : IntTy}
    (data : A) (perm : TupleN (JInt t) N) (iperm : TupleN (JInt u) N)
    (isperm : TupleN Index N → Result Bool)
    (all : List Index → (Index → Result Bool) → Result Bool)
    (tupleGet : TupleN Index N → Index → Result Index)
    (renderPerm : TupleN (JInt t) N → String)
    (renderIperm : TupleN (JInt u) N → String)
    (result : PermutedDimsArray T A N),
    N ≤ 9223372036854775807 →
    (∀ p, isperm p = .ok true → IsIntegerPermutation p) →
    AllSound all → TupleGetSound tupleGet →
    innerConstructor isperm all tupleGet renderPerm renderIperm data perm iperm = .ok result →
      result.parent = data ∧ result.perm = toIntTuple perm ∧
      result.iperm = toIntTuple iperm ∧ IsIntegerPermutation result.perm ∧
      InversePermutation result.perm result.iperm

def PermutedReadInvariant : Prop :=
  ∀ {T A V : Type} {N : Nat}
    (view : PermutedDimsArray T A N) (indices parentIndices : TupleN Index N)
    (checkbounds : PermutedDimsArray T A N → TupleN Index N → Result Unit)
    (readParent : A → TupleN Index N → Result V)
    (ntuple : (n : Nat) → (Index → Result Index) → Result (TupleN Index n))
    (tupleGet : TupleN Index N → Index → Result Index) (value : V),
    checkbounds view indices = .ok () →
    ParentCoordinates view indices parentIndices →
    genpermTuple ntuple tupleGet tupleGet indices view.iperm = .ok parentIndices →
    readParent view.parent parentIndices = .ok value →
      getindex checkbounds readParent ntuple tupleGet view indices = .ok value
def mutationOutcome {T β : Type} (operation : MutationResult T β)
    (initial : JuliaLean.base.array.MutableMemory T) :
    Except JuliaLean.base.array.Error (Except Error β) × JuliaLean.base.array.MutableMemory T :=
  (operation.run).run initial

def mutableCellAt {T : Type} (state : JuliaLean.base.array.MutableMemory T)
    (handle : Nat) (index : Index) : Option T :=
  ((JuliaLean.base.array.MutableMemory.contents state handle)[(index.val - 1).toNat]?).join

def PermutedSetEffect : Prop :=
  ∀ {T : Type} {N : Nat}
    (view : PermutedDimsArray T Nat N) (indices parentIndices : TupleN Index N)
    (value : T) (linearIndex : TupleN Index N → Index)
    (checkbounds : PermutedDimsArray T Nat N → TupleN Index N → MutationResult T Unit)
    (setParent : Nat → T → TupleN Index N → MutationResult T Unit)
    (ntuple : (n : Nat) → (Index → MutationResult T Index) → MutationResult T (TupleN Index n))
    (tupleGet : TupleN Index N → Index → MutationResult T Index)
    (initial final : JuliaLean.base.array.MutableMemory T),
    mutationOutcome (checkbounds view indices) initial = (.ok (.ok ()), initial) →
    mutationOutcome (genpermTuple ntuple tupleGet tupleGet indices view.iperm) initial =
      (.ok (.ok parentIndices), initial) →
    mutationOutcome (setParent view.parent value parentIndices) initial = (.ok (.ok ()), final) →
    mutableCellAt final view.parent (linearIndex parentIndices) = some value →
    (∀ handle index, handle ≠ view.parent ∨ index ≠ linearIndex parentIndices →
      mutableCellAt final handle index = mutableCellAt initial handle index) →
    mutationOutcome (setindex checkbounds setParent ntuple tupleGet view value indices) initial =
      (.ok (.ok value), final)

def PermutedAssignmentEffect : Prop :=
  (∀ {T : Type} {N : Nat}
    (view : PermutedDimsArray T Nat N) (indices : TupleN Index N)
    (checkbounds : PermutedDimsArray T Nat N → TupleN Index N → MutationResult T Bool)
    (isassignedParent : Nat → TupleN Index N → MutationResult T Bool)
    (ntuple : (n : Nat) → (Index → MutationResult T Index) → MutationResult T (TupleN Index n))
    (tupleGet : TupleN Index N → Index → MutationResult T Index)
    (initial : JuliaLean.base.array.MutableMemory T),
    mutationOutcome (checkbounds view indices) initial = (.ok (.ok false), initial) →
    mutationOutcome (isassigned checkbounds isassignedParent ntuple tupleGet view indices) initial =
      (.ok (.ok false), initial)) ∧
  (∀ {T : Type} {N : Nat}
    (view : PermutedDimsArray T Nat N) (indices parentIndices : TupleN Index N)
    (checkbounds : PermutedDimsArray T Nat N → TupleN Index N → MutationResult T Bool)
    (isassignedParent : Nat → TupleN Index N → MutationResult T Bool)
    (ntuple : (n : Nat) → (Index → MutationResult T Index) → MutationResult T (TupleN Index n))
    (tupleGet : TupleN Index N → Index → MutationResult T Index)
    (initial : JuliaLean.base.array.MutableMemory T) (assigned : Bool),
    mutationOutcome (checkbounds view indices) initial = (.ok (.ok true), initial) →
    mutationOutcome (genpermTuple ntuple tupleGet tupleGet indices view.iperm) initial =
      (.ok (.ok parentIndices), initial) →
    mutationOutcome (isassignedParent view.parent parentIndices) initial =
      (.ok (.ok assigned), initial) →
    mutationOutcome (isassigned checkbounds isassignedParent ntuple tupleGet view indices) initial =
      (.ok (.ok assigned), initial))

def PermutedIndexedStorage : Prop := PermutedSetEffect ∧ PermutedAssignmentEffect


def PermutedCorrect : Prop :=
  PermutedConstructorInvariant ∧ PermutedReadInvariant

/-! ## The prior integer-width expectation -/

def PermutedAnyIntType : Prop :=
  ∀ {T A : Type} {N : Nat} {t : IntTy}
    (data : A) (perm inverse : TupleN (JInt t) N)
    (length : TupleN (JInt t) N → Result Index)
    (invperm : TupleN (JInt t) N → Result (TupleN (JInt t) N))
    (splatPerm : TupleN (JInt t) N → Result (TupleN (JInt t) N))
    (splatIperm : TupleN (JInt t) N → Result (TupleN (JInt t) N))
    (isperm : TupleN Index N → Result Bool)
    (all : List Index → (Index → Result Bool) → Result Bool)
    (tupleGet : TupleN Index N → Index → Result Index)
    (showInput : TupleN (JInt t) N → String)
    (render : TupleN (JInt t) N → String),
    length perm = .ok (int (Int.ofNat N)) →
    invperm perm = .ok inverse → splatPerm perm = .ok perm → splatIperm inverse = .ok inverse →
    IsIntegerPermutation perm → InversePermutation perm inverse →
    isperm (toIntTuple perm) = .ok true →
    all ((List.range N).map fun d => int (Int.ofNat d + 1)) (fun d => do
      let p ← tupleGet (toIntTuple perm) d
      let q ← tupleGet (toIntTuple inverse) p
      pure (q == d)) = .ok true →
    ∃ result : PermutedDimsArray T A N,
      constructPermutedDimsArray length invperm splatPerm splatIperm isperm all tupleGet
        showInput render render data perm = .ok result

/-! ## Shape, strides, access and copy contracts -/

def PermutedShape : Prop :=
  ∀ {T A Ax : Type} {N : Nat}
    (view : PermutedDimsArray T A N)
    (sizeParent : A → Result (TupleN Index N))
    (axesParent : A → Result (TupleN Ax N))
    (ntupleIndex : (n : Nat) → (Index → Result Index) → Result (TupleN Index n))
    (tupleGetIndex : TupleN Index N → Index → Result Index)
    (ntupleAxes : (n : Nat) → (Index → Result Ax) → Result (TupleN Ax n))
    (tupleGetAxes : TupleN Ax N → Index → Result Ax)
    (parentSize resultSize : TupleN Index N) (parentAxes resultAxes : TupleN Ax N),
    N ≤ 9223372036854775807 →
    TupleBuilderSound ntupleIndex → TupleReadSound tupleGetIndex →
    TupleBuilderSound ntupleAxes → TupleReadSound tupleGetAxes →
    sizeParent view.parent = .ok parentSize →
    JuliaLean.base.permuteddimsarray.size sizeParent ntupleIndex tupleGetIndex view = .ok resultSize →
    axesParent view.parent = .ok parentAxes →
    JuliaLean.base.permuteddimsarray.axes axesParent ntupleAxes tupleGetAxes tupleGetIndex view = .ok resultAxes →
    PermutedValues resultSize parentSize view.perm ∧
      PermutedValues resultAxes parentAxes view.perm

def PermutedStrides : Prop :=
  ∀ {T A : Type} {N : Nat}
    (view : PermutedDimsArray T A N) (stridesParent : A → Result (TupleN Index N))
    (ntuple : (n : Nat) → (Index → Result Index) → Result (TupleN Index n))
    (tupleGet : TupleN Index N → Index → Result Index)
    (parentStrides result : TupleN Index N),
    N ≤ 9223372036854775807 →
    TupleBuilderSound ntuple → TupleReadSound tupleGet →
    stridesParent view.parent = .ok parentStrides →
    strides stridesParent ntuple tupleGet view = .ok result →
    PermutedValues result parentStrides view.perm


def PointerOffsetUnsupported : Prop :=
  ∀ {T A X : Type} {N : Nat} (view : PermutedDimsArray T A N) (offset : X),
    pointer (m := Result) (R := Unit) view offset =
      .error (.argumentError "pointer(A, i) is deliberately unsupported for PermutedDimsArray")

def TiledAxisPartition : Prop :=
  ∀ axis : Axis,
    (∀ i, axis.contains i = true →
      ∃ start, start ∈ tileStartsAxis axis ∧ i ∈ tileValues start axis) ∧
    (∀ i start₁ start₂, start₁ ∈ tileStartsAxis axis → start₂ ∈ tileStartsAxis axis →
      i ∈ tileValues start₁ axis → i ∈ tileValues start₂ axis → start₁ = start₂) ∧
    (∀ start i, start ∈ tileStartsAxis axis → i ∈ tileValues start axis → axis.contains i = true)

def PermutedBangReturnsDestination : Prop :=
  ∀ {D S P IP T Ax : Type} {N : Nat}
    (axesDest : D → Result (TupleN Ax N)) (axesSrc : S → Result (TupleN Ax N))
    (checkdims : TupleN Ax N → TupleN Ax N → P → Result Unit)
    (invperm : P → Result IP) (construct : D → IP → Result (PermutedDimsArray T D N))
    (copy : PermutedDimsArray T D N → S → Result (PermutedDimsArray T D N))
    (dest : D) (src : S) (perm : P) (result : D),
    permutedimsBang axesDest axesSrc checkdims invperm construct copy dest src perm = .ok result →
    result = dest

def PermutedCopyContract : Prop := PermutedBangReturnsDestination ∧ TiledAxisPartition ∧ PermutedIndexedStorage

def PermutedVectorRow : Prop :=
  ∀ {A B Ids : Type}
    (length : A → Result Index) (reshape : A → TupleN Index 2 → Result B)
    (size : B → Result (TupleN Index 2))
    (dataidsParent : A → Result Ids) (dataidsRow : B → Result Ids)
    (vector : A) (n : Index) (row : B),
    (∀ data dims reshaped, reshape data dims = .ok reshaped →
      size reshaped = .ok dims ∧ dataidsRow reshaped = dataidsParent data) →
    length vector = .ok n → permutedimsVector length reshape vector = .ok row →
    ∃ dimensions, size row = .ok dimensions ∧ dimensions.values = [int 1, n] ∧
      dataidsRow row = dataidsParent vector

theorem permutedAnyIntType_refuted : ¬ PermutedAnyIntType := by
  intro property
  let p : TupleN (JInt .i32) 1 := ⟨[JInt.lit .i32 1], rfl⟩
  have permutation : IsIntegerPermutation p := by
    constructor
    · decide
    · intro x hx
      have equal : x = JInt.lit .i32 1 := List.mem_singleton.mp hx
      subst x
      decide
  have inverse : InversePermutation p p := by
    intro d hd
    have equal : d = 0 := by omega
    subst d
    exact ⟨JInt.lit .i32 1, rfl, rfl⟩
  have h := property (T := Unit) () p p
    (fun _ => .ok (int 1)) (fun x => .ok x) (fun x => .ok x) (fun x => .ok x)
    (fun _ => .ok true) (fun _ _ => .ok true) (fun _ _ => .ok (int 1))
    (fun _ => "") (fun _ => "") rfl rfl rfl rfl permutation inverse rfl rfl
  obtain ⟨result, h⟩ := h
  change (Except.error (.errorException "perm and iperm must both be NTuple{1,Int}") :
    Result (PermutedDimsArray Unit Unit 1)) = .ok result at h
  cases h

private def highAxis : Axis := ⟨int 9223372036854775807, int 1, 1⟩

theorem tiledAxisPartition_refuted : ¬ TiledAxisPartition := by
  intro property
  have contains : highAxis.contains (int 9223372036854775807) = true := by decide
  obtain ⟨start, hstart, hvalue⟩ := (property highAxis).1 _ contains
  have starts : tileStartsAxis highAxis = [int 9223372036854775807] := by decide
  rw [starts] at hstart
  have equal := List.mem_singleton.mp hstart
  subst start
  have empty : tileValues (int 9223372036854775807) highAxis = [] := by decide
  rw [empty] at hvalue
  exact List.not_mem_nil hvalue

theorem permutedCopyContract_refuted : ¬ PermutedCopyContract := by
  intro property
  exact tiledAxisPartition_refuted property.2.1

section ReasonableTier
open JuliaLean.Reasonable

def PermutedAnyIntTypeReasonable : Prop :=
  ∀ {T A : Type} {N : Nat} {t : IntTy}
    (data : A) (perm inverse : TupleN (JInt t) N)
    (length : TupleN (JInt t) N → Result Index)
    (invperm : TupleN (JInt t) N → Result (TupleN (JInt t) N))
    (splatPerm : TupleN (JInt t) N → Result (TupleN (JInt t) N))
    (splatIperm : TupleN (JInt t) N → Result (TupleN (JInt t) N))
    (isperm : TupleN Index N → Result Bool)
    (all : List Index → (Index → Result Bool) → Result Bool)
    (tupleGet : TupleN Index N → Index → Result Index)
    (showInput : TupleN (JInt t) N → String)
    (render : TupleN (JInt t) N → String),
    ReasonableInt (N : Int) →
    (∀ x ∈ perm.values, ReasonableJInt x) →
    (∀ x ∈ inverse.values, ReasonableJInt x) →
    length perm = .ok (int (Int.ofNat N)) →
    invperm perm = .ok inverse → splatPerm perm = .ok perm → splatIperm inverse = .ok inverse →
    IsIntegerPermutation perm → InversePermutation perm inverse →
    isperm (toIntTuple perm) = .ok true →
    all ((List.range N).map fun d => int (Int.ofNat d + 1)) (fun d => do
      let p ← tupleGet (toIntTuple perm) d
      let q ← tupleGet (toIntTuple inverse) p
      pure (q == d)) = .ok true →
    ∃ result : PermutedDimsArray T A N,
      constructPermutedDimsArray length invperm splatPerm splatIperm isperm all tupleGet
        showInput render render data perm = .ok result

theorem permutedAnyIntTypeReasonable_weaken :
    PermutedAnyIntType → PermutedAnyIntTypeReasonable := by
  intro h T A N t data perm inverse length invperm splatPerm splatIperm isperm all tupleGet
    showInput render _ _ _
  exact h data perm inverse length invperm splatPerm splatIperm isperm all tupleGet
    showInput render

theorem permutedAnyIntTypeReasonable_refuted : ¬ PermutedAnyIntTypeReasonable := by
  intro property
  let p : TupleN (JInt .i32) 1 := ⟨[JInt.lit .i32 1], rfl⟩
  have permutation : IsIntegerPermutation p := by
    constructor
    · decide
    · intro x hx
      have equal : x = JInt.lit .i32 1 := List.mem_singleton.mp hx
      subst x
      decide
  have inverse : InversePermutation p p := by
    intro d hd
    have equal : d = 0 := by omega
    subst d
    exact ⟨JInt.lit .i32 1, rfl, rfl⟩
  have h := property (T := Unit) () p p
    (fun _ => .ok (int 1)) (fun x => .ok x) (fun x => .ok x) (fun x => .ok x)
    (fun _ => .ok true) (fun _ _ => .ok true) (fun _ _ => .ok (int 1))
    (fun _ => "") (fun _ => "") (by decide) (by decide) (by decide)
    rfl rfl rfl rfl permutation inverse rfl rfl
  obtain ⟨result, h⟩ := h
  change (Except.error (.errorException "perm and iperm must both be NTuple{1,Int}") :
    Result (PermutedDimsArray Unit Unit 1)) = .ok result at h
  cases h

private theorem wrap_i64_of_reasonable (z : Int) (hlo : 0 ≤ z) (hhi : z ≤ 2147483656) :
    (JInt.wrap .i64 z).val = z := by
  change wrapInt .i64 z = z
  apply wrapInt_of_inRange .i64
  change -9223372036854775808 ≤ z ∧ z ≤ 9223372036854775807
  omega

private theorem int_val_of_reasonable (z : Int) (hlo : 0 ≤ z) (hhi : z ≤ 2147483656) :
    (int z).val = z :=
  wrap_i64_of_reasonable z hlo hhi

private theorem int7_val : (int 7).val = 7 :=
  int_val_of_reasonable 7 (by omega) (by omega)

private theorem elem_one_add (n : Int) : 1 + (n - 1) * 1 = n := by omega

private theorem elem_one_step (j : Nat) : 1 + (j : Int) * 1 = 1 + (j : Int) := by omega

private theorem elem_one_toNat (x : Int) (h1 : 1 ≤ x) :
    1 + ((x - 1).toNat : Int) * 1 = x := by omega

private theorem toNat_sub_one_lt (len : Nat) (x : Int) (h1 : 1 ≤ x) (h2 : x ≤ (len : Int)) :
    (x - 1).toNat < len := by omega

private theorem nonneg_of_nat (n : Nat) : 0 ≤ (n : Int) := by omega

private theorem le_2147483656_of_reasonable (x : Int) (h : x ≤ 2 ^ 31) :
    x ≤ 2147483656 := by omega

private theorem one_add_nat_bounds (j len : Nat) (hj : j < len) (hlen : (len : Int) ≤ 2 ^ 31) :
    (0 ≤ 1 + (j : Int) ∧ 1 + (j : Int) ≤ 2147483656) ∧
      (1 ≤ 1 + (j : Int) ∧ 1 + (j : Int) ≤ (len : Int)) := by omega

private theorem block_mul8_lt (b len : Nat) (hb : b < (len + 7) / 8) :
    8 * b < len := by omega

private theorem block_start_bounds (b len : Nat) (hb8 : 8 * b < len) (hlen : (len : Int) ≤ 2 ^ 31) :
    0 ≤ 1 + (b : Int) * 8 ∧ 1 + (b : Int) * 8 ≤ 2147483656 := by omega

private theorem block_end_bounds (b len : Nat) (hb8 : 8 * b < len) (hlen : (len : Int) ≤ 2 ^ 31) :
    (0 ≤ 1 + (b : Int) * 8 + 7 ∧ 1 + (b : Int) * 8 + 7 ≤ 2147483656) ∧
      1 + (b : Int) * 8 + 7 = 8 + (b : Int) * 8 := by omega

private theorem block_start_le_end (b len : Nat) (hb8 : 8 * b < len) :
    1 + (b : Int) * 8 ≤ min (8 + (b : Int) * 8) (len : Int) := by omega

private theorem min_of_le_left (a b : Int) (h : a ≤ b) : a = min a b := by omega

private theorem min_of_not_le_right (a b : Int) (h : ¬ a ≤ b) : b = min a b := by omega

private theorem toNat_lt_sub_add_one (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) :
    (b - a).toNat < (c - a + 1).toNat := by omega

private theorem of_lt_toNat_sub_add_one (a c : Int) (off : Nat) (hac : a ≤ c)
    (h : off < (c - a + 1).toNat) : (off : Int) ≤ c - a := by omega

private theorem tile_elem_bounds (b len off : Nat) (hlen : (len : Int) ≤ 2 ^ 31)
    (hoff : (off : Int) ≤ min (8 + (b : Int) * 8) (len : Int) - (1 + (b : Int) * 8)) :
    (0 ≤ 1 + (b : Int) * 8 + (off : Int) ∧ 1 + (b : Int) * 8 + (off : Int) ≤ 2147483656) ∧
      (1 + (b : Int) * 8 ≤ 1 + (b : Int) * 8 + (off : Int) ∧
        1 + (b : Int) * 8 + (off : Int) ≤ min (8 + (b : Int) * 8) (len : Int)) := by omega

private theorem add_toNat_sub (a x : Int) (h : a ≤ x) :
    a + ((x - a).toNat : Int) = x := by omega

private theorem div8_lt_blocks (len : Nat) (x : Int) (h1 : 1 ≤ x) (h2 : x ≤ (len : Int)) :
    (x - 1).toNat / 8 < (len + 7) / 8 := by omega

private theorem div8_tile_bounds (len : Nat) (x : Int) (h1 : 1 ≤ x) (h2 : x ≤ (len : Int)) :
    1 + (((x - 1).toNat / 8 : Nat) : Int) * 8 ≤ x ∧
      x ≤ min (8 + (((x - 1).toNat / 8 : Nat) : Int) * 8) (len : Int) := by omega

private theorem tile_block_unique (b1 b2 : Nat) (x m : Int)
    (h1 : 1 + (b1 : Int) * 8 ≤ x ∧ x ≤ min (8 + (b1 : Int) * 8) m)
    (h2 : 1 + (b2 : Int) * 8 ≤ x ∧ x ≤ min (8 + (b2 : Int) * 8) m) :
    b1 = b2 := by omega

private theorem tile_in_axis (b : Nat) (x m : Int)
    (h : 1 + (b : Int) * 8 ≤ x ∧ x ≤ min (8 + (b : Int) * 8) m) :
    1 ≤ x ∧ x ≤ m := by omega

def TiledAxisPartitionReasonable : Prop :=
  ∀ axis : Axis,
    axis.step.val = 1 →
    ReasonableAxis axis.start.val (axis.len : Int) →
    (∀ i, axis.contains i = true →
      ∃ start, start ∈ tileStartsAxis axis ∧ i ∈ tileValues start axis) ∧
    (∀ i start₁ start₂, start₁ ∈ tileStartsAxis axis → start₂ ∈ tileStartsAxis axis →
      i ∈ tileValues start₁ axis → i ∈ tileValues start₂ axis → start₁ = start₂) ∧
    (∀ start i, start ∈ tileStartsAxis axis → i ∈ tileValues start axis → axis.contains i = true)

theorem tiledAxisPartitionReasonable_weaken :
    TiledAxisPartition → TiledAxisPartitionReasonable := by
  intro h axis _ _
  exact h axis

theorem tiledAxisPartitionReasonable_proven : TiledAxisPartitionReasonable := by
  intro axis hstep hax
  have hstart : axis.start.val = 1 := hax.1
  have hlen : (axis.len : Int) ≤ 2 ^ 31 := hax.2.2
  have hlast : (JuliaLean.base.multidimensional.Rng.last axis).val = (axis.len : Int) := by
    unfold JuliaLean.base.multidimensional.Rng.last JuliaLean.base.multidimensional.Rng.elem
    rw [hstart, hstep, elem_one_add]
    exact wrap_i64_of_reasonable _ (nonneg_of_nat axis.len) (le_2147483656_of_reasonable _ hlen)
  have hcontains : ∀ i : Index, axis.contains i = true ↔ 1 ≤ i.val ∧ i.val ≤ (axis.len : Int) := by
    intro i
    unfold JuliaLean.base.multidimensional.Rng.contains JuliaLean.base.multidimensional.Rng.elems
    rw [List.contains_iff_mem, List.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      have hb := one_add_nat_bounds j axis.len hj hlen
      have he : axis.elem (j : Int) = 1 + (j : Int) := by
        unfold JuliaLean.base.multidimensional.Rng.elem; rw [hstart, hstep, elem_one_step]
      rw [he, wrap_i64_of_reasonable _ hb.1.1 hb.1.2]
      exact hb.2
    · intro ⟨h1, h2⟩
      refine ⟨(i.val - 1).toNat, List.mem_range.mpr (toNat_sub_one_lt axis.len i.val h1 h2), ?_⟩
      apply Subtype.ext
      have he : axis.elem ((i.val - 1).toNat : Int) = i.val := by
        unfold JuliaLean.base.multidimensional.Rng.elem; rw [hstart, hstep, elem_one_toNat i.val h1]
      rw [he]
      exact wrapInt_of_inRange .i64 i.val i.property
  have hstarts : ∀ s : Index,
      s ∈ tileStartsAxis axis ↔ ∃ b : Nat, b < (axis.len + 7) / 8 ∧ s = int (1 + Int.ofNat b * 8) := by
    intro s
    simp only [tileStartsAxis, tileStarts, hstart, List.mem_map, List.mem_range]
    exact ⟨fun ⟨b, hb, hs⟩ => ⟨b, hb, hs.symm⟩, fun ⟨b, hb, hs⟩ => ⟨b, hb, hs.symm⟩⟩
  have htile : ∀ (b : Nat), b < (axis.len + 7) / 8 → ∀ (i : Index),
      i ∈ tileValues (int (1 + Int.ofNat b * 8)) axis ↔
        1 + (b : Int) * 8 ≤ i.val ∧ i.val ≤ min (8 + (b : Int) * 8) (axis.len : Int) := by
    intro b hb i
    have hb8 : 8 * b < axis.len := block_mul8_lt b axis.len hb
    have hbof : Int.ofNat b = (b : Int) := rfl
    have hs_b := block_start_bounds b axis.len hb8 hlen
    have hsval : (int (1 + Int.ofNat b * 8)).val = 1 + (b : Int) * 8 := by
      rw [hbof]
      exact int_val_of_reasonable _ hs_b.1 hs_b.2
    have hs7_b := block_end_bounds b axis.len hb8 hlen
    have hs7val : (int (1 + Int.ofNat b * 8) + int 7).val = 8 + (b : Int) * 8 := by
      change (JInt.wrap .i64 ((int (1 + Int.ofNat b * 8)).val + (int 7).val)).val = _
      rw [hsval, int7_val, wrap_i64_of_reasonable _ hs7_b.1.1 hs7_b.1.2]
      exact hs7_b.2
    have hendval : (tileEnd (int (1 + Int.ofNat b * 8)) axis).val =
        min (8 + (b : Int) * 8) (axis.len : Int) := by
      unfold tileEnd minIndex
      split
      · rename_i hcmp
        rw [hs7val, hlast] at hcmp
        rw [hs7val]
        exact min_of_le_left _ _ hcmp
      · rename_i hcmp
        rw [hs7val, hlast] at hcmp
        rw [hlast]
        exact min_of_not_le_right _ _ hcmp
    unfold tileValues indexRange
    have hle_int : 1 + (b : Int) * 8 ≤ min (8 + (b : Int) * 8) (axis.len : Int) :=
      block_start_le_end b axis.len hb8
    have hle : (int (1 + Int.ofNat b * 8)).val ≤ (tileEnd (int (1 + Int.ofNat b * 8)) axis).val := by
      rw [hsval, hendval]; exact hle_int
    simp only [hle, ite_true, List.mem_map]
    constructor
    · rintro ⟨off, hoff, rfl⟩
      rw [List.mem_range] at hoff
      rw [hsval, hendval] at hoff
      have hoff_le : (off : Int) ≤ min (8 + (b : Int) * 8) (axis.len : Int) - (1 + (b : Int) * 8) :=
        of_lt_toNat_sub_add_one _ _ off hle_int hoff
      have htb := tile_elem_bounds b axis.len off hlen hoff_le
      rw [hsval]
      have hoff_eq : Int.ofNat off = (off : Int) := rfl
      rw [hoff_eq, int_val_of_reasonable _ htb.1.1 htb.1.2]
      exact htb.2
    · intro ⟨hlo, hhi⟩
      have hmem : (i.val - (1 + (b : Int) * 8)).toNat <
          ((tileEnd (int (1 + Int.ofNat b * 8)) axis).val - (int (1 + Int.ofNat b * 8)).val + 1).toNat := by
        rw [hsval, hendval]
        exact toNat_lt_sub_add_one _ _ _ hlo hhi
      refine ⟨(i.val - (1 + (b : Int) * 8)).toNat, List.mem_range.mpr hmem, ?_⟩
      apply Subtype.ext
      rw [hsval]
      have hoff_eq : Int.ofNat (i.val - (1 + (b : Int) * 8)).toNat =
          ((i.val - (1 + (b : Int) * 8)).toNat : Int) := rfl
      rw [hoff_eq, add_toNat_sub _ _ hlo]
      exact wrapInt_of_inRange .i64 i.val i.property
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨h1, h2⟩ := (hcontains i).mp hi
    let b : Nat := (i.val - 1).toNat / 8
    have hb : b < (axis.len + 7) / 8 := div8_lt_blocks axis.len i.val h1 h2
    refine ⟨int (1 + Int.ofNat b * 8), (hstarts _).mpr ⟨b, hb, rfl⟩,
      (htile b hb i).mpr (div8_tile_bounds axis.len i.val h1 h2)⟩
  · intro i start₁ start₂ hs1 hs2 hi1 hi2
    obtain ⟨b1, hb1, rfl⟩ := (hstarts start₁).mp hs1
    obtain ⟨b2, hb2, rfl⟩ := (hstarts start₂).mp hs2
    have h1 := (htile b1 hb1 i).mp hi1
    have h2 := (htile b2 hb2 i).mp hi2
    have heq : b1 = b2 := tile_block_unique b1 b2 i.val (axis.len : Int) h1 h2
    subst heq
    rfl
  · intro start i hs hi
    obtain ⟨b, hb, rfl⟩ := (hstarts start).mp hs
    have h := (htile b hb i).mp hi
    exact (hcontains i).mpr (tile_in_axis b i.val (axis.len : Int) h)

theorem permutedBangReturnsDestination_proven : PermutedBangReturnsDestination := by
  intro D S P IP T Ax N axesDest axesSrc checkdims invperm construct copy dest src perm result h
  unfold permutedimsBang at h
  cases h1 : axesDest dest <;> simp only [h1, Bind.bind, Except.bind] at h
  · cases h
  · cases h2 : axesSrc src <;> simp only [h2] at h
    · cases h
    · rename_i da sa
      cases h3 : checkdims da sa perm <;> simp only [h3] at h
      · cases h
      · cases h4 : invperm perm <;> simp only [h4] at h
        · cases h
        · rename_i ip
          cases h5 : construct dest ip <;> simp only [h5] at h
          · cases h
          · rename_i tgt
            cases h6 : copy tgt src <;>
              simp only [h6, Pure.pure, Except.pure] at h
            · cases h
            · exact (Except.ok.inj h).symm

def PermutedCopyContractReasonable : Prop :=
  PermutedBangReturnsDestination ∧ TiledAxisPartitionReasonable ∧ PermutedIndexedStorage

theorem permutedCopyContractReasonable_weaken :
    PermutedCopyContract → PermutedCopyContractReasonable := by
  intro h
  exact ⟨h.1, tiledAxisPartitionReasonable_weaken h.2.1, h.2.2⟩

end ReasonableTier

theorem pointerOffsetUnsupported_proven : PointerOffsetUnsupported := by
  intro T A X N view offset
  rfl

theorem permutedReadInvariant_proven : PermutedReadInvariant := by
  intro T A V N view indices parentIndices bounds read ntuple get value hb _ hp hv
  simp [getindex, hb, hp, hv, Bind.bind, Except.bind]

theorem permutedVectorRow_proven : PermutedVectorRow := by
  intro A B Ids length reshape size dataidsParent dataidsRow vector n row law hl hr
  have reshaped : reshape vector ⟨[int 1, n], by simp⟩ = .ok row := by
    simpa [permutedimsVector, hl, Bind.bind, Except.bind] using hr
  obtain ⟨hs, hi⟩ := law vector _ row reshaped
  exact ⟨_, hs, rfl, hi⟩

private theorem mutationOutcome_bind {T β γ : Type}
    (action : MutationResult T β) (next : β → MutationResult T γ)
    (initial final : JuliaLean.base.array.MutableMemory T) (value : β)
    (h : mutationOutcome action initial = (.ok (.ok value), final)) :
    mutationOutcome (action >>= next) initial = mutationOutcome (next value) final := by
  simp only [mutationOutcome, ExceptT.run, ExceptT.bind, ExceptT.mk,
    StateT.bind, Bind.bind] at *
  rw [h]
  rfl

theorem permutedSetEffect_proven : PermutedSetEffect := by
  intro T N view indices parentIndices value linear bounds set ntuple get initial final hb hp hs _ _
  unfold setindex
  rw [mutationOutcome_bind _ _ _ _ _ hb, mutationOutcome_bind _ _ _ _ _ hp,
    mutationOutcome_bind _ _ _ _ _ hs]
  rfl

theorem permutedAssignmentEffect_proven : PermutedAssignmentEffect := by
  constructor
  · intro T N view indices bounds assigned ntuple get initial hb
    unfold isassigned
    rw [mutationOutcome_bind _ _ _ _ _ hb]
    rfl
  · intro T N view indices parentIndices bounds assigned ntuple get initial value hb hp ha
    unfold isassigned
    rw [mutationOutcome_bind _ _ _ _ _ hb]
    change mutationOutcome (do
      let parentIndices ← genpermTuple ntuple get get indices view.iperm
      let x ← assigned view.parent parentIndices
      pure x) initial = _
    rw [mutationOutcome_bind _ _ _ _ _ hp]
    exact ha

theorem permutedIndexedStorage_proven : PermutedIndexedStorage :=
  ⟨permutedSetEffect_proven, permutedAssignmentEffect_proven⟩

private theorem dimensionIndexValue {N d : Nat}
    (bound : N ≤ 9223372036854775807) (hd : d < N) :
    (int (Int.ofNat d + 1)).val = Int.ofNat d + 1 := by
  change wrapInt .i64 (Int.ofNat d + 1) = Int.ofNat d + 1
  apply wrapInt_of_inRange .i64
  change -9223372036854775808 ≤ (d : Int) + 1 ∧
    (d : Int) + 1 ≤ 9223372036854775807
  omega

theorem genpermTuple_sound {α : Type} {N : Nat}
    (ntuple : (n : Nat) → (Index → Result α) → Result (TupleN α n))
    (getInput : TupleN α N → Index → Result α)
    (getPerm : TupleN Index N → Index → Result Index)
    (input result : TupleN α N) (perm : TupleN Index N)
    (bound : N ≤ 9223372036854775807) (builder : TupleBuilderSound ntuple)
    (inputLaw : TupleReadSound getInput) (permLaw : TupleReadSound getPerm)
    (h : genpermTuple ntuple getInput getPerm input perm = .ok result) :
    PermutedValues result input perm := by
  intro d hd
  obtain ⟨value, hvalue, hresult⟩ := builder N _ result h d hd
  change (do
    let p ← getPerm perm (int (Int.ofNat d + 1))
    getInput input p) = .ok value at hvalue
  cases hg : getPerm perm (int (Int.ofNat d + 1)) with
  | error error =>
    rw [hg] at hvalue
    cases hvalue
  | ok p =>
    have hv : getInput input p = .ok value := by
      rw [hg] at hvalue
      exact hvalue
    have hp := permLaw perm _ p hg
    have offset : ((int (Int.ofNat d + 1)).val - 1).toNat = d := by
      rw [dimensionIndexValue bound hd]
      simp
    rw [offset] at hp
    exact ⟨p, value, hp, inputLaw input p value hv, hresult⟩

theorem permutedShape_proven : PermutedShape := by
  intro T A Ax N view sizeParent axesParent ntupleIndex getIndex ntupleAxes getAxes
    parentSize resultSize parentAxes resultAxes bound builderIndex readIndex builderAxes readAxes
    hs hr ha har
  constructor
  · apply genpermTuple_sound ntupleIndex getIndex getIndex parentSize resultSize view.perm
      bound builderIndex readIndex readIndex
    simpa [JuliaLean.base.permuteddimsarray.size, hs, Bind.bind, Except.bind] using hr
  · apply genpermTuple_sound ntupleAxes getAxes getIndex parentAxes resultAxes view.perm
      bound builderAxes readAxes readIndex
    simpa [JuliaLean.base.permuteddimsarray.axes, ha, Bind.bind, Except.bind] using har

theorem permutedStrides_proven : PermutedStrides := by
  intro T A N view stridesParent ntuple get parentStrides result bound builder read hs hr
  apply genpermTuple_sound ntuple get get parentStrides result view.perm bound builder read read
  simpa [strides, genpermTuple, hs, Bind.bind, Except.bind] using hr

theorem permutedConstructorInvariant_proven : PermutedConstructorInvariant := by
  intro T A N t u data perm iperm isperm all get renderPerm renderIperm result
    bound permLaw allLaw getLaw h
  let predicate := fun d => do
    let p ← get (toIntTuple perm) d
    let inverse ← get (toIntTuple iperm) p
    pure (inverse == d)
  let dimensions := (List.range N).map fun d => int (Int.ofNat d + 1)
  have checked : isperm (toIntTuple perm) = .ok true ∧
      all dimensions predicate = .ok true ∧
      result = ⟨data, toIntTuple perm, toIntTuple iperm⟩ := by
    unfold innerConstructor at h
    split at h
    next =>
      dsimp only at h
      cases hp : isperm (toIntTuple perm) with
      | error e => simp [hp, Bind.bind, Except.bind] at h
      | ok valid =>
        cases valid with
        | false => simp [hp, Bind.bind, Except.bind] at h
        | true =>
          rw [hp] at h
          change (do
            let inverses ← all dimensions predicate
            if !inverses then
              throw (Error.argumentError (renderPerm perm ++ " and " ++ renderIperm iperm ++ " must be inverses"))
            pure (⟨data, toIntTuple perm, toIntTuple iperm⟩ : PermutedDimsArray T A N)) =
              .ok result at h
          cases ha : all dimensions predicate with
          | error e => rw [ha] at h; cases h
          | ok inverse =>
            cases inverse with
            | false => rw [ha] at h; cases h
            | true =>
              refine ⟨rfl, rfl, ?_⟩
              rw [ha] at h
              exact (Except.ok.inj h).symm
    next => cases h
  obtain ⟨hp, ha, rfl⟩ := checked
  refine ⟨rfl, rfl, rfl, permLaw _ hp, ?_⟩
  intro d hd
  have membership : int (Int.ofNat d + 1) ∈ dimensions := by
    exact List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩
  have test := allLaw dimensions predicate ha _ membership
  change (do
    let p ← get (toIntTuple perm) (int (Int.ofNat d + 1))
    let inverse ← get (toIntTuple iperm) p
    pure (inverse == int (Int.ofNat d + 1))) = .ok true at test
  cases hg : get (toIntTuple perm) (int (Int.ofNat d + 1)) with
  | error e => rw [hg] at test; cases test
  | ok p =>
    rw [hg] at test
    change (do
      let inverse ← get (toIntTuple iperm) p
      pure (inverse == int (Int.ofNat d + 1))) = .ok true at test
    cases hi : get (toIntTuple iperm) p with
    | error e => rw [hi] at test; cases test
    | ok inverse =>
      rw [hi] at test
      change Except.ok (inverse.val == (int (Int.ofNat d + 1)).val) = .ok true at test
      have equal : inverse = int (Int.ofNat d + 1) := by
        apply Subtype.ext
        exact of_decide_eq_true (Except.ok.inj test)
      obtain ⟨k, hk, hvalue⟩ := getLaw _ _ _ hg
      have kd : k = d := by
        rw [dimensionIndexValue bound hd] at hk
        change (d : Int) + 1 = (k : Int) + 1 at hk
        omega
      subst k
      obtain ⟨j, hj, hinverse⟩ := getLaw _ _ _ hi
      have jvalue : (p.val - 1).toNat = j := by rw [hj]; simp
      refine ⟨p, hvalue, ?_⟩
      rw [jvalue, hinverse, equal]
      rfl

theorem permutedCorrect_proven : PermutedCorrect :=
  ⟨permutedConstructorInvariant_proven, permutedReadInvariant_proven⟩

namespace Coverage

open JuliaLean.base.permuteddimsarray

def ParentIdentity : Prop :=
  ∀ {T A : Type} {N : Nat} (data : A) (perm inverse : TupleN Index N),
    parent (PermutedDimsArray.mk (T := T) data perm inverse) = data

theorem parentIdentity_proven : ParentIdentity := by
  intro T A N data perm inverse
  rfl

def ParentInterfaceErrors : Prop :=
  ∀ {T A Ty D B Ids R : Type} {N : Nat}
    (view : PermutedDimsArray T A N) (ty : Ty) (dims : D) (parentType : Type) (error : Error)
    (offset : A → Result Bool) (allocate : A → Ty → D → Result B)
    (ids : A → Result Ids) (convert : Type → A → Result R) (elementSize : Type → Result R),
    (offset view.parent = .error error → hasOffsetAxes offset view = .error error) ∧
    (allocate view.parent ty dims = .error error → similar allocate view ty dims = .error error) ∧
    (ids view.parent = .error error → dataids ids view = .error error) ∧
    (convert (Ptr T) view.parent = .error error → cconvert convert view = .error error) ∧
    (elementSize parentType = .error error → elsize elementSize parentType view = .error error)

theorem parentInterfaceErrors_proven : ParentInterfaceErrors := by
  intro T A Ty D B Ids R N view ty dims parentType error offset allocate ids convert elementSize
  exact ⟨id, id, id, id, id⟩

def ParentReductionErrors : Prop :=
  (∀ {T A F Op Init D R : Type} {N : Nat} [CommutativeOp Op]
    (reduce : F → Op → Init → A → D → Result R)
    (f : F) (op : Op) (init : Init) (view : PermutedDimsArray T A N) (dims : D) (error : Error),
    reduce f op init view.parent dims = .error error →
      mapreduceDimCommutative reduce f op init view dims = .error error) ∧
  (∀ {T A Op Init D R : Type} {N : Nat} [ProductOp Op] [RealOrComplex T]
    (reduce : (T → T) → Op → Init → A → D → Result R)
    (op : Op) (init : Init) (view : PermutedDimsArray T A N) (dims : D) (error : Error),
    reduce id op init view.parent dims = .error error →
      mapreduceDimProduct reduce id rfl op init view dims = .error error)

theorem parentReductionErrors_proven : ParentReductionErrors := by
  constructor <;> intros <;> assumption

def DisplayKeepsOriginalIO : Prop :=
  ∀ {T A IO : Type} {N : Nat}
    (print : IO → String → Result IO) (showParent : IO → A → Bool → Result IO)
    (renderPerm : TupleN Index N → String)
    (showEltype : IO → PermutedDimsArray T A N → Result IO)
    (io discarded : IO) (view : PermutedDimsArray T A N) (toplevel : Bool) (error : Error),
    print io "PermutedDimsArray(" = .ok discarded →
    showParent io view.parent false = .error error →
      showarg print showParent renderPerm showEltype io view toplevel = .error error

theorem displayKeepsOriginalIO_proven : DisplayKeepsOriginalIO := by
  intro T A IO N print showParent renderPerm showEltype io discarded view top error hp hs
  simp [showarg, showargBody, hp, hs, Bind.bind, Except.bind]

end Coverage

/-! Method -> property table:
PermutedDimsArray{T,N,perm,iperm,AA}@12 -> reinterpretarrays-permuted-index
PermutedDimsArray(data::AbstractArray,perm)@42 -> reinterpretarrays-permuted-index, reinterpretarrays-permuted-int-type
parent(::PermutedDimsArray)@48 -> permuteddims-parent-identity
size(::PermutedDimsArray)@49 -> permuteddims-shape-axes
axes(::PermutedDimsArray)@50 -> permuteddims-shape-axes
has_offset_axes(::PermutedDimsArray)@51 -> permuteddims-parent-interface-errors
similar(::PermutedDimsArray,T,dims)@52 -> permuteddims-parent-interface-errors
dataids(::PermutedDimsArray)@53 -> permuteddims-parent-interface-errors
unaliascopy(::PermutedDimsArray)@54 -> missing concrete inner-constructor composition
cconvert(::Ptr,::PermutedDimsArray)@55 -> permuteddims-parent-interface-errors
pointer(::PermutedDimsArray,Integer)@62 -> permuteddims-pointer-offset
strides(::PermutedDimsArray)@64 -> permuteddims-strides
elsize(::Type{<:PermutedDimsArray})@68 -> permuteddims-parent-interface-errors
getindex(::PermutedDimsArray,I...)@70 -> reinterpretarrays-permuted-index, permuteddims-indexed-storage
setindex!(::PermutedDimsArray,val,I...)@75 -> permuteddims-indexed-storage
isassigned(::PermutedDimsArray,I...)@81 -> permuteddims-indexed-storage
genperm(::NTuple,::Dims)@87 -> reinterpretarrays-permuted-index
genperm(I,::AbstractVector{Int})@88 -> reinterpretarrays-permuted-index
permutedims(::AbstractArray,perm)@198 -> permuteddims-copy-contract
permutedims(::AbstractMatrix)@203 -> permuteddims-shape-axes, permuteddims-copy-contract
permutedims(::AbstractVector)@273 -> permuteddims-vector-row
permutedims!(dest,src,perm)@286 -> permuteddims-copy-contract
copyto!(::PermutedDimsArray,::AbstractArray)@293 -> permuteddims-copy-contract
_copy!(::PermutedDimsArray,src)@300 -> permuteddims-copy-contract
_permutedims!(...,::CartesianIndices{0},...)@319 -> permuteddims-copy-contract, permuteddims-tile-ranges
_permutedims!(...,R1,...)@333 -> permuteddims-copy-contract, permuteddims-tile-ranges
_mapreduce_dim(::CommutativeOps)@351 -> permuteddims-parent-reduction-errors
_mapreduce_dim(identity,product)@354 -> permuteddims-parent-reduction-errors
mapreducedim!(::CommutativeOps)@358 -> missing mixed-element-type and inner-constructor composition
mapreducedim!(identity,product)@363 -> missing mixed-element-type and inner-constructor composition
showarg(::PermutedDimsArray)@369 -> permuteddims-display-original-io
-/

theorem permutedCopyContractReasonable_proven : PermutedCopyContractReasonable :=
  ⟨permutedBangReturnsDestination_proven, tiledAxisPartitionReasonable_proven,
    permutedIndexedStorage_proven⟩

def entry (id : String) (juliaFns : List String) (statement source : String)
    (prop : Lean.Name) (status : Status) (thm : Lean.Name) (issue : String := "")
    (rprop rweaken rthm : Option Lean.Name := none) (rstatus : Status := .todo) : Entry :=
  { id := id, juliaFile := "base/permuteddimsarray.jl", juliaFns := juliaFns,
    statement := statement, source := source, status := status, prop := prop, thm := some thm,
    issue := issue, rprop := rprop, rweaken := rweaken, rstatus := rstatus, rthm := rthm }

def entries : List Entry := [
  entry "permuteddims-parent-identity" ["parent(::PermutedDimsArray)"]
    "The parent of a permuted view is the original array object."
    "base/permuteddimsarray.jl:20-25,48" ``Coverage.ParentIdentity .proven ``Coverage.parentIdentity_proven,
  entry "permuteddims-parent-interface-errors"
    ["has_offset_axes", "similar", "dataids", "cconvert", "elsize"]
    "Parent-interface exceptions propagate unchanged through offset-axis queries, allocation, alias identity, pointer conversion and element-size queries."
    "base/permuteddimsarray.jl:51-55,68" ``Coverage.ParentInterfaceErrors .proven ``Coverage.parentInterfaceErrors_proven,
  entry "permuteddims-parent-reduction-errors" ["_mapreduce_dim"]
    "Commutative and real or complex product reductions preserve the parent's exception."
    "base/permuteddimsarray.jl:351-356" ``Coverage.ParentReductionErrors .proven ``Coverage.parentReductionErrors_proven,
  entry "permuteddims-display-original-io" ["showarg"]
    "Printing a permuted view keeps the original output object even when a renderer returns a different value, and preserves the parent's rendering exception."
    "base/permuteddimsarray.jl:369-375" ``Coverage.DisplayKeepsOriginalIO .proven ``Coverage.displayKeepsOriginalIO_proven,
  entry "reinterpretarrays-permuted-index"
    ["PermutedDimsArray{T,N,perm,iperm,AA}@12", "PermutedDimsArray(data::AbstractArray,perm)@42",
      "getindex(::PermutedDimsArray,I...)@70", "genperm(::NTuple,::Dims)@87", "genperm(I,::AbstractVector{Int})@88"]
    "For a permutation with Int entries, construction enforces both inverse mappings and in-bounds B[I...] reads A[J...] with J[perm[d]] = I[d]."
    "base/permuteddimsarray.jl:12-46,70-88; PermutedDimsArray docstring:20-40"
    ``PermutedCorrect .proven ``permutedCorrect_proven,
  entry "reinterpretarrays-permuted-int-type"
    ["PermutedDimsArray(data::AbstractArray,perm)@42"]
    "PermutedDimsArray accepts every permutation of 1:ndims(A), whatever integer type its entries have."
    "base/permuteddimsarray.jl:20-27,42-46; permutedims contract:94-95"
    ``PermutedAnyIntType .refuted ``permutedAnyIntType_refuted
    "none found (queries: perm and iperm must both be NTuple, PermutedDimsArray Int32, PermutedDimsArray perm type, PermutedDimsArray non-Int, PermutedDimsArray integer permutation)"
    (some ``PermutedAnyIntTypeReasonable) (some ``permutedAnyIntTypeReasonable_weaken)
    (some ``permutedAnyIntTypeReasonable_refuted) .refuted,
  entry "permuteddims-shape-axes"
    ["size(::PermutedDimsArray)@49", "axes(::PermutedDimsArray)@50", "permutedims(::AbstractMatrix)@203"]
    "Each result dimension and axis is the parent dimension or axis selected by the corresponding permutation entry; the matrix convenience method swaps dimensions 1 and 2."
    "base/permuteddimsarray.jl:49-50,181-182,203"
    ``PermutedShape .proven ``permutedShape_proven,
  entry "permuteddims-indexed-storage"
    ["setindex!(::PermutedDimsArray,val,I...)@75", "isassigned(::PermutedDimsArray,I...)@81"]
    "A checked write changes the parent cell at the inverse-permuted index and returns the assigned value; isassigned queries that same parent cell and returns false outside the view bounds."
    "base/permuteddimsarray.jl:23-25,75-85; shared-storage docstring:20-25"
    ``PermutedIndexedStorage .proven ``permutedIndexedStorage_proven,
  entry "permuteddims-pointer-offset"
    ["pointer(::PermutedDimsArray,Integer)@62"]
    "pointer(A, i) always throws ArgumentError because a linear offset is ambiguous for a permuted view."
    "base/permuteddimsarray.jl:57-62" ``PointerOffsetUnsupported .proven ``pointerOffsetUnsupported_proven,
  entry "permuteddims-strides"
    ["strides(::PermutedDimsArray)@64"]
    "Each view stride is the parent stride selected by the corresponding permutation entry."
    "base/permuteddimsarray.jl:64-67" ``PermutedStrides .proven ``permutedStrides_proven,
  entry "permuteddims-copy-contract"
    ["permutedims(::AbstractArray,perm)@198", "permutedims(::AbstractMatrix)@203", "permutedims!(dest,src,perm)@286",
      "copyto!(::PermutedDimsArray,::AbstractArray)@293", "_copy!(::PermutedDimsArray,src)@300",
      "_permutedims!(...,::CartesianIndices{0},...)@319", "_permutedims!(...,R1,...)@333"]
    "For a valid, shape-compatible permutation, copying preserves source element values at their permuted coordinates, overwrites the destination, and returns the supplied destination; tiled loops cover each axis exactly once."
    "permutedims docstring base/permuteddimsarray.jl:90-106,181-182; permutedims! docstring:275-284; bodies:198-201,286-347"
    ``PermutedCopyContract .refuted ``permutedCopyContract_refuted
    "none found (queries: permuteddims overflow; permutedims offset axes; permutedims tile; permutedims typemax)"
    (some ``PermutedCopyContractReasonable) (some ``permutedCopyContractReasonable_weaken)
    (some ``permutedCopyContractReasonable_proven) .proven,
  entry "permuteddims-vector-row"
    ["permutedims(::AbstractVector)@273"]
    "permutedims(v) has shape 1 × length(v) and shares the vector's data."
    "permutedims vector docstring base/permuteddimsarray.jl:205-224,247-254,273"
    ``PermutedVectorRow .proven ``permutedVectorRow_proven,
  entry "permuteddims-tile-ranges"
    ["_permutedims!(...,::CartesianIndices{0},...)@319", "_permutedims!(...,R1,...)@333"]
    "Every coordinate visited by an eight-wide tile belongs to its source axis, and the tiles partition each axis without gaps or overlaps."
    "computed tile bounds and @inbounds assignments, base/permuteddimsarray.jl:319-347"
    ``TiledAxisPartition .refuted ``tiledAxisPartition_refuted
    "none found (queries: permuteddims overflow; permutedims offset axes; permutedims tile; permutedims typemax)"
    (some ``TiledAxisPartitionReasonable) (some ``tiledAxisPartitionReasonable_weaken)
    (some ``tiledAxisPartitionReasonable_proven) .proven
]

end JuliaLean.Proofs.base.permuteddimsarray
