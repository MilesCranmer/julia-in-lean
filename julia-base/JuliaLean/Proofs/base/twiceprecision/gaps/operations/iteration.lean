import JuliaLean.Proofs.base.twiceprecision.gaps.dispatch.public
import JuliaLean.Proofs.base.twiceprecision.gaps.ieee
import JuliaLean.Proofs.base.twiceprecision.gaps.linrange

namespace JuliaLean.Proofs.base.twiceprecision.gaps.Operations.Iteration

open JuliaLean JuliaLean.base.range JuliaLean.base.twiceprecision
open JuliaLean.base.float (FTy FV)
open JuliaLean.Promotion (Fl)

set_option exponentiation.threshold 2048
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

abbrev I64 := JInt .i64

/-- Int64-state dispatch of the supplied iterator body. Every increment and
comparison uses the supplied wrapping Int64 arithmetic.
Julia source: base/range.jl:928-933 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function iterate(r::Union{StepRangeLen,LinRange}, i::Integer=zero(length(r)))
    @inline
    i += oneunit(i)
    length(r) < i && return nothing
    unsafe_getindex(r, i), i
end
```
-/
def iterateWith {R V : Type} (length : R → I64) (index : R → I64 → JlX V)
    (r : R) (state : I64) : JlX (Option (V × I64)) :=
  letI : JOneunit I64 := ⟨Spec.i64 1⟩
  letI : HAdd I64 I64 I64 := ⟨JuliaLean.base.int.add⟩
  letI : JLength R I64 := ⟨fun x => .ok (length x)⟩
  letI : JLt I64 I64 := ⟨JuliaLean.base.int.ltSame⟩
  letI : JUnsafeGetindex R I64 V := ⟨index⟩
  JuliaLean.base.range.Models1Group8.iterateStepRangeLenLinRange r state

/-- Float64/TwicePrecision dispatch of the quoted iterator method. -/
def iterate64 (r : SRLF64) (state : I64) : JlX (Option (F64 × I64)) :=
  iterateWith length_StepRangeLen unsafeGetindexF64 r state

/-- Float16/Float32 dispatch of the quoted iterator method. -/
def iterateSmall (T : FTy) (r : IEEE.SmallRange T) (state : I64) :
    JlX (Option (FV T × I64)) :=
  iterateWith length_StepRangeLen (IEEE.indexCore T) r state

/-- LinRange dispatch of the quoted iterator method. -/
def iterateLin (T : FTy) (r : LinRange.Range T) (state : I64) :
    JlX (Option (FV T × I64)) :=
  iterateWith length_LinRange (LinRange.valueAt T) r state

/-- Converting an already signed 64-bit word does not change its signed value. -/
theorem toI64_value (x : BitVec 64) : (JuliaLean.C.toJInt .i64 x).val = x.toInt := by
  change wrapInt .i64 x.toInt = x.toInt
  apply wrapInt_of_inRange
  exact ⟨BitVec.le_toInt x, BitVec.toInt_le⟩

/-- Bounded mathematical addition agrees with the supplied integer intrinsic. -/
theorem addValue (x y : I64)
    (h : IntTy.i64.min ≤ x.val + y.val ∧ x.val + y.val ≤ IntTy.i64.max) :
    (JuliaLean.base.int.add x y).val = x.val + y.val := by
  unfold JuliaLean.base.int.add JuliaLean.base.int.add_int JuliaLean.C.jlAddInt
  change wrapInt .i64 ((JuliaLean.C.fromJInt x + JuliaLean.C.fromJInt y).toInt) =
    x.val + y.val
  rw [wrapInt_of_inRange .i64 _ ⟨BitVec.le_toInt _, BitVec.toInt_le⟩,
    BitVec.toInt_add, Spec.fromI64_value, Spec.fromI64_value]
  apply Int.bmod_eq_of_le
  · exact h.1
  · have hh := h.2
    change x.val + y.val ≤ 9223372036854775807 at hh
    change x.val + y.val < 9223372036854775808
    omega

/-- Specification literals preserve every representable Int64 value. -/
theorem literalValue (n : Int) (h : IntTy.i64.min ≤ n ∧ n ≤ IntTy.i64.max) :
    (Spec.i64 n).val = n := by
  change wrapInt .i64 n = n
  exact wrapInt_of_inRange .i64 n h

/-- The increment in the iterator is exact before the largest Int64 state. -/
theorem successorValue (i : I64) (hi : i.val < IntTy.i64.max) :
    (JuliaLean.base.int.add i (Spec.i64 1)).val = i.val + 1 := by
  have hlo := i.property.1
  have hbounds : IntTy.i64.min ≤ i.val + (Spec.i64 1).val ∧
      i.val + (Spec.i64 1).val ≤ IntTy.i64.max := by
    rw [Spec.i64_one]
    constructor <;> omega
  rw [addValue i (Spec.i64 1) hbounds, Spec.i64_one]

/-- The state immediately before a valid one-based index increments to that
index without wrapping, even when the index itself is typemax(Int64). -/
theorem successorPredecessor (i : I64) (hi : 1 ≤ i.val) :
    JuliaLean.base.int.add (Spec.i64 (i.val - 1)) (Spec.i64 1) = i := by
  have ilow := i.property.1
  have ihigh := i.property.2
  have hp : IntTy.i64.min ≤ i.val - 1 ∧ i.val - 1 ≤ IntTy.i64.max := by
    change -9223372036854775808 ≤ i.val - 1 ∧ i.val - 1 ≤ 9223372036854775807
    change i.val ≤ 9223372036854775807 at ihigh
    omega
  have hpv := literalValue (i.val - 1) hp
  have hnext : IntTy.i64.min ≤ (Spec.i64 (i.val - 1)).val + (Spec.i64 1).val ∧
      (Spec.i64 (i.val - 1)).val + (Spec.i64 1).val ≤ IntTy.i64.max := by
    rw [hpv, Spec.i64_one]
    constructor <;> omega
  apply Subtype.ext
  rw [addValue _ _ hnext, hpv, Spec.i64_one]
  omega

/-- Any range governed by the shared iterator terminates after its last element
when its nonnegative length is strictly below the Int64 state limit. -/
def TerminalBeforeLimit : Prop :=
  ∀ (R V : Type) (length : R → I64) (index : R → I64 → JlX V) (r : R),
    0 ≤ (length r).val → (length r).val < IntTy.i64.max →
    iterateWith length index r (length r) = .ok none

theorem terminalBeforeLimit : TerminalBeforeLimit := by
  intro R V length index r _hn hmax
  have hnext := successorValue (length r) hmax
  have hlt : JuliaLean.base.int.ltSame (length r)
      (JuliaLean.base.int.add (length r) (Spec.i64 1)) = true := by
    rw [Spec.ltI64, hnext]
    simp only [decide_eq_true_eq]
    omega
  simp [iterateWith, JuliaLean.base.range.Models1Group8.iterateStepRangeLenLinRange,
    bind, Except.bind, pure, Except.pure, hlt]

/-- One valid iterator step agrees with its indexing callee and reports the
mathematical one-based state. This lemma is shared by all concrete dispatches. -/
theorem iterateIndexed {R V : Type} (length : R → I64)
    (index : R → I64 → JlX V) (r : R) (i : I64) (x : V)
    (hi : Spec.validIndex (length r) i) (hx : index r i = .ok x) :
    iterateWith length index r (Spec.i64 (i.val - 1)) = .ok (some (x, i)) := by
  have hnext := successorPredecessor i hi.1
  have hlt : JuliaLean.base.int.ltSame (length r) i = false := by
    rw [Spec.ltI64]
    simp [Int.not_lt.mpr hi.2]
  simp [iterateWith, JuliaLean.base.range.Models1Group8.iterateStepRangeLenLinRange,
    bind, Except.bind, pure, Except.pure, hnext, hlt, hx]

/-- Float64 iteration and checked indexing return the same value at every
valid index; no numeric exactness assumption is imposed on that value. -/
def IndexAgreementF64 : Prop :=
  ∀ (r : SRLF64) (i : I64) (x : F64), Spec.validIndex r.len i →
    srlGetF64 r i = .ok x →
    iterate64 r (Spec.i64 (i.val - 1)) = .ok (some (x, i))

theorem indexAgreementF64 : IndexAgreementF64 := by
  intro r i x hi hx
  have h1 : JuliaLean.base.int.leSame (Spec.i64 1) i = true := by
    simpa [Spec.leI64, Spec.i64_one] using hi.1
  have h2 : JuliaLean.base.int.leSame i r.len = true := by
    simpa [Spec.leI64] using hi.2
  have h1' : JuliaLean.base.int.leSame (JuliaLean.base.int.lit .i64 1) i = true := h1
  have hcore : unsafeGetindexF64 r i = .ok x := by
    simpa [srlGetF64, h1', h2] using hx
  exact iterateIndexed length_StepRangeLen unsafeGetindexF64 r i x hi hcore

/-- The same iterator/indexing contract for each narrow IEEE element type. -/
def IndexAgreementSmall (T : FTy) : Prop :=
  ∀ (r : IEEE.SmallRange T) (i : I64) (x : FV T), Spec.validIndex r.len i →
    IEEE.get T r i = .ok x →
    iterateSmall T r (Spec.i64 (i.val - 1)) = .ok (some (x, i))

def IndexAgreementF16 : Prop := IndexAgreementSmall .f16

def IndexAgreementF32 : Prop := IndexAgreementSmall .f32

theorem indexAgreementSmall (T : FTy) : IndexAgreementSmall T := by
  intro r i x hi hx
  have h1 : JuliaLean.base.int.leSame (Spec.i64 1) i = true := by
    simpa [Spec.leI64, Spec.i64_one] using hi.1
  have h2 : JuliaLean.base.int.leSame i r.len = true := by
    simpa [Spec.leI64] using hi.2
  have hcore : IEEE.indexCore T r i = .ok x := by
    simpa [IEEE.get, h1, h2] using hx
  exact iterateIndexed length_StepRangeLen (IEEE.indexCore T) r i x hi hcore

theorem indexAgreementF16 : IndexAgreementF16 := indexAgreementSmall .f16

theorem indexAgreementF32 : IndexAgreementF32 := indexAgreementSmall .f32


/-- LinRange iteration and checked indexing agree at every valid one-based
index, for all three IEEE element types. -/
def IndexAgreementLin : Prop :=
  ∀ (T : FTy) (r : LinRange.Range T) (i : I64) (x : FV T),
    Spec.validIndex r.len i → LinRange.get T r i = .ok x →
    iterateLin T r (Spec.i64 (i.val - 1)) = .ok (some (x, i))

theorem indexAgreementLin : IndexAgreementLin := by
  intro T r i x hi hx
  have h1 : JuliaLean.base.int.leSame (LinRange.int 1) i = true := by
    change JuliaLean.base.int.leSame (Spec.i64 1) i = true
    simpa [Spec.leI64, Spec.i64_one] using hi.1
  have h2 : JuliaLean.base.int.leSame i r.len = true := by
    simpa [Spec.leI64] using hi.2
  have hcore : LinRange.valueAt T r i = .ok x := by
    simpa [LinRange.get, JuliaLean.base.range._getindex_AbstractRange,
      h1, h2, bind, Except.bind, pure, Except.pure] using hx
  exact iterateIndexed length_LinRange (LinRange.valueAt T) r i x hi hcore

/-- Every successful public Float64 start/step range should terminate when its
iteration state equals its length, including the full Int64 length domain. -/
def TerminalAtLength : Prop :=
  ∀ (a s : F64) (n : I64) (r : SRLF64),
    Dispatch.Public.rangeStartStepLengthF64 a s n = .ok r → iterate64 r r.len = .ok none

/-- The fields of range(0.0; step=0.0, length=typemax(Int64)). -/
def limitRange : SRLF64 :=
  ⟨⟨Fl.zero false, Fl.zero false⟩, ⟨Fl.zero false, Fl.zero false⟩,
    Spec.i64 9223372036854775807, Spec.i64 1⟩

theorem limitRange_constructed :
    Dispatch.Public.rangeStartStepLengthF64 (Fl.zero false) (Fl.zero false)
      (Spec.i64 9223372036854775807) = .ok limitRange := by decide

theorem limitRange_lastProduced : iterate64 limitRange (Spec.i64 9223372036854775806) =
    .ok (some (Fl.zero false, Spec.i64 9223372036854775807)) := by decide

theorem limitRange_continues : iterate64 limitRange limitRange.len =
    .ok (some (Fl.zero false, Spec.i64 (-9223372036854775808))) := by decide

theorem terminalAtLength_refuted : ¬ TerminalAtLength := by
  intro h
  have hbad := h (Fl.zero false) (Fl.zero false) (Spec.i64 9223372036854775807)
    limitRange limitRange_constructed
  rw [limitRange_continues] at hbad
  cases hbad

/-- Generated default-argument dispatch, retaining both source length calls.
Julia source: base/range.jl:928-933 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function iterate(r::Union{StepRangeLen,LinRange}, i::Integer=zero(length(r)))
    @inline
    i += oneunit(i)
    length(r) < i && return nothing
    unsafe_getindex(r, i), i
end
```
-/
def initialWith {R V : Type} (length : R → I64) (index : R → I64 → JlX V)
    (r : R) : JlX (Option (V × I64)) :=
  letI : JOneunit I64 := ⟨Spec.i64 1⟩
  letI : JZero I64 := ⟨Spec.i64 0⟩
  letI : HAdd I64 I64 I64 := ⟨JuliaLean.base.int.add⟩
  letI : JLength R I64 := ⟨fun x => .ok (length x)⟩
  letI : JLt I64 I64 := ⟨JuliaLean.base.int.ltSame⟩
  letI : JUnsafeGetindex R I64 V := ⟨index⟩
  JuliaLean.base.range.Models1Group8.iterateStepRangeLenLinRangeDefault r

/-- Concrete source collection, with the supplied model's allocation callee
and loop fuel explicit. Resource failure is not replaced by guaranteed memory.
Julia source: base/range.jl:1434-1443 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function Array{T,1}(r::AbstractRange{T}) where {T}
    a = Vector{T}(undef, length(r))
    i = 1
    for x in r
        @inbounds a[i] = x
        i += 1
    end
    return a
end
collect(r::AbstractRange) = Array(r)
```
-/
def collectWith {R V : Type} (length : R → I64) (index : R → I64 → JlX V)
    (allocate : I64 → JlX (List (Option V))) (r : R) (fuel : Nat) :
    JlX (List (Option V)) :=
  letI : JLength R I64 := ⟨fun s => .ok (length s)⟩
  letI : JConvert I64 I64 := ⟨fun x => .ok x⟩
  letI : JVectorUndef V := ⟨allocate⟩
  letI : JIterate1 R V I64 := ⟨initialWith length index⟩
  letI : JIterate2 R I64 V := ⟨iterateWith length index⟩
  letI : JArray R (List (Option V)) := ⟨fun s => Array_T_1_AbstractRange s fuel⟩
  collect_AbstractRange r

/-- Float64/TwicePrecision dispatch of the quoted source collection loop. -/
def collect64 (allocate : I64 → JlX (List (Option F64)))
    (r : SRLF64) (fuel : Nat) : JlX (List (Option F64)) :=
  collectWith length_StepRangeLen unsafeGetindexF64 allocate r fuel

/-- Float16/Float32 dispatch of the quoted source collection loop. -/
def collectSmall (T : FTy) (allocate : I64 → JlX (List (Option (FV T))))
    (r : IEEE.SmallRange T) (fuel : Nat) : JlX (List (Option (FV T))) :=
  collectWith length_StepRangeLen (IEEE.indexCore T) allocate r fuel

/-- LinRange dispatch of the quoted source collection loop. Unlike the
`LinRange.collect` list projection, this retains the vector allocation boundary
and every source in-bounds store. -/
def collectLin (T : FTy) (allocate : I64 → JlX (List (Option (FV T))))
    (r : LinRange.Range T) (fuel : Nat) : JlX (List (Option (FV T))) :=
  collectWith length_LinRange (LinRange.valueAt T) allocate r fuel

/-- A successful in-bounds write preserves the allocated vector's length. -/
theorem writePreservesLength {T : Type} (a out : List (Option T)) (x : T) (i : I64)
    (h : setindexInbounds a x i = .ok out) : out.length = a.length := by
  unfold setindexInbounds at h
  split at h
  · have heq := Except.ok.inj h
    rw [← heq]
    simp
  · cases h

/-- The source loop body, named only to state its invariant.
Julia source: base/range.jl:1438-1439 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        @inbounds a[i] = x
        i += 1
```
-/
def writeNext {V : Type} (x : V) (acc : List (Option V) × I64) :
    JlX (List (Option V) × I64) := do
  let a ← setindexInbounds acc.1 x acc.2
  pure (a, acc.2 + jint 1)

/-- The supplied recursive loop, with its concrete range iterator dispatch. -/
def collectionLoop {R V : Type} (length : R → I64) (index : R → I64 → JlX V)
    (r : R) (fuel : Nat) (state : I64) (acc : List (Option V) × I64) :
    JlX (List (Option V) × I64) :=
  letI : JIterate2 R I64 V := ⟨iterateWith length index⟩
  forIn.go r writeNext fuel state acc

/-- The allocated buffer has the requested length, and every already visited
index contains the value returned by the indexing callee. -/
def InitializedPrefix {R V : Type} (length : R → I64) (index : R → I64 → JlX V)
    (r : R) (state : I64) (a : List (Option V)) : Prop :=
  a.length = (length r).val.toNat ∧
    ∀ (i : I64) (x : V), Spec.validIndex (length r) i → i.val ≤ state.val →
      index r i = .ok x → a[i.val.toNat - 1]? = some (some x)

/-- Successful writes extend the initialized prefix by its next index. -/
theorem extendPrefix {R V : Type} (length : R → I64) (index : R → I64 → JlX V)
    (r : R) (s i : I64) (a : List (Option V)) (x : V)
    (hp : InitializedPrefix length index r s a)
    (hi : Spec.validIndex (length r) i) (hnext : i.val = s.val + 1)
    (hx : index r i = .ok x) :
    InitializedPrefix length index r i (a.set (i.val.toNat - 1) (some x)) := by
  constructor
  · simpa using hp.1
  · intro j y hj hji hy
    by_cases heq : j.val = i.val
    · have hji' : j = i := Subtype.ext heq
      subst j
      have hxy : x = y := Except.ok.inj (hx.symm.trans hy)
      subst y
      apply List.getElem?_set_self
      rw [hp.1]
      have hbounds := hi
      unfold Spec.validIndex at hbounds
      omega
    · have hjs : j.val ≤ s.val := by omega
      have hslot : i.val.toNat - 1 ≠ j.val.toNat - 1 := by
        have hjiPos := hi.1
        have hjPos := hj.1
        omega
      rw [List.getElem?_set_ne hslot]
      exact hp.2 j y hj hjs hy

/-- The default-argument iterator is the explicit iterator at state zero. -/
theorem initialWith_eq {R V : Type} (length : R → I64) (index : R → I64 → JlX V)
    (r : R) : initialWith length index r = iterateWith length index r (Spec.i64 0) := by
  exact pure_bind (length r) (fun _ => iterateWith length index r (Spec.i64 0))

/-- The collection counter uses the same signed wrapping integer representation. -/
theorem sourceCounter (i : I64) : i + jint 1 = Spec.i64 (i.val + 1) := by rfl

theorem collectionLoop_zero {R V : Type} (length : R → I64)
    (index : R → I64 → JlX V) (r : R) (state : I64)
    (acc : List (Option V) × I64) :
    collectionLoop length index r 0 state acc = .error (.errorException "fuel") := by
  rfl

theorem collectionLoop_step {R V : Type} (length : R → I64)
    (index : R → I64 → JlX V) (r : R) (fuel : Nat) (state : I64)
    (acc : List (Option V) × I64) :
    collectionLoop length index r (fuel + 1) state acc = (do
      match ← iterateWith length index r state with
      | none => pure acc
      | some (x, next) => collectionLoop length index r fuel next (← writeNext x acc)) := by
  simp only [collectionLoop, forIn.go]
  apply bind_congr
  intro result
  cases result with
  | none => rfl
  | some pair => cases pair; rfl

/-- At the largest Int64 state, the next counter is negative, so an allocated
source collection cannot return successfully after the iterator wraps. -/
theorem collectionLoop_maximum {R V : Type} (length : R → I64)
    (index : R → I64 → JlX V) (r : R) (fuel : Nat) (s : I64)
    (a : List (Option V)) (out : List (Option V) × I64)
    (hs : s.val = IntTy.i64.max) :
    collectionLoop length index r fuel s (a, Spec.i64 (s.val + 1)) ≠ .ok out := by
  cases fuel with
  | zero => simp [collectionLoop_zero]
  | succ fuel =>
    have hs' : s = Spec.i64 9223372036854775807 := by
      apply Subtype.ext
      exact hs.trans (by decide)
    have hnext : JuliaLean.base.int.add s (Spec.i64 1) =
        Spec.i64 (-9223372036854775808) := by
      rw [hs']
      decide
    have hcounter : Spec.i64 (s.val + 1) = Spec.i64 (-9223372036854775808) := by
      rw [hs]
      decide
    have hmin : (Spec.i64 (-9223372036854775808)).val = -9223372036854775808 := by decide
    have hlt : JuliaLean.base.int.ltSame (length r) (Spec.i64 (-9223372036854775808)) =
        false := by
      rw [Spec.ltI64]
      have hbound := (length r).property.1
      change -9223372036854775808 ≤ (length r).val at hbound
      change decide ((length r).val < -9223372036854775808) = false
      simp [Int.not_lt.mpr hbound]
    cases hx : index r (Spec.i64 (-9223372036854775808)) with
    | error e =>
      simp [collectionLoop_step, iterateWith,
        JuliaLean.base.range.Models1Group8.iterateStepRangeLenLinRange,
        bind, Except.bind, hnext, hlt, hx]
    | ok x =>
      simp [collectionLoop_step, iterateWith,
        JuliaLean.base.range.Models1Group8.iterateStepRangeLenLinRange,
        bind, Except.bind, pure, Except.pure, hnext, hlt, hx, hcounter,
        writeNext, setindexInbounds, hmin]

/-- Full successful-result invariant for the allocated source loop. The proof
allows every Int64 length, every indexing callee, and every amount of fuel.
An exhausted or overflowing traversal cannot satisfy its success premise. -/
theorem collectionLoop_sound {R V : Type} (length : R → I64)
    (index : R → I64 → JlX V) (r : R) (fuel : Nat) :
    ∀ (s : I64) (a : List (Option V)) (out : List (Option V) × I64),
      0 ≤ s.val → InitializedPrefix length index r s a →
      collectionLoop length index r fuel s (a, Spec.i64 (s.val + 1)) = .ok out →
      out.1.length = (length r).val.toNat ∧
        ∀ (i : I64) (x : V), Spec.validIndex (length r) i → index r i = .ok x →
          out.1[i.val.toNat - 1]? = some (some x) := by
  induction fuel with
  | zero =>
    intro s a out _hs _hp hgo
    simp [collectionLoop_zero] at hgo
  | succ fuel ih =>
    intro s a out hs hp hgo
    by_cases hmax : s.val = IntTy.i64.max
    · exact False.elim (collectionLoop_maximum length index r (fuel + 1) s a out hmax hgo)
    have hsmax : s.val < IntTy.i64.max := by
      have hb := s.property.2
      omega
    let next := JuliaLean.base.int.add s (Spec.i64 1)
    have hnext : next.val = s.val + 1 := successorValue s hsmax
    have hcounter : Spec.i64 (s.val + 1) = next := by
      apply Subtype.ext
      have hb : IntTy.i64.min ≤ s.val + 1 ∧ s.val + 1 ≤ IntTy.i64.max := by
        rw [← hnext]
        exact next.property
      exact (literalValue _ hb).trans hnext.symm
    by_cases hstop : (length r).val < next.val
    · have hlt : JuliaLean.base.int.ltSame (length r) next = true := by
        simpa [Spec.ltI64] using hstop
      have hiter : iterateWith length index r s = .ok none := by
        dsimp only [next] at hlt
        simp [iterateWith, JuliaLean.base.range.Models1Group8.iterateStepRangeLenLinRange,
          bind, Except.bind, pure, Except.pure, hlt]
      rw [collectionLoop_step, hiter] at hgo
      simp only [bind, Except.bind, pure, Except.pure] at hgo
      have hout := Except.ok.inj hgo
      rw [← hout]
      constructor
      · exact hp.1
      · intro i x hi hx
        apply hp.2 i x hi _ hx
        have hib := hi.2
        omega
    · have hlt : JuliaLean.base.int.ltSame (length r) next = false := by
        simpa [Spec.ltI64] using hstop
      have hnvalid : Spec.validIndex (length r) next := by
        constructor <;> omega
      cases hx : index r next with
      | error e =>
        have hiter : iterateWith length index r s = .error e := by
          dsimp only [next] at hlt hx
          simp [iterateWith, JuliaLean.base.range.Models1Group8.iterateStepRangeLenLinRange,
            bind, Except.bind, hlt, hx]
        rw [collectionLoop_step, hiter] at hgo
        simp [bind, Except.bind] at hgo
      | ok x =>
        have hiter : iterateWith length index r s = .ok (some (x, next)) := by
          dsimp only [next] at hlt hx ⊢
          simp [iterateWith, JuliaLean.base.range.Models1Group8.iterateStepRangeLenLinRange,
            bind, Except.bind, pure, Except.pure, hlt, hx]
        have hbound : 1 ≤ next.val ∧ next.val ≤ (a.length : Int) := by
          rw [hp.1]
          have h1 := hnvalid.1
          have h2 := hnvalid.2
          constructor <;> omega
        have hwrite : writeNext x (a, Spec.i64 (s.val + 1)) =
            .ok (a.set (next.val.toNat - 1) (some x), Spec.i64 (next.val + 1)) := by
          rw [hcounter]
          simp [writeNext, setindexInbounds, hbound,
            bind, Except.bind, pure, Except.pure, sourceCounter]
        rw [collectionLoop_step, hiter] at hgo
        simp only [bind, Except.bind] at hgo
        rw [hwrite] at hgo
        exact ih next (a.set (next.val.toNat - 1) (some x)) out (by omega)
          (extendPrefix length index r s next a x hp hnvalid hnext hx) hgo

/-- A successful callee passes its value to the following source operation. -/
theorem okBind {A B : Type} (x : A) (f : A → JlX B) :
    ((Except.ok x : JlX A) >>= f) = f x := by rfl

/-- Connecting the generated first iterator call to the very same recursive
loop permits induction without replacing either source iteration method. -/
theorem forIn_eq_collectionLoop {R V : Type} (length : R → I64)
    (index : R → I64 → JlX V) (r : R) (fuel : Nat)
    (acc : List (Option V) × I64) :
    (letI : JIterate1 R V I64 := ⟨initialWith length index⟩
     letI : JIterate2 R I64 V := ⟨iterateWith length index⟩
     JuliaLean.base.range.forIn r acc writeNext fuel) =
      collectionLoop length index r (fuel + 1) (Spec.i64 0) acc := by
  simp only [JuliaLean.base.range.forIn, JIterate1.iterate, initialWith_eq, collectionLoop_step]
  apply bind_congr
  intro result
  cases result with
  | none => rfl
  | some pair =>
    cases pair with
    | mk x state =>
      apply bind_congr
      intro acc'
      rfl

/-- The allocated source collector is exactly allocation followed by the
supplied loop, with its final counter discarded. -/
theorem collectWith_loop {R V : Type} (length : R → I64)
    (index : R → I64 → JlX V) (allocate : I64 → JlX (List (Option V)))
    (r : R) (fuel : Nat) :
    collectWith length index allocate r fuel = (do
      let a ← allocate (length r)
      let result ← collectionLoop length index r (fuel + 1) (Spec.i64 0) (a, Spec.i64 1)
      pure result.1) := by
  unfold collectWith collect_AbstractRange JArray.array Array_T_1_AbstractRange
  simp only [JLength.length, JConvert.convert, JVectorUndef.vectorUndef, okBind]
  apply bind_congr
  intro a
  have hbody : (fun (x : V) (acc : List (Option V) × I64) =>
      match acc with
      | (a, i) => do
        let a ← setindexInbounds a x i
        pure (a, i + jint 1)) = writeNext := by
    funext x acc
    cases acc
    rfl
  rw [hbody, forIn_eq_collectionLoop]
  apply bind_congr
  intro result
  cases result
  rfl

/-- Allocation and the actual source loop preserve length and all indexed
values whenever collection succeeds. This theorem needs neither a restriction
on Int64 lengths nor a numerical assumption about the indexing callee. -/
theorem collectWith_sound {R V : Type} (length : R → I64)
    (index : R → I64 → JlX V) (allocate : I64 → JlX (List (Option V)))
    (r : R) (fuel : Nat) (out : List (Option V))
    (ha : allocate (length r) = .ok (List.replicate (length r).val.toNat none))
    (hc : collectWith length index allocate r fuel = .ok out) :
    out.length = (length r).val.toNat ∧
      ∀ (i : I64) (x : V), Spec.validIndex (length r) i → index r i = .ok x →
        out[i.val.toNat - 1]? = some (some x) := by
  rw [collectWith_loop, ha] at hc
  simp only [okBind] at hc
  cases hloop : collectionLoop length index r (fuel + 1) (Spec.i64 0)
      (List.replicate (length r).val.toNat none, Spec.i64 1) with
  | error e =>
    rw [hloop] at hc
    cases hc
  | ok result =>
    rw [hloop] at hc
    have hout : result.1 = out := Except.ok.inj hc
    have hp : InitializedPrefix length index r (Spec.i64 0)
        (List.replicate (length r).val.toNat none) := by
      constructor
      · simp
      · intro i x hi hi0 _hx
        rw [Spec.i64_zero] at hi0
        have h1 := hi.1
        omega
    have hloop' : collectionLoop length index r (fuel + 1) (Spec.i64 0)
        (List.replicate (length r).val.toNat none, Spec.i64 ((Spec.i64 0).val + 1)) =
        .ok result := by
      simpa only [Spec.i64_zero, Int.zero_add] using hloop
    have hpost := collectionLoop_sound length index r (fuel + 1) (Spec.i64 0)
      (List.replicate (length r).val.toNat none) result (by simp [Spec.i64_zero]) hp hloop'
    simpa only [hout] using hpost

/-- General collection postcondition. The allocation premise gives the actual
source callee its ordinary uninitialized-vector contract; the result premise
retains allocation, indexing and loop failures. No enormous vector is evaluated
by this proposition, and the model's fuel is separate from Julia's API. -/
def CollectionIndexAgreement : Prop :=
  ∀ (a s : F64) (n : I64) (r : SRLF64)
    (allocate : I64 → JlX (List (Option F64))) (fuel : Nat) (out : List (Option F64)),
    Dispatch.Public.rangeStartStepLengthF64 a s n = .ok r →
    allocate r.len = .ok (List.replicate r.len.val.toNat none) →
    r.len.val.toNat + 1 ≤ fuel → collect64 allocate r fuel = .ok out →
    out.length = r.len.val.toNat ∧
      ∀ (i : I64) (x : F64), Spec.validIndex r.len i → srlGetF64 r i = .ok x →
        out[i.val.toNat - 1]? = some (some x)

/-- The same allocation-aware source collection postcondition for a public
Float16 or Float32 start/step range. -/
def SmallCollectionIndexAgreement (T : FTy) : Prop :=
  ∀ (a s : FV T) (n : I64) (r : IEEE.SmallRange T)
    (allocate : I64 → JlX (List (Option (FV T)))) (fuel : Nat)
    (out : List (Option (FV T))),
    IEEE.startStep T a s n = .ok r →
    allocate r.len = .ok (List.replicate r.len.val.toNat none) →
    r.len.val.toNat + 1 ≤ fuel → collectSmall T allocate r fuel = .ok out →
    out.length = r.len.val.toNat ∧
      ∀ (i : I64) (x : FV T), Spec.validIndex r.len i → IEEE.get T r i = .ok x →
        out[i.val.toNat - 1]? = some (some x)

def CollectionIndexAgreementF16 : Prop := SmallCollectionIndexAgreement .f16

def CollectionIndexAgreementF32 : Prop := SmallCollectionIndexAgreement .f32

/-- Collection consistency for every successful IEEE LinRange constructor,
using the allocated-vector source loop instead of the list projection. -/
def LinCollectionIndexAgreement : Prop :=
  ∀ (T : FTy) (render : FV T → String) (a b : FV T) (n : I64)
    (r : LinRange.Range T) (allocate : I64 → JlX (List (Option (FV T))))
    (fuel : Nat) (out : List (Option (FV T))),
    LinRange.make T render a b n = .ok r →
    allocate r.len = .ok (List.replicate r.len.val.toNat none) →
    r.len.val.toNat + 1 ≤ fuel → collectLin T allocate r fuel = .ok out →
    out.length = r.len.val.toNat ∧
      ∀ (i : I64) (x : FV T), Spec.validIndex r.len i → LinRange.get T r i = .ok x →
        out[i.val.toNat - 1]? = some (some x)

theorem collectionIndexAgreement : CollectionIndexAgreement := by
  intro _a _s _n r allocate fuel out _hmake ha _hf hc
  have hp := collectWith_sound length_StepRangeLen unsafeGetindexF64 allocate r fuel out ha hc
  constructor
  · exact hp.1
  · intro i x hi hx
    have h1 : JuliaLean.base.int.leSame (JuliaLean.base.int.lit .i64 1) i = true := by
      change JuliaLean.base.int.leSame (Spec.i64 1) i = true
      simpa [Spec.leI64, Spec.i64_one] using hi.1
    have h2 : JuliaLean.base.int.leSame i r.len = true := by
      simpa [Spec.leI64] using hi.2
    exact hp.2 i x hi (by simpa [srlGetF64, h1, h2] using hx)

theorem smallCollectionIndexAgreement (T : FTy) : SmallCollectionIndexAgreement T := by
  intro _a _s _n r allocate fuel out _hmake ha _hf hc
  have hp := collectWith_sound length_StepRangeLen (IEEE.indexCore T) allocate r fuel out ha hc
  constructor
  · exact hp.1
  · intro i x hi hx
    have h1 : JuliaLean.base.int.leSame (Spec.i64 1) i = true := by
      simpa [Spec.leI64, Spec.i64_one] using hi.1
    have h2 : JuliaLean.base.int.leSame i r.len = true := by
      simpa [Spec.leI64] using hi.2
    exact hp.2 i x hi (by simpa [IEEE.get, h1, h2] using hx)

theorem collectionIndexAgreementF16 : CollectionIndexAgreementF16 :=
  smallCollectionIndexAgreement .f16

theorem collectionIndexAgreementF32 : CollectionIndexAgreementF32 :=
  smallCollectionIndexAgreement .f32

theorem linCollectionIndexAgreement : LinCollectionIndexAgreement := by
  intro T _render _a _b _n r allocate fuel out _hmake ha _hf hc
  have hp := collectWith_sound length_LinRange (LinRange.valueAt T) allocate r fuel out ha hc
  constructor
  · exact hp.1
  · intro i x hi hx
    have h1 : JuliaLean.base.int.leSame (LinRange.int 1) i = true := by
      change JuliaLean.base.int.leSame (Spec.i64 1) i = true
      simpa [Spec.leI64, Spec.i64_one] using hi.1
    have h2 : JuliaLean.base.int.leSame i r.len = true := by
      simpa [Spec.leI64] using hi.2
    exact hp.2 i x hi (by
      simpa [LinRange.get, JuliaLean.base.range._getindex_AbstractRange,
        h1, h2, bind, Except.bind, pure, Except.pure] using hx)

def entries : List JuliaLean.Registry.Entry := [
  { id := "gaps-ops-iteration-terminal-before-limit"
    juliaFile := "base/range.jl"
    juliaFns := ["iterate(::Union{StepRangeLen,LinRange},::Int64)"]
    statement := "Every nonnegative range length below typemax(Int64) terminates at the length state, independently of its element type and indexing arithmetic."
    source := "Finite iteration/length contract; base/range.jl:928-933."
    status := .proven
    prop := ``TerminalBeforeLimit
    thm := some ``terminalBeforeLimit
    notes := "Proved with the actual wrapping Int64 intrinsic and its exact bounded-increment lemma; the excluded maximum is separately refuted."
  },
  { id := "gaps-ops-iteration-index-f64"
    juliaFile := "base/range.jl"
    juliaFns := ["iterate(::StepRangeLen{Float64},::Int64)", "getindex(::StepRangeLen{Float64})"]
    statement := "At every valid Float64/TwicePrecision range index, iteration from the preceding mathematical state returns the checked indexed value and the correct index state."
    source := "Iteration/indexing consistency; base/range.jl:928-933,952-956."
    status := .proven
    prop := ``IndexAgreementF64
    thm := some ``indexAgreementF64
  },
  { id := "gaps-ops-iteration-index-f16"
    juliaFile := "base/range.jl"
    juliaFns := ["iterate(::StepRangeLen{Float16},::Int64)", "getindex(::StepRangeLen{Float16})"]
    statement := "At every valid Float16 range index, iteration from the preceding mathematical state returns the checked indexed value and the correct index state."
    source := "Iteration/indexing consistency; base/range.jl:928-933,952-956."
    status := .proven
    prop := ``IndexAgreementF16
    thm := some ``indexAgreementF16
  },
  { id := "gaps-ops-iteration-index-f32"
    juliaFile := "base/range.jl"
    juliaFns := ["iterate(::StepRangeLen{Float32},::Int64)", "getindex(::StepRangeLen{Float32})"]
    statement := "At every valid Float32 range index, iteration from the preceding mathematical state returns the checked indexed value and the correct index state."
    source := "Iteration/indexing consistency; base/range.jl:928-933,952-956."
    status := .proven
    prop := ``IndexAgreementF32
    thm := some ``indexAgreementF32
  },
  { id := "gaps-ops-iteration-index-lin"
    juliaFile := "base/range.jl"
    juliaFns := ["iterate(::LinRange,::Int64)", "getindex(::LinRange)"]
    statement := "At every valid LinRange index in each IEEE type, iteration from the preceding mathematical state returns the checked indexed value and the correct index state."
    source := "Iteration/indexing consistency; base/range.jl:928-933,952-956,990."
    status := .proven
    prop := ``IndexAgreementLin
    thm := some ``indexAgreementLin
  },
  { id := "gaps-ops-iteration-terminal-limit"
    juliaFile := "base/range.jl"
    juliaFns := ["iterate(::StepRangeLen{Float64},::Int64)"]
    statement := "Every successful public Float64 start/step range terminates when its Int64 iteration state equals its length."
    source := "Finite iteration/length contract; base/range.jl:928-933."
    status := .refuted
    prop := ``TerminalAtLength
    thm := some ``terminalAtLength_refuted
    notes := "range(0.0; step=0.0, length=typemax(Int)) followed by iterate(r,typemax(Int)) returns (0.0,typemin(Int)) instead of nothing; the state increments before the length comparison. The reproducer performs only two explicit iterator calls and never traverses the range."
  },
  { id := "gaps-ops-iteration-collect-index"
    juliaFile := "base/range.jl"
    juliaFns := ["collect(::StepRangeLen{Float64})", "Array{T,1}(::AbstractRange{T})"]
    statement := "Every successful source collection of a public Float64 range, given ordinary successful allocation and sufficient model fuel, has the range length and the same value at every valid index."
    source := "Collection/indexing consistency; base/range.jl:1434-1443."
    status := .proven
    prop := ``CollectionIndexAgreement
    thm := some ``collectionIndexAgreement
    notes := "Proved from the actual allocated source loop using its initialized-prefix invariant. The proof retains allocation, indexing, fuel and in-bounds failures, and excludes a successful wrapped traversal without restricting the property domain."
  },
  { id := "gaps-ops-iteration-collect-index-f16"
    juliaFile := "base/range.jl"
    juliaFns := ["collect(::StepRangeLen{Float16})", "Array{T,1}(::AbstractRange{T})"]
    statement := "Every successful source collection of a public Float16 range, given ordinary successful allocation and sufficient model fuel, has the range length and indexed values."
    source := "Allocation-aware collection/indexing consistency; base/range.jl:1434-1443."
    status := .proven
    prop := ``CollectionIndexAgreementF16
    thm := some ``collectionIndexAgreementF16
    notes := "Proved with the shared initialized-prefix invariant over the supplied forIn loop. Allocation and every in-bounds store remain explicit."
  },
  { id := "gaps-ops-iteration-collect-index-f32"
    juliaFile := "base/range.jl"
    juliaFns := ["collect(::StepRangeLen{Float32})", "Array{T,1}(::AbstractRange{T})"]
    statement := "Every successful source collection of a public Float32 range, given ordinary successful allocation and sufficient model fuel, has the range length and indexed values."
    source := "Allocation-aware collection/indexing consistency; base/range.jl:1434-1443."
    status := .proven
    prop := ``CollectionIndexAgreementF32
    thm := some ``collectionIndexAgreementF32
    notes := "Proved with the shared initialized-prefix invariant over the supplied forIn loop. Allocation and every in-bounds store remain explicit."
  },
  { id := "gaps-ops-iteration-collect-index-lin"
    juliaFile := "base/range.jl"
    juliaFns := ["collect(::LinRange)", "Array{T,1}(::AbstractRange{T})"]
    statement := "Every successful source collection of a public IEEE LinRange, given ordinary successful allocation and sufficient model fuel, has the range length and indexed values."
    source := "Allocation-aware collection/indexing consistency; base/range.jl:1434-1443."
    status := .proven
    prop := ``LinCollectionIndexAgreement
    thm := some ``linCollectionIndexAgreement
    notes := "This proves consistency for the allocated Array source loop, while LinRange.collect is a separate list projection abstracting allocation. The source loop's initialized-prefix invariant covers all three IEEE element types and every successful constructed length."
  }
]

end JuliaLean.Proofs.base.twiceprecision.gaps.Operations.Iteration
