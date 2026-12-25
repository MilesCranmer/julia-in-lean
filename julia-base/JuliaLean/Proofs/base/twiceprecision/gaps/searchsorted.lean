import JuliaLean.Proofs.base.twiceprecision.gaps.dispatch.public
import JuliaLean.Proofs.base.twiceprecision.gaps.ieee
import JuliaLean.Reasonable

namespace JuliaLean.Proofs.base.twiceprecision.gaps.SearchSorted
open JuliaLean JuliaLean.base.float JuliaLean.base.range JuliaLean.base.twiceprecision
open JuliaLean.Promotion (Fl)
set_option exponentiation.threshold 2048
abbrev I64 := JInt .i64

def before (T : FTy) (rev : Bool) (a b : FV T) : Bool :=
  if rev then isless_IEEEFloat b a else isless_IEEEFloat a b

/-- Standard range axes satisfy require_one_based_indexing. The ordering is
isless or its reverse; the integer return type is Int64.
Julia source: base/sort.jl:256-267 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function searchsortedfirst(a::AbstractRange{<:Real}, x::Real, o::FastRangeOrderings)::keytype(a)
    require_one_based_indexing(a)
    f, h, l = first(a), step(a), last(a)
    if !lt(o, f, x)
        1
    elseif h == 0 || lt(o, l, x)
        length(a) + 1
    else
        n = round(Integer, (x - f) / h + 1)
        lt(o, a[n], x) ? n + 1 : n
    end
end
```
-/
def searchFirst {R : Type} (T : FTy)
    (first step last : R → JlX (FV T)) (len : R → I64)
    (get : R → I64 → JlX (FV T)) (r : R) (x : FV T) (rev : Bool) : JlX I64 := do
  let f ← first r
  let h ← step r
  let l ← last r
  if !(before T rev f x) then
    return Spec.i64 1
  else if eq_IEEEFloat h (zero_float T) || before T rev l x then
    return JuliaLean.base.int.add (len r) (Spec.i64 1)
  else
    let q := add_IEEEFloat (div_IEEEFloat (sub_IEEEFloat x f) h) (one_float T)
    let n ← JuliaLean.base.twiceprecision.liftJl (intOfFloat .i64 (round_Nearest_llvm q))
    let y ← get r n
    return if before T rev y x then JuliaLean.base.int.add n (Spec.i64 1) else n

/-- Dispatch of the method quoted above. step uses the supplied
TwicePrecision-to-Float64 conversion, base/twiceprecision.jl:438-439. -/
def forF64 (r : SRLF64) (x : F64) (rev : Bool) : JlX I64 :=
  searchFirst .f64 srlFirstF64
    (stepTpFloat (fun s => .ok (add_IEEEFloat s.hi s.lo))) srlLastF64
    (fun r => r.len) srlGetF64 r x rev

/-- Narrow dispatch of the quoted method; step(r) = T(r.step), range.jl:739. -/
def forSmall (T : FTy) (r : IEEE.SmallRange T) (x : FV T) (rev : Bool) : JlX I64 :=
  searchFirst T (IEEE.first T) (fun r => .ok (Fl.convert r.step)) (IEEE.last T)
    (fun r => r.len) (IEEE.get T) r x rev

/-- Independent oracle enumerating mathematical one-based indices.
This is not an implementation or assumption about Julia collect. -/
def indexedValues (T : FTy) (get : I64 → JlX (FV T)) (n : I64) : JlX (List (FV T)) :=
  (List.range n.val.toNat).mapM fun (k : Nat) => get (Spec.i64 ((k : Int) + 1))

def Sorted (T : FTy) (get : I64 → JlX (FV T)) (n : I64) (rev : Bool) : Prop :=
  ∃ xs, indexedValues T get n = .ok xs ∧
    xs.Pairwise (fun a b => before T rev b a = false)

/-- Independent documented insertion-index contract, using the same order as Sorted. -/
def LowerBound (T : FTy) (get : I64 → JlX (FV T)) (n : I64)
    (x : FV T) (rev : Bool) (answer : JlX I64) : Prop :=
  ∃ k, answer = .ok k ∧ 1 ≤ k.val ∧ k.val ≤ n.val + 1 ∧
    (∀ j v, Spec.validIndex n j → j.val < k.val → get j = .ok v → before T rev v x = true) ∧
    (∀ v, k.val ≤ n.val → get k = .ok v → before T rev v x = false)

def SearchCorrectF64 : Prop :=
  ∀ (r : SRLF64) (x : F64) (rev : Bool),
    Spec.validShape r.len r.offset → Sorted .f64 (srlGetF64 r) r.len rev →
    LowerBound .f64 (srlGetF64 r) r.len x rev (forF64 r x rev)

def SearchCorrectSmall (T : FTy) : Prop :=
  ∀ (r : IEEE.SmallRange T) (x : FV T) (rev : Bool),
    Spec.validShape r.len r.offset → Sorted T (IEEE.get T r) r.len rev →
    LowerBound T (IEEE.get T r) r.len x rev (forSmall T r x rev)

def SearchCorrectF16 : Prop := SearchCorrectSmall .f16

def SearchCorrectF32 : Prop := SearchCorrectSmall .f32

def twoF16 : IEEE.SmallRange .f16 :=
  ⟨Fl.ofInt 1000, Fl.convert (Spec.literal .f16 3 10), Spec.i64 2, Spec.i64 1⟩

def twoF32 : IEEE.SmallRange .f32 :=
  ⟨Fl.ofInt 10000000, Fl.convert (Spec.literal .f32 3 5), Spec.i64 2, Spec.i64 1⟩

def tinyStep : F64 := Spec.literal .f64 12 100000000000000000

def twoF64 : SRLF64 :=
  ⟨⟨Fl.ofInt 1, Fl.zero false⟩, ⟨tinyStep, Fl.zero false⟩, Spec.i64 2, Spec.i64 1⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem twoF16_constructed :
    IEEE.startStep .f16 (Spec.literal .f16 1000) (Spec.literal .f16 3 10)
      (Spec.i64 2) = .ok twoF16 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem twoF32_constructed :
    IEEE.startStep .f32 (Spec.literal .f32 10000000) (Spec.literal .f32 3 5)
      (Spec.i64 2) = .ok twoF32 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem twoF64_constructed :
    Dispatch.Public.rangeStartStepLengthF64 (Spec.literal .f64 1) tinyStep (Spec.i64 2) =
      .ok twoF64 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem twoF16_sorted : Sorted .f16 (IEEE.get .f16 twoF16) twoF16.len false := by
  refine ⟨[Fl.ofBits 0x63d0, Fl.ofBits 0x63d1], ?_, ?_⟩ <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem twoF32_sorted : Sorted .f32 (IEEE.get .f32 twoF32) twoF32.len false := by
  refine ⟨[Fl.ofInt 10000000, Fl.ofInt 10000001], ?_, ?_⟩ <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem twoF64_sorted : Sorted .f64 (srlGetF64 twoF64) twoF64.len false := by
  refine ⟨[Fl.ofInt 1, Fl.ofBits 0x3ff0000000000001], ?_, ?_⟩ <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem searchCorrectF16_refuted : ¬ SearchCorrectF16 := by
  intro h
  obtain ⟨k, hk, _⟩ := h twoF16 (Fl.ofBits 0x63d1) false (by decide) twoF16_sorted
  have failed : forSmall .f16 twoF16 (Fl.ofBits 0x63d1) false =
      .error (.jl .boundsError) := by decide
  rw [failed] at hk
  cases hk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem searchCorrectF32_refuted : ¬ SearchCorrectF32 := by
  intro h
  obtain ⟨k, hk, _⟩ := h twoF32 (Fl.ofInt 10000001) false (by decide) twoF32_sorted
  have failed : forSmall .f32 twoF32 (Fl.ofInt 10000001) false =
      .error (.jl .boundsError) := by decide
  rw [failed] at hk
  cases hk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem searchCorrectF64_refuted : ¬ SearchCorrectF64 := by
  intro h
  obtain ⟨k, hk, _⟩ := h twoF64 (Fl.ofBits 0x3ff0000000000001) false (by decide) twoF64_sorted
  have failed : forF64 twoF64 (Fl.ofBits 0x3ff0000000000001) false =
      .error (.jl .boundsError) := by decide
  rw [failed] at hk
  cases hk

open JuliaLean.Reasonable

def SearchCorrectF64Reasonable : Prop :=
  ∀ (r : SRLF64) (x : F64) (rev : Bool),
    ReasonableFl r.ref.hi → ReasonableFl r.ref.lo →
    ReasonableFl r.step.hi → ReasonableFl r.step.lo →
    ReasonableJInt r.len → ReasonableJInt r.offset → ReasonableFl x →
    Spec.validShape r.len r.offset → Sorted .f64 (srlGetF64 r) r.len rev →
    LowerBound .f64 (srlGetF64 r) r.len x rev (forF64 r x rev)

theorem searchCorrectF64Reasonable_weaken : SearchCorrectF64 → SearchCorrectF64Reasonable :=
  fun h r x rev _ _ _ _ _ _ _ => h r x rev

def SearchCorrectSmallReasonable (T : FTy) : Prop :=
  ∀ (r : IEEE.SmallRange T) (x : FV T) (rev : Bool),
    ReasonableFl r.ref → ReasonableFl r.step →
    ReasonableJInt r.len → ReasonableJInt r.offset → ReasonableFl x →
    Spec.validShape r.len r.offset → Sorted T (IEEE.get T r) r.len rev →
    LowerBound T (IEEE.get T r) r.len x rev (forSmall T r x rev)

def SearchCorrectF16Reasonable : Prop := SearchCorrectSmallReasonable .f16
def SearchCorrectF32Reasonable : Prop := SearchCorrectSmallReasonable .f32

theorem searchCorrectF16Reasonable_weaken : SearchCorrectF16 → SearchCorrectF16Reasonable :=
  fun h r x rev _ _ _ _ _ => h r x rev

theorem searchCorrectF32Reasonable_weaken : SearchCorrectF32 → SearchCorrectF32Reasonable :=
  fun h r x rev _ _ _ _ _ => h r x rev

/-- Rescale the two-element Float16 example by 2^-4. -/
private def twoF16Small : IEEE.SmallRange .f16 :=
  ⟨Fl.ofBits 0x404f400000000000, Fl.convert (Spec.literal .f16 3 160),
    Spec.i64 2, Spec.i64 1⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem searchCorrectF16Reasonable_refuted : ¬ SearchCorrectF16Reasonable := by
  intro h
  have hs : Sorted .f16 (IEEE.get .f16 twoF16Small) twoF16Small.len false := by
    refine ⟨[Fl.ofBits 0x53d0, Fl.ofBits 0x53d1], ?_, ?_⟩ <;> decide
  obtain ⟨k, hk, _⟩ := h twoF16Small (Fl.ofBits 0x53d1) false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  have failed : forSmall .f16 twoF16Small (Fl.ofBits 0x53d1) false =
      .error (.jl .boundsError) := by decide
  rw [failed] at hk
  cases hk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem searchCorrectF32Reasonable_refuted : ¬ SearchCorrectF32Reasonable := by
  intro h
  obtain ⟨k, hk, _⟩ := h twoF32 (Fl.ofInt 10000001) false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) twoF32_sorted
  have failed : forSmall .f32 twoF32 (Fl.ofInt 10000001) false =
      .error (.jl .boundsError) := by decide
  rw [failed] at hk
  cases hk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem searchCorrectF64Reasonable_refuted : ¬ SearchCorrectF64Reasonable := by
  intro h
  obtain ⟨k, hk, _⟩ := h twoF64 (Fl.ofBits 0x3ff0000000000001) false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) twoF64_sorted
  have failed : forF64 twoF64 (Fl.ofBits 0x3ff0000000000001) false =
      .error (.jl .boundsError) := by decide
  rw [failed] at hk
  cases hk

def entries : List JuliaLean.Registry.Entry := [
  { id := "gaps-sort-srl-f16", juliaFile := "base/sort.jl",
    juliaFns := ["searchsortedfirst(::StepRangeLen{Float16},::Float16)"],
    statement := "A sorted Float16 range search returns the first insertion index in the specified forward or reverse order.",
    source := "base/sort.jl:351-364,256-267; documented first-occurrence contract", status := .refuted,
    refutationEvidence := .runtime, prop := ``SearchCorrectF16,
    thm := some ``searchCorrectF16_refuted,
    rprop := some ``SearchCorrectF16Reasonable, rweaken := some ``searchCorrectF16Reasonable_weaken,
    rstatus := .refuted, rthm := some ``searchCorrectF16Reasonable_refuted,
    notes := "range(Float16(1000),step=Float16(0.3),length=2), query last(r): sorted [1000,1000.5], but the approximation selects index 3 and throws BoundsError." },
  { id := "gaps-sort-srl-f32", juliaFile := "base/sort.jl",
    juliaFns := ["searchsortedfirst(::StepRangeLen{Float32},::Float32)"],
    statement := "A sorted Float32 range search returns the first insertion index in the specified forward or reverse order.",
    source := "base/sort.jl:351-364,256-267; documented first-occurrence contract", status := .refuted,
    refutationEvidence := .runtime, prop := ``SearchCorrectF32,
    thm := some ``searchCorrectF32_refuted,
    rprop := some ``SearchCorrectF32Reasonable, rweaken := some ``searchCorrectF32Reasonable_weaken,
    rstatus := .refuted, rthm := some ``searchCorrectF32Reasonable_refuted,
    notes := "range(1f7,step=0.6f0,length=2), query last(r): sorted [10000000,10000001], but search throws BoundsError at index 3." },
  { id := "gaps-sort-srl-f64", juliaFile := "base/sort.jl",
    juliaFns := ["searchsortedfirst(::StepRangeLen{Float64},::Float64)"],
    statement := "A sorted Float64 range search returns the first insertion index in the specified forward or reverse order.",
    source := "base/sort.jl:351-364,256-267; documented first-occurrence contract", status := .refuted,
    refutationEvidence := .runtime, prop := ``SearchCorrectF64,
    thm := some ``searchCorrectF64_refuted,
    rprop := some ``SearchCorrectF64Reasonable, rweaken := some ``searchCorrectF64Reasonable_weaken,
    rstatus := .refuted, rthm := some ``searchCorrectF64Reasonable_refuted,
    notes := "range(1.0,step=1.2e-16,length=2), query nextfloat(1.0): search throws BoundsError at index 3. Sortedness and public construction are separately proved." }
]

end JuliaLean.Proofs.base.twiceprecision.gaps.SearchSorted
