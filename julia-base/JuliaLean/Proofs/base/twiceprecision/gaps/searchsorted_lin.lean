import JuliaLean.Proofs.base.twiceprecision.gaps.searchsorted
import JuliaLean.Proofs.base.twiceprecision.gaps.linrange
import JuliaLean.Reasonable

/-!
The documented lower-bound contract for sorted LinRange inputs. All three
counterexamples have three finite elements in nondecreasing order. The
arithmetic search returns the final index although the preceding element is
already equal to the query.
-/

namespace JuliaLean.Proofs.base.twiceprecision.gaps.SearchSortedLin

open JuliaLean JuliaLean.base.range JuliaLean.base.float
open JuliaLean.Promotion (Fl)
open SearchSorted (Sorted LowerBound before)

set_option exponentiation.threshold 2048
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

abbrev I64 := JInt .i64

/-- LinRange dispatch of the supplied range-search model. The first and last
methods return the stored endpoints (base/range.jl:870,879); step dispatch is
base/range.jl:740. No vector fallback is substituted for Julia's fast method.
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
def search (T : FTy) (r : LinRange.Range T) (x : FV T) (rev : Bool) : JlX I64 :=
  SearchSorted.searchFirst T
    (fun r => .ok (first_LinRange r)) (LinRange.step T)
    (fun r => .ok (last_LinRange r)) length_LinRange (LinRange.get T) r x rev

/-- Every sorted LinRange constructed successfully through the public
constructor should satisfy the full insertion-index contract for every query,
using either forward or reverse order. This includes empty ranges and queries
outside the range, and does not assume distinct indexed values. -/
def SearchCorrect (T : FTy) : Prop :=
  ∀ (render : FV T → String) (a b : FV T) (n : I64)
    (r : LinRange.Range T) (x : FV T) (rev : Bool),
    LinRange.make T render a b n = .ok r →
    Sorted T (LinRange.get T r) r.len rev →
    LowerBound T (LinRange.get T r) r.len x rev (search T r x rev)

def SearchCorrectF16 : Prop := SearchCorrect .f16

def SearchCorrectF32 : Prop := SearchCorrect .f32

def SearchCorrectF64 : Prop := SearchCorrect .f64

/-- A lower bound cannot be the third index when the second element already
compares equal to the query. This is a lemma about the independent contract,
not about the implementation's formula. -/
theorem notLowerBound_atDuplicate {T : FTy} (get : I64 → JlX (FV T))
    (n : I64) (x : FV T) (answer : JlX I64)
    (hanswer : answer = .ok (Spec.i64 3))
    (hsecond : get (Spec.i64 2) = .ok x)
    (hindex : Spec.validIndex n (Spec.i64 2))
    (hself : before T false x x = false) :
    ¬ LowerBound T get n x false answer := by
  rintro ⟨k, hk, _, _, hbefore, _⟩
  rw [hanswer] at hk
  have hk' : k = Spec.i64 3 := (Except.ok.inj hk).symm
  subst k
  have hlt : (Spec.i64 2).val < (Spec.i64 3).val := by decide
  have hbad := hbefore (Spec.i64 2) x hindex hlt hsecond
  rw [hself] at hbad
  cases hbad

/-- `LinRange(Float16(1000.5), Float16(1001), 3)`. -/
def three16 : LinRange.Range .f16 :=
  ⟨Fl.ofBits 0x63d1, Fl.ofBits 0x63d2, Spec.i64 3, Spec.i64 2⟩

/-- `LinRange(10000001f0, 10000002f0, 3)`. -/
def three32 : LinRange.Range .f32 :=
  ⟨Fl.ofInt 10000001, Fl.ofInt 10000002, Spec.i64 3, Spec.i64 2⟩

/-- `LinRange(nextfloat(1.0), nextfloat(nextfloat(1.0)), 3)`. -/
def three64 : LinRange.Range .f64 :=
  ⟨Fl.ofBits 0x3ff0000000000001, Fl.ofBits 0x3ff0000000000002,
    Spec.i64 3, Spec.i64 2⟩

theorem three16_constructed :
    LinRange.make .f16 (fun _ => "") three16.start three16.stop (Spec.i64 3) =
      .ok three16 := by decide

theorem three32_constructed :
    LinRange.make .f32 (fun _ => "") three32.start three32.stop (Spec.i64 3) =
      .ok three32 := by decide

theorem three64_constructed :
    LinRange.make .f64 (fun _ => "") three64.start three64.stop (Spec.i64 3) =
      .ok three64 := by decide

theorem three16_sorted : Sorted .f16 (LinRange.get .f16 three16) three16.len false := by
  refine ⟨[three16.start, three16.stop, three16.stop], ?_, ?_⟩ <;> decide

theorem three32_sorted : Sorted .f32 (LinRange.get .f32 three32) three32.len false := by
  refine ⟨[three32.start, three32.stop, three32.stop], ?_, ?_⟩ <;> decide

theorem three64_sorted : Sorted .f64 (LinRange.get .f64 three64) three64.len false := by
  refine ⟨[three64.start, three64.stop, three64.stop], ?_, ?_⟩ <;> decide

theorem three16_search : search .f16 three16 three16.stop false = .ok (Spec.i64 3) := by
  decide

theorem three32_search : search .f32 three32 three32.stop false = .ok (Spec.i64 3) := by
  decide

theorem three64_search : search .f64 three64 three64.stop false = .ok (Spec.i64 3) := by
  decide

theorem searchCorrectF16_refuted : ¬ SearchCorrectF16 := by
  intro h
  have hbad := h (fun _ => "") three16.start three16.stop (Spec.i64 3)
    three16 three16.stop false three16_constructed three16_sorted
  exact notLowerBound_atDuplicate (LinRange.get .f16 three16) three16.len
    three16.stop (search .f16 three16 three16.stop false) three16_search
    (by decide) (by unfold Spec.validIndex; decide) (by decide) hbad

theorem searchCorrectF32_refuted : ¬ SearchCorrectF32 := by
  intro h
  have hbad := h (fun _ => "") three32.start three32.stop (Spec.i64 3)
    three32 three32.stop false three32_constructed three32_sorted
  exact notLowerBound_atDuplicate (LinRange.get .f32 three32) three32.len
    three32.stop (search .f32 three32 three32.stop false) three32_search
    (by decide) (by unfold Spec.validIndex; decide) (by decide) hbad

theorem searchCorrectF64_refuted : ¬ SearchCorrectF64 := by
  intro h
  have hbad := h (fun _ => "") three64.start three64.stop (Spec.i64 3)
    three64 three64.stop false three64_constructed three64_sorted
  exact notLowerBound_atDuplicate (LinRange.get .f64 three64) three64.len
    three64.stop (search .f64 three64 three64.stop false) three64_search
    (by decide) (by unfold Spec.validIndex; decide) (by decide) hbad

open JuliaLean.Reasonable

def SearchCorrectReasonable (T : FTy) : Prop :=
  ∀ (render : FV T → String) (a b : FV T) (n : I64)
    (r : LinRange.Range T) (x : FV T) (rev : Bool),
    ReasonableFl a → ReasonableFl b → ReasonableJInt n → ReasonableFl x →
    LinRange.make T render a b n = .ok r →
    Sorted T (LinRange.get T r) r.len rev →
    LowerBound T (LinRange.get T r) r.len x rev (search T r x rev)

def SearchCorrectF16Reasonable : Prop := SearchCorrectReasonable .f16
def SearchCorrectF32Reasonable : Prop := SearchCorrectReasonable .f32
def SearchCorrectF64Reasonable : Prop := SearchCorrectReasonable .f64

private theorem searchCorrectReasonable_weaken (T : FTy) : SearchCorrect T → SearchCorrectReasonable T :=
  fun h render a b n r x rev _ _ _ _ => h render a b n r x rev

theorem searchCorrectF16Reasonable_weaken : SearchCorrectF16 → SearchCorrectF16Reasonable :=
  searchCorrectReasonable_weaken .f16

theorem searchCorrectF32Reasonable_weaken : SearchCorrectF32 → SearchCorrectF32Reasonable :=
  searchCorrectReasonable_weaken .f32

theorem searchCorrectF64Reasonable_weaken : SearchCorrectF64 → SearchCorrectF64Reasonable :=
  searchCorrectReasonable_weaken .f64

private def three16Small : LinRange.Range .f16 :=
  ⟨Fl.ofBits 0x53d1, Fl.ofBits 0x53d2, Spec.i64 3, Spec.i64 2⟩

theorem searchCorrectF16Reasonable_refuted : ¬ SearchCorrectF16Reasonable := by
  intro h
  have hs : Sorted .f16 (LinRange.get .f16 three16Small) three16Small.len false := by
    refine ⟨[three16Small.start, three16Small.stop, three16Small.stop], ?_, ?_⟩ <;> decide
  have hbad := h (fun _ => "") three16Small.start three16Small.stop (Spec.i64 3)
    three16Small three16Small.stop false (by decide) (by decide) (by decide) (by decide)
    (by decide) hs
  exact notLowerBound_atDuplicate (LinRange.get .f16 three16Small) three16Small.len
    three16Small.stop _ (by decide) (by decide) (by unfold Spec.validIndex; decide) (by decide) hbad

theorem searchCorrectF32Reasonable_refuted : ¬ SearchCorrectF32Reasonable := by
  intro h
  have hbad := h (fun _ => "") three32.start three32.stop (Spec.i64 3)
    three32 three32.stop false (by decide) (by decide) (by decide) (by decide)
    three32_constructed three32_sorted
  exact notLowerBound_atDuplicate (LinRange.get .f32 three32) three32.len
    three32.stop _ three32_search (by decide) (by unfold Spec.validIndex; decide) (by decide) hbad

theorem searchCorrectF64Reasonable_refuted : ¬ SearchCorrectF64Reasonable := by
  intro h
  have hbad := h (fun _ => "") three64.start three64.stop (Spec.i64 3)
    three64 three64.stop false (by decide) (by decide) (by decide) (by decide)
    three64_constructed three64_sorted
  exact notLowerBound_atDuplicate (LinRange.get .f64 three64) three64.len
    three64.stop _ three64_search (by decide) (by unfold Spec.validIndex; decide) (by decide) hbad

def entries : List JuliaLean.Registry.Entry := [
  { id := "gaps-sort-lin-f16"
    juliaFile := "base/sort.jl"
    juliaFns := ["searchsortedfirst(::LinRange{Float16}, ::Float16)"]
    statement := "For every successfully constructed sorted Float16 LinRange, searchsortedfirst returns the first insertion index in the requested order."
    source := "searchsortedfirst lower-bound contract, base/sort.jl:256-267; LinRange may contain rounded duplicate values."
    status := .refuted
    prop := ``SearchCorrectF16
    thm := some ``searchCorrectF16_refuted
    rprop := some ``SearchCorrectF16Reasonable
    rweaken := some ``searchCorrectF16Reasonable_weaken
    rstatus := .refuted
    rthm := some ``searchCorrectF16Reasonable_refuted
    notes := "LinRange(Float16(1000.5),Float16(1001),3) is sorted and has values [1000.5,1001,1001]; searching for 1001 returns 3, while the first matching index is 2."
  },
  { id := "gaps-sort-lin-f32"
    juliaFile := "base/sort.jl"
    juliaFns := ["searchsortedfirst(::LinRange{Float32}, ::Float32)"]
    statement := "For every successfully constructed sorted Float32 LinRange, searchsortedfirst returns the first insertion index in the requested order."
    source := "searchsortedfirst lower-bound contract, base/sort.jl:256-267; LinRange may contain rounded duplicate values."
    status := .refuted
    prop := ``SearchCorrectF32
    thm := some ``searchCorrectF32_refuted
    rprop := some ``SearchCorrectF32Reasonable
    rweaken := some ``searchCorrectF32Reasonable_weaken
    rstatus := .refuted
    rthm := some ``searchCorrectF32Reasonable_refuted
    notes := "LinRange(10000001f0,10000002f0,3) is sorted and has values [10000001,10000002,10000002]; searching for 10000002 returns 3 instead of 2."
  },
  { id := "gaps-sort-lin-f64"
    juliaFile := "base/sort.jl"
    juliaFns := ["searchsortedfirst(::LinRange{Float64}, ::Float64)"]
    statement := "For every successfully constructed sorted Float64 LinRange, searchsortedfirst returns the first insertion index in the requested order."
    source := "searchsortedfirst lower-bound contract, base/sort.jl:256-267; LinRange may contain rounded duplicate values."
    status := .refuted
    prop := ``SearchCorrectF64
    thm := some ``searchCorrectF64_refuted
    rprop := some ``SearchCorrectF64Reasonable
    rweaken := some ``searchCorrectF64Reasonable_weaken
    rstatus := .refuted
    rthm := some ``searchCorrectF64Reasonable_refuted
    notes := "For a=nextfloat(1.0), b=nextfloat(a), LinRange(a,b,3) is sorted with values [a,b,b]; searching for b returns 3 instead of 2."
  }
]

end JuliaLean.Proofs.base.twiceprecision.gaps.SearchSortedLin
