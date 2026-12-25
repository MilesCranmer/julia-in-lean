import JuliaLean.Rooting.Core
import JuliaLean.Reasonable

namespace JuliaLean.Rooting

open JuliaLean.Reasonable

/-- Explicit preservation covers every raw-pointer use even when a safepoint
occurs between conversion and dereference. -/
def ExplicitPreserveContract : Prop :=
  ∀ pointer : RawPointer, WellRooted (explicitlyPreserved pointer)

theorem explicitPreserveContract_proven : ExplicitPreserveContract := by
  intro pointer
  simp [WellRooted, explicitlyPreserved, WellRootedFrom, useRooted,
    requiredOwner, rootsDuring]

/-- A direct converted C-call argument is implicitly rooted for the complete
call, including the call's safepoint. -/
def ImplicitCCallContract : Prop :=
  ∀ converted : Conversion, WellRooted (implicitCCall converted)

theorem implicitCCallContract_proven : ImplicitCCallContract := by
  intro converted
  simp [WellRooted, implicitCCall, WellRootedFrom, useRooted,
    requiredOwner, rootsDuring]

/-!
`base/abstractarray.jl:1279-1283`:

```
pointer(x::AbstractArray{T}) where {T} = unsafe_convert(Ptr{T}, cconvert(Ptr{T}, x))
function pointer(x::AbstractArray{T}, i::Integer) where T
    @inline
    pointer(x) + Int(_memory_offset(x, i))::Int
end
```

The one-line fallback discards the `cconvert` result. Preserving `x` therefore
does not preserve fresh storage owned only by that result. The indexed overload
inherits the same pointer and can additionally reach safepoints while computing
`_memory_offset`.
-/

def abstractArrayPointer (input : Object) (converted : Conversion) : RawPointer :=
  unsafeConvert (cconvert input converted)

/-- Documented caller discipline preserves the array argument. The property
quantifies over the complete conversion domain, including legal conversion
methods that return fresh storage. -/
def AbstractArrayPointerRooted : Prop :=
  ∀ (input : Object) (converted : Conversion),
    WellRootedFrom [input.owner]
      [.safepoint, .dereference (abstractArrayPointer input converted)]

theorem abstractArrayPointerRooted_refuted : ¬ AbstractArrayPointerRooted := by
  intro contract
  have counterexample := contract ⟨0⟩ ⟨1⟩
  simp [WellRootedFrom, useRooted, requiredOwner, rootsDuring,
    abstractArrayPointer, unsafeConvert, cconvert] at counterexample

def AbstractArrayPointerRootedReasonable : Prop :=
  ∀ (input : Object) (converted : Conversion),
    ReasonableInt (input.owner : Int) → ReasonableInt (converted.owner : Int) →
    WellRootedFrom [input.owner]
      [.safepoint, .dereference (abstractArrayPointer input converted)]

theorem AbstractArrayPointerRootedReasonable_weaken :
    AbstractArrayPointerRooted → AbstractArrayPointerRootedReasonable :=
  fun h input converted _ _ => h input converted

theorem AbstractArrayPointerRootedReasonable_refuted :
    ¬ AbstractArrayPointerRootedReasonable := by
  intro contract
  have counterexample := contract ⟨0⟩ ⟨1⟩ (by decide) (by decide)
  simp [WellRootedFrom, useRooted, requiredOwner, rootsDuring,
    abstractArrayPointer, unsafeConvert, cconvert] at counterexample

/-!
`stdlib/LibGit2/src/blame.jl:33-49` copies a native `BlameHunk` while
`GitBlame` is preserved, returns the copy, and later executes:

```
println(io, "Original path: ", unsafe_string(blame_hunk.orig_path))
```

`BlameHunk.orig_path` is a borrowed `Cstring`; the copied Julia value has no
strong reference to the `GitBlame` whose finalizer frees that storage.
-/

def blameHunkPath (blameOwner : OwnerId) : RawPointer := ⟨blameOwner⟩

/-- A returned `BlameHunk` must keep its borrowed path owner alive until
`show` dereferences `orig_path`. -/
def BlameHunkPathRooted : Prop :=
  ∀ blameOwner : OwnerId,
    WellRooted [.safepoint, .dereference (blameHunkPath blameOwner)]

theorem blameHunkPathRooted_refuted : ¬ BlameHunkPathRooted := by
  intro contract
  have counterexample := contract 0
  simp [WellRooted, WellRootedFrom, useRooted, requiredOwner, rootsDuring,
    blameHunkPath] at counterexample

def BlameHunkPathRootedReasonable : Prop :=
  ∀ blameOwner : OwnerId, ReasonableInt (blameOwner : Int) →
    WellRooted [.safepoint, .dereference (blameHunkPath blameOwner)]

theorem BlameHunkPathRootedReasonable_weaken :
    BlameHunkPathRooted → BlameHunkPathRootedReasonable :=
  fun h blameOwner _ => h blameOwner

theorem BlameHunkPathRootedReasonable_refuted : ¬ BlameHunkPathRootedReasonable := by
  intro contract
  have counterexample := contract 0 (by decide)
  simp [WellRooted, WellRootedFrom, useRooted, requiredOwner, rootsDuring,
    blameHunkPath] at counterexample

open JuliaLean.Registry

/-- Rooting obligations and source-site results for the Base/stdlib audit. -/
def entries : List Entry := [
  { id := "rooting-explicit-preserve"
    juliaFile := "base/gcutils.jl"
    juliaFns := ["GC.@preserve", "unsafe_load", "unsafe_store!", "unsafe_copyto!"]
    statement := "Every raw-pointer use in the modeled explicit-preserve trace occurs while the storage owner is rooted, including after an intervening safepoint."
    source := "GC preservation contract; base/gcutils.jl:189-205 and doc/src/manual/calling-c-and-fortran-code.md:843-851 at f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven
    prop := ``ExplicitPreserveContract
    thm := some ``explicitPreserveContract_proven
    notes := "The trace includes conversion, a possible collection, dereference, and lexical preserve end." },
  { id := "rooting-ccall-implicit-preserve"
    juliaFile := "base/c.jl"
    juliaFns := ["ccall", "@ccall", "cconvert", "unsafe_convert"]
    statement := "Every direct converted ccall argument in the model is rooted by ccall for the complete call."
    source := "doc/src/manual/calling-c-and-fortran-code.md:245-275,843-851; ccall lowering invariant at f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .proven
    prop := ``ImplicitCCallContract
    thm := some ``implicitCCallContract_proven
    notes := "A precomputed raw pointer uses a different event and receives no implicit root." },
  { id := "rooting-abstractarray-pointer-conversion"
    juliaFile := "base/abstractarray.jl"
    juliaFns := ["pointer(::AbstractArray)", "pointer(::AbstractArray, ::Integer)"]
    statement := "Preserving an AbstractArray argument keeps the storage behind the generic pointer fallback alive across every later safepoint and dereference, including when cconvert returns fresh storage."
    source := "base/abstractarray.jl:1279-1283; doc/src/manual/calling-c-and-fortran-code.md:843-851 at f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .refuted
    prop := ``AbstractArrayPointerRooted
    thm := some ``abstractArrayPointerRooted_refuted
    rprop := some ``AbstractArrayPointerRootedReasonable
    rweaken := some ``AbstractArrayPointerRootedReasonable_weaken
    rstatus := .refuted
    rthm := some ``AbstractArrayPointerRootedReasonable_refuted
    refutationEvidence := .runtime
    issue := "#59685 duplicate; #63436 fix pending; #51764 related"
    notes := "The counterexample preserves owner 0 while cconvert returns owner 1. pointer retains only a raw address, so owner 1 is absent at the safepoint and dereference. Runtime evidence is in repro/rooting-abstractarray-pointer-conversion.jl." },
  { id := "rooting-libgit2-blame-hunk-lifetime"
    juliaFile := "stdlib/LibGit2/src/blame.jl"
    juliaFns := ["getindex(::GitBlame, ::Integer)", "show(::IO, ::BlameHunk)",
      "getindex(::GitDiff, ::Integer)", "getindex(::GitIndex, ::Integer)",
      "getindex(::GitStatus, ::Integer)"]
    statement := "Every returned LibGit2 struct keeps the native storage behind its borrowed path pointers alive until each path is copied into a Julia String."
    source := "stdlib/LibGit2/src/blame.jl:33-49, diff.jl:120-130, index.jl:205-215, status.jl:27-38, and types.jl:508-575,741-764,885-903,1196-1219 at f755f49a9e41380d7da126b3c1db9fe7f83dd027"
    status := .refuted
    prop := ``BlameHunkPathRooted
    thm := some ``blameHunkPathRooted_refuted
    rprop := some ``BlameHunkPathRootedReasonable
    rweaken := some ``BlameHunkPathRootedReasonable_weaken
    rstatus := .refuted
    rthm := some ``BlameHunkPathRootedReasonable_refuted
    refutationEvidence := .runtime
    issue := "none found"
    notes := "The indexing methods copy raw borrowed pointers out of libgit2 while preserving their native owner only for the load. The returned inline structs have no owner reference. Runtime evidence confirms corrupted paths for BlameHunk, DiffDelta/DiffFile, and StatusEntry and signal 11 for IndexEntry and StatusEntry in repro/rooting-libgit2-blame-hunk-lifetime.jl." }
]

end JuliaLean.Rooting
