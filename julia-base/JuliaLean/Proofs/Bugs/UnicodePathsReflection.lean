import JuliaLean.Core
import JuliaLean.Reasonable

/-!
# Refuted contracts: Compiler / Core / Path / Printf / Unicode / Markdown

Each section mirrors pinned Julia source (`@ f755f49a9e41380d7da126b3c1db9fe7f83dd027`) faithfully,
states a general public-API contract (`Prop`) together with its reasonable-input tier
(`PropReasonable` via `JuliaLean.Reasonable`), and proves both refutations with zero proof escapes.
-/

namespace JuliaLean.Proofs.Bugs.UnicodePathsReflection

open JuliaLean JuliaLean.Reasonable

/-! ## Bug 1: `Unicode.combining_class` excludes U+0300 (`COMBINING GRAVE ACCENT`) via off-by-one
lower bound `0x000301 ≤ uc`, breaking `Unicode.isequal_normalized` on canonically equivalent
strings containing U+0300 (e.g. `isequal_normalized("a\u0300\u0323", "a\u0323\u0300") == false`
and `isequal_normalized("à\u0323", "ạ\u0300") == false`) -/

namespace UnicodeIsequalNormalizedGrave

/-- Unicode NFD canonical decomposition for the relevant Latin / combining-mark fragment
(`utf8proc_decompose_char` with `UTF8PROC_DECOMPOSE`):
- `U+00E0` (`à`) decomposes to `[0x0061 ('a'), 0x0300 (COMBINING GRAVE ACCENT)]`
- `U+1EA1` (`ạ`) decomposes to `[0x0061 ('a'), 0x0323 (COMBINING DOT BELOW)]`
- All other modeled codepoints decompose to themselves. -/
def utf8procDecompose (cp : Nat) : List Nat :=
  if cp == 0x00E0 then [0x0061, 0x0300]
  else if cp == 0x1EA1 then [0x0061, 0x0323]
  else [cp]

/-- True Unicode Canonical Combining Class (`utf8proc_get_property(uc)->combining_class`):
- `U+0300` (`COMBINING GRAVE ACCENT`) has `ccc = 230` (Above)
- `U+0301` (`COMBINING ACUTE ACCENT`) has `ccc = 230` (Above)
- `U+0308` (`COMBINING DIAERESIS`) has `ccc = 230` (Above)
- `U+031B` (`COMBINING HORN`) has `ccc = 216` (Attached_Above_Right)
- `U+0323` (`COMBINING DOT BELOW`) has `ccc = 220` (Below)
- `U+0327` (`COMBINING CEDILLA`) has `ccc = 202` (Attached_Below)
- Base characters have `ccc = 0`. -/
def utf8procCombiningClass (cp : Nat) : Nat :=
  if cp == 0x0300 then 230
  else if cp == 0x0301 then 230
  else if cp == 0x0308 then 230
  else if cp == 0x031B then 216
  else if cp == 0x0323 then 220
  else if cp == 0x0327 then 202
  else 0

/-!
Julia source: stdlib/Unicode/src/Unicode.jl:226-228 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
combining_class(uc::Integer) =
    0x000301 ≤ uc ≤ 0x10ffff ? unsafe_load(ccall(:utf8proc_get_property, Ptr{UInt16}, (UInt32,), uc), 2) : 0x0000
combining_class(c::AbstractChar) = Base.ismalformed(c) ? 0x0000 : combining_class(UInt32(c))
```
-/
def juliaCombiningClass (uc : Nat) : Nat :=
  if 0x000301 ≤ uc ∧ uc ≤ 0x10ffff then utf8procCombiningClass uc else 0

/-- Insertion pass mirroring `stdlib/Unicode/src/Unicode.jl:308-315`:
keeps non-combining codepoints (`cc == 0`) in place and bubbles each combining mark
leftward past any adjacent element with strictly larger combining class. -/
def bubbleLeft (cc : Nat → Nat) (xs : List Nat) (x : Nat) : List Nat :=
  match xs.reverse with
  | [] => [x]
  | rev =>
    let rec go : List Nat → List Nat
      | [] => [x]
      | y :: ys =>
        if cc y ≤ cc x then (y :: ys).reverse ++ [x]
        else go ys ++ [y]
    go rev

def sortChunk (cc : Nat → Nat) (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x =>
    if cc x == 0 then acc ++ [x] else bubbleLeft cc acc x) []

/-- Exact model of `decompose_next_chars!` (`stdlib/Unicode/src/Unicode.jl:277-327`)
for `casefold=false, stripmark=false, chartransform=identity`.
```julia
        @inbounds while true
            c = chartransform(UInt32(state[1]))
            state = iterate(s, state[2])
            if c < 0x80 # fast path for common ASCII case
                n = 1 + offset
                ...
                d[n] = casefold ? ... : c
                break # ASCII characters are all zero combining class
            else
                ...
                n = _decompose_char!(c, d, offset, options) + offset
            end
            (iszero(combining_class(d[n])) || isnothing(state)) && break # non-combining
            offset = n
        end
```
Returns `(sortedChunk, remainingInput)`. -/
def decomposeNextChunk (cc : Nat → Nat) : Nat → List Nat → List Nat → (List Nat × List Nat)
  | 0, acc, rest => (sortChunk cc acc, rest)
  | _, acc, [] => (sortChunk cc acc, [])
  | fuel + 1, acc, c :: rest =>
    if c < 0x80 then
      (sortChunk cc (acc ++ [c]), rest)
    else
      let dec := utf8procDecompose c
      let acc' := acc ++ dec
      let lastCp := acc'.getLastD 0
      if cc lastCp == 0 || rest.isEmpty then
        (sortChunk cc acc', rest)
      else
        decomposeNextChunk cc fuel acc' rest

/-- Flatten all chunks emitted by `decomposeNextChunk` (equivalent to the lock-step
buffer comparison loop at `stdlib/Unicode/src/Unicode.jl:334-345` when every codepoint
decomposes to a non-empty sequence). -/
def streamChunks (cc : Nat → Nat) : Nat → List Nat → List Nat
  | 0, _ => []
  | _, [] => []
  | fuel + 1, xs =>
    let (chunk, rest) := decomposeNextChunk cc (xs.length + 1) [] xs
    chunk ++ streamChunks cc fuel rest

def juliaIsequalNormalized (s1 s2 : List Nat) : Bool :=
  streamChunks juliaCombiningClass (s1.length + 1) s1 ==
  streamChunks juliaCombiningClass (s2.length + 1) s2

/-- Reference Unicode NFD canonical normalization: decompose every codepoint and apply
the Unicode Canonical Ordering Algorithm using true `utf8procCombiningClass`. -/
def referenceNFD (s : List Nat) : List Nat :=
  sortChunk utf8procCombiningClass (s.flatMap utf8procDecompose)

/-- Public-API contract (`stdlib/Unicode/src/Unicode.jl:231-268`):
`isequal_normalized(s1, s2)` must agree with Unicode canonical equivalence
(`normalize(s1, :NFD) == normalize(s2, :NFD)`) for all valid Unicode scalar strings. -/
def IsequalNormalizedMatchesNFD : Prop :=
  ∀ (s1 s2 : List Nat),
    (∀ c ∈ s1, c ≤ 0x10ffff) →
    (∀ c ∈ s2, c ≤ 0x10ffff) →
    juliaIsequalNormalized s1 s2 = decide (referenceNFD s1 = referenceNFD s2)

/-- Reasonable-input tier: lengths and codepoints satisfy `ReasonableInt`. -/
def IsequalNormalizedMatchesNFDReasonable : Prop :=
  ∀ (s1 s2 : List Nat),
    ReasonableInt (s1.length : Int) →
    ReasonableInt (s2.length : Int) →
    (∀ c ∈ s1, c ≤ 0x10ffff ∧ ReasonableInt (c : Int)) →
    (∀ c ∈ s2, c ≤ 0x10ffff ∧ ReasonableInt (c : Int)) →
    juliaIsequalNormalized s1 s2 = decide (referenceNFD s1 = referenceNFD s2)

theorem IsequalNormalizedMatchesNFDReasonable_weaken :
    IsequalNormalizedMatchesNFD → IsequalNormalizedMatchesNFDReasonable := by
  intro h s1 s2 _ _ h1 h2
  exact h s1 s2 (fun c hc => (h1 c hc).1) (fun c hc => (h2 c hc).1)

/-- Witness 1 (decomposed): `"a\u0300\u0323"` vs `"a\u0323\u0300"`. -/
def witnessGraveDot1 : List Nat := [0x0061, 0x0300, 0x0323]
def witnessGraveDot2 : List Nat := [0x0061, 0x0323, 0x0300]

/-- Witness 2 (precomposed everyday accented Latin / Vietnamese): `"à\u0323"` vs `"ạ\u0300"`. -/
def witnessPrecomp1 : List Nat := [0x00E0, 0x0323]
def witnessPrecomp2 : List Nat := [0x1EA1, 0x0300]

theorem witness_combining_class_grave_zero :
    juliaCombiningClass 0x0300 = 0 ∧ utf8procCombiningClass 0x0300 = 230 := by
  decide +kernel

theorem witness_decomposed_ref_true :
    decide (referenceNFD witnessGraveDot1 = referenceNFD witnessGraveDot2) = true := by
  decide +kernel

theorem witness_decomposed_julia_false :
    juliaIsequalNormalized witnessGraveDot1 witnessGraveDot2 = false := by
  decide +kernel

theorem witness_precomp_ref_true :
    decide (referenceNFD witnessPrecomp1 = referenceNFD witnessPrecomp2) = true := by
  decide +kernel

theorem witness_precomp_julia_false :
    juliaIsequalNormalized witnessPrecomp1 witnessPrecomp2 = false := by
  decide +kernel

theorem IsequalNormalizedMatchesNFD_refuted : ¬ IsequalNormalizedMatchesNFD := by
  intro h
  have h1 : ∀ c ∈ witnessGraveDot1, c ≤ 0x10ffff := by
    intro c hc
    simp only [witnessGraveDot1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  have h2 : ∀ c ∈ witnessGraveDot2, c ≤ 0x10ffff := by
    intro c hc
    simp only [witnessGraveDot2, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  have heq := h witnessGraveDot1 witnessGraveDot2 h1 h2
  rw [witness_decomposed_julia_false, witness_decomposed_ref_true] at heq
  cases heq

theorem IsequalNormalizedMatchesNFDReasonable_refuted :
    ¬ IsequalNormalizedMatchesNFDReasonable := by
  intro h
  have h1 : ∀ c ∈ witnessGraveDot1, c ≤ 0x10ffff ∧ ReasonableInt (c : Int) := by
    intro c hc
    simp only [witnessGraveDot1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  have h2 : ∀ c ∈ witnessGraveDot2, c ≤ 0x10ffff ∧ ReasonableInt (c : Int) := by
    intro c hc
    simp only [witnessGraveDot2, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  have heq := h witnessGraveDot1 witnessGraveDot2 (by decide) (by decide) h1 h2
  rw [witness_decomposed_julia_false, witness_decomposed_ref_true] at heq
  cases heq

end UnicodeIsequalNormalizedGrave

/-! ## Bug 2: `merge(a::NamedTuple, b::Iterators.Zip{<:Tuple{Any,Any}})` constructs
`NamedTuple{Tuple(b.is[1])}(b.is[2])`, crashing on duplicate keys or unequal-length zipped
iterators where `merge(a::NamedTuple, itr)` succeeds -/

namespace NamedTupleMergeZip

/-- A `NamedTuple` modeled as an ordered list of `(name, value)` fields with unique names. -/
abbrev NT := List (String × Int)

def namesOf (nt : NT) : List String := nt.map Prod.fst

def hasUniqueNames : List String → Bool
  | [] => true
  | k :: ks => !(ks.contains k) && hasUniqueNames ks

/-- Update an existing key in place (preserving field order), or append if absent —
exact semantics of `merge(a::NamedTuple, itr)` (`base/namedtuple.jl:364-380`). -/
def upsertField (nt : NT) (k : String) (v : Int) : NT :=
  match nt with
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k' == k then (k, v) :: rest
    else (k', v') :: upsertField rest k v

/-- Exact model of `merge(a::NamedTuple, b::NamedTuple)` (`base/namedtuple.jl:287-300,331-340`). -/
def mergeNT (a b : NT) : NT :=
  b.foldl (fun acc kv => upsertField acc kv.1 kv.2) a

/-!
Julia source: base/namedtuple.jl:348,364-380 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
merge(a::NamedTuple, b::Iterators.Zip{<:Tuple{Any,Any}}) = merge(a, NamedTuple{Tuple(b.is[1])}(b.is[2]))
...
function merge(a::NamedTuple, itr)
    names = Symbol[]
    vals = Any[]
    inds = IdDict{Symbol,Int}()
    for (k, v) in itr
        k = k::Symbol
        oldind = get(inds, k, 0)
        if oldind > 0
            vals[oldind] = v
        else
            push!(names, k)
            push!(vals, v)
            inds[k] = length(names)
        end
    end
    merge(a, NamedTuple{(names...,)}((vals...,)))
end
```
-/

/-- Exact model of the general iterable fallback `merge(a::NamedTuple, itr)` applied to
the pair sequence produced by `zip(ks, vs)` (`List.zip ks vs`). -/
def mergeItr (a : NT) (pairs : List (String × Int)) : NT :=
  let deduped : NT := pairs.foldl (fun acc kv => upsertField acc kv.1 kv.2) []
  mergeNT a deduped

/-- Outcome of calling `merge(a::NamedTuple, zip(ks, vs))` via `base/namedtuple.jl:348`. -/
inductive MergeResult where
  | ok (nt : NT)
  | duplicateFieldError
  | lengthMismatchError
  deriving Repr, DecidableEq

/-- Exact model of `merge(a::NamedTuple, b::Iterators.Zip{<:Tuple{Any,Any}})` (`base/namedtuple.jl:348`):
`NamedTuple{Tuple(ks)}(vs)` checks duplicate field names in the type parameter `NamedTuple{names}`
and checks `length(names) == length(vals)` (matching `Core.NamedTuple` / `base/namedtuple.jl:116`). -/
def juliaMergeZip (a : NT) (ks : List String) (vs : List Int) : MergeResult :=
  if !hasUniqueNames ks then
    MergeResult.duplicateFieldError
  else if ks.length != vs.length then
    MergeResult.lengthMismatchError
  else
    MergeResult.ok (mergeNT a (List.zip ks vs))

/-- Public-API contract (`base/namedtuple.jl:355-363`):
`merge(a::NamedTuple, zip(ks, vs))` must agree with the general iterable contract
`merge(a::NamedTuple, collect(zip(ks, vs)))` for all valid `NamedTuple`s `a` and finite
key/value sequences `ks`, `vs`. -/
def MergeZipAgreesWithMergeItr : Prop :=
  ∀ (a : NT) (ks : List String) (vs : List Int),
    hasUniqueNames (namesOf a) = true →
    juliaMergeZip a ks vs = MergeResult.ok (mergeItr a (List.zip ks vs))

/-- Reasonable-input tier: all list lengths, string lengths, and integer values satisfy
`ReasonableInt`. -/
def MergeZipAgreesWithMergeItrReasonable : Prop :=
  ∀ (a : NT) (ks : List String) (vs : List Int),
    hasUniqueNames (namesOf a) = true →
    ReasonableInt (a.length : Int) →
    ReasonableInt (ks.length : Int) →
    ReasonableInt (vs.length : Int) →
    (∀ kv ∈ a, ReasonableInt (kv.1.length : Int) ∧ ReasonableInt kv.2) →
    (∀ k ∈ ks, ReasonableInt (k.length : Int)) →
    (∀ v ∈ vs, ReasonableInt v) →
    juliaMergeZip a ks vs = MergeResult.ok (mergeItr a (List.zip ks vs))

theorem MergeZipAgreesWithMergeItrReasonable_weaken :
    MergeZipAgreesWithMergeItr → MergeZipAgreesWithMergeItrReasonable := by
  intro h a ks vs hu _ _ _ _ _ _
  exact h a ks vs hu

/-- Witness 1 (duplicate keys in `zip`): `merge((a=1,), zip([:b, :b], [2, 3]))`. -/
theorem witness_duplicate_key_crash :
    juliaMergeZip [("a", 1)] ["b", "b"] [2, 3] = MergeResult.duplicateFieldError ∧
    mergeItr [("a", 1)] (List.zip ["b", "b"] [2, 3]) = [("a", 1), ("b", 3)] := by
  decide +kernel

/-- Witness 2 (unequal lengths in `zip`): `merge((a=1,), zip([:b, :c], [2]))`. -/
theorem witness_unequal_length_crash :
    juliaMergeZip [("a", 1)] ["b", "c"] [2] = MergeResult.lengthMismatchError ∧
    mergeItr [("a", 1)] (List.zip ["b", "c"] [2]) = [("a", 1), ("b", 2)] := by
  decide +kernel

theorem MergeZipAgreesWithMergeItr_refuted : ¬ MergeZipAgreesWithMergeItr := by
  intro h
  have heq := h [("a", 1)] ["b", "b"] [2, 3] (by decide)
  rw [witness_duplicate_key_crash.1, witness_duplicate_key_crash.2] at heq
  cases heq

theorem MergeZipAgreesWithMergeItrReasonable_refuted :
    ¬ MergeZipAgreesWithMergeItrReasonable := by
  intro h
  have ha : ∀ kv ∈ ([("a", 1)] : NT), ReasonableInt (kv.1.length : Int) ∧ ReasonableInt kv.2 := by
    intro kv hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    exact ⟨by decide, by decide⟩
  have hk : ∀ k ∈ (["b", "b"] : List String), ReasonableInt (k.length : Int) := by
    intro k hk'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
    rcases hk' with rfl | rfl <;> decide
  have hv : ∀ v ∈ ([2, 3] : List Int), ReasonableInt v := by
    intro v hv'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hv' with rfl | rfl <;> decide
  have heq := h [("a", 1)] ["b", "b"] [2, 3] (by decide) (by decide) (by decide) (by decide) ha hk hv
  rw [witness_duplicate_key_crash.1, witness_duplicate_key_crash.2] at heq
  cases heq

end NamedTupleMergeZip

/-! ## Bug 3: `relpath(path::AbstractString)` crashes with `MethodError` because the generic
`AbstractString` method at `base/path.jl:958-959` omits the documented default `startpath = "."` -/

namespace PathRelpathAbstractStringDefault

/-- Concrete subtype tag for an `AbstractString` argument passed to `relpath`. -/
inductive AbstractStrKind where
  | plainString (s : String)
  | subString (s : String)
  | genericAbstract (s : String)
  deriving Repr, DecidableEq

def AbstractStrKind.val : AbstractStrKind → String
  | .plainString s => s
  | .subString s => s
  | .genericAbstract s => s

inductive DispatchResult where
  | dispatched (path : String) (startpath : String)
  | methodError
  deriving Repr, DecidableEq

/-!
Julia source: base/path.jl:911-963 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
"""
    relpath(path::AbstractString, startpath::AbstractString = ".")::String
...
"""
function relpath(path::String, startpath::String = ".")
    ...
end
relpath(path::AbstractString, startpath::AbstractString) =
    relpath(String(path)::String, String(startpath)::String)

for f in (:isdirpath, :splitdir, :splitdrive, :splitext, :normpath, :abspath, :isabspath)
    @eval $f(path::AbstractString) = $f(String(path)::String)
end
```
Notice that `relpath(path::String, startpath::String = ".")` creates both 1-arg `relpath(::String)`
and 2-arg `relpath(::String, ::String)`, while line 958 defines only 2-arg
`relpath(::AbstractString, ::AbstractString)` and line 961 omits `:relpath`.
-/
def dispatchRelpath1 (p : AbstractStrKind) : DispatchResult :=
  match p with
  | .plainString s => DispatchResult.dispatched s "."
  | .subString _ => DispatchResult.methodError
  | .genericAbstract _ => DispatchResult.methodError

def dispatchRelpath2 (p startpath : AbstractStrKind) : DispatchResult :=
  DispatchResult.dispatched p.val startpath.val

/-- Public-API contract (`base/path.jl:912`):
`relpath(path::AbstractString, startpath::AbstractString = ".")` must accept any `AbstractString`
in its 1-argument form with default `startpath = "."`, dispatching identically to
`relpath(path, ".")`. -/
def RelpathOneArgMatchesTwoArgDot : Prop :=
  ∀ (p : AbstractStrKind),
    p.val ≠ "" →
    dispatchRelpath1 p = dispatchRelpath2 p (.plainString ".")

/-- Reasonable-input tier: path string length satisfies `ReasonableInt`. -/
def RelpathOneArgMatchesTwoArgDotReasonable : Prop :=
  ∀ (p : AbstractStrKind),
    p.val ≠ "" →
    ReasonableInt (p.val.length : Int) →
    dispatchRelpath1 p = dispatchRelpath2 p (.plainString ".")

theorem RelpathOneArgMatchesTwoArgDotReasonable_weaken :
    RelpathOneArgMatchesTwoArgDot → RelpathOneArgMatchesTwoArgDotReasonable := by
  intro h p hne _
  exact h p hne

/-- Concrete everyday witness: `relpath(SubString("/tmp/a", 1))` (or `relpath(strip("/tmp/a "))`). -/
def witnessSubString : AbstractStrKind := .subString "/tmp/a"

theorem witness_relpath_substring_methoderror :
    dispatchRelpath1 witnessSubString = DispatchResult.methodError ∧
    dispatchRelpath2 witnessSubString (.plainString ".") = DispatchResult.dispatched "/tmp/a" "." := by
  decide +kernel

theorem RelpathOneArgMatchesTwoArgDot_refuted : ¬ RelpathOneArgMatchesTwoArgDot := by
  intro h
  have heq := h witnessSubString (by decide)
  rw [witness_relpath_substring_methoderror.1, witness_relpath_substring_methoderror.2] at heq
  cases heq

theorem RelpathOneArgMatchesTwoArgDotReasonable_refuted :
    ¬ RelpathOneArgMatchesTwoArgDotReasonable := by
  intro h
  have heq := h witnessSubString (by decide) (by decide)
  rw [witness_relpath_substring_methoderror.1, witness_relpath_substring_methoderror.2] at heq
  cases heq

end PathRelpathAbstractStringDefault

/-! ## Bug 4: `Printf.fmt(::Spec{<:Strings})` charges 1 column for the `#` alternate flag on
non-`AbstractString`, non-`Symbol` arguments (e.g. `123`) without emitting any prefix character,
under-padding `%#Ws` / `%#-Ws` by 1 column (`@sprintf("%#5s", 123) == " 123"`, width 4 instead of 5) -/

namespace PrintfStringAlternateNonStringWidth

inductive StringArgKind where
  | abstractStr (s : String)
  | sym (s : String)
  | other (s : String)  -- e.g., Int `123` with `string(123) == "123"`
  deriving Repr, DecidableEq

def StringArgKind.text : StringArgKind → String
  | .abstractStr s => s
  | .sym s => s
  | .other s => s

structure StringSpec where
  leftalign : Bool
  hash : Bool
  width : Int
  prec : Int  -- `-1` denotes omitted precision
  deriving Repr, DecidableEq

/-!
Julia source: stdlib/Printf/src/Printf.jl:339-377 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function fmt(buf, pos, arg, spec::Spec{T}) where {T <: Strings}
    leftalign, hash, width, prec = spec.leftalign, spec.hash, spec.width, spec.precision
    str = string(arg)
    slen = textwidth(str)::Int + (hash ? arg isa AbstractString ? 2 : 1 : 0)
    op = p = prec == -1 ? slen : min(slen, prec)
    if !leftalign && width > p
        for _ = 1:(width - p)
            buf[pos] = UInt8(' ')
            pos += 1
        end
    end
    if hash
        if arg isa Symbol
            buf[pos] = UInt8(':')
            pos += 1
            p -= 1
        elseif arg isa AbstractString
            buf[pos] = UInt8('"')
            pos += 1
            p -= 1
        end
    end
    for c in str
        p -= textwidth(c)
        p < 0 && break
        pos = writechar(buf, pos, c)
    end
    if hash && arg isa AbstractString && p > 0
        buf[pos] = UInt8('"')
        pos += 1
    end
    if leftalign && width > op
        for _ = 1:(width - op)
            buf[pos] = UInt8(' ')
            pos += 1
        end
    end
    return pos
end
```
Exact model for ASCII strings (where every character has `textwidth(c) = 1` and 1 byte).
-/
def takeAsciiChars : List Char → Int → (List Char × Int)
  | [], p => ([], p)
  | c :: cs, p =>
    let p' := p - 1
    if p' < 0 then ([], p')
    else
      let (rest, pFinal) := takeAsciiChars cs p'
      (c :: rest, pFinal)

def spaces (n : Int) : List Char :=
  if n ≤ 0 then [] else List.replicate n.toNat ' '

def juliaFmtStringAscii (arg : StringArgKind) (spec : StringSpec) : String :=
  let chars := arg.text.toList
  let tw : Int := chars.length
  let isStr := match arg with | .abstractStr _ => true | _ => false
  let isSym := match arg with | .sym _ => true | _ => false
  let slen : Int := tw + (if spec.hash then (if isStr then 2 else 1) else 0)
  let op : Int := if spec.prec == -1 then slen else min slen spec.prec
  let leftPad := if !spec.leftalign && spec.width > op then spaces (spec.width - op) else []
  let (openPrefix, p1) :=
    if spec.hash then
      if isSym then ([':'], op - 1)
      else if isStr then (['"'], op - 1)
      else ([], op)
    else ([], op)
  let (body, p2) := takeAsciiChars chars p1
  let closeSuffix := if spec.hash && isStr && p2 > 0 then ['"'] else []
  let rightPad := if spec.leftalign && spec.width > op then spaces (spec.width - op) else []
  String.ofList (leftPad ++ openPrefix ++ body ++ closeSuffix ++ rightPad)

/-- Public-API contract (ISO/IEC 9899:1999 7.19.6.1 para 4, `stdlib/Printf/src/Printf.jl:984,1003`):
With omitted precision (`prec = -1`) and ASCII output, `%s` formatting with minimum field width
`width ≥ 0` must produce a string of at least `width` columns. -/
def PercentSHashRespectsMinWidth : Prop :=
  ∀ (arg : StringArgKind) (spec : StringSpec),
    spec.width ≥ 0 →
    spec.prec = -1 →
    (juliaFmtStringAscii arg spec).length ≥ spec.width.toNat

/-- Reasonable-input tier: width and string length satisfy `ReasonableInt`. -/
def PercentSHashRespectsMinWidthReasonable : Prop :=
  ∀ (arg : StringArgKind) (spec : StringSpec),
    spec.width ≥ 0 →
    spec.prec = -1 →
    ReasonableInt spec.width →
    ReasonableInt (arg.text.length : Int) →
    (juliaFmtStringAscii arg spec).length ≥ spec.width.toNat

theorem PercentSHashRespectsMinWidthReasonable_weaken :
    PercentSHashRespectsMinWidth → PercentSHashRespectsMinWidthReasonable := by
  intro h arg spec hw hp _ _
  exact h arg spec hw hp

/-- Concrete witness: `@sprintf("%#5s", 123)` returns `" 123"` (length 4 instead of 5). -/
def witnessSpecRight : StringSpec := ⟨false, true, 5, -1⟩
def witnessSpecLeft : StringSpec := ⟨true, true, 5, -1⟩
def witnessInt123 : StringArgKind := .other "123"

theorem witness_hash_5s_123 :
    juliaFmtStringAscii witnessInt123 witnessSpecRight = " 123" ∧
    juliaFmtStringAscii witnessInt123 witnessSpecLeft = "123 " := by
  decide +kernel

theorem PercentSHashRespectsMinWidth_refuted : ¬ PercentSHashRespectsMinWidth := by
  intro h
  have hlen := h witnessInt123 witnessSpecRight (by decide) rfl
  rw [witness_hash_5s_123.1] at hlen
  have h4 : (" 123" : String).length = 4 := by decide
  rw [h4] at hlen
  simp [witnessSpecRight] at hlen

theorem PercentSHashRespectsMinWidthReasonable_refuted :
    ¬ PercentSHashRespectsMinWidthReasonable := by
  intro h
  have hlen := h witnessInt123 witnessSpecRight (by decide) rfl (by decide) (by decide)
  rw [witness_hash_5s_123.1] at hlen
  have h4 : (" 123" : String).length = 4 := by decide
  rw [h4] at hlen
  simp [witnessSpecRight] at hlen

end PrintfStringAlternateNonStringWidth

/-! ## Bug 5: `Base.destructure_callex` (`@invoke` and `@invokelatest`) drops all indices after
the first in `x[i, j, ...] = v` (silently writing to `x[i]`), throws `BoundsError` on `x[] = v`,
and flattens `:tuple` literals in `x.f = (a, b)` / `x[i] = (a, b)` / `x[(a, b)]` -/

namespace ReflectionInvokeDestructureCorrupt

/-- Minimal AST model covering the expression forms handled by `Base.destructure_callex`
(`base/reflection.jl:1450-1497`): symbols, integer literals, tuples, field accesses `x.f`,
indexing `x[i...]`, and assignments `lhs = rhs`. -/
inductive MiniExpr where
  | sym (name : String)
  | lit (n : Int)
  | tuple (args : List MiniExpr)
  | dot (obj : MiniExpr) (field : MiniExpr)
  | ref (obj : MiniExpr) (idxs : List MiniExpr)
  | assign (lhs : MiniExpr) (rhs : MiniExpr)
  deriving Repr

mutual
/-- Exact node-size measure for reasonable-input bounds. -/
def MiniExpr.size : MiniExpr → Nat
  | .sym _ => 1
  | .lit _ => 1
  | .tuple args => 1 + listSize args
  | .dot o f => 1 + o.size + f.size
  | .ref o is => 1 + o.size + listSize is
  | .assign l r => 1 + l.size + r.size

def listSize : List MiniExpr → Nat
  | [] => 0
  | e :: es => e.size + listSize es
end

/-- Whether every integer literal and symbol length in `e` satisfies `ReasonableInt`. -/
def MiniExpr.reasonable : MiniExpr → Prop
  | .sym s => ReasonableInt (s.length : Int)
  | .lit n => ReasonableInt n
  | .tuple args => ReasonableInt (args.length : Int) ∧ ∀ a ∈ args, a.reasonable
  | .dot o f => o.reasonable ∧ f.reasonable
  | .ref o is => o.reasonable ∧ ReasonableInt (is.length : Int) ∧ ∀ i ∈ is, i.reasonable
  | .assign l r => l.reasonable ∧ r.reasonable

/-- Predicates identifying the valid field/indexing syntax forms documented for `@invoke` and
`@invokelatest` (`base/reflection.jl:1308-1312,1385-1389`). -/
def isFieldOrIndexForm : MiniExpr → Bool
  | .dot _ _ => true
  | .ref _ _ => true
  | .assign (.dot _ _) _ => true
  | .assign (.ref _ _) _ => true
  | _ => false

inductive DestructureResult where
  | ok (callee : String) (args : List MiniExpr)
  | boundsError
  | argError
  deriving Repr

/-!
Julia source: base/reflection.jl:1450-1497 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function destructure_callex(topmod::Module, @nospecialize(ex))
    function flatten(xs)
        out = Any[]
        for x in xs
            if isexpr(x, :tuple)
                append!(out, x.args)
            else
                push!(out, x)
            end
        end
        return out
    end
    ...
    elseif isexpr(ex, :.)   # `x.f`
        f = GlobalRef(topmod, :getproperty)
        args = flatten(ex.args)
    elseif isexpr(ex, :ref) # `x[i]`
        f = GlobalRef(topmod, :getindex)
        args = flatten(ex.args)
    elseif isexpr(ex, :(=)) # `x.f = v` or `x[i] = v`
        lhs, rhs = ex.args
        if isexpr(lhs, :.)
            f = GlobalRef(topmod, :setproperty!)
            args = flatten(Any[lhs.args..., rhs])
        elseif isexpr(lhs, :ref)
            f = GlobalRef(topmod, :setindex!)
            args = flatten(Any[lhs.args[1], rhs, lhs.args[2]])
        else
            throw(ArgumentError(...))
        end
```
-/
def flattenExprs (xs : List MiniExpr) : List MiniExpr :=
  xs.foldl (fun out x =>
    match x with
    | .tuple ts => out ++ ts
    | _ => out ++ [x]) []

def juliaDestructure (ex : MiniExpr) : DestructureResult :=
  match ex with
  | .dot obj fld => .ok "getproperty" (flattenExprs [obj, fld])
  | .ref obj idxs => .ok "getindex" (flattenExprs (obj :: idxs))
  | .assign (.dot obj fld) rhs => .ok "setproperty!" (flattenExprs [obj, fld, rhs])
  | .assign (.ref obj idxs) rhs =>
    match idxs with
    | [] => .boundsError  -- `lhs.args[2]` throws `BoundsError` on 1-element `lhs.args`
    | idx1 :: _ => .ok "setindex!" (flattenExprs [obj, rhs, idx1])
  | _ => .argError

/-- Exact Julia lowering semantics for `x.f`, `x[i...]`, `x.f = v`, and `x[i...] = v`. -/
def expectedDestructure (ex : MiniExpr) : DestructureResult :=
  match ex with
  | .dot obj fld => .ok "getproperty" [obj, fld]
  | .ref obj idxs => .ok "getindex" (obj :: idxs)
  | .assign (.dot obj fld) rhs => .ok "setproperty!" [obj, fld, rhs]
  | .assign (.ref obj idxs) rhs => .ok "setindex!" (obj :: rhs :: idxs)
  | _ => .argError

/-- Public-API contract (`base/reflection.jl:1308-1312,1385-1389`):
`destructure_callex` must lower `x.f`, `x[i...]`, `x.f = v`, and `x[i...] = v` to the exact
corresponding `getproperty`, `getindex`, `setproperty!`, and `setindex!` argument lists without
dropping indices, crashing on 0-index `x[] = v`, or splicing tuple arguments. -/
def DestructureCallexMatchesLowering : Prop :=
  ∀ (ex : MiniExpr),
    isFieldOrIndexForm ex = true →
    juliaDestructure ex = expectedDestructure ex

/-- Reasonable-input tier: AST size and all literals/symbols satisfy `ReasonableInt`. -/
def DestructureCallexMatchesLoweringReasonable : Prop :=
  ∀ (ex : MiniExpr),
    isFieldOrIndexForm ex = true →
    ReasonableInt (ex.size : Int) →
    ex.reasonable →
    juliaDestructure ex = expectedDestructure ex

theorem DestructureCallexMatchesLoweringReasonable_weaken :
    DestructureCallexMatchesLowering → DestructureCallexMatchesLoweringReasonable := by
  intro h ex hf _ _
  exact h ex hf

/-- Witness 1: `@invokelatest A[1, 2] = 99` silently drops index `2`, writing `A[1] = 99`. -/
def witnessMultidimSetindex : MiniExpr :=
  .assign (.ref (.sym "A") [.lit 1, .lit 2]) (.lit 99)

/-- Witness 2: `@invokelatest r[] = 42` crashes macro expansion with `BoundsError`. -/
def witnessZeroArgSetindex : MiniExpr :=
  .assign (.ref (.sym "r") []) (.lit 42)

/-- Witness 3: `@invokelatest b.f = (1, 2)` flattens `(1, 2)` into `setproperty!(b, :f, 1, 2)`. -/
def witnessTupleSetproperty : MiniExpr :=
  .assign (.dot (.sym "b") (.sym "f")) (.tuple [.lit 1, .lit 2])

/-- Witness 4: `@invokelatest v[1] = (10, 20)` flattens into `setindex!(v, 10, 20, 1)`. -/
def witnessTupleSetindex : MiniExpr :=
  .assign (.ref (.sym "v") [.lit 1]) (.tuple [.lit 10, .lit 20])

theorem witness_multidim_setindex_drops_index :
    juliaDestructure witnessMultidimSetindex =
      .ok "setindex!" [.sym "A", .lit 99, .lit 1] ∧
    expectedDestructure witnessMultidimSetindex =
      .ok "setindex!" [.sym "A", .lit 99, .lit 1, .lit 2] :=
  ⟨rfl, rfl⟩

theorem witness_zeroarg_setindex_boundserror :
    juliaDestructure witnessZeroArgSetindex = .boundsError ∧
    expectedDestructure witnessZeroArgSetindex = .ok "setindex!" [.sym "r", .lit 42] :=
  ⟨rfl, rfl⟩

theorem witness_tuple_setproperty_flattened :
    juliaDestructure witnessTupleSetproperty =
      .ok "setproperty!" [.sym "b", .sym "f", .lit 1, .lit 2] ∧
    expectedDestructure witnessTupleSetproperty =
      .ok "setproperty!" [.sym "b", .sym "f", .tuple [.lit 1, .lit 2]] :=
  ⟨rfl, rfl⟩

theorem witness_tuple_setindex_flattened :
    juliaDestructure witnessTupleSetindex =
      .ok "setindex!" [.sym "v", .lit 10, .lit 20, .lit 1] ∧
    expectedDestructure witnessTupleSetindex =
      .ok "setindex!" [.sym "v", .tuple [.lit 10, .lit 20], .lit 1] :=
  ⟨rfl, rfl⟩

theorem DestructureCallexMatchesLowering_refuted : ¬ DestructureCallexMatchesLowering := by
  intro h
  have heq := h witnessMultidimSetindex rfl
  rw [witness_multidim_setindex_drops_index.1, witness_multidim_setindex_drops_index.2] at heq
  cases heq

theorem DestructureCallexMatchesLoweringReasonable_refuted :
    ¬ DestructureCallexMatchesLoweringReasonable := by
  intro h
  have hsize : ReasonableInt (witnessMultidimSetindex.size : Int) := by
    have hval : witnessMultidimSetindex.size = 6 := rfl
    rw [hval]
    decide
  have hreas : witnessMultidimSetindex.reasonable := by
    simp only [witnessMultidimSetindex, MiniExpr.reasonable]
    refine ⟨⟨by decide, by decide, ?_⟩, by decide⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> simp [MiniExpr.reasonable] <;> decide
  have heq := h witnessMultidimSetindex rfl hsize hreas
  rw [witness_multidim_setindex_drops_index.1, witness_multidim_setindex_drops_index.2] at heq
  cases heq

end ReflectionInvokeDestructureCorrupt

/-! ## Bug 6: `addenv(cmd::Cmd, env::Vector{<:AbstractString})` crashes with `MethodError` on
`Vector{SubString{String}}` (e.g. `split("A=1 B=2")`) because `splitenv` only accepts `::String`,
and `addenv(cmd::Cmd, env::Dict)` rejects non-`Dict` `AbstractDict`s accepted by `setenv` -/

namespace CmdAddenvSubstringVector

/-- Concrete element/container tags matching `base/cmd.jl:324-330,364-370,385-412`. -/
inductive EnvArg where
  | vecString (entries : List String)
  | vecSubString (entries : List String)
  | plainDict (entries : List (String × String))
  | otherAbstractDict (entries : List (String × String))
  deriving Repr, DecidableEq

/-- Parse `"KEY=VAL"` on ASCII strings (`base/cmd.jl:364-370`), requiring `'='` at index ≥ 2. -/
def parseEnvEntry (e : String) : Option (String × String) :=
  let cs := e.toList
  match cs with
  | [] => none
  | c1 :: rest =>
    let rec splitAfter : List Char → List Char → Option (List Char × List Char)
      | _, [] => none
      | acc, c :: cs' =>
        if c == '=' then some (acc.reverse, cs')
        else splitAfter (c :: acc) cs'
    match splitAfter [c1] rest with
    | some (k, v) => some (String.ofList k, String.ofList v)
    | none => none

def EnvArg.toEntries : EnvArg → Option (List (String × String))
  | .vecString es | .vecSubString es => es.mapM parseEnvEntry
  | .plainDict ps | .otherAbstractDict ps => some ps

def EnvArg.len : EnvArg → Nat
  | .vecString es | .vecSubString es => es.length
  | .plainDict ps | .otherAbstractDict ps => ps.length

inductive AddenvOutcome where
  | ok (entries : List (String × String))
  | argumentError
  | methodError (detail : String)
  deriving Repr, DecidableEq

/-!
Julia source: base/cmd.jl:364-370,385-412 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function splitenv(e::String)
    i = findnext('=', e, 2)
    if i === nothing
        throw(ArgumentError("malformed environment entry"))
    end
    e[1:prevind(e, i)], e[nextind(e, i):end]
end
...
function addenv(cmd::Cmd, env::Dict; inherit::Bool = true)
    ...
end
function addenv(cmd::Cmd, env::Vector{<:AbstractString}; inherit::Bool = true)
    return addenv(cmd, Dict(k => v for (k, v) in splitenv.(env)); inherit)
end
```
When `env` is `Vector{SubString{String}}` (such as `split("A=1 B=2")`), `addenv` dispatches to
line 410 and calls `splitenv.(env)`, which throws `MethodError: no method matching
splitenv(::SubString{String})` as soon as `env` is non-empty. When `env` is a non-`Dict`
`AbstractDict` (such as `Base.ImmutableDict` or `IdDict`), `addenv` throws `MethodError`
because line 385 restricts `env::Dict` (whereas `setenv`/`byteenv` accepts `AbstractDict`).
-/
def juliaAddenv (arg : EnvArg) : AddenvOutcome :=
  match arg with
  | .vecString es =>
    match es.mapM parseEnvEntry with
    | some ps => .ok ps
    | none => .argumentError
  | .vecSubString es =>
    match es with
    | [] => .ok []
    | _ :: _ => .methodError "no method matching splitenv(::SubString{String})"
  | .plainDict ps => .ok ps
  | .otherAbstractDict _ => .methodError "no method matching addenv(::Cmd, ::AbstractDict)"

/-- Public-API contract (`base/cmd.jl:335-339,373-380,410`):
`addenv` must accept any well-formed `Vector{<:AbstractString}` of `"KEY=VAL"` entries and any
`AbstractDict` of string pairs, agreeing with its `Vector{String}` / `Dict` methods. -/
def AddenvAcceptsAbstractStringsAndDicts : Prop :=
  ∀ (arg : EnvArg) (ps : List (String × String)),
    arg.toEntries = some ps →
    juliaAddenv arg = .ok ps

/-- Reasonable-input tier: entry count and key/value string lengths satisfy `ReasonableInt`. -/
def AddenvAcceptsAbstractStringsAndDictsReasonable : Prop :=
  ∀ (arg : EnvArg) (ps : List (String × String)),
    arg.toEntries = some ps →
    ReasonableInt (arg.len : Int) →
    (∀ kv ∈ ps, ReasonableInt (kv.1.length : Int) ∧ ReasonableInt (kv.2.length : Int)) →
    juliaAddenv arg = .ok ps

theorem AddenvAcceptsAbstractStringsAndDictsReasonable_weaken :
    AddenvAcceptsAbstractStringsAndDicts → AddenvAcceptsAbstractStringsAndDictsReasonable := by
  intro h arg ps hok _ _
  exact h arg ps hok

/-- Witness 1: `addenv(\`echo hi\`, split("A=1 B=2"))` (`Vector{SubString{String}}`). -/
def witnessSplitSubStrings : EnvArg := .vecSubString ["A=1", "B=2"]

/-- Witness 2: `addenv(\`echo hi\`, Base.ImmutableDict("A" => "1"))`. -/
def witnessImmutableDict : EnvArg := .otherAbstractDict [("A", "1")]

theorem witness_addenv_substring_methoderror :
    witnessSplitSubStrings.toEntries = some [("A", "1"), ("B", "2")] ∧
    juliaAddenv witnessSplitSubStrings = .methodError "no method matching splitenv(::SubString{String})" := by
  decide +kernel

theorem witness_addenv_abstractdict_methoderror :
    witnessImmutableDict.toEntries = some [("A", "1")] ∧
    juliaAddenv witnessImmutableDict = .methodError "no method matching addenv(::Cmd, ::AbstractDict)" := by
  decide +kernel

theorem AddenvAcceptsAbstractStringsAndDicts_refuted :
    ¬ AddenvAcceptsAbstractStringsAndDicts := by
  intro h
  have heq := h witnessSplitSubStrings [("A", "1"), ("B", "2")] witness_addenv_substring_methoderror.1
  rw [witness_addenv_substring_methoderror.2] at heq
  cases heq

theorem AddenvAcceptsAbstractStringsAndDictsReasonable_refuted :
    ¬ AddenvAcceptsAbstractStringsAndDictsReasonable := by
  intro h
  have hall : ∀ kv ∈ ([("A", "1"), ("B", "2")] : List (String × String)),
      ReasonableInt (kv.1.length : Int) ∧ ReasonableInt (kv.2.length : Int) := by
    intro kv hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> exact ⟨by decide, by decide⟩
  have heq := h witnessSplitSubStrings [("A", "1"), ("B", "2")]
    witness_addenv_substring_methoderror.1 (by decide) hall
  rw [witness_addenv_substring_methoderror.2] at heq
  cases heq

end CmdAddenvSubstringVector

/-! ## Bug 7: `Markdown.wraplines` computes `most_recent_break_opportunity = lastwrap + nextbreak`
instead of `nextind(s, lastwrap) + nextbreak - 1`, crashing with `StringIndexError` whenever a
wrapped line breaks at a multi-byte Unicode whitespace (e.g. U+00A0 NBSP) followed by a word wider
than the wrap width ending in a multi-byte UTF-8 character -/

namespace MarkdownWraplinesUnicodeSpace

/-- A valid UTF-8 character with its byte length (`ncodeunits`), whitespace flag (`isspace`),
newline flag, and display width (`textwidth`). -/
structure UChar where
  nbytes : Nat
  isSpace : Bool
  isNewline : Bool
  tw : Nat
  deriving Repr, DecidableEq

def UChar.valid (c : UChar) : Prop :=
  1 ≤ c.nbytes ∧ c.nbytes ≤ 4 ∧ c.tw ≤ 2

/-- Common UTF-8 characters for concrete witnesses. -/
def chAscii (isSp isNl : Bool) : UChar := ⟨1, isSp, isNl, 1⟩
def chNbsp : UChar := ⟨2, true, false, 1⟩       -- U+00A0 NO-BREAK SPACE (2 UTF-8 bytes, isspace=true)
def chAlpha : UChar := ⟨2, false, false, 1⟩     -- U+03B1 'α' (2 UTF-8 bytes, isspace=false)

/-- Map each character in `cs` to its 1-based UTF-8 starting byte index. -/
def indexedChars (cs : List UChar) : List (Nat × UChar) :=
  let rec go (pos : Nat) : List UChar → List (Nat × UChar)
    | [] => []
    | c :: rest => (pos, c) :: go (pos + c.nbytes) rest
  go 1 cs

def totalCodeunits (cs : List UChar) : Nat :=
  cs.foldl (fun acc c => acc + c.nbytes) 0

/-- Exact `s[i]` lookup: returns `some c` iff `i` is a valid UTF-8 character start index,
and `none` (`StringIndexError`) if `i` lands inside a multi-byte character or out of bounds. -/
def charAt (ics : List (Nat × UChar)) (idx : Nat) : Option UChar :=
  match ics.find? (fun p => p.1 == idx) with
  | some p => some p.2
  | none => none

/-- Exact `nextind(s, i)` for `i = 0` (`1`) or any valid character start `i` (`i + nbytes`). -/
def nextindU (ics : List (Nat × UChar)) (idx : Nat) : Nat :=
  if idx == 0 then 1
  else match charAt ics idx with
    | some c => idx + c.nbytes
    | none => idx + 1

/-- Exact `findfirst(isspace, @view s[startIdx:end])` returning the 1-based byte offset
inside the `SubString` starting at `startIdx`, matching Julia's `SubString` indexing. -/
def findFirstSpaceOffset (ics : List (Nat × UChar)) (startIdx : Nat) : Option Nat :=
  match ics.find? (fun p => p.1 ≥ startIdx && p.2.isSpace) with
  | some p => some (p.1 - startIdx + 1)
  | none => none

inductive WrapOutcome where
  | ok
  | stringIndexError (badIdx : Nat)
  deriving Repr, DecidableEq

/-!
Julia source: stdlib/Markdown/src/render/terminal/formatting.jl:35-69 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function wraplines(content::Union{Annot, SubString{<:Annot}}, width::Integer = 80, column::Integer = 0) where { Annot <: AnnotatedString}
    s, lines = String(content), SubString{Annot}[]
    i, lastwrap, slen = firstindex(s), 0, ncodeunits(s)
    most_recent_break_opportunity = 1
    while i < slen
        if isspace(s[i]) && s[i] != '\n'
            most_recent_break_opportunity = i
        elseif s[i] == '\n'
            push!(lines, content[nextind(s, lastwrap):prevind(s, i)])
            lastwrap = i
            column = 0
        elseif column >= width && most_recent_break_opportunity > 1
            if lastwrap == most_recent_break_opportunity
                nextbreak = findfirst(isspace, @view s[nextind(s, lastwrap):end])
                if isnothing(nextbreak)
                    break
                else
                    most_recent_break_opportunity = lastwrap + nextbreak
                end
                i = most_recent_break_opportunity
            else
                i = nextind(s, most_recent_break_opportunity)
            end
            push!(lines, content[nextind(s, lastwrap):prevind(s, most_recent_break_opportunity)])
            lastwrap = most_recent_break_opportunity
            column = 0
        end
        column += textwidth(s[i])
        i = nextind(s, i)
    end
    ...
end
```
When `s[lastwrap]` is a multi-byte whitespace (e.g. `U+00A0`, 2 bytes), `nextind(s, lastwrap) =
lastwrap + 2`, so the offset `nextbreak` inside `@view s[nextind(s, lastwrap):end]` corresponds
to index `lastwrap + 2 + nextbreak - 1 = lastwrap + nextbreak + 1`. Line 52 instead computes
`lastwrap + nextbreak` (1 byte too early), so `i` lands on the trailing byte of a preceding
multi-byte character (`'α'`) and `s[i]` at line 62 crashes with `StringIndexError`.
-/
def wrapLoop (ics : List (Nat × UChar)) (slen width : Nat) :
    Nat → Nat → Nat → Nat → Nat → WrapOutcome
  | 0, _, _, _, _ => .ok
  | fuel + 1, i, lastwrap, mrbo, col =>
    if i < slen then
      match charAt ics i with
      | none => .stringIndexError i
      | some ci =>
        if ci.isSpace && !ci.isNewline then
          wrapLoop ics slen width fuel (i + ci.nbytes) lastwrap i (col + ci.tw)
        else if ci.isNewline then
          wrapLoop ics slen width fuel (i + ci.nbytes) i mrbo ci.tw
        else if col ≥ width && mrbo > 1 then
          if lastwrap == mrbo then
            let viewStart := nextindU ics lastwrap
            match findFirstSpaceOffset ics viewStart with
            | none => .ok
            | some nextbreak =>
              -- Buggy line 52: `lastwrap + nextbreak` instead of `viewStart + nextbreak - 1`
              let mrbo' := lastwrap + nextbreak
              let i' := mrbo'
              match charAt ics i' with
              | none => .stringIndexError i'
              | some ci' =>
                wrapLoop ics slen width fuel (i' + ci'.nbytes) mrbo' mrbo' ci'.tw
          else
            let i' := nextindU ics mrbo
            match charAt ics i' with
            | none => .stringIndexError i'
            | some ci' =>
              wrapLoop ics slen width fuel (i' + ci'.nbytes) mrbo mrbo ci'.tw
        else
          wrapLoop ics slen width fuel (i + ci.nbytes) lastwrap mrbo (col + ci.tw)
    else
      .ok

def juliaWraplines (cs : List UChar) (width : Nat) : WrapOutcome :=
  let ics := indexedChars cs
  let slen := totalCodeunits cs
  wrapLoop ics slen width (2 * cs.length + 4) 1 0 1 0

/-- Public-API contract (`stdlib/Markdown/src/render/terminal/formatting.jl:30-33`):
`Markdown.wraplines` must wrap any valid UTF-8 text at any positive width without crashing
with `StringIndexError`. -/
def WraplinesNoStringIndexError : Prop :=
  ∀ (cs : List UChar) (width : Nat),
    (∀ c ∈ cs, c.valid) →
    width > 0 →
    juliaWraplines cs width = .ok

/-- Reasonable-input tier: length, total codeunits, and width satisfy `ReasonableInt`. -/
def WraplinesNoStringIndexErrorReasonable : Prop :=
  ∀ (cs : List UChar) (width : Nat),
    (∀ c ∈ cs, c.valid) →
    width > 0 →
    ReasonableInt (cs.length : Int) →
    ReasonableInt (totalCodeunits cs : Int) →
    ReasonableInt (width : Int) →
    juliaWraplines cs width = .ok

theorem WraplinesNoStringIndexErrorReasonable_weaken :
    WraplinesNoStringIndexError → WraplinesNoStringIndexErrorReasonable := by
  intro h cs width hv hw _ _ _
  exact h cs width hv hw

/-- Concrete witness matching `"a\u00a0" * "x"^10 * "α y"` with `width = 8`:
bytes `[1]='a'`, `[2..3]=U+00A0`, `[4..13]="xxxxxxxxxx"`, `[14..15]='α'`, `[16]=' '`, `[17]='y'`.
`juliaWraplines` crashes with `StringIndexError` at byte index `15` (the continuation byte of `'α'`),
matching Julia's exact `StringIndexError: invalid index [15], valid nearby indices [14]=>'α', [16]=>' '`. -/
def witnessNbspAlpha : List UChar :=
  [chAscii false false, chNbsp] ++
  List.replicate 10 (chAscii false false) ++
  [chAlpha, chAscii true false, chAscii false false]

theorem witness_wraplines_crash_at_15 :
    juliaWraplines witnessNbspAlpha 8 = .stringIndexError 15 := by
  decide +kernel

theorem WraplinesNoStringIndexError_refuted : ¬ WraplinesNoStringIndexError := by
  intro h
  have hvalid : ∀ c ∈ witnessNbspAlpha, c.valid := by
    intro c hc
    simp only [witnessNbspAlpha, List.replicate, List.cons_append,
               List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide, by decide⟩
  have heq := h witnessNbspAlpha 8 hvalid (by decide)
  rw [witness_wraplines_crash_at_15] at heq
  cases heq

theorem WraplinesNoStringIndexErrorReasonable_refuted :
    ¬ WraplinesNoStringIndexErrorReasonable := by
  intro h
  have hvalid : ∀ c ∈ witnessNbspAlpha, c.valid := by
    intro c hc
    simp only [witnessNbspAlpha, List.replicate, List.cons_append,
               List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide, by decide⟩
  have heq := h witnessNbspAlpha 8 hvalid (by decide) (by decide) (by decide) (by decide)
  rw [witness_wraplines_crash_at_15] at heq
  cases heq

end MarkdownWraplinesUnicodeSpace

end JuliaLean.Proofs.Bugs.UnicodePathsReflection
