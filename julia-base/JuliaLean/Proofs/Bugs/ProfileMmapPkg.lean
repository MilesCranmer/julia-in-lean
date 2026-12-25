import JuliaLean.Core
import JuliaLean.Reasonable

/-!
# Refuted contracts: Stdlib & Runtime Core

Source-faithful Lean 4 models and formal refutations (full and reasonable-input tiers)
for ordinary everyday-input Julia stdlib & Base bugs against pinned Julia master
`f755f49a9e41380d7da126b3c1db9fe7f83dd027` (and release `1.13.2`).
-/

namespace JuliaLean.Proofs.Bugs.ProfileMmapPkg

open JuliaLean JuliaLean.Reasonable

/-! ## Bug 1: `Profile.parse_flat` and `Profile.tree!` drop the first recorded sample's
overhead (`m[leaf]` / `parent.overhead`) and `flat_count`, and `tree!` spuriously
increments `root.overhead` by 1. -/

namespace ProfileFirstSampleOverheadDropped

/-- A single CPU profile sample: non-empty list of frame IPs ordered leaf-first
(`frames[0]` is the leaf / active frame, `frames[end]` is the outermost root frame),
along with positive `threadId` and `taskId` metadata. -/
structure Sample where
  frames : List Nat
  threadId : Nat
  taskId : Nat
  deriving DecidableEq, Repr

/-- Valid sample invariants established by the Julia profiler: at least one nonzero frame IP,
and nonzero `threadId` / `taskId`. -/
def Sample.isValid (s : Sample) : Bool :=
  !s.frames.isEmpty && s.frames.all (· != 0) && s.threadId != 0 && s.taskId != 0

/-- Encode a single sample in Julia's `Profile` buffer layout:
`[leaf_ip, ..., root_ip, threadid, taskid, cpu_cycle_clock, sleep_state=1, 0, 0]`. -/
def encodeSample (cycle : Nat) (s : Sample) : List Nat :=
  s.frames ++ [s.threadId, s.taskId, cycle + 1, 1, 0, 0]

/-- Encode a sequence of samples into the flat `Profile` buffer `data`. -/
def encodeSamples (samples : List Sample) : List Nat :=
  (samples.zipIdx).foldl (fun acc (s, idx) => acc ++ encodeSample (idx + 100) s) []

/-- 1-based lookup into `data` (returns `0` if out of range; callers check bounds first). -/
def get1 (data : List Nat) (i : Nat) : Nat :=
  if i == 0 then 0 else data.getD (i - 1) 0

/-!
Julia source: stdlib/Profile/src/Profile.jl:495-503 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function is_block_end(data, i)
    i < nmeta + 1 && return false
    # 32-bit linux has been seen to have rogue NULL ips, so we use two to
    # indicate block end, where the 2nd is the actual end index.
    # and we could have (though very unlikely):
    # 1:<stack><metadata><null><null><NULL><metadata><null><null>:end
    # and we want to ignore the triple NULL (which is an ip).
    return data[i] == 0 && data[i - 1] == 0 && data[i - META_OFFSET_SLEEPSTATE] != 0
end
```
-/
def isBlockEnd (data : List Nat) (i : Nat) : Bool :=
  if i < 5 then false
  else get1 data i == 0 && get1 data (i - 1) == 0 && get1 data (i - 2) != 0

/-- Increment the counter for key `k` in an association list, preserving insertion order. -/
def incAssoc (k : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(k, 1)]
  | (x, c) :: rest => if x == k then (x, c + 1) :: rest else (x, c) :: incAssoc k rest

/-- Ensure key `k` exists in an association list (with 0 if absent). -/
def ensureAssoc (k : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(k, 0)]
  | (x, c) :: rest => if x == k then (x, c) :: rest else (x, c) :: ensureAssoc k rest

structure FlatState where
  totalshots : Nat
  leaf : Nat          -- 0 means no leaf yet; otherwise the IP of the last seen frame
  startframe : Nat
  overheads : List (Nat × Nat) -- per-IP self/overhead counts `m`
  deriving DecidableEq, Repr

/-!
Julia source: stdlib/Profile/src/Profile.jl:826-894 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function parse_flat(::Type{T}, data::Vector{UInt64}, lidict::Union{LineInfoDict, LineInfoFlatDict}, C::Bool,
                    threads::Union{Int,AbstractVector{Int}}, tasks::Union{UInt,AbstractVector{UInt}}) where {T}
    ...
    leaf = 0
    totalshots = 0
    startframe = length(data)
    skip = false
    ...
    for i in startframe:-1:1
        (startframe - 1) >= i >= (startframe - (nmeta + 1)) && continue
        ip = data[i]
        if is_block_end(data, i)
            ...
            skip = false
            totalshots += 1
            gen += 1
            if leaf != 0
                m[leaf] += 1
            end
            leaf = 0
            startframe = i
        elseif !skip
            ...
                leaf = idx
            end
        end
    end
    @assert length(lilist) == length(n) == length(m) == length(lilist_idx)
    return (lilist, n, m, totalshots, nsleeping, is_task_profile)
end
```
Notice the missing post-loop `if leaf != 0; m[leaf] += 1; end`: the chronologically first
sample (processed last as `i` descends to `1`) never has its leaf overhead credited.
-/
def parseFlatStep (data : List Nat) (st : FlatState) (i : Nat) : FlatState :=
  if i + 5 ≥ st.startframe && i + 1 ≤ st.startframe then
    st
  else if isBlockEnd data i then
    let overheads' := if st.leaf != 0 then incAssoc st.leaf st.overheads else st.overheads
    { totalshots := st.totalshots + 1
      leaf := 0
      startframe := i
      overheads := overheads' }
  else
    let ip := get1 data i
    { st with
      leaf := ip
      overheads := ensureAssoc ip st.overheads }

def parseFlatActual (data : List Nat) : FlatState :=
  let init : FlatState :=
    { totalshots := 0, leaf := 0, startframe := data.length, overheads := [] }
  let rec loop (st : FlatState) : Nat → FlatState
    | 0 => st
    | k + 1 => loop (parseFlatStep data st (k + 1)) k
  loop init data.length

def totalFlatOverhead (st : FlatState) : Nat :=
  st.overheads.foldl (fun acc (_, c) => acc + c) 0

structure TreeSummary where
  rootCount : Nat
  rootOverhead : Nat
  frameOverheadTotal : Nat
  frameFlatCountTotal : Nat
  currentDepth : Nat     -- 0 means `parent === root`; > 0 means depth of `parent` below root
  startframe : Nat
  deriving DecidableEq, Repr

/-!
Julia source: stdlib/Profile/src/Profile.jl:1159-1215 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
    for i in startframe:-1:1
        (startframe - 1) >= i >= (startframe - (nmeta + 1)) && continue
        ip = all[i]
        if is_block_end(all, i)
            ...
            let this = parent
                while this !== root
                    this.flat_count += 1
                    this = this.up
                end
            end
            parent.overhead += 1
            parent = root
            root.count += 1
            startframe = i
        elseif !skip
            ...
            parent = this
        end
    end
```
On the first `is_block_end` (when `parent === root`), `parent.overhead += 1` spuriously
increments `root.overhead`. After the loop exits at `i = 1`, `parent` points to the leaf
of the first sample, whose `overhead` and `flat_count` walk are never executed.
-/
def treeStep (data : List Nat) (st : TreeSummary) (i : Nat) : TreeSummary :=
  if i + 5 ≥ st.startframe && i + 1 ≤ st.startframe then
    st
  else if isBlockEnd data i then
    if st.currentDepth == 0 then
      { st with
        rootCount := st.rootCount + 1
        rootOverhead := st.rootOverhead + 1
        currentDepth := 0
        startframe := i }
    else
      { st with
        rootCount := st.rootCount + 1
        frameOverheadTotal := st.frameOverheadTotal + 1
        frameFlatCountTotal := st.frameFlatCountTotal + st.currentDepth
        currentDepth := 0
        startframe := i }
  else
    { st with currentDepth := st.currentDepth + 1 }

def treeActual (data : List Nat) : TreeSummary :=
  let init : TreeSummary :=
    { rootCount := 0, rootOverhead := 0, frameOverheadTotal := 0,
      frameFlatCountTotal := 0, currentDepth := 0, startframe := data.length }
  let rec loop (st : TreeSummary) : Nat → TreeSummary
    | 0 => st
    | k + 1 => loop (treeStep data st (k + 1)) k
  loop init data.length

/-- General public-API property: for every sequence of valid non-empty profile samples,
every recorded sample contributes 1 to frame overhead (so total flat overhead and total
tree frame overhead both equal `samples.length`), and the synthetic tree root has 0 overhead. -/
def ProfileOverheadConserved : Prop :=
  ∀ samples : List Sample,
    samples.all Sample.isValid = true →
    let data := encodeSamples samples
    let flat := parseFlatActual data
    let tr := treeActual data
    totalFlatOverhead flat = samples.length ∧
    tr.frameOverheadTotal = samples.length ∧
    tr.rootOverhead = 0

/-- Reasonable-input tier: sample count and every IP / metadata ID are `ReasonableInt`. -/
def ProfileOverheadConservedReasonable : Prop :=
  ∀ samples : List Sample,
    ReasonableInt (Int.ofNat samples.length) →
    samples.all (fun s =>
      s.isValid &&
      decide (ReasonableInt (Int.ofNat s.frames.length)) &&
      s.frames.all (fun ip => decide (ReasonableInt (Int.ofNat ip))) &&
      decide (ReasonableInt (Int.ofNat s.threadId)) &&
      decide (ReasonableInt (Int.ofNat s.taskId))) = true →
    let data := encodeSamples samples
    let flat := parseFlatActual data
    let tr := treeActual data
    totalFlatOverhead flat = samples.length ∧
    tr.frameOverheadTotal = samples.length ∧
    tr.rootOverhead = 0

def oneSample : List Sample :=
  [{ frames := [100, 200], threadId := 1, taskId := 1 }]

def twoSamples : List Sample :=
  [{ frames := [100], threadId := 1, taskId := 1 },
   { frames := [200], threadId := 1, taskId := 1 }]

theorem witness_one_sample_zero_overhead :
    let data := encodeSamples oneSample
    let flat := parseFlatActual data
    let tr := treeActual data
    flat.totalshots = 1 ∧
    totalFlatOverhead flat = 0 ∧
    tr.rootCount = 1 ∧
    tr.frameOverheadTotal = 0 ∧
    tr.frameFlatCountTotal = 0 ∧
    tr.rootOverhead = 1 := by
  decide

theorem witness_two_samples_drops_first :
    let data := encodeSamples twoSamples
    let flat := parseFlatActual data
    let tr := treeActual data
    flat.totalshots = 2 ∧
    totalFlatOverhead flat = 1 ∧
    tr.frameOverheadTotal = 1 ∧
    tr.rootOverhead = 1 := by
  decide

theorem control_empty_profile :
    let data := encodeSamples []
    let flat := parseFlatActual data
    let tr := treeActual data
    totalFlatOverhead flat = 0 ∧
    tr.frameOverheadTotal = 0 ∧
    tr.rootOverhead = 0 := by
  decide

theorem ProfileOverheadConservedReasonable_refuted : ¬ ProfileOverheadConservedReasonable := by
  intro h
  have hlen : ReasonableInt (Int.ofNat oneSample.length) := by decide
  have hvalid : oneSample.all (fun s =>
      s.isValid &&
      decide (ReasonableInt (Int.ofNat s.frames.length)) &&
      s.frames.all (fun ip => decide (ReasonableInt (Int.ofNat ip))) &&
      decide (ReasonableInt (Int.ofNat s.threadId)) &&
      decide (ReasonableInt (Int.ofNat s.taskId))) = true := by decide
  have hRes := h oneSample hlen hvalid
  have hW := witness_one_sample_zero_overhead
  have h0 : totalFlatOverhead (parseFlatActual (encodeSamples oneSample)) = 0 := hW.2.1
  have h1 : totalFlatOverhead (parseFlatActual (encodeSamples oneSample)) = 1 := hRes.1
  omega

theorem ProfileOverheadConserved_refuted : ¬ ProfileOverheadConserved := by
  intro h
  apply ProfileOverheadConservedReasonable_refuted
  intro samples _ hvalid
  apply h samples
  rw [List.all_eq_true] at hvalid ⊢
  intro s hs
  have hv := hvalid s hs
  simp only [Bool.and_eq_true] at hv
  exact hv.1.1.1.1

end ProfileFirstSampleOverheadDropped


/-! ## Bug 2: `Profile.print_flat` computes `wfunc = ntext - maxfunc` instead of
`ntext - maxfile` when `maxfile + maxfunc <= ntext`, causing longer function names that fit
completely in the terminal width to be aggressively truncated. -/

namespace ProfileFlatWfuncWrongSubtraction

/-!
Julia source: stdlib/Profile/src/Profile.jl:984-1004 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
    wcounts = max(6, ndigits(maximum(n)))
    wself = max(9, ndigits(maximum(m)))
    maxline = 1
    maxfile = 6
    maxfunc = 10
    for i in eachindex(lilist)
        li = lilist[i]
        maxline = max(maxline, li.line)
        maxfunc = max(maxfunc, textwidth(funcnames[i]))
        maxfile = max(maxfile, sum(textwidth, pkgnames_filenames[i][2:3]) + 1)
    end
    wline = max(5, ndigits(maxline))
    ntext = max(20, cols - wcounts - wself - wline - 3)
    maxfunc += 25 # for type signatures
    if maxfile + maxfunc <= ntext
        wfile = maxfile
        wfunc = ntext - maxfunc # take the full width (for type sig)
    else
        wfile = 2*ntext÷5
        wfunc = 3*ntext÷5
    end
```
-/
def computeNtext (cols wcounts wself wline : Int) : Int :=
  max 20 (cols - wcounts - wself - wline - 3)

def computeWfuncActual (cols wcounts wself wline maxfile rawMaxFunc : Int) : Int :=
  let ntext := computeNtext cols wcounts wself wline
  let maxfile' := max 6 maxfile
  let maxfunc := max 10 rawMaxFunc + 25
  if maxfile' + maxfunc ≤ ntext then
    ntext - maxfunc
  else
    (3 * ntext) / 5

def computeWfuncSpec (cols wcounts wself wline maxfile rawMaxFunc : Int) : Int :=
  let ntext := computeNtext cols wcounts wself wline
  let maxfile' := max 6 maxfile
  let maxfunc := max 10 rawMaxFunc + 25
  if maxfile' + maxfunc ≤ ntext then
    ntext - maxfile'
  else
    (3 * ntext) / 5

/-- General public-API property: whenever the file column plus the function column
(including the 25-column type-signature allowance) fits within `ntext`, `print_flat`
allocates at least `rawMaxFunc` columns to the function name (so it is never truncated). -/
def PrintFlatNoSpuriousFuncTruncation : Prop :=
  ∀ cols wcounts wself wline maxfile rawMaxFunc : Int,
    wcounts ≥ 6 → wself ≥ 9 → wline ≥ 5 → maxfile ≥ 1 → rawMaxFunc ≥ 1 →
    max 6 maxfile + (max 10 rawMaxFunc + 25) ≤ computeNtext cols wcounts wself wline →
    computeWfuncActual cols wcounts wself wline maxfile rawMaxFunc ≥ rawMaxFunc

/-- Reasonable-input tier: all column widths and display dimensions are `ReasonableInt`. -/
def PrintFlatNoSpuriousFuncTruncationReasonable : Prop :=
  ∀ cols wcounts wself wline maxfile rawMaxFunc : Int,
    ReasonableInt cols → ReasonableInt wcounts → ReasonableInt wself →
    ReasonableInt wline → ReasonableInt maxfile → ReasonableInt rawMaxFunc →
    wcounts ≥ 6 → wself ≥ 9 → wline ≥ 5 → maxfile ≥ 1 → rawMaxFunc ≥ 1 →
    max 6 maxfile + (max 10 rawMaxFunc + 25) ≤ computeNtext cols wcounts wself wline →
    computeWfuncActual cols wcounts wself wline maxfile rawMaxFunc ≥ rawMaxFunc

theorem witness_80col_25char_func_truncated_to_7 :
    computeNtext 80 6 9 5 = 57 ∧
    computeWfuncActual 80 6 9 5 5 25 = 7 ∧
    computeWfuncSpec 80 6 9 5 5 25 = 51 := by
  decide

theorem control_120col_short_func_fits :
    computeWfuncActual 120 6 9 5 5 10 = 62 ∧
    computeWfuncActual 120 6 9 5 5 10 ≥ 10 := by
  decide

theorem PrintFlatNoSpuriousFuncTruncationReasonable_refuted :
    ¬ PrintFlatNoSpuriousFuncTruncationReasonable := by
  intro h
  have hW := h 80 6 9 5 5 25
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hAct : computeWfuncActual 80 6 9 5 5 25 = 7 := witness_80col_25char_func_truncated_to_7.2.1
  omega

theorem PrintFlatNoSpuriousFuncTruncation_refuted :
    ¬ PrintFlatNoSpuriousFuncTruncation := by
  intro h
  apply PrintFlatNoSpuriousFuncTruncationReasonable_refuted
  intro cols wcounts wself wline maxfile rawMaxFunc _ _ _ _ _ _ hc hs hl hf hr hfit
  exact h cols wcounts wself wline maxfile rawMaxFunc hc hs hl hf hr hfit

end ProfileFlatWfuncWrongSubtraction


/-! ## Bug 3: `Profile.callers(func::Function, bt::Vector, lidict::LineInfoDict)` is missing
(only `LineInfoFlatDict` is accepted for `func::Function`), throwing `MethodError` when given
the `(data, lidict)` pair returned by `Profile.retrieve()`. -/

namespace ProfileCallersFunctionLineInfoDict

/-- First argument to `Profile.callers`: either a function name `String` or a `Function` object. -/
inductive FuncQuery where
  | name (s : String)
  | func (s : String)
  deriving DecidableEq, Repr

/-- Third argument to `Profile.callers`: either `LineInfoFlatDict` (`Dict{UInt64, StackFrame}`)
or `LineInfoDict` (`Dict{UInt64, Vector{StackFrame}}`, as returned by `Profile.retrieve()`). -/
inductive DictKind where
  | flatDict      -- LineInfoFlatDict
  | lineInfoDict  -- LineInfoDict (returned by Profile.retrieve())
  deriving DecidableEq, Repr

inductive CallersDispatchOutcome where
  | dispatched (funcName : String) (strippedAndFlattened : Bool)
  | methodError
  deriving DecidableEq, Repr

/-!
Julia source: stdlib/Profile/src/Profile.jl:679-703 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function callers(funcname::String, bt::Vector, lidict::LineInfoFlatDict; filename = nothing, linerange = nothing)
    ...
end

function callers(funcname::String, bt::Vector, lidict::LineInfoDict; kwargs...)
    # metadata is not part of the lookup dict, so it must be stripped before flattening
    bt = has_meta(bt) ? strip_meta(bt) : bt
    return callers(funcname, flatten(bt, lidict)...; kwargs...)
end
callers(funcname::String; kwargs...) = callers(funcname, retrieve()...; kwargs...)
callers(func::Function, bt::Vector, lidict::LineInfoFlatDict; kwargs...) =
    callers(string(func), bt, lidict; kwargs...)
callers(func::Function; kwargs...) = callers(string(func), retrieve()...; kwargs...)
```
Line 701 restricts `lidict::LineInfoFlatDict`, omitting `LineInfoDict` (unlike line 695 for `String`
and unlike `Profile.print` at line 278 which uses `Union{LineInfoDict, LineInfoFlatDict}`).
-/
def callers3ArgActual : FuncQuery → DictKind → CallersDispatchOutcome
  | .name s, .flatDict => .dispatched s false
  | .name s, .lineInfoDict => .dispatched s true
  | .func s, .flatDict => .dispatched s false
  | .func _, .lineInfoDict => .methodError

/-- 1-argument `Profile.callers(q)` delegates to `callers(string(q), retrieve()...)`,
which always produces `LineInfoDict` and succeeds for both `String` and `Function`. -/
def callers1ArgActual : FuncQuery → CallersDispatchOutcome
  | .name s => callers3ArgActual (.name s) .lineInfoDict
  | .func s => callers3ArgActual (.name s) .lineInfoDict

/-- General public-API property: supplying the `(data, lidict)` pair returned by
`Profile.retrieve()` (which has type `LineInfoDict`) to 3-arg `Profile.callers` succeeds
with the same dispatch target as 1-arg `Profile.callers`. -/
def CallersAcceptsRetrieveOutput : Prop :=
  ∀ q : FuncQuery,
    callers3ArgActual q .lineInfoDict = callers1ArgActual q

/-- Reasonable-input tier: restrict function-name length to `ReasonableInt`. -/
def CallersAcceptsRetrieveOutputReasonable : Prop :=
  ∀ q : FuncQuery,
    (match q with | .name s => ReasonableInt (Int.ofNat s.length)
                  | .func s => ReasonableInt (Int.ofNat s.length)) →
    callers3ArgActual q .lineInfoDict = callers1ArgActual q

theorem witness_function_with_retrieve_dict_methoderror :
    callers3ArgActual (.func "sin") .lineInfoDict = .methodError ∧
    callers1ArgActual (.func "sin") = .dispatched "sin" true := by
  decide

theorem control_string_and_flatdict_succeed :
    callers3ArgActual (.name "sin") .lineInfoDict = .dispatched "sin" true ∧
    callers3ArgActual (.func "sin") .flatDict = .dispatched "sin" false := by
  decide

theorem CallersAcceptsRetrieveOutputReasonable_refuted :
    ¬ CallersAcceptsRetrieveOutputReasonable := by
  intro h
  have hR : ReasonableInt (Int.ofNat ("sin" : String).length) := by decide
  have hEq := h (.func "sin") hR
  have hW := witness_function_with_retrieve_dict_methoderror
  rw [hW.1, hW.2] at hEq
  cases hEq

theorem CallersAcceptsRetrieveOutput_refuted :
    ¬ CallersAcceptsRetrieveOutput := by
  intro h
  apply CallersAcceptsRetrieveOutputReasonable_refuted
  intro q _
  exact h q

end ProfileCallersFunctionLineInfoDict


/-! ## Bug 4: `Mmap.mmap(io, BitArray, dims)` crashes with `BoundsError` on `chunks[end]`
whenever `prod(dims) == 0` (e.g., `dims = (0,)` or `(0, 5)`), for both read-only and
read-write streams. -/

namespace MmapBitArrayEmptyBoundsError

/-- Mirrors `Base.num_bit_chunks(n)`: number of 64-bit chunks required to store `n` bits. -/
def numBitChunks (n : Nat) : Nat :=
  (n + 63) / 64

inductive MmapBitOutcome where
  | ok (dims : List Nat)
  | boundsError (idx : Nat)
  | invalidTrailingBits
  deriving DecidableEq, Repr

/-!
Julia source: stdlib/Mmap/src/Mmap.jl:549-569 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function mmap(io::IO, ::Type{<:BitArray}, dims::NTuple{N,Integer},
              offset::Integer=position(io); grow::Bool=true, shared::Bool=true) where N
    dims = map(Int, dims)
    n = Core.checked_dims(dims...)
    nc = Base.num_bit_chunks(n)
    chunks = mmap(io, Vector{UInt64}, (nc,), offset; grow=grow, shared=shared)
    if !isreadonly(io)
        chunks[end] &= Base._msk_end(n)
    else
        if chunks[end] != chunks[end] & Base._msk_end(n)
            throw(ArgumentError("the given file does not contain a valid BitArray of size $(join(dims, 'x')) (open with \"r+\" mode to override)"))
        end
    end
    B = BitArray{N}(undef, ntuple(i->0,Val(N))...)
    B.chunks = chunks
    B.len = n
    if N != 1
        B.dims = dims
    end
    return B
end
```
When `n == 0`, `nc == 0`, so `chunks` is an empty `Vector{UInt64}`, and both branches
unconditionally index `chunks[end]` (index `0`), throwing `BoundsError(UInt64[], (0,))`.
Compare anonymous `mmap(::Type{BitArray{N}}, dims)` at lines 587-593, which explicitly guards
`n == 0 && return BitArray{N}(undef, dims)`.
-/
def mmapBitArrayActual (readonly : Bool) (dims : List Nat) (trailingBitsClean : Bool) : MmapBitOutcome :=
  let n := dims.foldl (· * ·) 1
  let nc := numBitChunks n
  if nc == 0 then
    -- `chunks[end]` evaluates `chunks[0]` on a 0-element `Vector{UInt64}` -> BoundsError
    .boundsError 0
  else if !readonly then
    .ok dims
  else if trailingBitsClean then
    .ok dims
  else
    .invalidTrailingBits

def mmapBitArraySpec (readonly : Bool) (dims : List Nat) (trailingBitsClean : Bool) : MmapBitOutcome :=
  let n := dims.foldl (· * ·) 1
  if n == 0 then
    .ok dims
  else if !readonly || trailingBitsClean then
    .ok dims
  else
    .invalidTrailingBits

/-- General public-API property: `mmap(io, BitArray, dims)` succeeds without throwing
`BoundsError` for any valid empty dimension tuple (`prod(dims) == 0`), matching both
`mmap(io, Array, dims)` and anonymous `mmap(BitArray{N}, dims)`. -/
def MmapBitArrayEmptySucceeds : Prop :=
  ∀ (readonly : Bool) (dims : List Nat),
    dims.foldl (· * ·) 1 = 0 →
    mmapBitArrayActual readonly dims true = mmapBitArraySpec readonly dims true

/-- Reasonable-input tier: rank and every dimension fit in `ReasonableInt`. -/
def MmapBitArrayEmptySucceedsReasonable : Prop :=
  ∀ (readonly : Bool) (dims : List Nat),
    ReasonableInt (Int.ofNat dims.length) →
    dims.all (fun d => decide (ReasonableInt (Int.ofNat d))) = true →
    dims.foldl (· * ·) 1 = 0 →
    mmapBitArrayActual readonly dims true = mmapBitArraySpec readonly dims true

theorem witness_empty_bitvector_rw_boundserror :
    mmapBitArrayActual false [0] true = .boundsError 0 ∧
    mmapBitArraySpec false [0] true = .ok [0] := by
  decide

theorem witness_empty_bitmatrix_ro_boundserror :
    mmapBitArrayActual true [0, 5] true = .boundsError 0 ∧
    mmapBitArraySpec true [0, 5] true = .ok [0, 5] := by
  decide

theorem control_nonempty_bitarray_succeeds :
    mmapBitArrayActual false [10] true = .ok [10] ∧
    mmapBitArrayActual true [3, 4] true = .ok [3, 4] := by
  decide

theorem MmapBitArrayEmptySucceedsReasonable_refuted :
    ¬ MmapBitArrayEmptySucceedsReasonable := by
  intro h
  have hEq := h false [0] (by decide) (by decide) (by decide)
  have hW := witness_empty_bitvector_rw_boundserror
  rw [hW.1, hW.2] at hEq
  cases hEq

theorem MmapBitArrayEmptySucceeds_refuted :
    ¬ MmapBitArrayEmptySucceeds := by
  intro h
  apply MmapBitArrayEmptySucceedsReasonable_refuted
  intro readonly dims _ _ hzero
  exact h readonly dims hzero

end MmapBitArrayEmptyBoundsError


/-! ## Bug 5: `Mmap.mmap(io, Array{T,N}, dims)` checks only `len = prod(dims) * elsize >= 0`
instead of validating each dimension `d >= 0`, so an even number of negative dimensions
(e.g. `(-2, -2)`) grows/truncates the file on disk and leaks an OS memory mapping before
`unsafe_wrap` throws `ArgumentError`. -/

namespace MmapNegativeEvenDimsGrowsFile

structure IOState where
  fileSize : Nat
  leakedMappings : Nat
  deriving DecidableEq, Repr

inductive MmapArrayOutcome where
  | ok
  | errNegativeLen
  | errNegativeOffset
  | errUnsafeWrapInvalidDims
  deriving DecidableEq, Repr

/-!
Julia source: stdlib/Mmap/src/Mmap.jl:343-350, 419-495 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function checked_bytesize(dims::Tuple, elsize::Integer)
    len = elsize
    for l in dims
        len, overflow = Base.Checked.mul_with_overflow(promote(len, l)...)
        overflow && throw(ArgumentError("requested size prod($dims) * $elsize too large, would overflow typeof(size) == $(typeof(len))"))
    end
    return len
end
...
    len = checked_bytesize(dims, Base.aligned_sizeof(T))
    len >= 0 || throw(ArgumentError("requested size must be ≥ 0, got $len"))
    len == 0 && return Array{T}(undef, dims)
    len < typemax(Int) - PAGESIZE || throw(ArgumentError(...))
    offset >= 0 || throw(ArgumentError("requested offset must be ≥ 0, got $offset"))
    ...
    check_can_grow(io, szfile, readonly, grow) && grow!(io, offset, len)
    ptr = ccall(:jl_mmap, ...)
    ...
    A = unsafe_wrap(Array, convert(Ptr{T}, UInt(ptr) + UInt(offset - offset_page)), dims)
    finalizer(A.ref.mem) do _
        ... ccall(:munmap, ...) ...
    end
    return A
```
Because `checked_bytesize` multiplies all dimensions together without checking each `l >= 0`,
an even number of negative dimensions yields `len > 0`. `mmap` therefore runs `grow!` (mutating
the on-disk file size) and `jl_mmap` before `unsafe_wrap` throws, leaking the mapping because
the `munmap` finalizer is only attached after `unsafe_wrap` returns.
-/
def checkedBytesize (dims : List Int) (elsize : Int) : Int :=
  dims.foldl (· * ·) elsize

def mmapArrayActual (st : IOState) (dims : List Int) (elsize offset : Int) (grow : Bool) :
    MmapArrayOutcome × IOState :=
  let len := checkedBytesize dims elsize
  if len < 0 then
    (.errNegativeLen, st)
  else if len == 0 then
    if dims.any (· < 0) then (.errUnsafeWrapInvalidDims, st) else (.ok, st)
  else if offset < 0 then
    (.errNegativeOffset, st)
  else
    let szfile := len.toNat + offset.toNat
    let fileSize' := if grow && szfile > st.fileSize then szfile else st.fileSize
    -- `jl_mmap` succeeds and creates a mapping before `unsafe_wrap` validates `dims`:
    if dims.any (· < 0) then
      (.errUnsafeWrapInvalidDims, { fileSize := fileSize', leakedMappings := st.leakedMappings + 1 })
    else
      -- `unsafe_wrap` succeeds and attaches the `munmap` finalizer (no leak):
      (.ok, { fileSize := fileSize', leakedMappings := st.leakedMappings })

/-- General public-API property: calling `mmap` with any negative dimension must reject
the call without growing/modifying the file on disk and without leaking an OS memory mapping. -/
def MmapNegDimsNoSideEffects : Prop :=
  ∀ (dims : List Int) (elsize : Int),
    elsize > 0 →
    dims.any (· < 0) = true →
    let (_, st') := mmapArrayActual { fileSize := 0, leakedMappings := 0 } dims elsize 0 true
    st'.fileSize = 0 ∧ st'.leakedMappings = 0

/-- Reasonable-input tier: rank, dimensions, and element size are all `ReasonableInt`. -/
def MmapNegDimsNoSideEffectsReasonable : Prop :=
  ∀ (dims : List Int) (elsize : Int),
    ReasonableInt (Int.ofNat dims.length) →
    dims.all (fun d => decide (ReasonableInt d)) = true →
    ReasonableInt elsize →
    elsize > 0 →
    dims.any (· < 0) = true →
    let (_, st') := mmapArrayActual { fileSize := 0, leakedMappings := 0 } dims elsize 0 true
    st'.fileSize = 0 ∧ st'.leakedMappings = 0

theorem witness_neg_2x2_grows_file_and_leaks :
    mmapArrayActual { fileSize := 0, leakedMappings := 0 } [-2, -2] 8 0 true =
      (.errUnsafeWrapInvalidDims, { fileSize := 32, leakedMappings := 1 }) := by
  decide

theorem control_single_neg_dim_clean :
    mmapArrayActual { fileSize := 0, leakedMappings := 0 } [-2, 3] 8 0 true =
      (.errNegativeLen, { fileSize := 0, leakedMappings := 0 }) := by
  decide

theorem MmapNegDimsNoSideEffectsReasonable_refuted :
    ¬ MmapNegDimsNoSideEffectsReasonable := by
  intro h
  have hRes := h [-2, -2] 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hW := witness_neg_2x2_grows_file_and_leaks
  rw [hW] at hRes
  exact absurd hRes.1 (by decide)

theorem MmapNegDimsNoSideEffects_refuted :
    ¬ MmapNegDimsNoSideEffects := by
  intro h
  apply MmapNegDimsNoSideEffectsReasonable_refuted
  intro dims elsize _ _ _ hels hneg
  exact h dims elsize hels hneg

end MmapNegativeEvenDimsGrowsFile


/-! ## Bug 6: `ConsoleLogger` and `SimpleLogger` check `remaining == 0 && return` instead of
`remaining <= 0 && return`, so a negative `maxlog` (e.g. `maxlog=-1`) emits the message once
instead of suppressing it (violating both the `maxlog` bound and monotonicity vs `maxlog=0`). -/

namespace LoggingNegativeMaxlogEmitsOnce

structure LoggerState where
  limit? : Option Int
  emitted : Nat
  deriving DecidableEq, Repr

/-!
Julia source: base/logging/ConsoleLogger.jl:51-52, 116-122 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
(identical logic in `SimpleLogger` at base/logging/logging.jl:693-694, 704-710)
```julia
shouldlog(logger::ConsoleLogger, level, _module, group, id) =
    @lock logger.lock get(logger.message_limits, id, 1) > 0
...
    if maxlog isa Core.BuiltinInts
        @lock logger.lock begin
            remaining = get!(logger.message_limits, id, Int(maxlog)::Int)
            remaining == 0 && return
            logger.message_limits[id] = remaining - 1
        end
    end
```
When `maxlog < 0`, `shouldlog` returns `true` on the first event (defaulting to `1 > 0`),
`remaining` is initialized to `maxlog < 0`, `remaining == 0` is `false`, `message_limits[id]`
becomes `maxlog - 1`, and the log message is emitted instead of being suppressed.
-/
def logOnceActual (maxlog : Int) (st : LoggerState) : LoggerState :=
  -- `shouldlog`: `get(logger.message_limits, id, 1) > 0`
  if st.limit?.getD 1 ≤ 0 then
    st
  else
    -- `handle_message`: `remaining = get!(logger.message_limits, id, maxlog)`
    let remaining := st.limit?.getD maxlog
    if remaining == 0 then
      { st with limit? := some remaining }
    else
      { limit? := some (remaining - 1), emitted := st.emitted + 1 }

def logNActual (n : Nat) (maxlog : Int) : Nat :=
  let rec go (st : LoggerState) : Nat → Nat
    | 0 => st.emitted
    | k + 1 => go (logOnceActual maxlog st) k
  go { limit? := none, emitted := 0 } n

/-- General public-API property: `maxlog` caps the number of emitted messages to at most
`max(0, maxlog)` (and in particular emits 0 messages whenever `maxlog ≤ 0`). -/
def MaxlogBoundRespected : Prop :=
  ∀ (n : Nat) (maxlog : Int),
    Int.ofNat (logNActual n maxlog) ≤ max 0 maxlog

/-- Reasonable-input tier: restrict event count `n` and `maxlog` to `ReasonableInt`. -/
def MaxlogBoundRespectedReasonable : Prop :=
  ∀ (n : Nat) (maxlog : Int),
    ReasonableInt (Int.ofNat n) →
    ReasonableInt maxlog →
    Int.ofNat (logNActual n maxlog) ≤ max 0 maxlog

theorem witness_maxlog_neg1_emits_once :
    logNActual 1 (-1) = 1 ∧ logNActual 3 (-1) = 1 ∧ logNActual 3 0 = 0 := by
  decide

theorem control_nonnegative_maxlog :
    logNActual 5 0 = 0 ∧ logNActual 5 1 = 1 ∧ logNActual 5 2 = 2 := by
  decide

theorem MaxlogBoundRespectedReasonable_refuted : ¬ MaxlogBoundRespectedReasonable := by
  intro h
  have hBound := h 1 (-1) (by decide) (by decide)
  have hEmit : logNActual 1 (-1) = 1 := witness_maxlog_neg1_emits_once.1
  rw [hEmit] at hBound
  exact absurd hBound (by decide)

theorem MaxlogBoundRespected_refuted : ¬ MaxlogBoundRespected := by
  intro h
  apply MaxlogBoundRespectedReasonable_refuted
  intro n maxlog _ _
  exact h n maxlog

end LoggingNegativeMaxlogEmitsOnce


/-! ## Bug 7: `Pkg.Versions.print(::IO, r::VersionRange)` with wildcard lower bound (`m == 0`)
prints `"0 -"` (missing space) followed by all three tuple components `r.upper.t` instead of
`r.upper.t[1:n]`, corrupting `VersionRange(string(r))` round-trip and silently dropping versions
such as `v"1.2.5"` from `VersionRange("* - 1.2")`. -/

namespace PkgVersionRangeWildcardPrintRoundtrip

structure VersionBound where
  t1 : Nat
  t2 : Nat
  t3 : Nat
  n  : Nat
  deriving DecidableEq, Repr

def VersionBound.isValid (b : VersionBound) : Bool :=
  b.n ≤ 3 &&
  (b.n == 0 → b.t1 == 0 && b.t2 == 0 && b.t3 == 0) &&
  (b.n == 1 → b.t2 == 0 && b.t3 == 0) &&
  (b.n == 2 → b.t3 == 0)

structure VersionRange where
  lower : VersionBound
  upper : VersionBound
  deriving DecidableEq, Repr

def VersionRange.isValid (r : VersionRange) : Bool :=
  r.lower.isValid && r.upper.isValid

/-- Mirrors `v ≲ b` (`stdlib/Pkg/src/Versions.jl:27-32`). -/
def verLeBound (v1 v2 v3 : Nat) (b : VersionBound) : Bool :=
  if b.n == 0 then true
  else if b.n == 1 then v1 ≤ b.t1
  else if b.n == 2 then v1 < b.t1 || (v1 == b.t1 && v2 ≤ b.t2)
  else v1 < b.t1 || (v1 == b.t1 && (v2 < b.t2 || (v2 == b.t2 && v3 ≤ b.t3)))

/-- Mirrors `b ≲ v` (`stdlib/Pkg/src/Versions.jl:34-39`). -/
def boundLeVer (b : VersionBound) (v1 v2 v3 : Nat) : Bool :=
  if b.n == 0 then true
  else if b.n == 1 then v1 ≥ b.t1
  else if b.n == 2 then v1 > b.t1 || (v1 == b.t1 && v2 ≥ b.t2)
  else v1 > b.t1 || (v1 == b.t1 && (v2 > b.t2 || (v2 == b.t2 && v3 ≥ b.t3)))

/-- Mirrors `v in r` (`stdlib/Pkg/src/Versions.jl:179`). -/
def inRange (v1 v2 v3 : Nat) (r : VersionRange) : Bool :=
  boundLeVer r.lower v1 v2 v3 && verLeBound v1 v2 v3 r.upper

def natToChars (n : Nat) : List Char :=
  let rec go (fuel : Nat) (k : Nat) (acc : List Char) : List Char :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      let d := Char.ofNat (48 + k % 10)
      if k < 10 then d :: acc else go fuel' (k / 10) (d :: acc)
  go (n + 1) n []

def join3Chars (b : VersionBound) : List Char :=
  natToChars b.t1 ++ ['.'] ++ natToChars b.t2 ++ ['.'] ++ natToChars b.t3

def joinPrefixChars (b : VersionBound) : List Char :=
  if b.n == 0 then ['*']
  else if b.n == 1 then natToChars b.t1
  else if b.n == 2 then natToChars b.t1 ++ ['.'] ++ natToChars b.t2
  else natToChars b.t1 ++ ['.'] ++ natToChars b.t2 ++ ['.'] ++ natToChars b.t3

/-!
Julia source: stdlib/Pkg/src/Versions.jl:159-176 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function Base.print(io::IO, r::VersionRange)
    m, n = r.lower.n, r.upper.n
    return if (m, n) == (0, 0)
        print(io, '*')
    elseif m == 0
        print(io, "0 -")
        join(io, r.upper.t, '.')
    elseif n == 0
        join(io, r.lower.t, '.')
        print(io, " - *")
    else
        join(io, r.lower.t[1:m], '.')
        if r.lower != r.upper
            print(io, " - ")
            join(io, r.upper.t[1:n], '.')
        end
    end
end
```
In the `elseif m == 0` branch, `join(io, r.upper.t, '.')` emits all three tuple components
(e.g. `1.2.0` for `VersionBound(1, 2)`), instead of `r.upper.t[1:n]` (`1.2`), and omits the
space after `-`. Reparsing via `VersionRange(string(r))` produces an upper bound with `n = 3`
(`1.2.0`) instead of `n = 2` (`1.2.*`).
-/
def printRangeActual (r : VersionRange) : List Char :=
  let m := r.lower.n
  let n := r.upper.n
  if m == 0 && n == 0 then ['*']
  else if m == 0 then ['0', ' ', '-'] ++ join3Chars r.upper
  else if n == 0 then join3Chars r.lower ++ [' ', '-', ' ', '*']
  else if r.lower == r.upper then joinPrefixChars r.lower
  else joinPrefixChars r.lower ++ [' ', '-', ' '] ++ joinPrefixChars r.upper

def dropLeadingSpaces : List Char → List Char
  | ' ' :: rest => dropLeadingSpaces rest
  | cs => cs

def trimChars (cs : List Char) : List Char :=
  (dropLeadingSpaces (dropLeadingSpaces cs).reverse).reverse

def splitOnChar (sep : Char) (cs : List Char) : List (List Char) :=
  let rec go (cur : List Char) (acc : List (List Char)) : List Char → List (List Char)
    | [] => (cur.reverse :: acc).reverse
    | c :: rest =>
      if c == sep then go [] (cur.reverse :: acc) rest
      else go (c :: cur) acc rest
  go [] [] cs

def parseNatChars (cs : List Char) : Option Nat :=
  match cs with
  | [] => none
  | _ =>
    cs.foldlM (fun acc c =>
      let code := c.toNat
      if 48 ≤ code && code ≤ 57 then some (acc * 10 + (code - 48)) else none) 0

/-- Mirrors `VersionBound(s::AbstractString)` (`stdlib/Pkg/src/Versions.jl:92-116`) for
ASCII decimal bounds and `*`. -/
def parseBoundActual (raw : List Char) : Option VersionBound :=
  let s := trimChars raw
  if s == ['*'] then some { t1 := 0, t2 := 0, t3 := 0, n := 0 }
  else
    match splitOnChar '.' s with
    | [a] => (parseNatChars a).map fun i => { t1 := i, t2 := 0, t3 := 0, n := 1 }
    | [a, b] => do
        let i ← parseNatChars a
        let j ← parseNatChars b
        pure { t1 := i, t2 := j, t3 := 0, n := 2 }
    | [a, b, c] => do
        let i ← parseNatChars a
        let j ← parseNatChars b
        let k ← parseNatChars c
        pure { t1 := i, t2 := j, t3 := k, n := 3 }
    | _ => none

/-- Mirrors `VersionRange(lo, hi)` normalization (`stdlib/Pkg/src/Versions.jl:165-171`). -/
def mkRange (lo hi : VersionBound) : VersionRange :=
  if lo.t1 == hi.t1 && lo.t2 == hi.t2 && lo.t3 == hi.t3 then
    { lower := hi, upper := hi }
  else
    { lower := lo, upper := hi }

/-- Mirrors `VersionRange(s::AbstractString)` (`stdlib/Pkg/src/Versions.jl:140-149`). -/
def parseRangeActual (s : List Char) : Option VersionRange :=
  match splitOnChar '-' s with
  | [p1] => do
      let b ← parseBoundActual p1
      pure (mkRange b b)
  | [p1, p2] => do
      let lo ← parseBoundActual p1
      let hi ← parseBoundActual p2
      pure (mkRange lo hi)
  | _ => none

/-- General public-API property: `VersionRange(string(r))` round-trips every valid
`VersionRange` while preserving exact version membership for all `VersionNumber`s. -/
def VersionRangePrintRoundtripSound : Prop :=
  ∀ (r : VersionRange) (v1 v2 v3 : Nat),
    r.isValid = true →
    match parseRangeActual (printRangeActual r) with
    | some r' => inRange v1 v2 v3 r' = inRange v1 v2 v3 r
    | none => False

/-- Reasonable-input tier: restrict all version components to `ReasonableInt`. -/
def VersionRangePrintRoundtripSoundReasonable : Prop :=
  ∀ (r : VersionRange) (v1 v2 v3 : Nat),
    r.isValid = true →
    ReasonableInt (Int.ofNat r.lower.t1) → ReasonableInt (Int.ofNat r.lower.t2) →
    ReasonableInt (Int.ofNat r.lower.t3) → ReasonableInt (Int.ofNat r.upper.t1) →
    ReasonableInt (Int.ofNat r.upper.t2) → ReasonableInt (Int.ofNat r.upper.t3) →
    ReasonableInt (Int.ofNat v1) → ReasonableInt (Int.ofNat v2) → ReasonableInt (Int.ofNat v3) →
    match parseRangeActual (printRangeActual r) with
    | some r' => inRange v1 v2 v3 r' = inRange v1 v2 v3 r
    | none => False

def rangeWildcardTo12 : VersionRange :=
  { lower := { t1 := 0, t2 := 0, t3 := 0, n := 0 },
    upper := { t1 := 1, t2 := 2, t3 := 0, n := 2 } }

theorem witness_wildcard_1_2_drops_1_2_5 :
    printRangeActual rangeWildcardTo12 = ['0', ' ', '-', '1', '.', '2', '.', '0'] ∧
    parseRangeActual (printRangeActual rangeWildcardTo12) =
      some { lower := { t1 := 0, t2 := 0, t3 := 0, n := 1 },
             upper := { t1 := 1, t2 := 2, t3 := 0, n := 3 } } ∧
    inRange 1 2 5 rangeWildcardTo12 = true ∧
    inRange 1 2 5 { lower := { t1 := 0, t2 := 0, t3 := 0, n := 1 },
                    upper := { t1 := 1, t2 := 2, t3 := 0, n := 3 } } = false := by
  decide

theorem control_explicit_lower_0_5_to_1_2_roundtrips :
    let r : VersionRange :=
      { lower := { t1 := 0, t2 := 5, t3 := 0, n := 2 },
        upper := { t1 := 1, t2 := 2, t3 := 0, n := 2 } }
    printRangeActual r = ['0', '.', '5', ' ', '-', ' ', '1', '.', '2'] ∧
    parseRangeActual (printRangeActual r) = some r ∧
    inRange 1 2 5 r = true := by
  decide

theorem VersionRangePrintRoundtripSoundReasonable_refuted :
    ¬ VersionRangePrintRoundtripSoundReasonable := by
  intro h
  have hRes := h rangeWildcardTo12 1 2 5
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hW := witness_wildcard_1_2_drops_1_2_5
  rw [hW.2.1] at hRes
  simp only [hW.2.2.1, hW.2.2.2] at hRes
  cases hRes

theorem VersionRangePrintRoundtripSound_refuted :
    ¬ VersionRangePrintRoundtripSound := by
  intro h
  apply VersionRangePrintRoundtripSoundReasonable_refuted
  intro r v1 v2 v3 hval _ _ _ _ _ _ _ _ _
  exact h r v1 v2 v3 hval

end PkgVersionRangeWildcardPrintRoundtrip


/-! ## Bug 8: `Pkg.Types.semver_spec(s; throw=false)` still throws `InexactError` / `ErrorException`
on matched-but-invalid specs such as `"< 0"`, `"< 0.0"`, `"< 0.0.0"`, `"0.0.0"`, and `"9999999999"`,
and `semver_spec("< 0")` / `semver_spec("< 0.0")` crash with internal `InexactError(:trunc, (UInt32, -1))`. -/

namespace PkgSemverSpecNoThrowThrows

/-- Parsed single clause matched (or unmatched) by `ver_regs` in `Pkg.Versions.semver_spec`. -/
inductive SemverClause where
  | semver (nSig : Nat) (major minor patch : Nat)
  | ltIneq (nSig : Nat) (major minor patch : Nat)
  | unmatched
  deriving DecidableEq, Repr

inductive SemverOutcome where
  | ok (hi1 hi2 hi3 hiN : Nat)
  | returnedNothing
  | threwError (msg : String)
  | threwInexact (val : Int)
  deriving DecidableEq, Repr

def u32Max : Int := 4294967295

def toUInt32Checked (x : Int) : Except Int Nat :=
  if 0 ≤ x && x ≤ u32Max then .ok x.toNat else .error x

/-!
Julia source: stdlib/Pkg/src/Versions.jl:335-426 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function semver_spec(s::String; throw = true)
    ranges = VersionRange[]
    for ver in strip.(split(strip(s), ','))
        range = nothing
        found_match = false
        for (ver_reg, f) in ver_regs
            if occursin(ver_reg, ver)
                range = f(match(ver_reg, ver))
                found_match = true
                break
            end
        end
        if !found_match
            if throw
                error("invalid version specifier: \"$s\"")
            else
                return nothing
            end
        end
        push!(ranges, range)
    end
    return VersionSpec(ranges)
end
...
function inequality_interval(m::RegexMatch)
    ...
    if n_significant == 3 && major == 0 && minor == 0 && patch == 0
        error("invalid version: 0.0.0")
    end
    v = VersionBound(major, minor, patch)
    if occursin(r"^<\s*$", typ)
        nil = VersionBound(0, 0, 0)
        if v[3] == 0
            if v[2] == 0
                v1 = VersionBound(v[1] - 1)
            else
                v1 = VersionBound(v[1], v[2] - 1)
            end
        else
            v1 = VersionBound(v[1], v[2], v[3] - 1)
        end
        return VersionRange(nil, v1)
```
`semver_spec` checks `throw` only when `!found_match`; exceptions raised inside
`semver_interval` / `inequality_interval` / `VersionBound` propagate even when `throw=false`.
In addition, `inequality_interval` only guards `n_significant == 3` for `0.0.0`, so `< 0`
(`n_significant == 1`) and `< 0.0` (`n_significant == 2`) compute `v[1] - 1 = -1` and throw
`InexactError(:trunc, (UInt32, -1))`.
-/
def semverSpecActual (c : SemverClause) (doThrow : Bool) : SemverOutcome :=
  match c with
  | .unmatched =>
      if doThrow then .threwError "invalid version specifier" else .returnedNothing
  | .semver nSig major minor patch =>
      let m' := if nSig < 2 then 0 else minor
      let p' := if nSig < 3 then 0 else patch
      if nSig == 3 && major == 0 && m' == 0 && p' == 0 then
        .threwError "invalid version: \"0.0.0\""
      else
        match toUInt32Checked major, toUInt32Checked m', toUInt32Checked p' with
        | .error e, _, _ => .threwInexact e
        | _, .error e, _ => .threwInexact e
        | _, _, .error e => .threwInexact e
        | .ok v1, .ok v2, .ok v3 =>
            if v1 != 0 then .ok v1 0 0 1
            else if v2 != 0 then .ok v1 v2 0 2
            else if nSig == 1 then .ok 0 0 0 1
            else if nSig == 2 then .ok 0 0 0 2
            else .ok 0 0 v3 3
  | .ltIneq nSig major minor patch =>
      let m' := if nSig < 2 then 0 else minor
      let p' := if nSig < 3 then 0 else patch
      if nSig == 3 && major == 0 && m' == 0 && p' == 0 then
        .threwError "invalid version: 0.0.0"
      else
        match toUInt32Checked major, toUInt32Checked m', toUInt32Checked p' with
        | .error e, _, _ => .threwInexact e
        | _, .error e, _ => .threwInexact e
        | _, _, .error e => .threwInexact e
        | .ok v1, .ok v2, .ok v3 =>
            if v3 == 0 then
              if v2 == 0 then
                match toUInt32Checked ((Int.ofNat v1) - 1) with
                | .error e => .threwInexact e
                | .ok u1 => .ok u1 0 0 1
              else
                match toUInt32Checked ((Int.ofNat v2) - 1) with
                | .error e => .threwInexact e
                | .ok u2 => .ok v1 u2 0 2
            else
              .ok v1 v2 (v3 - 1) 3

def didNotThrow : SemverOutcome → Bool
  | .ok _ _ _ _ => true
  | .returnedNothing => true
  | .threwError _ => false
  | .threwInexact _ => false

/-- General public-API property: `semver_spec(s; throw=false)` never throws an exception
for any input clause (it returns either a parsed `VersionSpec` or `nothing`). -/
def SemverSpecNoThrowNeverThrows : Prop :=
  ∀ c : SemverClause, didNotThrow (semverSpecActual c false) = true

/-- Reasonable-input tier: restrict all version numbers to `ReasonableInt`. -/
def SemverSpecNoThrowNeverThrowsReasonable : Prop :=
  ∀ c : SemverClause,
    (match c with
     | .unmatched => True
     | .semver nSig maj min pat =>
         ReasonableInt (Int.ofNat nSig) ∧ ReasonableInt (Int.ofNat maj) ∧
         ReasonableInt (Int.ofNat min) ∧ ReasonableInt (Int.ofNat pat)
     | .ltIneq nSig maj min pat =>
         ReasonableInt (Int.ofNat nSig) ∧ ReasonableInt (Int.ofNat maj) ∧
         ReasonableInt (Int.ofNat min) ∧ ReasonableInt (Int.ofNat pat)) →
    didNotThrow (semverSpecActual c false) = true

theorem witness_lt_zero_throws_inexact_even_nothrow :
    semverSpecActual (.ltIneq 1 0 0 0) false = .threwInexact (-1) ∧
    semverSpecActual (.ltIneq 2 0 0 0) false = .threwInexact (-1) := by
  decide

theorem witness_0_0_0_throws_error_even_nothrow :
    semverSpecActual (.semver 3 0 0 0) false = .threwError "invalid version: \"0.0.0\"" ∧
    semverSpecActual (.ltIneq 3 0 0 0) false = .threwError "invalid version: 0.0.0" := by
  decide

theorem control_unmatched_and_valid_lt :
    semverSpecActual .unmatched false = .returnedNothing ∧
    semverSpecActual (.ltIneq 2 1 0 0) false = .ok 0 0 0 1 := by
  decide

theorem SemverSpecNoThrowNeverThrowsReasonable_refuted :
    ¬ SemverSpecNoThrowNeverThrowsReasonable := by
  intro h
  have hRes := h (.ltIneq 1 0 0 0) ⟨by decide, by decide, by decide, by decide⟩
  have hW : semverSpecActual (.ltIneq 1 0 0 0) false = .threwInexact (-1) :=
    witness_lt_zero_throws_inexact_even_nothrow.1
  rw [hW] at hRes
  cases hRes

theorem SemverSpecNoThrowNeverThrows_refuted :
    ¬ SemverSpecNoThrowNeverThrows := by
  intro h
  apply SemverSpecNoThrowNeverThrowsReasonable_refuted
  intro c _
  exact h c

end PkgSemverSpecNoThrowThrows


/-! ## Bug 9: `SHA.digest!(::SHAKE_128_CTX)` / `SHA.digest!(::SHAKE_256_CTX)` inherits
`digest!(::SHA3_CTX)` and silently hashes with SHA-3's `0x06`/`0x86` domain-separation byte
instead of FIPS 202 SHAKE's `0x1f`/`0x9f`; additionally, 3-arg `digest!(ctx::SHAKE, d, p)`
forgets `ctx.used = true` when `d <= blocklen(T)`. -/

namespace ShaShakeDigestWrongDomainPadding

inductive ShakeKind where
  | shake128
  | shake256
  deriving DecidableEq, Repr

/-- Block length (Keccak rate in bytes): `200 - 2 * digestlen` (`stdlib/SHA/src/shake.jl:16-19`). -/
def blockLen : ShakeKind → Nat
  | .shake128 => 168
  | .shake256 => 136

/-- Domain-separation padding byte written at `buffer[usedspace + 1]` (or `buffer[end]`
when `usedspace == blocklen - 1`) for a given domain separator byte `dom` (`0x06` for SHA-3,
`0x1f` for SHAKE). Mirrors `sha3.jl:55-68` and `shake.jl:54-66`. -/
def domainPadByte (rate : Nat) (dom : UInt8) (bytecount : Nat) : UInt8 :=
  let usedspace := bytecount % rate
  if usedspace < rate - 1 then dom else dom ||| 0x80

/-!
Julia source: stdlib/SHA/src/shake.jl:1, 53-86 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
abstract type SHAKE <: SHA3_CTX end
...
function digest!(context::T,d::UInt,p::Ptr{UInt8}) where {T<:SHAKE}
    usedspace = context.bytecount % blocklen(T)
    if usedspace < blocklen(T) - 1
        context.buffer[usedspace+1] = 0x1f
        context.buffer[usedspace+2:end-1] .= 0x00
        context.buffer[end] = 0x80
    else
        context.buffer[end] = 0x9f
    end
    transform!(context)
    if d <= blocklen(T)
        for i = 1:d
            unsafe_store!(p,reinterpret(UInt8, context.state)[i],i)
        end
        return
    else
        for i = 1:blocklen(T)
            unsafe_store!(p,reinterpret(UInt8, context.state)[i],i)
        end
        context.used = true
        p+=blocklen(T)
        next_d_len = UInt(d - blocklen(T))
        digest!(context, next_d_len, p)
        return
    end
end
```
And Julia source: stdlib/SHA/src/sha3.jl:53-77 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function digest!(context::T) where {T<:SHA3_CTX}
    if !context.used
        usedspace = context.bytecount % blocklen(T)
        if usedspace < blocklen(T) - 1
            context.buffer[usedspace+1] = 0x06
            context.buffer[usedspace+2:end-1] .= 0x00
            context.buffer[end] = 0x80
        else
            context.buffer[end] = 0x86
        end
        transform!(context)
        context.used = true
    end
    return reinterpret(UInt8, context.state)[1:digestlen(T)]
end
```
Because `SHAKE <: SHA3_CTX` and `shake.jl` defines no 1-argument `digest!(::SHAKE)`, calling
`digest!(ctx)` on `SHAKE_128_CTX` or `SHAKE_256_CTX` dispatches to `digest!(::SHA3_CTX)` and
pads with `0x06`/`0x86` instead of FIPS 202 SHAKE's `0x1f`/`0x9f`. Meanwhile, 3-argument
`digest!(ctx::SHAKE, d, p)` omits `context.used = true` in the `d <= blocklen(T)` branch.
-/
def digest1ArgPadByteActual (k : ShakeKind) (bytecount : Nat) : UInt8 :=
  domainPadByte (blockLen k) 0x06 bytecount

def shakeFips202PadByteSpec (k : ShakeKind) (bytecount : Nat) : UInt8 :=
  domainPadByte (blockLen k) 0x1f bytecount

def digest3ArgMarksUsedActual (k : ShakeKind) (d : Nat) : Bool :=
  if d ≤ blockLen k then false else true

/-- General public-API property: 1-argument `digest!(ctx)` on `SHAKE_128_CTX` / `SHAKE_256_CTX`
uses FIPS 202 SHAKE domain padding (`0x1f`/`0x9f`), and 3-argument `digest!(ctx, d, p)` always
marks `ctx.used = true` upon finalization. -/
def ShakeDigestFips202AndFinalizes : Prop :=
  ∀ (k : ShakeKind) (bytecount d : Nat),
    d ≥ 1 →
    digest1ArgPadByteActual k bytecount = shakeFips202PadByteSpec k bytecount ∧
    digest3ArgMarksUsedActual k d = true

/-- Reasonable-input tier: restrict `bytecount` and output length `d` to `ReasonableInt`. -/
def ShakeDigestFips202AndFinalizesReasonable : Prop :=
  ∀ (k : ShakeKind) (bytecount d : Nat),
    ReasonableInt (Int.ofNat bytecount) →
    ReasonableInt (Int.ofNat d) →
    d ≥ 1 →
    digest1ArgPadByteActual k bytecount = shakeFips202PadByteSpec k bytecount ∧
    digest3ArgMarksUsedActual k d = true

theorem witness_shake128_abc_wrong_domain_byte_and_unused :
    digest1ArgPadByteActual .shake128 3 = 0x06 ∧
    shakeFips202PadByteSpec .shake128 3 = 0x1f ∧
    digest3ArgMarksUsedActual .shake128 16 = false := by
  decide

theorem witness_shake128_boundary_167_wrong_domain_byte :
    digest1ArgPadByteActual .shake128 167 = 0x86 ∧
    shakeFips202PadByteSpec .shake128 167 = 0x9f := by
  decide

theorem control_shake128_long_output_marks_used :
    digest3ArgMarksUsedActual .shake128 200 = true := by
  decide

theorem ShakeDigestFips202AndFinalizesReasonable_refuted :
    ¬ ShakeDigestFips202AndFinalizesReasonable := by
  intro h
  have hRes := h .shake128 3 16 (by decide) (by decide) (by decide)
  have hW := witness_shake128_abc_wrong_domain_byte_and_unused
  rw [hW.1, hW.2.1] at hRes
  exact absurd hRes.1 (by decide)

theorem ShakeDigestFips202AndFinalizes_refuted :
    ¬ ShakeDigestFips202AndFinalizes := by
  intro h
  apply ShakeDigestFips202AndFinalizesReasonable_refuted
  intro k bytecount d _ _ hd
  exact h k bytecount d hd

end ShaShakeDigestWrongDomainPadding

end JuliaLean.Proofs.Bugs.ProfileMmapPkg
