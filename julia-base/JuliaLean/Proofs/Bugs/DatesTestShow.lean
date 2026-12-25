import JuliaLean.Core
import JuliaLean.Reasonable

/-!
# Refuted contracts: Macros / Stdlib / Base

Each section mirrors pinned Julia source (`@ f755f49a9e41380d7da126b3c1db9fe7f83dd027`) faithfully,
states a general public-API contract (`Prop`) together with its reasonable-input tier
(`PropReasonable` via `JuliaLean.Reasonable`), and proves both refutations with zero proof escapes.
-/

namespace JuliaLean.Proofs.Bugs.DatesTestShow

open JuliaLean JuliaLean.Reasonable

/-! ## Bug 1: `InteractiveUtils.gen_call_with_extracted_types` misplaces the `do`-block closure
after positional arguments whenever keyword arguments appear before `;` (e.g.
`@which f(x, k=1) do y; ... end` and `@code_typed f(x, k=1) do y; ... end`), silently inspecting
the wrong overload or failing with `ErrorException` -/

namespace InteractiveUtilsDoKwargOrder

/-- Simplified call-argument AST fragment sufficient to model `do`-block call normalization
in `InteractiveUtils.gen_call_with_extracted_types` (`stdlib/InteractiveUtils/src/macros.jl`). -/
inductive CallArg where
  | pos (id : Nat)
  | kw (name : String) (val : Nat)
  | parameters (kws : List (String × Nat))
  | doFn (id : Nat)
  deriving DecidableEq, Repr

def isKwOrParams : CallArg → Bool
  | .kw _ _ => true
  | .parameters _ => true
  | _ => false

/-- Find the last 0-based index in `xs` satisfying `p`, mirroring Julia's `findlast(p, xs)`. -/
def findLastIdx? (p : CallArg → Bool) (xs : List CallArg) : Option Nat :=
  let rec go (idx : Nat) (acc : Option Nat) : List CallArg → Option Nat
    | [] => acc
    | x :: rest => go (idx + 1) (if p x then some idx else acc) rest
  go 0 none xs

/-- Insert `x` at 0-based position `pos` in `xs`, mirroring Julia's `insert!(args, pos + 1, x)`. -/
def insertAt (xs : List CallArg) (pos : Nat) (x : CallArg) : List CallArg :=
  match pos, xs with
  | 0, rest => x :: rest
  | _ + 1, [] => [x]
  | n + 1, y :: rest => y :: insertAt rest n x

/-!
Julia source: stdlib/InteractiveUtils/src/macros.jl:146-161 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function separate_kwargs(exs::Vector{Any})
    args = []
    kwargs = []
    for ex in exs
        if isexpr(ex, :kw)
            push!(kwargs, ex)
        elseif isexpr(ex, :parameters)
            for kw in ex.args
                push!(kwargs, kw)
            end
        else
            push!(args, ex)
        end
    end
    args, kwargs
end
```
-/
def separatePositionalArgs (callArgs : List CallArg) : List CallArg :=
  callArgs.filter (fun a => !isKwOrParams a)

/-!
Julia source: stdlib/InteractiveUtils/src/macros.jl:403-412 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        if ex0.head === :do && isexpr(get(ex0.args, 1, nothing), :call)
            # Normalize `f(args...) do ... end` calls to `f(do_anonymous_function, args...)`
            if length(ex0.args) != 2
                return Expr(:call, :error, "ill-formed do call")
            end
            i = findlast(@nospecialize(a)->(isexpr(a, :kw) || isexpr(a, :parameters)), ex0.args[1].args)
            args = copy(ex0.args[1].args)
            insert!(args, (isnothing(i) ? 2 : 1+i::Int), ex0.args[2])
            ex0 = Expr(:call, args...)
        end
```
`ex0.args[1].args` is `[f, callArgs...]` where `f` is at 1-based index 1 (0-based index 0), so
index `i` in `ex0.args[1].args` shifts 0-based indices of `callArgs` by +1:
- `findlast` returns `none` iff no element of `callArgs` is `:kw` or `:parameters`, inserting
  `doFn` at 1-based index 2 (0-based index 0 of `callArgs`).
- `findlast` returns `some idx` (0-based in `callArgs`, i.e. 1-based `idx + 2` in `ex0.args[1].args`),
  so `1 + (idx + 2) = idx + 3` in 1-based `ex0.args[1].args`, which is 0-based `idx + 1` in `callArgs`.
After normalization, `separate_kwargs` extracts the positional arguments passed to `Core.kwcall`
(or directly to `f` when there are no kwargs).
-/
def juliaNormalizeDoCallArgs (callArgs : List CallArg) (doFn : CallArg) : List CallArg :=
  let insertPos := match findLastIdx? isKwOrParams callArgs with
    | none => 0
    | some idx => idx + 1
  insertAt callArgs insertPos doFn

def juliaExtractedDoPositionalArgs (callArgs : List CallArg) (doFn : CallArg) : List CallArg :=
  separatePositionalArgs (juliaNormalizeDoCallArgs callArgs doFn)

/-- Julia lowering specification for `f(callArgs...) do ... end`:
the `do`-block anonymous function is ALWAYS the first positional argument passed to `f`,
preceding every positional argument in `callArgs`, regardless of whether keyword arguments
appear before or after `;`. -/
def expectedDoPositionalArgs (callArgs : List CallArg) (doFn : CallArg) : List CallArg :=
  doFn :: separatePositionalArgs callArgs

/-- Valid call argument list: at most one leading `:parameters` node, followed by positional
arguments and pre-semicolon `:kw` arguments (no nested `:doFn`). -/
def validCallArgs : List CallArg → Prop
  | [] => True
  | .parameters _ :: rest => ∀ a ∈ rest, match a with
      | .pos _ | .kw _ _ => True
      | _ => False
  | a :: rest => (match a with | .pos _ | .kw _ _ => True | _ => False) ∧
      ∀ b ∈ rest, match b with | .pos _ | .kw _ _ => True | _ => False

/-- Public-API contract (`InteractiveUtils.@which`, `@code_typed`, `@code_lowered`, `@edit`, `@less`,
`@functionloc`, `@methods`): normalizing a `do`-block call must place the `do` closure as the first
positional argument, matching Julia lowering for every valid call argument list. -/
def DoCallNormalizationMatchesLowering : Prop :=
  ∀ (callArgs : List CallArg) (fnId : Nat),
    validCallArgs callArgs →
    juliaExtractedDoPositionalArgs callArgs (.doFn fnId) =
      expectedDoPositionalArgs callArgs (.doFn fnId)

/-- Reasonable-input tier: list length and identifier payloads satisfy `ReasonableInt`. -/
def DoCallNormalizationMatchesLoweringReasonable : Prop :=
  ∀ (callArgs : List CallArg) (fnId : Nat),
    validCallArgs callArgs →
    ReasonableInt (callArgs.length : Int) →
    ReasonableInt (fnId : Int) →
    juliaExtractedDoPositionalArgs callArgs (.doFn fnId) =
      expectedDoPositionalArgs callArgs (.doFn fnId)

theorem DoCallNormalizationMatchesLoweringReasonable_weaken :
    DoCallNormalizationMatchesLowering → DoCallNormalizationMatchesLoweringReasonable := by
  intro h callArgs fnId hv _ _
  exact h callArgs fnId hv

/-- Concrete witness mirroring `f_swap(10, k=1) do y; y * 2; end`:
`callArgs = [.pos 10, .kw "k" 1]`, `doFn = .doFn 0`.
Julia lowering passes `[.doFn 0, .pos 10]`, whereas `InteractiveUtils` extracts `[.pos 10, .doFn 0]`,
reversing the positional arguments! -/
def witnessCommaKw : List CallArg := [.pos 10, .kw "k" 1]

theorem witness_do_comma_kw_swaps_args :
    juliaExtractedDoPositionalArgs witnessCommaKw (.doFn 0) = [.pos 10, .doFn 0] ∧
    expectedDoPositionalArgs witnessCommaKw (.doFn 0) = [.doFn 0, .pos 10] := by
  decide

/-- Concrete witness mirroring `f_swap(10, k=1; ) do y; y * 2; end` (both `:parameters` and `:kw`). -/
def witnessParamsAndCommaKw : List CallArg := [.parameters [], .pos 10, .kw "k" 1]

theorem witness_do_params_and_comma_kw_swaps_args :
    juliaExtractedDoPositionalArgs witnessParamsAndCommaKw (.doFn 0) = [.pos 10, .doFn 0] ∧
    expectedDoPositionalArgs witnessParamsAndCommaKw (.doFn 0) = [.doFn 0, .pos 10] := by
  decide

theorem DoCallNormalizationMatchesLowering_refuted :
    ¬ DoCallNormalizationMatchesLowering := by
  intro h
  have hv : validCallArgs witnessCommaKw := by
    refine ⟨trivial, ?_⟩
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    trivial
  have heq := h witnessCommaKw 0 hv
  have hw := witness_do_comma_kw_swaps_args
  rw [hw.1, hw.2] at heq
  cases heq

theorem DoCallNormalizationMatchesLoweringReasonable_refuted :
    ¬ DoCallNormalizationMatchesLoweringReasonable := by
  intro h
  have hv : validCallArgs witnessCommaKw := by
    refine ⟨trivial, ?_⟩
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    trivial
  have heq := h witnessCommaKw 0 hv (by decide) (by decide)
  have hw := witness_do_comma_kw_swaps_args
  rw [hw.1, hw.2] at heq
  cases heq

end InteractiveUtilsDoKwargOrder

/-! ## Bug 2: `Serialization.serialize` diverges infinitely (unbounded allocation / `StackOverflowError`
/ OOM) on any cyclic object graph passing through a `SubArray` (`view`) over an `Array` -/

namespace SerializationSubArrayCycleDiverge

/-- Simplified Julia heap value model for mutable `Vector{Any}` arrays and immutable `SubArray` views
over `Array` (`base/subarray.jl:14-24`). -/
inductive ObjVal where
  | atom (v : Nat)
  | arrRef (id : Nat)
  | subArr (parentId : Nat) (startIdx len : Nat)
  deriving DecidableEq, Repr

/-- Heap mapping mutable `Array` object identities (`Nat`) to their element lists. -/
structure Heap where
  entries : List (Nat × List ObjVal)
  nextId : Nat
  deriving DecidableEq, Repr

def Heap.lookup (h : Heap) (id : Nat) : List ObjVal :=
  match h.entries.find? (fun p => p.1 == id) with
  | some (_, xs) => xs
  | none => []

def Heap.alloc (h : Heap) (elems : List ObjVal) : Nat × Heap :=
  (h.nextId, { entries := (h.nextId, elems) :: h.entries, nextId := h.nextId + 1 })

/-- Serializer runtime state: `cycleTable` tracks mutable object identities already seen
(`s.cycle_table`), and `heap` holds existing arrays plus any freshly allocated `unaliascopy`
arrays. -/
structure SerState where
  heap : Heap
  cycleTable : List Nat
  deriving DecidableEq, Repr

inductive SerResult where
  | done (st : SerState)
  | outOfFuel
  deriving DecidableEq, Repr

def sliceList (xs : List ObjVal) (startIdx len : Nat) : List ObjVal :=
  (xs.drop startIdx).take len

/-!
Julia source: stdlib/Serialization/src/Serialization.jl:253-262,366-390,863-889 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
and base/subarray.jl:119-131 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function serialize_cycle(s::AbstractSerializer, @nospecialize(x))
    offs = _getcycle(s, x)
    if offs != -1
        _emit_backref(s.io, offs)
        return true
    end
    _setcycle!(s, x, s.counter)
    s.counter += 1
    return false
end

function serialize(s::AbstractSerializer, a::Array)
    serialize_cycle(s, a) && return
    ...
    _serialize_non_bits_elements!(s, a)
end

function serialize(s::AbstractSerializer, a::SubArray{T,N,A}) where {T,N,A<:Array}
    # SubArray's copy only selects the relevant data (and reduces the size) but does not
    # preserve the type of the argument. This internal function does both:
    b = unaliascopy(a)
    serialize_any(s, b)
end

# base/subarray.jl:119-131
function unaliascopy(V::SubArray{T,N,A,I,LD}) where {T,N,A<:Array,...}
    dest = Array{T}(undef, _trimmedshape(V.indices...))
    ...
    copyto!(vdest, view(V, _trimmedvind(V.indices...)...))
    ...
    SubArray{T,N,A,I,LD}(dest, indices, offset1, stride1)
end
```
Because `serialize(s, a::SubArray{T,N,A})` omits `serialize_cycle`, allocates a brand-new `Array`
`dest` via `unaliascopy(a)`, and calls `serialize_any(s, b)` on the immutable `SubArray` wrapper
(`ismutable(b) == false`), `b.parent = dest` always has a fresh object identity absent from
`s.cycle_table`.
-/
def serializeVal : Nat → SerState → ObjVal → SerResult
  | 0, _, _ => .outOfFuel
  | _ + 1, st, .atom _ => .done st
  | fuel + 1, st, .arrRef id =>
    if id ∈ st.cycleTable then
      .done st
    else
      let st' : SerState := { st with cycleTable := id :: st.cycleTable }
      let elems := st'.heap.lookup id
      elems.foldl (fun acc v =>
        match acc with
        | .outOfFuel => .outOfFuel
        | .done s => serializeVal fuel s v) (.done st')
  | fuel + 1, st, .subArr pid startIdx len =>
    -- `b = unaliascopy(a)` allocates a brand-new parent `Array` containing the sliced elements
    let sliced := sliceList (st.heap.lookup pid) startIdx len
    let (freshId, heap') := st.heap.alloc sliced
    let st' : SerState := { st with heap := heap' }
    -- `serialize_any(s, b)` on immutable `SubArray`: serializes `b.parent` (`freshId`) directly
    serializeVal fuel st' (.arrRef freshId)

def juliaSerialize (fuel : Nat) (h : Heap) (root : ObjVal) : SerResult :=
  serializeVal fuel { heap := h, cycleTable := [] } root

/-- Well-formedness of a finite Julia object graph: every referenced `Array` id exists in `h`
and is strictly below `h.nextId`, and all heap entry ids are strictly below `h.nextId`. -/
def validObjVal (h : Heap) : ObjVal → Prop
  | .atom _ => True
  | .arrRef id => id < h.nextId ∧ ∃ p ∈ h.entries, p.1 = id
  | .subArr pid _ _ => pid < h.nextId ∧ ∃ p ∈ h.entries, p.1 = pid

def validHeap (h : Heap) : Prop :=
  (∀ p ∈ h.entries, p.1 < h.nextId ∧ ∀ v ∈ p.2, validObjVal h v)

/-- Public-API contract (`stdlib/Serialization/src/Serialization.jl:957-961`):
`serialize` must terminate in finite steps on every valid finite (possibly cyclic) Julia object
graph. -/
def SerializeTerminatesOnFiniteGraphs : Prop :=
  ∀ (h : Heap) (root : ObjVal),
    validHeap h →
    validObjVal h root →
    ∃ fuel st', juliaSerialize fuel h root = .done st'

/-- Reasonable-input tier: heap size and nextId satisfy `ReasonableInt`. -/
def SerializeTerminatesOnFiniteGraphsReasonable : Prop :=
  ∀ (h : Heap) (root : ObjVal),
    validHeap h →
    validObjVal h root →
    ReasonableInt (h.entries.length : Int) →
    ReasonableInt (h.nextId : Int) →
    ∃ fuel st', juliaSerialize fuel h root = .done st'

theorem SerializeTerminatesOnFiniteGraphsReasonable_weaken :
    SerializeTerminatesOnFiniteGraphs → SerializeTerminatesOnFiniteGraphsReasonable := by
  intro h hp root hvh hvr _ _
  exact h hp root hvh hvr

/-- Control witness: plain cyclic `Vector{Any}` (`a = Vector{Any}(undef, 1); a[1] = a`)
terminates immediately in 3 steps via `cycleTable`. -/
def plainCyclicHeap : Heap :=
  { entries := [(0, [.arrRef 0])], nextId := 1 }

theorem control_plain_cyclic_vector_terminates :
    ∃ st', juliaSerialize 3 plainCyclicHeap (.arrRef 0) = .done st' := by
  exact ⟨{ heap := plainCyclicHeap, cycleTable := [0] }, by decide⟩

/-- Bug witness mirroring `a = Vector{Any}(undef, 2); v = view(a, 1:1); a[1] = v; a[2] = 42`. -/
def cyclicSubArrayHeap : Heap :=
  { entries := [(0, [.subArr 0 0 1, .atom 42])], nextId := 1 }

/-- Helper theorem: looking up id `0` in any heap whose entries end with `(0, [.subArr 0 0 1, .atom 42])`
and whose prepended entries all have positive ids returns `[.subArr 0 0 1, .atom 42]`. -/
theorem lookup_zero_of_pos_prefix (n : Nat) :
    ∀ (extra : List (Nat × List ObjVal)),
      (∀ p ∈ extra, 0 < p.1) →
      ({ entries := extra ++ [(0, [.subArr 0 0 1, .atom 42])], nextId := n } : Heap).lookup 0 =
        [.subArr 0 0 1, .atom 42] := by
  intro extra hpos
  unfold Heap.lookup
  induction extra with
  | nil => rfl
  | cons hd tl ih =>
    have hhd : 0 < hd.1 := hpos hd (List.mem_cons_self ..)
    have hne : (hd.1 == 0) = false := by
      cases h : hd.1 with
      | zero => omega
      | succ k => rfl
    simp only [List.cons_append, List.find?_cons, hne]
    exact ih (fun p hp => hpos p (List.mem_cons_of_mem _ hp))

/-- Core divergence invariant: whenever `st` has `heap` extending `cyclicSubArrayHeap` with only
positive ids `< st.heap.nextId`, `0 < st.heap.nextId`, and every id in `st.cycleTable` is
`< st.heap.nextId`, serializing `.subArr 0 0 1` runs out of fuel for EVERY `fuel : Nat`. -/
theorem cyclicSubArray_diverges_all_fuel :
    ∀ (fuel : Nat) (extra : List (Nat × List ObjVal)) (nextId : Nat) (ct : List Nat),
      0 < nextId →
      (∀ p ∈ extra, 0 < p.1) →
      (∀ id ∈ ct, id < nextId) →
      serializeVal fuel
        { heap := { entries := extra ++ [(0, [.subArr 0 0 1, .atom 42])], nextId := nextId },
          cycleTable := ct }
        (.subArr 0 0 1) = .outOfFuel := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro extra nextId ct hposN hposE hct
    cases fuel with
    | zero => rfl
    | succ fuel1 =>
      simp only [serializeVal]
      rw [lookup_zero_of_pos_prefix nextId extra hposE]
      simp only [sliceList, List.drop, List.take, Heap.alloc]
      cases fuel1 with
      | zero => rfl
      | succ fuel2 =>
        have hnotmem : ¬ (nextId ∈ ct) := by
          intro hmem
          have hlt := hct nextId hmem
          omega
        simp only [serializeVal, hnotmem, ↓reduceIte]
        have hlookupFresh :
            ({ entries := (nextId, [.subArr 0 0 1]) :: (extra ++ [(0, [.subArr 0 0 1, .atom 42])]),
               nextId := nextId + 1 } : Heap).lookup nextId = [.subArr 0 0 1] := by
          simp [Heap.lookup]
        rw [hlookupFresh]
        simp only [List.foldl]
        have hrec := ih fuel2 (by omega)
          ((nextId, [.subArr 0 0 1]) :: extra)
          (nextId + 1)
          (nextId :: ct)
          (by omega)
          (by
            intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | htl
            · exact hposN
            · exact hposE p htl)
          (by
            intro id hid
            simp only [List.mem_cons] at hid
            rcases hid with rfl | htl
            · omega
            · have := hct id htl; omega)
        simp only [List.cons_append] at hrec
        rw [hrec]

/-- Direct witness: `serialize(io, v)` diverges for EVERY `fuel : Nat`. -/
theorem witness_serialize_subarray_diverges (fuel : Nat) :
    juliaSerialize fuel cyclicSubArrayHeap (.subArr 0 0 1) = .outOfFuel := by
  unfold juliaSerialize cyclicSubArrayHeap
  exact cyclicSubArray_diverges_all_fuel fuel [] 1 [] (by omega)
    (fun _ h => by cases h) (fun _ h => by cases h)

/-- Also `serialize(io, a)` (starting from parent `Vector{Any}`) diverges for EVERY `fuel : Nat`. -/
theorem witness_serialize_parent_with_subarray_diverges (fuel : Nat) :
    juliaSerialize fuel cyclicSubArrayHeap (.arrRef 0) = .outOfFuel := by
  cases fuel with
  | zero => rfl
  | succ fuel1 =>
    unfold juliaSerialize cyclicSubArrayHeap
    simp only [serializeVal, List.not_mem_nil, ↓reduceIte, Heap.lookup, List.find?_cons,
               beq_self_eq_true, List.foldl]
    have h := cyclicSubArray_diverges_all_fuel fuel1 [] 1 [0] (by omega)
      (fun _ hm => by cases hm)
      (fun id hid => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hid; omega)
    simp only [List.nil_append] at h
    rw [h]

theorem valid_cyclicSubArrayHeap : validHeap cyclicSubArrayHeap := by
  intro p hp
  simp only [cyclicSubArrayHeap, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  refine ⟨by decide, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact ⟨by decide, ⟨(0, [.subArr 0 0 1, .atom 42]), List.mem_cons_self .., rfl⟩⟩
  · trivial

theorem valid_cyclicSubArrayRoot : validObjVal cyclicSubArrayHeap (.arrRef 0) :=
  ⟨by decide, ⟨(0, [.subArr 0 0 1, .atom 42]), List.mem_cons_self .., rfl⟩⟩

theorem SerializeTerminatesOnFiniteGraphs_refuted :
    ¬ SerializeTerminatesOnFiniteGraphs := by
  intro h
  rcases h cyclicSubArrayHeap (.arrRef 0) valid_cyclicSubArrayHeap valid_cyclicSubArrayRoot with
    ⟨fuel, st', heq⟩
  rw [witness_serialize_parent_with_subarray_diverges fuel] at heq
  cases heq

theorem SerializeTerminatesOnFiniteGraphsReasonable_refuted :
    ¬ SerializeTerminatesOnFiniteGraphsReasonable := by
  intro h
  rcases h cyclicSubArrayHeap (.arrRef 0) valid_cyclicSubArrayHeap valid_cyclicSubArrayRoot
      (by decide) (by decide) with ⟨fuel, st', heq⟩
  rw [witness_serialize_parent_with_subarray_diverges fuel] at heq
  cases heq

end SerializationSubArrayCycleDiverge

/-! ## Bug 3: `Base.show_unquoted` / `string` / `repr` juxtaposes non-finite floats (`Inf`, `-Inf`,
`NaN`, `Inf32`, `NaN32`), operator/keyword symbols (`:in`, `:+`), and empty symbols (`Symbol("")`)
in `Expr(:call, :*, c, sym)`, corrupting `:($(Inf) * x)` into `:Infx` and crashing with
`BoundsError` on `Expr(:call, :*, 2, Symbol(""))` -/

namespace ShowExprNonfiniteScalarMul

/-- Modeled coefficient values of `Union{Int, Int64, Float32, Float64}` in `Expr(:call, :*, c, sym)`. -/
inductive Coeff where
  | intLit (n : Int)
  | f64Finite (n : Nat) -- represents `Float64(n)` formatted as `"<n>.0"`
  | f64Inf (neg : Bool)
  | f64NaN
  | f32Inf (neg : Bool)
  | f32NaN
  deriving DecidableEq, Repr

def Coeff.render : Coeff → String
  | .intLit n => toString n
  | .f64Finite n => toString n ++ ".0"
  | .f64Inf false => "Inf"
  | .f64Inf true => "-Inf"
  | .f64NaN => "NaN"
  | .f32Inf false => "Inf32"
  | .f32Inf true => "-Inf32"
  | .f32NaN => "NaN32"

def Coeff.isIntZero : Coeff → Bool
  | .intLit 0 => true
  | _ => false

def Coeff.reasonable : Coeff → Prop
  | .intLit n => ReasonableInt n
  | .f64Finite n => ReasonableInt (n : Int)
  | .f64Inf _ => True -- `JuliaLean.Reasonable.ReasonableF64` explicitly admits ±Inf and NaN
  | .f64NaN => True
  | .f32Inf _ => True
  | .f32NaN => True

inductive ShowOutcome where
  | ok (rendered : String)
  | boundsError
  deriving DecidableEq, Repr

/-!
Julia source: base/show.jl:2180-2192 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
        # scalar multiplication (i.e. "100x")
        elseif (func === :* &&
            length(func_args) == 2 && isa(func_args[1], Union{Int, Int64, Float32, Float64}) &&
            isa(func_args[2], Symbol) &&
            !in(string(func_args[2]::Symbol)[1], ('e', 'E', 'f', (func_args[1] == 0 && func_args[1] isa Integer ?
                                                                  # don't juxtapose 0 with b, o, x
                                                                  ('b', 'o', 'x') : ())...)))
            if func_prec <= prec
                show_enclosed_list(io, '(', func_args, "", ')', indent, func_prec, quote_level)
            else
                show_list(io, func_args, "", indent, func_prec, quote_level)
            end
```
`string(func_args[2]::Symbol)[1]` throws `BoundsError("", 1)` when `sym == ""`, and the
juxtaposition guard omits both `isfinite(func_args[1])` and `isidentifier(func_args[2])`.
-/
def juliaShowScalarMul (c : Coeff) (sym : String) : ShowOutcome :=
  match sym.toList with
  | [] => .boundsError
  | ch :: _ =>
    let forbidden : List Char :=
      if c.isIntZero then ['e', 'E', 'f', 'b', 'o', 'x'] else ['e', 'E', 'f']
    if ch ∈ forbidden then
      .ok (c.render ++ " * " ++ sym)
    else
      .ok (c.render ++ sym)

/-- Modeled Julia parser result for the strings emitted by `juliaShowScalarMul`. -/
inductive ParsedAst where
  | mul (c : Coeff) (sym : String)
  | sym (name : String)
  | unaryNeg (name : String)
  | parseError
  deriving DecidableEq, Repr

def isIdentChar (ch : Char) : Bool :=
  ch.isAlpha || ch.isDigit || ch == '_'

def isPureIdentList : List Char → Bool
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all isIdentChar

def isPureIdent (s : String) : Bool :=
  isPureIdentList s.toList

def isOperatorOrKeyword (s : String) : Bool :=
  s == "+" || s == "-" || s == "*" || s == "in" || s == "end" || s == "begin" || s == "if"

/-- Faithful parser behavior on strings emitted by `juliaShowScalarMul`:
- `"Infx"`, `"NaNx"`, `"Inf32x"`, `"NaN32x"` lex as single identifiers (`Symbol`);
- `"-Infx"`, `"-Inf32x"` lex as unary `-` applied to an identifier (`Expr(:call, :-, :Infx)`);
- juxtaposed operator/keyword tails (`"2+"`, `"2in"`) fail to parse (`ParseError`);
- explicit `"c * sym"` or finite numeric literal juxtaposed with a valid identifier parses back
  as `Expr(:call, :*, c, sym)`. -/
def parseScalarMulOutput (c : Coeff) (sym : String) (s : String) : ParsedAst :=
  if isPureIdent s then
    .sym s
  else
    match s.toList with
    | '-' :: rest =>
      if isPureIdentList rest then
        .unaryNeg (String.ofList rest)
      else if s == c.render ++ sym && isOperatorOrKeyword sym then
        .parseError
      else if s == c.render ++ " * " ++ sym && !isOperatorOrKeyword sym && isPureIdent sym then
        .mul c sym
      else if s == c.render ++ sym && isPureIdent sym then
        match c with
        | .intLit _ | .f64Finite _ => .mul c sym
        | _ => .parseError
      else
        .parseError
    | _ =>
      if s == c.render ++ sym && isOperatorOrKeyword sym then
        .parseError
      else if s == c.render ++ " * " ++ sym && !isOperatorOrKeyword sym && isPureIdent sym then
        .mul c sym
      else if s == c.render ++ sym && isPureIdent sym then
        match c with
        | .intLit _ | .f64Finite _ => .mul c sym
        | _ => .parseError
      else
        .parseError

/-- Public-API contract (`base/show.jl:1637-1639`):
Rule 1 (`Meta.parse(string(ex)) == ex`) and Rule 2 (`eval(Meta.parse(repr(ex))) == ex`) require
that printing `Expr(:call, :*, c, sym)` does not crash and reparses to the same multiplication
expression. -/
def ShowScalarMulRoundTrips : Prop :=
  ∀ (c : Coeff) (sym : String),
    ∃ rendered, juliaShowScalarMul c sym = .ok rendered ∧
      parseScalarMulOutput c sym rendered = .mul c sym

/-- Reasonable-input tier: coefficient satisfies `Coeff.reasonable` (which admits `±Inf` and `NaN`
just as `ReasonableF64` does) and `sym.length` satisfies `ReasonableInt`. -/
def ShowScalarMulRoundTripsReasonable : Prop :=
  ∀ (c : Coeff) (sym : String),
    c.reasonable →
    ReasonableInt (sym.length : Int) →
    ∃ rendered, juliaShowScalarMul c sym = .ok rendered ∧
      parseScalarMulOutput c sym rendered = .mul c sym

theorem ShowScalarMulRoundTripsReasonable_weaken :
    ShowScalarMulRoundTrips → ShowScalarMulRoundTripsReasonable := by
  intro h c sym _ _
  exact h c sym

/-- Concrete witness 1: `Expr(:call, :*, Inf, :x)` prints as `"Infx"` and reparses as `:Infx`. -/
theorem witness_inf_mul_x_corrupts_to_ident :
    juliaShowScalarMul (.f64Inf false) "x" = .ok "Infx" ∧
    parseScalarMulOutput (.f64Inf false) "x" "Infx" = .sym "Infx" := by
  decide

/-- Concrete witness 2: `Expr(:call, :*, NaN, :x)` prints as `"NaNx"` and reparses as `:NaNx`. -/
theorem witness_nan_mul_x_corrupts_to_ident :
    juliaShowScalarMul .f64NaN "x" = .ok "NaNx" ∧
    parseScalarMulOutput .f64NaN "x" "NaNx" = .sym "NaNx" := by
  decide

/-- Concrete witness 3: `Expr(:call, :*, -Inf, :x)` prints as `"-Infx"` and reparses as `:(-Infx)`. -/
theorem witness_neginf_mul_x_corrupts_to_neg_ident :
    juliaShowScalarMul (.f64Inf true) "x" = .ok "-Infx" ∧
    parseScalarMulOutput (.f64Inf true) "x" "-Infx" = .unaryNeg "Infx" := by
  decide

/-- Concrete witness 4: `Expr(:call, :*, 2, :in)` prints as `"2in"` (`ParseError`). -/
theorem witness_two_mul_in_parseerror :
    juliaShowScalarMul (.intLit 2) "in" = .ok "2in" ∧
    parseScalarMulOutput (.intLit 2) "in" "2in" = .parseError := by
  decide

/-- Concrete witness 5: `Expr(:call, :*, 2, Symbol(""))` crashes with `BoundsError`. -/
theorem witness_two_mul_empty_sym_boundserror :
    juliaShowScalarMul (.intLit 2) "" = .boundsError := by
  decide

theorem ShowScalarMulRoundTrips_refuted : ¬ ShowScalarMulRoundTrips := by
  intro h
  rcases h (.f64Inf false) "x" with ⟨rendered, hshow, hparse⟩
  have hw := witness_inf_mul_x_corrupts_to_ident
  rw [hw.1] at hshow
  injection hshow with hr
  subst hr
  rw [hw.2] at hparse
  cases hparse

theorem ShowScalarMulRoundTripsReasonable_refuted : ¬ ShowScalarMulRoundTripsReasonable := by
  intro h
  rcases h (.f64Inf false) "x" trivial (by decide) with ⟨rendered, hshow, hparse⟩
  have hw := witness_inf_mul_x_corrupts_to_ident
  rw [hw.1] at hshow
  injection hshow with hr
  subst hr
  rw [hw.2] at hparse
  cases hparse

end ShowExprNonfiniteScalarMul

/-! ## Bug 4: `Test.@test` breaks chained `:comparison` expressions — crashing with `UndefVarError`
on broadcasted chains (`@test 1 .< 2 .< 3`, `@test 1 .== 1 .== 1`) and breaking short-circuiting
by eagerly evaluating all operands upfront (`@test !(2 < 1 < Int[][1])`) -/

namespace TestChainedComparisonEval

/-- Comparison operators appearing in a Julia `:comparison` AST node (`a op1 b op2 c`). -/
inductive CompOp where
  | lt
  | eq
  | bcastLt
  | bcastEq
  deriving DecidableEq, Repr

def CompOp.isDotted : CompOp → Bool
  | .bcastLt | .bcastEq => true
  | .lt | .eq => false

def CompOp.symbolName : CompOp → String
  | .lt => "<"
  | .eq => "=="
  | .bcastLt => ".<"
  | .bcastEq => ".=="

def CompOp.applyScalar : CompOp → Int → Int → Bool
  | .lt, a, b => decide (a < b)
  | .eq, a, b => decide (a == b)
  | .bcastLt, a, b => decide (a < b)
  | .bcastEq, a, b => decide (a == b)

/-- Operands in a chained comparison: either an integer literal or an indexing expression that
throws `BoundsError` when evaluated (e.g. `Int[][1]`). -/
inductive Operand where
  | lit (n : Int)
  | oobIndex
  deriving DecidableEq, Repr

def Operand.reasonable : Operand → Prop
  | .lit n => ReasonableInt n
  | .oobIndex => True

/-- A chained comparison expression `head op₁ rhs₁ op₂ rhs₂ ...`, optionally wrapped in `!`. -/
structure Chain where
  head : Operand
  steps : List (CompOp × Operand)
  deriving DecidableEq, Repr

inductive EvalOutcome where
  | val (b : Bool)
  | undefVarError (name : String)
  | boundsError
  deriving DecidableEq, Repr

/-- Standard Julia evaluation semantics for a chained comparison:
- Left-to-right short-circuiting: once any pairwise comparison yields `false`, remaining operands
  are NOT evaluated.
- Dotted comparison operators (`.<`, `.==`) lower to broadcast calls (`Broadcast.broadcasted(<, ...)`)
  rather than bare variable lookups, so scalar chains like `1 .< 2 .< 3` evaluate to `true`. -/
def juliaEvalChainSteps (lhsVal : Int) : List (CompOp × Operand) → EvalOutcome
  | [] => .val true
  | (op, rhs) :: rest =>
    match rhs with
    | .oobIndex => .boundsError
    | .lit r =>
      if op.applyScalar lhsVal r then
        juliaEvalChainSteps r rest
      else
        .val false

def juliaEvalChain (c : Chain) (negate : Bool) : EvalOutcome :=
  let raw : EvalOutcome := match c.head with
    | .oobIndex => .boundsError
    | .lit v => juliaEvalChainSteps v c.steps
  match raw with
  | .val b => .val (if negate then !b else b)
  | err => err

/-!
Julia source: stdlib/Test/src/Test.jl:761-769,374-404 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
    if isa(ex, Expr) && ex.head === :comparison
        # pass all terms of the comparison to `eval_test_comparison`, as a list
        escaped_terms = Any[esc(arg) for arg in ex.args]
        testret = :(eval_test_comparison(
            Expr(:comparison, $(escaped_terms...)),
            $(ex.args),
            $(QuoteNode(source)),
            $negate,
        ))
```
```julia
function eval_test_comparison(comparison::Expr, ops::Vector{Any}, source::LineNumberNode, negate::Bool=false)
    ...
    res = true
    for i = 1:2:n - 2
        a, op, b = comparison_args[i], comparison_args[i+1], comparison_args[i+2]
        if res
            # chained comparisons stop running at the first `false`
            res = op(a, b)
        end
    end
    ...
    if negate
        res = !res
    end
```
Before `eval_test_comparison` is even called, evaluating `Expr(:comparison, $(escaped_terms...))`
eagerly evaluates every argument in `ex.args` left-to-right:
1. Any dotted operator symbol (`esc(:(.<))`, `esc(:(.==))`) throws `UndefVarError`.
2. Every operand expression (including operands after an already-false comparison) is evaluated
   upfront, so `Int[][1]` throws `BoundsError` even when the preceding comparison is `false`.
-/
def evalEscapedTermsSteps : List (CompOp × Operand) → List (CompOp × Int) → Option (EvalOutcome) ⊕ List (CompOp × Int)
  | [], acc => .inr acc.reverse
  | (op, rhs) :: rest, acc =>
    if op.isDotted then
      .inl (some (.undefVarError op.symbolName))
    else
      match rhs with
      | .oobIndex => .inl (some .boundsError)
      | .lit r => evalEscapedTermsSteps rest ((op, r) :: acc)

def evalComparisonLoop (lhsVal : Int) : List (CompOp × Int) → Bool
  | [] => true
  | (op, r) :: rest =>
    if op.applyScalar lhsVal r then evalComparisonLoop r rest else false

def testMacroEvalChain (c : Chain) (negate : Bool) : EvalOutcome :=
  match c.head with
  | .oobIndex => .boundsError
  | .lit hval =>
    match evalEscapedTermsSteps c.steps [] with
    | .inl (some err) => err
    | .inl none => .boundsError
    | .inr evalSteps =>
      let res := evalComparisonLoop hval evalSteps
      .val (if negate then !res else res)

/-- Public-API contract (`stdlib/Test/src/Test.jl:469`):
`@test ex` must evaluate `ex` with the same semantics (value vs thrown exception) as Julia itself. -/
def TestChainedComparisonMatchesJulia : Prop :=
  ∀ (c : Chain) (negate : Bool),
    c.steps.length ≥ 2 →
    testMacroEvalChain c negate = juliaEvalChain c negate

/-- Reasonable-input tier: chain length and all literal operands satisfy `ReasonableInt`. -/
def TestChainedComparisonMatchesJuliaReasonable : Prop :=
  ∀ (c : Chain) (negate : Bool),
    c.steps.length ≥ 2 →
    ReasonableInt (c.steps.length : Int) →
    c.head.reasonable →
    (∀ st ∈ c.steps, st.2.reasonable) →
    testMacroEvalChain c negate = juliaEvalChain c negate

theorem TestChainedComparisonMatchesJuliaReasonable_weaken :
    TestChainedComparisonMatchesJulia → TestChainedComparisonMatchesJuliaReasonable := by
  intro h c neg hlen _ _ _
  exact h c neg hlen

/-- Concrete witness 1: `@test 1 .< 2 .< 3`.
Julia evaluates `1 .< 2 .< 3` to `true`, while `@test` throws `UndefVarError: .< not defined`. -/
def witnessBcastChain : Chain :=
  { head := .lit 1, steps := [(.bcastLt, .lit 2), (.bcastLt, .lit 3)] }

theorem witness_bcast_chain_undefvar :
    juliaEvalChain witnessBcastChain false = .val true ∧
    testMacroEvalChain witnessBcastChain false = .undefVarError ".<" := by
  decide

/-- Concrete witness 2: `@test !(2 < 1 < Int[][1])`.
Julia short-circuits at `2 < 1 == false` and returns `true`, while `@test` eagerly evaluates
`Int[][1]` and throws `BoundsError`. -/
def witnessShortCircuitChain : Chain :=
  { head := .lit 2, steps := [(.lt, .lit 1), (.lt, .oobIndex)] }

theorem witness_shortcircuit_chain_boundserror :
    juliaEvalChain witnessShortCircuitChain true = .val true ∧
    testMacroEvalChain witnessShortCircuitChain true = .boundsError := by
  decide

theorem TestChainedComparisonMatchesJulia_refuted :
    ¬ TestChainedComparisonMatchesJulia := by
  intro h
  have heq := h witnessBcastChain false (by decide)
  have hw := witness_bcast_chain_undefvar
  rw [hw.1, hw.2] at heq
  cases heq

theorem TestChainedComparisonMatchesJuliaReasonable_refuted :
    ¬ TestChainedComparisonMatchesJuliaReasonable := by
  intro h
  have hsteps : ∀ st ∈ witnessBcastChain.steps, st.2.reasonable := by
    intro st hst
    simp only [witnessBcastChain, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl <;> (dsimp only [Operand.reasonable]; decide)
  have hhead : witnessBcastChain.head.reasonable := by
    dsimp only [witnessBcastChain, Operand.reasonable]
    decide
  have heq := h witnessBcastChain false (by decide) (by decide) hhead hsteps
  have hw := witness_bcast_chain_undefvar
  rw [hw.1, hw.2] at heq
  cases heq

end TestChainedComparisonEval

/-!
## Bug 5: `dates-iso-datetime-parse-tryparse-mismatch`

`Base.parse(::Type{DateTime}, s, ::typeof(ISODateTimeFormat))` (`stdlib/Dates/src/parse.jl:234-322`)
implements a hand-written fast path that parses fractional seconds via
`tryparsenext_base10(s, i, end_pos, 1, 3)` followed by `j > end_pos || break error`, rejecting any
string with more than 3 fractional digits — even trailing zeros such as
`"2024-01-01T12:00:00.123000"` or `"2024-01-01T12:00:00.500000"`.

By contrast, `Base.tryparse(::Type{DateTime}, s)` (`stdlib/Dates/src/parse.jl:333-344`) has no
`ISODateTimeFormat` fast-path override and runs the generic `DateFormat("yyyy-mm-dd\\THH:MM:SS.s")`
parser, where `DatePart{'s'}` calls `tryparsenext_fraction(d, str, i, len, 3)`
(`stdlib/Dates/src/io.jl:164-185`), which explicitly accepts arbitrary trailing `'0'` digits past
millisecond precision. Consequently, `tryparse(DateTime, "2024-01-01T12:00:00.123000")` returns
`DateTime("2024-01-01T12:00:00.123")` while `parse(DateTime, "2024-01-01T12:00:00.123000")` throws
`ArgumentError("Invalid DateTime string")`, violating the `Base.tryparse` / `Base.parse` agreement
contract (`base/parse.jl:241-246`).
-/
namespace DatesISODateTimeParseTryparseMismatch

structure DateTimeVal where
  year : Int
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  millisecond : Nat
  deriving DecidableEq, Repr

def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

def digitVal (c : Char) : Nat :=
  c.toNat - '0'.toNat

def pow10 : Nat → Nat
  | 0 => 1
  | n + 1 => 10 * pow10 n

/-!
Julia source: stdlib/Dates/src/parse.jl:192-213 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
@inline function tryparsenext_base10(str::AbstractString, i::Int, len::Int, min_width::Int=1, max_width::Int=0)
    i > len && return nothing
    min_pos = min_width <= 0 ? i : i + min_width - 1
    max_pos = max_width <= 0 ? len : min(i + max_width - 1, len)
    d::Int64 = 0
    @inbounds while i <= max_pos
        c, ii = iterate(str, i)::Tuple{Char, Int}
        if '0' <= c <= '9'
            digit = Int64(c - '0')
            d > div(typemax(Int64) - digit, 10) && return nothing
            d = d * 10 + digit
        else
            break
        end
        i = ii
    end
    if i <= min_pos
        return nothing
    else
        return d, i
    end
end
```
-/
def parseBase10Loop (maxWidth : Nat) : List Char → Nat → Nat → Nat × Nat × List Char
  | [], acc, nd => (acc, nd, [])
  | c :: rest, acc, nd =>
    if (maxWidth == 0 || nd < maxWidth) && isAsciiDigit c then
      parseBase10Loop maxWidth rest (acc * 10 + digitVal c) (nd + 1)
    else
      (acc, nd, c :: rest)

def tryparsenextBase10 (cs : List Char) (minWidth maxWidth : Nat) : Option (Nat × Nat × List Char) :=
  match cs with
  | [] => none
  | _ =>
    let (acc, nd, rest) := parseBase10Loop maxWidth cs 0 0
    if nd < minWidth then none else some (acc, nd, rest)

/-!
Julia source: stdlib/Dates/src/io.jl:164-185 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
@inline function tryparsenext_fraction(d::DatePart, str, i, len, precision)
    ndigits = 0
    frac = Int64(0)
    max_digits = max_width(d)
    @inbounds while i <= len && (max_digits == 0 || ndigits < max_digits)
        c, ii = iterate(str, i)::Tuple{Char, Int}
        '0' <= c <= '9' || break
        digit = Int64(c - '0')
        ndigits += 1
        if ndigits <= precision
            frac = 10frac + digit
        elseif digit != 0
            return nothing
        end
        i = ii
    end
    ndigits >= min_width(d) || return nothing
    ndigits < precision && (frac *= Int64(10) ^ (precision - ndigits))
    return frac, i
end

@inline tryparsenext(d::DatePart{'s'}, str, i, len) = tryparsenext_fraction(d, str, i, len, 3)
```
-/
def parseFractionLoop (maxWidth precision : Nat) : List Char → Nat → Nat → Option (Nat × Nat × List Char)
  | [], frac, nd => some (frac, nd, [])
  | c :: rest, frac, nd =>
    if (maxWidth == 0 || nd < maxWidth) && isAsciiDigit c then
      let d := digitVal c
      let nd' := nd + 1
      if nd' ≤ precision then
        parseFractionLoop maxWidth precision rest (10 * frac + d) nd'
      else if d ≠ 0 then
        none
      else
        parseFractionLoop maxWidth precision rest frac nd'
    else
      some (frac, nd, c :: rest)

def tryparsenextFraction (cs : List Char) (minWidth maxWidth precision : Nat) : Option (Nat × List Char) :=
  match parseFractionLoop maxWidth precision cs 0 0 with
  | none => none
  | some (frac, nd, rest) =>
    if nd < minWidth then
      none
    else
      let scaled := if nd < precision then frac * pow10 (precision - nd) else frac
      some (scaled, rest)

def validDateTimeFields (m d h mi s ms : Nat) : Bool :=
  1 ≤ m && m ≤ 12 && 1 ≤ d && d ≤ 31 && h ≤ 23 && mi ≤ 59 && s ≤ 59 && ms ≤ 999

def mkValidDateTime (y : Int) (m d h mi s ms : Nat) : Option DateTimeVal :=
  if validDateTimeFields m d h mi s ms then
    some { year := y, month := m, day := d, hour := h, minute := mi, second := s, millisecond := ms }
  else
    none

def parseSign : List Char → Int × List Char
  | '+' :: rest => (1, rest)
  | '-' :: rest => (-1, rest)
  | cs => (1, cs)

/-!
Shared ISO 8601 prefix up to the decimal point (`yyyy-mm-dd\THH:MM:SS.`), parameterized by the
fractional-second parser so the sole divergence between `Base.parse(..., ISODateTimeFormat)` and
`Base.tryparse(..., ISODateTimeFormat)` is explicit.

Julia source: stdlib/Dates/src/parse.jl:234-344 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function Base.parse(::Type{DateTime}, s::AbstractString, df::typeof(ISODateTimeFormat))
    ...
            let val = tryparsenext_base10(s, i, end_pos, 1, 3)
                val === nothing && break error
                tms, j = val
                tms *= 10 ^ (3 - (j - i))
                j > end_pos || break error
            end
        end
        return DateTime(dy * coefficient, dm, dd, th, tm, ts, tms)
    end
    throw(ArgumentError("Invalid DateTime string"))
end
```
-/
def parseISOWithFrac (parseFrac : List Char → Option (Nat × List Char)) (s : String) : Option DateTimeVal :=
  let cs := s.toList
  if cs.isEmpty then none else
  let (coeff, cs0) := parseSign cs
  match tryparsenextBase10 cs0 1 0 with
  | none => none
  | some (dy, _, r1) =>
    let y : Int := coeff * (dy : Int)
    match r1 with
    | [] => mkValidDateTime y 1 1 0 0 0 0
    | '-' :: [] => mkValidDateTime y 1 1 0 0 0 0
    | '-' :: r2 =>
      match tryparsenextBase10 r2 1 2 with
      | none => none
      | some (dm, _, r3) =>
        match r3 with
        | [] => mkValidDateTime y dm 1 0 0 0 0
        | '-' :: [] => mkValidDateTime y dm 1 0 0 0 0
        | '-' :: r4 =>
          match tryparsenextBase10 r4 1 2 with
          | none => none
          | some (dd, _, r5) =>
            match r5 with
            | [] => mkValidDateTime y dm dd 0 0 0 0
            | 'T' :: [] => mkValidDateTime y dm dd 0 0 0 0
            | 'T' :: r6 =>
              match tryparsenextBase10 r6 1 2 with
              | none => none
              | some (th, _, r7) =>
                match r7 with
                | [] => mkValidDateTime y dm dd th 0 0 0
                | ':' :: [] => mkValidDateTime y dm dd th 0 0 0
                | ':' :: r8 =>
                  match tryparsenextBase10 r8 1 2 with
                  | none => none
                  | some (tm, _, r9) =>
                    match r9 with
                    | [] => mkValidDateTime y dm dd th tm 0 0
                    | ':' :: [] => mkValidDateTime y dm dd th tm 0 0
                    | ':' :: r10 =>
                      match tryparsenextBase10 r10 1 2 with
                      | none => none
                      | some (ts, _, r11) =>
                        match r11 with
                        | [] => mkValidDateTime y dm dd th tm ts 0
                        | '.' :: [] => mkValidDateTime y dm dd th tm ts 0
                        | '.' :: r12 =>
                          match parseFrac r12 with
                          | none => none
                          | some (tms, r13) =>
                            if r13.isEmpty then mkValidDateTime y dm dd th tm ts tms else none
                        | _ => none
                    | _ => none
                | _ => none
            | _ => none
        | _ => none
    | _ => none

/-- Fast-path `Base.parse(DateTime, s, ISODateTimeFormat)` (`stdlib/Dates/src/parse.jl:311-316`):
uses `tryparsenext_base10(s, i, end_pos, 1, 3)` and rejects any remaining characters. -/
def parseISODateTimeFast (s : String) : Option DateTimeVal :=
  parseISOWithFrac (fun cs =>
    match tryparsenextBase10 cs 1 3 with
    | none => none
    | some (tms, nd, rest) => some (tms * pow10 (3 - nd), rest)) s

/-- Generic `Base.tryparse(DateTime, s)` (`stdlib/Dates/src/parse.jl:333-344`,
`stdlib/Dates/src/io.jl:164-185,526-527`): uses `DatePart{'s'}` -> `tryparsenext_fraction(..., 3)`. -/
def tryparseISODateTimeGeneric (s : String) : Option DateTimeVal :=
  parseISOWithFrac (fun cs => tryparsenextFraction cs 1 0 3) s

/-- Public-API contract (`base/parse.jl:241-246`):
`tryparse(DateTime, s)` must behave like `parse(DateTime, s)`, returning `some v` iff `parse`
returns `v` and `none` iff `parse` throws `ArgumentError`. -/
def ParseTryparseDateTimeAgree : Prop :=
  ∀ (s : String), parseISODateTimeFast s = tryparseISODateTimeGeneric s

/-- Reasonable-input tier: ordinary short ASCII timestamp strings (`length ≤ 64`, `ReasonableInt`). -/
def ParseTryparseDateTimeAgreeReasonable : Prop :=
  ∀ (s : String),
    ReasonableInt (s.length : Int) →
    s.length ≤ 64 →
    parseISODateTimeFast s = tryparseISODateTimeGeneric s

theorem ParseTryparseDateTimeAgreeReasonable_weaken :
    ParseTryparseDateTimeAgree → ParseTryparseDateTimeAgreeReasonable := by
  intro h s _ _
  exact h s

/-- Concrete witness 1: `"2024-01-01T12:00:00.123000"`.
`tryparse` succeeds (`2024-01-01T12:00:00.123`), while `parse` throws `ArgumentError`. -/
theorem witness_microsecond_trailing_zeros_mismatch :
    tryparseISODateTimeGeneric "2024-01-01T12:00:00.123000" =
      some { year := 2024, month := 1, day := 1, hour := 12, minute := 0, second := 0, millisecond := 123 } ∧
    parseISODateTimeFast "2024-01-01T12:00:00.123000" = none := by
  decide

/-- Concrete witness 2: `"2024-01-01T12:00:00.500000"`. -/
theorem witness_half_second_trailing_zeros_mismatch :
    tryparseISODateTimeGeneric "2024-01-01T12:00:00.500000" =
      some { year := 2024, month := 1, day := 1, hour := 12, minute := 0, second := 0, millisecond := 500 } ∧
    parseISODateTimeFast "2024-01-01T12:00:00.500000" = none := by
  decide

/-- Positive control: 3 fractional digits `"2024-01-01T12:00:00.123"` agree on both paths. -/
theorem control_three_digit_fraction_agrees :
    parseISODateTimeFast "2024-01-01T12:00:00.123" =
      some { year := 2024, month := 1, day := 1, hour := 12, minute := 0, second := 0, millisecond := 123 } ∧
    tryparseISODateTimeGeneric "2024-01-01T12:00:00.123" =
      some { year := 2024, month := 1, day := 1, hour := 12, minute := 0, second := 0, millisecond := 123 } := by
  decide

theorem ParseTryparseDateTimeAgree_refuted :
    ¬ ParseTryparseDateTimeAgree := by
  intro h
  have heq := h "2024-01-01T12:00:00.123000"
  have hw := witness_microsecond_trailing_zeros_mismatch
  rw [hw.1, hw.2] at heq
  cases heq

theorem ParseTryparseDateTimeAgreeReasonable_refuted :
    ¬ ParseTryparseDateTimeAgreeReasonable := by
  intro h
  have heq := h "2024-01-01T12:00:00.123000" (by decide) (by decide)
  have hw := witness_microsecond_trailing_zeros_mismatch
  rw [hw.1, hw.2] at heq
  cases heq

end DatesISODateTimeParseTryparseMismatch

/-!
## Bug 6: `test-inferred-ref-begin-end`

In `stdlib/Test/src/Test.jl:2550-2581`, `Test._inferred` handles indexing expressions
`Expr(:ref, arr, idx...)` by rewriting them directly into `Expr(:call, :getindex, arr, idx...)`
without calling `Base.replace_ref_begin_end!` (`base/views.jl:17-41`). Once the expression head is
changed from `:ref` to `:call`, Julia's lowering no longer binds `:begin` and `:end` to
`firstindex(arr)` / `lastindex(arr)`, so `@inferred v[end]`, `@inferred v[begin]`, and
`@inferred v[1:end]` evaluate bare escaped symbols and crash with `UndefVarError(:end)` or
`UndefVarError(:begin)`.
-/
namespace TestInferredRefBeginEnd

inductive IdxExpr where
  | lit (n : Int)
  | symBegin
  | symEnd
  | range (lo hi : IdxExpr)
  | sub (lhs rhs : IdxExpr)
  deriving DecidableEq, Repr

def IdxExpr.reasonable : IdxExpr → Prop
  | .lit n => ReasonableInt n
  | .symBegin => True
  | .symEnd => True
  | .range lo hi => lo.reasonable ∧ hi.reasonable
  | .sub lhs rhs => lhs.reasonable ∧ rhs.reasonable

structure RefExpr where
  arr : List Int
  idx : IdxExpr
  deriving DecidableEq, Repr

inductive IdxVal where
  | single (i : Int)
  | sliceRange (lo hi : Int)
  | undefVarError (name : String)
  deriving DecidableEq, Repr

inductive EvalResult where
  | scalar (v : Int)
  | slice (vs : List Int)
  | boundsError
  | undefVarError (name : String)
  deriving DecidableEq, Repr

/-- Evaluate an index expression inside a normal call argument position (no `:ref` context),
where bare `:begin` and `:end` are unbound variables (`UndefVarError`). -/
def evalIdxInCall : IdxExpr → IdxVal
  | .lit n => .single n
  | .symBegin => .undefVarError "begin"
  | .symEnd => .undefVarError "end"
  | .range lo hi =>
    match evalIdxInCall lo with
    | .undefVarError e => .undefVarError e
    | .sliceRange _ _ => .undefVarError "invalid_range"
    | .single a =>
      match evalIdxInCall hi with
      | .undefVarError e => .undefVarError e
      | .sliceRange _ _ => .undefVarError "invalid_range"
      | .single b => .sliceRange a b
  | .sub lhs rhs =>
    match evalIdxInCall lhs with
    | .undefVarError e => .undefVarError e
    | .sliceRange _ _ => .undefVarError "invalid_sub"
    | .single a =>
      match evalIdxInCall rhs with
      | .undefVarError e => .undefVarError e
      | .sliceRange _ _ => .undefVarError "invalid_sub"
      | .single b => .single (a - b)

/-- `Base.replace_ref_begin_end!` (`base/views.jl:17-41`) substitutes `:begin` -> `firstindex(arr)` (= 1)
and `:end` -> `lastindex(arr)` (= `arr.length`) before lowering `:ref` to `getindex`. -/
def replaceRefBeginEnd (firstIdx lastIdx : Int) : IdxExpr → IdxExpr
  | .lit n => .lit n
  | .symBegin => .lit firstIdx
  | .symEnd => .lit lastIdx
  | .range lo hi => .range (replaceRefBeginEnd firstIdx lastIdx lo) (replaceRefBeginEnd firstIdx lastIdx hi)
  | .sub lhs rhs => .sub (replaceRefBeginEnd firstIdx lastIdx lhs) (replaceRefBeginEnd firstIdx lastIdx rhs)

/-- 1-based Julia `getindex(arr, i)` and `getindex(arr, lo:hi)`. -/
def juliaGetIndex (arr : List Int) : IdxVal → EvalResult
  | .undefVarError e => .undefVarError e
  | .single i =>
    if 1 ≤ i ∧ i ≤ (arr.length : Int) then
      match arr[(i - 1).toNat]? with
      | some v => .scalar v
      | none => .boundsError
    else
      .boundsError
  | .sliceRange lo hi =>
    if hi < lo then
      .slice []
    else if 1 ≤ lo ∧ hi ≤ (arr.length : Int) then
      let start := (lo - 1).toNat
      let count := (hi - lo + 1).toNat
      .slice ((arr.drop start).take count)
    else
      .boundsError

/-- Standard Julia evaluation of `arr[idx]`: replaces `:begin`/`:end` via
`Base.replace_ref_begin_end!`, then calls `getindex(arr, idx)`. -/
def juliaEvalRef (r : RefExpr) : EvalResult :=
  let loweredIdx := replaceRefBeginEnd 1 (r.arr.length : Int) r.idx
  juliaGetIndex r.arr (evalIdxInCall loweredIdx)

/-!
Julia source: stdlib/Test/src/Test.jl:2550-2581 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function _inferred(ex, mod, allow = :(Union{}))
    if Meta.isexpr(ex, :ref)
        ex = Expr(:call, :getindex, ex.args...)
    end
    Meta.isexpr(ex, :call)|| error("@inferred requires a call expression")
    ...
    args = ($([esc(ex.args[i]) for i = 2:length(ex.args)]...),)
    result = $(esc(ex.args[1]))(args...)
```
Because `_inferred` directly changes `ex.head` from `:ref` to `:call` without running
`Base.replace_ref_begin_end!`, any `:begin` or `:end` inside `idx` is evaluated in ordinary call
argument position and throws `UndefVarError`.
-/
def testInferredEvalRef (r : RefExpr) : EvalResult :=
  juliaGetIndex r.arr (evalIdxInCall r.idx)

/-- Public-API contract (`stdlib/Test/src/Test.jl:2505`):
`@inferred ex` checks type inference of `ex` and returns the result of evaluating `ex`; on valid
indexing expressions `arr[idx]`, it must agree with Julia's evaluation of `arr[idx]`. -/
def InferredRefMatchesJulia : Prop :=
  ∀ (r : RefExpr), r.arr.length ≥ 1 → testInferredEvalRef r = juliaEvalRef r

/-- Reasonable-input tier: ordinary small vector with reasonable element and index values. -/
def InferredRefMatchesJuliaReasonable : Prop :=
  ∀ (r : RefExpr),
    r.arr.length ≥ 1 →
    ReasonableInt (r.arr.length : Int) →
    (∀ x ∈ r.arr, ReasonableInt x) →
    r.idx.reasonable →
    testInferredEvalRef r = juliaEvalRef r

theorem InferredRefMatchesJuliaReasonable_weaken :
    InferredRefMatchesJulia → InferredRefMatchesJuliaReasonable := by
  intro h r hlen _ _ _
  exact h r hlen

def witnessVec : List Int := [10, 20, 30]

/-- Witness 1: `@inferred v[end]` throws `UndefVarError(:end)` instead of returning `30`. -/
def witnessRefEnd : RefExpr := { arr := witnessVec, idx := .symEnd }

theorem witness_inferred_ref_end_undefvar :
    juliaEvalRef witnessRefEnd = .scalar 30 ∧
    testInferredEvalRef witnessRefEnd = .undefVarError "end" := by
  decide

/-- Witness 2: `@inferred v[begin]` throws `UndefVarError(:begin)` instead of returning `10`. -/
def witnessRefBegin : RefExpr := { arr := witnessVec, idx := .symBegin }

theorem witness_inferred_ref_begin_undefvar :
    juliaEvalRef witnessRefBegin = .scalar 10 ∧
    testInferredEvalRef witnessRefBegin = .undefVarError "begin" := by
  decide

/-- Witness 3: `@inferred v[1:end]` throws `UndefVarError(:end)` instead of returning `[10, 20, 30]`. -/
def witnessRefSliceEnd : RefExpr := { arr := witnessVec, idx := .range (.lit 1) .symEnd }

theorem witness_inferred_ref_slice_end_undefvar :
    juliaEvalRef witnessRefSliceEnd = .slice [10, 20, 30] ∧
    testInferredEvalRef witnessRefSliceEnd = .undefVarError "end" := by
  decide

/-- Positive control: `@inferred v[2]` agrees with Julia (`20`). -/
theorem control_inferred_ref_literal :
    juliaEvalRef { arr := witnessVec, idx := .lit 2 } = .scalar 20 ∧
    testInferredEvalRef { arr := witnessVec, idx := .lit 2 } = .scalar 20 := by
  decide

theorem InferredRefMatchesJulia_refuted :
    ¬ InferredRefMatchesJulia := by
  intro h
  have heq := h witnessRefEnd (by decide)
  have hw := witness_inferred_ref_end_undefvar
  rw [hw.1, hw.2] at heq
  cases heq

theorem InferredRefMatchesJuliaReasonable_refuted :
    ¬ InferredRefMatchesJuliaReasonable := by
  intro h
  have harr : ∀ x ∈ witnessRefEnd.arr, ReasonableInt x := by
    intro x hx
    simp only [witnessRefEnd, witnessVec, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  have hidx : witnessRefEnd.idx.reasonable := True.intro
  have heq := h witnessRefEnd (by decide) (by decide) harr hidx
  have hw := witness_inferred_ref_end_undefvar
  rw [hw.1, hw.2] at heq
  cases heq

end TestInferredRefBeginEnd

/-!
## Bug 7: `errorshow-inexacterror-union-nameof`

`Core.InexactError(name::Symbol, T, val)` (`base/boot.jl:539-543`, documented as
`InexactError(name::Symbol, T, val)` — "Cannot exactly convert `val` to type `T` in a method of
function `name`") accepts any Julia `Type` `T`, including `Union` types such as
`Union{Int, Float32}` and `Union{}`.

However, `Base.showerror(io::IO, ex::InexactError)` (`base/errorshow.jl:192-205`) unconditionally
calls `nameof(first(ex.args))`. Because `nameof` has no method for `Union` (`Union{Float32, Int64}`)
or `Core.TypeofBottom` (`Union{}`) — nor for non-type arguments — `showerror` itself crashes with
`MethodError(nameof, (Union{Float32, Int64},))`, masking the original `InexactError` during REPL
or stacktrace printing. In addition, 0-argument `InexactError(:convert)` crashes with
`ArgumentError("tuple must be non-empty")`, and 1-argument `InexactError(:convert, Int)` prints
the sole argument twice (`"InexactError: convert(Int64, Int64)"`).
-/
namespace ErrorShowInexactErrorUnionNameof

inductive JuliaArg where
  | dataType (name : String)
  | unionType (members : List String)
  | bottomType
  | valRepr (s : String)
  deriving DecidableEq, Repr

def JuliaArg.isType : JuliaArg → Bool
  | .dataType _ => true
  | .unionType _ => true
  | .bottomType => true
  | .valRepr _ => false

def JuliaArg.showStr : JuliaArg → String
  | .dataType n => n
  | .unionType ms => "Union{" ++ String.intercalate ", " ms ++ "}"
  | .bottomType => "Union{}"
  | .valRepr s => s

/-- `Base.nameof` succeeds on `DataType` (and `UnionAll`/`Module`), but throws `MethodError` on
`Union`, `Core.TypeofBottom` (`Union{}`), and non-type values. -/
def juliaNameof : JuliaArg → Option String
  | .dataType n => some n
  | .unionType _ => none
  | .bottomType => none
  | .valRepr _ => none

def JuliaArg.reasonable : JuliaArg → Prop
  | .dataType n => ReasonableInt (n.length : Int) ∧ n.length ≤ 64
  | .unionType ms => ReasonableInt (ms.length : Int) ∧ ms.length ≤ 8
  | .bottomType => True
  | .valRepr s => ReasonableInt (s.length : Int) ∧ s.length ≤ 64

structure InexactErr where
  func : String
  args : List JuliaArg
  deriving DecidableEq, Repr

inductive ShowErrorOutcome where
  | ok (text : String)
  | methodErrorNameof (argStr : String)
  | emptyTupleArgError
  deriving DecidableEq, Repr

/-!
Julia source: base/errorshow.jl:192-205 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function showerror(io::IO, ex::InexactError)
    print(io, "InexactError: ", ex.func, '(')
    T = first(ex.args)
    nameof(T) === ex.func || print(io, T, ", ")
    # `join` calls `string` on its arguments, which shadows the size of e.g. Inf16
    # as `string(Inf16) == "Inf"` instead of "Inf16". Thus we cannot use `join` here.
    for arg in ex.args[2:end-1]
        show(io, arg)
        print(io, ", ")
    end
    show(io, ex.args[end])
    print(io, ")")
    Experimental.show_error_hints(io, ex)
end
```
-/
def joinMid : List JuliaArg → String
  | [] => ""
  | a :: rest => a.showStr ++ ", " ++ joinMid rest

def lastArg (default : JuliaArg) : List JuliaArg → JuliaArg
  | [] => default
  | [x] => x
  | _ :: rest => lastArg default rest

def juliaShowErrorInexact (ex : InexactErr) : ShowErrorOutcome :=
  match ex.args with
  | [] => .emptyTupleArgError
  | t :: rest =>
    match juliaNameof t with
    | none => .methodErrorNameof t.showStr
    | some tn =>
      let prefixStr := "InexactError: " ++ ex.func ++ "("
      let typePart := if tn == ex.func then "" else t.showStr ++ ", "
      let midPart := joinMid rest.dropLast
      let lastPart := (lastArg t rest).showStr
      .ok (prefixStr ++ typePart ++ midPart ++ lastPart ++ ")")

/-- Public-API contract (`base/errorshow.jl`, `InexactError(name::Symbol, T, val)` docstring):
`showerror(io, InexactError(name, T, val))` must succeed (not throw `MethodError`) for every
documented 3-argument `InexactError(name, T, val)` where `T` is any valid Julia `Type` (including
`Union` types and `Union{}`). -/
def ShowErrorInexactSucceeds : Prop :=
  ∀ (ex : InexactErr),
    ex.args.length = 2 →
    (ex.args.head?.map JuliaArg.isType = some true) →
    ∃ s, juliaShowErrorInexact ex = .ok s

/-- Reasonable-input tier: short function name and small argument representations. -/
def ShowErrorInexactSucceedsReasonable : Prop :=
  ∀ (ex : InexactErr),
    ex.args.length = 2 →
    (ex.args.head?.map JuliaArg.isType = some true) →
    ReasonableInt (ex.func.length : Int) →
    ex.func.length ≤ 64 →
    (∀ a ∈ ex.args, a.reasonable) →
    ∃ s, juliaShowErrorInexact ex = .ok s

theorem ShowErrorInexactSucceedsReasonable_weaken :
    ShowErrorInexactSucceeds → ShowErrorInexactSucceedsReasonable := by
  intro h ex hlen hty _ _ _
  exact h ex hlen hty

/-- Witness 1: `InexactError(:convert, Union{Float32, Int64}, 1.5)`. -/
def witnessUnionInexact : InexactErr :=
  { func := "convert", args := [.unionType ["Float32", "Int64"], .valRepr "1.5"] }

theorem witness_union_inexact_methoderror :
    juliaShowErrorInexact witnessUnionInexact = .methodErrorNameof "Union{Float32, Int64}" := by
  decide

/-- Witness 2: `InexactError(:convert, Union{}, 1)`. -/
def witnessBottomInexact : InexactErr :=
  { func := "convert", args := [.bottomType, .valRepr "1"] }

theorem witness_bottom_inexact_methoderror :
    juliaShowErrorInexact witnessBottomInexact = .methodErrorNameof "Union{}" := by
  decide

/-- Witness 3: 1-arg `InexactError(:convert, Int64)` duplicates `Int64`. -/
theorem witness_onearg_inexact_duplicates :
    juliaShowErrorInexact { func := "convert", args := [.dataType "Int64"] } =
      .ok "InexactError: convert(Int64, Int64)" := by
  decide

/-- Witness 4: 0-arg `InexactError(:convert)` throws `ArgumentError` on `first(ex.args)`. -/
theorem witness_zeroarg_inexact_argerror :
    juliaShowErrorInexact { func := "convert", args := [] } = .emptyTupleArgError := by
  decide

/-- Positive controls: `InexactError(:Float64, Float64, 1 + 2im)` and `InexactError(:convert, Int64, 1.5)`. -/
theorem control_datatype_inexact_ok :
    juliaShowErrorInexact { func := "Float64", args := [.dataType "Float64", .valRepr "1 + 2im"] } =
      .ok "InexactError: Float64(1 + 2im)" ∧
    juliaShowErrorInexact { func := "convert", args := [.dataType "Int64", .valRepr "1.5"] } =
      .ok "InexactError: convert(Int64, 1.5)" := by
  decide

theorem ShowErrorInexactSucceeds_refuted :
    ¬ ShowErrorInexactSucceeds := by
  intro h
  obtain ⟨s, hs⟩ := h witnessUnionInexact (by decide) (by decide)
  rw [witness_union_inexact_methoderror] at hs
  cases hs

theorem ShowErrorInexactSucceedsReasonable_refuted :
    ¬ ShowErrorInexactSucceedsReasonable := by
  intro h
  have hargs : ∀ a ∈ witnessUnionInexact.args, a.reasonable := by
    intro a ha
    simp only [witnessUnionInexact, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> (dsimp only [JuliaArg.reasonable]; exact ⟨by decide, by decide⟩)
  obtain ⟨s, hs⟩ := h witnessUnionInexact (by decide) (by decide) (by decide) (by decide) hargs
  rw [witness_union_inexact_methoderror] at hs
  cases hs

end ErrorShowInexactErrorUnionNameof

/-!
## Bug 8: `dates-parse-components-duplicate-slot`

In `stdlib/Dates/src/parse.jl:38-97`, the `@generated function tryparsenext_core` allocates local
variable names via `value_names = Symbol[genvar(t) for t in tokens]` keyed solely by each
directive's target `Period` type (`Month` -> `:month`, `Year` -> `:year`, `Hour` -> `:hour`).
Whenever a `DateFormat` contains two directives mapping to the same `Period` type — such as
`DateFormat("u m")` (abbreviated month + numeric month), `DateFormat("yyyy-yyyy")`, or
`DateFormat("H I")` — both directives assign to the SAME local variable in the generated function
body, so the second directive silently overwrites the first before `return $(Expr(:tuple, value_names...))`.

As a result, `Dates.parse_components("Jan 2", DateFormat("u m"))` returns `Any[Month(2), Month(2)]`
instead of `Any[Month(1), Month(2)]`, and `Dates.parse_components("2020-2024", DateFormat("yyyy-yyyy"))`
returns `Any[Year(2024), Year(2024)]` instead of `Any[Year(2020), Year(2024)]`.
-/
namespace DatesParseComponentsDuplicateSlot

inductive PeriodKind where
  | year
  | month
  | day
  | hour
  | minute
  | second
  deriving DecidableEq, Repr

inductive Directive where
  | y | Y | m | u | U | d | H | I | M | S
  deriving DecidableEq, Repr

/-- `CONVERSION_SPECIFIERS` (`stdlib/Dates/src/io.jl:329-345`):
multiple format letters map to the same `Period` type (`y`/`Y` -> `Year`, `m`/`u`/`U` -> `Month`,
`H`/`I` -> `Hour`). -/
def Directive.periodKind : Directive → PeriodKind
  | .y | .Y => .year
  | .m | .u | .U => .month
  | .d => .day
  | .H | .I => .hour
  | .M => .minute
  | .S => .second

def defaultPeriodVal : PeriodKind → Int
  | .year | .month | .day => 1
  | .hour | .minute | .second => 0

def updateEnv (env : PeriodKind → Int) (k : PeriodKind) (v : Int) : PeriodKind → Int :=
  fun k' => if k' == k then v else env k'

/-!
Julia source: stdlib/Dates/src/parse.jl:38-97,354-371 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
@generated function tryparsenext_core(str::AbstractString, pos::Int, len::Int,
                                      df::DateFormat, raise::Bool=false)
    directives = _directives(df)
    letters = character_codes(directives)

    tokens = Type[CONVERSION_SPECIFIERS[letter] for letter in letters]
    value_names = Symbol[genvar(t) for t in tokens]
    value_defaults = Any[CONVERSION_DEFAULTS[t] for t in tokens]
    ...
    # Each DatePart directive assigns to `name = value_names[vi]`, which aliases
    # whenever two directives share the same `Period` type!
    ...
    @label done
    return $(Expr(:tuple, value_names...)), pos, num_parsed
end
```
-/
def runCoreAssignments (parsed : List (Directive × Int)) : PeriodKind → Int :=
  parsed.foldl (fun env dv => updateEnv env dv.1.periodKind dv.2) defaultPeriodVal

def juliaParseComponents (parsed : List (Directive × Int)) : List (PeriodKind × Int) :=
  let finalEnv := runCoreAssignments parsed
  parsed.map (fun dv => (dv.1.periodKind, finalEnv dv.1.periodKind))

/-- Reference specification: each directive slot in `DateFormat` yields its own parsed value
wrapped in its corresponding `Period` type, in directive order. -/
def expectedComponents (parsed : List (Directive × Int)) : List (PeriodKind × Int) :=
  parsed.map (fun dv => (dv.1.periodKind, dv.2))

/-- Public-API contract (`stdlib/Dates/src/parse.jl:347-353`):
`Dates.parse_components(str, df)` parses each `DatePart` directive in order and returns the
corresponding component values without silently clobbering earlier parsed values. -/
def ParseComponentsPreservesParsedValues : Prop :=
  ∀ (parsed : List (Directive × Int)),
    juliaParseComponents parsed = expectedComponents parsed

/-- Reasonable-input tier: small number of directives with reasonable parsed integer values. -/
def ParseComponentsPreservesParsedValuesReasonable : Prop :=
  ∀ (parsed : List (Directive × Int)),
    ReasonableInt (parsed.length : Int) →
    parsed.length ≤ 16 →
    (∀ dv ∈ parsed, ReasonableInt dv.2) →
    juliaParseComponents parsed = expectedComponents parsed

theorem ParseComponentsPreservesParsedValuesReasonable_weaken :
    ParseComponentsPreservesParsedValues → ParseComponentsPreservesParsedValuesReasonable := by
  intro h parsed _ _ _
  exact h parsed

/-- Witness 1: `Dates.parse_components("Jan 2", DateFormat("u m"))` -> `[Month(2), Month(2)]`. -/
def witnessMonthDup : List (Directive × Int) := [(.u, 1), (.m, 2)]

theorem witness_month_dup_clobbered :
    juliaParseComponents witnessMonthDup = [(.month, 2), (.month, 2)] ∧
    expectedComponents witnessMonthDup = [(.month, 1), (.month, 2)] := by
  decide

/-- Witness 2: `Dates.parse_components("2020-2024", DateFormat("yyyy-yyyy"))` -> `[Year(2024), Year(2024)]`. -/
def witnessYearDup : List (Directive × Int) := [(.y, 2020), (.y, 2024)]

theorem witness_year_dup_clobbered :
    juliaParseComponents witnessYearDup = [(.year, 2024), (.year, 2024)] ∧
    expectedComponents witnessYearDup = [(.year, 2020), (.year, 2024)] := by
  decide

/-- Witness 3: `Dates.parse_components("14 02", DateFormat("H I"))` -> `[Hour(2), Hour(2)]`. -/
def witnessHourDup : List (Directive × Int) := [(.H, 14), (.I, 2)]

theorem witness_hour_dup_clobbered :
    juliaParseComponents witnessHourDup = [(.hour, 2), (.hour, 2)] ∧
    expectedComponents witnessHourDup = [(.hour, 14), (.hour, 2)] := by
  decide

/-- Positive control: distinct `Period` types (`yyyy-mm-dd`) are preserved intact. -/
theorem control_distinct_periods_ok :
    juliaParseComponents [(.y, 2024), (.m, 1), (.d, 15)] =
      expectedComponents [(.y, 2024), (.m, 1), (.d, 15)] := by
  decide

theorem ParseComponentsPreservesParsedValues_refuted :
    ¬ ParseComponentsPreservesParsedValues := by
  intro h
  have heq := h witnessMonthDup
  have hw := witness_month_dup_clobbered
  rw [hw.1, hw.2] at heq
  cases heq

theorem ParseComponentsPreservesParsedValuesReasonable_refuted :
    ¬ ParseComponentsPreservesParsedValuesReasonable := by
  intro h
  have hvals : ∀ dv ∈ witnessMonthDup, ReasonableInt dv.2 := by
    intro dv hdv
    simp only [witnessMonthDup, List.mem_cons, List.not_mem_nil, or_false] at hdv
    rcases hdv with rfl | rfl <;> decide
  have heq := h witnessMonthDup (by decide) (by decide) hvals
  have hw := witness_month_dup_clobbered
  rw [hw.1, hw.2] at heq
  cases heq

end DatesParseComponentsDuplicateSlot

/-!
## Bug 9: `test-macro-kwarg-unvalidated`

In `stdlib/Test/src/Test.jl:536-541`, `macro test(ex, kws...)` extracts `broken`, `skip`, and
`context` options before calling `test_expr!` by indexing `kw.args[1]` and `kw.args[2]` without
checking `isa(kw, Expr) && kw.head === :(=)` (unlike both `test_expr!` at line 452 and
`macro test_broken` at line 603, which do check `isa(kw, Expr) && kw.head === :(=)`).

As a result:
1. Non-assignment expressions whose first `args` entry happens to be `:broken` or `:skip` — such as
   `@test 1 == 2 broken(true)` (`Expr(:call, :broken, true)`), `@test 1 == 2 broken && true`
   (`Expr(:&&, :broken, true)`), or `@test 1 == 2 skip(true)` (`Expr(:call, :skip, true)`) — are
   silently accepted as `broken=true` or `skip=true`, turning a failing test into a passing
   `Test.Broken` / `Skipped` result instead of reporting an invalid macro call error.
2. A bare symbol argument such as `@test 1 == 1 foo` crashes macro expansion with `FieldError`
   (`type Symbol has no field args`).
3. A 0-argument call `@test 1 == 2 broken()` crashes macro expansion with `BoundsError` on
   `kw.args[2]`.
-/
namespace TestMacroKwargUnvalidated

inductive MacroArg where
  | assign (lhs : String) (rhs : Bool)
  | call1 (fn : String) (arg : Bool)
  | call0 (fn : String)
  | andExpr (lhs : String) (rhs : Bool)
  | bareSym (name : String)
  deriving DecidableEq, Repr

def MacroArg.isValidKw : MacroArg → Bool
  | .assign _ _ => true
  | _ => false

def MacroArg.arg1? : MacroArg → Option String
  | .assign lhs _ => some lhs
  | .call1 fn _ => some fn
  | .call0 fn => some fn
  | .andExpr lhs _ => some lhs
  | .bareSym _ => none

def MacroArg.arg2? : MacroArg → Option Bool
  | .assign _ rhs => some rhs
  | .call1 _ arg => some arg
  | .call0 _ => none
  | .andExpr _ rhs => some rhs
  | .bareSym _ => none

inductive MacroOutcome where
  | passTest
  | failTest
  | brokenResult
  | skippedResult
  | invalidMacroCallError
  | fieldErrorNoArgs
  | boundsErrorIdx2
  deriving DecidableEq, Repr

/-!
Julia source: stdlib/Test/src/Test.jl:536-568 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
macro test(ex, kws...)
    # Collect the broken/skip/context keywords and remove them from the rest of keywords
    broken = [kw.args[2] for kw in kws if kw.args[1] === :broken]
    skip = [kw.args[2] for kw in kws if kw.args[1] === :skip]
    context = [kw.args[2] for kw in kws if kw.args[1] === :context]
    kws = filter(kw -> kw.args[1] ∉ (:skip, :broken, :context), kws)
    ...
    test_expr!("@test", ex, kws...)
```
Contrast with `macro test_broken` 60 lines later (`stdlib/Test/src/Test.jl:603-604`):
```julia
    context = [kw.args[2] for kw in kws if isa(kw, Expr) && kw.head === :(=) && kw.args[1] === :context]
```
-/
def extractNamed (target : String) : List MacroArg → Option (Option (List Bool))
  | [] => some (some [])
  | kw :: rest =>
    match kw.arg1? with
    | none => none -- FieldError(Symbol, :args)
    | some k1 =>
      if k1 == target then
        match kw.arg2? with
        | none => some none -- BoundsError at kw.args[2]
        | some v =>
          match extractNamed target rest with
          | none => none
          | some none => some none
          | some (some vs) => some (some (v :: vs))
      else
        extractNamed target rest

def filterOtherKws : List MacroArg → Option (List MacroArg)
  | [] => some []
  | kw :: rest =>
    match kw.arg1? with
    | none => none
    | some k1 =>
      match filterOtherKws rest with
      | none => none
      | some rest' =>
        if k1 == "skip" || k1 == "broken" || k1 == "context" then
          some rest'
        else
          some (kw :: rest')

def juliaTestMacro (exprVal : Bool) (kws : List MacroArg) : MacroOutcome :=
  match extractNamed "broken" kws with
  | none => .fieldErrorNoArgs
  | some none => .boundsErrorIdx2
  | some (some brokenVals) =>
    match extractNamed "skip" kws with
    | none => .fieldErrorNoArgs
    | some none => .boundsErrorIdx2
    | some (some skipVals) =>
      match filterOtherKws kws with
      | none => .fieldErrorNoArgs
      | some remKws =>
        if brokenVals.length > 1 || skipVals.length > 1 then
          .invalidMacroCallError
        else if !skipVals.isEmpty && !brokenVals.isEmpty then
          .invalidMacroCallError
        else if remKws.any (fun kw => !kw.isValidKw) then
          .invalidMacroCallError
        else
          match skipVals with
          | true :: _ => .skippedResult
          | _ =>
            match brokenVals with
            | true :: _ => if exprVal then .failTest else .brokenResult
            | _ => if exprVal then .passTest else .failTest

/-- Public-API contract (`stdlib/Test/src/Test.jl:448-459,463-468,603`):
Every extra argument to `@test ex kws...` must be a keyword assignment `key=val`; any non-assignment
argument must be rejected with an `"invalid test macro call"` error rather than silently changing
test outcomes or crashing with `FieldError`/`BoundsError`. -/
def TestMacroRejectsNonAssignKws : Prop :=
  ∀ (exprVal : Bool) (kws : List MacroArg),
    (∃ kw ∈ kws, !kw.isValidKw) →
    juliaTestMacro exprVal kws = .invalidMacroCallError

/-- Reasonable-input tier: ordinary short `@test` macro call (`kws.length ≤ 16`, `ReasonableInt`). -/
def TestMacroRejectsNonAssignKwsReasonable : Prop :=
  ∀ (exprVal : Bool) (kws : List MacroArg),
    ReasonableInt (kws.length : Int) →
    kws.length ≤ 16 →
    (∃ kw ∈ kws, !kw.isValidKw) →
    juliaTestMacro exprVal kws = .invalidMacroCallError

theorem TestMacroRejectsNonAssignKwsReasonable_weaken :
    TestMacroRejectsNonAssignKws → TestMacroRejectsNonAssignKwsReasonable := by
  intro h ev kws _ _ hbad
  exact h ev kws hbad

/-- Witness 1: `@test 1 == 2 broken(true)` silently passes as `Test.Broken`! -/
theorem witness_broken_call_silently_passes :
    juliaTestMacro false [.call1 "broken" true] = .brokenResult := by
  decide

/-- Witness 2: `@test 1 == 2 broken && true` silently passes as `Test.Broken`! -/
theorem witness_broken_and_silently_passes :
    juliaTestMacro false [.andExpr "broken" true] = .brokenResult := by
  decide

/-- Witness 3: `@test 1 == 2 skip(true)` silently skips a failing test! -/
theorem witness_skip_call_silently_skips :
    juliaTestMacro false [.call1 "skip" true] = .skippedResult := by
  decide

/-- Witness 4: `@test 1 == 1 foo` crashes with `FieldError(Symbol, :args)`. -/
theorem witness_bare_sym_fielderror :
    juliaTestMacro true [.bareSym "foo"] = .fieldErrorNoArgs := by
  decide

/-- Witness 5: `@test 1 == 2 broken()` crashes with `BoundsError` on `kw.args[2]`. -/
theorem witness_broken_zeroarg_boundserror :
    juliaTestMacro false [.call0 "broken"] = .boundsErrorIdx2 := by
  decide

/-- Positive controls: valid `broken=true` and non-special invalid `foo(true)`. -/
theorem control_valid_and_other_kw :
    juliaTestMacro false [.assign "broken" true] = .brokenResult ∧
    juliaTestMacro false [.call1 "foo" true] = .invalidMacroCallError := by
  decide

theorem TestMacroRejectsNonAssignKws_refuted :
    ¬ TestMacroRejectsNonAssignKws := by
  intro h
  have hbad : ∃ kw ∈ [MacroArg.call1 "broken" true], !kw.isValidKw :=
    ⟨MacroArg.call1 "broken" true, by simp, by decide⟩
  have heq := h false [MacroArg.call1 "broken" true] hbad
  rw [witness_broken_call_silently_passes] at heq
  cases heq

theorem TestMacroRejectsNonAssignKwsReasonable_refuted :
    ¬ TestMacroRejectsNonAssignKwsReasonable := by
  intro h
  have hbad : ∃ kw ∈ [MacroArg.call1 "broken" true], !kw.isValidKw :=
    ⟨MacroArg.call1 "broken" true, by simp, by decide⟩
  have heq := h false [MacroArg.call1 "broken" true] (by decide) (by decide) hbad
  rw [witness_broken_call_silently_passes] at heq
  cases heq

end TestMacroKwargUnvalidated

end JuliaLean.Proofs.Bugs.DatesTestShow
