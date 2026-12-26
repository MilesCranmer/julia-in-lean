import JuliaLean.Compiler.src.utilities
import JuliaLean.Compiler.src.effects

/-!
The result-caching decisions of `Compiler/src/typeinfer.jl`: whether a result gets the
constant-return ABI (`is_result_constabi_eligible`, `result_is_constabi`), and whether the
optimized or inferred source is kept, dropped or compressed for the global cache
(`discard_optimized_result`, `maybe_compress_codeinfo`). Only these pure decisions are modelled,
not the rest of the file.

The interpreter hooks they call (`may_discard_trees`, `cache_owner`, `may_compress`) and the
runtime queries (`jl_generating_output`, `isa_compileable_sig(mi)`, `is_inlineable(ci)`,
`jl_image_drops_source`) are inputs.
-/

namespace JuliaLean.Compiler

open JuliaLean.C

/-- `InlineCostType` is `UInt16`; `MAX_INLINE_COST = typemax(InlineCostType)`
(`Compiler/src/types.jl:11-13`). -/
def MAX_INLINE_COST : Nat := 65535

/-- `is_result_constabi_eligible(result)`, on the fields it reads: `result.result` and
`result.ipo_effects`.

Julia source: Compiler/src/typeinfer.jl:578-581 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function is_result_constabi_eligible(result::InferenceResult)
    result_type = result.result
    return isa(result_type, Const) && is_foldable_nothrow(result.ipo_effects) && is_inlineable_constant(result_type.val)
end
```
-/
def isResultConstabiEligible (n : Nat) (E : CEnv) (C : ConstLayout) (resultType : LElt)
    (ipoEffects : Effects) : CM Bool := do
  let .const val := resultType | return false
  if !isFoldableNothrow ipoEffects then return false
  isInlineableConstant n E C val

/-- `result_is_constabi(interp, result)`, with `mayDiscardTrees = may_discard_trees(interp)`.

Julia source: Compiler/src/typeinfer.jl:1709-1710 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
result_is_constabi(interp::AbstractInterpreter, result::InferenceResult) =
    may_discard_trees(interp) && is_result_constabi_eligible(result)
```
-/
def resultIsConstabi (n : Nat) (E : CEnv) (C : ConstLayout) (mayDiscardTrees : Bool)
    (resultType : LElt) (ipoEffects : Effects) : CM Bool := do
  if !mayDiscardTrees then return false
  isResultConstabiEligible n E C resultType ipoEffects

/-- `keep_source_for_output(mi)`, with `generatingOutput = jl_generating_output() != 0` and
`compileableSig = isa_compileable_sig(mi)` (only read when generating output).

Julia source: Compiler/src/typeinfer.jl:684-689 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
# The source of every compileable signature is kept while generating output, so that
# collecting the code for the image does not infer it again. A cache without native
# code stores it, or loading it means inferring them all again. Caches with native
# code drop it on save (see should_store_source in staticdata.c).
keep_source_for_output(mi::MethodInstance) =
    ccall(:jl_generating_output, Cint, ()) != 0 && isa_compileable_sig(mi)
```
-/
def keepSourceForOutput (generatingOutput : Bool) (compileableSig : Unit → Bool) : Bool :=
  generatingOutput && compileableSig ()

/-- `discard_optimized_result(interp, mi, inlining_cost)`

Julia source: Compiler/src/typeinfer.jl:677-682 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function discard_optimized_result(interp::AbstractInterpreter, mi::MethodInstance, inlining_cost::InlineCostType)
    may_discard_trees(interp) || return false
    inlining_cost == MAX_INLINE_COST || return false
    keep_source_for_output(mi) && return false
    return true
end
```
-/
def discardOptimizedResult (mayDiscardTrees generatingOutput : Bool)
    (compileableSig : Unit → Bool) (inliningCost : Nat) : Bool :=
  if !mayDiscardTrees then false
  else if inliningCost != MAX_INLINE_COST then false
  else if keepSourceForOutput generatingOutput compileableSig then false
  else true

/-- What `maybe_compress_codeinfo` returns: the `CodeInfo` itself, `nothing`, or the compressed
`String` (`jl_compress_ir`). -/
inductive CompressResult where
  | codeinfo
  | nothing_
  | compressed
  deriving Repr, BEq, Inhabited

/-- `maybe_compress_codeinfo(interp, mi, ci, ipo_effects)`, with `isMethod = isa(mi.def, Method)`,
`inlineable = is_inlineable(ci)`, `ownerIsNothing = cache_owner(interp) === nothing` and
`imageDropsSource = jl_image_drops_source(def, encode_effects(ipo_effects)) != 0`.

Julia source: Compiler/src/typeinfer.jl:691-711 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function maybe_compress_codeinfo(interp::AbstractInterpreter, mi::MethodInstance, ci::CodeInfo,
                                 ipo_effects::Effects)
    def = mi.def
    isa(def, Method) || return ci # don't compress toplevel code
    can_discard_trees = may_discard_trees(interp)
    inlineable = is_inlineable(ci)
    if can_discard_trees && !inlineable
        keep_source_for_output(mi) || return nothing
        # Compressing adds roots to the method, which the image keeps even if it drops
        # the source, so keep source that it drops uncompressed.
        cache_owner(interp) === nothing &&
            ccall(:jl_image_drops_source, Cint, (Any, UInt32), def, encode_effects(ipo_effects)) != 0 &&
            return ci
    end
    # TODO: do we want to augment edges here with any :invoke targets that we got from inlining (such that we didn't have a direct edge to it already)?
    may_compress(interp) && return ccall(:jl_compress_ir, String, (Any, Any), def, ci)
    return ci
end
```
-/
def maybeCompressCodeinfo (isMethod mayDiscardTrees inlineable ownerIsNothing generatingOutput
    mayCompress : Bool) (compileableSig imageDropsSource : Unit → Bool) : CompressResult := Id.run do
  if !isMethod then return .codeinfo
  let canDiscardTrees := mayDiscardTrees
  if canDiscardTrees && !inlineable then
    if !keepSourceForOutput generatingOutput compileableSig then return .nothing_
    if ownerIsNothing && imageDropsSource () then return .codeinfo
  if mayCompress then return .compressed
  return .codeinfo

end JuliaLean.Compiler
