import JuliaLean.Compiler.src.stmtinfo

/-!
Models of the functions of `Compiler/src/typeinfer.jl` that use the edge lists of
`Compiler/src/stmtinfo.jl`: `compute_edges!`, which collects the edges of all statements, and
`ForwardToBackedgeIterator`, which reads them back to register backedges.
-/

namespace JuliaLean.Compiler.StmtInfo

open JuliaLean.Compiler.Reinfer

/-- `ForwardToBackedgeIterator`: the `(invokesig, item)` pairs that get a backedge, for the items
of an edge list from some index on. An item is a binding, a method instance or the method table.

Julia source: Compiler/src/typeinfer.jl:943-981 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function Base.iterate(it::ForwardToBackedgeIterator, i::Int = 1)
    edges = it.forward_edges
    i > length(edges) && return nothing
    while i ≤ length(edges)
        item = edges[i]
        if item isa PossiblyAmbiguous
            i += 1
            continue
        elseif item isa Int
            i += 2
            continue # ignore the query information if present but process the contents
        elseif isa(item, Method)
            # ignore `Method`-edges (from e.g. failed `abstract_call_method`)
            i += 1
            continue
        elseif isa(item, Core.Binding)
            return ((nothing, item), i + 1)
        end
        if isa(item, CodeInstance)
            item = get_ci_mi(item)
            return ((nothing, item), i + 1)
        elseif isa(item, MethodInstance) # regular dispatch
            return ((nothing, item), i + 1)
        else
            invokesig = item
            callee = edges[i+1]
            isa(callee, Method) && (i += 2; continue) # ignore `Method`-edges (from e.g. failed `abstract_call_method`)
            if isa(callee, MethodTable)
                # abstract dispatch (legacy style edges)
                return ((invokesig, callee), i + 2)
            else
                # `invoke` edge
                callee = isa(callee, CodeInstance) ? get_ci_mi(callee) : callee::MethodInstance
                return ((invokesig, callee), i + 2)
            end
        end
    end
    return nothing
end
```
-/
def forwardBackedges (env : EdgeEnv) : List Edge → Except String (List (Option Sig × Edge))
  | [] => pure []
  | .possiblyAmbiguous :: rest => forwardBackedges env rest
  | [.int _] => pure []
  | .int _ :: _ :: rest => forwardBackedges env rest
  | .method _ :: rest => forwardBackedges env rest
  | .binding b :: rest => do return (none, .binding b) :: (← forwardBackedges env rest)
  | .ci c :: rest => do return (none, .mi (env.ciMi c)) :: (← forwardBackedges env rest)
  | .mi m :: rest => do return (none, .mi m) :: (← forwardBackedges env rest)
  | .ty _ :: [] => jlThrow "BoundsError" "edges[i+1]"
  | .ty _ :: .method _ :: rest => forwardBackedges env rest
  | .ty t :: .methodTable :: rest => do
    return (some t, .methodTable) :: (← forwardBackedges env rest)
  | .ty t :: .ci c :: rest => do return (some t, .mi (env.ciMi c)) :: (← forwardBackedges env rest)
  | .ty t :: .mi m :: rest => do return (some t, .mi m) :: (← forwardBackedges env rest)
  | .ty _ :: _ :: _ => jlThrow "TypeError" "typeassert MethodInstance"
  | .methodTable :: _ | .proof _ :: _ => throw "unmodelled: an invoke signature that is not a type"

/-- The hashes of the types in an edge list, which `compute_edges!` puts in `seen`. -/
def seenHashes (env : EdgeEnv) (edges : List Edge) : List Nat :=
  edges.filterMap fun | .ty t => some (env.sigHash t) | _ => none

/-- `compute_edges!(sv)` on the `edges` and `stmt_info` of `sv`. `scanLimit` is
`STORE_BACKEDGES_SCAN_LIMIT`. The model leaves out the edges a generated function gives
(`sv.src.edges`), which are appended last.

Julia source: Compiler/src/typeinfer.jl:1076-1109 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function compute_edges!(sv::InferenceState)
    edges = sv.edges
    # An unseen hash rules out both the missing-method edge and the encoded lookup.
    # Removing a PossiblyAmbiguous marker shifts edges, so don't cache positions.
    seen = nothing
    threshold = STORE_BACKEDGES_SCAN_LIMIT
    for i in 1:length(sv.stmt_info)
        info = sv.stmt_info[i]
        info === NoCallInfo() && continue
        if info isa MethodMatchInfo
            if seen === nothing && length(edges) > threshold && !fully_covering(info)
                # Only rebuild after the list has doubled.
                threshold = 2 * length(edges)
                seen = IdSet{UInt}()
                for edge in edges
                    edge isa Type && push!(seen, edge_sig_hash(edge))
                end
            end
            _add_edges_impl(edges, info, #=mi_edge=#false, seen)
        else
            # Other CallInfos may add lookups without updating seen.
            seen = nothing
            add_edges!(edges, info)
        end
    end
    user_edges = sv.src.edges
    if user_edges isa Union{SimpleVector, Vector{Any}}
        user_edges === empty_edges || append!(edges, user_edges)
    elseif user_edges !== nothing
        # Generated functions in older packages store a narrowly typed vector here.
        append!(edges, user_edges::Vector)
    end
    nothing
end
```
-/
def computeEdges (env : EdgeEnv) (scanLimit : Nat) (edges : List Edge) (stmtInfo : List CallInfo) :
    Except String (List Edge) :=
  go edges none scanLimit stmtInfo
where
  /-- The loop over the statements. -/
  go : List Edge → Option (List Nat) → Nat → List CallInfo → Except String (List Edge)
    | edges, _, _, [] => pure edges
    | edges, seen, threshold, .noCall :: rest => go edges seen threshold rest
    | edges, seen, threshold, .methodMatch info :: rest => do
      let rebuild := seen.isNone && edges.length > threshold && !info.fullmatch
      let threshold := if rebuild then 2 * edges.length else threshold
      let seen := if rebuild then some (seenHashes env edges) else seen
      let (edges, seen) ← addMethodMatch env edges info false seen
      go edges seen threshold rest
    | edges, _, threshold, info :: rest => do go (← addEdges env edges info) none threshold rest

end JuliaLean.Compiler.StmtInfo
