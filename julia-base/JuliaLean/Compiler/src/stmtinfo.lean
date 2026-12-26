import JuliaLean.Compiler.src.reinfer.State

/-!
Model of the part of `Compiler/src/stmtinfo.jl` that records inference edges: how each `CallInfo`
adds its edges to the list of its caller, and how that list is flattened before it is cached. The
items are the `Edge`s that `reinfer.lean` reads back when an image is loaded.

An edge list is a `List Edge`. A Julia index `i` into it is a split into the items before `i`, last
one first (`pre`), and the items from `i` on. Method instances, code instances and methods are ids,
and what these functions read from them comes from an `EdgeEnv`.
-/

namespace JuliaLean.Compiler.StmtInfo

open JuliaLean.Compiler.Reinfer

/-- What the edge functions read from the runtime objects. -/
structure EdgeEnv where
  /-- `get_ci_mi(ci)`. -/
  ciMi : Nat → Nat
  /-- `mi.def`, a `Method`. -/
  miDef : Nat → Nat
  /-- `mi.specTypes`. -/
  miSpec : Nat → Sig
  /-- `m.sig`. -/
  methodSig : Nat → Sig
  /-- `a == b` on types. -/
  tyEq : Sig → Sig → Bool
  /-- `a === b` on types. -/
  tyEgal : Sig → Sig → Bool
  /-- `edge_sig_hash(sig)` (`Compiler/src/stmtinfo.jl:62-64`), the C function `jl_type_hash`. -/
  sigHash : Sig → Nat
  /-- `proof.edges` of a `LocalInferenceProof`. -/
  proofEdges : Nat → List Edge

/-- An object used as a key: its kind and id. Types and `Int`s are never keys here. -/
def key? : Edge → Option (Nat × Nat)
  | .ci c => some (0, c)
  | .mi m => some (1, m)
  | .method u => some (2, u)
  | .binding b => some (3, b)
  | .methodTable => some (4, 0)
  | .proof p => some (5, p)
  | .possiblyAmbiguous => some (6, 0)
  | .int _ | .ty _ => none

/-- `a === b` for two objects that are not types or `Int`s. -/
def sameObj (a b : Edge) : Bool := (key? a).isSome && key? a == key? b

/-- The method instance of a `MethodInstance` or `CodeInstance` edge. -/
def miOf (env : EdgeEnv) : Edge → Option Nat
  | .ci c => some (env.ciMi c)
  | .mi m => some m
  | _ => none

/-- `edges[i-1] isa Type`; `prev` is `none` for `i == 1`. -/
def prevIsType : Option Edge → Bool
  | some (.ty _) => true
  | _ => false

/-- `edges[i-1] isa Type && edges[i-1] == atype`. -/
def prevIsSig (env : EdgeEnv) (atype : Sig) : Option Edge → Bool
  | some (.ty t) => env.tyEq t atype
  | _ => false

/-- `remove_possibly_ambiguous!(edges, i)` on the items before `i`, last one first.

Julia source: Compiler/src/stmtinfo.jl:363-369 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function remove_possibly_ambiguous!(edges::Vector{Any}, i::Int)
    # upgrade to an edge that is not possibly-ambiguous (stronger)
    if i > 1 && edges[i - 1] isa PossiblyAmbiguous
        deleteat!(edges, i - 1)
    end
    return nothing
end
```
-/
def removePossiblyAmbiguous : List Edge → List Edge
  | .possiblyAmbiguous :: pre => pre
  | pre => pre

/-- The `while` loop that `add_one_edge!`, `add_invoke_edge!` and `add_inlining_edge!` share. It
steps over a whole encoded lookup group at an `Int`. At any other item, `hit edges[i-1] edges[i]`
says whether the edge is found: the item to leave at `i`, and whether to call
`remove_possibly_ambiguous!(edges, i)`. The answer is `none` when nothing was found. -/
def scanEdges (hit : Option Edge → Edge → Option (Edge × Bool)) :
    (pre rest : List Edge) → Option (List Edge)
  | _, [] => none
  | pre, .int k :: rest =>
    scanEdges hit ((rest.take (k.natAbs + 1)).reverse ++ .int k :: pre) (rest.drop (k.natAbs + 1))
  | pre, e :: rest =>
    match hit pre.head? e with
    | some (e', strip) =>
      some ((if strip then removePossiblyAmbiguous pre else pre).reverse ++ e' :: rest)
    | none => scanEdges hit (e :: pre) rest
termination_by _ rest => rest.length
decreasing_by all_goals simp_wf; try omega

/-- The test in `add_one_edge!(edges, edge::MethodInstance, possibly_ambiguous)`. -/
def oneHitMI (env : EdgeEnv) (edge : Nat) (possiblyAmbiguous : Bool) (prev : Option Edge)
    (e : Edge) : Option (Edge × Bool) :=
  if miOf env e == some edge && !prevIsType prev then some (e, !possiblyAmbiguous) else none

/-- The items `add_one_edge!` pushes when it finds no edge. -/
def oneNew (edge : Edge) (possiblyAmbiguous : Bool) : List Edge :=
  if possiblyAmbiguous then [.possiblyAmbiguous, edge] else [edge]

/-- `add_one_edge!(edges, edge::MethodInstance, possibly_ambiguous)`

Julia source: Compiler/src/stmtinfo.jl:371-387 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function add_one_edge!(edges::Vector{Any}, edge::MethodInstance, possibly_ambiguous::Bool=false)
    i = 1
    while i <= length(edges)
        edgeᵢ = edges[i]
        edgeᵢ isa Int && (i += 2 + abs(edgeᵢ); continue)
        edgeᵢ isa CodeInstance && (edgeᵢ = get_ci_mi(edgeᵢ))
        edgeᵢ isa MethodInstance || (i += 1; continue)
        if edgeᵢ === edge && !(i > 1 && edges[i-1] isa Type)
            possibly_ambiguous || remove_possibly_ambiguous!(edges, i)
            return # found existing covered edge
        end
        i += 1
    end
    possibly_ambiguous && push!(edges, PossiblyAmbiguous())
    push!(edges, edge)
    nothing
end
```
-/
def addOneEdgeMI (env : EdgeEnv) (edges : List Edge) (edge : Nat) (possiblyAmbiguous : Bool) :
    List Edge :=
  (scanEdges (oneHitMI env edge possiblyAmbiguous) [] edges).getD
    (edges ++ oneNew (.mi edge) possiblyAmbiguous)

/-- The test in `add_one_edge!(edges, edge::CodeInstance, possibly_ambiguous)`. -/
def oneHitCI (env : EdgeEnv) (edge : Nat) (possiblyAmbiguous : Bool) (prev : Option Edge)
    (e : Edge) : Option (Edge × Bool) :=
  if miOf env e == some (env.ciMi edge) && !prevIsType prev then
    match e with
    | .mi _ => some (.ci edge, !possiblyAmbiguous)
    | .ci c => if c == edge then some (e, !possiblyAmbiguous) else none
    | _ => none
  else none

/-- `add_one_edge!(edges, edge::CodeInstance, possibly_ambiguous)`

Julia source: Compiler/src/stmtinfo.jl:388-415 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function add_one_edge!(edges::Vector{Any}, edge::CodeInstance, possibly_ambiguous::Bool=false)
    i = 1
    while i <= length(edges)
        edgeᵢ_orig = edgeᵢ = edges[i]
        edgeᵢ isa Int && (i += 2 + abs(edgeᵢ); continue)
        edgeᵢ isa CodeInstance && (edgeᵢ = get_ci_mi(edgeᵢ))
        edgeᵢ isa MethodInstance || (i += 1; continue)
        if edgeᵢ === edge.def && !(i > 1 && edges[i-1] isa Type)
            if edgeᵢ_orig isa MethodInstance
                # found edge we can upgrade
                edges[i] = edge
                possibly_ambiguous || remove_possibly_ambiguous!(edges, i)
                return
            elseif edgeᵢ_orig === edge
                # Only the identical CodeInstance certifies the same inference proof.
                possibly_ambiguous || remove_possibly_ambiguous!(edges, i)
                return
            end
            # Different CodeInstances for the same MethodInstance may certify
            # different inference facts. Keep both, irrespective of whether their
            # current forward-edge streams happen to compare equal.
        end
        i += 1
    end
    possibly_ambiguous && push!(edges, PossiblyAmbiguous())
    push!(edges, edge)
    nothing
end
```
-/
def addOneEdgeCI (env : EdgeEnv) (edges : List Edge) (edge : Nat) (possiblyAmbiguous : Bool) :
    List Edge :=
  (scanEdges (oneHitCI env edge possiblyAmbiguous) [] edges).getD
    (edges ++ oneNew (.ci edge) possiblyAmbiguous)

/-- The test in `add_invoke_edge!(edges, atype, edge::Union{MethodInstance,Method})`. -/
def invokeHitMI (env : EdgeEnv) (atype : Sig) (edge : Edge) (prev : Option Edge) (e : Edge) :
    Option (Edge × Bool) :=
  let e' : Edge := match e with | .ci c => .mi (env.ciMi c) | e => e
  if (match e' with | .mi _ | .method _ => sameObj e' edge | _ => false) && prevIsSig env atype prev
  then some (e, false) else none

/-- `add_invoke_edge!(edges, atype, edge::Union{MethodInstance,Method})`

Julia source: Compiler/src/stmtinfo.jl:567-592 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function add_invoke_edge!(edges::Vector{Any}, @nospecialize(atype), edge::Union{MethodInstance,Method})
    i = 1
    while i <= length(edges)
        edgeᵢ = edges[i]
        if edgeᵢ isa Int
            i += 2 + abs(edgeᵢ)
            continue
        end
        edgeᵢ isa CodeInstance && (edgeᵢ = edgeᵢ.def)
        if !(edgeᵢ isa MethodInstance || edgeᵢ isa Method)
            i += 1
            continue
        end
        if edgeᵢ === edge
            i == 1 && (i += 1; continue)
            edge_minus_1 = edges[i - 1]
            if edge_minus_1 isa Type && edge_minus_1 == atype
                return # found existing covered edge
            end
        end
        i += 1
    end
    push!(edges, atype)
    push!(edges, edge)
    nothing
end
```
-/
def addInvokeEdgeMI (env : EdgeEnv) (edges : List Edge) (atype : Sig) (edge : Edge) : List Edge :=
  (scanEdges (invokeHitMI env atype edge) [] edges).getD (edges ++ [.ty atype, edge])

/-- The test in `add_invoke_edge!(edges, atype, edge::CodeInstance)`. -/
def invokeHitCI (env : EdgeEnv) (atype : Sig) (edge : Nat) (prev : Option Edge) (e : Edge) :
    Option (Edge × Bool) :=
  if prevIsSig env atype prev then
    match e with
    | .mi m => if m == env.ciMi edge then some (.ci edge, false) else none
    | .method u => if u == env.miDef (env.ciMi edge) then some (.ci edge, false) else none
    | .ci c => if c == edge then some (e, false) else none
    | _ => none
  else none

/-- `add_invoke_edge!(edges, atype, edge::CodeInstance)`

Julia source: Compiler/src/stmtinfo.jl:593-623 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function add_invoke_edge!(edges::Vector{Any}, @nospecialize(atype), edge::CodeInstance)
    i = 1
    while i <= length(edges)
        edgeᵢ_orig = edgeᵢ = edges[i]
        if edgeᵢ isa Int
            i += 2 + abs(edgeᵢ)
            continue
        end
        edgeᵢ isa CodeInstance && (edgeᵢ = edgeᵢ.def)
        if ((edgeᵢ isa MethodInstance && edgeᵢ === edge.def) ||
            (edgeᵢ isa Method && edgeᵢ === edge.def.def))
            i == 1 && (i += 1; continue)
            edge_minus_1 = edges[i - 1]
            if edge_minus_1 isa Type && edge_minus_1 == atype
                if edgeᵢ_orig isa MethodInstance || edgeᵢ_orig isa Method
                    # found edge we can upgrade
                    edges[i] = edge
                    return
                elseif edgeᵢ_orig === edge
                    return
                end
                # A distinct CodeInstance for the same MethodInstance may carry a
                # distinct proof, so retain it as a separate invoke edge.
            end
        end
        i += 1
    end
    push!(edges, atype)
    push!(edges, edge)
    nothing
end
```
-/
def addInvokeEdgeCI (env : EdgeEnv) (edges : List Edge) (atype : Sig) (edge : Nat) : List Edge :=
  (scanEdges (invokeHitCI env atype edge) [] edges).getD (edges ++ [.ty atype, .ci edge])

/-- The test in `add_inlining_edge!(edges, edge::MethodInstance)`. -/
def inlineHitMI (env : EdgeEnv) (edge : Nat) (_ : Option Edge) (e : Edge) : Option (Edge × Bool) :=
  match e with
  | .method u => if u == env.miDef edge then some (.mi edge, false) else none
  | .mi m => if m == edge then some (e, true) else none
  | .ci c => if env.ciMi c == edge then some (e, true) else none
  | _ => none

/-- `add_inlining_edge!(edges, edge::MethodInstance)`

Julia source: Compiler/src/stmtinfo.jl:625-650 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function add_inlining_edge!(edges::Vector{Any}, edge::MethodInstance)
    # check if we already have an edge to this code
    i = 1
    while i <= length(edges)
        edgeᵢ = edges[i]
        if edgeᵢ isa Int
            i += 2 + abs(edgeᵢ)
            continue
        end
        if edgeᵢ isa Method && edgeᵢ === edge.def
            # found edge we can upgrade
            edges[i] = edge
            return
        end
        edgeᵢ isa CodeInstance && (edgeᵢ = edgeᵢ.def)
        if edgeᵢ isa MethodInstance && edgeᵢ === edge
            remove_possibly_ambiguous!(edges, i)
            return # found existing covered edge
        end
        i += 1
    end
    # add_invoke_edge alone
    push!(edges, (edge.def::Method).sig)
    push!(edges, edge)
    nothing
end
```
-/
def addInliningEdgeMI (env : EdgeEnv) (edges : List Edge) (edge : Nat) : List Edge :=
  (scanEdges (inlineHitMI env edge) [] edges).getD
    (edges ++ [.ty (env.methodSig (env.miDef edge)), .mi edge])

/-- The test in `add_inlining_edge!(edges, edge::CodeInstance)`. -/
def inlineHitCI (env : EdgeEnv) (edge : Nat) (_ : Option Edge) (e : Edge) : Option (Edge × Bool) :=
  match e with
  | .method u => if u == env.miDef (env.ciMi edge) then some (.ci edge, false) else none
  | .mi m => if m == env.ciMi edge then some (.ci edge, true) else none
  | .ci c => if c == edge then some (e, true) else none
  | _ => none

/-- `add_inlining_edge!(edges, edge::CodeInstance)`

Julia source: Compiler/src/stmtinfo.jl:651-684 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function add_inlining_edge!(edges::Vector{Any}, edge::CodeInstance)
    # check if we already have an edge to this code
    i = 1
    while i <= length(edges)
        edgeᵢ = edges[i]
        if edgeᵢ isa Int
            i += 2 + abs(edgeᵢ)
            continue
        end
        if edgeᵢ isa Method && edgeᵢ === edge.def.def
            # found edge we can upgrade
            edges[i] = edge
            return
        end
        if edgeᵢ isa MethodInstance && edgeᵢ === edge.def
            # found edge we can upgrade
            edges[i] = edge
            remove_possibly_ambiguous!(edges, i)
            return
        end
        if edgeᵢ === edge
            # found the identical existing edge
            remove_possibly_ambiguous!(edges, i)
            return
        end
        # A distinct CodeInstance for the same MethodInstance may carry a
        # distinct proof, so do not deduplicate it by `def` alone.
        i += 1
    end
    # add_invoke_edge alone
    push!(edges, (get_ci_mi(edge).def::Method).sig)
    push!(edges, edge)
    nothing
end
```
-/
def addInliningEdgeCI (env : EdgeEnv) (edges : List Edge) (edge : Nat) : List Edge :=
  (scanEdges (inlineHitCI env edge) [] edges).getD
    (edges ++ [.ty (env.methodSig (env.miDef (env.ciMi edge))), .ci edge])

/-- An `InferenceProof`: `Union{CodeInstance,LocalInferenceProof}`. -/
inductive Proof where
  | ci (id : Nat)
  | local_ (id : Nat)
  deriving Inhabited, DecidableEq, Repr

/-- `add_inference_proof!(edges, proof, paired_edge)`, both methods.

Julia source: Compiler/src/stmtinfo.jl:203-217 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function add_inference_proof!(edges::Vector{Any}, proof::CodeInstance,
                              @nospecialize(paired_edge=nothing))
    # This CI certifies the inferred facts of its defining method; it does not
    # necessarily represent ordinary dispatch on its MethodInstance signature
    # (for example, it may have been reached through `invoke`). Encode the proof
    # as an identity edge to that method, just as we do for an inlined CI.
    proof === paired_edge || add_inlining_edge!(edges, proof)
    return nothing
end

function add_inference_proof!(edges::Vector{Any}, proof::LocalInferenceProof,
                              @nospecialize(paired_edge=nothing))
    any(edge -> edge === proof, edges) || push!(edges, proof)
    return nothing
end
```
-/
def addInferenceProof (env : EdgeEnv) (edges : List Edge) (proof : Proof) (paired : Option Edge) :
    List Edge :=
  match proof with
  | .ci c => if (paired.map (sameObj (.ci c))).getD false then edges else addInliningEdgeCI env edges c
  | .local_ p => if edges.any (sameObj (.proof p)) then edges else edges ++ [.proof p]

/-- An `InferredCallResult`: its `edge` and its `proof` field. -/
structure ResultR where
  edge : Option Nat
  proof : Option Proof
  deriving Inhabited, Repr

/-- `inference_proof(result)`. A result without an edge has a proof (asserted by its constructor).

Julia source: Compiler/src/stmtinfo.jl:58-60 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
inference_proof(result::ConcreteResult) =
    result.proof === nothing ? result.edge::CodeInstance : result.proof
inference_proof(result::SemiConcreteResult) = something(result.proof, result.edge)
```
-/
def inferenceProof (r : ResultR) : Except String Proof :=
  match r.proof, r.edge with
  | some p, _ => pure p
  | none, some c => pure (.ci c)
  | none, none => jlThrow "TypeError" "typeassert CodeInstance"

/-- `add_result_proof!(edges, result, paired_edge)`

Julia source: Compiler/src/stmtinfo.jl:219-224 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function add_result_proof!(edges::Vector{Any}, result::Union{Nothing,InferredCallResult},
                           @nospecialize(paired_edge=nothing))
    result === nothing && return nothing
    add_inference_proof!(edges, inference_proof(result), paired_edge)
    return nothing
end
```
-/
def addResultProof (env : EdgeEnv) (edges : List Edge) (result : Option ResultR)
    (paired : Option Edge) : Except String (List Edge) := do
  let some r := result | return edges
  return addInferenceProof env edges (← inferenceProof r) paired

/-- A `Core.MethodMatch`: its method, its `spec_types`, and the method instance that
`specialize_method(match)` returns. -/
structure MatchR where
  method : Nat
  specTypes : Sig
  mi : Nat
  deriving Inhabited

/-- `MethodMatchInfo`, with `ambig` of its `MethodLookupResult`. The last three fields have one
item per match.

Julia source: Compiler/src/stmtinfo.jl:234-249 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
struct MethodMatchInfo <: CallInfo
    results::MethodLookupResult
    mt::MethodTable
    atype
    fullmatch::Bool
    edges::Vector{Union{Nothing,CodeInstance}}
    needs_mi_edges::BitVector
    call_results::Vector{Union{Nothing,InferredCallResult}}
    function MethodMatchInfo(
        results::MethodLookupResult, mt::MethodTable, @nospecialize(atype), fullmatch::Bool)
        edges = fill!(Vector{Union{Nothing,CodeInstance}}(undef, length(results)), nothing)
        needs_mi_edges = falses(length(results))
        call_results = fill!(Vector{Union{Nothing,InferredCallResult}}(undef, length(results)), nothing)
        return new(results, mt, atype, fullmatch, edges, needs_mi_edges, call_results)
    end
end
```
-/
structure MatchInfo where
  results : List MatchR
  ambig : Bool
  atype : Sig
  fullmatch : Bool
  edges : List (Option Nat)
  needsMiEdges : List Bool
  callResults : List (Option ResultR)
  deriving Inhabited

/-- `method_match_edge(info, i, mi_edge)` for a 0-based `i`.

Julia source: Compiler/src/stmtinfo.jl:252-265 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function method_match_edge(info::MethodMatchInfo, i::Int, mi_edge::Bool)
    edge = info.edges[i]
    edge !== nothing && return edge
    match = info.results[i]
    # A proof-carrying result may carry facts about this specialization without an
    # executable CI of its own. The same is true when a scheduled call consumed
    # provisional SCC facts before a CI or local result was available. A completed
    # tombstone similarly carries its proof separately from the dispatch target. Keep
    # the MethodInstance as an invalidation target in these cases; a bare Method in an
    # encoded lookup is intentionally ignored by the backedge iterator and therefore
    # cannot certify those facts.
    return (mi_edge || info.needs_mi_edges[i] || info.call_results[i] !== nothing) ?
        specialize_method(match) : match.method
end
```
-/
def methodMatchEdge (info : MatchInfo) (i : Nat) (miEdge : Bool) : Edge :=
  match (info.edges[i]?).join with
  | some c => .ci c
  | none =>
    let m := info.results[i]!
    if miEdge || info.needsMiEdges[i]! || ((info.callResults[i]?).join).isSome then .mi m.mi
    else .method m.method

/-- The edges of all matches, in the order of the matches. -/
def matchEdges (info : MatchInfo) (miEdge : Bool) : List Edge :=
  (List.range info.results.length).map fun i => methodMatchEdge info i miEdge

/-- `find_encoded_lookup(edges, info, encoded_nmatches, mi_edge)`. For the Julia answer `i`, the
model returns the items before `i`, last one first, and the items from `i` on; `none` is 0.

Julia source: Compiler/src/stmtinfo.jl:267-292 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function find_encoded_lookup(edges::Vector{Any}, info::MethodMatchInfo,
                             encoded_nmatches::Int, mi_edge::Bool)
    i = 1
    while i <= length(edges)
        entry = edges[i]
        if entry isa Int
            n = abs(entry)
            next_i = i + 2 + n
            if next_i - 1 <= length(edges) && entry === encoded_nmatches &&
                    edges[i + 1] == info.atype
                matches = true
                for j = 1:n
                    if edges[i + 1 + j] !== method_match_edge(info, j, mi_edge)
                        matches = false
                        break
                    end
                end
                matches && return i
            end
            i = next_i
        else
            i += 1
        end
    end
    return 0
end
```
-/
def findEncodedLookup (env : EdgeEnv) (atype : Sig) (encoded : Int) (targets : List Edge) :
    (pre rest : List Edge) → Option (List Edge × List Edge)
  | _, [] => none
  | pre, .int k :: rest =>
    let group := rest.take (k.natAbs + 1)
    if group.length == k.natAbs + 1 && k == encoded &&
        (match group with
          | .ty t :: ts => env.tyEq t atype && ts.length == targets.length &&
              (ts.zip targets).all fun p => sameObj p.1 p.2
          | _ => false) then
      some (pre, .int k :: rest)
    else findEncodedLookup env atype encoded targets (group.reverse ++ .int k :: pre)
      (rest.drop (k.natAbs + 1))
  | pre, e :: rest => findEncodedLookup env atype encoded targets (e :: pre) rest
termination_by _ rest => rest.length
decreasing_by all_goals simp_wf; try omega

/-- `add_method_match_proofs!(edges, info, mi_edge)`

Julia source: Compiler/src/stmtinfo.jl:294-300 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function add_method_match_proofs!(edges::Vector{Any}, info::MethodMatchInfo,
                                  mi_edge::Bool)
    for i = 1:length(info.call_results)
        add_result_proof!(edges, info.call_results[i], method_match_edge(info, i, mi_edge))
    end
    return nothing
end
```
-/
def addMethodMatchProofs (env : EdgeEnv) (edges : List Edge) (info : MatchInfo) (miEdge : Bool) :
    Except String (List Edge) :=
  go edges info.callResults 0
where
  /-- The loop, from result `i` on. -/
  go : List Edge → List (Option ResultR) → Nat → Except String (List Edge)
    | es, [], _ => pure es
    | es, r :: rs, i => do
      go (← addResultProof env es r (some (methodMatchEdge info i miEdge))) rs (i + 1)

/-- `has_missing_edge(edges, atype)`

Julia source: Compiler/src/stmtinfo.jl:302-307 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function has_missing_edge(edges::Vector{Any}, @nospecialize(atype))
    for i in 2:length(edges)
        edges[i] === Core.methodtable && edges[i-1] == atype && return true
    end
    return false
end
```
-/
def hasMissingEdge (env : EdgeEnv) (atype : Sig) : List Edge → Bool
  | .ty t :: .methodTable :: rest => env.tyEq t atype || hasMissingEdge env atype (.methodTable :: rest)
  | _ :: rest => hasMissingEdge env atype rest
  | [] => false

/-- `_add_edges_impl(edges, info::MethodMatchInfo, mi_edge, seen)`: the new edge list and the new
`seen` set (`none` is `nothing`).

Julia source: Compiler/src/stmtinfo.jl:309-361 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function _add_edges_impl(edges::Vector{Any}, info::MethodMatchInfo, mi_edge::Bool=false,
                         seen::Union{Nothing,IdSet{UInt}}=nothing)
    new_lookup = false
    if !fully_covering(info)
        if seen !== nothing
            key = edge_sig_hash(info.atype)
            new_lookup = !(key in seen)
            new_lookup && push!(seen, key)
        end
        if new_lookup || !has_missing_edge(edges, info.atype)
            push!(edges, info.atype, Core.methodtable)
        end
    end
    nmatches = length(info.results)
    possibly_ambiguous = any_ambig(info)
    if nmatches == length(info.edges) == 1 && fully_covering(info)
        # try the optimized format for the representation, if possible and applicable
        # if this doesn't succeed, the backedge will be less precise,
        # but the forward edge will maintain the precision
        edge = info.edges[1]
        m = info.results[1]
        if edge === nothing
            mi = specialize_method(m) # don't allow `Method`-edge for this optimized format
            edge = mi
        else
            mi = edge.def::MethodInstance
        end
        if mi.specTypes === m.spec_types
            add_one_edge!(edges, edge, possibly_ambiguous)
            add_result_proof!(edges, info.call_results[1], edge)
            return nothing
        end
    end
    # add check for whether this lookup already existed in the edges list
    # encode nmatches as negative if fully_covers is false
    encoded_nmatches = fully_covering(info) ? nmatches : -nmatches
    groupidx = new_lookup ? 0 : find_encoded_lookup(edges, info, encoded_nmatches, mi_edge)
    if groupidx == 0
        possibly_ambiguous && push!(edges, PossiblyAmbiguous())
        push!(edges, encoded_nmatches, info.atype)
        for i = 1:nmatches
            edge = method_match_edge(info, i, mi_edge)
            if edge isa CodeInstance
                @assert edge.def.def === info.results[i].method
            end
            push!(edges, edge)
        end
    elseif !possibly_ambiguous
        remove_possibly_ambiguous!(edges, groupidx)
    end
    add_method_match_proofs!(edges, info, mi_edge)
    nothing
end
```
-/
def addMethodMatch (env : EdgeEnv) (edges : List Edge) (info : MatchInfo) (miEdge : Bool := false)
    (seen : Option (List Nat) := none) : Except String (List Edge × Option (List Nat)) := do
  let k := env.sigHash info.atype
  let newLookup := !info.fullmatch && (match seen with | some s => !s.contains k | none => false)
  let seen := if newLookup then seen.map (k :: ·) else seen
  let edges := if !info.fullmatch && (newLookup || !hasMissingEdge env info.atype edges) then
    edges ++ [.ty info.atype, .methodTable] else edges
  let nmatches := info.results.length
  if h : nmatches = 1 ∧ info.edges.length = 1 ∧ info.fullmatch = true then
    let m := info.results[0]'(by omega)
    let mi := match info.edges[0]'(by omega) with | some c => env.ciMi c | none => m.mi
    if env.tyEgal (env.miSpec mi) m.specTypes then
      let (edges, edge) := match info.edges[0]'(by omega) with
        | some c => (addOneEdgeCI env edges c info.ambig, Edge.ci c)
        | none => (addOneEdgeMI env edges m.mi info.ambig, Edge.mi m.mi)
      return (← addResultProof env edges (info.callResults[0]?).join (some edge), seen)
  let encoded : Int := if info.fullmatch then nmatches else -nmatches
  let targets := matchEdges info miEdge
  let found := if newLookup then none
    else findEncodedLookup env info.atype encoded targets [] edges
  let edges ← match found with
    | none =>
      if (targets.zip info.results).all fun (e, m) => match e with
          | .ci c => env.miDef (env.ciMi c) == m.method
          | _ => true then
        pure (edges ++ (if info.ambig then [.possiblyAmbiguous] else []) ++
          .int encoded :: .ty info.atype :: targets)
      else jlThrow "AssertionError" "edge.def.def === info.results[i].method"
    | some (pre, rest) =>
      pure ((if info.ambig then pre else removePossiblyAmbiguous pre).reverse ++ rest)
  return (← addMethodMatchProofs env edges info miEdge, seen)

/-- The `CallInfo` types that `add_edges_impl` has a method for, with the fields it reads. A
`CallMeta` stands for its `info`. `InvokeCallInfo` and `OpaqueClosureCallInfo` hold their match. -/
inductive CallInfo where
  | noCall
  | methodMatch (info : MatchInfo)
  | unionSplit (split : List MatchInfo)
  | methodResultPure (info : CallInfo)
  /-- `ApplyCallInfo`: the call, and per argument the `each` of its `AbstractIterationInfo`. -/
  | apply (call : CallInfo) (arginfo : List (Option (List CallInfo)))
  | unionSplitApply (infos : List CallInfo)
  | invokeCI (edge : Nat)
  | invoke (edge : Option Nat) (match_ : MatchR) (result : Option ResultR) (atype : Sig)
      (needsMiEdge : Bool)
  | opaqueClosure (edge : Option Nat) (match_ : MatchR) (result : Option ResultR)
      (needsMiEdge : Bool)
  | opaqueClosureCreate (unspec : CallInfo)
  | returnType (info : CallInfo)
  | finalizer (info : CallInfo)
  | modifyOp (info : CallInfo)
  | task (info : CallInfo)
  | virtualMatch (info : MatchInfo)
  | virtualSplit (split : List MatchInfo)
  | virtualInvoke (edge : Option Nat) (match_ : MatchR) (result : Option ResultR) (atype : Sig)
      (needsMiEdge : Bool)
  | globalAccess (b : Nat)
  deriving Inhabited

/-- `_add_edges_impl(edges, info::UnionSplitInfo, mi_edge)`

Julia source: Compiler/src/stmtinfo.jl:433-436 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
add_edges_impl(edges::Vector{Any}, info::UnionSplitInfo) =
    _add_edges_impl(edges, info)
_add_edges_impl(edges::Vector{Any}, info::UnionSplitInfo, mi_edge::Bool=false) =
    for split in info.split; _add_edges_impl(edges, split, mi_edge); end
```
-/
def addUnionSplit (env : EdgeEnv) (miEdge : Bool) :
    List Edge → List MatchInfo → Except String (List Edge)
  | edges, [] => pure edges
  | edges, split :: rest => do
    addUnionSplit env miEdge (← addMethodMatch env edges split miEdge).1 rest

/-- `_add_edges_impl(edges, info::InvokeCallInfo, mi_edge)`

Julia source: Compiler/src/stmtinfo.jl:557-566 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function _add_edges_impl(edges::Vector{Any}, info::InvokeCallInfo, mi_edge::Bool=false)
    edge = info.edge
    if edge === nothing
        edge = (mi_edge || info.needs_mi_edge || info.result !== nothing) ?
            specialize_method(info.match) : info.match.method
    end
    add_invoke_edge!(edges, info.atype, edge)
    add_result_proof!(edges, info.result, edge)
    nothing
end
```
-/
def addInvoke (env : EdgeEnv) (edges : List Edge) (edge : Option Nat) (m : MatchR)
    (result : Option ResultR) (atype : Sig) (needsMiEdge miEdge : Bool) :
    Except String (List Edge) :=
  match edge with
  | some c => addResultProof env (addInvokeEdgeCI env edges atype c) result (some (.ci c))
  | none =>
    let e : Edge := if miEdge || needsMiEdge || result.isSome then .mi m.mi else .method m.method
    addResultProof env (addInvokeEdgeMI env edges atype e) result (some e)

/-- `add_edges_impl(edges, info::OpaqueClosureCallInfo)`

Julia source: Compiler/src/stmtinfo.jl:708-718 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function add_edges_impl(edges::Vector{Any}, info::OpaqueClosureCallInfo)
    edge = info.edge
    if edge === nothing && (info.needs_mi_edge || info.result !== nothing)
        edge = specialize_method(info.match)
    end
    if edge !== nothing
        add_one_edge!(edges, edge)
    end
    add_result_proof!(edges, info.result, edge)
    nothing
end
```
-/
def addOpaqueClosure (env : EdgeEnv) (edges : List Edge) (edge : Option Nat) (m : MatchR)
    (result : Option ResultR) (needsMiEdge : Bool) : Except String (List Edge) :=
  match edge with
  | some c => addResultProof env (addOneEdgeCI env edges c false) result (some (.ci c))
  | none =>
    if needsMiEdge || result.isSome then
      addResultProof env (addOneEdgeMI env edges m.mi false) result (some (.mi m.mi))
    else addResultProof env edges result none

mutual
/-- `add_edges!(edges, info)`: every `add_edges_impl` method. The quotes are the methods not quoted
above; `add_edges_impl(edges, info::MethodMatchInfo)` calls `_add_edges_impl` with the defaults.

Julia source: Compiler/src/stmtinfo.jl:25-25 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
add_edges_impl(::Vector{Any}, ::NoCallInfo) = nothing
```
Julia source: Compiler/src/stmtinfo.jl:250-250 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
add_edges_impl(edges::Vector{Any}, info::MethodMatchInfo) = _add_edges_impl(edges, info)
```
Julia source: Compiler/src/stmtinfo.jl:473-473 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
add_edges_impl(edges::Vector{Any}, info::MethodResultPure) = add_edges!(edges, info.info)
```
Julia source: Compiler/src/stmtinfo.jl:504-512 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function add_edges_impl(edges::Vector{Any}, info::ApplyCallInfo)
    add_edges!(edges, info.call)
    for arg in info.arginfo
        arg === nothing && continue
        for edge in arg.each
            add_edges!(edges, edge.info)
        end
    end
end
```
Julia source: Compiler/src/stmtinfo.jl:523-524 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
add_edges_impl(edges::Vector{Any}, info::UnionSplitApplyCallInfo) =
    for split in info.infos; add_edges!(edges, split); end
```
Julia source: Compiler/src/stmtinfo.jl:534-535 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
add_edges_impl(edges::Vector{Any}, info::InvokeCICallInfo) =
    add_inlining_edge!(edges, info.edge)
```
Julia source: Compiler/src/stmtinfo.jl:555-556 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
add_edges_impl(edges::Vector{Any}, info::InvokeCallInfo) =
    _add_edges_impl(edges, info)
```
Julia source: Compiler/src/stmtinfo.jl:736-738 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
# merely creating the object implies edges for OC, unlike normal objects,
# since calling them doesn't normally have edges in contrast
add_edges_impl(edges::Vector{Any}, info::OpaqueClosureCreateInfo) = add_edges!(edges, info.unspec.info)
```
Julia source: Compiler/src/stmtinfo.jl:754-754 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
add_edges_impl(edges::Vector{Any}, info::ReturnTypeCallInfo) = add_edges!(edges, info.info)
```
Julia source: Compiler/src/stmtinfo.jl:766-767 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
# merely allocating a finalizer does not imply edges (unless it gets inlined later)
add_edges_impl(::Vector{Any}, ::FinalizerInfo) = nothing
```
Julia source: Compiler/src/stmtinfo.jl:784-784 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
add_edges_impl(edges::Vector{Any}, info::ModifyOpInfo) = add_edges!(edges, info.info)
```
Julia source: Compiler/src/stmtinfo.jl:795-795 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
add_edges_impl(edges::Vector{Any}, info::TaskCallInfo) = add_edges!(edges, info.info)
```
Julia source: Compiler/src/stmtinfo.jl:800-801 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
add_edges_impl(edges::Vector{Any}, info::VirtualMethodMatchInfo) =
    _add_edges_impl(edges, info.info, #=mi_edge=#true)
```
Julia source: Compiler/src/stmtinfo.jl:817-819 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function add_edges_impl(edges::Vector{Any}, info::GlobalAccessInfo)
    push!(edges, info.b)
end
```
-/
def addEdges (env : EdgeEnv) (edges : List Edge) : CallInfo → Except String (List Edge)
  | .noCall => pure edges
  | .methodMatch info => do return (← addMethodMatch env edges info).1
  | .unionSplit split => addUnionSplit env false edges split
  | .methodResultPure info => addEdges env edges info
  | .apply call arginfo => do addEdgesArgs env (← addEdges env edges call) arginfo
  | .unionSplitApply infos => addEdgesList env edges infos
  | .invokeCI c => pure (addInliningEdgeCI env edges c)
  | .invoke edge m result atype needsMi => addInvoke env edges edge m result atype needsMi false
  | .opaqueClosure edge m result needsMi => addOpaqueClosure env edges edge m result needsMi
  | .opaqueClosureCreate info => addEdges env edges info
  | .returnType info => addEdges env edges info
  | .finalizer _ => pure edges
  | .modifyOp info => addEdges env edges info
  | .task info => addEdges env edges info
  | .virtualMatch info => do return (← addMethodMatch env edges info true).1
  | .virtualSplit split => addUnionSplit env true edges split
  | .virtualInvoke edge m result atype needsMi => addInvoke env edges edge m result atype needsMi true
  | .globalAccess b => pure (edges ++ [.binding b])

/-- A loop of `add_edges!` over a list of infos. -/
def addEdgesList (env : EdgeEnv) (edges : List Edge) : List CallInfo → Except String (List Edge)
  | [] => pure edges
  | info :: rest => do addEdgesList env (← addEdges env edges info) rest

/-- The loop over `info.arginfo`. -/
def addEdgesArgs (env : EdgeEnv) (edges : List Edge) :
    List (Option (List CallInfo)) → Except String (List Edge)
  | [] => pure edges
  | none :: rest => addEdgesArgs env edges rest
  | some each :: rest => do addEdgesArgs env (← addEdgesList env edges each) rest
end

/-! ## Flattening the proofs -/

/-- `EdgeCacheIdDict`: the signatures recorded per target, or per signature hash for the targets
that are the method table. A bare signature and a `Vector{Any}` of them are both a list here.

Julia source: Compiler/src/stmtinfo.jl:66-72 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
# Deduplicates pairs of a signature and its target, grouping the signatures by target. All
# missing-method edges have the same target, so group those by signature hash instead.
struct EdgeCacheIdDict
    # Most groups have one signature, stored bare. A second one promotes it to a `Vector{Any}`.
    groups::IdDict{Any,Any}
    EdgeCacheIdDict() = new(IdDict{Any,Any}())
end
```
-/
abbrev EdgeCache := List ((Nat ⊕ (Nat × Nat)) × List Sig)

/-- `invokesig_equal(a, b)` on two signatures (`Compiler/src/typeinfer.jl:993-994`). -/
def invokesigEqual (env : EdgeEnv) (a b : Sig) : Bool := env.tyEgal a b || env.tyEq a b

/-- The key of `record_invoke_edge!`: the hash for the method table, else the target. -/
def cacheKey (env : EdgeEnv) (signature : Sig) (target : Edge) : Nat ⊕ (Nat × Nat) :=
  match target with
  | .methodTable => .inl (env.sigHash signature)
  | t => .inr ((key? t).getD (7, 0))

/-- `record_invoke_edge!(cache, signature, target)`: the new cache, and whether the edge was not
in it yet.

Julia source: Compiler/src/stmtinfo.jl:74-90 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
# Returns whether the edge was not in the cache yet.
function record_invoke_edge!(cache::EdgeCacheIdDict, @nospecialize(signature), @nospecialize(target))
    key = target === Core.methodtable ? edge_sig_hash(signature) : target
    signatures = get(cache.groups, key, nothing)
    if signatures === nothing
        cache.groups[key] = signature
    elseif signatures isa Vector{Any}
        for previous in signatures
            invokesig_equal(previous, signature) && return false
        end
        push!(signatures, signature)
    else
        invokesig_equal(signatures, signature) && return false
        cache.groups[key] = Any[signatures, signature]
    end
    return true
end
```
-/
def recordInvokeEdge (env : EdgeEnv) (cache : EdgeCache) (signature : Sig) (target : Edge) :
    EdgeCache × Bool :=
  let key := cacheKey env signature target
  match cache.lookup key with
  | none => ((key, [signature]) :: cache, true)
  | some signatures =>
    if signatures.any fun previous => invokesigEqual env previous signature then (cache, false)
    else ((key, signatures ++ [signature]) :: cache, true)

/-- The arguments `_materialize_inference_edges!` changes: `edges`, `seen_proofs`, `standalone`
(the value is `true` while the target was only seen as possibly ambiguous) and `invokes`. -/
structure MState where
  edges : List Edge := []
  seenProofs : List Nat := []
  standalone : List ((Nat × Nat) × Bool) := []
  invokes : EdgeCache := []

/-- `target isa Union{Method,MethodInstance,CodeInstance,Core.Binding}`. -/
def isStandaloneKind : Edge → Bool
  | .method _ | .mi _ | .ci _ | .binding _ => true
  | _ => false

/-- `standalone[target] = false` for each target of a lookup group. -/
def markTargets : List ((Nat × Nat) × Bool) → List Edge → List ((Nat × Nat) × Bool)
  | st, [] => st
  | st, t :: ts =>
    markTargets (if isStandaloneKind t then ((key? t).getD (7, 0), false) :: st else st) ts

/-- `_materialize_inference_edges!(edges, source, seen_proofs, standalone, invokes)`. `source` is
the list from index `i` on, and `prevPA` says that `source[i-1]` is a `PossiblyAmbiguous`. The
model bounds the walk with `fuel` and fails when it runs out.

Julia source: Compiler/src/stmtinfo.jl:92-153 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
# `source` is typed so that the recursion on `edge.edges` does not widen it to `Any`
function _materialize_inference_edges!(edges::Vector{Any}, source::Union{Vector{Any},SimpleVector},
                                       seen_proofs::IdSet{LocalInferenceProof},
                                       standalone::IdDict{Any,Bool},
                                       invokes::EdgeCacheIdDict)
    i = 1
    while i <= length(source)
        edge = source[i]
        if edge isa LocalInferenceProof
            i += 1
            edge in seen_proofs && continue
            push!(seen_proofs, edge)
            _materialize_inference_edges!(
                edges, edge.edges, seen_proofs, standalone, invokes)
        elseif edge isa PossiblyAmbiguous
            @assert i < length(source)
            target = source[i + 1]
            if target isa Int
                push!(edges, edge)
                i += 1
            else
                i += 2
                haskey(standalone, target) && continue
                standalone[target] = true
                push!(edges, edge, target)
            end
        elseif edge isa Int
            # Encoded lookup groups are positional: `nmatches, atype, matches...`.
            # Preserve each complete group, while recording its targets so an
            # identical standalone proof edge later in the stream can be omitted.
            n = abs(edge)
            last = i + 1 + n
            @assert last <= length(source)
            for j = i:last
                push!(edges, source[j])
            end
            if !(i > 1 && source[i - 1] isa PossiblyAmbiguous)
                for j = i + 2:last
                    target = source[j]
                    if target isa Union{Method,MethodInstance,CodeInstance,Core.Binding}
                        standalone[target] = false
                    end
                end
            end
            i = last + 1
        elseif edge isa Union{Method,MethodInstance,CodeInstance,Core.Binding}
            i += 1
            seen = haskey(standalone, edge)
            standalone[edge] = false
            seen || push!(edges, edge)
        else
            # Everything else is an invoke signature paired with its target. Keep
            # distinct signatures, and deduplicate only the identical pair.
            @assert i < length(source)
            target = source[i + 1]
            i += 2
            record_invoke_edge!(invokes, edge, target) || continue
            push!(edges, edge, target)
        end
    end
    return nothing
end
```
-/
def materializeLoop (env : EdgeEnv) : Nat → Bool → List Edge → MState → Except String MState
  | _, _, [], st => pure st
  | 0, _, _ :: _, _ => throw "model: out of fuel in _materialize_inference_edges!"
  | fuel + 1, prevPA, edge :: rest, st =>
    match edge with
    | .proof p =>
      if st.seenProofs.contains p then materializeLoop env fuel false rest st
      else do
        let st ← materializeLoop env fuel false (env.proofEdges p)
          { st with seenProofs := p :: st.seenProofs }
        materializeLoop env fuel false rest st
    | .possiblyAmbiguous =>
      match rest with
      | [] => jlThrow "AssertionError" "i < length(source)"
      | .int k :: rest' =>
        materializeLoop env fuel true (.int k :: rest')
          { st with edges := st.edges ++ [.possiblyAmbiguous] }
      | target :: rest' =>
        let k := (key? target).getD (7, 0)
        if (st.standalone.lookup k).isSome then materializeLoop env fuel false rest' st
        else materializeLoop env fuel false rest'
          { st with standalone := (k, true) :: st.standalone
                    edges := st.edges ++ [.possiblyAmbiguous, target] }
    | .int k =>
      let group := rest.take (k.natAbs + 1)
      if group.length != k.natAbs + 1 then jlThrow "AssertionError" "last <= length(source)"
      else materializeLoop env fuel false (rest.drop (k.natAbs + 1))
        { st with edges := st.edges ++ .int k :: group
                  standalone := if prevPA then st.standalone
                    else markTargets st.standalone (group.drop 1) }
    | .method _ | .mi _ | .ci _ | .binding _ =>
      let k := (key? edge).getD (7, 0)
      let seen := (st.standalone.lookup k).isSome
      materializeLoop env fuel false rest
        { st with standalone := (k, false) :: st.standalone
                  edges := if seen then st.edges else st.edges ++ [edge] }
    | .ty t =>
      match rest with
      | [] => jlThrow "AssertionError" "i < length(source)"
      | target :: rest' =>
        let (invokes, isNew) := recordInvokeEdge env st.invokes t target
        materializeLoop env fuel false rest'
          { st with invokes, edges := if isNew then st.edges ++ [edge, target] else st.edges }
    | .methodTable =>
      match rest with
      | [] => jlThrow "AssertionError" "i < length(source)"
      | _ :: _ => throw "unmodelled: an invoke signature that is not a type"

/-- The first clean-up loop of `materialize_inference_edges`: an edge that was also seen without
the possibly-ambiguous marker loses it. -/
def dropMarkers (standalone : List ((Nat × Nat) × Bool)) : List Edge → Except String (List Edge)
  | .possiblyAmbiguous :: target :: rest => do
    let drop ← match target with
      | .int _ => pure false
      | t => match standalone.lookup ((key? t).getD (7, 0)) with
        | some pa => pure !pa
        | none => jlThrow "KeyError" "standalone"
    let rest ← dropMarkers standalone (target :: rest)
    return if drop then rest else .possiblyAmbiguous :: rest
  | e :: rest => do return e :: (← dropMarkers standalone rest)
  | [] => pure []

/-- The second clean-up loop of `materialize_inference_edges`: an identity edge (`m.sig`) of a
target that is also a dispatch edge goes away. -/
def dropIdentities (env : EdgeEnv) (standalone : List ((Nat × Nat) × Bool)) :
    List Edge → List Edge
  | [] => []
  | .int k :: rest =>
    .int k :: rest.take (k.natAbs + 1) ++ dropIdentities env standalone (rest.drop (k.natAbs + 1))
  | .ty t :: target :: rest =>
    let isIdentity := match miOf env target with
      | some m => (standalone.lookup ((key? target).getD (7, 0))).isSome &&
          env.tyEgal t (env.methodSig (env.miDef m))
      | none => false
    if isIdentity then dropIdentities env standalone rest
    else .ty t :: target :: dropIdentities env standalone rest
  | e :: rest => e :: dropIdentities env standalone rest
termination_by es => es.length
decreasing_by all_goals simp_wf; try omega

/-- `materialize_inference_edges(source)`

Julia source: Compiler/src/stmtinfo.jl:155-201 @ fde6b21ac586989298989da029d63d1825c4ae6a
```julia
function materialize_inference_edges(source::Union{Vector{Any},SimpleVector})
    has_local_proof = false
    for edge in source
        if edge isa LocalInferenceProof
            has_local_proof = true
            break
        end
    end
    if !has_local_proof
        return source isa SimpleVector ? source : Core.svec(source...)
    end
    edges = Any[]
    sizehint!(edges, length(source))
    standalone = IdDict{Any,Bool}()
    _materialize_inference_edges!(edges, source,
        IdSet{LocalInferenceProof}(), standalone, EdgeCacheIdDict())
    i = 1
    while i < length(edges)
        if edges[i] isa PossiblyAmbiguous && !(edges[i + 1] isa Int) && !standalone[edges[i + 1]]
            deleteat!(edges, i)
        else
            i += 1
        end
    end
    # A flattened proof certifies its CI with an identity `invoke` edge (`m.sig`, see
    # `add_inference_proof!`). Where the same target is also a dispatch edge here, that
    # edge already fails whenever the identity edge would (`m` being replaced), so drop
    # the pair.
    i = 1
    while i <= length(edges)
        edge = edges[i]
        if edge isa Int
            i += 2 + abs(edge)
        elseif edge isa Union{Method,MethodInstance,CodeInstance,Core.Binding,PossiblyAmbiguous}
            i += 1
        else
            target = edges[i + 1]
            if target isa Union{MethodInstance,CodeInstance} && haskey(standalone, target) &&
                    edge === ((target isa CodeInstance ? get_ci_mi(target) : target).def::Method).sig
                deleteat!(edges, i:i+1)
            else
                i += 2
            end
        end
    end
    return Core.svec(edges...)
end
```
-/
def materialize (env : EdgeEnv) (fuel : Nat) (source : List Edge) : Except String (List Edge) := do
  if !source.any (fun e => match e with | .proof _ => true | _ => false) then return source
  let st ← materializeLoop env fuel false source {}
  return dropIdentities env st.standalone (← dropMarkers st.standalone st.edges)

end JuliaLean.Compiler.StmtInfo
