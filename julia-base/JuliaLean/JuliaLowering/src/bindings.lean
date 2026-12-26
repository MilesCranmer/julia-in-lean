/-!
Source-mirrored model of `JuliaLowering/src/bindings.jl` at
66a914b83c971861d1ff169732955a965a517586, and the syntax tree that scope analysis reads.

* `Syn` is a `SyntaxTree` node (`base/syntax.jl`): a head, the attributes that the scope passes
  read, and the children. `Attr.leaf` is `children === nothing`.
* A `ScopeLayer` and a `Module` are numbers. Julia compares both by identity.
* `Attr.internal` is `ex.context.internal || getmeta(ex, :is_internal, false)`. The passes only
  read the two together.
* `BindingInfo.node_id` is left out. It is only used to print errors, and `binding_ex` builds a
  `:bindingid` leaf from the number.
* A `Dict` is an association list without repeated keys, and a `Set` is a list without repeats.
  No result of the passes depends on their order.
* Shared mutable objects live in the state: a `:lambdabindings` leaf holds the number of its
  scope, and `ScopeInfo.localsCapt` of that scope is the `Dict` it points to.
-/

namespace JuliaLean.JuliaLowering.scope

/-- Heads of syntax tree nodes. `other` is any head that no scope pass names. -/
inductive H where
  -- leaves
  | identifier | placeholder | bindingid | lambdabindings | tombstone | nothing | value
  | symboliclabel | symbolicgoto | label
  -- quoted forms
  | symbol | quote | top | core | globalref | inert | syntaxinert | meta_ | inbounds | inline
  | noinline | loopinfo
  -- scopes and declarations
  | toplevel | module_ | softscope | scopeBlock | neutralScope | hardScope | lambda
  | toplevelLambda | generatedLambda | methodDefs | noMethodDefs | functionDecl | functionType
  | method | opaqueClosure | local_ | global | decl | alwaysDefined | constdecl | assign
  | assignOrConstdeclIfGlobal | globalIfGlobal | relayeredGlobal
  | islocal | isglobal | locals | thisfunction | assert | staticEval | foreignsymbol
  -- control flow
  | call | block | if_ | elseif | and | or | trycatchelse | tryfinally | while_ | doWhile
  | symbolicblock | break_ | return_ | isdefined
  | other (s : String)
  deriving DecidableEq, Repr, Inhabited

/-- Attributes of a node. -/
structure Attr where
  /-- `value`, when it is a `String` or a `Bool`. -/
  str : String := ""
  /-- `value` of a `:bindingid`, or the scope of a `:lambdabindings`. -/
  id : Nat := 0
  /-- `self` of a `:lambdabindings`. -/
  self : Nat := 0
  /-- `ex.mod`, set for a `GlobalRef`. -/
  mod : Option Nat := none
  /-- `ex.context.layer` -/
  layer : Nat := 0
  leaf : Bool := false
  internal : Bool := false
  isDestructuredArg : Bool := false
  isCalled : Bool := false
  nospecialize : Bool := false
  specialize : Bool := false
  isKwcallSelf : Bool := false
  thisfunctionOriginal : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- `mutable struct Syntax` (`base/syntax.jl`). -/
inductive Syn where
  | mk (h : H) (a : Attr) (cs : List Syn)
  deriving Repr, Inhabited

namespace Syn
def head : Syn → H | mk h _ _ => h
def attr : Syn → Attr | mk _ a _ => a
def children : Syn → List Syn | mk _ _ cs => cs
def isLeaf (e : Syn) : Bool := e.attr.leaf
end Syn

/-- An inner node. -/
abbrev node (h : H) (cs : List Syn) : Syn := .mk h {} cs
/-- A leaf without a value. -/
abbrev leaf (h : H) (str : String := "") : Syn := .mk h { leaf := true, str } []
/-- `binding_ex(ctx, id)`

Julia source: JuliaLowering/src/bindings.jl:160-163 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function binding_ex(ctx::AbstractLoweringContext, b::BindingInfo)
    b.node_id
end
binding_ex(ctx, id::IdTag) = binding_ex(ctx, get_binding(ctx, id))
```
-/
def bindingEx (id : Nat) : Syn := .mk .bindingid { leaf := true, id } []

/-- `is_quoted(ex)`

Julia source: JuliaLowering/src/ast.jl:320-323 @ 66a914b83c971861d1ff169732955a965a517586
```julia
function is_quoted(ex)
    head(ex) in (:symbol, :quote, :top, :core, :globalref, :inert,
                 :syntaxinert, :meta, :inbounds, :inline, :noinline, :loopinfo)
end
```
-/
def isQuoted (e : Syn) : Bool :=
  match e.head with
  | .symbol | .quote | .top | .core | .globalref | .inert | .syntaxinert | .meta_ | .inbounds
  | .inline | .noinline | .loopinfo => true
  | _ => false

inductive Kind where
  | local_ | global | argument | staticParameter
  /-- `:typevar`: a type variable of a method signature. -/
  | typevar
  /-- Only a request: `explicit_declare_in_scope!` turns it into `:local`. -/
  | destructuredArg
  deriving DecidableEq, Repr, Inhabited

/-- `mutable struct BindingInfo`

Julia source: JuliaLowering/src/bindings.jl:4-30 @ 66a914b83c971861d1ff169732955a965a517586
```julia
mutable struct BindingInfo
    const id::IdTag                 # Unique integer identifying this binding
    const name::String
    const kind::Symbol              # :local :global :argument :static_parameter
    const node_id::SyntaxTree
    const mod::Union{Nothing,Module} # Set when `kind === :global`
    type::Union{Nothing,SyntaxTree}      # Type, for bindings declared like x::T = 10
    lambda_id::Int            # from scope resolution; 0 if unresolved
    is_const::Bool            # Constant, cannot be reassigned
    is_ssa::Bool              # Single assignment, defined before use
    is_internal::Bool         # True for internal bindings generated by the compiler
    is_ambiguous_local::Bool  # Local, but would be global in soft scope (ie, the REPL)
    unboxed::Bool # determined by binding_analysis.jl; flisp generally mutates `capt` instead

    # flisp: vinfo
    is_nospecialize::Bool # Only valid for kind == :argument
    is_specialize::Bool
    is_read::Bool
    is_called::Bool
    is_assigned::Bool
    is_assigned_once::Bool
    is_captured::Bool
    is_always_defined::Bool
end

"""
Metadata about "entities" (variables, constants, etc) in the program. Each
```
-/
structure BindingInfo where
  id : Nat
  name : String
  kind : Kind
  mod : Option Nat := none
  type : Option Syn := none
  lambdaId : Nat := 0
  isConst : Bool := false
  isSsa : Bool := false
  isInternal : Bool := false
  isAmbiguousLocal : Bool := false
  unboxed : Bool := false
  isNospecialize : Bool := false
  isSpecialize : Bool := false
  isRead : Bool := false
  isCalled : Bool := false
  isAssigned : Bool := false
  isAssignedOnce : Bool := false
  isCaptured : Bool := false
  isAlwaysDefined : Bool := false
  deriving Repr, Inhabited

/-- `struct NameKey`

Julia source: JuliaLowering/src/bindings.jl:170-178 @ 66a914b83c971861d1ff169732955a965a517586
```julia
struct NameKey
    name::String
    layer::ScopeLayer
end

function NameKey(ex::SyntaxTree)
    @jl_assert head(ex) in (:identifier, :symboliclabel, :symbolicgoto) ex
    NameKey(syntax_name(ex), (ex.context.layer)::ScopeLayer)
end
```
-/
structure NameKey where
  name : String
  layer : Nat
  deriving DecidableEq, Repr, Inhabited

def Syn.nameKey (e : Syn) : NameKey := ⟨e.attr.str, e.attr.layer⟩

/-! ### Association lists -/

/-- `get(d, k, nothing)` -/
def look [BEq α] (d : List (α × β)) (k : α) : Option β := d.lookup k

/-- `d[k] = v` -/
def put [BEq α] : List (α × β) → α → β → List (α × β)
  | [], k, v => [(k, v)]
  | (k', v') :: d, k, v => if k' == k then (k, v) :: d else (k', v') :: put d k v

/-- `get!(d, k, v)` when only the new dictionary matters. -/
def putNew [BEq α] (d : List (α × β)) (k : α) (v : β) : List (α × β) :=
  if (d.lookup k).isSome then d else d ++ [(k, v)]

/-- `push!(s, x)` for a `Set`. -/
def ins [BEq α] (s : List α) (x : α) : List α := if s.contains x then s else x :: s
/-- `delete!(s, x)` for a `Set`. -/
def del [BEq α] (s : List α) (x : α) : List α := s.filter (· != x)

/-- Insertion sort by `lt`. It keeps the order of equal elements, as Julia's `sort!` does. -/
def sortBy (lt : α → α → Bool) (l : List α) : List α := l.foldl (fun acc x => insert x acc) []
where
  insert (x : α) : List α → List α
    | [] => [x]
    | y :: ys => if lt x y then x :: y :: ys else y :: insert x ys

end JuliaLean.JuliaLowering.scope
