import JuliaLean.Core
import JuliaLean.Reasonable

/-!
# Refuted contracts: Base & Stdlib

Each section mirrors pinned Julia source (`@ f755f49a9e41380d7da126b3c1db9fe7f83dd027`) faithfully,
states a general public-API contract (`Prop`) together with its reasonable-input tier
(`PropReasonable` via `JuliaLean.Reasonable`), and proves both refutations with zero proof escapes.
-/

namespace JuliaLean.Proofs.Bugs.AnnotationsMetaPrintf

open JuliaLean JuliaLean.Reasonable

/-! ## Bug 1: `StyledStrings.StyledMarkup.annotatedstring_optimize!` merges adjacent identical
annotations across intervening overlapping annotations, inverting nested style precedence
(e.g., `styled"{red:a}{blue:{red:b}}"` renders `'b'` in `:blue` instead of `:red`) -/

namespace StyledStringsOptimizeReorders

/-- A `Base.RegionAnnotation` entry `(region = start:stop, label = label, value = value)`
using 1-based inclusive codeunit indices (`base/strings/annotated.jl:4`). -/
structure RegionAnnot where
  start : Nat
  stop : Nat
  label : String
  value : String
  deriving Repr, DecidableEq

/-- Well-formed non-empty 1-based annotation region. -/
def RegionAnnot.valid (a : RegionAnnot) : Prop :=
  1 ≤ a.start ∧ a.start ≤ a.stop

/-- Exact model of `Base.annotations(s, pos)` (`base/strings/annotated.jl:432-445`) returning the
ordered list of `(label, value)` annotations active at byte index `pos`. -/
def annotationsAt (anns : List RegionAnnot) (pos : Nat) : List (String × String) :=
  (anns.filter (fun a => a.start ≤ pos && pos ≤ a.stop)).map (fun a => (a.label, a.value))

/-- Lookup `(label, value)` in an association list mirroring `Dict{Tuple{Symbol, Any}, Int}`. -/
def assocGet (k : String × String) : List ((String × String) × Nat) → Option Nat
  | [] => none
  | (k', v) :: rest => if k' == k then some v else assocGet k rest

/-- Insert or update `(label, value) => idx` in the association list. -/
def assocSet (k : String × String) (v : Nat) :
    List ((String × String) × Nat) → List ((String × String) × Nat)
  | [] => [(k, v)]
  | (k', v') :: rest => if k' == k then (k, v) :: rest else (k', v') :: assocSet k v rest

/-- Delete `k` from the association list (`delete!(last_seen, ...)`). -/
def assocDel (k : String × String) :
    List ((String × String) × Nat) → List ((String × String) × Nat)
  | [] => []
  | (k', v') :: rest => if k' == k then rest else (k', v') :: assocDel k rest

/--
Julia source: stdlib/StyledStrings/src/styledmarkup.jl:874-896 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function annotatedstring_optimize!(s::AnnotatedString)
    length(s.annotations) <= 1 && return s
    last_seen = Dict{Tuple{Symbol, Any}, Int}()
    i = 1
    while i <= length(s.annotations)
        ann = s.annotations[i]
        prev = get(last_seen, (ann.label, ann.value), 0)
        if prev > 0
            lregion = s.annotations[prev].region
            if last(lregion) + 1 == first(ann.region)
                s.annotations[prev] =
                    merge(s.annotations[prev], (; region=first(lregion):last(ann.region)))
                deleteat!(s.annotations, i)
            else
                delete!(last_seen, (ann.label, ann.value))
            end
        else
            last_seen[(ann.label, ann.value)] = i
            i += 1
        end
    end
    s
end
```
Exact fuel-bounded loop mirroring `annotatedstring_optimize!` (using 0-based list indices in place
of 1-based vector indices; fuel `3 * anns.length + 1` strictly exceeds the maximum possible
iterations since every step either increments `i`, deletes an annotation, or deletes a previously
inserted key from `last_seen`). -/
def optimizeLoop :
    Nat → List RegionAnnot → List ((String × String) × Nat) → Nat → List RegionAnnot
  | 0, anns, _, _ => anns
  | fuel + 1, anns, lastSeen, i =>
    match anns[i]? with
    | none => anns
    | some ann =>
      let key := (ann.label, ann.value)
      match assocGet key lastSeen with
      | some prev =>
        match anns[prev]? with
        | some lann =>
          if lann.stop + 1 == ann.start then
            let merged := { lann with stop := ann.stop }
            let anns' := (anns.set prev merged).eraseIdx i
            optimizeLoop fuel anns' lastSeen i
          else
            optimizeLoop fuel anns (assocDel key lastSeen) i
        | none => anns
      | none =>
        optimizeLoop fuel anns (assocSet key i lastSeen) (i + 1)

def annotatedstringOptimize (anns : List RegionAnnot) : List RegionAnnot :=
  if anns.length ≤ 1 then anns
  else optimizeLoop (3 * anns.length + 1) anns [] 0

/-- Public-API contract (`base/strings/annotated.jl:32-35`, `stdlib/StyledStrings/src/styledmarkup.jl:870-896`):
`annotatedstring_optimize!` must conserve both which characters each annotation applies to and the
order in which annotations are applied to each character. -/
def OptimizePreservesPerCharOrder : Prop :=
  ∀ (anns : List RegionAnnot) (pos : Nat),
    (∀ a ∈ anns, a.valid) →
    annotationsAt (annotatedstringOptimize anns) pos = annotationsAt anns pos

/-- Reasonable-input tier: list length, position, region endpoints, and string lengths satisfy
`ReasonableInt`. -/
def OptimizePreservesPerCharOrderReasonable : Prop :=
  ∀ (anns : List RegionAnnot) (pos : Nat),
    ReasonableInt (anns.length : Int) →
    ReasonableInt (pos : Int) →
    (∀ a ∈ anns,
      a.valid ∧
      ReasonableInt (a.start : Int) ∧
      ReasonableInt (a.stop : Int) ∧
      ReasonableInt (a.label.length : Int) ∧
      ReasonableInt (a.value.length : Int)) →
    annotationsAt (annotatedstringOptimize anns) pos = annotationsAt anns pos

theorem OptimizePreservesPerCharOrderReasonable_weaken :
    OptimizePreservesPerCharOrder → OptimizePreservesPerCharOrderReasonable := by
  intro h anns pos _ _ hall
  exact h anns pos (fun a ha => (hall a ha).1)

/-- Concrete everyday witness corresponding to `styled"{red:a}{blue:{red:b}}"`:
`'a'` (byte 1) has `:red`; `'b'` (byte 2) has outer `:blue` then inner `:red`. -/
def witnessNestedRedBlue : List RegionAnnot :=
  [ ⟨1, 1, "face", "red"⟩,
    ⟨2, 2, "face", "blue"⟩,
    ⟨2, 2, "face", "red"⟩ ]

/-- Before optimization, byte 2 (`'b'`) has `[(:face, :blue), (:face, :red)]`, so `:red` wins. -/
theorem witness_before_red_wins :
    annotationsAt witnessNestedRedBlue 2 = [("face", "blue"), ("face", "red")] := by
  decide +kernel

/-- After `annotatedstring_optimize!`, byte 2 (`'b'`) has `[(:face, :red), (:face, :blue)]`,
inverting the precedence so `:blue` wrongly overrides `:red`. -/
theorem witness_after_blue_overrides :
    annotationsAt (annotatedstringOptimize witnessNestedRedBlue) 2 =
      [("face", "red"), ("face", "blue")] := by
  decide +kernel

theorem OptimizePreservesPerCharOrder_refuted : ¬ OptimizePreservesPerCharOrder := by
  intro h
  have hvalid : ∀ a ∈ witnessNestedRedBlue, a.valid := by
    intro a ha
    simp only [witnessNestedRedBlue, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  have heq := h witnessNestedRedBlue 2 hvalid
  rw [witness_after_blue_overrides, witness_before_red_wins] at heq
  simp at heq

theorem OptimizePreservesPerCharOrderReasonable_refuted :
    ¬ OptimizePreservesPerCharOrderReasonable := by
  intro h
  have hall : ∀ a ∈ witnessNestedRedBlue,
      a.valid ∧
      ReasonableInt (a.start : Int) ∧
      ReasonableInt (a.stop : Int) ∧
      ReasonableInt (a.label.length : Int) ∧
      ReasonableInt (a.value.length : Int) := by
    intro a ha
    simp only [witnessNestedRedBlue, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;>
      exact ⟨⟨by decide, by decide⟩, by decide, by decide, by decide, by decide⟩
  have heq := h witnessNestedRedBlue 2 (by decide) (by decide) hall
  rw [witness_after_blue_overrides, witness_before_red_wins] at heq
  simp at heq

end StyledStringsOptimizeReorders

/-! ## Bug 2: `Meta.partially_inline!` adds `slot_offset` instead of `statement_offset` to
`Core.PhiNode.edges`, and calls `_partially_inline!` (single-node no-op) instead of
`partially_inline!` on `Core.PhiCNode.values` -/

namespace MetaPartiallyInlinePhiCorrupt

/-- Minimal IR node representation covering `Core.SSAValue`, `Core.SlotNumber`, `Symbol`,
`Core.PhiNode`, and `Core.PhiCNode` (`base/meta.jl:477-520`). `Option IRVal` in `values`
models `isassigned(code, i)` / `#undef` entries in `Vector{Any}`. -/
inductive IRVal where
  | ssa (id : Int)
  | slot (id : Int)
  | sym (name : String)
  | phi (edges : List Int) (values : List (Option IRVal))
  | phic (values : List (Option IRVal))
  deriving Repr

/-!
Julia source: base/meta.jl:463-517 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function partially_inline!(code::Vector{Any}, slot_replacements::Vector{Any},
                           @nospecialize(type_signature)#=::Type{<:Tuple}=#,
                           static_param_values::Vector{Any},
                           slot_offset::Int, statement_offset::Int,
                           boundscheck::Symbol)
    for i = 1:length(code)
        isassigned(code, i) || continue
        code[i] = _partially_inline!(code[i], slot_replacements, type_signature,
                                     static_param_values, slot_offset,
                                     statement_offset, boundscheck)
    end
    return code
end

function _partially_inline!(@nospecialize(x), slot_replacements::Vector{Any},
                            @nospecialize(type_signature), static_param_values::Vector{Any},
                            slot_offset::Int, statement_offset::Int,
                            boundscheck::Symbol)
    if isa(x, Core.SSAValue)
        return Core.SSAValue(x.id + statement_offset)
    end
    ...
    if isa(x, Core.SlotNumber)
        id = x.id
        if 1 <= id <= length(slot_replacements)
            return slot_replacements[id]
        end
        return Core.SlotNumber(id + slot_offset)
    end
    ...
    if isa(x, Core.PhiNode)
        partially_inline!(x.values, slot_replacements, type_signature, static_param_values,
                          slot_offset, statement_offset, boundscheck)
        x.edges .+= slot_offset
        return x
    end
    ...
    if isa(x, Core.PhiCNode)
        _partially_inline!(x.values, slot_replacements, type_signature, static_param_values,
                           slot_offset, statement_offset, boundscheck)
    end
```
Exact source-faithful model of `Meta._partially_inline!` and `Meta.partially_inline!`:
1. In the `Core.PhiNode` branch (`base/meta.jl:502`), `edges` is incremented by `slot_offset`
   instead of `statement_offset`.
2. In the `Core.PhiCNode` branch (`base/meta.jl:514-517`), `_partially_inline!` is called on
   `x.values` (a `Vector{Any}`), which matches none of the node-type checks and returns `x.values`
   unmodified instead of calling `partially_inline!`.
-/
mutual
def partiallyInlineNode (slotRepls : List IRVal) (slotOffset stmtOffset : Int) : IRVal → IRVal
  | .ssa id => .ssa (id + stmtOffset)
  | .slot id =>
    if 1 ≤ id ∧ id ≤ (slotRepls.length : Int) then
      match slotRepls[id.toNat - 1]? with
      | some r => r
      | none => .slot (id + slotOffset)
    else
      .slot (id + slotOffset)
  | .sym s => .sym s
  | .phi edges values =>
    .phi (edges.map (· + slotOffset)) (partiallyInlineVec slotRepls slotOffset stmtOffset values)
  | .phic values =>
    .phic values

def partiallyInlineVec (slotRepls : List IRVal) (slotOffset stmtOffset : Int) :
    List (Option IRVal) → List (Option IRVal)
  | [] => []
  | none :: rest => none :: partiallyInlineVec slotRepls slotOffset stmtOffset rest
  | some v :: rest =>
    some (partiallyInlineNode slotRepls slotOffset stmtOffset v) ::
      partiallyInlineVec slotRepls slotOffset stmtOffset rest
end

/-! Documented specification of `Meta.partially_inline!` (`base/meta.jl:450-461`):
- replace slot numbers in `1:length(slot_replacements)` and increment others by `slot_offset`,
- increment statement indices (`SSAValue`s and `PhiNode.edges`) by `statement_offset`,
- transform `values` inside both `Core.PhiNode` and `Core.PhiCNode`. -/
mutual
def specPartiallyInlineNode (slotRepls : List IRVal) (slotOffset stmtOffset : Int) : IRVal → IRVal
  | .ssa id => .ssa (id + stmtOffset)
  | .slot id =>
    if 1 ≤ id ∧ id ≤ (slotRepls.length : Int) then
      match slotRepls[id.toNat - 1]? with
      | some r => r
      | none => .slot (id + slotOffset)
    else
      .slot (id + slotOffset)
  | .sym s => .sym s
  | .phi edges values =>
    .phi (edges.map (· + stmtOffset)) (specPartiallyInlineVec slotRepls slotOffset stmtOffset values)
  | .phic values =>
    .phic (specPartiallyInlineVec slotRepls slotOffset stmtOffset values)

def specPartiallyInlineVec (slotRepls : List IRVal) (slotOffset stmtOffset : Int) :
    List (Option IRVal) → List (Option IRVal)
  | [] => []
  | none :: rest => none :: specPartiallyInlineVec slotRepls slotOffset stmtOffset rest
  | some v :: rest =>
    some (specPartiallyInlineNode slotRepls slotOffset stmtOffset v) ::
      specPartiallyInlineVec slotRepls slotOffset stmtOffset rest
end

/-! Reasonable-input predicate on all integer IDs and edge statement indices inside an `IRVal`. -/
mutual
def reasonableIRVal : IRVal → Prop
  | .ssa id => ReasonableInt id
  | .slot id => ReasonableInt id
  | .sym s => ReasonableInt (s.length : Int)
  | .phi edges values =>
    ReasonableInt (edges.length : Int) ∧
    (∀ e ∈ edges, ReasonableInt e) ∧
    ReasonableInt (values.length : Int) ∧
    reasonableIRVec values
  | .phic values =>
    ReasonableInt (values.length : Int) ∧
    reasonableIRVec values

def reasonableIRVec : List (Option IRVal) → Prop
  | [] => True
  | none :: rest => reasonableIRVec rest
  | some v :: rest => reasonableIRVal v ∧ reasonableIRVec rest
end

/-- Public-API contract (`base/meta.jl:450-461`): `Meta.partially_inline!` shifts `PhiNode.edges`
by `statement_offset` and recursively transforms `values` in both `PhiNode` and `PhiCNode`. -/
def PartiallyInlinePhiSpec : Prop :=
  ∀ (code : List (Option IRVal)) (slotRepls : List IRVal) (slotOffset stmtOffset : Int),
    partiallyInlineVec slotRepls slotOffset stmtOffset code =
      specPartiallyInlineVec slotRepls slotOffset stmtOffset code

/-- Reasonable-input tier restricting vector lengths, offsets, and all IR indices via `ReasonableInt`. -/
def PartiallyInlinePhiSpecReasonable : Prop :=
  ∀ (code : List (Option IRVal)) (slotRepls : List IRVal) (slotOffset stmtOffset : Int),
    ReasonableInt (code.length : Int) →
    ReasonableInt (slotRepls.length : Int) →
    ReasonableInt slotOffset →
    ReasonableInt stmtOffset →
    reasonableIRVec code →
    (∀ r ∈ slotRepls, reasonableIRVal r) →
    partiallyInlineVec slotRepls slotOffset stmtOffset code =
      specPartiallyInlineVec slotRepls slotOffset stmtOffset code

theorem PartiallyInlinePhiSpecReasonable_weaken :
    PartiallyInlinePhiSpec → PartiallyInlinePhiSpecReasonable := by
  intro h code slotRepls slotOffset stmtOffset _ _ _ _ _ _
  exact h code slotRepls slotOffset stmtOffset

/-- Concrete witness 1 (`Core.PhiNode`): edges `[1, 3]` with `slot_offset = 10`, `statement_offset = 5`
are shifted to `[11, 13]` instead of `[6, 8]`. -/
def witnessPhiCode : List (Option IRVal) :=
  [some (.phi [1, 3] [some (.ssa 1), some (.slot 2)])]

theorem witness_phinode_edges_corrupted :
    partiallyInlineVec [.sym "REPLACED"] 10 5 witnessPhiCode =
      [some (.phi [11, 13] [some (.ssa 6), some (.slot 12)])] := rfl

theorem witness_phinode_edges_expected :
    specPartiallyInlineVec [.sym "REPLACED"] 10 5 witnessPhiCode =
      [some (.phi [6, 8] [some (.ssa 6), some (.slot 12)])] := rfl

/-- Concrete witness 2 (`Core.PhiCNode`): values `[SSAValue(1), SlotNumber(1)]` are left
completely untransformed instead of `[SSAValue(6), :REPLACED]`. -/
def witnessPhiCCode : List (Option IRVal) :=
  [some (.phic [some (.ssa 1), some (.slot 1)])]

theorem witness_phicnode_values_untouched :
    partiallyInlineVec [.sym "REPLACED"] 10 5 witnessPhiCCode =
      [some (.phic [some (.ssa 1), some (.slot 1)])] := rfl

theorem witness_phicnode_values_expected :
    specPartiallyInlineVec [.sym "REPLACED"] 10 5 witnessPhiCCode =
      [some (.phic [some (.ssa 6), some (.sym "REPLACED")])] := rfl

theorem PartiallyInlinePhiSpec_refuted : ¬ PartiallyInlinePhiSpec := by
  intro h
  have heq := h witnessPhiCode [.sym "REPLACED"] 10 5
  rw [witness_phinode_edges_corrupted, witness_phinode_edges_expected] at heq
  simp at heq

theorem PartiallyInlinePhiSpecReasonable_refuted : ¬ PartiallyInlinePhiSpecReasonable := by
  intro h
  have hedges : ∀ e ∈ ([1, 3] : List Int), ReasonableInt e := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> decide
  have hcode : reasonableIRVec witnessPhiCode := by
    unfold witnessPhiCode reasonableIRVec reasonableIRVal
    refine ⟨⟨by decide, hedges, by decide, ?_⟩, trivial⟩
    unfold reasonableIRVec reasonableIRVal
    refine ⟨by decide, ?_, trivial⟩
    unfold reasonableIRVal
    decide
  have hrepl : ∀ r ∈ ([.sym "REPLACED"] : List IRVal), reasonableIRVal r := by
    intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    unfold reasonableIRVal
    decide
  have heq := h witnessPhiCode [.sym "REPLACED"] 10 5
    (by decide) (by decide) (by decide) (by decide) hcode hrepl
  rw [witness_phinode_edges_corrupted, witness_phinode_edges_expected] at heq
  simp at heq

end MetaPartiallyInlinePhiCorrupt

/-! ## Bug 3: `Meta.reescape` wraps tail-recursively on the way down, reversing the nesting order
of `:escape` and `:var"hygienic-scope"` wrappers (and dropping escaping inside `:block` wrappers
that `Meta.unescape` strips via `Meta.unblock`) -/

namespace MetaReescapeReversesNesting

/-- Minimal Julia AST covering symbols, `LineNumberNode`, `:escape`, `:var"hygienic-scope"`,
and `:block` (`base/meta.jl:634-675`). -/
inductive Ast where
  | sym (name : String)
  | line (n : Int)
  | escape (arg : Ast)
  | hygienicScope (arg : Ast) (mod : String)
  | block (args : List Ast)
  deriving Repr

/-- Predicate asserting an expression has no `:block` nodes (so `unblock` never strips line
numbers; only `:escape` and `:var"hygienic-scope"` hygiene wrappers occur). -/
def Ast.noBlocks : Ast → Prop
  | .sym _ => True
  | .line _ => True
  | .escape a => a.noBlocks
  | .hygienicScope a _ => a.noBlocks
  | .block _ => False

def Ast.isLine : Ast → Bool
  | .line _ => true
  | _ => false

mutual
def astSize : Ast → Nat
  | .sym _ => 1
  | .line _ => 1
  | .escape a => 1 + astSize a
  | .hygienicScope a _ => 1 + astSize a
  | .block args => 1 + astListSize args

def astListSize : List Ast → Nat
  | [] => 0
  | e :: rest => astSize e + astListSize rest
end

/--
Julia source: base/meta.jl:634-643 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function unblock(@nospecialize ex)
    while isexpr(ex, :var"hygienic-scope")
        isexpr(ex.args[1], :escape) || break
        ex = ex.args[1].args[1]
    end
    isexpr(ex, :block) || return ex
    exs = filter(ex -> !(isa(ex, LineNumberNode) || isexpr(ex, :line)), ex.args)
    length(exs) == 1 || return ex
    return unblock(exs[1])
end
```
Exact fuel-bounded model of `Meta.unblock`. -/
def peelHygEsc : Nat → Ast → Ast
  | 0, ex => ex
  | fuel + 1, .hygienicScope (.escape inner) _ => peelHygEsc fuel inner
  | _, ex => ex

def unblockFuel : Nat → Ast → Ast
  | 0, ex => ex
  | fuel + 1, ex =>
    let ex' := peelHygEsc (fuel + 1) ex
    match ex' with
    | .block args =>
      match args.filter (fun e => !e.isLine) with
      | [single] => unblockFuel fuel single
      | _ => ex'
    | _ => ex'

def unblock (ex : Ast) : Ast :=
  unblockFuel (astSize ex + 1) ex

/--
Julia source: base/meta.jl:651-657 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function unescape(@nospecialize ex)
    ex = unblock(ex)
    while isexpr(ex, :escape) || isexpr(ex, :var"hygienic-scope")
       ex = unblock(ex.args[1])
    end
    return ex
end
```
Exact fuel-bounded model of `Meta.unescape`. -/
def unescapeLoop : Nat → Ast → Ast
  | 0, ex => ex
  | fuel + 1, ex =>
    match ex with
    | .escape inner => unescapeLoop fuel (unblock inner)
    | .hygienicScope inner _ => unescapeLoop fuel (unblock inner)
    | _ => ex

def unescape (ex : Ast) : Ast :=
  unescapeLoop (astSize ex + 1) (unblock ex)

/--
Julia source: base/meta.jl:666-675 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function reescape(@nospecialize(unescaped_expr), @nospecialize(original_expr))
    if isexpr(original_expr, :escape)
        return reescape(Expr(:escape, unescaped_expr), original_expr.args[1])
    elseif isexpr(original_expr, :var"hygienic-scope")
        next, ctx... = original_expr.args
        return reescape(Expr(:var"hygienic-scope", unescaped_expr, ctx...), next)
    else
        return unescaped_expr
    end
end
```
Exact model of `Meta.reescape`. Because it pushes each encountered wrapper onto the accumulator
`unescaped_expr` before recursing into `original_expr.args[1]`, it reverses the nesting order of
every multi-layer `:escape` / `:var"hygienic-scope"` wrapper. -/
def reescape (unescaped : Ast) : Ast → Ast
  | .escape inner => reescape (.escape unescaped) inner
  | .hygienicScope inner mod => reescape (.hygienicScope unescaped mod) inner
  | _ => unescaped

/-! Reasonable-input predicate on AST node counts and string/line sizes. -/
mutual
def reasonableAst : Ast → Prop
  | .sym s => ReasonableInt (s.length : Int)
  | .line n => ReasonableInt n
  | .escape a => reasonableAst a
  | .hygienicScope a m => reasonableAst a ∧ ReasonableInt (m.length : Int)
  | .block args => ReasonableInt (args.length : Int) ∧ reasonableAstList args

def reasonableAstList : List Ast → Prop
  | [] => True
  | e :: rest => reasonableAst e ∧ reasonableAstList rest
end

/-- Public-API contract (`base/meta.jl:659-665`):
"Re-wrap `unescaped_expr` with the same level of escaping as `original_expr` had. This is the
inverse operation of `unescape`."
In particular, for any block-free expression `ex`, `Meta.reescape(Meta.unescape(ex), ex) == ex`. -/
def ReescapeInvertsUnescape : Prop :=
  ∀ (ex : Ast), ex.noBlocks → reescape (unescape ex) ex = ex

/-- Reasonable-input tier restricting node count and string lengths via `ReasonableInt`. -/
def ReescapeInvertsUnescapeReasonable : Prop :=
  ∀ (ex : Ast),
    ex.noBlocks →
    ReasonableInt (astSize ex : Int) →
    reasonableAst ex →
    reescape (unescape ex) ex = ex

theorem ReescapeInvertsUnescapeReasonable_weaken :
    ReescapeInvertsUnescape → ReescapeInvertsUnescapeReasonable := by
  intro h ex hnb _ _
  exact h ex hnb

/-- Concrete everyday witness 1: `Expr(:var"hygienic-scope", Expr(:escape, :x), Main)` (produced
whenever a macro wraps an `esc(:x)` inside a quoted expression). `reescape` inverts it to
`Expr(:escape, Expr(:var"hygienic-scope", :x, Main))`. -/
def witnessHygEsc : Ast :=
  .hygienicScope (.escape (.sym "x")) "Main"

theorem witness_hygesc_inverted :
    reescape (unescape witnessHygEsc) witnessHygEsc =
      .escape (.hygienicScope (.sym "x") "Main") := rfl

/-- Concrete witness 2: two nested `hygienic-scope` wrappers with different modules (`ModA` outer,
`ModB` inner) have their module scopes swapped (`ModB` outer, `ModA` inner). -/
def witnessNestedScopes : Ast :=
  .hygienicScope (.hygienicScope (.sym "x") "ModB") "ModA"

theorem witness_nested_scopes_swapped :
    reescape (unescape witnessNestedScopes) witnessNestedScopes =
      .hygienicScope (.hygienicScope (.sym "x") "ModA") "ModB" := rfl

/-- Concrete witness 3: a single-statement `:block` containing `Expr(:escape, :x)` is unwrapped
by `Meta.unescape` (via `Meta.unblock`), but `Meta.reescape` drops the `:escape` completely. -/
def witnessBlockEsc : Ast :=
  .block [.line 1, .escape (.sym "x")]

theorem witness_block_esc_dropped :
    reescape (unescape witnessBlockEsc) witnessBlockEsc = .sym "x" := rfl

theorem ReescapeInvertsUnescape_refuted : ¬ ReescapeInvertsUnescape := by
  intro h
  have heq := h witnessHygEsc trivial
  rw [witness_hygesc_inverted] at heq
  cases heq

theorem ReescapeInvertsUnescapeReasonable_refuted : ¬ ReescapeInvertsUnescapeReasonable := by
  intro h
  have hsz : ReasonableInt (astSize witnessHygEsc : Int) := by
    change ReasonableInt (3 : Int)
    decide
  have hreas : reasonableAst witnessHygEsc := by
    change ReasonableInt (("x").length : Int) ∧ ReasonableInt (("Main").length : Int)
    exact ⟨by decide, by decide⟩
  have heq := h witnessHygEsc trivial hsz hreas
  rw [witness_hygesc_inverted] at heq
  cases heq

end MetaReescapeReversesNesting

/-! ## Bug 4: `Printf` `%a`/`%A` checks `if arg == 0` instead of `if x == 0` after `x = tofloat(arg)`,
causing non-zero values that underflow `Float64` to `±0.0` (e.g. `1 // big(2)^1100`) to enter the
non-zero branch with `n = 14 - 16 = -2`, moving `newpos` backwards over `"0x"` and emitting
corrupted unparseable output (`"p-1"`, `"-p-1"`, `"0xp-1"`, `"0x000000p-1"`, `"p-00000001"`) -/

namespace PrintfHexFloatUnderflowCorrupt

/-- Dyadic rational `num // 2^negPow2Exp` (a `Rational{BigInt}` in Julia Base). -/
structure DyadicRational where
  num : Int
  negPow2Exp : Nat
  deriving Repr, DecidableEq

/-- Bit length of a natural number (`0` for `0`, `⌊log2 n⌋ + 1` for `n > 0`), fuel-bounded by `n`. -/
def natBitLenAux : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | fuel + 1, n => 1 + natBitLenAux fuel (n / 2)

def natBitLen (n : Nat) : Nat :=
  natBitLenAux n n

/-- Exact sufficient condition for `Float64(num // 2^negPow2Exp)` to underflow to `±0.0`:
either `num = 0`, or `|num| / 2^negPow2Exp < 2^(-1075)` (strictly below half the smallest
`Float64` subnormal `2^(-1074)`). -/
def underflowsToFloat64Zero (d : DyadicRational) : Bool :=
  d.num == 0 || (d.negPow2Exp ≥ 1075 && natBitLen d.num.natAbs + 1075 ≤ d.negPow2Exp)

/-- Format flags and precision for a `%a`/`%A` specifier (`stdlib/Printf/src/Printf.jl:33-43`). -/
structure HexFloatSpec where
  upper : Bool := false
  plus : Bool := false
  space : Bool := false
  hash : Bool := false
  prec : Int := -1
  deriving Repr, DecidableEq

/-- Set 1-based position `idx` in a character buffer (no-op if out of bounds). -/
def setBuf (buf : List Char) (idx : Int) (c : Char) : List Char :=
  if idx ≥ 1 then buf.set (idx - 1).toNat c else buf

/-- Append `k` copies of `'0'` starting at 1-based `pos`. -/
def writeZeros : Nat → List Char → Int → List Char × Int
  | 0, buf, pos => (buf, pos)
  | k + 1, buf, pos => writeZeros k (setBuf buf pos '0') (pos + 1)

/--
Julia source: stdlib/Printf/src/Printf.jl:553-645 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
    elseif T == Val{'a'} || T == Val{'A'}
        x, neg = x < 0 || x === -Base.zero(x) ? (-x, true) : (x, false)
        newpos = pos
        if neg
            buf[newpos] = UInt8('-')
            newpos += 1
        elseif plus
            buf[newpos] = UInt8('+')
            newpos += 1
        elseif space
            buf[newpos] = UInt8(' ')
            newpos += 1
        end
        ...
        else
            buf[newpos] = UInt8('0')
            newpos += 1
            buf[newpos] = T <: Val{'a'} ? UInt8('x') : UInt8('X')
            newpos += 1
            if arg == 0
                buf[newpos] = UInt8('0')
                newpos += 1
                if prec > 0
                    buf[newpos] = UInt8('.')
                    newpos += 1
                    while prec > 0
                        buf[newpos] = UInt8('0')
                        newpos += 1
                        prec -= 1
                    end
                end
                buf[newpos] = T <: Val{'a'} ? UInt8('p') : UInt8('P')
                buf[newpos + 1] = UInt8('+')
                buf[newpos + 2] = UInt8('0')
                newpos += 3
            else
                if prec > -1
                    s, p = frexp(Float64(x))
                    sigbits = 4 * min(prec, 13)
                    s = 0.25 * round(ldexp(s, 1 + sigbits))
                    u = (reinterpret(UInt64, s) & 0x003f_ffff_ffff_ffff) >> (52 - sigbits)
                    i = n = (sizeof(u) << 1) - (leading_zeros(u) >> 2)
                else
                    s, p = frexp(x)
                    s *= 2.0
                    u = (reinterpret(UInt64, s) & 0x001f_ffff_ffff_ffff)
                    t = (trailing_zeros(u) >> 2)
                    u >>= (t << 2)
                    i = n = 14 - t
                end
                frac = u > 9 || hash || prec > 0
                while i > 1
                    ...
                end
                if frac
                    buf[newpos + 1] = UInt8('.')
                end
                buf[newpos] = T == Val{'a'} ? hex[(u & 0x0f) + 1] : HEX[(u & 0x0f) + 1]
                newpos += n + frac
                while prec > 0
                    buf[newpos] = UInt8('0')
                    newpos += 1
                    prec -= 1
                end
                buf[newpos] = T <: Val{'a'} ? UInt8('p') : UInt8('P')
                newpos += 1
                p -= 1
                buf[newpos] = p < 0 ? UInt8('-') : UInt8('+')
                p = p < 0 ? -p : p
                newpos += 1
                ...
                newpos += n
            end
        end
```
Exact buffer-level model of `fmt(::Spec{Union{Val{'a'}, Val{'A'}}})` when `x = tofloat(arg)` is
`±0.0` (with sign `neg`). Notice:
- When `arg == 0`, it takes the zero branch and emits `±0x0[.000...]p+0`.
- When `arg != 0` but `x == 0.0` (underflow!), it enters the `else` branch with `frexp(0.0) = (0.0, 0)`,
  `u = 0`: for `prec == -1`, `t = trailing_zeros(0x0) >> 2 = 16`, so `i = n = 14 - 16 = -2`, moving
  `newpos` backwards over `"0x"`; for `prec >= 0`, `i = n = 16 - (leading_zeros(0x0) >> 2) = 0`, so
  `'p'` or trailing zeros overwrite `'0'` or `'.'`; and `p - 1 = -1` emits `p-1`. -/
def fmtHexFloatZeroX (spec : HexFloatSpec) (argIsZero neg : Bool) : String :=
  let initLen := 32 + (if spec.prec > 0 then spec.prec.toNat else 0)
  let buf0 := List.replicate initLen ' '
  let (buf1, pos1) :=
    if neg then (setBuf buf0 1 '-', (2 : Int))
    else if spec.plus then (setBuf buf0 1 '+', (2 : Int))
    else if spec.space then (setBuf buf0 1 ' ', (2 : Int))
    else (buf0, (1 : Int))
  let buf2 := setBuf buf1 pos1 '0'
  let xChar := if spec.upper then 'X' else 'x'
  let pChar := if spec.upper then 'P' else 'p'
  let buf3 := setBuf buf2 (pos1 + 1) xChar
  let pos3 := pos1 + 2
  if argIsZero then
    let buf4 := setBuf buf3 pos3 '0'
    let pos4 := pos3 + 1
    let (buf5, pos5) :=
      if spec.prec > 0 then
        let b := setBuf buf4 pos4 '.'
        writeZeros spec.prec.toNat b (pos4 + 1)
      else (buf4, pos4)
    let buf6 := setBuf (setBuf (setBuf buf5 pos5 pChar) (pos5 + 1) '+') (pos5 + 2) '0'
    let endPos := pos5 + 3
    String.ofList (buf6.take (endPos - 1).toNat)
  else
    -- `x = 0.0`, so `frexp(0.0) = (0.0, 0)`, `u = 0x0`
    let n : Int :=
      if spec.prec > -1 then
        -- `(sizeof(UInt64) << 1) - (leading_zeros(UInt64(0)) >> 2) = 16 - 16 = 0`
        (16 : Int) - ((64 : Int) / 4)
      else
        -- `t = trailing_zeros(UInt64(0)) >> 2 = 16`, `n = 14 - t = -2`
        (14 : Int) - ((64 : Int) / 4)
    let frac : Bool := spec.hash || spec.prec > 0
    -- `while i > 1` does not execute since `n ≤ 0`
    let buf4 := if frac then setBuf buf3 (pos3 + 1) '.' else buf3
    let buf5 := setBuf buf4 pos3 '0'
    let pos5 := pos3 + n + (if frac then 1 else 0)
    let (buf6, pos6) :=
      if spec.prec > 0 then writeZeros spec.prec.toNat buf5 pos5
      else (buf5, pos5)
    -- `p = 0`, `p -= 1` gives `-1` -> writes `pChar`, `'-'`, `'1'`
    let buf7 := setBuf (setBuf (setBuf buf6 pos6 pChar) (pos6 + 1) '-') (pos6 + 2) '1'
    let endPos := pos6 + 3
    String.ofList (buf7.take (endPos - 1).toNat)

/-- Format a dyadic rational `d` that converts under `tofloat` to `Float64` `±0.0`. -/
def fmtDyadicHexFloat (spec : HexFloatSpec) (d : DyadicRational) : String :=
  fmtHexFloatZeroX spec (d.num == 0) (d.num < 0)

/-- Expected result: formatting `tofloat(d)` (which is `Float64` `±0.0`, so `arg == 0` is `true`). -/
def fmtConvertedZeroHexFloat (spec : HexFloatSpec) (d : DyadicRational) : String :=
  fmtHexFloatZeroX spec true (d.num < 0)

/-- Public-API contract (`stdlib/Printf/src/Printf.jl:465-488,503,553-645`):
`Printf` converts non-float numeric arguments via `x = tofloat(arg)` before formatting.
Whenever `tofloat(d)` is `Float64` `±0.0`, `%a`/`%A` must produce the same output for `d`
as for `tofloat(d)` (just as `%f`, `%e`, and `%g` already do). -/
def HexFloatAgreesWithToFloatOnZero : Prop :=
  ∀ (spec : HexFloatSpec) (d : DyadicRational),
    spec.prec ≥ -1 →
    underflowsToFloat64Zero d = true →
    fmtDyadicHexFloat spec d = fmtConvertedZeroHexFloat spec d

/-- Reasonable-input tier: precision, numerator, and exponent all satisfy `ReasonableInt`. -/
def HexFloatAgreesWithToFloatOnZeroReasonable : Prop :=
  ∀ (spec : HexFloatSpec) (d : DyadicRational),
    spec.prec ≥ -1 →
    ReasonableInt spec.prec →
    ReasonableInt d.num →
    ReasonableInt (d.negPow2Exp : Int) →
    underflowsToFloat64Zero d = true →
    fmtDyadicHexFloat spec d = fmtConvertedZeroHexFloat spec d

theorem HexFloatAgreesWithToFloatOnZeroReasonable_weaken :
    HexFloatAgreesWithToFloatOnZero → HexFloatAgreesWithToFloatOnZeroReasonable := by
  intro h spec d hprec _ _ _ hu
  exact h spec d hprec hu

/-- Concrete witness: `1 // big(2)^1100` (`num = 1`, `negPow2Exp = 1100`), which underflows
`Float64` to `0.0`. -/
def witnessTinyRational : DyadicRational := ⟨1, 1100⟩

theorem witness_tiny_underflows :
    underflowsToFloat64Zero witnessTinyRational = true := by
  decide +kernel

theorem witness_percent_a_corrupt :
    fmtDyadicHexFloat {} witnessTinyRational = "p-1" := by
  decide +kernel

theorem witness_percent_a_expected :
    fmtConvertedZeroHexFloat {} witnessTinyRational = "0x0p+0" := by
  decide +kernel

theorem witness_percent_dot0a_corrupt :
    fmtDyadicHexFloat { prec := 0 } witnessTinyRational = "0xp-1" := by
  decide +kernel

theorem witness_percent_dot5a_corrupt :
    fmtDyadicHexFloat { prec := 5 } witnessTinyRational = "0x000000p-1" := by
  decide +kernel

theorem witness_neg_percent_a_corrupt :
    fmtDyadicHexFloat {} ⟨-1, 1100⟩ = "-p-1" := by
  decide +kernel

theorem HexFloatAgreesWithToFloatOnZero_refuted : ¬ HexFloatAgreesWithToFloatOnZero := by
  intro h
  have heq := h {} witnessTinyRational (by decide) witness_tiny_underflows
  rw [witness_percent_a_corrupt, witness_percent_a_expected] at heq
  simp at heq

theorem HexFloatAgreesWithToFloatOnZeroReasonable_refuted :
    ¬ HexFloatAgreesWithToFloatOnZeroReasonable := by
  intro h
  have heq := h {} witnessTinyRational (by decide) (by decide) (by decide) (by decide)
    witness_tiny_underflows
  rw [witness_percent_a_corrupt, witness_percent_a_expected] at heq
  simp at heq

end PrintfHexFloatUnderflowCorrupt

/-! ## Bug 5: `Base.showerror(::IO, ::Printf.InvalidFormatStringError)` slices
`@view(err.format[err.end_color+1:end])` assuming single-byte characters, crashing with
`StringIndexError` whenever an invalid non-ASCII UTF-8 type specifier is followed by any text -/

namespace PrintfInvalidFormatShowErrorCrash

/-- Exact UTF-8 encoding of a valid Unicode scalar value `c : Char` into bytes. -/
def charToUtf8 (c : Char) : List UInt8 :=
  let cp := c.toNat
  if cp < 0x80 then
    [UInt8.ofNat cp]
  else if cp < 0x800 then
    [UInt8.ofNat (0xc0 + cp / 64), UInt8.ofNat (0x80 + cp % 64)]
  else if cp < 0x10000 then
    [UInt8.ofNat (0xe0 + cp / 4096),
     UInt8.ofNat (0x80 + (cp / 64) % 64),
     UInt8.ofNat (0x80 + cp % 64)]
  else
    [UInt8.ofNat (0xf0 + cp / 262144),
     UInt8.ofNat (0x80 + (cp / 4096) % 64),
     UInt8.ofNat (0x80 + (cp / 64) % 64),
     UInt8.ofNat (0x80 + cp % 64)]

def strToUtf8 (cs : List Char) : List UInt8 :=
  cs.flatMap charToUtf8

/-- In UTF-8, a byte `b` is a continuation byte iff `(b & 0xc0) == 0x80`. -/
def isContByte (b : UInt8) : Bool :=
  (b &&& 0xc0) == 0x80

/-- 1-based `Base.isvalid(s, idx)` for valid UTF-8 codeunits `bs`. -/
def isValidUtf8Idx (bs : List UInt8) (idx : Nat) : Bool :=
  if idx == 0 || idx > bs.length then false
  else match bs[idx - 1]? with
    | some b => !isContByte b
    | none => false

/-- 1-based `Base.lastindex(s)` for valid UTF-8 codeunits `bs`: largest valid 1-based index
(0 if empty). -/
def lastIndexUtf8Aux (bs : List UInt8) : Nat → Nat
  | 0 => 0
  | k + 1 => if isValidUtf8Idx bs (k + 1) then k + 1 else lastIndexUtf8Aux bs k

def lastIndexUtf8 (bs : List UInt8) : Nat :=
  lastIndexUtf8Aux bs bs.length

/-- Result of indexing `@view s[start:stop]` in Julia (`base/strings/substring.jl`). -/
inductive SliceOutcome where
  | ok
  | stringIndexError (badIdx : Nat)
  deriving Repr, DecidableEq

/-- Exact bounds & UTF-8 character-boundary check of `@view s[start:stop]`:
an empty range (`start > stop`) is valid; a non-empty range requires both endpoints to be valid
UTF-8 character start indices. -/
def checkUtf8Slice (bs : List UInt8) (start stop : Nat) : SliceOutcome :=
  if start > stop then .ok
  else if !isValidUtf8Idx bs start then .stringIndexError start
  else if !isValidUtf8Idx bs stop then .stringIndexError stop
  else .ok

def isFlagByte (b : UInt8) : Bool :=
  b == 0x2d || b == 0x2b || b == 0x20 || b == 0x30 || b == 0x23 -- '-', '+', ' ', '0', '#'

def isValidTypeSpecByte (b : UInt8) : Bool :=
  -- b"diouxXDOUeEfFgGaAcCsSpn"
  b == 0x64 || b == 0x69 || b == 0x6f || b == 0x75 || b == 0x78 || b == 0x58 ||
  b == 0x44 || b == 0x4f || b == 0x55 || b == 0x65 || b == 0x45 || b == 0x66 ||
  b == 0x46 || b == 0x67 || b == 0x47 || b == 0x61 || b == 0x41 || b == 0x63 ||
  b == 0x43 || b == 0x73 || b == 0x53 || b == 0x70 || b == 0x6e

/-- Scan to the first unescaped `'%'` (`Printf.jl:138-152`), returning its 1-based byte index
and the 1-based index of the byte immediately after it. -/
def scanToPercent : Nat → List UInt8 → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | fuel + 1, bs, pos =>
    match bs[pos - 1]? with
    | none => none
    | some b =>
      let pos' := pos + 1
      if b == 0x25 then -- '%'
        match bs[pos' - 1]? with
        | none => none
        | some b2 =>
          if b2 == 0x25 then scanToPercent fuel bs (pos' + 1)
          else some (pos, pos')
      else
        scanToPercent fuel bs pos'

/-- Skip ASCII flag bytes `- + ' ' 0 #` (`Printf.jl:161-178`), returning the 1-based index and
byte of the first non-flag byte. -/
def skipFlags : Nat → List UInt8 → Nat → Option (Nat × UInt8)
  | 0, _, _ => none
  | fuel + 1, bs, pos =>
    match bs[pos - 1]? with
    | none => none
    | some b =>
      if isFlagByte b then skipFlags fuel bs (pos + 1)
      else some (pos, b)

/--
Julia source: stdlib/Printf/src/Printf.jl:106-125,241 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function Base.showerror(io::IO, err::InvalidFormatStringError)
    io_has_color = get(io, :color, false)::Bool

    println(io, "InvalidFormatStringError: ", err.message)
    print(io, "    \"", @view(err.format[begin:prevind(err.format, err.start_color)]))
    invalid_text = @view err.format[err.start_color:err.end_color]

    printstyled(io, invalid_text, color=:red)

    # +1 is okay, since all format characters are single bytes
    println(io, @view(err.format[err.end_color+1:end]), "\"")
...
        # parse type
        !(b in b"diouxXDOUeEfFgGaAcCsSpn") && throw(InvalidFormatStringError("'$(Char(b))' is not a valid type specifier", f, last_percent_pos, pos-1))
```
Exact model of `Printf.Format` rejecting an invalid type specifier (with optional ASCII flags and
no width/precision/length modifier) followed by `Base.showerror(io, err)`:
returns `some .ok` if `showerror` slices valid UTF-8 boundaries, `some (.stringIndexError idx)`
if `showerror` crashes with `StringIndexError`, and `none` if the input does not hit that error
path. -/
def formatThenShowError (cs : List Char) : Option SliceOutcome :=
  let bs := strToUtf8 cs
  match scanToPercent (bs.length + 1) bs 1 with
  | none => none
  | some (pctPos, afterPct) =>
    match skipFlags (bs.length + 1) bs afterPct with
    | none => none
    | some (specPos, b) =>
      -- Ignore digits, '*', '.', length modifiers so we match the direct type-specifier check
      if (0x30 ≤ b && b ≤ 0x39) || b == 0x2a || b == 0x2e ||
         b == 0x68 || b == 0x6c || b == 0x4c || b == 0x6a ||
         b == 0x71 || b == 0x74 || b == 0x7a then
        none
      else if isValidTypeSpecByte b then
        none
      else
        -- `InvalidFormatStringError(..., f, start_color = pctPos, end_color = specPos)`
        let lastIdx := lastIndexUtf8 bs
        match checkUtf8Slice bs pctPos specPos with
        | .stringIndexError idx => some (.stringIndexError idx)
        | .ok => some (checkUtf8Slice bs (specPos + 1) lastIdx)

/-- Public-API contract (`stdlib/Printf/src/Printf.jl:106-125`):
For every valid Unicode string rejected by `Printf.Format` with `InvalidFormatStringError`,
`Base.showerror` must format the exception cleanly without crashing with `StringIndexError`. -/
def ShowErrorNoStringIndexError : Prop :=
  ∀ (cs : List Char) (out : SliceOutcome),
    formatThenShowError cs = some out → out = .ok

/-- Reasonable-input tier: string character length satisfies `ReasonableInt`. -/
def ShowErrorNoStringIndexErrorReasonable : Prop :=
  ∀ (cs : List Char) (out : SliceOutcome),
    ReasonableInt (cs.length : Int) →
    formatThenShowError cs = some out → out = .ok

theorem ShowErrorNoStringIndexErrorReasonable_weaken :
    ShowErrorNoStringIndexError → ShowErrorNoStringIndexErrorReasonable := by
  intro h cs out _ hf
  exact h cs out hf

/-- Concrete everyday witness: `"hello %π world"` (`'π'` = U+03C0, 2 UTF-8 bytes at indices 8..9;
`err.end_color = 8`, so `err.format[9:end]` throws `StringIndexError("hello %π world", 9)`). -/
def witnessHelloPiWorld : List Char :=
  ['h', 'e', 'l', 'l', 'o', ' ', '%', Char.ofNat 0x03c0, ' ', 'w', 'o', 'r', 'l', 'd']

theorem witness_hello_pi_crashes_at_9 :
    formatThenShowError witnessHelloPiWorld = some (.stringIndexError 9) := by
  decide +kernel

theorem ShowErrorNoStringIndexError_refuted : ¬ ShowErrorNoStringIndexError := by
  intro h
  have heq := h witnessHelloPiWorld (.stringIndexError 9) witness_hello_pi_crashes_at_9
  cases heq

theorem ShowErrorNoStringIndexErrorReasonable_refuted :
    ¬ ShowErrorNoStringIndexErrorReasonable := by
  intro h
  have heq := h witnessHelloPiWorld (.stringIndexError 9) (by decide) witness_hello_pi_crashes_at_9
  cases heq

end PrintfInvalidFormatShowErrorCrash

/-! ## Bug 6: `write(io::AnnotatedIOBuffer, s::String)` (and `SubString`, `AbstractString`, `UInt8`)
writes directly to `io.io` without clearing existing annotations in the overwritten byte range,
silently attaching stale annotations to newly written unannotated text -/

namespace AnnotatedIOBufferPlainWriteStale

/-- A `Base.RegionAnnotation` entry using 1-based inclusive codeunit indices. -/
structure RegionAnnot where
  start : Nat
  stop : Nat
  label : String
  value : String
  deriving Repr, DecidableEq

/-- State of a `Base.AnnotatedIOBuffer`: byte buffer, 0-based cursor `pos`, and `annotations`. -/
structure AIOState where
  bytes : List UInt8
  pos : Nat
  annots : List RegionAnnot
  deriving Repr, DecidableEq

/-- Exact model of `write(io::IOBuffer, data::Vector{UInt8})` at 0-based `pos`: overwrites
bytes in `[pos, pos + data.length)`, extends buffer if past end, and advances `pos`. -/
def writeRawBytes (buf : List UInt8) (pos : Nat) (data : List UInt8) : List UInt8 × Nat :=
  let prefixBytes := buf.take pos
  let padLen := pos - prefixBytes.length
  let suffixBytes := buf.drop (pos + data.length)
  (prefixBytes ++ List.replicate padLen 0 ++ data ++ suffixBytes, pos + data.length)

/--
Julia source: base/strings/annotated_io.jl:120-149 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function _clear_annotations_in_region!(annotations::Vector{RegionAnnotation}, span::UnitRange{Int})
    # Clear out any overlapping pre-existing annotations.
    filter!(ann -> first(ann.region) < first(span) || last(ann.region) > last(span), annotations)
    extras = Tuple{Int, RegionAnnotation}[]
    for i in eachindex(annotations)
        annot = annotations[i]
        region = annot.region
        # Test for partial overlap
        if first(region) <= first(span) <= last(region) || first(region) <= last(span) <= last(region)
            annotations[i] =
                @inline(setindex(annot,
                         if first(region) < first(span)
                             first(region):first(span)-1
                         else
                             last(span)+1:last(region)
                         end,
                         :region))
            # If `span` fits exactly within `region`, then we've only copied over
            # the beginning overhang, but also need to conserve the end overhang.
            if first(region) < first(span) && last(span) < last(region)
                push!(extras, (i, @inline(setindex(annot, last(span)+1:last(region), :region))))
            end
        end
    end
    # Insert any extra entries in the appropriate position
    for (offset, (i, entry)) in enumerate(extras)
        insert!(annotations, i + offset, entry)
    end
    annotations
end
```
Exact model of `_clear_annotations_in_region!` for a 1-based inclusive span `spanStart:spanStop`. -/
def clearAnnotationsInRegion (anns : List RegionAnnot) (spanStart spanStop : Nat) :
    List RegionAnnot :=
  let kept := anns.filter (fun a => a.start < spanStart || a.stop > spanStop)
  kept.flatMap fun a =>
    if (a.start ≤ spanStart && spanStart ≤ a.stop) || (a.start ≤ spanStop && spanStop ≤ a.stop) then
      if a.start < spanStart && spanStop < a.stop then
        [{ a with stop := spanStart - 1 }, { a with start := spanStop + 1 }]
      else if a.start < spanStart then
        [{ a with stop := spanStart - 1 }]
      else
        [{ a with start := spanStop + 1 }]
    else
      [a]

/--
Julia source: base/strings/annotated_io.jl:35-48 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function write(io::AnnotatedIOBuffer, astr::Union{AnnotatedString, SubString{<:AnnotatedString}})
    astr = AnnotatedString(astr)
    offset = position(io.io)
    eof(io) || _clear_annotations_in_region!(io.annotations, offset+1:offset+ncodeunits(astr))
    _insert_annotations!(io, astr.annotations)
    write(io.io, String(astr))
end
...
write(io::AnnotatedIOBuffer, x::AbstractString) = write(io.io, x)::Int
write(io::AnnotatedIOBuffer, s::Union{SubString{String}, String}) = write(io.io, s)
write(io::AnnotatedIOBuffer, s::StringViewAndSub) = write(io.io, s)::Int
write(io::AnnotatedIOBuffer, b::UInt8) = write(io.io, b)
```
Exact model of `write(io::AnnotatedIOBuffer, AnnotatedString(s))` (empty annotation list):
when `!eof(io)` (`io.pos < io.bytes.length`), clears pre-existing annotations in
`io.pos+1 : io.pos+s.length` before writing bytes. -/
def writeEmptyAnnotatedString (io : AIOState) (s : List UInt8) : AIOState :=
  let anns' :=
    if io.pos < io.bytes.length then
      clearAnnotationsInRegion io.annots (io.pos + 1) (io.pos + s.length)
    else
      io.annots
  let (bytes', pos') := writeRawBytes io.bytes io.pos s
  ⟨bytes', pos', anns'⟩

/-- Exact model of `write(io::AnnotatedIOBuffer, s::String)` (`annotated_io.jl:46`):
forwards directly to `write(io.io, s)` without ever clearing `io.annotations`. -/
def writePlainString (io : AIOState) (s : List UInt8) : AIOState :=
  let (bytes', pos') := writeRawBytes io.bytes io.pos s
  ⟨bytes', pos', io.annots⟩

/-- Public-API contract (`base/strings/annotated_io.jl:35-48,111-119`):
Writing a plain unannotated `String` `s` to an `AnnotatedIOBuffer` must leave the exact same
buffer contents and annotations as writing `AnnotatedString(s)` (an `AnnotatedString` with no
annotations). -/
def PlainWriteAgreesWithEmptyAnnotatedWrite : Prop :=
  ∀ (io : AIOState) (s : List UInt8),
    io.pos ≤ io.bytes.length →
    (∀ a ∈ io.annots, 1 ≤ a.start ∧ a.start ≤ a.stop ∧ a.stop ≤ io.bytes.length) →
    writePlainString io s = writeEmptyAnnotatedString io s

/-- Reasonable-input tier restricting buffer, string, and annotation sizes via `ReasonableInt`. -/
def PlainWriteAgreesWithEmptyAnnotatedWriteReasonable : Prop :=
  ∀ (io : AIOState) (s : List UInt8),
    io.pos ≤ io.bytes.length →
    ReasonableInt (io.bytes.length : Int) →
    ReasonableInt (io.pos : Int) →
    ReasonableInt (io.annots.length : Int) →
    ReasonableInt (s.length : Int) →
    (∀ a ∈ io.annots,
      1 ≤ a.start ∧ a.start ≤ a.stop ∧ a.stop ≤ io.bytes.length ∧
      ReasonableInt (a.start : Int) ∧ ReasonableInt (a.stop : Int) ∧
      ReasonableInt (a.label.length : Int) ∧ ReasonableInt (a.value.length : Int)) →
    writePlainString io s = writeEmptyAnnotatedString io s

theorem PlainWriteAgreesWithEmptyAnnotatedWriteReasonable_weaken :
    PlainWriteAgreesWithEmptyAnnotatedWrite → PlainWriteAgreesWithEmptyAnnotatedWriteReasonable := by
  intro h io s hpos _ _ _ _ hall
  exact h io s hpos (fun a ha =>
    let ⟨h1, h2, h3, _, _, _, _⟩ := hall a ha
    ⟨h1, h2, h3⟩)

/-- Concrete everyday witness: `AnnotatedIOBuffer` holding `AnnotatedString("hello", [(1:5, :face, :red)])`,
rewound with `seekstart(io)` (`pos = 0`), then overwritten with plain `"world"`. -/
def witnessHelloRedRewound : AIOState :=
  ⟨[0x68, 0x65, 0x6c, 0x6c, 0x6f], 0, [⟨1, 5, "face", "red"⟩]⟩

def witnessWorldBytes : List UInt8 :=
  [0x77, 0x6f, 0x72, 0x6c, 0x64]

theorem witness_plain_write_keeps_stale_red :
    (writePlainString witnessHelloRedRewound witnessWorldBytes).annots =
      [⟨1, 5, "face", "red"⟩] := by
  decide +kernel

theorem witness_annotated_write_clears_red :
    (writeEmptyAnnotatedString witnessHelloRedRewound witnessWorldBytes).annots = [] := by
  decide +kernel

theorem PlainWriteAgreesWithEmptyAnnotatedWrite_refuted :
    ¬ PlainWriteAgreesWithEmptyAnnotatedWrite := by
  intro h
  have hall : ∀ a ∈ witnessHelloRedRewound.annots,
      1 ≤ a.start ∧ a.start ≤ a.stop ∧ a.stop ≤ witnessHelloRedRewound.bytes.length := by
    intro a ha
    simp only [witnessHelloRedRewound, List.mem_singleton] at ha
    subst a
    exact ⟨by decide, by decide, by decide⟩
  have heq := h witnessHelloRedRewound witnessWorldBytes (by decide) hall
  have hann := congrArg AIOState.annots heq
  rw [witness_plain_write_keeps_stale_red, witness_annotated_write_clears_red] at hann
  cases hann

theorem PlainWriteAgreesWithEmptyAnnotatedWriteReasonable_refuted :
    ¬ PlainWriteAgreesWithEmptyAnnotatedWriteReasonable := by
  intro h
  have hall : ∀ a ∈ witnessHelloRedRewound.annots,
      1 ≤ a.start ∧ a.start ≤ a.stop ∧ a.stop ≤ witnessHelloRedRewound.bytes.length ∧
      ReasonableInt (a.start : Int) ∧ ReasonableInt (a.stop : Int) ∧
      ReasonableInt (a.label.length : Int) ∧ ReasonableInt (a.value.length : Int) := by
    intro a ha
    simp only [witnessHelloRedRewound, List.mem_singleton] at ha
    subst a
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have heq := h witnessHelloRedRewound witnessWorldBytes
    (by decide) (by decide) (by decide) (by decide) (by decide) hall
  have hann := congrArg AIOState.annots heq
  rw [witness_plain_write_keeps_stale_red, witness_annotated_write_clears_red] at hann
  cases hann

end AnnotatedIOBufferPlainWriteStale

/-! ## Bug 7: `Base._insert_annotations!` compares arbitrary annotation values with `==` / `!=`
instead of `isequal`, crashing with `TypeError: non-boolean (Missing) used in boolean context`
when writing or replacing adjacent `AnnotatedString`s with `missing` annotation values -/

namespace AnnotatedIOBufferInsertMissingCrash

/-- Annotation value domain (`value::Any` in `Base.RegionAnnotation`), including `missing`. -/
inductive AnnotVal where
  | sym (s : String)
  | int (n : Int)
  | missingVal
  deriving Repr, DecidableEq

/-- A `Base.RegionAnnotation` with an arbitrary `AnnotVal` payload. -/
structure ValRegionAnnot where
  start : Nat
  stop : Nat
  label : String
  value : AnnotVal
  deriving Repr, DecidableEq

/-- Julia's three-valued `==` on `AnnotVal`: returns `none` for `missing` (`missing == x === missing`,
`x == missing === missing`), and `some true`/`some false` otherwise. -/
def jlEqVal : AnnotVal → AnnotVal → Option Bool
  | .missingVal, _ => none
  | _, .missingVal => none
  | a, b => some (decide (a = b))

/-- Outcome of `Base._insert_annotations!` (`base/strings/annotated_io.jl:168-229`). -/
inductive InsertOutcome where
  | ok (annots : List ValRegionAnnot)
  | typeErrorMissing
  deriving Repr, DecidableEq

def InsertOutcome.isOk : InsertOutcome → Bool
  | .ok _ => true
  | .typeErrorMissing => false

/-- Check `all(1:i) do runlen ... end` at `base/strings/annotated_io.jl:177-184`, propagating
`TypeError(:if, "", Bool, missing)` whenever `old.value != new.value` evaluates to `missing`. -/
def checkRunMatch (annots newannots : List ValRegionAnnot) (offset i : Nat) :
    Nat → Option Bool
  | 0 => some true
  | k + 1 =>
    match checkRunMatch annots newannots offset i k with
    | none => none
    | some false => some false
    | some true =>
      -- `runlen = k + 1`: `new = newannots[k]`, `old = annots[annots.length - i + k]`
      match newannots[k]?, annots[annots.length - i + k]? with
      | some newA, some oldA =>
        if oldA.stop != offset || newA.start != 1 || oldA.label != newA.label then
          some false
        else
          -- `!(old.value != new.value)` evaluates `old.value == new.value` in boolean context
          jlEqVal oldA.value newA.value
      | _, _ => some false

/--
Julia source: base/strings/annotated_io.jl:168-189 @ f755f49a9e41380d7da126b3c1db9fe7f83dd027
```julia
function _insert_annotations!(annots::Vector{RegionAnnotation}, newannots::Vector{RegionAnnotation}, offset::Int = 0)
    run = @label search begin
        if !isempty(annots) && last(last(annots).region) == offset
            for i in reverse(axes(newannots, 1))
                annot = newannots[i]
                first(annot.region) == 1 || continue
                i <= length(annots) || continue
                annot.label == last(annots).label || continue
                annot.value == last(annots).value || continue
                all(1:i) do runlen
                    new = newannots[begin+runlen-1]
                    old = annots[end-i+runlen]
                    !(last(old.region) != offset ||
                    first(new.region) != 1 ||
                    old.label != new.label ||
                    old.value != new.value)
                end || continue
                break search i
            end
        end
        0
    end
```
Exact search loop of `_insert_annotations!` scanning `i = length(newannots), ..., 1`.
At line 176, `annot.value == last(annots).value || continue` evaluates `missing || continue`,
throwing `TypeError(:if, "", Bool, missing)`. -/
def searchRunLoop (annots newannots : List ValRegionAnnot) (offset : Nat)
    (lastAnn : ValRegionAnnot) : Nat → Option Nat
  | 0 => some 0
  | k + 1 =>
    -- `i = k + 1` is 1-based (`newannots[k]`)
    let i := k + 1
    match newannots[k]? with
    | none => searchRunLoop annots newannots offset lastAnn k
    | some annot =>
      if annot.start != 1 || i > annots.length || annot.label != lastAnn.label then
        searchRunLoop annots newannots offset lastAnn k
      else
        match jlEqVal annot.value lastAnn.value with
        | none => none -- `TypeError(:if, "", Bool, missing)` at line 176
        | some false => searchRunLoop annots newannots offset lastAnn k
        | some true =>
          match checkRunMatch annots newannots offset i i with
          | none => none -- `TypeError(:if, "", Bool, missing)` at line 183
          | some false => searchRunLoop annots newannots offset lastAnn k
          | some true => some i

/-- Exact model of `Base._insert_annotations!` (`base/strings/annotated_io.jl:168-229`). -/
def insertAnnotations (annots newannots : List ValRegionAnnot) (offset : Nat) : InsertOutcome :=
  let runOpt : Option Nat :=
    match annots.getLast? with
    | some lastAnn =>
      if lastAnn.stop == offset then
        searchRunLoop annots newannots offset lastAnn newannots.length
      else
        some 0
    | none => some 0
  match runOpt with
  | none => .typeErrorMissing
  | some run =>
    let keptPrefix := annots.take (annots.length - run)
    let mergedRun :=
      (List.range run).filterMap fun r =>
        match annots[annots.length - run + r]?, newannots[r]? with
        | some oldA, some newA => some { oldA with stop := newA.stop + offset }
        | _, _ => none
    let pushedTail :=
      (newannots.drop run).map fun a => { a with start := a.start + offset, stop := a.stop + offset }
    .ok (keptPrefix ++ mergedRun ++ pushedTail)

/-- Reasonable-input predicate on an `AnnotVal`. -/
def reasonableAnnotVal : AnnotVal → Prop
  | .sym s => ReasonableInt (s.length : Int)
  | .int n => ReasonableInt n
  | .missingVal => True

/-- Public-API contract (`base/strings/annotated.jl:4,26-27`, `base/strings/annotated_io.jl:35-41,152-168`):
Because `RegionAnnotation` allows arbitrary `value::Any` (including `missing`), writing valid
`AnnotatedString`s to an `AnnotatedIOBuffer` (or merging replacement annotations in `replace`)
must never crash with `TypeError` in `_insert_annotations!`. -/
def InsertAnnotationsNoTypeError : Prop :=
  ∀ (annots newannots : List ValRegionAnnot) (offset : Nat),
    (insertAnnotations annots newannots offset).isOk = true

/-- Reasonable-input tier restricting list lengths, offset, regions, and annotation values via
`ReasonableInt`. -/
def InsertAnnotationsNoTypeErrorReasonable : Prop :=
  ∀ (annots newannots : List ValRegionAnnot) (offset : Nat),
    ReasonableInt (annots.length : Int) →
    ReasonableInt (newannots.length : Int) →
    ReasonableInt (offset : Int) →
    (∀ a ∈ annots,
      ReasonableInt (a.start : Int) ∧ ReasonableInt (a.stop : Int) ∧
      ReasonableInt (a.label.length : Int) ∧ reasonableAnnotVal a.value) →
    (∀ a ∈ newannots,
      ReasonableInt (a.start : Int) ∧ ReasonableInt (a.stop : Int) ∧
      ReasonableInt (a.label.length : Int) ∧ reasonableAnnotVal a.value) →
    (insertAnnotations annots newannots offset).isOk = true

theorem InsertAnnotationsNoTypeErrorReasonable_weaken :
    InsertAnnotationsNoTypeError → InsertAnnotationsNoTypeErrorReasonable := by
  intro h annots newannots offset _ _ _ _ _
  exact h annots newannots offset

/-- Concrete everyday witness: writing `AnnotatedString("a", [(1:1, :k, missing)])` twice to an
`AnnotatedIOBuffer` (second write calls `_insert_annotations!` with `offset = 1`). -/
def witnessMissingAnnot : List ValRegionAnnot :=
  [⟨1, 1, "k", .missingVal⟩]

theorem witness_missing_insert_crashes :
    insertAnnotations witnessMissingAnnot witnessMissingAnnot 1 = .typeErrorMissing := by
  decide +kernel

theorem InsertAnnotationsNoTypeError_refuted : ¬ InsertAnnotationsNoTypeError := by
  intro h
  have hok := h witnessMissingAnnot witnessMissingAnnot 1
  rw [witness_missing_insert_crashes] at hok
  cases hok

theorem InsertAnnotationsNoTypeErrorReasonable_refuted :
    ¬ InsertAnnotationsNoTypeErrorReasonable := by
  intro h
  have hall : ∀ a ∈ witnessMissingAnnot,
      ReasonableInt (a.start : Int) ∧ ReasonableInt (a.stop : Int) ∧
      ReasonableInt (a.label.length : Int) ∧ reasonableAnnotVal a.value := by
    intro a ha
    simp only [witnessMissingAnnot, List.mem_singleton] at ha
    subst a
    exact ⟨by decide, by decide, by decide, trivial⟩
  have hok := h witnessMissingAnnot witnessMissingAnnot 1
    (by decide) (by decide) (by decide) hall hall
  rw [witness_missing_insert_crashes] at hok
  cases hok

end AnnotatedIOBufferInsertMissingCrash

end JuliaLean.Proofs.Bugs.AnnotationsMetaPrintf
