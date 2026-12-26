import JuliaLean.Proofs.Compiler.src.typeutils.SplitGroups
import JuliaLean.Proofs.Compiler.src.typeutils.Alias

/-!
The registry statements that cover `argtypes_to_type`, `unionsplitcost` and both `switchtupleunion`
methods on every input: any lattice element, with or without alias groups.
-/

namespace JuliaLean.Proofs.Compiler.src.typeutils

open JuliaLean.Compiler JuliaLean.C JuliaLean.Proofs.Compiler.Lattice

/-! ## `argtypes_to_type` -/

/-- `argtypes_to_type(argtypes)` (`Compiler/src/typeutils.jl:40-62`) on every list of lattice
elements. A `Vararg` is kept as it is, or dropped when its element type is not a valid type tag;
every other argument is widened (`widenconst_split`). The result is `Union{}` only when some
widened argument is not a valid type tag, and otherwise `Tuple{kept...}` (`KeptArg` says that every
kept argument is valid). The widening of the lattice elements that carry more than a type is stated
too: a `Const` of a non-type value gives its type, a `PartialStruct` its `typ`, and a native type
itself. -/
def ArgtypesToTypeFull : Prop :=
  ArgtypesToTypeSpec ∧
  (∀ n E (args : List LElt), Returns (argtypesToType n E args) (fun r =>
    (r = .bottom ∧ ∃ a ∈ args, InvalidArg n E a) ∨
    ∃ ks, ListRel (KeptArg n E) args ks ∧
      ∃ s₁ s₂, (jlTuple n E (ks.filterMap id)).run s₁ = .ok (r, s₂))) ∧
  (∀ n E (v : Val) s, v.isType = false →
    (widenconstSplit (n + 1) E (.const v)).run s = .ok (typeOf v, s)) ∧
  (∀ n E typ u fs ui fi s,
    (widenconstSplit (n + 1) E (.partialStruct typ u fs ui fi)).run s = .ok (typ, s)) ∧
  (∀ n E (t : Val) s, t.isType = true → (widenconstSplit n E (.ty t)).run s = .ok (t, s))

theorem argtypesToTypeFull_proven : ArgtypesToTypeFull := by
  refine ⟨argtypesToTypeSpec_proven, fun n E args s r s' h => ?_, fun n E v s hv => ?_,
    fun n E typ u fs ui fi s => rfl, fun n E t s ht => widenconstSplit_ty_run n E t ht s⟩
  · simp only [argtypesToType] at h
    obtain ⟨o, s₁, ho, h⟩ := run_bind_inv h
    have key := argtypesToTypeParams_spec n E args s o s₁ ho
    cases o with
    | none => cases h; exact .inl ⟨rfl, key⟩
    | some fs => obtain ⟨ks, hks, rfl⟩ := key; exact .inr ⟨ks, hks, _, _, h⟩
  · simp [widenconstSplit, LElt.isConst, widenconst, hv]; rfl

/-! ## `unionsplitcost` -/

theorem unionLenOf_some_pos (e : LElt) (x : Nat) (h : unionLenOf e = some x) : 1 ≤ x := by
  cases e with
  | ty t =>
    cases t with
    | union a b => simp only [unionLenOf] at h; cases h; exact unionlen_pos _
    | _ => simp [unionLenOf] at h
  | _ => simp [unionLenOf] at h

/-- `unionsplitcost(𝕃, argtypes; fargs)` (`Compiler/src/typeutils.jl:305-336`) on every input. With
the alias groups `g` that `compute_alias_groups` returns, the loop reads a value at each position
(`CostOptAt`): nothing at a follower, and at a leader the `unionlen` of the argument, widened with
`widenconst_split` first on a lattice with extended union splitting unless it is a `Vararg`. The
result is twice the product of the lengths read divided by the largest one (or by 2), capped at
`typemax(Int)`; the loop stops before the last position only on that overflow. -/
def UnionsplitcostFull : Prop :=
  UnionsplitcostSpec ∧
  ∀ n E L argtypes isVector fargs, Returns (unionsplitcost n E L argtypes isVector fargs) (fun c =>
    ∃ g, (∃ s₁ s₂, (computeAliasGroups argtypes.length fargs
        (if isVector then some argtypes else none)).run s₁ = .ok (g, s₂)) ∧
      ∃ lens : List (Option Nat), lens.length ≤ argtypes.length ∧
        (∀ j (hj : j < lens.length), CostOptAt n E L g argtypes j lens[j]) ∧
        c = min typemaxInt ((2 * costP (lens.map lenOrOne) / costM (lens.map lenOrOne) : Nat) : Int) ∧
        (lens.length < argtypes.length → c = typemaxInt))

theorem unionsplitcostFull_proven : UnionsplitcostFull := by
  refine ⟨unionsplitcostSpec_proven, fun n E L argtypes isVector fargs s c s' h => ?_⟩
  obtain ⟨g, hg, lens, hl, hP, hc, hlt⟩ := unionsplitcost_groups n E L argtypes isVector fargs s c s' h
  refine ⟨g, hg, lens, hl, hP, ?_, hlt⟩
  have hpos : ∀ x, some x ∈ lens → 1 ≤ x := by
    intro x hx
    obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
    obtain ⟨a, _, hf, hw, hn⟩ := hP j hj
    cases hlead : isLeader g (j + 1)
    · rw [hf hlead] at hjx; cases hjx
    · cases hc' : (hasExtendedUnionsplit L && !a.isVarargElt)
      · rw [hn hlead hc'] at hjx; exact unionLenOf_some_pos _ _ hjx
      · obtain ⟨w, _, _, _, hw'⟩ := hw hlead hc'
        rw [hw'] at hjx; exact unionLenOf_some_pos _ _ hjx
  rw [hc, costLoop_one_two lens hpos, costCapped, ← costF_eq_div]
  split <;> omega

/-! ## `switchtupleunion(𝕃, argtypes; fargs)` and `_switchtupleunion` -/

/-- `_switchtupleunion(𝕃, t, i, tunion, origt, groups)` (`Compiler/src/typeutils.jl:353-412`) on
every input, for any alias groups and any lattice: it appends to `tunion` one emitted value per
argument list of `CartG`, in that order. `CartG` visits the positions from `i` down to 1, skips a
follower, and at a leader either recurses (no split) or, for each member type of the leader's
`Union` (or of its `widenconst` on a lattice with extended union splitting, unless it is a `Const`
or `Vararg`), sets the leader and all its followers to that member. -/
def SwitchtupleunionGroupsSpec : Prop :=
  ∀ n E L {α : Type} (emit : Array LElt → CM α) (R : Array LElt → α → Prop),
    (∀ c s r s', (emit c).run s = .ok (r, s') → R c r) →
    ∀ groups i (t : Array LElt) (tunion : Array α), i ≤ t.size →
      Returns (switchtupleunion_ n E L emit t i tunion groups) (CartRes n E L R groups t i tunion)

theorem switchtupleunionGroupsSpec_proven : SwitchtupleunionGroupsSpec :=
  fun n E L _ emit R hemit groups => switchtupleunion_groups n E L emit R hemit groups

/-- `switchtupleunion(𝕃, argtypes; fargs)` (`Compiler/src/typeutils.jl:346-351`) on every input:
with the alias groups `compute_alias_groups` returns, the result is exactly the argument lists of
`CartG` over all positions. -/
def SwitchtupleunionLFull : Prop :=
  SwitchtupleunionLSpec ∧
  ∀ n E L argtypes fargs, Returns (switchtupleunionL n E L argtypes fargs) (fun rs =>
    ∃ g, (∃ s₁ s₂, (computeAliasGroups argtypes.length fargs (some argtypes)).run s₁ = .ok (g, s₂)) ∧
      ∃ cs, CartG n E L g argtypes.toArray argtypes.length cs ∧ rs = cs.map Array.toList)

theorem switchtupleunionLFull_proven : SwitchtupleunionLFull := by
  refine ⟨switchtupleunionLSpec_proven, fun n E L argtypes fargs s rs s' h => ?_⟩
  simp only [switchtupleunionL] at h
  obtain ⟨g, s₁, hg, h⟩ := run_bind_inv h
  obtain ⟨res, s₂, hres, h⟩ := run_bind_inv h
  obtain ⟨cs, rs', hcs, hr, hrel⟩ := switchtupleunion_groups n E L (fun t => pure t.toList)
    (fun c r => r = c.toList) (fun c s r s' h => by cases h; rfl) g argtypes.length argtypes.toArray
    #[] (by simp) s₁ res s₂ hres
  cases h
  refine ⟨g, ⟨_, _, hg⟩, cs, hcs, ?_⟩
  simp only [Array.toList_empty, List.nil_append] at hr
  rw [hr]
  exact listRel_toList hrel

end JuliaLean.Proofs.Compiler.src.typeutils
