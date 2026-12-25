import JuliaLean.CompilerChecks.Lattice

/-!
Concretization of inference lattice elements to runtime values.

`concretizesIn T env a v` says that the runtime value `v` is described by the lattice
element `a` in the runtime state `env`: the values of the local slots and the field view
of every object. It is defined from the runtime alone, never from the lattice order:

* a type `t` describes the values `v` with `isa(v, t)` by the modelled `jl_isa`
  (`src/subtype.c:4253-4309`), at any recursion budget (`Mem`);
* `Const(c)` describes the `Val.beq` class of `c`. This is the existing runtime model's
  pointer-equality fast path, not a proved characterization of Julia `===`;
* `PartialStruct(typ, undefs, fields)` describes values of type `typ` whose `i`-th field,
  read through the field view, is described by `fields[i]` when defined, is undefined when
  `undefs[i] === true` and defined when `undefs[i] === false`; a trailing `Vararg` field
  adds nothing beyond `typ` (`Compiler/src/typelattice.jl:460-545` reads the fields this
  way);
* `Conditional(slot, _, thentype, elsetype)` describes `true` when the slot's value lies in
  `thentype` and `false` when it lies in `elsetype` (the `Conditional` docstring,
  `Compiler/src/typelattice.jl:20-39`); `InterConditional` the same for an argument slot;
* `MustAlias(slot, _, vartyp, fldidx, fldtyp)` describes the values in `fldtyp` that are
  field `fldidx` of the slot's value, which lies in `vartyp` (docstring,
  `Compiler/src/typelattice.jl:67-89`); `InterMustAlias` the same;
* `PartialTypeVar`, `PartialTask` and `PartialOpaque` describe the `TypeVar`s, `Task`s and
  values of the opaque-closure type respectively;
* `LimitedAccuracy(t, _)` describes what `t` describes (it only marks lost precision).

Slots. A local wrapper (`Conditional`, `MustAlias`) names a slot together with the SSA
definition it refines (`ssadef`, `Compiler/src/typelattice.jl:40-48,90-95`), so local
slot values are read per `(slot, ssadef)` (`env.slots`); an inter-procedural wrapper
(`InterConditional`, `InterMustAlias`) names a call argument (`env.args`). An undefined
slot (`none`) constrains only through inhabitation: the branch of a conditional or alias
is possible when its type is inhabited, except that the `true` branch of a
`Conditional` with `isdefined` set requires the slot to be defined
(`Compiler/src/typelattice.jl:45-47`). How slot values evolve between program points
(the state transfer) is not modelled here.

Field view. `Val` stores the fields of immutable values (`valFields`) and the optional
`T` and `N` fields of `Vararg`s. `valRepresentedFields` preserves undefined fields as
`none`; `Env.WF` requires `env.fields` to agree wherever `Val` stores fields. Mutable
objects, other type objects and modules have explicit heap field views, constrained by
`Env.Typed` (fields respect the declared field types and counts that the field operations
report), which the join and meet laws assume.

Limitations. Union/UnionAll allocation ids are absent from `Val`, so `Val.beq` cannot
be identified with the C pointer-equality shortcut. The existing `egal` also executes
structural/alpha-equivalence fallbacks (`src/jltypes_c.lean:egalTypes/egal`); coherent
TypeVar ids alone do not identify `Val.beq` with that full result. Exact Julia `===`
concretization is therefore an open representation issue, not a theorem claimed here.
The opaque closure environment and task result are not runtime-visible, so
`PartialOpaque.env` and `PartialTask.fetch_type` constrain nothing. Immutable values
store only defined fields; Julia's undefined immutable trailing fields are absent.
-/

namespace JuliaLean.CompilerChecks

open JuliaLean.C

/-- Runtime type membership: the modelled `jl_isa` answers `true` at some budget. -/
def Mem (T : Types) (v t : Val) : Prop := ∃ m, isaRun m T v t = some true

/-- A runtime state as concretization sees it. -/
structure Env where
  /-- The value of local slot `slot` as defined by SSA definition `ssadef`
  (`env.slots slot ssadef`); `none` is an undefined slot. -/
  slots : Nat → Nat → Option Val
  /-- The value of call argument `slot`, for inter-procedural wrappers. -/
  args : Nat → Option Val
  /-- The field list of every object; a `none` entry is an undefined field. -/
  fields : Val → List (Option Val)

/-- Fields carried by `Val`, retaining undefined `Vararg.T` and `Vararg.N` fields.
`TypeofVararg` uses this field order in `Compiler/src/tfuncs.jl:2079-2102,2277-2280`;
the runtime carrier is `Val.vararg` in `JuliaLean/src/julia_h.lean`. -/
def valRepresentedFields (v : Val) : Option (List (Option Val)) :=
  match v with
  | .vararg t n => some [t, n]
  | _ => (valFields v).map (fun fs => fs.map some)

/-- The field view agrees with all fields carried by `Val`, including undefined fields. -/
def Env.WF (env : Env) : Prop :=
  ∀ (v : Val) (fs : List (Option Val)),
    valRepresentedFields v = some fs → env.fields v = fs

/-- The state with no defined slots and the represented fields only. -/
def Env.default : Env :=
  ⟨fun _ _ => none, fun _ => none, fun v => (valRepresentedFields v).getD []⟩

theorem Env.default_wf : Env.default.WF := by
  intro v fs h
  simp [Env.default, h]

/-- Stored immutable fields keep their existing, fully defined field view. -/
theorem Env.WF.stored_fields {env : Env} (hwf : env.WF) (v : Val) (fs : List Val)
    (h : valFields v = some fs) : env.fields v = fs.map some := by
  apply hwf v (fs.map some)
  cases v <;> simp_all [valRepresentedFields, valFields]

/-- Every combination of defined and undefined `T` and `N` has the represented view. -/
theorem Env.WF.vararg_fields {env : Env} (hwf : env.WF) (t n : Option Val) :
    env.fields (.vararg t n) = [t, n] :=
  hwf (.vararg t n) [t, n] rfl

theorem Env.default_vararg_fields (t n : Option Val) :
    Env.default.fields (.vararg t n) = [t, n] := rfl

/-- One runtime allocation of a `TypeVar` has one exact name and pair of bounds.
Equality here is Lean equality of the complete values, never `Val.beq`. -/
abbrev TypeVarIds := Nat → Option (String × Val × Val)

/-- The stable allocation metadata of one runtime state: variable bounds and the
exact object type at each mutable address. -/
structure RuntimeIds where
  vars : TypeVarIds
  refs : UInt64 → Option Val

mutual
/-- All occurrences of a variable id, including UnionAll binders and nested bounds,
agree with the same allocation table. -/
def Val.IdWF (ids : RuntimeIds) : Val → Prop
  | .datatype _ ps => Val.IdWFList ids ps
  | .union a b | .intersect a b | .typeapp a b => Val.IdWF ids a ∧ Val.IdWF ids b
  | .typeeq t | .typeegal t | .bits t _ => Val.IdWF ids t
  | .mutableRef t addr => ids.refs addr = some t ∧ Val.IdWF ids t
  | .unionall id name lb ub body =>
    ids.vars id = some (name, lb, ub) ∧ Val.IdWF ids lb ∧ Val.IdWF ids ub ∧ Val.IdWF ids body
  | .typevar id name lb ub =>
    ids.vars id = some (name, lb, ub) ∧ Val.IdWF ids lb ∧ Val.IdWF ids ub
  | .vararg t n => Val.IdWFOpt ids t ∧ Val.IdWFOpt ids n
  | .imm t fs => Val.IdWF ids t ∧ Val.IdWFList ids fs
  | .bottom | .long _ | .symbol _ | .module _ => True
def Val.IdWFList (ids : RuntimeIds) : List Val → Prop
  | [] => True
  | v :: vs => Val.IdWF ids v ∧ Val.IdWFList ids vs
def Val.IdWFOpt (ids : RuntimeIds) : Option Val → Prop
  | none => True
  | some v => Val.IdWF ids v
end

mutual
/-- Variable identities in every value carried by an abstract operand. -/
def Abs.IdWF (ids : RuntimeIds) : Abs → Prop
  | .ty t | .const t | .partialTypeVar t .. => Val.IdWF ids t
  | .partialStruct t _ fs => Val.IdWF ids t ∧ Abs.IdWFList ids fs
  | .conditional _ _ a b _ | .interConditional _ a b |
      .mustAlias _ _ _ a b | .interMustAlias _ _ a b => Abs.IdWF ids a ∧ Abs.IdWF ids b
  | .partialTask a | .limited a _ => Abs.IdWF ids a
  | .partialOpaque t e _ _ => Val.IdWF ids t ∧ Abs.IdWF ids e
def Abs.IdWFList (ids : RuntimeIds) : List Abs → Prop
  | [] => True
  | a :: as => Abs.IdWF ids a ∧ Abs.IdWFList ids as
end

/-- Both typename metadata and layout keys share the allocation table. -/
def Types.IdWF (ids : RuntimeIds) (T : Types) : Prop :=
  (∀ tn ∈ T.names, Val.IdWF ids tn.wrapper ∧ Val.IdWFOpt ids tn.super) ∧
    ∀ layout ∈ T.layouts, Val.IdWF ids layout.dt

/-- Runtime tags for ordinary values are closed DataTypes. Objects with dedicated
constructors in `Val` cannot be represented by supplying their tag to another
constructor. Julia allocates bits and structs with a DataType header
(`src/datatype.c:1177-1205,1793-1802`). -/
private def ordinaryTag (ty : Val) : Bool :=
  match ty with
  | .datatype name _ =>
    !ty.hasFreeTypevars && !isKind ty &&
      !["Core.Any", "Core.Int64", "Core.Symbol", "Core.Module",
        "Core.TypeVar", "Core.TypeofVararg", "Core.TypeApp", "Core.Intersect"].contains name
  | _ => false

mutual
/-- Structural runtime value invariants independent of the type metadata table.
The tag of a tuple is computed from the types of its fields. -/
def ValWF : Val → Prop
  | .imm ty fs =>
    ordinaryTag ty = true ∧
      (dtName? ty = some tupleName → ty = .datatype tupleName (fs.map typeOf)) ∧ ValWFList fs
  | .bits ty _ | .mutableRef ty _ =>
    if ordinaryTag ty && dtName? ty != some tupleName && dtName? ty != some "Core.NamedTuple"
    then True else False
  | _ => True
def ValWFList : List Val → Prop
  | [] => True
  | v :: vs => ValWF v ∧ ValWFList vs
end

theorem ValWFList.mem {vs : List Val} (h : ValWFList vs) {v : Val} (hv : v ∈ vs) : ValWF v := by
  induction vs with
  | nil => simp at hv
  | cons x xs ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · exact h.1
    · exact ih h.2 hv

theorem bits_bottom_not_wf (payload : Int) : ¬ ValWF (.bits .bottom payload) := id

theorem bits_tuple_not_wf (ps : List Val) (payload : Int) :
    ¬ ValWF (.bits (.datatype tupleName ps) payload) := by
  simp [ValWF, dtName?]

theorem bits_symbol_not_wf (payload : Int) : ¬ ValWF (.bits symbolType payload) := id

/-- Defined slots, arguments and fields of coherent owners use the same identities.
The owner premise matters: a field view is a total function on all syntactic `Val`s,
including values that cannot coexist in a single runtime allocation. -/
def Env.IdWF (ids : RuntimeIds) (env : Env) : Prop :=
  (∀ slot defn, Val.IdWFOpt ids (env.slots slot defn)) ∧
  (∀ slot, Val.IdWFOpt ids (env.args slot)) ∧
  ∀ owner, Val.IdWF ids owner → ∀ x, some x ∈ env.fields owner → Val.IdWF ids x

/-- Shared runtime domain for semantic laws. Concrete operands have valid carrier
shapes, and one allocation map covers the type metadata, abstract and concrete
operands, and reachable environment. Union and UnionAll objects themselves still
have no allocation ids. -/
def DomainWF (T : Types) (env : Env) (as : List Abs) (vs : List Val) : Prop :=
  ∃ ids : RuntimeIds, Types.IdWF ids T ∧ Abs.IdWFList ids as ∧
    Val.IdWFList ids vs ∧ ValWFList vs ∧ env.IdWF ids

theorem Val.IdWFList.mem {ids : RuntimeIds} {vs : List Val}
    (h : Val.IdWFList ids vs) {v : Val} (hv : v ∈ vs) : Val.IdWF ids v := by
  induction vs with
  | nil => simp at hv
  | cons x xs ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · exact h.1
    · exact ih h.2 hv

theorem Env.default_idWF (ids : RuntimeIds) : Env.default.IdWF ids := by
  refine ⟨fun _ _ => trivial, fun _ => trivial, ?_⟩
  intro owner hwf x hx
  cases owner <;> simp [Env.default, valRepresentedFields, valFields] at hx
  · rcases hx with hx | hx
    · cases hx
      exact hwf.1
    · cases hx
      exact hwf.2
  · exact hwf.2.mem hx

/-- Same-id variables cannot carry different names or bounds in the shared domain. -/
theorem Val.IdWF.typevar_bounds_unique {ids : RuntimeIds} {id : Nat}
    {name name' : String} {lb ub lb' ub' : Val}
    (h : Val.IdWF ids (.typevar id name lb ub))
    (h' : Val.IdWF ids (.typevar id name' lb' ub')) :
    (name, lb, ub) = (name', lb', ub') :=
  Option.some.inj (h.1.symm.trans h'.1)

/-- The same coherence rule covers the binder stored inline in a UnionAll. -/
theorem Val.IdWF.unionall_bounds_unique {ids : RuntimeIds} {id : Nat}
    {name name' : String} {lb ub lb' ub' body body' : Val}
    (h : Val.IdWF ids (.unionall id name lb ub body))
    (h' : Val.IdWF ids (.unionall id name' lb' ub' body')) :
    (name, lb, ub) = (name', lb', ub') :=
  Option.some.inj (h.1.symm.trans h'.1)

/-- A mutable address cannot be given conflicting type tags anywhere in the domain. -/
theorem Val.IdWF.reference_type_unique {ids : RuntimeIds} {addr : UInt64} {ty ty' : Val}
    (h : Val.IdWF ids (.mutableRef ty addr))
    (h' : Val.IdWF ids (.mutableRef ty' addr)) : ty = ty' :=
  Option.some.inj (h.1.symm.trans h'.1)

mutual
/-- `v` is described by `a` in the state `env`. -/
def concretizesIn (T : Types) (env : Env) (a : Abs) (v : Val) : Prop :=
  match a with
  | .ty t => Mem T v t
  | .const c => (v == c) = true
  | .partialStruct typ undefs fields =>
    Mem T v typ ∧ fieldsIn T env undefs fields (env.fields v)
  | .conditional slot ssadef tt ee isdef =>
    (valAsBool v = some true ∧
      match env.slots slot ssadef with
      | some x => concretizesIn T env tt x
      | none => isdef = false ∧ ∃ x, concretizesIn T env tt x) ∨
    (valAsBool v = some false ∧
      match env.slots slot ssadef with
      | some x => concretizesIn T env ee x
      | none => ∃ x, concretizesIn T env ee x)
  | .interConditional slot tt ee =>
    (valAsBool v = some true ∧
      match env.args slot with
      | some x => concretizesIn T env tt x
      | none => ∃ x, concretizesIn T env tt x) ∨
    (valAsBool v = some false ∧
      match env.args slot with
      | some x => concretizesIn T env ee x
      | none => ∃ x, concretizesIn T env ee x)
  | .mustAlias slot ssadef fldidx vartyp fldtyp =>
    concretizesIn T env fldtyp v ∧
      match env.slots slot ssadef with
      | some x =>
        concretizesIn T env vartyp x ∧
          ∃ y, (env.fields x)[fldidx - 1]? = some (some y) ∧ (y == v) = true
      | none => ∃ x, concretizesIn T env vartyp x
  | .interMustAlias slot fldidx vartyp fldtyp =>
    concretizesIn T env fldtyp v ∧
      match env.args slot with
      | some x =>
        concretizesIn T env vartyp x ∧
          ∃ y, (env.fields x)[fldidx - 1]? = some (some y) ∧ (y == v) = true
      | none => ∃ x, concretizesIn T env vartyp x
  | .partialTypeVar .. => Mem T v tvarType
  | .partialTask _ => Mem T v taskType
  | .partialOpaque typ _ _ _ => Mem T v typ
  | .limited t _ => concretizesIn T env t v
termination_by structural a

/-- The field clauses of `PartialStruct`, field by field (0-based): a defined field is
described by `fields[i]` and not `undefs[i] === true`; an undefined field has not
`undefs[i] === false`; a missing field is impossible; a `Vararg` field adds nothing. -/
def fieldsIn (T : Types) (env : Env) (undefs : List (Option Bool)) (fields : List Abs)
    (vs : List (Option Val)) : Prop :=
  match fields with
  | [] => True
  | f :: fs =>
    (isvarargAbs f = true ∨
      match vs with
      | some x :: _ => concretizesIn T env f x ∧ undefs.head? ≠ some (some true)
      | none :: _ => undefs.head? ≠ some (some false)
      | [] => False) ∧
    fieldsIn T env undefs.tail fs vs.tail
termination_by structural fields
end

/-- `v` is described by `a` in some well-formed state. -/
def concretizes (T : Types) (a : Abs) (v : Val) : Prop :=
  ∃ env, env.WF ∧ concretizesIn T env a v

theorem concretizesIn_const_iff (T : Types) (env : Env) (c v : Val) :
    concretizesIn T env (.const c) v ↔ (v == c) = true := by
  first | exact Iff.rfl | simp [concretizesIn]

theorem concretizesIn_ty_iff (T : Types) (env : Env) (t v : Val) :
    concretizesIn T env (.ty t) v ↔ Mem T v t := by
  first | exact Iff.rfl | simp [concretizesIn]

theorem concretizes_const_iff (T : Types) (c v : Val) :
    concretizes T (.const c) v ↔ (v == c) = true :=
  ⟨fun ⟨env, _, h⟩ => (concretizesIn_const_iff T env c v).mp h,
   fun h => ⟨Env.default, Env.default_wf, (concretizesIn_const_iff T Env.default c v).mpr h⟩⟩

theorem concretizes_ty_iff (T : Types) (t v : Val) :
    concretizes T (.ty t) v ↔ Mem T v t :=
  ⟨fun ⟨env, _, h⟩ => (concretizesIn_ty_iff T env t v).mp h,
   fun h => ⟨Env.default, Env.default_wf, (concretizesIn_ty_iff T Env.default t v).mpr h⟩⟩

/-- A `TypeofVararg` partial with a defined `T` and undefined `N` describes `Vararg{Int}`
whenever runtime type membership holds (`Compiler/src/tfuncs.jl:2079-2102,2277-2280`). -/
theorem concretizesIn_partialStruct_vararg_missing_length (T : Types) (env : Env)
    (hwf : env.WF) (hmem : Mem T (.vararg (some longType) none) varargType) :
    concretizesIn T env
      (.partialStruct varargType [some false, some true] [.const longType, absBottom])
      (.vararg (some longType) none) := by
  change Mem T (.vararg (some longType) none) varargType ∧
    fieldsIn T env [some false, some true] [.const longType, absBottom]
      (env.fields (.vararg (some longType) none))
  refine ⟨hmem, ?_⟩
  rw [hwf.vararg_fields]
  have hconst : (longType == longType) = true := by decide
  simp [fieldsIn, concretizesIn, isvarargAbs, absBottom, hconst]

mutual
/-- Source well-formedness: type objects, constructor wrappers and trailing Vararg fields. -/
def absWF : Abs → Bool
  | .ty t => t.isType
  | .const _ => true
  | .partialStruct typ _ fields => typ.isType && psFieldsWF fields
  | .conditional _ _ tt ee _ =>
    !isSlotWrapper tt && !isSlotWrapper ee && absWF tt && absWF ee
  | .interConditional _ tt ee =>
    !isSlotWrapper tt && !isSlotWrapper ee && absWF tt && absWF ee
  | .mustAlias _ _ _ vt ft =>
    !isSlotWrapper vt && !isSlotWrapper ft && absWF vt && absWF ft
  | .interMustAlias _ _ vt ft =>
    !isSlotWrapper vt && !isSlotWrapper ft && absWF vt && absWF ft
  | .partialTypeVar tv .. => tv.isTypevar
  | .partialTask f => !isSlotWrapper f && absWF f
  | .partialOpaque typ e _ _ => typ.isType && !isSlotWrapper e && absWF e
  | .limited t _ => (match t with | .limited .. => false | _ => true) && absWF t
/-- `PartialStruct` fields: well formed, no slot wrappers, `Vararg` only last. -/
def psFieldsWF : List Abs → Bool
  | [] => true
  | f :: fs =>
    (if fs.isEmpty then isvarargAbs f else false) ||
      (!isSlotWrapper f && !isvarargAbs f && absWF f && psFieldsWF fs)
end

/-- A trailing Vararg is the parent's own tuple parameter, as preserved by
`tuple_tfunc` (`Compiler/src/tfuncs.jl:2305-2370`) and the field-preserving
`PartialStruct` formation paths. It carries no extra information to skip in `⊑`.
The explicit undef vector has one entry per abstract field. -/
def PartialStructShape (typ : Val) (undefs : List (Option Bool)) (fields : List Abs) : Prop :=
  undefs.length = fields.length ∧
  ∀ (i : Nat) (f : Abs), fields[i]? = some f → isvarargAbs f = true →
    ∃ (ps : List Val) (va : Val),
      unwrapUnionallV typ = .datatype tupleName ps ∧
      ps.length = fields.length ∧ ps[i]? = some va ∧ f = .ty va

mutual
/-- The constructor invariants needed by lattice laws, recursively. -/
def Abs.ShapeWF : Abs → Prop
  | .partialStruct typ undefs fs => PartialStructShape typ undefs fs ∧ Abs.ShapesWF fs
  | .conditional _ _ a b _ | .interConditional _ a b |
      .mustAlias _ _ _ a b | .interMustAlias _ _ a b => Abs.ShapeWF a ∧ Abs.ShapeWF b
  | .partialTask a | .limited a _ => Abs.ShapeWF a
  | .partialOpaque _ e _ _ => Abs.ShapeWF e
  | _ => True
def Abs.ShapesWF : List Abs → Prop
  | [] => True
  | a :: as => Abs.ShapeWF a ∧ Abs.ShapesWF as
end

/-- A source-constructible operand accepted by this lattice layer. -/
def Abs.SourceWF (L : Lattice) (a : Abs) : Prop :=
  L.isValid a = true ∧ absWF a = true ∧ Abs.ShapeWF a


/-- The tuple value with elements `vs`. -/
def valTupleOf (vs : List Val) : Val := .imm (.datatype tupleName (vs.map typeOf)) vs

/-- The heap part of the field view respects the field types and counts `F` reports for
objects whose fields `Val` does not store. -/
def Env.Typed (T : Types) (F : FieldOps) (env : Env) : Prop :=
  (∀ (v dt ft x : Val) (i : Nat),
    DomainWF T env [.ty dt] [v, x] → dt.isType = true → ValWF v → ValWF x →
    valFields v = none → Mem T v dt →
    F.fieldtype dt i = some ft → (env.fields v)[i - 1]? = some (some x) → Mem T x ft) ∧
  (∀ (v dt : Val) (k : Nat),
    DomainWF T env [.ty dt] [v] → dt.isType = true → ValWF v →
    valFields v = none → Mem T v dt →
    F.fieldcount dt = some k → (env.fields v).length = k)

/-- Soundness of the field operations `tmerge`/`tmeet` call: each op's result describes
the runtime field or tuple it abstracts. Field indices are 1-based. -/
def FieldOps.Sound (T : Types) (F : FieldOps) : Prop :=
  (∀ (L : Lattice) (s r : Abs) (i : Nat) (env : Env) (v x : Val),
    StdLattice L → Abs.SourceWF L s → DomainWF T env [s] [v, x] → ValWF v → ValWF x →
    env.WF → env.Typed T F → F.getfield L s i = some r → concretizesIn T env s v →
    (env.fields v)[i - 1]? = some (some x) → concretizesIn T env r x) ∧
  (∀ (dt ft v x : Val) (i : Nat) (fs : List Val),
    DomainWF T Env.default [.ty dt] [v, x] → dt.isType = true → ValWF v → ValWF x →
    F.fieldtype dt i = some ft → Mem T v dt → valFields v = some fs →
    fs[i - 1]? = some x → Mem T x ft) ∧
  (∀ (dt v : Val) (k : Nat) (fs : List Val),
    DomainWF T Env.default [.ty dt] [v] → dt.isType = true → ValWF v →
    F.fieldcount dt = some k → Mem T v dt → valFields v = some fs → fs.length = k) ∧
  (∀ (L : Lattice) (xs : List Abs) (r : Abs) (env : Env) (vs : List Val),
    StdLattice L → psFieldsWF xs = true → Abs.ShapesWF xs →
    (∀ a ∈ xs, isvarargAbs a = true ∨ L.isValid a = true) →
    DomainWF T env xs vs → (∀ v ∈ vs, ValWF v) →
    env.WF → F.tuple L xs = some r → xs.length = vs.length →
    (∀ (i : Nat) (x : Abs) (w : Val), xs[i]? = some x → vs[i]? = some w →
      concretizesIn T env x w) →
    concretizesIn T env r (valTupleOf vs))

end JuliaLean.CompilerChecks
