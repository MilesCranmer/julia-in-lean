import JuliaLean.CompilerChecks.RuntimeBridge
import JuliaLean.CompilerChecks.Concretize
import JuliaLean.CompilerChecks.LatticeProperties
import JuliaLean.Registry.Types

/-!
Soundness of the transfer functions of `JuliaLean/CompilerChecks/Tfuncs.lean` against the runtime
models, and soundness of the effect claims computed for them.

Return-type soundness: whenever every argument value lies in the concretization of its lattice
element (`concretizesIn`, with one slot environment shared by all arguments and the result, so
`Conditional` results are checked against the same slots) and the runtime call returns `r`,
then `r` lies in the concretization of the transfer function's output. Calls that throw are
not results; model errors (`RtErr.model`, an erroring transfer function) make no claim.

Effect soundness: `nothrow` claims exclude every Julia exception of the runtime model;
`:consistent` claims give egal results for egal arguments (`jl_egal` model), and for
`getfield`/`isdefined` also across every legal heap evolution (`ValHeapEvolves`).

Preconditions that Julia's runtime guarantees and the representation does not enforce by
construction are explicit: coherent variable bounds and mutable-address type tags
(`DomainWF`), fresh ids (`FreshFor`), top-level reference typing (`RefsTyped`),
and objects whose fields agree with their declarations
(`ObjWellTyped`), declaration tables whose field types are covariant in the parameters
(`DeclsSound`), and the `FieldOps` record used by `tmerge`/`tmeet` being sound
(`FieldOps.Sound`).
-/

namespace JuliaLean.CompilerChecks

open JuliaLean.C

/-! ## Preconditions -/

mutual
/-- The largest `TypeVar` id in a lattice element (`Val.maxId` on its types). -/
def Abs.maxId : Abs → Nat
  | .ty t | .const t => Val.maxId t
  | .partialStruct t _ fs => max (Val.maxId t) (Abs.maxIdList fs)
  | .conditional _ _ a b _ | .interConditional _ a b => max (Abs.maxId a) (Abs.maxId b)
  | .mustAlias _ _ _ a b | .interMustAlias _ _ a b => max (Abs.maxId a) (Abs.maxId b)
  | .partialTypeVar t _ _ => Val.maxId t
  | .partialTask a => Abs.maxId a
  | .partialOpaque t e _ _ => max (Val.maxId t) (Abs.maxId e)
  | .limited a _ => Abs.maxId a
def Abs.maxIdList : List Abs → Nat
  | [] => 0
  | a :: as => max (Abs.maxId a) (Abs.maxIdList as)
end

/-- The fresh-`TypeVar` counter `s` is above every id in typename wrappers, supertypes,
layout keys, lattice arguments and runtime values. Julia allocates a new `TypeVar`
object. Runtime values are also well formed (`ValWF`). -/
def FreshFor (s : Nat) (T : Types) (as : List Abs) (vs : List Val) : Prop :=
  typesMaxId T < s ∧ (∀ a ∈ as, a.maxId < s) ∧ (∀ v ∈ vs, Val.maxId v < s ∧ ValWF v)

/-- A heap typing: the type of the mutable object at each address. -/
abbrev ValHeapTypes := UInt64 → Option Val

/-- A mutable reference names the type of the object at its address (one address, one object). -/
def RefsTyped (HT : ValHeapTypes) (v : Val) : Prop :=
  ∀ ty a, v = .mutableRef ty a → HT a = some ty

/-- The heap agrees with the heap typing. -/
def ValHeapTyped (HT : ValHeapTypes) (H : ValHeap) : Prop :=
  ∀ a, (H a).isSome → (HT a).isSome

/-- The minimum number of always-initialized fields of a runtime type with `nf` slots. -/
def minInitialized (D : Decls) (ty : Val) (nf : Nat) : Nat :=
  match ty with
  | .datatype nm _ =>
    if nm == tupleName || nm == namedTupleName then nf
    else match D nm with
      | some d => d.names.length - d.nUninitialized
      | none => nf
  | _ => nf

/-- A runtime object agrees with its declaration: mutable type names are exactly the heap
objects, the slot count is the declared field count, every defined slot holds an instance of
its declared field type, and the always-initialized prefix is defined. Every isbits field is
defined even outside that prefix (`jl_field_isdefined`, `src/datatype.c:2382-2393`). -/
def ObjWellTyped (T : Types) (D : Decls) (H : ValHeap) (v : Val) : Prop :=
  (∀ nm ps tn, JuliaLean.C.typeOf v = .datatype nm ps → T.names.find? nm = some tn →
    (tn.mutable = true ↔ ∃ ty a, v = .mutableRef ty a)) ∧
  ∀ slots, fieldSlots H v = some slots →
    (∀ fts, fieldTypesOfRuntime D (JuliaLean.C.typeOf v) = some fts →
      slots.length = fts.length ∧
      (∀ (i : Nat) (x ft : Val), slots[i]? = some (some x) → fts[i]? = some ft → Mem T x ft) ∧
      ∀ (i : Nat) (ft : Val) (k s s' : Nat), fts[i]? = some ft →
        (isBits k T ft).run s = .ok (true, s') → slotDefined slots[i]? = true) ∧
    ∀ i : Nat, i < minInitialized D (JuliaLean.C.typeOf v) slots.length → slotDefined slots[i]? = true
where
  /-- The concrete field types of a runtime type (`jl_get_fieldtypes` of `typeof(v)`). -/
  fieldTypesOfRuntime (D : Decls) : Val → Option (List Val)
    | .datatype nm ps =>
      if nm == tupleName then some ps
      else if nm == namedTupleName then
        match ps with
        | [_, .datatype tn tps] => if tn == tupleName then some tps else none
        | _ => none
      else (D nm).bind (·.types ps)
    | _ => none

/-- Declared field types are covariant in the parameters: a subtype instance of the same type
name has as many fields, each a subtype of the corresponding field type. -/
def DeclsSound (T : Types) (D : Decls) : Prop :=
  ∀ nm d ps ps' fts fts',
    DomainWF T Env.default [.ty (.datatype nm ps), .ty (.datatype nm ps')] [] →
    D nm = some d → d.types ps = some fts → d.types ps' = some fts' →
    (∃ m, subtypeRun m T (.datatype nm ps') (.datatype nm ps) = some true) →
    fts'.length = fts.length ∧
    ∀ (i : Nat) (ft ft' : Val), fts[i]? = some ft → fts'[i]? = some ft' → ∃ m, subtypeRun m T ft' ft = some true

/-- Whether slot `i` (0-based) of objects of runtime type `ty` is `const`. -/
def slotIsConst (D : Decls) (ty : Val) (i : Nat) : Bool :=
  match ty with
  | .datatype nm _ => match D nm with
    | some d => d.consts.getD i false
    | none => false
  | _ => false

/-- `H₂` is reachable from `H₁` by Julia's mutations: every object keeps its slot count,
defined slots stay defined (fields cannot be unset), and `const` slots keep their state. -/
def ValHeapEvolves (D : Decls) (HT : ValHeapTypes) (H₁ H₂ : ValHeap) : Prop :=
  ∀ a slots₁, H₁ a = some slots₁ → ∃ slots₂, H₂ a = some slots₂ ∧
    slots₂.length = slots₁.length ∧
    (∀ i : Nat, slotDefined slots₁[i]? = true → slotDefined slots₂[i]? = true) ∧
    (∀ (ty : Val) (i : Nat), HT a = some ty → slotIsConst D ty i = true → slots₂[i]? = slots₁[i]?)

/-- `jl_egal` (model) answers `true` at some budget. -/
def EgalTrue (T : Types) (a b : Val) : Prop :=
  ∃ j s, (egal j T a b).run 0 = .ok (true, s)

/-- A transfer-function run that returns `out`. -/
def RunsTo (m : CM Abs) (s : Nat) (out : Abs) : Prop :=
  ∃ s', m.run s = .ok (out, s')

/-! ## `add_ptr` / `sub_ptr` -/

/-- Return-type soundness of a pointer-arithmetic transfer function `tf` against `jl_add_ptr`
and `jl_sub_ptr`, for every lattice, argument elements and argument values. -/
def PointerarithSoundFor (tf : Lattice → Abs → Abs → Abs) : Prop :=
  ∀ (T : Types) (L : Lattice) (env : Env) (ap ao : Abs) (p o r : Val),
    DomainWF T env [ap, ao] [p, o] →
    ValWF p → ValWF o → env.WF → concretizesIn T env ap p → concretizesIn T env ao o →
    (addPtrRun p o = .ok r ∨ subPtrRun p o = .ok r) →
    concretizesIn T env (tf L ap ao) r

/-- `pointerarith_tfunc` (`Compiler/src/tfuncs.jl:780-782`) is sound. -/
def pointerarithTfuncSound : Prop := PointerarithSoundFor pointerarithTfunc

/-- The `nothrow` claim of `intrinsic_effects` for `add_ptr`/`sub_ptr`
(`Compiler/src/tfuncs.jl:3494-3499`, `:3532-3534`, `:3561-3580`) holds: no `TypeError` (the only
exception of `jl_add_ptr`/`jl_sub_ptr`). -/
def pointerarithNothrowSound : Prop :=
  ∀ (fuel k : Nat) (T : Types) (env : Env) (ap ao : Abs) (p o : Val),
    DomainWF T env [ap, ao] [p, o] →
    pointerarithNothrow fuel k T ap ao = some true →
    env.WF → concretizesIn T env ap p → concretizesIn T env ao o →
    addPtrRun p o ≠ .error .typeError ∧ subPtrRun p o ≠ .error .typeError

/-- The `:consistent` claim of `intrinsic_effects` for `add_ptr`/`sub_ptr` (`ALWAYS_TRUE`:
pure and not in `_INCONSISTENT_INTRINSICS`, `Compiler/src/tfuncs.jl:3568-3573`): egal arguments
give egal results, and a call returns iff the other does. -/
def pointerarithConsistent : Prop :=
  ∀ (T : Types) (p p' o o' r : Val), EgalTrue T p p' → EgalTrue T o o' →
    (addPtrRun p o = .ok r → ∃ r', addPtrRun p' o' = .ok r' ∧ EgalTrue T r r') ∧
    (subPtrRun p o = .ok r → ∃ r', subPtrRun p' o' = .ok r' ∧ EgalTrue T r r')

/-! ## `typeof` -/

/-- `typeof_tfunc` (`Compiler/src/tfuncs.jl:882-927`) is sound against `jl_f_typeof`. -/
def typeofTfuncSound : Prop :=
  ∀ (k : Nat) (T : Types) (env : Env) (a : Abs) (v : Val) (s : Nat) (out : Abs),
    DomainWF T env [a] [v] →
    FreshFor s T [a] [v] → env.WF → concretizesIn T env a v →
    RunsTo (typeofTfunc k T a) s out → concretizesIn T env out (typeofRun v)

/-- The `:consistent` claim for `typeof` (`_CONSISTENT_BUILTINS`, `Compiler/src/tfuncs.jl:2723`):
egal arguments have egal types. -/
def typeofConsistent : Prop :=
  ∀ (T : Types) (HT : ValHeapTypes) (v v' : Val), RefsTyped HT v → RefsTyped HT v' →
    EgalTrue T v v' → EgalTrue T (typeofRun v) (typeofRun v')

/-! ## `===` -/

/-- `egal_tfunc` (`Compiler/src/tfuncs.jl:366-400`) is sound against `jl_f_is`, in every lattice. -/
def egalTfuncSound : Prop :=
  ∀ (k j : Nat) (T : Types) (L : Lattice) (env : Env) (x y : Abs) (vx vy r : Val) (s : Nat)
    (out : Abs),
    DomainWF T env [x, y] [vx, vy] →
    ValWF vx → ValWF vy → env.WF → concretizesIn T env x vx → concretizesIn T env y vy →
    egalRun j T vx vy = .ok r → RunsTo (egalTfunc k T L x y) s out →
    concretizesIn T env out r

/-- The `:consistent` claim for `===` (`_CONSISTENT_BUILTINS`, `Compiler/src/tfuncs.jl:2723`):
egal arguments give the same answer. -/
def egalConsistent : Prop :=
  ∀ (T : Types) (HT : ValHeapTypes) (a a' b b' r r' : Val) (j j' : Nat),
    RefsTyped HT a → RefsTyped HT a' → RefsTyped HT b → RefsTyped HT b' →
    EgalTrue T a a' → EgalTrue T b b' →
    egalRun j T a b = .ok r → egalRun j' T a' b' = .ok r' → r = r'

/-! ## `typeassert` -/

/-- `typeassert_tfunc` (`Compiler/src/tfuncs.jl:947-951`, through `instanceof_tfunc` and `tmeet`)
is sound against `jl_f_typeassert`. -/
def typeassertTfuncSound : Prop :=
  ∀ (fuel k j : Nat) (T : Types) (F : FieldOps) (L : Lattice) (env : Env)
    (v t : Abs) (vv tv r : Val) (s : Nat) (out : Abs),
    DomainWF T env [v, t] [vv, tv] →
    FieldOps.Sound T F → env.Typed T F → FreshFor s T [v, t] [vv, tv] →
    env.WF → concretizesIn T env v vv → concretizesIn T env t tv →
    typeassertRun j T vv tv = .ok r → RunsTo (typeassertTfunc fuel k T F L v t) s out →
    concretizesIn T env out r

/-- The `nothrow` claim `typeassert_nothrow` (`Compiler/src/tfuncs.jl:954-963`) holds: no
`TypeError`. -/
def typeassertNothrowSound : Prop :=
  ∀ (fuel k j : Nat) (T : Types) (L : Lattice) (env : Env) (v t : Abs) (vv tv : Val),
    DomainWF T env [v, t] [vv, tv] →
    typeassertNothrow fuel k T L v t = some true →
    env.WF → concretizesIn T env v vv → concretizesIn T env t tv →
    typeassertRun j T vv tv ≠ .error .typeError

/-! ## `isdefined` and `getfield` -/

/-- The concretization's runtime field view is the heap's (`Env.fields`, `Concretize.lean`). -/
def EnvMatchesHeap (env : Env) (H : ValHeap) : Prop :=
  ∀ v slots, fieldSlots H v = some slots → env.fields v = slots

/-- The shared runtime context of a field access: the compile-time heap `Hc` evolves into the
runtime heap `H`, the receiver is a well-typed object whose references agree with the typing. -/
def FieldContext (T : Types) (D : Decls) (HT : ValHeapTypes) (Hc H : ValHeap) (env : Env)
    (v : Val) : Prop :=
  DeclsSound T D ∧ ValHeapTyped HT Hc ∧ ValHeapEvolves D HT Hc H ∧ RefsTyped HT v ∧
    ObjWellTyped T D H v ∧ EnvMatchesHeap env H

/-- `isdefined_tfunc` (`Compiler/src/tfuncs.jl:424-485`) is sound against `jl_f_isdefined`. -/
def isdefinedTfuncSound : Prop :=
  ∀ (fuel k : Nat) (D : Decls) (T : Types) (HT : ValHeapTypes) (Hc H : ValHeap) (F : FieldOps)
    (env : Env) (a sym : Abs) (v name r : Val) (s : Nat) (out : Abs),
    DomainWF T env [a, sym] [v, name] →
    FieldOps.Sound T F → env.Typed T F → FreshFor s T [a, sym] [v, name] → FieldContext T D HT Hc H env v →
    env.WF → concretizesIn T env a v → concretizesIn T env sym name →
    DefinedReturns D H v name r → RunsTo (isdefinedTfunc fuel k D T Hc F a sym) s out →
    concretizesIn T env out r

/-- `getfield_tfunc` (`Compiler/src/tfuncs.jl:1183-1405`, 2-argument form) is sound against
`jl_f_getfield`, in every lattice. -/
def getfieldTfuncSound : Prop :=
  ∀ (fuel k : Nat) (D : Decls) (T : Types) (HT : ValHeapTypes) (Hc H : ValHeap) (F : FieldOps)
    (L : Lattice) (env : Env) (a nm : Abs) (v name r : Val) (s : Nat) (out : Abs),
    DomainWF T env [a, nm] [v, name] →
    FieldOps.Sound T F → env.Typed T F → FreshFor s T [a, nm] [v, name] → FieldContext T D HT Hc H env v →
    env.WF → concretizesIn T env a v → concretizesIn T env nm name →
    FieldReturns D H v name r → RunsTo (getfieldTfunc fuel k D T Hc F L a nm) s out →
    concretizesIn T env out r

/-- The `nothrow` claim `isdefined_nothrow` (`Compiler/src/tfuncs.jl:410-419`) holds: every
non-returning outcome is a model error. -/
def isdefinedNothrowSound : Prop :=
  ∀ (fuel k : Nat) (D : Decls) (T : Types) (HT : ValHeapTypes) (Hc H : ValHeap) (L : Lattice)
    (env : Env) (a sym : Abs) (v name : Val) (e : RtErr),
    DomainWF T env [a, sym] [v, name] →
    FieldContext T D HT Hc H env v →
    isdefinedNothrow fuel k T L a sym = some true →
    env.WF → concretizesIn T env a v → concretizesIn T env sym name →
    isdefinedRun D H v name = .error e → ∃ msg, e = .model msg

/-- The `nothrow` claim `getfield_nothrow` (`Compiler/src/tfuncs.jl:1092-1167`, 2-argument
form) holds: every non-returning outcome is a model error. -/
def getfieldRefinementNothrowSound : Prop :=
  ∀ (fuel k : Nat) (D : Decls) (T : Types) (HT : ValHeapTypes) (Hc H : ValHeap) (F : FieldOps)
    (L : Lattice) (env : Env) (a nm : Abs) (v name : Val) (s s' : Nat) (e : RtErr),
    DomainWF T env [a, nm] [v, name] →
    FieldOps.Sound T F → env.Typed T F → FieldContext T D HT Hc H env v →
    (getfieldNothrow fuel k D T Hc F L a nm).run s = .ok (true, s') →
    env.WF → concretizesIn T env a v → concretizesIn T env nm name →
    getfieldRun D H v name = .error e → ∃ msg, e = .model msg

/-- The same nothrow claim excludes actual Julia exceptions from the existing dispatcher
on the complete shared representation domain. Internal/unmodelled failures remain distinct. -/
def getfieldDispatchNothrowSound : Prop :=
  ∀ (fuel k : Nat) (D : Decls) (T : Types) (HT : ValHeapTypes) (Hc : ValHeap) (F : FieldOps)
    (L : Lattice) (env : Env) (a nm : Abs) (v name : Val) (s s' : Nat)
    (st st' : JuliaLean.ExecState) (o : JuliaLean.Obj) (ty : Val) (msg : String),
    DomainWF T env [a, nm] [v, name] → FieldOps.Sound T F → env.Typed T F →
    FieldContext T D HT Hc (objectHeap st.heap) env v →
    objectVal st.heap o = some v → JuliaLean.C.typeOf v ≠ moduleType → FieldNamesAgree D st v name →
    (getfieldNothrow fuel k D T Hc F L a nm).run s = .ok (true, s') →
    env.WF → concretizesIn T env a v → concretizesIn T env nm name →
    (dispatchGetfield o name).run st ≠ (.error (.exc ty msg), st')

/-- Both field runtime representations satisfy the same source-level nothrow claim. -/
def getfieldNothrowSound : Prop :=
  getfieldRefinementNothrowSound ∧ getfieldDispatchNothrowSound

/-- The `:consistent = ALWAYS_TRUE` claim of `getfield_effects` (`Compiler/src/tfuncs.jl:2935-2987`)
holds: across every legal evolution of the heap, a returning `getfield` keeps returning an egal
value. -/
def getfieldConsistentSound : Prop :=
  ∀ (fuel k : Nat) (D : Decls) (T : Types) (HT : ValHeapTypes) (H₁ H₂ : ValHeap) (env : Env)
    (a nm : Abs) (v name r₁ : Val) (s s' : Nat),
    DomainWF T env [a, nm] [v, name] →
    DeclsSound T D → ValHeapTyped HT H₁ → ValHeapEvolves D HT H₁ H₂ → RefsTyped HT v →
    ObjWellTyped T D H₁ v → EnvMatchesHeap env H₁ →
    (getfieldConsistent fuel k D T a nm).run s = .ok (true, s') →
    env.WF → concretizesIn T env a v → concretizesIn T env nm name →
    FieldReturns D H₁ v name r₁ →
    ∃ r₂, getfieldRun D H₂ v name = .ok r₂ ∧ EgalTrue T r₁ r₂

/-- The `:consistent = ALWAYS_TRUE` claim of `isdefined_effects` (`Compiler/src/tfuncs.jl:2879-2903`)
holds: across every legal evolution of the heap, `isdefined` gives the same answer. -/
def isdefinedConsistentSound : Prop :=
  ∀ (fuel k : Nat) (D : Decls) (T : Types) (HT : ValHeapTypes) (Hc H₁ H₂ : ValHeap) (F : FieldOps)
    (env : Env) (a sym : Abs) (v name r₁ : Val) (s s' : Nat),
    DomainWF T env [a, sym] [v, name] →
    FieldOps.Sound T F → env.Typed T F → FieldContext T D HT Hc H₁ env v → ValHeapEvolves D HT H₁ H₂ →
    (isdefinedConsistent fuel k D T Hc F a sym).run s = .ok (true, s') →
    env.WF → concretizesIn T env a v → concretizesIn T env sym name →
    DefinedReturns D H₁ v name r₁ → isdefinedRun D H₂ v name = .ok r₁

/-! ## `apply_type` -/

/-- Lattice arguments describe runtime arguments position by position. -/
def ArgsIn (T : Types) (env : Env) (as : List Abs) (vs : List Val) : Prop :=
  as.length = vs.length ∧ ∀ (i : Nat) (a : Abs) (v : Val), as[i]? = some a → vs[i]? = some v → concretizesIn T env a v

/-- `apply_type_tfunc` (`Compiler/src/tfuncs.jl:1982-2298`) is sound against `jl_f_apply_type`:
for every argument list whose values lie in the argument elements' concretizations, a
returning `apply_type(head, ps...)` yields a value in the concretization of the output. -/
def applyTypeTfuncSound : Prop :=
  ∀ (fuel k j maxSplit : Nat) (T : Types) (F : FieldOps) (L : Lattice) (env : Env)
    (argtypes : List Abs)
    (head : Val) (ps : List Val) (r : Val) (s : Nat) (out : Abs),
    DomainWF T env argtypes (head :: ps) →
    FieldOps.Sound T F → env.Typed T F → env.WF → FreshFor s T argtypes (head :: ps) →
    ArgsIn T env argtypes (head :: ps) →
    applyTypeRun j T head ps = .ok r → RunsTo (applyTypeTfunc fuel k T F L maxSplit argtypes) s out →
    concretizesIn T env out r

/-- The `:consistent` claim for `apply_type` (`_CONSISTENT_BUILTINS`, `Compiler/src/tfuncs.jl:2723`):
position-wise egal arguments give egal results. -/
def applyTypeConsistent : Prop :=
  ∀ (j j' : Nat) (T : Types) (head head' : Val) (ps ps' : List Val) (r r' : Val),
    EgalTrue T head head' → ps.length = ps'.length →
    (∀ (i : Nat) (a b : Val), ps[i]? = some a → ps'[i]? = some b → EgalTrue T a b) →
    applyTypeRun j T head ps = .ok r → applyTypeRun j' T head' ps' = .ok r' → EgalTrue T r r'


/-! ## Runtime-contract regressions -/

/-- Two separately named variable allocations in alpha-equivalent tuple types.
The variable's name and bounds are identical; its id is the allocation identity. -/
private def alphaTupleType (id : Nat) : Val :=
  .unionall id "T" .bottom anyType
    (.datatype tupleName [.typevar id "T" .bottom anyType])

/-- Coherent ids repair the bounds artifact, but do not turn `Val.beq` into full runtime
egal: the existing runtime's structural UnionAll fallback accepts these alpha-equivalent
types while `Val.beq` rejects their distinct variable ids. This is a representation
limitation, not a refutation of a Julia promise or a claimed runtime bug. -/
theorem coherent_alpha_equality_gap :
    DomainWF ⟨[], []⟩ Env.default [.const (alphaTupleType 0), .const (alphaTupleType 1)] [] ∧
    (alphaTupleType 0 == alphaTupleType 1) = false ∧
    (egal 5 ⟨[], []⟩ (alphaTupleType 0) (alphaTupleType 1)).run 0 = .ok (true, 0) := by
  refine ⟨?_, by decide, ?_⟩
  · refine ⟨⟨fun id => if id = 0 ∨ id = 1 then some ("T", .bottom, anyType) else none,
        fun _ => none⟩, ?_, ?_, ?_, trivial, Env.default_idWF _⟩
    all_goals
      simp [Types.IdWF, Abs.IdWFList, Abs.IdWF, Val.IdWFList, Val.IdWF,
        alphaTupleType, anyType]
  · simp [egal, egalTypes, alphaTupleType, anyType, tupleName,
      JuliaLean.C.typeOf, List.allM] <;> rfl

/-- A negative `Vararg` count throws `ErrorException`; the compiler's partial-value helper
catches it as `nothing` (`src/jltypes.c:3340-3341`, `Compiler/src/tfuncs.jl:2079-2102`). -/
def negativeVarargCountCaught : Prop :=
  ∀ (T : Types) (s : Nat),
    (applyTypeM 1 T (.vararg none none) [anyType, .long (-1)]).run s =
      .ok (.error .errorException, s) ∧
    (partialTypeofvarargValue 1 T
      (.partialStruct varargType [some false, some false]
        [.const anyType, .const (.long (-1))])).run s = .ok (none, s)

/-- Every declared isbits field is defined, including fields outside the initialized prefix
(`src/datatype.c:2382-2393`). -/
def isbitsFieldsDefined : Prop :=
  ∀ (T : Types) (D : Decls) (H : ValHeap) (v : Val) (slots : List (Option Val))
    (fts : List Val) (i : Nat) (ft : Val) (k s s' : Nat),
    ObjWellTyped T D H v → fieldSlots H v = some slots →
    ObjWellTyped.fieldTypesOfRuntime D (JuliaLean.C.typeOf v) = some fts → fts[i]? = some ft →
    (isBits k T ft).run s = .ok (true, s') → slotDefined slots[i]? = true

theorem negativeVarargCountCaught_proven : negativeVarargCountCaught := by
  intro T s
  constructor <;> rfl

theorem varargValidationTypeErrors (T : Types) (s : Nat) :
    (applyTypeM 1 T (.vararg none none) [anyType, .symbol "N"]).run s =
      .ok (.error .typeError, s) ∧
    (applyTypeM 1 T (.vararg none none) [.vararg none none]).run s =
      .ok (.error .typeError, s) := by
  constructor <;> rfl

/-- A fully known invalid count reaches the compiler's `catch` and yields `Bottom`. -/
theorem negativeVarargCountTfuncCaught :
    let T : Types :=
      { names := [
          { name := "Core.Int64"
            abstract := false
            mutable := false
            wrapper := longType
            super := some anyType }]
        layouts := [
          { dt := longType
            isbits := true
            singleton := false
            concreteSubtype := true }] }
    (applyTypeTfuncInner 2 T (.vararg none none)
      [.const (.vararg none none), .const anyType, .const (.long (-1))]).run 0 =
      .ok (absBottom, 0) := rfl

theorem negativeVarargCountBudgetError (T : Types) (s : Nat) :
    (applyTypeM 0 T (.vararg none none) [anyType, .long (-1)]).run s =
      .error "recursion budget exhausted" := rfl

theorem varargMissingMetadataError (s : Nat) :
    (applyTypeM 2 { names := [], layouts := [] } (.vararg none none) [.long 0]).run s =
      .error "unknown type name Core.Int64" := rfl

theorem isbitsFieldsDefined_proven : isbitsFieldsDefined := by
  intro T D H v slots fts i ft k s s' h hslots hfts hi hbits
  exact ((h.2 slots hslots).1 fts hfts).2.2 i ft k s s' hi hbits

/-- An undefined slot cannot represent an isbits field of a well-typed runtime object. -/
theorem noUndefinedIsbitsField {T : Types} {D : Decls} {H : ValHeap} {v : Val}
    {slots : List (Option Val)} {fts : List Val} {i : Nat} {ft : Val} {k s s' : Nat}
    (h : ObjWellTyped T D H v) (hslots : fieldSlots H v = some slots)
    (hfts : ObjWellTyped.fieldTypesOfRuntime D (JuliaLean.C.typeOf v) = some fts)
    (hi : fts[i]? = some ft) (hbits : (isBits k T ft).run s = .ok (true, s'))
    (hundef : slots[i]? = some none) : False := by
  have hd := isbitsFieldsDefined_proven T D H v slots fts i ft k s s'
    h hslots hfts hi hbits
  simp [hundef, slotDefined] at hd

/-! ## Proofs -/

mutual
theorem Val.beq_refl : ∀ v : Val, Val.beq v v = true
  | .datatype _ ps => by simp [Val.beq, Val.beqList_refl ps]
  | .union a b => by simp [Val.beq, Val.beq_refl a, Val.beq_refl b]
  | .intersect a b => by simp [Val.beq, Val.beq_refl a, Val.beq_refl b]
  | .typeapp a b => by simp [Val.beq, Val.beq_refl a, Val.beq_refl b]
  | .typeeq a => by simp [Val.beq, Val.beq_refl a]
  | .typeegal a => by simp [Val.beq, Val.beq_refl a]
  | .unionall _ _ _ _ b => by simp [Val.beq, Val.beq_refl b]
  | .typevar .. => by simp [Val.beq]
  | .vararg t n => by simp [Val.beq, Val.beqOpt_refl t, Val.beqOpt_refl n]
  | .bottom => by simp [Val.beq]
  | .long _ => by simp [Val.beq]
  | .symbol _ => by simp [Val.beq]
  | .bits t _ => by simp [Val.beq, Val.beq_refl t]
  | .imm t fs => by simp [Val.beq, Val.beq_refl t, Val.beqList_refl fs]
  | .mutableRef _ _ => by simp [Val.beq]
  | .module _ => by simp [Val.beq]
theorem Val.beqList_refl : ∀ vs : List Val, Val.beqList vs vs = true
  | [] => by simp [Val.beqList]
  | v :: vs => by simp [Val.beqList, Val.beq_refl v, Val.beqList_refl vs]
theorem Val.beqOpt_refl : ∀ o : Option Val, Val.beqOpt o o = true
  | none => by simp [Val.beqOpt]
  | some v => by simp [Val.beqOpt, Val.beq_refl v]
end

theorem cm_run_pure {α : Type} (a : α) (s : Nat) : (pure a : CM α).run s = .ok (a, s) := rfl

theorem except_pure {α : Type} (x : α) : (pure x : Except String α) = .ok x := rfl

theorem cm_run_oob {α : Type} (s : Nat) :
    (outOfBudget : CM α).run s = .error "recursion budget exhausted" := rfl

private theorem objectVals_spec {H : JuliaLean.Heap} {os : List JuliaLean.Obj} {vs : List Val}
    (h : objectVals H os = some vs) :
    vs.length = os.length ∧
      ∀ (i : Nat) o, os[i]? = some o → ∃ v, vs[i]? = some v ∧ objectVal H o = some v := by
  induction os generalizing vs with
  | nil => simp [objectVals] at h; subst vs; simp
  | cons o os ih =>
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vs', hv', h⟩ := Option.bind_eq_some_iff.mp h
    have heq : v :: vs' = vs := Option.some.inj h
    subst vs
    obtain ⟨hlen, hlookup⟩ := ih hv'
    refine ⟨by simp [hlen], ?_⟩
    intro i x hx
    cases i with
    | zero =>
      simp at hx
      subst x
      exact ⟨v, rfl, hv⟩
    | succ i => simpa using hlookup i x (by simpa using hx)

private theorem fieldNamesOf_datatype {D : Decls} {t : Val} {names : List String}
    (h : fieldNamesOf D t = some names) : ∃ nm ps, t = .datatype nm ps := by
  cases t <;> simp [fieldNamesOf] at h
  exact ⟨_, _, rfl⟩

private theorem beq_module_false {t : Val} (h : t ≠ moduleType) :
    (t == moduleType) = false := by
  change Val.beq t moduleType = false
  cases t <;> try rfl
  rename_i name params
  cases params <;> simp_all [Val.beq, Val.beqList, moduleType]

private theorem eq_longType_of_beq {t : Val} (h : Val.beq t longType = true) :
    t = longType := by
  cases t <;> simp [Val.beq, longType] at h
  rename_i name params
  cases params <;> simp_all [Val.beqList, longType]

private theorem runtime_throw_run {α : Type} (err : JuliaLean.Err)
    (s : JuliaLean.ExecState) :
    (throw err : JuliaLean.R α).run s = (.error err, s) := rfl

private theorem runtime_get_run (s : JuliaLean.ExecState) :
    (get : JuliaLean.R JuliaLean.ExecState).run s = (.ok s, s) := rfl

private theorem runtime_bind_run {α β : Type} (m : JuliaLean.R α)
    (f : α → JuliaLean.R β) (s : JuliaLean.ExecState) :
    (m >>= f).run s =
      match m.run s with
      | (.ok v, s') => (f v).run s'
      | (.error err, s') => (.error err, s') := by
  change ExceptT.bindCont f (m s).1 (m s).2 =
    match m s with
    | (.ok v, s') => f v s'
    | (.error err, s') => (.error err, s')
  cases m s with
  | mk result state => cases result <;> rfl

private theorem dispatchReturns_imm_long_iff {st : JuliaLean.ExecState} {ty : Val}
    {os : List JuliaLean.Obj} {vs : List Val} (hvals : objectVals st.heap os = some vs)
    (i : Int) :
    (∃ r, DispatchReturns st (.imm ty os) (.long i) r) ↔
      (1 ≤ i ∧ i ≤ (os.length : Int)) := by
  constructor
  · rintro ⟨r, result, after, hrun, _⟩
    change (JuliaLean.getfieldIdx (.imm ty os) i).run st = (.ok result, after) at hrun
    simp only [JuliaLean.getfieldIdx, JuliaLean.throwBoundsError] at hrun
    split at hrun
    · cases hrun
    · rename_i hgood
      have hgood' : ¬(i < 1 ∨ i > (os.length : Int)) := by simpa using hgood
      exact ⟨by omega, by omega⟩
  · intro hbounds
    have hidx : (i - 1).toNat < os.length := by omega
    obtain ⟨r, _, hr⟩ := (objectVals_spec hvals).2 _ _ (List.getElem?_eq_getElem hidx)
    refine ⟨r, os[(i - 1).toNat], st, ?_, hr⟩
    change (JuliaLean.getfieldIdx (.imm ty os) i).run st = (.ok os[(i - 1).toNat], st)
    have hlo : decide (i < 1) = false := decide_eq_false (by omega)
    have hhi : decide (i > Int.ofNat os.length) = false := by
      change decide (i > (os.length : Int)) = false
      exact decide_eq_false (by omega)
    simp only [JuliaLean.getfieldIdx, hlo, hhi, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    change (Except.ok os[(i - 1).toNat]!, st) = (Except.ok os[(i - 1).toNat], st)
    rw [getElem!_pos os _ hidx]

private theorem dispatchReturns_ref_long_iff {st : JuliaLean.ExecState} {addr : Nat}
    {ty : Val} {os : Array JuliaLean.Obj} {vs : List Val}
    (hcell : st.heap.cells[addr]? = some (.mut ty os))
    (hvals : objectVals st.heap os.toList = some vs) (i : Int) :
    (∃ r, DispatchReturns st (.ref addr) (.long i) r) ↔
      (1 ≤ i ∧ i ≤ (os.size : Int)) := by
  constructor
  · rintro ⟨r, result, after, hrun, _⟩
    change (JuliaLean.getfieldIdx (.ref addr) i).run st = (.ok result, after) at hrun
    simp only [JuliaLean.getfieldIdx, JuliaLean.throwBoundsError, runtime_bind_run,
      runtime_get_run, hcell] at hrun
    split at hrun
    · cases hrun
    · rename_i hgood
      have hgood' : ¬(i < 1 ∨ i > (os.size : Int)) := by simpa using hgood
      exact ⟨by omega, by omega⟩
  · intro hbounds
    have hidx : (i - 1).toNat < os.size := by omega
    have hidxList : (i - 1).toNat < os.toList.length := by simpa using hidx
    obtain ⟨r, _, hr⟩ := (objectVals_spec hvals).2 _ _ (List.getElem?_eq_getElem hidxList)
    refine ⟨r, os.toList[(i - 1).toNat], st, ?_, hr⟩
    change (JuliaLean.getfieldIdx (.ref addr) i).run st = (.ok os.toList[(i - 1).toNat], st)
    have hlo : decide (i < 1) = false := decide_eq_false (by omega)
    have hhi : decide (i > Int.ofNat os.size) = false := by
      change decide (i > (os.size : Int)) = false
      exact decide_eq_false (by omega)
    simp only [JuliaLean.getfieldIdx, runtime_bind_run, runtime_get_run,
      hcell, hlo, hhi, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    change (Except.ok os[(i - 1).toNat]!, st) = (Except.ok os.toList[(i - 1).toNat], st)
    rw [getElem!_pos os _ hidx, Array.getElem_toList]

private theorem dispatchIdx_bits {st : JuliaLean.ExecState} {ty : Val} {n : Int} (i : Int) :
    (∃ r, DispatchReturns st (.bits ty n) (.long i) r) ↔ (1 ≤ i ∧ i ≤ 0) := by
  constructor
  · rintro ⟨r, result, after, hrun, _⟩
    change (JuliaLean.getfieldIdx (.bits ty n) i).run st = (.ok result, after) at hrun
    cases hrun
  · omega

private theorem isdefined_full_slots_long_iff {D : Decls} {H : ValHeap} {v : Val}
    {vs : List Val} {i : Int} {b : Bool}
    (hm : (JuliaLean.C.typeOf v == moduleType) = false)
    (hslots : fieldSlots H v = some (vs.map some))
    (hdefined : isdefinedRun D H v (.long i) = .ok (boolVal b)) :
    (b = true ↔ 1 ≤ i ∧ i ≤ (vs.length : Int)) := by
  by_cases hb : 1 ≤ i ∧ i ≤ (vs.length : Int)
  · have hi : i.toNat - 1 < vs.length := by omega
    have hg := List.getElem?_eq_getElem (l := vs) hi
    cases b <;> simp_all [isdefinedRun, slotDefined, boolVal, boolType]
  · cases b <;> simp [isdefinedRun, hm, hslots, hb, boolVal, boolType] at hdefined ⊢

private theorem isdefined_dispatch_agreement_of_slots {D : Decls}
    {st : JuliaLean.ExecState} {o : JuliaLean.Obj} {v name : Val} {b : Bool}
    {vs : List Val}
    (hslots : fieldSlots (objectHeap st.heap) v = some (vs.map some))
    (htype : JuliaLean.typeOf st.heap o = JuliaLean.C.typeOf v)
    (hmodule : JuliaLean.C.typeOf v ≠ moduleType)
    (hnames : FieldNamesAgree D st v name)
    (hdispatch : ∀ i : Int,
      (∃ r, DispatchReturns st o (.long i) r) ↔ (1 ≤ i ∧ i ≤ (vs.length : Int)))
    (hdefined : isdefinedRun D (objectHeap st.heap) v name = .ok (boolVal b)) :
    (b = true ↔ ∃ r, DispatchReturns st o name r) := by
  have hm := beq_module_false hmodule
  cases name with
  | long i => exact (isdefined_full_slots_long_iff hm hslots hdefined).trans (hdispatch i).symm
  | symbol name =>
    cases hn : fieldNamesOf D (JuliaLean.C.typeOf v) with
    | none => simp [isdefinedRun, hm, hslots, fieldIndexOf, hn] at hdefined
    | some names =>
      obtain ⟨nm, ps, hdt⟩ := fieldNamesOf_datatype hn
      have hs : st.fieldNames.get? nm = some names := (hnames rfl nm ps hdt).symm.trans hn
      have ht := htype.trans hdt
      cases hf : names.findIdx? (fun x => x == name) with
      | none =>
        have hb : b = false := by
          cases b <;> simp [isdefinedRun, hm, hslots, fieldIndexOf, hn, hf, boolVal, boolType] at hdefined ⊢
        subst b
        constructor
        · intro h; cases h
        · rintro ⟨r, result, after, hrun, _⟩
          change (JuliaLean.getfieldSym o name).run st = (.ok result, after) at hrun
          have hx : names.idxOf? name = none := hf
          simp only [JuliaLean.getfieldSym, runtime_bind_run, runtime_get_run, ht, hs, hx] at hrun
          cases hrun
      | some idx =>
        have hi := (List.findIdx?_eq_some_iff_getElem.mp hf).1
        have hx : names.idxOf? name = some idx := hf
        have hrun : (JuliaLean.getfieldSym o name).run st =
            (JuliaLean.getfieldIdx o (Int.ofNat (idx + 1))).run st := by
          simp only [JuliaLean.getfieldSym, runtime_bind_run, runtime_get_run, ht, hs, hx,
            ite_eq_left hi]
        have ha : (∃ r, DispatchReturns st o (.symbol name) r) ↔
            ∃ r, DispatchReturns st o (.long (Int.ofNat (idx + 1))) r := by
          unfold DispatchReturns dispatchGetfield
          rw [hrun]
        rw [ha, hdispatch]
        have hb : (1 ≤ Int.ofNat (idx + 1) ∧ Int.ofNat (idx + 1) ≤ (vs.length : Int)) ↔
            idx < vs.length := by
          constructor
          · intro h
            exact Nat.lt_of_succ_le (Int.ofNat_le.mp h.2)
          · intro h
            exact ⟨Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le idx)),
              Int.ofNat_le.mpr (Nat.succ_le_iff.mpr h)⟩
        rw [hb]
        by_cases hbound : idx < vs.length
        · cases b <;> simp [isdefinedRun, hm, hslots, fieldIndexOf, hn, hf,
            hbound, slotDefined, boolVal, boolType] at hdefined ⊢
        · cases b <;> simp [isdefinedRun, hm, hslots, fieldIndexOf, hn, hf,
            hbound, slotDefined, boolVal, boolType] at hdefined ⊢
  | _ => simp [isdefinedRun, hm, hslots] at hdefined

theorem isdefinedRuntimeAgreement_proven : isdefinedRuntimeAgreement := by
  intro D st o v name b hshared hobj hmodule hnames hdefined
  cases o with
  | type t => simp [SharedFieldObject] at hshared
  | fn f => simp [SharedFieldObject] at hshared
  | bits ty n =>
    rw [objectVal] at hobj
    split at hobj
    · rename_i ht
      have he := eq_longType_of_beq ht
      subst ty
      have hv : Val.long n = v := Option.some.inj hobj
      subst v
      exact isdefined_dispatch_agreement_of_slots (vs := []) rfl rfl hmodule hnames
        (dispatchIdx_bits (st := st) (ty := longType) (n := n)) hdefined
    · have hv : Val.bits ty n = v := Option.some.inj hobj
      subst v
      exact isdefined_dispatch_agreement_of_slots (vs := []) rfl rfl hmodule hnames
        (dispatchIdx_bits (st := st) (ty := ty) (n := n)) hdefined
  | imm ty os =>
    change (objectVals st.heap os).map (.imm ty) = some v at hobj
    obtain ⟨vs, hvals, rfl⟩ := Option.map_eq_some_iff.mp hobj
    apply isdefined_dispatch_agreement_of_slots (vs := vs) rfl rfl hmodule hnames _ hdefined
    intro i
    simpa [(objectVals_spec hvals).1] using dispatchReturns_imm_long_iff (ty := ty) hvals i
  | ref addr =>
    rcases hshared with ⟨haddr, ty, os, hcell, hvalsSome⟩
    obtain ⟨vs, hvals⟩ := Option.isSome_iff_exists.mp hvalsSome
    rw [objectVal, ite_eq_left haddr, hcell] at hobj
    simp at hobj
    subst v
    have haddr' : (UInt64.ofNat addr).toNat = addr := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt haddr]
    apply isdefined_dispatch_agreement_of_slots (vs := vs) _ _ hmodule hnames _ hdefined
    · simp [fieldSlots, objectHeap, haddr', hcell, hvals]
    · simp [JuliaLean.typeOf, hcell, JuliaLean.C.typeOf]
    · intro i
      simpa [(objectVals_spec hvals).1] using dispatchReturns_ref_long_iff hcell hvals i

/-- Agreement on shared layouts with at most `2^31` represented fields. -/
def isdefinedRuntimeAgreementReasonable : Prop :=
  ∀ (D : Decls) (st : JuliaLean.ExecState) (o : JuliaLean.Obj) (v name : Val) (b : Bool),
    SharedFieldObject st.heap o → objectVal st.heap o = some v →
    JuliaLean.C.typeOf v ≠ moduleType → FieldNamesAgree D st v name →
    (∀ ty fs, o = .imm ty fs → fs.length ≤ 2 ^ 31) →
    (∀ addr ty fs, o = .ref addr → st.heap.cells[addr]? = some (.mut ty fs) →
      fs.size ≤ 2 ^ 31) →
    isdefinedRun D (objectHeap st.heap) v name = .ok (boolVal b) →
    (b = true ↔ ∃ r, DispatchReturns st o name r)

theorem isdefinedRuntimeAgreementReasonable_weaken :
    isdefinedRuntimeAgreement → isdefinedRuntimeAgreementReasonable := by
  intro h D st o v name b hshared hobj hmodule hnames _ _ hdefined
  exact h D st o v name b hshared hobj hmodule hnames hdefined

theorem isdefinedRuntimeAgreementReasonable_proven : isdefinedRuntimeAgreementReasonable :=
  isdefinedRuntimeAgreementReasonable_weaken isdefinedRuntimeAgreement_proven

/-- One step of `jl_egal` answers `true` on `==`-equal (`Val.beq`) objects. -/
theorem egal_one_of_beq (T : Types) {a b : Val} (h : (a == b) = true) :
    (egal 1 T a b).run 0 = .ok (true, 0) := by
  unfold egal
  simp [h, except_pure]

/-- `jl_egal` of a bits value only answers `true` through the `a == b` fast path. -/
theorem beq_of_egal_bits {T : Types} {j s : Nat} {t : Val} {x : Int} {b : Val}
    (h : (egal j T (.bits t x) b).run 0 = .ok (true, s)) : (Val.bits t x == b) = true := by
  cases j with
  | zero => simp [egal, cm_run_oob] at h
  | succ j =>
    by_cases hb : (Val.bits t x == b) = true
    · exact hb
    · exfalso
      cases b <;> simp_all [egal, except_pure] <;> cases h

theorem bits_beq {t : Val} {x : Int} {b : Val} (h : (Val.bits t x == b) = true) :
    ∃ t', b = .bits t' x ∧ Val.beq t t' = true := by
  change Val.beq (.bits t x) b = true at h
  cases b <;> simp [Val.beq] at h
  rename_i u y
  exact ⟨u, by rw [h.2], h.1⟩

theorem eq_uintType_of_beq {t : Val} (h : Val.beq uintType t = true) : t = uintType := by
  cases t <;> simp [Val.beq, uintType] at h
  rename_i n ps
  cases ps <;> simp_all [Val.beqList, uintType]

theorem eq_uintType_of_beq' {t : Val} (h : Val.beq t uintType = true) : t = uintType := by
  cases t <;> simp [Val.beq, uintType] at h
  rename_i n ps
  cases ps <;> simp_all [Val.beqList, uintType]

theorem cpointer_of_beq {a b : Val} (ha : isCpointerType a = true) (h : Val.beq a b = true) :
    isCpointerType b = true := by
  cases a <;> simp [isCpointerType] at ha
  cases b <;> simp_all [Val.beq, isCpointerType]

theorem uint_beq_self : (uintType == uintType) = true := by decide

theorem ptrArithRun_ok {op : Word → Word → Word} {p o r : Val}
    (h : ptrArithRun op p o = .ok r) :
    ∃ pty pv k, p = .bits pty pv ∧ o = .bits uintType k ∧ isCpointerType pty = true ∧
      r = .bits pty ((op (BitVec.ofInt 64 pv) (BitVec.ofInt 64 k)).toNat : Int) := by
  unfold ptrArithRun at h
  by_cases hp : isCpointerType (JuliaLean.C.typeOf p) = true
  · by_cases ho : (JuliaLean.C.typeOf o == uintType) = true
    · cases p with
      | bits pty pv =>
        cases o with
        | bits oty k =>
          have hoty : oty = uintType := eq_uintType_of_beq' ho
          subst hoty
          simp [hp, ho, bne] at h
          first
            | exact ⟨pty, pv, k, rfl, rfl, hp, h.symm⟩
            | exact ⟨pty, pv, k, rfl, rfl, hp, h⟩
        | _ => simp [hp, ho, bne] at h
      | _ => cases o <;> simp [hp, ho, bne] at h
    · simp [hp, ho, bne] at h
  · simp [hp] at h

theorem pointerarithConsistent_proven : pointerarithConsistent := by
  intro T p p' o o' r hp ho
  have key : ∀ op : Word → Word → Word, ptrArithRun op p o = .ok r →
      ∃ r', ptrArithRun op p' o' = .ok r' ∧ EgalTrue T r r' := by
    intro op h
    obtain ⟨pty, pv, k, rfl, rfl, hc, rfl⟩ := ptrArithRun_ok h
    obtain ⟨j, s, hpe⟩ := hp
    obtain ⟨j2, s2, hoe⟩ := ho
    obtain ⟨pty', rfl, hpt⟩ := bits_beq (beq_of_egal_bits hpe)
    obtain ⟨oty', rfl, hot⟩ := bits_beq (beq_of_egal_bits hoe)
    have hot' : oty' = uintType := eq_uintType_of_beq hot
    subst hot'
    have hc' : isCpointerType pty' = true := cpointer_of_beq hc hpt
    refine ⟨.bits pty' ((op (BitVec.ofInt 64 pv) (BitVec.ofInt 64 k)).toNat : Int), ?_,
      1, 0, egal_one_of_beq T ?_⟩
    · simp [ptrArithRun, JuliaLean.C.typeOf, hc', bne, uint_beq_self]
    · show Val.beq (.bits pty _) (.bits pty' _) = true
      simp [Val.beq, hpt]
  exact ⟨key jlAddPtr, key jlSubPtr⟩

/-- Changing a pointer's address bits preserves all runtime type-membership answers. -/
private theorem isa_pointer_payload (n : Nat) (T : Types) (ps : List Val) (x y : Int) (t : Val) :
    jlIsa n T (.bits (.datatype ptrTypeName ps) x) t =
      jlIsa n T (.bits (.datatype ptrTypeName ps) y) t := by
  cases n <;> rfl

private theorem isaRun_pointer_payload (n : Nat) (T : Types) (ps : List Val) (x y : Int) (t : Val) :
    isaRun n T (.bits (.datatype ptrTypeName ps) x) t =
      isaRun n T (.bits (.datatype ptrTypeName ps) y) t := by
  unfold isaRun runFresh
  rw [isa_pointer_payload n T ps x y t]
  rfl

/-- Widening contains each concrete pointer, including pointers carried through aliases. -/
private theorem pointer_mem_widen (T : Types) (env : Env) (ps : List Val) (x : Int) :
    ∀ a : Abs, concretizesIn T env a (.bits (.datatype ptrTypeName ps) x) →
      Mem T (.bits (.datatype ptrTypeName ps) x) (widenconst a)
  | .ty _, h => h
  | .const c, h => by
    change Val.beq (.bits (.datatype ptrTypeName ps) x) c = true at h
    cases c <;> simp [Val.beq] at h
    rename_i ty y
    cases ty <;> simp [Val.beq] at h
    rename_i nm qs
    have hn : nm = ptrTypeName := h.1.1.symm
    subst nm
    have ht : (Val.datatype ptrTypeName ps == Val.datatype ptrTypeName qs) = true := by
      change (ptrTypeName == ptrTypeName && Val.beqList ps qs) = true
      simp [h.1.2]
    have hw : widenconst (.const (.bits (.datatype ptrTypeName qs) y)) =
        .datatype ptrTypeName qs := rfl
    rw [hw]
    refine ⟨1, ?_⟩
    simp [isaRun, runFresh, jlIsa, JuliaLean.C.typeOf, ht, except_pure]
    rfl
  | .partialStruct _ _ _, h => h.1
  | .conditional _ _ _ _ _, h => by
    simp [concretizesIn, valAsBool, ptrTypeName] at h
  | .interConditional _ _ _, h => by
    simp [concretizesIn, valAsBool, ptrTypeName] at h
  | .mustAlias _ _ _ _ ft, h => pointer_mem_widen T env ps x ft h.1
  | .interMustAlias _ _ _ ft, h => pointer_mem_widen T env ps x ft h.1
  | .partialTypeVar _ _ _, h => h
  | .partialTask _, h => h
  | .partialOpaque _ _ _ _, h => h
  | .limited a _, h => pointer_mem_widen T env ps x a h

theorem pointerarithTfuncSound_proven : pointerarithTfuncSound := by
  intro T L env ap ao p o r _ _ _ _ hp _ hr
  rcases hr with hr | hr
  all_goals
    obtain ⟨pty, pv, k, rfl, rfl, hc, rfl⟩ := ptrArithRun_ok hr
    cases pty with
    | datatype nm ps =>
      have hn : nm = ptrTypeName := by simpa [isCpointerType] using hc
      subst nm
      obtain ⟨m, hm⟩ := pointer_mem_widen T env ps pv ap hp
      refine ⟨m, ?_⟩
      exact (isaRun_pointer_payload m T ps _ pv (widenconst ap)).trans hm
    | _ => simp [isCpointerType] at hc

/-- `pointerarithTfuncSound` with pointer and offset payloads of absolute value at most `2^31`. -/
def pointerarithTfuncSoundReasonable : Prop :=
  ∀ (T : Types) (L : Lattice) (env : Env) (ap ao : Abs) (p o r : Val),
    DomainWF T env [ap, ao] [p, o] →
    (∀ t x, p = .bits t x → x.natAbs ≤ 2 ^ 31) →
    (∀ t x, o = .bits t x → x.natAbs ≤ 2 ^ 31) →
    ValWF p → ValWF o → env.WF → concretizesIn T env ap p → concretizesIn T env ao o →
    (addPtrRun p o = .ok r ∨ subPtrRun p o = .ok r) →
    concretizesIn T env (pointerarithTfunc L ap ao) r

theorem pointerarithTfuncSoundReasonable_weaken :
    pointerarithTfuncSound → pointerarithTfuncSoundReasonable := by
  intro h T L env ap ao p o r hd _ _ hpw how henv hp ho hr
  exact h T L env ap ao p o r hd hpw how henv hp ho hr

theorem pointerarithTfuncSoundReasonable_proven : pointerarithTfuncSoundReasonable :=
  pointerarithTfuncSoundReasonable_weaken pointerarithTfuncSound_proven

/-- `UnionAll` binding variable `1` around `Tuple{T₀}`, where `T₀` is the free variable `0`
of the same name and bounds. -/
private def freeVarUnionAll : Val :=
  .unionall 1 "T" .bottom anyType (.datatype tupleName [.typevar 0 "T" .bottom anyType])

private theorem egal_alpha0_freeVar :
    (egal 5 ⟨[], []⟩ (alphaTupleType 0) freeVarUnionAll).run 0 = .ok (true, 0) := by
  first
    | rfl
    | (simp [egal, egalTypes, alphaTupleType, freeVarUnionAll, anyType, tupleName,
        JuliaLean.C.typeOf, List.allM, List.lookup] <;> rfl)

private theorem egal_alpha1_freeVar :
    (egal 5 ⟨[], []⟩ (alphaTupleType 1) freeVarUnionAll).run 0 = .ok (false, 0) := by
  first
    | rfl
    | (simp [egal, egalTypes, alphaTupleType, freeVarUnionAll, anyType, tupleName,
        JuliaLean.C.typeOf, List.allM, List.lookup] <;> rfl)

/-- Model diagnostic for `egalConsistent`, not a registered refutation. The model's
`egal_types` (like `src/builtins.c` `egal_types`, which starts with a pointer test) is not
transitive on a `UnionAll` whose body mentions a free variable: `alphaTupleType 0` and
`alphaTupleType 1` are egal, and `freeVarUnionAll` is egal to the first but not the second.
Whether Julia's `===` behaves the same on these objects needs a runtime check. -/
theorem egalConsistent_freeVar_diagnostic : ¬ egalConsistent := by
  intro h
  have hr : RefsTyped (fun _ => none) (alphaTupleType 0) := by
    intro _ _ hv; first | cases hv | simp [alphaTupleType] at hv
  have hr' : RefsTyped (fun _ => none) (alphaTupleType 1) := by
    intro _ _ hv; first | cases hv | simp [alphaTupleType] at hv
  have hb : RefsTyped (fun _ => none) freeVarUnionAll := by
    intro _ _ hv; first | cases hv | simp [freeVarUnionAll] at hv
  have hrun : egalRun 5 ⟨[], []⟩ (alphaTupleType 0) freeVarUnionAll = .ok (boolVal true) := by
    first
      | (unfold egalRun; rw [egal_alpha0_freeVar]; done)
      | simp [egalRun, egal_alpha0_freeVar]
  have hrun' : egalRun 5 ⟨[], []⟩ (alphaTupleType 1) freeVarUnionAll = .ok (boolVal false) := by
    first
      | (unfold egalRun; rw [egal_alpha1_freeVar]; done)
      | simp [egalRun, egal_alpha1_freeVar]
  have bad := h ⟨[], []⟩ (fun _ => none) (alphaTupleType 0) (alphaTupleType 1)
    freeVarUnionAll freeVarUnionAll (boolVal true) (boolVal false) 5 5 hr hr' hb hb
    ⟨5, 0, coherent_alpha_equality_gap.2.2⟩
    ⟨1, 0, egal_one_of_beq _ (Val.beq_refl freeVarUnionAll)⟩ hrun hrun'
  simp [boolVal] at bad

private def applyFreeVar : Val := .typevar 0 "T" .bottom anyType
private def applyParamVar : Val := .typevar 7 "P" .bottom anyType

private def applyVarHead (id : Nat) : Val :=
  .unionall id "T" .bottom anyType applyFreeVar

/-- The model admits unnormalized UnionAll heads with a variable body. Its equality
fast path accepts these two heads even though only one binds the body variable. -/
theorem applyTypeConsistent_freeVar_diagnostic : ¬ applyTypeConsistent := by
  intro h
  let T : Types := ⟨[], []⟩
  have hheads : EgalTrue T (applyVarHead 0) (applyVarHead 1) := by
    refine ⟨5, 0, ?_⟩
    simp [T, egal, egalTypes, applyVarHead, applyFreeVar, anyType, JuliaLean.C.typeOf] <;> rfl
  have hps : ∀ (i : Nat) (a b : Val), [applyParamVar][i]? = some a →
      [applyParamVar][i]? = some b → EgalTrue T a b := by
    intro i a b ha hb
    cases i with
    | zero =>
      simp at ha hb
      subst a
      subst b
      exact ⟨1, 0, egal_one_of_beq _ (Val.beq_refl _)⟩
    | succ i => simp at ha
  have h₀ : applyTypeRun 8 T (applyVarHead 0) [applyParamVar] = .ok applyParamVar := by
    simp [applyTypeRun, runFresh, applyTypeM, applyTypeUnionall, applyVarHead, applyFreeVar,
      applyParamVar, validTypeParam, withinTypevar, instantiateUnionall, instTypeW,
      List.forIn_cons, List.lookup, JuliaLean.C.typeOf] <;> rfl
  have h₁ : applyTypeRun 8 T (applyVarHead 1) [applyParamVar] = .ok applyFreeVar := by
    simp [applyTypeRun, runFresh, applyTypeM, applyTypeUnionall, applyVarHead, applyFreeVar,
      applyParamVar, validTypeParam, withinTypevar, instantiateUnionall, instTypeW,
      List.forIn_cons, List.lookup, JuliaLean.C.typeOf] <;> rfl
  obtain ⟨j, s, hj⟩ := h 8 8 T (applyVarHead 0) (applyVarHead 1)
    [applyParamVar] [applyParamVar] applyParamVar applyFreeVar hheads rfl hps h₀ h₁
  cases j with
  | zero => simp [egal, cm_run_oob] at hj
  | succ j =>
    simp [egal, applyParamVar, applyFreeVar] at hj
    change Except.ok (false, 0) = Except.ok (true, s) at hj
    cases hj

/-- The shared identity table still permits a `Ptr` entry whose wrapper is `UInt64`. -/
theorem pointerarithNothrowSound_refuted : ¬ pointerarithNothrowSound := by
  intro h
  let T : Types := ⟨[⟨ptrTypeName, false, false, uintType, some anyType⟩], []⟩
  let v : Val := .bits uintType 0
  let ids : RuntimeIds := ⟨fun _ => none, fun _ => none⟩
  have hd : DomainWF T Env.default [.ty uintType, .ty uintType] [v, v] := by
    refine ⟨ids, ⟨?_, by simp [T]⟩, ?_, ?_, ⟨trivial, trivial, trivial⟩, Env.default_idWF _⟩
    · intro tn ht
      simp [T] at ht
      subst tn
      exact ⟨trivial, trivial⟩
    · repeat' constructor
    · repeat' constructor
  exact (h 16 2 T Env.default (.ty uintType) (.ty uintType) v v hd rfl Env.default_wf
    ⟨1, rfl⟩ ⟨1, rfl⟩).1 rfl

/-- A metadata table that treats `Any` as concrete makes `typeof_tfunc` return `Const(Any)`. -/
theorem typeofTfuncSound_refuted : ¬ typeofTfuncSound := by
  intro h
  let T : Types := ⟨[⟨"Core.Any", false, false, anyType, none⟩], []⟩
  let v := boolVal true
  let ids : RuntimeIds := ⟨fun _ => none, fun _ => none⟩
  have hd : DomainWF T Env.default [absAny] [v] := by
    refine ⟨ids, ⟨?_, by simp [T]⟩, ?_, ?_, ⟨trivial, trivial⟩, Env.default_idWF _⟩
    · intro tn ht
      simp [T] at ht
      subst tn
      exact ⟨trivial, trivial⟩
    · repeat' constructor
    · repeat' constructor
  have hf : FreshFor 1 T [absAny] [v] := by
    refine ⟨by decide, ?_, ?_⟩
    · intro a ha
      simp only [List.mem_singleton] at ha
      subst a
      decide
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst x
      exact ⟨by decide, trivial⟩
  have bad := h 1 T Env.default absAny v 1 (.const anyType)
    hd hf Env.default_wf ⟨1, rfl⟩ ⟨1, rfl⟩
  cases bad

/-- A partially represented cell can still have a readable represented field. -/
theorem getfieldRuntimeAgreement_refuted : ¬ getfieldRuntimeAgreement := by
  intro h
  let ty : Val := .datatype "Main.Cell" []
  let st : JuliaLean.ExecState :=
    { heap := { cells := #[.mut ty #[JuliaLean.mkInt 5, .fn "Main.f"]] }
      types := default, ops := JuliaLean.C.gfOps 0 default, fieldNames := {} }
  let v : Val := .mutableRef ty 0
  have hn : FieldNamesAgree (fun _ => none) st v (.long 1) := by
    intro hs
    cases hs
  have hr : DispatchReturns st (.ref 0) (.long 1) (.long 5) :=
    ⟨JuliaLean.mkInt 5, st, rfl, rfl⟩
  have bad := (h (fun _ => none) st (.ref 0) v (.long 1) (.long 5)
    rfl (by simp [v, ty, JuliaLean.C.typeOf, moduleType]) hn).2 hr
  cases bad

/-- A malformed nominal wrapper can make the subtype check accept a tag that
the runtime concrete-type check rejects. -/
theorem typeassertNothrowSound_refuted : ¬ typeassertNothrowSound := by
  intro h
  let tag : Val := .datatype "Core.UInt64" [.long 0]
  let T : Types := ⟨[⟨"Core.UInt64", false, false, tag, some anyType⟩], []⟩
  let v : Val := .bits uintType 0
  let ids : RuntimeIds := ⟨fun _ => none, fun _ => none⟩
  have hd : DomainWF T Env.default [.ty uintType, .const tag] [v, tag] := by
    refine ⟨ids, ⟨?_, by simp [T]⟩, ?_, ?_, ⟨trivial, trivial, trivial⟩, Env.default_idWF _⟩
    · intro tn ht
      simp [T] at ht
      subst tn
      exact ⟨by repeat' constructor, trivial⟩
    · repeat' constructor
    · repeat' constructor
  exact h 1 12 1 T .jlType Env.default (.ty uintType) (.const tag) v tag
    hd (by decide +kernel) Env.default_wf ⟨1, rfl⟩ rfl rfl

/-- The same impossible Bool layout also makes the type assertion transfer
discard a value that the runtime accepts by its exact tag. -/
theorem typeassertTfuncSound_refuted : ¬ typeassertTfuncSound := by
  intro h
  let T := LatticeProperties.emptyBoolLayout
  let v := boolVal true
  let F : FieldOps := ⟨fun _ _ _ => none, fun _ _ => none, fun _ => none,
    fun _ => none, fun _ _ => none⟩
  let ids : RuntimeIds := ⟨fun _ => none, fun _ => none⟩
  have hd : DomainWF T Env.default [absBool, .const boolType] [v, boolType] :=
    ⟨ids, LatticeProperties.emptyBoolLayout_idWF ids, by repeat' constructor,
      by repeat' constructor, ⟨trivial, trivial, trivial⟩, Env.default_idWF ids⟩
  have hf : F.Sound T := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> contradiction
  have he : Env.default.Typed T F := by
    constructor <;> intros <;> contradiction
  have hs : FreshFor 1 T [absBool, .const boolType] [v, boolType] := by
    refine ⟨by decide, ?_, ?_⟩
    · intro a ha
      simp at ha
      rcases ha with rfl | rfl <;> decide
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl <;> exact ⟨by decide, trivial⟩
  exact LatticeProperties.bool_not_bottom_mem T true
    (h 1 8 1 T F .jlType Env.default absBool (.const boolType) v boolType v 1 absBottom
      hd hf he hs Env.default_wf ⟨1, rfl⟩ rfl rfl ⟨1, rfl⟩)

/-- The type table can mark Bool as a singleton even though its carrier has two values. -/
theorem egalTfuncSound_refuted : ¬ egalTfuncSound := by
  intro h
  let T : Types := ⟨[], [⟨boolType, true, true, true⟩]⟩
  let ids : RuntimeIds := ⟨fun _ => none, fun _ => none⟩
  have hd : DomainWF T Env.default [absConstBool true, absBool] [boolVal true, boolVal false] := by
    refine ⟨ids, ⟨by simp [T], ?_⟩, ?_, ?_, ⟨trivial, trivial, trivial⟩, Env.default_idWF _⟩
    · intro layout hl
      simp [T] at hl
      subst layout
      trivial
    · repeat' constructor
    · repeat' constructor
  have hr : egalRun 1 T (boolVal true) (boolVal false) = .ok (boolVal false) := by
    simp [egalRun, egal, boolVal, boolType, JuliaLean.C.typeOf, bne]
    rfl
  have hbad := h 1 1 T (.consts .jlType) Env.default (absConstBool true) absBool
    (boolVal true) (boolVal false) (boolVal false) 0 (absConstBool true)
    hd trivial trivial Env.default_wf rfl ⟨1, rfl⟩ hr ⟨0, rfl⟩
  change false = true at hbad
  cases hbad

/-- A nominal subtype of Symbol need not have the actual symbol constructor in
an unconstrained type table. Module field lookup still checks the constructor. -/
theorem isdefinedNothrowSound_refuted : ¬ isdefinedNothrowSound := by
  intro h
  let T : Types := ⟨[⟨"Core.UInt64", false, false, uintType, some symbolType⟩,
    ⟨"Core.Symbol", true, false, symbolType, some anyType⟩,
    ⟨"Core.Module", false, false, moduleType, some anyType⟩], []⟩
  let v : Val := .module "Main"
  let name : Val := .bits uintType 0
  let ids : RuntimeIds := ⟨fun _ => none, fun _ => none⟩
  have hd : DomainWF T Env.default [.ty moduleType, .ty uintType] [v, name] := by
    refine ⟨ids, ⟨?_, by simp [T]⟩, ?_, ?_, ⟨trivial, trivial, trivial⟩, Env.default_idWF _⟩
    · intro tn ht
      simp [T] at ht
      rcases ht with rfl | rfl | rfl <;> exact ⟨trivial, trivial⟩
    · repeat' constructor
    · repeat' constructor
  have hc : FieldContext T (fun _ => none) (fun _ => none) (fun _ => none)
      (fun _ => none) Env.default v := by
    refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · simp [DeclsSound]
    · simp [ValHeapTyped]
    · simp [ValHeapEvolves]
    · simp [RefsTyped, v]
    · intro nm ps tn htag hname
      change Val.datatype "Core.Module" [] = .datatype nm ps at htag
      cases htag
      have htn := Option.some.inj ((show T.names.find? "Core.Module" = some _ from rfl).symm.trans hname)
      subst tn
      simp [v]
    · intro slots hs
      cases hs
    · intro x slots hs
      cases x <;> simp_all [fieldSlots, Env.default, valRepresentedFields, valFields]
  obtain ⟨msg, he⟩ := h 1 16 (fun _ => none) T (fun _ => none) (fun _ => none)
    (fun _ => none) .jlType Env.default (.ty moduleType) (.ty uintType) v name .typeError
    hd hc (by decide +kernel) Env.default_wf ⟨1, rfl⟩ ⟨1, rfl⟩ rfl
  cases he

theorem typeOf_beq_of_beq {HT : ValHeapTypes} {v v' : Val} (hv : RefsTyped HT v)
    (hv' : RefsTyped HT v') (h : (v == v') = true) : (JuliaLean.C.typeOf v == JuliaLean.C.typeOf v') = true := by
  change Val.beq v v' = true at h
  change Val.beq (JuliaLean.C.typeOf v) (JuliaLean.C.typeOf v') = true
  cases v <;> cases v' <;> simp [Val.beq, JuliaLean.C.typeOf] at h ⊢
  all_goals first
    | rfl
    | exact Val.beq_refl _
    | exact h.1
    | exact h
    | (subst h
       have h1 := hv _ _ rfl
       have h2 := hv' _ _ rfl
       rw [h1] at h2
       injection h2 with h3
       subst h3
       exact Val.beq_refl _)

theorem typeofConsistent_proven : typeofConsistent := by
  intro T HT v v' hv hv' he
  obtain ⟨j, s, h⟩ := he
  refine ⟨1, 0, egal_one_of_beq T ?_⟩
  show (JuliaLean.C.typeOf v == JuliaLean.C.typeOf v') = true
  cases j with
  | zero => simp [egal, cm_run_oob] at h
  | succ j =>
    by_cases hb : (v == v') = true
    · exact typeOf_beq_of_beq hv hv' hb
    · by_cases ht : (JuliaLean.C.typeOf v != JuliaLean.C.typeOf v') = true
      · unfold egal at h
        simp [hb, ht, except_pure] at h <;> cases h
      · simpa [bne] using ht

/-! ## Registry entries -/

/-- Entries of the transfer-function properties. -/
def tfuncEntries : List JuliaLean.Registry.Entry := [
  { id := "compiler-runtime-getfield-agreement"
    juliaFile := "src/builtins.c"
    juliaFns := ["getfield"]
    statement := "On every common represented object and all selectors, the C field refinement and existing dispatch getfield return exactly the same represented values."
    source := "invariant: compiler runtime refinement agrees with src/dispatch.lean:getfieldIdx/getfieldSym"
    status := .todo
    prop := ``getfieldRuntimeAgreement
    notes := "An unrepresented field drops the entire mutable heap cell from objectHeap. Existing dispatch can still read a represented sibling field." },
  { id := "compiler-runtime-isdefined-agreement"
    juliaFile := "src/builtins.c"
    juliaFns := ["isdefined", "getfield"]
    statement := "For every completely represented shared field layout and every selector, isdefined is true exactly when existing dispatch getfield returns a represented field."
    source := "src/builtins.c:1464-1516; invariant: fully defined shared fields are exactly readable fields"
    status := .proven
    prop := ``isdefinedRuntimeAgreement
    thm := some ``isdefinedRuntimeAgreement_proven
    rprop := some ``isdefinedRuntimeAgreementReasonable
    rweaken := some ``isdefinedRuntimeAgreementReasonable_weaken
    rstatus := .proven
    rthm := some ``isdefinedRuntimeAgreementReasonable_proven
    notes := "The existing dispatcher has no isdefined builtin. Undefined immutable fields and GenericMemory.data are not represented by Obj; mutable #undef fields remain in the C refinement." },
  { id := "compiler-tfunc-pointerarith-sound"
    juliaFile := "Compiler/src/tfuncs.jl"
    juliaFns := ["pointerarith_tfunc", "add_ptr", "sub_ptr"]
    statement := "For every lattice, argument elements and argument values in their concretizations, the result of jl_add_ptr/jl_sub_ptr lies in the concretization of pointerarith_tfunc's output."
    source := "invariant: inferred return types over-approximate runtime results (Compiler/src/tfuncs.jl:780-782, src/runtime_intrinsics.c:1848-1862)"
    status := .proven
    prop := ``pointerarithTfuncSound
    thm := some ``pointerarithTfuncSound_proven
    rprop := some ``pointerarithTfuncSoundReasonable
    rweaken := some ``pointerarithTfuncSoundReasonable_weaken
    rstatus := .proven
    rthm := some ``pointerarithTfuncSoundReasonable_proven
    notes := "Changing the pointer address bits preserves runtime type membership. The pre-fix `return ptr` failure is recorded in JuliaLang/julia#60009 (PR #60011)." },
  { id := "compiler-tfunc-pointerarith-nothrow"
    juliaFile := "Compiler/src/tfuncs.jl"
    juliaFns := ["intrinsic_exct", "intrinsic_nothrow", "add_ptr", "sub_ptr"]
    statement := "When intrinsic_exct proves add_ptr/sub_ptr nothrow (ptr ⊑ Ptr and offset ⊑ UInt), jl_add_ptr/jl_sub_ptr raise no TypeError on any concretized arguments."
    source := "Compiler/src/tfuncs.jl:3494-3499, :3532-3534; Effects docstring Compiler/src/effects.jl:42-127 (:nothrow)"
    status := .todo
    prop := ``pointerarithNothrowSound
    notes := "The table can identify the Ptr wrapper with UInt64, so the guard can accept a non-pointer even with canonical boxed values." },
  { id := "compiler-tfunc-pointerarith-consistent"
    juliaFile := "Compiler/src/tfuncs.jl"
    juliaFns := ["intrinsic_effects", "add_ptr", "sub_ptr"]
    statement := "add_ptr/sub_ptr, claimed :consistent by intrinsic_effects, return egal results on egal arguments and return on one iff on the other."
    source := "Compiler/src/tfuncs.jl:3561-3580; Effects docstring Compiler/src/effects.jl:42-127 (:consistent)"
    status := .proven
    prop := ``pointerarithConsistent
    thm := some ``pointerarithConsistent_proven },
  { id := "compiler-tfunc-typeof-sound"
    juliaFile := "Compiler/src/tfuncs.jl"
    juliaFns := ["typeof_tfunc", "_typeof_tfunc", "typeof_concrete_vararg"]
    statement := "For every argument element and value in its concretization, typeof(v) lies in the concretization of typeof_tfunc's output."
    source := "invariant (Compiler/src/tfuncs.jl:863-927, src/builtins.c:612-616)"
    status := .todo
    prop := ``typeofTfuncSound
    notes := "The table can make Any concrete, causing a Const(Any) result for a Bool value. The value carrier alone cannot certify the type table." },
  { id := "compiler-tfunc-typeof-consistent"
    juliaFile := "Compiler/src/tfuncs.jl"
    juliaFns := ["builtin_effects", "typeof"]
    statement := "typeof, listed in _CONSISTENT_BUILTINS, maps egal arguments to egal types."
    source := "Compiler/src/tfuncs.jl:2723; Effects docstring Compiler/src/effects.jl:42-127 (:consistent)"
    status := .proven
    prop := ``typeofConsistent
    thm := some ``typeofConsistent_proven },
  { id := "compiler-tfunc-egal-sound"
    juliaFile := "Compiler/src/tfuncs.jl"
    juliaFns := ["egal_tfunc", "==="]
    statement := "In every lattice, for argument values in the concretizations of x and y (one shared slot environment), the Bool result of x === y lies in the concretization of egal_tfunc(x, y), including Conditional results."
    source := "invariant (Compiler/src/tfuncs.jl:366-400, src/builtins.c:606-610)"
    status := .todo
    prop := ``egalTfuncSound },
  { id := "compiler-tfunc-egal-consistent"
    juliaFile := "Compiler/src/tfuncs.jl"
    juliaFns := ["builtin_effects", "==="]
    statement := "===, listed in _CONSISTENT_BUILTINS, gives the same answer on egal argument pairs."
    source := "Compiler/src/tfuncs.jl:2723; Effects docstring Compiler/src/effects.jl:42-127 (:consistent)"
    status := .todo
    prop := ``egalConsistent },
  { id := "compiler-tfunc-typeassert-sound"
    juliaFile := "Compiler/src/tfuncs.jl"
    juliaFns := ["typeassert_tfunc", "instanceof_tfunc", "valid_as_lattice"]
    statement := "For argument values in the concretizations of v and t, a returning typeassert(v, t) yields a value in the concretization of typeassert_tfunc(v, t)."
    source := "invariant (Compiler/src/tfuncs.jl:101-165, :947-951, src/builtins.c:710-717)"
    status := .todo
    prop := ``typeassertTfuncSound
    notes := "A layout marking Bool as uninhabited makes instanceof_tfunc drop it while jl_isa still accepts the exact runtime tag." },
  { id := "compiler-tfunc-typeassert-nothrow"
    juliaFile := "Compiler/src/tfuncs.jl"
    juliaFns := ["typeassert_nothrow"]
    statement := "When typeassert_nothrow holds, typeassert raises no TypeError on any concretized arguments."
    source := "Compiler/src/tfuncs.jl:954-963; Effects docstring Compiler/src/effects.jl:42-127 (:nothrow)"
    status := .todo
    prop := ``typeassertNothrowSound
    notes := "A forged parameterized UInt64 wrapper can make subtype accept a tag that the runtime concrete-tag check rejects." },
  { id := "compiler-tfunc-isdefined-sound"
    juliaFile := "Compiler/src/tfuncs.jl"
    juliaFns := ["isdefined_tfunc"]
    statement := "For a well-typed receiver whose runtime heap evolved from the compile-time heap, isdefined(v, name) lies in the concretization of isdefined_tfunc's output."
    source := "invariant (Compiler/src/tfuncs.jl:424-485, src/builtins.c:1464-1516)"
    status := .todo
    prop := ``isdefinedTfuncSound },
  { id := "compiler-tfunc-getfield-sound"
    juliaFile := "Compiler/src/tfuncs.jl"
    juliaFns := ["getfield_tfunc", "_getfield_tfunc", "_getfield_tfunc_const"]
    statement := "In every lattice, for a well-typed receiver whose runtime heap evolved from the compile-time heap, a returning getfield(v, name) yields a value in the concretization of getfield_tfunc's output."
    source := "invariant (Compiler/src/tfuncs.jl:1183-1405, src/builtins.c:1173-1234)"
    status := .todo
    prop := ``getfieldTfuncSound },
  { id := "compiler-tfunc-isdefined-nothrow"
    juliaFile := "Compiler/src/tfuncs.jl"
    juliaFns := ["isdefined_nothrow"]
    statement := "When isdefined_nothrow holds, isdefined raises no Julia exception on any concretized well-typed arguments."
    source := "Compiler/src/tfuncs.jl:410-419; Effects docstring Compiler/src/effects.jl:42-127 (:nothrow)"
    status := .todo
    prop := ``isdefinedNothrowSound
    notes := "The type table permits UInt64 below Symbol; the runtime still requires a real symbol for module lookup." },
  { id := "compiler-tfunc-getfield-nothrow"
    juliaFile := "Compiler/src/tfuncs.jl"
    juliaFns := ["getfield_nothrow"]
    statement := "When getfield_nothrow (2-argument form) holds, getfield raises no Julia exception on any concretized well-typed arguments."
    source := "Compiler/src/tfuncs.jl:1092-1167; Effects docstring Compiler/src/effects.jl:42-127 (:nothrow)"
    status := .todo
    prop := ``getfieldNothrowSound },
  { id := "compiler-tfunc-getfield-consistent"
    juliaFile := "Compiler/src/tfuncs.jl"
    juliaFns := ["getfield_effects", "is_immutable_argtype", "is_mutation_free_argtype", "is_const_field_argtype", "is_relocatable_ptr_field"]
    statement := "When getfield_effects claims :consistent, a returning getfield keeps returning an egal value across every legal heap evolution."
    source := "Compiler/src/tfuncs.jl:2935-2987; Effects docstring Compiler/src/effects.jl:42-127 (:consistent)"
    status := .todo
    prop := ``getfieldConsistentSound },
  { id := "compiler-tfunc-isdefined-consistent"
    juliaFile := "Compiler/src/tfuncs.jl"
    juliaFns := ["isdefined_effects"]
    statement := "When isdefined_effects claims :consistent, isdefined gives the same answer across every legal heap evolution."
    source := "Compiler/src/tfuncs.jl:2879-2903; Effects docstring Compiler/src/effects.jl:42-127 (:consistent)"
    status := .todo
    prop := ``isdefinedConsistentSound },
  { id := "compiler-tfunc-apply-type-sound"
    juliaFile := "Compiler/src/tfuncs.jl"
    juliaFns := ["apply_type_tfunc", "_apply_type_tfunc", "typeeq_apply_type_tfunc", "typeegal_apply_type_tfunc"]
    statement := "For argument values in the concretizations of the argument elements, a returning apply_type(head, ps...) yields a value in the concretization of apply_type_tfunc's output."
    source := "invariant (Compiler/src/tfuncs.jl:1861-2298, src/builtins.c:2052-2117, src/jltypes.c:1573-1650)"
    status := .todo
    prop := ``applyTypeTfuncSound
    notes := "Quantified over max_union_splitting. The runtime is applyTypeM, jl_f_apply_type over the jltypes_c instantiation primitives." },
  { id := "compiler-tfunc-apply-type-consistent"
    juliaFile := "Compiler/src/tfuncs.jl"
    juliaFns := ["builtin_effects", "apply_type"]
    statement := "apply_type, listed in _CONSISTENT_BUILTINS, maps position-wise egal arguments to egal types."
    source := "Compiler/src/tfuncs.jl:2723; Effects docstring Compiler/src/effects.jl:42-127 (:consistent)"
    status := .todo
    prop := ``applyTypeConsistent }
]

end JuliaLean.CompilerChecks
