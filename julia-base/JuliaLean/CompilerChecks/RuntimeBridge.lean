import JuliaLean.CompilerChecks.Tfuncs
import JuliaLean.src.dispatch

/-!
# Compiler field refinement and the existing execution runtime

`objectVal` embeds type objects, primitive values, finite immutable values and valid mutable
references with 64-bit addresses. A reference may point back into the heap, so cycles are
allowed. Symbols and modules have no dedicated `Obj` constructor. Function singletons are
deliberately excluded: `Obj.fn name` could map to `Val.imm fnType []`, but that requires
`Heap.fnTypes` to assign each function an exact concrete field-free singleton type and to
assign distinct function identities distinct types. The current heap carrier enforces neither
invariant; its missing-name fallback also invents a type name. This bridge does not establish
those metadata invariants and therefore rejects function objects, including fields containing
them. A symbol field selector is passed directly to the existing `getfieldSym` operation.

`objectHeap` projects the existing `ExecState.heap`, rather than allocating a second heap.
A fully defined mutable struct projects all its fields. `GenericMemory` projects its length,
the only field the existing `getfieldIdx` implements; its data pointer is absent from that
runtime. `SharedFieldObject` identifies the complete common *field-layout* domain under
this encoding: primitive values, fully defined immutable structs and tuples, and fully defined mutable structs whose
fields have common representations. References to GenericMemory may occur inside these
fields; reading GenericMemory.length itself is covered by `getfieldRuntimeAgreement` too.
The agreement statements quantify over every object and selector accepted by these explicit
representation premises. Both agreement statements remain registered proof obligations;
no agreement theorem or coverage of rejected function-containing objects is claimed.

The C refinement `ValHeap` additionally represents undefined reference fields as `none`.
`Obj.imm` and `HeapCell.mut` contain only `Obj`, so neither can encode an undefined field.
Undefined immutable trailing fields are also absent from `Val.imm`. The C field operations
cover mutable undefined fields only. The separate concretization preserves optional Vararg
fields, whose runtime field layout is unmodelled.
Consequently this bridge does not claim full Julia getfield/isdefined coverage.

`dispatch.lean` has no isdefined operation. On the complete common field-layout domain,
`isdefined` can instead be compared to successful existing getfield execution. Outside that
domain (undefined fields, GenericMemory.data, type-object/module layouts), the C refinement
remains necessary. Agreement properties below are proof obligations, not assumed premises
of the transfer-function contracts. Missing-symbol errors have different classes in the two
models, so the bridge states return agreement and definedness, not equality of exceptions.
-/

namespace JuliaLean.CompilerChecks

open JuliaLean.C

mutual
/-- Identity-preserving common value representation; missing constructors are explicit. -/
def objectVal (H : JuliaLean.Heap) : JuliaLean.Obj → Option Val
  | .type t =>
    match t with
    | .datatype .. | .union .. | .unionall .. | .typeeq .. | .typeegal .. |
      .bottom | .typevar .. | .vararg .. => some t
    | _ => none
  | .bits ty n => some (if ty == longType then .long n else .bits ty n)
  | .fn _ => none
  | .imm ty fs => (objectVals H fs).map (.imm ty)
  | .ref addr =>
    if addr < 2 ^ 64 then
      match H.cells[addr]? with
      | some (.mut ty _) | some (.mem ty _) => some (.mutableRef ty (UInt64.ofNat addr))
      | none => none
    else none
def objectVals (H : JuliaLean.Heap) : List JuliaLean.Obj → Option (List Val)
  | [] => some []
  | o :: os => do return (← objectVal H o) :: (← objectVals H os)
end

private theorem objectVal_rejects_forged_type (H : JuliaLean.Heap) (fs : List Val) :
    objectVal H (.type (.imm datatypeType fs)) = none := rfl

/-- Fully defined slots projected from the same heap used by dispatch and effect semantics.
GenericMemory's length is the only field implemented by the existing execution runtime. -/
def objectHeap (H : JuliaLean.Heap) : ValHeap := fun addr =>
  match H.cells[addr.toNat]? with
  | some (.mut _ fs) => (objectVals H fs.toList).map (List.map some)
  | some (.mem _ elems) => some [some (.long (Int.ofNat elems.size))]
  | none => none

/-- The complete common field-layout domain, without a field-access conclusion as a premise. -/
def SharedFieldObject (H : JuliaLean.Heap) : JuliaLean.Obj → Prop
  | .bits .. => True
  | .imm _ fs => (objectVals H fs).isSome
  | .ref addr => addr < 2 ^ 64 ∧ ∃ ty fs,
    H.cells[addr]? = some (.mut ty fs) ∧ (objectVals H fs.toList).isSome
  | .type _ | .fn _ => False

/-- For a symbolic selector, declarations and the execution state supply the same names.
Numeric accesses impose no name-table premise, including on tuples whose execution
state has no named fields registered. No field result is assumed. -/
def FieldNamesAgree (D : Decls) (st : JuliaLean.ExecState) (v selector : Val) : Prop :=
  selector.isSymbol = true → ∀ nm ps, JuliaLean.C.typeOf v = .datatype nm ps →
    fieldNamesOf D (JuliaLean.C.typeOf v) = st.fieldNames.get? nm

/-- Existing runtime field execution, with exactly the existing index/symbol operations. -/
def dispatchGetfield (o : JuliaLean.Obj) : Val → JuliaLean.R JuliaLean.Obj
  | .long i => JuliaLean.getfieldIdx o i
  | .symbol name => JuliaLean.getfieldSym o name
  | _ => throw (.exc JuliaLean.typeErrorType "getfield selector must be Int or Symbol")

/-- A returning existing runtime access, mapped back through the common representation. -/
def DispatchReturns (st : JuliaLean.ExecState) (o : JuliaLean.Obj) (name r : Val) : Prop :=
  ∃ result st', (dispatchGetfield o name).run st = (.ok result, st') ∧
    objectVal st'.heap result = some r

/-- Return agreement over *every* shared-representable object and selector, including
GenericMemory.length. Unsupported layouts never become successful shared returns. -/
def getfieldRuntimeAgreement : Prop :=
  ∀ (D : Decls) (st : JuliaLean.ExecState) (o : JuliaLean.Obj) (v name r : Val),
    objectVal st.heap o = some v → JuliaLean.C.typeOf v ≠ moduleType → FieldNamesAgree D st v name →
    (getfieldRun D (objectHeap st.heap) v name = .ok r ↔ DispatchReturns st o name r)

/-- On every complete shared field layout, definedness means the existing runtime can
read the field. This includes all indices and symbols, including absent fields. -/
def isdefinedRuntimeAgreement : Prop :=
  ∀ (D : Decls) (st : JuliaLean.ExecState) (o : JuliaLean.Obj) (v name : Val) (b : Bool),
    SharedFieldObject st.heap o → objectVal st.heap o = some v → JuliaLean.C.typeOf v ≠ moduleType →
    FieldNamesAgree D st v name →
    isdefinedRun D (objectHeap st.heap) v name = .ok (boolVal b) →
    (b = true ↔ ∃ r, DispatchReturns st o name r)

/-- A runtime return is checked against the existing dispatcher whenever the object has
a shared representation, as well as against the undefined-field refinement. -/
def FieldReturns (D : Decls) (H : ValHeap) (v name r : Val) : Prop :=
  getfieldRun D H v name = .ok r ∨
  ∃ (st : JuliaLean.ExecState) (o : JuliaLean.Obj),
    H = objectHeap st.heap ∧ objectVal st.heap o = some v ∧ JuliaLean.C.typeOf v ≠ moduleType ∧
    FieldNamesAgree D st v name ∧ DispatchReturns st o name r

/-- Definedness from actual field availability on the complete common field layout.
The existing dispatcher has no isdefined builtin; invalid selectors are excluded because
Julia throws for those rather than returning false. -/
def DispatchDefined (st : JuliaLean.ExecState) (o : JuliaLean.Obj) (name : Val) (b : Bool) : Prop :=
  (name.isLong || name.isSymbol) = true ∧ (b = true ↔ ∃ r, DispatchReturns st o name r)

/-- Runtime definedness includes the existing runtime's field availability wherever
all fields are represented, and the C refinement for undefined fields. -/
def DefinedReturns (D : Decls) (H : ValHeap) (v name r : Val) : Prop :=
  isdefinedRun D H v name = .ok r ∨
  ∃ (st : JuliaLean.ExecState) (o : JuliaLean.Obj) (b : Bool),
    H = objectHeap st.heap ∧ SharedFieldObject st.heap o ∧ objectVal st.heap o = some v ∧
    JuliaLean.C.typeOf v ≠ moduleType ∧ FieldNamesAgree D st v name ∧ DispatchDefined st o name b ∧ r = boolVal b

end JuliaLean.CompilerChecks
