import JuliaLean.CompilerChecks.Lattice
import JuliaLean.src.runtime_intrinsics_c

/-!
Selected builtin and intrinsic transfer functions (`Compiler/src/tfuncs.jl`) at Julia master
`f755f49a9e41380d7da126b3c1db9fe7f83dd027`, together with the runtime behaviour they abstract.

Mirrored transfer functions: `pointerarith_tfunc` (`add_ptr`/`sub_ptr`), `typeof_tfunc`,
`egal_tfunc` (`===`), `instanceof_tfunc` and `typeassert_tfunc`, `isdefined_tfunc`,
`getfield_tfunc` (2-argument form), and the effect inputs `typeassert_nothrow`,
`isdefined_nothrow`, `getfield_nothrow` (2-argument form), the `add_ptr`/`sub_ptr` case of
`intrinsic_exct` and the `consistent` bits of `getfield_effects` and `isdefined_effects`, and
`apply_type_tfunc` with `typeeq_apply_type_tfunc`/`typeegal_apply_type_tfunc`, union
splitting, `apply_type_arg_value` and `partial_typeofvararg_value`.

`apply_type` has no direct runtime model in `JuliaLean/src`; `applyTypeM` mirrors
`jl_f_apply_type` (`src/builtins.c:2052-2117`) and the generic loop of `jl_apply_type`
(`src/jltypes.c:1595-1650`) over the existing instantiation primitives of
`JuliaLean/src/jltypes_c.lean`.

Runtime side. `add_ptr`/`sub_ptr` box the word-level models `jlAddPtr`/`jlSubPtr`
(`JuliaLean/src/runtime_intrinsics_c.lean`); `typeof` is `typeOf`; `===` is the `jl_egal` model
`egal`; `typeassert` uses the `jl_isa` model `jlIsa`. Fields are explicit: struct declarations
are a `Decls` table (names, declared field types, `const`/`@atomic` flags, uninitialized
count), and mutable objects live in an explicit `ValHeap` addressed by `Val.mutableRef`; `.imm`
values carry their (all defined) fields. `RuntimeBridge.objectHeap` projects fully defined
shared objects from the existing dispatch heap and states agreement against its actual
`getfieldIdx`/`getfieldSym` operations. `ValHeap` also represents mutable undefined fields,
which `Obj` cannot encode. Undefined immutable trailing fields remain unrepresented by
both carriers. Field access on type objects, modules and other objects whose layout `Val`
does not represent is a model error (`RtErr.model`), never a result.

Inference side. Transfer functions run in `CM` (`JuliaLean/src/julia_h.lean`): the state is the
fresh-`TypeVar` counter (for `Type{<:t}` and friends), and an error is a recursion-budget
exhaustion or a fact the model does not represent (for example the field layout of `DataType`
objects). An erroring transfer function makes no claim.

Lattice operations (`tmerge`, `tmeet`, `sub`, `hasintersectRun`, ...) are the ones of
`JuliaLean/CompilerChecks/Lattice.lean`; `tmerge`/`tmeet` take the `FieldOps` record that ties them to
`getfield_tfunc`.
-/

namespace JuliaLean.CompilerChecks

open JuliaLean.C

/-! ## Runtime side -/

/-- Outcome classes of a modelled builtin call that does not return. `model` is a recursion
budget exhaustion or an object the model does not represent; it is not a Julia exception. -/
inductive RtErr where
  | typeError
  | boundsError
  | undefRefError
  | fieldError
  | argumentError
  | errorException
  | model (msg : String)
  deriving Repr, BEq

/-- `Ptr`'s type name (`jl_pointer_type->body->name`). -/
def ptrTypeName : String := "Core.Ptr"

/-- `jl_ulong_type` on 64-bit platforms (`src/julia.h:2244`). -/
def uintType : Val := .datatype "Core.UInt64" []

/-- `jl_module_type`. -/
def moduleType : Val := .datatype "Core.Module" []

/-- `Int` (`jl_long_type`). -/
def intType : Val := longType

/-- `_NAMEDTUPLE_NAME`. -/
def namedTupleName : String := "Core.NamedTuple"

/-- `jl_is_cpointer_type` (`src/julia.h:2007-2011`). -/
def isCpointerType : Val → Bool
  | .datatype nm _ => nm == ptrTypeName
  | _ => false

/-- `jl_add_ptr`/`jl_sub_ptr` on boxed values (`src/runtime_intrinsics.c:1848-1862`):
`JL_TYPECHK(.., pointer, ptr)` (`jl_is_cpointer_type(jl_typeof(ptr))`, `src/julia.h:1884`),
`JL_TYPECHK(.., ulong, offset)` (`jl_typetagis(offset, jl_uint64_tag)`, `src/julia.h:2244`),
then `jl_new_bits(jl_typeof(ptr), &ptrval)` with `ptrval` from the word-level model `op`. -/
def ptrArithRun (op : Word → Word → Word) (ptr offset : Val) : Except RtErr Val :=
  if !isCpointerType (typeOf ptr) then .error .typeError
  else if typeOf offset != uintType then .error .typeError
  else match ptr, offset with
    | .bits pty p, .bits _ k =>
      .ok (.bits pty ((op (BitVec.ofInt 64 p) (BitVec.ofInt 64 k)).toNat : Int))
    | _, _ => .error (.model "pointer or offset is not a boxed bits value")

/-- `jl_add_ptr` (`src/runtime_intrinsics.c:1848-1854`). -/
def addPtrRun (ptr offset : Val) : Except RtErr Val := ptrArithRun jlAddPtr ptr offset

/-- `jl_sub_ptr` (`src/runtime_intrinsics.c:1856-1862`). -/
def subPtrRun (ptr offset : Val) : Except RtErr Val := ptrArithRun jlSubPtr ptr offset

/-- `jl_f_typeof` (`src/builtins.c:612-616`): `return jl_typeof(args[0])`. -/
def typeofRun (v : Val) : Val := typeOf v

/-- `jl_f_is` (`src/builtins.c:606-610`): `jl_egal(args[0], args[1]) ? jl_true : jl_false`, with
the `jl_egal` model `egal` at budget `j`. -/
def egalRun (j : Nat) (T : Types) (a b : Val) : Except RtErr Val :=
  match (egal j T a b).run 0 with
  | .ok (r, _) => .ok (boolVal r)
  | .error e => .error (.model e)

/-- `jl_f_typeassert` (`src/builtins.c:710-717`): `JL_TYPECHK(typeassert, type, args[1])`, then
`jl_isa(args[0], args[1])` (the `jl_isa` model `jlIsa` at budget `j`) or a `TypeError`. -/
def typeassertRun (j : Nat) (T : Types) (v t : Val) : Except RtErr Val :=
  if !t.isType then .error .typeError
  else match (jlIsa j T v t).run 0 with
    | .ok (true, _) => .ok v
    | .ok (false, _) => .error .typeError
    | .error e => .error (.model e)

/-- A struct declaration: what a `jl_datatype_t`/`jl_typename_t` records about fields. -/
structure FieldDecl where
  /-- `t.name.names`. -/
  names : List String
  /-- `jl_get_fieldtypes` of the instance with the given parameters (`none`: not computable). -/
  types : List Val → Option (List Val)
  /-- `isconst(t, i)` flags of a mutable type (`t.name.constfields`). -/
  consts : List Bool
  /-- `isfieldatomic(t, i)` flags (`t.name.atomicfields`). -/
  atomics : List Bool
  /-- `t.name.n_uninitialized`. -/
  nUninitialized : Nat
  /-- `datatype_ismutationfree` (`base/runtime_internals.jl:992`). -/
  mutationFree : Bool

/-- Struct declarations by type name. `Tuple` and `NamedTuple` are built in and not looked up. -/
abbrev Decls := String → Option FieldDecl

/-- The mutable-object heap: the slots of the object at an address (`none` slot: `#undef`). -/
abbrev ValHeap := UInt64 → Option (List (Option Val))

/-- The field slots of a runtime value: `.imm` values store their (defined) fields, mutable
objects are looked up in the heap, primitive values have none. Type objects, symbols-as-objects
and modules have no modelled field layout. -/
def fieldSlots (H : ValHeap) : Val → Option (List (Option Val))
  | .imm _ fs => some (fs.map some)
  | .mutableRef _ a => H a
  | .bits .. | .long _ => some []
  | _ => none

/-- The number of elements of a tuple value (`isa(x, Tuple) ? length(x)`). -/
def tupleValLen : Val → Option Nat
  | .imm (.datatype nm _) fs => if nm == tupleName then some fs.length else none
  | _ => none

/-- The symbols of a tuple value of symbols. -/
def tupleValSyms : Val → Option (List String)
  | .imm (.datatype nm _) fs =>
    if nm == tupleName then fs.mapM fun | .symbol s => some s | _ => none else none
  | _ => none

/-- `jl_field_names` of a `DataType`, as symbol names: tuples have no symbol names,
`NamedTuple{names}` takes them from its first parameter, other types from `Decls`. -/
def fieldNamesOf (D : Decls) : Val → Option (List String)
  | .datatype nm ps =>
    if nm == tupleName then some []
    else if nm == namedTupleName then
      match ps with
      | ns :: _ => tupleValSyms ns
      | [] => none
    else (D nm).map (·.names)
  | _ => none

/-- `jl_field_index(t, name, 0) + 1` (`src/datatype.c`): the 1-based index, `0` when absent. -/
def fieldIndexOf (D : Decls) (t : Val) (name : String) : Option Nat :=
  (fieldNamesOf D t).map fun ns => match ns.findIdx? (· == name) with
    | some i => i + 1
    | none => 0

/-- Whether a slot holds a value (`jl_field_isdefined`). -/
def slotDefined : Option (Option Val) → Bool
  | some (some _) => true
  | _ => false

/-- `jl_f_getfield` with two arguments (`src/builtins.c:1202-1234`, `get_checked_fieldindex`
`src/builtins.c:1173-1200`, `jl_get_nth_field_checked` `src/datatype.c:1936-1942`). The memory
order is `unspecified`, so no atomic check fires. A `Module` receiver is `getglobal`, which is not
modelled. -/
def getfieldRun (D : Decls) (H : ValHeap) (v name : Val) : Except RtErr Val :=
  if typeOf v == moduleType then .error (.model "getglobal is not modelled")
  else match fieldSlots H v with
  | none => .error (.model "field layout of this object is not modelled")
  | some slots =>
    let idx : Except RtErr Nat := match name with
      | .long i =>
        if (1 : Int) ≤ i ∧ i ≤ (slots.length : Int) then .ok (i.toNat - 1) else .error .boundsError
      | .symbol s =>
        match fieldIndexOf D (typeOf v) s with
        | some 0 => .error .fieldError
        | some j => .ok (j - 1)
        | none => .error (.model "field names of this type are not modelled")
      | _ => .error .typeError
    match idx with
    | .error e => .error e
    | .ok i =>
      match slots[i]? with
      | some (some x) => .ok x
      | some none => .error .undefRefError
      | none => .error (.model "slot count disagrees with the field index")

/-- `jl_f_isdefined` with two arguments (`src/builtins.c:1464-1516`). A `Module` receiver checks
`JL_TYPECHK(isdefined, symbol, args[1])` and then `jl_boundp`, which is not modelled. -/
def isdefinedRun (D : Decls) (H : ValHeap) (v name : Val) : Except RtErr Val :=
  if typeOf v == moduleType then
    if name.isSymbol then .error (.model "jl_boundp is not modelled") else .error .typeError
  else match fieldSlots H v with
  | none => .error (.model "field layout of this object is not modelled")
  | some slots =>
    match name with
    | .long i =>
      if (1 : Int) ≤ i ∧ i ≤ (slots.length : Int) then .ok (boolVal (slotDefined slots[i.toNat - 1]?))
      else .ok (boolVal false)
    | .symbol s =>
      match fieldIndexOf D (typeOf v) s with
      | some 0 => .ok (boolVal false)
      | some j => .ok (boolVal (slotDefined slots[j - 1]?))
      | none => .error (.model "field names of this type are not modelled")
    | _ => .error .typeError

/-! ## Shared helpers of the inference side -/

/-- Fail the transfer-function computation (no claim) when a lattice query has no answer. -/
def liftO {α : Type} (msg : String) : Option α → CM α
  | some a => pure a
  | none => throw msg

/-- `unwraptv_ub` (`Compiler/src/typeutils.jl:425-430`). -/
def unwraptvUb : Val → Val
  | .typevar _ _ _ ub => unwraptvUb ub
  | t => t

/-- `isabstracttype` (`base/runtime_internals.jl:1186-1192`). -/
def isabstracttypeJ (T : Types) (t : Val) : CM Bool := do
  let t := t.unwrapUnionall
  if t.isSomeType then return true
  isAbstractType T t

/-- `ismutabletype` (`base/runtime_internals.jl:854-859`). -/
def ismutabletypeJ (T : Types) (t : Val) : CM Bool :=
  match t.unwrapUnionall with
  | .datatype nm _ => return (← T.typename nm).mutable
  | _ => return false

/-- `isTypeDataType` (`Compiler/src/typeutils.jl:23-30`). -/
def isTypeDataType (t : Val) : Bool :=
  match t with
  | .datatype nm _ => t != typeofbottomType && nm != tupleName
  | _ => false

/-- `rewrap_unionall(t, u)` (`base/essentials.jl:552-558`): `UnionAll(u.var,
rewrap_unionall(t, u.body))`, the `UnionAll` constructor being `jl_type_unionall`. -/
def rewrapJ (k : Nat) (T : Types) (t : Val) : Val → CM Val
  | .unionall id nm lb ub body => do
    let inner ← rewrapJ k T t body
    typeUnionall k T (subOps k T) (.typevar id nm lb ub) inner
  | _ => pure t

/-- `Type{u}`: `jl_apply_type` of `Type = TypeEq(T) where T` to `u`, i.e.
`jl_instantiate_unionall(jl_type_type, u)`. -/
def typeOfType (k : Nat) (T : Types) (u : Val) : CM Val :=
  instantiateUnionall k T (subOps k T) typeType u

/-- `Type{<:t}`: `UnionAll(tv, Type{tv})` for a fresh `tv = TypeVar(:s, t)`. -/
def typeSubOf (k : Nat) (T : Types) (t : Val) : CM Val := do
  let tv ← newTypevar "s" .bottom t
  let body ← typeOfType k T tv
  typeUnionall k T (subOps k T) tv body

/-! ## `add_ptr` / `sub_ptr` -/

/-- `pointerarith_tfunc` (`Compiler/src/tfuncs.jl:780-782`): `return widenconst(ptr)`. -/
def pointerarithTfunc (_L : Lattice) (ptr _offset : Abs) : Abs := .ty (widenconst ptr)

/-- The `add_ptr`/`sub_ptr` case of `intrinsic_exct` (`Compiler/src/tfuncs.jl:3494-3499`), as
used by `intrinsic_nothrow` (`:3532-3534`): nothrow iff `argtypes[1] ⊑ Ptr && argtypes[2] ⊑ UInt`
in the fallback order (`Compiler/src/abstractlattice.jl:313`). `none`: no answer. -/
def pointerarithNothrow (fuel k : Nat) (T : Types) (ptr offset : Abs) : Option Bool := do
  let tn ← T.names.find? ptrTypeName
  let a ← sub fuel k T fallbackLattice ptr (.ty tn.wrapper)
  if !a then return false
  sub fuel k T fallbackLattice offset (.ty uintType)

/-! ## `typeof` -/

/-- The loop of `typeof_concrete_vararg` (`Compiler/src/tfuncs.jl:863-880`) from 1-based
position `i`; `ps` are all parameters, `np` their count. -/
def typeofConcreteVarargGo (k : Nat) (T : Types) (ps : List Val) (np : Nat) :
    Nat → List Val → CM (Option Val)
  | _, [] => pure none
  | i, p :: rest => do
    if i == np && p.isVararg then
      if let .vararg (some pT) pN := p then
        if (← isConcreteType T pT) then
          let ops := subOps k T
          let nv ← newTypevar "N" .bottom anyType
          let tupl := Val.datatype tupleName (ps.take (np - 1) ++ [.vararg (some pT) (some nv)])
          let body ← typeOfType k T tupl
          let ua ← typeUnionall k T ops nv body
          let r ← match pN with
            | some n => instantiateUnionall k T ops ua n
            | none => pure ua
          return some r
      return ← typeofConcreteVarargGo k T ps np (i + 1) rest
    if !(← isConcreteType T p) then return none
    typeofConcreteVarargGo k T ps np (i + 1) rest

/-- `typeof_concrete_vararg` (`Compiler/src/tfuncs.jl:863-880`). -/
def typeofConcreteVararg (k : Nat) (T : Types) (t : Val) : CM (Option Val) :=
  typeofConcreteVarargGo k T t.params t.params.length 1 t.params

mutual
/-- `typeof_tfunc` (`Compiler/src/tfuncs.jl:882-920`). -/
def typeofTfunc (k : Nat) (T : Types) (a : Abs) : CM Abs :=
  match k with
  | 0 => outOfBudget
  | k + 1 => do
    if let .const v := a then return .const (typeOf v)
    let t := widenconst a
    if isconstType t then return .const (typeOf (typeParameter t))
    -- `isTypeEq(t)`: no branch body; falls through to `return DataType`
    if t.isTypeeq then return .ty datatypeType
    match t with
    | .datatype nm _ =>
      if (← isConcreteType T t) then return .const t
      if t == anyType then return .ty datatypeType
      if nm == tupleName then
        match (← typeofConcreteVararg k T t) with
        | some tt => return .ty tt
        | none => pure ()
      return .ty (← typeSubOf k T t)
    | .union ta tb =>
      let ra ← typeofTfuncTv k T ta
      let rb ← typeofTfuncTv k T tb
      return .ty (← typeUnion k T (subOps k T) [widenconst ra, widenconst rb])
    | .unionall .. =>
      let u := t.unwrapUnionall
      let concreteKind := u.isDatatype && !(← isabstracttypeJ T u)
      if concreteKind && u.name? != some tupleName then
        return .ty (← rewrapJ k T (← typeOfType k T u) t)
      if concreteKind then
        match (← typeofConcreteVararg k T u) with
        | some uu => return .ty (← rewrapJ k T uu t)
        | none => pure ()
      let r ← typeofTfunc k T (.ty u)
      return .ty (← rewrapJ k T (widenconst r) t)
    | _ => return .ty datatypeType

/-- `_typeof_tfunc` (`Compiler/src/tfuncs.jl:922-927`). -/
def typeofTfuncTv (k : Nat) (T : Types) (t : Val) : CM Abs :=
  match k with
  | 0 => outOfBudget
  | k + 1 =>
    match t with
    | .typevar _ _ _ ub => if ub != anyType then typeofTfuncTv k T ub else pure (.ty datatypeType)
    | _ => typeofTfunc k T (.ty t)
end

/-! ## `===` -/

/-- `isa(x, Const) && y === typeof(x.val) && issingletontype(y)`
(`Compiler/src/tfuncs.jl:391-392`). -/
def constSingletonOf (T : Types) : Abs → Abs → Bool
  | .const xv, .ty yt => yt == typeOf xv && isSingletonType T yt
  | _, _ => false

/-- `egal_tfunc` (`Compiler/src/tfuncs.jl:366-400`); the default method widens the lattice.
The constant case evaluates `x.val === y.val` with the `jl_egal` model at budget `k`. -/
def egalTfunc (k : Nat) (T : Types) : Lattice → Abs → Abs → CM Abs
  | .mustAliases p, x, y => egalTfunc k T p (widenmustalias x) (widenmustalias y)
  | .conditionals p, x, y =>
    match x, y with
    | .conditional s d tt ee _, _ =>
      let y := widenconditional y
      match y with
      | .const yv =>
        match valAsBool yv with
        | some false => liftO "Conditional" (mkConditional s d ee tt false)
        | some true => pure x
        | none => pure (absConstBool false)
      | _ => egalTfunc k T p x y
    | _, .conditional s d tt ee _ =>
      let x := widenconditional x
      match x with
      | .const xv =>
        match valAsBool xv with
        | some false => liftO "Conditional" (mkConditional s d ee tt false)
        | some true => pure y
        | none => pure (absConstBool false)
      | _ => egalTfunc k T p x y
    | _, _ => egalTfunc k T p x y
  | .consts p, x, y =>
    match x, y with
    | .const xv, .const yv => do return absConstBool (← egal k T xv yv)
    | _, _ =>
      if constSingletonOf T x y || constSingletonOf T y x then pure (absConstBool true)
      else egalTfunc k T p x y
  | .jlType, x, y => do
    if (← liftO "hasintersect" (hasintersectRun k T (widenconst x) (widenconst y))) then
      return absBool
    return absConstBool false
  | .inference p, x, y => egalTfunc k T p x y
  | .partials p, x, y => egalTfunc k T p x y
  | .interConditionals p, x, y => egalTfunc k T p x y
  | .interMustAliases p, x, y => egalTfunc k T p x y

/-! ## `typeassert` -/

/-- `NamedTuple{names, T} where T<:NTuple{n, Any}` (`Compiler/src/tfuncs.jl:148-149`). -/
def namedTupleBound (k : Nat) (T : Types) (names : Val) (n : Nat) : CM Val := do
  let ops := subOps k T
  let tn ← T.typename namedTupleName
  let tv ← newTypevar "T" .bottom (.datatype tupleName (List.replicate n anyType))
  let w1 ← instantiateUnionall k T ops tn.wrapper names
  let body ← instantiateUnionall k T ops w1 tv
  typeUnionall k T ops tv body

/-- `instanceof_tfunc` (`Compiler/src/tfuncs.jl:101-165`): `(type, isexact, isconcrete,
istype)`. `troot` is the widened root (`troot = widenconst(troot)` at line 108). -/
def instanceofTfunc (k : Nat) (T : Types) (t : Abs) (astag : Bool) (troot : Val) :
    CM (Val × Bool × Bool × Bool) :=
  match k with
  | 0 => outOfBudget
  | k + 1 => do
    if let .const v := t then
      if v.isType then
        if (← liftO "valid_as_lattice" (validAsLattice k T v astag)) then
          return (v, true, ← isConcreteType T v, true)
      return (.bottom, true, false, false)
    let t := widenconst t
    if t == .bottom then return (.bottom, true, true, false)
    if t == typeofbottomType then return (.bottom, true, false, false)
    if !(← liftO "hasintersect" (hasintersectRun k T t typeType)) then
      return (.bottom, true, false, false)
    if t.isTypeegal then
      let tp := t.someTypeT
      if !(← liftO "valid_as_lattice" (validAsLattice k T tp astag)) then return (.bottom, true, false, false)
      return (tp, true, ← isConcreteType T tp, true)
    if t.isTypeeq then
      let tp := t.someTypeT
      if !(← liftO "valid_as_lattice" (validAsLattice k T tp astag)) then return (.bottom, true, false, false)
      let tp ← if troot.isUnionall then jlWidenDiagonal k T tp troot else pure tp
      return (tp, !tp.hasFreeTypevars, ← isConcreteType T tp, true)
    match t with
    | .unionall .. =>
      let t1 := t.unwrapUnionall
      let (t2, isexact0, isconcrete0, istype) ←
        instanceofTfunc k T (.ty t1) astag (← rewrapJ k T t troot)
      let mut tr ← rewrapJ k T t2 t
      let mut isexact := isexact0
      let mut isconcrete := isconcrete0
      if let .datatype nm ps := t2 then
        if nm != tupleName && !tr.hasFreeTypevars then
          let tn ← T.typename nm
          tr ← jlTypeIntersection k T tr tn.wrapper
          isconcrete := !(← isabstracttypeJ T t2)
          if tr == .bottom then isexact := true
        if nm == namedTupleName && t2.hasFreeTypevars then
          if let some names := ps.head? then
            if let some n := tupleValLen names then
              tr ← jlTypeIntersection k T tr (← namedTupleBound k T names n)
      return (tr, isexact, isconcrete, istype)
    | .union ta tb =>
      let (a, ea, ca, ia) ← instanceofTfunc k T (.ty (unwraptvUb ta)) astag troot
      let (b, eb, cb, ib) ← instanceofTfunc k T (.ty (unwraptvUb tb)) astag troot
      let isconcrete := ca && cb
      let istype := ia && ib
      if a == .bottom then return (b, eb, isconcrete, istype)
      if b == .bottom then return (a, ea, isconcrete, istype)
      return (← typeUnion k T (subOps k T) [a, b], false, isconcrete, istype)
    | _ => return (anyType, false, false, false)

/-- `typeassert_tfunc` (`Compiler/src/tfuncs.jl:947-951`). -/
def typeassertTfunc (fuel k : Nat) (T : Types) (F : FieldOps) (L : Lattice)
    (v t : Abs) : CM Abs := do
  let (t', _, _, _) ← instanceofTfunc k T t true (widenconst t)
  if t' == anyType then return v
  liftO "tmeet" (tmeet fuel k T F L v t')

/-- `typeassert_nothrow` (`Compiler/src/tfuncs.jl:954-963`). `none`: no answer. -/
def typeassertNothrow (fuel k : Nat) (T : Types) (L : Lattice) (v t : Abs) : Option Bool := do
  let first ← match t with
    | .ty tt =>
      if tt.isSomeType && !tt.hasFreeTypevars then sub fuel k T L v (.ty tt.someTypeT)
      else pure false
    | _ => pure false
  if first then return true
  match t with
  | .const tv => if tv.isType then sub fuel k T L v (.ty tv) else pure false
  | _ => pure false

/-! ## Field queries (`base/runtime_internals.jl`, `base/essentials.jl`) -/

/-- `datatype_fieldtypes` (`jl_get_fieldtypes`, `base/runtime_internals.jl:622`). -/
def datatypeFieldtypes (D : Decls) (s : Val) : CM (List Val) :=
  match s with
  | .datatype nm ps =>
    if nm == tupleName then pure ps
    else if nm == namedTupleName then
      match ps with
      | [_, .datatype tn tps] => if tn == tupleName then pure tps else throw "NamedTuple types"
      | _ => throw "NamedTuple field types are not a tuple type"
    else match D nm with
      | some d => liftO s!"field types of {nm}" (d.types ps)
      | none => throw s!"no declaration for {nm}"
  | _ => throw "datatype_fieldtypes of a non-DataType"

/-- `datatype_fieldcount` (`base/runtime_internals.jl:1376-1396`). -/
def datatypeFieldcount (D : Decls) (T : Types) : Val → CM (Option Nat)
  | t@(.datatype nm ps) => do
    if nm == namedTupleName then
      match ps with
      | names :: types :: _ =>
        if let some n := tupleValLen names then return some n
        match types with
        | .datatype tn tps =>
          if tn == tupleName then
            if (Val.datatype tn tps).isVaTuple then return none
            return some tps.length
          return none
        | _ => return none
      | _ => return none
    if (← isabstracttypeJ T t) then return none
    if nm == tupleName then
      if t.isVaTuple then return none
      return some ps.length
    match D nm with
    | some d => return some d.names.length
    | none => throw s!"no declaration for {nm}"
  | _ => return none

/-- `datatype_min_ninitialized` (`base/essentials.jl:617-643`). -/
def datatypeMinNinitialized (D : Decls) (T : Types) (t0 : Val) : CM Nat := do
  let t := t0.unwrapUnionall
  let .datatype nm ps := t | return 0
  if (← isabstracttypeJ T t) then return 0
  let mut tup : Option (List Val) := none
  if nm == namedTupleName then
    match ps with
    | names :: types :: _ =>
      if let some n := tupleValLen names then return n
      match types.unwrapUnionall with
      | .datatype tn tps => if tn == tupleName then tup := some tps else return 0
      | _ => return 0
    | _ => return 0
  else if nm == tupleName then tup := some ps
  match tup with
  | some tps =>
    let n := tps.length
    if n == 0 then return 0
    match tps.getLast? with
    | some (.vararg _ vn) =>
      match vn with
      | some (.long m) => return n - 1 + m.toNat
      | _ => return n - 1
    | _ => return n
  | none =>
    match D nm with
    | some d => return d.names.length - d.nUninitialized
    | none => throw s!"no declaration for {nm}"

/-- `isconst(t::Type, s::Int)` (`base/runtime_internals.jl:544-555`). -/
def isconstJ (D : Decls) (T : Types) (t : Val) (s : Int) : CM Bool := do
  match t.unwrapUnionall with
  | u@(.datatype nm _) =>
    if !(← ismutabletypeJ T u) then return true
    match D nm with
    | some d =>
      if !((1 : Int) ≤ s ∧ s ≤ (d.names.length : Int)) then return true
      return d.consts.getD (s.toNat - 1) false
    | none => throw s!"no declaration for {nm}"
  | _ => return false

/-- `isfieldatomic(t::Type, s::Int)` (`base/runtime_internals.jl:568-579`). -/
def isfieldatomicJ (D : Decls) (t : Val) (s : Int) : CM Bool := do
  match t.unwrapUnionall with
  | .datatype nm _ =>
    if nm == tupleName || nm == namedTupleName then return false
    match D nm with
    | some d =>
      if !((1 : Int) ≤ s ∧ s ≤ (d.names.length : Int)) then return false
      return d.atomics.getD (s.toNat - 1) false
    | none => throw s!"no declaration for {nm}"
  | _ => return false

/-- `fieldindex(T, name, false)` (`base/runtime_internals.jl:1326-1340`). -/
def fieldindexNothrow (D : Decls) (s : Val) (name : String) : CM Int := do
  return ((← liftO "field names" (fieldIndexOf D s.unwrapUnionall name)) : Int)

/-- `_getfield_fieldindex` (`Compiler/src/tfuncs.jl:1187-1196`). -/
def getfieldFieldindex (D : Decls) (s nv : Val) : CM (Option Int) :=
  match nv with
  | .symbol nm => do return some (← fieldindexNothrow D s nm)
  | .long i => pure (some i)
  | _ => pure none

/-- `isvatuple` (`base/runtime_internals.jl`). -/
def isvatupleJ (t : Val) : Bool := t.unwrapUnionall.isVaTuple

/-! ## `isdefined` -/

/-- `isdefined_nothrow` (`Compiler/src/tfuncs.jl:410-419`). -/
def isdefinedNothrow (fuel k : Nat) (T : Types) (L : Lattice) (x name : Abs) : Option Bool := do
  if isvarargAbs x || isvarargAbs name then return false
  if (← hasintersectRun k T (widenconst x) moduleType) then
    sub fuel k T L name (.ty symbolType)
  else
    if (← sub fuel k T L name (.ty symbolType)) then return true
    sub fuel k T L name (.ty intType)

/-- `isdefined(v, i)` on a compile-time constant, read in the compile-time heap `Hc`. -/
def constIsdefined (Hc : ValHeap) (v : Val) (i : Int) : CM Bool := do
  let slots ← liftO "field layout of the constant" (fieldSlots Hc v)
  if (1 : Int) ≤ i ∧ i ≤ (slots.length : Int) then return slotDefined slots[i.toNat - 1]?
  return false

/-- `isdefined_tfunc` (`Compiler/src/tfuncs.jl:424-485`), with the compile-time heap `Hc` for
`isdefined(arg1.val, idx)` on constants. -/
def isdefinedTfunc (fuel k : Nat) (D : Decls) (T : Types) (Hc : ValHeap) (F : FieldOps)
    (arg1 sym : Abs) : CM Abs :=
  match k with
  | 0 => outOfBudget
  | k + 1 => do
    let arg1 := match arg1 with
      | .mustAlias .. => widenmustalias arg1
      | _ => arg1
    let arg1t : Val := match arg1 with
      | .const v => typeOf v
      | a@(.ty t) => if isconstType t then typeOf (typeParameter t) else widenconst a
      | a => widenconst a
    let a1 := arg1t.unwrapUnionall
    match a1 with
    | .datatype nm aps =>
      if (← isabstracttypeJ T a1) then return absBool
      if a1 == moduleType then
        if !(← liftO "hasintersect" (hasintersectRun k T (widenconst sym) symbolType)) then
          return absBottom
        return absBool
      match sym with
      | .const val =>
        let idx? : Option Int ← match val with
          | .symbol s => some <$> fieldindexNothrow D a1 s
          | .long i => pure (some i)
          | _ => pure none
        let some idx := idx? | return absBottom
        if (1 : Int) ≤ idx then
          if idx ≤ ((← datatypeMinNinitialized D T a1) : Int) then return absConstBool true
        if nm == namedTupleName then
          if (← isConcreteType T a1) then return absConstBool false
          match aps.head? >>= tupleValLen with
          | some n => return absConstBool (decide ((1 : Int) ≤ idx ∧ idx ≤ (n : Int)))
          | none => return absBool
        if idx ≤ 0 then return absConstBool false
        if !a1.isVaTuple then
          let some fc ← datatypeFieldcount D T a1 | throw "fieldcount: indefinite field count"
          if idx > (fc : Int) then return absConstBool false
        match arg1 with
        | .const v =>
          let mut fold := !(← ismutabletypeJ T a1)
          if !fold then fold ← isconstJ D T a1 idx
          if fold then return absConstBool (← constIsdefined Hc v idx)
          return absBool
        | .partialStruct _ undefs fields =>
          if !(fields.getLast?.map isvarargAbs).getD false then
            match undefs.getD (idx.toNat - 1) none with
            | some b => return absConstBool (!b)
            | none => return absBool
          return absBool
        | _ =>
          if !a1.isVaTuple then
            let fts ← datatypeFieldtypes D a1
            let fieldT ← liftO "fieldtype index" (fts[idx.toNat - 1]?)
            if fieldT.isDatatype then
              if (← isBits k T fieldT) then return absConstBool true
          return absBool
      | _ =>
        if (← datatypeFieldcount D T a1) == some 0 then return absConstBool false
        return absBool
    | .union ua ub =>
      let ra ← isdefinedTfunc fuel k D T Hc F (.ty (← rewrapJ k T ua arg1t)) sym
      let rb ← isdefinedTfunc fuel k D T Hc F (.ty (← rewrapJ k T ub arg1t)) sym
      liftO "tmerge" (tmerge fuel k T F fallbackLattice ra rb)
    | _ => return absBool

/-! ## `getfield` -/

/-- `Const(x) ⊑ fld` in the fallback order. -/
def constSub (fuel k : Nat) (T : Types) (x : Val) (fld : Abs) : CM Bool :=
  liftO "⊑" (sub fuel k T fallbackLattice (.const x) fld)

/-- The field index of a built-in object type's field, from the declaration table. -/
def builtinFieldIndex (D : Decls) (tyName field : String) : CM Int :=
  fieldindexNothrow D (.datatype tyName []) field

/-- `is_relocatable_ptr_field` (`Compiler/src/tfuncs.jl:2905-2924`). -/
def isRelocatablePtrField (fuel k : Nat) (D : Decls) (T : Types) (ty fld : Abs) : CM Bool := do
  let t := widenconstSplit ty
  let hi (u : Val) : CM Bool := liftO "hasintersect" (hasintersectRun k T t u)
  let either (tyName field : String) : CM Bool := do
    if (← constSub fuel k T (.symbol field) fld) then return true
    constSub fuel k T (.long (← builtinFieldIndex D tyName field)) fld
  if (← hi (.datatype "Core.TypeName" [])) then
    if (← either "Core.TypeName" "constfields") then return true
    if (← either "Core.TypeName" "atomicfields") then return true
  if (← hi datatypeType) then
    if (← either "Core.DataType" "layout") then return true
  let mem ← T.typename "Core.GenericMemory"
  if (← hi mem.wrapper) then
    if (← either "Core.GenericMemory" "ptr") then return true
  let mref ← T.typename "Core.GenericMemoryRef"
  if (← hi mref.wrapper) then
    if (← either "Core.GenericMemoryRef" "ptr_or_offset") then return true
  return false

/-- `_getfield_tfunc_const` (`Compiler/src/tfuncs.jl:1198-1215`); `none` is Julia's `nothing`.
Fields of type objects (`DataType`'s `types`/`super`) are not represented: a model error. -/
def getfieldTfuncConst (fuel k : Nat) (D : Decls) (T : Types) (Hc : ValHeap) (sv nv : Val) :
    CM (Option Abs) := do
  let some idx ← getfieldFieldindex D (typeOf sv) nv | return some absBottom
  if (← isRelocatablePtrField fuel k D T (.const sv) (.const nv)) then return none
  if sv.isDatatype then
    let typesIdx ← builtinFieldIndex D "Core.DataType" "types"
    let superIdx ← builtinFieldIndex D "Core.DataType" "super"
    if idx == typesIdx || idx == superIdx then
      -- `isdefined(sv, nv)` and `getfield(sv, nv)` read the `DataType` object
      throw "fields of DataType objects are not modelled"
  if typeOf sv == moduleType then return none
  if (← isconstJ D T (typeOf sv) idx) then
    -- `isdefined(sv, nv)` / `getfield(sv, nv)` on the constant
    if sv.isType then throw "fields of type objects are not modelled"
    let slots ← liftO "field layout of the constant" (fieldSlots Hc sv)
    if (1 : Int) ≤ idx ∧ idx ≤ (slots.length : Int) then
      match slots[idx.toNat - 1]? with
      | some (some x) => return some (.const x)
      | _ => return some absBottom
    return some absBottom
  return none

/-- `_getfield_tfunc(::JLTypeLattice, ...)` (`Compiler/src/tfuncs.jl:1286-1405`) on a type
`s00`. `getfield(sv, :super)` is the modelled supertype (`superOf`; deferred instantiations
are not modelled); `Const(sv.name)` needs a `TypeName` object and is a model error; every
`Bottom` result of the source is mirrored. -/
def getfieldTfuncJL (fuel k : Nat) (D : Decls) (T : Types) (Hc : ValHeap) (F : FieldOps)
    (s00 : Val) (name : Abs) (setfield : Bool) : CM Abs :=
  match k with
  | 0 => outOfBudget
  | k + 1 => do
    let s := s00.unwrapUnionall
    if let .union sa sb := s then
      let ra ← getfieldTfuncJL fuel k D T Hc F (← rewrapJ k T sa s00) name setfield
      let rb ← getfieldTfuncJL fuel k D T Hc F (← rewrapJ k T sb s00) name setfield
      return ← liftO "tmerge" (tmerge fuel k T F fallbackLattice ra rb)
    let mut s := s
    if s.isSomeType then
      let sv := s.someTypeT
      if isconstType s then
        if let .const nv := name then
          match (← getfieldTfuncConst fuel k D T Hc sv nv) with
          | some r => return r
          | none => pure ()
        s := typeOf sv
      else
        if sv.isDatatype && (match name with | .const (.symbol "super") => true | _ => false) then
          -- `isdefined(sv, :super)` (never deferred in this model) and `getfield(sv, :super)`
          let svsuper ← superOf k T (subOps k T) sv
          if !svsuper.hasFreeTypevars then return .ty (← typeOfType k T svsuper)
        if isTypeDataType sv then
          if let .const nvv := name then
            match (← getfieldFieldindex D datatypeType nvv) with
            | none => return absBottom
            | some nv =>
              if nv == (← builtinFieldIndex D "Core.DataType" "name") then
                throw "TypeName objects are not modelled"
              let rt0 ← getfieldTfuncJL fuel k D T Hc F datatypeType name setfield
              let ru ← getfieldTfuncJL fuel k D T Hc F unionallType name setfield
              let rt ← liftO "tmerge" (tmerge fuel k T F fallbackLattice rt0 ru)
              let rn ← getfieldTfuncJL fuel k D T Hc F uniontypeType name setfield
              return ← liftO "tmerge" (tmerge fuel k T F fallbackLattice rt rn)
    let .datatype snm sps := s | return absAny
    if (← isabstracttypeJ T s) then return absAny
    let wname := widenconst name
    if (← liftO "<:" (subtypeRun k T s anytupleType)) then
      if !(← liftO "hasintersect" (hasintersectRun k T wname intType)) then return absBottom
    if (← liftO "<:" (subtypeRun k T s moduleType)) then
      if setfield then return absBottom
      if !(← liftO "hasintersect" (hasintersectRun k T wname symbolType)) then return absBottom
      return absAny
    if snm == namedTupleName && !(← isConcreteType T s) then
      let mut name := name
      match name with
      | .const (.symbol sym) =>
        match sps.head? with
        | some names =>
          if (tupleValLen names).isSome then
            name := .const (.long ((← fieldindexNothrow D s sym) : Int))
          else name := .ty intType
        | none => name := .ty intType
      | _ =>
        if (← constSubTy fuel k T symbolType name) then name := .ty intType
      let ts0 := unwraptvUb (sps.getD 1 anyType)
      let ts ← rewrapJ k T ts0 s00
      if !(← liftO "<:" (subtypeRun k T ts anytupleType)) then return absAny
      return ← getfieldTfuncJL fuel k D T Hc F ts name setfield
    let ftypes ← datatypeFieldtypes D s
    let nf := ftypes.length
    if !(← hasConcreteSubtype k T s) || nf == 0 then return absBottom
    if let .conditional .. := name then return absBottom
    let mut fld : Int := 0
    match name with
    | .const nv =>
      match (← getfieldFieldindex D s nv) with
      | some f => fld := f
      | none => return absBottom
    | _ =>
      let n := widenconst name
      if !(← liftO "<:" (subtypeRun k T intType n)) then
        if !(← liftO "<:" (subtypeRun k T symbolType n)) then return absBottom
      if nf == 1 then fld := 1
      else
          let mut t : Abs := absBottom
          for i in [1:nf+1] do
            let ft := unwrapvaV (ftypes.getD (i - 1) anyType)
            if !(← liftO "valid_as_lattice" (validAsLattice k T ft true)) then continue
            if setfield then
              if (← isconstJ D T s (i : Int)) then continue
            t ← liftO "tmerge" (tmerge fuel k T F fallbackLattice t (.ty (← rewrapJ k T ft s00)))
            if t == absAny then break
          return t
    let isTup ← liftO "<:" (subtypeRun k T s anytupleType)
    let lastVa := (ftypes.getLast?.map Val.isVararg).getD false
    let mut R : Val := anyType
    if isTup && fld ≥ (nf : Int) && lastVa then
      R := unwrapvaV (ftypes.getD (nf - 1) anyType)
    else
      if fld < 1 || fld > (nf : Int) then return absBottom
      if setfield then
        if (← isconstJ D T s fld) then return absBottom
      R := ftypes.getD (fld.toNat - 1) anyType
      if !(← liftO "valid_as_lattice" (validAsLattice k T R true)) then return absBottom
      if sps.isEmpty then return .ty R
    return .ty (← rewrapJ k T R s00)
where
  /-- `Symbol ⊑ name` in the fallback order. -/
  constSubTy (fuel k : Nat) (T : Types) (x : Val) (name : Abs) : CM Bool :=
    liftO "⊑" (sub fuel k T fallbackLattice (.ty x) name)

/-- `_getfield_tfunc` over the layer stack (`Compiler/src/tfuncs.jl:1217-1284`). -/
def getfieldTfuncL (fuel k : Nat) (D : Decls) (T : Types) (Hc : ValHeap) (F : FieldOps) :
    Lattice → Abs → Abs → Bool → CM Abs
  | .inference p, s00, name, sf =>
    let s00 := match s00 with
      | .limited .. => .ty (widenconst s00)
      | s => s
    getfieldTfuncL fuel k D T Hc F p s00 name sf
  | .conditionals p, s00, name, sf | .interConditionals p, s00, name, sf =>
    match s00 with
    | .conditional .. | .interConditional .. => pure absBottom
    | _ => getfieldTfuncL fuel k D T Hc F p s00 name sf
  | .mustAliases p, s00, name, sf | .interMustAliases p, s00, name, sf =>
    getfieldTfuncL fuel k D T Hc F p (widenmustalias s00) (widenmustalias name) sf
  | .partials p, s00, name, sf => do
    match s00 with
    | .partialStruct typ _ fields =>
      let sty := typ.unwrapUnionall
      if let .const nv := name then
        match (← getfieldFieldindex D sty nv) with
        | some nvI =>
          if nvI < 1 then return absBottom
          if nvI ≤ (fields.length : Int) then
            if sf then
              if (← isconstJ D T sty nvI) then return absBottom
            return unwrapvaAbs (fields.getD (nvI.toNat - 1) absBottom)
        | none => pure ()
      getfieldTfuncL fuel k D T Hc F p (.ty typ) name sf
    | .partialTask _ => getfieldTfuncL fuel k D T Hc F p (.ty taskType) name sf
    | _ => getfieldTfuncL fuel k D T Hc F p s00 name sf
  | .consts p, s00, name, sf => do
    match s00 with
    | .const sv =>
      if let .const nv := name then
        if typeOf sv == moduleType then
          if sf then return absBottom
          if nv.isSymbol then return absAny
          return absBottom
        match (← getfieldTfuncConst fuel k D T Hc sv nv) with
        | some r => return r
        | none => pure ()
      getfieldTfuncL fuel k D T Hc F p (.ty (widenconst s00)) name sf
    | _ => getfieldTfuncL fuel k D T Hc F p s00 name sf
  | .jlType, s00, name, sf =>
    match s00 with
    | .ty t => getfieldTfuncJL fuel k D T Hc F t name sf
    | _ => pure absAny

/-- `getfield_tfunc(𝕃, s00, name)` (`Compiler/src/tfuncs.jl:1183-1185`). -/
def getfieldTfunc (fuel k : Nat) (D : Decls) (T : Types) (Hc : ValHeap) (F : FieldOps)
    (L : Lattice) (s00 name : Abs) : CM Abs :=
  getfieldTfuncL fuel k D T Hc F L s00 name false

/-- `getfield_nothrow(𝕃, s00, name, boundscheck=true)` (`Compiler/src/tfuncs.jl:1092-1167`), the
2-argument form (`getfield_boundscheck` is `:on`, `Compiler/src/tfuncs.jl:1045-1069`). -/
def getfieldNothrow (fuel k : Nat) (D : Decls) (T : Types) (Hc : ValHeap) (F : FieldOps)
    (L : Lattice) (s00 name : Abs) : CM Bool :=
  match k with
  | 0 => outOfBudget
  | k + 1 => do
    if isvarargAbs name then return false
    let .const nval := name | return false
    let isPS := match s00 with | .partialStruct .. => true | _ => false
    let isC := match s00 with | .const _ => true | _ => false
    let isCT := match s00 with | .ty t => isconstType t | _ => false
    if isC || isCT || isPS then
      let ismod := match s00 with
        | .const sv => typeOf sv == moduleType
        | .partialStruct .. => false
        | _ => typeOf (typeParameter (widenconst s00)) == moduleType
      if !nval.isSymbol then
        if ismod then return false
        if !nval.isLong then return false
      let r ← isdefinedTfunc fuel k D T Hc F s00 name
      return r == absConstBool true
    let s0 := widenconstSplit s00
    let mut s := s0.unwrapUnionall
    if let .union sa sb := s then
      if !(← getfieldNothrow fuel k D T Hc F L (.ty (← rewrapJ k T sa (widenconst s00))) name) then
        return false
      return ← getfieldNothrow fuel k D T Hc F L (.ty (← rewrapJ k T sb (widenconst s00))) name
    let mut s0 := s0
    if s.isTypeegal && isTypeDataType s.someTypeT then
      s := datatypeType
      s0 := datatypeType
    if s.isDatatype then
      if (← isabstracttypeJ T s) then return false
      let some field ← tryComputeFieldidx D T s nval | return false
      if (← isfieldatomicJ D s field) then return false
      if field ≤ ((← datatypeMinNinitialized D T s) : Int) then return true
      if !s.isVaTuple then
        let fts ← datatypeFieldtypes D s
        let ft ← liftO "fieldtype index" (fts[field.toNat - 1]?)
        let ft ← if s0.isUnionall then rewrapJ k T ft s0 else pure ft
        if ft.isDatatype then
          if (← isBits k T ft) then return true
    return false
where
  /-- `try_compute_fieldidx` (`Compiler/src/tfuncs.jl:1028-1043`). -/
  tryComputeFieldidx (D : Decls) (T : Types) (s field : Val) : CM (Option Int) := do
    match field with
    | .symbol nm =>
      let f ← fieldindexNothrow D s nm
      if f == 0 then return none
      return some f
    | .long i =>
      let some maxf ← datatypeFieldcount D T s.unwrapUnionall | return none
      if (1 : Int) ≤ i ∧ i ≤ (maxf : Int) then return some i
      return none
    | _ => return none

/-! ## `getfield` / `isdefined` effects -/

/-- `_is_immutable_type` (`Compiler/src/typeutils.jl:463-469`). -/
def isImmutableType (T : Types) : Val → CM Bool
  | .union a b => do
    if !(← isImmutableType T a) then return false
    isImmutableType T b
  | ty => do
    if ty.isSomeType then return false
    if (← isabstracttypeJ T ty) then return false
    return !(← ismutabletypeJ T ty)

/-- `is_immutable_argtype` (`Compiler/src/typeutils.jl:461-462`). -/
def isImmutableArgtype (T : Types) (a : Abs) : CM Bool :=
  isImmutableType T (widenconstSplit (ignorelimited a)).unwrapUnionall

/-- `ismutationfree` (`base/runtime_internals.jl:1003-1015`). -/
def ismutationfreeJ (D : Decls) (T : Types) (k : Nat) (t : Val) : CM Bool :=
  match k with
  | 0 => outOfBudget
  | k + 1 =>
    match t.unwrapUnionall with
    | .datatype nm _ => do
      if nm == tupleName || nm == namedTupleName then throw s!"mutation-free flag of {nm}"
      match D nm with
      | some d => pure d.mutationFree
      | none => throw s!"no declaration for {nm}"
    | u@(.typeeq _) | u@(.typeegal _) =>
      let p := u.someTypeT
      if p.isType then ismutationfreeJ D T k (typeOf p) else pure false
    | .union a b => do
      if !(← ismutationfreeJ D T k a) then return false
      ismutationfreeJ D T k b
    | _ => pure false

/-- `is_mutation_free_argtype` (`Compiler/src/typeutils.jl:481-483`). -/
def isMutationFreeArgtype (D : Decls) (T : Types) (k : Nat) (a : Abs) : CM Bool :=
  ismutationfreeJ D T k (widenconstSplit (ignorelimited a))

/-- `is_const_field_argtype` (`Compiler/src/tfuncs.jl:2927-2933`). -/
def isConstFieldArgtype (D : Decls) (T : Types) (obj name : Abs) : CM Bool := do
  let .const nv := name | return false
  let objt := widenconst (ignorelimited obj)
  if !objt.isDatatype then return false
  if (← isabstracttypeJ T objt) then return false
  if objt == moduleType then return false
  match (← getfieldFieldindex D objt nv) with
  | some f => isconstJ D T objt f
  | none => return false

/-- The `consistent` bit of `getfield_effects` for two non-`Vararg` arguments
(`Compiler/src/tfuncs.jl:2935-2987`): `true` is `ALWAYS_TRUE`. -/
def getfieldConsistent (fuel k : Nat) (D : Decls) (T : Types) (obj name : Abs) : CM Bool := do
  if isvarargAbs obj then return false
  if (← isRelocatablePtrField fuel k D T obj name) then return false
  if (← isImmutableArgtype T obj) then return true
  if (← isMutationFreeArgtype D T k obj) then return true
  isConstFieldArgtype D T obj name

/-- The `consistent` bit of `isdefined_effects` for two arguments
(`Compiler/src/tfuncs.jl:2879-2903`); `builtin_effects` returns `EFFECTS_THROWS` first when the
return type is `Union{}` (`Compiler/src/tfuncs.jl:3089`), which is the caller's concern. -/
def isdefinedConsistent (fuel k : Nat) (D : Decls) (T : Types) (Hc : ValHeap) (F : FieldOps)
    (wobj sym : Abs) : CM Bool := do
  let wobj := unwrapvaAbs wobj
  let sym := unwrapvaAbs sym
  if (← isImmutableArgtype T wobj) then return true
  match (← isdefinedTfunc fuel k D T Hc F wobj sym) with
  | .const _ => return true
  | _ => return false

/-! ## `apply_type` -/

/-- The variables of the nested `UnionAll`s of a type, outermost first. -/
def uaVarList : Val → List Val
  | .unionall id nm lb ub body => .typevar id nm lb ub :: uaVarList body
  | _ => []

/-- `apply_type_` for a `UnionAll` head (`src/jltypes.c:1595-1650`), the generic loop of
`jl_apply_type`. The `n > 1` wrapper fast path (`:1596-1603`, `inst_datatype_env`) instantiates
the same parameters into the same wrapper and is modelled by the loop. A Julia exception is
`.error`; a failure of the instantiation model (including `check_datatype_parameters`
errors, which the model reports as strings) is a `CM` error. -/
def applyTypeUnionall (n : Nat) (T : Types) (head : Val) (ps : List Val) :
    CM (Except RtErr Val) := do
  let ops := subOps n T
  let mut tc := head
  let mut tc0 := head
  for pi in ps do
    if !tc0.isUnionall then return .error .errorException
    tc0 := tc0.uaBody
    if !tc.isUnionall then continue
    let v := tc.uaVar
    if !v.tvLb.hasFreeTypevars && !v.tvUb.hasFreeTypevars then
      if !(← withinTypevar ops pi v.tvLb v.tvUb) then
        let iswrapper ← match tc.unwrapUnionall with
          | .datatype nm _ => do
            let tn ← T.typename nm
            pure (wrapperChainContains tn.wrapper tc)
          | _ => pure false
        if !iswrapper then return .error .typeError
    tc ← instantiateUnionall n T ops tc pi
  return .ok tc
where
  /-- `temp == tc` for some `temp` along the wrapper's `UnionAll` chain. -/
  wrapperChainContains (w tc : Val) : Bool :=
    match w with
    | .unionall _ _ _ _ body => w == tc || wrapperChainContains body tc
    | _ => false

/-- `rename_unionall` (`base/essentials.jl:574-582`): fresh variables for every enclosing
`UnionAll`; `body{nv}` is `jl_instantiate_unionall`. -/
def renameUnionallJ (k : Nat) (T : Types) : Val → CM Val
  | .unionall id nm lb ub body => do
    let ops := subOps k T
    let inner ← renameUnionallJ k T body
    let b ← typeUnionall k T ops (.typevar id nm lb ub) inner
    let nv ← newTypevar nm lb ub
    if !b.isUnionall then throw "rename_unionall: body{nv} on a non-UnionAll"
    let applied ← instantiateUnionall k T ops b nv
    typeUnionall k T ops nv applied
  | u => pure u

/-- `jl_wrap_vararg` with `check=1, nothrow=0` (`src/jltypes.c:3313-3365`).
The validation and normalization follow `wrapVararg`, with Julia exceptions carried as
`RtErr` through `applyTypeM`. `jl_errorf` constructs `ErrorException`
(`src/rtutils.c:74-81`); failed metadata queries and exhausted budgets remain `CM` errors. -/
def wrapVarargM (n : Nat) (T : Types) (ops : Ops) (t N : Option Val) :
    CM (Except RtErr Val) :=
  match n with
  | 0 => outOfBudget
  | n + 1 => do
    if let some nv := N then
      if nv.isTypevar || nv.unwrapUnionall.isUnion then
        pure ()
      else if !nv.isLong then return .error .typeError
      else if let .long k := nv then
        if k < 0 then return .error .errorException
    let mut t := t
    if let some tv := t then
      if !(← validTypeParam n T tv) then return .error .typeError
      let mut x ← normalizeUnionalls n T ops tv
      if let some tw ← extractWrapper n T x then
        if x != tw && !x.hasFreeTypevars then
          if ← ops.typesEqual x tw then x := tw
      t := some x
    return .ok (.vararg t N)

/-- `jl_f_apply_type` (`src/builtins.c:2052-2117`) on the `Val` model, from the existing
instantiation primitives: `jl_apply_tuple_type_v` is `instDatatypeInner` on `Tuple`,
`jl_type_union` is `typeUnion`, `jl_wrap_Type` is `wrapType`, `jl_wrap_TypeEgal` is
`wrapTypeEgal`, `jl_wrap_vararg` is the typed-error adapter `wrapVarargM`, and `jl_apply_type`
is `applyTypeUnionall`. `head` is `args[0]`, `ps` the parameters. -/
def applyTypeM (n : Nat) (T : Types) (head : Val) (ps : List Val) : CM (Except RtErr Val) := do
  let ops := subOps n T
  if head == anytupleType then
    let np := ps.length
    let mut i := 0
    for pi in ps do
      i := i + 1
      if pi.isVararg then
        if i != np then return .error .typeError
      else if !(← validTypeParam n T pi) then return .error .typeError
    match (← instDatatypeInner n T ops tupleName ps true 0) with
    | some r => return .ok r
    | none => throw "unreachable: NULL with nothrow 0"
  if head == uniontypeType then return .ok (← typeUnion n T ops ps)
  if head == typeeqType then
    let [pi] := ps | return .error .argumentError
    if !(← validTypeParam n T pi) then return .error .typeError
    return .ok (← wrapType n T ops pi)
  if head == typeegalType then
    let [pi] := ps | return .error .argumentError
    if !pi.isType || pi.hasFreeTypevars then return .error .typeError
    return .ok (← wrapTypeEgal pi)
  if let .vararg vT vN := head then
    match vT, vN with
    | none, _ =>
      match ps with
      | [t] => return ← wrapVarargM n T ops (some t) none
      | [t, m] => return ← wrapVarargM n T ops (some t) (some m)
      | _ => return .error .argumentError
    | some t, none =>
      match ps with
      | [m] => return ← wrapVarargM n T ops (some t) (some m)
      | _ => return .error .argumentError
    | some _, some _ => return .error .typeError
  if head.isUnionall then
    for pi in ps do
      if !(← validTypeParam n T pi) then return .error .typeError
    return ← applyTypeUnionall n T head ps
  return .error .typeError

/-- `apply_type(head, ps...)` at runtime (`jl_f_apply_type`), run with a fresh-`TypeVar`
counter above every id in its inputs (`runFresh`). Model failures are `RtErr.model`. -/
def applyTypeRun (n : Nat) (T : Types) (head : Val) (ps : List Val) : Except RtErr Val :=
  match runFresh T (head :: ps) (applyTypeM n T head ps) with
  | some r => r
  | none => .error (.model "apply_type: instantiation model failed")

/-- `valid_typeof_tparam` (`Compiler/src/typeutils.jl:83-98`). -/
def validTypeofTparam (k : Nat) (T : Types) (t : Val) : CM Bool :=
  match k with
  | 0 => outOfBudget
  | k + 1 => do
    if t == symbolType || t == moduleType then return true
    if (← isBits k T t) then return true
    if !(← isConcreteType T t) then return false
    let mut t := t
    if t.name? == some namedTupleName then
      match t.params with
      | [_, p2@(.datatype _ _)] => t := p2
      | _ => throw "NamedTuple parameter 2 is not a DataType"
    if t.name? == some tupleName then
      for p in t.params do
        if !(← validTypeofTparam k T p) then return false
      return true
    return false

/-- `valid_tparam` (`Compiler/src/typeutils.jl:101`). -/
def validTparam (k : Nat) (T : Types) (x : Val) : CM Bool := validTypeofTparam k T (typeOf x)

/-- `valid_tparam_type` (`Compiler/src/tfuncs.jl:1839-1843`); other arguments have no method. -/
def validTparamType (k : Nat) (T : Types) : Val → CM Bool
  | t@(.datatype _ _) => validTypeofTparam k T t
  | .typeeq _ | .typeegal _ => pure true
  | .union a b => do
    if !(← validTparamType k T a) then return false
    validTparamType k T b
  | .unionall _ _ _ _ body => validTparamType k T body
  | _ => throw "valid_tparam_type: no method"

/-- `maybe_singleton_const` (`Compiler/src/utilities.jl:229-236`). -/
def maybeSingletonConst (T : Types) (t : Abs) : Abs :=
  match t with
  | .ty dt =>
    match singletonInstance T dt with
    | some inst => if dt.isDatatype then .const inst else t
    | none => if isconstType dt then .const (typeParameter dt) else t
  | _ => t

/-- `typeeq_apply_type_tfunc` (`Compiler/src/tfuncs.jl:1861-1887`). -/
def typeeqApplyTypeTfunc (fuel k : Nat) (T : Types) (L : Lattice) (argtypes : List Abs) :
    CM Abs := do
  let [_, a2] := argtypes | return absBottom
  let ai := maybeSingletonConst T (widenslotwrapper a2)
  match ai with
  | .const v =>
    let mut ok := v.isType || v.isTypevar
    if !ok then ok ← validTparam k T v
    if !ok then return absBottom
    return .const (← wrapType k T (subOps k T) v)
  | .ty a@(.typeeq _) => return .ty (← typeOfType k T a)
  | .partialTypeVar tv lbc ubc =>
    if !(lbc && ubc) then return .ty typeeqType
    return .ty (← typeOfType k T (← typeOfType k T tv))
  | _ =>
    let a := widenconst ai
    if (← liftO "⊑" (sub fuel k T L (.ty a) (.ty anytypeType))) then return .ty typeeqType
    if (← liftO "⊑" (sub fuel k T L (.ty a) (.ty tvarType))) then return .ty typeeqType
    if a.isType then
      if (← validTparamType k T a) then return .ty typeeqType
      if (← isConcreteType T a) then return absBottom
    return .ty typeeqType

/-- `typeegal_apply_type_tfunc` (`Compiler/src/tfuncs.jl:1901-1910`). -/
def typeegalApplyTypeTfunc (argtypes : List Abs) : CM Abs := do
  let [_, a2] := argtypes | return absBottom
  match widenslotwrapper a2 with
  | .const v =>
    if !(v.isType && !v.hasFreeTypevars) then return absBottom
    return .const (← wrapTypeEgal v)
  | _ => return .ty typeegalType

/-- `singleton_type` (`Compiler/src/utilities.jl:217-227`). -/
def singletonTypeOf (T : Types) (ft : Abs) : Option Val :=
  match widenslotwrapper ft with
  | .const v => some v
  | .ty t => if isconstType t then some (typeParameter t) else singletonInstance T t
  | _ => none

/-- `apply_type_arg_value` (`Compiler/src/tfuncs.jl:2067-2077`). -/
def applyTypeArgValue (T : Types) (t : Abs) : Option Val := do
  let val ← match t with
    | .const v => some v
    | .ty tt => if tt.isSomeType then some tt.someTypeT else singletonTypeOf T t
    | _ => singletonTypeOf T t
  if val.isType || val.isVararg then some val else none

/-- `partial_typeofvararg_value` (`Compiler/src/tfuncs.jl:2079-2102`). `Core.apply_type` is the
runtime `applyTypeM` on the bare `Vararg`; its Julia exceptions are caught (`nothing`), model
failures make no claim. -/
def partialTypeofvarargValue (k : Nat) (T : Types) (t : Abs) : CM (Option Val) := do
  let .partialStruct typ undefs fields := t | return none
  if typ != varargType then return none
  if fields.length < 1 then return none
  let u1 ← liftO "BoundsError: undefs[1]" undefs[0]?
  if u1 != some false then return none
  let some tT := applyTypeArgValue T (fields.getD 0 absBottom) | return none
  if !tT.isType then return none
  if fields.length ≥ 2 && undefs[1]? == some (some false) then
    let .const nv := fields.getD 1 absBottom | return none
    if !nv.isLong then return none
    return ← catchJl (applyTypeM k T (.vararg none none) [tT, nv])
  if !(undefs.length ≥ 2 && undefs[1]? == some (some true)) then return none
  catchJl (applyTypeM k T (.vararg none none) [tT])
where
  catchJl (m : CM (Except RtErr Val)) : CM (Option Val) := do
    match (← m) with
    | .ok r => return some r
    | .error (.model msg) => throw msg
    | .error _ => return none

/-- `has_extended_unionsplit` (`Compiler/src/abstractlattice.jl:293-295`). -/
def hasExtendedUnionsplit : Lattice → Bool
  | .mustAliases _ | .interMustAliases _ => true
  | .jlType => false
  | .consts p | .partials p | .conditionals p | .interConditionals p | .inference p =>
    hasExtendedUnionsplit p

/-- The `(slot, ssadef, fldidx)` of a `MustAlias`. -/
def mustAliasKey : Abs → Option (Nat × Nat × Nat)
  | .mustAlias s d f _ _ => some (s, d, f)
  | _ => none

/-- `compute_alias_groups(na, nothing, argtypes)` (`Compiler/src/typeutils.jl:196-211`) with
`any_alias_candidate` (`:216-241`) and `merge_mustalias_groups!` (`:261-283`); positions are
0-based. -/
def computeAliasGroups (argtypes : List Abs) : Option (Array Nat) := Id.run do
  let na := argtypes.length
  if (argtypes.filter fun a => (mustAliasKey a).isSome).length < 2 then return none
  let mut groups : Array Nat := Array.range na
  for i in [0:na] do
    if groups[i]! != i then continue
    let some ki := mustAliasKey (argtypes.getD i absBottom) | continue
    for j in [0:i] do
      if groups[j]! != j then continue
      let some kj := mustAliasKey (argtypes.getD j absBottom) | continue
      if ki == kj then
        for kk in [i:na] do
          if groups[kk]! == i then groups := groups.set! kk j
        break
  return some groups

/-- `unionsplitcost(𝕃, argtypes)` (`Compiler/src/typeutils.jl:291-316`) without `fargs`.
`checked_smul_int` overflow returns `typemax(Int)`; unbounded `Nat` products give the same
answers to `1 < cost ≤ max_union_splitting`. -/
def unionsplitcostTf (L : Lattice) (argtypes : List Abs) : Nat := Id.run do
  let groups := computeAliasGroups argtypes
  let mut nu := 1
  let mut mx := 2
  for i in [0:argtypes.length] do
    if let some g := groups then
      if g[i]! != i then continue
    let ti := argtypes.getD i absBottom
    let tiT : Option Val :=
      if hasExtendedUnionsplit L && !isvarargAbs ti then some (widenconstSplit ti)
      else match ti with
        | .ty t => some t
        | _ => none
    if let some u@(.union _ _) := tiT then
      let mut nti := unionlen u
      if nti > mx then
        let tmp := mx
        mx := nti
        nti := tmp
      nu := nu * nti
  return nu

/-- `_switchtupleunion(𝕃, t, i, tunion, nothing, groups)` (`Compiler/src/typeutils.jl:333-392`)
from position `i` (1-based, counting down); the split argument vectors in Julia's order. -/
def switchtupleunionGo (L : Lattice) (groups : Option (Array Nat)) :
    Nat → Array Abs → List (Array Abs)
  | 0, t => [t]
  | i + 1, t =>
    let isFollower := match groups with
      | some g => g[i]! != i
      | none => false
    if isFollower then switchtupleunionGo L groups i t
    else
      let followers : List Nat := match groups with
        | some g => (List.range t.size).filter fun j => g[j]! == i
        | none => []
      let ti := t[i]!
      let choices : Option (List Val) := match ti with
        | .ty u@(.union _ _) => some (uniontypes u)
        | .const _ => none
        | _ =>
          if hasExtendedUnionsplit L && !isvarargAbs ti then
            match widenconst ti with
            | w@(.union _ _) => some (uniontypes w)
            | _ => none
          else none
      match choices with
      | some tys => tys.flatMap fun ty =>
          let t' := followers.foldl (fun acc j => acc.set! j (.ty ty)) (t.set! i (.ty ty))
          switchtupleunionGo L groups i t'
      | none => switchtupleunionGo L groups i t

/-- `switchtupleunion(𝕃, argtypes)` (`Compiler/src/typeutils.jl:326-331`). -/
def switchtupleunionTf (L : Lattice) (argtypes : List Abs) : List (List Abs) :=
  (switchtupleunionGo L (computeAliasGroups argtypes) argtypes.length argtypes.toArray).map
    (·.toList)

/-- `_apply_type_tfunc` (`Compiler/src/tfuncs.jl:2104-2298`). The inner
`apply_type(headtype, tparams...)` call is the runtime `applyTypeM`; its Julia exceptions take
the `catch` path, model failures make no claim. -/
def applyTypeTfuncInner (k : Nat) (T : Types) (headtype : Val) (argtypes : List Abs) :
    CM Abs := do
  let ops := subOps k T
  let largs := argtypes.length
  let istuple := headtype == anytupleType
  if !istuple && !headtype.isUnionall && !headtype.isVararg then return absBottom
  let uw := headtype.unwrapUnionall
  let mut uncertain := false
  let mut canconst := true
  let mut anyeq := false
  let mut tparams : Array Val := #[]
  let mut outervars : Array Val := #[]
  let mut outerStart : Int := 0
  for v in uaVarList headtype do
    outerStart := outerStart + 1
    if outerStart > ((largs : Int) - 1) then outervars := outervars.push v
  if ((largs : Int) - 1) > outerStart && headtype.isUnionall then return absBottom
  outerStart := outerStart - (largs : Int) + 2
  let mut varnamectr := 1
  let mut ua := headtype
  let mut i := 2
  for a in argtypes.drop 1 do
    let ai0 := widenslotwrapper a
    let mut handled := true
    match ai0 with
    | .ty (.typeegal p) => tparams := tparams.push p
    | .ty (.typeeq p) =>
      canconst := canconst && !p.hasFreeTypevars
      anyeq := true
      tparams := tparams.push p
    | _ =>
      handled := false
      if istuple then
        match (← partialTypeofvarargValue k T ai0) with
        | some pva =>
          anyeq := true
          tparams := tparams.push pva
          handled := true
        | none => pure ()
      if let .const v := ai0 then
        let mut ok := v.isType || v.isTypevar
        if !ok then ok ← validTparam k T v
        if !ok then ok := istuple && v.isVararg
        if ok then
          tparams := tparams.push v
          handled := true
      if let .partialTypeVar tv _ _ := ai0 then
        canconst := false
        tparams := tparams.push tv
        handled := true
    if !handled then
      let w := widenconst ai0
      if (← liftO "<:" (subtypeRun k T w tvarType)) then
        if w != .bottom then
          return if headtype.isVararg then .ty varargType else .ty typeType
      uncertain := true
      let mut aiT : Val := match ai0 with
        | .ty t => t
        | _ => anyType
      let isTyElem := match ai0 with
        | .ty _ => true
        | _ => false
      let mut unw : Val := aiT.unwrapUnionall
      let mut isT := isTyElem && unw.isSomeType
      let mut ub : Val := anyType
      if isT then ub ← rewrapJ k T unw.someTypeT aiT
      if !istuple && isTyElem && (uaVarList aiT).length > 3 then
        if isT then
          ub := unw.someTypeT.unwrapUnionall
          if let .datatype unm _ := ub then
            ub := (← T.typename unm).wrapper
            unw ← typeOfType k T ub.unwrapUnionall
            aiT ← rewrapJ k T unw ub
          else
            isT := false
            aiT := anyType
            unw := anyType
            ub := anyType
        else
          isT := false
          aiT := anyType
          unw := anyType
          ub := anyType
      else if !isT then
        let aiW := widenconst ai0
        if aiW.isType then
          if (← liftO "<:" (subtypeRun k T aiW typeType)) then
            let (t, _, _, _) ← instanceofTfunc k T ai0 false aiW
            ub := t
          else ub := anyType
        else ub := anyType
      if istuple then
        if i == largs && ub == anyType then ub := .vararg none none
        tparams := tparams.push ub
      else if isT then
        if (uaVarList aiT).any (fun v => outervars.contains v) then
          aiT ← renameUnionallJ k T aiT
          unw := aiT.unwrapUnionall
        tparams := tparams.push unw.someTypeT
        for v in uaVarList aiT do outervars := outervars.push v
      else
        let mut keepUb := false
        if let .datatype unm ups := uw then
          if unm == namedTupleName && ua.isUnionall && ups.getD 1 .bottom == ua.uaVar then
            keepUb := (tupleValLen (ups.getD 0 .bottom)).isSome ||
              (i == 3 && (tupleValLen (tparams.getD 0 .bottom)).isSome)
        if !keepUb then ub := anyType
        let tvname := if varnamectr ≤ 26 then s!"_{Char.ofNat (64 + varnamectr)}" else "_Z"
        varnamectr := varnamectr + 1
        let v ← newTypevar tvname .bottom ub
        tparams := tparams.push v
        outervars := outervars.push v
    if ua.isUnionall then ua := ua.uaBody
    i := i + 1
  let mut appl : Val := headtype
  match (← applyTypeM k T headtype tparams.toList) with
  | .ok r => appl := r
  | .error (.model msg) => throw msg
  | .error _ =>
    if !uncertain then return absBottom
    canconst := false
    uncertain := true
    outervars := #[]
    outerStart := 1
    appl := headtype
    if appl.isUnionall then
      for _ in [2:largs + 1] do
        if !appl.isUnionall then throw "TypeError: appl::UnionAll"
        outervars := outervars.push appl.uaVar
        appl := appl.uaBody
  if !uncertain && canconst && (!anyeq || (appl.isDatatype && appl.name? != some tupleName)) then
    return .const appl
  if appl.isVararg then
    if !uncertain && canconst && !anyeq then return .const appl
    if !uncertain && canconst && 2 ≤ largs && largs ≤ 3 then
      let fields := [widenslotwrapper (argtypes.getD 1 absBottom),
        if largs == 3 then widenslotwrapper (argtypes.getD 2 absBottom) else absAny]
      let undefs : List (Option Bool) := [some false, if largs == 3 then some false else some true]
      return ← liftO "PartialStruct: nested slot wrapper" (mkPartialStruct varargType undefs fields)
    return .ty varargType
  if istuple then
    if !uncertain && canconst then return .ty (← typeOfType k T appl)
    return .ty (← typeSubOf k T appl)
  if outerStart < 1 then throw "outer_start out of range"
  let mut ans ← typeOfType k T appl
  for j in (List.range outervars.size).reverse do
    if (j : Int) + 1 ≥ outerStart then
      ans ← typeUnionall k T ops outervars[j]! ans
  return .ty ans

/-- `apply_type_tfunc` (`Compiler/src/tfuncs.jl:1982-2065`), with the keyword
`max_union_splitting` explicit (default `InferenceParams().max_union_splitting = 4`,
`Compiler/src/types.jl:377`); union splitting is `:2056-2062`. -/
def applyTypeTfunc (fuel k : Nat) (T : Types) (F : FieldOps) (L : Lattice)
    (maxUnionSplitting : Nat) (argtypes : List Abs) : CM Abs := do
  let ops := subOps k T
  let some head0 := argtypes.head? | return absBottom
  let htt := widenslotwrapper head0
  let mut headtype : Val := .bottom
  match htt with
  | .const v => headtype := v
  | .ty t =>
    if isconstType t then headtype := typeParameter t
    else if t.isTypeeq then
      if (← liftO "==" (typesEqualRun k T t.someTypeT uniontypeType)) then
        return .ty (← typeUnion k T ops [typeType, tvarType])
      return .ty typeType
    else return absAny
  | _ => return absAny
  let largs := argtypes.length
  let lastVa := (argtypes.getLast?.map isvarargAbs).getD false
  if largs > 1 && lastVa then
    return if headtype.isVararg then .ty varargType else .ty typeType
  if headtype == uniontypeType then
    if largs == 1 then return .const .bottom
    let mut hasnonType := false
    for ai in argtypes.drop 1 do
      match ai with
      | .const v =>
        if !v.isType then
          if v.isTypevar then hasnonType := true
          else return absBottom
      | .ty (.typeeq _) => pure ()
      | .ty (.typeegal p) =>
        if !p.isType then
          if (← liftO "hasintersect" (hasintersectRun k T (.typeegal p) typeType)) then
            hasnonType := true
          else if (← liftO "hasintersect" (hasintersectRun k T (.typeegal p) tvarType)) then
            hasnonType := true
          else return absBottom
      | .ty aty =>
        if (← liftO "hasintersect" (hasintersectRun k T aty typeType)) then hasnonType := true
        else if (← liftO "hasintersect" (hasintersectRun k T aty tvarType)) then hasnonType := true
        else return absBottom
      | _ => hasnonType := true
    if largs == 2 then
      let u ← typeUnion k T ops [typeType, tvarType]
      return ← liftO "tmeet"
        (tmeet fuel k T F fallbackLattice (.ty (widenconst (argtypes.getD 1 absBottom))) u)
    if hasnonType then return .ty typeType
    let mut ty : Val := .bottom
    let mut allconst := true
    for ai in argtypes.drop 1 do
      match ai with
      | .ty (.typeegal p) => ty ← typeUnion k T ops [ty, p]
      | .ty (.typeeq p) =>
        allconst := false
        ty ← typeUnion k T ops [ty, p]
      | .const v => ty ← typeUnion k T ops [ty, v]
      | _ => throw "TypeError: (ai::Const)"
    if allconst then return .const ty
    return .ty (← typeOfType k T ty)
  if headtype == typeeqType then return ← typeeqApplyTypeTfunc fuel k T L argtypes
  if headtype == typeegalType then return ← typeegalApplyTypeTfunc argtypes
  let cost := unionsplitcostTf L argtypes
  if 1 < cost && cost ≤ maxUnionSplitting then
    let mut rt : Val := .bottom
    for split in switchtupleunionTf L argtypes do
      let thisRt := widenconst (← applyTypeTfuncInner k T headtype split)
      rt ← typeUnion k T ops [rt, thisRt]
    return .ty rt
  applyTypeTfuncInner k T headtype argtypes

end JuliaLean.CompilerChecks
