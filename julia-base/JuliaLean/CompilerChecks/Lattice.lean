import JuliaLean.src.julia_h
import JuliaLean.src.jltypes_c
import JuliaLean.src.subtype_c

/-!
The inference type lattice (`Compiler/src/typelattice.jl`, `Compiler/src/abstractlattice.jl`)
and its join and meet (`tmerge`, `Compiler/src/typelimits.jl`; `tmeet`,
`Compiler/src/typelattice.jl:644-727` and `Compiler/src/abstractlattice.jl:110-114`) at
Julia master `f755f49a9e41380d7da126b3c1db9fe7f83dd027`.

`Abs` is the set of extended lattice elements: plain Julia types (`Abs.ty`, the
`JLTypeLattice` domain) plus the wrappers the inference layers adjoin: `Core.Const`,
`Core.PartialStruct`, `Conditional`, `Core.InterConditional`, `MustAlias`,
`Core.InterMustAlias`, `Core.PartialTask`, `Core.PartialOpaque`, `PartialTypeVar` and
`LimitedAccuracy` (`Compiler/src/typelattice.jl:40-211`).

`Lattice` is the layer stack of `Compiler/src/abstractlattice.jl:8-90`; Julia dispatches
on the layer type, here the functions match on the `Lattice` value.

Results. Every mirrored computation returns `Option`: `none` is a Julia error (a failed
`@assert`, a typeassert, a `MethodError` for an element the layer does not accept, an
error of the modelled C runtime) or exhaustion of a recursion budget. The lattice
functions carry `fuel` for their own recursion (Julia's stack); the C-runtime calls
(`jl_subtype`, `jl_isa`, `jl_type_intersection`, `jl_type_union`, supertype computation)
carry the C model's budget `n`. A result `some r` is the value Julia computes; claims are
made only about such results.

Fresh type variables. The C-runtime calls run with fresh-variable ids starting above every
id occurring in their arguments and in the typename wrappers, supertypes and layout
keys of `T` (`runFresh`), so a variable created during the call never aliases input metadata.

Not mirrored (`Compiler/src/typelattice.jl:767-840`): `VarTable` state management
(`smerge`, `stupdate!`, `stoverwrite!`, `strefine1!`) and the `MustAlias` formation helpers
(`maybe_const_fldidx`, `form_mustalias_refinement`, `form_mustalias_conditional`).

Field declarations. The C model records no struct field types (`JuliaLean/src/jltypes_c.lean`
module note), so `fieldtype`, `fieldcount`, `datatype_min_ninitialized`,
`getfield_tfunc(𝕃, s, Const(i))` and `tuple_tfunc`, which `tmerge`/`tmeet` call
(`Compiler/src/typelimits.jl:358-365,625-641`, `Compiler/src/typelattice.jl:660-666`),
are a parameter `F : FieldOps`, the pattern `JuliaLean.C.Ops` uses for `subtype.c`.
`JuliaLean/CompilerChecks/Tfuncs.lean` instantiates it with the mirrored tfuncs.

Model limitations:
* `Val.beq` and the existing runtime `egal` fast path erase allocation identity for
  Union/UnionAll objects. `DomainWF` in `Concretize` enforces exact names and bounds
  for each TypeVar id, eliminating the inconsistent-bounds artifact; it cannot recover
  the missing allocation id of the enclosing Union/UnionAll itself. Exact Julia `===`
  on those objects is therefore not established by these model-level laws.
* `.imm` values store every field, so all their fields are defined. Undefined trailing
  reference fields of immutable Julia structs cannot be represented. `valFields`
  returns `none` for mutable objects and type objects; `RuntimeBridge` relates the
  tfuncs' explicit field refinement to the existing runtime heap.
* The instance of a singleton type is the field-free value `.imm t []`
  (`singletonInstance`).
* `t{p...}` and `Tuple{p...}` in `tmerge_types_slow`/`tuplemerge` build the type with
  `jl_instantiate_unionall` / a bare `DataType` node, without `apply_type`'s parameter
  normalization.
* Array identity: `PartialStruct`'s `undefs`/`fields` vectors are compared by content in
  `===` (`Abs.beq`), and the `a.fields === b.fields` fast path
  (`Compiler/src/typelattice.jl:596`) is omitted; the element loop it skips is run instead.
-/

namespace JuliaLean.CompilerChecks

open JuliaLean.C

/-- Extended lattice elements (`Compiler/src/typelattice.jl:40-211`). -/
inductive Abs where
  /-- A plain `AnyType` lattice element (the `JLTypeLattice` domain). -/
  | ty (t : Val)
  /-- `Core.Const(v)`. -/
  | const (v : Val)
  /-- `Core.PartialStruct(typ, undefs, fields)`: `undefs[i]` is `some true` when field
  `i+1` is definitely undefined, `some false` when definitely defined, `none` unknown. -/
  | partialStruct (typ : Val) (undefs : List (Option Bool)) (fields : List Abs)
  /-- `Conditional` (`Compiler/src/typelattice.jl:40-58`). -/
  | conditional (slot ssadef : Nat) (thentype elsetype : Abs) (isdef : Bool)
  /-- `Core.InterConditional`. -/
  | interConditional (slot : Nat) (thentype elsetype : Abs)
  /-- `MustAlias` (`Compiler/src/typelattice.jl:90-108`). -/
  | mustAlias (slot ssadef fldidx : Nat) (vartyp fldtyp : Abs)
  /-- `Core.InterMustAlias`. -/
  | interMustAlias (slot fldidx : Nat) (vartyp fldtyp : Abs)
  /-- `PartialTypeVar` (`Compiler/src/typelattice.jl:126-133`). -/
  | partialTypeVar (tv : Val) (lbCertain ubCertain : Bool)
  /-- `Core.PartialTask`. -/
  | partialTask (fetchType : Abs)
  /-- `Core.PartialOpaque`; `parent`/`source` are opaque-closure identities, modelled as
  natural-number ids compared by `==`. -/
  | partialOpaque (typ : Val) (env : Abs) (parent source : Nat)
  /-- `LimitedAccuracy` (`Compiler/src/typelattice.jl:192-199`); `causes` are
  `InferenceState` identities (`IdSet`), modelled as natural-number id lists compared as
  sets. -/
  | limited (typ : Abs) (causes : List Nat)
  deriving Repr, Inhabited

/-- Duplicate-free list, keeping first occurrences. -/
def natDedup (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- `IdSet` equality: order-insensitive, duplicate-insensitive. -/
def idSetEq (xs ys : List Nat) : Bool :=
  let xs := natDedup xs
  let ys := natDedup ys
  xs.length == ys.length && xs.all fun x => ys.contains x

mutual
/-- Structural lattice-element equality, using the existing `Val.beq` approximation.
Allocation identity of Union/UnionAll and the field vectors is not represented. -/
def Abs.beq : Abs → Abs → Bool
  | .ty a, .ty b => a == b
  | .const a, .const b => a == b
  | .partialStruct t u f, .partialStruct t' u' f' => t == t' && u == u' && Abs.beqList f f'
  | .conditional s d t e i, .conditional s' d' t' e' i' =>
    s == s' && d == d' && Abs.beq t t' && Abs.beq e e' && i == i'
  | .interConditional s t e, .interConditional s' t' e' => s == s' && Abs.beq t t' && Abs.beq e e'
  | .mustAlias s d f vt ft, .mustAlias s' d' f' vt' ft' =>
    s == s' && d == d' && f == f' && Abs.beq vt vt' && Abs.beq ft ft'
  | .interMustAlias s f vt ft, .interMustAlias s' f' vt' ft' =>
    s == s' && f == f' && Abs.beq vt vt' && Abs.beq ft ft'
  | .partialTypeVar t l u, .partialTypeVar t' l' u' => t == t' && l == l' && u == u'
  | .partialTask f, .partialTask f' => Abs.beq f f'
  | .partialOpaque t e p s, .partialOpaque t' e' p' s' => t == t' && Abs.beq e e' && p == p' && s == s'
  | .limited t c, .limited t' c' => Abs.beq t t' && idSetEq c c'
  | _, _ => false
def Abs.beqList : List Abs → List Abs → Bool
  | [], [] => true
  | a :: as, b :: bs => Abs.beq a b && Abs.beqList as bs
  | _, _ => false
end

instance : BEq Abs := ⟨Abs.beq⟩

/-- The lattice layer stack (`Compiler/src/abstractlattice.jl:8-90`). -/
inductive Lattice where
  /-- `JLTypeLattice` (`Compiler/src/abstractlattice.jl:8-13`). -/
  | jlType
  /-- `ConstsLattice` (`Compiler/src/abstractlattice.jl:19-24`). -/
  | consts (parent : Lattice)
  /-- `PartialsLattice` (`Compiler/src/abstractlattice.jl:30-35`). -/
  | partials (parent : Lattice)
  /-- `ConditionalsLattice` (`Compiler/src/abstractlattice.jl:41-46`). -/
  | conditionals (parent : Lattice)
  /-- `InterConditionalsLattice` (`Compiler/src/abstractlattice.jl:52-57`). -/
  | interConditionals (parent : Lattice)
  /-- `MustAliasesLattice` (`Compiler/src/abstractlattice.jl:63-68`). -/
  | mustAliases (parent : Lattice)
  /-- `InterMustAliasesLattice` (`Compiler/src/abstractlattice.jl:74-79`). -/
  | interMustAliases (parent : Lattice)
  /-- `InferenceLattice` (`Compiler/src/abstractlattice.jl:92-96`). -/
  | inference (parent : Lattice)
  deriving Repr, BEq

namespace Lattice

/-- `widenlattice` (`Compiler/src/abstractlattice.jl:3`); `widenlattice(::JLTypeLattice)`
errors (`:12`) and is totalized to `jlType`, never reached by the mirrored recursion. -/
def widen : Lattice → Lattice
  | .jlType => .jlType
  | .consts p | .partials p | .conditionals p | .interConditionals p
  | .mustAliases p | .interMustAliases p | .inference p => p

/-- `is_valid_lattice_norec` (`Compiler/src/abstractlattice.jl:13,22,33,44,55,66,77,96`). -/
def isValidNorec : Lattice → Abs → Bool
  | .jlType, .ty t => t.isType
  | .consts _, .const _ | .consts _, .partialTypeVar .. => true
  | .partials _, .partialStruct .. | .partials _, .partialOpaque .. | .partials _, .partialTask _ => true
  | .conditionals _, .conditional .. => true
  | .interConditionals _, .interConditional .. => true
  | .mustAliases _, .mustAlias .. => true
  | .interMustAliases _, .interMustAlias .. => true
  | .inference _, .limited .. => true
  | _, _ => false

/-- `is_valid_lattice` (`Compiler/src/abstractlattice.jl:281-283`). -/
def isValid (L : Lattice) (e : Abs) : Bool :=
  L.isValidNorec e || match L with
  | .jlType => false
  | .consts p | .partials p | .conditionals p | .interConditionals p
  | .mustAliases p | .interMustAliases p | .inference p => isValid p e

end Lattice

/-- `SimpleInferenceLattice` (`Compiler/src/abstractlattice.jl:86`). -/
def simpleInferenceLattice : Lattice := .partials (.consts .jlType)

/-- `BaseInferenceLattice` (`Compiler/src/abstractlattice.jl:87`). -/
def baseInferenceLattice : Lattice := .mustAliases (.conditionals simpleInferenceLattice)

/-- `IPOResultLattice` (`Compiler/src/abstractlattice.jl:88`). -/
def ipoResultLattice : Lattice := .interMustAliases (.interConditionals simpleInferenceLattice)

/-- `fallback_lattice` (`Compiler/src/abstractlattice.jl:310`). -/
def fallbackLattice : Lattice := .inference baseInferenceLattice

/-- `fallback_ipo_lattice` (`Compiler/src/abstractlattice.jl:311`). -/
def fallbackIpoLattice : Lattice := .inference ipoResultLattice

/-- The lattices Julia instantiates (`Compiler/src/abstractlattice.jl:86-88,310-311`) and
their layers below `PartialsLattice`. Lattice laws are stated over these stacks. -/
def StdLattice (L : Lattice) : Prop :=
  L = fallbackLattice ∨ L = fallbackIpoLattice ∨ L = baseInferenceLattice ∨
  L = ipoResultLattice ∨ L = simpleInferenceLattice ∨ L = .consts .jlType ∨ L = .jlType

/-- The `Core.Bool` type object. -/
def boolType : Val := .datatype "Core.Bool" []

/-- The `Core.Nothing` type object. -/
def nothingType : Val := .datatype "Core.Nothing" []

/-- The `Core.Missing` type object. -/
def missingType : Val := .datatype "Core.Missing" []

/-- The `Core.Task` type object. -/
def taskType : Val := .datatype "Core.Task" []

/-- `Any.name`, compared by name. -/
def anyName : String := "Core.Any"

/-- `TypeEq.name`, compared by name. -/
def typeEqName : String := "Core.TypeEq"

/-- `Union{}` as a lattice element. -/
def absBottom : Abs := .ty .bottom

/-- `Any` as a lattice element. -/
def absAny : Abs := .ty anyType

/-- `Bool` as a lattice element. -/
def absBool : Abs := .ty boolType

/-- The `Bool` value objects. -/
def boolVal : Bool → Val
  | true => .bits boolType 1
  | false => .bits boolType 0

/-- `Const(b)` for a `Bool`. -/
def absConstBool (b : Bool) : Abs := .const (boolVal b)

/-- Decode a `Val` that is a `Bool` (`isa(val, Bool)`, `Compiler/src/typelattice.jl:287`). -/
def valAsBool : Val → Option Bool
  | .bits (.datatype "Core.Bool" []) 0 => some false
  | .bits (.datatype "Core.Bool" []) 1 => some true
  | _ => none

/-! ## Fresh-id runner for the C-runtime model -/

mutual
/-- The largest type-variable id occurring in a value. -/
def Val.maxId : Val → Nat
  | .datatype _ ps => Val.maxIdList ps
  | .union a b | .intersect a b | .typeapp a b => max (Val.maxId a) (Val.maxId b)
  | .typeeq a | .typeegal a => Val.maxId a
  | .unionall id _ lb ub body => max id (max (Val.maxId lb) (max (Val.maxId ub) (Val.maxId body)))
  | .typevar id _ lb ub => max id (max (Val.maxId lb) (Val.maxId ub))
  | .vararg t m => max (Val.maxIdOpt t) (Val.maxIdOpt m)
  | .bits ty _ | .mutableRef ty _ => Val.maxId ty
  | .imm ty fs => max (Val.maxId ty) (Val.maxIdList fs)
  | .bottom | .long _ | .symbol _ | .module _ => 0
def Val.maxIdList : List Val → Nat
  | [] => 0
  | v :: vs => max (Val.maxId v) (Val.maxIdList vs)
def Val.maxIdOpt : Option Val → Nat
  | none => 0
  | some v => Val.maxId v
end

/-- An upper bound on every variable id in typename wrappers, supertypes and layout keys. -/
def typesMaxId (T : Types) : Nat :=
  Val.maxIdList (T.names.map (·.wrapper)) + Val.maxIdList (T.names.filterMap (·.super)) +
    Val.maxIdList (T.layouts.map (·.dt))

/-- Run a C-runtime computation with fresh ids above every id in `vs` and `T`; Julia
errors and budget exhaustion are `none`. -/
def runFresh {α : Type} (T : Types) (vs : List Val) (m : CM α) : Option α :=
  match m.run' (Val.maxIdList vs + typesMaxId T + 1) with
  | .ok r => some r
  | .error _ => none

/-- `a <: b`: the modelled `jl_subtype` (`src/subtype.c`, `JuliaLean/src/subtype_c.lean`). -/
def subtypeRun (n : Nat) (T : Types) (a b : Val) : Option Bool :=
  runFresh T [a, b] (jlSubtype n T a b)

/-- `isa(v, t)`: the modelled `jl_isa` (`src/subtype.c:4253-4309`). -/
def isaRun (n : Nat) (T : Types) (v t : Val) : Option Bool :=
  runFresh T [v, t] (jlIsa n T v t)

/-- `typeintersect(a, b)`: the modelled `jl_type_intersection` (`src/subtype.c`). -/
def intersectRun (n : Nat) (T : Types) (a b : Val) : Option Val :=
  runFresh T [a, b] (jlTypeIntersection n T a b)

/-- `hasintersect(a, b) = typeintersect(a, b) !== Union{}`. -/
def hasintersectRun (n : Nat) (T : Types) (a b : Val) : Option Bool :=
  (intersectRun n T a b).map fun r => !(r == .bottom)

/-- `a == b` on types: the modelled `jl_types_equal`. -/
def typesEqualRun (n : Nat) (T : Types) (a b : Val) : Option Bool :=
  runFresh T [a, b] (jlTypesEqual n T a b)

/-- `Union{ts...}`: the modelled `jl_type_union` (`src/jltypes.c`). -/
def unionRun (n : Nat) (T : Types) (ts : List Val) : Option Val :=
  runFresh T ts (typeUnion n T (subOps n T) ts)

/-- `isconcretetype(t)` (`base/runtime_internals.jl:1161`), the modelled flag. -/
def isConcreteRun (T : Types) (t : Val) : Option Bool :=
  runFresh T [t] (isConcreteType T t)

/-- `datatype_super(t)` (the supertype, `superOf` in `JuliaLean/src/subtype_c.lean`). -/
def superRun (n : Nat) (T : Types) (dt : Val) : Option Val :=
  runFresh T [dt] (superOf n T (subOps n T) dt)

/-- `has_concrete_subtype(t)` (`Compiler/src/typeutils.jl:53`). -/
def hasConcreteSubtypeRun (n : Nat) (T : Types) (dt : Val) : Option Bool :=
  runFresh T [dt] (hasConcreteSubtype n T dt)

/-- `rewrap_unionall(t, u)` (`base/essentials.jl:552-558`): `UnionAll(u.var, ...)` is the
modelled `jl_type_unionall`. -/
def rewrapUnionallBase (n : Nat) (T : Types) (t : Val) : Val → Option Val
  | .unionall id nm lb ub body => do
    let inner ← rewrapUnionallBase n T t body
    runFresh T [t, inner, .typevar id nm lb ub]
      (typeUnionall n T (subOps n T) (.typevar id nm lb ub) inner)
  | _ => some t

/-- `wr{p...}`: successive `jl_instantiate_unionall` of the wrapper (`src/jltypes.c`). -/
def applyTypeParams (n : Nat) (T : Types) (wr : Val) : List Val → Option Val
  | [] => some wr
  | p :: ps => do
    let w ← runFresh T [wr, p] (instantiateUnionall n T (subOps n T) wr p)
    applyTypeParams n T w ps

/-- The `jl_typename_t` of a name (`t.name`); an unknown name is an error. -/
def lookupTypename (T : Types) (name : String) : Option TypeName :=
  Universe.find? T.names name

/-! ## Small helpers -/

/-- `ignorelimited` (`Compiler/src/typelattice.jl:395-396`). -/
def ignorelimited : Abs → Abs
  | .limited t _ => t
  | t => t

/-- `IdSet` union (`union!`): duplicate-free list union. -/
def idSetUnion (xs ys : List Nat) : List Nat := natDedup (xs ++ ys)

/-- `IdSet` inclusion (`⊆`). -/
def idSetSubset (xs ys : List Nat) : Bool := xs.all fun x => ys.contains x

/-- `IdSet` size (`length`). -/
def idSetSize (xs : List Nat) : Nat := (natDedup xs).length

/-- `narrow_limited_typ` (`Compiler/src/typelattice.jl:14-18`). -/
def narrowLimitedTyp (x y : Abs) : Abs :=
  match y with
  | .limited _ cy =>
    match x with
    | .limited tx cx => .limited tx (idSetUnion cx cy)
    | _ => .limited x cy
  | _ => x

/-- Whether an element is a slot wrapper (`assert_nested_slotwrapper`,
`Compiler/src/typelattice.jl:222-228`, fails on these). -/
def isSlotWrapper : Abs → Bool
  | .conditional .. | .interConditional .. | .mustAlias .. | .interMustAlias .. => true
  | _ => false

/-- `LimitedAccuracy(typ, causes)` (`Compiler/src/typelattice.jl:195-200`): `nothing`
causes return `typ`; a nested `LimitedAccuracy` fails the `@assert`. -/
def mkLimited (typ : Abs) : Option (List Nat) → Option Abs
  | none => some typ
  | some c => match typ with
    | .limited .. => none
    | _ => some (.limited typ c)

/-- The `Conditional` constructor (`Compiler/src/typelattice.jl:49-56`). -/
def mkConditional (slot ssadef : Nat) (tt ee : Abs) (isdef : Bool) : Option Abs :=
  if isSlotWrapper tt || isSlotWrapper ee then none
  else
    match narrowLimitedTyp (narrowLimitedTyp absBool ee) tt with
    | l@(.limited ..) => some l
    | _ => some (.conditional slot ssadef tt ee isdef)

/-- The `MustAlias` constructor (`Compiler/src/typelattice.jl:96-104`). -/
def mkMustAlias (slot ssadef : Nat) (vartyp : Abs) (fldidx : Nat) (fldtyp : Abs) : Option Abs :=
  if isSlotWrapper vartyp || isSlotWrapper fldtyp then none
  else
    match narrowLimitedTyp fldtyp vartyp with
    | l@(.limited ..) => some l
    | _ => some (.mustAlias slot ssadef fldidx vartyp fldtyp)

/-- `update_mustalias` (`Compiler/src/typelattice.jl:119-124`): through the `MustAlias`
constructor for `MustAlias`, the plain `Core` constructor for `InterMustAlias`. -/
def updateMustalias (alias vartyp fldtyp : Abs) : Option Abs :=
  match alias with
  | .mustAlias s d fi _ _ => mkMustAlias s d vartyp fi fldtyp
  | .interMustAlias s fi _ _ => some (.interMustAlias s fi vartyp fldtyp)
  | _ => none

/-- `Core.PartialStruct(𝕃, typ, undefs, fields)` (`Compiler/src/typelattice.jl:831-836`). -/
def mkPartialStruct (typ : Val) (undefs : List (Option Bool)) (fields : List Abs) : Option Abs :=
  if fields.any isSlotWrapper then none else some (.partialStruct typ undefs fields)

/-- `widenconditional` (`Compiler/src/typelattice.jl:242-255`). The `LimitedAccuracy` error
branch is totalized to the identity; the mirrored callers never pass one. -/
def widenconditional : Abs → Abs
  | .conditional _ _ tt ee _ | .interConditional _ tt ee =>
    if tt == absBottom then absConstBool false
    else if ee == absBottom then absConstBool true
    else absBool
  | t => t

/-- `widenwrappedconditional` (`Compiler/src/typelattice.jl:256-261`). -/
def widenwrappedconditional : Abs → Abs
  | .limited t c => .limited (widenconditional t) c
  | t => widenconditional t

/-- `widenmustalias` (`Compiler/src/typelattice.jl:298-305`); same totalization. -/
def widenmustalias : Abs → Abs
  | .mustAlias _ _ _ _ ft => ft
  | .interMustAlias _ _ _ ft => ft
  | t => t

/-- `widenwrappedmustalias` (`Compiler/src/typelattice.jl:306-311`). -/
def widenwrappedmustalias : Abs → Abs
  | .limited t c => .limited (widenmustalias t) c
  | t => widenmustalias t

/-- `widenslotwrapper` (`Compiler/src/typelattice.jl:230-237`). -/
def widenslotwrapper (typ : Abs) : Abs :=
  match typ with
  | .conditional .. | .interConditional .. => widenconditional typ
  | .mustAlias .. | .interMustAlias .. => widenmustalias typ
  | _ => typ

/-- `isType(t) = isTypeEq(t) || isTypeEgal(t)` (`base/runtime_internals.jl:1095`). -/
def isTypeV (t : Val) : Bool := t.isTypeeq || t.isTypeegal

/-- `issingletontype(t)` (`base/runtime_internals.jl:1212`), from the recorded layouts. -/
def isSingletonType (T : Types) : Val → Bool
  | t@(.datatype _ _) => T.layouts.any fun l => l.dt == t && l.singleton
  | _ => false

/-- `isconstType(t) = isTypeEgal(t) || (isTypeEq(t) && type_parameter(t) === Union{})`
(`Compiler/src/typeutils.jl:12`). -/
def isconstType : Val → Bool
  | .typeegal _ => true
  | .typeeq p => p == .bottom
  | _ => false

/-- `type_parameter` of a `TypeEq`/`TypeEgal`. -/
def typeParameter : Val → Val
  | .typeeq p | .typeegal p => p
  | v => v

/-- `isalreadyconst` (`Compiler/src/typelattice.jl:313-317`). -/
def isalreadyconst (T : Types) : Abs → Bool
  | .const _ => true
  | .ty t => isSingletonType T t || isconstType t
  | _ => false

/-- `maybe_extract_const_bool` (`Compiler/src/typelattice.jl:287-293`). -/
def maybeExtractConstBool : Abs → Option Bool
  | .const v => valAsBool v
  | .conditional _ _ tt ee _ | .interConditional _ tt ee =>
    if tt == absBottom && !(ee == absBottom) then some false
    else if ee == absBottom && !(tt == absBottom) then some true
    else none
  | _ => none

/-- `is_same_conditionals` (`Compiler/src/typelattice.jl:282-283`). -/
def isSameConditionals : Abs → Abs → Bool
  | .conditional s d _ _ _, .conditional s' d' _ _ _ => s == s' && d == d'
  | .interConditional s _ _, .interConditional s' _ _ => s == s'
  | _, _ => false

/-- `is_same_alias` (`Compiler/src/typelattice.jl:372-375`). -/
def isSameAlias : Abs → Abs → Bool
  | .mustAlias s d f _ _, .mustAlias s' d' f' _ _ => s == s' && d == d' && f == f'
  | .interMustAlias s f _ _, .interMustAlias s' f' _ _ => s == s' && f == f'
  | _, _ => false

/-- The field values of a value as `Val` stores them: `.imm` values store every field
(all defined); primitive values and symbols have none; mutable objects, type objects and
modules keep their fields outside `Val` (`none`). -/
def valFields : Val → Option (List Val)
  | .imm _ fs => some fs
  | .bits .. | .long _ | .symbol _ => some []
  | _ => none

/-- `nfields(v)`. -/
def valNfields (v : Val) : Option Nat := (valFields v).map List.length

/-- `isdefined(v, i)` for a 1-based field index. -/
def valIsdefined (v : Val) (i : Nat) : Option Bool :=
  (valFields v).map fun fs => decide (1 ≤ i) && decide (i ≤ fs.length)

/-- `getfield(v, i)` for a 1-based field index; an undefined field is an error. -/
def valGetfield (v : Val) (i : Nat) : Option Val := do
  let fs ← valFields v
  fs[i - 1]?

/-- `n_initialized(pstruct::PartialStruct)` (`Compiler/src/typelimits.jl:334-338`). -/
def pstructNInitialized : List (Option Bool) → Nat
  | [] => 0
  | some false :: rest => 1 + pstructNInitialized rest
  | _ :: _ => 0

/-- `n_initialized` (`Compiler/src/typelimits.jl:330-338`); for `Const` every stored
field is defined. -/
def nInitialized : Abs → Option Nat
  | .const v => valNfields v
  | .partialStruct _ u _ => some (pstructNInitialized u)
  | _ => none

/-- `unwrapva` on a lattice element: `Vararg{T}` unwraps to `T`, bare `Vararg` to `Any`. -/
def unwrapvaAbs : Abs → Abs
  | .ty (.vararg (some t) _) => .ty t
  | .ty (.vararg none _) => absAny
  | a => a

/-- `unwrapva` on a type. -/
def unwrapvaV : Val → Val
  | .vararg (some t) _ => t
  | .vararg none _ => anyType
  | v => v

/-- `isvarargtype` on a lattice element. -/
def isvarargAbs : Abs → Bool
  | .ty (.vararg ..) => true
  | _ => false

/-- `unwrap_unionall`. -/
def unwrapUnionallV : Val → Val
  | .unionall _ _ _ _ b => unwrapUnionallV b
  | v => v

/-- Strip `TypeVar`s to their upper bounds (`while ti isa TypeVar; ti = ti.ub`,
`Compiler/src/typelimits.jl:969-971`). -/
def stripTypevarUb : Val → Val
  | .typevar _ _ _ ub => stripTypevarUb ub
  | v => v

/-- The `DataType` name of a type (`t isa DataType ? t.name : nothing`). -/
def dtName? : Val → Option String
  | .datatype name _ => some name
  | _ => none

/-- The instance of a singleton type (`a.instance`): the field-free value `.imm t []`. -/
def singletonInstance (T : Types) (t : Val) : Option Val :=
  if isSingletonType T t then some (.imm t []) else none

/-- `widenconst` (`Compiler/src/typelattice.jl:735-749`). The `TypeVar`/`Vararg` inputs
return themselves and `LimitedAccuracy` widens its payload instead of erroring; the
mirrored callers use the `widenwrapped*` variants where limits can occur. -/
def widenconst : Abs → Val
  | .conditional .. | .interConditional .. => boolType
  | .mustAlias _ _ _ _ ft => widenconst ft
  | .interMustAlias _ _ _ ft => widenconst ft
  | .const v =>
    if v.isType then
      if v.hasFreeTypevars then .typeeq v else .typeegal v
    else typeOf v
  | .partialTypeVar .. => tvarType
  | .partialStruct t _ _ => t
  | .partialOpaque t _ _ _ => t
  | .partialTask _ => taskType
  | .ty t => t
  | .limited t _ => widenconst t

/-- `widenconst_split` (`Compiler/src/typelattice.jl:758-764`). -/
def widenconstSplit : Abs → Val
  | .ty t => t
  | .conditional .. | .interConditional .. => boolType
  | t => widenconst t

/-- `widenlattice(𝕃, t)` (`Compiler/src/abstractlattice.jl:321-325`). -/
def widenlatticeElem : Lattice → Abs → Abs
  | .jlType, t => .ty (widenconst t)
  | L@(.consts p), t => if L.isValidNorec t then t else widenlatticeElem p t
  | L@(.partials p), t => if L.isValidNorec t then t else widenlatticeElem p t
  | L@(.conditionals p), t => if L.isValidNorec t then t else widenlatticeElem p t
  | L@(.interConditionals p), t => if L.isValidNorec t then t else widenlatticeElem p t
  | L@(.mustAliases p), t => if L.isValidNorec t then t else widenlatticeElem p t
  | L@(.interMustAliases p), t => if L.isValidNorec t then t else widenlatticeElem p t
  | L@(.inference p), t => if L.isValidNorec t then t else widenlatticeElem p t

/-- `has_nontrivial_extended_info` (`Compiler/src/abstractlattice.jl:189-207`). -/
def hasNontrivialExtendedInfo (T : Types) : Lattice → Abs → Bool
  | .jlType, _ => false
  | .partials p, t =>
    match t with
    | .partialStruct .. | .partialOpaque .. | .partialTask _ => true
    | _ => hasNontrivialExtendedInfo T p t
  | .consts p, t =>
    match t with
    | .partialTypeVar .. => true
    | .const v => !isSingletonType T (typeOf v)
    | _ => hasNontrivialExtendedInfo T p t
  | .conditionals p, t | .interConditionals p, t | .mustAliases p, t
  | .interMustAliases p, t | .inference p, t => hasNontrivialExtendedInfo T p t

/-! ## The lattice order -/

mutual
/-- `⊑` over the lattice stack (`Compiler/src/typelattice.jl:401-567` with the
`JLTypeLattice` base case `a <: b`, `Compiler/src/abstractlattice.jl:153`). -/
def sub (fuel n : Nat) (T : Types) (L : Lattice) (a b : Abs) : Option Bool :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match L with
    | .inference p => do
      -- `Compiler/src/typelattice.jl:401-418`
      if !(← sub fuel n T p (ignorelimited a) (ignorelimited b)) then return false
      match b with
      | .limited tb cb =>
        if !(← sub fuel n T p tb (ignorelimited a)) then return true
        match a with
        | .limited _ ca => return idSetSubset cb ca
        | _ => return false
      | _ => return true
    | .conditionals p => subCond fuel n T L p true a b
    | .interConditionals p => subCond fuel n T L p false a b
    | .mustAliases p => subAlias fuel n T p true a b
    | .interMustAliases p => subAlias fuel n T p false a b
    | .partials p => subPartials fuel n T L p a b
    | .consts p => subConsts fuel n T p a b
    | .jlType =>
      -- `Compiler/src/abstractlattice.jl:153`; other elements are a `MethodError`
      match a, b with
      | .ty ta, .ty tb => subtypeRun n T ta tb
      | _, _ => none
termination_by structural fuel

/-- `_issubconditional` (`Compiler/src/typelattice.jl:265-280`): `checkIsdef` is `true`
for `Conditional` and `false` for `InterConditional`. -/
def issubconditional (fuel n : Nat) (T : Types) (L : Lattice) (checkIsdef : Bool)
    (a b : Abs) : Option Bool :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    if !isSameConditionals a b then return false
    match a, b with
    | .conditional _ _ att ae ai, .conditional _ _ bt be bi =>
      if !(← sub fuel n T L att bt) then return false
      if !(← sub fuel n T L ae be) then return false
      return (!checkIsdef || ai || !bi)
    | .interConditional _ att ae, .interConditional _ bt be =>
      if !(← sub fuel n T L att bt) then return false
      sub fuel n T L ae be
    | _, _ => return false
termination_by structural fuel

/-- `issubalias` (`Compiler/src/typelattice.jl:367-370`): the component order is the
bare `⊑`, the fallback lattice (`Compiler/src/abstractlattice.jl:313`). -/
def issubalias (fuel n : Nat) (T : Types) (a b : Abs) : Option Bool :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    if !isSameAlias a b then return false
    match a, b with
    | .mustAlias _ _ _ avt aft, .mustAlias _ _ _ bvt bft
    | .interMustAlias _ _ avt aft, .interMustAlias _ _ bvt bft =>
      if !(← sub fuel n T fallbackLattice avt bvt) then return false
      sub fuel n T fallbackLattice aft bft
    | _, _ => return false
termination_by structural fuel

/-- `⊑(lattice::AnyConditionalsLattice, a, b)` (`Compiler/src/typelattice.jl:420-445`);
`isLocal` selects `Conditional` (`ConditionalsLattice`) or `InterConditional`. -/
def subCond (fuel n : Nat) (T : Types) (self p : Lattice) (isLocal : Bool) (a b : Abs) :
    Option Bool :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if b == absAny then some true
    else if a == absAny then some false
    else if a == absBottom then some true
    else if b == absBottom then some false
    else
      let isC : Abs → Bool := fun x => match x with
        | .conditional .. => isLocal
        | .interConditional .. => !isLocal
        | _ => false
      if isC a then
        if isC b then issubconditional fuel n T self isLocal a b
        else match b with
          | .const v =>
            match valAsBool v with
            | some bv => some (maybeExtractConstBool a == some bv)
            | none => sub fuel n T p absBool b
          | _ => sub fuel n T p absBool b
      else if isC b then
        match a, b with
        | .const v, .conditional _ _ tt ee _ | .const v, .interConditional _ tt ee =>
          match valAsBool v with
          | some true => some (tt == absAny && ee == absBottom)
          | some false => some (ee == absAny && tt == absBottom)
          | none => some false
        | _, _ => some false
      else sub fuel n T p a b
termination_by structural fuel

/-- `⊑(𝕃::AnyMustAliasesLattice, a, b)` (`Compiler/src/typelattice.jl:447-458`). -/
def subAlias (fuel n : Nat) (T : Types) (p : Lattice) (isLocal : Bool) (a b : Abs) :
    Option Bool :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let isM : Abs → Bool := fun x => match x with
      | .mustAlias .. => isLocal
      | .interMustAlias .. => !isLocal
      | _ => false
    if isM a then
      if isM b then issubalias fuel n T a b
      else sub fuel n T p (widenmustalias a) b
    else if isM b then some (a == absBottom)
    else sub fuel n T p a b
termination_by structural fuel

/-- `⊑(lattice::PartialsLattice, a, b)` (`Compiler/src/typelattice.jl:460-545`). -/
def subPartials (fuel n : Nat) (T : Types) (self p : Lattice) (a b : Abs) : Option Bool :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match a, b with
    | .partialStruct aty au af, .partialStruct bty bu bf => do
      -- `Compiler/src/typelattice.jl:462-486`
      if !(← subtypeRun n T aty bty) then return false
      let nflds := af.length
      if nflds != bf.length then return false
      for i in List.range nflds do
        let bui ← bu[i]?
        let aui ← au[i]?
        if !(bui == none || aui == bui) then return false
        let afi ← af[i]?
        let bfi ← bf[i]?
        if i + 1 == nflds then
          if isvarargAbs afi then
            if !isvarargAbs bfi then failure
            continue
          else if isvarargAbs bfi then
            continue
        if !(← sub fuel n T self afi bfi) then return false
      return true
    | .partialStruct aty _ _, _ =>
      -- `Compiler/src/typelattice.jl:487`
      match b with
      | .ty bt => if bt.isType then subtypeRun n T aty bt else some false
      | _ => some false
    | .const av, .partialStruct bty bu bf => do
      -- `Compiler/src/typelattice.jl:489-522`
      let widea := widenconst (.const av)
      let some aname := dtName? widea | return false
      let some bname := dtName? (unwrapUnionallV bty) | failure
      if aname != bname then return false
      let nf ← valNfields av
      if bname == tupleName then
        if nf != bf.length then return false
      else
        if !(← subtypeRun n T widea bty) then return false
        if nf < pstructNInitialized bu then return false
      for i in List.range nf do
        if !(← valIsdefined av (i + 1)) then
          let bui ← bu[i]?
          if bui == some false then return false
          continue
        if i + 1 > bf.length then break
        let bui ← bu[i]?
        if bui == some true then return false
        let mut bfi ← bf[i]?
        if i + 1 == nf then bfi := unwrapvaAbs bfi
        let fi ← valGetfield av (i + 1)
        if !(← sub fuel n T self (.const fi) bfi) then return false
      return true
    | _, .partialStruct .. => some false
    | .partialOpaque aty ae ap as_, .partialOpaque bty be bp bs => do
      -- `Compiler/src/typelattice.jl:526-531`
      if !(ap == bp && as_ == bs) then return false
      if !(← subtypeRun n T aty bty) then return false
      sub fuel n T self ae be
    | .partialOpaque aty .., _ => sub fuel n T p (.ty aty) b
    | _, .partialOpaque .. => some false
    | .partialTask af, .partialTask bf => sub fuel n T self af bf
    | .partialTask _, _ => sub fuel n T p (.ty taskType) b
    | _, .partialTask _ => some false
    | _, _ => sub fuel n T p a b
termination_by structural fuel

/-- `⊑(lattice::ConstsLattice, a, b)` (`Compiler/src/typelattice.jl:547-567`). -/
def subConsts (fuel n : Nat) (T : Types) (p : Lattice) (a b : Abs) : Option Bool :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match a, b with
    | .const av, .const bv => some (av == bv)
    | .const av, .ty bt => if bt.isType then isaRun n T av bt else some false
    | .const _, _ => some false
    | .ty ta, .const bv =>
      match singletonInstance T ta with
      | some inst => some (inst == bv)
      | none => some false
    | _, .const _ => some false
    | .partialTypeVar .., _ => some (b == .ty tvarType || a == b)
    | _, .partialTypeVar .. => some false
    | _, _ => sub fuel n T p a b
termination_by structural fuel
end

/-- `⊏` (`Compiler/src/abstractlattice.jl:161`). -/
def subStrict (fuel n : Nat) (T : Types) (L : Lattice) (a b : Abs) : Option Bool := do
  if !(← sub fuel n T L a b) then return false
  return !(← sub fuel n T L b a)

/-- `⋤` (`Compiler/src/abstractlattice.jl:169`). -/
def notSup (fuel n : Nat) (T : Types) (L : Lattice) (a b : Abs) : Option Bool :=
  (sub fuel n T L b a).map (!·)

/-- `is_lattice_bool` (`Compiler/src/typelattice.jl:285`). -/
def isLatticeBool (fuel n : Nat) (T : Types) (L : Lattice) (typ : Abs) : Option Bool :=
  if typ == absBottom then some false else sub fuel n T L typ absBool

/-- `is_lattice_equal` over the stack (`Compiler/src/typelattice.jl:569-638` with the
default of `Compiler/src/abstractlattice.jl:178-181`). -/
def isLatticeEqual (fuel n : Nat) (T : Types) (L : Lattice) (a b : Abs) : Option Bool :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let both : Option Bool := do
      if !(← sub fuel n T L a b) then return false
      sub fuel n T L b a
    match L with
    | .inference p =>
      -- `Compiler/src/typelattice.jl:569-579`
      match a, b with
      | .limited ta ca, .limited tb cb =>
        if !idSetEq ca cb then some false else isLatticeEqual fuel n T p ta tb
      | .limited .., _ => some false
      | _, .limited .. => some false
      | _, _ => isLatticeEqual fuel n T p a b
    | .conditionals p =>
      -- `Compiler/src/typelattice.jl:581-588`
      match a, b with
      | .conditional .., _ | _, .conditional .. => both
      | _, _ => isLatticeEqual fuel n T p a b
    | .interConditionals p =>
      match a, b with
      | .interConditional .., _ | _, .interConditional .. => both
      | _, _ => isLatticeEqual fuel n T p a b
    | .partials p =>
      -- `Compiler/src/typelattice.jl:590-617`
      match a, b with
      | .partialStruct aty au af, .partialStruct bty bu bf => do
        if af.length != bf.length then return false
        if !(au == bu) then return false
        if !(← typesEqualRun n T aty bty) then return false
        for (x, y) in af.zip bf do
          if !(← isLatticeEqual fuel n T L x y) then return false
        return true
      | .partialStruct .., _ => some false
      | _, .partialStruct .. => some false
      | .partialOpaque aty ae ap as_, .partialOpaque bty be bp bs => do
        if !(← typesEqualRun n T aty bty) then return false
        if !(as_ == bs) then return false
        if !(ap == bp) then return false
        isLatticeEqual fuel n T L ae be
      | .partialOpaque .., _ => some false
      | _, .partialOpaque .. => some false
      | .partialTask af, .partialTask bf => isLatticeEqual fuel n T L af bf
      | .partialTask _, _ => some false
      | _, .partialTask _ => some false
      | _, _ => isLatticeEqual fuel n T p a b
    | .consts p =>
      -- `Compiler/src/typelattice.jl:619-639`
      if a == b then some true
      else match a, b with
        | .const av, .ty bt =>
          match singletonInstance T bt with
          | some inst => some (av == inst)
          | none => some false
        | .const _, _ => some false
        | .ty ta, .const bv =>
          match singletonInstance T ta with
          | some inst => some (inst == bv)
          | none => some false
        | _, .const _ => some false
        | .partialTypeVar .., _ | _, .partialTypeVar .. => some false
        | _, _ => isLatticeEqual fuel n T p a b
    | .mustAliases _ | .interMustAliases _ | .jlType =>
      -- the default (`Compiler/src/abstractlattice.jl:178-181`)
      if a == b then some true else both
termination_by structural fuel

/-! ## Type-complexity helpers of `tmerge` -/

/-- `unionlen` (`base/runtime_internals.jl:1778`). -/
def unionlen : Val → Nat
  | .union a b => unionlen a + unionlen b
  | _ => 1

/-- `_uniontypes` (`base/runtime_internals.jl:1780-1788`). -/
def uniontypes : Val → List Val
  | .union a b => uniontypes a ++ uniontypes b
  | x => [x]

mutual
/-- `unioncomplexity` (`Compiler/src/typeutils.jl:396-414`). -/
def unioncomplexity : Val → Nat
  | .datatype name ps => if name == tupleName then unioncomplexityList ps else 0
  | .union a b => unioncomplexity a + unioncomplexity b + 1
  | .unionall _ _ _ ub body => max (unioncomplexity body) (unioncomplexity ub)
  | .vararg (some t) _ => unioncomplexity t + 1
  | .vararg none _ => 1
  | _ => 0
/-- The maximum of `unioncomplexity` over tuple parameters. -/
def unioncomplexityList : List Val → Nat
  | [] => 0
  | p :: ps => max (unioncomplexity p) (unioncomplexityList ps)
end

/-- `isdispatchelem` (`base/runtime_internals.jl:1080-1083`) with `isconcretedispatch`
(`:1074`) and `iskindtype` (`:1049`). -/
def isdispatchelemRun (T : Types) (v : Val) : Option Bool := do
  if v == .bottom || v == typeofbottomType then return true
  if (← isConcreteRun T v) && !isKindOrAnytype v then return true
  match v with
  | .typeegal _ => return true
  | .typeeq p => return p == .bottom
  | _ => return false

/-- `union_count_abstract` (`Compiler/src/typelimits.jl:315-316`). -/
def unionCountAbstract (T : Types) : Val → Option Nat
  | .union a b => do return (← unionCountAbstract T a) + (← unionCountAbstract T b)
  | x => do return if (← isdispatchelemRun T x) then 0 else 1

/-- `issimpleenoughtype` (`Compiler/src/typelimits.jl:318-323`, `MAX_TYPEUNION_LENGTH =
MAX_TYPEUNION_COMPLEXITY = 3`). -/
def issimpleenoughtype (n : Nat) (T : Types) (t : Val) : Option Bool := do
  match unwrapUnionallV t with
  | .datatype name _ =>
    let tn ← lookupTypename T name
    if (← typesEqualRun n T tn.wrapper t) then return true
  | _ => pure ()
  let uca ← unionCountAbstract T t
  return decide (max (unionlen t) (uca + 1) ≤ 3) && decide (unioncomplexity t ≤ 3)

/-- The result of `_typename` (`Compiler/src/typeutils.jl:164-176`): `Union{}`, a
`Const(::TypeName)`, or the uncertain `Core.TypeName`. -/
inductive TypenameRes where
  | bottom
  | const (name : String)
  | typeName
  deriving BEq, Repr

/-- `_typename` (`Compiler/src/typeutils.jl:164-176`); `TypeEgal` objects take the
default method (`Union{}`). -/
def typenameOf : Val → TypenameRes
  | .typevar .. => .typeName
  | .union a b =>
    let ta := typenameOf a
    let tb := typenameOf b
    if ta == tb then ta
    else if ta == .bottom || tb == .bottom then .bottom
    else match ta, tb with
      | .const _, .const _ => .bottom
      | _, _ => .typeName
  | .unionall _ _ _ _ body => typenameOf body
  | .datatype name _ => .const name
  | .typeeq _ => .typeName
  | _ => .bottom

/-- The chain `t, supertype(t), ...` up to but excluding `Any`, at most `k` steps. -/
def superChain (n : Nat) (T : Types) : Nat → Val → Option (List Val)
  | 0, _ => none
  | k + 1, a =>
    if a == anyType then some []
    else do
      let s ← superRun n T a
      let rest ← superChain n T k s
      return a :: rest

/-- `tname_intersect` (`Compiler/src/typelimits.jl:791-816`); the outer `none` is an
error, `some none` is `nothing`. The supertype walks use at most `n` steps. -/
def tnameIntersect (n : Nat) (T : Types) (aname bname : String) : Option (Option String) := do
  if aname == bname then return some aname
  let ta ← lookupTypename T aname
  let tb ← lookupTypename T bname
  if !ta.abstract && !tb.abstract then return none
  if aname == anyName then return some aname
  let ca ← superChain n T n (unwrapUnionallV ta.wrapper)
  let cb ← superChain n T n (unwrapUnionallV tb.wrapper)
  if cb.any (fun b => dtName? b == some aname) then return some aname
  let heighta := ca.length
  let heightb := cb.length
  let a := if heighta > heightb then ca.getD (heighta - heightb) anyType
    else unwrapUnionallV ta.wrapper
  return if dtName? a == some bname then some bname else none

/-- The supertype of `t` named `name` (`while ui.name !== ijname; ui = datatype_super(ui)`,
`Compiler/src/typelimits.jl:880-887`). -/
def superNamed (n : Nat) (T : Types) (name : String) (t : Val) : Option Val := do
  let chain ← superChain n T n t
  (chain.find? fun u => dtName? u == some name)

/-- `tuplemerge` (`Compiler/src/typelimits.jl:943-1022`). -/
def tuplemerge (n : Nat) (T : Types) (a b : Val) : Option Val := do
  if !(dtName? a == some tupleName && dtName? b == some tupleName) then failure
  let ap := a.params
  let bp := b.params
  let lar := ap.length
  let lbr := bp.length
  let va := decide (lar > 0) && (ap.getLast?.map Val.isVararg).getD false
  let vb := decide (lbr > 0) && (bp.getLast?.map Val.isVararg).getD false
  let (lt, vt) := if lar == lbr && !va && !vb then (lar, false) else (0, true)
  let mut p : Array Val := #[]
  for i in List.range lt do
    let ui ← unionRun n T [ap[i]!, bp[i]!]
    p := p.push (if (← issimpleenoughtype n T ui) then ui else anyType)
  if vt then
    let mut tail : Val := .bottom
    for loopB in [false, true] do
      let src := if loopB then bp else ap
      for i in List.range' lt (src.length - lt) do
        let mut ti := stripTypevarUb (unwrapvaV src[i]!)
        let hasfree := ti.hasFreeTypevars
        let notSubTail ← if hasfree then pure true else do
          let s ← subtypeRun n T ti tail
          pure !s
        if notSubTail then
          let tailSubTi ← if hasfree then pure false else subtypeRun n T tail ti
          if tailSubTi then
            tail := ti
          else
            match unwrapUnionallV tail with
            | .datatype nm _ =>
              let wr := (← lookupTypename T nm).wrapper
              if (← subtypeRun n T tail wr) then
                tail := wr
                if !(← subtypeRun n T ti tail) then
                  match unwrapUnionallV ti with
                  | .datatype nm' _ =>
                    let wr' := (← lookupTypename T nm').wrapper
                    if (← subtypeRun n T ti wr') then
                      ti := wr'
                      if (← subtypeRun n T tail ti) then tail := ti
                      else tail := anyType
                    else tail := anyType
                  | _ => tail := anyType
              else tail := anyType
            | _ => tail := anyType
        if tail == anyType then return anytupleType
    if tail == .bottom then failure
    let simple ← issimpleenoughtype n T tail
    if !simple || tail == anyType then
      p := p.push (.vararg none none)
      if lt == 0 then return anytupleType
    else
      p := p.push (.vararg (some tail) none)
  return .datatype tupleName p.toList

/-- `tmerge_types_slow` (`Compiler/src/typelimits.jl:818-940`). -/
def tmergeTypesSlow (n : Nat) (T : Types) (typea typeb : Val) : Option Val := do
  let mut types : Array Val := (uniontypes typea ++ uniontypes typeb).toArray
  let mut typenames : Array String := #[]
  let mut allDatatypes := true
  for ti in types do
    match unwrapUnionallV ti with
    | .datatype name _ =>
      let tn ← lookupTypename T name
      if !(← subtypeRun n T ti tn.wrapper) then return anyType
      typenames := typenames.push name
    | uw =>
      if isTypeV uw then
        typenames := typenames.push typeEqName
        allDatatypes := false
      else return anyType
  let u ← unionRun n T types.toList
  if (← issimpleenoughtype n T u) then return u
  if !allDatatypes then return anyType
  let mut simplify : Array Bool := (List.replicate types.size false).toArray
  for i in List.range types.size do
    if typenames[i]! == anyName then continue
    let ti := types[i]!
    for j in List.range' (i + 1) (types.size - (i + 1)) do
      if typenames[j]! == anyName then continue
      match (← tnameIntersect n T typenames[i]! typenames[j]!) with
      | none => pure ()
      | some ijname =>
        let tj := types[j]!
        let tij ← subtypeRun n T ti tj
        if tij then
          types := types.set! i .bottom
          typenames := typenames.set! i anyName
          simplify := (simplify.set! i false).set! j true
          break
        let tji ← subtypeRun n T tj ti
        if tji then
          types := types.set! j .bottom
          typenames := typenames.set! j anyName
          simplify := (simplify.set! j false).set! i true
        else
          let mut widen := anyType
          if ijname == tupleName then
            let w ← tuplemerge n T (unwrapUnionallV ti) (unwrapUnionallV tj)
            let w ← rewrapUnionallBase n T w ti
            widen ← rewrapUnionallBase n T w tj
            simplify := simplify.set! j false
          else
            let wr := (← lookupTypename T ijname).wrapper
            let uw := unwrapUnionallV wr
            let ui ← superNamed n T ijname (unwrapUnionallV ti)
            let uj ← superNamed n T ijname (unwrapUnionallV tj)
            let mut p : Array Val := #[]
            let usep := true
            widen := wr
            for k in List.range uw.params.length do
              let uik ← ui.params[k]?
              let ujk ← uj.params[k]?
              if uik == ujk && !uik.hasFreeTypevars then p := p.push uik
              else p := p.push uw.params[k]!
            if usep then
              let applied ← applyTypeParams n T wr p.toList
              widen ← rewrapUnionallBase n T applied wr
              if !(← subtypeRun n T widen wr) then widen := wr
            simplify := simplify.set! j (!usep)
          types := types.set! i .bottom
          typenames := typenames.set! i anyName
          simplify := simplify.set! i false
          types := types.set! j widen
          typenames := typenames.set! j ijname
          break
  for i in List.range types.size do
    if !simplify[i]! then continue
    let ti := types[i]!
    if (← issimpleenoughtype n T ti) then continue
    if typenames[i]! == tupleName then
      let tip := (unwrapUnionallV ti).params
      let mut p : Array Val := #[]
      for ui in tip do
        if (← issimpleenoughtype n T (unwrapvaV ui)) then p := p.push ui
        else if ui.isVararg then p := p.push (.vararg none none)
        else p := p.push anyType
      types := types.set! i (← rewrapUnionallBase n T (.datatype tupleName p.toList) ti)
    else
      types := types.set! i (← lookupTypename T typenames[i]!).wrapper
  unionRun n T types.toList

/-- `valid_as_lattice` (`Compiler/src/typeutils.jl:59-81`); the first line
`x === Bottom && false` is a no-op in Julia and is mirrored as one. -/
def validAsLattice (n : Nat) (T : Types) : Val → Bool → Option Bool
  | .typevar _ _ _ ub, astag => validAsLattice n T ub astag
  | x, astag => do
    match unwrapUnionallV x with
    | .union .. => return true
    | .typeeq p | .typeegal p => return (p.isType || p.isTypevar)
    | dt@(.datatype name _) =>
      if astag then
        let tn ← lookupTypename T name
        if !tn.abstract then return (← hasConcreteSubtypeRun n T dt)
      return true
    | _ => return false

/-! ## Join and meet -/

/-- The tfuncs `tmerge`/`tmeet` call, which need field declarations the C model lacks.
Indices are 1-based as in Julia. -/
structure FieldOps where
  /-- `getfield_tfunc(𝕃, s, Const(i))` (`Compiler/src/tfuncs.jl:1183`). -/
  getfield : Lattice → Abs → Nat → Option Abs
  /-- `fieldtype(t, i)` (`base/runtime_internals.jl`). -/
  fieldtype : Val → Nat → Option Val
  /-- `fieldcount(t)` (`base/runtime_internals.jl:1462-1487`). -/
  fieldcount : Val → Option Nat
  /-- `datatype_min_ninitialized(t)` (`base/runtime_internals.jl`). -/
  minNinitialized : Val → Option Nat
  /-- `tuple_tfunc(𝕃, argtypes)` (`Compiler/src/tfuncs.jl:2305`). -/
  tuple : Lattice → List Abs → Option Abs

/-- `union_causes` (`Compiler/src/typelimits.jl:427-435`). -/
def unionCauses (ca cb : List Nat) : List Nat :=
  if idSetSubset ca cb then cb else if idSetSubset cb ca then ca else idSetUnion ca cb

/-- `merge_causes` (`Compiler/src/typelimits.jl:437-448`). -/
def mergeCauses (ca cb : List Nat) : List Nat :=
  if idSetSize ca < idSetSize cb then ca
  else if idSetSize cb < idSetSize ca then cb
  else idSetUnion ca cb

/-- The `then`/`else` types and slot data of a conditional. -/
def condThen : Abs → Abs
  | .conditional _ _ tt _ _ | .interConditional _ tt _ => tt
  | _ => absBottom

def condElse : Abs → Abs
  | .conditional _ _ _ ee _ | .interConditional _ _ ee => ee
  | _ => absBottom

/-- `Conditional(c.slot, c.ssadef, tt, ee)` / `InterConditional(c.slot, tt, ee)` for the
same slot as `c`, through the respective constructor. -/
def condLike (c tt ee : Abs) : Option Abs :=
  match c with
  | .conditional s d _ _ _ => mkConditional s d tt ee false
  | .interConditional s _ _ => some (.interConditional s tt ee)
  | _ => none

/-- The `vartyp`/`fldtyp` of an alias. -/
def aliasVartyp : Abs → Abs
  | .mustAlias _ _ _ vt _ | .interMustAlias _ _ vt _ => vt
  | _ => absBottom

def aliasFldtyp : Abs → Abs
  | .mustAlias _ _ _ _ ft | .interMustAlias _ _ _ ft => ft
  | _ => absBottom

mutual
/-- `tmerge` over the lattice stack (`Compiler/src/typelimits.jl:501-789`). -/
def tmerge (fuel n : Nat) (T : Types) (F : FieldOps) (L : Lattice) (a b : Abs) : Option Abs :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match L with
    | .inference p =>
      -- `Compiler/src/typelimits.jl:501-507`
      match a, b with
      | .limited .., _ | _, .limited .. => tmergeLimited fuel n T F L p a b
      | _, _ => tmerge fuel n T F p a b
    | .conditionals p => tmergeCond fuel n T F p true a b
    | .interConditionals p => tmergeCond fuel n T F p false a b
    | .mustAliases p => tmergeAlias fuel n T F p true a b
    | .interMustAliases p => tmergeAlias fuel n T F p false a b
    | .partials p => tmergePartials fuel n T F L p a b
    | .consts p =>
      -- `Compiler/src/typelimits.jl:763-773`
      let isCP : Abs → Bool := fun x => match x with
        | .const _ | .partialTypeVar .. => true
        | _ => false
      let acp := isCP a
      let bcp := isCP b
      if acp && bcp && a == b then some a
      else
        let a' := if acp then widenlatticeElem p a else a
        let b' := if bcp then widenlatticeElem p b else b
        tmerge fuel n T F p a' b'
    | .jlType => tmergeJL fuel n T F a b
termination_by structural fuel

/-- `tmerge(lattice::JLTypeLattice, typea::AnyType, typeb::AnyType)`
(`Compiler/src/typelimits.jl:775-789`). -/
def tmergeJL (fuel n : Nat) (T : Types) (F : FieldOps) (a b : Abs) : Option Abs :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match a, b with
    | .ty ta, .ty tb => do
      if !(ta.isType && tb.isType) then failure
      let act ← isConcreteRun T ta
      let bct ← isConcreteRun T tb
      if act && bct && ta == tb then return a
      if (act || isTypeV ta) && (bct || isTypeV tb) then
        return .ty (← unionRun n T [ta, tb])
      match (← tmergeFastPath fuel n T F .jlType a b) with
      | some r => return r
      | none => return .ty (← tmergeTypesSlow n T ta tb)
    | _, _ => none

/-- `issimplertype` (`Compiler/src/typelimits.jl:342-411`). -/
def issimplertype (fuel n : Nat) (T : Types) (F : FieldOps) (L : Lattice) (a b : Abs) :
    Option Bool :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    match a, b with
    | .limited .., _ | _, .limited .. => failure
    | _, _ => pure ()
    if a == b then return true
    match a with
    | .partialStruct aty au af =>
      if !(← issimplertype fuel n T F L (.ty aty) (.ty (widenconst b))) then return false
      match b with
      | .const _ | .partialStruct .. =>
        let nb ← nInitialized b
        if ¬ (pstructNInitialized au ≤ nb) then failure
      | _ => return false
      for i in List.range af.length do
        let ai := unwrapvaAbs af[i]!
        let bi ← F.fieldtype aty (i + 1)
        if (← isLatticeEqual fuel n T L ai (.ty bi)) then continue
        match typenameOf (widenconst ai) with
        | .const nm =>
          let w := (← lookupTypename T nm).wrapper
          if (← isLatticeEqual fuel n T L ai (.ty w)) then continue
        | _ => pure ()
        let bi' ← F.getfield L b (i + 1)
        if (← isLatticeEqual fuel n T L ai bi') then continue
        return false
      return true
    | .ty t =>
      if t.isType then issimpleenoughtype n T t else return true
    | .conditional .. | .interConditional .. =>
      match b with
      | .const _ => return true
      | _ => pure ()
      let sameKind := match a, b with
        | .conditional .., .conditional .. | .interConditional .., .interConditional .. => true
        | _, _ => false
      if !sameKind then return false
      if !isSameConditionals a b then return false
      if !(← issimplertype fuel n T F L (condThen a) (condThen b)) then return false
      if !(← issimplertype fuel n T F L (condElse a) (condElse b)) then return false
      return true
    | .mustAlias .. | .interMustAlias .. =>
      let sameKind := match a, b with
        | .mustAlias .., .mustAlias .. | .interMustAlias .., .interMustAlias .. => true
        | _, _ => false
      if !sameKind then return false
      if !(← issubalias fuel n T b a) then return false
      if !(← issimplertype fuel n T F L (aliasVartyp a) (aliasVartyp b)) then return false
      if !(← issimplertype fuel n T F L (aliasFldtyp a) (aliasFldtyp b)) then return false
      return true
    | .partialOpaque .. => return false
    | .partialTask fa =>
      match b with
      | .partialTask fb => issimplertype fuel n T F L fa fb
      | _ => return false
    | _ => return true
termination_by structural fuel

/-- `tmerge_fast_path` (`Compiler/src/typelimits.jl:413-425`); `some none` is `nothing`. -/
def tmergeFastPath (fuel n : Nat) (T : Types) (F : FieldOps) (L : Lattice) (a b : Abs) :
    Option (Option Abs) :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    if a == absBottom then return some b
    if b == absBottom then return some a
    if a == b then return some a
    let suba ← sub fuel n T L a b
    if suba then
      if (← issimplertype fuel n T F L b a) then return some b
    let subb ← sub fuel n T L b a
    if suba && subb then return some a
    if subb then
      if (← issimplertype fuel n T F L a b) then return some a
    return none

/-- `tmerge_limited` (`Compiler/src/typelimits.jl:450-499`); `self` is the
`InferenceLattice`, `p` its parent. -/
def tmergeLimited (fuel n : Nat) (T : Types) (F : FieldOps) (self p : Lattice) (a b : Abs) :
    Option Abs :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    if a == absBottom then return b
    if b == absBottom then return a
    match a, b with
    | .limited ta ca, .limited tb cb =>
      let suba ← sub fuel n T self ta tb
      let subb ← sub fuel n T self tb ta
      if suba && subb then return (← mkLimited tb (some (mergeCauses ca cb)))
      let mut causes : Option (List Nat) := none
      if suba then
        if (← issimplertype fuel n T F self tb ta) then return (← mkLimited tb (some cb))
        causes := some cb
      else if subb then
        causes := some ca
      else
        causes := some (unionCauses ca cb)
      if suba && subb then return (← mkLimited ta causes)
      if subb then
        if (← issimplertype fuel n T F self ta tb) then return (← mkLimited ta causes)
      mkLimited (← tmerge fuel n T F p ta tb) causes
    | _, _ =>
      let (la, other) := match b with
        | .limited .. => (b, a)
        | _ => (a, b)
      let .limited ta ca := la | failure
      let mut causes : Option (List Nat) := some ca
      let suba ← sub fuel n T self ta other
      if suba then
        if (← issimplertype fuel n T F self other ta) then return other
        causes := none
      let subb ← sub fuel n T self other ta
      if suba && subb then return (← mkLimited ta causes)
      if subb then
        if (← issimplertype fuel n T F self ta other) then return (← mkLimited ta causes)
      mkLimited (← tmerge fuel n T F p ta other) causes
termination_by structural fuel

/-- `tmerge(lattice::ConditionalsLattice / InterConditionalsLattice, ...)`
(`Compiler/src/typelimits.jl:509-587`). -/
def tmergeCond (fuel n : Nat) (T : Types) (F : FieldOps) (p : Lattice) (isLocal : Bool)
    (a b : Abs) : Option Abs :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    let isC : Abs → Bool := fun x => match x with
      | .conditional .. => isLocal
      | .interConditional .. => !isLocal
      | _ => false
    let mut a := a
    let mut b := b
    if isC a then
      if let .const v := b then
        match valAsBool v with
        | some true => b ← condLike a absAny absBottom
        | some false => b ← condLike a absBottom absAny
        | none => pure ()
    if isC b then
      if let .const v := a then
        match valAsBool v with
        | some true => a ← condLike b absAny absBottom
        | some false => a ← condLike b absBottom absAny
        | none => pure ()
    if isC a && isC b then
      if isSameConditionals a b then
        let tt ← tmerge fuel n T F p (condThen a) (condThen b)
        let ee ← tmerge fuel n T F p (condElse a) (condElse b)
        if !(tt == ee) then return (← condLike a tt ee)
      match maybeExtractConstBool a with
      | some bv =>
        if maybeExtractConstBool b == some bv then return absConstBool bv
      | none => pure ()
      return absBool
    if isC a then
      if b == absBottom then return a
      a := widenconditional a
    else if isC b then
      if a == absBottom then return b
      b := widenconditional b
    tmerge fuel n T F p a b
termination_by structural fuel

/-- `tmerge(𝕃::AnyMustAliasesLattice, ...)` (`Compiler/src/typelimits.jl:589-607`). -/
def tmergeAlias (fuel n : Nat) (T : Types) (F : FieldOps) (p : Lattice) (isLocal : Bool)
    (a b : Abs) : Option Abs :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    let isM : Abs → Bool := fun x => match x with
      | .mustAlias .. => isLocal
      | .interMustAlias .. => !isLocal
      | _ => false
    let mut a := a
    let mut b := b
    if isM a then
      if b == absBottom then return a
      if isM b && isSameAlias a b &&
          widenconst (aliasVartyp a) == widenconst (aliasVartyp b) then
        let vt ← tmerge fuel n T F p (aliasVartyp a) (aliasVartyp b)
        let ft ← tmerge fuel n T F p (aliasFldtyp a) (aliasFldtyp b)
        return (← updateMustalias a vt ft)
      a := widenmustalias a
    if isM b then
      if a == absBottom then return b
      b := widenmustalias b
    tmerge fuel n T F p a b
termination_by structural fuel

/-- `tmerge_partial_struct` (`Compiler/src/typelimits.jl:611-700`); `some none` is
`nothing`. `tmerge_field` is `nothing` for every standard layer
(`Compiler/src/abstractlattice.jl:139-142`). -/
def tmergePartialStruct (fuel n : Nat) (T : Types) (F : FieldOps) (L : Lattice) (a b : Abs) :
    Option (Option Abs) :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    let aty := widenconst a
    let bty := widenconst b
    if !(aty == bty && !isTypeV aty) then return none
    let nflds ← match a, b with
      | .partialStruct _ _ af, .partialStruct _ _ bf =>
        if af.length != bf.length then failure else pure af.length
      | .partialStruct _ _ af, _ => pure af.length
      | _, .partialStruct _ _ bf => pure bf.length
      | _, _ => F.fieldcount aty
    if nflds == 0 then return none
    let mut undefs : Array (Option Bool) := (List.replicate nflds none).toArray
    let mut fields : Array Abs := #[]
    let fldmin ← F.minNinitialized aty
    let na ← nInitialized a
    let nb ← nInitialized b
    let mut anyrefine : Bool := decide (min na nb > fldmin)
    let uaty := unwrapUnionallV aty
    for i in List.range nflds do
      if i + 1 == nflds && uaty.isVaTuple then
        fields := fields.push (.ty (← uaty.params.getLast?))
        continue
      let ai ← F.getfield L a (i + 1)
      let bi ← F.getfield L b (i + 1)
      let ft ← F.fieldtype aty (i + 1)
      let e1 ← isLatticeEqual fuel n T L ai bi
      let e2 ← if e1 then pure true else isLatticeEqual fuel n T L ai (.ty ft)
      let mut tyi := ai
      if e2 then
        tyi := ai
      else
        let e3 ← isLatticeEqual fuel n T L bi (.ty ft)
        if e3 then
          tyi := bi
        else
          match typenameOf (widenconst ai) with
          | .const nm =>
            if typenameOf (widenconst bi) == .const nm then
              let wr := (← lookupTypename T nm).wrapper
              tyi := .ty (← intersectRun n T ft wr)
            else
              tyi := .ty ft
          | _ => tyi := .ty ft
      fields := fields.push tyi
      match a, b with
      | .partialStruct _ au _, .partialStruct _ bu _ =>
        let aui ← au[i]?
        let bui ← bu[i]?
        if aui == bui then undefs := undefs.set! i aui
      | .partialStruct _ au _, .const bv =>
        let aui ← au[i]?
        let bd ← valIsdefined bv (i + 1)
        if aui == some (!bd) then undefs := undefs.set! i aui
      | .const av, .partialStruct _ bu _ =>
        let bui ← bu[i]?
        let ad ← valIsdefined av (i + 1)
        if some (!ad) == bui then undefs := undefs.set! i bui
      | .const av, .const bv =>
        let ad ← valIsdefined av (i + 1)
        let bd ← valIsdefined bv (i + 1)
        if ad == bd then undefs := undefs.set! i (some !ad)
      | _, _ => failure
      if !anyrefine then
        if hasNontrivialExtendedInfo T L tyi then anyrefine := true
        else anyrefine ← notSup fuel n T L tyi (.ty ft)
    if anyrefine then
      return some (← mkPartialStruct aty undefs.toList fields.toList)
    return none

/-- `tmerge(lattice::PartialsLattice, ...)` (`Compiler/src/typelimits.jl:702-761`). -/
def tmergePartials (fuel n : Nat) (T : Types) (F : FieldOps) (self p : Lattice) (a b : Abs) :
    Option Abs :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    match (← tmergeFastPath fuel n T F self a b) with
    | some r => return r
    | none => pure ()
    let isPS : Abs → Bool := fun x => match x with
      | .partialStruct .. => true
      | _ => false
    let isCst : Abs → Bool := fun x => match x with
      | .const _ => true
      | _ => false
    let aps := isPS a
    let bps := isPS b
    if (aps || isCst a) && (bps || isCst b) then
      if a == b then return a
      match (← tmergePartialStruct fuel n T F self a b) with
      | some r => return r
      | none => pure ()
    let mut a := a
    let mut b := b
    if aps then a := widenlatticeElem p a
    if bps then b := widenlatticeElem p b
    match a, b with
    | .partialOpaque aty ae ap as_, .partialOpaque bty be bp bs =>
      if (← typesEqualRun n T aty bty) then
        if !(as_ == bs && ap == bp) then return .ty aty
        return .partialOpaque aty (← tmerge fuel n T F self ae be) ap as_
      a := .ty aty
      b := .ty bty
    | .partialOpaque .., _ => a := widenlatticeElem p a
    | _, .partialOpaque .. => b := widenlatticeElem p b
    | _, _ => pure ()
    match a, b with
    | .partialTask fa, .partialTask fb =>
      let m ← tmerge fuel n T F self fa fb
      if m == absAny then return .ty taskType
      return .partialTask m
    | .partialTask _, _ => a := .ty taskType
    | _, .partialTask _ => b := .ty taskType
    | _, _ => pure ()
    tmerge fuel n T F p a b
termination_by structural fuel
end

/-- `tmeet` over the lattice stack (`Compiler/src/typelattice.jl:644-727`,
`Compiler/src/abstractlattice.jl:110-114`). -/
def tmeet (fuel n : Nat) (T : Types) (F : FieldOps) (L : Lattice) (v : Abs) (t : Val) :
    Option Abs :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match L with
    | .partials p =>
      -- `Compiler/src/typelattice.jl:644-683`
      match v with
      | .partialStruct _ _ vf => do
        if t.hasFreeTypevars then return v
        let widev := widenconst v
        let ti ← intersectRun n T widev t
        if ti == widev then return v
        if !(← validAsLattice n T ti true) then return absBottom
        if (← subtypeRun n T widev anytupleType) then
          let mut newFields : Array Abs := #[]
          for i in List.range vf.length do
            let vfi := vf[i]!
            if isvarargAbs vfi then
              newFields := newFields.push vfi
            else
              let g ← F.getfield L (.ty t) (i + 1)
              let nfi ← tmeet fuel n T F L vfi (widenconst g)
              newFields := newFields.push nfi
              if nfi == absBottom then return absBottom
          return (← F.tuple L newFields.toList)
        tmeet fuel n T F p (.ty widev) t
      | .partialOpaque _ env par src => do
        if t.hasFreeTypevars then return v
        let widev := widenconst v
        if (← subtypeRun n T widev t) then return v
        let ti ← intersectRun n T widev t
        if !(← validAsLattice n T ti true) then return absBottom
        return .partialOpaque ti env par src
      | .partialTask _ => do
        if t.hasFreeTypevars then return v
        return if (← subtypeRun n T taskType t) then v else absBottom
      | _ => tmeet fuel n T F p v t
    | .consts p =>
      -- `Compiler/src/typelattice.jl:685-693`
      match v with
      | .const c => do
        if !t.hasFreeTypevars then
          if !(← isaRun n T c t) then return absBottom
        return v
      | _ => tmeet fuel n T F p (.ty (widenconstSplit v)) t
    | .conditionals p =>
      -- `Compiler/src/typelattice.jl:695-703`
      match v with
      | .conditional .. => do
        if !(← subtypeRun n T boolType t) then return absBottom
        return v
      | _ => tmeet fuel n T F p v t
    | .mustAliases p | .interMustAliases p =>
      -- `Compiler/src/typelattice.jl:705-715`
      if L.isValidNorec v then do
        let fld ← tmeet fuel n T F p (aliasFldtyp v) t
        if fld == absBottom then return absBottom
        if isalreadyconst T fld then return fld
        updateMustalias v (aliasVartyp v) fld
      else tmeet fuel n T F p v t
    | .inference p =>
      -- `Compiler/src/typelattice.jl:717-721`
      match v with
      | .limited .. => none
      | _ => tmeet fuel n T F p v t
    | .interConditionals p =>
      -- `Compiler/src/typelattice.jl:723-727`
      match v with
      | .conditional .. | .interConditional .. => none
      | _ => tmeet fuel n T F p v t
    | .jlType =>
      -- `Compiler/src/abstractlattice.jl:110-114`
      match v with
      | .ty a => do
        let ti ← intersectRun n T a t
        if !(← validAsLattice n T ti true) then return absBottom
        return .ty ti
      | _ => none
termination_by structural fuel

end JuliaLean.CompilerChecks
