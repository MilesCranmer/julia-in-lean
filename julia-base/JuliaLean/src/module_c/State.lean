/-!
State of the binding model: what `src/module.c` reads and writes when it resolves a global name.

* A binding (`jl_binding_t`) is named by its module and symbol (`BId`). A partition
  (`jl_binding_partition_t`) is a value with an identity `id`, so `===` on partitions is equality
  of ids. The chain of a binding is a list, newest first. The empty list stands for a `NULL`
  `partitions` field, and the backreference in the last partition is left out.
* `kind` is split into the partition kind and its five flags, so equality of the two is equality
  of the C `kind` field.
* Constant values are numbers. The C code compares constants with `==` on pointers in some places
  and with `jl_egal` in others. The model does not separate the two, so it describes constants for
  which they agree (symbols, small integers, types). Value `0` stands for `nothing`.
* Worlds are `Nat`, with `typemaxWorld` for `~(size_t)0`.
* One thread: locks are left out and each compare-and-swap succeeds when the value is as expected.
* Recursion and loops take a budget, and `Err.outOfBudget` means that it ran out. It is never an
  outcome of Julia: if no budget is enough, Julia hangs.
* A compiled reader of a global (`Method'`) is a method that reads one binding, with a flag that
  tells whether its code is still valid in the newest world.
-/

namespace JuliaLean.C.Module

/-- `~(size_t)0` -/
def typemaxWorld : Nat := 2 ^ 64 - 1

/-- `enum jl_partition_kind`, without the two fake kinds.

Julia source: src/julia.h:855-908 @ 66a914b83c971861d1ff169732955a965a517586
```julia
enum jl_partition_kind {
    // Constant: This binding partition is a constant declared using `const _ = ...`
    //  ->restriction holds the constant value
    PARTITION_KIND_CONST        = 0x0,
    // Import Constant: This binding partition is a constant declared using `import A`
    //  ->restriction holds the constant value
    PARTITION_KIND_CONST_IMPORT = 0x1,
    // Global: This binding partition is a global variable. It was declared either using
    // `global x::T` or implicitly through a syntactic global assignment.
    //  -> restriction holds the type restriction
    PARTITION_KIND_GLOBAL       = 0x2,
    // Implicit: The binding was a global, implicitly imported from a `using`'d module.
    //  ->restriction holds the ultimately imported global binding
    PARTITION_KIND_IMPLICIT_GLOBAL     = 0x3,
    // Implicit: The binding was a constant, implicitly imported from a `using`'d module.
    //  ->restriction holds the ultimately imported constant value
    PARTITION_KIND_IMPLICIT_CONST     = 0x4,
    // Explicit: The binding was explicitly `using`'d by name
    //  ->restriction holds the imported binding
    PARTITION_KIND_EXPLICIT     = 0x5,
    // Imported: The binding was explicitly `import`'d by name
    //  ->restriction holds the imported binding
    PARTITION_KIND_IMPORTED     = 0x6,
    // Failed: We attempted to import the binding, but the import was ambiguous
    //  ->restriction is NULL.
    PARTITION_KIND_FAILED       = 0x7,
    // Declared: The binding was declared using `global` or similar. This acts in most ways like
    // PARTITION_KIND_GLOBAL with an `Any` restriction, except that it may be redefined to a stronger
    // binding like `const` or an explicit import.
    //  ->restriction is NULL.
    PARTITION_KIND_DECLARED     = 0x8,
    // Guard: The binding was looked at, but no global or import was resolved at the time
    //  ->restriction is NULL.
    PARTITION_KIND_GUARD        = 0x9,
    // Undef Constant: This binding partition is a constant declared using `const`, but
    // without a value.
    //  ->restriction is NULL
    PARTITION_KIND_UNDEF_CONST  = 0xa,
    // Backated constant. A constant that was backdated for compatibility. In all other
    // ways equivalent to PARTITION_KIND_CONST, but prints a warning on access
    PARTITION_KIND_BACKDATED_CONST = 0xb,
    // Cyclic: Like _EXPLICIT and _IMPORTED, but following the imports from ->restriction leads back
    // to this binding, so there is nothing that it could refer to and it is undefined. In each cycle
    // of imports, exactly one partition has one of these kinds, and lookups end there. When one of
    // the others changes, it is replaced by a regular import (see jl_resolve_import_cycle).
    //  ->restriction holds the binding that it was imported from
    PARTITION_KIND_CYCLIC_EXPLICIT = 0xc,
    PARTITION_KIND_CYCLIC_IMPORTED = 0xd,

    // This is not a real binding kind, but can be used to ask for a re-resolution
    // of the implicit binding kind
    PARTITION_FAKE_KIND_IMPLICIT_RECOMPUTE = 0xe,
    PARTITION_FAKE_KIND_CYCLE = 0xf
};
```
-/
inductive Kind where
  | const | constImport | global | implicitGlobal | implicitConst | explicit | imported | failed
  | declared | guard | undefConst | backdatedConst | cyclicExplicit | cyclicImported
  deriving DecidableEq, Repr, Inhabited

/-- The bits of `PARTITION_MASK_FLAG`.

Julia source: src/julia.h:910-932 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static const uint8_t PARTITION_MASK_KIND = 0x0f;
static const uint16_t PARTITION_MASK_FLAG = 0x1f0;

//// These are flags that get anded into the above
//
// _EXPORTED: This binding partition is exported. In the world ranges covered by this partitions,
// other modules that `using` this module, may implicit import this binding.
static const uint8_t PARTITION_FLAG_EXPORTED       = 0x10;
// _DEPRECATED: This binding partition is deprecated. It is considered weak for the purposes of
// implicit import resolution.
static const uint8_t PARTITION_FLAG_DEPRECATED     = 0x20;
// _DEPWARN: This binding partition will print a deprecation warning on access. Note that _DEPWARN
// implies _DEPRECATED. However, the reverse is not true. Such bindings are usually used for functions,
// where calling the function itself will provide a (better) deprecation warning/error.
static const uint8_t PARTITION_FLAG_DEPWARN        = 0x40;
// _IMPLICITLY_EXPORTED: This binding partition is implicitly exported via @reexport. Unlike _EXPORTED,
// this flag is set during implicit resolution and can be removed if the resolution changes.
static const uint8_t PARTITION_FLAG_IMPLICITLY_EXPORTED = 0x80;
// _IMPLICITLY_DEPRECATED: The _DEPRECATED/_DEPWARN flags on this partition were set by
// implicit resolution from the imported binding, rather than set explicitly on this binding.
// Like _IMPLICITLY_EXPORTED, it is recomputed on re-resolution, and it does not survive
// replacement of the partition by a definition or an explicit import.
static const uint16_t PARTITION_FLAG_IMPLICITLY_DEPRECATED = 0x100;
```
-/
structure Flags where
  exported : Bool := false
  deprecated : Bool := false
  depwarn : Bool := false
  implExported : Bool := false
  implDeprecated : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The `jl_bkind_*` predicates.

Julia source: src/julia_internal.h:1243-1290 @ 66a914b83c971861d1ff169732955a965a517586
```julia
STATIC_INLINE int jl_bkind_is_some_cyclic_import(enum jl_partition_kind kind) JL_NOTSAFEPOINT {
    return kind == PARTITION_KIND_CYCLIC_EXPLICIT || kind == PARTITION_KIND_CYCLIC_IMPORTED;
}

STATIC_INLINE int jl_bkind_is_some_import(enum jl_partition_kind kind) JL_NOTSAFEPOINT {
    return kind == PARTITION_KIND_IMPLICIT_CONST || kind == PARTITION_KIND_IMPLICIT_GLOBAL || kind == PARTITION_KIND_EXPLICIT || kind == PARTITION_KIND_IMPORTED || jl_bkind_is_some_cyclic_import(kind);
}

// Whether this is an explicit import that lookups follow, which excludes cyclic ones.
STATIC_INLINE int jl_bkind_is_some_explicit_import(enum jl_partition_kind kind) JL_NOTSAFEPOINT {
    return kind == PARTITION_KIND_EXPLICIT || kind == PARTITION_KIND_IMPORTED;
}

// Whether the partition's restriction is another `jl_binding_t` that an access must still
// walk to. Its negation is a leaf partition: one whose restriction is the binding's own value or declared type,
// so an access needs no further resolution.
// Equivalently, this is any `jl_bkind_is_some_import(kind)` other than a constant or a cyclic import.
STATIC_INLINE int jl_bkind_is_some_binding_import(enum jl_partition_kind kind) JL_NOTSAFEPOINT {
    return kind == PARTITION_KIND_IMPLICIT_GLOBAL || jl_bkind_is_some_explicit_import(kind);
}

STATIC_INLINE int jl_bkind_is_some_guard(enum jl_partition_kind kind) JL_NOTSAFEPOINT {
    return kind == PARTITION_KIND_FAILED || kind == PARTITION_KIND_GUARD;
}

// Whether the partition is a global variable: one accessed through the binding's own value
// slot (typed for PARTITION_KIND_GLOBAL, `Any` for a weakly-declared one). Every other kind
// has its value stored on the partition itself (a constant), by another binding (an import), or
// has none (a guard, a cyclic import).
STATIC_INLINE int jl_bkind_is_some_global(enum jl_partition_kind kind) JL_NOTSAFEPOINT {
    return kind == PARTITION_KIND_GLOBAL || kind == PARTITION_KIND_DECLARED;
}

STATIC_INLINE int jl_bkind_is_some_implicit(enum jl_partition_kind kind) JL_NOTSAFEPOINT {
    return kind == PARTITION_KIND_IMPLICIT_CONST || kind == PARTITION_KIND_IMPLICIT_GLOBAL || jl_bkind_is_some_guard(kind);
}

STATIC_INLINE int jl_bkind_is_some_constant(enum jl_partition_kind kind) JL_NOTSAFEPOINT {
    return kind == PARTITION_KIND_IMPLICIT_CONST || kind == PARTITION_KIND_CONST || kind == PARTITION_KIND_CONST_IMPORT || kind == PARTITION_KIND_UNDEF_CONST || kind == PARTITION_KIND_BACKDATED_CONST;
}

STATIC_INLINE int jl_bkind_is_defined_constant(enum jl_partition_kind kind) JL_NOTSAFEPOINT {
    return kind == PARTITION_KIND_IMPLICIT_CONST || kind == PARTITION_KIND_CONST || kind == PARTITION_KIND_CONST_IMPORT || kind == PARTITION_KIND_BACKDATED_CONST;
}

STATIC_INLINE int jl_bkind_is_real_constant(enum jl_partition_kind kind) JL_NOTSAFEPOINT {
    return kind == PARTITION_KIND_IMPLICIT_CONST || kind == PARTITION_KIND_CONST || kind == PARTITION_KIND_CONST_IMPORT;
}
```
-/
def Kind.isCyclicImport : Kind → Bool
  | .cyclicExplicit | .cyclicImported => true
  | _ => false

@[inherit_doc Kind.isCyclicImport]
def Kind.isSomeImport : Kind → Bool
  | .implicitConst | .implicitGlobal | .explicit | .imported | .cyclicExplicit | .cyclicImported => true
  | _ => false

@[inherit_doc Kind.isCyclicImport]
def Kind.isExplicitImport : Kind → Bool
  | .explicit | .imported => true
  | _ => false

@[inherit_doc Kind.isCyclicImport]
def Kind.isBindingImport : Kind → Bool
  | .implicitGlobal | .explicit | .imported => true
  | _ => false

@[inherit_doc Kind.isCyclicImport]
def Kind.isGuard : Kind → Bool
  | .failed | .guard => true
  | _ => false

@[inherit_doc Kind.isCyclicImport]
def Kind.isGlobal : Kind → Bool
  | .global | .declared => true
  | _ => false

@[inherit_doc Kind.isCyclicImport]
def Kind.isImplicit : Kind → Bool
  | .implicitConst | .implicitGlobal | .failed | .guard => true
  | _ => false

@[inherit_doc Kind.isCyclicImport]
def Kind.isConstant : Kind → Bool
  | .implicitConst | .const | .constImport | .undefConst | .backdatedConst => true
  | _ => false

@[inherit_doc Kind.isCyclicImport]
def Kind.isDefinedConstant : Kind → Bool
  | .implicitConst | .const | .constImport | .backdatedConst => true
  | _ => false

@[inherit_doc Kind.isCyclicImport]
def Kind.isRealConstant : Kind → Bool
  | .implicitConst | .const | .constImport => true
  | _ => false

/-- `jl_bpart_is_exported(flags)`

Julia source: src/julia_internal.h:1327-1329 @ 66a914b83c971861d1ff169732955a965a517586
```julia
STATIC_INLINE int jl_bpart_is_exported(size_t flags) JL_NOTSAFEPOINT {
    return (flags & (PARTITION_FLAG_EXPORTED | PARTITION_FLAG_IMPLICITLY_EXPORTED)) != 0;
}
```
-/
def Flags.isExported (f : Flags) : Bool := f.exported || f.implExported

/-- `flags & ~DEPWARN_FLAGS` -/
def Flags.clearDep (f : Flags) : Flags :=
  { f with deprecated := false, depwarn := false, implDeprecated := false }

/-- `flags & DEPWARN_FLAGS`

Julia source: src/module.c:121-121 @ 66a914b83c971861d1ff169732955a965a517586
```julia
static const size_t DEPWARN_FLAGS = PARTITION_FLAG_DEPRECATED | PARTITION_FLAG_DEPWARN | PARTITION_FLAG_IMPLICITLY_DEPRECATED;
```
-/
def Flags.dep (f : Flags) : Flags :=
  { deprecated := f.deprecated, depwarn := f.depwarn, implDeprecated := f.implDeprecated }

/-- `a | b` -/
def Flags.or (a b : Flags) : Flags :=
  { exported := a.exported || b.exported, deprecated := a.deprecated || b.deprecated,
    depwarn := a.depwarn || b.depwarn, implExported := a.implExported || b.implExported,
    implDeprecated := a.implDeprecated || b.implDeprecated }

/-- A binding, `m.name`. -/
structure BId where
  mod : Nat
  name : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The `restriction` of a partition. -/
inductive Restr where
  | null
  | val (v : Nat)
  | type (t : Nat)
  | binding (b : BId)
  deriving DecidableEq, Repr, Inhabited

structure Part where
  id : Nat
  kind : Kind
  flags : Flags
  restr : Restr
  minW : Nat
  maxW : Nat
  deriving DecidableEq, Repr, Inhabited

/-- What `b->backedges` holds: an importing binding, a method whose source reads `b`, or the code of a
method (a `CodeInstance`, with an identity). -/
inductive Edge where
  | binding (b : BId)
  | method (m : Nat)
  | code (id m : Nat)
  deriving DecidableEq, Repr, Inhabited

structure Binding where
  parts : List Part := []
  /-- `b->value`: the value of a mutable global. -/
  value : Option Nat := none
  backedges : List Edge := []
  /-- `BINDING_FLAG_PUBLICP` -/
  publicp : Bool := false
  /-- `BINDING_FLAG_ANY_IMPLICIT_EDGES` -/
  implicitEdges : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- `struct _jl_module_using`. `reexport` is the flag `JL_MODULE_USING_REEXPORT`. -/
structure Using where
  mod : Nat
  minW : Nat
  maxW : Nat
  reexport : Bool
  deriving DecidableEq, Repr, Inhabited

structure Mod where
  /-- In the order in which they were added. -/
  usings : List Using := []
  usingsBackedges : List Nat := []
  hasReexports : Bool := false
  scannedMethods : List Nat := []
  deriving DecidableEq, Repr, Inhabited

/-- A method defined in module `mod` whose body reads the binding `ref`. `valid` tells whether it has
code for the newest world. -/
structure Method' where
  mod : Nat
  ref : BId
  valid : Bool
  deriving DecidableEq, Repr, Inhabited

structure St where
  mods : List Mod
  /-- All bindings in the order they were allocated. The table of a module is the sublist of it. -/
  bindings : List (BId × Binding) := []
  /-- `jl_world_counter` -/
  world : Nat
  nextId : Nat := 0
  methods : List Method' := []
  /-- The `assert`s that failed. Only a debug build of Julia checks them, so the code goes on. -/
  failedAsserts : List String := []
  deriving DecidableEq, Repr, Inhabited

inductive Err where
  | outOfBudget
  /-- A null pointer, a missing module or binding: undefined behaviour in C. -/
  | badAccess (msg : String)
  /-- `jl_errorf` -/
  | jl (msg : String)
  /-- The `AssertionError` of a failed `@assert` in the compiler. Unlike `assert` in C, every build of
  Julia checks these. -/
  | assertion (msg : String)
  deriving DecidableEq, Repr, Inhabited

/-- C code keeps its effects when it throws, so the state survives an error. -/
abbrev M := EStateM Err St

def St.find? (s : St) (b : BId) : Option Binding := s.bindings.lookup b

def setAssoc (b : BId) (v : Binding) : List (BId × Binding) → List (BId × Binding)
  | [] => []
  | (b', v') :: rest => if b' = b then (b', v) :: rest else (b', v') :: setAssoc b v rest

def getBinding (b : BId) : M Binding := fun s =>
  match s.find? b with
  | some v => .ok v s
  | none => .error (.badAccess "binding") s

def setBinding (b : BId) (v : Binding) : M Unit :=
  modify fun s => { s with bindings := setAssoc b v s.bindings }

def modifyBinding (b : BId) (f : Binding → Binding) : M Unit := do
  setBinding b (f (← getBinding b))

def getMod (m : Nat) : M Mod := fun s =>
  match s.mods[m]? with
  | some v => .ok v s
  | none => .error (.badAccess "module") s

def modifyMod (m : Nat) (f : Mod → Mod) : M Unit :=
  modify fun s => { s with mods := s.mods.modify m f }

/-- `assert(c)` -/
def cAssert (c : Bool) (msg : String) : M Unit :=
  modify fun s => if c then s else { s with failedAsserts := msg :: s.failedAsserts }

/-- `@assert c` in Julia code -/
def jlAssert (c : Bool) (msg : String) : M Unit := if c then pure () else throw (.assertion msg)

/-- The id of a new partition. -/
def freshId : M Nat := fun s => .ok s.nextId { s with nextId := s.nextId + 1 }

/-- Does the binding exist? (`jl_get_module_binding(m, var, 0) != NULL`) -/
def hasBinding (b : BId) : M Bool := fun s => .ok (s.find? b).isSome s

/-- `jl_get_module_binding(m, var, 1)`: allocate the binding if it is missing. -/
def allocBinding (b : BId) : M Unit :=
  modify fun s =>
    match s.find? b with
    | some _ => s
    | none => { s with bindings := s.bindings ++ [(b, {})] }

/-- The bindings of module `m`, in the order of its table. -/
def St.table (s : St) (m : Nat) : List BId :=
  s.bindings.filterMap fun (b, _) => if b.mod = m then some b else none

end JuliaLean.C.Module
