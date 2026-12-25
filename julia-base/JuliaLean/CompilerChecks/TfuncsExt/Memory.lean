import JuliaLean.CompilerChecks.TfuncProperties

/-!
Runtime and inference models for `GenericMemoryRef` builtins at Julia
`f755f49a9e41380d7da126b3c1db9fe7f83dd027`.
-/

namespace JuliaLean.CompilerChecks.TfuncsExt

open JuliaLean.C JuliaLean.CompilerChecks

inductive MemoryKind where
  | notAtomic
  | atomic
  | other
  deriving Repr, BEq, DecidableEq

inductive AccessKind where
  | load
  | store
  deriving Repr, BEq, DecidableEq

inductive MemoryFailure where
  | typeError
  | atomicOrder
  | boundsError
  | undefRefError
  deriving Repr, BEq, DecidableEq

structure MemoryState where
  kind : MemoryKind
  elementType : Val
  values : List (Option Val)
  deriving Repr

structure MemoryRef where
  memory : MemoryState
  index : Nat
  deriving Repr

/-- `GenericMemoryRef{kind,T,addrspace}` as a runtime value. -/
def memoryRefVal (r : MemoryRef) : Val :=
  .imm (.datatype "Core.GenericMemoryRef"
    [.symbol (match r.memory.kind with
      | .notAtomic => "not_atomic"
      | .atomic => "atomic"
      | .other => "other"), r.memory.elementType, .module "Core"])
    [.long (Int.ofNat r.index + 1)]

/-- The source accepts these order symbols before checking them against the memory kind.

`src/builtins.c:1146-1170,2318-2424`. -/
def validOrder : AccessKind → String → Bool
  | .load, order => ["not_atomic", "unordered", "monotonic", "acquire",
      "sequentially_consistent"].contains order
  | .store, order => ["not_atomic", "unordered", "monotonic", "release",
      "sequentially_consistent"].contains order

/-- Atomicity and order check shared by `memoryrefget`, `memoryrefset!`, and
`memoryref_isassigned` (`src/builtins.c:2325-2337,2356-2368,2408-2420`). -/
def checkMemoryOrder (kind : MemoryKind) (access : AccessKind)
    (order : Val) : Except MemoryFailure Unit :=
  match order with
  | .symbol name =>
    if !validOrder access name then .error .atomicOrder
    else match kind with
      | .notAtomic => if name == "not_atomic" then .ok () else .error .atomicOrder
      | .atomic => if name == "not_atomic" then .error .atomicOrder else .ok ()
      | .other => .ok ()
  | _ => .error .typeError

/-- `jl_f_memoryrefget`, `src/builtins.c:2318-2340`, followed by
`jl_memoryrefget`, `src/genericmemory.c:336-380`. -/
def memoryrefgetRun (r : MemoryRef) (order : Val) : Except MemoryFailure Val := do
  checkMemoryOrder r.memory.kind .load order
  if r.memory.values.isEmpty then throw .boundsError
  match r.memory.values[r.index]? with
  | some (some value) => pure value
  | some none => throw .undefRefError
  | none => throw .boundsError

/-- `jl_f_memoryrefset`, `src/builtins.c:2349-2372`. The `accepted` premise is the
runtime `jl_isa(rhs, eltype)` result from `src/genericmemory.c:446-454`. -/
def memoryrefsetRun (r : MemoryRef) (value order : Val) (accepted : Bool) :
    Except MemoryFailure (Val × MemoryRef) := do
  checkMemoryOrder r.memory.kind .store order
  if r.memory.values.isEmpty || r.index ≥ r.memory.values.length then throw .boundsError
  if !accepted then throw .typeError
  let values := r.memory.values.set r.index (some value)
  pure (value, { r with memory := { r.memory with values := values } })

/-- `jl_f_memoryref_isassigned`, `src/builtins.c:2401-2424`. Empty memory returns
false after the order checks. -/
def memoryrefIsAssignedRun (r : MemoryRef) (order : Val) :
    Except MemoryFailure Val := do
  checkMemoryOrder r.memory.kind .load order
  if r.memory.values.isEmpty then return boolVal false
  return boolVal (r.memory.values[r.index]?.join.isSome)

/-- One-argument `memoryrefnew`, `src/builtins.c:2243-2255`. -/
def memoryrefnewRun (memory : MemoryState) : MemoryRef :=
  { memory := memory, index := 0 }

/-- `memoryref_elemtype`, `Compiler/src/tfuncs.jl:2473-2487`. This exact-type
branch is the source result for a closed `GenericMemoryRef{A,T,AS}`; all other
inputs widen to `Any`. -/
def memoryrefElemtypeTfunc (mem : Abs) : Abs :=
  match widenconst mem with
  | .datatype "Core.GenericMemoryRef" [_kind, elementType, _addressSpace] => .ty elementType
  | _ => absAny

/-- `memoryrefget_tfunc`, `Compiler/src/tfuncs.jl:2377-2380`. -/
def memoryrefgetTfunc (mem : Abs) : Abs := memoryrefElemtypeTfunc mem

/-- `memoryrefset!_tfunc`, `Compiler/src/tfuncs.jl:2381-2383`. The source returns
the stored argument after the compatibility test. -/
def memoryrefsetTfunc (compatible : Bool) (item : Abs) : Abs :=
  if compatible then item else absBottom

/-- `memoryref_isassigned_tfunc`, `Compiler/src/tfuncs.jl:2423-2429`. -/
def memoryrefIsAssignedTfunc (_mem : Abs) : Abs := absBool

/-- `memoryref_tfunc`, `Compiler/src/tfuncs.jl:2432-2458`, on the exact closed
`GenericMemory{A,T,AS}` branch. -/
def memoryrefnewTfunc (mem : Abs) : Abs :=
  match widenconst mem with
  | .datatype "Core.GenericMemory" [kind, elementType, addressSpace] =>
      .ty (.datatype "Core.GenericMemoryRef" [kind, elementType, addressSpace])
  | _ => .ty (.datatype "Core.GenericMemoryRef" [])

/-- Projection of `memoryref_builtin_common_typecheck`,
`Compiler/src/tfuncs.jl:2602-2605`, for exact argument types. It checks that the
order is a `Symbol`; it does not inspect the symbol value or compare it with the
memory's atomicity. -/
def memoryrefCommonTypecheck (mem order boundscheck : Abs) : Bool :=
  match widenconst mem, widenconst order, widenconst boundscheck with
  | .datatype "Core.GenericMemoryRef" _, .datatype "Core.Symbol" [],
      .datatype "Core.Bool" [] => true
  | _, _, _ => false

/-- The final `Const(false)` branch of `memoryrefop_builtin_common_nothrow`,
`Compiler/src/tfuncs.jl:2575-2599`. `undefable` is the source's element-layout
query for `memoryrefget`; it is ignored by `memoryref_isassigned`. -/
def memoryrefOpNothrow (mem order boundscheck : Abs) (undefable : Bool) : Bool :=
  memoryrefCommonTypecheck mem order boundscheck && !undefable &&
    match boundscheck with
    | .const value => valAsBool value == some false
    | _ => false

/-- General return-type promise for `memoryrefget`: every successful runtime
load lies in the inferred element type. -/
def MemoryrefGetSound : Prop :=
  ∀ (T : Types) (env : Env) (mem order _boundscheck : Abs) (r : MemoryRef)
    (runtimeOrder value : Val),
    concretizesIn T env mem (memoryRefVal r) →
    concretizesIn T env order runtimeOrder →
    memoryrefgetRun r runtimeOrder = .ok value →
    concretizesIn T env (memoryrefgetTfunc mem) value

/-- General return-type promise for `memoryrefset!`: every successful store
returns a value described by its transfer result. -/
def MemoryrefSetSound : Prop :=
  ∀ (T : Types) (env : Env) (item : Abs) (r : MemoryRef) (value result : Val) (next : MemoryRef),
    concretizesIn T env item value →
    memoryrefsetRun r value (.symbol "not_atomic") true = .ok (result, next) →
    concretizesIn T env (memoryrefsetTfunc true item) result

/-- General return-type promises for `memoryrefnew` and
`memoryref_isassigned`. -/
def MemoryrefConstructAndAssignedSound : Prop :=
  ∀ (T : Types) (env : Env) (mem : Abs) (memory : MemoryState) (order : Val) (result : Val),
    concretizesIn T env mem
      (.mutableRef (.datatype "Core.GenericMemory" []) 0) →
    (concretizesIn T env (memoryrefnewTfunc mem) (memoryRefVal (memoryrefnewRun memory)) ∧
      (memoryrefIsAssignedRun (memoryrefnewRun memory) order = .ok result →
        concretizesIn T env (memoryrefIsAssignedTfunc mem) result))

/-- A `nothrow` result for any memory-reference operation must exclude every
runtime failure, including invalid order and atomicity mismatch. -/
def MemoryrefNothrowSound : Prop :=
  ∀ (T : Types) (env : Env) (mem order boundscheck : Abs) (r : MemoryRef)
    (runtimeOrder : Val),
    concretizesIn T env mem (memoryRefVal r) →
    concretizesIn T env order runtimeOrder →
    memoryrefOpNothrow mem order boundscheck false = true →
    ∃ value, memoryrefIsAssignedRun r runtimeOrder = .ok value

/-- Exact-type/constant-argument slice of the general nothrow contract. It
still quantifies over every represented memory reference and order value. -/
def MemoryrefOrderNothrowSound : Prop :=
  ∀ (r : MemoryRef) (order : Val),
    memoryrefOpNothrow (.ty (JuliaLean.C.typeOf (memoryRefVal r))) (.const order)
      (.const (boolVal false)) false = true →
    ∃ value, memoryrefIsAssignedRun r order = .ok value

/-- Exact witness for the missing order-value check in the pinned source. -/
def memoryrefNothrowWitness : MemoryRef :=
  { memory := { kind := .notAtomic, elementType := anyType, values := [some (.long 1)] },
    index := 0 }

def memoryrefNothrowMemAbs : Abs := .ty (.datatype "Core.GenericMemoryRef"
  [.symbol "not_atomic", anyType, .module "Core"])
def memoryrefNothrowOrderAbs : Abs := .const (.symbol "monotonic")
def memoryrefNothrowBoundsAbs : Abs := .const (boolVal false)

/-- The checker claims `nothrow` for the exact invalid atomic access. -/
theorem memoryrefNothrowWitness_claimed :
    memoryrefOpNothrow memoryrefNothrowMemAbs memoryrefNothrowOrderAbs
      memoryrefNothrowBoundsAbs false = true := by
  rfl

/-- The same access raises the runtime atomic-order error. -/
theorem memoryrefNothrowWitness_throws :
    memoryrefIsAssignedRun memoryrefNothrowWitness (.symbol "monotonic") =
      .error .atomicOrder := by
  rfl

/-- The pinned `memoryrefop_builtin_common_nothrow` is unsound because it
checks only `order ⊑ Symbol`, while the runtime rejects a valid atomic order on
non-atomic memory. -/
theorem memoryrefOrderNothrowSound_refuted : ¬ MemoryrefOrderNothrowSound := by
  intro sound
  have claimed :
      memoryrefOpNothrow (.ty (JuliaLean.C.typeOf (memoryRefVal memoryrefNothrowWitness)))
        memoryrefNothrowOrderAbs memoryrefNothrowBoundsAbs false = true := by
    rfl
  obtain ⟨value, returned⟩ :=
    sound memoryrefNothrowWitness (.symbol "monotonic") claimed
  rw [memoryrefNothrowWitness_throws] at returned
  cases returned

def MemoryrefOrderNothrowSoundReasonable : Prop :=
  ∀ (r : MemoryRef) (order : Val),
    r.index ≤ 2 ^ 31 → r.memory.values.length ≤ 2 ^ 31 →
    memoryrefOpNothrow (.ty (JuliaLean.C.typeOf (memoryRefVal r))) (.const order)
      (.const (boolVal false)) false = true →
    ∃ value, memoryrefIsAssignedRun r order = .ok value

theorem memoryrefOrderNothrowSoundReasonable_weaken :
    MemoryrefOrderNothrowSound → MemoryrefOrderNothrowSoundReasonable := by
  intro h r order _ _
  exact h r order

theorem memoryrefOrderNothrowSoundReasonable_refuted :
    ¬ MemoryrefOrderNothrowSoundReasonable := by
  intro h
  obtain ⟨value, returned⟩ :=
    h memoryrefNothrowWitness (.symbol "monotonic") (by decide) (by decide) rfl
  rw [memoryrefNothrowWitness_throws] at returned
  cases returned

/-- The premise represents memory without type parameters, so the transfer
returns an unparameterized reference type. The runtime reference carries
parameters, and the unrestricted empty type table cannot establish membership. -/
theorem memoryrefConstructAndAssignedSound_refuted :
    ¬ MemoryrefConstructAndAssignedSound := by
  intro sound
  have h := (sound ⟨[], []⟩ Env.default
    (.const (.mutableRef (.datatype "Core.GenericMemory" []) 0))
    ⟨.notAtomic, anyType, []⟩ (.symbol "not_atomic") (boolVal false) rfl).1
  obtain ⟨fuel, h⟩ := h
  cases fuel with
  | zero =>
    change (none : Option Bool) = some true at h
    cases h
  | succ fuel =>
    change (none : Option Bool) = some true at h
    cases h

theorem memoryrefSetSound_proven : MemoryrefSetSound := by
  intro T env item r value result next hvalue returned
  cases horder : checkMemoryOrder r.memory.kind .store (.symbol "not_atomic") with
  | error error =>
    simp [memoryrefsetRun, horder, Bind.bind, Except.bind] at returned
  | ok unit =>
    cases unit
    by_cases hbounds :
        (r.memory.values.isEmpty || r.index ≥ r.memory.values.length) = true
    · simp [memoryrefsetRun, horder, hbounds, Bind.bind, Except.bind] at returned
    · have result_eq : value = result := by
        have projected := congrArg
          (fun x : Except MemoryFailure (Val × MemoryRef) => x.toOption.map Prod.fst) returned
        simpa [memoryrefsetRun, horder, hbounds, Bind.bind, Except.bind,
          pure, Except.pure, Except.toOption] using projected
      subst result
      simpa [memoryrefsetTfunc] using hvalue

def MemoryrefSetSoundReasonable : Prop :=
  ∀ (T : Types) (env : Env) (item : Abs) (r : MemoryRef) (value result : Val) (next : MemoryRef),
    r.index ≤ 2 ^ 31 → r.memory.values.length ≤ 2 ^ 31 →
    concretizesIn T env item value →
    memoryrefsetRun r value (.symbol "not_atomic") true = .ok (result, next) →
    concretizesIn T env (memoryrefsetTfunc true item) result

theorem memoryrefSetSoundReasonable_weaken :
    MemoryrefSetSound → MemoryrefSetSoundReasonable := by
  intro h T env item r value result next _ _
  exact h T env item r value result next

theorem memoryrefSetSoundReasonable_proven : MemoryrefSetSoundReasonable :=
  memoryrefSetSoundReasonable_weaken memoryrefSetSound_proven

/-- The unrestricted memory model admits an internal TypeApp as its element
type. The membership interpreter rejects that metadata before checking values;
this is a model-domain refutation, not a Julia runtime counterexample. -/
theorem memoryrefGetSound_refuted : ¬ MemoryrefGetSound := by
  intro sound
  let r : MemoryRef :=
    { memory :=
        { kind := .notAtomic, elementType := .typeapp .bottom .bottom,
          values := [some (.long 1)] },
      index := 0 }
  have h := sound ⟨[], []⟩ Env.default
    (.const (memoryRefVal r)) (.const (.symbol "not_atomic")) absAny
    r (.symbol "not_atomic") (.long 1) rfl rfl rfl
  obtain ⟨fuel, h⟩ := h
  cases fuel with
  | zero =>
    change (none : Option Bool) = some true at h
    cases h
  | succ fuel =>
    change (none : Option Bool) = some true at h
    cases h

end JuliaLean.CompilerChecks.TfuncsExt
