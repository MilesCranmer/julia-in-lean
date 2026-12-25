import JuliaLean.Codegen.Layout.Properties

/-!
Models the layout promises used jointly by `src/datatype.c`, `src/builtins.c`,
`src/cgutils.cpp`, and `base/runtime_internals.jl` at
`f755f49a9e41380d7da126b3c1db9fe7f83dd027`.
-/
namespace JuliaLean.Codegen.Layout.Ext

open JuliaLean.Codegen.Layout
open JuliaLean.Codegen.Layout.Datatype
open JuliaLean.Codegen.Layout.Properties

/-- Independent storage size expected for a source field before it is packed into a
7-, 15-, or 31-bit field descriptor. This follows `jl_compute_field_offsets`
(`src/datatype.c:758-817`) and includes the inline-Union selector byte. -/
def intendedFieldSize (field : Field) : Nat :=
  let inline := inlineSize field.ty
  let canInline := inline.isSome && (!field.atomic || !isUnion field.ty)
  let raw := if canInline then
      match field.ty with
      | .union _ _ => (inline.getD default).size.toNat + 1
      | .datatype _ => (inline.getD default).size.toNat
      | .boxed _ => ptrSize
    else ptrSize
  if field.atomic && raw ≤ maxAtomicSize then
    (nextPower32 (UInt32.ofNat raw)).toNat
  else raw

/-- Selector encoding shared by field stores and GenericMemory stores:
codegen receives a one-based union tag and stores tag minus one in one byte
(`src/cgutils.cpp:2771-2774,4569-4578`). The source restricts inline unions to
fewer than 127 alternatives (`src/datatype.c:436-440`). -/
def storeSelector (tag : Nat) : Nat := (tag - 1) % 256

/-- Selector loads add one to the stored byte (`src/cgutils.cpp:2546-2554`). -/
def loadSelector (stored : Nat) : Nat := (stored + 1) % 256

/-- Valid one-based selector supplied by `for_each_uniontype_small`. -/
def ValidSelector (alternativeCount tag : Nat) : Prop :=
  0 < tag ∧ tag ≤ alternativeCount ∧ alternativeCount < 127

/-- Runtime value content relevant to `jl_egal__bits`, `compare_fields`, and
`immut_id_` (`src/builtins.c:101-193,374-384,490-543`). Padding and inactive
Union payload bytes remain explicit so the model can state that they are ignored. -/
inductive RuntimeValue where
  | primitive (logicalBits paddingBits : List Bool)
  | aggregate (fields : List RuntimeValue) (paddingBits : List Bool)
  | inlineUnion (selector : Nat) (payload : RuntimeValue) (inactiveBytes : List Bool)
  | pointer (identity : Nat)
  deriving Repr

/-- The semantic content compared by field-wise identity. -/
inductive CanonicalValue where
  | primitive (logicalBits : List Bool)
  | aggregate (fields : List CanonicalValue)
  | inlineUnion (selector : Nat) (payload : CanonicalValue)
  | pointer (identity : Nat)
  deriving Repr

/-- Remove allocation padding and inactive inline-Union bytes, exactly the bytes skipped by
`primitive_bits_equal`, `compare_fields`, and `immut_id_`. -/
def canonical : RuntimeValue → CanonicalValue
  | .primitive logical _ => .primitive logical
  | .aggregate fields _ => .aggregate (fields.map canonical)
  | .inlineUnion selector payload _ => .inlineUnion selector (canonical payload)
  | .pointer identity => .pointer identity

/-- Source-level bits identity after the fast byte-comparison preconditions have been
validated by the layout flags. -/
def runtimeEgal (a b : RuntimeValue) : Prop := canonical a = canonical b

/-- A deterministic structural stand-in for `bits_hash`/`bitmix`. Only the consistency
contract matters, so collision behavior is intentionally left unrestricted. -/
def mix (a b : Nat) : Nat := (a * 33 + b) % 4294967296

mutual
  /-- Hash a list of canonical fields in source order. -/
  def hashCanonicalList : List CanonicalValue → Nat
    | [] => 0
    | value :: rest => mix (hashCanonical value) (hashCanonicalList rest)

  /-- Model of the content selected by `immut_id_`: logical primitive bits, every
  semantic field, the active Union selector/member, or pointer identity. -/
  def hashCanonical : CanonicalValue → Nat
    | .primitive bits => bits.foldl (fun h bit => mix h (if bit then 1 else 0)) 1
    | .aggregate fields => mix 2 (hashCanonicalList fields)
    | .inlineUnion selector payload => mix (mix 3 selector) (hashCanonical payload)
    | .pointer identity => mix 4 identity
end

/-- Object identity hash for a modeled bits value. -/
def runtimeObjectId (value : RuntimeValue) : Nat := hashCanonical (canonical value)

end JuliaLean.Codegen.Layout.Ext
