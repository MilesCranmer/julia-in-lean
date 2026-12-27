import JuliaLean.Registry.Types
import JuliaLean.Proofs.src.typemap_c.Lookup

/-!
Properties of the lookups of `src/typemap.c`. They hold for every map and for every answer of the
subtype functions `ops`.
-/

namespace JuliaLean.Proofs.src.typemap_c

open JuliaLean.C JuliaLean.Registry

/-- An entry found by argument values is in the map, is valid in the world, accepts the arguments, and
has no guard that applies to them. -/
def LookupByValuesSound : Prop :=
  ∀ (n : Nat) (T : Types) (ops : GfOps) (map : Typemap) (arg1 : Val) (args : List Val)
    (nargs offs world s s' : Nat) (e : TypemapEntry),
    (jlTypemapAssocExact n T ops map arg1 args nargs offs world).run s = .ok (some e, s') →
    Mem e map ∧ Live world e ∧ Serves T ops arg1 args nargs e

/-- An entry found by type is in the map and is valid in the world. -/
def LookupByTypeSound : Prop :=
  ∀ (n : Nat) (T : Types) (ops : GfOps) (map : Typemap) (search : TypemapAssoc) (offs : Nat)
    (subtype : Bool) (s s' : Nat) (e : TypemapEntry) (search' : TypemapAssoc),
    (jlTypemapAssocByType n T ops map search offs subtype).run s = .ok ((some e, search'), s') →
    Mem e map ∧ Live search.world e

theorem lookupByValuesSound_proven : LookupByValuesSound :=
  fun n T ops map arg1 args nargs offs world s s' e h =>
    assocExact_hit n T ops map arg1 args nargs offs world s _ s' h e rfl

theorem lookupByTypeSound_proven : LookupByTypeSound :=
  fun n T ops map search offs subtype s s' e _ h =>
    (assocByType_res n T ops map search offs subtype s _ s' h).1 e rfl

/-- Registry entries of `src/typemap.c`. -/
def entries : List Entry := [
  { id := "typemap-lookup-values-sound", juliaFile := "src/typemap.c",
    juliaFns := ["jl_typemap_assoc_exact", "jl_typemap_level_assoc_exact", "jl_typemap_entry_assoc_exact"],
    statement := "An entry that a lookup by argument values finds, in any map, is an entry of the map, is valid in the world of the lookup, accepts the arguments by its own test, and has no guard signature that matches them.",
    source := "invariant (dispatch runs the method of this entry)",
    status := .proven, prop := ``LookupByValuesSound, thm := some ``lookupByValuesSound_proven,
    notes := "Soundness only. That the lookup finds an entry whenever a scan does is false for the argument Union{} (typemap-bottom-argument-cache-miss)." },
  { id := "typemap-lookup-type-sound", juliaFile := "src/typemap.c",
    juliaFns := ["jl_typemap_assoc_by_type", "jl_typemap_level_assoc_by_type", "jl_typemap_entry_assoc_by_type",
      "jl_typemap_entry_lookup_by_type"],
    statement := "An entry that a lookup by type finds, in any map, with or without subtype, is an entry of the map and is valid in the world of the lookup.",
    source := "invariant (the caches and the method table find only what was inserted)",
    status := .proven, prop := ``LookupByTypeSound, thm := some ``lookupByTypeSound_proven }]

end JuliaLean.Proofs.src.typemap_c
