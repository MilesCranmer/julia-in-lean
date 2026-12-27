import JuliaLean.Registry.Types
import JuliaLean.Proofs.src.typemap_c.Insert

/-!
Properties of insertion and lookup in `src/typemap.c`. They hold for every map and for every answer of the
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

/-- After any sequence of insertions, the typemap holds exactly the entries that were inserted. -/
def InsertKeepsEntries : Prop :=
  ∀ (n : Nat) (T : Types) (ops : GfOps) (offs : Nat) (es : List TypemapEntry) (s s' : Nat) (map : Typemap),
    (insertAll n T ops offs es (.entries [])).run s = .ok (map, s') → ∀ e, Mem e map ↔ e ∈ es

theorem insertKeepsEntries_proven : InsertKeepsEntries := fun n T ops offs es s s' map h e => by
  simpa [mem_entries] using insertAll_mem n T ops offs es (.entries []) s map s' h e

/-- Registry entries of `src/typemap.c`. -/
def entries : List Entry := [
  { id := "typemap-insert-keeps-entries", juliaFile := "src/typemap.c",
    juliaFns := ["jl_typemap_insert", "jl_typemap_insert_generic", "jl_typemap_memory_insert_",
      "jl_typemap_level_insert_", "jl_method_convert_list_to_cache", "jl_typemap_list_insert_"],
    statement := "After any sequence of insertions, with any signatures and any split into levels, the typemap holds exactly the entries that were inserted.",
    source := "invariant (no method or cache entry is lost when a list becomes a level)",
    status := .proven, prop := ``InsertKeepsEntries, thm := some ``insertKeepsEntries_proven },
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
