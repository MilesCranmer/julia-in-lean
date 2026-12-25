import JuliaLean.Proofs.base.multidimensional.cartesian_arithmetic

namespace JuliaLean.Proofs.base.multidimensional.Models1Group5
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open Topic9

private theorem cardinality_cons (axis : OrdinalRange64) (axes : Region64) :
    RegionCardinality (axis :: axes) = rangeCardinality axis * RegionCardinality axes := rfl

theorem region_first_position (axes : Region64) (nonempty : 0 < RegionCardinality axes) :
    RegionPosition axes (regionFirst axes) 0 := by
  induction axes with
  | nil => rfl
  | cons axis axes ih =>
    rw [cardinality_cons] at nonempty
    exact ⟨0, 0, Nat.pos_of_mul_pos_right nonempty, by simp,
      ih (Nat.pos_of_mul_pos_left nonempty), by simp⟩

theorem region_last_position (axes : Region64) (valid : ∀ axis ∈ axes, RangeConstructible axis)
    (nonempty : 0 < RegionCardinality axes) :
    RegionPosition axes (regionLast axes) (RegionCardinality axes - 1) := by
  induction axes with
  | nil => rfl
  | cons axis axes ih =>
    rw [cardinality_cons] at nonempty ⊢
    have h := And.intro (Nat.pos_of_mul_pos_right nonempty) (Nat.pos_of_mul_pos_left nonempty)
    have axisValid := valid axis (by simp)
    have tailValid : ∀ other ∈ axes, RangeConstructible other :=
      fun other member => valid other (List.mem_cons_of_mem _ member)
    refine ⟨rangeCardinality axis - 1, RegionCardinality axes - 1, by omega,
      ctor7_nonempty_last axis axisValid h.1, ih tailValid h.2, ?_⟩
    have decompose : RegionCardinality axes = RegionCardinality axes - 1 + 1 := by omega
    conv => lhs; rw [decompose, Nat.mul_add, Nat.mul_one]
    omega

theorem regionEndpointGeometry_proven : RegionEndpointGeometry := by
  intro axes valid
  refine ⟨List.length_map _, List.length_map _, List.length_map _,
    fun h => ⟨region_first_position axes h, region_last_position axes valid.2 h⟩, ?_⟩
  intro k axis a b s ha hFirst hLast hStep
  have axisValid := valid.2 axis (List.mem_of_getElem? ha)
  simp only [regionFirst, regionLast, regionStep, List.getElem?_map, ha, Option.map_some,
    Option.some.injEq] at hFirst hLast hStep
  subst a b s
  refine ⟨ctor7_stride_ne axis axisValid, fun h => ?_⟩
  have last := ctor7_nonempty_last axis axisValid h
  omega

end JuliaLean.Proofs.base.multidimensional.Models1Group5
