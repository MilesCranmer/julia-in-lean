import JuliaLean.Proofs.base.multidimensional.region_geometry

namespace JuliaLean.Proofs.base.multidimensional
section
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096


namespace Models1Group5.Topic9
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Proofs.base.multidimensional.Models1Group5

theorem ctor7_sameTag_refl (axis : OrdinalRange64) :
    ConversionContracts.SameStoredTag axis axis := by
  cases axis <;> trivial

theorem ctor7_rangeHasOffset (axis : OrdinalRange64) :
    regionRangeHasOffset axis = .ok false := by
  cases axis <;> rfl

theorem ctor7_regionHasOffset (ranges : Region64) :
    regionHasOffsetAxes ranges = .ok false := by
  induction ranges with
  | nil => rfl
  | cons axis axes ih =>
    simp only [regionHasOffsetAxes, ctor7_rangeHasOffset]
    exact ih

theorem Models1G5RegionOffsetAxes_proven : JuliaLean.Proofs.base.multidimensional.Models1Group5.ConversionContracts.BuiltInRegionOffsetAxes := by
  intro ranges h
  exact ctor7_regionHasOffset ranges

theorem Models1G5RegionRangeConstructor_proven : JuliaLean.Proofs.base.multidimensional.Models1Group5.RegionRangeConstructorCorrect := by
  intro ranges h
  simp only [regionFromRanges, List.map_id]
  refine ⟨h, ⟨rfl, ?_⟩, ?_⟩
  · intro k before after hb ha
    have heq : before = after := Option.some.inj (hb.symm.trans ha)
    subst after
    intro position
    rfl
  · intro k before after hb ha
    have heq : before = after := Option.some.inj (hb.symm.trans ha)
    subst after
    exact ctor7_sameTag_refl before

theorem Models1G5LinearindicesUnitConstructor_proven : JuliaLean.Proofs.base.multidimensional.Models1Group5.LinearUnitConstructorCorrect := by
  refine ⟨?_, ?_, ?_⟩
  · intro R fields h
    exact ⟨rfl, fun _ _ => Iff.rfl⟩
  · intro Tag Value fields h
    rfl
  · intro ranges h hu
    rfl

end Models1Group5.Topic9

end
end JuliaLean.Proofs.base.multidimensional
