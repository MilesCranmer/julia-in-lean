import JuliaLean.Proofs.base.multidimensional.region_corner_cases

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean.Registry

section
open JuliaLean JuliaLean.base.multidimensional

theorem regionSizeCorrect_proven :
    Models1Group5.RegionSizeCorrect := by
  intro region hr
  rw [Models1Group5.Topic9.product7_regionSize region hr]
  refine ⟨by simp only [Models1Group5.Topic9.ctor7_counts, List.length_map], ?_⟩
  intro k axis hk
  refine ⟨Models1Group5.Topic9.ctor7_machineCount axis, ?_, ?_⟩
  · simp only [Models1Group5.Topic9.ctor7_counts, List.getElem?_map, hk, Option.map_some]
  · exact (Models1Group5.Topic9.ctor7_count_correct
      Models1Group5.Topic9.scalar7_range_count axis
      (hr.2 axis (List.mem_of_getElem? hk))).2

theorem regionAxesCorrect_proven :
    Models1Group5.RegionAxesCorrect := by
  intro region hr
  rw [Models1Group5.Topic9.ctor7_axes_run
    Models1Group5.Topic9.scalar7_range_count region hr.2]
  refine ⟨by simp only [Models1Group5.Topic9.ctor7_machineAxes, List.length_map], ?_⟩
  intro k axis hk
  have hax : (Models1Group5.Topic9.ctor7_machineAxes region)[k]? =
      some (.oneTo ⟨Models1Group5.Topic9.ctor7_machineCount axis⟩) := by
    simp only [Models1Group5.Topic9.ctor7_machineAxes, List.getElem?_map, hk, Option.map_some]
  refine ⟨Models1Group5.Topic9.ctor7_machineCount axis, hax,
    (Models1Group5.Topic9.ctor7_count_correct
      Models1Group5.Topic9.scalar7_range_count axis
      (hr.2 axis (List.mem_of_getElem? hk))).2, ?_, ?_, ?_⟩
  · simp only [Models1Group5.regionFirst, List.getElem?_map, hax, Option.map_some]; rfl
  · simp only [Models1Group5.regionLast, List.getElem?_map, hax, Option.map_some]; rfl
  · simp only [Models1Group5.regionStep, List.getElem?_map, hax, Option.map_some]; rfl

theorem regionArrayNavigationCorrect_proven :
    Models1Group5.RegionArrayNavigationCorrect := by
  intro array index ha hlen
  have haxes := Models1Group5.Topic9.ctor7_axes_run
    Models1Group5.Topic9.scalar7_range_count array ha.2
  have hd := Models1Group5.Topic9.ctor7_axes_domain array ha
  have hg := Models1Group5.Topic9.ctor7_axes_geometry
    Models1Group5.Topic9.scalar7_range_count array ha.2
  have hlenAxes : (Models1Group5.Topic9.ctor7_machineAxes array).length = index.length := by
    rw [hg.1, hlen]
  obtain ⟨_, nextRes, hinc, hnextGeo⟩ :=
    Models1Group5.Topic9.nav7_increment index (Models1Group5.Topic9.ctor7_machineAxes array) hlenAxes
  obtain ⟨_, prevRes, hdec, hprevGeo⟩ :=
    Models1Group5.Topic9.nav7_decrement index (Models1Group5.Topic9.ctor7_machineAxes array) hlenAxes
  refine ⟨Models1Group5.Topic9.ctor7_machineAxes array, hd, hg, ?_, ?_⟩
  · have hn : Models1Group5.nextOnRegion array index = .ok nextRes := by
      unfold Models1Group5.nextOnRegion Models1Group5.regionFromArray Models1Group5.regionFromRanges
      rw [haxes]
      simp only [List.map_id_fun, id_eq, Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [hinc]
    rw [hn]
    exact hnextGeo
  · have hp : Models1Group5.previousOnRegion array index = .ok prevRes := by
      unfold Models1Group5.previousOnRegion Models1Group5.regionFromArray Models1Group5.regionFromRanges
      rw [haxes]
      simp only [List.map_id_fun, id_eq, Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [hdec]
    rw [hp]
    exact hprevGeo

theorem regionFromIndexCorrect_proven :
    Models1Group5.RegionFromIndexCorrect := by
  intro dimensions hfits
  let args : List Models1Group5.DimensionArg64 := dimensions.map fun n => .size (.integer .i64 n)
  have hdom : Models1Group5.MixedRegionDomain args := by
    refine ⟨by simpa only [Models1Group5.TupleFits, args, List.length_map] using hfits, ?_⟩
    intro arg harg
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp harg
    trivial
  have hfitArgs : Models1Group5.MixedDimensionsFit args := by
    intro arg harg
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp harg
    have h0 : (0 : Int) ≤ IntTy.max .i64 := by decide
    exact Int.max_le.mpr ⟨h0, n.property.2⟩
  have h := Models1Group5.Topic9.Models1G5RegionMixedConstructor_proven args hdom
  unfold Models1Group5.regionFromIndex
  change match Models1Group5.regionMixed args with | .ok region => _ | .error _ => False
  cases hr : Models1Group5.regionMixed args with
  | error err =>
      rw [hr] at h
      split at h
      · contradiction
      · exact False.elim (h hfitArgs)
      · exact h
  | ok region =>
      rw [hr] at h
      rcases h with ⟨_, hdomReg, hlenReg, hpos⟩
      have hlen : region.length = dimensions.length := by simpa only [args, List.length_map] using hlenReg
      refine ⟨hdomReg, hlen, ?_⟩
      intro k dim hk
      have harg : args[k]? = some (.size (.integer .i64 dim)) := by
        simp only [args, List.getElem?_map, hk, Option.map_some]
      obtain ⟨axis, hax, ⟨⟨stop, rfl, hstop⟩, _⟩⟩ := hpos k _ harg
      refine ⟨stop, hax, hstop, ?_, ?_, ?_⟩
      · simp only [Models1Group5.regionFirst, List.getElem?_map, hax, Option.map_some]; rfl
      · simp only [Models1Group5.regionLast, List.getElem?_map, hax, Option.map_some]; rfl
      · simp only [Models1Group5.regionStep, List.getElem?_map, hax, Option.map_some]; rfl

end

end JuliaLean.Proofs.base.multidimensional
