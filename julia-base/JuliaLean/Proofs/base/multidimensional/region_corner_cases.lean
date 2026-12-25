import JuliaLean.Proofs.base.multidimensional.cartesian_arithmetic

namespace JuliaLean.Proofs.base.multidimensional
section
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxRecDepth 4096
set_option maxRecDepth 4096


namespace Models1Group5.Topic9
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Proofs.base.multidimensional.Models1Group5

end Models1Group5.Topic9


namespace Models1Group5.Topic9
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Proofs.base.multidimensional.Models1Group5


end Models1Group5.Topic9


namespace Models1Group5.Topic9

open JuliaLean JuliaLean.base.multidimensional
open JuliaLean.base.multidimensional.Models1Group5
open JuliaLean.base.multidimensional.Models1Group5.RangeDependencies
open JuliaLean.Proofs.base.multidimensional.Models1Group5

 theorem nav7_toJInt_mod (z : Int) :
    (JuliaLean.C.toJInt .i64 (BitVec.ofInt 64 z)).val % ((2 : Int)^64) =
      z % ((2 : Int)^64) := by
  change wrapInt .i64 (BitVec.ofInt 64 z).toInt % ((2 : Int)^64) = _
  rw [scalar7_wrap_mod, BitVec.toInt_ofInt]
  change z.bmod 18446744073709551616 % 18446744073709551616 = z % 18446744073709551616
  exact Int.bmod_emod

 theorem nav7_add_mod (x y : I64) :
    (JuliaLean.base.int.add x y).val % ((2 : Int)^64) =
      (x.val + y.val) % ((2 : Int)^64) := by
  simp only [JuliaLean.base.int.add, JuliaLean.base.int.add_int,
    JuliaLean.C.jlAddInt, JuliaLean.C.fromJInt]
  rw [← BitVec.ofInt_add]
  exact nav7_toJInt_mod _

 theorem nav7_sub_mod (x y : I64) :
    (JuliaLean.base.int.subWrap x y).val % ((2 : Int)^64) =
      (x.val - y.val) % ((2 : Int)^64) := by
  simp only [JuliaLean.base.int.subWrap, JuliaLean.base.int.sub_int,
    JuliaLean.C.jlSubInt, JuliaLean.C.fromJInt]
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
  change (JuliaLean.C.toJInt .i64 (BitVec.ofInt 64 (x.val + -y.val))).val % ((2 : Int)^64) = _
  rw [nav7_toJInt_mod, Int.sub_eq_add_neg]

 theorem nav7_add_displacement (x y : I64) :
    ((JuliaLean.base.int.add x y).val - x.val - y.val) % ((2 : Int)^64) = 0 := by
  have h := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (nav7_add_mod x y)
  have heq : (JuliaLean.base.int.add x y).val - x.val - y.val =
      (JuliaLean.base.int.add x y).val - (x.val + y.val) := by omega
  rw [heq]
  exact h

 theorem nav7_sub_displacement (x y : I64) :
    ((JuliaLean.base.int.subWrap x y).val - x.val - (-1) * y.val) % ((2 : Int)^64) = 0 := by
  have h := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (nav7_sub_mod x y)
  have heq : (JuliaLean.base.int.subWrap x y).val - x.val - (-1) * y.val =
      (JuliaLean.base.int.subWrap x y).val - (x.val - y.val) := by omega
  rw [heq]
  exact h

 theorem nav7_zero (forward : Bool) (axis : OrdinalRange64) (axes : Region64)
    (coordinate result : I64) (tail : CI)
    (hmove : (result.val - coordinate.val -
      (if forward then 1 else -1) * (rangeStep axis).val) % ((2 : Int)^64) = 0)
    (hpivot : 0 < tail.length → coordinate.val ≠ NavigationTerminal forward axis) :
    NavigationGeometry forward (axis :: axes) (coordinate :: tail) (result :: tail) := by
  refine ⟨rfl, ?_⟩
  change ∃ pivot : Nat, pivot < (coordinate :: tail).length ∧ _
  refine ⟨0, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
  · intro k a c hk _ _
    omega
  · intro h
    refine ⟨axis, coordinate, rfl, rfl, ?_⟩
    apply hpivot
    simp only [List.length_cons] at h
    omega
  · intro k a c ha hc
    cases k with
    | zero =>
      have ha' : axis = a := Option.some.inj ha
      have hc' : coordinate = c := Option.some.inj hc
      subst a
      subst c
      refine ⟨result, rfl, ?_⟩
      exact hmove
    | succ k =>
      refine ⟨c, hc, ?_⟩
      simp only [Nat.not_lt_zero, Nat.succ_ne_zero, if_false]


 theorem nav7_carry (forward : Bool) (axis : OrdinalRange64) (axes : Region64)
    (coordinate next : I64) (tail after : CI)
    (hterminal : coordinate.val = NavigationTerminal forward axis)
    (hnav : NavigationGeometry forward axes (next :: tail) after) :
    NavigationGeometry forward (axis :: axes) (coordinate :: next :: tail)
      ((if forward then rangeFirst axis else rangeLast axis) :: after) := by
  obtain ⟨hlen, p, hp, hbefore, hpivot, hafter⟩ := hnav
  refine ⟨by simp only [List.length_cons, hlen], ?_⟩
  change ∃ pivot : Nat, pivot < (coordinate :: next :: tail).length ∧ _
  refine ⟨p + 1, by simp only [List.length_cons] at hp ⊢; omega, ?_, ?_, ?_⟩
  · intro k a c hk ha hc
    cases k with
    | zero =>
      have ha' : axis = a := Option.some.inj ha
      have hc' : coordinate = c := Option.some.inj hc
      subst a
      subst c
      exact hterminal
    | succ k =>
      apply hbefore k a c (by omega) ha hc
  · intro h
    have hp' : p + 1 < (next :: tail).length := by
      simp only [List.length_cons] at h ⊢
      omega
    obtain ⟨a, c, ha, hc, hne⟩ := hpivot hp'
    exact ⟨a, c, ha, hc, hne⟩
  · intro k a c ha hc
    cases k with
    | zero =>
      have ha' : axis = a := Option.some.inj ha
      have hc' : coordinate = c := Option.some.inj hc
      subst a
      subst c
      refine ⟨(if forward then rangeFirst axis else rangeLast axis), rfl, ?_⟩
      have hz : 0 < p + 1 := by omega
      simp only [hz, if_pos, NavigationReset]
      cases forward <;> rfl
    | succ k =>
      obtain ⟨r, hr, hg⟩ := hafter k a c ha hc
      refine ⟨r, hr, ?_⟩
      simpa only [Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff] using hg


 theorem nav7_increment (index : CI) : ∀ (ranges : Region64), ranges.length = index.length →
    ∃ valid result, incrementStored index ranges = .ok (valid, result) ∧
      NavigationGeometry true ranges index result := by
  induction index with
  | nil =>
    intro ranges hlen
    cases ranges with
    | nil => exact ⟨false, [], rfl, rfl, rfl⟩
    | cons axis axes => simp only [List.length_cons, List.length_nil] at hlen; omega
  | cons coordinate tail ih =>
    intro ranges hlen
    cases ranges with
    | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
    | cons axis axes =>
      cases tail with
      | nil =>
        cases axes with
        | cons a rs => simp only [List.length_cons, List.length_nil] at hlen; omega
        | nil =>
          refine ⟨coordinate != rangeLast axis,
            [JuliaLean.base.int.addWrap coordinate (rangeStep axis)], rfl, ?_⟩
          apply nav7_zero
          · simpa only [↓reduceIte, Int.one_mul, JuliaLean.base.int.addWrap, JuliaLean.base.int.add] using
              nav7_add_displacement coordinate (rangeStep axis)
          · intro h
            simp only [List.length_nil] at h
            omega
      | cons next rest =>
        cases axes with
        | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
        | cons nextRange restRanges =>
          by_cases heq : coordinate = rangeLast axis
          · obtain ⟨v, out, hcall, hgeo⟩ := ih (nextRange :: restRanges) (by
              simp only [List.length_cons] at hlen ⊢
              omega)
            refine ⟨v, rangeFirst axis :: out, ?_, ?_⟩
            · rw [incrementStored]
              simp only [heq, bne_self_eq_false, Bool.false_eq_true, ite_false, hcall] <;> rfl
            · apply nav7_carry true axis (nextRange :: restRanges) coordinate next rest out
              · exact congrArg Subtype.val heq
              · exact hgeo
          · refine ⟨true, JuliaLean.base.int.add coordinate (rangeStep axis) :: next :: rest, ?_, ?_⟩
            · rw [incrementStored]
              simp only [bne_iff_ne]
              rw [if_pos heq] <;> rfl
            · apply nav7_zero
              · simpa only [↓reduceIte, Int.one_mul, JuliaLean.base.int.addWrap, JuliaLean.base.int.add] using
                  nav7_add_displacement coordinate (rangeStep axis)
              · intro _ hval
                apply heq
                exact Subtype.ext hval

 theorem nav7_decrement (index : CI) : ∀ (ranges : Region64), ranges.length = index.length →
    ∃ valid result, decrementStored index ranges = .ok (valid, result) ∧
      NavigationGeometry false ranges index result := by
  induction index with
  | nil =>
    intro ranges hlen
    cases ranges with
    | nil => exact ⟨false, [], rfl, rfl, rfl⟩
    | cons axis axes => simp only [List.length_cons, List.length_nil] at hlen; omega
  | cons coordinate tail ih =>
    intro ranges hlen
    cases ranges with
    | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
    | cons axis axes =>
      cases tail with
      | nil =>
        cases axes with
        | cons a rs => simp only [List.length_cons, List.length_nil] at hlen; omega
        | nil =>
          refine ⟨coordinate != rangeFirst axis,
            [JuliaLean.base.int.subWrap coordinate (rangeStep axis)], rfl, ?_⟩
          apply nav7_zero
          · exact nav7_sub_displacement coordinate (rangeStep axis)
          · intro h
            simp only [List.length_nil] at h
            omega
      | cons next rest =>
        cases axes with
        | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
        | cons nextRange restRanges =>
          by_cases heq : coordinate = rangeFirst axis
          · obtain ⟨v, out, hcall, hgeo⟩ := ih (nextRange :: restRanges) (by
              simp only [List.length_cons] at hlen ⊢
              omega)
            refine ⟨v, rangeLast axis :: out, ?_, ?_⟩
            · rw [decrementStored]
              simp only [heq, bne_self_eq_false, Bool.false_eq_true, ite_false, hcall] <;> rfl
            · apply nav7_carry false axis (nextRange :: restRanges) coordinate next rest out
              · exact congrArg Subtype.val heq
              · exact hgeo
          · refine ⟨true, JuliaLean.base.int.subWrap coordinate (rangeStep axis) :: next :: rest, ?_, ?_⟩
            · rw [decrementStored]
              simp only [bne_iff_ne]
              rw [if_pos heq] <;> rfl
            · apply nav7_zero
              · exact nav7_sub_displacement coordinate (rangeStep axis)
              · intro _ hval
                apply heq
                exact Subtype.ext hval

 theorem Models1G5NextFromAxes_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group5.NextFromAxesCorrect := by
  intro ranges index _ hlen
  obtain ⟨v, result, hcall, hgeo⟩ := nav7_increment index ranges hlen
  have hnext : nextFromAxes ranges index = .ok result := by
    simp only [nextFromAxes, regionFromRanges, List.map_id_fun, id_eq]
    change (do let (_, r) ← incrementStored index ranges; pure r) = .ok result
    rw [hcall]
    rfl
  rw [hnext]
  exact hgeo

 theorem Models1G5PreviousFromAxes_proven :
    JuliaLean.Proofs.base.multidimensional.Models1Group5.PreviousFromAxesCorrect := by
  intro ranges index _ hlen
  obtain ⟨v, result, hcall, hgeo⟩ := nav7_decrement index ranges hlen
  have hprev : previousFromAxes ranges index = .ok result := by
    simp only [previousFromAxes, regionFromRanges, List.map_id_fun, id_eq]
    change (do let (_, r) ← decrementStored index ranges; pure r) = .ok result
    rw [hcall]
    rfl
  rw [hprev]
  exact hgeo

end Models1Group5.Topic9

end
end JuliaLean.Proofs.base.multidimensional
