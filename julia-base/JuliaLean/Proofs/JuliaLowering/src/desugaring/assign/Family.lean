import JuliaLean.Proofs.JuliaLowering.src.desugaring.assign.Spec

/-!
A bounded check of the whole pass for destructuring without splats on the right.
-/

namespace JuliaLean.Proofs.JuliaLowering.src.desugaring.assign

open JuliaLean.JuliaLowering.desugar

/-- All lists of `n` elements of `xs`. -/
def lists (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => xs.flatMap fun x => (lists xs n).map (x :: ·)

/-- `let x = 1, y = 2, a = arr(5, 6), t = (2, 1, 8), z; z = begin l = r end; (x, y, a[1], a[2], z)`,
which shows all variables and the value of the assignment. -/
def program (l r : Ex) : Ex := letIn
  [assign (v 0) (int 1), assign (v 2) (int 2), assign (v 3) (fn .arr [int 5, int 6]),
    assign (v 4) (tup [int 2, int 1, int 8]), v 5]
  [assign (v 5) (block [assign l r]),
    tup [v 0, v 2, ref (v 3) [int 1], ref (v 3) [int 2], v 5]]

/-- `x`, `y`, `_`, `a[x]` and `a[lg(y)]` -/
def targets : List Ex := [v 0, v 2, lf .placeholder, ref (v 3) [v 0], ref (v 3) [fn .lg [v 2]]]
/-- `x`, `y`, `2` and `lg(a[y])` -/
def sources : List Ex := [v 0, v 2, int 2, fn .lg [ref (v 3) [v 2]]]

/-- `(l1, ..., ln) = (r1, ..., rn)` with two or three terms -/
def tupleAssignments (n : Nat) : List Ex :=
  (lists targets n).flatMap fun ls => (lists sources n).map fun rs => program (tup ls) (tup rs)

/-- `(l1, l2) = t`, `(l1, l2, l3...) = t` and the like. The targets are variables and `_`. -/
def fromVariable : List Ex :=
  [2, 3].flatMap fun n => (lists (targets.take 3) n).flatMap fun ls =>
    program (tup ls) (v 4) :: (List.range n).map fun i => program (tup (ls.modify i splat)) (v 4)

/-- `(l1, l2...) = (r1, r2, r3)` and the like: one slurp in any position. `x` is not a source. -/
def slurps : List Ex :=
  (lists (targets.take 3) 2).flatMap fun ls => (lists (sources.drop 1) 3).flatMap fun rs =>
    (List.range 2).map fun i => program (tup (ls.modify i splat)) (tup rs)

def good (e : Ex) : Bool :=
  match desugar 40 e with
  | .error _ => false
  | .ok e' =>
    let a := run 60 e
    a.out != "fuel" && a.out != "stuck" && decide (run 60 e' = a)

def small : List Ex := tupleAssignments 2 ++ fromVariable ++ slurps

/-- The programs in parts of 130, so that a kernel can forget one part before the next. -/
def part (i : Nat) : List Ex := (small.drop (130 * i)).take 130

theorem part0 : (part 0).all good = true := by decide +kernel
theorem part1 : (part 1).all good = true := by decide +kernel
theorem part2 : (part 2).all good = true := by decide +kernel
theorem part3 : (part 3).all good = true := by decide +kernel
theorem part4 : (part 4).all good = true := by decide +kernel
theorem part5 : (part 5).all good = true := by decide +kernel
theorem part6 : (part 6).all good = true := by decide +kernel
theorem part7 : (part 7).all good = true := by decide +kernel

theorem small_length : small.length = 1021 := by decide +kernel

theorem mem_part {e : Ex} (he : e ∈ small) : ∃ i, i < 8 ∧ e ∈ part i := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
  have := small_length
  refine ⟨k / 130, by omega, ?_⟩
  have hlt : k % 130 < (part (k / 130)).length := by
    simp only [part, List.length_take, List.length_drop]; omega
  have : small[k] = (part (k / 130))[k % 130] := by
    simp only [part, List.getElem_take, List.getElem_drop]
    congr 1; omega
  rw [this]
  exact List.getElem_mem hlt

/-- Each of these programs does the same before and after the pass. -/
def AllKept (es : List Ex) : Prop :=
  ∀ e ∈ es, ∃ e', desugar 40 e = .ok e' ∧ Ended (run 60 e) ∧ run 60 e' = run 60 e

theorem allKept {es : List Ex} (h : es.all good = true) : AllKept es := by
  intro e he
  have h := List.all_eq_true.mp h e he
  unfold good at h
  split at h
  · cases h
  · rename_i e' he'
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    exact ⟨e', he', ⟨h.1.1, h.1.2⟩, h.2⟩

def DestructureSmall : Prop := AllKept small

theorem destructureSmall : DestructureSmall := by
  refine allKept (List.all_eq_true.mpr fun e he => ?_)
  obtain ⟨i, hi, he⟩ := mem_part he
  suffices (part i).all good = true from List.all_eq_true.mp this e he
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact part0
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6
  · exact part7

end JuliaLean.Proofs.JuliaLowering.src.desugaring.assign
