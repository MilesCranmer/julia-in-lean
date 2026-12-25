import JuliaLean.Proofs.Search.roundints.PowersResults
import JuliaLean.Proofs.base.intfuncs

/-!
Completes the unchanged positive-result idempotence contract. The supplied
top-bit bound reduces the possible output shapes to 129 shift exponents at
each native width. The finite kernel lemma concerns those output shapes;
the final theorem quantifies over every input and every logarithm callee.
-/

namespace JuliaLean.Proofs.Search.roundints.PowersIdempotent

open JuliaLean JuliaLean.base.intfuncs

/-- The one-bit output shape of the supplied base-two ceiling branch. -/
def shiftedOne (t : IntTy) (k : Nat) : JInt t :=
  JuliaLean.base.int.remT t
    (JuliaLean.base.int.shl_int (JuliaLean.base.int.lit t.toUnsigned 1)
      (JuliaLean.base.int.lit .i64 (k : Int)))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem shiftedOne_fixed (t : IntTy) : ∀ k : Fin 129,
    0 < (shiftedOne t k.val).val →
      nextpow2Bits (shiftedOne t k.val) = shiftedOne t k.val := by
  cases t <;> decide +kernel

theorem next_call {t : IntTy} (log : JInt .i64 → JInt t → Jl Int)
    (x : JInt t) (hx : 0 < x.val) :
    nextpowBits log (JuliaLean.base.int.lit .i64 2) x =
      .ok (nextpow2Bits x).val := by
  have hn : ¬ x.val ≤ 0 := by omega
  have hb : (JuliaLean.base.int.lit .i64 2).val = 2 := rfl
  simp [nextpowBits, nextpow, hn, hb, Pure.pure, Except.pure]

theorem next_shape {t : IntTy} (x : JInt t) (hx : 0 < x.val) :
    nextpow2Bits x = shiftedOne t
      (topBit (JuliaLean.base.int.sub (JuliaLean.base.int.unsigned x)
        (JuliaLean.base.int.lit t.toUnsigned 1))) := by
  have hn : ¬ x.val < 0 := by omega
  simp [nextpow2Bits, nextpow2_Integer, nextpow2_Unsigned, shiftedOne, hn]

theorem nextIdempotent_proven : Powers.NextIdempotent := by
  intro t log x y hx hy hcall
  rw [next_call log x hx] at hcall
  have hxy : nextpow2Bits x = y := Subtype.ext (Except.ok.inj hcall)
  rw [next_call log y hy]
  apply congrArg Except.ok
  have hbound := JuliaLean.Derived.Topic4.Group12.NativeFormatWork.topBit_bound
    (JuliaLean.base.int.sub (JuliaLean.base.int.unsigned x)
      (JuliaLean.base.int.lit t.toUnsigned 1))
  let k : Fin 129 := ⟨topBit (JuliaLean.base.int.sub (JuliaLean.base.int.unsigned x)
      (JuliaLean.base.int.lit t.toUnsigned 1)), by omega⟩
  have hshape : y = shiftedOne t k.val := by
    rw [← hxy, next_shape x hx]
  have hfixed := shiftedOne_fixed t k (by rw [← hshape]; exact hy)
  rw [← hshape] at hfixed
  exact congrArg Subtype.val hfixed

end JuliaLean.Proofs.Search.roundints.PowersIdempotent
