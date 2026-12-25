import JuliaLean.base.parse

/-! Totality lemmas for the actual supplied unsigned accumulator path.
These lemmas discharge exceptions of intermediate arithmetic; they do not
assume that the parser's internal operations return normally. -/

namespace JuliaLean.Proofs.Search.parse

open JuliaLean JuliaLean.ParsePrint

theorem unsignedMulTotal {u : IntTy} (hu : u = .u64 ∨ u = .u128)
    (x y : JInt u) :
    ∃ r, IntArith.Checked.mulWithOverflow x y = .ok r := by
  rcases hu with rfl | rfl
  · exact ⟨_, rfl⟩
  · by_cases hy : 0 < y.val
    · have hne : y.val ≠ 0 := by omega
      refine ⟨(x * y, decide (x > JInt.wrap .u128
        ((JInt.typemax .u128).val.tdiv y.val))), ?_⟩
      simp [IntArith.Checked.mulWithOverflow, hy, JInt.fld, JInt.div,
        IntTy.signed, hne, Bind.bind, Except.bind, Pure.pure, Except.pure]
    · exact ⟨(x * y, false), by
        simp [IntArith.Checked.mulWithOverflow, hy, Pure.pure, Except.pure,
          Bind.bind, Except.bind]⟩

theorem accumulator_is_unsigned (t : IntTy) :
    IntParse.uTy t = .u64 ∨ IntParse.uTy t = .u128 := by
  unfold IntParse.uTy
  split <;> simp

theorem checkedLoopTotal {u : IntTy} (hu : u = .u64 ∨ u = .u128)
    (t : IntTy) (s : IntParse.Bytes) (j base : Int) (fuel : Nat)
    (st : JInt u × Int) :
    ∃ r, IntParse.checkedLoop t s j base fuel st = .ok r := by
  induction fuel generalizing st with
  | zero => cases st; exact ⟨_, rfl⟩
  | succ fuel ih =>
    rcases st with ⟨n, i⟩
    simp only [IntParse.checkedLoop]
    by_cases hi : i ≤ j
    · simp only [hi, ite_true]
      by_cases hd : (IntParse.digitvalue (IntParse.cu s i) base).val ≥ base
      · simp only [hd, ite_true]
        exact ⟨_, rfl⟩
      · simp only [hd, ite_false]
        obtain ⟨⟨m, ov⟩, hm⟩ := unsignedMulTotal hu n (JInt.wrap u base)
        simp only [hm, Bind.bind, Except.bind]
        by_cases hov : (ov || (IntArith.Checked.addWithOverflow m
          (JInt.rem u (IntParse.digitvalue (IntParse.cu s i) base))).2) = true
        · simp only [hov, ite_true]
          exact ⟨_, rfl⟩
        · simp only [hov]
          exact ih _
    · simp only [hi, ite_false]
      exact ⟨_, rfl⟩

theorem parseintTotal (t : IntTy) (s : IntParse.Bytes)
    (i j base : Int) (neg : Bool) :
    ∃ r, IntParse.parseint t s i j base neg = .ok r := by
  unfold IntParse.parseint
  split
  · exact ⟨_, rfl⟩
  · cases hs : IntParse.safePrefix t s i j base with
    | none => exact ⟨_, rfl⟩
    | some st =>
      dsimp only
      obtain ⟨r, hr⟩ := checkedLoopTotal (accumulator_is_unsigned t)
        t s j base (s.length + 1) st
      rw [hr]
      cases r with
      | inr r => exact ⟨_, rfl⟩
      | inl n =>
        simp only [Bind.bind, Except.bind]
        split <;> exact ⟨_, rfl⟩

theorem slowPathTotal (t : IntTy) (s : IntParse.Bytes) (j : Int)
    (pre : Int × Int × Int) :
    ∃ r, IntParse.slowPath t s j pre = .ok r := by
  rcases pre with ⟨sgn, b, d⟩
  simp only [IntParse.slowPath]
  split
  · obtain ⟨r, hr⟩ := parseintTotal t s d (IntParse.skipspaceBack s d j) b
      (decide (sgn < 0))
    rw [hr]
    exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem parseintUtf8CoreTotal (t : IntTy) (s : IntParse.Bytes)
    (i j base : Int) :
    ∃ r, IntParse.parseintUtf8Core t s i j base = .ok r := by
  unfold IntParse.parseintUtf8Core
  split
  · obtain ⟨r, hr⟩ := parseintTotal t s (IntParse.fastK t s i) j 10
      (IntParse.fastNeg t s i)
    rw [hr]
    exact ⟨_, rfl⟩
  · exact slowPathTotal t s j _

end JuliaLean.Proofs.Search.parse
