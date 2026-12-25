import JuliaLean.base.int

namespace JuliaLean.Proofs.RemainingGaps

open JuliaLean JuliaLean.C

namespace ComplexArithmetic

@[simp] theorem promote_self (t : IntTy) : t.promote t = t := by
  cases t <;> rfl

theorem promote_comm (s t : IntTy) : s.promote t = t.promote s := by
  cases s <;> cases t <;> rfl

theorem promote_assoc (s t u : IntTy) : (s.promote t).promote u = s.promote (t.promote u) := by
  cases s <;> cases t <;> cases u <;> rfl

@[simp] theorem promote_absorb_right (s t : IntTy) : s.promote (s.promote t) = s.promote t := by
  rw [← promote_assoc, promote_self]

@[simp] theorem promote_absorb_left (s t : IntTy) : (s.promote t).promote t = s.promote t := by
  rw [promote_assoc, promote_self]

@[simp] theorem promote_triple_absorb (s t u : IntTy) :
    (s.promote t).promote ((s.promote t).promote u) = (s.promote t).promote u :=
  promote_absorb_right _ _

@[simp] theorem wrapInt_mod (t : IntTy) (x : Int) :
    wrapInt t x % (2 ^ t.bits) = x % (2 ^ t.bits) := by
  cases t <;> simp [wrapInt, IntTy.signed, IntTy.bits] <;> omega

theorem wrapInt_eq_of_mod_eq (t : IntTy) {x y : Int}
    (h : x % (2 ^ t.bits) = y % (2 ^ t.bits)) : wrapInt t x = wrapInt t y := by
  cases t <;> simp [wrapInt, IntTy.signed, IntTy.bits] at h ⊢ <;> omega

@[simp] theorem wrapInt_wrap (t : IntTy) (x : Int) : wrapInt t (wrapInt t x) = wrapInt t x :=
  wrapInt_of_inRange _ _ (wrapInt_bounds _ _)

@[simp] theorem wrapInt_add_left (t : IntTy) (x y : Int) :
    wrapInt t (wrapInt t x + y) = wrapInt t (x + y) := by
  apply wrapInt_eq_of_mod_eq
  rw [Int.add_emod, wrapInt_mod, ← Int.add_emod]

@[simp] theorem wrapInt_add_right (t : IntTy) (x y : Int) :
    wrapInt t (x + wrapInt t y) = wrapInt t (x + y) := by
  apply wrapInt_eq_of_mod_eq
  rw [Int.add_emod, wrapInt_mod, ← Int.add_emod]

@[simp] theorem wrapInt_mul_left (t : IntTy) (x y : Int) :
    wrapInt t (wrapInt t x * y) = wrapInt t (x * y) := by
  apply wrapInt_eq_of_mod_eq
  rw [Int.mul_emod, wrapInt_mod, ← Int.mul_emod]

@[simp] theorem wrapInt_mul_right (t : IntTy) (x y : Int) :
    wrapInt t (x * wrapInt t y) = wrapInt t (x * y) := by
  apply wrapInt_eq_of_mod_eq
  rw [Int.mul_emod, wrapInt_mod, ← Int.mul_emod]

@[simp] theorem wrapInt_neg (t : IntTy) (x : Int) :
    wrapInt t (-wrapInt t x) = wrapInt t (-x) := by
  apply wrapInt_eq_of_mod_eq
  cases t <;> simp [wrapInt, IntTy.signed, IntTy.bits] <;> omega

@[simp] theorem toJInt_ofInt (t : IntTy) (x : Int) :
    toJInt t (BitVec.ofInt t.bits x) = JInt.wrap t x := by
  apply Subtype.ext
  cases t <;> simp [toJInt, JInt.wrap, wrapInt, IntTy.signed, IntTy.bits,
    BitVec.toInt_ofInt, BitVec.toNat_ofInt, Int.bmod] <;> omega

@[simp] theorem add_val {t : IntTy} (x y : JInt t) :
    (JuliaLean.base.int.add x y).val = wrapInt t (x.val + y.val) := by
  unfold JuliaLean.base.int.add JuliaLean.base.int.add_int jlAddInt fromJInt
  rw [← BitVec.ofInt_add, toJInt_ofInt]
  rfl

@[simp] theorem neg_val {t : IntTy} (x : JInt t) :
    (JuliaLean.base.int.neg x).val = wrapInt t (-x.val) := by
  unfold JuliaLean.base.int.neg JuliaLean.base.int.neg_int jlNegInt fromJInt
  rw [← BitVec.ofInt_neg, toJInt_ofInt]
  rfl

@[simp] theorem mulSame_val {t : IntTy} (x y : JInt t) :
    (JuliaLean.base.int.mulSame x y).val = wrapInt t (x.val * y.val) := by
  have h : (JuliaLean.base.int.mul_int x y).val = wrapInt t (x.val * y.val) := by
    unfold JuliaLean.base.int.mul_int jlMulInt fromJInt
    rw [← BitVec.ofInt_mul, toJInt_ofInt]
    rfl
  cases t <;> exact h

end ComplexArithmetic
end JuliaLean.Proofs.RemainingGaps
