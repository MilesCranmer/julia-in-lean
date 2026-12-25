import JuliaLean.Proofs.base.rational.ExactArithmeticContracts

namespace JuliaLean.Statements.rational.Layer11

open JuliaLean JuliaLean.base.rational
open JuliaLean.Proofs.base.rational.Layer4

private abbrev x : Rat .i8 := ⟨JInt.lit .i8 (-1), JInt.lit .i8 1⟩
private abbrev k : JInt .u8 := JInt.lit .u8 0
private abbrev i : IntegerParameters (JInt .i8) := .bits .i8
private abbrev j : IntegerParameters (JInt .u8) := .bits .u8
private abbrev p : IntegerParameters (JInt (IntTy.i8.promote .u8)) := .bits (IntTy.i8.promote .u8)
private abbrev m : PromotionParameters i j p := .bits .i8 .u8

/-- The checked promotion of the original numerator also applies when multiplying by zero. -/
theorem scalarMultiplicationMixedSign_checkedPromotion :
    mulRatIntSource m.prom (dg p p) x k = .error (.inexactError (IntTy.i8.promote .u8).name) := by
  decide +kernel

end JuliaLean.Statements.rational.Layer11
