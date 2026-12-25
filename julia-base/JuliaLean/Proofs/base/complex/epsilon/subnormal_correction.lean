import JuliaLean.Proofs.base.complex.epsilon.finite_bounds

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

section

set_option linter.unusedSimpArgs false

-- EpsilonLowCorrectionPart
namespace JuliaLean.Derived.Topic10.Group1
open JuliaLean JuliaLean.Float JuliaLean.base.complex
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 5000

theorem floatCheckEpsilonLowRow0 (d : Nat) (hd : d ≤ 0) :
    Epsilon.correction (EpsilonExact.power (-511)) (EpsilonExact.power (-511-(d : Int)))
      (F64.ofBits (512*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (512*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 := by omega
  subst d
  rw [floatCheckEpsilonCoefficient0]
  decide

theorem floatCheckEpsilonLowRow1 (d : Nat) (hd : d ≤ 1) :
    Epsilon.correction (EpsilonExact.power (-510)) (EpsilonExact.power (-510-(d : Int)))
      (F64.ofBits (513*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (513*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 := by omega
  rcases hc with rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide

theorem floatCheckEpsilonLowRow2 (d : Nat) (hd : d ≤ 2) :
    Epsilon.correction (EpsilonExact.power (-509)) (EpsilonExact.power (-509-(d : Int)))
      (F64.ofBits (514*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (514*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hc with rfl | rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide

theorem floatCheckEpsilonLowRow3 (d : Nat) (hd : d ≤ 3) :
    Epsilon.correction (EpsilonExact.power (-508)) (EpsilonExact.power (-508-(d : Int)))
      (F64.ofBits (515*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (515*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide
  · rw [floatCheckEpsilonCoefficient3]
    decide

theorem floatCheckEpsilonLowRow4 (d : Nat) (hd : d ≤ 4) :
    Epsilon.correction (EpsilonExact.power (-507)) (EpsilonExact.power (-507-(d : Int)))
      (F64.ofBits (516*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (516*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide
  · rw [floatCheckEpsilonCoefficient3]
    decide
  · rw [floatCheckEpsilonCoefficient4]
    decide

theorem floatCheckEpsilonLowRow5 (d : Nat) (hd : d ≤ 5) :
    Epsilon.correction (EpsilonExact.power (-506)) (EpsilonExact.power (-506-(d : Int)))
      (F64.ofBits (517*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (517*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide
  · rw [floatCheckEpsilonCoefficient3]
    decide
  · rw [floatCheckEpsilonCoefficient4]
    decide
  · rw [floatCheckEpsilonCoefficient5]
    decide

theorem floatCheckEpsilonLowRow6 (d : Nat) (hd : d ≤ 6) :
    Epsilon.correction (EpsilonExact.power (-505)) (EpsilonExact.power (-505-(d : Int)))
      (F64.ofBits (518*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (518*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide
  · rw [floatCheckEpsilonCoefficient3]
    decide
  · rw [floatCheckEpsilonCoefficient4]
    decide
  · rw [floatCheckEpsilonCoefficient5]
    decide
  · rw [floatCheckEpsilonCoefficient6]
    decide

theorem floatCheckEpsilonLowRow7 (d : Nat) (hd : d ≤ 7) :
    Epsilon.correction (EpsilonExact.power (-504)) (EpsilonExact.power (-504-(d : Int)))
      (F64.ofBits (519*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (519*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide
  · rw [floatCheckEpsilonCoefficient3]
    decide
  · rw [floatCheckEpsilonCoefficient4]
    decide
  · rw [floatCheckEpsilonCoefficient5]
    decide
  · rw [floatCheckEpsilonCoefficient6]
    decide
  · rw [floatCheckEpsilonCoefficient7]
    decide

theorem floatCheckEpsilonLowRow8 (d : Nat) (hd : d ≤ 8) :
    Epsilon.correction (EpsilonExact.power (-503)) (EpsilonExact.power (-503-(d : Int)))
      (F64.ofBits (520*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (520*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide
  · rw [floatCheckEpsilonCoefficient3]
    decide
  · rw [floatCheckEpsilonCoefficient4]
    decide
  · rw [floatCheckEpsilonCoefficient5]
    decide
  · rw [floatCheckEpsilonCoefficient6]
    decide
  · rw [floatCheckEpsilonCoefficient7]
    decide
  · rw [floatCheckEpsilonCoefficient8]
    decide

theorem floatCheckEpsilonLowRow9 (d : Nat) (hd : d ≤ 9) :
    Epsilon.correction (EpsilonExact.power (-502)) (EpsilonExact.power (-502-(d : Int)))
      (F64.ofBits (521*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (521*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide
  · rw [floatCheckEpsilonCoefficient3]
    decide
  · rw [floatCheckEpsilonCoefficient4]
    decide
  · rw [floatCheckEpsilonCoefficient5]
    decide
  · rw [floatCheckEpsilonCoefficient6]
    decide
  · rw [floatCheckEpsilonCoefficient7]
    decide
  · rw [floatCheckEpsilonCoefficient8]
    decide
  · rw [floatCheckEpsilonCoefficient9]
    decide

theorem floatCheckEpsilonLowRow10 (d : Nat) (hd : d ≤ 10) :
    Epsilon.correction (EpsilonExact.power (-501)) (EpsilonExact.power (-501-(d : Int)))
      (F64.ofBits (522*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (522*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide
  · rw [floatCheckEpsilonCoefficient3]
    decide
  · rw [floatCheckEpsilonCoefficient4]
    decide
  · rw [floatCheckEpsilonCoefficient5]
    decide
  · rw [floatCheckEpsilonCoefficient6]
    decide
  · rw [floatCheckEpsilonCoefficient7]
    decide
  · rw [floatCheckEpsilonCoefficient8]
    decide
  · rw [floatCheckEpsilonCoefficient9]
    decide
  · rw [floatCheckEpsilonCoefficient10]
    decide

theorem floatCheckEpsilonLowRow11 (d : Nat) (hd : d ≤ 11) :
    Epsilon.correction (EpsilonExact.power (-500)) (EpsilonExact.power (-500-(d : Int)))
      (F64.ofBits (523*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (523*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide
  · rw [floatCheckEpsilonCoefficient3]
    decide
  · rw [floatCheckEpsilonCoefficient4]
    decide
  · rw [floatCheckEpsilonCoefficient5]
    decide
  · rw [floatCheckEpsilonCoefficient6]
    decide
  · rw [floatCheckEpsilonCoefficient7]
    decide
  · rw [floatCheckEpsilonCoefficient8]
    decide
  · rw [floatCheckEpsilonCoefficient9]
    decide
  · rw [floatCheckEpsilonCoefficient10]
    decide
  · rw [floatCheckEpsilonCoefficient11]
    decide

theorem floatCheckEpsilonLowRow12 (d : Nat) (hd : d ≤ 12) :
    Epsilon.correction (EpsilonExact.power (-499)) (EpsilonExact.power (-499-(d : Int)))
      (F64.ofBits (524*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (524*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide
  · rw [floatCheckEpsilonCoefficient3]
    decide
  · rw [floatCheckEpsilonCoefficient4]
    decide
  · rw [floatCheckEpsilonCoefficient5]
    decide
  · rw [floatCheckEpsilonCoefficient6]
    decide
  · rw [floatCheckEpsilonCoefficient7]
    decide
  · rw [floatCheckEpsilonCoefficient8]
    decide
  · rw [floatCheckEpsilonCoefficient9]
    decide
  · rw [floatCheckEpsilonCoefficient10]
    decide
  · rw [floatCheckEpsilonCoefficient11]
    decide
  · rw [floatCheckEpsilonCoefficient12]
    decide

theorem floatCheckEpsilonLowRow13 (d : Nat) (hd : d ≤ 13) :
    Epsilon.correction (EpsilonExact.power (-498)) (EpsilonExact.power (-498-(d : Int)))
      (F64.ofBits (525*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (525*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide
  · rw [floatCheckEpsilonCoefficient3]
    decide
  · rw [floatCheckEpsilonCoefficient4]
    decide
  · rw [floatCheckEpsilonCoefficient5]
    decide
  · rw [floatCheckEpsilonCoefficient6]
    decide
  · rw [floatCheckEpsilonCoefficient7]
    decide
  · rw [floatCheckEpsilonCoefficient8]
    decide
  · rw [floatCheckEpsilonCoefficient9]
    decide
  · rw [floatCheckEpsilonCoefficient10]
    decide
  · rw [floatCheckEpsilonCoefficient11]
    decide
  · rw [floatCheckEpsilonCoefficient12]
    decide
  · rw [floatCheckEpsilonCoefficient13]
    decide

theorem floatCheckEpsilonLowRow14 (d : Nat) (hd : d ≤ 14) :
    Epsilon.correction (EpsilonExact.power (-497)) (EpsilonExact.power (-497-(d : Int)))
      (F64.ofBits (526*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (526*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide
  · rw [floatCheckEpsilonCoefficient3]
    decide
  · rw [floatCheckEpsilonCoefficient4]
    decide
  · rw [floatCheckEpsilonCoefficient5]
    decide
  · rw [floatCheckEpsilonCoefficient6]
    decide
  · rw [floatCheckEpsilonCoefficient7]
    decide
  · rw [floatCheckEpsilonCoefficient8]
    decide
  · rw [floatCheckEpsilonCoefficient9]
    decide
  · rw [floatCheckEpsilonCoefficient10]
    decide
  · rw [floatCheckEpsilonCoefficient11]
    decide
  · rw [floatCheckEpsilonCoefficient12]
    decide
  · rw [floatCheckEpsilonCoefficient13]
    decide
  · rw [floatCheckEpsilonCoefficient14]
    decide

theorem floatCheckEpsilonLowRow15 (d : Nat) (hd : d ≤ 15) :
    Epsilon.correction (EpsilonExact.power (-496)) (EpsilonExact.power (-496-(d : Int)))
      (F64.ofBits (527*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (527*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide
  · rw [floatCheckEpsilonCoefficient3]
    decide
  · rw [floatCheckEpsilonCoefficient4]
    decide
  · rw [floatCheckEpsilonCoefficient5]
    decide
  · rw [floatCheckEpsilonCoefficient6]
    decide
  · rw [floatCheckEpsilonCoefficient7]
    decide
  · rw [floatCheckEpsilonCoefficient8]
    decide
  · rw [floatCheckEpsilonCoefficient9]
    decide
  · rw [floatCheckEpsilonCoefficient10]
    decide
  · rw [floatCheckEpsilonCoefficient11]
    decide
  · rw [floatCheckEpsilonCoefficient12]
    decide
  · rw [floatCheckEpsilonCoefficient13]
    decide
  · rw [floatCheckEpsilonCoefficient14]
    decide
  · rw [floatCheckEpsilonCoefficient15]
    decide

theorem floatCheckEpsilonLowRow16 (d : Nat) (hd : d ≤ 16) :
    Epsilon.correction (EpsilonExact.power (-495)) (EpsilonExact.power (-495-(d : Int)))
      (F64.ofBits (528*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (528*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide
  · rw [floatCheckEpsilonCoefficient3]
    decide
  · rw [floatCheckEpsilonCoefficient4]
    decide
  · rw [floatCheckEpsilonCoefficient5]
    decide
  · rw [floatCheckEpsilonCoefficient6]
    decide
  · rw [floatCheckEpsilonCoefficient7]
    decide
  · rw [floatCheckEpsilonCoefficient8]
    decide
  · rw [floatCheckEpsilonCoefficient9]
    decide
  · rw [floatCheckEpsilonCoefficient10]
    decide
  · rw [floatCheckEpsilonCoefficient11]
    decide
  · rw [floatCheckEpsilonCoefficient12]
    decide
  · rw [floatCheckEpsilonCoefficient13]
    decide
  · rw [floatCheckEpsilonCoefficient14]
    decide
  · rw [floatCheckEpsilonCoefficient15]
    decide
  · rw [floatCheckEpsilonCoefficient16]
    decide

theorem floatCheckEpsilonLowRow17 (d : Nat) (hd : d ≤ 17) :
    Epsilon.correction (EpsilonExact.power (-494)) (EpsilonExact.power (-494-(d : Int)))
      (F64.ofBits (529*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (529*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide
  · rw [floatCheckEpsilonCoefficient3]
    decide
  · rw [floatCheckEpsilonCoefficient4]
    decide
  · rw [floatCheckEpsilonCoefficient5]
    decide
  · rw [floatCheckEpsilonCoefficient6]
    decide
  · rw [floatCheckEpsilonCoefficient7]
    decide
  · rw [floatCheckEpsilonCoefficient8]
    decide
  · rw [floatCheckEpsilonCoefficient9]
    decide
  · rw [floatCheckEpsilonCoefficient10]
    decide
  · rw [floatCheckEpsilonCoefficient11]
    decide
  · rw [floatCheckEpsilonCoefficient12]
    decide
  · rw [floatCheckEpsilonCoefficient13]
    decide
  · rw [floatCheckEpsilonCoefficient14]
    decide
  · rw [floatCheckEpsilonCoefficient15]
    decide
  · rw [floatCheckEpsilonCoefficient16]
    decide
  · rw [floatCheckEpsilonCoefficient17]
    decide

theorem floatCheckEpsilonLowRow18 (d : Nat) (hd : d ≤ 18) :
    Epsilon.correction (EpsilonExact.power (-493)) (EpsilonExact.power (-493-(d : Int)))
      (F64.ofBits (530*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (530*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide
  · rw [floatCheckEpsilonCoefficient3]
    decide
  · rw [floatCheckEpsilonCoefficient4]
    decide
  · rw [floatCheckEpsilonCoefficient5]
    decide
  · rw [floatCheckEpsilonCoefficient6]
    decide
  · rw [floatCheckEpsilonCoefficient7]
    decide
  · rw [floatCheckEpsilonCoefficient8]
    decide
  · rw [floatCheckEpsilonCoefficient9]
    decide
  · rw [floatCheckEpsilonCoefficient10]
    decide
  · rw [floatCheckEpsilonCoefficient11]
    decide
  · rw [floatCheckEpsilonCoefficient12]
    decide
  · rw [floatCheckEpsilonCoefficient13]
    decide
  · rw [floatCheckEpsilonCoefficient14]
    decide
  · rw [floatCheckEpsilonCoefficient15]
    decide
  · rw [floatCheckEpsilonCoefficient16]
    decide
  · rw [floatCheckEpsilonCoefficient17]
    decide
  · rw [floatCheckEpsilonCoefficient18]
    decide

theorem floatCheckEpsilonLowRow19 (d : Nat) (hd : d ≤ 19) :
    Epsilon.correction (EpsilonExact.power (-492)) (EpsilonExact.power (-492-(d : Int)))
      (F64.ofBits (531*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (531*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide
  · rw [floatCheckEpsilonCoefficient3]
    decide
  · rw [floatCheckEpsilonCoefficient4]
    decide
  · rw [floatCheckEpsilonCoefficient5]
    decide
  · rw [floatCheckEpsilonCoefficient6]
    decide
  · rw [floatCheckEpsilonCoefficient7]
    decide
  · rw [floatCheckEpsilonCoefficient8]
    decide
  · rw [floatCheckEpsilonCoefficient9]
    decide
  · rw [floatCheckEpsilonCoefficient10]
    decide
  · rw [floatCheckEpsilonCoefficient11]
    decide
  · rw [floatCheckEpsilonCoefficient12]
    decide
  · rw [floatCheckEpsilonCoefficient13]
    decide
  · rw [floatCheckEpsilonCoefficient14]
    decide
  · rw [floatCheckEpsilonCoefficient15]
    decide
  · rw [floatCheckEpsilonCoefficient16]
    decide
  · rw [floatCheckEpsilonCoefficient17]
    decide
  · rw [floatCheckEpsilonCoefficient18]
    decide
  · rw [floatCheckEpsilonCoefficient19]
    decide

theorem floatCheckEpsilonLowRow20 (d : Nat) (hd : d ≤ 20) :
    Epsilon.correction (EpsilonExact.power (-491)) (EpsilonExact.power (-491-(d : Int)))
      (F64.ofBits (532*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (532*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide
  · rw [floatCheckEpsilonCoefficient3]
    decide
  · rw [floatCheckEpsilonCoefficient4]
    decide
  · rw [floatCheckEpsilonCoefficient5]
    decide
  · rw [floatCheckEpsilonCoefficient6]
    decide
  · rw [floatCheckEpsilonCoefficient7]
    decide
  · rw [floatCheckEpsilonCoefficient8]
    decide
  · rw [floatCheckEpsilonCoefficient9]
    decide
  · rw [floatCheckEpsilonCoefficient10]
    decide
  · rw [floatCheckEpsilonCoefficient11]
    decide
  · rw [floatCheckEpsilonCoefficient12]
    decide
  · rw [floatCheckEpsilonCoefficient13]
    decide
  · rw [floatCheckEpsilonCoefficient14]
    decide
  · rw [floatCheckEpsilonCoefficient15]
    decide
  · rw [floatCheckEpsilonCoefficient16]
    decide
  · rw [floatCheckEpsilonCoefficient17]
    decide
  · rw [floatCheckEpsilonCoefficient18]
    decide
  · rw [floatCheckEpsilonCoefficient19]
    decide
  · rw [floatCheckEpsilonCoefficient20]
    decide

theorem floatCheckEpsilonLowRow21 (d : Nat) (hd : d ≤ 21) :
    Epsilon.correction (EpsilonExact.power (-490)) (EpsilonExact.power (-490-(d : Int)))
      (F64.ofBits (533*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (533*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide
  · rw [floatCheckEpsilonCoefficient3]
    decide
  · rw [floatCheckEpsilonCoefficient4]
    decide
  · rw [floatCheckEpsilonCoefficient5]
    decide
  · rw [floatCheckEpsilonCoefficient6]
    decide
  · rw [floatCheckEpsilonCoefficient7]
    decide
  · rw [floatCheckEpsilonCoefficient8]
    decide
  · rw [floatCheckEpsilonCoefficient9]
    decide
  · rw [floatCheckEpsilonCoefficient10]
    decide
  · rw [floatCheckEpsilonCoefficient11]
    decide
  · rw [floatCheckEpsilonCoefficient12]
    decide
  · rw [floatCheckEpsilonCoefficient13]
    decide
  · rw [floatCheckEpsilonCoefficient14]
    decide
  · rw [floatCheckEpsilonCoefficient15]
    decide
  · rw [floatCheckEpsilonCoefficient16]
    decide
  · rw [floatCheckEpsilonCoefficient17]
    decide
  · rw [floatCheckEpsilonCoefficient18]
    decide
  · rw [floatCheckEpsilonCoefficient19]
    decide
  · rw [floatCheckEpsilonCoefficient20]
    decide
  · rw [floatCheckEpsilonCoefficient21]
    decide

theorem floatCheckEpsilonLowRow22 (d : Nat) (hd : d ≤ 22) :
    Epsilon.correction (EpsilonExact.power (-489)) (EpsilonExact.power (-489-(d : Int)))
      (F64.ofBits (534*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (534*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide
  · rw [floatCheckEpsilonCoefficient3]
    decide
  · rw [floatCheckEpsilonCoefficient4]
    decide
  · rw [floatCheckEpsilonCoefficient5]
    decide
  · rw [floatCheckEpsilonCoefficient6]
    decide
  · rw [floatCheckEpsilonCoefficient7]
    decide
  · rw [floatCheckEpsilonCoefficient8]
    decide
  · rw [floatCheckEpsilonCoefficient9]
    decide
  · rw [floatCheckEpsilonCoefficient10]
    decide
  · rw [floatCheckEpsilonCoefficient11]
    decide
  · rw [floatCheckEpsilonCoefficient12]
    decide
  · rw [floatCheckEpsilonCoefficient13]
    decide
  · rw [floatCheckEpsilonCoefficient14]
    decide
  · rw [floatCheckEpsilonCoefficient15]
    decide
  · rw [floatCheckEpsilonCoefficient16]
    decide
  · rw [floatCheckEpsilonCoefficient17]
    decide
  · rw [floatCheckEpsilonCoefficient18]
    decide
  · rw [floatCheckEpsilonCoefficient19]
    decide
  · rw [floatCheckEpsilonCoefficient20]
    decide
  · rw [floatCheckEpsilonCoefficient21]
    decide
  · rw [floatCheckEpsilonCoefficient22]
    decide

theorem floatCheckEpsilonLowRow23 (d : Nat) (hd : d ≤ 23) :
    Epsilon.correction (EpsilonExact.power (-488)) (EpsilonExact.power (-488-(d : Int)))
      (F64.ofBits (535*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (535*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22 ∨ d = 23 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide
  · rw [floatCheckEpsilonCoefficient3]
    decide
  · rw [floatCheckEpsilonCoefficient4]
    decide
  · rw [floatCheckEpsilonCoefficient5]
    decide
  · rw [floatCheckEpsilonCoefficient6]
    decide
  · rw [floatCheckEpsilonCoefficient7]
    decide
  · rw [floatCheckEpsilonCoefficient8]
    decide
  · rw [floatCheckEpsilonCoefficient9]
    decide
  · rw [floatCheckEpsilonCoefficient10]
    decide
  · rw [floatCheckEpsilonCoefficient11]
    decide
  · rw [floatCheckEpsilonCoefficient12]
    decide
  · rw [floatCheckEpsilonCoefficient13]
    decide
  · rw [floatCheckEpsilonCoefficient14]
    decide
  · rw [floatCheckEpsilonCoefficient15]
    decide
  · rw [floatCheckEpsilonCoefficient16]
    decide
  · rw [floatCheckEpsilonCoefficient17]
    decide
  · rw [floatCheckEpsilonCoefficient18]
    decide
  · rw [floatCheckEpsilonCoefficient19]
    decide
  · rw [floatCheckEpsilonCoefficient20]
    decide
  · rw [floatCheckEpsilonCoefficient21]
    decide
  · rw [floatCheckEpsilonCoefficient22]
    decide
  · rw [floatCheckEpsilonCoefficient23]
    decide

theorem floatCheckEpsilonLowRow24 (d : Nat) (hd : d ≤ 24) :
    Epsilon.correction (EpsilonExact.power (-487)) (EpsilonExact.power (-487-(d : Int)))
      (F64.ofBits (536*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (536*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22 ∨ d = 23 ∨ d = 24 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide
  · rw [floatCheckEpsilonCoefficient3]
    decide
  · rw [floatCheckEpsilonCoefficient4]
    decide
  · rw [floatCheckEpsilonCoefficient5]
    decide
  · rw [floatCheckEpsilonCoefficient6]
    decide
  · rw [floatCheckEpsilonCoefficient7]
    decide
  · rw [floatCheckEpsilonCoefficient8]
    decide
  · rw [floatCheckEpsilonCoefficient9]
    decide
  · rw [floatCheckEpsilonCoefficient10]
    decide
  · rw [floatCheckEpsilonCoefficient11]
    decide
  · rw [floatCheckEpsilonCoefficient12]
    decide
  · rw [floatCheckEpsilonCoefficient13]
    decide
  · rw [floatCheckEpsilonCoefficient14]
    decide
  · rw [floatCheckEpsilonCoefficient15]
    decide
  · rw [floatCheckEpsilonCoefficient16]
    decide
  · rw [floatCheckEpsilonCoefficient17]
    decide
  · rw [floatCheckEpsilonCoefficient18]
    decide
  · rw [floatCheckEpsilonCoefficient19]
    decide
  · rw [floatCheckEpsilonCoefficient20]
    decide
  · rw [floatCheckEpsilonCoefficient21]
    decide
  · rw [floatCheckEpsilonCoefficient22]
    decide
  · rw [floatCheckEpsilonCoefficient23]
    decide
  · rw [floatCheckEpsilonCoefficient24]
    decide

theorem floatCheckEpsilonLowRow25 (d : Nat) (hd : d ≤ 25) :
    Epsilon.correction (EpsilonExact.power (-486)) (EpsilonExact.power (-486-(d : Int)))
      (F64.ofBits (537*2^52+(EpsilonSqrt.coefficient d-2^52))) = F64.ofBits (537*2^52+(EpsilonSqrt.coefficient d-2^52)) := by
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22 ∨ d = 23 ∨ d = 24 ∨ d = 25 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [floatCheckEpsilonCoefficient0]
    decide
  · rw [floatCheckEpsilonCoefficient1]
    decide
  · rw [floatCheckEpsilonCoefficient2]
    decide
  · rw [floatCheckEpsilonCoefficient3]
    decide
  · rw [floatCheckEpsilonCoefficient4]
    decide
  · rw [floatCheckEpsilonCoefficient5]
    decide
  · rw [floatCheckEpsilonCoefficient6]
    decide
  · rw [floatCheckEpsilonCoefficient7]
    decide
  · rw [floatCheckEpsilonCoefficient8]
    decide
  · rw [floatCheckEpsilonCoefficient9]
    decide
  · rw [floatCheckEpsilonCoefficient10]
    decide
  · rw [floatCheckEpsilonCoefficient11]
    decide
  · rw [floatCheckEpsilonCoefficient12]
    decide
  · rw [floatCheckEpsilonCoefficient13]
    decide
  · rw [floatCheckEpsilonCoefficient14]
    decide
  · rw [floatCheckEpsilonCoefficient15]
    decide
  · rw [floatCheckEpsilonCoefficient16]
    decide
  · rw [floatCheckEpsilonCoefficient17]
    decide
  · rw [floatCheckEpsilonCoefficient18]
    decide
  · rw [floatCheckEpsilonCoefficient19]
    decide
  · rw [floatCheckEpsilonCoefficient20]
    decide
  · rw [floatCheckEpsilonCoefficient21]
    decide
  · rw [floatCheckEpsilonCoefficient22]
    decide
  · rw [floatCheckEpsilonCoefficient23]
    decide
  · rw [floatCheckEpsilonCoefficient24]
    decide
  · rw [floatCheckEpsilonCoefficient25]
    decide

theorem floatCheckEpsilonCorrectionLow (p : Int) (d : Nat)
    (hplo : -511 ≤ p) (hphi : p ≤ -486) (hd : d ≤ 26) (hdp : (d : Int) ≤ p+511) :
    let h := F64.ofBits ((p+1023).toNat*2^52+(EpsilonSqrt.coefficient d-2^52))
    Epsilon.correction (EpsilonExact.power p) (EpsilonExact.power (p-d)) h = h := by
  have hp : p = -511 ∨ p = -510 ∨ p = -509 ∨ p = -508 ∨ p = -507 ∨ p = -506 ∨ p = -505 ∨ p = -504 ∨ p = -503 ∨ p = -502 ∨ p = -501 ∨ p = -500 ∨ p = -499 ∨ p = -498 ∨ p = -497 ∨ p = -496 ∨ p = -495 ∨ p = -494 ∨ p = -493 ∨ p = -492 ∨ p = -491 ∨ p = -490 ∨ p = -489 ∨ p = -488 ∨ p = -487 ∨ p = -486 := by omega
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact floatCheckEpsilonLowRow0 d (by omega)
  · exact floatCheckEpsilonLowRow1 d (by omega)
  · exact floatCheckEpsilonLowRow2 d (by omega)
  · exact floatCheckEpsilonLowRow3 d (by omega)
  · exact floatCheckEpsilonLowRow4 d (by omega)
  · exact floatCheckEpsilonLowRow5 d (by omega)
  · exact floatCheckEpsilonLowRow6 d (by omega)
  · exact floatCheckEpsilonLowRow7 d (by omega)
  · exact floatCheckEpsilonLowRow8 d (by omega)
  · exact floatCheckEpsilonLowRow9 d (by omega)
  · exact floatCheckEpsilonLowRow10 d (by omega)
  · exact floatCheckEpsilonLowRow11 d (by omega)
  · exact floatCheckEpsilonLowRow12 d (by omega)
  · exact floatCheckEpsilonLowRow13 d (by omega)
  · exact floatCheckEpsilonLowRow14 d (by omega)
  · exact floatCheckEpsilonLowRow15 d (by omega)
  · exact floatCheckEpsilonLowRow16 d (by omega)
  · exact floatCheckEpsilonLowRow17 d (by omega)
  · exact floatCheckEpsilonLowRow18 d (by omega)
  · exact floatCheckEpsilonLowRow19 d (by omega)
  · exact floatCheckEpsilonLowRow20 d (by omega)
  · exact floatCheckEpsilonLowRow21 d (by omega)
  · exact floatCheckEpsilonLowRow22 d (by omega)
  · exact floatCheckEpsilonLowRow23 d (by omega)
  · exact floatCheckEpsilonLowRow24 d (by omega)
  · exact floatCheckEpsilonLowRow25 d (by omega)

end JuliaLean.Derived.Topic10.Group1

-- EpsilonTailPart
namespace JuliaLean.Derived.Topic10.Group1.Epsilon

open JuliaLean JuliaLean.Float JuliaLean.Promotion JuliaLean.base.complex
open JuliaLean.Proofs.base.complex
open JuliaLean.base.complex.Models1Group19
open JuliaLean.Proofs.base.complex.Models1Group19
open Scalar.ProofsBits Scalar.ProofRound EpsilonExact EpsilonSqrt

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 5000

def CorrectionProperty : Prop :=
  ∀ a : Int, ∀ d : Nat, -511 ≤ a → a ≤ 511 → d ≤ 26 → -511 ≤ a-d →
    correction (power a) (power (a-d))
      (F64.ofBits ((a+1023).toNat*2^52+(coefficient d-2^52))) =
      F64.ofBits ((a+1023).toNat*2^52+(coefficient d-2^52))

theorem tail_of_correction (hcorr : CorrectionProperty) : TailProperty := by
  intro a t d ha0 ha1 hd haq hp0 hp1 hpq ht
  have ht0 : -1074 ≤ t := by rcases ht with ht | ht | ht <;> omega
  have ht1 : t ≤ 1023 := by rcases ht with ht | ht | ht <;> omega
  obtain ⟨i, j, he, hr⟩ := EpsilonBounds.tail_raw a t d ha0 ha1 ht0 ht1 hd hp0 hp1
    (hcorr a d ha0 ha1 hd haq)
  let r := F64.roundRat ((coefficient d*2^i : Nat) : Int) (2^j) false
  have hlo := EpsilonBounds.lower_bound (a+t) d i j hp0 hp1 hpq hd he
  have hhi := EpsilonBounds.upper_bound (a+t) d i j hp0 hp1 hd he
  have heps := floatCheckEpsilonUpperEndpointSum (a+t) d i j hd hpq hp1 he
  refine ⟨r, hr, hlo.1, hlo.2.1, hlo.2.2.1, hlo.2.2.2, ?_⟩
  let endpoint := F64.roundRat (((2^52+2^(52-d))*2^i : Nat) : Int) (2^j) false
  have hden := rat_den_pos endpoint heps.1
  have hpd := rat_den_pos (power (a+t)) (power_classes (a+t) hp0 (by omega)).1
  have hqd := rat_den_pos (power (a+t-d)) (power_classes (a+t-d) hpq (by omega)).1
  have hsum : 0 < (RatSum (rat (power (a+t))) (rat (power (a+t-d)))).2 := Int.mul_pos hpd hqd
  exact (rat_equiv_right _ _ _ hden hsum heps.2.2).mp hhi

def HighCorrectionProperty : Prop :=
  ∀ a : Int, ∀ d : Nat, -485 ≤ a → a ≤ 511 → d ≤ 26 →
    correction (power a) (power (a-d))
      (F64.ofBits ((a+1023).toNat*2^52+(coefficient d-2^52))) =
      F64.ofBits ((a+1023).toNat*2^52+(coefficient d-2^52))

theorem correction_of_high (hhigh : HighCorrectionProperty) : CorrectionProperty := by
  intro a d ha0 ha1 hd haq
  by_cases hhi : -485 ≤ a
  · exact hhigh a d hhi ha1 hd
  · exact floatCheckEpsilonCorrectionLow a d ha0 (by omega) hd (by omega)

theorem complex_epsilon_of_high (hhigh : HighCorrectionProperty) : ComplexEpsilon :=
  complex_epsilon_of_tail (tail_of_correction (correction_of_high hhigh))

end JuliaLean.Derived.Topic10.Group1.Epsilon

end
