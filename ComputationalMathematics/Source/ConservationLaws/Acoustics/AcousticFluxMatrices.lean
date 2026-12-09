/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.LinearAcoustics
import ComputationalMathematics.Source.ConservationLaws.WavePropagation.SignedSpectralMatrices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Acoustics split matrices

The convected acoustics matrix of the relation has eigenvalues `u₀-c` and
`u₀+c`, with the two acoustic eigenvectors already used in.
Applying gives explicit positive and negative coefficient parts.
-/

namespace NumStability

/-- Acoustics characteristic speeds in left/right wave order. -/
def acousticSpeeds (backgroundVelocity soundSpeed : ℝ) :
    Fin 2 → ℝ :=
  ![backgroundVelocity - soundSpeed,
    backgroundVelocity + soundSpeed]

/-- The positive spectral part of the convected acoustics matrix. -/
noncomputable def acousticPositiveMatrix
    (density soundSpeed backgroundVelocity : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  linearAcousticsEigenvectorMatrix density soundSpeed *
    Matrix.diagonal (fun p =>
      positiveVelocity
        (acousticSpeeds backgroundVelocity soundSpeed p)) *
    (linearAcousticsEigenvectorMatrix density soundSpeed)⁻¹

/-- The negative spectral part of the convected acoustics matrix. -/
noncomputable def acousticNegativeMatrix
    (density soundSpeed backgroundVelocity : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  linearAcousticsEigenvectorMatrix density soundSpeed *
    Matrix.diagonal (fun p =>
      negativeVelocity
        (acousticSpeeds backgroundVelocity soundSpeed p)) *
    (linearAcousticsEigenvectorMatrix density soundSpeed)⁻¹

/-- The displayed acoustics inverse is the actual matrix
inverse when the acoustic impedance is nonzero. -/
theorem acousticEigenvectorMatrix_inverse
    (density soundSpeed : ℝ)
    (himpedance : acousticImpedance density soundSpeed ≠ 0) :
    (linearAcousticsEigenvectorMatrix density soundSpeed)⁻¹ =
      linearAcousticsEigenvectorMatrixInverse density soundSpeed := by
  have hdensity : density ≠ 0 := by
    intro h
    exact himpedance (by simp [acousticImpedance, h])
  have hspeed : soundSpeed ≠ 0 := by
    intro h
    exact himpedance (by simp [acousticImpedance, h])
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [linearAcousticsEigenvectorMatrix,
      linearAcousticsEigenvectorMatrixInverse, acousticImpedance,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hdensity, hspeed] <;> ring

/-- explicit entries of both signed acoustics matrices. -/
theorem acousticMatrices
    (density soundSpeed backgroundVelocity : ℝ)
    (himpedance : acousticImpedance density soundSpeed ≠ 0) :
    let Z := acousticImpedance density soundSpeed
    let aPlus := max (backgroundVelocity - soundSpeed) 0
    let bPlus := max (backgroundVelocity + soundSpeed) 0
    let aMinus := min (backgroundVelocity - soundSpeed) 0
    let bMinus := min (backgroundVelocity + soundSpeed) 0
    acousticPositiveMatrix density soundSpeed backgroundVelocity =
        !![(aPlus + bPlus) / 2, Z * (bPlus - aPlus) / 2;
           (bPlus - aPlus) / (2 * Z), (aPlus + bPlus) / 2] ∧
      acousticNegativeMatrix density soundSpeed backgroundVelocity =
        !![(aMinus + bMinus) / 2, Z * (bMinus - aMinus) / 2;
           (bMinus - aMinus) / (2 * Z), (aMinus + bMinus) / 2] := by
  dsimp only
  have hdensity : density ≠ 0 := by
    intro h
    exact himpedance (by simp [acousticImpedance, h])
  have hspeed : soundSpeed ≠ 0 := by
    intro h
    exact himpedance (by simp [acousticImpedance, h])
  rw [acousticPositiveMatrix,
    acousticNegativeMatrix,
    acousticEigenvectorMatrix_inverse density soundSpeed himpedance]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [linearAcousticsEigenvectorMatrix,
        linearAcousticsEigenvectorMatrixInverse,
        acousticSpeeds,
        positiveVelocity, acousticImpedance,
        Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two] <;>
      field_simp [hdensity, hspeed] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [linearAcousticsEigenvectorMatrix,
        linearAcousticsEigenvectorMatrixInverse,
        acousticSpeeds,
        negativeVelocity, acousticImpedance,
        Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two] <;>
      field_simp [hdensity, hspeed] <;> ring

end NumStability
