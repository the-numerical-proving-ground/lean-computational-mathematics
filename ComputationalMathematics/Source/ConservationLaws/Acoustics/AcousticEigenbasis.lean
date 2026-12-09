/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.Acoustics.AcousticFluxMatrices
import ComputationalMathematics.Source.ConservationLaws.Acoustics.AcousticWaveStrengths
import ComputationalMathematics.Source.ConservationLaws.Acoustics.GodunovAcousticShifts
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic.Ring

/-!
# The physical acoustic eigenbasis

The existing acoustic eigenvector matrix gives a basis when its impedance
is nonzero. Its coordinate map is the inverse eigenvector matrix action.
-/

namespace NumStability

/-- The acoustic eigenvector matrix has nonzero determinant at nonzero
impedance. -/
theorem acousticEigenvectorMatrix_det_ne_zero
    (density soundSpeed : ℝ)
    (himpedance : acousticImpedance density soundSpeed ≠ 0) :
    (linearAcousticsEigenvectorMatrix density soundSpeed).det ≠ 0 := by
  have hdet : (linearAcousticsEigenvectorMatrix density soundSpeed).det =
      -2 * acousticImpedance density soundSpeed := by
    simp [linearAcousticsEigenvectorMatrix, acousticImpedance,
      Matrix.det_fin_two_of]
    ring
  rw [hdet]
  exact mul_ne_zero (by norm_num) himpedance

/-- The two acoustic eigenvectors, as an actual basis of pressure and
particle-velocity states. -/
noncomputable def acousticEigenbasis
    (density soundSpeed : ℝ)
    (himpedance : acousticImpedance density soundSpeed ≠ 0) :
    Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := by
  letI : Invertible (linearAcousticsEigenvectorMatrix density soundSpeed).det :=
    invertibleOfNonzero
      (acousticEigenvectorMatrix_det_ne_zero density soundSpeed himpedance)
  letI : Invertible (linearAcousticsEigenvectorMatrix density soundSpeed) :=
    Matrix.invertibleOfDetInvertible _
  exact Module.Basis.ofEquivFun
    ((linearAcousticsEigenvectorMatrix density soundSpeed).toLinearEquiv'
      inferInstance).symm

/-- Each basis vector is the corresponding column of the existing
acoustic eigenvector matrix. -/
theorem acousticEigenbasis_apply
    (density soundSpeed : ℝ)
    (himpedance : acousticImpedance density soundSpeed ≠ 0)
    (p : Fin 2) :
    acousticEigenbasis density soundSpeed himpedance p =
      (linearAcousticsEigenvectorMatrix density soundSpeed).mulVec
        (Pi.single p 1) := by
  unfold acousticEigenbasis
  simp only [Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  change Matrix.toLin' (linearAcousticsEigenvectorMatrix density soundSpeed)
      (Pi.single p 1) =
    (linearAcousticsEigenvectorMatrix density soundSpeed).mulVec
      (Pi.single p 1)
  exact Matrix.toLin'_apply _ _

/-- The first basis vector is the existing left acoustic eigenvector. -/
theorem acousticEigenbasis_zero
    (density soundSpeed : ℝ)
    (himpedance : acousticImpedance density soundSpeed ≠ 0) :
    acousticEigenbasis density soundSpeed himpedance 0 =
      linearAcousticsLeftEigenvector density soundSpeed := by
  rw [acousticEigenbasis_apply]
  ext k
  fin_cases k <;>
    simp [linearAcousticsEigenvectorMatrix,
      linearAcousticsLeftEigenvector, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]

/-- The second basis vector is the existing right acoustic eigenvector. -/
theorem acousticEigenbasis_one
    (density soundSpeed : ℝ)
    (himpedance : acousticImpedance density soundSpeed ≠ 0) :
    acousticEigenbasis density soundSpeed himpedance 1 =
      linearAcousticsRightEigenvector density soundSpeed := by
  rw [acousticEigenbasis_apply]
  ext k
  fin_cases k <;>
    simp [linearAcousticsEigenvectorMatrix,
      linearAcousticsRightEigenvector, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]

/-- The physical convected acoustics matrix is diagonal in this basis,
with speeds `u₀-c` and `u₀+c`. -/
theorem acousticEigenbasis_eigen
    (density soundSpeed backgroundVelocity : ℝ)
    (himpedance : acousticImpedance density soundSpeed ≠ 0)
    (p : Fin 2) :
    (convectedLinearAcousticsMatrix (density * soundSpeed ^ 2)
        density backgroundVelocity).mulVec
        (acousticEigenbasis density soundSpeed himpedance p) =
      acousticSpeeds backgroundVelocity soundSpeed p •
        acousticEigenbasis density soundSpeed himpedance p := by
  have hdensity : density ≠ 0 := by
    intro h
    exact himpedance (by simp [acousticImpedance, h])
  fin_cases p
  · simpa [acousticSpeeds,
      acousticEigenbasis_zero] using
      convectedLinearAcousticsMatrix_mulVec_leftEigenvector
        (density * soundSpeed ^ 2) density soundSpeed
        backgroundVelocity hdensity rfl
  · simpa [acousticSpeeds,
      acousticEigenbasis_one] using
      convectedLinearAcousticsMatrix_mulVec_rightEigenvector
        (density * soundSpeed ^ 2) density soundSpeed
        backgroundVelocity hdensity rfl

/-- The physical convected acoustics matrix is real hyperbolic at
nonzero impedance. -/
theorem acoustic_hyperbolic
    (density soundSpeed backgroundVelocity : ℝ)
    (himpedance : acousticImpedance density soundSpeed ≠ 0) :
    IsRealHyperbolicMatrix
      (convectedLinearAcousticsMatrix (density * soundSpeed ^ 2)
        density backgroundVelocity) := by
  exact ⟨acousticSpeeds backgroundVelocity soundSpeed,
    acousticEigenbasis density soundSpeed himpedance,
    acousticEigenbasis_eigen density soundSpeed
      backgroundVelocity himpedance⟩

/-- The basis coordinates are the previously defined acoustic wave
strengths, obtained from the inverse eigenvector matrix. -/
theorem acousticEigenbasis_coordinates
    (density soundSpeed : ℝ)
    (himpedance : acousticImpedance density soundSpeed ≠ 0)
    (state : Fin 2 → ℝ) :
    (acousticEigenbasis density soundSpeed himpedance).equivFun state =
      acousticWaveStrengths density soundSpeed (state 0) (state 1) := by
  letI : Invertible (linearAcousticsEigenvectorMatrix density soundSpeed).det :=
    invertibleOfNonzero
      (acousticEigenvectorMatrix_det_ne_zero density soundSpeed himpedance)
  letI : Invertible (linearAcousticsEigenvectorMatrix density soundSpeed) :=
    Matrix.invertibleOfDetInvertible _
  unfold acousticEigenbasis acousticWaveStrengths
  simp only [Module.Basis.equivFun_ofEquivFun]
  rw [← acousticEigenvectorMatrix_inverse density soundSpeed himpedance]
  change ((linearAcousticsEigenvectorMatrix density soundSpeed).toLinearEquiv'
      inferInstance).symm state =
    (linearAcousticsEigenvectorMatrix density soundSpeed)⁻¹.mulVec
      ![state 0, state 1]
  rw [show ![state 0, state 1] = state by ext k; fin_cases k <;> rfl]
  rw [← Matrix.invOf_eq_nonsing_inv]
  exact congrArg (fun f : Module.End ℝ (Fin 2 → ℝ) => f state)
    ((linearAcousticsEigenvectorMatrix density soundSpeed).toLinearEquiv'_symm_apply
      inferInstance)

/-- Explicit characteristic coordinates of a pressure--velocity state. -/
theorem acousticEigenbasis_characteristics
    (density soundSpeed : ℝ)
    (himpedance : 0 < acousticImpedance density soundSpeed)
    (state : Fin 2 → ℝ) :
    let basis := acousticEigenbasis density soundSpeed
      (ne_of_gt himpedance)
    let Z := acousticImpedance density soundSpeed
    basis.equivFun state 0 = (-state 0 + Z * state 1) / (2 * Z) ∧
      basis.equivFun state 1 = (state 0 + Z * state 1) / (2 * Z) := by
  dsimp only
  rw [acousticEigenbasis_coordinates]
  have h := ConservationLaws.acousticWaveStrengthsFormula
    density soundSpeed (state 0) (state 1) himpedance
  rw [h]
  exact ⟨rfl, rfl⟩

/-- The basis coordinates are scaled versions of the two physical
pressure--velocity characteristic combinations. -/
theorem acousticEigenbasis_characteristicForms
    (density soundSpeed : ℝ)
    (himpedance : 0 < acousticImpedance density soundSpeed)
    (state : Fin 2 → ℝ) :
    let basis := acousticEigenbasis density soundSpeed
      (ne_of_gt himpedance)
    let Z := acousticImpedance density soundSpeed
    basis.equivFun state 0 =
        -acousticLeftCharacteristic Z state / (2 * Z) ∧
      basis.equivFun state 1 =
        acousticRightCharacteristic Z state / (2 * Z) := by
  obtain ⟨hleft, hright⟩ :=
    acousticEigenbasis_characteristics density soundSpeed
      himpedance state
  dsimp only at hleft hright ⊢
  constructor
  · rw [hleft]
    simp [acousticLeftCharacteristic]
    ring
  · rw [hright]
    rfl

end NumStability
