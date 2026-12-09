/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Source.ConservationLaws.RiemannProblems.RiemannWaveJump
import ComputationalMathematics.Source.ConservationLaws.WavePropagation.WaveSuperposition
import ComputationalMathematics.Source.ConservationLaws.WavePropagation.LeftEigenvectors

/-!
# Strengths and wave vectors of the linear Riemann problem

The strengths
are the inverse-eigenvector coordinates of the state jump; each wave vector
is the corresponding strength times its right eigenvector.
-/

namespace NumStability

/--  and its following component identities: the strengths
solve `R α = qᵣ - qₗ`, are obtained by `R⁻¹`, and are the left-eigenvector
actions and right-minus-left characteristic coordinates of the jump. -/
theorem waveStrength_fromJump
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (left right : Fin m → ℝ) :
    let R := (Pi.basisFun ℝ (Fin m)).toMatrix eigenbasis
    let alpha := characteristicCoordinatesCharacteristicVariables eigenbasis (right - left)
    R.mulVec alpha = right - left ∧
      alpha = (R⁻¹).mulVec (right - left) ∧
      ∀ p, alpha p =
        (leftEigenvector eigenbasis p) ⬝ᵥ (right - left) ∧
        alpha p = waveStrength eigenbasis left right p := by
  dsimp only
  refine ⟨reconstructState eigenbasis (right - left), rfl, ?_⟩
  intro p
  constructor
  · exact characteristicVariable_leftEigenvector eigenbasis
      (fun _ _ => right - left) p 0 0
  · simp only [waveStrength, characteristicCoordinatesCharacteristicVariables,
      Matrix.mulVec_sub, Pi.sub_apply]

/-- the pth wave vector `Wᵖ = αᵖ rᵖ`. -/
noncomputable def riemannWave
    {m : ℕ} (eigenbasis : Module.Basis (Fin m) ℝ (Fin m → ℝ))
    (left right : Fin m → ℝ) (p : Fin m) : Fin m → ℝ :=
  waveStrength eigenbasis left right p • eigenbasis p


end NumStability
