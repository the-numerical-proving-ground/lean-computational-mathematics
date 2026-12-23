/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SpectralTheory.NumericalRadiusSpec
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Spectral Numerical Radius specification -/

set_option autoImplicit false
universe u
noncomputable section

namespace NumStability.OperatorTheory

/-- Supremum of the moduli of the eigenvalues, with value zero on the zero space. -/
def eigenvalueSpectralRadius {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ[ℂ] H) : ℝ :=
  NumStability.OperatorNumericalRadius.eigenvalueRadius A

namespace Specifications

/-- Attainment of the spectral radius in positive dimension and its zero-dimensional value. -/
def spectralRadiusMaximum : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] (A : H →ₗ[ℂ] H),
    (∀ μ : ℂ, (∃ v : H, v ≠ 0 ∧ A v = μ • v) → ‖μ‖ ≤ eigenvalueSpectralRadius A) ∧
    ((∃ v : H, v ≠ 0) → ∃ μ : ℂ,
      (∃ v : H, v ≠ 0 ∧ A v = μ • v) ∧ eigenvalueSpectralRadius A = ‖μ‖) ∧
    ((∀ v : H, v = 0) → eigenvalueSpectralRadius A = 0)

end Specifications
end NumStability.OperatorTheory
