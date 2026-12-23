/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.NormalizedRestrictions
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Symmetry Power Eigenvectors specification -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u
namespace NumStability.OperatorTheory.Specifications

/-- Symmetric products of eigenvectors and the product of their eigenvalues. -/
def symmetricPowerEigenvector : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (_hk : 0 < k) (A : H →ₗ[ℂ] H) (α : Fin k → ℂ) (x : Fin k → H),
    (∀ i, x i ≠ 0 ∧ A (x i) = α i • x i) →
    let v := PiTensorProduct.normalizedSymmetricVector x
    v ≠ 0 ∧ PiTensorProduct.symmetricTensorMap A v = (∏ i, α i) • v

/-- Wedges of eigenvectors and the product of their eigenvalues. -/
def exteriorPowerEigenvector : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (_hk : 0 < k) (A : H →ₗ[ℂ] H) (α : Fin k → ℂ) (x : Fin k → H),
    (∀ i, x i ≠ 0 ∧ A (x i) = α i • x i) → LinearIndependent ℂ x →
    let v := PiTensorProduct.normalizedExteriorVector x
    v ≠ 0 ∧ PiTensorProduct.exteriorTensorMap A v = (∏ i, α i) • v

end NumStability.OperatorTheory.Specifications
