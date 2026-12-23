/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.AdditiveSpectrum
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.AdditiveEigenvaluesSpec

/-! # Additive Eigenvalues -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace NumStability.OperatorTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

theorem additiveTensorOperator_eigenvalue_eq_sum (k : ℕ) (hk : 0 < k)
    (A : H →ₗ[ℂ] H) (z : ℂ)
    (hz : Module.End.HasEigenvalue (Specifications.additiveTensorOperator k hk A) z) :
    ∃ a : Fin k → ℂ, (∀ j, Module.End.HasEigenvalue A (a j)) ∧ z = ∑ j, a j :=
  PiTensorProduct.additiveMap_eigenvalue_eq_sum hk A z hz

theorem additiveEigenvalues_literal : Specifications.additiveEigenvalues := by
  intro H _ _ _ k hk A z hz
  exact additiveTensorOperator_eigenvalue_eq_sum k hk A z hz

end NumStability.OperatorTheory
