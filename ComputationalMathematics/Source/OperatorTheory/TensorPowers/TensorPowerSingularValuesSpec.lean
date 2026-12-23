/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.CoreOperatorEquations
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Tensor Power Singular Values specification -/

set_option autoImplicit false
noncomputable section
universe u
open scoped BigOperators
namespace NumStability.OperatorTheory.Specifications
open FiniteCoreOperators

/-- Membership of a product of singular values in the spectrum of the tensor absolute value. -/
def tensorPowerSingularValueMembership : Prop :=
  ∀ (H : Type u) [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (c : InnerProductSpace.Core ℂ H) (k : ℕ), 0 < k →
    ∀ (A : H →ₗ[ℂ] H) (σ : Fin k → ℝ),
      (∀ i, Module.End.HasEigenvalue (absoluteValue c A) (σ i : ℂ)) →
      Module.End.HasEigenvalue
        (tensorAbsoluteValue c (PiTensorProduct.map (fun _ : Fin k => A)))
        ((∏ i, σ i : ℝ) : ℂ)
end NumStability.OperatorTheory.Specifications
