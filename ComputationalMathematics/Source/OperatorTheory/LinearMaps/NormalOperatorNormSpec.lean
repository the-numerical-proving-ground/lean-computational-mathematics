/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Normal Operator Norm specification -/

set_option autoImplicit false

namespace NumStability.OperatorTheory.Specifications

/-- Operator norm of a normal endomorphism in terms of its eigenvalues. -/
def normalOperatorNorm.{u} : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] (A : H →ₗ[ℂ] H),
    A.comp (LinearMap.adjoint A) = (LinearMap.adjoint A).comp A →
    (0 < Module.finrank ℂ H →
      IsGreatest {r : ℝ | ∃ μ : ℂ, Module.End.HasEigenvalue A μ ∧ r = ‖μ‖}
        ‖A.toContinuousLinearMap‖) ∧
    (Module.finrank ℂ H = 0 →
      ‖A.toContinuousLinearMap‖ = 0 ∧ ∀ μ : ℂ, ¬ Module.End.HasEigenvalue A μ)

end NumStability.OperatorTheory.Specifications
