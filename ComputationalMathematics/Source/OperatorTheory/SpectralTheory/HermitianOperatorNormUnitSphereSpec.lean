/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Hermitian Operator Norm Unit Sphere specification -/

set_option autoImplicit false

universe u

namespace NumStability.OperatorTheory.Specifications

/-- Norm of a self-adjoint operator obtained from its quadratic form on unit vectors. -/
def hermitianOperatorNormUnitSphere : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] (A : H →ₗ[ℂ] H),
    A = LinearMap.adjoint A →
    (0 < Module.finrank ℂ H →
      IsLUB {r : ℝ | ∃ x : H, ‖x‖ = 1 ∧ r = ‖inner ℂ x (A x)‖}
        ‖A.toContinuousLinearMap‖) ∧
    (Module.finrank ℂ H = 0 →
      ‖A.toContinuousLinearMap‖ = 0 ∧ {x : H | ‖x‖ = 1} = ∅)

end NumStability.OperatorTheory.Specifications
