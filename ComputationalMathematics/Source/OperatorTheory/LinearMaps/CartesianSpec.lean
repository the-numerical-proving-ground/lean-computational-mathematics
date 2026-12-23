/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Cartesian specification -/

set_option autoImplicit false

universe u

namespace NumStability.OperatorTheory.Specifications

/-- Unique decomposition into real and imaginary self-adjoint parts. -/
def cartesianDecomposition : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A : H →ₗ[ℂ] H),
    let R : H →ₗ[ℂ] H := (2 : ℂ)⁻¹ • (A + LinearMap.adjoint A)
    let J : H →ₗ[ℂ] H := (2 * Complex.I)⁻¹ • (A - LinearMap.adjoint A)
    A = R + Complex.I • J ∧ LinearMap.adjoint R = R ∧ LinearMap.adjoint J = J

end NumStability.OperatorTheory.Specifications
