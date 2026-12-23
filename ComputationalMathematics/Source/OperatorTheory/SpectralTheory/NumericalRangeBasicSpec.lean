/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Numerical Range Basic specification -/

set_option autoImplicit false
universe u

open scoped Pointwise

namespace NumStability.OperatorTheory.Specifications

/-- Invariance of the numerical range under unitary changes of basis. -/
def numericalRangeUnitaryInvariant : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      (A U : H →ₗ[ℂ] H),
    U.comp (LinearMap.adjoint U) = LinearMap.id →
    (LinearMap.adjoint U).comp U = LinearMap.id →
      {z : ℂ | ∃ x : H, ‖x‖ = 1 ∧ z = inner ℂ x ((U.comp (A.comp (LinearMap.adjoint U))) x)} =
        {z : ℂ | ∃ x : H, ‖x‖ = 1 ∧ z = inner ℂ x (A x)}

/-- Effect of scaling and a scalar shift on the numerical range. -/
def numericalRangeAffine : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      (A : H →ₗ[ℂ] H) (a b : ℂ),
    {z : ℂ | ∃ x : H, ‖x‖ = 1 ∧ z = inner ℂ x ((a • A + b • (LinearMap.id : H →ₗ[ℂ] H)) x)} =
      a • {z : ℂ | ∃ x : H, ‖x‖ = 1 ∧ z = inner ℂ x (A x)} +
        b • {z : ℂ | ∃ x : H, ‖x‖ = 1 ∧ z = inner ℂ x ((LinearMap.id : H →ₗ[ℂ] H) x)}

/-- Inclusion of each eigenvalue in the numerical range. -/
def eigenvalueMemNumericalRange : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      (A : H →ₗ[ℂ] H) (lam : ℂ),
    (∃ v : H, v ≠ 0 ∧ A v = lam • v) →
      lam ∈ {z : ℂ | ∃ x : H, ‖x‖ = 1 ∧ z = inner ℂ x (A x)}

/-- Closedness of the numerical range in finite dimension. -/
def numericalRangeClosed : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      (A : H →ₗ[ℂ] H),
    IsClosed {z : ℂ | ∃ x : H, ‖x‖ = 1 ∧ z = inner ℂ x (A x)}

end NumStability.OperatorTheory.Specifications
