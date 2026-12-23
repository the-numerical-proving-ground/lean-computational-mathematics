/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-! # Tensor Identity specification -/

namespace NumStability.OperatorTheory.Specifications

/-- Tensor product of identity maps acts as the identity. -/
def tensorIdentity : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H],
    TensorProduct.map (LinearMap.id : H →ₗ[ℂ] H) (LinearMap.id : H →ₗ[ℂ] H) =
      (LinearMap.id : TensorProduct ℂ H H →ₗ[ℂ] TensorProduct ℂ H H)

end NumStability.OperatorTheory.Specifications
