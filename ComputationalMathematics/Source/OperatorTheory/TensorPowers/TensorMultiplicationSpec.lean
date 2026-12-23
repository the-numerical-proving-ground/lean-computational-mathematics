/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-! # Tensor Multiplication specification -/

namespace NumStability.OperatorTheory.Specifications

/-- Compatibility of the action on two factors with composition. -/
def tensorMultiplication : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (A B C D : H →ₗ[ℂ] H),
    (TensorProduct.map A B).comp (TensorProduct.map C D) =
      TensorProduct.map (A.comp C) (B.comp D)

end NumStability.OperatorTheory.Specifications
