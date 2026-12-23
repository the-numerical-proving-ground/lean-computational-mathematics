/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorPowerSpecification

/-! # Tensor Power Dimension specification -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory.Specifications

/-- Dimension of a tensor power in terms of its degree and the dimension of the factor. -/
def tensorPowerDimension : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      (k : ℕ), 0 < k →
    let T := PiTensorProduct ℂ (fun _ : Fin k => H)
    delta% tensorPowerSpecification H k T (fun A =>
      let P : T →ₗ[ℂ] T := PiTensorProduct.map (fun _ : Fin k => A)
      delta% uniquePowerAction P (fun Q =>
        ∀ x : Fin k → H,
          Q (PiTensorProduct.tprod ℂ x) = PiTensorProduct.tprod ℂ (fun i => A (x i))))

end NumStability.OperatorTheory.Specifications
