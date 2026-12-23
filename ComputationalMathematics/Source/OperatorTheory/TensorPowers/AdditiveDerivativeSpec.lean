/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.AdditiveOperatorSpec
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProductCore
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Additive Derivative specification -/

set_option autoImplicit false
noncomputable section
universe u
namespace NumStability.OperatorTheory.Specifications

set_option backward.isDefEq.respectTransparency false in

/-- Derivative of the tensor power action at the identity in a specified operator direction. -/
def additiveDerivative : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (hk : 0 < k) (A : H →ₗ[ℂ] H),
    letI := PiTensorProduct.productNormedAddCommGroup (M := fun _ : Fin k => H)
    letI := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : Fin k => H)
    letI := PiTensorProduct.productInnerProductSpace (M := fun _ : Fin k => H)
    letI := PiTensorProduct.productNormedSpace (M := fun _ : Fin k => H)
    letI := NumStability.FiniteCoreOperators.tensorFiniteDimensional (H := H) (ι := Fin k)
    HasDerivAt (fun t : ℂ =>
      (PiTensorProduct.map (fun _ : Fin k => (LinearMap.id : H →ₗ[ℂ] H) + t • A)).toContinuousLinearMap)
      (additiveTensorOperator k hk A).toContinuousLinearMap 0

end NumStability.OperatorTheory.Specifications
