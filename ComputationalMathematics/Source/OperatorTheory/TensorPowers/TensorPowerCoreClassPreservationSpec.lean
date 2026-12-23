/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProductCore

/-! # Tensor Power Core Class Preservation specification -/

set_option autoImplicit false
noncomputable section
universe u
namespace NumStability.OperatorTheory.Specifications
open FiniteCoreOperators

/-- Operator classes preserved by the tensor power with the chosen inner product core. -/
def tensorPowerCoreClassPreservation : Prop :=
  ∀ (H : Type u) [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (c : InnerProductSpace.Core ℂ H) (k : ℕ), 0 < k →
    ∀ A : H →ₗ[ℂ] H,
      let P := PiTensorProduct.map (fun _ : Fin k => A)
      (adjoint c A = A → tensorAdjoint c P = P) ∧
      ((A.comp (adjoint c A) = LinearMap.id ∧ (adjoint c A).comp A = LinearMap.id) →
        (P.comp (tensorAdjoint c P) = LinearMap.id ∧
          (tensorAdjoint c P).comp P = LinearMap.id)) ∧
      (A.comp (adjoint c A) = (adjoint c A).comp A →
        P.comp (tensorAdjoint c P) = (tensorAdjoint c P).comp P) ∧
      (isPositive c A → tensorIsPositive c P)
end NumStability.OperatorTheory.Specifications
