/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProductCore

/-! # Tensor Power Core Adjoint specification -/

set_option autoImplicit false
noncomputable section
universe u
namespace NumStability.OperatorTheory.Specifications
open FiniteCoreOperators

/-- Adjoint identity for tensor powers with the specified inner product core. -/
def tensorPowerCoreAdjoint : Prop :=
  ∀ (H : Type u) [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (c : InnerProductSpace.Core ℂ H) (k : ℕ), 0 < k →
    ∀ A : H →ₗ[ℂ] H,
      tensorAdjoint c (PiTensorProduct.map (fun _ : Fin k => A)) =
        PiTensorProduct.map (fun _ : Fin k => adjoint c A)
end NumStability.OperatorTheory.Specifications
