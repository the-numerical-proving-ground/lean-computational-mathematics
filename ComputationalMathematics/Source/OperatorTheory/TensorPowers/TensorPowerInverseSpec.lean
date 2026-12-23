/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-! # Tensor Power Inverse specification -/

universe u

namespace NumStability.OperatorTheory.Specifications

/-- Action induced by the inverse operator on the entire tensor power. -/
def tensorPowerInverse : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (k : ℕ), 0 < k →
    ∀ (A : H →ₗ[ℂ] H),
      (Function.Bijective
          (PiTensorProduct.map (fun _ : Fin k => A) :
            PiTensorProduct ℂ (fun _ : Fin k => H) →ₗ[ℂ]
              PiTensorProduct ℂ (fun _ : Fin k => H)) ↔
        Function.Bijective A) ∧
      (∀ (e : H ≃ₗ[ℂ] H), e.toLinearMap = A →
        (PiTensorProduct.congr (fun _ : Fin k => e)).symm.toLinearMap =
          PiTensorProduct.map (fun _ : Fin k => e.symm.toLinearMap))

end NumStability.OperatorTheory.Specifications
