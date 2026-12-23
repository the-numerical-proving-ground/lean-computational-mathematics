/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.NormalizedRestrictions
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Symmetry Power Composition specification -/

set_option autoImplicit false
noncomputable section
universe u
namespace NumStability.OperatorTheory.Specifications

/-- Compatibility of exterior powers with composition. -/
def exteriorPowerComposition : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (_hk : 0 < k) (A B : H →ₗ[ℂ] H),
    (PiTensorProduct.exteriorTensorMap (ι := Fin k) A).comp (PiTensorProduct.exteriorTensorMap B) =
      PiTensorProduct.exteriorTensorMap (A.comp B)

/-- Compatibility of symmetric powers with composition. -/
def symmetricPowerComposition : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (_hk : 0 < k) (A B : H →ₗ[ℂ] H),
    (PiTensorProduct.symmetricTensorMap (ι := Fin k) A).comp (PiTensorProduct.symmetricTensorMap B) =
      PiTensorProduct.symmetricTensorMap (A.comp B)

end NumStability.OperatorTheory.Specifications
