/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.ComplexEigenvalues
import ComputationalMathematics.Analysis.TensorProduct.NormalizedRestrictions
import Mathlib.LinearAlgebra.Trace

/-! # Symmetry Power Trace specification -/

set_option autoImplicit false
noncomputable section
universe u
open scoped BigOperators
namespace NumStability.OperatorTheory.Specifications

/-- Trace of the exterior action expressed using elementary symmetric functions. -/
def exteriorPowerTrace : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (_hk : 0 < k) (A : H →ₗ[ℂ] H),
    LinearMap.trace ℂ
      (Submodule.span ℂ (Set.range (PiTensorProduct.normalizedAlternatingTensor (Fin k) H)))
      (PiTensorProduct.exteriorTensorMap A) =
      ∑ I : {f : Fin k → Fin (Module.finrank ℂ H) // StrictMono f},
        ∏ j, complexEigenvalues A (I.val j)

/-- Trace of the symmetric action expressed using complete homogeneous symmetric functions. -/
def symmetricPowerTrace : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (_hk : 0 < k) (A : H →ₗ[ℂ] H),
    LinearMap.trace ℂ
      (Submodule.span ℂ (Set.range (PiTensorProduct.normalizedSymmetricTensor (Fin k) H)))
      (PiTensorProduct.symmetricTensorMap A) =
      ∑ I : {f : Fin k → Fin (Module.finrank ℂ H) // Monotone f},
        ∏ j, complexEigenvalues A (I.val j)

end NumStability.OperatorTheory.Specifications
