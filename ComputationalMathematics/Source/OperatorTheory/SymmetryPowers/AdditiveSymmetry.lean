/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SymmetryPowers.AdditiveSymmetrySpec

/-! # Additive Symmetry -/

set_option autoImplicit false
namespace NumStability.OperatorTheory

theorem additiveInvariance : Specifications.additiveInvariance := by
  intro H _ _ _ k hk A
  exact ⟨PiTensorProduct.additiveMap_mem_span_normalizedAlternatingTensor A,
    PiTensorProduct.additiveMap_mem_span_normalizedSymmetricTensor A⟩

theorem additiveWedge : Specifications.additiveWedge := by
  intro H _ _ _ k hk A
  refine ⟨fun v => rfl,?_⟩
  intro α x hx hA
  exact PiTensorProduct.additiveExteriorMap_normalizedEigenvector A α x hx hA

end NumStability.OperatorTheory
