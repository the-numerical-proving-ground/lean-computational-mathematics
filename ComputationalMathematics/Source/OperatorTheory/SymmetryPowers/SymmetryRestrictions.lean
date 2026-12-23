/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SymmetryPowers.SymmetryRestrictionsSpec

/-! # Symmetry Restrictions -/

set_option autoImplicit false
namespace NumStability.OperatorTheory

theorem exteriorOperatorDefinition : Specifications.exteriorOperatorDefinition := by
  intro H _ _ _ k _ A
  refine ⟨?_, ?_, PiTensorProduct.exteriorTensorMap_subtype A,
    PiTensorProduct.exteriorTensorMap_vector A, PiTensorProduct.exteriorTensorMap_existsUnique A⟩
  · intro x
    exact ⟨Submodule.subset_span (Set.mem_range_self _),
      PiTensorProduct.map_normalizedAlternatingTensor A x⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact PiTensorProduct.map_mem_span_normalizedAlternatingTensor A v hv

theorem symmetricOperatorDefinition : Specifications.symmetricOperatorDefinition := by
  intro H _ _ _ k _ A
  refine ⟨?_, ?_, PiTensorProduct.symmetricTensorMap_subtype A,
    PiTensorProduct.symmetricTensorMap_vector A, PiTensorProduct.symmetricTensorMap_existsUnique A⟩
  · intro x
    exact ⟨Submodule.subset_span (Set.mem_range_self _),
      PiTensorProduct.map_normalizedSymmetricTensor A x⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact PiTensorProduct.map_mem_span_normalizedSymmetricTensor A v hv

end NumStability.OperatorTheory
