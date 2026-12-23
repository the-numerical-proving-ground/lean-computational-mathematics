/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SymmetryPowers.SymmetryPowerInverseSpec
import ComputationalMathematics.Analysis.TensorProduct.NormalizedFunctoriality

/-! # Symmetry Power Inverse -/

set_option autoImplicit false
noncomputable section
universe u
namespace NumStability.OperatorTheory

theorem symmetryPowerInverse : Specifications.symmetryPowerInverse.{u} := by
  intro H _ _ _ k _ A Ainv hAAinv hAinvA
  have hE := PiTensorProduct.exteriorTensorMap_inverse (ι := Fin k) A Ainv hAAinv hAinvA
  have hS := PiTensorProduct.symmetricTensorMap_inverse (ι := Fin k) A Ainv hAAinv hAinvA
  exact ⟨⟨hE.1,hE.2,PiTensorProduct.exteriorTensorMap_existsUnique_inverse A Ainv hAAinv hAinvA⟩,
    ⟨hS.1,hS.2,PiTensorProduct.symmetricTensorMap_existsUnique_inverse A Ainv hAAinv hAinvA⟩⟩

end NumStability.OperatorTheory
