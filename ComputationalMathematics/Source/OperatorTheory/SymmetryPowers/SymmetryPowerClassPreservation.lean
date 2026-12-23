/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SymmetryPowers.SymmetryPowerClassPreservationSpec
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetryPowerClassPreservation

/-! # Symmetry Power Class Preservation -/

set_option autoImplicit false
noncomputable section
universe u
namespace NumStability.OperatorTheory

theorem symmetryPowerClassPreservation : Specifications.symmetryPowerClassPreservation.{u} := by
  intro H _ _ _ k _ A
  exact ⟨PiTensorProduct.exteriorTensorMap_classes k A,PiTensorProduct.symmetricTensorMap_classes k A⟩

end NumStability.OperatorTheory
