/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SymmetryPowers.SymmetryPowerAdjointSpec
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetryPowerOperatorLaws

/-! # Symmetry Power Adjoint -/

set_option autoImplicit false
noncomputable section
universe u
namespace NumStability.OperatorTheory

theorem symmetryPowerAdjoint : Specifications.symmetryPowerAdjoint.{u} := by
  intro H _ _ _ k _ A
  exact ⟨PiTensorProduct.exteriorTensorMap_adjoint k A,PiTensorProduct.symmetricTensorMap_adjoint k A⟩

end NumStability.OperatorTheory
