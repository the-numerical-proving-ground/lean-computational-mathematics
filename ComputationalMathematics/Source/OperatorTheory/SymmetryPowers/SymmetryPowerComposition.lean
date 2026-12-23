/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SymmetryPowers.SymmetryPowerCompositionSpec
import ComputationalMathematics.Analysis.TensorProduct.NormalizedFunctoriality

/-! # Symmetry Power Composition -/

set_option autoImplicit false
noncomputable section
universe u
namespace NumStability.OperatorTheory

theorem exteriorPowerComposition : Specifications.exteriorPowerComposition.{u} := by
  intro H _ _ _ k _ A B
  exact (PiTensorProduct.exteriorTensorMap_comp A B).symm

theorem symmetricPowerComposition : Specifications.symmetricPowerComposition.{u} := by
  intro H _ _ _ k _ A B
  exact (PiTensorProduct.symmetricTensorMap_comp A B).symm

end NumStability.OperatorTheory
