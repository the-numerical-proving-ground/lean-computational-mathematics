/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SymmetryPowers.SymmetryPowerSingularValuesSpec
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetryPowerSingularBases

/-! # Symmetry Power Singular Values -/

set_option autoImplicit false
namespace NumStability.OperatorTheory

set_option backward.isDefEq.respectTransparency false in

theorem exteriorPowerSingularValues : Specifications.exteriorPowerSingularValues := by
  intro H _ _ _ k _ A
  exact PiTensorProduct.exteriorTensorMap_intrinsic_singularValue_multiset k A

set_option backward.isDefEq.respectTransparency false in

theorem symmetricPowerSingularValues : Specifications.symmetricPowerSingularValues := by
  intro H _ _ _ k _ A
  exact PiTensorProduct.symmetricTensorMap_intrinsic_singularValue_multiset k A

end NumStability.OperatorTheory
