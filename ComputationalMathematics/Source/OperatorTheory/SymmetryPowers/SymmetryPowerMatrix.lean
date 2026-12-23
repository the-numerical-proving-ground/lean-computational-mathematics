/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SymmetryPowers.SymmetryPowerMatrixSpec
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetryPowerMatrix

/-! # Symmetry Power Matrix -/

set_option autoImplicit false
noncomputable section
namespace NumStability.OperatorTheory

set_option backward.isDefEq.respectTransparency false in

theorem exteriorCompoundMinors : Specifications.exteriorCompoundMinors := by
  intro H _ _ _ n k hk q A I J
  exact PiTensorProduct.toMatrix_exteriorTensorMap k A q I J

theorem topExteriorDeterminant : Specifications.topExteriorDeterminant := by
  intro H _ _ _ n hn q A
  exact ⟨PiTensorProduct.finrank_top_exteriorSpan q,PiTensorProduct.exteriorTensorMap_top A q⟩

theorem symmetricPowerPermanentEntries : Specifications.symmetricPowerPermanentEntries := by
  intro H _ _ _ n k hk q A I J
  exact ⟨fun _ _ => rfl,PiTensorProduct.toMatrix_symmetricTensorMap k A q I J⟩

theorem topSymmetricPermanentEntry : Specifications.topSymmetricPermanentEntry := by
  intro H _ _ _ n hn q A
  exact PiTensorProduct.toMatrix_symmetricTensorMap_identity A q

end NumStability.OperatorTheory
