/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SymmetryPowers.SymmetryOperatorsSpec
import ComputationalMathematics.Analysis.InnerProductSpace.TensorSymmetryOperators

/-! # Symmetry Operators -/

set_option autoImplicit false
noncomputable section
namespace NumStability.OperatorTheory

theorem symmetryOperatorsDefinition : Specifications.symmetryOperatorsDefinition := by
  intro H _ _ _ k hk x
  constructor
  · simpa only [PiTensorProduct.normalizedAlternatingTensor_apply, Fintype.card_fin,
      Specifications.normalizedWedge, Specifications.wedgeCoefficient] using
      PiTensorProduct.tensorAntisymmetrizer_tprod x
  · simpa only [PiTensorProduct.normalizedSymmetricTensor_apply, Fintype.card_fin,
      Specifications.normalizedSymmetricProduct, Specifications.wedgeCoefficient] using
      PiTensorProduct.tensorSymmetrizer_tprod x

set_option backward.isDefEq.respectTransparency false in

theorem symmetryOperatorsWellDefined : Specifications.symmetryOperatorsWellDefined := by
  intro H _ _ _ k hk
  have hA : (Specifications.normalizedWedge k hk : (Fin k → H) → _) =
      PiTensorProduct.normalizedAlternatingTensor (Fin k) H := by
    funext x
    rw [PiTensorProduct.normalizedAlternatingTensor_apply]
    simp only [Specifications.normalizedWedge, Specifications.wedgeCoefficient, Fintype.card_fin]
  have hS : (Specifications.normalizedSymmetricProduct k hk : (Fin k → H) → _) =
      PiTensorProduct.normalizedSymmetricTensor (Fin k) H := by
    funext x
    rw [PiTensorProduct.normalizedSymmetricTensor_apply]
    simp only [Specifications.normalizedSymmetricProduct, Specifications.wedgeCoefficient, Fintype.card_fin]
  dsimp only
  simp only [hA, hS, Specifications.wedgeCoefficient]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using
      (PiTensorProduct.tensorAntisymmetrizer_existsUnique (ι := Fin k) (H := H))
  · simpa only [Fintype.card_fin] using
      (PiTensorProduct.tensorSymmetrizer_existsUnique (ι := Fin k) (H := H))
  · intro t
    exact LinearMap.congr_fun PiTensorProduct.tensorAntisymmetrizer_idempotent t
  · intro t
    exact LinearMap.congr_fun PiTensorProduct.tensorSymmetrizer_idempotent t
  · exact PiTensorProduct.tensorAntisymmetrizer_isSymmetric
  · exact PiTensorProduct.tensorSymmetrizer_isSymmetric
  · exact PiTensorProduct.range_tensorAntisymmetrizer
  · exact PiTensorProduct.range_tensorSymmetrizer
  · exact PiTensorProduct.tensorAntisymmetrizer_isSymmetricProjection
  · exact PiTensorProduct.tensorSymmetrizer_isSymmetricProjection

end NumStability.OperatorTheory
