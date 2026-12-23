/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.ExteriorAlgebra.GramWedgeNormSpec
import ComputationalMathematics.Analysis.InnerProductSpace.WedgeGramNorm

/-! # Gram Wedge Norm -/

set_option autoImplicit false
namespace NumStability.OperatorTheory

set_option backward.isDefEq.respectTransparency false in

theorem gramWedgeNormIdentity : Specifications.gramWedgeNormIdentity := by
  intro H _ _ _ k hk x
  have he : Specifications.normalizedWedge k hk x =
      PiTensorProduct.normalizedAlternatingTensor (Fin k) H x := by
    rw [PiTensorProduct.normalizedAlternatingTensor_apply]
    simp only [Specifications.normalizedWedge,Specifications.wedgeCoefficient,Fintype.card_fin]
  rw [he]
  exact PiTensorProduct.det_gram_eq_norm_sq_normalizedAlternatingTensor k x

end NumStability.OperatorTheory
