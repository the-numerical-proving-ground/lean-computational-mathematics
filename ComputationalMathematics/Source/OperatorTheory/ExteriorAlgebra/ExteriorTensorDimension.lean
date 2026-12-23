/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.ExteriorAlgebra.ExteriorTensorDimensionSpec
import ComputationalMathematics.Analysis.InnerProductSpace.ExteriorTensorBasis

/-! # Exterior Tensor Dimension -/

set_option autoImplicit false
noncomputable section
universe u
namespace NumStability.OperatorTheory

set_option backward.isDefEq.respectTransparency false in

theorem exteriorTensorDimension : Specifications.exteriorTensorDimension.{u} := by
  intro H _ _ _ k _hk
  unfold Specifications.exteriorTensorDimensionAt
  intro n S
  let := PiTensorProduct.productNormedAddCommGroup (M := fun _ : Fin k => H)
  let := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : Fin k => H)
  let := PiTensorProduct.productInnerProductSpace (M := fun _ : Fin k => H)
  let := PiTensorProduct.productNormedSpace (M := fun _ : Fin k => H)
  let b := stdOrthonormalBasis ℂ H
  have hd : Module.finrank ℂ S = n.choose k := by
    simpa only [S, n, Fintype.card_fin] using
      PiTensorProduct.finrank_span_normalizedAlternatingTensor b k
  refine ⟨?_, hd, ?_, ?_⟩
  · simpa only [S, n, Fintype.card_fin] using
      (Module.finrank_eq_card_basis (PiTensorProduct.exteriorTensorOrthonormalBasis b k).toBasis).symm
  · intro hk
    rw [hd, hk, Nat.choose_self]
  · intro hk
    exact PiTensorProduct.span_normalizedAlternatingTensor_eq_bot_of_card_lt b k
      (by simpa only [Fintype.card_fin] using hk)

end NumStability.OperatorTheory
