/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.PresentationMapAlgebra
import ComputationalMathematics.Source.OperatorTheory.TensorPowers.TensorQuotientInverseSpec

/-! # Tensor Quotient Inverse -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory

theorem tensorQuotientInverse : Specifications.tensorQuotientInverse.{u} := by
  intro H _ _ _ A B Ainv Binv hA hAinv hB hBinv
  dsimp only
  let L := TensorPresentation.map A B
  let K := TensorPresentation.map Ainv Binv
  have ⟨hLK, hKL⟩ := TensorPresentation.map_inverse A Ainv B Binv hA hAinv hB hBinv
  refine ⟨⟨{ val := L, inv := K, val_inv := hLK, inv_val := hKL }, rfl⟩, hLK, hKL, ?_⟩
  intro C _ hC
  exact left_inv_eq_right_inv hC hLK

end NumStability.OperatorTheory
