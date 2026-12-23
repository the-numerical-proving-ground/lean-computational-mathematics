/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SymmetricAlgebra.SymmetricTensorDimensionSpec
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetricTensorBasis
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetricTensorNullary

/-! # Symmetric Tensor Dimension -/

set_option autoImplicit false
noncomputable section
universe u
namespace NumStability.OperatorTheory

set_option backward.isDefEq.respectTransparency false in

theorem symmetricTensorDimensionAllArity : Specifications.symmetricTensorDimensionAllArity.{u} := by
  intro H _ _ _ k n S
  let := PiTensorProduct.productNormedAddCommGroup (M := fun _ : Fin k => H)
  let := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : Fin k => H)
  let := PiTensorProduct.productInnerProductSpace (M := fun _ : Fin k => H)
  let := PiTensorProduct.productNormedSpace (M := fun _ : Fin k => H)
  let b := stdOrthonormalBasis ℂ H
  refine ⟨?_, ?_⟩
  · simpa only [n, S, Fintype.card_fin] using
      (Module.finrank_eq_card_basis (PiTensorProduct.symmetricTensorOrthonormalBasis b k).toBasis).symm
  · simpa only [n, S, Fintype.card_fin] using
      PiTensorProduct.finrank_span_normalizedSymmetricTensor b k

end NumStability.OperatorTheory
