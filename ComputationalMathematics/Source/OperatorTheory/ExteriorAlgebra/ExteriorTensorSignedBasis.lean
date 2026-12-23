/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.ExteriorTensorBasis
import ComputationalMathematics.Source.OperatorTheory.ExteriorAlgebra.ExteriorTensorSignedBasisSpec

/-! # Exterior Tensor Signed Basis -/

set_option autoImplicit false

universe u

namespace NumStability.OperatorTheory

set_option backward.isDefEq.respectTransparency false in
theorem exteriorTensorSignedBasis : Specifications.exteriorTensorSignedBasis.{u} := by
  classical
  intro H _ _ _ n k hk b
  let := PiTensorProduct.productNormedAddCommGroup (M := fun _ : Fin k => H)
  let := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : Fin k => H)
  let := PiTensorProduct.productInnerProductSpace (M := fun _ : Fin k => H)
  let := PiTensorProduct.productNormedSpace (M := fun _ : Fin k => H)
  have hw : Specifications.normalizedWedge k hk (H := H) =
      PiTensorProduct.normalizedAlternatingTensor (Fin k) H := by
    funext x
    rw [PiTensorProduct.normalizedAlternatingTensor_apply, Specifications.normalizedWedge,
      Specifications.wedgeCoefficient, Fintype.card_fin]
  simp only [hw]
  have orthonormal := PiTensorProduct.orthonormal_normalizedAlternatingTensor_strictMono
    (k := k) (⇑b) b.orthonormal
  refine ⟨⟨?_, ?_⟩,
    (PiTensorProduct.span_normalizedAlternatingTensor_eq_span_strictMono_basis b.toBasis).symm⟩
  · intro i
    simpa only [PiTensorProduct.inner_eq_productInner, ite_eq_left rfl] using!
      orthonormal_iff_ite.mp orthonormal i i
  · intro i j hij
    simpa only [PiTensorProduct.inner_eq_productInner, ite_eq_right hij] using
      orthonormal_iff_ite.mp orthonormal i j

end NumStability.OperatorTheory
