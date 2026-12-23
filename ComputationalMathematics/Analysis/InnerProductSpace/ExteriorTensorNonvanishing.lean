/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.TensorGramDeterminants
import ComputationalMathematics.Analysis.InnerProductSpace.ExteriorTensorSpan
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef

/-!
# Nonvanishing of normalized exterior tensor products

The actual normalized exterior product has squared Hilbert norm equal to the Gram determinant of its factors. A linearly independent family has a positive definite Gram matrix and hence a nonzero determinant. Its normalized wedge is therefore nonzero in the original product tensor carrier, without an orthogonality or normalization assumption.
-/

set_option autoImplicit false
noncomputable section
open scoped ComplexOrder
namespace PiTensorProduct
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
private local instance : NormedAddCommGroup (PiTensorProduct ℂ (fun _ : ι => H)) := productNormedAddCommGroup
private local instance : SeminormedAddCommGroup (PiTensorProduct ℂ (fun _ : ι => H)) := productSeminormedAddCommGroup
private local instance : InnerProductSpace ℂ (PiTensorProduct ℂ (fun _ : ι => H)) := productInnerProductSpace
private local instance : NormedSpace ℂ (PiTensorProduct ℂ (fun _ : ι => H)) := productNormedSpace

set_option backward.isDefEq.respectTransparency false in
/-- A linearly independent family has a nonzero actual normalized alternating tensor. -/
theorem normalizedAlternatingTensor_ne_zero (x : ι → H) (hx : LinearIndependent ℂ x) :
    normalizedAlternatingTensor ι H x ≠ 0 := by
  have hdet : Matrix.det (Matrix.gram ℂ x) ≠ 0 :=
    ne_of_gt (Matrix.posDef_gram_of_linearIndependent hx).det_pos
  have hnorm : inner ℂ (normalizedAlternatingTensor ι H x) (normalizedAlternatingTensor ι H x) =
      Matrix.det (Matrix.gram ℂ x) :=
    inner_normalized_alternatization_tprod_eq_det x x
  intro hzero
  rw [hzero,inner_zero_left] at hnorm
  exact hdet hnorm.symm

end PiTensorProduct
