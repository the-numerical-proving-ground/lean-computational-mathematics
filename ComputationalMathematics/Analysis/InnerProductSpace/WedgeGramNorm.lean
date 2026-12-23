/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.TensorGramDeterminants
import ComputationalMathematics.Analysis.InnerProductSpace.ExteriorTensorSpan
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# The Gram determinant as the actual normalized wedge norm

The diagonal cross-Gram pairing identifies the Gram determinant with the square of the normalized alternating tensor's norm in the fixed product Hilbert structure. The equality retains its full complex value and the prescribed inverse-square-root-factorial normalization. It holds for all arbitrary factor tuples, including dependent tuples, overdimension degrees and the separately derived empty tuple.
-/

set_option autoImplicit false
noncomputable section
namespace PiTensorProduct
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] (k : ℕ)
private local instance : NormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) := productNormedAddCommGroup
private local instance : SeminormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) := productSeminormedAddCommGroup
private local instance : InnerProductSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) := productInnerProductSpace
private local instance : NormedSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) := productNormedSpace

set_option backward.isDefEq.respectTransparency false in
/-- The normalized wedge has exactly the Gram determinant as its squared Hilbert norm. -/
theorem det_gram_eq_norm_sq_normalizedAlternatingTensor (x : Fin k → H) :
    Matrix.det (Matrix.gram ℂ x) = (‖normalizedAlternatingTensor (Fin k) H x‖ ^ 2 : ℝ) := by
  calc
    _ = inner ℂ (normalizedAlternatingTensor (Fin k) H x)
        (normalizedAlternatingTensor (Fin k) H x) :=
      (inner_normalized_alternatization_tprod_eq_det x x).symm
    _ = _ := by
      simpa only [Complex.ofReal_pow] using!
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (normalizedAlternatingTensor (Fin k) H x)

end PiTensorProduct
