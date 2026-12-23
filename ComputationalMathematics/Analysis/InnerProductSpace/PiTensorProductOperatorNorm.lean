/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.CoreOperatorNorm
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProductOperators
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProductNormFormula

/-!
# Operator norms of positive-degree Hilbert tensor powers

Reconstructing the ordinary product Hilbert space allows the product norm
identity to apply to any finite family, and in particular to a repeated map.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace NumStability
namespace FiniteCoreOperators
variable {H : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]

set_option backward.isDefEq.respectTransparency false in
/-- The exact norm for a finite family on a common space with a specified inner product. -/
theorem tensorOpNorm_map_eq_prod {ι : Type*} [Fintype ι] (c : InnerProductSpace.Core ℂ H)
    (A : ι → (H →ₗ[ℂ] H)) :
    tensorOpNorm c (PiTensorProduct.map A) = ∏ i, opNorm c (A i) := by
  let := c.toNormedAddCommGroup
  let := innerProductSpace c
  let : NormedSpace ℂ H := (innerProductSpace c).toNormedSpace
  let := PiTensorProduct.productNormedAddCommGroup (M := fun _ : ι => H)
  let := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : ι => H)
  let := PiTensorProduct.productInnerProductSpace (M := fun _ : ι => H)
  let := PiTensorProduct.productNormedSpace (M := fun _ : ι => H)
  let := tensorFiniteDimensional (H := H) (ι := ι)
  dsimp only [tensorOpNorm]
  rw [tensorCore_eq_productInnerCore]
  exact PiTensorProduct.norm_map_eq_prod (M := fun _ : ι => H) A

/-- The full operator norm of a positive repeated factor is multiplicative. -/
theorem tensorOpNorm_positive_power (c : InnerProductSpace.Core ℂ H)
    (P : H →ₗ[ℂ] H) (_hP : isPositive c P) (k : ℕ) (_hk : 0 < k) :
    tensorOpNorm c (PiTensorProduct.map (fun _ : Fin k => P)) = opNorm c P ^ k := by
  simpa using tensorOpNorm_map_eq_prod c (fun _ : Fin k => P)

/-- The full induced Hilbert operator norm of every positive-degree tensor power. -/
theorem tensorOpNorm_power (c : InnerProductSpace.Core ℂ H)
    (A : H →ₗ[ℂ] H) (k : ℕ) (_hk : 0 < k) :
    tensorOpNorm c (PiTensorProduct.map (fun _ : Fin k => A)) = opNorm c A ^ k := by
  simpa using tensorOpNorm_map_eq_prod c (fun _ : Fin k => A)

end FiniteCoreOperators
end NumStability
