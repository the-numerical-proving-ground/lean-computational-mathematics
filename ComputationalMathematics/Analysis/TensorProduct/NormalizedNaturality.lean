/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetricTensorSpan
import ComputationalMathematics.Analysis.InnerProductSpace.ExteriorTensorSpan

/-!
# Naturality of normalized symmetric and exterior tensors

The actual tensor map of a linear map carries normalized unsigned or signed
products to the corresponding products of the image vectors. The scalar
normalizations and all permutation terms are retained. Mapping a full product
span therefore gives precisely the span of these ambient image products,
which realizes subspace-power endpoints inside the original tensor carrier.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace PiTensorProduct
variable {ι H K : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]

/-- The actual factorwise tensor map preserves the complete normalized unsigned product. -/
theorem map_normalizedSymmetricTensor (A : H →ₗ[ℂ] K) (x : ι → H) :
    map (fun _ : ι => A) (normalizedSymmetricTensor ι H x) =
      normalizedSymmetricTensor ι K (fun i => A (x i)) := by
  rw [normalizedSymmetricTensor_apply, normalizedSymmetricTensor_apply, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  exact map_tprod _ _

/-- The actual factorwise tensor map preserves all signs and normalization in the exterior product. -/
theorem map_normalizedAlternatingTensor (A : H →ₗ[ℂ] K) (x : ι → H) :
    map (fun _ : ι => A) (normalizedAlternatingTensor ι H x) =
      normalizedAlternatingTensor ι K (fun i => A (x i)) := by
  rw [normalizedAlternatingTensor_apply, normalizedAlternatingTensor_apply, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [map_smul, map_tprod]

/-- The genuine image of the full symmetric span is its full ambient image-vector span. -/
theorem map_span_normalizedSymmetricTensor (A : H →ₗ[ℂ] K) :
    (Submodule.span ℂ (Set.range (normalizedSymmetricTensor ι H))).map (map (fun _ : ι => A)) =
      Submodule.span ℂ (Set.range (fun x : ι → H => normalizedSymmetricTensor ι K (fun i => A (x i)))) := by
  rw [Submodule.map_span, ← Set.range_comp]
  congr 1
  congr 1
  funext x
  exact map_normalizedSymmetricTensor A x

/-- The genuine image of the full exterior span is its full ambient image-vector span. -/
theorem map_span_normalizedAlternatingTensor (A : H →ₗ[ℂ] K) :
    (Submodule.span ℂ (Set.range (normalizedAlternatingTensor ι H))).map (map (fun _ : ι => A)) =
      Submodule.span ℂ (Set.range (fun x : ι → H => normalizedAlternatingTensor ι K (fun i => A (x i)))) := by
  rw [Submodule.map_span, ← Set.range_comp]
  congr 1
  congr 1
  funext x
  exact map_normalizedAlternatingTensor A x
end PiTensorProduct
