/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Bilinear coefficients in two orthonormal bases

A bilinear functional on two inner-product spaces with fixed finite orthonormal
bases has a unique scalar coefficient array. Each basis is independently
supplied, and the index types may differ. The coefficients multiply outside the
two inner-product coordinates. Empty bases are included; no positive-dimension
or nontriviality assumption is required.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace NumStability

/-- Two independently fixed finite orthonormal bases give one unique coefficient
array for a bilinear functional, with equality on every pair of vectors. -/
theorem existsUnique_bilinear_orthonormal_coefficients
    {𝕜 H K ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    (e : OrthonormalBasis ι 𝕜 H) (f : OrthonormalBasis κ 𝕜 K)
    (B : H →ₗ[𝕜] K →ₗ[𝕜] 𝕜) :
    ∃! a : ι → κ → 𝕜, ∀ u v,
      B u v = ∑ i, ∑ j, a i j * (inner 𝕜 (e i) u * inner 𝕜 (f j) v) := by
  classical
  refine ⟨fun i j => B (e i) (f j), ?_, ?_⟩
  · intro u v
    calc
      B u v = B (∑ i, inner 𝕜 (e i) u • e i)
          (∑ j, inner 𝕜 (f j) v • f j) := by rw [e.sum_repr', f.sum_repr']
      _ = ∑ i, ∑ j, B (e i) (f j) * (inner 𝕜 (e i) u * inner 𝕜 (f j) v) := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  · intro a ha
    funext i j
    simpa [OrthonormalBasis.inner_eq_ite] using (ha (e i) (f j)).symm

end NumStability
