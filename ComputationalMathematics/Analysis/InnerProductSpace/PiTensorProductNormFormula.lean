/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProductDependentOperators
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.SingularValueNorm

/-!
# Induced operator norms of finite products of Hilbert-space operators

The operator norm of the factorwise map on the actual indexed Hilbert tensor
product equals the product of the induced factor norms. The finite family may
contain different spaces, including zero spaces or no factors at all.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open scoped Matrix.Norms.L2Operator

namespace NumStability

/-- A diagonal action in a complete orthonormal basis has the supremum norm of its coefficients. -/
theorem opNorm_eq_norm_diagonal_coefficients {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ E)
    (A : E →ₗ[ℂ] E) (μ : ι → ℂ) (hA : ∀ i, A (b i) = μ i • b i) :
    ‖A.toContinuousLinearMap‖ = ‖μ‖ := by
  have hm : LinearMap.toMatrix b.toBasis b.toBasis A = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
      b.repr_apply_apply, hA j, inner_smul_right, b.inner_eq_ite]
    by_cases h : i = j <;> simp [h]
  calc
    ‖A.toContinuousLinearMap‖ =
        ‖(Matrix.toEuclideanLin (LinearMap.toMatrix b.toBasis b.toBasis A)).toContinuousLinearMap‖ :=
      (norm_toEuclideanLin_toMatrix b b A).symm
    _ = ‖LinearMap.toMatrix b.toBasis b.toBasis A‖ := (Matrix.l2_opNorm_def _).symm
    _ = ‖μ‖ := by rw [hm, Matrix.l2_opNorm_diagonal]

end NumStability

namespace PiTensorProduct

variable {ι : Type*} [Fintype ι] {M : ι → Type*}
  [∀ i, NormedAddCommGroup (M i)] [∀ i, InnerProductSpace ℂ (M i)]
  [∀ i, FiniteDimensional ℂ (M i)]

/-- Additive group with the norm induced by the tensor product pairing. -/
local instance dependentNormNormedAddCommGroup : NormedAddCommGroup (PiTensorProduct ℂ M) := productNormedAddCommGroup
/-- Seminormed group underlying the product norm on the tensor space. -/
local instance dependentNormSeminormedAddCommGroup : SeminormedAddCommGroup (PiTensorProduct ℂ M) := productSeminormedAddCommGroup
/-- Inner product on tensors obtained by multiplying the factor inner products. -/
local instance dependentNormInnerProductSpace : InnerProductSpace ℂ (PiTensorProduct ℂ M) := productInnerProductSpace
/-- Scalar norm compatibility for the tensor product norm. -/
local instance dependentNormNormedSpace : NormedSpace ℂ (PiTensorProduct ℂ M) := productNormedSpace
local instance dependentNormFiniteDimensional : FiniteDimensional ℂ (PiTensorProduct ℂ M) := productFiniteDimensional

private theorem norm_map_of_isPositive (P : ∀ i, M i →ₗ[ℂ] M i)
    (hP : ∀ i, (P i).IsPositive) :
    ‖(map P).toContinuousLinearMap‖ = ∏ i, ‖(P i).toContinuousLinearMap‖ := by
  classical
  let n (i : ι) := Module.finrank ℂ (M i)
  let q (i : ι) := (hP i).isSymmetric.eigenvectorBasis (n := n i) rfl
  let ev (i : ι) := (hP i).isSymmetric.eigenvalues (n := n i) rfl
  have hq (i : ι) (j : Fin (n i)) : P i (q i j) = (ev i j : ℂ) • q i j :=
    (hP i).isSymmetric.apply_eigenvectorBasis rfl j
  let b := Basis.piTensorProduct (fun i => (q i).toBasis)
  have hb : Orthonormal ℂ b := by
    apply orthonormal_iff_ite.mpr
    intro p r
    simp only [b, Basis.piTensorProduct_apply, OrthonormalBasis.coe_toBasis,
      inner_tprod, OrthonormalBasis.inner_eq_ite]
    simp [Fintype.prod_ite_zero, funext_iff]
  let e := b.toOrthonormalBasis hb
  have he (p : ∀ i, Fin (n i)) : e p = tprod ℂ (fun i => q i (p i)) := by
    rw [Module.Basis.coe_toOrthonormalBasis]
    exact Basis.piTensorProduct_apply _ p
  let μ (p : ∀ i, Fin (n i)) : ℂ := ∏ i, (ev i (p i) : ℂ)
  have hdiag (p : ∀ i, Fin (n i)) : map P (e p) = μ p • e p := by
    rw [he, map_tprod]
    simp_rw [hq]
    exact (tprod ℂ).map_smul_univ _ _
  rw [NumStability.opNorm_eq_norm_diagonal_coefficients e _ μ hdiag]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (Finset.prod_nonneg (fun _ _ => norm_nonneg _))).mpr
    intro p
    rw [show μ p = ∏ i, (ev i (p i) : ℂ) from rfl, norm_prod]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    have h := (P i).toContinuousLinearMap.le_opNorm (q i (p i))
    change ‖P i (q i (p i))‖ ≤ ‖(P i).toContinuousLinearMap‖ * ‖q i (p i)‖ at h
    rw [hq, norm_smul, (q i).orthonormal.norm_eq_one, mul_one, mul_one] at h
    exact h
  · by_cases h : ∀ i, 0 < n i
    · let p (i : ι) : Fin (n i) := ⟨0, h i⟩
      have hp (i : ι) : ‖(P i).toContinuousLinearMap‖ = ‖(ev i (p i) : ℂ)‖ := by
        rw [NumStability.norm_toContinuousLinearMap_eq_first_eigenvalue (P i) (hP i) (p i) rfl,
          Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ((hP i).nonneg_eigenvalues rfl (p i))]
      simp_rw [hp]
      simpa only [μ, norm_prod] using norm_le_pi_norm μ p
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have : Subsingleton (M i) :=
        (Module.finrank_zero_iff (R := ℂ) (M := M i)).mp (Nat.eq_zero_of_le_zero hi)
      have hzero : ‖(P i).toContinuousLinearMap‖ = 0 := by
        rw [show (P i).toContinuousLinearMap = 0 from Subsingleton.elim _ _, norm_zero]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero]
      exact norm_nonneg _

/-- The induced norm of the full factorwise operator equals the product of the factor norms. -/
theorem norm_map_eq_prod (A : ∀ i, M i →ₗ[ℂ] M i) :
    ‖(map A).toContinuousLinearMap‖ = ∏ i, ‖(A i).toContinuousLinearMap‖ := by
  let G (i : ι) := (LinearMap.adjoint (A i)).comp (A i)
  have hG (i : ι) : (G i).IsPositive := LinearMap.isPositive_adjoint_comp_self (A i)
  have hGram : (LinearMap.adjoint (map A)).comp (map A) = map G := by
    rw [adjoint_map, ← map_comp]
  rw [NumStability.norm_toContinuousLinearMap_eq_sqrt_norm_adjoint_comp_self (map A),
    hGram, norm_map_of_isPositive G hG]
  calc
    Real.sqrt (∏ i, ‖(G i).toContinuousLinearMap‖) =
        Real.sqrt (∏ i, ‖(A i).toContinuousLinearMap‖ ^ 2) := by
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      let := FiniteDimensional.completeSpace ℂ (M i)
      change ‖(A i).toContinuousLinearMap.adjoint.comp (A i).toContinuousLinearMap‖ =
        ‖(A i).toContinuousLinearMap‖ ^ 2
      rw [ContinuousLinearMap.norm_adjoint_comp_self, pow_two]
    _ = ∏ i, ‖(A i).toContinuousLinearMap‖ := by
      rw [Finset.prod_pow, Real.sqrt_sq (Finset.prod_nonneg (fun _ _ => norm_nonneg _))]

end PiTensorProduct
