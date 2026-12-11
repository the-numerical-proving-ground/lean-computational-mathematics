import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelProbability

/-!
# Translated Haar kernels in the actual polynomial images

For every actual SO matrix C, the function A ↦ h(C A⁻¹) has a genuine smooth
representative of polynomial degree at most one, by the actual transpose-inverse
and trace identities. Its mth power and its actual Haar normalization lie in
the original degree-m polynomial image. Pointwise evaluation agrees with the
actual normalized kernel for every natural dimension and exponent. This is a
range lemma; no integral, convolution or approximation result is asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialTranslatedKernel
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalPolynomialFunctions
  OrthogonalPolynomialGamma OrthogonalPolynomialKernelGeometry OrthogonalPolynomialKernelFunctions
  OrthogonalPolynomialKernelProbability
/-- Real square matrices with the Frobenius norm form a normed ring. -/
local instance matrixNormedRing (n : ℕ) : NormedRing (Mat n) := Matrix.frobeniusNormedRing
/-- Real square matrices with the Frobenius norm form a normed real algebra. -/
local instance matrixNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Mat n) := Matrix.frobeniusNormedAlgebra
/-- The charted-space structure on the special orthogonal group, modelled on skew-symmetric
matrices. -/
local instance specialCharts (n : ℕ) : ChartedSpace (Skew n) (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.chosenChartedSpace n
local instance specialSmooth (n : ℕ) : IsManifold (𝓘(ℝ, Skew n)) ∞ (SpecialOrthogonal n) :=
  SpecialOrthogonalSmoothAtlas.isManifold n

/-- The polynomial function `A ↦ 1 - (2n - 2 ∑ᵢⱼ Cᵢⱼ Aᵢⱼ) / (8(n + 1))` on the special orthogonal
group, that is, `1 - ‖C - A‖² / (8(n + 1))` in the Frobenius norm. -/
def translatedSeed (n : ℕ) (C : SpecialOrthogonal n) : SmoothFunctions n :=
  1 - (1 / (8 * ((n : ℝ) + 1))) •
    (algebraMap ℝ (SmoothFunctions n) (2 * (n : ℝ)) -
      (2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, (C.val i j) • coordinate (i,j))

theorem translatedSeed_apply {n : ℕ} (C A : SpecialOrthogonal n) :
    translatedSeed n C A = kernelSeed (C * A⁻¹) := by
  have hsum : (∑ i : Fin n, ∑ j : Fin n, (C.val i j) • coordinate (i,j) : SmoothFunctions n) A =
      ∑ i : Fin n, ∑ j : Fin n, C.val i j * A.val i j := by
    change (ContMDiffMap.evalRingHom A) (∑ i : Fin n, ∑ j : Fin n,
      (C.val i j) • coordinate (i,j)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rfl
  change 1 - (1 / (8 * ((n : ℝ) + 1))) *
    (2 * (n : ℝ) - 2 * ((∑ i : Fin n, ∑ j : Fin n, (C.val i j) • coordinate (i,j) : SmoothFunctions n) A)) = _
  rw [hsum, kernelSeed, distanceEnergy_eq_trace]
  change 1 - (1 / (8 * ((n : ℝ) + 1))) *
    (2 * (n : ℝ) - 2 * (∑ i : Fin n, ∑ j : Fin n, C.val i j * A.val i j)) =
    1 - (2 * (n : ℝ) - 2 * Matrix.trace (C.val * A.val.transpose)) / (8 * ((n : ℝ) + 1))
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  ring

theorem translatedSeed_mem_polynomialSpace (n : ℕ) (C : SpecialOrthogonal n) :
    translatedSeed n C ∈ polynomialSpace n 1 := by
  unfold translatedSeed
  apply (polynomialSpace n 1).sub_mem (polynomialSpace_contains_one n 1)
  apply (polynomialSpace n 1).smul_mem
  apply (polynomialSpace n 1).sub_mem (polynomialSpace_contains_constants n 1 _)
  apply (polynomialSpace n 1).smul_mem
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.sum_mem
  intro j hj
  exact (polynomialSpace n 1).smul_mem (C.val i j) (coordinate_mem_polynomialSpace_one n (i,j))

theorem translatedSeed_pow_mem_polynomialSpace (n m : ℕ) (C : SpecialOrthogonal n) :
    translatedSeed n C ^ m ∈ polynomialSpace n m := by
  induction m with
  | zero => simpa using polynomialSpace_contains_one n 0
  | succ m ih =>
      simpa only [pow_succ] using polynomialSpace_mul_mem
        (translatedSeed n C ^ m) (translatedSeed n C) ih (translatedSeed_mem_polynomialSpace n C)

/-- The `m`-th power of `translatedSeed n C`, divided by the normalizing constant
`normalizingConstant n m`. -/
def translatedNormalizedKernel (n m : ℕ) (C : SpecialOrthogonal n) : SmoothFunctions n :=
  (normalizingConstant n m)⁻¹ • translatedSeed n C ^ m

theorem translatedNormalizedKernel_apply {n : ℕ} (m : ℕ) (C A : SpecialOrthogonal n) :
    translatedNormalizedKernel n m C A = normalizedSeed n m (C * A⁻¹) := by
  change (normalizingConstant n m)⁻¹ * (translatedSeed n C ^ m) A =
    (normalizingConstant n m)⁻¹ * (smoothSeed n ^ m) (C * A⁻¹)
  rw [smoothSeed_pow_apply]
  simp only [ContMDiffMap.coe_pow, Pi.pow_apply, translatedSeed_apply]

theorem translatedNormalizedKernel_mem_polynomialSpace (n m : ℕ) (C : SpecialOrthogonal n) :
    translatedNormalizedKernel n m C ∈ polynomialSpace n m :=
  (polynomialSpace n m).smul_mem _ (translatedSeed_pow_mem_polynomialSpace n m C)

theorem translatedNormalizedKernel_nonneg {n : ℕ} (m : ℕ) (C A : SpecialOrthogonal n) :
    0 ≤ translatedNormalizedKernel n m C A := by
  rw [translatedNormalizedKernel_apply]
  exact normalizedSeed_nonneg n m (C * A⁻¹)

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialTranslatedKernel
