import ComputationalMathematics.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelMass
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Uniform approximation by the actual normalized polynomial kernels

The operator is the C(SO)-valued Bochner integral of normalizedSeed times left
translation. Compact-open continuity makes translations continuous in the
original sup norm. Normalized Haar mass one and the outside-mass limit give
uniform convergence of the literal left-convolution integral.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology ContDiff Manifold
namespace NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelConvolution
open OrthogonalLinearization OrthogonalFixedSkew Frobenius OrthogonalPolynomialFunctions
  OrthogonalPolynomialKernelProbability OrthogonalPolynomialKernelMass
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
/-- The Borel σ-algebra of the Frobenius topology on the special orthogonal group. -/
local instance (n : ℕ) : MeasurableSpace (SpecialOrthogonal n) := frobeniusBorel n
local instance (n : ℕ) : BorelSpace (SpecialOrthogonal n) := ⟨frobeniusBorel_eq n⟩
local instance haarProbability (n : ℕ) : IsProbabilityMeasure (probabilityHaar n) :=
  probabilityHaar_isProbability n

@[nolint unusedArguments]
private theorem compact_integrable {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : SpecialOrthogonal n → F} (hg : Continuous g) :
    Integrable g (probabilityHaar n) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

/-- Actual multiplication and original compact SO topology define left translation. -/
def leftTranslate {n : ℕ} (f : C(SpecialOrthogonal n, ℝ)) (B : SpecialOrthogonal n) :
    C(SpecialOrthogonal n, ℝ) :=
  ⟨fun A => f (B * A), f.continuous.comp (continuous_const.mul continuous_id)⟩

theorem leftTranslate_continuous {n : ℕ} (f : C(SpecialOrthogonal n, ℝ)) :
    Continuous (leftTranslate f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : SpecialOrthogonal n × SpecialOrthogonal n => f (p.1 * p.2))
  exact f.continuous.comp (continuous_fst.mul continuous_snd)

theorem leftTranslate_one {n : ℕ} (f : C(SpecialOrthogonal n, ℝ)) : leftTranslate f 1 = f := by
  ext A
  exact congrArg f (one_mul A)

theorem norm_leftTranslate_le {n : ℕ} (f : C(SpecialOrthogonal n, ℝ)) (B : SpecialOrthogonal n) :
    ‖leftTranslate f B‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
  intro A
  exact f.norm_coe_le_norm (B * A)

theorem norm_leftTranslate_sub_le {n : ℕ} (f : C(SpecialOrthogonal n, ℝ)) (B : SpecialOrthogonal n) :
    ‖leftTranslate f B - f‖ ≤ 2 * ‖f‖ := by
  calc
    _ ≤ ‖leftTranslate f B‖ + ‖f‖ := norm_sub_le _ _
    _ ≤ ‖f‖ + ‖f‖ := add_le_add (norm_leftTranslate_le f B) le_rfl
    _ = 2 * ‖f‖ := by ring

theorem weightedTranslate_integrable (n m : ℕ) (f : C(SpecialOrthogonal n, ℝ)) :
    Integrable (fun B => normalizedSeed n m B • leftTranslate f B) (probabilityHaar n) :=
  compact_integrable ((normalizedSeed n m).contMDiff.continuous.smul (leftTranslate_continuous f))

/-- The actual convolution is a C(SO)-valued integral, not a supplied smoothing profile. -/
def leftConvolution (n m : ℕ) (f : C(SpecialOrthogonal n, ℝ)) : C(SpecialOrthogonal n, ℝ) :=
  ∫ B, normalizedSeed n m B • leftTranslate f B ∂probabilityHaar n

theorem leftConvolution_apply (n m : ℕ) (f : C(SpecialOrthogonal n, ℝ)) (A : SpecialOrthogonal n) :
    leftConvolution n m f A = ∫ B, normalizedSeed n m B * f (B * A) ∂probabilityHaar n :=
  ContinuousMap.integral_apply (weightedTranslate_integrable n m f) A

theorem leftConvolution_sub_eq_integral (n m : ℕ) (f : C(SpecialOrthogonal n, ℝ)) :
    leftConvolution n m f - f =
      ∫ B, normalizedSeed n m B • (leftTranslate f B - f) ∂probabilityHaar n := by
  have hc : Integrable (fun B : SpecialOrthogonal n => normalizedSeed n m B • f)
      (probabilityHaar n) :=
    compact_integrable ((normalizedSeed n m).contMDiff.continuous.smul continuous_const)
  calc
    _ = (∫ B, normalizedSeed n m B • leftTranslate f B ∂probabilityHaar n) -
        (∫ B : SpecialOrthogonal n, normalizedSeed n m B • f ∂probabilityHaar n) := by
      change leftConvolution n m f - f = leftConvolution n m f - _
      rw [integral_smul_const, integral_normalizedSeed, one_smul]
    _ = ∫ B, normalizedSeed n m B • leftTranslate f B - normalizedSeed n m B • f
        ∂probabilityHaar n := (integral_sub (weightedTranslate_integrable n m f) hc).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun B => (smul_sub (normalizedSeed n m B) (leftTranslate f B) f).symm

/-- Actual near-identity continuity and actual outside mass give a uniform error bound. -/
theorem norm_leftConvolution_sub_le (n m : ℕ) (f : C(SpecialOrthogonal n, ℝ))
    {U : Set (SpecialOrthogonal n)} (hU : IsOpen U) {δ : ℝ} (hδ : 0 ≤ δ)
    (hnear : ∀ B ∈ U, ‖leftTranslate f B - f‖ ≤ δ) :
    ‖leftConvolution n m f - f‖ ≤ δ + 2 * ‖f‖ *
      (∫ B in Uᶜ, normalizedSeed n m B ∂probabilityHaar n) := by
  let g := fun B : SpecialOrthogonal n => normalizedSeed n m B • (leftTranslate f B - f)
  have hg : Integrable g (probabilityHaar n) :=
    compact_integrable ((normalizedSeed n m).contMDiff.continuous.smul
      ((leftTranslate_continuous f).sub continuous_const))
  have hk : Integrable (fun B => normalizedSeed n m B) (probabilityHaar n) :=
    compact_integrable (normalizedSeed n m).contMDiff.continuous
  have hpoint (B : SpecialOrthogonal n) : ‖g B‖ = normalizedSeed n m B * ‖leftTranslate f B - f‖ := by
    change ‖normalizedSeed n m B • (leftTranslate f B - f)‖ =
      normalizedSeed n m B * ‖leftTranslate f B - f‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (normalizedSeed_nonneg n m B)]
  have hmass : (∫ B in U, normalizedSeed n m B ∂probabilityHaar n) ≤ 1 := by
    simpa only [integral_normalizedSeed] using
      (setIntegral_le_integral (s := U) hk (ae_of_all _ fun B => normalizedSeed_nonneg n m B))
  have hnearInt : (∫ B in U, ‖g B‖ ∂probabilityHaar n) ≤ δ := by
    calc
      _ ≤ ∫ B in U, normalizedSeed n m B * δ ∂probabilityHaar n := by
        apply setIntegral_mono_on hg.norm.integrableOn (hk.mul_const δ).integrableOn hU.measurableSet
        intro B hB
        rw [hpoint]
        exact mul_le_mul_of_nonneg_left (hnear B hB) (normalizedSeed_nonneg n m B)
      _ = (∫ B in U, normalizedSeed n m B ∂probabilityHaar n) * δ := integral_mul_const _ _
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hmass hδ
      _ = δ := one_mul _
  have hfarInt : (∫ B in Uᶜ, ‖g B‖ ∂probabilityHaar n) ≤
      2 * ‖f‖ * (∫ B in Uᶜ, normalizedSeed n m B ∂probabilityHaar n) := by
    calc
      _ ≤ ∫ B in Uᶜ, normalizedSeed n m B * (2 * ‖f‖) ∂probabilityHaar n := by
        apply setIntegral_mono_on hg.norm.integrableOn (hk.mul_const _).integrableOn hU.measurableSet.compl
        intro B hB
        rw [hpoint]
        exact mul_le_mul_of_nonneg_left (norm_leftTranslate_sub_le f B) (normalizedSeed_nonneg n m B)
      _ = _ := by rw [integral_mul_const, mul_comm]
  rw [leftConvolution_sub_eq_integral]
  calc
    _ ≤ ∫ B, ‖g B‖ ∂probabilityHaar n := norm_integral_le_integral_norm g
    _ = (∫ B in U, ‖g B‖ ∂probabilityHaar n) +
        (∫ B in Uᶜ, ‖g B‖ ∂probabilityHaar n) := (integral_add_compl hU.measurableSet hg.norm).symm
    _ ≤ _ := add_le_add hnearInt hfarInt

/-- The actual normalized polynomial convolution converges in the original sup norm. -/
theorem leftConvolution_tendsto (n : ℕ) (f : C(SpecialOrthogonal n, ℝ)) :
    Tendsto (fun m : ℕ => leftConvolution n m f) atTop (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let U := {B : SpecialOrthogonal n | ‖leftTranslate f B - f‖ < ε/2}
  have hδ : 0 < ε/2 := half_pos hε
  have hU : IsOpen U := isOpen_lt ((leftTranslate_continuous f).sub continuous_const).norm continuous_const
  have h1 : (1 : SpecialOrthogonal n) ∈ U := by
    change ‖leftTranslate f 1 - f‖ < ε/2
    rw [leftTranslate_one, sub_self, norm_zero]
    exact hδ
  have ht : Tendsto (fun m : ℕ => 2 * ‖f‖ *
      (∫ B in Uᶜ, normalizedSeed n m B ∂probabilityHaar n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (normalizedOutside_tendsto_zero hU h1).const_mul (2 * ‖f‖)
  filter_upwards [ht.eventually (Iio_mem_nhds hδ)] with m hm
  rw [dist_eq_norm]
  have hb := norm_leftConvolution_sub_le n m f hU hδ.le (fun B hB => le_of_lt hB)
  linarith

/-- Uniform convergence of the left-convolution integral. -/
theorem leftConvolution_tendstoUniformly (n : ℕ) (f : C(SpecialOrthogonal n, ℝ)) :
    TendstoUniformly (fun m A => ∫ B, normalizedSeed n m B * f (B * A) ∂probabilityHaar n)
      f atTop := by
  have h := ContinuousMap.tendsto_iff_tendstoUniformly.mp (leftConvolution_tendsto n f)
  simpa only [leftConvolution_apply] using h

end NumStability.HDP.Geometry.SpecialOrthogonal.OrthogonalPolynomialKernelConvolution
