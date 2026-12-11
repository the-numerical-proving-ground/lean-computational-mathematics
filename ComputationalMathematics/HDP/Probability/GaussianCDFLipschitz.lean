import ComputationalMathematics.Analysis.Calculus.CumulativeIntegral
import ComputationalMathematics.Analysis.InnerProductSpace.CoordinateMaps
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Lipschitz bounds for the actual Gaussian CDF

Density differentiation gives a scalar bound of one. Applying it in each
coordinate retains constant one in every finite Euclidean dimension.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace NumStability.HDP.Probability.GaussianCDFLipschitz

/-- A nondegenerate Gaussian CDF is the cumulative integral of its actual density. -/
lemma cdf_gaussian_eq_cumulativeIntegral (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (cdf (gaussianReal m v) : ℝ → ℝ) = cumulativeIntegral (gaussianPDFReal m v) := by
  funext x
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral m hv]
  exact ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg m v))

/-- The derivative of a nondegenerate Gaussian CDF is its density. -/
lemma hasDerivAt_gaussian_cdf (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (cdf (gaussianReal m v) : ℝ → ℝ) (gaussianPDFReal m v x) x := by
  rw [cdf_gaussian_eq_cumulativeIntegral m v hv]
  apply hasDerivAt_cumulativeIntegral
  · rw [gaussianPDFReal_def]
    fun_prop
  · exact integrable_gaussianPDFReal m v

/-- The standard Gaussian density is bounded by one. -/
lemma standardGaussianPDFReal_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  have hpi : 1 ≤ Real.sqrt (2 * Real.pi) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.two_le_pi]
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
  have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  simpa only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero] using
    (mul_le_of_le_one_left (by positivity) hinv).trans hexp

/-- The actual standard Gaussian CDF is nonexpansive. -/
lemma lipschitzWith_standardGaussian_cdf : LipschitzWith 1 (cdf (gaussianReal 0 1) : ℝ → ℝ) := by
  apply lipschitzWith_of_nnNorm_deriv_le
  · intro x
    exact (hasDerivAt_gaussian_cdf 0 1 (by norm_num) x).differentiableAt
  · intro x
    rw [(hasDerivAt_gaussian_cdf 0 1 (by norm_num) x).deriv]
    change ‖gaussianPDFReal 0 1 x‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
    exact standardGaussianPDFReal_le_one x

/-- Apply the actual standard Gaussian CDF in each Euclidean coordinate. -/
def coordinateMap (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => cdf (gaussianReal 0 1) (x i))

/-- The finite-coordinate Gaussian CDF map is nonexpansive, including the empty product. -/
lemma lipschitzWith_coordinateMap (n : ℕ) :
    LipschitzWith 1 (coordinateMap n) :=
  lipschitzWith_one_euclidean_coordinates (fun _ => cdf (gaussianReal 0 1))
    (fun _ => lipschitzWith_standardGaussian_cdf)

end NumStability.HDP.Probability.GaussianCDFLipschitz
