/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.Calculus.PositiveCurvature
import ComputationalMathematics.Analysis.InnerProductSpace.BilinearMatrix
import ComputationalMathematics.HDP.Metric.Hessian
import ComputationalMathematics.HDP.Vector.GaussianDensity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Integrability for potentials with positive curvature

Positive second-derivative curvature gives a Gaussian envelope for exp(-U).
Gaussian scaling and first moments give integrability of the density and its
norm-weighted version, hence a finite potential measure and integrability of
all globally Lipschitz functions. The coordinate Hessian lower-bound interface
uses actual local twice Fréchet differentiability, without a C² assumption.
Every finite dimension, including zero, is retained.
-/

noncomputable section
open scoped BigOperators NNReal ENNReal
namespace NumStability.HDP.Vector.StronglyConvexDensity

open MeasureTheory
open NumStability.BilinearMatrix

/-- Every positive Gaussian radial kernel is volume-integrable, including in dimension zero. -/
theorem integrable_radial_kernel (n : ℕ) (b : ℝ) (hb : 0 < b) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) => Real.exp (-b * ‖x‖ ^ 2)) volume := by
  have hc : 0 < Real.sqrt (2 * b) := Real.sqrt_pos.mpr (by positivity)
  have h := (NumStability.HDP.Vector.GaussianDensity.integrable_kernel n).comp_smul hc.ne'
  have heq : (fun x : EuclideanSpace ℝ (Fin n) =>
      NumStability.HDP.Vector.GaussianDensity.kernel n (Real.sqrt (2 * b) • x)) =
      (fun x => Real.exp (-b * ‖x‖ ^ 2)) := by
    funext x
    unfold NumStability.HDP.Vector.GaussianDensity.kernel
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.le, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * b)]
    congr 1
    ring
  rw [heq] at h
  exact h

/-- Positive intrinsic curvature implies integrability of the potential density. -/
theorem positive_curvature_integrable_density (n : ℕ)
    (U : EuclideanSpace ℝ (Fin n) → ℝ) (κ : ℝ) (hk : 0 < κ)
    (hU : ∀ x, DifferentiableAt ℝ U x)
    (hDU : ∀ x, DifferentiableAt ℝ (fderiv ℝ U) x)
    (hκ : ∀ x v, κ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v) :
    Integrable (fun x => Real.exp (-U x)) volume := by
  have hc : Continuous U := continuous_iff_continuousAt.mpr fun x => (hU x).continuousAt
  have hbound := (integrable_radial_kernel n (κ / 4) (by positivity)).const_mul
    (Real.exp (‖fderiv ℝ U 0‖ ^ 2 / κ - U 0))
  apply hbound.mono' (Real.continuous_exp.comp hc.neg).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    change ‖Real.exp (-U x)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact positive_curvature_gaussian_envelope U κ hk hU hDU hκ x
/-- The coordinate Hessian lower bound implies integrability of the actual density. -/
theorem integrable_density_of_hessian_lower_bound (n : ℕ)
    (U : EuclideanSpace ℝ (Fin n) → ℝ) (κ : ℝ) (hk : 0 < κ)
    (hnear : ∀ x, ∀ᶠ y in nhds x, DifferentiableAt ℝ U y)
    (hDU : ∀ x, DifferentiableAt ℝ (fderiv ℝ U) x)
    (hM : ∀ x, Matrix.PosSemidef
      (NumStability.HDP.Metric.Hessian.secondDerivativeMatrix U x
        (fun i => EuclideanSpace.single i 1) - κ • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    Integrable (fun x => Real.exp (-U x)) volume := by
  apply positive_curvature_integrable_density n U κ hk
    (fun x => (hnear x).self_of_nhds) hDU
  intro x v
  apply diagonal_bound_of_matrix_posSemidef (fderiv ℝ (fderiv ℝ U) x) κ _ v
  simpa only [coordinateMatrix, NumStability.HDP.Metric.Hessian.secondDerivativeMatrix] using! hM x

/-- The canonical unnormalized Gaussian kernel has an integrable first norm moment. -/
theorem integrable_norm_kernel (n : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      ‖x‖ * NumStability.HDP.Vector.GaussianDensity.kernel n x) volume := by
  have hi : Integrable (fun x : EuclideanSpace ℝ (Fin n) => x)
      (NumStability.standardGaussianEuclideanMeasure n) := ProbabilityTheory.IsGaussian.integrable_fun_id
  have hn := hi.norm
  rw [NumStability.HDP.Vector.GaussianDensity.euclideanGaussian_eq_withDensity] at hn
  have hw := (integrable_withDensity_iff_integrable_smul'
    (NumStability.HDP.Vector.GaussianDensity.continuous_density n).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hn
  change Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
    (ENNReal.ofReal (NumStability.HDP.Vector.GaussianDensity.density n x)).toReal * ‖x‖) volume at hw
  simp only [ENNReal.toReal_ofReal (NumStability.HDP.Vector.GaussianDensity.density_nonneg n _)] at hw
  simp only [NumStability.HDP.Vector.GaussianDensity.density] at hw
  apply (integrable_const_mul_iff
    (isUnit_iff_ne_zero.mpr (NumStability.HDP.Vector.GaussianDensity.normalizingFactor_pos n).ne')
    (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ *
      NumStability.HDP.Vector.GaussianDensity.kernel n x)).mp
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hw

/-- Every positive Gaussian radial kernel has an integrable first norm moment. -/
theorem integrable_norm_radial_kernel (n : ℕ) (b : ℝ) (hb : 0 < b) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ * Real.exp (-b * ‖x‖ ^ 2)) volume := by
  have hc : 0 < Real.sqrt (2 * b) := Real.sqrt_pos.mpr (by positivity)
  have h := (integrable_norm_kernel n).comp_smul hc.ne'
  have heq : (fun x : EuclideanSpace ℝ (Fin n) =>
      ‖Real.sqrt (2*b) • x‖ *
        NumStability.HDP.Vector.GaussianDensity.kernel n (Real.sqrt (2*b) • x)) =
      (fun x => Real.sqrt (2*b) * (‖x‖ * Real.exp (-b * ‖x‖ ^ 2))) := by
    funext x
    unfold NumStability.HDP.Vector.GaussianDensity.kernel
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.le, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2*b)]
    have hh : -(2 * b * ‖x‖ ^ 2) / 2 = -b * ‖x‖ ^ 2 := by ring
    rw [hh]
    ring
  rw [heq] at h
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne') _).mp h

/-- The potential density has an integrable first norm moment. -/
theorem positive_curvature_integrable_norm_density (n : ℕ)
    (U : EuclideanSpace ℝ (Fin n) → ℝ) (κ : ℝ) (hk : 0 < κ)
    (hU : ∀ x, DifferentiableAt ℝ U x)
    (hDU : ∀ x, DifferentiableAt ℝ (fderiv ℝ U) x)
    (hκ : ∀ x v, κ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v) :
    Integrable (fun x => ‖x‖ * Real.exp (-U x)) volume := by
  have hc : Continuous U := continuous_iff_continuousAt.mpr fun x => (hU x).continuousAt
  have hbound := (integrable_norm_radial_kernel n (κ/4) (by positivity)).const_mul
    (Real.exp (‖fderiv ℝ U 0‖ ^ 2 / κ - U 0))
  apply hbound.mono' ((continuous_norm.mul (Real.continuous_exp.comp hc.neg)).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun x => by
    change ‖‖x‖ * Real.exp (-U x)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg x) (Real.exp_pos _).le)]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_left (positive_curvature_gaussian_envelope U κ hk hU hDU hκ x)
        (norm_nonneg x)

/-- Every globally Lipschitz function is integrable under the finite potential measure. -/
theorem positive_curvature_lipschitz_integrable (n : ℕ)
    (U : EuclideanSpace ℝ (Fin n) → ℝ) (κ : ℝ) (hk : 0 < κ)
    (hU : ∀ x, DifferentiableAt ℝ U x)
    (hDU : ∀ x, DifferentiableAt ℝ (fderiv ℝ U) x)
    (hκ : ∀ x v, κ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ≥0) (hf : LipschitzWith L f) :
    Integrable f ((volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
      (fun x => ENNReal.ofReal (Real.exp (-U x)))) := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
    (fun x => ENNReal.ofReal (Real.exp (-U x)))
  have hc : Continuous U := continuous_iff_continuousAt.mpr fun x => (hU x).continuousAt
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal
    (positive_curvature_integrable_density n U κ hk hU hDU hκ).2
  have hnorm : Integrable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖) μ := by
    apply (integrable_withDensity_iff_integrable_smul'
      (Real.continuous_exp.comp hc.neg).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    change Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      (ENNReal.ofReal (Real.exp (-U x))).toReal * ‖x‖) volume
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm] using
      positive_curvature_integrable_norm_density n U κ hk hU hDU hκ
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin n) => |f 0| + (L:ℝ)*‖x‖) μ :=
    (integrable_const _).add (hnorm.const_mul _)
  apply hdom.mono' hf.continuous.measurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    have h := hf.dist_le_mul x 0
    simp only [Real.dist_eq, dist_zero_right] at h
    have htri := abs_add_le (f x - f 0) (f 0)
    rw [sub_add_cancel] at htri
    rw [Real.norm_eq_abs]
    linarith

end NumStability.HDP.Vector.StronglyConvexDensity
