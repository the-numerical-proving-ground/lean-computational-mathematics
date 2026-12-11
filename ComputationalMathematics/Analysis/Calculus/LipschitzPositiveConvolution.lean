import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic

/-!
# Constructive smooth approximation preserving the Lipschitz constant

Literal positive unit-mass convolution preserves local
increment estimates and every global Lipschitz constant. A genuine normalized
compact bump then constructs uniformly close smooth approximants with the
same Lipschitz and derivative bounds, in every finite dimension including zero.
No smooth approximation or derivative bound is an input. These are original
normed-space results; global gluing on a manifold is a separate obligation.
-/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff Convolution NNReal
namespace NumStability.Analysis.Calculus.LipschitzPositiveConvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]

/-- Literal positive-kernel convolution of the original real function. -/
def positiveConvolution (ρ f : E → ℝ) (x : E) : ℝ := ∫ y, ρ y * f (x-y) ∂μ

/-- Actual local increment information on the translated kernel window
bounds the corresponding convolution difference with no loss of constant. -/
theorem positiveConvolution_difference_le
    (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : (∫ y, ρ y ∂μ) = 1)
    (f g : E → ℝ) (hf : LocallyIntegrable f μ) (hg : LocallyIntegrable g μ)
    (x z : E) (R : ℝ)
    (hR : ∀ y, ρ y ≠ 0 → |f (x-y)-g (z-y)| ≤ R) :
    |positiveConvolution μ ρ f x-positiveConvolution μ ρ g z| ≤ R := by
  have hi (u : E → ℝ) (hu : LocallyIntegrable u μ) (a : E) :
      Integrable (fun y => ρ y*u (a-y)) μ :=
    hcρ.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hρ.continuous hu a
  have hk : Integrable ρ μ := hρ.continuous.integrable_of_hasCompactSupport hcρ
  change |(∫ y, ρ y*f (x-y) ∂μ)-(∫ y, ρ y*g (z-y) ∂μ)| ≤ R
  rw [← integral_sub (hi f hf x) (hi g hg z)]
  calc
    _ ≤ ∫ y, |ρ y*f (x-y)-ρ y*g (z-y)| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun y => ρ y*f (x-y)-ρ y*g (z-y))
    _ ≤ ∫ y, ρ y*R ∂μ := by
      apply integral_mono ((hi f hf x).sub (hi g hg z)).norm (hk.mul_const R)
      intro y
      change |ρ y*f (x-y)-ρ y*g (z-y)| ≤ ρ y*R
      rw [← mul_sub, abs_mul, abs_of_nonneg (hρ0 y)]
      by_cases hy : ρ y = 0
      · simp only [hy, zero_mul, le_refl]
      · exact mul_le_mul_of_nonneg_left (hR y hy) (hρ0 y)
    _ = R := by rw [integral_mul_const, hρ1, one_mul]

/-- The literal convolution is globally smooth for each locally integrable
input and genuine smooth compact kernel. -/
theorem positiveConvolution_contDiff
    (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (f : E → ℝ) (hf : LocallyIntegrable f μ) :
    ContDiff ℝ ∞ (positiveConvolution μ ρ f) :=
  hcρ.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hρ hf

/-- Positive unit-mass convolution retains the exact global Lipschitz constant. -/
theorem positiveConvolution_lipschitz
    (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : (∫ y, ρ y ∂μ) = 1)
    (f : E → ℝ) (K : ℝ≥0) (hf : LipschitzWith K f) :
    LipschitzWith K (positiveConvolution μ ρ f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x z
  change |positiveConvolution μ ρ f x-positiveConvolution μ ρ f z| ≤ (K : ℝ)*dist x z
  apply positiveConvolution_difference_le μ ρ hρ hcρ hρ0 hρ1 f f
    hf.continuous.locallyIntegrable hf.continuous.locallyIntegrable x z
  intro y _
  have h := hf.dist_le_mul (x-y) (z-y)
  simpa only [Real.dist_eq, dist_sub_right] using h

/-- Genuine kernel support gives the uniform value error K times its radius. -/
theorem positiveConvolution_error_le
    (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : (∫ y, ρ y ∂μ) = 1)
    (R : ℝ) (hR : Function.support ρ ⊆ Metric.closedBall (0 : E) R)
    (f : E → ℝ) (K : ℝ≥0) (hf : LipschitzWith K f) (x : E) :
    |positiveConvolution μ ρ f x-f x| ≤ (K : ℝ)*R := by
  have h := positiveConvolution_difference_le μ ρ hρ hcρ hρ0 hρ1 f (fun _ => f x)
    hf.continuous.locallyIntegrable continuous_const.locallyIntegrable x x ((K : ℝ)*R)
    (fun y hy => by
      have hn : ‖y‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hR hy
      have hd := hf.dist_le_mul (x-y) x
      have he : dist (x-y) x = ‖y‖ := by simp
      have hdx : |f (x-y)-f x| ≤ (K : ℝ)*‖y‖ := by
        simpa only [Real.dist_eq, he] using hd
      exact hdx.trans
        (mul_le_mul_of_nonneg_left hn K.coe_nonneg))
  have hc : positiveConvolution μ ρ (fun _ => f x) x = f x := by
    change (∫ y, ρ y*f x ∂μ) = f x
    rw [integral_mul_const, hρ1, one_mul]
  rw [hc] at h
  exact h

include μ in
/-- An actual normalized compact bump constructs a uniformly close smooth
function with the SAME global Lipschitz and derivative constants. -/
theorem exists_smooth_lipschitz_approximation
    (f : E → ℝ) (K : ℝ≥0) (hf : LipschitzWith K f) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ LipschitzWith K F ∧
      (∀ x, |F x-f x| < ε) ∧ ∀ x, ‖fderiv ℝ F x‖ ≤ (K : ℝ) := by
  let R : ℝ := ε/(2*((K : ℝ)+1))
  have hR : 0 < R := div_pos hε (by positivity)
  let b : ContDiffBump (0 : E) :=
    ⟨R/2, R, half_pos hR, half_lt_self hR⟩
  let ρ := b.normed μ
  let F := positiveConvolution μ ρ f
  have hLip : LipschitzWith K F := positiveConvolution_lipschitz μ ρ b.contDiff_normed
    b.hasCompactSupport_normed b.nonneg_normed b.integral_normed f K hf
  refine ⟨F, positiveConvolution_contDiff μ ρ b.contDiff_normed b.hasCompactSupport_normed
    f hf.continuous.locallyIntegrable, hLip, ?_, fun _ => norm_fderiv_le_of_lipschitz ℝ hLip⟩
  intro x
  have herr := positiveConvolution_error_le μ ρ b.contDiff_normed b.hasCompactSupport_normed
    b.nonneg_normed b.integral_normed R
    (by rw [b.support_normed_eq]; exact Metric.ball_subset_closedBall) f K hf x
  have hKR : (K : ℝ)*R < ε := by
    have he : ((K : ℝ)+1)*R = ε/2 := by
      dsimp only [R]
      field_simp
    have hle : (K : ℝ)*R ≤ ((K : ℝ)+1)*R :=
      mul_le_mul_of_nonneg_right (by linarith) hR.le
    linarith
  exact herr.trans_lt hKR

end NumStability.Analysis.Calculus.LipschitzPositiveConvolution
