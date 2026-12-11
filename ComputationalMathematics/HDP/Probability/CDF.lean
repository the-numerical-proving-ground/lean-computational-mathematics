import Mathlib.Probability.CDF
import Mathlib.Tactic

/-!
# Continuous distribution functions of nonatomic probability laws

A real probability measure with no atoms has a continuous cumulative
 distribution function, since its left jump at each point is the point mass.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal Topology
namespace NumStability.HDP.Probability

/-- A nonatomic probability measure has a continuous distribution function. -/
theorem continuous_cdf_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Continuous (cdf μ : ℝ → ℝ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim.mpr
  rw [(cdf μ).rightLim_eq]
  have h := (cdf μ).measure_singleton x
  rw [measure_cdf,measure_singleton] at h
  have hle : cdf μ x-Function.leftLim (cdf μ) x≤0 := ENNReal.ofReal_eq_zero.mp h.symm
  exact le_antisymm ((cdf μ).mono.leftLim_le le_rfl) (by linarith)

end NumStability.HDP.Probability
