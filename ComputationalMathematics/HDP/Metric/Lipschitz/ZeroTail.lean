import ComputationalMathematics.HDP.Metric.LipschitzConstants
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Exact centered tails at zero optimal Lipschitz constant

An attained nonnegative Lipschitz infimum of zero forces pointwise constancy.
Every probability-space realization then has centered closed-tail probability
one at nonpositive thresholds and zero at positive thresholds. No measurability
or moment assumption on the realization is needed for this constant case.
-/

noncomputable section
open MeasureTheory
namespace NumStability.HDP.Metric.LipschitzConstants

/-- Zero attained optimal Lipschitz constant forces a pointwise constant map. -/
theorem eq_of_sInf_nonnegativeAdmissible_eq_zero
    {α β : Type*} [MetricSpace α] [MetricSpace β]
    (f : α → β) (hne : (nonnegativeAdmissible f).Nonempty)
    (hz : sInf (nonnegativeAdmissible f) = 0) (x y : α) : f x = f y := by
  have hb := (sInf_mem_nonnegativeAdmissible f hne).2 x y
  rw [hz, zero_mul] at hb
  exact dist_le_zero.mp hb

/-- For every realization, zero optimal scale gives its exact centered tail. -/
theorem centered_closed_tail_of_zero_optimal_constant
    {α Ω : Type*} [MetricSpace α] [Nonempty α] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → α)
    (f : α → ℝ) (hne : (nonnegativeAdmissible f).Nonempty)
    (hz : sInf (nonnegativeAdmissible f) = 0) (t : ℝ) :
    P.real {ω | t ≤ |f (X ω) - ∫ z, f (X z) ∂P|} =
      if t ≤ 0 then 1 else 0 := by
  let x : α := Classical.choice inferInstance
  have hf : ∀ a, f a = f x := fun a =>
    eq_of_sInf_nonnegativeAdmissible_eq_zero f hne hz a x
  simp only [hf]
  split_ifs with ht
  · simp [ht]
  · simp [ht]

end NumStability.HDP.Metric.LipschitzConstants
