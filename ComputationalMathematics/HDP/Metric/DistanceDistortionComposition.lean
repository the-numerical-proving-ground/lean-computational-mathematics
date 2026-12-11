import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-!
# Actual distance and squared-distance distortion composition

Ordinary distance bounds imply squared bounds with the exact transformed
error 2ε+ε². Two actual squared-distortion stages with the same error η≤1
compose with error 3η. Indexed configurations allow arbitrary finite-set maps
without choosing any extension to the ambient source space.
-/
set_option autoImplicit false
namespace NumStability.HDP.Metric.DistanceDistortionComposition

/-- Square the genuine nonnegative distance inequalities, retaining the exact
ordinary-to-squared transformed error, for every nonnegative error. -/
theorem squared_bounds_of_bounds {r s ε : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hε : 0 ≤ ε) (hlo : (1 - ε) * r ≤ s) (hhi : s ≤ (1 + ε) * r) :
    (1 - (2 * ε + ε ^ 2)) * r ^ 2 ≤ s ^ 2 ∧
      s ^ 2 ≤ (1 + (2 * ε + ε ^ 2)) * r ^ 2 := by
  constructor
  · by_cases he : ε ≤ 1
    · have h := (sq_le_sq₀ (mul_nonneg (sub_nonneg.mpr he) hr) hs).mpr hlo
      have hnonneg : 0 ≤ 2 * ε ^ 2 * r ^ 2 := by positivity
      nlinarith only [h, hnonneg]
    · have he' : 1 ≤ ε := (le_of_not_ge he)
      have hfactor : 1 - (2 * ε + ε ^ 2) ≤ 0 := by nlinarith [sq_nonneg ε]
      exact (mul_nonpos_of_nonpos_of_nonneg hfactor (sq_nonneg r)).trans (sq_nonneg s)
  · have h := (sq_le_sq₀ hs (mul_nonneg (by linarith only [hε]) hr)).mpr hhi
    nlinarith only [h]

/-- Actual pairwise distance bounds on indexed configurations, with no
ambient extension or linearity assumption on either configuration. -/
theorem squared_distance_bounds {α E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] (X : α → E) (Y : α → F) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i j, (1 - ε) * dist (X i) (X j) ≤ dist (Y i) (Y j) ∧
      dist (Y i) (Y j) ≤ (1 + ε) * dist (X i) (X j)) :
    ∀ i j, (1 - (2 * ε + ε ^ 2)) * dist (X i) (X j) ^ 2 ≤ dist (Y i) (Y j) ^ 2 ∧
      dist (Y i) (Y j) ^ 2 ≤ (1 + (2 * ε + ε ^ 2)) * dist (X i) (X j) ^ 2 := by
  intro i j
  exact squared_bounds_of_bounds dist_nonneg dist_nonneg hε (h i j).1 (h i j).2

/-- Two genuine squared-distortion stages compose with error 3η, for every
η∈[0,1], including collapsed configurations and empty index types. -/
theorem squared_distance_bounds_comp {α E F G : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] [PseudoMetricSpace G] (X : α → E) (Y : α → F) (Z : α → G)
    {η : ℝ} (hη : 0 ≤ η) (hηone : η ≤ 1)
    (hXY : ∀ i j, (1 - η) * dist (X i) (X j) ^ 2 ≤ dist (Y i) (Y j) ^ 2 ∧
      dist (Y i) (Y j) ^ 2 ≤ (1 + η) * dist (X i) (X j) ^ 2)
    (hYZ : ∀ i j, (1 - η) * dist (Y i) (Y j) ^ 2 ≤ dist (Z i) (Z j) ^ 2 ∧
      dist (Z i) (Z j) ^ 2 ≤ (1 + η) * dist (Y i) (Y j) ^ 2) :
    ∀ i j, (1 - 3 * η) * dist (X i) (X j) ^ 2 ≤ dist (Z i) (Z j) ^ 2 ∧
      dist (Z i) (Z j) ^ 2 ≤ (1 + 3 * η) * dist (X i) (X j) ^ 2 := by
  intro i j
  have hlo := (mul_le_mul_of_nonneg_left (hXY i j).1 (sub_nonneg.mpr hηone)).trans
    (hYZ i j).1
  have hhi := (hYZ i j).2.trans
    (mul_le_mul_of_nonneg_left (hXY i j).2 (by linarith only [hη]))
  have hr : 0 ≤ dist (X i) (X j) ^ 2 := sq_nonneg _
  have hlow : 0 ≤ (η + η ^ 2) * dist (X i) (X j) ^ 2 := by positivity
  have hhigh : 0 ≤ (η - η ^ 2) * dist (X i) (X j) ^ 2 :=
    mul_nonneg (by nlinarith only [hη, hηone]) hr
  constructor
  · nlinarith only [hlo, hlow]
  · nlinarith only [hhi, hhigh]

end NumStability.HDP.Metric.DistanceDistortionComposition
