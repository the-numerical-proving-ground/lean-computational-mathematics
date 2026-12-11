import ComputationalMathematics.MeasureTheory.Measure.MinkowskiContent.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Elementary lower outer Minkowski content comparisons and ball calibrations

A pointwise comparison of actual witnessed neighborhoods at equal finite base
measure gives comparison of lower outer Minkowski contents. Empty content is
zero. Positive-radius Euclidean balls have the exact content
`n * volume (closedBall 0 1) * ofReal r ^ (n - 1)`, with value two in dimension one.

The shared definitions use the public literal witnessed neighborhood and the
positive-right liminf in ENNReal. This module proves the conditional limiting
argument and ball calibrations; it asserts no unconditional isoperimetric
comparison. The neighborhood of the empty set is reused from its existing
public producer.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal Pointwise
open NumStability.HDP.Metric

namespace NumStability.MeasureTheory.MinkowskiContent

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Empty comparison has content zero, including at positive ambient dimension. -/
@[simp] theorem lowerOuterContent_empty (mu : Measure E) :
    lowerOuterContent mu (∅ : Set E) = 0 := by
  have h : growthQuotient mu (∅ : Set E) = fun _ : ℝ => 0 := by
    funext epsilon
    simp [growthQuotient]
  rw [lowerOuterContent, h, Filter.liminf_const]

omit [MeasurableSpace E] in
/-- Literal neighborhood is a Minkowski sum with a closed ball. -/
theorem closedRadiusNeighborhood_eq_add_closedBall (A : Set E) (epsilon : ℝ) :
    closedRadiusNeighborhood A epsilon = A + Metric.closedBall 0 epsilon := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨y, hy, x - y, by simpa [dist_eq_norm] using hxy, by abel⟩
  · rintro ⟨y, hy, z, hz, rfl⟩
    exact ⟨y, hy, by simpa [dist_eq_norm] using hz⟩

/-- Same finite base measure and actual neighborhood comparison imply content
comparison. This is the conditional limiting argument only. -/
theorem lowerOuterContent_le_of_neighborhood_le (mu : Measure E) (A B : Set E)
    (_hfinite : mu A ≠ ∞) (hbase : mu B = mu A)
    (hnear : ∀ epsilon : ℝ, 0 < epsilon →
      mu (closedRadiusNeighborhood B epsilon) ≤
        mu (closedRadiusNeighborhood A epsilon)) :
    lowerOuterContent mu B ≤ lowerOuterContent mu A := by
  have h : growthQuotient mu B ≤ᶠ[nhdsWithin 0 (Ioi 0)] growthQuotient mu A := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    unfold growthQuotient
    rw [hbase]
    exact ENNReal.div_le_div_right
      (tsub_le_tsub_right (hnear epsilon hepsilon) (mu A)) _
  exact Filter.liminf_le_liminf h

omit [MeasurableSpace E] in
/-- Positive-radius ball neighborhoods are genuine radius sums. -/
theorem closedRadiusNeighborhood_closedBall [NormedSpace ℝ E] [ProperSpace E]
    (z : E) {r epsilon : ℝ} (hr : 0 ≤ r) (hepsilon : 0 ≤ epsilon) :
    closedRadiusNeighborhood (Metric.closedBall z r) epsilon =
      Metric.closedBall z (r + epsilon) := by
  rw [closedRadiusNeighborhood_eq_add_closedBall]
  simpa using closedBall_add_closedBall hr hepsilon z (0 : E)

section Euclidean

/-- Finite outer volume of every actual Euclidean closed ball. -/
theorem volume_closedBall_ne_top (n : ℕ)
    (z : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    volume (Metric.closedBall z r) ≠ ∞ :=
  (isCompact_closedBall z r).measure_ne_top

/-- Express actual finite ball volume as the real polynomial coefficient used
in the derivative, without a desired area or isoperimetry premise. -/
theorem volume_closedBall_eq_ofReal_polynomial (n : ℕ)
    (z : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall z r) =
      ENNReal.ofReal (r ^ n *
        (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) := by
  rw [MeasureTheory.Measure.addHaar_closedBall' volume z hr]
  simp only [finrank_euclideanSpace_fin]
  rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (volume_closedBall_ne_top n 0 1)]

/-- Ordinary derivative supplies the genuine positive right limit of the
finite-ball growth quotient. No arbitrary-set inequality is assumed. -/
theorem tendsto_closedBall_growth (n : ℕ)
    (z : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    Tendsto (growthQuotient volume (Metric.closedBall z r))
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (ENNReal.ofReal ((n : ℝ) * r ^ (n - 1) *
        (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal))) := by
  let v : ℝ := (volume (Metric.closedBall
    (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hd : HasDerivAt (fun s : ℝ => s ^ n * v)
      ((n : ℝ) * r ^ (n - 1) * v) r :=
    (hasDerivAt_pow n r).mul_const v
  have hreal : Tendsto (fun epsilon : ℝ =>
      (((r + epsilon) ^ n * v - r ^ n * v) / epsilon))
      (nhdsWithin 0 (Ioi 0)) (𝓝 ((n : ℝ) * r ^ (n - 1) * v)) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hd.tendsto_slope_zero_right
  have hconvert : growthQuotient volume (Metric.closedBall z r) =ᶠ[
      nhdsWithin 0 (Ioi 0)] (fun epsilon =>
        ENNReal.ofReal (((r + epsilon) ^ n * v - r ^ n * v) / epsilon)) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    unfold growthQuotient
    rw [closedRadiusNeighborhood_closedBall z hr.le hepsilon.le,
      volume_closedBall_eq_ofReal_polynomial n z (add_nonneg hr.le hepsilon.le),
      volume_closedBall_eq_ofReal_polynomial n z hr.le]
    rw [ENNReal.ofReal_div_of_pos hepsilon,
      ENNReal.ofReal_sub _ (mul_nonneg (pow_nonneg hr.le n) ENNReal.toReal_nonneg)]
  exact (ENNReal.tendsto_ofReal hreal).congr' hconvert.symm

/-- Exact positive-ball lower outer content in every positive dimension. -/
theorem lowerOuterContent_closedBall (n : ℕ) (_hn : 1 ≤ n)
    (z : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    lowerOuterContent volume (Metric.closedBall z r) =
      (n : ℝ≥0∞) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ENNReal.ofReal r ^ (n - 1) := by
  rw [lowerOuterContent, (tendsto_closedBall_growth n z hr).liminf_eq]
  rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr.le _)),
    ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow hr.le,
    ENNReal.ofReal_toReal (volume_closedBall_ne_top n 0 1)]
  ac_rfl

/-- Actual one-dimensional unit-ball volume; a separate endpoint calibration. -/
theorem one_dimensional_unit_ball_volume :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
  have h := InnerProductSpace.volume_closedBall_of_dim_odd
    (E := EuclideanSpace ℝ (Fin 1)) (k := 0) (by simp)
    (0 : EuclideanSpace ℝ (Fin 1)) 1
  norm_num [finrank_euclideanSpace_fin] at h
  exact h

/-- Positive intervals have content two, including arbitrary center and radius. -/
theorem one_dimensional_positive_ball_content
    (z : EuclideanSpace ℝ (Fin 1)) {r : ℝ} (hr : 0 < r) :
    lowerOuterContent volume (Metric.closedBall z r) = 2 := by
  rw [lowerOuterContent_closedBall 1 (by omega) z hr]
  simp [one_dimensional_unit_ball_volume]

end Euclidean

end NumStability.MeasureTheory.MinkowskiContent
