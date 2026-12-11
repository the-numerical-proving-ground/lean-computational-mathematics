import ComputationalMathematics.MeasureTheory.Measure.Lebesgue.EuclideanBall
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Compact-to-outer Euclidean isoperimetric reduction

Open witnessed neighborhoods and inner regularity reduce arbitrary outer-volume comparisons to a compact strict-ball comparison. The latter is an explicit conditional helper, proved unconditionally in Comparison. No measurability or boundedness of the original set is imposed. Closed neighborhoods reuse the literal public distance witness, not a new local copy.
-/

noncomputable section

namespace NumStability.MeasureTheory.EuclideanIsoperimetry
open _root_.MeasureTheory Metric Set Filter
open scoped Topology ENNReal Pointwise

variable {E : Type*} [NormedAddCommGroup E]

/-- The set of points at distance less than `delta` from some point of `A`. -/
def openNear (A : Set E) (delta : ℝ) : Set E :=
  {x | ∃ a ∈ A, ‖x - a‖ < delta}

/-- An open witnessed neighborhood, including for empty/nonmeasurable A. -/
theorem openNear_isOpen (A : Set E) (delta : ℝ) : IsOpen (openNear A delta) := by
  have h : openNear A delta = ⋃ a ∈ A, Metric.ball a delta := by
    ext x
    simp [openNear, Metric.mem_ball, dist_eq_norm]
  rw [h]
  exact isOpen_biUnion fun _ _ => Metric.isOpen_ball

theorem subset_openNear (A : Set E) {delta : ℝ} (hd : 0 < delta) :
    A ⊆ openNear A delta := by
  intro a ha
  exact ⟨a, ha, by simpa using hd⟩

/-- Actual witnesses and triangle inequality, without taking closures. -/
theorem closedNear_subset_of_subset_openNear (A K : Set E) (t delta : ℝ)
    (hK : K ⊆ openNear A delta) :
    NumStability.HDP.Metric.closedRadiusNeighborhood K (t - delta) ⊆ NumStability.HDP.Metric.closedRadiusNeighborhood A t := by
  rintro x ⟨y, hy, hxy⟩
  rw [dist_eq_norm] at hxy
  obtain ⟨a, ha, hya⟩ := hK hy
  refine ⟨a, ha, le_of_lt ?_⟩
  rw [dist_eq_norm]
  calc
    ‖x - a‖ = ‖(x - y) + (y - a)‖ := by congr 1; abel
    _ ≤ ‖x - y‖ + ‖y - a‖ := norm_add_le _ _
    _ < t := by linarith

section Regular
variable [MeasurableSpace E] [BorelSpace E]
/-- U may have infinite measure. No compact subset of A is asserted. -/
theorem exists_compact_in_openNear_above {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [_borelE : BorelSpace E] (mu : Measure E) [mu.Regular]
    (A : Set E) {delta : ℝ} (hd : 0 < delta) {v : ℝ≥0∞}
    (hv : v < mu A) :
    ∃ K, K ⊆ openNear A delta ∧ IsCompact K ∧ v < mu K := by
  exact (openNear_isOpen A delta).exists_lt_isCompact
    (hv.trans_le (measure_mono (subset_openNear A hd)))

end Regular

/-- The compact case needed by this reduction uses a strict mass threshold.
It is a conditional helper hypothesis, never an added SourceTarget premise. -/
def CompactComparison (n : ℕ) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
    ∀ s : ℝ, 0 < s → NumStability.MeasureTheory.EuclideanBall.closedBallVolume n s < volume K →
      ∀ t : ℝ, 0 < t → NumStability.MeasureTheory.EuclideanBall.closedBallVolume n (s + t) ≤ volume (NumStability.HDP.Metric.closedRadiusNeighborhood K t)

/-- First take delta down to zero, holding the strictly smaller ball fixed.
The neighborhood of A may be nonmeasurable and have infinite volume. -/
theorem arbitrary_strict_ball_threshold {n : ℕ} (hcompact : CompactComparison n)
    (A : Set (EuclideanSpace ℝ (Fin n))) {s t : ℝ} (hs : 0 < s)
    (hsm : NumStability.MeasureTheory.EuclideanBall.closedBallVolume n s < volume A) (ht : 0 < t) :
    NumStability.MeasureTheory.EuclideanBall.closedBallVolume n (s + t) ≤ volume (NumStability.HDP.Metric.closedRadiusNeighborhood A t) := by
  let delta : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hd : Tendsto delta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdpos (j : ℕ) : 0 < delta j := by
    dsimp [delta]
    positivity
  have hdt : ∀ᶠ j in atTop, delta j < t := hd.eventually (Iio_mem_nhds ht)
  have hlim : Tendsto (fun j => NumStability.MeasureTheory.EuclideanBall.closedBallVolume n (s + t - delta j)) atTop
      (𝓝 (NumStability.MeasureTheory.EuclideanBall.closedBallVolume n (s + t))) := by
    apply NumStability.MeasureTheory.EuclideanBall.tendsto_closedBallVolume (add_pos hs ht)
    simpa only [sub_zero] using tendsto_const_nhds.sub hd
  apply le_of_tendsto hlim
  filter_upwards [hdt] with j hj
  obtain ⟨K, hKU, hK, hmK⟩ :=
    exists_compact_in_openNear_above volume A (hdpos j) hsm
  have hc := hcompact K hK s hs hmK (t - delta j) (sub_pos.mpr hj)
  have hi : volume (NumStability.HDP.Metric.closedRadiusNeighborhood K (t - delta j)) ≤ volume (NumStability.HDP.Metric.closedRadiusNeighborhood A t) :=
    measure_mono (closedNear_subset_of_subset_openNear A K t (delta j) hKU)
  convert hc.trans hi using 1
  congr 1
  ring

/-- Then take smaller radii up to r. The finite-base assumption is retained in
the API matching the intended application; no measurability of A is added. -/
theorem arbitrary_outer_ball_comparison {n : ℕ} (hn : 1 ≤ n)
    (hcompact : CompactComparison n) (A : Set (EuclideanSpace ℝ (Fin n)))
    (_hfinite : volume A ≠ ∞) {r t : ℝ} (hr : 0 < r)
    (hbase : NumStability.MeasureTheory.EuclideanBall.closedBallVolume n r ≤ volume A) (ht : 0 < t) :
    NumStability.MeasureTheory.EuclideanBall.closedBallVolume n (r + t) ≤ volume (NumStability.HDP.Metric.closedRadiusNeighborhood A t) := by
  let delta : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hd : Tendsto delta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdpos (j : ℕ) : 0 < delta j := by dsimp [delta]; positivity
  have hsmall : ∀ᶠ j in atTop, delta j < r := hd.eventually (Iio_mem_nhds hr)
  have hlim : Tendsto (fun j => NumStability.MeasureTheory.EuclideanBall.closedBallVolume n ((r - delta j) + t)) atTop
      (𝓝 (NumStability.MeasureTheory.EuclideanBall.closedBallVolume n (r + t))) := by
    apply NumStability.MeasureTheory.EuclideanBall.tendsto_closedBallVolume (add_pos hr ht)
    simpa only [sub_zero] using (tendsto_const_nhds.sub hd).add_const t
  apply le_of_tendsto hlim
  filter_upwards [hsmall] with j hj
  exact arbitrary_strict_ball_threshold hcompact A (sub_pos.mpr hj)
    ((NumStability.MeasureTheory.EuclideanBall.closedBallVolume_strictMono_positive hn (sub_pos.mpr hj)
      (sub_lt_self _ (hdpos j))).trans_le hbase) ht

/-- ANY fixed equal-volume positive-radius comparison ball, before all t>0. -/
theorem arbitrary_equal_volume_closedBall {n : ℕ} (hn : 1 ≤ n)
    (hcompact : CompactComparison n) (A : Set (EuclideanSpace ℝ (Fin n)))
    (hfinite : volume A ≠ ∞) (z : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (hbase : volume (Metric.closedBall z r) = volume A) :
    ∀ t : ℝ, 0 < t →
      volume (NumStability.HDP.Metric.closedRadiusNeighborhood (Metric.closedBall z r) t) ≤ volume (NumStability.HDP.Metric.closedRadiusNeighborhood A t) := by
  have hcenter : NumStability.MeasureTheory.EuclideanBall.closedBallVolume n r = volume A := by
    rw [NumStability.MeasureTheory.EuclideanBall.closedBallVolume, NumStability.MeasureTheory.MinkowskiContent.volume_closedBall_eq_ofReal_polynomial n 0 hr.le,
      ← NumStability.MeasureTheory.MinkowskiContent.volume_closedBall_eq_ofReal_polynomial n z hr.le]
    exact hbase
  intro t ht
  rw [NumStability.MeasureTheory.MinkowskiContent.closedRadiusNeighborhood_closedBall z hr.le ht.le,
    NumStability.MeasureTheory.MinkowskiContent.volume_closedBall_eq_ofReal_polynomial n z (add_nonneg hr.le ht.le),
    ← NumStability.MeasureTheory.MinkowskiContent.volume_closedBall_eq_ofReal_polynomial n 0 (add_nonneg hr.le ht.le)]
  exact arbitrary_outer_ball_comparison hn hcompact A hfinite hr hcenter.le ht

/-- Empty comparator at outer volume zero, without claiming a nonempty null set
has an empty neighborhood. -/
theorem empty_comparator (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    volume (NumStability.HDP.Metric.closedRadiusNeighborhood (∅ : Set (EuclideanSpace ℝ (Fin n))) t) ≤ volume (NumStability.HDP.Metric.closedRadiusNeighborhood A t) := by
  have h : NumStability.HDP.Metric.closedRadiusNeighborhood (∅ : Set (EuclideanSpace ℝ (Fin n))) t = ∅ := by
    ext x
    simp [NumStability.HDP.Metric.closedRadiusNeighborhood]
  rw [h, measure_empty]
  exact zero_le

end NumStability.MeasureTheory.EuclideanIsoperimetry
