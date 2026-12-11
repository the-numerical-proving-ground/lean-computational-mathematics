import ComputationalMathematics.MeasureTheory.Measure.EuclideanIsoperimetry.Comparison
import ComputationalMathematics.MeasureTheory.Measure.MinkowskiContent.Basic

/-!
# Unconditional lower outer Minkowski content comparison

The same fixed equal-volume ball or empty set supplies both neighborhood and lower outer content comparison. Content uses the existing positive-right ENNReal liminf and its exact empty/ball calibrations, with the genuine dimension-one value two.
-/

noncomputable section

namespace NumStability.MeasureTheory.EuclideanIsoperimetry
open _root_.MeasureTheory Metric Set Filter
open scoped Topology ENNReal
open NumStability.HDP.Metric
open NumStability.MeasureTheory.MinkowskiContent
open NumStability.MeasureTheory.EuclideanIsoperimetry







/-- Every actual equal-volume positive closed ball, at arbitrary center and
radius, has BOTH neighborhood and lower-content comparison unconditionally. -/
theorem any_equal_positive_ball_neighborhood_and_content {n : ℕ} (hn : 1 ≤ n)
    (A : Set (EuclideanSpace ℝ (Fin n))) (hfinite : volume A ≠ ∞)
    (z : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (hbase : volume (closedBall z r) = volume A) :
    (∀ ε : ℝ, 0 < ε → volume (closedRadiusNeighborhood (closedBall z r) ε) ≤
      volume (closedRadiusNeighborhood A ε)) ∧
    lowerOuterContent volume (closedBall z r) ≤ lowerOuterContent volume A ∧
    lowerOuterContent volume (closedBall z r) =
      (n : ℝ≥0∞) * volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ENNReal.ofReal r ^ (n - 1) := by
  have hnear : ∀ ε : ℝ, 0 < ε →
      volume (closedRadiusNeighborhood (closedBall z r) ε) ≤
        volume (closedRadiusNeighborhood A ε) := by
    intro ε hε
    simpa only [dist_eq_norm] using
      arbitrary_equal_volume_ball_all_dimensions hn A hfinite z hr hbase ε hε
  have hcontent := lowerOuterContent_le_of_neighborhood_le volume A
    (closedBall z r) hfinite hbase (by
      intro ε hε
      simpa only [dist_eq_norm] using hnear ε hε)
  exact ⟨hnear, hcontent, lowerOuterContent_closedBall n hn z hr⟩

/-- One fixed measurable empty-or-positive-ball comparator supplies BOTH
inequalities and its actual content calibration for every finite outer A. -/
theorem exists_fixed_neighborhood_and_content_comparator {n : ℕ} (hn : 1 ≤ n)
    (A : Set (EuclideanSpace ℝ (Fin n))) (hfinite : volume A ≠ ∞) :
    ∃ B : Set (EuclideanSpace ℝ (Fin n)),
      ((B = ∅ ∧ lowerOuterContent volume B = 0) ∨
        ∃ r : ℝ, 0 < r ∧ B = closedBall 0 r ∧
          lowerOuterContent volume B =
            (n : ℝ≥0∞) * volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) *
              ENNReal.ofReal r ^ (n - 1)) ∧
      MeasurableSet B ∧ volume B = volume A ∧
      (∀ ε : ℝ, 0 < ε → volume (closedRadiusNeighborhood B ε) ≤
        volume (closedRadiusNeighborhood A ε)) ∧
      lowerOuterContent volume B ≤ lowerOuterContent volume A := by
  obtain ⟨B, hshape, hmeas, hbase, hnear⟩ :=
    exists_fixed_ball_or_empty_outer_comparator hn A hfinite
  have hcontent := lowerOuterContent_le_of_neighborhood_le volume A B hfinite hbase (by
    intro ε hε
    simpa only [dist_eq_norm] using hnear ε hε)
  have hcal : (B = ∅ ∧ lowerOuterContent volume B = 0) ∨
      ∃ r : ℝ, 0 < r ∧ B = closedBall 0 r ∧
        lowerOuterContent volume B =
          (n : ℝ≥0∞) * volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) *
            ENNReal.ofReal r ^ (n - 1) := by
    rcases hshape with he | ⟨r, hr, he⟩
    · exact Or.inl ⟨he, by rw [he]; exact lowerOuterContent_empty volume⟩
    · refine Or.inr ⟨r, hr, he, ?_⟩
      rw [he]
      exact lowerOuterContent_closedBall n hn 0 hr
  exact ⟨B, hcal, hmeas, hbase, hnear, hcontent⟩

/-- Genuine n=1 positive-outer-volume consequence, using the already checked
content-two calibration of actual positive intervals. -/
theorem one_dimensional_positive_content_lower_bound
    (A : Set (EuclideanSpace ℝ (Fin 1))) (hzero : volume A ≠ 0)
    (hfinite : volume A ≠ ∞) : 2 ≤ lowerOuterContent volume A := by
  obtain ⟨r, hr, hbase⟩ :=
    NumStability.MeasureTheory.EuclideanBall.exists_positive_radius_equal_outer_volume (by omega) A hzero hfinite
  have hc := (any_equal_positive_ball_neighborhood_and_content (by omega)
    A hfinite 0 hr hbase).2.1
  rw [one_dimensional_positive_ball_content 0 hr] at hc
  exact hc

end NumStability.MeasureTheory.EuclideanIsoperimetry
