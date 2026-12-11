import ComputationalMathematics.Source.MeasureConcentration.Isoperimetry.EuclideanIsoperimetricInequality.Signature
import ComputationalMathematics.MeasureTheory.Measure.EuclideanIsoperimetry.MinkowskiContent

/-!
# Proof of the Euclidean isoperimetric inequality for Minkowski content

A set of outer volume zero is compared with the empty set; otherwise a closed ball
centered at the origin with the same outer volume exists. For every comparison set,
the neighborhood and content inequalities, and the values of the lower outer
Minkowski content on the empty set and on closed balls (including the value `2` in
dimension one), follow from the general Minkowski-content results.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace NumStability.HDP.Contract.EuclideanIsoperimetricInequality

/-- The Euclidean isoperimetric inequality for closed neighborhoods and lower outer
Minkowski content, with the values of the content on the empty set and on balls. -/
theorem contract : Statement := by
  constructor
  · intro n hn
    refine ⟨NumStability.MeasureTheory.MinkowskiContent.lowerOuterContent_empty volume, ?_, ?_⟩
    · intro z r hr
      exact NumStability.MeasureTheory.MinkowskiContent.lowerOuterContent_closedBall n hn z hr
    · intro A hfinite
      constructor
      · by_cases hz : volume A = 0
        · exact ⟨∅, by simp [comparison, hz]⟩
        · obtain ⟨r, hr, hbase⟩ :=
            NumStability.MeasureTheory.EuclideanBall.exists_positive_radius_equal_outer_volume
              hn A hz hfinite
          exact ⟨_root_.Metric.closedBall 0 r, hbase,
            Or.inr ⟨bot_lt_iff_ne_bot.mpr hz, 0, r, hr, rfl⟩⟩
      · intro B hB
        obtain ⟨hbase, hshape⟩ := hB
        rcases hshape with ⟨_hz, rfl⟩ | ⟨_hpos, z, r, hr, rfl⟩
        · refine ⟨?_, ?_⟩
          · intro epsilon hepsilon
            exact NumStability.MeasureTheory.EuclideanIsoperimetry.empty_comparator
              n A epsilon
          · rw [lowerOuterContent,
              NumStability.MeasureTheory.MinkowskiContent.lowerOuterContent_empty]
            exact bot_le
        · have h :=
            NumStability.MeasureTheory.EuclideanIsoperimetry.any_equal_positive_ball_neighborhood_and_content
              hn A hfinite z hr hbase
          exact ⟨h.1, h.2.1⟩
  · intro z r hr
    exact NumStability.MeasureTheory.MinkowskiContent.one_dimensional_positive_ball_content z hr

end NumStability.HDP.Contract.EuclideanIsoperimetricInequality
