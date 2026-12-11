import ComputationalMathematics.Source.MeasureConcentration.Isoperimetry.NeighborhoodMinkowskiContent.Signature
import ComputationalMathematics.MeasureTheory.Measure.MinkowskiContent.Basic

/-!
# Proof that neighborhood comparison implies content comparison

After identifying `lowerOuterContent` with the general lower outer Minkowski
content, the value on the empty set, the value on closed balls of positive radius,
and the monotonicity of the content under a comparison of neighborhood volumes at
all positive radii follow from the general Minkowski-content results.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace NumStability.HDP.Contract.NeighborhoodMinkowskiContent

/-- A comparison of neighborhood volumes at all positive radii implies the comparison
of lower outer Minkowski contents; the content of the empty set is zero and that of
closed balls is `n · vol(B(0,1)) · r^(n-1)`. -/
theorem contract : Statement := by
  have hcontent (n : ℕ) (A : Set (Euclidean n)) :
      lowerOuterContent n A =
        NumStability.MeasureTheory.MinkowskiContent.lowerOuterContent volume A := by
    unfold lowerOuterContent NumStability.MeasureTheory.MinkowskiContent.lowerOuterContent
      NumStability.MeasureTheory.MinkowskiContent.growthQuotient
    simp only [closedNeighborhood, NumStability.HDP.Metric.closedRadiusNeighborhood, dist_eq_norm]
  intro n hn
  refine ⟨?_, ?_, ?_⟩
  · rw [hcontent]
    exact NumStability.MeasureTheory.MinkowskiContent.lowerOuterContent_empty volume
  · intro z r hr
    rw [hcontent]
    exact NumStability.MeasureTheory.MinkowskiContent.lowerOuterContent_closedBall n hn z hr
  · intro A B hfinite hcomparison hnear
    rcases hcomparison with ⟨hbase, _hshape⟩
    rw [hcontent, hcontent]
    apply NumStability.MeasureTheory.MinkowskiContent.lowerOuterContent_le_of_neighborhood_le
      volume A B hfinite hbase
    intro epsilon hepsilon
    simpa only [closedNeighborhood, NumStability.HDP.Metric.closedRadiusNeighborhood,
      dist_eq_norm] using hnear epsilon hepsilon

end NumStability.HDP.Contract.NeighborhoodMinkowskiContent
