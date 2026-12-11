import ComputationalMathematics.HDP.Metric.Neighborhood
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Lower outer Minkowski content

The growth quotient uses a literal closed neighborhood with an actual point of
the original set as a witness. Measures evaluate arbitrary sets through their
underlying outer measures. The quotient uses truncated subtraction in the
extended nonnegative reals and approaches zero from the positive side.

Applications that interpret the quotient as outer-volume growth keep finite
base measure; neighborhoods and content may be infinite. These definitions do
not identify the content with Hausdorff boundary measure or BV perimeter and
assert no isoperimetric inequality.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace NumStability.MeasureTheory.MinkowskiContent

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Totalized outer-measure growth quotient of the literal witnessed closed
neighborhood. Content applications use positive `epsilon` and finite base
measure. -/
noncomputable def growthQuotient (mu : Measure E) (A : Set E)
    (epsilon : ℝ) : ℝ≥0∞ :=
  (mu (NumStability.HDP.Metric.closedRadiusNeighborhood A epsilon) - mu A) /
    ENNReal.ofReal epsilon

/-- Lower outer Minkowski content, using the genuine positive right filter. -/
noncomputable def lowerOuterContent (mu : Measure E) (A : Set E) : ℝ≥0∞ :=
  Filter.liminf (growthQuotient mu A) (nhdsWithin 0 (Ioi 0))

end NumStability.MeasureTheory.MinkowskiContent
