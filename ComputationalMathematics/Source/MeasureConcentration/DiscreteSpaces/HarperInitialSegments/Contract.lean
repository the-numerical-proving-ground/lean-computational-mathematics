import ComputationalMathematics.Source.MeasureConcentration.DiscreteSpaces.HarperInitialSegments.Signature
import ComputationalMathematics.HDP.Combinatorics.Hypercube.Isoperimetry

/-!
# Proof of Harper's inequality for initial segments

The statement is the general vertex-isoperimetric inequality for initial segments
of the simplicial order on the hypercube, `initialSegment_isoperimetric`, valid for
every cardinality `m ≤ 2ⁿ` and every nonnegative radius.
-/
noncomputable section
namespace NumStability.HDP.Contract.HarperInitialSegments
open NumStability.HDP.Coding

theorem contract : Statement := by
  exact NumStability.HDP.Combinatorics.Hypercube.Isoperimetry.initialSegment_isoperimetric

end NumStability.HDP.Contract.HarperInitialSegments
end
