import ComputationalMathematics.Source.MeasureConcentration.Sphere.HemisphereNeighborhoodInclusion.Signature
import ComputationalMathematics.HDP.Metric.Sphere.HemisphereNeighborhood

/-!
# Proof that caps lie in neighborhoods of a hemisphere

The inclusion with threshold `t/2` in dimension one and `t/√2` in higher dimensions
is the general hemisphere-neighborhood inclusion on the sphere of radius `√n`.
-/

noncomputable section
namespace NumStability.HDP.Contract.HemisphereNeighborhoodInclusion

/-- The cap below the piecewise threshold lies in the closed `t`-neighborhood of the
lower hemisphere, in every positive dimension. -/
theorem hemisphere_neighborhood_inclusion : hemisphereNeighborhoodInclusionStatement := by
  intro n hn t ht
  simpa only [capThreshold, hemisphere,
    NumStability.HDP.Metric.Sphere.HemisphereNeighborhood.piecewiseThreshold,
    NumStability.HDP.Metric.Sphere.HemisphereNeighborhood.firstHemisphere] using
      NumStability.HDP.Metric.Sphere.HemisphereNeighborhood.piecewise_threshold_inclusion n hn t ht

end NumStability.HDP.Contract.HemisphereNeighborhoodInclusion
