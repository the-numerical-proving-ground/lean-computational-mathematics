import ComputationalMathematics.Source.MeasureConcentration.GaussianSpace.GaussianIsoperimetricInequality.Signature
import ComputationalMathematics.HDP.Vector.GaussianIsoperimetry

/-!
# The Gaussian isoperimetric inequality: proof

The neighborhood statement is
`NumStability.HDP.Vector.GaussianNeighborhoods.gaussian_witnessed_neighborhood_value`. The
half-space comparison
`NumStability.HDP.Vector.GaussianIsoperimetry.gaussian_isoperimetric_halfspace` holds as soon
as the half-space has Gaussian measure at most that of `A`, in particular under equality. All
dimensions, the empty set and the zero normal vector are covered.
-/
noncomputable section
namespace NumStability.HDP.Contract.GaussianIsoperimetricInequality

theorem contract : gaussianIsoperimetricInequalityStatement := by
  constructor
  · intro n A ε hε
    exact NumStability.HDP.Vector.GaussianNeighborhoods.gaussian_witnessed_neighborhood_value n A ε hε
  · intro n A ε hε a b hmass
    exact NumStability.HDP.Vector.GaussianIsoperimetry.gaussian_isoperimetric_halfspace
      n A a b ε hε hmass.le

end NumStability.HDP.Contract.GaussianIsoperimetricInequality
