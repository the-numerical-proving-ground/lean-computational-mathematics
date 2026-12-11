import ComputationalMathematics.Source.RandomVectors.RandomProjections.CoordinateProjectionExpectation.Signature
import ComputationalMathematics.HDP.Vector.SphereCoordinateExpectation

/-!
# Proof of the coordinate-projection expectation identities

The identities are the general chain of expectation identities for a block of coordinates of
a uniform unit vector, applied to the first `m` coordinates, a block with `m` elements. Empty
blocks and the case `n = 1` are covered.
-/
noncomputable section
universe u
namespace NumStability.HDP.Contract.CoordinateProjectionExpectation
open NumStability.EuclideanProjection

theorem contract : coordinateProjectionExpectationStatement.{u} := by
  intro n m hn hmn Ω _ μ _ Z _ hZ
  simpa only [firstCoordinates_card] using
    NumStability.HDP.Vector.Spherical.CoordinateExpectation.coordinate_expectation_chain
      μ Z hZ (firstCoordinates n m hmn) (⟨0, hn⟩ : Fin n)

end NumStability.HDP.Contract.CoordinateProjectionExpectation
