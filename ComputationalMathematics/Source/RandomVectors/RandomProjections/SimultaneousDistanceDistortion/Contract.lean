import ComputationalMathematics.Source.RandomVectors.RandomProjections.SimultaneousDistanceDistortion.Signature
import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectorMatrixEquivalence

/-!
# Proof of the simultaneous distance distortion bound

This is the Johnson–Lindenstrauss estimate for uniformly random projection matrices.
-/
noncomputable section
universe u
namespace NumStability.HDP.Contract.SimultaneousDistanceDistortion

theorem contract : Statement.{u} :=
  NumStability.HDP.ProjectorMatrixEquivalence.johnsonLindenstrauss_of_uniformRandomProjector

end NumStability.HDP.Contract.SimultaneousDistanceDistortion
