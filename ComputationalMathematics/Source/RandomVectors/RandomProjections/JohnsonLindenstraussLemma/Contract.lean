import ComputationalMathematics.Source.RandomVectors.RandomProjections.JohnsonLindenstraussLemma.Signature
import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectorMatrixEquivalence

/-!
# Proof of the Johnson–Lindenstrauss lemma for projection matrices

The identification of projection matrices with subspaces transfers the Johnson–Lindenstrauss
bound for uniformly random subspaces to every random projection matrix whose law is invariant
under orthogonal conjugation.
-/
noncomputable section
namespace NumStability.HDP.Contract

/-- Johnson–Lindenstrauss lemma for uniformly random projection matrices. -/
theorem johnson_lindenstrauss_lemma :
    johnsonLindenstraussLemmaStatement :=
  NumStability.HDP.ProjectorMatrixEquivalence.johnsonLindenstrauss_of_uniformRandomProjector

end NumStability.HDP.Contract
