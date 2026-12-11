import ComputationalMathematics.Source.RandomVectors.RandomProjections.ProjectionNormLawUniqueness.Equivalence
import ComputationalMathematics.Source.RandomVectors.RandomProjections.ProjectionNormCanonicalLaw.Contract

/-!
# Proof of the projection-norm bound with uniqueness of the invariant law

The statement follows from the version with the uniform law as a conclusion, through the
equivalence of the two descriptions of the invariant law.
-/
noncomputable section
universe u
namespace NumStability.HDP.Contract.ProjectionNormLawUniqueness

theorem contract : Statement.{u} :=
  statement_equivalence.mp ProjectionNormCanonicalLaw.contract

end NumStability.HDP.Contract.ProjectionNormLawUniqueness
