import ComputationalMathematics.Source.RandomVectors.RandomProjections.GaussianGramSchmidtAnalyticForm.Signature
import ComputationalMathematics.Source.RandomVectors.RandomProjections.GaussianGramSchmidtOrientation.Contract

/-!
# Proof of the Gaussian Gram–Schmidt sampler statement

The proposition is definitionally the one proved for the Gram–Schmidt sampler with
orientation fix.
-/
universe u
namespace NumStability.HDP.Contract.GaussianGramSchmidtAnalyticForm

/-- The proposition coincides with `GaussianGramSchmidtOrientation.Statement`. -/
theorem statement_equivalence :
    Statement.{u} ↔ GaussianGramSchmidtOrientation.Statement.{u} := Iff.rfl

/-- The Gram–Schmidt sampler with orientation fix sends the standard Gaussian matrix law to
the normalized Haar probability on `SO(n)`. -/
theorem contract : Statement.{u} := GaussianGramSchmidtOrientation.contract.{u}

end NumStability.HDP.Contract.GaussianGramSchmidtAnalyticForm
