import ComputationalMathematics.Source.RandomVectors.RandomProjections.GaussianGramSchmidtOrientation.Signature
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Gaussian Gram–Schmidt sampler of `SO(n)`, with the analytic series in scope

This proposition is the same as `GaussianGramSchmidtOrientation.Statement`:
Gram–Schmidt orthonormalization of the columns of a square matrix, with the identity on
matrices with dependent columns and a fixed reflection on the right to make the determinant
one, is a measurable map into `SO(n)` that sends the standard Gaussian matrix law to the
normalized Haar probability, in every positive dimension. The module also imports the power
series of the exponential and of the cosine, which describe the scalar Gaussian density;
they add no hypothesis and no conclusion.
-/
universe u
namespace NumStability.HDP.Contract.GaussianGramSchmidtAnalyticForm

/-- The Gaussian Gram–Schmidt sampler statement
`GaussianGramSchmidtOrientation.Statement`, unchanged. -/
def Statement : Prop := GaussianGramSchmidtOrientation.Statement.{u}

end NumStability.HDP.Contract.GaussianGramSchmidtAnalyticForm
