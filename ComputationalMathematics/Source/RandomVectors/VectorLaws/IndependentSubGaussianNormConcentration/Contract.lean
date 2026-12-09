import ComputationalMathematics.HDP.Vector.NormConcentration
import ComputationalMathematics.Source.RandomVectors.VectorLaws.IndependentSubGaussianNormConcentration.Signature

/-! contract for,. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NumStability.HDP.Contract

/-- the Euclidean norm of a random vector with
independent sub-Gaussian coordinates and unit second moments concentrates in
`ψ₂` around the square root of its dimension. -/
theorem independent_sub_gaussian_norm_concentration :
    independent_sub_gaussian_norm_concentration_contract_type :=
  NumStability.HDP.Vector.NormConcentration.euclideanNormDeviation_psiTwoGauge

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen signature. -/
theorem independent_sub_gaussian_norm_concentration_contract :
    independent_sub_gaussian_norm_concentration_contract_type :=
  independent_sub_gaussian_norm_concentration


end NumStability.HDP.Contract
