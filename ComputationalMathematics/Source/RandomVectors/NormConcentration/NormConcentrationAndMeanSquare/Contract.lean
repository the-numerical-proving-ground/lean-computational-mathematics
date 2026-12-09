import ComputationalMathematics.HDP.Vector.NormConcentration
import ComputationalMathematics.Source.RandomVectors.NormConcentration.NormConcentrationAndMeanSquare.Signature

/-! Source-facing contract for Remark 3.1.2. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- Remark 3.1.2, the random vector lies outside a shell of
dimension-free width `C K²` around the sphere of radius `√n` with probability
at most `0.01`, while its squared Euclidean norm has mean `n`. -/
theorem norm_concentration_and_mean_square : norm_concentration_and_mean_square_contract_type :=
  NumStability.HDP.Vector.NormConcentration.shellProbability_and_squaredNormMean

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen Remark 3.1.2 signature. -/
theorem norm_concentration_and_mean_square_contract :
    norm_concentration_and_mean_square_contract_type :=
  norm_concentration_and_mean_square


end NumStability.HDP.Contract
