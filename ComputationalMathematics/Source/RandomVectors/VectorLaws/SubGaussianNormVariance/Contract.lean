import ComputationalMathematics.HDP.Vector.NormVariance
import ComputationalMathematics.Source.RandomVectors.VectorLaws.SubGaussianNormVariance.Signature

/-! contract for. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- the variance of the Euclidean norm is
bounded by `C K⁴` for one universal positive constant `C`. -/
theorem sub_gaussian_norm_variance : sub_gaussian_norm_variance_contract_type := by
  rcases NumStability.HDP.Vector.NormVariance.varianceEuclideanNorm_le with
    ⟨C, hC, hBound⟩
  exact ⟨C, lt_of_lt_of_le zero_lt_one hC, hBound⟩

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen signature. -/
theorem sub_gaussian_norm_variance_contract :
    sub_gaussian_norm_variance_contract_type :=
  sub_gaussian_norm_variance


end NumStability.HDP.Contract
