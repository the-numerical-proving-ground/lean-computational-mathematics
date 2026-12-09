import ComputationalMathematics.HDP.Vector.NormConcentration
import ComputationalMathematics.Source.RandomVectors.VectorLaws.SubGaussianNormCenteredGauge.Signature

/-! contract for. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- the expected Euclidean norm is within
`C K²` of `√n` for one universal positive constant `C`. -/
theorem sub_gaussian_norm_centered_gauge : sub_gaussian_norm_centered_gauge_contract_type := by
  rcases
      NumStability.HDP.Vector.NormConcentration.expectationEuclideanNorm_abs_sub_sqrt_le with
    ⟨C, hC, hBound⟩
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC, ?_⟩
  intro n _ Ω _ μ _ X hMeas hFinite hSecond hIndep
  have h := hBound X hMeas hFinite hSecond hIndep
  rcases abs_le.mp h with ⟨hLower, hUpper⟩
  constructor <;> linarith

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen signature. -/
theorem sub_gaussian_norm_centered_gauge_contract :
    sub_gaussian_norm_centered_gauge_contract_type :=
  sub_gaussian_norm_centered_gauge


end NumStability.HDP.Contract
