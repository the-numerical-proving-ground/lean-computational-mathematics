import ComputationalMathematics.HDP.Vector.NormExpectation
import ComputationalMathematics.Source.RandomVectors.VectorLaws.SubGaussianNormExpectation.Signature

/-! contract for. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- for a dimension-uniform coordinate
`ψ₂` scale, the expectation error can be replaced by a quantity vanishing as
`n → ∞`; the wrapper records the explicit `C K⁴ / √n` rate. -/
theorem sub_gaussian_norm_expectation : sub_gaussian_norm_expectation_contract_type := by
  rcases
      NumStability.HDP.Vector.NormConcentration.expectationEuclideanNorm_sqrt_sub_le_div_sqrt with
    ⟨C, hC, hBound⟩
  exact ⟨C, lt_of_lt_of_le zero_lt_one hC, hBound⟩

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen signature. -/
theorem sub_gaussian_norm_expectation_contract :
    sub_gaussian_norm_expectation_contract_type :=
  sub_gaussian_norm_expectation


end NumStability.HDP.Contract
