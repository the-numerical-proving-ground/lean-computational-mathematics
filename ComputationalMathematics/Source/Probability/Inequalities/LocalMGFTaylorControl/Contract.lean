import ComputationalMathematics.Source.Probability.Inequalities.LocalMGFTaylorControl.Exact.Signature
import ComputationalMathematics.Source.Probability.SubExponentialBounds.SubExponentialCharacterizations.Contract
import ComputationalMathematics.HDP.Scalar.MGFLocalTaylor
import ComputationalMathematics.HDP.Scalar.SubExponential

/-! Stable source contract for Remark 2.7.9. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- Remark 2.7.9: the local quadratic MGF approximation, its standard-normal
special case, the cited class characterizations, and the `Exp(1)` obstruction. -/
theorem local_mgf_taylor_control_exact :
    local_mgf_taylor_control_exact_contract_type := by
  refine ⟨?_, NumStability.HDP.Scalar.SubGaussian.standardNormalMGF,
    subgaussian_properties_envelope_equivalence, sub_exponential_characterizations_exact⟩
  refine ⟨?_, NumStability.HDP.exp_sq_half_local_taylor, ?_⟩
  · intro Ω _ μ _ X hX hBound _ _
    exact NumStability.HDP.bounded_mgf_local_taylor μ X hX hBound
  · intro lam hlam
    exact NumStability.HDP.Scalar.SubExponential.remark279_exp_mgf_not_integrable hlam

theorem local_mgf_taylor_control_contract :
    local_mgf_taylor_control_exact_contract_type :=
  local_mgf_taylor_control_exact

end NumStability.HDP.Contract
