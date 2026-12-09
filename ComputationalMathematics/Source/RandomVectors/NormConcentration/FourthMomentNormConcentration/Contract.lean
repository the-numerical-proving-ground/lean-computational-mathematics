import ComputationalMathematics.HDP.Vector.NormFourthMoment
import ComputationalMathematics.Source.RandomVectors.NormConcentration.FourthMomentNormConcentration.Signature

/-! contract for. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- independent coordinates with unit second
moments and fourth moments at most `K⁴` satisfy `Var ‖X‖₂ ≤ C K⁴`. -/
theorem fourth_moment_norm_concentration : fourth_moment_norm_concentration_contract_type := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro n _ Ω _ μ _ X K hMeas hFourthInt hSecond hFourth hIndep
  simpa using
    NumStability.HDP.Vector.NormFourthMoment.varianceEuclideanNorm_le_fourthMoment
      X K hMeas hFourthInt hSecond hFourth hIndep

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen signature. -/
theorem fourth_moment_norm_concentration_contract :
    fourth_moment_norm_concentration_contract_type :=
  fourth_moment_norm_concentration


end NumStability.HDP.Contract
