import ComputationalMathematics.Source.Probability.SubGaussianBounds.AsymmetricTwoPointCounterexample.Signature
import ComputationalMathematics.HDP.Scalar.SubGaussian

/-! Stable source contract for. -/

noncomputable section

namespace NumStability.HDP.Contract

/-! an explicit asymmetric two-point law for which centering
strictly increases the exact finite-law `ψ₂` gauge. -/
theorem asymmetric_two_point_counterexample_exact : asymmetric_two_point_counterexample_contract_type :=
  asymmetric_two_point_mgf_counterexample

theorem asymmetric_two_point_counterexample_contract : asymmetric_two_point_counterexample_contract_type := by
  exact asymmetric_two_point_counterexample_exact

end NumStability.HDP.Contract
