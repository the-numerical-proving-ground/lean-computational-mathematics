import ComputationalMathematics.Source.RandomMatrices.CovarianceEstimation.GeneralCovarianceEstimation.Signature
import ComputationalMathematics.HDP.Matrix.CovarianceEstimation

/-!
# General covariance estimation for bounded vectors: proof

The constant `C = 192` works uniformly over all dimensions, laws and sample sizes `m ≥ 1`,
including zero and singular second-moment matrices.
-/
noncomputable section
universe u v
namespace NumStability.HDP.Contract

/-- The bound on the expected operator-norm error of the sample second-moment matrix. -/
theorem general_covariance_estimation :
    generalCovarianceEstimationStatement.{u, v} := by
  refine ⟨192, by norm_num, ?_⟩
  intro n hn Ω _ P _ X hX h2 K hK hb m hm Ωs _ Q _ Xi hXi hind hid
  exact NumStability.HDP.Matrix.CovarianceEstimation.expected_iid_secondMoment_error_le_192
    hn hm P Q X hX h2 K hK hb Xi hXi hind hid

end NumStability.HDP.Contract
