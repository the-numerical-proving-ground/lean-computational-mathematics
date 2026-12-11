import ComputationalMathematics.Source.RandomMatrices.CovarianceEstimation.GeneralCovarianceSampleComplexity.Signature
import ComputationalMathematics.HDP.Matrix.CovarianceSampleComplexity

/-!
# A uniform sufficient sample size for covariance estimation: proof

The constant `D = 147456` works for every law of the vector and every independent sample with
that law. The factor `K²` and the uncentered second-moment matrices are kept; zero and singular
second-moment matrices are included, and integrability of the error is derived rather than
assumed.
-/
noncomputable section
universe u v
namespace NumStability.HDP.Contract.GeneralCovarianceSampleComplexity

/-- A sample size of order `K² n log n / ε²` suffices for expected relative error `ε`. -/
theorem contract : Statement.{u,v} := by
  refine ⟨147456, by norm_num, ?_⟩
  intro n hn Ω _ P _ X hX h2 K hK hb epsilon he he1 m hm hsample Ωs _ Q _ Xi hXi hind hid
  exact NumStability.HDP.Matrix.CovarianceSampleComplexity.expected_iid_secondMoment_error_le_epsilon
    hn hm P Q X hX h2 K hK hb Xi hXi hind hid epsilon he he1 hsample

end NumStability.HDP.Contract.GeneralCovarianceSampleComplexity
