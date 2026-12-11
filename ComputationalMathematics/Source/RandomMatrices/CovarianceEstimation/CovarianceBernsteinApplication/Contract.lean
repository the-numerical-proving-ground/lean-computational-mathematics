import ComputationalMathematics.Source.RandomMatrices.CovarianceEstimation.CovarianceBernsteinApplication.Signature
import ComputationalMathematics.HDP.Matrix.CovarianceBernsteinApplication

/-!
# Expected covariance error from a bounded centered increment: proof

The constant `C = 96` works for every almost-sure bound `M` on the centered rank-one matrix.
The moments, the centering, symmetry, independence and identical distribution of the summands
`Xᵢ Xᵢᵀ - Σ`, and the variance scaling are derived from the vector data, by the matrix Bernstein
inequality in expectation. The cases `M = 0`, zero variance and singular second-moment matrices
are included.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace NumStability.HDP.Contract

/-- The expected covariance error bound, with the explicit matrix variance and the
normalization `m⁻¹` of the sample second-moment matrix. -/
theorem covariance_bernstein_application : covarianceBernsteinApplicationStatement.{u,v} := by
  refine ⟨96, by norm_num, ?_⟩
  intro n hn Ω _ P _ X hX h2 A Sigma Zpop M hb m hm Ωs _ Q _ Xi hXi hind hid
  exact NumStability.HDP.Matrix.CovarianceBernsteinApplication.expected_iid_covariance_error_of_centered_bound
    hn hm P Q X hX h2 Xi hXi hind hid hb

end NumStability.HDP.Contract
