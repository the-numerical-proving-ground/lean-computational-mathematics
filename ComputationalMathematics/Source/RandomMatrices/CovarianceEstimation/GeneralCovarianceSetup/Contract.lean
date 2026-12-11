import ComputationalMathematics.Source.RandomMatrices.CovarianceEstimation.GeneralCovarianceSetup.Signature
import ComputationalMathematics.HDP.Matrix.CovarianceSetup

/-!
# Population and sample second-moment matrices: proof

A finite second moment makes the vector, its rank-one matrix and the centered rank-one matrix
integrable and gives their coordinate identities. The identification with the covariance
matrix is conditional on zero mean; the formula for the sample matrix is a pointwise identity
for arbitrary vectors, with normalization `1/m` for `m ≥ 1`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace NumStability.HDP.Contract

/-- The uncentered population and sample second-moment matrices, and their agreement with the
covariance matrix under zero mean. -/
theorem general_covariance_setup : generalCovarianceSetupStatement.{u} := by
  intro n _ Ω _ P _ X hm h2
  obtain ⟨hXi, hOuter, hCentered, hEntries, hZero, hSample⟩ :=
    NumStability.HDP.Matrix.CovarianceSetup.covariance_setup_data P X hm h2
  refine ⟨hXi, hOuter, hCentered, hEntries, hZero, ?_⟩
  intro m _ observations
  exact hSample m observations

end NumStability.HDP.Contract
