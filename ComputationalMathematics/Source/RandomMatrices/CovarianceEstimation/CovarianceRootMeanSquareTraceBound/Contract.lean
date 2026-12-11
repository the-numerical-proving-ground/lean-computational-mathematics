import ComputationalMathematics.Source.RandomMatrices.CovarianceEstimation.CovarianceRootMeanSquareTraceBound.Signature
import ComputationalMathematics.HDP.Matrix.CovarianceEstimation

/-!
# Trace form of the root-mean-square boundedness condition: proof

The almost-sure bound on `‖X‖` and the finite second moment give integrability of `X Xᵀ`, the
trace identity `tr E[X Xᵀ] = E‖X‖²`, and the almost-sure bound `‖X‖² ≤ K² tr Σ` with the same
constant `K`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace NumStability.HDP.Contract

/-- `tr Σ = E‖X‖²` and `‖X‖² ≤ K² tr Σ` almost surely, for a vector with finite second
moment. -/
theorem covariance_root_mean_square_trace_bound : covarianceRootMeanSquareTraceBoundStatement.{u} := by
  intro n _ Ω _ P _ X hm h2 K hK hb
  obtain ⟨hi, _, htrace, _, _⟩ :=
    NumStability.HDP.Matrix.CovarianceEstimation.population_moment_data P X hm h2
  exact ⟨hi, htrace,
    NumStability.HDP.Matrix.CovarianceEstimation.population_bound_to_trace_square P X hm h2 K hK hb⟩

end NumStability.HDP.Contract
