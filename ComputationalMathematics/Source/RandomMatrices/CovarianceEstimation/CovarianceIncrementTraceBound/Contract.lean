import ComputationalMathematics.Source.RandomMatrices.CovarianceEstimation.CovarianceIncrementTraceBound.Signature
import ComputationalMathematics.HDP.Matrix.CovarianceIncrement

/-!
# Trace bounds for the centered covariance increment: proof

The almost-sure bound on `‖X‖` gives the finite second moment, the trace comparisons for the
positive semidefinite matrix `Σ`, and the chain of norm bounds with coefficient two. Equality
of the laws of the whole vectors `Xᵢ` and `X` transfers the almost-sure bound to every sample;
no centering of the vector or positivity of `‖Σ‖` is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace NumStability.HDP.Contract

/-- The chain of bounds for the centered increment `X Xᵀ - Σ` and both comparisons between
trace and operator norm. -/
theorem covariance_increment_trace_bound : covarianceIncrementTraceBoundStatement.{u,v} := by
  intro n _ Ω _ P _ X hm h2 K hK hb
  obtain ⟨hi, hp, ht, hl, hu, hscalar, hpop⟩ :=
    NumStability.HDP.Matrix.CovarianceIncrement.population_increment_chain P X hm h2 K hK hb
  refine ⟨hi, hp, ht, hl, hu, hscalar, hpop, ?_⟩
  intro m _ Ωs _ Q _ Xi _ _ hid
  exact NumStability.HDP.Matrix.CovarianceIncrement.sample_increment_bound P Q X Xi hm h2 hid K hK hb

end NumStability.HDP.Contract
