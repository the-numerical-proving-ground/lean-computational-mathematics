import ComputationalMathematics.Source.RandomMatrices.CovarianceEstimation.RankOneSquareOrder.Signature
import ComputationalMathematics.HDP.Matrix.CovarianceMomentSteps

/-!
# Square of a rank-one matrix and its order bound: proof

The identity `(x xᵀ)² = ‖x‖² x xᵀ` holds for every vector `x`. The almost-sure bound
`‖X‖² ≤ K² tr Σ` gives the positive semidefinite comparisons with the factor `K² tr Σ`.
Integrability and the trace identity are derived, including zero and singular `Σ`, without
centering the vector.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace NumStability.HDP.Contract
open NumStability.HDP.Matrix
open CovarianceMomentSteps

/-- The rank-one square identity and its positive semidefinite bound. -/
theorem rank_one_square_order : rankOneSquareOrderStatement.{u} := by
  intro n _ Ω _ P _ X hm h2 K hK hb
  obtain ⟨hAi, _, htrace, _, _⟩ := CovarianceEstimation.population_moment_data P X hm h2
  have hbsq := CovarianceEstimation.population_bound_to_trace_square P X hm h2 K hK hb
  refine ⟨hAi, htrace, ?_, ?_, ?_⟩
  · intro ω
    exact RankOneMoments.square_outer (X ω)
  · filter_upwards [hbsq] with ω hω
    exact (outer_square_order (X ω) hω).1
  · filter_upwards [hbsq] with ω hω
    simpa only [pow_two] using! (outer_square_order (X ω) hω).2

end NumStability.HDP.Contract
