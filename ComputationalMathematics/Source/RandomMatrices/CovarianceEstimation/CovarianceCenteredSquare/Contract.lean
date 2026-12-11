import ComputationalMathematics.Source.RandomMatrices.CovarianceEstimation.CovarianceCenteredSquare.Signature
import ComputationalMathematics.HDP.Matrix.CovarianceMomentSteps

/-!
# Second moment of the centered rank-one matrix: proof

The almost-sure bound on `‖X‖` gives `‖X‖² ≤ K² tr Σ` and with it all matrix integrability. The
centering identity accounts for both noncommuting cross terms `A Σ` and `Σ A`; no centering of
the vector, commutation, invertibility or positivity of `‖Σ‖` is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace NumStability.HDP.Contract
open NumStability.HDP.Matrix
open CenteredRankOneVariance CovarianceMomentSteps

/-- The centered square identity and its positive semidefinite comparisons, together with the
finite moments that the expectations require. -/
theorem covariance_centered_square : covarianceCenteredSquareStatement.{u} := by
  intro n _ Ω _ P _ X hm h2 K hK hb
  have hbsq := CovarianceEstimation.population_bound_to_trace_square P X hm h2 K hK hb
  obtain ⟨hAi, hA2i, _⟩ := outer_square_integral_order_of_bound P X hm hbsq
  obtain ⟨hZi, hid, hord, hV⟩ := centered_square_identity_and_order_of_bound P X hm hbsq
  refine ⟨hAi, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [pow_two] using! hA2i
  · simpa only [pow_two] using! hZi
  · simpa only [pow_two, varianceOuter, meanOuter] using! hid
  · simpa only [pow_two] using! hord
  · simpa only [pow_two, varianceOuter, meanOuter] using! hV

end NumStability.HDP.Contract
