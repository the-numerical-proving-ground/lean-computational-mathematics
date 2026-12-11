import ComputationalMathematics.Source.RandomMatrices.CovarianceEstimation.CovarianceVarianceProxy.Signature
import ComputationalMathematics.HDP.Matrix.CovarianceMomentSteps

/-!
# Matrix variance bound for covariance estimation: proof

The almost-sure bound on `‖X‖` gives all moments and the positive semidefinite bounds for the
population. Equality of the laws of the whole vectors gives the scaling `σ² = m ‖V‖` and its
bound by `K² m tr Σ ‖Σ‖` on arbitrary population and sample probability spaces. Neither
positivity of `‖Σ‖` nor invertibility is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace NumStability.HDP.Contract
open NumStability.HDP.Matrix
open CenteredRankOneVariance CovarianceMomentSteps

/-- The population variance bound together with the matrix variance of the independent
centered summands. -/
theorem covariance_variance_proxy : covarianceVarianceProxyStatement.{u,v} := by
  intro n _ Ω _ P _ X hm h2 K hK hb
  have hbsq := CovarianceEstimation.population_bound_to_trace_square P X hm h2 K hK hb
  obtain ⟨_, hAi, hA2i, hZi, _, _, _, _, _, hnorm⟩ :=
    centered_outer_variance_of_bound P X hm hbsq
  have hBorder := (outer_square_integral_order_of_bound P X hm hbsq).2.2
  refine ⟨hAi, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [pow_two] using! hA2i
  · simpa only [pow_two] using! hZi
  · simpa only [pow_two] using! hBorder
  · simpa only [pow_two, varianceOuter, meanOuter] using! hnorm
  · intro m _ Ωs _ Q _ Xi _ _ hid
    obtain ⟨_, _, hXiInt, heq, hle⟩ :=
      variance_proxy_of_population_bound P Q X Xi hm h2 hid K hK hb
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simpa only [pow_two] using! hXiInt i
    · simpa only [pow_two, varianceOuter, meanOuter] using! heq
    · simpa only [pow_two, varianceOuter, meanOuter] using! hle

end NumStability.HDP.Contract
