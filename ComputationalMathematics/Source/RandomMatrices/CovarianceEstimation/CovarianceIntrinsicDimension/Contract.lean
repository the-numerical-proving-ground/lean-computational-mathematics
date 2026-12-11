import ComputationalMathematics.Source.RandomMatrices.CovarianceEstimation.CovarianceIntrinsicDimension.Signature
import ComputationalMathematics.HDP.Matrix.CovarianceIntrinsicDimension

/-!
# Covariance estimation in terms of the intrinsic dimension: proof

The constants `C = 192` and `D = 147456` work. The case distinction `Σ = 0` in the definition of
`r` agrees with the plain quotient `tr Σ / ‖Σ‖`, so a zero second-moment matrix has intrinsic
dimension zero. The same constant `C` governs the intrinsic-dimension rate and its comparison
with the ambient rate, and the sample-size condition carries the factor `K²`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace NumStability.HDP.Contract.CovarianceIntrinsicDimension
open MeasureTheory ProbabilityTheory
open NumStability
open NumStability.HDP.Matrix
open CenteredRankOneVariance RankOneSamples
open scoped BigOperators Matrix.Norms.Elementwise

/-- The intrinsic-dimension bound on the expected covariance error and the sufficient sample
size. -/
theorem covariance_intrinsic_dimension : covarianceIntrinsicDimensionStatement.{u, v} := by
  refine ⟨192, 147456, by norm_num, by norm_num, ?_⟩
  intro n hn Ω _ P _ X hX h2 K hK hb m hm Ωs _ Q _ Xi hXi hind hid
  let S := meanOuter P X
  have hr : (if S = 0 then 0 else Matrix.trace S / realMatrixOperatorNorm S) =
      Matrix.trace S / realMatrixOperatorNorm S := by
    by_cases h : S = 0
    · simp [h]
    · simp [h]
  dsimp only [S, meanOuter, outer] at hr
  dsimp only
  rw [hr]
  obtain ⟨hd0, hdn, hi, he⟩ :=
    CovarianceIntrinsicDimension.expected_iid_secondMoment_error_le_intrinsic_192
      hn hm P Q X hX h2 K hK hb Xi hXi hind hid
  refine ⟨(CovarianceEstimation.population_moment_data P X hX h2).1,
    hi, hd0, hdn, ?_, ?_, ?_⟩
  · simpa only [mul_assoc] using! he
  · have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    simpa only [mul_assoc] using!
      (CovarianceIntrinsicDimension.covariance_rate_mono_dimension (K := K)
        (L := Real.log (n : ℝ)) (m := (m : ℝ))
        (R := realMatrixOperatorNorm (meanOuter P X)) hdn hlog (Nat.cast_nonneg m)
        (norm_nonneg (realMatrixContinuousLinearMap _)))
  · intro epsilon hepsilon hepsilon1 hsample
    exact (CovarianceIntrinsicDimension.expected_iid_secondMoment_error_le_intrinsic_epsilon
      hn hm P Q X hX h2 K hK hb Xi hXi hind hid
      epsilon hepsilon hepsilon1 hsample).2

end NumStability.HDP.Contract.CovarianceIntrinsicDimension
