import ComputationalMathematics.Source.MeasureConcentration.GaussianSpace.GaussianLinearAndNormExamples.Signature
import ComputationalMathematics.HDP.Metric.Lipschitz.Norm
import ComputationalMathematics.HDP.Vector.GaussianLinearGauge
import ComputationalMathematics.HDP.Vector.GaussianNormCentering

/-!
# Gaussian concentration for linear functionals and the Euclidean norm: proof

Linear functionals are handled by their normal image law (`linear_image_gauge`), the norm
by the centered bound `standardGaussianNorm_centered_gauge_bound`. The optimal Lipschitz
constants are the operator norm and, for the Euclidean norm, `1` in positive dimension; in
dimension zero the centered norm vanishes. The constant is the larger of `2` and the
constant of the norm bound.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace NumStability.HDP.Contract
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian
open NumStability.HDP.Vector.Gaussian

/-- Concentration of linear functionals and of the norm of a standard Gaussian vector. -/
theorem gaussian_linear_and_norm_examples :
    gaussianLinearAndNormExamplesStatement.{u} := by
  obtain ⟨B, hB, hNorm⟩ := standardGaussianNorm_centered_gauge_bound.{u}
  refine ⟨max (2 : ℝ) B, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro n Ω _ P _ X hMeas hX
  constructor
  · intro f
    dsimp only
    let T := f.toContinuousLinearMap
    have hleast := clm_isLeast_nonnegativeAdmissible T
    have hL : gaussianSpecialCasesLipschitzNorm
        (f : EuclideanSpace ℝ (Fin n) → ℝ) = ‖T‖ :=
      clm_sInf_nonnegativeAdmissible T
    obtain ⟨hInt, hMean, hGauge⟩ := linear_image_gauge P X hMeas hX f
    refine ⟨⟨‖T‖, hleast.1⟩, hInt, hMean, hL, ?_⟩
    refine hGauge.trans (ENNReal.ofReal_mono ?_)
    rw [hL]
    exact mul_le_mul_of_nonneg_right (le_max_left (2 : ℝ) B) (norm_nonneg T)
  · dsimp only
    have hleast := euclideanNorm_isLeast_nonnegativeAdmissible n
    have hL : gaussianSpecialCasesLipschitzNorm
        (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖) = (if n = 0 then 0 else 1) :=
      hleast.csInf_eq
    obtain ⟨hInt, hGauge⟩ := hNorm n Ω P X hMeas hX
    refine ⟨⟨_, hleast.1⟩, hInt, hL, ?_⟩
    by_cases hn : n = 0
    · subst n
      have hz : ∀ ω, gaussianSpecialCasesVector X ω = 0 :=
        fun _ => Subsingleton.elim _ _
      have hzero :
          (fun ω => ‖gaussianSpecialCasesVector X ω‖ -
            ∫ z, ‖gaussianSpecialCasesVector X z‖ ∂P) = (fun _ : Ω => (0 : ℝ)) := by
        funext ω
        simp only [hz, norm_zero, integral_zero, sub_zero]
      change PsiTwoGauge P (fun ω => ‖gaussianSpecialCasesVector X ω‖ -
        ∫ z, ‖gaussianSpecialCasesVector X z‖ ∂P) ≤ _
      rw [hzero, psiTwoGauge_zero]
      exact bot_le
    · rw [hL, ite_eq_right hn, mul_one]
      exact hGauge.trans (ENNReal.ofReal_mono (le_max_right (2 : ℝ) B))

end NumStability.HDP.Contract
