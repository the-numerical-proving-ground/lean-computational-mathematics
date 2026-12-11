import ComputationalMathematics.Source.MeasureConcentration.GaussianSpace.GaussianConcentration.Signature
import ComputationalMathematics.HDP.Vector.GaussianLipschitz
import ComputationalMathematics.HDP.Scalar.SubGaussian.Law

/-!
# Gaussian concentration: proof

The dimension-free bound for the standard Gaussian measure,
`NumStability.HDP.Vector.GaussianLipschitz.gaussian_lipschitz_mean_psiTwo`, is transferred
to every measurable random vector with that law; the mean of `f(X)` equals the Gaussian
mean of `f`. The optimal Lipschitz constant is attained, and a finite `ψ₂` norm gives
sub-Gaussianity.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace NumStability.HDP.Contract.GaussianConcentration
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian

/-- Gaussian concentration for Lipschitz functions of a standard Gaussian vector. -/
theorem gaussian_concentration :
    gaussianConcentrationStatement.{u} := by
  obtain ⟨C, hC, hbound⟩ :=
    NumStability.HDP.Vector.GaussianLipschitz.gaussian_lipschitz_mean_psiTwo
  refine ⟨C, hC, ?_⟩
  intro n Ω _ P _ X hX hLaw f hf
  dsimp only
  let L : ℝ≥0 := ⟨sInf (nonnegativeAdmissible f),
    sInf_nonnegativeAdmissible_nonneg f hf⟩
  have hfL : LipschitzWith L f := lipschitzWith_sInf_nonnegativeAdmissible f hf
  have hMeas : Measurable f := hfL.continuous.measurable
  obtain ⟨hIntCanonical, hGaugeCanonical⟩ := hbound n f L hfL
  have hInt : Integrable (fun ω => f (X ω)) P :=
    (hLaw.measurePreserving hX).integrable_comp_of_integrable hIntCanonical
  have hmean : (∫ ω, f (X ω) ∂P) =
      ∫ x, f x ∂NumStability.standardGaussianEuclideanMeasure n :=
    hLaw.integral_comp hMeas.aestronglyMeasurable
  have hcenter : Measurable (fun x : Euclidean n =>
      f x - ∫ y, f y ∂NumStability.standardGaussianEuclideanMeasure n) :=
    hMeas.sub measurable_const
  have htransport := psiTwoNorm_comp_hasLaw hX hLaw hcenter
  have hGauge : PsiTwoNorm P (fun ω => f (X ω) - ∫ z, f (X z) ∂P) ≤
      ENNReal.ofReal (C * optimalLipschitzNorm f) := by
    rw [hmean, htransport]
    exact hGaugeCanonical
  have hZmeas : Measurable (fun ω => f (X ω) - ∫ z, f (X z) ∂P) :=
    (hMeas.comp hX).sub measurable_const
  have hSub : IsSubGaussian P (fun ω => f (X ω) - ∫ z, f (X z) ∂P) :=
    ⟨hZmeas, psiTwoGauge_finite_iff.mp (hGauge.trans_lt (by simp))⟩
  exact ⟨hInt, hSub, hGauge⟩

end NumStability.HDP.Contract.GaussianConcentration
