import ComputationalMathematics.HDP.Metric.Sphere.GeodesicConcentration
import ComputationalMathematics.Source.MeasureConcentration.Sphere.SphericalConcentration.Signature

/-!
# Proof of concentration on the sphere for two metrics

The general mean-centered ψ₂ bounds for the chord and the angular distance, with
the larger of their two constants serving for both metrics.
-/

noncomputable section
namespace NumStability.HDP.Contract
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.Sphere.Geodesic
open NumStability.HDP.Metric.Concentration
open NumStability.HDP.Scalar.SubGaussian

/-- Concentration on the sphere of radius `√n` for the chord and the angular distance
with a common constant, the maximum of the two constants of the general bounds. -/
theorem spherical_concentration : sphericalConcentrationStatement := by
  obtain ⟨Ce,hCe,he⟩ := Concentration.sphere_mean_psiTwo_sInf_all_realizations
  obtain ⟨Cg,hCg,hg⟩ := Concentration.sphere_angular_mean_psiTwo_sInf_all_realizations
  refine ⟨max Ce Cg,lt_of_lt_of_le hCe (le_max_left _ _),?_⟩
  intro n hn Ω _ P _ X hX hLaw
  let := Concentration.radiusSphere_nontrivial n hn (Real.sqrt n)
    (RadialScaling.sqrt_dimension_pos hn)
  constructor
  · intro f hf
    obtain ⟨hi,hb⟩ := he n hn Ω P X hX hLaw f hf
    refine ⟨hi,hb.trans (ENNReal.ofReal_mono ?_)⟩
    exact mul_le_mul_of_nonneg_right (le_max_left Ce Cg)
      (le_csInf hf (fun L hL => realLipschitzConstant_nonneg hL))
  · intro f hf
    obtain ⟨hi,hb⟩ := hg n hn Ω P X hX hLaw f hf
    refine ⟨hi,hb.trans (ENNReal.ofReal_mono ?_)⟩
    exact mul_le_mul_of_nonneg_right (le_max_right Ce Cg)
      (le_csInf hf (fun L hL => angularLipschitzConstants_nonneg
        (RadialScaling.sqrt_dimension_pos hn) hL))
end NumStability.HDP.Contract
