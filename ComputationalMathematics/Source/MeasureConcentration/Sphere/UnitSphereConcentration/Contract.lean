import ComputationalMathematics.Source.MeasureConcentration.Sphere.UnitSphereConcentration.Signature
import ComputationalMathematics.HDP.Metric.Sphere.CenteredTail

/-!
# Proof of concentration on the unit sphere

The general mean-centered ψ₂ bounds on spheres of arbitrary positive radius,
specialized to radius one, for the chord and the angular distance; the sum of the
two constants serves for both metrics.
-/
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
namespace NumStability.HDP.Contract.UnitSphereConcentration
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.LipschitzConstants

private lemma area_one (n : ℕ) : area n 1 zero_lt_one = unitArea n := by
  unfold area
  have he : (radiusScale (E := Euclidean n) 1 zero_lt_one :
      RadiusSphere (Euclidean n) 1 → RadiusSphere (Euclidean n) 1) = id := by
    funext x
    apply Subtype.ext
    change (1 : ℝ) • x.val = x.val
    simp only [one_smul]
  rw [he, Measure.map_id]

theorem contract : Statement.{u} := by
  obtain ⟨Cc, hCc, hc⟩ := CenteredTail.radius_mean_psiTwo_nonnegative
  obtain ⟨Ca, hCa, ha⟩ := CenteredTail.radius_angular_mean_psiTwo_nonnegative
  refine ⟨Cc + Ca, add_pos hCc hCa, ?_, ?_⟩
  · intro n hn Ω _ P _ X hX hLaw f hf
    have hLaw' : HasLaw X (area n 1 zero_lt_one) P := by rwa [area_one]
    obtain ⟨hi, hb⟩ := hc n hn 1 zero_lt_one Ω P X hX hLaw' f hf
    refine ⟨hi, hb.trans (ENNReal.ofReal_mono ?_)⟩
    simp only [mul_one]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCa.le)
      (sInf_nonnegativeAdmissible_nonneg f hf)
  · intro n hn Ω _ P _ X hX hLaw f S hf
    have hn0 : 0 < n := by omega
    have hLaw' : HasLaw X (area n 1 zero_lt_one) P := by rwa [area_one]
    obtain ⟨hi, hb⟩ := ha n hn0 1 zero_lt_one Ω P X hX hLaw' f hf
    refine ⟨hi, hb.trans (ENNReal.ofReal_mono ?_)⟩
    simp only [mul_one]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCc.le)
      (CenteredTail.angular_sInf_nonneg f hf)

end NumStability.HDP.Contract.UnitSphereConcentration
