import ComputationalMathematics.Source.MeasureConcentration.Sphere.ScaledSphereTailBound.Signature
import ComputationalMathematics.HDP.Metric.Sphere.CenteredTail

/-!
# Proof of the tail bound on the sphere of radius √n

The positive-scale bound is the general closed-tail estimate for the chord and the
angular distance, integrability comes from the general ψ₂ estimate, and the
zero-scale case is the general zero-scale tail computation, all applied on the
sphere of radius `√n`.
-/
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
namespace NumStability.HDP.Contract.ScaledSphereTailBound
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.LipschitzConstants

theorem contract : Statement.{u} := by
  obtain ⟨c, hc, ht, _⟩ := CenteredTail.sqrt_and_unit_mean_closed_tail
  obtain ⟨Cc, _, hci⟩ := CenteredTail.radius_mean_psiTwo_nonnegative
  obtain ⟨Ca, _, hai⟩ := CenteredTail.radius_angular_mean_psiTwo_nonnegative
  refine ⟨c, hc, ?_⟩
  intro n hn Ω _ P _ X hX hLaw
  have hR := RadialScaling.sqrt_dimension_pos hn
  constructor
  · intro f hf
    refine ⟨(hci n hn (Real.sqrt n) hR Ω P X hX hLaw f hf).1,
      (ht n hn Ω P X hX hLaw).1 f hf, ?_⟩
    intro hz
    constructor
    · simpa only [ite_eq_left le_rfl] using
        CenteredTail.radius_chord_zero_tail n hn (Real.sqrt n) hR Ω P X f hf hz 0
    · intro t hpos
      simpa only [ite_eq_right (not_le.mpr hpos)] using
        CenteredTail.radius_chord_zero_tail n hn (Real.sqrt n) hR Ω P X f hf hz t
  · intro hn2 f hf
    refine ⟨(hai n hn (Real.sqrt n) hR Ω P X hX hLaw f hf).1,
      (ht n hn Ω P X hX hLaw).2 hn2 f hf, ?_⟩
    intro hz
    constructor
    · simpa only [ite_eq_left le_rfl] using
        CenteredTail.radius_angular_zero_tail n hn2 (Real.sqrt n) hR Ω P X f hf hz 0
    · intro t hpos
      simpa only [ite_eq_right (not_le.mpr hpos)] using
        CenteredTail.radius_angular_zero_tail n hn2 (Real.sqrt n) hR Ω P X f hf hz t

end NumStability.HDP.Contract.ScaledSphereTailBound
