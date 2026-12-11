import ComputationalMathematics.Source.MeasureConcentration.Sphere.UnitSphereTailBound.Signature
import ComputationalMathematics.HDP.Metric.Sphere.CenteredTail

/-!
# Proof of the tail bound on the unit sphere

The general closed-tail, ψ₂ and zero-scale results on spheres of positive radius,
specialized to radius one. The angular Lipschitz constants defined here agree with
the general ones.
-/
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
namespace NumStability.HDP.Contract.UnitSphereTailBound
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

private lemma angular_constants_eq {n : ℕ} (f : RadiusSphere (Euclidean n) 1 → ℝ) :
    nonnegativeAngularAdmissible f = CenteredTail.nonnegativeAngularAdmissible f := by
  ext L
  simp only [nonnegativeAngularAdmissible, CenteredTail.nonnegativeAngularAdmissible,
    angularDistance, Geodesic.angularDistance, one_mul]

theorem contract : Statement.{u} := by
  obtain ⟨c, hc, _, ht⟩ := CenteredTail.sqrt_and_unit_mean_closed_tail
  obtain ⟨Cc, _, hci⟩ := CenteredTail.radius_mean_psiTwo_nonnegative
  obtain ⟨Ca, _, hai⟩ := CenteredTail.radius_angular_mean_psiTwo_nonnegative
  refine ⟨c, hc, ?_, ?_⟩
  · intro n hn Ω _ P _ X hX hLaw f hf
    have hLaw' : HasLaw X (area n 1 zero_lt_one) P := by rwa [area_one]
    refine ⟨(hci n hn 1 zero_lt_one Ω P X hX hLaw' f hf).1,
      (ht n hn Ω P X hX hLaw).1 f hf, ?_⟩
    intro hz
    constructor
    · simpa only [ite_eq_left le_rfl] using
        CenteredTail.radius_chord_zero_tail n hn 1 zero_lt_one Ω P X f hf hz 0
    · intro t hpos
      simpa only [ite_eq_right (not_le.mpr hpos)] using
        CenteredTail.radius_chord_zero_tail n hn 1 zero_lt_one Ω P X f hf hz t
  · intro n hn Ω _ P _ X hX hLaw f hf
    rw [angular_constants_eq] at hf ⊢
    have hn0 : 0 < n := by omega
    have hLaw' : HasLaw X (area n 1 zero_lt_one) P := by rwa [area_one]
    refine ⟨(hai n hn0 1 zero_lt_one Ω P X hX hLaw' f hf).1,
      (ht n hn0 Ω P X hX hLaw).2 hn f hf, ?_⟩
    intro hz
    constructor
    · simpa only [ite_eq_left le_rfl] using
        CenteredTail.radius_angular_zero_tail n hn 1 zero_lt_one Ω P X f hf hz 0
    · intro t hpos
      simpa only [ite_eq_right (not_le.mpr hpos)] using
        CenteredTail.radius_angular_zero_tail n hn 1 zero_lt_one Ω P X f hf hz t

end NumStability.HDP.Contract.UnitSphereTailBound
