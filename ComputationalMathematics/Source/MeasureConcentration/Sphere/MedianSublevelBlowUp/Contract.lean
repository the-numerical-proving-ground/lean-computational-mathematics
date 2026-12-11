import ComputationalMathematics.Source.MeasureConcentration.Sphere.MedianSublevelBlowUp.Signature
import ComputationalMathematics.HDP.Metric.Sphere.LipschitzConcentration

/-!
# Proof of the blow-up of median sublevel sets

The sublevel set `{f ≤ M}` is closed, hence compact on the sphere, so its closed
`t`-neighborhood is measurable. Probabilities of measurable sets are transported
through the law of `X`, and the blow-up inequality for sets of at least half the area
gives the bound, for every positive dimension and every median.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace NumStability.HDP.Contract
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Metric
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.LipschitzConstants

theorem median_sublevel_blow_up :
    medianSublevelBlowUpStatement := by
  obtain ⟨c, hc, hB⟩ := Sphere.Concentration.sqrt_dimension_sphere_blowup
  refine ⟨c, hc, ?_⟩
  intro n hn Ω _ P _ X hX hLaw f hf _ M hM t ht
  obtain ⟨K, hLip⟩ := (nonnegativeAdmissible_nonempty_iff_lipschitzWith f).mp
    ((realAdmissible_nonempty_iff f).mp hf)
  let S := RadiusSphere (Euclidean n) (Real.sqrt n)
  have hcarr : IsCompact {x : Euclidean n | ‖x‖ = Real.sqrt n} := by
    simpa only [Metric.sphere, dist_zero_right] using
      isCompact_sphere (0 : Euclidean n) (Real.sqrt n)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hcarr
  have hA : IsClosed {x : S | f x ≤ M} := isClosed_le hLip.continuous continuous_const
  have transfer (A : Set S) (hA : MeasurableSet A) :
      P.real (X ⁻¹' A) = (sqrtDimensionArea n hn).real A := by
    unfold Measure.real
    rw [← hLaw.map_eq, Measure.map_apply hX hA]
  have hhalf : (1 / 2 : ℝ) ≤ (sqrtDimensionArea n hn).real {x | f x ≤ M} := by
    rw [← transfer _ hA.measurableSet]
    exact hM.1
  have hN : MeasurableSet (closedRadiusNeighborhood {x : S | f x ≤ M} t) := by
    rw [closedRadiusNeighborhood_eq_cthickening_of_isCompact hA.isCompact ht]
    exact Metric.isClosed_cthickening.measurableSet
  change 1 - 2 * Real.exp (-c * t ^ 2) ≤
    P.real (X ⁻¹' closedRadiusNeighborhood {x : S | f x ≤ M} t)
  rw [transfer _ hN]
  simpa only [neg_mul] using! hB n hn {x | f x ≤ M} hhalf t ht

end NumStability.HDP.Contract
