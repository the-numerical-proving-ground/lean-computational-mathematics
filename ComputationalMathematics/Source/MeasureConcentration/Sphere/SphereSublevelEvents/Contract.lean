import ComputationalMathematics.Source.MeasureConcentration.Sphere.SphereSublevelEvents.Signature
import ComputationalMathematics.Source.MeasureConcentration.Sphere.SphereSublevelCoordinateDistance.Equivalence
import ComputationalMathematics.Source.MeasureConcentration.Sphere.SphereSublevelInvariantLaw.Equivalence

/-!
# Proof of the sublevel neighborhood bound, and transfer to random points

A function with optimal Lipschitz constant one is 1-Lipschitz, so the closed
`t`-neighborhood of `{f ≤ M}` lies in `{f ≤ M + t}`. The sphere is compact, so this
neighborhood is the closed thickening of a compact set and hence measurable.
`arbitrary_realization` transfers the bound to every random point whose normalized
coordinates have an orthogonally invariant law, using that such a law is the
normalized area.
-/

noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Metric NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.LipschitzConstants

namespace NumStability.HDP.Contract.SphereSublevelEvents

open SphereSublevelCoordinateDistance

/-- The sphere of radius `√n` in `ℝⁿ`. -/
private abbrev Point (n : ℕ) := RadiusSphere (Euclidean n) (Real.sqrt n)

private theorem lipschitzWith_one (n : ℕ) (f : Point n → ℝ)
    (hne : (Admissible n f).Nonempty) (hopt : sInf (Admissible n f) = 1) :
    LipschitzWith 1 f := by
  rw [admissible_eq] at hne hopt
  have hmem := sInf_mem_nonnegativeAdmissible f hne
  rw [hopt] at hmem
  exact (mem_nonnegativeAdmissible_iff_lipschitzWith f 1 zero_le_one).mp hmem

theorem contract : canonicalEventsStatement := by
  intro n hn f hne hopt M
  dsimp only
  intro _ _ t ht
  have hLip := lipschitzWith_one n f hne hopt
  have hsphere : IsCompact {x : Euclidean n | ‖x‖ = Real.sqrt n} := by
    simpa only [Metric.sphere, dist_zero_right] using
      isCompact_sphere (0 : Euclidean n) (Real.sqrt n)
  let : CompactSpace (Point n) := isCompact_iff_compactSpace.mp hsphere
  have hA : IsClosed {x : Point n | f x ≤ M} := isClosed_le hLip.continuous continuous_const
  have hsub : Neighborhood n {x | f x ≤ M} t ⊆ {x | f x ≤ M + t} := by
    rw [neighborhood_eq]
    exact closedRadiusNeighborhood_sublevel_subset_of_one_lipschitz hLip M t
  refine ⟨?_, hsub, measure_mono hsub⟩
  rw [neighborhood_eq, closedRadiusNeighborhood_eq_cthickening_of_isCompact hA.isCompact ht]
  exact Metric.isClosed_cthickening.measurableSet

/-- The bound on the sphere transfers to every random point with orthogonally
invariant normalized coordinates, in the coordinate formulation. -/
theorem arbitrary_realization (h : canonicalEventsStatement) : SphereSublevelCoordinateDistance.Statement.{u} := by
  intro n hn Ω _ μ _ X hX hInv f hne hopt M hlow hhigh t ht
  have hLip := lipschitzWith_one n f hne hopt
  have hLaw : HasLaw X (sqrtDimensionArea n hn) μ := by
    exact (SphereSublevelInvariantLaw.invariant_iff_hasLaw_sqrtDimensionArea n hn μ X hX).mp hInv
  have transport (A : Set (Point n)) (hA : MeasurableSet A) :
      μ (X ⁻¹' A) = sqrtDimensionArea n hn A := by
    rw [← hLaw.map_eq, Measure.map_apply hX hA]
  have hlowSet : MeasurableSet {x : Point n | f x ≤ M} :=
    (isClosed_le hLip.continuous continuous_const).measurableSet
  have hhighSet : MeasurableSet {x : Point n | M ≤ f x} :=
    (isClosed_le continuous_const hLip.continuous).measurableSet
  have hlargeSet : MeasurableSet {x : Point n | f x ≤ M + t} :=
    (isClosed_le hLip.continuous continuous_const).measurableSet
  change 1 / 2 ≤ μ (X ⁻¹' {x | f x ≤ M}) at hlow
  change 1 / 2 ≤ μ (X ⁻¹' {x | M ≤ f x}) at hhigh
  rw [transport _ hlowSet] at hlow
  rw [transport _ hhighSet] at hhigh
  obtain ⟨hB, _, hbound⟩ := h n hn f hne hopt M hlow hhigh t ht
  change μ (X ⁻¹' Neighborhood n {x | f x ≤ M} t) ≤ μ (X ⁻¹' {x | f x ≤ M + t})
  rw [transport _ hB, transport _ hlargeSet]
  exact hbound

end NumStability.HDP.Contract.SphereSublevelEvents
