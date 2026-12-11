import ComputationalMathematics.MeasureTheory.Function.L2CFCRealInvariance
import ComputationalMathematics.Geometry.Manifold.RiemannianL2Heat

/-!
# The actual Riemannian semigroup on real L2

Actual complexification and actual continuous functional calculus preserve
the included real subspace. The resulting real restriction is constructed
on the existing real L2 space of the same normalized metric volume. Exact
inclusion intertwining derives identity and semigroup laws, and the actual
complex contraction and joint continuity give the real versions. No real
invariance, heat, pointwise Markov or concentration profile is supplied.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set MeasureTheory
open scoped Topology ContDiff ENNReal Manifold NNReal
namespace NumStability.Geometry.Manifold.RiemannianRealHeat
open RiemannianVolumeGluing RiemannianResolvent RiemannianComplexResolvent RiemannianL2Heat
open NumStability.MeasureTheory.Function
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩


set_option backward.isDefEq.respectTransparency false in
/-- Actual generator real invariance is proved by actual complexification;
the genuine CFC then preserves it. -/
theorem complexMetricHeat_preservesReal (t : ℝ) :
    L2CFCRealInvariance.PreservesReal (normalizedChartVolume g e) (complexMetricHeat g e t) :=
  L2CFCRealInvariance.heat_preservesReal (normalizedChartVolume g e)
    (complexMetricResolvent g e) (complexMetricResolvent_isPositive g e)
    (L2CFCRealInvariance.complexification_preservesReal (normalizedChartVolume g e)
      (metricResolvent g e)) t

/-- The actual real restriction of the actual geometric semigroup. -/
def realMetricHeat (t : ℝ) : Lp ℝ 2 (normalizedChartVolume g e) →L[ℝ]
    Lp ℝ 2 (normalizedChartVolume g e) :=
  L2CFCRealInvariance.realRestriction (normalizedChartVolume g e) (complexMetricHeat g e t)

/-- The constructed real restriction satisfies the exact actual inclusion identity. -/
theorem ofReal_realMetricHeat (t : ℝ) (u : Lp ℝ 2 (normalizedChartVolume g e)) :
    L2ComplexCoordinates.ofReal (normalizedChartVolume g e) (realMetricHeat g e t u) =
      complexMetricHeat g e t (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) u) :=
  L2CFCRealInvariance.ofReal_realRestriction (normalizedChartVolume g e)
    (complexMetricHeat g e t) (complexMetricHeat_preservesReal g e t) u

omit [FiniteDimensional ℝ E] [T2Space M] [Nonempty M] [BorelSpace M] in
private theorem realInclusion_injective :
    Function.Injective (L2ComplexCoordinates.ofReal (normalizedChartVolume g e)) := by
  intro u v h
  have hp := congrArg (L2ComplexCoordinates.realPart (normalizedChartVolume g e)) h
  simpa only [L2ComplexCoordinates.realPart_ofReal] using hp

set_option backward.isDefEq.respectTransparency false in
/-- The actual real restriction is identity at time zero. -/
theorem realMetricHeat_zero : realMetricHeat g e 0 = 1 := by
  ext1 u
  apply realInclusion_injective g e
  change L2ComplexCoordinates.ofReal (normalizedChartVolume g e) (realMetricHeat g e 0 u) =
    L2ComplexCoordinates.ofReal (normalizedChartVolume g e) u
  rw [ofReal_realMetricHeat, complexMetricHeat_zero]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Exact inclusion intertwining derives the genuine real semigroup law. -/
theorem realMetricHeat_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    realMetricHeat g e (s + t) = realMetricHeat g e s * realMetricHeat g e t := by
  ext1 u
  apply realInclusion_injective g e
  change L2ComplexCoordinates.ofReal (normalizedChartVolume g e) (realMetricHeat g e (s + t) u) =
    L2ComplexCoordinates.ofReal (normalizedChartVolume g e) (realMetricHeat g e s (realMetricHeat g e t u))
  calc
    _ = complexMetricHeat g e (s + t)
      (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) u) := ofReal_realMetricHeat g e _ u
    _ = complexMetricHeat g e s (complexMetricHeat g e t
      (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) u)) := by
        rw [complexMetricHeat_add g e hs ht]
        rfl
    _ = complexMetricHeat g e s (L2ComplexCoordinates.ofReal (normalizedChartVolume g e)
      (realMetricHeat g e t u)) := congrArg (complexMetricHeat g e s) (ofReal_realMetricHeat g e t u).symm
    _ = _ := (ofReal_realMetricHeat g e s (realMetricHeat g e t u)).symm

/-- The actual real operator norm is at most one at nonnegative time. -/
theorem realMetricHeat_opNorm_le_one {t : ℝ} (ht : 0 ≤ t) : ‖realMetricHeat g e t‖ ≤ 1 :=
  (L2CFCRealInvariance.norm_realRestriction_le (normalizedChartVolume g e)
    (complexMetricHeat g e t)).trans (complexMetricHeat_opNorm_le_one g e ht)

/-- The real flow contracts in the unchanged actual real L2 norm. -/
theorem realMetricHeat_norm_le {t : ℝ} (ht : 0 ≤ t) (u : Lp ℝ 2 (normalizedChartVolume g e)) :
    ‖realMetricHeat g e t u‖ ≤ ‖u‖ := by
  calc
    _ ≤ ‖realMetricHeat g e t‖ * ‖u‖ := (realMetricHeat g e t).le_opNorm u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right (realMetricHeat_opNorm_le_one g e ht) (norm_nonneg u)
    _ = ‖u‖ := one_mul _

set_option backward.isDefEq.respectTransparency false in
/-- The actual real restriction has jointly continuous nonnegative-time action. -/
theorem realMetricHeat_jointContinuous :
    Continuous (fun p : ℝ≥0 × Lp ℝ 2 (normalizedChartVolume g e) => realMetricHeat g e p.1 p.2) := by
  have hc : Continuous (fun p : ℝ≥0 × Lp ℝ 2 (normalizedChartVolume g e) =>
      complexMetricHeat g e p.1 (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) p.2)) :=
    (complexMetricHeat_jointContinuous g e).comp
      (f := fun p : ℝ≥0 × Lp ℝ 2 (normalizedChartVolume g e) =>
        (p.1, L2ComplexCoordinates.ofReal (normalizedChartVolume g e) p.2))
      (continuous_fst.prodMk ((L2ComplexCoordinates.ofReal (normalizedChartVolume g e)).continuous.comp continuous_snd))
  exact (L2ComplexCoordinates.realPart (normalizedChartVolume g e)).continuous.comp hc

/-- Every actual real L2 vector has a strongly continuous actual real heat orbit. -/
theorem realMetricHeat_stronglyContinuous (u : Lp ℝ 2 (normalizedChartVolume g e)) :
    Continuous (fun t : ℝ≥0 => realMetricHeat g e t u) :=
  (realMetricHeat_jointContinuous g e).comp (f := fun t : ℝ≥0 => (t, u))
    (continuous_id.prodMk (continuous_const (y := u)))

end NumStability.Geometry.Manifold.RiemannianRealHeat
