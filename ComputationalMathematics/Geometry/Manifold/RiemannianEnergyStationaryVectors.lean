import ComputationalMathematics.Geometry.Manifold.RiemannianCompletedGradient
import ComputationalMathematics.Geometry.Manifold.RiemannianRealHeat
import ComputationalMathematics.Analysis.InnerProductSpace.DirichletCFCFixedVector

/-!
# Actual zero-energy vectors and stationary metric heat

The actual integrated metric gradient and
its proved completed bilinear identity identify its zero kernel with actual
resolvent fixed vectors through the actual energy inclusion. This uses only
the genuine adjoint formula R=I I*, without an operator graph-core assertion.
Actual complexification and genuine CFC fixed-vector evaluation show that the
SAME real heat fixes these vectors. No kernel-constants, connectedness,
ergodicity or entropy-at-infinity conclusion is assumed or asserted. Those
require additional genuine geometric/long-time arguments. All original norms
and finite model endpoints including zero are retained.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set MeasureTheory
open scoped Topology ContDiff ENNReal Manifold

namespace NumStability.Geometry.Manifold.RiemannianEnergyStationaryVectors

open RiemannianVolumeGluing RiemannianEnergyHilbert RiemannianEnergyPositivePart
open RiemannianCompletedGradient RiemannianResolvent RiemannianComplexResolvent
open RiemannianRealHeat RiemannianL2Heat
open NumStability.MeasureTheory.Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Zero actual separate Dirichlet energy is exactly zero actual completed gradient. -/
theorem dirichletEnergy_eq_zero_iff (u : energyHilbert g e) :
    dirichletEnergy g e u = 0 ↔ completedGradient g e u = 0 := by
  rw [← completedGradient_norm_sq, sq_eq_zero_iff, norm_eq_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Actual bilinear energy identity and genuine adjoint duality characterize each zero-gradient energy vector. -/
theorem eq_adjoint_inclusion_of_completedGradient_zero (u : energyHilbert g e)
    (hu : completedGradient g e u = 0) :
    u = (energyInclusion g e).adjoint (energyInclusion g e u) := by
  apply ext_inner_right ℝ
  intro w
  have hp := completedGradient_inner g e u w
  rw [hu, inner_zero_left] at hp
  calc
    inner ℝ u w = inner ℝ (energyInclusion g e u) (energyInclusion g e w) :=
      sub_eq_zero.mp hp.symm
    _ = inner ℝ ((energyInclusion g e).adjoint (energyInclusion g e u)) w :=
      (ContinuousLinearMap.adjoint_inner_left (energyInclusion g e) w (energyInclusion g e u)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Actual resolvent fixed vectors are precisely actual energy-inclusion images of zero-gradient energy vectors. -/
theorem metricResolvent_fixed_iff (v : Lp ℝ 2 (normalizedChartVolume g e)) :
    metricResolvent g e v = v ↔
      ∃ w : energyHilbert g e, energyInclusion g e w = v ∧ completedGradient g e w = 0 := by
  constructor
  · intro hv
    let w := (energyInclusion g e).adjoint v
    have hi : energyInclusion g e w = v := hv
    have ha : inner ℝ w w = inner ℝ v (energyInclusion g e w) :=
      ContinuousLinearMap.adjoint_inner_left (energyInclusion g e) w v
    refine ⟨w, hi, ?_⟩
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [completedGradient_inner, hi, ha, hi, sub_self]
  · rintro ⟨w, hw, hD⟩
    rw [← hw]
    change energyInclusion g e ((energyInclusion g e).adjoint (energyInclusion g e w)) =
      energyInclusion g e w
    rw [← eq_adjoint_inclusion_of_completedGradient_zero g e w hD]

set_option backward.isDefEq.respectTransparency false in
/-- Actual complexification and genuine CFC evaluation make every actual resolvent fixed vector stationary for the SAME real heat. -/
theorem realMetricHeat_fixed_of_resolvent_fixed (v : Lp ℝ 2 (normalizedChartVolume g e))
    (hv : metricResolvent g e v = v) {t : ℝ} (ht : 0 ≤ t) :
    realMetricHeat g e t v = v := by
  have hc : complexMetricResolvent g e (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) v) =
      L2ComplexCoordinates.ofReal (normalizedChartVolume g e) v := by
    rw [complexMetricResolvent_ofReal, hv]
  have hh := NumStability.Analysis.InnerProductSpace.DirichletCFCFixedVector.heat_fixed_vector
    (complexMetricResolvent g e) (complexMetricResolvent_isPositive g e)
    (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) v) hc ht
  have he : L2ComplexCoordinates.ofReal (normalizedChartVolume g e) (realMetricHeat g e t v) =
      L2ComplexCoordinates.ofReal (normalizedChartVolume g e) v := by
    rw [ofReal_realMetricHeat]
    exact hh
  have hr := congrArg (L2ComplexCoordinates.realPart (normalizedChartVolume g e)) he
  simpa only [L2ComplexCoordinates.realPart_ofReal] using hr

/-- Every actual zero-gradient energy vector yields a genuinely stationary real heat vector. -/
theorem realMetricHeat_inclusion_of_completedGradient_zero (w : energyHilbert g e)
    (hw : completedGradient g e w = 0) {t : ℝ} (ht : 0 ≤ t) :
    realMetricHeat g e t (energyInclusion g e w) = energyInclusion g e w :=
  realMetricHeat_fixed_of_resolvent_fixed g e (energyInclusion g e w)
    ((metricResolvent_fixed_iff g e _).mpr ⟨w, rfl, hw⟩) ht

end NumStability.Geometry.Manifold.RiemannianEnergyStationaryVectors
