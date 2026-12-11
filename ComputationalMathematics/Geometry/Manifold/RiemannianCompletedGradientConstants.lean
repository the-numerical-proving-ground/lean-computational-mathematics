import ComputationalMathematics.Geometry.Manifold.RiemannianCompletedGradientLocalConstants
import ComputationalMathematics.Geometry.Manifold.RiemannianNormalizedChartTransport
import ComputationalMathematics.MeasureTheory.Function.LocalAEConstant
import ComputationalMathematics.Geometry.Manifold.RiemannianCompletedLogGradient
import ComputationalMathematics.Geometry.Manifold.RiemannianHeatStationaryProjection

/-!
# Actual completed-gradient kernel and mean projection on connected metric manifolds

The kernel of the actual completed metric gradient is identified with the
span of the actual constant energy vector. The existing stationary projection
and real heat are thereby identified with the actual normalized-volume mean.

The actual local compact neighborhoods and their actual local AE constants,
actual positivity of normalized metric volume on nonempty open sets, and the
finite-subcover gluing theorem yield a GLOBAL AE constant for the SAME actual
energy inclusion. Actual probability volume identifies it with the literal
integral. The actual smooth unit has zero completed gradient; actual inclusion
injectivity then identifies the completed energy vector with that actual
constant energy vector, and proves both directions of the constant-span kernel.

The actual resolvent fixed-vector characterization identifies the SAME actual
stationary subspace. Hilbert orthogonality identifies its existing stationary
projection with the literal real L2 mean projection. The already constructed
SAME real metric heat therefore tends strongly to this actual mean. No local
or global Poincare, kernel, stationary-space, projection, heat-limit or ergodic
profile is assumed. The original model/Pi/tangent/L2/energy/field norms are
unchanged, with all finite dimensions including zero and no orientability or
positive-curvature assumption. Connectedness is used only as preconnectedness.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace NumStability.Geometry.Manifold.RiemannianCompletedGradientConstants

open SmoothScalarDensity RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianEnergyHilbert RiemannianCompletedGradient RiemannianLaplacianL2
open RiemannianHeatMean RiemannianRealHeat RiemannianResolvent
open RiemannianEnergyStationaryVectors RiemannianHeatStationaryProjection
open RiemannianNormalizedChartTransport RiemannianCompletedGradientLocalConstants
open NumStability.MeasureTheory.LocalL2Oscillation
open NumStability.MeasureTheory.Function.LocalAEConstant
open NumStability.Analysis.InnerProductSpace.DirichletEnergyCompletion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {n : ℕ}
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis (Fin n) ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) :=
  normalizedChartVolume_probability g e

/-- The actual smooth unit, in the existing actual energy completion. -/
def unitEnergy : energyHilbert g e :=
  ((smoothEnergyVector g e (1 : scalarAlgebra (E := E) (M := M)) :
    EnergyVector (actualOperator g e)) : energyHilbert g e)

/-- The actual unit energy vector includes as the literal existing real L2 unit. -/
theorem energyInclusion_unitEnergy :
    energyInclusion g e (unitEnergy g e) = realUnit g e := by
  rw [unitEnergy, energyInclusion_on_smooth, smoothInclusion_one]

/-- Actual smooth constant calculus, already checked, gives the genuine zero gradient. -/
theorem completedGradient_unitEnergy : completedGradient g e (unitEnergy g e) = 0 :=
  RiemannianCompletedLogGradient.completedGradient_one g e

omit [T2Space M] in
private theorem scalar_realUnit_ae (c : ℝ) :
    (c • realUnit g e : Lp ℝ 2 (normalizedChartVolume g e)) =ᵐ[normalizedChartVolume g e]
      fun _ : M => c := by
  filter_upwards [Lp.coeFn_smul c (realUnit g e),
    Lp.coeFn_const (p := 2) (μ := normalizedChartVolume g e) (c := (1 : ℝ))] with p hs h1
  change (realUnit g e) p = 1 at h1
  change (c • realUnit g e) p = c * (realUnit g e) p at hs
  exact hs.trans (by rw [h1, mul_one])

/-- The actual mean projection is a CLM in the SAME original real L2 norm. -/
def meanProjection : Lp ℝ 2 (normalizedChartVolume g e) →L[ℝ]
    Lp ℝ 2 (normalizedChartVolume g e) :=
  (mean (normalizedChartVolume g e)).smulRight (realUnit g e)

omit [T2Space M] in
/-- It is exactly the literal global normalized-volume integral times the existing unit. -/
theorem meanProjection_apply (v : Lp ℝ 2 (normalizedChartVolume g e)) :
    meanProjection g e v = (∫ p, v p ∂normalizedChartVolume g e) • realUnit g e := by
  change (mean (normalizedChartVolume g e) v) • realUnit g e = _
  rw [mean_apply, probReal_univ, inv_one, one_mul]

omit [T2Space M] in
private theorem inner_realUnit_eq_integral (v : Lp ℝ 2 (normalizedChartVolume g e)) :
    inner ℝ (realUnit g e) v = ∫ p, v p ∂normalizedChartVolume g e := by
  have h := mean_apply (normalizedChartVolume g e) v
  change ((normalizedChartVolume g e).real univ)⁻¹ * inner ℝ (realUnit g e) v = _ at h
  simpa only [probReal_univ, inv_one, one_mul] using h

omit [T2Space M] in
private theorem inner_realUnit_self : inner ℝ (realUnit g e) (realUnit g e) = 1 := by
  rw [inner_realUnit_eq_integral]
  have h := scalar_realUnit_ae g e 1
  rw [one_smul] at h
  rw [integral_congr_ae h, integral_const, probReal_univ, one_smul]

section Connected
variable [PreconnectedSpace M]

/-- Actual local AE constancy, actual full support, compact finite-subcover
gluing and actual preconnectedness identify one GLOBAL AE constant. -/
theorem exists_ae_const_of_completedGradient_eq_zero (u : energyHilbert g e)
    (hu : completedGradient g e u = 0) :
    ∃ c : ℝ, (energyInclusion g e u : M → ℝ) =ᵐ[normalizedChartVolume g e] fun _ => c := by
  let μ := normalizedChartVolume g e
  let : Measure.IsOpenPosMeasure μ := ⟨fun U hU hne =>
    (normalizedVolume_pos_open g e U hU hne).ne'⟩
  apply exists_ae_const_of_locally_ae_const μ (energyInclusion g e u : M → ℝ)
  intro a
  obtain ⟨K, _hKc, _hKm, _hKS, haK, _hKpos, hlocal⟩ :=
    exists_local_ae_const_of_completedGradient_eq_zero g e a
  exact ⟨K, mem_interior_iff_mem_nhds.mp haK,
    localMean g e K (energyInclusion g e u), hlocal u hu⟩

/-- The derived global constant is the ACTUAL mean of the SAME actual L2 inclusion. -/
theorem inclusion_ae_mean_of_completedGradient_eq_zero (u : energyHilbert g e)
    (hu : completedGradient g e u = 0) :
    (energyInclusion g e u : M → ℝ) =ᵐ[normalizedChartVolume g e]
      fun _ => ∫ p, (energyInclusion g e u) p ∂normalizedChartVolume g e := by
  obtain ⟨c, hc⟩ := exists_ae_const_of_completedGradient_eq_zero g e u hu
  have hmean : (∫ p, (energyInclusion g e u) p ∂normalizedChartVolume g e) = c := by
    rw [integral_congr_ae hc, integral_const, probReal_univ, one_smul]
  exact hc.trans (Eventually.of_forall fun _ => hmean.symm)

/-- The SAME actual inclusion is its actual mean projection at zero completed gradient. -/
theorem inclusion_eq_meanProjection_of_completedGradient_eq_zero (u : energyHilbert g e)
    (hu : completedGradient g e u = 0) :
    energyInclusion g e u = meanProjection g e (energyInclusion g e u) := by
  rw [meanProjection_apply]
  apply Lp.ext
  exact (inclusion_ae_mean_of_completedGradient_eq_zero g e u hu).trans
    (scalar_realUnit_ae g e _).symm

/-- Actual inclusion injectivity identifies the completed vector with the
literal actual constant energy vector; no completion-kernel profile is supplied. -/
theorem eq_mean_smul_unitEnergy_of_completedGradient_eq_zero (u : energyHilbert g e)
    (hu : completedGradient g e u = 0) :
    u = (∫ p, (energyInclusion g e u) p ∂normalizedChartVolume g e) • unitEnergy g e := by
  apply energyInclusion_injective g e
  rw [map_smul, energyInclusion_unitEnergy]
  exact (inclusion_eq_meanProjection_of_completedGradient_eq_zero g e u hu).trans
    (meanProjection_apply g e (energyInclusion g e u))

/-- Both directions: the actual completed-gradient kernel consists exactly of
actual scalar multiples of the actual smooth unit in the SAME completion. -/
theorem completedGradient_eq_zero_iff (u : energyHilbert g e) :
    completedGradient g e u = 0 ↔ ∃ c : ℝ, c • unitEnergy g e = u := by
  constructor
  · intro hu
    exact ⟨_, (eq_mean_smul_unitEnergy_of_completedGradient_eq_zero g e u hu).symm⟩
  · rintro ⟨c, rfl⟩
    rw [map_smul, completedGradient_unitEnergy, smul_zero]

/-- Literal equality of actual submodules, with no new energy carrier or norm. -/
theorem completedGradient_ker_eq_span_unitEnergy :
    (completedGradient g e).ker = Submodule.span ℝ ({unitEnergy g e} : Set (energyHilbert g e)) := by
  ext u
  change completedGradient g e u = 0 ↔
    u ∈ Submodule.span ℝ ({unitEnergy g e} : Set (energyHilbert g e))
  rw [Submodule.mem_span_singleton]
  exact completedGradient_eq_zero_iff g e u

/-- The existing ACTUAL resolvent fixed-vector characterization now yields
actual constants, rather than an assumed stationary-space law. -/
theorem metricResolvent_fixed_iff_constant (v : Lp ℝ 2 (normalizedChartVolume g e)) :
    metricResolvent g e v = v ↔ ∃ c : ℝ, c • realUnit g e = v := by
  rw [metricResolvent_fixed_iff]
  constructor
  · rintro ⟨u, hi, hD⟩
    obtain ⟨c, hc⟩ := (completedGradient_eq_zero_iff g e u).mp hD
    refine ⟨c, ?_⟩
    calc
      c • realUnit g e = energyInclusion g e (c • unitEnergy g e) := by
        rw [map_smul, energyInclusion_unitEnergy]
      _ = energyInclusion g e u := congrArg (energyInclusion g e) hc
      _ = v := hi
  · rintro ⟨c, hc⟩
    refine ⟨c • unitEnergy g e, ?_, ?_⟩
    · rw [map_smul, energyInclusion_unitEnergy]
      exact hc
    · rw [map_smul, completedGradient_unitEnergy, smul_zero]

/-- The SAME actual stationary subspace is literally the constant-unit span. -/
theorem stationarySubspace_eq_span_realUnit :
    stationarySubspace g e = Submodule.span ℝ
      ({realUnit g e} : Set (Lp ℝ 2 (normalizedChartVolume g e))) := by
  ext v
  change v - metricResolvent g e v = 0 ↔
    v ∈ Submodule.span ℝ ({realUnit g e} : Set (Lp ℝ 2 (normalizedChartVolume g e)))
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hv
    exact (metricResolvent_fixed_iff_constant g e v).mp (sub_eq_zero.mp hv).symm
  · intro hv
    exact sub_eq_zero.mpr ((metricResolvent_fixed_iff_constant g e v).mpr hv).symm

/-- Genuine Hilbert orthogonality identifies the EXISTING stationary projection
with the actual global mean projection on the SAME real L2 space. -/
theorem stationaryProjection_eq_meanProjection (v : Lp ℝ 2 (normalizedChartVolume g e)) :
    stationaryProjection g e v = meanProjection g e v := by
  let S := stationarySubspace g e
  let : CompleteSpace S :=
    (ContinuousLinearMap.isClosed_ker
      (ContinuousLinearMap.id ℝ (Lp ℝ 2 (normalizedChartVolume g e)) -
        metricResolvent g e)).isComplete.completeSpace_coe
  change S.starProjection v = meanProjection g e v
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change meanProjection g e v ∈ stationarySubspace g e
    rw [stationarySubspace_eq_span_realUnit, meanProjection_apply]
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  · intro w hw
    change w ∈ stationarySubspace g e at hw
    rw [stationarySubspace_eq_span_realUnit] at hw
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw
    have hinner : inner ℝ (realUnit g e) (v - meanProjection g e v) = 0 := by
      rw [inner_sub_right, inner_realUnit_eq_integral, meanProjection_apply,
        real_inner_smul_right, inner_realUnit_self, mul_one, sub_self]
    rw [← hc, real_inner_smul_right, real_inner_comm (realUnit g e) (v - meanProjection g e v),
      hinner, mul_zero]

/-- The SAME actual real metric heat converges to the actual mean, by its
already proved genuine stationary-projection limit and the geometric kernel identification. -/
theorem realMetricHeat_tendsto_meanProjection (v : Lp ℝ 2 (normalizedChartVolume g e)) :
    Tendsto (fun t : ℝ≥0 => realMetricHeat g e t v) atTop (𝓝 (meanProjection g e v)) := by
  rw [← stationaryProjection_eq_meanProjection g e v]
  exact realMetricHeat_tendsto_stationaryProjection g e v

end Connected
end NumStability.Geometry.Manifold.RiemannianCompletedGradientConstants
