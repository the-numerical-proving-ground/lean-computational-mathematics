import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothCompositionEnergy
import ComputationalMathematics.Geometry.Manifold.RiemannianHeatEntropyEvolution

/-!
# Actual logarithms in the completed metric energy domain

The derivative of the
constructed compact entropy extension equals 1+log on the whole positive
closed interval. Actual completed smooth composition and subtraction of the
genuine smooth unit construct an energy representative of the literal log.
For actual heat this identifies its honest entropy time derivative with the
negative completed Dirichlet pairing. It asserts no spatial gradient formula,
exact Fisher chain identity, curvature decay or logarithmic Sobolev inequality.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set MeasureTheory
open scoped Topology ContDiff ENNReal NNReal Manifold

namespace NumStability.Geometry.Manifold.RiemannianHeatLogEnergy

open SmoothScalarDensity RiemannianVolumeGluing RiemannianEnergyHilbert
open RiemannianHeatMean RiemannianRealHeat RiemannianHeatEnergyRange
open RiemannianHeatEntropyEvolution RiemannianSmoothCompositionEnergy
open NumStability.Analysis.SpecialFunctions.CompactEntropyExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) :=
  RiemannianVolumeMass.normalizedChartVolume_probability g e

/-- Actual completed composition constructs the literal logarithm of every
energy input with positive lower and finite upper bounds. -/
theorem exists_log_energy {a b : ℝ} (ha : 0 < a) (u : energyHilbert g e)
    (hu : ∀ᵐ x ∂normalizedChartVolume g e,
      a ≤ energyInclusion g e u x ∧ energyInclusion g e u x ≤ b) :
    ∃ w : energyHilbert g e,
      (energyInclusion g e w : M → ℝ) =ᵐ[normalizedChartVolume g e]
        fun x => Real.log (energyInclusion g e u x) := by
  let φ := deriv (entropyExtension a b)
  have hφ : ContDiff ℝ ∞ φ :=
    (contDiff_infty_iff_deriv.mp (entropyExtension_contDiff (b := b) ha)).2
  have hz : φ 0 = 0 := (entropyExtension_zero_and_deriv_zero (b := b) ha).2
  obtain ⟨K, hLip⟩ := exists_lipschitz_deriv_entropyExtension (b := b) ha
  have hbound : ∀ x : ℝ, |deriv φ x| ≤ (K : ℝ) := by
    intro x
    simpa only [Real.norm_eq_abs] using (norm_deriv_le_of_lipschitz hLip (x₀ := x))
  let z := compositionEnergy g e φ hφ hz (K : ℝ) K.coe_nonneg hbound u
  let oneEnergy : energyHilbert g e :=
    (smoothEnergyVector g e (1 : scalarAlgebra (E := E) (M := M)) :
      NumStability.Analysis.InnerProductSpace.DirichletEnergyCompletion.EnergyVector
        (actualOperator g e))
  let w := z - oneEnergy
  have hw : energyInclusion g e w =
      compositionLp g e φ hφ hz (K : ℝ) K.coe_nonneg hbound (energyInclusion g e u) -
        realUnit g e := by
    change energyInclusion g e (z - oneEnergy) = _
    rw [map_sub, compositionEnergy_image, energyInclusion_on_smooth, smoothInclusion_one]
  refine ⟨w, ?_⟩
  rw [hw]
  filter_upwards [Lp.coeFn_sub
      (compositionLp g e φ hφ hz (K : ℝ) K.coe_nonneg hbound (energyInclusion g e u))
      (realUnit g e),
    compositionLp_coeFn g e φ hφ hz (K : ℝ) K.coe_nonneg hbound (energyInclusion g e u),
    Lp.coeFn_const (p := 2) (μ := normalizedChartVolume g e) (c := (1 : ℝ)), hu]
    with x hsub hcomp hone hux
  rw [hsub]
  change compositionLp g e φ hφ hz (K : ℝ) K.coe_nonneg hbound
    (energyInclusion g e u) x - realUnit g e x = _
  change realUnit g e x = 1 at hone
  rw [hcomp, hone]
  change deriv (entropyExtension a b) (energyInclusion g e u x) - 1 = _
  rw [deriv_entropyExtension_eq ha hux]
  ring

/-- Every actual positive bounded heat value has a constructed logarithm in
the same completed energy space, without a spatial regularity assumption. -/
theorem exists_heatLog_energy {a b t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ x ∂normalizedChartVolume g e, a ≤ u x ∧ u x ≤ b) :
    ∃ w : energyHilbert g e,
      (energyInclusion g e w : M → ℝ) =ᵐ[normalizedChartVolume g e]
        fun x => Real.log (realMetricHeat g e t u x) := by
  have hinterval := realMetricHeat_ae_interval g e ht.le u hu
  have henergy : ∀ᵐ x ∂normalizedChartVolume g e,
      a ≤ energyInclusion g e (metricHeatEnergyLift g e t u) x ∧
        energyInclusion g e (metricHeatEnergyLift g e t u) x ≤ b := by
    rw [metricHeatEnergyLift_image g e ht u]
    exact hinterval
  obtain ⟨w, hw⟩ := exists_log_energy g e ha (metricHeatEnergyLift g e t u) henergy
  rw [metricHeatEnergyLift_image g e ht u] at hw
  exact ⟨w, hw⟩

/-- The honest actual entropy derivative is minus the actual completed
Dirichlet pairing with its constructed log representative. -/
theorem exists_heatLog_energy_entropy_hasDerivAt {a b t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ x ∂normalizedChartVolume g e, a ≤ u x ∧ u x ≤ b) :
    ∃ w : energyHilbert g e,
      (energyInclusion g e w : M → ℝ) =ᵐ[normalizedChartVolume g e]
        (fun x => Real.log (realMetricHeat g e t u x)) ∧
      HasDerivAt (fun s : ℝ => NumStability.Probability.Herbst.entropy
          (normalizedChartVolume g e) (realMetricHeat g e s u : M → ℝ))
        (-(inner ℝ (metricHeatEnergyLift g e t u) w -
          inner ℝ (realMetricHeat g e t u) (energyInclusion g e w))) t := by
  obtain ⟨w, hw⟩ := exists_heatLog_energy g e ha ht u hu
  refine ⟨w, hw, ?_⟩
  have hp := metricHeatEnergyLift_weak_pairing g e ht u w
  rw [metricHeatEnergyLift_image g e ht u] at hp
  have hi : (∫ x, Real.log (realMetricHeat g e t u x) *
      metricHeatWeakLaplacian g e t u x ∂normalizedChartVolume g e) =
      inner ℝ (metricHeatWeakLaplacian g e t u) (energyInclusion g e w) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    change Real.log (realMetricHeat g e t u x) * metricHeatWeakLaplacian g e t u x =
      energyInclusion g e w x * metricHeatWeakLaplacian g e t u x
    rw [hx]
  apply (realMetricHeat_entropy_hasDerivAt g e ha ht u hu).congr_deriv
  rw [hi]
  linarith only [hp]

end NumStability.Geometry.Manifold.RiemannianHeatLogEnergy
