import ComputationalMathematics.Geometry.Manifold.RiemannianCompletedGradientChain
import ComputationalMathematics.Geometry.Manifold.RiemannianHeatLogEnergy

/-!
# Actual compact-log gradient and entropy pairing

The literal compact entropy cutoff is one
on an open neighborhood of the entire positive closed interval, including a
singleton. Differentiating that genuine germ gives the reciprocal second
derivative. Its actual compact third derivative proves global Lipschitzness
of the second derivative. Thus all scalar premises of the exact completed
chain are discharged for the derivative of this actual entropy extension.

The actual smooth unit has zero completed gradient. Inclusion injectivity
therefore identifies the gradient of every actual log representative with the
constructed reciprocal-weighted gradient. Actual positive-time heat energy
range and the previously proved honest entropy derivative give minus this
completed-gradient pairing. No operator graph-core, spatial smoothness,
pointwise gradient representation or curvature/entropy-decay profile is used.
The pairing is stated in the actual field Hilbert space; a pointwise Fisher
integral representation is not claimed here.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal NNReal Manifold

namespace NumStability.Geometry.Manifold.RiemannianCompletedLogGradient

open NumStability.Analysis.SpecialFunctions.CompactEntropyExtension

private theorem extension_germ {a b x : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b) :
    entropyExtension a b =ᶠ[𝓝 x] fun y : ℝ => y * Real.log y := by
  have hl : 3 * a / 4 < x := by linarith [hx.1]
  have hr : x < b + a / 4 := by linarith [hx.2]
  have hd : 0 < a / 4 := by linarith
  filter_upwards [Ioo_mem_nhds hl hr] with y hy
  have hleft : 1 ≤ (y - a / 2) / (a / 4) := by
    apply (le_div_iff₀ hd).mpr
    linarith [hy.1]
  have hright : 1 ≤ (b + a / 2 - y) / (a / 4) := by
    apply (le_div_iff₀ hd).mpr
    linarith [hy.2]
  change (Real.smoothTransition ((y - a / 2) / (a / 4)) *
    Real.smoothTransition ((b + a / 2 - y) / (a / 4))) * (y * Real.log y) = y * Real.log y
  rw [Real.smoothTransition.one_of_one_le hleft,
    Real.smoothTransition.one_of_one_le hright, one_mul, one_mul]

/-- Genuine neighborhood equality gives the reciprocal second derivative, including both endpoints and a=b. -/
theorem secondDeriv_entropyExtension_eq {a b x : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b) :
    deriv (deriv (entropyExtension a b)) x = x⁻¹ := by
  have hxp : 0 < x := ha.trans_le hx.1
  have hg : deriv (entropyExtension a b) =ᶠ[𝓝 x] fun y : ℝ => 1 + Real.log y := by
    filter_upwards [(extension_germ ha hx).deriv, Ioi_mem_nhds hxp] with y hy hyp
    rw [hy]
    have hd : HasDerivAt (fun z : ℝ => z * Real.log z) (1 + Real.log y) y := by
      apply ((hasDerivAt_id y).mul (Real.hasDerivAt_log hyp.ne')).congr_deriv
      change 1 * Real.log y + y * y⁻¹ = 1 + Real.log y
      rw [mul_inv_cancel₀ hyp.ne']
      ring
    exact hd.deriv
  have hd : HasDerivAt (fun y : ℝ => 1 + Real.log y) x⁻¹ x := by
    simpa only [zero_add] using! (hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_log hxp.ne')
  exact (hd.congr_of_eventuallyEq hg).deriv

/-- Actual compact smooth third derivative gives the extra Lipschitz premise of the exact completed chain. -/
theorem exists_lipschitz_secondDeriv_entropyExtension {a b : ℝ} (ha : 0 < a) :
    ∃ L : ℝ≥0, LipschitzWith L (deriv (deriv (entropyExtension a b))) := by
  have hψ := entropyExtension_contDiff (b := b) ha
  have hd := (contDiff_infty_iff_deriv.mp hψ).2
  have hdd := (contDiff_infty_iff_deriv.mp hd).2
  have hcompact : HasCompactSupport (deriv (deriv (deriv (entropyExtension a b)))) :=
    (entropyExtension_hasCompactSupport (b := b) ha).deriv.deriv.deriv
  have hcont : Continuous (deriv (deriv (deriv (entropyExtension a b)))) :=
    hdd.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuous hcont
  let L : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  refine ⟨L, lipschitzWith_of_nnNorm_deriv_le (hdd.differentiable (by simp)) ?_⟩
  intro x
  change ‖deriv (deriv (deriv (entropyExtension a b))) x‖ ≤ max C 0
  exact (hC x).trans (le_max_left _ _)

open SmoothScalarDensity RiemannianLaplacianL2 RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianEnergyHilbert RiemannianEnergyPositivePart RiemannianCompletedGradient
open RiemannianSmoothFieldHilbert RiemannianBoundedFieldMultiplier
open RiemannianSmoothCompositionEnergy RiemannianCompletedGradientChain
open RiemannianHeatLogEnergy RiemannianHeatMean RiemannianRealHeat RiemannianHeatEnergyRange
open RiemannianHeatEntropyEvolution
open NumStability.Analysis.InnerProductSpace.DirichletEnergyCompletion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e

set_option backward.isDefEq.respectTransparency false in
/-- The original smooth unit has exactly zero constructed completed gradient. -/
theorem completedGradient_one :
    completedGradient g e ((smoothEnergyVector g e (1 : scalarAlgebra (E := E) (M := M)) :
      EnergyVector (actualOperator g e)) : energyHilbert g e) = 0 := by
  rw [completedGradient_on_smooth]
  let f : scalarAlgebra (E := E) (M := M) := 1
  let U : MetricField g e := ⟨⟨FiniteModelRiemannianGradient.globalGradient g (f : M → ℝ),
    FiniteModelRiemannianGradient.globalGradient_contMDiff g _ f.property⟩⟩
  have hU : gradientImage g e 1 = fieldInclusion g e U := rfl
  have hz : U = 0 := by
    apply MetricField.ext
    ext p
    change FiniteModelRiemannianGradient.globalGradient g (fun _ : M => (1 : ℝ)) p = 0
    exact FiniteModelLaplacianCalculus.globalGradient_const g 1 p
  rw [hU, hz, map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Every actual log energy representative has its exact reciprocal-weighted completed gradient; all scalar chain inputs are derived. -/
theorem exists_reciprocal_gradient_coefficient {a b : ℝ} (ha : 0 < a)
    (u : energyHilbert g e)
    (hu : ∀ᵐ p ∂normalizedChartVolume g e,
      a ≤ energyInclusion g e u p ∧ energyInclusion g e u p ≤ b) :
    ∃ (C : ℝ) (hC : 0 ≤ C) (c : Lp ℝ 2 (normalizedChartVolume g e))
      (hc : ∀ᵐ p ∂normalizedChartVolume g e, |c p| ≤ C),
      ((c : M → ℝ) =ᵐ[normalizedChartVolume g e] fun p => (energyInclusion g e u p)⁻¹) ∧
      ∀ (w : energyHilbert g e),
        ((energyInclusion g e w : M → ℝ) =ᵐ[normalizedChartVolume g e]
          fun p => Real.log (energyInclusion g e u p)) →
        completedGradient g e w = boundedMultiplier g e C hC c hc (completedGradient g e u) := by
  let φ := deriv (entropyExtension a b)
  have hφ : ContDiff ℝ ∞ φ := (contDiff_infty_iff_deriv.mp (entropyExtension_contDiff (b := b) ha)).2
  have hz : φ 0 = 0 := (entropyExtension_zero_and_deriv_zero (b := b) ha).2
  obtain ⟨K, hK⟩ := exists_lipschitz_deriv_entropyExtension (b := b) ha
  have hbound : ∀ x : ℝ, |deriv φ x| ≤ (K : ℝ) := by
    intro x
    simpa only [Real.norm_eq_abs] using (norm_deriv_le_of_lipschitz hK (x₀ := x))
  obtain ⟨L, hL⟩ := exists_lipschitz_secondDeriv_entropyExtension (b := b) ha
  let c := derivativeLp g e φ L hL (energyInclusion g e u)
  have hc : ∀ᵐ p ∂normalizedChartVolume g e, |c p| ≤ (K : ℝ) :=
    derivativeLp_bound g e φ L hL K hbound _
  have hcread : (c : M → ℝ) =ᵐ[normalizedChartVolume g e] fun p => (energyInclusion g e u p)⁻¹ := by
    filter_upwards [derivativeLp_readout g e φ L hL (energyInclusion g e u), hu] with p hp hup
    rw [hp]
    exact secondDeriv_entropyExtension_eq ha hup
  refine ⟨K, K.coe_nonneg, c, hc, hcread, ?_⟩
  intro w hw
  let oneEnergy : energyHilbert g e :=
    ((smoothEnergyVector g e (1 : scalarAlgebra (E := E) (M := M)) :
      EnergyVector (actualOperator g e)) : energyHilbert g e)
  let z := compositionEnergy g e φ hφ hz K K.coe_nonneg hbound u
  have heq : w = z - oneEnergy := by
    apply energyInclusion_injective g e
    change energyInclusion g e w = energyInclusion g e
      (compositionEnergy g e φ hφ hz K K.coe_nonneg hbound u - oneEnergy)
    rw [map_sub, compositionEnergy_image]
    have hone : energyInclusion g e oneEnergy = realUnit g e := by
      dsimp only [oneEnergy]
      rw [energyInclusion_on_smooth, smoothInclusion_one]
    rw [hone]
    apply Lp.ext
    filter_upwards [hw, Lp.coeFn_sub
      (compositionLp g e φ hφ hz K K.coe_nonneg hbound (energyInclusion g e u)) (realUnit g e),
      compositionLp_coeFn g e φ hφ hz K K.coe_nonneg hbound (energyInclusion g e u),
      Lp.coeFn_const (p := 2) (μ := normalizedChartVolume g e) (c := (1 : ℝ)), hu]
      with p hwp hsub hcomp hunit hup
    rw [hwp, hsub]
    change Real.log (energyInclusion g e u p) =
      compositionLp g e φ hφ hz K K.coe_nonneg hbound (energyInclusion g e u) p - realUnit g e p
    change realUnit g e p = 1 at hunit
    rw [hcomp, hunit]
    change Real.log (energyInclusion g e u p) = deriv (entropyExtension a b) (energyInclusion g e u p) - 1
    rw [deriv_entropyExtension_eq ha hup]
    ring
  rw [heq]
  change completedGradient g e
    (compositionEnergy g e φ hφ hz K K.coe_nonneg hbound u -
      ((smoothEnergyVector g e (1 : scalarAlgebra (E := E) (M := M)) :
        EnergyVector (actualOperator g e)) : energyHilbert g e)) = _
  rw [map_sub, completedGradient_one, sub_zero]
  exact completedGradient_composition g e φ hφ hz K K.coe_nonneg hbound L hL u

set_option backward.isDefEq.respectTransparency false in
/-- The SAME actual heat entropy derivative is minus the reciprocal-weighted completed-gradient pairing, with no spatial/graph-core input. -/
theorem exists_heat_entropy_gradient_pairing {a b t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, a ≤ u p ∧ u p ≤ b) :
    ∃ (C : ℝ) (hC : 0 ≤ C) (c : Lp ℝ 2 (normalizedChartVolume g e))
      (hc : ∀ᵐ p ∂normalizedChartVolume g e, |c p| ≤ C),
      ((c : M → ℝ) =ᵐ[normalizedChartVolume g e] fun p => (realMetricHeat g e t u p)⁻¹) ∧
      HasDerivAt (fun s : ℝ => NumStability.Probability.Herbst.entropy
          (normalizedChartVolume g e) (realMetricHeat g e s u : M → ℝ))
        (-inner ℝ (completedGradient g e (metricHeatEnergyLift g e t u))
          (boundedMultiplier g e C hC c hc
            (completedGradient g e (metricHeatEnergyLift g e t u)))) t := by
  have hinterval := realMetricHeat_ae_interval g e ht.le u hu
  have henergy : ∀ᵐ p ∂normalizedChartVolume g e,
      a ≤ energyInclusion g e (metricHeatEnergyLift g e t u) p ∧
        energyInclusion g e (metricHeatEnergyLift g e t u) p ≤ b := by
    rw [metricHeatEnergyLift_image g e ht u]
    exact hinterval
  obtain ⟨C, hC, c, hc, hcread, hgrad⟩ :=
    exists_reciprocal_gradient_coefficient g e ha (metricHeatEnergyLift g e t u) henergy
  obtain ⟨w, hw, hd⟩ := exists_heatLog_energy_entropy_hasDerivAt g e ha ht u hu
  have hww : (energyInclusion g e w : M → ℝ) =ᵐ[normalizedChartVolume g e]
      fun p => Real.log (energyInclusion g e (metricHeatEnergyLift g e t u) p) := by
    rw [metricHeatEnergyLift_image g e ht u]
    exact hw
  have hgw := hgrad w hww
  rw [metricHeatEnergyLift_image g e ht u] at hcread
  refine ⟨C, hC, c, hc, hcread, hd.congr_deriv ?_⟩
  have hp := completedGradient_inner g e (metricHeatEnergyLift g e t u) w
  rw [metricHeatEnergyLift_image g e ht u] at hp
  rw [← hp, hgw]

end NumStability.Geometry.Manifold.RiemannianCompletedLogGradient
