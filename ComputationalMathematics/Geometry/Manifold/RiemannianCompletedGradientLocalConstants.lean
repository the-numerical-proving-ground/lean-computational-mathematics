import ComputationalMathematics.MeasureTheory.LocalL2Oscillation
import ComputationalMathematics.Geometry.Manifold.RiemannianLocalTwoCopyGradient
import ComputationalMathematics.Geometry.Manifold.RiemannianCompletedGradient

/-!
# Actual local AE constants in the completed metric gradient kernel

One actual compact chart neighborhood K and one finite coefficient A are
constructed per point, independently of the scalar input. Restriction and
the mass-normalized local mean are actual CLMs for the ORIGINAL L2 norms.
The literal two-copy estimate becomes an actual centered-L2 estimate on the
smooth core. Closedness and the ACTUAL dense completion of that SAME core
extend this estimate to every actual energy vector. Thus completedGradient
u=0 implies that the SAME actual energyInclusion u is AE constant on K,
with constant equal to its literal restricted mean. No approximant,
Poincare, kernel, or comparison conclusion is supplied by a caller.

Connected gluing, identification with the global normalized-volume mean,
and final use of the already proved inclusion injectivity are separate next
steps. This leaf preserves all original finite-model/tangent/L2/energy norms,
including intrinsic dimension zero, and makes no orientability assumption.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace NumStability.Geometry.Manifold.RiemannianCompletedGradientLocalConstants

open SmoothScalarDensity RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianEnergyHilbert RiemannianLaplacianL2 RiemannianSmoothFieldHilbert
open RiemannianCompletedGradient RiemannianLocalTwoCopyGradient
open NumStability.MeasureTheory.LocalL2Oscillation
open NumStability.Analysis.InnerProductSpace.DirichletEnergyCompletion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {n : ℕ}
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis (Fin n) ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The actual local mean CLM, not a choice of a local constant. -/
def localMean (K : Set M) : Lp ℝ 2 (normalizedChartVolume g e) →L[ℝ] ℝ := by
  letI : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e
  exact (mean ((normalizedChartVolume g e).restrict K)).comp
    (restriction (normalizedChartVolume g e) K)

/-- Actual restriction followed by actual centering in the restricted L2 space. -/
def localCenter (K : Set M) : Lp ℝ 2 (normalizedChartVolume g e) →L[ℝ]
    Lp ℝ 2 ((normalizedChartVolume g e).restrict K) := by
  letI : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e
  exact (center ((normalizedChartVolume g e).restrict K)).comp
    (restriction (normalizedChartVolume g e) K)

omit [T2Space M] in
/-- The local mean is exactly the literal integral of the SAME ambient class. -/
theorem localMean_apply (K : Set M) (u : Lp ℝ 2 (normalizedChartVolume g e)) :
    localMean g e K u = (((normalizedChartVolume g e).restrict K).real univ)⁻¹ *
      ∫ p in K, u p ∂normalizedChartVolume g e := by
  let : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e
  change mean ((normalizedChartVolume g e).restrict K)
    (restriction (normalizedChartVolume g e) K u) = _
  rw [mean_apply]
  exact congrArg (fun r : ℝ => (((normalizedChartVolume g e).restrict K).real univ)⁻¹ * r)
    (integral_congr_ae (restriction_ae (normalizedChartVolume g e) K u))

omit [T2Space M] in
/-- Continuity of restriction and the actual local mean in the original ambient L2 norm. -/
theorem continuous_localMean (K : Set M) : Continuous (localMean g e K) :=
  (localMean g e K).continuous

omit [T2Space M] in
/-- The actual restricted two-copy integral of the SAME ambient representative
is continuous in the original ambient L2 norm. -/
theorem continuous_local_twoCopy (K : Set M) :
    Continuous (fun u : Lp ℝ 2 (normalizedChartVolume g e) =>
      ∫ z : M × M, (u z.2 - u z.1) ^ 2
        ∂((normalizedChartVolume g e).restrict K).prod
          ((normalizedChartVolume g e).restrict K)) := by
  let μ := normalizedChartVolume g e
  let : IsProbabilityMeasure μ := normalizedChartVolume_probability g e
  let ν := μ.restrict K
  have h : Continuous (fun u : Lp ℝ 2 μ => twoCopy ν (restriction μ K u)) :=
    (continuous_twoCopy ν).comp (continuous_restriction μ K)
  exact h.congr fun u =>
    twoCopy_eq_of_ae ν (restriction μ K u) (u : M → ℝ) (restriction_ae μ K u)

omit [T2Space M] in
/-- The local centered class represents literal subtraction of the actual local mean. -/
theorem localCenter_ae (K : Set M) (u : Lp ℝ 2 (normalizedChartVolume g e)) :
    (localCenter g e K u : M → ℝ) =ᵐ[(normalizedChartVolume g e).restrict K]
      fun p => u p - localMean g e K u := by
  let : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e
  have hc := center_ae ((normalizedChartVolume g e).restrict K)
    (restriction (normalizedChartVolume g e) K u)
  have hr := restriction_ae (normalizedChartVolume g e) K u
  filter_upwards [hc, hr] with p hp hpr
  exact hp.trans (congrArg (fun r : ℝ => r - localMean g e K u) hpr)

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] in
private theorem smoothInclusion_ae (f : scalarAlgebra (E := E) (M := M)) :
    (smoothInclusion g e f : M → ℝ) =ᵐ[normalizedChartVolume g e] (f : M → ℝ) := by
  let : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e
  exact ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2)
    (μ := normalizedChartVolume g e) (f : C(M, ℝ))

omit [T2Space M] in
private theorem smooth_gradient_norm (f : scalarAlgebra (E := E) (M := M)) :
    ‖gradientImage g e f‖ ^ 2 = ∫ p, gradientEnergy g (f : M → ℝ) p
      ∂normalizedChartVolume g e := by
  rw [← real_inner_self_eq_norm_sq, gradientImage_inner]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem smoothEnergyVector_of_witness
    (a : EnergyVector (actualOperator g e))
    (f : scalarAlgebra (E := E) (M := M))
    (hf : smoothInclusion g e f = (a.value : Lp ℝ 2 (normalizedChartVolume g e))) :
    smoothEnergyVector g e f = a := by
  apply EnergyVector.ext
  apply Subtype.ext
  exact hf

/-- The metric/volume/local-box producer, followed by actual dense completion,
gives ONE centered L2 estimate per compact neighborhood for ALL energy vectors.
The local coefficient and neighborhood are constructed before any u is input. -/
theorem exists_local_completed_center_bound (a : M) :
    ∃ K : Set M, IsCompact K ∧ MeasurableSet K ∧ K ⊆ (chartAt E a).source ∧
      a ∈ interior K ∧ 0 < normalizedChartVolume g e K ∧
      ∃ A ≥ (0 : ℝ), ∀ u : energyHilbert g e,
        2 * ((normalizedChartVolume g e).restrict K).real univ *
            ‖localCenter g e K (energyInclusion g e u)‖ ^ 2 ≤
          A * ‖completedGradient g e u‖ ^ 2 := by
  let μ := normalizedChartVolume g e
  let : IsProbabilityMeasure μ := normalizedChartVolume_probability g e
  obtain ⟨K, hKc, hKm, hKS, haK, hKpos, A, hA, hbound⟩ :=
    exists_local_twoCopy_gradient_bound g e a
  let ν := μ.restrict K
  have hmass : 0 < ν.real univ := by
    change 0 < (μ.restrict K univ).toReal
    rw [Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos (ne_of_gt hKpos) (measure_ne_top μ K)
  have hcore : ∀ f : scalarAlgebra (E := E) (M := M),
      2 * ν.real univ * ‖localCenter g e K (smoothInclusion g e f)‖ ^ 2 ≤
        A * ‖gradientImage g e f‖ ^ 2 := by
    intro f
    have hf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ (f : M → ℝ) := f.property
    have h := (hbound (f : M → ℝ) hf).2.2
    have hr : (restriction μ K (smoothInclusion g e f) : M → ℝ) =ᵐ[ν] (f : M → ℝ) :=
      (restriction_ae μ K (smoothInclusion g e f)).trans
        (ae_restrict_of_ae (smoothInclusion_ae g e f))
    have hid := twoCopy_eq_center_norm ν hmass (restriction μ K (smoothInclusion g e f))
    have hraw := twoCopy_eq_of_ae ν (restriction μ K (smoothInclusion g e f))
      (f : M → ℝ) hr
    change 2 * ν.real univ *
      ‖center ν (restriction μ K (smoothInclusion g e f))‖ ^ 2 ≤ A * ‖gradientImage g e f‖ ^ 2
    rw [← hid, hraw, smooth_gradient_norm g e f]
    exact h
  refine ⟨K, hKc, hKm, hKS, haK, hKpos, A, hA, ?_⟩
  intro u
  refine UniformSpace.Completion.induction_on u ?_ ?_
  · exact isClosed_le
      (continuous_const.mul
        ((((localCenter g e K).continuous.comp (energyInclusion g e).continuous).norm).pow 2))
      (continuous_const.mul (((completedGradient g e).continuous.norm).pow 2))
  · intro b
    obtain ⟨f, hf⟩ := b.value.property
    have hb := smoothEnergyVector_of_witness g e b f hf
    rw [← hb, energyInclusion_on_smooth, completedGradient_on_smooth]
    exact hcore f

/-- Zero completed gradient forces the SAME actual inclusion to equal its literal
local mean AE on one constructed positive-mass compact neighborhood per point. -/
theorem exists_local_ae_const_of_completedGradient_eq_zero (a : M) :
    ∃ K : Set M, IsCompact K ∧ MeasurableSet K ∧ K ⊆ (chartAt E a).source ∧
      a ∈ interior K ∧ 0 < normalizedChartVolume g e K ∧
      ∀ u : energyHilbert g e, completedGradient g e u = 0 →
        (energyInclusion g e u : M → ℝ) =ᵐ[(normalizedChartVolume g e).restrict K]
          fun _ => localMean g e K (energyInclusion g e u) := by
  let μ := normalizedChartVolume g e
  let : IsProbabilityMeasure μ := normalizedChartVolume_probability g e
  obtain ⟨K, hKc, hKm, hKS, haK, hKpos, A, hA, hbound⟩ :=
    exists_local_completed_center_bound g e a
  let ν := μ.restrict K
  have hmass : 0 < ν.real univ := by
    change 0 < (μ.restrict K univ).toReal
    rw [Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos (ne_of_gt hKpos) (measure_ne_top μ K)
  refine ⟨K, hKc, hKm, hKS, haK, hKpos, ?_⟩
  intro u hu
  have hb := hbound u
  rw [hu, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hb
  have hnorm : ‖localCenter g e K (energyInclusion g e u)‖ ^ 2 = 0 := by
    have hs : ‖localCenter g e K (energyInclusion g e u)‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hb (by positivity : 0 < 2 * ν.real univ)
    exact le_antisymm hs (sq_nonneg _)
  have hz : localCenter g e K (energyInclusion g e u) = 0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (localCenter g e K (energyInclusion g e u))]
  have hc : (restriction μ K (energyInclusion g e u) : M → ℝ) =ᵐ[ν]
      fun _ => localMean g e K (energyInclusion g e u) :=
    (center_eq_zero_iff ν (restriction μ K (energyInclusion g e u))).mp hz
  exact (restriction_ae μ K (energyInclusion g e u)).symm.trans hc

end NumStability.Geometry.Manifold.RiemannianCompletedGradientLocalConstants
