import ComputationalMathematics.Geometry.Manifold.RiemannianCompletedGradient
import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothCompositionEnergy
import ComputationalMathematics.Geometry.Manifold.RiemannianBoundedFieldAlgebra
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Sequences

/-!
# The actual exact completed-gradient scalar chain identity

For an actual globally smooth phi vanishing
at zero, with bounded derivative and globally Lipschitz derivative, actual
smooth energy density supplies strong energy approximants. The actual smooth
chain law identifies their composed gradients. Genuine bounded coefficient
multiplier convergence and the actual gradient CLM give a strong gradient
limit. The exact energy graph norm identity makes the composed sequence
energy-Cauchy. Completeness and actual inclusion injectivity identify its limit
with the already constructed compositionEnergy and give the EXACT chain law.

The ordinary scalar hypotheses remain explicit; a later concrete compact log
extension must discharge them. No closed-chain, gradient, graph-core, spatial
smoothing, Fisher or curvature profile is supplied. Original norms, metric,
volume and all finite model dimensions including zero are retained.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Manifold NNReal

namespace NumStability.Geometry.Manifold.RiemannianCompletedGradientChain

open SmoothScalarDensity RiemannianVolumeGluing RiemannianVolumeMass RiemannianLaplacianL2
open RiemannianEnergyHilbert RiemannianEnergyPositivePart RiemannianCompletedGradient
open RiemannianSmoothFieldHilbert RiemannianSmoothFieldMultiplier
open RiemannianSmoothContractionEnergy RiemannianSmoothCompositionEnergy
open RiemannianBoundedFieldMultiplier RiemannianBoundedFieldAlgebra
open NumStability.Analysis.InnerProductSpace.DirichletEnergyCompletion

private def derivativeShift (φ : ℝ → ℝ) (x : ℝ) : ℝ := deriv φ x - deriv φ 0

private theorem derivativeShift_lipschitz (φ : ℝ → ℝ) (L : ℝ≥0)
    (hL : LipschitzWith L (deriv φ)) : LipschitzWith L (derivativeShift φ) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  calc
    _ = dist (deriv φ x) (deriv φ y) := by
      simp only [derivativeShift, Real.dist_eq]
      apply congrArg abs
      ring
    _ ≤ _ := hL.dist_le_mul x y

private theorem derivativeShift_zero (φ : ℝ → ℝ) : derivativeShift φ 0 = 0 := sub_self _

private theorem scalar_lipschitz (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ x, |deriv φ x| ≤ K) : LipschitzWith ⟨K, hK⟩ φ := by
  apply lipschitzWith_of_nnNorm_deriv_le (hφ.differentiable (by simp))
  intro x
  change ‖deriv φ x‖ ≤ K
  simpa only [Real.norm_eq_abs] using hb x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e

/-- The actual derivative coefficient in the original L2 norm, with its constant offset included honestly. -/
def derivativeLp (φ : ℝ → ℝ) (L : ℝ≥0) (hL : LipschitzWith L (deriv φ))
    (u : Lp ℝ 2 (normalizedChartVolume g e)) : Lp ℝ 2 (normalizedChartVolume g e) :=
  (derivativeShift_lipschitz φ L hL).compLp (derivativeShift_zero φ) u +
    Lp.const 2 (normalizedChartVolume g e) (deriv φ 0)

omit [T2Space M] in
/-- Genuine compLp and constant readouts identify the coefficient with the literal scalar derivative. -/
theorem derivativeLp_readout (φ : ℝ → ℝ) (L : ℝ≥0) (hL : LipschitzWith L (deriv φ))
    (u : Lp ℝ 2 (normalizedChartVolume g e)) :
    (derivativeLp g e φ L hL u : M → ℝ) =ᵐ[normalizedChartVolume g e] fun p => deriv φ (u p) := by
  let A := (derivativeShift_lipschitz φ L hL).compLp (derivativeShift_zero φ) u
  change ((A + Lp.const 2 (normalizedChartVolume g e) (deriv φ 0) :
    Lp ℝ 2 (normalizedChartVolume g e)) : M → ℝ) =ᵐ[_] _
  filter_upwards [Lp.coeFn_add A (Lp.const 2 (normalizedChartVolume g e) (deriv φ 0)),
    (derivativeShift_lipschitz φ L hL).coeFn_compLp (derivativeShift_zero φ) u,
    Lp.coeFn_const (p := 2) (μ := normalizedChartVolume g e) (c := deriv φ 0)] with p ha hs hc
  rw [ha]
  change A p + (Lp.const 2 (normalizedChartVolume g e) (deriv φ 0)) p = deriv φ (u p)
  dsimp only [A]
  rw [hs, hc]
  change (deriv φ (u p) - deriv φ 0) + deriv φ 0 = deriv φ (u p)
  ring

omit [T2Space M] in
/-- The actual scalar derivative bound gives the actual AE bound needed by the measurable multiplier constructor. -/
theorem derivativeLp_bound (φ : ℝ → ℝ) (L : ℝ≥0) (hL : LipschitzWith L (deriv φ))
    (K : ℝ) (hb : ∀ x, |deriv φ x| ≤ K) (u : Lp ℝ 2 (normalizedChartVolume g e)) :
    ∀ᵐ p ∂normalizedChartVolume g e, |derivativeLp g e φ L hL u p| ≤ K := by
  filter_upwards [derivativeLp_readout g e φ L hL u] with p hp
  rw [hp]
  exact hb (u p)

omit [T2Space M] in
/-- Actual globally Lipschitz scalar calculus proves L2 continuity of the literal derivative coefficient. -/
theorem derivativeLp_tendsto (φ : ℝ → ℝ) (L : ℝ≥0) (hL : LipschitzWith L (deriv φ))
    (s : ℕ → Lp ℝ 2 (normalizedChartVolume g e)) (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hs : Tendsto s atTop (𝓝 u)) :
    Tendsto (fun n => derivativeLp g e φ L hL (s n)) atTop (𝓝 (derivativeLp g e φ L hL u)) := by
  have h := ((derivativeShift_lipschitz φ L hL).continuous_compLp (derivativeShift_zero φ)).tendsto u
  exact (h.comp hs).add_const (Lp.const 2 (normalizedChartVolume g e) (deriv φ 0))

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] in
private theorem smoothInclusion_readout (f : scalarAlgebra (E := E) (M := M)) :
    (smoothInclusion g e f : M → ℝ) =ᵐ[normalizedChartVolume g e] (f : M → ℝ) :=
  ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := normalizedChartVolume g e) (f : C(M, ℝ))

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] in
private theorem derivativeLp_on_smooth (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (L : ℝ≥0) (hL : LipschitzWith L (deriv φ)) (f : scalarAlgebra (E := E) (M := M)) :
    derivativeLp g e φ L hL (smoothInclusion g e f) =
      smoothInclusion g e (smoothComposition (deriv φ) (contDiff_infty_iff_deriv.mp hφ).2 f) := by
  apply Lp.ext
  filter_upwards [derivativeLp_readout g e φ L hL (smoothInclusion g e f),
    smoothInclusion_readout g e f,
    smoothInclusion_readout g e (smoothComposition (deriv φ) (contDiff_infty_iff_deriv.mp hφ).2 f)]
    with p hc hf hh
  rw [hc, hh]
  change deriv φ (smoothInclusion g e f p) = deriv φ ((f : M → ℝ) p)
  rw [hf]

private def sv (f : scalarAlgebra (E := E) (M := M)) : energyHilbert g e :=
  ((smoothEnergyVector g e f : EnergyVector (actualOperator g e)) : energyHilbert g e)

set_option backward.isDefEq.respectTransparency false in
private theorem smoothVector_surjective : Function.Surjective (smoothEnergyVector g e) := by
  intro a
  obtain ⟨f, hf⟩ := a.value.property
  refine ⟨f, ?_⟩
  apply EnergyVector.ext
  apply Subtype.ext
  exact hf

set_option backward.isDefEq.respectTransparency false in
private theorem exists_energy_smooth_approximation (u : energyHilbert g e) :
    ∃ f : ℕ → scalarAlgebra (E := E) (M := M), Tendsto (fun n => sv g e (f n)) atTop (𝓝 u) := by
  have hd : DenseRange (sv g e) := UniformSpace.Completion.denseRange_coe.comp
    (smoothVector_surjective g e).denseRange
    (UniformSpace.Completion.toComplL : EnergyVector (actualOperator g e) →L[ℝ] energyHilbert g e).continuous
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp (hd u)
  choose f hf using hs
  exact ⟨f, hlim.congr' (Eventually.of_forall fun n => (hf n).symm)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual smooth metric chain law becomes an exact identity in the constructed field Hilbert space. -/
theorem completedGradient_smooth_chain (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (f : scalarAlgebra (E := E) (M := M)) :
    completedGradient g e ((smoothEnergyVector g e (smoothComposition φ hφ f) :
        EnergyVector (actualOperator g e)) : energyHilbert g e) =
      smoothMultiplier g e (smoothComposition (deriv φ) (contDiff_infty_iff_deriv.mp hφ).2 f)
        (completedGradient g e ((smoothEnergyVector g e f :
          EnergyVector (actualOperator g e)) : energyHilbert g e)) := by
  rw [completedGradient_on_smooth, completedGradient_on_smooth]
  let U : MetricField g e := ⟨⟨FiniteModelRiemannianGradient.globalGradient g (f : M → ℝ),
    FiniteModelRiemannianGradient.globalGradient_contMDiff g _ f.property⟩⟩
  let V : MetricField g e := ⟨⟨FiniteModelRiemannianGradient.globalGradient g
      (smoothComposition φ hφ f : M → ℝ),
    FiniteModelRiemannianGradient.globalGradient_contMDiff g _ (smoothComposition φ hφ f).property⟩⟩
  have hU : gradientImage g e f = fieldInclusion g e U := rfl
  have hV : gradientImage g e (smoothComposition φ hφ f) = fieldInclusion g e V := rfl
  rw [hV, hU, smoothMultiplier_fieldInclusion]
  apply congrArg (fieldInclusion g e)
  apply MetricField.ext
  ext p
  change FiniteModelRiemannianGradient.globalGradient g (φ ∘ (f : M → ℝ)) p =
    deriv φ ((f : M → ℝ) p) • FiniteModelRiemannianGradient.globalGradient g (f : M → ℝ) p
  exact FiniteModelGradientComposition.globalGradient_comp g φ hφ _ f.property p

set_option backward.isDefEq.respectTransparency false in
private theorem norm_energy_le_images (u : energyHilbert g e) :
    ‖u‖ ≤ ‖energyInclusion g e u‖ + ‖completedGradient g e u‖ := by
  have h := completedGradient_norm_sq g e u
  dsimp only [dirichletEnergy] at h
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  nlinarith only [h, mul_nonneg (norm_nonneg (energyInclusion g e u)) (norm_nonneg (completedGradient g e u))]

set_option backward.isDefEq.respectTransparency false in
private theorem energy_cauchy_of_images (s : ℕ → energyHilbert g e)
    (hI : CauchySeq (fun n => energyInclusion g e (s n)))
    (hD : CauchySeq (fun n => completedGradient g e (s n))) : CauchySeq s := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨NI, hNI⟩ := Metric.cauchySeq_iff.mp hI (ε / 2) (half_pos hε)
  obtain ⟨ND, hND⟩ := Metric.cauchySeq_iff.mp hD (ε / 2) (half_pos hε)
  refine ⟨max NI ND, ?_⟩
  intro m hm n hn
  have hi : ‖energyInclusion g e (s m - s n)‖ < ε / 2 := by
    rw [map_sub]
    simpa only [dist_eq_norm] using hNI m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
  have hd : ‖completedGradient g e (s m - s n)‖ < ε / 2 := by
    rw [map_sub]
    simpa only [dist_eq_norm] using hND m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
  have hb := norm_energy_le_images g e (s m - s n)
  rw [dist_eq_norm]
  linarith only [hi, hd, hb]

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] in
private theorem compositionLp_on_smooth (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hz : φ 0 = 0)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ x, |deriv φ x| ≤ K) (f : scalarAlgebra (E := E) (M := M)) :
    compositionLp g e φ hφ hz K hK hb (smoothInclusion g e f) =
      smoothInclusion g e (smoothComposition φ hφ f) := by
  apply Lp.ext
  filter_upwards [compositionLp_coeFn g e φ hφ hz K hK hb (smoothInclusion g e f),
    smoothInclusion_readout g e f, smoothInclusion_readout g e (smoothComposition φ hφ f)] with p hc hf hh
  rw [hc, hh]
  change φ (smoothInclusion g e f p) = φ ((f : M → ℝ) p)
  rw [hf]

set_option backward.isDefEq.respectTransparency false in
/-- Actual smooth energy density, genuine multiplier limits and energy completeness prove the exact completed chain. -/
theorem completedGradient_composition (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hz : φ 0 = 0)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ x, |deriv φ x| ≤ K)
    (L : ℝ≥0) (hL : LipschitzWith L (deriv φ)) (u : energyHilbert g e) :
    completedGradient g e (compositionEnergy g e φ hφ hz K hK hb u) =
      boundedMultiplier g e K hK (derivativeLp g e φ L hL (energyInclusion g e u))
        (derivativeLp_bound g e φ L hL K hb (energyInclusion g e u)) (completedGradient g e u) := by
  obtain ⟨f, hf⟩ := exists_energy_smooth_approximation g e u
  let d : ℕ → scalarAlgebra (E := E) (M := M) :=
    fun n => smoothComposition (deriv φ) (contDiff_infty_iff_deriv.mp hφ).2 (f n)
  let t : ℕ → energyHilbert g e := fun n => sv g e (smoothComposition φ hφ (f n))
  let c := derivativeLp g e φ L hL (energyInclusion g e u)
  have hc : ∀ᵐ p ∂normalizedChartVolume g e, |c p| ≤ K := derivativeLp_bound g e φ L hL K hb _
  let action := boundedMultiplier g e K hK c hc
  have hI : Tendsto (fun n => smoothInclusion g e (f n)) atTop (𝓝 (energyInclusion g e u)) := by
    simpa only [Function.comp_def, sv, energyInclusion_on_smooth] using
      ((energyInclusion g e).continuous.tendsto u).comp hf
  have hcoeff : Tendsto (fun n => smoothInclusion g e (d n)) atTop (𝓝 c) := by
    have hh := derivativeLp_tendsto g e φ L hL (fun n => smoothInclusion g e (f n)) _ hI
    exact hh.congr' (Eventually.of_forall fun n => derivativeLp_on_smooth g e φ hφ L hL (f n))
  have hdBound : ∀ n p, |(d n : M → ℝ) p| ≤ K := fun n p => hb ((f n : M → ℝ) p)
  have hdNorm : ∀ n, ‖(d n : C(M, ℝ))‖ ≤ K := by
    intro n
    apply (ContinuousMap.norm_le _ hK).mpr
    intro p
    simpa only [Real.norm_eq_abs] using hdBound n p
  have hD : Tendsto (fun n => completedGradient g e (sv g e (f n))) atTop
      (𝓝 (completedGradient g e u)) := ((completedGradient g e).continuous.tendsto u).comp hf
  have hM : Tendsto (fun n => smoothMultiplier g e (d n) (completedGradient g e u)) atTop
      (𝓝 (action (completedGradient g e u))) :=
    boundedMultiplier_tendsto_of_smooth_approximation g e K hK c hc K hK d hdBound hcoeff _
  have hDn : Tendsto (fun n => ‖completedGradient g e (sv g e (f n)) - completedGradient g e u‖)
      atTop (𝓝 (0 : ℝ)) := by simpa only [sub_self, norm_zero] using (hD.sub_const (completedGradient g e u)).norm
  have hMn : Tendsto (fun n => ‖smoothMultiplier g e (d n) (completedGradient g e u) -
      action (completedGradient g e u)‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero] using (hM.sub_const (action (completedGradient g e u))).norm
  have herr : ∀ n, ‖smoothMultiplier g e (d n) (completedGradient g e (sv g e (f n))) -
      action (completedGradient g e u)‖ ≤
      K * ‖completedGradient g e (sv g e (f n)) - completedGradient g e u‖ +
      ‖smoothMultiplier g e (d n) (completedGradient g e u) - action (completedGradient g e u)‖ := by
    intro n
    calc
      _ ≤ ‖smoothMultiplier g e (d n) (completedGradient g e (sv g e (f n))) -
          smoothMultiplier g e (d n) (completedGradient g e u)‖ + _ := by
        simpa only [dist_eq_norm] using dist_triangle
          (smoothMultiplier g e (d n) (completedGradient g e (sv g e (f n))))
          (smoothMultiplier g e (d n) (completedGradient g e u)) (action (completedGradient g e u))
      _ ≤ _ := by
        apply add_le_add _ le_rfl
        rw [← map_sub]
        exact (smoothMultiplier_norm_le g e (d n) _).trans
          (mul_le_mul_of_nonneg_right (hdNorm n) (norm_nonneg _))
  have hfield : Tendsto (fun n => smoothMultiplier g e (d n) (completedGradient g e (sv g e (f n))))
      atTop (𝓝 (action (completedGradient g e u))) := by
    have hh := squeeze_zero_norm herr (by simpa only [mul_zero, add_zero] using (hDn.const_mul K).add hMn)
    simpa only [sub_add_cancel, zero_add] using hh.add_const (action (completedGradient g e u))
  have hDt : Tendsto (fun n => completedGradient g e (t n)) atTop (𝓝 (action (completedGradient g e u))) :=
    hfield.congr' (Eventually.of_forall fun n => (completedGradient_smooth_chain g e φ hφ (f n)).symm)
  have hcomp : Continuous (compositionLp g e φ hφ hz K hK hb) :=
    (scalar_lipschitz φ hφ K hK hb).continuous_compLp hz
  have hIt : Tendsto (fun n => energyInclusion g e (t n)) atTop
      (𝓝 (compositionLp g e φ hφ hz K hK hb (energyInclusion g e u))) := by
    have hh := (hcomp.tendsto _).comp hI
    have he : ∀ n, compositionLp g e φ hφ hz K hK hb (smoothInclusion g e (f n)) =
        energyInclusion g e (t n) := by
      intro n
      dsimp only [t, sv]
      rw [energyInclusion_on_smooth]
      exact compositionLp_on_smooth g e φ hφ hz K hK hb (f n)
    exact hh.congr' (Eventually.of_forall he)
  obtain ⟨z, hzlim⟩ := cauchySeq_tendsto_of_complete (energy_cauchy_of_images g e t hIt.cauchySeq hDt.cauchySeq)
  have hIz := tendsto_nhds_unique (((energyInclusion g e).continuous.tendsto z).comp hzlim) hIt
  have heq : z = compositionEnergy g e φ hφ hz K hK hb u :=
    energyInclusion_injective g e (hIz.trans (compositionEnergy_image g e φ hφ hz K hK hb u).symm)
  have hDz := tendsto_nhds_unique (((completedGradient g e).continuous.tendsto z).comp hzlim) hDt
  rw [heq] at hDz
  exact hDz

/-- The exact completed chain gives its actual separate Dirichlet energy identity. -/
theorem compositionEnergy_dirichlet_eq (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hz : φ 0 = 0)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ x, |deriv φ x| ≤ K)
    (L : ℝ≥0) (hL : LipschitzWith L (deriv φ)) (u : energyHilbert g e) :
    dirichletEnergy g e (compositionEnergy g e φ hφ hz K hK hb u) =
      ‖boundedMultiplier g e K hK (derivativeLp g e φ L hL (energyInclusion g e u))
        (derivativeLp_bound g e φ L hL K hb (energyInclusion g e u)) (completedGradient g e u)‖ ^ 2 := by
  rw [← completedGradient_norm_sq, completedGradient_composition g e φ hφ hz K hK hb L hL u]

end NumStability.Geometry.Manifold.RiemannianCompletedGradientChain
