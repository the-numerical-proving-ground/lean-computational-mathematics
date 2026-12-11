import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothContractionEnergy
import ComputationalMathematics.Geometry.Manifold.RiemannianEnergyPositivePart
import ComputationalMathematics.Analysis.InnerProductSpace.HilbertWeakStrongEnergyLimits
import Mathlib.Topology.Sequences

/-!
# Actual smooth scalar compositions in the completed metric energy space

For a genuine globally smooth scalar function
vanishing at zero with actual derivative bounded by K>=0, mean value constructs
the literal existing L2 composition map. Genuine smooth density and the actual
gradient chain identity bound the approximants' Dirichlet energies by K^2 and
their energy norms by K. Weak compactness, strong L2 image convergence and the
supporting-pairing limit construct the completed-energy representative and its
separate Dirichlet bound. No composition, approximation or energy-closure
profile, weak sequential compactness or new norm is assumed. This proves a
domain/contraction result, not a completed spatial-gradient or exact Fisher
chain identity.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Manifold NNReal

namespace NumStability.Geometry.Manifold.RiemannianSmoothCompositionEnergy

open SmoothScalarDensity RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianLaplacianL2 RiemannianEnergyHilbert RiemannianEnergyPositivePart
open RiemannianSmoothContractionEnergy FiniteModelRiemannianGradient FiniteModelGradientComposition
open FiniteModelNormalizedLaplacian
open NumStability.Analysis.InnerProductSpace.DirichletEnergyCompletion
open NumStability.Analysis.InnerProductSpace.HilbertWeakCompactness
open NumStability.Analysis.InnerProductSpace.HilbertWeakEnergyClosure

private theorem scalar_lipschitz (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ x : ℝ, |deriv φ x| ≤ K) :
    LipschitzWith ⟨K, hK⟩ φ := by
  apply lipschitzWith_of_nnNorm_deriv_le (hφ.differentiable (by simp))
  intro x
  change ‖deriv φ x‖ ≤ K
  simpa only [Real.norm_eq_abs] using hbound x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private def smoothVector (f : scalarAlgebra (E := E) (M := M)) : energyHilbert g e :=
  (smoothEnergyVector g e f : EnergyVector (actualOperator g e))

set_option backward.isDefEq.respectTransparency false in
private theorem smoothVector_surjective : Function.Surjective (smoothEnergyVector g e) := by
  intro a
  obtain ⟨f, hf⟩ := a.value.property
  refine ⟨f, ?_⟩
  apply EnergyVector.ext
  apply Subtype.ext
  exact hf

set_option backward.isDefEq.respectTransparency false in
private theorem exists_smooth_approximation (u : energyHilbert g e) :
    ∃ f : ℕ → scalarAlgebra (E := E) (M := M),
      Tendsto (fun n => smoothVector g e (f n)) atTop (𝓝 u) := by
  have hd : DenseRange (smoothVector g e) :=
    UniformSpace.Completion.denseRange_coe.comp
      (smoothVector_surjective g e).denseRange
      (UniformSpace.Completion.toComplL : EnergyVector (actualOperator g e) →L[ℝ]
        energyHilbert g e).continuous
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp (hd u)
  choose f hf using hs
  exact ⟨f, hlim.congr' (Eventually.of_forall fun n => (hf n).symm)⟩

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] in
private theorem smoothInclusion_ae (f : scalarAlgebra (E := E) (M := M)) :
    (smoothInclusion g e f : M → ℝ) =ᵐ[normalizedChartVolume g e] (f : M → ℝ) := by
  let : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e
  exact ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2)
    (μ := normalizedChartVolume g e) (f : C(M, ℝ))

/-- The actual existing L2 composition, whose Lipschitz premise is derived from the scalar derivative. -/
def compositionLp (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hz : φ 0 = 0)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ x : ℝ, |deriv φ x| ≤ K) :
    Lp ℝ 2 (normalizedChartVolume g e) → Lp ℝ 2 (normalizedChartVolume g e) :=
  (scalar_lipschitz φ hφ K hK hbound).compLp hz

omit [FiniteDimensional ℝ E] [T2Space M] [Nonempty M] [BorelSpace M] in
/-- The constructed composition has its literal almost-everywhere scalar readout. -/
theorem compositionLp_coeFn (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hz : φ 0 = 0)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ x : ℝ, |deriv φ x| ≤ K)
    (u : Lp ℝ 2 (normalizedChartVolume g e)) :
    (compositionLp g e φ hφ hz K hK hbound u : M → ℝ) =ᵐ[normalizedChartVolume g e]
      fun p => φ (u p) :=
  (scalar_lipschitz φ hφ K hK hbound).coeFn_compLp hz u

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] in
private theorem compositionLp_on_smooth (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hz : φ 0 = 0)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ x : ℝ, |deriv φ x| ≤ K)
    (f : scalarAlgebra (E := E) (M := M)) :
    compositionLp g e φ hφ hz K hK hbound (smoothInclusion g e f) =
      smoothInclusion g e (smoothComposition φ hφ f) := by
  apply Lp.ext
  filter_upwards [compositionLp_coeFn g e φ hφ hz K hK hbound (smoothInclusion g e f),
    smoothInclusion_ae g e f, smoothInclusion_ae g e (smoothComposition φ hφ f)] with p hc hf hh
  rw [hc, hh]
  change φ (smoothInclusion g e f p) = φ ((f : M → ℝ) p)
  rw [hf]

set_option backward.isDefEq.respectTransparency false in
private theorem smooth_dirichlet_bound (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ x : ℝ, |deriv φ x| ≤ K)
    (f : scalarAlgebra (E := E) (M := M)) :
    dirichletEnergy g e (smoothVector g e (smoothComposition φ hφ f)) ≤
      K ^ 2 * dirichletEnergy g e (smoothVector g e f) := by
  have hcf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ (φ ∘ (f : M → ℝ)) := hφ.contMDiff.comp f.property
  have hIc := (normalizedLaplacian_green_identity g e _ _ hcf hcf).2.1
  have hIf := (normalizedLaplacian_green_identity g e _ _ f.property f.property).2.1
  dsimp only [smoothVector]
  rw [dirichletEnergy_smooth, dirichletEnergy_smooth]
  calc
    _ ≤ ∫ p, K ^ 2 * g.inner p (globalGradient g (f : M → ℝ) p)
        (globalGradient g (f : M → ℝ) p) ∂normalizedChartVolume g e := by
      apply integral_mono hIc (hIf.const_mul (K ^ 2))
      intro p
      change g.inner p (globalGradient g (φ ∘ (f : M → ℝ)) p)
        (globalGradient g (φ ∘ (f : M → ℝ)) p) ≤ _
      rw [gradient_energy_comp g φ hφ (f : M → ℝ) f.property p]
      have hs : (deriv φ ((f : M → ℝ) p)) ^ 2 ≤ K ^ 2 := by
        have hb := (sq_le_sq₀ (abs_nonneg _) hK).mpr (hbound ((f : M → ℝ) p))
        simpa only [sq_abs] using hb
      have hfp := (f.property p).mdifferentiableAt (by simp)
      have hn := globalGradient_energy_nonneg g (f : M → ℝ) p hfp
      rw [← globalGradient_pairing g (f : M → ℝ) p hfp (globalGradient g (f : M → ℝ) p)] at hn
      exact mul_le_mul_of_nonneg_right hs hn
    _ = _ := integral_const_mul _ _

set_option backward.isDefEq.respectTransparency false in
private theorem smooth_norm_bound (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hz : φ 0 = 0)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ x : ℝ, |deriv φ x| ≤ K)
    (f : scalarAlgebra (E := E) (M := M)) :
    ‖smoothVector g e (smoothComposition φ hφ f)‖ ≤ K * ‖smoothVector g e f‖ := by
  have hmass : ‖smoothInclusion g e (smoothComposition φ hφ f)‖ ≤ K * ‖smoothInclusion g e f‖ := by
    rw [← compositionLp_on_smooth g e φ hφ hz K hK hbound f]
    exact (scalar_lipschitz φ hφ K hK hbound).norm_compLp_le hz _
  have hmassSq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mpr hmass
  rw [mul_pow] at hmassSq
  have he := smooth_dirichlet_bound g e φ hφ K hK hbound f
  unfold dirichletEnergy at he
  have hIc : energyInclusion g e (smoothVector g e (smoothComposition φ hφ f)) =
      smoothInclusion g e (smoothComposition φ hφ f) :=
    energyInclusion_on_smooth g e (smoothComposition φ hφ f)
  have hIf : energyInclusion g e (smoothVector g e f) = smoothInclusion g e f :=
    energyInclusion_on_smooth g e f
  rw [hIc, hIf] at he
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
  rw [mul_pow]
  nlinarith only [he, hmassSq]

set_option backward.isDefEq.respectTransparency false in
/-- Actual smooth density, strong L2 composition and genuine weak compactness prove the completed lift. -/
theorem exists_composition_energy (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hz : φ 0 = 0)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ x : ℝ, |deriv φ x| ≤ K) (u : energyHilbert g e) :
    ∃ z : energyHilbert g e,
      energyInclusion g e z = compositionLp g e φ hφ hz K hK hbound (energyInclusion g e u) ∧
      dirichletEnergy g e z ≤ K ^ 2 * dirichletEnergy g e u := by
  obtain ⟨f, hf⟩ := exists_smooth_approximation g e u
  let s : ℕ → energyHilbert g e := fun n => smoothVector g e (f n)
  let w : ℕ → energyHilbert g e := fun n => smoothVector g e (smoothComposition φ hφ (f n))
  have hs : Tendsto s atTop (𝓝 u) := hf
  have hI : Tendsto (fun n => smoothInclusion g e (f n)) atTop (𝓝 (energyInclusion g e u)) := by
    simpa only [Function.comp_def, s, smoothVector, energyInclusion_on_smooth] using
      ((energyInclusion g e).continuous.tendsto u).comp hs
  have hstrong : Tendsto (fun n => energyInclusion g e (w n)) atTop
      (𝓝 (compositionLp g e φ hφ hz K hK hbound (energyInclusion g e u))) := by
    have hc := ((scalar_lipschitz φ hφ K hK hbound).continuous_compLp hz).tendsto
      (energyInclusion g e u) |>.comp hI
    have he : ∀ n, energyInclusion g e (w n) =
        compositionLp g e φ hφ hz K hK hbound (smoothInclusion g e (f n)) := by
      intro n
      dsimp only [w, smoothVector]
      rw [energyInclusion_on_smooth]
      exact (compositionLp_on_smooth g e φ hφ hz K hK hbound (f n)).symm
    exact hc.congr' (Eventually.of_forall fun n => (he n).symm)
  have hnorm : ∀ n, ‖w n‖ ≤ K * ‖s n‖ :=
    fun n => smooth_norm_bound g e φ hφ hz K hK hbound (f n)
  have hbounded : ∀ᶠ n in atTop, ‖w n‖ ≤ K * (‖u‖ + 1) := by
    have hb := (tendsto_order.mp hs.norm).2 (‖u‖ + 1) (by linarith)
    filter_upwards [hb] with n hn
    exact (hnorm n).trans (mul_le_mul_of_nonneg_left hn.le hK)
  have henergy : ∀ n, dirichletEnergy g e (w n) ≤ K ^ 2 * dirichletEnergy g e (s n) :=
    fun n => smooth_dirichlet_bound g e φ hφ K hK hbound (f n)
  have henergy_lim : Tendsto (fun n => K ^ 2 * dirichletEnergy g e (s n)) atTop
      (𝓝 (K ^ 2 * dirichletEnergy g e u)) :=
    ((hs.norm.pow 2).sub ((((energyInclusion g e).continuous.tendsto u).comp hs).norm.pow 2)).const_mul _
  obtain ⟨z, _hz, hcluster⟩ := exists_weakCluster_mem_ball atTop w (K * (‖u‖ + 1)) hbounded
  obtain ⟨U, hU, hweak⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  have hstrongU := hstrong.mono_left hU
  have himage := image_eq_of_weak_strong_tendsto (U : Filter ℕ) (energyInclusion g e) w z
    (compositionLp g e φ hφ hz K hK hbound (energyInclusion g e u)) hweak hstrongU
  have hinner := tendsto_inner_of_weakRiesz (U : Filter ℕ) w z z hweak
  have hlim : Tendsto (fun n => 2 * inner ℝ (w n) z - ‖z‖ ^ 2 -
      ‖energyInclusion g e (w n)‖ ^ 2) (U : Filter ℕ)
      (𝓝 (2 * inner ℝ z z - ‖z‖ ^ 2 -
        ‖compositionLp g e φ hφ hz K hK hbound (energyInclusion g e u)‖ ^ 2)) :=
    ((tendsto_const_nhds.mul hinner).sub tendsto_const_nhds).sub (hstrongU.norm.pow 2)
  have hsupport : ∀ᶠ n in (U : Filter ℕ),
      2 * inner ℝ (w n) z - ‖z‖ ^ 2 - ‖energyInclusion g e (w n)‖ ^ 2 ≤
        K ^ 2 * dirichletEnergy g e (s n) := by
    apply Eventually.of_forall
    intro n
    have hsq := sq_nonneg ‖w n - z‖
    rw [norm_sub_sq_real] at hsq
    have he := henergy n
    dsimp only [dirichletEnergy] at he ⊢
    linarith only [hsq, he]
  have hlimit := le_of_tendsto_of_tendsto hlim (henergy_lim.mono_left hU) hsupport
  rw [real_inner_self_eq_norm_sq] at hlimit
  refine ⟨z, himage, ?_⟩
  change ‖z‖ ^ 2 - ‖energyInclusion g e z‖ ^ 2 ≤ K ^ 2 * dirichletEnergy g e u
  rw [himage]
  linarith only [hlimit]

/-- The actual completed-energy composition chosen from the proved existence theorem. -/
def compositionEnergy (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hz : φ 0 = 0)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ x : ℝ, |deriv φ x| ≤ K) (u : energyHilbert g e) :
    energyHilbert g e := Classical.choose (exists_composition_energy g e φ hφ hz K hK hbound u)

/-- The constructed energy vector represents the literal actual L2 scalar composition. -/
theorem compositionEnergy_image (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hz : φ 0 = 0)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ x : ℝ, |deriv φ x| ≤ K) (u : energyHilbert g e) :
    energyInclusion g e (compositionEnergy g e φ hφ hz K hK hbound u) =
      compositionLp g e φ hφ hz K hK hbound (energyInclusion g e u) :=
  (Classical.choose_spec (exists_composition_energy g e φ hφ hz K hK hbound u)).1

/-- The separate actual Dirichlet energy obeys the genuine K-squared bound. -/
theorem compositionEnergy_dirichlet_le (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hz : φ 0 = 0)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ x : ℝ, |deriv φ x| ≤ K) (u : energyHilbert g e) :
    dirichletEnergy g e (compositionEnergy g e φ hφ hz K hK hbound u) ≤
      K ^ 2 * dirichletEnergy g e u :=
  (Classical.choose_spec (exists_composition_energy g e φ hφ hz K hK hbound u)).2

set_option backward.isDefEq.respectTransparency false in
/-- The original completed-energy norm has the derived K bound, including K=0. -/
theorem compositionEnergy_norm_le (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hz : φ 0 = 0)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ x : ℝ, |deriv φ x| ≤ K) (u : energyHilbert g e) :
    ‖compositionEnergy g e φ hφ hz K hK hbound u‖ ≤ K * ‖u‖ := by
  have hn : ‖compositionLp g e φ hφ hz K hK hbound (energyInclusion g e u)‖ ≤
      K * ‖energyInclusion g e u‖ :=
    (scalar_lipschitz φ hφ K hK hbound).norm_compLp_le hz _
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mpr hn
  rw [mul_pow] at hsq
  have he := compositionEnergy_dirichlet_le g e φ hφ hz K hK hbound u
  unfold dirichletEnergy at he
  rw [compositionEnergy_image] at he
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
  rw [mul_pow]
  nlinarith only [he, hsq]

end NumStability.Geometry.Manifold.RiemannianSmoothCompositionEnergy
