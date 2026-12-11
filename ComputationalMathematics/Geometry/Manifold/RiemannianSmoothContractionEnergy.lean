import ComputationalMathematics.Geometry.Manifold.FiniteModelGradientComposition
import ComputationalMathematics.Geometry.Manifold.RiemannianEnergyHilbert
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Integrated smooth scalar contractions for actual metric energy

The ordinary scalar derivative bound and normalization at zero give contraction
of the actual smooth L2 inclusion. Independently, the actual metric gradient
chain rule gives contraction of the gradient-energy integral, with BOTH
integrabilities derived from the genuine normalized Green theorem. Combining
these two separate bounds with the checked energy-norm identity gives the
smooth energy-vector norm bound. All measures, metrics and original model/L2
norms are the existing actual ones, including finite model dimension zero.
No completed-form truncation closure or pointwise Markov property is asserted.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set MeasureTheory
open scoped Topology ContDiff ENNReal Manifold

namespace NumStability.Geometry.Manifold.RiemannianSmoothContractionEnergy

open SmoothScalarDensity RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianLaplacianL2 RiemannianEnergyHilbert FiniteModelNormalizedLaplacian
open FiniteModelRiemannianGradient FiniteModelGradientComposition

/-- The genuine mean value theorem supplies the scalar norm bound. -/
theorem abs_comp_le_abs (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hzero : φ 0 = 0) (hbound : ∀ r : ℝ, |deriv φ r| ≤ 1) (r : ℝ) :
    |φ r| ≤ |r| := by
  have h : ‖φ r - φ 0‖ ≤ (1 : ℝ) * ‖r - 0‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x (_ : x ∈ (univ : Set ℝ)) => hφ.differentiable (by simp) x)
      (fun x (_ : x ∈ (univ : Set ℝ)) => by
        simpa only [Real.norm_eq_abs] using hbound x)
      convex_univ (mem_univ 0) (mem_univ r)
  simpa only [hzero, sub_zero, one_mul, Real.norm_eq_abs] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

/-- The literal scalar composition as an existing smooth scalar function. -/
def smoothComposition (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (f : scalarAlgebra (E := E) (M := M)) : scalarAlgebra (E := E) (M := M) :=
  ⟨⟨φ ∘ (f : M → ℝ), hφ.continuous.comp (f : C(M, ℝ)).continuous⟩,
    hφ.contMDiff.comp f.property⟩

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [Nonempty M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option backward.isDefEq.respectTransparency false in
/-- Actual normalized Green derives BOTH integrabilities; actual pointwise
gradient contraction then proves the separate gradient-energy inequality. -/
theorem gradient_energy_integral_comp_le (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hbound : ∀ r : ℝ, |deriv φ r| ≤ 1)
    (f : scalarAlgebra (E := E) (M := M)) :
    Integrable (fun p => g.inner p
      (globalGradient g (φ ∘ (f : M → ℝ)) p)
      (globalGradient g (φ ∘ (f : M → ℝ)) p)) (normalizedChartVolume g e) ∧
    Integrable (fun p => g.inner p
      (globalGradient g (f : M → ℝ) p)
      (globalGradient g (f : M → ℝ) p)) (normalizedChartVolume g e) ∧
    (∫ p, g.inner p (globalGradient g (φ ∘ (f : M → ℝ)) p)
      (globalGradient g (φ ∘ (f : M → ℝ)) p) ∂normalizedChartVolume g e) ≤
    (∫ p, g.inner p (globalGradient g (f : M → ℝ) p)
      (globalGradient g (f : M → ℝ) p) ∂normalizedChartVolume g e) := by
  have hcf : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ (φ ∘ (f : M → ℝ)) :=
    hφ.contMDiff.comp f.property
  have hIc := (normalizedLaplacian_green_identity g e _ _ hcf hcf).2.1
  have hIf := (normalizedLaplacian_green_identity g e _ _ f.property f.property).2.1
  refine ⟨hIc, hIf, integral_mono hIc hIf ?_⟩
  intro p
  exact gradient_energy_comp_le g φ hφ hbound (f : M → ℝ) f.property p

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] in
/-- Scalar normalization and its actual derivative bound contract the SAME
actual smooth L2 inclusion, using its genuine almost-everywhere readout. -/
theorem smoothInclusion_comp_norm_le (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hzero : φ 0 = 0) (hbound : ∀ r : ℝ, |deriv φ r| ≤ 1)
    (f : scalarAlgebra (E := E) (M := M)) :
    ‖smoothInclusion g e (smoothComposition φ hφ f)‖ ≤ ‖smoothInclusion g e f‖ := by
  let : IsProbabilityMeasure (normalizedChartVolume g e) :=
    normalizedChartVolume_probability g e
  change ‖ContinuousMap.toLp 2 (normalizedChartVolume g e) ℝ
      (smoothComposition φ hφ f : C(M, ℝ))‖ ≤
    ‖ContinuousMap.toLp 2 (normalizedChartVolume g e) ℝ (f : C(M, ℝ))‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2)
      (μ := normalizedChartVolume g e) (smoothComposition φ hφ f : C(M, ℝ)),
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2)
      (μ := normalizedChartVolume g e) (f : C(M, ℝ))] with p hcp hfp
  rw [hcp, hfp]
  change ‖φ ((f : C(M, ℝ)) p)‖ ≤ ‖(f : C(M, ℝ)) p‖
  simpa only [Real.norm_eq_abs] using abs_comp_le_abs φ hφ hzero hbound ((f : C(M, ℝ)) p)

set_option backward.isDefEq.respectTransparency false in
/-- The checked actual energy-norm identity combines the separate L2 and
gradient-energy contractions, without a completed-form closure assumption. -/
theorem smoothEnergyVector_comp_norm_le (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hzero : φ 0 = 0) (hbound : ∀ r : ℝ, |deriv φ r| ≤ 1)
    (f : scalarAlgebra (E := E) (M := M)) :
    ‖smoothEnergyVector g e (smoothComposition φ hφ f)‖ ≤ ‖smoothEnergyVector g e f‖ := by
  have hL2 := smoothInclusion_comp_norm_le g e φ hφ hzero hbound f
  have hmass :
      (∫ p, (smoothComposition φ hφ f : M → ℝ) p *
        (smoothComposition φ hφ f : M → ℝ) p ∂normalizedChartVolume g e) ≤
      (∫ p, (f : M → ℝ) p * (f : M → ℝ) p ∂normalizedChartVolume g e) := by
    rw [← inner_smoothInclusion g e, ← inner_smoothInclusion g e,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hL2
  have hgradient := (gradient_energy_integral_comp_le g e φ hφ hbound f).2.2
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [smoothEnergyVector_norm_sq, smoothEnergyVector_norm_sq]
  exact add_le_add hmass hgradient

end NumStability.Geometry.Manifold.RiemannianSmoothContractionEnergy
