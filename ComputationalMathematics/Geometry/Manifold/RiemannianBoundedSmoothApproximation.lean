import ComputationalMathematics.Analysis.SpecialFunctions.SmoothBoundedClip
import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothContractionEnergy
import Mathlib.Topology.Sequences

/-!
# Actual uniformly bounded smooth L2 approximation for normalized metric volume

Actual smooth L2 density supplies a smooth
approximating sequence. Applying the literal smooth clip with delta_n=1/(n+1)
gives the SAME uniform bound C everywhere, derived from the clip formula. The
actual Lipschitz-two L2 composition bound and the actual delta error on [-C,C]
give L2 convergence. This includes C=0 and every original finite model dimension.

No clipping, approximation, uniform-bound or measure profile is supplied.
The original g, basis, normalized volume and L2 norm are retained. This does not
construct bounded measurable field multipliers or assert nonlinear gradient
chains, Fisher identities, graph-core or curvature consequences.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Manifold NNReal

namespace NumStability.Geometry.Manifold.RiemannianBoundedSmoothApproximation

open NumStability.Analysis.SpecialFunctions.SmoothBoundedClip
open SmoothScalarDensity RiemannianSmoothContractionEnergy RiemannianSmoothL2Core
open RiemannianLaplacianL2 RiemannianVolumeGluing RiemannianVolumeMass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]

/-- Literal smooth composition, reusing the already constructed smooth scalar composition. -/
def clippedSmooth (C δ : ℝ) (hδ : 0 < δ) (f : scalarAlgebra (E := E) (M := M)) :
    scalarAlgebra (E := E) (M := M) := smoothComposition (clip C δ) (clip_contDiff C hδ) f

omit [IsManifold (𝓘(ℝ, E)) ∞ M] in
/-- The actual bound holds at EVERY point, rather than merely outside an unspecified null set. -/
theorem clippedSmooth_bound {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (f : scalarAlgebra (E := E) (M := M)) (p : M) :
    |(clippedSmooth C δ hδ f : M → ℝ) p| ≤ C :=
  clip_abs_le hC hδ ((f : M → ℝ) p)

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [Nonempty M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e

private def clipLp (C δ : ℝ) (hδ : 0 < δ) :
    Lp ℝ 2 (normalizedChartVolume g e) → Lp ℝ 2 (normalizedChartVolume g e) :=
  (clip_lipschitz C hδ).compLp (clip_zero C δ)

omit [FiniteDimensional ℝ E] [T2Space M] [Nonempty M] [BorelSpace M] in
private theorem clipLp_readout (C δ : ℝ) (hδ : 0 < δ) (u : Lp ℝ 2 (normalizedChartVolume g e)) :
    (clipLp g e C δ hδ u : M → ℝ) =ᵐ[normalizedChartVolume g e] fun p => clip C δ (u p) :=
  (clip_lipschitz C hδ).coeFn_compLp (clip_zero C δ) u

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] in
private theorem smoothInclusion_readout (f : scalarAlgebra (E := E) (M := M)) :
    (smoothInclusion g e f : M → ℝ) =ᵐ[normalizedChartVolume g e] (f : M → ℝ) :=
  ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := normalizedChartVolume g e) (f : C(M, ℝ))

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] in
private theorem clipLp_on_smooth (C δ : ℝ) (hδ : 0 < δ)
    (f : scalarAlgebra (E := E) (M := M)) :
    clipLp g e C δ hδ (smoothInclusion g e f) = smoothInclusion g e (clippedSmooth C δ hδ f) := by
  apply Lp.ext
  filter_upwards [clipLp_readout g e C δ hδ (smoothInclusion g e f),
    smoothInclusion_readout g e f, smoothInclusion_readout g e (clippedSmooth C δ hδ f)]
    with p hc hf hh
  rw [hc, hh]
  change clip C δ (smoothInclusion g e f p) = clip C δ ((f : M → ℝ) p)
  rw [hf]

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] in
private theorem clipLp_error_on_bounded (C δ : ℝ) (hδ : 0 < δ)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C) :
    ‖clipLp g e C δ hδ u - u‖ ≤ δ := by
  have hae : ∀ᵐ p ∂normalizedChartVolume g e, ‖(clipLp g e C δ hδ u - u) p‖ ≤ δ := by
    filter_upwards [Lp.coeFn_sub (clipLp g e C δ hδ u) u, clipLp_readout g e C δ hδ u, hu]
      with p hs hc hb
    rw [hs, Pi.sub_apply, hc]
    simpa only [Real.norm_eq_abs] using clip_error_le hδ hb
  have he := Lp.norm_le_of_ae_bound hδ.le hae
  simpa [measureUnivNNReal] using he

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] in
/-- The genuine scalar clip bounds derive the actual normalized-volume L2 approximation estimate. -/
theorem clippedSmooth_l2_error (C δ : ℝ) (hδ : 0 < δ)
    (f : scalarAlgebra (E := E) (M := M)) (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C) :
    ‖smoothInclusion g e (clippedSmooth C δ hδ f) - u‖ ≤
      2 * ‖smoothInclusion g e f - u‖ + δ := by
  have hl := (clip_lipschitz C hδ).norm_compLp_sub_le (clip_zero C δ) (smoothInclusion g e f) u
  change ‖clipLp g e C δ hδ (smoothInclusion g e f) - clipLp g e C δ hδ u‖ ≤
    2 * ‖smoothInclusion g e f - u‖ at hl
  rw [clipLp_on_smooth] at hl
  calc
    _ ≤ ‖smoothInclusion g e (clippedSmooth C δ hδ f) - clipLp g e C δ hδ u‖ +
        ‖clipLp g e C δ hδ u - u‖ := by
      simpa only [dist_eq_norm] using dist_triangle
        (smoothInclusion g e (clippedSmooth C δ hδ f)) (clipLp g e C δ hδ u) u
    _ ≤ _ := add_le_add hl (clipLp_error_on_bounded g e C δ hδ u hu)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_actual_smooth_l2_approximation (u : Lp ℝ 2 (normalizedChartVolume g e)) :
    ∃ f : ℕ → scalarAlgebra (E := E) (M := M),
      Tendsto (fun n => smoothInclusion g e (f n)) atTop (𝓝 u) := by
  have hd : DenseRange (smoothInclusion g e) := normalizedChartVolume_smooth_toLp_denseRange g e
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp (hd u)
  choose f hf using hs
  exact ⟨f, hlim.congr' (Eventually.of_forall fun n => (hf n).symm)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Actual smooth density and literal clips produce smooth L2 approximants with the SAME pointwise bound C. -/
theorem exists_bounded_smooth_approximation (C : ℝ) (hC : 0 ≤ C)
    (u : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C) :
    ∃ f : ℕ → scalarAlgebra (E := E) (M := M),
      (∀ n p, |(f n : M → ℝ) p| ≤ C) ∧
      Tendsto (fun n => smoothInclusion g e (f n)) atTop (𝓝 u) := by
  obtain ⟨s, hs⟩ := exists_actual_smooth_l2_approximation g e u
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ : ∀ n, 0 < δ n := by intro n; dsimp [δ]; positivity
  refine ⟨fun n => clippedSmooth C (δ n) (hδ n) (s n),
    (fun n p => clippedSmooth_bound hC (hδ n) (s n) p), ?_⟩
  have hnorm : Tendsto (fun n => ‖smoothInclusion g e (s n) - u‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero] using (hs.sub_const u).norm
  have hdelta : Tendsto δ atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have herr : Tendsto (fun n => smoothInclusion g e (clippedSmooth C (δ n) (hδ n) (s n)) - u)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => clippedSmooth_l2_error g e C (δ n) (hδ n) (s n) u hu)
    simpa only [mul_zero, add_zero] using (hnorm.const_mul 2).add hdelta
  simpa only [sub_add_cancel, zero_add] using herr.add_const u

set_option backward.isDefEq.respectTransparency false in
/-- Every bounded measurable scalar obtains its actual L2 class and genuinely uniformly bounded smooth approximants. -/
theorem exists_bounded_smooth_approximation_of_aeStronglyMeasurable (C : ℝ) (hC : 0 ≤ C)
    (h : M → ℝ) (hmeas : AEStronglyMeasurable h (normalizedChartVolume g e))
    (hb : ∀ᵐ p ∂normalizedChartVolume g e, |h p| ≤ C) :
    ∃ u : Lp ℝ 2 (normalizedChartVolume g e), (u : M → ℝ) =ᵐ[normalizedChartVolume g e] h ∧
      ∃ f : ℕ → scalarAlgebra (E := E) (M := M),
        (∀ n p, |(f n : M → ℝ) p| ≤ C) ∧
        Tendsto (fun n => smoothInclusion g e (f n)) atTop (𝓝 u) := by
  have hmem : MemLp h (2 : ℝ≥0∞) (normalizedChartVolume g e) :=
    MemLp.of_bound hmeas _ (hb.mono fun p hp => by simpa only [Real.norm_eq_abs] using hp)
  let u := hmem.toLp h
  have hu : (u : M → ℝ) =ᵐ[normalizedChartVolume g e] h := hmem.coeFn_toLp
  have hbound : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ C := by
    filter_upwards [hu, hb] with p hp hq
    rw [hp]
    exact hq
  exact ⟨u, hu, exists_bounded_smooth_approximation g e C hC u hbound⟩

end NumStability.Geometry.Manifold.RiemannianBoundedSmoothApproximation
