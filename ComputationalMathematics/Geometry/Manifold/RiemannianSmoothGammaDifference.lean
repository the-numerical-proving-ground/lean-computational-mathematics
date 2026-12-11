import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothGammaGraphControl
import Mathlib.Tactic.Linarith

/-!
# Actual differences of smooth Gamma classes

Actual metric Cauchy--Schwarz and normalized scalar-L2
pairings turn control of Gamma(f-h) into control of Gamma(f)-Gamma(h).
The final fourth-power inequality uses the actual scalar-difference graph bound
and a factor involving the two Gamma-class norms. The checked parent bounds
the squares of those individual norms by the original scalar/Laplacian graph norms. No Gamma convergence, chain rule,
regularity or approximation callback is assumed. The metric, measure and all
existing norms are unchanged, including empty coordinate families.

These estimates alone do not construct uniformly bounded graph approximants
or establish reciprocal closure, Fisher time differentiation or LSI.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace NumStability.Geometry.Manifold.RiemannianSmoothGammaDifference

open SmoothScalarDensity FiniteModelMetricBochner FiniteModelRiemannianGradient
open FiniteModelLaplacianCalculus RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianLaplacianL2 RiemannianLaplacianSmoothLinear
open FiniteModelUnitTangentCompactness RiemannianSmoothGammaGraphControl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [CompactSpace M] [Nonempty M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) :=
  normalizedChartVolume_probability g e

set_option backward.isDefEq.respectTransparency false in
private def metricBilinear (p : M) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  (ContinuousLinearMap.coeLM ℝ).comp
    (g.inner p : E →L[ℝ] E →L[ℝ] ℝ).toLinearMap

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem metric_nonneg (p : M) (v : E) : 0 ≤ g.inner p v v := by
  by_cases hv : v = 0
  · simp only [hv, map_zero]
    exact le_rfl
  · exact (g.pos p v hv).le

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem metric_cauchy_sq (p : M) (u v : E) :
    (g.inner p u v) ^ 2 ≤ g.inner p u u * g.inner p v v := by
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := metricBilinear g p
  change (B u v) ^ 2 ≤ B u u * B v v
  by_cases hv : v = 0
  · simpa only [hv, map_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (le_refl (0 : ℝ))
  have hc : 0 < B v v := g.pos p v hv
  let t := B u v / B v v
  have ht : t * B v v = B u v := div_mul_cancel₀ _ hc.ne'
  have hq := metric_nonneg g p (u - t • v)
  change (0 : ℝ) ≤ B (u - t • v) (u - t • v) at hq
  have hs : B v u = B u v := g.symm p v u
  simp only [map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hs] at hq
  have hmul := mul_nonneg hq hc.le
  rw [← ht] at hmul ⊢
  nlinarith only [hmul]

set_option backward.isDefEq.respectTransparency false in
omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem gradient_sub (f h : scalarAlgebra (E := E) (M := M)) (p : M) :
    globalGradient g (f - h : scalarAlgebra (E := E) (M := M)) p =
      globalGradient g f p - globalGradient g h p := by
  have he : ((f - h : scalarAlgebra (E := E) (M := M)) : M → ℝ) =
      (f : M → ℝ) + fun x => (-1 : ℝ) * (h : M → ℝ) x := by
    funext x
    change (f : M → ℝ) x - (h : M → ℝ) x =
      (f : M → ℝ) x + (-1 : ℝ) * (h : M → ℝ) x
    ring
  rw [he]
  erw [globalGradient_add g (f : M → ℝ) (fun x => (-1 : ℝ) * (h : M → ℝ) x)
    f.property (contMDiff_const.mul h.property) p,
    globalGradient_const_mul g (-1) (h : M → ℝ) h.property p]
  simp only [neg_one_smul, sub_eq_add_neg]

set_option backward.isDefEq.respectTransparency false in
omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
/-- The actual pointwise metric difference inequality, without a replacement
inner-product or norm instance on the tangent space. -/
theorem gamma_difference_sq_le (f h : scalarAlgebra (E := E) (M := M)) (p : M) :
    (gamma g f f p - gamma g h h p) ^ 2 ≤
      2 * gamma g (f - h : scalarAlgebra (E := E) (M := M)) (f - h) p *
        (gamma g f f p + gamma g h h p) := by
  let a : E := globalGradient g f p
  let b : E := globalGradient g h p
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := metricBilinear g p
  have hs : B b a = B a b := g.symm p b a
  have hnonneg : 0 ≤ B (a - b) (a - b) := metric_nonneg g p (a - b)
  have hplus : B (a + b) (a + b) ≤ 2 * (B a a + B b b) := by
    have hn := hnonneg
    simp only [map_sub, LinearMap.sub_apply, hs] at hn
    simp only [map_add, LinearMap.add_apply, hs]
    nlinarith only [hn]
  have he : B a a - B b b = B (a - b) (a + b) := by
    simp only [map_sub, map_add, LinearMap.sub_apply, hs]
    ring
  have hcs : (B (a - b) (a + b)) ^ 2 ≤ B (a - b) (a - b) * B (a + b) (a + b) :=
    metric_cauchy_sq g p (a - b) (a + b)
  change (g.inner p a a - g.inner p b b) ^ 2 ≤
    2 * g.inner p (globalGradient g (f - h : scalarAlgebra (E := E) (M := M)) p)
      (globalGradient g (f - h : scalarAlgebra (E := E) (M := M)) p) *
        (g.inner p a a + g.inner p b b)
  rw [gradient_sub]
  change (B a a - B b b) ^ 2 ≤ 2 * B (a - b) (a - b) * (B a a + B b b)
  rw [he]
  calc
    _ ≤ B (a - b) (a - b) * B (a + b) (a + b) := hcs
    _ ≤ B (a - b) (a - b) * (2 * (B a a + B b b)) :=
      mul_le_mul_of_nonneg_left hplus hnonneg
    _ = _ := by ring

omit [T2Space M] in
private theorem cint (F : M → ℝ) (hF : Continuous F) :
    Integrable F (normalizedChartVolume g e) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [T2Space M] in
/-- A genuine scalar-L2 pairing turns Gamma of the scalar difference into
control of the DIFFERENCE of the two actual Gamma-L2 classes. -/
theorem gammaClass_sub_norm_sq_le (f h : scalarAlgebra (E := E) (M := M)) :
    ‖gammaClass g e f - gammaClass g e h‖ ^ 2 ≤
      2 * ‖gammaClass g e (f - h)‖ * (‖gammaClass g e f‖ + ‖gammaClass g e h‖) := by
  have hDiff : ‖gammaClass g e f - gammaClass g e h‖ ^ 2 =
      ∫ p, (gamma g f f p - gamma g h h p) ^ 2 ∂normalizedChartVolume g e := by
    have he : gammaClass g e f - gammaClass g e h =
        smoothInclusion g e (smoothGamma g f f - smoothGamma g h h) :=
      (LinearMap.map_sub (smoothInclusion g e) _ _).symm
    rw [he, ← real_inner_self_eq_norm_sq, inner_smoothInclusion]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by
      change (gamma g f f p - gamma g h h p) * (gamma g f f p - gamma g h h p) =
        (gamma g f f p - gamma g h h p) ^ 2
      ring
  have hInner : inner ℝ (gammaClass g e (f - h)) (gammaClass g e f + gammaClass g e h) =
      ∫ p, gamma g (f - h : scalarAlgebra (E := E) (M := M)) (f - h) p *
        (gamma g f f p + gamma g h h p) ∂normalizedChartVolume g e := by
    change inner ℝ (smoothInclusion g e (smoothGamma g (f - h) (f - h)))
      (smoothInclusion g e (smoothGamma g f f) + smoothInclusion g e (smoothGamma g h h)) = _
    rw [← LinearMap.map_add (smoothInclusion g e) _ _, inner_smoothInclusion]
    rfl
  have hF : Continuous (gamma g f f) := (smoothGamma g f f : C(M, ℝ)).continuous
  have hH : Continuous (gamma g h h) := (smoothGamma g h h : C(M, ℝ)).continuous
  have hD : Continuous (gamma g (f - h : scalarAlgebra (E := E) (M := M)) (f - h)) :=
    (smoothGamma g (f - h) (f - h) : C(M, ℝ)).continuous
  have hi := integral_mono (cint g e _ ((hF.sub hH).pow 2))
    (cint g e _ ((continuous_const.mul hD).mul (hF.add hH)))
    (gamma_difference_sq_le g f h)
  have he : (∫ p, 2 * gamma g (f - h : scalarAlgebra (E := E) (M := M)) (f - h) p *
      (gamma g f f p + gamma g h h p) ∂normalizedChartVolume g e) =
        2 * inner ℝ (gammaClass g e (f - h)) (gammaClass g e f + gammaClass g e h) := by
    rw [hInner, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by ring
  erw [he] at hi
  calc
    _ = _ := hDiff
    _ ≤ 2 * inner ℝ (gammaClass g e (f - h)) (gammaClass g e f + gammaClass g e h) := hi
    _ ≤ 2 * (‖gammaClass g e (f - h)‖ * ‖gammaClass g e f + gammaClass g e h‖) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) (by norm_num)
    _ ≤ 2 * (‖gammaClass g e (f - h)‖ * (‖gammaClass g e f‖ + ‖gammaClass g e h‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)) (by norm_num)
    _ = _ := by ring

/-- A literal polynomial graph estimate for the difference of actual Gamma
classes, retaining arbitrary real scalar bounds and all curvature signs. -/
theorem gammaClass_sub_norm_fourth_le_graph
    (f h : scalarAlgebra (E := E) (M := M)) (R : ℝ)
    (hf : ∀ p, |(f : M → ℝ) p| ≤ R) (hh : ∀ p, |(h : M → ℝ) p| ≤ R) :
    ‖gammaClass g e f - gammaClass g e h‖ ^ 4 ≤
      4 * ((2 * R) ^ 2 *
        (11 * ‖smoothInclusion g e (smoothLaplacian g f) -
          smoothInclusion g e (smoothLaplacian g h)‖ ^ 2 +
          2 * |completedRicciLowerConstant g| *
            (‖smoothInclusion g e f - smoothInclusion g e h‖ *
              ‖smoothInclusion g e (smoothLaplacian g f) -
                smoothInclusion g e (smoothLaplacian g h)‖))) *
        (‖gammaClass g e f‖ + ‖gammaClass g e h‖) ^ 2 := by
  have H := gammaClass_sub_norm_sq_le g e f h
  have hS : 0 ≤ ‖gammaClass g e f‖ + ‖gammaClass g e h‖ :=
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hright : 0 ≤ 2 * ‖gammaClass g e (f - h)‖ *
      (‖gammaClass g e f‖ + ‖gammaClass g e h‖) := by positivity
  have hsq := mul_le_mul H H (sq_nonneg _) hright
  have hG := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (gammaClass_difference_norm_sq_le_graph g e f h R hf hh)
      (by norm_num : (0 : ℝ) ≤ 4))
    (sq_nonneg (‖gammaClass g e f‖ + ‖gammaClass g e h‖))
  calc
    _ = (‖gammaClass g e f - gammaClass g e h‖ ^ 2) *
        (‖gammaClass g e f - gammaClass g e h‖ ^ 2) := by ring
    _ ≤ _ := hsq
    _ = 4 * ‖gammaClass g e (f - h)‖ ^ 2 *
        (‖gammaClass g e f‖ + ‖gammaClass g e h‖) ^ 2 := by ring
    _ ≤ _ := hG

end NumStability.Geometry.Manifold.RiemannianSmoothGammaDifference
