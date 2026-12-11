import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothGradientFourthMoment
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Actual smooth Gamma classes controlled by the original graph norms

Actual normalized Green bounds the first gradient moment by the product of the
original scalar-L2 and Laplacian-L2 norms. The genuine curvature fourth-moment
estimate then controls the actual Gamma-L2 class and the Gamma-L2 class of
the scalar difference of two uniformly bounded smooth functions. No Gamma-L2 convergence or nonlinear-chain
profile is a premise. The finite-dimensional model, geometric measure and all
original norms are retained, including dimension zero and all curvature signs.

This quantitative estimate alone asserts no bounded graph-core approximation,
reciprocal-domain closure, Fisher time derivative, LSI or source acceptance.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace NumStability.Geometry.Manifold.RiemannianSmoothGammaGraphControl

open SmoothScalarDensity FiniteModelMetricBochner FiniteModelNormalizedLaplacian
open FiniteModelRiemannianLaplacian FiniteModelRiemannianGradient
open FiniteModelUnitTangentCompactness RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianLaplacianL2 RiemannianLaplacianSmoothLinear
open RiemannianSmoothGradientFourthMoment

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

/-- The actual smooth metric gradient pairing as an existing smooth scalar. -/
def smoothGamma (f h : scalarAlgebra (E := E) (M := M)) :
    scalarAlgebra (E := E) (M := M) :=
  let hc := gamma_contMDiff g
    (⟨(f : M → ℝ), f.property⟩ : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
    (⟨(h : M → ℝ), h.property⟩ : ContMDiffMap (𝓘(ℝ, E)) 𝓘(ℝ) M ℝ ∞)
  ⟨⟨gamma g f h, hc.continuous⟩, hc⟩

/-- The literal Gamma(f,f) in the SAME original scalar-L2 space. -/
def gammaClass (f : scalarAlgebra (E := E) (M := M)) :
    Lp ℝ 2 (normalizedChartVolume g e) := smoothInclusion g e (smoothGamma g f f)

omit [T2Space M] in
/-- Actual toLp readout identifies the class, rather than supplying it as data. -/
theorem gammaClass_readout (f : scalarAlgebra (E := E) (M := M)) :
    (gammaClass g e f : M → ℝ) =ᵐ[normalizedChartVolume g e] gamma g f f :=
  ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2)
    (μ := normalizedChartVolume g e) (smoothGamma g f f : C(M, ℝ))

omit [T2Space M] in
/-- Its original squared L2 norm is exactly the genuine fourth gradient moment. -/
theorem gammaClass_norm_sq (f : scalarAlgebra (E := E) (M := M)) :
    ‖gammaClass g e f‖ ^ 2 =
      ∫ p, (gamma g f f p) ^ 2 ∂normalizedChartVolume g e := by
  rw [← real_inner_self_eq_norm_sq]
  change inner ℝ (smoothInclusion g e (smoothGamma g f f))
      (smoothInclusion g e (smoothGamma g f f)) = _
  rw [inner_smoothInclusion]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    change gamma g f f p * gamma g f f p = (gamma g f f p) ^ 2
    ring

omit [T2Space M] in
private theorem laplacian_norm_sq (f : scalarAlgebra (E := E) (M := M)) :
    ‖smoothInclusion g e (smoothLaplacian g f)‖ ^ 2 =
      ∫ p, (globalLaplacian g f p) ^ 2 ∂normalizedChartVolume g e := by
  rw [← real_inner_self_eq_norm_sq, inner_smoothInclusion]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    change (smoothLaplacian g f : M → ℝ) p * (smoothLaplacian g f : M → ℝ) p =
      (globalLaplacian g f p) ^ 2
    rw [smoothLaplacian_apply]
    ring

set_option backward.isDefEq.respectTransparency false in
private theorem first_moment_le_graph_product (f : scalarAlgebra (E := E) (M := M)) :
    (∫ p, gamma g f f p ∂normalizedChartVolume g e) ≤
      ‖smoothInclusion g e f‖ * ‖smoothInclusion g e (smoothLaplacian g f)‖ := by
  have hGreen := (normalizedLaplacian_green_identity g e (f : M → ℝ) (f : M → ℝ)
    f.property f.property).2.2
  have hinner : inner ℝ (smoothInclusion g e f)
      (smoothInclusion g e (smoothLaplacian g f)) =
        ∫ p, (f : M → ℝ) p * globalLaplacian g f p ∂normalizedChartVolume g e := by
    rw [inner_smoothInclusion]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by
      change (f : M → ℝ) p * (smoothLaplacian g f : M → ℝ) p =
        (f : M → ℝ) p * globalLaplacian g f p
      rw [smoothLaplacian_apply]
  have heq : (∫ p, gamma g f f p ∂normalizedChartVolume g e) =
      -inner ℝ (smoothInclusion g e f) (smoothInclusion g e (smoothLaplacian g f)) := by
    rw [hinner, hGreen]
    simp only [neg_neg]
    rfl
  rw [heq]
  exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)

/-- Uniform scalar bounds and the actual graph norms control Gamma in L2,
using the actual all-sign geometric curvature constant and no new norm. -/
theorem gammaClass_norm_sq_le_graph
    (f : scalarAlgebra (E := E) (M := M)) (R : ℝ)
    (hb : ∀ p, |(f : M → ℝ) p| ≤ R) :
    ‖gammaClass g e f‖ ^ 2 ≤ R ^ 2 *
      (11 * ‖smoothInclusion g e (smoothLaplacian g f)‖ ^ 2 +
        2 * |completedRicciLowerConstant g| *
          (‖smoothInclusion g e f‖ * ‖smoothInclusion g e (smoothLaplacian g f)‖)) := by
  rw [gammaClass_norm_sq, laplacian_norm_sq]
  refine (integral_gamma_sq_le_of_bound g e f R hb).trans ?_
  have hC : 0 ≤ 2 * |completedRicciLowerConstant g| :=
    mul_nonneg (by norm_num) (abs_nonneg _)
  have hE := mul_le_mul_of_nonneg_left (first_moment_le_graph_product g e f) hC
  exact mul_le_mul_of_nonneg_left (add_le_add (le_refl
    (11 * ∫ p, (globalLaplacian g f p) ^ 2 ∂normalizedChartVolume g e)) hE) (sq_nonneg R)

/-- Applying the genuine estimate to the actual scalar difference yields
the quantitative vanishing bound needed by uniformly bounded graph sequences. -/
theorem gammaClass_difference_norm_sq_le_graph
    (f h : scalarAlgebra (E := E) (M := M)) (R : ℝ)
    (hf : ∀ p, |(f : M → ℝ) p| ≤ R) (hh : ∀ p, |(h : M → ℝ) p| ≤ R) :
    ‖gammaClass g e (f - h)‖ ^ 2 ≤ (2 * R) ^ 2 *
      (11 * ‖smoothInclusion g e (smoothLaplacian g f) -
        smoothInclusion g e (smoothLaplacian g h)‖ ^ 2 +
        2 * |completedRicciLowerConstant g| *
          (‖smoothInclusion g e f - smoothInclusion g e h‖ *
            ‖smoothInclusion g e (smoothLaplacian g f) -
              smoothInclusion g e (smoothLaplacian g h)‖)) := by
  have hd : ∀ p, |((f - h : scalarAlgebra (E := E) (M := M)) : M → ℝ) p| ≤ 2 * R := by
    intro p
    change |(f : M → ℝ) p - (h : M → ℝ) p| ≤ 2 * R
    obtain ⟨hflo, hfhi⟩ := abs_le.mp (hf p)
    obtain ⟨hhlo, hhhi⟩ := abs_le.mp (hh p)
    exact abs_le.mpr ⟨by linarith only [hflo, hhhi], by linarith only [hfhi, hhlo]⟩
  have he := gammaClass_norm_sq_le_graph g e (f - h) (2 * R) hd
  have hS : smoothLaplacian g (f - h) = smoothLaplacian g f - smoothLaplacian g h :=
    LinearMap.map_sub (smoothLaplacian g) f h
  have hJ : smoothInclusion g e (smoothLaplacian g f - smoothLaplacian g h) =
      smoothInclusion g e (smoothLaplacian g f) - smoothInclusion g e (smoothLaplacian g h) :=
    LinearMap.map_sub (smoothInclusion g e) _ _
  have hI : smoothInclusion g e (f - h) = smoothInclusion g e f - smoothInclusion g e h :=
    LinearMap.map_sub (smoothInclusion g e) f h
  erw [hS, hJ, hI] at he
  exact he

end NumStability.Geometry.Manifold.RiemannianSmoothGammaGraphControl
