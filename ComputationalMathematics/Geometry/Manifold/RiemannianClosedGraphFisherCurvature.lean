import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothFisherCurvature
import ComputationalMathematics.Geometry.Manifold.RiemannianClosedGraphPositiveTests
import ComputationalMathematics.MeasureTheory.Function.BoundedL2ProductFilterLimit

/-!
# Actual Fisher curvature inequality on the closed metric Laplacian graph

The SAME positive bounded smooth graph core, actual
Gamma L2 limits and genuine Holder strong products pass the proved smooth
Fisher curvature inequality to every original bounded positive closed pair.
No spatial heat representative, weak Bochner profile, cross-Gamma extension,
operator-domain identity or Fisher evolution assumption is supplied.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace NumStability.Geometry.Manifold.RiemannianClosedGraphFisherCurvature

open SmoothScalarDensity RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianLaplacianL2 RiemannianLaplacianSmoothLinear RiemannianSmoothL2Core
open RiemannianBoundedSmoothGraphCore RiemannianClosedGraphGamma
open RiemannianCompletedGradientChain RiemannianClosedGraphPositiveTests
open RiemannianSmoothGammaGraphControl RiemannianSmoothFisherCurvature
open FiniteModelMetricBochner FiniteModelRiemannianLaplacian FiniteModelUnitTangentCompactness
open NumStability.Analysis.SpecialFunctions.PositiveIntervalScalarExtensions
open NumStability.Analysis.InnerProductSpace.DenseSymmetricGraph
open NumStability.MeasureTheory.Function.BoundedL2Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e

/-- Genuine positive bounded graph approximation and original-L2 limits
supply both literal integrabilities and the actual all-sign Ricci inequality. -/
theorem closedGraph_fisher_curvature
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (a b : ℝ) (ha : 0 < a) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc a b) :
    Integrable (fun p => (z p)^2 / u p) (normalizedChartVolume g e) ∧
    Integrable (fun p => z p * closedGraphGamma g e u z hgraph a b hbound p / (u p)^2)
      (normalizedChartVolume g e) ∧
    completedRicciLowerConstant g * fisherInformation g e u z hgraph a b hbound ≤
      (∫ p, (z p)^2 / u p ∂normalizedChartVolume g e) -
        (1 / 2 : ℝ) * (∫ p, z p * closedGraphGamma g e u z hgraph a b hbound p /
          (u p)^2 ∂normalizedChartVolume g e) := by
  let μ := normalizedChartVolume g e
  let G := closedGraphGamma g e u z hgraph a b hbound
  obtain ⟨_, _, _, L, hL⟩ := exists_derivative_bounds (logExtension a b)
    (logExtension_contDiff ha) (logExtension_hasCompactSupport ha)
  let d := derivativeLp g e (logExtension a b) L hL
  let C : ℝ := a⁻¹
  have hC : 0 ≤ C := (inv_pos.mpr ha).le
  have dr (x : Lp ℝ 2 μ) (hx : ∀ᵐ p ∂μ, x p ∈ Icc a b) :
      (d x : M → ℝ) =ᵐ[μ] (fun p => (x p)⁻¹) := by
    filter_upwards [derivativeLp_readout g e (logExtension a b) L hL x, hx] with p hd hp
    rw [hd, deriv_logExtension ha hp]
  have bd (x : Lp ℝ 2 μ) (hx : ∀ᵐ p ∂μ, x p ∈ Icc a b) : ∀ᵐ p ∂μ, |d x p| ≤ C := by
    filter_upwards [dr x hx, hx] with p hd hp
    rw [hd, abs_inv, abs_of_pos (ha.trans_le hp.1)]
    exact inv_anti₀ ha hp.1
  let R (x : Lp ℝ 2 μ) (hx : ∀ᵐ p ∂μ, x p ∈ Icc a b) :=
    coefficientProduct μ C (d x) (bd x hx) (d x)
  have br (x : Lp ℝ 2 μ) (hx : ∀ᵐ p ∂μ, x p ∈ Icc a b) :
      ∀ᵐ p ∂μ, |R x hx p| ≤ C*C :=
    coefficientProduct_bound μ C C hC (d x) (d x) (bd x hx) (bd x hx)
  have rr (x : Lp ℝ 2 μ) (hx : ∀ᵐ p ∂μ, x p ∈ Icc a b) :
      (R x hx : M → ℝ) =ᵐ[μ] (fun p => ((x p)^2)⁻¹) := by
    filter_upwards [coefficientProduct_readout μ C (d x) (bd x hx) (d x), dr x hx] with p hp hd
    change coefficientProduct μ C (d x) (bd x hx) (d x) p = _
    rw [hp, hd]
    simp only [pow_two, mul_inv_rev]
  have Ae (x y : Lp ℝ 2 μ) (hx : ∀ᵐ p ∂μ, x p ∈ Icc a b) :
      Integrable (fun p => (y p)^2 / x p) μ ∧
      inner ℝ y (coefficientProduct μ C (d x) (bd x hx) y) =
        ∫ p, (y p)^2 / x p ∂μ := by
    have he : (fun p => inner ℝ (y p) (coefficientProduct μ C (d x) (bd x hx) y p)) =ᵐ[μ]
        (fun p => (y p)^2 / x p) := by
      filter_upwards [coefficientProduct_readout μ C (d x) (bd x hx) y, dr x hx] with p hp hd
      simp only [RCLike.inner_apply, conj_trivial]
      change coefficientProduct μ C (d x) (bd x hx) y p * y p = _
      rw [hp, hd]
      simp only [div_eq_mul_inv]
      ring
    exact ⟨(L2.integrable_inner (𝕜 := ℝ) y _).congr he,
      (L2.inner_def y _).trans (integral_congr_ae he)⟩
  have Be (x y H : Lp ℝ 2 μ) (hx : ∀ᵐ p ∂μ, x p ∈ Icc a b) :
      Integrable (fun p => y p * H p / (x p)^2) μ ∧
      inner ℝ y (coefficientProduct μ (C*C) (R x hx) (br x hx) H) =
        ∫ p, y p * H p / (x p)^2 ∂μ := by
    have he : (fun p => inner ℝ (y p) (coefficientProduct μ (C*C) (R x hx) (br x hx) H p)) =ᵐ[μ]
        (fun p => y p * H p / (x p)^2) := by
      filter_upwards [coefficientProduct_readout μ (C*C) (R x hx) (br x hx) H, rr x hx] with p hp hd
      simp only [RCLike.inner_apply, conj_trivial]
      change coefficientProduct μ (C*C) (R x hx) (br x hx) H p * y p = _
      rw [hp, hd]
      simp only [div_eq_mul_inv]
      ring
    exact ⟨(L2.integrable_inner (𝕜 := ℝ) y _).congr he,
      (L2.inner_def y _).trans (integral_congr_ae he)⟩
  have Fe (x H : Lp ℝ 2 μ) (hx : ∀ᵐ p ∂μ, x p ∈ Icc a b) :
      inner ℝ (d x) H = ∫ p, H p / x p ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [dr x hx] with p hp
    simp only [RCLike.inner_apply, conj_trivial]
    change H p * d x p = _
    rw [hp, div_eq_mul_inv]
  obtain ⟨f, hf, hu, hz⟩ := exists_bounded_smooth_graph_core g e u z hgraph a b hbound
  let s := fun k => smoothInclusion g e (f k)
  let t := fun k => smoothInclusion g e (smoothLaplacian g (f k))
  let Q := fun k => gammaClass g e (f k)
  have sr (k : ℕ) : (s k : M → ℝ) =ᵐ[μ] (f k : M → ℝ) :=
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := μ) (f k : C(M, ℝ))
  have tr (k : ℕ) : (t k : M → ℝ) =ᵐ[μ] (fun p => globalLaplacian g (f k) p) :=
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := μ) (smoothLaplacian g (f k) : C(M, ℝ))
  have qr (k : ℕ) : (Q k : M → ℝ) =ᵐ[μ] gamma g (f k) (f k) := gammaClass_readout g e (f k)
  have hs (k : ℕ) : ∀ᵐ p ∂μ, s k p ∈ Icc a b := by
    filter_upwards [sr k] with p hp
    rw [hp]
    exact hf k p
  have hR (k : ℕ) (p : M) : |(f k : M → ℝ) p| ≤ |a| + |b| := by
    apply abs_le.mpr
    constructor
    · linarith [(hf k p).1, neg_abs_le a, abs_nonneg b]
    · linarith [(hf k p).2, le_abs_self b, abs_nonneg a]
  have hG := gammaClass_tendsto_closedGraphGamma g e u z hgraph a b hbound f
    (|a| + |b|) hR hu hz
  have hd := derivativeLp_tendsto g e (logExtension a b) L hL s u hu
  have hRR : Tendsto (fun k => R (s k) (hs k)) atTop (𝓝 (R u hbound)) :=
    NumStability.MeasureTheory.Function.BoundedL2ProductFilterLimit.coefficientProduct_tendsto
      μ Filter.atTop C hC (fun k => d (s k)) (fun k => d (s k)) (d u) (d u)
        (fun k => bd (s k) (hs k)) (bd u hbound) hd hd
  have hA : Tendsto (fun k => inner ℝ (t k)
      (coefficientProduct μ C (d (s k)) (bd (s k) (hs k)) (t k))) atTop
      (𝓝 (inner ℝ z (coefficientProduct μ C (d u) (bd u hbound) z))) := hz.inner (NumStability.MeasureTheory.Function.BoundedL2ProductFilterLimit.coefficientProduct_tendsto
      μ Filter.atTop C hC (fun k => d (s k)) t (d u) z (fun k => bd (s k) (hs k)) (bd u hbound) hd hz)
  have hB : Tendsto (fun k => inner ℝ (t k)
      (coefficientProduct μ (C*C) (R (s k) (hs k)) (br (s k) (hs k)) (Q k))) atTop
      (𝓝 (inner ℝ z (coefficientProduct μ (C*C) (R u hbound) (br u hbound) G))) := hz.inner (NumStability.MeasureTheory.Function.BoundedL2ProductFilterLimit.coefficientProduct_tendsto
      μ Filter.atTop (C*C) (mul_nonneg hC hC) (fun k => R (s k) (hs k)) Q (R u hbound) G
        (fun k => br (s k) (hs k)) (br u hbound) hRR hG)
  have hF : Tendsto (fun k => inner ℝ (d (s k)) (Q k)) atTop
      (𝓝 (inner ℝ (d u) G)) := hd.inner hG
  have hineq (k : ℕ) :
      completedRicciLowerConstant g * inner ℝ (d (s k)) (Q k) ≤
      inner ℝ (t k) (coefficientProduct μ C (d (s k)) (bd (s k) (hs k)) (t k)) -
        (1 / 2 : ℝ) * inner ℝ (t k) (coefficientProduct μ (C*C) (R (s k) (hs k)) (br (s k) (hs k)) (Q k)) := by
    have hFA : inner ℝ (d (s k)) (Q k) =
        ∫ p, gamma g (f k) (f k) p / (f k : M → ℝ) p ∂μ := by
      rw [Fe (s k) (Q k) (hs k)]
      apply integral_congr_ae
      filter_upwards [sr k, qr k] with p hp hq
      change Q k p / s k p = gamma g (f k) (f k) p / (f k : M → ℝ) p
      rw [hp, hq]
    have hAA : inner ℝ (t k) (coefficientProduct μ C (d (s k)) (bd (s k) (hs k)) (t k)) =
        ∫ p, (globalLaplacian g (f k) p)^2 / (f k : M → ℝ) p ∂μ := by
      rw [(Ae (s k) (t k) (hs k)).2]
      apply integral_congr_ae
      filter_upwards [sr k, tr k] with p hp ht
      change (t k p)^2 / s k p = (globalLaplacian g (f k) p)^2 / (f k : M → ℝ) p
      rw [hp, ht]
    have hBA : inner ℝ (t k) (coefficientProduct μ (C*C) (R (s k) (hs k)) (br (s k) (hs k)) (Q k)) =
        ∫ p, globalLaplacian g (f k) p * gamma g (f k) (f k) p / (f k : M → ℝ) p ^ 2 ∂μ := by
      rw [(Be (s k) (t k) (Q k) (hs k)).2]
      apply integral_congr_ae
      filter_upwards [sr k, tr k, qr k] with p hp ht hq
      change t k p * Q k p / (s k p)^2 =
        globalLaplacian g (f k) p * gamma g (f k) (f k) p / (f k : M → ℝ) p ^ 2
      rw [hp, ht, hq]
    rw [hFA, hAA, hBA]
    exact smooth_logarithm_fisher_curvature g e (f k) a b ha (hf k)
  have hlimit := le_of_tendsto_of_tendsto' (hF.const_mul (completedRicciLowerConstant g))
    (hA.sub (hB.const_mul (1 / 2 : ℝ))) hineq
  refine ⟨(Ae u z hbound).1, (Be u z G hbound).1, ?_⟩
  rw [Fe u G hbound, (Ae u z hbound).2, (Be u z G hbound).2] at hlimit
  exact hlimit

/-- The genuine closed-graph curvature inequality has the exact sign and
factor required for the actual subsequent heat Fisher differentiation. -/
theorem closedGraph_fisher_dissipation_bound
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (a b : ℝ) (ha : 0 < a) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc a b) :
    -2 * (∫ p, (z p)^2 / u p ∂normalizedChartVolume g e) +
      (∫ p, z p * closedGraphGamma g e u z hgraph a b hbound p / (u p)^2
        ∂normalizedChartVolume g e) ≤
      -2 * completedRicciLowerConstant g * fisherInformation g e u z hgraph a b hbound := by
  have h := (closedGraph_fisher_curvature g e u z hgraph a b ha hbound).2.2
  linarith

end NumStability.Geometry.Manifold.RiemannianClosedGraphFisherCurvature
