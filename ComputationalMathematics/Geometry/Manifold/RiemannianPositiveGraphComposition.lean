import ComputationalMathematics.Geometry.Manifold.RiemannianClosedGraphComposition
import ComputationalMathematics.Analysis.SpecialFunctions.PositiveIntervalScalarExtensions

/-!
# Compact scalar and actual logarithmic closed-graph compositions

Scalar extension bounds are constructed internally.
Actual logarithms have actual closed metric-Laplacian graph values, with their
literal second-order formula and actual boundedness derived from the input.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace NumStability.Geometry.Manifold.RiemannianPositiveGraphComposition

open SmoothScalarDensity RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianLaplacianL2 RiemannianSmoothL2Core RiemannianClosedGraphGamma
open RiemannianClosedGraphComposition RiemannianSmoothCompositionEnergy
open NumStability.Analysis.SpecialFunctions.PositiveIntervalScalarExtensions
open NumStability.Analysis.InnerProductSpace.DenseSymmetricGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e

/-- Actual compact smoothness constructs all scalar bounds needed by the
closed-domain chain rule; no derivative bound or operator identity is supplied. -/
theorem exists_compact_composition_closed_graph
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (A B : ℝ) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc A B)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) (hφ0 : φ 0 = 0) :
    ∃ v w : Lp ℝ 2 (normalizedChartVolume g e),
      (v, w) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e) ∧
      (v : M → ℝ) =ᵐ[normalizedChartVolume g e] (fun p => φ (u p)) ∧
      (w : M → ℝ) =ᵐ[normalizedChartVolume g e] (fun p =>
        deriv φ (u p) * z p + deriv (deriv φ) (u p) *
          closedGraphGamma g e u z hgraph A B hbound p) := by
  obtain ⟨K₁, hK₁, hb₁, L₁, hL₁⟩ := exists_derivative_bounds φ hφ hcφ
  have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  obtain ⟨K₂, hK₂, hb₂, L₂, hL₂⟩ := exists_derivative_bounds (deriv φ) hφ' hcφ.deriv
  obtain ⟨w, hw, hread⟩ := exists_closed_graph_composition g e u z hgraph A B hbound
    φ hφ hφ0 K₁ hK₁ hb₁ L₁ hL₁ K₂ hK₂ hb₂ L₂ hL₂
  exact ⟨compositionLp g e φ hφ hφ0 K₁ hK₁ hb₁ u, w, hw,
    compositionLp_coeFn g e φ hφ hφ0 K₁ hK₁ hb₁ u, hread⟩

/-- Every actual positive bounded closed-graph input has its actual bounded
logarithm in the SAME operator domain, with Llog(u)=Lu/u-Gamma(u)/u^2. -/
theorem exists_logarithm_closed_graph
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (a b : ℝ) (ha : 0 < a) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc a b) :
    ∃ v w : Lp ℝ 2 (normalizedChartVolume g e),
      (v, w) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e) ∧
      (v : M → ℝ) =ᵐ[normalizedChartVolume g e] (fun p => Real.log (u p)) ∧
      (∀ᵐ p ∂normalizedChartVolume g e, v p ∈ Icc (Real.log a) (Real.log b)) ∧
      (w : M → ℝ) =ᵐ[normalizedChartVolume g e] (fun p =>
        z p / u p - closedGraphGamma g e u z hgraph a b hbound p / (u p) ^ 2) := by
  obtain ⟨v, w, hg, hv, hw⟩ := exists_compact_composition_closed_graph g e u z hgraph a b hbound
    (logExtension a b) (logExtension_contDiff ha) (logExtension_hasCompactSupport ha)
    (logExtension_zero ha)
  have hvlog : (v : M → ℝ) =ᵐ[normalizedChartVolume g e] (fun p => Real.log (u p)) := by
    filter_upwards [hv, hbound] with p hp hb
    rw [hp, (logExtension_germ ha hb).eq_of_nhds]
  refine ⟨v, w, hg, hvlog, ?_, ?_⟩
  · filter_upwards [hvlog, hbound] with p hp hb
    rw [hp]
    exact ⟨Real.log_le_log ha hb.1, Real.log_le_log (ha.trans_le hb.1) hb.2⟩
  · filter_upwards [hw, hbound] with p hp hb
    have hsecond : deriv (deriv (logExtension a b)) (u p) = -((u p) ^ 2)⁻¹ := by
      rw [(logExtension_germ ha hb).deriv.deriv_eq, Real.deriv_log', deriv_inv]
    rw [hp, deriv_logExtension ha hb, hsecond]
    simp only [div_eq_mul_inv]
    ring

end NumStability.Geometry.Manifold.RiemannianPositiveGraphComposition
