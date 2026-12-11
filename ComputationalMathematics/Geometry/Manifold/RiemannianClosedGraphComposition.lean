import ComputationalMathematics.Geometry.Manifold.RiemannianClosedGraphGamma
import ComputationalMathematics.Geometry.Manifold.RiemannianCompletedGradientChain
import ComputationalMathematics.Geometry.Manifold.FiniteModelLaplacianComposition
import ComputationalMathematics.MeasureTheory.Function.BoundedL2ProductFilterLimit

/-!
# Actual scalar composition in the closed metric Laplacian graph

The interval-preserving graph core and strong products
pass the genuine smooth metric Laplacian chain rule to the original closed
operator domain. Ordinary scalar derivative bounds are the only scalar data;
no nonlinear domain or Laplacian identity is supplied as a premise.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace NumStability.Geometry.Manifold.RiemannianClosedGraphComposition

open SmoothScalarDensity RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianLaplacianL2 RiemannianLaplacianSmoothLinear RiemannianSmoothL2Core
open RiemannianBoundedSmoothGraphCore RiemannianClosedGraphGamma
open RiemannianCompletedGradientChain RiemannianSmoothCompositionEnergy
open RiemannianSmoothContractionEnergy RiemannianSmoothGammaGraphControl
open FiniteModelRiemannianGradient FiniteModelRiemannianLaplacian
open FiniteModelLaplacianComposition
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

omit [T2Space M] in
/-- Actual scalar readouts identify the original L2 composition on smooth inputs. -/
theorem compositionLp_on_smooth
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ x, |deriv φ x| ≤ K)
    (f : scalarAlgebra (E := E) (M := M)) :
    compositionLp g e φ hφ hφ0 K hK hb (smoothInclusion g e f) =
      smoothInclusion g e (smoothComposition φ hφ f) := by
  apply Lp.ext
  filter_upwards [compositionLp_coeFn g e φ hφ hφ0 K hK hb (smoothInclusion g e f),
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := normalizedChartVolume g e) (f : C(M, ℝ)),
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := normalizedChartVolume g e)
      (smoothComposition φ hφ f : C(M, ℝ))] with p hc hf hh
  change smoothInclusion g e f p = (f : M → ℝ) p at hf
  change smoothInclusion g e (smoothComposition φ hφ f) p =
    (smoothComposition φ hφ f : M → ℝ) p at hh
  rw [hc, hh]
  change φ (smoothInclusion g e f p) = φ ((f : M → ℝ) p)
  rw [hf]

/-- Genuine bounded graph cores derive nonlinear generator-domain closure
and the literal second-order chain formula in the SAME original L2 space. -/
theorem exists_closed_graph_composition
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (A B : ℝ) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc A B)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0)
    (K₁ : ℝ) (hK₁ : 0 ≤ K₁) (hb₁ : ∀ x, |deriv φ x| ≤ K₁)
    (L₁ : ℝ≥0) (hL₁ : LipschitzWith L₁ (deriv φ))
    (K₂ : ℝ) (hK₂ : 0 ≤ K₂) (hb₂ : ∀ x, |deriv (deriv φ) x| ≤ K₂)
    (L₂ : ℝ≥0) (hL₂ : LipschitzWith L₂ (deriv (deriv φ))) :
    ∃ w : Lp ℝ 2 (normalizedChartVolume g e),
      (compositionLp g e φ hφ hφ0 K₁ hK₁ hb₁ u, w) ∈
        closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e) ∧
      (w : M → ℝ) =ᵐ[normalizedChartVolume g e] (fun p =>
        deriv φ (u p) * z p + deriv (deriv φ) (u p) *
          closedGraphGamma g e u z hgraph A B hbound p) := by
  let μ := normalizedChartVolume g e
  let G := closedGraphGamma g e u z hgraph A B hbound
  let d₁ := derivativeLp g e φ L₁ hL₁
  let d₂ := derivativeLp g e (deriv φ) L₂ hL₂
  have b₁ (x : Lp ℝ 2 μ) : ∀ᵐ p ∂μ, |d₁ x p| ≤ K₁ :=
    derivativeLp_bound g e φ L₁ hL₁ K₁ hb₁ x
  have b₂ (x : Lp ℝ 2 μ) : ∀ᵐ p ∂μ, |d₂ x p| ≤ K₂ :=
    derivativeLp_bound g e (deriv φ) L₂ hL₂ K₂ hb₂ x
  let W (x y H : Lp ℝ 2 μ) :=
    coefficientProduct μ K₁ (d₁ x) (b₁ x) y + coefficientProduct μ K₂ (d₂ x) (b₂ x) H
  obtain ⟨f, hf, hu, hz⟩ := exists_bounded_smooth_graph_core g e u z hgraph A B hbound
  let s := fun k => smoothInclusion g e (f k)
  let t := fun k => smoothInclusion g e (smoothLaplacian g (f k))
  have hR (k : ℕ) (p : M) : |(f k : M → ℝ) p| ≤ |A| + |B| := by
    apply abs_le.mpr
    constructor
    · linarith [(hf k p).1, neg_abs_le A, abs_nonneg B]
    · linarith [(hf k p).2, le_abs_self B, abs_nonneg A]
  have hG := gammaClass_tendsto_closedGraphGamma g e u z hgraph A B hbound f
    (|A| + |B|) hR hu hz
  have hd₁ := derivativeLp_tendsto g e φ L₁ hL₁ s u hu
  have hd₂ := derivativeLp_tendsto g e (deriv φ) L₂ hL₂ s u hu
  have hW : Tendsto (fun k => W (s k) (t k) (gammaClass g e (f k))) atTop (𝓝 (W u z G)) := by
    exact (NumStability.MeasureTheory.Function.BoundedL2ProductFilterLimit.coefficientProduct_tendsto
      μ Filter.atTop K₁ hK₁ (fun k => d₁ (s k)) t (d₁ u) z (fun k => b₁ (s k)) (b₁ u) hd₁ hz).add
      (NumStability.MeasureTheory.Function.BoundedL2ProductFilterLimit.coefficientProduct_tendsto
      μ Filter.atTop K₂ hK₂ (fun k => d₂ (s k)) (fun k => gammaClass g e (f k)) (d₂ u) G
        (fun k => b₂ (s k)) (b₂ u) hd₂ hG)
  have hlap (k : ℕ) : smoothInclusion g e (smoothLaplacian g (smoothComposition φ hφ (f k))) =
      W (s k) (t k) (gammaClass g e (f k)) := by
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := μ)
      (smoothLaplacian g (smoothComposition φ hφ (f k)) : C(M, ℝ)),
      Lp.coeFn_add (coefficientProduct μ K₁ (d₁ (s k)) (b₁ (s k)) (t k))
        (coefficientProduct μ K₂ (d₂ (s k)) (b₂ (s k)) (gammaClass g e (f k))),
      coefficientProduct_readout μ K₁ (d₁ (s k)) (b₁ (s k)) (t k),
      coefficientProduct_readout μ K₂ (d₂ (s k)) (b₂ (s k)) (gammaClass g e (f k)),
      derivativeLp_readout g e φ L₁ hL₁ (s k),
      derivativeLp_readout g e (deriv φ) L₂ hL₂ (s k),
      ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := μ) (f k : C(M, ℝ)),
      ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := μ) (smoothLaplacian g (f k) : C(M, ℝ)),
      gammaClass_readout g e (f k)] with p hl hadd hprod₁ hprod₂ hd₁p hd₂p hsp htp hgp
    change smoothInclusion g e (smoothLaplacian g (smoothComposition φ hφ (f k))) p = _
    change smoothInclusion g e (smoothLaplacian g (smoothComposition φ hφ (f k))) p =
      (smoothLaplacian g (smoothComposition φ hφ (f k)) : M → ℝ) p at hl
    change s k p = (f k : M → ℝ) p at hsp
    change t k p = (smoothLaplacian g (f k) : M → ℝ) p at htp
    change d₁ (s k) p = deriv φ (s k p) at hd₁p
    change d₂ (s k) p = deriv (deriv φ) (s k p) at hd₂p
    rw [hl]
    change globalLaplacian g (φ ∘ (f k : M → ℝ)) p = _
    rw [globalLaplacian_comp g φ hφ (f k : M → ℝ) (f k).property p]
    change _ = (coefficientProduct μ K₁ (d₁ (s k)) (b₁ (s k)) (t k) +
      coefficientProduct μ K₂ (d₂ (s k)) (b₂ (s k)) (gammaClass g e (f k))) p
    rw [hadd, Pi.add_apply, hprod₁, hprod₂, hd₁p, hd₂p, hsp, htp, hgp]
    rfl
  have hLip : LipschitzWith ⟨K₁, hK₁⟩ φ := by
    apply lipschitzWith_of_nnNorm_deriv_le (hφ.differentiable (by simp))
    intro x
    change ‖deriv φ x‖ ≤ K₁
    simpa only [Real.norm_eq_abs] using hb₁ x
  have hcomp : Tendsto (fun k => smoothInclusion g e (smoothComposition φ hφ (f k))) atTop
      (𝓝 (compositionLp g e φ hφ hφ0 K₁ hK₁ hb₁ u)) := by
    have hc := (hLip.continuous_compLp hφ0).tendsto u |>.comp hu
    exact hc.congr' (Eventually.of_forall fun k => compositionLp_on_smooth g e φ hφ hφ0 K₁ hK₁ hb₁ (f k))
  have hLap : Tendsto (fun k => smoothInclusion g e (smoothLaplacian g (smoothComposition φ hφ (f k))))
      atTop (𝓝 (W u z G)) := hW.congr' (Eventually.of_forall fun k => (hlap k).symm)
  have hp (k : ℕ) :
      (smoothInclusion g e (smoothComposition φ hφ (f k)),
        smoothInclusion g e (smoothLaplacian g (smoothComposition φ hφ (f k)))) ∈
        closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e) := by
    have h := pair_mem_closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e)
      ⟨smoothInclusion g e (smoothComposition φ hφ (f k)), ⟨smoothComposition φ hφ (f k), rfl⟩⟩
    rwa [laplacianOnL2Domain_apply] at h
  refine ⟨W u z G, ?_, ?_⟩
  · exact (graph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e)).isClosed_topologicalClosure.mem_of_tendsto
      (hcomp.prodMk_nhds hLap) (Eventually.of_forall hp)
  · filter_upwards [Lp.coeFn_add (coefficientProduct μ K₁ (d₁ u) (b₁ u) z)
      (coefficientProduct μ K₂ (d₂ u) (b₂ u) G),
      coefficientProduct_readout μ K₁ (d₁ u) (b₁ u) z,
      coefficientProduct_readout μ K₂ (d₂ u) (b₂ u) G,
      derivativeLp_readout g e φ L₁ hL₁ u,
      derivativeLp_readout g e (deriv φ) L₂ hL₂ u] with p ha h₁ h₂ hd₁p hd₂p
    change (coefficientProduct μ K₁ (d₁ u) (b₁ u) z + coefficientProduct μ K₂ (d₂ u) (b₂ u) G) p = _
    rw [ha, Pi.add_apply, h₁, h₂, hd₁p, hd₂p]

end NumStability.Geometry.Manifold.RiemannianClosedGraphComposition
