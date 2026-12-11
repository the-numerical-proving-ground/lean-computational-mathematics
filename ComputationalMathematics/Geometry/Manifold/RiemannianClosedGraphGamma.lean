import ComputationalMathematics.Geometry.Manifold.RiemannianBoundedSmoothGraphCore
import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothGammaGraphLimit
import ComputationalMathematics.Geometry.Manifold.RiemannianSmoothFieldMultiplier
import ComputationalMathematics.Geometry.Manifold.RiemannianBoundedFieldMultiplier
import Mathlib.MeasureTheory.Function.LpOrder

/-!
# Actual Gamma on bounded closed graph pairs

Genuine bounded smooth graph approximations construct
actual Lp2 Gamma limits. Actual metric-field test identities identify them with
the existing completed gradient and separate them independently of approximants.
No Gamma profile or desired identification is supplied to the constructor.
All original norms and every finite dimension, including zero, are retained.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal BigOperators

namespace NumStability.Geometry.Manifold.RiemannianClosedGraphGamma

open SmoothScalarDensity RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianEnergyHilbert RiemannianEnergyCoordinateWeakGradient
open RiemannianLaplacianL2 RiemannianLaplacianSmoothLinear RiemannianSmoothL2Core
open RiemannianGraphChartTestEquation RiemannianBoundedSmoothGraphCore
open RiemannianCompletedGradient RiemannianSmoothFieldHilbert RiemannianSmoothFieldMultiplier
open RiemannianSmoothGammaGraphControl RiemannianSmoothGammaGraphLimit
open FiniteModelRiemannianGradient FiniteModelMetricBochner FiniteModelUnitTangentCompactness
open RiemannianBoundedFieldMultiplier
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

omit [T2Space M] in
/-- The actual smooth Gamma scalar and the actual field multiplier have the
same literal integrated metric pairing, with no completed-Gamma assumption. -/
theorem smooth_gamma_test_identity
    (h f : scalarAlgebra (E := E) (M := M)) :
    inner ℝ (smoothInclusion g e h) (gammaClass g e f) =
      inner ℝ (smoothMultiplier g e h (gradientImage g e f)) (gradientImage g e f) := by
  let F : MetricField g e :=
    ⟨⟨globalGradient g (f : M → ℝ), globalGradient_contMDiff g _ f.property⟩⟩
  have hF : fieldInclusion g e F = gradientImage g e f := rfl
  rw [← hF, smoothMultiplier_fieldInclusion, fieldInclusion_inner]
  change inner ℝ (smoothInclusion g e h) (smoothInclusion g e (smoothGamma g f f)) = _
  rw [inner_smoothInclusion]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  change (h : M → ℝ) p * g.inner p (globalGradient g (f : M → ℝ) p)
      (globalGradient g (f : M → ℝ) p) =
    g.inner p ((h : M → ℝ) p • globalGradient g (f : M → ℝ) p)
      (globalGradient g (f : M → ℝ) p)
  simp

/-- Actual strong graph convergence entails strong convergence of the SAME
genuine gradient images to the actual completed gradient of its graph lift. -/
theorem gradientImage_tendsto_of_graph_tendsto
    (f : ℕ → scalarAlgebra (E := E) (M := M))
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : Tendsto (fun k => smoothInclusion g e (f k)) atTop (𝓝 u))
    (hz : Tendsto (fun k => smoothInclusion g e (smoothLaplacian g (f k))) atTop (𝓝 z)) :
    Tendsto (fun k => gradientImage g e (f k)) atTop
      (𝓝 (completedGradient g e (graphEnergyLift g e u z))) := by
  have h := (completedGradient g e).continuous.continuousAt.tendsto.comp
    (smooth_graph_sequence_energy_tendsto g e f u z hu hz)
  have he (k : ℕ) : completedGradient g e (smoothEmbedding g e (f k)) =
      gradientImage g e (f k) := completedGradient_on_smooth g e (f k)
  change Tendsto (fun k => completedGradient g e (smoothEmbedding g e (f k))) atTop
    (𝓝 (completedGradient g e (graphEnergyLift g e u z))) at h
  simpa only [he] using h

/-- Every actual Gamma Lp2 limit of an actual strongly convergent smooth graph
sequence has its genuine completed-gradient pairing against ALL smooth tests. -/
theorem gamma_limit_test_identity
    (f : ℕ → scalarAlgebra (E := E) (M := M))
    (u z G : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : Tendsto (fun k => smoothInclusion g e (f k)) atTop (𝓝 u))
    (hz : Tendsto (fun k => smoothInclusion g e (smoothLaplacian g (f k))) atTop (𝓝 z))
    (hG : Tendsto (fun k => gammaClass g e (f k)) atTop (𝓝 G))
    (h : scalarAlgebra (E := E) (M := M)) :
    inner ℝ (smoothInclusion g e h) G =
      inner ℝ (smoothMultiplier g e h (completedGradient g e (graphEnergyLift g e u z)))
        (completedGradient g e (graphEnergyLift g e u z)) := by
  have hgrad := gradientImage_tendsto_of_graph_tendsto g e f u z hu hz
  have hl : Tendsto (fun k => inner ℝ (smoothInclusion g e h) (gammaClass g e (f k)))
      atTop (𝓝 (inner ℝ (smoothInclusion g e h) G)) := tendsto_const_nhds.inner hG
  have hr : Tendsto (fun k => inner ℝ (smoothMultiplier g e h (gradientImage g e (f k)))
      (gradientImage g e (f k))) atTop
      (𝓝 (inner ℝ (smoothMultiplier g e h (completedGradient g e (graphEnergyLift g e u z)))
        (completedGradient g e (graphEnergyLift g e u z)))) :=
    ((smoothMultiplier g e h).continuous.continuousAt.tendsto.comp hgrad).inner hgrad
  apply tendsto_nhds_unique hl
  exact hr.congr' (Eventually.of_forall (fun k => (smooth_gamma_test_identity g e h (f k)).symm))

/-- Dense actual smooth scalar tests separate original Lp2 values. The
identity is used for uniqueness, never as a constructor premise. -/
theorem gamma_test_unique
    (U : energyHilbert g e) (G H : Lp ℝ 2 (normalizedChartVolume g e))
    (hG : ∀ h : scalarAlgebra (E := E) (M := M),
      inner ℝ (smoothInclusion g e h) G =
        inner ℝ (smoothMultiplier g e h (completedGradient g e U)) (completedGradient g e U))
    (hH : ∀ h : scalarAlgebra (E := E) (M := M),
      inner ℝ (smoothInclusion g e h) H =
        inner ℝ (smoothMultiplier g e h (completedGradient g e U)) (completedGradient g e U)) :
    G = H := by
  have hd : DenseRange (smoothInclusion g e) := normalizedSmoothDomain_dense g e
  have hzero (h : scalarAlgebra (E := E) (M := M)) :
      inner ℝ (smoothInclusion g e h) (G - H) = 0 := by
    rw [inner_sub_right, hG h, hH h, sub_self]
  have hc : IsClosed {x : Lp ℝ 2 (normalizedChartVolume g e) | inner ℝ x (G - H) = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hz : inner ℝ (G - H) (G - H) = 0 := hd.induction_on (p := fun x => inner ℝ x (G - H) = 0) (G - H) hc hzero
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

/-- The actual bounded graph core supplies ordinary uniform and graph bounds;
the existing genuine Gamma graph-limit theorem therefore constructs a Gamma
value, identified with the actual completed gradient by proved test limits. -/
theorem exists_closed_graph_gamma
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (A B : ℝ) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc A B) :
    ∃ G : Lp ℝ 2 (normalizedChartVolume g e),
      ∀ h : scalarAlgebra (E := E) (M := M), inner ℝ (smoothInclusion g e h) G =
        inner ℝ (smoothMultiplier g e h (completedGradient g e (graphEnergyLift g e u z)))
          (completedGradient g e (graphEnergyLift g e u z)) := by
  obtain ⟨s, hs, hu, hz, henergy⟩ := exists_bounded_smooth_energy_graph_core g e u z hgraph A B hbound
  let R : ℝ := |A| + |B| + 1
  have hR (k : ℕ) (p : M) : |(s k : M → ℝ) p| ≤ R := by
    apply abs_le.mpr
    have hb := hs k p
    dsimp only [R]
    constructor <;> linarith [hb.1, hb.2, neg_abs_le A, le_abs_self B, abs_nonneg A, abs_nonneg B]
  obtain ⟨G, hG⟩ := exists_gammaClass_limit_of_graph_tendsto g e s R hR u z hu hz
  exact ⟨G, fun h => gamma_limit_test_identity g e s u z G hu hz hG h⟩

/-- Actual original Lp2 Gamma constructed from the actual closed graph and
its original interval bound. Its completed-gradient identity is derived. -/
def closedGraphGamma
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (A B : ℝ) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc A B) :
    Lp ℝ 2 (normalizedChartVolume g e) :=
  (exists_closed_graph_gamma g e u z hgraph A B hbound).choose

/-- The constructor's actual completed-gradient test identity. -/
theorem closedGraphGamma_test
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (A B : ℝ) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc A B)
    (h : scalarAlgebra (E := E) (M := M)) :
    inner ℝ (smoothInclusion g e h) (closedGraphGamma g e u z hgraph A B hbound) =
      inner ℝ (smoothMultiplier g e h (completedGradient g e (graphEnergyLift g e u z)))
        (completedGradient g e (graphEnergyLift g e u z)) :=
  (exists_closed_graph_gamma g e u z hgraph A B hbound).choose_spec h

/-- The actual Gamma class does not depend on the selected interval bounds. -/
theorem closedGraphGamma_independent_bounds
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (A B A' B' : ℝ)
    (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc A B)
    (hbound' : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc A' B') :
    closedGraphGamma g e u z hgraph A B hbound = closedGraphGamma g e u z hgraph A' B' hbound' :=
  gamma_test_unique g e _ _ _ (closedGraphGamma_test g e u z hgraph A B hbound)
    (closedGraphGamma_test g e u z hgraph A' B' hbound')

/-- Every actual uniformly bounded smooth graph approximation converges in
Gamma Lp2 to the SAME constructed value; its energy/Gamma limits are derived. -/
theorem gammaClass_tendsto_closedGraphGamma
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (A B : ℝ) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc A B)
    (f : ℕ → scalarAlgebra (E := E) (M := M)) (R : ℝ)
    (hfR : ∀ k p, |(f k : M → ℝ) p| ≤ R)
    (hu : Tendsto (fun k => smoothInclusion g e (f k)) atTop (𝓝 u))
    (hz : Tendsto (fun k => smoothInclusion g e (smoothLaplacian g (f k))) atTop (𝓝 z)) :
    Tendsto (fun k => gammaClass g e (f k)) atTop
      (𝓝 (closedGraphGamma g e u z hgraph A B hbound)) := by
  obtain ⟨G, hG⟩ := exists_gammaClass_limit_of_graph_tendsto g e f R hfR u z hu hz
  have he : G = closedGraphGamma g e u z hgraph A B hbound :=
    gamma_test_unique g e _ G _ (gamma_limit_test_identity g e f u z G hu hz hG)
      (closedGraphGamma_test g e u z hgraph A B hbound)
  rwa [he] at hG

omit [T2Space M] in
/-- Nonnegativity of literal smooth squared metric gradients passes through
actual original-Lp2 convergence using its actual closed order cone. -/
theorem gamma_limit_nonneg
    (f : ℕ → scalarAlgebra (E := E) (M := M)) (G : Lp ℝ 2 (normalizedChartVolume g e))
    (hG : Tendsto (fun k => gammaClass g e (f k)) atTop (𝓝 G)) :
    ∀ᵐ p ∂normalizedChartVolume g e, 0 ≤ G p := by
  have hp (k : ℕ) : 0 ≤ gammaClass g e (f k) := by
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [gammaClass_readout g e (f k)] with p hp
    rw [hp]
    change 0 ≤ g.inner p (globalGradient g (f k : M → ℝ) p)
      (globalGradient g (f k : M → ℝ) p)
    by_cases hz : globalGradient g (f k : M → ℝ) p = 0
    · simp only [hz, map_zero, le_refl]
    · exact (g.pos p _ hz).le
  have hc : G ∈ Ici (0 : Lp ℝ 2 (normalizedChartVolume g e)) :=
    isClosed_Ici.mem_of_tendsto hG (Eventually.of_forall hp)
  exact (Lp.coeFn_nonneg G).mpr hc

/-- The constructed actual closed-graph Gamma is nonnegative almost everywhere. -/
theorem closedGraphGamma_nonneg
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (A B : ℝ) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc A B) :
    ∀ᵐ p ∂normalizedChartVolume g e, 0 ≤ closedGraphGamma g e u z hgraph A B hbound p := by
  obtain ⟨s, hs, hu, hz, henergy⟩ := exists_bounded_smooth_energy_graph_core g e u z hgraph A B hbound
  let R : ℝ := |A| + |B| + 1
  have hR (k : ℕ) (p : M) : |(s k : M → ℝ) p| ≤ R := by
    apply abs_le.mpr
    have hb := hs k p
    dsimp only [R]
    constructor <;> linarith [hb.1, hb.2, neg_abs_le A, le_abs_self B, abs_nonneg A, abs_nonneg B]
  exact gamma_limit_nonneg g e s _
    (gammaClass_tendsto_closedGraphGamma g e u z hgraph A B hbound s R hR hu hz)

/-- The constant smooth test identifies the actual Gamma integral with the
squared norm of the SAME actual completed metric gradient. -/
theorem closedGraphGamma_integral
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (A B : ℝ) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc A B) :
    (∫ p, closedGraphGamma g e u z hgraph A B hbound p ∂normalizedChartVolume g e) =
      ‖completedGradient g e (graphEnergyLift g e u z)‖ ^ 2 := by
  let G := closedGraphGamma g e u z hgraph A B hbound
  have h := closedGraphGamma_test g e u z hgraph A B hbound
    (1 : scalarAlgebra (E := E) (M := M))
  have hi : (smoothInclusion g e (1 : scalarAlgebra (E := E) (M := M)) : M → ℝ)
      =ᵐ[normalizedChartVolume g e] (fun _ => (1 : ℝ)) :=
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ := normalizedChartVolume g e) (1 : C(M, ℝ))
  have hmean : inner ℝ (smoothInclusion g e (1 : scalarAlgebra (E := E) (M := M))) G =
      ∫ p, G p ∂normalizedChartVolume g e := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hi] with p hp
    rw [hp]
    simp
  change inner ℝ (smoothInclusion g e (1 : scalarAlgebra (E := E) (M := M))) G = _ at h
  rw [hmean, smoothMultiplier_one, ContinuousLinearMap.id_apply] at h
  exact h.trans (real_inner_self_eq_norm_sq (completedGradient g e (graphEnergyLift g e u z)))

/-- On actual smooth inputs the constructed Gamma is the SAME literal metric
gradient-square class, rather than merely a value with a similar energy norm. -/
theorem closedGraphGamma_on_smooth
    (f : scalarAlgebra (E := E) (M := M))
    (hgraph : (smoothInclusion g e f, smoothInclusion g e (smoothLaplacian g f)) ∈
      closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (A B : ℝ) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, smoothInclusion g e f p ∈ Icc A B) :
    closedGraphGamma g e (smoothInclusion g e f) (smoothInclusion g e (smoothLaplacian g f))
      hgraph A B hbound = gammaClass g e f := by
  apply gamma_test_unique g e
    (graphEnergyLift g e (smoothInclusion g e f) (smoothInclusion g e (smoothLaplacian g f)))
    _ _ (closedGraphGamma_test g e _ _ hgraph A B hbound)
  intro h
  rw [graphEnergyLift_smooth_eq_embedding]
  have he : completedGradient g e (smoothEmbedding g e f) = gradientImage g e f :=
    completedGradient_on_smooth g e f
  rw [he]
  exact smooth_gamma_test_identity g e h f

/-- The actual smooth coefficient approximations extend the derived Gamma
identity to EVERY bounded original Lp2 coefficient and the actual bounded
field multiplier. These are coefficient approximations, not graph substitutes. -/
theorem closedGraphGamma_bounded_test
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (A B : ℝ) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc A B)
    (C : ℝ) (hC : 0 ≤ C) (w : Lp ℝ 2 (normalizedChartVolume g e))
    (hw : ∀ᵐ p ∂normalizedChartVolume g e, |w p| ≤ C) :
    inner ℝ w (closedGraphGamma g e u z hgraph A B hbound) =
      inner ℝ (boundedMultiplier g e C hC w hw
        (completedGradient g e (graphEnergyLift g e u z)))
        (completedGradient g e (graphEnergyLift g e u z)) := by
  let G := closedGraphGamma g e u z hgraph A B hbound
  let V := completedGradient g e (graphEnergyLift g e u z)
  let h := coefficientApproximation g e C hC w hw
  have hl : Tendsto (fun k => inner ℝ (smoothInclusion g e (h k)) G) atTop (𝓝 (inner ℝ w G)) :=
    (coefficientApproximation_tendsto g e C hC w hw).inner tendsto_const_nhds
  have hr : Tendsto (fun k => inner ℝ (smoothMultiplier g e (h k) V) V) atTop
      (𝓝 (inner ℝ (boundedMultiplier g e C hC w hw V) V)) :=
    (boundedMultiplier_tendsto g e C hC w hw V).inner tendsto_const_nhds
  apply tendsto_nhds_unique hl
  exact hr.congr' (Eventually.of_forall (fun k =>
    (closedGraphGamma_test g e u z hgraph A B hbound (h k)).symm))

/-- The actual bounded-coefficient Gamma pairing is the literal product
integral under the original normalized manifold measure. -/
theorem closedGraphGamma_bounded_integral
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (A B : ℝ) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc A B)
    (C : ℝ) (hC : 0 ≤ C) (w : Lp ℝ 2 (normalizedChartVolume g e))
    (hw : ∀ᵐ p ∂normalizedChartVolume g e, |w p| ≤ C) :
    (∫ p, w p * closedGraphGamma g e u z hgraph A B hbound p ∂normalizedChartVolume g e) =
      inner ℝ (boundedMultiplier g e C hC w hw
        (completedGradient g e (graphEnergyLift g e u z)))
        (completedGradient g e (graphEnergyLift g e u z)) := by
  have h := closedGraphGamma_bounded_test g e u z hgraph A B hbound C hC w hw
  rw [L2.inner_def] at h
  have he : (∫ p, inner ℝ (w p) (closedGraphGamma g e u z hgraph A B hbound p)
      ∂normalizedChartVolume g e) =
      ∫ p, w p * closedGraphGamma g e u z hgraph A B hbound p ∂normalizedChartVolume g e := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro p
    simp only [RCLike.inner_apply, conj_trivial]
    exact mul_comm _ _
  rwa [he] at h

/-- The actual closed graph's energy identity identifies the total Gamma
with minus the original Laplacian pairing, without a weak-IBP profile. -/
theorem closedGraphGamma_integral_by_parts
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (A B : ℝ) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc A B) :
    (∫ p, closedGraphGamma g e u z hgraph A B hbound p ∂normalizedChartVolume g e) =
      -inner ℝ z u := by
  have h := (graphEnergyLift_data g e u z hgraph).2 (graphEnergyLift g e u z)
  rw [(graphEnergyLift_data g e u z hgraph).1] at h
  exact (closedGraphGamma_integral g e u z hgraph A B hbound).trans
    ((real_inner_self_eq_norm_sq (completedGradient g e (graphEnergyLift g e u z))).symm.trans h)

/-- The genuine all-sign Ricci graph estimate passes to the CONSTRUCTED
Gamma class in the original Lp2 norm. The scalar bound and actual graph norms
are ordinary data; no Gamma bound is supplied as a premise. -/
theorem closedGraphGamma_norm_sq_le_graph
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (A B : ℝ) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc A B)
    (R : ℝ) (hR : ∀ᵐ p ∂normalizedChartVolume g e, |u p| ≤ R) :
    ‖closedGraphGamma g e u z hgraph A B hbound‖ ^ 2 ≤ R ^ 2 *
      (11 * ‖z‖ ^ 2 + 2 * |completedRicciLowerConstant g| * (‖u‖ * ‖z‖)) := by
  have hb : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc (-R) R :=
    hR.mono (fun _ hp => abs_le.mp hp)
  obtain ⟨f, hf, hu, hz⟩ := exists_bounded_smooth_graph_core g e u z hgraph (-R) R hb
  have hfR (k : ℕ) (p : M) : |(f k : M → ℝ) p| ≤ R := abs_le.mpr (hf k p)
  have hG := gammaClass_tendsto_closedGraphGamma g e u z hgraph A B hbound f R hfR hu hz
  have hl : Tendsto (fun k => ‖gammaClass g e (f k)‖ ^ 2) atTop
      (𝓝 (‖closedGraphGamma g e u z hgraph A B hbound‖ ^ 2)) := hG.norm.pow 2
  have hr : Tendsto (fun k => R ^ 2 *
      (11 * ‖smoothInclusion g e (smoothLaplacian g (f k))‖ ^ 2 +
        2 * |completedRicciLowerConstant g| *
          (‖smoothInclusion g e (f k)‖ * ‖smoothInclusion g e (smoothLaplacian g (f k))‖))) atTop
      (𝓝 (R ^ 2 * (11 * ‖z‖ ^ 2 + 2 * |completedRicciLowerConstant g| * (‖u‖ * ‖z‖)))) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.mul (hz.norm.pow 2)).add
      (tendsto_const_nhds.mul (hu.norm.mul hz.norm)))
  exact le_of_tendsto_of_tendsto hl hr (Eventually.of_forall (fun k =>
    gammaClass_norm_sq_le_graph g e (f k) R (hfR k)))

end NumStability.Geometry.Manifold.RiemannianClosedGraphGamma
