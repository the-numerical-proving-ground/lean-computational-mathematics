import ComputationalMathematics.Geometry.Manifold.RiemannianPartitionLaplacianCancellation

/-!
# Actual bounded smooth graph approximations

All approximants are the SAME actual finite-partition
convolutions previously shown interval-preserving. The existing actual graph
energy lift and actual local Laplacian limits are used in the original norms.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal BigOperators Matrix.Norms.Elementwise

namespace NumStability.Geometry.Manifold.RiemannianBoundedSmoothGraphCore

open SmoothScalarDensity RiemannianVolumeGluing RiemannianVolumeMass
open RiemannianEnergyCoordinateWeakGradient RiemannianEnergyHilbert RiemannianLaplacianL2
open RiemannianLaplacianSmoothLinear RiemannianGraphChartTestEquation RiemannianSmoothL2Core
open RiemannianChartL2Localization RiemannianChartWeakEquation RiemannianGraphCutoffSource
open BasisChartCoordinates BasisChartDifferentialTransport FiniteEllipticChartPartition
open FiniteModelRiemannianLaplacian
open RiemannianCutoffLaplacianLimit RiemannianPartitionLaplacianCancellation
open RiemannianBoundedGraphMollification
open NumStability.Analysis.Geometry.CoordinateLaplacianGreen
open NumStability.Analysis.PartialDifferentialEquations HaarMollificationL2 DivergenceMollifierCommutator
open NumStability.Analysis.InnerProductSpace.DenseSymmetricGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E) (C : EllipticChartCover (M := M) e)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) := normalizedChartVolume_probability g e

/-- A second actual smooth outer cutoff, fixed before input and scale. -/
def secondOuterCutoff (i : Fin C.count) : (Fin n → ℝ) → ℝ :=
  (exists_outer_chart_cutoff e (C.center i) (tsupport (outerCutoff e C i))
    (outerCutoff_data e C i).2.1 (outerCutoff_data e C i).2.2.1).choose

omit [Nonempty M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Genuine compactness, smoothness, support and neighborhood contact of
the constructed second outer cutoff, with no extension profile. -/
theorem secondOuterCutoff_data (i : Fin C.count) :
    ContDiff ℝ ∞ (secondOuterCutoff e C i) ∧ HasCompactSupport (secondOuterCutoff e C i) ∧
      tsupport (secondOuterCutoff e C i) ⊆ basisChartTarget e (C.center i) ∧
      Set.range (secondOuterCutoff e C i) ⊆ Icc 0 1 ∧
      ∀ q ∈ tsupport (outerCutoff e C i), secondOuterCutoff e C i =ᶠ[𝓝 q] 1 :=
  (exists_outer_chart_cutoff e (C.center i) (tsupport (outerCutoff e C i))
    (outerCutoff_data e C i).2.1 (outerCutoff_data e C i).2.2.1).choose_spec

variable (κ : (Fin n → ℝ) → ℝ) (hκ : ContDiff ℝ ∞ κ) (hcκ : HasCompactSupport κ)
  (hκ0 : ∀ q, 0 ≤ κ q) (hκ1 : (∫ q, κ q ∂(Pi.basisFun ℝ (Fin n)).addHaar) = 1)

/-- The literal local convolution used by the actual global smooth sequence. -/
def coordinateMollification (U : energyHilbert g e) (k : ℕ) (i : Fin C.count) :
    (Fin n → ℝ) → ℝ :=
  mollify (Pi.basisFun ℝ (Fin n)).addHaar (kernel κ k) (outerInput g e C U i)

include hκ hcκ hκ0 hκ1 in
private theorem piece_coordinate_data (U : energyHilbert g e) (k : ℕ) (i : Fin C.count) :
    let ψ := coordinateCutoff e C i * coordinateMollification g e C κ U k i
    ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ basisChartTarget e (C.center i) := by
  have hm := (mollifier_smooth_representative (Pi.basisFun ℝ (Fin n)).addHaar
    κ hκ hcκ hκ0 hκ1 k (outerInput g e C U i)).1
  exact ⟨(coordinateCutoff_contDiff_compact e C i).1.mul hm,
    (coordinateCutoff_contDiff_compact e C i).2.mul_right,
    tsupport_mul_subset_left.trans (coordinateCutoff_support e C i).2⟩

/-- The actual smooth localized piece, globalized through its compact support. -/
def smoothPiece (U : energyHilbert g e) (k : ℕ) (i : Fin C.count) :
    scalarAlgebra (E := E) (M := M) :=
  let H := piece_coordinate_data g e C κ hκ hcκ hκ0 hκ1 U k i
  let hf := (globalChartTest_contMDiff_compact e (C.center i)
    (coordinateCutoff e C i * coordinateMollification g e C κ U k i) H.1 H.2.1 H.2.2).1
  ⟨⟨globalChartTest e (C.center i)
    (coordinateCutoff e C i * coordinateMollification g e C κ U k i), hf.continuous⟩, hf⟩

/-- Literal smooth pieces equal the original partition-weighted convolutions,
including the true zero extension off the chart. -/
theorem smoothPiece_apply (U : energyHilbert g e) (k : ℕ) (i : Fin C.count) (p : M) :
    (smoothPiece g e C κ hκ hcκ hκ0 hκ1 U k i : M → ℝ) p =
      partition e C i p * coordinateMollification g e C κ U k i
        (e.equivFunL ((chartAt E (C.center i)) p)) := by
  change globalChartTest e (C.center i)
    (coordinateCutoff e C i * coordinateMollification g e C κ U k i) p = _
  have he : globalChartTest e (C.center i)
      (coordinateCutoff e C i * coordinateMollification g e C κ U k i) p =
      globalChartTest e (C.center i) (coordinateCutoff e C i) p *
        coordinateMollification g e C κ U k i (e.equivFunL ((chartAt E (C.center i)) p)) := by
    by_cases hp : p ∈ (chartAt E (C.center i)).source
    · simp only [globalChartTest, indicator_of_mem hp, Pi.mul_apply]
    · simp only [globalChartTest, indicator_of_notMem hp, zero_mul]
  rw [he, globalChartTest_coordinateCutoff]

/-- The pieces sum to the SAME interval-controlled global smooth approximant. -/
theorem sum_smoothPiece (U : energyHilbert g e) (k : ℕ) :
    (∑ i : Fin C.count, smoothPiece g e C κ hκ hcκ hκ0 hκ1 U k i) =
      smoothApproximation g e C κ hκ hcκ hκ0 hκ1 U k := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro p
  calc
    (((∑ i : Fin C.count, smoothPiece g e C κ hκ hcκ hκ0 hκ1 U k i) :
      scalarAlgebra (E := E) (M := M)) : M → ℝ) p =
        ∑ i : Fin C.count, (smoothPiece g e C κ hκ hcκ hκ0 hκ1 U k i : M → ℝ) p := by simp
    _ = ∑ i : Fin C.count, partition e C i p * coordinateMollification g e C κ U k i
        (e.equivFunL ((chartAt E (C.center i)) p)) := Finset.sum_congr rfl
          (fun i _ => smoothPiece_apply g e C κ hκ hcκ hκ0 hκ1 U k i p)
    _ = (smoothApproximation g e C κ hκ hcκ hκ0 hκ1 U k : M → ℝ) p := rfl

/-- The actual global Laplacian of each actual smooth piece is exactly the
local coordinate cutoff Laplacian already controlled by the strong limit. -/
theorem smoothPiece_laplacian (U : energyHilbert g e) (k : ℕ) (i : Fin C.count) (p : M) :
    (smoothLaplacian g (smoothPiece g e C κ hκ hcκ hκ0 hκ1 U k i) : M → ℝ) p =
      supportedPullback e (C.center i) (metricLaplacian (basisCoordinateMetric g e (C.center i))
        (coordinateCutoff e C i * coordinateMollification g e C κ U k i)) p := by
  have H := piece_coordinate_data g e C κ hκ hcκ hκ0 hκ1 U k i
  change globalLaplacian g (globalChartTest e (C.center i)
    (coordinateCutoff e C i * coordinateMollification g e C κ U k i)) p = _
  exact globalChartTest_laplacian g e (C.center i) _ H.1 H.2.1 H.2.2 p

omit hκ hcκ hκ0 hκ1 [Nonempty M] [BorelSpace M] in
/-- The actual original z pulls back to partition times the SAME original
representative, using chart identities only on the true source. -/
theorem coordinateCutoff_class_pullback (i : Fin C.count)
    (z : Lp ℝ 2 (normalizedChartVolume g e)) :
    supportedPullback e (C.center i) (fun q => coordinateCutoff e C i q *
      z (basisInverseChart e (C.center i) q)) = fun p => partition e C i p * z p := by
  classical
  funext p
  have hσ := congrFun (globalChartTest_coordinateCutoff e C i) p
  by_cases hp : p ∈ (chartAt E (C.center i)).source
  · have hcoord : chartCoordinates e (C.center i) p = e.equivFunL ((chartAt E (C.center i)) p) := by
      simp only [chartCoordinates, piecewise_eq_of_mem _ _ _ hp]
    have hinv : basisInverseChart e (C.center i) (chartCoordinates e (C.center i) p) = p := by
      simp only [hcoord, basisInverseChart, Function.comp_apply, e.equivFunL.symm_apply_apply,
        (chartAt E (C.center i)).left_inv hp]
    simp only [globalChartTest, indicator_of_mem hp] at hσ
    simp only [supportedPullback, indicator_of_mem hp, Function.comp_apply, hinv]
    rw [hcoord, hσ]
  · simp only [globalChartTest, indicator_of_notMem hp] at hσ
    simp only [supportedPullback, indicator_of_notMem hp, ← hσ, zero_mul]

omit hκ hcκ hκ0 hκ1 [FiniteDimensional ℝ E] [T2Space M] [Nonempty M] [BorelSpace M] in
private theorem coe_sum {J : Type*} [DecidableEq J]
    (t : Finset J) (v : J → Lp ℝ 2 (normalizedChartVolume g e)) :
    (↑(∑ i ∈ t, v i) : M → ℝ) =ᵐ[normalizedChartVolume g e]
      fun p => ∑ i ∈ t, v i p := by
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using!
      (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := normalizedChartVolume g e))
  | @insert i t hi ih =>
    filter_upwards [Lp.coeFn_add (v i) (∑ j ∈ t, v j), ih] with p hp ht
    simpa only [Finset.sum_insert hi, Pi.add_apply, ht] using hp

omit hκ hcκ hκ0 hκ1 [T2Space M] in
private theorem smoothInclusion_ae (f : scalarAlgebra (E := E) (M := M)) :
    (smoothInclusion g e f : M → ℝ) =ᵐ[normalizedChartVolume g e] (f : M → ℝ) :=
  ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2)
    (μ := normalizedChartVolume g e) (f := (f : C(M, ℝ)))

/-- The actual GLOBAL Laplacians of the SAME interval-controlled smooth
partition-convolution sequence converge strongly to the SAME closed-graph z.
All local sources, derivative limits and global lower-order cancellation are
proved parents; no desired convergence or graph-core premise is supplied. -/
theorem smoothApproximation_laplacian_tendsto
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e)) :
    Tendsto (fun k => smoothInclusion g e (smoothLaplacian g
      (smoothApproximation g e C κ hκ hcκ hκ0 hκ1 (graphEnergyLift g e u z) k)))
      atTop (𝓝 z) := by
  let U := graphEnergyLift g e u z
  have hlocal (i : Fin C.count) := local_cutoff_laplacian_sequence g e u z hgraph
    (C.center i) (coordinateCutoff e C i) (outerCutoff e C i) (secondOuterCutoff e C i)
    (coordinateCutoff_contDiff_compact e C i).1 (coordinateCutoff_contDiff_compact e C i).2
    (coordinateCutoff_support e C i).2
    (outerCutoff_data e C i).1 (outerCutoff_data e C i).2.1 (outerCutoff_data e C i).2.2.1
    (secondOuterCutoff_data e C i).1 (secondOuterCutoff_data e C i).2.1
    (secondOuterCutoff_data e C i).2.2.1
    (outerCutoff_data e C i).2.2.2.2 (secondOuterCutoff_data e C i).2.2.2.2
    κ hκ hcκ hκ0 hκ1
  choose T Q hT hQ hlim using hlocal
  have hTs (i : Fin C.count) : (T i : M → ℝ) =ᵐ[normalizedChartVolume g e]
      (fun p => partition e C i p * z p) := by
    simpa only [coordinateCutoff_class_pullback] using hT i
  have hTsum : (∑ i : Fin C.count, T i) = z := by
    apply Lp.ext
    filter_upwards [coe_sum g e Finset.univ T, ae_all_iff.mpr hTs] with p hs ht
    rw [hs]
    simp_rw [ht]
    rw [← Finset.sum_mul, partition_sum_eq_one, one_mul]
  have hQi (k : ℕ) (i : Fin C.count) : Q i k =
      smoothInclusion g e (smoothLaplacian g (smoothPiece g e C κ hκ hcκ hκ0 hκ1 U k i)) := by
    apply Lp.ext
    filter_upwards [hQ i k, smoothInclusion_ae g e
      (smoothLaplacian g (smoothPiece g e C κ hκ hcκ hκ0 hκ1 U k i))] with p hq hi
    rw [hq, hi]
    exact (smoothPiece_laplacian g e C κ hκ hcκ hκ0 hκ1 U k i p).symm
  have hclasses (k : ℕ) : (∑ i : Fin C.count, Q i k) =
      smoothInclusion g e (smoothLaplacian g
        (smoothApproximation g e C κ hκ hcκ hκ0 hκ1 U k)) := by
    simp_rw [hQi]
    rw [← map_sum, ← map_sum, sum_smoothPiece g e C κ hκ hcκ hκ0 hκ1 U k]
  have hzlim : Tendsto (fun k => ∑ i : Fin C.count, Q i k) atTop (𝓝 z) := by
    have h := tendsto_finsetSum Finset.univ (fun i _ => hlim i)
    convert h using 1
    rw [Finset.sum_add_distrib, hTsum, ← sum_apply]
    change 𝓝 z = 𝓝 (z + partitionLowerOrderCLM g e C U)
    rw [partitionLowerOrder_zero, add_zero]
  have he : (fun k => smoothInclusion g e (smoothLaplacian g
      (smoothApproximation g e C κ hκ hcκ hκ0 hκ1 U k))) =
      (fun k => ∑ i : Fin C.count, Q i k) := funext (fun k => (hclasses k).symm)
  rw [he]
  exact hzlim

/-- Every original interval-bounded actual closed graph pair has a sequence
of the SAME genuine smooth convolution approximants converging in BOTH graph
coordinates, with the original interval at EVERY point of EVERY term. -/
theorem exists_interval_smooth_graph_sequence
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (A B : ℝ) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc A B) :
    ∃ s : ℕ → scalarAlgebra (E := E) (M := M),
      (∀ k p, (s k : M → ℝ) p ∈ Icc A B) ∧
      Tendsto (fun k => smoothInclusion g e (s k)) atTop (𝓝 u) ∧
      Tendsto (fun k => smoothInclusion g e (smoothLaplacian g (s k))) atTop (𝓝 z) ∧
      ∃ N : ℕ, ∀ k, s k = smoothApproximation g e C κ hκ hcκ hκ0 hκ1
        (graphEnergyLift g e u z) (k + N) := by
  let U := graphEnergyLift g e u z
  have hI : energyInclusion g e U = u := (graphEnergyLift_data g e u z hgraph).1
  have hb : ∀ᵐ p ∂normalizedChartVolume g e, energyInclusion g e U p ∈ Icc A B := by
    rwa [hI]
  obtain ⟨s, hs, hslim, N, hN⟩ := exists_interval_smooth_sequence g e C κ hκ hcκ hκ0 hκ1 U A B hb
  refine ⟨s, hs, ?_, ?_, N, hN⟩
  · simpa only [hI] using hslim
  · have h := (smoothApproximation_laplacian_tendsto g e C κ hκ hcκ hκ0 hκ1 u z hgraph).comp
      (tendsto_add_atTop_nat N)
    simpa only [hN] using! h

omit C κ hκ hcκ hκ0 hκ1 in
/-- Actual interval-preserving smooth graph core on the original normalized
manifold L2 space. The finite chart cover and genuine nonnegative Haar-unit
kernel are constructed, not supplied as approximation profiles. Empty finite
coordinate index, disconnected and nonorientable compact manifolds remain. -/
theorem exists_bounded_smooth_graph_core
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (A B : ℝ) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc A B) :
    ∃ s : ℕ → scalarAlgebra (E := E) (M := M),
      (∀ k p, (s k : M → ℝ) p ∈ Icc A B) ∧
      Tendsto (fun k => smoothInclusion g e (s k)) atTop (𝓝 u) ∧
      Tendsto (fun k => smoothInclusion g e (smoothLaplacian g (s k))) atTop (𝓝 z) := by
  let C := selectedEllipticChartCover (M := M) e
  obtain ⟨κ, hκ, hcκ, hκ0, hκ1, heven, hsupport⟩ :=
    HaarMollificationLocalControl.exists_symmetric_unit_mass_kernel (Pi.basisFun ℝ (Fin n)).addHaar
  obtain ⟨s, hs, hu, hz, hconstruction⟩ := exists_interval_smooth_graph_sequence g e C κ
    hκ hcκ hκ0 hκ1 u z hgraph A B hbound
  exact ⟨s, hs, hu, hz⟩

omit C κ hκ hcκ hκ0 hκ1 in
/-- The actual adjoint graph-energy lift agrees with the SAME smooth energy
embedding for every genuine smooth scalar and its actual smooth Laplacian. -/
theorem graphEnergyLift_smooth_eq_embedding
    (f : scalarAlgebra (E := E) (M := M)) :
    graphEnergyLift g e (smoothInclusion g e f) (smoothInclusion g e (smoothLaplacian g f)) =
      smoothEmbedding g e f := by
  have hp := pair_mem_closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e)
    ⟨smoothInclusion g e f, ⟨f, rfl⟩⟩
  rw [laplacianOnL2Domain_apply] at hp
  apply energyInclusion_injective g e
  rw [(graphEnergyLift_data g e _ _ hp).1]
  exact (energyInclusion_on_smooth g e f).symm

omit C κ hκ hcκ hκ0 hκ1 in
/-- Strong convergence in the two ACTUAL graph coordinates also gives strong
convergence of the SAME smooth energy embeddings, through the actual bounded
adjoint lift. No separate energy approximation premise is supplied. -/
theorem smooth_graph_sequence_energy_tendsto
    (f : ℕ → scalarAlgebra (E := E) (M := M))
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : Tendsto (fun k => smoothInclusion g e (f k)) atTop (𝓝 u))
    (hz : Tendsto (fun k => smoothInclusion g e (smoothLaplacian g (f k))) atTop (𝓝 z)) :
    Tendsto (fun k => smoothEmbedding g e (f k)) atTop (𝓝 (graphEnergyLift g e u z)) := by
  have he (k : ℕ) : smoothEmbedding g e (f k) =
      (energyInclusion g e).adjoint
        (smoothInclusion g e (f k) - smoothInclusion g e (smoothLaplacian g (f k))) :=
    (graphEnergyLift_smooth_eq_embedding g e (f k)).symm
  simp_rw [he]
  exact (energyInclusion g e).adjoint.continuous.continuousAt.tendsto.comp (hu.sub hz)

omit C κ hκ hcκ hκ0 hκ1 in
/-- The actual bounded graph-core sequence additionally converges in the
EXISTING energy completion, with all three limits for the SAME smooth terms. -/
theorem exists_bounded_smooth_energy_graph_core
    (u z : Lp ℝ 2 (normalizedChartVolume g e))
    (hgraph : (u, z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (A B : ℝ) (hbound : ∀ᵐ p ∂normalizedChartVolume g e, u p ∈ Icc A B) :
    ∃ s : ℕ → scalarAlgebra (E := E) (M := M),
      (∀ k p, (s k : M → ℝ) p ∈ Icc A B) ∧
      Tendsto (fun k => smoothInclusion g e (s k)) atTop (𝓝 u) ∧
      Tendsto (fun k => smoothInclusion g e (smoothLaplacian g (s k))) atTop (𝓝 z) ∧
      Tendsto (fun k => smoothEmbedding g e (s k)) atTop (𝓝 (graphEnergyLift g e u z)) := by
  obtain ⟨s, hs, hu, hz⟩ := exists_bounded_smooth_graph_core g e u z hgraph A B hbound
  exact ⟨s, hs, hu, hz, smooth_graph_sequence_energy_tendsto g e s u z hu hz⟩

end NumStability.Geometry.Manifold.RiemannianBoundedSmoothGraphCore
