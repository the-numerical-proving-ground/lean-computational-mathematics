import ComputationalMathematics.Geometry.Manifold.RiemannianLaplacianL2

/-!
# Symmetric pairing between two actual closed metric-Laplacian graph pairs

Scalar inner-product continuity extends the already
proved original smooth-domain symmetry to both actual graph-closure inputs.
No symmetry, regularity, selfadjoint-domain or pairing profile is supplied.
-/

noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace NumStability.Geometry.Manifold.RiemannianClosedGraphPairing

open RiemannianVolumeGluing RiemannianSmoothL2Core RiemannianLaplacianL2
open NumStability.Analysis.InnerProductSpace.DenseSymmetricGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Actual scalar closedness extends the original metric operator symmetry
to every pair of pairs in its genuine ambient graph closure. -/
theorem closedGraph_pairing_closed
    (u z v w : Lp ℝ 2 (normalizedChartVolume g e))
    (hu : (u,z) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e))
    (hv : (v,w) ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e)) :
    inner ℝ z v = inner ℝ u w := by
  have hc : IsClosed {p : Lp ℝ 2 (normalizedChartVolume g e) × Lp ℝ 2 (normalizedChartVolume g e) |
      inner ℝ z p.1 = inner ℝ u p.2} :=
    isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)
  have hs : (graph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e) :
      Set (Lp ℝ 2 (normalizedChartVolume g e) × Lp ℝ 2 (normalizedChartVolume g e))) ⊆
      {p | inner ℝ z p.1 = inner ℝ u p.2} := by
    rintro p ⟨x, rfl⟩
    exact closedGraph_pairing (normalizedSmoothDomain g e) (laplacianOnL2Domain g e)
      (laplacianOnL2Domain_symmetric g e) hu x
  have h := closure_minimal hs hc hv
  exact h

end NumStability.Geometry.Manifold.RiemannianClosedGraphPairing
