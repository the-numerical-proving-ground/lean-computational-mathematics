import ComputationalMathematics.Geometry.Manifold.RiemannianResolvent
import ComputationalMathematics.Analysis.InnerProductSpace.DenseSymmetricGraph
import Mathlib.Tactic.Abel

/-!
# Exact actual smooth Laplacian graph-closure criterion

The already proved actual identity
R(f-Delta f)=f identifies the actual smooth graph with the image of the
actual shifted-smooth range under v |-> (Rv,Rv-v). Both directions extend
through genuine ambient closure by continuity. Thus the actual smooth graph
closure is characterized exactly by the actual resolvent equation AND
membership of x-y in the closure of the actual shifted-smooth range.

No density of that shifted range, operator graph-core or elliptic regularity
is assumed. Establishing its actual density remains the analytic obligation;
the I+D form norm does not establish it. Original spaces, operators, norms,
normalized volume and all finite model endpoints including zero are retained.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set MeasureTheory
open scoped Topology ContDiff ENNReal Manifold

namespace NumStability.Geometry.Manifold.RiemannianLaplacianGraphClosure

open SmoothScalarDensity RiemannianLaplacianL2 RiemannianLaplacianSmoothLinear RiemannianSmoothL2Core
open RiemannianVolumeGluing RiemannianResolvent
open NumStability.Analysis.InnerProductSpace.DenseSymmetricGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The literal genuine smooth map f |-> f-Delta f in the SAME actual L2 space. -/
def shiftedSmooth (f : scalarAlgebra (E := E) (M := M)) : Lp ℝ 2 (normalizedChartVolume g e) :=
  smoothInclusion g e f - smoothInclusion g e (smoothLaplacian g f)

/-- The literal actual resolvent graph parametrization, with no supplied graph or domain. -/
def resolventGraphPoint (v : Lp ℝ 2 (normalizedChartVolume g e)) :
    Lp ℝ 2 (normalizedChartVolume g e) × Lp ℝ 2 (normalizedChartVolume g e) :=
  (metricResolvent g e v, metricResolvent g e v - v)

private theorem graphPoint_continuous : Continuous (resolventGraphPoint g e) :=
  (metricResolvent g e).continuous.prodMk ((metricResolvent g e).continuous.sub continuous_id)

set_option backward.isDefEq.respectTransparency false in
/-- Continuity of subtraction carries every actual smooth graph-closure pair to the actual shifted-range closure. -/
theorem closedGraph_difference_mem
    {z : Lp ℝ 2 (normalizedChartVolume g e) × Lp ℝ 2 (normalizedChartVolume g e)}
    (hz : z ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e)) :
    z.1 - z.2 ∈ closure (Set.range (shiftedSmooth g e)) := by
  have hc : IsClosed {w : Lp ℝ 2 (normalizedChartVolume g e) × Lp ℝ 2 (normalizedChartVolume g e) |
      w.1 - w.2 ∈ closure (Set.range (shiftedSmooth g e))} :=
    isClosed_closure.preimage (continuous_fst.sub continuous_snd)
  have hs : (graph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e) :
      Set (Lp ℝ 2 (normalizedChartVolume g e) × Lp ℝ 2 (normalizedChartVolume g e))) ⊆
      {w | w.1 - w.2 ∈ closure (Set.range (shiftedSmooth g e))} := by
    rintro _ ⟨a, rfl⟩
    change (a : Lp ℝ 2 (normalizedChartVolume g e)) - laplacianOnL2Domain g e a ∈
      closure (Set.range (shiftedSmooth g e))
    obtain ⟨f, hf⟩ := a.property
    have ha : a = ⟨smoothInclusion g e f, ⟨f, rfl⟩⟩ := Subtype.ext hf.symm
    rw [ha, laplacianOnL2Domain_apply]
    exact subset_closure ⟨f, rfl⟩
  exact closure_minimal hs hc hz

set_option backward.isDefEq.respectTransparency false in
/-- The actual R(f-Delta f)=f identity extends to every actual smooth graph-closure point. -/
theorem closedGraph_resolvent_identity
    {z : Lp ℝ 2 (normalizedChartVolume g e) × Lp ℝ 2 (normalizedChartVolume g e)}
    (hz : z ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e)) :
    metricResolvent g e (z.1 - z.2) = z.1 := by
  have hc : IsClosed {w : Lp ℝ 2 (normalizedChartVolume g e) × Lp ℝ 2 (normalizedChartVolume g e) |
      metricResolvent g e (w.1 - w.2) = w.1} :=
    isClosed_eq ((metricResolvent g e).continuous.comp (continuous_fst.sub continuous_snd)) continuous_fst
  have hs : (graph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e) :
      Set (Lp ℝ 2 (normalizedChartVolume g e) × Lp ℝ 2 (normalizedChartVolume g e))) ⊆
      {w | metricResolvent g e (w.1 - w.2) = w.1} := by
    rintro _ ⟨a, rfl⟩
    change metricResolvent g e ((a : Lp ℝ 2 (normalizedChartVolume g e)) - laplacianOnL2Domain g e a) = _
    obtain ⟨f, hf⟩ := a.property
    have ha : a = ⟨smoothInclusion g e f, ⟨f, rfl⟩⟩ := Subtype.ext hf.symm
    rw [ha, laplacianOnL2Domain_apply]
    exact metricResolvent_on_smooth g e f
  exact closure_minimal hs hc hz

set_option backward.isDefEq.respectTransparency false in
/-- A resolvent-parametrized pair belongs to the actual smooth graph closure EXACTLY when its actual parameter lies in the shifted-smooth range closure. -/
theorem resolventGraphPoint_mem_iff (v : Lp ℝ 2 (normalizedChartVolume g e)) :
    resolventGraphPoint g e v ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e) ↔
      v ∈ closure (Set.range (shiftedSmooth g e)) := by
  constructor
  · intro hv
    have hd := closedGraph_difference_mem g e hv
    have he : (resolventGraphPoint g e v).1 - (resolventGraphPoint g e v).2 = v := by
      change metricResolvent g e v - (metricResolvent g e v - v) = v
      exact sub_sub_self (metricResolvent g e v) v
    rw [he] at hd
    exact hd
  · intro hv
    have hc : IsClosed {w : Lp ℝ 2 (normalizedChartVolume g e) |
        resolventGraphPoint g e w ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e)} :=
      (Submodule.isClosed_topologicalClosure _).preimage (graphPoint_continuous g e)
    have hs : Set.range (shiftedSmooth g e) ⊆
        {w | resolventGraphPoint g e w ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e)} := by
      rintro _ ⟨f, rfl⟩
      have he : resolventGraphPoint g e (shiftedSmooth g e f) =
          (smoothInclusion g e f, smoothInclusion g e (smoothLaplacian g f)) := by
        change (metricResolvent g e (smoothInclusion g e f - smoothInclusion g e (smoothLaplacian g f)),
          metricResolvent g e (smoothInclusion g e f - smoothInclusion g e (smoothLaplacian g f)) -
            (smoothInclusion g e f - smoothInclusion g e (smoothLaplacian g f))) = _
        simp only [metricResolvent_on_smooth]
        apply Prod.ext
        · rfl
        · change smoothInclusion g e f - (smoothInclusion g e f -
            smoothInclusion g e (smoothLaplacian g f)) = smoothInclusion g e (smoothLaplacian g f)
          exact sub_sub_self (smoothInclusion g e f) (smoothInclusion g e (smoothLaplacian g f))
      change resolventGraphPoint g e (shiftedSmooth g e f) ∈
        closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e)
      rw [he]
      have hp := pair_mem_closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e)
        ⟨smoothInclusion g e f, ⟨f, rfl⟩⟩
      rwa [laplacianOnL2Domain_apply] at hp
    exact closure_minimal hs hc hv

set_option backward.isDefEq.respectTransparency false in
/-- Exact characterization of the actual smooth Laplacian graph closure; the remaining range density is not assumed. -/
theorem closedGraph_mem_iff
    (z : Lp ℝ 2 (normalizedChartVolume g e) × Lp ℝ 2 (normalizedChartVolume g e)) :
    z ∈ closedGraph (normalizedSmoothDomain g e) (laplacianOnL2Domain g e) ↔
      metricResolvent g e (z.1 - z.2) = z.1 ∧
        z.1 - z.2 ∈ closure (Set.range (shiftedSmooth g e)) := by
  constructor
  · intro hz
    exact ⟨closedGraph_resolvent_identity g e hz, closedGraph_difference_mem g e hz⟩
  · rintro ⟨hR, hd⟩
    have hp := (resolventGraphPoint_mem_iff g e (z.1 - z.2)).mpr hd
    have he : resolventGraphPoint g e (z.1 - z.2) = z := by
      apply Prod.ext
      · exact hR
      · change metricResolvent g e (z.1 - z.2) - (z.1 - z.2) = z.2
        rw [hR]
        exact sub_sub_self z.1 z.2
    rwa [he] at hp

end NumStability.Geometry.Manifold.RiemannianLaplacianGraphClosure
