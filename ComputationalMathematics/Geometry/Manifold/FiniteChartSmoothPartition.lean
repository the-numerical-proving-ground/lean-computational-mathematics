import ComputationalMathematics.Geometry.Manifold.RiemannianVolumeGluing
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Actual finite chart-subordinate smooth partitions and coordinate cutoffs

The given finite chart cover supplies the
actual subordinate smooth partition by the pinned existence theorem. Its
literal finite sum is one and the finite sum of its actual manifold
derivatives is zero. Coordinate cutoffs are genuine indicators of actual
chart targets, not raw inverse-chart composites outside those targets.
Compact image support and actual chart smoothness prove global smoothness,
compact support and target containment. No partition, extension, global IBP,
divergence, heat or concentration profile is a premise. The original full
model norm and all finite-dimensional endpoints are retained.
-/

noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators

namespace NumStability.Geometry.Manifold.FiniteChartSmoothPartition

open RiemannianVolumeGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M] [CompactSpace M]

private theorem partition_exists (C : FiniteChartCover (E := E) (M := M)) :
    ∃ φ : SmoothPartitionOfUnity (Fin C.count) (𝓘(ℝ, E)) M univ,
      φ.IsSubordinate (fun i => (chartAt E (C.center i)).source) := by
  apply SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, E)) isClosed_univ
    (fun i : Fin C.count => (chartAt E (C.center i)).source)
    (fun i => (chartAt E (C.center i)).open_source)
  intro p _hp
  obtain ⟨i, hi⟩ := C.covers p
  exact mem_iUnion.mpr ⟨i, hi⟩

/-- One actual chosen smooth partition, indexed by exactly the given cover. -/
def finiteChartPartition (C : FiniteChartCover (E := E) (M := M)) :
    SmoothPartitionOfUnity (Fin C.count) (𝓘(ℝ, E)) M univ :=
  (partition_exists C).choose

/-- Subordination is a conclusion of actual partition construction. -/
theorem finiteChartPartition_subordinate (C : FiniteChartCover (E := E) (M := M)) :
    (finiteChartPartition C).IsSubordinate (fun i => (chartAt E (C.center i)).source) :=
  (partition_exists C).choose_spec

/-- The genuine finite sum of the actual partition is one everywhere. -/
theorem finiteChartPartition_sum_eq_one
    (C : FiniteChartCover (E := E) (M := M)) (p : M) :
    (∑ i : Fin C.count, finiteChartPartition C i p) = 1 := by
  simpa only [finsum_eq_sum_of_fintype] using
    (finiteChartPartition C).sum_eq_one (mem_univ p)

/-- Differentiating the actual finite sum gives zero, with the original
model as the underlying source of the actual tangent derivative. -/
theorem finiteChartPartition_mfderiv_sum_eq_zero
    (C : FiniteChartCover (E := E) (M := M)) (p : M) :
    (∑ i : Fin C.count, mfderiv (𝓘(ℝ, E)) 𝓘(ℝ) (finiteChartPartition C i) p) =
      (0 : E →L[ℝ] ℝ) := by
  have hsumfun : (∑ i : Fin C.count, (fun x : M => finiteChartPartition C i x)) =
      (fun _ : M => (1 : ℝ)) := by
    funext x
    simpa only [Finset.sum_apply] using finiteChartPartition_sum_eq_one C x
  have hd := HasMFDerivAt.sum (t := Finset.univ)
    (fun (i : Fin C.count) _hi =>
      ((finiteChartPartition C i).contMDiff.mdifferentiable (by simp) p).hasMFDerivAt)
  rw [hsumfun] at hd
  simpa only [mfderiv_const] using! hd.mfderiv.symm

/-- The same construction applied to the already chosen actual finite cover. -/
abbrev selectedChartPartition :=
  finiteChartPartition (selectedChartCover (E := E) (M := M))

/-- The cutoff is explicitly zero outside the actual chart target. -/
def coordinateCutoff (C : FiniteChartCover (E := E) (M := M)) (i : Fin C.count) : E → ℝ :=
  (chartAt E (C.center i)).target.indicator
    (fun y => finiteChartPartition C i ((chartAt E (C.center i)).symm y))

/-- Only on the actual target is the cutoff the inverse-chart composite. -/
theorem coordinateCutoff_apply_of_mem
    (C : FiniteChartCover (E := E) (M := M)) (i : Fin C.count)
    (y : E) (hy : y ∈ (chartAt E (C.center i)).target) :
    coordinateCutoff C i y = finiteChartPartition C i ((chartAt E (C.center i)).symm y) :=
  indicator_of_mem hy _

private theorem image_partition_support_compact
    (C : FiniteChartCover (E := E) (M := M)) (i : Fin C.count) :
    IsCompact ((chartAt E (C.center i)) '' tsupport (finiteChartPartition C i)) :=
  (isClosed_tsupport (finiteChartPartition C i)).isCompact.image_of_continuousOn
    ((chartAt E (C.center i)).continuousOn.mono (finiteChartPartition_subordinate C i))

private theorem cutoff_support_image
    (C : FiniteChartCover (E := E) (M := M)) (i : Fin C.count) :
    tsupport (coordinateCutoff C i) ⊆
      (chartAt E (C.center i)) '' tsupport (finiteChartPartition C i) := by
  change closure (Function.support (coordinateCutoff C i)) ⊆ _
  apply closure_minimal _ (image_partition_support_compact C i).isClosed
  intro y hy
  have hncut : coordinateCutoff C i y ≠ 0 := hy
  by_cases hyt : y ∈ (chartAt E (C.center i)).target
  · have hnonzero : finiteChartPartition C i ((chartAt E (C.center i)).symm y) ≠ 0 := by
      simpa only [coordinateCutoff, indicator_of_mem hyt] using hncut
    exact ⟨(chartAt E (C.center i)).symm y, subset_tsupport _ hnonzero,
      (chartAt E (C.center i)).right_inv hyt⟩
  · exact (hncut (by simp only [coordinateCutoff, indicator_of_notMem hyt])).elim

/-- Compact image support is contained in the ACTUAL chart target. -/
theorem coordinateCutoff_tsupport_subset
    (C : FiniteChartCover (E := E) (M := M)) (i : Fin C.count) :
    tsupport (coordinateCutoff C i) ⊆ (chartAt E (C.center i)).target := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := cutoff_support_image C i hy
  exact (chartAt E (C.center i)).map_source (finiteChartPartition_subordinate C i hx)

/-- Actual inverse-chart smoothness on the target and the genuine zero
germ off compact image support prove global smoothness and compact support. -/
theorem coordinateCutoff_contDiff_compact
    (C : FiniteChartCover (E := E) (M := M)) (i : Fin C.count) :
    ContDiff ℝ ∞ (coordinateCutoff C i) ∧ HasCompactSupport (coordinateCutoff C i) := by
  have hraw : ContDiffOn ℝ ∞
      (fun y : E => finiteChartPartition C i ((chartAt E (C.center i)).symm y))
      (chartAt E (C.center i)).target := by
    exact ((finiteChartPartition C i).contMDiff.comp_contMDiffOn
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := C.center i))).contDiffOn
  have hlocal : ContDiffOn ℝ ∞ (coordinateCutoff C i) (chartAt E (C.center i)).target :=
    hraw.congr (fun y hy => coordinateCutoff_apply_of_mem C i y hy)
  have hglobal : ContDiff ℝ ∞ (coordinateCutoff C i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ (chartAt E (C.center i)).target
    · exact hlocal.contDiffAt ((chartAt E (C.center i)).open_target.mem_nhds hy)
    · have hnot : y ∉ tsupport (coordinateCutoff C i) :=
        fun hys => hy (coordinateCutoff_tsupport_subset C i hys)
      have hz : coordinateCutoff C i =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E => (0 : ℝ)) y).congr_of_eventuallyEq hz
  exact ⟨hglobal, (image_partition_support_compact C i).of_isClosed_subset
    (isClosed_tsupport _) (cutoff_support_image C i)⟩

end NumStability.Geometry.Manifold.FiniteChartSmoothPartition
