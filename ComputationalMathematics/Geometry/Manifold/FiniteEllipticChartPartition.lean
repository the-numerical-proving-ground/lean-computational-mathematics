import ComputationalMathematics.Geometry.Manifold.BasisChartDifferentialTransport
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Compactness.Compact

/-!
# Actual finite partitions inside energy-controlled coordinate balls

Actual chart openness chooses a positive radius at every point with its
fourfold closed coordinate ball still inside the true target. Compactness
chooses a genuine finite subcover by much smaller inverse-chart balls.
The pinned smooth partition theorem supplies an actual finite subordinate
partition. The genuine indicator coordinate cutoff is proved globally smooth,
compactly supported, and supported in that SMALL coordinate ball. No
partition, shrinking-cover, cutoff-extension or energy profile is supplied.
The original E and finite Pi norms and charted-space structure are unchanged,
with intrinsic dimension zero permitted. This is the geometric localization
needed for actual global approximants, not yet their L2/energy assembly.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators

namespace NumStability.Geometry.Manifold.FiniteEllipticChartPartition
open BasisChartCoordinates BasisChartDifferentialTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  {ι : Type*} [Fintype ι]

/-- The actual coordinate value of the center in its actual chart. -/
def basisPoint (e : Module.Basis ι ℝ E) (a : M) : ι → ℝ :=
  e.equivFunL ((chartAt E a) a)

/-- The small neighborhood is explicitly within the actual chart source. -/
def smallNeighborhood (e : Module.Basis ι ℝ E) (a : M) (r : ℝ) : Set M :=
  (chartAt E a).source ∩ (chartAt E a) ⁻¹'
    (e.equivFunL ⁻¹' Metric.ball (basisPoint e a) (r / 16))

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [IsManifold (𝓘(ℝ, E)) ∞ M] in
private theorem small_isOpen (e : Module.Basis ι ℝ E) (a : M) (r : ℝ) :
    IsOpen (smallNeighborhood e a r) :=
  (chartAt E a).isOpen_inter_preimage (Metric.isOpen_ball.preimage e.equivFunL.continuous)

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [IsManifold (𝓘(ℝ, E)) ∞ M] in
private theorem center_mem_small (e : Module.Basis ι ℝ E) (a : M) {r : ℝ} (hr : 0 < r) :
    a ∈ smallNeighborhood e a r :=
  ⟨mem_chart_source E a, Metric.mem_ball_self (x := basisPoint e a) (ε := r / 16) (by positivity)⟩

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [IsManifold (𝓘(ℝ, E)) ∞ M] in
private theorem exists_radius (e : Module.Basis ι ℝ E) (a : M) :
    ∃ r > (0 : ℝ), Metric.closedBall (basisPoint e a) (4 * r) ⊆ basisChartTarget e a := by
  have hp : basisPoint e a ∈ basisChartTarget e a := by
    change e.equivFunL.symm (e.equivFunL ((chartAt E a) a)) ∈ (chartAt E a).target
    simpa only [e.equivFunL.symm_apply_apply] using (chartAt E a).map_source (mem_chart_source E a)
  obtain ⟨ε, hε, hεT⟩ := Metric.isOpen_iff.mp (basisChartTarget_isOpen e a) (basisPoint e a) hp
  refine ⟨ε / 8, by positivity, ?_⟩
  exact (Metric.closedBall_subset_ball (by linarith)).trans hεT

/-- Finite actual chart data with the required strict inner/outer separation.
It supplies geometry only; no metric, PDE, smoothing or energy estimate field. -/
structure EllipticChartCover (e : Module.Basis ι ℝ E) where
  /-- The number of charts. -/
  count : ℕ
  /-- The centre of each chart, a point of `M`. -/
  center : Fin count → M
  /-- The radius of each chart, measured in the coordinates given by `e`. -/
  radius : Fin count → ℝ
  radius_pos : ∀ i, 0 < radius i
  outer_subset : ∀ i, Metric.closedBall (basisPoint e (center i)) (4 * radius i) ⊆
    basisChartTarget e (center i)
  covers : ∀ p : M, ∃ i, p ∈ smallNeighborhood e (center i) (radius i)

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold (𝓘(ℝ, E)) ∞ M] in
/-- Actual chart openness and compactness CONSTRUCT a true finite small-ball cover. -/
theorem exists_ellipticChartCover (e : Module.Basis ι ℝ E) : Nonempty (EllipticChartCover (M := M) e) := by
  classical
  choose r hr houter using exists_radius (M := M) e
  let U : M → Set M := fun a => smallNeighborhood e a (r a)
  have hcover : (univ : Set M) ⊆ ⋃ a, U a := fun p _ => mem_iUnion.mpr ⟨p, center_mem_small e p (hr p)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U (fun a => small_isOpen e a (r a)) hcover
  let J := {a : M // a ∈ t}
  let q : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  refine ⟨{ count := Fintype.card J
            center := fun i => (q i).val
            radius := fun i => r (q i).val
            radius_pos := fun i => hr (q i).val
            outer_subset := fun i => houter (q i).val
            covers := ?_ }⟩
  intro p
  obtain ⟨a, ha⟩ := mem_iUnion.mp (ht (mem_univ p))
  obtain ⟨hat, hp⟩ := mem_iUnion.mp ha
  refine ⟨q.symm ⟨a, hat⟩, ?_⟩
  simpa only [q.apply_symm_apply] using hp

/-- The actual finite cover chosen from the just proved existence theorem. -/
def selectedEllipticChartCover (e : Module.Basis ι ℝ E) : EllipticChartCover (M := M) e :=
  Classical.choice (exists_ellipticChartCover e)

private theorem partition_exists (e : Module.Basis ι ℝ E) (C : EllipticChartCover (M := M) e) :
    ∃ φ : SmoothPartitionOfUnity (Fin C.count) (𝓘(ℝ, E)) M univ,
      φ.IsSubordinate (fun i => smallNeighborhood e (C.center i) (C.radius i)) := by
  apply SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, E)) isClosed_univ
    (fun i : Fin C.count => smallNeighborhood e (C.center i) (C.radius i))
    (fun i => small_isOpen e _ _)
  intro p _
  obtain ⟨i, hi⟩ := C.covers p
  exact mem_iUnion.mpr ⟨i, hi⟩

/-- The actual smooth partition subordinate to the genuinely small balls. -/
def partition (e : Module.Basis ι ℝ E) (C : EllipticChartCover (M := M) e) :
    SmoothPartitionOfUnity (Fin C.count) (𝓘(ℝ, E)) M univ :=
  (partition_exists e C).choose

theorem partition_subordinate (e : Module.Basis ι ℝ E) (C : EllipticChartCover (M := M) e) :
    (partition e C).IsSubordinate (fun i => smallNeighborhood e (C.center i) (C.radius i)) :=
  (partition_exists e C).choose_spec

theorem partition_sum_eq_one (e : Module.Basis ι ℝ E) (C : EllipticChartCover (M := M) e) (p : M) :
    (∑ i : Fin C.count, partition e C i p) = 1 := by
  simpa only [finsum_eq_sum_of_fintype] using (partition e C).sum_eq_one (mem_univ p)

/-- The true target indicator is essential outside the chart, even though its
support is eventually proved to lie much deeper inside that target. -/
def coordinateCutoff (e : Module.Basis ι ℝ E) (C : EllipticChartCover (M := M) e)
    (i : Fin C.count) : (ι → ℝ) → ℝ :=
  (basisChartTarget e (C.center i)).indicator
    (fun z => partition e C i (basisInverseChart e (C.center i) z))

private theorem coordinate_image_compact (e : Module.Basis ι ℝ E)
    (C : EllipticChartCover (M := M) e) (i : Fin C.count) :
    IsCompact ((fun p => e.equivFunL ((chartAt E (C.center i)) p)) '' tsupport (partition e C i)) := by
  have hs : tsupport (partition e C i) ⊆ (chartAt E (C.center i)).source :=
    fun p hp => (partition_subordinate e C i hp).1
  exact (isClosed_tsupport (partition e C i)).isCompact.image_of_continuousOn
    (e.equivFunL.continuous.comp_continuousOn ((chartAt E (C.center i)).continuousOn.mono hs))

private theorem cutoff_support_image (e : Module.Basis ι ℝ E)
    (C : EllipticChartCover (M := M) e) (i : Fin C.count) :
    tsupport (coordinateCutoff e C i) ⊆
      (fun p => e.equivFunL ((chartAt E (C.center i)) p)) '' tsupport (partition e C i) := by
  apply closure_minimal _ (coordinate_image_compact e C i).isClosed
  intro z hz
  have hn : coordinateCutoff e C i z ≠ 0 := hz
  by_cases hzT : z ∈ basisChartTarget e (C.center i)
  · have hnonzero : partition e C i (basisInverseChart e (C.center i) z) ≠ 0 := by
      simpa only [coordinateCutoff, indicator_of_mem hzT] using hn
    refine ⟨basisInverseChart e (C.center i) z, subset_tsupport _ hnonzero, ?_⟩
    simp only [basisInverseChart, Function.comp_apply, (chartAt E (C.center i)).right_inv hzT,
      e.equivFunL.apply_symm_apply]
  · exact (hn (indicator_of_notMem hzT _)).elim

/-- The genuine coordinate cutoff is supported in the SMALL inner ball,
strictly inside the later energy-controlled radius r/4 and the chart target. -/
theorem coordinateCutoff_support (e : Module.Basis ι ℝ E)
    (C : EllipticChartCover (M := M) e) (i : Fin C.count) :
    tsupport (coordinateCutoff e C i) ⊆
      Metric.closedBall (basisPoint e (C.center i)) (C.radius i / 16) ∧
    tsupport (coordinateCutoff e C i) ⊆ basisChartTarget e (C.center i) := by
  have hball : tsupport (coordinateCutoff e C i) ⊆
      Metric.closedBall (basisPoint e (C.center i)) (C.radius i / 16) := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := cutoff_support_image e C i hz
    exact Metric.ball_subset_closedBall (partition_subordinate e C i hp).2
  refine ⟨hball, hball.trans ?_⟩
  exact (Metric.closedBall_subset_closedBall (by have h := C.radius_pos i; linarith)).trans (C.outer_subset i)

set_option backward.isDefEq.respectTransparency false in
/-- Actual compact image support and chart smoothness prove global C-infinity
and compact support, with no extension premise or globally smooth raw inverse. -/
theorem coordinateCutoff_contDiff_compact (e : Module.Basis ι ℝ E)
    (C : EllipticChartCover (M := M) e) (i : Fin C.count) :
    ContDiff ℝ ∞ (coordinateCutoff e C i) ∧ HasCompactSupport (coordinateCutoff e C i) := by
  let a := C.center i
  let T := basisChartTarget e a
  have hi : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (chartAt E a).symm (chartAt E a).target :=
    contMDiffOn_chart_symm (I := 𝓘(ℝ, E))
  have he : ContMDiffOn (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E)) ∞ e.equivFunL.symm T :=
    e.equivFunL.symm.contDiff.contMDiff.contMDiffOn
  have hinv : ContMDiffOn (𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E)) ∞ (basisInverseChart e a) T :=
    hi.comp he (fun _ hz => hz)
  have hraw : ContDiffOn ℝ ∞ (fun z => partition e C i (basisInverseChart e a z)) T :=
    ((partition e C i).contMDiff.comp_contMDiffOn hinv).contDiffOn
  have hlocal : ContDiffOn ℝ ∞ (coordinateCutoff e C i) T :=
    hraw.congr (fun z hz => indicator_of_mem hz _)
  have hglobal : ContDiff ℝ ∞ (coordinateCutoff e C i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ T
    · exact hlocal.contDiffAt ((basisChartTarget_isOpen e a).mem_nhds hz)
    · have hnot : z ∉ tsupport (coordinateCutoff e C i) :=
        fun hs => hz ((coordinateCutoff_support e C i).2 hs)
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hnot)
  exact ⟨hglobal, (coordinate_image_compact e C i).of_isClosed_subset
    (isClosed_tsupport _) (cutoff_support_image e C i)⟩

end NumStability.Geometry.Manifold.FiniteEllipticChartPartition
