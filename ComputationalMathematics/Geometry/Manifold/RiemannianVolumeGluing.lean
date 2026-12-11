import ComputationalMathematics.Geometry.Manifold.ChartDensityChangeOfVariables
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Finset.Max

/-!
# Actual chart-weighted measure and finite chart gluing

The chart measures below are literal weighted basis-Haar measures
pushed through actual inverse charts. Compactness selects an actual finite
chart cover; an explicit disjoint measurable partition then defines a measure
on the manifold. The generic finite-gluing lemma proves its usual restriction
property when overlap equality has been established. That generic premise is
NOT presented as a hypothesis of an actual Riemannian-volume theorem: the
actual local-measure overlap equality is separately derived below from actual
change of variables. Local finiteness/open positivity and basis independence
remain explicit obligations in the adjoining plan.

No tangent norm or global instance is installed. No global volume, normalized
probability, general Ricci/Bochner/heat or source theorem is claimed complete.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal
namespace NumStability.Geometry.Manifold.RiemannianVolumeGluing

section GenericFiniteGluing
variable {X : Type*} [MeasurableSpace X] {N : ℕ}

/-- The first set of a finite ordered cover to contain each point wins. -/
def orderedPiece (U : Fin N → Set X) (i : Fin N) : Set X :=
  U i \ (⋃ j : Fin N, ⋃ (_ : j < i), U j)

omit [MeasurableSpace X] in
theorem orderedPiece_subset (U : Fin N → Set X) (i : Fin N) :
    orderedPiece U i ⊆ U i := sdiff_subset

theorem orderedPiece_measurable (U : Fin N → Set X)
    (hU : ∀ i, MeasurableSet (U i)) (i : Fin N) : MeasurableSet (orderedPiece U i) :=
  (hU i).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hU j)

omit [MeasurableSpace X] in
theorem orderedPiece_pairwiseDisjoint (U : Fin N → Set X) :
    Pairwise (fun i j => Disjoint (orderedPiece U i) (orderedPiece U j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hxj.2 (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hlt, hxi.1⟩⟩)
  · exact hxi.2 (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hgt, hxj.1⟩⟩)

omit [MeasurableSpace X] in
theorem orderedPiece_iUnion (U : Fin N → Set X) (hcover : ∀ x, ∃ i, x ∈ U i) :
    (⋃ i, orderedPiece U i) = univ := by
  classical
  apply eq_univ_iff_forall.mpr
  intro x
  let S : Finset (Fin N) := Finset.univ.filter fun i => x ∈ U i
  have hS : S.Nonempty := by
    rcases hcover x with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i := S.min' hS
  have hi : x ∈ U i := (Finset.mem_filter.mp (S.min'_mem hS)).2
  refine mem_iUnion.mpr ⟨i, hi, ?_⟩
  intro hprev
  rcases mem_iUnion.mp hprev with ⟨j, hj⟩
  rcases mem_iUnion.mp hj with ⟨hji, hxj⟩
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩
  exact (not_lt_of_ge (S.min'_le j hjS)) hji

/-- A literal measure assembled from the finite disjoint partition. -/
def finiteGlue (U : Fin N → Set X) (μ : Fin N → Measure X) : Measure X :=
  Measure.sum fun i => (μ i).restrict (orderedPiece U i)

/-- Generic finite gluing has the given restriction on any external patch
whose measure agrees with each local measure on the actual overlap. -/
theorem finiteGlue_restrict_external (U : Fin N → Set X) (μ : Fin N → Measure X)
    (hU : ∀ i, MeasurableSet (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (V : Set X) (ν : Measure X) (hV : MeasurableSet V)
    (hcompat : ∀ i, (μ i).restrict (U i ∩ V) = ν.restrict (U i ∩ V)) :
    (finiteGlue U μ).restrict V = ν.restrict V := by
  have heach (i : Fin N) :
      ((μ i).restrict (orderedPiece U i)).restrict V =
        (ν.restrict (orderedPiece U i)).restrict V := by
    rw [Measure.restrict_restrict hV, Measure.restrict_restrict hV]
    apply Measure.restrict_congr_mono ?_ (hcompat i)
    intro x hx
    exact ⟨orderedPiece_subset U i hx.2, hx.1⟩
  have hpart : ν.restrict (⋃ i, orderedPiece U i) =
      Measure.sum (fun i => ν.restrict (orderedPiece U i)) :=
    Measure.restrict_iUnion (orderedPiece_pairwiseDisjoint U)
      (orderedPiece_measurable U hU)
  calc
    (finiteGlue U μ).restrict V =
        Measure.sum (fun i => ((μ i).restrict (orderedPiece U i)).restrict V) :=
      Measure.restrict_sum _ hV
    _ = Measure.sum (fun i => (ν.restrict (orderedPiece U i)).restrict V) :=
      congrArg Measure.sum (funext heach)
    _ = (Measure.sum (fun i => ν.restrict (orderedPiece U i))).restrict V :=
      (Measure.restrict_sum _ hV).symm
    _ = ν.restrict V := by
      rw [← hpart, orderedPiece_iUnion U hcover, Measure.restrict_univ]

/-- Generic measure algebra: overlap equality forces each local restriction. -/
theorem finiteGlue_restrict (U : Fin N → Set X) (μ : Fin N → Measure X)
    (hU : ∀ i, MeasurableSet (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (hcompat : ∀ i j, (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j))
    (a : Fin N) : (finiteGlue U μ).restrict (U a) = (μ a).restrict (U a) :=
  finiteGlue_restrict_external U μ hU hcover (U a) (μ a) (hU a) (fun i => hcompat i a)

/-- A finite cover determines a measure uniquely from its actual local
restrictions; this will discharge cover/partition independence. -/
theorem measure_eq_of_cover_restrict (U : Fin N → Set X)
    (hcover : ∀ x, ∃ i, x ∈ U i) (μ ν : Measure X)
    (h : ∀ i, μ.restrict (U i) = ν.restrict (U i)) : μ = ν := by
  have hu : (⋃ i, U i) = univ := eq_univ_iff_forall.mpr fun x =>
    mem_iUnion.mpr (hcover x)
  have heq := Measure.restrict_iUnion_congr.mpr h
  simpa only [hu, Measure.restrict_univ] using heq

end GenericFiniteGluing

section ActualCharts
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

/-- A finite cover by the sources of actual existing charts. This record
contains chart data only, no measures or geometric/analytic profiles. -/
structure FiniteChartCover where
  /-- The number of charts. -/
  count : ℕ
  /-- The base points whose charts `chartAt E (center i)` form the cover. -/
  center : Fin count → M
  covers : ∀ p : M, ∃ i, p ∈ (chartAt E (center i)).source

omit [NormedSpace ℝ E] [IsManifold (𝓘(ℝ, E)) ∞ M] in
/-- Compactness supplies actual finite chart data, also for an empty model
or empty manifold. -/
theorem finiteChartCover_nonempty [CompactSpace M] :
    Nonempty (FiniteChartCover (E := E) (M := M)) := by
  classical
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun a : M => (chartAt E a).source) (fun a => (chartAt E a).open_source)
    (by intro p hp; exact mem_iUnion.mpr ⟨p, mem_chart_source E p⟩)
  let I := {a : M // a ∈ s}
  let q : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  refine ⟨⟨Fintype.card I, fun i => (q.symm i).val, ?_⟩⟩
  intro p
  rcases mem_iUnion.mp (hs (mem_univ p)) with ⟨a, ha⟩
  rcases mem_iUnion.mp ha with ⟨has, hp⟩
  refine ⟨q ⟨a, has⟩, ?_⟩
  simpa only [Equiv.symm_apply_apply] using hp

/-- A compact manifold selects only finite existing chart data. The
construction's independence from this selection follows later from the actual local restrictions. -/
def selectedChartCover [CompactSpace M] : FiniteChartCover (E := E) (M := M) :=
  Classical.choice (finiteChartCover_nonempty (E := E) (M := M))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  {ι : Type*} [Fintype ι] [DecidableEq ι]

open ChartDensityChangeOfVariables

/-- A literal chart-weighted measure: actual basis-normalized Haar measure,
restricted to the actual chart target, weighted by the actual metric density,
and mapped through the actual inverse chart. -/
def localChartMeasure (e : Module.Basis ι ℝ E) (a : M) : Measure M :=
  Measure.map (chartAt E a).symm
    ((e.addHaar.restrict (chartAt E a).target).withDensity
      (fun y => ENNReal.ofReal (coordinateDensity g e a y)))

/-- The inverse map in that definition is genuinely a.e. measurable for its
supported weighted measure; no global regularity of junk chart values is
assumed. -/
theorem inverseChart_aemeasurable (e : Module.Basis ι ℝ E) (a : M) :
    AEMeasurable (chartAt E a).symm
      ((e.addHaar.restrict (chartAt E a).target).withDensity
        (fun y => ENNReal.ofReal (coordinateDensity g e a y))) := by
  have h : AEMeasurable (chartAt E a).symm (e.addHaar.restrict (chartAt E a).target) :=
    (chartAt E a).symm.continuousOn.aemeasurable (chartAt E a).open_target.measurableSet
  exact h.mono_ac (withDensity_absolutelyContinuous _ _)

omit [MeasurableSpace M] [BorelSpace M] in
private theorem coordinateDensity_aemeasurable (e : Module.Basis ι ℝ E) (a : M) :
    AEMeasurable (fun y => ENNReal.ofReal (coordinateDensity g e a y))
      (e.addHaar.restrict (chartAt E a).target) := by
  have hd : ContinuousOn (MetricChartDensity.metricChartDensity g e a)
      (chartAt E a).source := by
    intro p hp
    exact (MetricChartDensity.metricChartDensity_contMDiffAt g e a p hp).continuousAt.continuousWithinAt
  have hc : ContinuousOn (coordinateDensity g e a) (chartAt E a).target :=
    hd.comp (chartAt E a).symm.continuousOn (fun y hy => (chartAt E a).map_target hy)
  exact (ENNReal.continuous_ofReal.comp_continuousOn hc).aemeasurable
    (chartAt E a).open_target.measurableSet

/-- Genuine integration formula for the actual mapped chart measure. -/
theorem localChartMeasure_lintegral (e : Module.Basis ι ℝ E) (a : M)
    (φ : M → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ p, φ p ∂localChartMeasure g e a) =
      ∫⁻ y in (chartAt E a).target,
        ENNReal.ofReal (coordinateDensity g e a y) * φ ((chartAt E a).symm y) ∂e.addHaar := by
  have hbase : AEMeasurable (chartAt E a).symm (e.addHaar.restrict (chartAt E a).target) :=
    (chartAt E a).symm.continuousOn.aemeasurable (chartAt E a).open_target.measurableSet
  calc
    (∫⁻ p, φ p ∂localChartMeasure g e a) =
        ∫⁻ y, φ ((chartAt E a).symm y)
          ∂(e.addHaar.restrict (chartAt E a).target).withDensity
            (fun y => ENNReal.ofReal (coordinateDensity g e a y)) :=
      lintegral_map' hφ.aemeasurable (inverseChart_aemeasurable g e a)
    _ = _ := lintegral_withDensity_eq_lintegral_mul₀
      (coordinateDensity_aemeasurable g e a) (hφ.comp_aemeasurable hbase)

/-- Actual local measure values in literal inverse-chart coordinates. -/
theorem localChartMeasure_apply (e : Module.Basis ι ℝ E) (a : M)
    (S : Set M) (hS : MeasurableSet S) :
    localChartMeasure g e a S =
      ∫⁻ y in (chartAt E a).target,
        ENNReal.ofReal (coordinateDensity g e a y) *
          S.indicator (fun _ => (1 : ℝ≥0∞)) ((chartAt E a).symm y) ∂e.addHaar := by
  simpa only [lintegral_indicator_const hS, one_mul] using
    localChartMeasure_lintegral g e a (S.indicator (fun _ => (1 : ℝ≥0∞)))
      (measurable_const.indicator hS)

/-- The literal chart measure is supported on its actual chart source. -/
theorem localChartMeasure_compl_source (e : Module.Basis ι ℝ E) (a : M) :
    localChartMeasure g e a (chartAt E a).sourceᶜ = 0 := by
  rw [localChartMeasure_apply g e a _ (chartAt E a).open_source.measurableSet.compl]
  calc
    _ = ∫⁻ y in (chartAt E a).target, (0 : ℝ≥0∞) ∂e.addHaar := by
      apply setLIntegral_congr_fun (chartAt E a).open_target.measurableSet
      intro y hy
      have hn : (chartAt E a).symm y ∉ (chartAt E a).sourceᶜ :=
        not_not.mpr ((chartAt E a).map_target hy)
      dsimp only
      rw [Set.indicator_of_notMem hn, mul_zero]
    _ = 0 := by simp

private theorem setLIntegral_shrink {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hts : t ⊆ s) (f : X → ℝ≥0∞) (hzero : ∀ x ∈ s, x ∉ t → f x = 0) :
    (∫⁻ x in s, f x ∂μ) = ∫⁻ x in t, f x ∂μ := by
  rw [← lintegral_indicator hs, ← lintegral_indicator ht]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ t
  · rw [Set.indicator_of_mem (hts hx), Set.indicator_of_mem hx]
  · by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs, Set.indicator_of_notMem hx, hzero x hxs hx]
    · rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hx]

/-- The actual local chart measures agree on every measurable subset of
the actual overlap, by the genuine metric-density change of variables. -/
theorem localChartMeasure_eq_on_overlap [FiniteDimensional ℝ E]
    (e : Module.Basis ι ℝ E) (a b : M) (S : Set M) (hS : MeasurableSet S)
    (hsub : S ⊆ (chartAt E a).source ∩ (chartAt E b).source) :
    localChartMeasure g e a S = localChartMeasure g e b S := by
  let T := overlapTransition (E := E) a b
  let φ : E → ℝ≥0∞ := fun z => S.indicator (fun _ => (1 : ℝ≥0∞)) ((chartAt E a).symm z)
  have hleft : localChartMeasure g e a S =
      ∫⁻ z in T.target, φ z * ENNReal.ofReal (coordinateDensity g e a z) ∂e.addHaar := by
    rw [localChartMeasure_apply g e a S hS]
    have hshrink := setLIntegral_shrink e.addHaar
      (chartAt E a).open_target.measurableSet T.open_target.measurableSet
      (fun z hz => hz.1)
      (fun z => ENNReal.ofReal (coordinateDensity g e a z) *
        S.indicator (fun _ => (1 : ℝ≥0∞)) ((chartAt E a).symm z))
      (by
        intro z hz hn
        have hnp : (chartAt E a).symm z ∉ S := by
          intro hpS
          apply hn
          exact ⟨hz, (hsub hpS).2⟩
        rw [Set.indicator_of_notMem hnp, mul_zero])
    rw [hshrink]
    apply setLIntegral_congr_fun T.open_target.measurableSet
    intro z hz
    exact mul_comm _ _
  have hright : localChartMeasure g e b S =
      ∫⁻ y in T.source, ENNReal.ofReal (coordinateDensity g e b y) *
        S.indicator (fun _ => (1 : ℝ≥0∞)) ((chartAt E b).symm y) ∂e.addHaar := by
    rw [localChartMeasure_apply g e b S hS]
    apply setLIntegral_shrink e.addHaar
      (chartAt E b).open_target.measurableSet T.open_source.measurableSet
      (fun y hy => hy.1)
    intro y hy hn
    have hnp : (chartAt E b).symm y ∉ S := by
      intro hpS
      apply hn
      exact ⟨hy, (hsub hpS).1⟩
    rw [Set.indicator_of_notMem hnp, mul_zero]
  rw [hleft, hright, weighted_lintegral_transition g e a b φ]
  apply setLIntegral_congr_fun T.open_source.measurableSet
  intro y hy
  have hc : (chartAt E a).symm (T y) = (chartAt E b).symm y :=
    (chartAt E a).left_inv hy.2
  dsimp only [φ]
  rw [hc, mul_comm]

/-- The generic finite gluing compatibility is now a theorem for the actual
metric/chart measures, with no desired measure-overlap hypothesis. -/
theorem localChartMeasure_restrict_overlap [FiniteDimensional ℝ E]
    (e : Module.Basis ι ℝ E) (a b : M) :
    (localChartMeasure g e a).restrict ((chartAt E a).source ∩ (chartAt E b).source) =
      (localChartMeasure g e b).restrict ((chartAt E a).source ∩ (chartAt E b).source) := by
  apply (Measure.restrict_congr_meas
    ((chartAt E a).open_source.measurableSet.inter (chartAt E b).open_source.measurableSet)).2
  intro S hsub hS
  exact localChartMeasure_eq_on_overlap g e a b S hS hsub

/-- The actual measure determined by one actual finite cover and its actual
ordered measurable partition. Compatibility and selection independence are
proved separately below, rather than hidden inside this definition. -/
def chartVolume (e : Module.Basis ι ℝ E) (C : FiniteChartCover (E := E) (M := M)) : Measure M :=
  finiteGlue (fun i => (chartAt E (C.center i)).source)
    (fun i => localChartMeasure g e (C.center i))

/-- The constructed measure has the correct actual restriction on EVERY
existing chart, not only the finitely selected chart centers. Its geometric
compatibility premise is discharged by actual change of variables. -/
theorem chartVolume_restrict_chart [FiniteDimensional ℝ E]
    (e : Module.Basis ι ℝ E) (C : FiniteChartCover (E := E) (M := M)) (a : M) :
    (chartVolume g e C).restrict (chartAt E a).source =
      (localChartMeasure g e a).restrict (chartAt E a).source := by
  apply finiteGlue_restrict_external
    (fun i => (chartAt E (C.center i)).source)
    (fun i => localChartMeasure g e (C.center i))
    (fun i => (chartAt E (C.center i)).open_source.measurableSet) C.covers
    (chartAt E a).source (localChartMeasure g e a) (chartAt E a).open_source.measurableSet
  intro i
  exact localChartMeasure_restrict_overlap g e (C.center i) a

/-- Genuine independence from the selected finite cover and its ordering.
This does not yet establish independence from the model basis. -/
theorem chartVolume_eq_of_covers [FiniteDimensional ℝ E]
    (e : Module.Basis ι ℝ E) (C D : FiniteChartCover (E := E) (M := M)) :
    chartVolume g e C = chartVolume g e D := by
  apply measure_eq_of_cover_restrict (fun i => (chartAt E (C.center i)).source)
    C.covers (chartVolume g e C) (chartVolume g e D)
  intro i
  exact (chartVolume_restrict_chart g e C (C.center i)).trans
    (chartVolume_restrict_chart g e D (C.center i)).symm

/-- Literal selected-cover volume candidate on a compact manifold. Until
the remaining finiteness/positivity and basis-independence obligations are checked,
this declaration is a definition rather than a canonical-volume theorem. -/
def selectedChartVolume [CompactSpace M] (e : Module.Basis ι ℝ E) : Measure M :=
  chartVolume g e (selectedChartCover (E := E) (M := M))

/-- The proposed normalization is literal mass normalization. Probability
is not asserted before finite nonzero mass has been derived from actual
metric/chart geometry. The pinned normalization instance will then apply. -/
def normalizedChartVolume [CompactSpace M] (e : Module.Basis ι ℝ E) : Measure M :=
  ((selectedChartVolume g e) univ)⁻¹ • selectedChartVolume g e

end ActualCharts
end NumStability.Geometry.Manifold.RiemannianVolumeGluing
