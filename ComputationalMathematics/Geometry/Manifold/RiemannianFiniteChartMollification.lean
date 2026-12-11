import ComputationalMathematics.Geometry.Manifold.RiemannianChartL2Localization
import ComputationalMathematics.Geometry.Manifold.FiniteEllipticChartPartition
import ComputationalMathematics.Analysis.PartialDifferentialEquations.CoordinateLocalizedMollification
import ComputationalMathematics.Analysis.PartialDifferentialEquations.HaarMollificationL2

/-!
# Actual finite small-chart smooth mollifications in normalized L2

The actual finite small-chart partition fixes all outer compact inputs before
any scale varies. Each input is the genuine localized Haar-L2 class of the
SAME normalized global input. Actual cutoff chart transport and genuine Haar
mollifier convergence prove convergence of the finite sum back to that SAME
input. Literal convolution representatives multiplied by the actual partition
are globally smooth by actual chart germs and zero germs off cutoff support.
Chosen Lp representatives themselves are not asserted smooth. No smoothing,
partition, approximation, H1, energy, PDE or convergence profile is supplied.
Original norms, all finite dimensions including zero and nonorientable metrics
are retained. Uniform actual global gradient energies and the completed-energy
lift are deliberately NOT concluded by this strong-approximation leaf.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise ENNReal
namespace NumStability.Geometry.Manifold.RiemannianFiniteChartMollification

open RiemannianChartL2Localization FiniteEllipticChartPartition
open BasisChartCoordinates BasisChartDifferentialTransport RiemannianVolumeMass
open RiemannianVolumeGluing SmoothScalarDensity RiemannianLaplacianL2
open NumStability.Analysis.PartialDifferentialEquations.CoordinateLocalizedMollification
open NumStability.Analysis.PartialDifferentialEquations.HaarMollificationL2
open NumStability.Geometry.Manifold.RiemannianChartWeakEquation
open NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [CompactSpace M] [Nonempty M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E) (C : EllipticChartCover (M := M) e)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) :=
  normalizedChartVolume_probability g e

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] [Nonempty M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
private theorem outer_subset (i : Fin C.count) :
    Metric.closedBall (basisPoint e (C.center i)) (2 * C.radius i) ⊆
      basisChartTarget e (C.center i) :=
  (Metric.closedBall_subset_closedBall (by have h := C.radius_pos i; linarith)).trans
    (C.outer_subset i)

/-- The actual outer localized input, fixed before all mollification scales. -/
def localInput (i : Fin C.count) (w : Lp ℝ 2 (normalizedChartVolume g e)) :
    Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar :=
  localizedInput (basisCoordinateMetric g e (C.center i)) (basisChartTarget e (C.center i))
    (basisChartTarget_isOpen e _) (basisCoordinateMetric_contDiffOn g e _)
    (basisCoordinateMetric_posDef g e _)
    (Metric.closedBall (basisPoint e (C.center i)) (2 * C.radius i))
    (isCompact_closedBall _ _) (outer_subset e C i) (chartInput g e (C.center i) w)

omit [T2Space M] in
private theorem localInput_ae (i : Fin C.count) (w : Lp ℝ 2 (normalizedChartVolume g e)) :
    (localInput g e C i w : (Fin n → ℝ) → ℝ) =ᵐ[(Pi.basisFun ℝ (Fin n)).addHaar]
      (Metric.closedBall (basisPoint e (C.center i)) (2 * C.radius i)).indicator
        (chartInput g e (C.center i) w) :=
  (compact_indicator_memLp (basisCoordinateMetric g e (C.center i))
    (basisChartTarget e (C.center i)) (basisChartTarget_isOpen e _)
    (basisCoordinateMetric_contDiffOn g e _) (basisCoordinateMetric_posDef g e _)
    _ (isCompact_closedBall _ _) (outer_subset e C i) (chartInput g e (C.center i) w)).coeFn_toLp

/-- Genuine chart-L2 localization at the actual partition cutoff. -/
def localization (i : Fin C.count) :
    Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar →L[ℝ]
      Lp ℝ 2 (normalizedChartVolume g e) :=
  cutoffL2CLM g e (C.center i) (coordinateCutoff e C i)
    (coordinateCutoff_contDiff_compact e C i).1.continuous
    (coordinateCutoff_contDiff_compact e C i).2 (coordinateCutoff_support e C i).2

omit [MeasurableSpace E] [BorelSpace E] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] in
private theorem cutoff_pullback (i : Fin C.count) (f : (Fin n → ℝ) → ℝ) (p : M) :
    supportedPullback e (C.center i) (fun z => coordinateCutoff e C i z * f z) p =
      partition e C i p * f (e.equivFunL ((chartAt E (C.center i)) p)) := by
  by_cases hp : p ∈ (chartAt E (C.center i)).source
  · have hz : e.equivFunL ((chartAt E (C.center i)) p) ∈ basisChartTarget e (C.center i) := by
      simpa only [basisChartTarget, mem_preimage, e.equivFunL.symm_apply_apply] using
        (chartAt E (C.center i)).map_source hp
    have hcoord : chartCoordinates e (C.center i) p =
        e.equivFunL ((chartAt E (C.center i)) p) := by
      classical
      exact Set.piecewise_eq_of_mem _ _ _ hp
    have hi : basisInverseChart e (C.center i)
        (e.equivFunL ((chartAt E (C.center i)) p)) = p := by
      simp only [basisInverseChart, Function.comp_apply, e.equivFunL.symm_apply_apply,
        (chartAt E (C.center i)).left_inv hp]
    simp only [supportedPullback, indicator_of_mem hp, Function.comp_apply,
      hcoord, coordinateCutoff, indicator_of_mem hz, hi]
  · have hzero : partition e C i p = 0 := image_eq_zero_of_notMem_tsupport
      (fun hs => hp (partition_subordinate e C i hs).1)
    simp only [supportedPullback, indicator_of_notMem hp, hzero, zero_mul]

/-- The actual localized inputs sum to the SAME global L2 input, rather than
to a chosen chartwise replacement. This is the actual partition-of-one step. -/
theorem localization_localInput_ae (i : Fin C.count)
    (w : Lp ℝ 2 (normalizedChartVolume g e)) :
    (localization g e C i (localInput g e C i w) : M → ℝ) =ᵐ[normalizedChartVolume g e]
      fun p => partition e C i p * w p := by
  let a := C.center i
  let σ := coordinateCutoff e C i
  let ν := metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a)
  have hAC : ν ≪ (Pi.basisFun ℝ (Fin n)).addHaar :=
    (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
  have houter := hAC.ae_le (localInput_ae g e C i w)
  have hchart : (chartInput g e a w : (Fin n → ℝ) → ℝ) =ᵐ[ν]
      (fun z => w (basisInverseChart e a z)) :=
    (coordinateRepresentative_memLp g e a w).coeFn_toLp
  have hσ : (fun z => σ z * localInput g e C i w z) =ᵐ[ν]
      (fun z => σ z * w (basisInverseChart e a z)) := by
    filter_upwards [houter, hchart] with z hz hc
    by_cases hs : z ∈ tsupport σ
    · have hk : z ∈ Metric.closedBall (basisPoint e a) (2 * C.radius i) :=
        (Metric.closedBall_subset_closedBall (by have hr := C.radius_pos i; linarith))
          ((coordinateCutoff_support e C i).1 hs)
      rw [hz, indicator_of_mem hk, hc]
    · have he : σ z = 0 := image_eq_zero_of_notMem_tsupport hs
      simp only [he, zero_mul]
  have hLift := supportedPullback_congr_of_coordinate_ae g e a hσ
  filter_upwards [cutoffL2_ae g e a σ
    (coordinateCutoff_contDiff_compact e C i).1.continuous
    (coordinateCutoff_contDiff_compact e C i).2 (coordinateCutoff_support e C i).2
    (localInput g e C i w), hLift] with p hp he
  change cutoffL2 g e a σ (coordinateCutoff_contDiff_compact e C i).1.continuous
    (coordinateCutoff_contDiff_compact e C i).2 (coordinateCutoff_support e C i).2
    (localInput g e C i w) p = _
  rw [hp, he, cutoff_pullback e C i]
  by_cases hs : p ∈ (chartAt E a).source
  · have hinv : basisInverseChart e a (e.equivFunL ((chartAt E a) p)) = p := by
      simp only [basisInverseChart, Function.comp_apply, e.equivFunL.symm_apply_apply, (chartAt E a).left_inv hs]
    rw [hinv]
  · have hzero : partition e C i p = 0 := image_eq_zero_of_notMem_tsupport
      (fun ht => hs (partition_subordinate e C i ht).1)
    simp only [hzero, zero_mul]

omit [FiniteDimensional ℝ E] [T2Space M] [Nonempty M] [BorelSpace M] in
private theorem coe_sum {J : Type*} [DecidableEq J]
    (s : Finset J) (v : J → Lp ℝ 2 (normalizedChartVolume g e)) :
    (↑(∑ i ∈ s, v i) : M → ℝ) =ᵐ[normalizedChartVolume g e]
      fun p => ∑ i ∈ s, v i p := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using! (Lp.coeFn_zero (E := ℝ) (p := 2)
      (μ := normalizedChartVolume g e))
  | @insert i s hi ih =>
    filter_upwards [Lp.coeFn_add (v i) (∑ j ∈ s, v j), ih] with p hp hs
    simpa only [Finset.sum_insert hi, Pi.add_apply, hs] using hp

theorem sum_localization_localInput (w : Lp ℝ 2 (normalizedChartVolume g e)) :
    (∑ i : Fin C.count, localization g e C i (localInput g e C i w)) = w := by
  apply Lp.ext
  filter_upwards [coe_sum g e Finset.univ
    (fun i => localization g e C i (localInput g e C i w)),
    ae_all_iff.mpr (fun i => localization_localInput_ae g e C i w)] with p hp hs
  change (∑ i : Fin C.count, localization g e C i (localInput g e C i w)) p = w p
  rw [hp]
  simp_rw [hs]
  rw [← Finset.sum_mul, partition_sum_eq_one, one_mul]

variable (κ : (Fin n → ℝ) → ℝ) (hκ : ContDiff ℝ ∞ κ)
  (hc : HasCompactSupport κ) (hκ0 : ∀ z, 0 ≤ κ z)
  (hκ1 : (∫ z, κ z ∂(Pi.basisFun ℝ (Fin n)).addHaar) = 1)

/-- The actual normalized-L2 finite chart mollification sequence. -/
def l2Approximation (w : Lp ℝ 2 (normalizedChartVolume g e)) (k : ℕ) :
    Lp ℝ 2 (normalizedChartVolume g e) :=
  ∑ i : Fin C.count, localization g e C i
    (mollifier (Pi.basisFun ℝ (Fin n)).addHaar κ hκ hc hκ0 hκ1 k (localInput g e C i w))

/-- Genuine strong convergence for the SAME global input, using actual
localized Haar classes, actual cutoff CLMs and the actual finite partition. -/
theorem l2Approximation_tendsto (w : Lp ℝ 2 (normalizedChartVolume g e)) :
    Tendsto (l2Approximation g e C κ hκ hc hκ0 hκ1 w) atTop (𝓝 w) := by
  have h := tendsto_finsetSum Finset.univ (fun i _ =>
    (localization g e C i).continuous.continuousAt.tendsto.comp
      (mollifier_tendsto (Pi.basisFun ℝ (Fin n)).addHaar κ hκ hc hκ0 hκ1
        (localInput g e C i w)))
  simpa only [l2Approximation, sum_localization_localInput g e C w] using! h

/-- Literal convolution representative of one partition term. The raw chart
is used only beneath the cutoff whose support lies in its genuine source. -/
def rawPiece (w : Lp ℝ 2 (normalizedChartVolume g e)) (k : ℕ) (i : Fin C.count) (p : M) : ℝ :=
  partition e C i p *
    ∫ y, localInput g e C i w y * kernel κ k
      (e.equivFunL ((chartAt E (C.center i)) p) - y) ∂(Pi.basisFun ℝ (Fin n)).addHaar

set_option backward.isDefEq.respectTransparency false in
include hκ hc hκ0 hκ1 in
/-- Actual convolution smoothness, genuine chart smoothness and actual zero
germs off the partition support give GLOBAL smooth scalar approximants. -/
theorem rawPiece_contMDiff (w : Lp ℝ 2 (normalizedChartVolume g e)) (k : ℕ) (i : Fin C.count) :
    ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ (rawPiece g e C κ w k i) := by
  have hm := (mollifier_smooth_representative (Pi.basisFun ℝ (Fin n)).addHaar
    κ hκ hc hκ0 hκ1 k (localInput g e C i w)).1
  intro p
  by_cases hp : p ∈ tsupport (partition e C i)
  · have hs : p ∈ (chartAt E (C.center i)).source := (partition_subordinate e C i hp).1
    have hchart : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞
        (chartAt E (C.center i)) p :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := C.center i) (n := ∞)) p hs).contMDiffAt
        ((chartAt E (C.center i)).open_source.mem_nhds hs)
    have hcoord : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, Fin n → ℝ)) ∞
        (fun q => e.equivFunL ((chartAt E (C.center i)) q)) p :=
      e.equivFunL.contDiff.contMDiff.contMDiffAt.comp p hchart
    exact (partition e C i).contMDiff.contMDiffAt.mul
      (hm.contMDiff.contMDiffAt.comp p hcoord)
  · have hz := notMem_tsupport_iff_eventuallyEq.mp hp
    apply contMDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hz] with q hq
    change partition e C i q * _ = 0
    change partition e C i q = 0 at hq
    rw [hq, zero_mul]

private theorem piece_class_ae (w : Lp ℝ 2 (normalizedChartVolume g e))
    (k : ℕ) (i : Fin C.count) :
    (localization g e C i
      (mollifier (Pi.basisFun ℝ (Fin n)).addHaar κ hκ hc hκ0 hκ1 k
        (localInput g e C i w)) : M → ℝ) =ᵐ[normalizedChartVolume g e]
      rawPiece g e C κ w k i := by
  let a := C.center i
  let σ := coordinateCutoff e C i
  let u := localInput g e C i w
  let m := mollifier (Pi.basisFun ℝ (Fin n)).addHaar κ hκ hc hκ0 hκ1 k u
  have hAC : metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a) ≪
      (Pi.basisFun ℝ (Fin n)).addHaar :=
    (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
  have hh := hAC.ae_le (mollifier_ae (Pi.basisFun ℝ (Fin n)).addHaar κ hκ hc hκ0 hκ1 k u)
  have hprod : (fun z => σ z * m z) =ᵐ[
      metricCoordinateMeasure (basisCoordinateMetric g e a) (basisChartTarget e a)]
      (fun z => σ z * ∫ y, u y * kernel κ k (z - y) ∂(Pi.basisFun ℝ (Fin n)).addHaar) := by
    filter_upwards [hh] with z hz
    rw [hz]
  have he := supportedPullback_congr_of_coordinate_ae g e a hprod
  filter_upwards [cutoffL2_ae g e a σ (coordinateCutoff_contDiff_compact e C i).1.continuous
    (coordinateCutoff_contDiff_compact e C i).2 (coordinateCutoff_support e C i).2 m,
    he] with p hp he
  change cutoffL2 g e a σ (coordinateCutoff_contDiff_compact e C i).1.continuous
    (coordinateCutoff_contDiff_compact e C i).2 (coordinateCutoff_support e C i).2 m p = _
  rw [hp, he, cutoff_pullback e C i]
  rfl

/-- Actual globally smooth finite sum, with no requested smoothness of a
chosen Lp representative and no manifold extension oracle. -/
def smoothApproximation (w : Lp ℝ 2 (normalizedChartVolume g e)) (k : ℕ) :
    scalarAlgebra (E := E) (M := M) := by
  let F : M → ℝ := fun p => ∑ i : Fin C.count, rawPiece g e C κ w k i p
  have hF : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ F :=
    ContMDiff.sum (fun i _ => rawPiece_contMDiff g e C κ hκ hc hκ0 hκ1 w k i)
  exact ⟨⟨F, hF.continuous⟩, hF⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual smooth approximants have EXACTLY the previously constructed
normalized-L2 classes, via actual convolution and finite-sum AE identities. -/
theorem smoothInclusion_smoothApproximation (w : Lp ℝ 2 (normalizedChartVolume g e)) (k : ℕ) :
    smoothInclusion g e (smoothApproximation g e C κ hκ hc hκ0 hκ1 w k) =
      l2Approximation g e C κ hκ hc hκ0 hκ1 w k := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2)
    (μ := normalizedChartVolume g e)
    (smoothApproximation g e C κ hκ hc hκ0 hκ1 w k : C(M, ℝ)),
    coe_sum g e Finset.univ (fun i => localization g e C i
      (mollifier (Pi.basisFun ℝ (Fin n)).addHaar κ hκ hc hκ0 hκ1 k
        (localInput g e C i w))),
    ae_all_iff.mpr (fun i => piece_class_ae g e C κ hκ hc hκ0 hκ1 w k i)] with p hp hs he
  change smoothInclusion g e (smoothApproximation g e C κ hκ hc hκ0 hκ1 w k) p =
    (smoothApproximation g e C κ hκ hc hκ0 hκ1 w k : C(M, ℝ)) p at hp
  change smoothInclusion g e (smoothApproximation g e C κ hκ hc hκ0 hκ1 w k) p =
    (∑ i : Fin C.count, localization g e C i
      (mollifier (Pi.basisFun ℝ (Fin n)).addHaar κ hκ hc hκ0 hκ1 k
        (localInput g e C i w))) p
  rw [hp, hs]
  change (∑ i : Fin C.count, rawPiece g e C κ w k i p) = _
  exact Finset.sum_congr rfl (fun i _ => (he i).symm)

/-- Genuine globally smooth approximants converge to EVERY actual normalized
L2 input. The shifted-annihilator equation is needed only for subsequent
uniform energy bounds, not assumed here as an approximation profile. -/
theorem smoothApproximation_tendsto (w : Lp ℝ 2 (normalizedChartVolume g e)) :
    Tendsto (fun k => smoothInclusion g e (smoothApproximation g e C κ hκ hc hκ0 hκ1 w k))
      atTop (𝓝 w) := by
  simp_rw [smoothInclusion_smoothApproximation]
  exact l2Approximation_tendsto g e C κ hκ hc hκ0 hκ1 w

end NumStability.Geometry.Manifold.RiemannianFiniteChartMollification
