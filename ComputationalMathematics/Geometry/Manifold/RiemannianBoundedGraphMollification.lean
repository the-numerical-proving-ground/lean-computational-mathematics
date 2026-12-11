import ComputationalMathematics.Geometry.Manifold.RiemannianGraphCutoffEquation
import ComputationalMathematics.Geometry.Manifold.RiemannianMollificationLocalControl
import ComputationalMathematics.Geometry.Manifold.RiemannianFiniteChartMollification

/-!
# Actual globally glued mollifications of the same energy inclusion

All outer cutoffs are constructed from the true finite partition supports.
Canonical completed-energy readouts are fixed before the scale varies.
Literal smooth convolutions glue by the actual nonnegative partition of one.
Their normalized L2 classes converge to the SAME energy inclusion and their
pointwise interval bounds hold globally after one finite index.

No approximation, chart extension, interval or convergence profile is a premise.
All original norms, finite dimension zero and disconnected/nonorientable
geometry remain. Strong convergence of the global Laplacian and the full
bounded smooth graph-core theorem remain subsequent obligations.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal Matrix.Norms.Elementwise

namespace NumStability.Geometry.Manifold.RiemannianBoundedGraphMollification

open FiniteEllipticChartPartition BasisChartCoordinates BasisChartDifferentialTransport
open RiemannianEnergyHilbert RiemannianEnergyCoordinateWeakGradient
open RiemannianVolumeGluing RiemannianLaplacianL2 RiemannianChartL2Localization
open NumStability.Analysis.PartialDifferentialEquations
open HaarMollificationL2 DivergenceMollifierCommutator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
  (e : Module.Basis (Fin n) ℝ E) (C : EllipticChartCover (M := M) e)

private theorem outer_cutoff_exists (i : Fin C.count) :
    ∃ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ basisChartTarget e (C.center i) ∧ Set.range η ⊆ Icc 0 1 ∧
      ∀ q ∈ tsupport (coordinateCutoff e C i), η =ᶠ[𝓝 q] 1 :=
  RiemannianGraphCutoffSource.exists_outer_chart_cutoff e (C.center i)
    (tsupport (coordinateCutoff e C i)) (coordinateCutoff_contDiff_compact e C i).2
    (coordinateCutoff_support e C i).2

/-- An actual compact smooth outer cutoff, chosen before every input and scale. -/
def outerCutoff (i : Fin C.count) : (Fin n → ℝ) → ℝ :=
  (outer_cutoff_exists e C i).choose

/-- True outer-cutoff regularity and neighborhood contact are conclusions. -/
theorem outerCutoff_data (i : Fin C.count) :
    ContDiff ℝ ∞ (outerCutoff e C i) ∧ HasCompactSupport (outerCutoff e C i) ∧
      tsupport (outerCutoff e C i) ⊆ basisChartTarget e (C.center i) ∧
      Set.range (outerCutoff e C i) ⊆ Icc 0 1 ∧
      ∀ q ∈ tsupport (coordinateCutoff e C i), outerCutoff e C i =ᶠ[𝓝 q] 1 :=
  (outer_cutoff_exists e C i).choose_spec

variable [MeasurableSpace E] [BorelSpace E] [Nonempty M] [MeasurableSpace M] [BorelSpace M]
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (normalizedChartVolume g e) :=
  RiemannianVolumeMass.normalizedChartVolume_probability g e

/-- The actual canonical value readout of the same energy element, localized
by the smooth outer cutoff rather than an outer-ball indicator. -/
def outerInput (U : energyHilbert g e) (i : Fin C.count) :
    Lp ℝ 2 (Pi.basisFun ℝ (Fin n)).addHaar :=
  readout g e (C.center i) (outerCutoff e C i) (outerCutoff_data e C i).1
    (outerCutoff_data e C i).2.1 (outerCutoff_data e C i).2.2.1 none U

private theorem outerInput_ae (U : energyHilbert g e) (i : Fin C.count) :
    (outerInput g e C U i : (Fin n → ℝ) → ℝ) =ᵐ[(Pi.basisFun ℝ (Fin n)).addHaar]
      fun q => outerCutoff e C i q * energyInclusion g e U (basisInverseChart e (C.center i) q) :=
  value_readout_ae g e (C.center i) (outerCutoff e C i) (outerCutoff_data e C i).1
    (outerCutoff_data e C i).2.1 (outerCutoff_data e C i).2.2.1 U

omit [MeasurableSpace E] [BorelSpace E] [Nonempty M] [MeasurableSpace M] [BorelSpace M] in
private theorem cutoff_pullback (i : Fin C.count) (f : (Fin n → ℝ) → ℝ) (p : M) :
    supportedPullback e (C.center i) (fun q => coordinateCutoff e C i q * f q) p =
      partition e C i p * f (e.equivFunL ((chartAt E (C.center i)) p)) := by
  by_cases hp : p ∈ (chartAt E (C.center i)).source
  · have hq : e.equivFunL ((chartAt E (C.center i)) p) ∈ basisChartTarget e (C.center i) := by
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
      hcoord, coordinateCutoff, indicator_of_mem hq, hi]
  · have hz : partition e C i p = 0 := image_eq_zero_of_notMem_tsupport
      (fun hs => hp (partition_subordinate e C i hs).1)
    simp only [supportedPullback, indicator_of_notMem hp, hz, zero_mul]

private theorem localization_outerInput_ae (U : energyHilbert g e) (i : Fin C.count) :
    (RiemannianFiniteChartMollification.localization g e C i (outerInput g e C U i) : M → ℝ)
      =ᵐ[normalizedChartVolume g e] fun p => partition e C i p * energyInclusion g e U p := by
  let a := C.center i
  let σ := coordinateCutoff e C i
  let ν := NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts.metricCoordinateMeasure
    (basisCoordinateMetric g e a) (basisChartTarget e a)
  have hAC : ν ≪ (Pi.basisFun ℝ (Fin n)).addHaar :=
    (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
  have hw := hAC.ae_le (outerInput_ae g e C U i)
  have hσ : (fun q => σ q * outerInput g e C U i q) =ᵐ[ν]
      fun q => σ q * energyInclusion g e U (basisInverseChart e a q) := by
    filter_upwards [hw] with q hq
    by_cases hs : q ∈ tsupport σ
    · have hone : outerCutoff e C i q = 1 :=
        ((outerCutoff_data e C i).2.2.2.2 q hs).eq_of_nhds
      rw [hq, hone, one_mul]
    · have hz : σ q = 0 := image_eq_zero_of_notMem_tsupport hs
      simp only [hz, zero_mul]
  have hlift := supportedPullback_congr_of_coordinate_ae g e a hσ
  filter_upwards [cutoffL2_ae g e a σ (coordinateCutoff_contDiff_compact e C i).1.continuous
    (coordinateCutoff_contDiff_compact e C i).2 (coordinateCutoff_support e C i).2
    (outerInput g e C U i), hlift] with p hp hl
  change cutoffL2 g e a σ (coordinateCutoff_contDiff_compact e C i).1.continuous
    (coordinateCutoff_contDiff_compact e C i).2 (coordinateCutoff_support e C i).2
    (outerInput g e C U i) p = _
  rw [hp, hl, cutoff_pullback e C i]
  by_cases hs : p ∈ (chartAt E a).source
  · have hi : basisInverseChart e a (e.equivFunL ((chartAt E a) p)) = p := by
      simp only [basisInverseChart, Function.comp_apply, e.equivFunL.symm_apply_apply,
        (chartAt E a).left_inv hs]
    rw [hi]
  · have hz : partition e C i p = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hs (partition_subordinate e C i h).1)
    simp only [hz, zero_mul]

omit [FiniteDimensional ℝ E] [T2Space M] [Nonempty M] [BorelSpace M] in
private theorem coe_sum {J : Type*} [DecidableEq J]
    (s : Finset J) (v : J → Lp ℝ 2 (normalizedChartVolume g e)) :
    (↑(∑ i ∈ s, v i) : M → ℝ) =ᵐ[normalizedChartVolume g e]
      fun p => ∑ i ∈ s, v i p := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using!
      (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := normalizedChartVolume g e))
  | @insert i s hi ih =>
    filter_upwards [Lp.coeFn_add (v i) (∑ j ∈ s, v j), ih] with p hp hs
    simpa only [Finset.sum_insert hi, Pi.add_apply, hs] using hp

/-- The actual finite localization sum is the SAME original energy inclusion. -/
theorem sum_localization_outerInput (U : energyHilbert g e) :
    (∑ i : Fin C.count, RiemannianFiniteChartMollification.localization g e C i
      (outerInput g e C U i)) = energyInclusion g e U := by
  apply Lp.ext
  filter_upwards [coe_sum g e Finset.univ (fun i =>
      RiemannianFiniteChartMollification.localization g e C i (outerInput g e C U i)),
    ae_all_iff.mpr (fun i => localization_outerInput_ae g e C U i)] with p hp hi
  change (∑ i : Fin C.count, RiemannianFiniteChartMollification.localization g e C i
    (outerInput g e C U i)) p = energyInclusion g e U p
  rw [hp]
  simp_rw [hi]
  rw [← Finset.sum_mul, partition_sum_eq_one, one_mul]

variable (κ : (Fin n → ℝ) → ℝ) (hκ : ContDiff ℝ ∞ κ) (hcκ : HasCompactSupport κ)
  (hκ0 : ∀ q, 0 ≤ κ q) (hκ1 : (∫ q, κ q ∂(Pi.basisFun ℝ (Fin n)).addHaar) = 1)

/-- The literal smooth convolution under each actual partition function. -/
def rawPiece (U : energyHilbert g e) (k : ℕ) (i : Fin C.count) (p : M) : ℝ :=
  partition e C i p * mollify (Pi.basisFun ℝ (Fin n)).addHaar (kernel κ k)
    (outerInput g e C U i) (e.equivFunL ((chartAt E (C.center i)) p))

include hκ hcκ hκ0 hκ1 in
private theorem rawPiece_contMDiff (U : energyHilbert g e) (k : ℕ) (i : Fin C.count) :
    ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ (rawPiece g e C κ U k i) := by
  have hm := (mollifier_smooth_representative (Pi.basisFun ℝ (Fin n)).addHaar
    κ hκ hcκ hκ0 hκ1 k (outerInput g e C U i)).1
  intro p
  by_cases hp : p ∈ tsupport (partition e C i)
  · have hs := (partition_subordinate e C i hp).1
    have hchart : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (chartAt E (C.center i)) p :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := C.center i) (n := ∞)) p hs).contMDiffAt
        ((chartAt E (C.center i)).open_source.mem_nhds hs)
    have hcoord : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, Fin n → ℝ)) ∞
        (fun q => e.equivFunL ((chartAt E (C.center i)) q)) p :=
      e.equivFunL.contDiff.contMDiff.contMDiffAt.comp p hchart
    exact (partition e C i).contMDiff.contMDiffAt.mul
      (hm.contMDiff.contMDiffAt.comp p hcoord)
  · apply contMDiffAt_const.congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with q hq
    change partition e C i q * _ = 0
    change partition e C i q = 0 at hq
    rw [hq, zero_mul]

/-- Actual globally smooth approximants, with the fixed same-input readouts. -/
def smoothApproximation (U : energyHilbert g e) (k : ℕ) :
    SmoothScalarDensity.scalarAlgebra (E := E) (M := M) := by
  let F : M → ℝ := fun p => ∑ i : Fin C.count, rawPiece g e C κ U k i p
  have hF : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ) ∞ F :=
    ContMDiff.sum (fun i _ => rawPiece_contMDiff g e C κ hκ hcκ hκ0 hκ1 U k i)
  exact ⟨⟨F, hF.continuous⟩, hF⟩

private theorem piece_class_ae (U : energyHilbert g e) (k : ℕ) (i : Fin C.count) :
    (RiemannianFiniteChartMollification.localization g e C i
      (mollifier (Pi.basisFun ℝ (Fin n)).addHaar κ hκ hcκ hκ0 hκ1 k
        (outerInput g e C U i)) : M → ℝ) =ᵐ[normalizedChartVolume g e]
      rawPiece g e C κ U k i := by
  let a := C.center i
  let σ := coordinateCutoff e C i
  let w := outerInput g e C U i
  let m := mollifier (Pi.basisFun ℝ (Fin n)).addHaar κ hκ hcκ hκ0 hκ1 k w
  have hAC : NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts.metricCoordinateMeasure
      (basisCoordinateMetric g e a) (basisChartTarget e a) ≪ (Pi.basisFun ℝ (Fin n)).addHaar :=
    (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
  have hh := hAC.ae_le (mollifier_ae (Pi.basisFun ℝ (Fin n)).addHaar κ hκ hcκ hκ0 hκ1 k w)
  have hprod : (fun q => σ q * m q) =ᵐ[
      NumStability.Analysis.Geometry.CoordinateMetricIntegrationByParts.metricCoordinateMeasure (basisCoordinateMetric g e a)
        (basisChartTarget e a)]
      fun q => σ q * mollify (Pi.basisFun ℝ (Fin n)).addHaar (kernel κ k) w q := by
    filter_upwards [hh] with q hq
    rw [hq]
    rfl
  have hlift := supportedPullback_congr_of_coordinate_ae g e a hprod
  filter_upwards [cutoffL2_ae g e a σ (coordinateCutoff_contDiff_compact e C i).1.continuous
    (coordinateCutoff_contDiff_compact e C i).2 (coordinateCutoff_support e C i).2 m,
    hlift] with p hp hl
  change cutoffL2 g e a σ (coordinateCutoff_contDiff_compact e C i).1.continuous
    (coordinateCutoff_contDiff_compact e C i).2 (coordinateCutoff_support e C i).2 m p = _
  rw [hp, hl, cutoff_pullback e C i]
  rfl

private theorem smoothInclusion_eq (U : energyHilbert g e) (k : ℕ) :
    smoothInclusion g e (smoothApproximation g e C κ hκ hcκ hκ0 hκ1 U k) =
      ∑ i : Fin C.count, RiemannianFiniteChartMollification.localization g e C i
        (mollifier (Pi.basisFun ℝ (Fin n)).addHaar κ hκ hcκ hκ0 hκ1 k
          (outerInput g e C U i)) := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2)
      (μ := normalizedChartVolume g e)
      (smoothApproximation g e C κ hκ hcκ hκ0 hκ1 U k : C(M, ℝ)),
    coe_sum g e Finset.univ (fun i => RiemannianFiniteChartMollification.localization g e C i
      (mollifier (Pi.basisFun ℝ (Fin n)).addHaar κ hκ hcκ hκ0 hκ1 k (outerInput g e C U i))),
    ae_all_iff.mpr (fun i => piece_class_ae g e C κ hκ hcκ hκ0 hκ1 U k i)] with p hp hs hi
  change smoothInclusion g e (smoothApproximation g e C κ hκ hcκ hκ0 hκ1 U k) p =
    (smoothApproximation g e C κ hκ hcκ hκ0 hκ1 U k : C(M, ℝ)) p at hp
  change smoothInclusion g e (smoothApproximation g e C κ hκ hcκ hκ0 hκ1 U k) p =
    (∑ i : Fin C.count, RiemannianFiniteChartMollification.localization g e C i
      (mollifier (Pi.basisFun ℝ (Fin n)).addHaar κ hκ hcκ hκ0 hκ1 k (outerInput g e C U i))) p
  rw [hp, hs]
  change (∑ i : Fin C.count, rawPiece g e C κ U k i p) = _
  exact Finset.sum_congr rfl (fun i _ => (hi i).symm)

/-- Strong normalized-volume L2 convergence of the actual globally smooth
sequence to the SAME original energy inclusion. -/
theorem smoothApproximation_tendsto (U : energyHilbert g e) :
    Tendsto (fun k => smoothInclusion g e (smoothApproximation g e C κ hκ hcκ hκ0 hκ1 U k))
      atTop (𝓝 (energyInclusion g e U)) := by
  simp_rw [smoothInclusion_eq]
  have h := tendsto_finsetSum Finset.univ (fun i _ =>
    (RiemannianFiniteChartMollification.localization g e C i).continuous.continuousAt.tendsto.comp
      (mollifier_tendsto (Pi.basisFun ℝ (Fin n)).addHaar κ hκ hcκ hκ0 hκ1
        (outerInput g e C U i)))
  simpa only [sum_localization_outerInput g e C U] using! h

/-- The actual nonnegative partition gluing preserves the original interval
at EVERY manifold point after one index chosen before the point. -/
theorem eventually_smoothApproximation_mem_Icc (U : energyHilbert g e) (A B : ℝ)
    (hbound : ∀ᵐ p ∂normalizedChartVolume g e, energyInclusion g e U p ∈ Icc A B) :
    ∀ᶠ k : ℕ in atTop, ∀ p : M,
      (smoothApproximation g e C κ hκ hcκ hκ0 hκ1 U k : M → ℝ) p ∈ Icc A B := by
  have heach (i : Fin C.count) :=
    RiemannianMollificationLocalControl.eventually_readout_mollification_mem_Icc g e
      (C.center i) (outerCutoff e C i) (outerCutoff_data e C i).1
      (outerCutoff_data e C i).2.1 (outerCutoff_data e C i).2.2.1 U A B hbound
      (tsupport (coordinateCutoff e C i)) (coordinateCutoff_contDiff_compact e C i).2
      (outerCutoff_data e C i).2.2.2.2 κ hκ hcκ hκ0 hκ1
  filter_upwards [Filter.eventually_all.mpr heach] with k hk
  intro p
  have hterm (i : Fin C.count) :
      partition e C i p * A ≤ rawPiece g e C κ U k i p ∧
        rawPiece g e C κ U k i p ≤ partition e C i p * B := by
    by_cases hz : partition e C i p = 0
    · simp only [rawPiece, hz, zero_mul, le_refl, and_self]
    · have hp : p ∈ (chartAt E (C.center i)).source :=
        (partition_subordinate e C i (subset_tsupport _ hz)).1
      have hq : e.equivFunL ((chartAt E (C.center i)) p) ∈ basisChartTarget e (C.center i) := by
        simpa only [basisChartTarget, mem_preimage, e.equivFunL.symm_apply_apply] using
          (chartAt E (C.center i)).map_source hp
      have hinv : basisInverseChart e (C.center i)
          (e.equivFunL ((chartAt E (C.center i)) p)) = p := by
        simp only [basisInverseChart, Function.comp_apply, e.equivFunL.symm_apply_apply,
          (chartAt E (C.center i)).left_inv hp]
      have hσ : coordinateCutoff e C i (e.equivFunL ((chartAt E (C.center i)) p)) ≠ 0 := by
        simpa only [coordinateCutoff, indicator_of_mem hq, hinv] using hz
      have hb := hk i _ (subset_tsupport _ hσ)
      exact ⟨mul_le_mul_of_nonneg_left hb.1 ((partition e C).nonneg i p),
        mul_le_mul_of_nonneg_left hb.2 ((partition e C).nonneg i p)⟩
  have hl := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin C.count))) => (hterm i).1)
  have hu := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin C.count))) => (hterm i).2)
  rw [← Finset.sum_mul, partition_sum_eq_one, one_mul] at hl hu
  exact ⟨hl, hu⟩

/-- The genuine sequence may be shifted by ONE finite index to satisfy the
original interval at every point for every term. It remains exactly the same
chartwise convolution construction and has the same strong L2 limit. -/
theorem exists_interval_smooth_sequence (U : energyHilbert g e) (A B : ℝ)
    (hbound : ∀ᵐ p ∂normalizedChartVolume g e, energyInclusion g e U p ∈ Icc A B) :
    ∃ s : ℕ → SmoothScalarDensity.scalarAlgebra (E := E) (M := M),
      (∀ k : ℕ, ∀ p : M, (s k : M → ℝ) p ∈ Icc A B) ∧
      Tendsto (fun k => smoothInclusion g e (s k)) atTop (𝓝 (energyInclusion g e U)) ∧
      ∃ N : ℕ, ∀ k : ℕ, s k = smoothApproximation g e C κ hκ hcκ hκ0 hκ1 U (k + N) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_smoothApproximation_mem_Icc g e C κ hκ hcκ hκ0 hκ1 U A B hbound)
  refine ⟨fun k => smoothApproximation g e C κ hκ hcκ hκ0 hκ1 U (k + N), ?_, ?_, N, ?_⟩
  · intro k p
    exact hN (k + N) (Nat.le_add_left N k) p
  · exact (smoothApproximation_tendsto g e C κ hκ hcκ hκ0 hκ1 U).comp
      (tendsto_add_atTop_nat N)
  · intro k
    rfl


end NumStability.Geometry.Manifold.RiemannianBoundedGraphMollification
