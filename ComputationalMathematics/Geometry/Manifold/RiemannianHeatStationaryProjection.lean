import ComputationalMathematics.Geometry.Manifold.RiemannianEnergyStationaryVectors
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Actual metric heat converges strongly to its stationary orthogonal projection

The literal exponential heat multiplier
satisfies (1-r) phi_t(r) <= 1/t on the WHOLE resolvent interval, including r=0.
Actual complex CFC transfers that estimate to the operator and actual real
inclusion transports it to the SAME real heat on the range of Id-R. Uniform
contraction and the genuine adjoint identity identify and fill the closure of
that range, the orthogonal complement of ker(Id-R). Actual stationary-vector
fixing and the actual Hilbert projection then give the full strong limit.

No heat limit, spectral gap, ergodicity, stationary-space or projection profile
is supplied. This does not identify the stationary space with constants or
conclude convergence of entropy; those require additional actual geometry and
integrability. Original model/Lp norms and all finite dimensions including zero
are retained. Time zero belongs to the flow; the decay bound is for t>0 and the
strong limit is along nonnegative real times tending to infinity.
-/

noncomputable section
set_option autoImplicit false
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal NNReal Manifold

namespace NumStability.Geometry.Manifold.RiemannianHeatStationaryProjection

open NumStability.Analysis.InnerProductSpace
open DirichletHeatMultiplier DirichletCFCHeat

/-- An actual scalar exponential estimate gives decay on the entire resolvent interval, with its zero endpoint retained. -/
theorem complement_multiplier_le {t r : ℝ} (ht : 0 < t) (hr : r ∈ Icc (0 : ℝ) 1) :
    multiplier t r * (1 - r) ≤ t⁻¹ := by
  by_cases hz : r = 0
  · rw [hz, multiplier_of_nonpos ht le_rfl, zero_mul]
    exact inv_nonneg.mpr ht.le
  have hrp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hz)
  rw [multiplier_of_pos ht hrp]
  let z := t / r - t
  have hprod : Real.exp z * Real.exp (t - t / r) = 1 := by
    rw [← Real.exp_add, show z + (t - t / r) = 0 by dsimp only [z]; ring, Real.exp_zero]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp z) (Real.exp_pos (t - t / r)).le
  rw [hprod] at h
  have hsmall : z * Real.exp (t - t / r) ≤ 1 := by
    nlinarith only [h, (Real.exp_pos (t - t / r)).le]
  have hscaled := mul_le_mul_of_nonneg_left hsmall hr.1
  have hcancel : r * (t / r) = t := by field_simp
  have hzr : r * z = t * (1 - r) := by
    dsimp only [z]
    rw [mul_sub, hcancel]
    ring
  have hscaled' : (r * z) * Real.exp (t - t / r) ≤ r := by
    simpa only [mul_assoc, mul_one] using hscaled
  rw [hzr] at hscaled'
  rw [← one_div]
  apply (le_div_iff₀ ht).mpr
  nlinarith only [hscaled', hr.2]

section Complex
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H]

/-- Genuine CFC and the actual scalar bound give operator-norm decay on the complement factor. -/
theorem norm_heat_mul_complement_le (R : H →L[ℂ] H) (hR : R.IsPositive) (hRn : ‖R‖ ≤ 1)
    {t : ℝ} (ht : 0 < t) : ‖heat R t * (1 - R)‖ ≤ t⁻¹ := by
  have hf : cfc (fun r : ℝ => multiplier t r * (1 - r)) R = heat R t * (1 - R) := by
    rw [cfc_mul (multiplier t) (fun r : ℝ => 1 - r) R
      (multiplier_continuous t).continuousOn (continuous_const.sub continuous_id).continuousOn]
    rw [cfc_sub (fun _ : ℝ => 1) (fun r : ℝ => r) R continuous_const.continuousOn
      continuous_id.continuousOn, cfc_const_one ℝ R hR.isSelfAdjoint,
      cfc_id' ℝ R hR.isSelfAdjoint]
    rfl
  rw [← hf]
  apply norm_cfc_le (inv_nonneg.mpr ht.le)
  intro r hr
  have hri := spectrum_subset_unitInterval R hR hRn hr
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (multiplier_nonneg t r) (sub_nonneg.mpr hri.2))]
  exact complement_multiplier_le ht hri

end Complex

open RiemannianVolumeGluing RiemannianEnergyHilbert RiemannianResolvent
open RiemannianComplexResolvent RiemannianL2Heat RiemannianRealHeat
open RiemannianEnergyStationaryVectors
open NumStability.MeasureTheory.Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
  (fun p : M => TangentSpace (𝓘(ℝ, E)) p)) (e : Module.Basis ι ℝ E)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The actual stationary subspace is the literal kernel of the actual identity minus actual metric resolvent. -/
def stationarySubspace : Submodule ℝ (Lp ℝ 2 (normalizedChartVolume g e)) :=
  (ContinuousLinearMap.id ℝ (Lp ℝ 2 (normalizedChartVolume g e)) - metricResolvent g e).ker

local instance stationarySubspace_complete : CompleteSpace (stationarySubspace g e) := by
  have hc : IsClosed (stationarySubspace g e : Set (Lp ℝ 2 (normalizedChartVolume g e))) :=
    ContinuousLinearMap.isClosed_ker
      (ContinuousLinearMap.id ℝ (Lp ℝ 2 (normalizedChartVolume g e)) - metricResolvent g e)
  exact hc.isComplete.completeSpace_coe

/-- The genuine existing Hilbert orthogonal projection onto the actual closed stationary kernel. -/
def stationaryProjection : Lp ℝ 2 (normalizedChartVolume g e) →L[ℝ]
    Lp ℝ 2 (normalizedChartVolume g e) := (stationarySubspace g e).starProjection

set_option backward.isDefEq.respectTransparency false in
/-- Exact real inclusion transfers the actual complex estimate to the SAME original real L2 norm. -/
theorem realMetricHeat_complement_norm_le {t : ℝ} (ht : 0 < t)
    (v : Lp ℝ 2 (normalizedChartVolume g e)) :
    ‖realMetricHeat g e t (v - metricResolvent g e v)‖ ≤ t⁻¹ * ‖v‖ := by
  let : Nontrivial (Lp ℂ 2 (normalizedChartVolume g e)) := complexL2_nontrivial g e
  have hb := norm_heat_mul_complement_le (complexMetricResolvent g e)
    (complexMetricResolvent_isPositive g e) (complexMetricResolvent_opNorm_le_one g e) ht
  have he : L2ComplexCoordinates.ofReal (normalizedChartVolume g e)
      (realMetricHeat g e t (v - metricResolvent g e v)) =
      (heat (complexMetricResolvent g e) t * (1 - complexMetricResolvent g e))
        (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) v) := by
    rw [ofReal_realMetricHeat, map_sub, ← complexMetricResolvent_ofReal]
    rfl
  calc
    _ = ‖L2ComplexCoordinates.ofReal (normalizedChartVolume g e)
        (realMetricHeat g e t (v - metricResolvent g e v))‖ :=
      (L2ComplexOperator.norm_ofReal _ _).symm
    _ = ‖(heat (complexMetricResolvent g e) t * (1 - complexMetricResolvent g e))
        (L2ComplexCoordinates.ofReal (normalizedChartVolume g e) v)‖ := congrArg norm he
    _ ≤ ‖heat (complexMetricResolvent g e) t * (1 - complexMetricResolvent g e)‖ *
        ‖L2ComplexCoordinates.ofReal (normalizedChartVolume g e) v‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by
      rw [L2ComplexOperator.norm_ofReal]
      exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

/-- The actual decay estimate proves strong convergence to zero on the literal complementary range. -/
theorem realMetricHeat_complement_tendsto_zero (v : Lp ℝ 2 (normalizedChartVolume g e)) :
    Tendsto (fun t : ℝ≥0 => realMetricHeat g e t (v - metricResolvent g e v)) atTop (𝓝 0) := by
  have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hinv := tendsto_inv_atTop_zero.comp hcoe
  apply squeeze_zero_norm' _ (by simpa only [zero_mul] using hinv.mul_const ‖v‖)
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
  apply realMetricHeat_complement_norm_le g e _ v
  have htr : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  linarith

set_option backward.isDefEq.respectTransparency false in
/-- Genuine adjoint range/kernel duality identifies the closure of the literal complement range. -/
theorem stationary_orthogonal_eq_range_closure :
    (stationarySubspace g e)ᗮ =
      (ContinuousLinearMap.id ℝ (Lp ℝ 2 (normalizedChartVolume g e)) -
        metricResolvent g e).range.topologicalClosure := by
  let A := ContinuousLinearMap.id ℝ (Lp ℝ 2 (normalizedChartVolume g e)) - metricResolvent g e
  have ha : A.adjoint = A := by
    dsimp only [A]
    rw [map_sub, ContinuousLinearMap.adjoint_id, metricResolvent_adjoint]
  have h := ContinuousLinearMap.orthogonal_ker A
  rw [ha] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Actual uniform contraction and genuine closure/density extend zero convergence to the whole stationary orthogonal complement. -/
theorem realMetricHeat_tendsto_zero_of_mem_orthogonal
    (v : Lp ℝ 2 (normalizedChartVolume g e)) (hv : v ∈ (stationarySubspace g e)ᗮ) :
    Tendsto (fun t : ℝ≥0 => realMetricHeat g e t v) atTop (𝓝 0) := by
  let A := ContinuousLinearMap.id ℝ (Lp ℝ 2 (normalizedChartVolume g e)) - metricResolvent g e
  have heq : Equicontinuous (fun t : ℝ≥0 => (realMetricHeat g e t :
      Lp ℝ 2 (normalizedChartVolume g e) → Lp ℝ 2 (normalizedChartVolume g e))) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => r) tendsto_id
    intro X Y t
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact realMetricHeat_norm_le g e t.property (X - Y)
  have hc : IsClosed {v : Lp ℝ 2 (normalizedChartVolume g e) |
      Tendsto (fun t : ℝ≥0 => realMetricHeat g e t v) atTop (𝓝 0)} :=
    heq.isClosed_setOfPred_tendsto continuous_const
  have hr : (A.range : Set (Lp ℝ 2 (normalizedChartVolume g e))) ⊆
      {v | Tendsto (fun t : ℝ≥0 => realMetricHeat g e t v) atTop (𝓝 0)} := by
    rintro _ ⟨w, rfl⟩
    exact realMetricHeat_complement_tendsto_zero g e w
  have hmem : v ∈ closure (A.range : Set (Lp ℝ 2 (normalizedChartVolume g e))) := by
    change v ∈ A.range.topologicalClosure
    rw [← stationary_orthogonal_eq_range_closure g e]
    exact hv
  exact closure_minimal hr hc hmem

set_option backward.isDefEq.respectTransparency false in
/-- The SAME actual real metric heat converges strongly to the constructed actual stationary orthogonal projection, with no kernel-constants or limit premise. -/
theorem realMetricHeat_tendsto_stationaryProjection (v : Lp ℝ 2 (normalizedChartVolume g e)) :
    Tendsto (fun t : ℝ≥0 => realMetricHeat g e t v) atTop (𝓝 (stationaryProjection g e v)) := by
  let P := stationaryProjection g e
  have hp : P v ∈ stationarySubspace g e :=
    Submodule.starProjection_apply_mem (stationarySubspace g e) v
  have hfixed : metricResolvent g e (P v) = P v := by
    change P v - metricResolvent g e (P v) = 0 at hp
    exact (sub_eq_zero.mp hp).symm
  have hzero := realMetricHeat_tendsto_zero_of_mem_orthogonal g e
    (v - P v) (Submodule.sub_starProjection_mem_orthogonal (K := stationarySubspace g e) v)
  have hlim := hzero.add_const (P v)
  have he : ∀ t : ℝ≥0, realMetricHeat g e t (v - P v) + P v = realMetricHeat g e t v := by
    intro t
    have hh : realMetricHeat g e (t : ℝ) (P v) = P v :=
      realMetricHeat_fixed_of_resolvent_fixed g e (P v) hfixed t.property
    rw [map_sub]
    exact (congrArg (fun z : Lp ℝ 2 (normalizedChartVolume g e) =>
      realMetricHeat g e (t : ℝ) v - z + P v) hh).trans (sub_add_cancel _ _)
  have hlim' : Tendsto (fun t : ℝ≥0 => realMetricHeat g e t (v - P v) + P v)
      atTop (𝓝 (P v)) := by simpa only [zero_add] using hlim
  exact hlim'.congr' (Eventually.of_forall he)

end NumStability.Geometry.Manifold.RiemannianHeatStationaryProjection
