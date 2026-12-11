import ComputationalMathematics.Geometry.Manifold.MetricChartDensity
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.Ring

/-!
# Actual tangent-field transport in existing charts

Coordinates are the actual tangent trivialization readout;
they are identified with the actual chart derivative. The inverse is the
checked actual inverse-chart derivative. Section smoothness, reconstruction,
overlap transport and metric pairing follow from those actual objects.
No global frame, moving-inverse regularity profile, connection profile or
new tangent norm is introduced. Finite bases may be empty.
This is a local transport prerequisite, not global connection gluing.
-/
noncomputable section
set_option autoImplicit false
open Bundle Set
open scoped Topology Manifold ContDiff BigOperators
namespace NumStability.Geometry.Manifold.ChartTangentFieldTransport

open ChartGramTransition MetricChartDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

local instance manifoldOne : IsManifold (𝓘(ℝ, E)) 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

/-- The actual chart's tangent trivialization, as a continuous linear map. -/
def chartReadout (a p : M) : E →L[ℝ] E :=
  (trivializationAt E (TangentSpace (𝓘(ℝ, E))) a).continuousLinearMapAt ℝ p

/-- The actual coordinates of an actual tangent field on the chart target. -/
def coordinateField (a : M) (W : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p) (y : E) : E :=
  chartReadout (E := E) a ((chartAt E a).symm y) (W ((chartAt E a).symm y))

/-- Transport of a coordinate vector field through the actual inverse chart. -/
def chartLift (a : M) (Y : E → E) (p : M) : TangentSpace (𝓘(ℝ, E)) p :=
  inverseChartDerivative (E := E) a p (Y ((chartAt E a) p))

set_option backward.isDefEq.respectTransparency false in
private theorem chartReadout_eq_coord (a p : M) (hp : p ∈ (chartAt E a).source) (v : E) :
    chartReadout (E := E) a p v =
      ((trivializationAt E (TangentSpace (𝓘(ℝ, E))) a) ⟨p, v⟩).2 := by
  change ((trivializationAt E (TangentSpace (𝓘(ℝ, E))) a).linearMapAt ℝ p) v = _
  exact congrFun
    ((trivializationAt E (TangentSpace (𝓘(ℝ, E))) a).coe_linearMapAt_of_mem hp) v

set_option backward.isDefEq.respectTransparency false in
/-- The actual trivialization readout is the derivative of the actual chart. -/
theorem chartReadout_eq_mfderiv (a p : M) (hp : p ∈ (chartAt E a).source) :
    chartReadout (E := E) a p =
      (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (chartAt E a) p : E →L[ℝ] E) := by
  have h := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓘(ℝ, E)) hp
  change chartReadout (E := E) a p =
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) ((id : E → E) ∘ (chartAt E a)) p at h
  simpa only [Function.id_comp] using h

set_option backward.isDefEq.respectTransparency false in
/-- Identification of the actual inverse derivative with the inverse tangent
trivialization; this uses the existing tangent topology and linear structure. -/
theorem inverseChartDerivative_eq_symmL (a p : M) (hp : p ∈ (chartAt E a).source) :
    inverseChartDerivative (E := E) a p =
      (trivializationAt E (TangentSpace (𝓘(ℝ, E))) a).symmL ℝ p := by
  have h := TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, E)) hp
  change (trivializationAt E (TangentSpace (𝓘(ℝ, E))) a).symmL ℝ p =
    mfderivWithin (𝓘(ℝ, E)) (𝓘(ℝ, E))
      ((chartAt E a).symm ∘ (id : E → E)) (range (id : E → E)) ((chartAt E a) p) at h
  simpa only [inverseChartDerivative, Function.comp_id, range_id, mfderivWithin_univ]
    using h.symm

set_option backward.isDefEq.respectTransparency false in
/-- Actual reconstruction of every tangent value from its chart readout. -/
theorem inverseChartDerivative_chartReadout (a p : M)
    (hp : p ∈ (chartAt E a).source) (v : E) :
    inverseChartDerivative (E := E) a p (chartReadout (E := E) a p v) = v := by
  rw [inverseChartDerivative_eq_symmL a p hp]
  exact (trivializationAt E (TangentSpace (𝓘(ℝ, E))) a).symmL_continuousLinearMapAt
    (R := ℝ) (b := p) hp (v : TangentSpace (𝓘(ℝ, E)) p)

set_option backward.isDefEq.respectTransparency false in
/-- Actual coordinate recovery in the other direction. -/
theorem chartReadout_inverseChartDerivative (a p : M)
    (hp : p ∈ (chartAt E a).source) (v : E) :
    chartReadout (E := E) a p (inverseChartDerivative (E := E) a p v) = v := by
  rw [inverseChartDerivative_eq_symmL a p hp]
  exact Bundle.Trivialization.continuousLinearMapAt_symmL _ hp v

set_option backward.isDefEq.respectTransparency false in
/-- Smooth actual tangent sections have genuinely smooth coordinate fields. -/
theorem coordinateField_contDiffOn (a : M)
    (W : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p)
    (hW : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun p => TotalSpace.mk' E p (W p)) (chartAt E a).source) :
    ContDiffOn ℝ ∞ (coordinateField (E := E) a W) (chartAt E a).target := by
  let τ := trivializationAt E (TangentSpace (𝓘(ℝ, E))) a
  have hc : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞
      (fun p => (τ ⟨p, W p⟩).2) τ.baseSet :=
    (τ.contMDiffOn_section_baseSet_iff (IB := 𝓘(ℝ, E))).mp hW
  have hr : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞
      (fun p => chartReadout (E := E) a p (W p)) (chartAt E a).source := by
    apply hc.congr
    intro p hp
    exact chartReadout_eq_coord a p hp (W p)
  have hi : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞
      (chartAt E a).symm (chartAt E a).target :=
    contMDiffOn_chart_symm (I := 𝓘(ℝ, E))
  exact (hr.comp hi (fun y hy => (chartAt E a).map_target hy)).contDiffOn

set_option backward.isDefEq.respectTransparency false in
/-- Lifting actual coordinates recovers the actual field on the chart source. -/
theorem chartLift_coordinateField (a p : M) (hp : p ∈ (chartAt E a).source)
    (W : ∀ q : M, TangentSpace (𝓘(ℝ, E)) q) :
    chartLift (E := E) a (coordinateField (E := E) a W) p = W p := by
  let W₀ : M → E := fun q => W q
  change inverseChartDerivative (E := E) a p
    (chartReadout (E := E) a ((chartAt E a).symm ((chartAt E a) p))
      (W₀ ((chartAt E a).symm ((chartAt E a) p)))) = W₀ p
  rw [(chartAt E a).left_inv hp]
  exact inverseChartDerivative_chartReadout a p hp (W₀ p)

set_option backward.isDefEq.respectTransparency false in
/-- Actual coordinate recovery for a lifted coordinate field. -/
theorem chartReadout_chartLift (a p : M) (hp : p ∈ (chartAt E a).source) (Y : E → E) :
    chartReadout (E := E) a p (chartLift (E := E) a Y p) = Y ((chartAt E a) p) :=
  chartReadout_inverseChartDerivative a p hp _

set_option backward.isDefEq.respectTransparency false in
/-- Smooth coordinate fields lift to actual smooth tangent sections locally.
The proof uses genuine tangent trivializations, not smoothness of a raw
moving inverse derivative as an extra hypothesis. -/
theorem chartLift_contMDiffOn (a : M) (Y : E → E)
    (hY : ContDiffOn ℝ ∞ Y (chartAt E a).target) :
    ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun p => TotalSpace.mk' E p (chartLift (E := E) a Y p)) (chartAt E a).source := by
  let τ := trivializationAt E (TangentSpace (𝓘(ℝ, E))) a
  apply (τ.contMDiffOn_section_baseSet_iff (IB := 𝓘(ℝ, E))).mpr
  have hc : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞
      (fun p => Y ((chartAt E a) p)) (chartAt E a).source :=
    hY.contMDiffOn.comp (contMDiffOn_chart (I := 𝓘(ℝ, E)))
      (fun p hp => (chartAt E a).map_source hp)
  apply hc.congr
  intro p hp
  rw [← chartReadout_eq_coord a p hp, chartReadout_chartLift a p hp Y]

set_option backward.isDefEq.respectTransparency false in
/-- Readouts on overlapping actual charts change by the actual transition
derivative. No chart-field covariance premise is supplied. -/
theorem chartReadout_transition (a b p : M)
    (ha : p ∈ (chartAt E a).source) (hb : p ∈ (chartAt E b).source) (v : E) :
    chartTransitionDerivative (E := E) a b p (chartReadout (E := E) b p v) =
      chartReadout (E := E) a p v := by
  rw [chartTransitionDerivative_eq_comp a b p ha hb,
    ← chartReadout_eq_mfderiv a p ha]
  change chartReadout (E := E) a p
      (inverseChartDerivative (E := E) b p (chartReadout (E := E) b p v)) = _
  rw [inverseChartDerivative_chartReadout b p hb v]

section FiniteBasis
variable {ι : Type*} [Fintype ι]

set_option backward.isDefEq.respectTransparency false in
/-- The checked actual inverse-chart frame spans each actual tangent fiber,
with coefficients given by the actual chart readout. -/
theorem inverseChartFrame_reconstruct (e : Module.Basis ι ℝ E) (a p : M)
    (hp : p ∈ (chartAt E a).source) (v : E) :
    v = ∑ i, e.repr (chartReadout (E := E) a p v) i •
      inverseChartDerivative (E := E) a p (e i) := by
  calc
    v = inverseChartDerivative (E := E) a p (chartReadout (E := E) a p v) :=
      (inverseChartDerivative_chartReadout a p hp v).symm
    _ = inverseChartDerivative (E := E) a p
        (∑ i, e.repr (chartReadout (E := E) a p v) i • e i) := by rw [e.sum_repr]
    _ = _ := by simp only [map_sum, map_smul]

set_option backward.isDefEq.respectTransparency false in
/-- The actual metric pairing is exactly its actual inverse-chart Gram
pairing in the recovered coordinates. This binds the local coefficient
construction to the supplied metric rather than a caller pairing profile. -/
theorem metric_pairing_eq_chartGram
    (g : ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
      (fun p : M => TangentSpace (𝓘(ℝ, E)) p))
    (e : Module.Basis ι ℝ E) (a p : M) (hp : p ∈ (chartAt E a).source) (u v : E) :
    g.inner p u v = ∑ i, ∑ j,
      e.repr (chartReadout (E := E) a p u) i *
      e.repr (chartReadout (E := E) a p v) j * metricChartGram g e a p i j := by
  conv_lhs => rw [inverseChartFrame_reconstruct e a p hp u,
    inverseChartFrame_reconstruct e a p hp v]
  simp only [map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul, metricChartGram, Matrix.of_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

end FiniteBasis
end NumStability.Geometry.Manifold.ChartTangentFieldTransport
