import ComputationalMathematics.Analysis.InnerProductSpace.CoordinateProjection
import ComputationalMathematics.HDP.Scalar.SubGaussian.RMSRecentering
import ComputationalMathematics.HDP.Vector.OrthogonalSphere
import ComputationalMathematics.HDP.Metric.Sphere.LipschitzConcentration
import Mathlib.Tactic

/-!
# Coordinate projection norms on Euclidean spheres

Intrinsic coordinate projection Lipschitz bound, radial law, exact second moment, actual sqrt-rank-centered sphere tail.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
open NumStability.EuclideanProjection
open NumStability.HDP.Vector.Spherical NumStability.HDP.Metric.Sphere
open NumStability.HDP.Scalar.SubGaussian

namespace NumStability.HDP.Metric.Sphere

/-- A coordinate-projection norm is intrinsically 1-Lipschitz on every sphere. -/
lemma coordinateNorm_lipschitz {n : ℕ} (I : Finset (Fin n)) (R : ℝ) :
    LipschitzWith 1 (fun x : RadiusSphere (Euclidean n) R => ‖coordinateMask I x.val‖) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |‖coordinateMask I x.val‖-‖coordinateMask I y.val‖|≤1*dist x y
  rw [one_mul]
  calc
    _ ≤ ‖coordinateMask I x.val-coordinateMask I y.val‖ := abs_norm_sub_norm_le _ _
    _ = ‖coordinateMask I (x.val-y.val)‖ := by rw [coordinateMask_sub]
    _ ≤ ‖x.val-y.val‖ := coordinateMask_norm_le I _
    _ = dist x y := by change ‖x.val-y.val‖=dist x.val y.val; rw [dist_eq_norm]

/-- The actual sphere point of radius sqrt(n) obtained by radial scaling. -/
def scaledUnitVector (n : ℕ) (hn : 0<n) (x : OrthogonalSphere n) :
    RadiusSphere (Euclidean n) (Real.sqrt n) :=
  radiusScale (Real.sqrt n) (RadialScaling.sqrt_dimension_pos hn) (metricToNormSphere n x)

/-- Radial scaling sends the uniform unit sphere to normalized area on the radius-sqrt(n) sphere. -/
lemma scaledUnitVector_hasLaw (n : ℕ) (hn : 0<n) :
    HasLaw (scaledUnitVector n hn) (sqrtDimensionArea n hn) (@uniformUnitSphereMeasure n) := by
  refine ⟨(show Measurable (scaledUnitVector n hn) by
    unfold scaledUnitVector; fun_prop).aemeasurable,?_⟩
  unfold sqrtDimensionArea area unitArea
  rw [Measure.map_map (radiusScale (Real.sqrt n) (RadialScaling.sqrt_dimension_pos hn)).continuous.measurable
    (metricToNormSphere n).continuous.measurable]
  rfl

/-- A coordinate projection norm has an integrable square on the radius-sqrt(n) sphere. -/
lemma coordinateNorm_square_integrable (n : ℕ) (hn : 0<n) (I : Finset (Fin n)) :
    Integrable (fun x : RadiusSphere (Euclidean n) (Real.sqrt n) => ‖coordinateMask I x.val‖^2)
      (sqrtDimensionArea n hn) := by
  let : IsProbabilityMeasure (sqrtDimensionArea n hn) :=
    RadialScaling.area_probability hn (Real.sqrt n) (RadialScaling.sqrt_dimension_pos hn)
  apply Integrable.of_bound (C:=(n:ℝ))
    ((coordinateNorm_lipschitz I (Real.sqrt n)).continuous.measurable.pow_const 2).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hle := coordinateMask_norm_le I x.val
  have hx := x.property
  have hs := Real.sq_sqrt (show 0≤(n:ℝ) by positivity)
  nlinarith [norm_nonneg (coordinateMask I x.val)]

/-- The radius-sqrt(n) coordinate projection has exact second moment |I|. -/
lemma coordinateNorm_secondMoment (n : ℕ) (hn : 0<n) (I : Finset (Fin n)) :
    (∫ x : RadiusSphere (Euclidean n) (Real.sqrt n), ‖coordinateMask I x.val‖^2
      ∂(sqrtDimensionArea n hn))=(I.card:ℝ) := by
  have hInt := coordinateNorm_square_integrable n hn I
  have h := (scaledUnitVector_hasLaw n hn).integral_comp hInt.aestronglyMeasurable
  have hpoint (x : OrthogonalSphere n) :
      ‖coordinateMask I (scaledUnitVector n hn x).val‖^2=
        (n:ℝ)*(∑ i ∈ I,unitSphereCoordinate i x^2) := by
    rw [coordinateMask_norm_sq]
    change (∑ i ∈ I,(Real.sqrt (n:ℝ)*unitSphereCoordinate i x)^2)=_
    simp_rw [mul_pow,Real.sq_sqrt (show 0≤(n:ℝ) by positivity)]
    rw [Finset.mul_sum]
  have hEnergy : (∫ x,∑ i ∈ I,unitSphereCoordinate i x^2
      ∂(@uniformUnitSphereMeasure n))=(I.card:ℝ)/(n:ℝ) := by
    rw [integral_finsetSum I]
    · simp_rw [integral_sq_unitSphereCoordinate hn]
      simp [div_eq_mul_inv]
    · intro i hi
      exact (integrable_unitSphereCoordinate_mul i i).congr
        (Filter.Eventually.of_forall (fun x => by simp [pow_two]))
  calc
    _ = ∫ x : OrthogonalSphere n, ‖coordinateMask I (scaledUnitVector n hn x).val‖^2
        ∂(@uniformUnitSphereMeasure n) := by
      simpa only [Function.comp_def] using h.symm
    _ = (n:ℝ)*(∫ x,∑ i ∈ I,unitSphereCoordinate i x^2
        ∂(@uniformUnitSphereMeasure n)) := by simp_rw [hpoint]; rw [integral_const_mul]
    _ = _ := by rw [hEnergy]; field_simp

namespace Concentration

/-- Actual spherical geometry, exact coordinate moment and proved RMS
recentering give an absolute Gaussian tail about sqrt(|I|), with no projected
concentration bound as an additional hypothesis. -/
theorem exists_coordinate_sphere_RMS_tail :
    ∃ c : ℝ, 0<c ∧ ∀ (n : ℕ) (hn : 0<n) (I : Finset (Fin n)) (t : ℝ), 0≤t →
      (sqrtDimensionArea n hn).real
        {x : RadiusSphere (Euclidean n) (Real.sqrt n) |
          |‖coordinateMask I x.val‖-Real.sqrt (I.card:ℝ)|≥t} ≤
        2*Real.exp (-(c*t^2)) := by
  obtain ⟨C,hC,hmean⟩ :=
    NumStability.HDP.Metric.Sphere.Concentration.canonical_sphere_mean_psiTwo
  let K := (1+64*Real.exp 1)*C
  have hK : 0<K := by dsimp [K]; positivity
  let c := ((2*K)^2)⁻¹
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  intro n hn I t ht
  let : IsProbabilityMeasure (sqrtDimensionArea n hn) :=
    RadialScaling.area_probability hn (Real.sqrt n) (RadialScaling.sqrt_dimension_pos hn)
  let f : RadiusSphere (Euclidean n) (Real.sqrt n) → ℝ := fun x=>‖coordinateMask I x.val‖
  have hLip : LipschitzWith 1 f := coordinateNorm_lipschitz I _
  obtain ⟨hInt,hGauge⟩ := hmean n hn f 1 hLip
  have hGauge' : PsiTwoGauge (sqrtDimensionArea n hn)
      (fun x=>f x-∫ y,f y ∂sqrtDimensionArea n hn)≤ENNReal.ofReal C := by
    simpa only [PsiTwoNorm,NNReal.coe_one,mul_one] using hGauge
  have hRMS := rms_recenter_gauge_le f hLip.continuous.measurable
    (coordinateNorm_square_integrable n hn I) (fun x=>norm_nonneg _) hC hGauge'
  rw [coordinateNorm_secondMoment n hn I] at hRMS
  have htail := tail_of_gauge_le hK hRMS ht
  simpa only [c,div_eq_mul_inv,neg_mul,mul_comm,mul_left_comm,mul_assoc] using htail

end Concentration

end NumStability.HDP.Metric.Sphere

end
