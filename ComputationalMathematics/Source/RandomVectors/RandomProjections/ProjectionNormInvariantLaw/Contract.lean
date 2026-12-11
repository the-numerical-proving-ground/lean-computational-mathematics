import ComputationalMathematics.Source.RandomVectors.RandomProjections.ProjectionNormInvariantLaw.Equivalence
import ComputationalMathematics.Source.RandomVectors.RandomProjections.ProjectionNormLipschitzTail.Signature
import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectorMatrixEquivalence
import ComputationalMathematics.HDP.Metric.Sphere.CenteredTail
import ComputationalMathematics.HDP.Matrix.Projection.SphereNorm
import ComputationalMathematics.HDP.Scalar.SubGaussian.RMSRecentering

/-!
# Proof of the projection-norm Lipschitz and tail bounds

An orthogonal projection does not increase norms, so `x ↦ ‖P x‖` is `1`-Lipschitz on the unit
sphere. Its second moment under the uniform law is `m/n`; concentration of Lipschitz functions
around their mean, followed by replacing the mean with the root mean square `√(m/n)`, gives the
Gaussian tail bound for every random point with the uniform law. The statement on the metric
sphere is proved first and then transferred to the coordinate statement.
-/
noncomputable section
universe u
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace NumStability.HDP.Contract.ProjectionNormLipschitzTail
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Scalar.SubGaussian
open NumStability.HDP.ProjectorMatrixGrassmannian
open NumStability.RealProjection NumStability.EuclideanProjection
open NumStability.HDP.Matrix.Projection
open NumStability.HDP.Vector.Spherical

private theorem projection_norm_lipschitz_tail : Statement.{u} := by
  obtain ⟨C, hC, hmean⟩ := CenteredTail.radius_mean_psiTwo_nonnegative.{0}
  let B := (1 + 64 * Real.exp 1) * C
  have hB : 0 < B := by dsimp [B]; positivity
  let c := ((2*B)^2)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  intro n hn m hmn P hP
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let f : RadiusSphere (EuclideanSpace ℝ (Fin (d+1))) 1 → ℝ := fun x => ‖projectedVector (d+1) P x.val‖
  obtain ⟨I, U, hRep, _⟩ := exists_coordinate_projection_representation P hP.1 hP.2.1
  have hcontract (z : EuclideanSpace ℝ (Fin (d+1))) : ‖Matrix.toEuclideanLin P z‖ ≤ ‖z‖ := by
    rw [hRep]
    exact conjugatedCoordinateProjectionMatrix_norm_le I U z
  have hLip : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist ‖Matrix.toEuclideanLin P x.val‖ ‖Matrix.toEuclideanLin P y.val‖ ≤ _
    calc
      _ ≤ dist (Matrix.toEuclideanLin P x.val) (Matrix.toEuclideanLin P y.val) := dist_norm_norm_le _ _
      _ = ‖Matrix.toEuclideanLin P (x.val-y.val)‖ := by rw [dist_eq_norm, map_sub]
      _ ≤ ‖x.val-y.val‖ := hcontract _
      _ = (1 : ℝ≥0) * dist x y := by simp only [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm]
  have hadm : (1 : ℝ) ∈ nonnegativeAdmissible f := ⟨by norm_num, hLip.dist_le_mul⟩
  have hne : (nonnegativeAdmissible f).Nonempty := ⟨1, hadm⟩
  have hopt : sInf (nonnegativeAdmissible f) ≤ 1 := sInf_nonnegativeAdmissible_le hadm
  refine ⟨⟨hne, hopt⟩, ?_⟩
  let : IsProbabilityMeasure (unitArea (d+1)) :=
    NumStability.HDP.Metric.Sphere.CanonicalLaw.unitArea_probability (by omega)
  have hArea : area (d+1) 1 (by norm_num) = unitArea (d+1) := by
    ext A
    simp [area, radiusScale]
  obtain ⟨_, hb⟩ := hmean (d+1) (by omega) 1 (by norm_num)
    (RadiusSphere (EuclideanSpace ℝ (Fin (d+1))) 1) (unitArea (d+1)) id measurable_id
      (by simpa only [hArea] using (HasLaw.id (μ := unitArea (d+1)))) f hne
  have hR : 0 < Real.sqrt (d+1 : ℕ) := by positivity
  have hK : 0 < C / Real.sqrt (d+1 : ℕ) := div_pos hC hR
  have hb' : PsiTwoGauge (unitArea (d+1)) (fun x => f x - ∫ y, f y ∂unitArea (d+1)) ≤
      ENNReal.ofReal (C / Real.sqrt (d+1 : ℕ)) := by
    apply hb.trans
    apply ENNReal.ofReal_mono
    apply div_le_div_of_nonneg_right _ hR.le
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hopt hC.le
  have hfSq : Measurable (fun x => f x^2) := hLip.continuous.measurable.pow_const 2
  have hMap : HasLaw (metricToNormSphere (d+1)) (unitArea (d+1))
      (@uniformUnitSphereMeasure (d+1)) :=
    ⟨(metricToNormSphere (d+1)).continuous.measurable.aemeasurable, rfl⟩
  have hiSq : Integrable (fun x => f x^2) (unitArea (d+1)) :=
    (integrable_map_measure hfSq.aestronglyMeasurable hMap.aemeasurable).mpr
      (deterministic_projection_sphere_square_integrable d P hP.1 hP.2.1)
  have hrank : P.rank = m :=
    NumStability.HDP.ProjectorMatrixEquivalence.rank_eq (d+1) m ⟨P, hP⟩
  have hm : (∫ x, f x^2 ∂unitArea (d+1)) = (m : ℝ)/(d+1 : ℕ) := by
    have ht := deterministic_projection_sphere_secondMoment d P hP.1 hP.2.1
    rw [hrank] at ht
    simpa only [f, Function.comp_apply, Nat.cast_add, Nat.cast_one] using
      (hMap.integral_comp hfSq.aestronglyMeasurable).symm.trans ht
  have hRMS := rms_recenter_gauge_le f hLip.continuous.measurable hiSq
    (fun x => norm_nonneg _) hK hb'
  rw [hm] at hRMS
  have hRMS' : PsiTwoGauge (unitArea (d+1))
      (fun x => f x - Real.sqrt ((m : ℝ)/(d+1 : ℕ))) ≤
        ENNReal.ofReal (B / Real.sqrt (d+1 : ℕ)) := by
    simpa only [B, mul_div_assoc] using hRMS
  intro Ω _ μ _ X hX hLaw t ht
  have htail := tail_of_gauge_le (div_pos hB hR) hRMS' ht
  have he : -t^2 / (2*(B / Real.sqrt (d+1 : ℕ)))^2 = -c * (d+1 : ℕ) * t^2 := by
    dsimp only [c]
    rw [← mul_div_assoc, div_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ (d+1 : ℕ) by positivity), div_div_eq_mul_div]
    ring
  rw [he] at htail
  let A := {x : RadiusSphere (EuclideanSpace ℝ (Fin (d+1))) 1 |
    t ≤ |f x - Real.sqrt ((m : ℝ)/(d+1 : ℕ))|}
  have hA : MeasurableSet A := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (hLip.continuous.measurable.sub measurable_const))
  change μ.real (X ⁻¹' A) ≤ _
  rw [← map_measureReal_apply hX hA, hLaw.map_eq]
  exact htail

end NumStability.HDP.Contract.ProjectionNormLipschitzTail

namespace NumStability.HDP.Contract.ProjectionNormInvariantLaw

/-- Lipschitz bound and Gaussian tail of the projection norm for random unit vectors whose law
is invariant under all orthogonal matrices. -/
theorem contract : Statement.{u} :=
  statement_iff_alternative.mpr ProjectionNormLipschitzTail.projection_norm_lipschitz_tail

end NumStability.HDP.Contract.ProjectionNormInvariantLaw
