import ComputationalMathematics.Geometry.Manifold.Sphere.RoundMetric
import ComputationalMathematics.Geometry.Manifold.ImmersionChartMetric
import ComputationalMathematics.Geometry.Manifold.Sphere.Stereographic.Differential

/-! Actual conformal coefficients of the round metric in the pinned
stereographic charts, derived from the genuine ambient inclusion derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Metric Bundle Set
open scoped Manifold ContDiff InnerProductSpace
namespace NumStability.Geometry.Sphere.StereographicMetric
open NumStability.Geometry.Sphere.RoundMetric
open NumStability.Geometry.Sphere.Stereographic.Differential
open NumStability.Geometry.Manifold.ImmersionChartMetric
open NumStability.Geometry.Manifold.MetricChartDensity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {d : ℕ} [Fact (Module.finrank ℝ V = d + 1)]

/-- The original inverse chart, viewed in the ambient space, has the literal
pinned inverse-stereographic formula in its original orthonormal coordinates. -/
theorem inverseChart_ambient (a : Metric.sphere (0 : V) 1)
    (z : EuclideanSpace ℝ (Fin d)) :
    ((chartAt (EuclideanSpace ℝ (Fin d)) a).symm z : V) =
      let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) d
        (ne_zero_of_mem_unit_sphere (-a))).repr
      stereoInvFunAux (↑(-a) : V) (U.symm z : V) := by
  change ((stereographic' d (-a)).symm z : V) = _
  rw [stereographic'_symm_apply]
  simp only [stereoInvFunAux, smul_add, smul_smul]

/-- The actual ordinary inverse-chart immersion derivative has its exact
conformal Gram factor at every coordinate point, not just the chart center. -/
theorem inverseChart_fderiv_gram (a : Metric.sphere (0 : V) 1)
    (z v w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ ((fderiv ℝ (Subtype.val ∘ (chartAt (EuclideanSpace ℝ (Fin d)) a).symm) z) v)
      ((fderiv ℝ (Subtype.val ∘ (chartAt (EuclideanSpace ℝ (Fin d)) a).symm) z) w) =
      (4 / (‖z‖ ^ 2 + 4) : ℝ) ^ 2 * inner ℝ v w := by
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) d
    (ne_zero_of_mem_unit_sphere (-a))).repr
  have hfun : (Subtype.val ∘ (chartAt (EuclideanSpace ℝ (Fin d)) a).symm) =
      (fun r : (ℝ ∙ (↑(-a) : V))ᗮ => stereoInvFunAux (↑(-a) : V) (r : V)) ∘ U.symm := by
    funext y
    exact inverseChart_ambient a y
  rw [hfun]
  have hD := ((hasFDerivAt_stereoInvFun_perp_all (↑(-a) : V) (U.symm z)).comp z
    U.symm.toContinuousLinearEquiv.hasFDerivAt).fderiv
  rw [hD]
  change inner ℝ (stereoDifferential (↑(-a) : V) (U.symm z : V) (U.symm v : V))
      (stereoDifferential (↑(-a) : V) (U.symm z : V) (U.symm w : V)) = _
  rw [stereoDifferential_gram (↑(-a) : V) (norm_eq_of_mem_sphere (-a))]
  change (4 / (‖U.symm z‖ ^ 2 + 4) : ℝ) ^ 2 * inner ℝ (U.symm v) (U.symm w) = _
  rw [U.symm.norm_map, U.symm.inner_map_map]

/-- Every literal finite-basis Gram entry of the actual round metric has
the actual stereographic conformal coefficient throughout the chart. -/
theorem roundMetric_chartGram {ι : Type*}
    (e : Module.Basis ι ℝ (EuclideanSpace ℝ (Fin d)))
    (a : Metric.sphere (0 : V) 1) (z : EuclideanSpace ℝ (Fin d)) (i j : ι) :
    metricChartGram (roundMetric (V := V) (d := d)) e a
      ((chartAt (EuclideanSpace ℝ (Fin d)) a).symm z) i j =
      (4 / (‖z‖ ^ 2 + 4) : ℝ) ^ 2 * inner ℝ (e i) (e j) := by
  have hz : z ∈ (chartAt (EuclideanSpace ℝ (Fin d)) a).target := by
    change z ∈ (stereographic' d (-a)).target
    simp only [stereographic'_target, mem_univ]
  have hp := (chartAt (EuclideanSpace ℝ (Fin d)) a).map_target hz
  have h := inducedMetric_chartGram e
    (Subtype.val : Metric.sphere (0 : V) 1 → V) contMDiff_coe_sphere
    (fun p => tangentEmbedding_injective p) a
    ((chartAt (EuclideanSpace ℝ (Fin d)) a).symm z) hp i j
  change metricChartGram (roundMetric (V := V) (d := d)) e a
    ((chartAt (EuclideanSpace ℝ (Fin d)) a).symm z) i j = _ at h
  rw [h, (chartAt (EuclideanSpace ℝ (Fin d)) a).right_inv hz]
  exact inverseChart_fderiv_gram a z (e i) (e j)

end NumStability.Geometry.Sphere.StereographicMetric
