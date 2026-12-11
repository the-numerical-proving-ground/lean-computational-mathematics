import ComputationalMathematics.Analysis.Normed.Module.RadialMap
import ComputationalMathematics.HDP.Vector.GaussianBallRadius
import ComputationalMathematics.HDP.Vector.UniformBallRadiusPower

/-!
# A dimension-free Lipschitz transport from Gaussian space to a Euclidean ball

The literal radial CDF map sends the actual standard Euclidean Gaussian law to
conditional Lebesgue volume on the closed ball of radius `sqrt n`. Its Lipschitz
constant is at most `3 * exp (1/2)`, uniformly in every positive dimension.

The measure proof transports the full direction/radius product through the CDF
and inverse-dimension power, then reuses the existing uniform-ball law. Sphere
nullity identifies open and closed conditional volume. The analytic bound uses
the public radial primitive and radial extension estimates. Pointwise support
and a measurable map into the intrinsic closed ball are also provided.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set NormedSpace
open scoped ENNReal NNReal

namespace NumStability.HDP.Vector.GaussianBallRadialTransport

open NumStability.HDP.Vector.UniformBall.RadiusPower

/-- The literal Gaussian CDF radial map, with normalization zero at the origin. -/
def gaussianBallMap (n : ℕ) (x : E n) : E n :=
  (Real.sqrt (n : ℝ) * (cdf (realGaussianRadiusMeasure n) ‖x‖) ^ (n : ℝ)⁻¹) • normalize x

/-- The identical radial profile written using the checked public analytic primitive. -/
def gaussianBallRadiusProfile (n : ℕ) (r : ℝ) : ℝ :=
  Real.sqrt (n : ℝ) * NumStability.GaussianRadial.radialRoot (n - 1)
    (gaussianRadialCoefficient n) (max r 0)

private lemma predecessor_cast (n : ℕ) (hn : 0 < n) : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
  exact_mod_cast Nat.sub_add_cancel hn

theorem gaussianBallMap_eq_radialProfileMap (n : ℕ) (hn : 0 < n) :
    gaussianBallMap n = NumStability.radialProfileMap (gaussianBallRadiusProfile n) := by
  funext x
  simp only [gaussianBallMap, NumStability.radialProfileMap, gaussianBallRadiusProfile,
    NumStability.GaussianRadial.radialRoot, max_eq_left (norm_nonneg x),
    predecessor_cast n hn, one_div, gaussianRadiusCDF_eq_radialPrimitive n hn (norm_nonneg x)]

lemma gaussianBallRadiusProfile_zero (n : ℕ) : gaussianBallRadiusProfile n 0 = 0 := by
  have he : (((n - 1 : ℕ) : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  simp [gaussianBallRadiusProfile, NumStability.GaussianRadial.radialRoot,
    NumStability.GaussianRadial.radialPrimitive, one_div, Real.zero_rpow he]

/-- Universal Lipschitz profile bound from the actual Gaussian mass normalization. -/
theorem gaussianBallRadiusProfile_lipschitz (n : ℕ) (hn : 0 < n) :
    LipschitzWith ⟨Real.exp (1 / 2), (Real.exp_pos _).le⟩ (gaussianBallRadiusProfile n) := by
  let k := n - 1
  let a := gaussianRadialCoefficient n
  have ha : 0 < a := gaussianRadialCoefficient_pos n hn
  let B : ℝ≥0 := ⟨(a / ((k : ℝ) + 1)) ^ (1 / ((k : ℝ) + 1)), by positivity⟩
  have hb : LipschitzWith B (fun r : ℝ => NumStability.GaussianRadial.radialRoot k a (max r 0)) :=
    NumStability.GaussianRadial.radialRoot_lipschitz k (gaussianRadialCoefficient_pos n hn)
  have hscale := NumStability.GaussianRadial.radialRoot_scale_le_exp_half k
    (gaussianRadialCoefficient_pos n hn) (gaussianRadial_mass_predecessor_sqrt_le_one n hn)
  change Real.sqrt (((n - 1 : ℕ) : ℝ) + 1) * (B : ℝ) ≤ Real.exp (1 / 2) at hscale
  rw [predecessor_cast n hn] at hscale
  apply LipschitzWith.of_dist_le_mul
  intro r s
  have hid : dist (gaussianBallRadiusProfile n r) (gaussianBallRadiusProfile n s) =
      Real.sqrt (n : ℝ) * dist
        (NumStability.GaussianRadial.radialRoot k a (max r 0))
        (NumStability.GaussianRadial.radialRoot k a (max s 0)) := by
    simp only [gaussianBallRadiusProfile, k, a, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg (n : ℝ))]
  rw [hid]
  calc
    _ ≤ Real.sqrt (n : ℝ) * ((B : ℝ) * dist r s) :=
      mul_le_mul_of_nonneg_left (hb.dist_le_mul r s) (Real.sqrt_nonneg _)
    _ = (Real.sqrt (n : ℝ) * (B : ℝ)) * dist r s := by ring
    _ ≤ Real.exp (1 / 2) * dist r s :=
      mul_le_mul_of_nonneg_right hscale (dist_nonneg : 0 ≤ dist r s)

/-- One absolute constant, independent of every positive dimension. -/
theorem gaussianBallMap_lipschitz (n : ℕ) (hn : 0 < n) :
    LipschitzWith ⟨3 * Real.exp (1 / 2), by positivity⟩ (gaussianBallMap n) := by
  rw [gaussianBallMap_eq_radialProfileMap n hn]
  convert! NumStability.lipschitzWith_radialProfileMap
    (gaussianBallRadiusProfile_lipschitz n hn) (gaussianBallRadiusProfile_zero n) using 1

lemma measurable_gaussianBallMap (n : ℕ) (hn : 0 < n) : Measurable (gaussianBallMap n) :=
  (gaussianBallMap_lipschitz n hn).continuous.measurable

@[simp] lemma gaussianBallMap_zero (n : ℕ) : gaussianBallMap n 0 = 0 := by
  simp [gaussianBallMap]

/-- Every point maps into the actual closed ball. -/
theorem gaussianBallMap_mem_closedBall (n : ℕ) (x : E n) :
    gaussianBallMap n x ∈ Metric.closedBall 0 (Real.sqrt (n : ℝ)) := by
  have hroot : 0 ≤ (cdf (realGaussianRadiusMeasure n) ‖x‖) ^ (n : ℝ)⁻¹ :=
    Real.rpow_nonneg (cdf_nonneg _ _) _
  have hle : (cdf (realGaussianRadiusMeasure n) ‖x‖) ^ (n : ℝ)⁻¹ ≤ 1 :=
    Real.rpow_le_one (cdf_nonneg _ _) (cdf_le_one _ _) (by positivity)
  have hnrm : ‖normalize x‖ ≤ 1 := by
    by_cases hx : x = 0
    · simp [hx]
    · exact (norm_normalize hx).le
  rw [Metric.mem_closedBall, dist_zero_right, gaussianBallMap, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hroot)]
  calc
    _ ≤ (Real.sqrt (n : ℝ) * (cdf (realGaussianRadiusMeasure n) ‖x‖) ^ (n : ℝ)⁻¹) * 1 :=
      mul_le_mul_of_nonneg_left hnrm (mul_nonneg (Real.sqrt_nonneg _) hroot)
    _ ≤ Real.sqrt (n : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg (n : ℝ))

/-- Transform the full independent polar law by CDF and then the actual unit root. -/
private def gaussianPolarRootMap (n : ℕ) (p : PolarSpace n) : PolarSpace n :=
  (p.1, unitRoot n (cdf (realGaussianRadiusMeasure n) p.2.1))

private lemma measurable_gaussianPolarRootMap (n : ℕ) (hn : 0 < n) :
    Measurable (gaussianPolarRootMap n) := by
  exact measurable_fst.prodMk ((measurable_unitRoot n).comp
    ((continuous_gaussianRadiusCDF n hn).measurable.comp
      (measurable_subtype_coe.comp measurable_snd)))

private theorem map_gaussianPolarRoot (n : ℕ) (hn : 0 < n) :
    (((@Spherical.uniformUnitSphereMeasure n).prod (gaussianRadiusMeasure n)).map
      (gaussianPolarRootMap n)) = UniformBall.polarBallMeasure n := by
  let : IsProbabilityMeasure NumStability.HDP.Probability.GaussianCDFTransform.uniformUnitInterval :=
    uniformUnitInterval_probability
  let F : PositiveRadius → ℝ := fun r => cdf (realGaussianRadiusMeasure n) r.1
  have hF : Measurable F := (continuous_gaussianRadiusCDF n hn).measurable.comp measurable_subtype_coe
  calc
    _ = Measure.map (Prod.map id (unitRoot n))
        (Measure.map (Prod.map id F)
          ((@Spherical.uniformUnitSphereMeasure n).prod (gaussianRadiusMeasure n))) := by
      rw [Measure.map_map (measurable_id.prodMap (measurable_unitRoot n))
        (measurable_id.prodMap hF)]
      rfl
    _ = Measure.map (Prod.map id (unitRoot n))
        ((@Spherical.uniformUnitSphereMeasure n).prod
          NumStability.HDP.Probability.GaussianCDFTransform.uniformUnitInterval) := by
      rw [map_gaussianPolarCDF n hn]
    _ = UniformBall.polarBallMeasure n := by
      rw [← Measure.map_prod_map _ _ measurable_id (measurable_unitRoot n),
        Measure.map_id, map_unitRoot_unitRadiusMeasure hn]
      rfl

/-- Pull the null-endpoint root identity through the actual CDF and full polar law. -/
private lemma gaussianBallMap_polar_ae (n : ℕ) (hn : 0 < n) :
    (fun p : PolarSpace n => gaussianBallMap n (UniformBall.polarUnitVector n p)) =ᵐ[
      (@Spherical.uniformUnitSphereMeasure n).prod (gaussianRadiusMeasure n)]
      (fun p => Real.sqrt (n : ℝ) •
        UniformBall.polarUnitVector n (gaussianPolarRootMap n p)) := by
  let : IsProbabilityMeasure NumStability.HDP.Probability.GaussianCDFTransform.uniformUnitInterval :=
    uniformUnitInterval_probability
  let F : PositiveRadius → ℝ := fun r => cdf (realGaussianRadiusMeasure n) r.1
  have hF : Measurable F := (continuous_gaussianRadiusCDF n hn).measurable.comp measurable_subtype_coe
  have hu := unitRoot_coe_ae n
  rw [← map_gaussianRadiusCDF n hn] at hu
  have hr : ∀ᵐ r ∂gaussianRadiusMeasure n,
      (unitRoot n (F r) : ℝ) = (F r) ^ (n : ℝ)⁻¹ := ae_of_ae_map hF.aemeasurable hu
  have hp := (Measure.quasiMeasurePreserving_snd
    (μ := @Spherical.uniformUnitSphereMeasure n) (ν := gaussianRadiusMeasure n)).ae hr
  filter_upwards [hp] with p hp
  have hθ : ‖(p.1 : E n)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.1.property
  simp only [gaussianBallMap, norm_polarUnitVector]
  rw [UniformBall.polarUnitVector, normalize_smul_of_pos
    (show 0 < p.2.1 from p.2.property), normalize_eq_self_of_norm_eq_one hθ]
  simp only [gaussianPolarRootMap, UniformBall.polarUnitVector, smul_smul]
  rw [show (unitRoot n (cdf (realGaussianRadiusMeasure n) p.2.1) : ℝ) =
    (cdf (realGaussianRadiusMeasure n) p.2.1) ^ (n : ℝ)⁻¹ from hp]

/-- Reuse the existing coordinate-model full ball law, and convert it back by
actual volume-preserving Euclidean coordinates. -/
private lemma map_scaled_polarBall (n : ℕ) (hn : 0 < n) :
    Measure.map (fun p => Real.sqrt (n : ℝ) • UniformBall.polarUnitVector n p)
      (UniformBall.polarBallMeasure n) =
      ProbabilityTheory.cond (volume : Measure (E n)) (Metric.ball 0 (Real.sqrt (n : ℝ))) := by
  let e : (Fin n → ℝ) ≃ᵐ E n := MeasurableEquiv.toLp 2 _
  have hscaledFun : Measurable (fun p : PolarSpace n =>
      Real.sqrt (n : ℝ) • WithLp.ofLp (UniformBall.polarUnitVector n p)) :=
    measurable_const.fun_smul ((WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp
      (UniformBall.measurable_polarUnitVector n))
  have hmap : Measure.map e (volume : Measure (Fin n → ℝ)) = (volume : Measure (E n)) :=
    (PiLp.volume_preserving_toLp (Fin n)).map_eq
  have himage : e '' UniformBall.functionSqrtDimensionBall n = Metric.ball 0 (Real.sqrt (n : ℝ)) := by
    rw [UniformBall.functionSqrtDimensionBall_eq n hn]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [Metric.mem_ball, dist_zero_right, e, MeasurableEquiv.coe_toLp,
        NumStability.HDP.Vector.Spherical.norm_toLp_eq_vecNorm2] using! hy
    · intro hx
      refine ⟨WithLp.ofLp x, ?_, ?_⟩
      · change NumStability.vecNorm2 (WithLp.ofLp x) < Real.sqrt (n : ℝ)
        rw [← NumStability.HDP.Vector.Spherical.norm_toLp_eq_vecNorm2]
        simpa [Metric.mem_ball, dist_zero_right] using hx
      · simp [e]
  have hcond := NumStability.HDP.Convex.map_cond_of_measurableEquiv e
    (volume : Measure (Fin n → ℝ)) (volume : Measure (E n))
    (UniformBall.functionSqrtDimensionBall n) 1 (by simp) (by simp) (by simpa using hmap)
  rw [himage] at hcond
  have hball : Measure.map (fun p => Real.sqrt (n : ℝ) • WithLp.ofLp (UniformBall.polarUnitVector n p))
      (UniformBall.polarBallMeasure n) =
      NumStability.HDP.Convex.uniformConvexBodyMeasure (UniformBall.functionSqrtDimensionBall n) := by
    rw [← UniformBall.map_polarBallVector n hn]
    exact (Measure.map_congr (UniformBall.polarBallVector_ae_eq_scaledUnit n hn)).symm
  calc
    _ = Measure.map e (Measure.map
        (fun p => Real.sqrt (n : ℝ) • WithLp.ofLp (UniformBall.polarUnitVector n p))
        (UniformBall.polarBallMeasure n)) := by
      rw [Measure.map_map e.measurable hscaledFun]
      congr 1
    _ = Measure.map e (NumStability.HDP.Convex.uniformConvexBodyMeasure
        (UniformBall.functionSqrtDimensionBall n)) := by rw [hball]
    _ = _ := hcond

/-- Closed and open Euclidean balls have the same conditional volume law in
positive dimension; their spherical boundary is genuinely null. -/
private lemma cond_ball_eq_cond_closedBall (n : ℕ) (hn : 0 < n) (R : ℝ) :
    ProbabilityTheory.cond (volume : Measure (E n)) (Metric.ball 0 R) =
      ProbabilityTheory.cond (volume : Measure (E n)) (Metric.closedBall 0 R) := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hnot : ∀ᵐ x : E n ∂volume, x ∉ Metric.sphere (0 : E n) R := by
    rw [ae_iff]
    simpa only [not_not] using! (Measure.addHaar_sphere (volume : Measure (E n)) (0 : E n) R)
  have hsets : Metric.ball (0 : E n) R =ᵐ[volume] Metric.closedBall 0 R := by
    filter_upwards [hnot] with x hx
    simp only [Metric.mem_sphere] at hx
    rw [Metric.mem_ball, Metric.mem_closedBall]
    exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h hx⟩
  unfold ProbabilityTheory.cond
  rw [measure_congr hsets, Measure.restrict_congr_set hsets]

/-- The full actual ambient Gaussian pushforward to conditional Lebesgue
volume on the radius-sqrt(n) CLOSED Euclidean ball. -/
theorem map_gaussianBallMap (n : ℕ) (hn : 0 < n) :
    (NumStability.standardGaussianEuclideanMeasure n).map (gaussianBallMap n) =
      ProbabilityTheory.cond (volume : Measure (E n)) (Metric.closedBall 0 (Real.sqrt (n : ℝ))) := by
  calc
    _ = Measure.map (gaussianBallMap n)
        (Measure.map (UniformBall.polarUnitVector n)
          ((@Spherical.uniformUnitSphereMeasure n).prod (gaussianRadiusMeasure n))) := by
      rw [map_gaussianPolarProduct n hn]
    _ = Measure.map (fun p => gaussianBallMap n (UniformBall.polarUnitVector n p))
        ((@Spherical.uniformUnitSphereMeasure n).prod (gaussianRadiusMeasure n)) := by
      rw [Measure.map_map (measurable_gaussianBallMap n hn) (UniformBall.measurable_polarUnitVector n)]
      rfl
    _ = Measure.map (fun p => Real.sqrt (n : ℝ) •
        UniformBall.polarUnitVector n (gaussianPolarRootMap n p))
        ((@Spherical.uniformUnitSphereMeasure n).prod (gaussianRadiusMeasure n)) :=
      Measure.map_congr (gaussianBallMap_polar_ae n hn)
    _ = Measure.map (fun p => Real.sqrt (n : ℝ) • UniformBall.polarUnitVector n p)
        (Measure.map (gaussianPolarRootMap n)
          ((@Spherical.uniformUnitSphereMeasure n).prod (gaussianRadiusMeasure n))) := by
      rw [Measure.map_map
        (measurable_const.fun_smul (UniformBall.measurable_polarUnitVector n))
        (measurable_gaussianPolarRootMap n hn)]
      rfl
    _ = Measure.map (fun p => Real.sqrt (n : ℝ) • UniformBall.polarUnitVector n p)
        (UniformBall.polarBallMeasure n) := by rw [map_gaussianPolarRoot n hn]
    _ = ProbabilityTheory.cond (volume : Measure (E n)) (Metric.ball 0 (Real.sqrt (n : ℝ))) :=
      map_scaled_polarBall n hn
    _ = _ := cond_ball_eq_cond_closedBall n hn _

/-- A Borel map into the intrinsic closed ball, with the same ambient map. -/
def gaussianBallIntrinsicMap (n : ℕ) (x : E n) : Metric.closedBall (0 : E n) (Real.sqrt (n : ℝ)) :=
  ⟨gaussianBallMap n x, gaussianBallMap_mem_closedBall n x⟩

lemma measurable_gaussianBallIntrinsicMap (n : ℕ) (hn : 0 < n) :
    Measurable (gaussianBallIntrinsicMap n) :=
  (measurable_gaussianBallMap n hn).subtype_mk

end NumStability.HDP.Vector.GaussianBallRadialTransport
