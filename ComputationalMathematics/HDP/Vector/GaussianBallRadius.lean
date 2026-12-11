import ComputationalMathematics.Analysis.SpecialFunctions.Gaussian.RadialProfile
import ComputationalMathematics.HDP.Probability.ContinuousCDFTransform
import ComputationalMathematics.HDP.Vector.GaussianDensity
import ComputationalMathematics.HDP.Vector.UniformBall

/-!
# Gaussian polar radius laws and their analytic calibration

The actual standard Euclidean Gaussian is reconstructed from canonical uniform
sphere direction and a normalized positive-radius density. The radius law is
identified with the Gaussian norm law; its continuous CDF gives the full joint
uniform-direction/uniform-interval pushforward.

The CDF equals the actual sphere area times the Gaussian normalizer times the
public Gaussian radial primitive. Positivity, radius zero and the probability
mass bound at `sqrt n` are included in every positive dimension, including one.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal

namespace NumStability.HDP.Vector.GaussianBallRadialTransport

/-- The Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- Positive real radii. -/
abbrev PositiveRadius := UniformBall.PositiveRadius
/-- Polar coordinates on `ℝⁿ`: a point of the unit sphere and a positive radius. -/
abbrev PolarSpace (n : ℕ) := Metric.sphere (0 : E n) 1 × PositiveRadius

/-- Radial weight of the actual Euclidean Gaussian density. -/
def gaussianRadialWeight (n : ℕ) (r : PositiveRadius) : ℝ≥0∞ :=
  ENNReal.ofReal (GaussianDensity.normalizingFactor n * Real.exp (-(r.1 ^ 2) / 2))

/-- Raw radial factor before normalizing the angular factor. -/
def rawGaussianRadiusMeasure (n : ℕ) : Measure PositiveRadius :=
  (Measure.volumeIoiPow (n - 1)).withDensity (gaussianRadialWeight n)

/-- The exact compensating angular mass; this is not a fitted constant. -/
def sphereMass (n : ℕ) : ℝ≥0∞ :=
  (volume : Measure (E n)).toSphere Set.univ

/-- Actual Gaussian radius probability law, as the weighted radial factor. -/
def gaussianRadiusMeasure (n : ℕ) : Measure PositiveRadius :=
  sphereMass n • rawGaussianRadiusMeasure n

lemma measurable_gaussianRadialWeight (n : ℕ) : Measurable (gaussianRadialWeight n) := by
  unfold gaussianRadialWeight
  fun_prop

instance rawGaussianRadiusMeasure_sFinite (n : ℕ) : SFinite (rawGaussianRadiusMeasure n) := by
  unfold rawGaussianRadiusMeasure
  infer_instance

instance gaussianRadiusMeasure_sFinite (n : ℕ) : SFinite (gaussianRadiusMeasure n) := by
  unfold gaussianRadiusMeasure
  infer_instance

/-- Weighting by a target density commutes with any genuine measurable map. -/
private theorem map_withDensity_comp
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (f : α → β) (hf : Measurable f)
    (w : β → ℝ≥0∞) (hw : Measurable w) :
    Measure.map f (μ.withDensity (fun x => w (f x))) =
      (Measure.map f μ).withDensity w := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs]
  symm
  simpa only [Function.comp_def] using
    (setLIntegral_map (μ := μ) hs hw hf)

/-- Reuse the existing inverse-polar vector; its norm is exactly the radius. -/
lemma norm_polarUnitVector (n : ℕ) (p : PolarSpace n) :
    ‖UniformBall.polarUnitVector n p‖ = p.2.1 := by
  have hθ : ‖(p.1 : E n)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.1.property
  simp [UniformBall.polarUnitVector, norm_smul, Real.norm_eq_abs,
    abs_of_pos (show 0 < p.2.1 from p.2.property), hθ]

/-- The actual unnormalized Haar polar formula on the whole Euclidean space.
The missing origin is null in every positive dimension, including dimension one. -/
theorem map_polar_volume (n : ℕ) (hn : 0 < n) :
    Measure.map (UniformBall.polarUnitVector n)
        ((volume : Measure (E n)).toSphere.prod (Measure.volumeIoiPow (n - 1))) =
      (volume : Measure (E n)) := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let e := (homeomorphUnitSphereProd (E n)).toMeasurableEquiv
  have hp : MeasurePreserving e
      ((volume : Measure (E n)).comap Subtype.val)
      ((volume : Measure (E n)).toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    simpa only [e, finrank_euclideanSpace_fin] using!
      (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (E n)))
  calc
    _ = Measure.map
        (Subtype.val ∘ (homeomorphUnitSphereProd (E n)).symm)
        ((volume : Measure (E n)).toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
      congr 1
    _ = Measure.map Subtype.val
        (Measure.map (homeomorphUnitSphereProd (E n)).symm
          ((volume : Measure (E n)).toSphere.prod (Measure.volumeIoiPow (n - 1)))) := by
      rw [Measure.map_map measurable_subtype_coe
        (homeomorphUnitSphereProd (E n)).symm.measurable]
    _ = Measure.map Subtype.val ((volume : Measure (E n)).comap Subtype.val) := by
      have hps : MeasurePreserving e.symm
          ((volume : Measure (E n)).toSphere.prod (Measure.volumeIoiPow (n - 1)))
          ((volume : Measure (E n)).comap Subtype.val) := hp.symm
      change Measure.map Subtype.val (Measure.map e.symm _) = _
      rw [hps.map_eq]
    _ = volume := by
      rw [map_comap_subtype_coe (measurableSet_singleton (0 : E n)).compl,
        restrict_compl_singleton]

/-- Full inverse-polar Gaussian factorization, with the original unnormalized
sphere measure and the actual Gaussian density. No independence is assumed. -/
theorem map_rawGaussianPolarProduct (n : ℕ) (hn : 0 < n) :
    Measure.map (UniformBall.polarUnitVector n)
        ((volume : Measure (E n)).toSphere.prod (rawGaussianRadiusMeasure n)) =
      NumStability.standardGaussianEuclideanMeasure n := by
  unfold rawGaussianRadiusMeasure
  rw [prod_withDensity_right (measurable_gaussianRadialWeight n)]
  have hweight :
      (fun p : PolarSpace n => gaussianRadialWeight n p.2) =
      (fun p : PolarSpace n => ENNReal.ofReal
        (GaussianDensity.density n (UniformBall.polarUnitVector n p))) := by
    funext p
    simp only [gaussianRadialWeight, GaussianDensity.density, GaussianDensity.kernel,
      norm_polarUnitVector]
  rw [hweight]
  have hmap := map_withDensity_comp
    ((volume : Measure (E n)).toSphere.prod (Measure.volumeIoiPow (n - 1)))
    (UniformBall.polarUnitVector n) (UniformBall.measurable_polarUnitVector n)
    (fun x : E n => ENNReal.ofReal (GaussianDensity.density n x))
    (GaussianDensity.continuous_density n).measurable.ennreal_ofReal
  rw [map_polar_volume n hn] at hmap
  exact hmap.trans (GaussianDensity.euclideanGaussian_eq_withDensity n).symm

/-- Normalize direction by precisely compensating in the radial factor. -/
theorem normalized_polar_product_eq_raw (n : ℕ) (hn : 0 < n) :
    (@Spherical.uniformUnitSphereMeasure n).prod (gaussianRadiusMeasure n) =
      (volume : Measure (E n)).toSphere.prod (rawGaussianRadiusMeasure n) := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have h0 : sphereMass n ≠ 0 :=
    Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero (volume : Measure (E n)))
  have htop : sphereMass n ≠ ⊤ := measure_ne_top _ _
  unfold Spherical.uniformUnitSphereMeasure ProbabilityTheory.cond gaussianRadiusMeasure
  rw [Measure.restrict_univ, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  change ((sphereMass n)⁻¹ * sphereMass n) • _ = _
  rw [ENNReal.inv_mul_cancel h0 htop, one_smul]

/-- Full product-law reconstruction with canonical uniform direction. -/
theorem map_gaussianPolarProduct (n : ℕ) (hn : 0 < n) :
    Measure.map (UniformBall.polarUnitVector n)
        ((@Spherical.uniformUnitSphereMeasure n).prod (gaussianRadiusMeasure n)) =
      NumStability.standardGaussianEuclideanMeasure n := by
  rw [normalized_polar_product_eq_raw n hn, map_rawGaussianPolarProduct n hn]

/-- Normalization of the radial law is derived from the actual Gaussian law. -/
theorem gaussianRadiusMeasure_isProbabilityMeasure (n : ℕ) (hn : 0 < n) :
    IsProbabilityMeasure (gaussianRadiusMeasure n) := by
  let : IsProbabilityMeasure (@Spherical.uniformUnitSphereMeasure n) :=
    Spherical.uniformUnitSphereMeasure_isProbabilityMeasure hn
  let : IsProbabilityMeasure (NumStability.standardGaussianEuclideanMeasure n) :=
    GaussianDensity.euclideanGaussian_isProbabilityMeasure n
  have h := congrArg (fun μ : Measure (E n) => μ Set.univ)
    (map_gaussianPolarProduct n hn)
  rw [Measure.map_apply (UniformBall.measurable_polarUnitVector n) MeasurableSet.univ,
    Set.preimage_univ] at h
  rw [show NumStability.standardGaussianEuclideanMeasure n Set.univ = 1 from measure_univ] at h
  rw [← Set.univ_prod_univ, Measure.prod_prod,
    show (@Spherical.uniformUnitSphereMeasure n) Set.univ = 1 from measure_univ,
    one_mul] at h
  exact ⟨h⟩

/-- Real realization of the positive-radius probability law. -/
def realGaussianRadiusMeasure (n : ℕ) : Measure ℝ :=
  (gaussianRadiusMeasure n).map Subtype.val

/-- Absolute continuity comes from the actual radial density, not from a
postulated distribution function or independence assumption. -/
theorem realGaussianRadiusMeasure_absolutelyContinuous (n : ℕ) :
    realGaussianRadiusMeasure n ≪ (volume : Measure ℝ) := by
  have hac : gaussianRadiusMeasure n ≪ (volume : Measure ℝ).comap
      (Subtype.val : PositiveRadius → ℝ) := by
    exact (Measure.smul_absolutelyContinuous (c := sphereMass n)).trans
      ((withDensity_absolutelyContinuous (Measure.volumeIoiPow (n - 1))
        (gaussianRadialWeight n)).trans
          (withDensity_absolutelyContinuous
            ((volume : Measure ℝ).comap (Subtype.val : PositiveRadius → ℝ))
            (fun r : PositiveRadius => ENNReal.ofReal (r.1 ^ (n - 1)))))
  have hmap := (MeasurableEmbedding.subtype_coe measurableSet_Ioi).absolutelyContinuous_map hac
  rw [map_comap_subtype_coe measurableSet_Ioi] at hmap
  exact hmap.trans Measure.restrict_le_self.absolutelyContinuous

/-- No atoms is derived for the real radial law, including its zero endpoint. -/
theorem realGaussianRadiusMeasure_noAtoms (n : ℕ) :
    NullSingletonClass (realGaussianRadiusMeasure n) := by
  exact ⟨fun x => realGaussianRadiusMeasure_absolutelyContinuous n (measure_singleton x)⟩

theorem realGaussianRadiusMeasure_isProbabilityMeasure (n : ℕ) (hn : 0 < n) :
    IsProbabilityMeasure (realGaussianRadiusMeasure n) := by
  let := gaussianRadiusMeasure_isProbabilityMeasure n hn
  unfold realGaussianRadiusMeasure
  exact inferInstance

/-- The actual radius CDF is continuous on all real numbers, with its flat
nonpositive portion retained. -/
theorem continuous_gaussianRadiusCDF (n : ℕ) (hn : 0 < n) :
    Continuous (cdf (realGaussianRadiusMeasure n) : ℝ → ℝ) := by
  let := realGaussianRadiusMeasure_isProbabilityMeasure n hn
  let := realGaussianRadiusMeasure_noAtoms n
  exact NumStability.HDP.Probability.continuous_cdf_of_noAtoms _

/-- Actual full radius-CDF pushforward, not merely its uniform marginals
as a premise. This uses the general continuous-CDF theorem above. -/
theorem map_gaussianRadiusCDF (n : ℕ) (hn : 0 < n) :
    (gaussianRadiusMeasure n).map
      (fun r => cdf (realGaussianRadiusMeasure n) r.1) =
      NumStability.HDP.Probability.GaussianCDFTransform.uniformUnitInterval := by
  let := realGaussianRadiusMeasure_isProbabilityMeasure n hn
  calc
    _ = (realGaussianRadiusMeasure n).map (cdf (realGaussianRadiusMeasure n)) := by
      exact (Measure.map_map
        (continuous_gaussianRadiusCDF n hn).measurable measurable_subtype_coe).symm
    _ = _ := NumStability.HDP.Probability.GaussianCDFTransform.map_cdf_uniform_of_continuous
      _ (continuous_gaussianRadiusCDF n hn)

/-- Joint direction/CDF product identity: the full measure factors, retaining
all angular events and their dependence with the transformed radius. -/
theorem map_gaussianPolarCDF (n : ℕ) (hn : 0 < n) :
    ((@Spherical.uniformUnitSphereMeasure n).prod (gaussianRadiusMeasure n)).map
      (Prod.map id (fun r => cdf (realGaussianRadiusMeasure n) r.1)) =
      (@Spherical.uniformUnitSphereMeasure n).prod
        NumStability.HDP.Probability.GaussianCDFTransform.uniformUnitInterval := by
  have h := Measure.map_prod_map
    (@Spherical.uniformUnitSphereMeasure n) (gaussianRadiusMeasure n) measurable_id
    ((continuous_gaussianRadiusCDF n hn).measurable.comp measurable_subtype_coe)
  simpa only [Function.comp_def, Measure.map_id, map_gaussianRadiusCDF n hn] using h.symm

/-- The radial probability law above is exactly the norm law of the actual
Euclidean Gaussian, rather than an unrelated weighted law. -/
theorem map_norm_gaussian (n : ℕ) (hn : 0 < n) :
    (NumStability.standardGaussianEuclideanMeasure n).map (fun x => ‖x‖) =
      realGaussianRadiusMeasure n := by
  let := Spherical.uniformUnitSphereMeasure_isProbabilityMeasure hn
  rw [← map_gaussianPolarProduct n hn, Measure.map_map measurable_norm
    (UniformBall.measurable_polarUnitVector n)]
  have heq : (fun p : PolarSpace n => ‖UniformBall.polarUnitVector n p‖) =
      (fun p : PolarSpace n => (p.2 : ℝ)) := by
    funext p
    exact norm_polarUnitVector n p
  change Measure.map (fun p : PolarSpace n => ‖UniformBall.polarUnitVector n p‖) _ = _
  rw [heq]
  change Measure.map (Subtype.val ∘ Prod.snd)
    ((@Spherical.uniformUnitSphereMeasure n).prod (gaussianRadiusMeasure n)) = _
  rw [← Measure.map_map measurable_subtype_coe measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul]
  rfl

/-- The actual unnormalized sphere area times the actual Gaussian normalizer. -/
def gaussianRadialCoefficient (n : ℕ) : ℝ :=
  (volume : Measure (E n)).toSphere.real Set.univ * GaussianDensity.normalizingFactor n

/-- Positivity uses the actual sphere area, including the two-point sphere in n=1. -/
theorem gaussianRadialCoefficient_pos (n : ℕ) (hn : 0 < n) :
    0 < gaussianRadialCoefficient n := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have h0 : (volume : Measure (E n)).toSphere Set.univ ≠ 0 :=
    Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero (volume : Measure (E n)))
  have htop : (volume : Measure (E n)).toSphere Set.univ ≠ ⊤ := measure_ne_top _ _
  exact mul_pos (ENNReal.toReal_pos h0 htop) (GaussianDensity.normalizingFactor_pos n)

/-- Evaluate the actual weighted positive-ray law on a finite initial interval.
This calculation reuses the Gaussian density and contains no distribution oracle. -/
private lemma rawGaussianRadiusMeasure_real_Iic (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (rawGaussianRadiusMeasure n).real {r : PositiveRadius | r.1 ≤ R} =
      GaussianDensity.normalizingFactor n * NumStability.GaussianRadial.radialPrimitive (n - 1) R := by
  let s : Set PositiveRadius := {r | r.1 ≤ R}
  let φ : ℝ → ℝ := fun t => GaussianDensity.normalizingFactor n *
    (t ^ (n - 1) * Real.exp (-(t ^ 2) / 2))
  have hs : MeasurableSet s := by
    exact measurableSet_le measurable_subtype_coe measurable_const
  have hp : Measurable (fun r : PositiveRadius => ENNReal.ofReal (r.1 ^ (n - 1))) := by
    fun_prop
  have hφ : Continuous φ := by
    dsimp [φ]
    fun_prop
  have hpoint :
      (fun r : PositiveRadius => ENNReal.ofReal (r.1 ^ (n - 1)) * gaussianRadialWeight n r) =
      (fun r : PositiveRadius => ENNReal.ofReal (φ r.1)) := by
    funext r
    dsimp [gaussianRadialWeight, φ]
    rw [← ENNReal.ofReal_mul (pow_nonneg (show 0 ≤ r.1 from r.property.le) _)]
    congr 1
    ring
  have himage : Subtype.val '' s = Set.Ioc (0 : ℝ) R := by
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r.property, hr⟩
    · intro ht
      exact ⟨⟨t, ht.1⟩, ht.2, rfl⟩
  have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioc 0 R)] φ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    dsimp [φ]
    exact mul_nonneg (GaussianDensity.normalizingFactor_pos n).le
      (mul_nonneg (pow_nonneg ht.1.le _) (Real.exp_pos _).le)
  calc
    (rawGaussianRadiusMeasure n).real s =
        (∫⁻ r in s, gaussianRadialWeight n r ∂Measure.volumeIoiPow (n - 1)).toReal := by
      rw [measureReal_def, rawGaussianRadiusMeasure, withDensity_apply _ hs]
    _ = (∫⁻ r in s, ENNReal.ofReal (φ r.1)
        ∂(volume : Measure ℝ).comap (Subtype.val : PositiveRadius → ℝ)).toReal := by
      rw [Measure.volumeIoiPow, setLIntegral_withDensity_eq_setLIntegral_mul _ hp
        (measurable_gaussianRadialWeight n) hs]
      exact congrArg ENNReal.toReal (setLIntegral_congr_fun hs (fun r _ => congrFun hpoint r))
    _ = (∫⁻ t in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (φ t)).toReal := by
      rw [setLIntegral_subtype measurableSet_Ioi s (fun t : ℝ => ENNReal.ofReal (φ t)), himage]
    _ = ∫ t in Set.Ioc (0 : ℝ) R, φ t :=
      (integral_eq_lintegral_of_nonneg_ae hnn hφ.aestronglyMeasurable.restrict).symm
    _ = GaussianDensity.normalizingFactor n *
        NumStability.GaussianRadial.radialPrimitive (n - 1) R := by
      rw [show φ = fun t : ℝ => GaussianDensity.normalizingFactor n *
        (t ^ (n - 1) * Real.exp (-(t ^ 2) / 2)) from rfl,
        integral_const_mul, ← intervalIntegral.integral_of_le hR]
      rfl

/-- Exact calibration of the actual Gaussian norm CDF and the public analytic primitive.
The zero endpoint is retained; the theorem covers every positive dimension. -/
theorem gaussianRadiusCDF_eq_radialPrimitive (n : ℕ) (hn : 0 < n)
    {R : ℝ} (hR : 0 ≤ R) :
    cdf (realGaussianRadiusMeasure n) R =
      gaussianRadialCoefficient n * NumStability.GaussianRadial.radialPrimitive (n - 1) R := by
  let := realGaussianRadiusMeasure_isProbabilityMeasure n hn
  rw [cdf_eq_real, realGaussianRadiusMeasure,
    map_measureReal_apply measurable_subtype_coe measurableSet_Iic,
    gaussianRadiusMeasure, measureReal_ennreal_smul_apply]
  change (sphereMass n).toReal *
    (rawGaussianRadiusMeasure n).real {r : PositiveRadius | r.1 ≤ R} = _
  rw [rawGaussianRadiusMeasure_real_Iic n hR]
  dsimp [gaussianRadialCoefficient, sphereMass, Measure.real]
  ring

/-- The exact real-radius CDF is the actual Gaussian closed-ball probability. -/
theorem gaussianRadiusCDF_eq_closedBall (n : ℕ) (hn : 0 < n) (R : ℝ) :
    cdf (realGaussianRadiusMeasure n) R =
      (NumStability.standardGaussianEuclideanMeasure n).real (Metric.closedBall 0 R) := by
  let := realGaussianRadiusMeasure_isProbabilityMeasure n hn
  rw [cdf_eq_real, ← map_norm_gaussian n hn,
    map_measureReal_apply measurable_norm measurableSet_Iic]
  congr 1
  ext x
  simp [Metric.mem_closedBall, dist_zero_right]

/-- At radius zero the actual Gaussian CDF is exactly zero, including dimension one. -/
theorem gaussianRadiusCDF_zero (n : ℕ) (hn : 0 < n) :
    cdf (realGaussianRadiusMeasure n) 0 = 0 := by
  rw [gaussianRadiusCDF_eq_radialPrimitive n hn le_rfl]
  simp [NumStability.GaussianRadial.radialPrimitive]

/-- The normalization input needed by the public analytic scale bound is an actual mass bound. -/
theorem gaussianRadial_mass_sqrt_le_one (n : ℕ) (hn : 0 < n) :
    gaussianRadialCoefficient n *
      NumStability.GaussianRadial.radialPrimitive (n - 1) (Real.sqrt (n : ℝ)) ≤ 1 := by
  rw [← gaussianRadiusCDF_eq_radialPrimitive n hn (Real.sqrt_nonneg (n : ℝ))]
  exact cdf_le_one _ _

/-- The same actual mass input in the k+1 spelling of the reusable analytic API. -/
theorem gaussianRadial_mass_predecessor_sqrt_le_one (n : ℕ) (hn : 0 < n) :
    gaussianRadialCoefficient n * NumStability.GaussianRadial.radialPrimitive (n - 1)
      (Real.sqrt (((n - 1 : ℕ) : ℝ) + 1)) ≤ 1 := by
  have hdim : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hn
  rw [hdim]
  exact gaussianRadial_mass_sqrt_le_one n hn

end NumStability.HDP.Vector.GaussianBallRadialTransport
