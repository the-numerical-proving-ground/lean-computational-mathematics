import ComputationalMathematics.Geometry.Manifold.Sphere.Stereographic.ChangeOfVariables
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Stereographic area from radial Haar cones

The Gram-density chart measure equals actual Haar-to-sphere measure. Equality is first proved on Borel events; arbitrary-subset evaluations follow from measure equality and the actual measurable embedding. Positive tangent dimension is retained for ray nullity.
-/

noncomputable section

namespace NumStability.Geometry.Sphere.Stereographic

open MeasureTheory Module Set Metric
open scoped InnerProductSpace ENNReal Pointwise
open NumStability.Geometry.Sphere.Stereographic
open NumStability.Geometry.Sphere.Stereographic.Radial
open NumStability.Geometry.Sphere.Stereographic.Radial
open NumStability.Geometry.Sphere.Stereographic.Radial
open NumStability.Geometry.Sphere.Stereographic.Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (p : E)
/-- The Borel σ-algebra on the orthogonal complement of the line spanned by `p`. -/
local instance chartAreaPerpMeasurableSpace : MeasurableSpace (ℝ ∙ p)ᗮ := borel (ℝ ∙ p)ᗮ
local instance chartAreaPerpBorelSpace : BorelSpace (ℝ ∙ p)ᗮ := ⟨rfl⟩
/-- The Borel σ-algebra on the radial coordinates `RadialCoordinates p`. -/
local instance chartAreaRadialMeasurableSpace : MeasurableSpace (RadialCoordinates p) := borel (RadialCoordinates p)
local instance chartAreaRadialBorelSpace : BorelSpace (RadialCoordinates p) := ⟨rfl⟩
local instance chartAreaPerpSigmaFinite : SigmaFinite (perpendicularVolume p) := by
  dsimp only [perpendicularVolume]
  infer_instance

/-- The chart map has the stronger embedding property needed for any later
all-subset outer-preimage formula. -/
theorem sphere_chart_measurableEmbedding {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [_finiteDimensionalE : FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (p : E) (hp : ‖p‖ = 1) :
    MeasurableEmbedding (stereoInvFun hp) := by
  change MeasurableEmbedding (stereographic hp).symm
  exact (isOpenEmbedding_stereographic_symm hp).measurableEmbedding

/-- Reuses the existing exact positive-radius Haar-power calibration. -/
theorem radial_power_mass (k : ℕ) :
    (∫⁻ rho in Ioo (0 : ℝ) 1, ENNReal.ofReal (rho ^ k)) =
      ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ)) := by
  have h := Measure.volumeIoiPow_apply_Iio k (⟨1, by norm_num⟩ : Ioi (0 : ℝ))
  rw [Measure.volumeIoiPow, withDensity_apply _ measurableSet_Iio,
    setLIntegral_subtype measurableSet_Ioi _ (fun rho : ℝ => ENNReal.ofReal (rho ^ k)),
    image_subtype_val_Ioi_Iio] at h
  simpa only [one_pow, Nat.cast_add, Nat.cast_one] using h

theorem radial_mass_dimension_cancel (k : ℕ) :
    ((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ)) = 1 := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.succ_pos k),
    ENNReal.ofReal_one, ENNReal.ofReal_natCast, one_div]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- COV applied to an arbitrary measurable subset of the actual positive
coordinate domain. This is a consequence of ordinary ambient COV. -/
theorem radial_image_volume {k : ℕ} (hp : ‖p‖ = 1)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ E)
    (T : Set (RadialCoordinates p)) (hT : MeasurableSet T)
    (hpos : T ⊆ {z | 0 < z.fst}) :
    (volume : Measure E) (radialStereo p '' T) =
      ∫⁻ z in T, ENNReal.ofReal (|z.fst| ^ k * chartDensity k z.snd) ∂radialL2Measure p := by
  let J := ambientCoordinateEquiv p b c
  let S := J.symm ⁻¹' T
  have hS : MeasurableSet S := hT.preimage J.symm.continuous.measurable
  have hinj : Set.InjOn (coordinateRadialMap p b c) S := by
    intro x hx y hy he
    apply J.symm.injective
    exact radialStereo_injOn_positive p hp (hpos hx) (hpos hy) he
  have himg : coordinateRadialMap p b c '' S = radialStereo p '' T := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨J.symm x, hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨J z, ?_, ?_⟩
      · change J.symm (J z) ∈ T
        rw [LinearIsometryEquiv.symm_apply_apply]
        exact hz
      · change radialStereo p (J.symm (J z)) = radialStereo p z
        rw [LinearIsometryEquiv.symm_apply_apply]
  have hc := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure E) (f := coordinateRadialMap p b c)
    (f' := coordinateDifferential p b c) hS
    (fun x hx => (hasFDerivAt_coordinateRadialMap p b c x).hasFDerivWithinAt) hinj
    (fun _ => (1 : ℝ≥0∞))
  simp only [lintegral_one, Measure.restrict_apply_univ, mul_one] at hc
  rw [himg] at hc
  simp_rw [abs_det_coordinateDifferential p hp b c] at hc
  have hW : Measurable (fun z : RadialCoordinates p =>
      ENNReal.ofReal (|z.fst| ^ k * chartDensity k z.snd)) := by
    have hF : Continuous (fun z : RadialCoordinates p => |z.fst| ^ k) :=
      (WithLp.fstL 2 ℝ ℝ (ℝ ∙ p)ᗮ).continuous.abs.pow k
    have hD : Continuous (fun z : RadialCoordinates p => chartDensity k z.snd) :=
      (chartDensity_continuous k).comp (WithLp.sndL 2 ℝ ℝ (ℝ ∙ p)ᗮ).continuous
    exact (hF.mul hD).measurable.ennreal_ofReal
  calc
    _ = ∫⁻ x in S, ENNReal.ofReal
        (|(J.symm x).fst| ^ k * chartDensity k (J.symm x).snd) := hc
    _ = _ := by
      rw [← map_ambientCoordinateEquiv p b c]
      change (∫⁻ x in S, ENNReal.ofReal
        (|(J.symm x).fst| ^ k * chartDensity k (J.symm x).snd)
          ∂Measure.map J (radialL2Measure p)) = _
      calc
        _ = ∫⁻ z in J ⁻¹' S, ENNReal.ofReal
            (|(J.symm (J z)).fst| ^ k * chartDensity k (J.symm (J z)).snd)
              ∂radialL2Measure p :=
          setLIntegral_map (μ := radialL2Measure p) (g := J)
            (f := fun x : E => ENNReal.ofReal
              (|(J.symm x).fst| ^ k * chartDensity k (J.symm x).snd))
            hS (hW.comp J.symm.continuous.measurable) J.continuous.measurable
        _ = _ := by
          have hpre : J ⁻¹' S = T := by
            ext z
            change J.symm (J z) ∈ T ↔ z ∈ T
            rw [LinearIsometryEquiv.symm_apply_apply]
          rw [hpre]
          apply setLIntegral_congr_fun hT
          intro z hz
          dsimp only
          rw [LinearIsometryEquiv.symm_apply_apply]

theorem coneDomain_measurable (hp : ‖p‖ = 1)
    (A : Set (sphere (0 : E) 1)) (hA : MeasurableSet A) :
    MeasurableSet (coneDomain p hp A) := by
  exact ((WithLp.fstL 2 ℝ ℝ (ℝ ∙ p)ᗮ).continuous.measurable measurableSet_Ioo).inter
    (((sphere_chart_measurableEmbedding p hp).measurable.comp
      (WithLp.sndL 2 ℝ ℝ (ℝ ∙ p)ᗮ).continuous.measurable) hA)

set_option backward.isDefEq.respectTransparency false in
/-- Tonelli on the actual product measure, followed by the checked radius
calibration. Measurability is required only for this measure calculation. -/
theorem cone_jacobian_integral (k : ℕ) (hp : ‖p‖ = 1)
    (A : Set (sphere (0 : E) 1)) (hA : MeasurableSet A) :
    (∫⁻ z in coneDomain p hp A,
      ENNReal.ofReal (|z.fst| ^ k * chartDensity k z.snd) ∂radialL2Measure p) =
      ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ)) *
        ∫⁻ w in (stereoInvFun hp) ⁻¹' A,
          ENNReal.ofReal (chartDensity k w) ∂perpendicularVolume p := by
  have hpre : MeasurableSet ((stereoInvFun hp) ⁻¹' A) :=
    (sphere_chart_measurableEmbedding p hp).measurable hA
  have hprod : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ ((stereoInvFun hp) ⁻¹' A)) :=
    measurableSet_Ioo.prod hpre
  have hq : Measurable (fun w : (ℝ ∙ p)ᗮ => ENNReal.ofReal (chartDensity k w)) :=
    (chartDensity_continuous k).measurable.ennreal_ofReal
  have hpow : Measurable (fun rho : ℝ => ENNReal.ofReal (rho ^ k)) := by fun_prop
  have hW : Measurable (fun z : RadialCoordinates p =>
      ENNReal.ofReal (|z.fst| ^ k * chartDensity k z.snd)) := by
    have hF : Continuous (fun z : RadialCoordinates p => |z.fst| ^ k) :=
      (WithLp.fstL 2 ℝ ℝ (ℝ ∙ p)ᗮ).continuous.abs.pow k
    have hD : Continuous (fun z : RadialCoordinates p => chartDensity k z.snd) :=
      (chartDensity_continuous k).comp (WithLp.sndL 2 ℝ ℝ (ℝ ∙ p)ᗮ).continuous
    exact (hF.mul hD).measurable.ennreal_ofReal
  have ht : Measurable (WithLp.toLp 2 : ℝ × (ℝ ∙ p)ᗮ → RadialCoordinates p) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (ℝ ∙ p)ᗮ).symm.continuous.measurable
  rw [radialL2Measure, setLIntegral_map (coneDomain_measurable p hp A hA) hW ht]
  change (∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ ((stereoInvFun hp) ⁻¹' A),
    ENNReal.ofReal (|z.1| ^ k * chartDensity k z.2)
      ∂(volume : Measure ℝ).prod (perpendicularVolume p)) = _
  calc
    _ = ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ ((stereoInvFun hp) ⁻¹' A),
        ENNReal.ofReal (z.1 ^ k) * ENNReal.ofReal (chartDensity k z.2)
          ∂(volume : Measure ℝ).prod (perpendicularVolume p) := by
      apply setLIntegral_congr_fun hprod
      intro z hz
      dsimp only
      rw [abs_of_pos hz.1.1, ENNReal.ofReal_mul (pow_nonneg hz.1.1.le k)]
    _ = ∫⁻ rho in Ioo (0 : ℝ) 1, ∫⁻ w in (stereoInvFun hp) ⁻¹' A,
        ENNReal.ofReal (rho ^ k) * ENNReal.ofReal (chartDensity k w)
          ∂perpendicularVolume p := by
      apply setLIntegral_prod
      exact ((hpow.comp measurable_fst).mul (hq.comp measurable_snd)).aemeasurable
    _ = _ := by
      simp_rw [lintegral_const_mul _ hq]
      rw [lintegral_mul_const _ hpow, radial_power_mass]

/-- This outer-volume equality holds for every subset A because it uses
actual ambient nullity, not an illegitimate measurable-map outer formula. -/
theorem fullCone_volume_eq_punctured (hp : ‖p‖ = 1)
    (hdim : 2 ≤ finrank ℝ E) (A : Set (sphere (0 : E) 1)) :
    (volume : Measure E) (Ioo (0 : ℝ) 1 • (Subtype.val '' A)) =
      (volume : Measure E) (Ioo (0 : ℝ) 1 • (Subtype.val '' (A \ {northPole p hp}))) := by
  apply measure_congr
  filter_upwards [(measure_eq_zero_iff_ae_notMem).mp
    (nonnegativePoleRay_null (volume : Measure E) p hp hdim)] with x hx
  constructor
  · intro h
    rcases fullCone_subset_puncturedCone_union_ray p hp A h with h | h
    · exact h
    · exact False.elim (hx h)
  · rintro ⟨rho, hrho, y, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨rho, hrho, (u : E), ⟨u, hu.1, rfl⟩, rfl⟩

/-- Derived Borel-event cone volume, with its genuine exact radial factor. -/
theorem fullCone_volume_formula {k : ℕ} (hp : ‖p‖ = 1)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ E) (hk : 1 ≤ k)
    (A : Set (sphere (0 : E) 1)) (hA : MeasurableSet A) :
    (volume : Measure E) (Ioo (0 : ℝ) 1 • (Subtype.val '' A)) =
      ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ)) *
        ∫⁻ w in (stereoInvFun hp) ⁻¹' A,
          ENNReal.ofReal (chartDensity k w) ∂perpendicularVolume p := by
  have hc : finrank ℝ E = k + 1 := by
    simpa only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin, Nat.add_comm 1 k]
      using Module.finrank_eq_card_basis c.toBasis
  have hdim : 2 ≤ finrank ℝ E := by omega
  rw [fullCone_volume_eq_punctured p hp hdim A,
    ← radialStereo_image_coneDomain p hp A]
  rw [radial_image_volume p hp b c (coneDomain p hp A)
    (coneDomain_measurable p hp A hA) (fun z hz => hz.1.1)]
  exact cone_jacobian_integral p k hp A hA

/-- The explicit measure defined from the ACTUAL inverse-chart Gram density. -/
def chartArea (k : ℕ) (hp : ‖p‖ = 1) : Measure (sphere (0 : E) 1) :=
  Measure.map (stereoInvFun hp)
    ((perpendicularVolume p).withDensity (fun w => ENNReal.ofReal (chartDensity k w)))

/-- Equality of Borel measures is derived FIRST, using Borel-event COV,
Tonelli, exact radial mass and the pinned cone definition of toSphere. -/
theorem chartArea_eq_toSphere {k : ℕ} (hp : ‖p‖ = 1)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ E) (hk : 1 ≤ k) :
    chartArea p k hp = (volume : Measure E).toSphere := by
  have hc : finrank ℝ E = k + 1 := by
    simpa only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin, Nat.add_comm 1 k]
      using Module.finrank_eq_card_basis c.toBasis
  ext A hA
  rw [chartArea, Measure.map_apply (sphere_chart_measurableEmbedding p hp).measurable hA,
    withDensity_apply _ ((sphere_chart_measurableEmbedding p hp).measurable hA),
    Measure.toSphere_apply' _ hA, fullCone_volume_formula p hp b c hk A hA, hc]
  rw [← mul_assoc, radial_mass_dimension_cancel, one_mul]

/-- After measure equality, canonical outer evaluation agrees on ALL subsets. -/
theorem chartArea_apply_all {k : ℕ} (hp : ‖p‖ = 1)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ E) (hk : 1 ≤ k)
    (A : Set (sphere (0 : E) 1)) :
    chartArea p k hp A = (volume : Measure E).toSphere A := by
  exact congrArg (fun mu : Measure (sphere (0 : E) 1) => mu A)
    (chartArea_eq_toSphere p hp b c hk)

/-- The stronger all-subset preimage formula is justified by the proved
MEASURABLE EMBEDDING, not by a merely measurable map. -/
theorem chart_outer_preimage_all {k : ℕ} (hp : ‖p‖ = 1)
    (b : OrthonormalBasis (Fin k) ℝ (ℝ ∙ p)ᗮ)
    (c : OrthonormalBasis (Unit ⊕ Fin k) ℝ E) (hk : 1 ≤ k)
    (A : Set (sphere (0 : E) 1)) :
    (perpendicularVolume p).withDensity
      (fun w => ENNReal.ofReal (chartDensity k w)) ((stereoInvFun hp) ⁻¹' A) =
        (volume : Measure E).toSphere A := by
  rw [← (sphere_chart_measurableEmbedding p hp).map_apply]
  exact chartArea_apply_all p hp b c hk A

end NumStability.Geometry.Sphere.Stereographic
