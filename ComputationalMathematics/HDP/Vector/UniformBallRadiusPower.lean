import ComputationalMathematics.HDP.Probability.GaussianCDFTransform
import ComputationalMathematics.HDP.Vector.UniformBall
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Power roots of the uniform interval and uniform-ball radii

The positive-valued inverse-dimension power transports the complete uniform
interval law to the existing conditional `r^(n-1)` radius measure. The map is
totalized by one outside the positive ray; the literal power agrees almost
everywhere, including the null endpoint zero. All law results cover every
positive dimension, including dimension one.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NumStability.HDP.Vector.UniformBall.RadiusPower

open NumStability.HDP.Probability.GaussianCDFTransform

/-- A positive-valued totalization of the inverse-dimension power. -/
def unitRoot (n : ℕ) (u : ℝ) : PositiveRadius :=
  ⟨if 0 < u then u ^ (n : ℝ)⁻¹ else 1, by
    change (0 : ℝ) < if 0 < u then u ^ (n : ℝ)⁻¹ else 1
    split_ifs with hu
    · exact Real.rpow_pos_of_pos hu _
    · exact one_pos⟩

/-- On the positive ray the totalization agrees with the literal root. -/
lemma unitRoot_coe_of_pos (n : ℕ) {u : ℝ} (hu : 0 < u) :
    (unitRoot n u : ℝ) = u ^ (n : ℝ)⁻¹ := by
  simp [unitRoot, hu]

/-- The totalized root is Borel measurable, including its exceptional branch. -/
lemma measurable_unitRoot (n : ℕ) : Measurable (unitRoot n) := by
  have hp : Measurable (fun u : ℝ => u ^ (n : ℝ)⁻¹) :=
    (Real.continuous_rpow_const (inv_nonneg.mpr (Nat.cast_nonneg n))).measurable
  exact (Measurable.ite (measurableSet_lt measurable_const measurable_id)
    hp measurable_const).subtype_mk

/-- Uniform interval volume has total mass one. -/
lemma uniformUnitInterval_probability : IsProbabilityMeasure uniformUnitInterval := by
  constructor
  simp [uniformUnitInterval, Real.volume_Icc]

/-- Endpoints do not carry mass under the actual uniform interval law. -/
lemma uniformUnitInterval_noAtoms : NullSingletonClass uniformUnitInterval := by
  unfold uniformUnitInterval
  infer_instance

/-- The full uniform law's lower open interval formula. -/
lemma uniformUnitInterval_Iio (t : ℝ) :
    uniformUnitInterval (Iio t) = ENNReal.ofReal (min t 1) := by
  let : NullSingletonClass uniformUnitInterval := uniformUnitInterval_noAtoms
  rw [measure_congr Iio_ae_eq_Iic, uniformUnitInterval_Iic]

/-- Zero is the sole exceptional endpoint within the interval, and it is null. -/
lemma uniformUnitInterval_ae_pos : ∀ᵐ u ∂uniformUnitInterval, 0 < u := by
  let : NullSingletonClass uniformUnitInterval := uniformUnitInterval_noAtoms
  have hs : ∀ᵐ u ∂uniformUnitInterval, u ∈ Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [hs, Measure.ae_ne uniformUnitInterval 0] with u hu hne
  exact lt_of_le_of_ne hu.1 (Ne.symm hne)

/-- Root threshold equivalence on positive inputs; the exponent is exactly 1/n. -/
lemma unitRoot_lt_iff {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 < u)
    (r : PositiveRadius) : unitRoot n u < r ↔ u < r.1 ^ n := by
  change (unitRoot n u : ℝ) < r.1 ↔ _
  rw [unitRoot_coe_of_pos n hu]
  simpa only [Real.rpow_natCast] using
    (Real.rpow_inv_lt_iff_of_pos hu.le r.2.le (Nat.cast_pos.mpr hn))

/-- Normalizing the existing r^(n-1) law on (0,1) gives its exact CDF. -/
lemma unitRadiusMeasure_Iio {n : ℕ} (hn : 0 < n) (r : PositiveRadius) :
    unitRadiusMeasure n (Iio r) = ENNReal.ofReal ((min r.1 1) ^ n) := by
  let b : PositiveRadius := ⟨1, Set.mem_Ioi.mpr one_pos⟩
  let c : PositiveRadius := ⟨min r.1 1, Set.mem_Ioi.mpr (lt_min r.2 one_pos)⟩
  have hinter : Iio b ∩ Iio r = Iio c := by
    ext x
    change ((x : ℝ) < 1 ∧ (x : ℝ) < r.1) ↔ (x : ℝ) < min r.1 1
    rw [lt_min_iff]
    tauto
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn0 : ENNReal.ofReal (n : ℝ) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr hnR)
  have hntop : ENNReal.ofReal (n : ℝ) ≠ ∞ := ENNReal.ofReal_ne_top
  change cond (Measure.volumeIoiPow (n - 1)) (Iio b) (Iio r) = _
  rw [cond_apply measurableSet_Iio, hinter]
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel hn : n - 1 + 1 = n)
  simp only [Measure.volumeIoiPow_apply_Iio, Nat.sub_add_cancel hn]
  dsimp only [b, c]
  simp only [hcast, one_pow]
  change (ENNReal.ofReal (1 / (n : ℝ)))⁻¹ *
    ENNReal.ofReal ((min r.1 1) ^ n / (n : ℝ)) = _
  rw [ENNReal.ofReal_div_of_pos hnR, ENNReal.ofReal_div_of_pos hnR]
  simp only [ENNReal.ofReal_one, one_div, inv_inv]
  calc
    ENNReal.ofReal (n : ℝ) *
        (ENNReal.ofReal ((min r.1 1) ^ n) / ENNReal.ofReal (n : ℝ)) =
        ENNReal.ofReal ((min r.1 1) ^ n) *
          (ENNReal.ofReal (n : ℝ) * (ENNReal.ofReal (n : ℝ))⁻¹) := by
            rw [div_eq_mul_inv]
            ac_rfl
    _ = ENNReal.ofReal ((min r.1 1) ^ n) := by
      rw [ENNReal.mul_inv_cancel hn0 hntop, mul_one]

/-- Every lower interval of the root pushforward has the existing radius mass. -/
lemma map_unitRoot_Iio {n : ℕ} (hn : 0 < n) (r : PositiveRadius) :
    (uniformUnitInterval.map (unitRoot n)) (Iio r) =
      unitRadiusMeasure n (Iio r) := by
  rw [Measure.map_apply (measurable_unitRoot n) measurableSet_Iio]
  have hpre : (unitRoot n) ⁻¹' Iio r =ᵐ[uniformUnitInterval] Iio (r.1 ^ n) := by
    filter_upwards [uniformUnitInterval_ae_pos] with u hu
    exact unitRoot_lt_iff hn hu r
  rw [measure_congr hpre, uniformUnitInterval_Iio, unitRadiusMeasure_Iio hn]
  congr 1
  by_cases hr : r.1 ≤ 1
  · rw [min_eq_left hr, min_eq_left (pow_le_one₀ r.2.le hr)]
  · have hr' : 1 ≤ r.1 := le_of_not_ge hr
    rw [min_eq_right hr', min_eq_right (one_le_pow₀ hr'), one_pow]

/-- Full equality of measures: the actual interval-root law is the existing
unit-ball radius law, for every positive dimension, including dimension one. -/
theorem map_unitRoot_unitRadiusMeasure {n : ℕ} (hn : 0 < n) :
    uniformUnitInterval.map (unitRoot n) = unitRadiusMeasure n := by
  let : IsProbabilityMeasure uniformUnitInterval := uniformUnitInterval_probability
  let : IsProbabilityMeasure (unitRadiusMeasure n) :=
    unitRadiusMeasure_isProbabilityMeasure n
  apply Measure.ext_of_Ico_finite
  · rw [Measure.map_apply (measurable_unitRoot n) MeasurableSet.univ,
      preimage_univ, measure_univ, measure_univ]
  · intro a b hab
    simp only [← Iio_sdiff_Iio]
    rw [measure_sdiff (Iio_subset_Iio hab.le) measurableSet_Iio.nullMeasurableSet
        (measure_ne_top _ _),
      measure_sdiff (Iio_subset_Iio hab.le) measurableSet_Iio.nullMeasurableSet
        (measure_ne_top _ _),
      map_unitRoot_Iio hn b, map_unitRoot_Iio hn a]

/-- The exceptional totalization has exactly the literal value almost everywhere. -/
lemma unitRoot_coe_ae (n : ℕ) :
    (fun u => (unitRoot n u : ℝ)) =ᵐ[uniformUnitInterval]
      (fun u => u ^ (n : ℝ)⁻¹) := by
  filter_upwards [uniformUnitInterval_ae_pos] with u hu
  exact unitRoot_coe_of_pos n hu

end NumStability.HDP.Vector.UniformBall.RadiusPower
