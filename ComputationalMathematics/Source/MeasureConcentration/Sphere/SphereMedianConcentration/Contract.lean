import ComputationalMathematics.Source.MeasureConcentration.Sphere.SphereMedianConcentration.Signature
import ComputationalMathematics.HDP.Metric.Sphere.CenteredTail

/-!
# Proof of median concentration on the sphere

The blow-up of sets of at least half the area gives the one-sided deviation bounds
around a median, and the two-sided bound follows by a union bound. The closed tail
bound around the median is converted into a ψ₂ bound, and the mean-centered ψ₂
bound is the general estimate on spheres of radius `√n`.
-/
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
namespace NumStability.HDP.Contract.SphereMedianConcentration
open MeasureTheory ProbabilityTheory
open NumStability.HDP.Metric
open NumStability.HDP.Metric.Sphere
open NumStability.HDP.Metric.LipschitzConstants
open NumStability.HDP.Metric.Concentration
open NumStability.HDP.Scalar.SubGaussian
open scoped NNReal ENNReal

theorem contract : Statement.{u} := by
  obtain ⟨c, hc, hB⟩ := Sphere.Concentration.sqrt_dimension_sphere_blowup
  obtain ⟨Cmean, hCmean, hmean⟩ := CenteredTail.radius_mean_psiTwo_nonnegative
  let Cmed := (4096 * Real.exp 1) * (subGaussianTailThresholdScale 4 2 * (2 / Real.sqrt c))
  have hSpos : 0 < subGaussianTailThresholdScale 4 2 :=
    lt_of_lt_of_le zero_lt_one
      (one_le_subGaussianTailThresholdScale (by norm_num) (by norm_num))
  have hCmed : 0 < Cmed := by dsimp [Cmed]; positivity
  refine ⟨c, Cmed, Cmean, hc, hCmed, hCmean, ?_⟩
  intro n hn Ω _ μ _ X hX hLaw f hf
  have hR := RadialScaling.sqrt_dimension_pos hn
  obtain ⟨hi, hg⟩ := hmean n hn (Real.sqrt n) hR Ω μ X hX hLaw f hf
  have hscale : Cmean * Real.sqrt n * sInf (nonnegativeAdmissible f) / Real.sqrt n =
      Cmean * sInf (nonnegativeAdmissible f) := by field_simp
  rw [hscale] at hg
  refine ⟨hi, hg, ?_⟩
  intro hunit M hMlo hMhi
  have hLip : LipschitzWith 1 f := by
    simpa only [hunit] using! lipschitzWith_sInf_nonnegativeAdmissible f hf
  have hfm := hLip.continuous.measurable
  have hYm := hfm.comp hX
  let σ := sqrtDimensionArea n hn
  have hLawσ : HasLaw X σ μ := hLaw
  let : IsProbabilityMeasure σ := RadialScaling.area_probability hn (Real.sqrt n) hR
  have transfer (A : Set (RadiusSphere (Euclidean n) (Real.sqrt n)))
      (hA : MeasurableSet A) : μ.real {ω | X ω ∈ A} = σ.real A := by
    unfold Measure.real
    rw [← hLawσ.map_eq, Measure.map_apply hX hA]
    rfl
  have hMedian : IsMedian σ f M := by
    constructor
    · have he : (1 / 2 : ENNReal) ≤ σ {x | f x ≤ M} := by
        rw [← hLawσ.map_eq, Measure.map_apply hX (measurableSet_le hfm measurable_const)]
        exact hMlo
      simpa using! ENNReal.toReal_mono (measure_ne_top σ _) he
    · have he : (1 / 2 : ENNReal) ≤ σ {x | M ≤ f x} := by
        rw [← hLawσ.map_eq, Measure.map_apply hX (measurableSet_le measurable_const hfm)]
        exact hMhi
      simpa using! ENNReal.toReal_mono (measure_ne_top σ _) he
  have hBlow : HalfSetBlowup σ c := hB n hn
  have good_of_bad (A : Set Ω) (hA : MeasurableSet A) (B : ℝ)
      (hb : μ.real Aᶜ ≤ B) : 1 - B ≤ μ.real A := by
    have hs := probReal_add_probReal_compl (μ := μ) hA
    linarith
  constructor
  · intro t ht
    refine ⟨?_, ?_, ?_⟩
    · apply good_of_bad _ (measurableSet_le hYm measurable_const)
      simp only [Set.compl_ofPred, not_le]
      have hb := upper_tail_from_half_set hBlow hLip M hMedian.1 t ht
      have he := transfer {x | M + t < f x} (measurableSet_lt measurable_const hfm)
      exact he.trans_le (by simpa only [NNReal.coe_one, one_mul] using hb)
    · apply good_of_bad _ (measurableSet_le measurable_const hYm)
      simp only [Set.compl_ofPred, not_le]
      have hb := lower_tail_from_half_set hBlow hLip M hMedian.2 t ht
      have he := transfer {x | f x < M - t} (measurableSet_lt hfm measurable_const)
      exact he.trans_le (by simpa only [NNReal.coe_one, one_mul] using hb)
    · apply good_of_bad _ (measurableSet_le (continuous_abs.measurable.comp (hYm.sub measurable_const)) measurable_const)
      simp only [Set.compl_ofPred, not_le]
      have hb := median_strict_tail_from_half_set hBlow hLip M hMedian t ht
      have he := transfer {x | t < |f x - M|}
        (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hfm.sub measurable_const)))
      exact he.trans_le (by simpa only [NNReal.coe_one, one_mul] using hb)
  · have hTail : ∀ t : ℝ, 0 ≤ t → σ.real {x | |f x - M| ≥ t} ≤
        4 * Real.exp (-t ^ 2 / (2 / Real.sqrt c) ^ 2) := by
      simpa only [NNReal.coe_one, mul_one] using
        median_closed_tail_from_half_set hc hBlow (by norm_num : (0 : ℝ≥0) < 1) hLip M hMedian
    obtain ⟨K, hK, hKb, hT⟩ := subGaussianTailThreshold_rescale (A := 4) (B := 2)
      (by norm_num) (by norm_num) (div_pos (by norm_num) (Real.sqrt_pos.mpr hc)) hTail
    have hProp : SubGaussianProperty σ (fun x => f x - M) .tail K :=
      ⟨hfm.sub measurable_const, hK, hT⟩
    have hb := psiTwoGauge_le_of_property .tail hK hProp
    rw [psiTwoNorm_comp_hasLaw (f := fun x => f x - M) hX hLawσ (hfm.sub measurable_const)]
    exact hb.trans (ENNReal.ofReal_mono (mul_le_mul_of_nonneg_left hKb (by positivity)))

end NumStability.HDP.Contract.SphereMedianConcentration
