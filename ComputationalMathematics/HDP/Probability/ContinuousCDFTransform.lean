import ComputationalMathematics.HDP.Probability.GaussianCDFTransform

/-!
# Probability-integral transform for continuous distribution functions

A continuous probability CDF transports its entire law to the existing uniform
unit-interval measure. Strict monotonicity is unnecessary: flat intervals and
one-sided support are included. The proof compares probabilities at arbitrary
nearby CDF levels and uses continuity to attain every interior level.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace NumStability.HDP.Probability.GaussianCDFTransform

/-- Every continuous probability CDF transports its complete law to uniform.
Continuity supplies intermediate levels; monotonicity and arbitrary nearby
levels bound the probability of a possibly nontrivial flat level set. -/
theorem map_cdf_uniform_of_continuous (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hc : Continuous (cdf μ : ℝ → ℝ)) :
    μ.map (cdf μ) = uniformUnitInterval := by
  let ν : Measure ℝ := μ.map (cdf μ)
  let : IsProbabilityMeasure ν := inferInstance
  refine Measure.ext_of_Iic _ _ fun t => ?_
  change ν (Iic t) = uniformUnitInterval (Iic t)
  by_cases htneg : t < 0
  · have hpre : (cdf μ) ⁻¹' Iic t = (∅ : Set ℝ) := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      exact not_le_of_gt (htneg.trans_le (cdf_nonneg μ x))
    rw [show ν = μ.map (cdf μ) from rfl, Measure.map_apply hc.measurable measurableSet_Iic,
      hpre, measure_empty, uniformUnitInterval_Iic, min_eq_left (htneg.le.trans zero_le_one)]
    exact (ENNReal.ofReal_eq_zero.mpr htneg.le).symm
  have ht0 : 0 ≤ t := le_of_not_gt htneg
  by_cases ht1 : 1 ≤ t
  · have hpre : (cdf μ) ⁻¹' Iic t = (univ : Set ℝ) := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (cdf_le_one μ x).trans ht1
    rw [show ν = μ.map (cdf μ) from rfl, Measure.map_apply hc.measurable measurableSet_Iic,
      hpre, measure_univ, uniformUnitInterval_Iic, min_eq_right ht1, ENNReal.ofReal_one]
  have htlt : t < 1 := lt_of_not_ge ht1
  have hupper : ν.real (Iic t) ≤ t := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro v htv
    by_cases hv1 : 1 ≤ v
    · exact measureReal_le_one.trans hv1
    obtain ⟨s, hts, hsv⟩ := exists_between htv
    have hs0 : 0 < s := ht0.trans_lt hts
    have hs1 : s < 1 := hsv.trans (lt_of_not_ge hv1)
    obtain ⟨x, hx⟩ := exists_cdf_eq_of_continuous μ hc hs0 hs1
    have hsubset : (cdf μ) ⁻¹' Iic t ⊆ Iic x := by
      intro y hy
      by_contra hnot
      have hxy : x ≤ y := (lt_of_not_ge hnot).le
      have hh : s ≤ t := (hx ▸ monotone_cdf μ hxy).trans hy
      exact (not_le_of_gt hts) hh
    calc
      ν.real (Iic t) = μ.real ((cdf μ) ⁻¹' Iic t) :=
        map_measureReal_apply hc.measurable measurableSet_Iic
      _ ≤ μ.real (Iic x) := measureReal_mono hsubset
      _ = s := (cdf_eq_real μ x).symm.trans hx
      _ ≤ v := hsv.le
  have hlower : t ≤ ν.real (Iic t) := by
    by_cases htz : t = 0
    · rw [htz]
      exact ENNReal.toReal_nonneg
    have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htz)
    obtain ⟨x, hx⟩ := exists_cdf_eq_of_continuous μ hc htpos htlt
    have hsubset : Iic x ⊆ (cdf μ) ⁻¹' Iic t := by
      intro y hy
      exact (monotone_cdf μ hy).trans hx.le
    calc
      t = μ.real (Iic x) := hx.symm.trans (cdf_eq_real μ x)
      _ ≤ μ.real ((cdf μ) ⁻¹' Iic t) := measureReal_mono hsubset
      _ = ν.real (Iic t) :=
        (map_measureReal_apply hc.measurable measurableSet_Iic).symm
  have heq : ν.real (Iic t) = t := le_antisymm hupper hlower
  have hleft : ν (Iic t) = ENNReal.ofReal (ν.real (Iic t)) := by
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [hleft, heq, uniformUnitInterval_Iic, min_eq_left htlt.le]

end NumStability.HDP.Probability.GaussianCDFTransform
