import ComputationalMathematics.HDP.Scalar.SubGaussian.Basic

/-!
# Sub-Gaussian norm bounds as square-exponential moment bounds

For a measurable real random variable `Z` on a probability space and a real `b ≥ 0`,
`‖Z‖_ψ₂ ≤ b` holds exactly when either `b = 0` and `Z = 0` almost surely, or `b > 0` and
`exp (Z² / b²)` is integrable with `𝔼 exp (Z² / b²) ≤ 2`. The bound `b = 0` is treated
separately through almost-sure vanishing.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NumStability.HDP.Scalar.SubGaussian

/-- A finite nonnegative bound on the exact gauge can be read as a
one-point exponential-square estimate at that very bound, with zero
treated separately by almost-sure vanishing. -/
theorem psiTwoNorm_le_ofReal_iff_squareExponential
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) (b : ℝ) (hb : 0 ≤ b) :
    PsiTwoNorm P Z ≤ ENNReal.ofReal b ↔
      (b = 0 → Z =ᵐ[P] (fun _ => 0)) ∧
      (0 < b →
        Integrable (fun ω => Real.exp (Z ω ^ 2 / b ^ 2)) P ∧
        (∫ ω, Real.exp (Z ω ^ 2 / b ^ 2) ∂P) ≤ 2) := by
  change PsiTwoGauge P Z ≤ ENNReal.ofReal b ↔ _
  constructor
  · intro h
    constructor
    · rintro rfl
      have hz : PsiTwoGauge P Z = 0 := by
        simpa using h
      exact (psiTwoGauge_eq_zero_iff_ae_eq_zero hZ).mp hz
    · intro hbpos
      have hadm : PsiTwoAdmissible P Z (ENNReal.ofReal b) := by
        rcases lt_or_eq_of_le h with hlt | heq
        · unfold PsiTwoGauge at hlt
          obtain ⟨s, hs, hsb⟩ := sInf_lt_iff.mp hlt
          exact psiTwoAdmissible_mono hs hsb.le
            ((ENNReal.ofReal_ne_zero_iff).mpr hbpos) ENNReal.ofReal_ne_top
        · have hpos : 0 < PsiTwoGauge P Z := heq ▸ ENNReal.ofReal_pos.mpr hbpos
          have hpoint := psiTwoGauge_squarePoint_of_pos hZ
            (h.trans_lt ENNReal.ofReal_lt_top) hpos
          rw [heq, ENNReal.toReal_ofReal hb] at hpoint
          exact ⟨hZ, (ENNReal.ofReal_ne_zero_iff).mpr hbpos, ENNReal.ofReal_ne_top,
            by simpa only [ENNReal.toReal_ofReal hb] using hpoint.2.2.1,
            by simpa only [ENNReal.toReal_ofReal hb] using hpoint.2.2.2⟩
      exact ⟨by simpa only [ENNReal.toReal_ofReal hb] using hadm.2.2.2.1,
        by simpa only [ENNReal.toReal_ofReal hb] using hadm.2.2.2.2⟩
  · rintro ⟨hzero, hpos⟩
    rcases eq_or_lt_of_le hb with h | h
    · have hz := (psiTwoGauge_eq_zero_iff_ae_eq_zero hZ).mpr (hzero h.symm)
      rw [hz]
      exact zero_le
    · exact psiTwoGauge_le_of_squarePoint (show SubGaussianSquarePoint P Z b from
        ⟨hZ, h, (hpos h).1, (hpos h).2⟩)

end NumStability.HDP.Scalar.SubGaussian
