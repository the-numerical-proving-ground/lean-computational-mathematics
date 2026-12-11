import ComputationalMathematics.HDP.Probability.TailExpectation
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Expectation from a scalar Bernstein upper tail

For an integrable real random variable with a Bernstein upper tail, a positive
variance scale and nonnegative linear scale, the expected value is at most
12 times the square-root and linear logarithmic terms. A quantile comparison
reduces the estimate to the existing affine exponential-tail integral bound.
-/
noncomputable section
open MeasureTheory
namespace NumStability.HDP.Probability.BernsteinTailExpectation

/-- An integrable scalar Bernstein upper tail gives an explicit logarithmic expectation bound. -/
theorem expectation_le_of_bernstein_upper_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hYi : Integrable Y μ) {D v K : ℝ}
    (hD : 1 ≤ D) (hv : 0 < v) (hK : 0 ≤ K)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ Y ω} ≤
      D * Real.exp (-(t ^ 2) / (2 * (v + K * t / 3)))) :
    (∫ ω, Y ω ∂μ) ≤
      12 * (Real.sqrt (v * (1 + Real.log D)) + K * (1 + Real.log D)) := by
  let L : ℝ := 1 + Real.log D
  let A : ℝ := 4 * (Real.sqrt (v * L) + K * L)
  let B : ℝ := 4 * (Real.sqrt v + K)
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hD]
  have hL0 : 0 ≤ L := by linarith
  have hDpos : 0 < D := by linarith
  have hroot : Real.sqrt v ≤ Real.sqrt (v * L) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hB : 0 < B := by dsimp [B]; positivity
  have hAffine : ∀ {t : ℝ}, 0 < t →
      μ.real {ω | A + B * t < Y ω} ≤ 2 * Real.exp (-t) := by
    intro t ht
    let s : ℝ := L + t
    let q : ℝ := 4 * (Real.sqrt (v * s) + K * s)
    have hs : 0 ≤ s := by dsimp [s]; linarith
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have hden : 0 < 2 * (v + K * q / 3) := by positivity
    have hquad : 2 * s * (v + K * q / 3) ≤ q ^ 2 := by
      have ha := Real.sq_sqrt (mul_nonneg hv.le hs)
      have hab := mul_nonneg (Real.sqrt_nonneg (v * s)) (mul_nonneg hK hs)
      have hb := sq_nonneg (K * s)
      dsimp [q]
      nlinarith
    have hratio : s ≤ q ^ 2 / (2 * (v + K * q / 3)) := by
      apply (le_div_iff₀ hden).mpr
      nlinarith [hquad]
    have hcross : v ≤ Real.sqrt (v * L) * Real.sqrt v := by
      have h := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg v)
      nlinarith [Real.sq_sqrt hv.le]
    have hcross_t := mul_le_mul_of_nonneg_right hcross ht.le
    have hroot_t : (Real.sqrt v * t) ^ 2 = v * t ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hv.le]
    have hsqrt : Real.sqrt (v * s) ≤ Real.sqrt (v * L) + Real.sqrt v * t := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      dsimp [s]
      nlinarith [Real.sq_sqrt (mul_nonneg hv.le hL0), hroot_t,
        mul_nonneg hv.le (sq_nonneg t), mul_nonneg hv.le ht.le]
    have hthreshold : q ≤ A + B * t := by
      dsimp [q, s, A, B]
      nlinarith [hsqrt]
    have hsubset : {ω | A + B * t < Y ω} ⊆ {ω | q ≤ Y ω} := by
      intro ω hω
      exact (hthreshold.trans_lt hω).le
    have hm := measureReal_mono (μ := μ) hsubset (by finiteness)
    apply hm.trans
    apply (htail q hq).trans
    calc
      D * Real.exp (-(q ^ 2) / (2 * (v + K * q / 3))) ≤
          D * Real.exp (-s) := by
        apply mul_le_mul_of_nonneg_left _ hDpos.le
        apply Real.exp_le_exp.mpr
        simpa only [neg_div] using neg_le_neg hratio
      _ = Real.exp (Real.log D) * Real.exp (-s) := by rw [Real.exp_log hDpos]
      _ = Real.exp (Real.log D - s) := by rw [Real.exp_sub, Real.exp_neg, div_eq_mul_inv]
      _ ≤ Real.exp (-t) := by
        apply Real.exp_le_exp.mpr
        dsimp [s, L]
        linarith
      _ ≤ 2 * Real.exp (-t) := by nlinarith [Real.exp_pos (-t)]
  have he := expectation_le_add_two_mul_of_exponential_upper_tail hYi hB hAffine
  have hKle : K ≤ K * L := by nlinarith [mul_nonneg hK (sub_nonneg.mpr hL)]
  change (∫ ω, Y ω ∂μ) ≤ 12 * (Real.sqrt (v * L) + K * L)
  calc
    (∫ ω, Y ω ∂μ) ≤ A + 2 * B := he
    _ ≤ 12 * (Real.sqrt (v * L) + K * L) := by
      dsimp [A, B]
      nlinarith [hroot, hKle]

end NumStability.HDP.Probability.BernsteinTailExpectation
