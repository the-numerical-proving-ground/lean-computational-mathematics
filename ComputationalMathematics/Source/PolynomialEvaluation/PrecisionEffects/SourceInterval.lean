import ComputationalMathematics.Source.PolynomialEvaluation.PrecisionEffects.HornerEvaluation

/-!
# IEEE double finite-normal range

A sufficient magnitude bound for the finite-normal range of IEEE double.
-/

namespace NumStability

/-- A real with magnitude between one and one thousand lies in the IEEE double finite-normal range. -/
theorem ieeeDouble_finiteNormalRange_of_abs_between_one_thousand
    {z : ℝ} (hzlo : (1 : ℝ) ≤ |z|) (hzhi : |z| ≤ 1000) :
    FloatingPointFormat.ieeeDoubleFormat.finiteNormalRange z := by
  constructor
  · have hmin : FloatingPointFormat.ieeeDoubleFormat.minNormalMagnitude ≤
        (1 : ℝ) := by
      norm_num [FloatingPointFormat.minNormalMagnitude,
        FloatingPointFormat.ieeeDoubleFormat, FloatingPointFormat.betaR]
      exact inv_le_one_of_one_le₀
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    exact le_trans hmin hzlo
  · have hmax : (1000 : ℝ) ≤
        FloatingPointFormat.ieeeDoubleFormat.maxFiniteMagnitude := by
      norm_num [FloatingPointFormat.maxFiniteMagnitude,
        FloatingPointFormat.ieeeDoubleFormat, FloatingPointFormat.betaR]
      have hpow : (2000 : ℝ) ≤ 2 ^ 1024 := by
        have h11 : (2000 : ℝ) ≤ 2 ^ 11 := by norm_num
        have hmono : (2 : ℝ) ^ 11 ≤ 2 ^ 1024 :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
        exact le_trans h11 hmono
      have hfrac :
          (1 : ℝ) / 2 ≤
            (9007199254740991 : ℝ) / 9007199254740992 := by
        norm_num
      have hprod :
          (2000 : ℝ) * ((1 : ℝ) / 2) ≤
            2 ^ 1024 *
              ((9007199254740991 : ℝ) / 9007199254740992) :=
        mul_le_mul hpow hfrac (by norm_num) (by positivity)
      norm_num at hprod
      exact hprod
    exact le_trans hzhi hmax

end NumStability
