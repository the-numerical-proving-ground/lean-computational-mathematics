import ComputationalMathematics.HDP.Vector.CoordinateDistributionSubGaussian

/-! Frozen proof-free signature for. -/

noncomputable section

open scoped ENNReal

namespace NumStability.HDP.Contract

set_option linter.style.nameCheck false in
def uniform_coordinate_sub_gaussian_gauge_contract_type : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (n : ℕ) [NeZero n], 2 ≤ n →
      ENNReal.ofReal (c * Real.sqrt ((n : ℝ) / Real.log n)) ≤
          NumStability.HDP.Vector.SubGaussian.PsiTwoNorm
            (NumStability.HDP.Vector.CoordinateDistribution.coordinateDistributionMeasure n)
            (NumStability.HDP.Vector.CoordinateDistribution.coordinateRandomVector n) ∧
        NumStability.HDP.Vector.SubGaussian.PsiTwoNorm
            (NumStability.HDP.Vector.CoordinateDistribution.coordinateDistributionMeasure n)
            (NumStability.HDP.Vector.CoordinateDistribution.coordinateRandomVector n) ≤
          ENNReal.ofReal (C * Real.sqrt ((n : ℝ) / Real.log n))


end NumStability.HDP.Contract
