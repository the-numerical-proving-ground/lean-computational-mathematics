import ComputationalMathematics.Source.Probability.SubGaussianBounds.HoeffdingFromSubGaussianBounds.Signature
import ComputationalMathematics.Source.Probability.Sums.BoundedSumHoeffding.Contract
import ComputationalMathematics.HDP.Scalar.BoundedHoeffdingFromSubGaussian

/-! Stable wrapper for. -/

noncomputable section

open MeasureTheory
open ProbabilityTheory
open scoped BigOperators

namespace NumStability.HDP.Contract

/--  in the literal no-prefactor form of. The
separate `BoundedHoeffdingFromSubGaussian` module records the immediate
two-sided deduction; it necessarily retains a leading `2`,
so this checked source wrapper reuses the already established theorem. -/
theorem hoeffding_from_sub_gaussian_bounds :
    hoeffding_from_sub_gaussian_bounds_contract_type := by
  refine ⟨2, by norm_num, ?_⟩
  intro ι Ω _ _ μ _ X m M t hX hIndep hbound ht
  convert bounded_sum_hoeffding_source hX hIndep hbound ht using 1 <;> ring

/-- Mechanical receipt that the checked wrapper inhabits the frozen target. -/
theorem hoeffding_from_sub_gaussian_bounds_contract :
    hoeffding_from_sub_gaussian_bounds_contract_type :=
  hoeffding_from_sub_gaussian_bounds

end NumStability.HDP.Contract
