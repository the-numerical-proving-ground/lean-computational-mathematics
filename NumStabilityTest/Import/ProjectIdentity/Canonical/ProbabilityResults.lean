import ComputationalMathematics.Source.Probability.Sums.BoundedSumHoeffding

/-! Project identity migration: canonical import API regression. -/

#check NumStability.HDP.Contract.bounded_variable_hoeffding_bound
#check NumStability.HDP.Contract.bounded_sum_hoeffding_contract_type

example : NumStability.HDP.Contract.bounded_sum_hoeffding_contract_type := by
  exact @NumStability.HDP.Contract.bounded_variable_hoeffding_bound
