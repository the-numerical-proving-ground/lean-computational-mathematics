import ComputationalMathematics.Source.ConvexRelaxations.TensorMethods.RankOneTensorCoordinates.Signature

/-! a vector's tensor power is the array of products of
coordinate tuples, possibly with a different vector on each axis, and its
order-two case is the self outer product. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem rank_one_tensor_coordinates : rank_one_tensor_coordinates_contract_type := by
  constructor
  · intro k n u i
    exact NumStability.HDP.Tensor.ofFactors_apply u i
  · constructor
    · intro n k u i
      exact NumStability.HDP.Tensor.power_apply u k i
    · intro n u i
      exact NumStability.HDP.Tensor.power_two_apply u i

set_option linter.style.nameCheck false in
theorem rank_one_tensor_coordinates_contract : rank_one_tensor_coordinates_contract_type :=
  rank_one_tensor_coordinates


end NumStability.HDP.Contract
