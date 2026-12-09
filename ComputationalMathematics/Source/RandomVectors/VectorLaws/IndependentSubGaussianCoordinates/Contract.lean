import ComputationalMathematics.Source.RandomVectors.VectorLaws.IndependentSubGaussianCoordinates.Signature

/-! independent centered sub-Gaussian coordinates. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- Independent mean-zero sub-Gaussian coordinates form a sub-Gaussian vector,
whose vector `ψ₂` norm is controlled by the largest coordinate norm. -/
theorem independent_sub_gaussian_coordinates : independent_sub_gaussian_coordinates_contract_type :=
  NumStability.HDP.Vector.SubGaussian.independentCenteredCoordinates_vectorSubGaussian

set_option linter.style.nameCheck false in
theorem independent_sub_gaussian_coordinates_contract : independent_sub_gaussian_coordinates_contract_type :=
  independent_sub_gaussian_coordinates


end NumStability.HDP.Contract
