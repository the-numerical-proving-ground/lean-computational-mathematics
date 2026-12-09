import ComputationalMathematics.Source.RandomVectors.VectorLaws.FiniteSubGaussianCoordinates.Signature

/-! finite sub-Gaussian coordinates. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- Any finite random vector with sub-Gaussian coordinates is sub-Gaussian,
without an independence assumption. -/
theorem finite_sub_gaussian_coordinates : finite_sub_gaussian_coordinates_contract_type := by
  intro Ω _ n _ μ _ X hSub
  exact NumStability.HDP.Vector.SubGaussian.coordinates_vectorSubGaussian hSub

set_option linter.style.nameCheck false in
theorem finite_sub_gaussian_coordinates_contract : finite_sub_gaussian_coordinates_contract_type :=
  finite_sub_gaussian_coordinates


end NumStability.HDP.Contract
