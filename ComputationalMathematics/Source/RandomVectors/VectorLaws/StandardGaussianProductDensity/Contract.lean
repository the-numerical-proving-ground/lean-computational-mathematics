import ComputationalMathematics.Source.RandomMatrixModels.OrthogonalInvariance.GaussianQRInvariantLaws.StewartHaar.GaussianQRHaar
import ComputationalMathematics.Source.RandomVectors.VectorLaws.StandardGaussianProductDensity.Signature

/-! contract for. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- the product standard-normal law has the
product density, whose pointwise value is the radial exponential density. -/
theorem standard_gaussian_product_density : standard_gaussian_product_density_contract_type := by
  intro n
  exact ⟨NumStability.standardGaussianVectorMeasure_eq_withDensity_volume n,
    NumStability.HDP.Vector.Gaussian.standardGaussianProductDensity_eq n⟩

set_option linter.style.nameCheck false in
theorem standard_gaussian_product_density_contract : standard_gaussian_product_density_contract_type :=
  standard_gaussian_product_density


end NumStability.HDP.Contract
