import ComputationalMathematics.Source.RandomVectors.VectorLaws.GaussianMarginalInnerProductMoment.Signature

/-! contract for. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- for a standard Gaussian vector `X`,
the expectation of `⟨X,u⟩ ⟨X,v⟩` is `⟨u,v⟩`. -/
theorem gaussian_marginal_inner_product_moment : gaussian_marginal_inner_product_moment_contract_type := by
  intro n Ω _ μ _ X u v hX
  exact
    NumStability.HDP.Vector.Gaussian.integral_linearMarginal_mul_linearMarginal_of_isStandardNormal
      hX u v

set_option linter.style.nameCheck false in
theorem gaussian_marginal_inner_product_moment_contract : gaussian_marginal_inner_product_moment_contract_type :=
  gaussian_marginal_inner_product_moment


end NumStability.HDP.Contract
