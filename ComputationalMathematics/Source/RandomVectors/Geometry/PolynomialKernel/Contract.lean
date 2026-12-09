import ComputationalMathematics.Source.RandomVectors.Geometry.PolynomialKernel.Signature

/-! the inhomogeneous polynomial kernel is positive
semidefinite. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem polynomial_kernel :
    polynomial_kernel__contract_type := by
  intro n r hr k
  exact NumStability.HDP.Kernel.polynomialKernel_isPositiveSemidefinite r hr.le k

set_option linter.style.nameCheck false in
theorem polynomial_kernel__contract :
    polynomial_kernel__contract_type :=
  polynomial_kernel


end NumStability.HDP.Contract
