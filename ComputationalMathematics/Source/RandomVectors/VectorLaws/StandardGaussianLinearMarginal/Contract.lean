import ComputationalMathematics.Source.RandomVectors.VectorLaws.StandardGaussianLinearMarginal.Signature
import ComputationalMathematics.HDP.Scalar.SubGaussian

/-! Gaussian law of a fixed linear functional. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NumStability.HDP.Contract

/-- If `X` is a standard Gaussian vector, then its inner product with a fixed
vector `u` is centered Gaussian with variance `‖u‖²`. -/
theorem standard_gaussian_linear_marginal : standard_gaussian_linear_marginal_contract_type := by
  intro n Omega _ mu _ X u hX
  rcases NumStability.HDP.Vector.Gaussian.isStandardNormal_iff_iIndepFun_hasLaw.mp hX with
    ⟨hIndep, hLaw⟩
  have h :=
    NumStability.HDP.Scalar.SubGaussian.independentGaussianWeightedSumLaw
      (fun i => u i) hLaw hIndep
  convert h using 1
  · ext omega
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  · congr 1
    apply NNReal.eq
    simp only [NNReal.coe_mk, NNReal.coe_sum, mul_one]
    change ‖u‖ ^ 2 = ∑ i : Fin n, ((u i ^ 2).toNNReal : ℝ)
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.toNNReal_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]

set_option linter.style.nameCheck false in
theorem standard_gaussian_linear_marginal_contract : standard_gaussian_linear_marginal_contract_type :=
  standard_gaussian_linear_marginal


end NumStability.HDP.Contract
