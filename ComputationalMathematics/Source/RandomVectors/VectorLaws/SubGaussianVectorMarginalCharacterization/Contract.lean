import ComputationalMathematics.Source.RandomVectors.VectorLaws.SubGaussianVectorMarginalCharacterization.Signature

/-! sub-Gaussian random vectors and their `ψ₂` norm. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- A finite random vector is sub-Gaussian exactly when all of its scalar
linear marginals are sub-Gaussian, and its vector `ψ₂` norm is their supremum
over Euclidean unit directions. -/
theorem sub_gaussian_vector_marginal_characterization : sub_gaussian_vector_marginal_characterization_contract_type := by
  intro n _ Ω _ μ _ X
  exact ⟨NumStability.HDP.Vector.SubGaussian.isSubGaussian_iff,
    NumStability.HDP.Vector.SubGaussian.psiTwoNorm_eq_iSup⟩

set_option linter.style.nameCheck false in
theorem sub_gaussian_vector_marginal_characterization_contract : sub_gaussian_vector_marginal_characterization_contract_type :=
  sub_gaussian_vector_marginal_characterization


end NumStability.HDP.Contract
