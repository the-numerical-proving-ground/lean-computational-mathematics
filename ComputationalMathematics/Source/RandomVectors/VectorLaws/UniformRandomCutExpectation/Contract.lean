import ComputationalMathematics.Source.RandomVectors.VectorLaws.UniformRandomCutExpectation.Signature

/-! the uniform random cut is a one-half approximation. -/

namespace NumStability.HDP.Contract

theorem uniform_random_cut_expectation : uniform_random_cut_expectation_contract_type := by
  intro V _ _ G _
  exact ⟨NumStability.HDP.Graph.uniformBoolCutExpectation_eq_half_edges G,
    NumStability.HDP.Graph.half_maxCut_le_uniformBoolCutExpectation G⟩

set_option linter.style.nameCheck false in
theorem uniform_random_cut_expectation_contract : uniform_random_cut_expectation_contract_type :=
  uniform_random_cut_expectation


end NumStability.HDP.Contract
