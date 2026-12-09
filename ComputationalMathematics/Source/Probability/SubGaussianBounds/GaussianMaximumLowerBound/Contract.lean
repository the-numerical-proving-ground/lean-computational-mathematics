import ComputationalMathematics.Source.Probability.SubGaussianBounds.GaussianMaximumLowerBound.Signature

/-! Stable wrapper for. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace NumStability.HDP.Contract

open NumStability.HDP.Scalar.GaussianMaxima
open NumStability.HDP.Scalar.LimitTheorems

/-- the expected signed maximum of independent standard
normal variables has sharp order `sqrt (log N)`. -/
theorem gaussian_maximum_lower_bound :
    gaussian_maximum_lower_bound_contract_type := by
  refine ⟨gaussianMaximumLowerConstant, gaussianMaximumLowerConstant_pos, ?_⟩
  intro Ω _ μ _ X N hN hX hLaw hIndep
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hInt : Integrable (prefixMaximum X N) μ := by
    rw [prefixMaximum_eq_finiteMaximum X hN]
    exact integrable_finiteMaximum (fun i =>
      integrable_of_hasLaw_standardNormal (hX i) (hLaw i))
  refine ⟨hInt, ?_⟩
  exact expectation_prefixMaximum_standardNormal_ge_sqrt_log
    hN hX hLaw hIndep

/-- Mechanical receipt that the checked wrapper inhabits the frozen target. -/
theorem gaussian_maximum_lower_bound_contract :
    gaussian_maximum_lower_bound_contract_type :=
  gaussian_maximum_lower_bound

end NumStability.HDP.Contract
