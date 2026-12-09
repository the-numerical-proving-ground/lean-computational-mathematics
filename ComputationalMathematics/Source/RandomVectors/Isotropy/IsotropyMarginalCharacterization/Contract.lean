import ComputationalMathematics.Source.RandomVectors.Isotropy.IsotropyMarginalCharacterization.Signature

/-! contract for. -/

noncomputable section

open MeasureTheory

namespace NumStability.HDP.Contract

/-- isotropy is equivalent to every
one-dimensional marginal having second moment equal to the squared Euclidean
norm of its direction. -/
theorem isotropy_marginal_characterization :
    isotropy_marginal_characterization_contract_type := by
  intro n Ω _ μ _ X hX
  have hProducts : ∀ i j, Integrable (fun ω => X i ω * X j ω) μ := by
    intro i j
    exact (hX i).integrable_mul (hX j)
  simpa [NumStability.HDP.Vector.Isotropy.marginalSecondMoment] using
    NumStability.HDP.Vector.Isotropy.isIsotropic_iff_marginalSecondMoment μ X hProducts

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen signature. -/
theorem isotropy_marginal_characterization_contract :
    isotropy_marginal_characterization_contract_type :=
  isotropy_marginal_characterization


end NumStability.HDP.Contract
