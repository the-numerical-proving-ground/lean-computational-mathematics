import ComputationalMathematics.Source.RandomVectors.Isotropy.SecondMomentDefinition.Signature

/-! contract for the second-moment matrix definition in. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- the second-moment matrix is `E[XXᵀ]`. -/
theorem second_moment_def :
    second_moment_def__contract_type := by
  intro n Ω _ μ _ X _
  rfl

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen second-moment signature. -/
theorem second_moment_def__contract :
    second_moment_def__contract_type :=
  second_moment_def


end NumStability.HDP.Contract
