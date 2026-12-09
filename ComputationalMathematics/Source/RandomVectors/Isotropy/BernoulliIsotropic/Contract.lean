import ComputationalMathematics.Source.RandomVectors.Isotropy.BernoulliIsotropic.Signature

/-! contract for symmetric Bernoulli isotropy in. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- the symmetric Bernoulli distribution is isotropic. -/
theorem bernoulli_isotropic :
    bernoulli_isotropic__contract_type := by
  intro n Ω _ μ _ X hX
  exact NumStability.HDP.Vector.Bernoulli.isIsotropic_of_isSymmetricBernoulli hX

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen isotropy signature. -/
theorem bernoulli_isotropic__contract :
    bernoulli_isotropic__contract_type :=
  bernoulli_isotropic


end NumStability.HDP.Contract
