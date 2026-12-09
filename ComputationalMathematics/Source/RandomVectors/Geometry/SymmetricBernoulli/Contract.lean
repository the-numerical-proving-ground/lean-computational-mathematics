import ComputationalMathematics.Source.RandomVectors.Geometry.SymmetricBernoulli.Signature

/-! contract for the symmetric Bernoulli vector definition in. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- a symmetric Bernoulli vector has independent
coordinates, each with the symmetric two-point Bernoulli law. -/
theorem symmetric_bernoulli :
    symmetric_bernoulli__contract_type := by
  intro n Ω _ μ _ X
  exact ⟨Iff.rfl,
    NumStability.HDP.Vector.Bernoulli.isSymmetricBernoulli_iff_hasUniformDiscreteCubeLaw⟩

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen definition signature. -/
theorem symmetric_bernoulli__contract :
    symmetric_bernoulli__contract_type :=
  symmetric_bernoulli


end NumStability.HDP.Contract
