import ComputationalMathematics.Source.RandomVectors.Isotropy.IsotropicAtomicSupportLowerBound.Signature

/-! bounded `ψ₂` norm forces exponential support size. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- An isotropic random vector with a fixed vector `ψ₂` bound and exact
finite support has exponentially many support points in high dimension. -/
theorem isotropic_atomic_support_lower_bound : isotropic_atomic_support_lower_bound_contract_type := by
  intro K hK
  rcases NumStability.HDP.Vector.FiniteSupport.exists_exponential_support_lower_bound K hK with
    ⟨c, hc, hbound⟩
  refine ⟨c, 2 * K ^ 2 * Real.log 2, hc, by positivity, ?_⟩
  intro N n hN p hp x _hinjective _hpositive hlarge hIso hPsi
  exact hbound hN p hp x hlarge hIso hPsi

set_option linter.style.nameCheck false in
theorem isotropic_atomic_support_lower_bound_contract : isotropic_atomic_support_lower_bound_contract_type :=
  isotropic_atomic_support_lower_bound


end NumStability.HDP.Contract
