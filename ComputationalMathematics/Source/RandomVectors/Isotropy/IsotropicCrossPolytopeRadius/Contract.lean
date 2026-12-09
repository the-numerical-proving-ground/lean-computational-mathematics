import ComputationalMathematics.Source.RandomVectors.Isotropy.IsotropicCrossPolytopeRadius.Signature

/-! a linearly scaled `ℓ₁` ball has isotropic normalized
volume. -/

noncomputable section

namespace NumStability.HDP.Contract

theorem isotropic_cross_polytope_radius : isotropic_cross_polytope_radius_contract_type := by
  refine ⟨NumStability.HDP.Vector.L1Ball.isotropicRadius, ?_, ?_⟩
  · intro n hn
    exact NumStability.HDP.Vector.L1Ball.isotropicRadius_linear_bounds hn
  · intro n hn
    exact NumStability.HDP.Vector.L1Ball.uniformMeasure_isIsotropic hn

set_option linter.style.nameCheck false in
theorem isotropic_cross_polytope_radius_contract : isotropic_cross_polytope_radius_contract_type :=
  isotropic_cross_polytope_radius


end NumStability.HDP.Contract
