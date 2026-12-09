import ComputationalMathematics.Source.RandomVectors.Geometry.PrincipalDirections.Signature

/-! contract for ordered principal directions in. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- principal directions are unit
eigenvectors indexed by decreasing eigenvalue rank. -/
theorem pca_directions :
    pca_directions__contract_type := by
  intro n Ω _ μ _ X hX
  constructor
  · exact
      NumStability.HDP.Vector.PrincipalComponents.secondMomentPrincipalEigenvalue_antitone μ X hX
  · intro i
    exact ⟨
      NumStability.HDP.Vector.PrincipalComponents.secondMomentMatrix_mulVec_principalDirection
        μ X hX i,
      NumStability.HDP.Vector.PrincipalComponents.norm_secondMomentPrincipalDirection
        μ X hX i⟩

set_option linter.style.nameCheck false in
/-- The implementation inhabits the frozen principal-direction signature. -/
theorem pca_directions__contract :
    pca_directions__contract_type :=
  pca_directions


end NumStability.HDP.Contract
