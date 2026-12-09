import ComputationalMathematics.Source.RandomVectors.Isotropy.IsotropicConvexBody.Signature

/-! contract for the isotropic convex-body definition in. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- a convex body is called isotropic when its
normalized-volume coordinate law is centered and isotropic. -/
theorem isotropic_body_def :
    isotropic_body_def__contract_type := by
  intro n K
  exact NumStability.HDP.Convex.isIsotropicConvexBody_iff

set_option linter.style.nameCheck false in
theorem isotropic_body_def__contract :
    isotropic_body_def__contract_type :=
  isotropic_body_def


end NumStability.HDP.Contract
