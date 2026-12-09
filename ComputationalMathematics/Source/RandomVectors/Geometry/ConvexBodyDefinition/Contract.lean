import ComputationalMathematics.Source.RandomVectors.Geometry.ConvexBodyDefinition.Signature

/-! contract for the convex-body definition in. -/

namespace NumStability.HDP.Contract

/-- a convex body in `ℝⁿ` is a bounded
convex set with nonempty interior. -/
theorem convex_body_def :
    convex_body_def__contract_type := by
  intro n K
  exact NumStability.HDP.Convex.isConvexBody_iff

set_option linter.style.nameCheck false in
theorem convex_body_def__contract :
    convex_body_def__contract_type :=
  convex_body_def


end NumStability.HDP.Contract
