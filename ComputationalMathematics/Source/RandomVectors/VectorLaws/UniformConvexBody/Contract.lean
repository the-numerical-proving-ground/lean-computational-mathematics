import ComputationalMathematics.Source.RandomVectors.VectorLaws.UniformConvexBody.Signature

/-! contract for the uniform convex-body law in. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- `X ∼ Unif(K)` means that `K` is a
convex body and `X` has the probability law given by normalized volume on `K`. -/
theorem uniform_convex_law :
    uniform_convex_law__contract_type := by
  intro Ω _ n μ X K
  exact NumStability.HDP.Convex.hasUniformConvexBodyLaw_iff

set_option linter.style.nameCheck false in
theorem uniform_convex_law__contract :
    uniform_convex_law__contract_type :=
  uniform_convex_law


end NumStability.HDP.Contract
