import ComputationalMathematics.Source.RandomVectors.VectorLaws.TransformedUniformLaw.Signature

/-! contract for linear transport of a uniform convex-body law in. -/

noncomputable section

namespace NumStability.HDP.Contract

/-- an invertible linear image of a random
vector uniform on `K` is uniform on the corresponding linearly transformed
copy of `K`. -/
theorem transformed_uniform_law :
    transformed_uniform_law__contract_type := by
  intro n Ω _ μ X K A hX hA
  exact NumStability.HDP.Convex.HasLaw.matrix_mulVec_uniformConvexBodyMeasure hX.2 A hA

set_option linter.style.nameCheck false in
theorem transformed_uniform_law__contract :
    transformed_uniform_law__contract_type :=
  transformed_uniform_law


end NumStability.HDP.Contract
