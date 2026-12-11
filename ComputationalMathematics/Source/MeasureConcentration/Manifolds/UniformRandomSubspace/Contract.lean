import ComputationalMathematics.Source.MeasureConcentration.Manifolds.UniformRandomSubspace.Signature
import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectorCanonicalLaw

/-!
# Uniform random subspaces: proof

Both directions come from `NumStability.HDP.ProjectorMatrixGrassmannian.CanonicalLaw`, for all
ranks including zero and full rank.
-/

noncomputable section
namespace NumStability.HDP.Contract.UniformRandomSubspace
open NumStability.HDP.ProjectorMatrixGrassmannian

/-- The Borel σ-algebra on the Grassmannian of projection matrices. -/
local instance (n m : ℕ) : MeasurableSpace (Grassmannian n m) := grassmannBorel n m

/-- A random subspace has the canonical law if and only if its distribution is invariant on
every Borel event. -/
theorem uniform_random_subspace : uniformRandomSubspaceStatement := by
  intro n m hmn Ω instΩ μ instProb E hE
  constructor
  · intro hLaw
    exact CanonicalLaw.uniformRandomProjector_of_hasLaw_canonical n m hmn μ E hE hLaw
  · intro hUniform
    exact CanonicalLaw.hasLaw_canonical_of_uniformRandomProjector n m hmn μ E hUniform

end NumStability.HDP.Contract.UniformRandomSubspace
