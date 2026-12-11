import ComputationalMathematics.HDP.Geometry.Grassmannian.ProjectorMatrixDefs
import ComputationalMathematics.HDP.Matrix.Projection.HaarLaw
import Mathlib.Probability.HasLaw

/-!
# Uniform random subspaces

In projection-matrix coordinates, for all `m ≤ n` (including `n = 0`, `m = 0` and `m = n`): a
measurable random rank-`m` subspace `E` has the canonical law, the image of the normalized
Haar measure of the orthogonal group `O(n)` under `Q ↦ Qᵀ P₀ Q` for the projection `P₀` onto
the first `m` coordinates, exactly when it is a uniform random projector, that is, when its
distribution is invariant under conjugation by every fixed orthogonal matrix, tested on all
Borel sets of matrices. No separate existence or uniqueness statement is made.
-/
noncomputable section
universe u
namespace NumStability.HDP.Contract.UniformRandomSubspace
open MeasureTheory ProbabilityTheory
open NumStability.HDP.ProjectorMatrixGrassmannian

/-- The Borel σ-algebra on the Grassmannian of projection matrices. -/
local instance (n m : ℕ) : MeasurableSpace (Grassmannian n m) := grassmannBorel n m

/-- The canonical law of a random rank-`m` projection matrix: the image of the normalized Haar
measure of `O(n)` under `Q ↦ Qᵀ P₀ Q`, where `P₀` projects onto the first `m` coordinates. -/
def canonicalProjectionLaw (n m : ℕ) (hmn : m ≤ n) : Measure (RealMatrix n) :=
  NumStability.HDP.Matrix.Projection.haarProjectionLaw
    (NumStability.EuclideanProjection.firstCoordinates n m hmn)

/-- Every measurable random rank-`m` subspace has the canonical law exactly when its
distribution is invariant under every fixed orthogonal transformation. All ranks, including
zero and full rank, and dimension zero are included. -/
def uniformRandomSubspaceStatement : Prop :=
  ∀ (n m : ℕ) (hmn : m ≤ n) (Ω : Type u) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Ω → Grassmannian n m),
    Measurable E →
      (HasLaw (fun ω => (E ω).val) (canonicalProjectionLaw n m hmn) μ ↔
        UniformRandomProjector n m μ E)

end NumStability.HDP.Contract.UniformRandomSubspace
