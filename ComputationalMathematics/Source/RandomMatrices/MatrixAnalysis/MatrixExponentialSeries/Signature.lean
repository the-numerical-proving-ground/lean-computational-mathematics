import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Matrix.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# The spectral exponential as a matrix power series

Let `X` be a real symmetric `n × n` matrix with orthonormal spectral decomposition `(λ, U)`.
Then the partial sums `∑_{k < N} X^k / k!` converge, as `N → ∞`, to the spectral exponential
`∑ᵢ e^{λᵢ} uᵢ uᵢᵀ`, where `uᵢ` are the columns of `U`. The powers are ordinary matrix powers,
starting with the identity at `k = 0`, and convergence is in the topology of real `n × n`
matrices.
-/

noncomputable section
open scoped BigOperators

namespace NumStability.HDP.Contract
open NumStability.HDP.Matrix.RealSpectral

/-- The exponential power series of `X` converges to the spectral exponential defined by any
orthonormal spectral decomposition of `X`. -/
def matrixExponentialSeriesStatement : Prop :=
  ∀ (n : ℕ) (X : RealMatrix n) (lam : Fin n → ℝ) (U : RealMatrix n),
    RawSpectralData X lam U →
      Filter.Tendsto
        (fun N : ℕ => ∑ k ∈ Finset.range N, (1 / (Nat.factorial k : ℝ)) • X ^ k)
        Filter.atTop (nhds (RawSpectralSum Real.exp lam U))

end NumStability.HDP.Contract
