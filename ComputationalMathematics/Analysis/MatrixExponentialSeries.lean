import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Convergence of the real matrix exponential series

The statement uses the usual coordinate topology on finite matrices. A complete
operator-norm algebra is chosen only inside the proof, so the result also
applies when matrix integrals use the coordinate supremum norm.
-/

noncomputable section

open scoped Matrix.Norms.Elementwise

namespace NumStability.Analysis.MatrixExponentialSeries

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The ordinary matrix power series converges to the actual matrix-algebra
exponential, for every finite real matrix, including the empty matrix. -/
theorem hasSum_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    HasSum (fun k : ℕ => (Nat.factorial k : ℝ)⁻¹ • A ^ k)
      (NormedSpace.exp A) :=
  open scoped Matrix.Norms.L2Operator in
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A

end NumStability.Analysis.MatrixExponentialSeries
