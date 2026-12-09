import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Block
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.TestMatrices.Hilbert.Basic

/-!
# HilbertCholeskyFactor Basic

Canonical destination for material split out of
the related development by wave W09 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

namespace NumStability

open scoped BigOperators

/-- the upper-
triangular Cholesky-factor entry formula, translated to zero-based indices. -/
noncomputable def hilbertInvCholeskyEntry (n : ℕ) (i j : Fin n) : ℝ :=
  hilbertRNat i.val j.val

/-- Matrix form of the relation. -/
noncomputable def hilbertCholeskyFactor (n : ℕ) : RSqMat n :=
  fun i j => hilbertInvCholeskyEntry n i j

end NumStability
