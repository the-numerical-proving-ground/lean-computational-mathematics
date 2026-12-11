import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Lieb's trace concavity for real symmetric matrices

For a fixed real symmetric matrix `H`, the map `X ↦ tr exp (H + log X)` is concave on positive
definite real symmetric matrices (positive semidefinite and invertible). Precisely, for positive
definite `X, Y` and `t ∈ [0, 1]`, the mixture `Z = t X + (1 - t) Y` is positive definite, the
spectral logarithms of `X, Y, Z` and the spectral exponentials of `H + log X`, `H + log Y`,
`H + log Z` exist, and every choice of them satisfies
`t tr exp (H + log X) + (1 - t) tr exp (H + log Y) ≤ tr exp (H + log Z)`.
Both endpoints `t = 0, 1` and the trivial dimension `n = 0` are included.
-/

namespace NumStability.HDP.Contract
open NumStability.HDP.Matrix.RealSpectral

/-- Concavity of `X ↦ tr exp (H + log X)` on positive definite real symmetric matrices, with
explicit spectral logarithms and exponentials. -/
def liebTraceConcavityRealStatement : Prop :=
  ∀ (n : ℕ) (H X Y : RealMatrix n),
    RawSymmetric H → RawPSD X → IsUnit X → RawPSD Y → IsUnit Y →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      let Z : RealMatrix n := t • X + (1 - t) • Y
      (RawPSD Z ∧ IsUnit Z) ∧
      (∃ LX LY LZ EX EY EZ : RealMatrix n,
        RawSpectralImage X Real.log LX ∧ RawSpectralImage Y Real.log LY ∧
        RawSpectralImage Z Real.log LZ ∧
        RawSpectralImage (H + LX) Real.exp EX ∧ RawSpectralImage (H + LY) Real.exp EY ∧
        RawSpectralImage (H + LZ) Real.exp EZ) ∧
      (∀ LX LY LZ EX EY EZ : RealMatrix n,
        RawSpectralImage X Real.log LX → RawSpectralImage Y Real.log LY →
        RawSpectralImage Z Real.log LZ →
        RawSpectralImage (H + LX) Real.exp EX → RawSpectralImage (H + LY) Real.exp EY →
        RawSpectralImage (H + LZ) Real.exp EZ →
          t * Matrix.trace EX + (1 - t) * Matrix.trace EY ≤ Matrix.trace EZ)

end NumStability.HDP.Contract
