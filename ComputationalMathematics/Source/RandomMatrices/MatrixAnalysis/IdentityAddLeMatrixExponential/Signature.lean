import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The bound `I + Z ≼ e^Z` for real symmetric matrices

The scalar inequality `1 + z ≤ e^z` holds for every real `z`. For every real symmetric matrix
`Z`, a spectral exponential `e^Z` exists, and every spectral exponential `E` of `Z` satisfies
`I + Z ≼ E` in the positive semidefinite order. The matrix `Z` may be indefinite or singular.
-/

namespace NumStability.HDP.Contract
open NumStability.HDP.Matrix.RealSpectral

/-- The scalar inequality `1 + z ≤ e^z` on `ℝ` and its spectral form `I + Z ≼ e^Z` for every
real symmetric matrix `Z`. -/
def identityAddLeMatrixExponentialStatement : Prop :=
  (∀ z : ℝ, 1 + z ≤ Real.exp z) ∧
    ∀ (n : ℕ) (Z : RealMatrix n), RawSymmetric Z →
      (∃ E : RealMatrix n, RawSpectralImage Z Real.exp E) ∧
        ∀ E : RealMatrix n, RawSpectralImage Z Real.exp E →
          RawPSD (E - ((1 : RealMatrix n) + Z))

end NumStability.HDP.Contract
