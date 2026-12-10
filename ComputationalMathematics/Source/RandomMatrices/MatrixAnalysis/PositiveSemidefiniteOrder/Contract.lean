import ComputationalMathematics.Source.RandomMatrices.MatrixAnalysis.PositiveSemidefiniteOrder.Signature
import ComputationalMathematics.HDP.Matrix.RealSpectral.FunctionalCalculus

/-!
# Positive semidefiniteness and matrix order

The symmetric quadratic-form predicate is equivalent to nonnegative listed
eigenvalues. Binary order is stated on symmetric matrices and is exactly
positivity of the difference. Empty dimension and zero eigenvalues are included.
-/

namespace NumStability.HDP.Contract
/-- Spectral characterization of positive semidefiniteness, and the order
relation as positivity of the difference. -/
theorem positive_semidefinite_order : positiveSemidefiniteOrderStatement := by
  constructor
  · exact NumStability.HDP.Matrix.RealSpectral.rawPSD_iff_eigenvalues_nonnegative
  · intro n X Y _hX _hY
    rfl
end NumStability.HDP.Contract
