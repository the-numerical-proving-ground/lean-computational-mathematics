import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix

/-!
# Operator norm

Source-correspondence contract for the operator-norm definition and its two
attained maximum forms.
-/

namespace NumStability.HDP.Contract

/-- for a real m by n matrix with nonzero domain dimension,
the subordinate Euclidean operator norm is both the maximum nonzero-vector
ratio and the maximum image norm on the unit sphere. -/
theorem operator_norm_definition {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    NumStability.IsRealMatrixOperatorNorm A
      (NumStability.realMatrixOperatorNorm A) :=
  NumStability.realMatrixOperatorNorm_characterization hn A

end NumStability.HDP.Contract
