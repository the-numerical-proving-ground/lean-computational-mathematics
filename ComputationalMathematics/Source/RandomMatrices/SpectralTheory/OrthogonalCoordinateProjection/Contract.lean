import ComputationalMathematics.Analysis.SingularValues.Projections

/-!
# Orthogonal Coordinate Projection specification

Source contract for the isometries and projections obtained by selecting
columns or rows of an orthogonal matrix.
-/

namespace NumStability.HDP.Contract

/-- any submatrix formed from distinct columns of a
real orthogonal matrix is an isometry, while the corresponding statement for
distinct rows gives a projection. -/
theorem orthogonal_coordinate_projection {N k : ℕ}
    (U : Matrix (Fin N) (Fin N) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    (f : Fin k → Fin N) (hf : Function.Injective f) :
    NumStability.IsRealMatrixIsometry (U.submatrix id f) ∧
      NumStability.IsRealMatrixProjection (U.submatrix f id) :=
  ⟨NumStability.selectedColumns_isRealMatrixIsometry U hU f hf,
    NumStability.selectedRows_isRealMatrixProjection U hU f hf⟩

end NumStability.HDP.Contract
