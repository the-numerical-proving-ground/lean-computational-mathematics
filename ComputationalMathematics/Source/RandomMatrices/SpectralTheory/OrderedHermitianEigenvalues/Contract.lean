import ComputationalMathematics.Analysis.Eigenvalues.CourantFischer

/-!
# Ordered Hermitian Eigenvalues specification

Source-correspondence contract for the Courant--Fischer max--min theorem.
-/

namespace NumStability.HDP.Contract

/-- the decreasingly ordered eigenvalues of a
real symmetric matrix have the Courant--Fischer max--min characterization.
The reusable predicate states the maximum and minimum by their attaining and
universal witness properties. -/
theorem ordered_hermitian_eigenvalues {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    Antitone (NumStability.hermitianOrderedEigenvalue hA) ∧
      ∀ i : Fin n, NumStability.IsCourantFischerMaxMin A
        (NumStability.hermitianOrderedEigenvalue hA) i := by
  exact ⟨NumStability.hermitianOrderedEigenvalue_antitone hA,
    fun i => NumStability.hermitian_courantFischer_maxMin A hA i⟩

end NumStability.HDP.Contract
