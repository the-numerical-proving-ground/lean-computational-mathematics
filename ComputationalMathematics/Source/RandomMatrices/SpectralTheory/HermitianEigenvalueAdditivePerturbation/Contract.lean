import ComputationalMathematics.HDP.Matrix.Weyl

/-!
# Hermitian Eigenvalue Additive Perturbation specification
-/

noncomputable section

namespace NumStability.HDP.Contract

/-- Weyl's inequality, here proved by the reusable
theorem whose proof proceeds from the Courant--Fischer max--min
characterization as. -/
theorem hermitian_eigenvalue_additive_perturbation
    {n : ℕ} (S T : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.IsHermitian) (hT : T.IsHermitian) (i : Fin n) :
    (∀ j k : Fin n, j ≤ k →
      NumStability.hermitianOrderedEigenvalue hS k ≤
        NumStability.hermitianOrderedEigenvalue hS j) ∧
    (∀ j k : Fin n, j ≤ k →
      NumStability.hermitianOrderedEigenvalue hT k ≤
        NumStability.hermitianOrderedEigenvalue hT j) ∧
    |NumStability.hermitianOrderedEigenvalue hS i -
        NumStability.hermitianOrderedEigenvalue hT i| ≤
      NumStability.realMatrixOperatorNorm (S - T) := by
  exact ⟨NumStability.hermitianOrderedEigenvalue_antitone hS,
    NumStability.hermitianOrderedEigenvalue_antitone hT,
    NumStability.HDP.Matrix.abs_hermitianOrderedEigenvalue_sub_le_operatorNorm
      S T hS hT i⟩

end NumStability.HDP.Contract
