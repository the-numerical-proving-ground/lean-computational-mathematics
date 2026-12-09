import ComputationalMathematics.Analysis.SingularValues.CourantFischer

/-!
# Singular-value max--min formula

Source-correspondence contract for the singular-value consequence of the
Courant--Fischer theorem.
-/

namespace NumStability.HDP.Contract

/-- the decreasingly ordered singular values of a real
rectangular matrix have the Courant--Fischer max--min characterization.  The
sequence is the repository's explicit canonical right-Gram singular-value
sequence, rather than an existentially chosen sequence unrelated to the SVD.
The reusable predicate states the maximum and minimum through their attaining
and universal witness properties. -/
theorem singular_value_minmax {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Antitone (NumStability.rectCourantFischerSingularValue A) ∧
      ∀ i : Fin n,
        NumStability.IsSingularValueMaxMin A
          (NumStability.rectCourantFischerSingularValue A) i := by
  exact ⟨NumStability.rectCourantFischerSingularValue_antitone A,
    fun i => NumStability.rect_singularValue_courantFischer_maxMin A i⟩

end NumStability.HDP.Contract
