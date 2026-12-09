import ComputationalMathematics.Algorithms.LinearSystems.LeastSquares.AugmentedSystem
import ComputationalMathematics.Algorithms.LinearSystems.LeastSquares.Basic
import ComputationalMathematics.Algorithms.LinearSystems.LeastSquares.NormalEquations
import ComputationalMathematics.Algorithms.LinearSystems.LeastSquares.RankGeometry
import ComputationalMathematics.Algorithms.LinearSystems.LeastSquares.Refinement
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.Perturbation.LeastSquares.Basic
import ComputationalMathematics.Source.LeastSquares.BackwardError.QR.QRSolve

namespace NumStability

open scoped BigOperators

/-!
# Algorithms


-/

/-- The updated solution component is therefore an exact least-squares
minimizer for the original data. -/
theorem AugmentedRefinementStep.updated_isLeastSquaresMinimizer
    {m n : ℕ} {A : Fin m → Fin n → ℝ} {b : Fin m → ℝ}
    {r dr rNext : Fin m → ℝ} {x dx xNext : Fin n → ℝ}
    (h : AugmentedRefinementStep A b r x dr dx rNext xNext) :
    IsLeastSquaresMinimizer A b xNext := by
  have hsystem := h.updated_augmentedNormalSystem
  have hrNext : rNext = lsRhsResidual A b xNext := by
    ext i
    have hi := hsystem.1 i
    unfold lsRhsResidual
    linarith
  have hcanonical :
      LSAugmentedNormalSystem A b (lsRhsResidual A b xNext) xNext := by
    rw [← hrNext]
    exact hsystem
  have hnormal : RectLSNormalEquations A b xNext :=
    (LSAugmentedNormalSystem.iff_rectLSNormalEquations A b xNext).mp hcanonical
  exact hnormal.isLeastSquaresMinimizer
/-- An exact tall QR relation `A = Q[R;0]` supplies the seminormal identity
`A^T A = R^T R`. -/
theorem qrFactorization_rectLSGram_eq_seminormalGram {n k : ℕ}
    (Q : Fin (n + k) → Fin (n + k) → ℝ)
    (A : Fin (n + k) → Fin n → ℝ) (R : Fin n → Fin n → ℝ)
    (hQ : IsOrthogonal (n + k) Q)
    (hA : A = matMulRectLeft Q (lsQRTallBlock R)) :
    ∀ j s : Fin n,
      rectLSGram A j s = ∑ i : Fin n, R i j * R i s := by
  intro j s
  have hpreserve :=
    rectLSGram_matMulRectLeft_orthogonal Q (lsQRTallBlock R) hQ
  calc
    rectLSGram A j s =
        rectLSGram (matMulRectLeft Q (lsQRTallBlock R)) j s := by rw [hA]
    _ = rectLSGram (lsQRTallBlock R) j s :=
      congrFun (congrFun hpreserve j) s
    _ = ∑ i : Fin n, R i j * R i s := by
      unfold rectLSGram lsQRTallBlock
      rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right]
/-- Source-facing SNE endpoint using the exact QR factors from which the
seminormal equations are derived. -/
theorem SeminormalEquationsSolve.isLeastSquaresMinimizer_of_qr
    {n k : ℕ}
    {Q : Fin (n + k) → Fin (n + k) → ℝ}
    {A : Fin (n + k) → Fin n → ℝ} {b : Fin (n + k) → ℝ}
    {R : Fin n → Fin n → ℝ} {z x : Fin n → ℝ}
    (h : SeminormalEquationsSolve A b R z x)
    (hQ : IsOrthogonal (n + k) Q)
    (hA : A = matMulRectLeft Q (lsQRTallBlock R)) :
    IsLeastSquaresMinimizer A b x :=
  h.isLeastSquaresMinimizer
    (qrFactorization_rectLSGram_eq_seminormalGram Q A R hQ hA)
/-- Source-facing CSNE endpoint using the exact QR factors that determine
`R`. -/
theorem CorrectedSeminormalEquationsStep.updated_isLeastSquaresMinimizer_of_qr
    {n k : ℕ}
    {Q : Fin (n + k) → Fin (n + k) → ℝ}
    {A : Fin (n + k) → Fin n → ℝ} {b : Fin (n + k) → ℝ}
    {R : Fin n → Fin n → ℝ} {z x : Fin n → ℝ}
    {r : Fin (n + k) → ℝ} {t w y : Fin n → ℝ}
    (h : CorrectedSeminormalEquationsStep A b R z x r t w y)
    (hQ : IsOrthogonal (n + k) Q)
    (hA : A = matMulRectLeft Q (lsQRTallBlock R)) :
    IsLeastSquaresMinimizer A b y :=
  h.updated_isLeastSquaresMinimizer
    (qrFactorization_rectLSGram_eq_seminormalGram Q A R hQ hA)

end NumStability
