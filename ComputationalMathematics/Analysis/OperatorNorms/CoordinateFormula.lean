import ComputationalMathematics.Analysis.OperatorNorms.RealMatrix

/-!
# Coordinate formula for the real Euclidean operator norm

The finite-coordinate formula exposes the unit sphere and matrix action directly.
It agrees with the continuous-linear-map norm in all rectangular dimensions,
including an empty unit sphere when the domain has dimension zero.
-/

noncomputable section

namespace NumStability

/-- The supremum of Euclidean output lengths on the coordinate unit sphere. -/
def realMatrixCoordinateOperatorNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup {q : ℝ | ∃ x : Fin n → ℝ, (∑ j, x j ^ 2) = 1 ∧
    q = Real.sqrt (∑ a, (∑ b, A a b * x b) ^ 2)}

/-- The coordinate formula is the ordinary subordinate Euclidean operator norm. -/
theorem realMatrixCoordinateOperatorNorm_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    realMatrixCoordinateOperatorNorm A = realMatrixOperatorNorm A := by
  exact (realMatrixOperatorNorm_eq_coordinate_sSup A).symm

/-- In a positive domain dimension, the coordinate unit sphere attains the norm. -/
theorem realMatrixCoordinateOperatorNorm_attained {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ x : Fin n → ℝ, (∑ j, x j ^ 2) = 1 ∧
      Real.sqrt (∑ a, (∑ b, A a b * x b) ^ 2) =
        realMatrixCoordinateOperatorNorm A ∧
      ∀ y : Fin n → ℝ, (∑ j, y j ^ 2) = 1 →
        Real.sqrt (∑ a, (∑ b, A a b * y b) ^ 2) ≤
          realMatrixCoordinateOperatorNorm A := by
  have hnorm (x : EuclideanSpace ℝ (Fin n)) :
      ‖Matrix.toEuclideanLin A x‖ =
        Real.sqrt (∑ a, (∑ b, A a b * x b) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  obtain ⟨_, ⟨x, hx, hAx, hmax⟩, _⟩ := realMatrixOperatorNorm_characterization hn A
  have hxSq : (∑ j, x j ^ 2) = 1 := by
    simpa only [hx, one_pow, Real.norm_eq_abs, sq_abs] using
      (EuclideanSpace.norm_sq_eq x).symm
  refine ⟨fun j => x j, hxSq, ?_, ?_⟩
  · rw [realMatrixCoordinateOperatorNorm_eq]
    exact (hnorm x).symm.trans hAx
  · intro y hy
    have hunit : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs, sq_abs, hy, Real.sqrt_one]
    rw [realMatrixCoordinateOperatorNorm_eq]
    simpa only [hnorm] using hmax (WithLp.toLp 2 y) hunit

end NumStability
