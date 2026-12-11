import ComputationalMathematics.HDP.Matrix.RankOneSamples
import ComputationalMathematics.HDP.Matrix.RealSpectral.Defs

/-!
# Rank-one identities for finite second-moment matrices

The Euclidean operator norm and trace of x xᵀ are the squared Euclidean norm.
Its square is that scalar times itself, and it is positive semidefinite.
Every finite dimension, including zero, is retained.
-/
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace NumStability.HDP.Matrix.RankOneMoments
open RankOneSamples RealSpectral

/-- The rank-one sample has its exact Euclidean operator norm. -/
theorem norm_outer {n : ℕ} (x : Vec n) :
    NumStability.realMatrixOperatorNorm (outer x) = ‖x‖ ^ 2 := by
  change ‖NumStability.realMatrixContinuousLinearMap (outer x)‖ = ‖x‖ ^ 2
  rw [clm_outer, InnerProductSpace.norm_rankOne]
  ring

/-- The trace of the rank-one sample is its squared vector norm. -/
theorem trace_outer {n : ℕ} (x : Vec n) :
    Matrix.trace (outer x) = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [outer, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply,
    Real.norm_eq_abs, pow_two]

/-- Squaring a rank-one sample multiplies it by its squared vector norm. -/
theorem square_outer {n : ℕ} (x : Vec n) :
    (outer x) ^ 2 = ‖x‖ ^ 2 • outer x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  ext i j
  simp only [pow_two, outer, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Rank-one samples are positive semidefinite in the actual coordinate order. -/
theorem rawPSD_outer {n : ℕ} (x : Vec n) : RawPSD (outer x) := by
  refine ⟨?_, ?_⟩
  · intro i j
    exact mul_comm _ _
  · intro z
    change 0 ≤ ∑ i, ∑ j, z i * (x i * x j) * z j
    have heq : (∑ i, ∑ j, z i * (x i * x j) * z j) = (∑ i, z i * x i) ^ 2 := by
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq]
    exact sq_nonneg _

end NumStability.HDP.Matrix.RankOneMoments
