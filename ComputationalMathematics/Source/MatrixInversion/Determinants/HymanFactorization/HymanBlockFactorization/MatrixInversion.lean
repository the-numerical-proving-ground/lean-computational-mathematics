import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Orthogonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.LU.GaussianElimination
import ComputationalMathematics.Algorithms.LU.GrowthFactor
import ComputationalMathematics.Algorithms.LU.LUSolve
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.BackSubstitution
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.ForwardSubstitution
import ComputationalMathematics.Algorithms.MatMul
import ComputationalMathematics.Algorithms.MatVec
import ComputationalMathematics.Algorithms.TestMatrices.UpperTriangularStress
import ComputationalMathematics.Analysis.Error.RoundingProducts.Core
import ComputationalMathematics.Analysis.ForwardError
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.MatrixNorms.HadamardDeterminant
import ComputationalMathematics.Analysis.Perturbation.LeastSquares.Wedin
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.FloatingPoint.Model

/-!
# HymanBlockFactorization MatrixInversion

Canonical destination for material split out of
`NumStability.Algorithms.MatrixInversion` by wave W08 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open scoped BigOperators

namespace NumStability

/--
    the row vector `hᵀ T⁻¹` in Hyman's method.  We model the
    source `(n-1)`-by-`(n-1)` block as an arbitrary `Fin n` block. -/
noncomputable def hymanRowTimesInv {n : ℕ}
    (h : Fin n → ℝ) (Tinv : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  fun j => ∑ k : Fin n, h k * Tinv k j

/--
    the Schur scalar `η - hᵀ T⁻¹ y`. -/
noncomputable def hymanSchur {n : ℕ}
    (h y : Fin n → ℝ) (Tinv : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) : ℝ :=
  η - ∑ j : Fin n, hymanRowTimesInv h Tinv j * y j

/--
    the cyclically permuted Hessenberg block matrix
    `H₁ = [[T, y], [hᵀ, η]]` used by Hyman's method. -/
noncomputable def matrixInverseHymanBlockMatrix {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ) (y h : Fin n → ℝ) (η : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.fromBlocks T (fun i (_ : Unit) => y i) (fun (_ : Unit) j => h j)
    (fun _ _ => η)

/--
    the lower block factor `[[I,0],[hᵀT⁻¹,1]]` in Hyman's LU factorization. -/
noncomputable def hymanLowerFactor {n : ℕ}
    (h : Fin n → ℝ) (Tinv : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.fromBlocks 1 0 (fun (_ : Unit) j => hymanRowTimesInv h Tinv j)
    (1 : Matrix Unit Unit ℝ)

/--
    the upper block factor `[[T,y],[0,η-hᵀT⁻¹y]]` in Hyman's LU factorization. -/
noncomputable def hymanUpperFactor {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ) (y h : Fin n → ℝ)
    (Tinv : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.fromBlocks T (fun i (_ : Unit) => y i) 0
    (fun _ _ => hymanSchur h y Tinv η)

lemma hymanRowTimesInv_mul_T {n : ℕ}
    (T Tinv : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ)
    (hTinv : IsLeftInverse n T Tinv) (j : Fin n) :
    ∑ x : Fin n, hymanRowTimesInv h Tinv x * T x j = h j := by
  calc
    ∑ x : Fin n, hymanRowTimesInv h Tinv x * T x j
        = ∑ x : Fin n, (∑ k : Fin n, h k * Tinv k x) * T x j := rfl
    _ = ∑ k : Fin n, h k * (∑ x : Fin n, Tinv k x * T x j) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro x _
        ring
    _ = ∑ k : Fin n, h k * (if k = j then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hTinv k j]
    _ = h j := by
        simp [Finset.sum_ite_eq', Finset.mem_univ]

/--
    exact Hyman block LU factorization of the cyclically permuted Hessenberg
    block matrix, assuming the displayed inverse certificate `T⁻¹T = I`. -/
theorem hyman_block_lu_factorization {n : ℕ}
    (T Tinv : Matrix (Fin n) (Fin n) ℝ) (y h : Fin n → ℝ) (η : ℝ)
    (hTinv : IsLeftInverse n T Tinv) :
    matrixInverseHymanBlockMatrix T y h η =
      hymanLowerFactor h Tinv *
        hymanUpperFactor T y h Tinv η := by
  ext a b
  cases a <;> cases b
  · rename_i i j
    simp [matrixInverseHymanBlockMatrix, hymanLowerFactor,
      hymanUpperFactor, Matrix.mul_apply, Matrix.one_apply]
  · rename_i i u
    simp [matrixInverseHymanBlockMatrix, hymanLowerFactor,
      hymanUpperFactor, Matrix.mul_apply, Matrix.one_apply]
  · rename_i u j
    simpa [matrixInverseHymanBlockMatrix, hymanLowerFactor,
      hymanUpperFactor, Matrix.mul_apply]
      using (hymanRowTimesInv_mul_T T Tinv h hTinv j).symm
  · rename_i u v
    simp [matrixInverseHymanBlockMatrix, hymanLowerFactor,
      hymanUpperFactor, hymanSchur, Matrix.mul_apply]

end NumStability
