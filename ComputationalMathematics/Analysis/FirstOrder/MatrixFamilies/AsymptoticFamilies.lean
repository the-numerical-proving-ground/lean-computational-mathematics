import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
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
# NumStability Analysis FirstOrder MatrixFamilies AsymptoticFamilies

Canonical destination for material split out of
`NumStability.Algorithms.Ch14AsymptoticFamilies` by wave W08 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open Filter Asymptotics
open scoped BigOperators Topology
open NumStability

namespace NumStability

namespace MatrixInverseAnalysis

/-- Entrywise local boundedness of a matrix family along a filter. -/
def MatrixFamilyIsBigOOne {ι : Type*} (l : Filter ι) {m n : ℕ}
    (M : ι → Fin m → Fin n → ℝ) : Prop :=
  ∀ i j, (fun t => M t i j) =O[l] (fun _ : ι => (1 : ℝ))

/-- Componentwise local boundedness of a vector family along a filter. -/
def VectorFamilyIsBigOOne {ι : Type*} (l : Filter ι) {n : ℕ}
    (v : ι → Fin n → ℝ) : Prop :=
  ∀ i, (fun t => v t i) =O[l] (fun _ : ι => (1 : ℝ))

theorem matrixFamily_abs_isBigOOne {ι : Type*} {l : Filter ι} {m n : ℕ}
    {M : ι → Fin m → Fin n → ℝ} (hM : MatrixFamilyIsBigOOne l M) :
    MatrixFamilyIsBigOOne l (fun t i j => |M t i j|) := by
  intro i j
  simpa only [Real.norm_eq_abs] using (hM i j).norm_left

theorem fixedMatrix_mul_family_isBigOOne {ι : Type*} {l : Filter ι}
    {n : ℕ} (A : Fin n → Fin n → ℝ)
    {M : ι → Fin n → Fin n → ℝ} (hM : MatrixFamilyIsBigOOne l M) :
    MatrixFamilyIsBigOOne l (fun t => matMul n A (M t)) := by
  intro i j
  simpa only [matMul, Finset.sum_fn] using!
    (Asymptotics.IsBigO.sum (s := Finset.univ) (fun k _ =>
      (hM k j).const_mul_left (A i k)))

theorem family_mul_fixedMatrix_isBigOOne {ι : Type*} {l : Filter ι}
    {n : ℕ} {M : ι → Fin n → Fin n → ℝ}
    (A : Fin n → Fin n → ℝ) (hM : MatrixFamilyIsBigOOne l M) :
    MatrixFamilyIsBigOOne l (fun t => matMul n (M t) A) := by
  intro i j
  have hsum := Asymptotics.IsBigO.sum (s := Finset.univ) (fun k _ =>
    (hM i k).const_mul_left (A k j))
  simpa only [matMul, Finset.sum_fn, mul_comm] using! hsum

theorem fixedMatrix_mul_vectorFamily_isBigOOne {ι : Type*} {l : Filter ι}
    {n : ℕ} (A : Fin n → Fin n → ℝ) {v : ι → Fin n → ℝ}
    (hv : VectorFamilyIsBigOOne l v) :
    VectorFamilyIsBigOOne l (fun t => matMulVec n A (v t)) := by
  intro i
  simpa only [matMulVec, Finset.sum_fn] using!
    (Asymptotics.IsBigO.sum (s := Finset.univ) (fun k _ =>
      (hv k).const_mul_left (A i k)))

theorem matrixFamily_mul_fixedVector_isBigOOne {ι : Type*} {l : Filter ι}
    {n : ℕ} {M : ι → Fin n → Fin n → ℝ} (v : Fin n → ℝ)
    (hM : MatrixFamilyIsBigOOne l M) :
    VectorFamilyIsBigOOne l (fun t => matMulVec n (M t) v) := by
  intro i
  have hsum := Asymptotics.IsBigO.sum (s := Finset.univ) (fun k _ =>
    (hM i k).const_mul_left (v k))
  simpa only [matMulVec, Finset.sum_fn, mul_comm] using! hsum

/-- In fixed finite dimension, entrywise `O(g)` control implies `O(g)`
control of the matrix infinity norm. -/
theorem matrixFamily_infNorm_isBigO {ι : Type*} {l : Filter ι} {n : ℕ}
    {M : ι → Fin n → Fin n → ℝ} {g : ι → ℝ}
    (hM : ∀ i j, (fun t => M t i j) =O[l] g) :
    (fun t => infNorm (M t)) =O[l] g := by
  let total : ι → ℝ := fun t => ∑ i : Fin n, ∑ j : Fin n, |M t i j|
  have htotal : total =O[l] g := by
    have hrow (i : Fin n) : (fun t => ∑ j : Fin n, |M t i j|) =O[l] g := by
      simpa only [Finset.sum_fn, Real.norm_eq_abs] using!
        (Asymptotics.IsBigO.sum (s := Finset.univ)
          (A := fun (j : Fin n) t => ‖M t i j‖) (fun j _ => (hM i j).norm_left))
    simpa only [total, Finset.sum_fn] using!
      (Asymptotics.IsBigO.sum (s := Finset.univ)
        (A := fun (i : Fin n) t => ∑ j : Fin n, |M t i j|) (fun i _ => hrow i))
  have hnorm_total : (fun t => infNorm (M t)) =O[l] total := by
    apply Asymptotics.IsBigO.of_norm_le
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (infNorm_nonneg (M t))]
    apply infNorm_le_of_row_sum_le
    · intro i
      exact Finset.single_le_sum
        (fun a _ => Finset.sum_nonneg (fun j _ => abs_nonneg (M t a j)))
        (Finset.mem_univ i)
    · exact Finset.sum_nonneg (fun i _ =>
        Finset.sum_nonneg (fun j _ => abs_nonneg (M t i j)))
  exact hnorm_total.trans htotal

end MatrixInverseAnalysis
end NumStability
