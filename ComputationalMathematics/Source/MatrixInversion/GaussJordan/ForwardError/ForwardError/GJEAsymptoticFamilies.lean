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
import ComputationalMathematics.Analysis.FirstOrder.MatrixFamilies.AsymptoticFamilies
import ComputationalMathematics.Analysis.ForwardError
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.MatrixNorms.HadamardDeterminant
import ComputationalMathematics.Analysis.Perturbation.LeastSquares.Wedin
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.FloatingPoint.Model
import ComputationalMathematics.Source.LUFactorization.Pivoting.ShiftedSystemsAndExamples
import ComputationalMathematics.Source.LUFactorization.Pivoting.PivotSelection
import ComputationalMathematics.Source.LUFactorization.Pivoting.RowInterchanges
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.BackwardError
import ComputationalMathematics.Source.LUFactorization.Pivoting.GrowthFactors
import ComputationalMathematics.Source.LUFactorization.Structured.DiagonalDominance
import ComputationalMathematics.Source.LUFactorization.Structured.TridiagonalAndNonnegative
import ComputationalMathematics.Source.LUFactorization.Pivoting.DiagonalScaling
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.StageEntryBounds
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.ResolventBounds
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.Accumulation.GaussJordanAccumulation
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.SecondStage.GaussJordanQConstruction
import ComputationalMathematics.Source.MatrixInversion.GaussJordan.SecondStage.GaussJordanStep

/-!
# ForwardError GJEAsymptoticFamilies

Canonical destination for material split out of
`NumStability.Algorithms.Ch14GJEAsymptoticFamilies` by wave W08 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open Filter Asymptotics
open scoped BigOperators Topology
open NumStability

namespace NumStability

namespace MatrixInverseAnalysis

/-- Entrywise `O(1)` matrix families are closed under matrix multiplication
in fixed finite dimension. -/
theorem matrixFamily_mul_family_isBigOOne {ι : Type*}
    {l : Filter ι} {n : ℕ}
    {M N : ι → Fin n → Fin n → ℝ}
    (hM : MatrixFamilyIsBigOOne l M) (hN : MatrixFamilyIsBigOOne l N) :
    MatrixFamilyIsBigOOne l (fun t => matMul n (M t) (N t)) := by
  intro i j
  simpa only [matMul, Finset.sum_fn, one_mul] using!
    (Asymptotics.IsBigO.sum (s := Finset.univ) (fun k _ =>
      (hM i k).mul (hN k j)))

/-- An entrywise `O(1)` matrix family acting on a componentwise `O(1)` vector
family remains componentwise `O(1)` in fixed finite dimension. -/
theorem matrixFamily_mul_vectorFamily_isBigOOne {ι : Type*}
    {l : Filter ι} {n : ℕ}
    {M : ι → Fin n → Fin n → ℝ} {v : ι → Fin n → ℝ}
    (hM : MatrixFamilyIsBigOOne l M) (hv : VectorFamilyIsBigOOne l v) :
    VectorFamilyIsBigOOne l (fun t => matMulVec n (M t) (v t)) := by
  intro i
  simpa only [matMulVec, Finset.sum_fn, one_mul] using!
    (Asymptotics.IsBigO.sum (s := Finset.univ) (fun k _ =>
      (hM i k).mul (hv k)))

/-- Componentwise absolute values preserve componentwise `O(1)`. -/
theorem vectorFamily_abs_isBigOOne {ι : Type*} {l : Filter ι}
    {n : ℕ} {v : ι → Fin n → ℝ} (hv : VectorFamilyIsBigOOne l v) :
    VectorFamilyIsBigOOne l (fun t i => |v t i|) := by
  intro i
  simpa only [Real.norm_eq_abs] using (hv i).norm_left

/-- A fixed matrix, viewed as a constant family, is entrywise `O(1)`. -/
theorem fixedMatrix_family_isBigOOne {ι : Type*} (l : Filter ι)
    {n : ℕ} (A : Fin n → Fin n → ℝ) :
    MatrixFamilyIsBigOOne l (fun _ : ι => A) := by
  intro i j
  exact Asymptotics.isBigO_const_const (A i j) one_ne_zero l

/-- A family of concrete executions supplying exactly the LU,
forward-substitution, and rounded Gauss-Jordan recurrence certificates used by
the pointwise theorems.  The local boundedness fields are
data assumptions, not endpoint conclusions. -/
structure GJEConcreteFamily (ι : Type*) (l : Filter ι) (n : ℕ)
    (A : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (start : ℕ) where
  model : ι → FPModel
  L_hat : ι → Fin n → Fin n → ℝ
  V : ι → ℕ → Fin n → Fin n → ℝ
  xseq : ι → ℕ → Fin n → ℝ
  x_hat : ι → Fin n → ℝ
  unit_tendsto_zero : Tendsto (fun t => (model t).u) l (𝓝 0)
  lu_certificate : ∀ t,
    LUBackwardError n A (L_hat t) (V t start) (gamma (model t) n)
  valid_n : ∀ t, gammaValid (model t) n
  dimension_pos : 1 ≤ n
  valid_three : ∀ t, gammaValid (model t) 3
  index_valid : ∀ q : ℕ, q < n - 1 → start + q < n
  final_matrix : ∀ t, V t (start + (n - 1)) = idMatrix n
  final_vector : ∀ t i, x_hat t i = xseq t (start + (n - 1)) i
  forward_start : ∀ t,
    xseq t start = fl_forwardSub (model t) n (L_hat t) b
  matrix_recurrence : ∀ t : ι, ∀ q : ℕ, (hq : q < n - 1) →
    V t (start + (q + 1)) =
      gjeStepMatrix (model t) n (V t (start + q))
        ⟨start + q, index_valid q hq⟩
  vector_recurrence : ∀ t : ι, ∀ q : ℕ, (hq : q < n - 1) →
    xseq t (start + (q + 1)) =
      gjeStepVec (model t) n (V t (start + q))
        ⟨start + q, index_valid q hq⟩ (xseq t (start + q))
  pivots_nonzero : ∀ t : ι, ∀ q : ℕ, (hq : q < n - 1) →
    V t (start + q) ⟨start + q, index_valid q hq⟩
      ⟨start + q, index_valid q hq⟩ ≠ 0
  L_hat_isBigO_one : MatrixFamilyIsBigOOne l L_hat
  U_hat_isBigO_one : MatrixFamilyIsBigOOne l (fun t => V t start)
  X_abs_isBigO_one : MatrixFamilyIsBigOOne l
    (fun t => gjeXabs n (gjeSeqStages n (V t))
      (gjeConstructedQ n (V t) start) start (n - 1))
  y_isBigO_one : VectorFamilyIsBigOOne l (fun t => xseq t start)
  x_hat_isBigO_one : VectorFamilyIsBigOOne l x_hat

/-- The residual envelope built from the constructed left inverse.  This is
deliberately distinct from the cumulative-product envelope. -/
noncomputable def gjeConcreteFamilyXabs
    {ι : Type*} {l : Filter ι} {n : ℕ}
    {A : Fin n → Fin n → ℝ} {b : Fin n → ℝ} {start : ℕ}
    (F : GJEConcreteFamily ι l n A b start) (t : ι) :
    Fin n → Fin n → ℝ :=
  gjeXabs n (gjeSeqStages n (F.V t))
    (gjeConstructedQ n (F.V t) start) start (n - 1)

/-- The absolute cumulative stage product in the literal forward endpoint.
No equality with `gjeConcreteFamilyXabs` is asserted. -/
noncomputable def gjeConcreteFamilyPabs
    {ι : Type*} {l : Filter ι} {n : ℕ}
    {A : Fin n → Fin n → ℝ} {b : Fin n → ℝ} {start : ℕ}
    (F : GJEConcreteFamily ι l n A b start) (t : ι) :
    Fin n → Fin n → ℝ :=
  matrixInverseAbsCumProd n (gjeSeqStages n (F.V t)) start (n - 1)

end MatrixInverseAnalysis
end NumStability
