-- ComputationalMathematics/Source/TriangularSolves/ResidualBounds/TriangularSubstitution/RelativeInfinityNormBounds/Theorems.lean
--
-- Canonical destination introduced by reorganization wave R03
-- (phase branch B0005, projection P0005).
--
-- Split component of a mixed/multi-destination owner.
-- Historical owner: the related development. Public names, namespaces, kinds, visibility,
-- types, attributes and proofs are preserved exactly; private names carry
-- only the approved P0005 module-prefix normalization.

import Mathlib.Data.Finset.Max
import Mathlib.Data.Matrix.Basis
import Mathlib.Basic.Sign.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Order.Interval.Finset.Fin
import ComputationalMathematics.Algorithms.LU.GrowthFactor
import ComputationalMathematics.Algorithms.LinearSystems.Triangular
import ComputationalMathematics.Algorithms.MMatrix
import ComputationalMathematics.Algorithms.MatMul
import ComputationalMathematics.Algorithms.TestMatrices.UpperTriangularStress
import ComputationalMathematics.Source.TriangularSolves.Comparison.TriangularSystems.ArbitraryOrder
import ComputationalMathematics.Source.TriangularSolves.Accumulation.ResidualBounds.GlobalEnvelopeCounterexample.All
import ComputationalMathematics.Source.LinearSystemConditioning.Perturbation.ConditionNumbers
import ComputationalMathematics.Source.LinearSystemConditioning.Perturbation.ForwardErrorKernels
import ComputationalMathematics.Source.LinearSystemConditioning.Perturbation.MonomialAndSVDScaling
import ComputationalMathematics.Source.LinearSystemConditioning.Perturbation.ExactComponentwiseSensitivity
import ComputationalMathematics.Source.LinearSystemConditioning.Perturbation.SharpForwardError
import ComputationalMathematics.Source.TriangularSolves.Accumulation.ExecutorBounds.FanInExecutor.Executor
import ComputationalMathematics.Source.TriangularSolves.Comparison.RowDominance.CorrectedCondition.RowDominance
import ComputationalMathematics.Source.TriangularSolves.Comparison.RowDominance.Entrywise.Basic
import ComputationalMathematics.Source.TriangularSolves.FiniteArithmetic.NoGuardSubstitution.Aliases
import ComputationalMathematics.Source.TriangularSolves.Comparison.ComparisonMatrixWitness.RatioWitness
import ComputationalMathematics.Source.TriangularSolves.FiniteArithmetic.UnitTriangularSubstitution.Bound
import ComputationalMathematics.Source.TriangularSolves.Comparison.MMatrixSubstitution.Comparison
import ComputationalMathematics.Source.TriangularSolves.InverseBounds.InverseNormBounds.ZInverse
import ComputationalMathematics.Source.TriangularSolves.InverseBounds.ComparisonInverseBounds.VectorBounds
import ComputationalMathematics.Source.TriangularSolves.Comparison.DiagonalScaling.Bounds
import ComputationalMathematics.Source.TriangularSolves.InverseBounds.SingleEntrySingularity.RankOne
import ComputationalMathematics.Source.TriangularSolves.Conditioning.KahanSingularValues.KahanMatrix
import ComputationalMathematics.Source.TriangularSolves.ErrorAnalysis.BackwardErrorAnalysis.Core
import ComputationalMathematics.Source.TriangularSolves.ErrorAnalysis.ForwardErrorAnalysis.ComparisonBounds
import ComputationalMathematics.Source.TriangularSolves.ErrorAnalysis.ForwardErrorAnalysis.ComparisonBoundsPrelude
import ComputationalMathematics.Source.TriangularSolves.ErrorAnalysis.ForwardErrorAnalysis.NormBounds
import ComputationalMathematics.Source.TriangularSolves.Comparison.TriangularSystems.InverseBoundsLower
import ComputationalMathematics.Source.TriangularSolves.Comparison.TriangularSystems.InverseBoundsPrelude
import ComputationalMathematics.Source.TriangularSolves.Comparison.TriangularSystems.InverseBoundsUpper
import ComputationalMathematics.Source.TriangularSolves.Accumulation.FanInCore.AllOrdersEnvelope
import ComputationalMathematics.Source.TriangularSolves.Accumulation.FanInCore.Factors
import ComputationalMathematics.Source.TriangularSolves.Accumulation.FanInCore.ResidualForwardBounds

/-!
# Theorems

Relocated from the related development by wave R03 under the frozen B0005 declaration
route and the P0005 baseline projection.
-/


--
--
-- entry points for, "Triangular Systems".
-- The detailed proofs remain in the focused triangular-system modules; this
-- file provides stable analysis labels and light wrappers around those results.















namespace NumStability

open scoped BigOperators

/-! ## Backward Error Analysis -/

















































































































/-! ## Forward Error Analysis -/

/-- Internal transfer: a componentwise backward-error certificate with
no right-hand-side perturbation yields the relative `∞`-norm forward
bound with `cond(T, x)` and `cond(T)`. -/
private theorem relative_infNorm_bound_of_componentwise_backward_error
    (n : ℕ) (hn : 0 < n)
    (A A_inv : Fin n → Fin n → ℝ) (x x_hat b : Fin n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hback : ∃ ΔA : Fin n → Fin n → ℝ,
      (∀ i j, |ΔA i j| ≤ ε * |A i j|) ∧
      (∀ i, ∑ j : Fin n, (A i j + ΔA i j) * x_hat j = b i))
    (hLeft : IsLeftInverse n A A_inv)
    (hAx : ∀ i, ∑ j : Fin n, A i j * x j = b i)
    (hεcond : ε * condSkeel n hn A A_inv < 1)
    (hx : 0 < infNormVec x) :
    infNormVec (fun i => x i - x_hat i) / infNormVec x ≤
      ε / (1 - ε * condSkeel n hn A A_inv) *
        SkeelCondAtSolutionInf n hn A A_inv x := by
  rcases hback with ⟨ΔA, hΔA, hPerturbed⟩
  have hM :
      ∀ i, ∑ j : Fin n, |A_inv i j| * (∑ k : Fin n, |A j k|) ≤
        condSkeel n hn A A_inv := by
    intro i
    unfold condSkeel
    exact
      Finset.le_sup'
        (fun i' => ∑ j : Fin n, |A_inv i' j| * ∑ k : Fin n, |A j k|)
        (Finset.mem_univ i)
  have hmain :=
    componentwise_forward_error_exact_relative_infNorm n hn A A_inv x x_hat b
      ΔA (fun _ => 0) (fun i j => |A i j|) (fun _ => 0) ε hε hΔA
      (by intro i; simp)
      (by intro i j; exact abs_nonneg _)
      (by intro i; simp)
      hLeft hAx (by simpa using hPerturbed)
      (condSkeel n hn A A_inv) hM hεcond hx
  simpa [SkeelCondAtSolutionInf] using! hmain


/-- for the repository back-substitution routine:
relative `∞`-norm forward error bounded by
`cond(T,x) γ_n / (1 - cond(T) γ_n)`. -/
theorem backSub_relative_infNorm_bound (fp : FPModel) (n : ℕ) (hn : 0 < n)
    (U U_inv : Fin n → Fin n → ℝ)
    (x b : Fin n → ℝ)
    (hU_diag : ∀ i, U i i ≠ 0)
    (hUT : ∀ i j : Fin n, j.val < i.val → U i j = 0)
    (hInv : IsInverse n U U_inv)
    (hUx : ∀ i, ∑ j : Fin n, U i j * x j = b i)
    (hγ : gammaValid fp n)
    (hγcond : gamma fp n * condSkeel n hn U U_inv < 1)
    (hx : 0 < infNormVec x) :
    let x_hat := fl_backSub fp n U b
    infNormVec (fun i => x i - x_hat i) / infNormVec x ≤
      gamma fp n / (1 - gamma fp n * condSkeel n hn U U_inv) *
        SkeelCondAtSolutionInf n hn U U_inv x := by
  dsimp
  apply relative_infNorm_bound_of_componentwise_backward_error
    n hn U U_inv x (fl_backSub fp n U b) b
  · exact gamma_nonneg fp hγ
  · rcases backSub_backward_error_uniform_gamma fp n U b hU_diag hUT hγ with
      ⟨ΔU, hΔU, hPerturbed⟩
    refine ⟨ΔU, ?_, ?_⟩
    · intro i j
      simpa using hΔU i j
    · simpa using hPerturbed
  · exact hInv.1
  · exact hUx
  · exact hγcond
  · exact hx


/-- for the repository forward-substitution routine:
relative `∞`-norm forward error bounded by
`cond(T,x) γ_n / (1 - cond(T) γ_n)`. -/
theorem forwardSub_relative_infNorm_bound (fp : FPModel) (n : ℕ) (hn : 0 < n)
    (L L_inv : Fin n → Fin n → ℝ)
    (x b : Fin n → ℝ)
    (hL_diag : ∀ i, L i i ≠ 0)
    (hLT : ∀ i j : Fin n, i.val < j.val → L i j = 0)
    (hInv : IsInverse n L L_inv)
    (hLx : ∀ i, ∑ j : Fin n, L i j * x j = b i)
    (hγ : gammaValid fp n)
    (hγcond : gamma fp n * condSkeel n hn L L_inv < 1)
    (hx : 0 < infNormVec x) :
    let x_hat := fl_forwardSub fp n L b
    infNormVec (fun i => x i - x_hat i) / infNormVec x ≤
      gamma fp n / (1 - gamma fp n * condSkeel n hn L L_inv) *
        SkeelCondAtSolutionInf n hn L L_inv x := by
  dsimp
  apply relative_infNorm_bound_of_componentwise_backward_error
    n hn L L_inv x (fl_forwardSub fp n L b) b
  · exact gamma_nonneg fp hγ
  · rcases triangularForwardSub_backward_error fp n L b hL_diag hLT hγ with
      ⟨ΔL, hΔL, hPerturbed⟩
    refine ⟨ΔL, ?_, ?_⟩
    · intro i j
      simpa using hΔL i j
    · simpa using hPerturbed
  · exact hInv.1
  · exact hLx
  · exact hγcond
  · exact hx


/-- for upper-triangular substitution with arbitrary row
evaluation orders. -/
theorem backSub_anyOrder_relative_infNorm_bound (fp : FPModel)
    (n : ℕ) (hn : 0 < n)
    (U U_inv : Fin n → Fin n → ℝ)
    (x b xhat : Fin n → ℝ)
    (rowTree : (i : Fin n) → SumTree ((n - i.val - 1) + 1))
    (hU_diag : ∀ i, U i i ≠ 0)
    (hUT : ∀ i j : Fin n, j.val < i.val → U i j = 0)
    (hInv : IsInverse n U U_inv)
    (hUx : ∀ i, ∑ j : Fin n, U i j * x j = b i)
    (hγ : gammaValid fp n)
    (hrow : BackSubAnyOrderSpec fp n U b xhat rowTree)
    (hγcond : gamma fp n * condSkeel n hn U U_inv < 1)
    (hx : 0 < infNormVec x) :
    infNormVec (fun i => x i - xhat i) / infNormVec x ≤
      gamma fp n / (1 - gamma fp n * condSkeel n hn U U_inv) *
        SkeelCondAtSolutionInf n hn U U_inv x := by
  apply relative_infNorm_bound_of_componentwise_backward_error
    n hn U U_inv x xhat b
  · exact gamma_nonneg fp hγ
  · rcases backSub_anyOrder_backward_error fp n U b xhat rowTree
      hU_diag hUT hγ hrow with
      ⟨ΔU, hΔU, hPerturbed⟩
    refine ⟨ΔU, ?_, ?_⟩
    · intro i j
      simpa using hΔU i j
    · simpa using hPerturbed
  · exact hInv.1
  · exact hUx
  · exact hγcond
  · exact hx


/-- for lower-triangular substitution with arbitrary row
evaluation orders. -/
theorem forwardSub_anyOrder_relative_infNorm_bound (fp : FPModel)
    (n : ℕ) (hn : 0 < n)
    (L L_inv : Fin n → Fin n → ℝ)
    (x b xhat : Fin n → ℝ)
    (rowTree : (i : Fin n) → SumTree (i.val + 1))
    (hL_diag : ∀ i, L i i ≠ 0)
    (hLT : ∀ i j : Fin n, i.val < j.val → L i j = 0)
    (hInv : IsInverse n L L_inv)
    (hLx : ∀ i, ∑ j : Fin n, L i j * x j = b i)
    (hγ : gammaValid fp n)
    (hrow : ForwardSubAnyOrderSpec fp n L b xhat rowTree)
    (hγcond : gamma fp n * condSkeel n hn L L_inv < 1)
    (hx : 0 < infNormVec x) :
    infNormVec (fun i => x i - xhat i) / infNormVec x ≤
      gamma fp n / (1 - gamma fp n * condSkeel n hn L L_inv) *
        SkeelCondAtSolutionInf n hn L L_inv x := by
  apply relative_infNorm_bound_of_componentwise_backward_error
    n hn L L_inv x xhat b
  · exact gamma_nonneg fp hγ
  · rcases forwardSub_anyOrder_backward_error fp n L b xhat rowTree
      hL_diag hLT hγ hrow with
      ⟨ΔL, hΔL, hPerturbed⟩
    refine ⟨ΔL, ?_, ?_⟩
    · intro i j
      simpa using hΔL i j
    · simpa using hPerturbed
  · exact hInv.1
  · exact hLx
  · exact hγcond
  · exact hx

end NumStability
