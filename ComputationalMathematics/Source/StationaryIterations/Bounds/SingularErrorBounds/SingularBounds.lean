import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.LinearSystems.Iterative.Stationary.Convergence.Singular.FixedSubspaces
import ComputationalMathematics.Algorithms.LinearSystems.Iterative.Stationary.ErrorAnalysis.Forward.ComplementDecomposition
import ComputationalMathematics.Algorithms.LinearSystems.Iterative.Stationary.ErrorAnalysis.Local.OneStep
import ComputationalMathematics.Algorithms.LinearSystems.Iterative.Stationary.ErrorAnalysis.Residual.Identities
import ComputationalMathematics.Algorithms.LinearSystems.Iterative.Stationary.Execution.Computed.Model
import ComputationalMathematics.Algorithms.LinearSystems.Iterative.Stationary.Projectors.Drazin.Algebra
import ComputationalMathematics.Algorithms.LinearSystems.Iterative.Stationary.Recurrences.Affine.Unrolling
import ComputationalMathematics.Algorithms.LinearSystems.Iterative.Stationary.Splittings.Core.Definitions
import ComputationalMathematics.Algorithms.LinearSystems.Iterative.Stationary.Splittings.Scaling.Diagonal
import ComputationalMathematics.Analysis.Conditioning.LinearSystems.SubordinatePerturbation
import ComputationalMathematics.Analysis.LinearOperators.MatrixPowers.JordanScaling.RealDiagonal
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Source.StationaryIterations.RoundedExecution.ComputedIteration.Results
import ComputationalMathematics.Source.StationaryIterations.RoundedExecution.LocalError.Results
import ComputationalMathematics.Source.StationaryIterations.RoundedExecution.ComputedRecurrence.Results
import ComputationalMathematics.Source.StationaryIterations.FixedPoints.FixedPoint.Results
import ComputationalMathematics.Source.StationaryIterations.ForwardError.ErrorExpansion.Results
import ComputationalMathematics.Source.StationaryIterations.ForwardError.Local.ComponentwiseForward.Results
import ComputationalMathematics.Source.StationaryIterations.ForwardError.NormwiseGrowth.Results
import ComputationalMathematics.Source.StationaryIterations.ForwardError.Stepwise.NormwiseForward.Results
import ComputationalMathematics.Source.StationaryIterations.ForwardError.ComponentwiseGrowth.Results
import ComputationalMathematics.Source.StationaryIterations.RoundedExecution.LocalErrorSimplification.Results
import ComputationalMathematics.Source.StationaryIterations.ForwardError.PartialSumBound.Results
import ComputationalMathematics.Source.StationaryIterations.ForwardError.Global.ComponentwiseForward.Results
import ComputationalMathematics.Source.StationaryIterations.ForwardError.Global.NormwiseForward.Results
import ComputationalMathematics.Source.StationaryIterations.ForwardError.Methods.Jacobi.Results
import ComputationalMathematics.Source.StationaryIterations.ForwardError.Methods.SOR.Results
import ComputationalMathematics.Source.StationaryIterations.Residuals.ResidualRecurrence.Results
import ComputationalMathematics.Source.StationaryIterations.Residuals.ResidualBound.Results
import ComputationalMathematics.Source.StationaryIterations.Residuals.ResidualSigma.Results
import ComputationalMathematics.Source.StationaryIterations.SingularSystems.SingularIteration.Results
import ComputationalMathematics.Source.StationaryIterations.SingularSystems.FiniteError.SingularErrorSplit.Results
import ComputationalMathematics.Source.StationaryIterations.SingularSystems.PropagatedError.SingularErrorSplit.Results
import ComputationalMathematics.Source.StationaryIterations.SingularSystems.SingularSource.Results
import ComputationalMathematics.Source.StationaryIterations.Residuals.StoppingTests.Results
import ComputationalMathematics.Source.StationaryIterations.FixedPoints.ScaleIndependence.Results
import ComputationalMathematics.Source.StationaryIterations.SingularSystems.ConsistentSingularSystems.Results

/-!
# Singular source-term bounds

Canonical normwise and componentwise bounds for the singular-system source
term in stationary iteration.
-/

namespace NumStability

open scoped BigOperators

/-- The action defining `S_m` is the matrix product
    `(G^k E M⁻¹) ξ_{m-k}` term by term. -/
private theorem singularErrorSourceTerm_term_eq (n : ℕ)
    (G E M_inv : Fin n → Fin n → ℝ) (ξ : ℕ → Fin n → ℝ)
    (m k : ℕ) :
    matMulVec n (matPow n G k)
        (matMulVec n E (matMulVec n M_inv (ξ (m - k)))) =
      matMulVec n (matMul n (matMul n (matPow n G k) E) M_inv)
        (ξ (m - k)) := by
  ext i
  calc
    matMulVec n (matPow n G k)
        (matMulVec n E (matMulVec n M_inv (ξ (m - k)))) i =
      matMulVec n (matMul n (matPow n G k) E)
        (matMulVec n M_inv (ξ (m - k))) i := by
        rw [← matMulVec_matMul]
    _ = matMulVec n (matMul n (matMul n (matPow n G k) E) M_inv)
        (ξ (m - k)) i := by
        rw [← matMulVec_matMul]

/-- finite
    normwise surface: a uniform local-error norm bound `||ξ_t||∞ ≤ μ` bounds
    `||S_m||∞` by `μ sum ||G^k E M⁻¹||∞`.  The source's displayed
    `c_n u(1+gamma_x)(||M||∞+||N||∞)||x||∞` is obtained by instantiating `μ`
    with the normwise local-error estimate. -/
theorem singularErrorSourceTerm_norm_bound (n : ℕ) (hn : 0 < n)
    (G E M_inv : Fin n → Fin n → ℝ) (ξ : ℕ → Fin n → ℝ)
    (μ : ℝ) (hμ : 0 ≤ μ)
    (hξ : ∀ t : ℕ, infNormVec (ξ t) ≤ μ) (m : ℕ) :
    infNormVec (singularErrorSourceTerm n G E M_inv ξ m) ≤
      μ * singularErrorSourceNormSum n G E M_inv m := by
  apply infNormVec_le_of_abs_le
  · intro i
    calc
      |singularErrorSourceTerm n G E M_inv ξ m i|
          = |∑ k ∈ Finset.range (m + 1),
              matMulVec n (matPow n G k)
                (matMulVec n E (matMulVec n M_inv (ξ (m - k)))) i| := by
              rfl
      _ ≤ ∑ k ∈ Finset.range (m + 1),
            |matMulVec n (matPow n G k)
              (matMulVec n E (matMulVec n M_inv (ξ (m - k)))) i| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (m + 1),
            infNorm (matMul n (matMul n (matPow n G k) E) M_inv) * μ := by
            apply Finset.sum_le_sum
            intro k _hk
            let P := matMul n (matMul n (matPow n G k) E) M_inv
            have hterm :=
              congrFun (singularErrorSourceTerm_term_eq n G E M_inv ξ m k) i
            calc
              |matMulVec n (matPow n G k)
                  (matMulVec n E (matMulVec n M_inv (ξ (m - k)))) i|
                  = |matMulVec n P (ξ (m - k)) i| := by
                    rw [hterm]
              _ ≤ infNormVec (matMulVec n P (ξ (m - k))) :=
                    abs_le_infNormVec _ i
              _ ≤ infNorm P * infNormVec (ξ (m - k)) :=
                    infNormVec_matMulVec_le hn P (ξ (m - k))
              _ ≤ infNorm P * μ := by
                    exact mul_le_mul_of_nonneg_left (hξ (m - k)) (infNorm_nonneg P)
      _ = μ * singularErrorSourceNormSum n G E M_inv m := by
            unfold singularErrorSourceNormSum
            rw [← Finset.sum_mul]
            ring
  · unfold singularErrorSourceNormSum
    exact mul_nonneg hμ
      (Finset.sum_nonneg (fun k _hk => infNorm_nonneg _))

/-- finite
    componentwise surface: if the local errors satisfy the already-simplified
    componentwise source bound, then the singular source term `S_m` is bounded
    by `c_n u(1+theta_x) sum |G^k E M⁻¹|(|M|+|N|)|x|`. -/
theorem singularErrorSourceTerm_componentwise_bound (n : ℕ)
    (G E M_inv M N : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (ξ : ℕ → Fin n → ℝ) (cn_u theta_x : ℝ)
    (hξ : ∀ (t : ℕ) (j : Fin n),
      |ξ t j| ≤ cn_u * (1 + theta_x) *
        stationaryLocalErrorSourceVector n M N x j)
    (m : ℕ) :
    ∀ i, |singularErrorSourceTerm n G E M_inv ξ m i| ≤
      singularErrorSourceComponentBound n G E M_inv M N x cn_u theta_x m i := by
  intro i
  let coeff := cn_u * (1 + theta_x)
  calc
    |singularErrorSourceTerm n G E M_inv ξ m i|
        = |∑ k ∈ Finset.range (m + 1),
            matMulVec n (matPow n G k)
              (matMulVec n E (matMulVec n M_inv (ξ (m - k)))) i| := by
            rfl
    _ ≤ ∑ k ∈ Finset.range (m + 1),
          |matMulVec n (matPow n G k)
            (matMulVec n E (matMulVec n M_inv (ξ (m - k)))) i| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (m + 1),
          coeff *
            matMulVec n
              (absMatrix n (matMul n (matMul n (matPow n G k) E) M_inv))
              (stationaryLocalErrorSourceVector n M N x) i := by
          apply Finset.sum_le_sum
          intro k _hk
          let P := matMul n (matMul n (matPow n G k) E) M_inv
          have hterm :=
            congrFun (singularErrorSourceTerm_term_eq n G E M_inv ξ m k) i
          calc
            |matMulVec n (matPow n G k)
                (matMulVec n E (matMulVec n M_inv (ξ (m - k)))) i|
                = |matMulVec n P (ξ (m - k)) i| := by
                  rw [hterm]
            _ ≤ ∑ j : Fin n, |P i j| * |ξ (m - k) j| :=
                  abs_matMulVec_le n P (ξ (m - k)) i
            _ ≤ ∑ j : Fin n, |P i j| *
                  (coeff * stationaryLocalErrorSourceVector n M N x j) := by
                  apply Finset.sum_le_sum
                  intro j _hj
                  exact mul_le_mul_of_nonneg_left
                    (by simpa [coeff] using hξ (m - k) j) (abs_nonneg _)
            _ = coeff *
                  matMulVec n (absMatrix n P)
                    (stationaryLocalErrorSourceVector n M N x) i := by
                  unfold matMulVec absMatrix
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl (fun j _hj => by ring)
    _ = singularErrorSourceComponentBound n G E M_inv M N x cn_u theta_x m i := by
          unfold singularErrorSourceComponentBound
          rw [← Finset.mul_sum]

-- ============================================================
--   Componentwise forward bound (
-- ============================================================







































-- ============================================================
--   Iterate-growth constants (, 17.9)
-- ============================================================
































































































-- ============================================================
--   Local error bound and simplification (, 17.10)
-- ============================================================



























































































































































































/-- normwise
    surface instantiated from the source local-error model and
    `gamma_x` iterate-growth hypothesis. -/
theorem singularErrorSourceTerm_norm_bound_of_local_error (n : ℕ) (hn : 0 < n)
    (G E M_inv M N : Fin n → Fin n → ℝ)
    (b x : Fin n → ℝ)
    (hAx : ∀ i, ∑ j : Fin n, (M i j - N i j) * x j = b i)
    (x_hat ξ : ℕ → Fin n → ℝ) (cn_u gamma_x : ℝ)
    (hcn : 0 ≤ cn_u) (hgamma : 0 ≤ gamma_x)
    (hx_bound : NormwiseIterateGrowthBound n x x_hat gamma_x)
    (hLocal : LocalErrorBound n M N b x_hat ξ cn_u)
    (m : ℕ) :
    infNormVec (singularErrorSourceTerm n G E M_inv ξ m) ≤
      cn_u * (1 + gamma_x) * (infNorm M + infNorm N) * infNormVec x *
        singularErrorSourceNormSum n G E M_inv m := by
  let μ := cn_u * (1 + gamma_x) * (infNorm M + infNorm N) * infNormVec x
  have hμ : 0 ≤ μ := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg hcn (by linarith))
        (add_nonneg (infNorm_nonneg M) (infNorm_nonneg N)))
      (infNormVec_nonneg x)
  have hξ :
      ∀ t : ℕ, infNormVec (ξ t) ≤ μ := by
    simpa [μ] using
      local_error_normwise_simplified n M N b x hAx x_hat ξ
        cn_u gamma_x hcn hgamma hx_bound hLocal
  simpa [μ] using
    singularErrorSourceTerm_norm_bound n hn G E M_inv ξ μ hμ hξ m

/-- instantiated
    componentwise surface: the displayed bound for `S_m` follows from the
    source local-error model, the exact equation `Mx-Nx=b`, and the
    componentwise iterate-growth hypothesis from the relation. -/
theorem singularErrorSourceTerm_componentwise_bound_of_local_error (n : ℕ)
    (G E M_inv M N : Fin n → Fin n → ℝ)
    (b x : Fin n → ℝ)
    (hAx : ∀ i, ∑ j : Fin n, (M i j - N i j) * x j = b i)
    (x_hat ξ : ℕ → Fin n → ℝ) (cn_u theta_x : ℝ)
    (hcn : 0 ≤ cn_u) (hθ : 0 ≤ theta_x)
    (hx_bound : ComponentwiseIterateGrowthBound n x x_hat theta_x)
    (hLocal : LocalErrorBound n M N b x_hat ξ cn_u)
    (m : ℕ) :
    ∀ i, |singularErrorSourceTerm n G E M_inv ξ m i| ≤
      singularErrorSourceComponentBound n G E M_inv M N x cn_u theta_x m i := by
  have hξ :
      ∀ (t : ℕ) (j : Fin n),
        |ξ t j| ≤ cn_u * (1 + theta_x) *
          stationaryLocalErrorSourceVector n M N x j := by
    intro t j
    simpa [stationaryLocalErrorSourceVector] using
      local_error_simplified n M N b x hAx x_hat ξ cn_u theta_x
        hcn hθ hx_bound hLocal t j
  exact singularErrorSourceTerm_componentwise_bound
    n G E M_inv M N x ξ cn_u theta_x hξ m

end NumStability
