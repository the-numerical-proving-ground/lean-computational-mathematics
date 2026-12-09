import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Basic
import ComputationalMathematics.Analysis.Error.Measures.ScalarDefinitions
import ComputationalMathematics.Analysis.FloatingPointArithmetic.IeeeSpecialValueOperations.Results
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.Statistics.SampleVariance.Core
import ComputationalMathematics.Analysis.Statistics.SampleVariance.Updating
import ComputationalMathematics.Analysis.Summation.ErrorBounds

-- Analysis/SampleVariance.lean
--
-- Exact sample-variance algebra for,.
















namespace NumStability

open scoped BigOperators Topology

/-!
# Sample-Variance Algebra


results for the sample-variance formulae. The independent negative-aggregate
diagnostic uses the supplied rounded aggregates defined below.
-/

/-- The exact two-pass sample-variance formula is nonnegative for `n > 1`. -/
theorem sampleVarianceTwoPass_nonneg {n : ℕ} (x : Fin n → ℝ) (hn : 1 < n) :
    0 ≤ sampleVarianceTwoPass x := by
  unfold sampleVarianceTwoPass
  have hsum : 0 ≤ ∑ i, (x i - sampleMean x) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hden : 0 ≤ (n : ℝ) - 1 := by
    have hnreal : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  exact div_nonneg hsum hden

/-- Consequently, the exact one-pass formula is also nonnegative; only its
floating-point evaluation can become negative. -/
theorem sampleVarianceOnePass_nonneg_exact {n : ℕ} (x : Fin n → ℝ) (hn : 1 < n) :
    0 ≤ sampleVarianceOnePass x := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have hnreal : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (Nat.lt_trans Nat.zero_lt_one hn)
    exact ne_of_gt hnreal
  rw [← sampleVarianceTwoPass_eq_onePass x hn0]
  exact sampleVarianceTwoPass_nonneg x hn

/-- Once rounded one-pass aggregates violate the exact Cauchy-Schwarz
nonnegativity relation `sumSq >= sum^2/n`, the aggregate one-pass variance is
negative. This isolates the sign mechanism behind the warning that the
computed one-pass answer can be negative. -/
theorem sampleVarianceOnePassAggregates_neg_of_sumSq_lt {n : ℕ}
    {sumSq sum : ℝ} (hn : 1 < n) (hbad : sumSq < sum ^ 2 / (n : ℝ)) :
    sampleVarianceOnePassAggregates n sumSq sum < 0 := by
  unfold sampleVarianceOnePassAggregates
  have hden : 0 < (n : ℝ) - 1 := by
    have hnreal : (1 : ℝ) < (n : ℝ) := by
      exact_mod_cast hn
    linarith
  have hnum : sumSq - sum ^ 2 / (n : ℝ) < 0 := by
    linarith
  exact div_neg_of_neg_of_pos hnum hden

/-- A supplied rounded sum-of-squares aggregate one binary32 ulp below
the supplied mean-square aggregate. This isolates the final-operation
mechanism behind 's warning about a negative computed variance. -/
noncomputable def sampleVarianceOnePassIeeeSingleNegativeAggregate_sumSq : ℝ :=
  300059968

/-- Supplied rounded mean-square aggregate used in the negative final-operation
diagnostic. -/
noncomputable def sampleVarianceOnePassIeeeSingleNegativeAggregate_meanSquareTerm :
    ℝ :=
  300060000























































































-- ============================================================
--   condition-number closed forms
-- ============================================================

end NumStability
