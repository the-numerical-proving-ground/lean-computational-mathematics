-- ComputationalMathematics/Source/TriangularSolves/Accumulation/AsymptoticBounds/FanInExecutor/FirstOrderForwardError.lean
--
-- Canonical destination introduced by reorganization wave R03
-- (phase branch B0005, projection P0005).
--
-- Whole-owner block relocation.
-- Historical owner: the related development. Public names, namespaces, kinds, visibility,
-- types, attributes and proofs are preserved exactly; private names carry
-- only the approved P0005 module-prefix normalization.

import ComputationalMathematics.Algorithms.Summation.Compensated.FiniteFormat
import ComputationalMathematics.Analysis.FirstOrder.AsymptoticFamilies
import ComputationalMathematics.Source.RoundingError.Summation.DoubleCompensation.SourceClosure.Basic
import ComputationalMathematics.Source.LinearSystemConditioning.Scaling.Equilibration.Basic
import ComputationalMathematics.Source.LinearSystemConditioning.InverseSensitivity.SourceEndpoint.Basic
import ComputationalMathematics.Source.LinearSystemConditioning.Singularity.ComponentwiseDistance.Basic
import ComputationalMathematics.Source.OrthogonalFactorizations.PivotSelection.ColumnPivotedQR.Basic
import ComputationalMathematics.Source.TriangularSolves.Accumulation.ExecutorBounds.FanInProduct.Basic
import ComputationalMathematics.Source.TriangularSolves.Comparison.BidiagonalComparison.Basic
import ComputationalMathematics.Source.TriangularSolves.Accumulation.FanInAsymptotics.Basic
import ComputationalMathematics.Source.TriangularSolves.Accumulation.FanInCore.ResidualForwardBounds
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.DoolittleResiduals
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.FactorSensitivity.Barrlund.Basic
import ComputationalMathematics.Source.LUFactorization.ErrorAnalysis.FactorSensitivity.Sun.Basic
import ComputationalMathematics.Source.OrthogonalFactorizations.Householder.BackwardError.ColumnPivot

/-!
# FirstOrderForwardError

Relocated from the related development by wave R03 under the frozen B0005 declaration
route and the P0005 baseline projection.
-/


/-!
# First Order Forward Error

Historical path, retained so existing imports of the related development
keep resolving. Most of its declarations moved unchanged to the
canonical modules imported above.

The declarations still defined below are private declarations and
their users. Lean mangles a private name to
`_private.<module>.<n>.<name>`, so relocating one renames it and
breaks the frozen declaration graph; anything referring to one must
therefore stay with it. This module is a declaration-bearing facade,
not a pure import shim.
-/

open Filter Asymptotics
open scoped BigOperators
open scoped Topology
open scoped Matrix.Norms.Operator

namespace NumStability

private theorem fanIn7AbsApply_nonneg (n : ℕ)
    (M1 M2 M3 M4 M5 M6 M7 : Fin n → Fin n → ℝ)
    (b : Fin n → ℝ) :
    ∀ i, 0 ≤ fanIn7AbsApply n M1 M2 M3 M4 M5 M6 M7 b i := by
  have hmul (A B : Fin n → Fin n → ℝ)
      (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) :
      ∀ i j, 0 ≤ matMul n A B i j := by
    intro i j
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hA i k) (hB k j))
  have hmulVec (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
      (hA : ∀ i j, 0 ≤ A i j) (hx : ∀ i, 0 ≤ x i) :
      ∀ i, 0 ≤ matMulVec n A x i := by
    intro i
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hA i k) (hx k))
  have habs (A : Fin n → Fin n → ℝ) :
      ∀ i j, 0 ≤ absMatrix n A i j := fun i j => abs_nonneg (A i j)
  have h76 := hmul (absMatrix n M7) (absMatrix n M6) (habs M7) (habs M6)
  have h54 := hmul (absMatrix n M5) (absMatrix n M4) (habs M5) (habs M4)
  have h7654 := hmul
    (matMul n (absMatrix n M7) (absMatrix n M6))
    (matMul n (absMatrix n M5) (absMatrix n M4)) h76 h54
  have h32 := hmul (absMatrix n M3) (absMatrix n M2) (habs M3) (habs M2)
  have h321 := hmul
    (matMul n (absMatrix n M3) (absMatrix n M2))
    (absMatrix n M1) h32 (habs M1)
  have hall := hmul
    (matMul n
      (matMul n (absMatrix n M7) (absMatrix n M6))
      (matMul n (absMatrix n M5) (absMatrix n M4)))
    (matMul n
      (matMul n (absMatrix n M3) (absMatrix n M2))
      (absMatrix n M1)) h7654 h321
  exact hmulVec _ (absVec n b) hall (fun i => abs_nonneg (b i))

/-- Family-level for the literal rounded fan-in executor. Unlike a
pointwise existential `O(u²)`, this statement has one uniform Landau constant
along the family and therefore records a genuine first-order expansion. -/
theorem fanIn7Executor_family_firstOrder
    {ι : Type*} {l : Filter ι} (fp : ι → FPModel)
    (hu : Tendsto (fun t => (fp t).u) l (𝓝 0))
    (n : ℕ) (M1 M2 M3 M4 M5 M6 M7 : Fin n → Fin n → ℝ)
    (b : Fin n → ℝ) (hvalid : ∀ t, gammaValid (fp t) n)
    (i : Fin n) :
    FamilyFirstOrderLe l (fun t => (fp t).u)
      (fun t => (7 * (n : ℝ) * (fp t).u) *
        fanIn7AbsApply n M1 M2 M3 M4 M5 M6 M7 b i)
      (fun t =>
        |fanIn7Executor (fp t) n M1 M2 M3 M4 M5 M6 M7 b i -
          fanIn7Apply n M1 M2 M3 M4 M5 M6 M7 b i|) := by
  let E := fanIn7AbsApply n M1 M2 M3 M4 M5 M6 M7 b i
  refine ⟨fun t => E * fanIn7CoefficientRemainder (fp t) n,
    ?_, ?_, ?_⟩
  · intro t
    exact mul_nonneg
      (fanIn7AbsApply_nonneg n M1 M2 M3 M4 M5 M6 M7 b i)
      (fanIn7CoefficientRemainder_nonneg (fp t) n (hvalid t))
  · intro t
    have h := fanIn7Executor_forward_first_order_remainder_bound
      (fp t) n M1 M2 M3 M4 M5 M6 M7 b (hvalid t) i
    simpa only [E, mul_comm E] using h
  · simpa only [E] using
      (fanIn7CoefficientRemainder_isBigO_unit_sq fp n hu).const_mul_left E

/-- Family-level for the literal executor. It upgrades the existing
named remainder split to an actual `O(u²)` residual statement.  Its leading
matrix is intentionally the honest global raw envelope; the source's sharper
five-factor leading term is obtained below from the local perturbation tree. -/
theorem fanIn7Executor_residual_family_firstOrder
    {ι : Type*} {l : Filter ι} (fp : ι → FPModel)
    (hu : Tendsto (fun t => (fp t).u) l (𝓝 0))
    (n : ℕ) (L M1 M2 M3 M4 M5 M6 M7 : Fin n → Fin n → ℝ)
    (b : Fin n → ℝ) (hvalid : ∀ t, gammaValid (fp t) n)
    (hsolve :
      matMulVec n L (fanIn7Apply n M1 M2 M3 M4 M5 M6 M7 b) = b)
    (i : Fin n) :
    FamilyFirstOrderLe l (fun t => (fp t).u)
      (fun t => (7 * (n : ℝ) * (fp t).u) *
        matMulVec n (absMatrix n L)
          (fanIn7AbsApply n M1 M2 M3 M4 M5 M6 M7 b) i)
      (fun t =>
        |b i - matMulVec n L
          (fanIn7Executor (fp t) n
            M1 M2 M3 M4 M5 M6 M7 b) i|) := by
  let E : Fin n → ℝ :=
    fanIn7AbsApply n M1 M2 M3 M4 M5 M6 M7 b
  let R : ℝ := matMulVec n (absMatrix n L) E i
  have hR : 0 ≤ R := by
    exact Finset.sum_nonneg (fun j _ =>
      mul_nonneg (abs_nonneg (L i j))
        (fanIn7AbsApply_nonneg n M1 M2 M3 M4 M5 M6 M7 b j))
  refine ⟨fun t => R * fanIn7CoefficientRemainder (fp t) n,
    ?_, ?_, ?_⟩
  · intro t
    exact mul_nonneg hR
      (fanIn7CoefficientRemainder_nonneg (fp t) n (hvalid t))
  · intro t
    have h := fanIn7Executor_residual_first_order_remainder_bound
      (fp t) n L M1 M2 M3 M4 M5 M6 M7 b (hvalid t) hsolve i
    let a : ℝ := 7 * (n : ℝ) * (fp t).u
    let r : ℝ := fanIn7CoefficientRemainder (fp t) n
    have hexpand :
        matMulVec n (absMatrix n L) (fun j => a * E j + r * E j) i =
          a * R + R * r := by
      calc
        matMulVec n (absMatrix n L) (fun j => a * E j + r * E j) i =
            matMulVec n (absMatrix n L) (fun j => a * E j) i +
              matMulVec n (absMatrix n L) (fun j => r * E j) i := by
                exact congrFun
                  (matMulVec_add_right n (absMatrix n L)
                    (fun j => a * E j) (fun j => r * E j)) i
        _ = a * R + r * R := by
              rw [congrFun (matMulVec_const_mul_right n (absMatrix n L) a E) i,
                congrFun (matMulVec_const_mul_right n (absMatrix n L) r E) i]
        _ = a * R + R * r := by ring
    change |b i - matMulVec n L
        (fanIn7Executor (fp t) n M1 M2 M3 M4 M5 M6 M7 b) i| ≤
      (7 * (n : ℝ) * (fp t).u) * R +
        R * fanIn7CoefficientRemainder (fp t) n
    exact le_trans h (by simpa [a, r, E, R] using le_of_eq hexpand)
  · simpa only [R] using
      (fanIn7CoefficientRemainder_isBigO_unit_sq fp n hu).const_mul_left R

end NumStability
