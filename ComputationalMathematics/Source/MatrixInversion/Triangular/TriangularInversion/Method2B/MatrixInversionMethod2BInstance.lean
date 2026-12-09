import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Orthogonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.DotProduct
import ComputationalMathematics.Algorithms.LU.GaussianElimination
import ComputationalMathematics.Algorithms.LU.GrowthFactor
import ComputationalMathematics.Algorithms.LU.LUSolve
import ComputationalMathematics.Algorithms.LinearSystems.LU.BlockLU.FirstOrderModels
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.BackSubstitution
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.ForwardSubstitution
import ComputationalMathematics.Algorithms.MatMul
import ComputationalMathematics.Algorithms.MatVec
import ComputationalMathematics.Algorithms.TestMatrices.UpperTriangularStress
import ComputationalMathematics.Analysis.Error.RoundingProducts.Core
import ComputationalMathematics.Analysis.FirstOrder.FixedPrecision
import ComputationalMathematics.Analysis.ForwardError
import ComputationalMathematics.Analysis.MatrixAlgebra
import ComputationalMathematics.Analysis.MatrixNorms.EntrywiseMaximum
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
import ComputationalMathematics.Source.BlockFactorizations.Foundations.OperationModels
import ComputationalMathematics.Source.MatrixInversion.ErrorAnalysis.Perturbation.InverseErrorAnalysis.MatrixInversion
import ComputationalMathematics.Source.MatrixInversion.Triangular.TriangularInversion.Method2.Method2Loop
import ComputationalMathematics.Source.MatrixInversion.Triangular.TriangularInversion.Method2B.MatrixInversion

/-!
# TriangularInversion Method2B MatrixInversionMethod2BInstance

Canonical destination for material split out of
`NumStability.Algorithms.MatrixInversionMethod2BInstance` by wave W08 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open scoped BigOperators

namespace NumStability

namespace MatrixInverseAnalysis

/-- The first rounded product in Method 2B, `T_hat = fl(X22 * L21)`. -/
noncomputable def method2B_flFirstProduct (fp : FPModel) {m r : ℕ}
    (X22 : Fin r → Fin r → ℝ) (L21 : Fin r → Fin m → ℝ) :
    Fin r → Fin m → ℝ :=
  fl_matMul fp r r m X22 L21

/-- The unsigned second rounded product, `fl(T_hat * X11)`. -/
noncomputable def method2B_flSecondProduct (fp : FPModel) {m r : ℕ}
    (X22 : Fin r → Fin r → ℝ) (L21 : Fin r → Fin m → ℝ)
    (X11 : Fin m → Fin m → ℝ) : Fin r → Fin m → ℝ :=
  fl_matMul fp r m m (method2B_flFirstProduct fp X22 L21) X11

/-- The actual two-`fl_matMul` Method 2B update.  Negation is exact here, as in
    the repository's equation update surface. -/
noncomputable def method2B_flUpdate (fp : FPModel) {m r : ℕ}
    (X22 : Fin r → Fin r → ℝ) (L21 : Fin r → Fin m → ℝ)
    (X11 : Fin m → Fin m → ℝ) : Fin r → Fin m → ℝ :=
  fun i j => -method2B_flSecondProduct fp X22 L21 X11 i j

/-- 's exact decomposition specialized to the general actual
    two-product update.  Its perturbation is bounded nondefinitionally below. -/
theorem method2B_flUpdate_decomposition (fp : FPModel) {m r : ℕ}
    (X22 : Fin r → Fin r → ℝ) (L21 : Fin r → Fin m → ℝ)
    (X11 : Fin m → Fin m → ℝ) (i : Fin r) (j : Fin m) :
    method2B_flUpdate fp X22 L21 X11 i j =
      method2BBlockUpdateExact X22 L21 X11 i j +
        method2BBlockUpdateDelta
          (method2B_flUpdate fp X22 L21 X11) X22 L21 X11 i j :=
  method2B_block_update_decomposition
    (method2B_flUpdate fp X22 L21 X11) X22 L21 X11 i j

/-- Componentwise absolute triple-product envelope `|X22| |L21| |X11|`. -/
noncomputable def method2B_absTripleBudget {m r : ℕ}
    (X22 : Fin r → Fin r → ℝ) (L21 : Fin r → Fin m → ℝ)
    (X11 : Fin m → Fin m → ℝ) : Fin r → Fin m → ℝ :=
  fun i j =>
    ∑ k : Fin m, (∑ l : Fin r, |X22 i l| * |L21 l k|) * |X11 k j|

/-- The first product's exact perturbation. -/
noncomputable def method2B_flFirstDelta (fp : FPModel) {m r : ℕ}
    (X22 : Fin r → Fin r → ℝ) (L21 : Fin r → Fin m → ℝ) :
    Fin r → Fin m → ℝ :=
  fun i k => method2B_flFirstProduct fp X22 L21 i k -
    rectMatMul X22 L21 i k

/-- The second product's exact perturbation, relative to its computed
    first factor `T_hat`. -/
noncomputable def method2B_flSecondDelta (fp : FPModel) {m r : ℕ}
    (X22 : Fin r → Fin r → ℝ) (L21 : Fin r → Fin m → ℝ)
    (X11 : Fin m → Fin m → ℝ) : Fin r → Fin m → ℝ :=
  fun i j => method2B_flSecondProduct fp X22 L21 X11 i j -
    rectMatMul (method2B_flFirstProduct fp X22 L21) X11 i j

/-- The first actual rounded product satisfies the componentwise matrix-product
    error bound for every compatible block size. -/
theorem method2B_flFirstProduct_error_bound (fp : FPModel) {m r : ℕ}
    (X22 : Fin r → Fin r → ℝ) (L21 : Fin r → Fin m → ℝ)
    (hr : gammaValid fp r) (i : Fin r) (k : Fin m) :
    |method2B_flFirstProduct fp X22 L21 i k -
        rectMatMul X22 L21 i k| ≤
      gamma fp r * ∑ l : Fin r, |X22 i l| * |L21 l k| := by
  simpa [method2B_flFirstProduct, rectMatMul] using
    matMul_error_bound fp r r m X22 L21 hr i k

/-- The second actual rounded product satisfies the componentwise matrix-product
    error bound with the computed first factor. -/
theorem method2B_flSecondProduct_error_bound (fp : FPModel) {m r : ℕ}
    (X22 : Fin r → Fin r → ℝ) (L21 : Fin r → Fin m → ℝ)
    (X11 : Fin m → Fin m → ℝ) (hm : gammaValid fp m)
    (i : Fin r) (j : Fin m) :
    |method2B_flSecondProduct fp X22 L21 X11 i j -
        rectMatMul (method2B_flFirstProduct fp X22 L21) X11 i j| ≤
      gamma fp m * ∑ k : Fin m,
        |method2B_flFirstProduct fp X22 L21 i k| * |X11 k j| := by
  simpa [method2B_flSecondProduct, rectMatMul] using
    matMul_error_bound fp r m m
      (method2B_flFirstProduct fp X22 L21) X11 hm i j

/--  wrapper for the first Method 2B product. The scalar
    `FirstOrderLe` remainder is supplied by 's conventional-product
    theorem, with `c₁ = r²`. -/
theorem method2B_flFirstProduct_firstOrderSpec (fp : FPModel) {m r : ℕ}
    (hr0 : 0 < r) (hm0 : 0 < m)
    (X22 : Fin r → Fin r → ℝ) (L21 : Fin r → Fin m → ℝ)
    (hr : gammaValid fp r) :
    MatMulFirstOrderSpec fp.u ((r : ℝ) ^ 2)
      (maxEntryNormRect hr0 hr0 X22) (maxEntryNormRect hr0 hm0 L21)
      (maxEntryNormRect hr0 hm0 (method2B_flFirstDelta fp X22 L21))
      X22 L21 (method2B_flFirstProduct fp X22 L21)
      (method2B_flFirstDelta fp X22 L21) := by
  simpa [method2B_flFirstProduct, method2B_flFirstDelta,
    rectMatMul] using!
    conventional_matmul_spec_c1_maxEntry
      fp hr0 hr0 hm0 X22 L21 hr

/-- The explicit `FirstOrderLe` consequence of the first equation
    wrapper. -/
theorem method2B_flFirstDelta_firstOrderLe (fp : FPModel) {m r : ℕ}
    (hr0 : 0 < r) (hm0 : 0 < m)
    (X22 : Fin r → Fin r → ℝ) (L21 : Fin r → Fin m → ℝ)
    (hr : gammaValid fp r) :
    FirstOrderLe fp.u
      (((r : ℝ) ^ 2) * fp.u * maxEntryNormRect hr0 hr0 X22 *
        maxEntryNormRect hr0 hm0 L21)
      (maxEntryNormRect hr0 hm0 (method2B_flFirstDelta fp X22 L21)) := by
  simpa [MatMulFirstOrderBound] using
    (method2B_flFirstProduct_firstOrderSpec
      fp hr0 hm0 X22 L21 hr).norm_bound

/--  wrapper for the second Method 2B product, now with
    `c₁ = m²` and the computed first product as its left factor. -/
theorem method2B_flSecondProduct_firstOrderSpec (fp : FPModel) {m r : ℕ}
    (hr0 : 0 < r) (hm0 : 0 < m)
    (X22 : Fin r → Fin r → ℝ) (L21 : Fin r → Fin m → ℝ)
    (X11 : Fin m → Fin m → ℝ) (hm : gammaValid fp m) :
    MatMulFirstOrderSpec fp.u ((m : ℝ) ^ 2)
      (maxEntryNormRect hr0 hm0
        (method2B_flFirstProduct fp X22 L21))
      (maxEntryNormRect hm0 hm0 X11)
      (maxEntryNormRect hr0 hm0
        (method2B_flSecondDelta fp X22 L21 X11))
      (method2B_flFirstProduct fp X22 L21) X11
      (method2B_flSecondProduct fp X22 L21 X11)
      (method2B_flSecondDelta fp X22 L21 X11) := by
  simpa [method2B_flSecondProduct, method2B_flSecondDelta,
    rectMatMul] using!
    conventional_matmul_spec_c1_maxEntry
      fp hr0 hm0 hm0 (method2B_flFirstProduct fp X22 L21) X11 hm

/-- The explicit `FirstOrderLe` consequence of the second equation
    wrapper. -/
theorem method2B_flSecondDelta_firstOrderLe (fp : FPModel) {m r : ℕ}
    (hr0 : 0 < r) (hm0 : 0 < m)
    (X22 : Fin r → Fin r → ℝ) (L21 : Fin r → Fin m → ℝ)
    (X11 : Fin m → Fin m → ℝ) (hm : gammaValid fp m) :
    FirstOrderLe fp.u
      (((m : ℝ) ^ 2) * fp.u *
        maxEntryNormRect hr0 hm0
          (method2B_flFirstProduct fp X22 L21) *
        maxEntryNormRect hm0 hm0 X11)
      (maxEntryNormRect hr0 hm0
        (method2B_flSecondDelta fp X22 L21 X11)) := by
  simpa [MatMulFirstOrderBound] using
    (method2B_flSecondProduct_firstOrderSpec
      fp hr0 hm0 X22 L21 X11 hm).norm_bound

/-- The absolute triple-product envelope is nonnegative entrywise. -/
theorem method2B_absTripleBudget_nonneg {m r : ℕ}
    (X22 : Fin r → Fin r → ℝ) (L21 : Fin r → Fin m → ℝ)
    (X11 : Fin m → Fin m → ℝ) (i : Fin r) (j : Fin m) :
    0 ≤ method2B_absTripleBudget X22 L21 X11 i j := by
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg
    (Finset.sum_nonneg (fun l _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    (abs_nonneg _)

/-- The first rounded product is bounded by `(1 + gamma_r) |X22| |L21|`.
    This is the bridge needed to compose the second product error explicitly. -/
theorem method2B_flFirstProduct_abs_bound (fp : FPModel) {m r : ℕ}
    (X22 : Fin r → Fin r → ℝ) (L21 : Fin r → Fin m → ℝ)
    (hr : gammaValid fp r) (i : Fin r) (k : Fin m) :
    |method2B_flFirstProduct fp X22 L21 i k| ≤
      (1 + gamma fp r) * (∑ l : Fin r, |X22 i l| * |L21 l k|) := by
  have herror := method2B_flFirstProduct_error_bound fp X22 L21 hr i k
  have hexact :
      |rectMatMul X22 L21 i k| ≤ ∑ l : Fin r, |X22 i l| * |L21 l k| := by
    calc
      |rectMatMul X22 L21 i k|
          = |∑ l : Fin r, X22 i l * L21 l k| := by rfl
      _ ≤ ∑ l : Fin r, |X22 i l * L21 l k| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l : Fin r, |X22 i l| * |L21 l k| := by
        apply Finset.sum_congr rfl
        intro l _
        rw [abs_mul]
  calc
    |method2B_flFirstProduct fp X22 L21 i k|
        = |(method2B_flFirstProduct fp X22 L21 i k -
              rectMatMul X22 L21 i k) + rectMatMul X22 L21 i k| := by
            congr 1
            ring
    _ ≤ |method2B_flFirstProduct fp X22 L21 i k -
            rectMatMul X22 L21 i k| + |rectMatMul X22 L21 i k| := abs_add_le _ _
    _ ≤ gamma fp r * (∑ l : Fin r, |X22 i l| * |L21 l k|) +
          (∑ l : Fin r, |X22 i l| * |L21 l k|) := add_le_add herror hexact
    _ = (1 + gamma fp r) * (∑ l : Fin r, |X22 i l| * |L21 l k|) := by ring

/-- Explicit two-product composition.  The first term is the second
    multiplication's own error; the second is the first multiplication error
    propagated through `X11`. -/
theorem method2B_flUpdate_error_bound_explicit (fp : FPModel) {m r : ℕ}
    (X22 : Fin r → Fin r → ℝ) (L21 : Fin r → Fin m → ℝ)
    (X11 : Fin m → Fin m → ℝ) (hr : gammaValid fp r)
    (hm : gammaValid fp m) (i : Fin r) (j : Fin m) :
    |method2B_flUpdate fp X22 L21 X11 i j -
        method2BBlockUpdateExact X22 L21 X11 i j| ≤
      gamma fp m * (∑ k : Fin m,
        |method2B_flFirstProduct fp X22 L21 i k| * |X11 k j|) +
      gamma fp r * method2B_absTripleBudget X22 L21 X11 i j := by
  let That := method2B_flFirstProduct fp X22 L21
  let T := rectMatMul X22 L21
  let P := method2B_flSecondProduct fp X22 L21 X11
  have hsecond :
      |P i j - rectMatMul That X11 i j| ≤
        gamma fp m * ∑ k : Fin m, |That i k| * |X11 k j| := by
    simpa [P, That] using
      method2B_flSecondProduct_error_bound fp X22 L21 X11 hm i j
  have hprop :
      |rectMatMul That X11 i j - rectMatMul T X11 i j| ≤
        gamma fp r * method2B_absTripleBudget X22 L21 X11 i j := by
    calc
      |rectMatMul That X11 i j - rectMatMul T X11 i j|
          = |∑ k : Fin m, (That i k - T i k) * X11 k j| := by
              simp only [rectMatMul]
              congr 1
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro k _
              ring
      _ ≤ ∑ k : Fin m, |(That i k - T i k) * X11 k j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin m, |That i k - T i k| * |X11 k j| := by
        apply Finset.sum_congr rfl
        intro k _
        rw [abs_mul]
      _ ≤ ∑ k : Fin m,
          (gamma fp r * ∑ l : Fin r, |X22 i l| * |L21 l k|) * |X11 k j| := by
        apply Finset.sum_le_sum
        intro k _
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        simpa [That, T] using
          method2B_flFirstProduct_error_bound fp X22 L21 hr i k
      _ = gamma fp r * method2B_absTripleBudget X22 L21 X11 i j := by
        unfold method2B_absTripleBudget
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
  change |-method2B_flSecondProduct fp X22 L21 X11 i j -
      (-rectMatMul (rectMatMul X22 L21) X11 i j)| ≤ _
  rw [show -method2B_flSecondProduct fp X22 L21 X11 i j -
      (-rectMatMul (rectMatMul X22 L21) X11 i j) =
      -(P i j - rectMatMul T X11 i j) by dsimp [P, T]; ring, abs_neg]
  calc
    |P i j - rectMatMul T X11 i j|
        = |(P i j - rectMatMul That X11 i j) +
            (rectMatMul That X11 i j - rectMatMul T X11 i j)| := by
          congr 1
          ring
    _ ≤ |P i j - rectMatMul That X11 i j| +
          |rectMatMul That X11 i j - rectMatMul T X11 i j| := abs_add_le _ _
    _ ≤ gamma fp m * (∑ k : Fin m, |That i k| * |X11 k j|) +
          gamma fp r * method2B_absTripleBudget X22 L21 X11 i j :=
      add_le_add hsecond hprop

/-- Closed componentwise bound for the general two-`fl_matMul` update:
    `(gamma_m + gamma_r + gamma_m*gamma_r) |X22| |L21| |X11|`. -/
theorem method2B_flUpdate_error_bound (fp : FPModel) {m r : ℕ}
    (X22 : Fin r → Fin r → ℝ) (L21 : Fin r → Fin m → ℝ)
    (X11 : Fin m → Fin m → ℝ) (hr : gammaValid fp r)
    (hm : gammaValid fp m) (i : Fin r) (j : Fin m) :
    |method2B_flUpdate fp X22 L21 X11 i j -
        method2BBlockUpdateExact X22 L21 X11 i j| ≤
      (gamma fp m + gamma fp r + gamma fp m * gamma fp r) *
        method2B_absTripleBudget X22 L21 X11 i j := by
  have hexplicit :=
    method2B_flUpdate_error_bound_explicit fp X22 L21 X11 hr hm i j
  have hgm : 0 ≤ gamma fp m := gamma_nonneg fp hm
  have hsum :
      (∑ k : Fin m,
          |method2B_flFirstProduct fp X22 L21 i k| * |X11 k j|) ≤
        (1 + gamma fp r) *
          method2B_absTripleBudget X22 L21 X11 i j := by
    calc
      (∑ k : Fin m,
          |method2B_flFirstProduct fp X22 L21 i k| * |X11 k j|)
          ≤ ∑ k : Fin m,
              ((1 + gamma fp r) *
                (∑ l : Fin r, |X22 i l| * |L21 l k|)) * |X11 k j| := by
            apply Finset.sum_le_sum
            intro k _
            exact mul_le_mul_of_nonneg_right
              (method2B_flFirstProduct_abs_bound fp X22 L21 hr i k)
              (abs_nonneg _)
      _ = (1 + gamma fp r) *
          method2B_absTripleBudget X22 L21 X11 i j := by
            unfold method2B_absTripleBudget
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            ring
  calc
    |method2B_flUpdate fp X22 L21 X11 i j -
        method2BBlockUpdateExact X22 L21 X11 i j|
        ≤ gamma fp m * (∑ k : Fin m,
            |method2B_flFirstProduct fp X22 L21 i k| * |X11 k j|) +
          gamma fp r * method2B_absTripleBudget X22 L21 X11 i j :=
      hexplicit
    _ ≤ gamma fp m * ((1 + gamma fp r) *
            method2B_absTripleBudget X22 L21 X11 i j) +
          gamma fp r * method2B_absTripleBudget X22 L21 X11 i j :=
      add_le_add (mul_le_mul_of_nonneg_left hsum hgm) (le_refl _)
    _ = (gamma fp m + gamma fp r + gamma fp m * gamma fp r) *
          method2B_absTripleBudget X22 L21 X11 i j := by ring

/-- General operational form of. Unlike the generic
    definitional decomposition, this package is instantiated by the actual two
    rounded products and its perturbation envelope is proved from
    `matMul_error_bound`. -/
theorem method2B_flUpdate_spec (fp : FPModel) {m r : ℕ}
    (X22 : Fin r → Fin r → ℝ) (L21 : Fin r → Fin m → ℝ)
    (X11 : Fin m → Fin m → ℝ) (hr : gammaValid fp r)
    (hm : gammaValid fp m) :
    Method2BBlockUpdateSpec (method2B_flUpdate fp X22 L21 X11)
      X22 L21 X11 (gamma fp m + gamma fp r + gamma fp m * gamma fp r)
      (method2B_absTripleBudget X22 L21 X11) := by
  apply method2B_block_update_spec_of_product_error
  intro i j
  exact method2B_flUpdate_error_bound fp X22 L21 X11 hr hm i j

/-- Method 2B diagonal block `L11 = [[1, 0], [-t, 1]]` (unit lower triangular,
    ill conditioned for large `t`). -/
noncomputable def method2B_L11 (t : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![1, 0], ![-t, 1]]

/-- Exact inverse of `L11`: `X11 = [[1, 0], [t, 1]]`.  Here `X11 L11 = I`
    holds exactly, modelling "X11 computed by Method 2" at its best case. -/
noncomputable def method2B_X11 (t : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![1, 0], ![t, 1]]

/-- Trailing diagonal-block inverse `X̂22` (a fixed nonzero `1×1` value). -/
noncomputable def method2B_X22 : Fin 1 → Fin 1 → ℝ :=
  fun _ _ => 2

/-- Rectangular lower-left block `L21` (a fixed nonzero `1×2` block). -/
noncomputable def method2B_L21 : Fin 1 → Fin 2 → ℝ :=
  ![![3, 5]]

/-- The chosen abstract block-update perturbation `Δ = [0, ε]`, placed in the
    second column so that postmultiplication by the large `L11` entry `-t`
    amplifies its absolute size. -/
noncomputable def method2B_delta (ε : ℝ) : Fin 1 → Fin 2 → ℝ :=
  ![![0, ε]]

/-- The rounded off-diagonal block:
    `X̂21 = -X̂22 L21 X̂11 + Δ`, i.e. the exact Method 2B triple product plus the
    explicit product-rounding perturbation `Δ`. -/
noncomputable def method2B_X21hat (ε t : ℝ) : Fin 1 → Fin 2 → ℝ :=
  fun i j =>
    method2BBlockUpdateExact
        method2B_X22 method2B_L21 (method2B_X11 t) i j +
      method2B_delta ε i j

/-- `X̂11 L11 = I` exactly: `X11 = [[1,0],[t,1]]` is a left inverse of
    `L11 = [[1,0],[-t,1]]`.  This is the "X11 computed by Method 2" premise of
    the residual analysis, in its exact best case. -/
theorem method2B_left_inverse (t : ℝ) :
    IsLeftInverse 2 (method2B_L11 t) (method2B_X11 t) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [method2B_L11, method2B_X11, Fin.sum_univ_two]

/-- The Method 2B block-update perturbation of this instance is exactly the
    explicit `Δ = [0, ε]` (the exact triple product cancels). -/
theorem method2B_delta_eq (ε t : ℝ) :
    method2BBlockUpdateDelta (method2B_X21hat ε t)
        method2B_X22 method2B_L21 (method2B_X11 t) =
      method2B_delta ε := by
  funext i j
  simp [method2BBlockUpdateDelta, method2B_X21hat]

/-- The perturbation satisfies the generic block-update package with parameter
    `ε` and the chosen unit envelope `absBound ≡ 1`.  This theorem alone does
    not identify that envelope with `|X22| |L21| |X11|`; the general operational
    theorem above and the fixed execution below supply actual product bounds. -/
theorem method2B_spec (ε t : ℝ) (hε : 0 ≤ ε) :
    Method2BBlockUpdateSpec (method2B_X21hat ε t)
      method2B_X22 method2B_L21 (method2B_X11 t)
      ε (fun _ _ => 1) := by
  apply method2B_block_update_spec_of_product_error
  intro i j
  have hΔ :
      method2B_X21hat ε t i j -
        method2BBlockUpdateExact method2B_X22
          method2B_L21 (method2B_X11 t) i j =
        method2B_delta ε i j := by
    simp [method2B_X21hat]
  rw [hΔ]
  fin_cases j <;>
    simp [method2B_delta, abs_of_nonneg, hε]

/-- **Named residual (absolute-error calculation).**  The propagated block-update
    perturbation `Δ L11`, which by the equation residual identity equals the whole
    off-diagonal left residual `X̂21 L11 + X̂22 L21`, has `(0,0)` entry exactly
    `-(ε·t)`.  This is an absolute amplification statement only; the
    source-shaped right-hand side in the relation also grows with `t`. -/
theorem method2B_residual_value (ε t : ℝ) :
    rectMatMul (method2B_delta ε) (method2B_L11 t)
        (0 : Fin 1) (0 : Fin 2) = -(ε * t) := by
  simp [rectMatMul, Fin.sum_univ_two, method2B_delta,
    method2B_L11]

/-- **Abstract Method 2B absolute-budget example.**

    For any positive roundoff level `ε` and any conditioning `t > 1`, the
    concrete instance's off-diagonal left-residual block
    `X̂21 L11 + X̂22 L21` cannot satisfy the absolute budget `ε`: it already
    violates it in the `(0,0)` entry, where the residual has magnitude `ε·t`.

    This derives the "large propagated delta" hypothesis that the
    `method2B_no_small_offdiag_residual_of_propagated_delta`
    wrapper left assumed, for the chosen abstract block-update error
    amplified by an ill-conditioned `L11`.  It does not assert failure of the
    normalized source bound. -/
theorem method2B_offdiag_residual_exceeds_absolute_epsilon_budget
    (ε t : ℝ) (hε : 0 < ε) (ht : 1 < t) :
    ¬ (∀ (i : Fin 1) (j : Fin 2),
        |rectMatMul (method2B_X21hat ε t) (method2B_L11 t) i j +
            rectMatMul method2B_X22 method2B_L21 i j| ≤ ε) := by
  have hεt : (0 : ℝ) < ε * t := mul_pos hε (lt_trans one_pos ht)
  refine
    method2B_no_small_offdiag_residual_of_propagated_delta
      (method2B_L11 t) (method2B_X11 t)
      (method2B_X21hat ε t) method2B_X22 method2B_L21
      ε (fun _ _ => 1) (fun _ _ => ε)
      (method2B_spec ε t (le_of_lt hε))
      (method2B_left_inverse t)
      (i0 := (0 : Fin 1)) (j0 := (0 : Fin 2)) ?_
  -- Derive the largeness: `ε < |Δ L11 (0,0)| = ε·t`.
  rw [method2B_delta_eq ε t, method2B_residual_value ε t,
    abs_neg, abs_of_pos hεt]
  nlinarith [hε, ht]

/-- **Unbounded absolute amplification.**  For a fixed positive roundoff
    level `ε`, the `(0,0)` off-diagonal residual entry exceeds any prescribed
    absolute bound `C` once the conditioning parameter is large enough.  The
    matrix-dependent factor in the relation grows at the same time, so this theorem
    is not a normalized-residual counterexample. -/
theorem method2B_absolute_residual_amplification_unbounded
    (ε : ℝ) (hε : 0 < ε) (C : ℝ) :
    ∃ t : ℝ, C < |rectMatMul (method2B_delta ε)
        (method2B_L11 t) (0 : Fin 1) (0 : Fin 2)| := by
  refine ⟨(|C| + 1) / ε + 1, ?_⟩
  rw [method2B_residual_value]
  have ht : (0 : ℝ) < (|C| + 1) / ε + 1 := by positivity
  have hεt : (0 : ℝ) < ε * ((|C| + 1) / ε + 1) := mul_pos hε ht
  rw [abs_neg, abs_of_pos hεt]
  have hCle : C ≤ |C| := le_abs_self C
  have hexp : ε * ((|C| + 1) / ε + 1) = (|C| + 1) + ε := by
    field_simp
  rw [hexp]
  linarith [hCle, hε]

/-- A deterministic -model realization in which only `1 * 1` rounds,
    with relative error `u`; all other primitive operations are exact. -/
noncomputable def method2B_selectiveModel (u : ℝ) (hu : 0 ≤ u) : FPModel := by
  classical
  exact
    { u := u
      u_nonneg := hu
      fl_add := fun x y => x + y
      fl_sub := fun x y => x - y
      fl_mul := fun x y =>
        if x = 1 ∧ y = 1 then (x * y) * (1 + u) else x * y
      fl_div := fun x y => x / y
      fl_sqrt := fun x => Real.sqrt x
      fl_add_zero := by
        intro x
        ring
      model_add := by
        intro x y
        refine ⟨0, ?_, ?_⟩
        · simpa using hu
        · ring
      model_sub := by
        intro x y
        refine ⟨0, ?_, ?_⟩
        · simpa using hu
        · ring
      model_mul := by
        intro x y
        by_cases hxy : x = 1 ∧ y = 1
        · refine ⟨u, ?_, ?_⟩
          · simp [abs_of_nonneg hu]
          · simp [hxy]
        · refine ⟨0, ?_, ?_⟩
          · simpa using hu
          · simp [hxy]
      model_div := by
        intro x y _hy
        refine ⟨0, ?_, ?_⟩
        · simpa using hu
        · ring
      model_sqrt := by
        intro x _hx
        refine ⟨0, ?_, ?_⟩
        · simpa using hu
        · ring }

/-- The trailing scalar block whose Method 2 inverse is `X22 = [2]`. -/
noncomputable def method2B_exec_L22 : Fin 1 → Fin 1 → ℝ :=
  ![![(1 / 2 : ℝ)]]

/-- The concrete Method 2 loop computes the advertised trailing inverse
    `X22 = [2]` under the same selective model. -/
theorem method2B_exec_X22_from_method2 (u : ℝ) (hu : 0 ≤ u) :
    method2Inv 1 (method2B_selectiveModel u hu)
        method2B_exec_L22 = method2B_X22 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [method2Inv_diag_val, method2B_exec_L22,
    method2B_X22, method2B_selectiveModel]

/-- For `t > 1`, the concrete Method 2 loop computes
    `X11 = [[1,0],[t,1]]` from `L11 = [[1,0],[-t,1]]` under the same selective
    model.  Thus both diagonal blocks in the absolute-budget example are actual
    Method 2 outputs, not supplied inverse certificates. -/
theorem method2B_exec_X11_from_method2 (u : ℝ) (hu : 0 ≤ u) (t : ℝ)
    (ht : 1 < t) :
    method2Inv 2 (method2B_selectiveModel u hu)
        (method2B_L11 t) = method2B_X11 t := by
  have hneg : -t ≠ 1 := by linarith
  ext i j
  fin_cases i <;> fin_cases j
  · simp [method2Inv_diag_val, method2B_L11,
      method2B_X11, method2B_selectiveModel]
  · change method2Inv 2 (method2B_selectiveModel u hu)
        (method2B_L11 t) (0 : Fin 2) (1 : Fin 2) = 0
    exact method2Inv_upper 2 (method2B_selectiveModel u hu)
      (method2B_L11 t) (0 : Fin 2) (1 : Fin 2) (by omega)
  · change method2Inv 2 (method2B_selectiveModel u hu)
        (method2B_L11 t) (1 : Fin 2) (0 : Fin 2) = t
    rw [method2Inv_below 2 (method2B_selectiveModel u hu)
      (method2B_L11 t) (1 : Fin 2) (0 : Fin 2) (by omega)]
    simp [method2Inv_diag_val, method2B_L11,
      fl_dotProduct, Fin.foldl_succ, method2B_selectiveModel, hneg]
  · simp [method2Inv_diag_val, method2B_L11,
      method2B_X11, method2B_selectiveModel]

/-- Lower-left block used by the rounded execution.  Multiplication by
    `X22 = [2]` is exact in the selective model and yields `[0, 1]`. -/
noncomputable def method2B_exec_L21 : Fin 1 → Fin 2 → ℝ :=
  ![![0, (1 / 2 : ℝ)]]

/-- First Method 2B block product, computed by `fl_matMul`. -/
noncomputable def method2B_exec_temp (u : ℝ) (hu : 0 ≤ u) :
    Fin 1 → Fin 2 → ℝ :=
  fl_matMul (method2B_selectiveModel u hu) 1 1 2
    method2B_X22 method2B_exec_L21

/-- Actual Method 2B off-diagonal update: two rounded block products followed
    by exact sign negation,. -/
noncomputable def method2B_exec_X21hat (u : ℝ) (hu : 0 ≤ u) (t : ℝ) :
    Fin 1 → Fin 2 → ℝ :=
  fun i j =>
    -fl_matMul (method2B_selectiveModel u hu) 1 2 2
      (method2B_exec_temp u hu) (method2B_X11 t) i j

/-- The fixed execution is definitionally the corresponding specialization of
    the general two-`fl_matMul` update. -/
theorem method2B_exec_X21hat_eq_flUpdate (u : ℝ) (hu : 0 ≤ u) (t : ℝ) :
    method2B_exec_X21hat u hu t =
      method2B_flUpdate (method2B_selectiveModel u hu)
        method2B_X22 method2B_exec_L21
        (method2B_X11 t) := rfl

/-- The first rounded block product is exactly `[0, 1]`. -/
theorem method2B_exec_temp_eq (u : ℝ) (hu : 0 ≤ u) :
    method2B_exec_temp u hu = ![![0, 1]] := by
  ext i j
  fin_cases i
  fin_cases j
  · simp [method2B_exec_temp, method2B_exec_L21,
      method2B_X22, fl_matMul, fl_matVec, fl_dotProduct,
      method2B_selectiveModel]
  · simp [method2B_exec_temp, method2B_exec_L21,
      method2B_X22, fl_matMul, fl_matVec, fl_dotProduct,
      method2B_selectiveModel]

/-- For `t ≠ 1`, the actual second block product rounds only its `(0,1)`
    output, so the computed update is `[-t, -(1+u)]`. -/
theorem method2B_exec_X21hat_eq (u : ℝ) (hu : 0 ≤ u) (t : ℝ)
    (ht : t ≠ 1) :
    method2B_exec_X21hat u hu t = ![![-t, -(1 + u)]] := by
  unfold method2B_exec_X21hat
  rw [method2B_exec_temp_eq u hu]
  ext i j
  fin_cases i
  fin_cases j
  · simp [method2B_X11, fl_matMul, fl_matVec, fl_dotProduct,
      Fin.foldl_succ, method2B_selectiveModel, ht]
  · simp [method2B_X11, fl_matMul, fl_matVec, fl_dotProduct,
      Fin.foldl_succ, method2B_selectiveModel]

/--  for the actual execution: its block-update perturbation is
    exactly `[0, -u]`. -/
theorem method2B_exec_delta_eq (u : ℝ) (hu : 0 ≤ u) (t : ℝ)
    (ht : t ≠ 1) :
    method2BBlockUpdateDelta
        (method2B_exec_X21hat u hu t)
        method2B_X22 method2B_exec_L21
        (method2B_X11 t) = ![![0, -u]] := by
  rw [method2B_exec_X21hat_eq u hu t ht]
  ext i j
  fin_cases i
  fin_cases j
  · simp [method2BBlockUpdateDelta,
      method2BBlockUpdateExact, rectMatMul, Fin.sum_univ_two,
      method2B_X22, method2B_exec_L21,
      method2B_X11]
  · simp [method2BBlockUpdateDelta,
      method2BBlockUpdateExact, rectMatMul, Fin.sum_univ_two,
      method2B_X22, method2B_exec_L21,
      method2B_X11]

/-- The actual two-`fl_matMul` execution satisfies the source-facing
    update package with local error budget `u` and unit envelope. -/
theorem method2B_exec_spec (u : ℝ) (hu : 0 ≤ u) (t : ℝ)
    (ht : t ≠ 1) :
    Method2BBlockUpdateSpec
      (method2B_exec_X21hat u hu t)
      method2B_X22 method2B_exec_L21
      (method2B_X11 t) u (fun _ _ => 1) := by
  refine
    { update_decomposition :=
        method2B_block_update_decomposition
          (method2B_exec_X21hat u hu t)
          method2B_X22 method2B_exec_L21
          (method2B_X11 t)
      delta_bound := ?_ }
  intro i j
  rw [method2B_exec_delta_eq u hu t ht]
  fin_cases i
  fin_cases j
  · simp [hu]
  · simp [abs_of_nonneg hu]

/-- The actual rounded Method 2B execution has `(0,0)` off-diagonal left
    residual entry exactly `u*t`. -/
theorem method2B_exec_residual_value (u : ℝ) (hu : 0 ≤ u) (t : ℝ)
    (ht : t ≠ 1) :
    rectMatMul (method2B_exec_X21hat u hu t)
        (method2B_L11 t) (0 : Fin 1) (0 : Fin 2) +
      rectMatMul method2B_X22 method2B_exec_L21
        (0 : Fin 1) (0 : Fin 2) = u * t := by
  rw [method2B_exec_X21hat_eq u hu t ht]
  simp [rectMatMul, Fin.sum_univ_two, method2B_L11,
    method2B_X22, method2B_exec_L21]
  ring

/-- At the same entry, the off-diagonal block of the source scale
    `|Xhat| |L|` is `(2 + u) * t`.  This includes both
    `|X21hat| |L11|` and `|X22| |L21|`. -/
theorem method2B_exec_source_scale_value (u : ℝ) (hu : 0 ≤ u) (t : ℝ)
    (ht : 1 < t) :
    rectMatMul
        (fun i k => |method2B_exec_X21hat u hu t i k|)
        (fun k j => |method2B_L11 t k j|)
        (0 : Fin 1) (0 : Fin 2) +
      rectMatMul
        (fun i k => |method2B_X22 i k|)
        (fun k j => |method2B_exec_L21 k j|)
        (0 : Fin 1) (0 : Fin 2) = (2 + u) * t := by
  rw [method2B_exec_X21hat_eq u hu t (ne_of_gt ht)]
  have ht0 : 0 < t := lt_trans one_pos ht
  have h1u : 0 ≤ 1 + u := by linarith
  simp [rectMatMul, Fin.sum_univ_two, method2B_L11,
    method2B_X22, method2B_exec_L21,
    abs_of_pos ht0]
  rw [show -u + -1 = -(1 + u) by ring, abs_neg, abs_of_nonneg h1u]
  ring

/-- The fixed execution satisfies, rather than refutes, the coefficient-one
    source-shaped residual inequality at its selected entry. -/
theorem method2B_exec_selected_entry_satisfies_source_bound
    (u : ℝ) (hu : 0 ≤ u) (t : ℝ) (ht : 1 < t) :
    |rectMatMul (method2B_exec_X21hat u hu t)
          (method2B_L11 t) (0 : Fin 1) (0 : Fin 2) +
        rectMatMul method2B_X22 method2B_exec_L21
          (0 : Fin 1) (0 : Fin 2)| ≤
      u *
        (rectMatMul
            (fun i k => |method2B_exec_X21hat u hu t i k|)
            (fun k j => |method2B_L11 t k j|)
            (0 : Fin 1) (0 : Fin 2) +
          rectMatMul
            (fun i k => |method2B_X22 i k|)
            (fun k j => |method2B_exec_L21 k j|)
            (0 : Fin 1) (0 : Fin 2)) := by
  rw [method2B_exec_residual_value u hu t (ne_of_gt ht),
    method2B_exec_source_scale_value u hu t ht]
  have ht0 : 0 ≤ t := le_of_lt (lt_trans one_pos ht)
  rw [abs_of_nonneg (mul_nonneg hu ht0)]
  have hone : (1 : ℝ) ≤ 2 + u := by linarith
  have hu_le : u ≤ u * (2 + u) := by
    simpa using mul_le_mul_of_nonneg_left hone hu
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right hu_le ht0

/-- implementation-level absolute-budget example.**

    For every positive unit roundoff `u` and conditioning parameter `t > 1`,
    the actual two-`fl_matMul` Method 2B update in the selective standard model
    violates the entrywise residual budget `u`: its `(0,0)` residual is `u*t`.
    No product error or propagated-residual hypothesis is assumed.  This still
    does not violate the matrix-scaled source bound. -/
theorem method2B_fp_offdiag_residual_exceeds_absolute_u_budget
    (u t : ℝ) (hu : 0 < u) (ht : 1 < t) :
    ¬ (∀ (i : Fin 1) (j : Fin 2),
        |rectMatMul (method2B_exec_X21hat u (le_of_lt hu) t)
              (method2B_L11 t) i j +
            rectMatMul method2B_X22 method2B_exec_L21 i j| ≤ u) := by
  intro hsmall
  have hentry := hsmall (0 : Fin 1) (0 : Fin 2)
  rw [method2B_exec_residual_value u (le_of_lt hu) t (ne_of_gt ht)] at hentry
  have hut : 0 < u * t := mul_pos hu (lt_trans one_pos ht)
  rw [abs_of_pos hut] at hentry
  nlinarith [hu, ht]

end MatrixInverseAnalysis
end NumStability
