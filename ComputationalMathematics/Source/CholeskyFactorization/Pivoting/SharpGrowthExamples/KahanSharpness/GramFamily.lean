import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ComputationalMathematics.Algorithms.LU.GaussianElimination
import ComputationalMathematics.Algorithms.LU.GrowthFactor
import ComputationalMathematics.Algorithms.LU.LUSolve
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.PositiveSemidefinite.Basic
import ComputationalMathematics.Algorithms.LinearSystems.Cholesky.PositiveSemidefinite.KahanMatrix
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.BackSubstitution
import ComputationalMathematics.Algorithms.LinearSystems.Triangular.ForwardSubstitution
import ComputationalMathematics.Analysis.MatrixSpectral
import ComputationalMathematics.Analysis.Rounding
import ComputationalMathematics.Analysis.SubtractionFold
import ComputationalMathematics.Analysis.Summation.ErrorBounds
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
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.SharpGrowthExamples.KahanSharpness.Limit
import ComputationalMathematics.Source.CholeskyFactorization.Pivoting.PositiveSemidefinite.Existence

/-!
# KahanSharpness GramFamily

Canonical destination for material split out of
`NumStability.Algorithms.KahanSharpnessSource` by wave W03 of the August 2026 repository reorganization.
Declaration names, statements and proofs are unchanged; only the
module they live in has changed. The historical module still
resolves and re-exports this one.
-/

open scoped BigOperators Topology

namespace NumStability

/-- Embed the rectangular Kahan factor in the square zero-padded Cholesky
factor used by `PivotedCholeskySpec`. -/
noncomputable def KahanFullR (r m : ℕ) (c s : ℝ) :
    Fin (r + m) → Fin (r + m) → ℝ :=
  fun i j => if hi : i.val < r then
    kahanR r (r + m) c s ⟨i.val, hi⟩ j
  else 0

/-- The literal rank-`r` Kahan Gram family from display. -/
noncomputable def kahanA (r m : ℕ) (c s : ℝ) :
    Fin (r + m) → Fin (r + m) → ℝ :=
  fun i j => ∑ k : Fin (r + m),
    KahanFullR r m c s k i * KahanFullR r m c s k j

theorem KahanFullR_pivotedCholeskySpec
    (r m : ℕ) (c s : ℝ) (hs : 0 < s) :
    PivotedCholeskySpec (r + m)
      (kahanA r m c s) (KahanFullR r m c s) id r := by
  refine
    { perm := Function.bijective_id
      R_upper := ?_
      R_diag_pos := ?_
      R_rank_zero := ?_
      product_eq := ?_ }
  · intro i j hji
    by_cases hi : i.val < r
    · rw [KahanFullR, dite_eq_left hi]
      exact kahanR_below c s hji
    · simp [KahanFullR, hi]
  · intro i hi
    rw [KahanFullR, dite_eq_left hi]
    simp only [kahanR]
    exact pow_pos hs _
  · intro i j hi
    simp [KahanFullR, Nat.not_lt.mpr hi]
  · intro i j
    rfl

theorem KahanA_rank
    (r m : ℕ) (c s : ℝ) (hs : 0 < s) :
    (Matrix.of (kahanA r m c s)).rank = r :=
  pivoted_spec_rank_eq_r
    (KahanFullR_pivotedCholeskySpec r m c s hs)
    (Nat.le_add_right r m)

/-- Leading triangular block `R₁₁` of the Kahan factor. -/
noncomputable def kahanU (r m : ℕ) (c s : ℝ) :
    Fin r → Fin r → ℝ :=
  fun i j => kahanR r (r + m) c s i
    (KahanLeadCol (r := r) (m := m) j)

/-- Border block `R₁₂` of the Kahan factor. -/
noncomputable def kahanB (r m : ℕ) (c s : ℝ) :
    Fin r → Fin m → ℝ :=
  fun i j => kahanR r (r + m) c s i ⟨r + j.val, by omega⟩

/-- The leading Gram block `A₁₁ = R₁₁ᵀR₁₁`. -/
noncomputable def kahanA11 (r m : ℕ) (c s : ℝ) :
    Fin r → Fin r → ℝ :=
  rectMatMul (finiteTranspose (kahanU r m c s))
    (kahanU r m c s)

/-- The Gram border block `A₁₂ = R₁₁ᵀR₁₂`. -/
noncomputable def kahanA12 (r m : ℕ) (c s : ℝ) :
    Fin r → Fin m → ℝ :=
  rectMatMul (finiteTranspose (kahanU r m c s))
    (kahanB r m c s)

theorem KahanA11_eq_source_block
    (r m : ℕ) (c s : ℝ) (i j : Fin r) :
    kahanA11 r m c s i j =
      kahanA r m c s
        (KahanLeadCol (r := r) (m := m) i)
        (KahanLeadCol (r := r) (m := m) j) := by
  unfold kahanA11 kahanA rectMatMul finiteTranspose
  rw [Fin.sum_univ_add]
  have hzero :
      (∑ q : Fin m,
        KahanFullR r m c s (Fin.natAdd r q)
            (KahanLeadCol (r := r) (m := m) i) *
          KahanFullR r m c s (Fin.natAdd r q)
            (KahanLeadCol (r := r) (m := m) j)) = 0 := by
    apply Finset.sum_eq_zero
    intro q _
    simp [KahanFullR]
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl
  intro q _
  simp [kahanU, KahanFullR,
    KahanLeadCol]

theorem KahanA12_eq_source_block
    (r m : ℕ) (c s : ℝ) (i : Fin r) (j : Fin m) :
    kahanA12 r m c s i j =
      kahanA r m c s
        (KahanLeadCol (r := r) (m := m) i)
        ⟨r + j.val, by omega⟩ := by
  unfold kahanA12 kahanA rectMatMul finiteTranspose
  rw [Fin.sum_univ_add]
  have hzero :
      (∑ q : Fin m,
        KahanFullR r m c s (Fin.natAdd r q)
            (KahanLeadCol (r := r) (m := m) i) *
          KahanFullR r m c s (Fin.natAdd r q)
            ⟨r + j.val, by omega⟩) = 0 := by
    apply Finset.sum_eq_zero
    intro q _
    simp [KahanFullR]
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl
  intro q _
  simp [kahanU, kahanB, KahanFullR,
    KahanLeadCol]

theorem KahanU_mul_W
    (r m : ℕ) (c s : ℝ) :
    rectMatMul (kahanU r m c s) (kahanW r m c) =
      kahanB r m c s := by
  funext i j
  simpa [rectMatMul, kahanU, kahanB] using
    KahanW_solve r m c s i j

theorem KahanA11_mul_W
    (r m : ℕ) (c s : ℝ) :
    rectMatMul (kahanA11 r m c s) (kahanW r m c) =
      kahanA12 r m c s := by
  unfold kahanA11 kahanA12
  rw [rectMatMul_assoc, KahanU_mul_W]

theorem KahanA11_det_isUnit
    (r m : ℕ) (c s : ℝ) (hs : 0 < s) :
    IsUnit (Matrix.of (kahanA11 r m c s)).det := by
  let spec := KahanFullR_pivotedCholeskySpec r m c s hs
  have hlead := pivoted_leading_block_isUnit_det spec
    (Nat.le_add_right r m)
  have hU :
      Matrix.of (kahanU r m c s) =
        Matrix.of (fun i j : Fin r =>
          KahanFullR r m c s
            ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) := by
    ext i j
    change kahanR r (r + m) c s i
        (KahanLeadCol (r := r) (m := m) j) =
      KahanFullR r m c s
        ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    rw [KahanFullR, dite_eq_left i.isLt]
    apply congrArg (kahanR r (r + m) c s i)
    apply Fin.ext
    rfl
  have hUdet : IsUnit (Matrix.of (kahanU r m c s)).det := by
    rw [hU]
    exact hlead
  have hA : Matrix.of (kahanA11 r m c s) =
      (Matrix.of (kahanU r m c s)).transpose *
        Matrix.of (kahanU r m c s) := by
    ext i j
    simp [kahanA11, rectMatMul, finiteTranspose,
      Matrix.mul_apply]
  rw [hA, Matrix.det_mul, Matrix.det_transpose]
  exact hUdet.mul hUdet

/-- Literal identification `W = A₁₁⁻¹A₁₂`, using the repository's
Mathlib-backed nonsingular inverse. -/
theorem KahanW_eq_A11_inv_mul_A12
    (r m : ℕ) (c s : ℝ) (hs : 0 < s) :
    kahanW r m c =
      rectMatMul (nonsingInv r (kahanA11 r m c s))
        (kahanA12 r m c s) := by
  let A11 := kahanA11 r m c s
  let A12 := kahanA12 r m c s
  let W := kahanW r m c
  let A11inv := nonsingInv r A11
  have hdet : IsUnit (Matrix.of A11).det := by
    simpa [A11] using KahanA11_det_isUnit r m c s hs
  have hleft : rectMatMul A11inv A11 = idMatrix r := by
    funext i j
    exact isLeftInverse_nonsingInv_of_det_isUnit r A11 hdet i j
  have hnormal : rectMatMul A11 W = A12 := by
    simpa [A11, A12, W] using KahanA11_mul_W r m c s
  calc
    W = rectMatMul (idMatrix r) W := (rectMatMul_id_left W).symm
    _ = rectMatMul (rectMatMul A11inv A11) W := by rw [hleft]
    _ = rectMatMul A11inv (rectMatMul A11 W) :=
      rectMatMul_assoc A11inv A11 W
    _ = rectMatMul A11inv A12 := by rw [hnormal]

theorem KahanWFrobSq_nonneg
    (r m : ℕ) (c : ℝ) :
    0 ≤ KahanWFrobSq r m c := by
  unfold KahanWFrobSq
  exact Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun i _ => sq_nonneg _

theorem KahanW_complexFrobenius_eq
    (r m : ℕ) (c : ℝ) :
    complexMatrixFrobenius
        (realRectToCMatrix (kahanW r m c)) =
      Real.sqrt (KahanWFrobSq r m c) := by
  unfold complexMatrixFrobenius complexMatrixFrobeniusSq
  congr 1
  unfold KahanWFrobSq kahanW realRectToCMatrix
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem kahan_theta_complexFrobenius_tendsto (r m : ℕ) :
    Filter.Tendsto
      (fun θ : ℝ => complexMatrixFrobenius
        (realRectToCMatrix (kahanW r m (Real.cos θ))))
      (nhds 0)
      (nhds (Real.sqrt ((m : ℝ) * (((4 : ℝ) ^ r - 1) / 3)))) := by
  simpa only [KahanW_complexFrobenius_eq] using
    kahan_theta_frobenius_tendsto r m

/-- Complete source certificate for the Kahan sharpness family in Lemma
10.13.  `m` is the source's `n-r`. -/
structure KahanSharpnessSourceCertificate
    (r m : ℕ) (θ : ℝ) : Prop where
  factor : PivotedCholeskySpec (r + m)
    (kahanA r m (Real.cos θ) (Real.sin θ))
    (KahanFullR r m (Real.cos θ) (Real.sin θ)) id r
  rank_eq :
    (Matrix.of
      (kahanA r m (Real.cos θ) (Real.sin θ))).rank = r
  complete_pivot_tail :
    ∀ k j : Fin (r + m), k.val ≤ j.val →
      (∑ i ∈ Finset.univ.filter
        (fun i : Fin (r + m) => k.val ≤ i.val),
          KahanFullR r m (Real.cos θ) (Real.sin θ) i j ^ 2) ≤
        KahanFullR r m (Real.cos θ) (Real.sin θ) k k ^ 2
  w_eq_A11_inv_A12 :
    kahanW r m (Real.cos θ) =
      rectMatMul
        (nonsingInv r
          (kahanA11 r m (Real.cos θ) (Real.sin θ)))
        (kahanA12 r m (Real.cos θ) (Real.sin θ))

end NumStability
