/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import ComputationalMathematics.Source.FastMatrixMultiplication.ErrorAnalysis.GammaAsymptotics

namespace NumStability

open scoped BigOperators Topology
open Filter

/-!
# Conventional multiplication

Componentwise and normwise error bounds for conventional matrix multiplication from,.
-/

section ConventionalMatrixMultiplication

/-- Actual conventional rounded matrix multiplication, entrywise as the
repository's left-to-right rounded dot product. -/
noncomputable def FlMatrixMul (fp : FPModel) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ fl_dotProduct fp n (fun k ↦ A i k) (fun k ↦ B k j)

/-- A source-facing presentation of the max-entry norm inequality. -/
def MaxEntryNormLe {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (bound : ℝ) : Prop :=
  ∀ i j, |A i j| ≤ bound

/-- exact-gamma componentwise form for the actual computed
matrix product. -/
theorem conventional_componentwise (fp : FPModel) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) (hvalid : gammaValid fp n)
    (i j : Fin n) :
    |(A * B) i j - FlMatrixMul fp A B i j| ≤
      gamma fp n * ∑ k : Fin n, |A i k| * |B k j| := by
  simpa [FlMatrixMul, Matrix.mul_apply, abs_sub_comm] using
    dotProduct_error_bound fp n (fun k ↦ A i k) (fun k ↦ B k j) hvalid

/--  with the `nu` term and explicit `O(u²)`
remainder. -/
theorem conventional_firstOrder (fp : FPModel) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) (hvalid : gammaValid fp n)
    (i j : Fin n) :
    |(A * B) i j - FlMatrixMul fp A B i j| ≤
      (n : ℝ) * fp.u * (∑ k : Fin n, |A i k| * |B k j|) +
        fastMatrixProductGammaRemainder n fp.u *
          (∑ k : Fin n, |A i k| * |B k j|) :=
  error_bound_gamma_split fp n _ _ hvalid
    (conventional_componentwise fp A B hvalid i j)

/-- as the exact max-entry envelope produced.
The first summand is the printed `n²u` coefficient; the second is a genuine
quadratic remainder by `gammaRemainder_isBigO_u_sq`. -/
theorem conventional_normwise (fp : FPModel) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) (Amax Bmax : ℝ)
    (hAmax : 0 ≤ Amax) (_hBmax : 0 ≤ Bmax)
    (hA : MaxEntryNormLe A Amax)
    (hB : MaxEntryNormLe B Bmax)
    (hvalid : gammaValid fp n) :
    MaxEntryNormLe (A * B - FlMatrixMul fp A B)
      ((n : ℝ) ^ 2 * fp.u * Amax * Bmax +
        fastMatrixProductGammaRemainder n fp.u * (n : ℝ) * Amax * Bmax) := by
  intro i j
  have hcomp := conventional_componentwise fp A B hvalid i j
  have hbudget :
      (∑ k : Fin n, |A i k| * |B k j|) ≤ (n : ℝ) * Amax * Bmax := by
    calc
      (∑ k : Fin n, |A i k| * |B k j|) ≤
          ∑ _k : Fin n, Amax * Bmax := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) hAmax
      _ = (n : ℝ) * Amax * Bmax := by simp; ring
  have hgamma : 0 ≤ gamma fp n := gamma_nonneg fp hvalid
  have hgammaBound :
      |(A * B) i j - FlMatrixMul fp A B i j| ≤
        gamma fp n * ((n : ℝ) * Amax * Bmax) :=
    le_trans hcomp (mul_le_mul_of_nonneg_left hbudget hgamma)
  have hsplit := error_bound_gamma_split fp n
    |(A * B) i j - FlMatrixMul fp A B i j|
    ((n : ℝ) * Amax * Bmax) hvalid hgammaBound
  simpa [MaxEntryNormLe, Matrix.sub_apply] using (show
    |(A * B) i j - FlMatrixMul fp A B i j| ≤
      (n : ℝ) ^ 2 * fp.u * Amax * Bmax +
        fastMatrixProductGammaRemainder n fp.u * (n : ℝ) * Amax * Bmax by
      nlinarith)

end ConventionalMatrixMultiplication

end NumStability
