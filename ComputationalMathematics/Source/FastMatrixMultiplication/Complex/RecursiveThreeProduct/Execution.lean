/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import ComputationalMathematics.Source.FastMatrixMultiplication.Strassen.BackwardError.ErrorRelations
import ComputationalMathematics.Source.FastMatrixMultiplication.Strassen.BackwardError.Execution
import ComputationalMathematics.Source.FastMatrixMultiplication.Complex.ThreeProduct

namespace NumStability

open scoped Topology
open Filter

/-!
# Combined 3M--Strassen execution

The literal combined complex evaluator and its scalar exact-majorant components.
-/

abbrev RecursiveComplex (r depth : ℕ) :=
  RecursiveMatrixProductType r depth × RecursiveMatrixProductType r depth

/-- Exact complex multiplication, written in the three-multiplication form. -/
noncomputable def ThreeMExactRecursive (r depth : ℕ)
    (A B : RecursiveComplex r depth) : RecursiveComplex r depth :=
  threeM A.1 A.2 B.1 B.2

/-- Literal 3M implementation whose three real products are actual recursive
Strassen calls. -/
noncomputable def FlThreeMStrassen (fp : FPModel) (r depth : ℕ)
    (A B : RecursiveComplex r depth) : RecursiveComplex r depth :=
  let As := RecursiveFlAdd fp r depth A.1 A.2
  let Bs := RecursiveFlAdd fp r depth B.1 B.2
  let P1 := FlStrassenRecursive fp r depth A.1 B.1
  let P2 := FlStrassenRecursive fp r depth A.2 B.2
  let P3 := FlStrassenRecursive fp r depth As Bs
  (RecursiveFlSub fp r depth P1 P2,
    RecursiveFlSub fp r depth
      (RecursiveFlSub fp r depth P3 P1) P2)

def RecursiveComplexErrorLe (r depth : ℕ)
    (X Y : RecursiveComplex r depth) (re im : ℝ) : Prop :=
  RecursiveErrorLe r depth X.1 Y.1 re ∧
    RecursiveErrorLe r depth X.2 Y.2 im

/-- Leafwise rounded addition can use a direct bound on the exact sum.  This
is the form needed for `|A₁|+|A₂| ≤ √2 |A₁+iA₂|`. -/
theorem recursiveFlAdd_error_of_sum_norm
    (fp : FPModel) (r : ℕ) :
    ∀ depth (A B : RecursiveMatrixProductType r depth) (s : ℝ),
      0 ≤ s → RecursiveMaxNormLe r depth (A + B) s →
      RecursiveErrorLe r depth (A + B)
        (RecursiveFlAdd fp r depth A B) (fp.u * s)
  | 0, A, B, s, hs, hSum => by
      intro i j
      obtain ⟨δ, hδ, hfl⟩ := fp.model_add (A i j) (B i j)
      change |A i j + B i j - fp.fl_add (A i j) (B i j)| ≤ fp.u * s
      rw [hfl, show A i j + B i j - (A i j + B i j) * (1 + δ) =
        -(A i j + B i j) * δ by ring, abs_mul, abs_neg]
      calc
        |A i j + B i j| * |δ| ≤ s * fp.u :=
          mul_le_mul (hSum i j) hδ (abs_nonneg _) hs
        _ = fp.u * s := by ring
  | depth + 1, A, B, s, hs, hSum => by
      rcases hSum with ⟨h11, h12, h21, h22⟩
      exact ⟨recursiveFlAdd_error_of_sum_norm fp r depth _ _ s hs h11,
        recursiveFlAdd_error_of_sum_norm fp r depth _ _ s hs h12,
        recursiveFlAdd_error_of_sum_norm fp r depth _ _ s hs h21,
        recursiveFlAdd_error_of_sum_norm fp r depth _ _ s hs h22⟩

theorem recursiveFlAdd_norm_of_sum_norm
    (fp : FPModel) (r depth : ℕ)
    (A B : RecursiveMatrixProductType r depth) (s : ℝ) (hs : 0 ≤ s)
    (hSum : RecursiveMaxNormLe r depth (A + B) s) :
    RecursiveMaxNormLe r depth
      (RecursiveFlAdd fp r depth A B) ((1 + fp.u) * s) := by
  have hErr := recursiveFlAdd_error_of_sum_norm fp r depth A B s hs hSum
  have hNorm := recursiveMaxNormLe_of_error r depth _ _ hSum hErr
  convert hNorm using 1; ring

noncomputable def ThreeMStrassenP3Error (n e u : ℝ) : ℝ :=
  2 * (n * u + n * u * (1 + u) + e * (1 + u) ^ 2)

noncomputable def ThreeMStrassenP1Norm (n e : ℝ) : ℝ := n + e

noncomputable def ThreeMStrassenP3Norm (n e u : ℝ) : ℝ :=
  2 * (n + e) * (1 + u) ^ 2

noncomputable def ThreeMStrassenRealMajorant (n e u : ℝ) : ℝ :=
  2 * e + 2 * u * ThreeMStrassenP1Norm n e

noncomputable def ThreeMStrassenImagMajorant (n e u : ℝ) : ℝ :=
  let n1 := ThreeMStrassenP1Norm n e
  let n3 := ThreeMStrassenP3Norm n e u
  ThreeMStrassenP3Error n e u + 2 * e +
    u * (n3 + n1) + u * ((1 + u) * (n3 + n1) + n1)

end NumStability
