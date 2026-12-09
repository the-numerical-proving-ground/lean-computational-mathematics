/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import ComputationalMathematics.Source.FastMatrixMultiplication.BlockMultiplication
import ComputationalMathematics.Source.FastMatrixMultiplication.ClassicalError
import ComputationalMathematics.Source.FastMatrixMultiplication.Strassen.Recurrences
import ComputationalMathematics.Source.FastMatrixMultiplication.ErrorAnalysis.GammaAsymptotics
import ComputationalMathematics.Source.FastMatrixMultiplication.Strassen.BackwardError.ErrorRelations
import ComputationalMathematics.Source.FastMatrixMultiplication.Strassen.BackwardError.ExactMajorant
import ComputationalMathematics.Source.FastMatrixMultiplication.Strassen.BackwardError.Execution
import ComputationalMathematics.Source.FastMatrixMultiplication.Strassen.BackwardError.RecursiveMatrix

namespace NumStability

open scoped BigOperators Topology
open Filter

/-!
# Strassen error bound

This module proves the exact nonlinear bound for the literal recursive
Strassen evaluator, separates its first-order coefficient and quadratic
remainder, and derives the closed coefficient stated in.
-/

/--  at exact nonlinear radius. Unlike the scalar recurrence
surface, this theorem is proved by induction over the actual recursively
rounded Strassen evaluator. -/
theorem strassen_exactMajorant
    (fp : FPModel) (r : ℕ) (hvalid : gammaValid fp (2 ^ r)) :
    ∀ depth (A B : RecursiveMatrixProductType r depth) (a b : ℝ),
      0 ≤ a → 0 ≤ b →
      RecursiveMaxNormLe r depth A a →
      RecursiveMaxNormLe r depth B b →
      RecursiveErrorLe r depth (A * B)
        (FlStrassenRecursive fp r depth A B)
        (StrassenExactMajorant fp r depth * a * b) := by
  intro depth
  induction depth with
  | zero =>
      intro A B a b ha _hb hA hB i j
      have hcomp := conventional_componentwise
        fp A B hvalid i j
      have hsum : (∑ k : Fin (2 ^ r), |A i k| * |B k j|) ≤
          ((2 ^ r : ℕ) : ℝ) * a * b := by
        calc
          (∑ k : Fin (2 ^ r), |A i k| * |B k j|) ≤
              ∑ _k : Fin (2 ^ r), a * b := by
            apply Finset.sum_le_sum
            intro k _
            exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) ha
          _ = ((2 ^ r : ℕ) : ℝ) * a * b := by simp; ring
      change |(A * B) i j - FlMatrixMul fp A B i j| ≤ _
      calc
        |(A * B) i j - FlMatrixMul fp A B i j| ≤
            gamma fp (2 ^ r) *
              ∑ k : Fin (2 ^ r), |A i k| * |B k j| := hcomp
        _ ≤ gamma fp (2 ^ r) *
            (((2 ^ r : ℕ) : ℝ) * a * b) :=
          mul_le_mul_of_nonneg_left hsum (gamma_nonneg fp hvalid)
        _ = StrassenExactMajorant fp r 0 * a * b := by
          simp [StrassenExactMajorant]
          ring
  | succ depth ih =>
      intro A B a b ha hb hA hB
      rcases hA with ⟨hA11, hA12, hA21, hA22⟩
      rcases hB with ⟨hB11, hB12, hB21, hB22⟩
      let u := fp.u
      let m : ℝ := (2 ^ (r + depth) : ℕ)
      let e := StrassenExactMajorant fp r depth
      let HE := StrassenHeavyError m e u
      let LE := StrassenLightError m e u
      let HN := StrassenHeavyNorm m e u
      let LN := StrassenLightNorm m e u
      let q1N := (1 + u) * (HN + LN)
      let q2N := (1 + u) * (q1N + LN)
      let roundN := u * (HN + LN) + u * (q1N + LN) + u * (q2N + HN)
      have he0 : 0 ≤ e := strassenExactMajorant_nonneg fp r depth hvalid
      have hm0 : 0 ≤ m := by dsimp [m]; positivity
      have hu1 : 0 ≤ 1 + u := by dsimp [u]; linarith [fp.u_nonneg]
      have haHat : 0 ≤ 2 * (1 + u) * a := by positivity
      have hbHat : 0 ≤ 2 * (1 + u) * b := by positivity
      have hHE0 : 0 ≤ HE := by
        dsimp [HE, StrassenHeavyError, u]
        have hp : 0 ≤ 8 * fp.u + 4 * fp.u ^ 2 := by
          nlinarith [fp.u_nonneg, sq_nonneg fp.u]
        positivity
      have hLE0 : 0 ≤ LE := by
        dsimp [LE, StrassenLightError, u]
        exact add_nonneg
          (mul_nonneg hm0 (mul_nonneg (by norm_num) fp.u_nonneg))
          (mul_nonneg (mul_nonneg (by norm_num) hu1) he0)
      have hHN0 : 0 ≤ HN := by
        dsimp [HN, StrassenHeavyNorm]
        positivity
      have hLN0 : 0 ≤ LN := by
        dsimp [LN, StrassenLightNorm]
        positivity
      have hq1N0 : 0 ≤ q1N := by dsimp [q1N]; positivity
      have hq2N0 : 0 ≤ q2N := by dsimp [q2N]; positivity
      have hroundN0 : 0 ≤ roundN := by
        dsimp [roundN]
        exact add_nonneg
          (add_nonneg
            (mul_nonneg fp.u_nonneg (add_nonneg hHN0 hLN0))
            (mul_nonneg fp.u_nonneg (add_nonneg hq1N0 hLN0)))
          (mul_nonneg fp.u_nonneg (add_nonneg hq2N0 hHN0))
      have hstepRadius :
          (2 * HE + 2 * LE) * a * b + roundN * a * b =
            StrassenExactMajorant fp r (depth + 1) * a * b := by
        dsimp [StrassenExactMajorant, roundN, q1N, q2N,
          HE, LE, HN, LN, u, m, e]
        ring

      let x1 := RecursiveFlAdd fp r depth A.c11 A.c22
      let y1 := RecursiveFlAdd fp r depth B.c11 B.c22
      let x2 := RecursiveFlAdd fp r depth A.c21 A.c22
      let y3 := RecursiveFlSub fp r depth B.c12 B.c22
      let y4 := RecursiveFlSub fp r depth B.c21 B.c11
      let x5 := RecursiveFlAdd fp r depth A.c11 A.c12
      let x6 := RecursiveFlSub fp r depth A.c21 A.c11
      let y6 := RecursiveFlAdd fp r depth B.c11 B.c12
      let x7 := RecursiveFlSub fp r depth A.c12 A.c22
      let y7 := RecursiveFlAdd fp r depth B.c21 B.c22
      let p1 := FlStrassenRecursive fp r depth x1 y1
      let p2 := FlStrassenRecursive fp r depth x2 B.c11
      let p3 := FlStrassenRecursive fp r depth A.c11 y3
      let p4 := FlStrassenRecursive fp r depth A.c22 y4
      let p5 := FlStrassenRecursive fp r depth x5 B.c22
      let p6 := FlStrassenRecursive fp r depth x6 y6
      let p7 := FlStrassenRecursive fp r depth x7 y7

      have hx1 := recursiveFlAdd_pair fp r depth
        A.c11 A.c22 a ha hA11 hA22
      have hy1 := recursiveFlAdd_pair fp r depth
        B.c11 B.c22 b hb hB11 hB22
      have hx2 := recursiveFlAdd_pair fp r depth
        A.c21 A.c22 a ha hA21 hA22
      have hy3 := recursiveFlSub_pair fp r depth
        B.c12 B.c22 b hb hB12 hB22
      have hy4 := recursiveFlSub_pair fp r depth
        B.c21 B.c11 b hb hB21 hB11
      have hx5 := recursiveFlAdd_pair fp r depth
        A.c11 A.c12 a ha hA11 hA12
      have hx6 := recursiveFlSub_pair fp r depth
        A.c21 A.c11 a ha hA21 hA11
      have hy6 := recursiveFlAdd_pair fp r depth
        B.c11 B.c12 b hb hB11 hB12
      have hx7 := recursiveFlSub_pair fp r depth
        A.c12 A.c22 a ha hA12 hA22
      have hy7 := recursiveFlAdd_pair fp r depth
        B.c21 B.c22 b hb hB21 hB22
      have hBsum11_22 := recursiveMaxNormLe_add r depth
        B.c11 B.c22 hB11 hB22
      have hBsub12_22 := recursiveMaxNormLe_sub r depth
        B.c12 B.c22 hB12 hB22
      have hBsub21_11 := recursiveMaxNormLe_sub r depth
        B.c21 B.c11 hB21 hB11
      have hBsum11_12 := recursiveMaxNormLe_add r depth
        B.c11 B.c12 hB11 hB12
      have hBsum21_22 := recursiveMaxNormLe_add r depth
        B.c21 B.c22 hB21 hB22

      have hp1Rec := ih x1 y1 (2 * (1 + u) * a) (2 * (1 + u) * b)
        haHat hbHat (by simpa [x1, u] using hx1.1) (by simpa [y1, u] using hy1.1)
      have hp1 := strassenHeavyProduct_transfer fp r depth
        (A.c11 + A.c22) x1 (B.c11 + B.c22) y1 p1 a b e ha hb
        (by simpa [x1, u] using hx1.1)
        (by (convert hBsum11_22 using 1; ring))
        (by simpa [y1, u] using hy1.1)
        (by simpa [x1, u] using hx1.2)
        (by simpa [y1, u] using hy1.2)
        (by simpa [p1, e] using hp1Rec)

      have hp2Rec := ih x2 B.c11 (2 * (1 + u) * a) b
        haHat hb (by simpa [x2, u] using hx2.1) hB11
      have hp2 := strassenLightLeftProduct_transfer fp r depth
        (A.c21 + A.c22) x2 B.c11 p2 a b e ha hb
        (by simpa [x2, u] using hx2.1) hB11
        (by simpa [x2, u] using hx2.2)
        (by simpa [p2, e] using hp2Rec)

      have hp3Rec := ih A.c11 y3 a (2 * (1 + u) * b)
        ha hbHat hA11 (by simpa [y3, u] using hy3.1)
      have hp3 := strassenLightRightProduct_transfer fp r depth
        A.c11 (B.c12 - B.c22) y3 p3 a b e ha hb hA11
        (by (convert hBsub12_22 using 1; ring))
        (by simpa [y3, u] using hy3.1)
        (by simpa [y3, u] using hy3.2)
        (by simpa [p3, e] using hp3Rec)

      have hp4Rec := ih A.c22 y4 a (2 * (1 + u) * b)
        ha hbHat hA22 (by simpa [y4, u] using hy4.1)
      have hp4 := strassenLightRightProduct_transfer fp r depth
        A.c22 (B.c21 - B.c11) y4 p4 a b e ha hb hA22
        (by (convert hBsub21_11 using 1; ring))
        (by simpa [y4, u] using hy4.1)
        (by simpa [y4, u] using hy4.2)
        (by simpa [p4, e] using hp4Rec)

      have hp5Rec := ih x5 B.c22 (2 * (1 + u) * a) b
        haHat hb (by simpa [x5, u] using hx5.1) hB22
      have hp5 := strassenLightLeftProduct_transfer fp r depth
        (A.c11 + A.c12) x5 B.c22 p5 a b e ha hb
        (by simpa [x5, u] using hx5.1) hB22
        (by simpa [x5, u] using hx5.2)
        (by simpa [p5, e] using hp5Rec)

      have hp6Rec := ih x6 y6 (2 * (1 + u) * a) (2 * (1 + u) * b)
        haHat hbHat (by simpa [x6, u] using hx6.1) (by simpa [y6, u] using hy6.1)
      have hp6 := strassenHeavyProduct_transfer fp r depth
        (A.c21 - A.c11) x6 (B.c11 + B.c12) y6 p6 a b e ha hb
        (by simpa [x6, u] using hx6.1)
        (by (convert hBsum11_12 using 1; ring))
        (by simpa [y6, u] using hy6.1)
        (by simpa [x6, u] using hx6.2)
        (by simpa [y6, u] using hy6.2)
        (by simpa [p6, e] using hp6Rec)

      have hp7Rec := ih x7 y7 (2 * (1 + u) * a) (2 * (1 + u) * b)
        haHat hbHat (by simpa [x7, u] using hx7.1) (by simpa [y7, u] using hy7.1)
      have hp7 := strassenHeavyProduct_transfer fp r depth
        (A.c12 - A.c22) x7 (B.c21 + B.c22) y7 p7 a b e ha hb
        (by simpa [x7, u] using hx7.1)
        (by (convert hBsum21_22 using 1; ring))
        (by simpa [y7, u] using hy7.1)
        (by simpa [x7, u] using hx7.2)
        (by simpa [y7, u] using hy7.2)
        (by simpa [p7, e] using hp7Rec)

      have hnH0 : 0 ≤ HN * a * b := by positivity
      have hnL0 : 0 ≤ LN * a * b := by positivity
      have hRound11raw := recursiveFourTermRecombination_error
        fp r depth p1 p4 p5 p7 (HN * a * b) (LN * a * b)
          (LN * a * b) (HN * a * b) hnH0 hnL0 hnL0 hnH0
          hp1.2 hp4.2 hp5.2 hp7.2
      have hRound11 : RecursiveErrorLe r depth
          (p1 + p4 - p5 + p7)
          (RecursiveFlAdd fp r depth
            (RecursiveFlSub fp r depth
              (RecursiveFlAdd fp r depth p1 p4) p5) p7)
          (roundN * a * b) := by
        convert hRound11raw using 1
        dsimp [roundN, q1N, q2N, u]
        ring
      have hProducts11a := recursiveErrorLe_add r depth
        ((A.c11 + A.c22) * (B.c11 + B.c22)) p1
        (A.c22 * (B.c21 - B.c11)) p4 hp1.1 hp4.1
      have hProducts11b := recursiveErrorLe_sub r depth
        ((A.c11 + A.c22) * (B.c11 + B.c22) + A.c22 * (B.c21 - B.c11))
        (p1 + p4) ((A.c11 + A.c12) * B.c22) p5 hProducts11a hp5.1
      have hProducts11c := recursiveErrorLe_add r depth
        ((A.c11 + A.c22) * (B.c11 + B.c22) + A.c22 * (B.c21 - B.c11) -
          (A.c11 + A.c12) * B.c22) (p1 + p4 - p5)
        ((A.c12 - A.c22) * (B.c21 + B.c22)) p7 hProducts11b hp7.1
      have hProducts11 : RecursiveErrorLe r depth
          ((A.c11 + A.c22) * (B.c11 + B.c22) + A.c22 * (B.c21 - B.c11) -
            (A.c11 + A.c12) * B.c22 + (A.c12 - A.c22) * (B.c21 + B.c22))
          (p1 + p4 - p5 + p7) ((2 * HE + 2 * LE) * a * b) := by
        convert hProducts11c using 1
        dsimp [HE, LE]
        ring
      have h11raw := recursiveErrorLe_trans r depth _ _ _
        hProducts11 hRound11
      have h11 : RecursiveErrorLe r depth (A * B).c11
          (FlStrassenRecursive fp r (depth + 1) A B).c11
          (StrassenExactMajorant fp r (depth + 1) * a * b) := by
        have hc := congrArg (fun X : BilinearTwoByTwoBlock
            (R := RecursiveMatrixProductType r depth) ↦ X.c11)
          (strassen_correct A B)
        change (strassen2 A B).c11 = (A * B).c11 at hc
        rw [← hc, ← hstepRadius]
        simpa [strassen2, FlStrassenRecursive, p1, p4, p5, p7,
          x1, y1, y4, x5, x7, y7] using h11raw

      have hProducts22a := recursiveErrorLe_add r depth
        ((A.c11 + A.c22) * (B.c11 + B.c22)) p1
        (A.c11 * (B.c12 - B.c22)) p3 hp1.1 hp3.1
      have hProducts22b := recursiveErrorLe_sub r depth
        ((A.c11 + A.c22) * (B.c11 + B.c22) + A.c11 * (B.c12 - B.c22))
        (p1 + p3) ((A.c21 + A.c22) * B.c11) p2 hProducts22a hp2.1
      have hProducts22c := recursiveErrorLe_add r depth
        ((A.c11 + A.c22) * (B.c11 + B.c22) + A.c11 * (B.c12 - B.c22) -
          (A.c21 + A.c22) * B.c11) (p1 + p3 - p2)
        ((A.c21 - A.c11) * (B.c11 + B.c12)) p6 hProducts22b hp6.1
      have hProducts22 : RecursiveErrorLe r depth
          ((A.c11 + A.c22) * (B.c11 + B.c22) + A.c11 * (B.c12 - B.c22) -
            (A.c21 + A.c22) * B.c11 +
              (A.c21 - A.c11) * (B.c11 + B.c12))
          (p1 + p3 - p2 + p6)
          ((2 * HE + 2 * LE) * a * b) := by
        convert hProducts22c using 1
        dsimp [HE, LE]
        ring
      have hRound22raw := recursiveFourTermRecombination_error
        fp r depth p1 p3 p2 p6 (HN * a * b) (LN * a * b)
          (LN * a * b) (HN * a * b) hnH0 hnL0 hnL0 hnH0
          hp1.2 hp3.2 hp2.2 hp6.2
      have hRound22 : RecursiveErrorLe r depth
          (p1 + p3 - p2 + p6)
          (RecursiveFlAdd fp r depth
            (RecursiveFlSub fp r depth
              (RecursiveFlAdd fp r depth p1 p3) p2) p6)
          (roundN * a * b) := by
        convert hRound22raw using 1
        dsimp [roundN, q1N, q2N, u]
        ring
      have h22raw := recursiveErrorLe_trans r depth _ _ _
        hProducts22 hRound22
      have h22 : RecursiveErrorLe r depth (A * B).c22
          (FlStrassenRecursive fp r (depth + 1) A B).c22
          (StrassenExactMajorant fp r (depth + 1) * a * b) := by
        have hc := congrArg (fun X : BilinearTwoByTwoBlock
            (R := RecursiveMatrixProductType r depth) ↦ X.c22)
          (strassen_correct A B)
        change (strassen2 A B).c22 = (A * B).c22 at hc
        rw [← hc, ← hstepRadius]
        simpa [strassen2, FlStrassenRecursive, p1, p2, p3, p6,
          x1, y1, x2, y3, x6, y6] using h22raw

      have hHNgeLN : LN ≤ HN := by
        dsimp [LN, HN, StrassenLightNorm,
          StrassenHeavyNorm]
        have hs : 0 ≤ 2 * (1 + u) * (m + e) := by positivity
        have hfac : 0 ≤ 2 * (1 + u) - 1 := by
          dsimp [u]
          linarith [fp.u_nonneg]
        nlinarith [mul_nonneg hs hfac]
      have hSmallRadius :
          (2 * LE * a * b + u * (2 * LN * a * b)) ≤
            StrassenExactMajorant fp r (depth + 1) * a * b := by
        have hab0 : 0 ≤ a * b := mul_nonneg ha hb
        have hu0 : 0 ≤ u := by exact fp.u_nonneg
        have hfirst : u * (2 * LN) ≤ u * (HN + LN) := by
          exact mul_le_mul_of_nonneg_left (by linarith) hu0
        have hroundLower : u * (2 * LN) ≤ roundN := by
          have ht2 : 0 ≤ u * (q1N + LN) :=
            mul_nonneg hu0 (add_nonneg hq1N0 hLN0)
          have ht3 : 0 ≤ u * (q2N + HN) :=
            mul_nonneg hu0 (add_nonneg hq2N0 hHN0)
          dsimp [roundN]
          linarith
        have hcoef :
            2 * LE + u * (2 * LN) ≤ 2 * HE + 2 * LE + roundN := by
          linarith
        calc
          2 * LE * a * b + u * (2 * LN * a * b) =
              (2 * LE + u * (2 * LN)) * (a * b) := by ring
          _ ≤ (2 * HE + 2 * LE + roundN) * (a * b) :=
            mul_le_mul_of_nonneg_right hcoef hab0
          _ = (2 * HE + 2 * LE) * a * b + roundN * a * b := by ring
          _ = _ := hstepRadius
      have h12prod := recursiveErrorLe_add r depth
        (A.c11 * (B.c12 - B.c22)) p3 ((A.c11 + A.c12) * B.c22) p5
        hp3.1 hp5.1
      have h12round := recursiveFlAdd_error fp r depth p3 p5
        (LN * a * b) (LN * a * b) hnL0 hnL0 hp3.2 hp5.2
      have h12raw := recursiveErrorLe_trans r depth _ _ _ h12prod h12round
      have h12 : RecursiveErrorLe r depth (A * B).c12
          (FlStrassenRecursive fp r (depth + 1) A B).c12
          (StrassenExactMajorant fp r (depth + 1) * a * b) := by
        have hc := congrArg (fun X : BilinearTwoByTwoBlock
            (R := RecursiveMatrixProductType r depth) ↦ X.c12)
          (strassen_correct A B)
        change (strassen2 A B).c12 = (A * B).c12 at hc
        have hm := recursiveErrorLe_mono r depth _ _ h12raw
          (by
            calc
              LE * a * b + LE * a * b + fp.u * (LN * a * b + LN * a * b) =
                  2 * LE * a * b + u * (2 * LN * a * b) := by dsimp [u]; ring
              _ ≤ _ := hSmallRadius)
        rw [← hc]
        simpa [strassen2, FlStrassenRecursive, p3, p5,
          y3, x5] using hm
      have h21prod := recursiveErrorLe_add r depth
        ((A.c21 + A.c22) * B.c11) p2 (A.c22 * (B.c21 - B.c11)) p4
        hp2.1 hp4.1
      have h21round := recursiveFlAdd_error fp r depth p2 p4
        (LN * a * b) (LN * a * b) hnL0 hnL0 hp2.2 hp4.2
      have h21raw := recursiveErrorLe_trans r depth _ _ _ h21prod h21round
      have h21 : RecursiveErrorLe r depth (A * B).c21
          (FlStrassenRecursive fp r (depth + 1) A B).c21
          (StrassenExactMajorant fp r (depth + 1) * a * b) := by
        have hc := congrArg (fun X : BilinearTwoByTwoBlock
            (R := RecursiveMatrixProductType r depth) ↦ X.c21)
          (strassen_correct A B)
        change (strassen2 A B).c21 = (A * B).c21 at hc
        have hm := recursiveErrorLe_mono r depth _ _ h21raw
          (by
            calc
              LE * a * b + LE * a * b + fp.u * (LN * a * b + LN * a * b) =
                  2 * LE * a * b + u * (2 * LN * a * b) := by dsimp [u]; ring
              _ ≤ _ := hSmallRadius)
        rw [← hc]
        simpa [strassen2, FlStrassenRecursive, p2, p4,
          x2, y4] using hm
      exact ⟨h11, h12, h21, h22⟩

/-! ## First-order source coefficient and genuine quadratic remainder -/

/-- The exact one-level scalar majorant generated by the literal Strassen
dataflow. -/
noncomputable def StrassenStepMajorant (m e u : ℝ) : ℝ :=
  let heavyError := StrassenHeavyError m e u
  let lightError := StrassenLightError m e u
  let heavyNorm := StrassenHeavyNorm m e u
  let lightNorm := StrassenLightNorm m e u
  let q1Norm := (1 + u) * (heavyNorm + lightNorm)
  let q2Norm := (1 + u) * (q1Norm + lightNorm)
  2 * heavyError + 2 * lightError +
    u * (heavyNorm + lightNorm) + u * (q1Norm + lightNorm) +
      u * (q2Norm + heavyNorm)

/-- Nonlinear part left after removing the source's one-level linearization
`46*m*u + 12*e`. -/
noncomputable def StrassenStepResidual (m e u : ℝ) : ℝ :=
  StrassenStepMajorant m e u - (46 * m * u + 12 * e)

private noncomputable def StrassenStepMQuadratic (u : ℝ) : ℝ :=
  70 + 54 * u + 22 * u ^ 2 + 4 * u ^ 3

private noncomputable def StrassenStepEQuadratic (u : ℝ) : ℝ :=
  46 + 70 * u + 54 * u ^ 2 + 22 * u ^ 3 + 4 * u ^ 4

/-- Exact factorization showing that every term discarded by the 12/46
linearization has total order at least two when `e = O(u)`. -/
theorem strassenStepResidual_factor (m e u : ℝ) :
    StrassenStepResidual m e u =
      m * u ^ 2 * StrassenStepMQuadratic u +
        e * u * StrassenStepEQuadratic u := by
  unfold StrassenStepResidual StrassenStepMajorant
    StrassenStepMQuadratic StrassenStepEQuadratic
    StrassenHeavyError StrassenLightError
    StrassenHeavyNorm StrassenLightNorm
  ring

private theorem strassenStepMQuadratic_continuousAt :
    ContinuousAt StrassenStepMQuadratic 0 := by
  unfold StrassenStepMQuadratic
  fun_prop

private theorem strassenStepEQuadratic_continuousAt :
    ContinuousAt StrassenStepEQuadratic 0 := by
  unfold StrassenStepEQuadratic
  fun_prop

/-- A one-level Strassen residual preserves quadratic order whenever the
recursive error entering that level is first order. -/
theorem strassenStepResidual_isBigO_u_sq
    (m : ℝ) (e : ℝ → ℝ)
    (he : e =O[𝓝 0] (fun u : ℝ ↦ u)) :
    (fun u : ℝ ↦ StrassenStepResidual m (e u) u)
      =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
  have huSq : (fun u : ℝ ↦ u ^ 2) =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) :=
    Asymptotics.isBigO_refl _ _
  have hMCoeff :
      (fun u : ℝ ↦ m * StrassenStepMQuadratic u)
        =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (continuousAt_const.mul strassenStepMQuadratic_continuousAt).isBigO_one ℝ
  have hMTerm :
      (fun u : ℝ ↦ m * u ^ 2 * StrassenStepMQuadratic u)
        =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
    have h := huSq.mul hMCoeff
    simpa only [mul_one, mul_assoc, mul_comm, mul_left_comm] using h
  have hu : (fun u : ℝ ↦ u) =O[𝓝 0] (fun u : ℝ ↦ u) :=
    Asymptotics.isBigO_refl _ _
  have hECoeff :
      (fun u : ℝ ↦ StrassenStepEQuadratic u)
        =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    strassenStepEQuadratic_continuousAt.isBigO_one ℝ
  have hETerm :
      (fun u : ℝ ↦ e u * u * StrassenStepEQuadratic u)
        =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
    have h := (he.mul hu).mul hECoeff
    simpa only [pow_two, mul_one, mul_assoc] using h
  have h := hMTerm.add hETerm
  apply h.congr'
  · exact Filter.Eventually.of_forall fun u ↦ by
      exact (strassenStepResidual_factor m (e u) u).symm
  · exact Filter.EventuallyEq.rfl

/-- The exact nonlinear Strassen majorant as a function of a variable unit
roundoff.  At depth zero it is the exact gamma split; recursive levels use
the literal one-level majorant. -/
noncomputable def StrassenMajorantFamily (r : ℕ) : ℕ → ℝ → ℝ
  | 0, u =>
      (4 : ℝ) ^ r * u +
        ((2 ^ r : ℕ) : ℝ) * fastMatrixProductGammaRemainder (2 ^ r) u
  | depth + 1, u =>
      StrassenStepMajorant ((2 ^ (r + depth) : ℕ) : ℝ)
        (StrassenMajorantFamily r depth u) u

/-- The remainder after removing the canonical 12/46 first-order
coefficient from the exact nonlinear majorant family. -/
noncomputable def StrassenMajorantRemainder
    (r depth : ℕ) (u : ℝ) : ℝ :=
  StrassenMajorantFamily r depth u -
    StrassenErrorCoefficient r depth * u

/-- The fixed-`FPModel` exact majorant is the variable-roundoff family
evaluated at `fp.u`. -/
theorem strassenExactMajorant_eq_family
    (fp : FPModel) (r depth : ℕ) (hvalid : gammaValid fp (2 ^ r)) :
    StrassenExactMajorant fp r depth =
      StrassenMajorantFamily r depth fp.u := by
  induction depth with
  | zero =>
      rw [StrassenExactMajorant, StrassenMajorantFamily,
        gamma_split fp (2 ^ r) hvalid]
      norm_num [Nat.cast_pow]
      have hp : (2 : ℝ) ^ r * (2 : ℝ) ^ r = (4 : ℝ) ^ r := by
        rw [← mul_pow]
        norm_num
      calc
        (2 : ℝ) ^ r *
              ((2 : ℝ) ^ r * fp.u + fastMatrixProductGammaRemainder (2 ^ r) fp.u) =
            ((2 : ℝ) ^ r * (2 : ℝ) ^ r) * fp.u +
              (2 : ℝ) ^ r * fastMatrixProductGammaRemainder (2 ^ r) fp.u := by ring
        _ = _ := by rw [hp]
  | succ depth ih =>
      rw [StrassenExactMajorant, StrassenMajorantFamily]
      unfold StrassenStepMajorant
      rw [ih]

/-- The source's second-order term is genuinely `O(u²)` for every fixed
threshold and recursion depth. -/
theorem strassenMajorantRemainder_isBigO_u_sq (r depth : ℕ) :
    (fun u : ℝ ↦ StrassenMajorantRemainder r depth u)
      =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
  induction depth with
  | zero =>
      have h := (gammaRemainder_isBigO_u_sq (2 ^ r)).const_mul_left
        (((2 ^ r : ℕ) : ℝ))
      simpa only [StrassenMajorantRemainder,
        StrassenMajorantFamily,
        strassenErrorCoefficient_zero, add_sub_cancel_left] using h
  | succ depth ih =>
      let e : ℝ → ℝ := StrassenMajorantFamily r depth
      let c := StrassenErrorCoefficient r depth
      let m : ℝ := ((2 ^ (r + depth) : ℕ) : ℝ)
      have hu : (fun u : ℝ ↦ u) =O[𝓝 0] (fun u : ℝ ↦ u) :=
        Asymptotics.isBigO_refl _ _
      have huOne : (fun u : ℝ ↦ u) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
        continuousAt_id.isBigO_one ℝ
      have huSqOu : (fun u : ℝ ↦ u ^ 2) =O[𝓝 0] (fun u : ℝ ↦ u) := by
        simpa only [pow_two, mul_one] using hu.mul huOne
      have hLinear : (fun u : ℝ ↦ c * u) =O[𝓝 0] (fun u : ℝ ↦ u) :=
        hu.const_mul_left c
      have he : e =O[𝓝 0] (fun u : ℝ ↦ u) := by
        have hsum := hLinear.add (ih.trans huSqOu)
        apply hsum.congr'
        · exact Filter.Eventually.of_forall fun u ↦ by
            dsimp [e, c, StrassenMajorantRemainder]
            ring
        · exact Filter.EventuallyEq.rfl
      have hStep := strassenStepResidual_isBigO_u_sq m e he
      have hPrevious := ih.const_mul_left (12 : ℝ)
      have h := hStep.add hPrevious
      apply h.congr'
      · exact Filter.Eventually.of_forall fun u ↦ by
          dsimp [StrassenMajorantRemainder,
            StrassenMajorantFamily, e, c, m]
          rw [strassen_coefficient]
          unfold StrassenStepResidual
          norm_num [Nat.cast_pow, pow_add]
          ring
      · exact Filter.EventuallyEq.rfl

/--  with the exact 12/46 recurrence coefficient and its
explicit remainder family. -/
theorem strassen_firstOrder
    (fp : FPModel) (r depth : ℕ) (hvalid : gammaValid fp (2 ^ r))
    (A B : RecursiveMatrixProductType r depth) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : RecursiveMaxNormLe r depth A a)
    (hB : RecursiveMaxNormLe r depth B b) :
    RecursiveErrorLe r depth (A * B)
      (FlStrassenRecursive fp r depth A B)
      ((StrassenErrorCoefficient r depth * fp.u +
          StrassenMajorantRemainder r depth fp.u) * a * b) := by
  have h := strassen_exactMajorant fp r hvalid
    depth A B a b ha hb hA hB
  rw [strassenExactMajorant_eq_family fp r depth hvalid] at h
  have hsplit :
      StrassenMajorantFamily r depth fp.u =
        StrassenErrorCoefficient r depth * fp.u +
          StrassenMajorantRemainder r depth fp.u := by
    unfold StrassenMajorantRemainder
    ring
  rwa [hsplit] at h

/--  with the closed coefficient; the same
quadratic remainder is retained explicitly. -/
theorem strassen_closedCoefficient_firstOrder
    (fp : FPModel) (r depth : ℕ) (hvalid : gammaValid fp (2 ^ r))
    (A B : RecursiveMatrixProductType r depth) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : RecursiveMaxNormLe r depth A a)
    (hB : RecursiveMaxNormLe r depth B b) :
    RecursiveErrorLe r depth (A * B)
      (FlStrassenRecursive fp r depth A B)
      ((StrassenClosedCoefficient r depth * fp.u +
          StrassenMajorantRemainder r depth fp.u) * a * b) := by
  have h := strassen_firstOrder fp r depth hvalid
    A B a b ha hb hA hB
  apply recursiveErrorLe_mono r depth _ _ h
  have hc := strassenErrorCoefficient_le r depth
  have hs : 0 ≤ fp.u * a * b :=
    mul_nonneg (mul_nonneg fp.u_nonneg ha) hb
  have hm := mul_le_mul_of_nonneg_right hc hs
  dsimp [StrassenClosedCoefficient] at hm ⊢
  nlinarith

end NumStability
