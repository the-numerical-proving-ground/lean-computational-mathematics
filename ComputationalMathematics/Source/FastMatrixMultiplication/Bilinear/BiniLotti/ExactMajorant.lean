/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import ComputationalMathematics.Source.FastMatrixMultiplication.Bilinear.Basic
import ComputationalMathematics.Source.FastMatrixMultiplication.Bilinear.BiniLotti.Execution
import ComputationalMathematics.Source.FastMatrixMultiplication.Bilinear.BiniLotti.RecursiveAlgebra
import ComputationalMathematics.Source.FastMatrixMultiplication.Bilinear.MillerWeights

namespace NumStability

open scoped Topology BigOperators
open Filter

/-!
# Bini--Lotti exact majorant

Nonnegativity and the exact recursive error majorant for.
-/

theorem biniExactMajorant_nonneg
    (fp : FPModel) {h t : ℕ} (alg : FastMatrixProductBilinearAlgorithm h t)
    (hLinear : gammaValid fp (h * h)) (hOutput : gammaValid fp t) :
    ∀ depth, 0 ≤ BiniExactMajorant fp alg depth
  | 0 => fp.u_nonneg
  | depth + 1 => by
      rw [BiniExactMajorant]
      have hK : 0 ≤ MillerWeightTotal alg := by
        unfold MillerWeightTotal
        exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          miller_weight_nonneg alg i j
      have hN : 0 ≤ (((h ^ depth : ℕ) : ℝ)) := Nat.cast_nonneg _
      have he := biniExactMajorant_nonneg fp alg hLinear hOutput depth
      have hg := gamma_nonneg fp hLinear
      have hgt := gamma_nonneg fp hOutput
      unfold BiniStepMajorant BiniProductErrorCore
        BiniProductNormCore
      positivity

/-- Exact nonlinear Bini--Lotti bound for the literal recursive evaluator. -/
theorem biniLotti_exactMajorant
    (fp : FPModel) {h t : ℕ} (alg : FastMatrixProductBilinearAlgorithm h t)
    (halg : alg.IsNoncommutativeCorrect)
    (hLinear : gammaValid fp (h * h)) (hOutput : gammaValid fp t) :
    ∀ depth (A B : BiniMatrix h depth) (a b : ℝ),
      0 ≤ a → 0 ≤ b →
      BiniNormLe h depth A a → BiniNormLe h depth B b →
      BiniErrorLe h depth (biniMul h depth A B)
        (BiniFlEvaluate fp alg depth A B)
        (BiniExactMajorant fp alg depth * a * b) := by
  intro depth
  induction depth with
  | zero =>
      intro A B a b ha hb hA hB
      obtain ⟨δ, hδ, hfl⟩ := fp.model_mul A B
      change |A * B - fp.fl_mul A B| ≤ _
      rw [hfl, show A * B - A * B * (1 + δ) = -(A * B) * δ by ring,
        abs_mul, abs_neg, abs_mul]
      calc
        |A| * |B| * |δ| ≤ a * b * fp.u := by
          exact mul_le_mul (mul_le_mul hA hB (abs_nonneg _) ha)
            hδ (abs_nonneg _) (mul_nonneg ha hb)
        _ = _ := by simp [BiniExactMajorant]; ring
  | succ depth ih =>
      intro A B a b ha hb hA hB
      let g := gamma fp (h * h)
      let gt := gamma fp t
      let N : ℝ := ((h ^ depth : ℕ) : ℝ)
      let e := BiniExactMajorant fp alg depth
      let K := MillerWeightTotal alg
      let PE := BiniProductErrorCore N e g
      let PN := BiniProductNormCore N e g
      have hg : 0 ≤ g := gamma_nonneg fp hLinear
      have hgt : 0 ≤ gt := gamma_nonneg fp hOutput
      have hN : 0 ≤ N := by dsimp [N]; positivity
      have he : 0 ≤ e := biniExactMajorant_nonneg fp alg hLinear hOutput depth
      have hK : 0 ≤ K := by
        dsimp [K, MillerWeightTotal]
        exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          miller_weight_nonneg alg i j
      have hPE : 0 ≤ PE := by
        dsimp [PE, BiniProductErrorCore]
        positivity
      have hPN : 0 ≤ PN := by
        dsimp [PN, BiniProductNormCore]
        positivity
      let X := fun k : Fin t ↦
        BiniExactDot h (h * h) depth (MillerFlattenU alg k)
          (BiniFlattenBlock A)
      let Y := fun k : Fin t ↦
        BiniExactDot h (h * h) depth (MillerFlattenV alg k)
          (BiniFlattenBlock B)
      let Xhat := fun k : Fin t ↦
        biniFlDot fp h (h * h) depth (MillerFlattenU alg k)
          (BiniFlattenBlock A)
      let Yhat := fun k : Fin t ↦
        biniFlDot fp h (h * h) depth (MillerFlattenV alg k)
          (BiniFlattenBlock B)
      let P := fun k : Fin t ↦ BiniFlEvaluate fp alg depth (Xhat k) (Yhat k)
      have hAflat (q : Fin (h * h)) :
          BiniNormLe h depth (BiniFlattenBlock A q) a :=
        hA _ _
      have hBflat (q : Fin (h * h)) :
          BiniNormLe h depth (BiniFlattenBlock B q) b :=
        hB _ _
      have hXcert (k : Fin t) : BiniCertificate h depth (X k) (Xhat k)
          (g * MillerUWeight alg k * a)
          ((1 + g) * MillerUWeight alg k * a) := by
        have hc := biniFlDot_certificate fp h (h * h) hLinear depth
          (MillerFlattenU alg k)
          (BiniFlattenBlock A) (BiniFlattenBlock A)
          (fun _ ↦ 0) (fun _ ↦ a) (fun _ ↦ by norm_num) (fun _ ↦ ha)
          (fun q ↦ biniError_refl h depth _ ) hAflat
        constructor
        · simpa [X, Xhat, g, MillerUWeight, pow_two,
            Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm, mul_assoc]
            using hc.1
        · simpa [Xhat, g, MillerUWeight, pow_two,
            Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm, mul_assoc]
            using hc.2
      have hYcert (k : Fin t) : BiniCertificate h depth (Y k) (Yhat k)
          (g * MillerVWeight alg k * b)
          ((1 + g) * MillerVWeight alg k * b) := by
        have hc := biniFlDot_certificate fp h (h * h) hLinear depth
          (MillerFlattenV alg k)
          (BiniFlattenBlock B) (BiniFlattenBlock B)
          (fun _ ↦ 0) (fun _ ↦ b) (fun _ ↦ by norm_num) (fun _ ↦ hb)
          (fun q ↦ biniError_refl h depth _) hBflat
        constructor
        · simpa [Y, Yhat, g, MillerVWeight, pow_two,
            Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm, mul_assoc]
            using hc.1
        · simpa [Yhat, g, MillerVWeight, pow_two,
            Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm, mul_assoc]
            using hc.2
      have hYexact (k : Fin t) : BiniNormLe h depth (Y k)
          (MillerVWeight alg k * b) := by
        have hn := biniExactDot_norm h (h * h) depth
          (MillerFlattenV alg k) (BiniFlattenBlock B)
          (fun _ ↦ b) (fun _ ↦ hb) hBflat
        simpa [Y, MillerVWeight, Finset.mul_sum, Finset.sum_mul,
          mul_comm, mul_left_comm, mul_assoc] using hn
      have hProduct (k : Fin t) : BiniCertificate h depth
          (biniMul h depth (X k) (Y k)) (P k)
          (PE * MillerUWeight alg k *
            MillerVWeight alg k * a * b)
          (PN * MillerUWeight alg k *
            MillerVWeight alg k * a * b) := by
        let uw := MillerUWeight alg k
        let vw := MillerVWeight alg k
        have huw : 0 ≤ uw := by dsimp [uw, MillerUWeight]; positivity
        have hvw : 0 ≤ vw := by dsimp [vw, MillerVWeight]; positivity
        have hrec := ih (Xhat k) (Yhat k) ((1 + g) * uw * a)
          ((1 + g) * vw * b) (by positivity) (by positivity)
          (hXcert k).norm_le (hYcert k).norm_le
        have hp := biniCertificate_product h depth
          (X k) (Xhat k) (Y k) (Yhat k) (P k)
          (vw * b) (g * uw * a) ((1 + g) * uw * a)
          (g * vw * b) ((1 + g) * vw * b) e
          (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
          (by simpa [vw] using hYexact k)
          (by simpa [uw] using hXcert k) (by simpa [vw] using hYcert k)
          (by simpa [P, e, uw, vw] using hrec)
        constructor
        · convert hp.error_le using 1
          dsimp [PE, BiniProductErrorCore, N, e, g, uw, vw]
          ring
        · convert hp.norm_le using 1
          dsimp [PN, BiniProductNormCore, N, e, g, uw, vw]
          ring
      have hOutCert (i j : Fin h) := biniFlDot_certificate fp h t hOutput
        depth (alg.W i j)
        (fun k ↦ biniMul h depth (X k) (Y k)) P
        (fun k ↦ PE * MillerUWeight alg k *
          MillerVWeight alg k * a * b)
        (fun k ↦ PN * MillerUWeight alg k *
          MillerVWeight alg k * a * b)
        (fun k ↦ by
          have hu : 0 ≤ MillerUWeight alg k := by
            unfold MillerUWeight
            positivity
          have hv : 0 ≤ MillerVWeight alg k := by
            unfold MillerVWeight
            positivity
          positivity)
        (fun k ↦ by
          have hu : 0 ≤ MillerUWeight alg k := by
            unfold MillerUWeight
            positivity
          have hv : 0 ≤ MillerVWeight alg k := by
            unfold MillerVWeight
            positivity
          positivity)
        (fun k ↦ (hProduct k).error_le) (fun k ↦ (hProduct k).norm_le)
      have hCorrect := halg depth A B
      intro i j
      have hEntry := (hOutCert i j).1
      have hWeight := miller_weight_le_total alg i j
      have hcore : 0 ≤ PE + gt * PN := add_nonneg hPE (mul_nonneg hgt hPN)
      have hscaled := mul_le_mul_of_nonneg_left hWeight hcore
      have hab : 0 ≤ a * b := mul_nonneg ha hb
      have hscaled := mul_le_mul_of_nonneg_right hscaled hab
      have hPEsum :
          (∑ q, |alg.W i j q| * (PE * MillerUWeight alg q *
            MillerVWeight alg q * a * b)) =
            PE * MillerWeight alg i j * (a * b) := by
        rw [MillerWeight]
        calc
          _ = ∑ q, PE * (|alg.W i j q| * MillerUWeight alg q *
                MillerVWeight alg q) * (a * b) := by
              apply Finset.sum_congr rfl
              intro q _
              ring
          _ = _ := by rw [Finset.mul_sum, Finset.sum_mul]
      have hPNsum :
          (∑ q, |alg.W i j q| * (PN * MillerUWeight alg q *
            MillerVWeight alg q * a * b)) =
            PN * MillerWeight alg i j * (a * b) := by
        rw [MillerWeight]
        calc
          _ = ∑ q, PN * (|alg.W i j q| * MillerUWeight alg q *
                MillerVWeight alg q) * (a * b) := by
              apply Finset.sum_congr rfl
              intro q _
              ring
          _ = _ := by rw [Finset.mul_sum, Finset.sum_mul]
      have hEntry' := biniError_mono h depth _ _ hEntry
        (show
          (∑ q, |alg.W i j q| * (PE * MillerUWeight alg q *
              MillerVWeight alg q * a * b)) +
            gt * (∑ q, |alg.W i j q| * (PN * MillerUWeight alg q *
              MillerVWeight alg q * a * b)) ≤
            (PE + gt * PN) * MillerWeight alg i j * (a * b) by
          rw [hPEsum, hPNsum]
          ring_nf
          exact le_rfl)
      have hmonoRaw := biniError_mono h depth _ _ hEntry' hscaled
      have hmono : BiniErrorLe h depth
          (BiniExactLevel alg A B i j)
          (BiniFlEvaluate fp alg (depth + 1) A B i j)
          (BiniStepMajorant K N e g gt * a * b) := by
        convert hmonoRaw using 1
        all_goals
          first
          | rfl
          | (dsimp [BiniExactLevel, BiniFlEvaluate, X, Y, Xhat, Yhat,
                P, BiniStepMajorant, K, N, e, g, gt, PE, PN]; ring)
      have hCorrectEntry := congrArg
        (fun M : BiniMatrix h (depth + 1) ↦ M i j) hCorrect
      change BiniExactLevel alg A B i j =
        biniMul h (depth + 1) A B i j at hCorrectEntry
      rw [← hCorrectEntry]
      simpa [BiniExactMajorant, K, N, e, g, gt] using hmono

end NumStability
