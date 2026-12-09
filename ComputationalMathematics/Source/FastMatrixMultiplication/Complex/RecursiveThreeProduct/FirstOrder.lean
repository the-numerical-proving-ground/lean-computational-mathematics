/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import ComputationalMathematics.Source.FastMatrixMultiplication.Strassen.Recurrences
import ComputationalMathematics.Source.FastMatrixMultiplication.Strassen.BackwardError.ErrorBound
import ComputationalMathematics.Source.FastMatrixMultiplication.Strassen.BackwardError.ExactMajorant
import ComputationalMathematics.Source.FastMatrixMultiplication.Complex.RecursiveThreeProduct.ExactMajorant
import ComputationalMathematics.Source.FastMatrixMultiplication.Complex.RecursiveThreeProduct.Execution

namespace NumStability

open scoped Topology
open Filter

/-!
# Combined 3M--Strassen first-order bound

First-order real and imaginary coefficients, quadratic remainders, and the final source coefficient.
-/

/-! ### First-order split -/

noncomputable def ThreeMStrassenRealFamily (r depth : ℕ) (u : ℝ) : ℝ :=
  ThreeMStrassenRealMajorant (((2 ^ (r + depth) : ℕ) : ℝ))
    (StrassenMajorantFamily r depth u) u

noncomputable def ThreeMStrassenImagFamily (r depth : ℕ) (u : ℝ) : ℝ :=
  ThreeMStrassenImagMajorant (((2 ^ (r + depth) : ℕ) : ℝ))
    (StrassenMajorantFamily r depth u) u

noncomputable def ThreeMStrassenRealFirstOrder (r depth : ℕ) : ℝ :=
  2 * StrassenErrorCoefficient r depth +
    2 * (((2 ^ (r + depth) : ℕ) : ℝ))

noncomputable def ThreeMStrassenImagFirstOrder (r depth : ℕ) : ℝ :=
  4 * StrassenErrorCoefficient r depth +
    11 * (((2 ^ (r + depth) : ℕ) : ℝ))

noncomputable def ThreeMStrassenRealRemainder
    (r depth : ℕ) (u : ℝ) : ℝ :=
  ThreeMStrassenRealFamily r depth u -
    ThreeMStrassenRealFirstOrder r depth * u

noncomputable def ThreeMStrassenImagRemainder
    (r depth : ℕ) (u : ℝ) : ℝ :=
  ThreeMStrassenImagFamily r depth u -
    ThreeMStrassenImagFirstOrder r depth * u

theorem threeMStrassenMajorants_eq_families
    (fp : FPModel) (r depth : ℕ) (hvalid : gammaValid fp (2 ^ r)) :
    ThreeMStrassenRealMajorant (((2 ^ (r + depth) : ℕ) : ℝ))
        (StrassenExactMajorant fp r depth) fp.u =
      ThreeMStrassenRealFamily r depth fp.u ∧
    ThreeMStrassenImagMajorant (((2 ^ (r + depth) : ℕ) : ℝ))
        (StrassenExactMajorant fp r depth) fp.u =
      ThreeMStrassenImagFamily r depth fp.u := by
  rw [strassenExactMajorant_eq_family fp r depth hvalid]
  exact ⟨rfl, rfl⟩

theorem threeMStrassenRemainders_isBigO_u_sq (r depth : ℕ) :
    (fun u : ℝ ↦ ThreeMStrassenRealRemainder r depth u)
        =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) ∧
      (fun u : ℝ ↦ ThreeMStrassenImagRemainder r depth u)
        =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
  let n : ℝ := (((2 ^ (r + depth) : ℕ) : ℝ))
  let c := StrassenErrorCoefficient r depth
  let e : ℝ → ℝ := StrassenMajorantFamily r depth
  let F : ℝ → ℝ := fun u ↦
    ThreeMStrassenP3Norm n (e u) u +
      ThreeMStrassenP1Norm n (e u)
  let G : ℝ → ℝ := fun u ↦
    (1 + u) * F u + ThreeMStrassenP1Norm n (e u)
  have hu : (fun u : ℝ ↦ u) =O[𝓝 0] (fun u : ℝ ↦ u) :=
    Asymptotics.isBigO_refl _ _
  have huOne : (fun u : ℝ ↦ u) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    continuousAt_id.isBigO_one ℝ
  have huSq : (fun u : ℝ ↦ u ^ 2) =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) :=
    Asymptotics.isBigO_refl _ _
  have huSqOu : (fun u : ℝ ↦ u ^ 2) =O[𝓝 0] (fun u : ℝ ↦ u) := by
    simpa only [pow_two, mul_one] using hu.mul huOne
  have heR : (fun u : ℝ ↦ e u - c * u)
      =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
    simpa [e, c, StrassenMajorantRemainder] using
      strassenMajorantRemainder_isBigO_u_sq r depth
  have he : e =O[𝓝 0] (fun u : ℝ ↦ u) := by
    have hsum := (hu.const_mul_left c).add (heR.trans huSqOu)
    apply hsum.congr'
    · exact Filter.Eventually.of_forall fun u ↦ by
        dsimp [e, c, StrassenMajorantRemainder]
        ring
    · exact Filter.EventuallyEq.rfl
  have heOne := he.trans huOne
  have hue : (fun u : ℝ ↦ u * e u) =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
    simpa only [pow_two] using hu.mul he
  have huSqe : (fun u : ℝ ↦ u ^ 2 * e u)
      =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
    simpa only [mul_one] using huSq.mul heOne
  have hRealRaw := (heR.const_mul_left 2).add (hue.const_mul_left 2)
  have hReal : (fun u : ℝ ↦ ThreeMStrassenRealRemainder r depth u)
      =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
    apply hRealRaw.congr'
    · exact Filter.Eventually.of_forall fun u ↦ by
        dsimp [ThreeMStrassenRealRemainder,
          ThreeMStrassenRealFamily,
          ThreeMStrassenRealFirstOrder,
          ThreeMStrassenRealMajorant,
          ThreeMStrassenP1Norm, n, c, e]
        ring
    · exact Filter.EventuallyEq.rfl
  have hTresRaw :=
    (((huSq.const_mul_left n).add heR).add
      (hue.const_mul_left 2)).add huSqe
  have hTres : (fun u : ℝ ↦
      ThreeMStrassenP3Error n (e u) u - (2 * c + 4 * n) * u)
      =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
    have h := hTresRaw.const_mul_left 2
    apply h.congr'
    · exact Filter.Eventually.of_forall fun u ↦ by
        dsimp [ThreeMStrassenP3Error]
        ring
    · exact Filter.EventuallyEq.rfl
  have hFminus : (fun u : ℝ ↦ F u - 3 * n)
      =O[𝓝 0] (fun u : ℝ ↦ u) := by
    have heuOu := hue.trans huSqOu
    have huSqeOu := huSqe.trans huSqOu
    have hsum :=
      (((he.const_mul_left 3).add (hu.const_mul_left (4 * n))).add
        (heuOu.const_mul_left 4)).add
        ((huSqOu.const_mul_left (2 * n)).add (huSqeOu.const_mul_left 2))
    apply hsum.congr'
    · exact Filter.Eventually.of_forall fun u ↦ by
        dsimp [F, ThreeMStrassenP3Norm,
          ThreeMStrassenP1Norm]
        ring
    · exact Filter.EventuallyEq.rfl
  have hConst : (fun _ : ℝ ↦ 3 * n) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    continuousAt_const.isBigO_one ℝ
  have hFOne : F =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hsum := (hFminus.trans huOne).add hConst
    apply hsum.congr'
    · exact Filter.Eventually.of_forall fun u ↦ by ring
    · exact Filter.EventuallyEq.rfl
  have huF : (fun u : ℝ ↦ u * F u) =O[𝓝 0] (fun u : ℝ ↦ u) := by
    simpa only [mul_one] using hu.mul hFOne
  have hGminus : (fun u : ℝ ↦ G u - 4 * n)
      =O[𝓝 0] (fun u : ℝ ↦ u) := by
    have hsum := (hFminus.add huF).add he
    apply hsum.congr'
    · exact Filter.Eventually.of_forall fun u ↦ by
        dsimp [G, F, ThreeMStrassenP1Norm]
        ring
    · exact Filter.EventuallyEq.rfl
  have huFminus : (fun u : ℝ ↦ u * (F u - 3 * n))
      =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
    simpa only [pow_two] using hu.mul hFminus
  have huGminus : (fun u : ℝ ↦ u * (G u - 4 * n))
      =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
    simpa only [pow_two] using hu.mul hGminus
  have hImagRaw := (((hTres.add (heR.const_mul_left 2)).add huFminus).add huGminus)
  have hImag : (fun u : ℝ ↦ ThreeMStrassenImagRemainder r depth u)
      =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
    apply hImagRaw.congr'
    · exact Filter.Eventually.of_forall fun u ↦ by
        dsimp [ThreeMStrassenImagRemainder,
          ThreeMStrassenImagFamily,
          ThreeMStrassenImagFirstOrder,
          ThreeMStrassenImagMajorant, F, G, n, c, e]
        ring
    · exact Filter.EventuallyEq.rfl
  exact ⟨hReal, hImag⟩

/-- First-order form for the actual combined evaluator. -/
theorem threeMStrassen_firstOrder
    (fp : FPModel) (r depth : ℕ) (hvalid : gammaValid fp (2 ^ r))
    (A B : RecursiveComplex r depth) (a b sA sB : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hsA : 0 ≤ sA) (hsB : 0 ≤ sB)
    (hA1 : RecursiveMaxNormLe r depth A.1 a)
    (hA2 : RecursiveMaxNormLe r depth A.2 a)
    (hB1 : RecursiveMaxNormLe r depth B.1 b)
    (hB2 : RecursiveMaxNormLe r depth B.2 b)
    (hAsum : RecursiveMaxNormLe r depth (A.1 + A.2) sA)
    (hBsum : RecursiveMaxNormLe r depth (B.1 + B.2) sB)
    (hSumProduct : sA * sB ≤ 2 * a * b) :
    RecursiveComplexErrorLe r depth
      (ThreeMExactRecursive r depth A B)
      (FlThreeMStrassen fp r depth A B)
      ((ThreeMStrassenRealFirstOrder r depth * fp.u +
          ThreeMStrassenRealRemainder r depth fp.u) * a * b)
      ((ThreeMStrassenImagFirstOrder r depth * fp.u +
          ThreeMStrassenImagRemainder r depth fp.u) * a * b) := by
  have hExact := threeMStrassen_exactMajorant fp r depth hvalid
    A B a b sA sB ha hb hsA hsB hA1 hA2 hB1 hB2 hAsum hBsum hSumProduct
  rcases hExact with ⟨hReal, hImag⟩
  have hFamilies := threeMStrassenMajorants_eq_families fp r depth hvalid
  rw [hFamilies.1] at hReal
  rw [hFamilies.2] at hImag
  have hRealSplit : ThreeMStrassenRealFamily r depth fp.u =
      ThreeMStrassenRealFirstOrder r depth * fp.u +
        ThreeMStrassenRealRemainder r depth fp.u := by
    unfold ThreeMStrassenRealRemainder
    ring
  have hImagSplit : ThreeMStrassenImagFamily r depth fp.u =
      ThreeMStrassenImagFirstOrder r depth * fp.u +
        ThreeMStrassenImagRemainder r depth fp.u := by
    unfold ThreeMStrassenImagRemainder
    ring
  exact ⟨by simpa [hRealSplit] using hReal, by simpa [hImagSplit] using hImag⟩

theorem strassenErrorCoefficient_ge_order_sq (r : ℕ) :
    ∀ depth, ((2 : ℝ) ^ (r + depth)) ^ 2 ≤
      StrassenErrorCoefficient r depth
  | 0 => by
      simp [StrassenErrorCoefficient, pow_two, ← mul_pow]
      norm_num
  | depth + 1 => by
      rw [strassen_coefficient]
      have ih := strassenErrorCoefficient_ge_order_sq r depth
      have hx : 0 ≤ (2 : ℝ) ^ (r + depth) := by positivity
      have hc := strassenErrorCoefficient_nonneg r depth
      calc
        ((2 : ℝ) ^ (r + (depth + 1))) ^ 2 =
            4 * ((2 : ℝ) ^ (r + depth)) ^ 2 := by
          rw [show r + (depth + 1) = (r + depth) + 1 by omega, pow_succ]
          ring
        _ ≤ 12 * StrassenErrorCoefficient r depth +
            46 * (2 : ℝ) ^ (r + depth) := by nlinarith

theorem strassenClosedCoefficient_ge_order_sq (r depth : ℕ) :
    ((2 : ℝ) ^ (r + depth)) ^ 2 ≤ StrassenClosedCoefficient r depth := by
  exact (strassenErrorCoefficient_ge_order_sq r depth).trans
    (by simpa [StrassenClosedCoefficient] using
      strassenErrorCoefficient_le r depth)

theorem threeMStrassenRealFirstOrder_le_source (r depth : ℕ) :
    ThreeMStrassenRealFirstOrder r depth ≤
      ThreeMStrassenCoefficient r depth := by
  let n : ℝ := (2 : ℝ) ^ (r + depth)
  let c := StrassenErrorCoefficient r depth
  let C := StrassenClosedCoefficient r depth
  have hn : 1 ≤ n := by
    dsimp [n]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hn2 : n ≤ n ^ 2 := by nlinarith
  have hC2 : n ^ 2 ≤ C := by
    simpa [n] using strassenClosedCoefficient_ge_order_sq r depth
  have hcC : c ≤ C := by
    simpa [c, C, StrassenClosedCoefficient] using
      strassenErrorCoefficient_le r depth
  have hC0 := strassenClosedCoefficient_nonneg r depth
  dsimp [ThreeMStrassenRealFirstOrder,
    ThreeMStrassenCoefficient, n, c, C]
  norm_num [Nat.cast_pow]
  nlinarith

theorem threeMStrassenImagFirstOrder_le_source (r depth : ℕ) :
    ThreeMStrassenImagFirstOrder r depth ≤
      ThreeMStrassenCoefficient r depth := by
  let n : ℝ := (2 : ℝ) ^ (r + depth)
  let c := StrassenErrorCoefficient r depth
  let C := StrassenClosedCoefficient r depth
  have hC2 : n ^ 2 ≤ C := by
    simpa [n] using strassenClosedCoefficient_ge_order_sq r depth
  have hcC : c ≤ C := by
    simpa [c, C, StrassenClosedCoefficient] using
      strassenErrorCoefficient_le r depth
  have hquad : 11 * n ≤ 2 * n ^ 2 + 24 := by
    nlinarith [sq_nonneg (4 * n - 11)]
  dsimp [ThreeMStrassenImagFirstOrder,
    ThreeMStrassenCoefficient, n, c, C]
  norm_num [Nat.cast_pow]
  nlinarith

/-- The source's combined 3M--Strassen statement: the same
coefficient with multiplier six and four added, for the literal evaluator. -/
theorem threeMStrassen_sourceCoefficient
    (fp : FPModel) (r depth : ℕ) (hvalid : gammaValid fp (2 ^ r))
    (A B : RecursiveComplex r depth) (a b sA sB : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hsA : 0 ≤ sA) (hsB : 0 ≤ sB)
    (hA1 : RecursiveMaxNormLe r depth A.1 a)
    (hA2 : RecursiveMaxNormLe r depth A.2 a)
    (hB1 : RecursiveMaxNormLe r depth B.1 b)
    (hB2 : RecursiveMaxNormLe r depth B.2 b)
    (hAsum : RecursiveMaxNormLe r depth (A.1 + A.2) sA)
    (hBsum : RecursiveMaxNormLe r depth (B.1 + B.2) sB)
    (hSumProduct : sA * sB ≤ 2 * a * b) :
    RecursiveComplexErrorLe r depth
      (ThreeMExactRecursive r depth A B)
      (FlThreeMStrassen fp r depth A B)
      ((ThreeMStrassenCoefficient r depth * fp.u +
          ThreeMStrassenRealRemainder r depth fp.u) * a * b)
      ((ThreeMStrassenCoefficient r depth * fp.u +
          ThreeMStrassenImagRemainder r depth fp.u) * a * b) := by
  rcases threeMStrassen_firstOrder fp r depth hvalid
    A B a b sA sB ha hb hsA hsB hA1 hA2 hB1 hB2 hAsum hBsum hSumProduct with
    ⟨hReal, hImag⟩
  constructor
  · apply recursiveErrorLe_mono r depth _ _ hReal
    have hc := threeMStrassenRealFirstOrder_le_source r depth
    have hs := mul_le_mul_of_nonneg_right hc fp.u_nonneg
    have hab : 0 ≤ a * b := mul_nonneg ha hb
    calc
      _ = (ThreeMStrassenRealFirstOrder r depth * fp.u +
          ThreeMStrassenRealRemainder r depth fp.u) * (a * b) := by ring
      _ ≤ (ThreeMStrassenCoefficient r depth * fp.u +
          ThreeMStrassenRealRemainder r depth fp.u) * (a * b) :=
        mul_le_mul_of_nonneg_right (add_le_add hs le_rfl) hab
      _ = _ := by ring
  · apply recursiveErrorLe_mono r depth _ _ hImag
    have hc := threeMStrassenImagFirstOrder_le_source r depth
    have hs := mul_le_mul_of_nonneg_right hc fp.u_nonneg
    have hab : 0 ≤ a * b := mul_nonneg ha hb
    calc
      _ = (ThreeMStrassenImagFirstOrder r depth * fp.u +
          ThreeMStrassenImagRemainder r depth fp.u) * (a * b) := by ring
      _ ≤ (ThreeMStrassenCoefficient r depth * fp.u +
          ThreeMStrassenImagRemainder r depth fp.u) * (a * b) :=
        mul_le_mul_of_nonneg_right (add_le_add hs le_rfl) hab
      _ = _ := by ring

end NumStability
