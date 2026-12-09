/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import ComputationalMathematics.Source.FastMatrixMultiplication.Strassen.Recurrences
import ComputationalMathematics.Source.FastMatrixMultiplication.ErrorAnalysis.GammaAsymptotics
import ComputationalMathematics.Source.FastMatrixMultiplication.Winograd.BackwardError.Certificates
import ComputationalMathematics.Source.FastMatrixMultiplication.Winograd.BackwardError.ExactMajorant
import ComputationalMathematics.Source.FastMatrixMultiplication.Winograd.BackwardError.Execution

namespace NumStability

open scoped BigOperators Topology
open Filter

/-!
# Winograd-Strassen error bound

This module linearizes the exact recursive majorant, proves its quadratic
remainder estimate, and derives the closed first-order coefficient stated in
 and.
-/

/-! ## The 18/89 linearization in the relation -/

noncomputable def WinogradStepResidual (m e u : ℝ) : ℝ :=
  WinogradStepMajorant m e u - (89 * m * u + 18 * e)

private noncomputable def WinogradStepMQuadratic (u : ℝ) : ℝ :=
  197 + 256 * u + 211 * u ^ 2 + 109 * u ^ 3 + 32 * u ^ 4 + 4 * u ^ 5

private noncomputable def WinogradStepEQuadratic (u : ℝ) : ℝ :=
  89 + 197 * u + 256 * u ^ 2 + 211 * u ^ 3 + 109 * u ^ 4 +
    32 * u ^ 5 + 4 * u ^ 6

theorem winogradStepResidual_factor (m e u : ℝ) :
    WinogradStepResidual m e u =
      m * u ^ 2 * WinogradStepMQuadratic u +
        e * u * WinogradStepEQuadratic u := by
  unfold WinogradStepResidual WinogradStepMajorant
    WinogradQError WinogradQNorm
    WinogradT1Error WinogradT1Norm
    WinogradP1Error WinogradP1Norm
    WinogradP4Error WinogradP4Norm
    WinogradP6Error WinogradP6Norm
    WinogradProductError WinogradProductNorm
    WinogradN1 WinogradE1
    WinogradN2 WinogradE2
    WinogradN4 WinogradE4
    WinogradStepMQuadratic WinogradStepEQuadratic
  simp only [WinogradN1, WinogradE1,
    WinogradN2, WinogradE2]
  ring

private theorem winogradStepMQuadratic_continuousAt :
    ContinuousAt WinogradStepMQuadratic 0 := by
  unfold WinogradStepMQuadratic
  fun_prop

private theorem winogradStepEQuadratic_continuousAt :
    ContinuousAt WinogradStepEQuadratic 0 := by
  unfold WinogradStepEQuadratic
  fun_prop

theorem winogradStepResidual_isBigO_u_sq
    (m : ℝ) (e : ℝ → ℝ)
    (he : e =O[𝓝 0] (fun u : ℝ ↦ u)) :
    (fun u : ℝ ↦ WinogradStepResidual m (e u) u)
      =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
  have huSq : (fun u : ℝ ↦ u ^ 2) =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) :=
    Asymptotics.isBigO_refl _ _
  have hMCoeff :
      (fun u : ℝ ↦ m * WinogradStepMQuadratic u)
        =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (continuousAt_const.mul winogradStepMQuadratic_continuousAt).isBigO_one ℝ
  have hMTerm :
      (fun u : ℝ ↦ m * u ^ 2 * WinogradStepMQuadratic u)
        =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
    have h := huSq.mul hMCoeff
    simpa only [mul_one, mul_assoc, mul_comm, mul_left_comm] using h
  have hu : (fun u : ℝ ↦ u) =O[𝓝 0] (fun u : ℝ ↦ u) :=
    Asymptotics.isBigO_refl _ _
  have hECoeff :
      (fun u : ℝ ↦ WinogradStepEQuadratic u)
        =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    winogradStepEQuadratic_continuousAt.isBigO_one ℝ
  have hETerm :
      (fun u : ℝ ↦ e u * u * WinogradStepEQuadratic u)
        =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
    have h := (he.mul hu).mul hECoeff
    simpa only [pow_two, mul_one, mul_assoc] using h
  have h := hMTerm.add hETerm
  apply h.congr'
  · exact Filter.Eventually.of_forall fun u ↦ by
      exact (winogradStepResidual_factor m (e u) u).symm
  · exact Filter.EventuallyEq.rfl

noncomputable def WinogradMajorantFamily (r : ℕ) : ℕ → ℝ → ℝ
  | 0, u =>
      (4 : ℝ) ^ r * u +
        ((2 ^ r : ℕ) : ℝ) * fastMatrixProductGammaRemainder (2 ^ r) u
  | depth + 1, u =>
      WinogradStepMajorant ((2 ^ (r + depth) : ℕ) : ℝ)
        (WinogradMajorantFamily r depth u) u

noncomputable def WinogradMajorantRemainder
    (r depth : ℕ) (u : ℝ) : ℝ :=
  WinogradMajorantFamily r depth u -
    WinogradStrassenErrorCoefficient r depth * u

theorem winogradExactMajorant_eq_family
    (fp : FPModel) (r depth : ℕ) (hvalid : gammaValid fp (2 ^ r)) :
    WinogradExactMajorant fp r depth =
      WinogradMajorantFamily r depth fp.u := by
  induction depth with
  | zero =>
      rw [WinogradExactMajorant, WinogradMajorantFamily,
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
      rw [WinogradExactMajorant, WinogradMajorantFamily, ih]

theorem winogradMajorantRemainder_isBigO_u_sq (r depth : ℕ) :
    (fun u : ℝ ↦ WinogradMajorantRemainder r depth u)
      =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
  induction depth with
  | zero =>
      have h := (gammaRemainder_isBigO_u_sq (2 ^ r)).const_mul_left
        (((2 ^ r : ℕ) : ℝ))
      simpa only [WinogradMajorantRemainder,
        WinogradMajorantFamily,
        winogradStrassenErrorCoefficient_zero,
        add_sub_cancel_left] using h
  | succ depth ih =>
      let e : ℝ → ℝ := WinogradMajorantFamily r depth
      let c := WinogradStrassenErrorCoefficient r depth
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
            dsimp [e, c, WinogradMajorantRemainder]
            ring
        · exact Filter.EventuallyEq.rfl
      have hStep := winogradStepResidual_isBigO_u_sq m e he
      have hPrevious := ih.const_mul_left (18 : ℝ)
      have h := hStep.add hPrevious
      apply h.congr'
      · exact Filter.Eventually.of_forall fun u ↦ by
          dsimp [WinogradMajorantRemainder,
            WinogradMajorantFamily, e, c, m]
          rw [winogradStrassenErrorCoefficient_step]
          unfold WinogradStepResidual
          norm_num [Nat.cast_pow, pow_add]
          ring
      · exact Filter.EventuallyEq.rfl

theorem winograd_firstOrder
    (fp : FPModel) (r depth : ℕ) (hvalid : gammaValid fp (2 ^ r))
    (A B : RecursiveMatrixProductType r depth) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : RecursiveMaxNormLe r depth A a)
    (hB : RecursiveMaxNormLe r depth B b) :
    RecursiveErrorLe r depth (A * B)
      (FlWinogradStrassenRecursive fp r depth A B)
      ((WinogradStrassenErrorCoefficient r depth * fp.u +
          WinogradMajorantRemainder r depth fp.u) * a * b) := by
  have h := winograd_exactMajorant fp r hvalid
    depth A B a b ha hb hA hB
  rw [winogradExactMajorant_eq_family fp r depth hvalid] at h
  have hsplit : WinogradMajorantFamily r depth fp.u =
      WinogradStrassenErrorCoefficient r depth * fp.u +
        WinogradMajorantRemainder r depth fp.u := by
    unfold WinogradMajorantRemainder
    ring
  rwa [hsplit] at h

/--  in the closed form. -/
theorem winograd_closedCoefficient_firstOrder
    (fp : FPModel) (r depth : ℕ) (hvalid : gammaValid fp (2 ^ r))
    (A B : RecursiveMatrixProductType r depth) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : RecursiveMaxNormLe r depth A a)
    (hB : RecursiveMaxNormLe r depth B b) :
    RecursiveErrorLe r depth (A * B)
      (FlWinogradStrassenRecursive fp r depth A B)
      ((WinogradStrassenClosedCoefficient r depth * fp.u +
          WinogradMajorantRemainder r depth fp.u) * a * b) := by
  have h := winograd_firstOrder fp r depth hvalid
    A B a b ha hb hA hB
  apply recursiveErrorLe_mono r depth _ _ h
  have hc := winogradStrassenErrorCoefficient_le r depth
  have hs : 0 ≤ fp.u * a * b :=
    mul_nonneg (mul_nonneg fp.u_nonneg ha) hb
  have hm := mul_le_mul_of_nonneg_right hc hs
  dsimp [WinogradStrassenClosedCoefficient] at hm ⊢
  nlinarith

end NumStability
