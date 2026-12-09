/-
Copyright (c) 2026 QED. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.
SPDX-License-Identifier: Apache-2.0
See LICENSES/Apache-2.0.txt.
Authors: QED
-/
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Topology.Basic
import ComputationalMathematics.Algorithms.DotProduct

namespace NumStability

open scoped BigOperators Topology
open Filter

/-!
# Gamma asymptotics

Exact first-order splitting and asymptotics of the standard gamma factors used in,.
-/

section GammaAsymptotics

/-- The exact quadratic-and-higher remainder in `gamma_k`. -/
noncomputable def fastMatrixProductGammaRemainder (k : ℕ) (u : ℝ) : ℝ :=
  (((k : ℝ) * u) ^ 2) / (1 - (k : ℝ) * u)

noncomputable def GammaRemainderCoefficient (k : ℕ) (u : ℝ) : ℝ :=
  (k : ℝ) ^ 2 / (1 - (k : ℝ) * u)

theorem gamma_split (fp : FPModel) (k : ℕ)
    (hvalid : gammaValid fp k) :
    gamma fp k = (k : ℝ) * fp.u + fastMatrixProductGammaRemainder k fp.u := by
  simpa [fastMatrixProductGammaRemainder] using
    gamma_eq_linear_plus_quadratic_remainder fp k hvalid

theorem gammaRemainder_factor (k : ℕ) (u : ℝ) :
    fastMatrixProductGammaRemainder k u =
      u ^ 2 * GammaRemainderCoefficient k u := by
  unfold fastMatrixProductGammaRemainder GammaRemainderCoefficient
  ring

theorem gammaRemainderCoefficient_continuousAt_zero (k : ℕ) :
    ContinuousAt (GammaRemainderCoefficient k) 0 := by
  unfold GammaRemainderCoefficient
  have hden : ContinuousAt (fun u : ℝ => 1 - (k : ℝ) * u) 0 :=
    continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
  have hden0 : 1 - (k : ℝ) * 0 ≠ 0 := by simp
  exact ContinuousAt.div (f := fun _ : ℝ => (k : ℝ) ^ 2)
    (g := fun u : ℝ => 1 - (k : ℝ) * u) continuousAt_const hden hden0

/-- The remainder in the source's first-order gamma expansion is genuinely
`O(u²)` as `u → 0`, with the operation count fixed. -/
theorem gammaRemainder_isBigO_u_sq (k : ℕ) :
    (fun u : ℝ ↦ fastMatrixProductGammaRemainder k u) =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
  have huSq : (fun u : ℝ ↦ u ^ 2) =O[𝓝 0] (fun u : ℝ ↦ u ^ 2) :=
    Asymptotics.isBigO_refl _ _
  have hCoeff :
      (fun u : ℝ ↦ GammaRemainderCoefficient k u) =O[𝓝 0]
        (fun _ : ℝ ↦ (1 : ℝ)) :=
    (gammaRemainderCoefficient_continuousAt_zero k).isBigO_one ℝ
  have hProduct := huSq.mul hCoeff
  simpa only [gammaRemainder_factor, mul_one] using hProduct

/-- Rewrite any exact-gamma error bound into its printed linear term plus the
explicit quadratic remainder. -/
theorem error_bound_gamma_split (fp : FPModel) (k : ℕ)
    (error budget : ℝ) (hvalid : gammaValid fp k)
    (h : error ≤ gamma fp k * budget) :
    error ≤ (k : ℝ) * fp.u * budget +
      fastMatrixProductGammaRemainder k fp.u * budget := by
  rw [gamma_split fp k hvalid] at h
  nlinarith

end GammaAsymptotics

end NumStability
