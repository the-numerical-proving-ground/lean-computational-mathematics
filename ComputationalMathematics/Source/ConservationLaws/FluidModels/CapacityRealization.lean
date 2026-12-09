/-
SPDX-License-Identifier: MIT
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import ComputationalMathematics.Source.ConservationLaws.FluidModels.CapacityRealizationTarget
import ComputationalMathematics.Source.ConservationLaws.Conservation.CapacityBalance
import Mathlib.Tactic

/-!
# CapacityRealization

A nonconstant-capacity realization of the tracer balance law.
-/

namespace NumStability.ConservationLaws

private def c (x : ℝ) : ℝ := 1 + x
private noncomputable def q (x t : ℝ) : ℝ := 5 + t - x - x ^ 2 / 2
private def f (s : ℝ) : ℝ := s

private theorem q_time (x t : ℝ) :
    HasDerivAt (fun τ => q x τ) 1 t := by
  have hfun : (fun τ => q x τ) = fun τ => 5 - x - x ^ 2 / 2 + τ := by
    funext τ
    unfold q
    ring
  rw [hfun]
  exact HasDerivAt.const_add _ (hasDerivAt_id' t)

private theorem q_space (x t : ℝ) :
    HasDerivAt (fun ξ => q ξ t) (-(1 + x)) x := by
  have hpow : HasDerivAt (fun ξ : ℝ => ξ ^ 2) (2 * x) x := by
    simpa [mul_comm] using! (hasDerivAt_id' x).fun_pow 2
  have hlin : HasDerivAt (fun ξ : ℝ => 5 + t - ξ) (-1) x := by
    exact HasDerivAt.const_sub _ (hasDerivAt_id' x)
  have hfun : (fun ξ => q ξ t) = fun ξ => (5 + t - ξ) - (1 / 2) * ξ ^ 2 := by
    funext ξ
    unfold q
    ring
  rw [hfun]
  exact (HasDerivAt.fun_sub hlin (hpow.const_mul (1 / 2 : ℝ))).congr_deriv (by ring)

theorem capacityRealization : capacityRealizationTarget := by
  refine ⟨?_, capacityBalance, c, q, f, ?_, ?_⟩
  · intro capacity state flux
    constructor <;> rfl
  · norm_num [c]
  · intro x hx t ht
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have ht0 : 0 < t := ht.1
    have hsq : x ^ 2 < 1 := by
      nlinarith [mul_pos hx0 (sub_pos.mpr hx1)]
    have hqpos : 0 < q x t := by
      dsimp [q]
      nlinarith
    have hcpos : 0 < c x := by
      dsimp [c]
      linarith
    have hdist : (capacityStateFlux (c x) (q x t) f).1 ≠ q x t := by
      simp only [capacityStateFlux]
      intro heq
      have hp : 0 < x * q x t := mul_pos hx0 hqpos
      dsimp [c] at heq
      nlinarith
    have hweighted :
        HasDerivAt (fun τ => (capacityStateFlux (c x) (q x τ) f).1) (c x) t := by
      simpa [capacityStateFlux] using (q_time x t).const_mul (c x)
    have hflux :
        HasDerivAt (fun ξ => (capacityStateFlux (c ξ) (q ξ t) f).2)
          (-(1 + x)) x := by
      simpa [capacityStateFlux, f] using q_space x t
    refine ⟨hcpos, hqpos, hdist, 1, c x, -(1 + x), ?_, ?_, q_time x t,
      hweighted, hflux, ?_⟩
    · norm_num
    · linarith
    · simp [c]

#print axioms q_time
#print axioms q_space
#print axioms capacityRealization


end NumStability.ConservationLaws
