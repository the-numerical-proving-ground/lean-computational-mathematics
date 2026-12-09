/-
SPDX-License-Identifier: MIT
-/

import ComputationalMathematics.Analysis.PartialDifferentialEquations.ConservationLaws.VariableCoefficient
import ComputationalMathematics.Source.ConservationLaws.WavePropagation.ScalarHyperbolicity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Variable coefficients and conservation form



failure of a local flux representation for the unchanged state variable.
-/

namespace NumStability

/-- A positive smooth pointwise hyperbolic scalar transport coefficient need
not admit any local flux for the unchanged density, even when that flux is
allowed to depend explicitly on position. This does not rule out changes of
density or integrating factors. -/
theorem exists_hyperbolic_variableCoefficient_without_localFlux :
    ∃ coefficient : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) coefficient ∧
      (∀ x, 0 < coefficient x) ∧
      (∀ x, IsRealHyperbolicMatrix (constantCoefficientScalarMatrix (coefficient x))) ∧
      ¬ ∃ flux : ℝ → ℝ → ℝ, RepresentsScalarTransportFlux coefficient flux := by
  refine ⟨fun x => 1 + x ^ 2, by fun_prop, ?_, ?_, ?_⟩
  · intro x
    positivity
  · intro x
    exact scalarEquation_isHyperbolic (1 + x ^ 2)
  · rintro ⟨flux, hflux⟩
    have h := hflux.coefficient_eq 0 1
    norm_num at h


end NumStability
