/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NNNorm

/-! # Operator Norm Unit Sphere specification -/

set_option autoImplicit false

universe u

noncomputable section

namespace NumStability.OperatorTheory.Specifications

/-- Operator norm determined by images of unit vectors. -/
def operatorNormUnitSphere : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] (A : H →ₗ[ℂ] H),
    (0 < Module.finrank ℂ H →
      IsLUB {r : ℝ | ∃ x : H, ‖x‖ = 1 ∧ r = ‖A x‖} ‖A.toContinuousLinearMap‖) ∧
    (Module.finrank ℂ H = 0 →
      ‖A.toContinuousLinearMap‖ = 0 ∧ {x : H | ‖x‖ = 1} = ∅)

/-- Norm as a supremum of absolute pairings over two unit vectors. -/
def operatorNormBilinearUnitSphere : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] (A : H →ₗ[ℂ] H),
    (0 < Module.finrank ℂ H →
      IsLUB {r : ℝ | ∃ x y : H, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ r = ‖inner ℂ y (A x)‖}
        ‖A.toContinuousLinearMap‖) ∧
    (Module.finrank ℂ H = 0 →
      ‖A.toContinuousLinearMap‖ = 0 ∧ {p : H × H | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1} = ∅)

end NumStability.OperatorTheory.Specifications
