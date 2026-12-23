/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Util.TermReduce

/-! # Tensor Power Specification -/

set_option autoImplicit false
universe u
namespace NumStability.OperatorTheory.Specifications

/-- Uniqueness of the linear map with the prescribed effect on generators. -/
def uniquePowerAction {T : Type*} (P : T) (acts : T → Prop) : Prop :=
  acts P ∧ ∀ Q, acts Q → Q = P

/-- Dimension and induced operator action required on a tensor power. -/
def tensorPowerSpecification (H : Type u) [AddCommGroup H] [Module ℂ H]
    (k : ℕ) (T : Type u) [AddCommGroup T] [Module ℂ T]
    (action : (H →ₗ[ℂ] H) → Prop) : Prop :=
  FiniteDimensional ℂ T ∧ Module.finrank ℂ T = (Module.finrank ℂ H) ^ k ∧
    ∀ A : H →ₗ[ℂ] H, action A

end NumStability.OperatorTheory.Specifications
