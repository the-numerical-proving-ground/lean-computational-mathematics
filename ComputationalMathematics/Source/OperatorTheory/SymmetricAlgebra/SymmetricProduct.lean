/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SymmetricAlgebra.SymmetricProductSpec

/-! # Symmetric Product -/

set_option autoImplicit false
universe u
namespace NumStability.OperatorTheory

theorem symmetricProductDefinition : Specifications.symmetricProductDefinition.{u} := by
  intro H _ _ _ k hk
  exact ⟨fun _ => rfl, rfl⟩

end NumStability.OperatorTheory
