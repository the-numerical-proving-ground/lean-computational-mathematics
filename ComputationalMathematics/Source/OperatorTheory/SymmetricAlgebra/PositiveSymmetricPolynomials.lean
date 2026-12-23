/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SymmetricAlgebra.PositiveSymmetricPolynomialsSpec

/-! # Positive Symmetric Polynomials -/

set_option autoImplicit false
namespace NumStability.OperatorTheory

theorem positiveSymmetricPolynomialsDefinition : Specifications.positiveSymmetricPolynomialsDefinition := by
  intro R _ _ n _ α hcomm k hk
  exact ⟨rfl,rfl⟩

end NumStability.OperatorTheory
