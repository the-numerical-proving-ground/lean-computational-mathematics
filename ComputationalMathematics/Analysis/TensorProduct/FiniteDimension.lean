/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Dimension of a finite tensor product

The tensor-product basis is indexed by the dependent product of the factor
basis indices. The finite-dimension and cardinality formulas include zero
factors and the empty index family.
-/

set_option autoImplicit false

namespace NumStability

variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι]
  (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module 𝕜 (V i)]
  [∀ i, FiniteDimensional 𝕜 (V i)]

/-- A finite tensor product of finite-dimensional spaces is finite-dimensional. -/
theorem finiteDimensional_piTensorProduct : FiniteDimensional 𝕜 (PiTensorProduct 𝕜 V) := by
  classical
  exact (Basis.piTensorProduct (fun i => Module.finBasis 𝕜 (V i))).finiteDimensional_of_finite

/-- The dimension of the indexed tensor product is the product of the factor dimensions. -/
theorem finrank_piTensorProduct :
    Module.finrank 𝕜 (PiTensorProduct 𝕜 V) = ∏ i, Module.finrank 𝕜 (V i) := by
  classical
  simpa only [Fintype.card_pi, Fintype.card_fin] using
    Module.finrank_eq_card_basis (Basis.piTensorProduct (fun i => Module.finBasis 𝕜 (V i)))

end NumStability
