/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Operator classes on Hilbert tensor products

Reusable binary tensor-product laws for finite-dimensional inner-product
spaces. The underlying quotient, definite product inner product, and adjoint
are the existing Mathlib constructions. No positive dimension is required for
the forward laws. The scalar-identity formula also supports explicit examples.
-/

set_option autoImplicit false
noncomputable section
open scoped TensorProduct

namespace NumStability

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

set_option backward.isDefEq.respectTransparency false in
/-- Tensor products preserve Hermitian endomorphisms. -/
theorem tensorProduct_map_adjoint_eq_self (A : E →ₗ[𝕜] E) (B : F →ₗ[𝕜] F)
    (hA : LinearMap.adjoint A = A) (hB : LinearMap.adjoint B = B) :
    LinearMap.adjoint (TensorProduct.map A B) = TensorProduct.map A B := by
  rw [TensorProduct.adjoint_map, hA, hB]

set_option backward.isDefEq.respectTransparency false in
/-- Tensor products preserve both unitary equations, including on zero spaces. -/
theorem tensorProduct_map_unitary (A : E →ₗ[𝕜] E) (B : F →ₗ[𝕜] F)
    (hA : A.comp (LinearMap.adjoint A) = LinearMap.id ∧
      (LinearMap.adjoint A).comp A = LinearMap.id)
    (hB : B.comp (LinearMap.adjoint B) = LinearMap.id ∧
      (LinearMap.adjoint B).comp B = LinearMap.id) :
    (TensorProduct.map A B).comp (LinearMap.adjoint (TensorProduct.map A B)) = LinearMap.id ∧
    (LinearMap.adjoint (TensorProduct.map A B)).comp (TensorProduct.map A B) = LinearMap.id := by
  simp only [TensorProduct.adjoint_map, ← TensorProduct.map_comp, hA.1, hA.2, hB.1, hB.2,
    TensorProduct.map_id, and_self]

set_option backward.isDefEq.respectTransparency false in
/-- Tensor products preserve normality without nonzero-factor assumptions. -/
theorem tensorProduct_map_normal (A : E →ₗ[𝕜] E) (B : F →ₗ[𝕜] F)
    (hA : A.comp (LinearMap.adjoint A) = (LinearMap.adjoint A).comp A)
    (hB : B.comp (LinearMap.adjoint B) = (LinearMap.adjoint B).comp B) :
    (TensorProduct.map A B).comp (LinearMap.adjoint (TensorProduct.map A B)) =
      (LinearMap.adjoint (TensorProduct.map A B)).comp (TensorProduct.map A B) := by
  simp only [TensorProduct.adjoint_map, ← TensorProduct.map_comp, hA, hB]

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
/-- Scalar multiples of the identity act by the product scalar on the tensor product. -/
theorem tensorProduct_map_smul_id (a b : 𝕜) :
    TensorProduct.map (a • (LinearMap.id : E →ₗ[𝕜] E))
        (b • (LinearMap.id : F →ₗ[𝕜] F)) =
      (a * b) • (LinearMap.id : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F) := by
  rw [TensorProduct.map_smul_left, TensorProduct.map_smul_right,
    TensorProduct.map_id, smul_smul]

end NumStability
