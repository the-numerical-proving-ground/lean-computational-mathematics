/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Operator representation of sesquilinear functionals

Every algebraic functional conjugate-linear in its first variable and linear
in its second variable on two finite-dimensional inner-product spaces has one
unique representing linear operator from the second space to the first.
The proof uses the existing Fréchet–Riesz equivalence and adjoint, deriving
completeness from finite dimension. The spaces may differ or be zero.
-/

set_option autoImplicit false
noncomputable section

namespace NumStability

/-- A sesquilinear functional is represented by a unique operator, chosen before
either evaluation vector. The inner product is on the first-variable space. -/
theorem existsUnique_sesquilinear_operator
    {𝕜 H K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [FiniteDimensional 𝕜 K]
    (B : K →ₗ⋆[𝕜] (H →ₗ[𝕜] 𝕜)) :
    ∃! A : H →ₗ[𝕜] K, ∀ (u : K) (v : H), B u v = inner 𝕜 u (A v) := by
  let : CompleteSpace H := FiniteDimensional.completeSpace 𝕜 H
  let C : K →ₗ⋆[𝕜] StrongDual 𝕜 H :=
    (LinearMap.toContinuousLinearMap : (H →ₗ[𝕜] 𝕜) ≃ₗ[𝕜] StrongDual 𝕜 H).toLinearMap.comp B
  let D : K →ₗ[𝕜] H :=
    (InnerProductSpace.toDual 𝕜 H).symm.toLinearEquiv.toLinearMap.comp C
  have hD (u : K) (v : H) : inner 𝕜 (D u) v = B u v :=
    InnerProductSpace.toDual_symm_apply
  refine ⟨LinearMap.adjoint D, ?_, ?_⟩
  · intro u v
    rw [LinearMap.adjoint_inner_right, hD]
  · intro A hA
    apply LinearMap.ext
    intro v
    apply ext_inner_left 𝕜
    intro u
    rw [← hA, LinearMap.adjoint_inner_right, hD]

end NumStability
