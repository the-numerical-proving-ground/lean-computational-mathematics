/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.TraceCoordinates
import ComputationalMathematics.Analysis.InnerProductSpace.TensorOperatorClasses
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Normality of nonzero tensor factors

Normality of the actual product Hilbert tensor operator is equivalent to
normality of both nonzero factors. The converse contracts the tensor equality
against an orthonormal basis and uses the equal, nonzero traces of the two Gram
operators. Thus scalar proportionality is eliminated without choosing a tensor
factorization or assuming a class law for the factors.
-/

set_option autoImplicit false
noncomputable section
open scoped TensorProduct BigOperators

namespace NumStability

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

private theorem trace_adjoint_comp_self_ne_zero (A : E →ₗ[𝕜] E) (hA : A ≠ 0) :
    LinearMap.trace 𝕜 E ((LinearMap.adjoint A).comp A) ≠ 0 := by
  classical
  let e := stdOrthonormalBasis 𝕜 E
  intro h
  have hh := congrArg RCLike.re h
  rw [trace_adjoint_comp_self_eq_sum_norm_sq A e] at hh
  have hs : ∑ i, ‖A (e i)‖ ^ 2 = 0 := by
    simpa only [map_sum, RCLike.ofReal_re, map_zero] using hh
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖A (e i)‖)).mp hs
  apply hA
  apply e.toBasis.ext
  intro i
  simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp (hz i (Finset.mem_univ i)))

omit [FiniteDimensional 𝕜 E] in
private theorem eq_of_tensorProduct_map_eq_of_trace
    (A C : E →ₗ[𝕜] E) (B D : F →ₗ[𝕜] F)
    (h : TensorProduct.map A B = TensorProduct.map C D)
    (ht : LinearMap.trace 𝕜 F B = LinearMap.trace 𝕜 F D)
    (hne : LinearMap.trace 𝕜 F B ≠ 0) : A = C := by
  classical
  let e := stdOrthonormalBasis 𝕜 F
  apply LinearMap.ext
  intro x
  apply ext_inner_left 𝕜
  intro y
  have hi (i) : inner 𝕜 y (A x) * inner 𝕜 (e i) (B (e i)) =
      inner 𝕜 y (C x) * inner 𝕜 (e i) (D (e i)) := by
    have hh := congrArg (fun T : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F =>
      inner 𝕜 (y ⊗ₜ[𝕜] e i) (T (x ⊗ₜ[𝕜] e i))) h
    simpa only [TensorProduct.map_tmul, TensorProduct.inner_tmul] using hh
  have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => hi i)
  simp only [← Finset.mul_sum, ← LinearMap.trace_eq_sum_inner] at hs
  rw [← ht] at hs
  exact mul_right_cancel₀ hne hs

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero tensor product is normal exactly when both its factors are normal.
Only the factors, rather than the tensor product, are assumed nonzero. -/
theorem tensorProduct_map_normal_iff (A : E →ₗ[𝕜] E) (B : F →ₗ[𝕜] F)
    (hA : A ≠ 0) (hB : B ≠ 0) :
    ((TensorProduct.map A B).comp (LinearMap.adjoint (TensorProduct.map A B)) =
        (LinearMap.adjoint (TensorProduct.map A B)).comp (TensorProduct.map A B)) ↔
      (A.comp (LinearMap.adjoint A) = (LinearMap.adjoint A).comp A) ∧
      (B.comp (LinearMap.adjoint B) = (LinearMap.adjoint B).comp B) := by
  constructor
  · intro h
    have ht : TensorProduct.map (A.comp (LinearMap.adjoint A)) (B.comp (LinearMap.adjoint B)) =
        TensorProduct.map ((LinearMap.adjoint A).comp A) ((LinearMap.adjoint B).comp B) := by
      simpa only [TensorProduct.adjoint_map, ← TensorProduct.map_comp] using h
    have hswap : TensorProduct.map (B.comp (LinearMap.adjoint B)) (A.comp (LinearMap.adjoint A)) =
        TensorProduct.map ((LinearMap.adjoint B).comp B) ((LinearMap.adjoint A).comp A) := by
      apply TensorProduct.ext'
      intro y x
      have hh := LinearMap.congr_fun ht (x ⊗ₜ[𝕜] y)
      simpa using congrArg (TensorProduct.comm 𝕜 E F) hh
    have tA := LinearMap.trace_comp_comm' A (LinearMap.adjoint A)
    have tB := LinearMap.trace_comp_comm' B (LinearMap.adjoint B)
    constructor
    · exact eq_of_tensorProduct_map_eq_of_trace _ _ _ _ ht tB.symm
        (tB ▸ trace_adjoint_comp_self_ne_zero B hB)
    · exact eq_of_tensorProduct_map_eq_of_trace _ _ _ _ hswap tA.symm
        (tA ▸ trace_adjoint_comp_self_ne_zero A hA)
  · rintro ⟨hA, hB⟩
    exact tensorProduct_map_normal A B hA hB

end NumStability
