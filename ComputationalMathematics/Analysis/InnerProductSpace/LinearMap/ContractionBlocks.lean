/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.ContractionForm
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Positivity of identity-diagonal contraction blocks

The prescribed block `((I,A*),(A,I))` on the Hilbert L2 sum is symmetric. Its
quadratic form is the one in the operator-norm criterion `ContractionForm`,
which supplies the equivalence with the nonstrict contraction bound.
-/

set_option autoImplicit false

namespace NumStability

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- A bounded operator is contractive exactly when its actual identity-diagonal
L2 block is positive semidefinite, including when either space is zero. -/
theorem opNorm_le_one_iff_block_isPositive (A : E →L[𝕜] F) :
    let L := WithLp.linearEquiv 2 𝕜 (E × F)
    let B := L.symm.toLinearMap.comp
      ((((LinearMap.id : E →ₗ[𝕜] E).coprod A.adjoint.toLinearMap).prod
        (A.toLinearMap.coprod (LinearMap.id : F →ₗ[𝕜] F))).comp L.toLinearMap)
    ‖A‖ ≤ 1 ↔ B.IsPositive := by
  let L := WithLp.linearEquiv 2 𝕜 (E × F)
  let B := L.symm.toLinearMap.comp
    ((((LinearMap.id : E →ₗ[𝕜] E).coprod A.adjoint.toLinearMap).prod
      (A.toLinearMap.coprod (LinearMap.id : F →ₗ[𝕜] F))).comp L.toLinearMap)
  change ‖A‖ ≤ 1 ↔ B.IsPositive
  have hB (p : WithLp 2 (E × F)) :
      B p = WithLp.toLp 2 (p.fst + A.adjoint p.snd, A p.fst + p.snd) := rfl
  have hsymm : B.IsSymmetric := by
    intro p q
    simp [hB, WithLp.prod_inner_apply, inner_add_left, inner_add_right,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    abel
  have hform (p : WithLp 2 (E × F)) :
      RCLike.re (inner 𝕜 (B p) p) = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 +
        2 * RCLike.re (inner 𝕜 p.snd (A p.fst)) := by
    rw [hB, WithLp.prod_inner_apply]
    change RCLike.re (inner 𝕜 (p.fst + A.adjoint p.snd) p.fst +
      inner 𝕜 (A p.fst + p.snd) p.snd) = _
    simp only [inner_add_left, map_add, ContinuousLinearMap.adjoint_inner_left]
    rw [← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner, inner_re_symm (A p.fst) p.snd]
    ring
  rw [opNorm_le_one_iff_block_form_nonneg]
  constructor
  · intro h
    refine ⟨hsymm, ?_⟩
    intro p
    rw [hform]
    have hh := h p.snd p.fst
    linarith
  · intro h x y
    have hp := h.2 (WithLp.toLp 2 (y, x))
    simpa only [hform, WithLp.toLp_fst, WithLp.toLp_snd,
      add_comm (‖y‖ ^ 2) (‖x‖ ^ 2)] using hp

end NumStability
