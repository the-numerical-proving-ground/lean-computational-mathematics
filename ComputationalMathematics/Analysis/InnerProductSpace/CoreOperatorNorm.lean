/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProductCore
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Operator norms for prescribed definite cores

The actual continuous-linear-map norm uses the Hilbert structure induced by
the specified definite core. On the indexed tensor quotient the same operation
uses its fixed product core, so the norm controls the operator on the entire
product Hilbert space, including zero-dimensional spaces.
-/

set_option autoImplicit false
noncomputable section
namespace NumStability.FiniteCoreOperators
variable {H : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]

set_option backward.isDefEq.respectTransparency false in
/-- The actual induced Hilbert operator norm for the specified core. -/
def opNorm (c : InnerProductSpace.Core ℂ H) (A : H →ₗ[ℂ] H) : ℝ :=
  letI := c.toNormedAddCommGroup
  letI := innerProductSpace c
  letI : NormedSpace ℂ H := (innerProductSpace c).toNormedSpace
  ‖A.toContinuousLinearMap‖

/-- The actual operator norm on the fixed indexed product Hilbert space. -/
def tensorOpNorm {ι : Type*} [Fintype ι] (c : InnerProductSpace.Core ℂ H)
    (A : PiTensorProduct ℂ (fun _ : ι => H) →ₗ[ℂ] PiTensorProduct ℂ (fun _ : ι => H)) : ℝ :=
  letI := tensorFiniteDimensional (H := H) (ι := ι)
  opNorm (tensorCore c) A

set_option backward.isDefEq.respectTransparency false in
/-- The actual operator norm is nonnegative. -/
theorem opNorm_nonneg (c : InnerProductSpace.Core ℂ H) (A : H →ₗ[ℂ] H) :
    0 ≤ opNorm c A := by
  let := c.toNormedAddCommGroup
  let := innerProductSpace c
  let : NormedSpace ℂ H := (innerProductSpace c).toNormedSpace
  exact norm_nonneg A.toContinuousLinearMap

set_option backward.isDefEq.respectTransparency false in
/-- The actual operator norm bounds the action on every vector. -/
theorem opNorm_apply_le (c : InnerProductSpace.Core ℂ H) (A : H →ₗ[ℂ] H) (x : H) :
    c.toNormedAddCommGroup.norm (A x) ≤ opNorm c A * c.toNormedAddCommGroup.norm x := by
  let := c.toNormedAddCommGroup
  let := innerProductSpace c
  let : NormedSpace ℂ H := (innerProductSpace c).toNormedSpace
  exact A.toContinuousLinearMap.le_opNorm x

set_option backward.isDefEq.respectTransparency false in
/-- Every nonnegative uniform bound controls the actual operator norm. -/
theorem opNorm_le_bound (c : InnerProductSpace.Core ℂ H) (A : H →ₗ[ℂ] H)
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x, c.toNormedAddCommGroup.norm (A x) ≤ C * c.toNormedAddCommGroup.norm x) :
    opNorm c A ≤ C := by
  let := c.toNormedAddCommGroup
  let := innerProductSpace c
  let : NormedSpace ℂ H := (innerProductSpace c).toNormedSpace
  exact A.toContinuousLinearMap.opNorm_le_bound hC h

set_option backward.isDefEq.respectTransparency false in
/-- The Gram operator norm is the square of the original operator norm. -/
theorem opNorm_gram (c : InnerProductSpace.Core ℂ H) (A : H →ₗ[ℂ] H) :
    opNorm c ((adjoint c A).comp A) = opNorm c A ^ 2 := by
  let := c.toNormedAddCommGroup
  let := innerProductSpace c
  let : NormedSpace ℂ H := (innerProductSpace c).toNormedSpace
  let := FiniteDimensional.completeSpace ℂ H
  change ‖A.toContinuousLinearMap.adjoint.comp A.toContinuousLinearMap‖ = _
  rw [ContinuousLinearMap.norm_adjoint_comp_self]
  simp only [opNorm, pow_two]
end NumStability.FiniteCoreOperators
