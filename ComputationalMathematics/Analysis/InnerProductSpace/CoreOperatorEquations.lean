/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.CoreAbsoluteValue

/-!
# Core and ordinary Hilbert operator equations

Extracting the definite core of a finite-dimensional inner-product space
preserves its norm, adjoint, positive operators and intrinsic absolute value.
Conversely the named core constructions produce complete Hilbert structures
with exactly the prescribed inner product and its induced norm.
-/

set_option autoImplicit false
noncomputable section
namespace NumStability.FiniteCoreOperators

section Core
variable {H : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]

set_option backward.isDefEq.respectTransparency false in
/-- The actual core adjoint satisfies the all-vector Hilbert adjoint relation. -/
theorem adjoint_inner (c : InnerProductSpace.Core ℂ H) (A : H →ₗ[ℂ] H) (x y : H) :
    c.inner (adjoint c A x) y = c.inner x (A y) := by
  let := c.toNormedAddCommGroup
  let := innerProductSpace c
  exact LinearMap.adjoint_inner_left A y x

set_option backward.isDefEq.respectTransparency false in
/-- The core-induced Hilbert structure is complete and preserves its exact inner and norm. -/
theorem complete_inner_norm (c : InnerProductSpace.Core ℂ H) :
    letI := c.toNormedAddCommGroup
    letI := innerProductSpace c
    letI : NormedSpace ℂ H := (innerProductSpace c).toNormedSpace
    CompleteSpace H ∧ (∀ x y : H, inner ℂ x y = c.inner x y) ∧
      (∀ x : H, ‖x‖ = Real.sqrt (Complex.re (c.inner x x))) := by
  let := c.toNormedAddCommGroup
  let := innerProductSpace c
  let : NormedSpace ℂ H := (innerProductSpace c).toNormedSpace
  exact ⟨FiniteDimensional.completeSpace ℂ H, fun _ _ => rfl, fun _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The canonical positive Gram root is the existing intrinsic absolute value. -/
theorem absoluteValue_eq_linearMapAbs (c : InnerProductSpace.Core ℂ H) (A : H →ₗ[ℂ] H) :
    letI := c.toNormedAddCommGroup
    letI := innerProductSpace c
    absoluteValue c A = linearMapAbs A := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The tensor absolute value is the intrinsic one in the existing fixed product Hilbert structure. -/
theorem tensorAbsoluteValue_eq_linearMapAbs {ι : Type*} [Fintype ι]
    (c : InnerProductSpace.Core ℂ H)
    (A : PiTensorProduct ℂ (fun _ : ι => H) →ₗ[ℂ] PiTensorProduct ℂ (fun _ : ι => H)) :
    letI := c.toNormedAddCommGroup
    letI := innerProductSpace c
    letI : NormedSpace ℂ H := (innerProductSpace c).toNormedSpace
    letI := PiTensorProduct.productNormedAddCommGroup (M := fun _ : ι => H)
    letI := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : ι => H)
    letI := PiTensorProduct.productInnerProductSpace (M := fun _ : ι => H)
    letI := PiTensorProduct.productNormedSpace (M := fun _ : ι => H)
    letI := tensorFiniteDimensional (H := H) (ι := ι)
    tensorAbsoluteValue c A = linearMapAbs A := by
  let := tensorFiniteDimensional (H := H) (ι := ι)
  dsimp only [tensorAbsoluteValue]
  rw [tensorCore_eq_productInnerCore]
  exact absoluteValue_eq_linearMapAbs _ A
end Core

section Ordinary
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Reconstructing the extracted core preserves the original ordinary norm. -/
theorem norm_toCore (x : H) :
    (InnerProductSpace.toCore : InnerProductSpace.Core ℂ H).toNormedAddCommGroup.norm x = ‖x‖ := by
  change Real.sqrt (Complex.re (inner ℂ x x)) = ‖x‖
  exact (norm_eq_sqrt_re_inner (𝕜 := ℂ) x).symm

/-- Core positivity is the original ordinary positive-semidefinite predicate. -/
theorem isPositive_toCore (A : H →ₗ[ℂ] H) :
    isPositive (InnerProductSpace.toCore : InnerProductSpace.Core ℂ H) A ↔ A.IsPositive := Iff.rfl

variable [FiniteDimensional ℂ H]

set_option backward.isDefEq.respectTransparency false in
/-- The reconstructed core adjoint is the original Hilbert adjoint on every vector. -/
theorem adjoint_toCore (A : H →ₗ[ℂ] H) :
    adjoint (InnerProductSpace.toCore : InnerProductSpace.Core ℂ H) A = LinearMap.adjoint A := by
  apply (LinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  exact adjoint_inner InnerProductSpace.toCore A x y

set_option backward.isDefEq.respectTransparency false in
/-- The reconstructed core absolute value is the original intrinsic positive Gram root. -/
theorem absoluteValue_toCore (A : H →ₗ[ℂ] H) :
    absoluteValue (InnerProductSpace.toCore : InnerProductSpace.Core ℂ H) A = linearMapAbs A := by
  apply linearMapAbs_unique A _
  · exact (isPositive_toCore _).mp (absoluteValue_isPositive InnerProductSpace.toCore A)
  · rw [absoluteValue_comp_self, adjoint_toCore]
end Ordinary
end NumStability.FiniteCoreOperators
