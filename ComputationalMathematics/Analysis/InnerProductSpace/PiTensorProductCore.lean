/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.FiniteCoreOperators
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProduct

/-!
# Finite tensor products from definite inner-product cores

The existing indexed tensor quotient carries the product inner core induced by
its factor core. The factor norm is reconstructed from that core, and the
existing product-inner construction fixes the norm on all tensor values.
Finite tensor bases supply the finite-dimensional structures for its operators.
-/

set_option autoImplicit false
noncomputable section
namespace NumStability.FiniteCoreOperators
variable {H : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
variable {ι : Type*} [Fintype ι]
/-- Classical equality on the slot indices of this tensor product. -/
local instance localDecidableEqPiTensorProductCore : DecidableEq ι := Classical.decEq _

/-- A finite tensor family is finite-dimensional, including zero factors. -/
theorem tensorFiniteDimensional : FiniteDimensional ℂ (PiTensorProduct ℂ (fun _ : ι => H)) :=
  (Basis.piTensorProduct (fun _ : ι => Module.finBasis ℂ H)).finiteDimensional_of_finite

set_option backward.isDefEq.respectTransparency false in
/-- The existing product scalar form, using the norm reconstructed from the factor core. -/
def tensorInner (c : InnerProductSpace.Core ℂ H)
    (x y : PiTensorProduct ℂ (fun _ : ι => H)) : ℂ :=
  letI := c.toNormedAddCommGroup
  letI := innerProductSpace c
  letI : NormedSpace ℂ H := (innerProductSpace c).toNormedSpace
  PiTensorProduct.productInner x y

set_option backward.isDefEq.respectTransparency false in
/-- The product scalar form is Hermitian. -/
theorem tensorInner_conj_symm (c : InnerProductSpace.Core ℂ H) (x y : PiTensorProduct ℂ (fun _ : ι => H)) :
    (starRingEnd ℂ) (tensorInner c y x) = tensorInner c x y := by
  let := c.toNormedAddCommGroup
  let := innerProductSpace c
  let : NormedSpace ℂ H := (innerProductSpace c).toNormedSpace
  exact (PiTensorProduct.productInnerCore (M := fun _ : ι => H)).conj_inner_symm x y

set_option backward.isDefEq.respectTransparency false in
/-- The product quadratic form is nonnegative. -/
theorem tensorInner_nonneg (c : InnerProductSpace.Core ℂ H) (x : PiTensorProduct ℂ (fun _ : ι => H)) :
    0 ≤ Complex.re (tensorInner c x x) := by
  let := c.toNormedAddCommGroup
  let := innerProductSpace c
  let : NormedSpace ℂ H := (innerProductSpace c).toNormedSpace
  exact (PiTensorProduct.productInnerCore (M := fun _ : ι => H)).re_inner_nonneg x

set_option backward.isDefEq.respectTransparency false in
/-- The product scalar form is additive in its first argument. -/
theorem tensorInner_add_left (c : InnerProductSpace.Core ℂ H) (x y z : PiTensorProduct ℂ (fun _ : ι => H)) :
    tensorInner c (x + y) z = tensorInner c x z + tensorInner c y z := by
  let := c.toNormedAddCommGroup
  let := innerProductSpace c
  let : NormedSpace ℂ H := (innerProductSpace c).toNormedSpace
  exact (PiTensorProduct.productInnerCore (M := fun _ : ι => H)).add_left x y z

set_option backward.isDefEq.respectTransparency false in
/-- The product scalar form is conjugate-linear in its first argument. -/
theorem tensorInner_smul_left (c : InnerProductSpace.Core ℂ H) (x y : PiTensorProduct ℂ (fun _ : ι => H)) (r : ℂ) :
    tensorInner c (r • x) y = (starRingEnd ℂ) r * tensorInner c x y := by
  let := c.toNormedAddCommGroup
  let := innerProductSpace c
  let : NormedSpace ℂ H := (innerProductSpace c).toNormedSpace
  exact (PiTensorProduct.productInnerCore (M := fun _ : ι => H)).smul_left x y r

set_option backward.isDefEq.respectTransparency false in
/-- The product scalar form is definite on all tensor vectors. -/
theorem tensorInner_definite (c : InnerProductSpace.Core ℂ H) (x : PiTensorProduct ℂ (fun _ : ι => H)) (hx : tensorInner c x x = 0) :
    x = 0 := by
  let := c.toNormedAddCommGroup
  let := innerProductSpace c
  let : NormedSpace ℂ H := (innerProductSpace c).toNormedSpace
  exact (PiTensorProduct.productInnerCore (M := fun _ : ι => H)).definite x hx

set_option backward.isDefEq.respectTransparency false in
/-- The fixed product inner core on the actual indexed tensor quotient. -/
@[instance_reducible] def tensorCore (c : InnerProductSpace.Core ℂ H) :
    InnerProductSpace.Core ℂ (PiTensorProduct ℂ (fun _ : ι => H)) :=
  letI := c.toNormedAddCommGroup
  letI := innerProductSpace c
  letI : NormedSpace ℂ H := (innerProductSpace c).toNormedSpace
  PiTensorProduct.productInnerCore (M := fun _ : ι => H)

set_option backward.isDefEq.respectTransparency false in
/-- The explicit factor core induces the usual product core. -/
theorem tensorCore_eq_productInnerCore (c : InnerProductSpace.Core ℂ H) :
    tensorCore (ι := ι) c =
      (letI := c.toNormedAddCommGroup
       letI := innerProductSpace c
       letI : NormedSpace ℂ H := (innerProductSpace c).toNormedSpace
       PiTensorProduct.productInnerCore (M := fun _ : ι => H)) := by
  rfl

/-- The actual tensor adjoint with the fixed product core and its induced norm. -/
def tensorAdjoint (c : InnerProductSpace.Core ℂ H)
    (A : PiTensorProduct ℂ (fun _ : ι => H) →ₗ[ℂ] PiTensorProduct ℂ (fun _ : ι => H)) :=
  letI := tensorFiniteDimensional (H := H) (ι := ι)
  adjoint (tensorCore c) A

/-- Positive semidefiniteness on the entire indexed tensor quotient. -/
def tensorIsPositive (c : InnerProductSpace.Core ℂ H)
    (A : PiTensorProduct ℂ (fun _ : ι => H) →ₗ[ℂ] PiTensorProduct ℂ (fun _ : ι => H)) : Prop :=
  letI := tensorFiniteDimensional (H := H) (ι := ι)
  isPositive (tensorCore c) A
end NumStability.FiniteCoreOperators
