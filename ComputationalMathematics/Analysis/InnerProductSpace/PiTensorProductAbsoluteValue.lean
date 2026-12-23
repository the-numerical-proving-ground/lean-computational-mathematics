/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.CoreOperatorEquations
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProductDependentSingularValues
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProductOperators
import ComputationalMathematics.Analysis.InnerProductSpace.TensorEigenvectors
import Mathlib.Basic.Complex.BigOperators

/-!
# Absolute values and eigenvalue products on indexed Hilbert tensors

The tensor of the positive absolute value is the unique positive square root
of the full tensor Gram operator. Thus absolute value commutes with the actual
indexed tensor map. Eigenvalue multiplication then gives products of singular
values as eigenvalues of that absolute value, including zero values.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace NumStability.FiniteCoreOperators
variable {H : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
variable {ι : Type*} [Fintype ι]

set_option backward.isDefEq.respectTransparency false in
/-- Absolute value commutes with the full repeated-factor tensor operator. -/
theorem tensorAbsoluteValue_power (c : InnerProductSpace.Core ℂ H) (A : H →ₗ[ℂ] H) :
    tensorAbsoluteValue c (PiTensorProduct.map (fun _ : ι => A)) =
      PiTensorProduct.map (fun _ : ι => absoluteValue c A) := by
  let := c.toNormedAddCommGroup
  let := innerProductSpace c
  let : NormedSpace ℂ H := (innerProductSpace c).toNormedSpace
  let := PiTensorProduct.productNormedAddCommGroup (M := fun _ : ι => H)
  let := PiTensorProduct.productSeminormedAddCommGroup (M := fun _ : ι => H)
  let := PiTensorProduct.productInnerProductSpace (M := fun _ : ι => H)
  let := PiTensorProduct.productNormedSpace (M := fun _ : ι => H)
  let := tensorFiniteDimensional (H := H) (ι := ι)
  rw [tensorAbsoluteValue_eq_linearMapAbs, PiTensorProduct.linearMapAbs_map,
    absoluteValue_eq_linearMapAbs]

set_option backward.isDefEq.respectTransparency false in
/-- Membership of products of eigenvalues of the actual intrinsic absolute value. -/
theorem tensorAbsoluteValue_hasEigenvalue (c : InnerProductSpace.Core ℂ H)
    (A : H →ₗ[ℂ] H) (α : ι → ℂ)
    (hα : ∀ i, Module.End.HasEigenvalue (absoluteValue c A) (α i)) :
    Module.End.HasEigenvalue (tensorAbsoluteValue c (PiTensorProduct.map (fun _ : ι => A)))
      (∏ i, α i) := by
  classical
  let := c.toNormedAddCommGroup
  let := innerProductSpace c
  let : NormedSpace ℂ H := (innerProductSpace c).toNormedSpace
  choose u hu using fun i => (hα i).exists_hasEigenvector
  rw [tensorAbsoluteValue_power]
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (piTensorProduct_hasEigenvector (fun _ : ι => absoluteValue c A) α u hu)
/-- Real singular-value selections give real products, with repetitions and zeros allowed. -/
theorem tensorAbsoluteValue_hasEigenvalue_real (c : InnerProductSpace.Core ℂ H)
    (A : H →ₗ[ℂ] H) (σ : ι → ℝ)
    (hσ : ∀ i, Module.End.HasEigenvalue (absoluteValue c A) (σ i : ℂ)) :
    Module.End.HasEigenvalue (tensorAbsoluteValue c (PiTensorProduct.map (fun _ : ι => A)))
      ((∏ i, σ i : ℝ) : ℂ) := by
  simpa only [Complex.ofReal_prod] using
    tensorAbsoluteValue_hasEigenvalue c A (fun i => (σ i : ℂ)) hσ
end NumStability.FiniteCoreOperators
