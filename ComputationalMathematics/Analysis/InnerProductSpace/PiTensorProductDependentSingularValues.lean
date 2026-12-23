/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.AbsoluteValue
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProductDependentOperators
import ComputationalMathematics.Analysis.TensorProduct.PiEigenvectors
import Mathlib.Basic.Complex.BigOperators

/-!
# Singular values of indexed products of different Hilbert spaces

The factorwise map of the positive absolute values is the positive square
root of the tensor map's Gram operator. Taking products of eigenpairs of these
absolute values gives the corresponding singular values on the whole product.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace PiTensorProduct

open NumStability

variable {ι : Type*} [Fintype ι] {M : ι → Type*}
  [∀ i, NormedAddCommGroup (M i)] [∀ i, InnerProductSpace ℂ (M i)]
  [∀ i, FiniteDimensional ℂ (M i)]

/-- Additive group with the norm induced by the tensor product pairing. -/
local instance dependentSingularValueNormedAddCommGroup : NormedAddCommGroup (PiTensorProduct ℂ M) := productNormedAddCommGroup
/-- Seminormed group underlying the product norm on the tensor space. -/
local instance dependentSingularValueSeminormedAddCommGroup : SeminormedAddCommGroup (PiTensorProduct ℂ M) := productSeminormedAddCommGroup
/-- Inner product on tensors obtained by multiplying the factor inner products. -/
local instance dependentSingularValueInnerProductSpace : InnerProductSpace ℂ (PiTensorProduct ℂ M) := productInnerProductSpace
/-- Scalar norm compatibility for the tensor product norm. -/
local instance dependentSingularValueNormedSpace : NormedSpace ℂ (PiTensorProduct ℂ M) := productNormedSpace
local instance dependentSingularValueFiniteDimensional : FiniteDimensional ℂ (PiTensorProduct ℂ M) := productFiniteDimensional

set_option backward.isDefEq.respectTransparency false in
/-- The actual absolute value of the indexed map is the map of the factor absolute values. -/
theorem linearMapAbs_map (A : ∀ i, M i →ₗ[ℂ] M i) :
    linearMapAbs (map A) = map (fun i => linearMapAbs (A i)) := by
  symm
  apply linearMapAbs_unique _ _ (isPositive_map _ (fun i => linearMapAbs_isPositive (A i)))
  rw [adjoint_map, ← map_comp, ← map_comp]
  exact congrArg map (funext (fun i => linearMapAbs_comp_self (A i)))

set_option backward.isDefEq.respectTransparency false in
/-- The prescribed tensor of factor absolute-value eigenvectors has the product singular value. -/
theorem linearMapAbs_map_eigenpair (A : ∀ i, M i →ₗ[ℂ] M i) (σ : ι → ℝ)
    (x : ∀ i, M i) (hx : ∀ i, Module.End.HasEigenvector (linearMapAbs (A i)) (σ i : ℂ) (x i)) :
    Module.End.HasEigenvalue (linearMapAbs (map A)) ((∏ i, σ i : ℝ) : ℂ) ∧
      Module.End.HasEigenvector (linearMapAbs (map A)) ((∏ i, σ i : ℝ) : ℂ)
        (tprod ℂ x) := by
  rw [linearMapAbs_map, Complex.ofReal_prod]
  exact piTensorProduct_eigenpair (fun i => linearMapAbs (A i)) (fun i => (σ i : ℂ)) x hx

set_option backward.isDefEq.respectTransparency false in
/-- The product of arbitrary chosen factor singular values belongs to the tensor spectrum. -/
theorem linearMapAbs_map_hasEigenvalue (A : ∀ i, M i →ₗ[ℂ] M i) (σ : ι → ℝ)
    (hσ : ∀ i, Module.End.HasEigenvalue (linearMapAbs (A i)) (σ i : ℂ)) :
    Module.End.HasEigenvalue (linearMapAbs (map A)) ((∏ i, σ i : ℝ) : ℂ) := by
  choose x hx using fun i => (hσ i).exists_hasEigenvector
  exact (linearMapAbs_map_eigenpair A σ x hx).1

set_option backward.isDefEq.respectTransparency false in
/-- Every factorwise selection from the sorted singular-value tuples occurs in the product tuple. -/
theorem exists_singularValue_map_eq_prod (A : ∀ i, M i →ₗ[ℂ] M i)
    (j : ∀ i, Fin (Module.finrank ℂ (M i))) :
    ∃ l : Fin (Module.finrank ℂ (PiTensorProduct ℂ M)),
      linearMapSingularValue (map A) l = ∏ i, linearMapSingularValue (A i) (j i) := by
  let σ := fun i => linearMapSingularValue (A i) (j i)
  have hσ (i : ι) : Module.End.HasEigenvalue (linearMapAbs (A i)) (σ i : ℂ) :=
    (linearMapAbs_isPositive (A i)).isSymmetric.hasEigenvalue_eigenvalues rfl (j i)
  obtain ⟨l, hl⟩ := (linearMapAbs_isPositive (map A)).isSymmetric.exists_eigenvalues_eq rfl
    (linearMapAbs_map_hasEigenvalue A σ hσ)
  exact ⟨l, Complex.ofReal_injective hl⟩

end PiTensorProduct
