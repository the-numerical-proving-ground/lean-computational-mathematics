/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProductCore

/-!
# Operators on subspaces of the product Hilbert tensor space

Each subspace of the actual finite tensor quotient inherits its prescribed product inner product and induced norm. Its canonical adjoint is the ordinary Hilbert adjoint in that inherited structure. Positive semidefiniteness is equivalently the Hermitian product-pairing identity and nonnegative quadratic form on every vector of the subspace.
-/

set_option autoImplicit false
noncomputable section
namespace PiTensorProduct
variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

set_option backward.isDefEq.respectTransparency false in
/-- The actual Hilbert adjoint on a tensor subspace with its inherited product structure. -/
def subspaceAdjoint (S : Submodule ℂ (PiTensorProduct ℂ (fun _ : ι => H)))
    (T : S →ₗ[ℂ] S) : S →ₗ[ℂ] S :=
  letI := productNormedAddCommGroup (M := fun _ : ι => H)
  letI := productSeminormedAddCommGroup (M := fun _ : ι => H)
  letI := productInnerProductSpace (M := fun _ : ι => H)
  letI := productNormedSpace (M := fun _ : ι => H)
  letI := NumStability.FiniteCoreOperators.tensorFiniteDimensional (H := H) (ι := ι)
  LinearMap.adjoint T

/-- Positive semidefiniteness for the actual inherited product pairing on every subspace vector. -/
def subspaceIsPositive (S : Submodule ℂ (PiTensorProduct ℂ (fun _ : ι => H)))
    (T : S →ₗ[ℂ] S) : Prop :=
  (∀ x y : S, productInner (T x : PiTensorProduct ℂ (fun _ : ι => H)) y =
    productInner (x : PiTensorProduct ℂ (fun _ : ι => H)) (T y)) ∧
  ∀ x : S, 0 ≤ Complex.re (productInner (T x : PiTensorProduct ℂ (fun _ : ι => H)) x)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical adjoint is characterized by the full inherited product-pairing identity. -/
theorem eq_subspaceAdjoint_iff (S : Submodule ℂ (PiTensorProduct ℂ (fun _ : ι => H)))
    (U T : S →ₗ[ℂ] S) : U = subspaceAdjoint S T ↔
    ∀ x y : S, productInner (U x : PiTensorProduct ℂ (fun _ : ι => H)) y =
      productInner (x : PiTensorProduct ℂ (fun _ : ι => H)) (T y) := by
  let := productNormedAddCommGroup (M := fun _ : ι => H)
  let := productSeminormedAddCommGroup (M := fun _ : ι => H)
  let := productInnerProductSpace (M := fun _ : ι => H)
  let := productNormedSpace (M := fun _ : ι => H)
  let := NumStability.FiniteCoreOperators.tensorFiniteDimensional (H := H) (ι := ι)
  exact LinearMap.eq_adjoint_iff U T

/-- The actual canonical adjoint satisfies the pairing identity on all subtype vectors. -/
theorem subspaceAdjoint_inner (S : Submodule ℂ (PiTensorProduct ℂ (fun _ : ι => H)))
    (T : S →ₗ[ℂ] S) (x y : S) :
    productInner (subspaceAdjoint S T x : PiTensorProduct ℂ (fun _ : ι => H)) y =
      productInner (x : PiTensorProduct ℂ (fun _ : ι => H)) (T y) :=
  (eq_subspaceAdjoint_iff S _ T).mp rfl x y

set_option backward.isDefEq.respectTransparency false in
/-- The pairing predicate is exactly ordinary positivity in the inherited Hilbert structure. -/
theorem subspaceIsPositive_iff (S : Submodule ℂ (PiTensorProduct ℂ (fun _ : ι => H)))
    (T : S →ₗ[ℂ] S) :
    letI := productNormedAddCommGroup (M := fun _ : ι => H)
    letI := productSeminormedAddCommGroup (M := fun _ : ι => H)
    letI := productInnerProductSpace (M := fun _ : ι => H)
    letI := productNormedSpace (M := fun _ : ι => H)
    subspaceIsPositive S T ↔ T.IsPositive := Iff.rfl

set_option backward.isDefEq.respectTransparency false in
/-- The named adjoint is exactly the ordinary adjoint in the fixed inherited structure. -/
theorem subspaceAdjoint_eq_adjoint (S : Submodule ℂ (PiTensorProduct ℂ (fun _ : ι => H)))
    (T : S →ₗ[ℂ] S) :
    letI := productNormedAddCommGroup (M := fun _ : ι => H)
    letI := productSeminormedAddCommGroup (M := fun _ : ι => H)
    letI := productInnerProductSpace (M := fun _ : ι => H)
    letI := productNormedSpace (M := fun _ : ι => H)
    letI := NumStability.FiniteCoreOperators.tensorFiniteDimensional (H := H) (ι := ι)
    subspaceAdjoint S T = LinearMap.adjoint T := rfl

end PiTensorProduct
