/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.PositiveSquareRoot
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProduct

/-!
# Operators on finite products of different Hilbert spaces

The adjoint of the factorwise map on the actual indexed tensor quotient acts
factorwise. This identity transfers the four operator-class implications to
the full product Hilbert space.
-/

set_option autoImplicit false
noncomputable section

namespace PiTensorProduct

variable {ι : Type*} [Fintype ι] {M : ι → Type*}
  [∀ i, NormedAddCommGroup (M i)] [∀ i, InnerProductSpace ℂ (M i)]
  [∀ i, FiniteDimensional ℂ (M i)]

/-- The indexed product of finite-dimensional Hilbert spaces is finite-dimensional. -/
theorem productFiniteDimensional : FiniteDimensional ℂ (PiTensorProduct ℂ M) :=
  (Basis.piTensorProduct (fun i => Module.finBasis ℂ (M i))).finiteDimensional_of_finite

/-- Additive group with the norm induced by the tensor product pairing. -/
local instance dependentOperatorNormedAddCommGroup : NormedAddCommGroup (PiTensorProduct ℂ M) := productNormedAddCommGroup
/-- Seminormed group underlying the product norm on the tensor space. -/
local instance dependentOperatorSeminormedAddCommGroup : SeminormedAddCommGroup (PiTensorProduct ℂ M) := productSeminormedAddCommGroup
/-- Inner product on tensors obtained by multiplying the factor inner products. -/
local instance dependentOperatorInnerProductSpace : InnerProductSpace ℂ (PiTensorProduct ℂ M) := productInnerProductSpace
/-- Scalar norm compatibility for the tensor product norm. -/
local instance dependentOperatorNormedSpace : NormedSpace ℂ (PiTensorProduct ℂ M) := productNormedSpace
local instance dependentOperatorFiniteDimensional : FiniteDimensional ℂ (PiTensorProduct ℂ M) := productFiniteDimensional

set_option backward.isDefEq.respectTransparency false in
/-- Adjoint commutes with the indexed map for a family of different factor spaces. -/
theorem adjoint_map (A : ∀ i, M i →ₗ[ℂ] M i) :
    LinearMap.adjoint (map A) = map (fun i => LinearMap.adjoint (A i)) := by
  let b := Basis.piTensorProduct (fun i => Module.finBasis ℂ (M i))
  symm
  apply (LinearMap.eq_adjoint_iff_basis b b _ _).mpr
  intro p q
  simp only [b, Basis.piTensorProduct_apply, map_tprod, inner_tprod,
    LinearMap.adjoint_inner_left]

set_option backward.isDefEq.respectTransparency false in
/-- Positivity is inherited on the whole tensor quotient through a factorwise Gram map. -/
theorem isPositive_map (A : ∀ i, M i →ₗ[ℂ] M i)
    (hA : ∀ i, (A i).IsPositive) : (map A).IsPositive := by
  choose R hR hRR using fun i => (NumStability.existsUnique_positiveSquareRoot (A i) (hA i)).exists
  have hGram : (LinearMap.adjoint (map R)).comp (map R) = map A := by
    rw [adjoint_map, ← map_comp]
    congr 1
    funext i
    rw [(hR i).adjoint_eq, hRR i]
  rw [← hGram]
  exact LinearMap.isPositive_adjoint_comp_self _

set_option backward.isDefEq.respectTransparency false in
/-- Factorwise maps preserve Hermitian, unitary, normal and positive operators separately. -/
theorem map_operatorClasses (A : ∀ i, M i →ₗ[ℂ] M i) :
    let T := map A
    ((∀ i, LinearMap.adjoint (A i) = A i) → LinearMap.adjoint T = T) ∧
    ((∀ i, (A i).comp (LinearMap.adjoint (A i)) = LinearMap.id ∧
        (LinearMap.adjoint (A i)).comp (A i) = LinearMap.id) →
      T.comp (LinearMap.adjoint T) = LinearMap.id ∧ (LinearMap.adjoint T).comp T = LinearMap.id) ∧
    ((∀ i, (A i).comp (LinearMap.adjoint (A i)) = (LinearMap.adjoint (A i)).comp (A i)) →
      T.comp (LinearMap.adjoint T) = (LinearMap.adjoint T).comp T) ∧
    ((∀ i, (A i).IsPositive) → T.IsPositive) := by
  dsimp only
  refine ⟨?_, ?_, ?_, isPositive_map A⟩
  · intro hA
    rw [adjoint_map]
    exact congrArg map (funext hA)
  · intro hA
    rw [adjoint_map, ← map_comp, ← map_comp]
    refine ⟨?_, ?_⟩
    · rw [show (fun i => (A i).comp (LinearMap.adjoint (A i))) = fun i => LinearMap.id from
        funext (fun i => (hA i).1), map_id]
    · rw [show (fun i => (LinearMap.adjoint (A i)).comp (A i)) = fun i => LinearMap.id from
        funext (fun i => (hA i).2), map_id]
  · intro hA
    rw [adjoint_map, ← map_comp, ← map_comp]
    exact congrArg map (funext hA)

end PiTensorProduct
