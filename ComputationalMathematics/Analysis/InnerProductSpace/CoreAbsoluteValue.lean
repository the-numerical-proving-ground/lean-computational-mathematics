/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProductCore
import ComputationalMathematics.Analysis.InnerProductSpace.LinearMap.PositiveSquareRoot

/-!
# Intrinsic absolute values for definite inner-product cores

The unique positive square root of the actual Gram operator defines the
canonical absolute value. The core fixes its norm, inner product and adjoint.
The same proved construction applies on the fixed product core of the entire
indexed tensor quotient, including zero-dimensional spaces.
-/

set_option autoImplicit false
noncomputable section
namespace NumStability.FiniteCoreOperators
variable {H : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]

set_option backward.isDefEq.respectTransparency false in
/-- The actual core Gram operator has exactly one positive square root. -/
theorem existsUnique_absoluteValue (c : InnerProductSpace.Core ℂ H) (A : H →ₗ[ℂ] H) :
    ∃! Q : H →ₗ[ℂ] H, isPositive c Q ∧ Q.comp Q = (adjoint c A).comp A := by
  let := c.toNormedAddCommGroup
  let := innerProductSpace c
  exact ⟨linearMapAbs A, ⟨linearMapAbs_isPositive A, linearMapAbs_comp_self A⟩,
    fun Q hQ => linearMapAbs_unique A Q hQ.1 hQ.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- The canonical intrinsic absolute value is the proved unique positive Gram root. -/
def absoluteValue (c : InnerProductSpace.Core ℂ H) (A : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  letI := c.toNormedAddCommGroup
  letI := innerProductSpace c
  linearMapAbs A

set_option backward.isDefEq.respectTransparency false in
/-- The canonical absolute value is positive on the whole factor space. -/
theorem absoluteValue_isPositive (c : InnerProductSpace.Core ℂ H) (A : H →ₗ[ℂ] H) :
    isPositive c (absoluteValue c A) :=
  letI := c.toNormedAddCommGroup
  letI := innerProductSpace c
  linearMapAbs_isPositive A

set_option backward.isDefEq.respectTransparency false in
/-- Squaring the canonical absolute value gives the actual core Gram operator. -/
theorem absoluteValue_comp_self (c : InnerProductSpace.Core ℂ H) (A : H →ₗ[ℂ] H) :
    (absoluteValue c A).comp (absoluteValue c A) = (adjoint c A).comp A :=
  letI := c.toNormedAddCommGroup
  letI := innerProductSpace c
  linearMapAbs_comp_self A

/-- Every positive square root of the same actual Gram operator is the canonical one. -/
theorem absoluteValue_unique (c : InnerProductSpace.Core ℂ H) (A Q : H →ₗ[ℂ] H)
    (hQ : isPositive c Q) (hSq : Q.comp Q = (adjoint c A).comp A) : Q = absoluteValue c A :=
  (existsUnique_absoluteValue c A).unique ⟨hQ, hSq⟩
    ⟨absoluteValue_isPositive c A, absoluteValue_comp_self c A⟩

/-- The intrinsic absolute value on the fixed indexed product Hilbert space. -/
def tensorAbsoluteValue {ι : Type*} [Fintype ι] (c : InnerProductSpace.Core ℂ H)
    (A : PiTensorProduct ℂ (fun _ : ι => H) →ₗ[ℂ] PiTensorProduct ℂ (fun _ : ι => H)) :=
  letI := tensorFiniteDimensional (H := H) (ι := ι)
  absoluteValue (tensorCore c) A
end NumStability.FiniteCoreOperators
