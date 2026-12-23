/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.TensorProduct.NormalizedRestrictions
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Symmetry Power Inverse Criteria -/

set_option autoImplicit false
noncomputable section
universe u

namespace NumStability.OperatorTheory.InverseCriteria

/-- The proposed inverse satisfies both equations and is the unique map doing so. -/
def specifiedUniqueTwoSidedInverse {V : Type u} [AddCommMonoid V] [Module ℂ V]
    (A Ainv : V →ₗ[ℂ] V) : Prop :=
  A.comp Ainv = LinearMap.id ∧ Ainv.comp A = LinearMap.id ∧
    ∃! Q : V →ₗ[ℂ] V, A.comp Q = LinearMap.id ∧ Q.comp A = LinearMap.id

/-- The two restrictions of the inverse act as inverses on the respective symmetry spans. -/
def haveSpecifiedInverseOnSymmetryPowers {H : Type u} [AddCommGroup H] [Module ℂ H]
    (k : ℕ) (A Ainv : H →ₗ[ℂ] H) : Prop :=
  specifiedUniqueTwoSidedInverse
    (PiTensorProduct.exteriorTensorMap (ι := Fin k) A)
    (PiTensorProduct.exteriorTensorMap Ainv) ∧
  specifiedUniqueTwoSidedInverse
    (PiTensorProduct.symmetricTensorMap (ι := Fin k) A)
    (PiTensorProduct.symmetricTensorMap Ainv)

/-- Exterior and symmetric powers of inverse operators act as mutual inverses. -/
def symmetryPowerInverse : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (_hk : 0 < k) (A Ainv : H →ₗ[ℂ] H),
    A.comp Ainv = LinearMap.id → Ainv.comp A = LinearMap.id →
      haveSpecifiedInverseOnSymmetryPowers k A Ainv

end NumStability.OperatorTheory.InverseCriteria
