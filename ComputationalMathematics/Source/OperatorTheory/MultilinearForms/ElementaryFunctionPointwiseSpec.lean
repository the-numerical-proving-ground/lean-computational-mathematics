/-
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Elementary Function Pointwise specification -/

set_option autoImplicit false

universe u

namespace NumStability.OperatorTheory.Specifications

/-- Complex linearity in each argument of a scalar-valued function. -/
def bilinearFunction (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [_finiteH : FiniteDimensional ℂ H]
    (F : H → H → ℂ) : Prop :=
  (∀ (a b : ℂ) (u v₁ v₂ : H),
    F u (a • v₁ + b • v₂) = a * F u v₁ + b * F u v₂) ∧
  (∀ (a b : ℂ) (u₁ u₂ v : H),
    F (a • u₁ + b • u₂) v = a * F u₁ v + b * F u₂ v)

/-- Product of the two factor functionals. -/
def elementaryFunction (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (F : H → H → ℂ) : Prop :=
  bilinearFunction H F ∧
    ∃ x : H, ∃ y : H, ∀ u : H, ∀ v : H,
      F u v = inner ℂ x u * inner ℂ y v

/-- Identification of elementary bilinear functionals through their values on pairs of vectors. -/
def elementaryFunctionPointwiseCharacterization : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] (F : H → H → ℂ),
    bilinearFunction H F →
      (elementaryFunction H F ↔
        ∃ x : H, ∃ y : H, ∀ u : H, ∀ v : H,
          F u v = inner ℂ x u * inner ℂ y v)

end NumStability.OperatorTheory.Specifications
