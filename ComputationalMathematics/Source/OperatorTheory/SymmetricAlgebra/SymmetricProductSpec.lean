/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.ExteriorAlgebra.WedgeDefinitions
import Mathlib.LinearAlgebra.Span.Defs

/-! # Symmetric Product specification -/

set_option autoImplicit false
universe u
open scoped BigOperators

namespace NumStability.OperatorTheory.Specifications

noncomputable section

/-- Normalized sum of the elementary tensors obtained by permuting all positions. -/
def normalizedSymmetricProduct {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [_finiteH : FiniteDimensional ℂ H]
    (k : ℕ) (_hk : 0 < k) (x : Fin k → H) :
    PiTensorProduct ℂ (fun _ : Fin k => H) :=
  wedgeCoefficient k •
    ∑ σ : Equiv.Perm (Fin k),
      PiTensorProduct.tprod ℂ (fun i : Fin k => x (σ i))

/-- Subspace spanned by normalized symmetric products. -/
def symmetricSpace (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (hk : 0 < k) :
    Submodule ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
  Submodule.span ℂ (Set.range (normalizedSymmetricProduct k hk :
    (Fin k → H) → PiTensorProduct ℂ (fun _ : Fin k => H)))

/-- Permutation expansion of the symmetric product and the span of its values. -/
def symmetricProductDefinition : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (k : ℕ) (hk : 0 < k),
    (∀ x : Fin k → H,
      normalizedSymmetricProduct k hk x =
        (((Real.sqrt (Nat.factorial k : ℝ))⁻¹ : ℝ) : ℂ) •
          ∑ σ : Equiv.Perm (Fin k),
            PiTensorProduct.tprod ℂ (fun i : Fin k => x (σ i))) ∧
    symmetricSpace H k hk =
      Submodule.span ℂ (Set.range (normalizedSymmetricProduct k hk :
        (Fin k → H) → PiTensorProduct ℂ (fun _ : Fin k => H)))

end

end NumStability.OperatorTheory.Specifications
