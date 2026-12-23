/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.ExteriorAlgebra.WedgeDefinitions
import Mathlib.LinearAlgebra.Span.Defs

/-! # Exterior Space Definition specification -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory.Specifications

noncomputable section

/-- Span of the alternating tensor generators of fixed degree. -/
def exteriorSpace (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (hk : 0 < k) :
    Submodule ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
  Submodule.span ℂ (Set.range (normalizedWedge k hk :
    (Fin k → H) → PiTensorProduct ℂ (fun _ : Fin k => H)))

/-- Description of the exterior space as a subspace of the tensor power. -/
def exteriorSpaceDefinition : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (k : ℕ) (hk : 0 < k),
    exteriorSpace H k hk =
      Submodule.span ℂ (Set.range (normalizedWedge k hk :
        (Fin k → H) → PiTensorProduct ℂ (fun _ : Fin k => H)))

end

end NumStability.OperatorTheory.Specifications
