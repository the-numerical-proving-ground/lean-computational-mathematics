/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProduct
import ComputationalMathematics.Source.OperatorTheory.ExteriorAlgebra.WedgeDefinitions

/-! # Exterior Tensor Signed Basis specification -/

set_option autoImplicit false

universe u

namespace NumStability.OperatorTheory.Specifications

/-- Orthonormal wedge basis indexed by strictly increasing tuples. -/
def exteriorTensorSignedBasis : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (n k : ℕ) (hk : 0 < k) (b : OrthonormalBasis (Fin n) ℂ H),
    let w := fun f : {f : Fin k → Fin n // StrictMono f} =>
      normalizedWedge k hk (fun i => b (f.1 i))
    ((∀ I, PiTensorProduct.productInner (w I) (w I) = 1) ∧
        (∀ I J, I ≠ J → PiTensorProduct.productInner (w I) (w J) = 0)) ∧
      Submodule.span ℂ (Set.range w) = Submodule.span ℂ (Set.range (normalizedWedge k hk (H := H)))

end NumStability.OperatorTheory.Specifications
