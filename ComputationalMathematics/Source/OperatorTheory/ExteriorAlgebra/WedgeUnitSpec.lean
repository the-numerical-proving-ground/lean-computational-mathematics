/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.ExteriorAlgebra.WedgeDefinitions
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProduct

/-! # Wedge Unit specification -/

set_option autoImplicit false
universe u

namespace NumStability.OperatorTheory.Specifications

noncomputable section

/-- A wedge of orthonormal vectors has norm one with the normalized alternating convention. -/
def wedgeUnit : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (k : ℕ) (hk : 0 < k) (x : Fin k → H),
    letI : NormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
      PiTensorProduct.productNormedAddCommGroup
    letI : SeminormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
      PiTensorProduct.productSeminormedAddCommGroup
    letI : InnerProductSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
      PiTensorProduct.productInnerProductSpace
    letI : NormedSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
      PiTensorProduct.productNormedSpace
    Orthonormal ℂ x → ‖normalizedWedge k hk x‖ = 1

end

end NumStability.OperatorTheory.Specifications
