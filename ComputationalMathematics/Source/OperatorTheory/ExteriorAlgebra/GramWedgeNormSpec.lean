/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.ExteriorAlgebra.WedgeDefinitions
import ComputationalMathematics.Analysis.InnerProductSpace.PiTensorProduct
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Gram Wedge Norm specification -/

set_option autoImplicit false
universe u
namespace NumStability.OperatorTheory.Specifications
noncomputable section

/-- Squared wedge norm expressed as the determinant of the Gram matrix. -/
def gramWedgeNormIdentity : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (k : ℕ) (hk : 0 < k) (x : Fin k → H),
    letI : NormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
      PiTensorProduct.productNormedAddCommGroup
    letI : SeminormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
      PiTensorProduct.productSeminormedAddCommGroup
    letI : InnerProductSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
      PiTensorProduct.productInnerProductSpace
    letI : NormedSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
      PiTensorProduct.productNormedSpace
    Matrix.det (Matrix.gram ℂ x) = (‖normalizedWedge k hk x‖ ^ 2 : ℝ)

end
end NumStability.OperatorTheory.Specifications
