/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.LinearMaps.SubmatrixSpec
import ComputationalMathematics.Analysis.InnerProductSpace.SymmetryPowerCoordinates
import Mathlib.LinearAlgebra.Determinant

/-! # Symmetry Power Coordinate Matrix specification -/

set_option autoImplicit false
noncomputable section
universe u
open scoped BigOperators
namespace NumStability.OperatorTheory.Specifications

set_option backward.isDefEq.respectTransparency false in

/-- Entries of the exterior action as minors in orthonormal coordinates. -/
def coordinateExteriorCompoundMinors : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (n k : ℕ) (hk : 0 < k) (q : OrthonormalBasis (Fin n) ℂ H) (A : H →ₗ[ℂ] H)
    (I J : {f : Fin k → Fin n // StrictMono f}),
    LinearMap.toMatrix (PiTensorProduct.exteriorCoordinateBasis q k)
      (PiTensorProduct.exteriorCoordinateBasis q k)
      (PiTensorProduct.exteriorTensorMap A) I J =
      Matrix.det (increasingSubmatrix hk (LinearMap.toMatrix q.toBasis q.toBasis A) I J)

end NumStability.OperatorTheory.Specifications
