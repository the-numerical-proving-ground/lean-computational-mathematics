/-
SPDX-License-Identifier: MIT
-/
import ComputationalMathematics.Source.OperatorTheory.SymmetryPowers.SymmetryPowerCoordinateMatrixSpec
import ComputationalMathematics.Source.OperatorTheory.SymmetryPowers.SymmetryPowerMatrix

/-! # Symmetry Power Coordinate Matrix -/

set_option autoImplicit false
noncomputable section
universe u
namespace NumStability.OperatorTheory

set_option backward.isDefEq.respectTransparency false in

theorem coordinateExteriorCompoundMinors_iff : Specifications.coordinateExteriorCompoundMinors.{u} ↔ Specifications.exteriorCompoundMinors.{u} := by
  constructor <;> intro h H _ _ _ n k hk q A I J
  let : NormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
    PiTensorProduct.productNormedAddCommGroup
  let : SeminormedAddCommGroup (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
    PiTensorProduct.productSeminormedAddCommGroup
  let : InnerProductSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
    PiTensorProduct.productInnerProductSpace
  let : NormedSpace ℂ (PiTensorProduct ℂ (fun _ : Fin k => H)) :=
    PiTensorProduct.productNormedSpace
  all_goals
    simpa only [PiTensorProduct.exteriorCoordinateBasis_eq] using h H n k hk q A I J

theorem coordinateExteriorCompoundMinors : Specifications.coordinateExteriorCompoundMinors :=
  coordinateExteriorCompoundMinors_iff.mpr exteriorCompoundMinors

end NumStability.OperatorTheory
